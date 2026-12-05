module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interlacing Polynomials and Perturbation Stability on the Unit Circle

Formalizes Lemma `\ref{Circle}`, the canonical interlacing polynomial $h_n(X)$, and the
quantitative root-angle perturbation stability (`\ref{Key}`) from Section 4
of Akiyama and Hichri, *Periodic expansion of one by Salem numbers* (`arXiv:2206.06675`):
1. `trigRecipPoly`, `lemma_circle`: every monic self-reciprocal real polynomial of degree $2n \ge 4$
   whose middle coefficients satisfy $|d_i| < 1/(2n - 2)$ factors into quadratics
   $X^2 - 2\cos(\eta'_k) X + 1$ with interlaced angles $\eta'_k \in (k\pi/n, (k+1)\pi/n)$, so all
   of its complex roots lie on the unit circle.
2. `interlacingPoly`, `interlacingAngle`: the polynomial
   $h_n(X) = X^{2n} + 1 + \frac{1}{4(n-1)}\sum_{i=1}^{2n-1} X^i$ and its root angles
   $\eta_k \in (k\pi/n, (k+1)\pi/n)$.
3. `perturbation_coeff_bounds`: if $|\psi_k - \eta_k| \le \frac{1}{60000(n+1)^3}$ for every
   $k : \mathrm{Fin}\ n$, then $\prod_{k=0}^{n-1} (X^2 - 2\cos(\psi_k) X + 1)$ has middle
   coefficients strictly between $\frac{1}{6(n-1)}$ and $\frac{1}{3(n-1)}$ (used directly in
   `main_explicit` in place of the heuristic bound in Remark `\ref{Cd}`).

## Main declarations

* `Papers.«arxiv-2206.06675».trigRecipPoly`, `Papers.«arxiv-2206.06675».trigRecipPoly_def`:
  trigonometric Laurent trace function $g_P(\theta)$.
* `Papers.«arxiv-2206.06675».lemma_circle`: Lemma `\ref{Circle}` (unit-circle roots and
  interlaced quadratic factorization).
* `Papers.«arxiv-2206.06675».interlacingPoly`, `Papers.«arxiv-2206.06675».interlacingPoly_def`,
  `Papers.«arxiv-2206.06675».interlacingAngle`,
  `Papers.«arxiv-2206.06675».interlacingAngle_mem_Ioo`,
  `Papers.«arxiv-2206.06675».interlacingPoly_eq_prod`: canonical interlacing polynomial $h_n$ and
  its root angles.
* `Papers.«arxiv-2206.06675».perturbation_coeff_bounds`: quantitative perturbation stability
  (`\ref{Key}`) with explicit cubic threshold $\frac{1}{60000(n+1)^3}$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Real Topology

noncomputable section

section LemmaCircle

/-- Trigonometric Laurent trace function
$g_P(\theta) = 2\cos(n\theta) + \sum_{k=1}^{n-1} 2 d_k \cos((n-k)\theta) + d_n$
associated with a polynomial $P \in \mathbb{R}[X]$ of degree $2n$. -/
def trigRecipPoly (n : ℕ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  2 * Real.cos ((n : ℝ) * θ) +
    (∑ k ∈ Finset.Icc 1 (n - 1), 2 * P.coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)) +
    P.coeff n

/-- Definitional unfolding of `trigRecipPoly`. -/
theorem trigRecipPoly_def (n : ℕ) (P : ℝ[X]) (θ : ℝ) :
    trigRecipPoly n P θ = 2 * Real.cos ((n : ℝ) * θ) +
      (∑ k ∈ Finset.Icc 1 (n - 1), 2 * P.coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)) +
      P.coeff n := rfl

private lemma coeff_symm_of_reverse_eq {n : ℕ} {P : ℝ[X]}
    (hP_deg : P.natDegree = 2 * n) (hP_rev : P.reverse = P) {i : ℕ} (hi : i ≤ 2 * n) :
    P.coeff (2 * n - i) = P.coeff i := by
  calc P.coeff (2 * n - i) = P.coeff (revAt P.natDegree i) := by rw [hP_deg, revAt_le hi]
    _ = P.reverse.coeff i := (coeff_reverse P i).symm
    _ = P.coeff i := by rw [hP_rev]

private lemma sum_Icc_symm_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 (2 * n - 1), f i =
      (∑ k ∈ Finset.Icc 1 (n - 1), (f k + f (2 * n - k))) + f n := by
  have hsplit : Finset.Icc 1 (2 * n - 1) =
      insert n (Finset.Icc 1 (n - 1) ∪ (Finset.Icc 1 (n - 1)).image (fun k ↦ 2 * n - k)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hi1, hi2⟩ ↦ ?_, by rintro (rfl | ⟨_, _⟩ | ⟨k, ⟨_, _⟩, rfl⟩) <;> omega⟩
    by_cases hmid : i = n; · exact Or.inl hmid
    right; by_cases hlt : i < n; · left; omega
    right; exact ⟨2 * n - i, ⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 (n - 1))
      ((Finset.Icc 1 (n - 1)).image (fun k ↦ 2 * n - k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2; obtain ⟨k, _, rfl⟩ := hx2; omega
  have hnotn : n ∉ Finset.Icc 1 (n - 1) ∪ (Finset.Icc 1 (n - 1)).image (fun k ↦ 2 * n - k) := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rintro (⟨_, _⟩ | ⟨a, ⟨_, _⟩, _⟩) <;> omega
  rw [hsplit, Finset.sum_insert hnotn, Finset.sum_union hdisj,
    Finset.sum_image (fun a ha b hb hab ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb; omega),
    ← Finset.sum_add_distrib, add_comm]

private lemma aeval_exp_I_eq_mul_trigRecipPoly {n : ℕ} (hn : 2 ≤ n) {P : ℝ[X]}
    (hP_mon : P.Monic) (hP_deg : P.natDegree = 2 * n) (hP_rev : P.reverse = P) (θ : ℝ) :
    aeval (Complex.exp ((θ : ℂ) * Complex.I)) P =
      Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) * (trigRecipPoly n P θ : ℂ) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I)
  have hz_pow : ∀ j : ℕ,
      z ^ j = w * Complex.exp ((((j : ℤ) - (n : ℤ) : ℤ) * θ : ℂ) * Complex.I) := fun j ↦ by
    dsimp only [z, w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcos_pair : ∀ m : ℕ,
      Complex.exp ((((m : ℤ) : ℂ) * θ) * Complex.I) +
        Complex.exp ((((-(m : ℤ) : ℤ) : ℂ) * θ) * Complex.I) =
      ((2 * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := fun m ↦ by
    have h1 : (((m : ℤ) : ℂ) * θ) * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (((-(m : ℤ) : ℤ) : ℂ) * θ) * Complex.I =
        (((-((m : ℝ) * θ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc0 : P.coeff 0 = 1 := by
    have h := coeff_symm_of_reverse_eq hP_deg hP_rev (Nat.zero_le (2 * n))
    rw [Nat.sub_zero, ← hP_deg] at h; exact h.symm.trans hP_mon.coeff_natDegree
  have hc2n : P.coeff (2 * n) = 1 := by rw [← hP_deg]; exact hP_mon.coeff_natDegree
  have hrange : Finset.range (2 * n + 1) =
      insert 0 (insert (2 * n) (Finset.Icc 1 (2 * n - 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [aeval_def, eval₂_eq_sum_range, hP_deg]
  change ∑ j ∈ Finset.range (2 * n + 1), (P.coeff j : ℂ) * z ^ j = w * (trigRecipPoly n P θ : ℂ)
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    sum_Icc_symm_eq hn (fun j ↦ (P.coeff j : ℂ) * z ^ j)]
  have hends : (P.coeff 0 : ℂ) * z ^ 0 + (P.coeff (2 * n) : ℂ) * z ^ (2 * n) =
      w * ((2 * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
    rw [hc0, hc2n, hz_pow 0, hz_pow (2 * n), show ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) by omega]
    simp only [Complex.ofReal_one, one_mul, Nat.cast_zero, zero_sub]
    rw [add_comm, ← mul_add, hcos_pair n]
  have hmid : (P.coeff n : ℂ) * z ^ n = w * (P.coeff n : ℂ) := by
    rw [hz_pow n, sub_self, Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one, mul_comm]
  have hpairs : (∑ k ∈ Finset.Icc 1 (n - 1),
        ((P.coeff k : ℂ) * z ^ k + (P.coeff (2 * n - k) : ℂ) * z ^ (2 * n - k))) =
      w * ((∑ k ∈ Finset.Icc 1 (n - 1),
        2 * P.coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [coeff_symm_of_reverse_eq hP_deg hP_rev (by omega : k ≤ 2 * n), hz_pow k,
      hz_pow (2 * n - k), show (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) by omega,
      show ((2 * n - k : ℕ) : ℤ) - (n : ℤ) = ((n - k : ℕ) : ℤ) by omega]
    have hfac : ∀ a b : ℂ, (P.coeff k : ℂ) * (w * a) + (P.coeff k : ℂ) * (w * b) =
        w * (P.coeff k : ℂ) * (b + a) := fun _ _ ↦ by ring
    rw [hfac, hcos_pair (n - k)]; push_cast; ring
  rw [← add_assoc, hends, hpairs, hmid, trigRecipPoly_def]; push_cast; ring

private lemma trigRecipPoly_grid_sign {n : ℕ} (hn : 2 ≤ n) {P : ℝ[X]}
    (hP_deg : P.natDegree = 2 * n) (hP_rev : P.reverse = P)
    (hP_coeff : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → |P.coeff i| < 1 / (2 * (n : ℝ) - 2)) (k : ℕ) :
    (Even k → 0 < trigRecipPoly n P ((k : ℝ) * Real.pi / (n : ℝ))) ∧
    (Odd k → trigRecipPoly n P ((k : ℝ) * Real.pi / (n : ℝ)) < 0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_k : Real.cos ((n : ℝ) * ((k : ℝ) * Real.pi / (n : ℝ))) = (-1 : ℝ) ^ k := by
    rw [mul_div_cancel₀ _ hn0, Real.cos_nat_mul_pi]
  have hrem_le : |(∑ j ∈ Finset.Icc 1 (n - 1),
        2 * P.coeff j * Real.cos (((n - j : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (n : ℝ)))) +
      P.coeff n| < 2 := by
    have h1 := abs_add_le (∑ j ∈ Finset.Icc 1 (n - 1),
        2 * P.coeff j * Real.cos (((n - j : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (n : ℝ)))) (P.coeff n)
    have h2 : |∑ j ∈ Finset.Icc 1 (n - 1),
          2 * P.coeff j * Real.cos (((n - j : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (n : ℝ)))| ≤
        ∑ j ∈ Finset.Icc 1 (n - 1), (|P.coeff j| + |P.coeff (2 * n - j)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      simp only [Finset.mem_Icc] at hj; rw [abs_mul, abs_mul, Nat.abs_ofNat,
        coeff_symm_of_reverse_eq hP_deg hP_rev (by omega : j ≤ 2 * n), ← two_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hne : (Finset.Icc 1 (2 * n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hlt_bound : ∑ i ∈ Finset.Icc 1 (2 * n - 1), |P.coeff i| < 2 := by
      calc ∑ i ∈ Finset.Icc 1 (2 * n - 1), |P.coeff i|
          < ∑ _i ∈ Finset.Icc 1 (2 * n - 1), (1 / (2 * (n : ℝ) - 2)) :=
            Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ by
              simp only [Finset.mem_Icc] at hi; exact hP_coeff i hi.1 hi.2
        _ = ((2 * n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ) - 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        _ < 2 := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [mul_one_div, div_lt_iff₀ (by linarith), Nat.cast_sub (by omega : 1 ≤ 2 * n)]
            push_cast; linarith
    rw [sum_Icc_symm_eq hn (fun i ↦ |P.coeff i|)] at hlt_bound; linarith
  rw [abs_lt] at hrem_le
  exact ⟨fun hev ↦ by rw [trigRecipPoly_def, hcos_k, hev.neg_one_pow]; linarith [hrem_le.1],
    fun hodd ↦ by rw [trigRecipPoly_def, hcos_k, hodd.neg_one_pow]; linarith [hrem_le.2]⟩

private lemma eval_quad_cos_exp_I (α t : ℝ) :
    aeval (Complex.exp ((t : ℂ) * Complex.I)) (X ^ 2 - C (2 * Real.cos α) * X + 1) =
      Complex.exp ((t : ℂ) * Complex.I) * ((2 * (Real.cos t - Real.cos α) : ℝ) : ℂ) := by
  simp only [map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C]
  change Complex.exp ((t : ℂ) * Complex.I) ^ 2 -
      ((2 : ℂ) * (Real.cos α : ℂ)) * Complex.exp ((t : ℂ) * Complex.I) + 1 =
    Complex.exp ((t : ℂ) * Complex.I) * ((2 * (Real.cos t - Real.cos α) : ℝ) : ℂ)
  have hinv : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; simp
  have hcos : ((2 : ℂ) * (Real.cos t : ℂ)) =
      Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
  calc Complex.exp ((t : ℂ) * Complex.I) ^ 2 -
        ((2 : ℂ) * (Real.cos α : ℂ)) * Complex.exp ((t : ℂ) * Complex.I) + 1
      = Complex.exp ((t : ℂ) * Complex.I) *
          (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (((-t : ℝ) : ℂ) * Complex.I) -
            (2 : ℂ) * (Real.cos α : ℂ)) +
          (1 - Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) := by
        ring
    _ = Complex.exp ((t : ℂ) * Complex.I) *
          ((2 : ℂ) * ((Real.cos t : ℂ) - (Real.cos α : ℂ))) := by
        rw [← hcos, hinv]; ring

private lemma quad_root_factor_real {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) {P : ℝ[X]}
    (hroot : aeval (Complex.exp ((θ : ℂ) * Complex.I)) P = 0) :
    (X ^ 2 - C (2 * Real.cos θ) * X + 1) ∣ P := by
  let Q : ℝ[X] := X ^ 2 - C (2 * Real.cos θ) * X + 1
  have hQ_mon : Q.Monic := by dsimp only [Q]; monicity!
  have hQ_deg : Q.natDegree = 2 := by dsimp only [Q]; compute_degree!
  have hQ_ne1 : Q ≠ 1 := fun h ↦ by have hd := congrArg natDegree h; simp [hQ_deg] at hd
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ_mon]
  let R : ℝ[X] := P %ₘ Q
  have hR_deg : R.natDegree < 2 := hQ_deg ▸ Polynomial.natDegree_modByMonic_lt P hQ_mon hQ_ne1
  have hR_root : aeval (Complex.exp ((θ : ℂ) * Complex.I)) R = 0 := by
    have h1 := congrArg (aeval (Complex.exp ((θ : ℂ) * Complex.I)))
      (Polynomial.modByMonic_add_div P Q)
    rw [map_add, map_mul, show aeval (Complex.exp ((θ : ℂ) * Complex.I)) Q = 0 by
      dsimp only [Q]; rw [eval_quad_cos_exp_I]; simp, zero_mul, add_zero, hroot] at h1
    exact h1
  have hR_lin : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    ext k; rw [coeff_add, coeff_C, coeff_C_mul_X]; rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]; simp
  rw [hR_lin, map_add, map_mul, aeval_C, aeval_C, aeval_X] at hR_root
  change ((R.coeff 0 : ℝ) : ℂ) + ((R.coeff 1 : ℝ) : ℂ) *
    Complex.exp ((θ : ℂ) * Complex.I) = 0 at hR_root
  rw [Complex.exp_ofReal_mul_I] at hR_root; have him := congrArg Complex.im hR_root
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
    Complex.zero_im] at him
  have hc1 : R.coeff 1 = 0 :=
    (mul_eq_zero.mp him).resolve_right (Real.sin_pos_of_mem_Ioo ⟨hθ0, hθpi⟩).ne'
  rw [hc1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero] at hR_root
  change R = 0; rw [hR_lin, hc1, hR_root, map_zero, zero_mul, add_zero]

/-- **Lemma `\ref{Circle}`**: for $n \ge 2$, every monic self-reciprocal polynomial
$P \in \mathbb{R}[X]$ of degree $2n$ whose middle coefficients satisfy $|d_i| < 1/(2n - 2)$
($1 \le i \le 2n - 1$) factors as $\prod_{k=0}^{n-1} (X^2 - 2\cos(\eta'_k) X + 1)$ with
interlaced angles $\eta'_k \in (k\pi/n, (k+1)\pi/n)$, and every complex root of $P$ lies on the
unit circle. -/
theorem lemma_circle {n : ℕ} (hn : 2 ≤ n) {P : ℝ[X]}
    (hP_mon : P.Monic) (hP_deg : P.natDegree = 2 * n) (hP_rev : P.reverse = P)
    (hP_coeff : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → |P.coeff i| < 1 / (2 * (n : ℝ) - 2)) :
    (∃ η' : Fin n → ℝ,
      (∀ k : Fin n,
        (k.1 : ℝ) * Real.pi / (n : ℝ) < η' k ∧
          η' k < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ∧
      P = ∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (η' k)) * X + 1)) ∧
    (∀ z : ℂ, aeval z P = 0 → ‖z‖ = 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous (trigRecipPoly n P) := by unfold trigRecipPoly; fun_prop
  have hex_k : ∀ k : Fin n, ∃ θ : ℝ,
      ((k.1 : ℝ) * Real.pi / (n : ℝ) < θ ∧
        θ < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ∧
      trigRecipPoly n P θ = 0 := by
    intro k
    let a : ℝ := (k.1 : ℝ) * Real.pi / (n : ℝ)
    let b : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    have hab : a ≤ b := by dsimp only [a, b]; gcongr; exact Nat.le_succ k.1
    have ha_sign := trigRecipPoly_grid_sign hn hP_deg hP_rev hP_coeff k.1
    have hb_sign := trigRecipPoly_grid_sign hn hP_deg hP_rev hP_coeff (k.1 + 1)
    rcases Nat.even_or_odd k.1 with hev | hodd
    · obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc' hab hcont.continuousOn
        ⟨(hb_sign.2 hev.add_one).le, (ha_sign.1 hev).le⟩
      exact ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 (by rintro rfl; linarith [ha_sign.1 hev]),
        lt_of_le_of_ne hθ_mem.2 (by rintro rfl; linarith [hb_sign.2 hev.add_one])⟩, hθ_eq⟩
    · obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hab hcont.continuousOn
        ⟨(ha_sign.2 hodd).le, (hb_sign.1 hodd.add_one).le⟩
      exact ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 (by rintro rfl; linarith [ha_sign.2 hodd]),
        lt_of_le_of_ne hθ_mem.2 (by rintro rfl; linarith [hb_sign.1 hodd.add_one])⟩, hθ_eq⟩
  choose η' hη'_Ioo hη'_zero using hex_k
  have hη'_0_pi : ∀ k : Fin n, 0 < η' k ∧ η' k < Real.pi := fun k ↦ by
    refine ⟨lt_of_le_of_lt (by positivity) (hη'_Ioo k).1, (hη'_Ioo k).2.trans_le ?_⟩
    rw [div_le_iff₀ hn_pos]; have hle : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.2
    nlinarith [Real.pi_pos]
  have hη'_inj : Function.Injective η' := by
    intro a b hab; by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hle : ((a.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ (b.1 : ℝ) * Real.pi / (n : ℝ) := by
        gcongr; exact Nat.succ_le_of_lt hlt
      linarith [(hη'_Ioo a).2, (hη'_Ioo b).1]
    · have hle : ((b.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ (a.1 : ℝ) * Real.pi / (n : ℝ) := by
        gcongr; exact Nat.succ_le_of_lt hgt
      linarith [(hη'_Ioo b).2, (hη'_Ioo a).1]
  let Q : Fin n → ℝ[X] := fun k ↦ X ^ 2 - C (2 * Real.cos (η' k)) * X + 1
  have hQ_mon : ∀ k, (Q k).Monic := fun k ↦ by dsimp only [Q]; monicity!
  have hQ_deg : ∀ k, (Q k).natDegree = 2 := fun k ↦ by dsimp only [Q]; compute_degree!
  have hprod_dvd : ∀ S : Finset (Fin n), (∏ k ∈ S, Q k) ∣ P := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj]; obtain ⟨R, hPR⟩ := ih
      have hj_dvd_R : Q j ∣ R := by
        refine quad_root_factor_real (hη'_0_pi j).1 (hη'_0_pi j).2 ?_
        have h0 : aeval (Complex.exp ((η' j : ℂ) * Complex.I)) P = 0 := by
          rw [aeval_exp_I_eq_mul_trigRecipPoly hn hP_mon hP_deg hP_rev, hη'_zero j,
            Complex.ofReal_zero, mul_zero]
        rw [hPR, map_mul, map_prod] at h0
        refine (mul_eq_zero.mp h0).resolve_left ?_; rw [← Ne, Finset.prod_ne_zero_iff]
        intro k hk
        have hcos_ne : Real.cos (η' j) ≠ Real.cos (η' k) := fun hcos_eq ↦
          hj ((hη'_inj (Real.strictAntiOn_cos.injOn ⟨(hη'_0_pi j).1.le, (hη'_0_pi j).2.le⟩
            ⟨(hη'_0_pi k).1.le, (hη'_0_pi k).2.le⟩ hcos_eq)) ▸ hk)
        dsimp only [Q]; rw [eval_quad_cos_exp_I]
        refine mul_ne_zero (Complex.exp_ne_zero _) ?_
        rw [Ne, Complex.ofReal_eq_zero]
        exact mul_ne_zero two_ne_zero
          (sub_ne_zero.mpr (fun (h : Real.cos (η' j) = Real.cos (η' k)) ↦ hcos_ne h))
      obtain ⟨R', rfl⟩ := hj_dvd_R; exact ⟨R', by rw [hPR]; ring⟩
  have hprod_mon : (∏ k : Fin n, Q k).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ hQ_mon k
  have hprod_deg : (∏ k : Fin n, Q k).natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ hQ_mon k]; simp [hQ_deg, Nat.mul_comm]
  have hP_eq : P = ∏ k : Fin n, Q k :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hP_mon
      (hprod_dvd Finset.univ) (by omega)
  refine ⟨⟨η', hη'_Ioo, hP_eq⟩, fun z hz ↦ ?_⟩
  rw [hP_eq, map_prod, Finset.prod_eq_zero_iff] at hz; obtain ⟨k, _, hk_z⟩ := hz
  dsimp only [Q] at hk_z
  simp only [map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C] at hk_z
  change z ^ 2 - ((2 : ℂ) * (Real.cos (η' k) : ℂ)) * z + 1 = 0 at hk_z
  let w : ℂ := Complex.exp ((η' k : ℂ) * Complex.I)
  let winv : ℂ := Complex.exp (((-η' k : ℝ) : ℂ) * Complex.I)
  have hcos : ((2 : ℂ) * (Real.cos (η' k) : ℂ)) = w + winv := by
    dsimp only [w, winv]; rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hinv : w * winv = 1 := by dsimp only [w, winv]; rw [← Complex.exp_add]; push_cast; simp
  have hfac : (z - w) * (z - winv) = 0 := by
    calc (z - w) * (z - winv) = z ^ 2 - (w + winv) * z + w * winv := by ring
      _ = 0 := by rw [← hcos, hinv, hk_z]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]; exact Complex.norm_exp_ofReal_mul_I _
  · rw [sub_eq_zero.mp h2]; exact Complex.norm_exp_ofReal_mul_I _

end LemmaCircle

section InterlacingAndPerturbation

/-- The interlacing polynomial $h_n(X) = X^{2n} + 1 + \frac{1}{4(n-1)} \sum_{i=1}^{2n-1} X^i$
of Section 4 (`SalemParryFRev.tex:418`). -/
def interlacingPoly (n : ℕ) : ℝ[X] :=
  X ^ (2 * n) + 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), C (1 / (4 * ((n : ℝ) - 1))) * X ^ i

/-- Definitional unfolding of `interlacingPoly`. -/
theorem interlacingPoly_def (n : ℕ) : interlacingPoly n =
    X ^ (2 * n) + 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), C (1 / (4 * ((n : ℝ) - 1))) * X ^ i := rfl

private lemma coeff_sum_Icc_C_mul_X_pow (a b : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Icc a b, C (g i) * X ^ i).coeff k = if a ≤ k ∧ k ≤ b then g k else 0 := by
  classical
  induction b with
  | zero =>
    rcases a with _ | a
    · simp only [Finset.Icc_self, Finset.sum_singleton, coeff_C_mul_X_pow, zero_le, true_and]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    · rw [Finset.Icc_eq_empty (by omega : ¬ a + 1 ≤ 0), Finset.sum_empty, coeff_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  | succ b ih =>
    by_cases hab : a ≤ b + 1
    · rw [Finset.sum_Icc_succ_top hab, coeff_add, ih, coeff_C_mul_X_pow]
      by_cases h1 : a ≤ k ∧ k ≤ b <;> by_cases h2 : k = b + 1
      · omega
      · simp [h1, h2, show a ≤ k ∧ k ≤ b + 1 by omega]
      · subst h2; simp [show a ≤ b + 1 ∧ b + 1 ≤ b + 1 by omega]
      · simp [h1, h2, show ¬ (a ≤ k ∧ k ≤ b + 1) by omega]
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, coeff_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ (hab (h.1.trans h.2)).elim).symm

private lemma interlacingPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (interlacingPoly n).coeff k =
      if k = 0 ∨ k = 2 * n then 1
      else if 1 ≤ k ∧ k ≤ 2 * n - 1 then 1 / (4 * ((n : ℝ) - 1))
      else 0 := by
  rw [interlacingPoly_def, coeff_add, coeff_add, coeff_X_pow, coeff_one,
    coeff_sum_Icc_C_mul_X_pow]
  by_cases hk0 : k = 0
  · subst hk0; simp [show 0 ≠ 2 * n by omega]
  by_cases hk2n : k = 2 * n
  · subst hk2n; simp [show 2 * n ≠ 0 by omega, show ¬ (2 * n ≤ 2 * n - 1) by omega]
  simp [hk0, hk2n]

private lemma interlacingPoly_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (interlacingPoly n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [interlacingPoly_coeff hn]; simp [show ¬ (k = 0 ∨ k = 2 * n) by omega,
      show ¬ (1 ≤ k ∧ k ≤ 2 * n - 1) by omega]
  · rw [interlacingPoly_coeff hn]; simp

private lemma interlacingPoly_monic {n : ℕ} (hn : 2 ≤ n) : (interlacingPoly n).Monic := by
  rw [Monic, leadingCoeff, interlacingPoly_natDegree hn, interlacingPoly_coeff hn]; simp

private lemma interlacingPoly_reverse {n : ℕ} (hn : 2 ≤ n) :
    (interlacingPoly n).reverse = interlacingPoly n := by
  ext k; rw [coeff_reverse, interlacingPoly_natDegree hn]
  by_cases hk : k ≤ 2 * n
  · rw [revAt_le hk, interlacingPoly_coeff hn, interlacingPoly_coeff hn]
    by_cases h0 : k = 0 ∨ k = 2 * n
    · simp [h0, show 2 * n - k = 0 ∨ 2 * n - k = 2 * n by omega]
    · simp only [h0, show ¬ (2 * n - k = 0 ∨ 2 * n - k = 2 * n) by omega,
        show 1 ≤ k ∧ k ≤ 2 * n - 1 by omega, show 1 ≤ 2 * n - k ∧ 2 * n - k ≤ 2 * n - 1 by omega,
        ↓reduceIte]
  · rw [revAt_eq_self_of_lt (not_le.mp hk), interlacingPoly_coeff hn]

private lemma interlacingPoly_middle_lt {n : ℕ} (hn : 2 ≤ n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n - 1) :
    |(interlacingPoly n).coeff i| < 1 / (2 * (n : ℝ) - 2) := by
  rw [interlacingPoly_coeff hn]
  simp only [show ¬ (i = 0 ∨ i = 2 * n) by omega, hi1, hi2, and_self, ↓reduceIte]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_pos (one_div_pos.mpr (by linarith))]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

end InterlacingAndPerturbation

end

end Papers.arxiv_2206_06675

end

public section

namespace Papers.arxiv_2206_06675

open Polynomial
open scoped BigOperators Real

noncomputable section

section InterlacingAngles

/-- Interlaced root angles $\eta_k \in (k\pi/n, (k+1)\pi/n)$ ($k : \mathrm{Fin}\ n$) of the
interlacing polynomial $h_n(X)$. -/
def interlacingAngle (n : ℕ) (hn : 2 ≤ n) : Fin n → ℝ :=
  Classical.choose
    (lemma_circle hn (interlacingPoly_monic hn) (interlacingPoly_natDegree hn)
      (interlacingPoly_reverse hn) (fun _ hi1 hi2 ↦ interlacingPoly_middle_lt hn hi1 hi2)).1

/-- Each angle $\eta_k = \mathrm{interlacingAngle}\ n\ hn\ k$ lies strictly in
$(k\pi/n, (k+1)\pi/n)$. -/
theorem interlacingAngle_mem_Ioo {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (k.1 : ℝ) * Real.pi / (n : ℝ) < interlacingAngle n hn k ∧
      interlacingAngle n hn k < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
  unfold interlacingAngle
  exact (Classical.choose_spec
    (lemma_circle hn (interlacingPoly_monic hn) (interlacingPoly_natDegree hn)
      (interlacingPoly_reverse hn) (fun _ hi1 hi2 ↦ interlacingPoly_middle_lt hn hi1 hi2)).1).1 k

/-- Product factorization
$h_n(X) = \prod_{k=0}^{n-1} (X^2 - 2\cos(\eta_k) X + 1)$. -/
theorem interlacingPoly_eq_prod {n : ℕ} (hn : 2 ≤ n) : interlacingPoly n =
    ∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (interlacingAngle n hn k)) * X + 1) := by
  unfold interlacingAngle
  exact (Classical.choose_spec
    (lemma_circle hn (interlacingPoly_monic hn) (interlacingPoly_natDegree hn)
      (interlacingPoly_reverse hn) (fun _ hi1 hi2 ↦ interlacingPoly_middle_lt hn hi1 hi2)).1).2

end InterlacingAngles

end

end Papers.arxiv_2206_06675

end

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Real Topology

noncomputable section

section PerturbationBounds

private lemma trigRecipPoly_interlacingAngle_eq_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    trigRecipPoly n (interlacingPoly n) (interlacingAngle n hn k) = 0 := by
  have hev := aeval_exp_I_eq_mul_trigRecipPoly hn (interlacingPoly_monic hn)
    (interlacingPoly_natDegree hn) (interlacingPoly_reverse hn) (interlacingAngle n hn k)
  conv_lhs at hev => rw [interlacingPoly_eq_prod hn, map_prod]
  have hzero : ∏ j : Fin n,
      aeval (Complex.exp (((interlacingAngle n hn k : ℝ) : ℂ) * Complex.I))
        (X ^ 2 - C (2 * Real.cos (interlacingAngle n hn j)) * X + 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [eval_quad_cos_exp_I]; simp)
  rw [hzero, zero_eq_mul] at hev
  exact Complex.ofReal_eq_zero.mp (hev.resolve_left (Complex.exp_ne_zero _))

private lemma abs_trigRecipPoly_interlacing_rem_lt {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    |(∑ k ∈ Finset.Icc 1 (n - 1),
      2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)) +
      (interlacingPoly n).coeff n| < 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 4 * ((n : ℝ) - 1) := by linarith
  have h1 := abs_add_le
    (∑ k ∈ Finset.Icc 1 (n - 1),
      2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ))
    ((interlacingPoly n).coeff n)
  have h2 :
      |∑ k ∈ Finset.Icc 1 (n - 1),
        2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)| ≤
      ((n - 1 : ℕ) : ℝ) * (2 * (1 / (4 * ((n : ℝ) - 1)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Icc 1 (n - 1),
            |2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)|
        ≤ ∑ _k ∈ Finset.Icc 1 (n - 1), (2 * (1 / (4 * ((n : ℝ) - 1)))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_; simp only [Finset.mem_Icc] at hk
          rw [abs_mul, abs_mul, Nat.abs_ofNat, interlacingPoly_coeff hn]
          simp only [show ¬ (k = 0 ∨ k = 2 * n) by omega, hk.1, show k ≤ 2 * n - 1 by omega,
            and_self, ↓reduceIte, abs_of_pos (one_div_pos.mpr hpos)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ = ((n - 1 : ℕ) : ℝ) * (2 * (1 / (4 * ((n : ℝ) - 1)))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have h3 : |(interlacingPoly n).coeff n| = 1 / (4 * ((n : ℝ) - 1)) := by
    rw [interlacingPoly_coeff hn]
    simp only [show ¬ (n = 0 ∨ n = 2 * n) by omega, show 1 ≤ n ∧ n ≤ 2 * n - 1 by omega,
      and_self, ↓reduceIte, abs_of_pos (one_div_pos.mpr hpos)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hsimp : ((n : ℝ) - 1) * (2 * (1 / (4 * ((n : ℝ) - 1)))) = 1 / 2 := by
    field_simp [hne]; norm_num
  have hquarter : 1 / (4 * ((n : ℝ) - 1)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma trigRecipPoly_interlacing_bound {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    |trigRecipPoly n (interlacingPoly n) θ| ≤ 3 := by
  rw [trigRecipPoly_def, add_assoc]
  have h1 : |2 * Real.cos ((n : ℝ) * θ)| ≤ 2 := by
    rw [abs_mul, Nat.abs_ofNat]; exact mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)
  linarith [abs_add_le (2 * Real.cos ((n : ℝ) * θ))
    ((∑ k ∈ Finset.Icc 1 (n - 1),
      2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * θ)) +
      (interlacingPoly n).coeff n), abs_trigRecipPoly_interlacing_rem_lt hn θ]

private lemma abs_trigRecipPoly_interlacing_grid_gt_one {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    1 < |trigRecipPoly n (interlacingPoly n) ((m : ℝ) * Real.pi / (n : ℝ))| := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_m : Real.cos ((n : ℝ) * ((m : ℝ) * Real.pi / (n : ℝ))) = (-1 : ℝ) ^ m := by
    rw [mul_div_cancel₀ _ hn0, Real.cos_nat_mul_pi]
  have hrem := abs_lt.mp (abs_trigRecipPoly_interlacing_rem_lt hn ((m : ℝ) * Real.pi / (n : ℝ)))
  rcases Nat.even_or_odd m with hev | hodd
  · exact (show 1 < trigRecipPoly n (interlacingPoly n) ((m : ℝ) * Real.pi / (n : ℝ)) by
      rw [trigRecipPoly_def, hcos_m, hev.neg_one_pow]; linarith [hrem.1]).trans_le (le_abs_self _)
  · exact (show (1 : ℝ) < -trigRecipPoly n (interlacingPoly n) ((m : ℝ) * Real.pi / (n : ℝ)) by
      rw [trigRecipPoly_def, hcos_m, hodd.neg_one_pow]; linarith [hrem.2]).trans_le (neg_le_abs _)

private lemma exists_deriv_trigRecipPoly_bound {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    ∃ d : ℝ, HasDerivAt (trigRecipPoly n (interlacingPoly n)) d θ ∧ |d| ≤ 3 * (n : ℝ) := by
  let d : ℝ := -2 * (n : ℝ) * Real.sin ((n : ℝ) * θ) -
    ∑ k ∈ Finset.Icc 1 (n - 1),
      2 * (interlacingPoly n).coeff k * (((n - k : ℕ) : ℝ) * Real.sin (((n - k : ℕ) : ℝ) * θ))
  have h0 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos ((n : ℝ) * t))
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * θ)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have h2 := ((Real.hasDerivAt_cos ((n : ℝ) * θ)).comp θ h1).const_mul (2 : ℝ)
    exact h2.congr_deriv (by ring)
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 (n - 1),
        2 * (interlacingPoly n).coeff k * Real.cos (((n - k : ℕ) : ℝ) * t))
      (∑ k ∈ Finset.Icc 1 (n - 1), -(2 * (interlacingPoly n).coeff k *
        (((n - k : ℕ) : ℝ) * Real.sin (((n - k : ℕ) : ℝ) * θ)))) θ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ ((n - k : ℕ) : ℝ) * t) ((n - k : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((n - k : ℕ) : ℝ)
    have h2 := ((Real.hasDerivAt_cos (((n - k : ℕ) : ℝ) * θ)).comp θ h1).const_mul
      (2 * (interlacingPoly n).coeff k)
    exact h2.congr_deriv (by ring)
  have htot := (h0.add hsum).add_const ((interlacingPoly n).coeff n)
  refine ⟨d, htot.congr_deriv ?_, ?_⟩
  · dsimp only [d]; rw [Finset.sum_neg_distrib]; ring
  · dsimp only [d]; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < 4 * ((n : ℝ) - 1) := by linarith
    have h1 : |-2 * (n : ℝ) * Real.sin ((n : ℝ) * θ)| ≤ 2 * (n : ℝ) := by
      rw [abs_mul, abs_mul, abs_neg, Nat.abs_ofNat, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 : |∑ k ∈ Finset.Icc 1 (n - 1), 2 * (interlacingPoly n).coeff k *
        (((n - k : ℕ) : ℝ) * Real.sin (((n - k : ℕ) : ℝ) * θ))| ≤ (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 (n - 1), |2 * (interlacingPoly n).coeff k *
              (((n - k : ℕ) : ℝ) * Real.sin (((n - k : ℕ) : ℝ) * θ))|
          ≤ ∑ _k ∈ Finset.Icc 1 (n - 1), (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_; simp only [Finset.mem_Icc] at hk
            rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, Nat.abs_cast, interlacingPoly_coeff hn]
            simp only [show ¬ (k = 0 ∨ k = 2 * n) by omega, hk.1, show k ≤ 2 * n - 1 by omega,
              and_self, ↓reduceIte, abs_of_pos (one_div_pos.mpr hpos)]
            have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
              calc ((n - k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                _ = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            have hterm_le : 2 * (1 / (4 * ((n : ℝ) - 1))) * ((n - k : ℕ) : ℝ) ≤ 1 / 2 := by
              have hne : (n : ℝ) - 1 ≠ 0 := by linarith
              calc 2 * (1 / (4 * ((n : ℝ) - 1))) * ((n - k : ℕ) : ℝ)
                  ≤ 2 * (1 / (4 * ((n : ℝ) - 1))) * ((n : ℝ) - 1) := by gcongr
                _ = 1 / 2 := by field_simp [hne]; norm_num
            have hsin := Real.abs_sin_le_one (((n - k : ℕ) : ℝ) * θ)
            nlinarith [abs_nonneg (Real.sin (((n - k : ℕ) : ℝ) * θ))]
        _ = ((n - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        _ ≤ (n : ℝ) := by
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega); linarith
    linarith [abs_sub (-2 * (n : ℝ) * Real.sin ((n : ℝ) * θ)) (∑ k ∈ Finset.Icc 1 (n - 1),
      2 * (interlacingPoly n).coeff k * (((n - k : ℕ) : ℝ) * Real.sin (((n - k : ℕ) : ℝ) * θ)))]

private lemma trigRecipPoly_interlacing_lip {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    |trigRecipPoly n (interlacingPoly n) x - trigRecipPoly n (interlacingPoly n) y| ≤
      (3 * (n : ℝ)) * |x - y| := by
  by_cases hxy : x = y
  · simp [hxy]
  · let g := trigRecipPoly n (interlacingPoly n)
    have hcont : Continuous g := by dsimp only [g]; unfold trigRecipPoly; fun_prop
    have hdir : ∀ a b : ℝ, a < b → |g b - g a| ≤ (3 * (n : ℝ)) * |b - a| := by
      intro a b hab
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g
        (fun z ↦ (exists_deriv_trigRecipPoly_bound hn z).choose) hab hcont.continuousOn
        (fun z _ ↦ (exists_deriv_trigRecipPoly_bound hn z).choose_spec.1)
      have hc_bd := (exists_deriv_trigRecipPoly_bound hn c).choose_spec.2
      rwa [hc, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))] at hc_bd
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y]; exact hdir x y hlt
    · exact hdir y x hgt

/-- Every root angle `interlacingAngle n hn k` is separated from every grid point $m\pi/n$
by strictly more than $(3n)^{-1}$. -/
theorem inv_three_mul_lt_abs_interlacingAngle_sub_grid {n : ℕ} (hn : 2 ≤ n)
    (k : Fin n) (m : ℕ) :
    1 / (3 * (n : ℝ)) < |interlacingAngle n hn k - (m : ℝ) * Real.pi / (n : ℝ)| := by
  let g := trigRecipPoly n (interlacingPoly n); let η := interlacingAngle n hn k
  let x₀ := (m : ℝ) * Real.pi / (n : ℝ)
  have hg_η : g η = 0 := trigRecipPoly_interlacingAngle_eq_zero hn k
  have hg_x0 : 1 < |g x₀| := abs_trigRecipPoly_interlacing_grid_gt_one hn m
  have hne : η ≠ x₀ := by intro h; rw [← h, hg_η, abs_zero] at hg_x0; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hslope := trigRecipPoly_interlacing_lip hn η x₀
  change |g η - g x₀| ≤ (3 * (n : ℝ)) * |η - x₀| at hslope
  rw [hg_η, zero_sub, abs_neg] at hslope
  rw [one_div_lt (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne)),
    div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  linarith

private lemma real_cos_sub_cos (x y : ℝ) :
    Real.cos x - Real.cos y = -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  calc Real.cos x - Real.cos y
      = Real.cos ((x + y) / 2 + (x - y) / 2) - Real.cos ((x + y) / 2 - (x - y) / 2) := by
        congr 2 <;> ring
    _ = -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
        rw [Real.cos_add, Real.cos_sub]; ring

private lemma abs_cos_sub_cos_ge_sq {x y : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) (hy0 : 0 ≤ y) (hypi : y ≤ Real.pi) :
    (1 / 8 : ℝ) * (x - y) ^ 2 ≤ |Real.cos x - Real.cos y| := by
  rw [real_cos_sub_cos, abs_mul, abs_mul, abs_neg, Nat.abs_ofNat]
  let d : ℝ := |x - y| / 2; have hd0 : 0 ≤ d := by positivity
  have hdpi : d ≤ Real.pi / 2 := by
    have : |x - y| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩; dsimp only [d]; linarith
  have hsin_d : |x - y| / Real.pi ≤ Real.sin d := by
    have h1 := Real.mul_le_sin hd0 hdpi; dsimp only [d] at h1 ⊢
    calc |x - y| / Real.pi = 2 / Real.pi * (|x - y| / 2) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (|x - y| / 2) := h1
  have hsin_diff : |x - y| / Real.pi ≤ |Real.sin ((x - y) / 2)| := by
    rcases le_or_gt y x with hle | hgt
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      simpa [d, abs_of_nonneg (sub_nonneg.mpr hle)] using hsin_d
    · rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      simpa [d, abs_of_neg (sub_neg.mpr hgt)] using hsin_d
  have hsum_lo : d ≤ (x + y) / 2 := by
    dsimp only [d]; rcases le_or_gt y x with hle | hgt <;>
      [rw [abs_of_nonneg (sub_nonneg.mpr hle)]; rw [abs_of_neg (sub_neg.mpr hgt)]] <;> linarith
  have hsum_hi : (x + y) / 2 ≤ Real.pi - d := by
    dsimp only [d]; rcases le_or_gt y x with hle | hgt <;>
      [rw [abs_of_nonneg (sub_nonneg.mpr hle)]; rw [abs_of_neg (sub_neg.mpr hgt)]] <;> linarith
  have hsin_sum : |x - y| / Real.pi ≤ |Real.sin ((x + y) / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    refine hsin_d.trans ?_
    rcases le_or_gt ((x + y) / 2) (Real.pi / 2) with hhalf | hhalf
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hsum_lo
    · rw [← Real.sin_pi_sub ((x + y) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hpi4 := Real.pi_lt_four; have hpi_pos := Real.pi_pos
  have hprod : 2 * (|x - y| / Real.pi) * (|x - y| / Real.pi) ≤
      2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
    calc 2 * (|x - y| / Real.pi) * (|x - y| / Real.pi)
        = 2 * ((|x - y| / Real.pi) * (|x - y| / Real.pi)) := by ring
      _ ≤ 2 * (|Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsin_sum hsin_diff (by positivity) (by positivity)) zero_le_two
      _ = 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by ring
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith
  have hbound : (1 / 8 : ℝ) * (x - y) ^ 2 ≤ 2 * (|x - y| / Real.pi) * (|x - y| / Real.pi) := by
    calc (1 / 8 : ℝ) * (x - y) ^ 2
        = (1 / 8 : ℝ) * |x - y| ^ 2 := by rw [sq_abs]
      _ ≤ 2 * |x - y| ^ 2 / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpi_pos)]; nlinarith [sq_nonneg |x - y|]
      _ = 2 * (|x - y| / Real.pi) * (|x - y| / Real.pi) := by ring
  exact hbound.trans hprod

private lemma abs_cos_sub_cos_ge_linear {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx_lo : 1 / (6 * (n : ℝ)) ≤ x) (hx_hi : x ≤ Real.pi - 1 / (6 * (n : ℝ)))
    (hy_lo : 1 / (6 * (n : ℝ)) ≤ y) (hy_hi : y ≤ Real.pi - 1 / (6 * (n : ℝ))) :
    1 / (24 * (n : ℝ)) * |x - y| ≤ |Real.cos x - Real.cos y| := by
  rw [real_cos_sub_cos, abs_mul, abs_mul, abs_neg, Nat.abs_ofNat]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6 : (0 : ℝ) ≤ 1 / (6 * (n : ℝ)) := by positivity
  have hpi4 := Real.pi_lt_four; have hpi_pos := Real.pi_pos
  let d : ℝ := |x - y| / 2; have hd0 : 0 ≤ d := by positivity
  have habs_pi : |x - y| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdpi : d ≤ Real.pi / 2 := by dsimp only [d]; linarith
  have hsin_diff : |x - y| / 4 ≤ |Real.sin ((x - y) / 2)| := by
    have h1 := Real.mul_le_sin hd0 hdpi
    have h2 : |x - y| / 4 ≤ 2 / Real.pi * d := by
      dsimp only [d]
      have hmul :
          |x - y| / 4 * (4 * Real.pi) ≤ (2 / Real.pi * (|x - y| / 2)) * (4 * Real.pi) := by
        have hlhs : |x - y| / 4 * (4 * Real.pi) = |x - y| * Real.pi := by ring
        have hrhs : (2 / Real.pi * (|x - y| / 2)) * (4 * Real.pi) = 4 * |x - y| := by
          field_simp [Real.pi_ne_zero]
        rw [hlhs, hrhs]
        nlinarith [abs_nonneg (x - y)]
      exact le_of_mul_le_mul_right hmul (by positivity)
    rcases le_or_gt y x with hle | hgt
    · have hle_pi : (x - y) / 2 ≤ Real.pi := by linarith [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle_pi)]
      have hd_eq : d = (x - y) / 2 := by dsimp only [d]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hd_eq] at h1 h2; linarith
    · have hle_pi : (y - x) / 2 ≤ Real.pi := by linarith [abs_of_neg (sub_neg.mpr hgt)]
      rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle_pi)]
      have hd_eq : d = (y - x) / 2 := by dsimp only [d]; rw [abs_of_neg (sub_neg.mpr hgt)]; ring
      rw [hd_eq] at h1 h2; linarith
  have hsixth_le : 1 / (6 * (n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_gt_three]
  have hsin_sixth : 1 / (12 * (n : ℝ)) ≤ Real.sin (1 / (6 * (n : ℝ))) := by
    have h1 := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ 1 / (6 * (n : ℝ))) hsixth_le
    have h2 : 1 / (12 * (n : ℝ)) ≤ 2 / Real.pi * (1 / (6 * (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity)]
      have hrhs : 2 / Real.pi * (1 / (6 * (n : ℝ))) * (12 * (n : ℝ)) = 4 / Real.pi := by
        field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
      rw [hrhs, one_le_div hpi_pos]; linarith
    exact h2.trans h1
  have hsin_sum : 1 / (12 * (n : ℝ)) ≤ |Real.sin ((x + y) / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    refine hsin_sixth.trans ?_
    rcases le_or_gt ((x + y) / 2) (Real.pi / 2) with hhalf | hhalf
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith : -(Real.pi / 2) ≤ 1 / (6 * (n : ℝ))) hhalf (by linarith)
    · rw [← Real.sin_pi_sub ((x + y) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith : -(Real.pi / 2) ≤ 1 / (6 * (n : ℝ))) (by linarith) (by linarith)
  have hprod : 2 * (1 / (12 * (n : ℝ))) * (|x - y| / 4) ≤
      2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
    calc 2 * (1 / (12 * (n : ℝ))) * (|x - y| / 4)
        = 2 * ((1 / (12 * (n : ℝ))) * (|x - y| / 4)) := by ring
      _ ≤ 2 * (|Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsin_sum hsin_diff (by positivity) (by positivity)) zero_le_two
      _ = 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by ring
  linarith [show 1 / (24 * (n : ℝ)) * |x - y| = 2 * (1 / (12 * (n : ℝ))) * (|x - y| / 4) by ring]

private lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 2 := by
  suffices h : ∀ M : ℕ, (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤
      2 - 1 / (M : ℝ) by
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith [h N]
  intro M; induction M with
  | zero => simp
  | succ M ih =>
    cases M with
    | zero => norm_num
    | succ M =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1)]
      have hstep : 1 / (((M + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) := by
        push_cast
        have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (M : ℝ) + 1 + 1 := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
        have hlhs : 1 * (((M : ℝ) + 1) * ((M : ℝ) + 1 + 1)) =
            ((M : ℝ) + 1) * ((M : ℝ) + 1 + 1) := by ring
        have hrhs : (1 * ((M : ℝ) + 1 + 1) - ((M : ℝ) + 1) * 1) * ((M : ℝ) + 1 + 1) ^ 2 =
            ((M : ℝ) + 1 + 1) * ((M : ℝ) + 1 + 1) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right (by linarith) h2.le
      linarith

private lemma prod_perturb_bound {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ k ∈ S, a k ≠ 0) (hsum : (∑ k ∈ S, |b k - a k| / |a k|) ≤ 1 / 4) :
    |∏ k ∈ S, b k - ∏ k ∈ S, a k| ≤
      2 * (∑ k ∈ S, |b k - a k| / |a k|) * ∏ k ∈ S, |a k| := by
  classical
  have hrel : |∏ k ∈ S, (b k / a k) - 1| ≤ 2 * (∑ k ∈ S, |b k - a k| / |a k|) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      have hak : a k ≠ 0 := ha k (Finset.mem_insert_self k S)
      have haS : ∀ j ∈ S, a j ≠ 0 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have hsum_nonneg : 0 ≤ ∑ j ∈ S, |b j - a j| / |a j| :=
        Finset.sum_nonneg fun j _ ↦ by positivity
      have hdk_nonneg : 0 ≤ |b k - a k| / |a k| := by positivity
      rw [Finset.sum_insert hk] at hsum; have ih' := ih haS (by linarith)
      set x : ℝ := b k / a k - 1; set y : ℝ := ∏ j ∈ S, (b j / a j) - 1
      have hx_abs : |x| = |b k - a k| / |a k| := by dsimp only [x]; rw [div_sub_one hak, abs_div]
      rw [show (b k / a k) * (∏ j ∈ S, (b j / a j)) - 1 = x + y + x * y by
        dsimp only [x, y]; ring]
      have htri1 := abs_add_le (x + y) (x * y); have htri2 := abs_add_le x y
      rw [abs_mul, hx_abs] at htri1; rw [hx_abs] at htri2; nlinarith
  have hprod_eq : (∏ k ∈ S, b k) - (∏ k ∈ S, a k) =
      (∏ k ∈ S, a k) * ((∏ k ∈ S, (b k / a k)) - 1) := by
    rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]
    exact congrArg (fun x ↦ x - ∏ k ∈ S, a k)
      (Finset.prod_congr rfl fun k hk ↦ (mul_div_cancel₀ (b k) (ha k hk)).symm)
  rw [hprod_eq, abs_mul, Finset.abs_prod, mul_comm (∏ k ∈ S, |a k|)]
  exact mul_le_mul_of_nonneg_right hrel (Finset.prod_nonneg fun k _ ↦ abs_nonneg _)

private lemma abs_coeff_le_sup_unit_circle {N : ℕ} (hN : 1 ≤ N) {D : ℝ[X]}
    (hD_deg : D.natDegree < N) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ θ : ℝ, ‖aeval (Complex.exp ((θ : ℂ) * Complex.I)) D‖ ≤ M) (j : ℕ) :
    |D.coeff j| ≤ M := by
  by_cases hj : N ≤ j
  · rw [coeff_eq_zero_of_natDegree_lt (hD_deg.trans_le hj), abs_zero]; exact hM0
  · push Not at hj
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let ζ : ℂ := Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_pow : ∀ m : ℕ,
        ζ ^ m = Complex.exp ((((m : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) :=
      fun m ↦ by dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hζ_N : ζ ^ N = 1 := by
      rw [hζ_pow N, mul_div_cancel₀ _ hN0]; push_cast; exact Complex.exp_two_pi_mul_I
    have hsum_id :
        (∑ m ∈ Finset.range N, aeval (ζ ^ m) D * ζ ^ (m * (N - j))) =
          (N : ℂ) * (D.coeff j : ℂ) := by
      have hev : ∀ m : ℕ, aeval (ζ ^ m) D = ∑ r ∈ Finset.range N, (D.coeff r : ℂ) * (ζ ^ m) ^ r :=
        fun m ↦ by rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℝ ℂ) hD_deg]; rfl
      simp_rw [hev, Finset.sum_mul]; rw [Finset.sum_comm]
      have hinner : ∀ r ∈ Finset.range N,
          (∑ m ∈ Finset.range N, (D.coeff r : ℂ) * (ζ ^ m) ^ r * ζ ^ (m * (N - j))) =
            if r = j then (N : ℂ) * (D.coeff j : ℂ) else 0 := by
        intro r hr; have hr_lt : r < N := Finset.mem_range.mp hr
        let w : ℂ := ζ ^ (r + (N - j))
        have hterm : ∀ m : ℕ,
            (D.coeff r : ℂ) * (ζ ^ m) ^ r * ζ ^ (m * (N - j)) = (D.coeff r : ℂ) * w ^ m :=
          fun m ↦ by
            dsimp only [w]; rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
        simp_rw [hterm, ← Finset.mul_sum]
        by_cases hrj : r = j
        · subst hrj; have hw1 : w = 1 := by dsimp only [w]; rw [Nat.add_sub_of_le hj.le, hζ_N]
          simp [hw1, mul_comm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hrj h).elim)]
          have hwN : w ^ N = 1 := by
            dsimp only [w]; rw [← pow_mul, Nat.mul_comm, pow_mul, hζ_N, one_pow]
          have hw_ne1 : w ≠ 1 := by
            dsimp only [w]; rw [hζ_pow (r + (N - j)), Ne, Complex.exp_eq_one_iff]; rintro ⟨q, hq⟩
            have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
            have hmul : (2 * Real.pi * Complex.I : ℂ) *
                ((((r + (N - j) : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) =
                (2 * Real.pi * Complex.I : ℂ) * ((q : ℝ) : ℂ) := by
              push_cast at hq ⊢; linear_combination hq
            have hreal : ((r + (N - j) : ℕ) : ℝ) / (N : ℝ) = (q : ℝ) :=
              Complex.ofReal_injective (mul_left_cancel₀ h2pi hmul)
            rw [div_eq_iff hN0] at hreal
            have hint : ((r + (N - j) : ℕ) : ℤ) = q * (N : ℤ) := by exact_mod_cast hreal
            have hbound : (1 : ℤ) ≤ ((r + (N - j) : ℕ) : ℤ) ∧
                ((r + (N - j) : ℕ) : ℤ) < 2 * (N : ℤ) := by omega
            rcases (by omega : q ≤ 0 ∨ q = 1 ∨ 2 ≤ q) with hq0 | rfl | hq2
            · nlinarith [show (0 : ℤ) < (N : ℤ) by omega]
            · omega
            · nlinarith [show (0 : ℤ) < (N : ℤ) by omega]
          rw [geom_sum_eq hw_ne1, hwN, sub_self, zero_div, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp [hj]
    have hnorm : (N : ℝ) * |D.coeff j| ≤ (N : ℝ) * M := by
      have h1 : ‖(N : ℂ) * (D.coeff j : ℂ)‖ = (N : ℝ) * |D.coeff j| := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1, ← hsum_id]
      calc ‖∑ m ∈ Finset.range N, aeval (ζ ^ m) D * ζ ^ (m * (N - j))‖
          ≤ ∑ m ∈ Finset.range N, ‖aeval (ζ ^ m) D * ζ ^ (m * (N - j))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range N, M := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, hζ_pow]
            exact hM ((m : ℝ) * (2 * Real.pi / (N : ℝ)))
        _ = (N : ℝ) * M := by simp
    exact le_of_mul_le_mul_left hnorm (Nat.cast_pos.mpr (by omega))

private lemma interlacingAngle_Ioo_margin {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (k.1 : ℝ) * Real.pi / (n : ℝ) + 1 / (3 * (n : ℝ)) < interlacingAngle n hn k ∧
      interlacingAngle n hn k < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - 1 / (3 * (n : ℝ)) := by
  have hk := interlacingAngle_mem_Ioo hn k
  have hd1 := inv_three_mul_lt_abs_interlacingAngle_sub_grid hn k k.1
  have hd2 := inv_three_mul_lt_abs_interlacingAngle_sub_grid hn k (k.1 + 1)
  rw [abs_of_pos (sub_pos.mpr hk.1)] at hd1; rw [abs_of_neg (sub_neg.mpr hk.2), neg_sub] at hd2
  exact ⟨by linarith, by linarith⟩

private lemma interlacingAngle_zero_pi_margin {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    1 / (3 * (n : ℝ)) < interlacingAngle n hn k ∧
      interlacingAngle n hn k < Real.pi - 1 / (3 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk := interlacingAngle_Ioo_margin hn k
  have hnonneg : (0 : ℝ) ≤ (k.1 : ℝ) * Real.pi / (n : ℝ) := by positivity
  refine ⟨lt_of_le_of_lt (by linarith) hk.1, hk.2.trans_le ?_⟩
  have hle : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]; have : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.2
    nlinarith [Real.pi_pos]
  linarith

private lemma norm_eval_prod_cos_exp_I {n : ℕ} (φ : Fin n → ℝ) (t : ℝ) :
    ‖aeval (Complex.exp ((t : ℂ) * Complex.I))
      (∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (φ k)) * X + 1))‖ =
    (2 : ℝ) ^ n * |∏ k : Fin n, (Real.cos t - Real.cos (φ k))| := by
  rw [map_prod]; simp_rw [eval_quad_cos_exp_I]; rw [Finset.prod_mul_distrib, norm_mul, norm_prod]
  have h1 : (∏ _k : Fin n, ‖Complex.exp ((t : ℂ) * Complex.I)‖) = 1 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul,
    abs_of_pos (by positivity)]

private lemma interlacing_full_prod_le {n : ℕ} (hn : 2 ≤ n) (m : Fin n) (x : ℝ) :
    (2 : ℝ) ^ n * |Real.cos x - Real.cos (interlacingAngle n hn m)| *
      (∏ k ∈ Finset.univ.erase m, |Real.cos x - Real.cos (interlacingAngle n hn k)|) ≤ 3 := by
  have hev_h := trigRecipPoly_interlacing_bound hn x
  have hnorm_h : ‖aeval (Complex.exp ((x : ℂ) * Complex.I)) (interlacingPoly n)‖ =
      (2 : ℝ) ^ n * |∏ k : Fin n, (Real.cos x - Real.cos (interlacingAngle n hn k))| := by
    rw [interlacingPoly_eq_prod hn]; exact norm_eval_prod_cos_exp_I _ x
  have hnorm_eq : ‖aeval (Complex.exp ((x : ℂ) * Complex.I)) (interlacingPoly n)‖ =
      |trigRecipPoly n (interlacingPoly n) x| := by
    rw [aeval_exp_I_eq_mul_trigRecipPoly hn (interlacingPoly_monic hn)
      (interlacingPoly_natDegree hn) (interlacingPoly_reverse hn) x,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), abs_mul, Finset.abs_prod]
    at hnorm_h
  linarith [hnorm_eq ▸ hnorm_h]

private lemma interlacing_deleted_prod_le {n : ℕ} (hn : 2 ≤ n) (m : Fin n)
    {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    (2 : ℝ) ^ n * (∏ k ∈ Finset.univ.erase m,
      |Real.cos t - Real.cos (interlacingAngle n hn k)|) ≤ 864 * (n : ℝ) ^ 2 := by
  let η : Fin n → ℝ := interlacingAngle n hn; let S : Finset (Fin n) := Finset.univ.erase m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3_pos : (0 : ℝ) ≤ 1 / (3 * (n : ℝ)) := by positivity
  have h6_pos : (0 : ℝ) ≤ 1 / (6 * (n : ℝ)) := by positivity
  let P_del : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos x - Real.cos (η k)|
  have hP_del_cont : Continuous P_del := by dsimp only [P_del]; fun_prop
  have haway : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, x ≠ η m → P_del x ≤ 864 * (n : ℝ) ^ 2 := by
    rintro x ⟨hx0', hxpi'⟩ hne_x; have hfull := interlacing_full_prod_le hn m x
    have hm_bd := interlacingAngle_zero_pi_margin hn m
    by_cases hfar : 1 / (6 * (n : ℝ)) ≤ |x - η m|
    · have hcos_lb := abs_cos_sub_cos_ge_sq (x := x) (y := η m) hx0' hxpi'
        (by dsimp only [η]; linarith [hm_bd.1])
        (by dsimp only [η]; linarith [hm_bd.2])
      have hlb : 1 / (288 * (n : ℝ) ^ 2) ≤ |Real.cos x - Real.cos (η m)| := by
        have h1 : (1 / (6 * (n : ℝ))) ^ 2 ≤ |x - η m| ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (6 * (n : ℝ))), abs_abs]; exact hfar)
        rw [sq_abs] at h1
        linarith [show 1 / (288 * (n : ℝ) ^ 2) = (1 / 8 : ℝ) * (1 / (6 * (n : ℝ))) ^ 2 by ring]
      have hmul : (1 / (288 * (n : ℝ) ^ 2)) * P_del x ≤ 3 := by
        dsimp only [P_del]
        have hnonneg : 0 ≤ (2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos x - Real.cos (η k)| := by positivity
        nlinarith
      have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 1 / (288 * (n : ℝ) ^ 2))).mpr hmul
      have hrhs : 3 / (1 / (288 * (n : ℝ) ^ 2)) = 864 * (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; norm_num
      linarith
    · push Not at hfar; dsimp only [η] at hfar
      have h36 : 1 / (3 * (n : ℝ)) = 2 * (1 / (6 * (n : ℝ))) := by ring
      have hcos_lin := abs_cos_sub_cos_ge_linear (by omega : 1 ≤ n) (x := x) (y := η m)
        (by linarith [(abs_lt.mp hfar).1, hm_bd.1, h36])
        (by linarith [(abs_lt.mp hfar).2, hm_bd.2, h36])
        (by linarith [hm_bd.1])
        (by linarith [hm_bd.2])
      let g := trigRecipPoly n (interlacingPoly n)
      have hg_le : |g x| ≤ (3 * (n : ℝ)) * |x - η m| := by
        have h := trigRecipPoly_interlacing_lip hn x (η m)
        change |g x - g (η m)| ≤ (3 * (n : ℝ)) * |x - η m| at h
        dsimp only [g, η] at h
        rw [trigRecipPoly_interlacingAngle_eq_zero, sub_zero] at h
        exact h
      have hnorm_eq : |g x| = (2 : ℝ) ^ n * |Real.cos x - Real.cos (η m)| *
          ∏ k ∈ S, |Real.cos x - Real.cos (η k)| := by
        have h1 : ‖aeval (Complex.exp ((x : ℂ) * Complex.I)) (interlacingPoly n)‖ = |g x| := by
          rw [aeval_exp_I_eq_mul_trigRecipPoly hn (interlacingPoly_monic hn)
            (interlacingPoly_natDegree hn) (interlacingPoly_reverse hn) x,
            norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : ‖aeval (Complex.exp ((x : ℂ) * Complex.I)) (interlacingPoly n)‖ =
            (2 : ℝ) ^ n * |∏ k : Fin n, (Real.cos x - Real.cos (η k))| := by
          rw [interlacingPoly_eq_prod hn]; exact norm_eval_prod_cos_exp_I η x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), abs_mul,
          Finset.abs_prod] at h2; linarith
      have hmul_le : (1 / (24 * (n : ℝ)) * |x - η m|) * P_del x ≤ (3 * (n : ℝ)) * |x - η m| := by
        dsimp only [P_del]
        have hnonneg : 0 ≤ (2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos x - Real.cos (η k)| := by positivity
        calc (1 / (24 * (n : ℝ)) * |x - η m|) *
              ((2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos x - Real.cos (η k)|)
            ≤ |Real.cos x - Real.cos (η m)| *
                ((2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos x - Real.cos (η k)|) :=
              mul_le_mul_of_nonneg_right hcos_lin hnonneg
          _ = |g x| := by rw [hnorm_eq]; ring
          _ ≤ (3 * (n : ℝ)) * |x - η m| := hg_le
      have hcancel : (1 / (24 * (n : ℝ))) * P_del x ≤ 3 * (n : ℝ) := by
        rw [show (1 / (24 * (n : ℝ)) * |x - η m|) * P_del x =
          ((1 / (24 * (n : ℝ))) * P_del x) * |x - η m| by ring] at hmul_le
        exact le_of_mul_le_mul_right hmul_le (abs_pos.mpr (sub_ne_zero.mpr hne_x))
      have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 1 / (24 * (n : ℝ)))).mpr hcancel
      have hrhs : (3 * (n : ℝ)) / (1 / (24 * (n : ℝ))) = 72 * (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      exact hdiv.trans (hrhs.le.trans (by nlinarith [sq_nonneg (n : ℝ)]))
  by_cases ht_eq : t = η m
  · rw [ht_eq]; let seq : ℕ → ℝ := fun r ↦ η m + 1 / ((r : ℝ) + 6 * (n : ℝ))
    have htend_seq : Tendsto seq atTop (nhds (η m)) := by
      have h0 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 6 * (n : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using (tendsto_const_nhds (x := η m)).add h0
    refine le_of_tendsto (hP_del_cont.continuousAt.tendsto.comp htend_seq) ?_
    filter_upwards with r; have hpos_r : (0 : ℝ) < 1 / ((r : ℝ) + 6 * (n : ℝ)) := by positivity
    have hle1 : 1 / ((r : ℝ) + 6 * (n : ℝ)) ≤ 1 / (3 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
    refine haway (seq r) ⟨?_, ?_⟩ (by dsimp only [seq]; linarith) <;>
      dsimp only [seq, η] <;> linarith [(interlacingAngle_zero_pi_margin hn m).1,
        (interlacingAngle_zero_pi_margin hn m).2]
  · exact haway t ⟨ht0, htpi⟩ ht_eq

private lemma norm_eval_perturbed_sub_interlacing_le {n : ℕ} (hn : 2 ≤ n)
    {ψ : Fin n → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / (3000 * (n : ℝ) ^ 2))
    (hψ : ∀ k : Fin n, |ψ k - interlacingAngle n hn k| ≤ ε) (θ : ℝ) :
    ‖aeval (Complex.exp ((θ : ℂ) * Complex.I))
        (∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1) - interlacingPoly n)‖ ≤
      3000 * (n : ℝ) ^ 2 * ε := by
  let η : Fin n → ℝ := interlacingAngle n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_norm :
      ‖aeval (Complex.exp ((θ : ℂ) * Complex.I))
        (∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1) - interlacingPoly n)‖ =
      (2 : ℝ) ^ n * |(∏ k : Fin n, (Real.cos θ - Real.cos (ψ k))) -
        (∏ k : Fin n, (Real.cos θ - Real.cos (η k)))| := by
    rw [map_sub, interlacingPoly_eq_prod hn, map_prod, map_prod]; simp_rw [eval_quad_cos_exp_I]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← mul_sub, norm_mul]
    have h1 : ‖∏ _k : Fin n, Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_prod]; simp [Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul, ← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
  let t : ℝ := Real.arccos (Real.cos θ)
  have ht0 : 0 ≤ t := Real.arccos_nonneg _; have htpi : t ≤ Real.pi := Real.arccos_le_pi _
  rw [hdiff_norm, ← Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]
  let mRaw : ℕ := Nat.floor ((n : ℝ) * t / Real.pi)
  let m : Fin n := ⟨min mRaw (n - 1), by omega⟩
  have ht_grid_lo : (m.1 : ℝ) * Real.pi / (n : ℝ) ≤ t := by
    have hle_mRaw : (m.1 : ℝ) ≤ (mRaw : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
    have hfloor : (mRaw : ℝ) ≤ (n : ℝ) * t / Real.pi := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hn_pos]
    have h1 : (m.1 : ℝ) * Real.pi ≤ ((n : ℝ) * t / Real.pi) * Real.pi := by
      nlinarith [Real.pi_pos]
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero, mul_comm (n : ℝ) t] at h1
  have ht_grid_hi : t ≤ ((m.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    by_cases hcap : mRaw < n - 1
    · rw [show m.1 = mRaw from Nat.min_eq_left (by omega), le_div_iff₀ hn_pos]
      have hlt : (n : ℝ) * t / Real.pi < ((mRaw + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one ((n : ℝ) * t / Real.pi)
      have h1 : ((n : ℝ) * t / Real.pi) * Real.pi ≤ ((mRaw + 1 : ℕ) : ℝ) * Real.pi := by
        nlinarith [Real.pi_pos]
      rwa [div_mul_cancel₀ _ Real.pi_ne_zero, mul_comm (n : ℝ) t] at h1
    · have hm_eq : m.1 + 1 = n := by
        have : min mRaw (n - 1) = n - 1 := Nat.min_eq_right (by omega); dsimp only [m]; omega
      rw [hm_eq, mul_div_cancel_left₀ _ hn_pos.ne']; exact htpi
  let S : Finset (Fin n) := Finset.univ.erase m
  have hsep_other : ∀ k ∈ S,
      ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 / (72 * (n : ℝ) ^ 2) ≤ |Real.cos t - Real.cos (η k)| ∧
        |Real.cos t - Real.cos (η k)| ≠ 0 := by
    intro k hk; have hne_km : k.1 ≠ m.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hk_bounds := interlacingAngle_Ioo_margin hn k
    have hpi_gt : (1 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_three]
    have hgap : ∀ a b : ℕ, b + 1 ≤ a →
        ((a : ℝ) - (b : ℝ)) / (3 * (n : ℝ)) ≤
          (a : ℝ) * Real.pi / (n : ℝ) - ((b + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) +
            1 / (3 * (n : ℝ)) := by
      intro a b hab
      rw [show (a : ℝ) - (b : ℝ) = ((a - (b + 1) : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hab]; push_cast; ring, add_div]
      have hmul_pi : ((a - (b + 1) : ℕ) : ℝ) / (3 * (n : ℝ)) ≤
          ((a - (b + 1) : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have h1 := mul_le_mul_of_nonneg_right hpi_gt
          (by positivity : (0 : ℝ) ≤ ((a - (b + 1) : ℕ) : ℝ) * (n : ℝ))
        have h2 : ((a - (b + 1) : ℕ) : ℝ) * Real.pi * (3 * (n : ℝ)) =
            3 * Real.pi * (((a - (b + 1) : ℕ) : ℝ) * (n : ℝ)) := by ring
        linarith
      have hgrid_diff : ((a - (b + 1) : ℕ) : ℝ) * Real.pi / (n : ℝ) =
          (a : ℝ) * Real.pi / (n : ℝ) - ((b + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
        rw [Nat.cast_sub hab]; push_cast; ring
      linarith
    have hdist : |(k.1 : ℝ) - (m.1 : ℝ)| / (3 * (n : ℝ)) ≤ |t - η k| := by
      rcases Nat.lt_or_gt_of_ne hne_km with hlt | hgt
      · have hdiff_ge : ((m.1 : ℝ) - (k.1 : ℝ)) / (3 * (n : ℝ)) ≤ t - η k := by
          dsimp only [η]; linarith [hgap m.1 k.1 (by omega), hk_bounds.2, ht_grid_lo]
        rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt : (k.1 : ℝ) < (m.1 : ℝ))), neg_sub]
        exact hdiff_ge.trans (le_abs_self _)
      · have hdiff_ge : ((k.1 : ℝ) - (m.1 : ℝ)) / (3 * (n : ℝ)) ≤ η k - t := by
          dsimp only [η]; linarith [hgap k.1 m.1 (by omega), hk_bounds.1, ht_grid_hi]
        rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt : (m.1 : ℝ) < (k.1 : ℝ)))]
        exact hdiff_ge.trans (by rw [show η k - t = -(t - η k) by ring]; exact neg_le_abs _)
    have hηk_bd := interlacingAngle_zero_pi_margin hn k
    have hηk_le_pi : η k ≤ Real.pi := by
      have : (0 : ℝ) ≤ 1 / (3 * (n : ℝ)) := by positivity
      dsimp only [η]; linarith [hηk_bd.2]
    have hcos_sq := abs_cos_sub_cos_ge_sq ht0 htpi
      (le_of_lt (lt_of_le_of_lt (by positivity) hηk_bd.1)) hηk_le_pi
    have h1 : (|(k.1 : ℝ) - (m.1 : ℝ)| / (3 * (n : ℝ))) ^ 2 ≤ |t - η k| ^ 2 := by
      nlinarith [show 0 ≤ |(k.1 : ℝ) - (m.1 : ℝ)| / (3 * (n : ℝ)) by positivity]
    rw [div_pow, sq_abs, sq_abs] at h1
    have hsq_ge :
        ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 / (72 * (n : ℝ) ^ 2) ≤ (1 / 8 : ℝ) * (t - η k) ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans_eq' (by ring)
    have hpos_sq : 0 < ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 / (72 * (n : ℝ) ^ 2) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne_km))) (by positivity)
    exact ⟨hsq_ge.trans hcos_sq, (hpos_sq.trans_le (hsq_ge.trans hcos_sq)).ne'⟩
  have hsum_inv :
      (∑ k ∈ S, |(Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k))| /
        |Real.cos t - Real.cos (η k)|) ≤ 288 * (n : ℝ) ^ 2 * ε := by
    have hterm_le : ∀ k ∈ S,
        |(Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k))| /
          |Real.cos t - Real.cos (η k)| ≤ 72 * (n : ℝ) ^ 2 * ε / ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 := by
      intro k hk
      have hnum : |(Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k))| ≤ ε := by
        rw [show (Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k)) =
          Real.cos (η k) - Real.cos (ψ k) by ring, abs_sub_comm]
        exact (Real.abs_cos_sub_cos_le (ψ k) (η k)).trans (hψ k)
      have hne_km : (k.1 : ℝ) - (m.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)))
      refine (div_le_div₀ hε0 hnum (div_pos (sq_pos_of_ne_zero hne_km) (by positivity))
        (hsep_other k hk).1).trans_eq ?_
      field_simp [hne_km, hn_pos.ne']
    let S_lo : Finset (Fin n) := S.filter (fun k ↦ k.1 < m.1)
    let S_hi : Finset (Fin n) := S.filter (fun k ↦ m.1 < k.1)
    have hunion : S = S_lo ∪ S_hi := by
      ext k; simp only [S, S_lo, S_hi, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hne ↦ ?_, by rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne⟩
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact Or.inl ⟨hne, hlt⟩
      · exact Or.inr ⟨hne, hgt⟩
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
    have hlo_le : (∑ k ∈ S_lo, (1 : ℝ) / ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (s := S_lo.image (fun k ↦ m.1 - k.1))
        (fun r hr ↦ ?_) (fun _ _ _ ↦ by positivity)).trans_eq' ?_ |>.trans (sum_inv_sq_le_two n)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
        have hlt : k.1 < m.1 := (Finset.mem_filter.mp hk).2; rw [Finset.mem_Icc]; omega
      · rw [Finset.sum_image (fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.cast_sub ((Finset.mem_filter.mp hk).2.le)]; ring
    have hhi_le : (∑ k ∈ S_hi, (1 : ℝ) / ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (s := S_hi.image (fun k ↦ k.1 - m.1))
        (fun r hr ↦ ?_) (fun _ _ _ ↦ by positivity)).trans_eq' ?_ |>.trans (sum_inv_sq_le_two n)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
        have hgt : m.1 < k.1 := (Finset.mem_filter.mp hk).2; rw [Finset.mem_Icc]; omega
      · rw [Finset.sum_image (fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.cast_sub ((Finset.mem_filter.mp hk).2.le)]
    calc ∑ k ∈ S, |(Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k))| /
            |Real.cos t - Real.cos (η k)|
        ≤ ∑ k ∈ S, 72 * (n : ℝ) ^ 2 * ε / ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (72 * (n : ℝ) ^ 2 * ε) * ∑ k ∈ S, (1 : ℝ) / ((k.1 : ℝ) - (m.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (72 * (n : ℝ) ^ 2 * ε) * 4 := by gcongr; rw [hunion, Finset.sum_union hdisj]; linarith
      _ = 288 * (n : ℝ) ^ 2 * ε := by ring
  have hsum_quarter :
      (∑ k ∈ S, |(Real.cos t - Real.cos (ψ k)) - (Real.cos t - Real.cos (η k))| /
        |Real.cos t - Real.cos (η k)|) ≤ 1 / 4 := by
    refine hsum_inv.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hε_le (by positivity : (0 : ℝ) ≤ 288 * (n : ℝ) ^ 2)
    have hsimp : 288 * (n : ℝ) ^ 2 * (1 / (3000 * (n : ℝ) ^ 2)) = 288 / 3000 := by
      field_simp [pow_ne_zero 2 hn_pos.ne']
    linarith
  have hdel_le := interlacing_deleted_prod_le hn m ht0 htpi
  have hfull_h := interlacing_full_prod_le hn m t
  have hprod_S := prod_perturb_bound S
    (fun k ↦ Real.cos t - Real.cos (η k)) (fun k ↦ Real.cos t - Real.cos (ψ k))
    (fun k hk h ↦ (hsep_other k hk).2 (by rw [h, abs_zero])) hsum_quarter
  have hnonneg_S : 0 ≤ ∏ k ∈ S, |Real.cos t - Real.cos (η k)| :=
    Finset.prod_nonneg fun k _ ↦ abs_nonneg _
  have hprod_S_le :
      |(∏ k ∈ S, (Real.cos t - Real.cos (ψ k))) - (∏ k ∈ S, (Real.cos t - Real.cos (η k)))| ≤
        (576 * (n : ℝ) ^ 2 * ε) * ∏ k ∈ S, |Real.cos t - Real.cos (η k)| := by
    refine hprod_S.trans ?_; nlinarith [hsum_inv]
  have hm_diff_le : |Real.cos (η m) - Real.cos (ψ m)| ≤ ε := by
    rw [abs_sub_comm]; exact (Real.abs_cos_sub_cos_le (ψ m) (η m)).trans (hψ m)
  have hm_fac_le : |Real.cos t - Real.cos (ψ m)| ≤ |Real.cos t - Real.cos (η m)| + ε := by
    rw [show Real.cos t - Real.cos (ψ m) =
      (Real.cos t - Real.cos (η m)) + (Real.cos (η m) - Real.cos (ψ m)) by ring]
    linarith [abs_add_le (Real.cos t - Real.cos (η m)) (Real.cos (η m) - Real.cos (ψ m))]
  rw [show (∏ k : Fin n, (Real.cos t - Real.cos (ψ k))) -
      (∏ k : Fin n, (Real.cos t - Real.cos (η k))) =
    (Real.cos t - Real.cos (ψ m)) *
      ((∏ k ∈ S, (Real.cos t - Real.cos (ψ k))) - (∏ k ∈ S, (Real.cos t - Real.cos (η k)))) +
    (Real.cos (η m) - Real.cos (ψ m)) * ∏ k ∈ S, (Real.cos t - Real.cos (η k)) by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]; ring]
  have htri := abs_add_le
    ((Real.cos t - Real.cos (ψ m)) *
      ((∏ k ∈ S, (Real.cos t - Real.cos (ψ k))) - (∏ k ∈ S, (Real.cos t - Real.cos (η k)))))
    ((Real.cos (η m) - Real.cos (ψ m)) * ∏ k ∈ S, (Real.cos t - Real.cos (η k)))
  rw [abs_mul, abs_mul, Finset.abs_prod] at htri
  have hterm1 : (2 : ℝ) ^ n * (|Real.cos t - Real.cos (ψ m)| *
        |(∏ k ∈ S, (Real.cos t - Real.cos (ψ k))) -
          (∏ k ∈ S, (Real.cos t - Real.cos (η k)))|) ≤
      (576 * (n : ℝ) ^ 2 * ε) * 3 + (576 * (n : ℝ) ^ 2 * ε) * ε * (864 * (n : ℝ) ^ 2) := by
    have h1 := mul_le_mul hm_fac_le hprod_S_le (abs_nonneg _) (by positivity)
    calc (2 : ℝ) ^ n * (|Real.cos t - Real.cos (ψ m)| *
            |(∏ k ∈ S, (Real.cos t - Real.cos (ψ k))) -
              (∏ k ∈ S, (Real.cos t - Real.cos (η k)))|)
        ≤ (2 : ℝ) ^ n * ((|Real.cos t - Real.cos (η m)| + ε) *
            ((576 * (n : ℝ) ^ 2 * ε) * ∏ k ∈ S, |Real.cos t - Real.cos (η k)|)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (576 * (n : ℝ) ^ 2 * ε) * ((2 : ℝ) ^ n * |Real.cos t - Real.cos (η m)| *
            ∏ k ∈ S, |Real.cos t - Real.cos (η k)|) +
          (576 * (n : ℝ) ^ 2 * ε) * ε *
            ((2 : ℝ) ^ n * ∏ k ∈ S, |Real.cos t - Real.cos (η k)|) := by ring
      _ ≤ (576 * (n : ℝ) ^ 2 * ε) * 3 + (576 * (n : ℝ) ^ 2 * ε) * ε * (864 * (n : ℝ) ^ 2) := by
          gcongr
  have hterm2 : (2 : ℝ) ^ n * (|Real.cos (η m) - Real.cos (ψ m)| *
        ∏ k ∈ S, |Real.cos t - Real.cos (η k)|) ≤ ε * (864 * (n : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm_diff_le hnonneg_S) (by positivity)).trans_eq
      (by ring) |>.trans (mul_le_mul_of_nonneg_left hdel_le hε0)
  have hquad_eps : (576 * (n : ℝ) ^ 2 * ε) * ε * (864 * (n : ℝ) ^ 2) ≤
      (576 * 864 / 3000 : ℝ) * (n : ℝ) ^ 2 * ε := by
    have h1 : ε * (864 * (n : ℝ) ^ 2) ≤ 864 / 3000 :=
      (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans_eq (by
        field_simp [pow_ne_zero 2 hn_pos.ne'])
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 576 * (n : ℝ) ^ 2 * ε)
    linarith [show (576 * (n : ℝ) ^ 2 * ε) * (864 / 3000) =
      (576 * 864 / 3000 : ℝ) * (n : ℝ) ^ 2 * ε by ring]
  have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
  rw [mul_add] at hmul_tri
  have hn2_eps_nonneg : 0 ≤ (n : ℝ) ^ 2 * ε := by positivity
  linarith [hterm1, hterm2, hquad_eps]

/-- **Perturbation stability**: for $n \ge 2$ and $\varepsilon_n = \frac{1}{60000 (n+1)^3}$,
if $|\psi_k - \eta_k| \le \varepsilon_n$ for all $k : \mathrm{Fin}\ n$, then the polynomial
$\prod_{k=0}^{n-1} (X^2 - 2\cos(\psi_k) X + 1) = X^{2n} + 1 + \sum_{i=1}^{2n-1} g_i X^i$
satisfies $\frac{1}{6(n-1)} < g_i < \frac{1}{3(n-1)}$ for all $i = 1, \dots, 2n - 1$. -/
theorem perturbation_coeff_bounds {n : ℕ} (hn : 2 ≤ n) {ψ : Fin n → ℝ}
    (hψ : ∀ k : Fin n,
      |ψ k - interlacingAngle n hn k| ≤ 1 / (60000 * ((n : ℝ) + 1) ^ 3)) :
    let Pψ : ℝ[X] := ∏ k : Fin n, (X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1)
    Pψ.Monic ∧ Pψ.natDegree = 2 * n ∧ Pψ.coeff 0 = 1 ∧
      ∀ i, 1 ≤ i → i ≤ 2 * n - 1 →
        1 / (6 * ((n : ℝ) - 1)) < Pψ.coeff i ∧ Pψ.coeff i < 1 / (3 * ((n : ℝ) - 1)) := by
  intro Pψ; let Q : Fin n → ℝ[X] := fun k ↦ X ^ 2 - C (2 * Real.cos (ψ k)) * X + 1
  have hQ_mon : ∀ k, (Q k).Monic := fun k ↦ by dsimp only [Q]; monicity!
  have hQ_deg : ∀ k, (Q k).natDegree = 2 := fun k ↦ by dsimp only [Q]; compute_degree!
  have hPψ_mon : Pψ.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ hQ_mon k
  have hPψ_deg : Pψ.natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ hQ_mon k]; simp [hQ_deg, Nat.mul_comm]
  have hPψ_0 : Pψ.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; dsimp only [Pψ]; rw [eval_prod]
    exact Finset.prod_eq_one fun k _ ↦ by simp
  refine ⟨hPψ_mon, hPψ_deg, hPψ_0, fun i hi1 hi2 ↦ ?_⟩
  let D : ℝ[X] := Pψ - interlacingPoly n
  have hD_deg : D.natDegree < 2 * n + 1 :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (by rw [hPψ_deg, interlacingPoly_natDegree hn]; omega)
  let ε : ℝ := 1 / (60000 * ((n : ℝ) + 1) ^ 3)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε0 : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 1 / (3000 * (n : ℝ) ^ 2) := by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  have hcoeff_diff : |D.coeff i| ≤ 3000 * (n : ℝ) ^ 2 * ε :=
    abs_coeff_le_sup_unit_circle (by omega : 1 ≤ 2 * n + 1) hD_deg (by positivity)
      (fun θ ↦ norm_eval_perturbed_sub_interlacing_le hn hε0 hε_le hψ θ) i
  have hpert_lt : 3000 * (n : ℝ) ^ 2 * ε < 1 / (12 * ((n : ℝ) - 1)) := by
    dsimp only [ε]
    rw [show 3000 * (n : ℝ) ^ 2 * (1 / (60000 * ((n : ℝ) + 1) ^ 3)) =
        (n : ℝ) ^ 2 / (20 * ((n : ℝ) + 1) ^ 3) by field_simp; ring,
      div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hD_coeff : D.coeff i = Pψ.coeff i - 1 / (4 * ((n : ℝ) - 1)) := by
    dsimp only [D]; rw [coeff_sub, interlacingPoly_coeff hn]
    simp only [show ¬ (i = 0 ∨ i = 2 * n) by omega, hi1, hi2, and_self, ↓reduceIte]
  rw [hD_coeff, abs_le] at hcoeff_diff; have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hlo_id : 1 / (4 * ((n : ℝ) - 1)) - 1 / (12 * ((n : ℝ) - 1)) = 1 / (6 * ((n : ℝ) - 1)) := by
    field_simp [hne]; norm_num
  have hhi_id : 1 / (4 * ((n : ℝ) - 1)) + 1 / (12 * ((n : ℝ) - 1)) = 1 / (3 * ((n : ℝ) - 1)) := by
    field_simp [hne]; norm_num
  exact ⟨by linarith [hcoeff_diff.1, hpert_lt], by linarith [hcoeff_diff.2, hpert_lt]⟩

end PerturbationBounds

end

end Papers.arxiv_2206_06675
