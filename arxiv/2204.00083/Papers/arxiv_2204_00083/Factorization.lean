module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiong Zhang, "Irreducibility of
   Chebyshev-Lissajous polynomials", arXiv:2204.00083 (v1), https://arxiv.org/abs/2204.00083.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2204_00083.Defs

import PaperLib.RingTheory.MvPolynomial.ProductVanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Factorization of Diagonal and Odd Chebyshev-Lissajous Polynomials

This module establishes the univariate Chebyshev linear-factor identity, the real bivariate
open-square vanishing and identity principles, and the complete quadratic ellipse factorizations of
diagonal Chebyshev-Lissajous polynomials $T_n(x)^2 - 2\cos\delta\, T_n(x) T_n(y) + T_n(y)^2 -
\sin^2\delta$ and odd Chebyshev difference and sum polynomials $T_{2n+1}(x) \mp T_{2n+1}(y)$ in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_00083.T_sub_cos_eq_prod` and
  `Papers.arxiv_2204_00083.cos_nat_mul_sub_cos_eq_prod`: factorization of $T_n(X) - \cos\delta$
  and $\cos(n\theta) - \cos\delta$ into $n$ factors.
* `Papers.arxiv_2204_00083.mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo` and
  `Papers.arxiv_2204_00083.mvPolynomial_eq_of_eval_eq_on_Ioo`: real bivariate polynomial
  vanishing and uniqueness on open squares $(-r, r) \times (-r, r)$.
* `Papers.arxiv_2204_00083.chebyshevLissajous_diag_eq_prod_ellipseFactor` and
  `Papers.arxiv_2204_00083.chebyshevLissajous_diag_eq_prod`: factorization of
  `chebyshevLissajous n n δ` into $n$ quadratic `ellipseFactor` polynomials.
* `Papers.arxiv_2204_00083.sin_div_ne_zero_of_sin_ne_zero`,
  `Papers.arxiv_2204_00083.ellipseFactor_discriminant_neg`, and
  `Papers.arxiv_2204_00083.realZeroLocus_chebyshevLissajous_diag`: non-degeneracy of the
  ellipse discriminant when $\sin\delta \neq 0$ and decomposition of the real zero locus into $n$
  ellipses.
* `Papers.arxiv_2204_00083.T_sq_add_T_sq_sub_one_eq_prod_ellipseFactor`,
  `Papers.arxiv_2204_00083.T_sq_add_T_sq_sub_one_eq_prod`, and
  `Papers.arxiv_2204_00083.T_three_sq_add_T_three_sq_sub_one_eq`: the $\delta = \pi / 2$
  orthogonal factorization of $T_n(x)^2 + T_n(y)^2 - 1$ and the $n = 3$ unit-circle-and-two-ellipses
  example.
* `Papers.arxiv_2204_00083.T_odd_sub_T_odd_eq_prod_ellipseFactor`,
  `Papers.arxiv_2204_00083.T_odd_sub_T_odd_eq_prod`,
  `Papers.arxiv_2204_00083.T_odd_add_T_odd_eq_prod_ellipseFactor`, and
  `Papers.arxiv_2204_00083.T_odd_add_T_odd_eq_prod`: factorizations of
  $T_{2n+1}(x) \mp T_{2n+1}(y)$ into a linear factor and $n$ quadratic ellipse factors.

## Source correspondence

* Hanxiong Zhang, *Irreducibility of Chebyshev-Lissajous polynomials*, `arXiv:2204.00083v1`:
  * Section 1, Figure 2 (, lines 108–114) and statements ,
    ,  (lines 129–148) ->
    `T_three_sq_add_T_three_sq_sub_one_eq`, `chebyshevLissajous_diag_eq_prod_ellipseFactor`,
    `chebyshevLissajous_diag_eq_prod`, `sin_div_ne_zero_of_sin_ne_zero`,
    `ellipseFactor_discriminant_neg`, `realZeroLocus_chebyshevLissajous_diag`,
    `T_sq_add_T_sq_sub_one_eq_prod_ellipseFactor`, `T_sq_add_T_sq_sub_one_eq_prod`,
    `T_odd_sub_T_odd_eq_prod_ellipseFactor`, `T_odd_sub_T_odd_eq_prod`.
  * Section 2 (, , , ,
    lines 152–195) -> `T_sub_cos_eq_prod`, `cos_nat_mul_sub_cos_eq_prod`,
    `mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo`, `mvPolynomial_eq_of_eval_eq_on_Ioo`.
  * Section 3 (lines 196–223) -> proof of `chebyshevLissajous_diag_eq_prod_ellipseFactor`.
  * Section 4 (lines 225–239) and Section 9 odd-parity specialization (lines 394–397) ->
    `T_odd_sub_T_odd_eq_prod_ellipseFactor`, `T_odd_add_T_odd_eq_prod_ellipseFactor`,
    `T_odd_add_T_odd_eq_prod`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00083

/-! ### Section 2: Univariate Chebyshev factorization and open-square identity principle -/

private theorem injOn_cos_phase_Icc {n : ℕ} (hn : 0 < n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    Set.InjOn (fun k : ℕ ↦ Real.cos ((δ + 2 * k * Real.pi) / n)) (Finset.Icc 1 n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro k₁ hk₁ k₂ hk₂ hcos
  simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  let θ₁ : ℝ := (δ + 2 * k₁ * Real.pi) / n
  let θ₂ : ℝ := (δ + 2 * k₂ * Real.pi) / n
  let u : ℝ := (θ₁ + θ₂) / 2
  let v : ℝ := (θ₁ - θ₂) / 2
  have hprod : -2 * Real.sin u * Real.sin v = 0 := by
    calc
      -2 * Real.sin u * Real.sin v = Real.cos (u + v) - Real.cos (u - v) := by
        rw [Real.cos_add, Real.cos_sub]
        ring
      _ = Real.cos θ₁ - Real.cos θ₂ := by
        have h1 : u + v = θ₁ := by dsimp [u, v]; ring
        have h2 : u - v = θ₂ := by dsimp [u, v]; ring
        rw [h1, h2]
      _ = 0 := sub_eq_zero.mpr hcos
  have hor : Real.sin u = 0 ∨ Real.sin v = 0 := by
    rcases mul_eq_zero.mp hprod with hleft | hv
    · exact Or.inl ((mul_eq_zero.mp hleft).resolve_left (by norm_num))
    · exact Or.inr hv
  rcases hor with hu | hv
  · exfalso
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hu
    have hu_eq : u = (δ + ((k₁ : ℝ) + k₂) * Real.pi) / n := by
      dsimp [u, θ₁, θ₂]
      ring
    rw [hu_eq, eq_div_iff hn_ne] at hm
    have hδ : δ = (((n : ℤ) * m - (k₁ + k₂ : ℕ) : ℤ) : ℝ) * Real.pi := by
      push_cast
      linarith
    rw [hδ, Real.sin_int_mul_pi] at hsin
    exact hsin rfl
  · have hv_eq : v = ((k₁ : ℝ) - k₂) * Real.pi / n := by
      dsimp [v, θ₁, θ₂]
      ring
    have hk1_le : (1 : ℝ) ≤ k₁ ∧ (k₁ : ℝ) ≤ n := ⟨by exact_mod_cast hk₁.1, by exact_mod_cast hk₁.2⟩
    have hk2_le : (1 : ℝ) ≤ k₂ ∧ (k₂ : ℝ) ≤ n := ⟨by exact_mod_cast hk₂.1, by exact_mod_cast hk₂.2⟩
    have hv_gt : -Real.pi < v := by
      rw [hv_eq, lt_div_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    have hv_lt : v < Real.pi := by
      rw [hv_eq, div_lt_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    have hv0 : v = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hv_gt hv_lt).mp hv
    rw [hv_eq, div_eq_zero_iff] at hv0
    have hmul0 : ((k₁ : ℝ) - k₂) * Real.pi = 0 := hv0.resolve_right hn_ne
    have hsub0 : (k₁ : ℝ) - k₂ = 0 := (mul_eq_zero.mp hmul0).resolve_right Real.pi_ne_zero
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub0)

private theorem T_sub_cos_eq_prod_of_sin_ne_zero {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hsin : Real.sin δ ≠ 0) :
    Polynomial.Chebyshev.T ℝ n - Polynomial.C (Real.cos δ) =
      Polynomial.C (2 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n,
          (Polynomial.X - Polynomial.C (Real.cos ((δ + 2 * k * Real.pi) / n))) := by
  classical
  let r : ℕ → ℝ := fun k ↦ Real.cos ((δ + 2 * k * Real.pi) / n)
  let p : Polynomial ℝ := Polynomial.Chebyshev.T ℝ n - Polynomial.C (Real.cos δ)
  let S : Finset ℝ := (Finset.Icc 1 n).image r
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdeg_lt : (Polynomial.C (Real.cos δ)).degree < (Polynomial.Chebyshev.T ℝ n).degree := by
    refine Polynomial.degree_C_le.trans_lt ?_
    rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    exact_mod_cast hn
  have hp_deg : p.degree = (n : WithBot ℕ) := by
    dsimp [p]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.Chebyshev.degree_T,
      Int.natAbs_natCast]
  have hp_natDeg : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hp_deg
  have hp_lead : p.leadingCoeff = (2 ^ (n - 1) : ℝ) := by
    dsimp [p]
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt, Polynomial.Chebyshev.leadingCoeff_T,
      Int.natAbs_natCast]
  have hinj : Set.InjOn r (Finset.Icc 1 n) := injOn_cos_phase_Icc hn hsin
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hS_eval : ∀ x ∈ S, p.eval x = 0 := by
    intro x hx
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hx
    dsimp [p, r]
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast]
    have harg : (n : ℝ) * ((δ + 2 * k * Real.pi) / n) = δ + k * (2 * Real.pi) := by
      field_simp [hn_ne]
    rw [harg, Real.cos_add_nat_mul_two_pi, sub_self]
  have hroots : p.roots = S.val :=
    Polynomial.roots_eq_of_degree_eq_card hS_eval (by rw [hS_card, hp_deg])
  have hcard_roots : Multiset.card p.roots = p.natDegree := by
    rw [hroots, Finset.card_val, hS_card, hp_natDeg]
  have hfac := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots).symm
  rw [hp_lead, hroots] at hfac
  have hprod_S :
      (S.val.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (r k)) := by
    change (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) =
      ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (r k))
    exact Finset.prod_image hinj
  rwa [hprod_S] at hfac

/-- Factorization of $T_n(X) - \cos\delta$ over `ℝ` into $n$ linear factors
$2^{n-1} \prod_{k=1}^{n} (X - \cos((\delta + 2k\pi)/n))$ for any positive integer $n$ and real
phase $\delta$. -/
theorem T_sub_cos_eq_prod {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    Polynomial.Chebyshev.T ℝ n - Polynomial.C (Real.cos δ) =
      Polynomial.C (2 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n,
          (Polynomial.X - Polynomial.C (Real.cos ((δ + 2 * k * Real.pi) / n))) := by
  by_cases hsin : Real.sin δ ≠ 0
  · exact T_sub_cos_eq_prod_of_sin_ne_zero hn hsin
  · push Not at hsin
    apply Polynomial.funext
    intro x
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
    let seq : ℕ → ℝ := fun m ↦ δ + 1 / ((m : ℝ) + 1)
    have hseq_sin (m : ℕ) : Real.sin (seq m) ≠ 0 := by
      have harg : seq m = 1 / ((m : ℝ) + 1) + q * Real.pi := by
        dsimp [seq]
        linarith
      rw [harg, Real.sin_add_int_mul_pi]
      refine mul_ne_zero (zpow_ne_zero q (by norm_num)) ?_
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hle_one : 1 / ((m : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      have hlt_pi : 1 / ((m : ℝ) + 1) < Real.pi :=
        hle_one.trans_lt (by linarith [Real.two_le_pi])
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
    let lhsFn : ℝ → ℝ := fun t ↦ (Polynomial.Chebyshev.T ℝ n).eval x - Real.cos t
    let rhsFn : ℝ → ℝ := fun t ↦
      (2 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n, (x - Real.cos ((t + 2 * k * Real.pi) / n))
    have hseq_eq (m : ℕ) : lhsFn (seq m) = rhsFn (seq m) := by
      have hpoly := congrArg (Polynomial.eval x)
        (T_sub_cos_eq_prod_of_sin_ne_zero hn (hseq_sin m))
      simpa [lhsFn, rhsFn, Polynomial.eval_prod] using hpoly
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds δ) := by
      simpa [seq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlhs_cont : Continuous lhsFn := by fun_prop
    have hrhs_cont : Continuous rhsFn := by fun_prop
    have hlhs_lim : Filter.Tendsto (lhsFn ∘ seq) Filter.atTop (nhds (lhsFn δ)) :=
      (hlhs_cont.tendsto δ).comp hseq_lim
    have hrhs_lim : Filter.Tendsto (rhsFn ∘ seq) Filter.atTop (nhds (rhsFn δ)) :=
      (hrhs_cont.tendsto δ).comp hseq_lim
    have heq_fn : lhsFn ∘ seq = rhsFn ∘ seq := funext hseq_eq
    rw [heq_fn] at hlhs_lim
    have hval : lhsFn δ = rhsFn δ := tendsto_nhds_unique hlhs_lim hrhs_lim
    simpa [lhsFn, rhsFn, Polynomial.eval_prod] using hval

/-- Trigonometric product identity $\cos(n\theta) - \cos\delta =
2^{n-1} \prod_{k=1}^{n} (\cos\theta - \cos((\delta + 2k\pi)/n))$ for positive $n$. -/
theorem cos_nat_mul_sub_cos_eq_prod {n : ℕ} (hn : 0 < n) (δ θ : ℝ) :
    Real.cos (n * θ) - Real.cos δ =
      2 ^ (n - 1) *
        ∏ k ∈ Finset.Icc 1 n, (Real.cos θ - Real.cos ((δ + 2 * k * Real.pi) / n)) := by
  have h := congrArg (Polynomial.eval (Real.cos θ)) (T_sub_cos_eq_prod hn δ)
  simpa [Polynomial.eval_prod, Polynomial.Chebyshev.T_real_cos] using h

/-- A real polynomial in two variables that vanishes on $(-r, r) \times (-r, r)$ for some $r > 0$
is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo {f : MvPolynomial (Fin 2) ℝ}
    (h : ∃ r > 0, ∀ x ∈ Set.Ioo (-r) r, ∀ y ∈ Set.Ioo (-r) r,
      MvPolynomial.eval ![x, y] f = 0) :
    f = 0 := by
  obtain ⟨r, hr, heval⟩ := h
  let S : Fin 2 → Finset ℝ := fun k ↦
    (Finset.range (f.degreeOf k + 1)).image fun i : ℕ ↦
      r * (i : ℝ) / (f.degreeOf k + 1 : ℝ)
  refine MvPolynomial.eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (S := S) (fun k ↦ ?_)
    fun v hv ↦ ?_
  · have hinj : Function.Injective fun i : ℕ ↦ r * (i : ℝ) / (f.degreeOf k + 1 : ℝ) := by
      intro i j hij
      have hmul : r * (i : ℝ) = r * (j : ℝ) := (div_left_inj₀ (by positivity)).mp hij
      exact Nat.cast_injective (mul_left_cancel₀ hr.ne' hmul)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  · have hmem (k : Fin 2) : v k ∈ Set.Ioo (-r) r := by
      obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp (hv k)
      have hi_lt : (i : ℝ) < (f.degreeOf k + 1 : ℝ) := by
        exact_mod_cast Finset.mem_range.mp hi
      rw [← hvi]
      refine ⟨?_, ?_⟩
      · have hnonneg : 0 ≤ r * (i : ℝ) / (f.degreeOf k + 1 : ℝ) := by positivity
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
    have hv_eq : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv_eq]
    exact heval (v 0) (hmem 0) (v 1) (hmem 1)

/-- Two real bivariate polynomials that take equal values on $(-r, r) \times (-r, r)$ for some
$r > 0$ are equal. -/
theorem mvPolynomial_eq_of_eval_eq_on_Ioo {f g : MvPolynomial (Fin 2) ℝ}
    (h : ∃ r > 0, ∀ x ∈ Set.Ioo (-r) r, ∀ y ∈ Set.Ioo (-r) r,
      MvPolynomial.eval ![x, y] f = MvPolynomial.eval ![x, y] g) :
    f = g := by
  obtain ⟨r, hr, heval⟩ := h
  rw [← sub_eq_zero]
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo ⟨r, hr, fun x hx y hy ↦ ?_⟩
  rw [map_sub, sub_eq_zero, heval x hx y hy]

/-! ### Section 3: Diagonal Chebyshev-Lissajous factorization into ellipses -/

/-- Factorization of the diagonal Chebyshev-Lissajous polynomial `chebyshevLissajous n n δ` into
$4^{n-1}$ times the product of $n$ quadratic `ellipseFactor` polynomials. -/
theorem chebyshevLissajous_diag_eq_prod_ellipseFactor {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    chebyshevLissajous n n δ =
      MvPolynomial.C (4 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n, ellipseFactor ((δ + 2 * k * Real.pi) / n) := by
  refine mvPolynomial_eq_of_eval_eq_on_Ioo ⟨1, zero_lt_one, fun x hx y hy ↦ ?_⟩
  let α : ℝ := Real.arccos x
  let β : ℝ := Real.arccos y
  have hx_cos : Real.cos α = x := Real.cos_arccos hx.1.le hx.2.le
  have hy_cos : Real.cos β = y := Real.cos_arccos hy.1.le hy.2.le
  rw [eval_chebyshevLissajous, ← hx_cos, ← hy_cos, Polynomial.Chebyshev.T_real_cos,
    Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  rw [cos_sq_sub_two_cos_mul_add_cos_sq_sub_sin_sq,
    show (n : ℝ) * α + (n : ℝ) * β = (n : ℝ) * (α + β) by ring,
    show (n : ℝ) * α - (n : ℝ) * β = (n : ℝ) * (α - β) by ring,
    cos_nat_mul_sub_cos_eq_prod hn δ (α + β), cos_nat_mul_sub_cos_eq_prod hn δ (α - β)]
  have hpow : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) = (4 : ℝ) ^ (n - 1) := by
    rw [← mul_pow]
    norm_num
  have hmul :
      (2 : ℝ) ^ (n - 1) *
          (∏ k ∈ Finset.Icc 1 n, (Real.cos (α + β) - Real.cos ((δ + 2 * k * Real.pi) / n))) *
        ((2 : ℝ) ^ (n - 1) *
          ∏ k ∈ Finset.Icc 1 n, (Real.cos (α - β) - Real.cos ((δ + 2 * k * Real.pi) / n))) =
        (4 : ℝ) ^ (n - 1) *
          ∏ k ∈ Finset.Icc 1 n,
            ((Real.cos (α + β) - Real.cos ((δ + 2 * k * Real.pi) / n)) *
              (Real.cos (α - β) - Real.cos ((δ + 2 * k * Real.pi) / n))) := by
    rw [mul_mul_mul_comm, hpow, ← Finset.prod_mul_distrib]
  rw [hmul, map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  rw [eval_ellipseFactor, ← cos_sq_sub_two_cos_mul_add_cos_sq_sub_sin_sq]

/-- Explicit bivariate polynomial form of the factorization of
$T_n(x)^2 - 2\cos\delta\, T_n(x) T_n(y) + T_n(y)^2 - \sin^2\delta$ into $n$ quadratic factors. -/
theorem chebyshevLissajous_diag_eq_prod {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) ^ 2 -
        MvPolynomial.C (2 * Real.cos δ) *
          (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) *
          (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 1) +
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 1) ^ 2 -
        MvPolynomial.C (Real.sin δ ^ 2) : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (4 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (2 * Real.cos ((δ + 2 * k * Real.pi) / n)) *
              MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C (Real.sin ((δ + 2 * k * Real.pi) / n) ^ 2)) := by
  rw [← chebyshevLissajous_def, chebyshevLissajous_diag_eq_prod_ellipseFactor hn δ]
  simp_rw [← ellipseFactor_def]

/-- Dividing a shifted non-degenerate phase $(\delta + 2k\pi)/d$ by a positive integer $d$
preserves non-vanishing of the sine. -/
theorem sin_div_ne_zero_of_sin_ne_zero {d : ℕ} (hd : 0 < d) {δ : ℝ} (hsin : Real.sin δ ≠ 0)
    (k : ℤ) :
    Real.sin ((δ + 2 * k * Real.pi) / d) ≠ 0 := by
  intro hzero
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hzero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [eq_div_iff hd_ne] at hm
  have hδ : δ = (((d : ℤ) * m - 2 * k : ℤ) : ℝ) * Real.pi := by
    push_cast
    linarith
  rw [hδ, Real.sin_int_mul_pi] at hsin
  exact hsin rfl

/-- When $\sin\theta \neq 0$, the quadratic discriminant $(-2\cos\theta)^2 - 4 \cdot 1 \cdot 1$ of
`ellipseFactor θ` is strictly negative, confirming that its real zero locus is a non-degenerate
ellipse (or circle when $\cos\theta = 0$). -/
theorem ellipseFactor_discriminant_neg {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (-2 * Real.cos θ) ^ 2 - 4 * (1 : ℝ) * 1 < 0 := by
  have hdisc : (-2 * Real.cos θ) ^ 2 - 4 * (1 : ℝ) * 1 = -4 * Real.sin θ ^ 2 := by
    linear_combination 4 * Real.cos_sq_add_sin_sq θ
  rw [hdisc]
  have hpos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  linarith

/-- For any positive integer $n$, the real zero locus of `chebyshevLissajous n n δ` is the union of
the real zero loci of the $n$ quadratic factors `ellipseFactor ((δ + 2 * k * π) / n)`. -/
theorem realZeroLocus_chebyshevLissajous_diag {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    realZeroLocus (chebyshevLissajous n n δ) =
      ⋃ k ∈ Finset.Icc 1 n, realZeroLocus (ellipseFactor ((δ + 2 * k * Real.pi) / n)) := by
  rw [chebyshevLissajous_diag_eq_prod_ellipseFactor hn δ, realZeroLocus_C_mul (by positivity),
    realZeroLocus_finset_prod]

/-- Orthogonal-phase specialization ($\delta = \pi / 2$) factoring
`chebyshevLissajous n n (π / 2)` into $n$ quadratic `ellipseFactor` polynomials. -/
theorem T_sq_add_T_sq_sub_one_eq_prod_ellipseFactor {n : ℕ} (hn : 0 < n) :
    chebyshevLissajous n n (Real.pi / 2) =
      MvPolynomial.C (4 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n, ellipseFactor ((4 * k + 1) * Real.pi / (2 * n)) := by
  rw [chebyshevLissajous_diag_eq_prod_ellipseFactor hn (Real.pi / 2)]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  congr 1
  ring

/-- Explicit bivariate factorization of $T_n(x)^2 + T_n(y)^2 - 1$ into $n$ quadratic factors for
any positive integer $n$. -/
theorem T_sq_add_T_sq_sub_one_eq_prod {n : ℕ} (hn : 0 < n) :
    ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) ^ 2 +
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 1) ^ 2 - 1 :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (4 ^ (n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 n,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (2 * Real.cos ((4 * k + 1) * Real.pi / (2 * n))) *
              MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C (Real.sin ((4 * k + 1) * Real.pi / (2 * n)) ^ 2)) := by
  rw [← chebyshevLissajous_pi_div_two, T_sq_add_T_sq_sub_one_eq_prod_ellipseFactor hn]
  simp_rw [← ellipseFactor_def]

/-- Explicit $n = 3$ factorization
$T_3(x)^2 + T_3(y)^2 - 1 = 16 (x^2 + y^2 - 1) (x^2 + \sqrt{3}\,xy + y^2 - \frac{1}{4})
(x^2 - \sqrt{3}\,xy + y^2 - \frac{1}{4})$, exhibiting the real zero locus as the union of the unit
circle and two ellipses. -/
theorem T_three_sq_add_T_three_sq_sub_one_eq :
    ((Polynomial.Chebyshev.T ℝ 3).aeval (MvPolynomial.X 0) ^ 2 +
        (Polynomial.Chebyshev.T ℝ 3).aeval (MvPolynomial.X 1) ^ 2 - 1 :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C 16 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) *
        (MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (Real.sqrt 3) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.X 1 ^ 2 - MvPolynomial.C (1 / 4 : ℝ)) *
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C (Real.sqrt 3) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.X 1 ^ 2 - MvPolynomial.C (1 / 4 : ℝ)) := by
  have hsq : (MvPolynomial.C (Real.sqrt 3) : MvPolynomial (Fin 2) ℝ) ^ 2 = 3 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have hc4 : (MvPolynomial.C (1 / 4 : ℝ) : MvPolynomial (Fin 2) ℝ) * 4 = 1 := by
    rw [← map_ofNat MvPolynomial.C 4, ← map_mul]
    norm_num
  have hc16 : (MvPolynomial.C 16 : MvPolynomial (Fin 2) ℝ) = 16 := map_ofNat MvPolynomial.C 16
  rw [T_three ℝ, hc16]
  simp only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
  linear_combination
    16 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) *
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * hsq -
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) *
        (4 * MvPolynomial.C (1 / 4 : ℝ) + 1 - 8 * MvPolynomial.X 0 ^ 2 -
          8 * MvPolynomial.X 1 ^ 2)) * hc4

/-! ### Section 4: Factorization of odd Chebyshev difference and sum polynomials -/

private theorem eval_aeval_X (p : Polynomial ℝ) (i : Fin 2) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (p.aeval (MvPolynomial.X i)) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem aeval_aeval_X (p : Polynomial ℝ) (i : Fin 2)
    (w : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval w : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
        (p.aeval (MvPolynomial.X i)) =
      p.aeval (w i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
      MvPolynomial.aeval_X]

/-- Factorization of the odd Chebyshev difference $T_{2n+1}(x) - T_{2n+1}(y)$ into
$4^n (x - y) \prod_{k=1}^{n} \mathrm{ellipseFactor}(2k\pi / (2n + 1))$ for positive $n$. -/
theorem T_odd_sub_T_odd_eq_prod_ellipseFactor {n : ℕ} (hn : 0 < n) :
    (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) -
        (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1) =
      MvPolynomial.C (4 ^ n : ℝ) * (MvPolynomial.X 0 - MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 n, ellipseFactor (2 * k * Real.pi / (2 * n + 1)) := by
  refine mvPolynomial_eq_of_eval_eq_on_Ioo ⟨1, zero_lt_one, fun x _hx y hy ↦ ?_⟩
  let m : ℕ := 2 * n + 1
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let β : ℝ := Real.arccos y
  have hy_cos : Real.cos β = y := Real.cos_arccos hy.1.le hy.2.le
  rw [map_sub, eval_aeval_X, eval_aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, ← hy_cos, Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  have heval_T :
      (Polynomial.Chebyshev.T ℝ m).eval x - Real.cos ((m : ℝ) * β) =
        (2 ^ (2 * n) : ℝ) *
          ∏ k ∈ Finset.Icc 1 m,
            (x - Real.cos (((m : ℝ) * β + 2 * k * Real.pi) / m)) := by
    have hpoly := congrArg (Polynomial.eval x) (T_sub_cos_eq_prod hm_pos ((m : ℝ) * β))
    have hm_sub : m - 1 = 2 * n := by omega
    rw [hm_sub] at hpoly
    simpa [Polynomial.eval_prod] using hpoly
  let g : ℕ → ℝ := fun k ↦ x - Real.cos (β + 2 * k * Real.pi / m)
  have hsimp_prod :
      (∏ k ∈ Finset.Icc 1 m, (x - Real.cos (((m : ℝ) * β + 2 * k * Real.pi) / m))) =
        ∏ k ∈ Finset.Icc 1 m, g k := by
    refine Finset.prod_congr rfl fun k _hk ↦ ?_
    dsimp [g]
    congr 2
    field_simp [hm_ne]
  have hsplit_top :
      (∏ k ∈ Finset.Icc 1 m, g k) = (∏ k ∈ Finset.Icc 1 (2 * n), g k) * g m := by
    have htop : 1 ≤ 2 * n + 1 := by omega
    simpa [m] using (Finset.prod_Icc_succ_top htop g)
  have hgm : g m = x - Real.cos β := by
    dsimp [g]
    have harg : β + 2 * (m : ℝ) * Real.pi / m = β + 2 * Real.pi := by
      field_simp [hm_ne]
    rw [harg, Real.cos_add_two_pi]
  have hunion : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  have hsplit_half :
      (∏ k ∈ Finset.Icc 1 (2 * n), g k) =
        (∏ k ∈ Finset.Icc 1 n, g k) * ∏ j ∈ Finset.Icc (n + 1) (2 * n), g j := by
    rw [hunion, Finset.prod_union hdisj]
  have hreflect :
      (∏ j ∈ Finset.Icc (n + 1) (2 * n), g j) =
        ∏ k ∈ Finset.Icc 1 n, (x - Real.cos (β - 2 * k * Real.pi / m)) := by
    symm
    refine Finset.prod_bij (fun k _hk ↦ m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, m] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc, m] at hk₁ hk₂ heq
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨m - j, ?_, ?_⟩
      · simp only [Finset.mem_Icc, m]
        omega
      · dsimp [m]
        omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_le : k ≤ m := by dsimp [m]; omega
      dsimp [g]
      rw [Nat.cast_sub hk_le]
      have harg : β + 2 * ((m : ℝ) - k) * Real.pi / m =
          (β - 2 * k * Real.pi / m) + 2 * Real.pi := by
        field_simp [hm_ne]
        ring
      rw [harg, Real.cos_add_two_pi]
  have hpow : ((2 : ℝ) ^ (2 * n)) = (4 : ℝ) ^ n := by
    rw [pow_mul]
    norm_num
  rw [show ((2 * n + 1 : ℕ) : ℝ) * β = (m : ℝ) * β from rfl, heval_T, hsimp_prod, hsplit_top,
    hgm, hsplit_half, hreflect, hpow]
  have hrearr :
      (4 : ℝ) ^ n *
          (((∏ k ∈ Finset.Icc 1 n, g k) *
              ∏ k ∈ Finset.Icc 1 n, (x - Real.cos (β - 2 * k * Real.pi / m))) *
            (x - Real.cos β)) =
        (4 : ℝ) ^ n * (x - Real.cos β) *
          ∏ k ∈ Finset.Icc 1 n, (g k * (x - Real.cos (β - 2 * k * Real.pi / m))) := by
    rw [← Finset.prod_mul_distrib]
    ring
  rw [hrearr]
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_prod, hy_cos]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  have hm_cast : (m : ℝ) = 2 * (n : ℝ) + 1 := by
    dsimp [m]
    push_cast
    ring
  rw [eval_ellipseFactor, ← hy_cos]
  dsimp [g]
  rw [hm_cast, Real.cos_add, Real.cos_sub]
  linear_combination
    -Real.sin (2 * (k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) ^ 2 * Real.cos_sq_add_sin_sq β +
      Real.cos β ^ 2 * Real.cos_sq_add_sin_sq (2 * (k : ℝ) * Real.pi / (2 * (n : ℝ) + 1))

/-- Explicit bivariate polynomial form of the factorization of $T_{2n+1}(x) - T_{2n+1}(y)$ for
positive $n$. -/
theorem T_odd_sub_T_odd_eq_prod {n : ℕ} (hn : 0 < n) :
    ((Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) -
        (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (4 ^ n : ℝ) * (MvPolynomial.X 0 - MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 n,
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (2 * Real.cos (2 * k * Real.pi / (2 * n + 1))) *
              MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C (Real.sin (2 * k * Real.pi / (2 * n + 1)) ^ 2)) := by
  rw [T_odd_sub_T_odd_eq_prod_ellipseFactor hn]
  simp_rw [← ellipseFactor_def]

/-- Odd-parity companion factoring $T_{2n+1}(x) + T_{2n+1}(y)$ into
$4^n (x + y) \prod_{k=1}^{n} \mathrm{ellipseFactor}(\pi - 2k\pi / (2n + 1))$ for positive $n$. -/
theorem T_odd_add_T_odd_eq_prod_ellipseFactor {n : ℕ} (hn : 0 < n) :
    (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1) =
      MvPolynomial.C (4 ^ n : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 n,
          ellipseFactor (Real.pi - 2 * k * Real.pi / (2 * n + 1)) := by
  let w : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, -MvPolynomial.X 1]
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval w
  have hsub := congrArg φ (T_odd_sub_T_odd_eq_prod_ellipseFactor hn)
  have hodd : Odd (((2 * n + 1 : ℕ) : ℤ)) := ⟨n, by push_cast; ring⟩
  have hT_neg :
      (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval
          (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        -(Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
    rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
      Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_odd _ hodd]
    simp
  have hlhs :
      φ ((Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1)) =
        (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1) := by
    rw [map_sub, show φ = MvPolynomial.aeval w from rfl, aeval_aeval_X, aeval_aeval_X]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, hT_neg, sub_neg_eq_add]
  rw [hlhs, map_mul, map_mul, map_sub, map_prod, show φ = MvPolynomial.aeval w from rfl,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X] at hsub
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add] at hsub
  rw [hsub]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  rw [aeval_ellipseFactor, MvPolynomial.algebraMap_eq, ellipseFactor_def, Real.cos_pi_sub,
    Real.sin_pi_sub]
  simp only [mul_neg, map_neg]
  ring

/-- Explicit bivariate polynomial form of the factorization of $T_{2n+1}(x) + T_{2n+1}(y)$ for
positive $n$. -/
theorem T_odd_add_T_odd_eq_prod {n : ℕ} (hn : 0 < n) :
    ((Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).aeval (MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (4 ^ n : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1) *
        ∏ k ∈ Finset.Icc 1 n,
          (MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C (2 * Real.cos (2 * k * Real.pi / (2 * n + 1))) *
              MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C (Real.sin (2 * k * Real.pi / (2 * n + 1)) ^ 2)) := by
  rw [T_odd_add_T_odd_eq_prod_ellipseFactor hn]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  rw [ellipseFactor_def, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, map_neg]
  ring

end Papers.arxiv_2204_00083
