module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_04858.HypergeometricSeries

/-!
# Third-Order `₂F₂` and Fourth-Order `₃F₃` Hypergeometric Differential Equations

This module develops the real Euler differential operator `thetaOp` and the third-order `₂F₂` and
fourth-order `₃F₃` hypergeometric differential equations together with their fundamental Frobenius
solutions on `(0, ∞)` and Frobenius-polynomial uniqueness theorems.

1. **Real Euler operator and power-series differential action**:
   `thetaOp`, conversion of `θ, θ², θ³, θ⁴` to standard derivatives, shifted action on `t^γ * g(t)`,
   action on polynomials, and falling-factorial series differentiation of `hgSeries`.
2. **Third-order `₂F₂` differential operators and Frobenius-polynomial uniqueness**:
   `diffOp2F2Neg`, `diffOp2F2Pos`, fundamental solutions `diffOp2F2Pos_hgSeries`,
   `diffOp2F2Neg_hgSeries`, `diffOp2F2Neg_branch1`, `diffOp2F2Neg_branch2`, and
   `eq_const_mul_hgSeries_of_diffOp2F2Neg_rpow_mul_poly`.
3. **Fourth-order `₃F₃` differential operator and Frobenius-polynomial uniqueness**:
   `diffOp3F3Neg`, fundamental solutions `diffOp3F3Neg_hgSeries`, `diffOp3F3Neg_branch1`,
   `diffOp3F3Neg_branch2`, `diffOp3F3Neg_branch`, and
   `eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly`.

## Main declarations

* `thetaOp`, `thetaOp_def`,
  `thetaOp_apply`.
* `diffOp2F2Neg`, `diffOp2F2Pos`,
  `diffOp2F2Pos_hgSeries`, `diffOp2F2Neg_hgSeries`,
  `diffOp2F2Neg_branch1`, `diffOp2F2Neg_branch2`,
  `eq_const_mul_hgSeries_of_diffOp2F2Neg_rpow_mul_poly`.
* `diffOp3F3Neg`, `diffOp3F3Neg_hgSeries`,
  `diffOp3F3Neg_branch1`, `diffOp3F3Neg_branch2`,
  `diffOp3F3Neg_branch`,
  `eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly`.

## Source correspondence

* Van Assche–Wolfs, `arXiv:2211.04858`, `MOP_ExpInt_Rev.tex`:
  - Section 2.2 (eq. `\label{2F2_diff_eq}`, Proposition `\label{I_diff_eq}`,
    Proposition `\label{IB_2F2}`): `diffOp2F2Neg`, `diffOp2F2Neg_hgSeries`,
    `diffOp2F2Neg_branch1`, `diffOp2F2Neg_branch2`,
    `eq_const_mul_hgSeries_of_diffOp2F2Neg_rpow_mul_poly`.
  - Section 3.2 (eq. `\label{II_diff_eq}`): `diffOp2F2Pos`, `diffOp2F2Pos_hgSeries`.
  - Section 4.1.2 (lines 946–950): `thetaOp`, `diffOp3F3Neg`, `diffOp3F3Neg_hgSeries`,
    `diffOp3F3Neg_branch1`, `diffOp3F3Neg_branch2`, `diffOp3F3Neg_branch`,
    `eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Real Euler Operator and Power-Series Differential Action -/

section RealEulerOp

/-- The real Euler differential operator `(θ f)(x) = x * deriv f x`. -/
def thetaOp (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

/-- Definitional expansion of `thetaOp`. -/
theorem thetaOp_def (f : ℝ → ℝ) : thetaOp f = fun x ↦ x * deriv f x := rfl

/-- Pointwise evaluation of `thetaOp`. -/
@[simp, grind =] theorem thetaOp_apply (f : ℝ → ℝ) (x : ℝ) :
    thetaOp f x = x * deriv f x := rfl

private lemma thetaOp_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    thetaOp (fun t ↦ f t + g t) x = thetaOp f x + thetaOp g x := by
  rw [thetaOp_apply, thetaOp_apply, thetaOp_apply, deriv_fun_add hf hg]; ring

private lemma thetaOp_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    thetaOp (fun t ↦ c * f t) x = c * thetaOp f x := by
  rw [thetaOp_apply, thetaOp_apply, deriv_const_mul_field]; ring

private lemma thetaOp_rpow_mul (γ : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : DifferentiableAt ℝ g x) :
    thetaOp (fun t ↦ t ^ γ * g t) x = x ^ γ * (γ * g x + thetaOp g x) := by
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ γ * g t)
      (γ * x ^ (γ - 1) * g x + x ^ γ * deriv g x) x :=
    hd_rpow.mul hg.hasDerivAt
  have hpow : x * x ^ (γ - 1) = x ^ γ := by
    conv_rhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [thetaOp_apply, thetaOp_apply, hd.deriv]
  linear_combination γ * g x * hpow

private lemma contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  simpa only [contDiffWithinAt_univ, derivWithin_univ] using
    (hf.contDiffWithinAt (s := Set.univ)).derivWithin uniqueDiffOn_univ le_rfl (Set.mem_univ x)

private lemma contDiffAt_thetaOp_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (thetaOp f) x := by
  rw [thetaOp_def]; exact contDiffAt_id.mul (contDiffAt_deriv_of_succ hf)

private lemma thetaOp_iter_eq_derivs {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 4 y x) :
    thetaOp y x = x * deriv y x ∧
    thetaOp (thetaOp y) x = x * deriv y x + x ^ 2 * iteratedDeriv 2 y x ∧
    thetaOp (thetaOp (thetaOp y)) x =
      x * deriv y x + 3 * x ^ 2 * iteratedDeriv 2 y x + x ^ 3 * iteratedDeriv 3 y x ∧
    thetaOp (thetaOp (thetaOp (thetaOp y))) x =
      x * deriv y x + 7 * x ^ 2 * iteratedDeriv 2 y x +
        6 * x ^ 3 * iteratedDeriv 3 y x + x ^ 4 * iteratedDeriv 4 y x := by
  have hcd1 : ContDiffAt ℝ 3 (deriv y) x := contDiffAt_deriv_of_succ hy
  have hcd2 : ContDiffAt ℝ 2 (iteratedDeriv 2 y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact contDiffAt_deriv_of_succ hcd1
  have hcd3 : ContDiffAt ℝ 1 (iteratedDeriv 3 y) x := by
    rw [iteratedDeriv_succ]; exact contDiffAt_deriv_of_succ hcd2
  have hd_y1 : DifferentiableAt ℝ (deriv y) x := hcd1.differentiableAt (by decide)
  have hd_y2 : DifferentiableAt ℝ (iteratedDeriv 2 y) x := hcd2.differentiableAt (by decide)
  have hd_y3 : DifferentiableAt ℝ (iteratedDeriv 3 y) x := hcd3.differentiableAt (by decide)
  have ht2 : thetaOp (thetaOp y) =ᶠ[𝓝 x] fun t ↦ t * deriv y t + t ^ 2 * iteratedDeriv 2 y t := by
    filter_upwards [hy.eventually (by decide)] with t ht
    have hdt1 : DifferentiableAt ℝ (deriv y) t :=
      (contDiffAt_deriv_of_succ ht).differentiableAt (by decide)
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s)
        (1 * deriv y t + t * deriv (deriv y) t) t :=
      (hasDerivAt_id t).mul hdt1.hasDerivAt
    rw [thetaOp_apply, thetaOp_def, hd.deriv, ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ,
      iteratedDeriv_one]
    ring
  have ht3 : thetaOp (thetaOp (thetaOp y)) =ᶠ[𝓝 x]
      fun t ↦ t * deriv y t + 3 * t ^ 2 * iteratedDeriv 2 y t + t ^ 3 * iteratedDeriv 3 y t := by
    filter_upwards [ht2.eventuallyEq_nhds, hy.eventually (by decide)] with t ht2t ht
    have hct1 : ContDiffAt ℝ 3 (deriv y) t := contDiffAt_deriv_of_succ ht
    have hct2 : ContDiffAt ℝ 2 (iteratedDeriv 2 y) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact contDiffAt_deriv_of_succ hct1
    have hdt1 : DifferentiableAt ℝ (deriv y) t := hct1.differentiableAt (by decide)
    have hdt2 : DifferentiableAt ℝ (iteratedDeriv 2 y) t := hct2.differentiableAt (by decide)
    rw [thetaOp_apply, ht2t.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s + s ^ 2 * iteratedDeriv 2 y s)
        ((1 * deriv y t + t * deriv (deriv y) t) +
          (((2 : ℕ) : ℝ) * t ^ (2 - 1) * iteratedDeriv 2 y t +
            t ^ 2 * deriv (iteratedDeriv 2 y) t)) t :=
      ((hasDerivAt_id t).mul hdt1.hasDerivAt).add ((hasDerivAt_pow 2 t).mul hdt2.hasDerivAt)
    rw [hd.deriv, ← iteratedDeriv_succ (n := 2), ← iteratedDeriv_one (f := y),
      ← iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    ring
  have ht4 : thetaOp (thetaOp (thetaOp (thetaOp y))) x =
      x * deriv y x + 7 * x ^ 2 * iteratedDeriv 2 y x +
        6 * x ^ 3 * iteratedDeriv 3 y x + x ^ 4 * iteratedDeriv 4 y x := by
    rw [thetaOp_apply, ht3.deriv_eq]
    have hd : HasDerivAt
        (fun s : ℝ ↦ s * deriv y s + 3 * s ^ 2 * iteratedDeriv 2 y s +
          s ^ 3 * iteratedDeriv 3 y s)
        (((1 * deriv y x + x * deriv (deriv y) x) +
          (3 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) * iteratedDeriv 2 y x +
            3 * x ^ 2 * deriv (iteratedDeriv 2 y) x)) +
          (((3 : ℕ) : ℝ) * x ^ (3 - 1) * iteratedDeriv 3 y x +
            x ^ 3 * deriv (iteratedDeriv 3 y) x)) x :=
      (((hasDerivAt_id x).mul hd_y1.hasDerivAt).add
        (((hasDerivAt_pow 2 x).const_mul 3).mul hd_y2.hasDerivAt)).add
        ((hasDerivAt_pow 3 x).mul hd_y3.hasDerivAt)
    rw [hd.deriv, ← iteratedDeriv_succ (n := 3), ← iteratedDeriv_succ (n := 2),
      ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    ring
  exact ⟨rfl, ht2.eq_of_nhds, ht3.eq_of_nhds, ht4⟩

private lemma thetaOp_rpow_mul_linear (γ c₀ c₁ c₂ c₃ : ℝ) {g₀ g₁ g₂ g₃ : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (h₀ : DifferentiableAt ℝ g₀ x) (h₁ : DifferentiableAt ℝ g₁ x)
    (h₂ : DifferentiableAt ℝ g₂ x) (h₃ : DifferentiableAt ℝ g₃ x) :
    thetaOp (fun s ↦ s ^ γ * (c₀ * g₀ s + c₁ * g₁ s + c₂ * g₂ s + c₃ * g₃ s)) x =
      x ^ γ * (γ * (c₀ * g₀ x + c₁ * g₁ x + c₂ * g₂ x + c₃ * g₃ x) +
        (c₀ * thetaOp g₀ x + c₁ * thetaOp g₁ x + c₂ * thetaOp g₂ x + c₃ * thetaOp g₃ x)) := by
  have hd0 : DifferentiableAt ℝ (fun s ↦ c₀ * g₀ s) x := h₀.const_mul c₀
  have hd1 : DifferentiableAt ℝ (fun s ↦ c₁ * g₁ s) x := h₁.const_mul c₁
  have hd2 : DifferentiableAt ℝ (fun s ↦ c₂ * g₂ s) x := h₂.const_mul c₂
  have hd3 : DifferentiableAt ℝ (fun s ↦ c₃ * g₃ s) x := h₃.const_mul c₃
  have hd01 : DifferentiableAt ℝ (fun s ↦ c₀ * g₀ s + c₁ * g₁ s) x := hd0.add hd1
  have hd012 : DifferentiableAt ℝ (fun s ↦ c₀ * g₀ s + c₁ * g₁ s + c₂ * g₂ s) x := hd01.add hd2
  have hda : DifferentiableAt ℝ (fun s ↦ c₀ * g₀ s + c₁ * g₁ s + c₂ * g₂ s + c₃ * g₃ s) x :=
    hd012.add hd3
  rw [thetaOp_rpow_mul γ hx hda, thetaOp_add hd012 hd3, thetaOp_add hd01 hd2,
    thetaOp_add hd0 hd1, thetaOp_const_mul, thetaOp_const_mul, thetaOp_const_mul,
    thetaOp_const_mul]

private lemma thetaOp_iter_rpow_mul (γ : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : ContDiffAt ℝ 4 g x) :
    thetaOp (fun t ↦ t ^ γ * g t) x = x ^ γ * (γ * g x + thetaOp g x) ∧
    thetaOp (thetaOp (fun t ↦ t ^ γ * g t)) x =
      x ^ γ * (γ ^ 2 * g x + 2 * γ * thetaOp g x + thetaOp (thetaOp g) x) ∧
    thetaOp (thetaOp (thetaOp (fun t ↦ t ^ γ * g t))) x =
      x ^ γ * (γ ^ 3 * g x + 3 * γ ^ 2 * thetaOp g x + 3 * γ * thetaOp (thetaOp g) x +
        thetaOp (thetaOp (thetaOp g)) x) ∧
    thetaOp (thetaOp (thetaOp (thetaOp (fun t ↦ t ^ γ * g t)))) x =
      x ^ γ * (γ ^ 4 * g x + 4 * γ ^ 3 * thetaOp g x + 6 * γ ^ 2 * thetaOp (thetaOp g) x +
        4 * γ * thetaOp (thetaOp (thetaOp g)) x +
        thetaOp (thetaOp (thetaOp (thetaOp g))) x) := by
  have h1 : thetaOp (fun s ↦ s ^ γ * g s) =ᶠ[𝓝 x] fun t ↦ t ^ γ * (γ * g t + thetaOp g t) := by
    filter_upwards [eventually_gt_nhds hx, hg.eventually (by decide)] with t ht hgt
    exact thetaOp_rpow_mul γ ht (hgt.differentiableAt (by decide))
  have h2 : thetaOp (thetaOp (fun s ↦ s ^ γ * g s)) =ᶠ[𝓝 x]
      fun t ↦ t ^ γ * (γ ^ 2 * g t + 2 * γ * thetaOp g t + thetaOp (thetaOp g) t) := by
    filter_upwards [h1.eventuallyEq_nhds, eventually_gt_nhds hx, hg.eventually (by decide)]
      with t h1t ht hgt
    have hd0 := hgt.differentiableAt (by decide)
    have hd1 := (contDiffAt_thetaOp_of_succ hgt).differentiableAt (by decide)
    have hr := thetaOp_rpow_mul_linear γ γ 1 0 0 ht hd0 hd1 hd0 hd0
    simp only [one_mul, zero_mul, add_zero] at hr
    rw [thetaOp_apply, h1t.deriv_eq, ← thetaOp_apply, hr]; ring
  have h3 : thetaOp (thetaOp (thetaOp (fun s ↦ s ^ γ * g s))) =ᶠ[𝓝 x]
      fun t ↦ t ^ γ * (γ ^ 3 * g t + 3 * γ ^ 2 * thetaOp g t + 3 * γ * thetaOp (thetaOp g) t +
        thetaOp (thetaOp (thetaOp g)) t) := by
    filter_upwards [h2.eventuallyEq_nhds, eventually_gt_nhds hx, hg.eventually (by decide)]
      with t h2t ht hgt
    have hgt1 := contDiffAt_thetaOp_of_succ hgt
    have hd0 := hgt.differentiableAt (by decide)
    have hr := thetaOp_rpow_mul_linear γ (γ ^ 2) (2 * γ) 1 0 ht hd0
      (hgt1.differentiableAt (by decide))
      ((contDiffAt_thetaOp_of_succ hgt1).differentiableAt (by decide)) hd0
    simp only [one_mul, zero_mul, add_zero] at hr
    rw [thetaOp_apply, h2t.deriv_eq, ← thetaOp_apply, hr]; ring
  have h4 : thetaOp (thetaOp (thetaOp (thetaOp (fun s ↦ s ^ γ * g s)))) x =
      x ^ γ * (γ ^ 4 * g x + 4 * γ ^ 3 * thetaOp g x + 6 * γ ^ 2 * thetaOp (thetaOp g) x +
        4 * γ * thetaOp (thetaOp (thetaOp g)) x +
        thetaOp (thetaOp (thetaOp (thetaOp g))) x) := by
    have hgt1 := contDiffAt_thetaOp_of_succ hg
    have hgt2 := contDiffAt_thetaOp_of_succ hgt1
    have hr := thetaOp_rpow_mul_linear γ (γ ^ 3) (3 * γ ^ 2) (3 * γ) 1 hx
      (hg.differentiableAt (by decide)) (hgt1.differentiableAt (by decide))
      (hgt2.differentiableAt (by decide))
      ((contDiffAt_thetaOp_of_succ hgt2).differentiableAt (by decide))
    simp only [one_mul] at hr
    rw [thetaOp_apply, h3.deriv_eq, ← thetaOp_apply, hr]; ring
  exact ⟨h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds, h4⟩

private lemma thetaOp_poly_eval (P : ℝ[X]) (m : ℕ) (x : ℝ) :
    (thetaOp^[m] (fun t ↦ P.eval t)) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ m * P.coeff k * x ^ k := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact Polynomial.eval_eq_sum_range x
  | succ m ih =>
    rw [Function.iterate_succ_apply', thetaOp_apply]
    have hfun : thetaOp^[m] (fun t ↦ P.eval t) =
        fun t ↦ ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ m * P.coeff k * t ^ k :=
      funext ih
    rw [hfun, deriv_fun_sum fun k _ ↦ (differentiableAt_id.pow k).const_mul _, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [((hasDerivAt_pow k x).const_mul ((k : ℝ) ^ m * P.coeff k)).deriv]
    cases k with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring

private lemma hasSum_poly_mul_generalizedCoeff {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * Hypergeometric.generalizedCoeff a b x k)
      (x * deriv (hgSeries a b) x) ∧
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * Hypergeometric.generalizedCoeff a b x k)
      (x ^ 2 * iteratedDeriv 2 (hgSeries a b) x) ∧
    HasSum (fun k : ℕ ↦
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * Hypergeometric.generalizedCoeff a b x k)
      (x ^ 3 * iteratedDeriv 3 (hgSeries a b) x) ∧
    HasSum (fun k : ℕ ↦
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) *
          Hypergeometric.generalizedCoeff a b x k)
      (x ^ 4 * iteratedDeriv 4 (hgSeries a b) x) := by
  have hb_shift : ∀ m : ℕ, ∀ j (k : ℕ), (b j + (m : ℝ)) + (k : ℝ) ≠ 0 := fun m j k h ↦
    hb j (m + k) (by push_cast; linear_combination h)
  have hbase : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦
        (Nat.descFactorial k m : ℝ) * Hypergeometric.generalizedCoeff a b x k)
        (x ^ m * iteratedDeriv m (hgSeries a b) x) := by
    intro m
    rw [iteratedDeriv_hgSeries hpq m hb x, hgSeries_def]
    have hsum := ((summable_generalizedCoeff_of_le hpq (a := fun i ↦ a i + m)
      (hb_shift m) x).hasSum.mul_left
      (x ^ m * ((∏ i : Fin p, (ascPochhammer ℝ m).eval (a i)) /
        ∏ j : Fin q, (ascPochhammer ℝ m).eval (b j))))
    have hshift_sum : HasSum (fun k : ℕ ↦
        (Nat.descFactorial (k + m) m : ℝ) * Hypergeometric.generalizedCoeff a b x (k + m))
        (x ^ m * (((∏ i : Fin p, (ascPochhammer ℝ m).eval (a i)) /
          ∏ j : Fin q, (ascPochhammer ℝ m).eval (b j)) *
          ∑' k : ℕ, Hypergeometric.generalizedCoeff (fun i ↦ a i + m) (fun j ↦ b j + m) x k)) := by
      rw [← mul_assoc]
      refine hsum.congr_fun fun k ↦ ?_
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
      have hpoch_shift : ∀ {r : ℕ} (v : Fin r → ℝ),
          (∏ i : Fin r, (ascPochhammer ℝ (k + m)).eval (v i)) =
            (∏ i : Fin r, (ascPochhammer ℝ m).eval (v i)) *
              ∏ i : Fin r, (ascPochhammer ℝ k).eval (v i + m) := fun v ↦ by
        have h1 : ∀ i, (ascPochhammer ℝ (k + m)).eval (v i) =
            (ascPochhammer ℝ m).eval (v i) * (ascPochhammer ℝ k).eval (v i + m) := fun i ↦ by
          rw [add_comm k m, ← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X,
            eval_natCast]
        simp_rw [h1, prod_mul_distrib]
      have hdesc : ((k + m).descFactorial m : ℝ) * (k.factorial : ℝ) =
          ((k + m).factorial : ℝ) := by
        have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left m k)
        rw [Nat.add_sub_cancel, mul_comm] at hnat
        exact_mod_cast hnat
      have hfac_km : ((k + m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + m)
      have hfac_k : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hb_m : (∏ j : Fin q, (ascPochhammer ℝ m).eval (b j)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero (hb j) m
      have hb_k : (∏ j : Fin q, (ascPochhammer ℝ k).eval (b j + m)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero (hb_shift m j) k
      have hdesc_ne : ((k + m).descFactorial m : ℝ) ≠ 0 := fun h0 ↦
        hfac_km (by rw [← hdesc, h0, zero_mul])
      rw [hpoch_shift a, hpoch_shift b, pow_add, ← hdesc]
      field_simp [hfac_k, hdesc_ne, hb_m, hb_k]
    have hzero : ∑ k ∈ range m,
        (Nat.descFactorial k m : ℝ) * Hypergeometric.generalizedCoeff a b x k = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk), Nat.cast_zero, zero_mul]
    exact (hasSum_nat_add_iff' m).mp (by rwa [hzero, sub_zero])
  have hcast : ∀ (k r : ℕ),
      (k.descFactorial (r + 1) : ℝ) = ((k : ℝ) - r) * (k.descFactorial r : ℝ) := fun k r ↦ by
    by_cases hkr : r ≤ k
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkr]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
  refine ⟨by simpa [iteratedDeriv_one, Nat.descFactorial_one] using hbase 1,
    (hbase 2).congr_fun fun k ↦ by rw [hcast k 1, Nat.descFactorial_one]; push_cast; ring,
    (hbase 3).congr_fun fun k ↦ by
      rw [hcast k 2, hcast k 1, Nat.descFactorial_one]; push_cast; ring,
    (hbase 4).congr_fun fun k ↦ by
      rw [hcast k 3, hcast k 2, hcast k 1, Nat.descFactorial_one]; push_cast; ring⟩

private lemma prod_vec2 (f : ℝ → ℝ) (u₁ u₂ : ℝ) :
    (∏ i : Fin 2, f (![u₁, u₂] i)) = f u₁ * f u₂ := by
  rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma prod_vec3 (f : ℝ → ℝ) (u₁ u₂ u₃ : ℝ) :
    (∏ i : Fin 3, f (![u₁, u₂, u₃] i)) = f u₁ * f u₂ * f u₃ := by
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

private lemma hgSeries_comp_perm_lower {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (τ : Equiv.Perm (Fin q)) (x : ℝ) :
    hgSeries a (b ∘ τ) x = hgSeries a b x := by
  rw [hgSeries_def, hgSeries_def]
  exact tsum_congr fun k ↦ Hypergeometric.generalizedCoeff_comp_perm_lower a b x k τ

private lemma poly_eval_sum_ode {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (evalRingHom x) f s

private lemma poly_coeff_sum_ode {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma sum_poly_shift_zero_at_zero (P : ℝ[X]) (B : ℕ → ℝ) (hB0 : B 0 = 0) (x : ℝ) :
    ∑ k ∈ range (P.natDegree + 1), B k * P.coeff k * x ^ k =
      x * ∑ k ∈ range (P.natDegree + 1), B (k + 1) * P.coeff (k + 1) * x ^ k := by
  have hext : ∑ k ∈ range (P.natDegree + 1), B k * P.coeff k * x ^ k =
      ∑ k ∈ range (P.natDegree + 2), B k * P.coeff k * x ^ k := by
    refine sum_subset (range_mono (by omega)) fun k _ hk ↦ ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hk; omega),
      mul_zero, zero_mul]
  rw [hext, sum_range_succ', hB0, zero_mul, zero_mul, add_zero, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring

private lemma poly_eval_eq_const_mul_hgSeries_of_coeff {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (P : ℝ[X])
    (hcoeff : ∀ k : ℕ, P.coeff k = P.eval 0 * Hypergeometric.generalizedCoeff a b (-1) k)
    (x : ℝ) :
    P.eval x = P.eval 0 * hgSeries a b (-x) := by
  have htsum_eq : P.eval x =
      ∑' k : ℕ, P.eval 0 * Hypergeometric.generalizedCoeff a b (-x) k := by
    rw [tsum_eq_sum (s := range (P.natDegree + 1))]
    · rw [Polynomial.eval_eq_sum_range x]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hcoeff k, generalizedCoeff_eq_one_mul_pow a b (-1) k,
        generalizedCoeff_eq_one_mul_pow a b (-x) k,
        show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow, neg_one_mul]]
      ring
    · intro k hk
      have hlt : P.natDegree < k := by rw [mem_range] at hk; omega
      have h0 := hcoeff k
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        generalizedCoeff_eq_one_mul_pow a b (-1) k] at h0
      rw [generalizedCoeff_eq_one_mul_pow a b (-x) k,
        show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow, neg_one_mul]]
      linear_combination -(x ^ k) * h0
  rw [htsum_eq, hgSeries_def, tsum_mul_left]

private lemma poly_eval_eq_const_mul_hgSeries_of_rec_pos {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (P : ℝ[X])
    (hb : ∀ j : Fin q, ∀ k : ℕ, b j + (k : ℝ) ≠ 0)
    (hpos : ∀ t : ℝ, 0 < t →
      (∑ k ∈ range (P.natDegree + 1),
        C (((k + 1 : ℝ) * ∏ j : Fin q, (b j + (k : ℝ))) * P.coeff (k + 1) +
          (∏ i : Fin p, (a i + (k : ℝ))) * P.coeff k) * X ^ k).eval t = 0)
    (x : ℝ) :
    P.eval x = P.eval 0 * hgSeries a b (-x) := by
  let Q : ℝ[X] := ∑ k ∈ range (P.natDegree + 1),
    C (((k + 1 : ℝ) * ∏ j : Fin q, (b j + (k : ℝ))) * P.coeff (k + 1) +
      (∏ i : Fin p, (a i + (k : ℝ))) * P.coeff k) * X ^ k
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot Q ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ hpos t ht)
  have hrec : ∀ k : ℕ,
      ((k + 1 : ℝ) * ∏ j : Fin q, (b j + (k : ℝ))) * P.coeff (k + 1) +
        (∏ i : Fin p, (a i + (k : ℝ))) * P.coeff k = 0 := by
    intro k
    by_cases hk : k < P.natDegree + 1
    · have hcoeff : Q.coeff k = 0 := by rw [hQ_zero, coeff_zero]
      rw [poly_coeff_sum_ode] at hcoeff
      simpa only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        mem_range, hk, ↓reduceIte] using hcoeff
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, add_zero]
  refine poly_eval_eq_const_mul_hgSeries_of_coeff a b P (fun k ↦ ?_) x
  induction k with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hden : (k + 1 : ℝ) * ∏ j : Fin q, (b j + (k : ℝ)) ≠ 0 :=
      mul_ne_zero hk1 (prod_ne_zero_iff.mpr fun j _ ↦ hb j k)
    have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hb_poch : ∀ j : Fin q, (ascPochhammer ℝ (k + 1)).eval (b j) ≠ 0 :=
      fun j ↦ ascPochhammer_eval_ne_zero (hb j) (k + 1)
    have hgrec := Hypergeometric.mul_generalizedCoeff_succ a b (-1) k hfac hb_poch
    have hdiff : ((k + 1 : ℝ) * ∏ j : Fin q, (b j + (k : ℝ))) *
        (P.coeff (k + 1) - P.eval 0 * Hypergeometric.generalizedCoeff a b (-1) (k + 1)) = 0 := by
      have hr := hrec k
      rw [ih] at hr
      linear_combination hr - P.eval 0 * hgrec
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hden)

end RealEulerOp

/-! ### 2. Third-Order `₂F₂` Differential Equations and Frobenius-Polynomial Uniqueness -/

section DiffOp2F2

/-- Third-order differential operator annihilating `₂F₂(a₁, a₂; b₁, b₂; -x)`. -/
def diffOp2F2Neg (a₁ a₂ b₁ b₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * iteratedDeriv 3 y x +
    x * (b₁ + b₂ + 1 + x) * iteratedDeriv 2 y x +
    (b₁ * b₂ + x * (a₁ + a₂ + 1)) * deriv y x +
    a₁ * a₂ * y x

/-- Definitional expansion of `diffOp2F2Neg`. -/
theorem diffOp2F2Neg_def (a₁ a₂ b₁ b₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ y x =
      x ^ 2 * iteratedDeriv 3 y x +
        x * (b₁ + b₂ + 1 + x) * iteratedDeriv 2 y x +
        (b₁ * b₂ + x * (a₁ + a₂ + 1)) * deriv y x +
        a₁ * a₂ * y x := rfl

/-- Third-order differential operator annihilating `₂F₂(a₁, a₂; b₁, b₂; x)`. -/
def diffOp2F2Pos (a₁ a₂ b₁ b₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * iteratedDeriv 3 y x +
    x * (b₁ + b₂ + 1 - x) * iteratedDeriv 2 y x +
    (b₁ * b₂ - x * (a₁ + a₂ + 1)) * deriv y x -
    a₁ * a₂ * y x

/-- Definitional expansion of `diffOp2F2Pos`. -/
theorem diffOp2F2Pos_def (a₁ a₂ b₁ b₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp2F2Pos a₁ a₂ b₁ b₂ y x =
      x ^ 2 * iteratedDeriv 3 y x +
        x * (b₁ + b₂ + 1 - x) * iteratedDeriv 2 y x +
        (b₁ * b₂ - x * (a₁ + a₂ + 1)) * deriv y x -
        a₁ * a₂ * y x := rfl

private lemma diffOp2F2Neg_eq_thetaOp (a₁ a₂ b₁ b₂ : ℝ) {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 4 y x) :
    x * diffOp2F2Neg a₁ a₂ b₁ b₂ y x =
      (thetaOp (thetaOp (thetaOp y)) x +
        (b₁ + b₂ - 2) * thetaOp (thetaOp y) x +
        (b₁ - 1) * (b₂ - 1) * thetaOp y x) +
      x * (thetaOp (thetaOp y) x + (a₁ + a₂) * thetaOp y x + a₁ * a₂ * y x) := by
  obtain ⟨ht1, ht2, ht3, _⟩ := thetaOp_iter_eq_derivs hy
  rw [diffOp2F2Neg_def, ht1, ht2, ht3]; ring

/-- `hgSeries ![a₁, a₂] ![b₁, b₂]` satisfies `diffOp2F2Pos a₁ a₂ b₁ b₂` everywhere on `ℝ`. -/
theorem diffOp2F2Pos_hgSeries (a₁ a₂ b₁ b₂ : ℝ)
    (hb : ∀ k : ℕ, b₁ + (k : ℝ) ≠ 0 ∧ b₂ + (k : ℝ) ≠ 0) (x : ℝ) :
    diffOp2F2Pos a₁ a₂ b₁ b₂ (hgSeries ![a₁, a₂] ![b₁, b₂]) x = 0 := by
  have hb' : ∀ j : Fin 2, ∀ k : ℕ, (![b₁, b₂] : Fin 2 → ℝ) j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa using (hb k).1
    · simpa using (hb k).2
  have hsum0 := (summable_generalizedCoeff_of_le (le_refl 2) (a := ![a₁, a₂]) hb' x).hasSum
  obtain ⟨hsum1, hsum2, hsum3, _⟩ :=
    hasSum_poly_mul_generalizedCoeff (le_refl 2) (a := ![a₁, a₂]) hb' x
  have hmul : x * diffOp2F2Pos a₁ a₂ b₁ b₂ (hgSeries ![a₁, a₂] ![b₁, b₂]) x = 0 := by
    have hL : HasSum (fun k : ℕ ↦
        (k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1) *
          Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] x k)
        (x ^ 3 * iteratedDeriv 3 (hgSeries ![a₁, a₂] ![b₁, b₂]) x +
          (b₁ + b₂ + 1) * (x ^ 2 * iteratedDeriv 2 (hgSeries ![a₁, a₂] ![b₁, b₂]) x) +
          (b₁ * b₂) * (x * deriv (hgSeries ![a₁, a₂] ![b₁, b₂]) x)) :=
      ((hsum3.add (hsum2.mul_left (b₁ + b₂ + 1))).add (hsum1.mul_left (b₁ * b₂))).congr_fun
        fun k ↦ by ring
    have hR : HasSum (fun k : ℕ ↦
        x * (((k : ℝ) + a₁) * ((k : ℝ) + a₂) *
          Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] x k))
        (x * (x ^ 2 * iteratedDeriv 2 (hgSeries ![a₁, a₂] ![b₁, b₂]) x +
          (a₁ + a₂ + 1) * (x * deriv (hgSeries ![a₁, a₂] ![b₁, b₂]) x) +
          a₁ * a₂ * hgSeries ![a₁, a₂] ![b₁, b₂] x)) :=
      (((hsum2.add (hsum1.mul_left (a₁ + a₂ + 1))).add
        (hsum0.mul_left (a₁ * a₂))).mul_left x).congr_fun fun k ↦ by ring
    have hL_shift : HasSum (fun k : ℕ ↦
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) *
          Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] x (k + 1))
        (x ^ 3 * iteratedDeriv 3 (hgSeries ![a₁, a₂] ![b₁, b₂]) x +
          (b₁ + b₂ + 1) * (x ^ 2 * iteratedDeriv 2 (hgSeries ![a₁, a₂] ![b₁, b₂]) x) +
          (b₁ * b₂) * (x * deriv (hgSeries ![a₁, a₂] ![b₁, b₂]) x)) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hL
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h1
      refine h1.congr_fun fun k ↦ ?_; push_cast; ring
    have heq_terms : ∀ k : ℕ,
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) *
          Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] x (k + 1) =
        x * (((k : ℝ) + a₁) * ((k : ℝ) + a₂) *
          Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] x k) := by
      intro k
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
      have hb_poch : ∀ j : Fin 2, (ascPochhammer ℝ (k + 1)).eval ((![b₁, b₂] : Fin 2 → ℝ) j) ≠ 0 :=
        fun j ↦ ascPochhammer_eval_ne_zero (hb' j) (k + 1)
      have hrec := Hypergeometric.mul_generalizedCoeff_succ ![a₁, a₂] ![b₁, b₂] x k hfac hb_poch
      rw [prod_vec2 (fun u ↦ u + (k : ℝ)), prod_vec2 (fun u ↦ u + (k : ℝ))] at hrec
      linear_combination hrec
    have heq := hL_shift.unique (hR.congr_fun heq_terms)
    rw [diffOp2F2Pos_def]
    linear_combination heq
  by_cases hx : x = 0
  · subst hx
    rw [diffOp2F2Pos_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      sub_zero, hgSeries_zero, mul_one, deriv_hgSeries (le_refl 2) hb' 0]
    rw [prod_vec2 (fun u ↦ u), prod_vec2 (fun u ↦ u)]
    have hb1_0 : b₁ ≠ 0 := by simpa using (hb 0).1
    have hb2_0 : b₂ ≠ 0 := by simpa using (hb 0).2
    field_simp [hb1_0, hb2_0]; ring
  · exact (mul_eq_zero.mp hmul).resolve_left hx

private lemma diffOp2F2Neg_comp_neg (a₁ a₂ b₁ b₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ f (-t)) x = -diffOp2F2Pos a₁ a₂ b₁ b₂ f (-x) := by
  rw [diffOp2F2Neg_def, diffOp2F2Pos_def]
  have hd1 : deriv (fun t : ℝ ↦ f (-t)) x = -deriv f (-x) := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one, iteratedDeriv_comp_neg]; ring
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ f (-t)) x = iteratedDeriv 2 f (-x) := by
    rw [iteratedDeriv_comp_neg]; ring
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ f (-t)) x = -iteratedDeriv 3 f (-x) := by
    rw [iteratedDeriv_comp_neg]; ring
  rw [hd1, hd2, hd3]; ring

/-- `t ↦ hgSeries ![a₁, a₂] ![b₁, b₂] (-t)` satisfies `diffOp2F2Neg a₁ a₂ b₁ b₂` on `ℝ`. -/
theorem diffOp2F2Neg_hgSeries (a₁ a₂ b₁ b₂ : ℝ)
    (hb : ∀ k : ℕ, b₁ + (k : ℝ) ≠ 0 ∧ b₂ + (k : ℝ) ≠ 0) (x : ℝ) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ hgSeries ![a₁, a₂] ![b₁, b₂] (-t)) x = 0 := by
  rw [diffOp2F2Neg_comp_neg, diffOp2F2Pos_hgSeries a₁ a₂ b₁ b₂ hb (-x), neg_zero]

private lemma diffOp2F2Neg_rpow_mul_branch (a₁ a₂ b₁ b₂ : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : ContDiffAt ℝ 4 g x) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₁) * g t) x =
      x ^ (1 - b₁) * diffOp2F2Neg (a₁ - b₁ + 1) (a₂ - b₁ + 1) (2 - b₁) (b₂ - b₁ + 1) g x := by
  have hmul_cd : ContDiffAt ℝ 4 (fun t : ℝ ↦ t ^ (1 - b₁) * g t) x :=
    (Real.contDiffAt_rpow_const_of_ne hx.ne').mul hg
  have h1 := diffOp2F2Neg_eq_thetaOp a₁ a₂ b₁ b₂ hmul_cd
  have h2 := diffOp2F2Neg_eq_thetaOp (a₁ - b₁ + 1) (a₂ - b₁ + 1) (2 - b₁) (b₂ - b₁ + 1) hg
  obtain ⟨ht1, ht2, ht3, _⟩ := thetaOp_iter_rpow_mul (1 - b₁) hx hg
  have hmul : x * diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₁) * g t) x =
      x * (x ^ (1 - b₁) *
        diffOp2F2Neg (a₁ - b₁ + 1) (a₂ - b₁ + 1) (2 - b₁) (b₂ - b₁ + 1) g x) := by
    rw [h1, ht1, ht2, ht3]
    linear_combination x ^ (1 - b₁) * (-h2)
  exact mul_left_cancel₀ hx.ne' hmul

private lemma diffOp2F2Neg_swap_b (a₁ a₂ b₁ b₂ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ y x = diffOp2F2Neg a₁ a₂ b₂ b₁ y x := by
  rw [diffOp2F2Neg_def, diffOp2F2Neg_def]; ring

/-- Second fundamental Frobenius solution (`x^{1 - b₁}` branch) of `diffOp2F2Neg`. -/
theorem diffOp2F2Neg_branch1 (a₁ a₂ b₁ b₂ : ℝ)
    (hb : ∀ k : ℕ, 2 - b₁ + (k : ℝ) ≠ 0 ∧ b₂ - b₁ + 1 + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₁) *
      hgSeries ![a₁ - b₁ + 1, a₂ - b₁ + 1] ![2 - b₁, b₂ - b₁ + 1] (-t)) x = 0 := by
  have hb' : ∀ j : Fin 2, ∀ k : ℕ, (![2 - b₁, b₂ - b₁ + 1] : Fin 2 → ℝ) j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa using (hb k).1
    · simpa using (hb k).2
  have hcd : ContDiffAt ℝ 4
      (fun t : ℝ ↦ hgSeries ![a₁ - b₁ + 1, a₂ - b₁ + 1] ![2 - b₁, b₂ - b₁ + 1] (-t)) x :=
    (((contDiff_hgSeries (le_refl 2) (a := ![a₁ - b₁ + 1, a₂ - b₁ + 1]) hb').comp
      contDiff_neg).contDiffAt).of_le (by simp)
  rw [diffOp2F2Neg_rpow_mul_branch a₁ a₂ b₁ b₂ hx hcd,
    diffOp2F2Neg_hgSeries (a₁ - b₁ + 1) (a₂ - b₁ + 1) (2 - b₁) (b₂ - b₁ + 1) hb x, mul_zero]

/-- Third fundamental Frobenius solution (`x^{1 - b₂}` branch) of `diffOp2F2Neg`. -/
theorem diffOp2F2Neg_branch2 (a₁ a₂ b₁ b₂ : ℝ)
    (hb : ∀ k : ℕ, b₁ - b₂ + 1 + (k : ℝ) ≠ 0 ∧ 2 - b₂ + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₂) *
      hgSeries ![a₁ - b₂ + 1, a₂ - b₂ + 1] ![b₁ - b₂ + 1, 2 - b₂] (-t)) x = 0 := by
  rw [diffOp2F2Neg_swap_b]
  have hsw : (![b₁ - b₂ + 1, 2 - b₂] : Fin 2 → ℝ) = ![2 - b₂, b₁ - b₂ + 1] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  simp_rw [hsw, hgSeries_comp_perm_lower]
  exact diffOp2F2Neg_branch1 a₁ a₂ b₂ b₁ (fun k ↦ ⟨(hb k).2, (hb k).1⟩) hx

private lemma diffOp2F2Neg_poly_eq_eval (a₁ a₂ b₁ b₂ : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ P.eval t) x =
      (∑ k ∈ range (P.natDegree + 1),
        C (((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * P.coeff (k + 1) +
          ((k : ℝ) + a₁) * ((k : ℝ) + a₂) * P.coeff k) * X ^ k).eval x := by
  have h1 := diffOp2F2Neg_eq_thetaOp a₁ a₂ b₁ b₂
    ((contDiff_poly_eval P).contDiffAt.of_le (by simp)) (x := x)
  have ht1 : thetaOp (fun t ↦ P.eval t) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) * P.coeff k * x ^ k := by
    simpa using thetaOp_poly_eval P 1 x
  have ht2 : thetaOp (thetaOp (fun t ↦ P.eval t)) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ 2 * P.coeff k * x ^ k :=
    thetaOp_poly_eval P 2 x
  have ht3 : thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t))) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ 3 * P.coeff k * x ^ k :=
    thetaOp_poly_eval P 3 x
  have hL : (thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t))) x +
      (b₁ + b₂ - 2) * thetaOp (thetaOp (fun t ↦ P.eval t)) x +
      (b₁ - 1) * (b₂ - 1) * thetaOp (fun t ↦ P.eval t) x) =
      x * ∑ k ∈ range (P.natDegree + 1),
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * P.coeff (k + 1) * x ^ k := by
    rw [ht3, ht2, ht1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    have hcomb : ∑ k ∈ range (P.natDegree + 1),
        ((k : ℝ) ^ 3 * P.coeff k * x ^ k +
          (b₁ + b₂ - 2) * ((k : ℝ) ^ 2 * P.coeff k * x ^ k) +
          (b₁ - 1) * (b₂ - 1) * ((k : ℝ) * P.coeff k * x ^ k)) =
        ∑ k ∈ range (P.natDegree + 1),
          ((k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1)) * P.coeff k * x ^ k :=
      sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, sum_poly_shift_zero_at_zero P
      (fun k ↦ (k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1)) (by simp) x]
    congr 1; exact sum_congr rfl fun k _ ↦ by push_cast; ring
  have hR : (thetaOp (thetaOp (fun t ↦ P.eval t)) x +
      (a₁ + a₂) * thetaOp (fun t ↦ P.eval t) x + a₁ * a₂ * P.eval x) =
      ∑ k ∈ range (P.natDegree + 1),
        ((k : ℝ) + a₁) * ((k : ℝ) + a₂) * P.coeff k * x ^ k := by
    rw [ht2, ht1, Polynomial.eval_eq_sum_range x, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hL, hR, ← mul_add, ← sum_add_distrib] at h1
  rw [mul_left_cancel₀ hx.ne' h1, poly_eval_sum_ode]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- **Frobenius-polynomial uniqueness for `diffOp2F2Neg`**: if `P : ℝ[X]` satisfies
`diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₂) * P.eval t) x = 0` for all `x > 0`, and the shifted
lower parameters `b₁ - b₂ + 1` and `2 - b₂` are non-resonant, then
`P(x) = P(0) * ₂F₂(a₁ - b₂ + 1, a₂ - b₂ + 1; b₁ - b₂ + 1, 2 - b₂; -x)` for all `x : ℝ`. -/
theorem eq_const_mul_hgSeries_of_diffOp2F2Neg_rpow_mul_poly (a₁ a₂ b₁ b₂ : ℝ) (P : ℝ[X])
    (hb₁ : ∀ k : ℕ, b₁ - b₂ + 1 + (k : ℝ) ≠ 0) (hb₂ : ∀ k : ℕ, 2 - b₂ + (k : ℝ) ≠ 0)
    (hode : ∀ x : ℝ, 0 < x → diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ t ^ (1 - b₂) * P.eval t) x = 0)
    (x : ℝ) :
    P.eval x = P.eval 0 *
      hgSeries ![a₁ - b₂ + 1, a₂ - b₂ + 1] ![b₁ - b₂ + 1, 2 - b₂] (-x) := by
  let a' : Fin 2 → ℝ := ![a₁ - b₂ + 1, a₂ - b₂ + 1]
  let b' : Fin 2 → ℝ := ![b₁ - b₂ + 1, 2 - b₂]
  have hb' : ∀ j : Fin 2, ∀ k : ℕ, b' j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa [b'] using hb₁ k
    · simpa [b'] using hb₂ k
  refine poly_eval_eq_const_mul_hgSeries_of_rec_pos a' b' P hb' (fun t ht ↦ ?_) x
  have h1 := hode t ht
  rw [diffOp2F2Neg_swap_b,
    diffOp2F2Neg_rpow_mul_branch a₁ a₂ b₂ b₁ ht
      ((contDiff_poly_eval P).contDiffAt.of_le (by simp)),
    diffOp2F2Neg_swap_b] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  rw [diffOp2F2Neg_poly_eq_eval (a₁ - b₂ + 1) (a₂ - b₂ + 1) (b₁ - b₂ + 1) (2 - b₂) P ht] at h2
  convert h2 using 2
  refine sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [prod_vec2 (fun u ↦ u + (k : ℝ)), prod_vec2 (fun u ↦ u + (k : ℝ))]
  ring

end DiffOp2F2

/-! ### 3. Fourth-Order `₃F₃` Differential Operator and Frobenius-Polynomial Uniqueness -/

section DiffOp3F3

/-- Fourth-order differential operator annihilating `₃F₃(a₁, a₂, a₃; b₁, b₂, b₃; -x)`. -/
def diffOp3F3Neg (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 3 * iteratedDeriv 4 y x +
    x ^ 2 * (b₁ + b₂ + b₃ + 3 + x) * iteratedDeriv 3 y x +
    x * (b₁ * b₂ + b₁ * b₃ + b₂ * b₃ + b₁ + b₂ + b₃ + 1 +
      x * (a₁ + a₂ + a₃ + 3)) * iteratedDeriv 2 y x +
    (b₁ * b₂ * b₃ + x * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃ + a₁ + a₂ + a₃ + 1)) * deriv y x +
    a₁ * a₂ * a₃ * y x

/-- Definitional expansion of `diffOp3F3Neg`. -/
theorem diffOp3F3Neg_def (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ y x =
      x ^ 3 * iteratedDeriv 4 y x +
        x ^ 2 * (b₁ + b₂ + b₃ + 3 + x) * iteratedDeriv 3 y x +
        x * (b₁ * b₂ + b₁ * b₃ + b₂ * b₃ + b₁ + b₂ + b₃ + 1 +
          x * (a₁ + a₂ + a₃ + 3)) * iteratedDeriv 2 y x +
        (b₁ * b₂ * b₃ + x * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃ + a₁ + a₂ + a₃ + 1)) * deriv y x +
        a₁ * a₂ * a₃ * y x := rfl

private lemma diffOp3F3Neg_swap_b₁₃ (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ y x = diffOp3F3Neg a₁ a₂ a₃ b₃ b₂ b₁ y x := by
  rw [diffOp3F3Neg_def, diffOp3F3Neg_def]; ring

private lemma diffOp3F3Neg_swap_b₂₃ (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ y x = diffOp3F3Neg a₁ a₂ a₃ b₁ b₃ b₂ y x := by
  rw [diffOp3F3Neg_def, diffOp3F3Neg_def]; ring

private lemma diffOp3F3Neg_eq_thetaOp (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 4 y x) :
    x * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ y x =
      (thetaOp (thetaOp (thetaOp (thetaOp y))) x +
        (b₁ + b₂ + b₃ - 3) * thetaOp (thetaOp (thetaOp y)) x +
        ((b₁ - 1) * (b₂ - 1) + (b₁ - 1) * (b₃ - 1) + (b₂ - 1) * (b₃ - 1)) *
          thetaOp (thetaOp y) x +
        (b₁ - 1) * (b₂ - 1) * (b₃ - 1) * thetaOp y x) +
      x * (thetaOp (thetaOp (thetaOp y)) x +
        (a₁ + a₂ + a₃) * thetaOp (thetaOp y) x +
        (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) * thetaOp y x +
        a₁ * a₂ * a₃ * y x) := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := thetaOp_iter_eq_derivs hy
  rw [diffOp3F3Neg_def, ht1, ht2, ht3, ht4]; ring

/-- `t ↦ hgSeries ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-t)` satisfies `diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃`
everywhere on `ℝ`. -/
theorem diffOp3F3Neg_hgSeries (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hb : ∀ k : ℕ, b₁ + (k : ℝ) ≠ 0 ∧ b₂ + (k : ℝ) ≠ 0 ∧ b₃ + (k : ℝ) ≠ 0) (x : ℝ) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃
      (fun t ↦ hgSeries ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-t)) x = 0 := by
  have hb' : ∀ j : Fin 3, ∀ k : ℕ, (![b₁, b₂, b₃] : Fin 3 → ℝ) j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa using (hb k).1
    · simpa using (hb k).2.1
    · simpa using (hb k).2.2
  have hsum0 :=
    (summable_generalizedCoeff_of_le (le_refl 3) (a := ![a₁, a₂, a₃]) hb' (-x)).hasSum
  obtain ⟨hsum1, hsum2, hsum3, hsum4⟩ :=
    hasSum_poly_mul_generalizedCoeff (le_refl 3) (a := ![a₁, a₂, a₃]) hb' (-x)
  let F := hgSeries ![a₁, a₂, a₃] ![b₁, b₂, b₃]
  have hd1 : deriv (fun t : ℝ ↦ F (-t)) x = -deriv F (-x) := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one, iteratedDeriv_comp_neg]; ring
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ F (-t)) x = iteratedDeriv 2 F (-x) := by
    rw [iteratedDeriv_comp_neg]; ring
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ F (-t)) x = -iteratedDeriv 3 F (-x) := by
    rw [iteratedDeriv_comp_neg]; ring
  have hd4 : iteratedDeriv 4 (fun t : ℝ ↦ F (-t)) x = iteratedDeriv 4 F (-x) := by
    rw [iteratedDeriv_comp_neg]; ring
  have hmul : (-x) * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ F (-t)) x = 0 := by
    have hL : HasSum (fun k : ℕ ↦
        (k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1) * ((k : ℝ) + b₃ - 1) *
          Hypergeometric.generalizedCoeff ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) k)
        ((-x) ^ 4 * iteratedDeriv 4 F (-x) +
          (b₁ + b₂ + b₃ + 3) * ((-x) ^ 3 * iteratedDeriv 3 F (-x)) +
          (b₁ * b₂ + b₁ * b₃ + b₂ * b₃ + b₁ + b₂ + b₃ + 1) *
            ((-x) ^ 2 * iteratedDeriv 2 F (-x)) +
          (b₁ * b₂ * b₃) * ((-x) * deriv F (-x))) :=
      (((hsum4.add (hsum3.mul_left (b₁ + b₂ + b₃ + 3))).add
        (hsum2.mul_left (b₁ * b₂ + b₁ * b₃ + b₂ * b₃ + b₁ + b₂ + b₃ + 1))).add
        (hsum1.mul_left (b₁ * b₂ * b₃))).congr_fun fun k ↦ by ring
    have hR : HasSum (fun k : ℕ ↦
        (-x) * (((k : ℝ) + a₁) * ((k : ℝ) + a₂) * ((k : ℝ) + a₃) *
          Hypergeometric.generalizedCoeff ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) k))
        ((-x) * ((-x) ^ 3 * iteratedDeriv 3 F (-x) +
          (a₁ + a₂ + a₃ + 3) * ((-x) ^ 2 * iteratedDeriv 2 F (-x)) +
          (a₁ * a₂ + a₁ * a₃ + a₂ * a₃ + a₁ + a₂ + a₃ + 1) * ((-x) * deriv F (-x)) +
          a₁ * a₂ * a₃ * F (-x))) :=
      ((((hsum3.add (hsum2.mul_left (a₁ + a₂ + a₃ + 3))).add
        (hsum1.mul_left (a₁ * a₂ + a₁ * a₃ + a₂ * a₃ + a₁ + a₂ + a₃ + 1))).add
        (hsum0.mul_left (a₁ * a₂ * a₃))).mul_left (-x)).congr_fun fun k ↦ by ring
    have hL_shift : HasSum (fun k : ℕ ↦
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * ((k : ℝ) + b₃) *
          Hypergeometric.generalizedCoeff ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) (k + 1))
        ((-x) ^ 4 * iteratedDeriv 4 F (-x) +
          (b₁ + b₂ + b₃ + 3) * ((-x) ^ 3 * iteratedDeriv 3 F (-x)) +
          (b₁ * b₂ + b₁ * b₃ + b₂ * b₃ + b₁ + b₂ + b₃ + 1) *
            ((-x) ^ 2 * iteratedDeriv 2 F (-x)) +
          (b₁ * b₂ * b₃) * ((-x) * deriv F (-x))) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hL
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h1
      refine h1.congr_fun fun k ↦ ?_; push_cast; ring
    have heq_terms : ∀ k : ℕ,
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * ((k : ℝ) + b₃) *
          Hypergeometric.generalizedCoeff ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) (k + 1) =
        (-x) * (((k : ℝ) + a₁) * ((k : ℝ) + a₂) * ((k : ℝ) + a₃) *
          Hypergeometric.generalizedCoeff ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) k) := by
      intro k
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
      have hb_poch : ∀ j : Fin 3,
          (ascPochhammer ℝ (k + 1)).eval ((![b₁, b₂, b₃] : Fin 3 → ℝ) j) ≠ 0 :=
        fun j ↦ ascPochhammer_eval_ne_zero (hb' j) (k + 1)
      have hrec := Hypergeometric.mul_generalizedCoeff_succ ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-x) k
        hfac hb_poch
      rw [prod_vec3 (fun u ↦ u + (k : ℝ)), prod_vec3 (fun u ↦ u + (k : ℝ))] at hrec
      linear_combination hrec
    have heq := hL_shift.unique (hR.congr_fun heq_terms)
    rw [diffOp3F3Neg_def, hd1, hd2, hd3, hd4]
    linear_combination -heq
  by_cases hx : x = 0
  · subst hx
    rw [diffOp3F3Neg_def, hd1]
    simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, F, hgSeries_zero, mul_one, deriv_hgSeries (le_refl 3) hb' 0]
    rw [prod_vec3 (fun u ↦ u), prod_vec3 (fun u ↦ u)]
    have hb1_0 : b₁ ≠ 0 := by simpa using (hb 0).1
    have hb2_0 : b₂ ≠ 0 := by simpa using (hb 0).2.1
    have hb3_0 : b₃ ≠ 0 := by simpa using (hb 0).2.2
    field_simp [hb1_0, hb2_0, hb3_0]; ring
  · exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hx)

private lemma diffOp3F3Neg_rpow_mul_branch (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : ContDiffAt ℝ 4 g x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₃) * g t) x =
      x ^ (1 - b₃) *
        diffOp3F3Neg (a₁ - b₃ + 1) (a₂ - b₃ + 1) (a₃ - b₃ + 1)
          (b₁ - b₃ + 1) (b₂ - b₃ + 1) (2 - b₃) g x := by
  have hmul_cd : ContDiffAt ℝ 4 (fun t : ℝ ↦ t ^ (1 - b₃) * g t) x :=
    (Real.contDiffAt_rpow_const_of_ne hx.ne').mul hg
  have h1 := diffOp3F3Neg_eq_thetaOp a₁ a₂ a₃ b₁ b₂ b₃ hmul_cd
  have h2 := diffOp3F3Neg_eq_thetaOp (a₁ - b₃ + 1) (a₂ - b₃ + 1) (a₃ - b₃ + 1)
    (b₁ - b₃ + 1) (b₂ - b₃ + 1) (2 - b₃) hg
  obtain ⟨ht1, ht2, ht3, ht4⟩ := thetaOp_iter_rpow_mul (1 - b₃) hx hg
  have hmul : x * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₃) * g t) x =
      x * (x ^ (1 - b₃) *
        diffOp3F3Neg (a₁ - b₃ + 1) (a₂ - b₃ + 1) (a₃ - b₃ + 1)
          (b₁ - b₃ + 1) (b₂ - b₃ + 1) (2 - b₃) g x) := by
    rw [h1, ht1, ht2, ht3, ht4]
    linear_combination x ^ (1 - b₃) * (-h2)
  exact mul_left_cancel₀ hx.ne' hmul

/-- Fundamental Frobenius branch (`x^{1 - b₃}` branch) of `diffOp3F3Neg`. -/
theorem diffOp3F3Neg_branch (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hb : ∀ k : ℕ, b₁ - b₃ + 1 + (k : ℝ) ≠ 0 ∧ b₂ - b₃ + 1 + (k : ℝ) ≠ 0 ∧
      2 - b₃ + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₃) *
      hgSeries ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]
        ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] (-t)) x = 0 := by
  have hb' : ∀ j : Fin 3, ∀ k : ℕ,
      (![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] : Fin 3 → ℝ) j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa using (hb k).1
    · simpa using (hb k).2.1
    · simpa using (hb k).2.2
  have hcd : ContDiffAt ℝ 4 (fun t : ℝ ↦
      hgSeries ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]
        ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] (-t)) x :=
    (((contDiff_hgSeries (le_refl 3)
      (a := ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]) hb').comp
      contDiff_neg).contDiffAt).of_le (by simp)
  rw [diffOp3F3Neg_rpow_mul_branch a₁ a₂ a₃ b₁ b₂ b₃ hx hcd,
    diffOp3F3Neg_hgSeries (a₁ - b₃ + 1) (a₂ - b₃ + 1) (a₃ - b₃ + 1)
      (b₁ - b₃ + 1) (b₂ - b₃ + 1) (2 - b₃) hb x, mul_zero]

/-- Second fundamental Frobenius branch (`x^{1 - b₁}` branch) of `diffOp3F3Neg`. -/
theorem diffOp3F3Neg_branch1 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hb : ∀ k : ℕ, 2 - b₁ + (k : ℝ) ≠ 0 ∧ b₂ - b₁ + 1 + (k : ℝ) ≠ 0 ∧
      b₃ - b₁ + 1 + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₁) *
      hgSeries ![a₁ - b₁ + 1, a₂ - b₁ + 1, a₃ - b₁ + 1]
        ![2 - b₁, b₂ - b₁ + 1, b₃ - b₁ + 1] (-t)) x = 0 := by
  rw [diffOp3F3Neg_swap_b₁₃]
  have hsw : (![2 - b₁, b₂ - b₁ + 1, b₃ - b₁ + 1] : Fin 3 → ℝ) =
      ![b₃ - b₁ + 1, b₂ - b₁ + 1, 2 - b₁] ∘ Equiv.swap 0 2 := by
    funext j; fin_cases j <;> rfl
  simp_rw [hsw, hgSeries_comp_perm_lower]
  exact diffOp3F3Neg_branch a₁ a₂ a₃ b₃ b₂ b₁
    (fun k ↦ ⟨(hb k).2.2, (hb k).2.1, (hb k).1⟩) hx

/-- Third fundamental Frobenius branch (`x^{1 - b₂}` branch) of `diffOp3F3Neg`. -/
theorem diffOp3F3Neg_branch2 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hb : ∀ k : ℕ, b₁ - b₂ + 1 + (k : ℝ) ≠ 0 ∧ 2 - b₂ + (k : ℝ) ≠ 0 ∧
      b₃ - b₂ + 1 + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₂) *
      hgSeries ![a₁ - b₂ + 1, a₂ - b₂ + 1, a₃ - b₂ + 1]
        ![b₁ - b₂ + 1, 2 - b₂, b₃ - b₂ + 1] (-t)) x = 0 := by
  rw [diffOp3F3Neg_swap_b₂₃]
  have hsw : (![b₁ - b₂ + 1, 2 - b₂, b₃ - b₂ + 1] : Fin 3 → ℝ) =
      ![b₁ - b₂ + 1, b₃ - b₂ + 1, 2 - b₂] ∘ Equiv.swap 1 2 := by
    funext j; fin_cases j <;> rfl
  simp_rw [hsw, hgSeries_comp_perm_lower]
  exact diffOp3F3Neg_branch a₁ a₂ a₃ b₁ b₃ b₂
    (fun k ↦ ⟨(hb k).1, (hb k).2.2, (hb k).2.1⟩) hx

private lemma diffOp3F3Neg_poly_eq_eval (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ P.eval t) x =
      (∑ k ∈ range (P.natDegree + 1),
        C (((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * ((k : ℝ) + b₃) * P.coeff (k + 1) +
          ((k : ℝ) + a₁) * ((k : ℝ) + a₂) * ((k : ℝ) + a₃) * P.coeff k) * X ^ k).eval x := by
  have h1 := diffOp3F3Neg_eq_thetaOp a₁ a₂ a₃ b₁ b₂ b₃
    ((contDiff_poly_eval P).contDiffAt.of_le (by simp)) (x := x)
  have ht1 : thetaOp (fun t ↦ P.eval t) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) * P.coeff k * x ^ k := by
    simpa using thetaOp_poly_eval P 1 x
  have ht2 : thetaOp (thetaOp (fun t ↦ P.eval t)) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ 2 * P.coeff k * x ^ k :=
    thetaOp_poly_eval P 2 x
  have ht3 : thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t))) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ 3 * P.coeff k * x ^ k :=
    thetaOp_poly_eval P 3 x
  have ht4 : thetaOp (thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t)))) x =
      ∑ k ∈ range (P.natDegree + 1), (k : ℝ) ^ 4 * P.coeff k * x ^ k :=
    thetaOp_poly_eval P 4 x
  have hL : (thetaOp (thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t)))) x +
      (b₁ + b₂ + b₃ - 3) * thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t))) x +
      ((b₁ - 1) * (b₂ - 1) + (b₁ - 1) * (b₃ - 1) + (b₂ - 1) * (b₃ - 1)) *
        thetaOp (thetaOp (fun t ↦ P.eval t)) x +
      (b₁ - 1) * (b₂ - 1) * (b₃ - 1) * thetaOp (fun t ↦ P.eval t) x) =
      x * ∑ k ∈ range (P.natDegree + 1),
        ((k + 1 : ℝ)) * ((k : ℝ) + b₁) * ((k : ℝ) + b₂) * ((k : ℝ) + b₃) *
          P.coeff (k + 1) * x ^ k := by
    rw [ht4, ht3, ht2, ht1, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    have hcomb : ∑ k ∈ range (P.natDegree + 1),
        (((k : ℝ) ^ 4 * P.coeff k * x ^ k +
          (b₁ + b₂ + b₃ - 3) * ((k : ℝ) ^ 3 * P.coeff k * x ^ k)) +
          ((b₁ - 1) * (b₂ - 1) + (b₁ - 1) * (b₃ - 1) + (b₂ - 1) * (b₃ - 1)) *
            ((k : ℝ) ^ 2 * P.coeff k * x ^ k) +
          (b₁ - 1) * (b₂ - 1) * (b₃ - 1) * ((k : ℝ) * P.coeff k * x ^ k)) =
        ∑ k ∈ range (P.natDegree + 1),
          ((k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1) * ((k : ℝ) + b₃ - 1)) *
            P.coeff k * x ^ k :=
      sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, sum_poly_shift_zero_at_zero P
      (fun k ↦ (k : ℝ) * ((k : ℝ) + b₁ - 1) * ((k : ℝ) + b₂ - 1) * ((k : ℝ) + b₃ - 1))
      (by simp) x]
    congr 1; exact sum_congr rfl fun k _ ↦ by push_cast; ring
  have hR : (thetaOp (thetaOp (thetaOp (fun t ↦ P.eval t))) x +
      (a₁ + a₂ + a₃) * thetaOp (thetaOp (fun t ↦ P.eval t)) x +
      (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) * thetaOp (fun t ↦ P.eval t) x +
      a₁ * a₂ * a₃ * P.eval x) =
      ∑ k ∈ range (P.natDegree + 1),
        ((k : ℝ) + a₁) * ((k : ℝ) + a₂) * ((k : ℝ) + a₃) * P.coeff k * x ^ k := by
    rw [ht3, ht2, ht1, Polynomial.eval_eq_sum_range x,
      mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hL, hR, ← mul_add, ← sum_add_distrib] at h1
  rw [mul_left_cancel₀ hx.ne' h1, poly_eval_sum_ode]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]; ring

/-- **Frobenius-polynomial uniqueness for `diffOp3F3Neg`**: if `P : ℝ[X]` satisfies
`diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₃) * P.eval t) x = 0` for all `x > 0`, and
the shifted lower parameters `b₁ - b₃ + 1`, `b₂ - b₃ + 1`, `2 - b₃` are non-resonant, then
`P(x) = P(0) * ₃F₃(a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1; b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃; -x)`
for all `x : ℝ`. -/
theorem eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (P : ℝ[X])
    (hb₁ : ∀ k : ℕ, b₁ - b₃ + 1 + (k : ℝ) ≠ 0)
    (hb₂ : ∀ k : ℕ, b₂ - b₃ + 1 + (k : ℝ) ≠ 0)
    (hb₃ : ∀ k : ℕ, 2 - b₃ + (k : ℝ) ≠ 0)
    (hode : ∀ x : ℝ, 0 < x →
      diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ t ^ (1 - b₃) * P.eval t) x = 0)
    (x : ℝ) :
    P.eval x = P.eval 0 *
      hgSeries ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]
        ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] (-x) := by
  let a' : Fin 3 → ℝ := ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]
  let b' : Fin 3 → ℝ := ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃]
  have hb' : ∀ j : Fin 3, ∀ k : ℕ, b' j + (k : ℝ) ≠ 0 := by
    intro j k; fin_cases j
    · simpa [b'] using hb₁ k
    · simpa [b'] using hb₂ k
    · simpa [b'] using hb₃ k
  refine poly_eval_eq_const_mul_hgSeries_of_rec_pos a' b' P hb' (fun t ht ↦ ?_) x
  have h1 := hode t ht
  rw [diffOp3F3Neg_rpow_mul_branch a₁ a₂ a₃ b₁ b₂ b₃ ht
    ((contDiff_poly_eval P).contDiffAt.of_le (by simp))] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  rw [diffOp3F3Neg_poly_eq_eval (a₁ - b₃ + 1) (a₂ - b₃ + 1) (a₃ - b₃ + 1)
    (b₁ - b₃ + 1) (b₂ - b₃ + 1) (2 - b₃) P ht] at h2
  convert h2 using 2
  refine sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [prod_vec3 (fun u ↦ u + (k : ℝ)), prod_vec3 (fun u ↦ u + (k : ℝ))]
  ring

end DiffOp3F3

end Papers.arxiv_2211_04858

end
