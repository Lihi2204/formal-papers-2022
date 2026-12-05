module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Fractional Calculus Preliminaries and Shift Identity

Formalizes the analytic fractional-calculus preliminaries from Section 1 and the shift identity
from Section 2 of P. Amodio, L. Brugnano, and F. Iavernaro, *"A note on a stable algorithm for
computing the fractional integrals of orthogonal polynomials"* (`arXiv:2205.11182v1`,
`threterm_new.tex`), proved under standard Lean axioms.

## Main declarations

- `unnormalizedRLIntegral_of_nonpos`, `unnormalizedRLIntegral_zero_right`,
  `unnormalizedRLIntegral_zero_fun`, `unnormalizedRLIntegral_const_mul`,
  `unnormalizedRLIntegral_congr`, `unnormalizedRLIntegral_add`, `unnormalizedRLIntegral_sub`:
  basic algebraic, support, and congruence properties of $\Psi^\alpha g(t)$.
- `riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div`,
  `unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral`: relation
  $I_{0^+}^\alpha g(t) = \Psi^\alpha g(t) / \Gamma(\alpha)$ between normalized and unnormalized
  Riemann–Liouville fractional integrals anchored at $0$.
- `caputoDerivExact_eq_caputoDeriv`, `caputoDerivExact_one_eq_deriv`,
  `caputoDerivExact_eq_integral_div_gamma`: integer-exact Caputo derivative formulas for
  $0 < \alpha < 1$ and $\alpha = 1$.
- `caputoDeriv_riemannLiouvilleIntegral`, `caputoDerivExact_riemannLiouvilleIntegral`,
  `caputoDerivExact_riemannLiouvilleIntegral_eval_poly`,
  `caputoDerivExact_riemannLiouvilleIntegral_of_contDiff`,
  `riemannLiouvilleIntegral_caputoDerivExact`, `riemannLiouvilleIntegral_pow`,
  `unnormalizedRLIntegral_const_one`, `riemannLiouvilleIntegral_comp_div`: Caputo–Riemann–Liouville
  inversion laws, monomial fractional power rule, and interval rescaling between $[0, T]$ and
  $[0, 1]$.
- `unnormalizedRLIntegral_id_mul`, `unnormalizedRLIntegral_id_mul_of_continuousOn`,
  `unnormalizedRLIntegral_id_mul_eval_poly`: shift identity
  $\Psi^\alpha(x g(x))(c) = c \Psi^\alpha g(c) - \Psi^{\alpha + 1} g(c)$.

## Source correspondence

* `threterm_new.tex` (`arXiv:2205.11182v1`):
  - `\label{Dalfa}`: `caputoDerivExact_eq_caputoDeriv`, `caputoDerivExact_one_eq_deriv`,
    `caputoDerivExact_eq_integral_div_gamma`.
  - `\label{Ialfa}`: `unnormalizedRLIntegral_of_nonpos`, `unnormalizedRLIntegral_zero_right`,
    `unnormalizedRLIntegral_zero_fun`, `unnormalizedRLIntegral_const_mul`,
    `unnormalizedRLIntegral_congr`, `riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div`,
    `unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral`, `unnormalizedRLIntegral_add`,
    `unnormalizedRLIntegral_sub`, `riemannLiouvilleIntegral_comp_div`.
  - `\label{prop}`: `caputoDeriv_riemannLiouvilleIntegral`,
    `caputoDerivExact_riemannLiouvilleIntegral`,
    `caputoDerivExact_riemannLiouvilleIntegral_eval_poly`,
    `caputoDerivExact_riemannLiouvilleIntegral_of_contDiff`,
    `riemannLiouvilleIntegral_caputoDerivExact`, `riemannLiouvilleIntegral_pow`,
    `unnormalizedRLIntegral_const_one`.
  - `\label{cgc}` (Lemma 1): `unnormalizedRLIntegral_id_mul`,
    `unnormalizedRLIntegral_id_mul_of_continuousOn`, `unnormalizedRLIntegral_id_mul_eval_poly`.
-/

public section

namespace Papers.arxiv_2205_11182

open Filter MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Unnormalized Riemann–Liouville Operator $\Psi^\alpha$ -/

/-- Whenever $t \le 0$, `unnormalizedRLIntegral α g t = 0`. -/
@[grind =] theorem unnormalizedRLIntegral_of_nonpos {α t : ℝ} (ht : t ≤ 0) (g : ℝ → ℝ) :
    unnormalizedRLIntegral α g t = 0 := by
  rw [unnormalizedRLIntegral_def, Set.Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- At upper limit $t = 0$, `unnormalizedRLIntegral α g 0 = 0`. -/
@[simp, grind =] theorem unnormalizedRLIntegral_zero_right (α : ℝ) (g : ℝ → ℝ) :
    unnormalizedRLIntegral α g 0 = 0 := unnormalizedRLIntegral_of_nonpos le_rfl g

/-- `unnormalizedRLIntegral` vanishes on the zero function. -/
@[simp, grind =] theorem unnormalizedRLIntegral_zero_fun (α t : ℝ) :
    unnormalizedRLIntegral α (0 : ℝ → ℝ) t = 0 := by
  rw [unnormalizedRLIntegral_def]
  simp

/-- `unnormalizedRLIntegral` commutes with pointwise constant multiplication. -/
@[simp] theorem unnormalizedRLIntegral_const_mul (α c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    unnormalizedRLIntegral α (fun x ↦ c * g x) t = c * unnormalizedRLIntegral α g t := by
  rw [unnormalizedRLIntegral_def, unnormalizedRLIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring

/-- `unnormalizedRLIntegral α f t` depends only on the values of `f` on `Set.Ioo 0 t`. -/
theorem unnormalizedRLIntegral_congr {α t : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Ioo 0 t)) :
    unnormalizedRLIntegral α f t = unnormalizedRLIntegral α g t := by
  rw [unnormalizedRLIntegral_def, unnormalizedRLIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [h hx]

/-- Relation $I_{0^+}^\alpha g(t) = \Psi^\alpha g(t) / \Gamma(\alpha)$ between the normalized and
unnormalized Riemann–Liouville fractional integrals anchored at $0$. -/
theorem riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral α 0 g t = unnormalizedRLIntegral α g t / Real.Gamma α := by
  rw [riemannLiouvilleIntegral_def, unnormalizedRLIntegral_def, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [smul_eq_mul, div_mul_eq_mul_div]

/-- For $\alpha > 0$, $\Psi^\alpha g(t) = \Gamma(\alpha)\, I_{0^+}^\alpha g(t)$. -/
theorem unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral {α : ℝ} (hα : 0 < α)
    (g : ℝ → ℝ) (t : ℝ) :
    unnormalizedRLIntegral α g t = Real.Gamma α * riemannLiouvilleIntegral α 0 g t := by
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div, mul_div_cancel₀ _ hG]

/-- Additivity of `unnormalizedRLIntegral` for $\alpha > 0$ on functions satisfying
`RiemannLiouvilleIntegrable α 0 _ t`. -/
theorem unnormalizedRLIntegral_add {α t : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf : RiemannLiouvilleIntegrable α 0 f t) (hg : RiemannLiouvilleIntegrable α 0 g t) :
    unnormalizedRLIntegral α (fun x ↦ f x + g x) t =
      unnormalizedRLIntegral α f t + unnormalizedRLIntegral α g t := by
  rw [unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα,
    unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα,
    unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα]
  change Real.Gamma α * riemannLiouvilleIntegral α 0 (f + g) t = _
  rw [riemannLiouvilleIntegral_add hf hg, mul_add]

/-- Subtractivity of `unnormalizedRLIntegral` for $\alpha > 0$ on functions satisfying
`RiemannLiouvilleIntegrable α 0 _ t`. -/
theorem unnormalizedRLIntegral_sub {α t : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf : RiemannLiouvilleIntegrable α 0 f t) (hg : RiemannLiouvilleIntegrable α 0 g t) :
    unnormalizedRLIntegral α (fun x ↦ f x - g x) t =
      unnormalizedRLIntegral α f t - unnormalizedRLIntegral α g t := by
  rw [unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα,
    unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα,
    unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα]
  change Real.Gamma α * riemannLiouvilleIntegral α 0 (f - g) t = _
  rw [riemannLiouvilleIntegral_sub hf hg, mul_sub]

/-! ### Caputo Derivative and Riemann–Liouville Inversion Laws -/

/-- For $0 < \alpha < 1$, `caputoDerivExact α a g t` agrees with `caputoDeriv α a g t`. -/
theorem caputoDerivExact_eq_caputoDeriv {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (g : ℝ → ℝ) (t : ℝ) :
    caputoDerivExact α a g t = caputoDeriv α a g t := by
  rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hα0)
    (by simpa using hα1), caputoDerivOrder_one]

/-- At order $\alpha = 1$, `caputoDerivExact 1 a g t` reduces to the classical derivative
`deriv g t`. -/
@[simp, grind =] theorem caputoDerivExact_one_eq_deriv (a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    caputoDerivExact 1 a g t = deriv g t := by
  simpa using caputoDerivExact_natCast 1 a g t

/-- Integral representation of the Caputo fractional derivative for $0 < \alpha < 1$:
$D^\alpha g(t) = \frac{1}{\Gamma(1 - \alpha)} \int_0^t (t - x)^{-\alpha} g'(x)\,\mathrm{d}x$. -/
theorem caputoDerivExact_eq_integral_div_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (g : ℝ → ℝ) (t : ℝ) :
    caputoDerivExact α 0 g t =
      (∫ x in Set.Ioo 0 t, (t - x) ^ (-α) * deriv g x) / Real.Gamma (1 - α) := by
  rw [caputoDerivExact_eq_caputoDeriv hα0 hα1, caputoDeriv_def,
    riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div, unnormalizedRLIntegral_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [sub_sub_cancel_left]

private lemma hasDerivAt_rlIntegral_one_Ioo {T x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral 1 0 f) (f x) x := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ (t - x) ^ (β - 1) * x ^ (α - 1)) (Ioo 0 t) := by
  let m : ℝ := t / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hmt : m ≤ t := by dsimp only [m]; linarith
  have hleft :
      IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (β - 1) * x ^ (α - 1)) volume 0 m := by
    rw [show (fun x : ℝ ↦ (t - x) ^ (β - 1) * x ^ (α - 1)) =
      fun x : ℝ ↦ x ^ (α - 1) * (t - x) ^ (β - 1) by ext x; ring]
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
    rw [uIcc_of_le hm0]
    exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
      Or.inl (sub_ne_zero.mpr (by dsimp only [m] at hx; linarith [hx.2]))
  have hright :
      IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (β - 1) * x ^ (α - 1)) volume m t := by
    have hsub : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (β - 1)) volume m t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
        (by linarith)).comp_sub_left t).symm
    refine hsub.mul_continuousOn ?_
    rw [uIcc_of_le hmt]
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (by dsimp only [m] at hx; linarith [hx.1])
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (hleft.trans hright)

/-- Caputo left-inversion $({}^C D_{0^+}^\alpha I_{0^+}^\alpha g)(t) = g(t)$ for $0 < \alpha < 1$,
$g \in C^1([0, T])$, and $t \in (0, T]$. -/
theorem caputoDeriv_riemannLiouvilleIntegral {α T t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 T)) (ht : t ∈ Set.Ioc 0 T) :
    caputoDeriv α 0 (riemannLiouvilleIntegral α 0 g) t = g t := by
  have hT : 0 < T := ht.1.trans_le ht.2
  let g' : ℝ → ℝ := derivWithin g (Icc 0 T)
  have hg'_cont : ContinuousOn g' (Icc 0 T) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hg_ftc : ∀ s ∈ Icc 0 T, riemannLiouvilleIntegral 1 0 g' s = g s - g 0 := fun s hs ↦ by
    rw [riemannLiouvilleIntegral_one]
    have hcongr : ∫ u in Ioo 0 s, g' u = ∫ u in Ioo 0 s, deriv g u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hg.mono (Icc_subset_Icc_right hs.2))
      hs.1
  have hrl_rep : ∀ y ∈ Icc 0 T, riemannLiouvilleIntegral α 0 g y =
      (y ^ α / Real.Gamma (α + 1)) * g 0 +
        riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g') y := fun y hy ↦ by
    have hsplit : riemannLiouvilleIntegral α 0 g y =
        riemannLiouvilleIntegral α 0 ((fun _ ↦ g 0) + riemannLiouvilleIntegral 1 0 g') y :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        dsimp only [Pi.add_apply]
        rw [hg_ftc s ⟨hs.1.le, hs.2.le.trans hy.2⟩, add_sub_cancel]
    have hint1 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ g 0) y :=
      ContinuousOn.riemannLiouvilleIntegrable hα0 continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable α 0 (riemannLiouvilleIntegral 1 0 g') y :=
      ContinuousOn.riemannLiouvilleIntegrable hα0
        ((continuousOn_riemannLiouvilleIntegral one_pos hT.le hg'_cont).mono
          (Icc_subset_Icc_right hy.2))
    rw [hsplit, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const hα0 hy.1 (g 0), sub_zero, smul_eq_mul,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 one_pos hg'_cont hy,
      add_comm α 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα0 hg'_cont hy]
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hderiv_on : ∀ x ∈ Ioo 0 T, deriv (riemannLiouvilleIntegral α 0 g) x =
      (x ^ (α - 1) / Real.Gamma α) * g 0 + riemannLiouvilleIntegral α 0 g' x := fun x hx ↦ by
    have hev : riemannLiouvilleIntegral α 0 g =ᶠ[𝓝 x] fun y ↦
        (y ^ α / Real.Gamma (α + 1)) * g 0 +
          riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g') y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hrl_rep y (Ioo_subset_Icc_self hy)
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y ^ α / Real.Gamma (α + 1)) * g 0)
        ((x ^ (α - 1) / Real.Gamma α) * g 0) x := by
      refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).div_const
        (Real.Gamma (α + 1))).mul_const (g 0)).congr_deriv ?_
      rw [Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', hGα.ne']
    have hd2 : HasDerivAt (riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g'))
        (riemannLiouvilleIntegral α 0 g' x) x :=
      hasDerivAt_rlIntegral_one_Ioo (continuousOn_riemannLiouvilleIntegral hα0 hT.le hg'_cont) hx
    exact ((hd1.add hd2).congr_of_eventuallyEq hev).deriv
  let k₀ : ℝ → ℝ := fun x ↦ (x ^ (α - 1) / Real.Gamma α) * g 0
  have hcap_congr : caputoDeriv α 0 (riemannLiouvilleIntegral α 0 g) t =
      riemannLiouvilleIntegral (1 - α) 0 (k₀ + riemannLiouvilleIntegral α 0 g') t := by
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun x hx ↦ hderiv_on x ⟨hx.1, hx.2.trans_le ht.2⟩
  have hint_k₀ : RiemannLiouvilleIntegrable (1 - α) 0 k₀ t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hbase : IntegrableOn
        (fun x ↦ (g 0 / (Real.Gamma (1 - α) * Real.Gamma α)) *
          ((t - x) ^ ((1 - α) - 1) * x ^ (α - 1))) (Ioo 0 t) :=
      (integrableOn_sub_rpow_mul_rpow_Ioo hα0 (sub_pos.mpr hα1) ht.1).const_mul _
    refine IntegrableOn.congr_fun hbase (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only [k₀]
    rw [smul_eq_mul]
    ring
  have hint_rl : RiemannLiouvilleIntegrable (1 - α) 0 (riemannLiouvilleIntegral α 0 g') t :=
    ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
      ((continuousOn_riemannLiouvilleIntegral hα0 hT.le hg'_cont).mono
        (Icc_subset_Icc_right ht.2))
  have heval_k₀ : riemannLiouvilleIntegral (1 - α) 0 k₀ t = g 0 := by
    have hk₀_eq : EqOn k₀ ((g 0 / Real.Gamma α) • fun x : ℝ ↦ (x - 0) ^ (α - 1)) (Ioo 0 t) :=
      fun x _ ↦ by dsimp only [k₀, Pi.smul_apply]; rw [sub_zero, smul_eq_mul]; ring
    rw [riemannLiouvilleIntegral_congr hk₀_eq, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα1) (by linarith) ht.1,
      show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
      show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      div_mul_cancel₀ _ hGα.ne']
  rw [hcap_congr, riemannLiouvilleIntegral_add hint_k₀ hint_rl, heval_k₀,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα1) hα0 hg'_cont
      ⟨ht.1.le, ht.2⟩,
    sub_add_cancel, hg_ftc t ⟨ht.1.le, ht.2⟩, add_sub_cancel]

/-- Integer-exact Caputo left-inversion $(D^\alpha I_{0^+}^\alpha g)(t) = g(t)$ for
$0 < \alpha \le 1$, $g \in C^1([0, T])$, and $t \in (0, T)$. -/
theorem caputoDerivExact_riemannLiouvilleIntegral {α T t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    caputoDerivExact α 0 (riemannLiouvilleIntegral α 0 g) t = g t := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt]
    exact caputoDeriv_riemannLiouvilleIntegral hα0 hlt hg ⟨ht.1, ht.2.le⟩
  · rw [caputoDerivExact_one_eq_deriv]
    exact (hasDerivAt_rlIntegral_one_Ioo hg.continuousOn ht).deriv

/-- Integer-exact Caputo left-inversion on globally $C^1$ functions: for $0 < \alpha \le 1$,
$g \in C^1(\mathbb{R})$, and $t > 0$, $(D^\alpha I_{0^+}^\alpha g)(t) = g(t)$. -/
theorem caputoDerivExact_riemannLiouvilleIntegral_of_contDiff {α t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContDiff ℝ 1 g) (ht : 0 < t) :
    caputoDerivExact α 0 (riemannLiouvilleIntegral α 0 g) t = g t :=
  caputoDerivExact_riemannLiouvilleIntegral (T := t + 1) hα0 hα1 hg.contDiffOn ⟨ht, by linarith⟩

private lemma contDiff_eval_poly (p : Polynomial ℝ) : ContDiff ℝ 1 (fun x ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

/-- Integer-exact Caputo left-inversion on real polynomials: for $0 < \alpha \le 1$,
$p \in \mathbb{R}[X]$, and $t > 0$, $(D^\alpha I_{0^+}^\alpha p)(t) = p(t)$. -/
theorem caputoDerivExact_riemannLiouvilleIntegral_eval_poly {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (p : Polynomial ℝ) (ht : 0 < t) :
    caputoDerivExact α 0 (riemannLiouvilleIntegral α 0 (fun x ↦ p.eval x)) t = p.eval t :=
  caputoDerivExact_riemannLiouvilleIntegral_of_contDiff hα0 hα1 (contDiff_eval_poly p) ht

/-- Integer-exact Caputo right-inversion $(I_{0^+}^\alpha D^\alpha g)(t) = g(t) - g(0)$ for
$0 < \alpha \le 1$, $g \in C^1([0, T])$, and $t \in [0, T]$. -/
theorem riemannLiouvilleIntegral_caputoDerivExact {α T t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContDiffOn ℝ 1 g (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    riemannLiouvilleIntegral α 0 (caputoDerivExact α 0 g) t = g t - g 0 := by
  rcases hα1.lt_or_eq with hlt | rfl
  · have hcongr : riemannLiouvilleIntegral α 0 (caputoDerivExact α 0 g) t =
        riemannLiouvilleIntegral α 0 (caputoDeriv α 0 g) t :=
      riemannLiouvilleIntegral_congr fun s _ ↦ caputoDerivExact_eq_caputoDeriv hα0 hlt g s
    rw [hcongr]
    exact riemannLiouvilleIntegral_caputoDeriv hα0 hlt hg ht
  · rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · have hcongr : riemannLiouvilleIntegral 1 0 (caputoDerivExact 1 0 g) t =
          ∫ s in Ioo 0 t, deriv g s := by
        rw [riemannLiouvilleIntegral_one]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
          caputoDerivExact_one_eq_deriv 0 g s
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le]
      exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hg.mono (Icc_subset_Icc_right ht.2)) ht0.le

/-- Monomial fractional power rule: for $\alpha > 0$, $j \in \mathbb{N}$, and $t \ge 0$,
$(I_{0^+}^\alpha (x \mapsto x^j))(t) = \frac{j!}{\Gamma(\alpha + j + 1)} t^{j + \alpha}$. -/
theorem riemannLiouvilleIntegral_pow {α t : ℝ} (hα : 0 < α) (j : ℕ) (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun x : ℝ ↦ x ^ j) t =
      (Nat.factorial j : ℝ) / Real.Gamma (α + (j : ℝ) + 1) * t ^ ((j : ℝ) + α) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hexp : (j : ℝ) + α ≠ 0 := by positivity
    simp [Real.zero_rpow hexp]
  · have hcongr : riemannLiouvilleIntegral α 0 (fun x : ℝ ↦ x ^ j) t =
        riemannLiouvilleIntegral α 0 (fun x : ℝ ↦ (x - 0) ^ (j : ℝ)) t :=
      riemannLiouvilleIntegral_congr fun x _ ↦ by
        rw [sub_zero, Real.rpow_natCast]
    rw [hcongr, riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j : ℝ)) ht_pos,
      sub_zero, Real.Gamma_nat_eq_factorial, add_comm α (j : ℝ)]

/-- Evaluation of the unnormalized Riemann–Liouville integral on the constant function $1$:
for $\alpha > 0$ and $c \ge 0$, $\Psi^\alpha 1(c) = c^\alpha / \alpha$. -/
theorem unnormalizedRLIntegral_const_one {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    unnormalizedRLIntegral α (fun _ ↦ 1) c = c ^ α / α := by
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [unnormalizedRLIntegral_eq_gamma_mul_riemannLiouvilleIntegral hα,
    riemannLiouvilleIntegral_const hα hc (1 : ℝ)]
  simp only [sub_zero, smul_eq_mul, mul_one, Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', hG]

/-- Interval rescaling between $[0, T]$ and $[0, 1]$: for $\alpha \in \mathbb{R}$, $T > 0$, and
$c \ge 0$, $(I_{0^+}^\alpha (x \mapsto g(x / T)))(c T) = T^\alpha (I_{0^+}^\alpha g)(c)$. -/
theorem riemannLiouvilleIntegral_comp_div {α T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) (g : ℝ → ℝ) :
    riemannLiouvilleIntegral α 0 (fun x ↦ g (x / T)) (c * T) =
      T ^ α * riemannLiouvilleIntegral α 0 g c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hcT : 0 < c * T := mul_pos hc_pos hT
    have hmul := intervalIntegral.integral_comp_mul_right
      (fun x ↦ ((c * T - x) ^ (α - 1) / Real.Gamma α) * g (x / T)) (a := (0 : ℝ)) (b := c) hT.ne'
    simp only [zero_mul, smul_eq_mul] at hmul
    have hpull : ∫ x in (0 : ℝ)..(c * T), ((c * T - x) ^ (α - 1) / Real.Gamma α) * g (x / T) =
        T * ∫ u in (0 : ℝ)..c, ((c * T - u * T) ^ (α - 1) / Real.Gamma α) * g u := by
      have h1 : T * (T⁻¹ * ∫ x in (0 : ℝ)..(c * T),
          ((c * T - x) ^ (α - 1) / Real.Gamma α) * g (x / T)) =
          T * ∫ u in (0 : ℝ)..c, ((c * T - u * T) ^ (α - 1) / Real.Gamma α) * g (u * T / T) := by
        rw [hmul]
      rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at h1
      rw [h1]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_div_cancel_right₀ u hT.ne']
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul]
    rw [← integral_Ioc_eq_integral_Ioo (x := 0) (y := c * T),
      ← intervalIntegral.integral_of_le hcT.le, hpull,
      intervalIntegral.integral_of_le hc_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcu : 0 < c - u := sub_pos.mpr hu.2
    have hpow : (c * T - u * T) ^ (α - 1) = T ^ (α - 1) * (c - u) ^ (α - 1) := by
      rw [show c * T - u * T = T * (c - u) by ring, Real.mul_rpow hT.le hcu.le]
    have hTα : T * T ^ (α - 1) = T ^ α := by
      calc T * T ^ (α - 1) = T ^ (1 : ℝ) * T ^ (α - 1) := by rw [Real.rpow_one]
        _ = T ^ α := by rw [← Real.rpow_add hT]; congr 1; ring
    rw [hpow, ← hTα]
    ring

/-! ### Shift Identity for $\Psi^\alpha (x g(x))$ -/

/-- For $\alpha > 0$ and `g` satisfying `RiemannLiouvilleIntegrable α 0 g c`, the unnormalized
Riemann–Liouville operator satisfies
$\Psi^\alpha(x \mapsto x g(x))(c) = c \Psi^\alpha g(c) - \Psi^{\alpha + 1} g(c)$. -/
theorem unnormalizedRLIntegral_id_mul {α c : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : RiemannLiouvilleIntegrable α 0 g c) :
    unnormalizedRLIntegral α (fun x ↦ x * g x) c =
      c * unnormalizedRLIntegral α g c - unnormalizedRLIntegral (α + 1) g c := by
  rcases le_or_gt c 0 with hc | hc
  · simp [unnormalizedRLIntegral_of_nonpos hc]
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    rw [riemannLiouvilleIntegrable_iff] at hg
    have hint : IntegrableOn (fun x ↦ (c - x) ^ (α - 1) * g x) (Ioo 0 c) := by
      refine IntegrableOn.congr_fun (hg.smul (Real.Gamma α)) (fun x _ ↦ ?_) measurableSet_Ioo
      rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hG.ne']
    have hint1 : IntegrableOn (fun x ↦ c * ((c - x) ^ (α - 1) * g x)) (Ioo 0 c) :=
      hint.const_mul c
    have hint2 : IntegrableOn (fun x ↦ (c - x) ^ ((α + 1) - 1) * g x) (Ioo 0 c) := by
      have hbdd : IntegrableOn (fun x ↦ (c - x) * ((c - x) ^ (α - 1) * g x)) (Ioo 0 c) := by
        refine Integrable.bdd_mul (c := c) hint
          (continuous_const.sub continuous_id).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
        linarith [hx.1]
      refine IntegrableOn.congr_fun hbdd (fun x hx ↦ ?_) measurableSet_Ioo
      have hcx : 0 < c - x := sub_pos.mpr hx.2
      rw [add_sub_cancel_right, show α = (α - 1) + 1 by ring, Real.rpow_add_one hcx.ne',
        sub_add_cancel]
      ring
    have hpt : EqOn (fun x ↦ (c - x) ^ (α - 1) * (x * g x))
        (fun x ↦ c * ((c - x) ^ (α - 1) * g x) - (c - x) ^ ((α + 1) - 1) * g x) (Ioo 0 c) := by
      intro x hx
      have hcx : 0 < c - x := sub_pos.mpr hx.2
      dsimp only
      rw [add_sub_cancel_right, show α = (α - 1) + 1 by ring, Real.rpow_add_one hcx.ne',
        sub_add_cancel]
      ring
    rw [unnormalizedRLIntegral_def, unnormalizedRLIntegral_def, unnormalizedRLIntegral_def,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_sub hint1 hint2, integral_const_mul]

/-- Continuous-integrand specialization of `unnormalizedRLIntegral_id_mul`: for $\alpha > 0$ and
$g$ continuous on $[0, c]$,
$\Psi^\alpha(x \mapsto x g(x))(c) = c \Psi^\alpha g(c) - \Psi^{\alpha + 1} g(c)$. -/
theorem unnormalizedRLIntegral_id_mul_of_continuousOn {α c : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ContinuousOn g (Set.Icc 0 c)) :
    unnormalizedRLIntegral α (fun x ↦ x * g x) c =
      c * unnormalizedRLIntegral α g c - unnormalizedRLIntegral (α + 1) g c :=
  unnormalizedRLIntegral_id_mul hα (ContinuousOn.riemannLiouvilleIntegrable hα hg)

/-- Polynomial specialization of `unnormalizedRLIntegral_id_mul`: for $\alpha > 0$,
$p \in \mathbb{R}[X]$, and $c \in \mathbb{R}$,
$\Psi^\alpha(x \mapsto x p(x))(c) = c \Psi^\alpha p(c) - \Psi^{\alpha + 1} p(c)$. -/
theorem unnormalizedRLIntegral_id_mul_eval_poly {α : ℝ} (hα : 0 < α) (p : Polynomial ℝ) (c : ℝ) :
    unnormalizedRLIntegral α (fun x ↦ x * p.eval x) c =
      c * unnormalizedRLIntegral α (fun x ↦ p.eval x) c -
        unnormalizedRLIntegral (α + 1) (fun x ↦ p.eval x) c :=
  unnormalizedRLIntegral_id_mul_of_continuousOn hα p.continuous.continuousOn

end Papers.arxiv_2205_11182

end
