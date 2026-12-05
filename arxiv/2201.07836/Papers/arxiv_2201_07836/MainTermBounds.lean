module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main-Term Second Differences and Asymptotic Calculus Bounds

Real-analytic calculus inequalities for the second forward differences of the overpartition root
sequence in Gargi Mukherjee, *Log-convexity and the overpartition function* (`arXiv:2201.07836`).

## Main declarations

* `Papers.arxiv_2201_07836.mainTermLogDiv`,
  `Papers.arxiv_2201_07836.mainTerm_log_fwdDiff_two_bounds`: normalized main-term logarithm
  `k ↦ log T̄(k) / k` and two-sided bounds on `Δ² mainTermLogDiv(n - 1)`.
* `Papers.arxiv_2201_07836.lem5_alpha_term_nonpos`, `Papers.arxiv_2201_07836.lem5_exp_term_lt`,
  `Papers.arxiv_2201_07836.lem5_main_rational_bound`,
  `Papers.arxiv_2201_07836.log_one_add_gt_sub_sq_div_two`,
  `Papers.arxiv_2201_07836.log_one_add_lt`: upper-bound and logarithm calculus inequalities.
* `Papers.arxiv_2201_07836.lem6_exp_term_lt_four_five_two_two`,
  `Papers.arxiv_2201_07836.lem6_exp_alpha_term_pos`,
  `Papers.arxiv_2201_07836.lem6_log_mu_lt_log`,
  `Papers.arxiv_2201_07836.lem6_log_lt_rpow_quarter`,
  `Papers.arxiv_2201_07836.lem6_shift_bound`, `Papers.arxiv_2201_07836.lem6_log_lower_lt_shift`,
  `Papers.arxiv_2201_07836.thm_alpha_zero_lower_bound`: lower-bound calculus inequalities.
* `Papers.arxiv_2201_07836.cor2_alpha_zero_tail`, `Papers.arxiv_2201_07836.cor2_alpha_one_tail`,
  `Papers.arxiv_2201_07836.cor3_tail`: sharpened asymptotic tail bounds for `n ≥ 255, 281, 305`.

## Source correspondence

* `main.tex`:  (`mainTerm_log_fwdDiff_two_bounds`),
   (`lem5_*`),  (`lem6_*`),
  (`thm_alpha_zero_lower_bound`), and -- (`cor2_*`, `cor3_tail`).

## Formalization Notes

See `README.md#formalization-notes` (non-strict inequality `≥ 0` at `n = N(α)` in
`lem6_shift_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2201_07836

private noncomputable def mu (x : ℝ) : ℝ := Real.pi * Real.sqrt x
private noncomputable def cbar : ℝ := Real.pi ^ 2 / 8

/-! ### Private calculus and certified-bound helpers -/

private lemma pi_gt_314 : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
private lemma pi_lt_315 : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
private lemma pi_gt_31415 : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
private lemma pi_lt_31416 : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
private lemma pi_gt_3141592 : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
private lemma pi_lt_3141593 : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
private lemma strictMonoOn_Ici_of_hasDerivAt_pos {a : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Set.Ioi a, 0 < f' x) :
    StrictMonoOn f (Set.Ici a) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ici a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx; rw [interior_Ici] at hx; exact (hd x (le_of_lt hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici] at hx; exact hp x hx

private lemma strictAntiOn_Ici_of_hasDerivAt_neg {a : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Set.Ioi a, f' x < 0) :
    StrictAntiOn f (Set.Ici a) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ici a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx; rw [interior_Ici] at hx; exact (hd x (le_of_lt hx)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici] at hx; exact hn x hx

private lemma exists_second_deriv_eq_second_diff {a : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f (f₁ x) x)
    (hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (f₂ x) x) :
    ∃ c ∈ Set.Ioo a (a + 2), f (a + 2) + f a - 2 * f (a + 1) = f₂ c := by
  let g : ℝ → ℝ := fun t ↦ f (t + 1) - f t
  have hdg : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt g (f₁ (t + 1) - f₁ t) t := fun t ht ↦
    ((hd₁ (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t 1).fun_sub
      (hd₁ t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨t, ht, htslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ f₁ (s + 1) - f₁ s)
    (by linarith : a < a + 1) (fun s hs ↦ (hdg s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hdg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
  have hdf₁ : ∀ s ∈ Set.Icc t (t + 1), HasDerivAt f₁ (f₂ s) s :=
    fun s hs ↦ hd₂ s ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope f₁ f₂ (by linarith : t < t + 1)
    (fun s hs ↦ (hdf₁ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hdf₁ s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
  refine ⟨c, ⟨by linarith [ht.1, hc.1], by linarith [ht.2, hc.2]⟩, ?_⟩
  rw [show (a + 1) - a = 1 by ring, div_one] at htslope
  rw [show (t + 1) - t = 1 by ring, div_one, htslope] at hcslope; dsimp only [g] at hcslope
  rw [show a + 1 + 1 = a + 2 by ring] at hcslope; linarith

private lemma second_diff_bounds_of_strictMonoOn {a : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f (f₁ x) x)
    (hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (f₂ x) x) (hmono : StrictMonoOn f₂ (Set.Ici a)) :
    f₂ a < f (a + 2) + f a - 2 * f (a + 1) ∧ f (a + 2) + f a - 2 * f (a + 1) < f₂ (a + 2) := by
  obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff hd₁ hd₂
  exact hceq ▸ ⟨hmono le_rfl hc.1.le hc.1, hmono hc.1.le (by linarith : a ≤ a + 2) hc.2⟩

private lemma second_diff_bounds_of_strictAntiOn {a : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f (f₁ x) x)
    (hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (f₂ x) x) (hanti : StrictAntiOn f₂ (Set.Ici a)) :
    f₂ (a + 2) < f (a + 2) + f a - 2 * f (a + 1) ∧ f (a + 2) + f a - 2 * f (a + 1) < f₂ a := by
  obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff hd₁ hd₂
  exact hceq ▸ ⟨hanti hc.1.le (by linarith : a ≤ a + 2) hc.2, hanti le_rfl hc.1.le hc.1⟩

private noncomputable def taylorExp5 (r : ℝ) : ℝ :=
  1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120
private lemma taylorExp5_le_exp {r : ℝ} (hr : 0 ≤ r) : taylorExp5 r ≤ Real.exp r := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hr 6)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, taylorExp5]
  norm_num

private lemma exp_gt_of_cert (m : ℕ) (r b s : ℝ) (hr : 0 ≤ r) (hs : (m : ℝ) + r ≤ s)
    (hb : b < (2718281828 / 1000000000 : ℝ) ^ m * taylorExp5 r) :
    b < Real.exp s := by
  have he1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; norm_num at h ⊢; linarith
  have hem : (2718281828 / 1000000000 : ℝ) ^ m ≤ Real.exp 1 ^ m := by gcongr
  have ht : 0 < taylorExp5 r := by unfold taylorExp5; positivity
  refine lt_of_lt_of_le hb ((mul_le_mul hem (taylorExp5_le_exp hr) ht.le (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; exact Real.exp_le_exp.mpr hs

private lemma exp_lt_of_cert (m : ℕ) (r b s : ℝ) (hr : 0 ≤ r) (hs : s ≤ (m : ℝ) - r)
    (hb : (27182819 / 10000000 : ℝ) ^ m < b * taylorExp5 r) :
    Real.exp s < b := by
  have he1 : Real.exp 1 < (27182819 / 10000000 : ℝ) := by
    have h := Real.exp_one_lt_d9; norm_num at h ⊢; linarith
  have hem : Real.exp 1 ^ m ≤ (27182819 / 10000000 : ℝ) ^ m := by
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1.le m
  have ht : 0 < taylorExp5 r := by unfold taylorExp5; positivity
  refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hb) ht.le
  calc Real.exp s * taylorExp5 r
      ≤ Real.exp ((m : ℝ) - r) * Real.exp r :=
        mul_le_mul (Real.exp_le_exp.mpr hs) (taylorExp5_le_exp hr) (by positivity) (by positivity)
    _ = Real.exp 1 ^ m := by rw [← Real.exp_add, sub_add_cancel, ← Real.exp_nat_mul, mul_one]
    _ ≤ (27182819 / 10000000 : ℝ) ^ m := hem

private lemma sqrt_gt_of_sq_lt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 < x) : q < Real.sqrt x := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt (sq_nonneg q) h
private lemma sqrt_lt_of_lt_sq {x q : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x < q ^ 2) :
    Real.sqrt x < q := by rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt hx h

private lemma log_mu_lt_of_cert {x q : ℝ} (m : ℕ) (r u : ℝ) (hq : 0 ≤ q) (hx : 0 < x)
    (hxq : x < q ^ 2) (hr : 0 ≤ r) (hs : (m : ℝ) + r ≤ u)
    (hb : (31416 / 10000) * q < (2718281828 / 1000000000 : ℝ) ^ m * taylorExp5 r) :
    Real.log (mu x) < u := by
  rw [Real.log_lt_iff_lt_exp (by unfold mu; positivity)]; have hsq := sqrt_lt_of_lt_sq hq hx.le hxq
  exact lt_trans
    (show mu x < (31416 / 10000) * q by
      unfold mu; nlinarith [pi_lt_31416, Real.pi_pos, Real.sqrt_nonneg x])
    (exp_gt_of_cert m r ((31416 / 10000) * q) u hr hs hb)

private lemma rpow_le_cube_of_one_le {y q p : ℝ} (hy1 : 1 ≤ y) (hyq : y ≤ q) (hp : p ≤ 3) :
    y ^ p ≤ q ^ (3 : ℕ) :=
  (Real.rpow_le_rpow_of_exponent_le hy1 hp).trans
    ((Real.rpow_natCast y 3).le.trans (pow_le_pow_left₀ (by linarith) hyq 3))
private lemma exp_two_lt_eight : Real.exp 2 < 8 :=
  exp_lt_of_cert 2 0 8 2 (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
private lemma fwdDiff_two_nat_apply (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((fwdDiff 1)^[2] f) (n - 1) = f (n + 1) + f (n - 1) - 2 * f n := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, fwdDiff]
  rw [Nat.sub_add_cancel hn]; ring

private lemma pow_lt_const_mul_exp_mu {k : ℕ} (hk : 1 ≤ k) {c d x₀ x : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (he : (8 : ℝ) ^ k * c ≤ x₀ ^ k)
    (hbase : x₀ ^ k < c * Real.exp (mu x₀ / d)) :
    x ^ k < c * Real.exp (mu x / d) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := c ^ (1 / (k : ℝ))
  have hapos : 0 < a := Real.rpow_pos_of_pos hc _
  have hak : a ^ k = c := by
    dsimp [a]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hc.le, one_div_mul_cancel hkpos.ne',
      Real.rpow_one]
  have hy₀ : Real.exp 2 ≤ x₀ / a := by
    refine le_trans exp_two_lt_eight.le ?_
    rw [le_div_iff₀ hapos]
    exact le_of_pow_le_pow_left₀ (by positivity : k ≠ 0) hx₀.le (by rw [mul_pow, hak]; exact he)
  have hy : x₀ / a ≤ x / a := div_le_div_of_nonneg_right hx hapos.le
  have hanti : Real.log (x / a) / Real.sqrt (x / a) ≤ Real.log (x₀ / a) / Real.sqrt (x₀ / a) :=
    Real.log_div_sqrt_antitoneOn hy₀ (le_trans hy₀ hy) hy
  have hscale : ∀ t : ℝ, 0 < t →
      ((k : ℝ) * Real.log t - Real.log c) / Real.sqrt t =
        ((k : ℝ) / Real.sqrt a) * (Real.log (t / a) / Real.sqrt (t / a)) := by
    intro t ht
    rw [Real.log_div ht.ne' hapos.ne', Real.sqrt_div ht.le,
      show Real.log c = (k : ℝ) * Real.log a by rw [← hak, Real.log_pow]]
    field_simp [(Real.sqrt_pos.mpr hapos).ne', (Real.sqrt_pos.mpr ht).ne']
  have hbase_log : ((k : ℝ) * Real.log x₀ - Real.log c) / Real.sqrt x₀ < Real.pi / d := by
    have hdiv : x₀ ^ k / c < Real.exp (mu x₀ / d) := by rw [div_lt_iff₀ hc]; linarith
    have hl := Real.log_lt_log (by positivity) hdiv
    rw [Real.log_div (by positivity) hc.ne', Real.log_pow, Real.log_exp] at hl; unfold mu at hl
    rw [lt_div_iff₀ hd] at hl; rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hx₀) hd]; linarith
  have hx_log : ((k : ℝ) * Real.log x - Real.log c) / Real.sqrt x < Real.pi / d := by
    have hle : ((k : ℝ) * Real.log x - Real.log c) / Real.sqrt x ≤
        ((k : ℝ) * Real.log x₀ - Real.log c) / Real.sqrt x₀ := by
      rw [hscale x hxpos, hscale x₀ hx₀]; exact mul_le_mul_of_nonneg_left hanti (by positivity)
    exact lt_of_le_of_lt hle hbase_log
  have hexp_x : x ^ k / c < Real.exp (mu x / d) := by
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_div (by positivity) hc.ne',
      Real.log_pow]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hxpos) hd] at hx_log
    unfold mu; rw [lt_div_iff₀ hd]; linarith
  rw [div_lt_iff₀ hc] at hexp_x; linarith

private lemma exp_neg_mu_div_lt_pow {k : ℕ} (hk : 1 ≤ k) {A B d x₀ x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (he : (8 : ℝ) ^ k * (B / A) ≤ x₀ ^ k)
    (hbase : x₀ ^ k < (B / A) * Real.exp (mu x₀ / d)) :
    A / x * Real.exp (-(Real.pi * Real.sqrt x) / d) < B / x ^ (k + 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hexpx := pow_lt_const_mul_exp_mu hk (div_pos hB hA) hd hx₀ hx he hbase
  rw [show Real.exp (-(Real.pi * Real.sqrt x) / d) = (Real.exp (mu x / d))⁻¹ by
      unfold mu; rw [neg_div, Real.exp_neg],
    ← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity), pow_succ']
  rw [div_mul_eq_mul_div, lt_div_iff₀ hA] at hexpx; nlinarith [pow_pos hxpos k]

private lemma rpow_quarter_gt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ (4 : ℕ) < x) :
    q < x ^ ((1 : ℝ) / 4) := by
  have hr := Real.rpow_lt_rpow (pow_nonneg hq 4) h (by norm_num : (0 : ℝ) < 1 / 4)
  rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq] at hr; norm_num at hr; exact hr
private lemma rpow_three_quarters_gt {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x)
    (h : q ^ (4 : ℕ) < x ^ (3 : ℕ)) : q < x ^ ((3 : ℝ) / 4) := by
  have hr := Real.rpow_lt_rpow (pow_nonneg hq 4) h (by norm_num : (0 : ℝ) < 1 / 4)
  rw [← Real.rpow_natCast q 4, ← Real.rpow_natCast x 3,
    ← Real.rpow_mul hq, ← Real.rpow_mul hx] at hr
  norm_num at hr; exact hr

private lemma rpow_neg_five_halves_unit_step_le {x : ℝ} (hx : 0 < x) :
    1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2) ≤ 5 / (2 * x ^ ((7 : ℝ) / 2)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(5 : ℝ) / 2)
  let f' : ℝ → ℝ := fun t ↦ -(5 / 2 : ℝ) * t ^ (-(7 : ℝ) / 2)
  have hdf : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt f (f' t) t := by
    intro t ht
    refine (Real.hasDerivAt_rpow_const (x := t) (p := -(5 : ℝ) / 2)
      (Or.inl (lt_of_lt_of_le hx ht.1).ne')).congr_deriv ?_
    dsimp only [f']; rw [show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by ring]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1)
    (fun t ht ↦ (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  rw [show (x + 1) - x = 1 by ring, div_one] at hslope; have hcpos : 0 < c := lt_trans hx hc.1
  have hrew : ∀ t : ℝ, 0 < t → f t = 1 / t ^ ((5 : ℝ) / 2) := fun t ht ↦ by
    dsimp only [f]; rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg ht.le, one_div]
  have hf'c : -f' c ≤ 5 / (2 * x ^ ((7 : ℝ) / 2)) := by
    dsimp only [f']; rw [show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by ring, Real.rpow_neg hcpos.le]
    have hinv : (c ^ ((7 : ℝ) / 2))⁻¹ ≤ (x ^ ((7 : ℝ) / 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hc.1.le (by norm_num))
    rw [show 5 / (2 * x ^ ((7 : ℝ) / 2)) = (5 / 2) * (x ^ ((7 : ℝ) / 2))⁻¹ by ring]
    linarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  rw [← hrew x hx, ← hrew (x + 1) (by linarith)]; linarith

private lemma rpow_neg_five_halves_two_term_le {x : ℝ} (hx : 2 ≤ x) :
    1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2) ≤
      5 / (2 * x ^ ((7 : ℝ) / 2)) + 35 / (8 * (x - 1) ^ ((9 : ℝ) / 2)) := by
  have hx1 : 0 < x - 1 := by linarith
  have hxpos : 0 < x := by linarith
  set K : ℝ := (35 / 8 : ℝ) * (x - 1) ^ (-(9 : ℝ) / 2)
  let h : ℝ → ℝ := fun t ↦ t ^ (-(5 : ℝ) / 2) - x ^ (-(5 : ℝ) / 2) +
    (5 / 2 : ℝ) * x ^ (-(7 : ℝ) / 2) * (t - x) - K * (t - x) ^ 2
  let h' : ℝ → ℝ := fun t ↦
    -(5 / 2 : ℝ) * t ^ (-(7 : ℝ) / 2) + (5 / 2 : ℝ) * x ^ (-(7 : ℝ) / 2) - 2 * K * (t - x)
  have hdh : ∀ t ∈ Set.Icc (x - 1) x, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hd1 := Real.hasDerivAt_rpow_const (x := t) (p := -(5 : ℝ) / 2)
      (Or.inl (lt_of_lt_of_le hx1 ht.1).ne')
    have hd3 := ((hasDerivAt_id' t).sub_const x).const_mul ((5 / 2 : ℝ) * x ^ (-(7 : ℝ) / 2))
    have hd4 := (((hasDerivAt_id' t).sub_const x).fun_pow 2).const_mul K
    refine (((hd1.sub_const _).fun_add hd3).fun_sub hd4).congr_deriv ?_
    dsimp [h']; rw [show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by ring]; ring
  have hanti_h' : StrictAntiOn h' (Set.Ici (x - 1)) := by
    refine strictAntiOn_Ici_of_hasDerivAt_neg
      (f' := fun t ↦ (35 / 4 : ℝ) * t ^ (-(9 : ℝ) / 2) - 2 * K) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := -(7 : ℝ) / 2)
        (Or.inl (lt_of_lt_of_le hx1 ht).ne')).const_mul (-(5 / 2 : ℝ))
      refine ((hd1.add_const _).fun_sub
        (((hasDerivAt_id' t).sub_const x).const_mul (2 * K))).congr_deriv ?_
      rw [show -(7 : ℝ) / 2 - 1 = -(9 : ℝ) / 2 by ring]; ring
    · have htpos : 0 < t := lt_trans hx1 ht
      have hinv : t ^ (-(9 : ℝ) / 2) < (x - 1) ^ (-(9 : ℝ) / 2) := by
        rw [show -(9 : ℝ) / 2 = -((9 : ℝ) / 2) by ring,
          Real.rpow_neg htpos.le, Real.rpow_neg hx1.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx1 _)
          (Real.rpow_lt_rpow hx1.le ht (by norm_num))
      dsimp [K]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' (by linarith : x - 1 < x)
    (fun t ht ↦ (hdh t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdh t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have h'c_pos : 0 < h' c := by
    rw [← show h' x = 0 by dsimp [h']; ring]; exact hanti_h' hc.1.le (by linarith : x - 1 ≤ x) hc.2
  have hxm1_neg : h (x - 1) < 0 := by
    rw [show x - (x - 1) = 1 by ring, div_one] at hslope
    linarith [show h x = 0 by dsimp [h]; ring]
  dsimp only [h, K] at hxm1_neg
  have hrw : ∀ (u : ℝ) (hu : 0 < u) (p : ℝ), u ^ (-p) = 1 / u ^ p :=
    fun u hu p ↦ by rw [Real.rpow_neg hu.le, one_div]
  rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by ring,
    show -(9 : ℝ) / 2 = -((9 : ℝ) / 2) by ring,
    hrw (x - 1) hx1, hrw x hxpos, hrw x hxpos, hrw (x - 1) hx1] at hxm1_neg
  linarith [show 1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2) -
      5 / (2 * x ^ ((7 : ℝ) / 2)) - 35 / (8 * (x - 1) ^ ((9 : ℝ) / 2)) =
    1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2) +
      (5 / 2) * (1 / x ^ ((7 : ℝ) / 2)) * (x - 1 - x) -
      (35 / 8) * (1 / (x - 1) ^ ((9 : ℝ) / 2)) * (x - 1 - x) ^ 2 by ring]

/-! ### Elementary logarithm inequalities -/

/-- Strict quadratic lower bound `x - x² / 2 < log(1 + x)` for `x > 0`. -/
theorem log_one_add_gt_sub_sq_div_two {x : ℝ} (hx : 0 < x) : x - x ^ 2 / 2 < Real.log (1 + x) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_Ici_of_hasDerivAt_pos
      (f' := fun t ↦ t ^ 2 / (1 + t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht1 : 1 + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
      have hdlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
        ((hasDerivAt_id' t).const_add 1).log ht1
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      refine (hdlog.fun_sub ((hasDerivAt_id' t).fun_sub hsq)).congr_deriv ?_
      field_simp [ht1]; ring
    · have ht0 : 0 < t := ht
      positivity
  have h0 : h 0 < h x := hmono (le_refl 0) (le_of_lt hx) hx
  simp only [h, add_zero, Real.log_one] at h0; linarith

/-- Strict linear upper bound `log(1 + x) < x` for `x > 0`. -/
theorem log_one_add_lt {x : ℝ} (hx : 0 < x) : Real.log (1 + x) < x :=
  by linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith)]

/-! ### Main-term log-ratio and second-difference bounds -/

/-- Normalized logarithm `k ↦ log T̄(k) / k` of the overpartition asymptotic main term
`T̄(k) = ((π² / 8) / (π √k)²) (1 - 1 / (π √k)) exp(π √k)`. -/
noncomputable def mainTermLogDiv (k : ℕ) : ℝ :=
  Real.log ((Real.pi ^ 2 / 8 / (Real.pi * Real.sqrt k) ^ 2) *
    (1 - 1 / (Real.pi * Real.sqrt k)) * Real.exp (Real.pi * Real.sqrt k)) / (k : ℝ)

/-- Definitional equation for `mainTermLogDiv`. -/
theorem mainTermLogDiv_def : mainTermLogDiv = fun k : ℕ ↦
    Real.log ((Real.pi ^ 2 / 8 / (Real.pi * Real.sqrt k) ^ 2) *
      (1 - 1 / (Real.pi * Real.sqrt k)) * Real.exp (Real.pi * Real.sqrt k)) / (k : ℝ) := rfl

@[simp, grind =]
theorem mainTermLogDiv_apply (k : ℕ) : mainTermLogDiv k =
    Real.log ((Real.pi ^ 2 / 8 / (Real.pi * Real.sqrt k) ^ 2) *
      (1 - 1 / (Real.pi * Real.sqrt k)) * Real.exp (Real.pi * Real.sqrt k)) / (k : ℝ) := rfl

private noncomputable def g1 (x : ℝ) : ℝ := mu x / x
private noncomputable def g2 (x : ℝ) : ℝ := -3 * Real.log (mu x) / x
private noncomputable def g3 (x : ℝ) : ℝ := Real.log (mu x - 1) / x
private noncomputable def g4 (x : ℝ) : ℝ := Real.log cbar / x
private lemma f_T_eq_sum_g {k : ℕ} (hk : 1 ≤ k) : mainTermLogDiv k = g1 k + g2 k + g3 k + g4 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hmu1 : 1 < mu k := by unfold mu; nlinarith [Real.pi_gt_three]
  have hmupos : 0 < mu k := by linarith
  have hcbar : 0 < cbar := by unfold cbar; positivity
  have hsub : 1 - 1 / mu k = (mu k - 1) / mu k := by field_simp [hmupos.ne']
  have harg1 : 0 < cbar / (mu k) ^ 2 := by positivity
  have harg2 : 0 < 1 - 1 / mu k := by rw [hsub]; positivity
  have hlog : Real.log ((cbar / (mu k) ^ 2) * (1 - 1 / mu k) * Real.exp (mu k)) =
      mu k - 3 * Real.log (mu k) + Real.log (mu k - 1) + Real.log cbar := by
    rw [Real.log_mul (mul_pos harg1 harg2).ne' (Real.exp_pos _).ne',
      Real.log_mul harg1.ne' harg2.ne', Real.log_exp,
      Real.log_div hcbar.ne' (pow_ne_zero 2 hmupos.ne'), Real.log_pow, hsub,
      Real.log_div (by linarith : mu k - 1 ≠ 0) hmupos.ne']; ring
  simp only [mainTermLogDiv, g1, g2, g3, g4]
  change Real.log ((cbar / (mu k) ^ 2) * (1 - 1 / mu k) * Real.exp (mu k)) / (k : ℝ) = _
  rw [hlog]; ring

private lemma const_mul_rpow_second_diff {c p a : ℝ} (hc : 0 < c) (hp : p < 0) (ha : 0 < a) :
    c * p * (p - 1) * (a + 2) ^ (p - 2) <
        c * (a + 2) ^ p + c * a ^ p - 2 * (c * (a + 1) ^ p) ∧
      c * (a + 2) ^ p + c * a ^ p - 2 * (c * (a + 1) ^ p) < c * p * (p - 1) * a ^ (p - 2) := by
  let f₁ : ℝ → ℝ := fun x ↦ c * p * x ^ (p - 1)
  let f₂ : ℝ → ℝ := fun x ↦ c * p * (p - 1) * x ^ (p - 2)
  have hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt (fun t ↦ c * t ^ p) (f₁ x) x := fun x hx ↦
    ((Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha hx.1).ne')).const_mul c).congr_deriv
      (by dsimp [f₁]; ring)
  have hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (f₂ x) x := fun x hx ↦
    ((Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha hx.1).ne')).const_mul
      (c * p)).congr_deriv
      (by dsimp [f₂]; rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hanti : StrictAntiOn f₂ (Set.Ici a) := by
    refine strictAntiOn_Ici_of_hasDerivAt_neg
      (f' := fun x ↦ c * p * (p - 1) * (p - 2) * x ^ (p - 3)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact ((Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le ha hx).ne')).const_mul (c * p * (p - 1))).congr_deriv
        (by rw [show p - 2 - 1 = p - 3 by ring]; ring)
    · have hcpos : c * p * (p - 1) * (p - 2) < 0 :=
        mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc hp) (by linarith)) (by linarith)
      exact mul_neg_of_neg_of_pos hcpos (Real.rpow_pos_of_pos (lt_trans ha hx) _)
  exact second_diff_bounds_of_strictAntiOn hd₁ hd₂ hanti

private lemma g1_second_diff_bounds {a : ℝ} (ha : 3 ≤ a) :
    3 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2)) < g1 (a + 2) + g1 a - 2 * g1 (a + 1) ∧
      g1 (a + 2) + g1 a - 2 * g1 (a + 1) < 3 * Real.pi / (4 * a ^ ((5 : ℝ) / 2)) := by
  have hg1 : ∀ x : ℝ, 0 < x → g1 x = Real.pi * x ^ (-(1 : ℝ) / 2) := fun x hx ↦ by
    unfold g1 mu; rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub_one hx.ne']; norm_num
  have hb := const_mul_rpow_second_diff (a := a) Real.pi_pos
    (by norm_num : -(1 : ℝ) / 2 < 0) (by linarith)
  have hrw : ∀ x : ℝ, 0 < x → Real.pi * (-(1 : ℝ) / 2) * (-(1 : ℝ) / 2 - 1) *
      x ^ (-(1 : ℝ) / 2 - 2) = 3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) := fun x hx ↦ by
    rw [show -(1 : ℝ) / 2 - 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hx.le]; ring
  rw [← hg1 (a + 2) (by linarith), ← hg1 a (by linarith), ← hg1 (a + 1) (by linarith),
    hrw (a + 2) (by linarith), hrw a (by linarith)] at hb
  exact hb

private lemma hasDerivAt_mu {x : ℝ} (hx : 0 < x) : HasDerivAt mu (mu x / (2 * x)) x := by
  refine (((hasDerivAt_id' x).sqrt hx.ne').const_mul Real.pi).congr_deriv ?_
  unfold mu; field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; exact (Real.sq_sqrt hx.le).symm
private lemma hasDerivAt_log_mu {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (mu t)) (1 / (2 * x)) x := by
  have hmu : 0 < mu x := by unfold mu; positivity
  refine ((hasDerivAt_mu hx).log hmu.ne').congr_deriv ?_
  field_simp [hmu.ne', hx.ne']

private lemma g2_second_diff_bounds {a : ℝ} (ha : 3 ≤ a) :
    9 / (2 * a ^ (3 : ℕ)) - 6 * Real.log (mu a) / a ^ (3 : ℕ) <
        g2 (a + 2) + g2 a - 2 * g2 (a + 1) ∧
      g2 (a + 2) + g2 a - 2 * g2 (a + 1) <
        9 / (2 * (a + 2) ^ (3 : ℕ)) - 6 * Real.log (mu (a + 2)) / (a + 2) ^ (3 : ℕ) := by
  let f₁ : ℝ → ℝ := fun x ↦ (3 * Real.log (mu x) - 3 / 2) / x ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ (9 / 2 - 6 * Real.log (mu x)) / x ^ 3
  have hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt g2 (f₁ x) x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [hx.1]
    exact (((hasDerivAt_log_mu hxpos).const_mul (-3)).fun_div (hasDerivAt_id' x)
      hxpos.ne').congr_deriv (by dsimp [f₁]; field_simp [hxpos.ne']; ring)
  have hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (f₂ x) x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [hx.1]
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((((hasDerivAt_log_mu hxpos).const_mul 3).sub_const (3 / 2 : ℝ)).fun_div
      hden (pow_ne_zero 2 hxpos.ne')).congr_deriv (by dsimp [f₂]; field_simp [hxpos.ne']; ring)
  have hmono : StrictMonoOn f₂ (Set.Ici a) := by
    refine strictMonoOn_Ici_of_hasDerivAt_pos
      (f' := fun x ↦ (18 * Real.log (mu x) - 33 / 2) / x ^ 4) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hxpos : 0 < x := by linarith [show a ≤ x from hx]
      have hnum : HasDerivAt (fun t ↦ 9 / 2 - 6 * Real.log (mu t)) (-(3 / x)) x :=
        ((hasDerivAt_const x (9 / 2 : ℝ)).fun_sub
          ((hasDerivAt_log_mu hxpos).const_mul 6)).congr_deriv (by field_simp [hxpos.ne']; ring)
      have hden : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact (hnum.fun_div hden (pow_ne_zero 3 hxpos.ne')).congr_deriv
        (by field_simp [hxpos.ne']; ring)
    · have hsq : 1 < Real.sqrt x := sqrt_gt_of_sq_lt zero_le_one (by linarith [show a < x from hx])
      have hlog1 : 1 < Real.log (mu x) := (Real.lt_log_iff_exp_lt (by unfold mu; positivity)).mpr
        (by unfold mu; nlinarith [Real.exp_one_lt_three, Real.pi_gt_three])
      exact div_pos (by linarith) (pow_pos (by linarith [show a < x from hx]) 4)
  have hb := second_diff_bounds_of_strictMonoOn hd₁ hd₂ hmono
  simpa only [f₂, sub_div, div_div, mul_comm (a ^ 3) 2, mul_comm ((a + 2) ^ 3) 2] using hb

private lemma g4_second_diff_bounds {a : ℝ} (ha : 3 ≤ a) :
    2 * Real.log cbar / (a + 2) ^ (3 : ℕ) < g4 (a + 2) + g4 a - 2 * g4 (a + 1) ∧
      g4 (a + 2) + g4 a - 2 * g4 (a + 1) < 2 * Real.log cbar / a ^ (3 : ℕ) := by
  have hcb : 0 < Real.log cbar := Real.log_pos (by unfold cbar; nlinarith [Real.pi_gt_three])
  have hg4 : ∀ x : ℝ, 0 < x → g4 x = Real.log cbar * x ^ (-1 : ℝ) := fun x hx ↦ by
    unfold g4; rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hb := const_mul_rpow_second_diff (a := a) hcb (by norm_num : (-1 : ℝ) < 0) (by linarith)
  have hrw : ∀ x : ℝ, 0 < x → Real.log cbar * (-1 : ℝ) * (-1 - 1) * x ^ ((-1 : ℝ) - 2) =
      2 * Real.log cbar / x ^ (3 : ℕ) := fun x hx ↦ by
    rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast]; ring
  rw [← hg4 (a + 2) (by linarith), ← hg4 a (by linarith), ← hg4 (a + 1) (by linarith),
    hrw (a + 2) (by linarith), hrw a (by linarith)] at hb
  exact hb

private noncomputable def g3Aux (u : ℝ) : ℝ :=
  (2 * Real.log (u - 1) - (6 * u ^ 2 - 5 * u) / (4 * (u - 1) ^ 2)) / u ^ 6
private lemma g3Aux_strictAntiOn : StrictAntiOn g3Aux (Set.Ici 5) := by
  refine strictAntiOn_Ici_of_hasDerivAt_neg
    (f' := fun u ↦ ((44 * u ^ 3 - 75 * u ^ 2 + 33 * u) / (4 * (u - 1) ^ 3) -
      12 * Real.log (u - 1)) / u ^ 7) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hu0 : u ≠ 0 := by linarith [show 5 ≤ u from hu]
    have hu1 : u - 1 ≠ 0 := by linarith [show 5 ≤ u from hu]
    have hdlog : HasDerivAt (fun t ↦ 2 * Real.log (t - 1)) (2 / (u - 1)) u :=
      ((((hasDerivAt_id' u).sub_const 1).log hu1).const_mul 2).congr_deriv (by ring)
    have hdp : HasDerivAt (fun t ↦ 6 * t ^ 2 - 5 * t) (12 * u - 5) u :=
      ((hasDerivAt_pow 2 u).const_mul (6 : ℝ) |>.congr_deriv (by ring)).fun_sub
        (by simpa using (hasDerivAt_id' u).const_mul (5 : ℝ))
    have hdq : HasDerivAt (fun t ↦ 4 * (t - 1) ^ 2) (8 * (u - 1)) u :=
      ((((hasDerivAt_id' u).sub_const (1 : ℝ)).fun_pow 2).const_mul (4 : ℝ)).congr_deriv (by ring)
    have hdu6 : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * u ^ 5) u := by simpa using hasDerivAt_pow 6 u
    exact ((hdlog.fun_sub (hdp.fun_div hdq (by positivity))).fun_div hdu6
      (pow_ne_zero 6 hu0)).congr_deriv (by field_simp [hu0, hu1]; ring)
  · set v : ℝ := u - 1
    have hv4 : 4 < v := by dsimp [v]; linarith [show 5 < u from hu]
    have hvpos : 0 < v := by linarith
    have hid : (44 * u ^ 3 - 75 * u ^ 2 + 33 * u) / (4 * (u - 1) ^ 3) =
        11 + 57 / (4 * v) + 15 / (4 * v ^ 2) + 1 / (2 * v ^ 3) := by
      change (44 * u ^ 3 - 75 * u ^ 2 + 33 * u) / (4 * v ^ 3) = _
      rw [show u = v + 1 by dsimp [v]; ring]; field_simp [hvpos.ne']; ring
    have h1 : 57 / (4 * v) < 57 / 16 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 15 / (4 * v ^ 2) < 15 / 64 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    have h3 : 1 / (2 * v ^ 3) < 1 / 128 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    have hlog_gt : (4 : ℝ) / 3 < Real.log v := (Real.lt_log_iff_exp_lt hvpos).mpr
      (lt_trans (exp_lt_of_cert 2 (2 / 3) 4 (4 / 3) (by norm_num) (by norm_num)
        (by unfold taylorExp5; norm_num)) hv4)
    refine div_neg_of_neg_of_pos ?_ (pow_pos (by linarith) 7)
    rw [hid]; change _ - 12 * Real.log v < 0; linarith

private noncomputable def g3Deriv2 (x : ℝ) : ℝ :=
  2 * Real.log (mu x - 1) / x ^ (3 : ℕ) - 5 * Real.pi / (4 * x ^ ((5 : ℝ) / 2) * (mu x - 1)) -
    Real.pi ^ 2 / (4 * x ^ (2 : ℕ) * (mu x - 1) ^ (2 : ℕ))
private lemma g3_second_diff_bounds {a : ℝ} (ha : 3 ≤ a) :
    g3Deriv2 (a + 2) < g3 (a + 2) + g3 a - 2 * g3 (a + 1) ∧
      g3 (a + 2) + g3 a - 2 * g3 (a + 1) < g3Deriv2 a := by
  let f₁ : ℝ → ℝ := fun x ↦ (mu x / (2 * (mu x - 1)) - Real.log (mu x - 1)) / x ^ 2
  have hmu5 : ∀ x : ℝ, 3 ≤ x → 5 ≤ mu x := fun x hx ↦ by
    have hsq : (173 / 100 : ℝ) < Real.sqrt x := sqrt_gt_of_sq_lt (by norm_num) (by nlinarith)
    unfold mu; nlinarith [pi_gt_314]
  have hdlog : ∀ x : ℝ, 3 ≤ x →
      HasDerivAt (fun t ↦ Real.log (mu t - 1)) (mu x / (2 * x * (mu x - 1))) x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith
    have hm1 : 0 < mu x - 1 := by linarith [hmu5 x hx]
    exact (((hasDerivAt_mu hxpos).sub_const 1).log hm1.ne').congr_deriv
      (by field_simp [hxpos.ne', hm1.ne'])
  have hd₁ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt g3 (f₁ x) x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [hx.1]
    have hm1 : 0 < mu x - 1 := by linarith [hmu5 x (le_trans ha hx.1)]
    exact ((hdlog x (le_trans ha hx.1)).fun_div (hasDerivAt_id' x) hxpos.ne').congr_deriv
      (by dsimp [f₁]; field_simp [hxpos.ne', hm1.ne'])
  have hrp5 : ∀ x : ℝ, 0 < x → x ^ ((5 : ℝ) / 2) = x ^ (2 : ℕ) * Real.sqrt x := fun x hx ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]; norm_num
  have hsq3 : ∀ x : ℝ, 0 < x → Real.sqrt x ^ 3 = x * Real.sqrt x := fun x hx ↦ by
    rw [show Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x by ring, Real.sq_sqrt hx.le]
  have hd₂ : ∀ x ∈ Set.Icc a (a + 2), HasDerivAt f₁ (g3Deriv2 x) x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [hx.1]
    have hm1 : 0 < mu x - 1 := by linarith [hmu5 x (le_trans ha hx.1)]
    have hnum1 : HasDerivAt (fun t ↦ mu t / (2 * (mu t - 1)))
        (-mu x / (4 * x * (mu x - 1) ^ 2)) x := by
      have hdq : HasDerivAt (fun t ↦ 2 * (mu t - 1)) (mu x / x) x :=
        (((hasDerivAt_mu hxpos).sub_const 1).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact ((hasDerivAt_mu hxpos).fun_div hdq (by positivity)).congr_deriv
        (by field_simp [hxpos.ne', hm1.ne']; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine ((hnum1.fun_sub (hdlog x (le_trans ha hx.1))).fun_div hden
      (pow_ne_zero 2 hxpos.ne')).congr_deriv ?_
    unfold g3Deriv2; rw [hrp5 x hxpos]; unfold mu at hm1 ⊢
    field_simp [hxpos.ne', hm1.ne', (Real.sqrt_pos.mpr hxpos).ne']
    ring_nf; rw [hsq3 x hxpos, Real.sq_sqrt hxpos.le]; ring
  have hg3_eq : ∀ x ∈ Set.Ici a, g3Deriv2 x = Real.pi ^ 6 * g3Aux (mu x) := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [show a ≤ x from hx]
    have hm1 : 0 < mu x - 1 := by linarith [hmu5 x (le_trans ha hx)]
    have hmu6 : (mu x) ^ 6 = Real.pi ^ 6 * x ^ 3 := by
      unfold mu; rw [mul_pow, show Real.sqrt x ^ 6 = (Real.sqrt x ^ 2) ^ 3 by ring,
        Real.sq_sqrt hxpos.le]
    unfold g3Deriv2 g3Aux; rw [hrp5 x hxpos, hmu6]; unfold mu at hm1 ⊢
    field_simp [hxpos.ne', hm1.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hxpos).ne']
    ring_nf; rw [hsq3 x hxpos, Real.sq_sqrt hxpos.le]; ring
  exact second_diff_bounds_of_strictAntiOn hd₁ hd₂ (fun x hx y hy hxy ↦ by
    rw [hg3_eq x hx, hg3_eq y hy]
    exact mul_lt_mul_of_pos_left
      (g3Aux_strictAntiOn (hmu5 x (le_trans ha hx)) (hmu5 y (le_trans ha hy))
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith [le_trans ha hx]) hxy)
          Real.pi_pos)) (by positivity))

private lemma f_T_bounds_of_mu_cert {k m₁ m₂ : ℕ} {ulo uhi r₁ r₂ : ℝ} (hk : 1 ≤ k)
    (hulo2 : 2 ≤ ulo) (hulo : ulo < mu k) (huhi : mu k < uhi)
    (hr₁ : 0 ≤ r₁) (hs₁ : (m₁ : ℝ) + r₁ ≤ ulo - (k : ℝ) / 2)
    (hc₁ : 8 * (k : ℝ) * ulo / (ulo - 1) < (2718281828 / 1000000000 : ℝ) ^ m₁ * taylorExp5 r₁)
    (hr₂ : 0 ≤ r₂) (hs₂ : uhi - 4 * (k : ℝ) / 5 ≤ (m₂ : ℝ) - r₂)
    (hc₂ : (27182819 / 10000000 : ℝ) ^ m₂ < (8 * (k : ℝ) * uhi / (uhi - 1)) * taylorExp5 r₂) :
    (1 : ℝ) / 2 < mainTermLogDiv k ∧ mainTermLogDiv k < 4 / 5 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Tfun : ℝ → ℝ := fun u ↦ ((u - 1) / (8 * (k : ℝ) * u)) * Real.exp u
  have hT_mono : StrictMonoOn Tfun (Set.Ici 2) := by
    refine strictMonoOn_Ici_of_hasDerivAt_pos
      (f' := fun u ↦ ((u ^ 2 - u + 1) / (8 * (k : ℝ) * u ^ 2)) * Real.exp u)
      (fun u hu ↦ ?_) (fun u hu ↦ by
        have hu2 : 2 < u := hu; have hq : 0 < u ^ 2 - u + 1 := by nlinarith
        positivity)
    have hu0 : u ≠ 0 := by linarith [show (2 : ℝ) ≤ u from hu]
    have hdrat : HasDerivAt (fun t ↦ (t - 1) / (8 * (k : ℝ) * t)) (1 / (8 * (k : ℝ) * u ^ 2)) u :=
      (((hasDerivAt_id' u).sub_const 1).fun_div
        (by simpa using (hasDerivAt_id' u).const_mul (8 * (k : ℝ))) (by positivity)).congr_deriv
        (by field_simp [hu0, hkpos.ne']; ring)
    exact (hdrat.fun_mul (Real.hasDerivAt_exp u)).congr_deriv (by field_simp [hu0, hkpos.ne']; ring)
  have hfT_eq : mainTermLogDiv k = Real.log (Tfun (mu k)) / (k : ℝ) := by
    unfold mainTermLogDiv Tfun mu; congr 2
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hkpos).ne', hkpos.ne']
    rw [Real.sq_sqrt hkpos.le]; ring
  have hmu2 : 2 < mu k := lt_of_le_of_lt hulo2 hulo
  have hTpos : 0 < Tfun (mu k) := by
    dsimp [Tfun]; exact mul_pos (div_pos (by linarith) (by positivity)) (Real.exp_pos _)
  rw [hfT_eq, lt_div_iff₀ hkpos, div_lt_iff₀ hkpos,
    Real.lt_log_iff_exp_lt hTpos, Real.log_lt_iff_lt_exp hTpos]
  refine ⟨lt_trans ?_ (hT_mono hulo2 hmu2.le hulo),
    lt_trans (hT_mono hmu2.le (lt_trans hmu2 huhi).le huhi) ?_⟩
  · dsimp only [Tfun]
    have hexp :=
      exp_gt_of_cert m₁ r₁ (8 * (k : ℝ) * ulo / (ulo - 1)) (ulo - (k : ℝ) / 2) hr₁ hs₁ hc₁
    rw [div_lt_iff₀ (by linarith), show Real.exp (ulo - (k : ℝ) / 2) =
        Real.exp ulo / Real.exp (1 / 2 * (k : ℝ)) by rw [Real.exp_sub]; congr 2; ring,
      div_mul_eq_mul_div, lt_div_iff₀ (Real.exp_pos _)] at hexp
    rw [show (ulo - 1) / (8 * (k : ℝ) * ulo) * Real.exp ulo =
        ((ulo - 1) * Real.exp ulo) / (8 * (k : ℝ) * ulo) by ring,
      lt_div_iff₀ (by positivity : 0 < 8 * (k : ℝ) * ulo)]
    linarith
  · dsimp only [Tfun]
    have hexp :=
      exp_lt_of_cert m₂ r₂ (8 * (k : ℝ) * uhi / (uhi - 1)) (uhi - 4 * (k : ℝ) / 5) hr₂ hs₂ hc₂
    have huhi2 : 2 < uhi := lt_trans hmu2 huhi
    rw [lt_div_iff₀ (by linarith), show Real.exp (uhi - 4 * (k : ℝ) / 5) =
        Real.exp uhi / Real.exp (4 / 5 * (k : ℝ)) by rw [Real.exp_sub]; congr 2; ring,
      div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos _)] at hexp
    rw [show (uhi - 1) / (8 * (k : ℝ) * uhi) * Real.exp uhi =
        ((uhi - 1) * Real.exp uhi) / (8 * (k : ℝ) * uhi) by ring,
      div_lt_iff₀ (by positivity : 0 < 8 * (k : ℝ) * uhi)]
    linarith

private lemma f_T_bounds_small {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (1 : ℝ) / 2 < mainTermLogDiv k ∧ mainTermLogDiv k < 4 / 5 := by
  have hpilo := pi_gt_31415; have hpihi := pi_lt_31416
  interval_cases k
  · exact f_T_bounds_of_mu_cert (m₁ := 2) (m₂ := 3) (ulo := 157 / 50) (uhi := 63 / 20)
      (r₁ := 16 / 25) (r₂ := 13 / 20) (by omega) (by norm_num)
      (by unfold mu; simp [Real.sqrt_one]; linarith) (by unfold mu; simp [Real.sqrt_one]; linarith)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
  · have h1 := sqrt_gt_of_sq_lt (q := 1414 / 1000) (x := 2) (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 < 1415 / 1000 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    exact f_T_bounds_of_mu_cert (m₁ := 3) (m₂ := 3) (ulo := 111 / 25) (uhi := 89 / 20)
      (r₁ := 11 / 25) (r₂ := 3 / 20) (by omega) (by norm_num)
      (by unfold mu; push_cast; nlinarith) (by unfold mu; push_cast; nlinarith)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
  · have h1 := sqrt_gt_of_sq_lt (q := 1732 / 1000) (x := 3) (by norm_num) (by norm_num)
    have h2 : Real.sqrt 3 < 1733 / 1000 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    exact f_T_bounds_of_mu_cert (m₁ := 3) (m₂ := 4) (ulo := 136 / 25) (uhi := 109 / 20)
      (r₁ := 47 / 50) (r₂ := 19 / 20) (by omega) (by norm_num)
      (by unfold mu; push_cast; nlinarith) (by unfold mu; push_cast; nlinarith)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
  · have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact f_T_bounds_of_mu_cert (m₁ := 4) (m₂ := 4) (ulo := 157 / 25) (uhi := 629 / 100)
      (r₁ := 7 / 25) (r₂ := 91 / 100) (by omega) (by norm_num)
      (by unfold mu; push_cast; rw [hsq4]; linarith) (by unfold mu; push_cast; rw [hsq4]; linarith)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)

private lemma mainTerm_lower_aux {a : ℝ} (ha3 : 3 ≤ a) :
    3 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2)) - 5 * Real.log (mu a) / a ^ (3 : ℕ) <
      3 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2)) +
        (9 / (2 * a ^ (3 : ℕ)) - 6 * Real.log (mu a) / a ^ (3 : ℕ)) +
        g3Deriv2 (a + 2) + 2 * Real.log cbar / (a + 2) ^ (3 : ℕ) := by
  have hapos : 0 < a := by linarith
  have ha2pos : 0 < a + 2 := by linarith
  unfold g3Deriv2
  have hmu_a2 : 7 < mu (a + 2) := by
    have hsq5 : (223 / 100 : ℝ) < Real.sqrt (a + 2) := sqrt_gt_of_sq_lt (by norm_num) (by nlinarith)
    unfold mu; nlinarith [pi_gt_314]
  have hm1_gt : (3 / 4 : ℝ) * mu (a + 2) < mu (a + 2) - 1 := by linarith
  have ht1 : 5 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2) * (mu (a + 2) - 1)) < 5 / (3 * a ^ 3) := by
    have hs : 5 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2) * (mu (a + 2) - 1)) <
        5 * Real.pi / (4 * (a + 2) ^ ((5 : ℝ) / 2) * ((3 / 4) * mu (a + 2))) := by gcongr
    refine lt_of_lt_of_le (lt_of_lt_of_eq hs ?_)
      (show 5 / (3 * (a + 2) ^ 3) ≤ _ by gcongr; linarith)
    rw [show (a + 2) ^ ((5 : ℝ) / 2) = (a + 2) ^ 2 * Real.sqrt (a + 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (a + 2) 2, ← Real.rpow_add ha2pos]; norm_num]
    unfold mu; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ha2pos).ne', ha2pos.ne']
    rw [Real.sq_sqrt ha2pos.le]
  have ht2 : Real.pi ^ 2 / (4 * (a + 2) ^ 2 * (mu (a + 2) - 1) ^ 2) < 4 / (9 * a ^ 3) := by
    have hs : Real.pi ^ 2 / (4 * (a + 2) ^ 2 * (mu (a + 2) - 1) ^ 2) <
        Real.pi ^ 2 / (4 * (a + 2) ^ 2 * ((3 / 4) * mu (a + 2)) ^ 2) := by gcongr
    refine lt_of_lt_of_le (lt_of_lt_of_eq hs ?_)
      (show 4 / (9 * (a + 2) ^ 3) ≤ _ by gcongr; linarith)
    unfold mu; rw [mul_pow, mul_pow, Real.sq_sqrt ha2pos.le]
    field_simp [Real.pi_ne_zero, ha2pos.ne']; ring
  have hcbar_pos : 0 < 2 * Real.log cbar / (a + 2) ^ 3 :=
    div_pos (mul_pos (by norm_num) (Real.log_pos (by unfold cbar; nlinarith [Real.pi_gt_three])))
      (by positivity)
  by_cases ha8 : a < 8
  · have hlog_pos : 0 < 2 * Real.log (mu (a + 2) - 1) / (a + 2) ^ 3 :=
      div_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))) (by positivity)
    have hmu_lt := log_mu_lt_of_cert (x := a) (q := 3) 2 (7 / 18) (43 / 18) (by norm_num) hapos
      (by linarith) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
    have hrem : Real.log (mu a) / a ^ 3 < 43 / (18 * a ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hapos 3]
    have hid : 9 / (2 * a ^ 3) - 6 * Real.log (mu a) / a ^ 3 - 5 / (3 * a ^ 3) - 4 / (9 * a ^ 3) =
        -(5 * Real.log (mu a) / a ^ 3) + (43 / (18 * a ^ 3) - Real.log (mu a) / a ^ 3) := by ring
    linarith
  · push Not at ha8
    have hcube : (a + 2) ^ 3 < 2 * a ^ 3 := by
      have hd : 2 * a ^ 3 - (a + 2) ^ 3 =
          (a - 8) ^ 3 + 18 * (a - 8) ^ 2 + 84 * (a - 8) + 24 := by ring
      linarith [pow_nonneg (by linarith : 0 ≤ a - 8) 3, sq_nonneg (a - 8)]
    have hlog_step : Real.log (mu a) - 1 / 6 < Real.log (mu (a + 2) - 1) := by
      have h1 : Real.log (mu a) < Real.log (mu (a + 2)) :=
        Real.log_lt_log (by unfold mu; positivity)
          (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hapos.le (by linarith)) Real.pi_pos)
      have hm1pos : 0 < mu (a + 2) - 1 := by linarith
      have hl := log_one_add_lt (div_pos one_pos hm1pos)
      have hdiv : 1 + 1 / (mu (a + 2) - 1) = mu (a + 2) / (mu (a + 2) - 1) := by
        field_simp [hm1pos.ne']; ring
      rw [hdiv, Real.log_div (by linarith) hm1pos.ne'] at hl
      have h16 : 1 / (mu (a + 2) - 1) < 1 / 6 := by
        rw [div_lt_div_iff₀ hm1pos (by norm_num)]; linarith
      linarith
    have hlog_a_pos : 0 < Real.log (mu a) := Real.log_pos (by
      have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      unfold mu; nlinarith [Real.pi_gt_three])
    have hratio : Real.log (mu a) / a ^ 3 < 2 * Real.log (mu a) / (a + 2) ^ 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsub : 2 * Real.log (mu a) / (a + 2) ^ 3 - 1 / (3 * (a + 2) ^ 3) <
        2 * Real.log (mu (a + 2) - 1) / (a + 2) ^ 3 := by
      rw [show 2 * Real.log (mu a) / (a + 2) ^ 3 - 1 / (3 * (a + 2) ^ 3) =
          2 * (Real.log (mu a) - 1 / 6) / (a + 2) ^ 3 by field_simp [ha2pos.ne']; ring]
      gcongr
    have h13 : 1 / (3 * (a + 2) ^ 3) ≤ 1 / (3 * a ^ 3) := by gcongr; linarith
    have hr : 0 < 9 / (2 * a ^ 3) - 1 / (3 * a ^ 3) - 5 / (3 * a ^ 3) - 4 / (9 * a ^ 3) := by
      rw [show 9 / (2 * a ^ 3) - 1 / (3 * a ^ 3) - 5 / (3 * a ^ 3) - 4 / (9 * a ^ 3) =
        37 / (18 * a ^ 3) by ring]; positivity
    have h6 : 6 * Real.log (mu a) / a ^ 3 =
        5 * Real.log (mu a) / a ^ 3 + Real.log (mu a) / a ^ 3 := by ring
    linarith

private lemma mainTerm_upper_aux {a : ℝ} (ha3 : 3 ≤ a) :
    3 * Real.pi / (4 * a ^ ((5 : ℝ) / 2)) +
        (9 / (2 * (a + 2) ^ (3 : ℕ)) - 6 * Real.log (mu (a + 2)) / (a + 2) ^ (3 : ℕ)) +
        g3Deriv2 a + 2 * Real.log cbar / a ^ (3 : ℕ) <
      3 * Real.pi / (4 * a ^ ((5 : ℝ) / 2)) -
        3 * Real.log (mu (a + 2)) / (a + 2) ^ (3 : ℕ) + 4 / a ^ (3 : ℕ) := by
  have hapos : 0 < a := by linarith
  have ha2pos : 0 < a + 2 := by linarith
  unfold g3Deriv2
  have hmu_a : 5 < mu a := by
    have hsq3 : (173 / 100 : ℝ) < Real.sqrt a := sqrt_gt_of_sq_lt (by norm_num) (by nlinarith)
    unfold mu; nlinarith [pi_gt_314]
  have hm1_a : 0 < mu a - 1 := by linarith
  have ht1 : 5 / (4 * a ^ 3) < 5 * Real.pi / (4 * a ^ ((5 : ℝ) / 2) * (mu a - 1)) := by
    have hlt : 5 * Real.pi / (4 * a ^ ((5 : ℝ) / 2) * mu a) <
        5 * Real.pi / (4 * a ^ ((5 : ℝ) / 2) * (mu a - 1)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    have heq : 5 * Real.pi / (4 * a ^ ((5 : ℝ) / 2) * mu a) = 5 / (4 * a ^ 3) := by
      rw [show a ^ ((5 : ℝ) / 2) = a ^ 2 * Real.sqrt a by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a 2, ← Real.rpow_add hapos]; norm_num]
      unfold mu; have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt hapos.le
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hapos).ne', hapos.ne']; rw [hsq]
    linarith
  have ht2_pos : 0 < Real.pi ^ 2 / (4 * a ^ 2 * (mu a - 1) ^ 2) := by positivity
  have hcbar_ub : 2 * Real.log cbar / a ^ 3 < 1 / (2 * a ^ 3) := by
    have hcb : Real.log cbar < 1 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by unfold cbar; positivity)]
      exact lt_trans (show cbar < 5 / 4 by unfold cbar; nlinarith [pi_lt_315, Real.pi_pos])
        (exp_gt_of_cert 0 (1 / 4) (5 / 4) (1 / 4) (by norm_num) (by norm_num)
          (by unfold taylorExp5; norm_num))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hapos 3]
  have hmu_lt_a2 : mu a < mu (a + 2) := by
    unfold mu; exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hapos.le (by linarith)) Real.pi_pos
  have hlog_step : Real.log (mu a - 1) < Real.log (mu (a + 2)) :=
    Real.log_lt_log (by linarith) (by linarith)
  have h6 : 6 * Real.log (mu (a + 2)) / (a + 2) ^ 3 =
      3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 + 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 := by ring
  by_cases hsign : 2 / a ^ 3 ≤ 3 / (a + 2) ^ 3
  · have hlog_pos : 0 < Real.log (mu (a + 2)) := Real.log_pos (by linarith)
    have hu1 : 2 * Real.log (mu a - 1) / a ^ 3 < 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 := by
      calc 2 * Real.log (mu a - 1) / a ^ 3
          < 2 * Real.log (mu (a + 2)) / a ^ 3 := by gcongr
        _ = (2 / a ^ 3) * Real.log (mu (a + 2)) := by ring
        _ ≤ (3 / (a + 2) ^ 3) * Real.log (mu (a + 2)) :=
          mul_le_mul_of_nonneg_right hsign hlog_pos.le
        _ = 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 := by ring
    have hrat : 9 / (2 * (a + 2) ^ 3) < 9 / (2 * a ^ 3) := by gcongr; linarith
    have h4 : 9 / (2 * a ^ 3) - 5 / (4 * a ^ 3) + 1 / (2 * a ^ 3) < 4 / a ^ 3 := by
      rw [show 9 / (2 * a ^ 3) - 5 / (4 * a ^ 3) + 1 / (2 * a ^ 3) = (15 / 4) / a ^ 3 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  · push Not at hsign
    have ha15 : a < 15 := by
      by_contra ha15; push Not at ha15
      have hd : 3 * a ^ 3 - 2 * (a + 2) ^ 3 =
          (a - 15) ^ 3 + 33 * (a - 15) ^ 2 + 291 * (a - 15) + 299 := by ring
      have hle : 2 / a ^ 3 ≤ 3 / (a + 2) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_nonneg (by linarith : 0 ≤ a - 15) 3, sq_nonneg (a - 15)]
      linarith
    have hmu_ub := log_mu_lt_of_cert (x := a + 2) (q := 9 / 2) 2 (2 / 3) (8 / 3) (by norm_num)
      ha2pos (by linarith) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
    have hdiff_ub : 2 * Real.log (mu a - 1) / a ^ 3 - 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 <
        16 / (3 * a ^ 3) - 8 / (a + 2) ^ 3 := by
      calc 2 * Real.log (mu a - 1) / a ^ 3 - 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3
          < 2 * Real.log (mu (a + 2)) / a ^ 3 - 3 * Real.log (mu (a + 2)) / (a + 2) ^ 3 := by gcongr
        _ = (2 / a ^ 3 - 3 / (a + 2) ^ 3) * Real.log (mu (a + 2)) := by ring
        _ < (2 / a ^ 3 - 3 / (a + 2) ^ 3) * (8 / 3) := mul_lt_mul_of_pos_left hmu_ub (by linarith)
        _ = 16 / (3 * a ^ 3) - 8 / (a + 2) ^ 3 := by ring
    have h7 : 7 / (12 * a ^ 3) < 7 / (2 * (a + 2) ^ 3) := by
      have hd : 6 * a ^ 3 - (a + 2) ^ 3 =
          5 * (a - 3) ^ 3 + 39 * (a - 3) ^ 2 + 87 * (a - 3) + 37 := by ring
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [pow_nonneg (by linarith : 0 ≤ a - 3) 3, sq_nonneg (a - 3)]
    have halg : 9 / (2 * (a + 2) ^ 3) + (16 / (3 * a ^ 3) - 8 / (a + 2) ^ 3) -
        5 / (4 * a ^ 3) + 1 / (2 * a ^ 3) =
        4 / a ^ 3 + (7 / (12 * a ^ 3) - 7 / (2 * (a + 2) ^ 3)) := by
      field_simp [hapos.ne', ha2pos.ne']; ring
    linarith

/-- Strict lower and upper bounds on the second forward difference `Δ² mainTermLogDiv(n - 1)` of
the normalized main-term logarithm for all `n ≥ 2`. -/
theorem mainTerm_log_fwdDiff_two_bounds {n : ℕ} (hn : 2 ≤ n) :
    3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) <
      ((fwdDiff 1)^[2] mainTermLogDiv) (n - 1) ∧
    ((fwdDiff 1)^[2] mainTermLogDiv) (n - 1) <
      3 * Real.pi / (4 * ((n : ℝ) - 1) ^ ((5 : ℝ) / 2)) -
        3 * Real.log (Real.pi * Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        4 / ((n : ℝ) - 1) ^ (3 : ℕ) := by
  rw [fwdDiff_two_nat_apply mainTermLogDiv (by omega)]
  by_cases hn4 : n < 4
  · have hb1 := f_T_bounds_small (k := 1) (by omega) (by omega)
    have hb2 := f_T_bounds_small (k := 2) (by omega) (by omega)
    have hb3 := f_T_bounds_small (k := 3) (by omega) (by omega)
    have hb4 := f_T_bounds_small (k := 4) (by omega) (by omega)
    have hpilo := pi_gt_314; have hpihi := pi_lt_315
    interval_cases n
    · push_cast
      rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
        Real.sqrt_one, mul_one]
      have hlogpi : 1 < Real.log Real.pi :=
        (Real.lt_log_iff_exp_lt Real.pi_pos).mpr (lt_trans Real.exp_one_lt_three Real.pi_gt_three)
      have hpow3 : (9 : ℝ) < (3 : ℝ) ^ ((5 : ℝ) / 2) := by
        have h : (3 : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ ((5 : ℝ) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        norm_num at h; exact h
      have hterm1 : 3 * Real.pi / (4 * (3 : ℝ) ^ ((5 : ℝ) / 2)) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      have hlog_mu3 : Real.log (Real.pi * Real.sqrt 3) < 2 :=
        log_mu_lt_of_cert (x := 3) (q := 2) 2 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      constructor <;> linarith
    · push_cast
      rw [show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num]
      have hpow4 : (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hpow2 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num)]; norm_num
      have hsq2_hi : Real.sqrt 2 < 142 / 100 :=
        sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
      have hlog_mu2 : (7 : ℝ) / 5 < Real.log (Real.pi * Real.sqrt 2) := by
        have hsq2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
        exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_trans
          (exp_lt_of_cert 2 (3 / 5) (442 / 100) (7 / 5) (by norm_num) (by norm_num)
            (by unfold taylorExp5; norm_num)) (by nlinarith))
      have hlog_mu4 : Real.log (Real.pi * Real.sqrt 4) < 2 :=
        log_mu_lt_of_cert (x := 4) (q := 21 / 10) 2 0 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
      rw [hpow4, hpow2]; refine ⟨by linarith, ?_⟩
      have hdiv : (942 / 2272 : ℝ) < 3 * Real.pi / (4 * (4 * Real.sqrt 2)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith
  · push Not at hn4
    rw [f_T_eq_sum_g (by omega), f_T_eq_sum_g (by omega), f_T_eq_sum_g (by omega)]
    set a : ℝ := (n : ℝ) - 1
    have ha3 : 3 ≤ a := by dsimp [a]; linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
    rw [show ((n - 1 : ℕ) : ℝ) = a by dsimp [a]; rw [Nat.cast_sub (by omega), Nat.cast_one],
      show ((n + 1 : ℕ) : ℝ) = a + 2 by dsimp [a]; push_cast; ring,
      show (n : ℝ) + 1 = a + 2 by dsimp [a]; ring, show (n : ℝ) = a + 1 by dsimp [a]; ring,
      show Real.pi * Real.sqrt a = mu a from rfl,
      show Real.pi * Real.sqrt (a + 2) = mu (a + 2) from rfl]
    exact ⟨lt_trans (mainTerm_lower_aux ha3)
        (by linarith [(g1_second_diff_bounds ha3).1, (g2_second_diff_bounds ha3).1,
          (g3_second_diff_bounds ha3).1, (g4_second_diff_bounds ha3).1]),
      lt_trans
        (by linarith [(g1_second_diff_bounds ha3).2, (g2_second_diff_bounds ha3).2,
          (g3_second_diff_bounds ha3).2, (g4_second_diff_bounds ha3).2])
        (mainTerm_upper_aux ha3)⟩

/-! ### Asymptotic upper-bound calculus lemmas -/

/-- Nonpositivity of the `-α Δ²(log(n - 1) / (n - 1))` upper bound for `α ≥ 0` and `n ≥ 4`. -/
theorem lem5_alpha_term_nonpos {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 4 ≤ n) :
    -2 * α * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (3 : ℕ) +
      3 * α / ((n : ℝ) + 1) ^ (3 : ℕ) ≤ 0 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hlog : (3 : ℝ) / 2 < Real.log ((n : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le (exp_lt_of_cert 2 (1 / 2) 5 (3 / 2) (by norm_num) (by norm_num)
      (by unfold taylorExp5; norm_num)) hn5
  rw [show -2 * α * Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (3 : ℕ) +
      3 * α / ((n : ℝ) + 1) ^ (3 : ℕ) =
    α * (3 - 2 * Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) by ring]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hα (by linarith)) (by positivity)

/-- Exponential-to-cubic remainder bound `(5 / (n - 1)) exp(-π √(n - 1) / 12) < 5 / (n - 1)³`
for all `n ≥ 4021`. -/
theorem lem5_exp_term_lt {n : ℕ} (hn : 4021 ≤ n) :
    5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) <
      5 / ((n : ℝ) - 1) ^ (3 : ℕ) := by
  have hsq : (634034 / 10000 : ℝ) < Real.sqrt 4020 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  exact exp_neg_mu_div_lt_pow (k := 2) (x₀ := 4020) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith [show (4021 : ℝ) ≤ n by exact_mod_cast hn])
    (by norm_num) (by
      rw [div_self (by norm_num), one_mul]; unfold mu
      exact exp_gt_of_cert 16 (5989 / 10000) ((4020 : ℝ) ^ 2) (Real.pi * Real.sqrt 4020 / 12)
        (by norm_num) (by nlinarith [pi_gt_3141592]) (by unfold taylorExp5; norm_num))

private lemma upper_main_rational_aux {a c sa sam1 L x : ℝ} (ha : 2 ≤ a) (hc : 0 ≤ c)
    (hsa0 : 0 < sa) (hsam10 : 0 < sam1) (hx : a ≤ x)
    (hsa : sa < Real.sqrt a) (hsam1 : sam1 < Real.sqrt (a - 1))
    (hL : L < Real.log (Real.pi * Real.sqrt (a + 1)))
    (hnum : (3 * (3141593 / 1000000 : ℝ) / 4) *
        ((5 / 2) * (((a + 1) / a) ^ 3 / sa) +
          (35 / 8) * (((a + 1) / (a - 1)) ^ 3 / ((a - 1) * sam1))) +
        c * ((a + 1) / (a - 1)) ^ 3 +
        9 * (3141593 / 1000000 : ℝ) ^ 2 / (32 * a ^ 2) * ((a + 1) / a) ^ 3 < 3 * L) :
    3 * Real.pi / (4 * (x - 1) ^ ((5 : ℝ) / 2)) -
        3 * Real.log (Real.pi * Real.sqrt (x + 1)) / (x + 1) ^ (3 : ℕ) + c / (x - 1) ^ (3 : ℕ) <
      3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) - 9 * Real.pi ^ 2 / (32 * x ^ (5 : ℕ)) := by
  have hxpos : 0 < x := by linarith
  have hx1pos : 0 < x - 1 := by linarith
  have hxp1pos : 0 < x + 1 := by linarith
  suffices hmul :
      (x + 1) ^ 3 * (3 * Real.pi / 4 * (1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2)) +
          c / (x - 1) ^ 3 + 9 * Real.pi ^ 2 / (32 * x ^ 5)) <
        3 * Real.log (Real.pi * Real.sqrt (x + 1)) by
    have hdiv := (div_lt_div_iff_of_pos_right (pow_pos hxp1pos 3)).mpr hmul
    rw [show (x + 1) ^ 3 *
          (3 * Real.pi / 4 * (1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2)) +
            c / (x - 1) ^ 3 + 9 * Real.pi ^ 2 / (32 * x ^ 5)) / (x + 1) ^ 3 =
        3 * Real.pi / (4 * (x - 1) ^ ((5 : ℝ) / 2)) - 3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) +
          c / (x - 1) ^ 3 + 9 * Real.pi ^ 2 / (32 * x ^ 5) by
      field_simp [hxp1pos.ne']] at hdiv
    linarith
  have hdiff := rpow_neg_five_halves_two_term_le (x := x) (by linarith)
  have hrat1 : (x + 1) / x ≤ (a + 1) / a := by rw [div_le_div_iff₀ hxpos (by linarith)]; nlinarith
  have hrat2 : (x + 1) / (x - 1) ≤ (a + 1) / (a - 1) := by
    rw [div_le_div_iff₀ hx1pos (by linarith)]; nlinarith
  have hsqx : sa < Real.sqrt x := lt_of_lt_of_le hsa (Real.sqrt_le_sqrt hx)
  have hsqxm1 : sam1 < Real.sqrt (x - 1) := lt_of_lt_of_le hsam1 (Real.sqrt_le_sqrt (by linarith))
  have ht1a : (x + 1) ^ 3 / x ^ ((7 : ℝ) / 2) ≤ ((a + 1) / a) ^ 3 / sa := by
    rw [show x ^ ((7 : ℝ) / 2) = x ^ 3 * Real.sqrt x by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_add hxpos]; norm_num,
      ← div_div, ← div_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hrat1 3) hsa0 hsqx.le
  have ht1b :
      (x + 1) ^ 3 / (x - 1) ^ ((9 : ℝ) / 2) ≤ ((a + 1) / (a - 1)) ^ 3 / ((a - 1) * sam1) := by
    have hrp : (x - 1) ^ ((9 : ℝ) / 2) = (x - 1) ^ 3 * ((x - 1) * Real.sqrt (x - 1)) := by
      rw [show (x - 1) ^ ((9 : ℝ) / 2) = (x - 1) ^ 4 * Real.sqrt (x - 1) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x - 1) 4, ← Real.rpow_add hx1pos]; norm_num]
      ring
    rw [hrp, ← div_div, ← div_pow]
    have ha1pos : 0 < a - 1 := by linarith
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hrat2 3)
      (by positivity) (by nlinarith)
  have ht2 : (x + 1) ^ 3 * (c / (x - 1) ^ 3) ≤ c * ((a + 1) / (a - 1)) ^ 3 := by
    rw [show (x + 1) ^ 3 * (c / (x - 1) ^ 3) = c * ((x + 1) / (x - 1)) ^ 3 by rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat2 3) hc
  have hpihi := pi_lt_3141593
  have ht3 : (x + 1) ^ 3 * (9 * Real.pi ^ 2 / (32 * x ^ 5)) ≤
      9 * (3141593 / 1000000 : ℝ) ^ 2 / (32 * a ^ 2) * ((a + 1) / a) ^ 3 := by
    rw [show (x + 1) ^ 3 * (9 * Real.pi ^ 2 / (32 * x ^ 5)) =
        (9 * Real.pi ^ 2 / (32 * x ^ 2)) * ((x + 1) / x) ^ 3 by field_simp [hxpos.ne']]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hrat1 3) (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi2 := sq_le_sq' (by linarith [Real.pi_pos]) hpihi.le
    nlinarith [show a ^ 2 ≤ x ^ 2 by nlinarith]
  have hmain :
      (x + 1) ^ 3 * (3 * Real.pi / 4 * (1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2))) ≤
        (3 * (3141593 / 1000000 : ℝ) / 4) *
          ((5 / 2) * (((a + 1) / a) ^ 3 / sa) +
            (35 / 8) * (((a + 1) / (a - 1)) ^ 3 / ((a - 1) * sam1))) := by
    calc (x + 1) ^ 3 * (3 * Real.pi / 4 * (1 / (x - 1) ^ ((5 : ℝ) / 2) - 1 / x ^ ((5 : ℝ) / 2)))
        ≤ (x + 1) ^ 3 * (3 * Real.pi / 4 *
            (5 / (2 * x ^ ((7 : ℝ) / 2)) + 35 / (8 * (x - 1) ^ ((9 : ℝ) / 2)))) := by gcongr
      _ = (3 * Real.pi / 4) *
            ((5 / 2) * ((x + 1) ^ 3 / x ^ ((7 : ℝ) / 2)) +
              (35 / 8) * ((x + 1) ^ 3 / (x - 1) ^ ((9 : ℝ) / 2))) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hlogx : L < Real.log (Real.pi * Real.sqrt (x + 1)) :=
    lt_of_lt_of_le hL (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) Real.pi_pos.le))
  linarith

/-- Main rational-logarithmic inequality for `n ≥ 93`, bounding the upper main-term expression by
`(3π / 4) n^{-5/2} - (9π² / 32) n^{-5}`. -/
theorem lem5_main_rational_bound {n : ℕ} (hn : 93 ≤ n) :
    3 * Real.pi / (4 * ((n : ℝ) - 1) ^ ((5 : ℝ) / 2)) -
        3 * Real.log (Real.pi * Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        9 / ((n : ℝ) - 1) ^ (3 : ℕ) <
      3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        9 * Real.pi ^ 2 / (32 * (n : ℝ) ^ (5 : ℕ)) := by
  have hsq94 : (9695 / 1000 : ℝ) < Real.sqrt (93 + 1) :=
    sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  exact upper_main_rational_aux (a := 93) (c := 9) (sa := 964 / 100) (sam1 := 959 / 100)
    (L := 3415 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hn) (sqrt_gt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_gt_of_sq_lt (by norm_num) (by norm_num))
    ((Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_trans
      (exp_lt_of_cert 4 (585 / 1000) ((3141592 / 1000000) * (9695 / 1000)) (3415 / 1000)
        (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num))
      (by nlinarith [pi_gt_3141592])))
    (by norm_num)

/-! ### Asymptotic lower-bound calculus lemmas -/

/-- Exponential-to-quartic remainder bound `(5 / (n - 1)) exp(-π √(n - 1) / 12) < 10470 / (n - 1)⁴`
for all `n ≥ 4522`. -/
theorem lem6_exp_term_lt_four_five_two_two {n : ℕ} (hn : 4522 ≤ n) :
    5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) <
      10470 / ((n : ℝ) - 1) ^ (4 : ℕ) := by
  have hsq : (6723838 / 100000 : ℝ) < Real.sqrt 4521 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  exact exp_neg_mu_div_lt_pow (k := 3) (x₀ := 4521) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith [show (4522 : ℝ) ≤ n by exact_mod_cast hn])
    (by norm_num) (by
      have he := exp_gt_of_cert 17 (6029 / 10000) ((4521 : ℝ) ^ 3 / 2094) (mu 4521 / 12)
        (by norm_num) (by unfold mu; nlinarith [pi_gt_3141592]) (by unfold taylorExp5; norm_num)
      linarith)

/-- Positivity and domination of `3α / (n - 1)³ - 10470 / (n - 1)⁴` for `α > 0`,
`n ≥ ⌊3490 / α⌋₊ + 2`, and `n ≥ 4522`. -/
theorem lem6_exp_alpha_term_pos {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn1 : ⌊3490 / α⌋₊ + 2 ≤ n) (hn2 : 4522 ≤ n) :
    0 < 3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) - 10470 / ((n : ℝ) - 1) ^ (4 : ℕ) ∧
      3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) - 10470 / ((n : ℝ) - 1) ^ (4 : ℕ) <
        -5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) +
          3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) := by
  have hxpos : 0 < (n : ℝ) - 1 := by linarith [show (4522 : ℝ) ≤ n by exact_mod_cast hn2]
  refine ⟨?_, ?_⟩
  · have hcast : ((⌊3490 / α⌋₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast at hcast
    have hlt : 3490 < ((n : ℝ) - 1) * α :=
      (div_lt_iff₀ hα).mp (lt_of_lt_of_le (Nat.lt_floor_add_one _) (by linarith))
    have hdiv : 10470 / ((n : ℝ) - 1) ^ (4 : ℕ) < 3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ']; nlinarith [pow_pos hxpos 3]
    linarith
  · linarith [lem6_exp_term_lt_four_five_two_two hn2,
      show -5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) =
        -(5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12)) by ring]

/-- Strict inequality `log(π √(n - 1)) < log(n - 1)` for all `n ≥ 11`. -/
theorem lem6_log_mu_lt_log {n : ℕ} (hn : 11 ≤ n) :
    Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) < Real.log ((n : ℝ) - 1) := by
  set x : ℝ := (n : ℝ) - 1
  have hx10 : 10 ≤ x := by dsimp [x]; linarith [show (11 : ℝ) ≤ n by exact_mod_cast hn]
  have hxpos : 0 < x := by linarith
  refine Real.log_lt_log (by positivity) ?_
  have hp2 : Real.pi ^ 2 < x := by linarith [sq_lt_sq' (by linarith [Real.pi_pos]) pi_lt_315]
  have hsq : (Real.pi * Real.sqrt x) ^ 2 < x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hxpos.le]; nlinarith
  nlinarith [Real.pi_pos, Real.sqrt_pos.mpr hxpos]

/-- Sub-fourth-root logarithm bound `log(n - 1) < (n - 1)^{1/4}` for all `n ≥ 5505`. -/
theorem lem6_log_lt_rpow_quarter {n : ℕ} (hn : 5505 ≤ n) :
    Real.log ((n : ℝ) - 1) < ((n : ℝ) - 1) ^ ((1 : ℝ) / 4) := by
  set x : ℝ := (n : ℝ) - 1
  have hx5504 : 5504 ≤ x := by dsimp [x]; linarith [show (5505 : ℝ) ≤ n by exact_mod_cast hn]
  have he4 : Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 5504 := by
    rw [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num]
    exact (exp_lt_of_cert 4 0 5504 4 (by norm_num) (by norm_num)
      (by unfold taylorExp5; norm_num)).le
  have hanti := Real.log_div_self_rpow_antitoneOn (by norm_num) he4 (he4.trans hx5504) hx5504
  have hq_lt := rpow_quarter_gt (q := 86133 / 10000) (x := 5504) (by norm_num) (by norm_num)
  have hlog_lt : Real.log 5504 < 86133 / 10000 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (exp_gt_of_cert 8 (6133 / 10000) 5504
      (86133 / 10000) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num))
  exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp
    (lt_of_le_of_lt hanti ((div_lt_one (by positivity)).mpr (lt_trans hlog_lt hq_lt)))

/-- Nonnegativity and shift inequality for the `α > 0` asymptotic lower-bound main term when
`n ≥ 5505` and `n ≥ ⌈(4(11 + 5α) / (3π))⁴⌉₊`. Note that nonnegativity is sharp (`0 ≤ ...`) at the
integer-fourth-power boundary (e.g. `α = (27π - 44) / 20`, `n = 6561`), while the second inequality
is strict and hence implies the strict logarithmic lower bound in `lem6_log_lower_lt_shift`. -/
theorem lem6_shift_bound {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 5505 ≤ n)
    (hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n) :
    0 ≤ 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) ∧
      3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) <
        3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
          (5 + 2 * α) / ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) := by
  set x : ℝ := (n : ℝ)
  have hx5505 : 5505 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxpos : 0 < x := by linarith
  have hx1pos : 0 < x - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hceil : ((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ) ≤ x :=
      (Nat.le_ceil _).trans (by dsimp [x]; exact_mod_cast hn3)
    have hr := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    have hle : (11 + 5 * α) / x ^ ((11 : ℝ) / 4) ≤ 3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) := by
      rw [show x ^ ((11 : ℝ) / 4) = x ^ ((5 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) by
          rw [← Real.rpow_add hxpos]; norm_num,
        div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hr; nlinarith [Real.rpow_pos_of_pos hxpos ((5 : ℝ) / 2)]
    linarith
  · have hrat_lt2 : (x / (x - 1)) ^ ((11 : ℝ) / 4) < 2 :=
      lt_of_le_of_lt (rpow_le_cube_of_one_le (q := 5 / 4) (by rw [one_le_div hx1pos]; linarith)
        (by rw [div_le_div_iff₀ hx1pos (by norm_num)]; linarith) (by norm_num)) (by norm_num)
    have hsub_gt : (1 + α) / x ^ ((11 : ℝ) / 4) <
        (11 + 5 * α) / x ^ ((11 : ℝ) / 4) - (5 + 2 * α) / (x - 1) ^ ((11 : ℝ) / 4) := by
      rw [show (5 + 2 * α) / (x - 1) ^ ((11 : ℝ) / 4) =
          (5 + 2 * α) * (x / (x - 1)) ^ ((11 : ℝ) / 4) / x ^ ((11 : ℝ) / 4) by
        rw [Real.div_rpow hxpos.le hx1pos.le]
        field_simp [(Real.rpow_pos_of_pos hxpos _).ne', (Real.rpow_pos_of_pos hx1pos _).ne']]
      have hdiv : (5 + 2 * α) * (x / (x - 1)) ^ ((11 : ℝ) / 4) / x ^ ((11 : ℝ) / 4) <
          (10 + 4 * α) / x ^ ((11 : ℝ) / 4) := by gcongr; nlinarith
      linarith [show (11 + 5 * α) / x ^ ((11 : ℝ) / 4) - (10 + 4 * α) / x ^ ((11 : ℝ) / 4) =
        (1 + α) / x ^ ((11 : ℝ) / 4) by ring]
    have hx34 : 15 * Real.pi / 8 < x ^ ((3 : ℝ) / 4) := by
      linarith [pi_lt_315, rpow_three_quarters_gt (q := 100) (by norm_num) hxpos.le
        (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hx5505 3))]
    have h1 : 3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) - 3 * Real.pi / (4 * (x + 1) ^ ((5 : ℝ) / 2)) ≤
        (15 * Real.pi / 8) / x ^ ((7 : ℝ) / 2) := by
      have h := mul_le_mul_of_nonneg_left (rpow_neg_five_halves_unit_step_le hxpos)
        (by positivity : 0 ≤ 3 * Real.pi / 4)
      linarith [show (3 * Real.pi / 4) * (1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2)) =
          3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) -
            3 * Real.pi / (4 * (x + 1) ^ ((5 : ℝ) / 2)) by ring,
        show (3 * Real.pi / 4) * (5 / (2 * x ^ ((7 : ℝ) / 2))) =
          (15 * Real.pi / 8) / x ^ ((7 : ℝ) / 2) by ring]
    have h2 : (15 * Real.pi / 8) / x ^ ((7 : ℝ) / 2) < 1 / x ^ ((11 : ℝ) / 4) := by
      rw [show x ^ ((7 : ℝ) / 2) = x ^ ((11 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) by
          rw [← Real.rpow_add hxpos]; norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.rpow_pos_of_pos hxpos ((11 : ℝ) / 4)]
    have h3 : 1 / x ^ ((11 : ℝ) / 4) < (1 + α) / x ^ ((11 : ℝ) / 4) := by gcongr; linarith
    linarith

/-- Strict logarithmic lower-bound corollary of `lem6_shift_bound` for all `α > 0`, `n ≥ 5505`,
and `n ≥ ⌈(4(11 + 5α) / (3π))⁴⌉₊`. -/
theorem lem6_log_lower_lt_shift {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 5505 ≤ n)
    (hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n) :
    Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) <
      3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        (5 + 2 * α) / ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) := by
  obtain ⟨hnn, hlt⟩ := lem6_shift_bound hα hn hn3
  exact lt_of_le_of_lt (by linarith [Real.log_le_sub_one_of_pos (by linarith :
    0 < 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
      (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4))]) hlt

/-- Strict positivity and shift-remainder bound for the `α = 0` lower bound for all `n ≥ 476`. -/
theorem thm_alpha_zero_lower_bound {n : ℕ} (hn : 476 ≤ n) :
    0 < 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4) ∧
      3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4) <
        3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
          5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) -
          10470 / ((n : ℝ) - 1) ^ (4 : ℕ) := by
  set x : ℝ := (n : ℝ)
  have hx476 : 476 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxpos : 0 < x := by linarith
  have hx1 : 475 ≤ x - 1 := by linarith
  have hx1pos : 0 < x - 1 := by linarith
  constructor
  · have hp4 : (44 / (3 * Real.pi)) ^ (4 : ℕ) < (44 / (3 * (31415 / 10000 : ℝ))) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (by have := pi_gt_31415; gcongr) (by positivity) (by norm_num)
    have h44 : 44 / (3 * Real.pi) < x ^ ((1 : ℝ) / 4) := rpow_quarter_gt (by positivity)
      (by linarith [show (44 / (3 * (31415 / 10000 : ℝ))) ^ (4 : ℕ) < 476 by norm_num])
    have hlt : 11 / x ^ ((11 : ℝ) / 4) < 3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) := by
      rw [show x ^ ((11 : ℝ) / 4) = x ^ ((5 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) by
          rw [← Real.rpow_add hxpos]; norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at h44; nlinarith [Real.rpow_pos_of_pos hxpos ((5 : ℝ) / 2)]
    linarith
  · suffices hmul : x ^ ((11 : ℝ) / 4) *
        (3 * Real.pi / 4 * (1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2)) +
          (5 * Real.log (mu (x - 1)) + 10470 / (x - 1)) / (x - 1) ^ 3) < 11 by
      have hdiv := (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hxpos ((11 : ℝ) / 4))).mpr
        hmul
      rw [show x ^ ((11 : ℝ) / 4) *
            (3 * Real.pi / 4 * (1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2)) +
              (5 * Real.log (mu (x - 1)) + 10470 / (x - 1)) / (x - 1) ^ 3) / x ^ ((11 : ℝ) / 4) =
          3 * Real.pi / (4 * x ^ ((5 : ℝ) / 2)) - 3 * Real.pi / (4 * (x + 1) ^ ((5 : ℝ) / 2)) +
            5 * Real.log (Real.pi * Real.sqrt (x - 1)) / (x - 1) ^ 3 + 10470 / (x - 1) ^ 4 by
        unfold mu
        field_simp [(Real.rpow_pos_of_pos hxpos ((11 : ℝ) / 4)).ne', hx1pos.ne']; ring] at hdiv
      linarith
    have hrat := rpow_le_cube_of_one_le (y := x / (x - 1)) (q := 476 / 475) (p := 11 / 4)
      (by rw [one_le_div hx1pos]; linarith)
      (by rw [div_le_div_iff₀ hx1pos (by norm_num)]; linarith) (by norm_num)
    have hx34 := rpow_three_quarters_gt (q := 100) (by norm_num) hxpos.le
      (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hx476 3))
    have ht1 : x ^ ((11 : ℝ) / 4) *
          (3 * Real.pi / 4 * (1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2))) <
        (15 * (315 / 100 : ℝ) / 8) / 100 := by
      have hstep := rpow_neg_five_halves_unit_step_le hxpos
      calc x ^ ((11 : ℝ) / 4) *
            (3 * Real.pi / 4 * (1 / x ^ ((5 : ℝ) / 2) - 1 / (x + 1) ^ ((5 : ℝ) / 2)))
          ≤ x ^ ((11 : ℝ) / 4) * (3 * Real.pi / 4 * (5 / (2 * x ^ ((7 : ℝ) / 2)))) := by gcongr
        _ = (15 * Real.pi / 8) / x ^ ((3 : ℝ) / 4) := by
            rw [show x ^ ((7 : ℝ) / 2) = x ^ ((11 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) by
              rw [← Real.rpow_add hxpos]; norm_num]
            field_simp [(Real.rpow_pos_of_pos hxpos ((11 : ℝ) / 4)).ne',
              (Real.rpow_pos_of_pos hxpos ((3 : ℝ) / 4)).ne']; ring
        _ < _ := div_lt_div₀ (by linarith [pi_lt_315]) hx34.le (by positivity) (by norm_num)
    have h475_q0 := rpow_quarter_gt (q := 23 / 5) (x := 475) (by norm_num) (by norm_num)
    have hlog_anti : Real.log (mu (x - 1)) / (x - 1) ^ ((1 : ℝ) / 4) ≤
        Real.log (mu 475) / (475 : ℝ) ^ ((1 : ℝ) / 4) := by
      have hid : ∀ t : ℝ, 0 < t → Real.log (mu t) / t ^ ((1 : ℝ) / 4) =
          Real.log Real.pi / t ^ ((1 : ℝ) / 4) + (1 / 2) * (Real.log t / t ^ ((1 : ℝ) / 4)) :=
        fun t ht ↦ by
          unfold mu; rw [Real.log_mul Real.pi_pos.ne' (Real.sqrt_pos.mpr ht).ne',
            Real.log_sqrt ht.le]; ring
      rw [hid (x - 1) hx1pos, hid 475 (by norm_num)]
      have hlpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
      have h1 : Real.log Real.pi / (x - 1) ^ ((1 : ℝ) / 4) ≤
          Real.log Real.pi / (475 : ℝ) ^ ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_left hlpi.le (by positivity)
          (Real.rpow_le_rpow (by norm_num) hx1 (by norm_num))
      have he4 : Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 475 := by
        rw [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num]
        exact (exp_lt_of_cert 4 0 475 4 (by norm_num) (by norm_num)
          (by unfold taylorExp5; norm_num)).le
      linarith [Real.log_div_self_rpow_antitoneOn (by norm_num) he4 (he4.trans hx1) hx1]
    have hlog475 := log_mu_lt_of_cert (x := 475) (q := 22) 4 (3 / 10) (43 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num)
    have ht23 : x ^ ((11 : ℝ) / 4) * ((5 * Real.log (mu (x - 1)) + 10470 / (x - 1)) / (x - 1) ^ 3) <
        (476 / 475 : ℝ) ^ 3 * ((5 * (43 / 10) + 10470 / 475) / (23 / 5)) := by
      rw [show x ^ ((11 : ℝ) / 4) * ((5 * Real.log (mu (x - 1)) + 10470 / (x - 1)) / (x - 1) ^ 3) =
          (x / (x - 1)) ^ ((11 : ℝ) / 4) *
            (5 * (Real.log (mu (x - 1)) / (x - 1) ^ ((1 : ℝ) / 4)) +
              (10470 / (x - 1)) / (x - 1) ^ ((1 : ℝ) / 4)) by
        rw [show (x - 1) ^ (3 : ℕ) = (x - 1) ^ ((11 : ℝ) / 4) * (x - 1) ^ ((1 : ℝ) / 4) by
            rw [← Real.rpow_add hx1pos]; norm_num, Real.div_rpow hxpos.le hx1pos.le]
        field_simp [(Real.rpow_pos_of_pos hx1pos ((11 : ℝ) / 4)).ne',
          (Real.rpow_pos_of_pos hx1pos ((1 : ℝ) / 4)).ne']]
      have hd2 : (10470 / (x - 1)) / (x - 1) ^ ((1 : ℝ) / 4) ≤
          (10470 / 475) / (475 : ℝ) ^ ((1 : ℝ) / 4) :=
        div_le_div₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx1)
          (by positivity) (Real.rpow_le_rpow (by norm_num) hx1 (by norm_num))
      have hd_475 : 5 * (Real.log (mu 475) / (475 : ℝ) ^ ((1 : ℝ) / 4)) +
            (10470 / 475) / (475 : ℝ) ^ ((1 : ℝ) / 4) <
          (5 * (43 / 10) + 10470 / 475) / (23 / 5) := by
        rw [show 5 * (Real.log (mu 475) / (475 : ℝ) ^ ((1 : ℝ) / 4)) +
            (10470 / 475) / (475 : ℝ) ^ ((1 : ℝ) / 4) =
          (5 * Real.log (mu 475) + 10470 / 475) / (475 : ℝ) ^ ((1 : ℝ) / 4) by ring]
        exact div_lt_div₀ (by linarith) h475_q0.le (by norm_num) (by positivity)
      have hlpos : 0 < Real.log (mu (x - 1)) / (x - 1) ^ ((1 : ℝ) / 4) := div_pos
        (Real.log_pos (by
          have hsq : (21 : ℝ) < Real.sqrt (x - 1) := sqrt_gt_of_sq_lt (by norm_num) (by linarith)
          unfold mu; nlinarith [Real.pi_gt_three]))
        (by positivity)
      exact lt_of_le_of_lt (mul_le_mul hrat (by linarith) (by positivity) (by norm_num))
        (mul_lt_mul_of_pos_left hd_475 (by norm_num))
    linarith

/-! ### Sharpened tail bounds for Corollaries 1.3 and 1.4 -/

private lemma log_mu_div_sqrt_anti {a x : ℝ} (ha : 8 ≤ a) (hx : a ≤ x) :
    Real.log (mu x) / Real.sqrt x ≤ Real.log (mu a) / Real.sqrt a := by
  have hapos : 0 < a := by linarith
  have hxpos : 0 < x := by linarith
  have hid : ∀ t : ℝ, 0 < t → Real.log (mu t) / Real.sqrt t =
      Real.log Real.pi / Real.sqrt t + (1 / 2 : ℝ) * (Real.log t / Real.sqrt t) := fun t ht ↦ by
    unfold mu; rw [Real.log_mul Real.pi_pos.ne' (Real.sqrt_pos.mpr ht).ne', Real.log_sqrt ht.le]
    ring
  rw [hid x hxpos, hid a hapos]
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have h1 := div_le_div_of_nonneg_left hlogpi.le (Real.sqrt_pos.mpr hapos) (Real.sqrt_le_sqrt hx)
  have he2 : Real.exp 2 ≤ a := le_trans exp_two_lt_eight.le ha
  linarith [Real.log_div_sqrt_antitoneOn he2 (le_trans he2 hx) hx]

private lemma cor2_tail_aux {a c d sa q u x : ℝ} (ha : 8 ≤ a) (hx : a ≤ x)
    (hsa0 : 0 < sa) (hsa : sa < Real.sqrt a) (hulog : Real.log (mu a) < u)
    (hc0 : 0 ≤ c) (hcd : ∀ t : ℝ, a ≤ t → 0 ≤ c + (d * Real.log t - 3 / 2 * d))
    (hd_anti : d * (Real.log x - 3 / 2) / Real.sqrt x ≤ d * (Real.log a - 3 / 2) / Real.sqrt a)
    (hdua : d * (Real.log a - 3 / 2) ≤ q)
    (hnum : ((a + 2) / a) ^ (3 : ℕ) * ((5 * u + q + c) / sa) < 3 * Real.pi / 4) :
    0 < 3 * Real.pi / (4 * (x + 2) ^ ((5 : ℝ) / 2)) -
        (5 * Real.log (mu x) + (d * Real.log x - 3 / 2 * d) + c) / x ^ (3 : ℕ) := by
  have hapos : 0 < a := by linarith
  have hxpos : 0 < x := by linarith
  have hxp2 : 0 < (x + 2) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  suffices hdom :
      (x + 2) ^ ((5 : ℝ) / 2) *
        (5 * Real.log (mu x) + (d * Real.log x - 3 / 2 * d) + c) / x ^ (3 : ℕ) < 3 * Real.pi / 4 by
    have hdiv := (div_lt_div_iff_of_pos_right hxp2).mpr hdom
    rw [show (x + 2) ^ ((5 : ℝ) / 2) *
          (5 * Real.log (mu x) + (d * Real.log x - 3 / 2 * d) + c) / x ^ (3 : ℕ) /
          (x + 2) ^ ((5 : ℝ) / 2) =
        (5 * Real.log (mu x) + (d * Real.log x - 3 / 2 * d) + c) / x ^ (3 : ℕ) by
      field_simp [hxp2.ne'],
      show (3 * Real.pi / 4) / (x + 2) ^ ((5 : ℝ) / 2) =
        3 * Real.pi / (4 * (x + 2) ^ ((5 : ℝ) / 2)) by ring] at hdiv
    linarith
  have hrat : ((x + 2) / x) ^ ((5 : ℝ) / 2) ≤ ((a + 2) / a) ^ (3 : ℕ) :=
    rpow_le_cube_of_one_le (by rw [one_le_div hxpos]; linarith)
      (by rw [div_le_div_iff₀ hxpos hapos]; nlinarith) (by norm_num)
  have hrew :
      (x + 2) ^ ((5 : ℝ) / 2) *
        (5 * Real.log (mu x) + (d * Real.log x - 3 / 2 * d) + c) / x ^ (3 : ℕ) =
      ((x + 2) / x) ^ ((5 : ℝ) / 2) *
        (5 * (Real.log (mu x) / Real.sqrt x) + d * (Real.log x - 3 / 2) / Real.sqrt x +
          c / Real.sqrt x) := by
    rw [show x ^ (3 : ℕ) = x ^ ((5 : ℝ) / 2) * Real.sqrt x by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; norm_num,
      Real.div_rpow (by linarith) hxpos.le]
    field_simp [(Real.rpow_pos_of_pos hxpos ((5 : ℝ) / 2)).ne', (Real.sqrt_pos.mpr hxpos).ne']
  rw [hrew]
  have hc_ge : 0 ≤ c + d * (Real.log a - 3 / 2) := by
    linarith [hcd a (le_refl a), show d * (Real.log a - 3 / 2) = d * Real.log a - 3 / 2 * d by ring]
  have hmu_a := log_mu_div_sqrt_anti ha hx
  have hc_step : (d * (Real.log x - 3 / 2) + c) / Real.sqrt x ≤ (q + c) / Real.sqrt a := by
    have hc1 : c / Real.sqrt x ≤ c / Real.sqrt a :=
      div_le_div_of_nonneg_left hc0 (Real.sqrt_pos.mpr hapos) (Real.sqrt_le_sqrt hx)
    have hd1 : d * (Real.log a - 3 / 2) / Real.sqrt a ≤ q / Real.sqrt a :=
      div_le_div_of_nonneg_right hdua (Real.sqrt_nonneg a)
    rw [add_div, add_div]; linarith
  have hsum_le :
      5 * (Real.log (mu x) / Real.sqrt x) + d * (Real.log x - 3 / 2) / Real.sqrt x +
        c / Real.sqrt x < (5 * u + q + c) / sa := by
    rw [show 5 * (Real.log (mu x) / Real.sqrt x) + d * (Real.log x - 3 / 2) / Real.sqrt x +
        c / Real.sqrt x =
      5 * (Real.log (mu x) / Real.sqrt x) + (d * (Real.log x - 3 / 2) + c) / Real.sqrt x by ring]
    have h1 : 5 * (Real.log (mu x) / Real.sqrt x) + (d * (Real.log x - 3 / 2) + c) / Real.sqrt x ≤
        (5 * Real.log (mu a) + q + c) / Real.sqrt a := by
      rw [show (5 * Real.log (mu a) + q + c) / Real.sqrt a =
        5 * (Real.log (mu a) / Real.sqrt a) + (q + c) / Real.sqrt a by ring]
      linarith
    have hlog_a : 0 < Real.log (mu a) := Real.log_pos (by
      have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      unfold mu; nlinarith [Real.pi_gt_three])
    exact lt_of_le_of_lt h1 (div_lt_div₀ (by linarith) hsa.le (by linarith) hsa0)
  have hpos_sum :
      0 ≤ 5 * (Real.log (mu x) / Real.sqrt x) + d * (Real.log x - 3 / 2) / Real.sqrt x +
        c / Real.sqrt x := by
    rw [show 5 * (Real.log (mu x) / Real.sqrt x) + d * (Real.log x - 3 / 2) / Real.sqrt x +
        c / Real.sqrt x =
      (5 * Real.log (mu x) + (c + (d * Real.log x - 3 / 2 * d))) / Real.sqrt x by ring]
    refine div_nonneg ?_ (Real.sqrt_nonneg x)
    have hlog_x : 0 < Real.log (mu x) := Real.log_pos (by
      have hsq : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      unfold mu; nlinarith [Real.pi_gt_three])
    linarith [hcd x hx]
  exact lt_of_le_of_lt (mul_le_mul hrat hsum_le.le hpos_sum (by positivity)) hnum

/-- Sharpened `α = 0` asymptotic tail positivity for all `n ≥ 255` under the circle-method bound
`65 / (n - 1) · exp(-π √(n - 1) / 4)`. -/
theorem cor2_alpha_zero_tail {n : ℕ} (hn : 255 ≤ n) :
    0 < 3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) -
        65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4) := by
  set x : ℝ := (n : ℝ) - 1
  have hx254 : 254 ≤ x := by dsimp [x]; linarith [show (255 : ℝ) ≤ n by exact_mod_cast hn]
  have hsq254_lo : (1593 / 100 : ℝ) < Real.sqrt 254 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hexp : 65 / x * Real.exp (-(Real.pi * Real.sqrt x) / 4) < (78 / 5) / x ^ (3 : ℕ) :=
    exp_neg_mu_div_lt_pow (k := 2) (x₀ := 254) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx254 (by norm_num) (by
        have he := exp_gt_of_cert 12 (51 / 100) 270000 (mu 254 / 4) (by norm_num)
          (by unfold mu; nlinarith [pi_gt_3141592]) (by unfold taylorExp5; norm_num)
        linarith)
  have hmain := cor2_tail_aux (a := 254) (c := 78 / 5) (d := 0) (sa := 1593 / 100) (q := 0)
    (u := 392 / 100) (x := x) (by norm_num) hx254 (by norm_num) hsq254_lo
    (log_mu_lt_of_cert (q := 1594 / 100) 3 (92 / 100) (392 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num))
    (by norm_num) (fun _ _ ↦ by norm_num) (by simp) (by norm_num)
    (by linarith [pi_gt_3141592])
  rw [show (n : ℝ) + 1 = x + 2 by dsimp [x]; ring]
  have hsp : (5 * Real.log (mu x) + (0 * Real.log x - 3 / 2 * 0) + 78 / 5) / x ^ (3 : ℕ) =
      5 * Real.log (Real.pi * Real.sqrt x) / x ^ (3 : ℕ) + (78 / 5) / x ^ (3 : ℕ) := by
    unfold mu; ring
  linarith

/-- Sharpened `α = 1` asymptotic tail positivity for all `n ≥ 281` under the circle-method bound
`65 / (n - 1) · exp(-π √(n - 1) / 4)`. -/
theorem cor2_alpha_one_tail {n : ℕ} (hn : 281 ≤ n) :
    0 < 3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) -
        2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) + 3 / ((n : ℝ) - 1) ^ (3 : ℕ) -
        65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4) := by
  set x : ℝ := (n : ℝ) - 1
  have hx280 : 280 ≤ x := by dsimp [x]; linarith [show (281 : ℝ) ≤ n by exact_mod_cast hn]
  have hxpos : 0 < x := by linarith
  have hsq280_lo : (16733 / 1000 : ℝ) < Real.sqrt 280 :=
    sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hexp : 65 / x * Real.exp (-(Real.pi * Real.sqrt x) / 4) < (403 / 40) / x ^ (3 : ℕ) :=
    exp_neg_mu_div_lt_pow (k := 2) (x₀ := 280) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hx280 (by norm_num) (by
        have he := exp_gt_of_cert 13 (141 / 1000) 508000 (mu 280 / 4) (by norm_num)
          (by unfold mu; nlinarith [pi_gt_3141592]) (by unfold taylorExp5; norm_num)
        linarith)
  have h2log_anti :
      2 * (Real.log x - 3 / 2) / Real.sqrt x ≤ 2 * (Real.log 280 - 3 / 2) / Real.sqrt 280 := by
    set e32 : ℝ := Real.exp (3 / 2)
    have he32_pos : 0 < e32 := Real.exp_pos _
    have he32_lt : e32 < 5 := exp_lt_of_cert 2 (1 / 2) 5 (3 / 2) (by norm_num) (by norm_num)
      (by unfold taylorExp5; norm_num)
    have hsc : ∀ t : ℝ, 0 < t → 2 * (Real.log t - 3 / 2) / Real.sqrt t =
        (2 / Real.sqrt e32) * (Real.log (t / e32) / Real.sqrt (t / e32)) := fun t ht ↦ by
      rw [Real.log_div ht.ne' he32_pos.ne', Real.sqrt_div ht.le,
        show Real.log e32 = 3 / 2 from Real.log_exp (3 / 2)]
      field_simp [(Real.sqrt_pos.mpr he32_pos).ne', (Real.sqrt_pos.mpr ht).ne']
    rw [hsc x hxpos, hsc 280 (by norm_num)]
    have hy0 : Real.exp 2 ≤ 280 / e32 :=
      exp_two_lt_eight.le.trans (by rw [le_div_iff₀ he32_pos]; linarith)
    have hy : 280 / e32 ≤ x / e32 := div_le_div_of_nonneg_right hx280 he32_pos.le
    exact mul_le_mul_of_nonneg_left (Real.log_div_sqrt_antitoneOn hy0 (hy0.trans hy) hy)
      (by positivity)
  have hlog280 : Real.log 280 < 564 / 100 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (exp_gt_of_cert 5 (64 / 100) 280 (564 / 100)
      (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num))
  have hmain := cor2_tail_aux (a := 280) (c := 403 / 40) (d := 2) (sa := 16733 / 1000)
    (q := 2 * (564 / 100 - 3 / 2)) (u := 3965 / 1000) (x := x) (by norm_num) hx280 (by norm_num)
    hsq280_lo (log_mu_lt_of_cert (q := 16734 / 1000) 3 (965 / 1000) (3965 / 1000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold taylorExp5; norm_num))
    (by norm_num) (fun t ht ↦ by
      have hlt : 2 < Real.log t :=
        (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le exp_two_lt_eight (by linarith))
      linarith) h2log_anti (by linarith) (by linarith [pi_gt_3141592])
  rw [show (n : ℝ) + 1 = x + 2 by dsimp [x]; ring]
  have hsp : (5 * Real.log (mu x) + (2 * Real.log x - 3 / 2 * 2) + 403 / 40) / x ^ (3 : ℕ) =
      5 * Real.log (Real.pi * Real.sqrt x) / x ^ (3 : ℕ) + 2 * Real.log x / x ^ (3 : ℕ) -
        3 / x ^ (3 : ℕ) + (403 / 40) / x ^ (3 : ℕ) := by unfold mu; ring
  linarith

/-- Sharpened ratio-inequality asymptotic tail bound for all `n ≥ 305` under the circle-method
bound `65 / (n - 1) · exp(-π √(n - 1) / 4)`. -/
theorem cor3_tail {n : ℕ} (hn : 305 ≤ n) :
    3 * Real.pi / (4 * ((n : ℝ) - 1) ^ ((5 : ℝ) / 2)) -
        3 * Real.log (Real.pi * Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (3 : ℕ) +
        4 / ((n : ℝ) - 1) ^ (3 : ℕ) +
        65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsq304 : (17435 / 1000 : ℝ) < Real.sqrt 304 := sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hexp_lt : 65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4) <
      7 / ((n : ℝ) - 1) ^ (3 : ℕ) :=
    exp_neg_mu_div_lt_pow (k := 2) (x₀ := 304) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith [show (305 : ℝ) ≤ n by exact_mod_cast hn]) (by norm_num) (by
        have he := exp_gt_of_cert 13 (68 / 100) ((65 / 7) * (304 : ℝ) ^ 2) (mu 304 / 4)
          (by norm_num) (by unfold mu; nlinarith [pi_gt_3141592]) (by unfold taylorExp5; norm_num)
        linarith)
  have hsq306 : (1749 / 100 : ℝ) < Real.sqrt (305 + 1) :=
    sqrt_gt_of_sq_lt (by norm_num) (by norm_num)
  have hrat_lt := upper_main_rational_aux (a := 305) (c := 11) (sa := 1746 / 100)
    (sam1 := 1743 / 100) (L := 4) (x := (n : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by exact_mod_cast hn) (sqrt_gt_of_sq_lt (by norm_num) (by norm_num))
    (sqrt_gt_of_sq_lt (by norm_num) (by norm_num)) ((Real.lt_log_iff_exp_lt (by positivity)).mpr
      (lt_trans (exp_lt_of_cert 4 0 ((3141592 / 1000000) * (1749 / 100)) 4 (by norm_num)
        (by norm_num) (by unfold taylorExp5; norm_num)) (by nlinarith [pi_gt_3141592])))
    (by norm_num)
  have hquad := log_one_add_gt_sub_sq_div_two
    (show 0 < 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) by positivity)
  have hsq_eq : (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) ^ 2 / 2 =
      9 * Real.pi ^ 2 / (32 * (n : ℝ) ^ (5 : ℕ)) := by
    have hr5 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]; norm_num
    rw [div_pow, mul_pow, mul_pow, hr5]; ring
  rw [hsq_eq] at hquad
  linarith [show 4 / ((n : ℝ) - 1) ^ 3 + 7 / ((n : ℝ) - 1) ^ 3 = 11 / ((n : ℝ) - 1) ^ 3 by ring]

end Papers.arxiv_2201_07836
