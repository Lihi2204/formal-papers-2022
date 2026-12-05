module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14344.Means

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Intersection and Sharp Power-Mean Bounds for Rado Means

Formalizes Section 2.3 (Theorems 1–2 and corollaries) of S. M. Sitnik's paper
`arXiv:2203.14344v1`: the exact intersection of the power mean scale $M_\alpha$ and Tibor Rado's
mean scale $R_\beta$, sharp two-sided power-mean bounds for $R_\alpha$ across all five parameter
intervals, completeness/sharpness of every exponent, and the classical corollaries for the
logarithmic mean, identric mean, and Lagrange's mean value theorem for $\ln$. All proofs rely only
on standard Lean axioms.

## Source correspondence (`arxivKB.tex`, Section 2.3,
lines 225–330)

* Theorem 1 (lines 230–235): `rado_intersection_counterexample`, `powerMean_eq_radoMean_iff`.
* Theorem 2 (, lines 252–276): `radoMean_bounds_*`, `identricMean_bounds`,
  `radoMean_top_eq_powerMean_top`, `powerMean_le_radoMean_iff`, `radoMean_le_powerMean_iff`.
* Logarithmic & identric corollaries (, , lines 280–308):
  `logarithmicMean_bounds_*`, `identricMean_bounds_*`,
  `identricMean_source_formula_counterexample`.
* Lagrange MVT refinement for $\ln$ (lines 310–328): `lagrange_mvt_log_eq_logarithmicMean`.

## Formalization notes

* Theorem 1 (lines 232–233) writes $M_{1/2} = R_{1/2}$; the true identity is $M_{1/2} = R_{-1/2}$
  (counterexample at $(1, 4)$ in `rado_intersection_counterexample`).
* Lines 296–297 write $M_{2/3}(x, y) = \bigl((x^{2/3} + y^{2/3})/2\bigr)^{2/3}$; the outer
  exponent of $M_{2/3}$ is $3/2$, not $2/3$ (counterexample at $(1/64, 1/8)$ in
  `identricMean_source_formula_counterexample`).
-/

public section

open Filter Real Set MeasureTheory PaperLib
open scoped Topology Interval

namespace Papers.arxiv_2203_14344

/-! ### 1. Critical Exponents, Strict Internality, and Continuity in Order -/
section ExponentsAndBasic
/-- The boundary critical exponent $p_2(\alpha) = \frac{\alpha \ln 2}{\ln(1 + \alpha)}$ for
$\alpha > -1$, $\alpha \neq 0$, extended continuously by $\ln 2$ at $\alpha = 0$. -/
noncomputable def radoCritExp (α : ℝ) : ℝ :=
  if α = 0 then Real.log 2 else α * Real.log 2 / Real.log (1 + α)
theorem radoCritExp_def (α : ℝ) :
    radoCritExp α = if α = 0 then Real.log 2 else α * Real.log 2 / Real.log (1 + α) := by rfl
@[simp] theorem radoCritExp_zero : radoCritExp 0 = Real.log 2 := by rw [radoCritExp_def]; simp
theorem radoCritExp_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    radoCritExp α = α * Real.log 2 / Real.log (1 + α) := by
  rw [radoCritExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
theorem radoCritExp_neg_half : radoCritExp (-1 / 2) = 1 / 2 := by
  rw [radoCritExp_of_ne_zero (by norm_num), show (1 : ℝ) + -1 / 2 = (2 : ℝ)⁻¹ by norm_num,
    Real.log_inv]; field_simp [(Real.log_pos one_lt_two).ne']
theorem radoCritExp_one : radoCritExp 1 = 1 := by
  rw [radoCritExp_of_ne_zero one_ne_zero]; norm_num [(Real.log_pos one_lt_two).ne']
theorem radoCritExp_pos {α : ℝ} (hα : -1 < α) : 0 < radoCritExp α := by
  have hlog2 := Real.log_pos one_lt_two
  rcases lt_trichotomy α 0 with h | rfl | h
  · rw [radoCritExp_of_ne_zero h.ne]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h hlog2)
      (Real.log_neg (by linarith) (by linarith))
  · rw [radoCritExp_zero]; exact hlog2
  · rw [radoCritExp_of_ne_zero h.ne']
    exact div_pos (mul_pos h hlog2) (Real.log_pos (by linarith))

/-- Sharp lower power-mean exponent for $R_\alpha$ across all $\alpha \in \mathbb{R}$. -/
noncomputable def radoLowerExp (α : ℝ) : ℝ :=
  if α ≤ -2 then (α + 2) / 3 else if α ≤ -1 then 0
  else if α ≤ -1 / 2 then radoCritExp α else if α < 1 then (α + 2) / 3 else radoCritExp α
theorem radoLowerExp_def (α : ℝ) :
    radoLowerExp α = if α ≤ -2 then (α + 2) / 3 else if α ≤ -1 then 0
      else if α ≤ -1 / 2 then radoCritExp α else if α < 1 then (α + 2) / 3 else radoCritExp α :=
  by rfl
/-- Sharp upper power-mean exponent for $R_\alpha$ across all $\alpha \in \mathbb{R}$. -/
noncomputable def radoUpperExp (α : ℝ) : ℝ :=
  if α ≤ -2 then 0 else if α ≤ -1 / 2 then (α + 2) / 3
  else if α < 1 then radoCritExp α else (α + 2) / 3
theorem radoUpperExp_def (α : ℝ) :
    radoUpperExp α = if α ≤ -2 then 0 else if α ≤ -1 / 2 then (α + 2) / 3
      else if α < 1 then radoCritExp α else (α + 2) / 3 := by rfl
theorem tendsto_radoCritExp_zero : Tendsto radoCritExp (𝓝 0) (𝓝 (Real.log 2)) := by
  have hlog : HasDerivAt (fun α : ℝ ↦ Real.log (1 + α)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hslope : Tendsto (fun α : ℝ ↦ Real.log (1 + α) / α) (𝓝[≠] 0) (𝓝 1) :=
    hlog.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun α ↦ by
      dsimp only; rw [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div])
  have hpunc : Tendsto radoCritExp (𝓝[≠] 0) (𝓝 (radoCritExp 0)) := by
    rw [radoCritExp_zero]
    have hdiv := (tendsto_const_nhds (x := Real.log 2)).div hslope one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    dsimp only [Pi.div_apply]
    rw [radoCritExp_of_ne_zero (Set.mem_compl_singleton_iff.mp hα), div_div_eq_mul_div,
      mul_comm (Real.log 2) α]
  simpa [radoCritExp_zero] using (continuousAt_iff_punctured_nhds.mpr hpunc).tendsto

/-- Strict lower internality of finite power means for distinct positive arguments. -/
theorem min_lt_powerMean (p : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    min x y < powerMean (p : ℝ) x y := by
  wlog hlt : x < y generalizing x y
  · rw [min_comm, powerMean_comm]
    exact this hy hx hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  rw [min_eq_left hlt.le]
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [powerMean_coe_of_ne_zero hp.ne hx hy]
    have havg : (x ^ p + y ^ p) / 2 < x ^ p := by linarith [Real.rpow_lt_rpow_of_neg hx hlt hp]
    have hr := Real.rpow_lt_rpow_of_neg
      (div_pos (add_pos (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy p)) two_pos)
      havg (one_div_neg.mpr hp)
    rwa [← Real.rpow_mul hx.le, mul_one_div_cancel hp.ne, Real.rpow_one] at hr
  · rw [EReal.coe_zero, powerMean_zero]
    simpa [Real.sqrt_sq hx.le] using
      Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith : x ^ 2 < x * y)
  · rw [powerMean_coe_of_ne_zero hp.ne' hx hy]
    have havg : x ^ p < (x ^ p + y ^ p) / 2 := by linarith [Real.rpow_lt_rpow hx.le hlt hp]
    have hr := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hx p).le havg (one_div_pos.mpr hp)
    rwa [← Real.rpow_mul hx.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hr

/-- Strict upper internality of finite power means for distinct positive arguments. -/
theorem powerMean_lt_max (p : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    powerMean (p : ℝ) x y < max x y := by
  have hmul := (powerMean_isPosAbstractMean (p : ℝ)).mul_complementaryMean hx hy
  rw [complementaryMean_powerMean (p : ℝ) hx hy, ← EReal.coe_neg] at hmul
  have hlt := min_lt_powerMean (-p) hx hy hxy
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle] at hlt; rw [max_eq_right hle]; nlinarith [powerMean_pos (p : ℝ) hx hy]
  · rw [min_eq_right hle] at hlt; rw [max_eq_left hle]; nlinarith [powerMean_pos (p : ℝ) hx hy]

/-- Continuity of the finite power mean $p \mapsto M_p(x, y)$ at any nonzero $p_0 \neq 0$. -/
theorem continuousAt_powerMean_of_ne_zero {p₀ x y : ℝ} (hp₀ : p₀ ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ ↦ powerMean (p : ℝ) x y) p₀ := by
  have hbase : ContinuousAt (fun p : ℝ ↦ (x ^ p + y ^ p) / 2) p₀ :=
    ((continuousAt_const.rpow continuousAt_id (Or.inl hx.ne')).add
      (continuousAt_const.rpow continuousAt_id (Or.inl hy.ne'))).div_const 2
  have hpos := div_pos (add_pos (Real.rpow_pos_of_pos hx p₀) (Real.rpow_pos_of_pos hy p₀)) two_pos
  exact (hbase.rpow (continuousAt_const.div continuousAt_id hp₀) (Or.inl hpos.ne')).congr
    ((eventually_ne_nhds hp₀).mono fun p hp ↦ (powerMean_coe_of_ne_zero hp hx hy).symm)

private lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t - g t) (f' - g') x := hf.sub hg
private lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t + g t) (f' + g') x := hf.add hg
private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := hf.mul hg
private lemma hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private lemma strictConvexOn_of_hasDeriv2_pos {s : Set ℝ} {f f' f'' : ℝ → ℝ} (hs : Convex ℝ s)
    (h1 : ∀ x ∈ s, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ interior s, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ interior s, 0 < f'' x) : StrictConvexOn ℝ s f :=
  strictConvexOn_of_deriv2_pos hs (fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      have heq : deriv f =ᶠ[𝓝 x] f' := Filter.Eventually.mono (isOpen_interior.mem_nhds hx)
        fun y hy ↦ (h1 y (interior_subset hy)).deriv
      simpa [Function.iterate_succ_apply', heq.deriv_eq, (h2 x hx).deriv] using hpos x hx
private lemma strictConvexOn_neg_between {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {a b c : ℝ} (ha : a ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c)
    (hfa : f a ≤ 0) (hfc : f c ≤ 0) : f b < 0 := by
  have hac : 0 < c - a := by linarith
  have h1 : 0 < (c - b) / (c - a) := div_pos (by linarith) hac
  have h2 : 0 < (b - a) / (c - a) := div_pos (by linarith) hac
  have hlt := hf.2 ha hc (by linarith) h1 h2 (by field_simp [hac.ne']; ring)
  rw [show ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b by
      simp only [smul_eq_mul]; field_simp [hac.ne']; ring] at hlt
  simp only [smul_eq_mul] at hlt; nlinarith
private lemma strictConvexOn_not_three_zeros {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {a b c : ℝ} (ha : a ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c)
    (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) : False :=
  (strictConvexOn_neg_between hf ha hc hab hbc hfa.le hfc.le).ne hfb
private lemma strictConvexOn_sign_of_two_zeros {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    (hf1 : f 1 = 0) (hf2 : f 2 = 0) {a : ℝ} (ha : 1 < a) :
    (a < 2 → f a < 0) ∧ (2 < a → 0 < f a) :=
  ⟨fun ha2 ↦ strictConvexOn_neg_between hf zero_lt_one zero_lt_two ha ha2 hf1.le hf2.le,
   fun ha2 ↦ by
     by_contra h; push Not at h
     exact (strictConvexOn_neg_between hf zero_lt_one (lt_trans zero_lt_one ha) (by norm_num) ha2
       hf1.le h).ne hf2⟩
end ExponentsAndBasic

/-! ### 2. Second-Order Local Asymptotics at $(1 + t, 1 - t)$ -/
section SecondOrderAsymptotics
private lemma hasDerivAt_one_add_rpow {b t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ b) (b * (1 + t) ^ (b - 1)) t :=
  (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl ht.ne')).congr_deriv
    (by dsimp only [id_eq]; ring)
private lemma hasDerivAt_one_sub_rpow {b t : ℝ} (ht : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ b) (-(b * (1 - t) ^ (b - 1))) t :=
  ((hasDerivAt_sub' (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)).rpow_const
    (Or.inl ht.ne')).congr_deriv (by dsimp only [id_eq]; ring)
private lemma tendsto_pow_nhdsNE_zero (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun t : ℝ ↦ t ^ n) (𝓝[≠] 0) (𝓝 0) := by
  simpa [zero_pow hn] using ((continuous_pow n).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
private lemma eventually_abs_lt_one_nhdsNE : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 :=
  Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
    fun _ ht ↦ by simpa [Real.dist_eq] using ht
private lemma tendsto_log_one_add_div_sq {u : ℝ → ℝ} {c : ℝ}
    (hu : Tendsto (fun t : ℝ ↦ u t / t ^ 2) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ Real.log (1 + u t) / t ^ 2) (𝓝[≠] 0) (𝓝 c) := by
  have hu0 : Tendsto u (𝓝[≠] 0) (𝓝 0) :=
    (by simpa using hu.mul (tendsto_pow_nhdsNE_zero 2 (by norm_num)) :
      Tendsto (fun t ↦ u t / t ^ 2 * t ^ 2) (𝓝[≠] 0) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        have ht' := Set.mem_compl_singleton_iff.mp ht; field_simp [ht'])
  have h1u : Tendsto (fun t : ℝ ↦ 1 + u t) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hu0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hu.div h1u one_ne_zero) hu ?_
    ((h1u.eventually (Ioi_mem_nhds zero_lt_one)).mono fun t ht ↦
      div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos ht]) (sq_nonneg t))
  filter_upwards [h1u.eventually (Ioi_mem_nhds zero_lt_one)] with t ht
  dsimp only [Pi.div_apply]; rw [div_div, mul_comm (t ^ 2), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht); rw [Real.log_inv] at hlog
  rw [div_le_iff₀ ht]; have := mul_le_mul_of_nonneg_right hlog ht.le
  rw [sub_mul, inv_mul_cancel₀ ht.ne', one_mul] at this; linarith
private lemma tendsto_symm_rpow_sub_two_div_sq (b : ℝ) :
    Tendsto (fun t : ℝ ↦ ((1 + t) ^ b + (1 - t) ^ b - 2) / t ^ 2) (𝓝[≠] 0) (𝓝 (b * (b - 1))) := by
  have hc : ContinuousAt (fun s : ℝ ↦ (1 + s) ^ b + (1 - s) ^ b - 2) 0 :=
    (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).add
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).sub
      continuousAt_const
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (b - 1) - (1 - s) ^ (b - 1)) (2 * (b - 1)) 0 :=
    (hasDerivAt_sub' (hasDerivAt_one_add_rpow (b := b - 1) (t := 0) (by norm_num))
      (hasDerivAt_one_sub_rpow (b := b - 1) (t := 0) (by norm_num))).congr_deriv
      (by norm_num; ring)
  have hsl : Tendsto (fun t : ℝ ↦ ((1 + t) ^ (b - 1) - (1 - t) ^ (b - 1)) / t)
      (𝓝[≠] 0) (𝓝 (2 * (b - 1))) :=
    hd.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [zero_add, add_zero, sub_zero, sub_self, sub_zero, smul_eq_mul, inv_mul_eq_div])
  have hlim0 : Tendsto (fun s : ℝ ↦ (1 + s) ^ b + (1 - s) ^ b - 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rwa [add_zero, sub_zero, Real.one_rpow, show (1 : ℝ) + 1 - 2 = 0 by norm_num] at h
  exact HasDerivAt.lhopital_zero_nhdsNE
    (eventually_abs_lt_one_nhdsNE.mono fun t ht ↦ (hasDerivAt_add'
      (hasDerivAt_one_add_rpow (by linarith [(abs_lt.mp ht).1]))
      (hasDerivAt_one_sub_rpow (by linarith [(abs_lt.mp ht).2]))).sub_const 2)
    (Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 2 t)
    (eventually_nhdsWithin_of_forall fun _ ht ↦
      mul_ne_zero two_ne_zero (Set.mem_compl_singleton_iff.mp ht))
    hlim0 (tendsto_pow_nhdsNE_zero 2 (by norm_num))
    (by simpa [show b / 2 * (2 * (b - 1)) = b * (b - 1) by ring] using
      (hsl.const_mul (b / 2)).congr fun _ ↦ by ring)
private lemma tendsto_log_powerMean_div_sq {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun t : ℝ ↦ Real.log (powerMean (p : ℝ) (1 + t) (1 - t)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((p - 1) / 2)) := by
  have hlog := (tendsto_log_one_add_div_sq
    (((tendsto_symm_rpow_sub_two_div_sq p).div_const 2).congr fun _ ↦ by ring :
      Tendsto (fun t ↦ (((1 + t) ^ p + (1 - t) ^ p) / 2 - 1) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (p * (p - 1) / 2)))).div_const p
  rw [(show p * (p - 1) / 2 / p = (p - 1) / 2 by field_simp [hp])] at hlog
  refine hlog.congr' (eventually_abs_lt_one_nhdsNE.mono fun t ht ↦ ?_)
  have h1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hbase : 0 < ((1 + t) ^ p + (1 - t) ^ p) / 2 :=
    div_pos (add_pos (Real.rpow_pos_of_pos h1 p) (Real.rpow_pos_of_pos h2 p)) two_pos
  dsimp only; rw [powerMean_coe_of_ne_zero hp h1 h2, Real.log_rpow hbase,
    show 1 + (((1 + t) ^ p + (1 - t) ^ p) / 2 - 1) = ((1 + t) ^ p + (1 - t) ^ p) / 2 by ring]
  ring
private lemma tendsto_log_radoMean_div_sq {q : ℝ} (hqm1 : q ≠ -1) (hq0 : q ≠ 0) :
    Tendsto (fun t : ℝ ↦ Real.log (radoMean (q : ℝ) (1 + t) (1 - t)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((q - 1) / 6)) := by
  set a : ℝ := q + 1
  have ha0 : a ≠ 0 := by intro h; exact hqm1 (by linarith)
  have ha1 : a ≠ 1 := by intro h; exact hq0 (by linarith)
  have hc : ContinuousAt (fun s : ℝ ↦ (1 + s) ^ a - (1 - s) ^ a - 2 * a * s) 0 :=
    (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).sub
      (continuousAt_const.mul continuousAt_id)
  have hlhop := (HasDerivAt.lhopital_zero_nhdsNE
    (eventually_abs_lt_one_nhdsNE.mono fun t ht ↦ hasDerivAt_sub' (hasDerivAt_sub'
      (hasDerivAt_one_add_rpow (by linarith [(abs_lt.mp ht).1]))
      (hasDerivAt_one_sub_rpow (by linarith [(abs_lt.mp ht).2])))
      ((hasDerivAt_id' t).const_mul (2 * a)))
    (Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 3 t)
    (eventually_nhdsWithin_of_forall fun _ ht ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht)))
    (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    (tendsto_pow_nhdsNE_zero 3 (by norm_num))
    (((tendsto_symm_rpow_sub_two_div_sq (a - 1)).const_mul (a / 3)).congr fun _ ↦
      by ring)).div_const (2 * a)
  rw [(show a / 3 * ((a - 1) * (a - 1 - 1)) / (2 * a) = q * (q - 1) / 6 by
    rw [(show a - 1 = q by simp [a])]; field_simp [ha0]; ring)] at hlhop
  have hlog := (tendsto_log_one_add_div_sq (hlhop.congr'
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have ht' := Set.mem_compl_singleton_iff.mp ht; field_simp [ha0, ht']) :
    Tendsto (fun t ↦ (((1 + t) ^ a - (1 - t) ^ a) / (2 * a * t) - 1) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (q * (q - 1) / 6)))).div_const q
  rw [(show q * (q - 1) / 6 / q = (q - 1) / 6 by field_simp [hq0])] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_abs_lt_one_nhdsNE] with t ht hlt
  have h1 : 0 < 1 + t := by linarith [(abs_lt.mp hlt).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.mp hlt).2]
  have hne : 1 + t ≠ 1 - t := fun h ↦ Set.mem_compl_singleton_iff.mp ht (by linarith)
  rw [radoMean_coe, Real.stolarskyMean_of_pos_ne ha0 ha1 h1 h2 hne,
    Real.log_rpow (Real.stolarskyMean_rpow_sub_one ha0 ha1 h1 h2 hne).1,
    show ((1 - t) ^ a - (1 + t) ^ a) / (a * ((1 - t) - (1 + t))) =
      ((1 + t) ^ a - (1 - t) ^ a) / (2 * a * t) by
      rw [show a * ((1 - t) - (1 + t)) = -(2 * a * t) by ring,
        ← neg_sub ((1 + t) ^ a) ((1 - t) ^ a), neg_div_neg_eq],
    show 1 + (((1 + t) ^ a - (1 - t) ^ a) / (2 * a * t) - 1) =
      ((1 + t) ^ a - (1 - t) ^ a) / (2 * a * t) by ring,
    (show a - 1 = q by simp [a])]; ring

end SecondOrderAsymptotics

/-! ### 3. Comparison of $R_\alpha$ with $M_{(\alpha + 2)/3}$ -/

section LinearExponentComparison
private lemma lt_sinh_mul_cosh {t : ℝ} (ht : 0 < t) : t < Real.sinh t * Real.cosh t := by
  have hk : ∀ x, HasDerivAt (fun y ↦ Real.sinh y * Real.cosh y - y) (2 * Real.sinh x ^ 2) x :=
    fun x ↦ (hasDerivAt_sub' (hasDerivAt_mul' (Real.hasDerivAt_sinh x) (Real.hasDerivAt_cosh x))
      (hasDerivAt_id x)).congr_deriv (by nlinarith [Real.cosh_sq_sub_sinh_sq x])
  have h0 := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hk x).continuousAt.continuousWithinAt) (fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hk x).deriv]; have := Real.sinh_pos_iff.mpr hx; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h0; linarith
private lemma strictMonoOn_mul_cosh_div_sinh :
    StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ x * Real.cosh x / Real.sinh x)
      ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := fun t ht ↦
    (hasDerivAt_div' (hasDerivAt_mul' (hasDerivAt_id t) (Real.hasDerivAt_cosh t))
      (Real.hasDerivAt_sinh t) (Real.sinh_pos_iff.mpr ht).ne').congr_deriv
      (by dsimp only [id_eq]; congr 1; linear_combination -t * Real.cosh_sq_sub_sinh_sq t)
  exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ioi] at ht; rw [(hd t ht).deriv]
      exact div_pos (sub_pos.mpr (lt_sinh_mul_cosh ht)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht))
private lemma strictMonoOn_sinh_div_sinh {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    StrictMonoOn (fun s : ℝ ↦ Real.sinh (B * s) / Real.sinh (A * s)) (Ioi 0) := by
  have hds : ∀ c s : ℝ, HasDerivAt (fun x ↦ Real.sinh (c * x)) (c * Real.cosh (c * s)) s :=
    fun c s ↦ ((Real.hasDerivAt_sinh (c * s)).comp s ((hasDerivAt_id s).const_mul c)).congr_deriv
      (by ring)
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ Real.sinh (B * x) / Real.sinh (A * x))
      ((B * Real.cosh (B * s) * Real.sinh (A * s) -
          Real.sinh (B * s) * (A * Real.cosh (A * s))) / Real.sinh (A * s) ^ 2) s := fun s hs ↦
    hasDerivAt_div' (hds B s) (hds A s) (Real.sinh_pos_iff.mpr (mul_pos hA hs)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioi] at hs; rw [(hd s hs).deriv]
  have hsA := Real.sinh_pos_iff.mpr (mul_pos hA hs)
  have hsB := Real.sinh_pos_iff.mpr (mul_pos (lt_trans hA hAB) hs)
  have hlt := strictMonoOn_mul_cosh_div_sinh (mul_pos hA hs) (mul_pos (lt_trans hA hAB) hs)
    (mul_lt_mul_of_pos_right hAB hs)
  rw [div_lt_div_iff₀ hsA hsB] at hlt
  exact div_pos ((mul_pos_iff_of_pos_left hs).mp (by linarith)) (sq_pos_of_pos hsA)
private noncomputable def radoLinDeriv (r u : ℝ) : ℝ :=
  (1 + u) ^ (r - 1) + (1 - u) ^ (r - 1) - (1 + u) ^ (2 - r) - (1 - u) ^ (2 - r)
private lemma radoLinDeriv_eq_sinh (r u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    radoLinDeriv r u =
      2 * Real.sqrt (1 + u) * Real.sinh (Real.log (1 + u) * (r - 3 / 2)) -
        2 * Real.sqrt (1 - u) * Real.sinh ((-Real.log (1 - u)) * (r - 3 / 2)) := by
  have ⟨h1, h2⟩ : 0 < 1 + u ∧ 0 < 1 - u := ⟨by linarith, by linarith⟩
  set s := r - 3 / 2
  rw [radoLinDeriv, show r - 1 = 1 / 2 + s by ring, show 2 - r = 1 / 2 - s by ring,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sinh_eq, Real.sinh_eq]
  simp only [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, mul_add, mul_sub,
    Real.exp_add, Real.exp_sub, neg_mul, Real.exp_neg, neg_neg]
  field_simp [(Real.exp_pos _).ne']; ring
private lemma radoLinDeriv_pos_of_mem {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hr : r < 1 ∨ (3 / 2 < r ∧ r < 2)) : 0 < radoLinDeriv r u := by
  have ⟨h1, h2⟩ : 0 < 1 + u ∧ 0 < 1 - u := ⟨by linarith, by linarith⟩
  set A := Real.log (1 + u); set B := -Real.log (1 - u)
  have hA : 0 < A := Real.log_pos (by linarith)
  have hAB : A < B := by
    have hlog := Real.log_neg (mul_pos h1 h2) (by nlinarith : (1 + u) * (1 - u) < 1)
    rw [Real.log_mul h1.ne' h2.ne'] at hlog; linarith
  have hhalf : Real.sinh (B * (1 / 2)) / Real.sinh (A * (1 / 2)) =
      Real.sqrt (1 + u) / Real.sqrt (1 - u) := by
    have hA2 : 2 * Real.sqrt (1 + u) * Real.sinh (A * (1 / 2)) = u := by
      rw [Real.sinh_eq, Real.exp_neg, show A * (1 / 2) = Real.log (1 + u) * (1 / 2) from rfl,
        ← Real.rpow_def_of_pos h1, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr h1).ne']; nlinarith [Real.sq_sqrt h1.le]
    have hB2 : 2 * Real.sqrt (1 - u) * Real.sinh (B * (1 / 2)) = u := by
      rw [Real.sinh_eq, Real.exp_neg, show B * (1 / 2) = -(Real.log (1 - u) * (1 / 2)) by ring,
        Real.exp_neg, inv_inv, ← Real.rpow_def_of_pos h2, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr h2).ne']; nlinarith [Real.sq_sqrt h2.le]
    rw [div_eq_div_iff (Real.sinh_pos_iff.mpr (mul_pos hA (by norm_num : (0 : ℝ) < 1 / 2))).ne'
      (Real.sqrt_pos.mpr h2).ne']; linarith
  rw [radoLinDeriv_eq_sinh r u hu0 hu1]
  rcases hr with hr1 | ⟨hr32, hr2⟩
  · set s := 3 / 2 - r; have hs : 0 < s := by simp only [s]; linarith
    have hm := strictMonoOn_sinh_div_sinh hA hAB (by norm_num : (0 : ℝ) < 1 / 2) hs
      (by simp only [s]; linarith)
    dsimp only at hm
    rw [hhalf, div_lt_div_iff₀ (Real.sqrt_pos.mpr h2)
      (Real.sinh_pos_iff.mpr (mul_pos hA hs))] at hm
    rw [show A * (r - 3 / 2) = -(A * s) by simp only [s]; ring,
      show B * (r - 3 / 2) = -(B * s) by simp only [s]; ring, Real.sinh_neg, Real.sinh_neg]
    linarith
  · set s := r - 3 / 2; have hs : 0 < s := by simp only [s]; linarith
    have hm := strictMonoOn_sinh_div_sinh hA hAB hs (by norm_num : (0 : ℝ) < 1 / 2)
      (by simp only [s]; linarith)
    dsimp only at hm
    rw [hhalf, div_lt_div_iff₀ (Real.sinh_pos_iff.mpr (mul_pos hA hs))
      (Real.sqrt_pos.mpr h2)] at hm
    linarith
private lemma radoLinDeriv_neg_of_mem {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hr : (1 < r ∧ r < 3 / 2) ∨ 2 < r) : radoLinDeriv r u < 0 := by
  rw [show radoLinDeriv r u = -radoLinDeriv (3 - r) u by
    simp only [radoLinDeriv, show (3 - r) - 1 = 2 - r by ring, show 2 - (3 - r) = r - 1 by ring]
    ring, neg_lt_zero]
  exact radoLinDeriv_pos_of_mem hu0 hu1
    (hr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩) (fun h2 ↦ Or.inl (by linarith)))
private lemma radoMean_unit_cmp_lin {α u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hαm2 : α ≠ -2)
    (hαm1 : α ≠ -1) (hα0 : α ≠ 0) :
    ((α < -2 ∨ (-1 / 2 < α ∧ α < 0) ∨ (0 < α ∧ α < 1)) →
      1 ≤ radoMean (α : ℝ) ((1 + u) ^ (1 / ((α + 2) / 3))) ((1 - u) ^ (1 / ((α + 2) / 3)))) ∧
    (((-2 < α ∧ α < -1 / 2) ∨ 1 < α) →
      radoMean (α : ℝ) ((1 + u) ^ (1 / ((α + 2) / 3))) ((1 - u) ^ (1 / ((α + 2) / 3))) ≤ 1) := by
  set p := (α + 2) / 3; set b := 1 / p; set a := (α + 1) / p
  have hp : p ≠ 0 := by simp only [p]; intro h; exact hαm2 (by linarith)
  have hb : b ≠ 0 := div_ne_zero one_ne_zero hp
  have ha : a ≠ 0 := div_ne_zero (by intro h; exact hαm1 (by linarith)) hp
  have hab3 : a + b = 3 := by
    simp only [a, b, p]; field_simp [show α + 2 ≠ 0 by intro h; exact hαm2 (by linarith)]; ring
  have ⟨h1u, h2u⟩ : 0 < 1 + u ∧ 0 < 1 - u := ⟨by linarith, by linarith⟩
  have hx := Real.rpow_pos_of_pos h1u b; have hy := Real.rpow_pos_of_pos h2u b
  have hxy : (1 + u) ^ b ≠ (1 - u) ^ b := fun h ↦ (lt_or_gt_of_ne hb).elim
    (fun hbn ↦ (Real.rpow_lt_rpow_of_neg h2u (by linarith) hbn).ne h)
    (fun hbp ↦ (Real.rpow_lt_rpow h2u.le (by linarith) hbp).ne' h)
  let φ : ℝ → ℝ := fun t ↦ ((1 + t) ^ a - (1 - t) ^ a) / a - ((1 + t) ^ b - (1 - t) ^ b) / b
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt φ (radoLinDeriv a t) t := fun t ht ↦ by
    have hdp : ∀ c : ℝ, c ≠ 0 → HasDerivAt (fun s ↦ ((1 + s) ^ c - (1 - s) ^ c) / c)
        ((1 + t) ^ (c - 1) + (1 - t) ^ (c - 1)) t := fun c hc ↦
      ((hasDerivAt_sub' (hasDerivAt_one_add_rpow (by linarith [ht.1]))
        (hasDerivAt_one_sub_rpow (by linarith [ht.2, hu1]))).div_const c).congr_deriv
        (by field_simp [hc]; ring)
    refine (hasDerivAt_sub' (hdp a ha) (hdp b hb)).congr_deriv ?_
    rw [show b - 1 = 2 - a by linarith, radoLinDeriv]; ring
  have hrpow_eq : (radoMean (α : ℝ) ((1 + u) ^ b) ((1 - u) ^ b)) ^ α =
      (((1 + u) ^ a - (1 - u) ^ a) / a) / (((1 + u) ^ b - (1 - u) ^ b) / b) := by
    have hst := (Real.stolarskyMean_rpow_sub_one (α := α + 1)
      (by intro h; exact hαm1 (by linarith)) (by intro h; exact hα0 (by linarith)) hx hy hxy).2
    rw [show (α + 1) - 1 = α by ring] at hst
    rw [radoMean_coe, hst, ← Real.rpow_mul h1u.le, ← Real.rpow_mul h2u.le,
      show b * (α + 1) = a by simp only [a, b]; ring,
      ← neg_sub ((1 + u) ^ a), ← neg_sub ((1 + u) ^ b), mul_neg, neg_div_neg_eq,
      ← (show a / b = α + 1 by simp only [a, b]; field_simp [hp])]
    field_simp [ha, hb, sub_ne_zero.mpr hxy]
  have hD : 0 < ((1 + u) ^ b - (1 - u) ^ b) / b := (lt_or_gt_of_ne hb).elim
    (fun hbn ↦ div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.rpow_lt_rpow_of_neg h2u (by linarith) hbn)) hbn)
    (fun hbp ↦ div_pos (sub_pos.mpr (Real.rpow_lt_rpow h2u.le (by linarith) hbp)) hbp)
  have hRpos := radoMean_pos (α : ℝ) hx hy
  have hφ_c : ContinuousOn φ (Icc 0 u) := fun t ht ↦ (hφ_d t ht).continuousAt.continuousWithinAt
  have hφ_pos : (a < 1 ∨ (3 / 2 < a ∧ a < 2)) → 0 < φ u := fun har ↦ by
    simpa [φ] using strictMonoOn_of_deriv_pos (convex_Icc 0 u) hφ_c (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hφ_d t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact radoLinDeriv_pos_of_mem ht.1 (lt_trans ht.2 hu1) har)
      ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hφ_neg : ((1 < a ∧ a < 3 / 2) ∨ 2 < a) → φ u < 0 := fun har ↦ by
    simpa [φ] using strictAntiOn_of_deriv_neg (convex_Icc 0 u) hφ_c (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hφ_d t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact radoLinDeriv_neg_of_mem ht.1 (lt_trans ht.2 hu1) har)
      ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have ha_form : a = 3 * (α + 1) / (α + 2) := by
    simp only [a, p]; field_simp [show α + 2 ≠ 0 by intro h; exact hαm2 (by linarith)]
  have h1le_neg : α < 0 → φ u < 0 → 1 ≤ radoMean (α : ℝ) ((1 + u) ^ b) ((1 - u) ^ b) :=
    fun hαn hφ ↦ (Real.rpow_le_rpow_iff_of_neg hRpos zero_lt_one hαn).mp (by
      rw [Real.one_rpow, hrpow_eq, div_le_one hD]; linarith)
  have h1le_pos : 0 < α → 0 < φ u → 1 ≤ radoMean (α : ℝ) ((1 + u) ^ b) ((1 - u) ^ b) :=
    fun hαp hφ ↦ (Real.rpow_le_rpow_iff zero_le_one hRpos.le hαp).mp (by
      rw [Real.one_rpow, hrpow_eq, one_le_div hD]; linarith)
  have hle1_neg : α < 0 → 0 < φ u → radoMean (α : ℝ) ((1 + u) ^ b) ((1 - u) ^ b) ≤ 1 :=
    fun hαn hφ ↦ (Real.rpow_le_rpow_iff_of_neg zero_lt_one hRpos hαn).mp (by
      rw [Real.one_rpow, hrpow_eq, one_le_div hD]; linarith)
  have hle1_pos : 0 < α → φ u < 0 → radoMean (α : ℝ) ((1 + u) ^ b) ((1 - u) ^ b) ≤ 1 :=
    fun hαp hφ ↦ (Real.rpow_le_rpow_iff hRpos.le zero_le_one hαp).mp (by
      rw [Real.one_rpow, hrpow_eq, div_le_one hD]; linarith)
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h1le_neg (by linarith) (hφ_neg (Or.inr
        (by rw [ha_form, lt_div_iff_of_neg (by linarith)]; linarith)))
    · exact h1le_neg h2 (hφ_neg (Or.inl ⟨by rw [ha_form, lt_div_iff₀ (by linarith)]; linarith,
        by rw [ha_form, div_lt_iff₀ (by linarith)]; linarith⟩))
    · exact h1le_pos h1 (hφ_pos (Or.inr ⟨by rw [ha_form, lt_div_iff₀ (by linarith)]; linarith,
        by rw [ha_form, div_lt_iff₀ (by linarith)]; linarith⟩))
  · rintro (⟨h1, h2⟩ | h1)
    · exact hle1_neg (by linarith) (hφ_pos (Or.inl
        (by rw [ha_form, div_lt_iff₀ (by linarith)]; linarith)))
    · exact hle1_pos (by linarith) (hφ_neg (Or.inr
        (by rw [ha_form, lt_div_iff₀ (by linarith)]; linarith)))
private lemma reduce_to_unit_powerMean {p x y : ℝ} (hp : p ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      radoMean ((3 * p - 2 : ℝ) : EReal) (x / powerMean (p : ℝ) x y) (y / powerMean (p : ℝ) x y) =
        radoMean ((3 * p - 2 : ℝ) : EReal) ((1 + u) ^ (1 / p)) ((1 - u) ^ (1 / p)) := by
  set M := powerMean (p : ℝ) x y; have hM : 0 < M := powerMean_pos (p : ℝ) hx hy
  set X := x / M; set Y := y / M
  have hX : 0 < X := div_pos hx hM; have hY : 0 < Y := div_pos hy hM
  have hpow : ∀ {z : ℝ}, 0 < z → (z ^ p) ^ (1 / p) = z := fun hz ↦ by
    rw [← Real.rpow_mul hz.le, mul_one_div_cancel hp, Real.rpow_one]
  have hsum : X ^ p + Y ^ p = 2 := by
    have hM1 := (powerMean_isPosAbstractMean (p : ℝ)).homogeneous (inv_pos.mpr hM) hx hy
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, inv_mul_cancel₀ hM.ne',
      powerMean_coe_of_ne_zero hp hX hY] at hM1
    have h1 := congrArg (fun z : ℝ ↦ z ^ p) hM1
    rw [← Real.rpow_mul (div_pos (add_pos (Real.rpow_pos_of_pos hX p)
      (Real.rpow_pos_of_pos hY p)) two_pos).le, one_div_mul_cancel hp,
      Real.rpow_one, Real.one_rpow] at h1; linarith
  have hne : X ^ p ≠ Y ^ p := fun h ↦ by
    have h1 := congrArg (fun z : ℝ ↦ z ^ (1 / p)) h; rw [hpow hX, hpow hY] at h1
    exact hxy (by rw [show x = X * M by simp [X, div_mul_cancel₀ _ hM.ne'],
      show y = Y * M by simp [Y, div_mul_cancel₀ _ hM.ne'], h1])
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(Y ^ p - X ^ p) / 2, by linarith, by linarith [Real.rpow_pos_of_pos hX p], ?_⟩
    rw [show 1 - (Y ^ p - X ^ p) / 2 = X ^ p by linarith,
      show 1 + (Y ^ p - X ^ p) / 2 = Y ^ p by linarith, hpow hX, hpow hY, radoMean_comm]
  · refine ⟨(X ^ p - Y ^ p) / 2, by linarith, by linarith [Real.rpow_pos_of_pos hY p], ?_⟩
    rw [show 1 + (X ^ p - Y ^ p) / 2 = X ^ p by linarith,
      show 1 - (X ^ p - Y ^ p) / 2 = Y ^ p by linarith, hpow hX, hpow hY]
private lemma radoMean_cmp_lin_of_ne {α x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hαm1 : α ≠ -1) (hα0 : α ≠ 0) :
    ((α ≤ -2 ∨ (-1 / 2 ≤ α ∧ α ≤ 1)) →
      powerMean (((α + 2) / 3 : ℝ) : EReal) x y ≤ radoMean (α : ℝ) x y) ∧
    (((-2 ≤ α ∧ α ≤ -1 / 2) ∨ 1 ≤ α) →
      radoMean (α : ℝ) x y ≤ powerMean (((α + 2) / 3 : ℝ) : EReal) x y) := by
  by_cases hxy : x = y
  · subst hxy; simp [powerMean_self _ hx, (radoMean_isPosAbstractMean _).unbiased hx]
  by_cases hαm2 : α = -2
  · subst hαm2
    rw [show ((-2 : ℝ) + 2) / 3 = 0 by norm_num, EReal.coe_zero, radoMean_neg_two hx hy]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  by_cases hαmh : α = -1 / 2
  · subst hαmh; rw [show (-1 / 2 + 2 : ℝ) / 3 = 1 / 2 by norm_num, radoMean_neg_half hx hy]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  by_cases hα1 : α = 1
  · subst hα1; rw [show (1 + 2 : ℝ) / 3 = 1 by norm_num, radoMean_one hx hy]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  set p := (α + 2) / 3
  have hp : p ≠ 0 := by simp only [p]; intro h; exact hαm2 (by linarith)
  obtain ⟨u, hu0, hu1, hred⟩ := reduce_to_unit_powerMean hp hx hy hxy
  rw [show 3 * p - 2 = α by simp only [p]; ring] at hred
  have hM := powerMean_pos (p : ℝ) hx hy
  have hhom := (radoMean_isPosAbstractMean (α : ℝ)).homogeneous (inv_pos.mpr hM) hx hy
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, hred] at hhom
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
  · rw [← one_le_div hM, div_eq_inv_mul, ← hhom]
    exact (radoMean_unit_cmp_lin hu0 hu1 hαm2 hαm1 hα0).1
      (hα.elim (fun h ↦ Or.inl (lt_of_le_of_ne h hαm2)) fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hα0).elim
        (fun hn ↦ Or.inr (Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hαmh), hn⟩))
        (fun hp' ↦ Or.inr (Or.inr ⟨hp', lt_of_le_of_ne h2 hα1⟩)))
  · rw [← div_le_one hM, div_eq_inv_mul, ← hhom]
    exact (radoMean_unit_cmp_lin hu0 hu1 hαm2 hαm1 hα0).2
      (hα.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hαm2), lt_of_le_of_ne h2 hαmh⟩)
        (fun h1 ↦ Or.inr (lt_of_le_of_ne h1 (Ne.symm hα1))))
private lemma powerMean_lin_le_radoMean_of_ne_zero {α x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα0 : α ≠ 0) (hα : α ≤ -2 ∨ (-1 / 2 ≤ α ∧ α ≤ 1)) :
    powerMean (((α + 2) / 3 : ℝ) : EReal) x y ≤ radoMean (α : ℝ) x y :=
  (radoMean_cmp_lin_of_ne hx hy (by rcases hα with h | ⟨h, _⟩ <;> linarith) hα0).1 hα
private lemma radoMean_le_powerMean_lin {α x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα : (-2 ≤ α ∧ α ≤ -1 / 2) ∨ 1 ≤ α) :
    radoMean (α : ℝ) x y ≤ powerMean (((α + 2) / 3 : ℝ) : EReal) x y := by
  by_cases hαm1 : α = -1
  · subst hαm1
    have hlin : Tendsto (fun t : ℝ ↦ (t + 2) / 3) (𝓝[>] (-1 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (t + 2) / 3) (-1) := by fun_prop
      simpa [show ((-1 : ℝ) + 2) / 3 = 1 / 3 by norm_num] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
    rw [show ((-1 : ℝ) + 2) / 3 = 1 / 3 by norm_num]
    refine ge_of_tendsto
      ((continuousAt_powerMean_of_ne_zero (by norm_num : (1 / 3 : ℝ) ≠ 0) hx hy).tendsto.comp
        hlin) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < -1 / 2)] with t ht
    exact le_trans (radoMean_mono_order (EReal.coe_le_coe_iff.mpr ht.1.le) hx hy)
      ((radoMean_cmp_lin_of_ne hx hy ht.1.ne' (by linarith [ht.2])).2
        (Or.inl ⟨by linarith [ht.1], ht.2.le⟩))
  · exact (radoMean_cmp_lin_of_ne hx hy hαm1
      (by rcases hα with ⟨_, h⟩ | h <;> linarith)).2 hα
end LinearExponentComparison

/-! ### 4. Comparison of $R_\alpha$ with $M_{p_2(\alpha)}$ via Convexity and Duality -/
section CriticalExponentComparison
private lemma convexOn_div_exp_sub_one :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ u / (Real.exp u - 1)) := by
  let h' : ℝ → ℝ := fun u ↦ (Real.exp u * (1 - u) - 1) / (Real.exp u - 1) ^ 2
  let h'' : ℝ → ℝ := fun u ↦
    Real.exp u * (u * (Real.exp u + 1) - 2 * (Real.exp u - 1)) / (Real.exp u - 1) ^ 3
  have hhd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ x / (Real.exp x - 1)) (h' u) u :=
    fun u hu ↦ by
      have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
      refine (hasDerivAt_div' (hasDerivAt_id u) ((Real.hasDerivAt_exp u).sub_const 1)
        he.ne').congr_deriv ?_; dsimp only [id_eq, h']; field_simp [he.ne']; ring
  have hhd2 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h' (h'' u) u := fun u hu ↦ by
    have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
    have hnum : HasDerivAt (fun x ↦ Real.exp x * (1 - x) - 1) (-u * Real.exp u) u :=
      ((hasDerivAt_mul' (Real.hasDerivAt_exp u)
        (hasDerivAt_sub' (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_id u))).sub_const 1).congr_deriv
        (by dsimp only [id_eq]; ring)
    refine (hasDerivAt_div' hnum (((Real.hasDerivAt_exp u).sub_const 1).pow 2)
      (pow_ne_zero 2 he.ne')).congr_deriv ?_
    dsimp only [h'', Pi.pow_apply]; field_simp [he.ne']; ring
  have hN_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < u * (Real.exp u + 1) - 2 * (Real.exp u - 1) := by
    let N : ℝ → ℝ := fun x ↦ x * (Real.exp x + 1) - 2 * (Real.exp x - 1)
    have hNd : ∀ x, HasDerivAt N (1 - Real.exp x + x * Real.exp x) x := fun x ↦
      (hasDerivAt_sub' (hasDerivAt_mul' (hasDerivAt_id x) ((Real.hasDerivAt_exp x).add_const 1))
        (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)).congr_deriv
        (by dsimp only [id_eq]; ring)
    have hNm := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hNd x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hNd x).deriv]
        have hlt := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne'))
          (Real.exp_pos x)
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at hlt; linarith
    exact fun u hu ↦ by simpa [N] using hNm (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
  exact (strictConvexOn_of_hasDeriv2_pos (convex_Ioi 0) hhd
    (fun u hu ↦ by rw [interior_Ioi] at hu; exact hhd2 u hu) fun u hu ↦ by
      rw [interior_Ioi] at hu
      exact div_pos (mul_pos (Real.exp_pos u) (hN_pos u hu))
        (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) 3)).convexOn
private lemma log_weighted_integral_convex_le {h : ℝ → ℝ} {A B C D : ℝ}
    (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hCD : C < D)
    (hh : ConvexOn ℝ (Icc A D) h) (hcont : ContinuousOn h (Icc A D))
    (hmean : (D - A) / Real.log (D / A) = (C - B) / Real.log (C / B)) :
    (∫ u in B..C, h u / u) / Real.log (C / B) ≤ (∫ u in A..D, h u / u) / Real.log (D / A) := by
  set m := (h C - h B) / (C - B); let L : ℝ → ℝ := fun u ↦ h B + m * (u - B)
  have hC_mem : C ∈ Icc A D \ {B} := ⟨⟨by linarith, hCD.le⟩, hBC.ne'⟩
  have hsm := hh.slope_mono (⟨hAB.le, by linarith⟩ : B ∈ Icc A D)
  have hle_mid : ∀ u ∈ Icc B C, h u ≤ L u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt; · simp [L]
    have hs := hsm ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hlt.ne'⟩ hC_mem hu.2
    rw [slope_def_field, slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
    dsimp only [L]; linarith
  have hge_left : ∀ u ∈ Icc A B, L u ≤ h u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt; · simp [L]
    have hs := hsm ⟨⟨hu.1, by linarith [hu.2]⟩, hlt.ne⟩ hC_mem (by linarith)
    rw [slope_def_field, slope_def_field, div_le_iff_of_neg (sub_neg.mpr hlt)] at hs
    dsimp only [L]; linarith
  have hge_right : ∀ u ∈ Icc C D, L u ≤ h u := fun u hu ↦ by
    have hlt : B < u := lt_of_lt_of_le hBC hu.1
    have hs := hsm hC_mem ⟨⟨by linarith [hu.1], hu.2⟩, hlt.ne'⟩ hu.1
    rw [slope_def_field, slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs
    dsimp only [L]; linarith
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hint_div : ∀ {f : ℝ → ℝ} {X Y : ℝ}, ContinuousOn f (Icc X Y) → 0 < X → X ≤ Y →
      IntervalIntegrable (fun u ↦ f u / u) volume X Y := fun hf hX hXY ↦
    ContinuousOn.intervalIntegrable_of_Icc hXY fun u hu ↦
      (hf u hu).div continuousWithinAt_id (lt_of_lt_of_le hX hu.1).ne'
  have hint_fn : ∀ {X Y : ℝ}, A ≤ X → X ≤ Y → Y ≤ D →
      IntervalIntegrable (fun u ↦ (h u - L u) / u) volume X Y := fun hAX hXY hYD ↦
    hint_div ((hcont.mono (Icc_subset_Icc hAX hYD)).sub hL_cont.continuousOn)
      (lt_of_lt_of_le hA hAX) hXY
  have hint_L : ∀ {X Y : ℝ}, 0 < X → X ≤ Y →
      ∫ u in X..Y, L u / u = m * (Y - X) + (h B - m * B) * Real.log (Y / X) :=
    fun {X Y} hX hXY ↦ by
      have hint_inv : IntervalIntegrable (fun u ↦ (h B - m * B) * u⁻¹) volume X Y :=
        ContinuousOn.intervalIntegrable_of_Icc hXY fun u hu ↦
          continuousWithinAt_const.mul (continuousWithinAt_id.inv₀ (lt_of_lt_of_le hX hu.1).ne')
      rw [intervalIntegral.integral_congr (g := fun u ↦ m + (h B - m * B) * u⁻¹) fun u hu ↦ by
          rw [uIcc_of_le hXY] at hu; dsimp only [L]
          field_simp [(lt_of_lt_of_le hX hu.1).ne']; ring,
        intervalIntegral.integral_add intervalIntegrable_const hint_inv,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (Y - X) m,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hX (lt_of_lt_of_le hX hXY)]
  have h1 : 0 ≤ ∫ u in A..B, (h u - L u) / u := intervalIntegral.integral_nonneg hAB.le fun u hu ↦
    div_nonneg (sub_nonneg.mpr (hge_left u hu)) (by linarith [hu.1])
  have h3 : 0 ≤ ∫ u in C..D, (h u - L u) / u := intervalIntegral.integral_nonneg hCD.le fun u hu ↦
    div_nonneg (sub_nonneg.mpr (hge_right u hu)) (by linarith [hu.1])
  have h2 : ∫ u in B..C, (h u - L u) / u ≤ 0 := by
    simpa [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on hBC.le
      (hint_fn hAB.le hBC.le hCD.le) intervalIntegrable_const fun u hu ↦
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle_mid u hu)) (by linarith [hu.1])
  have hlogBC : 0 < Real.log (C / B) := Real.log_pos ((one_lt_div (by linarith)).mpr hBC)
  have hlogAD : 0 < Real.log (D / A) := Real.log_pos ((one_lt_div hA).mpr (by linarith))
  have hdiff_le : (∫ u in B..C, (h u - L u) / u) / Real.log (C / B) ≤
      (∫ u in A..D, (h u - L u) / u) / Real.log (D / A) := by
    refine le_trans (b := (∫ u in B..C, (h u - L u) / u) / Real.log (D / A)) ?_
      (div_le_div_of_nonneg_right ?_ hlogAD.le)
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left ((inv_le_inv₀ hlogAD hlogBC).mpr
        (Real.log_lt_log (div_pos (by linarith) (by linarith))
          (by rw [div_lt_div_iff₀ (by linarith) hA]; nlinarith)).le) h2
    · linarith [
        intervalIntegral.integral_add_adjacent_intervals
          (hint_fn le_rfl hAB.le (by linarith)) (hint_fn hAB.le hBC.le hCD.le),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_fn le_rfl (by linarith) hCD.le) (hint_fn (by linarith) hCD.le le_rfl)]
  have hsub_eq : ∀ {X Y : ℝ}, A ≤ X → X ≤ Y → Y ≤ D →
      ∫ u in X..Y, (h u - L u) / u = (∫ u in X..Y, h u / u) - (∫ u in X..Y, L u / u) :=
    fun hAX hXY hYD ↦ (intervalIntegral.integral_congr fun _ _ ↦ sub_div _ _ _).trans
      (intervalIntegral.integral_sub
        (hint_div (hcont.mono (Icc_subset_Icc hAX hYD)) (lt_of_lt_of_le hA hAX) hXY)
        (hint_div hL_cont.continuousOn (lt_of_lt_of_le hA hAX) hXY))
  rw [hsub_eq hAB.le hBC.le hCD.le, hsub_eq le_rfl (by linarith) le_rfl,
    hint_L (by linarith) hBC.le, hint_L hA (by linarith), sub_div, sub_div, add_div, add_div,
    mul_div_cancel_right₀ _ hlogBC.ne', mul_div_cancel_right₀ _ hlogAD.ne', mul_div_assoc,
    mul_div_assoc, hmean] at hdiff_le; linarith
private lemma log_one_sub_exp_div_eq_integral {A D : ℝ} (hA : 0 < A) (hAD : A < D) :
    Real.log ((1 - Real.exp (-D)) / (1 - Real.exp (-A))) =
      ∫ u in A..D, (u / (Real.exp u - 1)) / u := by
  have hd : ∀ u ∈ uIcc A D, HasDerivAt (fun s ↦ Real.log (1 - Real.exp (-s)))
      ((u / (Real.exp u - 1)) / u) u := fun u hu ↦ by
    rw [uIcc_of_le hAD.le] at hu; have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
    refine (((hasDerivAt_sub' (hasDerivAt_const u (1 : ℝ))
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).congr_deriv (by ring)).log
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))).ne').congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [Real.exp_neg]
    have hsub := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne'
    field_simp [hu_pos.ne', (Real.exp_pos u).ne', hsub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable_of_Icc
      hAD.le fun u hu ↦ (continuousWithinAt_id.div ((Real.continuous_exp.continuousAt.sub
        continuousAt_const).continuousWithinAt)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hA hu.1))).ne').div
        continuousWithinAt_id (lt_of_lt_of_le hA hu.1).ne'),
    ← Real.log_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_trans hA hAD)))).ne'
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA))).ne']
private lemma critExp_endpoints_order {a : ℝ} (ha : 1 < a) :
    (a < 2 → (a - 1) * Real.log 2 / Real.log a < 1 ∧
      a < 2 * ((a - 1) * Real.log 2 / Real.log a)) ∧
    (2 < a → 1 < (a - 1) * Real.log 2 / Real.log a ∧
      2 * ((a - 1) * Real.log 2 / Real.log a) < a) := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  let g : ℝ → ℝ := fun x ↦ (x - 1) * Real.log 2 - Real.log x
  let k : ℝ → ℝ := fun x ↦ x * Real.log x - 2 * (x - 1) * Real.log 2
  have hg := strictConvexOn_sign_of_two_zeros
    (strictConvexOn_of_hasDeriv2_pos (f := g) (f' := fun x ↦ Real.log 2 - x⁻¹)
      (f'' := fun x ↦ (x ^ 2)⁻¹) (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_sub' (((hasDerivAt_id x).sub_const 1).mul_const (Real.log 2))
        (Real.hasDerivAt_log hx.ne')).congr_deriv (by ring))
      (fun x hx ↦ by rw [interior_Ioi] at hx
                     exact (hasDerivAt_sub' (hasDerivAt_const x (Real.log 2))
                       (hasDerivAt_inv hx.ne')).congr_deriv (by ring))
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact inv_pos.mpr (sq_pos_of_pos hx)))
    (by simp [g]) (by simp [g]; ring) ha
  have hk := strictConvexOn_sign_of_two_zeros
    (strictConvexOn_of_hasDeriv2_pos (f := k) (f' := fun x ↦ Real.log x + 1 - 2 * Real.log 2)
      (f'' := fun x ↦ x⁻¹) (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_sub' (Real.hasDerivAt_mul_log hx.ne')
        ((((hasDerivAt_id x).sub_const 1).const_mul 2).mul_const (Real.log 2))).congr_deriv
        (by ring))
      (fun x hx ↦ by rw [interior_Ioi] at hx
                     exact (((Real.hasDerivAt_log hx.ne').add_const 1).sub_const
                       (2 * Real.log 2)).congr_deriv (by ring))
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact inv_pos.mpr hx))
    (by simp [k]) (by simp [k]; ring) ha
  refine ⟨fun ha2 ↦ ?_, fun ha2 ↦ ?_⟩
  · have h1 := hg.1 ha2; have h2 := hk.1 ha2; dsimp only [g, k] at h1 h2
    rw [div_lt_one hloga, mul_div_assoc', lt_div_iff₀ hloga]; exact ⟨by linarith, by linarith⟩
  · have h1 := hg.2 ha2; have h2 := hk.2 ha2; dsimp only [g, k] at h1 h2
    rw [one_lt_div hloga, mul_div_assoc', div_lt_iff₀ hloga]; exact ⟨by linarith, by linarith⟩
private lemma hom_scale_right {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : M x y = y * M (x / y) 1 := by
  simpa [mul_div_cancel₀ _ hy.ne'] using hM.homogeneous hy (div_pos hx hy) zero_lt_one
private lemma hom_scale_left {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : M x y = x * M 1 (y / x) := by
  simpa [mul_div_cancel₀ _ hx.ne'] using hM.homogeneous hx zero_lt_one (div_pos hy hx)
private lemma radoMean_vs_critExp_pos {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    (α ≤ 1 → radoMean (α : ℝ) x y ≤ powerMean (radoCritExp α : ℝ) x y) ∧
    (1 ≤ α → powerMean (radoCritExp α : ℝ) x y ≤ radoMean (α : ℝ) x y) := by
  by_cases hxy : x = y
  · subst hxy; simp [powerMean_self _ hx, (radoMean_isPosAbstractMean _).unbiased hx]
  by_cases hα1 : α = 1
  · subst hα1; rw [radoCritExp_one, radoMean_one hx hy]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  wlog hlt : x < y generalizing x y
  · rw [radoMean_comm, powerMean_comm]
    exact this hy hx (Ne.symm hxy) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  set t := Real.log (y / x); have ht : 0 < t := Real.log_pos ((one_lt_div hx).mpr hlt)
  have hxy_exp : x / y = Real.exp (-t) := by
    simp only [t, Real.exp_neg, Real.exp_log (div_pos hy hx), inv_div]
  set a := α + 1; have ha : 1 < a := by linarith
  have hloga := Real.log_pos ha; have hlog2 := Real.log_pos one_lt_two
  set p := radoCritExp α; have hp_pos : 0 < p := radoCritExp_pos (by linarith : -1 < α)
  have hp_eq : p = (a - 1) * Real.log 2 / Real.log a := by
    simp only [p, a, radoCritExp_of_ne_zero hα.ne', add_sub_cancel_right, add_comm 1 α]
  have he_lt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h2pt : 2 * p * t / (p * t) = 2 := by field_simp [hp_pos.ne', ht.ne']
  have hlogR : (α / Real.log a) * Real.log (radoMean (α : ℝ) (Real.exp (-t)) 1) =
      (∫ u in t..(a * t), (u / (Real.exp u - 1)) / u) / Real.log (a * t / t) - 1 := by
    rw [radoMean_coe,
      Real.stolarskyMean_of_pos_ne (by linarith) ha.ne' (Real.exp_pos _) zero_lt_one he_lt1.ne]
    have hbase : ((1 : ℝ) ^ a - Real.exp (-t) ^ a) / (a * (1 - Real.exp (-t))) =
        ((1 - Real.exp (-(a * t))) / (1 - Real.exp (-t))) / a := by
      rw [Real.one_rpow, ← Real.exp_mul, show -t * a = -(a * t) by ring]
      field_simp [show a ≠ 0 by linarith, (sub_pos.mpr he_lt1).ne']
    have hnum_pos : 0 < (1 - Real.exp (-(a * t))) / (1 - Real.exp (-t)) :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by linarith) ht))))
        (sub_pos.mpr he_lt1)
    rw [Real.log_rpow (by rw [hbase]; exact div_pos hnum_pos (by linarith)), hbase,
      Real.log_div hnum_pos.ne' (by linarith : a ≠ 0),
      log_one_sub_exp_div_eq_integral ht (by nlinarith), mul_div_cancel_right₀ a ht.ne',
      (show a - 1 = α by simp [a])]; field_simp [hα.ne', hloga.ne']
  have hlogM : (α / Real.log a) * Real.log (powerMean (p : ℝ) (Real.exp (-t)) 1) =
      (∫ u in (p * t)..(2 * p * t), (u / (Real.exp u - 1)) / u) /
        Real.log (2 * p * t / (p * t)) - 1 := by
    rw [powerMean_coe_of_ne_zero hp_pos.ne' (Real.exp_pos (-t)) zero_lt_one]
    have hpt : 0 < p * t := mul_pos hp_pos ht
    have h1ep : 0 < 1 - Real.exp (-(p * t)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpt))
    have hbase : (Real.exp (-t) ^ p + (1 : ℝ) ^ p) / 2 =
        ((1 - Real.exp (-(2 * p * t))) / (1 - Real.exp (-(p * t)))) / 2 := by
      rw [Real.one_rpow, ← Real.exp_mul, show -t * p = -(p * t) by ring,
        show Real.exp (-(2 * p * t)) = (Real.exp (-(p * t))) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring]; field_simp [h1ep.ne']; ring
    have hnum_pos : 0 < (1 - Real.exp (-(2 * p * t))) / (1 - Real.exp (-(p * t))) :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by nlinarith)))) h1ep
    rw [show α / Real.log a = p / Real.log 2 by
        rw [hp_eq]; simp only [a]; field_simp [hloga.ne', hlog2.ne']; ring,
      Real.log_rpow (by rw [hbase]; exact div_pos hnum_pos two_pos), hbase,
      Real.log_div hnum_pos.ne' two_ne_zero, log_one_sub_exp_div_eq_integral hpt (by nlinarith),
      h2pt]; field_simp [hp_pos.ne', hlog2.ne']
  have hmean : (a * t - t) / Real.log (a * t / t) =
      (2 * p * t - p * t) / Real.log (2 * p * t / (p * t)) := by
    rw [mul_div_cancel_right₀ a ht.ne', h2pt, hp_eq]; field_simp [hloga.ne', hlog2.ne']; ring
  have hcont_h : ∀ {X Y : ℝ}, 0 < X → ContinuousOn (fun u ↦ u / (Real.exp u - 1)) (Icc X Y) :=
    fun hX u hu ↦ continuousWithinAt_id.div
      ((Real.continuous_exp.continuousAt.sub continuousAt_const).continuousWithinAt)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hX hu.1))).ne'
  have hfin : ∀ {U V : ℝ}, 0 < U → 0 < V →
      α / Real.log a * Real.log U ≤ α / Real.log a * Real.log V → y * U ≤ y * V :=
    fun hU hV hle ↦ mul_le_mul_of_nonneg_left ((Real.log_le_log_iff hU hV).mp
      ((mul_le_mul_iff_of_pos_left (div_pos hα hloga)).mp hle)) hy.le
  rw [hom_scale_right (radoMean_isPosAbstractMean _) hx hy,
    hom_scale_right (powerMean_isPosAbstractMean _) hx hy, hxy_exp]
  refine ⟨fun hαle1 ↦ ?_, fun hαge1 ↦ ?_⟩
  · obtain ⟨hp1, ha2p⟩ := (critExp_endpoints_order ha).1 (by linarith [lt_of_le_of_ne hαle1 hα1])
    rw [← hp_eq] at hp1 ha2p
    have hI := log_weighted_integral_convex_le (mul_pos hp_pos ht) (by nlinarith) (by nlinarith)
      (by nlinarith) (convexOn_div_exp_sub_one.subset
        (fun u hu ↦ lt_of_lt_of_le (mul_pos hp_pos ht) hu.1) (convex_Icc _ _))
      (hcont_h (mul_pos hp_pos ht)) hmean.symm
    exact hfin (radoMean_pos _ (Real.exp_pos _) zero_lt_one)
      (powerMean_pos _ (Real.exp_pos _) zero_lt_one) (by linarith [hlogR, hlogM, hI])
  · obtain ⟨hp1, h2pa⟩ := (critExp_endpoints_order ha).2
      (by linarith [lt_of_le_of_ne hαge1 (Ne.symm hα1)])
    rw [← hp_eq] at hp1 h2pa
    have hI := log_weighted_integral_convex_le ht (by nlinarith) (by nlinarith) (by nlinarith)
      (convexOn_div_exp_sub_one.subset (fun u hu ↦ lt_of_lt_of_le ht hu.1) (convex_Icc _ _))
      (hcont_h ht) hmean
    exact hfin (powerMean_pos _ (Real.exp_pos _) zero_lt_one)
      (radoMean_pos _ (Real.exp_pos _) zero_lt_one) (by linarith [hlogR, hlogM, hI])
private lemma radoMean_vs_critExp_neg {α x y : ℝ} (hαm1 : -1 < α) (hα0 : α < 0)
    (hx : 0 < x) (hy : 0 < y) :
    (α ≤ -1 / 2 → powerMean (radoCritExp α : ℝ) x y ≤ radoMean (α : ℝ) x y) ∧
    (-1 / 2 ≤ α → radoMean (α : ℝ) x y ≤ powerMean (radoCritExp α : ℝ) x y) := by
  by_cases hxy : x = y
  · subst hxy; simp [powerMean_self _ hx, (radoMean_isPosAbstractMean _).unbiased hx]
  set a := α + 1; have ⟨ha0, ha1⟩ : 0 < a ∧ a < 1 := ⟨by linarith, by linarith⟩
  set a' := a⁻¹; set α' := a' - 1
  have ha'1 : 1 < a' := (one_lt_inv₀ ha0).mpr ha1; have hα' : 0 < α' := by linarith
  set z := (y / x) ^ a; have hz : 0 < z := Real.rpow_pos_of_pos (div_pos hy hx) a
  have hza' : z ^ a' = y / x := by
    simp only [z, a']
    rw [← Real.rpow_mul (div_pos hy hx).le, mul_inv_cancel₀ ha0.ne', Real.rpow_one]
  have hyx1 : y / x ≠ 1 := div_ne_one_of_ne (Ne.symm hxy)
  have hz1 : z ≠ 1 := fun h ↦ hyx1 (by rw [← hza', h, Real.one_rpow])
  have hdualR : radoMean (α : ℝ) 1 (y / x) = (radoMean (α' : ℝ) 1 z) ^ a' := by
    have ha'_eq : α' + 1 = a' := by simp [α']
    rw [← hza', radoMean_coe, radoMean_coe,
      Real.stolarskyMean_of_pos_ne ha0.ne' ha1.ne zero_lt_one (Real.rpow_pos_of_pos hz a')
        (by rw [hza']; exact hyx1.symm),
      Real.stolarskyMean_of_pos_ne (by linarith) (by linarith) zero_lt_one hz (Ne.symm hz1)]
    have hbase : ((z ^ a') ^ a - (1 : ℝ) ^ a) / (a * (z ^ a' - 1)) =
        ((z ^ a' - (1 : ℝ) ^ a') / (a' * (z - 1)))⁻¹ := by
      rw [Real.one_rpow, Real.one_rpow, ← Real.rpow_mul hz.le, inv_mul_cancel₀ ha0.ne',
        Real.rpow_one]
      have hza_ne : z ^ a' - 1 ≠ 0 := by rw [hza']; exact sub_ne_zero.mpr hyx1
      simp only [a']; field_simp [ha0.ne', sub_ne_zero.mpr hz1, hza_ne]
    have hpos : 0 < (z ^ a' - (1 : ℝ) ^ a') / (a' * (z - 1)) := by
      have h := (Real.stolarskyMean_rpow_sub_one (by linarith : α' + 1 ≠ 0)
        (by linarith : α' + 1 ≠ 1) zero_lt_one hz (Ne.symm hz1)).1
      rwa [ha'_eq] at h
    rw [ha'_eq, hbase, Real.inv_rpow hpos.le,
      show 1 / (a - 1) = -(1 / (a' - 1) * a') by
        simp only [a']
        field_simp [ha0.ne', sub_ne_zero.mpr ha1.ne, sub_ne_zero.mpr ha'1.ne']; ring,
      Real.rpow_neg hpos.le, inv_inv, Real.rpow_mul hpos.le]
  have hp_rel : radoCritExp α' = radoCritExp α * a' := by
    rw [radoCritExp_of_ne_zero hα'.ne', radoCritExp_of_ne_zero hα0.ne,
      show (1 : ℝ) + α' = a⁻¹ by simp [α', a'], show (1 : ℝ) + α = a by simp only [a]; ring,
      Real.log_inv, show α = a - 1 by simp only [a]; ring]
    simp only [α', a']; field_simp [ha0.ne', (Real.log_neg ha0 ha1).ne]; ring
  have hp_pos := radoCritExp_pos hαm1
  have hdualM : powerMean (radoCritExp α : ℝ) 1 (y / x) =
      (powerMean (radoCritExp α' : ℝ) 1 z) ^ a' := by
    rw [← hza', powerMean_coe_of_ne_zero hp_pos.ne' zero_lt_one (Real.rpow_pos_of_pos hz a'),
      powerMean_coe_of_ne_zero (radoCritExp_pos (by linarith : -1 < α')).ne' zero_lt_one hz,
      Real.one_rpow, Real.one_rpow, ← Real.rpow_mul hz.le, mul_comm a' _, ← hp_rel,
      ← Real.rpow_mul (div_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hz _)) two_pos).le]
    congr 1; rw [hp_rel]; field_simp [hp_pos.ne', ha0.ne']
  rw [hom_scale_left (radoMean_isPosAbstractMean _) hx hy,
    hom_scale_left (powerMean_isPosAbstractMean _) hx hy, hdualM, hdualR]
  refine ⟨fun hle ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (powerMean_pos _ zero_lt_one hz).le ((radoMean_vs_critExp_pos hα' zero_lt_one hz).2
        (by have : (2 : ℝ) ≤ a' := (le_inv_comm₀ zero_lt_two ha0).mpr (by linarith); linarith))
      (by linarith)) hx.le,
    fun hge ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (radoMean_pos _ zero_lt_one hz).le ((radoMean_vs_critExp_pos hα' zero_lt_one hz).1
        (by have : a' ≤ 2 := (inv_le_comm₀ ha0 zero_lt_two).mpr (by linarith); linarith))
      (by linarith)) hx.le⟩
end CriticalExponentComparison

/-! ### 5. Five-Interval Sharp Power-Mean Bounds and Sharpness -/
section TheoremTwoAndSharpness
/-- Sharp two-sided power-mean bounds for $\alpha \in (-\infty, -2]$:
$M_{(\alpha + 2)/3} \le R_\alpha \le M_0$. -/
theorem radoMean_bounds_le_neg_two {α x y : ℝ} (hα : α ≤ -2) (hx : 0 < x) (hy : 0 < y) :
    powerMean (((α + 2) / 3 : ℝ) : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤ powerMean (0 : EReal) x y :=
  ⟨powerMean_lin_le_radoMean_of_ne_zero hx hy (by linarith) (Or.inl hα), by
    rw [← radoMean_neg_two hx hy]; exact radoMean_mono_order (EReal.coe_le_coe_iff.mpr hα) hx hy⟩

/-- Sharp two-sided power-mean bounds for $\alpha \in [-2, -1]$:
$M_0 \le R_\alpha \le M_{(\alpha + 2)/3}$. -/
theorem radoMean_bounds_neg_two_neg_one {α x y : ℝ} (hα1 : -2 ≤ α) (hα2 : α ≤ -1)
    (hx : 0 < x) (hy : 0 < y) :
    powerMean (0 : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤ powerMean (((α + 2) / 3 : ℝ) : EReal) x y :=
  ⟨by
     rw [← radoMean_neg_two hx hy]; exact radoMean_mono_order (EReal.coe_le_coe_iff.mpr hα1) hx hy,
   radoMean_le_powerMean_lin hx hy (Or.inl ⟨hα1, by linarith⟩)⟩

/-- Sharp two-sided power-mean bounds for $\alpha \in (-1, -1/2]$:
$M_{\alpha \ln 2 / \ln(1 + \alpha)} \le R_\alpha \le M_{(\alpha + 2)/3}$. -/
theorem radoMean_bounds_neg_one_neg_half {α x y : ℝ} (hα1 : -1 < α) (hα2 : α ≤ -1 / 2)
    (hx : 0 < x) (hy : 0 < y) :
    powerMean (((α * Real.log 2 / Real.log (1 + α) : ℝ)) : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤ powerMean (((α + 2) / 3 : ℝ) : EReal) x y := by
  rw [← radoCritExp_of_ne_zero (by linarith)]
  exact ⟨(radoMean_vs_critExp_neg hα1 (by linarith) hx hy).1 hα2,
    radoMean_le_powerMean_lin hx hy (Or.inl ⟨by linarith, hα2⟩)⟩

/-- Sharp two-sided power-mean bounds for $\alpha \in [-1/2, 1)$ with $\alpha \neq 0$:
$M_{(\alpha + 2)/3} \le R_\alpha \le M_{\alpha \ln 2 / \ln(1 + \alpha)}$. -/
theorem radoMean_bounds_neg_half_one {α x y : ℝ} (hα1 : -1 / 2 ≤ α) (hα2 : α < 1) (hα0 : α ≠ 0)
    (hx : 0 < x) (hy : 0 < y) :
    powerMean (((α + 2) / 3 : ℝ) : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤
        powerMean (((α * Real.log 2 / Real.log (1 + α) : ℝ)) : EReal) x y := by
  rw [← radoCritExp_of_ne_zero hα0]
  refine ⟨powerMean_lin_le_radoMean_of_ne_zero hx hy hα0 (Or.inr ⟨hα1, hα2.le⟩), ?_⟩
  rcases lt_or_gt_of_ne hα0 with hneg | hpos
  · exact (radoMean_vs_critExp_neg (by linarith) hneg hx hy).2 hα1
  · exact (radoMean_vs_critExp_pos hpos hx hy).1 hα2.le

/-- Sharp two-sided power-mean bounds for the identric mean ($\alpha = 0$):
$M_{2/3}(x, y) \le I(x, y) = R_0(x, y) \le M_{\ln 2}(x, y)$. -/
theorem identricMean_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean ((2 / 3 : ℝ) : EReal) x y ≤ Real.identricMean x y ∧
      Real.identricMean x y ≤ powerMean ((Real.log 2 : ℝ) : EReal) x y := by
  constructor
  · have hlin : Tendsto (fun t : ℝ ↦ (t + 2) / 3) (𝓝[<] 0) (𝓝 (2 / 3 : ℝ)) := by
      simpa [show ((0 : ℝ) + 2) / 3 = 2 / 3 by norm_num] using
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t + 2) / 3) 0).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 0))
    refine le_of_tendsto
      ((continuousAt_powerMean_of_ne_zero (by norm_num : (2 / 3 : ℝ) ≠ 0) hx hy).tendsto.comp
        hlin) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
    refine le_trans (radoMean_bounds_neg_half_one ht.1.le (by linarith [ht.2]) ht.2.ne hx hy).1 ?_
    rw [← radoMean_zero, ← EReal.coe_zero]
    exact radoMean_mono_order (EReal.coe_le_coe_iff.mpr ht.2.le) hx hy
  · refine ge_of_tendsto
      ((continuousAt_powerMean_of_ne_zero (Real.log_pos one_lt_two).ne' hx hy).tendsto.comp
        (tendsto_radoCritExp_zero.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    dsimp only [Function.comp_apply]; rw [radoCritExp_of_ne_zero ht.1.ne']
    refine le_trans ?_ (radoMean_bounds_neg_half_one (by linarith [ht.1]) ht.2 ht.1.ne' hx hy).2
    rw [← radoMean_zero, ← EReal.coe_zero]
    exact radoMean_mono_order (EReal.coe_le_coe_iff.mpr ht.1.le) hx hy

/-- Unified sharp two-sided power-mean bounds for $\alpha \in [-1/2, 1)$ (including $\alpha = 0$):
$M_{(\alpha + 2)/3} \le R_\alpha \le M_{p_2(\alpha)}$. -/
theorem radoMean_bounds_neg_half_one_all {α x y : ℝ} (hα1 : -1 / 2 ≤ α) (hα2 : α < 1)
    (hx : 0 < x) (hy : 0 < y) :
    powerMean (((α + 2) / 3 : ℝ) : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤ powerMean ((radoCritExp α : ℝ) : EReal) x y := by
  by_cases hα0 : α = 0
  · subst hα0; rw [EReal.coe_zero, radoMean_zero, radoCritExp_zero,
      show ((0 : ℝ) + 2) / 3 = 2 / 3 by norm_num]; exact identricMean_bounds hx hy
  · rw [radoCritExp_of_ne_zero hα0]; exact radoMean_bounds_neg_half_one hα1 hα2 hα0 hx hy

/-- Sharp two-sided power-mean bounds for $\alpha \in [1, \infty)$:
$M_{\alpha \ln 2 / \ln(1 + \alpha)} \le R_\alpha \le M_{(\alpha + 2)/3}$. -/
theorem radoMean_bounds_ge_one {α x y : ℝ} (hα : 1 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    powerMean (((α * Real.log 2 / Real.log (1 + α) : ℝ)) : EReal) x y ≤ radoMean (α : ℝ) x y ∧
      radoMean (α : ℝ) x y ≤ powerMean (((α + 2) / 3 : ℝ) : EReal) x y := by
  rw [← radoCritExp_of_ne_zero (by linarith)]
  exact ⟨(radoMean_vs_critExp_pos (by linarith) hx hy).2 hα,
    radoMean_le_powerMean_lin hx hy (Or.inr hα)⟩

/-- Endpoint identity at $\alpha = +\infty$: $R_{+\infty} = M_{+\infty}$. -/
theorem radoMean_top_eq_powerMean_top (x y : ℝ) : radoMean ⊤ x y = powerMean ⊤ x y := by
  rw [radoMean_top, powerMean_top]

private lemma exists_avoid_right {a δ : ℝ} (hδ : 0 < δ) :
    ∃ b, a < b ∧ b ≤ a + δ ∧ b ≠ -1 ∧ b ≠ 0 := by
  by_cases h1 : a + δ / 3 = -1 ∨ a + δ / 3 = 0
  · by_cases h2 : a + 2 * δ / 3 = -1 ∨ a + 2 * δ / 3 = 0
    · rcases h1 with _ | _ <;> rcases h2 with _ | _ <;>
        exact ⟨a + δ, by linarith, le_rfl, by linarith, by linarith⟩
    · push Not at h2; exact ⟨a + 2 * δ / 3, by linarith, by linarith, h2.1, h2.2⟩
  · push Not at h1; exact ⟨a + δ / 3, by linarith, by linarith, h1.1, h1.2⟩

private lemma tendsto_log_mono_nhdsNE {f g : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hf : Tendsto (fun t ↦ Real.log (f t) / t ^ 2) (𝓝[≠] 0) (𝓝 L₁))
    (hg : Tendsto (fun t ↦ Real.log (g t) / t ^ 2) (𝓝[≠] 0) (𝓝 L₂))
    (hpos : ∀ t, |t| < 1 → 0 < f t) (hle : ∀ t, |t| < 1 → f t ≤ g t) : L₁ ≤ L₂ :=
  le_of_tendsto_of_tendsto hf hg (eventually_abs_lt_one_nhdsNE.mono fun t ht ↦
    div_le_div_of_nonneg_right (Real.log_le_log (hpos t ht) (hle t ht)) (sq_nonneg t))

/-- Local sharpness via $t \to 0$: $M_p \le R_\alpha$ implies $p \le (\alpha + 2)/3$. -/
theorem powerMean_le_radoMean_imp_le_lin {p α : ℝ}
    (h : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → powerMean (p : ℝ) x y ≤ radoMean (α : ℝ) x y) :
    p ≤ (α + 2) / 3 := by
  by_contra hlt; push Not at hlt
  set δ := (p - (α + 2) / 3) / 4; have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨p', hp'1, hp'2, _, hp'0⟩ := exists_avoid_right (a := p - δ) (half_pos hδ)
  obtain ⟨α', hα'1, hα'2, hα'm1, hα'0⟩ := exists_avoid_right (a := α) hδ
  have hlim := tendsto_log_mono_nhdsNE (tendsto_log_powerMean_div_sq hp'0)
    (tendsto_log_radoMean_div_sq hα'm1 hα'0)
    (fun _ ht ↦ powerMean_pos _ (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2]))
    (fun t ht ↦
      have h1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
      have h2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
      le_trans (powerMean_mono_order (EReal.coe_le_coe_iff.mpr (by linarith)) h1 h2)
        (le_trans (h h1 h2) (radoMean_mono_order (EReal.coe_le_coe_iff.mpr hα'1.le) h1 h2)))
  simp only [δ] at hp'1 hα'2; linarith

/-- Local sharpness via $t \to 0$: $R_\alpha \le M_p$ implies $(\alpha + 2)/3 \le p$. -/
theorem radoMean_le_powerMean_imp_lin_le {p α : ℝ}
    (h : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → radoMean (α : ℝ) x y ≤ powerMean (p : ℝ) x y) :
    (α + 2) / 3 ≤ p := by
  by_contra hlt; push Not at hlt
  set δ := ((α + 2) / 3 - p) / 4; have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨p', hp'1, hp'2, _, hp'0⟩ := exists_avoid_right (a := p) hδ
  obtain ⟨α', hα'1, hα'2, hα'm1, hα'0⟩ := exists_avoid_right (a := α - δ) (half_pos hδ)
  have hlim := tendsto_log_mono_nhdsNE (tendsto_log_radoMean_div_sq hα'm1 hα'0)
    (tendsto_log_powerMean_div_sq hp'0)
    (fun _ ht ↦ radoMean_pos _ (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2]))
    (fun t ht ↦
      have h1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
      have h2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
      le_trans (radoMean_mono_order (EReal.coe_le_coe_iff.mpr (by linarith)) h1 h2)
        (le_trans (h h1 h2) (powerMean_mono_order (EReal.coe_le_coe_iff.mpr hp'1.le) h1 h2)))
  simp only [δ] at hp'2 hα'1; linarith

private lemma tendsto_powerMean_nhdsGT_zero_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ powerMean (p : ℝ) x 1) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (-(1 / p)))) := by
  have hbase : Tendsto (fun x : ℝ ↦ (x ^ p + (1 : ℝ) ^ p) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa [Real.zero_rpow hp.ne', Real.one_rpow] using
      ((((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).add
        (tendsto_const_nhds (x := (1 : ℝ) ^ p))).div_const 2
  have hpow := hbase.rpow_const (p := 1 / p) (Or.inl (by norm_num))
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two] at hpow
  exact hpow.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
    (powerMean_coe_of_ne_zero hp.ne' hx zero_lt_one).symm)
private lemma tendsto_powerMean_nhdsGT_zero_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    Tendsto (fun x : ℝ ↦ powerMean (p : ℝ) x 1) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (eventually_nhdsWithin_of_forall fun x hx ↦ (powerMean_pos _ hx zero_lt_one).le)
    (eventually_nhdsWithin_of_forall fun x hx ↦
      powerMean_mono_order (EReal.coe_le_coe_iff.mpr hp) hx zero_lt_one)
    ((by simpa using (by fun_prop : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x * 1)) 0).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
      Tendsto (fun x : ℝ ↦ Real.sqrt (x * 1)) (𝓝[>] 0) (𝓝 0)).congr fun x ↦ by
        simp [EReal.coe_zero, powerMean_zero])
private lemma tendsto_radoMean_nhdsGT_zero_of_gt_neg_one {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    Tendsto (fun x : ℝ ↦ radoMean (α : ℝ) x 1) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-(1 / radoCritExp α)))) := by
  have hlim_eq : ((1 + α)⁻¹) ^ (1 / α) = (2 : ℝ) ^ (-(1 / radoCritExp α)) := by
    rw [radoCritExp_of_ne_zero hα0, Real.rpow_def_of_pos (inv_pos.mpr (by linarith)),
      Real.rpow_def_of_pos two_pos, Real.log_inv]; congr 1
    have hloga : Real.log (1 + α) ≠ 0 := (lt_or_gt_of_ne hα0).elim
      (fun hn ↦ (Real.log_neg (by linarith) (by linarith)).ne)
      (fun hp ↦ (Real.log_pos (by linarith)).ne')
    field_simp [hα0, (Real.log_pos one_lt_two).ne', hloga]
  rw [← hlim_eq]; have ha : 0 < α + 1 := by linarith
  have hnum : Tendsto (fun x : ℝ ↦ (1 : ℝ) ^ (α + 1) - x ^ (α + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.one_rpow, Real.zero_rpow ha.ne'] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((Real.continuous_rpow_const ha.le).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
  have hden : Tendsto (fun x : ℝ ↦ (α + 1) * (1 - x)) (𝓝[>] 0) (𝓝 (α + 1)) := by
    simpa using (by fun_prop : ContinuousAt (fun x : ℝ ↦ (α + 1) * (1 - x)) 0).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hq : Tendsto (fun x : ℝ ↦ ((1 : ℝ) ^ (α + 1) - x ^ (α + 1)) / ((α + 1) * (1 - x)))
      (𝓝[>] 0) (𝓝 ((1 + α)⁻¹)) := by
    simpa [one_div, add_comm] using (hnum.div hden ha.ne').congr fun x ↦ Pi.div_apply _ _ x
  refine (hq.rpow_const (p := 1 / α) (Or.inl (inv_pos.mpr (by linarith)).ne')).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [radoMean_coe, Real.stolarskyMean_of_pos_ne ha.ne' (by intro h; exact hα0 (by linarith))
    hx.1 zero_lt_one hx.2.ne, add_sub_cancel_right]
private lemma tendsto_radoMean_nhdsGT_zero_of_le_neg_one {α : ℝ} (hα : α ≤ -1) :
    Tendsto (fun x : ℝ ↦ radoMean (α : ℝ) x 1) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) - x) 0).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero'
    (eventually_nhdsWithin_of_forall fun x hx ↦ (radoMean_pos _ hx zero_lt_one).le)
    (eventually_nhdsWithin_of_forall fun x hx ↦
      radoMean_mono_order (EReal.coe_le_coe_iff.mpr hα) hx zero_lt_one)
    ((hnum.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      dsimp only [Function.comp_apply]
      rw [radoMean_neg_one, Real.logarithmicMean_of_pos_ne hx.1 zero_lt_one hx.2.ne,
        Real.log_one]; ring))
private lemma two_rpow_neg_inv_le_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (2 : ℝ) ^ (-(1 / p)) ≤ (2 : ℝ) ^ (-(1 / q)) ↔ p ≤ q := by
  rw [Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff, one_div_le_one_div hq hp]

/-- Complete sharpness of the lower power-mean exponent `radoLowerExp α`:
if $M_p \le R_\alpha$ on $(0, \infty)^2$, then $p \le \mathrm{radoLowerExp}(\alpha)$. -/
theorem powerMean_le_radoMean_imp_order_le {p α : ℝ}
    (h : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → powerMean (p : ℝ) x y ≤ radoMean (α : ℝ) x y) :
    p ≤ radoLowerExp α := by
  have hlin := powerMean_le_radoMean_imp_le_lin h
  have hcrit : -1 < α → α ≠ 0 → p ≤ radoCritExp α := fun hαm1 hα0 ↦
    (le_or_gt p 0).elim (fun hp0 ↦ le_trans hp0 (radoCritExp_pos hαm1).le) fun hp0 ↦
      (two_rpow_neg_inv_le_iff hp0 (radoCritExp_pos hαm1)).mp
        (le_of_tendsto_of_tendsto (tendsto_powerMean_nhdsGT_zero_of_pos hp0)
          (tendsto_radoMean_nhdsGT_zero_of_gt_neg_one hαm1 hα0)
          (eventually_nhdsWithin_of_forall fun x hx ↦ h hx zero_lt_one))
  rw [radoLowerExp_def]; split_ifs with h1 h2 h3 h4
  · exact hlin
  · by_contra hp; push Not at hp
    exact not_lt_of_ge (le_of_tendsto_of_tendsto (tendsto_powerMean_nhdsGT_zero_of_pos hp)
      (tendsto_radoMean_nhdsGT_zero_of_le_neg_one h2)
      (eventually_nhdsWithin_of_forall fun x hx ↦ h hx zero_lt_one))
      (Real.rpow_pos_of_pos two_pos _)
  · exact hcrit (not_le.mp h2) (by linarith)
  · exact hlin
  · exact hcrit (not_le.mp h2) (by linarith [not_lt.mp h4])

/-- Complete sharpness of the upper power-mean exponent `radoUpperExp α`:
if $R_\alpha \le M_p$ on $(0, \infty)^2$, then $\mathrm{radoUpperExp}(\alpha) \le p$. -/
theorem radoMean_le_powerMean_imp_le_order {p α : ℝ}
    (h : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → radoMean (α : ℝ) x y ≤ powerMean (p : ℝ) x y) :
    radoUpperExp α ≤ p := by
  have hlin := radoMean_le_powerMean_imp_lin_le h
  have hcrit : ∀ {β : ℝ}, -1 < β → β ≠ 0 →
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → radoMean (β : ℝ) x y ≤ powerMean (p : ℝ) x y) →
      radoCritExp β ≤ p := fun hβm1 hβ0 hβ ↦ (le_or_gt p 0).elim
    (fun hp0 ↦ absurd
      (le_of_tendsto_of_tendsto (tendsto_radoMean_nhdsGT_zero_of_gt_neg_one hβm1 hβ0)
        (tendsto_powerMean_nhdsGT_zero_of_nonpos hp0)
        (eventually_nhdsWithin_of_forall fun x hx ↦ hβ hx zero_lt_one))
      (not_le_of_gt (Real.rpow_pos_of_pos two_pos _)))
    fun hp0 ↦ (two_rpow_neg_inv_le_iff (radoCritExp_pos hβm1) hp0).mp
      (le_of_tendsto_of_tendsto (tendsto_radoMean_nhdsGT_zero_of_gt_neg_one hβm1 hβ0)
        (tendsto_powerMean_nhdsGT_zero_of_pos hp0)
        (eventually_nhdsWithin_of_forall fun x hx ↦ hβ hx zero_lt_one))
  rw [radoUpperExp_def]; split_ifs with h1 h2 h3
  · by_contra hp; push Not at hp
    set C := (2 : ℝ) ^ (-(1 / p)); have hC : 0 < C := Real.rpow_pos_of_pos two_pos _
    set y := 2 + C ^ (-α) / (-(α + 1))
    have hy1 : 1 < y := by
      have := div_pos (Real.rpow_pos_of_pos hC (-α)) (by linarith : 0 < -(α + 1))
      simp only [y]; linarith
    have hy0 : 0 < y := lt_trans zero_lt_one hy1
    have hMlt : powerMean (p : ℝ) 1 y < C := by
      rw [powerMean_coe_of_ne_zero hp.ne zero_lt_one hy0, Real.one_rpow]
      have hlt := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [Real.rpow_pos_of_pos hy0 p] : (1 / 2 : ℝ) < (1 + y ^ p) / 2)
        (one_div_neg.mpr hp)
      rwa [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two] at hlt
    have hRgt : C < radoMean (α : ℝ) 1 y := by
      have ha_neg : α + 1 < 0 := by linarith
      have hbase_lt : (y ^ (α + 1) - (1 : ℝ) ^ (α + 1)) / ((α + 1) * (y - 1)) < C ^ α := by
        rw [Real.one_rpow, show (y ^ (α + 1) - 1) / ((α + 1) * (y - 1)) =
            (1 - y ^ (α + 1)) / ((-(α + 1)) * (y - 1)) by
            field_simp [ha_neg.ne, (sub_pos.mpr hy1).ne']; ring,
          div_lt_iff₀ (mul_pos (by linarith) (sub_pos.mpr hy1))]
        have hgt : C ^ (-α) < (-(α + 1)) * (y - 1) := by
          rw [show y - 1 = 1 + C ^ (-α) / (-(α + 1)) by simp only [y]; ring,
            mul_add, mul_div_cancel₀ _ (by linarith)]; linarith
        have hmul : C ^ α * C ^ (-α) = 1 := by
          rw [← Real.rpow_add hC, add_neg_cancel, Real.rpow_zero]
        nlinarith [Real.rpow_pos_of_pos hC α, Real.rpow_pos_of_pos hy0 (α + 1)]
      rw [radoMean_coe,
        Real.stolarskyMean_of_pos_ne ha_neg.ne (by linarith) zero_lt_one hy0 hy1.ne,
        add_sub_cancel_right]
      have hr := Real.rpow_lt_rpow_of_neg (Real.stolarskyMean_rpow_sub_one ha_neg.ne (by linarith)
        zero_lt_one hy0 hy1.ne).1 hbase_lt (one_div_neg.mpr (by linarith : α < 0))
      rwa [← Real.rpow_mul hC.le, mul_one_div_cancel (by linarith : α ≠ 0), Real.rpow_one] at hr
    linarith [h zero_lt_one hy0]
  · exact hlin
  · by_cases hα0 : α = 0
    · subst hα0; rw [radoCritExp_zero]
      refine le_of_tendsto
        (tendsto_radoCritExp_zero.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
      exact hcrit (by linarith [ht.1]) ht.2.ne fun x y hx hy ↦
        le_trans (radoMean_mono_order (EReal.coe_le_coe_iff.mpr ht.2.le) hx hy) (h hx hy)
    · exact hcrit (by linarith [not_le.mp h2]) hα0 h
  · exact hlin

/-- Complete characterization of lower power-mean bounds for finite Rado means:
$M_p \le R_\alpha$ on $(0, \infty)^2$ iff $p \le \mathrm{radoLowerExp}(\alpha)$. -/
theorem powerMean_le_radoMean_iff (p α : ℝ) :
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → powerMean (p : ℝ) x y ≤ radoMean (α : ℝ) x y) ↔
      p ≤ radoLowerExp α := by
  refine ⟨powerMean_le_radoMean_imp_order_le, fun hp x y hx hy ↦
    le_trans (powerMean_mono_order (EReal.coe_le_coe_iff.mpr hp) hx hy) ?_⟩
  rw [radoLowerExp_def]; split_ifs with h1 h2 h3 h4
  · exact (radoMean_bounds_le_neg_two h1 hx hy).1
  · rw [EReal.coe_zero]; exact (radoMean_bounds_neg_two_neg_one (not_le.mp h1).le h2 hx hy).1
  · rw [radoCritExp_of_ne_zero (by linarith)]
    exact (radoMean_bounds_neg_one_neg_half (not_le.mp h2) h3 hx hy).1
  · exact (radoMean_bounds_neg_half_one_all (not_le.mp h3).le h4 hx hy).1
  · rw [radoCritExp_of_ne_zero (by linarith [not_lt.mp h4])]
    exact (radoMean_bounds_ge_one (not_lt.mp h4) hx hy).1

/-- Complete characterization of upper power-mean bounds for finite Rado means:
$R_\alpha \le M_p$ on $(0, \infty)^2$ iff $\mathrm{radoUpperExp}(\alpha) \le p$. -/
theorem radoMean_le_powerMean_iff (α p : ℝ) :
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → radoMean (α : ℝ) x y ≤ powerMean (p : ℝ) x y) ↔
      radoUpperExp α ≤ p := by
  refine ⟨radoMean_le_powerMean_imp_le_order, fun hp x y hx hy ↦
    le_trans ?_ (powerMean_mono_order (EReal.coe_le_coe_iff.mpr hp) hx hy)⟩
  rw [radoUpperExp_def]; split_ifs with h1 h2 h3
  · rw [EReal.coe_zero]; exact (radoMean_bounds_le_neg_two h1 hx hy).2
  · exact radoMean_le_powerMean_lin hx hy (Or.inl ⟨(not_le.mp h1).le, h2⟩)
  · exact (radoMean_bounds_neg_half_one_all (not_le.mp h2).le h3 hx hy).2
  · exact (radoMean_bounds_ge_one (not_lt.mp h3) hx hy).2
end TheoremTwoAndSharpness

/-! ### 6. Intersection of Power Mean and Rado Mean Scales -/
section TheoremOne
/-- Counterexample disproving $M_{1/2} = R_{1/2}$: at $(1, 4)$,
$M_{1/2}(1, 4) = 9/4$ whereas $R_{1/2}(1, 4) = 196/81$. -/
theorem rado_intersection_counterexample :
    powerMean ((1 / 2 : ℝ) : EReal) 1 4 = 9 / 4 ∧
      radoMean ((1 / 2 : ℝ) : EReal) 1 4 = 196 / 81 ∧
      powerMean ((1 / 2 : ℝ) : EReal) 1 4 ≠ radoMean ((1 / 2 : ℝ) : EReal) 1 4 := by
  have hM : powerMean ((1 / 2 : ℝ) : EReal) 1 4 = 9 / 4 := by
    rw [powerMean_one_half, semiQuadMean_def, Real.sqrt_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hR : radoMean ((1 / 2 : ℝ) : EReal) 1 4 = 196 / 81 := by
    rw [radoMean_coe, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      Real.stolarskyMean_of_pos_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by
        norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      Real.one_rpow, show (1 : ℝ) / ((3 / 2 : ℝ) - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  exact ⟨hM, hR, by rw [hM, hR]; norm_num⟩

private lemma radoCritExp_eq_lin_iff {q : ℝ} (hq : -1 < q) :
    radoCritExp q = (q + 2) / 3 ↔ q = -1 / 2 ∨ q = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl
    · rw [radoCritExp_neg_half]; norm_num
    · rw [radoCritExp_one]; norm_num⟩
  by_cases hq0 : q = 0
  · subst hq0; rw [radoCritExp_zero] at heq; linarith [Real.log_two_gt_d9]
  rw [radoCritExp_of_ne_zero hq0] at heq
  have hlog_ne : Real.log (1 + q) ≠ 0 := (lt_or_gt_of_ne hq0).elim
    (fun hn ↦ (Real.log_neg (by linarith) (by linarith)).ne)
    (fun hp ↦ (Real.log_pos (by linarith)).ne')
  let f : ℝ → ℝ := fun x ↦ (x + 2) * Real.log (1 + x) - 3 * x * Real.log 2
  have hfq : f q = 0 := by field_simp [hlog_ne] at heq; simp only [f]; linarith
  have hd1 : ∀ x ∈ Ioi (-1 : ℝ), HasDerivAt f
      (Real.log (1 + x) + 1 + (1 + x)⁻¹ - 3 * Real.log 2) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    refine (hasDerivAt_sub' (hasDerivAt_mul' ((hasDerivAt_id x).add_const 2)
      (((hasDerivAt_id x).const_add 1).log h1x.ne'))
      (((hasDerivAt_id x).const_mul 3).mul_const (Real.log 2))).congr_deriv ?_
    dsimp only [id_eq]; field_simp [h1x.ne']; ring
  have hd2 : ∀ x ∈ Ioi (-1 : ℝ), HasDerivAt
      (fun y ↦ Real.log (1 + y) + 1 + (1 + y)⁻¹ - 3 * Real.log 2) (x / (1 + x) ^ 2) x :=
    fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      have ha : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      refine ((hasDerivAt_add' ((ha.log h1x.ne').add_const 1)
        ((hasDerivAt_inv h1x.ne').comp x ha)).sub_const (3 * Real.log 2)).congr_deriv ?_
      field_simp [h1x.ne']; ring
  have hf_mh : f (-1 / 2) = 0 := by
    simp only [f, show (1 : ℝ) + -1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have ⟨hf0, hf1⟩ : f 0 = 0 ∧ f 1 = 0 := ⟨by simp [f], by simp only [f]; norm_num⟩
  rcases lt_or_gt_of_ne hq0 with hqneg | hqpos
  · have hconv : StrictConvexOn ℝ (Ioc (-1) 0) (-f) := strictConvexOn_of_hasDeriv2_pos
      (convex_Ioc (-1) 0) (fun x hx ↦ (hd1 x hx.1).neg)
      (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hd2 x hx.1).neg)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact neg_pos.mpr (div_neg_of_neg_of_pos hx.2 (sq_pos_of_pos (by linarith [hx.1]))))
    rcases lt_trichotomy q (-1 / 2) with hlt | rfl | hgt
    · exact False.elim (strictConvexOn_not_three_zeros hconv ⟨hq, hqneg.le⟩
        ⟨by norm_num, le_rfl⟩ hlt (by norm_num) (by simp [hfq]) (by simp [hf_mh]) (by simp [hf0]))
    · exact Or.inl rfl
    · exact False.elim (strictConvexOn_not_three_zeros hconv ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, le_rfl⟩ hgt hqneg (by simp [hf_mh]) (by simp [hfq]) (by simp [hf0]))
  · have hconv := strictConvexOn_of_hasDeriv2_pos (convex_Ici 0)
      (fun x hx ↦ hd1 x (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Set.mem_Ici.mp hx)))
      (fun x hx ↦ by
        rw [interior_Ici] at hx; exact hd2 x (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx])))
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact div_pos hx (sq_pos_of_pos (by linarith [Set.mem_Ioi.mp hx])))
    rcases lt_trichotomy q 1 with hlt | rfl | hgt
    · exact (strictConvexOn_not_three_zeros hconv le_rfl (by norm_num) hqpos hlt hf0 hfq hf1).elim
    · exact Or.inr rfl
    · exact (strictConvexOn_not_three_zeros hconv le_rfl hqpos.le zero_lt_one hgt
        hf0 hf1 hfq).elim

/-- Rado's intersection theorem (repaired from $M_{1/2} = R_{1/2}$ to $M_{1/2} = R_{-1/2}$):
the power mean scale $M_\alpha$ and Rado mean scale $R_\beta$ coincide on $(0, \infty)^2$ if and
only if $(\alpha, \beta)$ is one of the five pairs $(-\infty, -\infty)$, $(0, -2)$, $(1/2, -1/2)$,
$(1, 1)$, or $(+\infty, +\infty)$. -/
theorem powerMean_eq_radoMean_iff (α β : EReal) :
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → powerMean α x y = radoMean β x y) ↔
      (α = ⊥ ∧ β = ⊥) ∨ (α = 0 ∧ β = ((-2 : ℝ) : EReal)) ∨
      (α = ((1 / 2 : ℝ) : EReal) ∧ β = ((-1 / 2 : ℝ) : EReal)) ∨
      (α = ((1 : ℝ) : EReal) ∧ β = ((1 : ℝ) : EReal)) ∨ (α = ⊤ ∧ β = ⊤) := by
  constructor
  · intro h; have h4 : (0 : ℝ) < 4 := by norm_num
    cases α with
    | bot => cases β with
      | bot => exact Or.inl ⟨rfl, rfl⟩
      | top => have h14 := h zero_lt_one h4; simp at h14
      | coe q => linarith [h zero_lt_one h4, powerMean_bot 1 4, radoMean_coe q 1 4,
          Real.min_lt_stolarskyMean (q + 1) zero_lt_one h4 (by norm_num)]
    | top => cases β with
      | bot => have h14 := h zero_lt_one h4; simp at h14
      | top => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | coe q => linarith [h zero_lt_one h4, powerMean_top 1 4, radoMean_coe q 1 4,
          Real.stolarskyMean_lt_max (q + 1) zero_lt_one h4 (by norm_num)]
    | coe p => cases β with
      | bot => linarith [h zero_lt_one h4, radoMean_bot 1 4,
          min_lt_powerMean p zero_lt_one h4 (by norm_num)]
      | top => linarith [h zero_lt_one h4, radoMean_top 1 4,
          powerMean_lt_max p zero_lt_one h4 (by norm_num)]
      | coe q =>
        have hle := powerMean_le_radoMean_imp_order_le fun x y hx hy ↦ (h hx hy).le
        have hge := radoMean_le_powerMean_imp_le_order fun x y hx hy ↦ (h hx hy).ge
        have hlo := powerMean_le_radoMean_imp_le_lin ((powerMean_le_radoMean_iff _ q).mpr le_rfl)
        have hhi := radoMean_le_powerMean_imp_lin_le ((radoMean_le_powerMean_iff q _).mpr le_rfl)
        have heq_lu : radoLowerExp q = radoUpperExp q := by linarith
        have hp_eq : p = (q + 2) / 3 := by linarith
        have hq_case : q = -2 ∨ q = -1 / 2 ∨ q = 1 := by
          rw [radoLowerExp_def, radoUpperExp_def] at heq_lu
          split_ifs at heq_lu with h1 h2 h3 h4 <;>
            first | linarith | exact Or.inl (by linarith) |
              exact Or.inr ((radoCritExp_eq_lin_iff (not_le.mp h2)).mp (by linarith))
        rcases hq_case with rfl | rfl | rfl
        · rw [show p = 0 by linarith]; exact Or.inr (Or.inl ⟨EReal.coe_zero, rfl⟩)
        · rw [show p = 1 / 2 by linarith]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [show p = 1 by linarith]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact fun _ _ _ _ ↦ by rw [powerMean_bot, radoMean_bot]
    · exact fun _ _ hx hy ↦ (radoMean_neg_two hx hy).symm
    · exact fun _ _ hx hy ↦ (radoMean_neg_half hx hy).symm
    · exact fun _ _ hx hy ↦ (radoMean_one hx hy).symm
    · exact fun _ _ _ _ ↦ by rw [powerMean_top, radoMean_top]
end TheoremOne

/-! ### 7. Corollaries: Logarithmic Mean, Identric Mean, and Lagrange MVT -/
section Corollaries
/-- Bunyakovskii's inequality for the logarithmic mean:
$M_0(x, y) \le L(x, y) \le M_1(x, y)$. -/
theorem logarithmicMean_bounds_bunyakovskii {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean (0 : EReal) x y ≤ Real.logarithmicMean x y ∧
      Real.logarithmicMean x y ≤ powerMean ((1 : ℝ) : EReal) x y := by
  have h := radoMean_bounds_neg_two_neg_one (by norm_num : (-2 : ℝ) ≤ -1) le_rfl hx hy
  rw [radoMean_neg_one] at h
  exact ⟨h.1, le_trans h.2 (powerMean_mono_order (EReal.coe_le_coe_iff.mpr (by norm_num)) hx hy)⟩

/-- Rado's sharp inequality for the logarithmic mean:
$\sqrt{xy} \le L(x, y) \le \bigl((x^{1/3} + y^{1/3})/2\bigr)^3$. -/
theorem logarithmicMean_bounds_rado {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) ≤ Real.logarithmicMean x y ∧
      Real.logarithmicMean x y ≤ ((x ^ (1 / 3 : ℝ) + y ^ (1 / 3 : ℝ)) / 2) ^ (3 : ℝ) := by
  have h := radoMean_bounds_neg_two_neg_one (by norm_num : (-2 : ℝ) ≤ -1) le_rfl hx hy
  rwa [radoMean_neg_one, powerMean_zero, show ((-1 : ℝ) + 2) / 3 = 1 / 3 by norm_num,
    powerMean_coe_of_ne_zero (by norm_num), show (1 : ℝ) / (1 / 3) = 3 by norm_num] at h

/-- Sharpness of the power-mean orders $0$ and $1/3$ for the logarithmic mean. -/
theorem logarithmicMean_bounds_rado_sharp :
    (∀ p : ℝ, (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        powerMean (p : ℝ) x y ≤ Real.logarithmicMean x y) → p ≤ 0) ∧
    (∀ p : ℝ, (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        Real.logarithmicMean x y ≤ powerMean (p : ℝ) x y) → (1 / 3 : ℝ) ≤ p) :=
  ⟨fun p hp ↦ by
      simpa [radoLowerExp_def] using powerMean_le_radoMean_imp_order_le (p := p) (α := -1)
        fun x y hx hy ↦ by rw [radoMean_neg_one]; exact hp hx hy,
   fun p hp ↦ by
      have h := radoMean_le_powerMean_imp_le_order (p := p) (α := -1)
        fun x y hx hy ↦ by rw [radoMean_neg_one]; exact hp hx hy
      norm_num [radoUpperExp_def] at h; linarith⟩

/-- Bunyakovskii's inequality for the identric mean:
$M_0(x, y) \le I(x, y) \le M_1(x, y)$. -/
theorem identricMean_bounds_bunyakovskii {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean (0 : EReal) x y ≤ Real.identricMean x y ∧
      Real.identricMean x y ≤ powerMean ((1 : ℝ) : EReal) x y := by
  rw [← radoMean_zero, ← radoMean_neg_two hx hy, ← radoMean_one hx hy, ← EReal.coe_zero]
  exact ⟨radoMean_mono_order (EReal.coe_le_coe_iff.mpr (by norm_num)) hx hy,
    radoMean_mono_order (EReal.coe_le_coe_iff.mpr (by norm_num)) hx hy⟩

/-- Rado's sharp inequality for the identric mean (with the outer exponent $3/2$ for $M_{2/3}$):
$\bigl((x^{2/3} + y^{2/3})/2\bigr)^{3/2} \le I(x, y) \le
\bigl((x^{\ln 2} + y^{\ln 2})/2\bigr)^{1/\ln 2}$. -/
theorem identricMean_bounds_rado {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ)) / 2) ^ (3 / 2 : ℝ) ≤ Real.identricMean x y ∧
      Real.identricMean x y ≤
        ((x ^ Real.log 2 + y ^ Real.log 2) / 2) ^ (1 / Real.log 2) := by
  have h := identricMean_bounds hx hy
  rwa [powerMean_coe_of_ne_zero (by norm_num),
    powerMean_coe_of_ne_zero (Real.log_pos one_lt_two).ne',
    show (1 : ℝ) / (2 / 3) = 3 / 2 by norm_num] at h

/-- Sharpness of the power-mean orders $2/3$ and $\ln 2$ for the identric mean. -/
theorem identricMean_bounds_rado_sharp :
    (∀ p : ℝ, (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        powerMean (p : ℝ) x y ≤ Real.identricMean x y) → p ≤ 2 / 3) ∧
    (∀ p : ℝ, (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        Real.identricMean x y ≤ powerMean (p : ℝ) x y) → Real.log 2 ≤ p) :=
  ⟨fun p hp ↦ by
      have h := powerMean_le_radoMean_imp_order_le (p := p) (α := 0) fun x y hx hy ↦ by
        rw [EReal.coe_zero, radoMean_zero]; exact hp hx hy
      norm_num [radoLowerExp_def] at h; exact h,
   fun p hp ↦ by
      have h := radoMean_le_powerMean_imp_le_order (p := p) (α := 0) fun x y hx hy ↦ by
        rw [EReal.coe_zero, radoMean_zero]; exact hp hx hy
      norm_num [radoUpperExp_def] at h; exact h⟩

/-- Counterexample showing $\bigl((x^{2/3} + y^{2/3})/2\bigr)^{2/3}$ is neither $M_{2/3}(x, y)$
nor a lower bound for $I(x, y)$: at $(1/64, 1/8)$, both fail. -/
theorem identricMean_source_formula_counterexample :
    powerMean ((2 / 3 : ℝ) : EReal) (1 / 64) (1 / 8) ≠
        (((1 / 64 : ℝ) ^ (2 / 3 : ℝ) + (1 / 8 : ℝ) ^ (2 / 3 : ℝ)) / 2) ^ (2 / 3 : ℝ) ∧
      Real.identricMean (1 / 64) (1 / 8) <
        (((1 / 64 : ℝ) ^ (2 / 3 : ℝ) + (1 / 8 : ℝ) ^ (2 / 3 : ℝ)) / 2) ^ (2 / 3 : ℝ) := by
  have h64 : (1 / 64 : ℝ) ^ (2 / 3 : ℝ) = 1 / 16 := by
    rw [show (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have h8 : (1 / 8 : ℝ) ^ (2 / 3 : ℝ) = 1 / 4 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hlt : (1 / 8 : ℝ) < (5 / 32 : ℝ) ^ (2 / 3 : ℝ) :=
    (Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp
      (by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 32)]; norm_num)
  have hI := Real.identricMean_lt_max (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  have hM := ((powerMean_isPosAbstractMean ((2 / 3 : ℝ) : EReal)).internality
    (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (0 : ℝ) < 1 / 8)).2
  rw [max_eq_right (by norm_num)] at hI hM
  rw [h64, h8, show ((1 / 16 : ℝ) + 1 / 4) / 2 = 5 / 32 by norm_num]
  exact ⟨by linarith, lt_trans hI hlt⟩

/-- Refinement of Lagrange's mean value theorem for $\ln$: for $0 < x < y$,
$\ln y - \ln x = \frac{1}{L(x, y)} (y - x)$ with
$x < L(x, y) \le M_{1/3}(x, y) \le A(x, y) = \frac{x + y}{2}$. -/
theorem lagrange_mvt_log_eq_logarithmicMean {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.log y - Real.log x = (1 / Real.logarithmicMean x y) * (y - x) ∧
      x < Real.logarithmicMean x y ∧
      Real.logarithmicMean x y ≤ powerMean ((1 / 3 : ℝ) : EReal) x y ∧
      powerMean ((1 / 3 : ℝ) : EReal) x y ≤ arithMean x y := by
  have hy : 0 < y := lt_trans hx hxy
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul := Real.logarithmicMean_mul_sub_log hy hx
    rw [Real.logarithmicMean_comm] at hmul
    rw [one_div, inv_mul_eq_div, eq_div_iff (Real.logarithmicMean_pos hx hy).ne', mul_comm]
    linarith [hmul]
  · have h := Real.min_lt_logarithmicMean hx hy hxy.ne; rwa [min_eq_left hxy.le] at h
  · have h := (radoMean_bounds_neg_two_neg_one (by norm_num : (-2 : ℝ) ≤ -1) le_rfl hx hy).2
    rwa [radoMean_neg_one, show ((-1 : ℝ) + 2) / 3 = 1 / 3 by norm_num] at h
  · rw [← powerMean_one]
    exact powerMean_mono_order (EReal.coe_le_coe_iff.mpr (by norm_num)) hx hy
end Corollaries
end Papers.arxiv_2203_14344
