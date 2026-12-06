module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.HastingsMcLeodAsymptotics
public import Papers.arxiv_2209_01523.Tritronquee
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbed Second Painlevé Equation: Uniqueness and Main Hastings–McLeod Theorem

Hastings--McLeod energy decay, Lemma 4.10, supercritical and subcritical comparison bounds
(`k > k*` and `0 < k < k*`), the sharp energy-difference asymptotic
(`lemma_411_energy_diff_sharp_asymptotic`), exponential WKB uniqueness (`k_1 = k_2`), and the full
Theorem 4.2 (`main.tex:308-310`: odd `∃!` and even non-existence in real and complex-line forms)
for Holroyd and Joshi (`arXiv:2209.01523v1`), under standard Lean axioms (Lemmas 4.10–4.11 and
Theorem 4.2, `main.tex:308-310, 405-454`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2209_01523

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Negative-Axis Asymptotic Helpers, Energy Decay, and Lemma 4.10 -/

private lemma rpow_le_const_mul_rpow_of_half_le {a b : ℝ} (ha : 0 < a) (h1 : a / 2 ≤ b)
    (h2 : b ≤ a) (α : ℝ) : b ^ α ≤ max 1 (2 ^ (-α)) * a ^ α := by
  have hb : 0 < b := lt_of_lt_of_le (half_pos ha) h1
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow hb.le h2 hα).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) (le_max_left 1 _))
  · refine (Real.rpow_le_rpow_of_nonpos (half_pos ha) h1 hα.le).trans ?_
    rw [div_eq_mul_inv, Real.mul_rpow ha.le (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha.le _)

private lemma eventually_neg_left_of_hasDerivAt_pos {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx0 : f x ≤ 0) (hf' : 0 < f') : ∀ᶠ t in 𝓝[<] x, f t < 0 := by
  have htend : Tendsto (slope f x) (𝓝[<] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono x fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_nhds hf')] with t ht hs
  have hden : t - x < 0 := sub_neg.mpr (Set.mem_Iio.mp ht)
  rw [slope_def_field] at hs
  have hnum : f t - f x < 0 := ((div_pos_iff.mp hs).resolve_left (fun h ↦ by linarith [h.2])).1
  linarith

private lemma eventually_neg_right_of_hasDerivAt_neg {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx0 : f x ≤ 0) (hf' : f' < 0) : ∀ᶠ t in 𝓝[>] x, f t < 0 := by
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono x fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Iio_mem_nhds hf')] with t ht hs
  have hden : 0 < t - x := sub_pos.mpr (Set.mem_Ioi.mp ht)
  rw [slope_def_field] at hs
  have hnum : f t - f x < 0 := ((div_neg_iff.mp hs).resolve_left (fun h ↦ by linarith [h.2])).1
  linarith

private lemma exists_last_le_of_tendsto_lt {f : ℝ → ℝ} {x T : ℝ} (hxT : x < T)
    (hcont : ContinuousOn f (Set.Icc x T)) (hfx : f x ≤ 0) (hfT : 0 < f T) :
    ∃ x₀ ∈ Set.Ico x T, f x₀ = 0 ∧ ∀ t ∈ Set.Ioc x₀ T, 0 < f t := by
  let S : Set ℝ := {t ∈ Set.Icc x T | f t ≤ 0}
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc x T ∩ f ⁻¹' Set.Iic 0 := by ext t; simp [S]
    rw [heq]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  set x₀ : ℝ := sSup S
  have hx₀_mem : x₀ ∈ S := hS_closed.csSup_mem ⟨x, ⟨le_rfl, hxT.le⟩, hfx⟩ hS_bdd
  have hx₀_lt : x₀ < T := lt_of_le_of_ne hx₀_mem.1.2 fun heq ↦ by
    have h1 := hx₀_mem.2; rw [heq] at h1; linarith
  have hpos_right : ∀ t ∈ Set.Ioc x₀ T, 0 < f t := fun t ht ↦ by
    by_contra! hle
    exact absurd (le_csSup hS_bdd ⟨⟨hx₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) (not_le.mpr ht.1)
  have hx₀_eq : f x₀ = 0 := by
    refine le_antisymm hx₀_mem.2 ?_
    have hnb : (𝓝[Set.Ioo x₀ T] x₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hx₀_lt.ne]
      exact ⟨le_rfl, hx₀_lt.le⟩
    exact ge_of_tendsto ((hcont.continuousWithinAt hx₀_mem.1).tendsto.mono_left
      (nhdsWithin_mono x₀ (Set.Ioo_subset_Icc_self.trans
        (Set.Icc_subset_Icc hx₀_mem.1.1 le_rfl))))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hpos_right t ⟨(Set.mem_Ioo.mp ht).1, (Set.mem_Ioo.mp ht).2.le⟩).le)
  exact ⟨x₀, ⟨hx₀_mem.1.1, hx₀_lt⟩, hx₀_eq, hpos_right⟩

private lemma painleveEnergy_sub_pos_of_sq_lt {μ : ℕ} (hμ : Odd μ) {y₁ y₂ : ℝ → ℝ}
    {J₁ J₂ : Set ℝ} {x₀ : ℝ} (hy₁ : IsRealPainleveIIMuOn μ y₁ J₁)
    (hy₂ : IsRealPainleveIIMuOn μ y₂ J₂) (hJ₁ : Set.Ici x₀ ⊆ J₁) (hJ₂ : Set.Ici x₀ ⊆ J₂)
    (hsq : ∀ t > x₀, y₂ t ^ 2 < y₁ t ^ 2)
    (hlim : Tendsto (fun t ↦ painleveEnergy μ y₁ t - painleveEnergy μ y₂ t) atTop (𝓝 0)) :
    0 < painleveEnergy μ y₁ x₀ - painleveEnergy μ y₂ x₀ := by
  have hμ_pos : 0 < μ := hμ.pos
  obtain ⟨m, hm⟩ := hμ
  have hpow_nn : ∀ t : ℝ, 0 ≤ t ^ (μ - 1) := fun t ↦ by
    rw [hm, Nat.add_sub_cancel, pow_mul]; positivity
  have hpow_pos : ∀ {t : ℝ}, t ≠ 0 → 0 < t ^ (μ - 1) := fun ht ↦ by
    rw [hm, Nat.add_sub_cancel, pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht) m
  let D : ℝ → ℝ := fun t ↦ painleveEnergy μ y₁ t - painleveEnergy μ y₂ t
  have hD_deriv : ∀ t ≥ x₀,
      HasDerivAt D (-(μ : ℝ) * t ^ (μ - 1) * (y₁ t ^ 2 - y₂ t ^ 2)) t := fun t ht ↦
    ((hasDerivAt_painleveEnergy_on hμ_pos hy₁ (hJ₁ ht)).sub
      (hasDerivAt_painleveEnergy_on hμ_pos hy₂ (hJ₂ ht))).congr_deriv (by ring)
  have hD_anti : AntitoneOn D (Set.Ici x₀) := antitoneOn_of_deriv_nonpos (convex_Ici x₀)
    (fun t ht ↦ (hD_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD_deriv t (by rw [interior_Ici] at ht; exact ht.le)).differentiableAt
      |>.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hD_deriv t (Set.mem_Ioi.mp ht).le).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpow_nn t)) (sub_nonneg.mpr (hsq t ht).le)
  let u : ℝ := max x₀ 0 + 1
  have hx₀u : x₀ < u := by dsimp [u]; linarith [le_max_left x₀ 0]
  have hD_strict : StrictAntiOn D (Set.Icc u (u + 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u (u + 1))
      (fun t ht ↦ (hD_deriv t (hx₀u.le.trans ht.1)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : t ≠ 0 := (by dsimp [u] at ht; linarith [le_max_right x₀ 0, ht.1] : 0 < t).ne'
    rw [(hD_deriv t (hx₀u.le.trans ht.1.le)).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (by linarith [(by exact_mod_cast hμ_pos : (0 : ℝ) < (μ : ℝ))]) (hpow_pos ht0))
      (sub_pos.mpr (hsq t (lt_trans hx₀u ht.1)))
  have h1 : D (u + 1) < D u := hD_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h2 : D u ≤ D x₀ := hD_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx₀u.le) hx₀u.le
  have h3 : 0 ≤ D (u + 1) := le_of_tendsto hlim ((eventually_ge_atTop (u + 1)).mono fun t ht ↦
    hD_anti (Set.mem_Ici.mpr (hx₀u.le.trans (by linarith)))
      (Set.mem_Ici.mpr (hx₀u.le.trans (by linarith))) ht)
  dsimp [D] at h1 h2 h3; linarith

/-- Leading algebraic asymptotic error bound as `x → -∞` for any real function admitting the
all-orders negative-axis Poincaré expansion (`Odd μ`), without assuming `+∞` data. -/
theorem isBigO_sub_leading_of_atBot {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy_exp : Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y x : ℂ)) (painleveFormalCoeff μ)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |y x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (Asymptotics.hasPoincareExpansion_iff.mp
    ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hy_exp) 1))
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [eventually_lt_atBot (0 : ℝ), hC] with x hx hCx
  have hnx : 0 < -x := neg_pos.mpr hx
  have hterm : ∑ k ∈ Finset.range 1, negAxisScale μ k x • painleveFormalCoeff μ k =
      (((1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Finset.sum_range_one, smul_eq_mul, mul_comm,
      painleveFormalCoeff_mul_negAxisScale_of_odd hμ 0 hx, realNegAxisTerm_zero]
    congr 1; simp
  have hnorm_rhs : ‖negAxisScale μ 1 x‖ = (-x) ^ (-(μ : ℝ) / 2 - 2) := by
    rw [negAxisScale_apply, mul_one, norm_div, negAxisSqrtXMu_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hμ h), norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx, ← Real.rpow_natCast (-x) (μ + 2),
      ← Real.rpow_sub hnx]
    congr 1; push_cast; ring
  rw [hterm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hnorm_rhs] at hCx
  exact hCx.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnx.le _))

private lemma two_mul_sq_sub_rpow_le {μ : ℕ} {y x C : ℝ} (hx : 1 ≤ -x) (_hC0 : 0 ≤ C)
    (hy : |y - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2)) :
    |2 * y ^ 2 - (-x) ^ μ| ≤ ((4 / Real.sqrt 2) * C + 2 * C ^ 2) * (-x) ^ (-2 : ℝ) := by
  have hnx : 0 < -x := by linarith
  let g : ℝ := (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)
  let f : ℝ := y - g
  have hg_abs : |g| = (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2) :=
    abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hnx.le _))
  have hgsq : 2 * g ^ 2 = (-x) ^ μ := by
    dsimp only [g]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two,
      ← Real.rpow_natCast ((-x) ^ ((μ : ℝ) / 2)) 2, ← Real.rpow_mul hnx.le,
      show ((μ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  have hy_eq : 2 * y ^ 2 - (-x) ^ μ = 4 * g * f + 2 * f ^ 2 := by
    have h1 : y = g + f := by dsimp [f]; ring
    rw [h1]; linear_combination hgsq
  have hf2_exp : ((-x) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 ≤ (-x) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast ((-x) ^ (-(μ : ℝ) / 2 - 2)) 2, ← Real.rpow_mul hnx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) μ])
  have h_tri : |2 * y ^ 2 - (-x) ^ μ| ≤ 4 * |g| * |f| + 2 * |f| ^ 2 := by
    rw [hy_eq]; refine (abs_add_le _ _).trans_eq ?_
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  calc |2 * y ^ 2 - (-x) ^ μ|
      ≤ 4 * ((1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)) * (C * (-x) ^ (-(μ : ℝ) / 2 - 2)) +
          2 * (C * (-x) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 := by
        refine h_tri.trans ?_; rw [hg_abs]; gcongr
    _ = (4 / Real.sqrt 2) * C * ((-x) ^ ((μ : ℝ) / 2) * (-x) ^ (-(μ : ℝ) / 2 - 2)) +
          2 * C ^ 2 * ((-x) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 := by ring
    _ ≤ ((4 / Real.sqrt 2) * C + 2 * C ^ 2) * (-x) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hnx, show (μ : ℝ) / 2 + (-(μ : ℝ) / 2 - 2) = -2 by ring]
        have := mul_le_mul_of_nonneg_left hf2_exp (by positivity : 0 ≤ 2 * C ^ 2); linarith

/-- Derivative asymptotic error bound as `x → -∞` for any global real solution of
$\mathrm{P}_{\mathrm{II}}(\mu)$ (`Odd μ`) admitting the all-orders negative-axis Poincaré
expansion, without requiring `k > 0` at `+∞`. -/
theorem isBigO_deriv_sub_leading_of_atBot {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy_ode : IsRealPainleveIIMu μ y)
    (hy_exp : Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y x : ℂ)) (painleveFormalCoeff μ)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |deriv y x + ((μ : ℝ) / (2 * Real.sqrt 2)) * (-x) ^ ((μ : ℝ) / 2 - 1)| ≤
        C * (-x) ^ (-2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := isBigO_sub_leading_of_atBot hμ hy_exp
  obtain ⟨hy_cd, hy_eq⟩ := (isRealPainleveIIMu_iff μ y).mp hy_ode
  have hcd_dy : ContDiff ℝ 1 (deriv y) := contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hy_cd).deriv_of_isOpen isOpen_univ (m := 1) (by norm_num))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atBot.mp (hC₁.and (eventually_le_atBot (-2 : ℝ)))
  have hX₀_ge2 : 2 ≤ -X₀ := by linarith [(hX₀ X₀ le_rfl).2]
  let g : ℝ → ℝ := fun t ↦ (1 / Real.sqrt 2) * (-t) ^ ((μ : ℝ) / 2)
  let g' : ℝ → ℝ := fun t ↦ -((μ : ℝ) / (2 * Real.sqrt 2)) * (-t) ^ ((μ : ℝ) / 2 - 1)
  let g'' : ℝ → ℝ := fun t ↦
    ((μ : ℝ) / (2 * Real.sqrt 2)) * ((μ : ℝ) / 2 - 1) * (-t) ^ ((μ : ℝ) / 2 - 2)
  let K₁ : ℝ := max 1 (2 ^ ((μ : ℝ) / 2 + 2))
  let K₂ : ℝ := max 1 (2 ^ (2 - (μ : ℝ) / 2))
  let C_y : ℝ := (1 / Real.sqrt 2 + C₁) * ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2)
  let C_g : ℝ := |(μ : ℝ) / (2 * Real.sqrt 2) * ((μ : ℝ) / 2 - 1)|
  refine ⟨2 * C₁ * K₁ + (C_y + C_g) * K₂, by dsimp [C_y, C_g, K₁, K₂]; positivity,
    eventually_atBot.mpr ⟨2 * X₀, fun x hx ↦ ?_⟩⟩
  have hnx : 0 < -x := by linarith
  let h : ℝ := (-x) ^ (-(μ : ℝ) / 2)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hnx _
  have hh_le1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) μ])
  have hx_lt_xh : x < x + h := by linarith
  have hxh_le : x + h ≤ X₀ := by linarith
  have hg_d1 : ∀ t < (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    (((hasDerivAt_neg t).rpow_const (p := (μ : ℝ) / 2)
      (Or.inl (neg_pos.mpr ht).ne')).const_mul (1 / Real.sqrt 2)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_d2 : ∀ t < (0 : ℝ), HasDerivAt (deriv g) (g'' t) t := fun t ht ↦ by
    have hev : deriv g =ᶠ[𝓝 t] g' :=
      eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ (hg_d1 s hs).deriv
    refine (((hasDerivAt_neg t).rpow_const (p := (μ : ℝ) / 2 - 1)
      (Or.inl (neg_pos.mpr ht).ne')).const_mul (-((μ : ℝ) / (2 * Real.sqrt 2)))
      |>.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [g'']; rw [show (μ : ℝ) / 2 - 1 - 1 = (μ : ℝ) / 2 - 2 by ring]; ring
  let f : ℝ → ℝ := fun t ↦ y t - g t
  have hf_d1 : ∀ t < (0 : ℝ), HasDerivAt f (deriv y t - g' t) t := fun t ht ↦
    ((hy_cd.differentiable (by decide) t).hasDerivAt).sub (hg_d1 t ht)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hx_lt_xh
    (fun t ht ↦ (hf_d1 t (by linarith [ht.2])).continuousAt.continuousWithinAt)
    fun t ht ↦ (hf_d1 t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
  have hdf_d2 : ∀ t ∈ Set.Icc x (x + h),
      HasDerivAt (deriv f) (deriv (deriv y) t - g'' t) t := fun t ht ↦ by
    have ht0 : t < 0 := by linarith [ht.2]
    have hev : deriv f =ᶠ[𝓝 t] fun s ↦ deriv y s - deriv g s := by
      filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
      rw [(hf_d1 s hs).deriv, (hg_d1 s hs).deriv]
    exact ((hcd_dy.differentiable (by decide) t).hasDerivAt.sub
      (hg_d2 t ht0)).congr_of_eventuallyEq hev
  obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope (deriv f) hξ.1
    (fun t ht ↦ (hdf_d2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ (hdf_d2 t ⟨ht.1.le, ht.2.le.trans hξ.2.le⟩).differentiableAt.differentiableWithinAt
  have hη_in : η ∈ Set.Icc x (x + h) := ⟨hη.1.le, (hη.2.trans hξ.2).le⟩
  have hf_end_le : ∀ t ∈ Set.Icc x (x + h), |f t| ≤ C₁ * K₁ * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
    fun t ht ↦ by
      have h2 := rpow_le_const_mul_rpow_of_half_le (b := -t) hnx (by linarith [ht.2])
        (by linarith [ht.1]) (-(μ : ℝ) / 2 - 2)
      rw [show max 1 (2 ^ (-(-(μ : ℝ) / 2 - 2))) = K₁ by dsimp [K₁]; congr 2; ring] at h2
      exact ((hX₀ t (ht.2.trans hxh_le)).1.trans (mul_le_mul_of_nonneg_left h2 hC₁0)).trans_eq
        (by ring)
  have hη_ge1 : 1 ≤ -η := by linarith [hη_in.2]
  have hnη_pos : 0 < -η := by linarith
  have hfη : |f η| ≤ C₁ * (-η) ^ (-(μ : ℝ) / 2 - 2) := (hX₀ η (hη_in.2.trans hxh_le)).1
  have hgη_abs : |g η| = (1 / Real.sqrt 2) * (-η) ^ ((μ : ℝ) / 2) :=
    abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hnη_pos.le _))
  have hy_η_le : |y η| ≤ (1 / Real.sqrt 2 + C₁) * (-η) ^ ((μ : ℝ) / 2) := by
    rw [show y η = g η + f η by dsimp [f]; ring]
    have h2 := Real.rpow_le_rpow_of_exponent_le hη_ge1
      (by linarith [Nat.cast_nonneg (α := ℝ) μ] : -(μ : ℝ) / 2 - 2 ≤ (μ : ℝ) / 2)
    refine (abs_add_le _ _).trans ?_; rw [hgη_abs, add_mul]; gcongr
    exact hfη.trans (mul_le_mul_of_nonneg_left h2 hC₁0)
  have hquad_le : |2 * y η ^ 2 - (-η) ^ μ| ≤
      ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2) * (-η) ^ (-2 : ℝ) :=
    two_mul_sq_sub_rpow_le hη_ge1 hC₁0 hfη
  have hd2f_η : |deriv (deriv f) η| ≤ (C_y + C_g) * K₂ * (-x) ^ ((μ : ℝ) / 2 - 2) := by
    have hη_ode : deriv (deriv y) η = y η * (2 * y η ^ 2 - (-η) ^ μ) := by
      rw [hy_eq η, show η ^ μ = -((-η) ^ μ) by rw [hμ.neg_pow η, neg_neg]]; ring
    have hy2_le : |deriv (deriv y) η| ≤ C_y * (-η) ^ ((μ : ℝ) / 2 - 2) := by
      rw [hη_ode, abs_mul]
      exact (mul_le_mul hy_η_le hquad_le (abs_nonneg _) (by positivity)).trans_eq (by
        dsimp [C_y]; rw [mul_mul_mul_comm, ← Real.rpow_add hnη_pos, ← sub_eq_add_neg])
    have hg2_le : |g'' η| ≤ C_g * (-η) ^ ((μ : ℝ) / 2 - 2) := by
      dsimp only [g'', C_g]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnη_pos _)]
    have hrpow := rpow_le_const_mul_rpow_of_half_le (b := -η) hnx (by linarith [hη_in.2])
      (by linarith [hη_in.1]) ((μ : ℝ) / 2 - 2)
    rw [show max 1 (2 ^ (-((μ : ℝ) / 2 - 2))) = K₂ by dsimp [K₂]; congr 2; ring] at hrpow
    rw [(hdf_d2 η hη_in).deriv]; exact (abs_sub _ _).trans (by
      have := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ C_y + C_g); linarith)
  have h1' : |deriv f ξ| = |f (x + h) - f x| / h := by
    rw [show deriv f ξ = (f (x + h) - f x) / h by rw [hξ_eq]; ring_nf, abs_div, abs_of_pos hh_pos]
  have h2 : deriv f x = deriv f ξ - (ξ - x) * deriv (deriv f) η := by
    linarith [(div_eq_iff (sub_pos.mpr hξ.1).ne').mp hη_eq.symm]
  have hderiv_f_x : deriv f x = deriv y x + ((μ : ℝ) / (2 * Real.sqrt 2)) *
      (-x) ^ ((μ : ℝ) / 2 - 1) := by rw [(hf_d1 x (by linarith)).deriv]; dsimp only [g']; ring
  have hnum : |f (x + h) - f x| ≤ 2 * C₁ * K₁ * (-x) ^ (-(μ : ℝ) / 2 - 2) := (abs_sub _ _).trans
    (by linarith [hf_end_le (x + h) ⟨hx_lt_xh.le, le_rfl⟩, hf_end_le x ⟨le_rfl, hx_lt_xh.le⟩])
  have hterm_a : |f (x + h) - f x| / h ≤ 2 * C₁ * K₁ * (-x) ^ (-2 : ℝ) :=
    (div_le_div_of_nonneg_right hnum hh_pos.le).trans_eq (by
      dsimp [h]; rw [mul_div_assoc, ← Real.rpow_sub hnx]; congr 2; ring)
  have hterm_b : |(ξ - x) * deriv (deriv f) η| ≤ (C_y + C_g) * K₂ * (-x) ^ (-2 : ℝ) := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hξ.1)]
    exact (mul_le_mul (by linarith [hξ.2]) hd2f_η (abs_nonneg _) hh_pos.le).trans_eq (by
      dsimp [h]; rw [mul_left_comm, ← Real.rpow_add hnx]; congr 2; ring)
  rw [← hderiv_f_x, h2]; exact (abs_sub _ _).trans (by linarith)

/-- Leading ratios `y(x) / (-x)^{μ/2} → 1 / √2` and `y'(x) / (-x)^{μ/2 - 1} → -μ / (2√2)` as
`x → -∞` for any global solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ (`Odd μ`) admitting the
all-orders negative-axis Poincaré expansion. -/
theorem tendsto_sub_neg_half_pow_of_atBot {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy_ode : IsRealPainleveIIMu μ y)
    (hy_exp : Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y x : ℂ)) (painleveFormalCoeff μ)) :
    Tendsto (fun x : ℝ ↦ y x / (-x) ^ ((μ : ℝ) / 2)) Filter.atBot (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (fun x : ℝ ↦ deriv y x / (-x) ^ ((μ : ℝ) / 2 - 1)) Filter.atBot
        (𝓝 (-((μ : ℝ) / (2 * Real.sqrt 2)))) := by
  have h_div : ∀ (g : ℝ → ℝ) (L α δ : ℝ) (hδ : 0 < δ),
      (∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot, |g x - L * (-x) ^ α| ≤ C * (-x) ^ (α - δ)) →
      Tendsto (fun x : ℝ ↦ g x / (-x) ^ α) Filter.atBot (𝓝 L) := by
    rintro g L α δ hδ ⟨C, _, hC⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ ↦ C * (-x) ^ (-δ)) Filter.atBot (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_neg_atBot_atTop).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_lt_atBot (0 : ℝ), hC] with x hx hCx
    have hnx : 0 < -x := neg_pos.mpr hx; have hp : 0 < (-x) ^ α := Real.rpow_pos_of_pos hnx α
    rw [Real.norm_eq_abs, show g x / (-x) ^ α - L = (g x - L * (-x) ^ α) / (-x) ^ α by
      field_simp [hp.ne'], abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hCx.trans_eq (by rw [mul_assoc, ← Real.rpow_add hnx]; congr 2; ring)
  obtain ⟨C₁, hC₁0, hC₁⟩ := isBigO_sub_leading_of_atBot hμ hy_exp
  obtain ⟨C₂, hC₂0, hC₂⟩ := isBigO_deriv_sub_leading_of_atBot hμ hy_ode hy_exp
  refine ⟨h_div y (1 / Real.sqrt 2) ((μ : ℝ) / 2) ((μ : ℝ) + 2) (by positivity)
      ⟨C₁, hC₁0, hC₁.mono fun _ hx ↦ hx.trans_eq (by congr 2; ring)⟩,
    h_div (deriv y) (-((μ : ℝ) / (2 * Real.sqrt 2))) ((μ : ℝ) / 2 - 1) ((μ : ℝ) / 2 + 1)
      (by positivity) ⟨C₂, hC₂0, hC₂.mono fun _ hx ↦ by
        simpa only [neg_mul, sub_neg_eq_add] using hx.trans_eq (by congr 2; ring)⟩⟩

private lemma tendsto_decayingSol_and_deriv_atTop (μ : ℕ) (k : ℝ) :
    Tendsto (decayingSol μ k) atTop (𝓝 0) ∧ Tendsto (deriv (decayingSol μ k)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h := (tendsto_decayingSol_div_genAiryF μ k).mul (tendsto_genAiryF_atTop μ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ (genAiryF_pos μ hx).ne'
  · have h := (tendsto_deriv_decayingSol_div_deriv_genAiryF μ k).mul
      (tendsto_deriv_genAiryF_atTop μ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ (deriv_genAiryF_neg μ hx).ne

/-- Energy decay `V_k(x) → 0` as `x → +∞` for every decaying solution `decayingSol μ k`. -/
theorem tendsto_painleveEnergy_atTop (μ : ℕ) (k : ℝ) :
    Tendsto (painleveEnergy μ (decayingSol μ k)) atTop (𝓝 0) := by
  have hpow_f : Tendsto (fun x : ℝ ↦ x ^ ((μ : ℝ) / 2) * genAiryF μ x) atTop (𝓝 0) := by
    let c : ℝ := 2 / ((μ : ℝ) + 2)
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((μ : ℝ) / 4) c
      (by dsimp [c]; positivity)
    have hscale : Tendsto (fun x : ℝ ↦ x ^ ((μ : ℝ) / 4) *
        Real.exp (-c * x ^ (((μ : ℝ) + 2) / 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
      have hrx : x ≤ x ^ (((μ : ℝ) + 2) / 2) := by
        conv_lhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [Nat.cast_nonneg (α := ℝ) μ])
      have hc : 0 ≤ c := by dsimp [c]; positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg hx0.le _)
    have hprod := (tendsto_genAiryF_div_atTop μ).mul hscale; rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxp : x ^ ((μ : ℝ) / 2) * x ^ (-(μ : ℝ) / 4) = x ^ ((μ : ℝ) / 4) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    dsimp only [c]; rw [← hxp]
    field_simp [(Real.rpow_pos_of_pos hx (-(μ : ℝ) / 4)).ne', (Real.exp_pos _).ne']
  have hmid : Tendsto (fun x : ℝ ↦ x ^ μ * decayingSol μ k x ^ 2) atTop (𝓝 0) := by
    have h := ((tendsto_decayingSol_div_genAiryF μ k).pow 2).mul (hpow_f.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : (x ^ ((μ : ℝ) / 2)) ^ 2 = x ^ μ := by
      rw [← Real.rpow_natCast (x ^ ((μ : ℝ) / 2)) 2, ← Real.rpow_mul hx.le,
        show (μ : ℝ) / 2 * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [div_pow, mul_pow, hx2]
    calc decayingSol μ k x ^ 2 / genAiryF μ x ^ 2 * (x ^ μ * genAiryF μ x ^ 2)
        = x ^ μ * decayingSol μ k x ^ 2 * (genAiryF μ x ^ 2 / genAiryF μ x ^ 2) := by ring
      _ = x ^ μ * decayingSol μ k x ^ 2 := by
          rw [div_self (pow_ne_zero 2 (genAiryF_pos μ hx).ne'), mul_one]
  obtain ⟨hy0, hdy0⟩ := tendsto_decayingSol_and_deriv_atTop μ k
  simpa [painleveEnergy_def] using ((hdy0.pow 2).sub hmid).sub (hy0.pow 4)

private lemma hasDerivAt_decayingSol {μ : ℕ} {k x : ℝ} (hx : x ∈ decayingDomain μ k) :
    HasDerivAt (decayingSol μ k) (deriv (decayingSol μ k) x) x ∧
      HasDerivAt (deriv (decayingSol μ k))
        (2 * decayingSol μ k x ^ 3 + x ^ μ * decayingSol μ k x) x := by
  have hy := (isRealPainleveIIMuOn_iff μ _ _).mp (isRealPainleveIIMuOn_decayingSol μ k)
  have hcd1 := hy.2.1.deriv_of_isOpen hy.1 (m := 1) (by norm_num)
  exact ⟨((hy.2.1.contDiffAt (hy.1.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt,
    hy.2.2 x hx ▸ ((hcd1.contDiffAt (hy.1.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt⟩

/-- **General Wronskian order lemma on `(a, ∞)`**: if `k₂ < k₁` and `decayingSol μ k₂ > 0` on
`(a, ∞) ⊆ decayingDomain μ k₁ ∩ decayingDomain μ k₂`, then `y_{k₂}(x) < y_{k₁}(x)` on `(a, ∞)`. -/
theorem decayingSol_lt_of_lt_on_Ioi {μ : ℕ} {k₁ k₂ a : ℝ} (hk : k₂ < k₁)
    (hdom₁ : Set.Ioi a ⊆ decayingDomain μ k₁) (hdom₂ : Set.Ioi a ⊆ decayingDomain μ k₂)
    (hpos₂ : ∀ x > a, 0 < decayingSol μ k₂ x) :
    ∀ x > a, decayingSol μ k₂ x < decayingSol μ k₁ x := by
  let y₁ := decayingSol μ k₁; let y₂ := decayingSol μ k₂
  have hev_lt : ∀ᶠ t in atTop, y₂ t < y₁ t := by
    have hdiff := (tendsto_decayingSol_div_genAiryF μ k₁).sub
      (tendsto_decayingSol_div_genAiryF μ k₂)
    filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hk)),
      eventually_gt_atTop (0 : ℝ)] with t hdt ht0
    have h1 : 0 < (y₁ t - y₂ t) / genAiryF μ t := by simpa [sub_div] using hdt
    linarith [(div_pos_iff_of_pos_right (genAiryF_pos μ ht0)).mp h1]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((eventually_gt_atTop a).and hev_lt)
  have hT_lt : ∀ t ≥ T, y₂ t < y₁ t := fun t ht ↦ (hT t ht).2
  let W : ℝ → ℝ := fun t ↦ deriv y₁ t * y₂ t - y₁ t * deriv y₂ t
  have hW_tend : Tendsto W atTop (𝓝 0) := by
    obtain ⟨hy₁, hdy₁⟩ := tendsto_decayingSol_and_deriv_atTop μ k₁
    obtain ⟨hy₂, hdy₂⟩ := tendsto_decayingSol_and_deriv_atTop μ k₂
    simpa [W] using (hdy₁.mul hy₂).sub (hy₁.mul hdy₂)
  intro x hx; by_contra! hle
  have hxT : x < T := by by_contra! hTx; linarith [hT_lt x hTx]
  have hy₁_sol := (isRealPainleveIIMuOn_iff μ y₁ _).mp (isRealPainleveIIMuOn_decayingSol μ k₁)
  have hy₂_sol := (isRealPainleveIIMuOn_iff μ y₂ _).mp (isRealPainleveIIMuOn_decayingSol μ k₂)
  obtain ⟨x₀, hx₀_in, hx₀_eq', hpos_Ioc⟩ := exists_last_le_of_tendsto_lt hxT
    ((hy₁_sol.2.1.continuousOn.mono fun _ (ht : _ ∈ Set.Icc x T) ↦
        hdom₁ (lt_of_lt_of_le hx ht.1)).sub
      (hy₂_sol.2.1.continuousOn.mono fun _ (ht : _ ∈ Set.Icc x T) ↦
        hdom₂ (lt_of_lt_of_le hx ht.1)))
    (sub_nonpos.mpr hle) (sub_pos.mpr (hT_lt T le_rfl))
  have hx₀_eq : y₁ x₀ = y₂ x₀ := sub_eq_zero.mp hx₀_eq'
  have hlt_right : ∀ t > x₀, y₂ t < y₁ t := fun t ht ↦ by
    rcases le_or_gt t T with htT | hTt
    · exact sub_pos.mp (hpos_Ioc t ⟨ht, htT⟩)
    · exact hT_lt t hTt.le
  have hx₀_gt_a : a < x₀ := lt_of_lt_of_le hx hx₀_in.1
  have hW_deriv : ∀ t ≥ x₀, HasDerivAt W (2 * y₁ t * y₂ t * (y₁ t ^ 2 - y₂ t ^ 2)) t :=
    fun t ht ↦ by
      obtain ⟨hd1a, hd1b⟩ := hasDerivAt_decayingSol (hdom₁ (lt_of_lt_of_le hx₀_gt_a ht))
      obtain ⟨hd2a, hd2b⟩ := hasDerivAt_decayingSol (hdom₂ (lt_of_lt_of_le hx₀_gt_a ht))
      refine ((hd1b.mul hd2a).sub (hd1a.mul hd2b)).congr_deriv ?_; dsimp only [y₁, y₂]; ring
  have hW_mono : StrictMonoOn W (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hW_deriv t (Set.mem_Ioi.mp ht).le).deriv]
    have hy₂t : 0 < y₂ t := hpos₂ t (lt_trans hx₀_gt_a ht)
    have hsq : 0 < y₁ t ^ 2 - y₂ t ^ 2 := by nlinarith [hlt_right t ht]
    exact mul_pos (mul_pos (mul_pos zero_lt_two (lt_trans hy₂t (hlt_right t ht))) hy₂t) hsq
  have hW_lt_1 : W x₀ < W (x₀ + 1) :=
    hW_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hW_1_le0 : W (x₀ + 1) ≤ 0 := ge_of_tendsto hW_tend
    ((eventually_ge_atTop (x₀ + 1)).mono fun t ht ↦ hW_mono.monotoneOn
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht)
  have hderiv_diff_neg : deriv y₁ x₀ - deriv y₂ x₀ < 0 := by
    have hW_eq : W x₀ = (deriv y₁ x₀ - deriv y₂ x₀) * y₂ x₀ := by
      dsimp only [W]; rw [hx₀_eq]; ring
    have hW_neg : W x₀ < 0 := lt_of_lt_of_le hW_lt_1 hW_1_le0
    rw [hW_eq] at hW_neg
    exact ((mul_neg_iff.mp hW_neg).resolve_left (fun h ↦ by linarith [hpos₂ x₀ hx₀_gt_a])).1
  have hd_diff : HasDerivAt (fun t ↦ y₁ t - y₂ t) (deriv y₁ x₀ - deriv y₂ x₀) x₀ :=
    (hasDerivAt_decayingSol (hdom₁ hx₀_gt_a)).1.sub (hasDerivAt_decayingSol (hdom₂ hx₀_gt_a)).1
  obtain ⟨t, ht_neg, ht_gt⟩ :=
    ((eventually_neg_right_of_hasDerivAt_neg hd_diff (by linarith) hderiv_diff_neg).and
      self_mem_nhdsWithin).exists
  linarith [hlt_right t (Set.mem_Ioi.mp ht_gt)]

/-- **Lemma 4.10 on `(a, ∞)`** (`main.tex:405-434`, general domain form): for `Odd μ`,
`k₁ > k₂`, and `decayingSol μ k₂ > 0` on `(a, ∞) ⊆ decayingDomain μ k₁ ∩ decayingDomain μ k₂`,
both `y_{k₂}(x) < y_{k₁}(x)` and `V_{k₂}(x) < V_{k₁}(x)` hold for all `x > a`. -/
theorem lemma_hm_order_of_k_on_Ioi {μ : ℕ} (hμ : Odd μ) {k₁ k₂ a : ℝ} (hk : k₂ < k₁)
    (hdom₁ : Set.Ioi a ⊆ decayingDomain μ k₁) (hdom₂ : Set.Ioi a ⊆ decayingDomain μ k₂)
    (hpos₂ : ∀ x > a, 0 < decayingSol μ k₂ x) :
    ∀ x > a, decayingSol μ k₂ x < decayingSol μ k₁ x ∧
      painleveEnergy μ (decayingSol μ k₂) x < painleveEnergy μ (decayingSol μ k₁) x := by
  have hy_lt := decayingSol_lt_of_lt_on_Ioi hk hdom₁ hdom₂ hpos₂
  intro x hx; refine ⟨hy_lt x hx, ?_⟩
  have hE := painleveEnergy_sub_pos_of_sq_lt hμ (isRealPainleveIIMuOn_decayingSol μ k₁)
    (isRealPainleveIIMuOn_decayingSol μ k₂) (fun _ ht ↦ hdom₁ (lt_of_lt_of_le hx ht))
    (fun _ ht ↦ hdom₂ (lt_of_lt_of_le hx ht))
    (fun t ht ↦ by have hta := lt_trans hx ht; nlinarith [hy_lt t hta, hpos₂ t hta])
    (by simpa using (tendsto_painleveEnergy_atTop μ k₁).sub (tendsto_painleveEnergy_atTop μ k₂))
  linarith

private lemma deriv_neg_of_pos_on_decayingDomain {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hpos : ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x) :
    ∀ x ∈ decayingDomain μ k, deriv (decayingSol μ k) x < 0 := by
  let y := decayingSol μ k
  have hy_sol := (isRealPainleveIIMuOn_iff μ y _).mp (isRealPainleveIIMuOn_decayingSol μ k)
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  have hd1 : ∀ t ∈ decayingDomain μ k, HasDerivAt y (deriv y t) t := fun _ ht ↦
    (hasDerivAt_decayingSol ht).1
  have hd2 : ∀ t ∈ decayingDomain μ k, HasDerivAt (deriv y) (2 * y t ^ 3 + t ^ μ * y t) t :=
    fun _ ht ↦ (hasDerivAt_decayingSol ht).2
  let W : ℝ → ℝ := fun t ↦ 2 * y t ^ 2 + t ^ μ
  intro x hx; by_contra! hx_nn
  have hx_le0 : x ≤ 0 := by
    by_contra! hx0; exact absurd (deriv_decayingSol_neg_of_pos μ hk hx hx0) (not_lt.mpr hx_nn)
  have hsub_x0 : Set.Icc x 0 ⊆ decayingDomain μ k := fun _ ht ↦ mem_decayingDomain_of_ge hx ht.1
  let Z : Set ℝ := {t ∈ Set.Icc x 0 | 0 ≤ deriv y t}
  have hZ_closed : IsClosed Z :=
    (show Z = Set.Icc x 0 ∩ (deriv y) ⁻¹' Set.Ici 0 by ext t; simp [Z]) ▸
      (hcd_dy.continuousOn.mono hsub_x0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZ_bdd : BddAbove Z := ⟨0, fun _ ht ↦ ht.1.2⟩
  set x₀ : ℝ := sSup Z
  have hx₀_mem : x₀ ∈ Z := hZ_closed.csSup_mem ⟨x, ⟨le_rfl, hx_le0⟩, hx_nn⟩ hZ_bdd
  have hx₀_dom : x₀ ∈ decayingDomain μ k := hsub_x0 hx₀_mem.1
  have hneg_right : ∀ t > x₀, deriv y t < 0 := fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | h0t
    · by_contra! hnn
      exact absurd (le_csSup hZ_bdd ⟨⟨hx₀_mem.1.1.trans ht.le, ht0⟩, hnn⟩) (not_le.mpr ht)
    · exact deriv_decayingSol_neg_of_pos μ hk (mem_decayingDomain_of_ge hx₀_dom ht.le) h0t
  have hdx₀_eq0 : deriv y x₀ = 0 := by
    refine le_antisymm ?_ hx₀_mem.2
    have hc := (hcd_dy.continuousOn.continuousAt (hy_sol.1.mem_nhds hx₀_dom)).tendsto
    exact le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x₀)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hneg_right t ht).le)
  have hddx₀_nonpos : deriv (deriv y) x₀ ≤ 0 := by
    rw [(hd2 x₀ hx₀_dom).deriv]
    have hslope : Tendsto (slope (deriv y) x₀) (𝓝[Set.Ioo x₀ (x₀ + 1)] x₀)
        (𝓝 (2 * y x₀ ^ 3 + x₀ ^ μ * y x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hd2 x₀ hx₀_dom)).mono_left
        (nhdsWithin_mono x₀ fun t ht ↦ ne_of_gt ht.1)
    have hnb : (𝓝[Set.Ioo x₀ (x₀ + 1)] x₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (lt_add_one x₀).ne]
      exact ⟨le_rfl, (lt_add_one x₀).le⟩
    refine le_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    rw [slope_def_field, hdx₀_eq0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hneg_right t ht.1).le (sub_pos.mpr ht.1).le
  have hWx₀_nonpos : W x₀ ≤ 0 := by
    have h1 : deriv (deriv y) x₀ = W x₀ * y x₀ := by rw [(hd2 x₀ hx₀_dom).deriv]; dsimp [W]; ring
    rw [h1] at hddx₀_nonpos; exact nonpos_of_mul_nonpos_left hddx₀_nonpos (hpos x₀ hx₀_dom)
  have hx₀_lt0 : x₀ < 0 := lt_of_le_of_ne hx₀_mem.1.2 fun heq ↦ by
    have hW0 : 0 < W 0 := by
      dsimp [W]; rw [zero_pow hμ.pos.ne', add_zero]
      exact mul_pos zero_lt_two (pow_pos (hpos 0 (heq ▸ hx₀_dom)) 2)
    rw [heq] at hWx₀_nonpos; linarith
  have hW_deriv : HasDerivAt W ((μ : ℝ) * x₀ ^ (μ - 1)) x₀ := by
    have hsq := ((hd1 x₀ hx₀_dom).pow 2).congr_deriv (by ring : _ = 2 * y x₀ * deriv y x₀)
    refine ((hsq.const_mul 2).add (hasDerivAt_pow μ x₀)).congr_deriv ?_; rw [hdx₀_eq0]; ring
  have hW_deriv_pos : 0 < (μ : ℝ) * x₀ ^ (μ - 1) := by
    obtain ⟨m, rfl⟩ := hμ; rw [Nat.add_sub_cancel, pow_mul]
    exact mul_pos (by positivity) (pow_pos (sq_pos_of_ne_zero hx₀_lt0.ne) m)
  obtain ⟨δ, hδ_pos, hδ_both⟩ := Metric.mem_nhdsWithin_iff.mp
    ((eventually_neg_left_of_hasDerivAt_pos hW_deriv hWx₀_nonpos hW_deriv_pos).and
      (nhdsWithin_le_nhds (hy_sol.1.mem_nhds hx₀_dom)))
  set c : ℝ := x₀ - δ / 2
  have hc_lt : c < x₀ := by dsimp [c]; linarith
  have hc_dom : c ∈ decayingDomain μ k := (hδ_both ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [c]; linarith)]
    dsimp [c]; linarith, hc_lt⟩).2
  have hsub_cx₀ : Set.Icc c x₀ ⊆ decayingDomain μ k :=
    fun _ ht ↦ mem_decayingDomain_of_ge hc_dom ht.1
  have hdy_anti_c : StrictAntiOn (deriv y) (Set.Icc c x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c x₀) (hcd_dy.continuousOn.mono hsub_cx₀)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hWt := (hδ_both ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      dsimp [c] at ht; linarith [ht.1], ht.2⟩).1
    rw [(hd2 t (hsub_cx₀ ⟨ht.1.le, ht.2.le⟩)).deriv,
      show 2 * y t ^ 3 + t ^ μ * y t = W t * y t by dsimp [W]; ring]
    exact mul_neg_of_neg_of_pos hWt (hpos t (hsub_cx₀ ⟨ht.1.le, ht.2.le⟩))
  have hdy_pos_c : ∀ t ∈ Set.Ico c x₀, 0 < deriv y t := fun t ht ↦ by
    have := hdy_anti_c ⟨ht.1, ht.2.le⟩ ⟨hc_lt.le, le_rfl⟩ ht.2; linarith [hdx₀_eq0]
  have hdy_pos_all : ∀ t ∈ decayingDomain μ k, t < x₀ → 0 < deriv y t := fun t ht htx ↦ by
    by_contra! hle
    have htc : t < c := lt_of_not_ge fun hct ↦ absurd (hdy_pos_c t ⟨hct, htx⟩) (not_lt.mpr hle)
    have hsub_tc : Set.Icc t c ⊆ decayingDomain μ k :=
      fun _ hs ↦ mem_decayingDomain_of_ge ht hs.1
    let S_bad : Set ℝ := {s ∈ Set.Icc t c | deriv y s ≤ 0}
    have hS_closed : IsClosed S_bad :=
      (show S_bad = Set.Icc t c ∩ (deriv y) ⁻¹' Set.Iic 0 by ext s; simp [S_bad]) ▸
        (hcd_dy.continuousOn.mono hsub_tc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S_bad := ⟨c, fun _ hs ↦ hs.1.2⟩
    set t₁ : ℝ := sSup S_bad
    have ht₁_mem : t₁ ∈ S_bad := hS_closed.csSup_mem ⟨t, ⟨le_rfl, htc.le⟩, hle⟩ hS_bdd
    have ht₁_lt_c : t₁ < c := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
      have h1 := ht₁_mem.2; rw [heq] at h1; linarith [hdy_pos_c c ⟨le_rfl, hc_lt⟩]
    have hpos_Ioc : ∀ s ∈ Set.Ioc t₁ c, 0 < deriv y s := fun s hs ↦ by
      by_contra! hsle
      exact absurd (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hsle⟩) (not_le.mpr hs.1)
    have hy_mono : StrictMonoOn y (Set.Icc t₁ x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t₁ x₀) (hy_sol.2.1.continuousOn.mono
        fun _ hs ↦ mem_decayingDomain_of_ge ht (ht₁_mem.1.1.trans hs.1)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rcases le_or_gt s c with hsc | hcs
      · exact hpos_Ioc s ⟨hs.1, hsc⟩
      · exact hdy_pos_c s ⟨hcs.le, hs.2⟩
    have hy_lt : y t₁ < y x₀ := hy_mono ⟨le_rfl, (ht₁_lt_c.trans hc_lt).le⟩
      ⟨(ht₁_lt_c.trans hc_lt).le, le_rfl⟩ (ht₁_lt_c.trans hc_lt)
    have ht₁_dom : t₁ ∈ decayingDomain μ k := hsub_tc ht₁_mem.1
    have hW_t₁ : W t₁ < 0 := by
      have hsq : y t₁ ^ 2 < y x₀ ^ 2 := pow_lt_pow_left₀ hy_lt (hpos t₁ ht₁_dom).le (by norm_num)
      have hpow_lt : t₁ ^ μ < x₀ ^ μ := hμ.strictMono_pow (ht₁_lt_c.trans hc_lt)
      dsimp [W] at hWx₀_nonpos ⊢; linarith
    have hdd_t₁_neg : 2 * y t₁ ^ 3 + t₁ ^ μ * y t₁ < 0 := by
      rw [show 2 * y t₁ ^ 3 + t₁ ^ μ * y t₁ = W t₁ * y t₁ by dsimp [W]; ring]
      exact mul_neg_of_neg_of_pos hW_t₁ (hpos t₁ ht₁_dom)
    obtain ⟨s, ⟨hs_neg, hs_lt_c⟩, hs_gt⟩ :=
      (((eventually_neg_right_of_hasDerivAt_neg (hd2 t₁ ht₁_dom) ht₁_mem.2 hdd_t₁_neg).and
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht₁_lt_c))).and self_mem_nhdsWithin).exists
    exact absurd (hpos_Ioc s ⟨hs_gt, hs_lt_c.le⟩) (not_lt.mpr hs_neg.le)
  have hlt_top := decayingSingPoint_lt_top μ k
  induction hsing : decayingSingPoint μ k using EReal.rec with
  | bot =>
    have huniv : decayingDomain μ k = Set.univ := decayingDomain_eq_univ_iff.mpr hsing
    have hdom_all : ∀ t : ℝ, t ∈ decayingDomain μ k := fun t ↦ huniv ▸ Set.mem_univ t
    have hy_mono_all : StrictMonoOn y (Set.Iic x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic x₀)
        (hy_sol.2.1.continuousOn.mono fun t _ ↦ hdom_all t) fun t ht ↦ ?_
      rw [interior_Iic] at ht; exact hdy_pos_all t (hdom_all t) ht
    have hdy_anti_all : AntitoneOn (deriv y) (Set.Iic c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic c)
        (hcd_dy.continuousOn.mono fun t _ ↦ hdom_all t)
        (fun t _ ↦ (hd2 t (hdom_all t)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Iic] at ht; have htc : t < x₀ := lt_trans ht hc_lt
      have hsq : y t ^ 2 < y x₀ ^ 2 :=
        pow_lt_pow_left₀ (hy_mono_all htc.le le_rfl htc) (hpos t (hdom_all t)).le (by norm_num)
      have hW_t : W t < 0 := by
        have hpow_lt : t ^ μ < x₀ ^ μ := hμ.strictMono_pow htc
        dsimp [W] at hWx₀_nonpos ⊢; linarith
      rw [(hd2 t (hdom_all t)).deriv,
        show 2 * y t ^ 3 + t ^ μ * y t = W t * y t by dsimp [W]; ring]
      exact (mul_neg_of_neg_of_pos hW_t (hpos t (hdom_all t))).le
    have hdc_pos : 0 < deriv y c := hdy_pos_c c ⟨le_rfl, hc_lt⟩
    set t_blow : ℝ := c - (y c + 1) / deriv y c
    have ht_blow_lt : t_blow < c := by
      dsimp [t_blow]; linarith [div_pos (by linarith [hpos c hc_dom] : 0 < y c + 1) hdc_pos]
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope y ht_blow_lt
      (hy_sol.2.1.continuousOn.mono fun t _ ↦ hdom_all t)
      fun t _ ↦ (hd1 t (hdom_all t)).differentiableAt.differentiableWithinAt
    have hdiff : deriv y c * (c - t_blow) ≤ y c - y t_blow :=
      (le_div_iff₀ (sub_pos.mpr ht_blow_lt)).mp (hmvt ▸ hdy_anti_all hξ.2.le le_rfl hξ.2.le)
    have hval : deriv y c * (c - t_blow) = y c + 1 := by
      dsimp [t_blow]; field_simp [hdc_pos.ne']; ring
    linarith [hpos t_blow (hdom_all t_blow)]
  | coe b =>
    have hbx₀ : b < x₀ := by
      have := mem_decayingDomain_iff.mp hx₀_dom; rwa [hsing, EReal.coe_lt_coe_iff] at this
    obtain ⟨t, ht_in, ht_big⟩ :=
      unbounded_decayingSol_of_decayingSingPoint_eq_coe hsing (y x₀) (sub_pos.mpr hbx₀)
    rw [add_sub_cancel] at ht_in
    have hsub_tx₀ : Set.Icc t x₀ ⊆ decayingDomain μ k := fun s hs ↦
      mem_decayingDomain_iff.mpr (hsing ▸ EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le ht_in.1 hs.1))
    have hy_mono : StrictMonoOn y (Set.Icc t x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t x₀) (hy_sol.2.1.continuousOn.mono hsub_tx₀)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs; exact hdy_pos_all s (hsub_tx₀ (Set.Ioo_subset_Icc_self hs)) hs.2
    have hyt_pos : 0 < y t := hpos t (hsub_tx₀ ⟨le_rfl, ht_in.2.le⟩)
    have hyt_lt : y t < y x₀ := hy_mono ⟨le_rfl, ht_in.2.le⟩ ⟨ht_in.2.le, le_rfl⟩ ht_in.2
    rw [abs_of_pos hyt_pos] at ht_big; linarith
  | top => rw [hsing] at hlt_top; exact absurd hlt_top (lt_irrefl _)

/-- **Supercritical comparison (`k > k*`)**: if `decayingSol μ kStar` is global and strictly
positive and `kStar < k`, then `decayingSol μ kStar x < decayingSol μ k x` and
`deriv (decayingSol μ k) x < 0` on all of `decayingDomain μ k`. -/
theorem decayingSol_gt_of_gt_global_pos {μ : ℕ} (hμ : Odd μ) {kStar k : ℝ}
    (hbotStar : decayingSingPoint μ kStar = ⊥)
    (hposStar : ∀ x : ℝ, 0 < decayingSol μ kStar x) (hk : kStar < k) :
    ∀ x ∈ decayingDomain μ k,
      decayingSol μ kStar x < decayingSol μ k x ∧ deriv (decayingSol μ k) x < 0 := by
  have hkStar_nn : 0 ≤ kStar := ge_of_tendsto (tendsto_decayingSol_div_genAiryF μ kStar) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_pos (hposStar t) (genAiryF_pos μ ht)).le)
  have hk_pos : 0 < k := lt_of_le_of_lt hkStar_nn hk
  have hgt : ∀ x ∈ decayingDomain μ k, decayingSol μ kStar x < decayingSol μ k x := fun x hx ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_decayingDomain μ k) x hx
    have ha_dom : x - δ / 2 ∈ decayingDomain μ k := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    have hdom_k : Set.Ioi (x - δ / 2) ⊆ decayingDomain μ k :=
      fun t ht ↦ mem_decayingDomain_of_ge ha_dom (Set.mem_Ioi.mp ht).le
    have hdom_s : Set.Ioi (x - δ / 2) ⊆ decayingDomain μ kStar :=
      fun _ _ ↦ (decayingDomain_eq_univ_iff.mpr hbotStar) ▸ Set.mem_univ _
    exact decayingSol_lt_of_lt_on_Ioi hk hdom_k hdom_s (fun t _ ↦ hposStar t) x (by linarith)
  have hpos_k : ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x :=
    fun x hx ↦ lt_trans (hposStar x) (hgt x hx)
  exact fun x hx ↦ ⟨hgt x hx, deriv_neg_of_pos_on_decayingDomain hμ hk_pos hpos_k x hx⟩

/-- **Subcritical global bound (`0 < k < k*`)**: for `Odd μ`, `0 < k < kStar`, and a global
strictly positive solution `decayingSol μ kStar`, `decayingSol μ k` extends globally to `ℝ`
(`decayingSingPoint μ k = ⊥`) and satisfies `|decayingSol μ k x| < decayingSol μ kStar x` for all
`x : ℝ`. -/
theorem abs_decayingSol_lt_of_lt_global_pos {μ : ℕ} (hμ : Odd μ) {k kStar : ℝ}
    (hk : 0 < k) (hk_lt : k < kStar) (hbotStar : decayingSingPoint μ kStar = ⊥)
    (hposStar : ∀ x : ℝ, 0 < decayingSol μ kStar x) :
    decayingSingPoint μ k = ⊥ ∧ ∀ x : ℝ, |decayingSol μ k x| < decayingSol μ kStar x := by
  let y := decayingSol μ k; let yStar := decayingSol μ kStar
  have hantiStar := strictAnti_decayingSol_of_nonneg_global hμ (hk.trans hk_lt) hbotStar hposStar
  have hyStar_ode := isRealPainleveIIMu_decayingSol_of_eq_bot μ hbotStar
  have hy_sol := (isRealPainleveIIMuOn_iff μ y _).mp (isRealPainleveIIMuOn_decayingSol μ k)
  have hyStar_sol := (isRealPainleveIIMu_iff μ yStar).mp hyStar_ode
  have hdom_abs : ∀ x ∈ decayingDomain μ k, |y x| < yStar x := by
    have hev : ∀ᶠ t in atTop, |y t| < yStar t := by
      have h1 := (tendsto_decayingSol_div_genAiryF μ k).eventually (Ioi_mem_nhds hk)
      have h2 := ((tendsto_decayingSol_div_genAiryF μ kStar).sub
        (tendsto_decayingSol_div_genAiryF μ k)).eventually (Ioi_mem_nhds (sub_pos.mpr hk_lt))
      filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with t ht1 ht2 ht0
      have hfpos := genAiryF_pos μ ht0
      have hy_pos : 0 < y t := (div_pos_iff_of_pos_right hfpos).mp ht1
      have h_sub : 0 < (yStar t - y t) / genAiryF μ t := by simpa [sub_div] using ht2
      have h_lt : y t < yStar t := by linarith [(div_pos_iff_of_pos_right hfpos).mp h_sub]
      rwa [abs_of_pos hy_pos]
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    intro x hx; by_contra! hle
    have hxT : x < T := by by_contra! hTx; linarith [hT x hTx]
    have hsub_xT : Set.Icc x T ⊆ decayingDomain μ k := fun _ ht ↦ mem_decayingDomain_of_ge hx ht.1
    obtain ⟨x₀, hx₀_in, hx₀_eq', hpos_Ioc⟩ := exists_last_le_of_tendsto_lt hxT
      ((hyStar_sol.1.continuous.continuousOn).sub (hy_sol.2.1.continuousOn.mono hsub_xT).abs)
      (sub_nonpos.mpr hle) (sub_pos.mpr (hT T le_rfl))
    dsimp only [Pi.sub_apply] at hx₀_eq'
    have hx₀_eq : yStar x₀ = |y x₀| := sub_eq_zero.mp hx₀_eq'
    have hlt_right : ∀ t > x₀, |y t| < yStar t := fun t ht ↦ by
      rcases le_or_gt t T with htT | hTt
      · exact sub_pos.mp (hpos_Ioc t ⟨ht, htT⟩)
      · exact hT t hTt.le
    have hx₀_dom : x₀ ∈ decayingDomain μ k := hsub_xT ⟨hx₀_in.1, hx₀_in.2.le⟩
    have hE := painleveEnergy_sub_pos_of_sq_lt hμ
      (hyStar_ode.isRealPainleveIIMuOn isOpen_univ) (isRealPainleveIIMuOn_decayingSol μ k)
      (fun _ _ ↦ Set.mem_univ _) (fun _ ht ↦ mem_decayingDomain_of_ge hx₀_dom ht)
      (fun t ht ↦ by have h1 := hlt_right t ht; nlinarith [abs_nonneg (y t), sq_abs (y t)])
      (by simpa using (tendsto_painleveEnergy_atTop μ kStar).sub (tendsto_painleveEnergy_atTop μ k))
    have hsq_eq : y x₀ ^ 2 = yStar x₀ ^ 2 := by rw [hx₀_eq, sq_abs]
    have hpow4_eq : y x₀ ^ 4 = yStar x₀ ^ 4 := by
      rw [show y x₀ ^ 4 = (y x₀ ^ 2) ^ 2 by ring, hsq_eq]; ring
    have hd_sq : deriv y x₀ ^ 2 < deriv yStar x₀ ^ 2 := by
      dsimp only [y, yStar] at hsq_eq hpow4_eq
      simp only [painleveEnergy_apply] at hE; rw [hsq_eq, hpow4_eq] at hE; linarith
    have hd_abs : |deriv y x₀| < -deriv yStar x₀ := abs_lt.mpr
      (abs_lt_of_sq_lt_sq' (by simpa only [neg_sq] using hd_sq) (neg_pos.mpr (hantiStar x₀)).le)
    have hdS : HasDerivAt yStar (deriv yStar x₀) x₀ :=
      (hyStar_sol.1.differentiable (by decide) x₀).hasDerivAt
    have hdy : HasDerivAt y (deriv y x₀) x₀ := (hasDerivAt_decayingSol hx₀_dom).1
    rcases eq_or_eq_neg_of_abs_eq hx₀_eq.symm with hpos_eq | hneg_eq
    · have hdd : HasDerivAt (fun t ↦ yStar t - y t) (deriv yStar x₀ - deriv y x₀) x₀ :=
        hdS.sub hdy
      obtain ⟨t, ht_neg, ht_gt⟩ := ((eventually_neg_right_of_hasDerivAt_neg hdd
        (by dsimp only [y, yStar]; linarith) (by linarith [(abs_lt.mp hd_abs).1])).and
        self_mem_nhdsWithin).exists
      have h1 := hlt_right t (Set.mem_Ioi.mp ht_gt)
      dsimp only [y, yStar] at h1 ht_neg; linarith [(abs_lt.mp h1).2]
    · have hdd : HasDerivAt (fun t ↦ yStar t + y t) (deriv yStar x₀ + deriv y x₀) x₀ :=
        hdS.add hdy
      obtain ⟨t, ht_neg, ht_gt⟩ := ((eventually_neg_right_of_hasDerivAt_neg hdd
        (by dsimp only [y, yStar]; linarith) (by linarith [(abs_lt.mp hd_abs).2])).and
        self_mem_nhdsWithin).exists
      have h1 := hlt_right t (Set.mem_Ioi.mp ht_gt)
      dsimp only [y, yStar] at h1 ht_neg; linarith [(abs_lt.mp h1).1]
  have hbot : decayingSingPoint μ k = ⊥ := by
    have hlt_top := decayingSingPoint_lt_top μ k
    induction hsing : decayingSingPoint μ k using EReal.rec with
    | bot => rfl
    | coe b =>
      exfalso
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hyStar_sol.1.continuous.continuousOn (s := Set.Icc b (b + 1)))
      obtain ⟨t, ht_in, ht_big⟩ :=
        unbounded_decayingSol_of_decayingSingPoint_eq_coe hsing M zero_lt_one
      have ht_dom : t ∈ decayingDomain μ k :=
        mem_decayingDomain_iff.mpr (hsing ▸ EReal.coe_lt_coe_iff.mpr ht_in.1)
      have hlt_M := hdom_abs t ht_dom
      have ht_bd := hM t ⟨ht_in.1.le, ht_in.2.le⟩
      rw [Real.norm_of_nonneg (hposStar t).le] at ht_bd
      dsimp only [y, yStar] at hlt_M ht_bd; linarith
    | top => rw [hsing] at hlt_top; exact absurd hlt_top (lt_irrefl _)
  exact ⟨hbot, fun x ↦ hdom_abs x ((decayingDomain_eq_univ_iff.mpr hbot) ▸ Set.mem_univ x)⟩

/-! ### 2. Lemma 4.11, Exponential WKB Uniqueness, and Theorem 4.2 -/

/-- Sum-of-squares algebraic error bound `y₁² + y₂² - (-x)^μ = O((-x)^{-2})` as `x → -∞`. -/
theorem sq_add_sq_sub_rpow_isBigO_of_sub_leading {μ : ℕ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |y₁ x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2))
    (h₂ : ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |y₂ x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ| ≤ C * (-x) ^ (-2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁; obtain ⟨C₂, hC₂0, hC₂⟩ := h₂
  let K : ℝ := ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2 + ((4 / Real.sqrt 2) * C₂ + 2 * C₂ ^ 2)) / 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [eventually_le_atBot (-1 : ℝ), hC₁, hC₂] with x hx h1 h2
  have hq1 := two_mul_sq_sub_rpow_le (by linarith : 1 ≤ -x) hC₁0 h1
  have hq2 := two_mul_sq_sub_rpow_le (by linarith : 1 ≤ -x) hC₂0 h2
  have heq : y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ =
      ((2 * y₁ x ^ 2 - (-x) ^ μ) + (2 * y₂ x ^ 2 - (-x) ^ μ)) / 2 := by ring
  rw [heq, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two, div_le_iff₀ zero_lt_two]
  calc |2 * y₁ x ^ 2 - (-x) ^ μ + (2 * y₂ x ^ 2 - (-x) ^ μ)|
      ≤ |2 * y₁ x ^ 2 - (-x) ^ μ| + |2 * y₂ x ^ 2 - (-x) ^ μ| := abs_add_le _ _
    _ ≤ _ := add_le_add hq1 hq2
    _ = K * (-x) ^ (-2 : ℝ) * 2 := by dsimp [K]; ring

/-- **Sharp Lemma 4.11 asymptotic**: for any `Odd μ` and any ordered pair `y₂ < y₁` admitting
leading negative-axis asymptotics and exponential WKB derivative ratio
`(y₁ - y₂)' / ((-x)^{μ/2}(y₁ - y₂)) → √2`, the true energy difference satisfies
`(V₁(x) - V₂(x)) / ((-x)^{μ - 1}(y₁(x) - y₂(x))) → -μ` as `x → -∞`. -/
theorem lemma_411_energy_diff_sharp_asymptotic {μ : ℕ} (hμ : Odd μ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) {y₁ y₂ : ℝ → ℝ}
    (hy₁_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 y₁ x) (hy₂_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 y₂ x)
    (hy₁_lim : Tendsto (fun x : ℝ ↦ y₁ x / (-x) ^ ((μ : ℝ) / 2))
      Filter.atBot (𝓝 (1 / Real.sqrt 2)))
    (hdy₁_lim : Tendsto (fun x : ℝ ↦ deriv y₁ x / (-x) ^ ((μ : ℝ) / 2 - 1))
      Filter.atBot (𝓝 (-((μ : ℝ) / (2 * Real.sqrt 2)))))
    (hy₂_lim : Tendsto (fun x : ℝ ↦ y₂ x / (-x) ^ ((μ : ℝ) / 2))
      Filter.atBot (𝓝 (1 / Real.sqrt 2)))
    (hdy₂_lim : Tendsto (fun x : ℝ ↦ deriv y₂ x / (-x) ^ ((μ : ℝ) / 2 - 1))
      Filter.atBot (𝓝 (-((μ : ℝ) / (2 * Real.sqrt 2)))))
    (hsq : ∃ C ≥ (0 : ℝ), ∀ᶠ x in Filter.atBot,
      |y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ| ≤ C * (-x) ^ (-2 : ℝ))
    (hlt : ∀ᶠ x in Filter.atBot, y₂ x < y₁ x)
    (hwkb : Tendsto (fun x : ℝ ↦
        deriv (y₁ - y₂) x / ((-x) ^ ((μ : ℝ) / 2) * (y₁ x - y₂ x)))
      Filter.atBot (𝓝 (Real.sqrt 2))) :
    Tendsto (fun x : ℝ ↦ (painleveEnergy μ y₁ x - painleveEnergy μ y₂ x) /
        ((-x) ^ ((μ : ℝ) - 1) * (y₁ x - y₂ x)))
      Filter.atBot (𝓝 (-(μ : ℝ))) := by
  obtain ⟨C, _, hC⟩ := hsq
  have ht1 : Tendsto (fun x : ℝ ↦
      (deriv y₁ x / (-x) ^ ((μ : ℝ) / 2 - 1) + deriv y₂ x / (-x) ^ ((μ : ℝ) / 2 - 1)) *
        (deriv (y₁ - y₂) x / ((-x) ^ ((μ : ℝ) / 2) * (y₁ x - y₂ x))))
      Filter.atBot (𝓝 (-(μ : ℝ))) := by
    have h := (hdy₁_lim.add hdy₂_lim).mul hwkb
    rwa [show (-((μ : ℝ) / (2 * Real.sqrt 2)) + -((μ : ℝ) / (2 * Real.sqrt 2))) * Real.sqrt 2 =
      -(μ : ℝ) by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; ring] at h
  have ht_err : Tendsto (fun x : ℝ ↦
      (y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ) / (-x) ^ ((μ : ℝ) / 2 - 1)) Filter.atBot (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ C * (-x) ^ (-((μ : ℝ) / 2 + 1))) Filter.atBot (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by positivity : 0 < (μ : ℝ) / 2 + 1)).comp
          tendsto_neg_atBot_atTop).const_mul C
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_lt_atBot (0 : ℝ), hC] with x hx hCx
    have hnx : 0 < -x := neg_pos.mpr hx
    have hp : 0 < (-x) ^ ((μ : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hnx _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hCx.trans_eq (by rw [mul_assoc, ← Real.rpow_add hnx]; congr 2; ring)
  have ht2 := (hy₁_lim.add hy₂_lim).mul ht_err
  rw [mul_zero] at ht2
  refine ((ht1.sub ht2).congr' ?_).trans (by rw [sub_zero])
  filter_upwards [eventually_le_atBot (-x₀), hlt] with x hx hlt_x
  have hnx : 0 < -x := by linarith
  have hdiff : y₁ x - y₂ x ≠ 0 := sub_ne_zero.mpr hlt_x.ne'
  set A : ℝ := (-x) ^ ((μ : ℝ) / 2)
  set B : ℝ := (-x) ^ ((μ : ℝ) / 2 - 1)
  set D : ℝ := (-x) ^ ((μ : ℝ) - 1)
  have hA : A ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
  have hB : B ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
  have hD : D ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
  have hder : deriv (y₁ - y₂) x = deriv y₁ x - deriv y₂ x :=
    ((hy₁_c2 x hx).differentiableAt (by decide)).hasDerivAt.sub
      ((hy₂_c2 x hx).differentiableAt (by decide)).hasDerivAt |>.deriv
  have hBA : B * A = D := by dsimp [A, B, D]; rw [← Real.rpow_add hnx]; congr 1; ring
  have hpow_neg : x ^ μ = -((-x) ^ μ) := by rw [hμ.neg_pow x, neg_neg]
  simp only [painleveEnergy_apply]
  change (deriv y₁ x / B + deriv y₂ x / B) * (deriv (y₁ - y₂) x / (A * (y₁ x - y₂ x))) -
      (y₁ x / A + y₂ x / A) * ((y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ) / B) =
    (deriv y₁ x ^ 2 - x ^ μ * y₁ x ^ 2 - y₁ x ^ 4 -
      (deriv y₂ x ^ 2 - x ^ μ * y₂ x ^ 2 - y₂ x ^ 4)) / (D * (y₁ x - y₂ x))
  rw [hder, hpow_neg]; field_simp [hdiff, hA, hB, hD]
  linear_combination (y₁ x ^ 2 - y₂ x ^ 2) * ((y₁ x ^ 2 + y₂ x ^ 2 - (-x) ^ μ) * hBA) +
    (-(deriv y₁ x ^ 2 - deriv y₂ x ^ 2)) * hBA

/-- **WKB uniqueness contradiction (Lemma 4.11)**: two distinct global real solutions of
$\mathrm{P}_{\mathrm{II}}(\mu)$ (`Odd μ`) sharing the negative-axis Poincaré expansion,
ordered pointwise with `y₂ < y₁` and `y₂² < y₁²`, and having `V₁, V₂ → 0` at `+∞`, cannot exist. -/
theorem wkb_contradiction_of_two_global_hm_ordered {μ : ℕ} (hμ : Odd μ) {y₁ y₂ : ℝ → ℝ}
    (hy₁_ode : IsRealPainleveIIMu μ y₁) (hy₂_ode : IsRealPainleveIIMu μ y₂)
    (hy₁_exp : Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y₁ x : ℂ)) (painleveFormalCoeff μ))
    (hy₂_exp : Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (y₂ x : ℂ)) (painleveFormalCoeff μ))
    (hlt : ∀ x : ℝ, y₂ x < y₁ x) (hsq : ∀ x : ℝ, y₂ x ^ 2 < y₁ x ^ 2)
    (hE₁ : Tendsto (painleveEnergy μ y₁) atTop (𝓝 0))
    (hE₂ : Tendsto (painleveEnergy μ y₂) atTop (𝓝 0)) : False := by
  have hμ_pos : 0 < μ := hμ.pos
  obtain ⟨hy₁_cd, hy₁_eq⟩ := (isRealPainleveIIMu_iff μ y₁).mp hy₁_ode
  obtain ⟨hy₂_cd, hy₂_eq⟩ := (isRealPainleveIIMu_iff μ y₂).mp hy₂_ode
  let w : ℝ → ℝ := y₁ - y₂
  let g : ℝ → ℝ := fun x ↦ 2 * (y₁ x ^ 2 + y₁ x * y₂ x + y₂ x ^ 2) - 3 * (-x) ^ μ
  have hw_c2 : ∀ x ≤ (-1 : ℝ), ContDiffAt ℝ 2 w x :=
    fun x _ ↦ (hy₁_cd.sub hy₂_cd).contDiffAt
  have hw_ode : ∀ x ≤ (-1 : ℝ),
      deriv (deriv w) x - (Real.sqrt 2 ^ 2 * (-x) ^ (μ : ℝ)) • w x = g x * w x := fun x _ ↦ by
    have hcd1 := (contDiffOn_univ.mp ((contDiffOn_univ.mpr hy₁_cd).deriv_of_isOpen isOpen_univ
      (m := 1) (by norm_num))).differentiable (by decide)
    have hcd2 := (contDiffOn_univ.mp ((contDiffOn_univ.mpr hy₂_cd).deriv_of_isOpen isOpen_univ
      (m := 1) (by norm_num))).differentiable (by decide)
    have hd1 : deriv w = fun t ↦ deriv y₁ t - deriv y₂ t := funext fun t ↦
      ((hy₁_cd.differentiable (by decide) t).hasDerivAt.sub
        (hy₂_cd.differentiable (by decide) t).hasDerivAt).deriv
    have hd2 : deriv (deriv w) x = deriv (deriv y₁) x - deriv (deriv y₂) x := by
      rw [hd1]; exact ((hcd1 x).hasDerivAt.sub (hcd2 x).hasDerivAt).deriv
    rw [hd2, hy₁_eq x, hy₂_eq x,
      show x ^ μ = -((-x) ^ (μ : ℝ)) by rw [Real.rpow_natCast, hμ.neg_pow x, neg_neg],
      Real.sq_sqrt zero_le_two, Real.rpow_natCast, smul_eq_mul]
    dsimp [g, w]; ring
  have hg_cont : ContinuousOn g (Set.Iic (-1)) :=
    (continuous_const.mul ((hy₁_cd.continuous.pow 2).add
      (hy₁_cd.continuous.mul hy₂_cd.continuous) |>.add (hy₂_cd.continuous.pow 2))).sub
      (continuous_const.mul (continuous_neg.pow μ)) |>.continuousOn
  obtain ⟨C₁, hC₁0, hC₁⟩ := isBigO_sub_leading_of_atBot hμ hy₁_exp
  obtain ⟨C₂, hC₂0, hC₂⟩ := isBigO_sub_leading_of_atBot hμ hy₂_exp
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atBot.mp
    ((hC₁.and hC₂).and (eventually_le_atBot (-1 : ℝ)))
  have hX₀_le : X₀ ≤ -1 := (hX₀ X₀ le_rfl).2
  let C := max C₁ C₂
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁0
  have hg_int : IntegrableOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * ‖g x‖) (Set.Iic (-1)) := by
    let A : ℝ := -X₀
    have hA1 : 1 ≤ A := by linarith
    have hcov : Set.Iic (-1) ⊆ Set.Iic (-A) ∪ Set.Icc (-A) (-1) :=
      fun x hx ↦ (le_total x (-A)).imp id fun h ↦ ⟨h, hx⟩
    have h_mid : IntegrableOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * ‖g x‖) (Set.Icc (-A) (-1)) :=
      ((continuousOn_id.neg.rpow_const
          fun x hx ↦ Or.inl (by dsimp; linarith [(Set.mem_Icc.mp hx).2])).mul
        ((hg_cont.mono Set.Icc_subset_Iic_self).norm)).integrableOn_Icc
    let Kg : ℝ := (12 / Real.sqrt 2) * C + 6 * C ^ 2
    have hpos_int : IntegrableOn (fun t : ℝ ↦ Kg * t ^ (-(μ : ℝ) / 2 - 2)) (Set.Ici A) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) μ])
          (by linarith : 0 < A)).const_mul Kg)
    have hdom_int : IntegrableOn (fun x : ℝ ↦ Kg * (-x) ^ (-(μ : ℝ) / 2 - 2)) (Set.Iic (-A)) :=
      (show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici A = Set.Iic (-A) by ext x; simp) ▸
        ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_int
    have hc_left : ContinuousOn (fun x ↦ (-x) ^ (-(μ : ℝ) / 2) * ‖g x‖) (Set.Iic (-A)) :=
      (continuousOn_id.neg.rpow_const
          fun x hx ↦ Or.inl (by dsimp; linarith [Set.mem_Iic.mp hx])).mul
        (hg_cont.mono (Set.Iic_subset_Iic.mpr (by linarith))).norm
    refine (IntegrableOn.union ?_ h_mid).mono_set hcov
    refine hdom_int.mono' (hc_left.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx_le : x ≤ X₀ := by linarith [Set.mem_Iic.mp hx]
    have hnx : 0 < -x := by linarith
    have hnx1 : 1 ≤ -x := by linarith
    let q : ℝ := (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)
    let f₁ : ℝ := y₁ x - q; let f₂ : ℝ := y₂ x - q
    have hf₁ : |f₁| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
      (hX₀ x hx_le).1.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hf₂ : |f₂| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
      (hX₀ x hx_le).1.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hqsq : 2 * q ^ 2 = (-x) ^ μ := by
      dsimp only [q]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two,
        ← Real.rpow_natCast ((-x) ^ ((μ : ℝ) / 2)) 2, ← Real.rpow_mul hnx.le,
        show ((μ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
    have hg_eq : g x = 6 * q * (f₁ + f₂) + 2 * (f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2) := by
      have h1 : y₁ x = q + f₁ := by dsimp [f₁]; ring
      have h2 : y₂ x = q + f₂ := by dsimp [f₂]; ring
      calc g x = 2 * ((q + f₁) ^ 2 + (q + f₁) * (q + f₂) + (q + f₂) ^ 2) - 3 * (-x) ^ μ := by
            dsimp only [g]; rw [h1, h2]
        _ = 3 * (2 * q ^ 2) - 3 * (-x) ^ μ + 6 * q * (f₁ + f₂) +
              2 * (f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2) := by ring
        _ = 6 * q * (f₁ + f₂) + 2 * (f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2) := by rw [hqsq]; ring
    have hq_abs : |q| = (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2) :=
      abs_of_nonneg (by dsimp [q]; positivity)
    have hff : ((-x) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 ≤ (-x) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast ((-x) ^ (-(μ : ℝ) / 2 - 2)) 2, ← Real.rpow_mul hnx.le]
      exact Real.rpow_le_rpow_of_exponent_le hnx1
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) μ])
    have hq_mul : ∀ f : ℝ, |f| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) →
        |q * f| ≤ (1 / Real.sqrt 2) * C * (-x) ^ (-2 : ℝ) := fun f hf ↦ by
      rw [abs_mul, hq_abs]
      exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by
        rw [mul_mul_mul_comm, ← Real.rpow_add hnx,
          show (μ : ℝ) / 2 + (-(μ : ℝ) / 2 - 2) = -2 by ring])
    have hff_mul : ∀ a b : ℝ, |a| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) →
        |b| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) →
        |a * b| ≤ C ^ 2 * (-x) ^ (-2 : ℝ) := fun a b ha hb ↦ by
      rw [abs_mul]
      exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans
        (by nlinarith [hff, sq_nonneg C])
    have hg_bd : |g x| ≤ Kg * (-x) ^ (-2 : ℝ) := by
      have htri : |g x| ≤ 6 * |q * f₁| + 6 * |q * f₂| +
          (2 * |f₁ * f₁| + 2 * |f₁ * f₂| + 2 * |f₂ * f₂|) := by
        rw [hg_eq]
        have h1 : |6 * q * (f₁ + f₂)| ≤ 6 * |q * f₁| + 6 * |q * f₂| := by
          rw [mul_add, mul_assoc 6, mul_assoc 6]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul 6, abs_mul 6, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have h2 : |2 * (f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2)| ≤
            2 * |f₁ * f₁| + 2 * |f₁ * f₂| + 2 * |f₂ * f₂| := by
          simp only [sq, mul_add]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) ?_)
          · rw [abs_mul 2, abs_mul 2, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          · rw [abs_mul 2, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        linarith [abs_add_le (6 * q * (f₁ + f₂)) (2 * (f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2))]
      have ha := hq_mul f₁ hf₁; have hb := hq_mul f₂ hf₂
      have hc1 := hff_mul f₁ f₁ hf₁ hf₁; have hc2 := hff_mul f₁ f₂ hf₁ hf₂
      have hc3 := hff_mul f₂ f₂ hf₂ hf₂
      calc |g x| ≤ 6 * |q * f₁| + 6 * |q * f₂| +
            (2 * |f₁ * f₁| + 2 * |f₁ * f₂| + 2 * |f₂ * f₂|) := htri
        _ ≤ 6 * ((1 / Real.sqrt 2) * C * (-x) ^ (-2 : ℝ)) +
              6 * ((1 / Real.sqrt 2) * C * (-x) ^ (-2 : ℝ)) +
              (2 * (C ^ 2 * (-x) ^ (-2 : ℝ)) + 2 * (C ^ 2 * (-x) ^ (-2 : ℝ)) +
                2 * (C ^ 2 * (-x) ^ (-2 : ℝ))) := by gcongr
        _ = Kg * (-x) ^ (-2 : ℝ) := by dsimp only [Kg]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnx.le _) (norm_nonneg _)),
      Real.norm_eq_abs]
    calc (-x) ^ (-(μ : ℝ) / 2) * |g x|
        ≤ (-x) ^ (-(μ : ℝ) / 2) * (Kg * (-x) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hg_bd (Real.rpow_nonneg hnx.le _)
      _ = Kg * (-x) ^ (-(μ : ℝ) / 2 - 2) := by
          rw [mul_left_comm, ← Real.rpow_add hnx, sub_eq_add_neg]
  have hw_sub : Tendsto (fun x : ℝ ↦
      (Real.exp (-ODE.lgPowerPhase (Real.sqrt 2) μ (-x)) * (-x) ^ ((μ : ℝ) / 4)) • w x)
      Filter.atBot (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (2 * C) * (-x) ^ (-(μ : ℝ) / 4 - 2)) Filter.atBot (𝓝 0) :=
      (((tendsto_rpow_neg_atTop (by positivity : 0 < (μ : ℝ) / 4 + 2)).comp
        tendsto_neg_atBot_atTop).const_mul (2 * C)).congr' (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]; congr 2; ring) |> (by simpa only [mul_zero] using ·)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_le_atBot X₀] with x hx
    have hnx : 0 < -x := by linarith
    have hw_bd : |w x| ≤ 2 * C * (-x) ^ (-(μ : ℝ) / 2 - 2) := by
      have h1 := (hX₀ x hx).1.1; have h2 := (hX₀ x hx).1.2
      rw [show w x = (y₁ x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)) -
        (y₂ x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)) by dsimp [w]; ring]
      exact (abs_sub _ _).trans (by
        have hr1 : C₁ * (-x) ^ (-(μ : ℝ) / 2 - 2) ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hnx.le _)
        have hr2 : C₂ * (-x) ^ (-(μ : ℝ) / 2 - 2) ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg hnx.le _)
        linarith)
    have hexp : Real.exp (-ODE.lgPowerPhase (Real.sqrt 2) μ (-x)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos, ODE.lgPowerPhase_apply]
      positivity
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hnx.le _))]
    calc Real.exp (-ODE.lgPowerPhase (Real.sqrt 2) μ (-x)) * (-x) ^ ((μ : ℝ) / 4) * |w x|
        ≤ 1 * (-x) ^ ((μ : ℝ) / 4) * (2 * C * (-x) ^ (-(μ : ℝ) / 2 - 2)) := by gcongr
      _ = 2 * C * (-x) ^ (-(μ : ℝ) / 4 - 2) := by
          rw [one_mul, mul_left_comm, ← Real.rpow_add hnx]; congr 2; ring
  obtain ⟨b, hb_lim, hb'_lim, hb0⟩ := ODE.exists_wkb_exponential_power_neg (𝕜 := ℝ)
    (Real.sqrt_pos.mpr zero_lt_two) (by linarith [Nat.cast_nonneg (α := ℝ) μ]) zero_lt_one
    hg_cont hg_int hw_c2 hw_ode hw_sub
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h0 := hb0 h (-1) le_rfl; dsimp only [w, Pi.sub_apply] at h0; linarith [hlt (-1)]
  have hwkb : Tendsto (fun x : ℝ ↦
      deriv (y₁ - y₂) x / ((-x) ^ ((μ : ℝ) / 2) * (y₁ x - y₂ x)))
      Filter.atBot (𝓝 (Real.sqrt 2)) := by
    have hdiv := hb'_lim.div hb_lim hb_ne
    rw [smul_eq_mul, mul_div_cancel_right₀ _ hb_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hnx : 0 < -x := neg_pos.mpr hx
    have hp1 : (-x) ^ (-(μ : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
    have hp2 : (-x) ^ ((μ : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
    have hexp : Real.exp (ODE.lgPowerPhase (Real.sqrt 2) μ (-x)) ≠ 0 := (Real.exp_pos _).ne'
    have hcomb : (-x) ^ ((μ : ℝ) / 4) / (-x) ^ (-(μ : ℝ) / 4) = (-x) ^ ((μ : ℝ) / 2) := by
      rw [← Real.rpow_sub hnx]; congr 1; ring
    dsimp only [Pi.div_apply, smul_eq_mul]
    change _ = deriv w x / ((-x) ^ ((μ : ℝ) / 2) * w x)
    rw [← hcomb]
    field_simp [hp1, hp2, hexp]
  obtain ⟨hy₁_lim, hdy₁_lim⟩ := tendsto_sub_neg_half_pow_of_atBot hμ hy₁_ode hy₁_exp
  obtain ⟨hy₂_lim, hdy₂_lim⟩ := tendsto_sub_neg_half_pow_of_atBot hμ hy₂_ode hy₂_exp
  have hsharp := lemma_411_energy_diff_sharp_asymptotic hμ zero_lt_one
    (fun x _ ↦ hy₁_cd.contDiffAt) (fun x _ ↦ hy₂_cd.contDiffAt) hy₁_lim hdy₁_lim hy₂_lim hdy₂_lim
    (sq_add_sq_sub_rpow_isBigO_of_sub_leading
      (isBigO_sub_leading_of_atBot hμ hy₁_exp) (isBigO_sub_leading_of_atBot hμ hy₂_exp))
    (Eventually.of_forall hlt) hwkb
  have hnonneg : ∀ᶠ x in Filter.atBot,
      0 ≤ (painleveEnergy μ y₁ x - painleveEnergy μ y₂ x) /
        ((-x) ^ ((μ : ℝ) - 1) * (y₁ x - y₂ x)) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hE := painleveEnergy_sub_pos_of_sq_lt hμ (x₀ := x)
      (hy₁_ode.isRealPainleveIIMuOn isOpen_univ)
      (hy₂_ode.isRealPainleveIIMuOn isOpen_univ) (fun _ _ ↦ Set.mem_univ _)
      (fun _ _ ↦ Set.mem_univ _) (fun t _ ↦ hsq t) (by simpa using hE₁.sub hE₂)
    exact div_nonneg hE.le
      (mul_nonneg (Real.rpow_nonneg (neg_pos.mpr hx).le _) (sub_nonneg.mpr (hlt x).le))
  have hc0 : 0 ≤ -(μ : ℝ) := ge_of_tendsto hsharp hnonneg
  have : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ_pos
  linarith

/-- Identification of any `IsRealHastingsMcLeodType` solution with a global positive `y_{k*}`. -/
theorem eq_decayingSol_of_isRealHastingsMcLeodType {μ : ℕ} (hμ : Odd μ) {kStar : ℝ}
    (hkStar : 0 < kStar) (hbotStar : decayingSingPoint μ kStar = ⊥)
    (hposStar : ∀ x : ℝ, 0 < decayingSol μ kStar x) {y : ℝ → ℝ}
    (hy : IsRealHastingsMcLeodType μ y) : y = decayingSol μ kStar := by
  have hy' := (isRealHastingsMcLeodType_iff μ y).mp hy
  rw [isHastingsMcLeodType_iff] at hy'
  rcases hy' with ⟨hy_c, hy_exp, k, hk, htk⟩
  have hy_ode : IsRealPainleveIIMu μ y := (isComplexLinePainleveIIMu_ofReal_iff μ y).mp hy_c
  have htkR : Tendsto (fun x ↦ y x / genAiryF μ x) atTop (𝓝 k) := by
    refine ((Complex.continuous_re.tendsto (k : ℂ)).comp htk).congr' ?_
    filter_upwards with x
    dsimp only [Function.comp_apply]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  obtain ⟨hbot_k, hy_fn⟩ := eq_decayingSol_of_isRealPainleveIIMu hy_ode htkR
  let yStar := decayingSol μ kStar
  have hyStar_ode := isRealPainleveIIMu_decayingSol_of_eq_bot μ hbotStar
  have hyStar_exp :=
    hasAllOrdersPoincareExpansion_atBot_of_global_pos_odd hμ hkStar hbotStar hposStar
  rcases lt_trichotomy k kStar with hlt | rfl | hgt
  · obtain ⟨_, habs⟩ := abs_decayingSol_lt_of_lt_global_pos hμ hk hlt hbotStar hposStar
    exact absurd (wkb_contradiction_of_two_global_hm_ordered hμ hyStar_ode hy_ode hyStar_exp hy_exp
      (fun x ↦ by rw [hy_fn]; linarith [le_abs_self (decayingSol μ k x), habs x])
      (fun x ↦ by
        have h1 := sq_lt_sq' (by linarith [(abs_lt.mp (habs x)).1]) (abs_lt.mp (habs x)).2
        rw [hy_fn]; exact h1)
      (tendsto_painleveEnergy_atTop μ kStar)
      (by rw [show y = decayingSol μ k from funext hy_fn]; exact tendsto_painleveEnergy_atTop μ k))
      id
  · exact funext hy_fn
  · have hdom_k : ∀ x : ℝ, x ∈ decayingDomain μ k :=
      fun x ↦ (decayingDomain_eq_univ_iff.mpr hbot_k) ▸ Set.mem_univ x
    have hgt_fn := decayingSol_gt_of_gt_global_pos hμ hbotStar hposStar hgt
    exact absurd (wkb_contradiction_of_two_global_hm_ordered hμ hy_ode hyStar_ode hy_exp hyStar_exp
      (fun x ↦ by rw [hy_fn]; exact (hgt_fn x (hdom_k x)).1)
      (fun x ↦ by
        rw [hy_fn]; nlinarith [(hgt_fn x (hdom_k x)).1, hposStar x])
      (by rw [show y = decayingSol μ k from funext hy_fn]; exact tendsto_painleveEnergy_atTop μ k)
      (tendsto_painleveEnergy_atTop μ kStar)) id

/-- Existence and uniqueness of the real Hastings--McLeod-type solution for odd `μ`. -/
theorem existsUnique_isRealHastingsMcLeodType_of_odd {μ : ℕ} (hμ : Odd μ) :
    ∃! y : ℝ → ℝ, IsRealHastingsMcLeodType μ y := by
  obtain ⟨kStar, hkStar, _, _, hbotStar, _, hposStar⟩ := exists_global_pos_decayingSol_of_odd hμ
  exact ⟨decayingSol μ kStar,
    isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hkStar hbotStar hposStar,
    fun _ hy ↦ eq_decayingSol_of_isRealHastingsMcLeodType hμ hkStar hbotStar hposStar hy⟩

/-- Existence and uniqueness of the complex-line Hastings--McLeod-type solution for odd `μ`. -/
theorem existsUnique_isHastingsMcLeodType_of_odd {μ : ℕ} (hμ : Odd μ) :
    ∃! y : ℝ → ℂ, IsHastingsMcLeodType μ y := by
  obtain ⟨yStar, hyStar, huniq⟩ := existsUnique_isRealHastingsMcLeodType_of_odd hμ
  refine ⟨fun x ↦ (yStar x : ℂ), (isRealHastingsMcLeodType_iff μ yStar).mp hyStar, fun y hy ↦ ?_⟩
  have hy' := hy; dsimp only at hy'; rw [isHastingsMcLeodType_iff] at hy'
  rcases hy' with ⟨hy_c, _, k, _, htk⟩
  have hreal := (eq_ofReal_decayingSol_of_isComplexLinePainleveIIMu hy_c htk).2
  have heq_fn : (fun x ↦ ((y x).re : ℂ)) = y := funext fun x ↦ by rw [hreal x]; simp
  have hy_re : IsRealHastingsMcLeodType μ (fun x ↦ (y x).re) := by
    rw [isRealHastingsMcLeodType_iff, heq_fn]; exact hy
  have h1 := huniq _ hy_re
  ext x
  rw [← heq_fn]
  exact congrArg Complex.ofReal (congrFun h1 x)

/-- **Lemma 4.10** (`main.tex:405-434`, direct `IsRealHastingsMcLeodType` form): for `Odd μ`,
two Hastings--McLeod-type solutions with `+∞` parameters `k₂ < k₁` satisfy `y₂ < y₁` and
`V(y₂) < V(y₁)` everywhere on `ℝ`. -/
theorem lemma_hm_order_of_k {μ : ℕ} (hμ : Odd μ) {k₁ k₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealHastingsMcLeodType μ y₁) (hy₂ : IsRealHastingsMcLeodType μ y₂)
    (ht₁ : Tendsto (fun x ↦ y₁ x / genAiryF μ x) atTop (𝓝 k₁))
    (ht₂ : Tendsto (fun x ↦ y₂ x / genAiryF μ x) atTop (𝓝 k₂)) (hk : k₂ < k₁) :
    ∀ x : ℝ, y₂ x < y₁ x ∧ painleveEnergy μ y₂ x < painleveEnergy μ y₁ x := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isRealHastingsMcLeodType_of_odd hμ
  have h12 : y₁ = y₂ := (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm
  rw [h12] at ht₁
  exact absurd (tendsto_nhds_unique ht₁ ht₂) hk.ne'

/-- **Theorem 4.2 (real form)**: for odd `μ : ℕ`, there exists a unique real
Hastings--McLeod-type solution `y : ℝ → ℝ` (which is strictly positive and strictly decreasing on
`ℝ`), while for even `μ : ℕ`, none exists. -/
theorem theorem_hm_main (μ : ℕ) :
    (Odd μ → (∃! y : ℝ → ℝ, IsRealHastingsMcLeodType μ y) ∧
      ∀ y : ℝ → ℝ, IsRealHastingsMcLeodType μ y →
        (∀ x : ℝ, 0 < y x) ∧ (∀ x : ℝ, deriv y x < 0)) ∧
    (Even μ → ¬ ∃ y : ℝ → ℝ, IsRealHastingsMcLeodType μ y) := by
  refine ⟨fun hμ ↦ ⟨existsUnique_isRealHastingsMcLeodType_of_odd hμ, fun y hy ↦ ?_⟩,
    not_exists_isRealHastingsMcLeodType_of_even⟩
  obtain ⟨kStar, hkStar, _, _, hbotStar, _, hposStar⟩ := exists_global_pos_decayingSol_of_odd hμ
  rw [eq_decayingSol_of_isRealHastingsMcLeodType hμ hkStar hbotStar hposStar hy]
  exact ⟨hposStar, strictAnti_decayingSol_of_nonneg_global hμ hkStar hbotStar hposStar⟩

/-- **Theorem 4.2 (complex-line form)**: for odd `μ : ℕ`, there exists a
unique Hastings--McLeod-type solution `y : ℝ → ℂ`, while for even `μ : ℕ`, none exists. -/
theorem theorem_hm_main_complex (μ : ℕ) :
    (Odd μ → ∃! y : ℝ → ℂ, IsHastingsMcLeodType μ y) ∧
    (Even μ → ¬ ∃ y : ℝ → ℂ, IsHastingsMcLeodType μ y) :=
  ⟨existsUnique_isHastingsMcLeodType_of_odd, not_exists_isHastingsMcLeodType_of_even⟩

end Papers.arxiv_2209_01523

