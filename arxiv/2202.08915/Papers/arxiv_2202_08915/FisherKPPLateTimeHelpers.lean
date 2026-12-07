module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08915.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Papers.arxiv_2202_08915.FourierCosineHelpers
import Papers.arxiv_2202_08915.LateTimeHelpers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Analytical Helpers for General 1D Fisher–KPP `H¹` Decay and Late-Time Asymptotics

Internal helper module for `Papers.arxiv_2202_08915.LinearAndFisherKPP`, establishing:
- `fisherKPP_eq_zero_of_initial_eq_zero_helper`: trivial initial data produces zero solution;
- `fisherKPP_modal_variation_of_constants`: Duhamel variation-of-constants identity for modes;
- `fisherKPP_h1_decay_helper`: subcritical (`0 < L < π / 2`) exponential `H¹` decay;
- `fisherKPP_latetime_uniform_helper` / `fisherKPP_latetime_tendsto_helper`: uniform and
  pointwise spatial asymptotic `u(x, t) ~ U₁ exp(-(π²/(4L²) - 1) t) cos(π x / (2L))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped Topology

private def freqH (L : ℝ) (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * Real.pi / (2 * L)

private theorem freqH_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < freqH L n := by
  dsimp [freqH]; positivity

private theorem freqH_mul_eq (L : ℝ) (n : ℕ) (x : ℝ) :
    freqH L n * x = (2 * (n : ℝ) + 1) * Real.pi * x / (2 * L) := by
  dsimp [freqH]; ring

private theorem cos_freqH_right {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    Real.cos (freqH L n * L) = 0 := by
  have heq : freqH L n * L = Real.pi / 2 + (n : ℝ) * Real.pi := by
    dsimp [freqH]; field_simp [hL]; ring
  rw [heq, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
  simp

private theorem hasDerivAt_cos_freqH (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (freqH L n * y))
      (-freqH L n * Real.sin (freqH L n * x)) x :=
  (((hasDerivAt_id x).const_mul (freqH L n)).congr_deriv (mul_one _)).cos.congr_deriv
    (by dsimp; ring)

private theorem hasDerivAt_sin_freqH (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -freqH L n * Real.sin (freqH L n * y))
      (-(freqH L n) ^ 2 * Real.cos (freqH L n * x)) x :=
  ((((((hasDerivAt_id x).const_mul (freqH L n)).congr_deriv (mul_one _)).sin).const_mul
    (-freqH L n))).congr_deriv (by dsimp; ring)

private theorem hasDerivAt_sin_div_freqH {L : ℝ} (hL : 0 < L) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (freqH L n * y) / freqH L n)
      (Real.cos (freqH L n * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.sin (freqH L n * y))
      (freqH L n * Real.cos (freqH L n * x)) x :=
    (((hasDerivAt_id x).const_mul (freqH L n)).congr_deriv (mul_one _)).sin.congr_deriv
      (by dsimp; ring)
  exact (h1.div_const (freqH L n)).congr_deriv (by field_simp [(freqH_pos hL n).ne'])

private theorem ibp_zero_right_kpp {L : ℝ} (hL : 0 ≤ L) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hdf : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hdg : ∀ x ∈ Ioo 0 L, HasDerivAt g (g' x) x)
    (hf' : ContinuousOn f' (Icc 0 L)) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : f 0 * g 0 = 0) (hL_eq : f L * g L = 0) :
    ∫ x in (0 : ℝ)..L, f x * g' x = -∫ x in (0 : ℝ)..L, f' x * g x := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [uIcc_of_le hL]) (by rwa [uIcc_of_le hL])
    (fun x hx ↦ hdf x (by simpa [min_eq_left hL, max_eq_right hL] using hx))
    (fun x hx ↦ hdg x (by simpa [min_eq_left hL, max_eq_right hL] using hx))
    ((hf'.mono (by rw [uIcc_of_le hL])).intervalIntegrable)
    ((hg'.mono (by rw [uIcc_of_le hL])).intervalIntegrable)
  rw [h0, hL_eq, sub_zero] at h1; linarith

private theorem ibp_second_deriv_cos_freqH {L : ℝ} (hL : 0 < L) (n : ℕ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 L)) (hv' : ContinuousOn (deriv v) (Icc 0 L))
    (hv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L))
    (hd1 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x)
    (hd2 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv v) x)
    (hbc0 : deriv v 0 = 0) (hbcL : v L = 0) :
    ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos (freqH L n * x) =
      -(freqH L n) ^ 2 * ∫ x in (0 : ℝ)..L, v x * Real.cos (freqH L n * x) := by
  set k : ℝ := freqH L n
  set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_cont : Continuous (fun x ↦ -k * Real.sin (k * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hibp1 := ibp_zero_right_kpp hL.le hv' hφ_cont.continuousOn
    (fun x hx ↦ (hd2 x hx).hasDerivAt) (fun x _ ↦ hasDerivAt_cos_freqH L n x)
    hv'' hsin_cont.continuousOn (by rw [hbc0, zero_mul])
    (by dsimp [φ, k]; rw [cos_freqH_right hL.ne', mul_zero])
  have hibp2 := ibp_zero_right_kpp hL.le hv hsin_cont.continuousOn
    (fun x hx ↦ (hd1 x hx).hasDerivAt) (fun x _ ↦ hasDerivAt_sin_freqH L n x)
    hv' (continuous_const.mul hφ_cont).continuousOn (by simp) (by rw [hbcL, zero_mul])
  have hcomm : ∫ x in (0 : ℝ)..L, deriv (deriv v) x * φ x =
      ∫ x in (0 : ℝ)..L, φ x * deriv (deriv v) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrhs : ∫ x in (0 : ℝ)..L, v x * (-(k ^ 2) * φ x) =
      -(k ^ 2) * ∫ x in (0 : ℝ)..L, v x * φ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hrhs] at hibp2
  linarith

/-- If a nonnegative classical solution of 1D Fisher–KPP with `u_x(0, t) = 0` and `u(L, t) = 0`
vanishes initially on `[0, L]`, then it vanishes identically for all `t ≥ 0`. -/
theorem fisherKPP_eq_zero_of_initial_eq_zero_helper {L : ℝ} (hL0 : 0 < L) {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hu0 : ∀ x ∈ Icc 0 L, u x 0 = 0) :
    ∀ x ∈ Icc 0 L, ∀ t ≥ 0, u x t = 0 := by
  intro x hx t ht
  refine le_antisymm ?_ (hu_nonneg x hx t ht)
  set T : ℝ := max t 1
  have htT : t ∈ Icc 0 T := ⟨ht, le_max_left t 1⟩
  suffices hle : ∀ y ∈ Icc 0 L, ∀ s ∈ Icc 0 T, u y s ≤ 0 from hle x hx t htT
  by_contra! hnot
  rcases hnot with ⟨y₁, hy₁, s₁, hs₁, hgt₁⟩
  set δ : ℝ := Real.exp (-2 * s₁) * u y₁ s₁
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) hgt₁
  set ε : ℝ := δ / (2 * ((L - y₁) ^ 2 + 3))
  have hε_pos : 0 < ε := by positivity
  let d : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-2 * p.2) * u p.1 p.2 - ε * ((L - p.1) ^ 2 + 3)
  have hd_cont : ContinuousOn d (Icc 0 L ×ˢ Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))).sub
      (continuous_const.mul
        (((continuous_const.sub continuous_fst).pow 2).add continuous_const)).continuousOn
  have hd_y1 : 0 < d (y₁, s₁) := by
    dsimp [d, ε]
    have hdenom : 0 < (L - y₁) ^ 2 + 3 := by positivity
    have heq : δ / (2 * ((L - y₁) ^ 2 + 3)) * ((L - y₁) ^ 2 + 3) = δ / 2 := by
      field_simp [hdenom.ne']
    change δ - δ / (2 * ((L - y₁) ^ 2 + 3)) * ((L - y₁) ^ 2 + 3) > 0
    rw [heq]; linarith
  obtain ⟨⟨x₀, s₀⟩, hxs₀, hmax_d⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(y₁, s₁), ⟨hy₁, hs₁⟩⟩ hd_cont
  have hd_pos : 0 < d (x₀, s₀) := lt_of_lt_of_le hd_y1 (hmax_d ⟨hy₁, hs₁⟩)
  have hx₀ : x₀ ∈ Icc 0 L := hxs₀.1
  have hs₀ : s₀ ∈ Icc 0 T := hxs₀.2
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs₀_eq
    have h1 : d (x₀, 0) = -ε * ((L - x₀) ^ 2 + 3) := by
      dsimp [d]; rw [hu0 x₀ hx₀]; simp
    have h2 : 0 < ε * ((L - x₀) ^ 2 + 3) := by positivity
    rw [hs₀_eq] at hd_pos
    linarith
  have hx₀_ne_L : x₀ ≠ L := by
    intro hx₀_eq
    have h1 : d (L, s₀) = -ε * ((L - L) ^ 2 + 3) := by
      dsimp [d]; rw [hu_bcL s₀ hs₀.1]; simp
    have h2 : 0 < ε * ((L - L) ^ 2 + 3) := by positivity
    rw [hx₀_eq] at hd_pos
    linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 hs₀_ne.symm
  have hx₀_lt_L : x₀ < L := lt_of_le_of_ne hx₀.2 hx₀_ne_L
  have hx₀_ne_0 : x₀ ≠ 0 := by
    intro hx₀_eq
    have hu_dx : HasDerivAt (fun y ↦ u y s₀) 0 0 := by
      have hd := ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde 0 (left_mem_Icc.mpr hL0.le) s₀ hs₀.1)).2.1.hasDerivAt
      rwa [hu_bc0 s₀ hs₀.1] at hd
    have hpen_dx : HasDerivAt (fun y ↦ ε * ((L - y) ^ 2 + 3)) (-2 * ε * L) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) 0 := (hasDerivAt_id 0).const_sub L
      refine (((h1.pow 2).add_const (3 : ℝ)).const_mul ε).congr_deriv ?_; ring
    have hd_x : HasDerivAt (fun y ↦ d (y, s₀)) (2 * ε * L) 0 := by
      refine ((hu_dx.const_mul (Real.exp (-2 * s₀))).sub hpen_dx).congr_deriv ?_; ring
    rw [hx₀_eq] at hmax_d
    have hmax_Ici : IsLocalMaxOn (fun y ↦ d (y, s₀)) (Ici 0) 0 :=
      Filter.Eventually.mono (Icc_mem_nhdsGE hL0) fun y hy ↦ hmax_d ⟨hy, hs₀⟩
    have hnonpos := hmax_Ici.hasDerivWithinAt_Ici_nonpos hd_x.hasDerivWithinAt
    have h2eL : 0 < 2 * ε * L := by positivity
    linarith
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 hx₀_ne_0.symm
  have hmax_t : IsLocalMaxOn (fun r ↦ d (x₀, r)) (Iic s₀) s₀ :=
    Filter.Eventually.mono (Icc_mem_nhdsLE hs₀_pos) fun r hr ↦
      hmax_d ⟨hx₀, ⟨hr.1, le_trans hr.2 hs₀.2⟩⟩
  have hmax_x : IsLocalMax (fun y ↦ d (y, s₀)) x₀ :=
    Filter.Eventually.mono (Ioo_mem_nhds hx₀_pos hx₀_lt_L) fun y hy ↦
      hmax_d ⟨Ioo_subset_Icc_self hy, hs₀⟩
  have hpde0 := (satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x₀ hx₀ s₀ hs₀.1)
  have hd_dt : HasDerivAt (fun r ↦ d (x₀, r))
      (Real.exp (-2 * s₀) * (deriv (fun r ↦ u x₀ r) s₀ - 2 * u x₀ s₀)) s₀ := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s₀)) s₀ :=
      (((hasDerivAt_id s₀).const_mul (-2 : ℝ)).exp).congr_deriv (by simp; ring)
    exact ((hexp.mul hpde0.1.hasDerivAt).sub_const
      (ε * ((L - x₀) ^ 2 + 3))).congr_deriv (by ring)
  have hdt_nonneg : 0 ≤ Real.exp (-2 * s₀) * (deriv (fun r ↦ u x₀ r) s₀ - 2 * u x₀ s₀) :=
    hmax_t.hasDerivWithinAt_Iic_nonneg hd_dt.hasDerivWithinAt
  have hd_x_cont : ContinuousAt (fun y ↦ d (y, s₀)) x₀ :=
    (hd_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, hs₀⟩).continuousAt (Icc_mem_nhds hx₀_pos hx₀_lt_L)
  have hdxx_nonpos : deriv (deriv (fun y ↦ d (y, s₀))) x₀ ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hd_x_cont hmax_x
  have hderiv_d_eq : deriv (fun y ↦ d (y, s₀)) =ᶠ[𝓝 x₀] fun y ↦
      Real.exp (-2 * s₀) * deriv (fun z ↦ u z s₀) y + 2 * ε * (L - y) := by
    filter_upwards [Ioo_mem_nhds hx₀_pos hx₀_lt_L] with y hy
    have huy := ((satisfiesFisherKPP1D_iff _ _ _).mp
      (hu_pde y (Ioo_subset_Icc_self hy) s₀ hs₀.1)).2.1.hasDerivAt
    have hpen_y : HasDerivAt (fun z ↦ ε * ((L - z) ^ 2 + 3)) (-2 * ε * (L - y)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ L - z) (-1) y := (hasDerivAt_id y).const_sub L
      refine (((h1.pow 2).add_const (3 : ℝ)).const_mul ε).congr_deriv ?_; ring
    exact (((huy.const_mul (Real.exp (-2 * s₀))).sub hpen_y).congr_deriv (by ring)).deriv
  have hdxx_at : deriv (deriv (fun y ↦ d (y, s₀))) x₀ =
      Real.exp (-2 * s₀) * deriv (deriv (fun z ↦ u z s₀)) x₀ - 2 * ε := by
    rw [hderiv_d_eq.deriv_eq]
    have huxx := hpde0.2.2.1.hasDerivAt
    have hpen_xx : HasDerivAt (fun y ↦ 2 * ε * (L - y)) (-2 * ε) x₀ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) x₀ := (hasDerivAt_id x₀).const_sub L
      refine (h1.const_mul (2 * ε)).congr_deriv ?_; ring
    exact (((huxx.const_mul (Real.exp (-2 * s₀))).add hpen_xx).congr_deriv (by ring)).deriv
  rw [hdxx_at] at hdxx_nonpos
  have hdiff_le : deriv (fun r ↦ u x₀ r) s₀ - 2 * u x₀ s₀ ≤
      deriv (deriv (fun z ↦ u z s₀)) x₀ - u x₀ s₀ := by
    have hpde_eq := hpde0.2.2.2
    have hu_sq : 0 ≤ u x₀ s₀ ^ 2 := sq_nonneg _
    linarith [show u x₀ s₀ * (1 - u x₀ s₀) = u x₀ s₀ - u x₀ s₀ ^ 2 by ring]
  have hcomb : 0 ≤ Real.exp (-2 * s₀) * (-u x₀ s₀) + 2 * ε := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos (-2 * s₀)).le
    linarith
  have hd_eq : Real.exp (-2 * s₀) * u x₀ s₀ = d (x₀, s₀) + ε * ((L - x₀) ^ 2 + 3) := by
    dsimp [d]; ring
  have hpen_ge : 3 * ε ≤ ε * ((L - x₀) ^ 2 + 3) := by
    nlinarith [sq_nonneg (L - x₀)]
  linarith

/-- Duhamel variation-of-constants formula for the `n`-th half-range cosine Fourier mode
of any classical solution of 1D Fisher–KPP (`u_t = u_xx + u(1 - u)` with `u_x(0, ·) = 0`,
`u(L, ·) = 0`). -/
theorem fisherKPP_modal_variation_of_constants {L t : ℝ} (hL0 : 0 < L) (ht : 0 ≤ t)
    {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesFisherKPP1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0)
    (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t))
    (n : ℕ) :
    let k : ℝ := (2 * (n : ℝ) + 1) * Real.pi / (2 * L)
    let lam_n : ℝ := k ^ 2 - 1
    (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (k * x) =
      Real.exp (-lam_n * t) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (k * x)) -
        ∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
          ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)) := by
  intro k lam_n
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hk_eq : k = freqH L n := rfl
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  let a : ℝ → ℝ := fun s ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x s * φ x
  let b : ℝ → ℝ := fun s ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x
  have hut_eq : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u x r) s = deriv (deriv (fun y ↦ u y s)) x + u x s * (1 - u x s) :=
    fun x hx s hs ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.2
  have ha_cont : ContinuousOn a (Icc 0 t) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
      (hu_cont.mul (hφ_cont.comp continuous_fst).continuousOn) continuousOn_const
      continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
      (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
  have hb_cont : ContinuousOn b (Icc 0 t) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
      ((hu_cont.pow 2).mul (hφ_cont.comp continuous_fst).continuousOn) continuousOn_const
      continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
      (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u p.1 r) p.2)
      (Icc 0 L ×ˢ Icc 0 t) :=
    (huxx_cont.add (hu_cont.mul (continuousOn_const.sub hu_cont))).congr
      fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2
  have ha_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt a (-lam_n * a s - b s) s := by
    intro s hs
    have hs_mem := Ioo_subset_Icc_self hs
    have hF_cont : ContinuousOn (Function.uncurry (fun x r ↦ u x r * φ x))
        (Icc 0 L ×ˢ Icc 0 t) :=
      hu_cont.mul (hφ_cont.comp continuous_fst).continuousOn
    have hF'_cont : ContinuousOn (Function.uncurry (fun x r ↦ deriv (fun q ↦ u x q) r * φ x))
        (Icc 0 L ×ˢ Icc 0 t) :=
      hut_cont.mul (hφ_cont.comp continuous_fst).continuousOn
    have hdw := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hF_cont hF'_cont
      (fun x hx r hr ↦ ((((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x hx r hr)).1.hasDerivAt).mul_const (φ x)).hasDerivWithinAt)
      hs_mem (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr hL0.le)
      (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hL0.le)
      (hasDerivWithinAt_const s (Icc 0 t) 0) (hasDerivWithinAt_const s (Icc 0 t) L)
    have hd_int : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..L, u x r * φ x)
        (∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x) s :=
      (hdw.congr_deriv (by simp only [mul_zero, sub_self, zero_add])).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_mem
    have hux_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (fun y ↦ u y r) x) hux_cont hs_mem
    have huxx_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_mem
    have hibp := ibp_second_deriv_cos_freqH hL0 n hu_slice hux_slice huxx_slice
      (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.1)
      (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.2.1)
      (hu_bc0 s hs_mem) (hu_bcL s hs_mem)
    have hi1 : IntervalIntegrable (fun x ↦ deriv (deriv (fun y ↦ u y s)) x * φ x) volume 0 L :=
      ((huxx_slice.mul hφ_cont.continuousOn).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x ↦ u x s * φ x) volume 0 L :=
      ((hu_slice.mul hφ_cont.continuousOn).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
    have hi3 : IntervalIntegrable (fun x ↦ u x s ^ 2 * φ x) volume 0 L :=
      (((hu_slice.pow 2).mul hφ_cont.continuousOn).mono
        (by rw [uIcc_of_le hL0.le])).intervalIntegrable
    have hcongr : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        ∫ x in (0 : ℝ)..L,
          (deriv (deriv (fun y ↦ u y s)) x * φ x + u x s * φ x - u x s ^ 2 * φ x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL0.le] at hx; rw [hut_eq x hx s hs_mem]; ring
    have hsplit : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        -lam_n * (∫ x in (0 : ℝ)..L, u x s * φ x) - ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x := by
      rw [hcongr, intervalIntegral.integral_sub (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
      dsimp [φ, lam_n] at hibp ⊢
      rw [← hk_eq] at hibp; rw [hibp]; ring
    refine (hd_int.const_mul (2 / L)).congr_deriv ?_
    dsimp [a, b]; rw [hsplit]; ring
  let g : ℝ → ℝ := fun r ↦ Real.exp (lam_n * r) * a r
  let g' : ℝ → ℝ := fun r ↦ -Real.exp (lam_n * r) * b r
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ha_cont
  have hg'_cont : ContinuousOn g' (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.neg).mul hb_cont
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (lam_n * r)) (lam_n * Real.exp (lam_n * s)) s :=
      (((hasDerivAt_id s).const_mul lam_n).exp).congr_deriv (by dsimp; ring)
    exact (h1.mul (ha_deriv s hs)).congr_deriv (by dsimp [g']; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    ((hg'_cont.mono (by rw [uIcc_of_le ht])).intervalIntegrable)
  dsimp [g] at hint
  simp only [mul_zero, Real.exp_zero, one_mul] at hint
  have hmul_int : Real.exp (-lam_n * t) * ∫ s in (0 : ℝ)..t, g' s =
      -∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) * b s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [g']
    calc Real.exp (-lam_n * t) * (-Real.exp (lam_n * s) * b s)
        = -(Real.exp (-lam_n * t) * Real.exp (lam_n * s) * b s) := by ring
      _ = -(Real.exp (-lam_n * (t - s)) * b s) := by
          rw [← Real.exp_add]; congr 2; ring_nf
  have hsub : Real.exp (-lam_n * t) * (Real.exp (lam_n * t) * a t - a 0) =
      Real.exp (-lam_n * t) * ∫ s in (0 : ℝ)..t, g' s := by
    rw [← hint]
  have hleft : Real.exp (-lam_n * t) * (Real.exp (lam_n * t) * a t - a 0) =
      a t - Real.exp (-lam_n * t) * a 0 := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add]
    simp
  rw [hleft, hmul_int] at hsub
  have hat : a t = Real.exp (-lam_n * t) * a 0 - ∫ s in (0 : ℝ)..t,
      Real.exp (-lam_n * (t - s)) * b s := by linarith
  simpa [a, b] using hat

private theorem summable_inv_freqH_sq {L : ℝ} (hL0 : 0 < L) :
    Summable (fun n : ℕ ↦ (freqH L n ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((2 * L / Real.pi) ^ 2) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)).mul_left _
  have hshift := (summable_nat_add_iff 1).mpr hnat
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
  have h1 : ((n + 1 : ℕ) : ℝ) * (Real.pi / (2 * L)) ≤ freqH L n := by
    dsimp [freqH]
    rw [mul_div_assoc']
    gcongr
    push_cast; linarith
  have h1_pos : 0 < ((n + 1 : ℕ) : ℝ) * (Real.pi / (2 * L)) := by positivity
  have hsq : (((n + 1 : ℕ) : ℝ) * (Real.pi / (2 * L))) ^ 2 ≤ freqH L n ^ 2 :=
    pow_le_pow_left₀ h1_pos.le h1 2
  calc (freqH L n ^ 2)⁻¹
      ≤ ((((n + 1 : ℕ) : ℝ) * (Real.pi / (2 * L))) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq
    _ = (2 * L / Real.pi) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        field_simp [Real.pi_pos.ne', hL0.ne']

/-- Subcritical exponential `H¹` decay (`0 < L < π / 2`) for general nonnegative classical
solutions of 1D Fisher–KPP on `[0, L] × [0, ∞)` with `u_x(0, t) = 0` and `u(L, t) = 0`. -/
theorem fisherKPP_h1_decay_helper {L : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∃ C₁ ≥ 0, ∀ t ≥ 0, ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2 ≤
      C₁ * Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) := by
  set lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  refine ⟨hlam, ?_⟩
  obtain ⟨C₀, hC₀, hbarrier⟩ :=
    fisherKPP_cos_barrier hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hux_cont
  have hu_bd : ∀ x ∈ Icc 0 L, ∀ s ≥ 0, 0 ≤ u x s ∧ u x s ≤ C₀ * Real.exp (-lam * s) :=
    fun x hx s hs ↦ ⟨hu_nonneg x hx s hs,
      (hbarrier x hx s hs).trans (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))⟩
  have huxx0 : deriv (deriv (fun y ↦ u y 0)) L = 0 :=
    fisherKPP_uxx_right_eq_zero_Ici le_rfl (hu_pde L (right_mem_Icc.mpr hL0.le) 0 le_rfl) hu_bcL
  have hpar0 := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont le_rfl)
    (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx 0 le_rfl)).2.1)
    (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx 0 le_rfl)).2.2.1)
    (hu_bc0 0 le_rfl) (hu_bcL 0 le_rfl) huxx0).2
  set a0 : ℕ → ℝ := fun n ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (freqH L n * x)
  have hpar0' : HasSum (fun n : ℕ ↦ freqH L n ^ 2 * a0 n ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2) :=
    hpar0.congr_fun fun n ↦ by dsimp [a0]; simp_rw [freqH_mul_eq]; rfl
  have hk0_pos : 0 < freqH L 0 := freqH_pos hL0 0
  set K₀ : ℝ := max (2 * C₀ ^ 2 * freqH L 0 ^ 2 / lam) (18 * C₀ ^ 2 / 7)
  have hK₀ : 0 ≤ K₀ := by positivity
  set S_inv : ℝ := ∑' n : ℕ, (freqH L n ^ 2)⁻¹
  have hS_inv_sum : Summable (fun n : ℕ ↦ (freqH L n ^ 2)⁻¹) := summable_inv_freqH_sq hL0
  have hS_inv_nn : 0 ≤ S_inv := tsum_nonneg fun _ ↦ by positivity
  set E₀ : ℝ := (2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2
  have hE₀ : 0 ≤ E₀ := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hL0.le fun _ _ ↦ sq_nonneg _)
  set C₁ : ℝ := (L / 2) * (2 * E₀ + 2 * K₀ ^ 2 * S_inv)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁, hC₁, fun t ht ↦ ?_⟩
  have huxxt : deriv (deriv (fun y ↦ u y t)) L = 0 :=
    fisherKPP_uxx_right_eq_zero_Ici ht (hu_pde L (right_mem_Icc.mpr hL0.le) t ht) hu_bcL
  have hpart := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont ht)
    (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx t ht)).2.1)
    (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx t ht)).2.2.1)
    (hu_bc0 t ht) (hu_bcL t ht) huxxt).2
  set at_ : ℕ → ℝ := fun n ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (freqH L n * x)
  have hpart' : HasSum (fun n : ℕ ↦ freqH L n ^ 2 * at_ n ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2) :=
    hpart.congr_fun fun n ↦ by dsimp [at_]; simp_rw [freqH_mul_eq]; rfl
  have hterm_le : ∀ n : ℕ,
      freqH L n ^ 2 * at_ n ^ 2 ≤
        Real.exp (-2 * lam * t) * (2 * (freqH L n ^ 2 * a0 n ^ 2) +
          2 * K₀ ^ 2 * (freqH L n ^ 2)⁻¹) := by
    intro n
    set k : ℝ := freqH L n
    set lam_n : ℝ := k ^ 2 - 1
    have hk_pos : 0 < k := freqH_pos hL0 n
    have hlam0_eq : freqH L 0 ^ 2 - 1 = lam := by
      dsimp [freqH, lam]; field_simp [hL0.ne']; ring
    have hfreq_ge : freqH L 0 ≤ k := by
      dsimp [k, freqH]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) (by positivity)
      simp only [Nat.cast_zero, mul_zero, zero_add]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlam_ge : lam ≤ lam_n := by
      dsimp [lam_n]; rw [← hlam0_eq]; nlinarith [hk0_pos.le]
    have hlam_pos : 0 < lam_n := lt_of_lt_of_le hlam hlam_ge
    have hvoc := fisherKPP_modal_variation_of_constants hL0 ht
      (fun x hx s hs ↦ hu_pde x hx s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
      (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) n
    have hb_bd : ∀ s ∈ Icc 0 t,
        |(2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)| ≤
          2 * C₀ ^ 2 * Real.exp (-2 * lam * s) := by
      intro s hs
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / L)]
      have hi : ‖∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)‖ ≤
          (C₀ ^ 2 * Real.exp (-2 * lam * s)) * |L - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le hL0.le] at hx
        have hx' : x ∈ Icc 0 L := Ioc_subset_Icc_self hx
        have hux := hu_bd x hx' s hs.1
        rw [Real.norm_eq_abs, abs_mul]
        calc |u x s ^ 2| * |Real.cos (k * x)|
            ≤ (C₀ * Real.exp (-lam * s)) ^ 2 * 1 := by
              refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ hux.1 hux.2 2
          _ = C₀ ^ 2 * Real.exp (-2 * lam * s) := by
              rw [mul_one, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [sub_zero, abs_of_pos hL0, Real.norm_eq_abs] at hi
      calc (2 / L) * |∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)|
          ≤ (2 / L) * (C₀ ^ 2 * Real.exp (-2 * lam * s) * L) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 2 * C₀ ^ 2 * Real.exp (-2 * lam * s) := by field_simp [hL0.ne']
    have hint_cont : ContinuousOn (fun s ↦ Real.exp (-lam_n * (t - s)) *
        ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))) (Icc 0 t) := by
      have hφ_cont : Continuous (fun x ↦ Real.cos (k * x)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      refine (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul ?_
      exact continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
        (((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).pow 2).mul
          (hφ_cont.comp continuous_fst).continuousOn)
        continuousOn_const continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
        (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
    have hduh_bd : k * |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
        ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))| ≤
        (K₀ / k) * Real.exp (-lam * t) := by
      rcases n with _ | m
      · have hlam_eq : lam_n = lam := hlam0_eq
        have hk_eq0 : k = freqH L 0 := rfl
        have hmaj : ∫ s in (0 : ℝ)..t,
            ‖Real.exp (-lam_n * (t - s)) *
              ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))‖ ≤
            ∫ s in (0 : ℝ)..t, 2 * C₀ ^ 2 * Real.exp (-lam * t) * Real.exp (-lam * s) := by
          refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
          · exact ((hint_cont.norm).mono (by rw [uIcc_of_le ht])).intervalIntegrable
          · exact (((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousOn).mono
                (by rw [uIcc_of_le ht])).intervalIntegrable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (-lam_n * (t - s)) *
                  |(2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)|
                ≤ Real.exp (-lam * (t - s)) * (2 * C₀ ^ 2 * Real.exp (-2 * lam * s)) := by
                  rw [hlam_eq]
                  exact mul_le_mul_of_nonneg_left (hb_bd s hs) (Real.exp_pos _).le
              _ = 2 * C₀ ^ 2 * Real.exp (-lam * t) * Real.exp (-lam * s) := by
                  have hexp : Real.exp (-lam * (t - s)) * Real.exp (-2 * lam * s) =
                      Real.exp (-lam * t) * Real.exp (-lam * s) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  rw [← mul_assoc, mul_comm (Real.exp (-lam * (t - s))) _, mul_assoc, hexp]; ring
        have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm ht).trans hmaj
        have hint_val : ∫ s in (0 : ℝ)..t, 2 * C₀ ^ 2 * Real.exp (-lam * t) * Real.exp (-lam * s) ≤
            (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) := by
          have h1 : ∫ s in (0 : ℝ)..t, 2 * C₀ ^ 2 * Real.exp (-lam * t) * Real.exp (-lam * s) =
              (2 * C₀ ^ 2 * Real.exp (-lam * t)) * ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) := by
            rw [← intervalIntegral.integral_const_mul]
          rw [h1]
          have hd : ∀ s ∈ Ioo 0 t,
              HasDerivAt (fun r ↦ -Real.exp (-lam * r) / lam) (Real.exp (-lam * s)) s :=
            fun s _ ↦ by
              have h := ((((hasDerivAt_id s).const_mul (-lam)).congr_deriv
                (mul_one (-lam))).exp.neg.div_const lam).congr_deriv
                (by rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hlam.ne'])
              exact h
          have hc_exp : ContinuousOn (fun r ↦ -Real.exp (-lam * r) / lam) (Icc 0 t) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const
              lam).continuousOn
          have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc_exp hd
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono
              (by rw [uIcc_of_le ht])).intervalIntegrable
          rw [hint_exp]
          have hle_exp : (-Real.exp (-lam * t) / lam - -Real.exp (-lam * 0) / lam) ≤ 1 / lam := by
            simp only [mul_zero, Real.exp_zero]
            have hp : 0 ≤ Real.exp (-lam * t) / lam := by positivity
            linarith [show -Real.exp (-lam * t) / lam - -1 / lam =
              1 / lam - Real.exp (-lam * t) / lam by ring]
          calc 2 * C₀ ^ 2 * Real.exp (-lam * t) *
                (-Real.exp (-lam * t) / lam - -Real.exp (-lam * 0) / lam)
              ≤ 2 * C₀ ^ 2 * Real.exp (-lam * t) * (1 / lam) :=
                mul_le_mul_of_nonneg_left hle_exp (by positivity)
            _ = (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) := by ring
        rw [Real.norm_eq_abs] at hnorm_le
        have hstep := hnorm_le.trans hint_val
        calc k * |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))|
            ≤ k * ((2 * C₀ ^ 2 / lam) * Real.exp (-lam * t)) :=
              mul_le_mul_of_nonneg_left hstep hk_pos.le
          _ = ((2 * C₀ ^ 2 * freqH L 0 ^ 2 / lam) / k) * Real.exp (-lam * t) := by
              rw [hk_eq0]; field_simp [hk0_pos.ne', hlam.ne']
          _ ≤ (K₀ / k) * Real.exp (-lam * t) := by
              gcongr; exact le_max_left _ _
      · set r_gap : ℝ := lam_n - 2 * lam
        have hk_ge_3 : 3 * freqH L 0 ≤ k := by
          dsimp [k, freqH]
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast
          nlinarith only [Real.pi_pos, hm0]
        have hgap_ge : (7 / 9) * k ^ 2 ≤ r_gap := by
          dsimp [r_gap, lam_n]
          rw [← hlam0_eq]
          nlinarith [hk_ge_3, hk0_pos.le]
        have hgap_pos : 0 < r_gap := lt_of_lt_of_le (by positivity) hgap_ge
        have hmaj : ∫ s in (0 : ℝ)..t,
            ‖Real.exp (-lam_n * (t - s)) *
              ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))‖ ≤
            ∫ s in (0 : ℝ)..t,
              2 * C₀ ^ 2 * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
          refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
          · exact ((hint_cont.norm).mono (by rw [uIcc_of_le ht])).intervalIntegrable
          · exact (((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).mono
                (by rw [uIcc_of_le ht])).intervalIntegrable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (-lam_n * (t - s)) *
                  |(2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)|
                ≤ Real.exp (-lam_n * (t - s)) * (2 * C₀ ^ 2 * Real.exp (-2 * lam * s)) :=
                  mul_le_mul_of_nonneg_left (hb_bd s hs) (Real.exp_pos _).le
              _ = 2 * C₀ ^ 2 * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
                  have hexp : Real.exp (-lam_n * (t - s)) * Real.exp (-2 * lam * s) =
                      Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
                    dsimp [r_gap]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  rw [← mul_assoc, mul_comm (Real.exp (-lam_n * (t - s))) _, mul_assoc, hexp]; ring
        have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm ht).trans hmaj
        have hint_val : ∫ s in (0 : ℝ)..t,
              2 * C₀ ^ 2 * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) ≤
            (2 * C₀ ^ 2 / r_gap) * Real.exp (-2 * lam * t) := by
          have h1 : ∫ s in (0 : ℝ)..t,
                2 * C₀ ^ 2 * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) =
              (2 * C₀ ^ 2 * Real.exp (-2 * lam * t)) *
                ∫ s in (0 : ℝ)..t, Real.exp (-r_gap * (t - s)) := by
            rw [← intervalIntegral.integral_const_mul]
          rw [h1]
          have hd : ∀ s ∈ Ioo 0 t,
              HasDerivAt (fun r ↦ Real.exp (-r_gap * (t - r)) / r_gap)
                (Real.exp (-r_gap * (t - s))) s := fun s _ ↦ by
            have h1' : HasDerivAt (fun r : ℝ ↦ -r_gap * (t - r)) r_gap s := by
              have h0 := (hasDerivAt_id s).const_sub t
              exact (h0.const_mul (-r_gap)).congr_deriv (by ring)
            exact (h1'.exp.div_const r_gap).congr_deriv
              (by field_simp [hgap_pos.ne'])
          have hc_exp : ContinuousOn (fun r ↦ Real.exp (-r_gap * (t - r)) / r_gap) (Icc 0 t) :=
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).div_const
                r_gap).continuousOn
          have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc_exp hd
            (((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mono
                (by rw [uIcc_of_le ht])).intervalIntegrable
          rw [hint_exp]
          have hle_exp : Real.exp (-r_gap * (t - t)) / r_gap - Real.exp (-r_gap * (t - 0)) / r_gap ≤
              1 / r_gap := by
            simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
            have hp : 0 ≤ Real.exp (-r_gap * t) / r_gap := by positivity
            linarith
          calc 2 * C₀ ^ 2 * Real.exp (-2 * lam * t) *
                (Real.exp (-r_gap * (t - t)) / r_gap - Real.exp (-r_gap * (t - 0)) / r_gap)
              ≤ 2 * C₀ ^ 2 * Real.exp (-2 * lam * t) * (1 / r_gap) :=
                mul_le_mul_of_nonneg_left hle_exp (by positivity)
            _ = (2 * C₀ ^ 2 / r_gap) * Real.exp (-2 * lam * t) := by ring
        rw [Real.norm_eq_abs] at hnorm_le
        have hexp_le : Real.exp (-2 * lam * t) ≤ Real.exp (-lam * t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hstep := hnorm_le.trans hint_val
        calc k * |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))|
            ≤ k * ((2 * C₀ ^ 2 / r_gap) * Real.exp (-2 * lam * t)) :=
              mul_le_mul_of_nonneg_left hstep hk_pos.le
          _ ≤ k * ((2 * C₀ ^ 2 / ((7 / 9) * k ^ 2)) * Real.exp (-lam * t)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hexp_le (Real.exp_pos _).le
                (by positivity)) hk_pos.le
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_ge
          _ = ((18 * C₀ ^ 2 / 7) / k) * Real.exp (-lam * t) := by
              field_simp [hk_pos.ne']; ring
          _ ≤ (K₀ / k) * Real.exp (-lam * t) := by
              gcongr; exact le_max_right _ _
    have htri : k * |at_ n| ≤
        k * (Real.exp (-lam * t) * |a0 n|) + (K₀ / k) * Real.exp (-lam * t) := by
      have hat_eq : at_ n = Real.exp (-lam_n * t) * a0 n -
          ∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
            ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x)) := hvoc
      have habs : |at_ n| ≤ Real.exp (-lam_n * t) * |a0 n| +
          |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
            ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))| := by
        rw [hat_eq]
        calc |Real.exp (-lam_n * t) * a0 n - ∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))|
            ≤ |Real.exp (-lam_n * t) * a0 n| +
                |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                  ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))| :=
              abs_sub _ _
          _ = Real.exp (-lam_n * t) * |a0 n| +
                |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                  ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-lam_n * t) ≤ Real.exp (-lam * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc k * |at_ n|
          ≤ k * (Real.exp (-lam_n * t) * |a0 n| +
              |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))|) :=
            mul_le_mul_of_nonneg_left habs hk_pos.le
        _ = k * (Real.exp (-lam_n * t) * |a0 n|) +
              k * |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * Real.cos (k * x))| := by ring
        _ ≤ k * (Real.exp (-lam * t) * |a0 n|) + (K₀ / k) * Real.exp (-lam * t) := by
            refine add_le_add ?_ hduh_bd
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
              hk_pos.le
    have hsq1 : (k * |at_ n|) ^ 2 ≤
        (k * (Real.exp (-lam * t) * |a0 n|) + (K₀ / k) * Real.exp (-lam * t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri 2
    have hsq2 : (k * (Real.exp (-lam * t) * |a0 n|) + (K₀ / k) * Real.exp (-lam * t)) ^ 2 ≤
        2 * (k * (Real.exp (-lam * t) * |a0 n|)) ^ 2 +
          2 * ((K₀ / k) * Real.exp (-lam * t)) ^ 2 := by
      nlinarith [sq_nonneg (k * (Real.exp (-lam * t) * |a0 n|) - (K₀ / k) * Real.exp (-lam * t))]
    have hexp2 : Real.exp (-lam * t) ^ 2 = Real.exp (-2 * lam * t) := by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hfin := hsq1.trans hsq2
    have hsq_at : freqH L n ^ 2 * at_ n ^ 2 = (k * |at_ n|) ^ 2 := by
      rw [mul_pow k |at_ n| 2, sq_abs]
    calc freqH L n ^ 2 * at_ n ^ 2
        = (k * |at_ n|) ^ 2 := hsq_at
      _ ≤ 2 * (k * (Real.exp (-lam * t) * |a0 n|)) ^ 2 +
            2 * ((K₀ / k) * Real.exp (-lam * t)) ^ 2 := hfin
      _ = Real.exp (-2 * lam * t) *
            (2 * (freqH L n ^ 2 * a0 n ^ 2) + 2 * K₀ ^ 2 * (freqH L n ^ 2)⁻¹) := by
          have hk_def : freqH L n = k := rfl
          calc 2 * (k * (Real.exp (-lam * t) * |a0 n|)) ^ 2 +
                2 * ((K₀ / k) * Real.exp (-lam * t)) ^ 2
              = 2 * (k ^ 2 * (Real.exp (-lam * t) ^ 2 * |a0 n| ^ 2)) +
                  2 * ((K₀ / k) ^ 2 * Real.exp (-lam * t) ^ 2) := by ring
            _ = Real.exp (-2 * lam * t) *
                  (2 * (freqH L n ^ 2 * a0 n ^ 2) + 2 * K₀ ^ 2 * (freqH L n ^ 2)⁻¹) := by
                rw [sq_abs, hexp2, hk_def]; field_simp [hk_pos.ne']
  have hrhs_sum : HasSum
      (fun n : ℕ ↦ Real.exp (-2 * lam * t) *
        (2 * (freqH L n ^ 2 * a0 n ^ 2) + 2 * K₀ ^ 2 * (freqH L n ^ 2)⁻¹))
      (Real.exp (-2 * lam * t) * (2 * E₀ + 2 * K₀ ^ 2 * S_inv)) := by
    have h1 : HasSum (fun n : ℕ ↦ 2 * (freqH L n ^ 2 * a0 n ^ 2)) (2 * E₀) :=
      hpar0'.mul_left 2
    have h2 : HasSum (fun n : ℕ ↦ 2 * K₀ ^ 2 * (freqH L n ^ 2)⁻¹) (2 * K₀ ^ 2 * S_inv) :=
      hS_inv_sum.hasSum.mul_left (2 * K₀ ^ 2)
    exact (h1.add h2).mul_left (Real.exp (-2 * lam * t))
  have hineq := hasSum_le hterm_le hpart' hrhs_sum
  calc ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2
      = (L / 2) * ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2) := by
        field_simp [hL0.ne']
    _ ≤ (L / 2) * (Real.exp (-2 * lam * t) * (2 * E₀ + 2 * K₀ ^ 2 * S_inv)) :=
        mul_le_mul_of_nonneg_left hineq (by positivity)
    _ = C₁ * Real.exp (-2 * lam * t) := by dsimp [C₁]; ring

private theorem summable_inv_odd_sq :
    Summable (fun m : ℕ ↦ ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
  have hnat : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)
  have hshift := (summable_nat_add_iff 1).mpr hnat
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift
  have hm : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm 2)

private theorem pow_three_div_six_le_exp_kpp {y : ℝ} (hy : 0 ≤ y) : y ^ 3 / 6 ≤ Real.exp y := by
  have h0 : ∀ x ≥ 0, (1 : ℝ) ≤ Real.exp x := fun x hx ↦ Real.one_le_exp hx
  have h1 : ∀ x ≥ 0, x ≤ Real.exp x - 1 := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn)
        (f' := fun z ↦ Real.exp z - 1)
        (fun z _ ↦ (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).hasDerivWithinAt)
        fun z hz ↦ sub_nonneg.mpr (h0 z (show 0 < z by simpa [interior_Ici] using hz).le)
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, sub_self] at hle; linarith
  have h2 : ∀ x ≥ 0, x ^ 2 / 2 ≤ Real.exp x - 1 - x := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z - z ^ 2 / 2) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        ((((Real.continuous_exp.sub continuous_const).sub continuous_id).sub
          ((continuous_pow 2).div_const 2)).continuousOn)
        (f' := fun z ↦ Real.exp z - 1 - z)
        (fun z _ ↦ by
          have hz2 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp z).sub_const 1).sub
            (hasDerivAt_id z)).sub hz2).hasDerivWithinAt)
        fun z hz ↦ sub_nonneg.mpr (h1 z (show 0 < z by simpa [interior_Ici] using hz).le)
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hle
    linarith
  have h3 : ∀ x ≥ 0, x ^ 3 / 6 ≤ Real.exp x - 1 - x - x ^ 2 / 2 := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (((((Real.continuous_exp.sub continuous_const).sub continuous_id).sub
          ((continuous_pow 2).div_const 2)).sub ((continuous_pow 3).div_const 6)).continuousOn)
        (f' := fun z ↦ Real.exp z - 1 - z - z ^ 2 / 2)
        (fun z _ ↦ by
          have hz2 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
          have hz3 : HasDerivAt (fun w : ℝ ↦ w ^ 3 / 6) (z ^ 2 / 2) z :=
            ((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by ring)
          exact (((((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).sub hz2).sub
            hz3).hasDerivWithinAt)
        fun z hz ↦ sub_nonneg.mpr (h2 z (show 0 < z by simpa [interior_Ici] using hz).le)
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hle
    linarith
  have h4 := h3 y hy
  have h5 : 0 ≤ 1 + y + y ^ 2 / 2 := by positivity
  linarith

private theorem summable_odd_exp_decay_kpp {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) := by
  have hnat : Summable (fun m : ℕ ↦ (5 * 6 / (27 * c ^ 3)) * ((m : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)).mul_left _
  have hshift : Summable (fun m : ℕ ↦
      (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have h3 : 0 ≤ 3 * ((m + 1 : ℕ) : ℝ) * c := by positivity
    have hexp_ge := pow_three_div_six_le_exp_kpp h3
    have hexp_pos : 0 < Real.exp (3 * ((m + 1 : ℕ) : ℝ) * c) := Real.exp_pos _
    have hneg : Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c) ≤
        6 / (3 * ((m + 1 : ℕ) : ℝ) * c) ^ 3 := by
      rw [show -3 * ((m + 1 : ℕ) : ℝ) * c = -(3 * ((m + 1 : ℕ) : ℝ) * c) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ hexp_pos (by positivity)]
      linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlin : 2 * ((m + 1 + 1 : ℕ) : ℝ) + 1 ≤ 5 * ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c)
        ≤ (5 * ((m + 1 : ℕ) : ℝ)) * (6 / (3 * ((m + 1 : ℕ) : ℝ) * c) ^ 3) :=
          mul_le_mul hlin hneg (Real.exp_pos _).le (by positivity)
      _ = (5 * 6 / (27 * c ^ 3)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [hm1_pos.ne', hc.ne']; ring
  exact (summable_nat_add_iff 1).mp hshift

/-- Uniform late-time fundamental-mode asymptotic on `x ∈ [0, L)` (`t → ∞`) and strict
positivity `U₁ > 0` for any nontrivial nonnegative classical solution of 1D Fisher–KPP on
`[0, L] × [0, ∞)` (`0 < L < π / 2`). -/
theorem fisherKPP_latetime_uniform_helper {L U1 : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0)
    (htend : Tendsto (fun t ↦ Real.exp ((Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
      ((2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 U1)) :
    0 < U1 ∧ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Ico 0 L,
      |u x t / (U1 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L))) - 1| < ε := by
  set lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  obtain ⟨C₀, hC₀, hbarrier⟩ :=
    fisherKPP_cos_barrier hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hux_cont
  have hU1_pos : 0 < U1 := fisherKPP_U1_pos hL0 hL hC₀ hu_nonneg hu_pde hu_bc0 hu_bcL
    hu_cont hux_cont huxx_cont hbarrier hx_pos htend
  refine ⟨hU1_pos, fun ε hε ↦ ?_⟩
  obtain ⟨_, C₁, hC₁, hh1⟩ :=
    fisherKPP_h1_decay_helper hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont
  have hu_bd : ∀ x ∈ Icc 0 L, ∀ s ≥ 0, 0 ≤ u x s ∧ u x s ≤ C₀ * Real.exp (-lam * s) :=
    fun x hx s hs ↦ ⟨hu_nonneg x hx s hs,
      (hbarrier x hx s hs).trans (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))⟩
  have hu0_cont : ContinuousOn (fun x ↦ |u x 0|) (Icc 0 L) :=
    (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, le_rfl⟩).abs
  obtain ⟨xm, _, hmax0⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL0.le⟩ hu0_cont
  set M₀ : ℝ := |u xm 0|
  have hM₀ : 0 ≤ M₀ := abs_nonneg _
  have ha_init_bd : ∀ n : ℕ,
      |(2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (freqH L n * x)| ≤ 2 * M₀ := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / L)]
    have hi : ‖∫ x in (0 : ℝ)..L, u x 0 * Real.cos (freqH L n * x)‖ ≤ M₀ * |L - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hL0.le] at hx
      rw [Real.norm_eq_abs, abs_mul]
      calc |u x 0| * |Real.cos (freqH L n * x)|
          ≤ M₀ * 1 := mul_le_mul (hmax0 (Ioc_subset_Icc_self hx)) (Real.abs_cos_le_one _)
            (abs_nonneg _) hM₀
        _ = M₀ := mul_one _
    rw [sub_zero, abs_of_pos hL0, Real.norm_eq_abs] at hi
    calc (2 / L) * |∫ x in (0 : ℝ)..L, u x 0 * Real.cos (freqH L n * x)|
        ≤ (2 / L) * (M₀ * L) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2 * M₀ := by field_simp [hL0.ne']
  set c : ℝ := Real.pi ^ 2 / L ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlam_lt_2c : lam ≤ 2 * c := by
    dsimp [lam, c]
    have h1 : Real.pi ^ 2 / (4 * L ^ 2) = (1 / 4) * (Real.pi ^ 2 / L ^ 2) := by ring
    have hpos : 0 < Real.pi ^ 2 / L ^ 2 := by positivity
    linarith only [h1, hpos]
  have hS1_sum : Summable (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) :=
    summable_odd_exp_decay_kpp hc
  have hS2_sum : Summable (fun m : ℕ ↦ ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
    summable_inv_odd_sq
  set S₁ : ℝ := ∑' m : ℕ, (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)
  set S₂ : ℝ := ∑' m : ℕ, ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ ↦ by positivity
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  set C₂ : ℝ := (2 / L) * (L * C₀ ^ 2 + C₁)
  have hC₂ : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := (9 * C₂ / 7) * (2 * L / Real.pi) ^ 3
  have hC₃ : 0 ≤ C₃ := by positivity
  set K_tot : ℝ := (2 * C₀ ^ 2 / lam + 2 * M₀ * S₁ + C₃ * S₂) / U1
  have hK_tot : 0 ≤ K_tot := by positivity
  have htend_zero : Tendsto (fun t : ℝ ↦ K_tot * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K_tot)).mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0)
        tendsto_id))
    simpa using h
  rw [Metric.tendsto_atTop] at htend_zero
  obtain ⟨T₀, hT₀⟩ := htend_zero ε hε
  refine ⟨max T₀ 1, le_trans zero_le_one (le_max_right _ _), fun t ht x hx ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  have huxxt : deriv (deriv (fun y ↦ u y t)) L = 0 :=
    fisherKPP_uxx_right_eq_zero_Ici ht0 (hu_pde L (right_mem_Icc.mpr hL0.le) t ht0) hu_bcL
  have hfs := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont ht0)
    (fun y hy ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde y hy t ht0)).2.1)
    (fun y hy ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde y hy t ht0)).2.2.1)
    (hu_bc0 t ht0) (hu_bcL t ht0) huxxt).1 x (Ico_subset_Icc_self hx)
  set a_t : ℕ → ℝ := fun n ↦ (2 / L) * ∫ y in (0 : ℝ)..L, u y t * Real.cos (freqH L n * y)
  have hfs' : HasSum (fun n : ℕ ↦ a_t n * Real.cos (freqH L n * x)) (u x t) :=
    hfs.congr_fun fun n ↦ by dsimp [a_t]; simp_rw [freqH_mul_eq]
  have htail := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a_t n * Real.cos (freqH L n * x)) 1).mpr hfs'
  rw [Finset.sum_range_one] at htail
  have hcos_pos : 0 < Real.cos (Real.pi * x / (2 * L)) := cos_pi_div_two_L_pos hL0 hx
  have hθ0 : 0 ≤ Real.pi * x / (2 * L) := by have := hx.1; positivity
  have hθpi : Real.pi * x / (2 * L) ≤ Real.pi / 2 := by
    calc Real.pi * x / (2 * L) ≤ Real.pi * L / (2 * L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le)
            (by positivity)
      _ = Real.pi / 2 := by field_simp [hL0.ne']
  have hw_diff : |a_t 0 - U1 * Real.exp (-lam * t)| ≤
      (2 * C₀ ^ 2 / lam) * Real.exp (-2 * lam * t) := by
    set w : ℝ → ℝ := fun r ↦ Real.exp (lam * r) *
      ((2 / L) * ∫ y in (0 : ℝ)..L, u y r * Real.cos (Real.pi * y / (2 * L)))
    have ha0_eq_w : a_t 0 = Real.exp (-lam * t) * w t := by
      dsimp [a_t, w, freqH]
      have harg : ∀ y : ℝ, (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * L) * y =
          Real.pi * y / (2 * L) := fun y ↦ by simp; ring
      simp_rw [harg]
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hw_bd : ∀ T ≥ t, |w t - w T| ≤ (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) := by
      intro T hT
      have hT0 : 0 ≤ T := ht0.trans hT
      have hvoc_t := fisherKPP_modal_variation_of_constants hL0 ht0
        (fun y hy s hs ↦ hu_pde y hy s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
        (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) 0
      have hvoc_T := fisherKPP_modal_variation_of_constants hL0 hT0
        (fun y hy s hs ↦ hu_pde y hy s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
        (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) 0
      have hlam_eq0 : ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 - 1 = lam := by
        dsimp [lam]; field_simp [hL0.ne']; ring
      have hk_eq0 : ∀ y : ℝ, (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * L) * y =
          Real.pi * y / (2 * L) := fun y ↦ by simp; ring
      simp_rw [hlam_eq0, hk_eq0] at hvoc_t hvoc_T
      set b0 : ℝ → ℝ := fun s ↦
        (2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (Real.pi * y / (2 * L))
      have hb0_cont : ContinuousOn b0 (Icc 0 T) := by
        have hφ_cont : Continuous (fun y ↦ Real.cos (Real.pi * y / (2 * L))) :=
          Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)
        exact continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
          (((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).pow 2).mul
            (hφ_cont.comp continuous_fst).continuousOn)
          continuousOn_const continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
          (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
      have heb_cont : ContinuousOn (fun s ↦ Real.exp (lam * s) * b0 s) (Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hb0_cont
      have hwt : w t = ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L))) -
          ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * b0 s := by
        dsimp [w]
        rw [hvoc_t, mul_sub, ← mul_assoc, ← Real.exp_add]
        rw [show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [b0]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hwT : w T = ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L))) -
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * b0 s := by
        dsimp [w]
        rw [hvoc_T, mul_sub, ← mul_assoc, ← Real.exp_add]
        rw [show lam * T + -lam * T = 0 by ring, Real.exp_zero, one_mul]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [b0]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hi0t : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * b0 s) volume 0 t :=
        ((heb_cont.mono (Icc_subset_Icc le_rfl hT)).mono
          (by rw [uIcc_of_le ht0])).intervalIntegrable
      have hitT : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * b0 s) volume t T :=
        ((heb_cont.mono (Icc_subset_Icc ht0 le_rfl)).mono
          (by rw [uIcc_of_le hT])).intervalIntegrable
      have hsplit_int := intervalIntegral.integral_add_adjacent_intervals hi0t hitT
      have hsub_w : w t - w T = ∫ s in t..T, Real.exp (lam * s) * b0 s := by
        rw [hwt, hwT, ← hsplit_int]; ring
      have hbd_eb : ∀ s ∈ Icc t T, ‖Real.exp (lam * s) * b0 s‖ ≤
          2 * C₀ ^ 2 * Real.exp (-lam * s) := by
        intro s hs
        have hs0 : 0 ≤ s := ht0.trans hs.1
        have hb0_nn : 0 ≤ b0 s := mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hL0.le fun y hy ↦
            mul_nonneg (sq_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by
              have hy0 := hy.1
              linarith [Real.pi_pos, show 0 ≤ Real.pi * y / (2 * L) by positivity], by
              calc Real.pi * y / (2 * L) ≤ Real.pi * L / (2 * L) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le)
                      (by positivity)
                _ = Real.pi / 2 := by field_simp [hL0.ne']⟩))
        have hb0_le : b0 s ≤ 2 * C₀ ^ 2 * Real.exp (-2 * lam * s) := by
          dsimp [b0]
          have hi : ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (Real.pi * y / (2 * L)) ≤
              (C₀ ^ 2 * Real.exp (-2 * lam * s)) * L := by
            have hn : ‖∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (Real.pi * y / (2 * L))‖ ≤
                (C₀ ^ 2 * Real.exp (-2 * lam * s)) * |L - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
              rw [uIoc_of_le hL0.le] at hy
              have huy := hu_bd y (Ioc_subset_Icc_self hy) s hs0
              rw [Real.norm_eq_abs, abs_mul]
              calc |u y s ^ 2| * |Real.cos (Real.pi * y / (2 * L))|
                  ≤ (C₀ * Real.exp (-lam * s)) ^ 2 * 1 := by
                    refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
                    rw [abs_of_nonneg (sq_nonneg _)]
                    exact pow_le_pow_left₀ huy.1 huy.2 2
                _ = C₀ ^ 2 * Real.exp (-2 * lam * s) := by
                    rw [mul_one, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
            rw [sub_zero, abs_of_pos hL0, Real.norm_eq_abs] at hn
            exact (le_abs_self _).trans hn
          calc (2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (Real.pi * y / (2 * L))
              ≤ (2 / L) * (C₀ ^ 2 * Real.exp (-2 * lam * s) * L) :=
                mul_le_mul_of_nonneg_left hi (by positivity)
            _ = 2 * C₀ ^ 2 * Real.exp (-2 * lam * s) := by field_simp [hL0.ne']
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hb0_nn)]
        calc Real.exp (lam * s) * b0 s
            ≤ Real.exp (lam * s) * (2 * C₀ ^ 2 * Real.exp (-2 * lam * s)) :=
              mul_le_mul_of_nonneg_left hb0_le (Real.exp_pos _).le
          _ = 2 * C₀ ^ 2 * Real.exp (-lam * s) := by
              have hexp : Real.exp (lam * s) * Real.exp (-2 * lam * s) = Real.exp (-lam * s) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [← mul_assoc, mul_comm (Real.exp (lam * s)) _, mul_assoc, hexp]
      have hmaj : ∫ s in t..T, ‖Real.exp (lam * s) * b0 s‖ ≤
          ∫ s in t..T, 2 * C₀ ^ 2 * Real.exp (-lam * s) := by
        refine intervalIntegral.integral_mono_on hT
          (((heb_cont.mono (Icc_subset_Icc ht0 le_rfl)).norm.mono
            (by rw [uIcc_of_le hT])).intervalIntegrable)
          (((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn.mono
              (by rw [uIcc_of_le hT])).intervalIntegrable)
          hbd_eb
      have hint_maj : ∫ s in t..T, 2 * C₀ ^ 2 * Real.exp (-lam * s) ≤
          (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) := by
        rw [intervalIntegral.integral_const_mul]
        have hd : ∀ s ∈ Ioo t T,
            HasDerivAt (fun r ↦ -Real.exp (-lam * r) / lam) (Real.exp (-lam * s)) s := fun s _ ↦
          ((((hasDerivAt_id s).const_mul (-lam)).congr_deriv (mul_one (-lam))).exp.neg.div_const
            lam).congr_deriv (by dsimp; rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hlam.ne'])
        have hc_exp : ContinuousOn (fun r ↦ -Real.exp (-lam * r) / lam) (Icc t T) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const
            lam).continuousOn
        have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc_exp hd
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono
            (by rw [uIcc_of_le hT])).intervalIntegrable
        rw [hint_exp]
        have hle_exp : -Real.exp (-lam * T) / lam - -Real.exp (-lam * t) / lam ≤
            Real.exp (-lam * t) / lam := by
          have hp : 0 ≤ Real.exp (-lam * T) / lam := by positivity
          linarith [show -Real.exp (-lam * T) / lam - -Real.exp (-lam * t) / lam =
            Real.exp (-lam * t) / lam - Real.exp (-lam * T) / lam by ring]
        calc 2 * C₀ ^ 2 * (-Real.exp (-lam * T) / lam - -Real.exp (-lam * t) / lam)
            ≤ 2 * C₀ ^ 2 * (Real.exp (-lam * t) / lam) :=
              mul_le_mul_of_nonneg_left hle_exp (by positivity)
          _ = (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) := by ring
      rw [hsub_w]
      exact (intervalIntegral.norm_integral_le_integral_norm hT).trans (hmaj.trans hint_maj)
    have htend_abs : Tendsto (fun T ↦ |w t - w T|) atTop (𝓝 |w t - U1|) :=
      (tendsto_const_nhds.sub htend).abs
    have hwU1 : |w t - U1| ≤ (2 * C₀ ^ 2 / lam) * Real.exp (-lam * t) :=
      le_of_tendsto htend_abs ((eventually_ge_atTop t).mono fun T hT ↦ hw_bd T hT)
    rw [ha0_eq_w]
    calc |Real.exp (-lam * t) * w t - U1 * Real.exp (-lam * t)|
        = Real.exp (-lam * t) * |w t - U1| := by
          rw [show Real.exp (-lam * t) * w t - U1 * Real.exp (-lam * t) =
            Real.exp (-lam * t) * (w t - U1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-lam * t) * ((2 * C₀ ^ 2 / lam) * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_left hwU1 (Real.exp_pos _).le
      _ = (2 * C₀ ^ 2 / lam) * Real.exp (-2 * lam * t) := by
          rw [← mul_assoc, mul_comm (Real.exp (-lam * t)) _, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hb_ibp_bd : ∀ m : ℕ, ∀ s ≥ 0,
      |(2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (freqH L (m + 1) * y)| ≤
        (C₂ / freqH L (m + 1)) * Real.exp (-2 * lam * s) := by
    intro m s hs
    set k : ℝ := freqH L (m + 1)
    have hk_pos : 0 < k := freqH_pos hL0 (m + 1)
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs
    have hux_slice := intervalIntegral.continuousOn_slice_left
      (F := fun y r ↦ deriv (fun z ↦ u z r) y) hux_cont hs
    have hcos_cont : Continuous (fun y ↦ Real.cos (k * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsin_cont : Continuous (fun y ↦ Real.sin (k * y) / k) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const k
    have hibp := ibp_zero_right_kpp hL0.le (f' := fun y ↦ 2 * u y s * deriv (fun z ↦ u z s) y)
      (hu_slice.pow 2) hsin_cont.continuousOn
      (fun y hy ↦ by
        have huy := ((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde y (Ioo_subset_Icc_self hy) s hs)).2.1.hasDerivAt
        exact (huy.pow 2).congr_deriv (by ring))
      (fun y _ ↦ hasDerivAt_sin_div_freqH hL0 (m + 1) y)
      ((continuousOn_const.mul hu_slice).mul hux_slice)
      hcos_cont.continuousOn (by simp) (by simp [hu_bcL s hs])
    have hnorm_le : |∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y)| ≤
        (1 / k) *
          ((∫ y in (0 : ℝ)..L, u y s ^ 2) + (∫ y in (0 : ℝ)..L, deriv (fun z ↦ u z s) y ^ 2)) := by
      dsimp only [Pi.pow_apply] at hibp
      rw [hibp, abs_neg]
      have h1 : ‖∫ y in (0 : ℝ)..L,
          (2 * u y s * deriv (fun z ↦ u z s) y) * (Real.sin (k * y) / k)‖ ≤
          ∫ y in (0 : ℝ)..L,
            ‖(2 * u y s * deriv (fun z ↦ u z s) y) * (Real.sin (k * y) / k)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hL0.le
      have h2 : ∫ y in (0 : ℝ)..L,
          ‖(2 * u y s * deriv (fun z ↦ u z s) y) * (Real.sin (k * y) / k)‖ ≤
          ∫ y in (0 : ℝ)..L, (1 / k) * (u y s ^ 2 + deriv (fun z ↦ u z s) y ^ 2) := by
        refine intervalIntegral.integral_mono_on hL0.le ?_ ?_ fun y _ ↦ ?_
        · exact (((((continuousOn_const.mul hu_slice).mul hux_slice).mul
            hsin_cont.continuousOn).norm).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
        · exact ((continuousOn_const.mul ((hu_slice.pow 2).add (hux_slice.pow 2))).mono
            (by rw [uIcc_of_le hL0.le])).intervalIntegrable
        · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hk_pos]
          have h2ab : |2 * u y s * deriv (fun z ↦ u z s) y| ≤
              u y s ^ 2 + deriv (fun z ↦ u z s) y ^ 2 := by
            rw [abs_le]; constructor <;>
              nlinarith only [sq_nonneg (u y s - deriv (fun z ↦ u z s) y),
                sq_nonneg (u y s + deriv (fun z ↦ u z s) y)]
          have hsin_le : |Real.sin (k * y)| / k ≤ 1 / k :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk_pos.le
          calc |2 * u y s * deriv (fun z ↦ u z s) y| * (|Real.sin (k * y)| / k)
              ≤ (u y s ^ 2 + deriv (fun z ↦ u z s) y ^ 2) * (1 / k) :=
                mul_le_mul h2ab hsin_le (by positivity) (by positivity)
            _ = (1 / k) * (u y s ^ 2 + deriv (fun z ↦ u z s) y ^ 2) := by ring
      have h3 : ∫ y in (0 : ℝ)..L, (1 / k) * (u y s ^ 2 + deriv (fun z ↦ u z s) y ^ 2) =
          (1 / k) * ((∫ y in (0 : ℝ)..L, u y s ^ 2) +
            (∫ y in (0 : ℝ)..L, deriv (fun z ↦ u z s) y ^ 2)) := by
        have hiu2 : IntervalIntegrable (fun y ↦ u y s ^ 2) volume 0 L :=
          ((hu_slice.pow 2).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
        have hiux2 : IntervalIntegrable (fun y ↦ deriv (fun z ↦ u z s) y ^ 2) volume 0 L :=
          ((hux_slice.pow 2).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiu2 hiux2]
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (h2.trans_eq h3)
    have hu_sq_int : ∫ y in (0 : ℝ)..L, u y s ^ 2 ≤ L * C₀ ^ 2 * Real.exp (-2 * lam * s) := by
      have hi : ∫ y in (0 : ℝ)..L, u y s ^ 2 ≤
          ∫ _ in (0 : ℝ)..L, C₀ ^ 2 * Real.exp (-2 * lam * s) := by
        refine intervalIntegral.integral_mono_on hL0.le
          ((hu_slice.pow 2).mono (by rw [uIcc_of_le hL0.le])).intervalIntegrable
          intervalIntegrable_const fun y hy ↦ ?_
        have huy := hu_bd y hy s hs
        calc u y s ^ 2 ≤ (C₀ * Real.exp (-lam * s)) ^ 2 := pow_le_pow_left₀ huy.1 huy.2 2
          _ = C₀ ^ 2 * Real.exp (-2 * lam * s) := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
      linarith only [hi]
    have hh1_s := hh1 s hs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / L)]
    calc (2 / L) * |∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y)|
        ≤ (2 / L) * ((1 / k) * (L * C₀ ^ 2 * Real.exp (-2 * lam * s) +
            C₁ * Real.exp (-2 * lam * s))) :=
          mul_le_mul_of_nonneg_left
            (hnorm_le.trans
              (mul_le_mul_of_nonneg_left (add_le_add hu_sq_int hh1_s) (by positivity)))
            (by positivity)
      _ = (C₂ / k) * Real.exp (-2 * lam * s) := by dsimp [C₂]; ring
  have hterm_bd : ∀ m : ℕ,
      |a_t (m + 1) * Real.cos (freqH L (m + 1) * x)| ≤
        Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
          (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
            C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
    intro m
    set k : ℝ := freqH L (m + 1)
    set lam_n : ℝ := k ^ 2 - 1
    have hk_pos : 0 < k := freqH_pos hL0 (m + 1)
    have hlam0_eq : freqH L 0 ^ 2 - 1 = lam := by
      dsimp [freqH, lam]; field_simp [hL0.ne']; ring
    have hvoc := fisherKPP_modal_variation_of_constants hL0 ht0
      (fun y hy s hs ↦ hu_pde y hy s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
      (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) (m + 1)
    have hat_eq : a_t (m + 1) =
        Real.exp (-lam_n * t) * ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (k * y)) -
          ∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
            ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y)) := hvoc
    have hdiff_eq : -lam_n * t = -lam * t - ((m : ℝ) + 1) * ((m : ℝ) + 2) * c * t := by
      dsimp [lam_n, k, freqH, lam, c]; field_simp [hL0.ne']; push_cast; ring
    have hexp_ge : 2 * t + 3 * (m : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * t := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_sq : (0 : ℝ) ≤ (m : ℝ) ^ 2 * t := by positivity
      nlinarith only [hm0, ht1, hm_sq]
    have hexp_ge_c : 2 * c * t + 3 * (m : ℝ) * c ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * c * t := by
      have hmul := mul_le_mul_of_nonneg_right hexp_ge hc.le
      linarith only [hmul]
    have hexp_lin : Real.exp (-lam_n * t) ≤
        Real.exp (-lam * t) * Real.exp (-2 * c * t) * Real.exp (-3 * (m : ℝ) * c) := by
      rw [hdiff_eq, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_ge_c])
    have hexp_2c : Real.exp (-2 * c * t) ≤ Real.exp (-lam * t) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hlam_lt_2c ht0])
    have hexp_lin2 : Real.exp (-lam_n * t) ≤
        Real.exp (-2 * lam * t) * Real.exp (-3 * (m : ℝ) * c) := by
      have h1 : Real.exp (-lam * t) * Real.exp (-2 * c * t) * Real.exp (-3 * (m : ℝ) * c) ≤
          Real.exp (-lam * t) * Real.exp (-lam * t) * Real.exp (-3 * (m : ℝ) * c) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_2c (Real.exp_pos _).le) (Real.exp_pos _).le
      have h2 : Real.exp (-lam * t) * Real.exp (-lam * t) * Real.exp (-3 * (m : ℝ) * c) =
          Real.exp (-2 * lam * t) * Real.exp (-3 * (m : ℝ) * c) := by
        rw [← Real.exp_add]; congr 2; ring
      exact hexp_lin.trans (h1.trans_eq h2)
    have hk_ge_3 : 3 * freqH L 0 ≤ k := by
      dsimp [k, freqH]
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      nlinarith only [Real.pi_pos, hm0]
    have hgap_ge : (7 / 9) * k ^ 2 ≤ lam_n - 2 * lam := by
      dsimp [lam_n]; rw [← hlam0_eq]
      have hk0 := (freqH_pos hL0 0).le
      nlinarith only [hk_ge_3, hk0]
    set r_gap : ℝ := lam_n - 2 * lam
    have hgap_pos : 0 < r_gap := lt_of_lt_of_le (by positivity) hgap_ge
    have hφ_cont : Continuous (fun y ↦ Real.cos (k * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hint_cont : ContinuousOn (fun s ↦ Real.exp (-lam_n * (t - s)) *
        ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))) (Icc 0 t) := by
      refine (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul ?_
      exact continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
        (((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).pow 2).mul
          (hφ_cont.comp continuous_fst).continuousOn)
        continuousOn_const continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
        (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
    have hmaj : ∫ s in (0 : ℝ)..t,
        ‖Real.exp (-lam_n * (t - s)) *
          ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))‖ ≤
        ∫ s in (0 : ℝ)..t,
          (C₂ / k) * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
      refine intervalIntegral.integral_mono_on ht0 ?_ ?_ fun s hs ↦ ?_
      · exact ((hint_cont.norm).mono (by rw [uIcc_of_le ht0])).intervalIntegrable
      · exact (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).mono
            (by rw [uIcc_of_le ht0])).intervalIntegrable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-lam_n * (t - s)) *
              |(2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y)|
            ≤ Real.exp (-lam_n * (t - s)) * ((C₂ / k) * Real.exp (-2 * lam * s)) :=
              mul_le_mul_of_nonneg_left (hb_ibp_bd m s hs.1) (Real.exp_pos _).le
          _ = (C₂ / k) * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
              have hexp : Real.exp (-lam_n * (t - s)) * Real.exp (-2 * lam * s) =
                  Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) := by
                dsimp [r_gap]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              rw [← mul_assoc, mul_comm (Real.exp (-lam_n * (t - s))) _, mul_assoc, hexp]; ring
    have hint_val : ∫ s in (0 : ℝ)..t,
          (C₂ / k) * Real.exp (-2 * lam * t) * Real.exp (-r_gap * (t - s)) ≤
        (C₂ / (k * r_gap)) * Real.exp (-2 * lam * t) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ s ∈ Ioo 0 t,
          HasDerivAt (fun r ↦ Real.exp (-r_gap * (t - r)) / r_gap)
            (Real.exp (-r_gap * (t - s))) s := fun s _ ↦ by
        have h1' : HasDerivAt (fun r : ℝ ↦ -r_gap * (t - r)) r_gap s :=
          ((hasDerivAt_id s).const_sub t |>.const_mul (-r_gap)).congr_deriv (by ring)
        exact (h1'.exp.div_const r_gap).congr_deriv
          (by rw [mul_div_cancel_right₀ _ hgap_pos.ne'])
      have hc_exp : ContinuousOn (fun r ↦ Real.exp (-r_gap * (t - r)) / r_gap) (Icc 0 t) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).div_const
            r_gap).continuousOn
      have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hc_exp hd
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mono
            (by rw [uIcc_of_le ht0])).intervalIntegrable
      rw [hint_exp]
      have hle_exp : Real.exp (-r_gap * (t - t)) / r_gap - Real.exp (-r_gap * (t - 0)) / r_gap ≤
          1 / r_gap := by
        simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
        have hp : 0 ≤ Real.exp (-r_gap * t) / r_gap := by positivity
        linarith
      calc (C₂ / k) * Real.exp (-2 * lam * t) *
            (Real.exp (-r_gap * (t - t)) / r_gap - Real.exp (-r_gap * (t - 0)) / r_gap)
          ≤ (C₂ / k) * Real.exp (-2 * lam * t) * (1 / r_gap) :=
            mul_le_mul_of_nonneg_left hle_exp (by positivity)
        _ = (C₂ / (k * r_gap)) * Real.exp (-2 * lam * t) := by
            field_simp [hk_pos.ne', hgap_pos.ne']
    have hduh_bd : |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
        ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))| ≤
        (9 * C₂ / (7 * k ^ 3)) * Real.exp (-2 * lam * t) := by
      have h1 : |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
            ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))| ≤
          (C₂ / (k * r_gap)) * Real.exp (-2 * lam * t) := by
        have hn := (intervalIntegral.norm_integral_le_integral_norm ht0).trans (hmaj.trans hint_val)
        simpa only [Real.norm_eq_abs] using hn
      calc |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
              ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))|
          ≤ (C₂ / (k * r_gap)) * Real.exp (-2 * lam * t) := h1
        _ ≤ (C₂ / (k * ((7 / 9) * k ^ 2))) * Real.exp (-2 * lam * t) := by
            gcongr
        _ = (9 * C₂ / (7 * k ^ 3)) * Real.exp (-2 * lam * t) := by
            field_simp [hk_pos.ne']
    have hat_bd : |a_t (m + 1)| ≤ Real.exp (-2 * lam * t) *
        (2 * M₀ * Real.exp (-3 * (m : ℝ) * c) + 9 * C₂ / (7 * k ^ 3)) := by
      rw [hat_eq]
      calc |Real.exp (-lam_n * t) * ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (k * y)) -
              ∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))|
          ≤ |Real.exp (-lam_n * t) * ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (k * y))| +
              |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))| := abs_sub _ _
        _ = Real.exp (-lam_n * t) * |(2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (k * y)| +
              |∫ s in (0 : ℝ)..t, Real.exp (-lam_n * (t - s)) *
                ((2 / L) * ∫ y in (0 : ℝ)..L, u y s ^ 2 * Real.cos (k * y))| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (Real.exp (-2 * lam * t) * Real.exp (-3 * (m : ℝ) * c)) * (2 * M₀) +
              (9 * C₂ / (7 * k ^ 3)) * Real.exp (-2 * lam * t) :=
            add_le_add (mul_le_mul hexp_lin2 (ha_init_bd (m + 1)) (abs_nonneg _) (by positivity))
              hduh_bd
        _ = Real.exp (-2 * lam * t) *
              (2 * M₀ * Real.exp (-3 * (m : ℝ) * c) + 9 * C₂ / (7 * k ^ 3)) := by ring
    have hcos_bd : |Real.cos (k * x)| ≤
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (Real.pi * x / (2 * L)) := by
      dsimp [k]; rw [freqH_mul_eq, show (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi * x / (2 * L) =
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Real.pi * x / (2 * L)) by ring]
      exact abs_cos_odd_mul_le_mul_cos (m + 1) hθ0 hθpi
    have hcube_eq : (9 * C₂ / (7 * k ^ 3)) * (2 * ((m + 1 : ℕ) : ℝ) + 1) =
        C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
      dsimp [C₃, k, freqH]
      have hm1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm1, Real.pi_pos.ne', hL0.ne']
    rw [abs_mul]
    calc |a_t (m + 1)| * |Real.cos (freqH L (m + 1) * x)|
        ≤ (Real.exp (-2 * lam * t) *
              (2 * M₀ * Real.exp (-3 * (m : ℝ) * c) + 9 * C₂ / (7 * k ^ 3))) *
            ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (Real.pi * x / (2 * L))) :=
          mul_le_mul hat_bd hcos_bd (abs_nonneg _) (by positivity)
      _ = Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
            (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
              (9 * C₂ / (7 * k ^ 3)) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by ring
      _ = Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
            (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
              C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by rw [hcube_eq]
  have hsum_bd : Summable (fun m : ℕ ↦
      Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
        (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
          C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹)) :=
    ((hS1_sum.mul_left (2 * M₀)).add (hS2_sum.mul_left C₃)).mul_left _
  have htsum_val : ∑' m : ℕ,
      Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
        (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
          C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) =
      Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
        (2 * M₀ * S₁ + C₃ * S₂) := by
    rw [tsum_mul_left, Summable.tsum_add (hS1_sum.mul_left _) (hS2_sum.mul_left _),
      tsum_mul_left, tsum_mul_left]
  have hnorm_tot : |u x t - U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))| ≤
      Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
        (2 * C₀ ^ 2 / lam + 2 * M₀ * S₁ + C₃ * S₂) := by
    have hcos0_eq : Real.cos (freqH L 0 * x) = Real.cos (Real.pi * x / (2 * L)) := by
      dsimp [freqH]; ring_nf
    have hsplit_u : u x t - U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L)) =
        (a_t 0 - U1 * Real.exp (-lam * t)) * Real.cos (Real.pi * x / (2 * L)) +
          ∑' m : ℕ, a_t (m + 1) * Real.cos (freqH L (m + 1) * x) := by
      have hts := htail.tsum_eq
      rw [hcos0_eq] at hts
      linarith
    have hsumm_norm : Summable (fun m : ℕ ↦ ‖a_t (m + 1) * Real.cos (freqH L (m + 1) * x)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa only [Real.norm_eq_abs] using hterm_bd m) hsum_bd
    have htail_le : |∑' m : ℕ, a_t (m + 1) * Real.cos (freqH L (m + 1) * x)| ≤
        Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
          (2 * M₀ * S₁ + C₃ * S₂) := by
      calc |∑' m : ℕ, a_t (m + 1) * Real.cos (freqH L (m + 1) * x)|
          ≤ ∑' m : ℕ, |a_t (m + 1) * Real.cos (freqH L (m + 1) * x)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' m : ℕ, Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
              (2 * M₀ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) +
                C₃ * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
            Summable.tsum_le_tsum hterm_bd
              (by simpa only [Real.norm_eq_abs] using hsumm_norm) hsum_bd
        _ = _ := htsum_val
    rw [hsplit_u]
    calc |(a_t 0 - U1 * Real.exp (-lam * t)) * Real.cos (Real.pi * x / (2 * L)) +
            ∑' m : ℕ, a_t (m + 1) * Real.cos (freqH L (m + 1) * x)|
        ≤ |(a_t 0 - U1 * Real.exp (-lam * t)) * Real.cos (Real.pi * x / (2 * L))| +
            |∑' m : ℕ, a_t (m + 1) * Real.cos (freqH L (m + 1) * x)| := abs_add_le _ _
      _ ≤ ((2 * C₀ ^ 2 / lam) * Real.exp (-2 * lam * t)) * Real.cos (Real.pi * x / (2 * L)) +
            Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
              (2 * M₀ * S₁ + C₃ * S₂) := by
          refine add_le_add ?_ htail_le
          rw [abs_mul, abs_of_pos hcos_pos]
          exact mul_le_mul_of_nonneg_right hw_diff hcos_pos.le
      _ = Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
            (2 * C₀ ^ 2 / lam + 2 * M₀ * S₁ + C₃ * S₂) := by ring
  have hden_pos : 0 < U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L)) :=
    mul_pos (mul_pos hU1_pos (Real.exp_pos _)) hcos_pos
  have hdiv_eq : |u x t / (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) - 1| =
      |u x t - U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))| /
        (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) := by
    have h1 : u x t / (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) - 1 =
        (u x t - U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) /
          (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) := by
      field_simp [hU1_pos.ne', (Real.exp_pos _).ne', hcos_pos.ne']
    rw [h1, abs_div, abs_of_pos hden_pos]
  have hK_lt : K_tot * Real.exp (-lam * t) < ε := by
    have hb := hT₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_tot (Real.exp_pos _).le)] at hb
    exact hb
  rw [hdiv_eq]
  calc |u x t - U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))| /
        (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L)))
      ≤ (Real.exp (-2 * lam * t) * Real.cos (Real.pi * x / (2 * L)) *
            (2 * C₀ ^ 2 / lam + 2 * M₀ * S₁ + C₃ * S₂)) /
          (U1 * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L))) :=
        div_le_div_of_nonneg_right hnorm_tot hden_pos.le
    _ = K_tot * Real.exp (-lam * t) := by
        have hexp2 : Real.exp (-2 * lam * t) = Real.exp (-lam * t) * Real.exp (-lam * t) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp [K_tot]; rw [hexp2]
        field_simp [hU1_pos.ne', (Real.exp_pos _).ne', hcos_pos.ne']
    _ < ε := hK_lt

/-- Pointwise late-time fundamental-mode asymptotic limit (`t → ∞`) at each `x ∈ [0, L)` for
any nontrivial nonnegative classical solution of 1D Fisher–KPP on `[0, L] × [0, ∞)`
(`0 < L < π / 2`). -/
theorem fisherKPP_latetime_tendsto_helper {L U1 x : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (hx : x ∈ Ico 0 L) {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u y t)
    (hu_pde : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u y t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0)
    (htend : Tendsto (fun t ↦ Real.exp ((Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
      ((2 / L) * ∫ y in (0 : ℝ)..L, u y t * Real.cos (Real.pi * y / (2 * L)))) atTop (𝓝 U1)) :
    0 < U1 ∧ Tendsto (fun t ↦ u x t /
      (U1 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 1) := by
  obtain ⟨hU1, hunif⟩ := fisherKPP_latetime_uniform_helper hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL
    hu_cont hux_cont huxx_cont hx_pos htend
  refine ⟨hU1, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, _, hT⟩ := hunif ε hε
  exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht x hx⟩

end Papers.arxiv_2202_08915

end
