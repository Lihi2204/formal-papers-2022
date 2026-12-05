module

public import Papers.arxiv_2209_12294.CosineBetaBounds
public import Papers.arxiv_2209_12294.TrigPoly

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2209_12294.PropositionFive
import Papers.arxiv_2209_12294.PropositionFour
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# $L^p(\mathbb{T})$ Trigonometric Large Sieve Inequalities (`Theorem 1`, `Corollaries 2–3`)

Formalizes the main theorems of S. Norvidas, *On large sieve inequalities involving $p$th powers
of trigonometric polynomials* (`arXiv:2209.12294`):

1. **`Theorem 1` (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly`)**: for any positive integer
   $N$, any $\delta$-well-spaced sequence $x_1 < \dots < x_r$ ($r > 1$) in $(-\pi, \pi]$, any
   $s \in T_N$, and any $1 \le p < \infty$,
   $$\sum_{j=1}^r |s(x_j)|^p \le \frac{p N \sigma(\delta; N)}{2\sqrt{\pi}} \cdot
     \frac{\Gamma(p/2)}{\Gamma(p/2 + 1/2)} \|s\|_{L^p(\mathbb{T})}^p.$$
2. **`Corollary 2` (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_even`, `_odd`)**: explicit
   closed-form factorial and double-factorial bounds for even exponents $p = 2l$ and odd exponents
   $p = 2l + 1$ ($l \ge 1$).
3. **`Corollary 3` (`Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_dvd`,
   `_unit_not_dvd`)**: strict estimates $\sum_{j=1}^r |s(x_j)|^p < \frac{p + 1}{\delta}$ when
   $\frac{\pi}{N\delta} \in \mathbb{Z}$
   and $\sum_{j=1}^r |s(x_j)|^p < (p + 1)\left(\frac{N}{\pi} + \frac{1}{\delta}\right)$
   otherwise, whenever $\|s\|_{L^p(\mathbb{T})} = 1$ and $p \ge 1$.

## Main declarations

* `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly`,
  `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_integral`: Theorem 1 in
  $L^p(\mathbb{T})$-norm and integral forms.
* `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_even`,
  `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_odd`: Corollary 2 for $p = 2l$ and
  $p = 2l + 1$ ($l > 0$).
* `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_dvd`,
  `Papers.arxiv_2209_12294.large_sieve_rpow_trigPoly_unit_not_dvd`: Corollary 3 for
  unit-$L^p$-norm trigonometric polynomials.
* `Papers.arxiv_2209_12294.large_sieve_nonvacuous_dvd`,
  `Papers.arxiv_2209_12294.large_sieve_nonvacuous_not_dvd`: non-degenerate joint-hypothesis
  witnesses for both divisibility regimes $\frac{\pi}{N\delta} \in \mathbb{Z}$ and
  $\frac{\pi}{N\delta} \notin \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2209_12294

open scoped ENNReal Real
open MeasureTheory

/-! ### Periodic extension of compactly supported continuous functions on `[-π/2, π/2]` -/

private lemma continuous_circleBump (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ f (circleAngle θ)) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff]
  rw [continuous_iff_continuousAt]
  intro y₀
  let z : ℝ := circleAngle (y₀ : AddCircle (2 * Real.pi))
  have hz_mem : z ∈ Set.Ioc (-Real.pi) Real.pi := circleAngle_mem_Ioc _
  have hz_coe : (z : AddCircle (2 * Real.pi)) = (y₀ : AddCircle (2 * Real.pi)) :=
    coe_circleAngle _
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hz_coe)
  have hy₀_eq : y₀ = z + m • (2 * Real.pi) := by
    have h1 : m • (2 * Real.pi) = -z + y₀ := hm
    linarith
  rcases lt_or_eq_of_le hz_mem.2 with hz_lt | hz_eq
  · let U : Set ℝ := Set.Ioo (m • (2 * Real.pi) - Real.pi) (m • (2 * Real.pi) + Real.pi)
    have hU_open : IsOpen U := isOpen_Ioo
    have hy₀_mem : y₀ ∈ U := ⟨by linarith [hz_mem.1], by linarith⟩
    have h_ev : (fun y : ℝ ↦ f (circleAngle (y : AddCircle (2 * Real.pi)))) =ᶠ[nhds y₀]
        fun y : ℝ ↦ f (y - m • (2 * Real.pi)) := by
      filter_upwards [hU_open.mem_nhds hy₀_mem] with y hy
      have hy_sub : y - m • (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h_coe : ((y - m • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
          (y : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
      rw [← h_coe, circleAngle_coe_of_mem hy_sub]
    exact ContinuousAt.congr_of_eventuallyEq
      ((hf_cont.comp (continuous_id.sub continuous_const)).continuousAt) h_ev
  · let U : Set ℝ := Set.Ioo (y₀ - Real.pi / 2) (y₀ + Real.pi / 2)
    have hU_open : IsOpen U := isOpen_Ioo
    have hy₀_mem : y₀ ∈ U := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h_ev : (fun y : ℝ ↦ f (circleAngle (y : AddCircle (2 * Real.pi)))) =ᶠ[nhds y₀]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hy₀_mem] with y hy
      have hy_lo : Real.pi / 2 < y - m • (2 * Real.pi) := by linarith [hy.1, hz_eq]
      have hy_hi : y - m • (2 * Real.pi) < 3 * Real.pi / 2 := by linarith [hy.2, hz_eq]
      rcases le_or_gt (y - m • (2 * Real.pi)) Real.pi with hle | hgt
      · have hy_sub : y - m • (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi :=
          ⟨by linarith [Real.pi_pos], hle⟩
        have h_coe : ((y - m • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
            (y : AddCircle (2 * Real.pi)) := by
          rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
        rw [← h_coe, circleAngle_coe_of_mem hy_sub]
        exact hf_zero _ (lt_of_lt_of_le hy_lo (le_abs_self _))
      · have hy_sub : y - (m + 1) • (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
          rw [add_zsmul, one_zsmul]
          exact ⟨by linarith, by linarith [Real.pi_pos]⟩
        have hy_neg : y - (m + 1) • (2 * Real.pi) < -(Real.pi / 2) := by
          rw [add_zsmul, one_zsmul]
          linarith
        have h_coe : ((y - (m + 1) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
            (y : AddCircle (2 * Real.pi)) := by
          rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
        rw [← h_coe, circleAngle_coe_of_mem hy_sub]
        exact hf_zero _ (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith)
    exact ContinuousAt.congr_of_eventuallyEq continuousAt_const h_ev

private noncomputable def circleBump (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0) :
    C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun θ ↦ f (circleAngle θ), continuous_circleBump f hf_cont hf_zero⟩

private lemma circleBump_apply_coe (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0)
    {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    circleBump f hf_cont hf_zero (y : AddCircle (2 * Real.pi)) = f y := by
  have hy_mem : y ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h := abs_le.mp hy
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp only [circleBump, ContinuousMap.coe_mk, circleAngle_coe_of_mem hy_mem]

private lemma circleBump_even (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0) (hf_even : ∀ y, f (-y) = f y) :
    ∀ θ : AddCircle (2 * Real.pi),
      circleBump f hf_cont hf_zero (-θ) = circleBump f hf_cont hf_zero θ := by
  intro θ
  let z := circleAngle θ
  have hz_mem : z ∈ Set.Ioc (-Real.pi) Real.pi := circleAngle_mem_Ioc θ
  have hθ_eq : (z : AddCircle (2 * Real.pi)) = θ := coe_circleAngle θ
  rcases lt_or_eq_of_le hz_mem.2 with hz_lt | hz_eq
  · have hneg_mem : -z ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith [hz_mem.1]⟩
    have hneg_eq : ((-z : ℝ) : AddCircle (2 * Real.pi)) = -θ := by
      rw [AddCircle.coe_neg, hθ_eq]
    rw [← hneg_eq, ← hθ_eq]
    simp only [circleBump, ContinuousMap.coe_mk, circleAngle_coe_of_mem hneg_mem,
      circleAngle_coe_of_mem hz_mem, hf_even]
  · have hneg_theta : -θ = θ := by
      rw [← hθ_eq, hz_eq, ← AddCircle.coe_neg]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        (AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)).symm
    rw [hneg_theta]

private lemma tsupport_circleBump_subset (f : ℝ → ℝ) (hf_cont : Continuous f)
    {L : ℝ} (hLpi : L ≤ Real.pi / 2)
    (hf_zero : ∀ y : ℝ, L < |y| → f y = 0) :
    let hf_zero_pi : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0 := fun y hy ↦
      hf_zero y (lt_of_le_of_lt hLpi hy)
    tsupport (⇑(circleBump f hf_cont hf_zero_pi)) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-L) L := by
  intro hf_zero_pi
  have hcomp : IsCompact (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-L) L) :=
    isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))
  refine closure_minimal ?_ hcomp.isClosed
  intro θ hθ
  rw [Function.mem_support] at hθ
  have hle : |circleAngle θ| ≤ L := by
    by_contra! hgt
    exact hθ (hf_zero _ hgt)
  exact ⟨circleAngle θ, abs_le.mp hle, coe_circleAngle θ⟩

private lemma circleBump_eLpNorm_ne_zero (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0) (hf0 : f 0 ≠ 0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (⇑(circleBump f hf_cont hf_zero)) q
      (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 := by
  intro h0
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hae := (eLpNorm_eq_zero_iff hq0).mp h0
  have heq := ((circleBump f hf_cont hf_zero).continuous.ae_eq_iff_eq
    (μ := (volume : Measure (AddCircle (2 * Real.pi)))) continuous_zero).mp hae
  have hval := congrFun heq (0 : AddCircle (2 * Real.pi))
  have h0_apply : circleBump f hf_cont hf_zero (0 : AddCircle (2 * Real.pi)) = f 0 := by
    simpa using circleBump_apply_coe f hf_cont hf_zero (y := 0)
      (by rw [abs_zero]; exact (half_pos Real.pi_pos).le)
  exact hf0 (h0_apply.symm.trans hval)

/-! ### Support restriction and general admissible-kernel large sieve bounds -/

private lemma integral_addCircle_eq_intervalIntegral_of_supp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (φ : C(AddCircle (2 * Real.pi), E))
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ∫ t : AddCircle (2 * Real.pi), u t • φ t =
      ∫ t in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)),
        u (t : AddCircle (2 * Real.pi)) • φ (t : AddCircle (2 * Real.pi)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_pos : 0 < L := by positivity
  have hL_lt : L < Real.pi := by
    dsimp only [L]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN]
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let F : ℝ → E := fun a ↦
    u (a : AddCircle (2 * Real.pi)) • φ (a : AddCircle (2 * Real.pi))
  have hF_cont : Continuous F := by fun_prop
  have hnot_coe : ∀ {a : ℝ}, a ∈ Set.Ioc (-Real.pi) Real.pi → a ∉ Set.Icc (-L) L →
      u (a : AddCircle (2 * Real.pi)) = 0 := by
    intro a ha_Ioc ha_not
    have hnot_img : (a : AddCircle (2 * Real.pi)) ∉
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-L) L := by
      rintro ⟨s, hs, hsa⟩
      have hs_Ioc : s ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ha_Ioc' : a ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨ha_Ioc.1, by linarith [ha_Ioc.2]⟩
      exact ha_not ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hs_Ioc ha_Ioc').mp hsa ▸ hs)
    by_contra hne
    exact hnot_img (hu_supp (subset_tsupport (⇑u) hne))
  have h1 : ∫ a in (-Real.pi)..(-L), F a = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by linarith)
      fun a ha ↦ ?_).trans intervalIntegral.integral_zero
    have hmem : a ∈ Set.Ioc (-Real.pi) Real.pi := ⟨ha.1, by linarith [ha.2, hL_pos]⟩
    have hnot : a ∉ Set.Icc (-L) L := fun h ↦ by linarith [h.1, ha.2]
    simp [F, hnot_coe hmem hnot]
  have h3 : ∫ a in L..Real.pi, F a = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by linarith)
      fun a ha ↦ ?_).trans intervalIntegral.integral_zero
    have hmem : a ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [ha.1, hL_pos], ha.2.le⟩
    have hnot : a ∉ Set.Icc (-L) L := fun h ↦ by linarith [h.2, ha.1]
    simp [F, hnot_coe hmem hnot]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (-Real.pi) (-L) (μ := volume))
    (hF_cont.intervalIntegrable (-L) L (μ := volume))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (-Real.pi) L (μ := volume))
    (hF_cont.intervalIntegrable L Real.pi (μ := volume))
  rw [← hsplit2, ← hsplit, h1, h3, zero_add, add_zero]

private lemma norm_inv_conv_eval_le {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 ≤ p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {s : C(AddCircle (2 * Real.pi), ℂ)} (hs : s ∈ trigPolySubmodule N) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    let g : trigPolySubmodule N :=
      (trigPolyToLp N (ENNReal.ofReal p)).symm
        (measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)
          (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩))
    (∀ x₀ : ℝ,
      ‖s (x₀ : AddCircle (2 * Real.pi))‖ ≤
        ∫ t in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)),
          ‖g.1 (((x₀ - t : ℝ) : AddCircle (2 * Real.pi)))‖ * u (t : AddCircle (2 * Real.pi))) ∧
      (∫ θ : AddCircle (2 * Real.pi), ‖g.1 θ‖ ^ p ≤
        (uHatReal N u N)⁻¹ ^ p * ∫ θ : AddCircle (2 * Real.pi), ‖s θ‖ ^ p) := by
  intro _ g
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hu_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (u t : ℂ))
      (volume : Measure (AddCircle (2 * Real.pi))) :=
    (Complex.continuous_ofReal.comp u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprop5 := proposition_five hN (ENNReal.ofReal p) hq hu_ne hu_nn hu_even hu_supp
  have h_conv_id :
      convCLM N (ENNReal.ofReal p) (fun t ↦ (u t : ℂ)) hu_int
          (trigPolyToLp N (ENNReal.ofReal p) g) =
        trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩ := by
    have hcomp := congrArg (fun T : trigPolyLp N (ENNReal.ofReal p) →L[ℂ]
        trigPolyLp N (ENNReal.ofReal p) ↦ T (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩))
      hprop5.2.1
    simpa [g] using hcomp
  have hs_eq_conv : convTrigPoly (fun t ↦ (u t : ℂ)) g = ⟨s, hs⟩ := by
    rw [convCLM_apply_trigPolyToLp] at h_conv_id
    exact (trigPolyToLp N (ENNReal.ofReal p)).injective h_conv_id
  refine ⟨?_, ?_⟩
  · intro x₀
    have hsx : s (x₀ : AddCircle (2 * Real.pi)) =
        ∫ t : AddCircle (2 * Real.pi),
          u t • g.1 ((x₀ : AddCircle (2 * Real.pi)) - t) := by
      have h1 := congrArg (fun y : trigPolySubmodule N ↦
        (y : C(AddCircle (2 * Real.pi), ℂ)) (x₀ : AddCircle (2 * Real.pi))) hs_eq_conv
      rw [coe_convTrigPoly_apply _ hu_int, convTorus_def] at h1
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.real_smul, mul_comm]
    let φ : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun t ↦ g.1 ((x₀ : AddCircle (2 * Real.pi)) - t), by fun_prop⟩
    have h_int_eq := integral_addCircle_eq_intervalIntegral_of_supp hN φ hu_supp
    change s (x₀ : AddCircle (2 * Real.pi)) = ∫ t : AddCircle (2 * Real.pi), u t • φ t at hsx
    rw [hsx, h_int_eq]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (a := -(Real.pi / (2 * N))) (b := Real.pi / (2 * N))
      (f := fun t ↦ u (t : AddCircle (2 * Real.pi)) • φ (t : AddCircle (2 * Real.pi)))
      (by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hL_pos : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
        linarith)
    refine hnorm_le.trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
    simp only [φ, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu_nn _),
      AddCircle.coe_sub]
    ring
  · have hu_pos : 0 < uHatReal N ⇑u N := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp
      ⟨by linarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN], le_rfl⟩
    have hnorm_g := norm_toLp_rpow_eq_integral hp g.1
    have hnorm_s := norm_toLp_rpow_eq_integral hp s
    have hle_op := (measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)).le_opNorm
      (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩)
    have hnorm_op := norm_measureConvCLM_invDiracMeasure hN (ENNReal.ofReal p) hq hu_ne hu_nn
      hu_even hu_supp
    rw [hnorm_op] at hle_op
    have hs_norm_eq : ‖trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩‖ =
        ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p) volume ℂ s‖ := by
      change ‖((trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩ : trigPolyLp N (ENNReal.ofReal p)) :
          Lp ℂ (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))‖ = _
      rw [coe_trigPolyToLp]
    have hg_eq : ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p) volume ℂ g.1‖ =
        ‖measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)
          (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩)‖ := by
      have hsymm : trigPolyToLp N (ENNReal.ofReal p) g =
          measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)
            (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩) := by
        simp [g]
      have h1 := congrArg (fun x : trigPolyLp N (ENNReal.ofReal p) ↦
          ‖(x : Lp ℂ (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))‖) hsymm
      change _ = ‖((measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)
          (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩) : trigPolyLp N (ENNReal.ofReal p)) :
          Lp ℂ (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))‖
      simpa using h1
    rw [hs_norm_eq] at hle_op
    rw [← hnorm_g, ← hnorm_s, hg_eq,
      ← Real.mul_rpow (inv_nonneg.mpr hu_pos.le) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hle_op hp_pos.le

private lemma large_sieve_of_admissible_gt_one {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) (ENNReal.ofReal q) (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (hu_norm : ∫ t in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)),
      u (t : AddCircle (2 * Real.pi)) ^ q = 1) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      sigmaVal δ N * (uHatReal N u N)⁻¹ ^ p *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_gt : 1 < q := by
    have hpi : 0 < p⁻¹ := inv_pos.mpr hp_pos
    have hqi : q⁻¹ < 1 := by linarith [hpq.inv_add_inv_eq_one]
    calc (1 : ℝ) = q * q⁻¹ := (mul_inv_cancel₀ hq_pos.ne').symm
      _ < q * 1 := mul_lt_mul_of_pos_left hqi hq_pos
      _ = q := mul_one q
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq_gt.le
  have hp1' : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_nn : -L ≤ L := by
    dsimp only [L]
    have hL_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
    linarith
  let g : trigPolySubmodule N :=
    (trigPolyToLp N (ENNReal.ofReal p)).symm
      (measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)
        (trigPolyToLp N (ENNReal.ofReal p) ⟨s, hs⟩))
  obtain ⟨h_pt, h_l2⟩ := norm_inv_conv_eval_le hN hp1 hq1 hu_ne hu_nn hu_even hu_supp hs
  have h_each : ∀ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      ∫ y in (x j - L)..(x j + L), ‖g.1 (y : AddCircle (2 * Real.pi))‖ ^ p := by
    intro j
    have hpt_j := h_pt (x j)
    let μ := volume.restrict (Set.Ioc (-L) L)
    let f₁ : ℝ → ℝ := fun t ↦ ‖g.1 (((x j - t : ℝ) : AddCircle (2 * Real.pi)))‖
    let f₂ : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
    have hf₁_lp : MemLp f₁ (ENNReal.ofReal p) μ :=
      ((Continuous.continuousOn (by fun_prop)).memLp_top_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self).mono_exponent le_top
    have hf₂_lq : MemLp f₂ (ENNReal.ofReal q) μ :=
      ((Continuous.continuousOn (by fun_prop)).memLp_top_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self).mono_exponent le_top
    have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ hu_nn _) hf₁_lp hf₂_lq
    rw [← intervalIntegral.integral_of_le hL_nn, ← intervalIntegral.integral_of_le hL_nn,
      ← intervalIntegral.integral_of_le hL_nn] at h_holder
    change ∫ t in (-L)..L, f₁ t * f₂ t ≤ _ at h_holder
    rw [hu_norm, Real.one_rpow, mul_one] at h_holder
    have hrpow : ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
        ((∫ t in (-L)..L, f₁ t ^ p) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hpt_j.trans h_holder) hp_pos.le
    rw [← Real.rpow_mul (intervalIntegral.integral_nonneg hL_nn fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (lt_trans zero_lt_one hp).ne', Real.rpow_one] at hrpow
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ ‖g.1 (y : AddCircle (2 * Real.pi))‖ ^ p) (x j) (a := -L) (b := L)
    rw [sub_neg_eq_add] at hcomp
    exact hrpow.trans_eq hcomp
  have hsum_step : ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      sigmaVal δ N * ∫ θ : AddCircle (2 * Real.pi), ‖g.1 θ‖ ^ p :=
    (Finset.sum_le_sum fun j _ ↦ h_each j).trans
      (sum_intervalIntegral_le_sigmaVal_mul_integral hN hr hx_mono hx_mem hδ (by fun_prop)
        fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hsig_nn : 0 ≤ sigmaVal δ N := by
    rw [sigmaVal_eq_natCeil (hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem) hN]
    exact Nat.cast_nonneg _
  calc ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p
      ≤ sigmaVal δ N * ∫ θ : AddCircle (2 * Real.pi), ‖g.1 θ‖ ^ p := hsum_step
    _ ≤ sigmaVal δ N * ((uHatReal N u N)⁻¹ ^ p * ∫ θ : AddCircle (2 * Real.pi), ‖s θ‖ ^ p) :=
        mul_le_mul_of_nonneg_left h_l2 hsig_nn
    _ = sigmaVal δ N * (uHatReal N u N)⁻¹ ^ p * ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p := by
        ring

private lemma large_sieve_of_admissible_one {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) ⊤ (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_le_one : ∀ t, u t ≤ 1) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
      sigmaVal δ N * (uHatReal N u N)⁻¹ *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) := by
  have hp1' : Fact (1 ≤ ENNReal.ofReal 1) := ⟨ENNReal.one_le_ofReal.mpr le_rfl⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_nn : -L ≤ L := by
    dsimp only [L]
    have hL_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
    linarith
  let g : trigPolySubmodule N :=
    (trigPolyToLp N (ENNReal.ofReal 1)).symm
      (measureConvCLM N (ENNReal.ofReal 1) (invDiracMeasure N u)
        (trigPolyToLp N (ENNReal.ofReal 1) ⟨s, hs⟩))
  obtain ⟨h_pt, h_l2⟩ := norm_inv_conv_eval_le hN le_rfl (le_top : (1 : ℝ≥0∞) ≤ ⊤)
    hu_ne hu_nn hu_even hu_supp hs
  have h_each : ∀ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
      ∫ y in (x j - L)..(x j + L), ‖g.1 (y : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) := by
    intro j
    rw [Real.rpow_one]
    refine (h_pt (x j)).trans ?_
    have hi1 : IntervalIntegrable (fun t ↦
        ‖g.1 (((x j - t : ℝ) : AddCircle (2 * Real.pi)))‖ * u (t : AddCircle (2 * Real.pi)))
        volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦
        ‖g.1 (((x j - t : ℝ) : AddCircle (2 * Real.pi)))‖) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hL_nn hi1 hi2 fun t _ ↦
      mul_le_of_le_one_right (norm_nonneg _) (hu_le_one _)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ ‖g.1 (y : AddCircle (2 * Real.pi))‖) (x j) (a := -L) (b := L)
    rw [sub_neg_eq_add] at hcomp
    refine hmono.trans ?_
    rw [hcomp]
    simp_rw [Real.rpow_one]
    exact le_rfl
  have hsum_step : ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
      sigmaVal δ N * ∫ θ : AddCircle (2 * Real.pi), ‖g.1 θ‖ ^ (1 : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ h_each j).trans
      (sum_intervalIntegral_le_sigmaVal_mul_integral hN hr hx_mono hx_mem hδ (by fun_prop)
        fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hsig_nn : 0 ≤ sigmaVal δ N := by
    rw [sigmaVal_eq_natCeil (hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem) hN]
    exact Nat.cast_nonneg _
  rw [Real.rpow_one] at h_l2
  calc ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ)
      ≤ sigmaVal δ N * ∫ θ : AddCircle (2 * Real.pi), ‖g.1 θ‖ ^ (1 : ℝ) := hsum_step
    _ ≤ sigmaVal δ N * ((uHatReal N u N)⁻¹ * ∫ θ : AddCircle (2 * Real.pi), ‖s θ‖ ^ (1 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_l2 hsig_nn
    _ = sigmaVal δ N * (uHatReal N u N)⁻¹ * ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) := by
        ring

/-! ### Extremal kernel `u_p` for `p > 1` and trapezoidal approximation for `p = 1` -/

private lemma extremalCosineKernel_spec {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) :
    let q : ℝ := p / (p - 1)
    let Ip : ℝ := ∫ t in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)), |Real.cos ((N : ℝ) * t)| ^ p
    ∃ u : C(AddCircle (2 * Real.pi), ℝ),
      eLpNorm (⇑u) (ENNReal.ofReal q) (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 ∧
      (∀ t, 0 ≤ u t) ∧ (∀ t, u (-t) = u t) ∧
      (tsupport (⇑u) ⊆
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) ∧
      (∫ t in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)),
        u (t : AddCircle (2 * Real.pi)) ^ q = 1) ∧
      uHatReal N u N = Ip ^ (1 / p) := by
  intro q Ip
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_le : 1 ≤ p := hp.le
  set L : ℝ := Real.pi / (2 * N)
  have hL_pos : 0 < L := by positivity
  have hL_pi : L ≤ Real.pi / 2 := by
    dsimp only [L]
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos
      (by nlinarith [show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN])
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hpq.symm.pos
  have hIp_eq : Ip = (N : ℝ)⁻¹ * ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p :=
    integral_cos_mul_rpow_neg_pi_div_two_mul hN p
  have hIp_pos : 0 < Ip := by
    rw [hIp_eq]
    have hcos_pos := (by positivity : 0 ≤ Real.pi / (p + 1)).trans_lt
      (pi_div_add_one_lt_integral_cos_rpow hp1_le)
    exact mul_pos (inv_pos.mpr hN_pos) hcos_pos
  set c : ℝ := Ip ^ (-(1 / q))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hIp_pos _
  let f : ℝ → ℝ := fun y ↦ c * (if |y| ≤ L then (Real.cos ((N : ℝ) * y)) ^ (p - 1) else 0)
  have hf_cont : Continuous f := by
    refine continuous_const.mul (Continuous.if_le ?_ continuous_const
      continuous_abs continuous_const fun y hy ↦ ?_)
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr (sub_pos.mpr hp).le
    · have hNy : |(N : ℝ) * y| = Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hN_pos, hy]
        dsimp only [L]; field_simp
      have hcos0 : Real.cos ((N : ℝ) * y) = 0 := by
        rcases abs_eq (by positivity : 0 ≤ Real.pi / 2) |>.mp hNy with h | h <;> simp [h]
      rw [hcos0, Real.zero_rpow (sub_pos.mpr hp).ne']
  have hf_zero : ∀ y : ℝ, L < |y| → f y = 0 := fun y hy ↦ by
    simp only [f, show ¬ (|y| ≤ L) from not_le.mpr hy, ↓reduceIte, mul_zero]
  have hf_zero_pi : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0 := fun y hy ↦
    hf_zero y (lt_of_le_of_lt hL_pi hy)
  have hf_even : ∀ y : ℝ, f (-y) = f y := fun y ↦ by
    simp only [f, abs_neg, mul_neg, Real.cos_neg]
  let u : C(AddCircle (2 * Real.pi), ℝ) := circleBump f hf_cont hf_zero_pi
  have hu_nn : ∀ θ, 0 ≤ u θ := by
    intro θ
    simp only [u, circleBump, ContinuousMap.coe_mk, f]
    split_ifs with h
    · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc (by
        have habs : |(N : ℝ) * circleAngle θ| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hN_pos]
          calc (N : ℝ) * |circleAngle θ| ≤ N * L := mul_le_mul_of_nonneg_left h hN_pos.le
            _ = Real.pi / 2 := by dsimp only [L]; field_simp
        exact abs_le.mp habs)) _)
    · exact mul_nonneg hc_pos.le le_rfl
  have hu_even : ∀ θ, u (-θ) = u θ := circleBump_even f hf_cont hf_zero_pi hf_even
  have hu_supp : tsupport (⇑u) ⊆ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-L) L :=
    tsupport_circleBump_subset f hf_cont hL_pi hf_zero
  have hf0 : f 0 ≠ 0 := by
    simp only [f, abs_zero, hL_pos.le, ↓reduceIte, mul_zero, Real.cos_zero, Real.one_rpow, mul_one]
    exact hc_pos.ne'
  have hq_gt : 1 < q := by
    have hpi : 0 < p⁻¹ := inv_pos.mpr hp_pos
    have hqi : q⁻¹ < 1 := by linarith [hpq.inv_add_inv_eq_one]
    calc (1 : ℝ) = q * q⁻¹ := (mul_inv_cancel₀ hq_pos.ne').symm
      _ < q * 1 := mul_lt_mul_of_pos_left hqi hq_pos
      _ = q := mul_one q
  have hu_ne : eLpNorm (⇑u) (ENNReal.ofReal q) (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 :=
    circleBump_eLpNorm_ne_zero f hf_cont hf_zero_pi hf0 (ENNReal.one_le_ofReal.mpr hq_gt.le)
  have hpq_mul : (p - 1) * q = p := by dsimp only [q]; field_simp [(sub_pos.mpr hp).ne']
  have hcos_nn_on : ∀ t ∈ Set.uIcc (-L) L, 0 ≤ Real.cos ((N : ℝ) * t) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply Real.cos_nonneg_of_mem_Icc
    have habs : |(N : ℝ) * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hN_pos]
      calc (N : ℝ) * |t| ≤ N * L := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hN_pos.le
        _ = Real.pi / 2 := by dsimp only [L]; field_simp
    exact abs_le.mp habs
  have hu_norm : ∫ t in (-L)..L, u (t : AddCircle (2 * Real.pi)) ^ q = 1 := by
    have hcongr : ∫ t in (-L)..L, u (t : AddCircle (2 * Real.pi)) ^ q =
        ∫ t in (-L)..L, c ^ q * |Real.cos ((N : ℝ) * t)| ^ p := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hcos_nn := hcos_nn_on t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_abs : |t| ≤ L := abs_le.mpr ht
      rw [circleBump_apply_coe f hf_cont hf_zero_pi (ht_abs.trans hL_pi)]
      simp only [f, ht_abs, ↓reduceIte]
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hcos_nn _), ← Real.rpow_mul hcos_nn,
        hpq_mul, abs_of_nonneg hcos_nn]
    rw [hcongr, intervalIntegral.integral_const_mul]
    change c ^ q * Ip = 1
    rw [show c = Ip ^ (-(1 / q)) from rfl, ← Real.rpow_mul hIp_pos.le,
      show -(1 / q) * q = -1 by field_simp [hq_pos.ne'], Real.rpow_neg_one,
      inv_mul_cancel₀ hIp_pos.ne']
  have huhat : uHatReal N u N = Ip ^ (1 / p) := by
    have h_even_int : ∫ t in (-L)..(0 : ℝ),
          u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) =
        ∫ t in (0 : ℝ)..L,
          u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L)
        (fun t : ℝ ↦ u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t))
      rw [neg_zero] at h
      have heq : (fun t : ℝ ↦ u ((-t : ℝ) : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * -t)) =
          fun t : ℝ ↦ u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) := by
        ext t; rw [AddCircle.coe_neg, hu_even, mul_neg, Real.cos_neg]
      rw [heq] at h
      exact h.symm
    have hcont_prod : Continuous (fun t : ℝ ↦
        u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t)) := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_prod.intervalIntegrable (-L) 0 (μ := volume))
      (hcont_prod.intervalIntegrable 0 L (μ := volume))
    rw [uHatReal_def, two_mul]
    change (∫ t in (0 : ℝ)..L, u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t)) +
        (∫ t in (0 : ℝ)..L, u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t)) =
      Ip ^ (1 / p)
    conv_lhs => lhs; rw [← h_even_int]
    rw [hadj]
    have hcongr : ∫ t in (-L)..L, u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) =
        ∫ t in (-L)..L, c * |Real.cos ((N : ℝ) * t)| ^ p := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hcos_nn := hcos_nn_on t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_abs : |t| ≤ L := abs_le.mpr ht
      rw [circleBump_apply_coe f hf_cont hf_zero_pi (ht_abs.trans hL_pi)]
      simp only [f, ht_abs, ↓reduceIte, mul_assoc, abs_of_nonneg hcos_nn]
      congr 1
      rcases eq_or_lt_of_le hcos_nn with hcos0 | hcos_pos
      · rw [← hcos0, mul_zero, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one hcos_pos.ne', sub_add_cancel]
    rw [hcongr, intervalIntegral.integral_const_mul]
    change c * Ip = Ip ^ (1 / p)
    calc c * Ip = Ip ^ (-(1 / q)) * Ip ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Ip ^ (-(1 / q) + 1) := (Real.rpow_add hIp_pos _ _).symm
      _ = Ip ^ (1 / p) := by
          congr 1; simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]
  exact ⟨u, hu_ne, hu_nn, hu_even, hu_supp, hu_norm, huhat⟩

private lemma large_sieve_rpow_integral_gt_one {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p : ℝ} (hp : 1 < p) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_le : 1 ≤ p := hp.le
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set L : ℝ := Real.pi / (2 * N)
  set Ip : ℝ := ∫ t in (-L)..L, |Real.cos ((N : ℝ) * t)| ^ p
  have hIp_eq : Ip = (N : ℝ)⁻¹ * ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p :=
    integral_cos_mul_rpow_neg_pi_div_two_mul hN p
  have hIp_pos : 0 < Ip := by
    rw [hIp_eq]
    have hcos_pos := (by positivity : 0 ≤ Real.pi / (p + 1)).trans_lt
      (pi_div_add_one_lt_integral_cos_rpow hp1_le)
    exact mul_pos (inv_pos.mpr hN_pos) hcos_pos
  obtain ⟨u, hu_ne, hu_nn, hu_even, hu_supp, hu_norm, huhat⟩ := extremalCosineKernel_spec hN hp
  have hmain := large_sieve_of_admissible_gt_one hN hr hx_mono hx_mem hδ hs hp hpq
    hu_ne hu_nn hu_even hu_supp hu_norm
  have hconst : sigmaVal δ N * (uHatReal N u N)⁻¹ ^ p =
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) := by
    rw [huhat, ← Real.rpow_neg hIp_pos.le, ← Real.rpow_mul hIp_pos.le,
      show -(1 / p) * p = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one, hIp_eq,
      mul_inv, inv_inv, inv_integral_cos_rpow_eq_gamma_ratio hp1_le]
    ring
  rw [hconst] at hmain
  exact hmain

private lemma trapezoidalKernel_spec {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / (2 * N)) :
    ∃ u : C(AddCircle (2 * Real.pi), ℝ),
      eLpNorm (⇑u) ⊤ (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 ∧
      (∀ t, 0 ≤ u t) ∧ (∀ t, u t ≤ 1) ∧ (∀ t, u (-t) = u t) ∧
      (tsupport (⇑u) ⊆
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) ∧
      2 * Real.sin ((N : ℝ) * (Real.pi / (2 * N) - ε)) / N ≤ uHatReal N u N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_pi : L ≤ Real.pi / 2 := by
    dsimp only [L]
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos
      (by nlinarith [show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN])
  have hNL : (N : ℝ) * L = Real.pi / 2 := by dsimp only [L]; field_simp
  let f : ℝ → ℝ := fun y ↦ min 1 (max 0 ((L - |y|) / ε))
  have hf_cont : Continuous f := by fun_prop
  have hf_zero : ∀ y : ℝ, L < |y| → f y = 0 := fun y hy ↦ by
    have hneg : (L - |y|) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le
    simp only [f, max_eq_left hneg, min_eq_right zero_le_one]
  have hf_zero_pi : ∀ y : ℝ, Real.pi / 2 < |y| → f y = 0 := fun y hy ↦
    hf_zero y (lt_of_le_of_lt hL_pi hy)
  have hf_even : ∀ y, f (-y) = f y := fun y ↦ by simp only [f, abs_neg]
  let u : C(AddCircle (2 * Real.pi), ℝ) := circleBump f hf_cont hf_zero_pi
  have hu_nn : ∀ θ, 0 ≤ u θ := fun θ ↦ le_min zero_le_one (le_max_left _ _)
  have hu_le_one : ∀ θ, u θ ≤ 1 := fun θ ↦ min_le_left _ _
  have hu_even : ∀ θ, u (-θ) = u θ := circleBump_even f hf_cont hf_zero_pi hf_even
  have hu_supp : tsupport (⇑u) ⊆ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-L) L :=
    tsupport_circleBump_subset f hf_cont hL_pi hf_zero
  have hf0 : f 0 ≠ 0 := by
    have hgt : 1 ≤ L / ε := by rw [le_div_iff₀ hε_pos, one_mul]; exact hε_lt.le
    have hf0_eq : f 0 = 1 := by
      simp only [f, abs_zero, sub_zero]
      rw [max_eq_right (zero_le_one.trans hgt), min_eq_left hgt]
    rw [hf0_eq]
    exact one_ne_zero
  have hu_ne : eLpNorm (⇑u) ⊤ (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 :=
    circleBump_eLpNorm_ne_zero f hf_cont hf_zero_pi hf0 le_top
  refine ⟨u, hu_ne, hu_nn, hu_le_one, hu_even, hu_supp, ?_⟩
  rw [uHatReal_def]
  have hint1 : IntervalIntegrable (fun t ↦
      u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t)) volume 0 (L - ε) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦
      u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t)) volume (L - ε) L :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ t in (0 : ℝ)..(L - ε),
        u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) =
      Real.sin ((N : ℝ) * (L - ε)) / N := by
    have hcongr : ∫ t in (0 : ℝ)..(L - ε),
          u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) =
        ∫ t in (0 : ℝ)..(L - ε), Real.cos ((N : ℝ) * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_abs : |t| ≤ L - ε := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hu1 : u (t : AddCircle (2 * Real.pi)) = 1 := by
        rw [circleBump_apply_coe f hf_cont hf_zero_pi (by linarith)]
        have hge1 : 1 ≤ (L - |t|) / ε := by rw [le_div_iff₀ hε_pos, one_mul]; linarith
        simp [f, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
      rw [hu1, one_mul]
    rw [hcongr]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := L - ε)
      Real.cos hN_pos.ne'
    rw [mul_zero, smul_eq_mul, integral_cos, Real.sin_zero, sub_zero] at hcomp
    rw [hcomp, inv_eq_one_div, div_mul_eq_mul_div, one_mul]
  have hpart2 : 0 ≤ ∫ t in (L - ε)..L,
      u (t : AddCircle (2 * Real.pi)) * Real.cos ((N : ℝ) * t) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
    have hcos_nn : 0 ≤ Real.cos ((N : ℝ) * t) := Real.cos_nonneg_of_mem_Icc (by
      constructor
      · linarith [Real.pi_pos, mul_nonneg hN_pos.le (show 0 ≤ t by linarith [ht.1])]
      · calc (N : ℝ) * t ≤ N * L := mul_le_mul_of_nonneg_left ht.2 hN_pos.le
          _ = Real.pi / 2 := hNL)
    exact mul_nonneg (hu_nn _) hcos_nn
  have hdiv : 2 * Real.sin ((N : ℝ) * (L - ε)) / N =
      2 * (Real.sin ((N : ℝ) * (L - ε)) / N) := by ring
  rw [hdiv]
  linarith

private lemma large_sieve_rpow_integral_one {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
      (1 * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / 2)) *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_pos : 0 < L := by positivity
  have hNL : (N : ℝ) * L = Real.pi / 2 := by dsimp only [L]; field_simp
  let eps : ℕ → ℝ := fun n ↦ L / (n + 2 : ℝ)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp only [eps]; positivity
  have heps_lt : ∀ n, eps n < L := fun n ↦ div_lt_self hL_pos (by linarith)
  have h_bound_eps : ∀ n : ℕ,
      ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
        sigmaVal δ N * ((N : ℝ) / (2 * Real.sin ((N : ℝ) * (L - eps n)))) *
          ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) := by
    intro n
    set ε := eps n
    obtain ⟨u, hu_ne, hu_nn, hu_le_one, hu_even, hu_supp, h_uhat_lb⟩ :=
      trapezoidalKernel_spec hN (heps_pos n) (heps_lt n)
    have hε_pos : 0 < ε := heps_pos n
    have hε_lt : ε < L := heps_lt n
    have hsin_pos : 0 < Real.sin ((N : ℝ) * (L - ε)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hN_pos (by linarith))
      calc (N : ℝ) * (L - ε)
          < (N : ℝ) * L := mul_lt_mul_of_pos_left (by linarith) hN_pos
        _ = Real.pi / 2 := hNL
        _ < Real.pi := by linarith [Real.pi_pos]
    have h_inv_le : (uHatReal N u N)⁻¹ ≤ (N : ℝ) / (2 * Real.sin ((N : ℝ) * (L - ε))) := by
      have hpos_lhs : 0 < 2 * Real.sin ((N : ℝ) * (L - ε)) / N := by positivity
      have hinv := (inv_le_inv₀ (hpos_lhs.trans_le h_uhat_lb) hpos_lhs).mpr h_uhat_lb
      simpa [inv_div] using hinv
    have hsig_nn : 0 ≤ sigmaVal δ N := by
      rw [sigmaVal_eq_natCeil (hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem) hN]
      exact Nat.cast_nonneg _
    have hint_nn : 0 ≤ ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsieve := large_sieve_of_admissible_one hN hr hx_mono hx_mem hδ hs
      hu_ne hu_nn hu_le_one hu_even hu_supp
    refine hsieve.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_inv_le hsig_nn) hint_nn
  have h_tendsto : Filter.Tendsto (fun n : ℕ ↦
      sigmaVal δ N * ((N : ℝ) / (2 * Real.sin ((N : ℝ) * (L - eps n)))) *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ)) Filter.atTop
      (nhds (sigmaVal δ N * ((N : ℝ) / 2) *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ))) := by
    have h_eps_tend : Filter.Tendsto eps Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have h_arg_tend : Filter.Tendsto (fun n : ℕ ↦ (N : ℝ) * (L - eps n)) Filter.atTop
        (nhds (Real.pi / 2)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (N : ℝ) * (L - eps n)) Filter.atTop
          (nhds ((N : ℝ) * (L - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h_eps_tend)
      simpa [sub_zero, hNL] using h1
    have h_sin_tend : Filter.Tendsto (fun n : ℕ ↦ Real.sin ((N : ℝ) * (L - eps n))) Filter.atTop
        (nhds 1) := by
      simpa [Function.comp_def, Real.sin_pi_div_two] using
        (Real.continuous_sin.tendsto _).comp h_arg_tend
    have h_den_tend : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.sin ((N : ℝ) * (L - eps n))) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.mul h_sin_tend)
    have h_frac_tend : Filter.Tendsto
        (fun n : ℕ ↦ (N : ℝ) / (2 * Real.sin ((N : ℝ) * (L - eps n)))) Filter.atTop
        (nhds ((N : ℝ) / 2)) :=
      tendsto_const_nhds.div h_den_tend two_ne_zero
    exact (tendsto_const_nhds.mul h_frac_tend).mul tendsto_const_nhds
  have h_le_lim : ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ (1 : ℝ) ≤
      sigmaVal δ N * ((N : ℝ) / 2) * ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ (1 : ℝ) :=
    ge_of_tendsto h_tendsto (Filter.Eventually.of_forall h_bound_eps)
  have hgamma1 : (1 * (N : ℝ) * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
      (Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / 2)) = sigmaVal δ N * ((N : ℝ) / 2) := by
    have hinv := inv_integral_cos_rpow_eq_gamma_ratio (by norm_num : (1 : ℝ) ≤ 1)
    have hint1 : ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ (1 : ℝ) = 2 := by
      simp_rw [Real.rpow_one]
      rw [integral_cos, Real.sin_pi_div_two, show -Real.pi / 2 = -(Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two]
      ring
    rw [hint1] at hinv
    calc (1 * (N : ℝ) * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / 2))
        = (N : ℝ) * sigmaVal δ N *
            (1 / (2 * Real.sqrt Real.pi) *
              (Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / 2))) := by ring
      _ = (N : ℝ) * sigmaVal δ N * (2 : ℝ)⁻¹ := by rw [← hinv]
      _ = sigmaVal δ N * ((N : ℝ) / 2) := by ring
  rw [hgamma1]
  exact h_le_lim

/-! ### Main $L^p(\mathbb{T})$ trigonometric large sieve inequalities -/

/-- Integral form of the $L^p(\mathbb{T})$ trigonometric large sieve inequality: for `N > 0`,
`r > 1` strictly increasing points `x` in `(-π, π]` with cyclic spacing `δ = cyclicMinGap x hr`,
any `s ∈ trigPolySubmodule N`, and any `1 ≤ p`,
`∑ j, ‖s (x j)‖ ^ p ≤ (p * N * σ(δ; N) / (2 * √π)) * (Γ(p/2) / Γ(p/2 + 1/2)) * ∫_𝕋 ‖s‖^p`. -/
theorem large_sieve_rpow_trigPoly_integral {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p : ℝ} (hp : 1 ≤ p) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) *
        ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · exact large_sieve_rpow_integral_one hN hr hx_mono hx_mem hδ hs
  · exact large_sieve_rpow_integral_gt_one hN hr hx_mono hx_mem hδ hs hp_gt

/-- $L^p(\mathbb{T})$ trigonometric large sieve inequality: for `N > 0`, `r > 1` strictly
increasing points `x` in `(-π, π]` with cyclic spacing `δ = cyclicMinGap x hr`, any
`s ∈ trigPolySubmodule N`, and any `1 ≤ p`,
`∑ j, ‖s (x j)‖ ^ p ≤ (p * N * σ(δ; N) / (2 * √π)) * (Γ(p/2) / Γ(p/2 + 1/2)) * ‖s‖_{L^p(𝕋)}^p`. -/
theorem large_sieve_rpow_trigPoly {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p : ℝ} (hp : 1 ≤ p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) *
        ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
          (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ ^ p := by
  intro _
  rw [norm_toLp_rpow_eq_integral hp s]
  exact large_sieve_rpow_trigPoly_integral hN hr hx_mono hx_mem hδ hs hp

/-- Closed form of the $L^p(\mathbb{T})$ trigonometric large sieve bound when `p = 2 * l` for a
positive integer `l`. -/
theorem large_sieve_rpow_trigPoly_even {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {l : ℕ} (hl : 0 < l) :
    let p : ℝ := 2 * (l : ℝ)
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.one_le_ofReal.mpr (by
        have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
        linarith)⟩
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      (p * N * sigmaVal δ N * (2 ^ (l - 1) * ((l - 1).factorial : ℝ))) /
        (Real.pi * ∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) *
        ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
          (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ ^ p := by
  intro p _
  have hp1 : 1 ≤ p := by
    have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    dsimp only [p]; linarith
  have hmain := large_sieve_rpow_trigPoly hN hr hx_mono hx_mem hδ hs hp1
  have hconst : (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) =
      (p * N * sigmaVal δ N * (2 ^ (l - 1) * ((l - 1).factorial : ℝ))) /
        (Real.pi * ∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) := by
    have hge := gamma_ratio_even hl
    calc (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2))
        = (N * sigmaVal δ N) *
            ((2 * (l : ℝ)) / (2 * Real.sqrt Real.pi) *
              (Real.Gamma ((2 * (l : ℝ)) / 2) / Real.Gamma ((2 * (l : ℝ)) / 2 + 1 / 2))) := by
            dsimp only [p]; ring
      _ = (N * sigmaVal δ N) *
            ((2 * (l : ℝ)) * (2 ^ (l - 1) * ((l - 1).factorial : ℝ)) /
              (Real.pi * ∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1))) := by rw [hge]
      _ = (p * N * sigmaVal δ N * (2 ^ (l - 1) * ((l - 1).factorial : ℝ))) /
            (Real.pi * ∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) := by
            dsimp only [p]; ring
  rw [hconst] at hmain
  exact hmain

/-- Closed form of the $L^p(\mathbb{T})$ trigonometric large sieve bound when `p = 2 * l + 1` for a
positive integer `l`. -/
theorem large_sieve_rpow_trigPoly_odd {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {l : ℕ} (hl : 0 < l) :
    let p : ℝ := 2 * (l : ℝ) + 1
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.one_le_ofReal.mpr (by
        have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
        linarith)⟩
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p ≤
      (p * N * sigmaVal δ N * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1))) /
        (2 ^ (l + 1) * (l.factorial : ℝ)) *
        ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
          (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ ^ p := by
  intro p _
  have hp1 : 1 ≤ p := by
    have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    dsimp only [p]; linarith
  have hmain := large_sieve_rpow_trigPoly hN hr hx_mono hx_mem hδ hs hp1
  have hconst : (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) =
      (p * N * sigmaVal δ N * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1))) /
        (2 ^ (l + 1) * (l.factorial : ℝ)) := by
    have hgo := gamma_ratio_odd l
    calc (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2))
        = (N * sigmaVal δ N) *
            ((2 * (l : ℝ) + 1) / (2 * Real.sqrt Real.pi) *
              (Real.Gamma ((2 * (l : ℝ) + 1) / 2) /
                Real.Gamma ((2 * (l : ℝ) + 1) / 2 + 1 / 2))) := by
            dsimp only [p]; ring
      _ = (N * sigmaVal δ N) *
            ((2 * (l : ℝ) + 1) * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) /
              (2 ^ (l + 1) * (l.factorial : ℝ))) := by rw [hgo]
      _ = (p * N * sigmaVal δ N * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1))) /
            (2 ^ (l + 1) * (l.factorial : ℝ)) := by
            dsimp only [p]; ring
  rw [hconst] at hmain
  exact hmain

/-- For unit-$L^p$-norm `s ∈ trigPolySubmodule N` (`p ≥ 1`), when `π / (N * δ) ∈ ℤ`,
`∑ j, ‖s (x j)‖ ^ p < (p + 1) / δ`. -/
theorem large_sieve_rpow_trigPoly_unit_dvd {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p : ℝ} (hp : 1 ≤ p)
    (h_unit :
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
      ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ = 1)
    (hdvd : ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p < (p + 1) / δ := by
  have instFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hmain := large_sieve_rpow_trigPoly_integral hN hr hx_mono hx_mem hδ hs hp
  have h_int : ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p = 1 := by
    have hnorm := norm_toLp_rpow_eq_integral hp s
    change (∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p) = 1
    rw [← hnorm, h_unit, Real.one_rpow]
  rw [h_int, mul_one] at hmain
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem
  have hsig_eq : sigmaVal δ N = Real.pi / ((N : ℝ) * δ) := by
    simp only [sigmaVal_def, hdvd, ↓reduceIte]
  have hsig_pos : 0 < sigmaVal δ N := hsig_eq ▸ by positivity
  have hlt := mul_lt_mul_of_pos_left (gamma_ratio_lt_add_one_div_pi hp) (mul_pos hN_pos hsig_pos)
  have hlhs : (N : ℝ) * sigmaVal δ N *
      (p / (2 * Real.sqrt Real.pi) * (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2))) =
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) := by ring
  have hrhs : (N : ℝ) * sigmaVal δ N * ((p + 1) / Real.pi) = (p + 1) / δ := by
    rw [hsig_eq]
    field_simp
  rw [hlhs, hrhs] at hlt
  exact hmain.trans_lt hlt

/-- For unit-$L^p$-norm `s ∈ trigPolySubmodule N` (`p ≥ 1`), when `π / (N * δ) ∉ ℤ`,
`∑ j, ‖s (x j)‖ ^ p < (p + 1) * (N / π + 1 / δ)`. -/
theorem large_sieve_rpow_trigPoly_unit_not_dvd {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {s : C(AddCircle (2 * Real.pi), ℂ)}
    (hs : s ∈ trigPolySubmodule N) {p : ℝ} (hp : 1 ≤ p)
    (h_unit :
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
      ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ = 1)
    (hndvd : ¬ ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k) :
    ∑ j : Fin r, ‖s (x j : AddCircle (2 * Real.pi))‖ ^ p <
      (p + 1) * ((N : ℝ) / Real.pi + 1 / δ) := by
  have instFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hmain := large_sieve_rpow_trigPoly_integral hN hr hx_mono hx_mem hδ hs hp
  have h_int : ∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p = 1 := by
    have hnorm := norm_toLp_rpow_eq_integral hp s
    change (∫ t : AddCircle (2 * Real.pi), ‖s t‖ ^ p) = 1
    rw [← hnorm, h_unit, Real.one_rpow]
  rw [h_int, mul_one] at hmain
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem
  have hsig_pos : 0 < sigmaVal δ N := by
    rw [sigmaVal_def, ite_eq_right hndvd]
    have hnn : 0 ≤ Int.floor (Real.pi / ((N : ℝ) * δ)) := Int.floor_nonneg.mpr (by positivity)
    linarith [show (0 : ℝ) ≤ Int.floor (Real.pi / ((N : ℝ) * δ)) from by exact_mod_cast hnn]
  have hlt1 := mul_lt_mul_of_pos_left (gamma_ratio_lt_add_one_div_pi hp) (mul_pos hN_pos hsig_pos)
  have hsig_lt := sigmaVal_lt_one_add hndvd
  have hlt2 : (N : ℝ) * sigmaVal δ N * ((p + 1) / Real.pi) <
      (N : ℝ) * (1 + Real.pi / ((N : ℝ) * δ)) * ((p + 1) / Real.pi) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsig_lt hN_pos) (by positivity)
  have hlhs : (N : ℝ) * sigmaVal δ N *
      (p / (2 * Real.sqrt Real.pi) * (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2))) =
      (p * N * sigmaVal δ N / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) := by ring
  have hrhs : (N : ℝ) * (1 + Real.pi / ((N : ℝ) * δ)) * ((p + 1) / Real.pi) =
      (p + 1) * ((N : ℝ) / Real.pi + 1 / δ) := by
    field_simp
  rw [hlhs] at hlt1
  rw [hrhs] at hlt2
  exact hmain.trans_lt (hlt1.trans hlt2)

/-! ### Non-degenerate joint-hypothesis witnesses -/

private noncomputable def unitTrigPoly (p : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  (((2 * Real.pi) ^ (-(1 / p)) : ℝ) : ℂ) • fourier (T := 2 * Real.pi) 1

private lemma unitTrigPoly_mem {N : ℕ} (hN : 0 < N) (p : ℝ) :
    unitTrigPoly p ∈ trigPolySubmodule N := by
  refine Submodule.smul_mem _ _ (fourier_mem_trigPolySubmodule ?_)
  rw [Finset.mem_Icc]
  have h1 : (1 : ℤ) ≤ N := Int.ofNat_le.mpr hN
  exact ⟨by omega, h1⟩

private lemma unitTrigPoly_ne_zero (p : ℝ) : unitTrigPoly p ≠ 0 := by
  intro h0
  have hc_pos : 0 < (2 * Real.pi) ^ (-(1 / p)) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hval := congrArg (fun f : C(AddCircle (2 * Real.pi), ℂ) ↦ ‖f 0‖) h0
  simp only [unitTrigPoly, ContinuousMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc_pos, fourier_apply, Circle.norm_coe, mul_one,
    ContinuousMap.zero_apply, norm_zero] at hval
  exact hc_pos.ne' hval

private lemma unitTrigPoly_norm_toLp {p : ℝ} (hp : 1 ≤ p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
      (volume : Measure (AddCircle (2 * Real.pi))) ℂ (unitTrigPoly p)‖ = 1 := by
  intro _
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hc_pos : 0 < (2 * Real.pi) ^ (-(1 / p)) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hpt : ∀ t : AddCircle (2 * Real.pi), ‖unitTrigPoly p t‖ = (2 * Real.pi) ^ (-(1 / p)) := by
    intro t
    simp only [unitTrigPoly, ContinuousMap.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_pos, fourier_apply, Circle.norm_coe, mul_one]
  have hint_one : ∫ _ : AddCircle (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
    have h := hint_one
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h
  have hint : ∫ t : AddCircle (2 * Real.pi), ‖unitTrigPoly p t‖ ^ p = 1 := by
    simp_rw [hpt]
    rw [integral_const, smul_eq_mul, mul_comm, hvol,
      ← Real.rpow_mul Real.two_pi_pos.le, show -(1 / p) * p = -1 by field_simp [hp_pos.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ Real.two_pi_pos.ne']
  have hnorm_rpow := norm_toLp_rpow_eq_integral hp (unitTrigPoly p)
  rw [hint] at hnorm_rpow
  calc ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) ℂ (unitTrigPoly p)‖
      = (‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
          (volume : Measure (AddCircle (2 * Real.pi))) ℂ (unitTrigPoly p)‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = 1 := by rw [hnorm_rpow, Real.one_rpow]

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`large_sieve_rpow_trigPoly`),
Corollary 2 (`large_sieve_rpow_trigPoly_even`), and Corollary 3(i)
(`large_sieve_rpow_trigPoly_unit_dvd`): for `N = 1`, `r = 2`, `x = ![0, π]`, `δ = π`,
`p = 2`, and the non-constant unit-$L^2$-norm trigonometric polynomial
`s(t) = (2π)^(-1/2) e^{it} ∈ T_1`, all hypotheses hold with `π / (N * δ) = 1 ∈ ℤ`. -/
theorem large_sieve_nonvacuous_dvd :
    ∃ (N r : ℕ) (hr : 1 < r) (x : Fin r → ℝ) (δ : ℝ)
      (s : C(AddCircle (2 * Real.pi), ℂ)) (p : ℝ) (hp : 1 ≤ p),
      0 < N ∧
      StrictMono x ∧
      (∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      cyclicMinGap x hr = δ ∧
      s ∈ trigPolySubmodule N ∧
      (have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
       ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
         (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ = 1) ∧
      (∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k) ∧
      s ≠ 0 := by
  let x : Fin 2 → ℝ := ![0, Real.pi]
  have hx_mono : StrictMono x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | simpa [x] using Real.pi_pos
  have hx_mem : ∀ j : Fin 2, x j ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro j
    fin_cases j
    · change (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    · change Real.pi ∈ Set.Ioc (-Real.pi) Real.pi
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hgap : cyclicMinGap x (by decide : 1 < 2) = Real.pi := by
    rw [cyclicMinGap_def]
    apply le_antisymm
    · have h0 := Finset.inf'_le (cyclicGap 2 (by decide) x) (Finset.mem_univ (0 : Fin 2))
      simpa [cyclicGap_def, x] using h0
    · refine (Finset.le_inf'_iff ⟨(0 : Fin 2), Finset.mem_univ _⟩
        (cyclicGap 2 (by decide) x)).2 fun j _ ↦ ?_
      fin_cases j
      · simp [cyclicGap_def, x]
      · simp [cyclicGap_def, x]
        linarith
  refine ⟨1, 2, by decide, x, Real.pi, unitTrigPoly 2, 2, by norm_num,
    Nat.one_pos, hx_mono, hx_mem, hgap, unitTrigPoly_mem Nat.one_pos 2,
    unitTrigPoly_norm_toLp (by norm_num), ⟨1, ?_⟩, unitTrigPoly_ne_zero 2⟩
  simp [Real.pi_ne_zero]

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`large_sieve_rpow_trigPoly`),
Corollary 2 (`large_sieve_rpow_trigPoly_odd`), and Corollary 3(ii)
(`large_sieve_rpow_trigPoly_unit_not_dvd`): for `N = 1`, `r = 2`, `x = ![0, 2π / 3]`,
`δ = 2π / 3`, `p = 3`, and the non-constant unit-$L^3$-norm trigonometric polynomial
`s(t) = (2π)^(-1/3) e^{it} ∈ T_1`, all hypotheses hold with `π / (N * δ) = 3 / 2 ∉ ℤ`. -/
theorem large_sieve_nonvacuous_not_dvd :
    ∃ (N r : ℕ) (hr : 1 < r) (x : Fin r → ℝ) (δ : ℝ)
      (s : C(AddCircle (2 * Real.pi), ℂ)) (p : ℝ) (hp : 1 ≤ p),
      0 < N ∧
      StrictMono x ∧
      (∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      cyclicMinGap x hr = δ ∧
      s ∈ trigPolySubmodule N ∧
      (have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
       ‖ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p)
         (volume : Measure (AddCircle (2 * Real.pi))) ℂ s‖ = 1) ∧
      (¬ ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k) ∧
      s ≠ 0 := by
  let x : Fin 2 → ℝ := ![0, 2 * Real.pi / 3]
  have hx_mono : StrictMono x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact (by change (0 : ℝ) < 2 * Real.pi / 3; positivity)
  have hx_mem : ∀ j : Fin 2, x j ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro j
    fin_cases j
    · change (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    · change 2 * Real.pi / 3 ∈ Set.Ioc (-Real.pi) Real.pi
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hgap : cyclicMinGap x (by decide : 1 < 2) = 2 * Real.pi / 3 := by
    rw [cyclicMinGap_def]
    apply le_antisymm
    · have h0 := Finset.inf'_le (cyclicGap 2 (by decide) x) (Finset.mem_univ (0 : Fin 2))
      simpa [cyclicGap_def, x] using h0
    · refine (Finset.le_inf'_iff ⟨(0 : Fin 2), Finset.mem_univ _⟩
        (cyclicGap 2 (by decide) x)).2 fun j _ ↦ ?_
      fin_cases j
      · simp [cyclicGap_def, x]
      · simp [cyclicGap_def, x]
        linarith [Real.pi_pos]
  refine ⟨1, 2, by decide, x, 2 * Real.pi / 3, unitTrigPoly 3, 3, by norm_num,
    Nat.one_pos, hx_mono, hx_mem, hgap, unitTrigPoly_mem Nat.one_pos 3,
    unitTrigPoly_norm_toLp (by norm_num), ?_, unitTrigPoly_ne_zero 3⟩
  rintro ⟨k, hk⟩
  have hval : Real.pi / (((1 : ℕ) : ℝ) * (2 * Real.pi / 3)) = 3 / 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [Nat.cast_one, one_mul]
    field_simp
  rw [hval] at hk
  have hk2 : (2 : ℝ) * (k : ℝ) = 3 := by linarith
  have hk_int : (2 : ℤ) * k = 3 := by exact_mod_cast hk2
  omega

end Papers.arxiv_2209_12294
