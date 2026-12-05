module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.PeripheralEstimate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Three-Regime Peripheral Asymptotics, Subcritical Vanishing, and Supercritical Negligibility

Proves under standard Lean axioms the asymptotic equivalence of `peripheralSetD` with the
parameter-free reduced-coordinate complement `reducedPeripheralSet`, the three-regime asymptotic
upper bounds over `peripheralSetD` without any exponential upper growth hypothesis on `M(n)`,
subcritical vanishing of the Fourier integral over `reducedPeripheralSet` and `fourierCube ν`, and
supercritical negligibility relative to `firstMomentMainScale` across all scaling regimes
(including boundary ratios) (`arXiv:2210.00656`).

## Main declarations

* `reducedPeripheralSet`, `measurableSet_reducedPeripheralSet`,
  `reducedPeripheralSet_subset_fourierCube`, `fourierCube_sdiff_reducedPeripheralSet_eq`,
  `eventually_peripheralSetD_eq_reducedPeripheralSet`: parameter-free peripheral set
  `{x ∈ fourierCube ν | (log n)² / n ≤ ∑ a, (M z_a(x))²}` and eventual equality with
  `peripheralSetD ν n (M n) b`.
* `exists_eventually_integral_peripheralSetD_le_top`,
  `exists_eventually_integral_peripheralSetD_le_mid`,
  `exists_eventually_integral_peripheralSetD_le_bot`: three-regime asymptotic peripheral integral
  bounds requiring only `M(n) → ∞`.
* `tendsto_integral_reducedPeripheralSet_zero_of_subcritical`,
  `tendsto_integral_fourierCube_zero_of_subcritical`: subcritical vanishing when
  `lim (n / log M(n)) < 2 / log ν`.
* `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_three`,
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_ge_four`,
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_atTop`,
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero`,
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_unrestricted`: supercritical
  negligibility of the peripheral integral relative to `firstMomentMainScale`, both via the
  three-regime split away from transition ratios and unrestricted across boundary ratios.
* `tendsto_integral_fourierCube_zero_expScaleSeq_three`,
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_expScaleSeq_four`: concrete
  intended-domain `expScaleSeq` sequence witnesses.

## Source correspondence

`main.tex` (`arXiv:2210.00656`), Section 3 Part (II), lines 566–810
(Lemma `\ref{lem2.55}`, `\eqref{3.501}`, `\eqref{star'}`, `\eqref{new3.719}`, `\eqref{new3.72}`)
and Section 3 Part (IV), lines 976–1041 (`\eqref{new3.717}`, `\eqref{newclose}`, `\eqref{etan}`,
Theorem `\ref{newthm1}` peripheral remainder analysis).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Parameter-free peripheral set and asymptotic cut-off equivalence -/

/-- The parameter-free peripheral region of `fourierCube ν` where the rescaled reduced-coordinate
norm squared satisfies `(log n) ^ 2 / n ≤ ∑ a, (M * reducedCoord (partDiffCoord ν x a)) ^ 2`. -/
noncomputable def reducedPeripheralSet (ν n M : ℕ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν |
    (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
      ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2}

/-- Unfolding lemma for `reducedPeripheralSet`. -/
lemma reducedPeripheralSet_def (ν n M : ℕ) :
    reducedPeripheralSet ν n M = {x ∈ fourierCube ν |
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := rfl

/-- `reducedPeripheralSet ν n M` is a Borel-measurable subset of `Fin ν → ℝ`. -/
theorem measurableSet_reducedPeripheralSet (ν n M : ℕ) :
    MeasurableSet (reducedPeripheralSet ν n M) := by
  have heq : reducedPeripheralSet ν n M = fourierCube ν ∩
      {x : Fin ν → ℝ | (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := rfl
  rw [heq]
  refine (measurableSet_fourierCube ν).inter (measurableSet_le measurable_const ?_)
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    (measurable_const.mul
      (measurable_reducedCoord.comp (continuous_partDiffCoord ν a).measurable)).pow_const 2

/-- `reducedPeripheralSet ν n M` is contained in `fourierCube ν`. -/
theorem reducedPeripheralSet_subset_fourierCube (ν n M : ℕ) :
    reducedPeripheralSet ν n M ⊆ fourierCube ν :=
  fun _ hx ↦ hx.1

/-- Complement of `reducedPeripheralSet ν n M` inside `fourierCube ν`. -/
theorem fourierCube_sdiff_reducedPeripheralSet_eq (ν n M : ℕ) :
    fourierCube ν \ reducedPeripheralSet ν n M = {x ∈ fourierCube ν |
      ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 <
        (Real.log (n : ℝ)) ^ 2 / (n : ℝ)} := by
  ext x
  simp only [Set.mem_sdiff, reducedPeripheralSet_def, Set.mem_ofPred_eq, not_and, not_le]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

private lemma pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
  conv_lhs => rw [← Real.exp_log hx]
  rw [← Real.exp_nat_mul]

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  refine eventually_atTop.mpr ⟨⌈max 0 B ^ 2⌉₊, fun n hn ↦ ?_⟩
  have h1 : (max 0 B) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (le_max_right 0 B).trans
    ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt h1))

private lemma tendsto_log_sq_div_self_atTop_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 16 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop).const_mul (16 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set v : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hv2 : v ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hv4 : v ^ 4 = (n : ℝ) := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2, Real.sq_sqrt hn_pos.le]
    have hlog_le : Real.log (n : ℝ) ≤ 4 * v := by
      rw [← hv4, Real.log_pow]
      have hv_log : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hv_pos).trans (by linarith)
      push_cast; linarith
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (4 * v) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) hlog_le 2
    calc
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (4 * v) ^ 2 / v ^ 4 := by
        rw [hv4]; exact div_le_div_of_nonneg_right hsq_le hn_pos.le
      _ = 16 * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [← hv2]; have := hv_pos.ne'; field_simp; ring

/-- For every `b > 0` and any sequence `M(n) → ∞`, `peripheralSetD ν n (M n) b` eventually
coincides with `reducedPeripheralSet ν n (M n)`. -/
theorem eventually_peripheralSetD_eq_reducedPeripheralSet (ν : ℕ) {b : ℝ} (hb : 0 < b)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    ∀ᶠ n : ℕ in atTop, peripheralSetD ν n (M n) b = reducedPeripheralSet ν n (M n) := by
  have h4b2 : 0 < (2 * b) ^ 2 := by positivity
  filter_upwards [hM.eventually_ge_atTop (⌈b⌉₊ + 1),
    tendsto_log_sq_div_self_atTop_zero.eventually (eventually_le_nhds h4b2)] with n hMn hlog
  have hM1 : 1 ≤ M n := by omega
  have hbM : b ≤ (M n : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast (by omega : ⌈b⌉₊ ≤ M n))
  have hcut_ge : (2 * b) ^ 2 ≤ (charFunCutoff b (M n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (two_mul_le_charFunCutoff hb hbM) 2
  exact peripheralSetD_eq_of_cutoff ν n hM1 hb.le (hlog.trans hcut_ge)

/-! ### Combined `D = D₁ ∪ D₂` bound and three-regime asymptotic peripheral estimates -/

private lemma exists_integral_peripheralSetD_le_combined {ν : ℕ} (hν : 3 ≤ ν) {b : ℝ}
    (hb : 1 < b) :
    ∃ (M₀ : ℕ) (C : ℝ), 2 ≤ M₀ ∧ 0 < C ∧ ∀ (M : ℕ), M₀ ≤ M → ∀ (n : ℕ), 9 ≤ n →
      ∫ x in peripheralSetD ν n M b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure M‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) *
            ∑ a ∈ Finset.Ico 1 ν,
              (M : ℝ) ^ (-(a : ℝ) + 1) *
                ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2)) := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨M₁, C₁, _, hC₁, hD1⟩ := exists_integral_peripheralSetD1_le hν hb
  obtain ⟨M₂, C₂, _, hC₂, hD2⟩ := exists_integral_peripheralSetD2_le hν hb
  refine ⟨max 2 (max M₁ M₂), 2 * C₁ + C₂, le_max_left _ _, by positivity, fun M hM n hn ↦ ?_⟩
  have hM₁ : M₁ ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hM
  have hM₂ : M₂ ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (le_trans (by decide : 1 ≤ 2)
    ((le_max_left _ _).trans hM))
  let Φ : (Fin ν → ℝ) → ℝ := fun x ↦ ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure M‖ ^ n
  have hΦ_cont : Continuous Φ := (continuous_integral_perfectCharKernel ν M).norm.pow n
  have hunion : ∫ x in peripheralSetD ν n M b, Φ x =
      (∫ x in peripheralSetD1 ν M b, Φ x) + ∫ x in peripheralSetD2 ν n M b, Φ x := by
    rw [peripheralSetD_def]
    exact setIntegral_union (disjoint_peripheralSetD1_peripheralSetD2 ν n M b)
      (measurableSet_peripheralSetD2 ν n M b)
      ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1)
      ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1)
  let term : ℕ → ℝ := fun a ↦
    (M : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2)
  set S : ℝ := ∑ a ∈ Finset.Ico 1 ν, term a
  have hS_ge_one : 1 ≤ S := by
    have h1_mem : 1 ∈ Finset.Ico 1 ν := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hterm1 : 1 ≤ term 1 := by
      simp only [term, Nat.cast_one, show -(1 : ℝ) + 1 = 0 by ring, Real.rpow_zero, one_mul]
      exact Real.one_le_rpow
        (by linarith [show (0 : ℝ) ≤ (ν : ℝ) * b ^ (-2 : ℝ) by positivity]) (by positivity)
    exact hterm1.trans (Finset.single_le_sum (f := term)
      (fun a _ ↦ by simp only [term]; positivity) h1_mem)
  have hb_neg_le : b ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1 := hD1 M hM₁ n (by omega)
  have h2 := hD2 M hM₂ n hn
  have h1' : ∫ x in peripheralSetD1 ν M b, Φ x ≤
      2 * C₁ * ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) * S :=
    h1.trans ((mul_le_mul_of_nonneg_left (by linarith : b ^ (-(n : ℝ)) + S ≤ 2 * S)
      (by positivity)).trans_eq (by ring))
  have hT2_nn : 0 ≤ ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
      Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) := by
    positivity
  have hT1_nn : 0 ≤ ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) * S := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ ?_)
    simp only [term]; positivity
  rw [hunion]
  nlinarith

private lemma exists_eventually_peripheralSetD_of_term_le {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {b : ℝ} (hb : 1 < b) {R : ℕ → ℝ}
    (hterm : ∀ᶠ n : ℕ in atTop, 2 ≤ M n → 9 ≤ n → ∀ a ∈ Finset.Ico 1 ν,
      ((ν : ℝ) ^ ((n : ℝ) / 2) / (M n : ℝ)) *
        ((M n : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2)) ≤ R n) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          R n) := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨M₀, C, hM₀, hC, hcomb⟩ := exists_integral_peripheralSetD_le_combined hν hb
  refine ⟨C * (ν : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 9, hM.eventually_ge_atTop M₀, hterm] with n hn hMn htn
  have hMn2 : 2 ≤ M n := le_trans hM₀ hMn
  have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRn_nn : 0 ≤ R n := by
    have h1_mem : 1 ∈ Finset.Ico 1 ν := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact (by positivity : (0 : ℝ) ≤ ((ν : ℝ) ^ ((n : ℝ) / 2) / (M n : ℝ)) *
      ((M n : ℝ) ^ (-(1 : ℝ) + 1) * ((1 : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2))).trans
      (by simpa using htn hMn2 hn 1 h1_mem)
  have hsum_le : ((ν : ℝ) ^ ((n : ℝ) / 2) / (M n : ℝ)) *
        ∑ a ∈ Finset.Ico 1 ν,
          (M n : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2) ≤
      (ν : ℝ) * R n := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (htn hMn2 hn)).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le ν 1) hRn_nn
  have hstep := hcomb (M n) hMn n hn
  have h1_le_ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show 1 ≤ ν by omega)
  have hT₂_nn : 0 ≤ ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
      Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) := by
    positivity
  calc
    ∫ x in peripheralSetD ν n (M n) b,
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n
      ≤ C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          (ν : ℝ) * R n) :=
        hstep.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsum_le _) hC.le)
    _ ≤ C * (ν : ℝ) * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          R n) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left hT₂_nn h1_le_ν) le_rfl

private lemma exists_large_b_with_delta_le {ν : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ (ν : ℝ) * b ^ (-2 : ℝ) ≤ ε := by
  set b : ℝ := max 2 (Real.sqrt ((ν : ℝ) / ε) + 1)
  have hb1 : 1 < b := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hb_pos : 0 < b := by linarith
  refine ⟨b, hb1, ?_⟩
  have hb_ge : Real.sqrt ((ν : ℝ) / ε) ≤ b :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hbsq : (ν : ℝ) / ε ≤ b ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb_ge 2)
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hb_pos.le, Real.rpow_natCast,
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hb_pos 2), mul_comm]
  exact (div_le_iff₀ hε).mp hbsq

private lemma add_half_le_exp_sub_one {a : ℕ} (ha : 2 ≤ a) :
    (a : ℝ) + 1 / 2 ≤ Real.exp ((a : ℝ) - 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha3
  · push_cast
    linarith [Real.exp_one_gt_d9]
  · have ha3R : (3 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha3
    have h1 : (a : ℝ) - 1 ≤ Real.exp ((a : ℝ) - 2) := by
      simpa [show (a : ℝ) - 2 + 1 = (a : ℝ) - 1 by ring] using Real.add_one_le_exp ((a : ℝ) - 2)
    have hexp : Real.exp ((a : ℝ) - 1) = Real.exp 1 * Real.exp ((a : ℝ) - 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    nlinarith [Real.exp_one_gt_d9]

private lemma pos_of_two_le_log_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 9 ≤ n) :
    0 < (m : ℝ) ∧ 0 < Real.log (m : ℝ) ∧ 0 < (n : ℝ) / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hm_pos, hlog, half_pos hn_pos⟩

/-- Top-regime peripheral integral bound: when `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n) → κ < 2`,
for every `η > 0` there exist `b > 1` and `C > 0` bounding the peripheral integral by the
Gaussian `D₂` term plus `((ν exp η) ^ (n / 2)) / M(n)`. -/
theorem exists_eventually_integral_peripheralSetD_le_top {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) {η : ℝ}
    (hη : 0 < η) :
    ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) * Real.exp η) ^ ((n : ℝ) / 2) / (M n : ℝ)) := by
  obtain ⟨b, hb, hδ_le⟩ :=
    exists_large_b_with_delta_le (ν := ν) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hη)
  refine ⟨b, hb, exists_eventually_peripheralSetD_of_term_le hν hM hb ?_⟩
  have hb_pos : 0 < b := by linarith
  set δ : ℝ := (ν : ℝ) * b ^ (-2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  have hδ_η : δ ≤ η := hδ_le.trans (min_le_right _ _)
  filter_upwards [hlim.eventually (eventually_lt_nhds hκ)] with n hlt2 hMn2 hn a ha
  obtain ⟨hMn_pos, hL_pos, hN_pos⟩ := pos_of_two_le_log_of_two_le hMn2 hn
  have hN_lt_L : (n : ℝ) / 2 < Real.log (M n : ℝ) := by
    have h1 : (n : ℝ) < 2 * Real.log (M n : ℝ) := (div_lt_iff₀ hL_pos).mp hlt2
    linarith
  have ha_ge1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
  have hu_pos : 0 < (a : ℝ) + δ := by positivity
  have hterm : (M n : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + δ) ^ ((n : ℝ) / 2) ≤
      Real.exp (((n : ℝ) / 2) * η) := by
    rw [Real.rpow_def_of_pos hMn_pos, Real.rpow_def_of_pos hu_pos, ← Real.exp_add, Real.exp_le_exp]
    rcases eq_or_lt_of_le ha_ge1 with rfl | ha2
    · push_cast
      have hlog1 : Real.log (1 + δ) ≤ δ := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
      nlinarith
    · have ha2' : 2 ≤ a := ha2
      have hlog_a : Real.log ((a : ℝ) + δ) ≤ (a : ℝ) - 1 := by
        have hle_exp : (a : ℝ) + δ ≤ Real.exp ((a : ℝ) - 1) :=
          (by linarith : (a : ℝ) + δ ≤ (a : ℝ) + 1 / 2).trans (add_half_le_exp_sub_one ha2')
        simpa [Real.log_exp] using Real.log_le_log hu_pos hle_exp
      have ha_sub_pos : 0 < (a : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr ha2']
      have hneg : Real.log (M n : ℝ) * (-(a : ℝ) + 1) +
          Real.log ((a : ℝ) + δ) * ((n : ℝ) / 2) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_right hlog_a hN_pos.le]
      linarith [mul_pos hN_pos hη]
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_id : (ν : ℝ) ^ ((n : ℝ) / 2) * Real.exp (((n : ℝ) / 2) * η) =
      ((ν : ℝ) * Real.exp η) ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow hν_pos.le (Real.exp_pos η).le,
      Real.rpow_def_of_pos (Real.exp_pos η), Real.log_exp, mul_comm η ((n : ℝ) / 2)]
  exact (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq (by rw [← hrpow_id]; ring)

private lemma exists_eventually_integral_peripheralSetD_le_concave {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) {η : ℝ}
    (hη : 0 < η) :
    ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) * ((n : ℝ) / 2) * Real.exp η / (Real.exp 1 * Real.log (M n : ℝ))) ^
            ((n : ℝ) / 2)) := by
  have hbound_pos : 0 < κ * η / 4 := by positivity
  obtain ⟨b, hb, hδ_le⟩ := exists_large_b_with_delta_le (ν := ν) hbound_pos
  refine ⟨b, hb, exists_eventually_peripheralSetD_of_term_le hν hM hb ?_⟩
  have hb_pos : 0 < b := by linarith
  set δ : ℝ := (ν : ℝ) * b ^ (-2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [hlim.eventually (eventually_gt_nhds (by linarith : κ / 2 < κ))]
    with n hgt hMn2 hn a _
  obtain ⟨hMn_pos, hL_pos, hN_pos⟩ := pos_of_two_le_log_of_two_le hMn2 hn
  have h1 : (κ / 2) * Real.log (M n : ℝ) < (n : ℝ) := (lt_div_iff₀ hL_pos).mp hgt
  have hδL : δ * Real.log (M n : ℝ) ≤ η * ((n : ℝ) / 2) := by
    calc
      δ * Real.log (M n : ℝ) ≤ (κ * η / 4) * Real.log (M n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ_le hL_pos.le
      _ = (η / 2) * ((κ / 2) * Real.log (M n : ℝ)) := by ring
      _ ≤ (η / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = η * ((n : ℝ) / 2) := by ring
  set q : ℝ := ((n : ℝ) / 2) * Real.exp η / (Real.exp 1 * Real.log (M n : ℝ))
  have hq_pos : 0 < q := by positivity
  have hlog_q : Real.log q = Real.log ((n : ℝ) / 2) + η - (1 + Real.log (Real.log (M n : ℝ))) := by
    simp only [q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hN_pos.ne' (Real.exp_pos η).ne',
      Real.log_mul (Real.exp_pos 1).ne' hL_pos.ne', Real.log_exp, Real.log_exp]
  set u : ℝ := (a : ℝ) + δ
  have hu_pos : 0 < u := by positivity
  have hterm : ((M n : ℝ))⁻¹ * ((M n : ℝ) ^ (-(a : ℝ) + 1) * u ^ ((n : ℝ) / 2)) ≤
      q ^ ((n : ℝ) / 2) := by
    have hinv_M : ((M n : ℝ))⁻¹ = Real.exp (-Real.log (M n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hMn_pos]
    rw [hinv_M, Real.rpow_def_of_pos hMn_pos, Real.rpow_def_of_pos hu_pos,
      Real.rpow_def_of_pos hq_pos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hlog_q]
    have hconc := Real.log_le_sub_one_of_pos
      (by positivity : 0 < u * Real.log (M n : ℝ) / ((n : ℝ) / 2))
    rw [Real.log_div (by positivity) hN_pos.ne',
      Real.log_mul hu_pos.ne' hL_pos.ne'] at hconc
    have hmulN := mul_le_mul_of_nonneg_right hconc hN_pos.le
    have hrhs : (u * Real.log (M n : ℝ) / ((n : ℝ) / 2) - 1) * ((n : ℝ) / 2) =
        u * Real.log (M n : ℝ) - ((n : ℝ) / 2) := by
      have := hN_pos.ne'; field_simp
    rw [hrhs] at hmulN
    have hu_def : u * Real.log (M n : ℝ) =
        (a : ℝ) * Real.log (M n : ℝ) + δ * Real.log (M n : ℝ) := by
      simp only [u]; ring
    linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_id : (ν : ℝ) ^ ((n : ℝ) / 2) * q ^ ((n : ℝ) / 2) =
      ((ν : ℝ) * ((n : ℝ) / 2) * Real.exp η / (Real.exp 1 * Real.log (M n : ℝ))) ^
        ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow hν_pos.le hq_pos.le]
    congr 1; simp only [q]; ring
  rw [div_eq_mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq hrpow_id

/-- Middle-regime peripheral integral bound: when `3 ≤ ν`, `M(n) → ∞`, and
`n / log M(n) → κ ∈ (2, 2(ν - 1))`, for every `η > 0` there exist `b > 1` and `C > 0` bounding
the peripheral integral by the Gaussian `D₂` term plus `((ν (n / 2) exp η) / (e log M(n)))^(n / 2)`.
-/
theorem exists_eventually_integral_peripheralSetD_le_mid {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ ∈ Set.Ioo 2 (2 * ((ν : ℝ) - 1)))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) {η : ℝ}
    (hη : 0 < η) :
    ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) * ((n : ℝ) / 2) * Real.exp η / (Real.exp 1 * Real.log (M n : ℝ))) ^
            ((n : ℝ) / 2)) :=
  exists_eventually_integral_peripheralSetD_le_concave hν hM (by linarith [hκ.1]) hlim hη

/-- Bottom-regime peripheral integral bound: when `3 ≤ ν`, `M(n) → ∞`, and either
`n / log M(n) → κ > 2(ν - 1)` or `n / log M(n) → ∞`, for every `η > 0` there exist `b > 1` and
`C > 0` bounding the peripheral integral by the Gaussian `D₂` term plus
`((ν (ν - 1) exp η) ^ (n / 2)) / M(n) ^ (ν - 1)`. -/
theorem exists_eventually_integral_peripheralSetD_le_bot {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ > 2 * ((ν : ℝ) - 1),
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) * ((ν : ℝ) - 1) * Real.exp η) ^ ((n : ℝ) / 2) / (M n : ℝ) ^ (ν - 1)) := by
  have hex_κ' : ∃ κ' > 2 * ((ν : ℝ) - 1),
      ∀ᶠ n : ℕ in atTop, κ' < (n : ℝ) / Real.log (M n : ℝ) := by
    rcases hreg with ⟨κ, hκ, hlim⟩ | hlim
    · exact ⟨(2 * ((ν : ℝ) - 1) + κ) / 2, by linarith,
        hlim.eventually (eventually_gt_nhds (by linarith))⟩
    · exact ⟨2 * ((ν : ℝ) - 1) + 2, by linarith, hlim.eventually_gt_atTop _⟩
  obtain ⟨κ', hκ', hev⟩ := hex_κ'
  set m : ℝ := (ν : ℝ) - 1
  have hm_def : m = (ν : ℝ) - 1 := rfl
  have hm_ge2 : 2 ≤ m := by rw [hm_def]; linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hm_pos : 0 < m := by linarith
  have hgap : 0 < min (κ' / 2 - m) (m * η) := lt_min (by linarith) (by positivity)
  obtain ⟨b, hb, hδ_le⟩ := exists_large_b_with_delta_le (ν := ν) hgap
  refine ⟨b, hb, exists_eventually_peripheralSetD_of_term_le hν hM hb ?_⟩
  have hb_pos : 0 < b := by linarith
  set δ : ℝ := (ν : ℝ) * b ^ (-2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hmδ_le : m + δ ≤ κ' / 2 := by linarith [hδ_le.trans (min_le_left _ _)]
  have hδ_mη : δ ≤ m * η := hδ_le.trans (min_le_right _ _)
  filter_upwards [hev] with n hgt hMn2 hn a ha
  obtain ⟨hMn_pos, hL_pos, hN_pos⟩ := pos_of_two_le_log_of_two_le hMn2 hn
  set L : ℝ := Real.log (M n : ℝ)
  set N : ℝ := (n : ℝ) / 2
  have hmδL_le : (m + δ) * L ≤ N := by
    have h1 : κ' * L < (n : ℝ) := (lt_div_iff₀ hL_pos).mp hgt
    have h2 : (m + δ) * L ≤ (κ' / 2) * L := mul_le_mul_of_nonneg_right hmδ_le hL_pos.le
    linarith [show N = (n : ℝ) / 2 by rfl]
  have hlog_mδ : Real.log (m + δ) ≤ Real.log m + η := by
    have hsplit : m + δ = m * (1 + δ / m) := by have := hm_pos.ne'; field_simp
    rw [hsplit, Real.log_mul hm_pos.ne' (by positivity)]
    have hle1 : Real.log (1 + δ / m) ≤ δ / m := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ / m)]
    have hle2 : δ / m ≤ η := (div_le_iff₀ hm_pos).mpr (by linarith)
    linarith
  have hpowM : (M n : ℝ) ^ (ν - 1) = Real.exp (m * L) := by
    rw [pow_eq_exp_mul_log hMn_pos (ν - 1), Nat.cast_sub (by omega : 1 ≤ ν), Nat.cast_one]
  have ha_lt : a < ν := (Finset.mem_Ico.mp ha).2
  have hu_le_m : (a : ℝ) ≤ m := by
    have ha1 : (a : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast ha_lt
    linarith [hm_def]
  have hu_pos : 0 < (a : ℝ) + δ := by positivity
  have hmδ_pos : 0 < m + δ := by positivity
  have hterm : ((M n : ℝ))⁻¹ * ((M n : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + δ) ^ N) ≤
      (m * Real.exp η) ^ N / (M n : ℝ) ^ (ν - 1) := by
    have hinv_M : ((M n : ℝ))⁻¹ = Real.exp (-L) := by rw [Real.exp_neg, Real.exp_log hMn_pos]
    have hm_exp_pos : 0 < m * Real.exp η := by positivity
    rw [hinv_M, hpowM, div_eq_mul_inv, ← Real.exp_neg, Real.rpow_def_of_pos hMn_pos,
      Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hm_exp_pos,
      Real.log_mul hm_pos.ne' (Real.exp_pos η).ne', Real.log_exp,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hconc := Real.log_le_sub_one_of_pos (by positivity : 0 < ((a : ℝ) + δ) / (m + δ))
    rw [Real.log_div hu_pos.ne' hmδ_pos.ne'] at hconc
    have hsub_div : ((a : ℝ) + δ) / (m + δ) - 1 = -(m - (a : ℝ)) / (m + δ) := by
      have := hmδ_pos.ne'; field_simp; ring
    rw [hsub_div] at hconc
    have hmulN : (m - (a : ℝ)) / (m + δ) * N ≤
        (Real.log (m + δ) - Real.log ((a : ℝ) + δ)) * N := by
      have hneg := mul_le_mul_of_nonneg_right hconc hN_pos.le
      linarith [show (-(m - (a : ℝ)) / (m + δ)) * N = -((m - (a : ℝ)) / (m + δ) * N) by ring]
    have hL_step : (m - (a : ℝ)) * L ≤ (m - (a : ℝ)) / (m + δ) * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmδ_pos]
      calc
        (m - (a : ℝ)) * L * (m + δ) = (m - (a : ℝ)) * ((m + δ) * L) := by ring
        _ ≤ (m - (a : ℝ)) * N := mul_le_mul_of_nonneg_left hmδL_le (by linarith)
    have hlogN : Real.log (m + δ) * N ≤ (Real.log m + η) * N :=
      mul_le_mul_of_nonneg_right hlog_mδ hN_pos.le
    linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_id : (ν : ℝ) ^ N * (m * Real.exp η) ^ N = ((ν : ℝ) * m * Real.exp η) ^ N := by
    rw [← Real.mul_rpow hν_pos.le (by positivity)]
    congr 1; ring
  rw [div_eq_mul_inv, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq
    (by rw [← hrpow_id]; ring)

/-! ### Subcritical vanishing and supercritical negligibility -/

private lemma tendsto_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.exp_neg, neg_mul] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp h1)

private lemma tendsto_rpow_mul_exp_neg_mul_zero {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_zero (half_pos hc)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · set β : ℝ := c / (4 * p)
    have hβ_pos : 0 < β := div_pos hc (mul_pos (by norm_num) hp)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        ((-p * (1 + Real.log β)) / (c / 4))] with n hn1 hnB
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, Real.exp_le_exp]
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hβ_pos hn_pos)
    rw [Real.log_mul hβ_pos.ne' hn_pos.ne'] at hlog
    have hp_mul : p * Real.log (n : ℝ) ≤ p * β * (n : ℝ) - p * (1 + Real.log β) := by nlinarith
    have hpβ : p * β = c / 4 := by simp only [β]; field_simp
    rw [hpβ] at hp_mul
    have hB_mul : -p * (1 + Real.log β) ≤ (n : ℝ) * (c / 4) :=
      (div_le_iff₀ (by positivity : 0 < c / 4)).mp hnB
    linarith [show Real.log (n : ℝ) * p = p * Real.log (n : ℝ) by ring]

private lemma tendsto_rpow_mul_exp_neg_log_sq_zero {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-c * (Real.log ((n : ℝ) / 2)) ^ 2))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · set B : ℝ := max 2 ((2 * p + 1) / c)
    filter_upwards [eventually_ge_atTop 6,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Real.exp B)] with n hn6 hnB
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhalf_ge : Real.exp B ≤ (n : ℝ) / 2 := by linarith
    have hhalf_pos : 0 < (n : ℝ) / 2 := by positivity
    set u : ℝ := Real.log ((n : ℝ) / 2)
    have hu_ge_B : B ≤ u := by
      simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos B) hhalf_ge
    have hu_ge2 : 2 ≤ u := (le_max_left _ _).trans hu_ge_B
    have hu_ge_c : (2 * p + 1) / c ≤ u := (le_max_right _ _).trans hu_ge_B
    have hcu : 2 * p + 1 ≤ c * u := by linarith [(div_le_iff₀ hc).mp hu_ge_c]
    have hlog_n : Real.log (n : ℝ) ≤ 2 * u := by
      rw [show (n : ℝ) = 2 * ((n : ℝ) / 2) by ring, Real.log_mul two_ne_zero hhalf_pos.ne']
      linarith [Real.log_two_lt_d9]
    have hexp_u : (Real.exp u)⁻¹ = 2 * ((n : ℝ))⁻¹ := by
      rw [Real.exp_log hhalf_pos, inv_div, div_eq_mul_inv]
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, ← hexp_u, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have hpu : p * Real.log (n : ℝ) ≤ 2 * p * u := by nlinarith
    have hquad : 2 * p * u - c * u ^ 2 ≤ -u := by nlinarith
    linarith

private lemma two_div_log_lt_two {ν : ℕ} (hν : 3 ≤ ν) : 2 / Real.log (ν : ℝ) < 2 := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlog1 : 1 < Real.log (ν : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (ν : ℝ))
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

private lemma subcritical_midpoint {ν : ℕ} (hν : 3 ≤ ν) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ)) :
    ∃ κ₁ : ℝ, κ < κ₁ ∧ 0 < κ₁ ∧ κ₁ < 2 / Real.log (ν : ℝ) ∧ Real.log (ν : ℝ) < 2 / κ₁ := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlogν_pos : 0 < Real.log (ν : ℝ) := Real.log_pos (by linarith)
  have hthr_pos : 0 < 2 / Real.log (ν : ℝ) := by positivity
  let κ₁ : ℝ := (max 0 κ + 2 / Real.log (ν : ℝ)) / 2
  have hlt_max : max 0 κ < 2 / Real.log (ν : ℝ) := max_lt hthr_pos hκ
  have h1 : κ < κ₁ := by dsimp only [κ₁]; linarith [le_max_right 0 κ]
  have h2 : 0 < κ₁ := by dsimp only [κ₁]; linarith [le_max_left 0 κ]
  have h3 : κ₁ < 2 / Real.log (ν : ℝ) := by dsimp only [κ₁]; linarith
  have h4 : Real.log (ν : ℝ) < 2 / κ₁ := by
    rw [lt_div_iff₀ h2, mul_comm]; exact (lt_div_iff₀ hlogν_pos).mp h3
  exact ⟨κ₁, h1, h2, h3, h4⟩

private lemma tendsto_pow_div_pow_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) atTop (𝓝 0) := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  obtain ⟨κ₁, hκ_lt, hκ₁_pos, _, hlog_lt⟩ := subcritical_midpoint hν hκ
  let c : ℝ := 2 / κ₁ - Real.log (ν : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_zero hc_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 2,
      hlim.eventually (eventually_lt_nhds hκ_lt)] with n _ hMn2 hlt
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    set L : ℝ := Real.log (M n : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2])
    have hL_gt : (n : ℝ) / κ₁ < L := (div_lt_iff₀' hκ₁_pos).mpr ((div_lt_iff₀ hL_pos).mp hlt)
    have hM2_le : (M n : ℝ) ^ 2 ≤ (M n : ℝ) ^ (ν - 1) :=
      pow_le_pow_right₀ (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2]) (by omega)
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
    calc
      (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) ≤ (ν : ℝ) ^ n / (M n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM2_le
      _ = Real.exp ((n : ℝ) * Real.log (ν : ℝ) - 2 * L) := by
        rw [pow_eq_exp_mul_log hν_pos n, pow_eq_exp_mul_log hMn_pos 2, Nat.cast_ofNat,
          ← Real.exp_sub]
      _ ≤ Real.exp (-c * (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [c]
        linarith [show 2 * ((n : ℝ) / κ₁) = (2 / κ₁) * (n : ℝ) by ring]

private lemma exists_b_tendsto_integral_peripheralSetD_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    ∃ b > 1, Tendsto (fun n : ℕ ↦ ∫ x in peripheralSetD ν n (M n) b,
      ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) atTop (𝓝 0) := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  obtain ⟨κ₁, hκ_lt, hκ₁_pos, _, hlog_lt⟩ := subcritical_midpoint hν hκ
  let η : ℝ := (2 / κ₁ - Real.log (ν : ℝ)) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨b, hb, C, hC, htop⟩ := exists_eventually_integral_peripheralSetD_le_top hν hM
    (hκ.trans (two_div_log_lt_two hν)) hlim hη_pos
  refine ⟨b, hb, ?_⟩
  have hmain0 := tendsto_pow_div_pow_zero_of_subcritical hν hM hκ hlim
  have hterm2_0 : Tendsto (fun n : ℕ ↦ Real.exp (-(η / 2) * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_zero (half_pos hη_pos)
  have hupper0 : Tendsto (fun n : ℕ ↦ C * ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) +
      Real.exp (-(η / 2) * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using (hmain0.add hterm2_0).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact setIntegral_nonneg (measurableSet_peripheralSetD ν n (M n) b) fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2, hM.eventually_ge_atTop 2,
      hlim.eventually (eventually_lt_nhds hκ_lt), htop] with n _ hMn2 hlt hle_top
    have hb_pos : 0 < b := by linarith
    have hdecay_pos : 0 < charFunDecayConst b := charFunDecayConst_pos hb_pos
    have hexp_le_one : Real.exp (-charFunDecayConst b *
        (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity))
    have hT2_le : ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
        Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) ≤
          (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) :=
      mul_le_of_le_one_right (by positivity) hexp_le_one
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    set L : ℝ := Real.log (M n : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2])
    have hL_gt : (n : ℝ) / κ₁ < L := (div_lt_iff₀' hκ₁_pos).mpr ((div_lt_iff₀ hL_pos).mp hlt)
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
    have hT1_le : ((ν : ℝ) * Real.exp η) ^ ((n : ℝ) / 2) / (M n : ℝ) ≤
        Real.exp (-(η / 2) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hν_pos.ne' (Real.exp_pos η).ne',
        Real.log_exp, div_eq_mul_inv,
        show ((M n : ℝ))⁻¹ = Real.exp (-L) by rw [Real.exp_neg, Real.exp_log hMn_pos],
        ← Real.exp_add, Real.exp_le_exp]
      dsimp only [η]
      linarith [show (Real.log (ν : ℝ) + (2 / κ₁ - Real.log (ν : ℝ)) / 2) * ((n : ℝ) / 2) =
        (n : ℝ) / κ₁ - ((2 / κ₁ - Real.log (ν : ℝ)) / 4) * (n : ℝ) by ring]
    exact hle_top.trans (mul_le_mul_of_nonneg_left (add_le_add hT2_le hT1_le) hC.le)

/-- Subcritical vanishing on `reducedPeripheralSet`: when `3 ≤ ν`, `M(n) → ∞`, and
`n / log M(n) → κ < 2 / log ν`, the integral over `reducedPeripheralSet ν n (M n)` tends to `0`. -/
theorem tendsto_integral_reducedPeripheralSet_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ ∫ x in reducedPeripheralSet ν n (M n),
      ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) atTop (𝓝 0) := by
  obtain ⟨b, hb, hD0⟩ :=
    exists_b_tendsto_integral_peripheralSetD_zero_of_subcritical hν hM hκ hlim
  refine hD0.congr' ?_
  filter_upwards [eventually_peripheralSetD_eq_reducedPeripheralSet ν (by linarith : 0 < b) hM]
    with n heq
  rw [heq]

/-- Subcritical vanishing on the full `fourierCube ν`: when `3 ≤ ν`, `M(n) → ∞`, and
`n / log M(n) → κ < 2 / log ν`, `∫ x in fourierCube ν, ‖𝔼[perfectCharKernel ν x X]‖ ^ n → 0`. -/
theorem tendsto_integral_fourierCube_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ ∫ x in fourierCube ν,
      ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) atTop (𝓝 0) := by
  obtain ⟨b, hb, hD0⟩ :=
    exists_b_tendsto_integral_peripheralSetD_zero_of_subcritical hν hM hκ hlim
  have hν2 : 2 ≤ ν := by omega
  obtain ⟨M₀, C₀, _, hC₀, hsdiff_le⟩ := exists_integral_sdiff_peripheralSetD_le hν2 hb
  have hsdiff0 : Tendsto (fun n : ℕ ↦ ∫ x in fourierCube ν \ peripheralSetD ν n (M n) b,
      ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ C₀ * ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_div_pow_zero_of_subcritical hν hM hκ hlim).const_mul C₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact setIntegral_nonneg
        ((measurableSet_fourierCube ν).diff (measurableSet_peripheralSetD ν n (M n) b))
        fun _ _ ↦ by positivity
    · filter_upwards [hM.eventually_ge_atTop M₀] with n hMn
      exact hsdiff_le (M n) hMn n
  have hsum := hsdiff0.add hD0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  let Φ : (Fin ν → ℝ) → ℝ := fun x ↦
    ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n
  have hΦ_cont : Continuous Φ := (continuous_integral_perfectCharKernel ν (M n)).norm.pow n
  have hsub := peripheralSetD_subset_fourierCube ν n (M n) b
  have hunion := setIntegral_union (f := Φ)
    (s := fourierCube ν \ peripheralSetD ν n (M n) b) (t := peripheralSetD ν n (M n) b)
    Set.disjoint_sdiff_left (measurableSet_peripheralSetD ν n (M n) b)
    ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set Set.sdiff_subset)
    ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set hsub)
  rw [Set.sdiff_union_of_subset hsub] at hunion
  exact hunion.symm

private lemma tendsto_reducedPeripheralSet_div_of_exp_decay {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {b C δ : ℝ} (hb : 1 < b) (hC : 0 < C) (hδ : 0 < δ)
    {R : ℕ → ℝ}
    (hbound : ∀ᶠ n : ℕ in atTop, ∫ x in peripheralSetD ν n (M n) b,
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
      C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
        Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) + R n))
    (hR : ∀ᶠ n : ℕ in atTop,
      R n ≤ ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) * Real.exp (-δ * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := by linarith
  set p : ℝ := ((ν : ℝ) - 1) / 2
  have hp_pos : 0 < p := by simp only [p]; linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  set c_log : ℝ := charFunDecayConst b / (4 * (ν : ℝ))
  have hc_log_pos : 0 < c_log := div_pos (charFunDecayConst_pos hb_pos) (by positivity)
  have h1 := tendsto_rpow_mul_exp_neg_log_sq_zero hp_pos hc_log_pos
  have h2 := tendsto_rpow_mul_exp_neg_mul_zero hp_pos hδ
  have hup : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ p *
        Real.exp (-c_log * (Real.log ((n : ℝ) / 2)) ^ 2) +
      (n : ℝ) ^ p * Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
    have hint_nn : 0 ≤ ∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n :=
      setIntegral_nonneg (measurableSet_reducedPeripheralSet ν n (M n)) fun _ _ ↦ by positivity
    have hscale_pos : 0 < firstMomentMainScale ν n (M n) := by
      rw [firstMomentMainScale_def]
      have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity
    exact div_nonneg hint_nn hscale_pos.le
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1,
      eventually_peripheralSetD_eq_reducedPeripheralSet ν hb_pos hM, hbound, hR]
      with n hn1 hMn1 heq hbnd hRn
    rw [← heq]
    set mainPow : ℝ := (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmain_pos : 0 < mainPow := by positivity
    have hrpow_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
    have hscale_eq : firstMomentMainScale ν n (M n) = mainPow / (n : ℝ) ^ p := rfl
    have hscale_pos : 0 < firstMomentMainScale ν n (M n) := div_pos hmain_pos hrpow_pos
    have hclog_eq : -charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)) =
        -c_log * (Real.log ((n : ℝ) / 2)) ^ 2 := by simp only [c_log]; ring
    have htot_le : ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * mainPow * (Real.exp (-c_log * (Real.log ((n : ℝ) / 2)) ^ 2) +
          Real.exp (-δ * (n : ℝ))) := by
      rw [hclog_eq] at hbnd
      linarith [mul_le_mul_of_nonneg_left hRn hC.le]
    refine (div_le_div_of_nonneg_right htot_le hscale_pos.le).trans_eq ?_
    rw [hscale_eq]
    have := hmain_pos.ne'; have := hrpow_pos.ne'
    field_simp

private lemma tendsto_reducedPeripheralSet_div_of_bot {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ > 2 * ((ν : ℝ) - 1),
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hratio_pos : 0 < ((ν : ℝ) - 1) / (ν : ℝ) := div_pos (by linarith) (by linarith)
  have hratio_lt : ((ν : ℝ) - 1) / (ν : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set η : ℝ := -Real.log (((ν : ℝ) - 1) / (ν : ℝ)) / 2
  have hη_pos : 0 < η := by simp only [η]; linarith [Real.log_neg hratio_pos hratio_lt]
  obtain ⟨b, hb, C, hC, hbot⟩ := exists_eventually_integral_peripheralSetD_le_bot hν hM hreg hη_pos
  refine tendsto_reducedPeripheralSet_div_of_exp_decay hν hM hb hC (half_pos hη_pos) hbot ?_
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n _ hMn1
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  set N : ℝ := (n : ℝ) / 2
  have hν_pow : (ν : ℝ) ^ n = ((ν : ℝ) ^ 2) ^ N := by
    rw [pow_eq_exp_mul_log hν_pos n, Real.rpow_def_of_pos (pow_pos hν_pos 2), Real.log_pow]
    congr 1; simp only [N]; push_cast; ring
  have hbase_eq : ((ν : ℝ) * ((ν : ℝ) - 1) * Real.exp η) ^ N =
      ((ν : ℝ) ^ 2) ^ N * ((((ν : ℝ) - 1) / (ν : ℝ)) * Real.exp η) ^ N := by
    rw [← Real.mul_rpow (pow_pos hν_pos 2).le (by positivity)]
    congr 1; have := hν_pos.ne'; field_simp
  have hexp_η : ((((ν : ℝ) - 1) / (ν : ℝ)) * Real.exp η) ^ N = Real.exp (-(η / 2) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity),
      Real.log_mul hratio_pos.ne' (Real.exp_pos η).ne', Real.log_exp]
    congr 1; simp only [η, N]; ring
  rw [hbase_eq, hexp_η, ← hν_pow]
  exact le_of_eq (by ring)

private lemma tendsto_reducedPeripheralSet_div_three_of_mid_bound {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ ∈ Set.Icc 2 4)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ))
    (hmid_gen : ∀ {η : ℝ}, 0 < η → ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD 3 n (M n) b,
          ‖∫ t, perfectCharKernel 3 x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((3 : ℕ) : ℝ) ^ n / (M n : ℝ) ^ (3 - 1) *
            Real.exp (-charFunDecayConst b *
              (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * ((3 : ℕ) : ℝ))) +
          (((3 : ℕ) : ℝ) * ((n : ℝ) / 2) * Real.exp η /
            (Real.exp 1 * Real.log (M n : ℝ))) ^ ((n : ℝ) / 2))) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet 3 n (M n),
        ‖∫ t, perfectCharKernel 3 x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale 3 n (M n)) atTop (𝓝 0) := by
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  set τ₀ : ℝ := 2 / κ
  have hτ₀_mem : τ₀ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hκ_pos]; linarith [hκ.2], (div_le_one hκ_pos).mpr hκ.1⟩
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hstrict := three_div_exp_one_lt_nine_mul_exp hτ₀_mem
  set q₀ : ℝ := (3 / Real.exp 1) / (9 * τ₀ * Real.exp (-2 * τ₀))
  have hq₀_pos : 0 < q₀ := div_pos (by positivity) (by positivity)
  have hq₀_lt : q₀ < 1 := (div_lt_one (by positivity)).mpr hstrict
  set η : ℝ := -Real.log q₀ / 2
  have hη_pos : 0 < η := by simp only [η]; linarith [Real.log_neg hq₀_pos hq₀_lt]
  obtain ⟨b, hb, C, hC, hmid⟩ := hmid_gen hη_pos
  refine tendsto_reducedPeripheralSet_div_of_exp_decay (by decide : 3 ≤ 3) hM hb hC
    (by positivity : 0 < η / 4) hmid ?_
  have hτ_lim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) / Real.log (M n : ℝ))) atTop (𝓝 τ₀) :=
    tendsto_const_nhds.div hlim hκ_pos.ne'
  let F : ℝ → ℝ := fun τ ↦ (3 * Real.exp η) / (Real.exp 1 * 9 * τ * Real.exp (-2 * τ))
  have hF_cont : ContinuousAt F τ₀ := by
    refine ContinuousAt.div continuousAt_const ?_ (by positivity)
    exact (continuousAt_const.mul continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  have hF_val : F τ₀ = Real.exp (-η) := by
    have hexp : F τ₀ = q₀ * Real.exp η := by simp only [F, q₀]; field_simp
    rw [hexp, ← Real.exp_log hq₀_pos, ← Real.exp_add]
    congr 1; simp only [η]; ring
  have hlt_lim : F τ₀ < Real.exp (-(η / 2)) := by
    rw [hF_val]; exact Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 2,
    (hF_cont.tendsto.comp hτ_lim).eventually (eventually_le_nhds hlt_lim)] with n hn1 hMn2 hFn
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set L : ℝ := Real.log (M n : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2])
  set N : ℝ := (n : ℝ) / 2
  have hN_pos : 0 < N := by positivity
  set τ : ℝ := L / N
  have hτ_eq : 2 / ((n : ℝ) / L) = τ := by
    simp only [τ, N]; have := hn_pos.ne'; have := hL_pos.ne'; field_simp
  change F (2 / ((n : ℝ) / L)) ≤ Real.exp (-(η / 2)) at hFn
  rw [hτ_eq] at hFn
  have hbase_id : (((3 : ℕ) : ℝ) * N * Real.exp η / (Real.exp 1 * L)) =
      (9 * Real.exp (-2 * τ)) * F τ := by
    push_cast; simp only [F, τ]
    have := hN_pos.ne'; have := hL_pos.ne'
    have := (Real.exp_pos 1).ne'; have := (Real.exp_pos (-2 * (L / N))).ne'
    field_simp
  have hmain_id : ((3 : ℕ) : ℝ) ^ n / (M n : ℝ) ^ (3 - 1) = (9 * Real.exp (-2 * τ)) ^ N := by
    rw [show 3 - 1 = 2 by rfl]
    push_cast
    rw [pow_eq_exp_mul_log (by norm_num : (0 : ℝ) < 3) n,
      pow_eq_exp_mul_log hM_pos 2, Nat.cast_ofNat,
      ← Real.exp_sub, Real.rpow_def_of_pos (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    congr 1; simp only [τ, N]; push_cast; have := hN_pos.ne'; field_simp; ring
  change (((3 : ℕ) : ℝ) * N * Real.exp η / (Real.exp 1 * L)) ^ N ≤
    (((3 : ℕ) : ℝ) ^ n / (M n : ℝ) ^ (3 - 1)) * Real.exp (-(η / 4) * (n : ℝ))
  rw [hbase_id, Real.mul_rpow (by positivity) (by positivity), hmain_id]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (F τ) ^ N ≤ (Real.exp (-(η / 2))) ^ N :=
      Real.rpow_le_rpow (by simp only [F]; positivity) hFn hN_pos.le
    _ = Real.exp (-(η / 4) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; simp only [N]; ring

private lemma tendsto_reducedPeripheralSet_div_ge_four_of_mid_bound {ν : ℕ} (hν : 4 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ_gt : 2 / criticalEta ν < κ) (hκ_le : κ ≤ 2 * ((ν : ℝ) - 1))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ))
    (hmid_gen : ∀ {η : ℝ}, 0 < η → ∃ b > 1, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x in peripheralSetD ν n (M n) b,
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n ≤
        C * (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
            Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) +
          ((ν : ℝ) * ((n : ℝ) / 2) * Real.exp η / (Real.exp 1 * Real.log (M n : ℝ))) ^
            ((n : ℝ) / 2))) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  have hcrit_pos : 0 < criticalEta ν := criticalEta_pos hν
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ_gt
  set η₀ : ℝ := 2 / κ
  have hη₀_pos : 0 < η₀ := by positivity
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hlo : ((ν : ℝ) - 1)⁻¹ ≤ η₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hsub_pos hκ_pos]; linarith
  have hhi : η₀ < criticalEta ν := by
    rw [div_lt_iff₀ hκ_pos]; linarith [(div_lt_iff₀ hcrit_pos).mp hκ_gt]
  have hf_lt : thresholdRateFn ν η₀ < 1 := thresholdRateFn_lt_one_of_lt_criticalEta hν hlo hhi
  have hf_pos : 0 < thresholdRateFn ν η₀ := by rw [thresholdRateFn_def]; positivity
  set η : ℝ := -Real.log (thresholdRateFn ν η₀) / 2
  have hη_pos : 0 < η := by simp only [η]; linarith [Real.log_neg hf_pos hf_lt]
  obtain ⟨b, hb, C, hC, hmid⟩ := hmid_gen hη_pos
  have hν3 : 3 ≤ ν := by omega
  refine tendsto_reducedPeripheralSet_div_of_exp_decay hν3 hM hb hC
    (by positivity : 0 < η / 4) hmid ?_
  have hη_lim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) / Real.log (M n : ℝ))) atTop (𝓝 η₀) :=
    tendsto_const_nhds.div hlim hκ_pos.ne'
  let G : ℝ → ℝ := fun u ↦ thresholdRateFn ν u * Real.exp η
  have hG_cont : ContinuousAt G η₀ := by
    refine ContinuousAt.mul ?_ continuousAt_const
    rw [show thresholdRateFn ν = fun u ↦ Real.exp (((ν : ℝ) - 1) * u) /
        ((ν : ℝ) * Real.exp 1 * u) by funext u; exact thresholdRateFn_def ν u]
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.mul continuousAt_id) (by positivity)
  have hG_val : G η₀ = Real.exp (-η) := by
    simp only [G]; rw [← Real.exp_log hf_pos, ← Real.exp_add]; congr 1; simp only [η]; ring
  have hlt_lim : G η₀ < Real.exp (-(η / 2)) := by
    rw [hG_val]; exact Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 2,
    (hG_cont.tendsto.comp hη_lim).eventually (eventually_le_nhds hlt_lim)] with n hn1 hMn2 hGn
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  set L : ℝ := Real.log (M n : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2])
  set N : ℝ := (n : ℝ) / 2
  have hN_pos : 0 < N := by positivity
  set u : ℝ := L / N
  have hu_pos : 0 < u := by positivity
  have hu_eq : 2 / ((n : ℝ) / L) = u := by
    simp only [u, N]; have := hn_pos.ne'; have := hL_pos.ne'; field_simp
  change G (2 / ((n : ℝ) / L)) ≤ Real.exp (-(η / 2)) at hGn
  rw [hu_eq] at hGn
  have hbase_pos : 0 < (ν : ℝ) ^ 2 * Real.exp (-(((ν : ℝ) - 1) * u)) :=
    mul_pos (pow_pos hν_pos 2) (Real.exp_pos _)
  have hGu_pos : 0 < G u := by simp only [G, thresholdRateFn_def]; positivity
  have hbase_id : (ν : ℝ) * N * Real.exp η / (Real.exp 1 * L) =
      ((ν : ℝ) ^ 2 * Real.exp (-(((ν : ℝ) - 1) * u))) * G u := by
    simp only [G, thresholdRateFn_def, u]; rw [Real.exp_neg]
    have := hN_pos.ne'; have := hL_pos.ne'; have := hν_pos.ne'
    have := (Real.exp_pos 1).ne'; have := (Real.exp_pos (((ν : ℝ) - 1) * (L / N))).ne'
    field_simp
  have hmain_id : (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) =
      ((ν : ℝ) ^ 2 * Real.exp (-(((ν : ℝ) - 1) * u))) ^ N := by
    rw [pow_eq_exp_mul_log hν_pos n, pow_eq_exp_mul_log hM_pos (ν - 1),
      Nat.cast_sub (by omega : 1 ≤ ν), Nat.cast_one,
      ← Real.exp_sub, Real.rpow_def_of_pos hbase_pos,
      Real.log_mul (pow_pos hν_pos 2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    congr 1; simp only [u, N]; push_cast; have := hN_pos.ne'; field_simp; ring
  change ((ν : ℝ) * N * Real.exp η / (Real.exp 1 * L)) ^ N ≤
    ((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) * Real.exp (-(η / 4) * (n : ℝ))
  rw [hbase_id, Real.mul_rpow hbase_pos.le hGu_pos.le, hmain_id]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hbase_pos.le N)
  calc
    (G u) ^ N ≤ (Real.exp (-(η / 2))) ^ N := Real.rpow_le_rpow hGu_pos.le hGn hN_pos.le
    _ = Real.exp (-(η / 4) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; simp only [N]; ring

/-- Supercritical peripheral negligibility for `ν = 3` across `(2 / log 3, ∞) \ {2, 4}`, routed
explicitly through the top, middle, and bottom peripheral bounds and
`three_div_exp_one_lt_nine_mul_exp`. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_three {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ : κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet 3 n (M n),
        ‖∫ t, perfectCharKernel 3 x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale 3 n (M n)) atTop (𝓝 0) := by
  have hκ_gt : 2 / Real.log 3 < κ := hκ.1
  have hκ_ne2 : κ ≠ 2 := fun h ↦ hκ.2 (by simp [h])
  have hκ_ne4 : κ ≠ 4 := fun h ↦ hκ.2 (by simp [h])
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ_gt
  rcases lt_or_gt_of_ne hκ_ne2 with hlt2 | hgt2
  · let δ : ℝ := (Real.log 3 - 2 / κ) / 3
    have hδ_pos : 0 < δ := by
      have h1 : 2 / κ < Real.log 3 := by
        rw [div_lt_iff₀ hκ_pos, mul_comm]; exact (div_lt_iff₀ hlog3_pos).mp hκ_gt
      dsimp only [δ]; linarith
    obtain ⟨b, hb, C, hC, htop⟩ :=
      exists_eventually_integral_peripheralSetD_le_top (by decide : 3 ≤ 3) hM hlt2 hlim hδ_pos
    refine tendsto_reducedPeripheralSet_div_of_exp_decay (by decide) hM hb hC
      (half_pos hδ_pos) htop ?_
    have hκ' : 2 / (2 / κ + δ) < κ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : κ * (2 / κ) = 2 := by have := hκ_pos.ne'; field_simp
      nlinarith
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 2,
      hlim.eventually (eventually_gt_nhds hκ')] with n _ hMn2 hgt
    have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    set L : ℝ := Real.log (M n : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2])
    have hL_lt : L < (2 / κ + δ) * ((n : ℝ) / 2) := by
      have h1 : 2 * L / (2 / κ + δ) < (n : ℝ) := by
        simpa [div_mul_eq_mul_div] using (lt_div_iff₀ hL_pos).mp hgt
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 / κ + δ)).mp h1
      linarith
    change (((3 : ℕ) : ℝ) * Real.exp δ) ^ ((n : ℝ) / 2) / (M n : ℝ) ≤
      (((3 : ℕ) : ℝ) ^ n / (M n : ℝ) ^ (3 - 1)) * Real.exp (-(δ / 2) * (n : ℝ))
    rw [show 3 - 1 = 2 by rfl]
    push_cast
    rw [Real.rpow_def_of_pos (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos δ).ne', Real.log_exp, div_eq_mul_inv,
      show ((M n : ℝ))⁻¹ = Real.exp (-L) by rw [Real.exp_neg, Real.exp_log hM_pos],
      pow_eq_exp_mul_log (by norm_num : (0 : ℝ) < 3) n,
      pow_eq_exp_mul_log hM_pos 2, Nat.cast_ofNat, ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    dsimp only [δ] at hL_lt ⊢
    linarith
  · rcases lt_or_gt_of_ne hκ_ne4 with hlt4 | hgt4
    · exact tendsto_reducedPeripheralSet_div_three_of_mid_bound hM ⟨hgt2.le, hlt4.le⟩ hlim
        fun hη ↦ exists_eventually_integral_peripheralSetD_le_mid (by decide : 3 ≤ 3) hM
          ⟨hgt2, by norm_num; exact hlt4⟩ hlim hη
    · exact tendsto_reducedPeripheralSet_div_of_bot (by decide : 3 ≤ 3) hM
        (Or.inl ⟨κ, by norm_num; exact hgt4, hlim⟩)

/-- Supercritical peripheral negligibility for `4 ≤ ν` across `(2 / criticalEta ν, ∞) \ {2(ν - 1)}`,
routed explicitly through the middle and bottom peripheral bounds and
`thresholdRateFn_lt_one_of_lt_criticalEta`. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_ge_four {ν : ℕ} (hν : 4 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ : κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  have hκ_gt : 2 / criticalEta ν < κ := hκ.1
  have hκ_ne : κ ≠ 2 * ((ν : ℝ) - 1) := fun h ↦ hκ.2 (Set.mem_singleton_iff.mpr h)
  rcases lt_or_gt_of_ne hκ_ne with hlt | hgt
  · have h2_lt_κ : 2 < κ := by
      have h1 := one_lt_sub_one_div_two_log hν
      have hlog_pos : 0 < Real.log (ν : ℝ) :=
        Real.log_pos (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν])
      have h2 : 2 < ((ν : ℝ) - 1) / Real.log (ν : ℝ) := by
        rw [lt_div_iff₀ hlog_pos]
        linarith [(one_lt_div (by positivity)).mp h1]
      exact lt_trans h2 (lt_trans (sub_one_div_log_lt_two_div_criticalEta hν) hκ_gt)
    have hν3 : 3 ≤ ν := by omega
    exact tendsto_reducedPeripheralSet_div_ge_four_of_mid_bound hν hM hκ_gt hlt.le hlim
      fun hη ↦ exists_eventually_integral_peripheralSetD_le_mid hν3 hM ⟨h2_lt_κ, hlt⟩ hlim hη
  · have hν3 : 3 ≤ ν := by omega
    exact tendsto_reducedPeripheralSet_div_of_bot hν3 hM (Or.inl ⟨κ, hgt, hlim⟩)

/-- Supercritical peripheral negligibility when `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n) → ∞`. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_atTop {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) :=
  tendsto_reducedPeripheralSet_div_of_bot hν hM (Or.inr hlim)

/-- Combined supercritical peripheral negligibility across all three non-boundary cases:
(a) `ν = 3` and `κ ∈ (2 / log 3, ∞) \ {2, 4}`,
(b) `4 ≤ ν` and `κ ∈ (2 / criticalEta ν, ∞) \ {2(ν - 1)}`, and
(c) `3 ≤ ν` and `n / log M(n) → ∞`. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ),
        4 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  rcases hreg with ⟨κ, hκ, rfl, hlim⟩ | ⟨κ, hκ, hν4, hlim⟩ | ⟨hν3, hlim⟩
  · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_three hM hκ hlim
  · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_ge_four hν4 hM hκ hlim
  · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_atTop hν3 hM hlim

/-- Unrestricted supercritical peripheral negligibility, extending vanishing relative to
`firstMomentMainScale` across the transition boundary values `κ ∈ {2, 4}` (`ν = 3`) and
`κ = 2(ν - 1)` (`4 ≤ ν`) as well. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_unrestricted {ν : ℕ}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet ν n (M n),
        ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
      firstMomentMainScale ν n (M n)) atTop (𝓝 0) := by
  rcases hreg with ⟨κ, (⟨rfl, hκ⟩ | ⟨hν4, hκ⟩), hlim⟩ | ⟨hν3, hlim⟩
  · by_cases hmem : κ ∈ ({2, 4} : Set ℝ)
    · have hIcc : κ ∈ Set.Icc 2 4 := by
        rcases hmem with rfl | h4
        · constructor <;> norm_num
        · rw [Set.mem_singleton_iff] at h4; subst h4; constructor <;> norm_num
      have hκ_pos : 0 < κ := by linarith [hIcc.1]
      exact tendsto_reducedPeripheralSet_div_three_of_mid_bound hM hIcc hlim
        fun hη ↦ exists_eventually_integral_peripheralSetD_le_concave (by decide : 3 ≤ 3) hM
          hκ_pos hlim hη
    · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_three hM ⟨hκ, hmem⟩ hlim
  · by_cases hmem : κ ∈ ({2 * ((ν : ℝ) - 1)} : Set ℝ)
    · rw [Set.mem_singleton_iff] at hmem; subst hmem
      have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν4]
      have hκ_pos : 0 < 2 * ((ν : ℝ) - 1) := by positivity
      have hν3 : 3 ≤ ν := by omega
      exact tendsto_reducedPeripheralSet_div_ge_four_of_mid_bound hν4 hM hκ le_rfl hlim
        fun hη ↦ exists_eventually_integral_peripheralSetD_le_concave hν3 hM hκ_pos hlim hη
    · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_ge_four hν4 hM
        ⟨hκ, hmem⟩ hlim
  · exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_atTop hν3 hM hlim

/-! ### Concrete intended-domain sequence witnesses -/

/-- Concrete intended-domain witness for subcritical vanishing (`ν = 3`): along `expScaleSeq 1`,
`∫ x in fourierCube 3, ‖𝔼[perfectCharKernel 3 x X]‖ ^ n → 0` as `n → ∞`. -/
theorem tendsto_integral_fourierCube_zero_expScaleSeq_three :
    Tendsto (fun n : ℕ ↦ ∫ x in fourierCube 3,
      ‖∫ t, perfectCharKernel 3 x t ∂uniformIccMeasure (expScaleSeq 1 n)‖ ^ n)
      atTop (𝓝 0) := by
  have he2 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have h3_lt : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith
  have hlog3_lt : Real.log (3 : ℝ) < 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h3_lt
  have h1_lt : (1 : ℝ) < 2 / Real.log (3 : ℝ) :=
    (one_lt_div (Real.log_pos (by norm_num))).mpr hlog3_lt
  exact tendsto_integral_fourierCube_zero_of_subcritical (by decide : 3 ≤ 3)
    (tendsto_expScaleSeq_atTop one_pos) h1_lt (by simpa using tendsto_div_log_expScaleSeq one_pos)

/-- Concrete intended-domain witness for supercritical peripheral negligibility (`ν = 4`): along
`expScaleSeq (1 / 8)`, the reduced peripheral integral divided by `firstMomentMainScale` tends to
`0` as `n → ∞`. -/
theorem tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_expScaleSeq_four :
    Tendsto (fun n : ℕ ↦
      (∫ x in reducedPeripheralSet 4 n (expScaleSeq (1 / 8) n),
        ‖∫ t, perfectCharKernel 4 x t ∂uniformIccMeasure (expScaleSeq (1 / 8) n)‖ ^ n) /
      firstMomentMainScale 4 n (expScaleSeq (1 / 8) n)) atTop (𝓝 0) := by
  have hα : (0 : ℝ) < 1 / 8 := by norm_num
  have hlt6 := two_div_criticalEta_lt_two_mul_sub_one (by decide : 4 ≤ 4)
  have hκ_gt : 2 / criticalEta 4 < 8 := by linarith
  have hκ_ne : (8 : ℝ) ∉ ({2 * ((4 : ℝ) - 1)} : Set ℝ) := by norm_num
  exact tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_ge_four (by decide : 4 ≤ 4)
    (tendsto_expScaleSeq_atTop hα) ⟨hκ_gt, hκ_ne⟩
    (by simpa using tendsto_div_log_expScaleSeq hα)

end Papers.arxiv_2210_00656
