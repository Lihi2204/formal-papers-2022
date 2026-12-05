module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.JumpCoupling
public import Papers.arxiv_2210_10427.SampledEnvironment

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2210_10427.DiscreteAntisymmetry
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Continuous-Time ε-Random Walk: Weak LLN Equivalence and Speed Antisymmetry

This module completes the continuous-time proof of Theorem 1 of `arxiv-2210.10427`
(Section 4, Lemma 3(3), Theorem 1 in continuous time, and the
non-vanishing speed equivalence at L102): the equivalence of weak laws of large numbers between the
continuous-time walk and the sampled discrete-time walk on `\sigma_n = \eta_{T_n}`, together with
continuous-time speed antisymmetry `v(-ε) = -v(ε)`.

## Main declarations

- `Papers.«arxiv-2210.10427».tendstoInMeasure_contWalk_iff_contJumpWalk`,
  `Papers.«arxiv-2210.10427».tendstoInMeasure_contWalk_iff_discreteWalk`: weak LLN equivalence
  (Lemma 3(3)).
- `Papers.«arxiv-2210.10427».continuous_antisymmetry`,
  `Papers.«arxiv-2210.10427».continuous_speed_ne_zero_iff`: continuous-time speed antisymmetry
  `v(-ε) = -v(ε)` (Theorem 1) and non-vanishing speed equivalence.

## Source correspondence

- `antisymmetry.tex`:
  - Lemma 3(3) (L249, L259): `tendstoInMeasure_contWalk_iff_contJumpWalk`,
    `tendstoInMeasure_contWalk_iff_discreteWalk`.
  - Theorem 1 continuous setting (L90–L102, L266–L270): `continuous_antisymmetry`,
    `continuous_speed_ne_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Weak LLN equivalence and continuous-time antisymmetry (Theorem 1) -/

section ContinuousMainTheorem

private lemma abs_contWalkAtJump_sub_le {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (ω : Ω) :
    ∀ m n : ℕ, |(contWalkAtJump ε η U M x m ω : ℝ) - (contWalkAtJump ε η U M x n ω : ℝ)| ≤
      |(m : ℝ) - (n : ℝ)| := by
  have hstep (k : ℕ) :
      |(contWalkAtJump ε η U M x (k + 1) ω : ℝ) - (contWalkAtJump ε η U M x k ω : ℝ)| ≤ 1 := by
    rw [contWalkAtJump_succ]
    rcases discreteDir_mem_pair ε (η (poissonOccTime M k ω) ω (contWalkAtJump ε η U M x k ω))
        (U k ω) with h | h <;> simp [h]
  have hle (a b : ℕ) (hab : a ≤ b) :
      |(contWalkAtJump ε η U M x b ω : ℝ) - (contWalkAtJump ε η U M x a ω : ℝ)| ≤
        (b - a : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : |(contWalkAtJump ε η U M x (a + (d + 1)) ω : ℝ) -
            (contWalkAtJump ε η U M x a ω : ℝ)| ≤
          |(contWalkAtJump ε η U M x (a + d + 1) ω : ℝ) -
            (contWalkAtJump ε η U M x (a + d) ω : ℝ)| +
          |(contWalkAtJump ε η U M x (a + d) ω : ℝ) -
            (contWalkAtJump ε η U M x a ω : ℝ)| := by
        simpa [add_assoc, sub_eq_add_neg] using
          abs_sub_le (contWalkAtJump ε η U M x (a + d + 1) ω : ℝ)
            (contWalkAtJump ε η U M x (a + d) ω : ℝ) (contWalkAtJump ε η U M x a ω : ℝ)
      push_cast at ih ⊢
      linarith [hstep (a + d), ih]
  intro m n
  rcases le_total m n with hmn | hnm
  · rw [abs_sub_comm, abs_sub_comm (m : ℝ) (n : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
    exact hle m n hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
    exact hle n m hnm

private lemma tendstoInMeasure_of_sub_tendstoInMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {c : ℝ}
    (hg : TendstoInMeasure P g l (fun _ ↦ c))
    (hdiff : TendstoInMeasure P (fun i ω ↦ f i ω - g i ω) l (fun _ ↦ 0)) :
    TendstoInMeasure P f l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist] at hg hdiff ⊢
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hadd : Tendsto (fun i ↦
      P {ω | δ / 2 ≤ dist (g i ω) c} + P {ω | δ / 2 ≤ dist (f i ω - g i ω) 0}) l (𝓝 0) := by
    simpa only [add_zero] using (hg (δ / 2) hδ2).add (hdiff (δ / 2) hδ2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ ↦ bot_le) (fun i ↦ ?_)
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [Set.mem_union]
  by_contra! hnot
  have h0 : δ ≤ dist (f i ω) c := hω
  have h1 : dist (g i ω) c < δ / 2 := lt_of_not_ge hnot.1
  have h2 : dist (f i ω - g i ω) 0 < δ / 2 := lt_of_not_ge hnot.2
  rw [Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq] at h0 h1
  have htri : |f i ω - c| ≤ |f i ω - g i ω| + |g i ω - c| := by
    simpa [sub_eq_add_neg] using abs_add_le (f i ω - g i ω) (g i ω - c)
  linarith

private lemma tendstoInMeasure_of_ae_abs_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {f g : ι → Ω → ℝ}
    (hbound : ∀ᶠ i in l, ∀ᵐ ω ∂P, |f i ω| ≤ g i ω)
    (hg : TendstoInMeasure P g l (fun _ ↦ 0)) :
    TendstoInMeasure P f l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro δ hδ
  have hg' := hg δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hbound] with i hi
  refine measure_mono_ae ?_
  filter_upwards [hi] with ω hω
  change δ ≤ dist (f i ω) 0 → δ ≤ dist (g i ω) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  intro hδf
  have hg_nn : 0 ≤ g i ω := (abs_nonneg _).trans hω
  rw [abs_of_nonneg hg_nn]
  exact hδf.trans hω

private lemma abs_sub_nat_div_eq (a : ℝ) {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) :
    |a - (n : ℝ)| / (n : ℝ) = |a / (n : ℝ) - 1| := by
  have hdiv : (a - (n : ℝ)) / (n : ℝ) = a / (n : ℝ) - 1 := by
    rw [sub_div, div_self hn.ne']
  rw [← hdiv, abs_div, abs_of_pos hn]

private lemma tendstoInMeasure_contWalk_sub_contWalkAtJump_nat_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ)
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume) (x : ℤ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦
        ((contWalk ε η U M x (n : ℝ≥0) ω : ℝ) - (contWalkAtJump ε η U M x n ω : ℝ)) / (n : ℝ))
      atTop (fun _ ↦ 0) := by
  have := hM.isProbabilityMeasure
  let Δ : ℕ → Ω → ℝ≥0 := fun k ω ↦ (M ω).interarrivalTime k
  have hΔ_meas : ∀ k, Measurable (Δ k) := fun k ↦
    (Measure.measurable_interarrivalTime k).comp hM.measurable
  let g : ℕ → Ω → ℝ := fun n ω ↦ |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) / (n : ℝ) - 1|
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦
    (continuous_abs.measurable.comp
      ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_renewalCountNat hΔ_meas (n : ℝ≥0))).div_const _).sub
        measurable_const)).aestronglyMeasurable
  have hM1 : IsPoissonRandomMeasure P M (ENNReal.ofReal 1 • nnvolume) := by simpa using hM
  have hind := hM1.iIndepFun_interarrivalTime zero_lt_one
  have hlaw : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure (1 : ℝ≥0)) P :=
    fun n ↦ by simpa using hM1.hasLaw_coe_interarrivalTime zero_lt_one n
  have hrate : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat Δ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    simpa only [NNReal.coe_one] using
      ae_tendsto_renewalCountNat_div_of_expMeasure (T := Δ) (fun _ _ hij ↦ hind.indepFun hij) hlaw
  have hg_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 0) := by
    filter_upwards [hrate] with ω hω
    have hnat : Tendsto (fun n : ℕ ↦ (renewalCountNat Δ (n : ℝ≥0) ω : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, NNReal.coe_natCast] using
        hω.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ≥0) atTop atTop)
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [g, sub_self, abs_zero] using (hnat.sub h1).abs
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      |((contWalk ε η U M x (n : ℝ≥0) ω : ℝ) -
        (contWalkAtJump ε η U M x n ω : ℝ)) / (n : ℝ)| ≤ g n ω := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, _, hcnt⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [contWalk_def, hcnt (n : ℝ≥0), abs_div, abs_of_pos hn_pos]
    have hdiff : |(contWalkAtJump ε η U M x (renewalCountNat Δ (n : ℝ≥0) ω) ω : ℝ) -
        (contWalkAtJump ε η U M x n ω : ℝ)| ≤
        |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ)| :=
      abs_contWalkAtJump_sub_le ε η U M x ω _ n
    calc
      |(contWalkAtJump ε η U M x (renewalCountNat Δ (n : ℝ≥0) ω) ω : ℝ) -
          (contWalkAtJump ε η U M x n ω : ℝ)| / (n : ℝ)
          ≤ |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ)| / (n : ℝ) :=
        div_le_div_of_nonneg_right hdiff hn_pos.le
      _ = g n ω := abs_sub_nat_div_eq _ hn_pos
  exact tendstoInMeasure_of_ae_abs_le hbound (tendstoInMeasure_of_tendsto_ae hg_meas hg_ae)

private lemma tendstoInMeasure_contWalk_sub_floor_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ)
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume) (x : ℤ) :
    TendstoInMeasure P
      (fun (t : ℝ≥0) ω ↦
        ((contWalk ε η U M x t ω : ℝ) - (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ)) / (t : ℝ))
      atTop (fun _ ↦ 0) := by
  have := hM.isProbabilityMeasure
  let Δ : ℕ → Ω → ℝ≥0 := fun k ω ↦ (M ω).interarrivalTime k
  have hΔ_meas : ∀ k, Measurable (Δ k) := fun k ↦
    (Measure.measurable_interarrivalTime k).comp hM.measurable
  let errCont : ℕ → Ω → ℝ := fun n ω ↦
    |(renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) / (n : ℝ) - 1| +
      |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) / (n : ℝ) - 1|
  have herr_meas : ∀ n, AEStronglyMeasurable (errCont n) P := fun n ↦ by
    have hm₁ : Measurable fun ω ↦
        |(renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) / (n : ℝ) - 1| :=
      continuous_abs.measurable.comp
        ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          (measurable_renewalCountNat hΔ_meas ((n + 1 : ℕ) : ℝ≥0))).div_const _).sub
          measurable_const)
    have hm₀ : Measurable fun ω ↦ |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) / (n : ℝ) - 1| :=
      continuous_abs.measurable.comp
        ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          (measurable_renewalCountNat hΔ_meas (n : ℝ≥0))).div_const _).sub
          measurable_const)
    exact (hm₁.add hm₀).aestronglyMeasurable
  have hM1 : IsPoissonRandomMeasure P M (ENNReal.ofReal 1 • nnvolume) := by simpa using hM
  have hind := hM1.iIndepFun_interarrivalTime zero_lt_one
  have hlaw : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure (1 : ℝ≥0)) P :=
    fun n ↦ by simpa using hM1.hasLaw_coe_interarrivalTime zero_lt_one n
  have hrate : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat Δ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    simpa only [NNReal.coe_one] using
      ae_tendsto_renewalCountNat_div_of_expMeasure (T := Δ) (fun _ _ hij ↦ hind.indepFun hij) hlaw
  have herr_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ errCont n ω) atTop (𝓝 0) := by
    filter_upwards [hrate] with ω hω
    have hnat : Tendsto (fun n : ℕ ↦ (renewalCountNat Δ (n : ℝ≥0) ω : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, NNReal.coe_natCast] using
        hω.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ≥0) atTop atTop)
    have hsucc : Tendsto (fun n : ℕ ↦
        (renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
      hnat.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using h1.add (h1.div_atTop tendsto_natCast_atTop_atTop)
    have hdiv_succ : Tendsto (fun n : ℕ ↦
        (renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hmul : Tendsto (fun n : ℕ ↦
          ((renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ((1 : ℝ) + 1 / (n : ℝ))) atTop (𝓝 (1 * 1)) := hsucc.mul hinv
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1div : (1 : ℝ) + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        push_cast
        field_simp [hn_pos.ne']
      rw [h1div, div_mul_div_cancel₀ (by positivity)]
    have h0 := (hdiv_succ.sub h1).abs
    have h1' := (hnat.sub h1).abs
    simpa only [errCont, sub_self, abs_zero, add_zero] using h0.add h1'
  have hfloor_top : Tendsto (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b : ℝ≥0), fun t ht ↦ Nat.le_floor (NNReal.coe_le_coe.mpr ht)⟩
  have hg_inm : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ errCont ⌊(t : ℝ)⌋₊ ω) atTop (fun _ ↦ 0) :=
    (tendstoInMeasure_of_tendsto_ae herr_meas herr_ae).comp hfloor_top
  have hbound : ∀ᶠ (t : ℝ≥0) in atTop, ∀ᵐ ω ∂P,
      |((contWalk ε η U M x t ω : ℝ) - (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ)) / (t : ℝ)| ≤
        errCont ⌊(t : ℝ)⌋₊ ω := by
    refine eventually_ge_atTop (1 : ℝ≥0) |>.mono fun t ht ↦ ?_
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, _, hcnt⟩
    let n := ⌊(t : ℝ)⌋₊
    have hn_ge : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (NNReal.coe_le_coe.mpr ht)
    have hnt_le : (n : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
    have ht_lt : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have hn_le_t : (n : ℝ≥0) ≤ t := NNReal.coe_le_coe.mp hnt_le
    have ht_le_succ : t ≤ ((n + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact ht_lt.le
    have hk_low : (renewalCountNat Δ (n : ℝ≥0) ω : ℝ) ≤ (renewalCountNat Δ t ω : ℝ) :=
      Nat.cast_le.mpr (monotone_renewalCountNat Δ ω hn_le_t)
    have hk_high : (renewalCountNat Δ t ω : ℝ) ≤
        (renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) :=
      Nat.cast_le.mpr (monotone_renewalCountNat Δ ω ht_le_succ)
    have hk_bound : |(renewalCountNat Δ t ω : ℝ) - (n : ℝ)| ≤
        |(renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) - (n : ℝ)| +
          |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ)| := by
      have h1 : (renewalCountNat Δ t ω : ℝ) - (n : ℝ) ≤
          |(renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) - (n : ℝ)| := by
        linarith [le_abs_self ((renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) - (n : ℝ))]
      have h2 : -((renewalCountNat Δ t ω : ℝ) - (n : ℝ)) ≤
          |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ)| := by
        linarith [neg_le_abs ((renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ))]
      exact abs_le.mpr ⟨by linarith [abs_nonneg ((renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) -
        (n : ℝ))], by linarith [abs_nonneg ((renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ))]⟩
    rw [contWalk_def, hcnt t, abs_div, abs_of_pos ht_pos]
    have hdiff := abs_contWalkAtJump_sub_le ε η U M x ω (renewalCountNat Δ t ω) n
    calc
      |(contWalkAtJump ε η U M x (renewalCountNat Δ t ω) ω : ℝ) -
          (contWalkAtJump ε η U M x n ω : ℝ)| / (t : ℝ)
          ≤ |(renewalCountNat Δ t ω : ℝ) - (n : ℝ)| / (t : ℝ) :=
        div_le_div_of_nonneg_right hdiff ht_pos.le
      _ ≤ (|(renewalCountNat Δ ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) - (n : ℝ)| +
          |(renewalCountNat Δ (n : ℝ≥0) ω : ℝ) - (n : ℝ)|) / (n : ℝ) := by
        refine le_trans (div_le_div_of_nonneg_right hk_bound ht_pos.le)
          (div_le_div_of_nonneg_left (by positivity) hn_pos hnt_le)
      _ = errCont n ω := by
        rw [add_div, abs_sub_nat_div_eq _ hn_pos, abs_sub_nat_div_eq _ hn_pos]
  exact tendstoInMeasure_of_ae_abs_le hbound hg_inm

private lemma tendstoInMeasure_floor_scale_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) :
    TendstoInMeasure P
      (fun (t : ℝ≥0) ω ↦
        (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (t : ℝ) -
          (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (⌊(t : ℝ)⌋₊ : ℝ))
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  let B : ℝ≥0 := max 1 (((|(x : ℝ)| + 1) / δ + 1).toNNReal)
  refine tendsto_const_nhds.congr' ?_
  refine (eventually_ge_atTop B).mono fun t ht ↦ ?_
  have ht1 : (1 : ℝ) ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr (le_trans (le_max_left _ _) ht)
  have htB : (|(x : ℝ)| + 1) / δ < (t : ℝ) := by
    have hle : (((|(x : ℝ)| + 1) / δ + 1).toNNReal : ℝ) ≤ (t : ℝ) :=
      NNReal.coe_le_coe.mpr (le_trans (le_max_right _ _) ht)
    have hpos : 0 ≤ (|(x : ℝ)| + 1) / δ + 1 := by positivity
    rw [Real.coe_toNNReal _ hpos] at hle
    linarith
  have hempty : {ω | δ ≤ dist ((contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (t : ℝ) -
      (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (⌊(t : ℝ)⌋₊ : ℝ)) 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq,
      sub_zero]
    let n := ⌊(t : ℝ)⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have hnt_le : (n : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
    have ht_lt : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have hjump_bd : |(contWalkAtJump ε η U M x n ω : ℝ)| ≤ |(x : ℝ)| + (n : ℝ) := by
      have h0 := abs_contWalkAtJump_sub_le ε η U M x ω n 0
      rw [contWalkAtJump_zero, Nat.cast_zero, sub_zero, abs_of_nonneg hn_pos.le] at h0
      have htri := abs_sub_abs_le_abs_sub (contWalkAtJump ε η U M x n ω : ℝ) (x : ℝ)
      linarith
    have hdiv_eq :
        |(contWalkAtJump ε η U M x n ω : ℝ) / (t : ℝ) -
          (contWalkAtJump ε η U M x n ω : ℝ) / (n : ℝ)| =
        |(contWalkAtJump ε η U M x n ω : ℝ)| * ((t : ℝ) - (n : ℝ)) / ((t : ℝ) * (n : ℝ)) := by
      rw [div_sub_div _ _ ht_pos.ne' hn_pos.ne', abs_div, abs_of_pos (mul_pos ht_pos hn_pos),
        show (contWalkAtJump ε η U M x n ω : ℝ) * (n : ℝ) -
            (t : ℝ) * (contWalkAtJump ε η U M x n ω : ℝ) =
          -((contWalkAtJump ε η U M x n ω : ℝ) * ((t : ℝ) - (n : ℝ))) by ring,
        abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hnt_le)]
    have hbound1 :
        |(contWalkAtJump ε η U M x n ω : ℝ)| * ((t : ℝ) - (n : ℝ)) ≤
          (|(x : ℝ)| + 1) * (n : ℝ) := by
      have hm : |(contWalkAtJump ε η U M x n ω : ℝ)| * ((t : ℝ) - (n : ℝ)) ≤
          (|(x : ℝ)| + (n : ℝ)) * 1 :=
        mul_le_mul hjump_bd (by linarith) (sub_nonneg.mpr hnt_le) (by positivity)
      have hx_le : |(x : ℝ)| + (n : ℝ) ≤ (|(x : ℝ)| + 1) * (n : ℝ) := by
        nlinarith [abs_nonneg (x : ℝ)]
      linarith
    have hlt_δ : (|(x : ℝ)| + 1) / (t : ℝ) < δ := (div_lt_iff₀ ht_pos).mpr
      (by rwa [div_lt_iff₀ hδ, mul_comm] at htB)
    calc
      |(contWalkAtJump ε η U M x n ω : ℝ) / (t : ℝ) -
          (contWalkAtJump ε η U M x n ω : ℝ) / (n : ℝ)|
          ≤ ((|(x : ℝ)| + 1) * (n : ℝ)) / ((t : ℝ) * (n : ℝ)) := by
        rw [hdiv_eq]
        exact div_le_div_of_nonneg_right hbound1 (mul_pos ht_pos hn_pos).le
      _ = (|(x : ℝ)| + 1) / (t : ℝ) := mul_div_mul_right _ _ hn_pos.ne'
      _ < δ := hlt_δ
  dsimp only
  rw [hempty, measure_empty]

/-- **Weak LLN equivalence between continuous walk and jump-embedded walk**: for a unit-rate
Poisson process `M`, `(X^{x,ε}_t / t)_{t ≥ 0}` converges in probability to `v` if and only if
`(contJumpWalk^{x,ε}_n / n)_{n ∈ ℕ}` converges in probability to `v`. -/
theorem tendstoInMeasure_contWalk_iff_contJumpWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ) {M : Ω → Measure ℝ≥0}
    (hM : IsPoissonRandomMeasure P M nnvolume) (x : ℤ) (v : ℝ) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M x t ω : ℝ) / (t : ℝ))
        atTop (fun _ ↦ v) ↔
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (contJumpWalk ε η U M x n ω : ℝ) / (n : ℝ))
        atTop (fun _ ↦ v) := by
  have hae_jump : ∀ n : ℕ,
      (fun ω ↦ (contJumpWalk ε η U M x n ω : ℝ) / (n : ℝ)) =ᵐ[P]
        fun ω ↦ (contWalkAtJump ε η U M x n ω : ℝ) / (n : ℝ) := by
    intro n
    filter_upwards [ae_contWalk_path_properties ε η U hM x] with ω ⟨_, _, _, _, _, hjump, _, _, _⟩
    rw [hjump n]
  constructor
  · intro hv
    have hnat : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (contWalk ε η U M x (n : ℝ≥0) ω : ℝ) / (n : ℝ))
        atTop (fun _ ↦ v) := by
      simpa [Function.comp_def] using hv.comp tendsto_natCast_atTop_atTop
    have hdiff_neg : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (contWalkAtJump ε η U M x n ω : ℝ) / (n : ℝ) -
          (contWalk ε η U M x (n : ℝ≥0) ω : ℝ) / (n : ℝ))
        atTop (fun _ ↦ 0) := by
      have hd := tendstoInMeasure_contWalk_sub_contWalkAtJump_nat_zero ε η U hM x
      rw [tendstoInMeasure_iff_dist] at hd ⊢
      intro δ hδ
      refine (hd δ hδ).congr fun n ↦ ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, ← sub_div]
      rw [show ((contWalk ε η U M x (n : ℝ≥0) ω : ℝ) -
          (contWalkAtJump ε η U M x n ω : ℝ)) / (n : ℝ) =
        -(((contWalkAtJump ε η U M x n ω : ℝ) -
          (contWalk ε η U M x (n : ℝ≥0) ω : ℝ)) / (n : ℝ)) by ring, abs_neg]
    have hskel := tendstoInMeasure_of_sub_tendstoInMeasure_zero hnat hdiff_neg
    exact hskel.congr_left fun n ↦ (hae_jump n).symm
  · intro hv
    have hskel : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (contWalkAtJump ε η U M x n ω : ℝ) / (n : ℝ))
        atTop (fun _ ↦ v) := hv.congr_left hae_jump
    have hfloor_top : Tendsto (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨(b : ℝ≥0), fun t ht ↦ Nat.le_floor (NNReal.coe_le_coe.mpr ht)⟩
    have hfloor : TendstoInMeasure P
        (fun (t : ℝ≥0) ω ↦ (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (⌊(t : ℝ)⌋₊ : ℝ))
        atTop (fun _ ↦ v) := by
      simpa [Function.comp_def] using hskel.comp hfloor_top
    have hdiv_floor := tendstoInMeasure_of_sub_tendstoInMeasure_zero hfloor
      (tendstoInMeasure_floor_scale_zero ε η U M x)
    have hdiff : TendstoInMeasure P
        (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M x t ω : ℝ) / (t : ℝ) -
          (contWalkAtJump ε η U M x ⌊(t : ℝ)⌋₊ ω : ℝ) / (t : ℝ))
        atTop (fun _ ↦ 0) := by
      simpa only [sub_div] using tendstoInMeasure_contWalk_sub_floor_zero ε η U hM x
    exact tendstoInMeasure_of_sub_tendstoInMeasure_zero hdiv_floor hdiff

/-- **Weak LLN equivalence with the sampled discrete walk**: under the coupling hypotheses relating
the continuous-time `ε`-walk to the discrete-time `ε`-walk on `\sigma_n = \eta_{T_n}`,
`X^{x,ε}_t / t` converges in probability to `v` if and only if `\widetilde{X}^{x,ε}_n / n`
converges in probability to `v`. -/
theorem tendstoInMeasure_contWalk_iff_discreteWalk
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (ε : ℝ)
    {η : ℝ≥0 → Ω₁ → ℤ → Bool} {U : ℕ → Ω₁ → ℝ} {M : Ω₁ → Measure ℝ≥0}
    {σ : ℕ → Ω₂ → ℤ → Bool} {U_grid : ℤ × ℕ → Ω₂ → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU_meas : ∀ n, Measurable (U n)) (hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P₁)
    (hU_indep : iIndepFun U P₁) (hM : IsPoissonRandomMeasure P₁ M nnvolume)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P₁)
    (hσ_meas : ∀ n, Measurable (σ n)) (hU_grid_meas : ∀ p, Measurable (U_grid p))
    (hσ_id : IdentDistrib (fun ω n ↦ sigmaEnv η M n ω) (fun ω n ↦ σ n ω) P₁ P₂)
    (hU_grid_unif : ∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P₂)
    (hU_grid_indep : iIndepFun U_grid P₂)
    (hU_grid_σ_indep : IndepFun (fun ω p ↦ U_grid p ω) (fun ω n ↦ σ n ω) P₂)
    (x : ℤ) (v : ℝ) :
    TendstoInMeasure P₁ (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M x t ω : ℝ) / (t : ℝ))
        atTop (fun _ ↦ v) ↔
      TendstoInMeasure P₂ (fun (n : ℕ) ω ↦ (discreteWalk ε σ U_grid x n ω : ℝ) / (n : ℝ))
        atTop (fun _ ↦ v) := by
  rw [tendstoInMeasure_contWalk_iff_contJumpWalk ε η U hM x v]
  have hid := identDistrib_contJumpWalk_eq_discreteWalk ε hη_meas hη_rc hU_meas hU_unif hU_indep hM
    hUMη_indep hσ_meas hU_grid_meas hσ_id hU_grid_unif hU_grid_indep hU_grid_σ_indep x
  have hid_div (n : ℕ) :
      IdentDistrib (fun ω ↦ (contJumpWalk ε η U M x n ω : ℝ) / (n : ℝ))
        (fun ω ↦ (discreteWalk ε σ U_grid x n ω : ℝ) / (n : ℝ)) P₁ P₂ :=
    ((hid.comp (measurable_pi_apply n)).comp (measurable_of_countable (Int.cast : ℤ → ℝ))).div_const
      (n : ℝ)
  have hmeas_eq (δ : ℝ) : ∀ n : ℕ,
      P₁ {ω | δ ≤ dist ((contJumpWalk ε η U M x n ω : ℝ) / (n : ℝ)) v} =
        P₂ {ω | δ ≤ dist ((discreteWalk ε σ U_grid x n ω : ℝ) / (n : ℝ)) v} := by
    intro n
    let S : Set ℝ := {y | δ ≤ dist y v}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_const (measurable_id.dist measurable_const)
    exact (hid_div n).measure_mem_eq hS
  rw [tendstoInMeasure_iff_dist, tendstoInMeasure_iff_dist]
  constructor
  · intro h δ hδ
    simpa only [hmeas_eq δ] using h δ hδ
  · intro h δ hδ
    simpa only [← hmeas_eq δ] using h δ hδ

private lemma isUniform_comp_infinitePi' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : Ω → ι → unitInterval}
    (hmp : MeasurePreserving π P (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval)))
    (p : ι) :
    pdf.IsUniform (fun ω ↦ (π ω p : ℝ)) (Set.Icc (0 : ℝ) 1) P := by
  have hm : Measurable fun ω ↦ (π ω p : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp hmp.measurable)
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (π ω p : ℝ)) =
      ((↑) : unitInterval → ℝ) ∘ (fun w : ι → unitInterval ↦ w p) ∘ π := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe ((measurable_pi_apply p).comp hmp.measurable),
    ← Measure.map_map (measurable_pi_apply p) hmp.measurable, hmp.map_eq,
    Measure.infinitePi_map_eval, unitInterval.measurePreserving_coe.map_eq,
    ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

private lemma iIndepFun_comp_infinitePi' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : Ω → ι → unitInterval}
    (hmp : MeasurePreserving π P (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval))) :
    iIndepFun (fun p ω ↦ (π ω p : ℝ)) P := by
  have : IsProbabilityMeasure P := ⟨by
    have hpre := hmp.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa using hpre⟩
  have hm : ∀ p, Measurable fun ω ↦ (π ω p : ℝ) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp hmp.measurable)
  have hi : iIndepFun (fun p (w : ι → unitInterval) ↦ (w p : ℝ))
      (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval)) :=
    iIndepFun_infinitePi fun _ ↦ measurable_subtype_coe
  have hin : ∀ p, Measurable fun w : ι → unitInterval ↦ (w p : ℝ) := fun p ↦
    measurable_subtype_coe.comp (measurable_pi_apply p)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hcomp : (fun ω p ↦ (π ω p : ℝ)) = (fun (w : ι → unitInterval) p ↦ (w p : ℝ)) ∘ π := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hin) hmp.measurable, hmp.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hin).mp hi]
  congr 1
  funext p
  have hp_eq : (fun ω ↦ (π ω p : ℝ)) = (fun w : ι → unitInterval ↦ (w p : ℝ)) ∘ π := rfl
  rw [hp_eq, ← Measure.map_map (hin p) hmp.measurable, hmp.map_eq]

/-- **Continuous-time antisymmetry of the speed**: if `η` is a space-time stationary,
time-reversible, right-continuous dynamic Boolean environment, `(U, M, η)` are mutually independent
with `M` a unit-rate Poisson process and `U` i.i.d. uniform on `[0, 1]`, and `X^{±ε}_t / t`
converge in probability to `v₁` and `v₂`, then `v₂ = -v₁`. -/
theorem continuous_antisymmetry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_stat : IsStationaryContEnv P η)
    (hη_rev : IsReversibleContEnv P η)
    (hU_meas : ∀ n, Measurable (U n))
    (hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hM : IsPoissonRandomMeasure P M nnvolume)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P)
    (hMη_indep : IndepFun M (fun ω t ↦ η t ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M 0 t ω : ℝ) / (t : ℝ))
      atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk (-ε) η U M 0 t ω : ℝ) / (t : ℝ))
      atTop (fun _ ↦ v₂)) :
    v₂ = -v₁ := by
  have := hM.isProbabilityMeasure
  let Ω₂ := ℤ × ℕ → unitInterval
  let Q₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  let P' : Measure (Ω × Ω₂) := P.prod Q₂
  let σ' : ℕ → (Ω × Ω₂) → ℤ → Bool := fun n ω' ↦ sigmaEnv η M n ω'.1
  let U_grid : ℤ × ℕ → (Ω × Ω₂) → ℝ := fun p ω' ↦ (ω'.2 p : ℝ)
  have hσ0_meas : ∀ n, Measurable (sigmaEnv η M n) :=
    measurable_sigmaEnv hη_meas hη_rc hM.measurable
  have hσ_meas : ∀ n, Measurable (σ' n) := fun n ↦ (hσ0_meas n).comp measurable_fst
  have hU_grid_meas : ∀ p, Measurable (U_grid p) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp measurable_snd)
  have hσ_id : IdentDistrib (fun ω n ↦ sigmaEnv η M n ω) (fun ω' n ↦ σ' n ω') P P' :=
    ⟨(measurable_pi_iff.mpr hσ0_meas).aemeasurable, (measurable_pi_iff.mpr hσ_meas).aemeasurable,
      by
        change P.map (fun ω n ↦ sigmaEnv η M n ω) =
          P'.map ((fun ω n ↦ sigmaEnv η M n ω) ∘ Prod.fst)
        rw [← Measure.map_map (measurable_pi_iff.mpr hσ0_meas) measurable_fst,
          measurePreserving_fst.map_eq]⟩
  have hσ0_stat : IsStationaryDiscreteEnv P (sigmaEnv η M) :=
    isStationaryDiscreteEnv_sigmaEnv hη_meas hη_rc hη_stat hM hMη_indep
  have hσ0_rev : IsReversibleDiscreteEnv P (sigmaEnv η M) :=
    isReversibleDiscreteEnv_sigmaEnv hη_meas hη_rc hη_rev hM hMη_indep
  have hσ_stat : IsStationaryDiscreteEnv P' σ' := fun t x ↦
    (hσ_id.symm.comp (measurable_discreteEnvShift t x)).trans ((hσ0_stat t x).trans hσ_id)
  have hσ_rev : IsReversibleDiscreteEnv P' σ' := fun N hN ↦
    (hσ_id.symm.comp (measurable_discreteEnvRev N)).trans
      ((hσ0_rev N hN).trans (hσ_id.comp (measurable_discreteEnvRestrict N)))
  have hU_grid_unif : ∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P' :=
    isUniform_comp_infinitePi' measurePreserving_snd
  have hU_grid_indep : iIndepFun U_grid P' :=
    iIndepFun_comp_infinitePi' measurePreserving_snd
  have hU_grid_σ_indep : IndepFun (fun ω' p ↦ U_grid p ω') (fun ω' n ↦ σ' n ω') P' :=
    (indepFun_prod (measurable_pi_iff.mpr hσ0_meas)
      (measurable_pi_iff.mpr fun p ↦ measurable_subtype_coe.comp (measurable_pi_apply p))).symm
  have hv₁' : TendstoInMeasure P'
      (fun (n : ℕ) ω' ↦ (discreteWalk ε σ' U_grid 0 n ω' : ℝ) / (n : ℝ)) atTop (fun _ ↦ v₁) :=
    (tendstoInMeasure_contWalk_iff_discreteWalk ε hη_meas hη_rc hU_meas hU_unif hU_indep hM
      hUMη_indep hσ_meas hU_grid_meas hσ_id hU_grid_unif hU_grid_indep hU_grid_σ_indep
      0 v₁).mp hv₁
  have hv₂' : TendstoInMeasure P'
      (fun (n : ℕ) ω' ↦ (discreteWalk (-ε) σ' U_grid 0 n ω' : ℝ) / (n : ℝ)) atTop (fun _ ↦ v₂) :=
    (tendstoInMeasure_contWalk_iff_discreteWalk (-ε) hη_meas hη_rc hU_meas hU_unif hU_indep hM
      hUMη_indep hσ_meas hU_grid_meas hσ_id hU_grid_unif hU_grid_indep hU_grid_σ_indep
      0 v₂).mp hv₂
  exact discrete_antisymmetry ε hσ_meas hU_grid_meas hσ_stat hσ_rev
    hU_grid_unif hU_grid_indep hU_grid_σ_indep hv₁' hv₂'

/-- **Continuous-time non-vanishing speed equivalence**: under the hypotheses of
`continuous_antisymmetry`, `v₁ ≠ 0 ↔ v₂ ≠ 0`. -/
theorem continuous_speed_ne_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_stat : IsStationaryContEnv P η)
    (hη_rev : IsReversibleContEnv P η)
    (hU_meas : ∀ n, Measurable (U n))
    (hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hM : IsPoissonRandomMeasure P M nnvolume)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P)
    (hMη_indep : IndepFun M (fun ω t ↦ η t ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M 0 t ω : ℝ) / (t : ℝ))
      atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk (-ε) η U M 0 t ω : ℝ) / (t : ℝ))
      atTop (fun _ ↦ v₂)) :
    v₁ ≠ 0 ↔ v₂ ≠ 0 := by
  have heq : v₂ = -v₁ :=
    continuous_antisymmetry ε hη_meas hη_rc hη_stat hη_rev hU_meas hU_unif hU_indep hM
      hUMη_indep hMη_indep hv₁ hv₂
  rw [heq, neg_ne_zero]

end ContinuousMainTheorem

end Papers.arxiv_2210_10427
