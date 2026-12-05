module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryAmpHelpers
public import Papers.arxiv_2202_11682.InfiniteBatteryMasking

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2202_11682.InfiniteBatteryAmpAtN
import Papers.arxiv_2202_11682.InfiniteBatteryHamming
import Papers.arxiv_2202_11682.RenewalAoI

/-!
# Operational State Amplification and Non-Vacuity for the Infinite-Battery Channel

Complete operational proof of Theorem 2 (`isInfBatteryAmpAchievable_iff`, Section III-B, Eq. (11))
and concrete non-vacuity witness (`exists_infBatteryCoding_nonvacuity_witness`) for Omur Ozel,
Aylin Yener, and Sennur Ulukus, *"State Amplification and Masking While Timely Updating"*
(`arXiv:2202.11682v1`). Re-exports `InfiniteBatteryCoding`, `InfiniteBatteryMasking`, and
`InfiniteBatteryAmpHelpers`. All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

/-! ### 3. Theorem 2 Achievability and Characterization (`isInfBatteryAmpAchievable_iff`) -/

section Theorem2Main

/-- **Theorem 2 Achievability** (`isit_final.tex:162-168`, Eq. (11)): every point `(R, Δ_a)` in
`InInfBatteryAmpRegion c_p c_a q` is operationally achievable via `B`-sub-block save-and-transmit
energy-bit forwarding. -/
theorem isInfBatteryAmpAchievable_of_inInfBatteryAmpRegion {c_p c_a q R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hca : minAvgAoIInf q ≤ c_a) (hcp : 1 / q ≤ c_p)
    (hmem : InInfBatteryAmpRegion c_p c_a q R Δ_a) :
    IsInfBatteryAmpAchievable c_p c_a q R Δ_a := by
  classical
  rcases inInfBatteryAmpRegion_iff.mp hmem with ⟨hR0, hΔ0, hΔH, hsumC⟩
  refine isInfBatteryAmpAchievable_of_eps hR0 hΔ0 fun ε hε ↦ ?_
  -- Case 1: `Δ_a ≤ ε`: Theorem 1 achievability already satisfies `Δ_a - ε ≤ 0 ≤ blockESUReduction`.
  by_cases hΔsmall : Δ_a ≤ ε
  · have hrate := (isInfBatteryRateAchievable_iff hq0 hq1 hca hcp hR0).mpr (by linarith)
    rw [isInfBatteryRateAchievable_def] at hrate
    rcases hrate with ⟨_, M, K, hM, C, hC, herr, hlim⟩
    refine ⟨M, K, hM, C, hC, ?_⟩
    filter_upwards [herr.eventually (gt_mem_nhds hε), hlim ε hε] with N herrN ⟨hRN, hpeakN, havgN⟩
    have hnn := (C N).blockESUReduction_nonneg (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)
    exact ⟨herrN.le, hRN, by linarith, hpeakN, havgN⟩
  · -- Case 2: `ε < Δ_a ≤ H_b(q)`, so `0 < q < 1` and `0 < H_b(q)`.
    push Not at hΔsmall
    have hHpos : 0 < InformationTheory.realBinaryEntropyBits q :=
      lt_of_lt_of_le (hε.trans hΔsmall) hΔH
    have hq_lt1 : q < 1 := by
      rcases hq1.eq_or_lt with rfl | hlt
      · rw [(InformationTheory.realBinaryEntropyBits_eq_zero_iff 1).mpr (Or.inr rfl)] at hHpos
        exact absurd hHpos (lt_irrefl 0)
      · exact hlt
    -- Pick a finite-support age-feasible `V'` with `R + Δ_a - ε / 8 < V'.timingRate`.
    have hne : (ageFeasibleSet c_p c_a q).Nonempty :=
      (ageFeasibleSet_nonempty_iff hq0 hq1).mpr ⟨hca, hcp⟩
    have hltC : ageConstrainedCapacity c_p c_a q - ε / 16 < ageConstrainedCapacity c_p c_a q := by
      linarith
    rw [ageConstrainedCapacity_def] at hltC hsumC
    obtain ⟨_, ⟨V, hV, rfl⟩, hV_rate⟩ := exists_lt_of_lt_csSup (hne.image _) hltC
    obtain ⟨K, V', hK, hsupp, hV'_mem, _, _, hV'_rate⟩ :=
      exists_finiteSupport_interUpdatePMF_of_mem_ageFeasibleSet hV (by linarith : 0 < ε / 16)
    rcases mem_ageFeasibleSet_iff.mp hV'_mem with ⟨_, hV'_avg, hV'_causal, hV'_peak⟩
    have hV'_avg' : V'.avgAoI ≤ c_a := (V'.avgAoI_le_iff c_a).mpr hV'_avg
    have hV'_peak' : V'.peakAoI ≤ c_p := by rwa [InterUpdatePMF.peakAoI_def]
    have hV'_gap : R + Δ_a - ε / 8 < V'.timingRate := by linarith
    -- Fix sub-block count `B ≥ 2` with `1 / B < ε / (8 * (Δ_a + 1))`.
    let B : ℕ := max 2 (Nat.ceil (8 * (Δ_a + 1) / ε) + 1)
    have hB2 : 2 ≤ B := le_max_left _ _
    have hBpos : 0 < B := by omega
    have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
    have hB_inv : (Δ_a + 1) / (B : ℝ) ≤ ε / 8 := by
      have h1 : 8 * (Δ_a + 1) / ε ≤ (B : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 2 _))
      have h2 : 8 * (Δ_a + 1) ≤ (B : ℝ) * ε := (div_le_iff₀ hε).mp h1
      rw [div_le_iff₀ hBp]; linarith
    -- Set target sub-block rates `Δ' = Δ_a - ε / 2 > 0`, `R' = max 0 (R - ε / 2)`, `α = Δ' / H_b(q)
    -- ∈ (0, 1)`.
    let Δ' : ℝ := Δ_a - ε / 2
    have hΔ'_pos : 0 < Δ' := by dsimp [Δ']; linarith
    have hΔ'_ltH : Δ' < InformationTheory.realBinaryEntropyBits q := by dsimp [Δ']; linarith
    let α : ℝ := Δ' / InformationTheory.realBinaryEntropyBits q
    have hα_pos : 0 < α := div_pos hΔ'_pos hHpos
    have hα_lt1 : α < 1 := (div_lt_one hHpos).mpr hΔ'_ltH
    let R' : ℝ := max 0 (R - ε / 2)
    have hR'_nn : 0 ≤ R' := le_max_left _ _
    have hR'_le : R' + Δ' ≤ R + Δ_a - ε / 2 := by
      dsimp only [R', Δ']; rcases le_total 0 (R - ε / 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    -- Choose Hamming-weight tolerance `γ > 0` for `η = ε / 16`.
    obtain ⟨γ, hγ_pos, hham_card⟩ :=
      exists_hammingTypicalSet_card_le hq0 hq_lt1 (by linarith : 0 < ε / 16)
    -- Choose sub-block engine tolerance `ε_sub > 0` so `B`-block error/AoI/rate tolerances all fit.
    let ε_sub : ℝ := min (ε / 16) (ε / (16 * (B : ℝ) * ((B : ℝ) + 1)))
    have hεsub_pos : 0 < ε_sub := by positivity
    have hcode_m := exists_saveAndTransmit_codebook_of_finiteSupport hq0 hq1 hK hsupp hV'_causal
      hεsub_pos
    -- Trivial causal code fallback for small `N`.
    let trivCode : ∀ N : ℕ, InfBatteryBlockCode N 1 1 := fun N ↦
      ⟨PMF.pure 0, fun _ _ _ _ ↦ false, fun _ ↦ 0⟩
    have htriv_causal : ∀ N, IsInfBatteryCausalCode 0 (trivCode N) := fun N ↦ by
      rw [isInfBatteryCausalCode_iff]; intro _ _ _ _; simp [trivCode]
    -- Define `mFn N = N / B`, `kFn N = ⌊α * mFn N⌋`.
    let mFn : ℕ → ℕ := fun N ↦ N / B
    let kFn : ℕ → ℕ := fun N ↦ Nat.floor (α * (mFn N : ℝ))
    have hm_tendsto : Tendsto mFn atTop atTop := by
      rw [tendsto_atTop_atTop]; intro L
      refine ⟨B * L, fun N hN ↦ (Nat.le_div_iff_mul_le hBpos).mpr (by rw [mul_comm]; exact hN)⟩
    have hk_tendsto : Tendsto kFn atTop atTop := by
      rw [tendsto_atTop_atTop]; intro L
      have hm_ev := hm_tendsto.eventually_ge_atTop (Nat.ceil ((L : ℝ) / α))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hm_ev
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have h1 : (L : ℝ) / α ≤ (mFn N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN₀ N hN)
      have h2 : (L : ℝ) ≤ α * (mFn N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
      exact Nat.le_floor h2
    -- Sub-block codebook size `M_sub` eventually beats `M_msg * M_st`, and all asymptotics hold!
    let MmsgFn : ℕ → ℕ := fun m ↦ max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R')))
    let MstFn : ℕ → ℕ := fun m ↦ (hammingTypicalSet (Nat.floor (α * (m : ℝ))) q γ).card + 1
    have hlog_Mmsg : ∀ᶠ m in atTop,
        R' - ε / 16 ≤ Real.logb 2 (MmsgFn m : ℝ) / (m : ℝ) ∧
        Real.logb 2 (MmsgFn m : ℝ) / (m : ℝ) ≤ R' + ε / 16 := by
      have h1div : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1,
        h1div.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 16))] with m hm1 h1m
      have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R') :=
        Real.one_le_rpow one_le_two (by positivity)
      have hfl_ge1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R')) :=
        Nat.le_floor (by simpa using hpow_ge1)
      have hMeq : MmsgFn m = Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R')) := max_eq_right hfl_ge1
      have hM_le : (MmsgFn m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R') := by
        rw [hMeq]; exact Nat.floor_le (by positivity)
      have hM_ge : (2 : ℝ) ^ ((m : ℝ) * R') / 2 ≤ (MmsgFn m : ℝ) := by
        have h1 : (2 : ℝ) ^ ((m : ℝ) * R') - 1 < (MmsgFn m : ℝ) := by
          rw [hMeq]; exact Nat.sub_one_lt_floor _
        have h2 : (1 : ℝ) ≤ (MmsgFn m : ℝ) := by exact_mod_cast le_max_left 1 _
        linarith
      have hlog_le : Real.logb 2 (MmsgFn m : ℝ) ≤ (m : ℝ) * R' := by
        calc Real.logb 2 (MmsgFn m : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ ((m : ℝ) * R')) :=
              Real.logb_le_logb_of_le one_lt_two
                (by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hM_le
          _ = (m : ℝ) * R' := Real.logb_rpow zero_lt_two (by norm_num)
      have hlog_ge : (m : ℝ) * R' - 1 ≤ Real.logb 2 (MmsgFn m : ℝ) := by
        have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) * R') / 2 := by positivity
        calc (m : ℝ) * R' - 1
            = Real.logb 2 ((2 : ℝ) ^ ((m : ℝ) * R') / 2) := by
              rw [Real.logb_div (by positivity) two_ne_zero,
                Real.logb_rpow zero_lt_two (by norm_num), Real.logb_self_eq_one one_lt_two]
          _ ≤ Real.logb 2 (MmsgFn m : ℝ) := Real.logb_le_logb_of_le one_lt_two hpos hM_ge
      refine ⟨?_, ?_⟩
      · have hdiv := div_le_div_of_nonneg_right hlog_ge hmp.le
        rw [sub_div, mul_div_cancel_left₀ _ hmp.ne'] at hdiv; linarith
      · have hdiv := div_le_div_of_nonneg_right hlog_le hmp.le
        rw [mul_div_cancel_left₀ _ hmp.ne'] at hdiv; linarith
    have hlog_Mst : ∀ᶠ m in atTop,
        Real.logb 2 (MstFn m : ℝ) / (m : ℝ) ≤ Δ' + ε / 8 := by
      have h1div : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hk1_m : ∀ᶠ m : ℕ in atTop, 1 ≤ Nat.floor (α * (m : ℝ)) := by
        have h1 : ∀ᶠ m : ℕ in atTop, 1 / α ≤ (m : ℝ) :=
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / α)
        filter_upwards [h1] with m hm
        exact Nat.le_floor (by
          have hmul := mul_le_mul_of_nonneg_left hm hα_pos.le
          rw [mul_div_cancel₀ _ hα_pos.ne'] at hmul
          simpa using hmul)
      filter_upwards [eventually_ge_atTop 1, hk1_m,
        h1div.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 16))] with m hm1 hk1 h1m
      have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      let k := Nat.floor (α * (m : ℝ))
      have hcard := hham_card k hk1
      have hpow_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) * (InformationTheory.realBinaryEntropyBits q + ε / 16)) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hMst_le : (MstFn m : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) *
          (InformationTheory.realBinaryEntropyBits q + ε / 16)) := by
        have : (MstFn m : ℝ) = ((hammingTypicalSet k q γ).card : ℝ) + 1 := by
          dsimp [MstFn, k]; push_cast; rfl
        linarith only [hcard, hpow_ge1, this]
      have hMst_pos : (0 : ℝ) < (MstFn m : ℝ) := by dsimp [MstFn]; positivity
      have hlog : Real.logb 2 (MstFn m : ℝ) ≤
          1 + (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + ε / 16) := by
        calc Real.logb 2 (MstFn m : ℝ)
            ≤ Real.logb 2 (2 * (2 : ℝ) ^ ((k : ℝ) *
                (InformationTheory.realBinaryEntropyBits q + ε / 16))) :=
              Real.logb_le_logb_of_le one_lt_two hMst_pos hMst_le
          _ = 1 + (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + ε / 16) := by
              rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
                Real.logb_rpow zero_lt_two (by norm_num)]
      have hk_le : (k : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
      have hprod_le : (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + ε / 16) ≤
          (m : ℝ) * (Δ' + ε / 16) := by
        have h1 : (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + ε / 16) ≤
            (α * (m : ℝ)) * (InformationTheory.realBinaryEntropyBits q + ε / 16) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have hαH : α * InformationTheory.realBinaryEntropyBits q = Δ' :=
          div_mul_cancel₀ Δ' hHpos.ne'
        have h2 : (α * (m : ℝ)) * (InformationTheory.realBinaryEntropyBits q + ε / 16) =
            (m : ℝ) * (Δ' + α * (ε / 16)) := by
          calc (α * (m : ℝ)) * (InformationTheory.realBinaryEntropyBits q + ε / 16)
              = (m : ℝ) * (α * InformationTheory.realBinaryEntropyBits q + α * (ε / 16)) := by ring
            _ = (m : ℝ) * (Δ' + α * (ε / 16)) := by rw [hαH]
        have h3 : α * (ε / 16) ≤ ε / 16 := mul_le_of_le_one_left (by positivity) hα_lt1.le
        have h4 : (m : ℝ) * (Δ' + α * (ε / 16)) ≤ (m : ℝ) * (Δ' + ε / 16) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3]) hmp.le
        linarith only [h1, h2, h4]
      have hdiv := div_le_div_of_nonneg_right (hlog.trans (add_le_add le_rfl hprod_le)) hmp.le
      rw [add_div, mul_div_cancel_left₀ _ hmp.ne'] at hdiv
      linarith only [hdiv, h1m]
    -- Define good condition on block length `N`.
    let P_good : ℕ → Prop := fun N ↦
      let m := mFn N
      let k := kFn N
      0 < m ∧ 1 ≤ k ∧ k ≤ m ∧
      (N : ℝ) ≤ (B : ℝ) * (m : ℝ) + (B : ℝ) ∧
      ((V'.peakAoI + ε_sub) * ((N : ℝ) / ((B * m : ℕ) : ℝ)) ≤ V'.peakAoI + ε / 2) ∧
      (((N - B * m : ℕ) : ℝ) ^ 2 / (N : ℝ) + 1 / 2 * ((N - B * m : ℕ) : ℝ) / (N : ℝ) ≤ ε / 4) ∧
      R - ε ≤ ((B : ℝ) * (m : ℝ) / (N : ℝ)) * (Real.logb 2 (MmsgFn m : ℝ) / (m : ℝ)) ∧
      ((B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) ≤ ε / 8) ∧
      (1 / (N : ℝ) + (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) +
        ((B : ℝ) * ε_sub) ≤ ε / 4) ∧
      (((B - 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ) * InformationTheory.realBinaryEntropyBits q ≥
        Δ_a - 3 * ε / 4) ∧
      ∃ (Msub : ℕ) (hMsub : 0 < Msub) (cw : Fin Msub → Fin m → Bool) (Gm : Set (Fin m → Bool)),
        MmsgFn m * MstFn m ≤ Msub ∧
        Function.Injective cw ∧
        (∀ w : Fin Msub, ∀ hm : 0 < m, cw w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = true) ∧
        (∀ w : Fin Msub, blockPeakAoI (cw w) ≤ V'.peakAoI + ε_sub) ∧
        (∀ w : Fin Msub, blockAvgAoI (cw w) ≤ V'.avgAoI + ε_sub) ∧
        (∀ w : Fin Msub, ∀ e ∈ Gm, ∀ j : Fin m,
          (∑ i : Fin m with i.1 ≤ j.1, if cw w i then 1 else 0) ≤
            ∑ i : Fin m with i.1 ≤ j.1, if e i then 1 else 0) ∧
        (m : ℝ) * ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
          Gmᶜ).toReal ≤ ε_sub
    have hP_ev : ∀ᶠ N in atTop, P_good N := by
      have hBm_div_N : Tendsto (fun N : ℕ ↦ ((B * mFn N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have hlo : Tendsto (fun N : ℕ ↦ 1 - (B : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub
            ((tendsto_const_nhds (x := (B : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN1
          have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
          have hdm := Nat.div_add_mod N B
          have hmod : N % B < B := Nat.mod_lt N hBpos
          have h1 : (N : ℝ) - (B : ℝ) ≤ ((B * mFn N : ℕ) : ℝ) := by
            have : N ≤ B * mFn N + B := by dsimp [mFn]; omega
            have hcast : (N : ℝ) ≤ ((B * mFn N : ℕ) : ℝ) + (B : ℝ) := by exact_mod_cast this
            linarith
          have h2 := div_le_div_of_nonneg_right h1 hNp.le
          rwa [sub_div, div_self hNp.ne'] at h2
        · filter_upwards [eventually_ge_atTop 1] with N hN1
          have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
          have hle : ((B * mFn N : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.mul_div_le N B
          exact (div_le_one hNp).mpr hle
      have hN_div_Bm : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((B * mFn N : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hinv := hBm_div_N.inv₀ one_ne_zero
        have heq : ∀ N, (((B * mFn N : ℕ) : ℝ) / (N : ℝ))⁻¹ = (N : ℝ) / ((B * mFn N : ℕ) : ℝ) :=
          fun N ↦ inv_div _ _
        simpa [heq] using hinv
      have hpeak_ev : ∀ᶠ N : ℕ in atTop,
          (V'.peakAoI + ε_sub) * ((N : ℝ) / ((B * mFn N : ℕ) : ℝ)) ≤ V'.peakAoI + ε / 2 := by
        have hlim := hN_div_Bm.const_mul (V'.peakAoI + ε_sub)
        rw [mul_one] at hlim
        have hlt : V'.peakAoI + ε_sub < V'.peakAoI + ε / 2 := by
          have : ε_sub ≤ ε / 16 := min_le_left _ _; linarith
        exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
      have hrem_ev : ∀ᶠ N : ℕ in atTop,
          ((N - B * mFn N : ℕ) : ℝ) ^ 2 / (N : ℝ) +
            1 / 2 * ((N - B * mFn N : ℕ) : ℝ) / (N : ℝ) ≤ ε / 4 := by
        have hlim : Tendsto (fun N : ℕ ↦ ((B : ℝ) ^ 2 + 1 / 2 * (B : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        filter_upwards [eventually_ge_atTop 1,
          hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with N hN1 hlt
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        have hrem_le : ((N - B * mFn N : ℕ) : ℝ) ≤ (B : ℝ) := by
          have hdm := Nat.div_add_mod N B; have hmod := Nat.mod_lt N hBpos
          have : N - B * mFn N ≤ B := by dsimp [mFn]; omega
          exact_mod_cast this
        have hsq : ((N - B * mFn N : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hrem_le 2
        have h1 : (((N - B * mFn N : ℕ) : ℝ) ^ 2 + 1 / 2 * ((N - B * mFn N : ℕ) : ℝ)) / (N : ℝ) ≤
            ((B : ℝ) ^ 2 + 1 / 2 * (B : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hsq, hrem_le]) hNp.le
        rw [add_div] at h1; linarith only [h1, hlt]
      have hrate_ev : ∀ᶠ N : ℕ in atTop,
          R - ε ≤ ((B : ℝ) * (mFn N : ℝ) / (N : ℝ)) *
            (Real.logb 2 (MmsgFn (mFn N) : ℝ) / (mFn N : ℝ)) := by
        have hprod_ev : ∀ᶠ N : ℕ in atTop,
            R - ε ≤ ((B * mFn N : ℕ) : ℝ) / (N : ℝ) * (R' - ε / 16) := by
          have hlim := hBm_div_N.mul_const (R' - ε / 16)
          rw [one_mul] at hlim
          have hlt : R - ε < R' - ε / 16 := by
            have : R - ε / 2 ≤ R' := le_max_right _ _; linarith only [this, hε]
          exact (hlim.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
        filter_upwards [hprod_ev, hm_tendsto.eventually hlog_Mmsg] with N h1 ⟨hlo, _⟩
        have hcast : ((B * mFn N : ℕ) : ℝ) = (B : ℝ) * (mFn N : ℝ) := by push_cast; rfl
        rw [hcast] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
      have hham_exp : Tendsto (fun N : ℕ ↦ (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (kFn N : ℝ))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-2 * γ ^ 2 * (k : ℝ))) atTop (𝓝 0) := by
          have hc : Real.exp (-2 * γ ^ 2) < 1 :=
            Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos hγ_pos; linarith only [this])
          have heq : ∀ k : ℕ, Real.exp (-2 * γ ^ 2 * (k : ℝ)) = (Real.exp (-2 * γ ^ 2)) ^ k :=
            fun k ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
          simp_rw [heq]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hc
        simpa using ((h1.comp hk_tendsto).const_mul 2).const_mul (B : ℝ)
      have hinvN : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hBε : (B : ℝ) * ε_sub ≤ ε / 16 := by
        have h1 : ε_sub ≤ ε / (16 * (B : ℝ) * ((B : ℝ) + 1)) := min_le_right _ _
        have h2 : (B : ℝ) * ε_sub ≤ (B : ℝ) * (ε / (16 * (B : ℝ) * ((B : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hBp.le
        have h3 : (B : ℝ) * (ε / (16 * (B : ℝ) * ((B : ℝ) + 1))) = ε / (16 * ((B : ℝ) + 1)) := by
          field_simp [hBp.ne', (by positivity : (B : ℝ) + 1 ≠ 0)]
        have h4 : ε / (16 * ((B : ℝ) + 1)) ≤ ε / 16 := by
          apply div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith only [hBp])
        linarith only [h2, h3, h4]
      have hamp_lim : Tendsto (fun N ↦ ((B - 1 : ℕ) : ℝ) * (kFn N : ℝ) / (N : ℝ) *
          InformationTheory.realBinaryEntropyBits q) atTop
          (𝓝 (((B - 1 : ℕ) : ℝ) / (B : ℝ) * Δ')) := by
        have hk_div_m : Tendsto (fun N ↦ (kFn N : ℝ) / (mFn N : ℝ)) atTop (𝓝 α) := by
          have hlo : Tendsto (fun N ↦ α - 1 / (mFn N : ℝ)) atTop (𝓝 α) := by
            simpa using tendsto_const_nhds.sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.comp hm_tendsto))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
          · filter_upwards [hm_tendsto.eventually_ge_atTop 1] with N hm1
            have hmp : (0 : ℝ) < mFn N := Nat.cast_pos.mpr hm1
            have h1 := (Nat.sub_one_lt_floor (α * (mFn N : ℝ))).le
            have h2 := div_le_div_of_nonneg_right h1 hmp.le
            rwa [sub_div, mul_div_cancel_right₀ _ hmp.ne'] at h2
          · filter_upwards [hm_tendsto.eventually_ge_atTop 1] with N hm1
            have hmp : (0 : ℝ) < mFn N := Nat.cast_pos.mpr hm1
            have h1 := Nat.floor_le (by positivity : 0 ≤ α * (mFn N : ℝ))
            have h2 := div_le_div_of_nonneg_right h1 hmp.le
            rwa [mul_div_cancel_right₀ _ hmp.ne'] at h2
        have hrew : ∀ᶠ N in atTop,
            ((B - 1 : ℕ) : ℝ) * (kFn N : ℝ) / (N : ℝ) * InformationTheory.realBinaryEntropyBits q =
              ((B - 1 : ℕ) : ℝ) / (B : ℝ) * (((B * mFn N : ℕ) : ℝ) / (N : ℝ)) *
                ((kFn N : ℝ) / (mFn N : ℝ)) * InformationTheory.realBinaryEntropyBits q := by
          filter_upwards [hm_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hm1 hN1
          have hmp : (0 : ℝ) < mFn N := Nat.cast_pos.mpr hm1
          have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
          push_cast; field_simp [hBp.ne', hmp.ne', hNp.ne']
        refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
        have hlim := (((hBm_div_N.const_mul (((B - 1 : ℕ) : ℝ) / (B : ℝ))).mul hk_div_m).mul_const
          (InformationTheory.realBinaryEntropyBits q))
        have heq : ((B - 1 : ℕ) : ℝ) / (B : ℝ) * 1 * α * InformationTheory.realBinaryEntropyBits q =
            ((B - 1 : ℕ) : ℝ) / (B : ℝ) * Δ' := by
          rw [mul_one, mul_assoc, div_mul_cancel₀ Δ' hHpos.ne']
        rwa [heq] at hlim
      have hamp_ev : ∀ᶠ N in atTop,
          ((B - 1 : ℕ) : ℝ) * (kFn N : ℝ) / (N : ℝ) * InformationTheory.realBinaryEntropyBits q ≥
            Δ_a - 3 * ε / 4 := by
        have hlt : Δ_a - 3 * ε / 4 < ((B - 1 : ℕ) : ℝ) / (B : ℝ) * Δ' := by
          have hB1 : ((B - 1 : ℕ) : ℝ) / (B : ℝ) = 1 - 1 / (B : ℝ) := by
            have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
              have : B - 1 + 1 = B := Nat.sub_add_cancel hBpos
              have hc : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by exact_mod_cast this
              linarith
            rw [hcast, sub_div, div_self hBp.ne']
          rw [hB1]
          have hsub : Δ' / (B : ℝ) ≤ (Δ_a + 1) / (B : ℝ) :=
            div_le_div_of_nonneg_right (by dsimp [Δ']; linarith) hBp.le
          have : (1 - 1 / (B : ℝ)) * Δ' = Δ' - Δ' / (B : ℝ) := by ring
          dsimp only [Δ'] at *; linarith [hB_inv, hsub, this]
        exact (hamp_lim.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
      filter_upwards [hm_tendsto.eventually_ge_atTop 1, hk_tendsto.eventually_ge_atTop 1,
        hpeak_ev, hrem_ev, hrate_ev,
        hham_exp.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8)),
        hinvN.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 16)),
        hamp_ev, hm_tendsto.eventually hlog_Mmsg, hm_tendsto.eventually hlog_Mst,
        hm_tendsto.eventually hcode_m] with
        N hm1 hk1 hpk hrm hrt hham h1N hamp ⟨_, hMmsg_ub⟩ hMst_ub
        ⟨Msub, hMsub, cw, Gm, hinj, hlast, hrate_sub, hpeak_sub, havg_sub, hfeas_sub, hGm⟩
      have hkm : kFn N ≤ mFn N := by
        have h1 : α * (mFn N : ℝ) ≤ (mFn N : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) hα_lt1.le
        exact Nat.floor_le_of_le (by exact_mod_cast h1)
      have hN_le : (N : ℝ) ≤ (B : ℝ) * (mFn N : ℝ) + (B : ℝ) := by
        have hdm := Nat.div_add_mod N B; have hmod := Nat.mod_lt N hBpos
        have : N ≤ B * mFn N + B := by dsimp [mFn]; omega
        exact_mod_cast this
      -- Show `MmsgFn (mFn N) * MstFn (mFn N) ≤ Msub` via `logb 2`.
      have hprod_le_Msub : MmsgFn (mFn N) * MstFn (mFn N) ≤ Msub := by
        have hmp : (0 : ℝ) < mFn N := Nat.cast_pos.mpr hm1
        have hεsub_le : ε_sub ≤ ε / 16 := min_le_left _ _
        have hlog_prod : Real.logb 2 ((MmsgFn (mFn N) * MstFn (mFn N) : ℕ) : ℝ) / (mFn N : ℝ) ≤
            Real.logb 2 (Msub : ℝ) / (mFn N : ℝ) := by
          have hpos1 : (0 : ℝ) < (MmsgFn (mFn N) : ℝ) := by
            dsimp [MmsgFn]; exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
          have hpos2 : (0 : ℝ) < (MstFn (mFn N) : ℝ) := by dsimp [MstFn]; positivity
          rw [Nat.cast_mul, Real.logb_mul hpos1.ne' hpos2.ne', add_div]
          linarith [hMmsg_ub, hMst_ub, hR'_le, hV'_gap, hrate_sub, hεsub_le]
        have hlog_le : Real.logb 2 ((MmsgFn (mFn N) * MstFn (mFn N) : ℕ) : ℝ) ≤
            Real.logb 2 (Msub : ℝ) := (div_le_div_iff_of_pos_right hmp).mp hlog_prod
        have hpos_prod : (0 : ℝ) < ((MmsgFn (mFn N) * MstFn (mFn N) : ℕ) : ℝ) := by
          have h1 : 0 < MmsgFn (mFn N) := lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
          have h2 : 0 < MstFn (mFn N) := Nat.succ_pos _
          exact_mod_cast Nat.mul_pos h1 h2
        have hMsub_pos : (0 : ℝ) < (Msub : ℝ) := Nat.cast_pos.mpr hMsub
        have hreal : ((MmsgFn (mFn N) * MstFn (mFn N) : ℕ) : ℝ) ≤ (Msub : ℝ) := by
          by_contra hlt; push Not at hlt
          have := Real.logb_lt_logb one_lt_two hMsub_pos hlt
          linarith
        exact_mod_cast hreal
      refine ⟨hm1, hk1, hkm, hN_le, hpk, hrm, hrt, hham.le, by linarith [h1N, hham, hBε], hamp,
        Msub, hMsub, cw, Gm, hprod_le_Msub, hinj, hlast, hpeak_sub, havg_sub,
        hfeas_sub, hGm⟩
    -- Build the `B`-sub-block forwarding code `C N` for every `N`.
    have hex_code : ∀ N : ℕ, ∃ (M : ℕ) (hM : 0 < M) (C : InfBatteryBlockCode N M 1),
        IsInfBatteryCausalCode 0 C ∧
        (P_good N →
          C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ ε ∧
          R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
          Δ_a - ε ≤ C.blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel hM ∧
          codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε) := by
      intro N
      by_cases hP : P_good N
      · rcases hP with ⟨hm1, hk1, hkm, hN_le, hpk, hrm, hrt, _hham, herr_sum, hamp,
          Msub, _hMsub, cw, Gm, hprod_le, hinj, hlast, hpeak_sub, havg_sub, hfeas_sub, hGm⟩
        rcases exists_ampBlockCode_at_N (c_p := c_p) (c_a := c_a) (q := q) (R := R) (Δ_a := Δ_a)
          (ε := ε) (ε_sub := ε_sub) (γ := γ) (V' := V') (B := B) (N := N) (m := mFn N) (k := kFn N)
          (Mmsg := MmsgFn (mFn N)) (Mst := MstFn (mFn N)) (Msub := Msub)
          hq0 hq1 hε hγ_pos (min_le_left _ _) (min_le_right _ _) hV'_peak' hV'_avg'
          hB2 hm1 (Nat.mul_div_le N B) hk1 hkm
          (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) rfl
          hN_le hpk hrm hrt herr_sum hamp cw Gm hprod_le hinj
          (fun w ↦ hlast w hm1) hpeak_sub havg_sub hfeas_sub hGm with
          ⟨M, hM, C, hC_causal, herr_bd, hrate_bd, hamp_bd, hcode_peak, hcode_avg⟩
        exact ⟨M, hM, C, hC_causal, fun _ ↦ ⟨herr_bd, hrate_bd, hamp_bd, hcode_peak, hcode_avg⟩⟩
      · exact ⟨1, Nat.one_pos, trivCode N, htriv_causal N, fun h ↦ absurd h hP⟩
    choose M hM C hC hprop using hex_code
    exact ⟨M, fun _ ↦ 1, hM, C, hC, hP_ev.mono fun N hPN ↦ hprop N hPN⟩

/-- **Theorem 2** (`isit_final.tex:162-168`, Eq. (11)): operational state-amplification region
characterization for the noiseless infinite-battery energy harvesting channel under peak AoI
constraint `c_p` and average AoI constraint `c_a`:
`IsInfBatteryAmpAchievable c_p c_a q R Δ_a ↔ InInfBatteryAmpRegion c_p c_a q R Δ_a`. -/
theorem isInfBatteryAmpAchievable_iff {c_p c_a q R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hca : minAvgAoIInf q ≤ c_a) (hcp : 1 / q ≤ c_p) :
    IsInfBatteryAmpAchievable c_p c_a q R Δ_a ↔ InInfBatteryAmpRegion c_p c_a q R Δ_a :=
  ⟨inInfBatteryAmpRegion_of_isInfBatteryAmpAchievable hq0 hq1,
   isInfBatteryAmpAchievable_of_inInfBatteryAmpRegion hq0 hq1 hca hcp⟩

end Theorem2Main

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness at `q = 1 / 5, c_p = 5, c_a = 3`: the 50-50 mixture of periods
4 and 6 lies in `ageFeasibleSet 5 3 (1 / 5)` with `timingRate = 1 / 5`, witnessing simultaneous
rate achievability `(R = 1 / 5)`, perfect masking `(1 / 5, 0)`, and positive state amplification
`(R = 1 / 10, Δ_a = 1 / 10)`. -/
theorem exists_infBatteryCoding_nonvacuity_witness :
    ∃ (q c_p c_a R Δ_a : ℝ),
      0 < q ∧ q ≤ 1 ∧ minAvgAoIInf q ≤ c_a ∧ 1 / q ≤ c_p ∧
      0 < R ∧ 0 < Δ_a ∧
      IsInfBatteryRateAchievable c_p c_a q (R + Δ_a) ∧
      IsInfBatteryMaskAchievable c_p c_a q (R + Δ_a) 0 ∧
      IsInfBatteryAmpAchievable c_p c_a q R Δ_a := by
  refine ⟨1 / 5, 5, 3, 1 / 10, 1 / 10, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hmin : minAvgAoIInf (1 / 5 : ℝ) = 1 / (2 * (1 / 5 : ℝ)) :=
      minAvgAoIInf_of_inv_eq_nat (k := 5) (by norm_num)
    rw [hmin]; norm_num
  all_goals
    have hq0 : (0 : ℝ) < 1 / 5 := by norm_num
    have hq1 : (1 / 5 : ℝ) ≤ 1 := by norm_num
    have hca : minAvgAoIInf (1 / 5 : ℝ) ≤ 3 := by
      rw [minAvgAoIInf_of_inv_eq_nat (k := 5) (by norm_num)]; norm_num
    have hcp : 1 / (1 / 5 : ℝ) ≤ 5 := by norm_num
    have hab : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by norm_num
    let V₀ : InterUpdatePMF :=
      mixInterUpdatePMF hab (pureInterUpdatePMF 4 (by decide)) (pureInterUpdatePMF 6 (by decide))
    have hV₀_m1 : V₀.firstMoment = 5 := by
      dsimp only [V₀]; rw [firstMoment_mixInterUpdatePMF, firstMoment_pureInterUpdatePMF,
        firstMoment_pureInterUpdatePMF]; norm_num
    have hV₀_m2 : V₀.secondMoment = 26 := by
      dsimp only [V₀]; rw [secondMoment_mixInterUpdatePMF, secondMoment_pureInterUpdatePMF,
        secondMoment_pureInterUpdatePMF]; norm_num
    have hV₀_ent : V₀.entropyBits = 1 := by
      rw [InterUpdatePMF.entropyBits_def]
      have hsupp : ∀ v : ℕ, v ∉ ({4, 6} : Finset ℕ) → (V₀.pmf v).toReal = 0 := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        dsimp only [V₀]; rw [mixInterUpdatePMF_pmf, PMF.mix_apply, pureInterUpdatePMF_pmf,
          pureInterUpdatePMF_pmf, PMF.pure_apply_of_ne _ _ hv.1, PMF.pure_apply_of_ne _ _ hv.2]
        simp
      rw [tsum_eq_sum (s := ({4, 6} : Finset ℕ)) fun v hv ↦ by rw [hsupp v hv, Real.negMulLog_zero],
        Finset.sum_pair (by decide : (4 : ℕ) ≠ 6)]
      have h4 : (V₀.pmf 4).toReal = 1 / 2 := by
        dsimp only [V₀]; rw [mixInterUpdatePMF_pmf, PMF.mix_apply, pureInterUpdatePMF_pmf,
          pureInterUpdatePMF_pmf, PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide)]
        norm_num
      have h6 : (V₀.pmf 6).toReal = 1 / 2 := by
        dsimp only [V₀]; rw [mixInterUpdatePMF_pmf, PMF.mix_apply, pureInterUpdatePMF_pmf,
          pureInterUpdatePMF_pmf, PMF.pure_apply_of_ne _ _ (by decide), PMF.pure_apply_self]
        norm_num
      rw [h4, h6, Real.negMulLog, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
      field_simp [hlog2.ne']; ring
    have hV₀_rate : V₀.timingRate = 1 / 5 := by
      rw [InterUpdatePMF.timingRate_def, hV₀_ent, hV₀_m1]
    have hV₀_mem : V₀ ∈ ageFeasibleSet 5 3 (1 / 5) := by
      rw [mem_ageFeasibleSet_iff, hV₀_m1, hV₀_m2]; norm_num
    have hcap_ge : (1 / 5 : ℝ) ≤ ageConstrainedCapacity 5 3 (1 / 5) := by
      linarith [timingRate_le_ageConstrainedCapacity hV₀_mem]
  · exact (isInfBatteryRateAchievable_iff hq0 hq1 hca hcp (by norm_num)).mpr (by linarith)
  · exact isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion hq0 hq1 hca hcp
      (inInfBatteryMaskRegion_iff.mpr ⟨by norm_num, by linarith, le_rfl⟩)
  · have hHb : (1 / 10 : ℝ) ≤ InformationTheory.realBinaryEntropyBits (1 / 5) := by
      have := InformationTheory.four_mul_self_mul_one_sub_le_realBinaryEntropyBits
        (p := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
      linarith
    exact (isInfBatteryAmpAchievable_iff hq0 hq1 hca hcp).mpr
      (inInfBatteryAmpRegion_iff.mpr ⟨by norm_num, by norm_num, hHb, by linarith⟩)

end NonVacuity

end Papers.arxiv_2202_11682

end
