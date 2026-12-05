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
public import Papers.arxiv_2202_11682.InfiniteBatterySaveTransmit
public import Papers.arxiv_2202_11682.Policies

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization

/-!
# Theorem 1, Perfect Masking, and Policy Specializations

Proof of Theorem 1 (`isInfBatteryRateAchievable_iff`, Eq. (9)), perfect masking
(`isInfBatteryMaskAchievable_of_mem_ageFeasibleSet`,
`isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion`), and Section III-D masking specializations
(`waitAndTransmitPMF_maskAchievable`, `zeroWaitPMF_maskAchievable`) for `arXiv:2202.11682v1`.

All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section MaskingAndTheorem1

/-- Key masking bound: if a deterministic code `C` produces `codeInputSeq C m 0 e = cw m`
(independent of `e`) for every `e ∈ G`, then
`C.blockESUReduction ≤ 1 / N + P(Gᶜ)`. -/
private lemma blockESUReduction_le_of_const_on_goodEvent {q : ℝ} {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) (C : InfBatteryBlockCode N M 1) (cw : Fin M → Fin N → Bool)
    (G : Set (Fin N → Bool))
    (hconst : ∀ m : Fin M, ∀ e ∈ G, codeInputSeq C m 0 e = cw m) :
    C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
      1 / (N : ℝ) +
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure Gᶜ).toReal := by
  classical
  let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Express `blockESUReduction` directly on `P`.
  have hESU_eq : C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM =
      InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) /
        (N : ℝ) := by
    rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def,
      InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def]
    congr 1
    simp only [InformationTheory.condMutualInfoRVBits_def, InformationTheory.condEntropyRVBits_def,
      PMF.map_comp]
    rfl
  rw [hESU_eq]
  -- Define `Z(z) = decide (z.2.2.1 ∈ G)` and `Ybad(z) = if z.2.2.1 ∈ G then const false else
  -- z.2.2.2`.
  let Z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool) → Bool := fun z ↦ decide (z.2.2.1 ∈ G)
  let Ybad : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool) → (Fin N → Bool) :=
    fun z ↦ if z.2.2.1 ∈ G then (fun _ ↦ false) else z.2.2.2
  let recov : Fin M × (Bool × (Fin N → Bool)) → (Fin N → Bool) :=
    fun p ↦ if p.2.1 then cw p.1 else p.2.2
  -- On support of `P`, `z.2.2.2 = recov (z.1, (Z z, Ybad z))`.
  have hrec_eq : ∀ z, P z ≠ 0 → z.2.2.2 = recov (z.1, (Z z, Ybad z)) := fun ⟨m, k, e, y⟩ hP ↦ by
    have hy : y = codeInputSeq C m k e := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    dsimp only [recov, Z, Ybad]
    by_cases he : e ∈ G
    · simp only [he, decide_true, ↓reduceIte]; rw [hy, hconst m e he]
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  -- Hence `H_2(E^N | (M, (Z, Ybad))) ≤ H_2(E^N | Y^N)`.
  have hcond_le : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
      (fun z ↦ (z.1, (Z z, Ybad z))) ≤
      InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) := by
    have hmap : P.map (fun z ↦ (z.2.2.1, z.2.2.2)) =
        P.map (fun z ↦ (z.2.2.1, recov (z.1, (Z z, Ybad z)))) := by
      ext p; simp only [PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases hP : P z = 0
      · simp [hP]
      · rw [hrec_eq z hP]
    have hcomp_eq : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) =
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
          (recov ∘ fun z ↦ (z.1, (Z z, Ybad z))) := by
      rw [InformationTheory.condEntropyRVBits_def, InformationTheory.condEntropyRVBits_def, hmap]
      rfl
    rw [hcomp_eq]
    exact InformationTheory.condEntropyRVBits_le_comp_right P _ _ recov
  -- Data processing + independence `I(E^N; M) = 0` gives `I(E^N; Y^N) ≤ H_2(Z, Ybad)`.
  have hmi_le : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      (fun _ ↦ ()) ≤
      InformationTheory.entropyRVBits P Z + InformationTheory.condEntropyRVBits P Ybad Z := by
    have h1 : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
        (fun _ ↦ ()) ≤
        InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1)
          (fun z ↦ (z.1, (Z z, Ybad z))) (fun _ ↦ ()) := by
      rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right]
      have he1 : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.2.2.2, ())) =
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) :=
        InformationTheory.condEntropyRVBits_equiv_right P
          ⟨Prod.fst, fun y ↦ (y, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
      have he2 : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
            (fun z ↦ ((z.1, (Z z, Ybad z)), ())) =
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
            (fun z ↦ (z.1, (Z z, Ybad z))) :=
        InformationTheory.condEntropyRVBits_equiv_right P
          ⟨Prod.fst, fun y ↦ (y, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
      rw [he1, he2]; linarith
    have h2 : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1)
          (fun z ↦ (z.1, (Z z, Ybad z))) (fun _ ↦ ()) =
        InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) Prod.fst (fun _ ↦ ()) +
        InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (Z z, Ybad z))
          Prod.fst := by
      rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right]
      have ha : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.1, ())) =
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) Prod.fst :=
        InformationTheory.condEntropyRVBits_equiv_right P
          ⟨Prod.fst, fun m ↦ (m, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
      have hb : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
            (fun z ↦ ((z.1, (Z z, Ybad z)), ())) =
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1)
            (fun z ↦ ((Z z, Ybad z), z.1)) :=
        InformationTheory.condEntropyRVBits_equiv_right P
          ⟨fun p ↦ (p.1.2, p.1.1), fun p ↦ ((p.2, p.1), ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _
          (fun _ ↦ rfl)
      rw [ha, hb]; ring
    have hind : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) Prod.fst (fun _ ↦ ()) =
        0 := by
      rw [InformationTheory.condMutualInfoRVBits_comm]
      exact condMutualInfoRVBits_msg_state_eq_zero hM C
    have h3 : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (Z z, Ybad z))
          Prod.fst ≤ InformationTheory.entropyRVBits P (fun z ↦ (Z z, Ybad z)) := by
      rw [InformationTheory.condMutualInfoRVBits_comm,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub]
      have hc1 := InformationTheory.condEntropyRVBits_le_entropyRVBits P (fun z ↦ (Z z, Ybad z))
        Prod.fst
      have hc2 := InformationTheory.condEntropyRVBits_nonneg P (fun z ↦ (Z z, Ybad z))
        (fun z ↦ (z.2.2.1, z.1))
      linarith
    have h4 := InformationTheory.entropyRVBits_prod_eq_left P Z Ybad
    linarith
  have hHZ : InformationTheory.entropyRVBits P Z ≤ 1 := by
    simpa [Fintype.card_bool, Real.logb_self_eq_one one_lt_two] using
      InformationTheory.entropyRVBits_le_logb_card P Z
  have hHYbad : InformationTheory.condEntropyRVBits P Ybad Z ≤
      (P.map Z false).toReal * (N : ℝ) := by
    have hbd := condEntropyRVBits_le_mul_logb_card_of_const_on_true P Ybad Z (fun _ ↦ false)
      (fun z _ hz ↦ by
        have : z.2.2.1 ∈ G := of_decide_eq_true hz
        simp [Ybad, this])
    have hcard : Real.logb 2 (Fintype.card (Fin N → Bool)) = (N : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rwa [hcard] at hbd
  have hZfalse : (P.map Z false).toReal =
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure Gᶜ).toReal := by
    have hmapZ : P.map Z = (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).map
        (fun e ↦ decide (e ∈ G)) := by
      rw [show Z = (fun e ↦ decide (e ∈ G)) ∘ (fun z ↦ z.2.2.1) from rfl, ← PMF.map_comp,
        InformationTheory.CausalStateBlockCode.map_state_blockFullPMF]
    rw [hmapZ, PMF.toReal_toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun e _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ G
    · simp [he]
    · simp [he]
  have hnum : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      (fun _ ↦ ()) ≤ 1 + (N : ℝ) *
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure Gᶜ).toReal := by
    rw [hZfalse] at hHYbad
    linarith [hmi_le, hHZ, hHYbad]
  calc InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) /
        (N : ℝ)
      ≤ (1 + (N : ℝ) *
          ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure Gᶜ).toReal) /
          (N : ℝ) := div_le_div_of_nonneg_right hnum hNp.le
    _ = 1 / (N : ℝ) +
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure Gᶜ).toReal := by
        field_simp [hNp.ne']

/-- **Perfect Masking from any Age-Feasible `InterUpdatePMF`** (`isit_final.tex:176, 220`):
for any `V ∈ ageFeasibleSet c_p c_a q`, any rate `0 ≤ R ≤ V.timingRate`, and any `0 ≤ Δ_m`,
`(R, Δ_m)` is operationally masking-achievable (in particular with zero leakage `Δ_m = 0`). -/
theorem isInfBatteryMaskAchievable_of_mem_ageFeasibleSet {c_p c_a q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {V : InterUpdatePMF} (hV : V ∈ ageFeasibleSet c_p c_a q)
    (hR0 : 0 ≤ R) (hRV : R ≤ V.timingRate) (hΔ : 0 ≤ Δ_m) :
    IsInfBatteryMaskAchievable c_p c_a q R Δ_m := by
  classical
  refine isInfBatteryMaskAchievable_of_eps hR0 fun ε hε ↦ ?_
  -- Truncate `V` to a finite-support age-feasible `V'`.
  obtain ⟨K, V', hK, hsupp, hV'_mem, hV'_m1, hV'_m2, hV'_rate⟩ :=
    exists_finiteSupport_interUpdatePMF_of_mem_ageFeasibleSet hV (by linarith : 0 < ε / 2)
  rcases mem_ageFeasibleSet_iff.mp hV'_mem with ⟨_, hV'_avg, hV'_causal, hV'_peak⟩
  have hV'_avg' : V'.avgAoI ≤ c_a := (V'.avgAoI_le_iff c_a).mpr hV'_avg
  have hV'_peak' : V'.peakAoI ≤ c_p := by rwa [InterUpdatePMF.peakAoI_def]
  have hcode := exists_saveAndTransmit_codebook_of_finiteSupport hq0 hq1 hK hsupp hV'_causal
    (by linarith : 0 < ε / 4)
  let trivCode : ∀ N : ℕ, InfBatteryBlockCode N 1 1 := fun N ↦
    ⟨PMF.pure 0, fun _ _ _ _ ↦ false, fun _ ↦ 0⟩
  have htriv_causal : ∀ N, IsInfBatteryCausalCode 0 (trivCode N) := fun N ↦ by
    rw [isInfBatteryCausalCode_iff]; intro _ _ _ _; simp [trivCode]
  let P_good : ℕ → Prop := fun N ↦ 0 < N ∧ 1 / (N : ℝ) ≤ ε / 2 ∧
    ∃ (M : ℕ) (hM : 0 < M) (cw : Fin M → Fin N → Bool) (G : Set (Fin N → Bool)),
      Function.Injective cw ∧
      V'.timingRate - ε / 4 ≤ Real.logb 2 M / (N : ℝ) ∧
      (∀ m : Fin M, blockPeakAoI (cw m) ≤ V'.peakAoI + ε / 4) ∧
      (∀ m : Fin M, blockAvgAoI (cw m) ≤ V'.avgAoI + ε / 4) ∧
      (∀ m : Fin M, ∀ e ∈ G, ∀ t : Fin N,
        (∑ i : Fin N with i.1 ≤ t.1, if cw m i then 1 else 0) ≤
          ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0) ∧
      (N : ℝ) * ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gᶜ).toReal ≤ ε / 4
  have hP_ev : ∀ᶠ N in atTop, P_good N := by
    have hinv : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / (N : ℝ) ≤ ε / 2 :=
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop 1, hinv, hcode] with N hN1 h1N
      ⟨M, hM, cw, G, hinj, _, hrate, hpeak, havg, hfeas, hG⟩
    exact ⟨hN1, h1N, M, hM, cw, G, hinj, hrate, hpeak, havg, hfeas, hG⟩
  -- Construct causal block codes `C N` for every `N`.
  have hex_code : ∀ N : ℕ, ∃ (M : ℕ) (hM : 0 < M) (C : InfBatteryBlockCode N M 1),
      IsInfBatteryCausalCode 0 C ∧
      (P_good N →
        C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ ε ∧
        R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
        C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ Δ_m + ε ∧
        codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε) := by
    intro N
    by_cases hP : P_good N
    · rcases hP with ⟨hNpos, h1N, M, hM, cw, G, hinj, hrate, hpeak, havg, hfeas, hG⟩
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      let dec : (Fin N → Bool) → Fin M := fun y ↦
        if h : ∃ m : Fin M, cw m = y then h.choose else ⟨0, hM⟩
      have hdec_cw : ∀ m : Fin M, dec (cw m) = m := fun m ↦ by
        have hex : ∃ m' : Fin M, cw m' = cw m := ⟨m, rfl⟩
        simp only [dec, hex, ↓reduceDIte]; exact hinj hex.choose_spec
      let C : InfBatteryBlockCode N M 1 :=
        ⟨PMF.pure 0, fun t m _ h ↦ causalClip (fun t' _ ↦ cw m t') t h, dec⟩
      have hC_causal : IsInfBatteryCausalCode 0 C := by
        rw [isInfBatteryCausalCode_iff]; intro m k e t
        have hseq : ∀ i : Fin N,
            codeInputSeq C m k e i = causalClipAux (fun t' _ ↦ cw m t') e i.1 :=
          fun i ↦ by rw [codeInputSeq_apply]; exact causalClip_statePrefix _ e i
        simp_rw [hseq, zero_add]
        have hL : (∑ i : Fin N with i ≤ t,
              if causalClipAux (fun t' _ ↦ cw m t') e i.1 then 1 else 0) =
            ∑ j ∈ Finset.range (t.1 + 1),
              if causalClipAux (fun t' _ ↦ cw m t') e j then 1 else 0 :=
          Finset.sum_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        have hR : (∑ i : Fin N with i ≤ t, if e i then 1 else 0) =
            ∑ j ∈ Finset.range (t.1 + 1), extBoolBlock e j :=
          Finset.sum_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
            (fun i _ ↦ by simp [extBoolBlock_apply, i.2])
        rw [hL, hR]
        exact sum_causalClipAux_le _ e (t.1 + 1)
      have hC_good : ∀ m : Fin M, ∀ e ∈ G, codeInputSeq C m 0 e = cw m := fun m e he ↦ by
        funext i; rw [codeInputSeq_apply]
        change causalClip (fun t' _ ↦ cw m t') i (InformationTheory.statePrefix i e) = cw m i
        rw [causalClip_statePrefix]
        exact causalClipAux_eq_want_of_feasible (fun t' _ ↦ cw m t') e (hfeas m e he) i
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hGc_le : ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
          Gᶜ).toReal ≤ ε / 4 :=
        (le_mul_of_one_le_left ENNReal.toReal_nonneg hNge1).trans hG
      let PF := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
      have hprob_Gc : (PF.toOuterMeasure {z | z.2.2.1 ∈ Gᶜ}).toReal =
          ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
            Gᶜ).toReal := by
        rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype,
          ← InformationTheory.CausalStateBlockCode.map_state_blockFullPMF
            (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM C]
        have hsum : ∀ f : (Fin N → Bool) → ℝ,
            ∑ z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool), (PF z).toReal * f z.2.2.1 =
              ∑ e : Fin N → Bool, (PF.map (fun z ↦ z.2.2.1) e).toReal * f e := fun f ↦ by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun z ↦ z.2.2.1)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hme : (PF.map (fun z ↦ z.2.2.1) e).toReal =
              ∑ z with z.2.2.1 = e, (PF z).toReal := by
            have heq : PF.map (fun z ↦ z.2.2.1) e = ∑ z with z.2.2.1 = e, PF z := by
              rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
              exact Finset.sum_congr rfl fun z _ ↦ by
                by_cases h : z.2.2.1 = e <;> [simp [h]; simp [h, Ne.symm h]]
            rw [heq, ENNReal.toReal_sum fun z _ ↦ PF.apply_ne_top z]
          rw [hme, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
        have h1 := hsum (Gᶜ.indicator (fun _ ↦ (1 : ℝ)))
        have hL : ∑ z, ({z | z.2.2.1 ∈ Gᶜ} : Set _).indicator (fun a ↦ (PF a).toReal) z =
            ∑ z, (PF z).toReal * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) z.2.2.1 :=
          Finset.sum_congr rfl fun z _ ↦ by
            by_cases h : z.2.2.1 ∈ Gᶜ <;>
              simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one, mul_zero]
        have hR : ∑ e, Gᶜ.indicator (fun a ↦ (PF.map (fun z ↦ z.2.2.1) a).toReal) e =
            ∑ e, (PF.map (fun z ↦ z.2.2.1) e).toReal * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) e :=
          Finset.sum_congr rfl fun e _ ↦ by
            by_cases h : e ∈ Gᶜ <;> simp only [Set.indicator, h, ↓reduceIte, mul_one, mul_zero]
        rw [hL, hR, h1]
      have herr_le : C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
          ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
            Gᶜ).toReal := by
        rw [InformationTheory.CausalStateBlockCode.blockAvgError_def, ← hprob_Gc,
          PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype]
        refine Finset.sum_le_sum fun ⟨m, k, e, y⟩ _ ↦ ?_
        change ({z | C.decoder z.2.2.2 ≠ z.1} : Set _).indicator (fun z ↦ (PF z).toReal)
            (m, k, e, y) ≤
          ({z | z.2.2.1 ∈ Gᶜ} : Set _).indicator (fun z ↦ (PF z).toReal) (m, k, e, y)
        by_cases hP0 : PF (m, k, e, y) = 0
        · simp only [Set.indicator, hP0, ENNReal.toReal_zero, ite_self, le_rfl]
        · have hy : y = codeInputSeq C m k e := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
          have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
          by_cases he : e ∈ G
          · have hdec_eq : C.decoder y = m := by rw [hy, hC_good m e he]; exact hdec_cw m
            simp only [Set.indicator, Set.mem_ofPred_eq, ne_eq, hdec_eq, not_true_eq_false,
              ↓reduceIte, Set.mem_compl_iff, he, le_rfl]
          · have hmem : e ∈ Gᶜ := he
            simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ↓reduceIte]
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hmask_le := blockESUReduction_le_of_const_on_goodEvent (q := q) hNpos hM C cw G hC_good
      have hPF_sum : ∑ z, (PF z).toReal = 1 := by
        have h1 : ∑ z, PF z = 1 := by simpa [tsum_fintype] using PF.tsum_coe
        rw [← ENNReal.toReal_sum fun z _ ↦ PF.apply_ne_top z, h1, ENNReal.toReal_one]
      let pGc := ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gᶜ).toReal
      have hPF_Gc_sum : ∑ z, (PF z).toReal * (if z.2.2.1 ∈ Gᶜ then (1 : ℝ) else 0) = pGc := by
        dsimp only [pGc]; rw [← hprob_Gc, PMF.toReal_toOuterMeasure_apply_fintype]
        exact Finset.sum_congr rfl fun z _ ↦ by
          by_cases h : z.2.2.1 ∈ Gᶜ <;>
            simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one, mul_zero]
      have hexp_bound : ∀ (F : (Fin N → Bool) → ℝ) (B : ℝ), 0 ≤ B →
          (∀ m : Fin M, F (cw m) ≤ B) → (∀ y : Fin N → Bool, F y ≤ (N : ℝ)) →
          ∑ z, (PF z).toReal * F z.2.2.2 ≤ B + (N : ℝ) * pGc := fun F B hB hFg hFall ↦ by
        have hterm : ∀ z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool),
            (PF z).toReal * F z.2.2.2 ≤ (PF z).toReal * B +
              (PF z).toReal * (if z.2.2.1 ∈ Gᶜ then (N : ℝ) else 0) := fun ⟨m, k, e, y⟩ ↦ by
          by_cases hP0 : PF (m, k, e, y) = 0
          · simp [hP0]
          · have hy : y = codeInputSeq C m k e := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
            have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
            by_cases he : e ∈ G
            · have hnot : ¬(e ∈ Gᶜ) := by simp [he]
              simp only [hnot, ↓reduceIte, mul_zero, add_zero, hy.trans (hC_good m e he)]
              exact mul_le_mul_of_nonneg_left (hFg m) ENNReal.toReal_nonneg
            · have hmem : e ∈ Gᶜ := he; simp only [hmem, ↓reduceIte]
              have h1 := mul_le_mul_of_nonneg_left (hFall y)
                (ENNReal.toReal_nonneg (a := PF (m, 0, e, y)))
              have h2 : 0 ≤ (PF (m, 0, e, y)).toReal * B := mul_nonneg ENNReal.toReal_nonneg hB
              linarith
        calc ∑ z, (PF z).toReal * F z.2.2.2
            ≤ ∑ z, ((PF z).toReal * B +
                (PF z).toReal * (if z.2.2.1 ∈ Gᶜ then (N : ℝ) else 0)) :=
              Finset.sum_le_sum fun z _ ↦ hterm z
          _ = B + (N : ℝ) * pGc := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPF_sum, one_mul]
              congr 1; rw [← hPF_Gc_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ ↦ by
                by_cases h : z.2.2.1 ∈ Gᶜ <;> simp [h, mul_comm]
      have hcode_peak : codePeakAoI q hM C ≤ c_p + ε := by
        rw [codePeakAoI_def]
        have hB : 0 ≤ V'.peakAoI + ε / 4 := by
          rw [InterUpdatePMF.peakAoI_def]; linarith [V'.firstMoment_pos]
        have hbd := hexp_bound blockPeakAoI (V'.peakAoI + ε / 4) hB hpeak fun y ↦ by
          rw [blockPeakAoI_def]
          exact div_le_self hNp.le (by exact_mod_cast one_le_blockUpdateCount y)
        linarith [hbd, hV'_peak', hG]
      have hcode_avg : codeAvgAoI q hM C ≤ c_a + ε := by
        rw [codeAvgAoI_def]
        have hB : 0 ≤ V'.avgAoI + ε / 4 := by
          have h2 : 0 ≤ V'.secondMoment := by
            rw [InterUpdatePMF.secondMoment_def]
            exact tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
          rw [InterUpdatePMF.avgAoI_def]
          exact add_nonneg (div_nonneg h2 (by linarith [V'.firstMoment_pos])) (by positivity)
        have hbd := hexp_bound blockAvgAoI (V'.avgAoI + ε / 4) hB havg fun y ↦ by
          rw [blockAvgAoI_def]
          have hsum : ∑ t : Fin N, (blockPrevAge y t : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) :=
            calc ∑ t : Fin N, (blockPrevAge y t : ℝ)
                ≤ ∑ _t : Fin N, ((N : ℝ) - 1) := Finset.sum_le_sum fun t _ ↦ by
                  have hcast : (blockPrevAge y t : ℝ) + 1 ≤ (N : ℝ) := by
                    exact_mod_cast blockPrevAge_lt y t
                  linarith
              _ = (N : ℝ) * ((N : ℝ) - 1) := by simp [Finset.sum_const]; ring
          have hdiv := div_le_div_of_nonneg_right hsum hNp.le
          rw [mul_div_cancel_left₀ _ hNp.ne'] at hdiv; linarith
        linarith [hbd, hV'_avg', hG]
      exact ⟨M, hM, C, hC_causal, fun _ ↦
        ⟨by linarith [herr_le, hGc_le], by linarith [hRV, hV'_rate, hrate],
         by linarith [hmask_le, h1N, hGc_le, hΔ], hcode_peak, hcode_avg⟩⟩
    · exact ⟨1, Nat.one_pos, trivCode N, htriv_causal N, fun h ↦ absurd h hP⟩
  choose M hM C hC hprop using hex_code
  exact ⟨M, fun _ ↦ 1, hM, C, hC, hP_ev.mono fun N hPN ↦ hprop N hPN⟩

/-- **Perfect Masking Region Achievability** (`isit_final.tex:176`): every point `(R, Δ_m)` in
`InInfBatteryMaskRegion c_p c_a q` (in particular `(ageConstrainedCapacity c_p c_a q, 0)`) is
operationally masking-achievable under infinite battery. -/
theorem isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion {c_p c_a q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hca : minAvgAoIInf q ≤ c_a) (hcp : 1 / q ≤ c_p)
    (hmem : InInfBatteryMaskRegion c_p c_a q R Δ_m) :
    IsInfBatteryMaskAchievable c_p c_a q R Δ_m := by
  rcases inInfBatteryMaskRegion_iff.mp hmem with ⟨hR0, hRC, hΔ0⟩
  refine isInfBatteryMaskAchievable_of_eps hR0 fun ε hε ↦ ?_
  have hne : (ageFeasibleSet c_p c_a q).Nonempty :=
    (ageFeasibleSet_nonempty_iff hq0 hq1).mpr ⟨hca, hcp⟩
  have hlt : ageConstrainedCapacity c_p c_a q - ε / 2 < ageConstrainedCapacity c_p c_a q := by
    linarith
  rw [ageConstrainedCapacity_def] at hlt hRC
  obtain ⟨r, ⟨V, hV, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
  let R' := min R V.timingRate
  have hR'0 : 0 ≤ R' := le_min hR0 V.timingRate_nonneg
  have hR'V : R' ≤ V.timingRate := min_le_right _ _
  have hach := isInfBatteryMaskAchievable_of_mem_ageFeasibleSet hq0 hq1 hV hR'0 hR'V hΔ0
  rw [isInfBatteryMaskAchievable_def] at hach
  rcases hach with ⟨_, M, K, hM, C, hC, herr, hlim⟩
  refine ⟨M, K, hM, C, hC, ?_⟩
  filter_upwards [herr.eventually (gt_mem_nhds hε), hlim (ε / 2) (by linarith)] with
    N herrN ⟨hRN, hmaskN, hpeakN, havgN⟩
  have hR_sub : R - ε ≤ R' - ε / 2 := by
    dsimp only [R']
    rcases le_total R V.timingRate with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith [hRC, hr]
  exact ⟨herrN.le, hR_sub.trans hRN, by linarith, by linarith, by linarith⟩

/-- **Theorem 1** (`isit_final.tex:139-147`, Eq. (9)): operational rate characterization for the
noiseless infinite-battery energy harvesting channel under peak AoI constraint `c_p` and average
AoI constraint `c_a`: `IsInfBatteryRateAchievable c_p c_a q R` iff
`R ≤ ageConstrainedCapacity c_p c_a q`. -/
theorem isInfBatteryRateAchievable_iff {c_p c_a q R : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hca : minAvgAoIInf q ≤ c_a) (hcp : 1 / q ≤ c_p) (hR : 0 ≤ R) :
    IsInfBatteryRateAchievable c_p c_a q R ↔ R ≤ ageConstrainedCapacity c_p c_a q := by
  constructor
  · exact rate_le_ageConstrainedCapacity_of_isInfBatteryRateAchievable hq0 hq1
  · intro hRC
    have hmask := isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion hq0 hq1 hca hcp
      (inInfBatteryMaskRegion_iff.mpr ⟨hR, hRC, le_rfl⟩)
    rw [isInfBatteryMaskAchievable_def] at hmask
    rw [isInfBatteryRateAchievable_def]
    rcases hmask with ⟨hR0, M, K, hM, C, hC, herr, hlim⟩
    exact ⟨hR0, M, K, hM, C, hC, herr, fun δ hδ ↦
      (hlim δ hδ).mono fun _ ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩⟩

/-- **Section III-D Perfect Masking for Wait-and-Transmit Policies** (`isit_final.tex:220`):
any energy-causal wait-and-transmit inter-update policy `waitAndTransmitPMF ω hω g hg0 hg1`
satisfying the peak and average AoI constraints achieves its timing rate with zero state leakage
(`Δ_m = 0`). -/
theorem waitAndTransmitPMF_maskAchievable {ω : ℕ} (hω : 1 ≤ ω) {g q c_p c_a : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcausal : 1 / q ≤ (ω : ℝ) - 1 + 1 / g)
    (hpeak : (ω : ℝ) - 1 + 1 / g ≤ c_p)
    (havg : (waitAndTransmitPMF ω hω g hg0 hg1).avgAoI ≤ c_a) :
    IsInfBatteryMaskAchievable c_p c_a q (waitAndTransmitPMF ω hω g hg0 hg1).timingRate 0 := by
  have hmem : waitAndTransmitPMF ω hω g hg0 hg1 ∈ ageFeasibleSet c_p c_a q := by
    rw [mem_ageFeasibleSet_iff, ← (waitAndTransmitPMF ω hω g hg0 hg1).avgAoI_le_iff,
      firstMoment_waitAndTransmitPMF]
    exact ⟨hq0, havg, hcausal, hpeak⟩
  exact isInfBatteryMaskAchievable_of_mem_ageFeasibleSet hq0 hq1 hmem
    (waitAndTransmitPMF ω hω g hg0 hg1).timingRate_nonneg le_rfl le_rfl

/-- **Section III-D Perfect Masking for Zero-Wait Policies** (`isit_final.tex:220`):
any zero-wait geometric policy `zeroWaitPMF g hg0 hg1` with `g ∈ zeroWaitFeasibleG c_p c_a q`
achieves rate `realBinaryEntropyBits g` with zero state leakage (`Δ_m = 0`). -/
theorem zeroWaitPMF_maskAchievable {g q c_p c_a : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcp : 0 < c_p) (hca : 0 < c_a) (hmem : g ∈ zeroWaitFeasibleG c_p c_a q) :
    IsInfBatteryMaskAchievable c_p c_a q (InformationTheory.realBinaryEntropyBits g) 0 := by
  have hcon := (mem_zeroWaitFeasibleG_iff_constraints hg0 hg1 hq0 hcp hca).mp hmem
  have hV : zeroWaitPMF g hg0 hg1 ∈ ageFeasibleSet c_p c_a q := by
    rw [mem_ageFeasibleSet_iff, ← (zeroWaitPMF g hg0 hg1).avgAoI_le_iff]
    exact ⟨hq0, hcon.2, hcon.1.1, hcon.1.2⟩
  rw [← timingRate_zeroWaitPMF g hg0 hg1]
  exact isInfBatteryMaskAchievable_of_mem_ageFeasibleSet hq0 hq1 hV
    (zeroWaitPMF g hg0 hg1).timingRate_nonneg le_rfl le_rfl

end MaskingAndTheorem1

end Papers.arxiv_2202_11682

end
