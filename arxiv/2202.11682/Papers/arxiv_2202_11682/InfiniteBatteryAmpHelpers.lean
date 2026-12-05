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

public import Papers.arxiv_2202_11682.InfiniteBatteryCoding

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import Papers.arxiv_2202_11682.RenewalAoI

/-!
# State Amplification Converse and Bits-Fano Inequalities

Operational converse of Theorem 2 (`inInfBatteryAmpRegion_of_isInfBatteryAmpAchievable`,
Section III-B, Eq. (11)), message-state independence (`condMutualInfoRVBits_msg_state_eq_zero`),
and finite-alphabet Fano/conditional-entropy bounds in bits. All theorems are proved under standard
Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

/-! ### 1. Theorem 2 Converse -/

section Theorem2Converse

/-- Conditional entropy upper bound when `Y` is constant on the `Z = true` fiber:
`H_2(Y | Z) ≤ P(Z = false) * log_2 |α|`. -/
lemma condEntropyRVBits_le_mul_logb_card_of_const_on_true {Ω α : Type*}
    [Finite Ω] [Fintype α] (P : PMF Ω) (Y : Ω → α) (Z : Ω → Bool)
    (c : α) (hconst : ∀ ω, P ω ≠ 0 → Z ω = true → Y ω = c) :
    InformationTheory.condEntropyRVBits P Y Z ≤
      (P.map Z false).toReal * Real.logb 2 (Fintype.card α) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have : Nonempty α := ⟨c⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [InformationTheory.condEntropyRVBits_def, InformationTheory.pmfCondEntropyReal_def,
    Real.logb, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  let Q := P.map fun ω ↦ (Y ω, Z ω)
  have hQsnd : Q.map Prod.snd = P.map Z := by rw [PMF.map_comp]; rfl
  rw [Fintype.sum_bool, hQsnd]
  -- On the `Z = true` fiber, every `a ≠ c` has `Q (a, true) = 0`, so the fiber contributes `0`.
  have htrue_zero : ∑ a : α, (Q (a, true)).toReal *
      Real.log ((P.map Z true).toReal / (Q (a, true)).toReal) = 0 := by
    have hne : ∀ a : α, a ≠ c → Q (a, true) = 0 := fun a ha ↦ by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hP : P ω = 0
      · simp [hP]
      · split_ifs with heq
        · rcases Prod.mk.inj heq with ⟨hy, hz⟩
          exact absurd (hy.trans (hconst ω hP hz.symm)) ha
        · rfl
    rw [Finset.sum_eq_single c (fun a _ ha ↦ by rw [hne a ha]; simp)
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    have hQc : Q (c, true) = P.map Z true := by
      have h1 : P.map Z true = ∑ a : α, Q (a, true) := by
        rw [← hQsnd, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ ↦ by simp
      rw [h1, Finset.sum_eq_single c (fun a _ ha ↦ hne a ha)
        (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    rw [hQc]; simp
  rw [htrue_zero, zero_add]
  -- On the `Z = false` fiber, Jensen's inequality on `log` gives `≤ P(Z = false) * log |α|`.
  let pf := (P.map Z false).toReal
  have hpf_nn : 0 ≤ pf := ENNReal.toReal_nonneg
  have hsum_f : ∑ a : α, (Q (a, false)).toReal = pf := by
    have h1 : P.map Z false = ∑ a : α, Q (a, false) := by
      rw [← hQsnd, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [show pf = (P.map Z false).toReal from rfl, h1,
      ENNReal.toReal_sum fun a _ ↦ Q.apply_ne_top _]
  rcases hpf_nn.eq_or_lt with hpf0 | hpf_pos
  · have hzero : ∀ a : α, (Q (a, false)).toReal = 0 := fun a ↦ by
      have hle : (Q (a, false)).toReal ≤ pf :=
        hsum_f ▸ Finset.single_le_sum (f := fun b ↦ (Q (b, false)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
      linarith [ENNReal.toReal_nonneg (a := Q (a, false))]
    have hlhs : ∑ a : α, (Q (a, false)).toReal * Real.log (pf / (Q (a, false)).toReal) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hzero a, zero_mul]
    rw [show (P.map Z false).toReal = pf from rfl, hlhs, ← hpf0, zero_mul]
  · -- Normalize `w a = (Q (a, false)).toReal / pf`; use `Real.concaveOn_negMulLog`.
    let w : α → ℝ := fun a ↦ (Q (a, false)).toReal / pf
    have hw_nn : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ w a := fun a _ ↦
      div_nonneg ENNReal.toReal_nonneg hpf_pos.le
    have hw_sum : ∑ a ∈ (Finset.univ : Finset α), w a = 1 := by
      simp only [w, ← Finset.sum_div, hsum_f, div_self hpf_pos.ne']
    have hterm : ∑ a : α, (Q (a, false)).toReal * Real.log (pf / (Q (a, false)).toReal) =
        pf * ∑ a : α, Real.negMulLog (w a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases (ENNReal.toReal_nonneg (a := Q (a, false))).eq_or_lt with h0 | hpos
      · simp [w, ← h0]
      · simp only [Real.negMulLog, w]
        rw [Real.log_div hpos.ne' hpf_pos.ne', Real.log_div hpf_pos.ne' hpos.ne']
        field_simp [hpf_pos.ne']; ring
    rw [show (P.map Z false).toReal = pf from rfl, hterm]
    refine mul_le_mul_of_nonneg_left ?_ hpf_pos.le
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset α))
      (w := fun _ ↦ (1 : ℝ) / (Fintype.card α : ℝ))
      (p := w)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne'])
      hw_nn
    simp only [smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_one] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hcard_pos.le
    rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul, Real.negMulLog, one_div,
      Real.log_inv] at hmul
    have hrew : (Fintype.card α : ℝ) * (-((Fintype.card α : ℝ)⁻¹ * -Real.log (Fintype.card α))) =
        Real.log (Fintype.card α) := by field_simp [hcard_pos.ne']
    linarith

/-- Independence of message `M` and state `E^N` under `C.blockFullPMF`:
`I(M; E^N) = 0`. -/
lemma condMutualInfoRVBits_msg_state_eq_zero {q : ℝ} {N M K : ℕ} (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) :
    InformationTheory.condMutualInfoRVBits
      (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM)
      Prod.fst (fun z ↦ z.2.2.1) (fun _ ↦ ()) = 0 := by
  classical
  let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
    InformationTheory.condEntropyRVBits_unit_right]
  suffices h : InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ (z.2.2.1, ())) =
      InformationTheory.entropyRVBits P Prod.fst by linarith
  have heq : InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ (z.2.2.1, ())) =
      InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.1) :=
    InformationTheory.condEntropyRVBits_equiv_right P
      ⟨Prod.fst, fun e ↦ (e, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
  rw [heq, InformationTheory.condEntropyRVBits_eq_entropyRVBits_iff]
  intro m e
  rw [InformationTheory.CausalStateBlockCode.map_msg_blockFullPMF,
    InformationTheory.CausalStateBlockCode.map_state_blockFullPMF]
  have h1 : (P.map fun z ↦ (z.1, z.2.2.1)) (m, e) =
      ∑ k : Fin K, ∑ y : Fin N → Bool, P (m, k, e, y) := by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Prod.ext_iff, Ne.symm hm']) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single e (fun e' _ he' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Prod.ext_iff, Ne.symm he']) (fun he ↦ absurd (Finset.mem_univ e) he)]
    simp
  rw [h1]
  have hsum_y : ∀ k : Fin K, ∑ y : Fin N → Bool, P (m, k, e, y) =
      (M : ℝ≥0∞)⁻¹ * C.pK k * ∏ t : Fin N, InformationTheory.bernoulliPMF q (e t) := fun k ↦ by
    rw [Finset.sum_eq_single (codeInputSeq C m k e)
      (fun y _ hy ↦ by
        by_contra hne
        exact hy (eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hne))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [InformationTheory.CausalStateBlockCode.blockFullPMF_apply]
    have hprod1 : ∏ t : Fin N, noiselessBinaryChannel
        (C.encoder t m k (InformationTheory.statePrefix t e)) (e t)
        (codeInputSeq C m k e t) = 1 :=
      Finset.prod_eq_one fun t _ ↦ by simp [noiselessBinaryChannel_def, codeInputSeq_apply]
    rw [hprod1, mul_one]
  simp_rw [hsum_y, ← Finset.sum_mul, ← Finset.mul_sum]
  have hpK : ∑ k : Fin K, C.pK k = 1 := by simpa [tsum_fintype] using C.pK.tsum_coe
  rw [hpK, mul_one, PMF.pi_apply]
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  simp [PMF.uniformFintype_apply]


/-- Independence sum-rate inequality under `C.blockFullPMF`: since message `M` and state `E^N` are
independent (`I_2(M; E^N) = 0`), `I_2(M; Y^N) + I_2(E^N; Y^N) ≤ H_2(Y^N)`. -/
private lemma add_condMutualInfoRVBits_msg_state_le_entropy_output {q : ℝ} {N M K : ℕ}
    (hM : 0 < M) (C : InfBatteryBlockCode N M K) :
    let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
    InformationTheory.condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) +
      InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
      InformationTheory.entropyRVBits P (fun z ↦ z.2.2.2) := by
  intro P
  have hind := condMutualInfoRVBits_msg_state_eq_zero (q := q) hM C
  have hME_eq : InformationTheory.entropyRVBits P (fun z ↦ (z.1, z.2.2.1)) =
      InformationTheory.entropyRVBits P Prod.fst +
        InformationTheory.entropyRVBits P (fun z ↦ z.2.2.1) := by
    rw [InformationTheory.condMutualInfoRVBits_of_subsingleton_cond] at hind
    linarith
  have hcond_sub : InformationTheory.condEntropyRVBits P (fun z ↦ (z.1, z.2.2.1))
        (fun z ↦ z.2.2.2) ≤
      InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) +
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) := by
    rw [InformationTheory.condEntropyRVBits_prod_left]
    have hle := InformationTheory.condEntropyRVBits_prod_right_le P Prod.fst (fun z ↦ z.2.2.1)
      (fun z ↦ z.2.2.2)
    linarith
  have hmi1 : InformationTheory.condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) =
      InformationTheory.entropyRVBits P Prod.fst -
        InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by
    rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
      InformationTheory.condEntropyRVBits_unit_right]
    congr 1
    exact InformationTheory.condEntropyRVBits_equiv_right P
      ⟨Prod.fst, fun y ↦ (y, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
  have hmi2 : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
        (fun _ ↦ ()) =
      InformationTheory.entropyRVBits P (fun z ↦ z.2.2.1) -
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) := by
    rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
      InformationTheory.condEntropyRVBits_unit_right]
    congr 1
    exact InformationTheory.condEntropyRVBits_equiv_right P
      ⟨Prod.fst, fun y ↦ (y, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
  have hjoint : InformationTheory.entropyRVBits P (fun z ↦ (z.1, z.2.2.1)) -
        InformationTheory.condEntropyRVBits P (fun z ↦ (z.1, z.2.2.1)) (fun z ↦ z.2.2.2) ≤
      InformationTheory.entropyRVBits P (fun z ↦ z.2.2.2) := by
    have h1 := InformationTheory.entropyRVBits_prod_eq_right P (fun z ↦ (z.1, z.2.2.1))
      (fun z ↦ z.2.2.2)
    have h2 := InformationTheory.entropyRVBits_prod_eq_left P (fun z ↦ (z.1, z.2.2.1))
      (fun z ↦ z.2.2.2)
    have hnn := InformationTheory.condEntropyRVBits_nonneg P (fun z ↦ z.2.2.2)
      (fun z ↦ (z.1, z.2.2.1))
    linarith
  linarith

/-- **Theorem 2 Converse** (`isit_final.tex:162-168`, Eq. (11)): every operationally achievable
state-amplification pair `(R, Δ_a)` lies in `InInfBatteryAmpRegion c_p c_a q`. -/
theorem inInfBatteryAmpRegion_of_isInfBatteryAmpAchievable {c_p c_a q R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hach : IsInfBatteryAmpAchievable c_p c_a q R Δ_a) :
    InInfBatteryAmpRegion c_p c_a q R Δ_a := by
  rw [isInfBatteryAmpAchievable_def] at hach
  rcases hach with ⟨hR0, hΔ0, M, K, hM, C, hC, herr, hlim⟩
  rw [inInfBatteryAmpRegion_iff]
  refine ⟨hR0, hΔ0, ?_, ?_⟩
  · -- `Δ_a ≤ H_b(q)` from `blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits`.
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := (hlim δ hδ).exists
    have hbd := blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits hq0.le hq1
      noiselessBinaryChannel (hM N) (C N)
    linarith [hN.2.1, hbd]
  · -- `R + Δ_a ≤ ageConstrainedCapacity c_p c_a q` via empirical hazard + upper semicontinuity.
    have hbound : ∀ δ > 0, R + Δ_a ≤ ageConstrainedCapacity (c_p + δ) (c_a + δ) q + 2 * δ := by
      intro δ hδ
      let errSeq : ℕ → ℝ := fun N ↦
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)
      let rem : ℕ → ℝ := fun N ↦ 2 / (N : ℝ) + errSeq N * ((1 + 1 / (N : ℝ)) / (1 - errSeq N))
      have hinv_t : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hq'_t : Tendsto (fun N : ℕ ↦ q + 1 / (N : ℝ)) atTop (𝓝 q) := by
        simpa using tendsto_const_nhds.add hinv_t
      have hrem_t : Tendsto rem atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [rem] using h1.add (by
          simpa using herr.mul ((tendsto_const_nhds.add hinv_t).div
            (tendsto_const_nhds.sub herr) (by norm_num)))
      have hmain := ageConstrainedCapacity_upperSemicontinuous (c_p := c_p + δ) (c_a := c_a + δ)
        (q := q) hq0 (c_p' := fun _ ↦ c_p + δ) (c_a' := fun _ ↦ c_a + δ)
        (q' := fun N ↦ q + 1 / (N : ℝ)) (δ := rem) tendsto_const_nhds tendsto_const_nhds hq'_t
        hrem_t (R := R + Δ_a - 2 * δ) ?_
      · linarith
      · filter_upwards [hlim δ hδ, herr.eventually (gt_mem_nhds zero_lt_one),
          eventually_ge_atTop 1] with N ⟨hR_N, hΔ_N, hpeak_N, havg_N⟩ herr_lt hN1
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        let PN := (C N).blockFullPMF (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)
        obtain ⟨V, hV_q, hV_p, hV_a, hV_H⟩ :=
          exists_interUpdatePMF_of_infBatteryCausalCode hN1 (hM N) hq0 hq1 (C N) (hC N)
        have hV_mem : V ∈ ageFeasibleSet (c_p + δ) (c_a + δ) (q + 1 / (N : ℝ)) := by
          rw [mem_ageFeasibleSet_iff, ← V.avgAoI_le_iff]
          exact ⟨by positivity, hV_a.le.trans havg_N, by simpa using hV_q, hV_p.trans hpeak_N⟩
        have hcap := timingRate_le_ageConstrainedCapacity hV_mem
        have hfano := (C N).one_sub_blockAvgError_mul_logb_le
          (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)
        have hESU_eq : (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
              noiselessBinaryChannel (hM N) =
            InformationTheory.condMutualInfoRVBits PN (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
              (fun _ ↦ ()) / (N : ℝ) := by
          rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def,
            InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def]
          congr 1
          simp only [InformationTheory.condMutualInfoRVBits_def,
            InformationTheory.condEntropyRVBits_def, PMF.map_comp]
          rfl
        have hsum_mi := add_condMutualInfoRVBits_msg_state_le_entropy_output (q := q) (hM N) (C N)
        have herr_bd : errSeq N * Real.logb 2 (M N) / (N : ℝ) ≤
            errSeq N * ((1 + 1 / (N : ℝ)) / (1 - errSeq N)) := by
          simpa only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using
            (C N).blockAvgError_mul_logb_div_le hN1 (hM N)
              (InformationTheory.bernoulliPMF q) noiselessBinaryChannel herr_lt
        have hdiv : (1 - errSeq N) * (Real.logb 2 (M N) / (N : ℝ)) +
            (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
              noiselessBinaryChannel (hM N) ≤
            V.timingRate + 2 / (N : ℝ) := by
          rw [hESU_eq]
          have h1 : ((1 - errSeq N) * Real.logb 2 (M N) +
              InformationTheory.condMutualInfoRVBits PN (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
                (fun _ ↦ ())) / (N : ℝ) ≤
              (InformationTheory.entropyRVBits PN (fun z ↦ z.2.2.2) + 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hNpos.le
          rw [add_div, mul_div_assoc, add_div] at h1
          linarith [h1, hV_H, show (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
        have hsplit : Real.logb 2 (M N) / (N : ℝ) =
            (1 - errSeq N) * (Real.logb 2 (M N) / (N : ℝ)) +
              errSeq N * Real.logb 2 (M N) / (N : ℝ) := by ring
        dsimp only [rem]; linarith
    exact ageConstrainedCapacity_upperSemicontinuous (c_p := c_p) (c_a := c_a) (q := q) hq0
      (c_p' := fun n ↦ c_p + 1 / ((n : ℝ) + 1)) (c_a' := fun n ↦ c_a + 1 / ((n : ℝ) + 1))
      (q' := fun _ ↦ q) (δ := fun n ↦ 2 * (1 / ((n : ℝ) + 1)))
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      (Eventually.of_forall fun n ↦ hbound (1 / ((n : ℝ) + 1)) (by positivity))

end Theorem2Converse

/-! ### 2. Bits Fano Inequality, Hamming-Weight Compression, and Concatenation Helpers -/

section AmpHelpers

/-- Elementary Fano inequality in bits: for any finite `α` (`[Nonempty α]`), `β`, and estimator
`g : β → α`, `H_2(U | V) ≤ 1 + P(g(V) ≠ U) * log_2 |α|`. -/
lemma condEntropyRVBits_le_one_add_mul_logb_card {Ω α β : Type*}
    [Finite Ω] [Fintype α] [Nonempty α] [Fintype β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (g : β → α) :
    InformationTheory.condEntropyRVBits P U V ≤
      1 + (P.toOuterMeasure {ω | g (V ω) ≠ U ω}).toReal * Real.logb 2 (Fintype.card α) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  let c₀ : α := Classical.arbitrary α
  let Z : Ω → Bool := fun ω ↦ decide (g (V ω) = U ω)
  let Uerr : Ω → α := fun ω ↦ if g (V ω) = U ω then c₀ else U ω
  let recov : (Bool × α) × β → α := fun p ↦ if p.1.1 then g p.2 else p.1.2
  have hU_eq : U = recov ∘ fun ω ↦ ((Z ω, Uerr ω), V ω) := by
    funext ω; dsimp only [Function.comp, recov, Z, Uerr]
    by_cases h : g (V ω) = U ω <;> simp [h]
  -- `H_2(U | V) ≤ H_2((U, (Z, Uerr)) | V) = H_2((Z, Uerr) | V) + H_2(U | ((Z, Uerr), V))`.
  have hle_joint : InformationTheory.condEntropyRVBits P U V ≤
      InformationTheory.condEntropyRVBits P (fun ω ↦ (U ω, (Z ω, Uerr ω))) V := by
    have hchain := InformationTheory.condEntropyRVBits_prod_left P (fun ω ↦ (Z ω, Uerr ω)) U V
    have hswap : InformationTheory.condEntropyRVBits P (fun ω ↦ (U ω, (Z ω, Uerr ω))) V =
        InformationTheory.condEntropyRVBits P (fun ω ↦ ((Z ω, Uerr ω), U ω)) V :=
      InformationTheory.condEntropyRVBits_equiv_left P (Equiv.prodComm _ _) _ _ (fun _ ↦ rfl) V
    have hnn2 := InformationTheory.condEntropyRVBits_nonneg P (fun ω ↦ (Z ω, Uerr ω))
      (fun ω ↦ (U ω, V ω))
    linarith [hchain, hswap, hnn2]
  have hzero : InformationTheory.condEntropyRVBits P U (fun ω ↦ ((Z ω, Uerr ω), V ω)) = 0 := by
    rw [hU_eq]; exact InformationTheory.condEntropyRVBits_comp_self P recov _
  have hchain2 := InformationTheory.condEntropyRVBits_prod_left P U (fun ω ↦ (Z ω, Uerr ω)) V
  have hdrop : InformationTheory.condEntropyRVBits P (fun ω ↦ (Z ω, Uerr ω)) V ≤
      InformationTheory.entropyRVBits P (fun ω ↦ (Z ω, Uerr ω)) :=
    InformationTheory.condEntropyRVBits_le_entropyRVBits P _ V
  have hprod := InformationTheory.entropyRVBits_prod_eq_left P Z Uerr
  have hHZ : InformationTheory.entropyRVBits P Z ≤ 1 := by
    simpa [Fintype.card_bool, Real.logb_self_eq_one one_lt_two] using
      InformationTheory.entropyRVBits_le_logb_card P Z
  have hHUerr : InformationTheory.condEntropyRVBits P Uerr Z ≤
      (P.map Z false).toReal * Real.logb 2 (Fintype.card α) :=
    condEntropyRVBits_le_mul_logb_card_of_const_on_true P Uerr Z c₀ fun ω _ hz ↦ by
      have : g (V ω) = U ω := of_decide_eq_true hz
      simp [Uerr, this]
  have hZfalse : (P.map Z false).toReal = (P.toOuterMeasure {ω | g (V ω) ≠ U ω}).toReal := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by
        split_ifs <;> [exact P.apply_ne_top ω; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : g (V ω) = U ω <;> simp [Z, Set.indicator, h]
  rw [hZfalse] at hHUerr
  linarith [hle_joint, hchain2, hzero, hdrop, hprod, hHZ, hHUerr]


end AmpHelpers

end Papers.arxiv_2202_11682

end
