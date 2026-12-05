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

import PaperLib.InformationTheory.Entropy.Typicality
import Papers.arxiv_2202_11682.InfiniteBatteryCycleCode
import Papers.arxiv_2202_11682.InfiniteBatterySaveAsymptotics

/-!
# Save-and-Transmit Deterministic Codebook Engine

Proof of `exists_saveAndTransmit_codebook_of_finiteSupport`, constructing injective energy-feasible
binary codebooks for any finite-support energy-causal inter-update distribution `V` with vanishing
energy-outage probability and asymptotically optimal rate, peak AoI, and average AoI.

All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section SaveAndTransmitEngine

private lemma exists_saveAndTransmit_codebook_at_N {q : ℝ} (hq0 : 0 < q)
    {V : InterUpdatePMF} {K : ℕ} (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0)
    (hV_causal : 1 / q ≤ V.firstMoment) {ε δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    {K_pad N n : ℕ} (hKpad_pos : 0 < K_pad) (hKpad_ge : 1 / q ≤ (K_pad : ℝ))
    (hr4 : 4 ≤ stR N) (hn1 : 1 ≤ n)
    (hn_le_floor : (n : ℝ) ≤ ((N - stS N - 1 : ℕ) : ℝ) / ((1 + δ) * V.firstMoment))
    (hSbuf : (stNumSav N : ℝ) + 1 ≤ (q / 6) * (stS N : ℝ))
    (hrate_N : V.timingRate - ε ≤ (1 - δ) * ((n : ℝ) / (N : ℝ)) * V.entropyBits - 1 / (N : ℝ))
    (hpeak_N : (N : ℝ) / (n : ℝ) ≤ V.peakAoI + ε)
    (havg_N : ((stS N : ℝ) * (stD N : ℝ)) / (N : ℝ) +
      (1 - (1 - δ) * ((n : ℝ) / (N : ℝ)) * V.firstMoment) * ((K_pad : ℝ) + 1) ≤ ε)
    (hG_N : (N : ℝ) * ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (goodEnergyEvent q (stD N) (stNumSav N) N)ᶜ).toReal < ε)
    (htyp_N : (3 / 4 : ℝ) <
      ((PMF.pi (fun _ : Fin n ↦ finiteSupportPMF V K hsupp)).toOuterMeasure
        (InformationTheory.stronglyTypicalSet (finiteSupportPMF V K hsupp) n δ)).toReal)
    (hpref_N : ((PMF.pi (fun _ : Fin n ↦ finiteSupportPMF V K hsupp)).toOuterMeasure
        {v : Fin n → Fin K | ∃ j ≤ n,
          (cyclePrefix v j : ℝ) ≤ (j : ℝ) * V.firstMoment - (stS N : ℝ) / 6}).toReal < 1 / 4) :
    ∃ (M : ℕ) (_ : 0 < M) (cw : Fin M → Fin N → Bool) (G : Set (Fin N → Bool)),
      Function.Injective cw ∧
      (∀ m : Fin M, ∀ hN : 0 < N, cw m ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) ∧
      V.timingRate - ε ≤ Real.logb 2 M / (N : ℝ) ∧
      (∀ m : Fin M, blockPeakAoI (cw m) ≤ V.peakAoI + ε) ∧
      (∀ m : Fin M, blockAvgAoI (cw m) ≤ V.avgAoI + ε) ∧
      (∀ m : Fin M, ∀ e ∈ G, ∀ t : Fin N,
        (∑ i : Fin N with i.1 ≤ t.1, if cw m i then 1 else 0) ≤
          ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0) ∧
      (N : ℝ) * ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gᶜ).toReal ≤ ε := by
  classical
  let Vfin : PMF (Fin K) := finiteSupportPMF V K hsupp
  let μ : ℝ := V.firstMoment
  let μ2 : ℝ := V.secondMoment
  let H : ℝ := V.entropyBits
  have hμ_pos : 0 < μ := V.firstMoment_pos
  have hH_nn : 0 ≤ H := V.entropyBits_nonneg
  let d := stD N; let numSav := stNumSav N; let S := numSav * d
  have hS_eq_stS : stS N = S := stS_def N
  rw [hS_eq_stS] at hn_le_floor hSbuf havg_N hpref_N
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.one_pos (one_le_stD N)
  have hSN : S + 1 < N := by
    have h1 : S ≤ (stR N) ^ 3 := hS_eq_stS ▸ stS_le_stR_cube N
    have h2 := stR_pow_four_le N
    have h4 : (stR N) ^ 4 = stR N * (stR N) ^ 3 := by ring
    have h3 : 1 ≤ (stR N) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h43 : 4 * (stR N) ^ 3 ≤ (stR N) ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ hr4
    omega
  have hNpos : 0 < N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let A : Finset (Fin n → Fin K) := Finset.univ.filter fun v ↦
    v ∈ InformationTheory.stronglyTypicalSet Vfin n δ ∧
    ∀ j ≤ n, (j : ℝ) * μ - (S : ℝ) / 6 < (cyclePrefix v j : ℝ)
  have hA_prob : (1 / 2 : ℝ) <
      ((PMF.pi (fun _ : Fin n ↦ Vfin)).toOuterMeasure (A : Set _)).toReal := by
    let P_n := PMF.pi (fun _ : Fin n ↦ Vfin)
    let Tset := InformationTheory.stronglyTypicalSet Vfin n δ
    let Bad := {v : Fin n → Fin K | ∃ j ≤ n, (cyclePrefix v j : ℝ) ≤ (j : ℝ) * μ - (S : ℝ) / 6}
    have hsub : Tset ⊆ (A : Set _) ∪ Bad := by
      intro v hv
      by_cases hbad : v ∈ Bad
      · right; exact hbad
      · left; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A]
        refine ⟨hv, fun j hj ↦ ?_⟩
        by_contra hle; push Not at hle; exact hbad ⟨j, hj, hle⟩
    have hle : P_n.toOuterMeasure Tset ≤
        P_n.toOuterMeasure (A : Set _) + P_n.toOuterMeasure Bad := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := P_n) (s := Tset)
            MeasurableSet.of_discrete,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := P_n) (s := (A : Set _))
            MeasurableSet.of_discrete,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := P_n) (s := Bad)
            MeasurableSet.of_discrete]
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hle_r : (P_n.toOuterMeasure Tset).toReal ≤
        (P_n.toOuterMeasure (A : Set _)).toReal + (P_n.toOuterMeasure Bad).toReal := by
      have ht := P_n.toOuterMeasure_apply_ne_top
      rw [← ENNReal.toReal_add (ht _) (ht _)]
      exact (ENNReal.toReal_le_toReal (ht _) (ENNReal.add_ne_top.mpr ⟨ht _, ht _⟩)).mpr hle
    linarith [htyp_N, hpref_N, hle_r]
  have hA_pos : 0 < A.card := by
    by_contra h0; push Not at h0
    have hempty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    simp [hempty] at hA_prob; linarith
  -- Upper bound on `P(A)` via `A.card * exp(-(1 - δ) * n * H * log 2)`.
  have hA_card_lb : (1 / 2 : ℝ) ≤ (A.card : ℝ) *
      Real.exp (- (1 - δ) * (n : ℝ) * (H * Real.log 2)) := by
    let P_n := PMF.pi (fun _ : Fin n ↦ Vfin)
    have hprob_eq : (P_n.toOuterMeasure (A : Set _)).toReal = ∑ v ∈ A, (P_n v).toReal := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype,
        ← Finset.sum_subset (Finset.subset_univ A) fun v _ hv ↦ by simp [Set.indicator, hv]]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [Set.indicator, hv]
    have hsum_le : ∑ v ∈ A, (P_n v).toReal ≤
        (A.card : ℝ) * Real.exp (- (1 - δ) * (n : ℝ) * (H * Real.log 2)) := by
      have hH_eq : ∑ a : Fin K, Real.negMulLog (Vfin a).toReal = H * Real.log 2 := by
        dsimp only [H]
        rw [← finiteSupportPMF_entropyBits V K hsupp,
          div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
      calc ∑ v ∈ A, (P_n v).toReal
          ≤ ∑ _v ∈ A, Real.exp (- (1 - δ) * (n : ℝ) * (H * Real.log 2)) :=
            Finset.sum_le_sum fun v hv ↦ by
              rw [← hH_eq]
              exact toReal_pi_le_of_mem_stronglyTypicalSet Vfin (Finset.mem_filter.mp hv).2.1
        _ = (A.card : ℝ) * Real.exp (- (1 - δ) * (n : ℝ) * (H * Real.log 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    linarith [hA_prob, hprob_eq, hsum_le]
  -- Every `v ∈ A` fits inside `[S, N - 1)` and satisfies moment bounds.
  have hv_props : ∀ v ∈ A,
      (1 - δ) * (n : ℝ) * μ ≤ (cyclePrefix v n : ℝ) ∧
      S + cyclePrefix v n < N ∧
      (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2) ≤ (1 + δ) * (n : ℝ) * μ2 := by
    intro v hv
    have hv_typ : v ∈ InformationTheory.stronglyTypicalSet Vfin n δ :=
      (Finset.mem_filter.mp hv).2.1
    have hsum_fib : ∀ g : Fin K → ℝ,
        ∑ j : Fin n, g (v j) = ∑ a : Fin K, (Function.occCount v a : ℝ) * g a := fun g ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := v) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
        Finset.sum_const, nsmul_eq_mul, Function.occCount_eq_card_filter]
    have hL_eq : (cyclePrefix v n : ℝ) =
        ∑ a : Fin K, (Function.occCount v a : ℝ) * ((a.1 + 1 : ℕ) : ℝ) := by
      rw [cyclePrefix_total, Nat.cast_sum]
      simpa using hsum_fib (fun a : Fin K ↦ ((a.1 + 1 : ℕ) : ℝ))
    have hL_lb : (1 - δ) * (n : ℝ) * μ ≤ (cyclePrefix v n : ℝ) := by
      rw [hL_eq, show μ = ∑ a : Fin K, (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) from
        (finiteSupportPMF_firstMoment V K hsupp).symm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 := InformationTheory.le_occCount_of_mem_stronglyTypicalSet hv_typ a
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (a.1 + 1))
      linarith [h2, show (1 - δ) * (n : ℝ) * ((Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ)) =
        (1 - δ) * (n : ℝ) * (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) by ring]
    have hL_ub : (cyclePrefix v n : ℝ) ≤ (1 + δ) * (n : ℝ) * μ := by
      rw [hL_eq, show μ = ∑ a : Fin K, (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) from
        (finiteSupportPMF_firstMoment V K hsupp).symm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 := InformationTheory.occCount_le_of_mem_stronglyTypicalSet hv_typ a
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (a.1 + 1))
      linarith [h2, show (1 + δ) * (n : ℝ) * ((Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ)) =
        (1 + δ) * (n : ℝ) * (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) by ring]
    have hfit : S + cyclePrefix v n < N := by
      have hn_le : (n : ℝ) ≤ ((N - S - 1 : ℕ) : ℝ) / ((1 + δ) * μ) :=
        hn_le_floor
      have hL_le : (cyclePrefix v n : ℝ) ≤ ((N - S - 1 : ℕ) : ℝ) := by
        have hden : 0 < (1 + δ) * μ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hn_le hden.le
        rw [mul_div_cancel₀ _ hden.ne'] at hmul
        linarith [hL_ub, hmul, show (1 + δ) * (n : ℝ) * μ = (1 + δ) * μ * (n : ℝ) by ring]
      have hL_nat : cyclePrefix v n ≤ N - S - 1 := by exact_mod_cast hL_le
      omega
    have hsq_ub : (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2) ≤ (1 + δ) * (n : ℝ) * μ2 := by
      rw [hsum_fib (fun a : Fin K ↦ (((a.1 + 1 : ℕ) : ℝ) ^ 2)),
        show μ2 = ∑ a : Fin K, (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) ^ 2 from
          (finiteSupportPMF_secondMoment V K hsupp).symm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 := InformationTheory.occCount_le_of_mem_stronglyTypicalSet hv_typ a
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((a.1 + 1 : ℕ) : ℝ) ^ 2)
      linarith [h2, show (1 + δ) * (n : ℝ) * ((Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) ^ 2) =
        (1 + δ) * (n : ℝ) * (Vfin a).toReal * ((a.1 + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact ⟨hL_lb, hfit, hsq_ub⟩
  -- Enumerate `A` via `Fin A.card ≃ {v // v ∈ A}` and map each `v` via `encodeCycles`.
  let eA : Fin A.card ≃ {v // v ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let cw : Fin A.card → Fin N → Bool := fun m ↦ encodeCycles d numSav K_pad N (eA m).1
  refine ⟨A.card, hA_pos, cw, goodEnergyEvent q d numSav N, ?_, ?_, ?_, ?_, ?_, ?_, hG_N.le⟩
  · -- Injectivity of `cw`.
    intro m₁ m₂ heq
    have h1 := (hv_props (eA m₁).1 (eA m₁).2).2.1
    have h2 := (hv_props (eA m₂).1 (eA m₂).2).2.1
    exact eA.injective (Subtype.ext (encodeCycles_injective h1 h2 heq))
  · -- Last slot is `true`.
    intro m hN'
    exact encodeCycles_last_true hN' (hv_props (eA m).1 (eA m).2).2.1
  · -- Rate lower bound.
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hMpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
    have hlog_ge : (1 - δ) * (n : ℝ) * H - 1 ≤ Real.logb 2 (A.card : ℝ) := by
      have h1 : (1 / 2 : ℝ) * Real.exp ((1 - δ) * (n : ℝ) * (H * Real.log 2)) ≤ (A.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hA_card_lb
          (Real.exp_pos ((1 - δ) * (n : ℝ) * (H * Real.log 2))).le
        rw [mul_assoc (A.card : ℝ), ← Real.exp_add] at hmul
        have hzero : -(1 - δ) * (n : ℝ) * (H * Real.log 2) +
            (1 - δ) * (n : ℝ) * (H * Real.log 2) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one] at hmul; exact hmul
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      linarith
    have hdiv := div_le_div_of_nonneg_right hlog_ge hNp.le
    rw [sub_div] at hdiv
    have hrew : (1 - δ) * (n : ℝ) * H / (N : ℝ) = (1 - δ) * ((n : ℝ) / (N : ℝ)) * H := by ring
    linarith [hrate_N, hdiv, hrew]
  · -- Peak AoI upper bound.
    intro m
    have hfit := (hv_props (eA m).1 (eA m).2).2.1
    have hcnt := blockUpdateCount_encodeCycles_ge (K_pad := K_pad) hNpos hfit
    have hcnt_r : (n : ℝ) ≤ (blockUpdateCount (cw m) : ℝ) := by exact_mod_cast hcnt
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [blockPeakAoI_def]
    exact (div_le_div_of_nonneg_left hNp.le hnp hcnt_r).trans hpeak_N
  · -- Average AoI upper bound.
    intro m
    rcases hv_props (eA m).1 (eA m).2 with ⟨hL_lb, hfit, hsq_ub⟩
    have havg := blockAvgAoI_encodeCycles_le hNpos hd_pos hKpad_pos hfit
    have hsq_term : (∑ j : Fin n, ((((eA m).1 j).1 + 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ)) ≤
        V.avgAoI := by
      have hn_le : (n : ℝ) ≤ (N : ℝ) / ((1 + δ) * μ) := by
        have h1 : (n : ℝ) ≤ ((N - S - 1 : ℕ) : ℝ) / ((1 + δ) * μ) :=
          hn_le_floor
        have h2 : ((N - S - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - S - 1 ≤ N)
        exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
      have hμ2_nn : 0 ≤ μ2 := by
        dsimp only [μ2]; rw [InterUpdatePMF.secondMoment_def]
        exact tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have h1 : (1 + δ) * (n : ℝ) * μ2 ≤ (N : ℝ) * μ2 / μ := by
        have hden : 0 < (1 + δ) * μ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ (1 + δ) * μ2)
        calc (1 + δ) * (n : ℝ) * μ2 = (1 + δ) * μ2 * (n : ℝ) := by ring
          _ ≤ (1 + δ) * μ2 * ((N : ℝ) / ((1 + δ) * μ)) := hmul
          _ = (N : ℝ) * μ2 / μ := by field_simp [(by positivity : 1 + δ ≠ 0), hμ_pos.ne']
      have h2 := div_le_div_of_nonneg_right (hsq_ub.trans h1) (by positivity : (0 : ℝ) ≤
        2 * (N : ℝ))
      rw [InterUpdatePMF.avgAoI_def]
      calc (∑ j : Fin n, ((((eA m).1 j).1 + 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))
          ≤ ((N : ℝ) * μ2 / μ) / (2 * (N : ℝ)) := h2
        _ = V.secondMoment / (2 * V.firstMoment) := by
            dsimp only [μ, μ2]; field_simp [hNp.ne', hμ_pos.ne']
    have htail_term : ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) * ((K_pad : ℝ) + 1) / (N : ℝ) ≤
        (1 - (1 - δ) * ((n : ℝ) / (N : ℝ)) * μ) * ((K_pad : ℝ) + 1) := by
      have hcast : ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) ≤
          (N : ℝ) - (cyclePrefix (eA m).1 n : ℝ) := by
        have hsub : N - (S + cyclePrefix (eA m).1 n) + S + cyclePrefix (eA m).1 n = N := by omega
        have hc : ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) + (S : ℝ) +
            (cyclePrefix (eA m).1 n : ℝ) = (N : ℝ) := by exact_mod_cast hsub
        linarith [Nat.cast_nonneg (α := ℝ) S]
      have hdiv_le : ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) / (N : ℝ) ≤
          1 - (1 - δ) * ((n : ℝ) / (N : ℝ)) * μ := by
        have h1 : ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) ≤
            (N : ℝ) - (1 - δ) * (n : ℝ) * μ := by linarith
        have h2 := div_le_div_of_nonneg_right h1 hNp.le
        calc ((N - (S + cyclePrefix (eA m).1 n) : ℕ) : ℝ) / (N : ℝ)
            ≤ ((N : ℝ) - (1 - δ) * (n : ℝ) * μ) / (N : ℝ) := h2
          _ = 1 - (1 - δ) * ((n : ℝ) / (N : ℝ)) * μ := by field_simp [hNp.ne']
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    change blockAvgAoI (encodeCycles d (stNumSav N) K_pad N (eA m).1) ≤ V.avgAoI + ε
    linarith [havg, hsq_term, htail_term, havg_N]
  · -- Energy feasibility on `G`.
    intro m e he t
    have hfit := (hv_props (eA m).1 (eA m).2).2.1
    have hpref := (Finset.mem_filter.mp (eA m).2).2.2
    exact encodeCycles_energy_feasible hq0 hd_pos hKpad_ge hSbuf hV_causal hfit hpref he t


/-- Save-and-transmit deterministic codebook engine for any finite-support energy-causal
`InterUpdatePMF` `V`: produces injective binary codewords `cw : Fin M → Fin N → Bool` ending with
`true`, achieving rate `≥ V.timingRate - ε`, peak AoI `≤ V.peakAoI + ε`, average AoI
`≤ V.avgAoI + ε`, and energy feasibility for all `e ∈ G` with `N * P(Gᶜ) ≤ ε`. -/
theorem exists_saveAndTransmit_codebook_of_finiteSupport {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {V : InterUpdatePMF} {K : ℕ} (hK : 1 ≤ K) (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0)
    (hV_causal : 1 / q ≤ V.firstMoment) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∃ (M : ℕ) (_ : 0 < M) (cw : Fin M → Fin N → Bool)
      (G : Set (Fin N → Bool)),
      Function.Injective cw ∧
      (∀ m : Fin M, ∀ hN : 0 < N, cw m ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) ∧
      V.timingRate - ε ≤ Real.logb 2 M / (N : ℝ) ∧
      (∀ m : Fin M, blockPeakAoI (cw m) ≤ V.peakAoI + ε) ∧
      (∀ m : Fin M, blockAvgAoI (cw m) ≤ V.avgAoI + ε) ∧
      (∀ m : Fin M, ∀ e ∈ G, ∀ t : Fin N,
        (∑ i : Fin N with i.1 ≤ t.1, if cw m i then 1 else 0) ≤
          ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0) ∧
      (N : ℝ) * ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gᶜ).toReal ≤ ε := by
  classical
  let Vfin : PMF (Fin K) := finiteSupportPMF V K hsupp
  let μ : ℝ := V.firstMoment
  let μ2 : ℝ := V.secondMoment
  let H : ℝ := V.entropyBits
  let K_pad : ℕ := max 1 (Nat.ceil (1 / q))
  have hKpad_pos : 0 < K_pad := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hKpad_ge : 1 / q ≤ (K_pad : ℝ) :=
    (Nat.le_ceil (1 / q)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / q)))
  have hμ_ge1 : (1 : ℝ) ≤ μ := V.one_le_firstMoment
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  have hH_nn : 0 ≤ H := V.entropyBits_nonneg
  have hrate_nn : 0 ≤ V.timingRate := V.timingRate_nonneg
  have hpeak_pos : 0 < V.peakAoI := by rw [InterUpdatePMF.peakAoI_def]; exact V.firstMoment_pos
  -- Choose small typicality tolerance `δ ∈ (0, 1/4)` so all `δ`-distortions are `< ε / 4`.
  let δ : ℝ := min (1 / 4) (ε / (16 * (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_mul : δ * (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2) ≤ ε / 16 := by
    have h1 : δ ≤ ε / (16 * (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2)) := min_le_right _ _
    have hden : 0 < V.peakAoI + V.timingRate + (K_pad : ℝ) + 2 := by positivity
    calc δ * (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2)
        ≤ ε / (16 * (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2)) *
            (V.peakAoI + V.timingRate + (K_pad : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right h1 hden.le
      _ = ε / 16 := by field_simp [hden.ne']
  have hδ_le_peak : 2 * δ * V.peakAoI ≤ ε / 4 := by
    have hle : δ * V.peakAoI ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_left (by linarith [hrate_nn, Nat.cast_nonneg (α := ℝ) K_pad])
        hδ_pos.le).trans hδ_mul
    linarith
  have hδ_le_rate : 3 * δ * V.timingRate ≤ ε / 4 := by
    have hle : δ * V.timingRate ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_left (by linarith [hpeak_pos, Nat.cast_nonneg (α := ℝ) K_pad])
        hδ_pos.le).trans hδ_mul
    linarith
  have hδ_le_tail : 2 * δ * ((K_pad : ℝ) + 1) ≤ ε / 4 := by
    have hle : δ * ((K_pad : ℝ) + 1) ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_left (by linarith [hpeak_pos, hrate_nn]) hδ_pos.le).trans hδ_mul
    linarith
  let rFn : ℕ → ℕ := stR
  let dFn : ℕ → ℕ := stD
  let numSavFn : ℕ → ℕ := stNumSav
  let SFn : ℕ → ℕ := stS
  let nFn : ℕ → ℕ := fun N ↦ Nat.floor (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ))
  have hr_tendsto : Tendsto rFn atTop atTop := tendsto_stR
  have hd_tendsto : Tendsto dFn atTop atTop := tendsto_stD
  have hr4_le : ∀ N, (rFn N) ^ 4 ≤ N := stR_pow_four_le
  have hd2_le_r : ∀ N, 1 ≤ rFn N → (dFn N) ^ 2 ≤ rFn N := fun _ hr ↦ stD_sq_le_stR hr
  have hS_le_r3 : ∀ N, SFn N ≤ (rFn N) ^ 3 := stS_le_stR_cube
  have hS_ge : ∀ N, 2 ≤ rFn N → (rFn N) ^ 3 / 2 ≤ SFn N := fun _ hr ↦ stR_cube_div_two_le_stS hr
  -- `S(N) / N → 0` and `S(N) * d(N) / N → 0`.
  have hS_div_N : Tendsto (fun N ↦ (SFn N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N ↦ (1 : ℝ) / (rFn N : ℝ)) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hr_tendsto))
    filter_upwards [hr_tendsto.eventually_ge_atTop 1] with N hr1
    rw [Real.norm_of_nonneg (by positivity)]
    have hNge : (rFn N : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hr4_le N
    have hSle : (SFn N : ℝ) ≤ (rFn N : ℝ) ^ 3 := by exact_mod_cast hS_le_r3 N
    have hrp : (0 : ℝ) < rFn N := Nat.cast_pos.mpr (by omega)
    have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNge
    rw [div_le_div_iff₀ hNp hrp]
    calc (SFn N : ℝ) * (rFn N : ℝ) ≤ (rFn N : ℝ) ^ 3 * (rFn N : ℝ) :=
          mul_le_mul_of_nonneg_right hSle hrp.le
      _ = (rFn N : ℝ) ^ 4 := by ring
      _ ≤ 1 * (N : ℝ) := by linarith
  have hSd_div_N : Tendsto (fun N ↦ ((SFn N : ℝ) * (dFn N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N ↦ (1 : ℝ) / (dFn N : ℝ)) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hd_tendsto))
    filter_upwards [hr_tendsto.eventually_ge_atTop 1] with N hr1
    rw [Real.norm_of_nonneg (by positivity)]
    have hNge : (rFn N : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hr4_le N
    have hSle : (SFn N : ℝ) ≤ (rFn N : ℝ) ^ 3 := by exact_mod_cast hS_le_r3 N
    have hd2 : (dFn N : ℝ) ^ 2 ≤ (rFn N : ℝ) := by exact_mod_cast hd2_le_r N hr1
    have hdp : (0 : ℝ) < dFn N := by
      have : 1 ≤ dFn N := one_le_stD N; exact_mod_cast this
    have hrp : (0 : ℝ) < rFn N := Nat.cast_pos.mpr (by omega)
    have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNge
    rw [div_le_div_iff₀ hNp hdp]
    calc (SFn N : ℝ) * (dFn N : ℝ) * (dFn N : ℝ)
        = (SFn N : ℝ) * (dFn N : ℝ) ^ 2 := by ring
      _ ≤ (rFn N : ℝ) ^ 3 * (rFn N : ℝ) :=
          mul_le_mul hSle hd2 (by positivity) (by positivity)
      _ = (rFn N : ℝ) ^ 4 := by ring
      _ ≤ 1 * (N : ℝ) := by linarith
  -- `nFn N → ∞` and `nFn N / N → 1 / ((1 + δ) * μ)`.
  have hn_div_N : Tendsto (fun N ↦ (nFn N : ℝ) / (N : ℝ)) atTop
      (𝓝 (1 / ((1 + δ) * μ))) := by
    have hden_pos : 0 < (1 + δ) * μ := by positivity
    have h1 : Tendsto (fun N ↦ ((N - SFn N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hsub : ∀ᶠ N in atTop, ((N - SFn N - 1 : ℕ) : ℝ) / (N : ℝ) =
          1 - (SFn N : ℝ) / (N : ℝ) - 1 / (N : ℝ) := by
        filter_upwards [hr_tendsto.eventually_ge_atTop 2] with N hr2
        have hSN : SFn N + 1 ≤ N := by
          have h1 := hS_le_r3 N; have h2 := hr4_le N
          have h4 : (rFn N) ^ 4 = rFn N * (rFn N) ^ 3 := by ring
          have h3 : 1 ≤ (rFn N) ^ 3 := Nat.one_le_pow _ _ (by omega)
          have h23 : 2 * (rFn N) ^ 3 ≤ (rFn N) ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ hr2
          omega
        have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hcast : ((N - SFn N - 1 : ℕ) : ℝ) = (N : ℝ) - (SFn N : ℝ) - 1 := by
          have : N - SFn N - 1 + SFn N + 1 = N := by omega
          have h' : ((N - SFn N - 1 : ℕ) : ℝ) + (SFn N : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast]; field_simp [hNp.ne']
      refine Tendsto.congr' (hsub.mono fun _ h ↦ h.symm) ?_
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.sub hS_div_N).sub hinv
    have hhi : Tendsto (fun N ↦ (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ)) / (N : ℝ))
        atTop (𝓝 (1 / ((1 + δ) * μ))) := by
      have heq : ∀ N, (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ)) / (N : ℝ) =
          (((N - SFn N - 1 : ℕ) : ℝ) / (N : ℝ)) / ((1 + δ) * μ) := fun N ↦ div_right_comm _ _ _
      simp_rw [heq]; exact h1.div_const ((1 + δ) * μ)
    have hlo : Tendsto (fun N ↦ (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ) - 1) / (N : ℝ))
        atTop (𝓝 (1 / ((1 + δ) * μ))) := by
      have heq : ∀ N, (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ) - 1) / (N : ℝ) =
          (((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ)) / (N : ℝ) - 1 / (N : ℝ) := fun N ↦
        sub_div _ _ _
      simp_rw [heq]
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hhi.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le (Nat.cast_nonneg N)
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg N)
  have hn_tendsto : Tendsto nFn atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    have hpos : 0 < 1 / (2 * (1 + δ) * μ) := by positivity
    have hev := hn_div_N.eventually (lt_mem_nhds (show 1 / (2 * (1 + δ) * μ) < 1 / ((1 + δ) * μ) by
      have hden : 0 < (1 + δ) * μ := by positivity
      rw [div_lt_div_iff₀ (by positivity) hden]; linarith))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    refine ⟨max N₁ (max 1 (Nat.ceil ((B : ℝ) * (2 * (1 + δ) * μ)))), fun N hN ↦ ?_⟩
    have h1 := hN₁ N ((le_max_left _ _).trans hN)
    have hNp : (0 : ℝ) < N := by
      have : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      exact_mod_cast this
    have hNB : (B : ℝ) * (2 * (1 + δ) * μ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    have hmul : (B : ℝ) ≤ (nFn N : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right h1.le hNp.le
      rw [div_mul_cancel₀ _ hNp.ne'] at h2
      have h3 : (B : ℝ) ≤ 1 / (2 * (1 + δ) * μ) * (N : ℝ) := by
        have hden : 0 < 2 * (1 + δ) * μ := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hden]; exact hNB
      exact h3.trans h2
    exact_mod_cast hmul
  have hn_le_N_all : ∀ N, nFn N ≤ N := fun N ↦ by
    have h1 : (nFn N : ℝ) ≤ ((N - SFn N - 1 : ℕ) : ℝ) / ((1 + δ) * μ) :=
      Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ (1 + δ) * μ := one_le_mul_of_one_le_of_one_le (by linarith) hμ_ge1
    have h3 : ((N - SFn N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : N - SFn N - 1 ≤ N)
    exact_mod_cast h1.trans ((div_le_self (Nat.cast_nonneg _) h2).trans h3)
  have hG_err : Tendsto (fun N : ℕ ↦ (N : ℝ) *
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        (goodEnergyEvent q (dFn N) (numSavFn N) N)ᶜ).toReal) atTop (𝓝 0) :=
    tendsto_stGoodEnergy_err hq0 hq1
  have hpref_err : Tendsto (fun N : ℕ ↦
      ((PMF.pi (fun _ : Fin (nFn N) ↦ Vfin)).toOuterMeasure
        {v : Fin (nFn N) → Fin K | ∃ j ≤ nFn N,
          (cyclePrefix v j : ℝ) ≤ (j : ℝ) * μ - (SFn N : ℝ) / 6}).toReal) atTop (𝓝 0) :=
    tendsto_stPrefix_err hK hsupp hn_tendsto hn_le_N_all
  -- Typicality probability of `Vfin^(nFn N)` tends to `1`.
  have htyp_one : Tendsto (fun N ↦ ((PMF.pi (fun _ : Fin (nFn N) ↦ Vfin)).toOuterMeasure
      (InformationTheory.stronglyTypicalSet Vfin (nFn N) δ)).toReal) atTop (𝓝 1) :=
    (InformationTheory.tendsto_toOuterMeasure_stronglyTypicalSet_pi_const Vfin hδ_pos).comp
      hn_tendsto
  -- Combine all eventual conditions on `N`.
  have hSbuf_ev : ∀ᶠ N in atTop, (numSavFn N : ℝ) + 1 ≤ (q / 6) * (SFn N : ℝ) := by
    have hd_ev : ∀ᶠ N in atTop, (12 / q : ℝ) ≤ (dFn N : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hd_tendsto).eventually_ge_atTop (12 / q)
    filter_upwards [hd_ev, hr_tendsto.eventually_ge_atTop 2] with N hdq hr2
    have hnum_pos : (1 : ℝ) ≤ numSavFn N := by
      have h1 := hS_ge N hr2
      have h2 : 1 ≤ numSavFn N := by
        by_contra h0; push Not at h0
        have : numSavFn N = 0 := by omega
        have : SFn N = 0 := by dsimp [SFn]; rw [stS_def, show stNumSav N = 0 from this, zero_mul]
        have : 8 ≤ (rFn N) ^ 3 :=
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ (rFn N) ^ 3 := Nat.pow_le_pow_left hr2 3
        omega
      exact_mod_cast h2
    have hS_eq : (SFn N : ℝ) = (numSavFn N : ℝ) * (dFn N : ℝ) := by
      dsimp [SFn, numSavFn, dFn]; rw [stS_def]; push_cast; rfl
    have hqd : 12 ≤ q * (dFn N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdq hq0.le
      rwa [mul_div_cancel₀ _ hq0.ne'] at this
    have h12 : 12 * (numSavFn N : ℝ) ≤ q * ((numSavFn N : ℝ) * (dFn N : ℝ)) :=
      calc 12 * (numSavFn N : ℝ) ≤ (q * (dFn N : ℝ)) * (numSavFn N : ℝ) :=
            mul_le_mul_of_nonneg_right hqd (by linarith)
        _ = q * ((numSavFn N : ℝ) * (dFn N : ℝ)) := by ring
    rw [hS_eq]; linarith
  have hrate_ev : ∀ᶠ N in atTop,
      V.timingRate - ε ≤ (1 - δ) * ((nFn N : ℝ) / (N : ℝ)) * H - 1 / (N : ℝ) := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 - δ) * ((nFn N : ℝ) / (N : ℝ)) * H - 1 / (N : ℝ)) atTop
        (𝓝 ((1 - δ) / (1 + δ) * V.timingRate)) := by
      have h1 := (hn_div_N.const_mul (1 - δ)).mul_const H
      have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim_eq : (1 - δ) * (1 / ((1 + δ) * μ)) * H - 0 =
          (1 - δ) / (1 + δ) * V.timingRate := by
        rw [sub_zero, InterUpdatePMF.timingRate_def]; dsimp only [μ, H]
        field_simp [hμ_pos.ne', (by positivity : (1 + δ) ≠ 0)]
      have hsub := h1.sub h2
      rwa [hlim_eq] at hsub
    have hlt : V.timingRate - ε < (1 - δ) / (1 + δ) * V.timingRate := by
      have hdiff : V.timingRate - (1 - δ) / (1 + δ) * V.timingRate =
          (2 * δ / (1 + δ)) * V.timingRate := by
        field_simp [(by positivity : (1 + δ) ≠ 0)]; ring
      have hle : (2 * δ / (1 + δ)) * V.timingRate ≤ 2 * δ * V.timingRate := by
        apply mul_le_mul_of_nonneg_right _ hrate_nn
        exact div_le_self (by positivity) (by linarith)
      linarith [hdiff, hle, hδ_le_rate]
    exact hlim.eventually (lt_mem_nhds hlt) |>.mono fun _ h ↦ h.le
  have hpeak_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ) / (nFn N : ℝ) ≤ V.peakAoI + ε := by
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) / (nFn N : ℝ)) atTop
        (𝓝 ((1 + δ) * V.peakAoI)) := by
      have hinv := hn_div_N.inv₀ (by positivity)
      have heq : ∀ N, ((nFn N : ℝ) / (N : ℝ))⁻¹ = (N : ℝ) / (nFn N : ℝ) := fun N ↦ inv_div _ _
      simp_rw [heq] at hinv
      simpa [one_div, inv_inv, InterUpdatePMF.peakAoI_def, μ] using hinv
    have hlt : (1 + δ) * V.peakAoI < V.peakAoI + ε := by linarith [hδ_le_peak]
    exact hlim.eventually (gt_mem_nhds hlt) |>.mono fun _ h ↦ h.le
  have havg_ev : ∀ᶠ N in atTop,
      ((SFn N : ℝ) * (dFn N : ℝ)) / (N : ℝ) +
        (1 - (1 - δ) * ((nFn N : ℝ) / (N : ℝ)) * μ) * ((K_pad : ℝ) + 1) ≤ ε := by
    have hlim : Tendsto (fun N ↦ ((SFn N : ℝ) * (dFn N : ℝ)) / (N : ℝ) +
        (1 - (1 - δ) * ((nFn N : ℝ) / (N : ℝ)) * μ) * ((K_pad : ℝ) + 1)) atTop
        (𝓝 ((2 * δ / (1 + δ)) * ((K_pad : ℝ) + 1))) := by
      have h1 := ((hn_div_N.const_mul (1 - δ)).mul_const μ)
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const ((K_pad : ℝ) + 1)
      have hlim_eq : 0 + (1 - (1 - δ) * (1 / ((1 + δ) * μ)) * μ) * ((K_pad : ℝ) + 1) =
          (2 * δ / (1 + δ)) * ((K_pad : ℝ) + 1) := by
        field_simp [hμ_pos.ne', (by positivity : (1 + δ) ≠ 0)]; ring
      have hadd := hSd_div_N.add h2
      rwa [hlim_eq] at hadd
    have hlt : (2 * δ / (1 + δ)) * ((K_pad : ℝ) + 1) < ε := by
      have hle : (2 * δ / (1 + δ)) * ((K_pad : ℝ) + 1) ≤ 2 * δ * ((K_pad : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_self (by positivity) (by linarith)
      linarith [hle, hδ_le_tail]
    exact hlim.eventually (gt_mem_nhds hlt) |>.mono fun _ h ↦ h.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hr_tendsto.eventually_ge_atTop 4)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hn_tendsto.eventually_ge_atTop 1)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hSbuf_ev
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hrate_ev
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp hpeak_ev
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp havg_ev
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.mp (hG_err.eventually (gt_mem_nhds hε))
  obtain ⟨N₈, hN₈⟩ := eventually_atTop.mp
    (htyp_one.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  obtain ⟨N₉, hN₉⟩ := eventually_atTop.mp
    (hpref_err.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine eventually_atTop.mpr
    ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) (max N₇ N₈))) N₉, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (by omega)
  have h2 := hN₂ N (by omega)
  have h3 := hN₃ N (by omega)
  have h4 := hN₄ N (by omega)
  have h5 := hN₅ N (by omega)
  have h6 := hN₆ N (by omega)
  have h7 := hN₇ N (by omega)
  have h8 := hN₈ N (by omega)
  have h9 := hN₉ N (by omega)
  exact exists_saveAndTransmit_codebook_at_N hq0 hsupp hV_causal hδ_pos hδ_lt1 hKpad_pos hKpad_ge
    h1 h2 (Nat.floor_le (by positivity)) h3 h4 h5 h6 h7 h8 h9

end SaveAndTransmitEngine

end Papers.arxiv_2202_11682

end
