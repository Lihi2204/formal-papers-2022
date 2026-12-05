module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Papers.arxiv_2204_11364.PolyUtil

/-!
# Communication Rates, Key-Sharing Monotonicity, and Linear-Coding Helpers

Normalized rate inequalities, groupwise key-sharing size monotonicity (`S₂ ≤ S₁ ≤ K`), and
finite-field linear-algebra/uniform-pushforward helpers for `(K, U, S)` uncoded groupwise-key
secure aggregation (`arXiv:2204.11364`).

## Main declarations

- Normalized lengths and rates: `round1Len_div_le_round1Rate`, `round2Len_div_le_round2Rate`,
  `round1Rate_eq_of_const`, `round2Rate_eq_of_const`, `round1Len_fin_fun`, `round2Len_fin_fun`,
  `round1Len_nonneg`, `round2Len_nonneg`, `round1Rate_nonneg`, `round2Rate_nonneg`,
  `entQ_round1Msg_le`, `entQ_round1Msg_le_rate`, `entQ_round2Msg_le`,
  `sum_entQ_round2Msg_le_rate`.
- Key-sharing monotonicity: `achievable_mono_S`, `capacityRegion_mono_S`.
- Linear-coding pushforward and right inverses: `map_uniformFintype_of_surjective_addMonoidHom`,
  `exists_mul_eq_one_of_rank_eq_rows`, `exists_leftInv_submatrix_of_rank_eq`,
  `map_uniformFintype_mulVec_of_rank_eq`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II: Eq. `\eqref{eq:def of R1}`, `\eqref{eq:def of R2}`
    (`entQ_round1Msg_le_rate`, `sum_entQ_round2Msg_le_rate`), $S$-monotonicity (`achievable_mono_S`,
    `capacityRegion_mono_S`).
  - Section IV: reduction from $S > K - U + 1$ to
    $S = K - U + 1$ (`capacityRegion_mono_S`), linear-scheme right inverses
    (`exists_mul_eq_one_of_rank_eq_rows`, `exists_leftInv_submatrix_of_rank_eq`), and uniform
    coded-key marginals (`map_uniformFintype_mulVec_of_rank_eq`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_11364

universe u w x y

/-! ### 1. Symbol lengths and rate bounds -/

section Rates

section RateDefs

variable {F : Type u} [Fintype F] {K U S L : ℕ}

/-- Normalized first-round rate is at least any single user's normalized length. -/
theorem round1Len_div_le_round1Rate (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (k : Fin K) :
    round1Len F scheme k / (L : ℝ) ≤ round1Rate F scheme := by
  rw [round1Rate_def]
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨k, rfl⟩

/-- Normalized second-round rate is at least any survivor `k ∈ U₁`'s normalized length. -/
theorem round2Len_div_le_round2Rate (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    round2Len F scheme U₁ k / (L : ℝ) ≤ round2Rate F scheme := by
  rw [round2Rate_def]
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨⟨U₁, k⟩, rfl⟩

/-- If every user's first-round normalized length equals `r`, then `round1Rate F scheme = r`. -/
theorem round1Rate_eq_of_const (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (hK : 1 ≤ K) {r : ℝ} (hconst : ∀ k : Fin K, round1Len F scheme k / (L : ℝ) = r) :
    round1Rate F scheme = r := by
  rw [round1Rate_def]
  have hrange : (Set.range fun k : Fin K ↦ round1Len F scheme k / (L : ℝ)) = {r} := by
    ext x
    simp [hconst, (Fin.pos_iff_nonempty (n := K)).mp (by omega)]
  rw [hrange, csSup_singleton]

/-- If every surviving user's second-round normalized length equals `r`, then
`round2Rate F scheme = r`. -/
theorem round2Rate_eq_of_const (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (hU : 1 ≤ U) (hUK : U ≤ K) {r : ℝ}
    (hconst : ∀ (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1),
      round2Len F scheme U₁ k / (L : ℝ) = r) :
    round2Rate F scheme = r := by
  rw [round2Rate_def]
  let U₁₀ : ActiveFirstRoundSets K U :=
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; exact hUK⟩
  have hk₀ : ↥U₁₀.1 := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrange : (Set.range fun p : Σ U₁ : ActiveFirstRoundSets K U, ↥U₁.1 ↦
      round2Len F scheme p.1 p.2 / (L : ℝ)) = {r} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, Sigma.exists]
    exact ⟨fun ⟨U₁, k, h⟩ ↦ h ▸ hconst U₁ k, fun hx ↦ ⟨U₁₀, hk₀, hx ▸ hconst U₁₀ hk₀⟩⟩
  rw [hrange, csSup_singleton]

end RateDefs

section RateField

variable {F : Type u} [Field F] [Fintype F] {K U S L : ℕ}

/-- Symbol length of a first-round alphabet equinumerous to `Fin p → F` equals `p`. -/
theorem round1Len_fin_fun (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) (k : Fin K)
    {p : ℕ} (hcard : Fintype.card (scheme.round1Space k) = Fintype.card F ^ p) :
    round1Len F scheme k = p := by
  rw [round1Len_def, hcard, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (log_card_field_ne_zero F)]

/-- Symbol length of a second-round alphabet equinumerous to `Fin p → F` equals `p`. -/
theorem round2Len_fin_fun (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) {p : ℕ}
    (hcard : Fintype.card (scheme.round2Space U₁ k) = Fintype.card F ^ p) :
    round2Len F scheme U₁ k = p := by
  rw [round2Len_def, hcard, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (log_card_field_ne_zero F)]

end RateField

section RateMeasurable

variable {F : Type u} [Field F] [Fintype F] [MeasurableSpace F] {K U S L : ℕ}

/-- First-round symbol length `round1Len F scheme k` is nonnegative when `scheme` is measurable. -/
theorem round1Len_nonneg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (k : Fin K) :
    0 ≤ round1Len F scheme k := by
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  have _ : Nonempty (scheme.round1Space k) := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure scheme.measure
    exact ⟨round1Msg scheme k ω⟩
  rw [round1Len_def]
  exact div_nonneg (Real.log_natCast_nonneg _) (log_card_field_pos F).le

/-- Second-round symbol length `round2Len F scheme U₁ k` is nonnegative when `scheme` is
measurable. -/
theorem round2Len_nonneg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    0 ≤ round2Len F scheme U₁ k := by
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  have _ : Nonempty (scheme.round2Space U₁ k) := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure scheme.measure
    exact ⟨round2Msg scheme U₁ k ω⟩
  rw [round2Len_def]
  exact div_nonneg (Real.log_natCast_nonneg _) (log_card_field_pos F).le

/-- First-round rate is nonnegative when `1 ≤ K` and `scheme` is measurable. -/
theorem round1Rate_nonneg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hK : 1 ≤ K) :
    0 ≤ round1Rate F scheme := by
  have hk0 : Fin K := ⟨0, by omega⟩
  exact le_trans (div_nonneg (round1Len_nonneg hmeas hk0) (Nat.cast_nonneg L))
    (round1Len_div_le_round1Rate scheme hk0)

/-- Second-round rate is nonnegative when `1 ≤ U ≤ K` and `scheme` is measurable. -/
theorem round2Rate_nonneg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hU : 1 ≤ U) (hUK : U ≤ K) :
    0 ≤ round2Rate F scheme := by
  let U₁ : ActiveFirstRoundSets K U :=
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; exact hUK⟩
  have hk0 : ↥U₁.1 := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact le_trans (div_nonneg (round2Len_nonneg hmeas U₁ hk0) (Nat.cast_nonneg L))
    (round2Len_div_le_round2Rate scheme U₁ hk0)

/-- `H_q(X_k) ≤ |X_k|`. -/
theorem entQ_round1Msg_le {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (k : Fin K) :
    entQ F (round1Msg scheme k) scheme.measure ≤ round1Len F scheme k := by
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  rw [round1Len_def]
  exact entQ_le_log_card F (round1Msg scheme k) scheme.measure

/-- `H_q(X_k) ≤ L * R_1` for any `L > 0`. -/
theorem entQ_round1Msg_le_rate {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hL : 0 < L) (k : Fin K) :
    entQ F (round1Msg scheme k) scheme.measure ≤ (L : ℝ) * round1Rate F scheme := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hle : round1Len F scheme k / (L : ℝ) ≤ round1Rate F scheme :=
    round1Len_div_le_round1Rate scheme k
  exact (entQ_round1Msg_le hmeas k).trans ((div_le_iff₀ hLpos).mp hle |>.trans_eq (mul_comm _ _))

/-- `H_q(Y^{U_1}_k) ≤ |Y^{U_1}_k|`. -/
theorem entQ_round2Msg_le {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    entQ F (round2Msg scheme U₁ k) scheme.measure ≤ round2Len F scheme U₁ k := by
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_round2Space hmeas U₁ k
  rw [round2Len_def]
  exact entQ_le_log_card F (round2Msg scheme U₁ k) scheme.measure

/-- `∑ k ∈ U₁, H_q(Y^{U_1}_k) ≤ |U₁| * L * R_2` for `L > 0`. -/
theorem sum_entQ_round2Msg_le_rate {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hL : 0 < L) (U₁ : ActiveFirstRoundSets K U) :
    (∑ k : ↥U₁.1, entQ F (round2Msg scheme U₁ k) scheme.measure) ≤
      (U₁.1.card : ℝ) * (L : ℝ) * round2Rate F scheme := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  calc
    (∑ k : ↥U₁.1, entQ F (round2Msg scheme U₁ k) scheme.measure) ≤
        ∑ _k : ↥U₁.1, (L : ℝ) * round2Rate F scheme := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle := round2Len_div_le_round2Rate scheme U₁ k
      exact (entQ_round2Msg_le hmeas U₁ k).trans
        ((div_le_iff₀ hLpos).mp hle |>.trans_eq (mul_comm _ _))
    _ = (U₁.1.card : ℝ) * (L : ℝ) * round2Rate F scheme := by
      simp [mul_assoc]

end RateMeasurable

end Rates

/-! ### 2. Groupwise key-sharing size monotonicity -/

section MonotonicityS

variable {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]

private noncomputable def keyEmbedMap {K S₂ S₁ : ℕ} (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K)
    (V₂ : GroupSubset K S₂) : GroupSubset K S₁ :=
  (exists_groupSubset_superset hS₂₁ hS₁K V₂).choose

private lemma keyEmbedMap_subset {K S₂ S₁ : ℕ} (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K)
    (V₂ : GroupSubset K S₂) :
    V₂.1 ⊆ (keyEmbedMap hS₂₁ hS₁K V₂).1 :=
  (exists_groupSubset_superset hS₂₁ hS₁K V₂).choose_spec

private noncomputable def schemeLiftS {K U S₂ S₁ L : ℕ} (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K)
    (scheme : GroupSecAggScheme.{u, u, u, u} F K U S₂ L) :
    GroupSecAggScheme.{u, u, u, u} F K U S₁ L :=
  let emb := keyEmbedMap hS₂₁ hS₁K
  { Ω := scheme.Ω
    instMeasΩ := scheme.instMeasΩ
    measure := scheme.measure
    keySpace := fun V₁ ↦ Π V₂ : { V₂ : GroupSubset K S₂ // emb V₂ = V₁ }, scheme.keySpace V₂.1
    instFinKey := fun _ ↦ Pi.instFintype
    instMeasKey := fun _ ↦
      @MeasurableSpace.pi _ _ fun V₂ ↦ scheme.instMeasKey V₂.1
    round1Space := scheme.round1Space
    instFinR1 := scheme.instFinR1
    instMeasR1 := scheme.instMeasR1
    round2Space := scheme.round2Space
    instFinR2 := scheme.instFinR2
    instMeasR2 := scheme.instMeasR2
    input := scheme.input
    key := fun _ ω V₂ ↦ scheme.key V₂.1 ω
    round1Enc := fun k w zk ↦ scheme.round1Enc k w fun V₂ ↦
      zk ⟨emb V₂.1, keyEmbedMap_subset hS₂₁ hS₁K V₂.1 V₂.2⟩ ⟨V₂.1, rfl⟩
    round2Enc := fun U₁ k w zk ↦ scheme.round2Enc U₁ k w fun V₂ ↦
      zk ⟨emb V₂.1, keyEmbedMap_subset hS₂₁ hS₁K V₂.1 V₂.2⟩ ⟨V₂.1, rfl⟩ }

private lemma schemeLiftS_isFeasible {K U S₂ S₁ L : ℕ} (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K)
    {scheme : GroupSecAggScheme.{u, u, u, u} F K U S₂ L} (hfeas : IsFeasible scheme) :
    IsFeasible (schemeLiftS hS₂₁ hS₁K scheme) := by
  classical
  let s' := schemeLiftS hS₂₁ hS₁K scheme
  have hmeas := hfeas.1
  have hunif := hfeas.2.1
  have hind := hfeas.2.2.1
  have hdec := hfeas.2.2.2.1
  have hsec := hfeas.2.2.2.2
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ : ∀ V : GroupSubset K S₂, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  have hkey_meas : ∀ V₁ : GroupSubset K S₁,
      @Measurable s'.Ω (s'.keySpace V₁) s'.instMeasΩ (s'.instMeasKey V₁) (s'.key V₁) := by
    intro V₁
    let _ : ∀ V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ },
        MeasurableSpace (scheme.keySpace V₂.1) := fun V₂ ↦ scheme.instMeasKey V₂.1
    exact Measurable.of_eval fun V₂ ↦ measurable_key hmeas V₂.1
  have hkey_msc : ∀ V₁ : GroupSubset K S₁,
      @MeasurableSingletonClass (s'.keySpace V₁) (s'.instMeasKey V₁) := by
    intro V₁
    let _ : ∀ V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ },
        MeasurableSpace (scheme.keySpace V₂.1) := fun V₂ ↦ scheme.instMeasKey V₂.1
    let _ : ∀ V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ },
        MeasurableSingletonClass (scheme.keySpace V₂.1) :=
      fun V₂ ↦ measurableSingletonClass_keySpace hmeas V₂.1
    exact Pi.instMeasurableSingletonClass
  have hr1_meas : ∀ k : Fin K,
      @Measurable ((Fin L → F) × (Π V₁ : UserKeySubset K S₁ k, s'.keySpace V₁.1))
        (s'.round1Space k) _ (s'.instMeasR1 k) (fun p ↦ s'.round1Enc k p.1 p.2) := by
    intro k
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSpace (s'.keySpace V₁) := s'.instMeasKey
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSingletonClass (s'.keySpace V₁) := hkey_msc
    exact measurable_of_finite _
  have hr2_meas : ∀ (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1),
      @Measurable ((Fin L → F) × (Π V₁ : UserKeySubset K S₁ k.1, s'.keySpace V₁.1))
        (s'.round2Space U₁ k) _ (s'.instMeasR2 U₁ k) (fun p ↦ s'.round2Enc U₁ k p.1 p.2) := by
    intro U₁ k
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSpace (s'.keySpace V₁) := s'.instMeasKey
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSingletonClass (s'.keySpace V₁) := hkey_msc
    exact measurable_of_finite _
  have hmeas' : IsMeasurableScheme s' :=
    ⟨measurableSingletonClass_field hmeas,
      isProbabilityMeasure_of_isMeasurableScheme (scheme := scheme) hmeas,
      hkey_msc,
      fun k ↦ measurableSingletonClass_round1Space (scheme := scheme) hmeas k,
      fun U₁ k ↦ measurableSingletonClass_round2Space (scheme := scheme) hmeas U₁ k,
      fun k ↦ measurable_input (scheme := scheme) hmeas k,
      hkey_meas, hr1_meas, hr2_meas⟩
  have hind' : HasIndependentKeys s' := by
    let _ : IsProbabilityMeasure s'.measure := isProbabilityMeasure_of_isMeasurableScheme hmeas'
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSpace (s'.keySpace V₁) := s'.instMeasKey
    let _ : ∀ V₁ : GroupSubset K S₁, MeasurableSingletonClass (s'.keySpace V₁) := hkey_msc
    let φ : ((Π V₁ : GroupSubset K S₁, s'.keySpace V₁) × (Fin K → Fin L → F)) ≃ᵐ
        ((Π V₂ : GroupSubset K S₂, scheme.keySpace V₂) × (Fin K → Fin L → F)) :=
      { toFun := fun p ↦ (fun V₂ ↦ p.1 (keyEmbedMap hS₂₁ hS₁K V₂) ⟨V₂, rfl⟩, p.2)
        invFun := fun q ↦ (fun _ V₂ ↦ q.1 V₂.1, q.2)
        left_inv := by
          rintro ⟨kmap, w⟩
          refine Prod.ext (funext fun V₁ ↦ funext fun ⟨V₂, hV₂⟩ ↦ ?_) rfl
          cases hV₂
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        measurable_toFun := measurable_of_finite _
        measurable_invFun := measurable_of_finite _ }
    have hae_joint : AEMeasurable
        (fun ω : s'.Ω ↦ (fun V₁ : GroupSubset K S₁ ↦ s'.key V₁ ω, fun k ↦ s'.input k ω))
        s'.measure :=
      ((Measurable.of_eval fun V₁ ↦ hkey_meas V₁).prodMk
        (Measurable.of_eval fun k ↦ measurable_input hmeas k)).aemeasurable
    have hjoint_eq :
        entQ F (fun ω ↦ (fun V₁ : GroupSubset K S₁ ↦ s'.key V₁ ω, fun k ↦ s'.input k ω))
            s'.measure =
          entQ F (fun ω ↦ (fun V₂ : GroupSubset K S₂ ↦ scheme.key V₂ ω,
            fun k ↦ scheme.input k ω)) scheme.measure := by
      have hcomp_eq : entQ F (fun ω ↦ (fun V₁ : GroupSubset K S₁ ↦ s'.key V₁ ω,
          fun k ↦ s'.input k ω)) s'.measure =
          entQ F (φ ∘ fun ω ↦ (fun V₁ : GroupSubset K S₁ ↦ s'.key V₁ ω,
            fun k ↦ s'.input k ω)) s'.measure :=
        (entQ_comp_equiv F φ hae_joint).symm
      exact hcomp_eq
    have hindKV := iIndepFun_kvEval hmeas hind
    have hkey_block_ind : ∀ V₁ : GroupSubset K S₁,
        iIndepFun (fun (V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ }) ω ↦
          scheme.key V₂.1 ω) scheme.measure := by
      intro V₁
      let embSum : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ } →
          GroupSubset K S₂ ⊕ Fin K := fun V₂ ↦ Sum.inl V₂.1
      have hemb_inj : Function.Injective embSum := fun a b h ↦
        Subtype.ext (Sum.inl.inj h)
      have hp := hindKV.precomp hemb_inj
      let unlift : ∀ V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ },
          KVFamily scheme (Sum.inl V₂.1) → scheme.keySpace V₂.1 :=
        fun _ x ↦ x.down
      have hunlift_meas : ∀ V₂, Measurable (unlift V₂) := fun V₂ s hs ↦ ⟨s, hs, rfl⟩
      exact hp.comp unlift hunlift_meas
    have hsum_V₁ : ∀ V₁ : GroupSubset K S₁,
        entQ F (s'.key V₁) s'.measure =
          ∑ V₂ : { V₂ : GroupSubset K S₂ // keyEmbedMap hS₂₁ hS₁K V₂ = V₁ },
            entQ F (scheme.key V₂.1) scheme.measure := by
      intro V₁
      exact entQ_pi_eq_sum_of_iIndepFun F
        (fun V₂ ↦ aemeasurable_key hmeas V₂.1) (hkey_block_ind V₁)
    rw [hasIndependentKeys_iff, hjoint_eq, (hasIndependentKeys_iff scheme).mp hind]
    congr 1
    simp_rw [hsum_V₁]
    exact (Fintype.sum_fiberwise (fun V₂ : GroupSubset K S₂ ↦ keyEmbedMap hS₂₁ hS₁K V₂)
      fun V₂ ↦ entQ F (scheme.key V₂) scheme.measure).symm
  refine ⟨hmeas', hunif, hind', ?_, ?_⟩
  · intro U₁ U₂
    exact hdec U₁ U₂
  · intro U₁
    exact hsec U₁

/-- Achievability is monotone in the group size `S`: if `S₂ ≤ S₁ ≤ K`, every achievable rate
tuple for `(K, U, S₂)` is also achievable for `(K, U, S₁)`. -/
theorem achievable_mono_S {K U S₂ S₁ : ℕ}
    (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K) {R₁ R₂ : ℝ} (h : Achievable F K U S₂ R₁ R₂) :
    Achievable F K U S₁ R₁ R₂ := by
  rcases h with ⟨L, hL, scheme, hfeas, hR1, hR2⟩
  refine ⟨L, hL, schemeLiftS hS₂₁ hS₁K scheme, schemeLiftS_isFeasible hS₂₁ hS₁K hfeas, ?_, ?_⟩
  · simpa [round1Rate_def, round1Len_def, schemeLiftS] using hR1
  · simpa [round2Rate_def, round2Len_def, schemeLiftS] using hR2

/-- Capacity region is monotone in the group size `S`: if `S₂ ≤ S₁ ≤ K`, then
`CapacityRegion F K U S₂ ⊆ CapacityRegion F K U S₁`. -/
theorem capacityRegion_mono_S {K U S₂ S₁ : ℕ} (hS₂₁ : S₂ ≤ S₁) (hS₁K : S₁ ≤ K) :
    CapacityRegion F K U S₂ ⊆ CapacityRegion F K U S₁ :=
  closure_mono fun _ hp ↦ achievable_mono_S hS₂₁ hS₁K hp

end MonotonicityS

/-! ### 3. Algebraic probability and matrix-inverse helpers -/

section LinearAlgebraHelpers

/-- Any surjective additive monoid homomorphism between finite additive groups pushes the uniform
distribution forward to the uniform distribution. -/
theorem map_uniformFintype_of_surjective_addMonoidHom
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSingletonClass G]
    [MeasurableSingletonClass H] (φ : G →+ H) (hsurj : Function.Surjective φ) :
    (PMF.uniformFintype G).toMeasure.map φ = (PMF.uniformFintype H).toMeasure := by
  classical
  have _ : Nonempty G := by
    let _ : Nonempty H := ⟨0⟩
    obtain ⟨g, _⟩ := hsurj 0
    exact ⟨g⟩
  have _ : Nonempty H := ⟨φ (Classical.arbitrary G)⟩
  have hfib : ∀ y : H, (Finset.univ.filter fun x : G ↦ φ x = y).card =
      (Finset.univ.filter fun x : G ↦ φ x = 0).card := by
    intro y
    obtain ⟨x₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by simp [hx.2]⟩
    · intro a _ b _ hab
      exact sub_left_inj.mp hab
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact ⟨k + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk.2]⟩,
        add_sub_cancel_right k x₀⟩
  let K0 : ℕ := (Finset.univ.filter fun x : G ↦ φ x = 0).card
  have hcard_G : Fintype.card G = Fintype.card H * K0 := by
    calc
      Fintype.card G = (Finset.univ : Finset G).card := (Finset.card_univ).symm
      _ = ∑ y : H, (Finset.univ.filter fun x : G ↦ φ x = y).card := by
        rw [← Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (φ x)]
      _ = ∑ _y : H, K0 := Finset.sum_congr rfl fun y _ ↦ hfib y
      _ = Fintype.card H * K0 := by simp
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_of_finite φ) (measurableSet_singleton y),
    PMF.toMeasure_apply _ (Set.Finite.measurableSet (Set.toFinite _)),
    PMF.toMeasure_apply _ (measurableSet_singleton y)]
  have hpre : φ ⁻¹' {y} = ((Finset.univ.filter fun x : G ↦ φ x = y : Finset G) : Set G) := by
    ext x
    simp
  rw [hpre, tsum_fintype, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_singleton_iff, PMF.uniformFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_ite_eq' Finset.univ y]
  simp only [Finset.sum_const, nsmul_eq_mul, hfib y, hcard_G, Nat.cast_mul, Finset.mem_univ,
    ↓reduceIte]
  change (K0 : ENNReal) * ((Fintype.card H : ENNReal) * (K0 : ENNReal))⁻¹ =
    (Fintype.card H : ENNReal)⁻¹
  have hK0_pos : 0 < K0 :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero φ⟩⟩
  have hK0_ne0 : (K0 : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hK0_pos.ne'
  have hK0_top : (K0 : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top K0
  have hH_ne0 : (Fintype.card H : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH_top : (Fintype.card H : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hH_ne0) (Or.inl hH_top), mul_left_comm,
    ENNReal.mul_inv_cancel hK0_ne0 hK0_top, mul_one]

/-- Over a field, every full-row-rank matrix `M : Matrix m n F` has a right inverse
`R : Matrix n m F` (`M * R = 1`). -/
theorem exists_mul_eq_one_of_rank_eq_rows {m n F : Type*} [Field F] [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n F) (hM : M.rank = Fintype.card m) :
    ∃ R : Matrix n m F, M * R = 1 := by
  have hsurj : Function.Surjective M.mulVec := by
    have hrange : Module.finrank F (LinearMap.range M.mulVecLin) = Fintype.card m := by
      rw [← Matrix.rank, hM]
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrange, Module.finrank_fintype_fun_eq_card])
    intro y
    have hy : y ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact hy
  choose colInv hcolInv using fun j : m ↦ hsurj (Pi.single j 1)
  refine ⟨Matrix.of fun i j ↦ colInv j i, ?_⟩
  ext a j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congr_fun (hcolInv j) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h

/-- Over a field, if `M : Matrix (Fin m) n F` has full row rank `m`, then some `m × m` column
submatrix has a matrix inverse. -/
theorem exists_leftInv_submatrix_of_rank_eq {m : ℕ} {n F : Type*} [Field F] [Fintype n]
    (M : Matrix (Fin m) n F) (hM : M.rank = m) :
    ∃ (c : Fin m ↪ n) (D : Matrix (Fin m) (Fin m) F), D * (M.submatrix id c) = 1 := by
  obtain ⟨c, hc⟩ := (rank_eq_card_rows_iff_exists_det_ne_zero M).mp hM
  refine ⟨c, (M.submatrix id c)⁻¹, Matrix.nonsing_inv_mul _ ?_⟩
  exact isUnit_iff_ne_zero.mpr hc

/-- A full-row-rank `m × n` linear map acting blockwise on independent uniform `Fin d → F` blocks
outputs a uniform vector on `Fin m → Fin d → F`. -/
theorem map_uniformFintype_mulVec_of_rank_eq {m n d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (M : Matrix (Fin m) (Fin n) F) (hM : M.rank = m) :
    (PMF.uniformFintype (Fin n → Fin d → F)).toMeasure.map
        (fun z (i : Fin m) (c : Fin d) ↦ ∑ j : Fin n, M i j * z j c) =
      (PMF.uniformFintype (Fin m → Fin d → F)).toMeasure := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq_rows M (by simpa using hM)
  let φ : (Fin n → Fin d → F) →+ (Fin m → Fin d → F) :=
    { toFun := fun z i c ↦ ∑ j : Fin n, M i j * z j c
      map_zero' := by ext i c; simp
      map_add' := fun a b ↦ by
        ext i c
        simp [mul_add, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨fun j c ↦ ∑ l : Fin m, R j l * y l c, ?_⟩
    ext i c
    calc
      ∑ j : Fin n, M i j * ∑ l : Fin m, R j l * y l c
          = ∑ j : Fin n, ∑ l : Fin m, (M i j * R j l) * y l c := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin m, (∑ j : Fin n, M i j * R j l) * y l c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]
      _ = ∑ l : Fin m, (1 : Matrix (Fin m) (Fin m) F) i l * y l c := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hEntry := congr_fun (congr_fun hR i) l
        rw [Matrix.mul_apply] at hEntry
        rw [hEntry]
      _ = y i c := by
        simp [Matrix.one_apply]
  exact map_uniformFintype_of_surjective_addMonoidHom φ hsurj

end LinearAlgebraHelpers

end Papers.arxiv_2204_11364
