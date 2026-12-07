module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.Sic1Channel
public import Papers.arxiv_2202_02110.Sic2Channel
public import Papers.arxiv_2202_02110.User1Outage

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jointly Measurable Threshold Decoding and Interference Law Reductions

This module establishes the random-coding infrastructure needed for the simultaneous superposition
dependence-testing analysis of early decoding in Appendix C.1 (,
`main.tex:535–666`) of Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer
Bounds for Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints*
(`arXiv:2202.02110v2`).

## Main declarations

- `dtDecoder`, `dtDecoder_spec`, `measurable_dtDecoder_uncurry`, `dt_single_expectation`:
  jointly measurable threshold decoder and single-message expected error probability bound over
  random i.i.d. codebooks.
- `p2pChannelKernel_awgn_eq_map_stdGaussian`, `p2pChannelKernel_awgn_map_sub`: standard Gaussian
  pushforward and SIC subtraction shift invariance for AWGN channels.
- `hbChannelKernel_hbgbc_map_fst`, `hbChannelKernel_hbgbc_map_snd_add`: marginal HB-GBC channel
  identities for superposition inputs.
- `integral_user1_interference_prob`, `integral_sic1_interference_prob`: expectation over User 2's
  i.i.d. Gaussian codebook reduces normalized error events to `user1EffKernel` and
  `p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix C.1 (lines 535–640): `dtDecoder`, `dt_single_expectation`,
  `integral_user1_interference_prob`, `integral_sic1_interference_prob`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Jointly measurable threshold decoder and single-message DT expectation -/

/-- Threshold decoder selecting the smallest message index `m : Fin M` satisfying `U (c m) y`, or
`0` if no codeword passes the threshold. -/
@[expose] def dtDecoder {α β : Type*} {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)] (c : Fin M → α) (y : β) : Fin M :=
  if h : ∃ m : Fin M, U (c m) y then
    (Finset.univ.filter fun m : Fin M ↦ U (c m) y).min'
      (Finset.filter_nonempty_iff.mpr
        (by rcases h with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩))
  else 0

/-- Defining formula for `dtDecoder`. -/
theorem dtDecoder_def {α β : Type*} {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)] (c : Fin M → α) (y : β) :
    dtDecoder U c y =
      if h : ∃ m : Fin M, U (c m) y then
        (Finset.univ.filter fun m : Fin M ↦ U (c m) y).min'
          (Finset.filter_nonempty_iff.mpr
            (by rcases h with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩))
      else 0 := rfl

/-- Whenever some codeword `c m` satisfies `U (c m) y`, the decoded message `dtDecoder U c y`
also satisfies `U (c (dtDecoder U c y)) y`. -/
theorem dtDecoder_spec {α β : Type*} {M : ℕ} [NeZero M]
    (U : α → β → Prop) [∀ x y, Decidable (U x y)] (c : Fin M → α) (y : β)
    (h : ∃ m : Fin M, U (c m) y) :
    U (c (dtDecoder U c y)) y := by
  simp only [dtDecoder_def, h, ↓reduceDIte]
  have hmem := Finset.min'_mem (Finset.univ.filter fun m : Fin M ↦ U (c m) y)
    (Finset.filter_nonempty_iff.mpr
      (by rcases h with ⟨m, hm⟩; exact ⟨m, Finset.mem_univ m, hm⟩))
  exact (Finset.mem_filter.mp hmem).2

/-- Joint measurability of `dtDecoder` in `(c, y) : (Fin M → α) × β` when `U` is jointly
measurable. -/
theorem measurable_dtDecoder_uncurry {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} [NeZero M] (U : α → β → Prop) [∀ x y, Decidable (U x y)]
    (hU : MeasurableSet {z : α × β | U z.1 z.2}) :
    Measurable (fun p : (Fin M → α) × β ↦ dtDecoder U p.1 p.2) := by
  classical
  refine measurable_to_countable fun p₀ ↦ ?_
  generalize dtDecoder U p₀.1 p₀.2 = m
  let A : Fin M → Set ((Fin M → α) × β) := fun k ↦ {p | U (p.1 k) p.2}
  have hA : ∀ k : Fin M, MeasurableSet (A k) := fun k ↦ by
    change MeasurableSet ((fun p : (Fin M → α) × β ↦ (p.1 k, p.2)) ⁻¹' {z : α × β | U z.1 z.2})
    exact hU.preimage (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)
  by_cases hm0 : m = (0 : Fin M)
  · subst hm0
    have heq : (fun p : (Fin M → α) × β ↦ dtDecoder U p.1 p.2) ⁻¹' {(0 : Fin M)} =
        A 0 ∪ ⋂ k : Fin M, (A k)ᶜ := by
      ext p
      simp only [Set.mem_preimage, dtDecoder_def, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, A]
      split_ifs with hex
      · constructor
        · intro h
          left
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (p.1 k) p.2)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          rw [h] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · rintro (h0 | hnone)
          · exact le_antisymm
              (Finset.min'_le _ 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩))
              (Fin.zero_le _)
          · exfalso; rcases hex with ⟨k, hk⟩; exact hnone k hk
      · exact ⟨fun _ ↦ Or.inr (by push Not at hex; exact hex), fun _ ↦ rfl⟩
    rw [heq]
    exact (hA 0).union (MeasurableSet.iInter fun k ↦ (hA k).compl)
  · have heq : (fun p : (Fin M → α) × β ↦ dtDecoder U p.1 p.2) ⁻¹' {m} =
        A m ∩ ⋂ k ∈ Finset.univ.filter (· < m), (A k)ᶜ := by
      ext p
      simp only [Set.mem_preimage, dtDecoder_def, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_ofPred_eq, A]
      split_ifs with hex
      · constructor
        · intro h
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (p.1 k) p.2)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          rw [h] at hmem
          refine ⟨(Finset.mem_filter.mp hmem).2, fun k hkm hUk ↦ ?_⟩
          have hle := Finset.min'_le (Finset.univ.filter fun k : Fin M ↦ U (p.1 k) p.2) k
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hUk⟩)
          rw [h] at hle
          exact not_lt.mpr hle hkm
        · rintro ⟨hm, hprev⟩
          refine le_antisymm
            (Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)) ?_
          by_contra hlt
          push Not at hlt
          have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ U (p.1 k) p.2)
            (Finset.filter_nonempty_iff.mpr
              (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_univ k, hk⟩))
          exact hprev _ hlt (Finset.mem_filter.mp hmem).2
      · exact ⟨fun h ↦ absurd h.symm hm0, fun ⟨hm, _⟩ ↦ absurd ⟨m, hm⟩ hex⟩
    rw [heq]
    exact (hA m).inter (Finset.measurableSet_biInter _ fun k _ ↦ (hA k).compl)

private lemma rcu_pairwise_confusion_dt {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {U : α → β → Prop} (hU : MeasurableSet {z : α × β | U z.1 z.2})
    {K_n : ℝ} (hK_bound : ∀ y, (∫ x, p x y ∂P_X) ≤ K_n * q y) (x' : α) :
    (∫ x, (κ x).real {y | U x' y} ∂P_X) ≤ K_n * Q.real {y | U x' y} := by
  have hp_meas_x : ∀ x, Measurable (p x) := fun x ↦
    hp_meas.comp (measurable_const.prodMk measurable_id)
  have hU_x : ∀ x, MeasurableSet {y | U x y} := fun x ↦
    hU.preimage (measurable_const.prodMk measurable_id)
  have hPair_meas : Measurable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) := by
    have hU' : MeasurableSet {w : (α × α) × β | U w.1.2 w.2} :=
      hU.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ENNReal.measurable_toReal.comp
      ((κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU')
  have hrew : ∀ x, (κ x).real {y | U x' y} = ∫ y in {y | U x' y}, p x y / q y ∂Q := fun x ↦
    withDensity_real_eq_setIntegral_ratio (hp_meas_x x) hq_meas (hp_nonneg x) hq_pos
      (hκ x) hQ (hU_x x')
  simp_rw [hrew]
  have hint_prod : Integrable (fun z : α × β ↦ p z.1 z.2 / q z.2)
      (P_X.prod (Q.restrict {y | U x' y})) := by
    have haes : AEStronglyMeasurable (fun z : α × β ↦ p z.1 z.2 / q z.2)
        (P_X.prod (Q.restrict {y | U x' y})) :=
      (hp_meas.div (hq_meas.comp measurable_snd)).aestronglyMeasurable
    have hprod_eq : (fun z : α × β ↦ p z.1 z.2 / q z.2) =
        Function.uncurry p / (q ∘ Prod.snd) := rfl
    rw [hprod_eq, integrable_prod_iff (hprod_eq ▸ haes)]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · refine IntegrableOn.mono_set ?_ (Set.subset_univ _)
      rw [integrableOn_univ]
      by_contra hnot
      have h1 := withDensity_real_eq_setIntegral_ratio (hp_meas_x x) hq_meas
        (hp_nonneg x) hq_pos (hκ x) hQ MeasurableSet.univ
      have hnot' : ¬ Integrable (fun y ↦ p x y / q y) Q := hnot
      have huniv : (κ x).real univ = 1 := by simp [measureReal_def]
      rw [setIntegral_univ, integral_undef hnot', huniv] at h1
      linarith
    · have heq_norm : (fun x ↦ ∫ y in {y | U x' y}, ‖p x y / q y‖ ∂Q) =
          fun x ↦ (κ x).real {y | U x' y} := by
        ext x
        simp_rw [Real.norm_of_nonneg (div_nonneg (hp_nonneg x _) (hq_pos _).le)]
        exact (hrew x).symm
      change Integrable (fun x ↦ ∫ y in {y | U x' y}, ‖p x y / q y‖ ∂Q) P_X
      simp_rw [heq_norm]
      have hm' : Measurable (fun x : α ↦ (κ x).real {y | U x' y}) :=
        hPair_meas.comp (measurable_id.prodMk measurable_const)
      exact Integrable.of_bound hm'.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_integral_swap hint_prod]
  calc ∫ y in {y | U x' y}, ∫ x, p x y / q y ∂P_X ∂Q
      = ∫ y in {y | U x' y}, (∫ x, p x y ∂P_X) / q y ∂Q := by
        refine setIntegral_congr_fun (hU_x x') fun y _ ↦ ?_
        exact integral_div (q y) (fun x ↦ p x y)
    _ ≤ ∫ y in {y | U x' y}, K_n ∂Q := by
        refine setIntegral_mono_on ?_
          (integrableOn_const (hs := measure_ne_top Q _)) (hU_x x') fun y _ ↦ ?_
        · exact hint_prod.integral_prod_right.congr
            (Eventually.of_forall fun y ↦ integral_div (q y) (fun x ↦ p x y))
        · exact (div_le_iff₀ (hq_pos y)).mpr (hK_bound y)
    _ = K_n * Q.real {y | U x' y} := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]

/-- Expected single-message error probability of `dtDecoder` over an i.i.d. random codebook
drawn from `P_X`, bounded by the averaged outage term plus `K_n * M` times the averaged confusion
term. -/
theorem dt_single_expectation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {p : α → β → ℝ} {q : β → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable q)
    (hp_nonneg : ∀ x y, 0 ≤ p x y) (hq_pos : ∀ y, 0 < q y)
    {κ : Kernel α β} [IsMarkovKernel κ] {Q : Measure β} [IsProbabilityMeasure Q]
    (hκ : ∀ x, κ x = μ.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hQ : Q = μ.withDensity fun y ↦ ENNReal.ofReal (q y))
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {U : α → β → Prop} [∀ x y, Decidable (U x y)]
    (hU : MeasurableSet {z : α × β | U z.1 z.2})
    {K_n : ℝ} (hK_nonneg : 0 ≤ K_n)
    (hK_bound : ∀ y, (∫ x, p x y ∂P_X) ≤ K_n * q y)
    {M : ℕ} [NeZero M] (m : Fin M) :
    (∫ c : Fin M → α, (κ (c m)).real {y | dtDecoder U c y ≠ m}
        ∂(Measure.pi fun _ : Fin M ↦ P_X)) ≤
      (∫ x, (κ x).real {y | ¬ U x y} ∂P_X) +
        K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) := by
  classical
  let μ_Pi : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ P_X
  have hdt_meas := measurable_dtDecoder_uncurry (M := M) U hU
  have hLHS_meas : Measurable (fun c : Fin M → α ↦ (κ (c m)).real {y | dtDecoder U c y ≠ m}) := by
    have hE : MeasurableSet {w : (Fin M → α) × β | dtDecoder U w.1 w.2 ≠ m} :=
      (MeasurableSet.singleton m).compl.preimage hdt_meas
    exact ENNReal.measurable_toReal.comp
      ((κ.comap (fun c : Fin M → α ↦ c m)
        (measurable_pi_apply m)).measurable_kernel_prodMk_left hE)
  have hLHS_int : Integrable
      (fun c : Fin M → α ↦ (κ (c m)).real {y | dtDecoder U c y ≠ m}) μ_Pi :=
    Integrable.of_bound hLHS_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hUx_meas : Measurable (fun x : α ↦ (κ x).real {y | ¬ U x y}) :=
    ENNReal.measurable_toReal.comp (κ.measurable_kernel_prodMk_left hU.compl)
  have hUQ_meas : Measurable (fun x : α ↦ Q.real {y | U x y}) :=
    ENNReal.measurable_toReal.comp ((Kernel.const α Q).measurable_kernel_prodMk_left hU)
  have hPair_meas : Measurable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) := by
    have hU' : MeasurableSet {w : (α × α) × β | U w.1.2 w.2} :=
      hU.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ENNReal.measurable_toReal.comp
      ((κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU')
  have h_out_int_c : Integrable (fun c : Fin M → α ↦ (κ (c m)).real {y | ¬ U (c m) y}) μ_Pi :=
    Integrable.of_bound (hUx_meas.comp (measurable_pi_apply m)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_pair_int_c : ∀ m' : Fin M,
      Integrable (fun c : Fin M → α ↦ (κ (c m)).real {y | U (c m') y}) μ_Pi := fun m' ↦
    Integrable.of_bound
      ((hPair_meas.comp ((measurable_pi_apply (X := fun _ : Fin M ↦ α) m).prodMk
        (measurable_pi_apply (X := fun _ : Fin M ↦ α) m'))).aestronglyMeasurable)
      1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_sum_int : Integrable
      (fun c : Fin M → α ↦ ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) μ_Pi := by
    have h_fsum : ∀ (s : Finset (Fin M)),
        Integrable (fun c : Fin M → α ↦ ∑ m' ∈ s, (κ (c m)).real {y | U (c m') y}) μ_Pi := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (h_pair_int_c a).add ih
    exact h_fsum _
  have h_sum_val : (∫ c : Fin M → α,
        ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) =
      ∑ m' ∈ Finset.univ.erase m, ∫ c : Fin M → α, (κ (c m)).real {y | U (c m') y} ∂μ_Pi := by
    have h_fsum : ∀ (s : Finset (Fin M)),
        (∫ c : Fin M → α, ∑ m' ∈ s, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) =
          ∑ m' ∈ s, ∫ c : Fin M → α, (κ (c m)).real {y | U (c m') y} ∂μ_Pi := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ih_int : Integrable
            (fun c : Fin M → α ↦ ∑ m' ∈ s, (κ (c m)).real {y | U (c m') y}) μ_Pi := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | insert b s hb ih2 => simp_rw [Finset.sum_insert hb]; exact (h_pair_int_c b).add ih2
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (h_pair_int_c a) ih_int, ih]
    exact h_fsum _
  have hpoint : ∀ c : Fin M → α, (κ (c m)).real {y | dtDecoder U c y ≠ m} ≤
      (κ (c m)).real {y | ¬ U (c m) y} +
        ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y} := fun c ↦ by
    have hsub : {y | dtDecoder U c y ≠ m} ⊆
        {y | ¬ U (c m) y} ∪ ⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y} := by
      intro y hy
      by_cases hUm : U (c m) y
      · right
        simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
        exact ⟨dtDecoder U c y, hy, dtDecoder_spec U c y ⟨m, hUm⟩⟩
      · exact Or.inl hUm
    calc (κ (c m)).real {y | dtDecoder U c y ≠ m}
        ≤ (κ (c m)).real ({y | ¬ U (c m) y} ∪
            ⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y}) := measureReal_mono hsub
      _ ≤ (κ (c m)).real {y | ¬ U (c m) y} +
            (κ (c m)).real (⋃ m' ∈ Finset.univ.erase m, {y | U (c m') y}) :=
          measureReal_union_le _ _
      _ ≤ (κ (c m)).real {y | ¬ U (c m) y} +
            ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y} := by
          gcongr; exact measureReal_biUnion_finset_le _ _
  have h_outage_int : (∫ c, (κ (c m)).real {y | ¬ U (c m) y} ∂μ_Pi) =
      ∫ x, (κ x).real {y | ¬ U x y} ∂P_X := by
    have hmp := measurePreserving_eval (fun _ : Fin M ↦ P_X) m
    calc ∫ c, (κ (c m)).real {y | ¬ U (c m) y} ∂Measure.pi (fun _ : Fin M ↦ P_X)
        = ∫ x, (κ x).real {y | ¬ U x y}
            ∂(Measure.pi (fun _ : Fin M ↦ P_X)).map (Function.eval m) :=
          (integral_map hmp.measurable.aemeasurable hUx_meas.aestronglyMeasurable).symm
      _ = ∫ x, (κ x).real {y | ¬ U x y} ∂P_X := by rw [hmp.map_eq]
  have hconf := rcu_pairwise_confusion_dt hp_meas hq_meas hp_nonneg hq_pos hκ hQ hU hK_bound
  have h_pair_int : ∀ m' ∈ Finset.univ.erase m,
      (∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) ≤
        K_n * (∫ x, Q.real {y | U x y} ∂P_X) := by
    intro m' hm'
    have hne : m' ≠ m := Finset.ne_of_mem_erase hm'
    let g : Fin 2 → Fin M := fun i ↦ if i = 0 then m else m'
    have hg : Function.Injective g := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g, hne.symm]
    have hmap_pi : μ_Pi.map (fun c : Fin M → α ↦ fun i : Fin 2 ↦ c (g i)) =
        Measure.pi fun _ : Fin 2 ↦ P_X := by
      have hk := kernelPi_map_comp (fun _ : Fin M ↦ Kernel.const Unit P_X) hg
      have hk0 := Kernel.ext_iff.mp hk ()
      rw [Kernel.map_apply _ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i))] at hk0
      simpa only [μ_Pi, kernelPi_apply, Kernel.const_apply] using hk0
    have hmp : MeasurePreserving (fun c : Fin M → α ↦ fun i : Fin 2 ↦ c (g i))
        μ_Pi (Measure.pi fun _ : Fin 2 ↦ P_X) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g i), hmap_pi⟩
    have hPair_pi_meas : Measurable (fun w : Fin 2 → α ↦ (κ (w 0)).real {y | U (w 1) y}) :=
      hPair_meas.comp ((measurable_pi_apply (X := fun _ : Fin 2 ↦ α) 0).prodMk
        (measurable_pi_apply (X := fun _ : Fin 2 ↦ α) 1))
    let e2 : (Fin 2 → α) ≃ᵐ α × α := MeasurableEquiv.finTwoArrow
    have hmap2 : (Measure.pi fun _ : Fin 2 ↦ P_X).map e2 = P_X.prod P_X := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply e2.measurable (hs.prod ht)]
      have hpre : e2 ⁻¹' (s ×ˢ t) = Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then s else t) := by
        ext w
        simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, Set.mem_prod,
          Set.mem_pi, Set.mem_univ, forall_true_left, e2]
        refine ⟨fun h i ↦ ?_, fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
        fin_cases i <;> simp [h]
      rw [hpre, Measure.pi_pi, Fin.prod_univ_two]; simp
    have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 2 ↦ P_X) (P_X.prod P_X) :=
      ⟨e2.measurable, hmap2⟩
    have hstep1 : (∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi) =
        ∫ z : α × α, (κ z.1).real {y | U z.2 y} ∂(P_X.prod P_X) := by
      calc ∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi
          = ∫ w : Fin 2 → α, (κ (w 0)).real {y | U (w 1) y}
              ∂(μ_Pi.map (fun c i ↦ c (g i))) := by
            have := (integral_map (μ := μ_Pi) hmp.measurable.aemeasurable
              hPair_pi_meas.aestronglyMeasurable).symm
            simpa only [Function.comp_apply, g, ↓reduceIte, one_ne_zero] using this
        _ = ∫ w : Fin 2 → α, (κ (w 0)).real {y | U (w 1) y} ∂(Measure.pi fun _ : Fin 2 ↦ P_X) := by
            rw [hmp.map_eq]
        _ = ∫ z : α × α, (κ z.1).real {y | U z.2 y}
              ∂((Measure.pi fun _ : Fin 2 ↦ P_X).map e2) := by
            have := (integral_map (μ := Measure.pi fun _ : Fin 2 ↦ P_X)
              hmp2.measurable.aemeasurable hPair_meas.aestronglyMeasurable).symm
            simpa only [Function.comp_apply, e2, MeasurableEquiv.finTwoArrow_apply] using this
        _ = ∫ z : α × α, (κ z.1).real {y | U z.2 y} ∂(P_X.prod P_X) := by rw [hmp2.map_eq]
    rw [hstep1]
    have hint_prod2 : Integrable (fun z : α × α ↦ (κ z.1).real {y | U z.2 y}) (P_X.prod P_X) :=
      Integrable.of_bound hPair_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_prod_symm _ hint_prod2]
    calc ∫ x', ∫ x, (κ x).real {y | U x' y} ∂P_X ∂P_X
        ≤ ∫ x', K_n * Q.real {y | U x' y} ∂P_X := by
          refine integral_mono ?_
            ((Integrable.of_bound hUQ_meas.aestronglyMeasurable 1
              (Eventually.of_forall fun _ ↦ by
                rw [Real.norm_of_nonneg measureReal_nonneg]
                exact measureReal_le_one)).const_mul K_n)
            hconf
          simpa only [] using hint_prod2.integral_prod_right
      _ = K_n * ∫ x', Q.real {y | U x' y} ∂P_X := integral_const_mul _ _
  calc ∫ c, (κ (c m)).real {y | dtDecoder U c y ≠ m} ∂μ_Pi
      ≤ ∫ c, ((κ (c m)).real {y | ¬ U (c m) y} +
            ∑ m' ∈ Finset.univ.erase m, (κ (c m)).real {y | U (c m') y}) ∂μ_Pi :=
        integral_mono hLHS_int (h_out_int_c.add h_sum_int) hpoint
    _ = (∫ c, (κ (c m)).real {y | ¬ U (c m) y} ∂μ_Pi) +
          ∑ m' ∈ Finset.univ.erase m, ∫ c, (κ (c m)).real {y | U (c m') y} ∂μ_Pi := by
        rw [integral_add h_out_int_c h_sum_int, h_sum_val]
    _ ≤ (∫ x, (κ x).real {y | ¬ U x y} ∂P_X) +
          ∑ _m' ∈ Finset.univ.erase m, (K_n * ∫ x, Q.real {y | U x y} ∂P_X) := by
        rw [h_outage_int]
        exact add_le_add_right (Finset.sum_le_sum h_pair_int) _
    _ ≤ (∫ x, (κ x).real {y | ¬ U x y} ∂P_X) +
          K_n * (M : ℝ) * (∫ x, Q.real {y | U x y} ∂P_X) := by
        have hcard : ((Finset.univ.erase m).card : ℝ) ≤ M := by
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
        have hnn : 0 ≤ K_n * ∫ x, Q.real {y | U x y} ∂P_X :=
          mul_nonneg hK_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)
        have hsum_c : (∑ _m' ∈ Finset.univ.erase m, (K_n * ∫ x, Q.real {y | U x y} ∂P_X)) =
            ((Finset.univ.erase m).card : ℝ) * (K_n * ∫ x, Q.real {y | U x y} ∂P_X) := by simp
        rw [hsum_c]
        have hmul : ((Finset.univ.erase m).card : ℝ) * (K_n * ∫ x, Q.real {y | U x y} ∂P_X) ≤
            (M : ℝ) * (K_n * ∫ x, Q.real {y | U x y} ∂P_X) :=
          mul_le_mul_of_nonneg_right hcard hnn
        linarith

/-! ### Channel marginal, shift invariance, and Gaussian-interference expectation lemmas -/

/-- Additive white Gaussian noise channel law as pushforward of `stdGaussian`. -/
theorem p2pChannelKernel_awgn_eq_map_stdGaussian (n : ℕ) (g : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    p2pChannelKernel (awgnSingleKernel g) id x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt g * x i + z i) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  have hprod_map : (Measure.pi fun i : Fin n ↦
      (awgnSingleKernel g).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' (id i))
        ((measurable_pi_apply (id i)).comp (WithLp.measurable_ofLp 2 _)) x) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt g * x i + w i) := by
    refine Measure.pi_eq fun t ht ↦ ?_
    have hmeas_shift : Measurable (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt g * x i + w i) :=
      by fun_prop
    rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
    have hpre_pi : (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt g * x i + w i) ⁻¹'
        Set.pi Set.univ t =
        Set.pi Set.univ (fun i : Fin n ↦ (fun z ↦ Real.sqrt g * x i + z) ⁻¹' t i) := by
      ext w; simp [Set.mem_pi]
    rw [hpre_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Kernel.comap_apply, awgnSingleKernel_apply,
      ← Measure.map_apply (measurable_const_add _) (ht i),
      gaussianReal_map_const_add, zero_add]
    rfl
  rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
    kernelPi_apply, hprod_map, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  rfl

/-- Translation invariance of `p2pChannelKernel (awgnSingleKernel g) id` under subtracting
`√g • u` in SIC Phase 2. -/
theorem p2pChannelKernel_awgn_map_sub (n : ℕ) (g : ℝ)
    (u x : EuclideanSpace ℝ (Fin n)) :
    (p2pChannelKernel (awgnSingleKernel g) id (u + x)).map
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun j : Fin n ↦ y j - Real.sqrt g * u j) =
      p2pChannelKernel (awgnSingleKernel g) id x := by
  have hshift_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun j : Fin n ↦ y j - Real.sqrt g * u j) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).sub_const _)
  have hadd_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun j : Fin n ↦ Real.sqrt g * (u + x) j + z j) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
  rw [p2pChannelKernel_awgn_eq_map_stdGaussian n g (u + x),
    p2pChannelKernel_awgn_eq_map_stdGaussian n g x,
    Measure.map_map hshift_meas hadd_meas]
  congr 1
  ext z j
  change (Real.sqrt g * (u + x) j + z j) - Real.sqrt g * u j = Real.sqrt g * x j + z j
  rw [PiLp.add_apply]
  ring

/-- User 1 marginal output law of `hbChannelKernel (hbgbcSingleKernel h₁ h₂)`. -/
theorem hbChannelKernel_hbgbc_map_fst (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁)
    (x : EuclideanSpace ℝ (Fin n₁)) :
    (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn x).map Prod.fst =
      p2pChannelKernel (awgnSingleKernel h₁) id x := by
  rw [← Kernel.map_apply _ measurable_fst, hbChannelKernel_map_fst,
    p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
    Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply, kernelPi_apply]
  congr 1
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.fst_apply,
    ← Kernel.map_apply _ measurable_fst, hbgbcSingleKernel_map_fst, awgnSingleKernel_apply]
  rfl

/-- User 2 marginal output law of `hbChannelKernel (hbgbcSingleKernel h₁ h₂)` on a superposition
codeword `x₁ + zeroPadRight hn x₂`. -/
theorem hbChannelKernel_hbgbc_map_snd_add (h₁ h₂ : ℝ) {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁)
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (x₁ + zeroPadRight hn x₂)).map Prod.snd =
      p2pChannelKernel (awgnSingleKernel h₂) id (prefixVec hn x₁ + x₂) := by
  rw [← Kernel.map_apply _ measurable_snd, hbChannelKernel_map_snd,
    p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
    Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply, kernelPi_apply]
  congr 1
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.snd_apply,
    ← Kernel.map_apply _ measurable_snd, hbgbcSingleKernel_map_snd,
    awgnSingleKernel_apply, awgnSingleKernel_apply]
  congr 2
  rw [PiLp.add_apply, zeroPadRight_castLE, PiLp.add_apply, prefixVec_apply]
  rfl

/-- Averaging User 1's pre-normalized AWGN error event over `x₂ ~ iidGaussianCodebook n₂ P_bar`
equals the probability under `user1EffKernel h₁ P_bar n₁ n₂ x₁`. -/
theorem integral_user1_interference_prob {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {h₁ P_bar : ℝ}
    (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar) (x₁ : EuclideanSpace ℝ (Fin n₁))
    {E : Set (EuclideanSpace ℝ (Fin n₁))} (hE : MeasurableSet E) :
    (∫ x₂ : EuclideanSpace ℝ (Fin n₂),
      (p2pChannelKernel (awgnSingleKernel h₁) id (x₁ + zeroPadRight hn x₂)).real
        ((user1Normalize h₁ P_bar n₂) ⁻¹' E)
      ∂(iidGaussianCodebook n₂ P_bar)) =
      (user1EffKernel h₁ P_bar n₁ n₂ x₁).real E := by
  let normFn := user1Normalize h₁ P_bar n₂ (n₁ := n₁)
  have hnorm_meas : Measurable normFn :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).div_const _)
  let Φ : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) :=
    fun p ↦ normFn (WithLp.toLp 2 fun i : Fin n₁ ↦
      Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn p.1 i + p.2 i)
  have hΦ_meas : Measurable Φ := by
    refine hnorm_meas.comp ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_))
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        zeroPadRight hn p.1 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp
        ((measurable_zeroPadRight hn).comp measurable_fst)
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₁) ↦
        p.2 i) :=
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd
    exact (measurable_const.add (measurable_const.mul hp1)).add hp2
  have hmeas_E : MeasurableSet (normFn ⁻¹' E) := hE.preimage hnorm_meas
  have hlaw_E : (user1EffKernel h₁ P_bar n₁ n₂ x₁) E =
      ((iidGaussianCodebook n₂ P_bar).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n₁)))) (Φ ⁻¹' E) := by
    rw [← user1Normalize_interference_law hn hh₁ hP x₁, Measure.map_apply hΦ_meas hE]
  rw [Measure.prod_apply (hE.preimage hΦ_meas)] at hlaw_E
  have h_eq_fn : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      (stdGaussian (EuclideanSpace ℝ (Fin n₁))) (Prod.mk x₂ ⁻¹' (Φ ⁻¹' E)) =
        (p2pChannelKernel (awgnSingleKernel h₁) id (x₁ + zeroPadRight hn x₂)) (normFn ⁻¹' E) := by
    intro x₂
    have hpre : Prod.mk x₂ ⁻¹' (Φ ⁻¹' E) =
        (fun z : EuclideanSpace ℝ (Fin n₁) ↦
          WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt h₁ * (x₁ + zeroPadRight hn x₂) i + z i) ⁻¹' (normFn ⁻¹' E) := by
      ext z
      simp only [Set.mem_preimage, Φ, PiLp.add_apply]
      have hvec : (WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt h₁ * x₁ i + Real.sqrt h₁ * zeroPadRight hn x₂ i + z i) =
          (WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt h₁ * (x₁ i + zeroPadRight hn x₂ i) + z i) := by
        ext i; simp; ring
      rw [hvec]
    have hmap_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n₁) ↦
        WithLp.toLp 2 fun i : Fin n₁ ↦
          Real.sqrt h₁ * (x₁ + zeroPadRight hn x₂) i + z i) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        measurable_const.add ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
    rw [hpre, ← Measure.map_apply hmap_meas hmeas_E, p2pChannelKernel_awgn_eq_map_stdGaussian]
  have hf_meas : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
      (p2pChannelKernel (awgnSingleKernel h₁) id (x₁ + zeroPadRight hn x₂)).real
        (normFn ⁻¹' E)) := by
    have hadd_meas : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ x₁ + zeroPadRight hn x₂) :=
      measurable_const.add (measurable_zeroPadRight hn)
    exact ENNReal.measurable_toReal.comp
      (((p2pChannelKernel (awgnSingleKernel h₁) id).comap _ hadd_meas).measurable_coe hmeas_E)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hf_meas.aestronglyMeasurable]
  have hlint_eq : (∫⁻ x₂, ENNReal.ofReal
        ((p2pChannelKernel (awgnSingleKernel h₁) id (x₁ + zeroPadRight hn x₂)).real
          (normFn ⁻¹' E)) ∂iidGaussianCodebook n₂ P_bar) =
      user1EffKernel h₁ P_bar n₁ n₂ x₁ E := by
    rw [hlaw_E]
    refine lintegral_congr fun x₂ ↦ ?_
    rw [h_eq_fn x₂, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlint_eq, measureReal_def]

/-- Averaging User 2 SIC Phase 1's pre-normalized AWGN error event over
`x₂ ~ iidGaussianCodebook n₂ P_bar` equals the probability under
`p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)`. -/
theorem integral_sic1_interference_prob {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {h₂ P_bar : ℝ}
    (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) (x₁ : EuclideanSpace ℝ (Fin n₁))
    {E : Set (EuclideanSpace ℝ (Fin n₂))} (hE : MeasurableSet E) :
    (∫ x₂ : EuclideanSpace ℝ (Fin n₂),
      (p2pChannelKernel (awgnSingleKernel h₂) id (prefixVec hn x₁ + x₂)).real
        ((sic1Normalize h₂ P_bar) ⁻¹' E)
      ∂(iidGaussianCodebook n₂ P_bar)) =
      (p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id
        (prefixVec hn x₁)).real E := by
  let normFn := sic1Normalize h₂ P_bar (n₂ := n₂)
  have hnorm_meas : Measurable normFn := measurable_sic1Normalize h₂ P_bar n₂
  let x₁p : EuclideanSpace ℝ (Fin n₂) := prefixVec hn x₁
  let Φ : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) :=
    fun p ↦ normFn (WithLp.toLp 2 fun j : Fin n₂ ↦
      Real.sqrt h₂ * x₁p j + Real.sqrt h₂ * p.1 j + p.2 j)
  have hΦ_meas : Measurable Φ := by
    refine hnorm_meas.comp ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_))
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        p.1 j) := ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp measurable_fst
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        p.2 j) := ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd
    exact (measurable_const.add (measurable_const.mul hp1)).add hp2
  have hmeas_E : MeasurableSet (normFn ⁻¹' E) := hE.preimage hnorm_meas
  have hlaw_E : p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id x₁p E =
      ((iidGaussianCodebook n₂ P_bar).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n₂)))) (Φ ⁻¹' E) := by
    rw [← sic1Normalize_interference_law hh₂ hP x₁p, Measure.map_apply hΦ_meas hE]
  rw [Measure.prod_apply (hE.preimage hΦ_meas)] at hlaw_E
  have h_eq_fn : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      (stdGaussian (EuclideanSpace ℝ (Fin n₂))) (Prod.mk x₂ ⁻¹' (Φ ⁻¹' E)) =
        (p2pChannelKernel (awgnSingleKernel h₂) id (x₁p + x₂)) (normFn ⁻¹' E) := by
    intro x₂
    have hpre : Prod.mk x₂ ⁻¹' (Φ ⁻¹' E) =
        (fun z : EuclideanSpace ℝ (Fin n₂) ↦
          WithLp.toLp 2 fun j : Fin n₂ ↦
            Real.sqrt h₂ * (x₁p + x₂) j + z j) ⁻¹' (normFn ⁻¹' E) := by
      ext z
      simp only [Set.mem_preimage, Φ, PiLp.add_apply]
      have hvec : (WithLp.toLp 2 fun j : Fin n₂ ↦
            Real.sqrt h₂ * x₁p j + Real.sqrt h₂ * x₂ j + z j) =
          (WithLp.toLp 2 fun j : Fin n₂ ↦
            Real.sqrt h₂ * (x₁p j + x₂ j) + z j) := by
        ext j; simp; ring
      rw [hvec]
    have hmap_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n₂) ↦
        WithLp.toLp 2 fun j : Fin n₂ ↦ Real.sqrt h₂ * (x₁p + x₂) j + z j) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        measurable_const.add ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
    rw [hpre, ← Measure.map_apply hmap_meas hmeas_E, p2pChannelKernel_awgn_eq_map_stdGaussian]
  have hf_meas : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
      (p2pChannelKernel (awgnSingleKernel h₂) id (x₁p + x₂)).real (normFn ⁻¹' E)) := by
    have hadd_meas : Measurable (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ x₁p + x₂) :=
      measurable_const.add measurable_id
    exact ENNReal.measurable_toReal.comp
      (((p2pChannelKernel (awgnSingleKernel h₂) id).comap _ hadd_meas).measurable_coe hmeas_E)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hf_meas.aestronglyMeasurable]
  have hlint_eq : (∫⁻ x₂, ENNReal.ofReal
        ((p2pChannelKernel (awgnSingleKernel h₂) id (x₁p + x₂)).real (normFn ⁻¹' E))
        ∂iidGaussianCodebook n₂ P_bar) =
      p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id x₁p E := by
    rw [hlaw_E]
    refine lintegral_congr fun x₂ ↦ ?_
    rw [h_eq_fn x₂, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlint_eq, measureReal_def]

/-- Measurability of `compositeShellSet n₂ n₁ hn P`. -/
theorem measurableSet_compositeShellSet (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁) (P : ℝ) :
    MeasurableSet (compositeShellSet n₂ n₁ hn P) := by
  have hset : compositeShellSet n₂ n₁ hn P =
      {x | (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2) = (n₂ : ℝ) * P} ∩
        {x | (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k.1, by omega⟩ ^ 2) = ((n₁ - n₂ : ℕ) : ℝ) * P} := rfl
  have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n₁) |
      (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2) = (n₂ : ℝ) * P} :=
    (measurableSet_singleton _).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _)).pow_const 2)
  have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n₁) |
      (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k.1, by omega⟩ ^ 2) = ((n₁ - n₂ : ℕ) : ℝ) * P} :=
    (measurableSet_singleton _).preimage
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply (⟨n₂ + k.1, by omega⟩ : Fin n₁)).comp
          (WithLp.measurable_ofLp 2 _)).pow_const 2)
  rw [hset]
  exact hm1.inter hm2

/-- Measurability of `spcSet n₂ P₂`. -/
theorem measurableSet_spcSet (n₂ : ℕ) (P₂ : ℝ) : MeasurableSet (spcSet n₂ P₂) :=
  measurableSet_le ((measurable_norm).pow_const 2) measurable_const

/-- Nonemptiness of `compositeShellSet n₂ n₁ hn P₁` whenever `1 ≤ n₂ ≤ n₁` and `0 ≤ P₁`. -/
theorem exists_mem_compositeShellSet {n₂ n₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) {P₁ : ℝ}
    (hP₁ : 0 ≤ P₁) : ∃ x₀ : EuclideanSpace ℝ (Fin n₁), x₀ ∈ compositeShellSet n₂ n₁ hn P₁ := by
  have : IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P₁) :=
    isProbabilityMeasure_compositeShellMeasure hn₂ hn P₁
  by_contra hnone
  push Not at hnone
  have hcompl : (compositeShellSet n₂ n₁ hn P₁)ᶜ = Set.univ := by ext x; simp [hnone x]
  have h0 := compositeShellMeasure_compl_compositeShellSet n₂ n₁ hn hP₁
  rw [hcompl, measure_univ] at h0
  exact one_ne_zero h0

end Papers.arxiv_2202_02110
