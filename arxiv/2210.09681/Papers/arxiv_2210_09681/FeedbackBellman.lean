module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09681.DiscountedMDP
public import Papers.arxiv_2210_09681.FeedbackPolicies

/-!
# Expectation Identity and Bellman Lower Bound for Feedback Causal Policies

Establishes the conditional expectation identity `E[A^φ(t)] = E[a_{t - g(t)}]` and the
finite-horizon average-cost Bellman lower bound `(T : ℝ) * θ - (K + λ) ≤ ∑_{t < T} E[C^φ(t)]`
for arbitrary piggybacked `FeedbackCausalPolicy N` policies on `jointMeasure`, used in the
regret analysis of Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for
Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- `integral_feedbackAoiiRV_eq_maoiiSeq`: `E[feedbackAoiiRV φ t] = E[maoiiSeq N p r (t - g(t))]`.
- `finiteHorizon_avgCost_bellman_lower_bound_feedback`: finite-horizon Bellman lower bound for
  any `φ : FeedbackCausalPolicy N`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Conditional MAoII Expectation Identity for Feedback Policies -/

section FeedbackBellman

private lemma integrable_of_bound_nat {N : ℕ} {μ : Measure (SourceChannelSpace N)}
    [IsProbabilityMeasure μ] (f : SourceChannelSpace N → ℕ) (g : ℕ → ℝ) (B : ℝ)
    (hf : Measurable f) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ B) : Integrable (fun ω ↦ g (f ω)) μ :=
  Integrable.of_bound ((measurable_of_countable g).comp hf).aestronglyMeasurable B
    (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (hg _).1]; exact (hg _).2)

private lemma lastReceptionTime_idle {N : ℕ} (X : ℕ → Fin N) (c : ℕ → Bool) (j : ℕ) :
    lastReceptionTime ⟨fun _ _ ↦ false⟩ X c j = 0 := by
  induction j with | zero => rfl | succ _ ih => simp [ih]

private lemma obsFeedbackOutcome_eq_none_of_lt {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) {t s : ℕ}
    (h1 : feedbackLastReceptionTime φ X c t < s) (h2 : s ≤ t) :
    obsFeedbackOutcome φ X c s = none := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [feedbackLastReceptionTime_succ] at h1; split_ifs at h1
    · omega
    · obtain rfl | hlt := Nat.eq_or_lt_of_le h2
      · simp_all
      · exact ih h1 (Nat.lt_succ_iff.mp hlt)

private lemma feedbackLastReceptionTime_congr_of_eq {N : ℕ} (φ : FeedbackCausalPolicy N)
    {X₁ X₂ : ℕ → Fin N} {c : ℕ → Bool} {g t : ℕ} (_hgt : g ≤ t)
    (hX : ∀ s ≤ g, X₁ s = X₂ s) (hg1 : feedbackLastReceptionTime φ X₁ c t = g) :
    feedbackLastReceptionTime φ X₂ c t = g := by
  have hout : ∀ s ≤ t, obsFeedbackOutcome φ X₁ c s = obsFeedbackOutcome φ X₂ c s := by
    intro s hst
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => simp [hX 0 (Nat.zero_le g)]
      | succ m =>
        have hhist : obsFeedbackHistory φ X₁ c (m + 1) = obsFeedbackHistory φ X₂ c (m + 1) :=
          funext fun i ↦ by
            simp only [obsFeedbackHistory_apply]; exact ih i.1 i.2 (by omega)
        by_cases hmg : m + 1 ≤ g
        · have hprev := histLastReception_le m (obsFeedbackHistory φ X₂ c (m + 1))
          simp only [obsFeedbackOutcome_succ, hhist, hX (m + 1) hmg]
          split_ifs <;> [rfl; rw [hX _ (by omega), hX _ (by omega)]; rfl]
        · have hnone := obsFeedbackOutcome_eq_none_of_lt φ X₁ c (by omega :
            feedbackLastReceptionTime φ X₁ c t < m + 1) hst
          rw [hnone, obsFeedbackOutcome_succ, ← hhist]
          rw [obsFeedbackOutcome_succ] at hnone
          by_cases hact : φ.act (m + 1) (obsFeedbackHistory φ X₁ c (m + 1)) && c (m + 1)
          · simp [hact] at hnone
          · simp [hact]
  have hrec : ∀ s ≤ t, feedbackLastReceptionTime φ X₁ c s = feedbackLastReceptionTime φ X₂ c s := by
    intro s hst
    induction s with
    | zero => rw [feedbackLastReceptionTime_zero, feedbackLastReceptionTime_zero]
    | succ s ih =>
      rw [feedbackLastReceptionTime_succ, feedbackLastReceptionTime_succ,
        show obsFeedbackHistory φ X₁ c (s + 1) = obsFeedbackHistory φ X₂ c (s + 1) from
          funext fun i ↦ by
            simp only [obsFeedbackHistory_apply]; exact hout i.1 (by omega),
        ih (by omega)]
  exact (hrec t le_rfl).symm.trans hg1

private lemma feedbackAoiiRV_eq_idle_shift {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) {g t : ℕ} (hgt : g ≤ t)
    (hg : feedbackLastReceptionTime φ X c t = g) :
    feedbackAoiiRV φ X c t =
      aoiiRV ⟨fun _ _ ↦ false⟩ (fun u ↦ X (g + u)) (fun _ ↦ false) (t - g) := by
  simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply, hg,
    aoiiRV_apply, lastCorrectTime_def, monitorEstimate_apply, lastReceptionTime_idle, add_zero]
  suffices ((Finset.range (t + 1)).sup fun s ↦ if X s = X g then s else 0) =
      g + (Finset.range (t - g + 1)).sup fun u ↦ if X (g + u) = X g then u else 0 by omega
  refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
  · have hst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hxs
    · by_cases hsg : s ≤ g
      · omega
      · have hle := Finset.le_sup (f := fun u ↦ if X (g + u) = X g then u else 0)
          (Finset.mem_range.mpr (by omega : s - g < t - g + 1))
        simp only [show g + (s - g) = s by omega, hxs, ↓reduceIte] at hle; omega
    · omega
  · have hg_le : g ≤ (Finset.range (t + 1)).sup fun s ↦ if X s = X g then s else 0 := by
      simpa using Finset.le_sup (f := fun s ↦ if X s = X g then s else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hgt))
    obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (t - g + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (fun u ↦ if X (g + u) = X g then u else 0)
    rw [hmax]; have huj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    split_ifs with hxu
    · simpa [hxu] using Finset.le_sup (f := fun s ↦ if X s = X g then s else 0)
        (Finset.mem_range.mpr (by omega : g + u < t + 1))
    · omega

private def stitchFin {N : ℕ} {g j : ℕ} (w : Fin (g + 1) → Fin N) (v : Fin (j + 1) → Fin N)
    (k : Fin (g + j + 1)) : Fin N :=
  if hk : k.1 < g + 1 then w ⟨k.1, hk⟩ else v ⟨k.1 - g, by omega⟩

private lemma prod_stitchFin {N : ℕ} (κ : Kernel (Fin N) (Fin N)) {g : ℕ}
    (w : Fin (g + 1) → Fin N) :
    ∀ (j : ℕ) (v : Fin (j + 1) → Fin N), v 0 = w (Fin.last g) →
      (∏ k : Fin (g + j), κ ((stitchFin w v) k.castSucc) {(stitchFin w v) k.succ}) =
        (∏ i : Fin g, κ (w i.castSucc) {w i.succ}) *
          (∏ u : Fin j, κ (v u.castSucc) {v u.succ})
  | 0, v, _ => by
    simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by
      have h1 : stitchFin w v i.castSucc = w i.castSucc := by
        simp only [stitchFin, Fin.val_castSucc, dite_eq_left (Nat.lt_succ_of_lt i.2)]; rfl
      have h2 : stitchFin w v i.succ = w i.succ := by
        simp only [stitchFin, Fin.val_succ, dite_eq_left (Nat.succ_lt_succ i.2)]; rfl
      rw [h1, h2]
  | j + 1, v, hv0 => by
    let v' : Fin (j + 1) → Fin N := fun u ↦ v u.castSucc
    have hpre : (∏ k : Fin (g + j),
        κ ((stitchFin w v) ⟨k.1, by omega⟩) {(stitchFin w v) ⟨k.1 + 1, by omega⟩}) =
        ∏ k : Fin (g + j), κ ((stitchFin w v') k.castSucc) {(stitchFin w v') k.succ} :=
      Finset.prod_congr rfl fun k _ ↦ by
        have h1 : stitchFin w v ⟨k.1, by omega⟩ = stitchFin w v' k.castSucc := by
          simp only [stitchFin, v', Fin.val_castSucc]; split_ifs <;> rfl
        have h2 : stitchFin w v ⟨k.1 + 1, by omega⟩ = stitchFin w v' k.succ := by
          simp only [stitchFin, v', Fin.val_succ]; split_ifs <;> rfl
        rw [h1, h2]
    have hl1 : stitchFin w v ⟨g + j, by omega⟩ = v (Fin.last j).castSucc := by
      simp only [stitchFin]; split_ifs
      · obtain rfl : j = 0 := by omega
        simpa [Fin.last] using hv0.symm
      · congr 1; apply Fin.ext; simp
    have hl2 : stitchFin w v ⟨g + j + 1, by omega⟩ = v (Fin.last (j + 1)) := by
      simp only [stitchFin, dite_eq_right (by omega : ¬(g + j + 1 < g + 1))]
      congr 1; exact Fin.ext (by dsimp; omega)
    change (∏ k : Fin ((g + j) + 1),
      κ ((stitchFin w v) k.castSucc) {(stitchFin w v) k.succ}) = _
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := j)]
    change (∏ k : Fin (g + j), κ (stitchFin w v ⟨k.1, by omega⟩)
        {stitchFin w v ⟨k.1 + 1, by omega⟩}) *
        κ (stitchFin w v ⟨g + j, by omega⟩) {stitchFin w v ⟨g + j + 1, by omega⟩} = _
    rw [hpre, prod_stitchFin κ w j v' hv0, hl1, hl2, mul_assoc]; rfl

private lemma markovChainLaw_stitch_apply {N : ℕ} (μ₀ : Measure (Fin N))
    (κ : Kernel (Fin N) (Fin N)) [IsMarkovKernel κ] {g j : ℕ} (w : Fin (g + 1) → Fin N)
    (v : Fin (j + 1) → Fin N) (hv0 : v 0 = w (Fin.last g)) :
    TauCeti.Probability.markovChainLaw μ₀ κ
        {X | (fun k : Fin (g + j + 1) ↦ X k.1) = stitchFin w v} =
      TauCeti.Probability.markovChainLaw μ₀ κ {X | (fun i : Fin (g + 1) ↦ X i.1) = w} *
        TauCeti.Probability.markovChainLaw (Measure.dirac (w (Fin.last g))) κ
          {Y | (fun u : Fin (j + 1) ↦ Y u.1) = v} := by
  have hsingle : ∀ (m : ℕ) (ν : Measure (Fin N)) (u : Fin (m + 1) → Fin N),
      TauCeti.Probability.markovChainLaw ν κ {X | (fun i : Fin (m + 1) ↦ X i.1) = u} =
        ν {u 0} * ∏ i : Fin m, κ (u i.castSucc) {u i.succ} := fun m ν u ↦ by
    rw [show {X : ℕ → Fin N | (fun i : Fin (m + 1) ↦ X i.1) = u} =
        (fun (X : ℕ → Fin N) (i : Fin (m + 1)) ↦ X i.1) ⁻¹' {u} by ext; simp,
      ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        (measurableSet_singleton u),
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  rw [hsingle, hsingle, hsingle, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (hv0.symm : w (Fin.last g) ∈ ({v 0} : Set (Fin N))),
    Pi.one_apply, one_mul,
    show stitchFin w v 0 = w 0 by simp [stitchFin], prod_stitchFin κ w j v hv0, mul_assoc]

private lemma haoii_eval_eq {N : ℕ} (j : ℕ) (X : ℕ → Fin N) (c : ℕ → Bool)
    (v : Fin (j + 1) → Fin N) (hv : ∀ u : Fin (j + 1), X u.1 = v u)
    (hrec : lastReceptionTime ⟨fun _ _ ↦ false⟩ X c j = 0) :
    (aoiiRV ⟨fun _ _ ↦ false⟩ X c j : ℝ) =
      (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix j v) (fun _ ↦ false) j : ℝ) := by
  congr 1
  have hrec_ext : lastReceptionTime ⟨fun _ _ ↦ false⟩ (extendPrefix j v) (fun _ ↦ false) j = 0 :=
    lastReceptionTime_idle _ _ j
  simp only [aoiiRV_apply, lastCorrectTime_def, monitorEstimate_apply, hrec, hrec_ext]
  congr 1; refine Finset.sup_congr rfl fun u hu ↦ ?_
  have huj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have h0 : X 0 = extendPrefix j v 0 := (hv 0).trans (extendPrefix_eq j v (Nat.zero_le j)).symm
  have hu_eq : X u = extendPrefix j v u :=
    (hv ⟨u, Nat.lt_succ_of_le huj⟩).trans (extendPrefix_eq j v huj).symm
  rw [hu_eq, h0]

private lemma dirCell_sum_eq_maoiiSeq {N : ℕ} [NeZero N] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) (xhat : Fin N) :
    let μDir := jointMeasure N (Measure.dirac xhat) p r hp hr hpr 0 le_rfl zero_le_one
    (∑ v : Fin (j + 1) → Fin N,
      μDir.real {ω' : SourceChannelSpace N | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v} *
        (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix j v) (fun _ ↦ false) j : ℝ)) =
      maoiiSeq N p r j := by
  classical
  intro μDir
  let φIdle : CausalPolicy N := ⟨fun _ _ ↦ false⟩
  let dirCell : (Fin (j + 1) → Fin N) → Set (SourceChannelSpace N) :=
    fun v ↦ {ω' | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v}
  have hdir_meas : ∀ v, MeasurableSet (dirCell v) := fun v ↦
    ((((measurable_pi_iff.mpr fun u : Fin (j + 1) ↦ measurable_pi_apply u.1).comp
      measurable_fst) : Measurable (fun (ω' : SourceChannelSpace N) (u : Fin (j + 1)) ↦
        ω'.1 u.1)) (measurableSet_singleton v))
  have hdir_int : Integrable (fun ω' : SourceChannelSpace N ↦
      (aoiiRV φIdle (fun s ↦ sourceState N s ω') (fun s ↦ channelGood N s ω') j : ℝ)) μDir :=
    Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_aoiiRV φIdle j)).aestronglyMeasurable (j : ℝ)
      (ae_of_all μDir fun ω' ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (aoiiRV_le_self _ _ _ j))
  have hmaoii : ∫ ω', (aoiiRV φIdle (fun s ↦ sourceState N s ω')
      (fun s ↦ channelGood N s ω') j : ℝ) ∂μDir = maoiiSeq N p r j := by
    rw [integral_aoiiRV_eq_maoiiSeq]
    simp_rw [show ∀ ω' : SourceChannelSpace N, lastReceptionTime φIdle
        (fun s ↦ sourceState N s ω') (fun s ↦ channelGood N s ω') j = 0 from
      fun _ ↦ lastReceptionTime_idle _ _ j]
    simp
  rw [← hmaoii, ← setIntegral_univ, show (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ v ∈ (Finset.univ : Finset (Fin (j + 1) → Fin N)), dirCell v by ext; simp [dirCell],
    integral_biUnion_finset Finset.univ (fun v _ ↦ hdir_meas v)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      (fun _ _ ↦ hdir_int.integrableOn)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hterm : ∫ x in dirCell v, (aoiiRV φIdle (fun s ↦ sourceState N s x)
      (fun s ↦ channelGood N s x) j : ℝ) ∂μDir =
      μDir.real (dirCell v) * (aoiiRV φIdle (extendPrefix j v) (fun _ ↦ false) j : ℝ) := by
    have heq : Set.EqOn (fun x : SourceChannelSpace N ↦
        (aoiiRV φIdle (fun s ↦ sourceState N s x) (fun s ↦ channelGood N s x) j : ℝ))
        (fun _ ↦ (aoiiRV φIdle (extendPrefix j v) (fun _ ↦ false) j : ℝ)) (dirCell v) :=
      fun ω' (hω' : (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v) ↦
        haoii_eval_eq j (fun s ↦ sourceState N s ω') (fun s ↦ channelGood N s ω') v
          (fun u ↦ congrFun hω' u) (lastReceptionTime_idle _ _ j)
    rw [setIntegral_congr_fun (hdir_meas v) heq, setIntegral_const, smul_eq_mul]
  exact hterm.symm

private lemma cell_eq_rect_and_meas {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ) (g : Fin (t + 1))
    (w : Fin (g.1 + 1) → Fin N) :
    let cell := {ω : SourceChannelSpace N |
      feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w}
    cell = {X : ℕ → Fin N | (fun i : Fin (g.1 + 1) ↦ X i.1) = w} ×ˢ
        {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix g.1 w) c t = g.1} ∧
      MeasurableSet cell := by
  intro cell
  have hg_le := Nat.lt_succ_iff.mp g.2
  have hrect : cell =
      {X : ℕ → Fin N | (fun i : Fin (g.1 + 1) ↦ X i.1) = w} ×ˢ
        {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix g.1 w) c t = g.1} := by
    ext ⟨X, c⟩; simp only [cell, Set.mem_ofPred_eq, Set.mem_prod]
    exact ⟨fun ⟨hg, hw⟩ ↦ ⟨hw, feedbackLastReceptionTime_congr_of_eq φ hg_le
      (fun s hs ↦ by rw [extendPrefix_eq g.1 w hs, ← hw]) hg⟩, fun ⟨hw, hg⟩ ↦
      ⟨feedbackLastReceptionTime_congr_of_eq φ hg_le
        (fun s hs ↦ by rw [extendPrefix_eq g.1 w hs, ← hw]) hg, hw⟩⟩
  refine ⟨hrect, ?_⟩
  rw [hrect]
  refine ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (measurableSet_singleton w)).prod ?_
  rw [show {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix g.1 w) c t = g.1} =
      (fun (c : ℕ → Bool) (i : Fin (t + 1)) ↦ c i.1) ⁻¹' {u : Fin (t + 1) → Bool |
        feedbackLastReceptionTime φ (extendPrefix g.1 w) (extendPrefix t u) t = g.1} from
    Set.ext fun c ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [
      feedbackLastReceptionTime_congr φ (fun _ _ ↦ rfl)
        (fun _ hs ↦ (extendPrefix_eq t (fun i : Fin (t + 1) ↦ c i.1) hs).symm)]]
  exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) .of_discrete

private lemma subCell_measureReal_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (t : ℕ) (g : Fin (t + 1)) (w : Fin (g.1 + 1) → Fin N)
    (v : Fin (t - g.1 + 1) → Fin N) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    let j := t - g.1
    let xhat := w (Fin.last g.1)
    let μDir := jointMeasure N (Measure.dirac xhat) p r hp hr hpr 0 le_rfl zero_le_one
    let cell := {ω : SourceChannelSpace N |
      feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w}
    μ.real (cell ∩ {ω | (fun u : Fin (j + 1) ↦ ω.1 (g.1 + u.1)) = v}) =
      μ.real cell * μDir.real {ω' | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v} := by
  intro μ j xhat μDir cell
  let κ := sourceKernel N p r hp hr hpr
  let subCell : Set (SourceChannelSpace N) :=
    cell ∩ {ω | (fun u : Fin (j + 1) ↦ ω.1 (g.1 + u.1)) = v}
  let dirCell : Set (SourceChannelSpace N) :=
    {ω' | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v}
  have hcell_rect : cell =
      {X : ℕ → Fin N | (fun i : Fin (g.1 + 1) ↦ X i.1) = w} ×ˢ
        {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix g.1 w) c t = g.1} :=
    (cell_eq_rect_and_meas φ t g w).1
  have hdir_prod : dirCell = {Y : ℕ → Fin N | (fun u : Fin (j + 1) ↦ Y u.1) = v} ×ˢ Set.univ :=
    by ext ⟨Y, _⟩; simp [dirCell]
  by_cases hv0 : v 0 = xhat
  · have hsub_eq : subCell =
        {X : ℕ → Fin N | (fun k : Fin (g.1 + j + 1) ↦ X k.1) = stitchFin w v} ×ˢ
          {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix g.1 w) c t = g.1} := by
      dsimp only [subCell]; rw [hcell_rect]
      ext ⟨X, c⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, funext_iff]
      refine ⟨fun ⟨⟨hw, hc⟩, hv⟩ ↦ ⟨fun k ↦ ?_, hc⟩, fun ⟨hkv, hc⟩ ↦ ⟨⟨fun i ↦ ?_, hc⟩, fun u ↦ ?_⟩⟩
      · simp only [stitchFin]; split_ifs with hk
        · exact hw ⟨k.1, hk⟩
        · simpa [show g.1 + (k.1 - g.1) = k.1 by omega] using hv ⟨k.1 - g.1, by omega⟩
      · simpa [stitchFin, i.2] using hkv ⟨i.1, by omega⟩
      · cases u using Fin.cases with
        | zero =>
          have hk := hkv ⟨g.1, by omega⟩
          simp only [stitchFin, Nat.lt_succ_self, ↓reduceDIte] at hk
          simpa [hv0, xhat, Fin.last] using hk
        | succ u' =>
          have hk := hkv ⟨g.1 + (u'.1 + 1), by omega⟩
          simp only [stitchFin, show ¬(g.1 + (u'.1 + 1) < g.1 + 1) by omega, ↓reduceDIte] at hk
          change X (g.1 + (u'.1 + 1)) = v ⟨u'.1 + 1, u'.succ.2⟩
          convert hk using 2; simp [show g.1 + (u'.1 + 1) - g.1 = u'.1 + 1 by omega]
    have hprod_eq : μ subCell = μ cell * μDir dirCell := by
      rw [hsub_eq, hcell_rect, hdir_prod]
      dsimp only [μ, μDir]; rw [jointMeasure_def, jointMeasure_def]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        markovChainLaw_stitch_apply μ₀ κ w v hv0]
      exact mul_right_comm _ _ _
    rw [measureReal_def, measureReal_def, measureReal_def, hprod_eq, ENNReal.toReal_mul]
  · have hsub_empty : subCell = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨⟨_, hw⟩, hv⟩ ↦
      hv0 ((congrFun hv 0).symm.trans (by simpa using congrFun hw (Fin.last g.1)))
    have hdir_zero : μDir dirCell = 0 := by
      rw [hdir_prod]; dsimp only [μDir]; rw [jointMeasure_def]
      rw [Measure.prod_prod, show {Y : ℕ → Fin N | (fun u : Fin (j + 1) ↦ Y u.1) = v} =
        (fun (Y : ℕ → Fin N) (u : Fin (j + 1)) ↦ Y u.1) ⁻¹' {v} by ext; simp,
        ← Measure.map_apply (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)
          (measurableSet_singleton v),
        TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [hv0]
    change μ.real subCell = μ.real cell * μDir.real dirCell
    simp [hsub_empty, measureReal_def, hdir_zero]

private lemma feedback_cell_eq_aoiiFin {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ)
    (g : Fin (t + 1)) :
    Set.EqOn
      (fun ω : SourceChannelSpace N ↦
        (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ))
      (fun ω : SourceChannelSpace N ↦
        (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix (t - g.1)
          (fun u : Fin (t - g.1 + 1) ↦ ω.1 (g.1 + u.1))) (fun _ ↦ false) (t - g.1) : ℝ))
      {ω : SourceChannelSpace N | feedbackLastReceptionTime φ ω.1 ω.2 t = g.1} := by
  intro ω hgω
  change (feedbackAoiiRV φ ω.1 ω.2 t : ℝ) = _
  rw [feedbackAoiiRV_eq_idle_shift φ ω.1 ω.2 (Nat.lt_succ_iff.mp g.2) hgω]
  exact haoii_eval_eq (t - g.1) _ _ _ (fun _ ↦ rfl) (lastReceptionTime_idle _ _ (t - g.1))

private lemma measurable_shiftPrefix {N : ℕ} (j g₀ : ℕ) :
    Measurable (fun (ω : SourceChannelSpace N) (u : Fin (j + 1)) ↦ ω.1 (g₀ + u.1)) :=
  (measurable_pi_iff.mpr fun u : Fin (j + 1) ↦ measurable_pi_apply (g₀ + u.1)).comp measurable_fst

private lemma integrable_aoiiFin_shift {N : ℕ} (μ : Measure (SourceChannelSpace N))
    [IsFiniteMeasure μ] (j g₀ : ℕ) :
    Integrable (fun ω : SourceChannelSpace N ↦
      (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix j (fun u : Fin (j + 1) ↦ ω.1 (g₀ + u.1)))
        (fun _ ↦ false) j : ℝ)) μ := by
  let aoiiFin : (Fin (j + 1) → Fin N) → ℝ :=
    fun v ↦ (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix j v) (fun _ ↦ false) j : ℝ)
  exact Integrable.of_bound
    ((measurable_of_countable aoiiFin).comp
      (measurable_shiftPrefix (N := N) j g₀)).aestronglyMeasurable
    (∑ v : Fin (j + 1) → Fin N, |aoiiFin v|)
    (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun v ↦ |aoiiFin v|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))

private lemma feedback_cell_integral_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (t : ℕ) (g : Fin (t + 1)) (w : Fin (g.1 + 1) → Fin N) :
    ∫ ω in {ω : SourceChannelSpace N |
        feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w},
      (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)
        ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) =
      (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).real {ω : SourceChannelSpace N |
        feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w} *
        maoiiSeq N p r (t - g.1) := by
  classical
  set μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  set cell : Set (SourceChannelSpace N) := {ω : SourceChannelSpace N |
    feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w}
  set j := t - g.1
  have hcell_meas : MeasurableSet cell := (cell_eq_rect_and_meas φ t g w).2
  let aoiiFin : (Fin (j + 1) → Fin N) → ℝ :=
    fun v ↦ (aoiiRV ⟨fun _ _ ↦ false⟩ (extendPrefix j v) (fun _ ↦ false) j : ℝ)
  let F : SourceChannelSpace N → ℝ := fun ω ↦ aoiiFin fun u : Fin (j + 1) ↦ ω.1 (g.1 + u.1)
  have h1 : ∫ ω in cell, (feedbackAoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t : ℝ) ∂μ = ∫ ω in cell, F ω ∂μ :=
    setIntegral_congr_fun hcell_meas fun ω hω ↦ feedback_cell_eq_aoiiFin φ t g hω.1
  let subCell : (Fin (j + 1) → Fin N) → Set (SourceChannelSpace N) :=
    fun v ↦ cell ∩ {ω | (fun u : Fin (j + 1) ↦ ω.1 (g.1 + u.1)) = v}
  have hsub_meas : ∀ v, MeasurableSet (subCell v) := fun v ↦
    hcell_meas.inter ((measurable_shiftPrefix (N := N) j g.1) (measurableSet_singleton v))
  have hsub_disj :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (j + 1) → Fin N)) : Set _) subCell :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hint_aoii : Integrable F μ := integrable_aoiiFin_shift μ j g.1
  have hcell_split : cell = ⋃ v ∈ (Finset.univ : Finset (Fin (j + 1) → Fin N)), subCell v :=
    Set.ext fun ω ↦ ⟨fun h ↦ Set.mem_iUnion₂.mpr ⟨_, Finset.mem_univ _, h, rfl⟩,
      fun h ↦ let ⟨_, _, h1, _⟩ := Set.mem_iUnion₂.mp h; h1⟩
  have h2 : ∫ ω in cell, F ω ∂μ = ∑ v : Fin (j + 1) → Fin N, ∫ ω in subCell v, F ω ∂μ := by
    rw [hcell_split]
    exact integral_biUnion_finset Finset.univ (fun v _ ↦ hsub_meas v) hsub_disj
      (fun _ _ ↦ hint_aoii.integrableOn)
  let μDir := jointMeasure N (Measure.dirac (w (Fin.last g.1))) p r hp hr hpr 0 le_rfl zero_le_one
  have h3 : (∑ v : Fin (j + 1) → Fin N, ∫ ω in subCell v, F ω ∂μ) =
      ∑ v : Fin (j + 1) → Fin N, μ.real cell *
        (μDir.real {ω' : SourceChannelSpace N | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v} *
          aoiiFin v) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : Set.EqOn F (fun _ ↦ aoiiFin v) (subCell v) :=
      fun _ hω ↦ congrArg aoiiFin hω.2
    have hsubm := subCell_measureReal_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t g w v
    dsimp only at hsubm
    rw [setIntegral_congr_fun (hsub_meas v) hconst, setIntegral_const, smul_eq_mul, hsubm,
      mul_assoc]
  have h4 : (∑ v : Fin (j + 1) → Fin N, μ.real cell *
        (μDir.real {ω' : SourceChannelSpace N | (fun u : Fin (j + 1) ↦ ω'.1 u.1) = v} *
          aoiiFin v)) = μ.real cell * maoiiSeq N p r j := by
    rw [← Finset.mul_sum, dirCell_sum_eq_maoiiSeq p r hp hr hpr j (w (Fin.last g.1))]
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Expectation of `feedbackAoiiRV` equals expectation of `maoiiSeq N p r (t - g(t))`** for every
piggybacked feedback causal policy `φ : FeedbackCausalPolicy N`. -/
theorem integral_feedbackAoiiRV_eq_maoiiSeq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (t : ℕ) :
    ∫ ω, (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)
      ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) =
    ∫ ω, maoiiSeq N p r (t - feedbackLastReceptionTime φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) := by
  classical
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let f₁ : SourceChannelSpace N → ℝ := fun ω ↦
    (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)
  let f₂ : SourceChannelSpace N → ℝ := fun ω ↦
    maoiiSeq N p r (t - feedbackLastReceptionTime φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t)
  have hf₁ : Integrable f₁ μ := Integrable.of_bound
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_feedbackAoiiRV φ t)).aestronglyMeasurable (t : ℝ)
    (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t))
  have hf₂ : Integrable f₂ μ := Integrable.of_bound
    ((measurable_of_countable (fun g : ℕ ↦ maoiiSeq N p r (t - g))).comp
      (measurable_feedbackLastReceptionTime φ t)).aestronglyMeasurable
    (∑ j ∈ Finset.range (t + 1), |maoiiSeq N p r (t - j)|)
    (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j ↦ |maoiiSeq N p r (t - j)|)
        (fun j _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (feedbackLastReceptionTime_le _ _ _ t))))
  let Idx := Σ g : Fin (t + 1), Fin (g.1 + 1) → Fin N
  let cell : Idx → Set (SourceChannelSpace N) := fun ⟨g, w⟩ ↦
    {ω | feedbackLastReceptionTime φ ω.1 ω.2 t = g.1 ∧ (fun i : Fin (g.1 + 1) ↦ ω.1 i.1) = w}
  have hcell_rect : ∀ x : Idx, cell x =
      {X : ℕ → Fin N | (fun i : Fin (x.1.1 + 1) ↦ X i.1) = x.2} ×ˢ
        {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix x.1.1 x.2) c t = x.1.1} := by
    rintro ⟨g, w⟩; ext ⟨X, c⟩; simp only [cell, Set.mem_ofPred_eq, Set.mem_prod]
    have hg_le := Nat.lt_succ_iff.mp g.2
    exact ⟨fun ⟨hg, hw⟩ ↦ ⟨hw, feedbackLastReceptionTime_congr_of_eq φ hg_le
      (fun s hs ↦ by rw [extendPrefix_eq g.1 w hs, ← hw]) hg⟩, fun ⟨hw, hg⟩ ↦
      ⟨feedbackLastReceptionTime_congr_of_eq φ hg_le
        (fun s hs ↦ by rw [extendPrefix_eq g.1 w hs, ← hw]) hg, hw⟩⟩
  have hcell_meas : ∀ x : Idx, MeasurableSet (cell x) := fun x ↦ by
    rw [hcell_rect x]
    refine ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      (measurableSet_singleton x.2)).prod ?_
    rw [show {c : ℕ → Bool | feedbackLastReceptionTime φ (extendPrefix x.1.1 x.2) c t = x.1.1} =
        (fun (c : ℕ → Bool) (i : Fin (t + 1)) ↦ c i.1) ⁻¹' {u : Fin (t + 1) → Bool |
          feedbackLastReceptionTime φ (extendPrefix x.1.1 x.2) (extendPrefix t u) t = x.1.1} from
      Set.ext fun c ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [
        feedbackLastReceptionTime_congr φ (fun _ _ ↦ rfl)
          (fun _ hs ↦ (extendPrefix_eq t (fun i : Fin (t + 1) ↦ c i.1) hs).symm)]]
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) .of_discrete
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset Idx) : Set Idx) cell := by
    rintro ⟨g₁, w₁⟩ _ ⟨g₂, w₂⟩ _ hne; refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    have hg : g₁ = g₂ := Fin.ext (h1.1.symm.trans h2.1); subst hg
    exact Sigma.ext rfl (heq_of_eq (h1.2.symm.trans h2.2))
  have huniv : (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ x ∈ (Finset.univ : Finset Idx), cell x := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, true_iff, cell]
    exact ⟨⟨⟨feedbackLastReceptionTime φ ω.1 ω.2 t,
        Nat.lt_succ_of_le (feedbackLastReceptionTime_le φ ω.1 ω.2 t)⟩,
      fun i ↦ ω.1 i.1⟩, by simp⟩
  rw [← setIntegral_univ (f := f₁), ← setIntegral_univ (f := f₂), huniv,
    integral_biUnion_finset Finset.univ (fun x _ ↦ hcell_meas x) hdisj (fun _ _ ↦ hf₁.integrableOn),
    integral_biUnion_finset Finset.univ (fun x _ ↦ hcell_meas x) hdisj (fun _ _ ↦ hf₂.integrableOn)]
  refine Finset.sum_congr rfl fun ⟨g, w⟩ _ ↦ ?_
  have hf₂_eq : ∫ ω in cell ⟨g, w⟩, f₂ ω ∂μ = μ.real (cell ⟨g, w⟩) * maoiiSeq N p r (t - g.1) := by
    have hconst : Set.EqOn f₂ (fun _ ↦ maoiiSeq N p r (t - g.1)) (cell ⟨g, w⟩) := fun ω hω ↦ by
      dsimp only [f₂]; simp only [sourceState_apply, channelGood_apply, hω.1]
    rw [setIntegral_congr_fun (hcell_meas ⟨g, w⟩) hconst, setIntegral_const, smul_eq_mul]
  exact (feedback_cell_integral_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t g w).trans hf₂_eq.symm

private lemma one_step_bellman_integral_le_feedback {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam θ : ℝ)
    (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)))
    (φ : FeedbackCausalPolicy N) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
      s - feedbackLastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s
    let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
      φ.act s (obsFeedbackHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s)
    θ + ∫ ω, V (J t ω) ∂μ ≤
      ∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ +
      ∫ ω, V (J (t + 1) ω) ∂μ := by
  classical
  intro μ J act
  have hJ_meas : ∀ s, Measurable (J s) :=
    fun s ↦ measurable_const.sub (measurable_feedbackLastReceptionTime φ s)
  have hmaoii_ub : ∀ j, maoiiSeq N p r j ≤ 1 / r := fun j ↦ by
    by_cases hN2 : 2 ≤ N
    · exact (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr j).le
    · obtain rfl : N = 1 := by have := NeZero.ne N; omega
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr
      rw [show maoiiSeq 1 p r j = 0 by induction j with
        | zero => simp | succ k ih => rw [maoiiSeq_succ, ih, hpr]; simp]
      positivity
  have hVJ_int : ∀ s, Integrable (fun ω ↦ V (J s ω)) μ :=
    fun s ↦ integrable_of_bound_nat (J s) V K (hJ_meas s) hVK
  have haJ_int : Integrable (fun ω ↦ maoiiSeq N p r (J t ω)) μ :=
    integrable_of_bound_nat (J t) (maoiiSeq N p r) (1 / r) (hJ_meas t) fun n ↦
      ⟨maoiiSeq_nonneg N hp hr.le hpr n, hmaoii_ub n⟩
  have hact_filt : Measurable[sourceChannelFiltration N t] (act (t + 1)) :=
    measurable_comp_obsFeedbackHistory_filtration φ t (φ.act (t + 1))
  have hact_int : Integrable (fun ω ↦ if act (t + 1) ω then lam else 0) μ := Integrable.of_bound
    ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (hact_filt.mono ((sourceChannelFiltration N).le t) le_rfl)).aestronglyMeasurable
    |lam| (ae_of_all μ fun ω ↦ by cases act (t + 1) ω <;> simp)
  let F : SourceChannelSpace N → ℝ := fun ω ↦
    (maoiiSeq N p r (J t ω) + (if act (t + 1) ω then lam else 0)) + V (J (t + 1) ω) - V (J t ω)
  have hF_int : Integrable F μ := ((haJ_int.add hact_int).add (hVJ_int (t + 1))).sub (hVJ_int t)
  have hF_eq : ∫ ω, F ω ∂μ = (∫ ω, maoiiSeq N p r (J t ω) ∂μ +
      ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ + ∫ ω, V (J (t + 1) ω) ∂μ) -
      ∫ ω, V (J t ω) ∂μ :=
    (integral_sub ((haJ_int.add hact_int).add (hVJ_int (t + 1))) (hVJ_int t)).trans
      (congrArg (· - _) ((integral_add (haJ_int.add hact_int) (hVJ_int (t + 1))).trans
        (congrArg (· + _) (integral_add haJ_int hact_int))))
  let H : SourceChannelSpace N → (Fin (t + 1) → Option (Fin N × Bool)) := fun ω ↦
    obsFeedbackHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (t + 1)
  have hH_filt : ∀ h, MeasurableSet[sourceChannelFiltration N t] {ω | H ω = h} :=
    measurableSet_obsFeedbackHistory_eq φ t
  have hH_meas : ∀ h, MeasurableSet {ω | H ω = h} :=
    fun h ↦ (sourceChannelFiltration N).le t _ (hH_filt h)
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (t + 1) → Option (Fin N × Bool))) : Set _)
      (fun h ↦ {ω | H ω = h}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ h ∈ (Finset.univ : Finset (Fin (t + 1) → Option (Fin N × Bool))), {ω | H ω = h} := by
    ext; simp
  have hF_sum : ∫ ω, F ω ∂μ =
      ∑ h : Fin (t + 1) → Option (Fin N × Bool), ∫ ω in {ω | H ω = h}, F ω ∂μ := by
    rw [← setIntegral_univ (f := F), huniv, integral_biUnion_finset Finset.univ
      (fun h _ ↦ hH_meas h) hdisj (fun _ _ ↦ hF_int.integrableOn)]
  have hsum_prob : (∑ h : Fin (t + 1) → Option (Fin N × Bool), μ.real {ω | H ω = h}) = 1 := by
    rw [← measureReal_biUnion_finset hdisj fun h _ ↦ hH_meas h, ← huniv, probReal_univ]
  have hterm_ge : ∀ h : Fin (t + 1) → Option (Fin N × Bool),
      μ.real {ω | H ω = h} * θ ≤ ∫ ω in {ω | H ω = h}, F ω ∂μ := fun h ↦ by
    let j := t - histLastReception t h
    have hJt_on : ∀ ω ∈ {ω | H ω = h}, J t ω = j := fun ω (hω : H ω = h) ↦ by
      dsimp only [J, j]; rw [← hω, histLastReception_obsFeedbackHistory]
    have hact_on : ∀ ω ∈ {ω | H ω = h}, act (t + 1) ω = φ.act (t + 1) h :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq, H] at hω; simp only [act, hω]
    have hJt1_false : ∀ ω ∈ {ω | H ω = h},
        (act (t + 1) ω && channelGood N (t + 1) ω) = false → J (t + 1) ω = j + 1 :=
      fun ω hω hcond ↦ by
        have h1 := hJt_on ω hω
        have hle := feedbackLastReceptionTime_le φ (fun u ↦ sourceState N u ω)
          (fun u ↦ channelGood N u ω) t
        dsimp only [J, j] at h1 ⊢; rw [feedbackLastReceptionTime_succ, hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
    cases hd : φ.act (t + 1) h
    · have hF_const : ∀ ω ∈ {ω | H ω = h}, F ω = maoiiSeq N p r j + V (j + 1) - V j :=
        fun ω hω ↦ by
          simp only [F, hJt_on ω hω, hact_on ω hω, hd, Bool.false_eq_true, ↓reduceIte, add_zero,
            hJt1_false ω hω (by rw [hact_on ω hω, hd, Bool.false_and])]
      rw [setIntegral_congr_fun (hH_meas h) hF_const, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hBell j, min_le_left (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))])
        measureReal_nonneg
    · let S : Bool → Set (SourceChannelSpace N) :=
        fun b ↦ {ω | H ω = h} ∩ {ω | channelGood N (t + 1) ω = b}
      have hS_meas : ∀ b, MeasurableSet (S b) := fun b ↦
        (hH_meas h).inter ((measurable_channelGood N (t + 1)) (measurableSet_singleton b))
      have hH_union : {ω | H ω = h} = S true ∪ S false := by
        ext ω; simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases channelGood N (t + 1) ω <;> tauto
      have hH_disj : Disjoint (S true) (S false) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        rw [h1.2] at h2; exact Bool.noConfusion h2.2
      have hF_branch : ∀ (b : Bool) (ω : SourceChannelSpace N), ω ∈ S b →
          F ω = maoiiSeq N p r j + lam + V (if b then 0 else j + 1) - V j :=
        fun b ω ⟨hω, (hc : channelGood N (t + 1) ω = b)⟩ ↦ by
          cases b
          · simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, Bool.false_eq_true,
              hJt1_false ω hω (by rw [hact_on ω hω, hd, hc, Bool.and_false])]
          · have hJt1 : J (t + 1) ω = 0 := by
              dsimp only [J]; rw [feedbackLastReceptionTime_succ]
              change (t + 1) - (if act (t + 1) ω && channelGood N (t + 1) ω then t + 1 else _) = 0
              rw [hact_on ω hω, hd, hc, Bool.and_true]; simp
            simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, hJt1]
      have hm_real : ∀ b : Bool,
          μ.real (S b) = μ.real {ω | H ω = h} * (if b then ρ else 1 - ρ) := fun b ↦ by
        rw [measureReal_def, measureReal_def,
          measure_inter_channelGood_succ_of_filtration μ₀ hp hr.le hpr hρ0 hρ1 (hH_filt h) b,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (by cases b <;> [exact sub_nonneg.mpr hρ1; exact hρ0])]
      nth_rw 2 [hH_union]
      rw [setIntegral_union hH_disj (hS_meas false) hF_int.integrableOn hF_int.integrableOn,
        setIntegral_congr_fun (hS_meas true) (hF_branch true),
        setIntegral_congr_fun (hS_meas false) (hF_branch false),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hm_real true, hm_real false]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show (μ.real {ω | H ω = h} * ρ) * (maoiiSeq N p r j + lam + V 0 - V j) +
          (μ.real {ω | H ω = h} * (1 - ρ)) * (maoiiSeq N p r j + lam + V (j + 1) - V j) =
          μ.real {ω | H ω = h} *
            (maoiiSeq N p r j + lam + ρ * V 0 + (1 - ρ) * V (j + 1) - V j) by ring]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hBell j, min_le_right (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))])
        measureReal_nonneg
  have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hterm_ge h
  rw [← Finset.sum_mul, hsum_prob, one_mul, ← hF_sum] at hsum_le; linarith

/-- **Finite-horizon Bellman lower bound for piggybacked feedback causal policies**: Every
`φ : FeedbackCausalPolicy N` satisfies `(T : ℝ) * θ - (K + lam) ≤ ∑_{t < T} E[feedbackStageCost]`.
-/
theorem finiteHorizon_avgCost_bellman_lower_bound_feedback (N : ℕ) [NeZero N]
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hV0 : V 0 = 0)
    (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)))
    (φ : FeedbackCausalPolicy N) (T : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    (T : ℝ) * θ - (K + lam) ≤
      ∑ t ∈ Finset.range T, ∫ ω, feedbackStageCost φ lam t ω ∂μ := by
  intro μ
  let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
    s - feedbackLastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s
  let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
    φ.act s (obsFeedbackHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s)
  have hact_meas : ∀ s, Measurable (act s) := fun s ↦ by
    cases s with
    | zero =>
      rw [show act 0 = fun _ ↦ φ.act 0 (fun i : Fin 0 ↦ Fin.elim0 i) from
        funext fun _ ↦ congrArg (φ.act 0) (funext fun i ↦ Fin.elim0 i)]
      exact measurable_const
    | succ u =>
      exact (measurable_comp_obsFeedbackHistory_filtration φ u (φ.act (u + 1))).mono
        ((sourceChannelFiltration N).le u) le_rfl
  have h_step := one_step_bellman_integral_le_feedback μ₀ p r hp hr hr1 hpr ρ hρ0 hρ1 lam θ V K
    hVK hBell φ
  have h_sum_shift : (T : ℝ) * θ + ∫ ω, V (J 0 ω) ∂μ ≤ (∑ t ∈ Finset.range T,
      (∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ)) +
      ∫ ω, V (J T ω) ∂μ := by
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]; linarith [h_step T]
  have hV_J0 : ∫ ω, V (J 0 ω) ∂μ = 0 := by simp [J, hV0]
  have hV_JT : ∫ ω, V (J T ω) ∂μ ≤ K :=
    (integral_mono_of_nonneg (ae_of_all μ fun _ ↦ (hVK _).1) (integrable_const K)
      (ae_of_all μ fun _ ↦ (hVK _).2)).trans_eq (by simp)
  have h_act_diff : (∑ t ∈ Finset.range T, ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ) -
      (∑ t ∈ Finset.range T, ∫ ω, (if act t ω then lam else 0) ∂μ) ≤ lam := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun t ↦ ∫ ω, (if act t ω then lam else 0) ∂μ) T]
    have hT_le : ∫ ω, (if act T ω then lam else 0) ∂μ ≤ lam :=
      (integral_mono_of_nonneg (ae_of_all μ fun ω ↦ by cases act T ω <;> simp [hlam])
        (integrable_const lam)
        (ae_of_all μ fun ω ↦ by cases act T ω <;> simp [hlam])).trans_eq (by simp)
    have h0_ge : 0 ≤ ∫ ω, (if act 0 ω then lam else 0) ∂μ :=
      integral_nonneg fun ω ↦ by cases act 0 ω <;> simp [hlam]
    linarith
  have hstage : ∀ t : ℕ, ∫ ω, feedbackStageCost φ lam t ω ∂μ =
      ∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act t ω then lam else 0) ∂μ := fun t ↦ by
    have haoii_int : Integrable (fun ω ↦
        (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)) μ :=
      Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_feedbackAoiiRV φ t)).aestronglyMeasurable (t : ℝ)
        (ae_of_all μ fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t))
    have hact_int : Integrable (fun ω ↦ if act t ω then lam else 0) μ := Integrable.of_bound
      ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
        (hact_meas t)).aestronglyMeasurable |lam|
      (ae_of_all μ fun ω ↦ by cases act t ω <;> simp)
    simp_rw [feedbackStageCost_apply]
    exact (integral_add haoii_int hact_int).trans (congrArg (· + _)
      (integral_feedbackAoiiRV_eq_maoiiSeq μ₀ p r hp hr.le hpr ρ hρ0 hρ1 φ t))
  simp_rw [hstage]; rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at h_sum_shift; linarith

end FeedbackBellman

end Papers.arxiv_2210_09681

end
