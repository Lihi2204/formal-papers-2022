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

public import Papers.arxiv_2210_09681.LearningAlgorithm

import Papers.arxiv_2210_09681.FeedbackBellman
import Papers.arxiv_2210_09681.PolicySteadyState
import Papers.arxiv_2210_09681.RegimeCostOptimality
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Section 6 Linear Regret Lower Bound for the Greedy Learning Policy

Formalizes the Section 6 linear-regret lower bound for `greedyLearningPolicy` in Kriouile and
Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`). On the positive-probability event `B_bad = {c(1) = true, c(2) = true,
X(2) ≠ X(1)}`, the first sample forces `histEstimator = 1 / (N - 1) ≥ r_l` so
`greedyLearningPolicy` locks into `optThresh = ⊤` from slot `3` onward. Comparing with a policy
that agrees on `B_badᶜ` and plays `thresholdCausalPolicy N n^*` on `B_bad` after slot `2` yields
`Ω(T)` regret under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

private def idxMap (s : ℕ) : ℕ := if s = 0 then 0 else 2 + s
private def invIdx (k : ℕ) : ℕ := if k = 0 then 0 else k - 2
private def shiftX {N : ℕ} (X : ℕ → Fin N) : ℕ → Fin N := fun s ↦ X (2 + s)
private def shiftC' (c : ℕ → Bool) : ℕ → Bool := fun s ↦ c (idxMap s)
private def shift2' {N : ℕ} (ω : SourceChannelSpace N) : SourceChannelSpace N :=
  (shiftX ω.1, shiftC' ω.2)
private def badEvent (N : ℕ) : Set (SourceChannelSpace N) :=
  {ω | ω.2 1 = true ∧ ω.2 2 = true ∧ ω.1 2 ≠ ω.1 1}
private def badEventAt {N : ℕ} (x : Fin N) : Set (SourceChannelSpace N) :=
  {ω | ω.2 1 = true ∧ ω.2 2 = true ∧ ω.1 2 ≠ ω.1 1 ∧ ω.1 2 = x}
private def isBadHist {N : ℕ} : {t : ℕ} → (Fin t → Option (Fin N × Bool)) → Bool
  | _ + 3, hist =>
    match hist ⟨1, by omega⟩, hist ⟨2, by omega⟩ with
    | some _, some (_, true) => true | _, _ => false
  | _, _ => false
private def modifiedOptPolicy (N : ℕ) (ρ lam : ℝ) (nStar : ℕ) : FeedbackCausalPolicy N where
  act
    | 0, hist => (greedyLearningPolicy N ρ lam).act 0 hist
    | 1, hist => (greedyLearningPolicy N ρ lam).act 1 hist
    | 2, hist => (greedyLearningPolicy N ρ lam).act 2 hist
    | s + 3, hist =>
      if isBadHist hist = true then decide (nStar ≤ (s + 2) - histLastReception (s + 2) hist)
      else (greedyLearningPolicy N ρ lam).act (s + 3) hist

private lemma idxMap_inj : Function.Injective idxMap := fun _ _ h ↦ by
  dsimp only [idxMap] at h; split_ifs at h <;> omega
private lemma idxMap_ne (s : ℕ) : idxMap s ≠ 1 ∧ idxMap s ≠ 2 := by
  dsimp only [idxMap]; split_ifs <;> omega
private lemma invIdx_idxMap (s : ℕ) : invIdx (idxMap s) = s := by
  dsimp only [idxMap, invIdx]; split_ifs <;> omega
private lemma measurable_shift2' {N : ℕ} : Measurable (@shift2' N) :=
  ((measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (2 + s)).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (idxMap s)).comp measurable_snd)
private lemma isBadHist_hist {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (k : ℕ) :
    isBadHist (obsFeedbackHistory φ X c (k + 3)) =
      match obsFeedbackOutcome φ X c 1, obsFeedbackOutcome φ X c 2 with
      | some _, some (_, true) => true | _, _ => false := by
  simp only [isBadHist, obsFeedbackHistory_apply]

private lemma measure_eq_fin_single {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (w : Fin n → α), μ (TauCeti.Probability.prefixProj α n ⁻¹' {w}) =
      ν (TauCeti.Probability.prefixProj α n ⁻¹' {w})) : μ = ν := by
  classical
  have : Fintype α := Fintype.ofFinite α
  refine TauCeti.Probability.measure_eq_of_fin_marginals_eq fun n A _ ↦ ?_
  let Afin := Finset.univ.filter (· ∈ A)
  have hpm : Measurable (TauCeti.Probability.prefixProj α n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [show A = ⋃ w ∈ Afin, ({w} : Set (Fin n → α)) by ext w; simp [Afin],
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun w _ ↦ measurableSet_singleton w,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun w _ ↦ measurableSet_singleton w]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Measure.map_apply hpm (measurableSet_singleton w),
      Measure.map_apply hpm (measurableSet_singleton w)]; exact h n w

private lemma channel_iInter {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (F : Finset ℕ) (f : ℕ → Bool) :
    channelMeasure ρ hρ₀ hρ₁ (⋂ k ∈ F, (fun c : ℕ → Bool ↦ c k) ⁻¹' {f k}) =
      ∏ k ∈ F, channelMeasure ρ hρ₀ hρ₁ ((fun c : ℕ → Bool ↦ c k) ⁻¹' {f k}) := by
  have hp := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_channelGood (N := 1)
    (μ₀ := Measure.dirac (0 : Fin 1)) (p := 1) (r := 0) (hp := zero_le_one) (hr := le_rfl)
    (hpr := by norm_num) (ρ := ρ) (hρ₀ := hρ₀) (hρ₁ := hρ₁))) F
    (fun k _ ↦ measurableSet_singleton (f k))
  rw [show (⋂ k ∈ F, channelGood 1 k ⁻¹' {f k}) =
      Set.univ ×ˢ (⋂ k ∈ F, (fun c : ℕ → Bool ↦ c k) ⁻¹' {f k}) by
        ext ⟨_, _⟩; simp [channelGood_apply],
    jointMeasure_def, Measure.prod_prod, measure_univ, one_mul] at hp
  rw [hp]; exact Finset.prod_congr rfl fun k _ ↦ by
    rw [show channelGood 1 k ⁻¹' {f k} = Set.univ ×ˢ ((fun c : ℕ → Bool ↦ c k) ⁻¹' {f k}) by
        ext ⟨_, _⟩; simp [channelGood_apply], Measure.prod_prod, measure_univ, one_mul]

private lemma channel_restrict_shiftC' {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let ν := channelMeasure ρ hρ₀ hρ₁; let S_c : Set (ℕ → Bool) := {c | c 1 = true ∧ c 2 = true}
    ν S_c = ENNReal.ofReal (ρ ^ 2) ∧ (ν.restrict S_c).map shiftC' = ν S_c • ν := by
  intro ν S_c
  have hSc : S_c = ⋂ k ∈ ({1, 2} : Finset ℕ), (fun c : ℕ → Bool ↦ c k) ⁻¹' {true} := by
    ext c; simp [S_c]
  have hval : ν S_c = ENNReal.ofReal (ρ ^ 2) := by
    rw [hSc, channel_iInter hρ₀ hρ₁ ({1, 2} : Finset ℕ) (fun _ ↦ true),
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    change ν {c | c 1 = true} * ν {c | c 2 = true} = ENNReal.ofReal (ρ ^ 2)
    rw [channelMeasure_singleton_true, channelMeasure_singleton_true, ← ENNReal.ofReal_mul hρ₀, sq]
  refine ⟨hval, ?_⟩
  have hmC : Measurable shiftC' := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (idxMap s)
  have : IsFiniteMeasure ((ν.restrict S_c).map shiftC') := ⟨by
    rw [Measure.map_apply hmC MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    exact measure_lt_top ν S_c⟩
  refine measure_eq_fin_single fun n w ↦ ?_
  have hpm : Measurable (TauCeti.Probability.prefixProj Bool n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hmC (hpm (measurableSet_singleton w)),
    Measure.restrict_apply (hmC (hpm (measurableSet_singleton w))),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let T₁ : Finset ℕ := {1, 2}; let T₂ := (Finset.range n).image idxMap
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rcases Finset.mem_image.mp hk2 with ⟨s, _, rfl⟩
    simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hk1
    rcases hk1 with h | h <;> [exact (idxMap_ne s).1 h; exact (idxMap_ne s).2 h]
  let f : ℕ → Bool := fun k ↦
    if h : k ≠ 1 ∧ k ≠ 2 ∧ invIdx k < n then w ⟨invIdx k, h.2.2⟩ else true
  have hf_idx : ∀ i : Fin n, f (idxMap i.1) = w i := fun i ↦ by
    have hc : idxMap i.1 ≠ 1 ∧ idxMap i.1 ≠ 2 ∧ invIdx (idxMap i.1) < n :=
      ⟨(idxMap_ne i.1).1, (idxMap_ne i.1).2, by rw [invIdx_idxMap]; exact i.2⟩
    dsimp only [f]; split_ifs; exact congrArg w (Fin.ext (invIdx_idxMap i.1))
  have hf12 : f 1 = true ∧ f 2 = true := ⟨by simp [f], by simp [f]⟩
  have hL : shiftC' ⁻¹' (TauCeti.Probability.prefixProj Bool n ⁻¹' {w}) ∩ S_c =
      ⋂ k ∈ T₁ ∪ T₂, (fun c : ℕ → Bool ↦ c k) ⁻¹' {f k} := by
    ext c; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_union, T₁, T₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range, S_c, Set.mem_ofPred_eq]
    refine ⟨?_, fun hall ↦ ⟨funext fun i ↦ ?_, ?_, ?_⟩⟩
    · rintro ⟨hw, hc1, hc2⟩ k (hk | ⟨s, hs, rfl⟩)
      · rcases hk with rfl | rfl <;> simp [hf12, hc1, hc2]
      · rw [hf_idx ⟨s, hs⟩]; exact congrFun hw ⟨s, hs⟩
    · have hi := hall (idxMap i.1) (Or.inr ⟨i.1, i.2, rfl⟩); rwa [hf_idx i] at hi
    · simpa [hf12.1] using hall 1 (Or.inl (Or.inl rfl))
    · simpa [hf12.2] using hall 2 (Or.inl (Or.inr rfl))
  have hR : TauCeti.Probability.prefixProj Bool n ⁻¹' {w} = ⋂ i ∈ Finset.range n,
      (fun c : ℕ → Bool ↦ c i) ⁻¹' {if hi : i < n then w ⟨i, hi⟩ else false} := by
    ext c; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun hw i hi ↦ by simpa [hi] using congrFun hw ⟨i, hi⟩,
      fun hall ↦ funext fun i ↦ by simpa [i.2] using hall i.1 i.2⟩
  rw [hL, channel_iInter hρ₀ hρ₁ (T₁ ∪ T₂) f, Finset.prod_union hdisj,
    hR, channel_iInter hρ₀ hρ₁ (Finset.range n)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [hSc, channel_iInter hρ₀ hρ₁ T₁ (fun _ ↦ true)]
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hf12]
  · rw [Finset.prod_image fun _ _ _ _ hab ↦ idxMap_inj hab]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [hf_idx ⟨i, hin⟩]; simp only [hin, ↓reduceDIte]
    rw [← Measure.map_apply (measurable_pi_apply (idxMap i)) (measurableSet_singleton _),
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      channelMeasure_map_eval, channelMeasure_map_eval]

private lemma markov_restrict_shiftX {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (x : Fin N) :
    let κ := sourceKernel N p r hp hr hpr; let ν := TauCeti.Probability.markovChainLaw μ₀ κ
    let P_X : Set (ℕ → Fin N) := {X | X 2 ≠ X 1 ∧ X 2 = x}
    (ν.restrict P_X).map shiftX =
      ν P_X • TauCeti.Probability.markovChainLaw (Measure.dirac x) κ := by
  intro κ ν P_X; let W_x := Finset.univ.filter fun w : Fin 3 → Fin N ↦ w 2 ≠ w 1 ∧ w 2 = x
  have hmX : Measurable (@shiftX N) := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (2 + s)
  have : IsFiniteMeasure ((ν.restrict P_X).map shiftX) := ⟨by
    rw [Measure.map_apply hmX MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    exact measure_lt_top ν P_X⟩
  have hsingle : ∀ (m : ℕ) (μ₁ : Measure (Fin N)) [IsProbabilityMeasure μ₁]
      (w : Fin (m + 1) → Fin N),
      TauCeti.Probability.markovChainLaw μ₁ κ {X | (fun i : Fin (m + 1) ↦ X i.1) = w} =
        μ₁ {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := fun m μ₁ _ w ↦ by
    rw [show {X : ℕ → Fin N | (fun i : Fin (m + 1) ↦ X i.1) = w} =
        (fun (X : ℕ → Fin N) (i : Fin (m + 1)) ↦ X i.1) ⁻¹' {w} by ext; simp,
      ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        (measurableSet_singleton w), TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hcyl : ∀ (m : ℕ) (w : Fin m → Fin N),
      MeasurableSet {X : ℕ → Fin N | (fun i : Fin m ↦ X i.1) = w} := fun m w ↦ by
    rw [show {X : ℕ → Fin N | (fun i : Fin m ↦ X i.1) = w} =
      (fun (X : ℕ → Fin N) (i : Fin m) ↦ X i.1) ⁻¹' {w} by ext; simp]
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton w)
  have hPX : ν P_X = ∑ w ∈ W_x, ν {X : ℕ → Fin N | (fun i : Fin 3 ↦ X i.1) = w} := by
    rw [show P_X = ⋃ w ∈ W_x, {X : ℕ → Fin N | (fun i : Fin 3 ↦ X i.1) = w} by
      ext X; simp [P_X, W_x]]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (h1.symm.trans h2)) fun w _ ↦ hcyl 3 w
  refine measure_eq_fin_single fun n v ↦ ?_
  have hpm : Measurable (TauCeti.Probability.prefixProj (Fin N) n) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hmX (hpm (measurableSet_singleton v)),
    Measure.restrict_apply (hmX (hpm (measurableSet_singleton v))),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero =>
    rw [show TauCeti.Probability.prefixProj (Fin N) 0 ⁻¹' {v} = Set.univ by
        ext; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        funext i; exact Fin.elim0 i, Set.preimage_univ, Set.univ_inter, measure_univ, mul_one]
  | succ j =>
    rw [show shiftX ⁻¹' (TauCeti.Probability.prefixProj (Fin N) (j + 1) ⁻¹' {v}) ∩ P_X =
        P_X ∩ {X : ℕ → Fin N | (fun u : Fin (j + 1) ↦ X (2 + u.1)) = v} by
      ext X; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, and_comm]; rfl,
      show TauCeti.Probability.prefixProj (Fin N) (j + 1) ⁻¹' {v} =
        {Y : ℕ → Fin N | (fun u : Fin (j + 1) ↦ Y u.1) = v} by ext; rfl]
    by_cases hv0 : v 0 = x
    · let st : (Fin 3 → Fin N) → Fin (2 + j + 1) → Fin N := fun w k ↦
        if hk : k.1 < 3 then w ⟨k.1, hk⟩ else v ⟨k.1 - 2, by omega⟩
      have hst_prod : ∀ w ∈ W_x,
          (∏ k : Fin (2 + j), κ (st w k.castSucc) {st w k.succ}) =
            (∏ i : Fin 2, κ (w i.castSucc) {w i.succ}) *
              (∏ u : Fin j, κ (v u.castSucc) {v u.succ}) := fun w hw ↦ by
        have hw2 : w 2 = x := (Finset.mem_filter.mp hw).2.2
        rw [Fin.prod_univ_add]; refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ ↦ ?_) (Finset.prod_congr rfl fun u _ ↦ ?_)
        · rw [show st w (Fin.castAdd j i).castSucc = w i.castSucc by
              dsimp only [st]; split_ifs with h
              · rfl
              · simp only [Fin.val_castSucc, Fin.val_castAdd] at h; omega,
            show st w (Fin.castAdd j i).succ = w i.succ by
              dsimp only [st]; split_ifs with h
              · rfl
              · simp only [Fin.val_succ, Fin.val_castAdd] at h; omega]
        · have h1 : st w (Fin.natAdd 2 u).castSucc = v u.castSucc := by
            dsimp only [st]; split_ifs with hlt
            · have hu0 : u.1 = 0 := by change 2 + u.1 < 3 at hlt; omega
              rw [show (⟨(Fin.natAdd 2 u).castSucc.1, hlt⟩ : Fin 3) = 2 from
                Fin.ext (by change 2 + u.1 = 2; omega), hw2, ← hv0,
                show u.castSucc = 0 from Fin.ext (by simp [hu0])]
            · congr 1; exact Fin.ext (by simp)
          have h2 : st w (Fin.natAdd 2 u).succ = v u.succ := by
            dsimp only [st]; split_ifs with hlt
            · exfalso; simp at hlt; omega
            · congr 1; exact Fin.ext (by simp; omega)
          rw [h1, h2]
      have hsub : P_X ∩ {X : ℕ → Fin N | (fun u : Fin (j + 1) ↦ X (2 + u.1)) = v} =
          ⋃ w ∈ W_x, {X : ℕ → Fin N | (fun k : Fin (2 + j + 1) ↦ X k.1) = st w} := by
        ext X; simp only [P_X, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, W_x]
        refine ⟨fun ⟨⟨h21, hx2⟩, hvX⟩ ↦ ⟨fun i : Fin 3 ↦ X i.1, ⟨h21, hx2⟩, funext fun k ↦ ?_⟩,
          fun ⟨w, ⟨hw21, hw2x⟩, hX⟩ ↦ ?_⟩
        · dsimp only [st]; split_ifs with hk
          · rfl
          · simpa [show 2 + (k.1 - 2) = k.1 by omega] using congrFun hvX ⟨k.1 - 2, by omega⟩
        · have h1 : X 1 = w 1 := by simpa [st] using congrFun hX ⟨1, by omega⟩
          have h2 : X 2 = w 2 := by simpa [st] using congrFun hX ⟨2, by omega⟩
          refine ⟨⟨by rw [h1, h2]; exact hw21, by rw [h2]; exact hw2x⟩, funext fun u ↦ ?_⟩
          have hu := congrFun hX ⟨2 + u.1, by omega⟩; dsimp only [st] at hu
          split_ifs at hu with hlt
          · have hu_eq : u = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hu_eq, Fin.val_zero, Nat.add_zero, h2, hw2x, hv0]
          · simpa [show 2 + u.1 - 2 = u.1 by omega] using hu
      have hdisj : Set.PairwiseDisjoint (W_x : Set (Fin 3 → Fin N))
          (fun w ↦ {X : ℕ → Fin N | (fun k : Fin (2 + j + 1) ↦ X k.1) = st w}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun i ↦ by
          have e1 := congrFun h1 ⟨i.1, by omega⟩; have e2 := congrFun h2 ⟨i.1, by omega⟩
          simp only [st, i.2, ↓reduceDIte, Fin.eta] at e1 e2; exact e1.symm.trans e2)
      rw [hsub, measure_biUnion_finset hdisj fun w _ ↦ hcyl (2 + j + 1) (st w), hPX, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w hw ↦ by
        rw [hsingle (2 + j) μ₀ (st w), hsingle 2 μ₀ w, hsingle j (Measure.dirac x) v,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (hv0.symm : x ∈ ({v 0} : Set (Fin N))), Pi.one_apply, one_mul,
          show st w 0 = w 0 by simp [st], hst_prod w hw, mul_assoc]
    · have hemp : P_X ∩ {X : ℕ → Fin N | (fun u : Fin (j + 1) ↦ X (2 + u.1)) = v} = ∅ := by
        ext X; simp only [P_X, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro ⟨_, hx⟩ hvX; exact hv0 (by simpa [hx] using (congrFun hvX 0).symm)
      rw [hemp, measure_empty, hsingle j (Measure.dirac x) v,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem fun hmem ↦ hv0 (Set.mem_singleton_iff.mp hmem).symm,
        zero_mul, mul_zero]

private lemma measurableSet_badEvent (N : ℕ) : MeasurableSet (badEvent N) := by
  rw [show badEvent N = (channelGood N 1 ⁻¹' {true} ∩ channelGood N 2 ⁻¹' {true}) ∩
      ((fun ω ↦ (sourceState N 2 ω, sourceState N 1 ω)) ⁻¹' Set.diagonal (Fin N))ᶜ by
    ext ⟨X, c⟩; simp [badEvent, Set.mem_diagonal_iff, and_assoc]]
  exact ((measurable_channelGood N 1 (measurableSet_singleton true)).inter
    (measurable_channelGood N 2 (measurableSet_singleton true))).inter
    (((measurable_sourceState N 2).prodMk (measurable_sourceState N 1))
      measurableSet_diagonal).compl

private lemma measurableSet_badEventAt {N : ℕ} (x : Fin N) : MeasurableSet (badEventAt x) := by
  rw [show badEventAt x = badEvent N ∩ sourceState N 2 ⁻¹' {x} by
    ext ⟨X, c⟩; simp [badEventAt, badEvent, and_assoc]]
  exact (measurableSet_badEvent N).inter (measurable_sourceState N 2 (measurableSet_singleton x))

private lemma badEvent_real_eq_sum {N : ℕ} (μ : Measure (SourceChannelSpace N))
    [IsFiniteMeasure μ] : μ.real (badEvent N) = ∑ x : Fin N, μ.real (badEventAt x) := by
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (@badEventAt N) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.2.symm.trans h2.2.2.2)
  rw [show badEvent N = ⋃ x ∈ (Finset.univ : Finset (Fin N)), badEventAt x by
      ext ω; simp [badEvent, badEventAt],
    measureReal_biUnion_finset hd fun x _ ↦ measurableSet_badEventAt x]

private lemma setIntegral_badEvent_shift2' {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {g : SourceChannelSpace N → ℝ} (hg_m : Measurable g)
    (hg_i : Integrable (fun ω ↦ g (shift2' ω)) (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    ∫ ω in badEvent N, g (shift2' ω) ∂μ =
      ∑ x : Fin N, μ.real (badEventAt x) *
        ∫ ω', g ω' ∂(jointMeasure N (Measure.dirac x) p r hp hr hpr ρ hρ₀ hρ₁) := by
  intro μ
  have hmX : Measurable (@shiftX N) := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (2 + s)
  have hmC : Measurable shiftC' := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (idxMap s)
  have hmap : ∀ x : Fin N, (μ.restrict (badEventAt x)).map shift2' =
      ENNReal.ofReal (μ.real (badEventAt x)) •
        jointMeasure N (Measure.dirac x) p r hp hr hpr ρ hρ₀ hρ₁ := fun x ↦ by
    let κ := sourceKernel N p r hp hr hpr
    let νX := TauCeti.Probability.markovChainLaw μ₀ κ; let νc := channelMeasure ρ hρ₀ hρ₁
    let P_X : Set (ℕ → Fin N) := {X | X 2 ≠ X 1 ∧ X 2 = x}
    let S_c : Set (ℕ → Bool) := {c | c 1 = true ∧ c 2 = true}
    have hBx : badEventAt x = P_X ×ˢ S_c := by
      ext ⟨X, c⟩; simp [badEventAt, P_X, S_c, and_comm, and_left_comm, and_assoc]
    have : IsFiniteMeasure ((μ.restrict (badEventAt x)).map shift2') := ⟨by
      rw [Measure.map_apply measurable_shift2' MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]; exact measure_lt_top μ (badEventAt x)⟩
    have hμBx : ENNReal.ofReal (μ.real (badEventAt x)) = νX P_X * νc S_c := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (badEventAt x)), hBx]
      dsimp only [μ, νX, νc]; rw [jointMeasure_def, Measure.prod_prod]
    have hmapX := markov_restrict_shiftX μ₀ hp hr hpr x
    have hmapC := (channel_restrict_shiftC' hρ₀ hρ₁).2
    refine Measure.ext_prod fun {U V} hU hV ↦ ?_
    rw [Measure.map_apply measurable_shift2' (hU.prod hV),
      Measure.restrict_apply (measurable_shift2' (hU.prod hV)),
      show shift2' ⁻¹' (U ×ˢ V) = (shiftX ⁻¹' U) ×ˢ (shiftC' ⁻¹' V) from rfl,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hμBx, hBx, Set.prod_inter_prod]
    dsimp only [μ]; rw [jointMeasure_def, Measure.prod_prod, jointMeasure_def, Measure.prod_prod]
    have hU_eq : νX (shiftX ⁻¹' U ∩ P_X) =
        νX P_X * TauCeti.Probability.markovChainLaw (Measure.dirac x) κ U := by
      have := congrArg (fun m : Measure (ℕ → Fin N) ↦ m U) hmapX
      dsimp only [νX, κ, P_X] at this ⊢
      rwa [Measure.map_apply hmX hU, Measure.restrict_apply (hmX hU),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    have hV_eq : νc (shiftC' ⁻¹' V ∩ S_c) = νc S_c * νc V := by
      have := congrArg (fun m : Measure (ℕ → Bool) ↦ m V) hmapC
      dsimp only [νc, S_c] at this ⊢
      rwa [Measure.map_apply hmC hV, Measure.restrict_apply (hmC hV),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [hU_eq, hV_eq]; ring
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (@badEventAt N) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.2.symm.trans h2.2.2.2)
  rw [show badEvent N = ⋃ x ∈ (Finset.univ : Finset (Fin N)), badEventAt x by
      ext ω; simp [badEvent, badEventAt],
    integral_biUnion_finset Finset.univ (fun x _ ↦ measurableSet_badEventAt x) hd
      fun _ _ ↦ hg_i.integrableOn]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← integral_map measurable_shift2'.aemeasurable hg_m.aestronglyMeasurable,
      hmap x, integral_smul_measure, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

private lemma badEvent_real_pos {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    let _ : NeZero N := ⟨by omega⟩
    0 < (jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁).real (badEvent N) := by
  have : NeZero N := ⟨by omega⟩; intro _; let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin N, μ₀ {x₀} ≠ 0 := by
    by_contra! hall; exact one_ne_zero (by
      rw [← measure_univ (μ := μ₀), show (Set.univ : Set (Fin N)) =
          ⋃ x ∈ (Finset.univ : Finset (Fin N)), ({x} : Set _) by ext; simp,
        measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          fun _ _ ↦ measurableSet_singleton _]
      exact Finset.sum_eq_zero fun x _ ↦ hall x)
  let x₁ : Fin N := if h : x₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hx₁ : x₁ ≠ x₀ := fun h ↦ by
    dsimp only [x₁] at h; split_ifs at h with h0 <;>
      have := congrArg Fin.val h <;> dsimp at this <;> omega
  let w : Fin 3 → Fin N := ![x₀, x₁, x₀]
  let C_X : Set (ℕ → Fin N) := (fun (X : ℕ → Fin N) (i : Fin 3) ↦ X i.1) ⁻¹' {w}
  let S_c : Set (ℕ → Bool) := {c | c 1 = true ∧ c 2 = true}
  have hsub : C_X ×ˢ S_c ⊆ badEvent N := fun ⟨X, c⟩ ⟨hX, hc⟩ ↦ by
    have hX' : (fun i : Fin 3 ↦ X i.1) = w := hX; refine ⟨hc.1, hc.2, ?_⟩
    dsimp only; rw [show X 1 = w 1 from congrFun hX' 1, show X 2 = w 2 from congrFun hX' 2]
    exact hx₁.symm
  let κ := sourceKernel N p r hp hr.le hpr
  have hCX_pos : 0 < TauCeti.Probability.markovChainLaw μ₀ κ C_X := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      (measurableSet_singleton w), TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      Fin.prod_univ_two]; change 0 < μ₀ {x₀} * (κ x₀ {x₁} * κ x₁ {x₀})
    dsimp only [κ]; simp only [sourceKernel_apply_singleton, hx₁, hx₁.symm, ↓reduceIte]
    exact ENNReal.mul_pos hx₀ (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr).ne'
      (ENNReal.ofReal_pos.mpr hr).ne').ne'
  have hSc_pos : 0 < channelMeasure ρ hρ₀.le hρ₁ S_c := by
    rw [(channel_restrict_shiftC' hρ₀.le hρ₁).1]; exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ₀)
  have hμ_pos : 0 < μ (badEvent N) := lt_of_lt_of_le (by
    dsimp only [μ]; rw [jointMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_pos hCX_pos.ne' hSc_pos.ne') (measure_mono hsub)
  rw [measureReal_def]; exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ (badEvent N))

private lemma greedy_locked_early {N : ℕ} {ρ lam : ℝ}
    (hrl_ub : rLimit N ρ lam ≤ 1 / (N - 1 : ℝ)) {X : ℕ → Fin N} {c : ℕ → Bool}
    (hc1 : c 1 = true) (hc2 : c 2 = true) (hX12 : X 2 ≠ X 1) :
    let φ := greedyLearningPolicy N ρ lam
    obsFeedbackOutcome φ X c 1 = some (X 1, false) ∧
    obsFeedbackOutcome φ X c 2 = some (X 2, true) ∧
    (∀ t ≥ 2, feedbackLastReceptionTime φ X c t = 2) := by
  intro φ
  have hact1 : φ.act 1 (obsFeedbackHistory φ X c 1) = true := by
    rw [greedyLearningPolicy_act_succ, ite_eq_left_iff.mpr fun h ↦
      absurd (by simp [histSampleCount_obsFeedbackHistory]) h]
  have h1 : obsFeedbackOutcome φ X c 1 = some (X 1, false) := by
    rw [obsFeedbackOutcome_succ]; dsimp only
    rw [hact1, histLastReception_obsFeedbackHistory]; simp [hc1]
  have hlast1 : feedbackLastReceptionTime φ X c 1 = 1 := by
    rw [feedbackLastReceptionTime_succ, hact1, hc1]; rfl
  have hact2 : φ.act 2 (obsFeedbackHistory φ X c 2) = true := by
    rw [greedyLearningPolicy_act_succ, ite_eq_left_iff.mpr fun h ↦ absurd (by
      rw [histSampleCount_obsFeedbackHistory, feedbackReceptionCount_succ,
        feedbackReceptionCount_zero, zero_add, h1]; rfl) h]
  have h2 : obsFeedbackOutcome φ X c 2 = some (X 2, true) := by
    rw [obsFeedbackOutcome_succ]; dsimp only
    rw [hact2, histLastReception_obsFeedbackHistory, hlast1]; simp [hc2, hX12]
  have hlast2 : feedbackLastReceptionTime φ X c 2 = 2 := by
    rw [feedbackLastReceptionTime_succ, hact2, hc2]; rfl
  have hcnt2 : feedbackReceptionCount φ X c 2 = 2 := by
    rw [feedbackReceptionCount_succ, feedbackReceptionCount_succ, feedbackReceptionCount_zero,
      zero_add, h1, h2]; rfl
  have hsum_of_none : ∀ (m : ℕ), 2 ≤ m →
      (∀ s, 3 ≤ s → s ≤ m → obsFeedbackOutcome φ X c s = none) →
      histSampleSum (obsFeedbackHistory φ X c (m + 1)) = 1 := fun m hm hnone ↦ by
    rw [histSampleSum_def, Finset.sum_eq_single ⟨2, by omega⟩]
    · have hs2 : isSampleSlot (obsFeedbackHistory φ X c (m + 1)) ⟨2, by omega⟩ = true := by
        rw [isSampleSlot_def, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [obsFeedbackHistory_apply, h2]; rfl, ⟨⟨1, by omega⟩, by simp,
          by dsimp; omega, by rw [obsFeedbackHistory_apply, h1]; rfl⟩⟩
      simp only [hs2, ↓reduceIte, obsFeedbackHistory_apply, h2]
    · intro i _ hi; rcases Nat.lt_trichotomy i.1 2 with h01 | h2eq | h3ge
      · have hf : isSampleSlot (obsFeedbackHistory φ X c (m + 1)) i = false := by
          rw [isSampleSlot_def, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inr fun ⟨_, hv1, hv2, _⟩ ↦ by omega
        simp [hf]
      · exact absurd (Fin.ext h2eq) hi
      · have hf : isSampleSlot (obsFeedbackHistory φ X c (m + 1)) i = false := by
          rw [isSampleSlot_def, Bool.and_eq_false_iff]
          left; rw [obsFeedbackHistory_apply, hnone i.1 h3ge (by omega)]; rfl
        simp [hf]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hout_ge3 : ∀ s ≥ 3, obsFeedbackOutcome φ X c s = none ∧
      feedbackReceptionCount φ X c s = 2 ∧ feedbackLastReceptionTime φ X c s = 2 := by
    intro s hs; induction s using Nat.strong_induction_on with
    | ind s ih =>
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hu_ih : feedbackReceptionCount φ X c u = 2 ∧
          feedbackLastReceptionTime φ X c u = 2 := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ u) with rfl | hu3
        · exact ⟨hcnt2, hlast2⟩
        · exact ⟨(ih u (Nat.lt_succ_self u) hu3).2.1, (ih u (Nat.lt_succ_self u) hu3).2.2⟩
      have hest_u : histEstimator N (obsFeedbackHistory φ X c (u + 1)) = 1 / (N - 1 : ℝ) := by
        rw [histEstimator_def, hsum_of_none u (by omega) fun s' hs' hsu ↦
          (ih s' (by omega) hs').1, histSampleCount_obsFeedbackHistory, hu_ih.1]; simp
      have hact_u : φ.act (u + 1) (obsFeedbackHistory φ X c (u + 1)) = false := by
        rw [greedyLearningPolicy_act_succ, ite_eq_right_iff.mpr fun h ↦ by
            rw [histSampleCount_obsFeedbackHistory, hu_ih.1] at h; omega,
          hest_u, optThresh_of_le hrl_ub]; simp
      have hout_u : obsFeedbackOutcome φ X c (u + 1) = none := by
        rw [obsFeedbackOutcome_succ]; dsimp only; rw [hact_u]; simp
      exact ⟨hout_u, by rw [feedbackReceptionCount_succ, hu_ih.1, hout_u]; simp,
        by rw [feedbackLastReceptionTime_succ, hact_u, hu_ih.2]; simp⟩
  refine ⟨h1, h2, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht3
  · exact hlast2
  · exact (hout_ge3 t ht3).2.2

private lemma shift_aoii_sub_eq {N : ℕ} (X : ℕ → Fin N) (j rL : ℕ) (hrL : rL ≤ j) :
    ((2 + j) - (Finset.range (2 + j + 1)).sup
      fun s ↦ if X s = X (2 + rL) then s else 0) =
    j - (Finset.range (j + 1)).sup
      fun u ↦ if X (2 + u) = X (2 + rL) then u else 0 := by
  have hsup : ((Finset.range (2 + j + 1)).sup fun s ↦ if X s = X (2 + rL) then s else 0) =
      2 + (Finset.range (j + 1)).sup fun u ↦ if X (2 + u) = X (2 + rL) then u else 0 := by
    refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
    · have hst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); split_ifs with hxs
      · by_cases hs2 : s < 2
        · omega
        · have hle := Finset.le_sup (f := fun u ↦ if X (2 + u) = X (2 + rL) then u else 0)
            (Finset.mem_range.mpr (by omega : s - 2 < j + 1))
          simp only [show 2 + (s - 2) = s by omega, hxs, ↓reduceIte] at hle; omega
      · omega
    · obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (j + 1))
        ⟨rL, Finset.mem_range.mpr (by omega)⟩
        (fun u ↦ if X (2 + u) = X (2 + rL) then u else 0)
      rw [hmax]
      have h2_le : 2 + rL ≤ (Finset.range (2 + j + 1)).sup
          fun s ↦ if X s = X (2 + rL) then s else 0 := by
        simpa using Finset.le_sup (f := fun s ↦ if X s = X (2 + rL) then s else 0)
          (Finset.mem_range.mpr (by omega : 2 + rL < 2 + j + 1))
      split_ifs with hxu
      · have huj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        simpa [hxu] using Finset.le_sup (f := fun s ↦ if X s = X (2 + rL) then s else 0)
          (Finset.mem_range.mpr (by omega : 2 + u < 2 + j + 1))
      · omega
  omega

private lemma modifiedOpt_hist3 {N : ℕ} (ρ lam : ℝ) (nStar : ℕ) (ω : SourceChannelSpace N) :
    obsFeedbackHistory (modifiedOptPolicy N ρ lam nStar) ω.1 ω.2 3 =
      obsFeedbackHistory (greedyLearningPolicy N ρ lam) ω.1 ω.2 3 := by
  have h0 : obsFeedbackHistory (modifiedOptPolicy N ρ lam nStar) ω.1 ω.2 1 =
      obsFeedbackHistory (greedyLearningPolicy N ρ lam) ω.1 ω.2 1 := by
    funext k; obtain rfl : k = 0 := Fin.ext (by omega); simp
  have h1 : obsFeedbackHistory (modifiedOptPolicy N ρ lam nStar) ω.1 ω.2 2 =
      obsFeedbackHistory (greedyLearningPolicy N ρ lam) ω.1 ω.2 2 := by
    funext k; fin_cases k
    · simp
    · simp only [obsFeedbackHistory_apply, obsFeedbackOutcome_succ, h0]; rfl
  funext i; simp only [obsFeedbackHistory_apply]; fin_cases i
  · simp
  · simp only [obsFeedbackOutcome_succ, h0]; rfl
  · simp only [obsFeedbackOutcome_succ, h1]; rfl

private lemma isBadHist_greedy_iff {N : ℕ} {ρ lam : ℝ}
    (hrl_ub : rLimit N ρ lam ≤ 1 / (N - 1 : ℝ)) (ω : SourceChannelSpace N) :
    isBadHist (obsFeedbackHistory (greedyLearningPolicy N ρ lam) ω.1 ω.2 3) = true ↔
      ω ∈ badEvent N := by
  let φ := greedyLearningPolicy N ρ lam
  rw [isBadHist_hist φ ω.1 ω.2 0]; constructor
  · intro hm; rcases h1o : obsFeedbackOutcome φ ω.1 ω.2 1 with _ | p1
    · rw [h1o] at hm; simp at hm
    · rcases h2o : obsFeedbackOutcome φ ω.1 ω.2 2 with _ | ⟨x2, b2⟩
      · rw [h1o, h2o] at hm; simp at hm
      · cases b2 with
        | false => rw [h1o, h2o] at hm; simp at hm
        | true =>
          have hc1 : ω.2 1 = true := by
            rw [obsFeedbackOutcome_succ] at h1o; dsimp only at h1o
            by_contra h1f; simp [Bool.eq_false_iff.mpr h1f] at h1o
          have hact1 : φ.act 1 (obsFeedbackHistory φ ω.1 ω.2 1) = true := by
            rw [greedyLearningPolicy_act_succ, ite_eq_left_iff.mpr fun h ↦
              absurd (by simp [histSampleCount_obsFeedbackHistory]) h]
          have hlast1 : feedbackLastReceptionTime φ ω.1 ω.2 1 = 1 := by
            rw [feedbackLastReceptionTime_succ, hact1, hc1]; rfl
          rw [obsFeedbackOutcome_succ] at h2o; dsimp only at h2o
          rw [histLastReception_obsFeedbackHistory, hlast1] at h2o
          by_cases h2c : ω.2 2 = true
          · have hact2 : φ.act 2 (obsFeedbackHistory φ ω.1 ω.2 2) = true := by
              rw [greedyLearningPolicy_act_succ, ite_eq_left_iff.mpr fun h ↦ absurd (by
                rw [histSampleCount_obsFeedbackHistory, feedbackReceptionCount_succ,
                  feedbackReceptionCount_zero, obsFeedbackOutcome_succ]; dsimp only
                simp [hact1, hc1]) h]
            rw [hact2, Bool.true_and, h2c] at h2o
            simp only [one_ne_zero, ↓reduceIte, Option.some.injEq] at h2o
            exact ⟨hc1, h2c, of_decide_eq_true (congrArg Prod.snd h2o)⟩
          · simp [Bool.eq_false_iff.mpr h2c] at h2o
  · intro hω; obtain ⟨h1, h2, _⟩ := greedy_locked_early hrl_ub hω.1 hω.2.1 hω.2.2; rw [h1, h2]

private lemma modifiedOpt_eq_compl {N : ℕ} {ρ lam : ℝ}
    (hrl_ub : rLimit N ρ lam ≤ 1 / (N - 1 : ℝ)) (nStar : ℕ)
    {ω : SourceChannelSpace N} (hBc : ω ∈ (badEvent N)ᶜ) (t : ℕ) :
    feedbackStageCost (modifiedOptPolicy N ρ lam nStar) lam t ω =
      feedbackStageCost (greedyLearningPolicy N ρ lam) lam t ω := by
  let φ := greedyLearningPolicy N ρ lam; let φ_opt := modifiedOptPolicy N ρ lam nStar
  have hact_h : ∀ (u : ℕ),
      obsFeedbackHistory φ_opt ω.1 ω.2 (u + 1) = obsFeedbackHistory φ ω.1 ω.2 (u + 1) →
      φ_opt.act (u + 1) (obsFeedbackHistory φ_opt ω.1 ω.2 (u + 1)) =
        φ.act (u + 1) (obsFeedbackHistory φ ω.1 ω.2 (u + 1)) := fun u hpre ↦ by
    rcases lt_trichotomy u 1 with hu0 | rfl | hu2
    · obtain rfl : u = 0 := by omega
      rw [hpre]; rfl
    · rw [hpre]; rfl
    · obtain ⟨s, rfl⟩ : ∃ s, u = s + 2 := ⟨u - 2, by omega⟩
      have hbf : isBadHist (obsFeedbackHistory φ_opt ω.1 ω.2 (s + 3)) = false := by
        have h1 : obsFeedbackOutcome φ_opt ω.1 ω.2 1 = obsFeedbackOutcome φ ω.1 ω.2 1 := by
          simpa only [obsFeedbackHistory_apply] using congrFun hpre ⟨1, by omega⟩
        have h2 : obsFeedbackOutcome φ_opt ω.1 ω.2 2 = obsFeedbackOutcome φ ω.1 ω.2 2 := by
          simpa only [obsFeedbackHistory_apply] using congrFun hpre ⟨2, by omega⟩
        rw [isBadHist_hist, h1, h2, ← isBadHist_hist φ ω.1 ω.2 0]
        exact Bool.eq_false_iff.mpr fun ht ↦ hBc ((isBadHist_greedy_iff hrl_ub ω).mp ht)
      change (if isBadHist (obsFeedbackHistory φ_opt ω.1 ω.2 (s + 3)) = true then _ else
        φ.act (s + 3) (obsFeedbackHistory φ_opt ω.1 ω.2 (s + 3))) = _
      rw [hbf, hpre]; simp
  have hhist : ∀ t, obsFeedbackHistory φ_opt ω.1 ω.2 (t + 1) =
      obsFeedbackHistory φ ω.1 ω.2 (t + 1) := fun t ↦ by
    induction t with
    | zero => funext i; obtain rfl : i = 0 := Fin.ext (by omega); simp
    | succ u ih =>
      have hout : obsFeedbackOutcome φ_opt ω.1 ω.2 (u + 1) =
          obsFeedbackOutcome φ ω.1 ω.2 (u + 1) := by
        rw [obsFeedbackOutcome_succ, obsFeedbackOutcome_succ]; dsimp only
        rw [hact_h u ih, ih]
      funext i; simp only [obsFeedbackHistory_apply]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
      · simpa [obsFeedbackHistory_apply] using congrFun ih ⟨i.1, hilt⟩
      · rw [hieq]; exact hout
  have hlast : feedbackLastReceptionTime φ_opt ω.1 ω.2 t =
      feedbackLastReceptionTime φ ω.1 ω.2 t := by
    rw [← histLastReception_obsFeedbackHistory φ_opt ω.1 ω.2 t,
      ← histLastReception_obsFeedbackHistory φ ω.1 ω.2 t, hhist t]
  have haoii : feedbackAoiiRV φ_opt ω.1 ω.2 t = feedbackAoiiRV φ ω.1 ω.2 t := by
    simp [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply, hlast]
  have hact : φ_opt.act t (obsFeedbackHistory φ_opt ω.1 ω.2 t) =
      φ.act t (obsFeedbackHistory φ ω.1 ω.2 t) := by
    cases t with
    | zero => dsimp [φ_opt, modifiedOptPolicy]; congr 1; funext i; exact Fin.elim0 i
    | succ u => exact hact_h u (hhist u)
  rw [feedbackStageCost_apply, feedbackStageCost_apply]
  simp only [sourceState_apply, channelGood_apply]
  change _ + (if φ_opt.act t (obsFeedbackHistory φ_opt ω.1 ω.2 t) = true then lam else 0) =
    _ + (if φ.act t (obsFeedbackHistory φ ω.1 ω.2 t) = true then lam else 0)
  rw [haoii]
  exact congrArg (_ + ·) (if_congr (iff_of_eq (congrArg (· = true) hact)) rfl rfl)

private lemma modifiedOpt_on_bad {N : ℕ} {ρ lam : ℝ} (hlam : 0 < lam)
    (hrl_ub : rLimit N ρ lam ≤ 1 / (N - 1 : ℝ)) (nStar : ℕ)
    {ω : SourceChannelSpace N} (hω : ω ∈ badEvent N) (j : ℕ) :
    let φ_opt := modifiedOptPolicy N ρ lam nStar; let ψ_star := thresholdCausalPolicy N nStar
    (1 ≤ j → feedbackStageCost φ_opt lam (2 + j) ω = policyStageCost ψ_star lam j (shift2' ω)) ∧
    (j = 0 → feedbackStageCost φ_opt lam 2 ω ≤
      policyStageCost ψ_star lam 0 (shift2' ω) + lam) := by
  intro φ_opt ψ_star
  have hbad_k : ∀ k : ℕ, isBadHist (obsFeedbackHistory φ_opt ω.1 ω.2 (k + 3)) = true := fun k ↦ by
    rw [isBadHist_hist, ← isBadHist_hist φ_opt ω.1 ω.2 0, modifiedOpt_hist3]
    exact (isBadHist_greedy_iff hrl_ub ω).mpr hω
  have hlast2 : feedbackLastReceptionTime φ_opt ω.1 ω.2 2 = 2 := by
    rw [← histLastReception_obsFeedbackHistory φ_opt ω.1 ω.2 2, modifiedOpt_hist3,
      histLastReception_obsFeedbackHistory]
    exact (greedy_locked_early hrl_ub hω.1 hω.2.1 hω.2.2).2.2 2 le_rfl
  have hact_rec : ∀ k, feedbackLastReceptionTime φ_opt ω.1 ω.2 (2 + k) =
        2 + lastReceptionTime ψ_star (shift2' ω).1 (shift2' ω).2 k →
      φ_opt.act (2 + k + 1) (obsFeedbackHistory φ_opt ω.1 ω.2 (2 + k + 1)) =
        ψ_star.act (k + 1) (obsHistory ψ_star (shift2' ω).1 (shift2' ω).2 (k + 1)) := by
    intro k hreck
    have hact_def : φ_opt.act (k + 3) (obsFeedbackHistory φ_opt ω.1 ω.2 (k + 3)) =
        if isBadHist (obsFeedbackHistory φ_opt ω.1 ω.2 (k + 3)) = true then
          decide (nStar ≤ (k + 2) - histLastReception (k + 2)
            (obsFeedbackHistory φ_opt ω.1 ω.2 (k + 3)))
        else (greedyLearningPolicy N ρ lam).act (k + 3)
          (obsFeedbackHistory φ_opt ω.1 ω.2 (k + 3)) := rfl
    rw [show 2 + k + 1 = k + 3 by ring, hact_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (hbad_k k) h,
      histLastReception_obsFeedbackHistory, show k + 2 = 2 + k by ring, hreck,
      Nat.add_sub_add_left]
    dsimp only [ψ_star]
    have hpa := policyOfActive_act_obsHistory (fun m ↦ decide (nStar ≤ m)) k (shift2' ω)
    simp only [thresholdCausalPolicy_def, ageIndex_apply,
      sourceState_apply, channelGood_apply] at hpa ⊢; exact hpa.symm
  have hrec : ∀ k : ℕ, feedbackLastReceptionTime φ_opt ω.1 ω.2 (2 + k) =
        2 + lastReceptionTime ψ_star (shift2' ω).1 (shift2' ω).2 k ∧
      φ_opt.act (2 + k + 1) (obsFeedbackHistory φ_opt ω.1 ω.2 (2 + k + 1)) =
        ψ_star.act (k + 1) (obsHistory ψ_star (shift2' ω).1 (shift2' ω).2 (k + 1)) := by
    intro k; induction k with
    | zero =>
      have h0 : feedbackLastReceptionTime φ_opt ω.1 ω.2 (2 + 0) =
          2 + lastReceptionTime ψ_star (shift2' ω).1 (shift2' ω).2 0 := by
        rw [Nat.add_zero, lastReceptionTime_zero, Nat.add_zero]; exact hlast2
      exact ⟨h0, hact_rec 0 h0⟩
    | succ k ih =>
      have hc_eq : (shift2' ω).2 (k + 1) = ω.2 (2 + k + 1) := by
        simp [shift2', shiftC', idxMap]; ring_nf
      have hs : feedbackLastReceptionTime φ_opt ω.1 ω.2 (2 + (k + 1)) =
          2 + lastReceptionTime ψ_star (shift2' ω).1 (shift2' ω).2 (k + 1) := by
        rw [show 2 + (k + 1) = (2 + k) + 1 by ring, feedbackLastReceptionTime_succ,
          lastReceptionTime_succ, ih.2, ih.1, hc_eq]
        cases ψ_star.act (k + 1) (obsHistory ψ_star (shift2' ω).1 (shift2' ω).2 (k + 1)) &&
            ω.2 (2 + k + 1) <;> simp [Nat.add_assoc]
      exact ⟨hs, hact_rec (k + 1) hs⟩
  have haoii : feedbackAoiiRV φ_opt ω.1 ω.2 (2 + j) =
      aoiiRV ψ_star (shift2' ω).1 (shift2' ω).2 j := by
    simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply,
      aoiiRV_apply, lastCorrectTime_def, monitorEstimate_apply, (hrec j).1, shift2', shiftX]
    exact shift_aoii_sub_eq ω.1 j _ (lastReceptionTime_le _ _ _ j)
  refine ⟨fun hj1 ↦ ?_, fun hj0 ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [feedbackStageCost_apply, policyStageCost_apply]
    simp only [sourceState_apply, channelGood_apply]
    change _ + (if φ_opt.act (2 + u + 1) (obsFeedbackHistory φ_opt ω.1 ω.2 (2 + u + 1)) = true
        then lam else 0) =
      _ + (if ψ_star.act (u + 1) (obsHistory ψ_star (shift2' ω).1 (shift2' ω).2 (u + 1)) = true
        then lam else 0)
    rw [haoii]
    exact congrArg (_ + ·) (if_congr (iff_of_eq (congrArg (· = true) (hrec u).2)) rfl rfl)
  · subst hj0; rw [feedbackStageCost_apply, policyStageCost_apply]
    have ha0 : aoiiRV ψ_star (fun s ↦ sourceState N s (shift2' ω))
        (fun s ↦ channelGood N s (shift2' ω)) 0 = 0 := by simp [aoiiRV_apply]
    have h2 : feedbackAoiiRV φ_opt (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) 2 = 0 := haoii.trans ha0
    rw [h2, ha0, Nat.cast_zero, zero_add, zero_add]
    cases φ_opt.act 2 (obsFeedbackHistory φ_opt (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) 2) <;>
      cases ψ_star.act 0 (obsHistory ψ_star (fun s ↦ sourceState N s (shift2' ω))
        (fun s ↦ channelGood N s (shift2' ω)) 0) <;> simp <;> linarith [hlam.le]

private lemma integrable_feedbackStageCost_local {N : ℕ} {μ : Measure (SourceChannelSpace N)}
    [IsFiniteMeasure μ] (ψ : FeedbackCausalPolicy N) (lam : ℝ) (t : ℕ) :
    Integrable (feedbackStageCost ψ lam t) μ := by
  rw [show feedbackStageCost ψ lam t = fun ω ↦
      (feedbackAoiiRV ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
      if ψ.act t (obsFeedbackHistory ψ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t) = true then lam else 0 from
    funext fun ω ↦ feedbackStageCost_apply ψ lam t ω]
  refine (Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_feedbackAoiiRV ψ t)).aestronglyMeasurable (t : ℝ) (ae_of_all μ fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t))).add
    (Integrable.of_bound ?_ |lam| (ae_of_all μ fun ω ↦ by split_ifs <;> simp))
  cases t with
  | zero =>
    rw [show (fun ω : SourceChannelSpace N ↦ if ψ.act 0 (obsFeedbackHistory ψ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) 0) = true then lam else 0) =
        fun _ ↦ if ψ.act 0 Fin.elim0 = true then lam else 0 from funext fun _ ↦ by
      rw [show obsFeedbackHistory ψ _ _ 0 = Fin.elim0 from funext fun i ↦ Fin.elim0 i]]
    exact measurable_const.aestronglyMeasurable
  | succ u =>
    exact ((measurable_of_countable (fun b : Bool ↦ if b = true then lam else 0)).comp
      ((measurable_comp_obsFeedbackHistory_filtration ψ u (ψ.act (u + 1))).mono
        ((sourceChannelFiltration N).le u) le_rfl)).aestronglyMeasurable

private lemma measurable_thresholdStageCost {N : ℕ} (nStar : ℕ) (lam : ℝ) (j : ℕ) :
    Measurable (policyStageCost (thresholdCausalPolicy N nStar) lam j) := by
  rw [show policyStageCost (thresholdCausalPolicy N nStar) lam j = fun ω ↦
      (aoiiRV (thresholdCausalPolicy N nStar) (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) j : ℝ) +
      if (thresholdCausalPolicy N nStar).act j (obsHistory (thresholdCausalPolicy N nStar)
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) j) = true then lam else 0 from
    funext fun ω ↦ policyStageCost_apply (thresholdCausalPolicy N nStar) lam j ω]
  refine ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_aoiiRV (thresholdCausalPolicy N nStar) j)).add ?_
  cases j with
  | zero =>
    rw [show (fun ω : SourceChannelSpace N ↦ if (thresholdCausalPolicy N nStar).act 0
        (obsHistory (thresholdCausalPolicy N nStar) (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) 0) = true then lam else 0) =
        fun _ ↦ if (thresholdCausalPolicy N nStar).act 0 Fin.elim0 = true
          then lam else 0 from funext fun _ ↦ by
      rw [show obsHistory (thresholdCausalPolicy N nStar) _ _ 0 = Fin.elim0 from
        funext fun i ↦ Fin.elim0 i]]
    exact measurable_const
  | succ u =>
    rw [show (fun ω : SourceChannelSpace N ↦
        if (thresholdCausalPolicy N nStar).act (u + 1)
          (obsHistory (thresholdCausalPolicy N nStar) (fun s ↦ sourceState N s ω)
            (fun s ↦ channelGood N s ω) (u + 1)) = true then lam else 0) =
        fun ω ↦ if nStar ≤ ageIndex (thresholdCausalPolicy N nStar) u ω then lam else 0 from
      funext fun ω ↦ by
        rw [thresholdCausalPolicy_def,
          policyOfActive_act_obsHistory (fun k ↦ decide (nStar ≤ k)) u ω]
        simp only [decide_eq_true_eq]]
    exact (measurable_of_countable (fun k : ℕ ↦ if nStar ≤ k then lam else 0)).comp
      (measurable_ageIndex (thresholdCausalPolicy N nStar) u)

/-- **Section 6 linear regret lower bound**: Whenever `3 ≤ N`, `0 < r^* < r_l ≤ 1 / (N - 1)`,
`0 < ρ < 1`, and `0 < lam`, the greedy policy `greedyLearningPolicy N ρ lam` incurs `Ω(T)` linear
regret: `∃ c₀ > 0, ∃ C₀ ≥ 0, ∀ T ≥ 2, c₀ * T - C₀ ≤ R_{greedy}(T)`. -/
theorem greedyLearningPolicy_linear_regret_of_lt_rLimit {N : ℕ} (hN : 3 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p)
    (hr : 0 < rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) {lam : ℝ} (hlam : 0 < lam)
    (hrl : rStar < rLimit N ρ lam) (hrl_ub : rLimit N ρ lam ≤ 1 / (N - 1 : ℝ)) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
    let φ := greedyLearningPolicy N ρ lam
    let cStar := optimalAvgCost N rStar ρ lam
    ∃ c₀ > 0, ∃ C₀ ≥ 0, ∀ T : ℕ, 2 ≤ T →
      c₀ * (T : ℝ) - C₀ ≤
        (∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ) - (T : ℝ) * cStar := by
  have hNe : NeZero N := ⟨by omega⟩; have hN2 : 2 ≤ N := by omega
  intro _ μ φ cStar
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  have habs := abs_p_sub_r_le_one_sub_r_of_three_le hN hp hr.le hpr
  have hlam_lt : lam < lambdaLimit N rStar ρ :=
    (lt_rLimit_iff_lt_lambdaLimit hN2 hρ₀ hlam hr).mp hrl
  obtain ⟨nStar, hmin_k, _, _, _, _, _, _, V, K, hK_nn, hV0, hVK, hBell, _⟩ :=
    optimal_causalPolicy_cost_of_lt_lambdaLimit N hN2 μ₀ p rStar hp hr hr1 hpr habs ρ hρ₀ hρ₁ lam
      hlam.le hlam_lt
  have hcStar_eq : avgMaoiiCase1 N p rStar ρ nStar + lam * avgActiveCase1 ρ nStar = cStar := by
    dsimp only [cStar]; rw [optimalAvgCost_def, ite_eq_left_iff.mpr fun h ↦ absurd hrl h]
    have hp_eq : 1 - (N - 1 : ℝ) * rStar = p := by linarith
    have hnOpt := (optThreshFin_spec hN hr (le_inv_sub_one N hN2 hp hpr) hρ₀ hρ₁ hlam hrl).2.2
    rw [hp_eq] at hnOpt ⊢; exact le_antisymm (hmin_k _) (hnOpt nStar)
  let cInf : ℝ := (N - 1 : ℝ) / ((N : ℝ) * rStar)
  have hgap : 0 < cInf - cStar := by
    let lam' : ℝ := (lam + lambdaLimit N rStar ρ) / 2
    have hlam'_eq : lam' = (lam + lambdaLimit N rStar ρ) / 2 := rfl
    obtain ⟨m', hm'_min, _⟩ := optimal_causalPolicy_cost_of_lt_lambdaLimit N hN2 μ₀ p rStar hp hr
      hr1 hpr habs ρ hρ₀ hρ₁ lam' (by linarith) (by linarith)
    have hle_inf : avgMaoiiCase1 N p rStar ρ m' + lam' * avgActiveCase1 ρ m' ≤ cInf :=
      ge_of_tendsto (tendsto_case1_cost N hN2 hp hr hr1 hpr hρ₀ hρ₁.le lam')
        (Filter.Eventually.of_forall fun k ↦ by
          simpa only [avgActiveCase1_eq hρ₀ hρ₁.le, mul_one_div] using hm'_min k)
    have hact_pos : 0 < avgActiveCase1 ρ m' := by
      rw [avgActiveCase1_eq hρ₀ hρ₁.le]; positivity
    have hlt_m' := add_lt_add_left (mul_lt_mul_of_pos_right (by linarith : lam < lam') hact_pos)
      (avgMaoiiCase1 N p rStar ρ m')
    linarith [hcStar_eq ▸ hmin_k m']
  have hB_meas := measurableSet_badEvent N
  have hB_pos := badEvent_real_pos hN μ₀ hp hr hpr hρ₀ hρ₁.le
  let φ_opt := modifiedOptPolicy N ρ lam nStar; let ψ_star := thresholdCausalPolicy N nStar
  obtain ⟨K_inf, hK_inf_nn, hK_inf⟩ := exists_sum_maoiiSeq_sub_limit_le N hN2 hp hr hr1 hpr
  have hKx_ex : ∀ x : Fin N, ∃ Kx ≥ 0, ∀ M : ℕ,
      |(∑ j ∈ Finset.range M, ∫ ω', policyStageCost ψ_star lam j ω' ∂(jointMeasure N
        (Measure.dirac x) p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le)) - (M : ℝ) * cStar| ≤ Kx := by
    intro x; obtain ⟨⟨Kx, hKx_nn, hKx⟩, _⟩ := thresholdCausalPolicy_avgCost_tendsto N hN2
      (Measure.dirac x) p rStar hp hr hr1 hpr ρ hρ₀ hρ₁ lam nStar
    exact ⟨Kx, hKx_nn, fun M ↦ by simpa only [ψ_star, hcStar_eq] using hKx M⟩
  choose Kx hKx_nn hKx using hKx_ex
  let K_opt : ℝ := ∑ x : Fin N, Kx x
  have hK_opt_nn : 0 ≤ K_opt := Finset.sum_nonneg fun x _ ↦ hKx_nn x
  have hKx_le : ∀ x, Kx x ≤ K_opt := fun x ↦
    Finset.single_le_sum (fun y _ ↦ hKx_nn y) (Finset.mem_univ x)
  let c₀ : ℝ := μ.real (badEvent N) * (cInf - cStar)
  let C₀ : ℝ := K + 4 * lam + 1 + μ.real (badEvent N) * (K_inf + K_opt) + c₀ + |cStar|
  have hc₀_pos : 0 < c₀ := mul_pos hB_pos hgap
  refine ⟨c₀, hc₀_pos, C₀, by
      have : 0 ≤ μ.real (badEvent N) * (K_inf + K_opt) :=
        mul_nonneg hB_pos.le (add_nonneg hK_inf_nn hK_opt_nn)
      dsimp only [C₀]; linarith [abs_nonneg cStar, hc₀_pos.le],
    fun T hT ↦ ?_⟩
  let M : ℕ := T - 1; have hT_eq : T + 1 = 2 + M := by omega
  have hM_cast : (M : ℝ) = (T : ℝ) - 1 := by
    simp only [M, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hsum_split : (∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ) =
      (∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ_opt lam t ω ∂μ) +
      (∑ t ∈ Finset.range (T + 1), ∫ ω in badEvent N, feedbackStageCost φ lam t ω ∂μ) -
      (∑ t ∈ Finset.range (T + 1), ∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ) := by
    have hsplit_t : ∀ t : ℕ, ∫ ω, feedbackStageCost φ lam t ω ∂μ =
        (∫ ω, feedbackStageCost φ_opt lam t ω ∂μ) +
        (∫ ω in badEvent N, feedbackStageCost φ lam t ω ∂μ) -
        (∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ) := fun t ↦ by
      have h1 := integral_add_compl hB_meas (integrable_feedbackStageCost_local (μ := μ) φ lam t)
      have h2 := integral_add_compl hB_meas
        (integrable_feedbackStageCost_local (μ := μ) φ_opt lam t)
      have hBc : ∫ ω in (badEvent N)ᶜ, feedbackStageCost φ_opt lam t ω ∂μ =
          ∫ ω in (badEvent N)ᶜ, feedbackStageCost φ lam t ω ∂μ :=
        setIntegral_congr_fun hB_meas.compl fun ω hω ↦ modifiedOpt_eq_compl hrl_ub nStar hω t
      rw [← h1, ← h2, hBc]; ring
    simp_rw [hsplit_t, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbell_opt : ((T : ℝ) + 1) * cStar - (K + lam) ≤
      ∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ_opt lam t ω ∂μ := by
    have hb := finiteHorizon_avgCost_bellman_lower_bound_feedback N μ₀ p rStar hp hr hr1 hpr ρ
      hρ₀.le hρ₁.le lam hlam.le cStar V K hV0 hVK
      (fun j ↦ by simpa only [hcStar_eq] using hBell j) φ_opt (T + 1)
    simpa [Nat.cast_add, Nat.cast_one] using hb
  have hB_greedy_lb : μ.real (badEvent N) * ((M : ℝ) * cInf - K_inf) ≤
      ∑ t ∈ Finset.range (T + 1), ∫ ω in badEvent N, feedbackStageCost φ lam t ω ∂μ := by
    rw [hT_eq, Finset.sum_range_add]
    have hhead : 0 ≤ ∑ t ∈ Finset.range 2, ∫ ω in badEvent N, feedbackStageCost φ lam t ω ∂μ :=
      Finset.sum_nonneg fun t _ ↦ setIntegral_nonneg hB_meas fun ω _ ↦ by
        rw [feedbackStageCost_apply]; split_ifs <;> positivity
    have htail : ∀ j : ℕ, μ.real (badEvent N) * maoiiSeq N p rStar j ≤
        ∫ ω in badEvent N, feedbackStageCost φ lam (2 + j) ω ∂μ := fun j ↦ by
      let g : SourceChannelSpace N → ℝ := fun ω' ↦ (aoiiRV (neverTransmitPolicy N)
        (fun s ↦ sourceState N s ω') (fun s ↦ channelGood N s ω') j : ℝ)
      have hgm : Measurable g := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_aoiiRV (neverTransmitPolicy N) j)
      have hgi : Integrable (fun ω ↦ g (shift2' ω)) μ :=
        Integrable.of_bound (hgm.comp measurable_shift2').aestronglyMeasurable (j : ℝ)
          (ae_of_all μ fun ω ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr (aoiiRV_le_self _ _ _ j))
      have hge : ∫ ω in badEvent N, g (shift2' ω) ∂μ ≤
          ∫ ω in badEvent N, feedbackStageCost φ lam (2 + j) ω ∂μ :=
        setIntegral_mono_on hgi.integrableOn
          (integrable_feedbackStageCost_local (μ := μ) φ lam (2 + j)).integrableOn
          hB_meas fun ω hω ↦ by
            have hlg : feedbackLastReceptionTime φ ω.1 ω.2 (2 + j) = 2 :=
              (greedy_locked_early hrl_ub hω.1 hω.2.1 hω.2.2).2.2 (2 + j) (by omega)
            have ha : feedbackAoiiRV φ ω.1 ω.2 (2 + j) =
                aoiiRV (neverTransmitPolicy N) (shift2' ω).1 (shift2' ω).2 j := by
              simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def,
                feedbackMonitorEstimate_apply, aoiiRV_apply, lastCorrectTime_def,
                monitorEstimate_apply, lastReceptionTime_neverTransmitPolicy, shift2', shiftX]
              rw [hlg]
              simpa using shift_aoii_sub_eq ω.1 j 0 (Nat.zero_le j)
            rw [feedbackStageCost_apply]; dsimp only [g]
            have hle_a : (aoiiRV (neverTransmitPolicy N) (fun s ↦ sourceState N s (shift2' ω))
                (fun s ↦ channelGood N s (shift2' ω)) j : ℝ) ≤
                (feedbackAoiiRV φ (fun s ↦ sourceState N s ω)
                  (fun s ↦ channelGood N s ω) (2 + j) : ℝ) :=
              le_of_eq (congrArg Nat.cast ha.symm)
            have hact : (0 : ℝ) ≤ if φ.act (2 + j) (obsFeedbackHistory φ
                (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (2 + j)) = true
                then lam else 0 := by split_ifs <;> linarith [hlam.le]
            linarith
      have hcalc : ∫ ω in badEvent N, g (shift2' ω) ∂μ =
          μ.real (badEvent N) * maoiiSeq N p rStar j := by
        rw [setIntegral_badEvent_shift2' μ₀ hp hr.le hpr hρ₀.le hρ₁.le hgm hgi,
          badEvent_real_eq_sum μ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ congrArg (μ.real (badEventAt x) * ·) ?_
        rw [integral_aoiiRV_eq_maoiiSeq N (Measure.dirac x) p rStar hp hr.le hpr ρ hρ₀.le
          hρ₁.le (neverTransmitPolicy N) j]; simp
      linarith
    have hsum : (M : ℝ) * cInf - K_inf ≤ ∑ j ∈ Finset.range M, maoiiSeq N p rStar j := by
      have h1 := hK_inf 0 M; simp only [zero_add] at h1
      have h2 := Finset.abs_sum_le_sum_abs (fun j ↦ maoiiSeq N p rStar j - cInf) (Finset.range M)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      linarith [(abs_le.mp (h2.trans h1)).1]
    have hts : μ.real (badEvent N) * ∑ j ∈ Finset.range M, maoiiSeq N p rStar j ≤
        ∑ j ∈ Finset.range M, ∫ ω in badEvent N, feedbackStageCost φ lam (2 + j) ω ∂μ :=
      (Finset.mul_sum (Finset.range M) _ _).trans_le (Finset.sum_le_sum fun j _ ↦ htail j)
    nlinarith [mul_le_mul_of_nonneg_left hsum hB_pos.le]
  have hB_opt_ub : (∑ t ∈ Finset.range (T + 1),
        ∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ) ≤
      (1 + 3 * lam) + μ.real (badEvent N) * ((M : ℝ) * cStar + K_opt) := by
    rw [hT_eq, Finset.sum_range_add]
    have hprob : μ.real (badEvent N) ≤ 1 := by
      rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
    have hhead_t : ∀ t : ℕ, ∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ ≤
        (t : ℝ) + lam := fun t ↦ by
      have hle : ∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ ≤
          ∫ _ in badEvent N, ((t : ℝ) + lam) ∂μ :=
        setIntegral_mono_on (integrable_feedbackStageCost_local (μ := μ) φ_opt lam t).integrableOn
          integrableOn_const hB_meas fun ω _ ↦ by
            rw [feedbackStageCost_apply]
            have ha : (feedbackAoiiRV φ_opt (fun s ↦ sourceState N s ω)
                (fun s ↦ channelGood N s ω) t : ℝ) ≤ t :=
              Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t)
            split_ifs <;> linarith
      rw [setIntegral_const, smul_eq_mul] at hle
      nlinarith [hB_pos.le, Nat.cast_nonneg (α := ℝ) t]
    have hhead_ub : ∑ t ∈ Finset.range 2,
        ∫ ω in badEvent N, feedbackStageCost φ_opt lam t ω ∂μ ≤ 1 + 2 * lam := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hhead_t 0; have h1 := hhead_t 1
      simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0 h1; linarith
    have htail_j : ∀ j : ℕ, ∫ ω in badEvent N, feedbackStageCost φ_opt lam (2 + j) ω ∂μ ≤
        (if j = 0 then lam else 0) + ∑ x : Fin N, μ.real (badEventAt x) *
          ∫ ω', policyStageCost ψ_star lam j ω' ∂(jointMeasure N (Measure.dirac x) p rStar
            hp hr.le hpr ρ hρ₀.le hρ₁.le) := fun j ↦ by
      have hm := measurable_thresholdStageCost (N := N) nStar lam j
      have hi : Integrable (fun ω ↦ policyStageCost ψ_star lam j (shift2' ω)) μ :=
        Integrable.of_bound (hm.comp measurable_shift2').aestronglyMeasurable ((j : ℝ) + |lam|)
          (ae_of_all μ fun ω ↦ by
            rw [policyStageCost_apply, Real.norm_eq_abs]
            have ha : (aoiiRV ψ_star (fun s ↦ sourceState N s (shift2' ω))
                (fun s ↦ channelGood N s (shift2' ω)) j : ℝ) ≤ j :=
              Nat.cast_le.mpr (aoiiRV_le_self _ _ _ j)
            exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
              (by split_ifs <;> simp)))
      have hpt : ∫ ω in badEvent N, feedbackStageCost φ_opt lam (2 + j) ω ∂μ ≤
          (if j = 0 then lam else 0) +
          ∫ ω in badEvent N, policyStageCost ψ_star lam j (shift2' ω) ∂μ := by
        by_cases hj0 : j = 0
        · subst hj0
          have hle : ∫ ω in badEvent N, feedbackStageCost φ_opt lam 2 ω ∂μ ≤
              ∫ ω in badEvent N, (policyStageCost ψ_star lam 0 (shift2' ω) + lam) ∂μ :=
            setIntegral_mono_on
              (integrable_feedbackStageCost_local (μ := μ) φ_opt lam 2).integrableOn
              (hi.integrableOn.add integrableOn_const) hB_meas fun ω hω ↦
                (modifiedOpt_on_bad hlam hrl_ub nStar hω 0).2 rfl
          rw [integral_add hi.integrableOn integrableOn_const, setIntegral_const,
            smul_eq_mul] at hle
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; nlinarith [hB_pos.le]
        · have heq : ∫ ω in badEvent N, feedbackStageCost φ_opt lam (2 + j) ω ∂μ =
              ∫ ω in badEvent N, policyStageCost ψ_star lam j (shift2' ω) ∂μ :=
            setIntegral_congr_fun hB_meas fun ω hω ↦
              (modifiedOpt_on_bad hlam hrl_ub nStar hω j).1 (by omega)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, zero_add, heq]
      rwa [setIntegral_badEvent_shift2' μ₀ hp hr.le hpr hρ₀.le hρ₁.le hm hi] at hpt
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) ↦ htail_j j
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h1
    have hzero : (∑ j ∈ Finset.range M, if j = 0 then lam else 0) = lam := by
      rw [Finset.sum_eq_single 0 (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hb)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega : 0 < M)) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum_x : (∑ x : Fin N, ∑ j ∈ Finset.range M, μ.real (badEventAt x) *
          ∫ ω', policyStageCost ψ_star lam j ω' ∂(jointMeasure N (Measure.dirac x) p rStar
            hp hr.le hpr ρ hρ₀.le hρ₁.le)) ≤ μ.real (badEvent N) * ((M : ℝ) * cStar + K_opt) := by
      simp_rw [← Finset.mul_sum]
      calc ∑ x : Fin N, μ.real (badEventAt x) * ∑ j ∈ Finset.range M,
            ∫ ω', policyStageCost ψ_star lam j ω' ∂(jointMeasure N (Measure.dirac x) p rStar
              hp hr.le hpr ρ hρ₀.le hρ₁.le)
          ≤ ∑ x : Fin N, μ.real (badEventAt x) * ((M : ℝ) * cStar + K_opt) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
              have hx := (abs_le.mp (hKx x M)).2; linarith [hKx_le x]) measureReal_nonneg
        _ = μ.real (badEvent N) * ((M : ℝ) * cStar + K_opt) := by
            rw [← Finset.sum_mul, ← badEvent_real_eq_sum μ]
    linarith
  rw [hM_cast] at hB_greedy_lb hB_opt_ub
  have h_id : c₀ * (T : ℝ) - C₀ =
      (((T : ℝ) + 1) * cStar - (K + lam)) +
      (μ.real (badEvent N) * (((T : ℝ) - 1) * cInf - K_inf)) -
      ((1 + 3 * lam) + μ.real (badEvent N) * (((T : ℝ) - 1) * cStar + K_opt)) -
      (T : ℝ) * cStar - (cStar + |cStar|) := by dsimp only [c₀, C₀]; ring
  linarith [neg_abs_le cStar]

end Papers.arxiv_2210_09681
