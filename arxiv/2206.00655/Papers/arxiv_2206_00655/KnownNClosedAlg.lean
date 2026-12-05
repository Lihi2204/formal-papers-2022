module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.KnownNClosedCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `(131/80)`-Competitive Known-`n` Closed Online TSP Algorithm

This module defines the causal online algorithm `knownNClosedAlg` (`fwGoldStepper`), proves its
closed-feasibility (`knownNClosedAlg_feasibleClosed`), and proves the exact linear-arithmetic
closure lemmas at `cRatio = 131 / 80 = 1.6375 < 1.64` used by `KnownNClosed.lean` to refute
Appendix A Lemma 2 (`main.tex:730-757`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Reflection Symmetry for `(pos, rel)` Pairs -/

/-- Reflect a `(pos, rel)` pair across the origin: `(p, r) ↦ (-p, r)`. -/
@[expose] public def negPair (q : ℝ × ℝ) : ℝ × ℝ := (-q.1, q.2)

public theorem negPair_invol (q : ℝ × ℝ) : negPair (negPair q) = q := by
  ext <;> simp [negPair]

/-- Reflect a finite set of `(pos, rel)` pairs across the origin. -/
@[expose] public noncomputable def negPairs (S : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact S.image negPair

public theorem negPairs_invol (S : Finset (ℝ × ℝ)) : negPairs (negPairs S) = S := by
  classical
  ext q
  simp only [negPairs, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; simpa [negPair_invol] using hp
  · intro hq; exact ⟨negPair q, ⟨q, hq, rfl⟩, negPair_invol q⟩

public theorem negPairs_nonempty {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) :
    (negPairs S).Nonempty := by
  classical
  unfold negPairs
  exact hS.image negPair

public theorem origin_mem_negPairs {S : Finset (ℝ × ℝ)} (h0 : (0, 0) ∈ S) :
    (0, 0) ∈ negPairs S := by
  classical
  unfold negPairs
  refine Finset.mem_image.mpr ⟨(0, 0), h0, ?_⟩
  simp [negPair]

public theorem negPairs_subset {U S : Finset (ℝ × ℝ)} (h : U ⊆ S) :
    negPairs U ⊆ negPairs S := by
  classical
  unfold negPairs
  exact Finset.image_subset_image h

public theorem negPairs_insert (q : ℝ × ℝ) (S : Finset (ℝ × ℝ)) :
    negPairs (insert q S) = insert (negPair q) (negPairs S) := by
  classical simp [negPairs]

public theorem pairsLeft_negPairs {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} :
    pairsLeft (negPairs S) (negPairs_nonempty hS) = -pairsRight S hS := by
  classical
  refine le_antisymm ?_ ?_
  · rcases Finset.exists_mem_eq_sup' hS Prod.fst with ⟨q, hq, hEq⟩
    have hmem : negPair q ∈ negPairs S := by
      unfold negPairs; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have := pairsLeft_le (hS := negPairs_nonempty hS) hmem
    simp only [negPair] at this
    change pairsLeft (negPairs S) (negPairs_nonempty hS) ≤ -S.sup' hS Prod.fst
    linarith
  · refine Finset.le_inf' _ _ fun q hq => ?_
    unfold negPairs at hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [negPair]
    linarith [le_pairsRight (hS := hS) hp]

public theorem pairsRight_negPairs {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} :
    pairsRight (negPairs S) (negPairs_nonempty hS) = -pairsLeft S hS := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun q hq => ?_
    unfold negPairs at hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [negPair]
    linarith [pairsLeft_le (hS := hS) hp]
  · rcases Finset.exists_mem_eq_inf' hS Prod.fst with ⟨q, hq, hEq⟩
    have hmem : negPair q ∈ negPairs S := by
      unfold negPairs; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have := le_pairsRight (hS := negPairs_nonempty hS) hmem
    simp only [negPair] at this
    change -S.inf' hS Prod.fst ≤ pairsRight (negPairs S) (negPairs_nonempty hS)
    linarith

public theorem unservLeft_negPairs (U : Finset (ℝ × ℝ)) :
    unservLeft (negPairs U) = -unservRight U := by
  classical
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (unservRight_nonneg U) with h0 | hpos
    · rw [← h0, neg_zero]; exact unservLeft_nonpos _
    · have hmem : negPair (unservRight U, relAtRight U (unservRight U)) ∈ negPairs U := by
        unfold negPairs
        exact Finset.mem_image.mpr ⟨_, exists_unservRight_rel hpos, rfl⟩
      simpa [negPair] using unservLeft_le hmem
  · refine le_unservLeft_of_forall (by linarith [unservRight_nonneg U]) fun q hq => ?_
    unfold negPairs at hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [negPair]
    linarith [le_unservRight hp]

public theorem unservRight_negPairs (U : Finset (ℝ × ℝ)) :
    unservRight (negPairs U) = -unservLeft U := by
  have := unservLeft_negPairs (negPairs U)
  rw [negPairs_invol] at this
  linarith

public theorem relAtLeft_negPairs (U : Finset (ℝ × ℝ)) (p : ℝ) :
    relAtLeft (negPairs U) (-p) = relAtRight U p := by
  classical
  refine relAtLeft_eq_relAtRight_of_image negPair (fun _ => rfl) fun q => ?_
  simp only [negPairs, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hle⟩
    exact ⟨a, ha, by simp only [negPair] at hle; linarith, rfl⟩
  · rintro ⟨a, ha, hle, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by simp only [negPair]; linarith⟩

public theorem relAtRight_negPairs (U : Finset (ℝ × ℝ)) (p : ℝ) :
    relAtRight (negPairs U) (-p) = relAtLeft U p := by
  have := relAtLeft_negPairs (negPairs U) (-p)
  simpa [negPairs_invol] using this.symm

public theorem reqPairBound_negPairs {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} :
    reqPairBound (negPairs S) (negPairs_nonempty hS) = reqPairBound S hS := by
  classical
  have hle : ∀ (A : Finset (ℝ × ℝ)) (hA : A.Nonempty),
      reqPairBound (negPairs A) (negPairs_nonempty hA) ≤ reqPairBound A hA := by
    intro A hA
    rw [reqPairBound_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [pairsRight_negPairs (hS := hA), pairsLeft_negPairs (hS := hA)]
      linarith [two_span_le_reqPairBound (S := A) (hS := hA)]
    · intro q hq
      unfold negPairs at hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simpa [negPair, abs_neg] using single_le_reqPairBound (hS := hA) hp
    · intro q₁ hq₁ q₂ hq₂
      unfold negPairs at hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
      have heq : pairCost (negPair p₁) (negPair p₂) = pairCost p₁ p₂ := by
        rw [pairCost_eq, pairCost_eq]
        unfold negPair
        have hdiff : |-p₁.1 - -p₂.1| = |p₁.1 - p₂.1| := by
          rw [show -p₁.1 - -p₂.1 = -(p₁.1 - p₂.1) by ring, abs_neg]
        dsimp only
        rw [hdiff, abs_neg, abs_neg]
      rw [heq]
      exact pairCost_le_reqPairBound (hS := hA) hp₁ hp₂
  refine le_antisymm (hle S hS) ?_
  have h2 := hle (negPairs S) (negPairs_nonempty hS)
  convert h2 using 1
  congr 1
  exact (negPairs_invol S).symm

public theorem finishDist_neg (x L R : ℝ) : finishDist (-x) (-R) (-L) = finishDist x L R := by
  rw [finishDist_eq, finishDist_eq]
  have h1 : |-x - -R| = |x - R| := by rw [show -x - -R = -(x - R) by ring, abs_neg]
  have h2 : |-x - -L| = |x - L| := by rw [show -x - -L = -(x - L) by ring, abs_neg]
  rw [h1, h2, min_comm]
  congr 1 <;> ring

/-- Competitive ratio achieved by `knownNClosedAlg`: `131 / 80 = 1.6375 < 1.64 = 41 / 25`. -/
@[expose] public noncomputable def cRatio : ℝ := 131 / 80

/-- Monotone switching predicate `okRGold` on the left side (`x ≤ 0`, `Lu < x`, `rL = rel(Lu)`). -/
@[expose] public def okRGold (t x Lu rL Bt : ℝ) : Prop :=
  t - x ≤ (cRatio - 1) * Bt ∨
    (t - x ≤ (cRatio - 1) * Bt + rL + Lu ∧ t - x ≤ (2 * cRatio - 2) * (t - Lu))

/-- Full switching predicate `okRGold'`: requires both `finR ≤ cRatio * Bt` and `okRGold`. -/
@[expose] public def okRGold' (t x Lu rL Ru Bt : ℝ) : Prop :=
  t - x + 2 * Ru - 2 * Lu ≤ cRatio * Bt ∧ okRGold t x Lu rL Bt

/-- Far-opposite condition `I_far` on `s = t - x` with far target `(Ru, rR)` and bound `Bt`. -/
@[expose] public def farCond (s r R Bt : ℝ) : Prop :=
  (2 * cRatio - 3) * s + (2 - cRatio) * r ≥ cRatio * R ∨ s ≤ r + (cRatio - 1) * Bt - R

/-- Unified crossing / same-side condition `J(s, r, R)`: either `F1` holds or `s ≤ 2 * r`. -/
@[expose] public def crossCond (s r R : ℝ) : Prop :=
  (2 * cRatio - 3) * s + (2 - cRatio) * r ≥ cRatio * R ∨ s ≤ 2 * r

/-- Hold-mode waypoint tail on the left side (`x₀ ≤ 0`, `0 < R_rem ≤ La`). -/
@[expose] public noncomputable def holdLeftTail (t₀ x₀ R_rem Bt : ℝ) : List (ℝ × ℝ) :=
  let p₀ := -x₀
  let pHold := max 0 ((cRatio - 1) * Bt - 2 * R_rem)
  let tLeave := cRatio * Bt - 2 * R_rem - p₀
  if t₀ ≥ Bt ∨ p₀ ≤ pHold then []
  else if tLeave ≤ t₀ then [(t₀ + (p₀ - pHold), -pHold)]
  else [(tLeave, x₀), (tLeave + (p₀ - pHold), -pHold)]

public theorem holdLeftTail_chain (t₀ x₀ R_rem Bt : ℝ) :
    ((t₀, x₀) :: holdLeftTail t₀ x₀ R_rem Bt).IsChain WpStep := by
  unfold holdLeftTail
  dsimp only
  split_ifs with h1 h2
  · exact List.IsChain.singleton _
  · push Not at h1
    refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
    have hdiff : -max 0 ((cRatio - 1) * Bt - 2 * R_rem) - x₀ =
        -x₀ - max 0 ((cRatio - 1) * Bt - 2 * R_rem) := by ring
    rw [hdiff, abs_of_nonneg (by linarith)]
    linarith
  · push Not at h1 h2
    refine List.IsChain.cons_cons ⟨by linarith, by rw [sub_self, abs_zero]; linarith⟩ ?_
    refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
    have hdiff : -max 0 ((cRatio - 1) * Bt - 2 * R_rem) - x₀ =
        -x₀ - max 0 ((cRatio - 1) * Bt - 2 * R_rem) := by ring
    rw [hdiff, abs_of_nonneg (by linarith)]
    linarith

/-- Optimal closed finish plan from `(t, x)` serving `[Lu, Ru]` and returning to `0`. -/
@[expose] public noncomputable def finalClosedTail (t x Lu Ru : ℝ) : List (ℝ × ℝ) :=
  if |x - Lu| + (Ru - Lu) + Ru ≤ |x - Ru| + (Ru - Lu) - Lu then
    let t₁ := t + |x - Lu|
    let t₂ := t₁ + (Ru - Lu)
    [(t₁, Lu), (t₂, Ru), (t₂ + Ru, 0)]
  else
    let t₁ := t + |x - Ru|
    let t₂ := t₁ + (Ru - Lu)
    [(t₁, Ru), (t₂, Lu), (t₂ - Lu, 0)]

public theorem finalClosedTail_chain (t x Lu Ru : ℝ) (hLu : Lu ≤ 0) (hRu : 0 ≤ Ru) :
    ((t, x) :: finalClosedTail t x Lu Ru).IsChain WpStep := by
  unfold finalClosedTail
  split_ifs
  · dsimp only
    have h1 : |Lu - x| = |x - Lu| := abs_sub_comm _ _
    refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (x - Lu)], by rw [h1]; linarith⟩ ?_
    refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ ?_
    · rw [abs_of_nonneg (by linarith)]; linarith
    · refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
      rw [zero_sub, abs_neg, abs_of_nonneg hRu]; linarith
  · dsimp only
    have h1 : |Ru - x| = |x - Ru| := abs_sub_comm _ _
    refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg (x - Ru)], by rw [h1]; linarith⟩ ?_
    refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ ?_
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
      rw [zero_sub, abs_neg, abs_of_nonpos hLu]; linarith

/-- Left-side (`x ≤ 0`) timed plan tail for `fwGold` when `#released < n`. -/
@[expose] public noncomputable def fwGoldLeftTail (t x La Ra Lu rL Ru Bt : ℝ) : List (ℝ × ℝ) := by
  classical
  exact if Lu = 0 ∧ Ru = 0 then [(t + |x|, 0)]
    else if x = 0 then
      if Ru ≤ -Lu then
        let t₁ := t - Lu
        if Ru = 0 then [(t₁, Lu), (t₁ - Lu, 0)]
        else (t₁, Lu) :: holdLeftTail t₁ Lu Ru Bt
      else
        let t₁ := t + Ru
        if Lu = 0 then [(t₁, Ru), (t₁ + Ru, 0)]
        else (t₁, Ru) :: negWpList (holdLeftTail t₁ (-Ru) (-Lu) Bt)
    else if Lu < x then
      if La < Ru ∧ okRGold' t x Lu rL Ru Bt then
        let t₁ := t + (Ru - x)
        if -Lu ≤ Ra then (t₁, Ru) :: negWpList (holdLeftTail t₁ (-Ru) (-Lu) Bt)
        else [(t₁, Ru), (t₁ + (Ru - Lu), Lu), (t₁ + (Ru - Lu) - Lu, 0)]
      else
        let t₁ := t + (x - Lu)
        if Ru = 0 then [(t₁, Lu), (t₁ - Lu, 0)]
        else if Ru ≤ La then (t₁, Lu) :: holdLeftTail t₁ Lu Ru Bt
        else [(t₁, Lu), (t₁ + (Ru - Lu), Ru), (t₁ + (Ru - Lu) + Ru, 0)]
    else if Ru = 0 then [(t - x, 0)]
    else if La < Ru then [(t + (Ru - x), Ru), (t + (Ru - x) + Ru, 0)]
    else holdLeftTail t x Ru Bt

public theorem fwGoldLeftTail_chain (t x La Ra Lu rL Ru Bt : ℝ)
    (hx : x ≤ 0) (hLu : Lu ≤ 0) (hRu : 0 ≤ Ru) :
    ((t, x) :: fwGoldLeftTail t x La Ra Lu rL Ru Bt).IsChain WpStep := by
  classical
  unfold fwGoldLeftTail
  split_ifs with h0 hx0 hdir hRu0 hLu0 hLux hgoR hLuRa hRu02 hRuLa2 hRu03 hRuLa3
  · refine List.IsChain.cons_cons ⟨by linarith [abs_nonneg x], ?_⟩ (List.IsChain.singleton _)
    simp
  · subst hx0
    refine List.IsChain.cons_cons ⟨by linarith, by simp [abs_of_nonpos hLu]⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonpos hLu]; linarith⟩
      (List.IsChain.singleton _)
  · subst hx0
    refine List.IsChain.cons_cons ⟨by linarith, by simp [abs_of_nonpos hLu]⟩
      (holdLeftTail_chain (t - Lu) Lu Ru Bt)
  · subst hx0
    refine List.IsChain.cons_cons ⟨by linarith, by simp [abs_of_nonneg hRu]⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonneg hRu]; linarith⟩
      (List.IsChain.singleton _)
  · subst hx0
    refine List.IsChain.cons_cons ⟨by linarith, by simp [abs_of_nonneg hRu]⟩ ?_
    have hc := negWpList_chain (holdLeftTail_chain (t + Ru) (-Ru) (-Lu) Bt)
    simpa [negWpList_cons] using hc
  · refine List.IsChain.cons_cons ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩ ?_
    have hc := negWpList_chain (holdLeftTail_chain (t + (Ru - x)) (-Ru) (-Lu) Bt)
    simpa [negWpList_cons] using hc
  · refine List.IsChain.cons_cons ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonpos hLu]; linarith⟩
      (List.IsChain.singleton _)
  · refine List.IsChain.cons_cons
      ⟨by linarith, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonpos hLu]; linarith⟩
      (List.IsChain.singleton _)
  · refine List.IsChain.cons_cons
      ⟨by linarith, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩
      (holdLeftTail_chain (t + (x - Lu)) Lu Ru Bt)
  · refine List.IsChain.cons_cons
      ⟨by linarith, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonneg hRu]; linarith⟩
      (List.IsChain.singleton _)
  · refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonpos hx]; linarith⟩
      (List.IsChain.singleton _)
  · refine List.IsChain.cons_cons ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩ ?_
    refine List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonneg hRu]; linarith⟩
      (List.IsChain.singleton _)
  · exact holdLeftTail_chain t x Ru Bt

/-- The concrete `TimedStepper` implementing `FW4_gold'(131/80)` for known-`n` closed online TSP. -/
public noncomputable def fwGoldStepper : TimedStepper where
  plan t x relSet unservSet isFinal := by
    classical
    let Lu := unservLeft unservSet
    let Ru := unservRight unservSet
    exact if isFinal then
      ⟨finalClosedTail t x Lu Ru, finalClosedTail_chain t x Lu Ru
        (unservLeft_nonpos unservSet) (unservRight_nonneg unservSet)⟩
    else if hS : relSet.Nonempty then
      let La := -pairsLeft relSet hS
      let Ra := pairsRight relSet hS
      let Bt := reqPairBound relSet hS
      let rL := relAtLeft unservSet Lu
      let rR := relAtRight unservSet Ru
      if hx : x ≤ 0 then
        ⟨fwGoldLeftTail t x La Ra Lu rL Ru Bt,
          fwGoldLeftTail_chain t x La Ra Lu rL Ru Bt hx
            (unservLeft_nonpos unservSet) (unservRight_nonneg unservSet)⟩
      else
        ⟨negWpList (fwGoldLeftTail t (-x) Ra La (-Ru) rR (-Lu) Bt), by
          have hc := negWpList_chain (fwGoldLeftTail_chain t (-x) Ra La (-Ru) rR (-Lu) Bt
            (by linarith) (by linarith [unservRight_nonneg unservSet])
            (by linarith [unservLeft_nonpos unservSet]))
          simpa [negWpList_cons] using hc⟩
    else ⟨[], List.IsChain.singleton _⟩

/-- The `(131/80)`-competitive causal `OnlineAlg` for closed online TSP with known `n`. -/
public noncomputable def knownNClosedAlg : OnlineAlg where
  traj Q := runTimedTraj Q fwGoldStepper
  causal := fun Q₁ Q₂ t ht hagree => runTimedTraj_causal fwGoldStepper Q₁ Q₂ t ht hagree

/-- Unfolding equation for `knownNClosedAlg.traj`. -/
public theorem knownNClosedAlg_traj_eq {n : ℕ} (Q : Instance n) :
    knownNClosedAlg.traj Q = runTimedTraj Q fwGoldStepper := by rfl

/-- Unfolding equation for `(fwGoldStepper.plan t x S U false).tail` when `x ≤ 0`. -/
public theorem fwGoldStepper_plan_left {t x : ℝ} {S U : Finset (ℝ × ℝ)}
    (hS : S.Nonempty) (hx : x ≤ 0) :
    (fwGoldStepper.plan t x S U false).tail =
      fwGoldLeftTail t x (-pairsLeft S hS) (pairsRight S hS)
        (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U) (reqPairBound S hS) := by
  simp [fwGoldStepper, hS, hx]

/-- Unfolding equation for `(fwGoldStepper.plan t x S U false).tail` when `¬ x ≤ 0`. -/
public theorem fwGoldStepper_plan_right {t x : ℝ} {S U : Finset (ℝ × ℝ)}
    (hS : S.Nonempty) (hx : ¬ x ≤ 0) :
    (fwGoldStepper.plan t x S U false).tail =
      negWpList (fwGoldLeftTail t (-x) (pairsRight S hS) (-pairsLeft S hS)
        (-unservRight U) (relAtRight U (unservRight U)) (-unservLeft U) (reqPairBound S hS)) := by
  simp [fwGoldStepper, hS, hx]

/-- After `lastRel Q`, the final plan of `fwGoldStepper` serves all requests and returns to `0`
by `lastRel Q + finishDist xLast LuLast RuLast`. -/
public theorem knownNClosedAlg_valid_of_state {n : ℕ} (Q : Instance n)
    (xLast : ℝ) (SLast : Finset (Fin (n + 1))) (pref : List (ℝ × ℝ))
    (hServ : ∀ i : Fin (n + 1), (Q.req i).ServedBy (knownNClosedAlg.traj Q) (lastRel Q) ↔
      i ∈ updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)])
    (hW : (runTimedWaypoints Q fwGoldStepper).pts = pref ++ (lastRel Q, xLast) ::
      (fwGoldStepper.plan (lastRel Q) xLast (relPairs Q (lastRel Q))
        (unservPairsOf Q (lastRel Q) (updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]))
        true).tail) :
    let ULast := unservPairsOf Q (lastRel Q) (updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)])
    IsClosedValid Q (knownNClosedAlg.traj Q)
      (lastRel Q + finishDist xLast (unservLeft ULast) (unservRight ULast)) := by
  classical
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  set ULast := unservPairsOf Q tL S'
  set Lu := unservLeft ULast
  set Ru := unservRight ULast
  have hLu : Lu ≤ 0 := unservLeft_nonpos ULast
  have hRu : 0 ≤ Ru := unservRight_nonneg ULast
  have htL : 0 ≤ tL := lastRel_nonneg Q
  have hplan : (fwGoldStepper.plan tL xLast (relPairs Q tL) ULast true).tail =
      finalClosedTail tL xLast Lu Ru := by
    simp [fwGoldStepper, Lu, Ru]
  rw [hplan] at hW
  unfold finalClosedTail at hW
  set W := runTimedWaypoints Q fwGoldStepper
  dsimp only
  have htraj : knownNClosedAlg.traj Q = W.toTrajectory := runTimedTraj_eq Q fwGoldStepper
  rw [htraj] at hServ ⊢
  change IsClosedValid Q W.toTrajectory (tL + finishDist xLast Lu Ru)
  rw [finishDist_eq]
  split_ifs at hW with hdir
  · dsimp only at hW
    rw [min_eq_left hdir]
    set t₁ := tL + |xLast - Lu|
    set t₂ := t₁ + (Ru - Lu)
    set T := t₂ + Ru
    have hT_eq : tL + (|xLast - Lu| + (Ru - Lu) + Ru) = T := by simp only [T, t₂, t₁]; ring
    rw [hT_eq]
    have hT0 : 0 ≤ T := by
      have : 0 ≤ |xLast - Lu| := abs_nonneg _
      simp only [T, t₂, t₁]; linarith
    have hp1 : W.toTrajectory.pos t₁ = Lu := W.pos_of_mem (p := (t₁, Lu)) (by rw [hW]; simp)
    have hp2 : W.toTrajectory.pos t₂ = Ru := W.pos_of_mem (p := (t₂, Ru)) (by rw [hW]; simp [t₂])
    have hp3 : W.toTrajectory.pos T = 0 := W.pos_of_mem (p := (T, 0)) (by rw [hW]; simp [T, t₂])
    refine ⟨⟨hT0, fun i => ?_⟩, hp3⟩
    by_cases hi : i ∈ S'
    · exact ((hServ i).mpr hi).mono (by dsimp only [T, t₂, t₁]; linarith [abs_nonneg (xLast - Lu)])
    · have hmem : ((Q.req i).pos, (Q.req i).rel) ∈ ULast :=
        (mem_unservPairsOf Q tL S' _).mpr ⟨i, rel_le_lastRel Q i, hi, rfl⟩
      have hL_le : Lu ≤ (Q.req i).pos := unservLeft_le hmem
      have hR_ge : (Q.req i).pos ≤ Ru := le_unservRight hmem
      rcases W.toTrajectory.exists_pos_between
          (by simp only [t₁]; linarith [abs_nonneg (xLast - Lu)])
          (by simp only [t₂]; linarith : t₁ ≤ t₂)
          (by rw [hp1, hp2]; exact ⟨(min_le_left _ _).trans hL_le, hR_ge.trans (le_max_right _ _)⟩)
        with ⟨s, ⟨hs1, hs2⟩, hs3⟩
      exact ⟨s, (rel_le_lastRel Q i).trans
        (by simp only [t₁] at hs1; linarith [abs_nonneg (xLast - Lu)]),
        hs2.trans (by simp only [T]; linarith), hs3⟩
  · dsimp only at hW
    push Not at hdir
    rw [min_eq_right (le_of_lt hdir)]
    set t₁ := tL + |xLast - Ru|
    set t₂ := t₁ + (Ru - Lu)
    set T := t₂ - Lu
    have hT_eq : tL + (|xLast - Ru| + (Ru - Lu) - Lu) = T := by simp only [T, t₂, t₁]; ring
    rw [hT_eq]
    have hT0 : 0 ≤ T := by
      have : 0 ≤ |xLast - Ru| := abs_nonneg _
      simp only [T, t₂, t₁]; linarith
    have hp1 : W.toTrajectory.pos t₁ = Ru := W.pos_of_mem (p := (t₁, Ru)) (by rw [hW]; simp)
    have hp2 : W.toTrajectory.pos t₂ = Lu := W.pos_of_mem (p := (t₂, Lu)) (by rw [hW]; simp [t₂])
    have hp3 : W.toTrajectory.pos T = 0 := W.pos_of_mem (p := (T, 0)) (by rw [hW]; simp [T, t₂])
    refine ⟨⟨hT0, fun i => ?_⟩, hp3⟩
    by_cases hi : i ∈ S'
    · exact ((hServ i).mpr hi).mono (by dsimp only [T, t₂, t₁]; linarith [abs_nonneg (xLast - Ru)])
    · have hmem : ((Q.req i).pos, (Q.req i).rel) ∈ ULast :=
        (mem_unservPairsOf Q tL S' _).mpr ⟨i, rel_le_lastRel Q i, hi, rfl⟩
      have hL_le : Lu ≤ (Q.req i).pos := unservLeft_le hmem
      have hR_ge : (Q.req i).pos ≤ Ru := le_unservRight hmem
      rcases W.toTrajectory.exists_pos_between
          (by simp only [t₁]; linarith [abs_nonneg (xLast - Ru)])
          (by simp only [t₂]; linarith : t₁ ≤ t₂)
          (by rw [hp1, hp2]; exact ⟨(min_le_right _ _).trans hL_le, hR_ge.trans (le_max_left _ _)⟩)
        with ⟨s, ⟨hs1, hs2⟩, hs3⟩
      exact ⟨s, (rel_le_lastRel Q i).trans
        (by simp only [t₁] at hs1; linarith [abs_nonneg (xLast - Ru)]),
        hs2.trans (by simp only [T]; linarith), hs3⟩

/-- `knownNClosedAlg` is closed-feasible on every instance. -/
public theorem knownNClosedAlg_feasibleClosed : knownNClosedAlg.FeasibleClosed := by
  intro n Q
  rcases runTimedWaypoints_induction Q fwGoldStepper (fun _ _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) with ⟨xLast, SLast, pref, _, hServ, hW⟩
  exact ⟨_, knownNClosedAlg_valid_of_state Q xLast SLast pref hServ hW⟩

/-! ### Exact Linear-Arithmetic Closure Lemmas (at `cRatio = 131 / 80`) -/

/-- Universal monotonicity of `okRGold`: if `okRGold` holds at `(t, x, Lu, rL, Bt)`, then
`t - x + 2 * R - 2 * Lu ≤ cRatio * B` holds for any `R` and `B` satisfying the span and
pairwise lower bounds with `(Lu, rL)` and `(R, t)`. -/
public theorem okRGold_universal {t x Lu rL Bt R B : ℝ}
    (hBt : Bt ≤ B)
    (hspan : 2 * (R - Lu) ≤ B)
    (hpair : min (rL + (R - Lu) + R) (t + (R - Lu) + (-Lu)) ≤ B)
    (hgold : okRGold t x Lu rL Bt) :
    t - x + 2 * R - 2 * Lu ≤ cRatio * B := by
  unfold okRGold cRatio at *
  rcases hgold with h1 | ⟨h2, h3⟩
  · linarith
  · rcases le_total (rL + (R - Lu) + R) (t + (R - Lu) + (-Lu)) with hmin | hmin
    · rw [min_eq_left hmin] at hpair
      linarith
    · rw [min_eq_right hmin] at hpair
      linarith

/-- Hold-mode `Safe_pair(131/80)` arithmetic core for `L' > p` and `b ≤ Ru`. -/
public theorem hold_safePair_arith {s p Ru rR Bt L' B2 : ℝ}
    (hp : 0 ≤ p) (hBt4 : 4 * Ru ≤ Bt)
    (hB_Bt : Bt ≤ B2) (hB_sL : s + L' ≤ B2) (hB_sp : 2 * (Ru + L') ≤ B2)
    (hB_pair : min (rR + (Ru + L') + L') (s + (Ru + L') + Ru) ≤ B2)
    (hHold : s + 4 * p ≥ 5 * Ru ∨ rR + p ≥ 2 * Ru) :
    s + 2 * L' - p + 2 * Ru ≤ cRatio * B2 := by
  unfold cRatio
  rcases hHold with h1 | h2
  · linarith
  · rcases le_total (rR + (Ru + L') + L') (s + (Ru + L') + Ru) with hmin | hmin
    · rw [min_eq_left hmin] at hB_pair
      rcases le_total s (7 / 2 * Ru) with hs | hs <;> linarith
    · rw [min_eq_right hmin] at hB_pair
      linarith

/-- Far-opposite (`Ru > La`) `Safe_pair(131/80)` arithmetic core along `[x, 0]` (`s' = s - p'`). -/
public theorem far_safePair_arith {s p' Ru rR Bt L' B2 : ℝ}
    (hp' : 0 ≤ p') (hL' : 0 ≤ L')
    (hB_Bt : Bt ≤ B2) (hB_sL : (s - p') + L' ≤ B2) (hB_sp : 2 * (Ru + L') ≤ B2)
    (hB_pair : min (rR + (Ru + L') + L') ((s - p') + (Ru + L') + Ru) ≤ B2)
    (hFar : farCond s rR Ru Bt) :
    (s - p') + (2 * L' - p') + 2 * Ru ≤ cRatio * B2 := by
  unfold farCond cRatio at *
  rcases le_total (rR + (Ru + L') + L') ((s - p') + (Ru + L') + Ru) with hmin | hmin
  · rw [min_eq_left hmin] at hB_pair
    rcases hFar with h1 | h2 <;> linarith
  · rw [min_eq_right hmin] at hB_pair
    linarith

/-- Two-sided simultaneous arrival `(a, s)` and `(b, s)` (`a ≤ 0 ≤ b`) satisfies factor
`3/2 ≤ cRatio` for any `x = -p` with `0 ≤ p` and `2 * (R' + p) ≤ B2`. -/
public theorem both_new_safePair_arith {s p L' R' B2 : ℝ}
    (hp : 0 ≤ p) (hR' : 0 ≤ R')
    (hB_sR : s + R' ≤ B2) (hB_spR : 2 * (R' + p) ≤ B2)
    (hB_spLR : 2 * (R' + L') ≤ B2)
    (hB_pair : min (s + (R' + L') + L') (s + (R' + L') + R') ≤ B2) :
    s + finishDist (-p) (-L') R' ≤ cRatio * B2 := by
  unfold cRatio
  rw [finishDist_eq]
  have hle0 : s + min (|-p - -L'| + (R' - -L') + R') (|-p - R'| + (R' - -L') - -L') ≤
      s + (|-p - -L'| + (R' - -L') + R') := by
    linarith [min_le_left (|-p - -L'| + (R' - -L') + R') (|-p - R'| + (R' - -L') - -L')]
  refine hle0.trans ?_
  have h1 : |-p - -L'| = |L' - p| := by rw [show -p - -L' = L' - p by ring]
  rw [h1]
  rcases le_total L' p with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    rcases le_total L' R' with hLR | hLR
    · rw [min_eq_left (by linarith)] at hB_pair; linarith
    · rw [min_eq_right (by linarith)] at hB_pair; linarith

/-- Case A (`rR = t = r`) universal closure of `farCond` and `crossCond` for every intermediate
step `d ∈ [0, Lu_a - p]` along `MoveLeft`, using `crossCond (r - p) rL Lu_a` and `¬ okRGold'`. -/
public theorem rR_eq_t_farCross_closure {r p Lu_a Ru Bt rL d : ℝ}
    (hp0 : 0 ≤ p) (hd0 : 0 ≤ d) (hd : d ≤ Lu_a - p) (hLuRu : Lu_a ≤ Ru)
    (hr0 : 0 ≤ r) (hrLr : rL ≤ r)
    (hfinL : r - p + 2 * Lu_a + 2 * Ru ≤ cRatio * Bt)
    (hspan : 2 * (Ru + Lu_a) ≤ Bt)
    (hpair : min (rL + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) ≤ Bt)
    (hSame : crossCond (r - p) rL Lu_a)
    (hnok : ¬ okRGold' r (-p) (-Lu_a) rL Ru Bt) :
    farCond (r + p + 2 * d) r Ru Bt ∧ crossCond (r + p + 2 * d) r Ru := by
  unfold farCond crossCond okRGold' okRGold cRatio at *
  have hnok' : r - -p + 2 * Ru - 2 * -Lu_a > 131 / 80 * Bt ∨
      ((131 / 80 - 1) * Bt < r - -p ∧
        ((131 / 80 - 1) * Bt + rL + -Lu_a < r - -p ∨
          (2 * (131 / 80) - 2) * (r - -Lu_a) < r - -p)) := by
    by_contra h; push Not at h; apply hnok
    refine ⟨h.1, ?_⟩
    by_cases h1 : r - -p ≤ (131 / 80 - 1) * Bt
    · exact Or.inl h1
    · exact Or.inr (h.2 (lt_of_not_ge h1))
  constructor
  · by_contra hcon; push Not at hcon; rcases hcon with ⟨hF1, hF2⟩
    rcases le_total (rL + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) with hmin | hmin
    · rw [min_eq_left hmin] at hpair
      rcases hSame with hS1 | hS2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
    · rw [min_eq_right hmin] at hpair
      rcases hSame with hS1 | hS2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
  · by_contra hcon; push Not at hcon; rcases hcon with ⟨hF1, hC2⟩
    rcases le_total (rL + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) with hmin | hmin
    · rw [min_eq_left hmin] at hpair
      rcases hSame with hS1 | hS2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
    · rw [min_eq_right hmin] at hpair
      rcases hSame with hS1 | hS2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith

/-- Case B (`rL = t ≥ r`) universal closure of `farCond` and `crossCond` for every intermediate
step `d ∈ [0, Lu_a - p]` along `MoveLeft`, with independent `Lu_a ≤ La ≤ Ru`. -/
public theorem rL_eq_t_farCross_closure {t r p Lu_a La Ru Bt d : ℝ}
    (hp0 : 0 ≤ p) (hd0 : 0 ≤ d) (hd : d ≤ Lu_a - p)
    (hLuLa : Lu_a ≤ La) (hLaRu : La ≤ Ru) (hr0 : 0 ≤ r)
    (hFar : farCond (t + p) r Ru Bt) (hCross : crossCond (t + p) r Ru)
    (hfinL : t - p + 2 * Lu_a + 2 * Ru ≤ cRatio * Bt)
    (hspan : 2 * (Ru + La) ≤ Bt)
    (hpair : min (t + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) ≤ Bt)
    (hnok : ¬ okRGold' t (-p) (-Lu_a) t Ru Bt) :
    farCond (t + p + 2 * d) r Ru Bt ∧ crossCond (t + p + 2 * d) r Ru := by
  unfold farCond crossCond okRGold' okRGold cRatio at *
  have hnok' : t - -p + 2 * Ru - 2 * -Lu_a > 131 / 80 * Bt ∨
      ((131 / 80 - 1) * Bt < t - -p ∧
        ((131 / 80 - 1) * Bt + t + -Lu_a < t - -p ∨
          (2 * (131 / 80) - 2) * (t - -Lu_a) < t - -p)) := by
    by_contra h; push Not at h; apply hnok
    refine ⟨h.1, ?_⟩
    by_cases h1 : t - -p ≤ (131 / 80 - 1) * Bt
    · exact Or.inl h1
    · exact Or.inr (h.2 (lt_of_not_ge h1))
  constructor
  · by_contra hcon; push Not at hcon; rcases hcon with ⟨hF1, hF2⟩
    rcases le_total (t + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) with hmin | hmin
    · rw [min_eq_left hmin] at hpair
      rcases hFar with hFo1 | hFo2 <;> rcases hCross with hCo1 | hCo2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
    · rw [min_eq_right hmin] at hpair
      rcases hFar with hFo1 | hFo2 <;> rcases hCross with hCo1 | hCo2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
  · by_contra hcon; push Not at hcon; rcases hcon with ⟨hF1, hC2⟩
    rcases le_total (t + (Ru + Lu_a) + Ru) (r + (Ru + Lu_a) + Lu_a) with hmin | hmin
    · rw [min_eq_left hmin] at hpair
      rcases hFar with hFo1 | hFo2 <;> rcases hCross with hCo1 | hCo2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith
    · rw [min_eq_right hmin] at hpair
      rcases hFar with hFo1 | hFo2 <;> rcases hCross with hCo1 | hCo2 <;>
        rcases hnok' with hN0 | ⟨hN1, hN2 | hN3⟩ <;> linarith

/-! ### Semantic API characterization lemmas -/

public theorem negPair_fst (q : ℝ × ℝ) : (negPair q).1 = -q.1 := rfl

public theorem negPair_snd (q : ℝ × ℝ) : (negPair q).2 = q.2 := rfl

public theorem negPair_mk (p r : ℝ) : negPair (p, r) = (-p, r) := rfl

public theorem mem_negPairs {S : Finset (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ negPairs S ↔ ∃ a ∈ S, negPair a = q := by
  classical
  unfold negPairs
  exact Finset.mem_image

public theorem cRatio_eq : cRatio = 131 / 80 := rfl

public theorem okRGold_iff (t x Lu rL Bt : ℝ) :
    okRGold t x Lu rL Bt ↔
      t - x ≤ (cRatio - 1) * Bt ∨
        (t - x ≤ (cRatio - 1) * Bt + rL + Lu ∧ t - x ≤ (2 * cRatio - 2) * (t - Lu)) := Iff.rfl

public theorem okRGold'_iff (t x Lu rL Ru Bt : ℝ) :
    okRGold' t x Lu rL Ru Bt ↔
      t - x + 2 * Ru - 2 * Lu ≤ cRatio * Bt ∧ okRGold t x Lu rL Bt := Iff.rfl

public theorem farCond_iff (s r R Bt : ℝ) :
    farCond s r R Bt ↔
      (2 * cRatio - 3) * s + (2 - cRatio) * r ≥ cRatio * R ∨ s ≤ r + (cRatio - 1) * Bt - R :=
  Iff.rfl

public theorem crossCond_iff (s r R : ℝ) :
    crossCond s r R ↔
      (2 * cRatio - 3) * s + (2 - cRatio) * r ≥ cRatio * R ∨ s ≤ 2 * r := Iff.rfl

public theorem fwGoldLeftTail_eq (t x La Ra Lu rL Ru Bt : ℝ)
    [Decidable (Lu = 0 ∧ Ru = 0)] [Decidable (x = 0)] [Decidable (Ru ≤ -Lu)]
    [Decidable (Ru = 0)] [Decidable (Lu = 0)] [Decidable (Lu < x)]
    [Decidable (La < Ru ∧ okRGold' t x Lu rL Ru Bt)] [Decidable (-Lu ≤ Ra)]
    [Decidable (Ru ≤ La)] [Decidable (La < Ru)] :
    fwGoldLeftTail t x La Ra Lu rL Ru Bt =
      if Lu = 0 ∧ Ru = 0 then [(t + |x|, 0)]
      else if x = 0 then
        if Ru ≤ -Lu then
          let t₁ := t - Lu
          if Ru = 0 then [(t₁, Lu), (t₁ - Lu, 0)]
          else (t₁, Lu) :: holdLeftTail t₁ Lu Ru Bt
        else
          let t₁ := t + Ru
          if Lu = 0 then [(t₁, Ru), (t₁ + Ru, 0)]
          else (t₁, Ru) :: negWpList (holdLeftTail t₁ (-Ru) (-Lu) Bt)
      else if Lu < x then
        if La < Ru ∧ okRGold' t x Lu rL Ru Bt then
          let t₁ := t + (Ru - x)
          if -Lu ≤ Ra then (t₁, Ru) :: negWpList (holdLeftTail t₁ (-Ru) (-Lu) Bt)
          else [(t₁, Ru), (t₁ + (Ru - Lu), Lu), (t₁ + (Ru - Lu) - Lu, 0)]
        else
          let t₁ := t + (x - Lu)
          if Ru = 0 then [(t₁, Lu), (t₁ - Lu, 0)]
          else if Ru ≤ La then (t₁, Lu) :: holdLeftTail t₁ Lu Ru Bt
          else [(t₁, Lu), (t₁ + (Ru - Lu), Ru), (t₁ + (Ru - Lu) + Ru, 0)]
      else if Ru = 0 then [(t - x, 0)]
      else if La < Ru then [(t + (Ru - x), Ru), (t + (Ru - x) + Ru, 0)]
      else holdLeftTail t x Ru Bt := by
  classical
  unfold fwGoldLeftTail
  split_ifs <;> rfl

end

end Papers.arxiv_2206_00655
