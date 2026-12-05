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

public import Papers.arxiv_2206_00655.KnownNClosedAlg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inductive Invariant `GoldInv`: Base Case, Arrival Preservation, and Basic Motion Segments

This module defines the reflection-symmetric inductive invariant `GoldInv` for `knownNClosedAlg`
(`FW4_gold'` at `cRatio = 131 / 80`), proves reflection symmetry (`GoldInv_neg`), initialization
(`GoldInv_init`), arrival preservation (`GoldInv_arrival`), and the first two atomic motion
segments (`GoldInv_return_zero` and `GoldInv_move_left_seg`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Reflection-Symmetric Inductive Invariant `GoldInv` -/

/-- Left-side (`x ≤ 0`) invariant conditions of `FW4_gold'(131/80)`. -/
@[expose] public def GoldSide (t x : ℝ) (S U : Finset (ℝ × ℝ)) (hS : S.Nonempty) : Prop := by
  classical
  let La := -pairsLeft S hS
  let Bt := reqPairBound S hS
  let Lu := unservLeft U
  let Ru := unservRight U
  let rL := relAtLeft U Lu
  let rR := relAtRight U Ru
  exact (0 < Ru → Ru ≤ La → (x ≤ Lu ∨ (x < 0 ∧ -Lu < Ru)) →
      t + 4 * (-x) ≥ 5 * Ru ∨ rR + (-x) ≥ 2 * Ru) ∧
    (La < Ru →
      if Lu < x ∧ x < 0 ∧ ¬ okRGold' t x Lu rL Ru Bt then
        ∀ d : ℝ, 0 ≤ d → d ≤ x - Lu →
          farCond (t - x + 2 * d) rR Ru Bt ∧ crossCond (t - x + 2 * d) rR Ru
      else
        farCond (t - x) rR Ru Bt ∧ crossCond (t - x) rR Ru) ∧
    (Lu < x → (x < 0 → ¬ (La < Ru ∧ okRGold' t x Lu rL Ru Bt)) → (x = 0 → Ru ≤ -Lu) →
      crossCond (t + x) rL (-Lu))

/-- Full reflection-symmetric inductive invariant for `knownNClosedAlg`. -/
public structure GoldInv (t x : ℝ) (S U : Finset (ℝ × ℝ)) : Prop where
  h0 : (0, 0) ∈ S
  hsub : U ⊆ S
  ht0 : 0 ≤ t
  hx_t : |x| ≤ t
  hx_bounds : pairsLeft S ⟨(0, 0), h0⟩ ≤ x ∧ x ≤ pairsRight S ⟨(0, 0), h0⟩
  hrel_bounds : ∀ q ∈ S, 0 ≤ q.2 ∧ q.2 ≤ t
  hhistL : (∀ q ∈ U, pairsLeft S ⟨(0, 0), h0⟩ < q.1) →
    2 * (-pairsLeft S ⟨(0, 0), h0⟩) ≤ t - x
  hhistR : (∀ q ∈ U, q.1 < pairsRight S ⟨(0, 0), h0⟩) →
    2 * pairsRight S ⟨(0, 0), h0⟩ ≤ t + x
  hsafe : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
    t + finishDist x (min (unservLeft U) a) (max (unservRight U) b) ≤
      cRatio * reqPairBound (insert (a, t) (insert (b, t) S)) (Finset.insert_nonempty _ _)
  hsideL : x ≤ 0 → GoldSide t x S U ⟨(0, 0), h0⟩
  hsideR : 0 ≤ x → GoldSide t (-x) (negPairs S) (negPairs U) (negPairs_nonempty ⟨(0, 0), h0⟩)

public theorem GoldInv_neg {t x : ℝ} {S U : Finset (ℝ × ℝ)} (H : GoldInv t x S U) :
    GoldInv t (-x) (negPairs S) (negPairs U) := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  have h0' : (0, 0) ∈ negPairs S := origin_mem_negPairs H.h0
  refine ⟨h0', negPairs_subset H.hsub, H.ht0, by simpa [abs_neg] using H.hx_t, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [pairsLeft_negPairs (hS := hS), pairsRight_negPairs (hS := hS)]
    exact ⟨by linarith [H.hx_bounds.2], by linarith [H.hx_bounds.1]⟩
  · intro q hq
    rcases mem_negPairs.mp hq with ⟨p, hp, rfl⟩
    exact H.hrel_bounds p hp
  · intro hall
    rw [pairsLeft_negPairs (hS := hS), neg_neg]
    have hR : ∀ q ∈ U, q.1 < pairsRight S hS := fun q hq => by
      have := hall (negPair q) (mem_negPairs.mpr ⟨q, hq, rfl⟩)
      rw [pairsLeft_negPairs (hS := hS), negPair_fst] at this; linarith
    linarith [H.hhistR hR]
  · intro hall
    rw [pairsRight_negPairs (hS := hS)]
    have hL : ∀ q ∈ U, pairsLeft S hS < q.1 := fun q hq => by
      have := hall (negPair q) (mem_negPairs.mpr ⟨q, hq, rfl⟩)
      rw [pairsRight_negPairs (hS := hS), negPair_fst] at this; linarith
    linarith [H.hhistL hL]
  · intro a b ha hb
    have hfin := H.hsafe (-b) (-a) (by linarith) (by linarith)
    rw [unservLeft_negPairs, unservRight_negPairs]
    have hmin : min (-unservRight U) a = -max (unservRight U) (-a) := by
      rcases le_total (unservRight U) (-a) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]; ring
      · rw [max_eq_left h, min_eq_left (by linarith)]
    have hmax : max (-unservLeft U) b = -min (unservLeft U) (-b) := by
      rcases le_total (unservLeft U) (-b) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rw [hmin, hmax, finishDist_neg]
    have hB : reqPairBound (insert (a, t) (insert (b, t) (negPairs S)))
          (Finset.insert_nonempty _ _) =
        reqPairBound (insert (-b, t) (insert (-a, t) S)) (Finset.insert_nonempty _ _) := by
      have hset : insert (a, t) (insert (b, t) (negPairs S)) =
          negPairs (insert (-b, t) (insert (-a, t) S)) := by
        rw [negPairs_insert, negPairs_insert, Finset.insert_comm]
        simp [negPair_mk]
      rw [← reqPairBound_negPairs (S := insert (-b, t) (insert (-a, t) S))
        (hS := Finset.insert_nonempty _ _)]
      congr 1
    rw [hB]
    exact hfin
  · intro hx
    exact H.hsideR (by linarith)
  · intro hx
    have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
    have hU_inv : negPairs (negPairs U) = U := negPairs_invol U
    have hL := H.hsideL (by linarith)
    simpa only [neg_neg, hS_inv, hU_inv] using hL

/-! ### Elementary Helpers -/

public theorem farCond_mono_Bt {s r R B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (h : farCond s r R B₁) :
    farCond s r R B₂ := by
  rw [farCond_iff, cRatio_eq] at *
  rcases h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (by linarith)

public theorem okRGold_mono {t x Lu rL₁ rL₂ B₁ B₂ : ℝ} (hr : rL₁ ≤ rL₂) (hB : B₁ ≤ B₂)
    (h : okRGold t x Lu rL₁ B₁) : okRGold t x Lu rL₂ B₂ := by
  rw [okRGold_iff, cRatio_eq] at *
  rcases h with h1 | ⟨h2, h3⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, h3⟩

public theorem okRGold'_moveLeft_neg {t x Lu rL Ru Bt δ : ℝ} (hδ : 0 ≤ δ)
    (hnok : ¬ okRGold' t x Lu rL Ru Bt) :
    ¬ okRGold' (t + δ) (x - δ) Lu rL Ru Bt := by
  intro h; apply hnok
  rw [okRGold'_iff, okRGold_iff, cRatio_eq] at *
  refine ⟨by linarith, ?_⟩
  rcases h.2 with h1 | ⟨h2, h3⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

public theorem finishDist_eq_left_of_le_zero {x L R : ℝ} (hx : x ≤ 0) (hL : L ≤ 0) (hR : 0 ≤ R) :
    finishDist x L R = |x - L| + (R - L) + R := by
  rw [finishDist_eq]
  apply min_eq_left
  have h1 : |x - R| = R - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [h1]
  rcases le_total L x with hLx | hxL
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

public theorem goldSide_farCross_zero {t x : ℝ} {S U : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    (hs : GoldSide t x S U hS) (hfar : -pairsLeft S hS < unservRight U) :
    farCond (t - x) (relAtRight U (unservRight U)) (unservRight U) (reqPairBound S hS) ∧
      crossCond (t - x) (relAtRight U (unservRight U)) (unservRight U) := by
  have h := hs.2.1 hfar
  split_ifs at h with hg
  · simpa using h 0 le_rfl (by linarith [hg.1])
  · exact h

public theorem goldInv_fin_le {t x : ℝ} {S U : Finset (ℝ × ℝ)} (H : GoldInv t x S U) :
    t + finishDist x (unservLeft U) (unservRight U) ≤
      cRatio * max (reqPairBound S ⟨(0, 0), H.h0⟩) t := by
  have h := H.hsafe 0 0 le_rfl le_rfl
  rw [min_eq_left (unservLeft_nonpos U), max_eq_left (unservRight_nonneg U)] at h
  have hB : reqPairBound (insert ((0 : ℝ), t) (insert ((0 : ℝ), t) S))
      (Finset.insert_nonempty _ _) = max (reqPairBound S ⟨(0, 0), H.h0⟩) t := by
    rw [← reqPairBound_insert_zero (hS := ⟨(0, 0), H.h0⟩) H.h0]
    congr 1; exact Finset.insert_idem _ _
  rw [hB] at h
  exact h

public theorem goldInv_fin_le_Bt {t x : ℝ} {S U : Finset (ℝ × ℝ)} (H : GoldInv t x S U)
    (htB : t ≤ reqPairBound S ⟨(0, 0), H.h0⟩) :
    t + finishDist x (unservLeft U) (unservRight U) ≤
      cRatio * reqPairBound S ⟨(0, 0), H.h0⟩ := by
  have h := goldInv_fin_le H
  rwa [max_eq_left htB] at h

/-- Filtered unserved set after moving across the closed interval `[lo, hi]`. -/
@[expose] public noncomputable def filterOutInterval (U : Finset (ℝ × ℝ)) (lo hi : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact U.filter fun q => ¬ (lo ≤ q.1 ∧ q.1 ≤ hi)

public theorem mem_filterOutInterval (U : Finset (ℝ × ℝ)) (lo hi : ℝ) (q : ℝ × ℝ) :
    q ∈ filterOutInterval U lo hi ↔ q ∈ U ∧ ¬ (lo ≤ q.1 ∧ q.1 ≤ hi) := by
  classical
  unfold filterOutInterval
  exact Finset.mem_filter

public theorem filterOutInterval_subset (U : Finset (ℝ × ℝ)) (lo hi : ℝ) :
    filterOutInterval U lo hi ⊆ U := by
  classical
  unfold filterOutInterval
  exact Finset.filter_subset _ _

public theorem filterOutInterval_negPairs (U : Finset (ℝ × ℝ)) (lo hi : ℝ) :
    filterOutInterval (negPairs U) (-hi) (-lo) = negPairs (filterOutInterval U lo hi) := by
  classical
  ext q
  simp only [mem_filterOutInterval, mem_negPairs]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    refine ⟨a, ⟨ha, fun ⟨h1, h2⟩ => hnot ⟨?_, ?_⟩⟩, rfl⟩ <;> rw [negPair_fst] <;> linarith
  · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, fun ⟨h1, h2⟩ => hnot ⟨?_, ?_⟩⟩ <;> rw [negPair_fst] at h1 h2 <;> linarith

public theorem unservRight_filterOutInterval_nonpos {U : Finset (ℝ × ℝ)} {lo hi : ℝ}
    (hhi : hi ≤ 0) :
    unservRight (filterOutInterval U lo hi) = unservRight U ∧
      (0 < unservRight U →
        relAtRight (filterOutInterval U lo hi) (unservRight U) = relAtRight U (unservRight U)) := by
  classical
  have hge : ∀ q ∈ U, 0 < q.1 → q ∈ filterOutInterval U lo hi := fun q hq hpos =>
    (mem_filterOutInterval U lo hi q).mpr ⟨hq, fun ⟨_, h2⟩ => by linarith⟩
  have hRu : unservRight (filterOutInterval U lo hi) = unservRight U := by
    refine le_antisymm ?_ ?_
    · exact unservRight_le_of_forall (unservRight_nonneg U) fun q hq =>
        le_unservRight (filterOutInterval_subset U lo hi hq)
    · rcases eq_or_lt_of_le (unservRight_nonneg U) with h0 | hpos
      · rw [← h0]; exact unservRight_nonneg _
      · exact le_unservRight (hge _ (exists_unservRight_rel hpos) hpos)
  refine ⟨hRu, fun hpos => relAtRight_congr fun q hle => ?_⟩
  rw [mem_filterOutInterval]
  exact ⟨fun h => h.1, fun hq => ⟨hq, fun ⟨_, h2⟩ => by linarith⟩⟩

/-! ### Base Case: Initial State `(0, 0, {(0, 0)}, ∅)` -/

public theorem GoldInv_init : GoldInv 0 0 {(0, 0)} ∅ := by
  classical
  have h0 : (0, (0 : ℝ)) ∈ ({(0, (0 : ℝ))} : Finset (ℝ × ℝ)) := Finset.mem_singleton_self _
  have hS : ({(0, (0 : ℝ))} : Finset (ℝ × ℝ)).Nonempty := ⟨(0, 0), h0⟩
  have hL : pairsLeft {(0, (0 : ℝ))} hS = 0 := pairsLeft_singleton (0, 0)
  have hR : pairsRight {(0, (0 : ℝ))} hS = 0 := pairsRight_singleton (0, 0)
  have hLu : unservLeft ∅ = 0 := unservLeft_empty
  have hRu : unservRight ∅ = 0 := unservRight_empty
  refine ⟨h0, Finset.empty_subset _, le_rfl, by simp, ⟨by rw [hL], by rw [hR]⟩,
    fun q hq => by simp [Finset.mem_singleton.mp hq],
    fun _ => by rw [hL]; norm_num, fun _ => by rw [hR]; norm_num, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hLu, hRu, min_eq_right ha, max_eq_right hb]
    set T : Finset (ℝ × ℝ) := insert (a, (0 : ℝ)) (insert (b, (0 : ℝ)) {(0, (0 : ℝ))})
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have hB : 2 * (b - a) ≤ reqPairBound T hT := by
      have ha_le : pairsLeft T hT ≤ a :=
        pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
      have hb_ge : b ≤ pairsRight T hT :=
        le_pairsRight (S := T) (hS := hT) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      linarith [two_span_le_reqPairBound (hS := hT)]
    rw [finishDist_eq, cRatio_eq]
    have h1 : |0 - a| = -a := by rw [zero_sub, abs_neg, abs_of_nonpos ha]
    rw [h1]
    have hmin := min_le_left (-a + (b - a) + b) (|0 - b| + (b - a) - a)
    change 0 + min (-a + (b - a) + b) (|0 - b| + (b - a) - a) ≤ 131 / 80 * reqPairBound T hT
    linarith
  · intro _
    refine ⟨fun h => by rw [hRu] at h; linarith, fun h => by rw [hL, hRu] at h; linarith,
      fun h => by rw [hLu] at h; linarith⟩
  · intro _
    have hnegS : negPairs {(0, (0 : ℝ))} = {(0, (0 : ℝ))} := by
      ext q; rw [mem_negPairs]; simp [negPair_mk, eq_comm]
    have hnegU : negPairs ∅ = ∅ := by
      ext q; rw [mem_negPairs]; simp
    simp only [neg_zero, hnegS, hnegU]
    refine ⟨fun h => by rw [hRu] at h; linarith, fun h => by rw [hL, hRu] at h; linarith,
      fun h => by rw [hLu] at h; linarith⟩

/-! ### Arrival Preservation: `GoldInv_arrival` -/

private theorem goldSide_arrival {t x : ℝ} {S U S' U' : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U)
    (hsubS : S ⊆ S') (hsubU : U ⊆ U') (hU'S' : U' ⊆ S')
    (hnewS : ∀ q ∈ S', q ∈ S ∨ q.2 = t)
    (hnewS_U : ∀ q ∈ S', q ∉ S → q.1 ≠ x → q ∈ U')
    (hnewU : ∀ q ∈ U', q ∈ U ∨ (q.2 = t ∧ q.1 ≠ x))
    (hsafe' : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      t + finishDist x (min (unservLeft U') a) (max (unservRight U') b) ≤
        cRatio * reqPairBound (insert (a, t) (insert (b, t) S')) (Finset.insert_nonempty _ _))
    (hex : ∃ p : ℝ, (p, t) ∈ S')
    (hx : x ≤ 0) :
    GoldSide t x S' U' ⟨(0, 0), hsubS H.h0⟩ := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  have hS' : S'.Nonempty := ⟨(0, 0), hsubS H.h0⟩
  have hBt_mono : reqPairBound S hS ≤ reqPairBound S' hS' := reqPairBound_mono hsubS
  have ht_le_B' : t ≤ reqPairBound S' hS' := by
    rcases hex with ⟨p, hp⟩
    linarith [single_le_reqPairBound (hS := hS') hp, abs_nonneg p]
  have hLa_mono : -pairsLeft S hS ≤ -pairsLeft S' hS' := by
    have : pairsLeft S' hS' ≤ pairsLeft S hS :=
      Finset.le_inf' hS Prod.fst fun q hq => pairsLeft_le (hS := hS') (hsubS hq)
    linarith
  have hLu_mono : unservLeft U' ≤ unservLeft U :=
    le_unservLeft_of_forall (unservLeft_nonpos U') fun q hq => unservLeft_le (hsubU hq)
  have hRu_mono : unservRight U ≤ unservRight U' :=
    unservRight_le_of_forall (unservRight_nonneg U') fun q hq => le_unservRight (hsubU hq)
  have hrelS' : ∀ q ∈ S', 0 ≤ q.2 ∧ q.2 ≤ t := fun q hq => by
    rcases hnewS q hq with h | h
    · exact H.hrel_bounds q h
    · exact ⟨by linarith [H.ht0], by linarith⟩
  have hfin_B' : t + finishDist x (unservLeft U') (unservRight U') ≤
      cRatio * reqPairBound S' hS' := by
    have hs := hsafe' 0 0 le_rfl le_rfl
    rw [min_eq_left (unservLeft_nonpos U'), max_eq_left (unservRight_nonneg U')] at hs
    have hB : reqPairBound (insert ((0 : ℝ), t) (insert ((0 : ℝ), t) S'))
        (Finset.insert_nonempty _ _) = max (reqPairBound S' hS') t := by
      rw [← reqPairBound_insert_zero (hS := hS') (hsubS H.h0)]
      congr 1; exact Finset.insert_idem _ _
    rw [hB, max_eq_left ht_le_B'] at hs
    exact hs
  have hrL_le_t : unservLeft U' < 0 → relAtLeft U' (unservLeft U') ≤ t := fun hneg =>
    (hrelS' _ (hU'S' (exists_unservLeft_rel hneg))).2
  have hrR_le_t : 0 < unservRight U' → relAtRight U' (unservRight U') ≤ t := fun hpos =>
    (hrelS' _ (hU'S' (exists_unservRight_rel hpos))).2
  have hLu_old : unservLeft U' < 0 → relAtLeft U' (unservLeft U') < t →
      unservLeft U' = unservLeft U ∧ relAtLeft U' (unservLeft U') = relAtLeft U (unservLeft U) ∧
        pairsLeft S' hS' = pairsLeft S hS := by
    intro hneg hlt
    have hmem' := exists_unservLeft_rel hneg
    have hmemU : (unservLeft U', relAtLeft U' (unservLeft U')) ∈ U := by
      rcases hnewU _ hmem' with h | ⟨heq, _⟩
      · exact h
      · linarith
    have hLu_eq : unservLeft U' = unservLeft U := le_antisymm hLu_mono (unservLeft_le hmemU)
    have hrL_eq : relAtLeft U' (unservLeft U') = relAtLeft U (unservLeft U) := by
      refine le_antisymm ?_ ?_
      · rw [← hLu_eq]; exact le_relAtLeft hmemU le_rfl
      · rw [← hLu_eq]
        have hmem0 := exists_unservLeft_rel (U := U) (by linarith)
        rw [← hLu_eq] at hmem0
        exact le_relAtLeft (hsubU hmem0) le_rfl
    have hLa_eq : pairsLeft S' hS' = pairsLeft S hS := by
      refine le_antisymm (Finset.le_inf' hS Prod.fst fun q hq => pairsLeft_le (hsubS hq)) ?_
      refine Finset.le_inf' hS' Prod.fst fun q hq => ?_
      by_cases hqS : q ∈ S
      · exact pairsLeft_le hqS
      · by_contra hlt2; push Not at hlt2
        have hqne : q.1 ≠ x := by linarith [H.hx_bounds.1]
        have hqU' : q ∈ U' := hnewS_U q hq hqS hqne
        have hqle := unservLeft_le hqU'
        have := pairsLeft_le_unservLeft (hS := hS) H.h0 H.hsub
        linarith
    exact ⟨hLu_eq, hrL_eq, hLa_eq⟩
  have hRu_old : 0 < unservRight U' → relAtRight U' (unservRight U') < t →
      unservRight U' = unservRight U ∧
        relAtRight U' (unservRight U') = relAtRight U (unservRight U) := by
    intro hpos hlt
    have hmem' := exists_unservRight_rel hpos
    have hmemU : (unservRight U', relAtRight U' (unservRight U')) ∈ U := by
      rcases hnewU _ hmem' with h | ⟨heq, _⟩
      · exact h
      · linarith
    have hRu_eq : unservRight U' = unservRight U := le_antisymm (le_unservRight hmemU) hRu_mono
    refine ⟨hRu_eq, le_antisymm ?_ ?_⟩
    · rw [← hRu_eq]; exact le_relAtRight hmemU le_rfl
    · rw [← hRu_eq]
      have hmem0 := exists_unservRight_rel (U := U) (by linarith)
      rw [← hRu_eq] at hmem0
      exact le_relAtRight (hsubU hmem0) le_rfl
  -- Monotonicity of `okRGold'` when `Lu` is unchanged (`relAtLeft U' (unservLeft U') < t`)!
  have hokR_mono : unservLeft U' < x → relAtLeft U' (unservLeft U') < t →
      -pairsLeft S hS < unservRight U →
      okRGold' t x (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U) (reqPairBound S hS) →
      -pairsLeft S' hS' < unservRight U' ∧
        okRGold' t x (unservLeft U') (relAtLeft U' (unservLeft U')) (unservRight U')
          (reqPairBound S' hS') := by
    intro hLux hlt hfar hok
    rcases hLu_old (by linarith) hlt with ⟨hLu_eq, hrL_eq, hLa_eq⟩
    refine ⟨by linarith, ?_⟩
    have hgold' : okRGold t x (unservLeft U') (relAtLeft U' (unservLeft U'))
        (reqPairBound S' hS') := by
      rw [hrL_eq, hLu_eq]
      exact okRGold_mono le_rfl hBt_mono hok.2
    refine ⟨?_, hgold'⟩
    rcases eq_or_lt_of_le hRu_mono with hRu_eq | hRu_lt
    · rw [hLu_eq, ← hRu_eq]
      have := hok.1; rw [cRatio_eq] at *; linarith
    · have hRu_pos : 0 < unservRight U' := lt_of_le_of_lt (unservRight_nonneg U) hRu_lt
      have hRu_t : relAtRight U' (unservRight U') = t := by
        by_contra hne
        have hltR : relAtRight U' (unservRight U') < t :=
          lt_of_le_of_ne (hrR_le_t hRu_pos) hne
        linarith [(hRu_old hRu_pos hltR).1]
      have hmemL := hU'S' (exists_unservLeft_rel (by linarith))
      have hmemR := hU'S' (exists_unservRight_rel hRu_pos)
      have hsp : 2 * (unservRight U' - unservLeft U') ≤ reqPairBound S' hS' := by
        linarith [two_span_le_reqPairBound (S := S') (hS := hS'),
          pairsLeft_le (hS := hS') hmemL, le_pairsRight (hS := hS') hmemR]
      have hpc : min (relAtLeft U' (unservLeft U') + (unservRight U' - unservLeft U') +
            unservRight U')
          (t + (unservRight U' - unservLeft U') + (-unservLeft U')) ≤ reqPairBound S' hS' := by
        have h1 := pairCost_le_reqPairBound (hS := hS') hmemL hmemR
        rw [pairCost_eq, hRu_t] at h1
        have ha1 : |unservLeft U' - unservRight U'| = unservRight U' - unservLeft U' := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have ha2 : |unservRight U'| = unservRight U' := abs_of_nonneg (le_of_lt hRu_pos)
        have ha3 : |unservLeft U'| = -unservLeft U' := abs_of_nonpos (by linarith)
        rwa [ha1, ha2, ha3] at h1
      exact okRGold_universal le_rfl hsp hpc hgold'
  -- Prove `sameL` first (since `farCrossL` Case A uses it!).
  have hsame' : unservLeft U' < x →
      (x < 0 → ¬ (-pairsLeft S' hS' < unservRight U' ∧
        okRGold' t x (unservLeft U') (relAtLeft U' (unservLeft U')) (unservRight U')
          (reqPairBound S' hS'))) →
      (x = 0 → unservRight U' ≤ -unservLeft U') →
      crossCond (t + x) (relAtLeft U' (unservLeft U')) (-unservLeft U') := by
    intro hLux hgoL hx0
    have hLu_neg : unservLeft U' < 0 := by linarith
    rcases eq_or_lt_of_le (hrL_le_t hLu_neg) with hrL_eq_t | hrL_lt_t
    · rw [hrL_eq_t, crossCond_iff]; right; linarith [H.ht0]
    · rcases hLu_old hLu_neg hrL_lt_t with ⟨hLu_eq, hrL_eq, hLa_eq⟩
      rw [hrL_eq, hLu_eq]
      refine (H.hsideL hx).2.2 (by linarith) ?_ ?_
      · intro hxn hbad
        exact hgoL hxn (hokR_mono hLux hrL_lt_t hbad.1 hbad.2)
      · intro hxz; linarith [hx0 hxz]
  -- Now assemble all 3 parts of `GoldSide`.
  refine ⟨?_, ?_, hsame'⟩
  · -- Part 1: `holdL`
    intro hRu_pos hRu_le hcond
    rcases eq_or_lt_of_le (by linarith [H.hx_bounds.1] : -x ≤ -pairsLeft S' hS') with hxeq | hxgt
    · left
      have htx : -x ≤ t := by linarith [(abs_le.mp H.hx_t).1]
      linarith
    · have hLa_eq : pairsLeft S' hS' = pairsLeft S hS := by
        refine le_antisymm (Finset.le_inf' hS Prod.fst fun q hq => pairsLeft_le (hsubS hq)) ?_
        rcases Finset.exists_mem_eq_inf' hS' Prod.fst with ⟨q₀, hq₀, hEq₀⟩
        have hEq₀' : pairsLeft S' hS' = q₀.1 := hEq₀
        rw [hEq₀']
        by_cases hq₀S : q₀ ∈ S
        · exact pairsLeft_le (hS := hS) hq₀S
        · exfalso
          have hqne : q₀.1 ≠ x := by linarith
          have hqle := unservLeft_le (hnewS_U q₀ hq₀ hq₀S hqne)
          rcases hcond with h1 | ⟨_, h2⟩ <;> linarith
      have hhist_old : 2 * (-pairsLeft S hS) ≤ t - x := by
        apply H.hhistL
        intro q hq
        have hqU' : q ∈ U' := hsubU hq
        have hqle := unservLeft_le hqU'
        have hp_le := pairsLeft_le (hS := hS) (H.hsub hq)
        rcases eq_or_lt_of_le hp_le with heq | hlt
        · exfalso
          rcases hcond with h1 | ⟨_, h2⟩ <;> linarith
        · exact hlt
      rcases eq_or_lt_of_le (hrR_le_t hRu_pos) with hrR_eq_t | hrR_lt_t
      · right; rw [hrR_eq_t]; linarith
      · rcases hRu_old hRu_pos hrR_lt_t with ⟨hRu_eq, hrR_eq⟩
        rw [hrR_eq, hRu_eq]
        refine (H.hsideL hx).1 (by linarith) (by linarith) ?_
        rcases hcond with h1 | ⟨hxn, h2⟩
        · exact Or.inl (h1.trans hLu_mono)
        · exact Or.inr ⟨hxn, by linarith⟩
  · -- Part 2: `farCrossL`
    intro hfar'
    have hRu_pos : 0 < unservRight U' := by linarith [pairsLeft_nonpos (hS := hS') (hsubS H.h0)]
    have hmemR := hU'S' (exists_unservRight_rel hRu_pos)
    have hrR_nonneg : 0 ≤ relAtRight U' (unservRight U') := (hrelS' _ hmemR).1
    rcases eq_or_lt_of_le (hrR_le_t hRu_pos) with hrR_eq_t | hrR_lt_t
    · -- Case A: `rR' = t`!
      split_ifs with hgoL
      · rcases hgoL with ⟨hLux, hxn, hnok⟩
        intro d hd0 hd
        have hLu_neg : unservLeft U' < 0 := by linarith
        have hmemL := hU'S' (exists_unservLeft_rel hLu_neg)
        have hLu_a_le_Ru : -unservLeft U' ≤ unservRight U' := by
          linarith [pairsLeft_le_unservLeft (hS := hS') (hsubS H.h0) hU'S']
        have hfinL : t - (-x) + 2 * (-unservLeft U') + 2 * unservRight U' ≤
            cRatio * reqPairBound S' hS' := by
          rw [finishDist_eq_left_of_le_zero hx (unservLeft_nonpos U') (unservRight_nonneg U')]
            at hfin_B'
          rw [abs_of_nonneg (by linarith)] at hfin_B'
          linarith
        have hspan : 2 * (unservRight U' + (-unservLeft U')) ≤ reqPairBound S' hS' := by
          linarith [two_span_le_reqPairBound (S := S') (hS := hS'),
            pairsLeft_le (hS := hS') hmemL, le_pairsRight (hS := hS') hmemR]
        have hpair : min (relAtLeft U' (unservLeft U') + (unservRight U' + (-unservLeft U')) +
              unservRight U')
            (t + (unservRight U' + (-unservLeft U')) + (-unservLeft U')) ≤
              reqPairBound S' hS' := by
          have h1 := pairCost_le_reqPairBound (hS := hS') hmemL hmemR
          rw [pairCost_eq, hrR_eq_t] at h1
          have ha1 : |unservLeft U' - unservRight U'| = unservRight U' + (-unservLeft U') := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
          have ha2 : |unservRight U'| = unservRight U' := abs_of_nonneg (le_of_lt hRu_pos)
          have ha3 : |unservLeft U'| = -unservLeft U' := abs_of_nonpos (le_of_lt hLu_neg)
          rwa [ha1, ha2, ha3] at h1
        have hS_cond := hsame' hLux (fun _ h => hnok h.2) (fun h => by linarith)
        have hcl := rR_eq_t_farCross_closure (r := t) (p := -x) (Lu_a := -unservLeft U')
          (Ru := unservRight U') (Bt := reqPairBound S' hS') (rL := relAtLeft U' (unservLeft U'))
          (d := d) (by linarith) hd0 (by linarith) hLu_a_le_Ru H.ht0 (hrL_le_t hLu_neg)
          hfinL hspan hpair (by simpa [sub_neg_eq_add] using hS_cond)
          (by simpa [neg_neg] using hnok)
        have hs_eq : t + -x + 2 * d = t - x + 2 * d := by ring
        rw [hrR_eq_t]; rwa [hs_eq] at hcl
      · rw [hrR_eq_t]
        have hsp : 2 * (unservRight U' + (-x)) ≤ reqPairBound S' hS' := by
          linarith [two_span_le_reqPairBound (S := S') (hS := hS'),
            le_pairsRight (hS := hS') hmemR, H.hx_bounds.1, hLa_mono]
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · rw [cRatio_eq]; linarith
        · linarith [(abs_le.mp H.hx_t).1]
    · -- Case B: `rR' < t`, so `Ru' = Ru`, `rR' = rR`, and `La_old ≤ La' < Ru`!
      rcases hRu_old hRu_pos hrR_lt_t with ⟨hRu_eq, hrR_eq⟩
      have hfar_old : -pairsLeft S hS < unservRight U := by linarith
      have hfc_old := goldSide_farCross_zero (H.hsideL hx) hfar_old
      split_ifs with hgoL
      · rcases hgoL with ⟨hLux, hxn, hnok⟩
        have hLu_neg : unservLeft U' < 0 := by linarith
        rcases eq_or_lt_of_le (hrL_le_t hLu_neg) with hrL_eq_t | hrL_lt_t
        · -- Subcase B1: `rL' = t` → apply `rL_eq_t_farCross_closure`!
          intro d hd0 hd
          have hmemL := hU'S' (exists_unservLeft_rel hLu_neg)
          have hLu_le_La : -unservLeft U' ≤ -pairsLeft S' hS' := by
            linarith [pairsLeft_le_unservLeft (hS := hS') (hsubS H.h0) hU'S']
          have hfinL : t - (-x) + 2 * (-unservLeft U') + 2 * unservRight U' ≤
              cRatio * reqPairBound S' hS' := by
            rw [finishDist_eq_left_of_le_zero hx (unservLeft_nonpos U') (unservRight_nonneg U')]
              at hfin_B'
            rw [abs_of_nonneg (by linarith)] at hfin_B'
            linarith
          have hspan : 2 * (unservRight U' + (-pairsLeft S' hS')) ≤ reqPairBound S' hS' := by
            linarith [two_span_le_reqPairBound (S := S') (hS := hS'),
              le_pairsRight (hS := hS') hmemR]
          have hpair : min (t + (unservRight U' + (-unservLeft U')) + unservRight U')
              (relAtRight U' (unservRight U') + (unservRight U' + (-unservLeft U')) +
                (-unservLeft U')) ≤ reqPairBound S' hS' := by
            have h1 := pairCost_le_reqPairBound (hS := hS') hmemL hmemR
            rw [pairCost_eq, hrL_eq_t] at h1
            have ha1 : |unservLeft U' - unservRight U'| = unservRight U' + (-unservLeft U') := by
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
            have ha2 : |unservRight U'| = unservRight U' := abs_of_nonneg (le_of_lt hRu_pos)
            have ha3 : |unservLeft U'| = -unservLeft U' := abs_of_nonpos (le_of_lt hLu_neg)
            rwa [ha1, ha2, ha3] at h1
          have hFar0 : farCond (t + (-x)) (relAtRight U' (unservRight U')) (unservRight U')
              (reqPairBound S' hS') := by
            rw [hrR_eq, hRu_eq]
            have h1 := farCond_mono_Bt hBt_mono hfc_old.1
            have hs_eq : t - x = t + -x := by ring
            rwa [hs_eq] at h1
          have hCr0 : crossCond (t + (-x)) (relAtRight U' (unservRight U')) (unservRight U') := by
            rw [hrR_eq, hRu_eq]
            have hs_eq : t - x = t + -x := by ring
            have h2 := hfc_old.2; rwa [hs_eq] at h2
          have hcl := rL_eq_t_farCross_closure (t := t) (r := relAtRight U' (unservRight U'))
            (p := -x) (Lu_a := -unservLeft U') (La := -pairsLeft S' hS')
            (Ru := unservRight U') (Bt := reqPairBound S' hS') (d := d)
            (by linarith) hd0 (by linarith) hLu_le_La (le_of_lt hfar') hrR_nonneg
            hFar0 hCr0 hfinL hspan hpair (by rw [hrL_eq_t] at hnok; simpa [neg_neg] using hnok)
          have hs_eq : t + -x + 2 * d = t - x + 2 * d := by ring
          rwa [hs_eq] at hcl
        · -- Subcase B2: `rL' < t` → `Lu`, `rL`, `La` unchanged, old `goL` already held!
          rcases hLu_old hLu_neg hrL_lt_t with ⟨hLu_eq, hrL_eq, hLa_eq⟩
          have hnok_old : ¬ okRGold' t x (unservLeft U) (relAtLeft U (unservLeft U))
              (unservRight U) (reqPairBound S hS) := fun hok =>
            hnok (hokR_mono hLux hrL_lt_t hfar_old hok).2
          have hfold := (H.hsideL hx).2.1 hfar_old
          have hcond_old : unservLeft U < x ∧ x < 0 ∧
              ¬ okRGold' t x (unservLeft U) (relAtLeft U (unservLeft U))
                (unservRight U) (reqPairBound S hS) := ⟨by linarith, hxn, hnok_old⟩
          split_ifs at hfold with hg_old
          · intro d hd0 hd
            rw [hrR_eq, hRu_eq]
            have hstep := hfold d hd0 (by linarith)
            exact ⟨farCond_mono_Bt hBt_mono hstep.1, hstep.2⟩
          · exact absurd hcond_old hg_old
      · rw [hrR_eq, hRu_eq]
        exact ⟨farCond_mono_Bt hBt_mono hfc_old.1, hfc_old.2⟩

/-- Arrival of a nonempty batch at time `t` preserves `GoldInv`. -/
public theorem GoldInv_arrival {t x : ℝ} {S U S' U' : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U)
    (hsubS : S ⊆ S') (hsubU : U ⊆ U') (hU'S' : U' ⊆ S')
    (hnewS : ∀ q ∈ S', q ∈ S ∨ q.2 = t)
    (hnewS_U : ∀ q ∈ S', q ∉ S → q.1 ≠ x → q ∈ U')
    (hnewU : ∀ q ∈ U', q ∈ U ∨ (q.2 = t ∧ q.1 ≠ x))
    (hex : ∃ p : ℝ, (p, t) ∈ S') :
    GoldInv t x S' U' := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  have h0' : (0, 0) ∈ S' := hsubS H.h0
  have hS' : S'.Nonempty := ⟨(0, 0), h0'⟩
  have hsafe' : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      t + finishDist x (min (unservLeft U') a) (max (unservRight U') b) ≤
        cRatio * reqPairBound (insert (a, t) (insert (b, t) S')) (Finset.insert_nonempty _ _) := by
    intro a b ha hb
    set L' := min (unservLeft U') a
    set R' := max (unservRight U') b
    set a₀ : ℝ := if L' < unservLeft U then L' else 0
    set b₀ : ℝ := if unservRight U < R' then R' else 0
    have ha₀ : a₀ ≤ 0 := by
      dsimp only [a₀]; split_ifs with h
      · exact h.le.trans (unservLeft_nonpos U)
      · exact le_rfl
    have hb₀ : 0 ≤ b₀ := by
      dsimp only [b₀]; split_ifs with h
      · exact (unservRight_nonneg U).trans h.le
      · exact le_rfl
    have hL_eq : min (unservLeft U) a₀ = L' := by
      dsimp only [a₀]; split_ifs with h
      · exact min_eq_right (le_of_lt h)
      · push Not at h
        have hLu' : unservLeft U' ≤ unservLeft U := by
          refine Finset.le_inf' _ _ fun q hq => ?_
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact unservLeft_nonpos U'
          · exact unservLeft_le (hsubU hq)
        have hLe : L' ≤ unservLeft U := (min_le_left _ _).trans hLu'
        rw [min_eq_left (unservLeft_nonpos U)]
        exact le_antisymm h hLe
    have hR_eq : max (unservRight U) b₀ = R' := by
      dsimp only [b₀]; split_ifs with h
      · exact max_eq_right (le_of_lt h)
      · push Not at h
        have hRu' : unservRight U ≤ unservRight U' := by
          refine Finset.sup'_le _ _ fun q hq => ?_
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact unservRight_nonneg U'
          · exact le_unservRight (hsubU hq)
        have hRe : unservRight U ≤ R' := hRu'.trans (le_max_left _ _)
        rw [max_eq_left (unservRight_nonneg U)]
        exact le_antisymm hRe h
    have hs := H.hsafe a₀ b₀ ha₀ hb₀
    rw [hL_eq, hR_eq] at hs
    have hTsub : S ⊆ insert (a, t) (insert (b, t) S') :=
      hsubS.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have hB_le : reqPairBound (insert (a₀, t) (insert (b₀, t) S)) (Finset.insert_nonempty _ _) ≤
        reqPairBound (insert (a, t) (insert (b, t) S')) (Finset.insert_nonempty _ _) := by
      refine reqPairBound_insert_ab_le_batch H.h0 hTsub ha₀ hb₀
        ⟨a, Finset.mem_insert_self _ _⟩ ?_ ?_
      · intro hlt
        have hltL : L' < unservLeft U := by
          by_contra h; dsimp only [a₀] at hlt; simp only [h, ↓reduceIte] at hlt; linarith
        have ha₀_eq : a₀ = L' := by simp [a₀, hltL]
        rw [ha₀_eq]
        rcases le_total (unservLeft U') a with h | h
        · have hLeq : L' = unservLeft U' := min_eq_left h
          rw [hLeq]
          have hmem := exists_unservLeft_rel (lt_of_lt_of_le (by linarith) (unservLeft_nonpos U))
          rcases hnewU _ hmem with hmU | ⟨hqt, _⟩
          · exfalso; linarith [unservLeft_le hmU]
          · rw [← hqt]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hU'S' hmem))
        · have hLeq : L' = a := min_eq_right h
          rw [hLeq]; exact Finset.mem_insert_self _ _
      · intro hgt
        have hgtR : unservRight U < R' := by
          by_contra h; dsimp only [b₀] at hgt; simp only [h, ↓reduceIte] at hgt; linarith
        have hb₀_eq : b₀ = R' := by simp [b₀, hgtR]
        rw [hb₀_eq]
        rcases le_total (unservRight U') b with h | h
        · have hReq : R' = b := max_eq_right h
          rw [hReq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hReq : R' = unservRight U' := max_eq_left h
          rw [hReq]
          have hmem := exists_unservRight_rel (lt_of_le_of_lt (unservRight_nonneg U) (by linarith))
          rcases hnewU _ hmem with hmU | ⟨hqt, _⟩
          · exfalso; linarith [le_unservRight hmU]
          · rw [← hqt]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hU'S' hmem))
    have hc : 0 ≤ cRatio := by rw [cRatio_eq]; norm_num
    exact hs.trans (mul_le_mul_of_nonneg_left hB_le hc)
  refine ⟨h0', hU'S', H.ht0, H.hx_t, ?_, ?_, ?_, ?_, hsafe', ?_, ?_⟩
  · exact ⟨(Finset.le_inf' hS Prod.fst fun q hq => pairsLeft_le (hsubS hq)).trans H.hx_bounds.1,
      H.hx_bounds.2.trans (Finset.sup'_le hS Prod.fst fun q hq => le_pairsRight (hsubS hq))⟩
  · intro q hq
    rcases hnewS q hq with h | h
    · exact H.hrel_bounds q h
    · exact ⟨by linarith [H.ht0], by linarith⟩
  · intro hall
    have hLeq : pairsLeft S' hS' = pairsLeft S hS := by
      refine le_antisymm (Finset.le_inf' hS Prod.fst fun q hq => pairsLeft_le (hsubS hq)) ?_
      rcases Finset.exists_mem_eq_inf' hS' Prod.fst with ⟨q₀, hq₀, hEq₀⟩
      have hEq₀' : pairsLeft S' hS' = q₀.1 := hEq₀
      rw [hEq₀']
      by_cases hq₀S : q₀ ∈ S
      · exact pairsLeft_le (hS := hS) hq₀S
      · by_contra hlt; push Not at hlt
        have hqne : q₀.1 ≠ x := by linarith [H.hx_bounds.1]
        have := hall q₀ (hnewS_U q₀ hq₀ hq₀S hqne)
        linarith
    rw [hLeq]
    exact H.hhistL fun q hq => by rw [← hLeq]; exact hall q (hsubU hq)
  · intro hall
    have hReq : pairsRight S' hS' = pairsRight S hS := by
      refine le_antisymm ?_ (Finset.sup'_le hS Prod.fst fun q hq => le_pairsRight (hsubS hq))
      rcases Finset.exists_mem_eq_sup' hS' Prod.fst with ⟨q₀, hq₀, hEq₀⟩
      have hEq₀' : pairsRight S' hS' = q₀.1 := hEq₀
      rw [hEq₀']
      by_cases hq₀S : q₀ ∈ S
      · exact le_pairsRight (hS := hS) hq₀S
      · by_contra hgt; push Not at hgt
        have hqne : q₀.1 ≠ x := by linarith [H.hx_bounds.2]
        have := hall q₀ (hnewS_U q₀ hq₀ hq₀S hqne)
        linarith
    rw [hReq]
    exact H.hhistR fun q hq => by rw [← hReq]; exact hall q (hsubU hq)
  · exact goldSide_arrival H hsubS hsubU hU'S' hnewS hnewS_U hnewU hsafe' hex
  · intro hx
    have hHneg := GoldInv_neg H
    have hsafe_neg : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
        t + finishDist (-x) (min (unservLeft (negPairs U')) a)
            (max (unservRight (negPairs U')) b) ≤
          cRatio * reqPairBound (insert (a, t) (insert (b, t) (negPairs S')))
            (Finset.insert_nonempty _ _) := by
      intro a b ha hb
      have hfin := hsafe' (-b) (-a) (by linarith) (by linarith)
      rw [unservLeft_negPairs, unservRight_negPairs]
      have hmin : min (-unservRight U') a = -max (unservRight U') (-a) := by
        rcases le_total (unservRight U') (-a) with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]; ring
        · rw [max_eq_left h, min_eq_left (by linarith)]
      have hmax : max (-unservLeft U') b = -min (unservLeft U') (-b) := by
        rcases le_total (unservLeft U') (-b) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      rw [hmin, hmax, finishDist_neg]
      have hB : reqPairBound (insert (a, t) (insert (b, t) (negPairs S')))
            (Finset.insert_nonempty _ _) =
          reqPairBound (insert (-b, t) (insert (-a, t) S')) (Finset.insert_nonempty _ _) := by
        have hset : insert (a, t) (insert (b, t) (negPairs S')) =
            negPairs (insert (-b, t) (insert (-a, t) S')) := by
          rw [negPairs_insert, negPairs_insert, Finset.insert_comm]
          simp [negPair_mk]
        rw [← reqPairBound_negPairs (S := insert (-b, t) (insert (-a, t) S'))
          (hS := Finset.insert_nonempty _ _)]
        congr 1
      rw [hB]; exact hfin
    refine goldSide_arrival hHneg (negPairs_subset hsubS) (negPairs_subset hsubU)
      (negPairs_subset hU'S') ?_ ?_ ?_ hsafe_neg ?_ (by linarith)
    · intro q hq
      rcases mem_negPairs.mp hq with ⟨p, hp, rfl⟩
      rcases hnewS p hp with h | h
      · exact Or.inl (mem_negPairs.mpr ⟨p, h, rfl⟩)
      · exact Or.inr h
    · intro q hq hnot hqne
      rcases mem_negPairs.mp hq with ⟨p, hp, rfl⟩
      have hpnot : p ∉ S := fun h => hnot (mem_negPairs.mpr ⟨p, h, rfl⟩)
      have hpne : p.1 ≠ x := fun h => hqne (by rw [negPair_fst, h])
      exact mem_negPairs.mpr ⟨p, hnewS_U p hp hpnot hpne, rfl⟩
    · intro q hq
      rcases mem_negPairs.mp hq with ⟨p, hp, rfl⟩
      rcases hnewU p hp with h | ⟨h1, h2⟩
      · exact Or.inl (mem_negPairs.mpr ⟨p, h, rfl⟩)
      · exact Or.inr ⟨h1, fun h => h2 (by rw [negPair_fst] at h; linarith)⟩
    · rcases hex with ⟨p, hp⟩
      exact ⟨-p, mem_negPairs.mpr ⟨(p, t), hp, rfl⟩⟩

/-! ### Atomic Motion Segment 1: Return to `0` (`U` Empty of Nonzero Positions) -/

/-- When `x ≤ 0`, `x ≤ unservLeft U`, and `unservRight U = 0`, moving along `[(t - x, 0)]`
to any `t' ≥ t` preserves `GoldInv`. -/
public theorem GoldInv_return_zero {t t' x : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x ≤ 0) (hLu : x ≤ unservLeft U) (hRu : unservRight U = 0)
    (htt' : t ≤ t') :
    let x' := if t' ≤ t - x then x + (t' - t) else 0
    GoldInv t' x' S (filterOutInterval U x x') := by
  classical
  set x' := if t' ≤ t - x then x + (t' - t) else 0
  set U' := filterOutInterval U x x'
  have hx'0 : x' ≤ 0 := by dsimp only [x']; split_ifs <;> linarith
  have hxx' : x ≤ x' := by dsimp only [x']; split_ifs <;> linarith
  have hdx : x' - x ≤ t' - t := by dsimp only [x']; split_ifs <;> linarith
  have hU'sub : U' ⊆ U := filterOutInterval_subset U x x'
  have hLu'_ge : x' ≤ unservLeft U' := by
    refine le_unservLeft_of_forall hx'0 fun q hq => ?_
    rcases (mem_filterOutInterval U x x' q).mp hq with ⟨hqU, hnot⟩
    have hqge : x ≤ q.1 := hLu.trans (unservLeft_le hqU)
    by_contra hlt; push Not at hlt; exact hnot ⟨hqge, le_of_lt hlt⟩
  have hRu' : unservRight U' = 0 := le_antisymm (by
    rw [← hRu]; exact unservRight_le_of_forall (unservRight_nonneg U) fun q hq =>
      le_unservRight (hU'sub hq)) (unservRight_nonneg U')
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  have hLa_x' : -x' ≤ -pairsLeft S hS := by linarith [H.hx_bounds.1]
  have hx'_t' : |x'| ≤ t' := by
    rw [abs_of_nonpos hx'0]
    have := (abs_le.mp H.hx_t).1
    dsimp only [x']; split_ifs <;> linarith
  refine ⟨H.h0, hU'sub.trans H.hsub, by linarith [H.ht0], hx'_t',
    ⟨by linarith [H.hx_bounds.1], hx'0.trans (pairsRight_nonneg H.h0)⟩,
    fun q hq => ⟨(H.hrel_bounds q hq).1, (H.hrel_bounds q hq).2.trans htt'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rcases eq_or_lt_of_le H.hx_bounds.1 with hxeq | hxgt
    · have htx : -x ≤ t := by linarith [(abs_le.mp H.hx_t).1]
      linarith
    · have hLt : ∀ q ∈ U, pairsLeft S hS < q.1 := fun q hq => by linarith [unservLeft_le hq]
      linarith [H.hhistL hLt]
  · intro _
    by_cases hp0 : pairsRight S hS = 0
    · rw [hp0]; linarith [(abs_le.mp hx'_t').1]
    · have hRt : ∀ q ∈ U, q.1 < pairsRight S hS := fun q hq => by
        have hq0 : q.1 ≤ 0 := by linarith [le_unservRight hq]
        have := lt_of_le_of_ne (pairsRight_nonneg (hS := hS) H.h0) (Ne.symm hp0)
        linarith
      linarith [H.hhistR hRt]
  · intro a b ha hb
    rw [hRu', max_eq_right hb]
    set T := insert (a, t') (insert (b, t') S)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    set B2 := reqPairBound T hT
    set L' := -min (unservLeft U') a
    have hL'_eq : min (unservLeft U') a = -L' := by dsimp only [L']; ring
    rw [hL'_eq]
    have hB_sR : t' + b ≤ B2 := by
      have := single_le_reqPairBound (hS := hT)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rwa [abs_of_nonneg hb] at this
    have hB_spR : 2 * (b + (-x')) ≤ B2 := by
      have hL_le : pairsLeft T hT ≤ pairsLeft S hS :=
        Finset.le_inf' hS Prod.fst fun q hq =>
          pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
      have hb_le : b ≤ pairsRight T hT :=
        le_pairsRight (S := T) (hS := hT) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
    rcases le_or_gt L' (-x') with hLle | hLgt
    · have hfd : finishDist x' (-L') b = -x' + 2 * b := by
        rw [finishDist_eq_left_of_le_zero hx'0
          (by dsimp only [L']; linarith [min_le_right (unservLeft U') a]) hb,
          abs_of_nonpos (by linarith)]
        ring
      rw [hfd, cRatio_eq]; linarith
    · have ha_le : a ≤ unservLeft U' := by
        by_contra hlt; push Not at hlt
        rw [min_eq_left (le_of_lt hlt)] at hL'_eq; linarith
      have ha_eq : a = -L' := by
        dsimp only [L']; rw [min_eq_right ha_le]; ring
      have hB_spLR : 2 * (b + L') ≤ B2 := by
        have ha_ge : pairsLeft T hT ≤ -L' := by
          rw [← ha_eq]; exact pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
        have hb_le : b ≤ pairsRight T hT :=
          le_pairsRight (S := T) (hS := hT) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
      have hB_pair : min (t' + (b + L') + L') (t' + (b + L') + b) ≤ B2 := by
        have h1 := pairCost_le_reqPairBound (hS := hT)
          (Finset.mem_insert_self (a, t') _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self (b, t') _))
        rw [pairCost_eq, ha_eq] at h1
        have ha1 : |-L' - b| = b + L' := by
          rw [show -L' - b = -(b + L') by ring, abs_neg, abs_of_pos (by linarith)]
        have ha2 : |b| = b := abs_of_nonneg hb
        have ha3 : |-L'| = L' := by rw [abs_neg, abs_of_pos (by linarith)]
        rw [ha1, ha2, ha3, min_comm] at h1; exact h1
      have hres := both_new_safePair_arith (s := t') (p := -x') (L' := L') (R' := b) (B2 := B2)
        (by linarith) hb hB_sR hB_spR hB_spLR hB_pair
      simpa [neg_neg] using hres
  · intro _
    refine ⟨fun h => by rw [hRu'] at h; linarith,
      fun h => by exfalso; rw [hRu'] at h; linarith [pairsLeft_nonpos (hS := hS) H.h0],
      fun h => by linarith⟩
  · intro hx'ge
    have hx'eq : x' = 0 := le_antisymm hx'0 hx'ge
    have hLu0 : unservLeft (filterOutInterval U x 0) = 0 :=
      le_antisymm (unservLeft_nonpos _) (by simpa [U', hx'eq] using hLu'_ge)
    have hRu0 : unservRight (filterOutInterval U x 0) = 0 := by simpa [U', hx'eq] using hRu'
    rw [hx'eq, neg_zero]
    refine ⟨fun h => by rw [unservRight_negPairs, hLu0] at h; linarith,
      fun h => by
        exfalso; rw [unservRight_negPairs, hLu0] at h
        linarith [pairsLeft_nonpos (hS := negPairs_nonempty hS) (origin_mem_negPairs H.h0)],
      fun h => by rw [unservLeft_negPairs, hRu0] at h; linarith⟩

/-! ### Atomic Motion Segment 2: Move Left (`Lu < x ≤ 0`) -/

/-- Moving left from `(t, x)` (`Lu < x ≤ 0`) toward `Lu` by `δ ∈ [0, x - Lu]` preserves `GoldInv`
when either `x < 0` with `¬ (La < Ru ∧ okRGold')`, or `x = 0` with `Ru ≤ -Lu`. -/
public theorem GoldInv_move_left_seg {t x δ : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x ≤ 0) (hLux : unservLeft U < x)
    (hgoL : x < 0 → ¬ (-pairsLeft S ⟨(0, 0), H.h0⟩ < unservRight U ∧
      okRGold' t x (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U)
        (reqPairBound S ⟨(0, 0), H.h0⟩)))
    (hx0 : x = 0 → unservRight U ≤ -unservLeft U)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ x - unservLeft U) :
    GoldInv (t + δ) (x - δ) S (filterOutInterval U (x - δ) x) := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  set Lu := unservLeft U
  set Ru := unservRight U
  set rL := relAtLeft U Lu
  set rR := relAtRight U Ru
  set Bt := reqPairBound S hS
  set La := -pairsLeft S hS
  set x' := x - δ
  set t' := t + δ
  set U' := filterOutInterval U x' x
  have hU'sub : U' ⊆ U := filterOutInterval_subset U x' x
  have hx'0 : x' ≤ 0 := by linarith
  have hLu_le_x' : Lu ≤ x' := by linarith
  have hLa_ge_Lu : pairsLeft S hS ≤ Lu := pairsLeft_le_unservLeft H.h0 H.hsub
  have hx'_t' : |x'| ≤ t' := by
    rw [abs_of_nonpos hx'0]
    linarith [(abs_le.mp H.hx_t).1]
  have hRu_eq : unservRight U' = Ru := (unservRight_filterOutInterval_nonpos hx).1
  have hrR_eq : 0 < Ru → relAtRight U' Ru = rR := fun hpos =>
    relAtRight_congr fun q hle => by
      rw [mem_filterOutInterval]
      exact ⟨fun h => h.1, fun hq => ⟨hq, fun ⟨_, h2⟩ => by linarith⟩⟩
  have hLu'_ge : Lu ≤ unservLeft U' :=
    le_unservLeft_of_forall (unservLeft_nonpos U) fun q hq => unservLeft_le (hU'sub hq)
  -- Characterize `unservLeft U'` in the two cases `δ < x - Lu` vs `δ = x - Lu`!
  have hLu'_case : (x' = Lu → x' ≤ unservLeft U') ∧
      (Lu < x' → unservLeft U' = Lu ∧ relAtLeft U' Lu = rL) := by
    constructor
    · intro heq; linarith
    · intro hlt
      have hmemL := exists_unservLeft_rel (by linarith : Lu < 0)
      have hmemL' : (Lu, rL) ∈ U' :=
        (mem_filterOutInterval U x' x _).mpr ⟨hmemL, fun ⟨h1, _⟩ => by linarith⟩
      have hEq : unservLeft U' = Lu := le_antisymm (unservLeft_le hmemL') hLu'_ge
      refine ⟨hEq, relAtLeft_congr fun q hle => ?_⟩
      rw [mem_filterOutInterval]
      exact ⟨fun h => h.1, fun hq => ⟨hq, fun ⟨h1, _⟩ => by linarith⟩⟩
  refine ⟨H.h0, hU'sub.trans H.hsub, by linarith [H.ht0], hx'_t',
    ⟨by linarith, hx'0.trans (pairsRight_nonneg H.h0)⟩,
    fun q hq => ⟨(H.hrel_bounds q hq).1, by linarith [(H.hrel_bounds q hq).2]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `hhistL`
    intro hall
    rcases eq_or_lt_of_le hLa_ge_Lu with hLaEq | hLaLt
    · rcases eq_or_lt_of_le hLu_le_x' with hxeq | hxgt
      · have htx : -x' ≤ t' := by linarith [(abs_le.mp hx'_t').1]
        linarith
      · exfalso
        have hmemL := exists_unservLeft_rel (by linarith : Lu < 0)
        have hmemL' : (Lu, rL) ∈ U' :=
          (mem_filterOutInterval U x' x _).mpr ⟨hmemL, fun ⟨h1, _⟩ => by linarith⟩
        linarith [hall _ hmemL']
    · have hLold : ∀ q ∈ U, pairsLeft S hS < q.1 := fun q hq => by
        linarith [unservLeft_le hq]
      linarith [H.hhistL hLold]
  · -- `hhistR`
    intro hall
    rcases eq_or_lt_of_le (pairsRight_nonneg (hS := hS) H.h0) with hR0 | hRpos
    · change 2 * pairsRight S hS ≤ t' + x'
      rw [← hR0]; linarith [(abs_le.mp hx'_t').1]
    · have hRold : ∀ q ∈ U, q.1 < pairsRight S hS := fun q hq => by
        by_contra hge; push Not at hge
        have hqU' : q ∈ U' := (mem_filterOutInterval U x' x q).mpr ⟨hq, fun ⟨_, h2⟩ => by linarith⟩
        linarith [hall q hqU']
      have := H.hhistR hRold
      linarith
  · -- `hsafe`: 3-line monotonicity!
    intro a b ha hb
    have hL_le : min Lu a ≤ min (unservLeft U') a := min_le_min_right a hLu'_ge
    rw [hRu_eq]
    set L₁ := min Lu a
    set L₂ := min (unservLeft U') a
    set R' := max Ru b
    have hL₁_le_x' : L₁ ≤ x' := (min_le_left _ _).trans hLu_le_x'
    have hL₂_0 : L₂ ≤ 0 := (min_le_right _ _).trans ha
    have hR'_0 : 0 ≤ R' := (unservRight_nonneg U).trans (le_max_left _ _)
    have hfin1 : t' + finishDist x' L₂ R' ≤ t + finishDist x L₁ R' := by
      rw [finishDist_eq_left_of_le_zero hx'0 hL₂_0 hR'_0,
        finishDist_eq_left_of_le_zero hx (by linarith) hR'_0]
      rw [abs_of_nonneg (by linarith : 0 ≤ x - L₁)]
      rcases le_total L₂ x' with hle | hle
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hs := H.hsafe a b ha hb
    have hB_mono := reqPairBound_insert_ab_mono_time (S := S) (a := a) (b := b)
      (by linarith : t ≤ t')
    have hc : 0 ≤ cRatio := by rw [cRatio_eq]; norm_num
    exact hfin1.trans (hs.trans (mul_le_mul_of_nonneg_left hB_mono hc))
  · -- `hsideL`
    intro _
    refine ⟨?_, ?_, ?_⟩
    · -- `holdL`
      intro hRu_pos hRu_le hcond
      rw [hRu_eq] at hRu_pos hRu_le ⊢
      rw [hrR_eq hRu_pos]
      rcases le_or_gt Ru (-Lu) with hRuLu | hLuRu
      · -- If `Lu < x'`, then `unservLeft U' = Lu`, contradicting `hcond`.
        rcases eq_or_lt_of_le hLu_le_x' with hxeq | hxgt
        · left
          have htx : -x' ≤ t' := by linarith [(abs_le.mp hx'_t').1]
          linarith
        · exfalso
          have hEq := (hLu'_case.2 hxgt).1
          rcases hcond with h1 | ⟨_, h2⟩ <;> linarith
      · -- `-Lu < Ru` forces `x < 0` (by `hx0`), so `holdL` already held at `(t, x)`.
        have hxn : x < 0 := lt_of_le_of_ne hx fun h => by linarith [hx0 h]
        have hhold_old := (H.hsideL hx).1 hRu_pos hRu_le (Or.inr ⟨hxn, hLuRu⟩)
        rcases hhold_old with h1 | h2
        · left; linarith
        · right; linarith
    · -- `farCrossL`
      intro hfar
      rw [hRu_eq] at hfar ⊢
      have hRu_pos : 0 < Ru := by linarith [pairsLeft_nonpos (hS := hS) H.h0]
      rw [hrR_eq hRu_pos]
      have hxn : x < 0 := lt_of_le_of_ne hx fun h => by
        linarith [hx0 h, pairsLeft_le_unservLeft (hS := hS) H.h0 H.hsub]
      have hnok : ¬ okRGold' t x Lu rL Ru Bt := fun h => hgoL hxn ⟨hfar, h⟩
      have hfold := (H.hsideL hx).2.1 hfar
      have hcond_old : Lu < x ∧ x < 0 ∧ ¬ okRGold' t x Lu rL Ru Bt := ⟨hLux, hxn, hnok⟩
      split_ifs at hfold with hg_old
      · split_ifs with hgoL'
        · intro d hd0 hd
          rcases eq_or_lt_of_le hLu_le_x' with hxeq | hxgt
          · exfalso; linarith [hLu'_case.1 hxeq.symm, hgoL'.1]
          · have hEq := (hLu'_case.2 hxgt).1
            have hstep := hfold (δ + d) (by linarith) (by linarith)
            have heq_s : t' - x' + 2 * d = t - x + 2 * (δ + d) := by dsimp only [t', x']; ring
            rw [heq_s]; exact hstep
        · have hstep := hfold δ hδ0 hδ
          have heq_s : t' - x' = t - x + 2 * δ := by dsimp only [t', x']; ring
          rw [heq_s]; exact hstep
      · exact absurd hcond_old hg_old
    · -- `sameL`
      intro hLu'x' hgoL' hx'z
      rcases eq_or_lt_of_le hLu_le_x' with hxeq | hxgt
      · exfalso; linarith [hLu'_case.1 hxeq.symm]
      · rcases hLu'_case.2 hxgt with ⟨hLu_eq, hrL_eq⟩
        rw [hLu_eq, hrL_eq]
        have hsum : t' + x' = t + x := by dsimp only [t', x']; ring
        rw [hsum]
        exact (H.hsideL hx).2.2 hLux hgoL hx0
  · -- `hsideR`: only active if `x' = 0` (i.e. `x = 0` and `δ = 0`, where `U' = U` except `0`!)
    intro hx'ge
    have hx'z : x' = 0 := le_antisymm hx'0 hx'ge
    have hxz : x = 0 := by linarith
    have hδz : δ = 0 := by linarith
    have ht'eq : t' = t := by dsimp only [t']; linarith
    rw [hx'z, ht'eq, neg_zero]
    have hRu0 : unservRight U' = Ru := hRu_eq
    have hLu0 : unservLeft U' = Lu := (hLu'_case.2 (by linarith)).1
    have hrL0 : relAtLeft U' Lu = rL := (hLu'_case.2 (by linarith)).2
    have hR_old : GoldSide t 0 (negPairs S) (negPairs U) (negPairs_nonempty hS) := by
      convert H.hsideR (by linarith) using 1
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2 h3
      rw [unservRight_negPairs, hLu0] at h1 h2 h3 ⊢
      rw [unservLeft_negPairs, hRu0] at h3
      rw [relAtRight_negPairs, hrL0]
      rcases h3 with h3a | ⟨h3b, _⟩
      · have := hR_old.1 (by rw [unservRight_negPairs]; exact h1)
          (by rw [unservRight_negPairs]; exact h2)
          (Or.inl (by rw [unservLeft_negPairs]; linarith))
        simpa [unservRight_negPairs, relAtRight_negPairs] using this
      · linarith
    · intro hfar
      rw [unservRight_negPairs, hLu0, pairsLeft_negPairs (hS := hS)] at hfar
      have hfar_old : -pairsLeft (negPairs S) (negPairs_nonempty hS) <
          unservRight (negPairs U) := by
        rw [pairsLeft_negPairs (hS := hS), unservRight_negPairs]; exact hfar
      have hfc := goldSide_farCross_zero hR_old hfar_old
      split_ifs with hg
      · linarith [hg.2.1]
      · rw [unservRight_negPairs, hLu0, relAtRight_negPairs, hrL0]
        simpa [unservRight_negPairs, relAtRight_negPairs] using hfc
    · intro h1 _ h3
      rw [unservLeft_negPairs, hRu0] at h1 h3 ⊢
      rw [unservRight_negPairs, hLu0] at h3
      have hRu_pos : 0 < Ru := by linarith
      rw [relAtLeft_negPairs, hrR_eq hRu_pos]
      have := hR_old.2.2 (by rw [unservLeft_negPairs]; linarith) (fun h => by linarith)
        (fun _ => by rw [unservRight_negPairs, unservLeft_negPairs]; linarith [h3 rfl])
      simpa [unservLeft_negPairs, relAtLeft_negPairs] using this

end

end Papers.arxiv_2206_00655
