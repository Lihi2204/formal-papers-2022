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

public import Papers.arxiv_2206_00655.OptTheory
public import Papers.arxiv_2206_00655.PlanRunner
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Offline Lower Bound and Causal Timed-Waypoint Executor

This module supplies the reusable foundation for the `(131/80)`-competitive known-`n` closed
online TSP algorithm in `KnownNClosedAlg.lean` and `KnownNClosed.lean`:
1. The elementary pairwise lower bound `reqPairBound` (`B_pair`) and its proof
   `reqPairBound_allPairs_le_closedOpt : B_pair(Q) ≤ closedOpt Q`.
2. Reflection symmetry (`negPairs`) for `(pos, rel)` sets, extremes, `relAtLeft`/`relAtRight`,
   `reqPairBound`, and `finishDist`.
3. A generic causal timed-waypoint executor `runTimedTraj` with `runTimedTraj_causal` and
   `runTimedWaypoints_induction`.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Elementary Pairwise Offline Lower Bound `reqPairBound` -/

/-- Pairwise closed-tour lower bound for two requests `(p₁, r₁)` and `(p₂, r₂)`. -/
@[expose] public noncomputable def pairCost (q₁ q₂ : ℝ × ℝ) : ℝ :=
  min (q₁.2 + |q₁.1 - q₂.1| + |q₂.1|) (q₂.2 + |q₁.1 - q₂.1| + |q₁.1|)

/-- Minimum position of a nonempty finite set of `(pos, rel)` request pairs. -/
@[expose] public noncomputable def pairsLeft (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS Prod.fst

/-- Maximum position of a nonempty finite set of `(pos, rel)` request pairs. -/
@[expose] public noncomputable def pairsRight (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  S.sup' hS Prod.fst

/-- Elementary closed-TSP lower bound `B_pair(S)` on a nonempty finite set `S` of `(pos, rel)`
pairs. -/
@[expose] public noncomputable def reqPairBound (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  max (2 * (pairsRight S hS - pairsLeft S hS))
    (max (S.sup' hS (fun q => q.2 + |q.1|))
      ((Finset.product S S).sup' (hS.product hS) (fun pq => pairCost pq.1 pq.2)))

/-- Optimal closed finish travel distance from `x` serving unserved extremes `L ≤ 0 ≤ R`
and returning to `0`. -/
@[expose] public noncomputable def finishDist (x L R : ℝ) : ℝ :=
  min (|x - L| + (R - L) + R) (|x - R| + (R - L) - L)

/-- Leftmost unserved position (`≤ 0`) of a finite set of unserved `(pos, rel)` pairs. -/
@[expose] public noncomputable def unservLeft (U : Finset (ℝ × ℝ)) : ℝ := by
  classical
  exact (insert (0, (0 : ℝ)) U).inf' (Finset.insert_nonempty _ _) Prod.fst

/-- Rightmost unserved position (`≥ 0`) of a finite set of unserved `(pos, rel)` pairs. -/
@[expose] public noncomputable def unservRight (U : Finset (ℝ × ℝ)) : ℝ := by
  classical
  exact (insert (0, (0 : ℝ)) U).sup' (Finset.insert_nonempty _ _) Prod.fst

/-- Latest release time among pairs in `U` at position `≤ p` (or `0` if none). -/
@[expose] public noncomputable def relAtLeft (U : Finset (ℝ × ℝ)) (p : ℝ) : ℝ := by
  classical
  let A := U.filter fun q => q.1 ≤ p
  exact if h : A.Nonempty then A.sup' h Prod.snd else 0

/-- Latest release time among pairs in `U` at position `≥ p` (or `0` if none). -/
@[expose] public noncomputable def relAtRight (U : Finset (ℝ × ℝ)) (p : ℝ) : ℝ := by
  classical
  let A := U.filter fun q => p ≤ q.1
  exact if h : A.Nonempty then A.sup' h Prod.snd else 0

public theorem pairsLeft_le {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} {q : ℝ × ℝ} (hq : q ∈ S) :
    pairsLeft S hS ≤ q.1 :=
  Finset.inf'_le Prod.fst hq

public theorem le_pairsRight {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} {q : ℝ × ℝ} (hq : q ∈ S) :
    q.1 ≤ pairsRight S hS :=
  Finset.le_sup' Prod.fst hq

public theorem pairsLeft_nonpos {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} (h0 : (0, 0) ∈ S) :
    pairsLeft S hS ≤ 0 :=
  pairsLeft_le h0

public theorem pairsRight_nonneg {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} (h0 : (0, 0) ∈ S) :
    0 ≤ pairsRight S hS :=
  le_pairsRight h0

public theorem unservLeft_nonpos (U : Finset (ℝ × ℝ)) : unservLeft U ≤ 0 := by
  classical
  unfold unservLeft
  exact Finset.inf'_le Prod.fst (Finset.mem_insert_self ((0 : ℝ), (0 : ℝ)) U)

public theorem unservRight_nonneg (U : Finset (ℝ × ℝ)) : 0 ≤ unservRight U := by
  classical
  unfold unservRight
  exact Finset.le_sup' Prod.fst (Finset.mem_insert_self ((0 : ℝ), (0 : ℝ)) U)

public theorem unservLeft_le {U : Finset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ U) :
    unservLeft U ≤ q.1 := by
  classical
  unfold unservLeft
  exact Finset.inf'_le Prod.fst (Finset.mem_insert_of_mem hq)

public theorem le_unservRight {U : Finset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ U) :
    q.1 ≤ unservRight U := by
  classical
  unfold unservRight
  exact Finset.le_sup' Prod.fst (Finset.mem_insert_of_mem hq)

public theorem pairsLeft_le_unservLeft {S U : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    (h0 : (0, 0) ∈ S) (hsub : U ⊆ S) : pairsLeft S hS ≤ unservLeft U := by
  classical
  unfold unservLeft
  refine Finset.le_inf' _ _ fun q hq => ?_
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact pairsLeft_nonpos h0
  · exact pairsLeft_le (hS := hS) (hsub hq)

public theorem unservRight_le_pairsRight {S U : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    (h0 : (0, 0) ∈ S) (hsub : U ⊆ S) : unservRight U ≤ pairsRight S hS := by
  classical
  unfold unservRight
  refine Finset.sup'_le _ _ fun q hq => ?_
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact pairsRight_nonneg h0
  · exact le_pairsRight (hS := hS) (hsub hq)

public theorem exists_unservLeft_rel {U : Finset (ℝ × ℝ)} (hneg : unservLeft U < 0) :
    (unservLeft U, relAtLeft U (unservLeft U)) ∈ U := by
  classical
  rcases Finset.exists_mem_eq_inf' (Finset.insert_nonempty ((0 : ℝ), (0 : ℝ)) U) Prod.fst with
    ⟨q₀, hq₀, hEq⟩
  have hEq' : unservLeft U = q₀.1 := by unfold unservLeft; exact hEq
  have hq₀U : q₀ ∈ U := by
    rcases Finset.mem_insert.mp hq₀ with rfl | h
    · linarith
    · exact h
  have hA : (U.filter fun q => q.1 ≤ unservLeft U).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨hq₀U, by linarith⟩⟩
  rcases Finset.exists_mem_eq_sup' hA Prod.snd with ⟨q₁, hq₁, hEq₁⟩
  rcases Finset.mem_filter.mp hq₁ with ⟨hq₁U, hq₁le⟩
  have hq₁eq : q₁.1 = unservLeft U := le_antisymm hq₁le (unservLeft_le hq₁U)
  have hrel : relAtLeft U (unservLeft U) = q₁.2 := by
    unfold relAtLeft; simp only [hA, ↓reduceDIte]; exact hEq₁
  rw [hrel]
  convert hq₁U
  exact hq₁eq.symm

public theorem exists_unservRight_rel {U : Finset (ℝ × ℝ)} (hpos : 0 < unservRight U) :
    (unservRight U, relAtRight U (unservRight U)) ∈ U := by
  classical
  rcases Finset.exists_mem_eq_sup' (Finset.insert_nonempty ((0 : ℝ), (0 : ℝ)) U) Prod.fst with
    ⟨q₀, hq₀, hEq⟩
  have hEq' : unservRight U = q₀.1 := by unfold unservRight; exact hEq
  have hq₀U : q₀ ∈ U := by
    rcases Finset.mem_insert.mp hq₀ with rfl | h
    · linarith
    · exact h
  have hA : (U.filter fun q => unservRight U ≤ q.1).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨hq₀U, by linarith⟩⟩
  rcases Finset.exists_mem_eq_sup' hA Prod.snd with ⟨q₁, hq₁, hEq₁⟩
  rcases Finset.mem_filter.mp hq₁ with ⟨hq₁U, hq₁ge⟩
  have hq₁eq : q₁.1 = unservRight U := le_antisymm (le_unservRight hq₁U) hq₁ge
  have hrel : relAtRight U (unservRight U) = q₁.2 := by
    unfold relAtRight; simp only [hA, ↓reduceDIte]; exact hEq₁
  rw [hrel]
  convert hq₁U
  exact hq₁eq.symm

public theorem le_relAtLeft {U : Finset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ U)
    {p : ℝ} (hle : q.1 ≤ p) : q.2 ≤ relAtLeft U p := by
  classical
  have hmem : q ∈ U.filter (fun r => r.1 ≤ p) := Finset.mem_filter.mpr ⟨hq, hle⟩
  have hne : (U.filter (fun r => r.1 ≤ p)).Nonempty := ⟨q, hmem⟩
  unfold relAtLeft
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' Prod.snd hmem

public theorem le_relAtRight {U : Finset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ U)
    {p : ℝ} (hge : p ≤ q.1) : q.2 ≤ relAtRight U p := by
  classical
  have hmem : q ∈ U.filter (fun r => p ≤ r.1) := Finset.mem_filter.mpr ⟨hq, hge⟩
  have hne : (U.filter (fun r => p ≤ r.1)).Nonempty := ⟨q, hmem⟩
  unfold relAtRight
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' Prod.snd hmem

public theorem two_span_le_reqPairBound {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} :
    2 * (pairsRight S hS - pairsLeft S hS) ≤ reqPairBound S hS :=
  le_max_left _ _

public theorem single_le_reqPairBound {S : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    {q : ℝ × ℝ} (hq : q ∈ S) :
    q.2 + |q.1| ≤ reqPairBound S hS := by
  unfold reqPairBound
  exact le_trans (Finset.le_sup' (f := fun p : ℝ × ℝ => p.2 + |p.1|) hq)
    (le_trans (le_max_left _ _) (le_max_right _ _))

public theorem pairCost_le_reqPairBound {S : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    {q₁ q₂ : ℝ × ℝ} (h1 : q₁ ∈ S) (h2 : q₂ ∈ S) :
    pairCost q₁ q₂ ≤ reqPairBound S hS := by
  unfold reqPairBound
  have hmem : (q₁, q₂) ∈ Finset.product S S := Finset.mem_product.mpr ⟨h1, h2⟩
  exact le_trans (Finset.le_sup' (f := fun pq : (ℝ × ℝ) × (ℝ × ℝ) => pairCost pq.1 pq.2) hmem)
    (le_trans (le_max_right _ _) (le_max_right _ _))

public theorem reqPairBound_nonneg {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} (h0 : (0, 0) ∈ S) :
    0 ≤ reqPairBound S hS := by
  have := single_le_reqPairBound (hS := hS) h0
  simpa using this

public theorem reqPairBound_le_iff {S : Finset (ℝ × ℝ)} {hS : S.Nonempty} {B : ℝ} :
    reqPairBound S hS ≤ B ↔
      2 * (pairsRight S hS - pairsLeft S hS) ≤ B ∧
      (∀ q ∈ S, q.2 + |q.1| ≤ B) ∧
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, pairCost q₁ q₂ ≤ B) := by
  unfold reqPairBound
  simp only [max_le_iff, Finset.sup'_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q₁ hq₁ q₂ hq₂ => h3 (q₁, q₂) (Finset.mem_product.mpr ⟨hq₁, hq₂⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun pq hpq => by
      rcases Finset.mem_product.mp hpq with ⟨hq₁, hq₂⟩
      exact h3 pq.1 hq₁ pq.2 hq₂⟩

public theorem reqPairBound_mono {S₁ S₂ : Finset (ℝ × ℝ)} {h1 : S₁.Nonempty} {h2 : S₂.Nonempty}
    (hsub : S₁ ⊆ S₂) : reqPairBound S₁ h1 ≤ reqPairBound S₂ h2 := by
  rw [reqPairBound_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hL : pairsLeft S₂ h2 ≤ pairsLeft S₁ h1 :=
      Finset.le_inf' h1 Prod.fst fun q hq => pairsLeft_le (hS := h2) (hsub hq)
    have hR : pairsRight S₁ h1 ≤ pairsRight S₂ h2 :=
      Finset.sup'_le h1 Prod.fst fun q hq => le_pairsRight (hS := h2) (hsub hq)
    linarith [two_span_le_reqPairBound (S := S₂) (hS := h2)]
  · intro q hq
    exact single_le_reqPairBound (hS := h2) (hsub hq)
  · intro q₁ hq₁ q₂ hq₂
    exact pairCost_le_reqPairBound (hS := h2) (hsub hq₁) (hsub hq₂)

/-- Set of `(pos, rel)` pairs for all requests of `Q` released by time `t`. -/
@[expose] public noncomputable def relPairs {n : ℕ} (Q : Instance n) (t : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.univ.filter fun i : Fin (n + 1) => (Q.req i).rel ≤ t).image
    fun i => ((Q.req i).pos, (Q.req i).rel)

/-- Set of all `(pos, rel)` pairs of `Q`. -/
@[expose] public noncomputable def allPairs {n : ℕ} (Q : Instance n) : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.image fun i : Fin (n + 1) => ((Q.req i).pos, (Q.req i).rel)

public theorem origin_mem_relPairs {n : ℕ} (Q : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    (0, 0) ∈ relPairs Q t := by
  classical
  unfold relPairs
  refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · simp [Q.req_zero, ht]
  · simp [Q.req_zero]

public theorem origin_mem_allPairs {n : ℕ} (Q : Instance n) : (0, 0) ∈ allPairs Q := by
  classical
  unfold allPairs
  refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
  simp [Q.req_zero]

public theorem relPairs_nonempty {n : ℕ} (Q : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    (relPairs Q t).Nonempty :=
  ⟨(0, 0), origin_mem_relPairs Q ht⟩

public theorem allPairs_nonempty {n : ℕ} (Q : Instance n) : (allPairs Q).Nonempty :=
  ⟨(0, 0), origin_mem_allPairs Q⟩

public theorem relPairs_eq_allPairs {n : ℕ} (Q : Instance n) {t : ℝ} (ht : lastRel Q ≤ t) :
    relPairs Q t = allPairs Q := by
  classical
  ext q
  simp only [relPairs, allPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, (rel_le_lastRel Q i).trans ht, rfl⟩

/-- `reqPairBound` on all requests of `Q` is a valid lower bound on `closedOpt Q`. -/
public theorem reqPairBound_allPairs_le_closedOpt {n : ℕ} (Q : Instance n) :
    reqPairBound (allPairs Q) (allPairs_nonempty Q) ≤ closedOpt Q := by
  classical
  rw [reqPairBound_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hL : leftExt Q ≤ pairsLeft (allPairs Q) (allPairs_nonempty Q) := by
      refine Finset.le_inf' _ _ fun q hq => ?_
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact leftExt_le Q i
    have hR : pairsRight (allPairs Q) (allPairs_nonempty Q) ≤ rightExt Q := by
      refine Finset.sup'_le _ _ fun q hq => ?_
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact le_rightExt Q i
    have hsp := two_mul_span_le_closedOpt Q
    rw [span_eq_right_sub_left] at hsp
    linarith
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact rel_add_abs_le_closedOpt Q i
  · intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨j, _, rfl⟩
    rcases exists_closedOpt_traj Q with ⟨γ, hγ⟩
    have hT0 : 0 ≤ closedOpt Q := hγ.1.1
    rcases hγ.1.2 i with ⟨s₁, hs₁1, hs₁2, hs₁3⟩
    rcases hγ.1.2 j with ⟨s₂, hs₂1, hs₂2, hs₂3⟩
    have hs₁0 : 0 ≤ s₁ := (Q.req i).rel_nonneg.trans hs₁1
    have hs₂0 : 0 ≤ s₂ := (Q.req j).rel_nonneg.trans hs₂1
    unfold pairCost
    rcases le_total s₁ s₂ with hle | hle
    · refine min_le_of_left_le ?_
      have hd := γ.unit_speed s₂ s₁ hs₂0 hs₁0
      have hr := γ.unit_speed (closedOpt Q) s₂ hT0 hs₂0
      rw [hs₂3, hs₁3, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
      rw [hγ.2, hs₂3, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs₂2)] at hr
      linarith
    · refine min_le_of_right_le ?_
      have hd := γ.unit_speed s₁ s₂ hs₁0 hs₂0
      have hr := γ.unit_speed (closedOpt Q) s₁ hT0 hs₁0
      rw [hs₁3, hs₂3, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
      rw [hγ.2, hs₁3, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs₁2)] at hr
      linarith

/-- Adding `(0, t)` to `S` increases `reqPairBound` only to `max (reqPairBound S) t`. -/
public theorem reqPairBound_insert_zero {S : Finset (ℝ × ℝ)} {hS : S.Nonempty}
    (h0 : (0, 0) ∈ S) {t : ℝ} :
    reqPairBound (insert (0, t) S) (Finset.insert_nonempty _ _) =
      max (reqPairBound S hS) t := by
  classical
  set S' := insert ((0 : ℝ), t) S
  have hS' : S'.Nonempty := Finset.insert_nonempty _ _
  refine le_antisymm ?_ ?_
  · rw [reqPairBound_le_iff]
    have hL : pairsLeft S hS ≤ pairsLeft S' hS' :=
      Finset.le_inf' hS' Prod.fst fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact pairsLeft_nonpos h0
        · exact pairsLeft_le (hS := hS) hq
    have hR : pairsRight S' hS' ≤ pairsRight S hS :=
      Finset.sup'_le hS' Prod.fst fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact pairsRight_nonneg h0
        · exact le_pairsRight (hS := hS) hq
    refine ⟨?_, ?_, ?_⟩
    · have := two_span_le_reqPairBound (S := S) (hS := hS)
      exact (by linarith : 2 * (pairsRight S' hS' - pairsLeft S' hS') ≤
        reqPairBound S hS).trans (le_max_left _ _)
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      · exact (single_le_reqPairBound (hS := hS) hq).trans (le_max_left _ _)
    · intro q₁ hq₁ q₂ hq₂
      rcases Finset.mem_insert.mp hq₁ with rfl | hq₁ <;>
        rcases Finset.mem_insert.mp hq₂ with rfl | hq₂
      · unfold pairCost; simp
      · unfold pairCost
        refine (min_le_right _ _).trans ?_
        have hq2 := single_le_reqPairBound (hS := hS) hq₂
        simp only [zero_sub, abs_neg, abs_zero, add_zero]
        exact hq2.trans (le_max_left _ _)
      · unfold pairCost
        refine (min_le_left _ _).trans ?_
        have hq1 := single_le_reqPairBound (hS := hS) hq₁
        simp only [sub_zero, abs_zero, add_zero]
        exact hq1.trans (le_max_left _ _)
      · exact (pairCost_le_reqPairBound (hS := hS) hq₁ hq₂).trans (le_max_left _ _)
  · refine max_le (reqPairBound_mono (Finset.subset_insert _ _)) ?_
    have := single_le_reqPairBound (S := S') (hS := hS') (Finset.mem_insert_self _ _)
    simpa using this

/-- Monotonicity of `reqPairBound (insert (a, t) (insert (b, t) S))` in `t`. -/
public theorem reqPairBound_insert_ab_mono_time {S : Finset (ℝ × ℝ)}
    {t₁ t₂ a b : ℝ} (ht : t₁ ≤ t₂) :
    reqPairBound (insert (a, t₁) (insert (b, t₁) S)) (Finset.insert_nonempty _ _) ≤
      reqPairBound (insert (a, t₂) (insert (b, t₂) S)) (Finset.insert_nonempty _ _) := by
  classical
  set T₁ := insert (a, t₁) (insert (b, t₁) S)
  set T₂ := insert (a, t₂) (insert (b, t₂) S)
  have hT₁ : T₁.Nonempty := Finset.insert_nonempty _ _
  have hT₂ : T₂.Nonempty := Finset.insert_nonempty _ _
  have hmap : ∀ q ∈ T₁, ∃ q' ∈ T₂, q'.1 = q.1 ∧ q.2 ≤ q'.2 := fun q hq => by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨(a, t₂), Finset.mem_insert_self _ _, rfl, ht⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨(b, t₂), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, ht⟩
      · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq), rfl, le_rfl⟩
  rw [reqPairBound_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hL : pairsLeft T₂ hT₂ ≤ pairsLeft T₁ hT₁ :=
      Finset.le_inf' hT₁ Prod.fst fun q hq => by
        rcases hmap q hq with ⟨q', hq', h1, _⟩
        rw [← h1]; exact pairsLeft_le (hS := hT₂) hq'
    have hR : pairsRight T₁ hT₁ ≤ pairsRight T₂ hT₂ :=
      Finset.sup'_le hT₁ Prod.fst fun q hq => by
        rcases hmap q hq with ⟨q', hq', h1, _⟩
        rw [← h1]; exact le_pairsRight (hS := hT₂) hq'
    linarith [two_span_le_reqPairBound (S := T₂) (hS := hT₂)]
  · intro q hq
    rcases hmap q hq with ⟨q', hq', h1, h2⟩
    have := single_le_reqPairBound (hS := hT₂) hq'
    rw [h1] at this; linarith
  · intro q₁ hq₁ q₂ hq₂
    rcases hmap q₁ hq₁ with ⟨q₁', hq₁', h11, h12⟩
    rcases hmap q₂ hq₂ with ⟨q₂', hq₂', h21, h22⟩
    have hp := pairCost_le_reqPairBound (hS := hT₂) hq₁' hq₂'
    have hle : pairCost q₁ q₂ ≤ pairCost q₁' q₂' := by
      unfold pairCost; rw [h11, h21]
      exact min_le_min (by linarith) (by linarith)
    exact hle.trans hp

/-- Adding virtual requests `(a, t)` and `(b, t)` (`a ≤ 0 ≤ b`) representing the extremes of
a nonempty batch arriving at time `t` is bounded by `reqPairBound S'`. -/
public theorem reqPairBound_insert_ab_le_batch {S S' : Finset (ℝ × ℝ)}
    {hS' : S'.Nonempty} (h0 : (0, 0) ∈ S) (hsub : S ⊆ S')
    {t a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hex : ∃ p : ℝ, (p, t) ∈ S')
    (ha_mem : a < 0 → (a, t) ∈ S') (hb_mem : 0 < b → (b, t) ∈ S') :
    reqPairBound (insert (a, t) (insert (b, t) S)) (Finset.insert_nonempty _ _) ≤
      reqPairBound S' hS' := by
  classical
  set T := insert (a, t) (insert (b, t) S)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have h0' : (0, 0) ∈ S' := hsub h0
  have ht_le : t ≤ reqPairBound S' hS' := by
    rcases hex with ⟨p, hp⟩
    have := single_le_reqPairBound (hS := hS') hp
    linarith [abs_nonneg p]
  have ha_ge : pairsLeft S' hS' ≤ a := by
    rcases lt_or_eq_of_le ha0 with hlt | rfl
    · exact pairsLeft_le (hS := hS') (ha_mem hlt)
    · exact pairsLeft_nonpos h0'
  have hb_le : b ≤ pairsRight S' hS' := by
    rcases lt_or_eq_of_le hb0 with hlt | rfl
    · exact le_pairsRight (hS := hS') (hb_mem hlt)
    · exact pairsRight_nonneg h0'
  rw [reqPairBound_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hL : pairsLeft S' hS' ≤ pairsLeft T hT :=
      Finset.le_inf' hT Prod.fst fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ha_ge
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact (pairsLeft_nonpos h0').trans hb0
          · exact pairsLeft_le (hS := hS') (hsub hq)
    have hR : pairsRight T hT ≤ pairsRight S' hS' :=
      Finset.sup'_le hT Prod.fst fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ha0.trans (pairsRight_nonneg h0')
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hb_le
          · exact le_pairsRight (hS := hS') (hsub hq)
    linarith [two_span_le_reqPairBound (S := S') (hS := hS')]
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rcases lt_or_eq_of_le ha0 with hlt | rfl
      · exact single_le_reqPairBound (hS := hS') (ha_mem hlt)
      · simpa using ht_le
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases lt_or_eq_of_le hb0 with hlt | rfl
        · exact single_le_reqPairBound (hS := hS') (hb_mem hlt)
        · simpa using ht_le
      · exact single_le_reqPairBound (hS := hS') (hsub hq)
  · intro q₁ hq₁ q₂ hq₂
    have hpair_zero_left : ∀ q ∈ S', pairCost (0, t) q ≤ reqPairBound S' hS' := fun q hq => by
      unfold pairCost
      refine (min_le_right _ _).trans ?_
      simpa [zero_sub] using single_le_reqPairBound (hS := hS') hq
    have hpair_zero_right : ∀ q ∈ S', pairCost q (0, t) ≤ reqPairBound S' hS' := fun q hq => by
      unfold pairCost
      refine (min_le_left _ _).trans ?_
      simpa using single_le_reqPairBound (hS := hS') hq
    have hmem_or_zero : ∀ q ∈ T, q ∈ S' ∨ q = (0, t) := fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases lt_or_eq_of_le ha0 with hlt | rfl
        · exact Or.inl (ha_mem hlt)
        · exact Or.inr rfl
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · rcases lt_or_eq_of_le hb0 with hlt | rfl
          · exact Or.inl (hb_mem hlt)
          · exact Or.inr rfl
        · exact Or.inl (hsub hq)
    rcases hmem_or_zero q₁ hq₁ with h1 | rfl <;> rcases hmem_or_zero q₂ hq₂ with h2 | rfl
    · exact pairCost_le_reqPairBound (hS := hS') h1 h2
    · exact hpair_zero_right q₁ h1
    · exact hpair_zero_left q₂ h2
    · unfold pairCost; simpa using ht_le

/-! ### Timed-Waypoint Causal Executor -/

/-- Step relation for valid 1-Lipschitz waypoint chains. -/
@[expose] public def WpStep (a b : ℝ × ℝ) : Prop :=
  a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1

/-- A valid timed plan starting from `(t, x)`. -/
public structure TimedPlan (t x : ℝ) where
  /-- Waypoints after `(t, x)`. -/
  tail : List (ℝ × ℝ)
  /-- Unit-speed chain validity starting from `(t, x)`. -/
  chain : ((t, x) :: tail).IsChain WpStep

/-- Negate spatial positions of a timed waypoint list: `(t, y) ↦ (t, -y)`. -/
@[expose] public def negWpList (l : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  l.map fun p => (p.1, -p.2)

public theorem negWpList_chain {l : List (ℝ × ℝ)} (hc : l.IsChain WpStep) :
    (negWpList l).IsChain WpStep := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.IsChain.singleton _
    | cons b bs =>
      cases hc with
      | cons_cons hab hrest =>
        refine List.IsChain.cons_cons ⟨hab.1, ?_⟩ (ih hrest)
        have : |-b.2 - -a.2| = |b.2 - a.2| := by
          rw [show -b.2 - -a.2 = -(b.2 - a.2) by ring, abs_neg]
        rw [this]; exact hab.2

/-- Evaluate a piecewise-linear timed waypoint list at time `u`, holding the final position
after the last waypoint. -/
@[expose] public noncomputable def evalTimedPts : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [a], _ => a.2
  | a :: b :: rest, u =>
    if u ≤ b.1 then linInterp a.1 a.2 b.1 b.2 u else evalTimedPts (b :: rest) u

public theorem evalTimedPts_negWpList (l : List (ℝ × ℝ)) (u : ℝ) :
    evalTimedPts (negWpList l) u = -evalTimedPts l u := by
  induction l with
  | nil => simp [negWpList, evalTimedPts]
  | cons a rest ih =>
    cases rest with
    | nil => simp [negWpList, evalTimedPts]
    | cons b bs =>
      simp only [negWpList, List.map_cons, evalTimedPts]
      split_ifs with h
      · rw [linInterp_eq_ite, linInterp_eq_ite]; split_ifs <;> ring
      · exact ih

/-- Clip a timed waypoint tail starting from `a` to end at `tMax ≥ a.1`. -/
@[expose] public noncomputable def clipTimedTail (tMax : ℝ) :
    (ℝ × ℝ) → List (ℝ × ℝ) → List (ℝ × ℝ)
  | a, [] => [(tMax, a.2)]
  | a, b :: rest =>
    if b.1 ≤ tMax then b :: clipTimedTail tMax b rest
    else [(tMax, linInterp a.1 a.2 b.1 b.2 tMax)]

public theorem clipTimedTail_nonempty (tMax : ℝ) (a : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    clipTimedTail tMax a rest ≠ [] := by
  cases rest with
  | nil => simp [clipTimedTail]
  | cons b bs => by_cases h : b.1 ≤ tMax <;> simp [clipTimedTail, h]

public theorem clipTimedTail_last_time (tMax : ℝ) (a : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    ((clipTimedTail tMax a rest).getLast (clipTimedTail_nonempty tMax a rest)).1 = tMax := by
  induction rest generalizing a with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.1 ≤ tMax
    · have heq : clipTimedTail tMax a (b :: bs) = b :: clipTimedTail tMax b bs := by
        simp [clipTimedTail, h]
      simp only [heq, List.getLast_cons (clipTimedTail_nonempty tMax b bs)]
      exact ih b
    · have heq : clipTimedTail tMax a (b :: bs) = [(tMax, linInterp a.1 a.2 b.1 b.2 tMax)] := by
        simp [clipTimedTail, h]
      simp only [heq, List.getLast_singleton]

private theorem linInterp_step_lip {a b : ℝ × ℝ} (h : WpStep a b) {u : ℝ} (hu1 : a.1 ≤ u) :
    |linInterp a.1 a.2 b.1 b.2 u - a.2| ≤ u - a.1 := by
  rw [linInterp_eq_ite]
  split_ifs with heq
  · have : a.2 = b.2 := by
      have h2 := h.2; rw [heq, sub_self, abs_nonpos_iff, sub_eq_zero] at h2; exact h2.symm
    rw [this, sub_self, abs_zero]; linarith
  · have hpos : 0 < b.1 - a.1 :=
      lt_of_le_of_ne (sub_nonneg.mpr h.1) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
    rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_pos hpos,
      abs_of_nonneg (sub_nonneg.mpr hu1)]
    have hdiv : |b.2 - a.2| / (b.1 - a.1) ≤ 1 := (div_le_one hpos).mpr h.2
    calc |b.2 - a.2| * ((u - a.1) / (b.1 - a.1))
        = (|b.2 - a.2| / (b.1 - a.1)) * (u - a.1) := by ring
      _ ≤ 1 * (u - a.1) := by gcongr
      _ = u - a.1 := one_mul _

public theorem linInterp_mem_range {a b : ℝ × ℝ} (h : a.1 ≤ b.1) {u : ℝ}
    (hu1 : a.1 ≤ u) (hu2 : u ≤ b.1) :
    min a.2 b.2 ≤ linInterp a.1 a.2 b.1 b.2 u ∧
      linInterp a.1 a.2 b.1 b.2 u ≤ max a.2 b.2 := by
  rw [linInterp_eq_ite]
  split_ifs with heq
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have hpos : 0 < b.1 - a.1 :=
      lt_of_le_of_ne (sub_nonneg.mpr h) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
    set θ := (u - a.1) / (b.1 - a.1)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu1) (le_of_lt hpos)
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hrew : a.2 + (b.2 - a.2) * θ = (1 - θ) * a.2 + θ * b.2 := by ring
    rw [hrew]
    constructor
    · nlinarith [min_le_left a.2 b.2, min_le_right a.2 b.2]
    · nlinarith [le_max_left a.2 b.2, le_max_right a.2 b.2]

public theorem clipTimedTail_chain (tMax : ℝ) (a : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hc : (a :: rest).IsChain WpStep) (hle : a.1 ≤ tMax) :
    (a :: clipTimedTail tMax a rest).IsChain WpStep := by
  induction rest generalizing a with
  | nil =>
    exact List.IsChain.cons_cons ⟨hle, by simp [hle]⟩ (List.IsChain.singleton _)
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      by_cases h1 : b.1 ≤ tMax
      · simp only [clipTimedTail, h1, ↓reduceIte]
        exact List.IsChain.cons_cons hab (ih b hrest h1)
      · simp only [clipTimedTail, h1, ↓reduceIte]
        exact List.IsChain.cons_cons ⟨hle, linInterp_step_lip hab hle⟩
          (List.IsChain.singleton _)

public theorem evalTimedPts_head {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain WpStep) : evalTimedPts (a :: rest) a.1 = a.2 := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    cases hc with
    | cons_cons hab _ =>
      simp only [evalTimedPts, hab.1, ↓reduceIte, linInterp_eq_ite]
      split_ifs with heq
      · have h2 := hab.2; rw [heq, sub_self, abs_nonpos_iff, sub_eq_zero] at h2; exact h2
      · simp

public theorem clipTimedTail_last_pos (tMax : ℝ) (a : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hc : (a :: rest).IsChain WpStep) :
    ((clipTimedTail tMax a rest).getLast (clipTimedTail_nonempty tMax a rest)).2 =
      evalTimedPts (a :: rest) tMax := by
  induction rest generalizing a with
  | nil => rfl
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      by_cases h : b.1 ≤ tMax
      · have heq : clipTimedTail tMax a (b :: bs) = b :: clipTimedTail tMax b bs := by
          simp [clipTimedTail, h]
        simp only [heq, List.getLast_cons (clipTimedTail_nonempty tMax b bs), ih b hrest]
        by_cases hle : tMax ≤ b.1
        · have hEq : tMax = b.1 := le_antisymm hle h
          subst hEq
          simp only [evalTimedPts, le_rfl, ↓reduceIte]
          rw [evalTimedPts_head hrest, linInterp_right]
        · simp only [evalTimedPts, hle, ↓reduceIte]
      · have heq : clipTimedTail tMax a (b :: bs) =
            [(tMax, linInterp a.1 a.2 b.1 b.2 tMax)] := by simp [clipTimedTail, h]
        have hle : tMax ≤ b.1 := le_of_lt (not_le.mp h)
        simp [heq, evalTimedPts, hle]

public theorem clipTimedTail_times_mem (tMax : ℝ) (a : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hc : (a :: rest).IsChain WpStep) (hle : a.1 ≤ tMax) :
    ∀ p ∈ a :: clipTimedTail tMax a rest, a.1 ≤ p.1 ∧ p.1 ≤ tMax := by
  induction rest generalizing a with
  | nil =>
    intro p hp
    simp only [clipTimedTail, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_rfl, hle⟩
      · by_cases h1 : b.1 ≤ tMax
        · simp only [clipTimedTail, h1, ↓reduceIte] at hp'
          rcases ih b hrest h1 p hp' with ⟨hge, hle'⟩
          exact ⟨hab.1.trans hge, hle'⟩
        · simp only [clipTimedTail, h1, ↓reduceIte, List.mem_singleton] at hp'
          rw [hp']
          exact ⟨hle, le_rfl⟩

public theorem hitsSegList_of_evalTimedPts {tMax : ℝ} {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain WpStep) {u : ℝ} (hu1 : a.1 ≤ u) (hu2 : u ≤ tMax) :
    hitsSegList (evalTimedPts (a :: rest) u) (a :: clipTimedTail tMax a rest) := by
  induction rest generalizing a with
  | nil =>
    simp only [evalTimedPts, clipTimedTail, hitsSegList_cons, hitsSegList_singleton]
    left; exact ⟨min_le_left _ _, le_max_left _ _⟩
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      by_cases h1 : b.1 ≤ tMax
      · simp only [clipTimedTail, h1, ↓reduceIte]
        by_cases hub : u ≤ b.1
        · simp only [evalTimedPts, hub, ↓reduceIte, hitsSegList_cons]
          left
          exact linInterp_mem_range hab.1 hu1 hub
        · simp only [evalTimedPts, hub, ↓reduceIte, hitsSegList_cons]
          right
          exact ih hrest (le_of_not_ge hub)
      · simp only [clipTimedTail, h1, ↓reduceIte, hitsSegList_cons, hitsSegList_singleton]
        have hub : u ≤ b.1 := hu2.trans (le_of_lt (not_le.mp h1))
        simp only [evalTimedPts, hub, ↓reduceIte]
        left
        have hpos : 0 < b.1 - a.1 := by linarith [not_le.mp h1]
        have hne : a.1 ≠ b.1 := by linarith
        set y1 := linInterp a.1 a.2 b.1 b.2 u
        set y2 := linInterp a.1 a.2 b.1 b.2 tMax
        have hy1 : y1 = a.2 + (b.2 - a.2) * ((u - a.1) / (b.1 - a.1)) :=
          linInterp_of_ne hne
        have hy2 : y2 = a.2 + (b.2 - a.2) * ((tMax - a.1) / (b.1 - a.1)) :=
          linInterp_of_ne hne
        have hr1 : 0 ≤ (u - a.1) / (b.1 - a.1) := div_nonneg (sub_nonneg.mpr hu1) (le_of_lt hpos)
        have hr2 : (u - a.1) / (b.1 - a.1) ≤ (tMax - a.1) / (b.1 - a.1) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
        rcases le_total a.2 b.2 with hle | hle
        · have hge : a.2 ≤ y1 := by rw [hy1]; nlinarith
          have hle2 : y1 ≤ y2 := by rw [hy1, hy2]; nlinarith
          exact ⟨(min_le_left _ _).trans hge, hle2.trans (le_max_right _ _)⟩
        · have hle1 : y1 ≤ a.2 := by rw [hy1]; nlinarith
          have hge2 : y2 ≤ y1 := by rw [hy1, hy2]; nlinarith
          exact ⟨(min_le_right _ _).trans hge2, hle1.trans (le_max_left _ _)⟩

public theorem hitsSegList_clip_mem {tMax : ℝ} {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain WpStep) (hle : a.1 ≤ tMax) {y : ℝ}
    (hhit : hitsSegList y (a :: clipTimedTail tMax a rest)) :
    ∃ u : ℝ, a.1 ≤ u ∧ u ≤ tMax ∧ evalTimedPts (a :: rest) u = y := by
  induction rest generalizing a with
  | nil =>
    simp only [clipTimedTail, hitsSegList_cons, hitsSegList_singleton, min_self, max_self] at hhit
    rcases hhit with ⟨h1, h2⟩ | rfl
    · exact ⟨a.1, le_rfl, hle, (le_antisymm h2 h1).symm⟩
    · exact ⟨a.1, le_rfl, hle, rfl⟩
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      by_cases h1 : b.1 ≤ tMax
      · simp only [clipTimedTail, h1, ↓reduceIte, hitsSegList_cons] at hhit
        rcases hhit with ⟨hy1, hy2⟩ | htail
        · by_cases heq : a.2 = b.2
          · rw [heq] at hy1 hy2
            simp only [min_self, max_self] at hy1 hy2
            have hy : y = a.2 := (le_antisymm hy2 hy1).trans heq.symm
            exact ⟨a.1, le_rfl, hle,
              by rw [evalTimedPts_head (List.IsChain.cons_cons hab hrest), hy]⟩
          · have hne : a.1 ≠ b.1 := by
              intro h; have := hab.2; rw [h, sub_self, abs_nonpos_iff, sub_eq_zero] at this
              exact heq this.symm
            have hpos : 0 < b.1 - a.1 :=
              lt_of_le_of_ne (sub_nonneg.mpr hab.1) (Ne.symm (sub_ne_zero.mpr (Ne.symm hne)))
            set θ := (y - a.2) / (b.2 - a.2)
            have hθ0 : 0 ≤ θ := by
              rcases lt_or_gt_of_ne heq with hlt | hgt
              · rw [min_eq_left (le_of_lt hlt)] at hy1
                exact div_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr (le_of_lt hlt))
              · rw [max_eq_left (le_of_lt hgt)] at hy2
                exact div_nonneg_of_nonpos (sub_nonpos.mpr hy2) (sub_nonpos.mpr (le_of_lt hgt))
            have hθ1 : θ ≤ 1 := by
              rcases lt_or_gt_of_ne heq with hlt | hgt
              · rw [max_eq_right (le_of_lt hlt)] at hy2
                exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
              · rw [min_eq_right (le_of_lt hgt)] at hy1
                rw [div_le_one_of_neg (sub_neg.mpr hgt)]; linarith
            set u := a.1 + θ * (b.1 - a.1)
            refine ⟨u, by nlinarith, by nlinarith, ?_⟩
            have hub : u ≤ b.1 := by nlinarith
            simp only [evalTimedPts, hub, ↓reduceIte, linInterp_of_ne hne]
            have hba : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            have hfrac : (u - a.1) / (b.1 - a.1) = θ := by
              simp only [u]; field_simp [hpos.ne']; ring
            rw [hfrac]; simp only [θ]; field_simp [hba]; ring
        · rcases ih hrest h1 htail with ⟨u, hu1, hu2, hueq⟩
          refine ⟨u, hab.1.trans hu1, hu2, ?_⟩
          by_cases hub : u ≤ b.1
          · have heq : u = b.1 := le_antisymm hub hu1
            subst heq
            simp only [evalTimedPts, le_rfl, ↓reduceIte]
            rw [evalTimedPts_head hrest] at hueq
            rw [linInterp_right]; exact hueq
          · simp only [evalTimedPts, hub, ↓reduceIte]; exact hueq
      · simp only [clipTimedTail, h1, ↓reduceIte, hitsSegList_cons, hitsSegList_singleton] at hhit
        have hlt : tMax < b.1 := not_le.mp h1
        have hpos : 0 < b.1 - a.1 := by linarith
        have hne : a.1 ≠ b.1 := by linarith
        set yMax := linInterp a.1 a.2 b.1 b.2 tMax
        have hrange : min a.2 yMax ≤ y ∧ y ≤ max a.2 yMax := by
          rcases hhit with hmid | rfl
          · exact hmid
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
        by_cases heq : a.2 = yMax
        · rw [heq] at hrange
          simp only [min_self, max_self] at hrange
          have hy : y = yMax := le_antisymm hrange.2 hrange.1
          refine ⟨tMax, hle, le_rfl, ?_⟩
          simp only [evalTimedPts, le_of_lt hlt, ↓reduceIte]
          exact hy.symm
        · have hpos_t : 0 < tMax - a.1 := by
            by_contra hle0; push Not at hle0
            have hEq : tMax = a.1 := le_antisymm (by linarith) hle
            apply heq
            change a.2 = linInterp a.1 a.2 b.1 b.2 tMax
            rw [hEq, linInterp_of_ne hne]; simp
          set θ := (y - a.2) / (yMax - a.2)
          have hθ0 : 0 ≤ θ := by
            rcases lt_or_gt_of_ne heq with hlt2 | hgt2
            · rw [min_eq_left (le_of_lt hlt2)] at hrange
              exact div_nonneg (sub_nonneg.mpr hrange.1) (sub_nonneg.mpr (le_of_lt hlt2))
            · rw [max_eq_left (le_of_lt hgt2)] at hrange
              exact div_nonneg_of_nonpos (sub_nonpos.mpr hrange.2) (sub_nonpos.mpr (le_of_lt hgt2))
          have hθ1 : θ ≤ 1 := by
            rcases lt_or_gt_of_ne heq with hlt2 | hgt2
            · rw [max_eq_right (le_of_lt hlt2)] at hrange
              exact (div_le_one (sub_pos.mpr hlt2)).mpr (by linarith)
            · rw [min_eq_right (le_of_lt hgt2)] at hrange
              rw [div_le_one_of_neg (sub_neg.mpr hgt2)]; linarith
          set u := a.1 + θ * (tMax - a.1)
          refine ⟨u, by nlinarith, by nlinarith, ?_⟩
          have hub : u ≤ b.1 := by nlinarith
          simp only [evalTimedPts, hub, ↓reduceIte, linInterp_of_ne hne]
          have hyMax_def : yMax - a.2 = (b.2 - a.2) * ((tMax - a.1) / (b.1 - a.1)) := by
            change linInterp a.1 a.2 b.1 b.2 tMax - a.2 = _
            rw [linInterp_of_ne hne]; ring
          have hyne : yMax - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          have hmul : (b.2 - a.2) * ((u - a.1) / (b.1 - a.1)) = θ * (yMax - a.2) := by
            rw [hyMax_def]; simp only [u]; field_simp [hpos.ne']; ring
          rw [hmul]; simp only [θ]; field_simp [hyne]; ring

public theorem Waypoints.pos_of_clipTimedTail (W : Waypoints) (p₁ p₂ : List (ℝ × ℝ))
    {tMax : ℝ} {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain WpStep)
    (heq : W.pts = p₁ ++ a :: (clipTimedTail tMax a rest ++ p₂))
    {u : ℝ} (hu1 : a.1 ≤ u) (hu2 : u ≤ tMax) :
    W.toTrajectory.pos u = evalTimedPts (a :: rest) u := by
  induction rest generalizing p₁ a with
  | nil =>
    simp only [clipTimedTail, List.cons_append, List.nil_append] at heq
    have hadj := W.pos_of_adj p₁ p₂ heq hu1 hu2
    rw [hadj]
    simp only [evalTimedPts, linInterp_self]
  | cons b bs ih =>
    cases hc with
    | cons_cons hab hrest =>
      by_cases h1 : b.1 ≤ tMax
      · simp only [clipTimedTail, h1, ↓reduceIte, List.cons_append] at heq
        by_cases hub : u ≤ b.1
        · simp only [evalTimedPts, hub, ↓reduceIte]
          exact W.pos_of_adj p₁ (clipTimedTail tMax b bs ++ p₂) heq hu1 hub
        · simp only [evalTimedPts, hub, ↓reduceIte]
          exact ih (p₁ ++ [a]) hrest (by simpa [List.append_assoc] using heq) (le_of_not_ge hub)
      · simp only [clipTimedTail, h1, ↓reduceIte, List.cons_append, List.nil_append] at heq
        have hub : u ≤ b.1 := hu2.trans (le_of_lt (not_le.mp h1))
        simp only [evalTimedPts, hub, ↓reduceIte]
        have hadj := W.pos_of_adj p₁ p₂ heq hu1 hu2
        rw [hadj]
        have hpos : 0 < b.1 - a.1 := by linarith [not_le.mp h1]
        have hne : a.1 ≠ b.1 := by linarith
        by_cases hEq : a.1 = tMax
        · have huEq : u = a.1 := le_antisymm (by linarith) hu1
          subst huEq
          rw [linInterp_of_eq hEq, hEq]
        · have hne2 : tMax - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
          rw [linInterp_of_ne hEq, linInterp_of_ne hne, linInterp_of_ne hne]
          field_simp [hne2, hpos.ne']
          ring

/-- A causal timed stepper depending only on `(t, x, relSet, unservSet, isFinal)`. -/
public structure TimedStepper where
  /-- Returns a valid `TimedPlan t x` given `(t, x, relSet, unservSet, isFinal)`. -/
  plan : (t x : ℝ) → Finset (ℝ × ℝ) → Finset (ℝ × ℝ) → Bool → TimedPlan t x

/-- Set of `(pos, rel)` pairs of requests released by `t` and not yet in `S`. -/
@[expose] public noncomputable def unservPairsOf {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.univ.filter fun i : Fin (n + 1) => (Q.req i).rel ≤ t ∧ i ∉ S).image
    fun i => ((Q.req i).pos, (Q.req i).rel)

private noncomputable def runTimedGo {n : ℕ} (Q : Instance n) (P : TimedStepper)
    (t x : ℝ) (S : Finset (Fin (n + 1))) : List ℝ → List (ℝ × ℝ)
  | [] =>
    let S' := updateServed Q t S [(t, x)]
    (P.plan t x (relPairs Q t) (unservPairsOf Q t S') true).tail
  | tNext :: rest =>
    let S' := updateServed Q t S [(t, x)]
    let pl := P.plan t x (relPairs Q t) (unservPairsOf Q t S') false
    let seg := clipTimedTail tNext (t, x) pl.tail
    let xNext := (seg.getLast (clipTimedTail_nonempty tNext (t, x) pl.tail)).2
    let SNext := updateServed Q t S' ((t, x) :: seg)
    seg ++ runTimedGo Q P tNext xNext SNext rest

private theorem chain_append_wp :
    ∀ (l₁ : List (ℝ × ℝ)) (hne : l₁ ≠ []) (l₂ : List (ℝ × ℝ)),
      l₁.IsChain WpStep →
      ((l₁.getLast hne) :: l₂).IsChain WpStep →
      (l₁ ++ l₂).IsChain WpStep
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, l₂, _, hc2 => by simp only [List.getLast_singleton] at hc2; simpa using hc2
  | a :: b :: bs, _, l₂, hc1, hc2 => by
    have hne_b : b :: bs ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne_b] at hc2
    cases hc1 with
    | cons_cons hab hrest =>
      exact List.IsChain.cons_cons hab (chain_append_wp (b :: bs) hne_b l₂ hrest hc2)

private theorem runTimedGo_chain {n : ℕ} (Q : Instance n) (P : TimedStepper) :
    ∀ (ts : List ℝ) (t x : ℝ) (S : Finset (Fin (n + 1))),
      (t :: ts).IsChain (· < ·) →
      ((t, x) :: runTimedGo Q P t x S ts).IsChain WpStep
  | [], t, x, S, _ => (P.plan t x _ _ true).chain
  | tNext :: rest, t, x, S, hlt => by
    have ht_lt : t < tNext := by cases hlt with | cons_cons h _ => exact h
    have hrest_lt : (tNext :: rest).IsChain (· < ·) := by cases hlt with | cons_cons _ h => exact h
    simp only [runTimedGo]
    set S' := updateServed Q t S [(t, x)]
    set pl := P.plan t x (relPairs Q t) (unservPairsOf Q t S') false
    set seg := clipTimedTail tNext (t, x) pl.tail
    have hseg_ne := clipTimedTail_nonempty tNext (t, x) pl.tail
    have hseg_last_t := clipTimedTail_last_time tNext (t, x) pl.tail
    set xNext := (seg.getLast hseg_ne).2
    set SNext := updateServed Q t S' ((t, x) :: seg)
    have h1 : ((t, x) :: seg).IsChain WpStep :=
      clipTimedTail_chain tNext (t, x) pl.tail pl.chain (le_of_lt ht_lt)
    have h2 : ((tNext, xNext) :: runTimedGo Q P tNext xNext SNext rest).IsChain WpStep :=
      runTimedGo_chain Q P rest tNext xNext SNext hrest_lt
    have hlast : (((t, x) :: seg).getLast (List.cons_ne_nil _ _)) = (tNext, xNext) := by
      rw [List.getLast_cons hseg_ne]; exact Prod.ext hseg_last_t rfl
    have hjoined := chain_append_wp ((t, x) :: seg) (List.cons_ne_nil _ _)
      (runTimedGo Q P tNext xNext SNext rest) h1 (by rw [hlast]; exact h2)
    simpa [List.cons_append] using hjoined

/-- Full `Waypoints` produced by a `TimedStepper` on `Q`. -/
public noncomputable def runTimedWaypoints {n : ℕ} (Q : Instance n) (P : TimedStepper) :
    Waypoints where
  pts := (0, 0) :: runTimedGo Q P 0 0 ∅ (releaseTimes Q).tail
  nonempty := List.cons_ne_nil _ _
  head_zero := rfl
  chain := by
    have hrt : 0 :: (releaseTimes Q).tail = releaseTimes Q := by
      cases h : releaseTimes Q with
      | nil => exact absurd h (releaseTimes_nonempty Q)
      | cons a as =>
        have ha : a = 0 := by
          have hh := releaseTimes_head Q; simp only [h, List.head_cons] at hh; exact hh
        subst ha; rfl
    have hlt : (0 :: (releaseTimes Q).tail).IsChain (· < ·) := by
      rw [hrt]; exact releaseTimes_chain_lt Q
    exact runTimedGo_chain Q P (releaseTimes Q).tail 0 0 ∅ hlt

/-- Continuous-time `Trajectory` produced by a `TimedStepper` on `Q`. -/
public noncomputable def runTimedTraj {n : ℕ} (Q : Instance n) (P : TimedStepper) : Trajectory :=
  (runTimedWaypoints Q P).toTrajectory

public theorem runTimedTraj_eq {n : ℕ} (Q : Instance n) (P : TimedStepper) :
    runTimedTraj Q P = (runTimedWaypoints Q P).toTrajectory := by
  rfl

/-- Every `TimedStepper` automatically induces a causal online trajectory. -/
public theorem runTimedTraj_causal {n : ℕ} (P : TimedStepper) (Q₁ Q₂ : Instance n)
    (tCut : ℝ) (htCut : 0 ≤ tCut)
    (hagree : ∀ i, ((Q₁.req i).rel ≤ tCut ∨ (Q₂.req i).rel ≤ tCut) → Q₁.req i = Q₂.req i) :
    (runTimedTraj Q₁ P).pos tCut = (runTimedTraj Q₂ P).pos tCut := by
  have hgo : ∀ (ts₁ ts₂ : List ℝ) (p : List (ℝ × ℝ)) (t x : ℝ) (S : Finset (Fin (n + 1))),
      t ≤ tCut →
      (t :: ts₁).IsChain (· < ·) →
      (t :: ts₂).IsChain (· < ·) →
      (∀ r, r ∈ ts₁ ↔ t < r ∧ ∃ i, (Q₁.req i).rel = r) →
      (∀ r, r ∈ ts₂ ↔ t < r ∧ ∃ i, (Q₂.req i).rel = r) →
      (runTimedWaypoints Q₁ P).pts = p ++ (t, x) :: runTimedGo Q₁ P t x S ts₁ →
      (runTimedWaypoints Q₂ P).pts = p ++ (t, x) :: runTimedGo Q₂ P t x S ts₂ →
      (runTimedTraj Q₁ P).pos tCut = (runTimedTraj Q₂ P).pos tCut := by
    intro ts₁
    induction ts₁ with
    | nil =>
      intro ts₂ p t x S ht _ _ hts₁ _ _ _
      have hreq : Q₁.req = Q₂.req := funext fun i => by
        have hle : (Q₁.req i).rel ≤ t := by
          by_contra hgt; push Not at hgt
          have := (hts₁ _).mpr ⟨hgt, i, rfl⟩
          simp at this
        exact hagree i (Or.inl (hle.trans ht))
      have hQ : Q₁ = Q₂ := by
        cases Q₁; cases Q₂; simp only [Instance.mk.injEq]; exact hreq
      rw [hQ]
    | cons r₁ rest₁ ih =>
      intro ts₂ p t x S ht hlt₁ hlt₂ hts₁ hts₂ hW₁ hW₂
      cases ts₂ with
      | nil =>
        have hreq : Q₁.req = Q₂.req := funext fun i => by
          have hle : (Q₂.req i).rel ≤ t := by
            by_contra hgt; push Not at hgt
            have := (hts₂ _).mpr ⟨hgt, i, rfl⟩
            simp at this
          exact hagree i (Or.inr (hle.trans ht))
        have hQ : Q₁ = Q₂ := by
          cases Q₁; cases Q₂; simp only [Instance.mk.injEq]; exact hreq
        rw [hQ]
      | cons r₂ rest₂ =>
        have hagree_t : ∀ i, ((Q₁.req i).rel ≤ t ∨ (Q₂.req i).rel ≤ t) → Q₁.req i = Q₂.req i :=
          fun i hi => hagree i (hi.imp (fun h => h.trans ht) (fun h => h.trans ht))
        have hrel_eq : relPairs Q₁ t = relPairs Q₂ t := by
          classical
          ext q; simp only [relPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨i, by rw [← hagree_t i (Or.inl hi)]; exact hi, by rw [hagree_t i (Or.inl hi)]⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨i, by rw [hagree_t i (Or.inr hi)]; exact hi, by rw [hagree_t i (Or.inr hi)]⟩
        have hupd_eq : ∀ S0 segs, updateServed Q₁ t S0 segs = updateServed Q₂ t S0 segs :=
          fun S0 segs => by
            classical
            ext i; simp only [mem_updateServed]
            constructor
            · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
              · right; rw [← hagree_t i (Or.inl h1)]; exact ⟨h1, h2⟩
            · rintro (h | ⟨h1, h2⟩); · exact Or.inl h
              · right; rw [hagree_t i (Or.inr h1)]; exact ⟨h1, h2⟩
        have hunserv_eq : unservPairsOf Q₁ t (updateServed Q₁ t S [(t, x)]) =
            unservPairsOf Q₂ t (updateServed Q₂ t S [(t, x)]) := by
          classical
          rw [hupd_eq]
          ext q
          simp only [unservPairsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
            exact ⟨i, ⟨by rw [← hagree_t i (Or.inl h1)]; exact h1, h2⟩,
              by rw [hagree_t i (Or.inl h1)]⟩
          · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
            exact ⟨i, ⟨by rw [hagree_t i (Or.inr h1)]; exact h1, h2⟩,
              by rw [hagree_t i (Or.inr h1)]⟩
        set S' := updateServed Q₁ t S [(t, x)]
        set pl := P.plan t x (relPairs Q₁ t) (unservPairsOf Q₁ t S') false
        have hW₁' : (runTimedWaypoints Q₁ P).pts = p ++ (t, x) ::
            (clipTimedTail r₁ (t, x) pl.tail ++ runTimedGo Q₁ P r₁
              ((clipTimedTail r₁ (t, x) pl.tail).getLast
                (clipTimedTail_nonempty r₁ (t, x) pl.tail)).2
              (updateServed Q₁ t S' ((t, x) :: clipTimedTail r₁ (t, x) pl.tail)) rest₁) := hW₁
        have hW₂' : (runTimedWaypoints Q₂ P).pts = p ++ (t, x) ::
            (clipTimedTail r₂ (t, x) pl.tail ++ runTimedGo Q₂ P r₂
              ((clipTimedTail r₂ (t, x) pl.tail).getLast
                (clipTimedTail_nonempty r₂ (t, x) pl.tail)).2
              (updateServed Q₂ t S' ((t, x) :: clipTimedTail r₂ (t, x) pl.tail)) rest₂) := by
          have hS'_eq : updateServed Q₂ t S [(t, x)] = S' := (hupd_eq S [(t, x)]).symm
          have hpl_eq : P.plan t x (relPairs Q₂ t) (unservPairsOf Q₂ t S') false = pl := by
            simp only [pl, hrel_eq, hunserv_eq, hS'_eq]
          simp only [runTimedGo] at hW₂
          rw [hW₂]
          congr 2
          simp only [hS'_eq, hpl_eq]
        by_cases hr₁ : r₁ ≤ tCut
        · have hr₁_in2 : r₁ ∈ r₂ :: rest₂ := by
            rcases (hts₁ r₁).mp List.mem_cons_self with ⟨hlt, i, hi⟩
            exact (hts₂ r₁).mpr ⟨hlt, i, by rw [← hagree i (Or.inl (hi.le.trans hr₁)), hi]⟩
          have hr₂_le1 : r₂ ≤ r₁ := by
            rcases List.mem_cons.mp hr₁_in2 with rfl | hmem
            · exact le_rfl
            · have hp2 := List.isChain_iff_pairwise.mp
                (by cases hlt₂ with | cons_cons _ h => exact h)
              exact le_of_lt ((List.pairwise_cons.mp hp2).1 r₁ hmem)
          have hr₂_in1 : r₂ ∈ r₁ :: rest₁ := by
            rcases (hts₂ r₂).mp List.mem_cons_self with ⟨hlt, i, hi⟩
            exact (hts₁ r₂).mpr ⟨hlt, i,
              by rw [hagree i (Or.inr (hi.le.trans (hr₂_le1.trans hr₁))), hi]⟩
          have hr₁_le2 : r₁ ≤ r₂ := by
            rcases List.mem_cons.mp hr₂_in1 with rfl | hmem
            · exact le_rfl
            · have hp1 := List.isChain_iff_pairwise.mp
                (by cases hlt₁ with | cons_cons _ h => exact h)
              exact le_of_lt ((List.pairwise_cons.mp hp1).1 r₂ hmem)
          have hr_eq : r₁ = r₂ := le_antisymm hr₁_le2 hr₂_le1
          subst hr_eq
          set seg := clipTimedTail r₁ (t, x) pl.tail
          have hseg_ne := clipTimedTail_nonempty r₁ (t, x) pl.tail
          have hseg_last_t := clipTimedTail_last_time r₁ (t, x) pl.tail
          set xNext := (seg.getLast hseg_ne).2
          set SNext := updateServed Q₁ t S' ((t, x) :: seg)
          have hseg_eq : seg = seg.dropLast ++ [(r₁, xNext)] := by
            have hgl : seg.getLast hseg_ne = (r₁, xNext) := Prod.ext hseg_last_t rfl
            rw [← hgl]; exact (List.dropLast_append_getLast hseg_ne).symm
          have hsplit : ∀ tail, p ++ (t, x) :: (seg ++ tail) =
              (p ++ (t, x) :: seg.dropLast) ++ (r₁, xNext) :: tail := fun tail => by
            conv_lhs => rw [hseg_eq]
            simp [List.append_assoc]
          have hlt₁' : (r₁ :: rest₁).IsChain (· < ·) := by
            cases hlt₁ with | cons_cons _ h => exact h
          have hlt₂' : (r₁ :: rest₂).IsChain (· < ·) := by
            cases hlt₂ with | cons_cons _ h => exact h
          have hrest₁ : ∀ r, r ∈ rest₁ ↔ r₁ < r ∧ ∃ i, (Q₁.req i).rel = r := fun r => by
            have hp := List.isChain_iff_pairwise.mp hlt₁'
            have ht1 : t < r₁ := by cases hlt₁ with | cons_cons h _ => exact h
            constructor
            · intro hr
              exact ⟨(List.pairwise_cons.mp hp).1 r hr,
                ((hts₁ r).mp (List.mem_cons_of_mem _ hr)).2⟩
            · rintro ⟨hgt, hex⟩
              rcases List.mem_cons.mp ((hts₁ r).mpr ⟨ht1.trans hgt, hex⟩) with rfl | hr
              · exact absurd hgt (lt_irrefl _)
              · exact hr
          have hrest₂ : ∀ r, r ∈ rest₂ ↔ r₁ < r ∧ ∃ i, (Q₂.req i).rel = r := fun r => by
            have hp := List.isChain_iff_pairwise.mp hlt₂'
            have ht2 : t < r₁ := by cases hlt₂ with | cons_cons h _ => exact h
            constructor
            · intro hr
              exact ⟨(List.pairwise_cons.mp hp).1 r hr,
                ((hts₂ r).mp (List.mem_cons_of_mem _ hr)).2⟩
            · rintro ⟨hgt, hex⟩
              rcases List.mem_cons.mp ((hts₂ r).mpr ⟨ht2.trans hgt, hex⟩) with rfl | hr
              · exact absurd hgt (lt_irrefl _)
              · exact hr
          have hW₁'' := hW₁'; rw [hsplit] at hW₁''
          have hW₂'' := hW₂'
          rw [← hupd_eq S' ((t, x) :: seg)] at hW₂''
          rw [hsplit] at hW₂''
          exact ih rest₂ (p ++ (t, x) :: seg.dropLast) r₁ xNext SNext hr₁ hlt₁' hlt₂'
            hrest₁ hrest₂ hW₁'' hW₂''
        · push Not at hr₁
          have hr₂ : tCut < r₂ := by
            by_contra hle2; push Not at hle2
            rcases (hts₂ r₂).mp List.mem_cons_self with ⟨hlt2, i, hi⟩
            have hmem1 : r₂ ∈ r₁ :: rest₁ :=
              (hts₁ r₂).mpr ⟨hlt2, i, by rw [hagree i (Or.inr (hi.le.trans hle2)), hi]⟩
            rcases List.mem_cons.mp hmem1 with rfl | hmem
            · linarith
            · have hp1 := List.isChain_iff_pairwise.mp
                (by cases hlt₁ with | cons_cons _ h => exact h)
              linarith [(List.pairwise_cons.mp hp1).1 r₂ hmem]
          have hpos1 := (runTimedWaypoints Q₁ P).pos_of_clipTimedTail p _ pl.chain hW₁'
            ht (le_of_lt hr₁)
          have hpos2 := (runTimedWaypoints Q₂ P).pos_of_clipTimedTail p _ pl.chain hW₂'
            ht (le_of_lt hr₂)
          exact hpos1.trans hpos2.symm
  have hrt : ∀ Q : Instance n, releaseTimes Q = 0 :: (releaseTimes Q).tail := fun Q => by
    cases h : releaseTimes Q with
    | nil => exact absurd h (releaseTimes_nonempty Q)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q; simp only [h, List.head_cons] at hh; exact hh
      subst ha; rfl
  have htail : ∀ (Q : Instance n) r,
      r ∈ (releaseTimes Q).tail ↔ 0 < r ∧ ∃ i, (Q.req i).rel = r := by
    intro Q r
    have hlt0 : (0 :: (releaseTimes Q).tail).IsChain (· < ·) := by
      rw [← hrt Q]; exact releaseTimes_chain_lt Q
    have hp := List.isChain_iff_pairwise.mp hlt0
    constructor
    · intro hr
      have hmem : r ∈ releaseTimes Q := by rw [hrt Q]; exact List.mem_cons_of_mem _ hr
      exact ⟨(List.pairwise_cons.mp hp).1 r hr, (mem_releaseTimes_iff Q r).mp hmem⟩
    · rintro ⟨hgt, hex⟩
      have hmem := (mem_releaseTimes_iff Q r).mpr hex
      rw [hrt Q] at hmem
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact absurd hgt (lt_irrefl _)
      · exact hr
  exact hgo (releaseTimes Q₁).tail (releaseTimes Q₂).tail [] 0 0 ∅ htCut
    (by rw [← hrt Q₁]; exact releaseTimes_chain_lt Q₁)
    (by rw [← hrt Q₂]; exact releaseTimes_chain_lt Q₂)
    (htail Q₁) (htail Q₂) rfl rfl

/-- Step-by-step induction across all distinct release times for `runTimedWaypoints`, yielding
the final state `(lastRel Q, xLast, SLast)` and the suffix of waypoints after `lastRel Q`. -/
public theorem runTimedWaypoints_induction {n : ℕ} (Q : Instance n) (P : TimedStepper)
    (Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop)
    (hinit : Inv 0 0 ∅)
    (hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) t ↔
        i ∈ updateServed Q t S [(t, x)]) →
      let S' := updateServed Q t S [(t, x)]
      let pl := P.plan t x (relPairs Q t) (unservPairsOf Q t S') false
      let seg := clipTimedTail tNext (t, x) pl.tail
      let xNext := (seg.getLast (clipTimedTail_nonempty tNext (t, x) pl.tail)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      Inv tNext xNext SNext) :
    ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))) (pref : List (ℝ × ℝ)),
      Inv (lastRel Q) xLast SLast ∧
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) (lastRel Q) ↔
        i ∈ updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]) ∧
      (runTimedWaypoints Q P).pts = pref ++ (lastRel Q, xLast) ::
        (P.plan (lastRel Q) xLast (relPairs Q (lastRel Q))
          (unservPairsOf Q (lastRel Q) (updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]))
          true).tail := by
  have hserved_seg : ∀ (p₁ p₂ : List (ℝ × ℝ)) (segs : List (ℝ × ℝ)) (q : Request) (tEnd : ℝ),
      (runTimedWaypoints Q P).pts = p₁ ++ segs ++ p₂ →
      (∀ pt ∈ segs, q.rel ≤ pt.1) → (∀ pt ∈ segs, pt.1 ≤ tEnd) →
      hitsSegList q.pos segs → q.ServedBy (runTimedTraj Q P) tEnd := by
    intro p₁ p₂ segs q tEnd heq hge hle hhit
    induction segs generalizing p₁ with
    | nil => exact False.elim hhit
    | cons a rest ih =>
      cases rest with
      | nil =>
        rw [hitsSegList_singleton] at hhit
        have hmem : a ∈ (runTimedWaypoints Q P).pts := by rw [heq]; simp
        exact ⟨a.1, hge a List.mem_cons_self, hle a List.mem_cons_self,
          ((runTimedWaypoints Q P).pos_of_mem hmem).trans hhit.symm⟩
      | cons b bs =>
        rcases hhit with hmid | htail
        · have ha_mem : a ∈ (runTimedWaypoints Q P).pts := by rw [heq]; simp
          have hb_mem : b ∈ (runTimedWaypoints Q P).pts := by rw [heq]; simp
          have hba : a.1 ≤ b.1 := by
            have hc : (p₁ ++ a :: b :: (bs ++ p₂)).IsChain WpStep := by
              have h1 : (runTimedWaypoints Q P).pts.IsChain WpStep :=
                (runTimedWaypoints Q P).chain
              rw [heq] at h1
              simpa only [List.append_assoc, List.cons_append] using h1
            have haux : ∀ (l₁ l₂ : List (ℝ × ℝ)),
                (l₁ ++ a :: b :: l₂).IsChain WpStep → a.1 ≤ b.1 := by
              intro l₁
              induction l₁ with
              | nil => intro l₂ h; cases h with | cons_cons hab _ => exact hab.1
              | cons c cs ih1 =>
                intro l₂ h
                exact ih1 l₂ (List.isChain_cons.mp h).2
            exact haux p₁ (bs ++ p₂) hc
          have hy : min ((runTimedTraj Q P).pos a.1) ((runTimedTraj Q P).pos b.1) ≤ q.pos ∧
              q.pos ≤ max ((runTimedTraj Q P).pos a.1) ((runTimedTraj Q P).pos b.1) := by
            unfold runTimedTraj
            rw [(runTimedWaypoints Q P).pos_of_mem ha_mem,
              (runTimedWaypoints Q P).pos_of_mem hb_mem]
            exact hmid
          rcases (runTimedTraj Q P).exists_pos_between
              (q.rel_nonneg.trans (hge a List.mem_cons_self)) hba hy with ⟨s, ⟨hs1, hs2⟩, hs3⟩
          exact ⟨s, (hge a List.mem_cons_self).trans hs1,
            hs2.trans (hle b (List.mem_cons_of_mem _ List.mem_cons_self)), hs3⟩
        · exact ih (p₁ ++ [a]) (by simpa [List.append_assoc] using heq)
            (fun pt hpt => hge pt (List.mem_cons_of_mem _ hpt))
            (fun pt hpt => hle pt (List.mem_cons_of_mem _ hpt)) htail
  have hgo : ∀ (ts : List ℝ) (p : List (ℝ × ℝ)) (t x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t ≤ lastRel Q →
      (t :: ts).IsChain (· < ·) →
      (∀ r, r ∈ ts ↔ t < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r) →
      (runTimedWaypoints Q P).pts = p ++ (t, x) :: runTimedGo Q P t x S ts →
      Inv t x S →
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) t ↔
        i ∈ updateServed Q t S [(t, x)]) →
      ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))) (pref : List (ℝ × ℝ)),
        Inv (lastRel Q) xLast SLast ∧
        (∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) (lastRel Q) ↔
          i ∈ updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]) ∧
        (runTimedWaypoints Q P).pts = pref ++ (lastRel Q, xLast) ::
          (P.plan (lastRel Q) xLast (relPairs Q (lastRel Q))
            (unservPairsOf Q (lastRel Q) (updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]))
            true).tail := by
    intro ts
    induction ts with
    | nil =>
      intro p t x S _ ht_le _ hts hW hInv hServIff
      have ht_eq : t = lastRel Q := by
        refine le_antisymm ht_le (lastRel_le_of_forall Q fun i => ?_)
        by_contra hgt; push Not at hgt
        have := (hts (Q.req i).rel).mpr ⟨hgt, i, rfl⟩
        simp at this
      subst ht_eq
      exact ⟨x, S, p, hInv, hServIff, hW⟩
    | cons tNext rest ih =>
      intro p t x S ht _ hlt hts hW hInv hServIff
      have ht_lt : t < tNext := by cases hlt with | cons_cons h _ => exact h
      have hrest_lt : (tNext :: rest).IsChain (· < ·) := by
        cases hlt with | cons_cons _ h => exact h
      have htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext :=
        ((hts tNext).mp List.mem_cons_self).2
      have htNext_le : tNext ≤ lastRel Q := by
        rcases htNext_ex with ⟨i, hi⟩; rw [← hi]; exact rel_le_lastRel Q i
      have hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel := by
        intro i hi
        rcases List.mem_cons.mp ((hts (Q.req i).rel).mpr ⟨hi, i, rfl⟩) with rfl | hr
        · exact le_rfl
        · have hp := List.isChain_iff_pairwise.mp hrest_lt
          exact le_of_lt ((List.pairwise_cons.mp hp).1 _ hr)
      simp only [runTimedGo] at hW
      set S' := updateServed Q t S [(t, x)]
      set pl := P.plan t x (relPairs Q t) (unservPairsOf Q t S') false
      set seg := clipTimedTail tNext (t, x) pl.tail
      have hseg_ne := clipTimedTail_nonempty tNext (t, x) pl.tail
      have hseg_last_t := clipTimedTail_last_time tNext (t, x) pl.tail
      set xNext := (seg.getLast hseg_ne).2
      set SNext := updateServed Q t S' ((t, x) :: seg)
      have hInv_next := hstep t tNext x S ht ht_lt hno_mid htNext_ex hInv hServIff
      have hseg_eq : seg = seg.dropLast ++ [(tNext, xNext)] := by
        have hgl : seg.getLast hseg_ne = (tNext, xNext) := Prod.ext hseg_last_t rfl
        rw [← hgl]; exact (List.dropLast_append_getLast hseg_ne).symm
      have hW_seg : (runTimedWaypoints Q P).pts =
          p ++ (t, x) :: (seg ++ runTimedGo Q P tNext xNext SNext rest) := hW
      have hW' : (runTimedWaypoints Q P).pts =
          (p ++ (t, x) :: seg.dropLast) ++ (tNext, xNext) ::
            runTimedGo Q P tNext xNext SNext rest := by
        rw [hW_seg]; conv_lhs => rw [hseg_eq]
        simp [List.append_assoc]
      have hpos_tNext : (runTimedTraj Q P).pos tNext = xNext := by
        unfold runTimedTraj
        exact (runTimedWaypoints Q P).pos_of_mem (p := (tNext, xNext)) (by rw [hW']; simp)
      have hServIff_next : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) tNext ↔
          i ∈ updateServed Q tNext SNext [(tNext, xNext)] := by
        intro i
        constructor
        · rintro ⟨s, hs1, hs2, hs3⟩
          rw [mem_updateServed]
          rcases le_or_gt s t with hst | hst
          · left; rw [mem_updateServed]
            exact Or.inl ((hServIff i).mp ⟨s, hs1, hst, hs3⟩)
          · rcases lt_or_eq_of_le hs2 with hlt_s | rfl
            · left
              have hrel_t : (Q.req i).rel ≤ t := by
                by_contra hgt; push Not at hgt; linarith [hno_mid i hgt]
              rw [mem_updateServed]; right
              refine ⟨hrel_t, ?_⟩
              have hps : (runTimedTraj Q P).pos s = evalTimedPts ((t, x) :: pl.tail) s :=
                (runTimedWaypoints Q P).pos_of_clipTimedTail p
                  (runTimedGo Q P tNext xNext SNext rest) pl.chain hW
                  (le_of_lt hst) (le_of_lt hlt_s)
              rw [← hs3, hps]
              exact hitsSegList_of_evalTimedPts pl.chain (le_of_lt hst) (le_of_lt hlt_s)
            · right
              refine ⟨hs1, ?_⟩
              rw [hitsSegList_singleton, ← hs3, hpos_tNext]
        · intro hi
          rw [mem_updateServed, mem_updateServed] at hi
          rcases hi with (hS' | ⟨hrel, hhit⟩) | ⟨hrel, hhit⟩
          · exact ((hServIff i).mpr hS').mono (le_of_lt ht_lt)
          · refine hserved_seg p (runTimedGo Q P tNext xNext SNext rest) ((t, x) :: seg)
              (Q.req i) tNext (by simpa [List.append_assoc] using hW_seg) ?_ ?_ hhit
            · intro pt hpt
              exact hrel.trans (clipTimedTail_times_mem tNext (t, x) pl.tail pl.chain
                (le_of_lt ht_lt) pt hpt).1
            · intro pt hpt
              exact (clipTimedTail_times_mem tNext (t, x) pl.tail pl.chain
                (le_of_lt ht_lt) pt hpt).2
          · rw [hitsSegList_singleton] at hhit
            exact ⟨tNext, hrel, le_rfl, hpos_tNext.trans hhit.symm⟩
      have hrest_iff : ∀ r, r ∈ rest ↔ tNext < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r :=
        fun r => by
          have hp := List.isChain_iff_pairwise.mp hrest_lt
          constructor
          · intro hr
            exact ⟨(List.pairwise_cons.mp hp).1 r hr,
              ((hts r).mp (List.mem_cons_of_mem _ hr)).2⟩
          · rintro ⟨hgt, hex⟩
            rcases List.mem_cons.mp ((hts r).mpr ⟨ht_lt.trans hgt, hex⟩) with rfl | hr
            · exact absurd hgt (lt_irrefl _)
            · exact hr
      exact ih (p ++ (t, x) :: seg.dropLast) tNext xNext SNext (ht.trans (le_of_lt ht_lt))
        htNext_le hrest_lt hrest_iff hW' hInv_next hServIff_next
  have hrt : releaseTimes Q = 0 :: (releaseTimes Q).tail := by
    cases h : releaseTimes Q with
    | nil => exact absurd h (releaseTimes_nonempty Q)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q; simp only [h, List.head_cons] at hh; exact hh
      subst ha; rfl
  have hlt0 : (0 :: (releaseTimes Q).tail).IsChain (· < ·) := by
    rw [← hrt]; exact releaseTimes_chain_lt Q
  have htail_iff : ∀ r, r ∈ (releaseTimes Q).tail ↔
      0 < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r := fun r => by
    have hp := List.isChain_iff_pairwise.mp hlt0
    constructor
    · intro hr
      have hmem : r ∈ releaseTimes Q := by rw [hrt]; exact List.mem_cons_of_mem _ hr
      exact ⟨(List.pairwise_cons.mp hp).1 r hr, (mem_releaseTimes_iff Q r).mp hmem⟩
    · rintro ⟨hgt, hex⟩
      have hmem := (mem_releaseTimes_iff Q r).mpr hex
      rw [hrt] at hmem
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact absurd hgt (lt_irrefl _)
      · exact hr
  have hServ0 : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runTimedTraj Q P) 0 ↔
      i ∈ updateServed Q 0 ∅ [(0, 0)] := fun i => by
    rw [mem_updateServed]
    simp only [Finset.notMem_empty, false_or, hitsSegList_singleton]
    constructor
    · rintro ⟨s, hs1, hs2, hs3⟩
      have hs0 : s = 0 := le_antisymm hs2 ((Q.req i).rel_nonneg.trans hs1)
      subst hs0
      exact ⟨hs1, by rw [← hs3, (runTimedTraj Q P).pos_zero]⟩
    · rintro ⟨hrel, hpos⟩
      exact ⟨0, hrel, le_rfl, (runTimedTraj Q P).pos_zero.trans hpos.symm⟩
  exact hgo (releaseTimes Q).tail [] 0 0 ∅ le_rfl (lastRel_nonneg Q) hlt0 htail_iff rfl hinit hServ0

/-! ### Semantic API characterization lemmas -/

public theorem pairCost_eq (q₁ q₂ : ℝ × ℝ) :
    pairCost q₁ q₂ = min (q₁.2 + |q₁.1 - q₂.1| + |q₂.1|) (q₂.2 + |q₁.1 - q₂.1| + |q₁.1|) := rfl

public theorem finishDist_eq (x L R : ℝ) :
    finishDist x L R = min (|x - L| + (R - L) + R) (|x - R| + (R - L) - L) := rfl

public theorem pairsLeft_singleton (q : ℝ × ℝ) :
    pairsLeft {q} (Finset.singleton_nonempty q) = q.1 := by simp [pairsLeft]

public theorem pairsRight_singleton (q : ℝ × ℝ) :
    pairsRight {q} (Finset.singleton_nonempty q) = q.1 := by simp [pairsRight]

public theorem le_unservLeft_of_forall {U : Finset (ℝ × ℝ)} {c : ℝ}
    (hc0 : c ≤ 0) (h : ∀ q ∈ U, c ≤ q.1) : c ≤ unservLeft U := by
  classical
  unfold unservLeft
  exact Finset.le_inf' _ _ fun q hq => (Finset.mem_insert.mp hq).elim (fun h' => h' ▸ hc0) (h q)

public theorem unservRight_le_of_forall {U : Finset (ℝ × ℝ)} {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ q ∈ U, q.1 ≤ c) : unservRight U ≤ c := by
  classical
  unfold unservRight
  exact Finset.sup'_le _ _ fun q hq => (Finset.mem_insert.mp hq).elim (fun h' => h' ▸ hc0) (h q)

public theorem unservLeft_empty : unservLeft ∅ = 0 :=
  le_antisymm (unservLeft_nonpos ∅) (le_unservLeft_of_forall le_rfl fun _ h => absurd h (by simp))

public theorem unservRight_empty : unservRight ∅ = 0 :=
  le_antisymm (unservRight_le_of_forall le_rfl fun _ h => absurd h (by simp)) (unservRight_nonneg ∅)

public theorem relAtLeft_congr {U₁ U₂ : Finset (ℝ × ℝ)} {p : ℝ}
    (h : ∀ q, q.1 ≤ p → (q ∈ U₁ ↔ q ∈ U₂)) : relAtLeft U₁ p = relAtLeft U₂ p := by
  classical
  unfold relAtLeft
  have hF : U₁.filter (fun q => q.1 ≤ p) = U₂.filter (fun q => q.1 ≤ p) := by
    ext q; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hq, hp⟩ => ⟨(h q hp).mp hq, hp⟩, fun ⟨hq, hp⟩ => ⟨(h q hp).mpr hq, hp⟩⟩
  simp only [hF]

public theorem relAtRight_congr {U₁ U₂ : Finset (ℝ × ℝ)} {p : ℝ}
    (h : ∀ q, p ≤ q.1 → (q ∈ U₁ ↔ q ∈ U₂)) : relAtRight U₁ p = relAtRight U₂ p := by
  classical
  unfold relAtRight
  have hF : U₁.filter (fun q => p ≤ q.1) = U₂.filter (fun q => p ≤ q.1) := by
    ext q; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hq, hp⟩ => ⟨(h q hp).mp hq, hp⟩, fun ⟨hq, hp⟩ => ⟨(h q hp).mpr hq, hp⟩⟩
  simp only [hF]

public theorem relAtLeft_eq_relAtRight_of_image {U₁ U₂ : Finset (ℝ × ℝ)} {p₁ p₂ : ℝ}
    (f : ℝ × ℝ → ℝ × ℝ) (hf2 : ∀ q, (f q).2 = q.2)
    (hmem : ∀ q, q ∈ U₁ ∧ q.1 ≤ p₁ ↔ ∃ a ∈ U₂, p₂ ≤ a.1 ∧ f a = q) :
    relAtLeft U₁ p₁ = relAtRight U₂ p₂ := by
  classical
  unfold relAtLeft relAtRight
  have hEq : U₁.filter (fun q => q.1 ≤ p₁) = (U₂.filter (fun a => p₂ ≤ a.1)).image f := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image, hmem]
    exact ⟨fun ⟨a, ha, hp, heq⟩ => ⟨a, ⟨ha, hp⟩, heq⟩, fun ⟨a, ⟨ha, hp⟩, heq⟩ => ⟨a, ha, hp, heq⟩⟩
  dsimp only
  split_ifs with h1 h2 h2
  · refine le_antisymm (Finset.sup'_le h1 Prod.snd fun q hq => ?_)
      (Finset.sup'_le h2 Prod.snd fun a ha => ?_)
    · rcases Finset.mem_image.mp (hEq ▸ hq) with ⟨a, ha, rfl⟩
      rw [hf2]; exact Finset.le_sup' Prod.snd ha
    · rw [← hf2 a]
      exact Finset.le_sup' Prod.snd (hEq.symm ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  · exfalso; rcases h1 with ⟨_, hq⟩; rcases Finset.mem_image.mp (hEq ▸ hq) with ⟨a, ha, _⟩
    exact h2 ⟨a, ha⟩
  · exfalso; rcases h2 with ⟨a, ha⟩
    exact h1 ⟨f a, hEq.symm ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  · rfl

public theorem negWpList_nil : negWpList [] = [] := rfl

public theorem negWpList_cons (a : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    negWpList (a :: l) = (a.1, -a.2) :: negWpList l := rfl

public theorem evalTimedPts_nil (u : ℝ) : evalTimedPts [] u = 0 := rfl

public theorem evalTimedPts_singleton (a : ℝ × ℝ) (u : ℝ) : evalTimedPts [a] u = a.2 := rfl

public theorem evalTimedPts_cons (a b : ℝ × ℝ) (rest : List (ℝ × ℝ)) (u : ℝ) :
    evalTimedPts (a :: b :: rest) u =
      if u ≤ b.1 then linInterp a.1 a.2 b.1 b.2 u else evalTimedPts (b :: rest) u := rfl

public theorem mem_relPairs {n : ℕ} (Q : Instance n) (t : ℝ) (q : ℝ × ℝ) :
    q ∈ relPairs Q t ↔
      ∃ i : Fin (n + 1), (Q.req i).rel ≤ t ∧ ((Q.req i).pos, (Q.req i).rel) = q := by
  classical
  unfold relPairs
  simp

public theorem mem_unservPairsOf {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) (q : ℝ × ℝ) :
    q ∈ unservPairsOf Q t S ↔
      ∃ i : Fin (n + 1), (Q.req i).rel ≤ t ∧ i ∉ S ∧ ((Q.req i).pos, (Q.req i).rel) = q := by
  classical
  unfold unservPairsOf
  simp [and_assoc]

end

end Papers.arxiv_2206_00655
