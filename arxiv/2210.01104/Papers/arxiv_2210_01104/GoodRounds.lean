module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.DegreeClaims
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-1 and Type-2 Good Round Lower Bounds (Claims 2.11 and 2.12)

Formalizes the good-round vertex-removal lower bounds of Section 2.4 of `arXiv:2210.01104`
(`main.tex:518-529`):

* **Claim 2.11 (`clm:good1`)**: in a Type-1 good round, `v` joins `I` with probability
  `≥ δ² / 3` independent of `V \ Γ¹(v)`, together with `claim_2_11_counterexample_outside_nbrhd`
  showing that independence from `V \ Γ(v)` (which fixes `ρ_t(v)`) fails.
* **Claim 2.12 (`clm:good2`)**: via 3-event Harris/FKG positive association on the first-marked
  neighbor, in a Type-2 good round some neighbor of `v` joins `I` with probability `≥ δ³ / 50` on
  intact non-sleeping neighbors (`claim_2_12_good_round_type2`) and `≥ δ⁴ / 160` unconditionally on
  the `ℱ_{t-1}`-measurable good set `L_t^*(v)` (`claim_2_12_good_round_type2_uncond`), independent
  of `V \ Γ²(v)`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

section GoodRounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Claim 2.11 (`clm:good1`, `main.tex:518-522`)**:
In any round `t + 1` where `v` is active (not dead and not secretly dead), not pre-sleeping,
`d_{t+1}(v) ≤ C_δ = 11`, `p_{t+1}(v) = 1 / 2`, and `Pr[ownSleeping (t + 1) v = true | ℱ_t] ≤ δ^5`,
vertex `v` joins `I` in round `t + 1` with probability at least `δ² / 3`, independent of
`V \ Γ¹(v)`. -/
theorem claim_2_11_good_round_type1 (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball1 G v ⊆ S)
    (halive : (localState G cfg ρ t v).dead = false)
    (hnotsec : ¬ IsSecretlyDead G cfg ρ (t + 1) v)
    (hnpre : ¬ PreSleeping G cfg ρ (t + 1) v)
    (hp : (localState G cfg ρ t v).pShift = 1)
    (hdeg : degSum G cfg ρ (t + 1) v ≤ heavyConst)
    (hslp : prob (roundSlicePMF V cfg)
      {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ≤
      deltaConst ^ 5) :
    deltaConst ^ 2 / 3 ≤
      prob (roundSlicePMF V cfg)
        {slice | joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  let EvMark : Set (RoundSlice V cfg) :=
    {slice | isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true ∧
      ∀ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false}
  let EvSleep : Set (RoundSlice V cfg) :=
    {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true}
  have hcov : EvMark ⊆
      {slice | joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ∪
        EvSleep := by
    intro slice ⟨hmkv, hnbr⟩
    by_cases hs : ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true
    · exact Or.inr hs
    · left
      have hnslp : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = false := by
        cases h : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v
        · rfl
        · exfalso
          rw [isSleeping_spliceRoundOn_iff G cfg ρ S ht slice v] at h
          rcases h with hp' | ho
          · exact hnpre hp'
          · exact hs ho
      have hd1 : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = false := by
        cases h : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v
        · rfl
        · exfalso
          rw [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel] at h
          have hst := localState_eq_of_rand_agree G cfg (hprev slice)
          rcases h with hd | ⟨_, r, hr, w, hw, hjw⟩
          · rw [(hst t le_rfl v).1, halive] at hd; cases hd
          · rw [Finset.mem_Icc] at hr
            have hw_nbr := relNbrs_subset_neighborFinset G cfg _ t v r hw
            have hjw' : joinedInRound G cfg ρ r w = true := by
              rw [joinedInRound_eq] at hjw ⊢
              rwa [(hst r hr.2 w).2.2.1 r hr.2] at hjw
            exact hnotsec ((isSecretlyDead_iff G cfg ρ (t + 1) v).mpr
              ⟨r, Finset.mem_Icc.mpr hr, w, hw_nbr, hjw'⟩)
      exact (joinedInRound_eq_true_iff G cfg _ (by omega) ht v).mpr ⟨hd1, hnslp, hmkv, hnbr⟩
  have hEvMark : deltaConst ^ 2 / 2 ≤ prob (roundSlicePMF V cfg) EvMark := by
    let Pv : Fin (2 ^ cfg.precBits) → Prop := fun x => x.val < 2 ^ (cfg.precBits - 1)
    let Pn : V → Fin (2 ^ cfg.precBits) → Prop := fun u x =>
      ¬ ((localState G cfg ρ t u).dead = false ∧
        x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift))
    let Q : V → Fin (2 ^ cfg.precBits) → Prop := fun u x =>
      if u = v then Pv x else Pn u x
    have hset : EvMark = {slice : RoundSlice V cfg | ∀ u ∈ ball1 G v, Q u (slice u)} := by
      ext slice
      simp only [EvMark, Q, Set.mem_ofPred_eq, mem_ball1]
      constructor
      · rintro ⟨hmkv, hnbr⟩ u (huv | hadj)
        · subst huv
          simp only [↓reduceIte]
          rw [isMarked_spliceRoundOn_iff G cfg ρ S ht slice (hS (self_mem_ball1 G u)), hp] at hmkv
          exact hmkv.2
        · have hne : u ≠ v := G.ne_of_adj hadj.symm
          simp only [hne, ↓reduceIte]
          have hu := (G.mem_neighborFinset v u).mpr hadj
          have hnf := hnbr u hu
          rw [← Bool.not_eq_true,
            isMarked_spliceRoundOn_iff G cfg ρ S ht slice
              (hS (neighborFinset_subset_ball1 G v hu))] at hnf
          exact hnf
      · intro hall
        constructor
        · rw [isMarked_spliceRoundOn_iff G cfg ρ S ht slice (hS (self_mem_ball1 G v)), halive, hp]
          refine ⟨rfl, ?_⟩
          simpa using hall v (Or.inl rfl)
        · intro u hu
          have hadj := (G.mem_neighborFinset v u).mp hu
          have hne : u ≠ v := G.ne_of_adj hadj.symm
          have h := hall u (Or.inr hadj)
          simp only [hne, ↓reduceIte] at h
          rw [← Bool.not_eq_true,
            isMarked_spliceRoundOn_iff G cfg ρ S ht slice
              (hS (neighborFinset_subset_ball1 G v hu))]
          exact h
    rw [hset, prob_roundSlicePMF_forall_mem]
    have hball_eq : ball1 G v = insert v (G.neighborFinset v) := by
      ext u; simp [mem_ball1, SimpleGraph.mem_neighborFinset]
    rw [hball_eq, Finset.prod_insert (G.notMem_neighborFinset_self v)]
    have hv_prob :
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | Q v x} =
          1 / 2 := by
      simp only [Q, ↓reduceIte, Pv]
      have h1B : 1 ≤ cfg.precBits := cfg.one_le_initShift.trans cfg.initShift_le_precBits
      rw [prob_fin_lt_pow_sub h1B, dyadicProb_eq]
      norm_num
    have hnbr_prob :
        ∏ u ∈ G.neighborFinset v,
          prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | Q u x} =
        ∏ u ∈ G.neighborFinset v, (1 - effProb G cfg ρ (t + 1) u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : u ≠ v := G.ne_of_adj ((G.mem_neighborFinset v u).mp hu).symm
      simp only [Q, hne, ↓reduceIte]
      have hcomp : {x : Fin (2 ^ cfg.precBits) | Pn u x} =
          ({x : Fin (2 ^ cfg.precBits) |
            (localState G cfg ρ t u).dead = false ∧
              x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)})ᶜ := rfl
      rw [hcomp, prob_compl]
      congr 1
      have h1 := prob_isMarked_spliceRoundOn G cfg ρ S ht (hS (neighborFinset_subset_ball1 G v hu))
      rw [← h1]
      have hset_u : {slice : RoundSlice V cfg |
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} =
          {slice : RoundSlice V cfg |
            slice u ∈ {x : Fin (2 ^ cfg.precBits) |
              (localState G cfg ρ t u).dead = false ∧
                x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)}} := by
        ext slice
        exact isMarked_spliceRoundOn_iff G cfg ρ S ht slice
          (hS (neighborFinset_subset_ball1 G v hu))
      rw [hset_u, prob_roundSlicePMF_eval]
    rw [hv_prob, hnbr_prob]
    have hprod := prod_one_sub_ge_four_rpow_neg (G.neighborFinset v) (effProb G cfg ρ (t + 1))
      (fun u _ => effProb_nonneg G cfg ρ (t + 1) u)
      (fun u _ => effProb_le_half G cfg ρ (t + 1) u)
    rw [← degSum_eq_sum] at hprod
    have h4 : (4 : ℝ) ^ (-heavyConst) ≤ (4 : ℝ) ^ (-degSum G cfg ρ (t + 1) v) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [four_rpow_neg_heavyConst_eq] at h4
    nlinarith
  have hun := (prob_mono (roundSlicePMF V cfg) hcov).trans
    (prob_union_le (roundSlicePMF V cfg) _ _)
  have hgap : deltaConst ^ 5 ≤ deltaConst ^ 2 / 6 := by rw [deltaConst_eq]; norm_num
  linarith

/-- Helper: Harris/FKG sequential scanning bound for **Claim 2.12 (`clm:good2`,
`main.tex:524-529`)**.
Given any subset `L ⊆ Γ(v)` of alive, non-secretly-dead, non-pre-sleeping neighbors `w` with
`d_{t+1}(w) ≤ C_δ = 11` and `Pr[ownSleeping (t + 1) w = false | ℱ_t] ≥ q_awake`, if
`∑_{w ∈ L} p_{t+1}(w) ≥ δ / 20`, then
`Pr[∃ w ∈ L, joinedInRound (t + 1) w = true | ℱ_t] ≥ (δ / 40) * δ² * q_awake`. -/
theorem good_round_type2_scan_harris (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball2 G v ⊆ S) (L : Finset V)
    (hL_sub : L ⊆ G.neighborFinset v)
    (hL_alive : ∀ w ∈ L, (localState G cfg ρ t w).dead = false)
    (hL_notsec : ∀ w ∈ L, ¬ IsSecretlyDead G cfg ρ (t + 1) w)
    (hL_npre : ∀ w ∈ L, ¬ PreSleeping G cfg ρ (t + 1) w)
    (hL_deg : ∀ w ∈ L, degSum G cfg ρ (t + 1) w ≤ heavyConst)
    {q_awake : ℝ} (hq0 : 0 ≤ q_awake)
    (hL_awake : ∀ w ∈ L, q_awake ≤ prob (roundSlicePMF V cfg)
      {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false})
    (hL_mass : deltaConst / 20 ≤ ∑ w ∈ L, effProb G cfg ρ (t + 1) w) :
    (deltaConst / 40) * deltaConst ^ 2 * q_awake ≤
      prob (roundSlicePMF V cfg)
        {slice | ∃ w ∈ L,
          joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  let ws : List V := L.toList
  have hnodup : ws.Nodup := Finset.nodup_toList L
  let n := ws.length
  let mk (u : V) (slice : RoundSlice V cfg) : Prop :=
    isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true
  let FirstMark (i : Fin n) : Set (RoundSlice V cfg) :=
    {slice | mk (ws[i]) slice ∧ ∀ j : Fin n, j < i → ¬ mk (ws[j]) slice}
  let JoinAt (i : Fin n) : Set (RoundSlice V cfg) :=
    FirstMark i ∩
      {slice | joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) (ws[i]) = true}
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint JoinAt := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro slice hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hj.1.2 i hlt hi.1.1
    · exact hi.1.2 j hgt hj.1.1
  have hdisjF : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint FirstMark := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro slice hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hj.2 i hlt hi.1
    · exact hi.2 j hgt hj.1
  have hUnionJoin : (⋃ i ∈ (Finset.univ : Finset (Fin n)), JoinAt i) ⊆
      {slice | ∃ w ∈ L,
        joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} := by
    intro slice h
    rw [Set.mem_iUnion₂] at h
    obtain ⟨i, _, _, hj⟩ := h
    exact ⟨ws[i], Finset.mem_toList.mp (List.getElem_mem _), hj⟩
  have hUnionFirst : {slice | ∃ w ∈ L, mk w slice} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), FirstMark i := by
    intro slice ⟨w, hw, hmk⟩
    have hw_ws : w ∈ ws := Finset.mem_toList.mpr hw
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw_ws
    have hex : ∃ k : ℕ, ∃ hk : k < n, mk (ws[k]) slice := ⟨idx, hidx, hget.symm ▸ hmk⟩
    classical
    let k0 := Nat.find hex
    have hk0 : ∃ hk : k0 < n, mk (ws[k0]) slice := Nat.find_spec hex
    obtain ⟨hk0_lt, hmk0⟩ := hk0
    rw [Set.mem_iUnion₂]
    refine ⟨⟨k0, hk0_lt⟩, Finset.mem_univ _, hmk0, fun j hj hmkj => ?_⟩
    exact Nat.find_min hex hj ⟨j.isLt, hmkj⟩
  have hper : ∀ i : Fin n,
      deltaConst ^ 2 * q_awake * prob (roundSlicePMF V cfg) (FirstMark i) ≤
        prob (roundSlicePMF V cfg) (JoinAt i) := by
    intro i
    set w := ws[i]
    have hwL : w ∈ L := Finset.mem_toList.mp (List.getElem_mem _)
    have hw_nbr : w ∈ G.neighborFinset v := hL_sub hwL
    have hwS : ball1 G w ⊆ S :=
      (ball1_subset_ball2_of_adj G ((G.mem_neighborFinset v w).mp hw_nbr)).trans hS
    let A : Set (RoundSlice V cfg) := {slice | ∀ j : Fin n, j < i → ¬ mk (ws[j]) slice}
    let B : Set (RoundSlice V cfg) :=
      {slice | ∀ u ∈ G.neighborFinset w, ¬ mk u slice}
    let C : Set (RoundSlice V cfg) :=
      {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false}
    let M : Set (RoundSlice V cfg) := {slice | mk w slice}
    have hM_loc : ∀ s₁ s₂ : RoundSlice V cfg,
        (∀ u ∈ ({w} : Finset V), s₁ u = s₂ u) →
        (if s₁ ∈ M then (1 : ℝ) else 0) = (if s₂ ∈ M then (1 : ℝ) else 0) := by
      intro s₁ s₂ h
      have hw_eq := h w (Finset.mem_singleton_self w)
      have hiff : s₁ ∈ M ↔ s₂ ∈ M := by
        simp only [M, mk, Set.mem_ofPred_eq,
          isMarked_spliceRoundOn_iff G cfg ρ S ht _ (hwS (self_mem_ball1 G w)), hw_eq]
      simp only [hiff]
    have hA_out : ∀ s₁ s₂ : RoundSlice V cfg,
        (∀ u ∉ ({w} : Finset V), s₁ u = s₂ u) → (s₁ ∈ A ↔ s₂ ∈ A) := by
      intro s₁ s₂ hout
      refine forall_congr' fun j => imp_congr_right fun hji => not_congr ?_
      have hne : ws[j] ≠ w := fun heq => by
        have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq
        exact (ne_of_lt hji) (Fin.ext hidx_eq)
      have hjL : ws[j] ∈ L := Finset.mem_toList.mp (List.getElem_mem _)
      have hjS : ws[j] ∈ S := hS (neighborFinset_subset_ball2 G v (hL_sub hjL))
      have hjeq : s₁ (ws[j]) = s₂ (ws[j]) :=
        hout (ws[j]) (by rw [Finset.mem_singleton]; exact hne)
      simp only [mk, isMarked_spliceRoundOn_iff G cfg ρ S ht _ hjS, hjeq]
    have hB_out : ∀ s₁ s₂ : RoundSlice V cfg,
        (∀ u ∉ ({w} : Finset V), s₁ u = s₂ u) → (s₁ ∈ B ↔ s₂ ∈ B) := by
      intro s₁ s₂ hout
      refine forall_congr' fun u => imp_congr_right fun hu => not_congr ?_
      have hne : u ≠ w := G.ne_of_adj ((G.mem_neighborFinset w u).mp hu).symm
      have huS : u ∈ S := hwS (neighborFinset_subset_ball1 G w hu)
      simp only [mk, isMarked_spliceRoundOn_iff G cfg ρ S ht _ huS, hout u (by simp [hne])]
    have hC_out : ∀ s₁ s₂ : RoundSlice V cfg,
        (∀ u ∉ ({w} : Finset V), s₁ u = s₂ u) → (s₁ ∈ C ↔ s₂ ∈ C) := by
      intro s₁ s₂ hout
      have heq := ownSleeping_spliceRoundOn_eq_of_agree G cfg ρ S ht (v := w) (fun u hu =>
        hout u (by simp [G.ne_of_adj ((G.mem_neighborFinset w u).mp hu).symm]))
      simp only [C, Set.mem_ofPred_eq, heq]
    have hsubJ : M ∩ (A ∩ B ∩ C) ⊆ JoinAt i := by
      rintro slice ⟨hM, ⟨hA, hB⟩, hC⟩
      refine ⟨⟨hM, hA⟩, ?_⟩
      have hnslp : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false := by
        cases h : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w
        · rfl
        · exfalso
          rw [isSleeping_spliceRoundOn_iff G cfg ρ S ht slice w] at h
          rcases h with hp' | ho
          · exact hL_npre w hwL hp'
          · rw [hC] at ho; cases ho
      have hd1 : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false := by
        cases h : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w
        · rfl
        · exfalso
          rw [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel] at h
          have hst := localState_eq_of_rand_agree G cfg (hprev slice)
          rcases h with hd | ⟨_, r, hr, u, hu, hju⟩
          · rw [(hst t le_rfl w).1, hL_alive w hwL] at hd; cases hd
          · rw [Finset.mem_Icc] at hr
            have hu_nbr := relNbrs_subset_neighborFinset G cfg _ t w r hu
            have hju' : joinedInRound G cfg ρ r u = true := by
              rw [joinedInRound_eq] at hju ⊢
              rwa [(hst r hr.2 u).2.2.1 r hr.2] at hju
            exact hL_notsec w hwL ((isSecretlyDead_iff G cfg ρ (t + 1) w).mpr
              ⟨r, Finset.mem_Icc.mpr hr, u, hu_nbr, hju'⟩)
      refine (joinedInRound_eq_true_iff G cfg _ (by omega) ht w).mpr ⟨hd1, hnslp, hM, ?_⟩
      intro u hu
      cases hm : isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u
      · rfl
      · exact absurd hm (hB u hu)
    have hFirst_eq : prob (roundSlicePMF V cfg) (FirstMark i) =
        prob (roundSlicePMF V cfg) M * prob (roundSlicePMF V cfg) A := by
      classical
      rw [prob_eq_expect_ite, prob_eq_expect_ite, prob_eq_expect_ite]
      have hmul : (fun s : RoundSlice V cfg => if s ∈ FirstMark i then (1 : ℝ) else 0) =
          (fun s => (if s ∈ M then (1 : ℝ) else 0) * (if s ∈ A then (1 : ℝ) else 0)) := by
        funext s
        have hMA : s ∈ FirstMark i ↔ s ∈ M ∧ s ∈ A := Iff.rfl
        by_cases h1 : s ∈ M <;> by_cases h2 : s ∈ A <;> simp [hMA, h1, h2]
      rw [hmul]
      exact expect_roundSlicePMF_mul_of_disjoint {w} hM_loc
        (fun s₁ s₂ hout => by simp only [hA_out s₁ s₂ hout])
    have hMABC_eq : prob (roundSlicePMF V cfg) (M ∩ (A ∩ B ∩ C)) =
        prob (roundSlicePMF V cfg) M * prob (roundSlicePMF V cfg) (A ∩ B ∩ C) := by
      classical
      rw [prob_eq_expect_ite, prob_eq_expect_ite, prob_eq_expect_ite]
      have hmul : (fun s : RoundSlice V cfg => if s ∈ M ∩ (A ∩ B ∩ C) then (1 : ℝ) else 0) =
          (fun s => (if s ∈ M then (1 : ℝ) else 0) *
            (if s ∈ A ∩ B ∩ C then (1 : ℝ) else 0)) := by
        funext s
        by_cases h1 : s ∈ M <;> by_cases h2 : s ∈ A ∩ B ∩ C <;> simp [h1, h2]
      rw [hmul]
      exact expect_roundSlicePMF_mul_of_disjoint {w} hM_loc
        (fun s₁ s₂ hout => by
          have hiff : s₁ ∈ A ∩ B ∩ C ↔ s₂ ∈ A ∩ B ∩ C := by
            simp only [Set.mem_inter_iff, hA_out s₁ s₂ hout, hB_out s₁ s₂ hout, hC_out s₁ s₂ hout]
          simp only [hiff])
    have hHarris : prob (roundSlicePMF V cfg) A * prob (roundSlicePMF V cfg) B *
        prob (roundSlicePMF V cfg) C ≤ prob (roundSlicePMF V cfg) (A ∩ B ∩ C) := by
      rw [roundSlicePMF_eq_pi]
      refine harris_pi_prob_inter3_ge _ ?_ ?_ ?_
      · intro s₁ s₂ hle hA1 j hji hmk2
        have hjL : ws[j] ∈ L := Finset.mem_toList.mp (List.getElem_mem _)
        have hjS : ws[j] ∈ S := hS (neighborFinset_subset_ball2 G v (hL_sub hjL))
        dsimp only [mk] at hmk2
        rw [isMarked_spliceRoundOn_iff G cfg ρ S ht s₂ hjS] at hmk2
        apply hA1 j hji
        dsimp only [mk]
        rw [isMarked_spliceRoundOn_iff G cfg ρ S ht s₁ hjS]
        exact ⟨hmk2.1, lt_of_le_of_lt (hle (ws[j])) hmk2.2⟩
      · intro s₁ s₂ hle hB1 u hu hmk2
        have huS : u ∈ S := hwS (neighborFinset_subset_ball1 G w hu)
        dsimp only [mk] at hmk2
        rw [isMarked_spliceRoundOn_iff G cfg ρ S ht s₂ huS] at hmk2
        apply hB1 u hu
        dsimp only [mk]
        rw [isMarked_spliceRoundOn_iff G cfg ρ S ht s₁ huS]
        exact ⟨hmk2.1, lt_of_le_of_lt (hle u) hmk2.2⟩
      · intro s₁ s₂ hle hC1
        exact ownSleeping_spliceRoundOn_false_mono G cfg ρ S ht (fun u _ => hle u) hC1
    have hB_ge : deltaConst ^ 2 ≤ prob (roundSlicePMF V cfg) B := by
      let Pn : V → Fin (2 ^ cfg.precBits) → Prop := fun u x =>
        ¬ ((localState G cfg ρ t u).dead = false ∧
          x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift))
      have hBset : B = {slice : RoundSlice V cfg | ∀ u ∈ G.neighborFinset w, Pn u (slice u)} := by
        ext slice
        simp only [B, mk, Set.mem_ofPred_eq]
        exact forall_congr' fun u => imp_congr_right fun hu =>
          not_congr (isMarked_spliceRoundOn_iff G cfg ρ S ht slice
            (hwS (neighborFinset_subset_ball1 G w hu)))
      rw [hBset, prob_roundSlicePMF_forall_mem]
      have hcoord : ∀ u ∈ G.neighborFinset w,
          prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | Pn u x} =
            1 - effProb G cfg ρ (t + 1) u := by
        intro u hu
        have hcomp : {x : Fin (2 ^ cfg.precBits) | Pn u x} =
            ({x : Fin (2 ^ cfg.precBits) |
              (localState G cfg ρ t u).dead = false ∧
                x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)})ᶜ := rfl
        rw [hcomp, prob_compl]
        congr 1
        have h1 := prob_isMarked_spliceRoundOn G cfg ρ S ht
          (hwS (neighborFinset_subset_ball1 G w hu))
        rw [← h1]
        have hset_u : {slice : RoundSlice V cfg |
            isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} =
            {slice : RoundSlice V cfg |
              slice u ∈ {x : Fin (2 ^ cfg.precBits) |
                (localState G cfg ρ t u).dead = false ∧
                  x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)}} := by
          ext slice
          exact isMarked_spliceRoundOn_iff G cfg ρ S ht slice
            (hwS (neighborFinset_subset_ball1 G w hu))
        rw [hset_u, prob_roundSlicePMF_eval]
      rw [Finset.prod_congr rfl hcoord]
      have hprod := prod_one_sub_ge_four_rpow_neg (G.neighborFinset w) (effProb G cfg ρ (t + 1))
        (fun u _ => effProb_nonneg _ _ _ _ _) (fun u _ => effProb_le_half _ _ _ _ _)
      rw [← degSum_eq_sum] at hprod
      have h4 : (4 : ℝ) ^ (-heavyConst) ≤ (4 : ℝ) ^ (-degSum G cfg ρ (t + 1) w) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hL_deg w hwL])
      rw [four_rpow_neg_heavyConst_eq] at h4
      exact h4.trans hprod
    have hC_ge : q_awake ≤ prob (roundSlicePMF V cfg) C := hL_awake w hwL
    have hM0 : 0 ≤ prob (roundSlicePMF V cfg) M := prob_nonneg _ _
    have hA0 : 0 ≤ prob (roundSlicePMF V cfg) A := prob_nonneg _ _
    have hB0 : 0 ≤ prob (roundSlicePMF V cfg) B := prob_nonneg _ _
    calc deltaConst ^ 2 * q_awake * prob (roundSlicePMF V cfg) (FirstMark i)
        = prob (roundSlicePMF V cfg) M * (prob (roundSlicePMF V cfg) A *
            (deltaConst ^ 2 * q_awake)) := by rw [hFirst_eq]; ring
      _ ≤ prob (roundSlicePMF V cfg) M * (prob (roundSlicePMF V cfg) A *
            (prob (roundSlicePMF V cfg) B * prob (roundSlicePMF V cfg) C)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) hM0
          exact mul_le_mul hB_ge hC_ge hq0 hB0
      _ ≤ prob (roundSlicePMF V cfg) M * prob (roundSlicePMF V cfg) (A ∩ B ∩ C) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          linarith [hHarris]
      _ = prob (roundSlicePMF V cfg) (M ∩ (A ∩ B ∩ C)) := hMABC_eq.symm
      _ ≤ prob (roundSlicePMF V cfg) (JoinAt i) := prob_mono _ hsubJ
  have hExMk : deltaConst / 40 ≤ prob (roundSlicePMF V cfg) {slice | ∃ w ∈ L, mk w slice} := by
    have hcomp : {slice : RoundSlice V cfg | ∃ w ∈ L, mk w slice} =
        ({slice : RoundSlice V cfg | ∀ w ∈ L, ¬ mk w slice})ᶜ := by
      ext slice; simp
    rw [hcomp, prob_compl]
    let Pn : V → Fin (2 ^ cfg.precBits) → Prop := fun w x =>
      ¬ ((localState G cfg ρ t w).dead = false ∧
        x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t w).pShift))
    have hset : {slice : RoundSlice V cfg | ∀ w ∈ L, ¬ mk w slice} =
        {slice : RoundSlice V cfg | ∀ w ∈ L, Pn w (slice w)} := by
      ext slice
      simp only [Set.mem_ofPred_eq, mk]
      exact forall_congr' fun w => imp_congr_right fun hw =>
        not_congr (isMarked_spliceRoundOn_iff G cfg ρ S ht slice
          (hS (neighborFinset_subset_ball2 G v (hL_sub hw))))
    rw [hset, prob_roundSlicePMF_forall_mem]
    have hcoord : ∀ w ∈ L,
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | Pn w x} =
          1 - effProb G cfg ρ (t + 1) w := by
      intro w hw
      have hc : {x : Fin (2 ^ cfg.precBits) | Pn w x} =
          ({x : Fin (2 ^ cfg.precBits) |
            (localState G cfg ρ t w).dead = false ∧
              x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t w).pShift)})ᶜ := rfl
      rw [hc, prob_compl]
      congr 1
      have h1 := prob_isMarked_spliceRoundOn G cfg ρ S ht
        (hS (neighborFinset_subset_ball2 G v (hL_sub hw)))
      rw [← h1]
      have hsu : {slice : RoundSlice V cfg |
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} =
          {slice : RoundSlice V cfg |
            slice w ∈ {x : Fin (2 ^ cfg.precBits) |
              (localState G cfg ρ t w).dead = false ∧
                x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t w).pShift)}} := by
        ext slice
        exact isMarked_spliceRoundOn_iff G cfg ρ S ht slice
          (hS (neighborFinset_subset_ball2 G v (hL_sub hw)))
      rw [hsu, prob_roundSlicePMF_eval]
    rw [Finset.prod_congr rfl hcoord]
    by_cases hsum1 : ∑ w ∈ L, effProb G cfg ρ (t + 1) w ≤ 1
    · have h := half_sum_le_one_sub_prod_one_sub L (effProb G cfg ρ (t + 1))
        (fun w _ => effProb_nonneg _ _ _ _ _)
        (fun w _ => (effProb_le_half _ _ _ _ _).trans (by norm_num)) hsum1
      linarith
    · have hprod := prod_one_sub_le_exp_neg L (effProb G cfg ρ (t + 1))
        (fun w _ => (effProb_le_half _ _ _ _ _).trans (by norm_num))
      have he1 : Real.exp (-(∑ w ∈ L, effProb G cfg ρ (t + 1) w)) ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le_half
      have hd : deltaConst / 40 ≤ 1 / 2 := by rw [deltaConst_eq]; norm_num
      linarith
  have hsumJ :
      prob (roundSlicePMF V cfg) (⋃ i ∈ (Finset.univ : Finset (Fin n)), JoinAt i) =
        ∑ i : Fin n, prob (roundSlicePMF V cfg) (JoinAt i) := by
    simp_rw [prob_eq_toReal]
    rw [Cslib.Probability.PMF.toOuterMeasure_biUnion_finset _ _ hdisj,
      ENNReal.toReal_sum fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _]
  have hsumF :
      prob (roundSlicePMF V cfg) (⋃ i ∈ (Finset.univ : Finset (Fin n)), FirstMark i) =
        ∑ i : Fin n, prob (roundSlicePMF V cfg) (FirstMark i) := by
    simp_rw [prob_eq_toReal]
    rw [Cslib.Probability.PMF.toOuterMeasure_biUnion_finset _ _ hdisjF,
      ENNReal.toReal_sum fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _]
  calc (deltaConst / 40) * deltaConst ^ 2 * q_awake
      = (deltaConst ^ 2 * q_awake) * (deltaConst / 40) := by ring
    _ ≤ (deltaConst ^ 2 * q_awake) *
          prob (roundSlicePMF V cfg) {slice | ∃ w ∈ L, mk w slice} :=
        mul_le_mul_of_nonneg_left hExMk (by positivity)
    _ ≤ (deltaConst ^ 2 * q_awake) *
          prob (roundSlicePMF V cfg) (⋃ i ∈ (Finset.univ : Finset (Fin n)), FirstMark i) :=
        mul_le_mul_of_nonneg_left (prob_mono _ hUnionFirst) (by positivity)
    _ = ∑ i : Fin n, deltaConst ^ 2 * q_awake * prob (roundSlicePMF V cfg) (FirstMark i) := by
        rw [hsumF, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, prob (roundSlicePMF V cfg) (JoinAt i) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = prob (roundSlicePMF V cfg) (⋃ i ∈ (Finset.univ : Finset (Fin n)), JoinAt i) := hsumJ.symm
    _ ≤ prob (roundSlicePMF V cfg)
          {slice | ∃ w ∈ L,
            joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} :=
        prob_mono _ hUnionJoin

/-- **Claim 2.12 (`clm:good2`, `main.tex:524-529`, unconditional `L_t^*(v)` form)**:
In any Type-2 good round `t + 1` for `v` (`IsType2GoodRound G cfg ρ (t + 1) v`), unconditionally
given rounds `< t + 1` (and independent of `V \ Γ²(v)`), some neighbor `w ∈ Γ(v)` joins `I` in
round `t + 1` with probability at least `δ⁴ / 160`. -/
theorem claim_2_12_good_round_type2_uncond (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball2 G v ⊆ S)
    (hgood2 : IsType2GoodRound G cfg ρ (t + 1) v) :
    deltaConst ^ 4 / 160 ≤
      prob (roundSlicePMF V cfg)
        {slice | ∃ w ∈ G.neighborFinset v,
          joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} := by
  set H := heavyOrSleepNbrs G cfg ρ (t + 1) v
  set L := (G.neighborFinset v \ H).filter fun w => (localState G cfg ρ t w).dead = false
  have hH_sub : H ⊆ G.neighborFinset v := heavyOrSleepNbrs_subset G cfg ρ (t + 1) v
  have hL_sub : L ⊆ G.neighborFinset v :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hL_props : ∀ w ∈ L, (localState G cfg ρ t w).dead = false ∧
      degSum G cfg ρ (t + 1) w < heavyConst ∧
      sleepProb G cfg ρ (t + 1) w < 1 - deltaConst / 4 ∧
      ¬ IsSecretlyDead G cfg ρ (t + 1) w := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_sdiff] at hw
    obtain ⟨⟨hw_nbr, hw_notH⟩, hw_alive⟩ := hw
    rw [mem_heavyOrSleepNbrs] at hw_notH
    simp only [Nat.add_sub_cancel, hw_nbr, hw_alive, true_and, not_or] at hw_notH
    exact ⟨hw_alive, lt_of_not_ge hw_notH.1, lt_of_not_ge hw_notH.2.1, hw_notH.2.2⟩
  have hL_npre : ∀ w ∈ L, ¬ PreSleeping G cfg ρ (t + 1) w := by
    intro w hw hpre
    have hslp_lt := (hL_props w hw).2.2.1
    have hslp_one : sleepProb G cfg ρ (t + 1) w = 1 := by
      rw [sleepProb_eq_prob G cfg ρ ht w]
      have huniv :
          {slice : RoundSlice V cfg |
            isSleeping G cfg (spliceRound ρ ⟨t, ht⟩ slice) (t + 1) w = true} = Set.univ := by
        ext slice
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [← spliceRoundOn_univ, isSleeping_spliceRoundOn_iff G cfg ρ Finset.univ ht slice w]
        exact Or.inl hpre
      rw [huniv, prob_eq_toReal]
      have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (roundSlicePMF V cfg) Set.univ
      rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at h1
      exact h1
    rw [hslp_one] at hslp_lt
    linarith [deltaConst_pos]
  have hL_awake : ∀ w ∈ L, deltaConst / 4 ≤ prob (roundSlicePMF V cfg)
      {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} := by
    intro w hw
    have hslp_lt := (hL_props w hw).2.2.1
    have hnpre := hL_npre w hw
    have hSw : G.neighborFinset w ⊆ S :=
      (neighborFinset_subset_ball2_of_adj G ((G.mem_neighborFinset v w).mp (hL_sub hw))).trans hS
    have heq :
        {slice : RoundSlice V cfg |
          ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} =
        ({slice : RoundSlice V cfg |
          isSleeping G cfg (spliceRound ρ ⟨t, ht⟩ slice) (t + 1) w = true})ᶜ := by
      ext slice
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ← Bool.not_eq_true]
      rw [← spliceRoundOn_univ, isSleeping_spliceRoundOn_iff G cfg ρ Finset.univ ht slice w]
      simp only [hnpre, false_or]
      have hown : ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
          ownSleeping G cfg (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ slice) (t + 1) w := by
        refine ownSleeping_eq_of_nbr_rand_agree G cfg (by omega) ht w ?_ ?_
        · intro x s _ hs
          rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
            randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
        · intro u hu
          rw [randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat]
          simp only [hSw hu, Finset.mem_univ, ↓reduceIte]
      rw [hown]
    rw [heq, prob_compl]
    rw [sleepProb_eq_prob G cfg ρ ht w] at hslp_lt
    linarith
  have hL_mass : deltaConst / 20 ≤ ∑ w ∈ L, effProb G cfg ρ (t + 1) w := by
    have hsum_eq : ∑ w ∈ L, effProb G cfg ρ (t + 1) w =
        ∑ w ∈ G.neighborFinset v \ H, effProb G cfg ρ (t + 1) w := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro w hw hnot
      rw [Finset.mem_filter] at hnot
      have hd : (localState G cfg ρ t w).dead = true := by
        cases h : (localState G cfg ρ t w).dead
        · exact absurd ⟨hw, h⟩ hnot
        · rfl
      rw [effProb_eq_ite, Nat.add_sub_cancel, hd]; rfl
    rw [hsum_eq, Finset.sum_sdiff_eq_sub hH_sub, ← degSum_eq_sum]
    have hg := (isType2GoodRound_iff G cfg ρ (t + 1) v).mp hgood2
    linarith [hg.1, hg.2]
  have hscan := good_round_type2_scan_harris G cfg ρ S ht hS L hL_sub
    (fun w hw => (hL_props w hw).1) (fun w hw => (hL_props w hw).2.2.2) hL_npre
    (fun w hw => (hL_props w hw).2.1.le) (by linarith [deltaConst_pos]) hL_awake hL_mass
  have hmono : {slice : RoundSlice V cfg | ∃ w ∈ L,
      joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} ⊆
      {slice | ∃ w ∈ G.neighborFinset v,
        joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} :=
    fun _ ⟨w, hw, hj⟩ => ⟨w, hL_sub hw, hj⟩
  refine (le_trans ?_ hscan).trans (prob_mono _ hmono)
  ring_nf; exact le_rfl

/-- **Claim 2.12 (`clm:good2`, `main.tex:524-529`, exact `δ³ / 50` form)**:
Under the exact paper hypothesis where the non-heavy, non-sleeping neighbors `L ⊆ Γ(v)` satisfy
`∑_{w ∈ L} p_{t+1}(w) ≥ δ / 20`, `d_{t+1}(w) ≤ C_δ`, and each `w ∈ L` is intact (sleeps with
probability `≤ δ^5`), some neighbor of `v` joins `I` with probability at least `δ³ / 50`,
independent of `V \ Γ²(v)`. -/
theorem claim_2_12_good_round_type2 (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball2 G v ⊆ S) (L : Finset V)
    (hL_sub : L ⊆ G.neighborFinset v)
    (hL_alive : ∀ w ∈ L, (localState G cfg ρ t w).dead = false)
    (hL_notsec : ∀ w ∈ L, ¬ IsSecretlyDead G cfg ρ (t + 1) w)
    (hL_npre : ∀ w ∈ L, ¬ PreSleeping G cfg ρ (t + 1) w)
    (hL_deg : ∀ w ∈ L, degSum G cfg ρ (t + 1) w ≤ heavyConst)
    (hL_intact : ∀ w ∈ L,
      prob (roundSlicePMF V cfg)
        {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} ≤
        deltaConst ^ 5)
    (hL_mass : deltaConst / 20 ≤ ∑ w ∈ L, effProb G cfg ρ (t + 1) w) :
    deltaConst ^ 3 / 50 ≤
      prob (roundSlicePMF V cfg)
        {slice | ∃ w ∈ G.neighborFinset v,
          joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} := by
  have hawake : ∀ w ∈ L, 1 - deltaConst ^ 5 ≤ prob (roundSlicePMF V cfg)
      {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} := by
    intro w hw
    have hcomp :
        {slice : RoundSlice V cfg |
          ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} =
        ({slice : RoundSlice V cfg |
          ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true})ᶜ := by
      ext slice; simp [← Bool.not_eq_true]
    rw [hcomp, prob_compl]
    linarith [hL_intact w hw]
  have hscan := good_round_type2_scan_harris G cfg ρ S ht hS L hL_sub
    hL_alive hL_notsec hL_npre hL_deg (by rw [deltaConst_eq]; norm_num) hawake hL_mass
  have hmono : {slice : RoundSlice V cfg | ∃ w ∈ L,
      joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} ⊆
      {slice | ∃ w ∈ G.neighborFinset v,
        joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} :=
    fun _ ⟨w, hw, hj⟩ => ⟨w, hL_sub hw, hj⟩
  refine (le_trans ?_ hscan).trans (prob_mono _ hmono)
  have h50 : (4 / 5 : ℝ) ≤ 1 - deltaConst ^ 5 := by rw [deltaConst_eq]; norm_num
  have hd3 : 0 < deltaConst ^ 3 := pow_pos deltaConst_pos 3
  nlinarith

end GoodRounds

/-- **Counterexample for `clm:good1` (`main.tex:518`)**: fixing the randomness outside `Γ(v)` fixes
`ρ_1(v)` (since `v ∉ Γ(v)`). Setting `ρ_1(v) = 2^B - 1` makes `v` never mark in round `1`, so
`Pr[v joins in round 1] = 0 < δ² / 3` even though round `1` is Type-1 good. This proves the
independence claim in `clm:good1` requires `V \ Γ¹(v)` rather than `V \ Γ(v)`. -/
theorem claim_2_11_counterexample_outside_nbrhd :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (cfg : LocalConfig)
      (h0 : 0 < cfg.rounds) (ρ₀ : RandTape (Fin 2) cfg) (v : Fin 2),
      (localState G cfg ρ₀ 0 v).dead = false ∧
      (localState G cfg ρ₀ 0 v).pShift = 1 ∧
      degSum G cfg ρ₀ 1 v ≤ heavyConst ∧
      prob (roundSlicePMF (Fin 2) cfg)
        {slice | joinedInRound G cfg
          (spliceRoundOn ρ₀ (G.neighborFinset v) ⟨0, h0⟩ slice) 1 v = true} = 0 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let cfg : LocalConfig := ⟨1, 220, 1⟩
  have hB : 0 < 2 ^ cfg.precBits := by positivity
  let ρ₀ : RandTape (Fin 2) cfg := fun _ _ => ⟨2 ^ cfg.precBits - 1, by omega⟩
  refine ⟨G, inferInstance, cfg, by decide, ρ₀, 0, localState_zero_dead G cfg ρ₀ 0, ?_, ?_, ?_⟩
  · rw [localState_zero_pShift, cfg.initShift_eq]
    decide
  · have hdeg := degSum_one_le_half G cfg (fun u => by
      have : G.degree u ≤ 1 := by
        fin_cases u <;> decide
      exact this) ρ₀ 0
    rw [heavyConst_eq]
    linarith
  · have hemp :
        {slice : RoundSlice (Fin 2) cfg | joinedInRound G cfg
          (spliceRoundOn ρ₀ (G.neighborFinset 0) ⟨0, by decide⟩ slice) 1 0 = true} = ∅ := by
      ext slice
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hj
      have hmk := (joinedInRound_spec G cfg _ le_rfl hj).2.2.1
      rw [isMarked_eq_true_iff, Nat.sub_self, localState_zero_pShift] at hmk
      have hrand : randVal (spliceRoundOn ρ₀ (G.neighborFinset 0) ⟨0, by decide⟩ slice) 0 1 =
          2 ^ cfg.precBits - 1 := by
        have h1 := randVal_spliceRoundOn_eq_nat ρ₀ (G.neighborFinset 0) (by decide : 0 < cfg.rounds)
          slice 0
        have hnotmem : (0 : Fin 2) ∉ G.neighborFinset 0 := G.notMem_neighborFinset_self 0
        simp only [hnotmem, ↓reduceIte] at h1
        rw [h1, randVal_eq_of_mem ρ₀ 0 le_rfl le_rfl]
      rw [hrand] at hmk
      have hshift : cfg.initShift = 1 := by rw [cfg.initShift_eq]; decide
      have hpb : cfg.precBits = 2 := by rw [cfg.precBits_eq, hshift]; decide
      rw [hshift, hpb] at hmk
      omega
    rw [hemp, prob_eq_toReal]
    simp

end Papers.arxiv_2210_01104
