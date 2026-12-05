module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import PaperLib.Combinatorics.Digraph.ObliviousDicut
public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.DicutAlgorithms
public import Papers.arxiv_2207_07158.DicutTwoPass
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Degree Single-Pass Streaming Algorithm for `Max-DICUT`

This module completes Section 2.3 (`\label{sec:bounded-deg-alg}`, Algorithm 3) of Saxena, Singer,
Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **Algorithm 3 (`Bounded-Degree-Dicut_D`)**:
  `ScaleState`, `BoundedDegWrapState`, and genuine single-pass streaming machine
  `boundedDegWrapDet`.
- **Theorem 2.3**: `bounded_degree_dicut_theorem` achieving
  `(α_FJ - ε)`-approximation in `O(D^{3/2} √n log² n)` bits of space.
- **Theorem 1.3**: `intro_bounded_degree_dicut` (`0.483`-approx)
  and joint non-vacuity witness `dicut_algorithms_nonvacuity`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open PaperLib
open scoped BigOperators ENNReal NNReal

section BoundedDegreeAlgorithm

/-- Working state of a single parallel scale `b` of Algorithm 4 (`\label{alg:bounded-deg-alg}`,
`files/02-dicut-alg.tex:170–199`): maintains a fail flag, at most `vCap = boundedDegVertexCap`
sampled non-isolated vertices with their bounded `(outDeg, inDeg)` counters in `Fin (D + 1)`, and
at most `vCap * D` sampled induced edges in `ℋ`. -/
structure ScaleState (n D vCap : ℕ) where
  /-- Whether this scale aborted due to exceeding `vCap` tracked vertices or `vCap * D` edges. -/
  failed : Bool
  /-- Tracked non-isolated sampled vertices with exact `(outDeg, inDeg)` counters (`≤ D`). -/
  tracked : { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap }
  /-- Induced edges `(u, v)` with both endpoints sampled (`≤ vCap * D`). -/
  edges : { l : List (Fin n × Fin n) // l.length ≤ vCap * D }

private def updateTracked {n D vCap : ℕ} (v : Fin n) (isOut : Bool)
    (tr : { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap }) :
    Option { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap } :=
  if tr.1.any (fun x ↦ x.1 == v) then
    some ⟨tr.1.map fun x ↦
      if x.1 = v then
        if isOut then (x.1, capInc D x.2.1, x.2.2) else (x.1, x.2.1, capInc D x.2.2)
      else x, by simpa using tr.2⟩
  else if h : tr.1.length < vCap then
    let initD : Fin (D + 1) × Fin (D + 1) :=
      if isOut then (capInc D 0, 0) else (0, capInc D 0)
    some ⟨tr.1 ++ [(v, initD)], by simp; omega⟩
  else none

private lemma updateTracked_spec {n D vCap : ℕ} (v : Fin n) (isOut : Bool)
    (tr : { r : List (Fin n × Fin (D + 1) × Fin (D + 1)) // r.length ≤ vCap })
    (S₀ : Finset (Fin n)) (deg : ℕ)
    (hnd : (tr.1.map Prod.fst).Nodup)
    (hm : ∀ u, (∃ d, (u, d) ∈ tr.1) ↔ u ∈ S₀)
    (hltD : deg < D)
    (hv_eq : ∀ u od id, (u, (od, id)) ∈ tr.1 →
      u = v → (if isOut then od.val else id.val) = deg) :
    (updateTracked v isOut tr = none ↔ vCap < (insert v S₀).card) ∧
    ∀ t', updateTracked v isOut tr = some t' →
      (t'.1.map Prod.fst).Nodup ∧
      (∀ u, (∃ d, (u, d) ∈ t'.1) ↔ u ∈ insert v S₀) ∧
      (∀ u od id, (u, (od, id)) ∈ t'.1 →
        if u = v then
          (∃ od₀ id₀, ((v, (od₀, id₀)) ∈ tr.1 ∧
            od.val = od₀.val + (if isOut then 1 else 0) ∧
            id.val = id₀.val + (if isOut then 0 else 1))) ∨
          (v ∉ S₀ ∧ od.val = (if isOut then 1 else 0) ∧ id.val = (if isOut then 0 else 1))
        else (u, (od, id)) ∈ tr.1) := by
  have hlen_S₀ : tr.1.length = S₀.card := by
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
    congr 1; ext u; simp [List.mem_map, hm]
  have hany : tr.1.any (fun x ↦ x.1 == v) = true ↔ v ∈ S₀ := by
    simp [List.any_eq_true, ← hm]
  unfold updateTracked
  by_cases hvS : v ∈ S₀
  · rw [ite_eq_left (hany.mpr hvS), Finset.insert_eq_of_mem hvS, ← hlen_S₀]
    refine ⟨by simp [not_lt_of_ge tr.2], fun t' ht' ↦ ?_⟩
    injection ht' with ht'
    subst ht'
    have hmap_fst : (List.map (fun x : Fin n × Fin (D + 1) × Fin (D + 1) ↦
        if x.1 = v then if isOut then (x.1, capInc D x.2.1, x.2.2)
        else (x.1, x.2.1, capInc D x.2.2) else x) tr.1).map Prod.fst =
        tr.1.map Prod.fst := by
      rw [List.map_map]; refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply]; split_ifs <;> rfl
    have hmf : ∀ (R : List (Fin n × Fin (D + 1) × Fin (D + 1))) (u : Fin n),
        (∃ d, (u, d) ∈ R) ↔ u ∈ R.map Prod.fst := fun R u ↦ by simp [List.mem_map]
    refine ⟨hmap_fst.symm ▸ hnd, fun u ↦ ?_, fun u od id hmem' ↦ ?_⟩
    · rw [← hm u, hmf, hmf, hmap_fst]
    · obtain ⟨⟨u₀, od₀, id₀⟩, htr₀, hEq⟩ := List.mem_map.mp hmem'
      by_cases huv : u₀ = v
      · subst huv
        have hv0 := hv_eq u₀ od₀ id₀ htr₀ rfl
        cases isOut <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hEq hv0
        · rcases hEq with ⟨rfl, rfl, rfl⟩
          simp only [↓reduceIte, Bool.false_eq_true, capInc_val (hv0 ▸ hltD)]
          exact Or.inl ⟨od₀, id₀, htr₀, rfl, rfl⟩
        · rcases hEq with ⟨rfl, rfl, rfl⟩
          simp only [↓reduceIte, capInc_val (hv0 ▸ hltD)]
          exact Or.inl ⟨od₀, id₀, htr₀, rfl, rfl⟩
      · simp only [huv, ↓reduceIte, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        simp [huv, htr₀]
  · rw [ite_eq_right (mt hany.mp hvS), Finset.card_insert_of_notMem hvS, ← hlen_S₀]
    have hD_pos : 0 < D := by omega
    by_cases hlt : tr.1.length < vCap
    · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff, not_lt]
      refine ⟨by omega, fun t' ht' ↦ ?_⟩
      injection ht' with ht'
      subst ht'
      refine ⟨?_, fun u ↦ ?_, fun u od id hmem' ↦ ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd, by simp, fun a ha b hb hEq ↦ ?_⟩
        simp only [List.map_singleton, List.mem_singleton] at hb
        subst hb; subst hEq
        obtain ⟨⟨u₀, d₀⟩, hmem₀, hEq₀⟩ := List.mem_map.mp ha
        dsimp only at hEq₀; subst hEq₀
        exact hvS ((hm u₀).mp ⟨d₀, hmem₀⟩)
      · simp only [List.mem_append, List.mem_singleton, Finset.mem_insert, ← hm u]
        constructor
        · rintro ⟨d, hd | hEq⟩
          · exact Or.inr ⟨d, hd⟩
          · exact Or.inl (congrArg Prod.fst hEq)
        · rintro (rfl | ⟨d, hd⟩)
          · exact ⟨_, Or.inr rfl⟩
          · exact ⟨d, Or.inl hd⟩
      · rcases List.mem_append.mp hmem' with hold | hnew
        · have hne : u ≠ v := fun h ↦ hvS ((hm v).mp ⟨(od, id), h ▸ hold⟩)
          simp [hne, hold]
        · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
          rcases hnew with ⟨rfl, hdEq⟩
          cases isOut <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hdEq
          · rcases hdEq with ⟨rfl, rfl⟩
            simp [hvS, capInc_val (show (0 : Fin (D + 1)).val < D from hD_pos)]
          · rcases hdEq with ⟨rfl, rfl⟩
            simp [hvS, capInc_val (show (0 : Fin (D + 1)).val < D from hD_pos)]
    · simp only [hlt, ↓reduceDIte, true_iff, reduceCtorEq, IsEmpty.forall_iff, implies_true,
        and_true]
      have := tr.2; omega

private def stepScale {n D b : ℕ} (C₁ : ℝ) (π : Fin n → Fin (2 ^ b))
    (st : ScaleState n D (boundedDegVertexCap n (boundedDegThreshold C₁ D (2 ^ b)) (2 ^ b)))
    (e : Fin n × Fin n) :
    ScaleState n D (boundedDegVertexCap n (boundedDegThreshold C₁ D (2 ^ b)) (2 ^ b)) :=
  let s := boundedDegThreshold C₁ D (2 ^ b)
  let vCap := boundedDegVertexCap n s (2 ^ b)
  if st.failed then st
  else
    let tr1 : Option { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap } :=
      if (π e.1).val < s then updateTracked e.1 true st.tracked else some st.tracked
    let tr2 : Option { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap } :=
      tr1.bind fun t1 ↦ if (π e.2).val < s then updateTracked e.2 false t1 else some t1
    match tr2 with
    | none => { st with failed := true }
    | some t2 =>
      if (π e.1).val < s ∧ (π e.2).val < s then
        if he : st.edges.1.length < vCap * D then
          { failed := false, tracked := t2, edges := ⟨st.edges.1 ++ [e], by simp; omega⟩ }
        else { st with failed := true }
      else { st with tracked := t2 }

private lemma stepScale_correct {n D b ℓ : ℕ} (C₁ : ℝ) (π : Fin n → Fin (2 ^ b))
    (E : List (Fin n × Fin n)) (hE : IsLoopless E) (hdeg : HasMaxDegree E D)
    (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t)
    (hm_lo : 2 ^ b ≤ E.length) (hm_hi : E.length < 2 * 2 ^ b) :
    let s := boundedDegThreshold C₁ D (2 ^ b)
    let vCap := boundedDegVertexCap n s (2 ^ b)
    let initSt : ScaleState n D vCap := ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩
    let finSt := E.foldl (stepScale C₁ π) initSt
    let evalScale : Option (Fin ℓ → Fin ℓ → ℝ) :=
      if finSt.failed then none
      else
        let lookupBias (v : Fin n) : ℝ :=
          match finSt.tracked.1.find? (fun x ↦ x.1 == v) with
          | none => 0
          | some (_, od, id) => ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))
        let p : ℝ := (s : ℝ) / ((2 ^ b : ℕ) : ℝ)
        some fun i j ↦
          (((finSt.edges.1.filter fun e ↦
            decide (Dicut.biasBucket t ht (lookupBias e.1) = i ∧
              Dicut.biasBucket t ht (lookupBias e.2) = j)).length : ℝ) / p ^ 2)
    evalScale = boundedDegEstimate E t ht b s π := by
  classical
  intro s vCap initSt finSt evalScale
  -- Invariant on every prefix `l` of `E` with `HasMaxDegree l D` and `IsLoopless l`.
  have hinv : ∀ l : List (Fin n × Fin n), IsLoopless l → HasMaxDegree l D →
      let st := l.foldl (stepScale C₁ π) initSt
      let S_l := Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg l v ∧ (π v).val < s
      (st.failed = true ↔ vCap < S_l.card) ∧
      (st.failed = false →
        (st.tracked.1.map Prod.fst).Nodup ∧
        (∀ v : Fin n, (∃ d, (v, d) ∈ st.tracked.1) ↔ v ∈ S_l) ∧
        (∀ v od id, (v, (od, id)) ∈ st.tracked.1 →
          od.val = Dicut.outDeg l v ∧ id.val = Dicut.inDeg l v) ∧
        st.edges.1 = l.filter (fun e ↦ decide ((π e.1).val < s ∧ (π e.2).val < s))) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨by simp [initSt], fun _ ↦ ⟨List.nodup_nil, ?_, by simp [initSt], rfl⟩⟩
      intro v; simp [initSt]
    | append_singleton l e ih =>
      intro hl_loop hl_deg
      have hl_loop' : IsLoopless l := fun a ha ↦ hl_loop a (List.mem_append_left _ ha)
      have he_ne : e.1 ≠ e.2 := hl_loop e (List.mem_append_right _ (List.mem_singleton_self e))
      have hout_app : ∀ v, Dicut.outDeg (l ++ [e]) v =
          Dicut.outDeg l v + if e.1 = v then 1 else 0 := fun v ↦ by
        by_cases hv : e.1 = v <;> simp [Dicut.outDeg_eq_length_filter, List.filter_append, hv]
      have hin_app : ∀ v, Dicut.inDeg (l ++ [e]) v =
          Dicut.inDeg l v + if e.2 = v then 1 else 0 := fun v ↦ by
        by_cases hv : e.2 = v <;> simp [Dicut.inDeg_eq_length_filter, List.filter_append, hv]
      have htot_mono : ∀ v, Dicut.totalDeg l v ≤ Dicut.totalDeg (l ++ [e]) v := fun v ↦ by
        simp only [Dicut.totalDeg_eq_add, hout_app, hin_app]; omega
      have hl_deg' : HasMaxDegree l D := fun v ↦ (htot_mono v).trans (hl_deg v)
      obtain ⟨hfail_iff, hok⟩ := ih hl_loop' hl_deg'
      set st := l.foldl (stepScale C₁ π) initSt
      let S_old := Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg l v ∧ (π v).val < s
      let S_new := Finset.univ.filter fun v : Fin n ↦
        0 < Dicut.totalDeg (l ++ [e]) v ∧ (π v).val < s
      have hS_sub : S_old ⊆ S_new := fun v hv ↦ by
        obtain ⟨hd, hp⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hd (htot_mono v), hp⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hstf : st.failed
      · obtain ⟨hnodup, hmem, hvals, hedges⟩ := hok hstf
        have hupd := fun (v : Fin n) (isOut : Bool)
            (tr : { r : List (Fin n × Fin (D + 1) × Fin (D + 1)) // r.length ≤ vCap })
            (S₀ : Finset (Fin n)) hnd hm hltD hv_eq ↦
          updateTracked_spec v isOut tr S₀ (if isOut then Dicut.outDeg l v else Dicut.inDeg l v)
            hnd hm hltD hv_eq
        have hS_new_eq : S_new =
            (if (π e.2).val < s then insert e.2 else id)
              ((if (π e.1).val < s then insert e.1 else id) S_old) := by
          have hmem_iff : ∀ (a : Fin n) (A : Finset (Fin n)) (v : Fin n),
              v ∈ (if (π a).val < s then insert a else id) A ↔
                (v = a ∧ (π a).val < s) ∨ v ∈ A := fun a A v ↦ by
            by_cases ha : (π a).val < s <;> simp [ha]
          ext v
          simp only [hmem_iff, S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and,
            Dicut.totalDeg_eq_add, hout_app, hin_app]
          constructor
          · rintro ⟨hd, hp⟩
            by_cases hv2 : v = e.2
            · exact Or.inl ⟨hv2, hv2 ▸ hp⟩
            · by_cases hv1 : v = e.1
              · exact Or.inr (Or.inl ⟨hv1, hv1 ▸ hp⟩)
              · simp only [Ne.symm hv1, Ne.symm hv2, ↓reduceIte, add_zero] at hd
                exact Or.inr (Or.inr ⟨hd, hp⟩)
          · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨hd, hp⟩)
            · exact ⟨by simp, hp⟩
            · exact ⟨by simp, hp⟩
            · exact ⟨by omega, hp⟩
        have he1_out_lt : Dicut.outDeg l e.1 < D := by
          have h := hl_deg e.1
          simp only [Dicut.totalDeg_eq_add, hout_app, hin_app, ↓reduceIte, he_ne.symm] at h; omega
        have he2_in_lt : Dicut.inDeg l e.2 < D := by
          have h := hl_deg e.2
          simp only [Dicut.totalDeg_eq_add, hout_app, hin_app, ↓reduceIte, he_ne] at h; omega
        -- Edges bound: when `S_new.card ≤ vCap`, `(edges ++ [e]).length ≤ S_new.card * D ≤ vCap *
        -- D`!
        have hedges_lt : (π e.1).val < s ∧ (π e.2).val < s → S_new.card ≤ vCap →
            st.edges.1.length < vCap * D := fun ⟨hp1, _⟩ hScap ↦ by
          let E_new := (l ++ [e]).filter fun a ↦ decide ((π a.1).val < s ∧ (π a.2).val < s)
          have hlen_add : E_new.length = st.edges.1.length + 1 := by
            simp [E_new, List.filter_append, hedges, hp1, ‹(π e.2).val < s›]
          have hle_sum : E_new.length ≤ ∑ v ∈ S_new, Dicut.outDeg (l ++ [e]) v := by
            let pSub (a : Fin n × Fin n) : Bool := decide (a.1 ∈ S_new)
            have hcount_sub : ((l ++ [e]).filter pSub).length =
                ∑ v ∈ S_new, Dicut.outDeg (l ++ [e]) v := by
              have hgen : ∀ R : List (Fin n × Fin n),
                  (R.filter pSub).length = ∑ v ∈ S_new, Dicut.outDeg R v := fun R ↦ by
                induction R with
                | nil => simp
                | cons a tl ihr =>
                  simp_rw [Dicut.outDeg_cons, Finset.sum_add_distrib, ← ihr, List.filter_cons]
                  by_cases ha : a.1 ∈ S_new <;> simp [pSub, ha, add_comm]
              exact hgen (l ++ [e])
            rw [← hcount_sub]
            have hle_filt : ∀ (R : List (Fin n × Fin n)),
                (∀ a ∈ R, (π a.1).val < s ∧ (π a.2).val < s → a.1 ∈ S_new) →
                (R.filter fun a ↦ decide ((π a.1).val < s ∧ (π a.2).val < s)).length ≤
                  (R.filter pSub).length := fun R hR ↦ by
              induction R with
              | nil => simp
              | cons a tl ihr =>
                simp only [List.filter_cons]
                have htl := ihr fun b hb ↦ hR b (List.mem_cons_of_mem a hb)
                by_cases ha : (π a.1).val < s ∧ (π a.2).val < s
                · have haS := hR a List.mem_cons_self ha
                  simp [ha, pSub, haS]; omega
                · rw [ite_eq_right (by simp [ha])]
                  cases pSub a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
                    omega
            exact hle_filt (l ++ [e]) fun a ha ⟨ha1, _⟩ ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Dicut.totalDeg_pos_of_mem_left ha, ha1⟩
          have hsum_D : ∑ v ∈ S_new, Dicut.outDeg (l ++ [e]) v ≤ vCap * D := by
            calc ∑ v ∈ S_new, Dicut.outDeg (l ++ [e]) v
                ≤ ∑ _v ∈ S_new, D := Finset.sum_le_sum fun v _ ↦
                  (Nat.le_add_right _ _).trans ((Dicut.totalDeg_eq_add (l ++ [e]) v) ▸ hl_deg v)
              _ = S_new.card * D := by simp
              _ ≤ vCap * D := Nat.mul_le_mul_right D hScap
          omega
        -- Combine step 1 (`e.1`) and step 2 (`e.2`).
        let S₁ := (if (π e.1).val < s then insert e.1 else id) S_old
        have hstep1 :
            let tr1 :=
              if (π e.1).val < s then updateTracked e.1 true st.tracked else some st.tracked
            (tr1 = none ↔ vCap < S₁.card) ∧
            ∀ t1, tr1 = some t1 →
              (t1.1.map Prod.fst).Nodup ∧
              (∀ u, (∃ d, (u, d) ∈ t1.1) ↔ u ∈ S₁) ∧
              (∀ u od id, (u, (od, id)) ∈ t1.1 →
                od.val = Dicut.outDeg (l ++ [e]) u ∧ id.val = Dicut.inDeg l u) := by
          intro tr1
          by_cases hp1 : (π e.1).val < s
          · obtain ⟨hnone, hsome⟩ := hupd e.1 true st.tracked S_old hnodup hmem he1_out_lt
              (fun u od id hu huv ↦ by subst huv; exact (hvals _ _ _ hu).1)
            simp only [tr1, S₁, hp1, ↓reduceIte]
            refine ⟨hnone, fun t1 ht1 ↦ ?_⟩
            obtain ⟨hnd1, hm1, hv1⟩ := hsome t1 ht1
            refine ⟨hnd1, hm1, fun u od id hu ↦ ?_⟩
            have h := hv1 u od id hu
            by_cases hue : u = e.1
            · subst hue; simp only [↓reduceIte] at h
              rcases h with ⟨od₀, id₀, h0, hod, hid⟩ | ⟨hu_not, hod, hid⟩
              · obtain ⟨ho0, hi0⟩ := hvals _ _ _ h0
                simp [hout_app, hod, hid, ho0, hi0]
              · have hdeg0 : Dicut.totalDeg l e.1 = 0 := by
                  by_contra hnz
                  exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Nat.pos_of_ne_zero hnz, hp1⟩)
                have ho0 : Dicut.outDeg l e.1 = 0 := by
                  rw [Dicut.totalDeg_eq_add] at hdeg0; omega
                have hi0 : Dicut.inDeg l e.1 = 0 := by
                  rw [Dicut.totalDeg_eq_add] at hdeg0; omega
                simp [hout_app, hod, hid, ho0, hi0]
            · simp only [hue, ↓reduceIte] at h
              obtain ⟨ho0, hi0⟩ := hvals _ _ _ h
              simp [hout_app, Ne.symm hue, ho0, hi0]
          · simp only [tr1, S₁, hp1, ↓reduceIte, id_eq]
            refine ⟨by simp [show ¬ vCap < S_old.card by rw [← hfail_iff, hstf]; decide],
              fun t1 ht1 ↦ ?_⟩
            injection ht1 with ht1; subst ht1
            refine ⟨hnodup, hmem, fun u od id hu ↦ ?_⟩
            have hue : e.1 ≠ u := fun h ↦ hp1 (h ▸ (Finset.mem_filter.mp ((hmem u).mp ⟨_, hu⟩)).2.2)
            obtain ⟨ho0, hi0⟩ := hvals u od id hu
            simp [hout_app, hue, ho0, hi0]
        obtain ⟨h1_none, h1_some⟩ := hstep1
        set tr1 := if (π e.1).val < s then updateTracked e.1 true st.tracked else some st.tracked
        have hss : stepScale C₁ π st e =
            match (tr1.bind fun t1 ↦
              if (π e.2).val < s then updateTracked e.2 false t1 else some t1) with
            | none => { st with failed := true }
            | some t2 =>
              if (π e.1).val < s ∧ (π e.2).val < s then
                if he : st.edges.1.length < vCap * D then
                  { failed := false, tracked := t2,
                    edges := ⟨st.edges.1 ++ [e], by simp; omega⟩ }
                else { st with failed := true }
              else { st with tracked := t2 } := by
          unfold stepScale; dsimp only; rw [ite_eq_right (hstf ▸ Bool.false_ne_true)]
          cases (tr1.bind fun t1 ↦
            if (π e.2).val < s then updateTracked e.2 false t1 else some t1) with
          | none => rfl
          | some t2 => rfl
        dsimp only
        rw [hss]
        -- Case split on `tr1`
        cases htr1 : tr1 with
        | none =>
          have hgt1 : vCap < S₁.card := h1_none.mp htr1
          have hS1_sub : S₁ ⊆ S_new := by
            rw [hS_new_eq]; by_cases h2 : (π e.2).val < s <;> simp [S₁, h2, Finset.subset_insert]
          have hgt2 : vCap < S_new.card := lt_of_lt_of_le hgt1 (Finset.card_le_card hS1_sub)
          exact ⟨⟨fun _ ↦ hgt2, fun _ ↦ rfl⟩, fun hf ↦ by simp at hf⟩
        | some t1 =>
          obtain ⟨hnd1, hm1, hv1⟩ := h1_some t1 htr1
          have hstep2 :
              let tr2 := if (π e.2).val < s then updateTracked e.2 false t1 else some t1
              (tr2 = none ↔ vCap < S_new.card) ∧
              ∀ t2, tr2 = some t2 →
                (t2.1.map Prod.fst).Nodup ∧
                (∀ u, (∃ d, (u, d) ∈ t2.1) ↔ u ∈ S_new) ∧
                (∀ u od id, (u, (od, id)) ∈ t2.1 →
                  od.val = Dicut.outDeg (l ++ [e]) u ∧ id.val = Dicut.inDeg (l ++ [e]) u) := by
            intro tr2
            by_cases hp2 : (π e.2).val < s
            · obtain ⟨hnone, hsome⟩ := hupd e.2 false t1 S₁ hnd1 hm1 he2_in_lt
                (fun u od id hu huv ↦ by subst huv; exact (hv1 _ _ _ hu).2)
              have hSn : insert e.2 S₁ = S_new := by rw [hS_new_eq]; simp [S₁, hp2]
              simp only [tr2, hp2, ↓reduceIte, hSn] at hnone hsome ⊢
              refine ⟨hnone, fun t2 ht2 ↦ ?_⟩
              obtain ⟨hnd2, hm2, hv2⟩ := hsome t2 ht2
              refine ⟨hnd2, hm2, fun u od id hu ↦ ?_⟩
              have h := hv2 u od id hu
              by_cases hue : u = e.2
              · subst hue; simp only [↓reduceIte] at h
                rcases h with ⟨od₀, id₀, h0, hod, hid⟩ | ⟨hnotS1, hod, hid⟩
                · obtain ⟨ho0, hi0⟩ := hv1 _ _ _ h0
                  simp [hin_app, hod, hid, ho0, hi0]
                · have hnotSold : e.2 ∉ S_old := fun hs0 ↦ hnotS1 (by
                    by_cases h1 : (π e.1).val < s
                    · simp [S₁, h1, hs0]
                    · simp [S₁, h1, hs0])
                  have hdeg0 : Dicut.totalDeg l e.2 = 0 := by
                    by_contra hnz
                    exact hnotSold (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Nat.pos_of_ne_zero hnz, hp2⟩)
                  have ho0 : Dicut.outDeg l e.2 = 0 := by
                    rw [Dicut.totalDeg_eq_add] at hdeg0; omega
                  have hi0 : Dicut.inDeg l e.2 = 0 := by
                    rw [Dicut.totalDeg_eq_add] at hdeg0; omega
                  simp [hout_app, he_ne, hin_app, hod, hid, ho0, hi0]
              · simp only [hue, ↓reduceIte] at h
                obtain ⟨ho0, hi0⟩ := hv1 _ _ _ h
                simp [hin_app, Ne.symm hue, ho0, hi0]
            · have hSn : S₁ = S_new := by rw [hS_new_eq]; simp [S₁, hp2]
              have hle1 : S₁.card ≤ vCap := not_lt.mp (mt h1_none.mpr (by simp [htr1]))
              simp only [tr2, hp2, ↓reduceIte, ← hSn]
              refine ⟨by simp [not_lt_of_ge hle1], fun t2 ht2 ↦ ?_⟩
              injection ht2 with ht2; subst ht2
              refine ⟨hnd1, hm1, fun u od id hu ↦ ?_⟩
              have hue : e.2 ≠ u := fun h ↦ hp2 <| by
                subst h
                have huS : e.2 ∈ S_new := hSn ▸ (hm1 e.2).mp ⟨_, hu⟩
                exact (Finset.mem_filter.mp huS).2.2
              obtain ⟨ho0, hi0⟩ := hv1 u od id hu
              simp [hin_app, hue, ho0, hi0]
          obtain ⟨h2_none, h2_some⟩ := hstep2
          cases htr2 : (if (π e.2).val < s then updateTracked e.2 false t1 else some t1) with
          | none =>
            have hgt := h2_none.mp htr2
            simp only [Option.bind_some, htr2]
            exact ⟨⟨fun _ ↦ hgt, fun _ ↦ trivial⟩, fun hf ↦ by cases hf⟩
          | some t2 =>
            obtain ⟨hnd2, hm2, hv2⟩ := h2_some t2 htr2
            have hle_cap : S_new.card ≤ vCap := not_lt.mp (mt h2_none.mpr (by simp [htr2]))
            simp only [Option.bind_some, htr2]
            by_cases hboth : (π e.1).val < s ∧ (π e.2).val < s
            · have hlt_e := hedges_lt hboth hle_cap
              rw [ite_eq_left hboth, dite_eq_left hlt_e]
              exact ⟨⟨fun hf ↦ (Bool.false_ne_true hf).elim,
                  fun hlt ↦ absurd hlt (not_lt_of_ge hle_cap)⟩,
                fun _ ↦ ⟨hnd2, hm2, hv2, by simp [List.filter_append, hedges, hboth]⟩⟩
            · rw [ite_eq_right hboth]
              exact ⟨⟨fun hf ↦ (Bool.false_ne_true (hstf.symm.trans hf)).elim,
                  fun hlt ↦ absurd hlt (not_lt_of_ge hle_cap)⟩,
                fun _ ↦ ⟨hnd2, hm2, hv2, by simp [List.filter_append, hedges, hboth]⟩⟩
      · have hgt : vCap < S_new.card :=
          lt_of_lt_of_le (hfail_iff.mp hstf) (Finset.card_le_card hS_sub)
        have hstep_f : (stepScale C₁ π st e).failed = true := by
          unfold stepScale; simp [hstf]
        exact ⟨by rw [hstep_f]; exact ⟨fun _ ↦ hgt, fun _ ↦ rfl⟩,
          fun hf ↦ by rw [hstep_f] at hf; cases hf⟩
  obtain ⟨hfail_iff, hok⟩ := hinv E hE hdeg
  dsimp only [evalScale]
  rw [boundedDegEstimate_eq_ite]
  have hrange : ¬ (E.length < 2 ^ b ∨ 2 * 2 ^ b ≤ E.length) := by omega
  cases hff : finSt.failed
  · have hle : ¬ vCap < (Finset.univ.filter fun v : Fin n ↦
        0 < Dicut.totalDeg E v ∧ (π v).val < s).card :=
      mt hfail_iff.mpr (by simp [finSt, hff])
    have hcond : ¬ (vCap < (Finset.univ.filter fun v : Fin n ↦
        0 < Dicut.totalDeg E v ∧ (π v).val < s).card ∨ E.length < 2 ^ b ∨ 2 * 2 ^ b ≤ E.length) :=
      by tauto
    rw [ite_eq_right hcond, ite_eq_right Bool.false_ne_true]
    obtain ⟨_, hmem, hvals, hedges⟩ := hok hff
    congr 1; funext i j; congr 2
    rw [hedges, subDensityMatrix_eq_length_filter]
    congr 1
    refine List.filter_congr fun e he ↦ ?_
    have ⟨heE, hboth⟩ := List.mem_filter.mp he
    simp only [decide_eq_true_eq] at hboth
    have hlookup : ∀ v : Fin n, 0 < Dicut.totalDeg E v → (π v).val < s →
        (match finSt.tracked.1.find? (fun x ↦ x.1 == v) with
         | none => (0 : ℝ)
         | some (_, od, id) => ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))) =
        Dicut.bias E v := fun v hdv hpv ↦ by
      have hvS : v ∈ Finset.univ.filter (fun u ↦ 0 < Dicut.totalDeg E u ∧ (π u).val < s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv, hpv⟩
      obtain ⟨d, hd⟩ := (hmem v).mpr hvS
      cases hfind : finSt.tracked.1.find? (fun x ↦ x.1 == v) with
      | none =>
        have := (List.find?_eq_none.mp hfind) (v, d) hd
        simp at this
      | some x =>
        have hx_mem := List.mem_of_find?_eq_some hfind
        have hx_eq : x.1 = v := by simpa using List.find?_some hfind
        rcases x with ⟨u, od, id⟩
        dsimp at hx_eq; subst hx_eq
        obtain ⟨ho, hi⟩ := hvals u od id hx_mem
        simp [ho, hi, Dicut.bias_eq_div]
    simp only [hlookup e.1 (Dicut.totalDeg_pos_of_mem_left heE) hboth.1,
      hlookup e.2 (Dicut.totalDeg_pos_of_mem_right heE) hboth.2]
  · have hgt : vCap < (Finset.univ.filter fun v : Fin n ↦
        0 < Dicut.totalDeg E v ∧ (π v).val < s).card := hfail_iff.mp hff
    rw [ite_eq_left (Or.inl hgt), ite_eq_left rfl]

/-- Bit-length bound on a single scale `b`: `boundedDegVertexCap n s (2^b) ≤ 10 ⌈C₁⌉ √(D n)`. -/
private lemma boundedDegVertexCap_le (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (n D b : ℕ) :
    (boundedDegVertexCap n (boundedDegThreshold C₁ D (2 ^ b)) (2 ^ b) : ℝ) ≤
      10 * C₁ * Real.sqrt ((D * n : ℕ) : ℝ) := by
  set mHat : ℕ := 2 ^ b
  set s : ℕ := boundedDegThreshold C₁ D mHat
  have hmH : (0 : ℝ) < mHat := by positivity
  have hs_le : (s : ℝ) ≤ C₁ * Real.sqrt ((D * mHat : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg hC₁ (Real.sqrt_nonneg _))
  have hcap_le : (boundedDegVertexCap n s mHat : ℝ) ≤
      (5 * (s : ℝ) * ((min n (4 * mHat) : ℕ) : ℝ)) / (mHat : ℝ) := by
    rw [boundedDegVertexCap_eq_div, le_div_iff₀ hmH]
    have hmd : (mHat : ℝ) * ((5 * s * min n (4 * mHat) / mHat : ℕ) : ℝ) ≤
        ((5 * s * min n (4 * mHat) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_le (5 * s * min n (4 * mHat)) mHat
    rw [mul_comm]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmd
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmin_ratio :
      ((min n (4 * mHat) : ℕ) : ℝ) / Real.sqrt (mHat : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    by_cases hnm : n ≤ 4 * mHat
    · rw [Nat.min_eq_left hnm, div_le_iff₀ (Real.sqrt_pos.mpr hmH)]
      have hnr : (n : ℝ) ≤ 4 * (mHat : ℝ) := by exact_mod_cast hnm
      calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
        _ ≤ Real.sqrt ((n : ℝ) * (4 * (mHat : ℝ))) :=
            Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        _ = 2 * Real.sqrt (n : ℝ) * Real.sqrt (mHat : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (by norm_num), hsq4]; ring
    · have hmn : 4 * mHat ≤ n := by omega
      rw [Nat.min_eq_right hmn, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (Real.sqrt_pos.mpr hmH)]
      have hmr : 4 * (mHat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hsq : Real.sqrt (4 * (mHat : ℝ)) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmr
      rw [Real.sqrt_mul (by norm_num), hsq4] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (mHat : ℝ))
      rw [mul_assoc, Real.mul_self_sqrt hmH.le] at hmul
      linarith
  refine hcap_le.trans ?_
  calc (5 * (s : ℝ) * ((min n (4 * mHat) : ℕ) : ℝ)) / (mHat : ℝ)
      ≤ (5 * (C₁ * Real.sqrt ((D * mHat : ℕ) : ℝ)) *
          ((min n (4 * mHat) : ℕ) : ℝ)) / (mHat : ℝ) :=
        div_le_div_of_nonneg_right (by gcongr) hmH.le
    _ = 5 * C₁ * Real.sqrt (D : ℝ) * (((min n (4 * mHat) : ℕ) : ℝ) / Real.sqrt (mHat : ℝ)) := by
        have hsq_ne : Real.sqrt (mHat : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmH).ne'
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg D)]
        field_simp [hmH.ne', hsq_ne]
        rw [Real.sq_sqrt hmH.le]; ring
    _ ≤ 5 * C₁ * Real.sqrt (D : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_ratio (by positivity)
    _ = 10 * C₁ * Real.sqrt ((D * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg D)]; ring

/-- Finite type instance for lists of length at most `k` over a finite alphabet. -/
local instance instFintypeBoundedList {α : Type*} [Fintype α] (k : ℕ) :
    Fintype { l : List α // l.length ≤ k } :=
  Fintype.ofInjective
    (fun (l : { l : List α // l.length ≤ k }) (i : Fin k) ↦ l.1[i.val]?)
    (fun l₁ l₂ hEq ↦ Subtype.ext <| List.ext_getElem? fun i ↦
      if hi : i < k then congrFun hEq ⟨i, hi⟩
      else by
        have := l₁.2; have := l₂.2
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

/-- Finite type instance for a single-scale streaming state `ScaleState n D vCap`. -/
local instance instFintypeScaleState (n D vCap : ℕ) : Fintype (ScaleState n D vCap) :=
  Fintype.ofEquiv
    (Bool × { l : List (Fin n × Fin (D + 1) × Fin (D + 1)) // l.length ≤ vCap } ×
      { l : List (Fin n × Fin n) // l.length ≤ vCap * D })
    { toFun := fun ⟨f, t, e⟩ ↦ ⟨f, t, e⟩
      invFun := fun s ↦ (s.failed, s.tracked, s.edges)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Full working state of **Algorithm 3 (`Bounded-Degree-Dicut_D`)**
(`\label{alg:bounded-degree-alg-wrap}`, `files/02-dicut-alg.tex:149–167`): tracks edge count
`count ≤ M`, stores the first `mSmall = ⌈2 C₁² D⌉` edges for exact output on sparse graphs, and
runs `B + 1` parallel instances of `ScaleState` for `b ∈ {0, ..., B}` (`B = Nat.log 2 M`). -/
structure BoundedDegWrapState (C₁ : ℝ) (n D M mSmall : ℕ) where
  /-- Edge count (`≤ M`). -/
  count : Fin (M + 1)
  /-- Buffer of the first `min m mSmall` edges. -/
  buf : { l : List (Fin n × Fin n) // l.length ≤ mSmall }
  /-- Parallel instances of Algorithm 4 for `b : Fin (Nat.log 2 M + 1)`. -/
  scales : ∀ b : Fin (Nat.log 2 M + 1),
    ScaleState n D (boundedDegVertexCap n (boundedDegThreshold C₁ D (2 ^ b.val)) (2 ^ b.val))

/-- Finite type instance for the full multi-scale wrapper state `BoundedDegWrapState`. -/
local instance instFintypeBoundedDegWrapState (C₁ : ℝ) (n D M mSmall : ℕ) :
    Fintype (BoundedDegWrapState C₁ n D M mSmall) :=
  Fintype.ofEquiv
    (Fin (M + 1) × { l : List (Fin n × Fin n) // l.length ≤ mSmall } ×
      (∀ b : Fin (Nat.log 2 M + 1),
        ScaleState n D
          (boundedDegVertexCap n (boundedDegThreshold C₁ D (2 ^ b.val)) (2 ^ b.val))))
    { toFun := fun ⟨c, bf, sc⟩ ↦ ⟨c, bf, sc⟩
      invFun := fun s ↦ (s.count, s.buf, s.scales)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Seed tuple picking one independent `GF(2^r)` `4`-wise independent hash seed per scale `b`. -/
abbrev BoundedDegSeeds (n M : ℕ) : Type :=
  ∀ b : Fin (Nat.log 2 M + 1), Fin 4 → GaloisField 2 (max b.val (Nat.clog 2 n))

/-- Genuine single-pass `Cslib.Streaming.Algorithm` implementing Algorithm 3
(`Bounded-Degree-Dicut_D`, `files/02-dicut-alg.tex:149–167`)
for a fixed seed vector `seeds : BoundedDegSeeds n M`. Note the hash seed itself occupies only
`O(log² n)` bits and is also counted explicitly in the space bound of Theorem 2.3. -/
def boundedDegWrapDet (ε : ℝ) (n D M : ℕ) (seeds : BoundedDegSeeds n M) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let C₁ : ℝ := boundedDegConst Dicut.fjBuckets ε'
    let mSmall : ℕ := ⌈2 * C₁ ^ 2 * (D : ℝ)⌉₊
    Cslib.Streaming.Algorithm (BoundedDegWrapState C₁ n D M mSmall) (Fin n × Fin n) ℝ :=
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  let C₁ : ℝ := boundedDegConst Dicut.fjBuckets ε'
  let mSmall : ℕ := ⌈2 * C₁ ^ 2 * (D : ℝ)⌉₊
  let ht := Dicut.fjThresholds_isBiasThresholds
  { init :=
      { count := 0
        buf := ⟨[], Nat.zero_le _⟩
        scales := fun _ ↦ ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ }
    update := fun st e ↦
      { count := capInc M st.count
        buf := if h : st.buf.1.length < mSmall then ⟨st.buf.1 ++ [e], by simp; omega⟩ else st.buf
        scales := fun b ↦
          stepScale C₁ (BinaryGaloisHash.binaryGaloisHash 4 n b.val (seeds b)) (st.scales b) e }
    output := fun st ↦
      let m := st.count.val
      if m < mSmall then
        dicutSnapshotOutput ε m
          (fun i j ↦ (Dicut.densityMatrix st.buf.1 Dicut.fjThresholds ht i j : ℝ))
      else
        let bHat : ℕ := Nat.log 2 m
        if hb : bHat < Nat.log 2 M + 1 then
          let sc := st.scales ⟨bHat, hb⟩
          if sc.failed then 0
          else
            let s := boundedDegThreshold C₁ D (2 ^ bHat)
            let p : ℝ := (s : ℝ) / ((2 ^ bHat : ℕ) : ℝ)
            let lookupBias (v : Fin n) : ℝ :=
              match sc.tracked.1.find? (fun x ↦ x.1 == v) with
              | none => 0
              | some (_, od, id) => ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))
            let N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ := fun i j ↦
              (((sc.edges.1.filter fun e ↦
                decide (Dicut.biasBucket Dicut.fjThresholds ht (lookupBias e.1) = i ∧
                  Dicut.biasBucket Dicut.fjThresholds ht (lookupBias e.2) = j)).length : ℝ) / p ^ 2)
            dicutSnapshotOutput ε m N
        else 0 }

/-- **Theorem 2.3 (Bounded-degree adversarial-ordering algorithm)**
(`\label{thm:bounded-deg-alg}`, `files/02-dicut-alg.tex:14–16, 231–236`): for every `ε > 0` and
`c > 0`, there exists a constant `C > 0` such that for all `n ≥ 2` and `D ≥ 1`, there is a genuine
single-pass randomized streaming algorithm `𝒜 : RandStreamAlg (Fin n × Fin n) ℝ` using at most
`C * (D : ℝ) ^ (3 / 2 : ℝ) * √n * (log n)²` bits of space (including storage of its internal
`4`-wise independent hash seeds) that on every loopless directed graph `E` on `Fin n` with
`|E| ≤ n^c` and maximum total degree `≤ D` in *any* adversarial edge order outputs an
`(α_FJ - ε)`-approximation to `val_𝒢` with probability at least `2 / 3`. -/
theorem bounded_degree_dicut_theorem {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n D : ℕ), 2 ≤ n → 1 ≤ D →
      ∃ 𝒜 : RandStreamAlg (Fin n × Fin n) ℝ,
        (𝒜.space : ℝ) ≤
          C * (D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
        ∀ E : List (Fin n × Fin n),
          IsLoopless E → HasMaxDegree E D → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            ((𝒜.dist.toOuterMeasure
              { A | IsDicutApprox (Dicut.fjAlpha - ε) E (A.eval E) })).toReal := by
  classical
  by_cases hε_big : Dicut.fjAlpha ≤ ε
  · refine ⟨1, zero_lt_one, fun n D hn hD ↦ ?_⟩
    let A₀ : DetStreamAlg (Fin n × Fin n) ℝ := ⟨0, fun _ s ↦ s, fun _ ↦ 0⟩
    refine ⟨⟨0, PMF.pure A₀, fun A hA ↦ by
        rw [Set.mem_singleton_iff.mp ((PMF.support_pure A₀).subset hA)]⟩, ?_, fun E _ _ _ ↦ ?_⟩
    · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      simp only [Nat.cast_zero, one_mul]; positivity
    · have hok : IsDicutApprox (Dicut.fjAlpha - ε) E (A₀.eval E) := by
        have h0 : A₀.eval E = 0 := DetStreamAlg.eval_eq_out A₀ E
        rw [isDicutApprox_iff, h0]
        exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
      rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, ite_eq_left hok]
      norm_num
  push Not at hε_big
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  have hε' : 0 < ε' := div_pos hε (by norm_num [Dicut.fjBuckets_eq])
  let C₁ : ℝ := boundedDegConst Dicut.fjBuckets ε'
  have hC₁_pos : 0 < C₁ := (boundedDegEstimate_correctness.{0} Dicut.fjThresholds
    Dicut.fjThresholds_isBiasThresholds hε').1
  let ht := Dicut.fjThresholds_isBiasThresholds
  -- Explicit constant `C(ε, c)` governing bit space `≤ C * D^{3/2} * √n * (log n)²`.
  let Kcoef : ℕ := (⌈c⌉₊ + 2) * (2 * ⌈c⌉₊ + 15) * (30 * ⌈C₁⌉₊ ^ 2 + 25)
  refine ⟨(4 * (Kcoef : ℝ) + 1) / (Real.log 2) ^ 2,
    div_pos (by positivity) (sq_pos_of_pos (Real.log_pos one_lt_two)),
    fun n D hn hD ↦ ?_⟩
  -- Cap `D_eff := min D (2 * M)` if `D > 2 * M`, since every edge list with `|E| ≤ M` automatically
  -- has `totalDeg E v ≤ 2 * |E| ≤ 2 * M`, so `log(D_eff + 1) = O(log n)`!
  let M : ℕ := max 1 ⌊(n : ℝ) ^ c⌋₊
  let Deff : ℕ := min D (2 * M)
  have hDeff_pos : 1 ≤ Deff := le_min hD (by have : 1 ≤ M := le_max_left 1 _; omega)
  have hDeff_le_D : Deff ≤ D := min_le_left _ _
  let mSmall : ℕ := ⌈2 * C₁ ^ 2 * (Deff : ℝ)⌉₊
  let Llog : ℕ := Nat.clog 2 n
  have hLlog_pos : 1 ≤ Llog := Nat.clog_pos Nat.one_lt_two (by omega)
  have hn_pow : n ≤ 2 ^ Llog := Nat.le_pow_clog Nat.one_lt_two n
  have hM_le : M ≤ 2 ^ ((⌈c⌉₊ + 1) * Llog) := by
    have hfl : ⌊(n : ℝ) ^ c⌋₊ ≤ n ^ ⌈c⌉₊ := by
      have hMr : (⌊(n : ℝ) ^ c⌋₊ : ℝ) ≤ ((n ^ ⌈c⌉₊ : ℕ) : ℝ) :=
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) c)).trans <| by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.le_ceil c)
      exact_mod_cast hMr
    calc M ≤ n ^ ⌈c⌉₊ := max_le (Nat.one_le_pow _ _ (by omega)) hfl
      _ ≤ (2 ^ Llog) ^ ⌈c⌉₊ := Nat.pow_le_pow_left hn_pow _
      _ ≤ 2 ^ ((⌈c⌉₊ + 1) * Llog) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hB_le : Nat.log 2 M + 1 ≤ (⌈c⌉₊ + 2) * Llog := by
    have hlogM : Nat.log 2 M ≤ (⌈c⌉₊ + 1) * Llog :=
      (Nat.log_mono_right hM_le).trans_eq (Nat.log_pow Nat.one_lt_two _)
    nlinarith
  -- Upper bound on total bits `bSpace` for `BoundedDegWrapState C₁ n Deff M mSmall`.
  let Vmax : ℕ := ⌊(Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ)⌋₊
  have hVmax_pos : 1 ≤ Vmax := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by exact_mod_cast hDeff_pos) (by norm_num))
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
    exact Nat.le_floor h1
  let seedBits : ℕ := 4 * (Nat.log 2 M + 1) * ((⌈c⌉₊ + 1) * Llog)
  let stateBits : ℕ := (Kcoef - 4 * (⌈c⌉₊ + 2) * (⌈c⌉₊ + 1)) * Vmax * Llog ^ 2
  -- Direct clean bit bound covering both `BoundedDegWrapState` AND the hash seeds:
  let totalBits : ℕ := Kcoef * Vmax * Llog ^ 2
  have hcard_wrap :
      Fintype.card (BoundedDegWrapState C₁ n Deff M mSmall) ≤ 2 ^ totalBits := by
    let eW : BoundedDegWrapState C₁ n Deff M mSmall ≃
        Fin (M + 1) × { l : List (Fin n × Fin n) // l.length ≤ mSmall } ×
        (∀ b : Fin (Nat.log 2 M + 1),
          ScaleState n Deff
            (boundedDegVertexCap n (boundedDegThreshold C₁ Deff (2 ^ b.val)) (2 ^ b.val))) :=
      { toFun := fun s ↦ (s.count, s.buf, s.scales)
        invFun := fun ⟨c, bf, sc⟩ ↦ ⟨c, bf, sc⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hlist_le : ∀ {α : Type} [Fintype α] (k : ℕ),
        Fintype.card { l : List α // l.length ≤ k } ≤ (Fintype.card α + 1) ^ k := fun {α} _ k ↦ by
      calc Fintype.card { l : List α // l.length ≤ k }
          ≤ Fintype.card (Fin k → Option α) :=
            Fintype.card_le_of_injective
              (fun (l : { l : List α // l.length ≤ k }) (i : Fin k) ↦ l.1[i.val]?)
              (fun l₁ l₂ hEq ↦ Subtype.ext <|
                List.ext_getElem? fun i ↦
                  if hi : i < k then congrFun hEq ⟨i, hi⟩
                  else by
                    have := l₁.2; have := l₂.2
                    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
        _ = (Fintype.card α + 1) ^ k := by simp
    have hM1_bits : M + 1 ≤ 2 ^ ((⌈c⌉₊ + 2) * Llog) := by
      calc M + 1 ≤ 2 * M := by omega
        _ ≤ 2 ^ Llog * 2 ^ ((⌈c⌉₊ + 1) * Llog) :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) hM_le
        _ = 2 ^ ((⌈c⌉₊ + 2) * Llog) := by rw [← pow_add]; congr 1; ring
    have hn21_bits : n * n + 1 ≤ 2 ^ (3 * Llog) := by
      calc n * n + 1 ≤ 2 * n ^ 2 := by rw [sq]; nlinarith
        _ ≤ 2 ^ Llog * (2 ^ Llog) ^ 2 :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_left hn_pow 2)
        _ = 2 ^ (3 * Llog) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have htr_entry_bits : n * ((Deff + 1) * (Deff + 1)) + 1 ≤ 2 ^ ((2 * ⌈c⌉₊ + 8) * Llog) := by
      have hD1 : Deff + 1 ≤ 2 ^ ((⌈c⌉₊ + 3) * Llog) := by
        calc Deff + 1 ≤ 2 * M + 1 := Nat.add_le_add_right (min_le_right _ _) 1
          _ ≤ 4 * M := by have : 1 ≤ M := le_max_left 1 _; omega
          _ ≤ (2 ^ Llog) ^ 2 * 2 ^ ((⌈c⌉₊ + 1) * Llog) :=
              Nat.mul_le_mul (by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ (2 ^ Llog) ^ 2 := Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) 2) hM_le
          _ = 2 ^ ((⌈c⌉₊ + 3) * Llog) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hpos_prod : 1 ≤ n * ((Deff + 1) * (Deff + 1)) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      calc n * ((Deff + 1) * (Deff + 1)) + 1
          ≤ 2 * (n * ((Deff + 1) * (Deff + 1))) := by omega
        _ ≤ 2 ^ Llog * (2 ^ Llog * (2 ^ ((⌈c⌉₊ + 3) * Llog) * 2 ^ ((⌈c⌉₊ + 3) * Llog))) :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) 2)
              (Nat.mul_le_mul hn_pow (Nat.mul_le_mul hD1 hD1))
        _ = 2 ^ ((2 * ⌈c⌉₊ + 8) * Llog) := by
            simp only [← pow_add]; congr 1; ring
    have hD32 : (Deff : ℝ) * Real.sqrt (Deff : ℝ) = (Deff : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        show (Deff : ℝ) * (Deff : ℝ) ^ (1 / 2 : ℝ) =
          (Deff : ℝ) ^ (1 : ℝ) * (Deff : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (Nat.cast_pos.mpr hDeff_pos)]
      norm_num
    have hVmax_gt : (Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (Vmax : ℝ) := by
      have h1 : (1 : ℝ) ≤ Vmax := by exact_mod_cast hVmax_pos
      have h2 := Nat.lt_floor_add_one ((Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ))
      linarith
    have hmSmall_le : mSmall ≤ (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax := by
      have hreal : (mSmall : ℝ) ≤ ((4 * ⌈C₁⌉₊ ^ 2 + 1 : ℕ) : ℝ) * (Vmax : ℝ) := by
        have hc1 : C₁ ≤ ⌈C₁⌉₊ := Nat.le_ceil C₁
        have hD_le : (Deff : ℝ) ≤ (Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
          rw [← hD32, mul_assoc]
          refine le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_)
          · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hDeff_pos)
          · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * C₁ ^ 2 * (Deff : ℝ) by positivity)
        have hsq : C₁ ^ 2 ≤ (⌈C₁⌉₊ : ℝ) ^ 2 := pow_le_pow_left₀ hC₁_pos.le hc1 2
        push_cast
        nlinarith [show (1 : ℝ) ≤ Vmax by exact_mod_cast hVmax_pos]
      exact_mod_cast hreal
    have hscale_card : ∀ b : Fin (Nat.log 2 M + 1),
        let vCap := boundedDegVertexCap n (boundedDegThreshold C₁ Deff (2 ^ b.val)) (2 ^ b.val)
        Fintype.card (ScaleState n Deff vCap) ≤
          2 ^ (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog) := fun b ↦ by
      intro vCap
      let eS : ScaleState n Deff vCap ≃
          Bool × { l : List (Fin n × Fin (Deff + 1) × Fin (Deff + 1)) // l.length ≤ vCap } ×
          { l : List (Fin n × Fin n) // l.length ≤ vCap * Deff } :=
        { toFun := fun s ↦ (s.failed, s.tracked, s.edges)
          invFun := fun ⟨f, t, e⟩ ↦ ⟨f, t, e⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      have hvCap_D : vCap * Deff ≤ 20 * ⌈C₁⌉₊ * Vmax := by
        have hcr := boundedDegVertexCap_le C₁ hC₁_pos.le n Deff b.val
        have hmul := mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg Deff)
        have hrhs : 10 * C₁ * Real.sqrt ((Deff * n : ℕ) : ℝ) * (Deff : ℝ) ≤
            20 * (⌈C₁⌉₊ : ℝ) * (Vmax : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Deff)]
          have heq : 10 * C₁ * (Real.sqrt (Deff : ℝ) * Real.sqrt (n : ℝ)) * (Deff : ℝ) =
              10 * C₁ * ((Deff : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [← hD32]; ring
          rw [heq]
          have hc1 : C₁ ≤ ⌈C₁⌉₊ := Nat.le_ceil C₁
          nlinarith [Real.sqrt_nonneg n, Real.rpow_nonneg (Nat.cast_nonneg Deff) (3 / 2 : ℝ)]
        exact_mod_cast (by push_cast; linarith : ((vCap * Deff : ℕ) : ℝ) ≤
          ((20 * ⌈C₁⌉₊ * Vmax : ℕ) : ℝ))
      have hvCap_le : vCap ≤ 20 * ⌈C₁⌉₊ * Vmax :=
        (Nat.le_mul_of_pos_right vCap hDeff_pos).trans hvCap_D
      rw [Fintype.card_congr eS, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
      calc 2 * (Fintype.card { l : List (Fin n × Fin (Deff + 1) × Fin (Deff + 1)) //
              l.length ≤ vCap } *
            Fintype.card { l : List (Fin n × Fin n) // l.length ≤ vCap * Deff })
          ≤ 2 ^ (Vmax * Llog) *
              ((2 ^ ((2 * ⌈c⌉₊ + 8) * Llog)) ^ (20 * ⌈C₁⌉₊ * Vmax) *
               (2 ^ (3 * Llog)) ^ (20 * ⌈C₁⌉₊ * Vmax)) := by
            refine Nat.mul_le_mul (Nat.le_self_pow (by nlinarith) 2) (Nat.mul_le_mul ?_ ?_)
            · calc Fintype.card _ ≤ (n * ((Deff + 1) * (Deff + 1)) + 1) ^ vCap := by
                    simpa using hlist_le (α := Fin n × Fin (Deff + 1) × Fin (Deff + 1)) vCap
                _ ≤ (2 ^ ((2 * ⌈c⌉₊ + 8) * Llog)) ^ vCap :=
                    Nat.pow_le_pow_left htr_entry_bits _
                _ ≤ (2 ^ ((2 * ⌈c⌉₊ + 8) * Llog)) ^ (20 * ⌈C₁⌉₊ * Vmax) :=
                    Nat.pow_le_pow_right (by norm_num) hvCap_le
            · calc Fintype.card _ ≤ (n * n + 1) ^ (vCap * Deff) := by
                    simpa using hlist_le (α := Fin n × Fin n) (vCap * Deff)
                _ ≤ (2 ^ (3 * Llog)) ^ (vCap * Deff) := Nat.pow_le_pow_left hn21_bits _
                _ ≤ (2 ^ (3 * Llog)) ^ (20 * ⌈C₁⌉₊ * Vmax) :=
                    Nat.pow_le_pow_right (by norm_num) hvCap_D
        _ ≤ 2 ^ (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog) := by
            simp only [← pow_mul, ← pow_add]
            refine Nat.pow_le_pow_right (by norm_num) ?_
            nlinarith
    -- Tighten `Kcoef`: wait — check exponent vs `totalBits = Kcoef * Vmax * Llog ^ 2`!
    rw [Fintype.card_congr eW, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_pi]
    let scCard (b : Fin (Nat.log 2 M + 1)) : ℕ :=
      Fintype.card (ScaleState n Deff
        (boundedDegVertexCap n (boundedDegThreshold C₁ Deff (2 ^ b.val)) (2 ^ b.val)))
    have hprod_sc : (∏ b : Fin (Nat.log 2 M + 1), scCard b) ≤
        2 ^ ((Nat.log 2 M + 1) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog)) := by
      calc ∏ b : Fin (Nat.log 2 M + 1), scCard b
          ≤ ∏ _b : Fin (Nat.log 2 M + 1),
              2 ^ (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog) :=
            Finset.prod_le_prod fun b _ ↦ hscale_card b
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    have hbuf_le : Fintype.card { l : List (Fin n × Fin n) // l.length ≤ mSmall } ≤
        2 ^ (3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax * Llog) := by
      calc Fintype.card _ ≤ (n * n + 1) ^ mSmall := by
              simpa using hlist_le (α := Fin n × Fin n) mSmall
        _ ≤ (2 ^ (3 * Llog)) ^ ((4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax) :=
            (Nat.pow_le_pow_left hn21_bits _).trans
              (Nat.pow_le_pow_right (by norm_num) hmSmall_le)
        _ = _ := by rw [← pow_mul]; congr 1; ring
    calc (M + 1) * (Fintype.card { l : List (Fin n × Fin n) // l.length ≤ mSmall } *
            ∏ b : Fin (Nat.log 2 M + 1), scCard b)
        ≤ 2 ^ ((⌈c⌉₊ + 2) * Llog) *
            (2 ^ (3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax * Llog) *
             2 ^ ((Nat.log 2 M + 1) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog))) :=
          Nat.mul_le_mul hM1_bits (Nat.mul_le_mul hbuf_le hprod_sc)
      _ ≤ 2 ^ totalBits := by
          simp only [← pow_add]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hC1_ge1 : 1 ≤ ⌈C₁⌉₊ := Nat.ceil_pos.mpr hC₁_pos
          have hsq : ⌈C₁⌉₊ ≤ ⌈C₁⌉₊ ^ 2 := Nat.le_self_pow (by norm_num) _
          have hK_mid : 1 + 3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) + ((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) ≤
              (2 * ⌈c⌉₊ + 15) * (30 * ⌈C₁⌉₊ ^ 2 + 25) := by
            have := Nat.mul_le_mul_left (2 * ⌈c⌉₊ + 12) hsq
            nlinarith
          have ht1 : (⌈c⌉₊ + 2) * Llog ≤ (⌈c⌉₊ + 2) * 1 * (Vmax * Llog ^ 2) := by
            rw [mul_one, sq]
            calc (⌈c⌉₊ + 2) * Llog = (⌈c⌉₊ + 2) * (1 * (1 * Llog)) := by ring
              _ ≤ (⌈c⌉₊ + 2) * (Vmax * (Llog * Llog)) :=
                Nat.mul_le_mul_left _
                  (Nat.mul_le_mul hVmax_pos (Nat.mul_le_mul_right _ hLlog_pos))
          have ht2 : 3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax * Llog ≤
              (⌈c⌉₊ + 2) * (3 * (4 * ⌈C₁⌉₊ ^ 2 + 1)) * (Vmax * Llog ^ 2) := by
            calc 3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax * Llog
                = 1 * ((3 * (4 * ⌈C₁⌉₊ ^ 2 + 1)) * (Vmax * (1 * Llog))) := by ring
              _ ≤ (⌈c⌉₊ + 2) * ((3 * (4 * ⌈C₁⌉₊ ^ 2 + 1)) * (Vmax * (Llog * Llog))) :=
                Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hLlog_pos)))
              _ = _ := by ring
          have ht3 : (Nat.log 2 M + 1) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog) ≤
              (⌈c⌉₊ + 2) * ((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * (Vmax * Llog ^ 2) := by
            calc (Nat.log 2 M + 1) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog)
                ≤ ((⌈c⌉₊ + 2) * Llog) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog) :=
                  Nat.mul_le_mul_right _ hB_le
              _ = _ := by ring
          calc (⌈c⌉₊ + 2) * Llog +
                  (3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) * Vmax * Llog +
                   (Nat.log 2 M + 1) * (((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * Vmax * Llog))
              ≤ (⌈c⌉₊ + 2) * 1 * (Vmax * Llog ^ 2) +
                  ((⌈c⌉₊ + 2) * (3 * (4 * ⌈C₁⌉₊ ^ 2 + 1)) * (Vmax * Llog ^ 2) +
                   (⌈c⌉₊ + 2) * ((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1) * (Vmax * Llog ^ 2)) :=
                Nat.add_le_add ht1 (Nat.add_le_add ht2 ht3)
            _ = (⌈c⌉₊ + 2) * (1 + 3 * (4 * ⌈C₁⌉₊ ^ 2 + 1) +
                  ((2 * ⌈c⌉₊ + 12) * 20 * ⌈C₁⌉₊ + 1)) * (Vmax * Llog ^ 2) := by ring
            _ ≤ (⌈c⌉₊ + 2) * ((2 * ⌈c⌉₊ + 15) * (30 * ⌈C₁⌉₊ ^ 2 + 25)) * (Vmax * Llog ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_mid)
            _ = totalBits := by dsimp [totalBits, Kcoef]; ring
  -- Build the randomized single-pass `RandStreamAlg` sampling a uniform `seeds : BoundedDegSeeds n
  -- M`.
  let : ∀ k : ℕ, Fintype (GaloisField 2 k) := fun _ ↦ Fintype.ofFinite _
  let detOf (seeds : BoundedDegSeeds n M) : DetStreamAlg (Fin n × Fin n) ℝ :=
    Classical.choose (DetStreamAlg.exists_of_cslib_spaceLE (m := M)
      (boundedDegWrapDet ε n Deff M seeds)
      (Cslib.Streaming.Algorithm.spaceLE_of_card_le (m := M) hcard_wrap))
  have hdet_sp : ∀ seeds, (detOf seeds).space = totalBits := fun seeds ↦
    (Classical.choose_spec (DetStreamAlg.exists_of_cslib_spaceLE (m := M)
      (boundedDegWrapDet ε n Deff M seeds)
      (Cslib.Streaming.Algorithm.spaceLE_of_card_le (m := M) hcard_wrap))).1
  have hdet_eval : ∀ seeds (E : List (Fin n × Fin n)), E.length ≤ M →
      (detOf seeds).eval E = (boundedDegWrapDet ε n Deff M seeds).run E := fun seeds E hEM ↦
    (Classical.choose_spec (DetStreamAlg.exists_of_cslib_spaceLE (m := M)
      (boundedDegWrapDet ε n Deff M seeds)
      (Cslib.Streaming.Algorithm.spaceLE_of_card_le (m := M) hcard_wrap))).2 E hEM
  let 𝒜 : RandStreamAlg (Fin n × Fin n) ℝ :=
    { space := totalBits
      dist := (Cslib.Probability.PMF.uniformOfFintype (BoundedDegSeeds n M)).map detOf
      space_le := fun A hA ↦ by
        obtain ⟨seeds, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
        exact (hdet_sp seeds).le }
  have hspace_real : (𝒜.space : ℝ) ≤
      ((4 * (Kcoef : ℝ) + 1) / (Real.log 2) ^ 2) *
        (D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlt : (2 : ℝ) ^ (Llog - 1) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge ((Nat.clog_le_iff_le_pow Nat.one_lt_two).not.mp (by omega))
    have hlog_lt := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_sub hLlog_pos, Nat.cast_one] at hlog_lt
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hcl : (Llog : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2]; linarith
    have hcl2 : (Llog : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg Llog) hcl 2
      rw [mul_pow, div_pow, ← mul_div_assoc] at h
      linarith
    have hV_le : (Vmax : ℝ) ≤ (D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hDeff_le_D) (by norm_num))
        (Real.sqrt_nonneg _))
    change ((Kcoef * Vmax * Llog ^ 2 : ℕ) : ℝ) ≤ _
    push_cast
    calc (Kcoef : ℝ) * (Vmax : ℝ) * (Llog : ℝ) ^ 2
        ≤ (Kcoef : ℝ) * ((D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ)) *
            (4 * (Real.log (n : ℝ)) ^ 2 / (Real.log 2) ^ 2) := by gcongr
      _ = (4 * (Kcoef : ℝ) / (Real.log 2) ^ 2) *
            (D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ ((4 * (Kcoef : ℝ) + 1) / (Real.log 2) ^ 2) *
            (D : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
              gcongr; linarith
  refine ⟨𝒜, hspace_real, fun E hE hdeg hEM ↦ ?_⟩
  have hlenM : E.length ≤ M := (Nat.le_floor hEM).trans (le_max_right 1 _)
  have hdeg_eff : HasMaxDegree E Deff := fun v ↦
    le_min (hdeg v) (by
      have hle : Dicut.totalDeg E v ≤ ∑ u : Fin n, Dicut.totalDeg E u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      rw [sum_totalDeg_eq_two_mul_length] at hle; omega)
  -- State invariant of `boundedDegWrapDet`: `count = |E|`, `buf = E.take mSmall`,
  -- `scales b = E.foldl (stepScale ...) init`.
  have hwrap_state : ∀ (seeds : BoundedDegSeeds n M) (l : List (Fin n × Fin n)), l.length ≤ M →
      let W := boundedDegWrapDet ε n Deff M seeds
      (W.state l).count.val = l.length ∧
      (W.state l).buf.1 = l.take mSmall ∧
      ∀ b, (W.state l).scales b =
        l.foldl (stepScale C₁ (BinaryGaloisHash.binaryGaloisHash 4 n b.val (seeds b)))
          ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ := by
    intro seeds l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨rfl, List.take_nil.symm, fun _ ↦ rfl⟩
    | append_singleton l e ih =>
      intro hlM
      have hl_lt : l.length < M := by simp at hlM; omega
      obtain ⟨hc0, hb0, hs0⟩ := ih hl_lt.le
      let W := boundedDegWrapDet ε n Deff M seeds
      have hst : W.state (l ++ [e]) = W.update (W.state l) e := by
        simp [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
      change (W.state (l ++ [e])).count.val = (l ++ [e]).length ∧
        (W.state (l ++ [e])).buf.1 = (l ++ [e]).take mSmall ∧
        ∀ b, (W.state (l ++ [e])).scales b = _
      refine ⟨?_, ?_, fun b ↦ ?_⟩
      · rw [hst]
        have hinc : (W.update (W.state l) e).count = capInc M (W.state l).count := rfl
        have hc_lt : (W.state l).count.val < M := by
          change ((boundedDegWrapDet ε n Deff M seeds).state l).count.val < M
          rw [hc0]; exact hl_lt
        rw [hinc, capInc_val hc_lt]
        change ((boundedDegWrapDet ε n Deff M seeds).state l).count.val + 1 = (l ++ [e]).length
        rw [hc0, List.length_append, List.length_singleton]
      · rw [hst]
        let prev := (boundedDegWrapDet ε n Deff M seeds).state l
        have hbuf_u : (W.update prev e).buf.1 =
            if prev.buf.1.length < mSmall then prev.buf.1 ++ [e] else prev.buf.1 := by
          change (if h : prev.buf.1.length < mSmall then
            (⟨prev.buf.1 ++ [e], _⟩ : { r : List (Fin n × Fin n) // r.length ≤ mSmall })
            else prev.buf).1 = _
          by_cases h : prev.buf.1.length < mSmall <;> simp [h]
        change (W.update prev e).buf.1 = (l ++ [e]).take mSmall
        have hp_eq : prev.buf.1 = l.take mSmall := hb0
        rw [hbuf_u, hp_eq]
        by_cases hlt : (l.take mSmall).length < mSmall
        · have hl_s : l.length < mSmall := by rw [List.length_take] at hlt; omega
          rw [ite_eq_left hlt, List.take_of_length_le hl_s.le,
            List.take_of_length_le (show (l ++ [e]).length ≤ mSmall by simp; omega)]
        · have hge_s : mSmall ≤ l.length := by rw [List.length_take] at hlt; omega
          rw [ite_eq_right hlt, List.take_append_of_le_length hge_s]
      · rw [hst, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs0 b]; rfl
  change (2 / 3 : ℝ) ≤
    (((Cslib.Probability.PMF.uniformOfFintype (BoundedDegSeeds n M)).map detOf).toOuterMeasure
      _).toReal
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hsmall : E.length < mSmall
  · have huniv : (detOf ⁻¹' { A | IsDicutApprox (Dicut.fjAlpha - ε) E (A.eval E) }) = Set.univ := by
      ext seeds
      obtain ⟨hc0, hb0, _⟩ := hwrap_state seeds E hlenM
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        hdet_eval seeds E hlenM, Cslib.Streaming.Algorithm.run]
      let stE := (boundedDegWrapDet ε n Deff M seeds).state E
      change IsDicutApprox (Dicut.fjAlpha - ε) E
        ((boundedDegWrapDet ε n Deff M seeds).output stE)
      have hcE : stE.count.val = E.length := hc0
      have hbE : stE.buf.1 = E := hb0.trans (List.take_of_length_le hsmall.le)
      dsimp only [boundedDegWrapDet]
      rw [hcE, ite_eq_left hsmall, hbE]
      exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ _ fun i j ↦
        ⟨by linarith [mul_nonneg hε'.le (Nat.cast_nonneg E.length)],
         by linarith [mul_nonneg hε'.le (Nat.cast_nonneg E.length)]⟩
    rw [huniv, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]; norm_num
  · have hm_ge : 2 * C₁ ^ 2 * (Deff : ℝ) ≤ (E.length : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hsmall)
    have hm_pos : 0 < E.length := by
      have : (0 : ℝ) < E.length := lt_of_lt_of_le (by positivity) hm_ge
      exact_mod_cast this
    let bHat : ℕ := Nat.log 2 E.length
    have hbHat_lt : bHat < Nat.log 2 M + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hlenM)
    let bIdx : Fin (Nat.log 2 M + 1) := ⟨bHat, hbHat_lt⟩
    have hm_lo : 2 ^ bHat ≤ E.length := Nat.pow_log_le_self 2 hm_pos.ne'
    have hm_hi : E.length < 2 * 2 ^ bHat := by
      rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two E.length
    -- Project `BoundedDegSeeds n M` onto coordinate `bIdx` — still 4-wise independent!
    let Hproj : BoundedDegSeeds n M → Fin n → Fin (2 ^ bHat) :=
      fun seeds v ↦ BinaryGaloisHash.binaryGaloisHash 4 n bHat (seeds bIdx) v
    have hH4 : Cslib.Probability.IsKWiseIndependentHash 4 Hproj := by
      have hbase := BinaryGaloisHash.isKWiseIndependentHash_binaryGaloisHash 4 n bHat
      let eCoord : ((Fin 4 → GaloisField 2 (max bHat Llog)) ×
          (∀ b : {b : Fin (Nat.log 2 M + 1) // b ≠ bIdx},
            Fin 4 → GaloisField 2 (max b.1.val Llog))) ≃ BoundedDegSeeds n M :=
        { toFun := fun ⟨c0, rest⟩ b ↦
            if h : b = bIdx then h ▸ c0 else rest ⟨b, h⟩
          invFun := fun s ↦ (s bIdx, fun b ↦ s b.1)
          left_inv := fun ⟨c0, rest⟩ ↦
            Prod.ext (by simp) (funext fun b ↦ by simp [b.2])
          right_inv := fun s ↦ funext fun b ↦ by
            by_cases h : b = bIdx
            · subst h; simp
            · simp [h] }
      have hprod := BinaryGaloisHash.isKWiseIndependentHash_comp_prod_fst
        (κ := ∀ b : {b : Fin (Nat.log 2 M + 1) // b ≠ bIdx},
          Fin 4 → GaloisField 2 (max b.1.val Llog)) hbase
      exact hprod.comp_seedEquiv eCoord.symm
    have hcorr := (boundedDegEstimate_correctness Dicut.fjThresholds ht hε').2 Hproj hH4
      E hE hdeg_eff hm_ge hm_lo hm_hi
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by
        rw [Set.indicator_apply]
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top]
    simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [← Finset.sum_filter]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    refine hcorr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (Nat.cast_nonneg _))
    intro seeds hseeds
    obtain ⟨N, hN_eq, hN_approx⟩ := (Finset.mem_filter.mp hseeds).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet_eval seeds E hlenM,
      Cslib.Streaming.Algorithm.run]
    obtain ⟨hc0, _, hs0⟩ := hwrap_state seeds E hlenM
    have hsc := stepScale_correct C₁ (Hproj seeds) E hE hdeg_eff Dicut.fjThresholds ht hm_lo hm_hi
    dsimp only at hsc
    rw [hN_eq] at hsc
    let stE := (boundedDegWrapDet ε n Deff M seeds).state E
    change IsDicutApprox (Dicut.fjAlpha - ε) E
      ((boundedDegWrapDet ε n Deff M seeds).output stE)
    have hcE : stE.count.val = E.length := hc0
    have hsE : stE.scales bIdx =
        E.foldl (stepScale C₁ (Hproj seeds))
          ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ := hs0 bIdx
    dsimp only [boundedDegWrapDet]
    have hb_lt : Nat.log 2 stE.count.val < Nat.log 2 M + 1 := by rw [hcE]; exact hbHat_lt
    rw [ite_eq_right (by rw [hcE]; exact hsmall), dite_eq_left hb_lt]
    have hidx : (⟨Nat.log 2 stE.count.val, hb_lt⟩ : Fin (Nat.log 2 M + 1)) = bIdx :=
      Fin.ext (by dsimp only [bIdx, bHat]; rw [hcE])
    have hsub_sc : ∀ (F : ∀ b : Fin (Nat.log 2 M + 1),
        ScaleState n Deff
          (boundedDegVertexCap n (boundedDegThreshold C₁ Deff (2 ^ b.val)) (2 ^ b.val)) → ℝ),
        F ⟨Nat.log 2 stE.count.val, hb_lt⟩ (stE.scales ⟨Nat.log 2 stE.count.val, hb_lt⟩) =
        F bIdx (E.foldl (stepScale C₁ (Hproj seeds))
          ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩) := fun F ↦ by rw [hidx, hsE]
    let evalB (b : Fin (Nat.log 2 M + 1))
        (sc : ScaleState n Deff
          (boundedDegVertexCap n (boundedDegThreshold C₁ Deff (2 ^ b.val)) (2 ^ b.val))) : ℝ :=
      if sc.failed then 0
      else dicutSnapshotOutput ε stE.count.val fun i j ↦
        (((sc.edges.1.filter fun e ↦
          decide (Dicut.biasBucket Dicut.fjThresholds ht
            (match sc.tracked.1.find? (fun x ↦ x.1 == e.1) with
             | none => 0
             | some (_, od, id) => ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))) =
               i ∧
            Dicut.biasBucket Dicut.fjThresholds ht
            (match sc.tracked.1.find? (fun x ↦ x.1 == e.2) with
             | none => 0
             | some (_, od, id) => ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))) =
               j)).length : ℝ) /
          ((boundedDegThreshold C₁ Deff (2 ^ b.val) : ℝ) / ((2 ^ b.val : ℕ) : ℝ)) ^ 2)
    have hgoal_eq : (if (stE.scales ⟨Nat.log 2 stE.count.val, hb_lt⟩).failed then (0 : ℝ)
        else dicutSnapshotOutput ε stE.count.val fun i j ↦
          ((((stE.scales ⟨Nat.log 2 stE.count.val, hb_lt⟩).edges.1.filter fun e ↦
            decide (Dicut.biasBucket Dicut.fjThresholds ht
              (match (stE.scales ⟨Nat.log 2 stE.count.val, hb_lt⟩).tracked.1.find?
                  (fun x ↦ x.1 == e.1) with
               | none => 0
               | some (_, od, id) =>
                 ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))) = i ∧
              Dicut.biasBucket Dicut.fjThresholds ht
              (match (stE.scales ⟨Nat.log 2 stE.count.val, hb_lt⟩).tracked.1.find?
                  (fun x ↦ x.1 == e.2) with
               | none => 0
               | some (_, od, id) =>
                 ((od.val : ℝ) - (id.val : ℝ)) / ((od.val : ℝ) + (id.val : ℝ))) = j)).length : ℝ) /
            ((boundedDegThreshold C₁ Deff (2 ^ Nat.log 2 stE.count.val) : ℝ) /
              ((2 ^ Nat.log 2 stE.count.val : ℕ) : ℝ)) ^ 2)) =
        evalB bIdx (E.foldl (stepScale C₁ (Hproj seeds))
          ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩) := hsub_sc evalB
    rw [hgoal_eq]
    dsimp only [evalB, bIdx]
    cases hff : (E.foldl (stepScale C₁ (Hproj seeds))
        ⟨false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩).failed
    · rw [hff] at hsc
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsc ⊢
      rw [hcE, hsc]
      exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ N hN_approx
    · rw [hff] at hsc
      simp only [↓reduceIte, reduceCtorEq] at hsc

/-- **Theorem 1.3 (Introduction — bounded-degree `0.483`-approximation)**
(`\label{thm:intro-bounded-deg}`, `main.tex:132–134`): for fixed degree bound `D ≥ 1` and `c > 0`,
there exists an `O(√n log² n)`-space (`Õ(√n)`-space) single-pass streaming algorithm outputting a
`0.483`-approximation to `Max-DICUT` on degree-`D`-bounded `n`-vertex loopless directed graphs
(`|E| ≤ n^c`) under adversarial edge order with probability at least `2 / 3`. -/
theorem intro_bounded_degree_dicut (D : ℕ) (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ 𝒜 : RandStreamAlg (Fin n × Fin n) ℝ,
        (𝒜.space : ℝ) ≤ C * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
        ∀ E : List (Fin n × Fin n),
          IsLoopless E → HasMaxDegree E D → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            ((𝒜.dist.toOuterMeasure
              { A | IsDicutApprox (483 / 1000 : ℝ) E (A.eval E) })).toReal := by
  have hε : 0 < Dicut.fjAlpha - (483 / 1000 : ℝ) := sub_pos.mpr Dicut.fjAlpha_mem_Ioo.1
  obtain ⟨C₀, hC₀, hthm⟩ :=
    bounded_degree_dicut_theorem (ε := Dicut.fjAlpha - 483 / 1000) (c := c) hε hc
  have hα : Dicut.fjAlpha - (Dicut.fjAlpha - (483 / 1000 : ℝ)) = 483 / 1000 := by ring
  have hDr : (0 : ℝ) < (D : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hD) _
  refine ⟨C₀ * (D : ℝ) ^ (3 / 2 : ℝ), mul_pos hC₀ hDr, fun n hn ↦ ?_⟩
  obtain ⟨𝒜, hsp, hok⟩ := hthm n D hn hD
  exact ⟨𝒜, hsp, fun E hE hd hm ↦ by simpa only [hα] using hok E hE hd hm⟩

/-- **Non-vacuity witness for Theorems 1.1–1.3 / 2.1–2.3**: the directed `3`-cycle
`[(0, 1), (1, 2), (2, 0)]` on `Fin 3` (`n = 3 ≥ 2`) is nonempty, loopless, has maximum total degree
`D = 2 ≥ 1`, edge count `3 ≤ 3^2`, positive maximum directed cut value `maxDicutVal = 1`, and
simultaneously satisfies all hypotheses of Theorems 1.1, 1.2, 1.3, 2.1, 2.2, and 2.3. -/
theorem dicut_algorithms_nonvacuity :
    let E : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]
    2 ≤ (3 : ℕ) ∧ IsLoopless E ∧ HasMaxDegree E 2 ∧
      (E.length : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) ∧ Dicut.maxDicutVal E = 1 := by
  intro E
  have hloop : IsLoopless E := by rw [isLoopless_iff]; simp [E]
  have hdeg : HasMaxDegree E 2 := fun v ↦ by
    rw [Dicut.totalDeg_eq_add, Dicut.outDeg_eq_length_filter, Dicut.inDeg_eq_length_filter]
    fin_cases v <;> decide
  refine ⟨by omega, hloop, hdeg, by simp [E]; norm_num, le_antisymm ?_ ?_⟩
  · obtain ⟨L, hL⟩ := Dicut.exists_cutSize_eq_maxDicutVal E
    rw [← hL]
    cases h0 : L 0 <;> cases h1 : L 1 <;> cases h2 : L 2 <;>
      simp [E, Dicut.cutSize_cons, Dicut.cutSize_nil, h0, h1, h2]
  · have hcut : Dicut.cutSize E (fun v ↦ v == 0) = 1 := by
      simp [E, Dicut.cutSize_cons, Dicut.cutSize_nil]
    simpa [hcut] using Dicut.cutSize_le_maxDicutVal E (fun v ↦ v == 0)

end BoundedDegreeAlgorithm

end Papers.arxiv_2207_07158
