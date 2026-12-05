module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01436.CorePeelingAlg

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of Linear-Time Expander `(τ, k)`-Core Peeling and Threshold Binary Search

Proof that `peelCoreTimed` computes the exact unique greatest `(τ, k)`-core of any undirected
rotation map on a metric space, and that `expanderSelectTimed` returns an `O(ε log n)`-approximate
$1$-median on `finShearExpander m (expanderPower ε)` for Ching-Lueh Chang, *Deterministic metric
$1$-median selection with very few queries* (`arXiv:2201.01436`).

## Main results

* `Papers.arxiv_2201_01436.ret_probeCoreTimed_spec`: `probeCoreTimed` returns the exact
  cardinality and a witness vertex of the unique greatest `(τ, k)`-core.
* `Papers.arxiv_2201_01436.expanderSelectTimed_isApproxOneMedian`: `expanderSelectTimed`
  computes a `(132 * (⌊ε log (m^2)⌋₊ + 1))`-approximate $1$-median on `Fin (m * m)` (`m ≥ 4`).
-/

public section

namespace Papers.arxiv_2201_01436

open Finset
open Cslib.Algorithms.Lean (TimeM)

/-- Subset of vertices `u : Fin N` marked `true` in a Boolean activity array `active`. -/
def activeFinset (N : ℕ) (active : Array Bool) : Finset (Fin N) :=
  univ.filter fun u : Fin N ↦ active.getD u.val false = true

private lemma getD_eq_getElem {α : Type*} (a : Array α) {j : ℕ} (hj : j < a.size) (d : α) :
    a.getD j d = a[j]'hj := by
  simp [Array.getD, hj]

private lemma getD_setIfInBounds_eq {α : Type*} (a : Array α) (i : ℕ) (v : α) (j : ℕ) (d : α)
    (hj : j < a.size) :
    (a.setIfInBounds i v).getD j d = if i = j then v else a.getD j d := by
  have hj' : j < (a.setIfInBounds i v).size := by simpa using hj
  rw [getD_eq_getElem _ hj', getD_eq_getElem _ hj, Array.getElem_setIfInBounds]

private lemma activeFinset_replicate_true (N : ℕ) :
    activeFinset N (Array.replicate N true) = univ := by
  ext u
  simp [activeFinset, Array.getD]

private lemma activeFinset_set_false {N : ℕ} {active : Array Bool} (hsz : active.size = N)
    (v : Fin N) :
    activeFinset N (active.setIfInBounds v.val false) = (activeFinset N active).erase v := by
  ext u
  have hu : u.val < active.size := hsz ▸ u.isLt
  simp only [activeFinset, mem_filter, mem_univ, true_and, mem_erase]
  rw [getD_setIfInBounds_eq active v.val false u.val false hu]
  by_cases huv : v.val = u.val
  · have hvu : u = v := Fin.ext huv.symm
    simp [huv, hvu]
  · have hne : u ≠ v := fun h ↦ huv (congrArg Fin.val h.symm)
    simp [huv, hne]

private lemma ret_initDegVertex {N D : ℕ} (G : Cslib.RotationMap (Fin N) (Fin D)) [Dist (Fin N)]
    (wt : Array ℝ) (τ : ℝ)
    (hwt : ∀ (u : Fin N) (j : Fin D), wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j))
    (u : Fin N) :
    ∀ j ≤ D, ∀ acc : ℕ,
      (initDegVertex D u.val wt τ j acc).ret =
        acc + #{w : Fin D | w.val < j ∧ dist u (G.neighbor u w) ≤ τ}
  | 0, _, acc => by simp [ret_initDegVertex_zero]
  | j + 1, hj, acc => by
    classical
    have hjD : j < D := by omega
    let wj : Fin D := ⟨j, hjD⟩
    rw [ret_initDegVertex_succ, hwt u wj, ret_initDegVertex G wt τ hwt u j (by omega)]
    have hsplit : (univ.filter fun w : Fin D ↦ w.val < j + 1 ∧ dist u (G.neighbor u w) ≤ τ) =
        (univ.filter fun w : Fin D ↦ w.val < j ∧ dist u (G.neighbor u w) ≤ τ) ∪
          (if dist u (G.neighbor u wj) ≤ τ then {wj} else ∅) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_union]
      split_ifs with hle
      · simp only [mem_singleton, Fin.ext_iff, wj]
        constructor
        · rintro ⟨hlt, hd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inl ⟨h, hd⟩
          · exact Or.inr h
        · rintro (⟨h, hd⟩ | rfl)
          · exact ⟨by omega, hd⟩
          · exact ⟨by omega, hle⟩
      · simp only [notMem_empty, or_false]
        refine ⟨fun ⟨hlt, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨hlt, hd⟩ ↦ ⟨by omega, hd⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact h
        · exfalso; exact hle (by rwa [show w = wj from Fin.ext h] at hd)
    rw [hsplit, card_union_of_disjoint (by
      split_ifs <;> simp [wj])]
    by_cases hle : dist u (G.neighbor u wj) ≤ τ
    · simp only [hle, decide_true, ↓reduceIte, card_singleton]
      omega
    · simp [hle]

private lemma ret_initDegAll {N D : ℕ} (G : Cslib.RotationMap (Fin N) (Fin D)) [Dist (Fin N)]
    (wt : Array ℝ) (τ : ℝ)
    (hwt : ∀ (u : Fin N) (j : Fin D), wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j)) :
    ∀ m ≤ N, ∀ deg : Array ℕ, deg.size = N →
      (∀ u : Fin N, m ≤ u.val → deg.getD u.val 0 = goodDeg G τ univ u) →
      let out := (initDegAll N D wt τ m deg).ret
      out.size = N ∧ ∀ u : Fin N, out.getD u.val 0 = goodDeg G τ univ u
  | 0, _, deg, hsz, hhi => by
    dsimp only
    rw [ret_initDegAll_zero]
    exact ⟨hsz, fun u ↦ hhi u (Nat.zero_le _)⟩
  | m + 1, hm, deg, hsz, hhi => by
    classical
    have hmN : m < N := by omega
    let um : Fin N := ⟨m, hmN⟩
    have hd : (initDegVertex D m wt τ D 0).ret = goodDeg G τ univ um := by
      have := ret_initDegVertex G wt τ hwt um D le_rfl 0
      simp only [zero_add, goodDeg_eq_card, mem_univ, true_and] at this ⊢
      rw [this]
      congr 1
      ext w
      simp
    simp only [ret_initDegAll_succ, hd]
    refine ret_initDegAll G wt τ hwt m (by omega) _ (by simp [hsz]) fun u hu ↦ ?_
    rw [getD_setIfInBounds_eq deg m _ u.val 0 (hsz ▸ u.isLt)]
    rcases eq_or_lt_of_le hu with heq | hgt
    · have hu_eq : u = um := Fin.ext heq.symm
      subst hu_eq
      simp [um]
    · have hne : m ≠ u.val := by omega
      simp only [hne, ↓reduceIte]
      exact hhi u (by omega)

private lemma ret_initStackLoop_spec {N k : ℕ} (deg : Array ℕ) :
    ∀ m ≤ N, ∀ (inSt : Array Bool) (st : List ℕ),
      inSt.size = N →
      st.Nodup →
      (∀ x ∈ st, m ≤ x ∧ x < N) →
      (∀ u : Fin N, u.val < m → inSt.getD u.val false = false) →
      (∀ u : Fin N, m ≤ u.val → (inSt.getD u.val false = true ↔ deg.getD u.val 0 < k)) →
      (∀ u : Fin N, m ≤ u.val → (u.val ∈ st ↔ inSt.getD u.val false = true)) →
      let out := (initStackLoop k deg m inSt st).ret
      out.1.size = N ∧
        out.2.Nodup ∧
        (∀ x ∈ out.2, x < N) ∧
        (∀ u : Fin N, out.1.getD u.val false = true ↔ deg.getD u.val 0 < k) ∧
        (∀ u : Fin N, u.val ∈ out.2 ↔ out.1.getD u.val false = true)
  | 0, _, inSt, st, hsz, hnd, hlt, _, hiff, hst => by
    dsimp only
    rw [ret_initStackLoop_zero]
    exact ⟨hsz, hnd, fun x hx ↦ (hlt x hx).2, fun u ↦ hiff u (Nat.zero_le _),
      fun u ↦ hst u (Nat.zero_le _)⟩
  | m + 1, hm, inSt, st, hsz, hnd, hlt, hlo, hiff, hst => by
    have hmN : m < N := by omega
    dsimp only
    rw [ret_initStackLoop_succ]
    have hm_not : m ∉ st := fun h ↦ by have := (hlt m h).1; omega
    by_cases hlt_k : deg.getD m 0 < k
    · simp only [hlt_k, ↓reduceIte]
      refine ret_initStackLoop_spec deg m (by omega) _ _ (by simp [hsz])
        (List.nodup_cons.mpr ⟨hm_not, hnd⟩)
        (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ ⟨by omega, by omega⟩)
          fun h ↦ ⟨by have := (hlt x h).1; omega, (hlt x h).2⟩)
        (fun u hu ↦ by
          have hne : m ≠ u.val := by omega
          rw [getD_setIfInBounds_eq inSt m true u.val false (hsz ▸ u.isLt)]
          simpa [hne] using hlo u (by omega))
        (fun u hu ↦ by
          rw [getD_setIfInBounds_eq inSt m true u.val false (hsz ▸ u.isLt)]
          rcases eq_or_lt_of_le hu with heq | hgt
          · rw [← heq]; simp only [↓reduceIte, true_iff]; exact hlt_k
          · have hne : m ≠ u.val := by omega
            simpa [hne] using hiff u (by omega))
        (fun u hu ↦ by
          rw [getD_setIfInBounds_eq inSt m true u.val false (hsz ▸ u.isLt)]
          rcases eq_or_lt_of_le hu with heq | hgt
          · rw [← heq]; simp
          · have hne : m ≠ u.val := by omega
            simpa [hne, hne.symm] using hst u (by omega))
    · simp only [hlt_k, ↓reduceIte]
      refine ret_initStackLoop_spec deg m (by omega) inSt st hsz hnd
        (fun x hx ↦ ⟨by have := (hlt x hx).1; omega, (hlt x hx).2⟩)
        (fun u hu ↦ hlo u (by omega))
        (fun u hu ↦ by
          rcases eq_or_lt_of_le hu with heq | hgt
          · have hfalse := hlo u (by omega)
            rw [hfalse, ← heq]
            exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ absurd h hlt_k⟩
          · exact hiff u (by omega))
        (fun u hu ↦ by
          rcases eq_or_lt_of_le hu with heq | hgt
          · have hfalse := hlo u (by omega)
            rw [hfalse, ← heq]
            simp [hm_not]
          · exact hst u (by omega))

private lemma ret_peelScanNeighbors_spec {N D k : ℕ}
    (G : Cslib.RotationMap (Fin N) (Fin D)) [MetricSpace (Fin N)]
    (nbr : ℕ → ℕ → ℕ) (hnbr : ∀ (v : Fin N) (j : Fin D), nbr v.val j.val = (G.neighbor v j).val)
    (wt : Array ℝ) (τ : ℝ)
    (hwt : ∀ (u : Fin N) (j : Fin D), wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j))
    (v : Fin N) (S' : Finset (Fin N)) (hv_not : v ∉ S')
    (active' : Array Bool) (hact : activeFinset N active' = S') :
    ∀ j ≤ D, ∀ (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ),
      deg.size = N →
      inSt.size = N →
      st.Nodup →
      (∀ x ∈ st, ∃ hx : x < N, (⟨x, hx⟩ : Fin N) ∈ S' ∧ inSt.getD x false = true) →
      (∀ u ∈ S', u.val ∈ st ↔ inSt.getD u.val false = true) →
      (∀ u ∈ S', deg.getD u.val 0 =
        goodDeg G τ S' u +
          #{w : Fin D | w.val < j ∧ G.neighbor v w = u ∧ dist v u ≤ τ}) →
      (∀ u ∈ S', goodDeg G τ (insert v S') u < k → inSt.getD u.val false = true) →
      (∀ u ∈ S', deg.getD u.val 0 < k → inSt.getD u.val false = true) →
      (∀ u ∈ S', inSt.getD u.val false = true → deg.getD u.val 0 < k) →
      let out := (peelScanNeighbors nbr D k v.val wt τ active' j deg inSt st).ret
      out.1.size = N ∧
        out.2.1.size = N ∧
        out.2.2.Nodup ∧
        (∀ x ∈ out.2.2, ∃ hx : x < N, (⟨x, hx⟩ : Fin N) ∈ S' ∧ out.2.1.getD x false = true) ∧
        (∀ u ∈ S', u.val ∈ out.2.2 ↔ out.2.1.getD u.val false = true) ∧
        (∀ u ∈ S', out.1.getD u.val 0 = goodDeg G τ S' u) ∧
        (∀ u ∈ S', out.1.getD u.val 0 < k ↔ out.2.1.getD u.val false = true)
  | 0, _, deg, inSt, st, hd_sz, hi_sz, hnd, hst_mem, hst_iff, hdeg, _, hlt_in, hin_lt => by
    dsimp only
    rw [ret_peelScanNeighbors_zero]
    exact ⟨hd_sz, hi_sz, hnd, hst_mem, hst_iff,
      fun u hu ↦ by simpa using hdeg u hu,
      fun u hu ↦ ⟨hlt_in u hu, hin_lt u hu⟩⟩
  | j + 1, hj, deg, inSt, st, hd_sz, hi_sz, hnd, hst_mem, hst_iff, hdeg, hold, hlt_in, hin_lt => by
    classical
    have hjD : j < D := by omega
    let wj : Fin D := ⟨j, hjD⟩
    let u₀ : Fin N := G.neighbor v wj
    have hsplit_cnt : ∀ u : Fin N,
        #{w : Fin D | w.val < j + 1 ∧ G.neighbor v w = u ∧ dist v u ≤ τ} =
          #{w : Fin D | w.val < j ∧ G.neighbor v w = u ∧ dist v u ≤ τ} +
            (if u₀ = u ∧ dist v u₀ ≤ τ then 1 else 0) := by
      intro u
      have heq_s : (univ.filter fun w : Fin D ↦ w.val < j + 1 ∧ G.neighbor v w = u ∧ dist v u ≤ τ) =
          (univ.filter fun w : Fin D ↦ w.val < j ∧ G.neighbor v w = u ∧ dist v u ≤ τ) ∪
            (if u₀ = u ∧ dist v u₀ ≤ τ then {wj} else ∅) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_union]
        split_ifs with hc
        · simp only [mem_singleton, Fin.ext_iff, wj]
          refine ⟨fun ⟨hl, hg, hd⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
            · exact Or.inl ⟨h, hg, hd⟩
            · exact Or.inr h
          · rcases h with ⟨hl, hg, hd⟩ | h
            · exact ⟨by omega, hg, hd⟩
            · have hw : w = wj := Fin.ext h
              subst hw
              have hgu : G.neighbor v wj = u := hc.1
              have hdu : dist v u ≤ τ := by simpa only [u₀, hgu] using hc.2
              exact ⟨by omega, congrArg Fin.val hgu, hdu⟩
        · simp only [notMem_empty, or_false]
          refine ⟨fun ⟨hl, hg, hd⟩ ↦ ⟨?_, hg, hd⟩, fun ⟨hl, hg, hd⟩ ↦ ⟨by omega, hg, hd⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
          · exact h
          · have hw : w = wj := Fin.ext h
            subst hw
            exact absurd ⟨hg, by simpa only [u₀, hg] using hd⟩ hc
      rw [heq_s, card_union_of_disjoint (by split_ifs <;> simp [wj])]
      split_ifs <;> simp
    have hu₀_act : (active'.getD u₀.val false = true) ↔ u₀ ∈ S' := by
      rw [← hact]
      simp [activeFinset]
    dsimp only
    rw [ret_peelScanNeighbors_succ]
    dsimp only
    rw [hnbr v wj, hwt v wj]
    by_cases hcond : u₀ ∈ S' ∧ dist v u₀ ≤ τ
    · have hif1 : (active'.getD u₀.val false && decide (dist v u₀ ≤ τ)) = true := by
        simp [hu₀_act.mpr hcond.1, hcond.2]
      rw [hif1]
      simp only [↓reduceIte]
      set du := deg.getD u₀.val 0 - 1
      set deg' := deg.setIfInBounds u₀.val du
      have hdeg'_eq : ∀ u ∈ S', deg'.getD u.val 0 =
          goodDeg G τ S' u + #{w : Fin D | w.val < j ∧ G.neighbor v w = u ∧ dist v u ≤ τ} := by
        intro u hu
        have hprev := hdeg u hu
        rw [hsplit_cnt u] at hprev
        dsimp only [deg']
        rw [getD_setIfInBounds_eq deg u₀.val du u.val 0 (hd_sz ▸ u.isLt)]
        by_cases heq : u₀.val = u.val
        · have hu_eq : u = u₀ := Fin.ext heq.symm
          subst hu_eq
          have h1 : (if u₀ = u₀ ∧ dist v u₀ ≤ τ then 1 else 0) = 1 := by simp [hcond.2]
          rw [h1] at hprev
          simp only [↓reduceIte, du, hprev]
          omega
        · have hne : u₀ ≠ u := fun h ↦ heq (congrArg Fin.val h)
          have h0 : (if u₀ = u ∧ dist v u₀ ≤ τ then 1 else 0) = 0 := by simp [hne]
          rw [h0, add_zero] at hprev
          simp [heq, hprev]
      by_cases hpush : (!inSt.getD u₀.val false && decide (du < k)) = true
      · have hpush' : (!inSt.getD (G.neighbor v wj).val false && decide (du < k)) = true := hpush
        rw [hpush']
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpush
        have hu₀_not_st : u₀.val ∉ st := fun hm ↦ by
          rw [(hst_iff u₀ hcond.1).mp hm] at hpush; cases hpush.1
        refine ret_peelScanNeighbors_spec G nbr hnbr wt τ hwt v S' hv_not active' hact j
          (by omega) deg' (inSt.setIfInBounds u₀.val true) (u₀.val :: st)
          (by simp [deg', hd_sz]) (by simp [hi_sz])
          (List.nodup_cons.mpr ⟨hu₀_not_st, hnd⟩) ?_ ?_ hdeg'_eq ?_ ?_ ?_
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · refine ⟨u₀.isLt, hcond.1, ?_⟩
            rw [getD_setIfInBounds_eq inSt u₀.val true u₀.val false (hi_sz ▸ u₀.isLt)]
            simp
          · obtain ⟨hxN, hxS, hxi⟩ := hst_mem x hrest
            refine ⟨hxN, hxS, ?_⟩
            rw [getD_setIfInBounds_eq inSt u₀.val true x false (hi_sz ▸ hxN)]
            split_ifs <;> simp [hxi]
        · intro u hu
          rw [getD_setIfInBounds_eq inSt u₀.val true u.val false (hi_sz ▸ u.isLt)]
          by_cases he : u₀.val = u.val
          · simp [he]
          · simpa [he, Ne.symm he] using hst_iff u hu
        · intro u hu hgk
          rw [getD_setIfInBounds_eq inSt u₀.val true u.val false (hi_sz ▸ u.isLt)]
          split_ifs <;> simp [hold u hu hgk]
        · intro u hu hdk
          rw [getD_setIfInBounds_eq inSt u₀.val true u.val false (hi_sz ▸ u.isLt)]
          by_cases he : u₀.val = u.val
          · simp [he]
          · have hsame : deg'.getD u.val 0 = deg.getD u.val 0 := by
              simp [deg', getD_setIfInBounds_eq deg u₀.val du u.val 0 (hd_sz ▸ u.isLt), he]
            simpa [he] using hlt_in u hu (hsame ▸ hdk)
        · intro u hu hin
          rw [getD_setIfInBounds_eq inSt u₀.val true u.val false (hi_sz ▸ u.isLt)] at hin
          dsimp only [deg']
          rw [getD_setIfInBounds_eq deg u₀.val du u.val 0 (hd_sz ▸ u.isLt)]
          by_cases he : u₀.val = u.val
          · simpa [he] using hpush.2
          · simp only [he, ↓reduceIte] at hin ⊢
            exact hin_lt u hu hin
      · have hpush' : (!inSt.getD (G.neighbor v wj).val false && decide (du < k)) = false :=
          Bool.eq_false_iff.mpr hpush
        rw [hpush']
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ret_peelScanNeighbors_spec G nbr hnbr wt τ hwt v S' hv_not active' hact j
          (by omega) deg' inSt st (by simp [deg', hd_sz]) hi_sz hnd hst_mem hst_iff hdeg'_eq
          hold ?_ ?_
        · intro u hu hdk
          by_cases he : u₀.val = u.val
          · have hu_eq : u = u₀ := Fin.ext he.symm
            subst hu_eq
            have hdu : du < k := by
              simpa only [deg', getD_setIfInBounds_eq deg u₀.val du u₀.val 0 (hd_sz ▸ u₀.isLt),
                ↓reduceIte] using hdk
            cases hi0 : inSt.getD u₀.val false
            · exfalso; exact hpush (by simp [hi0, hdu])
            · rfl
          · have hsame : deg'.getD u.val 0 = deg.getD u.val 0 := by
              simp [deg', getD_setIfInBounds_eq deg u₀.val du u.val 0 (hd_sz ▸ u.isLt), he]
            exact hlt_in u hu (hsame ▸ hdk)
        · intro u hu hin
          by_cases he : u₀.val = u.val
          · have hu_eq : u = u₀ := Fin.ext he.symm
            subst hu_eq
            have hlt_old := hin_lt u₀ hcond.1 hin
            have hdu_eq : deg'.getD u₀.val 0 = du := by
              simp [deg', getD_setIfInBounds_eq deg u₀.val du u₀.val 0 (hd_sz ▸ u₀.isLt)]
            rw [hdu_eq]
            omega
          · have hsame : deg'.getD u.val 0 = deg.getD u.val 0 := by
              simp [deg', getD_setIfInBounds_eq deg u₀.val du u.val 0 (hd_sz ▸ u.isLt), he]
            rw [hsame]
            exact hin_lt u hu hin
    · have hif1 : (active'.getD u₀.val false && decide (dist v u₀ ≤ τ)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.and_eq_true, hu₀_act, decide_eq_true_eq]
        exact hcond
      rw [hif1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ret_peelScanNeighbors_spec G nbr hnbr wt τ hwt v S' hv_not active' hact j
        (by omega) deg inSt st hd_sz hi_sz hnd hst_mem hst_iff ?_ hold hlt_in hin_lt
      intro u hu
      have hprev := hdeg u hu
      rw [hsplit_cnt u] at hprev
      have hfalse : ¬(u₀ = u ∧ dist v u₀ ≤ τ) := fun ⟨he, hd⟩ ↦ hcond ⟨he ▸ hu, hd⟩
      simpa [hfalse] using hprev

private lemma goodDeg_insert_eq {N D : ℕ} (G : Cslib.RotationMap (Fin N) (Fin D))
    [MetricSpace (Fin N)] (τ : ℝ) (v : Fin N) (S' : Finset (Fin N)) (hv : v ∉ S') (u : Fin N) :
    goodDeg G τ (insert v S') u =
      goodDeg G τ S' u + #{w : Fin D | G.neighbor v w = u ∧ dist v u ≤ τ} := by
  classical
  have hsplit : (univ.filter fun w : Fin D ↦
      G.neighbor u w ∈ insert v S' ∧ dist u (G.neighbor u w) ≤ τ) =
      (univ.filter fun w : Fin D ↦ G.neighbor u w ∈ S' ∧ dist u (G.neighbor u w) ≤ τ) ∪
      (univ.filter fun w : Fin D ↦ G.neighbor u w = v ∧ dist u v ≤ τ) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | hS, hd⟩
      · exact Or.inr ⟨rfl, hd⟩
      · exact Or.inl ⟨hS, hd⟩
    · rintro (⟨hS, hd⟩ | ⟨he, hd⟩)
      · exact ⟨Or.inr hS, hd⟩
      · exact ⟨Or.inl he, he ▸ hd⟩
  have hdisj : Disjoint
      (univ.filter fun w : Fin D ↦ G.neighbor u w ∈ S' ∧ dist u (G.neighbor u w) ≤ τ)
      (univ.filter fun w : Fin D ↦ G.neighbor u w = v ∧ dist u v ≤ τ) := by
    rw [disjoint_left]
    intro w h1 h2
    exact hv ((mem_filter.mp h2).2.1 ▸ (mem_filter.mp h1).2.1)
  have hbij : #{w : Fin D | G.neighbor u w = v ∧ dist u v ≤ τ} =
      #{w : Fin D | G.neighbor v w = u ∧ dist v u ≤ τ} := by
    refine card_nbij' (fun w ↦ (G.rot (u, w)).2) (fun w ↦ (G.rot (v, w)).2)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · simp only [coe_filter, mem_univ, true_and] at hw ⊢
      exact ⟨by rw [← hw.1]; simp, by rw [dist_comm]; exact hw.2⟩
    · simp only [coe_filter, mem_univ, true_and] at hw ⊢
      exact ⟨by rw [← hw.1]; simp, by rw [dist_comm]; exact hw.2⟩
    · simp only [coe_filter, mem_univ, true_and] at hw
      have hr : G.rot (v, (G.rot (u, w)).2) = (u, w) := by
        rw [← hw.1, Cslib.RotationMap.neighbor]; simp
      exact congrArg Prod.snd hr
    · simp only [coe_filter, mem_univ, true_and] at hw
      have hr : G.rot (u, (G.rot (v, w)).2) = (v, w) := by
        rw [← hw.1, Cslib.RotationMap.neighbor]; simp
      exact congrArg Prod.snd hr
  rw [goodDeg_eq_card, goodDeg_eq_card, hsplit, card_union_of_disjoint hdisj, hbij]

private lemma ret_peelLoop_spec {N D k : ℕ}
    (G : Cslib.RotationMap (Fin N) (Fin D)) [MetricSpace (Fin N)]
    (nbr : ℕ → ℕ → ℕ) (hnbr : ∀ (v : Fin N) (j : Fin D), nbr v.val j.val = (G.neighbor v j).val)
    (wt : Array ℝ) (τ : ℝ)
    (hwt : ∀ (u : Fin N) (j : Fin D), wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j)) :
    ∀ (fuel : ℕ) (active : Array Bool) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ),
      let S := activeFinset N active
      active.size = N →
      deg.size = N →
      inSt.size = N →
      #S = fuel →
      st.Nodup →
      (∀ x ∈ st, ∃ hx : x < N, (⟨x, hx⟩ : Fin N) ∈ S ∧ inSt.getD x false = true) →
      (∀ u ∈ S, u.val ∈ st ↔ inSt.getD u.val false = true) →
      (∀ u ∈ S, deg.getD u.val 0 = goodDeg G τ S u) →
      (∀ u ∈ S, deg.getD u.val 0 < k ↔ inSt.getD u.val false = true) →
      let out := (peelLoop nbr D k wt τ fuel active deg inSt st).ret
      let K := activeFinset N out
      out.size = N ∧
        IsDistCore G k τ K ∧
        (∀ C : Finset (Fin N), IsDistCore G k τ C → C ⊆ S → C ⊆ K)
  | 0, active, _, _, _, ha, _, _, hcard, _, _, _, _, _ => by
    dsimp only
    rw [ret_peelLoop_zero]
    have hS0 : activeFinset N active = ∅ := card_eq_zero.mp hcard
    exact ⟨ha, hS0.symm ▸ isDistCore_empty G k τ, fun C _ hCS ↦ hCS⟩
  | fuel + 1, active, deg, inSt, [], ha, _, _, _, _, _, hst_iff, hdeg, hlt_iff => by
    dsimp only
    rw [ret_peelLoop_nil]
    refine ⟨ha, isDistCore_iff.mpr fun u hu ↦ ?_, fun C _ hCS ↦ hCS⟩
    by_contra hlt
    push Not at hlt
    rw [← hdeg u hu, hlt_iff u hu, ← hst_iff u hu] at hlt
    cases hlt
  | fuel + 1, active, deg, inSt, v :: rest, ha, hd, hi, hcard, hnd, hst_mem, hst_iff,
      hdeg, hlt_iff => by
    obtain ⟨hvN, hvS, hvi⟩ := hst_mem v List.mem_cons_self
    let vf : Fin N := ⟨v, hvN⟩
    have hv_deg_lt : goodDeg G τ (activeFinset N active) vf < k := by
      rw [← hdeg vf hvS, hlt_iff vf hvS]
      exact hvi
    obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
    set active' := active.setIfInBounds v false
    set S' := activeFinset N active'
    have hS'_eq : S' = (activeFinset N active).erase vf := activeFinset_set_false ha vf
    have hins : insert vf S' = activeFinset N active := by rw [hS'_eq, insert_erase hvS]
    have hv_not_S' : vf ∉ S' := by rw [hS'_eq]; exact notMem_erase _ _
    have hS'_card : #S' = fuel := by rw [hS'_eq, card_erase_of_mem hvS]; omega
    have hscan := ret_peelScanNeighbors_spec G nbr hnbr wt τ hwt vf S' hv_not_S' active' rfl
      D le_rfl deg inSt rest hd hi hrest_nd
      (fun x hx ↦ by
        obtain ⟨hxN, hxS, hxi⟩ := hst_mem x (List.mem_cons_of_mem v hx)
        have hne : (⟨x, hxN⟩ : Fin N) ≠ vf := fun h ↦
          hv_not_rest (by simpa only [show x = v from congrArg Fin.val h] using hx)
        exact ⟨hxN, hS'_eq ▸ mem_erase.mpr ⟨hne, hxS⟩, hxi⟩)
      (fun u hu ↦ by
        have huS : u ∈ activeFinset N active := by rw [← hins]; exact mem_insert_of_mem hu
        have hne : u.val ≠ v := fun h ↦
          hv_not_S' (by rw [show u = vf from Fin.ext h] at hu; exact hu)
        simpa [hne] using hst_iff u huS)
      (fun u hu ↦ by
        have huS : u ∈ activeFinset N active := by rw [← hins]; exact mem_insert_of_mem hu
        rw [hdeg u huS, ← hins, goodDeg_insert_eq G τ vf S' hv_not_S' u]
        congr 2
        ext w
        simp)
      (fun u hu hgk ↦ by
        have huS : u ∈ activeFinset N active := by rw [← hins]; exact mem_insert_of_mem hu
        rw [hins, ← hdeg u huS, hlt_iff u huS] at hgk
        exact hgk)
      (fun u hu hdk ↦ by
        have huS : u ∈ activeFinset N active := by rw [← hins]; exact mem_insert_of_mem hu
        exact (hlt_iff u huS).mp hdk)
      (fun u hu hin ↦ by
        have huS : u ∈ activeFinset N active := by rw [← hins]; exact mem_insert_of_mem hu
        exact (hlt_iff u huS).mpr hin)
    set res := (peelScanNeighbors nbr D k v wt τ active' D deg inSt rest).ret
    obtain ⟨hd', hi', hnd', hmem', hiff', hdeg', hlt'⟩ := hscan
    simp only [ret_peelLoop_cons]
    obtain ⟨hout_sz, hK_core, hK_max⟩ := ret_peelLoop_spec G nbr hnbr wt τ hwt fuel active'
      res.1 res.2.1 res.2.2 (by simp [active', ha]) hd' hi' hS'_card hnd' hmem' hiff' hdeg' hlt'
    refine ⟨hout_sz, hK_core, fun C hC hCS ↦ hK_max C hC ?_⟩
    change C ⊆ S'
    rw [hS'_eq]
    intro u huC
    refine mem_erase.mpr ⟨?_, hCS huC⟩
    rintro rfl
    have hge : k ≤ goodDeg G τ (activeFinset N active) vf :=
      (isDistCore_iff.mp hC vf huC).trans (goodDeg_mono G le_rfl hCS vf)
    omega

private lemma ret_countPickLoop_spec {N : ℕ} (active : Array Bool) :
    ∀ m ≤ N, ∀ (cnt pick : ℕ),
      cnt = #{u : Fin N | m ≤ u.val ∧ active.getD u.val false = true} →
      (0 < cnt → ∃ hp : pick < N, (⟨pick, hp⟩ : Fin N) ∈ activeFinset N active) →
      let out := (countPickLoop active m cnt pick).ret
      out.1 = #(activeFinset N active) ∧
        (0 < out.1 → ∃ hp : out.2 < N, (⟨out.2, hp⟩ : Fin N) ∈ activeFinset N active)
  | 0, _, cnt, pick, hcnt, hpick => by
    dsimp only
    rw [ret_countPickLoop_zero]
    exact ⟨by simpa [activeFinset] using hcnt, hpick⟩
  | m + 1, hm, cnt, pick, hcnt, hpick => by
    have hmN : m < N := by omega
    let um : Fin N := ⟨m, hmN⟩
    have hsplit : ∀ b : Bool, active.getD m false = b →
        #{u : Fin N | m ≤ u.val ∧ active.getD u.val false = true} =
          #{u : Fin N | m + 1 ≤ u.val ∧ active.getD u.val false = true} +
            (if b = true then 1 else 0) := by
      intro b hb
      have hset : (univ.filter fun u : Fin N ↦ m ≤ u.val ∧ active.getD u.val false = true) =
          (univ.filter fun u : Fin N ↦ m + 1 ≤ u.val ∧ active.getD u.val false = true) ∪
            (if b = true then {um} else ∅) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_union]
        split_ifs with hbt
        · simp only [mem_singleton, Fin.ext_iff, um]
          constructor
          · rintro ⟨hle, ha⟩
            rcases eq_or_lt_of_le hle with heq | hgt
            · exact Or.inr heq.symm
            · exact Or.inl ⟨by omega, ha⟩
          · rintro (⟨hle, ha⟩ | rfl)
            · exact ⟨by omega, ha⟩
            · exact ⟨le_rfl, hb.trans hbt⟩
        · simp only [notMem_empty, or_false]
          refine ⟨fun ⟨hle, ha⟩ ↦ ⟨?_, ha⟩, fun ⟨hle, ha⟩ ↦ ⟨by omega, ha⟩⟩
          rcases eq_or_lt_of_le hle with heq | hgt
          · exfalso; exact hbt (hb.symm.trans (heq ▸ ha))
          · exact by omega
      rw [hset, card_union_of_disjoint (by split_ifs <;> simp [um])]
      split_ifs <;> simp
    simp only [ret_countPickLoop_succ]
    split_ifs with ha
    · refine ret_countPickLoop_spec active m (by omega) (cnt + 1) m ?_ ?_
      · rw [hsplit true ha, ← hcnt]; simp
      · intro _
        exact ⟨hmN, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    · refine ret_countPickLoop_spec active m (by omega) cnt pick ?_ hpick
      have hf : active.getD m false = false := Bool.eq_false_iff.mpr ha
      simpa using (hsplit false hf).trans hcnt.symm |>.symm

/-- `probeCoreTimed` computes the exact greatest `(τ, k)`-core of `G` and returns its cardinality
together with a member vertex whenever nonempty. -/
theorem ret_probeCoreTimed_spec {N D k : ℕ}
    (G : Cslib.RotationMap (Fin N) (Fin D)) [MetricSpace (Fin N)]
    (nbr : ℕ → ℕ → ℕ) (hnbr : ∀ (v : Fin N) (j : Fin D), nbr v.val j.val = (G.neighbor v j).val)
    (wt : Array ℝ) (τ : ℝ)
    (hwt : ∀ (u : Fin N) (j : Fin D), wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j)) :
    let K := activeFinset N (peelCoreTimed nbr N D k wt τ).ret
    let res := (probeCoreTimed nbr N D k wt τ).ret
    IsDistCore G k τ K ∧
      (∀ C : Finset (Fin N), IsDistCore G k τ C → C ⊆ K) ∧
      res.1 = #K ∧
      (0 < res.1 → ∃ hp : res.2 < N, (⟨res.2, hp⟩ : Fin N) ∈ K) := by
  obtain ⟨hd_sz, hd_eq⟩ := ret_initDegAll G wt τ hwt N le_rfl (Array.replicate N 0) (by simp)
    (fun u hu ↦ absurd u.isLt (not_lt.mpr hu))
  set deg := (initDegAll N D wt τ N (Array.replicate N 0)).ret
  obtain ⟨hi_sz, hi_nd, hi_lt, hi_iff, hi_st⟩ :=
    ret_initStackLoop_spec (N := N) (k := k) deg N le_rfl (Array.replicate N false) []
      (by simp) List.nodup_nil (by simp)
      (fun u _ ↦ by simp [Array.getD])
      (fun u hu ↦ absurd u.isLt (not_lt.mpr hu))
      (fun u hu ↦ absurd u.isLt (not_lt.mpr hu))
  set initSt := (initStackLoop k deg N (Array.replicate N false) []).ret
  have hact0 : activeFinset N (Array.replicate N true) = univ := activeFinset_replicate_true N
  obtain ⟨_, hK_core, hK_max⟩ := ret_peelLoop_spec G nbr hnbr wt τ hwt N
    (Array.replicate N true) deg initSt.1 initSt.2 (by simp) hd_sz hi_sz
    (by simp [hact0]) hi_nd
    (fun x hx ↦ ⟨hi_lt x hx, by simp [hact0], (hi_st ⟨x, hi_lt x hx⟩).mp hx⟩)
    (fun u _ ↦ hi_st u)
    (fun u _ ↦ by rw [hact0]; exact hd_eq u)
    (fun u _ ↦ (hi_iff u).symm)
  obtain ⟨hcnt, hpick⟩ := ret_countPickLoop_spec (N := N)
    (peelLoop nbr D k wt τ N (Array.replicate N true) deg initSt.1 initSt.2).ret
    N le_rfl 0 0
    (by symm; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
        exact absurd u.isLt (not_lt.mpr (mem_filter.mp hu).2.1))
    (fun h ↦ by omega)
  dsimp only
  simp only [ret_probeCoreTimed_eq, ret_peelCoreTimed_eq]
  exact ⟨hK_core, fun C hC ↦ hK_max C hC (by simp [hact0]), hcnt, hpick⟩

/-- Query list of all `m * m * 16 ^ t` darts of `finShearExpander m t` in row-major order. -/
def expanderQueryList (m t : ℕ) [NeZero m] : List (Fin (m * m) × Fin (m * m)) :=
  (List.finRange (m * m)).flatMap fun u ↦
    (List.finRange (16 ^ t)).map fun j ↦ (u, (finShearExpander m t).neighbor u j)

@[simp]
theorem length_expanderQueryList (m t : ℕ) [NeZero m] :
    (expanderQueryList m t).length = m * m * 16 ^ t := by
  simp [expanderQueryList, List.length_flatMap]

theorem getElem_expanderQueryList {m t idx : ℕ} [NeZero m]
    (h : idx < (expanderQueryList m t).length) :
    let D := 16 ^ t
    have hD : 0 < D := Nat.pos_of_ne_zero (by positivity)
    let u : Fin (m * m) := ⟨idx / D, (Nat.div_lt_iff_lt_mul hD).mpr
      (length_expanderQueryList m t ▸ h)⟩
    let j : Fin D := ⟨idx % D, Nat.mod_lt idx hD⟩
    (expanderQueryList m t)[idx] = (u, (finShearExpander m t).neighbor u j) := by
  let N := m * m
  let D := 16 ^ t
  have hD : 0 < D := by positivity
  rw [length_expanderQueryList] at h
  have hi : idx / D < N := (Nat.div_lt_iff_lt_mul hD).mpr h
  have hj : idx % D < D := Nat.mod_lt idx hD
  have hdecomp : expanderQueryList m t =
      ((List.finRange N).take (idx / D)).flatMap
        (fun u ↦ (List.finRange D).map fun j ↦ (u, (finShearExpander m t).neighbor u j)) ++
      ((List.finRange D).map fun j ↦ ((⟨idx / D, hi⟩ : Fin N),
        (finShearExpander m t).neighbor ⟨idx / D, hi⟩ j)) ++
      ((List.finRange N).drop (idx / D + 1)).flatMap
        (fun u ↦ (List.finRange D).map fun j ↦ (u, (finShearExpander m t).neighbor u j)) := by
    have hfr : List.finRange N = (List.finRange N).take (idx / D) ++ [(⟨idx / D, hi⟩ : Fin N)] ++
        (List.finRange N).drop (idx / D + 1) := by
      have h1 := (List.take_append_drop (idx / D) (List.finRange N)).symm
      have hlen : idx / D < (List.finRange N).length := by simpa using hi
      rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange, ← List.singleton_append,
        ← List.append_assoc] at h1
      exact h1
    unfold expanderQueryList
    change ((List.finRange N).flatMap fun u ↦
      (List.finRange D).map fun j ↦ (u, (finShearExpander m t).neighbor u j)) = _
    conv_lhs => arg 2; rw [hfr]
    simp only [List.flatMap_append, List.flatMap_singleton]
  have hlen1 : (((List.finRange N).take (idx / D)).flatMap
      (fun u ↦ (List.finRange D).map fun j ↦
        (u, (finShearExpander m t).neighbor u j))).length = (idx / D) * D := by
    simp [List.length_flatMap, Nat.min_eq_left hi.le]
  have hlen2 : ((List.finRange D).map fun j ↦
      ((⟨idx / D, hi⟩ : Fin N), (finShearExpander m t).neighbor ⟨idx / D, hi⟩ j)).length = D := by
    simp
  have hlt1 : idx < (((List.finRange N).take (idx / D)).flatMap
        (fun u ↦ (List.finRange D).map fun j ↦ (u, (finShearExpander m t).neighbor u j)) ++
      (List.finRange D).map fun j ↦
        ((⟨idx / D, hi⟩ : Fin N), (finShearExpander m t).neighbor ⟨idx / D, hi⟩ j)).length := by
    rw [List.length_append, hlen1, hlen2]
    have hdm := (Nat.div_add_mod' idx D).symm
    omega
  have hge1 : (((List.finRange N).take (idx / D)).flatMap
      (fun u ↦ (List.finRange D).map fun j ↦
        (u, (finShearExpander m t).neighbor u j))).length ≤ idx := by
    rw [hlen1]
    exact Nat.div_mul_le_self idx D
  have hsub_eq : idx - idx / D * D = idx % D := by
    have hdm := (Nat.div_add_mod' idx D).symm
    omega
  simp only [hdecomp]
  rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
  simp only [hlen1, hsub_eq, List.getElem_map, List.getElem_finRange]
  exact Prod.ext rfl rfl

/-- Correctness of `expanderSelectTimed`: on `Fin (m * m)` (`m ≥ 4`) with `t = expanderPower ε`,
`expanderSelectTimed` selects a `(132 * k₀)`-approximate `1`-median where
`k₀ = ⌊ε * log (m * m)⌋₊ + 1`. -/
theorem expanderSelectTimed_isApproxOneMedian {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 4 ≤ m)
    (ms : MetricSpace (Fin (m * m))) :
    let _ : NeZero m := ⟨by omega⟩
    let t := expanderPower ε
    let ws := (expanderQueryList m t).map (distOracle (Fin (m * m)) ms)
    let pIdx := (expanderSelectTimed m t (0 : ℝ) ws).ret
    let k₀ := ⌊ε * Real.log ((m * m : ℕ) : ℝ)⌋₊ + 1
    ∃ hp : pIdx < m * m,
      @IsApproxOneMedian (Fin (m * m)) ms _ (132 * (k₀ : ℝ)) ⟨pIdx, hp⟩ := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : MetricSpace (Fin (m * m)) := ms
  let _ : Nonempty (Fin (m * m)) := ⟨⟨0, by nlinarith⟩⟩
  obtain ⟨ht1, hD4, hγ_pos, hγ_le, hR, hspec, -, -⟩ := spectralExpansion_finShearExpander_le hε
  let t := expanderPower ε
  let N := m * m
  let D := 16 ^ t
  let k := 3 * (D / 4)
  let G := finShearExpander m t
  let ws := (expanderQueryList m t).map (distOracle (Fin N) ms)
  let wt := ws.toArray
  have hN16 : 16 ≤ N := by dsimp only [N]; nlinarith
  have hDpos : 1 ≤ D := Nat.one_le_pow t 16 (by decide)
  have hcardV : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hcardL : Fintype.card (Fin D) = D := Fintype.card_fin D
  have hnbr : ∀ (v : Fin N) (j : Fin D), shearPowNeighborNat m t v.val j.val =
    (G.neighbor v j).val :=
    fun v j ↦ (val_neighbor_finShearExpander m t v j).symm
  have hwt : ∀ (τ : ℝ) (u : Fin N) (j : Fin D),
      wt.getD (u.val * D + j.val) τ = dist u (G.neighbor u j) := by
    intro τ u j
    have hlt : u.val * D + j.val < N * D := (Nat.add_lt_add_left j.isLt _).trans_le
      ((Nat.succ_mul u.val D).symm ▸ Nat.mul_le_mul_right D (Nat.succ_le_of_lt u.isLt))
    have hdiv : (u.val * D + j.val) / D = u.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (u.val * D + j.val) % D = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hsz : u.val * D + j.val < wt.size := by simp [wt, ws, hlt, N, D]
    have hgd : wt.getD (u.val * D + j.val) τ = wt[u.val * D + j.val]'hsz := by
      simp [Array.getD, hsz]
    have hget := getElem_expanderQueryList (m := m) (t := t) (idx := u.val * D + j.val)
      (by simp [hlt, N, D])
    dsimp only at hget
    rw [hgd]
    have hel : wt[u.val * D + j.val]'hsz =
        distOracle (Fin N) ms ((expanderQueryList m t)[u.val * D + j.val]'(by simp [hlt, N, D])) :=
      by simp [wt, ws]
    rw [hel, hget, distOracle_apply]
    have hu_eq : (⟨(u.val * D + j.val) / D,
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin (m * m)) = u := Fin.ext hdiv
    have hj_eq : (⟨(u.val * D + j.val) % D, Nat.mod_lt _ (by omega)⟩ : Fin (16 ^ t)) = j :=
      Fin.ext hmod
    exact congrArg₂ dist hu_eq (congrArg₂ G.neighbor hu_eq hj_eq)
  let qStar := oneMedian (Fin N)
  have hq : IsOneMedian qStar := oneMedian_isOneMedian (Fin N)
  obtain ⟨C, τC, -, hC_maj, -, -, hC_core, hτC_nn, hτC_le, u₀, w₀, hτC_eq⟩ :=
    exists_dense_expander_core G (by simpa [hcardV] using hN16) (by simpa [hcardL] using hDpos)
      (by simpa [hcardL] using hD4) ((hspec m).trans hγ_le) qStar
  simp only [Fintype.card_fin] at hC_maj hC_core hτC_le
  set sortedList := mergeSortPure ws
  set sorted := sortedList.toArray
  have hperm : sortedList.Perm ws := by simpa only [ret_mergeSortTimed] using mergeSortTimed_perm ws
  have hpair : sortedList.Pairwise (· ≤ ·) := by
    simpa only [ret_mergeSortTimed] using
      mergeSortTimed_pairwise (fun _ _ _ ↦ le_trans) le_total ws
  have hsorted_mono : ∀ {a b : ℕ} (ha : a < sorted.size) (hb : b < sorted.size),
      a ≤ b → sorted[a] ≤ sorted[b] := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair a b (by simpa [sorted] using ha)
        (by simpa [sorted] using hb) hlt
  have hsorted_nonneg : ∀ (a : ℕ) (ha : a < sorted.size), 0 ≤ sorted[a] := by
    intro a ha
    have hmem : sortedList[a]'(by simpa [sorted] using ha) ∈ ws :=
      hperm.subset (List.getElem_mem _)
    obtain ⟨p, -, hp_eq⟩ := List.mem_map.mp hmem
    have hse : sorted[a] = sortedList[a]'(by simpa [sorted] using ha) := by simp [sorted]
    rw [hse, ← hp_eq, distOracle_apply]
    exact dist_nonneg
  have hτC_mem : τC ∈ sortedList := by
    refine hperm.symm.subset ?_
    rw [← hτC_eq]
    refine List.mem_map.mpr ⟨(u₀, G.neighbor u₀ w₀), ?_, distOracle_apply (Fin N) ms _⟩
    exact List.mem_flatMap.mpr ⟨u₀, List.mem_finRange u₀,
      List.mem_map.mpr ⟨w₀, List.mem_finRange w₀, rfl⟩⟩
  obtain ⟨idxC, hidxC_lt, hidxC_eq⟩ := List.mem_iff_getElem.mp hτC_mem
  have hidxC_sz : idxC < sorted.size := by simpa [sorted] using hidxC_lt
  have hsorted_idxC : sorted.getD idxC 0 = τC := by
    rw [getD_eq_getElem sorted hidxC_sz]
    simpa [sorted] using hidxC_eq
  have hcore_mono : ∀ {τ₁ τ₂ : ℝ}, τ₁ ≤ τ₂ →
      (probeCoreTimed (shearPowNeighborNat m t) N D k wt τ₁).ret.1 ≤
      (probeCoreTimed (shearPowNeighborNat m t) N D k wt τ₂).ret.1 := by
    intro τ₁ τ₂ hle
    obtain ⟨hc1, -, he1, -⟩ :=
      ret_probeCoreTimed_spec (k := k) G _ hnbr wt τ₁ (hwt τ₁)
    obtain ⟨-, hm2, he2, -⟩ :=
      ret_probeCoreTimed_spec (k := k) G _ hnbr wt τ₂ (hwt τ₂)
    rw [he1, he2]
    refine card_le_card (hm2 _ (isDistCore_iff.mpr fun u hu ↦
      (isDistCore_iff.mp hc1 u hu).trans (goodDeg_mono G hle Subset.rfl u)))
  have hidxC_good : N < 2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt
      (sorted.getD idxC 0)).ret.1 := by
    rw [hsorted_idxC]
    obtain ⟨-, hmC, heC, -⟩ := ret_probeCoreTimed_spec (k := k) G _ hnbr wt τC (hwt τC)
    rw [heC]
    have hsub := card_le_card (hmC C hC_core)
    omega
  have hbsearch : ∀ (fuel lo hi : ℕ),
      lo ≤ hi →
      hi ≤ sorted.size →
      hi - lo < 2 ^ fuel →
      lo ≤ idxC →
      (hi < sorted.size →
        N < 2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt (sorted.getD hi 0)).ret.1) →
      (∀ i < lo,
        2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt (sorted.getD i 0)).ret.1 ≤ N) →
      ∃ τStar : ℝ, 0 ≤ τStar ∧ τStar ≤ τC ∧
        let K := activeFinset N (peelCoreTimed (shearPowNeighborNat m t) N D k wt τStar).ret
        let out := (bsearchCoreTimed (shearPowNeighborNat m t) N D k wt sorted 0 fuel lo hi).ret
        IsDistCore G k τStar K ∧ N < 2 * #K ∧ ∃ ho : out < N, ⟨out, ho⟩ ∈ K := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hi hlo hhi hdiff hloC hhi_good hlo_bad
      have heq_lh : hi = lo := by
        rw [Nat.pow_zero] at hdiff
        omega
      subst heq_lh
      have hhi_le : hi ≤ idxC := hloC
      have hhi_sz : hi < sorted.size := lt_of_le_of_lt hhi_le hidxC_sz
      have hgood : N < 2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt
          (sorted.getD hi 0)).ret.1 := hhi_good hhi_sz
      have hτ_le : sorted.getD hi 0 ≤ τC := by
        rw [getD_eq_getElem sorted hhi_sz, ← hsorted_idxC, getD_eq_getElem sorted hidxC_sz]
        exact hsorted_mono hhi_sz hidxC_sz hhi_le
      have hτ_nn : 0 ≤ sorted.getD hi 0 := by
        rw [getD_eq_getElem sorted hhi_sz]
        exact hsorted_nonneg hi hhi_sz
      obtain ⟨hKc, -, hKe, hKp⟩ :=
        ret_probeCoreTimed_spec (k := k) G _ hnbr wt (sorted.getD hi 0) (hwt _)
      refine ⟨sorted.getD hi 0, hτ_nn, hτ_le, ?_⟩
      dsimp only
      rw [ret_bsearchCoreTimed_zero]
      have hpos_p : 0 < (probeCoreTimed (shearPowNeighborNat m t) N D k wt
          (sorted.getD hi 0)).ret.1 := by omega
      exact ⟨hKc, hKe ▸ hgood, hKp hpos_p⟩
    | succ fuel ih =>
      intro lo hi hlo hhi hdiff hloC hhi_good hlo_bad
      by_cases hle : hi ≤ lo
      · have heq : hi = lo := by omega
        subst heq
        have hhi_sz : hi < sorted.size := lt_of_le_of_lt hloC hidxC_sz
        have hgood := hhi_good hhi_sz
        have hτ_le : sorted.getD hi 0 ≤ τC := by
          rw [getD_eq_getElem sorted hhi_sz, ← hsorted_idxC, getD_eq_getElem sorted hidxC_sz]
          exact hsorted_mono hhi_sz hidxC_sz hloC
        have hτ_nn : 0 ≤ sorted.getD hi 0 := by
          rw [getD_eq_getElem sorted hhi_sz]
          exact hsorted_nonneg hi hhi_sz
        obtain ⟨hKc, -, hKe, hKp⟩ :=
          ret_probeCoreTimed_spec (k := k) G _ hnbr wt (sorted.getD hi 0) (hwt _)
        refine ⟨sorted.getD hi 0, hτ_nn, hτ_le, ?_⟩
        dsimp only
        simp only [ret_bsearchCoreTimed_succ, hle, ↓reduceIte]
        have hpos_p : 0 < (probeCoreTimed (shearPowNeighborNat m t) N D k wt
            (sorted.getD hi 0)).ret.1 := by omega
        exact ⟨hKc, hKe ▸ hgood, hKp hpos_p⟩
      · set mid := (lo + hi) / 2
        by_cases hmid_good : N < 2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt
            (sorted.getD mid 0)).ret.1
        · have hmid_diff : mid - lo < 2 ^ fuel := by
            rw [Nat.pow_succ'] at hdiff; omega
          obtain ⟨τs, h1, h2, h3⟩ :=
            ih lo mid (by omega) (by omega) hmid_diff hloC (fun _ ↦ hmid_good) hlo_bad
          refine ⟨τs, h1, h2, ?_⟩
          dsimp only at h3 ⊢
          simpa only [ret_bsearchCoreTimed_succ, hle, ↓reduceIte, mid, hmid_good] using h3
        · have hmid_sz : mid < sorted.size := by omega
          have hmid_bad : 2 * (probeCoreTimed (shearPowNeighborNat m t) N D k wt
              (sorted.getD mid 0)).ret.1 ≤ N := not_lt.mp hmid_good
          have hmid_lt_C : mid + 1 ≤ idxC := by
            by_contra hge
            have hC_le_mid : idxC ≤ mid := by omega
            have hle_τ : sorted.getD idxC 0 ≤ sorted.getD mid 0 := by
              rw [getD_eq_getElem sorted hidxC_sz, getD_eq_getElem sorted hmid_sz]
              exact hsorted_mono hidxC_sz hmid_sz hC_le_mid
            have := hcore_mono hle_τ
            omega
          have hmid_diff : hi - (mid + 1) < 2 ^ fuel := by
            rw [Nat.pow_succ'] at hdiff; omega
          obtain ⟨τs, h1, h2, h3⟩ :=
            ih (mid + 1) hi (by omega) hhi hmid_diff hmid_lt_C hhi_good fun i hi' ↦ by
              have hi_le : i ≤ mid := by omega
              have hi_sz : i < sorted.size := by omega
              have hle_τ : sorted.getD i 0 ≤ sorted.getD mid 0 := by
                rw [getD_eq_getElem sorted hi_sz, getD_eq_getElem sorted hmid_sz]
                exact hsorted_mono hi_sz hmid_sz hi_le
              exact (Nat.mul_le_mul_left 2 (hcore_mono hle_τ)).trans hmid_bad
          refine ⟨τs, h1, h2, ?_⟩
          dsimp only at h3 ⊢
          simpa only [ret_bsearchCoreTimed_succ, hle, ↓reduceIte, mid, hmid_good] using h3
  have hpow_fuel : sorted.size < 2 ^ (Nat.clog 2 sorted.size + 1) :=
    lt_of_le_of_lt (Nat.le_pow_clog (by decide) sorted.size)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨τStar, hτ0, hτC, hK_core, hK_maj, hp, hpK⟩ :=
    hbsearch (Nat.clog 2 sorted.size + 1) 0 sorted.size (Nat.zero_le _) le_rfl
      (by simpa using hpow_fuel) (Nat.zero_le _) (fun h ↦ absurd h (lt_irrefl _))
      (fun _ h ↦ by omega)
  set k₀ := ⌊ε * Real.log (N : ℝ)⌋₊ + 1
  have hk₀_bound : (N : ℝ) ≤ (1 / (16 * ((1 - 1 / 8192 : ℝ) ^ t) ^ 2)) ^ k₀ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_nn : 0 ≤ ε * Real.log (N : ℝ) :=
      mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    have hlt_k₀ : ε * Real.log (N : ℝ) < (k₀ : ℝ) := by
      dsimp only [k₀]
      push_cast
      exact Nat.lt_floor_add_one _
    have hlog_le : Real.log (N : ℝ) ≤ (k₀ : ℝ) * (1 / ε) := by
      rw [mul_one_div, le_div_iff₀ hε]
      linarith [mul_comm ε (Real.log (N : ℝ))]
    calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hN_pos).symm
      _ ≤ Real.exp ((k₀ : ℝ) * (1 / ε)) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.exp (1 / ε)) ^ k₀ := Real.exp_nat_mul (1 / ε) k₀
      _ ≤ (1 / (16 * ((1 - 1 / 8192 : ℝ) ^ t) ^ 2)) ^ k₀ :=
          pow_le_pow_left₀ (Real.exp_pos _).le hR k₀
  have happ := isApproxOneMedian_of_isDistCore G (by rw [Fintype.card_fin]; exact hN16)
    (by rw [Fintype.card_fin]; exact hDpos) (by rw [Fintype.card_fin]; exact hD4)
    hγ_pos hγ_le (hspec m) (Nat.succ_le_succ (Nat.zero_le _))
    (by rw [Fintype.card_fin]; exact hk₀_bound) hq hτ0
    (by rw [Fintype.card_fin]; exact hτC.trans hτC_le)
    (by rw [Fintype.card_fin]; exact hK_core)
    (by rw [Fintype.card_fin]; exact hK_maj) hpK
  have hout_eq : (expanderSelectTimed m t (0 : ℝ) ws).ret =
      (bsearchCoreTimed (shearPowNeighborNat m t) N D k wt sorted 0
        (Nat.clog 2 sorted.size + 1) 0 sorted.size).ret := by
    simp only [ret_expanderSelectTimed_eq, ret_mergeSortTimed, sorted, sortedList, wt, N, D, k]
  refine ⟨hout_eq ▸ hp, ?_⟩
  convert happ using 1
  exact Fin.ext hout_eq

end Papers.arxiv_2201_01436
