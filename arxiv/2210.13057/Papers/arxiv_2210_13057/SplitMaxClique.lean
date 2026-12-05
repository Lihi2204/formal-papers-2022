module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.SplitPEO

import Mathlib.Tactic.Ring

/-!
# Section 3.1: Maximum Clique Size (Proposition 2) and Split Partition Checks

This module formalizes:

- `emMaxClique` + **`prop_maximumclique`** (Proposition 2 / repaired Algorithm 2):
  computing `G.cliqueNum` for any chordal (in particular split) graph from any permutation of its
  `2m` relabeled directed edges in `≤ 7 * sortIO M B (2 * m)` I/Os (`O(sort(m))`, independent of
  `n`).
- `topCliqueStep` & `runTwoStream_topClique_spec`: `O(scan(n + m))` check verifying that the top
  `k` ranked vertices form a clique, returning a missing pair `(i, j)` otherwise.
- `bottomIndepStep` & `foldl_bottomIndep_spec`: `O(scan(m))` check verifying that the bottom
  `n - k` ranked vertices form an independent set, returning the last violating edge `(i, j)`
  otherwise (so `{i + 1, ..., n - k - 1}` is guaranteed independent).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Helper lemmas for `cliqueNum` on `Fin n` -/

theorem cliqueNum_le_n {n : ℕ} (G : SimpleGraph (Fin n)) : G.cliqueNum ≤ n := by
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  rw [← hC.card_eq]
  simpa using Finset.card_le_univ C

theorem comap_cliqueNum_eq {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) :
    (G.comap σ).cliqueNum = G.cliqueNum := by
  classical
  apply le_antisymm
  · obtain ⟨C, hC⟩ := (G.comap σ).exists_isNClique_cliqueNum
    have hclq : G.IsClique ((C.image σ : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact hC.isClique hx hy (fun h => hab (congrArg σ h))
    have hle := hclq.card_le_cliqueNum
    rwa [Finset.card_image_of_injective _ σ.injective, hC.card_eq] at hle
  · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    have hclq : (G.comap σ).IsClique ((C.image σ.symm : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      change G.Adj (σ (σ.symm x)) (σ (σ.symm y))
      rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact hC.isClique hx hy (fun h => hab (congrArg σ.symm h))
    have hle := hclq.card_le_cliqueNum
    rwa [Finset.card_image_of_injective _ σ.symm.injective, hC.card_eq] at hle

/-! ### Repaired Algorithm 2 & Proposition 2 (`emMaxClique`, `prop_maximumclique`) -/

/-- Scan-fold step computing `max_v (|H(v)| + 1)` over all vertices with `H(v) ≠ ∅` in
`dirEdgeArray W H`. State: `(Option (Fin W × Fin W) × Fin W)` = `(curV_and_cnt, bestMax)`. -/
@[expose]
def maxHigherStep {W : ℕ} [NeZero W] :
    (Option (Fin W × Fin W) × Fin W) → EMElem W → (Option (Fin W × Fin W) × Fin W)
  | (cur, best), e =>
      if e.f0.val < e.f1.val then
        let cnt' : ℕ :=
          match cur with
          | some (cv, c) => if cv = e.f0 then c.val + 1 else 1
          | none => 1
        (some (e.f0, finOfNat W cnt'), finOfNat W (max best.val (cnt' + 1)))
      else
        (cur, best)

private theorem foldl_maxHigher_vertex {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n)
    (cur : Option (Fin W × Fin W)) (best : Fin W)
    (hcur : ∀ c cnt, cur = some (c, cnt) → c.val < v.val)
    (hbest : best.val ≤ n) :
    let res := ((adjList H v).map fun u => mkElem W v.val u.val 0 0).foldl
      (maxHigherStep (W := W)) (cur, best)
    (∀ c cnt, res.1 = some (c, cnt) → c.val ≤ v.val) ∧
      res.2.val = max best.val
        (if (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
          (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1
        else 0) := by
  have hvW : v.val < W := by omega
  have hgen : ∀ (us : List (Fin n)), us.Nodup →
      ∀ (cur₀ : Option (Fin W × Fin W)) (b₀ : Fin W),
        b₀.val ≤ n →
        (∀ c cnt, cur₀ = some (c, cnt) →
          c.val < v.val ∨
            (c.val = v.val ∧ cnt.val + (us.filter fun u => decide (v < u)).length ≤ n - 1)) →
        let r := (us.map fun u => mkElem W v.val u.val 0 0).foldl
          (maxHigherStep (W := W)) (cur₀, b₀)
        (∀ c cnt, r.1 = some (c, cnt) → c.val ≤ v.val) ∧
          r.2.val =
            match cur₀ with
            | some (c, cnt) =>
                if c.val = v.val then
                  max b₀.val (if (us.filter fun u => decide (v < u)).length = 0 then 0
                    else cnt.val + (us.filter fun u => decide (v < u)).length + 1)
                else
                  max b₀.val (if (us.filter fun u => decide (v < u)).length = 0 then 0
                    else (us.filter fun u => decide (v < u)).length + 1)
            | none =>
                max b₀.val (if (us.filter fun u => decide (v < u)).length = 0 then 0
                  else (us.filter fun u => decide (v < u)).length + 1) := by
    intro us
    induction us with
    | nil =>
        intro _ cur₀ b₀ hb₀ hcur₀
        dsimp only
        simp only [List.map_nil, List.foldl_nil, List.filter_nil, List.length_nil, ↓reduceIte,
          Nat.max_zero]
        refine ⟨fun c cnt heq => ?_, ?_⟩
        · rcases hcur₀ c cnt heq with h | ⟨h, _⟩ <;> omega
        · cases cur₀ with
          | none => rfl
          | some p => by_cases h : p.1.val = v.val <;> simp [h]
    | cons a atail ih =>
        intro hnd cur₀ b₀ hb₀ hcur₀
        rw [List.nodup_cons] at hnd
        have hflen_le : ((a :: atail).filter fun u => decide (v < u)).length ≤ n - 1 := by
          have hsub : ((a :: atail).filter fun u => decide (v < u)).toFinset ⊆
              (Finset.univ : Finset (Fin n)).erase v := fun u hu => by
            rw [List.mem_toFinset, List.mem_filter] at hu
            simp only [decide_eq_true_eq] at hu
            exact Finset.mem_erase.mpr ⟨hu.2.ne', Finset.mem_univ u⟩
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup ((List.nodup_cons.mpr hnd).filter _),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at hcard
          exact hcard
        have haW : a.val < W := by omega
        have he_f0 : (mkElem W v.val a.val 0 0).f0 = ⟨v.val, hvW⟩ := by
          ext; simp [finOfNat_val hvW]
        have he_f1 : (mkElem W v.val a.val 0 0).f1 = ⟨a.val, haW⟩ := by
          ext; simp [finOfNat_val haW]
        dsimp only
        rw [List.map_cons, List.foldl_cons]
        by_cases hva : v < a
        · have hv_lt_a : v.val < a.val := hva
          have hfa : ((a :: atail).filter fun u => decide (v < u)).length =
              (atail.filter fun u => decide (v < u)).length + 1 := by
            simp [hva]
          have h2n : 2 ≤ n := by have := a.isLt; omega
          cases cur₀ with
          | none =>
              have hstep : maxHigherStep (none, b₀) (mkElem W v.val a.val 0 0) =
                  (some (⟨v.val, hvW⟩, finOfNat W 1), finOfNat W (max b₀.val 2)) := by
                simp only [maxHigherStep, he_f0, he_f1, hv_lt_a, ↓reduceIte]
              rw [hstep]
              have h1W : 1 < W := by omega
              have h2W : max b₀.val 2 < W := by omega
              have hb1_le : (finOfNat W (max b₀.val 2)).val ≤ n := by
                rw [finOfNat_val h2W]; omega
              have ⟨h1, h2⟩ := ih hnd.2 (some (⟨v.val, hvW⟩, finOfNat W 1))
                (finOfNat W (max b₀.val 2)) hb1_le (fun c cnt heq => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  exact Or.inr ⟨rfl, by rw [finOfNat_val h1W]; omega⟩)
              refine ⟨h1, ?_⟩
              rw [h2, hfa]
              simp only [↓reduceIte, finOfNat_val h2W, finOfNat_val h1W, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              by_cases ht0 : (atail.filter fun u => decide (v < u)).length = 0
              · rw [ht0]; simp only [↓reduceIte]; omega
              · simp only [ht0, ↓reduceIte]; omega
          | some p =>
              rcases p with ⟨c, cnt⟩
              by_cases hcv : c.val = v.val
              · have hceq : c = ⟨v.val, hvW⟩ := Fin.ext hcv
                have hcnt_le : cnt.val + ((a :: atail).filter fun u => decide (v < u)).length ≤
                    n - 1 := by
                  rcases hcur₀ c cnt rfl with h | ⟨_, hle⟩
                  · omega
                  · exact hle
                have hc1W : cnt.val + 1 < W := by omega
                have hmbW : max b₀.val (cnt.val + 1 + 1) < W := by omega
                have hstep : maxHigherStep (some (c, cnt), b₀) (mkElem W v.val a.val 0 0) =
                    (some (⟨v.val, hvW⟩, finOfNat W (cnt.val + 1)),
                      finOfNat W (max b₀.val (cnt.val + 1 + 1))) := by
                  simp only [maxHigherStep, he_f0, he_f1, hv_lt_a, ↓reduceIte, hceq]
                rw [hstep]
                have ⟨h1, h2⟩ := ih hnd.2 (some (⟨v.val, hvW⟩, finOfNat W (cnt.val + 1)))
                  (finOfNat W (max b₀.val (cnt.val + 1 + 1)))
                  (by rw [finOfNat_val hmbW]; omega)
                  (fun c' cnt' heq => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    exact Or.inr ⟨rfl, by rw [finOfNat_val hc1W]; omega⟩)
                refine ⟨h1, ?_⟩
                rw [h2, hfa]
                simp only [hcv, ↓reduceIte, finOfNat_val hmbW, finOfNat_val hc1W,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false]
                by_cases ht0 : (atail.filter fun u => decide (v < u)).length = 0
                · rw [ht0]; simp only [↓reduceIte]; omega
                · simp only [ht0, ↓reduceIte]; omega
              · have hcne : c ≠ ⟨v.val, hvW⟩ := fun h => hcv (congrArg Fin.val h)
                have hstep : maxHigherStep (some (c, cnt), b₀) (mkElem W v.val a.val 0 0) =
                    (some (⟨v.val, hvW⟩, finOfNat W 1), finOfNat W (max b₀.val 2)) := by
                  simp only [maxHigherStep, he_f0, he_f1, hv_lt_a, ↓reduceIte, hcne]
                rw [hstep]
                have h1W : 1 < W := by omega
                have h2W : max b₀.val 2 < W := by omega
                have ⟨h1, h2⟩ := ih hnd.2 (some (⟨v.val, hvW⟩, finOfNat W 1))
                  (finOfNat W (max b₀.val 2)) (by rw [finOfNat_val h2W]; omega)
                  (fun c' cnt' heq => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    exact Or.inr ⟨rfl, by rw [finOfNat_val h1W]; omega⟩)
                refine ⟨h1, ?_⟩
                rw [h2, hfa]
                simp only [hcv, ↓reduceIte, finOfNat_val h2W, finOfNat_val h1W,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false]
                by_cases ht0 : (atail.filter fun u => decide (v < u)).length = 0
                · rw [ht0]; simp only [↓reduceIte]; omega
                · simp only [ht0, ↓reduceIte]; omega
        · have hv_nlt_a : ¬ v.val < a.val := hva
          have hfa : ((a :: atail).filter fun u => decide (v < u)).length =
              (atail.filter fun u => decide (v < u)).length := by
            simp [hva]
          have hstep : maxHigherStep (cur₀, b₀) (mkElem W v.val a.val 0 0) = (cur₀, b₀) := by
            simp only [maxHigherStep, he_f0, he_f1, hv_nlt_a, ↓reduceIte]
          rw [hstep]
          have ⟨h1, h2⟩ := ih hnd.2 cur₀ b₀ hb₀ (fun c cnt heq => by
            rcases hcur₀ c cnt heq with h | ⟨heqv, hle⟩
            · exact Or.inl h
            · exact Or.inr ⟨heqv, by rw [← hfa]; exact hle⟩)
          exact ⟨h1, by rw [h2, hfa]⟩
  have ⟨h1, h2⟩ := hgen (adjList H v) (adjList_nodup H v) cur best hbest
    (fun c cnt heq => Or.inl (hcur c cnt heq))
  have hcard_eq : ((adjList H v).filter fun u => decide (v < u)).length =
      (higherNeighbors H (Equiv.refl (Fin n)) v).card := by
    have hnd : ((adjList H v).filter fun u => decide (v < u)).Nodup :=
      (adjList_nodup H v).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext u
    simp [List.mem_toFinset, mem_adjList, mem_higherNeighbors, and_comm]
  refine ⟨h1, ?_⟩
  rw [h2, hcard_eq]
  have hne_iff : (higherNeighbors H (Equiv.refl (Fin n)) v).card = 0 ↔
      ¬ (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty := by
    rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]
  cases cur with
  | none =>
      by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
      · have h0 : (higherNeighbors H (Equiv.refl (Fin n)) v).card ≠ 0 := fun h =>
          (hne_iff.mp h) hne
        simp [hne, h0]
      · have h0 : (higherNeighbors H (Equiv.refl (Fin n)) v).card = 0 := hne_iff.mpr hne
        simp [hne, h0]
  | some p =>
      have hne_cv : p.1.val ≠ v.val := ne_of_lt (hcur p.1 p.2 rfl)
      simp only [hne_cv, ↓reduceIte]
      by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
      · have h0 : (higherNeighbors H (Equiv.refl (Fin n)) v).card ≠ 0 := fun h =>
          (hne_iff.mp h) hne
        simp [hne, h0]
      · have h0 : (higherNeighbors H (Equiv.refl (Fin n)) v).card = 0 := hne_iff.mpr hne
        simp [hne, h0]

private theorem foldl_maxHigher_dirEdge {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hpeo : H.IsPerfectElimination (Equiv.refl (Fin n))) :
    let best := ((dirEdgeArray W H).foldl (maxHigherStep (W := W)) (none, ⟨0, NeZero.pos W⟩)).2.val
    (if best = 0 then (if n = 0 then 0 else 1) else best) = H.cliqueNum := by
  have htake : ∀ (k : ℕ), k ≤ n →
      let res := (((List.finRange n).take k).flatMap
        fun v => (adjList H v).map fun u => mkElem W v.val u.val 0 0).foldl
        (maxHigherStep (W := W)) (none, ⟨0, NeZero.pos W⟩)
      (∀ c cnt, res.1 = some (c, cnt) → c.val < k) ∧
        res.2.val ≤ n ∧
        res.2.val = ((Finset.univ.filter fun v : Fin n => v.val < k).sup fun v =>
          if (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
            (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1
          else 0) := by
    intro k hk
    induction k with
    | zero =>
        simp
    | succ k' ih =>
        have hk'lt : k' < n := by omega
        have ⟨h1, hle, hsup⟩ := ih (by omega)
        have htk : (List.finRange n).take (k' + 1) =
            (List.finRange n).take k' ++ [⟨k', hk'lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only
        rw [htk, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
        have ⟨hv1, hv2⟩ := foldl_maxHigher_vertex hnW H ⟨k', hk'lt⟩ _ _ h1 hle
        have hfilt : (Finset.univ.filter fun v : Fin n => v.val < k' + 1) =
            insert ⟨k', hk'lt⟩ (Finset.univ.filter fun v : Fin n => v.val < k') := by
          ext v; simp [Fin.ext_iff]; omega
        have hcard_le : (higherNeighbors H (Equiv.refl (Fin n)) ⟨k', hk'lt⟩).card + 1 ≤ n := by
          have hsub : higherNeighbors H (Equiv.refl (Fin n)) ⟨k', hk'lt⟩ ⊆
              (Finset.univ : Finset (Fin n)).erase ⟨k', hk'lt⟩ := fun u hu =>
            Finset.mem_erase.mpr ⟨(mem_higherNeighbors.mp hu).1.ne', Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc
          omega
        refine ⟨fun c cnt heq => Nat.lt_succ_of_le (hv1 c cnt heq), ?_, ?_⟩
        · rw [hv2]; split_ifs <;> omega
        · rw [hv2, hsup, hfilt, Finset.sup_insert]
          exact Nat.max_comm _ _
  have hfull' : ((dirEdgeArray W H).foldl (maxHigherStep (W := W))
      (none, ⟨0, NeZero.pos W⟩)).2.val =
      (Finset.univ : Finset (Fin n)).sup (fun v =>
        if (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
          (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1
        else 0) := by
    have h := (htake n le_rfl).2.2
    rw [List.take_of_length_le (by simp)] at h
    have huniv : (Finset.univ.filter fun v : Fin n => v.val < n) = Finset.univ := by
      ext v; simp
    rw [huniv] at h
    exact h
  dsimp only
  rw [hfull']
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero']
    have hle0 := cliqueNum_le_n H
    omega
  · have hsup_eq := cliqueNum_eq_sup_higherNeighbors_add_one hpeo
    rw [hsup_eq]
    set f : Fin n → ℕ := fun v =>
      if (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
        (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1
      else 0
    by_cases hany : ∃ v : Fin n, (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hany
      have hge2 : 2 ≤ (Finset.univ : Finset (Fin n)).sup f := by
        have h1 : 2 ≤ f v₀ := by
          dsimp only [f]; simp only [hv₀, ↓reduceIte]
          have := Finset.card_pos.mpr hv₀; omega
        exact le_trans h1 (Finset.le_sup (f := f) (Finset.mem_univ v₀))
      have hne0 : (Finset.univ : Finset (Fin n)).sup f ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      apply le_antisymm
      · refine Finset.sup_le fun v _ => ?_
        dsimp only [f]
        split_ifs
        · exact Finset.le_sup (f := fun v : Fin n =>
            (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1) (Finset.mem_univ v)
        · exact Nat.zero_le _
      · refine Finset.sup_le fun v _ => ?_
        by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
        · have hle := Finset.le_sup (f := f) (Finset.mem_univ v)
          dsimp only [f] at hle
          simp only [hne, ↓reduceIte] at hle
          exact hle
        · have hc0 : (higherNeighbors H (Equiv.refl (Fin n)) v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty.mp hne]
          omega
    · push Not at hany
      have hzero : (Finset.univ : Finset (Fin n)).sup f = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun v _ => ?_
        dsimp only [f]
        simp [hany v]
      simp only [hzero, hn0, ↓reduceIte]
      symm
      apply le_antisymm
      · refine Finset.sup_le fun v _ => ?_
        rw [hany v, Finset.card_empty]
      · have h0lt : 0 < n := Nat.pos_of_ne_zero hn0
        have := Finset.le_sup (f := fun v : Fin n =>
          (higherNeighbors H (Equiv.refl (Fin n)) v).card + 1) (Finset.mem_univ (⟨0, h0lt⟩ : Fin n))
        omega

/-- First-order EM program (repaired Algorithm 2) computing `G.cliqueNum` from any permutation of
the relabeled directed edge list `dirEdgeArray W (G.comap σ)` in `O(sort(m))` I/Os (independent
of `n`). Input: `(inBase, n, twoM, scratchBase, sortedOutBase)`. Output: `Fin W`. -/
@[expose]
def emMaxClique {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) (Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (inBase, _, twoM, scrBase, outBase) := inp
        (inp, (inBase, finOfNat W (numBlocks B twoM.val), scrBase, outBase))).comp
      (((emSort (W := W) (M := M) (B := B) (leF0F1 (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In (Fin W) :=
    (EMProg.pure fun inp =>
        let (_, n, twoM, _, outBase) := inp
        (n, (outBase, finOfNat W (numBlocks B twoM.val),
          ((none : Option (Fin W × Fin W)), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      (((emScanFold (W := W) (M := M) (B := B) (by omega)
          (maxHigherStep (W := W))).first (Fin W)).comp
        (EMProg.pure fun (n, (_, best)) =>
          if best.val = 0 then (if n.val = 0 then ⟨0, NeZero.pos W⟩ else finOfNat W 1) else best))
  s1.comp s2

/-- **Proposition 2 (`prop:maximumclique`, `main.tex` L252–262; repaired Algorithm 2)**:
computing the maximum clique size `G.cliqueNum` of any chordal graph (in particular any split
graph) given a PEO `σ` and any permutation `xs` of its `2m` relabeled directed edges requires
`≤ 7 * sortIO M B (2 * m)` I/Os (`O(sort(m))`, strictly independent of `n`). -/
theorem prop_maximumclique {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hpeo : G.IsPerfectElimination σ)
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {inBase scrBase outBase : Fin W} {xs : List (EMElem W)}
    (hperm : xs.Perm (dirEdgeArray W (G.comap σ)))
    (hdisj_io : outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ inBase.val ∨
      inBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ outBase.val)
    (hdisj_is : scrBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ inBase.val ∨
      inBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisj_so : outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val ∨
      scrBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hxs : DiskSlice cfg.disk B inBase.val xs) :
    ∃ cfg' io,
      (emMaxClique (W := W) (M := M) (B := B) hF).Run
        (inBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, hmW⟩, scrBase, outBase) cfg
        ⟨G.cliqueNum, by have := cliqueNum_le_n G; omega⟩ cfg' io ∧
      io ≤ 7 * sortIO M B (2 * G.edgeFinset.card) ∧
      DiskSlice cfg'.disk B outBase.val (dirEdgeArray W (G.comap σ)) ∧
      (∀ a,
        (a < outBase.val ∨ outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < scrBase.val ∨ scrBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set H := G.comap σ
  have hcard_comap : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  set twoM := 2 * G.edgeFinset.card
  have hdl : (dirEdgeArray W H).length = twoM := by rw [dirEdgeArray_length, hcard_comap]
  have hxl : xs.length = twoM := by rw [hperm.length_eq, hdl]
  have hnbMW : numBlocks B twoM < W := by have := numBlocks_le_self (B := B) (N := twoM) hB; omega
  have hfnM : finOfNat W (numBlocks B (2 * G.edgeFinset.card)) = ⟨numBlocks B twoM, hnbMW⟩ := by
    ext; exact finOfNat_val hnbMW
  -- Step 1: sort xs by leF0F1 into outBase
  obtain ⟨ys, cfg₁, io₁, hrun₁, hio₁, hperm₁, hpw₁, hds₁, hout₁⟩ :=
    emSort_run hB hF (leF0F1 (W := W)) leF0F1_trans leF0F1_total
      (inBase := inBase) (scratchBase := scrBase) (outBase := outBase) (xs := xs)
      (by rw [hxl]; exact hmW)
      (by rw [hxl]; exact hdisj_io)
      (by rw [hxl]; exact hdisj_is)
      (by rw [hxl]; exact hdisj_so)
      hwf hxs
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hys_perm : ys.Perm (dirEdgeArray W H) := hperm₁.trans hperm
  have hys_eq : ys = dirEdgeArray W H := by
    apply eq_of_perm_pairwise hys_perm hpw₁ (dirEdgeArray_pairwise_leF0F1 (by omega) H)
    intro a ha b hb h1 h2
    have ha' := (mem_dirEdgeArray_iff H).mp (hys_perm.subset ha)
    have hb' := (mem_dirEdgeArray_iff H).mp (hys_perm.subset hb)
    obtain ⟨v₁, u₁, _, rfl⟩ := ha'
    obtain ⟨v₂, u₂, _, rfl⟩ := hb'
    simp only [leF0F1_eq_true, mkElem_eq_mk,
      finOfNat_val (by omega : v₁.val < W), finOfNat_val (by omega : u₁.val < W),
      finOfNat_val (by omega : v₂.val < W), finOfNat_val (by omega : u₂.val < W)] at h1 h2
    have hv : v₁ = v₂ := Fin.ext (by omega)
    have hu : u₁ = u₂ := Fin.ext (by omega)
    subst hv; subst hu; rfl
  rw [hys_eq] at hds₁
  -- Step 2: fold maxHigherStep over dirEdgeArray W H
  obtain ⟨frames₂, hrun₂⟩ := emScanFold_run hB (by omega) (maxHigherStep (W := W))
    (base := outBase) (xs := dirEdgeArray W H) (by rw [hdl]; exact hnbMW)
    (none, ⟨0, NeZero.pos W⟩) cfg₁ hwf₁ hds₁
  have hpeo_H : H.IsPerfectElimination (Equiv.refl (Fin n)) := by
    simpa [H, SimpleGraph.isPerfectElimination_iff] using hpeo
  have hclq_eq : H.cliqueNum = G.cliqueNum := comap_cliqueNum_eq G σ
  have hfold_val := foldl_maxHigher_dirEdge hnW H hpeo_H
  dsimp only at hfold_val
  rw [hclq_eq] at hfold_val
  have hclqW : G.cliqueNum < W := by have := cliqueNum_le_n G; omega
  have hout_fin : (let best := ((dirEdgeArray W H).foldl (maxHigherStep (W := W))
        (none, ⟨0, NeZero.pos W⟩)).2
      if best.val = 0 then (if n = 0 then ⟨0, NeZero.pos W⟩ else finOfNat W 1) else best) =
      ⟨G.cliqueNum, hclqW⟩ := by
    dsimp only
    ext
    by_cases hb0 : ((dirEdgeArray W H).foldl (maxHigherStep (W := W))
        (none, ⟨0, NeZero.pos W⟩)).2.val = 0
    · simp only [hb0, ↓reduceIte] at hfold_val ⊢
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte] at hfold_val ⊢; exact hfold_val
      · simp only [hn0, ↓reduceIte] at hfold_val ⊢
        rw [finOfNat_val (by omega : 1 < W)]; exact hfold_val
    · simp only [hb0, ↓reduceIte] at hfold_val ⊢; exact hfold_val
  have hio_tot : io₁ + numBlocks B twoM ≤ 7 * sortIO M B twoM := by
    rw [hxl] at hio₁
    have hnb : numBlocks B twoM ≤ sortIO M B twoM :=
      (numBlocks_le_scanIO B twoM).trans (scanIO_le_sortIO M B twoM)
    omega
  have hrun₁' := hrun₁; simp only [hxl] at hrun₁'
  have hrun₂' := hrun₂; simp only [hdl] at hrun₂'
  refine ⟨⟨frames₂, cfg₁.disk⟩, io₁ + numBlocks B twoM, ?_, hio_tot, hds₁,
    fun a ha1 ha2 => hout₁ a (by rwa [hxl]) (by rwa [hxl])⟩
  dsimp only [emMaxClique]
  let inp0 := (inBase, (⟨n, by omega⟩ : Fin W), (⟨2 * G.edgeFinset.card, hmW⟩ : Fin W),
    scrBase, outBase)
  refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
  · rw [← Nat.zero_add io₁]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    simp only [inp0, hfnM]
    simpa only [Nat.add_zero] using
      EMProg.run_comp hwf (EMProg.run_first _ hrun₁') (EMProg.run_pure _ _ cfg₁)
  · rw [← Nat.zero_add (numBlocks B twoM)]
    refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
    simp only [inp0, hfnM]
    convert EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (by
      simpa only [hout_fin] using
        EMProg.run_pure (W := W) (M := M) (B := B)
          (fun p : Fin W × (Option (Fin W × Fin W) × Fin W) =>
            if p.2.2.val = 0 then (if p.1.val = 0 then ⟨0, NeZero.pos W⟩ else finOfNat W 1)
            else p.2.2)
          (⟨n, by omega⟩, (dirEdgeArray W H).foldl (maxHigherStep (W := W))
            (none, ⟨0, NeZero.pos W⟩)) ⟨frames₂, cfg₁.disk⟩) using 1

/-! ### Top-`k` Clique Check & Bottom-`(n - k)` Independent-Set Check -/

/-- Two-stream step checking that every pair `v < u < n` with `v` from `L = [n - k, ..., n - 1]`
appears in `R = dirEdgeArray W H`, emitting `0` blocks and returning the first missing pair
`(v, u)` if any. State: `(nF, nextU, fail)`. -/
@[expose]
def topCliqueStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W × Option (Fin W × Fin W)) → Option (EMElem W) → Option (EMElem W) →
      (Fin W × Fin W × Option (Fin W × Fin W)) × Bool × Bool × Option (EMElem W)
  | (nF, nu, some p), some _, _ => ((nF, nu, some p), true, false, none)
  | (nF, nu, some p), none, some _ => ((nF, nu, some p), false, true, none)
  | (nF, nu, some p), none, none => ((nF, nu, some p), false, false, none)
  | (nF, nu, none), some v, some e =>
      if e.f0.val < v.f0.val then
        ((nF, nu, none), false, true, none)
      else if e.f0.val = v.f0.val then
        if e.f1.val < nu.val then
          ((nF, nu, none), false, true, none)
        else if e.f1.val = nu.val then
          ((nF, finOfNat W (nu.val + 1), none), false, true, none)
        else
          ((nF, nu, some (v.f0, nu)), true, false, none)
      else
        if nu.val < nF.val then
          ((nF, nu, some (v.f0, nu)), true, false, none)
        else
          ((nF, finOfNat W (v.f0.val + 2), none), true, false, none)
  | (nF, nu, none), some v, none =>
      if nu.val < nF.val then
        ((nF, nu, some (v.f0, nu)), true, false, none)
      else
        ((nF, finOfNat W (v.f0.val + 2), none), true, false, none)
  | (nF, nu, none), none, some _ => ((nF, nu, none), false, true, none)
  | (nF, nu, none), none, none => ((nF, nu, none), false, false, none)

private theorem runTwoStream_topClique_some {W : ℕ} [NeZero W] (nF nu : Fin W)
    (p : Fin W × Fin W) (xs ys : List (EMElem W)) :
    runTwoStream (topCliqueStep (W := W)) (nF, nu, some p) xs ys = ((nF, nu, some p), []) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [topCliqueStep]
              exact ih yt.length (by simp at hd; omega) [] yt (by simp)
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [topCliqueStep]
              exact ih xt.length (by simp at hd; omega) xt [] (by simp)
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [topCliqueStep, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
              exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl

theorem runTwoStream_topClique_spec {W n : ℕ} [NeZero W] (hnW : n + 2 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (lo : ℕ) (hlo : lo ≤ n) :
    let vs := ((List.range (n - lo)).map fun j => mkElem W (lo + j) 0 0 0)
    let r := runTwoStream (topCliqueStep (W := W))
      (⟨n, by omega⟩, ⟨lo + 1, by omega⟩, none) vs (dirEdgeArray W H)
    r.2 = [] ∧
      (r.1.2.2 = none → H.IsClique {v : Fin n | lo ≤ v.val}) ∧
      (∀ iF jF, r.1.2.2 = some (iF, jF) →
        ∃ (i j : Fin n), i.val = iF.val ∧ j.val = jF.val ∧ lo ≤ i.val ∧ i < j ∧ ¬ H.Adj i j) := by
  have hgen : ∀ (v : ℕ), v ≤ n → ∀ (nu : ℕ), v + 1 ≤ nu → (hnu2 : nu ≤ n) →
      ∀ (es : List (EMElem W)),
        es.Pairwise (fun a b =>
          a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val)) →
        (∀ e ∈ es, ∃ a b : Fin n, H.Adj a b ∧ e = mkElem W a.val b.val 0 0) →
        (∀ (a b : Fin n), H.Adj a b →
          (v < a.val ∨ (a.val = v ∧ nu ≤ b.val)) → mkElem W a.val b.val 0 0 ∈ es) →
        (∀ (u : Fin n), v < u.val → u.val < nu → ∀ hv : v < n, H.Adj ⟨v, hv⟩ u) →
        let vs := (List.range (n - v)).map fun j => mkElem W (v + j) 0 0 0
        let r := runTwoStream (topCliqueStep (W := W))
          (⟨n, by omega⟩, ⟨nu, by omega⟩, none) vs es
        r.2 = [] ∧
          (r.1.2.2 = none → ∀ a b : Fin n, v ≤ a.val → a < b → H.Adj a b) ∧
          (∀ iF jF, r.1.2.2 = some (iF, jF) →
            ∃ (i j : Fin n), i.val = iF.val ∧ j.val = jF.val ∧ v ≤ i.val ∧ i < j ∧
              ¬ H.Adj i j) := by
    intro v hv nu hnu1 hnu2 es
    generalize hd : (n - v) + es.length = d
    induction d using Nat.strongRecOn generalizing v hv nu hnu1 hnu2 es with
    | ind d ih =>
        intro hpw hsub hcov hprev
        dsimp only
        by_cases hvn : v = n
        · subst v
          simp only [Nat.sub_self, List.range_zero, List.map_nil]
          have hnil : ∀ l : List (EMElem W),
              runTwoStream (topCliqueStep (W := W)) (⟨n, by omega⟩, ⟨nu, by omega⟩, none) [] l =
                ((⟨n, by omega⟩, ⟨nu, by omega⟩, none), []) := by
            intro l; induction l with
            | nil => simp [runTwoStream_nil_nil]
            | cons _ tl ihl => simp [runTwoStream_nil_cons, topCliqueStep, ihl]
          rw [hnil]
          exact ⟨rfl, fun _ a _ ha _ => by omega, fun _ _ h => by simp at h⟩
        · have hvlt : v < n := by omega
          have hvs_cons : ((List.range (n - v)).map fun j => mkElem W (v + j) 0 0 0) =
              mkElem W v 0 0 0 :: ((List.range (n - (v + 1))).map fun j =>
                mkElem W (v + 1 + j) 0 0 0) := by
            have hsub1 : n - v = (n - (v + 1)) + 1 := by omega
            rw [hsub1, List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero]
            congr 1; apply List.map_congr_left; intro j _
            simp [Nat.add_assoc, Nat.add_comm 1 j]
          rw [hvs_cons]
          have hvW : v < W := by omega
          have hvf0 : (mkElem W v 0 0 0).f0 = ⟨v, hvW⟩ := by
            ext; simp [finOfNat_val hvW]
          cases es with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [topCliqueStep, hvf0]
              by_cases hlt : nu < n
              · simp only [hlt, ↓reduceIte]
                rw [runTwoStream_topClique_some]
                refine ⟨rfl, fun h => by simp at h, fun iF jF heq => ?_⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                refine ⟨⟨v, hvlt⟩, ⟨nu, hlt⟩, rfl, rfl, le_rfl,
                  Fin.lt_def.mpr (by dsimp only; omega), fun hadj => ?_⟩
                have := hcov ⟨v, hvlt⟩ ⟨nu, hlt⟩ hadj (Or.inr ⟨rfl, le_rfl⟩)
                simp at this
              · have hfn2' : finOfNat W (v + 2) = ⟨v + 2, by omega⟩ := by
                  ext; exact finOfNat_val (by omega)
                simp only [hlt, ↓reduceIte, hfn2']
                by_cases hv1n : v + 1 = n
                · have hnil : ((List.range (n - (v + 1))).map fun j =>
                      mkElem W (v + 1 + j) 0 0 0) = [] := by
                    rw [hv1n, Nat.sub_self]; simp
                  rw [hnil, runTwoStream_nil_nil]
                  refine ⟨rfl, fun _ a b ha hab => ?_, fun _ _ h => by simp at h⟩
                  have : a.val < b.val := hab
                  have : b.val < n := b.isLt
                  omega
                · have ⟨h2, hn, hs⟩ := ih (n - (v + 1) + 0) (by simp at hd; omega)
                    (v + 1) (by omega) (v + 2) (by omega) (by omega) [] (by simp)
                    List.Pairwise.nil (fun _ h => by simp at h)
                    (fun a b hab hcond => hcov a b hab
                      (Or.inl (by rcases hcond with h | ⟨h, _⟩ <;> omega)))
                    (fun u hu1 hu2 _ => by omega)
                  refine ⟨h2, fun hnone a b ha hab => ?_, fun iF jF heq => ?_⟩
                  · by_cases hav : a.val = v
                    · have ha_eq : a = ⟨v, hvlt⟩ := Fin.ext hav
                      rw [ha_eq]; exact hprev b (by omega) (by omega) hvlt
                    · exact hn hnone a b (by omega) hab
                  · obtain ⟨i, j, hi, hj, hvi, hij, hnadj⟩ := hs iF jF heq
                    exact ⟨i, j, hi, hj, by omega, hij, hnadj⟩
          | cons e et =>
              rw [List.pairwise_cons] at hpw
              obtain ⟨ea, eb, headj, rfl⟩ := hsub e List.mem_cons_self
              have hea_f0 : (mkElem W ea.val eb.val 0 0).f0.val = ea.val := by
                simp [finOfNat_val (by omega : ea.val < W)]
              have heb_f1 : (mkElem W ea.val eb.val 0 0).f1.val = eb.val := by
                simp [finOfNat_val (by omega : eb.val < W)]
              rw [runTwoStream_cons_cons]; simp only [topCliqueStep, hvf0, hea_f0, heb_f1]
              by_cases hlt_v : ea.val < v
              · simp only [hlt_v, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                have hrec := ih ((n - v) + et.length) (by simp at hd ⊢; omega) v hv nu hnu1 hnu2 et
                  rfl hpw.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                  (fun a b hab hcond => by
                    have hm := hcov a b hab hcond
                    rcases List.mem_cons.mp hm with heq | hmt
                    · have h0 := congrArg (fun x : EMElem W => x.f0.val) heq
                      simp only [mkElem_eq_mk,
                        finOfNat_val (by omega : a.val < W),
                        finOfNat_val (by omega : ea.val < W)] at h0
                      rcases hcond with h | ⟨h, _⟩ <;> omega
                    · exact hmt) hprev
                simpa only [hvs_cons] using hrec
              · by_cases heq_v : ea.val = v
                · simp only [heq_v, lt_irrefl, ↓reduceIte]
                  by_cases hlt_u : eb.val < nu
                  · simp only [hlt_u, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                    have hrec := ih ((n - v) + et.length) (by simp at hd ⊢; omega) v hv nu hnu1 hnu2
                      et rfl hpw.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                      (fun a b hab hcond => by
                        have hm := hcov a b hab hcond
                        rcases List.mem_cons.mp hm with heq | hmt
                        · have h0 := congrArg (fun x : EMElem W => x.f0.val) heq
                          have h1 := congrArg (fun x : EMElem W => x.f1.val) heq
                          simp only [mkElem_eq_mk,
                            finOfNat_val (by omega : a.val < W),
                            finOfNat_val (by omega : ea.val < W),
                            finOfNat_val (by omega : b.val < W),
                            finOfNat_val (by omega : eb.val < W)] at h0 h1
                          rcases hcond with h | ⟨h, h2⟩ <;> omega
                        · exact hmt) hprev
                    simpa only [hvs_cons] using hrec
                  · by_cases heq_u : eb.val = nu
                    · have hnu1_fn : finOfNat W (nu + 1) = ⟨nu + 1, by omega⟩ := by
                        ext; exact finOfNat_val (by omega)
                      simp only [heq_u, lt_irrefl, ↓reduceIte, Bool.or_false, Bool.not_true,
                        Bool.false_eq_true, hnu1_fn]
                      have hrec := ih ((n - v) + et.length) (by simp at hd ⊢; omega) v hv
                        (nu + 1) (by omega) (by omega) et rfl hpw.2
                        (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                        (fun a b hab hcond => by
                          have hm := hcov a b hab (by
                            rcases hcond with h | ⟨h1, h2⟩
                            · exact Or.inl h
                            · exact Or.inr ⟨h1, by omega⟩)
                          rcases List.mem_cons.mp hm with heq | hmt
                          · have h0 := congrArg (fun x : EMElem W => x.f0.val) heq
                            have h1 := congrArg (fun x : EMElem W => x.f1.val) heq
                            simp only [mkElem_eq_mk,
                              finOfNat_val (by omega : a.val < W),
                              finOfNat_val (by omega : ea.val < W),
                              finOfNat_val (by omega : b.val < W),
                              finOfNat_val (by omega : eb.val < W)] at h0 h1
                            rcases hcond with h | ⟨h, h2⟩ <;> omega
                          · exact hmt)
                        (fun u hu1 hu2 hvlt' => by
                          by_cases hunu : u.val < nu
                          · exact hprev u hu1 hunu hvlt'
                          · have hueq : u = eb := Fin.ext (by omega)
                            have haeq : ea = ⟨v, hvlt'⟩ := Fin.ext heq_v
                            rwa [hueq, ← haeq])
                      simpa only [hvs_cons] using hrec
                    · simp only [hlt_u, heq_u, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                      rw [runTwoStream_topClique_some]
                      refine ⟨rfl, fun h => by simp at h, fun iF jF heq => ?_⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at heq
                      rcases heq with ⟨rfl, rfl⟩
                      have hnu_lt : nu < n := by omega
                      refine ⟨⟨v, hvlt⟩, ⟨nu, hnu_lt⟩, rfl, rfl, le_rfl,
                        Fin.lt_def.mpr (by dsimp only; omega), fun hadj => ?_⟩
                      have hm := hcov ⟨v, hvlt⟩ ⟨nu, hnu_lt⟩ hadj (Or.inr ⟨rfl, le_rfl⟩)
                      rcases List.mem_cons.mp hm with heq' | hmt
                      · have h1 := congrArg (fun x : EMElem W => x.f1.val) heq'
                        simp only [mkElem_eq_mk,
                          finOfNat_val (by omega : nu < W),
                          finOfNat_val (by omega : eb.val < W)] at h1
                        omega
                      · have hltz := hpw.1 _ hmt
                        simp only [mkElem_eq_mk,
                          finOfNat_val (by omega : ea.val < W),
                          finOfNat_val (by omega : eb.val < W),
                          finOfNat_val (by omega : v < W),
                          finOfNat_val (by omega : nu < W)] at hltz
                        omega
                · simp only [hlt_v, heq_v, ↓reduceIte]
                  by_cases hlt_n : nu < n
                  · simp only [hlt_n, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                    rw [runTwoStream_topClique_some]
                    refine ⟨rfl, fun h => by simp at h, fun iF jF heq => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    refine ⟨⟨v, hvlt⟩, ⟨nu, hlt_n⟩, rfl, rfl, le_rfl,
                      Fin.lt_def.mpr (by dsimp only; omega), fun hadj => ?_⟩
                    have hm := hcov ⟨v, hvlt⟩ ⟨nu, hlt_n⟩ hadj (Or.inr ⟨rfl, le_rfl⟩)
                    rcases List.mem_cons.mp hm with heq' | hmt
                    · have h0 := congrArg (fun x : EMElem W => x.f0.val) heq'
                      simp only [mkElem_eq_mk,
                        finOfNat_val (by omega : v < W),
                        finOfNat_val (by omega : ea.val < W)] at h0
                      omega
                    · have hltz := hpw.1 _ hmt
                      simp only [mkElem_eq_mk,
                        finOfNat_val (by omega : ea.val < W),
                        finOfNat_val (by omega : v < W)] at hltz
                      omega
                  · have hfn2' : finOfNat W (v + 2) = ⟨v + 2, by omega⟩ := by
                      ext; exact finOfNat_val (by omega)
                    simp only [hlt_n, ↓reduceIte, Bool.true_or, Bool.false_eq_true, hfn2']
                    by_cases hv1n : v + 1 = n
                    · have hnil : ((List.range (n - (v + 1))).map fun j =>
                          mkElem W (v + 1 + j) 0 0 0) = [] := by
                        rw [hv1n, Nat.sub_self]; simp
                      rw [hnil]
                      have hdrain : ∀ l : List (EMElem W),
                          runTwoStream (topCliqueStep (W := W))
                            (⟨n, by omega⟩, ⟨v + 2, by omega⟩, none) [] l =
                            ((⟨n, by omega⟩, ⟨v + 2, by omega⟩, none), []) := by
                        intro l; induction l with
                        | nil => simp [runTwoStream_nil_nil]
                        | cons _ tl ihl => simp [runTwoStream_nil_cons, topCliqueStep, ihl]
                      rw [hdrain]
                      refine ⟨rfl, fun _ a b ha hab => ?_, fun _ _ h => by simp at h⟩
                      have : a.val < b.val := hab
                      have : b.val < n := b.isLt; omega
                    · have ⟨h2, hn, hs⟩ := ih
                        (n - (v + 1) + (mkElem W ea.val eb.val 0 0 :: et).length)
                        (by simp at hd ⊢; omega) (v + 1) (by omega) (v + 2) (by omega) (by omega)
                        (mkElem W ea.val eb.val 0 0 :: et) rfl (List.pairwise_cons.mpr hpw) hsub
                        (fun a b hab hcond => hcov a b hab (Or.inl (by
                          rcases hcond with h | ⟨h, _⟩ <;> omega)))
                        (fun u hu1 hu2 _ => by omega)
                      refine ⟨h2, fun hnone a b ha hab => ?_, fun iF jF heq => ?_⟩
                      · by_cases hav : a.val = v
                        · have ha_eq : a = ⟨v, hvlt⟩ := Fin.ext hav
                          rw [ha_eq]; exact hprev b (by omega) (by omega) hvlt
                        · exact hn hnone a b (by omega) hab
                      · obtain ⟨i, j, hi, hj, hvi, hij, hnadj⟩ := hs iF jF heq
                        exact ⟨i, j, hi, hj, by omega, hij, hnadj⟩
  by_cases hlon : lo = n
  · subst lo
    simp only [Nat.sub_self, List.range_zero, List.map_nil]
    have hdrain : ∀ l : List (EMElem W),
        runTwoStream (topCliqueStep (W := W)) (⟨n, by omega⟩, ⟨n + 1, by omega⟩, none) [] l =
          ((⟨n, by omega⟩, ⟨n + 1, by omega⟩, none), []) := by
      intro l; induction l with
      | nil => simp [runTwoStream_nil_nil]
      | cons _ tl ihl => simp [runTwoStream_nil_cons, topCliqueStep, ihl]
    rw [hdrain]
    refine ⟨rfl, fun _ a ha => by have : n ≤ a.val := ha; have := a.isLt; omega,
      fun _ _ h => by simp at h⟩
  · have ⟨h2, hn, hs⟩ := hgen lo hlo (lo + 1) le_rfl (by omega) (dirEdgeArray W H)
      (dirEdgeArray_pairwise_strict (by omega) H)
      (fun e he => (mem_dirEdgeArray_iff H).mp he)
      (fun a b hab _ => (mem_dirEdgeArray_iff H).mpr ⟨a, b, hab, rfl⟩)
      (fun u hu1 hu2 _ => by omega)
    refine ⟨h2, fun hnone a ha b hb hab => ?_, hs⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hn hnone a b ha hlt
    · exact (hn hnone b a hb hgt).symm

/-- Scan-fold step finding the **last** (largest-`f0`) edge `(i, j)` with `i < j < limit` in
`dirEdgeArray W H`. State: `(limit, lastEdge)`. -/
@[expose]
def bottomIndepStep {W : ℕ} :
    (Fin W × Option (Fin W × Fin W)) → EMElem W → (Fin W × Option (Fin W × Fin W))
  | (lim, last), e =>
      if e.f0.val < e.f1.val ∧ e.f1.val < lim.val then (lim, some (e.f0, e.f1)) else (lim, last)

theorem foldl_bottomIndep_spec {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (lim : ℕ) (hlim : lim ≤ n) :
    let res := (dirEdgeArray W H).foldl (bottomIndepStep (W := W)) (⟨lim, by omega⟩, none)
    res.1 = ⟨lim, by omega⟩ ∧
      (res.2 = none → H.IsIndepSet {v : Fin n | v.val < lim}) ∧
      (∀ iF jF, res.2 = some (iF, jF) →
        ∃ (i j : Fin n), i.val = iF.val ∧ j.val = jF.val ∧
          i < j ∧ j.val < lim ∧ H.Adj i j ∧
          H.IsIndepSet {v : Fin n | i < v ∧ v.val < lim}) := by
  have hgen : ∀ (es : List (EMElem W)),
      es.Pairwise (fun a b => a.f0.val ≤ b.f0.val) →
      ∀ (st : Option (Fin W × Fin W)),
        (∀ a b, st = some (a, b) → a.val < b.val ∧ b.val < lim ∧
          ∀ e ∈ es, a.val ≤ e.f0.val) →
        let r := es.foldl (bottomIndepStep (W := W)) (⟨lim, by omega⟩, st)
        r.1 = ⟨lim, by omega⟩ ∧
          (r.2 = none → st = none ∧ ∀ e ∈ es, ¬ (e.f0.val < e.f1.val ∧ e.f1.val < lim)) ∧
          (∀ iF jF, r.2 = some (iF, jF) →
            ((st = some (iF, jF) ∧ ∀ e ∈ es, ¬ (e.f0.val < e.f1.val ∧ e.f1.val < lim)) ∨
              ∃ e ∈ es, e.f0 = iF ∧ e.f1 = jF ∧ iF.val < jF.val ∧ jF.val < lim) ∧
            ∀ e ∈ es, e.f0.val < e.f1.val → e.f1.val < lim → e.f0.val ≤ iF.val) := by
    intro es
    induction es with
    | nil =>
        intro _ st _
        simp
    | cons x xt ih =>
        intro hpw st hst
        rw [List.pairwise_cons] at hpw
        dsimp only
        rw [List.foldl_cons]
        by_cases hcond : x.f0.val < x.f1.val ∧ x.f1.val < lim
        · have hstep : bottomIndepStep (⟨lim, by omega⟩, st) x =
              (⟨lim, by omega⟩, some (x.f0, x.f1)) := by
            simp only [bottomIndepStep, hcond, and_self, ↓reduceIte]
          rw [hstep]
          have ⟨h1, hnone, hsome⟩ := ih hpw.2 (some (x.f0, x.f1)) (fun a b heq => by
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨hcond.1, hcond.2, fun e he => hpw.1 e he⟩)
          refine ⟨h1, fun hn => by have := (hnone hn).1; simp at this, fun iF jF hs => ?_⟩
          obtain ⟨hor, hmax⟩ := hsome iF jF hs
          refine ⟨?_, fun e he hlt hltl => ?_⟩
          · rcases hor with ⟨heq, _⟩ | ⟨e, het, h⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              exact Or.inr ⟨x, List.mem_cons_self, rfl, rfl, hcond.1, hcond.2⟩
            · exact Or.inr ⟨e, List.mem_cons_of_mem x het, h⟩
          · rcases List.mem_cons.mp he with rfl | het
            · rcases hor with ⟨heq, _⟩ | ⟨e', het', hf0, _⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩; exact le_rfl
              · have := hpw.1 e' het'; rw [hf0] at this; exact this
            · exact hmax e het hlt hltl
        · have hstep : bottomIndepStep (⟨lim, by omega⟩, st) x = (⟨lim, by omega⟩, st) := by
            simp only [bottomIndepStep, hcond, ↓reduceIte]
          rw [hstep]
          have ⟨h1, hnone, hsome⟩ := ih hpw.2 st (fun a b heq => by
            have ⟨h1, h2, hall⟩ := hst a b heq
            exact ⟨h1, h2, fun e he => hall e (List.mem_cons_of_mem x he)⟩)
          refine ⟨h1, fun hn => ?_, fun iF jF hs => ?_⟩
          · obtain ⟨hs0, hall⟩ := hnone hn
            exact ⟨hs0, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hcond) (hall e)⟩
          · obtain ⟨hor, hmax⟩ := hsome iF jF hs
            refine ⟨?_, fun e he hlt hltl => ?_⟩
            · rcases hor with ⟨hst', hall⟩ | ⟨e, het, h⟩
              · exact Or.inl ⟨hst', fun e he =>
                  (List.mem_cons.mp he).elim (fun h => h ▸ hcond) (hall e)⟩
              · exact Or.inr ⟨e, List.mem_cons_of_mem x het, h⟩
            · rcases List.mem_cons.mp he with rfl | het
              · exact absurd ⟨hlt, hltl⟩ hcond
              · exact hmax e het hlt hltl
  have hpw_f0 : (dirEdgeArray W H).Pairwise fun a b => a.f0.val ≤ b.f0.val :=
    (dirEdgeArray_pairwise_leF0F1 hnW H).imp fun {a b} hab => by
      simp only [leF0F1_eq_true] at hab; omega
  have ⟨h1, hnone, hsome⟩ := hgen (dirEdgeArray W H) hpw_f0 none (fun _ _ h => by simp at h)
  refine ⟨h1, fun hn a ha b hb hab hadj => ?_, fun iF jF hs => ?_⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hm := (mem_dirEdgeArray_iff (W := W) H).mpr ⟨a, b, hadj, rfl⟩
      have hbad := (hnone hn).2 _ hm
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at hbad
      exact hbad ⟨hlt, hb⟩
    · have hm := (mem_dirEdgeArray_iff (W := W) H).mpr ⟨b, a, hadj.symm, rfl⟩
      have hbad := (hnone hn).2 _ hm
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at hbad
      exact hbad ⟨hgt, ha⟩
  · obtain ⟨hor, hmax⟩ := hsome iF jF hs
    rcases hor with ⟨habs, _⟩ | ⟨e, he, hf0, hf1, hlt, hltl⟩
    · simp at habs
    · obtain ⟨i, j, hij, rfl⟩ := (mem_dirEdgeArray_iff H).mp he
      have hiW : i.val < W := by omega
      have hjW : j.val < W := by omega
      have hif : i.val = iF.val := by
        rw [← hf0]; simp [finOfNat_val hiW]
      have hjf : j.val = jF.val := by
        rw [← hf1]; simp [finOfNat_val hjW]
      refine ⟨i, j, hif, hjf, Fin.lt_def.mpr (by omega), by omega, hij,
        fun a ha b hb hab hadj => ?_⟩
      rcases lt_or_gt_of_ne hab with hlt' | hgt'
      · have hm := (mem_dirEdgeArray_iff (W := W) H).mpr ⟨a, b, hadj, rfl⟩
        have hle := hmax _ hm
          (by simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : a.val < W),
                finOfNat_val (by omega : b.val < W)] using Fin.lt_def.mp hlt')
          (by simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : b.val < W)] using hb.2)
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : a.val < W)] at hle
        have : i.val < a.val := ha.1
        omega
      · have hm := (mem_dirEdgeArray_iff (W := W) H).mpr ⟨b, a, hadj.symm, rfl⟩
        have hle := hmax _ hm
          (by simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : a.val < W),
                finOfNat_val (by omega : b.val < W)] using Fin.lt_def.mp hgt')
          (by simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : a.val < W)] using ha.2)
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : b.val < W)] at hle
        have : i.val < b.val := hb.1
        omega

end Papers.arxiv_2210_13057
