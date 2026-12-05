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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2210_13057.GraphClassesThreshold
public import Papers.arxiv_2210_13057.SplitCert

/-!
# Section 3.3 (Part 1): Verifying Universal-in-a-Component Orderings in `O(sort(m))` I/Os

This module formalizes:
1. A compiling counterexample (`algo_uco_literal_counterexample`) to the literal 1-based/0-based
   indexing mismatch in Algorithm 3 (`algo:uco`, `main.tex` L359–369): on `K_2`, `L = [0, 0, 1]`
   has odd size `3` and checking `L[2t] ≠ L[2t+1]` (`0 ≠ 1`) erroneously rejects a valid UCO.
2. The repaired first-order external-memory UCO verifier (`emVerifyUCO`) and **Proposition 4**
   (`prop_uco`, Section 3.3 of `arXiv:2210.13057`), running in `O(sort(m))` I/Os
   (`≤ 9 * sortIO M B (2 * m)`, independent of `n`), and returning on failure an explicit witness
   triple `(k, b, c)` with `k < b`, `k ≠ c`, `H.Adj k b`, `H.Adj b c`, and `¬ H.Adj k c`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Case-1 counterexample to literal Algorithm 3 (`algo:uco`) indexing -/

/-- Literal 1-indexed message-vector check from `algo:uco` (`main.tex` L359–369):
for vertex `v_i`, `L` starts with `[0]` and appends `(ℓ(v_j), j + 1)` for each `j ∈ L(v_i)` in
increasing order (giving odd length `2|L(v_i)| + 1`), then checks 1-based pairs `L[2t] = L[2t+1]`
(0-based indices `2t - 1` and `2t`, comparing `ℓ(v_j)` against `j + 1` instead of comparing
`prevLabel` against `ℓ(v_j)`). -/
@[expose]
def literalAlgo3Check {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n ≃ Fin n) : Prop :=
  ∀ i : Fin n,
    let ls := (lowerNeighbors G σ i).sort (· ≤ ·)
    let L : List ℕ := 0 :: ls.flatMap fun j => [ucoLabel G σ j, j.val + 1]
    L.length > 1 → ∀ t : ℕ, 1 ≤ t → t ≤ L.length / 2 →
      L[2 * t - 1]?.getD 0 = L[2 * t]?.getD 0

/-- **Compiling counterexample to literal Algorithm 3 (`main.tex` L359–369)**: on the trivially
perfect 2-vertex complete graph `K_2`, `γ = id` is a non-increasing degree ordering and a valid
UCO, yet `L` for vertex `1` is `[0, 0, 1]` (odd length `3`), so the literal 1-based check
`L[2] = L[3]` tests `0 = 1` and falsely returns `false`. -/
theorem algo_uco_literal_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj),
      IsTriviallyPerfect G ∧
      IsNonIncreasingDeg G (Equiv.refl (Fin 2)) ∧
      IsUCO G (Equiv.refl (Fin 2)) ∧
      ¬ literalAlgo3Check G (Equiv.refl (Fin 2)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- K_2 is trivially perfect (cannot embed 4-vertex graphs into Fin 2)
    refine ⟨SimpleGraph.isCograph_iff.mpr ⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
    · have := Fintype.card_le_of_injective f f.injective; simp at this
    · have := Fintype.card_le_of_injective f f.injective; simp at this
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide
  · intro i j hij _
    fin_cases i <;> fin_cases j <;> simp [G] at hij ⊢
  · intro hlit
    unfold literalAlgo3Check at hlit
    have h1 := hlit ⟨1, by omega⟩
    have hlow : lowerNeighbors G (Equiv.refl (Fin 2)) ⟨1, by omega⟩ = {⟨0, by omega⟩} := by
      ext x; fin_cases x <;> simp [mem_lowerNeighbors, G]
    have hsort : (lowerNeighbors G (Equiv.refl (Fin 2)) ⟨1, by omega⟩).sort (· ≤ ·) =
        [⟨0, by omega⟩] := by
      rw [hlow]; simp
    have hlab0 : ucoLabel G (Equiv.refl (Fin 2)) ⟨0, by omega⟩ = 0 := by
      rw [ucoLabel_eq_zero_iff]; ext x; fin_cases x <;> simp [mem_lowerNeighbors]
    simp only [hsort, List.flatMap_cons, List.flatMap_nil, List.append_nil, hlab0] at h1
    have hbad := h1 (by decide) 1 le_rfl (by decide)
    simp at hbad

/-! ### Step 1: 1-pass `emScanMap` emitting `(j, i, ucoLabel H id i, 0)` for all `i < j` -/

/-- Scan-map step over `dirEdgeArray W H` tracking `(curU, labU)` and emitting
`(j, i, ucoLabel H id i, 0)` for every forward edge `i < j`. -/
@[expose]
def ucoEmitStep {W : ℕ} [NeZero W] :
    (Option (Fin W) × Fin W) → EMElem W → (Option (Fin W) × Fin W) × Option (EMElem W)
  | (curU, lab), e =>
      let lab0 := if curU = some e.f0 then lab else ⟨0, NeZero.pos W⟩
      if e.f1.val < e.f0.val then
        ((some e.f0, finOfNat W (e.f1.val + 1)), none)
      else
        ((some e.f0, lab0), some (mkElem W e.f1.val e.f0.val lab0.val 0))

/-- Canonical list of UCO-tagged forward edges `(j, i, ucoLabel H id i, 0)` (`i < j`), sorted by
`(i, j)` as emitted by `ucoEmitStep` over `dirEdgeArray W H`. -/
@[expose]
def ucoForwardEdges (W : ℕ) [NeZero W] {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] : List (EMElem W) :=
  (List.finRange n).flatMap fun i =>
    ((adjList H i).filter (i < ·)).map fun j =>
      mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0

theorem stepBlock_ucoEmit_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (stepBlock (ucoEmitStep (W := W)) (none, ⟨0, NeZero.pos W⟩) (dirEdgeArray W H)).2 =
      ucoForwardEdges W H := by
  have hvert : ∀ (i : Fin n) (ns : List (Fin n)),
      ns.Pairwise (· < ·) → (∀ u ∈ ns, u ≠ i) →
      ∀ (cur : Option (Fin W)) (lab0 : ℕ) (hlab0 : lab0 ≤ n),
      (cur = some ⟨i.val, by omega⟩ →
        (lab0 = 0 ∨ ∃ prev < i, lab0 = prev.val + 1 ∧ ∀ u ∈ ns, u < i → prev < u)) →
      (cur ≠ some ⟨i.val, by omega⟩ → lab0 = 0) →
      let initLab := if cur = some ⟨i.val, by omega⟩ then lab0 else 0
      let lows := ns.filter (· < i)
      let finalLab := match lows.getLast? with | some m => m.val + 1 | none => initLab
      let res := stepBlock (ucoEmitStep (W := W)) (cur, ⟨lab0, by omega⟩)
        (ns.map fun u => mkElem W i.val u.val 0 0)
      (ns ≠ [] → res.1 = (some ⟨i.val, by omega⟩, ⟨finalLab, by
        dsimp only [finalLab, initLab, lows]
        split
        · rename_i m _; have := m.isLt; omega
        · split_ifs <;> omega⟩)) ∧
      (ns = [] → res.1 = (cur, ⟨lab0, by omega⟩)) ∧
      res.2 = (ns.filter (i < ·)).map fun j => mkElem W j.val i.val finalLab 0 := by
    intro i ns
    induction ns with
    | nil =>
        intro _ _ cur lab0 _ _ _
        simp [stepBlock_nil]
    | cons u ut ih =>
        intro hpw hne cur lab0 hlab0 hsome hnone
        rw [List.pairwise_cons] at hpw
        have hui_ne : u ≠ i := hne u List.mem_cons_self
        have hiW : i.val < W := by omega
        have huW : u.val < W := by omega
        have hif : (mkElem W i.val u.val 0 0).f0 = ⟨i.val, hiW⟩ := by
          ext; exact finOfNat_val hiW
        have hif1 : (mkElem W i.val u.val 0 0).f1.val = u.val := finOfNat_val huW
        rw [List.map_cons, stepBlock_cons]; dsimp only [ucoEmitStep]
        rw [hif, hif1]
        rcases lt_or_gt_of_ne hui_ne with hui | hiu
        · have hui' : u.val < i.val := hui
          have hfn : finOfNat W (u.val + 1) = ⟨u.val + 1, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          simp only [hui', ↓reduceIte, hfn]
          have hrec := ih hpw.2 (fun x hx => hne x (List.mem_cons_of_mem u hx))
            (some ⟨i.val, hiW⟩) (u.val + 1) (by omega)
            (fun _ => Or.inr ⟨u, hui, rfl, fun x hx _ => hpw.1 x hx⟩) (fun h => absurd rfl h)
          dsimp only at hrec
          have hfl_lt : (u :: ut).filter (· < i) = u :: ut.filter (· < i) := by
            simp [hui]
          have hfl_gt : (u :: ut).filter (i < ·) = ut.filter (i < ·) := by
            simp [not_lt.mpr hui.le]
          have hlast : ((u :: ut).filter (· < i)).getLast? =
              match (ut.filter (· < i)).getLast? with | some m => some m | none => some u := by
            rw [hfl_lt]
            cases htl : ut.filter (· < i) with
            | nil => simp
            | cons a at' =>
                rw [List.getLast?_cons_cons]
                cases hgl : (a :: at').getLast? with
                | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
                | some m => rfl
          refine ⟨fun _ => ?_, fun h => by simp at h, ?_⟩
          · by_cases hut : ut = []
            · subst hut
              simp only [List.map_nil, stepBlock_nil]
              congr 1; exact Fin.ext (by simp [hfl_lt])
            · rw [hrec.1 hut]
              simp only [Prod.mk.injEq, true_and]
              exact Fin.ext (by
                dsimp only; rw [hlast]
                cases (ut.filter (· < i)).getLast? <;> simp)
          · rw [hfl_gt, hrec.2.2]
            apply List.map_congr_left
            intro j _
            let iv : Fin W := ⟨i.val, hiW⟩
            have hfl_eq : (match (ut.filter (· < i)).getLast? with
                | some m => m.val + 1
                | none => if some iv = some iv then u.val + 1 else 0) =
                match ((u :: ut).filter (· < i)).getLast? with
                | some m => m.val + 1
                | none => if cur = some iv then lab0 else 0 := by
              rw [hlast]; cases (ut.filter (· < i)).getLast? <;> simp
            exact congrArg (fun x => mkElem W j.val i.val x 0) hfl_eq
        · have hnot : ¬ u.val < i.val := by have : i.val < u.val := hiu; omega
          -- Since u > i and ut is strictly increasing, NO element of ut is < i!
          have hut_low : ut.filter (· < i) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hpw.1 x hx
            simp only [decide_eq_true_eq, not_lt]; exact (hiu.trans this).le
          have hall_low : (u :: ut).filter (· < i) = [] := by
            simp [not_lt.mpr hiu.le, hut_low]
          have hfl_gt : (u :: ut).filter (i < ·) = u :: ut.filter (i < ·) := by
            simp [hiu]
          set lab1 : ℕ := if cur = some ⟨i.val, hiW⟩ then lab0 else 0
          have hlab1_fin : (if cur = some ⟨i.val, hiW⟩ then (⟨lab0, by omega⟩ : Fin W)
              else ⟨0, NeZero.pos W⟩) = ⟨lab1, by dsimp only [lab1]; split_ifs <;> omega⟩ := by
            ext; dsimp only [lab1]; split_ifs <;> rfl
          simp only [hnot, ↓reduceIte, hlab1_fin]
          have hrec := ih hpw.2 (fun x hx => hne x (List.mem_cons_of_mem u hx))
            (some ⟨i.val, hiW⟩) lab1 (by dsimp only [lab1]; split_ifs <;> omega)
            (fun _ => by
              dsimp only [lab1]
              by_cases hc : cur = some ⟨i.val, hiW⟩
              · simp only [hc, ↓reduceIte]
                rcases hsome hc with rfl | ⟨p, hp1, hp2, hp3⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨p, hp1, hp2, fun x hx => hp3 x (List.mem_cons_of_mem u hx)⟩
              · simp [hc])
            (fun h => absurd rfl h)
          dsimp only at hrec
          simp only [hut_low, List.getLast?_nil, ↓reduceIte] at hrec
          refine ⟨fun _ => ?_, fun h => by simp at h, ?_⟩
          · by_cases hut : ut = []
            · subst hut; simp [stepBlock_nil, hall_low, lab1]
            · rw [hrec.1 hut]; simp [hall_low, lab1]
          · rw [hfl_gt, List.map_cons, hrec.2.2]; simp [hall_low, lab1]
  have hgen : ∀ (vs : List (Fin n)) (cur : Option (Fin W)) (lab : Fin W),
      vs.Pairwise (· < ·) →
      (∀ v ∈ vs, cur ≠ some ⟨v.val, by omega⟩) →
      (stepBlock (ucoEmitStep (W := W)) (cur, lab)
        (vs.flatMap fun v => (adjList H v).map fun u => mkElem W v.val u.val 0 0)).2 =
        vs.flatMap fun v =>
          ((adjList H v).filter (v < ·)).map fun j =>
            mkElem W j.val v.val (ucoLabel H (Equiv.refl (Fin n)) v) 0 := by
    intro vs
    induction vs with
    | nil => intro _ _ _ _; simp [stepBlock_nil]
    | cons v vt ih =>
        intro cur lab hpw hcur
        rw [List.pairwise_cons] at hpw
        simp only [List.flatMap_cons, stepBlock_append]
        have hpw_adj : (adjList H v).Pairwise (· < ·) := adjList_pairwise_lt H v
        have hne_adj : ∀ u ∈ adjList H v, u ≠ v := fun u hu h => by
          have hadj := (mem_adjList (G := H) (v := v) (u := u)).mp hu
          rw [h] at hadj; exact H.loopless.irrefl v hadj
        have hne_cur : cur ≠ some ⟨v.val, by omega⟩ := hcur v List.mem_cons_self
        have hhv := hvert v (adjList H v) hpw_adj hne_adj cur 0 (by omega)
          (fun h => absurd h hne_cur) (fun _ => rfl)
        -- Actually cur ≠ some v means stepBlock doesn't depend on `lab`!
        have hl_indep : ∀ (l : List (Fin n)), (∀ x ∈ l, x ≠ v) →
            stepBlock (ucoEmitStep (W := W)) (cur, lab)
              (l.map fun u => mkElem W v.val u.val 0 0) =
            if l = [] then ((cur, lab), [])
            else stepBlock (ucoEmitStep (W := W)) (cur, ⟨0, NeZero.pos W⟩)
              (l.map fun u => mkElem W v.val u.val 0 0) := by
          intro l hl
          cases l with
          | nil => simp [stepBlock_nil]
          | cons u ut =>
              have hif : (mkElem W v.val u.val 0 0).f0 = ⟨v.val, by omega⟩ := by
                ext; exact finOfNat_val (by omega)
              simp only [List.cons_ne_nil, ↓reduceIte, List.map_cons, stepBlock_cons]
              dsimp only [ucoEmitStep]; rw [hif]; simp only [hne_cur, ↓reduceIte]
        rw [hl_indep (adjList H v) hne_adj]
        -- Characterize last lower neighbor = ucoLabel
        have hlow_eq : ∀ u : Fin n, u ∈ (adjList H v).filter (· < v) ↔
            u ∈ lowerNeighbors H (Equiv.refl (Fin n)) v := fun u => by
          simp only [List.mem_filter, decide_eq_true_eq, mem_adjList, mem_lowerNeighbors,
            Equiv.refl_apply]; tauto
        have hlab_eq : (match ((adjList H v).filter (· < v)).getLast? with
            | some m => m.val + 1 | none => 0) = ucoLabel H (Equiv.refl (Fin n)) v := by
          cases hl : ((adjList H v).filter (· < v)).getLast? with
          | none =>
              have hnil : (adjList H v).filter (· < v) = [] := List.getLast?_eq_none_iff.mp hl
              symm; rw [ucoLabel_eq_zero_iff]
              ext u; simp only [Finset.notMem_empty, iff_false]
              intro hu; have := (hlow_eq u).mpr hu; rw [hnil] at this; simp at this
          | some m =>
              have hm_mem : m ∈ lowerNeighbors H (Equiv.refl (Fin n)) v :=
                (hlow_eq m).mp (List.mem_of_getLast? hl)
              have hne : (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty := ⟨m, hm_mem⟩
              have hpw_f : ((adjList H v).filter (· < v)).Pairwise (· < ·) := hpw_adj.filter _
              have hm_max : (lowerNeighbors H (Equiv.refl (Fin n)) v).max' hne = m := by
                apply le_antisymm
                · refine Finset.max'_le _ _ _ fun x hx => ?_
                  have hxf := (hlow_eq x).mpr hx
                  have ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl
                  rw [hl'] at hxf hpw_f
                  rcases List.mem_append.mp hxf with hxl | hxm
                  · exact (List.pairwise_append.mp hpw_f).2.2 x hxl m List.mem_cons_self |>.le
                  · simp only [List.mem_singleton] at hxm; rw [hxm]
                · exact Finset.le_max' _ m hm_mem
              rw [ucoLabel_of_nonempty hne, hm_max]
        by_cases hemp : adjList H v = []
        · simp only [hemp, ↓reduceIte, List.filter_nil, List.map_nil, List.nil_append]
          exact ih cur lab hpw.2 (fun w hw => hcur w (List.mem_cons_of_mem v hw))
        · simp only [hemp, ↓reduceIte]
          dsimp only at hhv
          simp only [hne_cur, ↓reduceIte, hlab_eq] at hhv
          rw [hhv.2.2, hhv.1 hemp]
          congr 1
          exact ih (some ⟨v.val, by omega⟩) _ hpw.2 (fun w hw heq => by
            have hv := congrArg Fin.val (Option.some.inj heq)
            dsimp only at hv
            have : v.val < w.val := hpw.1 w hw; omega)
  have hpw_fr : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [Fin.lt_def, hab]
  exact hgen (List.finRange n) none ⟨0, NeZero.pos W⟩ hpw_fr (fun _ _ h => by simp at h)

theorem ucoForwardEdges_length_le {W n : ℕ} [NeZero W] (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (ucoForwardEdges W H).length ≤ 2 * H.edgeFinset.card := by
  rw [← dirEdgeArray_length (W := W) H]
  unfold ucoForwardEdges; rw [dirEdgeArray_eq_flatMap]
  simp only [List.length_flatMap, List.length_map]
  exact List.sum_le_sum fun v _ => List.length_filter_le _ _

theorem mem_ucoForwardEdges_iff {W n : ℕ} [NeZero W] (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (e : EMElem W) :
    e ∈ ucoForwardEdges W H ↔
      ∃ i j : Fin n, i < j ∧ H.Adj i j ∧
        e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0 := by
  simp only [ucoForwardEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, mem_adjList]
  constructor
  · rintro ⟨i, j, ⟨hij_adj, hij⟩, rfl⟩; exact ⟨i, j, hij, hij_adj, rfl⟩
  · rintro ⟨i, j, hij, hij_adj, rfl⟩; exact ⟨i, j, ⟨hij_adj, hij⟩, rfl⟩

/-! ### Step 2: 1-pass `emScanFold` checking UCO mismatches on sorted forward edges -/

/-- Scan-fold step over `leF0F1`-sorted `ucoForwardEdges W H` checking `ucoPrevLabel = ucoLabel`.
On the first mismatch, records `(k, b, c)` with `k < b`, `k ≠ c`, `H.Adj k b`, `H.Adj b c`,
and `¬ H.Adj k c`. State: `(curJ, prevLab, witness)`. -/
@[expose]
def ucoCheckStep {W : ℕ} [NeZero W] :
    (Option (Fin W) × Fin W × Option (Fin W × Fin W × Fin W)) → EMElem W →
      (Option (Fin W) × Fin W × Option (Fin W × Fin W × Fin W))
  | (cj, pl, some w), _ => (cj, pl, some w)
  | (cj, pl, none), e =>
      let prev := if cj = some e.f0 then pl else ⟨0, NeZero.pos W⟩
      let nextLab := finOfNat W (e.f1.val + 1)
      if prev.val = e.f2.val then
        (some e.f0, nextLab, none)
      else if prev.val < e.f2.val then
        -- `ucoLabel i = e.f2 = k + 1 > prev = ucoPrevLabel i j`: `(k, i, j)` is a P3!
        (some e.f0, nextLab, some (finOfNat W (e.f2.val - 1), e.f1, e.f0))
      else
        -- `ucoPrevLabel i j = prev = k + 1 > e.f2 = ucoLabel i`: `(k, j, i)` is a P3!
        (some e.f0, nextLab, some (finOfNat W (prev.val - 1), e.f0, e.f1))

private theorem ucoCheckStep_foldl_some {W : ℕ} [NeZero W]
    (cj : Option (Fin W)) (pl : Fin W) (w : Fin W × Fin W × Fin W) (es : List (EMElem W)) :
    (es.foldl (ucoCheckStep (W := W)) (cj, pl, some w)).2.2 = some w := by
  induction es with
  | nil => rfl
  | cons _ tl ih => exact ih

theorem foldl_ucoCheck_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (xs : List (EMElem W)) (hperm : xs.Perm (ucoForwardEdges W H))
    (hpw : xs.Pairwise fun a b => leF0F1 a b = true) :
    let res := (xs.foldl (ucoCheckStep (W := W)) (none, ⟨0, NeZero.pos W⟩, none)).2.2
    (res = none ↔ IsUCO H (Equiv.refl (Fin n))) ∧
    (∀ kF bF cF, res = some (kF, bF, cF) →
      ∃ k b c : Fin n, k.val = kF.val ∧ b.val = bF.val ∧ c.val = cF.val ∧
        k < b ∧ k ≠ c ∧ H.Adj k b ∧ H.Adj b c ∧ ¬ H.Adj k c) := by
  -- Show xs has strictly increasing (f0, f1) since ucoForwardEdges is Nodup!
  have hnd_fwd : (ucoForwardEdges W H).Nodup := by
    unfold ucoForwardEdges
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · refine ((adjList_nodup H i).filter _).map fun a b hab => ?_
      have h := congrArg (fun e : EMElem W => e.f0.val) hab
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at h
      exact Fin.ext h
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun a _ b _ hab => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e hea heb
      simp only [List.mem_map] at hea heb
      obtain ⟨ja, _, rfl⟩ := hea; obtain ⟨jb, _, heq⟩ := heb
      have hf1 := congrArg (fun x : EMElem W => x.f1.val) heq
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at hf1
      exact hab (Fin.ext hf1.symm)
  have hnd_xs : xs.Nodup := hperm.nodup_iff.mpr hnd_fwd
  have hsub_xs : ∀ e ∈ xs, ∃ i j : Fin n, i < j ∧ H.Adj i j ∧
      e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0 :=
    fun e he => (mem_ucoForwardEdges_iff H e).mp (hperm.subset he)
  -- Strict lexicographic ordering on `xs` via induction on `xs`:
  have hpw_s : xs.Pairwise fun a b =>
      a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val) := by
    have hstep : ∀ l : List (EMElem W), l.Nodup →
        l.Pairwise (fun a b => leF0F1 a b = true) →
        (∀ e ∈ l, ∃ i j : Fin n, i < j ∧ H.Adj i j ∧
          e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0) →
        l.Pairwise fun a b =>
          a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val) := by
      intro l; induction l with
      | nil => intro _ _ _; exact List.Pairwise.nil
      | cons a tl ih =>
          intro hnd hle hsub
          rw [List.nodup_cons] at hnd
          rw [List.pairwise_cons] at hle ⊢
          refine ⟨fun b hb => ?_, ih hnd.2 hle.2 fun e he => hsub e (List.mem_cons_of_mem a he)⟩
          have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
          have hlab := hle.1 b hb
          obtain ⟨ia, ja, _, _, rfl⟩ := hsub a List.mem_cons_self
          obtain ⟨ib, jb, _, _, rfl⟩ := hsub b (List.mem_cons_of_mem _ hb)
          simp only [leF0F1_eq_true, mkElem_eq_mk,
            finOfNat_val (by omega : ja.val < W), finOfNat_val (by omega : jb.val < W),
            finOfNat_val (by omega : ia.val < W), finOfNat_val (by omega : ib.val < W)] at hlab ⊢
          rcases hlab with hlt | ⟨hj, hi⟩
          · exact Or.inl hlt
          · refine Or.inr ⟨hj, lt_of_le_of_ne hi fun heq => hne ?_⟩
            have hje : ja = jb := Fin.ext hj
            have hie : ia = ib := Fin.ext heq
            subst hje; subst hie; rfl
    exact hstep xs hnd_xs hpw hsub_xs
  -- Helper: from any mismatch `ucoPrevLabel ≠ ucoLabel`, extract the exact (k, b, c)
  have hlab_le_n : ∀ i : Fin n, ucoLabel H (Equiv.refl (Fin n)) i ≤ n := fun i =>
    ucoLabel_le (G := H) (Equiv.refl (Fin n)) i
  have hprev_le_n : ∀ i j : Fin n, ucoPrevLabel H (Equiv.refl (Fin n)) i j ≤ n := fun i j =>
    ucoPrevLabel_le (G := H) (Equiv.refl (Fin n)) i j
  have hmis_lt : ∀ (i j : Fin n), i < j → H.Adj i j →
      ucoPrevLabel H (Equiv.refl (Fin n)) i j < ucoLabel H (Equiv.refl (Fin n)) i →
      ∃ k : Fin n, k.val = ucoLabel H (Equiv.refl (Fin n)) i - 1 ∧
        k < i ∧ k ≠ j ∧ H.Adj k i ∧ H.Adj i j ∧ ¬ H.Adj k j := by
    intro i j hij hadj hlt
    cases ha : ucoLabel H (Equiv.refl (Fin n)) i with
    | zero => omega
    | succ kv =>
        obtain ⟨hkv, hki, hki_adj, _⟩ := ucoLabel_eq_succ_iff.mp ha
        refine ⟨⟨kv, hkv⟩, by simp, hki, (hki.trans hij).ne, hki_adj, hadj, fun hkj => ?_⟩
        have hmem : (⟨kv, hkv⟩ : Fin n) ∈
            (lowerNeighbors H (Equiv.refl (Fin n)) j).filter (· < i) :=
          Finset.mem_filter.mpr ⟨mem_lowerNeighbors.mpr ⟨hki.trans hij, hkj.symm⟩, hki⟩
        have hne : ((lowerNeighbors H (Equiv.refl (Fin n)) j).filter (· < i)).Nonempty := ⟨_, hmem⟩
        have hle := Finset.le_max' _ _ hmem
        have hb_ge : kv + 1 ≤ ucoPrevLabel H (Equiv.refl (Fin n)) i j := by
          rw [ucoPrevLabel_of_nonempty hne]
          have : kv ≤ (((lowerNeighbors H (Equiv.refl (Fin n)) j).filter (· < i)).max' hne).val :=
            hle
          omega
        omega
  have hmis_gt : ∀ (i j : Fin n), i < j → H.Adj i j →
      ucoLabel H (Equiv.refl (Fin n)) i < ucoPrevLabel H (Equiv.refl (Fin n)) i j →
      ∃ k : Fin n, k.val = ucoPrevLabel H (Equiv.refl (Fin n)) i j - 1 ∧
        k < j ∧ k ≠ i ∧ H.Adj k j ∧ H.Adj j i ∧ ¬ H.Adj k i := by
    intro i j hij hadj hgt
    cases hb : ucoPrevLabel H (Equiv.refl (Fin n)) i j with
    | zero => omega
    | succ kv =>
        obtain ⟨hkv, hki, hkj_adj, _⟩ := (ucoPrevLabel_eq_succ_iff hij).mp hb
        refine ⟨⟨kv, hkv⟩, by simp, hki.trans hij, hki.ne, hkj_adj, hadj.symm, fun hki_adj => ?_⟩
        have hmem : (⟨kv, hkv⟩ : Fin n) ∈ lowerNeighbors H (Equiv.refl (Fin n)) i :=
          mem_lowerNeighbors.mpr ⟨hki, hki_adj.symm⟩
        have hne : (lowerNeighbors H (Equiv.refl (Fin n)) i).Nonempty := ⟨_, hmem⟩
        have hle := Finset.le_max' _ _ hmem
        have ha_ge : kv + 1 ≤ ucoLabel H (Equiv.refl (Fin n)) i := by
          rw [ucoLabel_of_nonempty hne]
          have : kv ≤ ((lowerNeighbors H (Equiv.refl (Fin n)) i).max' hne).val := hle
          omega
        omega
  -- Inductive invariant over suffixes `es` of `xs`
  have hgen : ∀ (es : List (EMElem W)) (cj : Option (Fin W)) (pl : ℕ) (hpl : pl ≤ n),
      es.Pairwise (fun a b => a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val)) →
      (∀ e ∈ es, ∃ i j : Fin n, i < j ∧ H.Adj i j ∧
        e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0) →
      (∀ e ∈ es, ∀ i j : Fin n, e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0 →
        ∀ j', cj = some j' → j'.val < j.val ∨ (j'.val = j.val ∧ pl ≤ i.val)) →
      (∀ (j : Fin n) (i : Fin n), i < j → H.Adj i j →
        mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0 ∈ es →
        (∀ s : Fin n, s < i → H.Adj s j →
          mkElem W j.val s.val (ucoLabel H (Equiv.refl (Fin n)) s) 0 ∈ es ∨
            (cj = some ⟨j.val, by omega⟩ ∧ s.val + 1 ≤ pl))) →
      (∀ j' : Fin W, cj = some j' →
        (pl = 0 → ∀ (j : Fin n), j.val = j'.val → ∀ (s : Fin n), s < j → H.Adj s j →
          mkElem W j.val s.val (ucoLabel H (Equiv.refl (Fin n)) s) 0 ∈ es) ∧
        (∀ kv, pl = kv + 1 → ∃ hk : kv < n, ∃ j : Fin n, j.val = j'.val ∧
          (⟨kv, hk⟩ : Fin n) < j ∧ H.Adj ⟨kv, hk⟩ j)) →
      let r := (es.foldl (ucoCheckStep (W := W)) (cj, ⟨pl, by omega⟩, none)).2.2
      (r = none ↔ ∀ e ∈ es, ∀ i j : Fin n, i < j → H.Adj i j →
        e = mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0 →
        ucoPrevLabel H (Equiv.refl (Fin n)) i j = ucoLabel H (Equiv.refl (Fin n)) i) ∧
      (∀ kF bF cF, r = some (kF, bF, cF) →
        ∃ k b c : Fin n, k.val = kF.val ∧ b.val = bF.val ∧ c.val = cF.val ∧
          k < b ∧ k ≠ c ∧ H.Adj k b ∧ H.Adj b c ∧ ¬ H.Adj k c) := by
    intro es
    induction es with
    | nil =>
        intro _ _ _ _ _ _ _ _
        simp
    | cons x xt ih =>
        intro cj pl hpl hpw_e hsub_e hord_e hcov_e hcj_e
        rw [List.pairwise_cons] at hpw_e
        obtain ⟨i, j, hij, hadj_ij, rfl⟩ := hsub_e x List.mem_cons_self
        have hiW : i.val < W := by omega
        have hjW : j.val < W := by omega
        have hliW : ucoLabel H (Equiv.refl (Fin n)) i < W := by have := hlab_le_n i; omega
        -- Compute `prev` = `ucoPrevLabel H id i j`!
        set prevVal : ℕ := if cj = some ⟨j.val, hjW⟩ then pl else 0
        have hprev_eq : prevVal = ucoPrevLabel H (Equiv.refl (Fin n)) i j := by
          by_cases hcj : cj = some ⟨j.val, hjW⟩
          · simp only [prevVal, hcj, ↓reduceIte]
            cases pl with
            | zero =>
                symm; rw [ucoPrevLabel_eq_dite]; dsimp only
                have hemp : (lowerNeighbors H (Equiv.refl (Fin n)) j).filter (· < i) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro s hs hsi
                  rw [mem_lowerNeighbors] at hs
                  have hmem := (hcj_e ⟨j.val, hjW⟩ hcj).1 rfl j rfl s hs.1 hs.2.symm
                  rcases List.mem_cons.mp hmem with heq | het
                  · have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : s.val < W),
                      finOfNat_val hiW] at hf1
                    have : s.val < i.val := hsi; omega
                  · have hlt := hpw_e.1 _ het
                    simp only [mkElem_eq_mk, finOfNat_val hjW,
                      finOfNat_val hiW,
                      finOfNat_val (by omega : s.val < W)] at hlt
                    have : s.val < i.val := hsi; omega
                simp [hemp]
            | succ kv =>
                symm; rw [ucoPrevLabel_eq_succ_iff hij]
                obtain ⟨hk, j0, hj0, hkj0, hkj0_adj⟩ := (hcj_e ⟨j.val, hjW⟩ hcj).2 kv rfl
                have hj0_eq : j0 = j := Fin.ext hj0
                rw [hj0_eq] at hkj0 hkj0_adj
                have hord := hord_e _ List.mem_cons_self i j rfl _ hcj
                have hki : (⟨kv, hk⟩ : Fin n) < i := Fin.lt_def.mpr (by dsimp only; omega)
                refine ⟨hk, hki, hkj0_adj, fun s hs1 hs2 hsj => ?_⟩
                rcases hcov_e j i hij hadj_ij List.mem_cons_self s hs2 hsj with hmem | ⟨_, hle⟩
                · rcases List.mem_cons.mp hmem with heq | het
                  · have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : s.val < W),
                      finOfNat_val hiW] at hf1
                    have : s.val < i.val := hs2; omega
                  · have hlt := hpw_e.1 _ het
                    simp only [mkElem_eq_mk, finOfNat_val hjW,
                      finOfNat_val hiW,
                      finOfNat_val (by omega : s.val < W)] at hlt
                    have : s.val < i.val := hs2; omega
                · have : kv < s.val := hs1; omega
          · simp only [prevVal, hcj, ↓reduceIte]
            symm; rw [ucoPrevLabel_eq_dite]; dsimp only
            have hemp : (lowerNeighbors H (Equiv.refl (Fin n)) j).filter (· < i) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro s hs hsi
              rw [mem_lowerNeighbors] at hs
              rcases hcov_e j i hij hadj_ij List.mem_cons_self s hsi hs.2.symm with hmem | ⟨hcj', _⟩
              · rcases List.mem_cons.mp hmem with heq | het
                · have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                  simp only [mkElem_eq_mk,
                    finOfNat_val (by omega : s.val < W),
                    finOfNat_val hiW] at hf1
                  have : s.val < i.val := hsi; omega
                · have hlt := hpw_e.1 _ het
                  simp only [mkElem_eq_mk, finOfNat_val hjW,
                    finOfNat_val hiW,
                    finOfNat_val (by omega : s.val < W)] at hlt
                  have : s.val < i.val := hsi; omega
              · exact hcj hcj'
            simp [hemp]
        -- Compute step on `x`
        have hxf0 : (mkElem W j.val i.val (ucoLabel H (Equiv.refl (Fin n)) i) 0).f0 =
            ⟨j.val, hjW⟩ := by ext; exact finOfNat_val hjW
        have hprev_fin : (if cj = some (mkElem W j.val i.val
              (ucoLabel H (Equiv.refl (Fin n)) i) 0).f0
            then (⟨pl, by omega⟩ : Fin W) else ⟨0, NeZero.pos W⟩) =
            ⟨prevVal, by dsimp only [prevVal]; split_ifs <;> omega⟩ := by
          ext; rw [hxf0]; dsimp only [prevVal]; split_ifs <;> rfl
        have hfn_i1 : finOfNat W ((mkElem W j.val i.val
            (ucoLabel H (Equiv.refl (Fin n)) i) 0).f1.val + 1) = ⟨i.val + 1, by omega⟩ := by
          ext; simp only [mkElem_eq_mk,
            finOfNat_val hiW]; exact finOfNat_val (by omega)
        dsimp only
        rw [List.foldl_cons]
        dsimp only [ucoCheckStep]
        rw [hprev_fin, hxf0, hfn_i1]
        simp only [mkElem_eq_mk, finOfNat_val hliW]
        by_cases heq_lab : prevVal = ucoLabel H (Equiv.refl (Fin n)) i
        · simp only [heq_lab, ↓reduceIte]
          have hrec := ih (some ⟨j.val, hjW⟩) (i.val + 1) (by omega) hpw_e.2
            (fun e he => hsub_e e (List.mem_cons_of_mem _ he))
            (fun e he i' j' heq j'' hj'' => by
              simp only [Option.some.injEq] at hj''; subst hj''
              have hlt := hpw_e.1 e he
              rw [heq] at hlt
              simp only [mkElem_eq_mk, finOfNat_val hjW,
                finOfNat_val hiW,
                finOfNat_val (by omega : j'.val < W), finOfNat_val (by omega : i'.val < W)] at hlt
              rcases hlt with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, by omega⟩)
            (fun j' i' hi'j' hadj' hmem' s hs hsj' => by
              rcases hcov_e j' i' hi'j' hadj' (List.mem_cons_of_mem _ hmem') s hs hsj' with
                hm | ⟨hcj', hle⟩
              · rcases List.mem_cons.mp hm with heq | het
                · right
                  have hf0 := congrArg (fun e : EMElem W => e.f0.val) heq
                  have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                  simp only [mkElem_eq_mk,
                    finOfNat_val (by omega : j'.val < W), finOfNat_val hjW,
                    finOfNat_val (by omega : s.val < W), finOfNat_val hiW] at hf0 hf1
                  exact ⟨congrArg some (Fin.ext hf0.symm), by omega⟩
                · exact Or.inl het
              · right
                have hlt := hpw_e.1 _ hmem'
                simp only [mkElem_eq_mk, finOfNat_val hjW,
                  finOfNat_val hiW,
                  finOfNat_val (by omega : j'.val < W), finOfNat_val (by omega : i'.val < W)] at hlt
                have hord := hord_e _ List.mem_cons_self i j rfl _ hcj'
                dsimp only at hord
                have hj'_eq : j.val = j'.val := by omega
                exact ⟨congrArg some (Fin.ext hj'_eq), by omega⟩)
            (fun j'' hj'' => by
              simp only [Option.some.injEq] at hj''; subst hj''
              refine ⟨fun h => by omega, fun kv hkv => ?_⟩
              have hkveq : kv = i.val := by omega
              subst hkveq
              exact ⟨i.isLt, j, rfl, hij, hadj_ij⟩)
          refine ⟨?_, hrec.2⟩
          rw [hrec.1]
          constructor
          · intro hall e he i' j' hi'j' hadj' heq
            rcases List.mem_cons.mp he with rfl | het
            · have hf0 := congrArg (fun x : EMElem W => x.f0.val) heq
              have hf1 := congrArg (fun x : EMElem W => x.f1.val) heq
              simp only [finOfNat_val hjW, finOfNat_val hiW,
                finOfNat_val (by omega : j'.val < W), finOfNat_val (by omega : i'.val < W)]
                at hf0 hf1
              have hje : j' = j := Fin.ext hf0.symm
              have hie : i' = i := Fin.ext hf1.symm
              subst hje; subst hie; rw [← hprev_eq, heq_lab]
            · exact hall e het i' j' hi'j' hadj' heq
          · intro hall e het i' j' hi'j' hadj' heq
            exact hall e (List.mem_cons_of_mem _ het) i' j' hi'j' hadj' heq
        · simp only [heq_lab, ↓reduceIte]
          by_cases hlt_lab : prevVal < ucoLabel H (Equiv.refl (Fin n)) i
          · simp only [hlt_lab, ↓reduceIte, ucoCheckStep_foldl_some]
            refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun kF bF cF hs => ?_⟩
            · have h := hall _ List.mem_cons_self i j hij hadj_ij rfl
              rw [← hprev_eq] at h; exact absurd h heq_lab
            · simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              obtain ⟨k, hk_val, hki, hkj, hki_adj, hij_adj, hnkj⟩ :=
                hmis_lt i j hij hadj_ij (hprev_eq ▸ hlt_lab)
              refine ⟨k, i, j, ?_, ?_, ?_, hki, hkj, hki_adj, hij_adj, hnkj⟩
              · rw [hk_val, finOfNat_val (by omega)]
              · simp [finOfNat_val hiW]
              · simp
          · simp only [hlt_lab, ↓reduceIte, ucoCheckStep_foldl_some]
            refine ⟨⟨fun h => by simp at h, fun hall => ?_⟩, fun kF bF cF hs => ?_⟩
            · have h := hall _ List.mem_cons_self i j hij hadj_ij rfl
              rw [← hprev_eq] at h; exact absurd h heq_lab
            · simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl⟩
              obtain ⟨k, hk_val, hkj, hki, hkj_adj, hji_adj, hnki⟩ :=
                hmis_gt i j hij hadj_ij (by rw [← hprev_eq]; omega)
              refine ⟨k, j, i, ?_, ?_, ?_, hkj, hki, hkj_adj, hji_adj, hnki⟩
              · rw [hk_val, ← hprev_eq, finOfNat_val (by omega)]
              · simp
              · simp [finOfNat_val hiW]
  have ⟨h1, h2⟩ := hgen xs none 0 (by omega) hpw_s hsub_xs
    (fun _ _ _ _ _ _ h => by simp at h)
    (fun j i hij hadj _ s hsi hsj => Or.inl (hperm.mem_iff.mpr
      ((mem_ucoForwardEdges_iff H _).mpr ⟨s, j, hsi.trans hij, hsj, rfl⟩)))
    (fun _ h => by simp at h)
  refine ⟨?_, h2⟩
  rw [h1, ← ucoCheck_iff_isUCO, ucoCheck_iff]
  constructor
  · intro hall i j hij hadj
    exact hall _ (hperm.mem_iff.mpr ((mem_ucoForwardEdges_iff H _).mpr ⟨i, j, hij, hadj, rfl⟩))
      i j hij hadj rfl
  · intro hall e he i j hij hadj _
    exact hall i j hij hadj

/-! ### Complete `emVerifyUCO` program and Proposition 4 (`prop_uco`) -/

/-- First-order EM program (repaired Algorithm 3) verifying whether `γ` is a UCO from
`dirEdgeArray W (G.comap γ)` in `O(sort(m))` I/Os (`≤ 9 * sortIO M B (2 * m)`, independent of `n`).
Input: `(dirBase, twoM, bufFwd, bufScr, bufSort)`.
Output: `Option (Fin W × Fin W × Fin W)` (`none` iff UCO; `some (k, b, c)` otherwise). -/
def emVerifyUCO {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W)
      (Option (Fin W × Fin W × Fin W)) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let mp := emScanMap (W := W) (M := M) (B := B) (by omega) (ucoEmitStep (W := W))
  let srt := emSort (W := W) (M := M) (B := B) (leF0F1 (W := W))
  let fld := emScanFold (W := W) (M := M) (B := B) (by omega) (ucoCheckStep (W := W))
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (dB, twoM, bFwd, _, _) := inp
        (inp, (dB, finOfNat W (numBlocks B twoM.val), bFwd,
          ((none : Option (Fin W)), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      ((mp.first In).comp (EMProg.pure fun (inp, (_, lenF)) => (inp, lenF)))
  let s2 : EMProg W M B (In × Fin W) (In × Fin W) :=
    (EMProg.pure fun (inp, lenF) =>
        let (_, _, bFwd, bScr, bSort) := inp
        ((inp, lenF), (bFwd, finOfNat W (numBlocks B lenF.val), bScr, bSort))).comp
      ((srt.first (In × Fin W)).comp (EMProg.pure fun (st, _) => st))
  let s3 : EMProg W M B (In × Fin W) (Option (Fin W × Fin W × Fin W)) :=
    (EMProg.pure fun (inp, lenF) =>
        let (_, _, _, _, bSort) := inp
        (bSort, finOfNat W (numBlocks B lenF.val),
          ((none : Option (Fin W)), (⟨0, NeZero.pos W⟩ : Fin W),
            (none : Option (Fin W × Fin W × Fin W))))).comp
      (fld.comp (EMProg.pure fun (_, _, ans) => ans))
  s1.comp (s2.comp s3)

/-- **Proposition 4** (`prop:uco`, Section 3.3 of `arXiv:2210.13057`):
Given the `γ`-relabeled directed edge list `dirEdgeArray W (G.comap γ)` of a graph `G`, verifying
whether `γ` is a universal-in-a-component ordering requires `O(sort(m))` I/Os
(`≤ 9 * sortIO M B (2 * G.edgeFinset.card)`, completely independent of `n`). On failure, returns
an explicit witness triple `(k, b, c)` with `k < b`, `k ≠ c`, `H.Adj k b`, `H.Adj b c`, and
`¬ H.Adj k c` in `H = G.comap γ`. -/
theorem prop_uco {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : Fin n ≃ Fin n)
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {dirBase bufFwd bufScr bufSort : Fin W}
    (hdisj :
      let S := numBlocks B (2 * G.edgeFinset.card)
      (bufFwd.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ bufFwd.val) ∧
      (bufScr.val + S ≤ bufFwd.val ∨ bufFwd.val + S ≤ bufScr.val) ∧
      (bufSort.val + S ≤ bufFwd.val ∨ bufFwd.val + S ≤ bufSort.val) ∧
      (bufSort.val + S ≤ bufScr.val ∨ bufScr.val + S ≤ bufSort.val))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdir : DiskSlice cfg.disk B dirBase.val (dirEdgeArray W (G.comap γ))) :
    ∃ (res : Option (Fin W × Fin W × Fin W)) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emVerifyUCO (W := W) (M := M) (B := B) hF).Run
        (dirBase, ⟨2 * G.edgeFinset.card, hmW⟩, bufFwd, bufScr, bufSort) cfg res cfg' io ∧
      io ≤ 9 * sortIO M B (2 * G.edgeFinset.card) ∧
      (res = none ↔ IsUCO G γ) ∧
      (∀ kF bF cF, res = some (kF, bF, cF) →
        ∃ k b c : Fin n, k.val = kF.val ∧ b.val = bF.val ∧ c.val = cF.val ∧
          k < b ∧ k ≠ c ∧ (G.comap γ).Adj k b ∧ (G.comap γ).Adj b c ∧
          ¬ (G.comap γ).Adj k c) ∧
      (∀ a,
        (a < bufFwd.val ∨ bufFwd.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < bufSort.val ∨ bufSort.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (2 * G.edgeFinset.card)
  rcases hdisj with ⟨hdFD, hdSF, hdOF, hdOS⟩
  set H := G.comap γ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G γ
  have hlenD : (dirEdgeArray W H).length = 2 * G.edgeFinset.card := by
    rw [dirEdgeArray_length, hmH]
  have hfn_nb : ∀ len (hle : len ≤ 2 * G.edgeFinset.card), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  -- Step 1: emit ucoForwardEdges W H to bufFwd
  obtain ⟨cfg₁, hrun₁, hdsF₁, hout₁⟩ := emScanMap_run hB (by omega) (ucoEmitStep (W := W))
    (inBase := dirBase) (outBase := bufFwd) (xs := dirEdgeArray W H) (by omega)
    (by rw [hlenD]; exact hdFD) (none, ⟨0, NeZero.pos W⟩) cfg hwf hdir
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hfwd_eq : (stepBlock (ucoEmitStep (W := W)) (none, ⟨0, NeZero.pos W⟩)
      (dirEdgeArray W H)).2 = ucoForwardEdges W H := stepBlock_ucoEmit_spec hnW H
  rw [hfwd_eq] at hdsF₁ hout₁
  have hlenF_le : (ucoForwardEdges W H).length ≤ 2 * G.edgeFinset.card := by
    rw [← hmH]; exact ucoForwardEdges_length_le H
  have hnbF : numBlocks B (ucoForwardEdges W H).length ≤ S := numBlocks_mono hlenF_le
  -- Step 2: sort ucoForwardEdges by leF0F1 (bufFwd -> bufSort, scratch bufScr)
  obtain ⟨ys, cfg₂, io₂, hrun₂, hio₂, hperm, hpw, hdsS₂, hout₂⟩ :=
    emSort_run hB hF (leF0F1 (W := W)) leF0F1_trans leF0F1_total
      (inBase := bufFwd) (scratchBase := bufScr) (outBase := bufSort)
      (xs := ucoForwardEdges W H) (by omega)
      (by rcases hdOF with h | h <;> [left; right] <;> omega)
      (by rcases hdSF with h | h <;> [left; right] <;> omega)
      (by rcases hdOS with h | h <;> [left; right] <;> omega)
      hwf₁ hdsF₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hlenY : ys.length = (ucoForwardEdges W H).length := hperm.length_eq
  -- Step 3: fold ucoCheckStep over ys at bufSort
  obtain ⟨fr₃, hrun₃⟩ := emScanFold_run hB (by omega) (ucoCheckStep (W := W))
    (base := bufSort) (xs := ys)
    (by have := numBlocks_le_self (B := B) (N := ys.length) hB; omega)
    (none, ⟨0, NeZero.pos W⟩, none) cfg₂ hwf₂ hdsS₂
  let cfg₃ : EMConfig W (M / B) := ⟨fr₃, cfg₂.disk⟩
  have hspec := foldl_ucoCheck_spec hnW H ys hperm hpw
  set res := (ys.foldl (ucoCheckStep (W := W)) (none, ⟨0, NeZero.pos W⟩, none)).2.2
  have huco_iff : IsUCO H (Equiv.refl (Fin n)) ↔ IsUCO G γ := by
    rw [← ucoCheck_iff_isUCO, ← ucoCheck_iff_isUCO]
    rw [ucoCheck_iff, ucoCheck_iff]
    simp only [ucoPrevLabel_eq_dite, ucoLabel_eq_dite]
    have hlow : ∀ i : Fin n, lowerNeighbors H (Equiv.refl (Fin n)) i = lowerNeighbors G γ i := by
      intro i; ext s; simp [mem_lowerNeighbors, H]
    simp [hlow, H]
  have hnb_le : numBlocks B (2 * G.edgeFinset.card) ≤ sortIO M B (2 * G.edgeFinset.card) :=
    (numBlocks_le_scanIO B _).trans (scanIO_le_sortIO M B _)
  have hio_tot : (numBlocks B (2 * G.edgeFinset.card) +
      numBlocks B (ucoForwardEdges W H).length) +
      (io₂ + numBlocks B (ucoForwardEdges W H).length) ≤
      9 * sortIO M B (2 * G.edgeFinset.card) := by
    have := sortIO_mono (M := M) (B := B) hlenF_le
    omega
  have hrun₁' := hrun₁; simp only [hlenD, hfwd_eq] at hrun₁'
  have hrun₃' := hrun₃; simp only [hlenY] at hrun₃'
  refine ⟨res, cfg₃, _, ?_, hio_tot, hspec.1.trans huco_iff, hspec.2, fun a h1 h2 h3 => ?_⟩
  · dsimp only [emVerifyUCO]
    let In := Fin W × Fin W × Fin W × Fin W × Fin W
    let inp0 : In := (dirBase, ⟨2 * G.edgeFinset.card, hmW⟩, bufFwd, bufScr, bufSort)
    let lenFF : Fin W := ⟨(ucoForwardEdges W H).length, by omega⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, lenFF)) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card) +
        numBlocks B (ucoForwardEdges W H).length)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfn_nb (2 * G.edgeFinset.card) le_rfl]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁') (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, lenFF)) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, lenFF, hfn_nb (ucoForwardEdges W H).length hlenF_le]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add (numBlocks B (ucoForwardEdges W H).length)]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp0, lenFF, hfn_nb (ucoForwardEdges W H).length hlenF_le]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₂ hrun₃' (EMProg.run_pure _ _ cfg₃)
  · change cfg₂.disk a = cfg.disk a
    rw [hout₂ a (by rcases h3 with h | h <;> [left; right] <;> omega)
          (by rcases h2 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases h1 with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
