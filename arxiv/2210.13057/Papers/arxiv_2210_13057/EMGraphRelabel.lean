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

public import Papers.arxiv_2210_13057.EMGraphOps

import Mathlib.Tactic.Ring

/-!
# External-Memory Graph Relabeling, Adjacency-Row Rebuilding, and Sorted-Stream Set Ops

This module provides:

1. `emRelabelDirEdges` & `emRelabelDirEdges_run`: given `dirEdgeArray W G` and `rankArray W σ`
   for any bijection `σ : Fin n ≃ Fin n`, computes `dirEdgeArray W (G.comap σ)` in
   `≤ 20 * sortIO M B (n + 2 * m + 1)` I/Os.
2. `emBuildAdjFromDir` & `emBuildAdjFromDir_run`: given `dirEdgeArray W H`, constructs a complete
   `AdjRowRep W B H` (`ptrArray W H` and `edgeArray W H`) in `≤ 6 * scanIO B (n + 2 * m + 1)` I/Os.
3. Sorted-stream set primitives (`emSortedFindDiff_run`, `emSortedInter_run`, `emSortedUnion_run`,
   `emScanMem_run`, `emScanFind_run`) in `O(scan)` I/Os for certificate checks and `O(1)`-size
   forbidden-subgraph extraction.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Relabeling directed edges via rank table join (`emRelabelDirEdges`) -/

/-- Two-stream step joining a key-sorted edge list `L` with `rankArray W σ` `R` to replace `f0`
(when `keyF0 = true`) or `f1` (when `keyF0 = false`) by `σ⁻¹`. -/
@[expose]
def relabelJoinStep {W : ℕ} [NeZero W] (keyF0 : Bool) :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some e, some rk =>
      let k := if keyF0 then e.f0.val else e.f1.val
      if k = rk.f0.val then
        let e' := if keyF0 then mkElem W rk.f1.val e.f1.val 0 0
          else mkElem W e.f0.val rk.f1.val 0 0
        ((), true, false, some e')
      else
        ((), false, true, none)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

private theorem runTwoStream_relabelJoin {W : ℕ} [NeZero W] (keyF0 : Bool)
    {n : ℕ} (hnW : n < W) (σ : Fin n ≃ Fin n) :
    ∀ (r0 : ℕ), r0 ≤ n → ∀ (xs : List (EMElem W)),
      (∀ e ∈ xs, r0 ≤ (if keyF0 then e.f0.val else e.f1.val) ∧
        (if keyF0 then e.f0.val else e.f1.val) < n) →
      (xs.Pairwise fun a b =>
        (if keyF0 then a.f0.val else a.f1.val) ≤ (if keyF0 then b.f0.val else b.f1.val)) →
      (runTwoStream (relabelJoinStep (W := W) keyF0) () xs
        (((List.finRange n).drop r0).map fun v => mkElem W v.val (σ.symm v).val 0 0)).2 =
        xs.map fun e =>
          if h : (if keyF0 then e.f0.val else e.f1.val) < n then
            let rk := (σ.symm ⟨if keyF0 then e.f0.val else e.f1.val, h⟩).val
            if keyF0 then mkElem W rk e.f1.val 0 0 else mkElem W e.f0.val rk 0 0
          else e := by
  intro r0 hr0 xs
  generalize hd : xs.length + (n - r0) = d
  induction d using Nat.strongRecOn generalizing r0 xs with
  | ind d ih =>
      intro hxs_key hxs_mono
      cases xs with
      | nil =>
          have hnil : ∀ ys : List (EMElem W),
              (runTwoStream (relabelJoinStep (W := W) keyF0) () [] ys).2 = [] := by
            intro ys
            induction ys with
            | nil => simp [runTwoStream_nil_nil]
            | cons y yt ihy => simp [runTwoStream_nil_cons, relabelJoinStep, ihy]
          simpa using hnil _
      | cons e et =>
          have he := hxs_key e List.mem_cons_self
          have hr0_lt : r0 < n := by omega
          have hdrop : (List.finRange n).drop r0 =
              ⟨r0, hr0_lt⟩ :: (List.finRange n).drop (r0 + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
          rw [hdrop, List.map_cons, runTwoStream_cons_cons]
          have hrW : r0 < W := by omega
          have hsW : (σ.symm ⟨r0, hr0_lt⟩).val < W := by omega
          have hrf0 : (mkElem W r0 (σ.symm ⟨r0, hr0_lt⟩).val 0 0).f0.val = r0 := by
            simp [finOfNat_val hrW]
          have hrf1 : (mkElem W r0 (σ.symm ⟨r0, hr0_lt⟩).val 0 0).f1.val =
              (σ.symm ⟨r0, hr0_lt⟩).val := by
            simp [finOfNat_val hsW]
          by_cases hkeq : (if keyF0 then e.f0.val else e.f1.val) = r0
          · simp only [relabelJoinStep, hrf0, hkeq, ↓reduceIte, Bool.true_or, Bool.false_eq_true,
              hrf1]
            rw [List.map_cons]
            congr 1
            · simp only [show (if keyF0 then e.f0.val else e.f1.val) < n from he.2, ↓reduceDIte]
              have hfin : (⟨if keyF0 then e.f0.val else e.f1.val, he.2⟩ : Fin n) = ⟨r0, hr0_lt⟩ :=
                Fin.ext hkeq
              rw [hfin]
            · rw [List.pairwise_cons] at hxs_mono
              have hrec := ih (et.length + (n - r0)) (by simp at hd; omega) r0 hr0 et rfl
                (fun x hx => hxs_key x (List.mem_cons_of_mem e hx)) hxs_mono.2
              simpa only [hdrop, List.map_cons] using hrec
          · simp only [relabelJoinStep, hrf0, hkeq, ↓reduceIte, Bool.or_false, Bool.not_true,
              Bool.false_eq_true]
            have hrec := ih ((e :: et).length + (n - (r0 + 1))) (by simp at hd ⊢; omega) (r0 + 1)
              (by omega) (e :: et) rfl
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact ⟨by omega, he.2⟩
                · rw [List.pairwise_cons] at hxs_mono
                  have hle := hxs_mono.1 x hxt
                  have hx_k := hxs_key x (List.mem_cons_of_mem e hxt)
                  exact ⟨by omega, hx_k.2⟩) hxs_mono
            exact hrec

private theorem dirEdgeArray_comap_perm {W : ℕ} [NeZero W] {n : ℕ} (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n) :
    ((dirEdgeArray W G).map fun e =>
        if h0 : e.f0.val < n then
          if h1 : e.f1.val < n then
            mkElem W (σ.symm ⟨e.f0.val, h0⟩).val (σ.symm ⟨e.f1.val, h1⟩).val 0 0
          else e
        else e).Perm (dirEdgeArray W (G.comap σ)) := by
  have hnd_src : (dirEdgeArray W G).Nodup := by
    rw [dirEdgeArray_eq_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (adjList_nodup G v).map fun a b hab => ?_, ?_⟩
    · have h1 := congrArg (fun e : EMElem W => e.f1.val) hab
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at h1
      exact Fin.ext h1
    · refine (List.pairwise_lt_finRange n).imp fun {v₁ v₂} hlt x hx hy => ?_
      simp only [List.mem_map] at hx hy
      obtain ⟨u₁, _, rfl⟩ := hx
      obtain ⟨u₂, _, heq⟩ := hy
      have h0 := congrArg (fun e : EMElem W => e.f0.val) heq
      simp only [mkElem_eq_mk, finOfNat_val (by omega : v₁.val < W),
        finOfNat_val (by omega : v₂.val < W)] at h0
      omega
  have hnd_dst : (dirEdgeArray W (G.comap σ)).Nodup := by
    rw [dirEdgeArray_eq_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (adjList_nodup (G.comap σ) v).map fun a b hab => ?_, ?_⟩
    · have h1 := congrArg (fun e : EMElem W => e.f1.val) hab
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at h1
      exact Fin.ext h1
    · refine (List.pairwise_lt_finRange n).imp fun {v₁ v₂} hlt x hx hy => ?_
      simp only [List.mem_map] at hx hy
      obtain ⟨u₁, _, rfl⟩ := hx
      obtain ⟨u₂, _, heq⟩ := hy
      have h0 := congrArg (fun e : EMElem W => e.f0.val) heq
      simp only [mkElem_eq_mk, finOfNat_val (by omega : v₁.val < W),
        finOfNat_val (by omega : v₂.val < W)] at h0
      omega
  have hnd_map : ((dirEdgeArray W G).map fun e =>
      if h0 : e.f0.val < n then
        if h1 : e.f1.val < n then
          mkElem W (σ.symm ⟨e.f0.val, h0⟩).val (σ.symm ⟨e.f1.val, h1⟩).val 0 0
        else e
      else e).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_src]
    intro a ha b hb hab
    rw [mem_dirEdgeArray_iff] at ha hb
    obtain ⟨v₁, u₁, _, rfl⟩ := ha
    obtain ⟨v₂, u₂, _, rfl⟩ := hb
    simp only [mkElem_eq_mk, finOfNat_val (by omega : v₁.val < W),
      finOfNat_val (by omega : u₁.val < W),
      finOfNat_val (by omega : v₂.val < W), finOfNat_val (by omega : u₂.val < W),
      v₁.isLt, u₁.isLt, v₂.isLt, u₂.isLt, ↓reduceDIte] at hab
    have hf0 := congrArg (fun e : EMElem W => e.f0.val) hab
    have hf1 := congrArg (fun e : EMElem W => e.f1.val) hab
    simp only [finOfNat_val (by omega : (σ.symm v₁).val < W),
      finOfNat_val (by omega : (σ.symm v₂).val < W),
      finOfNat_val (by omega : (σ.symm u₁).val < W),
      finOfNat_val (by omega : (σ.symm u₂).val < W)] at hf0 hf1
    have hv : v₁ = v₂ := σ.symm.injective (Fin.ext hf0)
    have hu : u₁ = u₂ := σ.symm.injective (Fin.ext hf1)
    subst hv; subst hu; rfl
  rw [List.perm_ext_iff_of_nodup hnd_map hnd_dst]
  intro x
  rw [List.mem_map, mem_dirEdgeArray_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [mem_dirEdgeArray_iff] at he
    obtain ⟨v, u, huv, rfl⟩ := he
    refine ⟨σ.symm v, σ.symm u, by simpa using huv, ?_⟩
    simp only [mkElem_eq_mk, finOfNat_val (by omega : v.val < W),
      finOfNat_val (by omega : u.val < W),
      v.isLt, u.isLt, ↓reduceDIte]
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨mkElem W (σ i).val (σ j).val 0 0,
      (mem_dirEdgeArray_iff G).mpr ⟨σ i, σ j, hij, rfl⟩, ?_⟩
    simp only [mkElem_eq_mk, finOfNat_val (by omega : (σ i).val < W),
      finOfNat_val (by omega : (σ j).val < W), (σ i).isLt, (σ j).isLt, ↓reduceDIte,
      Fin.eta, Equiv.symm_apply_apply]

/-- First-order EM program relabeling `dirEdgeArray W G` by `rankArray W σ` into
`dirEdgeArray W (G.comap σ)`.
Input: `(dirBase, rankBase, n, twoM, buf1, buf2, bufScr, outBase)`. -/
@[expose]
def emRelabelDirEdges {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (dirBase, rankBase, n, twoM, buf1, _, _, _) := inp
        (inp, (dirBase, finOfNat W (numBlocks B twoM.val),
          rankBase, finOfNat W (numBlocks B n.val), buf1, ()))).comp
      (((emTwoStream (W := W) (M := M) (B := B) (by omega)
          (relabelJoinStep (W := W) true)).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, _, _, twoM, buf1, buf2, bufScr, _) := inp
        (inp, (buf1, finOfNat W (numBlocks B twoM.val), bufScr, buf2))).comp
      (((emSort (W := W) (M := M) (B := B) (leF1F0 (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, rankBase, n, twoM, buf1, buf2, _, _) := inp
        (inp, (buf2, finOfNat W (numBlocks B twoM.val),
          rankBase, finOfNat W (numBlocks B n.val), buf1, ()))).comp
      (((emTwoStream (W := W) (M := M) (B := B) (by omega)
          (relabelJoinStep (W := W) false)).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s4 : EMProg W M B In Unit :=
    (EMProg.pure fun inp =>
        let (_, _, _, twoM, buf1, _, bufScr, outBase) := inp
        (buf1, finOfNat W (numBlocks B twoM.val), bufScr, outBase)).comp
      (emSort (W := W) (M := M) (B := B) (leF0F1 (W := W)))
  s1.comp (s2.comp (s3.comp s4))

/-- **Operational Graph Relabeling Theorem (`emRelabelDirEdges_run`)**: given `dirEdgeArray W G`
at `dirBase` and `rankArray W σ` at `rankBase`, writes `dirEdgeArray W (G.comap σ)` to `outBase`
in at most `20 * sortIO M B (n + 2 * m + 1)` I/Os. -/
theorem emRelabelDirEdges_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hnmW : n + 2 * G.edgeFinset.card + 1 < W)
    {dirBase rankBase buf1 buf2 bufScr outBase : Fin W}
    (hdisj :
      let S := numBlocks B (2 * G.edgeFinset.card + n)
      (buf1.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ buf1.val) ∧
      (buf1.val + S ≤ rankBase.val ∨ rankBase.val + S ≤ buf1.val) ∧
      (buf2.val + S ≤ buf1.val ∨ buf1.val + S ≤ buf2.val) ∧
      (bufScr.val + S ≤ buf1.val ∨ buf1.val + S ≤ bufScr.val) ∧
      (buf2.val + S ≤ bufScr.val ∨ bufScr.val + S ≤ buf2.val) ∧
      (buf2.val + S ≤ rankBase.val ∨ rankBase.val + S ≤ buf2.val) ∧
      (bufScr.val + S ≤ rankBase.val ∨ rankBase.val + S ≤ bufScr.val) ∧
      (outBase.val + S ≤ buf1.val ∨ buf1.val + S ≤ outBase.val) ∧
      (outBase.val + S ≤ bufScr.val ∨ bufScr.val + S ≤ outBase.val))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdir : DiskSlice cfg.disk B dirBase.val (dirEdgeArray W G))
    (hrank : DiskSlice cfg.disk B rankBase.val (rankArray W σ)) :
    ∃ cfg' io,
      (emRelabelDirEdges (W := W) (M := M) (B := B) hF).Run
        (dirBase, rankBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          buf1, buf2, bufScr, outBase) cfg () cfg' io ∧
      io ≤ 20 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      DiskSlice cfg'.disk B outBase.val (dirEdgeArray W (G.comap σ)) ∧
      (∀ a,
        (a < buf1.val ∨ buf1.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < buf2.val ∨ buf2.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        (a < outBase.val ∨ outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * G.edgeFinset.card
  dsimp only at hdisj
  rcases hdisj with ⟨hd_1d, hd_1r, hd_21, hd_s1, hd_2s, hd_2r, hd_sr, hd_o1, hd_os⟩
  have hdl : (dirEdgeArray W G).length = twoM := dirEdgeArray_length W G
  have hrl : (rankArray W σ).length = n := rankArray_length W σ
  have hnbM_le : numBlocks B twoM ≤ numBlocks B (twoM + n) := numBlocks_mono (by omega)
  have hnbN_le : numBlocks B n ≤ numBlocks B (twoM + n) := numBlocks_mono (by omega)
  have hnbMW : numBlocks B twoM < W := by have := numBlocks_le_self (B := B) (N := twoM) hB; omega
  have hnbNW : numBlocks B n < W := by have := numBlocks_le_self (B := B) (N := n) hB; omega
  have hfnM : finOfNat W (numBlocks B twoM) = ⟨numBlocks B twoM, hnbMW⟩ := by
    ext; exact finOfNat_val hnbMW
  have hfnN : finOfNat W (numBlocks B n) = ⟨numBlocks B n, hnbNW⟩ := by
    ext; exact finOfNat_val hnbNW
  -- Step 1: join dirEdgeArray with rankArray on f0
  obtain ⟨cfg₁, hrun₁, hds₁, hout₁⟩ := emTwoStream_run hB (by omega)
    (relabelJoinStep (W := W) true) (baseL := dirBase) (baseR := rankBase) (outBase := buf1)
    (xs := dirEdgeArray W G) (ys := rankArray W σ)
    (by rw [hdl, hrl]; omega)
    (by rw [hdl, hrl]; rcases hd_1d with h | h <;> [left; right] <;> omega)
    (by rw [hdl, hrl]; rcases hd_1r with h | h <;> [left; right] <;> omega)
    () cfg hwf hdir hrank
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  set list1 := (runTwoStream (relabelJoinStep (W := W) true) ()
    (dirEdgeArray W G) (rankArray W σ)).2
  have hlist1_eq : list1 = (dirEdgeArray W G).map fun e =>
      if h : e.f0.val < n then mkElem W (σ.symm ⟨e.f0.val, h⟩).val e.f1.val 0 0 else e := by
    have h := runTwoStream_relabelJoin (W := W) true (by omega) σ 0 (Nat.zero_le n)
      (dirEdgeArray W G)
      (fun e he => by
        rw [mem_dirEdgeArray_iff] at he; obtain ⟨v, u, _, rfl⟩ := he
        simp [finOfNat_val (by omega : v.val < W)])
      ((dirEdgeArray_pairwise_leF0F1 (by omega) G).imp fun {a b} hab => by
        simp only [leF0F1_eq_true] at hab; simp only [↓reduceIte]; omega)
    dsimp only [list1]; rw [rankArray_eq_map]
    simpa only [List.drop_zero, ↓reduceIte] using h
  have hlist1_len : list1.length = twoM := by rw [hlist1_eq, List.length_map, hdl]
  have hrank₁ : DiskSlice cfg₁.disk B rankBase.val (rankArray W σ) := by
    refine hrank.frame_unchanged fun j hj => hout₁ _ ?_
    rw [hrl] at hj; rw [hlist1_len]
    rcases hd_1r with h | h <;> [right; left] <;> omega
  -- Step 2: sort list1 by f1 (leF1F0) into buf2
  obtain ⟨list2, cfg₂, io₂, hrun₂, hio₂, hperm₂, hpw₂, hds₂, hout₂⟩ :=
    emSort_run hB hF (leF1F0 (W := W)) leF1F0_trans leF1F0_total
      (inBase := buf1) (scratchBase := bufScr) (outBase := buf2) (xs := list1)
      (by rw [hlist1_len]; omega)
      (by rw [hlist1_len]; rcases hd_21 with h | h <;> [left; right] <;> omega)
      (by rw [hlist1_len]; rcases hd_s1 with h | h <;> [left; right] <;> omega)
      (by rw [hlist1_len]; rcases hd_2s with h | h <;> [left; right] <;> omega)
      hwf₁ hds₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hlist2_len : list2.length = twoM := by rw [hperm₂.length_eq, hlist1_len]
  have hrank₂ : DiskSlice cfg₂.disk B rankBase.val (rankArray W σ) := by
    refine hrank₁.frame_unchanged fun j hj => hout₂ _ ?_ ?_
    · rw [hrl] at hj; rw [hlist1_len]; rcases hd_2r with h | h <;> [right; left] <;> omega
    · rw [hrl] at hj; rw [hlist1_len]; rcases hd_sr with h | h <;> [right; left] <;> omega
  -- Step 3: join list2 with rankArray on f1 into buf1
  obtain ⟨cfg₃, hrun₃, hds₃, hout₃⟩ := emTwoStream_run hB (by omega)
    (relabelJoinStep (W := W) false) (baseL := buf2) (baseR := rankBase) (outBase := buf1)
    (xs := list2) (ys := rankArray W σ)
    (by rw [hlist2_len, hrl]; omega)
    (by rw [hlist2_len, hrl]; rcases hd_21 with h | h <;> [right; left] <;> omega)
    (by rw [hlist2_len, hrl]; rcases hd_1r with h | h <;> [left; right] <;> omega)
    () cfg₂ hwf₂ hds₂ hrank₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  set list3 := (runTwoStream (relabelJoinStep (W := W) false) () list2 (rankArray W σ)).2
  have hlist3_eq : list3 = list2.map fun e =>
      if h : e.f1.val < n then mkElem W e.f0.val (σ.symm ⟨e.f1.val, h⟩).val 0 0 else e := by
    have h := runTwoStream_relabelJoin (W := W) false (by omega) σ 0 (Nat.zero_le n) list2
      (fun e he => by
        have he1 := hperm₂.subset he
        rw [hlist1_eq, List.mem_map] at he1
        obtain ⟨e0, he0, rfl⟩ := he1
        rw [mem_dirEdgeArray_iff] at he0; obtain ⟨v, u, _, rfl⟩ := he0
        simp [finOfNat_val (by omega : v.val < W), finOfNat_val (by omega : u.val < W)])
      (hpw₂.imp fun {a b} hab => by
        simp only [leF1F0_eq_true] at hab; simp only [Bool.false_eq_true, ↓reduceIte]
        omega)
    dsimp only [list3]; rw [rankArray_eq_map]
    simpa only [List.drop_zero, Bool.false_eq_true, ↓reduceIte] using h
  have hlist3_len : list3.length = twoM := by rw [hlist3_eq, List.length_map, hlist2_len]
  -- Step 4: sort list3 by leF0F1 into outBase
  obtain ⟨list4, cfg₄, io₄, hrun₄, hio₄, hperm₄, hpw₄, hds₄, hout₄⟩ :=
    emSort_run hB hF (leF0F1 (W := W)) leF0F1_trans leF0F1_total
      (inBase := buf1) (scratchBase := bufScr) (outBase := outBase) (xs := list3)
      (by rw [hlist3_len]; omega)
      (by rw [hlist3_len]; rcases hd_o1 with h | h <;> [left; right] <;> omega)
      (by rw [hlist3_len]; rcases hd_s1 with h | h <;> [left; right] <;> omega)
      (by rw [hlist3_len]; rcases hd_os with h | h <;> [left; right] <;> omega)
      hwf₃ hds₃
  have hperm_final : list4.Perm (dirEdgeArray W (G.comap σ)) := by
    refine hperm₄.trans ?_
    rw [hlist3_eq]
    have h1 := (hperm₂.map (fun e =>
        if h : e.f1.val < n then mkElem W e.f0.val (σ.symm ⟨e.f1.val, h⟩).val 0 0 else e))
    refine h1.trans ?_
    rw [hlist1_eq, List.map_map]
    have hmap_eq : ((dirEdgeArray W G).map
        ((fun e =>
            if h : e.f1.val < n then mkElem W e.f0.val (σ.symm ⟨e.f1.val, h⟩).val 0 0 else e) ∘
          fun e =>
            if h : e.f0.val < n then mkElem W (σ.symm ⟨e.f0.val, h⟩).val e.f1.val 0 0 else e)) =
        (dirEdgeArray W G).map fun e =>
          if h0 : e.f0.val < n then
            if h1 : e.f1.val < n then
              mkElem W (σ.symm ⟨e.f0.val, h0⟩).val (σ.symm ⟨e.f1.val, h1⟩).val 0 0
            else e
          else e := by
      apply List.map_congr_left
      intro e he
      rw [mem_dirEdgeArray_iff] at he
      obtain ⟨v, u, _, rfl⟩ := he
      simp only [Function.comp_apply, mkElem_eq_mk,
        finOfNat_val (by omega : v.val < W),
        finOfNat_val (by omega : u.val < W), finOfNat_val (by omega : (σ.symm v).val < W),
        v.isLt, u.isLt, ↓reduceDIte]
    rw [hmap_eq]
    exact dirEdgeArray_comap_perm (by omega) G σ
  have hlist4_eq : list4 = dirEdgeArray W (G.comap σ) := by
    apply eq_of_perm_pairwise hperm_final hpw₄ (dirEdgeArray_pairwise_leF0F1 (by omega) (G.comap σ))
    intro a ha b hb h1 h2
    have ha' := (mem_dirEdgeArray_iff (G.comap σ)).mp (hperm_final.subset ha)
    have hb' := (mem_dirEdgeArray_iff (G.comap σ)).mp (hperm_final.subset hb)
    obtain ⟨v₁, u₁, _, rfl⟩ := ha'
    obtain ⟨v₂, u₂, _, rfl⟩ := hb'
    simp only [leF0F1_eq_true, mkElem_eq_mk,
      finOfNat_val (by omega : v₁.val < W), finOfNat_val (by omega : u₁.val < W),
      finOfNat_val (by omega : v₂.val < W), finOfNat_val (by omega : u₂.val < W)] at h1 h2
    have hv : v₁ = v₂ := Fin.ext (by omega)
    have hu : u₁ = u₂ := Fin.ext (by omega)
    subst hv; subst hu; rfl
  rw [hlist4_eq] at hds₄
  have hlist1_len' :
      (runTwoStream (relabelJoinStep (W := W) true) ()
        (dirEdgeArray W G) (rankArray W σ)).2.length = twoM := hlist1_len
  have hlist3_len' :
      (runTwoStream (relabelJoinStep (W := W) false) ()
        list2 (rankArray W σ)).2.length = twoM := hlist3_len
  have hio1_eq : numBlocks B twoM + numBlocks B n + numBlocks B twoM =
      2 * numBlocks B twoM + numBlocks B n := by ring
  have hio_tot : (2 * numBlocks B twoM + numBlocks B n) +
      (io₂ + ((2 * numBlocks B twoM + numBlocks B n) + io₄)) ≤
      20 * sortIO M B (n + twoM + 1) := by
    have hsM : sortIO M B twoM ≤ sortIO M B (n + twoM + 1) := sortIO_mono (by omega)
    have hnb1 : numBlocks B twoM ≤ sortIO M B (n + twoM + 1) :=
      (numBlocks_mono (by omega : twoM ≤ n + twoM + 1)).trans
        ((numBlocks_le_scanIO B _).trans (scanIO_le_sortIO M B _))
    have hnb2 : numBlocks B n ≤ sortIO M B (n + twoM + 1) :=
      (numBlocks_mono (by omega : n ≤ n + twoM + 1)).trans
        ((numBlocks_le_scanIO B _).trans (scanIO_le_sortIO M B _))
    rw [hlist1_len] at hio₂
    rw [hlist3_len] at hio₄
    omega
  have hrun₁' := hrun₁; simp only [hdl, hrl, hlist1_len'] at hrun₁'; rw [hio1_eq] at hrun₁'
  have hrun₂' := hrun₂; simp only [hlist1_len] at hrun₂'
  have hrun₃' := hrun₃; simp only [hlist2_len, hrl, hlist3_len'] at hrun₃'; rw [hio1_eq] at hrun₃'
  have hrun₄' := hrun₄; simp only [hlist3_len] at hrun₄'
  refine ⟨cfg₄, _, ?_, hio_tot, hds₄, fun a h1 h2 hs ho => ?_⟩
  · dsimp only [emRelabelDirEdges]
    have hfnM' : finOfNat W (numBlocks B (2 * G.edgeFinset.card)) = ⟨numBlocks B twoM, hnbMW⟩ :=
      hfnM
    let inp0 := (dirBase, rankBase, (⟨n, by omega⟩ : Fin W),
      (⟨2 * G.edgeFinset.card, by omega⟩ : Fin W), buf1, buf2, bufScr, outBase)
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add (2 * numBlocks B twoM + numBlocks B n)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfnM', hfnN]
      rw [← Nat.add_zero (2 * numBlocks B twoM + numBlocks B n)]
      exact EMProg.run_comp hwf (EMProg.run_first _ hrun₁') (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp0) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hfnM']
        rw [← Nat.add_zero io₂]
        exact EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := inp0) ?_ ?_
        · rw [← Nat.zero_add (2 * numBlocks B twoM + numBlocks B n)]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [inp0, hfnM', hfnN]
          rw [← Nat.add_zero (2 * numBlocks B twoM + numBlocks B n)]
          exact EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
        · rw [← Nat.zero_add io₄]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [inp0, hfnM']
          exact hrun₄'
  · rw [hout₄ a (by rwa [hlist3_len]) (by rwa [hlist3_len]),
      hout₃ a (by rwa [hlist3_len]),
      hout₂ a (by rwa [hlist1_len]) (by rwa [hlist1_len]),
      hout₁ a (by rwa [hlist1_len])]

/-! ### Rebuilding `AdjRowRep` from `dirEdgeArray` (`emBuildAdjFromDir`) -/

/-- Generator step producing `[mkElem W 0 0 0 0, ..., mkElem W n 0 0 0]`. -/
@[expose]
def rangeGenStep {W : ℕ} [NeZero W] : Fin W → Fin W × EMElem W :=
  fun i => (finOfNat W (i.val + 1), mkElem W i.val 0 0 0)

theorem rangeGenStep_eval {W : ℕ} [NeZero W] (i : Fin W) :
    rangeGenStep i = (finOfNat W (i.val + 1), mkElem W i.val 0 0 0) := rfl

private theorem genList_rangeGenStep {W : ℕ} [NeZero W] (k s : ℕ) (hW : s + k < W) :
    (genList (rangeGenStep (W := W)) k ⟨s, by omega⟩).2 =
      (List.range k).map fun j => mkElem W (s + j) 0 0 0 := by
  induction k generalizing s with
  | zero => simp [genList_zero]
  | succ m ih =>
      simp only [genList_succ, rangeGenStep_eval]
      have hfn : finOfNat W (s + 1) = ⟨s + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
      rw [hfn, ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Two-stream step combining `L = [0, 1, ..., n]` and `R = dirEdgeArray W H` to emit
`ptrArray W H`. -/
@[expose]
def buildPtrStep {W : ℕ} [NeZero W] :
    Fin W → Option (EMElem W) → Option (EMElem W) → Fin W × Bool × Bool × Option (EMElem W)
  | pos, some i, some e =>
      if e.f0.val < i.f0.val then
        (finOfNat W (pos.val + 1), false, true, none)
      else
        (pos, true, false, some (mkElem W pos.val 0 0 0))
  | pos, some _, none => (pos, true, false, some (mkElem W pos.val 0 0 0))
  | pos, none, some _ => (pos, false, true, none)
  | pos, none, none => (pos, false, false, none)

private theorem runTwoStream_buildPtrStep {W : ℕ} [NeZero W] {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnW : n + 1 < W) (hmW : 2 * H.edgeFinset.card < W) :
    (runTwoStream (buildPtrStep (W := W)) ⟨0, NeZero.pos W⟩
      ((List.range (n + 1)).map fun i => mkElem W i 0 0 0) (dirEdgeArray W H)).2 =
      ptrArray W H := by
  have hgen : ∀ (i : ℕ) (hi : i ≤ n + 1) (pos : ℕ) (rest : List (EMElem W))
      (hpos : pos + rest.length = 2 * H.edgeFinset.card)
      (hrest_eq : rest = (dirEdgeArray W H).drop pos)
      (hpos_eq : i = 0 → pos = 0)
      (hpos_ge : ∀ hi0 : 0 < i, adjOffset H (i - 1) ≤ pos ∧ pos ≤ adjOffset H (min i n)),
      (runTwoStream (buildPtrStep (W := W)) ⟨pos, by omega⟩
        (((List.range (n + 1)).drop i).map fun j => mkElem W j 0 0 0) rest).2 =
        ((List.range (n + 1)).drop i).map fun j => mkElem W (adjOffset H j) 0 0 0 := by
    intro i hi pos rest
    generalize hd : (n + 1 - i) + rest.length = d
    induction d using Nat.strongRecOn generalizing i pos rest with
    | ind d ih =>
        intro hpos hrest_eq hpos_eq hpos_ge
        by_cases hin : i = n + 1
        · subst hin
          have hnil : ((List.range (n + 1)).drop (n + 1)).map
              (fun j => mkElem W j 0 0 0) = [] := by
            rw [List.drop_eq_nil_of_le (by simp), List.map_nil]
          rw [hnil, List.drop_eq_nil_of_le (by simp), List.map_nil]
          have hnil_run : ∀ (p : Fin W) (l : List (EMElem W)),
              (runTwoStream (buildPtrStep (W := W)) p [] l).2 = [] := by
            intro p l
            induction l with
            | nil => simp [runTwoStream_nil_nil]
            | cons _ et ihe => simp [runTwoStream_nil_cons, buildPtrStep, ihe]
          exact hnil_run _ rest
        · have hilt : i < n + 1 := by omega
          have hdrop_i : (List.range (n + 1)).drop i = i :: (List.range (n + 1)).drop (i + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
          rw [hdrop_i, List.map_cons, List.map_cons]
          have hiW : i < W := by omega
          have hif0 : (mkElem W i 0 0 0).f0.val = i := by simp [finOfNat_val hiW]
          cases rest with
          | nil =>
              have hpos_full : pos = 2 * H.edgeFinset.card := by
                simp only [List.length_nil, Nat.add_zero] at hpos; exact hpos
              have hoff_i : adjOffset H i = 2 * H.edgeFinset.card := by
                have hle : adjOffset H i ≤ 2 * H.edgeFinset.card :=
                  adjOffset_le_twice_edges H (by omega)
                by_cases hi0 : i = 0
                · subst hi0; have := hpos_eq rfl; omega
                · have hg := (hpos_ge (by omega)).2
                  have hmin : min i n = i := min_eq_left (by omega)
                  rw [hmin] at hg; omega
              rw [runTwoStream_cons_nil]
              simp only [buildPtrStep, hpos_full, hoff_i]
              congr 1
              simpa only [hpos_full] using
                ih (n + 1 - (i + 1) + 0) (by omega) (i + 1) (by omega) pos [] (by simp)
                  (by omega) hrest_eq (fun h => by omega) (fun _ => by
                    have h1 : adjOffset H i ≤ pos := by omega
                    have h2 : pos ≤ adjOffset H (min (i + 1) n) := by
                      have := adjOffset_mono H (show i ≤ min (i + 1) n by omega)
                      omega
                    exact ⟨by simpa using h1, h2⟩)
          | cons e et =>
              have hpos_lt : pos < (dirEdgeArray W H).length := by
                rw [dirEdgeArray_length]; simp at hpos; omega
              have he_get : e = (dirEdgeArray W H)[pos]'hpos_lt := by
                have h := congrArg List.head? hrest_eq
                rw [List.head?_cons, List.head?_drop, List.getElem?_eq_getElem hpos_lt] at h
                exact Option.some.inj h
              have hpos_in_vertex : ∀ (v : ℕ) (hv : v < n),
                  adjOffset H v ≤ pos → pos < adjOffset H (v + 1) → e.f0.val = v := by
                intro v hv hlo hhi
                have hdrop_v : ((dirEdgeArray W H).drop (adjOffset H v)).take (H.degree ⟨v, hv⟩) =
                    (adjList H ⟨v, hv⟩).map fun u => mkElem W v u.val 0 0 := by
                  rw [dirEdgeArray_eq_flatMap]
                  let f : Fin n → List (EMElem W) := fun w =>
                    (adjList H w).map fun u => mkElem W w.val u.val 0 0
                  have hsplit : List.finRange n =
                      (List.finRange n).take v ++ [⟨v, hv⟩] ++ (List.finRange n).drop (v + 1) := by
                    have h1 := (List.take_append_drop v (List.finRange n)).symm
                    have h2 : (List.finRange n).drop v =
                        ⟨v, hv⟩ :: (List.finRange n).drop (v + 1) := by
                      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
                    conv_lhs => rw [h1, h2]
                    simp [List.append_assoc]
                  have hl1 : (((List.finRange n).take v).flatMap f).length = adjOffset H v := by
                    rw [List.length_flatMap]; rw [adjOffset_eq_sum]
                    congr 1; apply List.map_congr_left; intro w _; simp [f, adjList_length]
                  have hl2 : (f ⟨v, hv⟩).length = H.degree ⟨v, hv⟩ := by simp [f, adjList_length]
                  change (((List.finRange n).flatMap f).drop (adjOffset H v)).take
                      (H.degree ⟨v, hv⟩) = f ⟨v, hv⟩
                  conv_lhs => rw [hsplit]
                  rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
                    List.append_assoc, ← hl1, List.drop_left, ← hl2, List.take_left]
                have hsub_lt : pos - adjOffset H v < H.degree ⟨v, hv⟩ := by
                  rw [adjOffset_succ H hv] at hhi; omega
                have hget_dt : (((dirEdgeArray W H).drop (adjOffset H v)).take (H.degree ⟨v, hv⟩))[
                    pos - adjOffset H v]'(by
                      rw [hdrop_v, List.length_map, adjList_length]; exact hsub_lt) =
                    (dirEdgeArray W H)[pos]'hpos_lt := by
                  rw [List.getElem_take, List.getElem_drop]
                  congr 1; omega
                have he_mem : e ∈ (adjList H ⟨v, hv⟩).map fun u => mkElem W v u.val 0 0 := by
                  have hmem_dt : (dirEdgeArray W H)[pos]'hpos_lt ∈
                      ((dirEdgeArray W H).drop (adjOffset H v)).take (H.degree ⟨v, hv⟩) :=
                    hget_dt ▸ List.getElem_mem _
                  rw [hdrop_v] at hmem_dt
                  rwa [he_get]
                simp only [List.mem_map] at he_mem
                obtain ⟨u, _, rfl⟩ := he_mem
                simp [finOfNat_val (by omega : v < W)]
              -- Find whether pos < adjOffset H i
              by_cases hlt_off : pos < adjOffset H i
              · have hi_pos : 0 < i := by
                  by_contra h0
                  have hi0 : i = 0 := by omega
                  subst hi0
                  rw [adjOffset_zero] at hlt_off; omega
                have hge_prev := (hpos_ge hi_pos).1
                have hi_sub_lt : i - 1 < n := by omega
                have he_f0 : e.f0.val = i - 1 :=
                  hpos_in_vertex (i - 1) hi_sub_lt hge_prev (by rwa [Nat.sub_add_cancel hi_pos])
                have hlt_ef0 : e.f0.val < i := by omega
                have hpos1W : pos + 1 < W := by rw [dirEdgeArray_length] at hpos_lt; omega
                have hfn_pos : finOfNat W (pos + 1) = ⟨pos + 1, hpos1W⟩ := by
                  ext; exact finOfNat_val hpos1W
                rw [runTwoStream_cons_cons]
                simp only [buildPtrStep, hif0, hlt_ef0, ↓reduceIte, Bool.or_false, Bool.not_true,
                  Bool.false_eq_true, hfn_pos]
                have het_drop : et = (dirEdgeArray W H).drop (pos + 1) := by
                  have h1 := congrArg List.tail hrest_eq
                  simpa [List.tail_drop] using h1
                have hrec := ih ((n + 1 - i) + et.length) (by simp at hd ⊢; omega) i hi (pos + 1) et
                  rfl (by simp at hpos; omega) het_drop (fun h => by omega) (fun _ => by
                    have hmin : min i n = i := min_eq_left (by omega)
                    rw [hmin]; omega)
                simpa only [hdrop_i, List.map_cons] using hrec
              · have hpos_eq_off : pos = adjOffset H i := by
                  by_cases hi0 : i = 0
                  · subst hi0; rw [adjOffset_zero]; exact hpos_eq rfl
                  · have hg := (hpos_ge (by omega)).2
                    have hmin : min i n = i := min_eq_left (by omega)
                    rw [hmin] at hg; omega
                -- Since pos = adjOffset H i < 2m = adjOffset H n, we must have i < n and e.f0 ≥ i
                have hi_lt_n : i < n := by
                  by_contra hge; have hin' : i = n := by omega
                  rw [hin', adjOffset_n] at hpos_eq_off
                  simp at hpos; omega
                -- Find the unique vertex v ≥ i with adjOffset H v ≤ pos < adjOffset H (v + 1)
                have hex_v : ∃ v < n, i ≤ v ∧ adjOffset H v ≤ pos ∧ pos < adjOffset H (v + 1) := by
                  have hstep_v : ∀ m : ℕ, m ≤ n → adjOffset H m ≤ pos →
                      ∃ v < n, m ≤ v ∧ adjOffset H v ≤ pos ∧ pos < adjOffset H (v + 1) := by
                    intro m
                    generalize hdm : n - m = dm
                    induction dm generalizing m with
                    | zero =>
                        intro hm hle
                        have : m = n := by omega
                        subst this; rw [adjOffset_n] at hle; simp at hpos; omega
                    | succ dm' ihm =>
                        intro hm hle
                        by_cases hlt1 : pos < adjOffset H (m + 1)
                        · exact ⟨m, by omega, le_rfl, hle, hlt1⟩
                        · obtain ⟨v, hvn, hmv, h1, h2⟩ :=
                            ihm (m + 1) (by omega) (by omega) (by omega)
                          exact ⟨v, hvn, by omega, h1, h2⟩
                  exact hstep_v i (by omega) (by omega)
                obtain ⟨v, hvn, hiv, hlo_v, hhi_v⟩ := hex_v
                have he_f0 : e.f0.val = v := hpos_in_vertex v hvn hlo_v hhi_v
                have hnot_lt : ¬ e.f0.val < i := by omega
                rw [runTwoStream_cons_cons]
                simp only [buildPtrStep, hif0, hnot_lt, ↓reduceIte, Bool.true_or,
                  Bool.false_eq_true, hpos_eq_off]
                congr 1
                have hrec := ih ((n + 1 - (i + 1)) + (e :: et).length) (by simp at hd ⊢; omega)
                  (i + 1) (by omega) pos (e :: et) rfl hpos hrest_eq (fun h => by omega)
                  (fun _ => by
                    have h1 : adjOffset H i ≤ pos := by omega
                    have h2 : pos ≤ adjOffset H (min (i + 1) n) := by
                      have := adjOffset_mono H (show i ≤ min (i + 1) n by omega)
                      omega
                    exact ⟨by simpa using h1, h2⟩)
                simpa only [hpos_eq_off] using hrec
  have h := hgen 0 (Nat.zero_le _) 0 (dirEdgeArray W H)
    (by rw [dirEdgeArray_length]; omega) (by simp) (fun _ => rfl) (fun h => by omega)
  simpa only [List.drop_zero, ptrArray_eq_map] using h

/-- Map `(v, u, 0, 0) ↦ (u, 0, 0, 0)` stripping source vertex to produce `edgeArray W H`. -/
@[expose]
def stripSrcStep {W : ℕ} [NeZero W] : Unit → EMElem W → Unit × Option (EMElem W) :=
  fun () e => ((), some (mkElem W e.f1.val 0 0 0))

private theorem stepBlock_stripSrc {W : ℕ} [NeZero W] {n : ℕ} (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (stepBlock (stripSrcStep (W := W)) () (dirEdgeArray W H)).2 = edgeArray W H := by
  have hmap : ∀ xs : List (EMElem W),
      (stepBlock (stripSrcStep (W := W)) () xs).2 = xs.map fun e => mkElem W e.f1.val 0 0 0 := by
    intro xs
    induction xs with
    | nil => simp [stepBlock_nil]
    | cons x xt ih => rw [stepBlock_cons]; simp [stripSrcStep, ih]
  rw [hmap]
  rw [dirEdgeArray_eq_flatMap, edgeArray_eq_flatMap]
  rw [List.map_flatMap]
  congr 1; funext v
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  simp [finOfNat_val (by omega : u.val < W)]

/-- First-order EM program rebuilding `AdjRowRep W B H` (`ptrArray` at `ptrOut`, `edgeArray` at
`edgeOut`) from `dirEdgeArray W H` at `dirBase`, using scratch `tmpBase` for `[0..n]`.
Input: `(dirBase, n, twoM, tmpBase, ptrOut, edgeOut)`. -/
@[expose]
def emBuildAdjFromDir {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, n, _, tmpBase, _, _) := inp
        (inp, (tmpBase, finOfNat W (n.val + 1), (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      (((emGenerate (W := W) (M := M) (B := B) (by omega) (rangeGenStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (dirBase, n, twoM, tmpBase, ptrOut, _) := inp
        (inp, (tmpBase, finOfNat W (numBlocks B (n.val + 1)),
          dirBase, finOfNat W (numBlocks B twoM.val), ptrOut, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      (((emTwoStream (W := W) (M := M) (B := B) hF (buildPtrStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In Unit :=
    (EMProg.pure fun inp =>
        let (dirBase, _, twoM, _, _, edgeOut) := inp
        (dirBase, finOfNat W (numBlocks B twoM.val), edgeOut, ())).comp
      ((emScanMap (W := W) (M := M) (B := B) (by omega) (stripSrcStep (W := W))).comp
        (EMProg.pure fun _ => ()))
  s1.comp (s2.comp s3)

/-- **Operational `AdjRowRep` Builder Theorem (`emBuildAdjFromDir_run`)**: given `dirEdgeArray W H`
at `dirBase`, builds `AdjRowRep W B H` at `(ptrOut, edgeOut)` in at most
`6 * scanIO B (n + 2 * m + 1)` I/Os. -/
theorem emBuildAdjFromDir_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnmW : n + 1 + 2 * H.edgeFinset.card < W)
    {dirBase tmpBase ptrOut edgeOut : Fin W}
    (hdisj :
      let S := numBlocks B (n + 1 + 2 * H.edgeFinset.card)
      (tmpBase.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ tmpBase.val) ∧
      (ptrOut.val + S ≤ tmpBase.val ∨ tmpBase.val + S ≤ ptrOut.val) ∧
      (ptrOut.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ ptrOut.val) ∧
      (edgeOut.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ edgeOut.val) ∧
      (edgeOut.val + S ≤ ptrOut.val ∨ ptrOut.val + S ≤ edgeOut.val))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdir : DiskSlice cfg.disk B dirBase.val (dirEdgeArray W H)) :
    ∃ cfg' io,
      (emBuildAdjFromDir (W := W) (M := M) (B := B) hF).Run
        (dirBase, ⟨n, by omega⟩, ⟨2 * H.edgeFinset.card, by omega⟩, tmpBase, ptrOut, edgeOut)
        cfg () cfg' io ∧
      io ≤ 6 * scanIO B (n + 2 * H.edgeFinset.card + 1) ∧
      AdjRowRep W B H cfg'.disk ptrOut.val edgeOut.val ∧
      (∀ a,
        (a < tmpBase.val ∨ tmpBase.val + numBlocks B (n + 1) ≤ a) →
        (a < ptrOut.val ∨ ptrOut.val + numBlocks B (n + 1) ≤ a) →
        (a < edgeOut.val ∨ edgeOut.val + numBlocks B (2 * H.edgeFinset.card) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * H.edgeFinset.card
  dsimp only at hdisj
  rcases hdisj with ⟨hd_td, hd_pt, hd_pd, hd_ed, hd_ep⟩
  have hdl : (dirEdgeArray W H).length = twoM := dirEdgeArray_length W H
  have hel : (edgeArray W H).length = twoM := edgeArray_length W H
  have hnb1_le : numBlocks B (n + 1) ≤ numBlocks B (n + 1 + twoM) := numBlocks_mono (by omega)
  have hnbM_le : numBlocks B twoM ≤ numBlocks B (n + 1 + twoM) := numBlocks_mono (by omega)
  have hnb1W : numBlocks B (n + 1) < W := by
    have := numBlocks_le_self (B := B) (N := n + 1) hB; omega
  have hnbMW : numBlocks B twoM < W := by
    have := numBlocks_le_self (B := B) (N := twoM) hB; omega
  have hfn_n1 : finOfNat W (n + 1) = ⟨n + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
  have hfn1 : finOfNat W (numBlocks B (n + 1)) = ⟨numBlocks B (n + 1), hnb1W⟩ := by
    ext; exact finOfNat_val hnb1W
  have hfnM : finOfNat W (numBlocks B twoM) = ⟨numBlocks B twoM, hnbMW⟩ := by
    ext; exact finOfNat_val hnbMW
  -- Step 1: generate [0..n] at tmpBase
  obtain ⟨cfg₁, hrun₁, hds₁, hout₁⟩ := emGenerate_run hB (by omega) (rangeGenStep (W := W))
    (outBase := tmpBase) (len := n + 1) (by omega) ⟨0, NeZero.pos W⟩ cfg hwf
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hgen_eq : (genList (rangeGenStep (W := W)) (n + 1) ⟨0, NeZero.pos W⟩).2 =
      (List.range (n + 1)).map fun i => mkElem W i 0 0 0 := by
    simpa using genList_rangeGenStep (W := W) (n + 1) 0 (by omega)
  rw [hgen_eq] at hds₁
  have hdir₁ : DiskSlice cfg₁.disk B dirBase.val (dirEdgeArray W H) := by
    refine hdir.frame_unchanged fun j hj => hout₁ _ ?_
    rw [hdl] at hj; rcases hd_td with h | h <;> [right; left] <;> omega
  -- Step 2: two-stream buildPtrStep -> ptrArray W H at ptrOut
  have hrlen : ((List.range (n + 1)).map fun i => mkElem W i 0 0 0).length = n + 1 := by simp
  obtain ⟨cfg₂, hrun₂, hds₂, hout₂⟩ := emTwoStream_run hB hF (buildPtrStep (W := W))
    (baseL := tmpBase) (baseR := dirBase) (outBase := ptrOut)
    (xs := (List.range (n + 1)).map fun i => mkElem W i 0 0 0) (ys := dirEdgeArray W H)
    (by rw [hrlen, hdl]; exact hnmW)
    (by rw [hrlen, hdl]; rcases hd_pt with h | h <;> [left; right] <;> omega)
    (by rw [hrlen, hdl]; rcases hd_pd with h | h <;> [left; right] <;> omega)
    ⟨0, NeZero.pos W⟩ cfg₁ hwf₁ hds₁ hdir₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hptr_eq := runTwoStream_buildPtrStep (W := W) H (by omega) (by omega)
  rw [hptr_eq] at hds₂ hout₂
  have hdir₂ : DiskSlice cfg₂.disk B dirBase.val (dirEdgeArray W H) := by
    refine hdir₁.frame_unchanged fun j hj => hout₂ _ ?_
    rw [hdl] at hj; rw [ptrArray_length]
    rcases hd_pd with h | h <;> [right; left] <;> omega
  -- Step 3: stripSrcStep -> edgeArray W H at edgeOut
  obtain ⟨cfg₃, hrun₃, hds₃, hout₃⟩ := emScanMap_run hB (by omega) (stripSrcStep (W := W))
    (inBase := dirBase) (outBase := edgeOut) (xs := dirEdgeArray W H) (by rw [hdl]; omega)
    (by rw [hdl]; rcases hd_ed with h | h <;> [left; right] <;> omega) () cfg₂ hwf₂ hdir₂
  have hedge_eq := stepBlock_stripSrc (W := W) (by omega) H
  rw [hedge_eq] at hds₃ hout₃
  have hptr_final : DiskSlice cfg₃.disk B ptrOut.val (ptrArray W H) := by
    refine hds₂.frame_unchanged fun j hj => hout₃ _ ?_
    rw [ptrArray_length] at hj; rw [hel]
    rcases hd_ep with h | h <;> [right; left] <;> omega
  have hptr_len' :
      (runTwoStream (buildPtrStep (W := W)) ⟨0, NeZero.pos W⟩
        ((List.range (n + 1)).map fun i => mkElem W i 0 0 0) (dirEdgeArray W H)).2.length =
      n + 1 := by
    rw [hptr_eq, ptrArray_length]
  have hedge_len' :
      (stepBlock (stripSrcStep (W := W)) () (dirEdgeArray W H)).2.length = twoM := by
    rw [hedge_eq, hel]
  have hio2_eq : numBlocks B (n + 1) + numBlocks B twoM + numBlocks B (n + 1) =
      2 * numBlocks B (n + 1) + numBlocks B twoM := by ring
  have hio3_eq : numBlocks B twoM + numBlocks B twoM = 2 * numBlocks B twoM := by ring
  have hio_tot : numBlocks B (n + 1) + ((2 * numBlocks B (n + 1) + numBlocks B twoM) +
      2 * numBlocks B twoM) ≤ 6 * scanIO B (n + twoM + 1) := by
    have h1 : numBlocks B (n + 1) ≤ scanIO B (n + twoM + 1) :=
      (numBlocks_mono (by omega : n + 1 ≤ n + twoM + 1)).trans (numBlocks_le_scanIO B _)
    have h2 : numBlocks B twoM ≤ scanIO B (n + twoM + 1) :=
      (numBlocks_mono (by omega : twoM ≤ n + twoM + 1)).trans (numBlocks_le_scanIO B _)
    omega
  have hrun₂' := hrun₂; simp only [hrlen, hdl, hptr_len'] at hrun₂'; rw [hio2_eq] at hrun₂'
  have hrun₃' := hrun₃; simp only [hdl, hedge_len'] at hrun₃'; rw [hio3_eq] at hrun₃'
  refine ⟨cfg₃, _, ?_, hio_tot, ⟨hptr_final, hds₃⟩, fun a ht hp he => ?_⟩
  · dsimp only [emBuildAdjFromDir]
    let inp0 := (dirBase, (⟨n, by omega⟩ : Fin W), (⟨twoM, by omega⟩ : Fin W),
      tmpBase, ptrOut, edgeOut)
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (n + 1))]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfn_n1]
      rw [← Nat.add_zero (numBlocks B (n + 1))]
      exact EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp0) ?_ ?_
      · rw [← Nat.zero_add (2 * numBlocks B (n + 1) + numBlocks B twoM)]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hfn1, hfnM]
        rw [← Nat.add_zero (2 * numBlocks B (n + 1) + numBlocks B twoM)]
        exact EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add (2 * numBlocks B twoM)]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp0, hfnM]
        rw [← Nat.add_zero (2 * numBlocks B twoM)]
        exact EMProg.run_comp hwf₂ hrun₃' (EMProg.run_pure _ _ cfg₃)
  · rw [hout₃ a (by rwa [hel]), hout₂ a (by rwa [ptrArray_length]), hout₁ a ht]

/-! ### Sorted-stream set operations (`emSortedFindDiff`, `emSortedInter`, `emScanMem`) -/

/-- Two-stream step finding the first element `x ∈ xs` (sorted strictly by `f0`) not in `ys`
(sorted strictly by `f0`), emitting nothing to disk (`0` write I/Os). -/
@[expose]
def sortedFindDiffStep {W : ℕ} :
    Option (Fin W) → Option (EMElem W) → Option (EMElem W) →
      Option (Fin W) × Bool × Bool × Option (EMElem W)
  | some ans, some _, _ => (some ans, true, false, none)
  | some ans, none, some _ => (some ans, false, true, none)
  | some ans, none, none => (some ans, false, false, none)
  | none, some x, some y =>
      if x.f0.val < y.f0.val then (some x.f0, true, false, none)
      else if x.f0.val = y.f0.val then (none, true, true, none)
      else (none, false, true, none)
  | none, some x, none => (some x.f0, true, false, none)
  | none, none, some _ => (none, false, true, none)
  | none, none, none => (none, false, false, none)

private theorem runTwoStream_sortedFindDiff_some {W : ℕ} (ans : Fin W)
    (xs ys : List (EMElem W)) :
    runTwoStream (sortedFindDiffStep (W := W)) (some ans) xs ys = (some ans, []) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [sortedFindDiffStep]
              exact ih yt.length (by simp at hd; omega) [] yt (by simp)
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [sortedFindDiffStep]
              exact ih xt.length (by simp at hd; omega) xt [] (by simp)
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [sortedFindDiffStep, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
              exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl

/-- Exact functional correctness of `sortedFindDiffStep`: on `f0`-sorted lists `xs`, `ys`,
outputs `[]` (so `0` disk writes) and returns `some w` iff `w` is an `f0` value in `xs` absent
from `ys` (and `none` iff every `f0` in `xs` occurs in `ys`). -/
theorem runTwoStream_sortedFindDiff_spec {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    (runTwoStream (sortedFindDiffStep (W := W)) none xs ys).2 = [] ∧
      (∀ w, (runTwoStream (sortedFindDiffStep (W := W)) none xs ys).1 = some w →
        (∃ x ∈ xs, x.f0 = w) ∧ ∀ y ∈ ys, y.f0 ≠ w) ∧
      ((runTwoStream (sortedFindDiffStep (W := W)) none xs ys).1 = none →
        ∀ x ∈ xs, ∃ y ∈ ys, y.f0 = x.f0) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [sortedFindDiffStep]
              rw [List.pairwise_cons] at hys
              have ⟨h2, hs, hn⟩ := ih yt.length (by simp at hd; omega) [] yt
                List.Pairwise.nil hys.2 (by simp)
              exact ⟨h2, fun w hw => by exfalso; obtain ⟨⟨x, hx, _⟩, _⟩ := hs w hw; simp at hx,
                fun _ x hx => by simp at hx⟩
      | cons x xt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [sortedFindDiffStep]
              rw [runTwoStream_sortedFindDiff_some]
              refine ⟨rfl, fun w hw => ?_, fun h => by simp at h⟩
              simp only [Option.some.injEq] at hw; subst hw
              exact ⟨⟨x, List.mem_cons_self, rfl⟩, fun _ hy => by simp at hy⟩
          | cons y yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]
              simp only [sortedFindDiffStep]
              by_cases hlt : x.f0.val < y.f0.val
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                rw [runTwoStream_sortedFindDiff_some]
                refine ⟨rfl, fun w hw => ?_, fun h => by simp at h⟩
                simp only [Option.some.injEq] at hw; subst hw
                refine ⟨⟨x, List.mem_cons_self, rfl⟩, fun z hz heq => ?_⟩
                rcases List.mem_cons.mp hz with rfl | hzt
                · omega
                · have := hys.1 z hzt; omega
              · by_cases heq : x.f0.val = y.f0.val
                · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                  have ⟨h2, hs, hn⟩ := ih (xt.length + yt.length) (by simp at hd ⊢; omega)
                    xt yt hxs.2 hys.2 rfl
                  refine ⟨h2, fun w hw => ?_, fun hnone z hz => ?_⟩
                  · obtain ⟨⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                    refine ⟨⟨a, List.mem_cons_of_mem x ha, rfl⟩, fun b hb hba => ?_⟩
                    rcases List.mem_cons.mp hb with rfl | hbt
                    · have := hxs.1 a ha; omega
                    · exact hnot b hbt hba
                  · rcases List.mem_cons.mp hz with rfl | hzt
                    · exact ⟨y, List.mem_cons_self, Fin.ext heq.symm⟩
                    · obtain ⟨b, hbt, hbz⟩ := hn hnone z hzt
                      exact ⟨b, List.mem_cons_of_mem y hbt, hbz⟩
                · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                  have ⟨h2, hs, hn⟩ := ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    (x :: xt) yt (List.pairwise_cons.mpr hxs) hys.2 rfl
                  refine ⟨h2, fun w hw => ?_, fun hnone z hz => ?_⟩
                  · obtain ⟨⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                    refine ⟨⟨a, ha, rfl⟩, fun b hb hba => ?_⟩
                    rcases List.mem_cons.mp hb with rfl | hbt
                    · rcases List.mem_cons.mp ha with rfl | hat
                      · omega
                      · have := hxs.1 a hat; omega
                    · exact hnot b hbt hba
                  · obtain ⟨b, hbt, hbz⟩ := hn hnone z hz
                    exact ⟨b, List.mem_cons_of_mem y hbt, hbz⟩

/-- Two-stream step computing the sorted intersection of `f0`-strictly-sorted lists `xs`, `ys`. -/
@[expose]
def sortedInterStep {W : ℕ} :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some x, some y =>
      if x.f0.val < y.f0.val then ((), true, false, none)
      else if x.f0.val = y.f0.val then ((), true, true, some x)
      else ((), false, true, none)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_sortedInter_spec {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    let out := (runTwoStream (sortedInterStep (W := W)) () xs ys).2
    out.Pairwise (fun a b => a.f0.val < b.f0.val) ∧
      ∀ e : EMElem W, e ∈ out ↔ e ∈ xs ∧ ∃ y ∈ ys, y.f0 = e.f0 := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      dsimp only
      cases xs with
      | nil =>
          have hnil : ∀ l : List (EMElem W),
              (runTwoStream (sortedInterStep (W := W)) () [] l).2 = [] := by
            intro l; induction l with
            | nil => simp [runTwoStream_nil_nil]
            | cons a tl ihl => simp [runTwoStream_nil_cons, sortedInterStep, ihl]
          rw [hnil]; simp
      | cons x xt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              have hnil : ∀ l : List (EMElem W),
                  (runTwoStream (sortedInterStep (W := W)) () l []).2 = [] := by
                intro l; induction l with
                | nil => simp [runTwoStream_nil_nil]
                | cons a tl ihl => simp [runTwoStream_cons_nil, sortedInterStep, ihl]
              rw [hnil]; simp
          | cons y yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]; simp only [sortedInterStep]
              by_cases hlt : x.f0.val < y.f0.val
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                have ⟨hpw, hmem⟩ := ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega)
                  xt (y :: yt) hxs.2 (List.pairwise_cons.mpr hys) rfl
                refine ⟨hpw, fun e => ?_⟩
                rw [hmem e]
                constructor
                · rintro ⟨het, z, hz, hez⟩; exact ⟨List.mem_cons_of_mem x het, z, hz, hez⟩
                · rintro ⟨he, z, hz, hez⟩
                  rcases List.mem_cons.mp he with rfl | het
                  · rcases List.mem_cons.mp hz with rfl | hzt
                    · omega
                    · have := hys.1 z hzt; omega
                  · exact ⟨het, z, hz, hez⟩
              · by_cases heq : x.f0.val = y.f0.val
                · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                  have ⟨hpw, hmem⟩ := ih (xt.length + yt.length) (by simp at hd ⊢; omega)
                    xt yt hxs.2 hys.2 rfl
                  refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, fun e => ?_⟩
                  · exact hxs.1 z ((hmem z).mp hz).1
                  · simp only [List.mem_cons, hmem e]
                    constructor
                    · rintro (rfl | ⟨het, z, hzt, hez⟩)
                      · exact ⟨Or.inl rfl, y, Or.inl rfl, Fin.ext heq.symm⟩
                      · exact ⟨Or.inr het, z, Or.inr hzt, hez⟩
                    · rintro ⟨rfl | het, z, rfl | hzt, hez⟩
                      · exact Or.inl rfl
                      · exact Or.inl rfl
                      · have := hxs.1 e het; omega
                      · exact Or.inr ⟨het, z, hzt, hez⟩
                · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                  have ⟨hpw, hmem⟩ := ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    (x :: xt) yt (List.pairwise_cons.mpr hxs) hys.2 rfl
                  refine ⟨hpw, fun e => ?_⟩
                  rw [hmem e]
                  constructor
                  · rintro ⟨he, z, hzt, hez⟩; exact ⟨he, z, List.mem_cons_of_mem y hzt, hez⟩
                  · rintro ⟨he, z, hz, hez⟩
                    rcases List.mem_cons.mp hz with rfl | hzt
                    · rcases List.mem_cons.mp he with rfl | het
                      · omega
                      · have := hxs.1 e het; omega
                    · exact ⟨he, z, hzt, hez⟩

/-- Two-stream step computing the deduplicated sorted union of `f0`-strictly-sorted lists `xs` and
`ys`. -/
@[expose]
def sortedUnionStep {W : ℕ} :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some x, some y =>
      if x.f0.val < y.f0.val then ((), true, false, some x)
      else if x.f0.val = y.f0.val then ((), true, true, some x)
      else ((), false, true, some y)
  | (), some x, none => ((), true, false, some x)
  | (), none, some y => ((), false, true, some y)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_sortedUnion_spec {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    let out := (runTwoStream (sortedUnionStep (W := W)) () xs ys).2
    out.Pairwise (fun a b => a.f0.val < b.f0.val) ∧
      ∀ w : Fin W, (∃ e ∈ out, e.f0 = w) ↔ (∃ x ∈ xs, x.f0 = w) ∨ (∃ y ∈ ys, y.f0 = w) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      dsimp only
      cases xs with
      | nil =>
          have hright : ∀ l : List (EMElem W),
              (runTwoStream (sortedUnionStep (W := W)) () [] l).2 = l := by
            intro l; induction l with
            | nil => simp [runTwoStream_nil_nil]
            | cons a tl ihl => simp [runTwoStream_nil_cons, sortedUnionStep, ihl]
          rw [hright]; exact ⟨hys, fun w => by simp⟩
      | cons x xt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              have hleft : ∀ l : List (EMElem W),
                  (runTwoStream (sortedUnionStep (W := W)) () l []).2 = l := by
                intro l; induction l with
                | nil => simp [runTwoStream_nil_nil]
                | cons a tl ihl => simp [runTwoStream_cons_nil, sortedUnionStep, ihl]
              rw [hleft]; exact ⟨List.pairwise_cons.mpr hxs, fun w => by simp⟩
          | cons y yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]; simp only [sortedUnionStep]
              by_cases hlt : x.f0.val < y.f0.val
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                have ⟨hpw, hmem⟩ := ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega)
                  xt (y :: yt) hxs.2 (List.pairwise_cons.mpr hys) rfl
                refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, fun w => ?_⟩
                · rcases (hmem z.f0).mp ⟨z, hz, rfl⟩ with ⟨a, ha, haz⟩ | ⟨b, hb, hbz⟩
                  · have := hxs.1 a ha; omega
                  · rcases List.mem_cons.mp hb with rfl | hbt
                    · omega
                    · have := hys.1 b hbt; omega
                · simp only [List.mem_cons, exists_eq_or_imp, hmem w, or_left_comm, or_assoc]
              · by_cases heq : x.f0.val = y.f0.val
                · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                  have ⟨hpw, hmem⟩ := ih (xt.length + yt.length) (by simp at hd ⊢; omega)
                    xt yt hxs.2 hys.2 rfl
                  refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, fun w => ?_⟩
                  · rcases (hmem z.f0).mp ⟨z, hz, rfl⟩ with ⟨a, ha, haz⟩ | ⟨b, hb, hbz⟩
                    · have := hxs.1 a ha; omega
                    · have := hys.1 b hb; omega
                  · have hxy : y.f0 = x.f0 := Fin.ext heq.symm
                    simp only [List.mem_cons, exists_eq_or_imp, hmem w, hxy, or_left_comm, or_assoc,
                      or_self_left]
                · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                  have ⟨hpw, hmem⟩ := ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    (x :: xt) yt (List.pairwise_cons.mpr hxs) hys.2 rfl
                  refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, fun w => ?_⟩
                  · rcases (hmem z.f0).mp ⟨z, hz, rfl⟩ with ⟨a, ha, haz⟩ | ⟨b, hb, hbz⟩
                    · rcases List.mem_cons.mp ha with rfl | hat
                      · omega
                      · have := hxs.1 a hat; omega
                    · have := hys.1 b hb; omega
                  · simp only [List.mem_cons, exists_eq_or_imp, hmem w, or_left_comm, or_assoc]

/-- Single-stream fold testing membership of `target` in `f0` of `xs` (`numBlocks B xs.length`
I/Os, `0` writes). -/
@[expose]
def scanMemStep {W : ℕ} (target : Fin W) : Bool → EMElem W → Bool :=
  fun acc e => acc || decide (e.f0 = target)

theorem foldl_scanMemStep {W : ℕ} (target : Fin W) (xs : List (EMElem W)) :
    xs.foldl (scanMemStep target) false = true ↔ ∃ e ∈ xs, e.f0 = target := by
  have hgen : ∀ (b : Bool) (l : List (EMElem W)),
      l.foldl (scanMemStep target) b = true ↔ b = true ∨ ∃ e ∈ l, e.f0 = target := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons a tl ih =>
        simp only [List.foldl_cons, scanMemStep, ih, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_cons, exists_eq_or_imp]
        tauto
  simpa using hgen false xs

/-- Single-stream fold finding the first element satisfying predicate `p` (`numBlocks B xs.length`
I/Os, `0` writes). -/
@[expose]
def scanFindStep {W : ℕ} (p : EMElem W → Bool) :
    Option (EMElem W) → EMElem W → Option (EMElem W)
  | some a, _ => some a
  | none, e => if p e then some e else none

theorem foldl_scanFindStep {W : ℕ} (p : EMElem W → Bool) (xs : List (EMElem W)) :
    (∀ e, xs.foldl (scanFindStep p) none = some e → e ∈ xs ∧ p e = true) ∧
      (xs.foldl (scanFindStep p) none = none → ∀ e ∈ xs, p e = false) := by
  have hsome : ∀ (a : EMElem W) (l : List (EMElem W)),
      l.foldl (scanFindStep p) (some a) = some a := by
    intro a l; induction l with
    | nil => rfl
    | cons _ tl ih => exact ih
  induction xs with
  | nil => simp
  | cons x xt ih =>
      simp only [List.foldl_cons, scanFindStep]
      by_cases hpx : p x = true
      · simp only [hpx, ↓reduceIte, hsome]
        refine ⟨fun e he => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at he; subst he
        exact ⟨List.mem_cons_self, hpx⟩
      · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun e he => ?_, fun hnone e he => ?_⟩
        · obtain ⟨hmem, hp⟩ := ih.1 e he
          exact ⟨List.mem_cons_of_mem x hmem, hp⟩
        · rcases List.mem_cons.mp he with rfl | het
          · exact hpf
          · exact ih.2 hnone e het

end Papers.arxiv_2210_13057
