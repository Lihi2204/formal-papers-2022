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

public import Papers.arxiv_2210_13057.EMCycleRankSteps

import Mathlib.Tactic.Ring

/-!
# External-Memory Cycle Ranking Contraction Step (`emContractStep`)

This module implements and verifies one deterministic external-memory contraction round
(`emContractStep`, `emContractStep_run`) for cycle ranking (`EMCycleRank.lean`):
- Given `permArray W L succ w orig` at `curBase` (`hfpf : ∀ x, succ x ≠ x`), computes an
  independent set `inI` of size `4 * |I| ≥ L` via `emIndepSet`, builds the jump table
  `(x, jumpOf x, wJumpOf x, inI (succ x))`, pushes a `StackFrame` `(hdr, spliced, retired,
  newToOld)` at `sp` using `≤ 2 + 3 * numBlocks B L` blocks, and overwrites `curBase` with the
  contracted permutation `permArray W L' (survSucc succ hind) w' orig'` (`4 * L' ≤ 3 * L`) in
  `≤ 145 * sortIO M B L` I/Os using `39 * numBlocks B L` scratch blocks at `workBase`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Helper sorting & algebraic lemmas -/

private theorem sort_leF0_finRange_mono_eq {W L' : ℕ} {ys : List (EMElem W)}
    (π : Fin L' ≃ Fin L') (key : Fin L' → ℕ) (hkey : StrictMono key)
    (g : Fin L' → EMElem W) (hf0 : ∀ i : Fin L', (g i).f0.val = key (π i))
    (hperm : ys.Perm ((List.finRange L').map g))
    (hpw : ys.Pairwise fun a b => leF0 a b = true) :
    ys = (List.finRange L').map fun j => g (π.symm j) := by
  have hperm_ref :
      ((List.finRange L').map fun j => g (π.symm j)).Perm ((List.finRange L').map g) := by
    have h1 : ((List.finRange L').map fun j => g (π.symm j)) =
        ((List.finRange L').map π.symm).map g := by rw [List.map_map]; rfl
    rw [h1]
    apply List.Perm.map g
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange L').map π.symm.injective)
      (List.nodup_finRange L')).mpr ?_
    intro i
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨π i, π.symm_apply_apply i⟩
  have hpw_ref : ((List.finRange L').map fun j => g (π.symm j)).Pairwise
      (fun a b => leF0 a b = true) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange L').imp ?_
    intro a b hab
    simp only [leF0_eq_true, hf0, Equiv.apply_symm_apply]
    exact (hkey hab).le
  refine eq_of_perm_pairwise (hperm.trans hperm_ref.symm) hpw hpw_ref ?_
  intro a ha b hb h1 h2
  have ha' := hperm.subset ha
  have hb' := hperm.subset hb
  simp only [List.mem_map, List.mem_finRange, true_and] at ha' hb'
  obtain ⟨ia, rfl⟩ := ha'
  obtain ⟨ib, rfl⟩ := hb'
  simp only [leF0_eq_true, hf0] at h1 h2
  have hk : key (π ia) = key (π ib) := by omega
  rw [π.injective (hkey.injective hk)]

private theorem survEquiv_val_strictMono {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    StrictMono (fun i : Fin (survList succ inI).length => (survEquiv succ inI i).val.val) := by
  intro i j hij
  have hpw : (survList succ inI).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange L).filter (isSurvOf succ inI)
  rw [List.pairwise_iff_getElem] at hpw
  have hlt := hpw i.val j.val i.isLt j.isLt hij
  simpa only [survEquiv_apply_val] using Fin.lt_def.mp hlt

private theorem wJump_lt_W {W L : ℕ} {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w : Fin L → ℕ} (hsumW : Finset.univ.sum w < W) (inI : Fin L → Bool) (x : Fin L) :
    wJumpOf succ w inI x < W := by
  rw [wJumpOf_eq_ite]
  split_ifs
  · have hle : w x + w (succ x) ≤ Finset.univ.sum w := by
      have hsum := Finset.sum_le_sum_of_subset (f := w)
        (Finset.subset_univ ({x, succ x} : Finset (Fin L)))
      rwa [Finset.sum_pair (hfpf x).symm] at hsum
    omega
  · have hle : w x ≤ Finset.univ.sum w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega

private theorem numBlocks_two_mul_le {B L : ℕ} (hB : 1 ≤ B) :
    numBlocks B (L + L) ≤ 2 * numBlocks B L := by
  have hle : L + L ≤ (2 * numBlocks B L) * B := by
    have h1 := le_numBlocks_mul (B := B) (N := L) hB
    have h2 : (2 * numBlocks B L) * B = numBlocks B L * B + numBlocks B L * B := by ring
    omega
  exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))

private theorem filterMap_some_map {α β : Type*} (f : α → β) (l : List α) :
    l.filterMap (fun a => some (f a)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private theorem stepBlock_map_eq {W : ℕ} (f : EMElem W → EMElem W) (xs : List (EMElem W)) :
    (stepBlock (fun () e => ((), some (f e))) () xs).2 = xs.map f := by
  induction xs with
  | nil => simp [stepBlock_nil]
  | cons a tl ih => rw [stepBlock_cons]; simp [ih]

/-! ### Contraction program (`emContractPart1`, `emContractPart2`, `emContractStep`) -/

/-- Part 1 of `emContractStep`: computes `inI` via `emIndepSet` (stored at slot 0) and builds the
jump table `jumpBuf` at slot 5 (`(x, jumpOf x, wJumpOf x, inI (succ x))`). -/
private def emContractPart1 {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W)
      (Fin W × Fin W × Fin W × Fin W × Fin W) :=
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W := crSlot B inp.1 inp.2.2.2.2 idx
  let pIndep : EMProg W M B In In :=
    EMProg.pure (fun inp : In => (inp, (inp.1, inp.2.1, sl inp 0, sl inp 10)))
    |>.comp (((emIndepSet hF8).first In).comp (EMProg.pure fun (inp, _) => inp))
  let pReq : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (inp.2.1, finOfNat W (numBlocks B inp.1.val), sl inp 1, ())))
    |>.comp (((emScanMap hF3 fun () p =>
      ((), some (mkElem W p.f1.val p.f0.val p.f2.val 0))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let pSortReq : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (sl inp 1, finOfNat W (numBlocks B inp.1.val), sl inp 9, sl inp 2)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let pYInfo : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let qL := finOfNat W (numBlocks B inp.1.val)
      (inp, (inp.2.1, qL, sl inp 0, qL, sl inp 3, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun p fl =>
      some (mkElem W p.f0.val p.f1.val p.f2.val fl.f1.val))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let pBack : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let qL := finOfNat W (numBlocks B inp.1.val)
      (inp, (sl inp 2, qL, sl inp 3, qL, sl inp 4, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun rq yi =>
      some (mkElem W rq.f1.val
        (if yi.f3.val = 1 then yi.f1.val else yi.f0.val)
        (if yi.f3.val = 1 then rq.f2.val + yi.f2.val else rq.f2.val)
        yi.f3.val))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let pSortJump : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (sl inp 4, finOfNat W (numBlocks B inp.1.val), sl inp 9, sl inp 5)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  pIndep.comp (pReq.comp (pSortReq.comp (pYInfo.comp (pBack.comp pSortJump))))

/-- Part 2 of `emContractStep`: writes stack frame `(hdr, spliced, retired, newToOld)` at `sp` and
overwrites `curBase` with the contracted `permArray` of length `L'`, returning `(L', nextSp)`. -/
private def emContractPart2 {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) (Fin W × Fin W) :=
  let hF1 : 1 ≤ M / B := by omega
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let St1 := In × Fin W
  let St2 := In × Fin W × Fin W
  let St3 := In × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W := crSlot B inp.1 inp.2.2.2.2 idx
  let pSpl : EMProg W M B In St1 :=
    EMProg.pure (fun inp : In =>
      let qL := finOfNat W (numBlocks B inp.1.val)
      (inp, (inp.2.1, qL, sl inp 5, qL, finOfNat W (inp.2.2.1.val + 2), ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun p jp =>
      if jp.f3.val = 1 then some (mkElem W p.f0.val p.f1.val p.f2.val 0)
      else none)).first In).comp
      (EMProg.pure fun (inp, (_, nSpl)) => (inp, nSpl)))
  let pRet : EMProg W M B St1 St2 :=
    EMProg.pure (fun (inp, nSpl) =>
      let qL := finOfNat W (numBlocks B inp.1.val)
      let retB := finOfNat W (inp.2.2.1.val + 2 + numBlocks B nSpl.val)
      ((inp, nSpl), (inp.2.1, qL, sl inp 5, qL, retB, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun p jp =>
      if jp.f1.val = p.f0.val then some (mkElem W p.f0.val p.f3.val 0 jp.f2.val)
      else none)).first St1).comp
      (EMProg.pure fun ((inp, nSpl), (_, nRet)) => (inp, nSpl, nRet)))
  let pO2N : EMProg W M B St2 St3 :=
    EMProg.pure (fun (inp, nSpl, nRet) =>
      let qL := finOfNat W (numBlocks B inp.1.val)
      ((inp, nSpl, nRet), (sl inp 0, qL, sl inp 5, qL, sl inp 6, ⟨0, NeZero.pos W⟩)))
    |>.comp (((emTwoStream hF4 (crOldToNewStep (W := W))).first St2).comp
      (EMProg.pure fun ((inp, nSpl, nRet), (l'F, _)) => (inp, nSpl, nRet, l'F)))
  let pN2O : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, nSpl, nRet, _) := st
      let n2oB := finOfNat W (inp.2.2.1.val + 2 + numBlocks B nSpl.val + numBlocks B nRet.val)
      (st, (sl inp 6, finOfNat W (numBlocks B inp.1.val), n2oB, ())))
    |>.comp (((emScanMap hF3 (crNewToOldStep (W := W))).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pCJ : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, _, _, _) := st
      let qL := finOfNat W (numBlocks B inp.1.val)
      (st, (inp.2.1, qL, sl inp 5, qL, sl inp 7, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun p jp =>
      some (mkElem W p.f0.val jp.f1.val jp.f2.val p.f3.val))).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pReq2 : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, _, _, _) := st
      let qL := finOfNat W (numBlocks B inp.1.val)
      (st, (sl inp 7, qL, sl inp 6, qL, sl inp 8, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun cj o2n =>
      if o2n.f2.val = 1 then some (mkElem W cj.f1.val o2n.f1.val cj.f2.val cj.f3.val)
      else none)).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pSortReq2 : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, _, _, l'F) := st
      (st, (sl inp 8, finOfNat W (numBlocks B l'F.val), sl inp 9, sl inp 2)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pJoin2 : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, _, _, l'F) := st
      let qL := finOfNat W (numBlocks B inp.1.val)
      let qL' := finOfNat W (numBlocks B l'F.val)
      (st, (sl inp 6, qL, sl inp 2, qL', sl inp 7, ())))
    |>.comp (((emTwoStream hF4 (crJoinStep fun o r =>
      mkElem W r.f1.val o.f1.val r.f2.val r.f3.val)).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pSortCur : EMProg W M B St3 St3 :=
    EMProg.pure (fun st : St3 =>
      let (inp, _, _, l'F) := st
      (st, (sl inp 7, finOfNat W (numBlocks B l'F.val), sl inp 9, inp.2.1)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first St3).comp
      (EMProg.pure fun (st, _) => st))
  let pHdr : EMProg W M B St3 (Fin W × Fin W) :=
    EMProg.pure (fun st : St3 =>
      let (inp, nSpl, nRet, l'F) := st
      let nextSp := finOfNat W
        (inp.2.2.1.val + 2 + numBlocks B nSpl.val + numBlocks B nRet.val + numBlocks B l'F.val)
      ((l'F, nextSp), (inp.2.2.1, inp.2.2.2.1, inp.1, l'F, nSpl, nRet)))
    |>.comp (((emWriteFrameHdr hF1).first (Fin W × Fin W)).comp
      (EMProg.pure fun (res, ()) => res))
  pSpl.comp (pRet.comp (pO2N.comp (pN2O.comp
    (pCJ.comp (pReq2.comp (pSortReq2.comp (pJoin2.comp (pSortCur.comp pHdr))))))))

/-- One contraction round: input `(L, curBase, sp, prevSp, workBase)`, returns `(L', nextSp)`. -/
def emContractStep {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) (Fin W × Fin W) :=
  (emContractPart1 hF8).comp (emContractPart2 hF8)

/-! ### Operational verification (`emContractStep_run`) -/

private theorem emContractPart1_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hW3 : 3 ≤ W) {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W)
    {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hsumW : Finset.univ.sum w < W)
    {curBase sp prevSp workBase : Fin W}
    (hcurW : curBase.val + numBlocks B L < W)
    (hworkW : workBase.val + 39 * numBlocks B L < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L ≤ curBase.val ∨
      curBase.val + numBlocks B L ≤ workBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B curBase.val (permArray W L succ w orig)) :
    let inp := (⟨L, hLW⟩, curBase, sp, prevSp, workBase)
    ∃ (inI : Fin L → Bool) (cfg₁ : EMConfig W (M / B)) (io₁ : ℕ),
      (emContractPart1 (W := W) (M := M) (B := B) hF8).Run inp cfg inp cfg₁ io₁ ∧
      io₁ ≤ 102 * sortIO M B L ∧
      (∀ x : Fin L, inI x = true → inI (succ x) = false) ∧
      L ≤ 4 * ((List.finRange L).filter inI).length ∧
      DiskSlice cfg₁.disk B curBase.val (permArray W L succ w orig) ∧
      DiskSlice cfg₁.disk B workBase.val (indepFlagArray W L inI) ∧
      DiskSlice cfg₁.disk B (workBase.val + 5 * numBlocks B L)
        ((List.finRange L).map fun x =>
          mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
            (if inI (succ x) then 1 else 0)) ∧
      (∀ a, a < workBase.val ∨ workBase.val + 39 * numBlocks B L ≤ a →
        cfg₁.disk a = cfg.disk a) := by
  dsimp only
  let Q := numBlocks B L
  have hQW : Q < W := by have := numBlocks_le_self (B := B) (N := L) hB; omega
  have hQ_le_sort : Q ≤ sortIO M B L :=
    (numBlocks_le_scanIO B L).trans
      (by exact scanIO_le_sortIO _ _ _)
  have hnb2 : numBlocks B (L + L) ≤ 2 * Q := numBlocks_two_mul_le hB
  let lF : Fin W := ⟨L, hLW⟩
  let qF : Fin W := ⟨Q, hQW⟩
  let inp : Fin W × Fin W × Fin W × Fin W × Fin W := (lF, curBase, sp, prevSp, workBase)
  let slF (idx : ℕ) (hidx : idx ≤ 10) : Fin W :=
    ⟨workBase.val + idx * Q, by
      have hmul : idx * Q ≤ 39 * Q := Nat.mul_le_mul_right Q (by omega)
      omega⟩
  have hfn_sl : ∀ idx (hidx : idx ≤ 10), crSlot B lF workBase idx = slF idx hidx := fun idx hidx =>
    Fin.ext (finOfNat_val (by
      have hmul : idx * Q ≤ 39 * Q := Nat.mul_le_mul_right Q (by omega)
      change workBase.val + idx * Q < W; omega))
  have hfn_qL : finOfNat W Q = qF := Fin.ext (finOfNat_val hQW)
  have hw_ltW : ∀ x : Fin L, w x < W := fun x =>
    lt_of_le_of_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      hsumW
  have hdisj_slot_cur : ∀ idx (hidx : idx ≤ 10),
      (slF idx hidx).val + 2 * Q ≤ curBase.val ∨ curBase.val + Q ≤ (slF idx hidx).val :=
    fun idx hidx => by
      have hmul : idx * Q + 2 * Q ≤ 39 * Q := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases hdisj_wc with h | h <;> [left; right] <;> omega
  -- Step 1: emIndepSet (curBase -> s0, scratch s10)
  obtain ⟨inI, cfg₁, ioI, hindep_run, hioI, hind, hcard, hflag₁, hpres₁⟩ :=
    emIndepSet_run hB hF8 hW3 hLW h2LW hfpf hcurW
      (outBase := slF 0 (by omega)) (scrBase := slF 10 (by omega))
      (by dsimp only [slF]; omega)
      (by dsimp only [slF]; rcases hdisj_wc with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [slF]; omega))
      hwf hperm
  have hwf₁ : cfg₁.WellFormed B := hindep_run.wellFormed hwf
  have hperm₁ : DiskSlice cfg₁.disk B curBase.val (permArray W L succ w orig) :=
    hperm.frame_unchanged fun t ht => hpres₁ _
      (by
        rw [permArray_length] at ht
        dsimp only [slF]; rcases hdisj_wc with h | h <;> [right; left] <;> omega)
      (by
        rw [permArray_length] at ht
        dsimp only [slF]; rcases hdisj_wc with h | h <;> [right; left] <;> omega)
  -- Step 2: emScanMap reqBuf (curBase -> s1)
  let reqFn : Unit → EMElem W → Unit × Option (EMElem W) :=
    fun () p => ((), some (mkElem W p.f1.val p.f0.val p.f2.val 0))
  obtain ⟨cfg₂, hmap₂, hds₂, hpres₂⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) reqFn (inBase := curBase) (outBase := slF 1 (by omega))
      (xs := permArray W L succ w orig) (by rw [permArray_length]; exact hLW)
      (by
        rw [permArray_length]
        rcases hdisj_slot_cur 1 (by omega) with h | h <;> [left; right] <;> omega)
      () cfg₁ hwf₁ hperm₁
  have hwf₂ : cfg₂.WellFormed B := hmap₂.wellFormed hwf₁
  let reqBuf : List (EMElem W) :=
    (List.finRange L).map fun x => mkElem W (succ x).val x.val (w x) 0
  have hreq_eq : (stepBlock reqFn () (permArray W L succ w orig)).2 = reqBuf := by
    rw [stepBlock_map_eq, permArray_eq_map, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_def, mkElem_eq_mk,
      finOfNat_val (by omega : x.val < W),
      finOfNat_val (by omega : (succ x).val < W), finOfNat_val (hw_ltW x)]
  have hreq_len : reqBuf.length = L := by simp [reqBuf]
  rw [hreq_eq] at hds₂ hpres₂
  -- Step 3: emSort reqBuf (s1 -> s2, scratch s9)
  obtain ⟨reqSorted, cfg₃, ioS1, hsort₃, hioS1, hreqS_perm, hreqS_pw, hds₃, hpres₃⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 1 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := slF 2 (by omega))
      (xs := reqBuf) (by rw [hreq_len]; exact hLW)
      (Or.inr (by rw [hreq_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hreq_len]; dsimp only [slF]; omega))
      (Or.inl (by rw [hreq_len]; dsimp only [slF]; omega))
      hwf₂ hds₂
  have hwf₃ : cfg₃.WellFormed B := hsort₃.wellFormed hwf₂
  have hreqS_eq : reqSorted = (List.finRange L).map fun y =>
      mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0 := by
    have h := sort_leF0_finRange_eq succ (fun x => mkElem W (succ x).val x.val (w x) 0)
      (fun x => finOfNat_val (by omega)) hreqS_perm hreqS_pw
    simpa only [Equiv.apply_symm_apply] using h
  have hreqS_len : reqSorted.length = L := by rw [hreqS_eq]; simp
  rw [hreqS_eq] at hds₃
  -- Step 4: emTwoStream yInfo ((curBase, s0) -> s3)
  have hperm₃ : DiskSlice cfg₃.disk B curBase.val (permArray W L succ w orig) := by
    refine hperm₁.frame_unchanged fun t ht => ?_
    rw [permArray_length] at ht
    rw [hpres₃ _ (by rw [hreq_len]; rcases hdisj_slot_cur 2 (by omega) with h | h <;> omega)
        (by rw [hreq_len]; rcases hdisj_slot_cur 9 (by omega) with h | h <;> omega),
      hpres₂ _ (by rw [hreq_len]; rcases hdisj_slot_cur 1 (by omega) with h | h <;> omega)]
  have hflag₃ : DiskSlice cfg₃.disk B (slF 0 (by omega)).val (indepFlagArray W L inI) := by
    refine hflag₁.frame_unchanged fun t ht => ?_
    rw [indepFlagArray_length] at ht
    rw [hpres₃ _ (by rw [hreq_len]; dsimp only [slF] at ht ⊢; omega)
        (by rw [hreq_len]; dsimp only [slF] at ht ⊢; omega),
      hpres₂ _ (by rw [hreq_len]; dsimp only [slF] at ht ⊢; omega)]
  let yInfoFn : EMElem W → EMElem W → Option (EMElem W) :=
    fun p fl => some (mkElem W p.f0.val p.f1.val p.f2.val fl.f1.val)
  obtain ⟨cfg₄, hts₄, hds₄, hpres₄⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep yInfoFn)
      (baseL := curBase) (baseR := slF 0 (by omega)) (outBase := slF 3 (by omega))
      (xs := permArray W L succ w orig) (ys := indepFlagArray W L inI)
      (by rw [permArray_length, indepFlagArray_length]; omega)
      (by
        rw [permArray_length, indepFlagArray_length]
        rcases hdisj_slot_cur 3 (by omega) with h | h <;> [left; right] <;> omega)
      (Or.inr (by rw [indepFlagArray_length]; dsimp only [slF]; omega))
      () cfg₃ hwf₃ hperm₃ hflag₃
  have hwf₄ : cfg₄.WellFormed B := hts₄.wellFormed hwf₃
  let yInfo : List (EMElem W) := (List.finRange L).map fun y =>
    mkElem W y.val (succ y).val (w y) (if inI y then 1 else 0)
  have hyInfo_eq : (runTwoStream (crZipStep yInfoFn) ()
      (permArray W L succ w orig) (indepFlagArray W L inI)).2 = yInfo := by
    rw [runTwoStream_crZip _ _ _ (by simp [permArray_length, indepFlagArray_length])]
    simp only [permArray_eq_map, indepFlagArray_eq_map, List.zipWith_map_left,
      List.zipWith_map_right,
      List.zipWith_self, List.filterMap_map, Function.comp_def, id_eq, yInfoFn]
    rw [filterMap_some_map]
    simp only [yInfo]; apply List.map_congr_left
    intro y _
    simp only [mkElem_eq_mk, finOfNat_val (by omega : y.val < W),
      finOfNat_val (by omega : (succ y).val < W), finOfNat_val (hw_ltW y),
      finOfNat_val (by split_ifs <;> omega : (if inI y = true then 1 else 0) < W)]
  have hyInfo_len : yInfo.length = L := by simp [yInfo]
  rw [hyInfo_eq] at hds₄ hpres₄
  -- Step 5: emTwoStream backBuf ((s2, s3) -> s4)
  have hreqS₄ : DiskSlice cfg₄.disk B (slF 2 (by omega)).val
      ((List.finRange L).map fun y => mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0) :=
    hds₃.frame_unchanged fun t ht =>
      hpres₄ _ (Or.inl (by simp only [List.length_map, List.length_finRange] at ht
                           dsimp only [slF] at ht ⊢; omega))
  let backFn : EMElem W → EMElem W → Option (EMElem W) := fun rq yi =>
    some (mkElem W rq.f1.val
      (if yi.f3.val = 1 then yi.f1.val else yi.f0.val)
      (if yi.f3.val = 1 then rq.f2.val + yi.f2.val else rq.f2.val)
      yi.f3.val)
  obtain ⟨cfg₅, hts₅, hds₅, hpres₅⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep backFn)
      (baseL := slF 2 (by omega)) (baseR := slF 3 (by omega)) (outBase := slF 4 (by omega))
      (xs := (List.finRange L).map fun y => mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0)
      (ys := yInfo)
      (by simp [hyInfo_len]; omega)
      (Or.inr (by simp only [List.length_map, List.length_finRange]; dsimp only [slF]; omega))
      (Or.inr (by rw [hyInfo_len]; dsimp only [slF]; omega))
      () cfg₄ hwf₄ hreqS₄ hds₄
  have hwf₅ : cfg₅.WellFormed B := hts₅.wellFormed hwf₄
  let backBuf : List (EMElem W) := (List.finRange L).map fun y =>
    mkElem W (succ.symm y).val (jumpOf succ inI (succ.symm y)).val
      (wJumpOf succ w inI (succ.symm y)) (if inI y then 1 else 0)
  have hback_eq : (runTwoStream (crZipStep backFn) ()
      ((List.finRange L).map fun y => mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0)
      yInfo).2 = backBuf := by
    rw [runTwoStream_crZip _ _ _ (by simp [hyInfo_len])]
    simp only [yInfo, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self,
      List.filterMap_map, Function.comp_def, id_eq, backFn]
    rw [filterMap_some_map]
    simp only [backBuf]; apply List.map_congr_left
    intro y _
    have hrq1 : (mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0).f1.val = (succ.symm y).val :=
      finOfNat_val (by omega)
    have hrq2 : (mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0).f2.val = w (succ.symm y) :=
      finOfNat_val (hw_ltW _)
    have hyi0 : (mkElem W y.val (succ y).val (w y) (if inI y then 1 else 0)).f0.val = y.val :=
      finOfNat_val (by omega)
    have hyi1 : (mkElem W y.val (succ y).val (w y) (if inI y then 1 else 0)).f1.val =
        (succ y).val := finOfNat_val (by omega)
    have hyi2 : (mkElem W y.val (succ y).val (w y) (if inI y then 1 else 0)).f2.val = w y :=
      finOfNat_val (hw_ltW y)
    have hyi3 : (mkElem W y.val (succ y).val (w y) (if inI y then 1 else 0)).f3.val =
        if inI y then 1 else 0 := finOfNat_val (by split_ifs <;> omega)
    rw [hrq1, hrq2, hyi0, hyi1, hyi2, hyi3]
    cases hy : inI y <;> simp [jumpOf_eq_ite, wJumpOf_eq_ite, hy]
  have hback_len : backBuf.length = L := by simp [backBuf]
  rw [hback_eq] at hds₅ hpres₅
  -- Step 6: emSort backBuf (s4 -> s5, scratch s9)
  obtain ⟨jumpBuf, cfg₆, ioS2, hsort₆, hioS2, hjp_perm, hjp_pw, hds₆, hpres₆⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 4 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := slF 5 (by omega))
      (xs := backBuf) (by rw [hback_len]; exact hLW)
      (Or.inr (by rw [hback_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hback_len]; dsimp only [slF]; omega))
      (Or.inl (by rw [hback_len]; dsimp only [slF]; omega))
      hwf₅ hds₅
  have hjp_eq : jumpBuf = (List.finRange L).map fun x =>
      mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
        (if inI (succ x) then 1 else 0) := by
    have h := sort_leF0_finRange_eq succ.symm
      (fun y => mkElem W (succ.symm y).val (jumpOf succ inI (succ.symm y)).val
        (wJumpOf succ w inI (succ.symm y)) (if inI y then 1 else 0))
      (fun y => finOfNat_val (by omega)) hjp_perm hjp_pw
    simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using h
  rw [hjp_eq] at hds₆
  -- Frame preservation for curBase, s0, and outside workBase
  have ha_sl : ∀ a, a < workBase.val ∨ workBase.val + 39 * Q ≤ a →
      ∀ idx (hidx : idx ≤ 10), a < (slF idx hidx).val ∨ (slF idx hidx).val + Q ≤ a :=
    fun a ha idx hidx => by
      have hmul : idx * Q + Q ≤ 39 * Q := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases ha with h | h <;> [left; right] <;> omega
  have hpres_all : ∀ a, a < workBase.val ∨ workBase.val + 39 * Q ≤ a →
      cfg₆.disk a = cfg.disk a := fun a ha => by
    rw [hpres₆ a (by rw [hback_len]; exact ha_sl a ha 5 (by omega))
        (by rw [hback_len]; exact ha_sl a ha 9 (by omega)),
      hpres₅ a (by rw [hback_len]; exact ha_sl a ha 4 (by omega)),
      hpres₄ a (by rw [hyInfo_len]; exact ha_sl a ha 3 (by omega)),
      hpres₃ a (by rw [hreq_len]; exact ha_sl a ha 2 (by omega))
        (by rw [hreq_len]; exact ha_sl a ha 9 (by omega)),
      hpres₂ a (by rw [hreq_len]; exact ha_sl a ha 1 (by omega)),
      hpres₁ a (ha_sl a ha 0 (by omega)) (by dsimp only [slF]; rcases ha with h | h <;> omega)]
  have hperm₆ : DiskSlice cfg₆.disk B curBase.val (permArray W L succ w orig) :=
    hperm.frame_unchanged fun t ht => hpres_all _ (by
      rw [permArray_length] at ht; rcases hdisj_wc with h | h <;> [right; left] <;> omega)
  have hflag₆ : DiskSlice cfg₆.disk B workBase.val (indepFlagArray W L inI) := by
    have hfl : DiskSlice cfg₆.disk B (slF 0 (by omega)).val (indepFlagArray W L inI) := by
      refine hflag₃.frame_unchanged fun t ht => ?_
      rw [indepFlagArray_length] at ht
      rw [hpres₆ _ (by rw [hback_len]; dsimp only [slF] at ht ⊢; omega)
          (by rw [hback_len]; dsimp only [slF] at ht ⊢; omega),
        hpres₅ _ (by rw [hback_len]; dsimp only [slF] at ht ⊢; omega),
        hpres₄ _ (by rw [hyInfo_len]; dsimp only [slF] at ht ⊢; omega)]
    simpa [slF] using hfl
  rw [hreq_len] at hioS1
  rw [hback_len] at hioS2
  -- Assemble EMProg.Run for emContractPart1
  have hmap₂' : (emScanMap (by omega : 3 ≤ M / B) reqFn).Run (curBase, qF, slF 1 (by omega), ())
      cfg₁ ((), ⟨L, hLW⟩) cfg₂ (Q + Q) := by
    have hl : (stepBlock reqFn () (permArray W L succ w orig)).2.length = L := by
      rw [hreq_eq, hreq_len]
    simpa only [permArray_length, hl, qF, Q] using hmap₂
  have hsort₃' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
      (slF 1 (by omega), qF, slF 9 (by omega), slF 2 (by omega)) cfg₂ () cfg₃ ioS1 := by
    simpa only [hreq_len, qF, Q] using hsort₃
  have hts₄' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep yInfoFn)).Run
      (curBase, qF, slF 0 (by omega), qF, slF 3 (by omega), ()) cfg₃ ((), ⟨L, hLW⟩) cfg₄
      (Q + Q + Q) := by
    have hl : (runTwoStream (crZipStep yInfoFn) ()
        (permArray W L succ w orig) (indepFlagArray W L inI)).2.length = L := by
      rw [hyInfo_eq, hyInfo_len]
    simpa only [permArray_length, indepFlagArray_length, hl, qF, Q] using hts₄
  have hts₅' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep backFn)).Run
      (slF 2 (by omega), qF, slF 3 (by omega), qF, slF 4 (by omega), ()) cfg₄ ((), ⟨L, hLW⟩) cfg₅
      (Q + Q + Q) := by
    have hl : (runTwoStream (crZipStep backFn) ()
        ((List.finRange L).map fun y => mkElem W y.val (succ.symm y).val (w (succ.symm y)) 0)
        yInfo).2.length = L := by rw [hback_eq, hback_len]
    simpa only [List.length_map, List.length_finRange, hyInfo_len, hl, qF, Q] using hts₅
  have hsort₆' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
      (slF 4 (by omega), qF, slF 9 (by omega), slF 5 (by omega)) cfg₅ () cfg₆ ioS2 := by
    simpa only [hback_len, qF, Q] using hsort₆
  refine ⟨inI, cfg₆, ioI + ((Q + Q) + (ioS1 + ((Q + Q + Q) + ((Q + Q + Q) + ioS2)))),
    ?_, by omega, hind, hcard, hperm₆, hflag₆, hds₆, hpres_all⟩
  dsimp only [emContractPart1]
  refine EMProg.run_comp (c := inp) (cfg₁ := cfg₁) hwf ?_ ?_
  · rw [← Nat.zero_add ioI]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    dsimp only [inp]; rw [hfn_sl 0 (by omega), hfn_sl 10 (by omega), ← Nat.add_zero ioI]
    exact EMProg.run_comp hwf (EMProg.run_first _ hindep_run) (EMProg.run_pure _ _ cfg₁)
  · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₂) hwf₁ ?_ ?_
    · rw [← Nat.zero_add (Q + Q)]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      dsimp only [inp]; rw [hfn_qL, hfn_sl 1 (by omega), ← Nat.add_zero (Q + Q)]
      exact EMProg.run_comp hwf₁ (EMProg.run_first _ hmap₂') (EMProg.run_pure _ _ cfg₂)
    · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₃) hwf₂ ?_ ?_
      · rw [← Nat.zero_add ioS1]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        dsimp only [inp]
        rw [hfn_sl 1 (by omega), hfn_sl 9 (by omega), hfn_sl 2 (by omega), hfn_qL,
          ← Nat.add_zero ioS1]
        exact EMProg.run_comp hwf₂ (EMProg.run_first _ hsort₃') (EMProg.run_pure _ _ cfg₃)
      · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₄) hwf₃ ?_ ?_
        · rw [← Nat.zero_add (Q + Q + Q)]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          dsimp only [inp]
          rw [hfn_qL, hfn_sl 0 (by omega), hfn_sl 3 (by omega), ← Nat.add_zero (Q + Q + Q)]
          exact EMProg.run_comp hwf₃ (EMProg.run_first _ hts₄') (EMProg.run_pure _ _ cfg₄)
        · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₅) hwf₄ ?_ ?_
          · rw [← Nat.zero_add (Q + Q + Q)]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            dsimp only [inp]
            rw [hfn_qL, hfn_sl 2 (by omega), hfn_sl 3 (by omega), hfn_sl 4 (by omega),
              ← Nat.add_zero (Q + Q + Q)]
            exact EMProg.run_comp hwf₄ (EMProg.run_first _ hts₅') (EMProg.run_pure _ _ cfg₅)
          · rw [← Nat.zero_add ioS2]
            refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
            dsimp only [inp]
            rw [hfn_sl 4 (by omega), hfn_sl 9 (by omega), hfn_sl 5 (by omega), hfn_qL,
              ← Nat.add_zero ioS2]
            exact EMProg.run_comp hwf₅ (EMProg.run_first _ hsort₆') (EMProg.run_pure _ _ cfg₆)

private theorem emContractPart2_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hW2 : 2 ≤ W) {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W)
    {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hsumW : Finset.univ.sum w < W) (horigW : ∀ x, orig x < W)
    {inI : Fin L → Bool} (hind : ∀ x : Fin L, inI x = true → inI (succ x) = false)
    {curBase sp prevSp workBase : Fin W}
    (hworkW : workBase.val + 39 * numBlocks B L < W)
    (hspW : sp.val + 2 + 3 * numBlocks B L < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L ≤ curBase.val ∨
      curBase.val + numBlocks B L ≤ workBase.val)
    (hdisj_ws : workBase.val + 39 * numBlocks B L ≤ sp.val ∨
      sp.val + 2 + 3 * numBlocks B L ≤ workBase.val)
    (hdisj_cs : curBase.val + numBlocks B L ≤ sp.val ∨
      sp.val + 2 + 3 * numBlocks B L ≤ curBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B curBase.val (permArray W L succ w orig))
    (hflag : DiskSlice cfg.disk B workBase.val (indepFlagArray W L inI))
    (hjump : DiskSlice cfg.disk B (workBase.val + 5 * numBlocks B L)
      ((List.finRange L).map fun x =>
        mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
          (if inI (succ x) then 1 else 0))) :
    let inp := (⟨L, hLW⟩, curBase, sp, prevSp, workBase)
    let L' := (survList succ inI).length
    let nSpl := ((List.finRange L).filter fun x => inI (succ x)).length
    let nRet := ((List.finRange L).filter (isRetOf succ inI)).length
    let nextSp : Fin W := ⟨sp.val + 2 + numBlocks B nSpl + numBlocks B nRet + numBlocks B L',
      by
        have h1 : nSpl ≤ L := by
          simpa [nSpl] using List.length_filter_le (fun x => inI (succ x)) (List.finRange L)
        have h2 : nRet ≤ L := by
          simpa [nRet] using List.length_filter_le (isRetOf succ inI) (List.finRange L)
        have h3 : L' ≤ L := by
          exact survList_length_le succ inI
        have := numBlocks_mono (B := B) h1
        have := numBlocks_mono (B := B) h2
        have := numBlocks_mono (B := B) h3
        omega⟩
    ∃ (cfg' : EMConfig W (M / B)) (io₂ : ℕ),
      (emContractPart2 (W := W) (M := M) (B := B) hF8).Run inp cfg
        (⟨L', by
          have : L' ≤ L := by
            exact survList_length_le succ inI
          omega⟩, nextSp) cfg' io₂ ∧
      io₂ ≤ 42 * sortIO M B L ∧
      StackFrame W B L succ w orig inI prevSp sp cfg'.disk ∧
      DiskSlice cfg'.disk B curBase.val
        (permArray W L' (survSucc succ hind)
          (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
          (fun i => orig (survEquiv succ inI i).val)) ∧
      (∀ a,
        (a < curBase.val ∨ curBase.val + numBlocks B L ≤ a) →
        (a < workBase.val ∨ workBase.val + 39 * numBlocks B L ≤ a) →
        (a < sp.val ∨ nextSp.val ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  let Q := numBlocks B L
  let L' := (survList succ inI).length
  let splIdx := (List.finRange L).filter fun x => inI (succ x)
  let retIdx := (List.finRange L).filter (isRetOf succ inI)
  let nSpl := splIdx.length
  let nRet := retIdx.length
  have hL'_le : L' ≤ L := by
    exact survList_length_le succ inI
  have hnSpl_le : nSpl ≤ L := by
    simpa [nSpl, splIdx] using List.length_filter_le _ (List.finRange L)
  have hnRet_le : nRet ≤ L := by
    simpa [nRet, retIdx] using List.length_filter_le _ (List.finRange L)
  have hqL'_le : numBlocks B L' ≤ Q := numBlocks_mono hL'_le
  have hqSpl_le : numBlocks B nSpl ≤ Q := numBlocks_mono hnSpl_le
  have hqRet_le : numBlocks B nRet ≤ Q := numBlocks_mono hnRet_le
  have hQW : Q < W := by have := numBlocks_le_self (B := B) (N := L) hB; omega
  have hQ_le_sort : Q ≤ sortIO M B L :=
    (numBlocks_le_scanIO B L).trans
      (by exact scanIO_le_sortIO _ _ _)
  have h1_le_sort : 1 ≤ sortIO M B L := one_le_sortIO M B L
  have hnb2 : numBlocks B (L + L) ≤ 2 * Q := numBlocks_two_mul_le hB
  have hw_ltW : ∀ x : Fin L, w x < W := fun x =>
    lt_of_le_of_lt (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      hsumW
  have hwj_ltW : ∀ x : Fin L, wJumpOf succ w inI x < W := wJump_lt_W hfpf hsumW inI
  let lF : Fin W := ⟨L, hLW⟩
  let qF : Fin W := ⟨Q, hQW⟩
  let nSplF : Fin W := ⟨nSpl, by omega⟩
  let nRetF : Fin W := ⟨nRet, by omega⟩
  let l'F : Fin W := ⟨L', by omega⟩
  let qL'F : Fin W := ⟨numBlocks B L', by omega⟩
  let inp : Fin W × Fin W × Fin W × Fin W × Fin W := (lF, curBase, sp, prevSp, workBase)
  let splB : Fin W := ⟨sp.val + 2, by omega⟩
  let retB : Fin W := ⟨sp.val + 2 + numBlocks B nSpl, by omega⟩
  let n2oB : Fin W := ⟨sp.val + 2 + numBlocks B nSpl + numBlocks B nRet, by omega⟩
  let nextSp : Fin W :=
    ⟨sp.val + 2 + numBlocks B nSpl + numBlocks B nRet + numBlocks B L', by omega⟩
  let slF (idx : ℕ) (hidx : idx ≤ 10) : Fin W :=
    ⟨workBase.val + idx * Q, by
      have hmul : idx * Q ≤ 39 * Q := Nat.mul_le_mul_right Q (by omega)
      omega⟩
  have hfn_sl : ∀ idx (hidx : idx ≤ 10), crSlot B lF workBase idx = slF idx hidx := fun idx hidx =>
    Fin.ext (finOfNat_val (by
      have hmul : idx * Q ≤ 39 * Q := Nat.mul_le_mul_right Q (by omega)
      change workBase.val + idx * Q < W; omega))
  have hfn_qL : finOfNat W Q = qF := Fin.ext (finOfNat_val hQW)
  have hfn_qL' : finOfNat W (numBlocks B L') = qL'F := Fin.ext (finOfNat_val (by omega))
  have hfn_splB : finOfNat W (sp.val + 2) = splB := Fin.ext (finOfNat_val (by omega))
  have hfn_retB : finOfNat W (sp.val + 2 + numBlocks B nSpl) = retB :=
    Fin.ext (finOfNat_val (by omega))
  have hfn_n2oB : finOfNat W (sp.val + 2 + numBlocks B nSpl + numBlocks B nRet) = n2oB :=
    Fin.ext (finOfNat_val (by omega))
  have hfn_nextSp :
      finOfNat W (sp.val + 2 + numBlocks B nSpl + numBlocks B nRet + numBlocks B L') = nextSp :=
    Fin.ext (finOfNat_val (by omega))
  have hdisj_slot_cur : ∀ idx (hidx : idx ≤ 10),
      (slF idx hidx).val + 2 * Q ≤ curBase.val ∨ curBase.val + Q ≤ (slF idx hidx).val :=
    fun idx hidx => by
      have hmul : idx * Q + 2 * Q ≤ 39 * Q := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases hdisj_wc with h | h <;> [left; right] <;> omega
  have hdisj_slot_sp : ∀ idx (hidx : idx ≤ 10),
      (slF idx hidx).val + Q ≤ sp.val ∨ sp.val + 2 + 3 * Q ≤ (slF idx hidx).val :=
    fun idx hidx => by
      have hmul : idx * Q + Q ≤ 39 * Q := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases hdisj_ws with h | h <;> [left; right] <;> omega
  let jumpL : List (EMElem W) := (List.finRange L).map fun x =>
    mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x) (if inI (succ x) then 1 else 0)
  have hjump_len : jumpL.length = L := by simp [jumpL]
  -- Step 7: spliced ((curBase, s5) -> splB)
  let splFn : EMElem W → EMElem W → Option (EMElem W) := fun p jp =>
    if jp.f3.val = 1 then some (mkElem W p.f0.val p.f1.val p.f2.val 0) else none
  obtain ⟨cfg₁, hts₁, hds₁, hpres₁⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep splFn)
      (baseL := curBase) (baseR := slF 5 (by omega)) (outBase := splB)
      (xs := permArray W L succ w orig) (ys := jumpL)
      (by rw [permArray_length, hjump_len]; omega)
      (by
        rw [permArray_length, hjump_len]; dsimp only [splB]
        rcases hdisj_cs with h | h <;> [right; left] <;> omega)
      (by
        rw [permArray_length, hjump_len]; dsimp only [splB]
        rcases hdisj_slot_sp 5 (by omega) with h | h <;> [right; left] <;> omega)
      () cfg hwf hperm hjump
  have hwf₁ : cfg₁.WellFormed B := hts₁.wellFormed hwf
  let splOut : List (EMElem W) := splIdx.map fun x => mkElem W x.val (succ x).val (w x) 0
  have hspl_eq : (runTwoStream (crZipStep splFn) () (permArray W L succ w orig) jumpL).2 =
      splOut := by
    rw [runTwoStream_crZip _ _ _ (by simp [permArray_length, hjump_len])]
    simp only [permArray_eq_map, jumpL, List.zipWith_map_left, List.zipWith_map_right,
      List.zipWith_self,
      List.filterMap_map, Function.comp_def, id_eq, splOut, splIdx]
    have hgen : ∀ l : List (Fin L),
        (l.filterMap fun x =>
          splFn (mkElem W x.val (succ x).val (w x) (orig x))
            (mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
              (if inI (succ x) then 1 else 0))) =
        (l.filter fun x => inI (succ x)).map fun x => mkElem W x.val (succ x).val (w x) 0 := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          have hf0 : (mkElem W a.val (succ a).val (w a) (orig a)).f0.val = a.val :=
            finOfNat_val (by omega)
          have hf1 : (mkElem W a.val (succ a).val (w a) (orig a)).f1.val = (succ a).val :=
            finOfNat_val (by omega)
          have hf2 : (mkElem W a.val (succ a).val (w a) (orig a)).f2.val = w a :=
            finOfNat_val (hw_ltW a)
          have hj3 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
              (if inI (succ a) then 1 else 0)).f3.val = if inI (succ a) then 1 else 0 :=
            finOfNat_val (by split_ifs <;> omega)
          have hhead : splFn (mkElem W a.val (succ a).val (w a) (orig a))
              (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                (if inI (succ a) then 1 else 0)) =
              if inI (succ a) then some (mkElem W a.val (succ a).val (w a) 0) else none := by
            dsimp only [splFn]; rw [hf0, hf1, hf2, hj3]
            cases inI (succ a) <;> simp
          rw [hhead]
          cases hs : inI (succ a) <;> simp [ih]
    exact hgen (List.finRange L)
  have hspl_len : splOut.length = nSpl := by simp [splOut, nSpl]
  rw [hspl_eq] at hds₁ hpres₁
  -- Step 8: retired ((curBase, s5) -> retB)
  have hperm₁ : DiskSlice cfg₁.disk B curBase.val (permArray W L succ w orig) :=
    hperm.frame_unchanged fun t ht => hpres₁ _ (by
      rw [permArray_length] at ht; rw [hspl_len]; dsimp only [splB]
      rcases hdisj_cs with h | h <;> [left; right] <;> omega)
  have hjump₀ : DiskSlice cfg.disk B (slF 5 (by omega)).val jumpL := by
    simpa [slF] using hjump
  have hjump₁ : DiskSlice cfg₁.disk B (slF 5 (by omega)).val jumpL :=
    hjump₀.frame_unchanged fun t ht => hpres₁ _ (by
      rw [hjump_len] at ht; rw [hspl_len]; dsimp only [splB]
      rcases hdisj_slot_sp 5 (by omega) with h | h <;> [left; right] <;> omega)
  let retFn : EMElem W → EMElem W → Option (EMElem W) := fun p jp =>
    if jp.f1.val = p.f0.val then some (mkElem W p.f0.val p.f3.val 0 jp.f2.val) else none
  obtain ⟨cfg₂, hts₂, hds₂, hpres₂⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep retFn)
      (baseL := curBase) (baseR := slF 5 (by omega)) (outBase := retB)
      (xs := permArray W L succ w orig) (ys := jumpL)
      (by rw [permArray_length, hjump_len]; omega)
      (by
        rw [permArray_length, hjump_len]; dsimp only [retB]
        rcases hdisj_cs with h | h <;> [right; left] <;> omega)
      (by
        rw [permArray_length, hjump_len]; dsimp only [retB]
        rcases hdisj_slot_sp 5 (by omega) with h | h <;> [right; left] <;> omega)
      () cfg₁ hwf₁ hperm₁ hjump₁
  have hwf₂ : cfg₂.WellFormed B := hts₂.wellFormed hwf₁
  let retOut : List (EMElem W) :=
    retIdx.map fun x => mkElem W x.val (orig x) 0 (wJumpOf succ w inI x)
  have hret_eq : (runTwoStream (crZipStep retFn) () (permArray W L succ w orig) jumpL).2 =
      retOut := by
    rw [runTwoStream_crZip _ _ _ (by simp [permArray_length, hjump_len])]
    simp only [permArray_eq_map, jumpL, List.zipWith_map_left, List.zipWith_map_right,
      List.zipWith_self,
      List.filterMap_map, Function.comp_def, id_eq, retOut, retIdx]
    have hgen : ∀ l : List (Fin L),
        (l.filterMap fun x =>
          retFn (mkElem W x.val (succ x).val (w x) (orig x))
            (mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
              (if inI (succ x) then 1 else 0))) =
        (l.filter (isRetOf succ inI)).map fun x =>
          mkElem W x.val (orig x) 0 (wJumpOf succ w inI x) := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          have hf0 : (mkElem W a.val (succ a).val (w a) (orig a)).f0.val = a.val :=
            finOfNat_val (by omega)
          have hf3 : (mkElem W a.val (succ a).val (w a) (orig a)).f3.val = orig a :=
            finOfNat_val (horigW a)
          have hj1 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
              (if inI (succ a) then 1 else 0)).f1.val = (jumpOf succ inI a).val :=
            finOfNat_val (by omega)
          have hj2 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
              (if inI (succ a) then 1 else 0)).f2.val = wJumpOf succ w inI a :=
            finOfNat_val (hwj_ltW a)
          by_cases hr : isRetOf succ inI a = true
          · have hjeq : (jumpOf succ inI a).val = a.val :=
              congrArg Fin.val ((isRetOf_iff_jump_eq hfpf hind a).mp hr)
            have hhead : retFn (mkElem W a.val (succ a).val (w a) (orig a))
                (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                  (if inI (succ a) then 1 else 0)) =
                some (mkElem W a.val (orig a) 0 (wJumpOf succ w inI a)) := by
              dsimp only [retFn]; rw [hf0, hf3, hj1, hj2, hjeq]; simp
            rw [hhead]; simp [hr, ih]
          · have hjne : (jumpOf succ inI a).val ≠ a.val := fun h =>
              hr ((isRetOf_iff_jump_eq hfpf hind a).mpr (Fin.ext h))
            have hhead : retFn (mkElem W a.val (succ a).val (w a) (orig a))
                (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                  (if inI (succ a) then 1 else 0)) = none := by
              dsimp only [retFn]; rw [hf0, hj1]; simp [hjne]
            rw [hhead]; simp [hr, ih]
    exact hgen (List.finRange L)
  have hret_len : retOut.length = nRet := by simp [retOut, nRet]
  rw [hret_eq] at hds₂ hpres₂
  -- Step 9: oldToNew ((s0, s5) -> s6)
  have hflag₀ : DiskSlice cfg.disk B (slF 0 (by omega)).val (indepFlagArray W L inI) := by
    simpa [slF] using hflag
  have hflag₂ : DiskSlice cfg₂.disk B (slF 0 (by omega)).val (indepFlagArray W L inI) := by
    refine hflag₀.frame_unchanged fun t ht => ?_
    rw [indepFlagArray_length] at ht
    rw [hpres₂ _ (by rw [hret_len]; dsimp only [retB]
                     rcases hdisj_slot_sp 0 (by omega) with h | h <;> omega),
      hpres₁ _ (by rw [hspl_len]; dsimp only [splB]
                   rcases hdisj_slot_sp 0 (by omega) with h | h <;> omega)]
  have hjump₂ : DiskSlice cfg₂.disk B (slF 5 (by omega)).val jumpL :=
    hjump₁.frame_unchanged fun t ht => hpres₂ _ (by
      rw [hjump_len] at ht; rw [hret_len]; dsimp only [retB]
      rcases hdisj_slot_sp 5 (by omega) with h | h <;> [left; right] <;> omega)
  obtain ⟨cfg₃, hts₃, hds₃, hpres₃⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crOldToNewStep (W := W))
      (baseL := slF 0 (by omega)) (baseR := slF 5 (by omega)) (outBase := slF 6 (by omega))
      (xs := indepFlagArray W L inI) (ys := jumpL)
      (by rw [indepFlagArray_length, hjump_len]; omega)
      (Or.inr (by rw [indepFlagArray_length]; dsimp only [slF]; omega))
      (Or.inr (by rw [hjump_len]; dsimp only [slF]; omega))
      ⟨0, NeZero.pos W⟩ cfg₂ hwf₂ hflag₂ hjump₂
  have hwf₃ : cfg₃.WellFormed B := hts₃.wellFormed hwf₂
  obtain ⟨ho2n_cnt, ho2n_out⟩ := runTwoStream_crOldToNew hLW hW2 succ w inI
  let oldToNew : List (EMElem W) := (List.finRange L).map fun x =>
    if hx : isSurvOf succ inI x = true then
      mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
    else mkElem W x.val 0 0 0
  have ho2n_len : oldToNew.length = L := by simp [oldToNew]
  change (runTwoStream (crOldToNewStep (W := W)) ⟨0, NeZero.pos W⟩
    (indepFlagArray W L inI) jumpL).2 = oldToNew at ho2n_out
  rw [ho2n_out] at hds₃ hpres₃
  -- Step 10: newToOld (s6 -> n2oB)
  obtain ⟨cfg₄, hmap₄, hds₄, hpres₄⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (crNewToOldStep (W := W))
      (inBase := slF 6 (by omega)) (outBase := n2oB) (xs := oldToNew)
      (by rw [ho2n_len]; exact hLW)
      (by
        rw [ho2n_len]; dsimp only [n2oB]
        rcases hdisj_slot_sp 6 (by omega) with h | h <;> [right; left] <;> omega)
      () cfg₃ hwf₃ hds₃
  have hwf₄ : cfg₄.WellFormed B := hmap₄.wellFormed hwf₃
  let n2oOut : List (EMElem W) :=
    (List.finRange L').map fun i => mkElem W i.val (survEquiv succ inI i).val.val 0 0
  have hn2o_eq : (stepBlock (crNewToOldStep (W := W)) () oldToNew).2 = n2oOut :=
    stepBlock_crNewToOld hLW hW2 succ inI
  have hn2o_len : n2oOut.length = L' := by simp [n2oOut]
  rw [hn2o_eq] at hds₄ hpres₄
  -- Step 11: cjBuf ((curBase, s5) -> s7)
  have hperm₄ : DiskSlice cfg₄.disk B curBase.val (permArray W L succ w orig) := by
    refine hperm₁.frame_unchanged fun t ht => ?_
    rw [permArray_length] at ht
    rw [hpres₄ _ (by rw [hn2o_len]; dsimp only [n2oB]; rcases hdisj_cs with h | h <;> omega),
      hpres₃ _ (by rw [ho2n_len]; rcases hdisj_slot_cur 6 (by omega) with h | h <;> omega),
      hpres₂ _ (by rw [hret_len]; dsimp only [retB]; rcases hdisj_cs with h | h <;> omega)]
  have hjump₄ : DiskSlice cfg₄.disk B (slF 5 (by omega)).val jumpL := by
    refine hjump₂.frame_unchanged fun t ht => ?_
    rw [hjump_len] at ht
    rw [hpres₄ _ (by rw [hn2o_len]; dsimp only [n2oB]
                     rcases hdisj_slot_sp 5 (by omega) with h | h <;> omega),
      hpres₃ _ (by rw [ho2n_len]; dsimp only [slF] at ht ⊢; omega)]
  let cjFn : EMElem W → EMElem W → Option (EMElem W) :=
    fun p jp => some (mkElem W p.f0.val jp.f1.val jp.f2.val p.f3.val)
  obtain ⟨cfg₅, hts₅, hds₅, hpres₅⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep cjFn)
      (baseL := curBase) (baseR := slF 5 (by omega)) (outBase := slF 7 (by omega))
      (xs := permArray W L succ w orig) (ys := jumpL)
      (by rw [permArray_length, hjump_len]; omega)
      (by
        rw [permArray_length, hjump_len]
        rcases hdisj_slot_cur 7 (by omega) with h | h <;> [left; right] <;> omega)
      (Or.inr (by rw [hjump_len]; dsimp only [slF]; omega))
      () cfg₄ hwf₄ hperm₄ hjump₄
  have hwf₅ : cfg₅.WellFormed B := hts₅.wellFormed hwf₄
  let cjBuf : List (EMElem W) := (List.finRange L).map fun x =>
    mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x) (orig x)
  have hcj_eq : (runTwoStream (crZipStep cjFn) () (permArray W L succ w orig) jumpL).2 =
      cjBuf := by
    rw [runTwoStream_crZip _ _ _ (by simp [permArray_length, hjump_len])]
    simp only [permArray_eq_map, jumpL, List.zipWith_map_left, List.zipWith_map_right,
      List.zipWith_self,
      List.filterMap_map, Function.comp_def, id_eq, cjFn]
    rw [filterMap_some_map]
    simp only [cjBuf]; apply List.map_congr_left
    intro x _
    simp only [mkElem_eq_mk, finOfNat_val (by omega : x.val < W),
      finOfNat_val (by omega : (jumpOf succ inI x).val < W),
      finOfNat_val (hwj_ltW x), finOfNat_val (horigW x)]
  have hcj_len : cjBuf.length = L := by simp [cjBuf]
  rw [hcj_eq] at hds₅ hpres₅
  -- Step 12: req2Buf ((s7, s6) -> s8)
  have ho2n₅ : DiskSlice cfg₅.disk B (slF 6 (by omega)).val oldToNew := by
    refine hds₃.frame_unchanged fun t ht => ?_
    rw [ho2n_len] at ht
    rw [hpres₅ _ (by rw [hcj_len]; dsimp only [slF] at ht ⊢; omega),
      hpres₄ _ (by rw [hn2o_len]; dsimp only [n2oB]
                   rcases hdisj_slot_sp 6 (by omega) with h | h <;> omega)]
  let req2Fn : EMElem W → EMElem W → Option (EMElem W) := fun cj o2n =>
    if o2n.f2.val = 1 then some (mkElem W cj.f1.val o2n.f1.val cj.f2.val cj.f3.val) else none
  obtain ⟨cfg₆, hts₆, hds₆, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crZipStep req2Fn)
      (baseL := slF 7 (by omega)) (baseR := slF 6 (by omega)) (outBase := slF 8 (by omega))
      (xs := cjBuf) (ys := oldToNew)
      (by rw [hcj_len, ho2n_len]; omega)
      (Or.inr (by rw [hcj_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [ho2n_len]; dsimp only [slF]; omega))
      () cfg₅ hwf₅ hds₅ ho2n₅
  have hwf₆ : cfg₆.WellFormed B := hts₆.wellFormed hwf₅
  let req2Buf : List (EMElem W) := (List.finRange L').map fun i =>
    let x := (survEquiv succ inI i).val
    mkElem W (jumpOf succ inI x).val i.val (wJumpOf succ w inI x) (orig x)
  have hreq2_eq : (runTwoStream (crZipStep req2Fn) () cjBuf oldToNew).2 = req2Buf := by
    rw [runTwoStream_crZip _ _ _ (by simp [hcj_len, ho2n_len])]
    simp only [cjBuf, oldToNew, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self,
      List.filterMap_map]
    have hflt : ((List.finRange L).filterMap fun x =>
        req2Fn (mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x) (orig x))
          (if hx : isSurvOf succ inI x = true then
            mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
          else mkElem W x.val 0 0 0)) =
        (survList succ inI).map fun x =>
          if hx : isSurvOf succ inI x = true then
            mkElem W (jumpOf succ inI x).val ((survEquiv succ inI).symm ⟨x, hx⟩).val
              (wJumpOf succ w inI x) (orig x)
          else mkElem W 0 0 0 0 := by
      conv_rhs => arg 2; rw [survList_eq_filter]
      have hgen : ∀ l : List (Fin L),
          (l.filterMap fun x =>
            req2Fn (mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x) (orig x))
              (if hx : isSurvOf succ inI x = true then
                mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
              else mkElem W x.val 0 0 0)) =
          (l.filter (isSurvOf succ inI)).map fun x =>
            if hx : isSurvOf succ inI x = true then
              mkElem W (jumpOf succ inI x).val ((survEquiv succ inI).symm ⟨x, hx⟩).val
                (wJumpOf succ w inI x) (orig x)
            else mkElem W 0 0 0 0 := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases hx : isSurvOf succ inI a = true
            · have hi_lt : ((survEquiv succ inI).symm ⟨a, hx⟩).val < W := by
                have := ((survEquiv succ inI).symm ⟨a, hx⟩).isLt; omega
              have hc1 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                  (orig a)).f1.val = (jumpOf succ inI a).val := finOfNat_val (by omega)
              have hc2 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                  (orig a)).f2.val = wJumpOf succ w inI a := finOfNat_val (hwj_ltW a)
              have hc3 : (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a)
                  (orig a)).f3.val = orig a := finOfNat_val (horigW a)
              have ho1 : (mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx⟩).val 1 0).f1.val =
                  ((survEquiv succ inI).symm ⟨a, hx⟩).val := finOfNat_val hi_lt
              have ho2 : (mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx⟩).val 1 0).f2.val = 1 :=
                finOfNat_val (by omega)
              have hhead : req2Fn
                  (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a) (orig a))
                  (if hx' : isSurvOf succ inI a = true then
                    mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx'⟩).val 1 0
                  else mkElem W a.val 0 0 0) =
                  some (mkElem W (jumpOf succ inI a).val ((survEquiv succ inI).symm ⟨a, hx⟩).val
                    (wJumpOf succ w inI a) (orig a)) := by
                dsimp only [req2Fn]
                simp only [hx, ↓reduceDIte, hc1, hc2, hc3, ho1, ho2, ↓reduceIte]
              rw [hhead]; simp only [hx, ↓reduceIte, ↓reduceDIte, List.map_cons, ih]
            · have hhead : req2Fn
                  (mkElem W a.val (jumpOf succ inI a).val (wJumpOf succ w inI a) (orig a))
                  (if hx' : isSurvOf succ inI a = true then
                    mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx'⟩).val 1 0
                  else mkElem W a.val 0 0 0) = none := by
                dsimp only [req2Fn]; simp [hx, finOfNat_val (by omega : 0 < W)]
              rw [hhead]; simp [hx, ih]
      exact hgen (List.finRange L)
    simp only [Function.comp_def, id_eq]
    rw [hflt]
    apply List.ext_getElem
    · simp [req2Buf, L']
    · intro i hi1 hi2
      have hiL' : i < L' := by simp only [List.length_map] at hi1; exact hi1
      simp only [req2Buf, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hx : isSurvOf succ inI ((survList succ inI)[i]'hiL') = true :=
        (mem_survList succ inI _).mp (List.getElem_mem hiL')
      simp only [hx, ↓reduceDIte]
      have heq : (survEquiv succ inI).symm ⟨(survList succ inI)[i]'hiL', hx⟩ = ⟨i, hiL'⟩ := by
        apply (survEquiv succ inI).injective; apply Subtype.ext
        rw [Equiv.apply_symm_apply, survEquiv_apply_val]
      rw [heq, survEquiv_apply_val]
  have hreq2_len : req2Buf.length = L' := by simp [req2Buf]
  rw [hreq2_eq] at hds₆ hpres₆
  -- Step 13: emSort req2Buf (s8 -> s2, scratch s9)
  obtain ⟨req2Sorted, cfg₇, ioS3, hsort₇, hioS3, hreq2S_perm, hreq2S_pw, hds₇, hpres₇⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 8 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := slF 2 (by omega))
      (xs := req2Buf) (by rw [hreq2_len]; omega)
      (Or.inl (by rw [hreq2_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hreq2_len]; dsimp only [slF]; omega))
      (Or.inl (by rw [hreq2_len]; dsimp only [slF]; omega))
      hwf₆ hds₆
  have hwf₇ : cfg₇.WellFormed B := hsort₇.wellFormed hwf₆
  let req2SRef : List (EMElem W) := (List.finRange L').map fun j =>
    let i := (survSucc succ hind).symm j
    let x := (survEquiv succ inI i).val
    mkElem W (survEquiv succ inI j).val.val i.val (wJumpOf succ w inI x) (orig x)
  have hreq2S_eq : req2Sorted = req2SRef := by
    have h := sort_leF0_finRange_mono_eq (survSucc succ hind)
      (fun j => (survEquiv succ inI j).val.val) (survEquiv_val_strictMono succ inI)
      (fun i => let x := (survEquiv succ inI i).val
        mkElem W (jumpOf succ inI x).val i.val (wJumpOf succ w inI x) (orig x))
      (fun i => by
        have hlt : (jumpOf succ inI (survEquiv succ inI i).val).val < W := by omega
        rw [mkElem_f0, finOfNat_val hlt]
        have hj := survSucc_val succ hind i
        exact congrArg Fin.val hj.symm)
      hreq2S_perm hreq2S_pw
    rw [h]; apply List.map_congr_left
    intro j _
    have hj := survSucc_val succ hind ((survSucc succ hind).symm j)
    rw [Equiv.apply_symm_apply] at hj
    simp only [hj]
  have hreq2S_len : req2SRef.length = L' := by simp [req2SRef]
  rw [hreq2S_eq] at hds₇
  -- Step 14: crJoinStep ((s6, s2) -> s7)
  have ho2n₇ : DiskSlice cfg₇.disk B (slF 6 (by omega)).val oldToNew := by
    refine ho2n₅.frame_unchanged fun t ht => ?_
    rw [ho2n_len] at ht
    rw [hpres₇ _ (by rw [hreq2_len]; dsimp only [slF] at ht ⊢; omega)
        (by rw [hreq2_len]; dsimp only [slF] at ht ⊢; omega),
      hpres₆ _ (by rw [hreq2_len]; dsimp only [slF] at ht ⊢; omega)]
  let join2Fn : EMElem W → EMElem W → EMElem W :=
    fun o r => mkElem W r.f1.val o.f1.val r.f2.val r.f3.val
  obtain ⟨cfg₈, hts₈, hds₈, hpres₈⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crJoinStep join2Fn)
      (baseL := slF 6 (by omega)) (baseR := slF 2 (by omega)) (outBase := slF 7 (by omega))
      (xs := oldToNew) (ys := req2SRef)
      (by rw [ho2n_len, hreq2S_len]; omega)
      (Or.inr (by rw [ho2n_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hreq2S_len]; dsimp only [slF]; omega))
      () cfg₇ hwf₇ ho2n₇ hds₇
  have hwf₈ : cfg₈.WellFormed B := hts₈.wellFormed hwf₇
  let newPermRaw : List (EMElem W) := (List.finRange L').map fun j =>
    let i := (survSucc succ hind).symm j
    let x := (survEquiv succ inI i).val
    mkElem W i.val j.val (wJumpOf succ w inI x) (orig x)
  have hjoin2_eq : (runTwoStream (crJoinStep join2Fn) () oldToNew req2SRef).2 = newPermRaw := by
    have ho2n_f0 : ∀ x : Fin L,
        (if hx : isSurvOf succ inI x = true then
          mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
        else mkElem W x.val 0 0 0).f0.val = x.val := fun x => by
      split_ifs <;> exact finOfNat_val (by omega)
    have ho2n_pw : oldToNew.Pairwise fun a b => a.f0.val < b.f0.val := by
      simp only [oldToNew, List.pairwise_map]
      refine (List.pairwise_lt_finRange L).imp fun {a b} hab => ?_
      rw [ho2n_f0 a, ho2n_f0 b]; exact hab
    have hreq2S_pw' : req2SRef.Pairwise fun a b => a.f0.val < b.f0.val := by
      simp only [req2SRef, List.pairwise_map]
      refine (List.pairwise_lt_finRange L').imp fun {a b} hab => ?_
      have ha : (mkElem W (survEquiv succ inI a).val.val ((survSucc succ hind).symm a).val
          (wJumpOf succ w inI (survEquiv succ inI ((survSucc succ hind).symm a)).val)
          (orig (survEquiv succ inI ((survSucc succ hind).symm a)).val)).f0.val =
          (survEquiv succ inI a).val.val := finOfNat_val (by omega)
      have hb : (mkElem W (survEquiv succ inI b).val.val ((survSucc succ hind).symm b).val
          (wJumpOf succ w inI (survEquiv succ inI ((survSucc succ hind).symm b)).val)
          (orig (survEquiv succ inI ((survSucc succ hind).symm b)).val)).f0.val =
          (survEquiv succ inI b).val.val := finOfNat_val (by omega)
      rw [ha, hb]; exact survEquiv_val_strictMono succ inI hab
    have hsub : ∀ r ∈ req2SRef, ∃ o ∈ oldToNew, o.f0.val = r.f0.val := by
      intro r hr
      simp only [req2SRef, List.mem_map, List.mem_finRange, true_and] at hr
      obtain ⟨j, rfl⟩ := hr
      let y := (survEquiv succ inI j).val
      refine ⟨if hx : isSurvOf succ inI y = true then
          mkElem W y.val ((survEquiv succ inI).symm ⟨y, hx⟩).val 1 0
        else mkElem W y.val 0 0 0, ?_, ?_⟩
      · exact List.mem_map_of_mem (List.mem_finRange y)
      · rw [ho2n_f0 y]; exact (finOfNat_val (by omega : y.val < W)).symm
    rw [runTwoStream_crJoin join2Fn ho2n_pw hreq2S_pw' hsub]
    simp only [req2SRef, List.filterMap_map]
    have hgen : ∀ l : List (Fin L'),
        (l.filterMap fun j =>
          let i := (survSucc succ hind).symm j
          let x := (survEquiv succ inI i).val
          let r := mkElem W (survEquiv succ inI j).val.val i.val (wJumpOf succ w inI x) (orig x)
          (oldToNew.find? fun o => decide (o.f0.val = r.f0.val)).map fun o => join2Fn o r) =
        l.map fun j =>
          let i := (survSucc succ hind).symm j
          let x := (survEquiv succ inI i).val
          mkElem W i.val j.val (wJumpOf succ w inI x) (orig x) := by
      intro l; induction l with
      | nil => simp
      | cons j tl ih =>
          dsimp only
          let i := (survSucc succ hind).symm j
          let x := (survEquiv succ inI i).val
          let y := (survEquiv succ inI j).val
          have hy_s : isSurvOf succ inI y = true := (survEquiv succ inI j).2
          have hy_symm : (survEquiv succ inI).symm ⟨y, hy_s⟩ = j :=
            (survEquiv succ inI).symm_apply_apply j
          let o_y : EMElem W := mkElem W y.val j.val 1 0
          have ho_y_mem : o_y ∈ oldToNew := by
            have hmem := List.mem_map_of_mem
              (f := fun z : Fin L =>
                if hx : isSurvOf succ inI z = true then
                  mkElem W z.val ((survEquiv succ inI).symm ⟨z, hx⟩).val 1 0
                else mkElem W z.val 0 0 0) (List.mem_finRange y)
            simpa only [hy_s, ↓reduceDIte, hy_symm, o_y] using hmem
          have hr_f0 : (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f0.val = y.val :=
            finOfNat_val (by omega)
          have hfind : (oldToNew.find? fun o => decide (o.f0.val =
              (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f0.val)) = some o_y := by
            have hsome : (oldToNew.find? fun o => decide (o.f0.val =
                (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f0.val)).isSome = true := by
              rw [List.find?_isSome (xs := oldToNew)]
              exact ⟨o_y, ho_y_mem, by rw [hr_f0, decide_eq_true_eq]; exact finOfNat_val (by omega)⟩
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
            rw [hz]; congr 1
            have hz_mem := List.mem_of_find?_eq_some hz
            have hz_dec := List.find?_some (p := fun o : EMElem W =>
              decide (o.f0.val = (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f0.val)) hz
            have hz_eq : z.f0.val =
                (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f0.val :=
              of_decide_eq_true hz_dec
            simp only [oldToNew, List.mem_map, List.mem_finRange, true_and] at hz_mem
            obtain ⟨u, rfl⟩ := hz_mem
            rw [ho2n_f0 u, hr_f0] at hz_eq
            have huy : u = y := Fin.ext hz_eq
            subst huy
            simp only [hy_s, ↓reduceDIte, hy_symm, o_y]
          rw [List.filterMap_cons, hfind, Option.map_some, List.map_cons, ih]
          have ho1 : o_y.f1.val = j.val := finOfNat_val (by omega)
          have hr1 : (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f1.val = i.val :=
            finOfNat_val (by omega)
          have hr2 : (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f2.val =
              wJumpOf succ w inI x := finOfNat_val (hwj_ltW x)
          have hr3 : (mkElem W y.val i.val (wJumpOf succ w inI x) (orig x)).f3.val = orig x :=
            finOfNat_val (horigW x)
          dsimp only [join2Fn]
          rw [hr1, ho1, hr2, hr3]
    exact hgen (List.finRange L')
  have hnewRaw_len : newPermRaw.length = L' := by simp [newPermRaw]
  rw [hjoin2_eq] at hds₈ hpres₈
  -- Step 15: emSort newPermRaw (s7 -> curBase, scratch s9)
  obtain ⟨newPerm, cfg₉, ioS4, hsort₉, hioS4, hnp_perm, hnp_pw, hds₉, hpres₉⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 7 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := curBase)
      (xs := newPermRaw) (by rw [hnewRaw_len]; omega)
      (by
        rw [hnewRaw_len]
        rcases hdisj_slot_cur 7 (by omega) with h | h <;> [right; left] <;> omega)
      (Or.inr (by rw [hnewRaw_len]; dsimp only [slF]; omega))
      (by
        rw [hnewRaw_len]
        rcases hdisj_slot_cur 9 (by omega) with h | h <;> [right; left] <;> omega)
      hwf₈ hds₈
  have hwf₉ : cfg₉.WellFormed B := hsort₉.wellFormed hwf₈
  have hnp_eq : newPerm = permArray W L' (survSucc succ hind)
      (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
      (fun i => orig (survEquiv succ inI i).val) := by
    have h := sort_leF0_finRange_eq (survSucc succ hind).symm
      (fun j =>
        let i := (survSucc succ hind).symm j
        let x := (survEquiv succ inI i).val
        mkElem W i.val j.val (wJumpOf succ w inI x) (orig x))
      (fun j => finOfNat_val (by omega)) hnp_perm hnp_pw
    simpa only [Equiv.symm_symm, Equiv.symm_apply_apply, permArray_eq_map] using h
  rw [hnp_eq] at hds₉
  -- Step 16: emWriteFrameHdr at sp
  obtain ⟨cfg₁₀, hhdr₁₀, hhdr0, hhdr1, hpres₁₀⟩ :=
    emWriteFrameHdr_run hB (by omega : 1 ≤ M / B) sp prevSp lF l'F nSplF nRetF hwf₉
  -- Frame preservation & StackFrame assembly
  have hpres_sp_after : ∀ a, sp.val + 2 ≤ a → a < nextSp.val → cfg₁₀.disk a = cfg₄.disk a :=
    fun a ha1 ha2 => by
      have ha_cur : a < curBase.val ∨ curBase.val + numBlocks B L' ≤ a := by
        dsimp only [nextSp] at ha2; rcases hdisj_cs with h | h <;> [right; left] <;> omega
      have ha_sl : ∀ idx (hidx : idx ≤ 10),
          a < (slF idx hidx).val ∨ (slF idx hidx).val + Q ≤ a := fun idx hidx => by
        dsimp only [nextSp] at ha2
        rcases hdisj_slot_sp idx hidx with h | h <;> [right; left] <;> omega
      rw [hpres₁₀ a (Or.inr ha1),
        hpres₉ a (by rw [hnewRaw_len]; exact ha_cur)
          (by rw [hnewRaw_len]; rcases ha_sl 9 (by omega) with h | h <;> [left; right] <;> omega),
        hpres₈ a (by rw [hnewRaw_len]; rcases ha_sl 7 (by omega) with h | h <;>
                      [left; right] <;> omega),
        hpres₇ a (by rw [hreq2_len]; rcases ha_sl 2 (by omega) with h | h <;>
                      [left; right] <;> omega)
          (by rw [hreq2_len]; rcases ha_sl 9 (by omega) with h | h <;> [left; right] <;> omega),
        hpres₆ a (by rw [hreq2_len]; rcases ha_sl 8 (by omega) with h | h <;>
                      [left; right] <;> omega),
        hpres₅ a (by rw [hcj_len]; exact ha_sl 7 (by omega))]
  have hframe₁₀ : StackFrame W B L succ w orig inI prevSp sp cfg₁₀.disk := by
    refine ⟨hind, by change nSpl < W; omega, by change nRet < W; omega, by omega, hhdr0, hhdr1,
      ?_, ?_, ?_⟩
    · refine hds₁.frame_unchanged fun t ht => ?_
      rw [hspl_len] at ht
      rw [hpres_sp_after _ (by dsimp only [splB]; omega) (by dsimp only [splB, nextSp]; omega),
        hpres₄ _ (Or.inl (by dsimp only [splB, n2oB]; omega)),
        hpres₃ _ (by rw [ho2n_len]; dsimp only [splB]
                     rcases hdisj_slot_sp 6 (by omega) with h | h <;> omega),
        hpres₂ _ (Or.inl (by dsimp only [splB, retB]; omega))]
    · refine hds₂.frame_unchanged fun t ht => ?_
      rw [hret_len] at ht
      rw [hpres_sp_after _ (by dsimp only [retB]; omega) (by dsimp only [retB, nextSp]; omega),
        hpres₄ _ (Or.inl (by dsimp only [retB, n2oB]; omega)),
        hpres₃ _ (by rw [ho2n_len]; dsimp only [retB]
                     rcases hdisj_slot_sp 6 (by omega) with h | h <;> omega)]
    · exact hds₄.frame_unchanged fun t ht =>
        hpres_sp_after _ (by dsimp only [n2oB]; omega)
          (by rw [hn2o_len] at ht; dsimp only [n2oB, nextSp]; omega)
  have hcur₁₀ : DiskSlice cfg₁₀.disk B curBase.val
      (permArray W L' (survSucc succ hind)
        (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
        (fun i => orig (survEquiv succ inI i).val)) :=
    hds₉.frame_unchanged fun t ht => hpres₁₀ _ (by
      rw [permArray_length] at ht; rcases hdisj_cs with h | h <;> [left; right] <;> omega)
  have hpres_out : ∀ a,
      (a < curBase.val ∨ curBase.val + Q ≤ a) →
      (a < workBase.val ∨ workBase.val + 39 * Q ≤ a) →
      (a < sp.val ∨ nextSp.val ≤ a) → cfg₁₀.disk a = cfg.disk a := fun a haC haW haS => by
    have ha_sl : ∀ idx (hidx : idx ≤ 10) (m : ℕ), m ≤ L →
        a < (slF idx hidx).val ∨ (slF idx hidx).val + numBlocks B m ≤ a := fun idx hidx m hm => by
      have hmQ : numBlocks B m ≤ Q := numBlocks_mono hm
      have hmul : idx * Q + Q ≤ 39 * Q := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases haW with h | h <;> [left; right] <;> omega
    dsimp only [nextSp] at haS
    rw [hpres₁₀ a (by rcases haS with h | h <;> omega),
      hpres₉ a (by rw [hnewRaw_len]; rcases haC with h | h <;> [left; right] <;> omega)
        (by rw [hnewRaw_len]; exact ha_sl 9 (by omega) L' hL'_le),
      hpres₈ a (by rw [hnewRaw_len]; exact ha_sl 7 (by omega) L' hL'_le),
      hpres₇ a (by rw [hreq2_len]; exact ha_sl 2 (by omega) L' hL'_le)
        (by rw [hreq2_len]; exact ha_sl 9 (by omega) L' hL'_le),
      hpres₆ a (by rw [hreq2_len]; exact ha_sl 8 (by omega) L' hL'_le),
      hpres₅ a (by rw [hcj_len]; exact ha_sl 7 (by omega) L le_rfl),
      hpres₄ a (by rw [hn2o_len]; dsimp only [n2oB]; rcases haS with h | h <;> omega),
      hpres₃ a (by rw [ho2n_len]; exact ha_sl 6 (by omega) L le_rfl),
      hpres₂ a (by rw [hret_len]; dsimp only [retB]; rcases haS with h | h <;> omega),
      hpres₁ a (by rw [hspl_len]; dsimp only [splB]; rcases haS with h | h <;> omega)]
  -- Assemble EMProg.Run for emContractPart2
  rw [hreq2_len] at hioS3
  rw [hnewRaw_len] at hioS4
  have hioS3' : ioS3 ≤ 6 * sortIO M B L :=
    hioS3.trans (Nat.mul_le_mul_left 6 (sortIO_mono hL'_le))
  have hioS4' : ioS4 ≤ 6 * sortIO M B L :=
    hioS4.trans (Nat.mul_le_mul_left 6 (sortIO_mono hL'_le))
  have hts₁' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep splFn)).Run
      (curBase, qF, slF 5 (by omega), qF, splB, ()) cfg ((), nSplF) cfg₁
      (Q + Q + numBlocks B nSpl) := by
    have hl : (runTwoStream (crZipStep splFn) () (permArray W L succ w orig) jumpL).2.length =
        nSpl := by rw [hspl_eq, hspl_len]
    simpa only [permArray_length, hjump_len, hl, qF, Q, nSplF] using hts₁
  have hts₂' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep retFn)).Run
      (curBase, qF, slF 5 (by omega), qF, retB, ()) cfg₁ ((), nRetF) cfg₂
      (Q + Q + numBlocks B nRet) := by
    have hl : (runTwoStream (crZipStep retFn) () (permArray W L succ w orig) jumpL).2.length =
        nRet := by rw [hret_eq, hret_len]
    simpa only [permArray_length, hjump_len, hl, qF, Q, nRetF] using hts₂
  have hts₃' : (emTwoStream (by omega : 4 ≤ M / B) (crOldToNewStep (W := W))).Run
      (slF 0 (by omega), qF, slF 5 (by omega), qF, slF 6 (by omega), ⟨0, NeZero.pos W⟩) cfg₂
      (l'F, ⟨L, hLW⟩) cfg₃ (Q + Q + Q) := by
    have hl : (runTwoStream (crOldToNewStep (W := W)) ⟨0, NeZero.pos W⟩
        (indepFlagArray W L inI) jumpL).2.length = L := by rw [ho2n_out, ho2n_len]
    have hcnt : (runTwoStream (crOldToNewStep (W := W)) ⟨0, NeZero.pos W⟩
        (indepFlagArray W L inI) jumpL).1 = l'F := Fin.ext ho2n_cnt
    simpa only [indepFlagArray_length, hjump_len, hl, hcnt, qF, Q] using hts₃
  have hmap₄' : (emScanMap (by omega : 3 ≤ M / B) (crNewToOldStep (W := W))).Run
      (slF 6 (by omega), qF, n2oB, ()) cfg₃ ((), l'F) cfg₄ (Q + numBlocks B L') := by
    have hl : (stepBlock (crNewToOldStep (W := W)) () oldToNew).2.length = L' := by
      rw [hn2o_eq, hn2o_len]
    simpa only [ho2n_len, hl, qF, Q, l'F] using hmap₄
  have hts₅' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep cjFn)).Run
      (curBase, qF, slF 5 (by omega), qF, slF 7 (by omega), ()) cfg₄ ((), ⟨L, hLW⟩) cfg₅
      (Q + Q + Q) := by
    have hl : (runTwoStream (crZipStep cjFn) () (permArray W L succ w orig) jumpL).2.length = L :=
      by rw [hcj_eq, hcj_len]
    simpa only [permArray_length, hjump_len, hl, qF, Q] using hts₅
  have hts₆' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep req2Fn)).Run
      (slF 7 (by omega), qF, slF 6 (by omega), qF, slF 8 (by omega), ()) cfg₅ ((), l'F) cfg₆
      (Q + Q + numBlocks B L') := by
    have hl : (runTwoStream (crZipStep req2Fn) () cjBuf oldToNew).2.length = L' := by
      rw [hreq2_eq, hreq2_len]
    simpa only [hcj_len, ho2n_len, hl, qF, Q, l'F] using hts₆
  have hsort₇' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
      (slF 8 (by omega), qL'F, slF 9 (by omega), slF 2 (by omega)) cfg₆ () cfg₇ ioS3 := by
    simpa only [hreq2_len, qL'F] using hsort₇
  have hts₈' : (emTwoStream (by omega : 4 ≤ M / B) (crJoinStep join2Fn)).Run
      (slF 6 (by omega), qF, slF 2 (by omega), qL'F, slF 7 (by omega), ()) cfg₇ ((), l'F) cfg₈
      (Q + numBlocks B L' + numBlocks B L') := by
    have hl : (runTwoStream (crJoinStep join2Fn) () oldToNew req2SRef).2.length = L' := by
      rw [hjoin2_eq, hnewRaw_len]
    simpa only [ho2n_len, hreq2S_len, hl, qF, Q, qL'F, l'F] using hts₈
  have hsort₉' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
      (slF 7 (by omega), qL'F, slF 9 (by omega), curBase) cfg₈ () cfg₉ ioS4 := by
    simpa only [hnewRaw_len, qL'F] using hsort₉
  refine ⟨cfg₁₀,
    (Q + Q + numBlocks B nSpl) + ((Q + Q + numBlocks B nRet) + ((Q + Q + Q) +
      ((Q + numBlocks B L') + ((Q + Q + Q) + ((Q + Q + numBlocks B L') +
        (ioS3 + ((Q + numBlocks B L' + numBlocks B L') + (ioS4 + 2)))))))),
    ?_, by omega, hframe₁₀, hcur₁₀, hpres_out⟩
  dsimp only [emContractPart2]
  refine EMProg.run_comp (c := (inp, nSplF)) (cfg₁ := cfg₁) hwf ?_ ?_
  · rw [← Nat.zero_add (Q + Q + numBlocks B nSpl)]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    dsimp only [inp]; rw [hfn_qL, hfn_sl 5 (by omega), hfn_splB,
      ← Nat.add_zero (Q + Q + numBlocks B nSpl)]
    exact EMProg.run_comp hwf (EMProg.run_first _ hts₁') (EMProg.run_pure _ _ cfg₁)
  · refine EMProg.run_comp (c := (inp, nSplF, nRetF)) (cfg₁ := cfg₂) hwf₁ ?_ ?_
    · rw [← Nat.zero_add (Q + Q + numBlocks B nRet)]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      dsimp only [inp, nSplF]
      rw [hfn_qL, hfn_sl 5 (by omega), hfn_retB, ← Nat.add_zero (Q + Q + numBlocks B nRet)]
      exact EMProg.run_comp hwf₁ (EMProg.run_first _ hts₂') (EMProg.run_pure _ _ cfg₂)
    · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₃) hwf₂ ?_ ?_
      · rw [← Nat.zero_add (Q + Q + Q)]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        dsimp only [inp]
        rw [hfn_qL, hfn_sl 0 (by omega), hfn_sl 5 (by omega), hfn_sl 6 (by omega),
          ← Nat.add_zero (Q + Q + Q)]
        exact EMProg.run_comp hwf₂ (EMProg.run_first _ hts₃') (EMProg.run_pure _ _ cfg₃)
      · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₄) hwf₃ ?_ ?_
        · rw [← Nat.zero_add (Q + numBlocks B L')]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          dsimp only [inp, nSplF, nRetF]
          rw [hfn_sl 6 (by omega), hfn_qL, hfn_n2oB, ← Nat.add_zero (Q + numBlocks B L')]
          exact EMProg.run_comp hwf₃ (EMProg.run_first _ hmap₄') (EMProg.run_pure _ _ cfg₄)
        · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₅) hwf₄ ?_ ?_
          · rw [← Nat.zero_add (Q + Q + Q)]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            dsimp only [inp]
            rw [hfn_qL, hfn_sl 5 (by omega), hfn_sl 7 (by omega), ← Nat.add_zero (Q + Q + Q)]
            exact EMProg.run_comp hwf₄ (EMProg.run_first _ hts₅') (EMProg.run_pure _ _ cfg₅)
          · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₆) hwf₅ ?_ ?_
            · rw [← Nat.zero_add (Q + Q + numBlocks B L')]
              refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
              dsimp only [inp]
              rw [hfn_qL, hfn_sl 7 (by omega), hfn_sl 6 (by omega), hfn_sl 8 (by omega),
                ← Nat.add_zero (Q + Q + numBlocks B L')]
              exact EMProg.run_comp hwf₅ (EMProg.run_first _ hts₆') (EMProg.run_pure _ _ cfg₆)
            · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₇) hwf₆ ?_ ?_
              · rw [← Nat.zero_add ioS3]
                refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
                dsimp only [inp, l'F]
                rw [hfn_sl 8 (by omega), hfn_qL', hfn_sl 9 (by omega), hfn_sl 2 (by omega),
                  ← Nat.add_zero ioS3]
                exact EMProg.run_comp hwf₆ (EMProg.run_first _ hsort₇') (EMProg.run_pure _ _ cfg₇)
              · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₈) hwf₇ ?_ ?_
                · rw [← Nat.zero_add (Q + numBlocks B L' + numBlocks B L')]
                  refine EMProg.run_comp hwf₇ (EMProg.run_pure _ _ cfg₇) ?_
                  dsimp only [inp, l'F]
                  rw [hfn_qL, hfn_qL', hfn_sl 6 (by omega), hfn_sl 2 (by omega),
                    hfn_sl 7 (by omega), ← Nat.add_zero (Q + numBlocks B L' + numBlocks B L')]
                  exact EMProg.run_comp hwf₇ (EMProg.run_first _ hts₈') (EMProg.run_pure _ _ cfg₈)
                · refine EMProg.run_comp (c := (inp, nSplF, nRetF, l'F)) (cfg₁ := cfg₉) hwf₈ ?_ ?_
                  · rw [← Nat.zero_add ioS4]
                    refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
                    dsimp only [inp, l'F]
                    rw [hfn_sl 7 (by omega), hfn_qL', hfn_sl 9 (by omega), ← Nat.add_zero ioS4]
                    exact EMProg.run_comp hwf₈ (EMProg.run_first _ hsort₉')
                      (EMProg.run_pure _ _ cfg₉)
                  · have hpHdr : (EMProg.pure (W := W) (M := M) (B := B)
                        (fun st : (Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W × Fin W × Fin W =>
                          let (inp', nSpl', nRet', l'F') := st
                          let nextSp' := finOfNat W (inp'.2.2.1.val + 2 + numBlocks B nSpl'.val +
                            numBlocks B nRet'.val + numBlocks B l'F'.val)
                          ((l'F', nextSp'), (inp'.2.2.1, inp'.2.2.2.1, inp'.1, l'F', nSpl', nRet')))
                        |>.comp ((((emWriteFrameHdr (by omega : 1 ≤ M / B)).first
                          (Fin W × Fin W)).comp (EMProg.pure fun (res, ()) => res)))).Run
                        (inp, nSplF, nRetF, l'F) cfg₉ (l'F, nextSp) cfg₁₀ 2 := by
                      have h1 := EMProg.run_comp hwf₉
                        (EMProg.run_first (Fin W × Fin W) hhdr₁₀)
                        (EMProg.run_pure (fun (res, ()) => res) ((l'F, nextSp), ()) cfg₁₀)
                      have h2 := EMProg.run_comp hwf₉
                        (EMProg.run_pure (fun st : (Fin W × Fin W × Fin W × Fin W × Fin W) ×
                            Fin W × Fin W × Fin W =>
                          let (inp', nSpl', nRet', l'F') := st
                          let nextSp' := finOfNat W (inp'.2.2.1.val + 2 + numBlocks B nSpl'.val +
                            numBlocks B nRet'.val + numBlocks B l'F'.val)
                          ((l'F', nextSp'), (inp'.2.2.1, inp'.2.2.2.1, inp'.1, l'F', nSpl', nRet')))
                          (inp, nSplF, nRetF, l'F) cfg₉)
                        (by
                          dsimp only [inp, nSplF, nRetF, l'F]
                          rw [hfn_nextSp]
                          exact h1)
                      simpa only [Nat.zero_add, Nat.add_zero] using h2
                    exact hpHdr

/-- **Operational Contraction Step Theorem (`emContractStep_run`)**:
Given a fixed-point-free permutation `succ : Fin L ≃ Fin L` stored as `permArray W L succ w orig`
at `curBase`, `emContractStep` computes a `≥ L/4` independent set `inI`, pushes a `StackFrame` at
`sp` occupying `≤ 2 + 3 * numBlocks B L` blocks, overwrites `curBase` with the contracted
permutation of length `L'` satisfying `4 * L' ≤ 3 * L`, and incurs `≤ 145 * sortIO M B L` I/Os. -/
theorem emContractStep_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W)
    {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hsumW : Finset.univ.sum w < W) (horigW : ∀ x, orig x < W)
    {curBase sp prevSp workBase : Fin W}
    (hcurW : curBase.val + numBlocks B L < W)
    (hworkW : workBase.val + 39 * numBlocks B L < W)
    (hspW : sp.val + 2 + 3 * numBlocks B L < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L ≤ curBase.val ∨
      curBase.val + numBlocks B L ≤ workBase.val)
    (hdisj_ws : workBase.val + 39 * numBlocks B L ≤ sp.val ∨
      sp.val + 2 + 3 * numBlocks B L ≤ workBase.val)
    (hdisj_cs : curBase.val + numBlocks B L ≤ sp.val ∨
      sp.val + 2 + 3 * numBlocks B L ≤ curBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B curBase.val (permArray W L succ w orig)) :
    ∃ (inI : Fin L → Bool) (hind : ∀ x, inI x = true → inI (succ x) = false)
      (nextSp : Fin W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      let L' := (survList succ inI).length
      4 * L' ≤ 3 * L ∧
      nextSp.val = sp.val + 2 +
        numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length +
        numBlocks B ((List.finRange L).filter (isRetOf succ inI)).length +
        numBlocks B L' ∧
      nextSp.val ≤ sp.val + 2 + 3 * numBlocks B L ∧
      sp.val + 2 ≤ nextSp.val ∧
      (emContractStep (W := W) (M := M) (B := B) hF8).Run
        (⟨L, hLW⟩, curBase, sp, prevSp, workBase) cfg
        (⟨L', by
          have : L' ≤ L := by
            exact survList_length_le succ inI
          omega⟩, nextSp) cfg' io ∧
      io ≤ 145 * sortIO M B L ∧
      StackFrame W B L succ w orig inI prevSp sp cfg'.disk ∧
      DiskSlice cfg'.disk B curBase.val
        (permArray W L' (survSucc succ hind)
          (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
          (fun i => orig (survEquiv succ inI i).val)) ∧
      (∀ a,
        (a < curBase.val ∨ curBase.val + numBlocks B L ≤ a) →
        (a < workBase.val ∨ workBase.val + 39 * numBlocks B L ≤ a) →
        (a < sp.val ∨ nextSp.val ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  obtain ⟨inI, cfg₁, io₁, hrun₁, hio₁, hind, hcard, hperm₁, hflag₁, hjump₁, hpres₁⟩ :=
    emContractPart1_run hB hF8 hW3 hLW h2LW hfpf hsumW hcurW hworkW hdisj_wc hwf hperm
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hframe₂, hcur₂, hpres₂⟩ :=
    emContractPart2_run hB hF8 (by omega) hLW h2LW hfpf hsumW horigW hind hworkW hspW
      hdisj_wc hdisj_ws hdisj_cs hwf₁ hperm₁ hflag₁ hjump₁
  have hL'_shrink : 4 * (survList succ inI).length ≤ 3 * L := by
    have h1 := survList_length_add_indep succ inI
    omega
  have h1 : ((List.finRange L).filter fun x => inI (succ x)).length ≤ L := by
    simpa using List.length_filter_le (fun x => inI (succ x)) (List.finRange L)
  have h2 : ((List.finRange L).filter (isRetOf succ inI)).length ≤ L := by
    simpa using List.length_filter_le (isRetOf succ inI) (List.finRange L)
  have h3 : (survList succ inI).length ≤ L := by
    exact survList_length_le succ inI
  have hnb1 := numBlocks_mono (B := B) h1
  have hnb2 := numBlocks_mono (B := B) h2
  have hnb3 := numBlocks_mono (B := B) h3
  refine ⟨inI, hind, _, cfg₂, io₁ + io₂, hL'_shrink, rfl, by dsimp only; omega,
    by dsimp only; omega, EMProg.run_comp hwf hrun₁ hrun₂, by omega, hframe₂, hcur₂,
    fun a haC haW haS => ?_⟩
  rw [hpres₂ a haC haW haS, hpres₁ a haW]

end Papers.arxiv_2210_13057
