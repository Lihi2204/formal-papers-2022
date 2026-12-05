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

public import Papers.arxiv_2210_13057.EMCycleRankContract

import Mathlib.Tactic.Ring

/-!
# Deterministic External-Memory Cycle Ranking (`emCycleRank`)

This module completes deterministic external-memory cycle ranking (`emCycleRank`, `emCycleRank_run`)
under `1 ≤ B` and `8 ≤ M / B` (zero tall-cache assumption), achieving `O(sort(L))` I/Os
(`≤ 1410 * sortIO M B L`) and `71 * numBlocks B L` scratch blocks:
- Contraction loop (`emCycleContractBody.loop`): repeatedly invokes `emContractStep` while `B < L`,
  pushing `StackFrame` records onto the disk stack in `[scrBase + 39 * Q, scrBase + 71 * Q)` as
  `L` shrinks geometrically (`4 * L' ≤ 3 * L`).
- Base case (`emCycleRankBase`): solves `L ≤ B` in `≤ 2` I/Os.
- Unwind loop (`emCycleUnwindBody.loop`): repeatedly invokes `emUnwindStep`, lifting the cycle
  ranking all the way back to the original permutation `succ : Fin L ≃ Fin L`.

This is the deterministic external-memory list/cycle-ranking engine underlying the Euler-tour
bipartiteness certifier (`lem_cycle`, Lemma 4 of `arXiv:2210.13057`).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Cycle-ranking loops & top-level program (`emCycleRank`) -/

private def emCycleContractBody {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) ⊕
        (Fin W × Fin W × Fin W × Fin W × Fin W)) :=
  let St := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let Out := Fin W × Fin W × Fin W × Fin W × Fin W
  let pDone : EMProg W M B St (St ⊕ Out) :=
    EMProg.pure fun (lF, curBase, _, prevSp, depth, workBase) =>
      Sum.inr (lF, curBase, prevSp, depth, workBase)
  let pStep : EMProg W M B St (St ⊕ Out) :=
    EMProg.pure (fun st : St =>
      let (lF, curBase, sp, prevSp, _, workBase) := st
      (st, (lF, curBase, sp, prevSp, workBase)))
    |>.comp (((emContractStep hF8).first St).comp
      (EMProg.pure fun ((_, curBase, sp, _, depth, workBase), (l'F, nextSp)) =>
        Sum.inl (l'F, curBase, nextSp, sp, finOfNat W (depth.val + 1), workBase)))
  (EMProg.pure fun st : St => if st.1.val ≤ B then Sum.inl st else Sum.inr st)
    |>.comp (EMProg.cond pDone pStep)

private def emCycleUnwindBody {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W) ⊕ Unit) :=
  let USt := Fin W × Fin W × Fin W × Fin W
  let pDone : EMProg W M B USt (USt ⊕ Unit) := EMProg.pure fun _ => Sum.inr ()
  let pStep : EMProg W M B USt (USt ⊕ Unit) :=
    EMProg.pure (fun (topSp, depth, curBase, workBase) =>
      ((depth, curBase, workBase), (topSp, curBase, workBase)))
    |>.comp (((emUnwindStep hF8).first (Fin W × Fin W × Fin W)).comp
      (EMProg.pure fun ((depth, curBase, workBase), prevSp) =>
        Sum.inl (prevSp, finOfNat W (depth.val - 1), curBase, workBase)))
  (EMProg.pure fun st : USt => if st.2.1.val = 0 then Sum.inl st else Sum.inr st)
    |>.comp (EMProg.cond pDone pStep)

/-- Deterministic external-memory cycle ranking: input `(L, inBase, outBase, scrBase)`.
Copies `permArray W L succ w orig` from `inBase` to `outBase`, contracts to `L ≤ B`, solves the
base case, and unwinds to write `cycleRankArray W L cid rank clen` to `outBase` in
`≤ 1410 * sortIO M B L` I/Os using `71 * numBlocks B L` scratch blocks at `scrBase`. -/
def emCycleRank {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
  let hF1 : 1 ≤ M / B := by omega
  let hF3 : 3 ≤ M / B := by omega
  let In := Fin W × Fin W × Fin W × Fin W
  let pCopy : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, inBase, outBase, _) := inp
      (inp, (inBase, finOfNat W (numBlocks B lF.val), outBase, ())))
    |>.comp (((emScanMap hF3 fun () e => ((), some e)).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let pContract : EMProg W M B In (Fin W × Fin W × Fin W × Fin W × Fin W) :=
    EMProg.pure (fun (lF, _, outBase, scrBase) =>
      let stackBase := finOfNat W (scrBase.val + 39 * numBlocks B lF.val)
      (lF, outBase, stackBase, stackBase, ⟨0, NeZero.pos W⟩, scrBase))
    |>.comp (emCycleContractBody hF8).loop
  let pBase : EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W)
      (Fin W × Fin W × Fin W × Fin W) :=
    EMProg.pure (fun (lBase, outBase, topSp, depth, scrBase) =>
      ((topSp, depth, outBase, scrBase), (lBase, outBase)))
    |>.comp (((emCycleRankBase hF1).first (Fin W × Fin W × Fin W × Fin W)).comp
      (EMProg.pure fun (ust, ()) => ust))
  pCopy.comp (pContract.comp (pBase.comp (emCycleUnwindBody hF8).loop))

/-! ### Geometric arithmetic helpers & linked stack invariant (`FrameChain`) -/

private theorem two_le_numBlocks_of_lt {B L : ℕ} (hB : 1 ≤ B) (hBL : B < L) :
    2 ≤ numBlocks B L := by
  by_contra hlt
  have hle : numBlocks B L ≤ 1 := by omega
  have h1 := le_numBlocks_mul (B := B) (N := L) hB
  have h2 : numBlocks B L * B ≤ 1 * B := Nat.mul_le_mul_right B hle
  omega

private theorem numBlocks_mul_B_le_two_mul {B L : ℕ} (hBL : B < L) :
    numBlocks B L * B ≤ 2 * L := by
  have h1 := numBlocks_mul_le_add_pred B L
  omega

private theorem sortIO_mul_B_le {M B L L₀ : ℕ} (hB : 1 ≤ B) (hBL : B < L) (hLL0 : L ≤ L₀) :
    sortIO M B L * B ≤ 2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by
  have hQ2 : 2 ≤ numBlocks B L := two_le_numBlocks_of_lt hB hBL
  have hscan : scanIO B L = numBlocks B L := scanIO_eq_numBlocks_of_pos (by omega)
  have hscan_le : scanIO B L ≤ scanIO B L₀ := scanIO_mono hLL0
  have hlog : Nat.log (M / B) (scanIO B L) + 1 ≤ Nat.log (M / B) (scanIO B L₀) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hscan_le) 1
  have hQB : numBlocks B L * B ≤ 2 * L := numBlocks_mul_B_le_two_mul hBL
  rw [sortIO_eq_mul_log]
  calc scanIO B L * (Nat.log (M / B) (scanIO B L) + 1) * B
      = (Nat.log (M / B) (scanIO B L) + 1) * (numBlocks B L * B) := by rw [hscan]; ring
    _ ≤ (Nat.log (M / B) (scanIO B L₀) + 1) * (2 * L) := Nat.mul_le_mul hlog hQB
    _ = 2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by ring

private theorem stepBlock_id_eq {W : ℕ} (xs : List (EMElem W)) :
    (stepBlock (fun () e => ((), some e)) () xs).2 = xs := by
  induction xs with
  | nil => simp [stepBlock_nil]
  | cons a tl ih => rw [stepBlock_cons]; simp [ih]

/-- Linked invariant of `depth` contraction `StackFrame`s stored in `[stackBase, spBound)` on
`disk`, with `spBound ≤ stackEnd` and accumulated level-size sum `sumL`. -/
private inductive FrameChain (W B L₀ : ℕ) [NeZero W]
    (succ₀ : Fin L₀ ≃ Fin L₀) (w₀ orig₀ : Fin L₀ → ℕ)
    (stackBase stackEnd : ℕ) :
    ℕ → Fin W → ℕ → ℕ → (L : ℕ) → (Fin L ≃ Fin L) → (Fin L → ℕ) → (Fin L → ℕ) →
      (ℕ → List (EMElem W)) → Prop where
  | nil (prevSp : Fin W) (disk : ℕ → List (EMElem W)) :
      FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
        0 prevSp stackBase 0 L₀ succ₀ w₀ orig₀ disk
  | cons {depth : ℕ} {prevSp sp : Fin W} {spBound sumL L : ℕ}
      {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ} {inI : Fin L → Bool}
      {disk : ℕ → List (EMElem W)} {nextSp : ℕ}
      (hfpf : ∀ x, succ x ≠ x)
      (hw_pos : ∀ x, 1 ≤ w x)
      (horig_inj : Function.Injective orig)
      (hsumW : Finset.univ.sum w < W)
      (horigW : ∀ x, orig x < W)
      (hBL : B < L) (hLL0 : L ≤ L₀)
      (hsp_ge : spBound ≤ sp.val)
      (hnext_ge :
        sp.val + 2 + numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length +
          numBlocks B ((List.finRange L).filter (isRetOf succ inI)).length +
          numBlocks B (survList succ inI).length ≤ nextSp)
      (hsp_end : sp.val + 2 + 3 * numBlocks B L ≤ stackEnd)
      (hnext_le : nextSp ≤ stackEnd)
      (hprev : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
        depth prevSp spBound sumL L succ w orig disk)
      (hframe : StackFrame W B L succ w orig inI prevSp sp disk) :
      FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
        (depth + 1) sp nextSp (sumL + L) (survList succ inI).length
        (survSucc succ hframe.hind)
        (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
        (fun i => orig (survEquiv succ inI i).val) disk

private theorem FrameChain.stackBase_le {W B L₀ : ℕ} [NeZero W]
    {succ₀ : Fin L₀ ≃ Fin L₀} {w₀ orig₀ : Fin L₀ → ℕ}
    {stackBase stackEnd depth : ℕ} {topSp : Fin W} {spBound sumL L : ℕ}
    {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ} {disk : ℕ → List (EMElem W)}
    (hc : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
      depth topSp spBound sumL L succ w orig disk) :
    stackBase ≤ spBound := by
  induction hc with
  | nil _ _ => exact le_rfl
  | cons _ _ _ _ _ _ _ hsp_ge hnext_ge _ _ _ _ ih => omega

private theorem FrameChain.spBound_le {W B L₀ : ℕ} [NeZero W]
    {succ₀ : Fin L₀ ≃ Fin L₀} {w₀ orig₀ : Fin L₀ → ℕ}
    {stackBase stackEnd depth : ℕ} {topSp : Fin W} {spBound sumL L : ℕ}
    {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ} {disk : ℕ → List (EMElem W)}
    (hsb_le : stackBase ≤ stackEnd)
    (hc : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
      depth topSp spBound sumL L succ w orig disk) :
    spBound ≤ stackEnd := by
  cases hc with
  | nil _ _ => exact hsb_le
  | cons _ _ _ _ _ _ _ _ _ _ hnext_le _ _ => exact hnext_le

private theorem FrameChain.frame_unchanged {W B L₀ : ℕ} [NeZero W]
    {succ₀ : Fin L₀ ≃ Fin L₀} {w₀ orig₀ : Fin L₀ → ℕ}
    {stackBase stackEnd depth : ℕ} {topSp : Fin W} {spBound sumL L : ℕ}
    {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ} {disk₁ disk₂ : ℕ → List (EMElem W)}
    (hc : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
      depth topSp spBound sumL L succ w orig disk₁)
    (heq : ∀ a, stackBase ≤ a → a < spBound → disk₂ a = disk₁ a) :
    FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
      depth topSp spBound sumL L succ w orig disk₂ := by
  induction hc with
  | nil prevSp _ => exact FrameChain.nil prevSp disk₂
  | cons hfpf hw_pos horig_inj hsumW horigW hBL hLL0 hsp_ge hnext_ge hsp_end hnext_le hprev
      hframe ih =>
      have hsb := hprev.stackBase_le
      refine FrameChain.cons hfpf hw_pos horig_inj hsumW horigW hBL hLL0 hsp_ge hnext_ge hsp_end
        hnext_le (ih fun a ha1 ha2 => heq a ha1 (by omega))
        (hframe.frame_unchanged fun a ha1 ha2 => heq a (by omega) (by omega))

/-! ### Contraction loop & unwind loop operational theorems -/

private theorem emCycleContractLoop_run {W M B L₀ : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    (hL0W : L₀ < W) (h2L0W : 2 * L₀ < W)
    {succ₀ : Fin L₀ ≃ Fin L₀} {w₀ orig₀ : Fin L₀ → ℕ}
    {curBase workBase : Fin W} {stackBase stackEnd : ℕ}
    (hcurW : curBase.val + numBlocks B L₀ < W)
    (hworkW : workBase.val + 39 * numBlocks B L₀ < W)
    (hstackW : stackEnd < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L₀ ≤ curBase.val ∨
      curBase.val + numBlocks B L₀ ≤ workBase.val)
    (hdisj_ws : workBase.val + 39 * numBlocks B L₀ ≤ stackBase)
    (hdisj_cs : curBase.val + numBlocks B L₀ ≤ stackBase ∨ stackEnd ≤ curBase.val) :
    ∀ (L : ℕ), L ≤ L₀ → ∀ (succ : Fin L ≃ Fin L), (∀ x, succ x ≠ x) →
      ∀ (w orig : Fin L → ℕ), (∀ x, 1 ≤ w x) → Function.Injective orig →
      Finset.univ.sum w < W → (∀ x, orig x < W) →
      ∀ (depth : ℕ) (hdepth : depth + L ≤ L₀)
      (sp prevSp : Fin W) (spBound sumL : ℕ),
      spBound ≤ sp.val → sp.val * B + 32 * L ≤ stackEnd * B →
      sumL + 4 * L ≤ 4 * L₀ →
      ∀ (cfg : EMConfig W (M / B)), cfg.WellFormed B →
      DiskSlice cfg.disk B curBase.val (permArray W L succ w orig) →
      FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
        depth prevSp spBound sumL L succ w orig cfg.disk →
      ∃ (Lbase depth' spBound' sumL' : ℕ) (hLbL0 : Lbase ≤ L₀) (hdep' : depth' ≤ L₀) (topSp : Fin W)
        (succB : Fin Lbase ≃ Fin Lbase) (wB origB : Fin Lbase → ℕ)
        (cfg' : EMConfig W (M / B)) (io : ℕ),
        Lbase ≤ B ∧ sumL' ≤ 4 * L₀ ∧
        (∀ x, 1 ≤ wB x) ∧ Function.Injective origB ∧
        Finset.univ.sum wB < W ∧ (∀ x, origB x < W) ∧
        (emCycleContractBody (W := W) (M := M) (B := B) hF8).loop.Run
          (⟨L, by omega⟩, curBase, sp, prevSp, ⟨depth, by omega⟩, workBase) cfg
          (⟨Lbase, by omega⟩, curBase, topSp, ⟨depth', by omega⟩, workBase) cfg' io ∧
        io * B ≤ 1160 * (Nat.log (M / B) (scanIO B L₀) + 1) * L ∧
        DiskSlice cfg'.disk B curBase.val (permArray W Lbase succB wB origB) ∧
        FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
          depth' topSp spBound' sumL' Lbase succB wB origB cfg'.disk ∧
        (∀ a,
          (a < curBase.val ∨ curBase.val + numBlocks B L₀ ≤ a) →
          (a < workBase.val ∨ workBase.val + 39 * numBlocks B L₀ ≤ a) →
          (a < stackBase ∨ stackEnd ≤ a) →
          cfg'.disk a = cfg.disk a) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro hLL0 succ hfpf w orig hw_pos horig_inj hsumW horigW depth hdepth sp prevSp spBound
        sumL hsp_ge hsp_budget hsumL cfg hwf hperm hchain
      let Q₀ := numBlocks B L₀
      let Q := numBlocks B L
      have hQ_le : Q ≤ Q₀ := numBlocks_mono hLL0
      by_cases hLB : L ≤ B
      · refine ⟨L, depth, spBound, sumL, hLL0, by omega, prevSp, succ, w, orig, cfg, 0,
          hLB, by omega, hw_pos, horig_inj, hsumW, horigW, ?_,
          by simp, hperm, hchain, fun _ _ _ _ => rfl⟩
        apply EMProg.run_loop_done
        dsimp only [emCycleContractBody]
        rw [← Nat.zero_add 0]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        simp only [hLB, ↓reduceIte]
        exact EMProg.run_cond_inl (EMProg.run_pure _ _ cfg)
      · have hBL : B < L := by omega
        have hQ2 : 2 ≤ Q := two_le_numBlocks_of_lt hB hBL
        have hQB : Q * B ≤ 2 * L := numBlocks_mul_B_le_two_mul hBL
        have hstepB : (2 + 3 * Q) * B ≤ 8 * L := by
          have h1 : 2 + 3 * Q ≤ 4 * Q := by omega
          calc (2 + 3 * Q) * B ≤ (4 * Q) * B := Nat.mul_le_mul_right B h1
            _ = 4 * (Q * B) := by ring
            _ ≤ 4 * (2 * L) := Nat.mul_le_mul_left 4 hQB
            _ = 8 * L := by ring
        have hsp_end : sp.val + 2 + 3 * Q ≤ stackEnd := by
          have hmul : (sp.val + 2 + 3 * Q) * B ≤ stackEnd * B := by
            calc (sp.val + 2 + 3 * Q) * B = sp.val * B + (2 + 3 * Q) * B := by ring
              _ ≤ sp.val * B + 8 * L := by omega
              _ ≤ sp.val * B + 32 * L := by omega
              _ ≤ stackEnd * B := hsp_budget
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have hsb_le : stackBase ≤ sp.val := hchain.stackBase_le.trans hsp_ge
        obtain ⟨inI, hind, nextSp, cfg₁, io₁, hL'_shrink, hnext_eq, hnext_le_sp, hsp_le_next,
            hrun₁, hio₁, hframe₁, hcur₁, hpres₁⟩ :=
          emContractStep_run hB hF8 hW3 (by omega : L < W) (by omega : 2 * L < W) hfpf hsumW horigW
            (curBase := curBase) (sp := sp) (prevSp := prevSp) (workBase := workBase)
            (by omega) (by omega) (by omega)
            (by rcases hdisj_wc with h | h <;> [left; right] <;> omega)
            (Or.inl (by omega))
            (by rcases hdisj_cs with h | h <;> [left; right] <;> omega)
            hwf hperm
        have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
        let L' := (survList succ inI).length
        have hL'_lt : L' < L := by omega
        have hL'_le_L0 : L' ≤ L₀ := by omega
        have hnext_le_end : nextSp.val ≤ stackEnd := by omega
        have hnext_budget : nextSp.val * B + 32 * L' ≤ stackEnd * B := by
          have h1 : nextSp.val * B ≤ (sp.val + 2 + 3 * Q) * B :=
            Nat.mul_le_mul_right B hnext_le_sp
          have h2 : (sp.val + 2 + 3 * Q) * B = sp.val * B + (2 + 3 * Q) * B := by ring
          omega
        have hfpf' : ∀ i : Fin L', survSucc succ hind i ≠ i := survSucc_fpf succ hind
        have hw_pos' : ∀ i : Fin L', 1 ≤ wJumpOf succ w inI (survEquiv succ inI i).val := fun i =>
          by
            rw [wJumpOf_eq_ite]
            split_ifs
            · have := hw_pos (survEquiv succ inI i).val; omega
            · exact hw_pos _
        have horig_inj' : Function.Injective (fun i : Fin L' => orig (survEquiv succ inI i).val) :=
          fun i j h => (survEquiv succ inI).injective (Subtype.ext (horig_inj h))
        have hsumW' : Finset.univ.sum
            (fun i : Fin L' => wJumpOf succ w inI (survEquiv succ inI i).val) < W :=
          lt_of_le_of_lt (wJump_sum_le (succ := succ) (w := w) (inI := inI)) hsumW
        have horigW' : ∀ i : Fin L', orig (survEquiv succ inI i).val < W := fun i => horigW _
        have hchain_prev₁ : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
            depth prevSp spBound sumL L succ w orig cfg₁.disk :=
          hchain.frame_unchanged fun a ha1 ha2 => hpres₁ a
            (by rcases hdisj_cs with h | h <;> [right; left] <;> omega)
            (Or.inr (by omega))
            (Or.inl (by omega))
        have hchain₁ : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
            (depth + 1) sp nextSp.val (sumL + L) L' (survSucc succ hind)
            (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
            (fun i => orig (survEquiv succ inI i).val) cfg₁.disk :=
          FrameChain.cons hfpf hw_pos horig_inj hsumW horigW hBL hLL0 hsp_ge
            (le_of_eq hnext_eq.symm) hsp_end hnext_le_end hchain_prev₁ hframe₁
        obtain ⟨Lbase, depth', spBound', sumL', hLbL0, hdep', topSp, succB, wB, origB, cfg₂, io₂,
            hLbB, hsumL', hwB, hoB, hsWB, hoWB, hrun₂, hio₂, hcur₂, hchain₂, hpres₂⟩ :=
          ih L' hL'_lt hL'_le_L0 (survSucc succ hind) hfpf'
            (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
            (fun i => orig (survEquiv succ inI i).val) hw_pos' horig_inj' hsumW' horigW'
            (depth + 1) (by omega) nextSp sp nextSp.val (sumL + L) le_rfl hnext_budget
            (by omega) cfg₁ hwf₁ hcur₁ hchain₁
        have hio_tot : (io₁ + io₂) * B ≤ 1160 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by
          have h1 : io₁ * B ≤ 145 * (sortIO M B L * B) := by
            have := Nat.mul_le_mul_right B hio₁; linarith
          have h2 : sortIO M B L * B ≤ 2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L :=
            sortIO_mul_B_le hB hBL hLL0
          have h3 : io₁ * B ≤ 290 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by
            calc io₁ * B ≤ 145 * (sortIO M B L * B) := h1
              _ ≤ 145 * (2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L) :=
                  Nat.mul_le_mul_left 145 h2
              _ = 290 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by ring
          have h4 : (io₁ + io₂) * B = io₁ * B + io₂ * B := by ring
          have h5 : 290 * (Nat.log (M / B) (scanIO B L₀) + 1) * L +
              1160 * (Nat.log (M / B) (scanIO B L₀) + 1) * L' =
              290 * (Nat.log (M / B) (scanIO B L₀) + 1) * (L + 4 * L') := by ring
          have h6 : 290 * (Nat.log (M / B) (scanIO B L₀) + 1) * (L + 4 * L') ≤
              290 * (Nat.log (M / B) (scanIO B L₀) + 1) * (4 * L) :=
            Nat.mul_le_mul_left _ (by omega)
          have h7 : 290 * (Nat.log (M / B) (scanIO B L₀) + 1) * (4 * L) =
              1160 * (Nat.log (M / B) (scanIO B L₀) + 1) * L := by ring
          omega
        have hstep_body : (emCycleContractBody (W := W) (M := M) (B := B) hF8).Run
            (⟨L, by omega⟩, curBase, sp, prevSp, ⟨depth, by omega⟩, workBase) cfg
            (Sum.inl (⟨L', by omega⟩, curBase, nextSp, sp, ⟨depth + 1, by omega⟩, workBase))
            cfg₁ io₁ := by
          dsimp only [emCycleContractBody]
          rw [← Nat.zero_add io₁]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [show ¬ (L ≤ B) from hLB, ↓reduceIte]
          apply EMProg.run_cond_inr
          rw [← Nat.zero_add io₁]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          have hfn_d : finOfNat W (depth + 1) = ⟨depth + 1, by omega⟩ :=
            Fin.ext (finOfNat_val (by omega))
          rw [← Nat.add_zero io₁]
          refine EMProg.run_comp hwf (EMProg.run_first _ hrun₁) ?_
          rw [← hfn_d]
          exact EMProg.run_pure _ _ cfg₁
        refine ⟨Lbase, depth', spBound', sumL', hLbL0, hdep', topSp, succB, wB, origB, cfg₂,
          io₁ + io₂, hLbB, hsumL', hwB, hoB, hsWB, hoWB,
          EMProg.run_loop_step hwf hstep_body hrun₂, hio_tot, hcur₂, hchain₂,
          fun a haC haW haS => ?_⟩
        rw [hpres₂ a haC haW haS, hpres₁ a
          (by rcases haC with h | h <;> [left; right] <;> omega)
          (by rcases haW with h | h <;> [left; right] <;> omega)
          (by rcases haS with h | h <;> [left; right] <;> omega)]

private theorem emCycleUnwindLoop_run {W M B L₀ : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hL0W : L₀ < W) (h2L0W : 2 * L₀ < W)
    {succ₀ : Fin L₀ ≃ Fin L₀} {w₀ orig₀ : Fin L₀ → ℕ}
    {curBase workBase : Fin W} {stackBase stackEnd : ℕ}
    (hworkW : workBase.val + 39 * numBlocks B L₀ < W)
    (hstackW : stackEnd < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L₀ ≤ curBase.val ∨
      curBase.val + numBlocks B L₀ ≤ workBase.val)
    (hdisj_ws : workBase.val + 39 * numBlocks B L₀ ≤ stackBase)
    (hdisj_cs : curBase.val + numBlocks B L₀ ≤ stackBase ∨ stackEnd ≤ curBase.val) :
    ∀ {depth : ℕ} {topSp : Fin W} {spBound sumL L : ℕ}
      {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ}
      {cfg : EMConfig W (M / B)},
      FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
        depth topSp spBound sumL L succ w orig cfg.disk →
      ∀ (hdepth : depth ≤ L₀), cfg.WellFormed B →
      ∀ {cid rank clen : Fin L → ℕ},
        IsCycleRanking succ w orig cid rank clen →
        DiskSlice cfg.disk B curBase.val (cycleRankArray W L cid rank clen) →
      ∃ (cid₀ rank₀ clen₀ : Fin L₀ → ℕ) (cfg' : EMConfig W (M / B)) (io : ℕ),
        IsCycleRanking succ₀ w₀ orig₀ cid₀ rank₀ clen₀ ∧
        (emCycleUnwindBody (W := W) (M := M) (B := B) hF8).loop.Run
          (topSp, ⟨depth, by omega⟩, curBase, workBase) cfg () cfg' io ∧
        io * B ≤ 60 * (Nat.log (M / B) (scanIO B L₀) + 1) * sumL ∧
        DiskSlice cfg'.disk B curBase.val (cycleRankArray W L₀ cid₀ rank₀ clen₀) ∧
        (∀ a,
          (a < curBase.val ∨ curBase.val + numBlocks B L₀ ≤ a) →
          (a < workBase.val ∨ workBase.val + 39 * numBlocks B L₀ ≤ a) →
          cfg'.disk a = cfg.disk a) := by
  intro depth
  induction depth with
  | zero =>
      intro topSp spBound sumL L succ w orig cfg hchain _ hwf cid rank clen hcr hcur
      cases hchain with
      | nil prevSp _ =>
          refine ⟨cid, rank, clen, cfg, 0, hcr, ?_, by simp, hcur, fun _ _ _ => rfl⟩
          apply EMProg.run_loop_done
          dsimp only [emCycleUnwindBody]
          exact EMProg.run_comp (io₁ := 0) (io₂ := 0) hwf (EMProg.run_pure _ _ cfg)
            (by simp only [↓reduceIte]; exact EMProg.run_cond_inl (EMProg.run_pure _ _ cfg))
  | succ depth ih =>
      intro topSp spBound sumL L succ w orig cfg hchain hdepth hwf cid' rank' clen' hcr' hcur'
      cases hchain with
      | cons hfpf hw_pos horig_inj hsumW horigW hBL hLL0 hsp_ge hnext_ge hsp_end hnext_le hprev
          hframe =>
          rename_i prevSp spBound_p sumL_p L_p succ_p w_p orig_p inI
          have hQ_le : numBlocks B L_p ≤ numBlocks B L₀ := numBlocks_mono hLL0
          have hsb_le : stackBase ≤ topSp.val := hprev.stackBase_le.trans hsp_ge
          obtain ⟨cid, rank, clen, cfg₁, io₁, hcr₁, hrun₁, hio₁, hcur₁, hpres₁⟩ :=
            emUnwindStep_run hB hF8 (by omega : L_p < W) (by omega : 2 * L_p < W) hfpf hw_pos
              horig_inj hsumW horigW (workBase := workBase) hwf hframe hcr' hcur'
              (by omega) (by omega)
              (by rcases hdisj_wc with h | h <;> [left; right] <;> omega)
              (Or.inl (by omega))
          have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
          have hprev₁ : FrameChain W B L₀ succ₀ w₀ orig₀ stackBase stackEnd
              depth prevSp spBound_p sumL_p L_p succ_p w_p orig_p cfg₁.disk :=
            hprev.frame_unchanged fun a ha1 ha2 => hpres₁ a
              (by rcases hdisj_cs with h | h <;> [right; left] <;> omega)
              (Or.inr (by omega))
          obtain ⟨cid₀, rank₀, clen₀, cfg₂, io₂, hcr₀, hrun₂, hio₂, hcur₂, hpres₂⟩ :=
            ih hprev₁ (by omega) hwf₁ hcr₁ hcur₁
          have hio_tot : (io₁ + io₂) * B ≤
              60 * (Nat.log (M / B) (scanIO B L₀) + 1) * (sumL_p + L_p) := by
            have h1 : io₁ * B ≤ 30 * (sortIO M B L_p * B) := by
              have := Nat.mul_le_mul_right B hio₁; linarith
            have h2 : sortIO M B L_p * B ≤ 2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L_p :=
              sortIO_mul_B_le hB hBL hLL0
            have h3 : io₁ * B ≤ 60 * (Nat.log (M / B) (scanIO B L₀) + 1) * L_p := by
              calc io₁ * B ≤ 30 * (sortIO M B L_p * B) := h1
                _ ≤ 30 * (2 * (Nat.log (M / B) (scanIO B L₀) + 1) * L_p) :=
                    Nat.mul_le_mul_left 30 h2
                _ = 60 * (Nat.log (M / B) (scanIO B L₀) + 1) * L_p := by ring
            have h4 : (io₁ + io₂) * B = io₁ * B + io₂ * B := by ring
            have h5 : 60 * (Nat.log (M / B) (scanIO B L₀) + 1) * (sumL_p + L_p) =
                60 * (Nat.log (M / B) (scanIO B L₀) + 1) * sumL_p +
                60 * (Nat.log (M / B) (scanIO B L₀) + 1) * L_p := by ring
            omega
          have hstep_body : (emCycleUnwindBody (W := W) (M := M) (B := B) hF8).Run
              (topSp, ⟨depth + 1, by omega⟩, curBase, workBase) cfg
              (Sum.inl (prevSp, ⟨depth, by omega⟩, curBase, workBase)) cfg₁ io₁ := by
            dsimp only [emCycleUnwindBody]
            rw [← Nat.zero_add io₁]
            refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            apply EMProg.run_cond_inr
            rw [← Nat.zero_add io₁]
            refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
            have hfn_d : finOfNat W (depth + 1 - 1) = ⟨depth, by omega⟩ := by
              simp only [Nat.add_sub_cancel]; exact Fin.ext (finOfNat_val (by omega))
            rw [← Nat.add_zero io₁]
            refine EMProg.run_comp hwf (EMProg.run_first _ hrun₁) ?_
            dsimp only
            rw [← hfn_d]
            exact EMProg.run_pure _ _ cfg₁
          refine ⟨cid₀, rank₀, clen₀, cfg₂, io₁ + io₂, hcr₀,
            EMProg.run_loop_step hwf hstep_body hrun₂, hio_tot, hcur₂, fun a haC haW => ?_⟩
          rw [hpres₂ a haC haW, hpres₁ a
            (by rcases haC with h | h <;> [left; right] <;> omega)
            (by rcases haW with h | h <;> [left; right] <;> omega)]

/-! ### Top-level operational theorem (`emCycleRank_run`) -/

/-- **Deterministic External-Memory Cycle Ranking Theorem (`emCycleRank_run`)**:
Given any fixed-point-free permutation `succ : Fin L ≃ Fin L` with positive weights `w`
(`∑ w < W`) and injective original labels `orig` (`orig x < W`) stored as `permArray W L succ w
orig` at `inBase`, `emCycleRank` writes a valid `cycleRankArray W L cid rank clen`
(`IsCycleRanking succ w orig cid rank clen`) to `outBase` in `≤ 1410 * sortIO M B L` I/Os using
`71 * numBlocks B L` scratch blocks at `scrBase` under `1 ≤ B` and `8 ≤ M / B` (zero tall-cache
assumption). -/
theorem emCycleRank_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W)
    {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hw_pos : ∀ x, 1 ≤ w x) (horig_inj : Function.Injective orig)
    (hsumW : Finset.univ.sum w < W) (horigW : ∀ x, orig x < W)
    {inBase outBase scrBase : Fin W}
    (houtW : outBase.val + numBlocks B L < W)
    (hscrW : scrBase.val + 71 * numBlocks B L < W)
    (hdisj_io : outBase.val + numBlocks B L ≤ inBase.val ∨
      inBase.val + numBlocks B L ≤ outBase.val)
    (hdisj_so : scrBase.val + 71 * numBlocks B L ≤ outBase.val ∨
      outBase.val + numBlocks B L ≤ scrBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B inBase.val (permArray W L succ w orig)) :
    ∃ (cid rank clen : Fin L → ℕ) (cfg' : EMConfig W (M / B)) (io : ℕ),
      IsCycleRanking succ w orig cid rank clen ∧
      (emCycleRank (W := W) (M := M) (B := B) hF8).Run
        (⟨L, hLW⟩, inBase, outBase, scrBase) cfg () cfg' io ∧
      io ≤ 1410 * sortIO M B L ∧
      DiskSlice cfg'.disk B outBase.val (cycleRankArray W L cid rank clen) ∧
      (∀ a,
        (a < outBase.val ∨ outBase.val + numBlocks B L ≤ a) →
        (a < scrBase.val ∨ scrBase.val + 71 * numBlocks B L ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  let Q := numBlocks B L
  let lF : Fin W := ⟨L, hLW⟩
  let qF : Fin W := ⟨Q, by have := numBlocks_le_self (B := B) (N := L) hB; omega⟩
  let stackBase : ℕ := scrBase.val + 39 * Q
  let stackEnd : ℕ := scrBase.val + 71 * Q
  let stackBaseF : Fin W := ⟨stackBase, by dsimp only [stackBase]; omega⟩
  have hfn_q : finOfNat W Q = qF :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := L) hB; omega))
  have hfn_sb : finOfNat W (scrBase.val + 39 * Q) = stackBaseF :=
    Fin.ext (finOfNat_val (by omega))
  -- Step 1: Copy inBase -> outBase
  let idFn : Unit → EMElem W → Unit × Option (EMElem W) := fun () e => ((), some e)
  obtain ⟨cfg₁, hmap₁, hds₁, hpres₁⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) idFn (inBase := inBase) (outBase := outBase)
      (xs := permArray W L succ w orig) (by rw [permArray_length]; exact hLW)
      (by rw [permArray_length]; exact hdisj_io)
      () cfg hwf hperm
  have hwf₁ : cfg₁.WellFormed B := hmap₁.wellFormed hwf
  rw [stepBlock_id_eq] at hds₁ hpres₁
  -- Step 2: Contraction loop
  have hbudget0 : stackBaseF.val * B + 32 * L ≤ stackEnd * B := by
    have hL_le : L ≤ Q * B := le_numBlocks_mul hB
    have h1 : stackEnd * B = stackBaseF.val * B + 32 * (Q * B) := by
      dsimp only [stackEnd, stackBaseF, stackBase]; ring
    omega
  obtain ⟨Lbase, depth', spBound', sumL', hLbL0, hdep', topSp, succB, wB, origB, cfg₂, ioC,
      hLbB, hsumL', hwB, hoB, hsWB, hoWB, hrunC, hioC, hcur₂, hchain₂, hpresC⟩ :=
    emCycleContractLoop_run hB hF8 hW3 hLW h2LW (succ₀ := succ) (w₀ := w) (orig₀ := orig)
      (curBase := outBase) (workBase := scrBase) (stackBase := stackBase) (stackEnd := stackEnd)
      houtW (by omega) (by dsimp only [stackEnd]; omega)
      (by rcases hdisj_so with h | h <;> [left; right] <;> omega)
      (by dsimp only [stackBase]; omega)
      (by dsimp only [stackBase, stackEnd]; rcases hdisj_so with h | h <;> [right; left] <;> omega)
      L le_rfl succ hfpf w orig hw_pos horig_inj hsumW horigW
      0 (by omega) stackBaseF stackBaseF stackBase 0 le_rfl hbudget0 (by omega)
      cfg₁ hwf₁ hds₁ (FrameChain.nil stackBaseF cfg₁.disk)
  have hwf₂ : cfg₂.WellFormed B := hrunC.wellFormed hwf₁
  -- Step 3: Base case (Lbase ≤ B)
  have hwB_lt : ∀ x : Fin Lbase, wB x < W := fun x =>
    lt_of_le_of_lt (Finset.single_le_sum (f := wB) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      hsWB
  obtain ⟨cidB, rankB, clenB, cfg₃, ioB, hcrB, hrunB, hioB, hcur₃, hpresB⟩ :=
    emCycleRankBase_run hB (by omega : 1 ≤ M / B) (by omega : Lbase < W) hLbB hwB hoB hwB_lt hoWB
      hwf₂ hcur₂
  have hwf₃ : cfg₃.WellFormed B := hrunB.wellFormed hwf₂
  have hsb_end : stackBase ≤ stackEnd := by dsimp only [stackBase, stackEnd]; omega
  have hspB_le : spBound' ≤ stackEnd := hchain₂.spBound_le hsb_end
  have hchain₃ : FrameChain W B L succ w orig stackBase stackEnd
      depth' topSp spBound' sumL' Lbase succB wB origB cfg₃.disk :=
    hchain₂.frame_unchanged fun a ha1 ha2 => hpresB a (by
      have hnbB : numBlocks B Lbase ≤ Q := numBlocks_mono hLbL0
      dsimp only [stackBase, stackEnd] at ha1 ha2
      rcases hdisj_so with h | h <;> [left; right] <;> omega)
  -- Step 4: Unwind loop
  obtain ⟨cid₀, rank₀, clen₀, cfg₄, ioU, hcr₀, hrunU, hioU, hcur₄, hpresU⟩ :=
    emCycleUnwindLoop_run hB hF8 hLW h2LW (curBase := outBase) (workBase := scrBase)
      (stackBase := stackBase) (stackEnd := stackEnd)
      (by omega) (by dsimp only [stackEnd]; omega)
      (by rcases hdisj_so with h | h <;> [left; right] <;> omega)
      (by dsimp only [stackBase]; omega)
      (by dsimp only [stackBase, stackEnd]; rcases hdisj_so with h | h <;> [right; left] <;> omega)
      hchain₃ hdep' hwf₃ hcrB hcur₃
  -- Final I/O bound
  have hio_total : (Q + Q) + (ioC + (ioB + ioU)) ≤ 1410 * sortIO M B L := by
    have hQ_le_sort : Q ≤ sortIO M B L :=
      (numBlocks_le_scanIO B L).trans
        (by exact scanIO_le_sortIO _ _ _)
    have h1_le_sort : 1 ≤ sortIO M B L := one_le_sortIO M B L
    have hQB : L ≤ scanIO B L * B :=
      (le_numBlocks_mul hB).trans (Nat.mul_le_mul_right B (numBlocks_le_scanIO B L))
    have hC_B : ioC * B ≤ 1160 * sortIO M B L * B := by
      calc ioC * B ≤ 1160 * (Nat.log (M / B) (scanIO B L) + 1) * L := hioC
        _ ≤ 1160 * (Nat.log (M / B) (scanIO B L) + 1) * (scanIO B L * B) :=
            Nat.mul_le_mul_left _ hQB
        _ = 1160 * sortIO M B L * B := by rw [sortIO_eq_mul_log]; ring
    have hU_B : ioU * B ≤ 240 * sortIO M B L * B := by
      calc ioU * B ≤ 60 * (Nat.log (M / B) (scanIO B L) + 1) * sumL' := hioU
        _ ≤ 60 * (Nat.log (M / B) (scanIO B L) + 1) * (4 * L) := Nat.mul_le_mul_left _ hsumL'
        _ = 240 * (Nat.log (M / B) (scanIO B L) + 1) * L := by ring
        _ ≤ 240 * (Nat.log (M / B) (scanIO B L) + 1) * (scanIO B L * B) :=
            Nat.mul_le_mul_left _ hQB
        _ = 240 * sortIO M B L * B := by rw [sortIO_eq_mul_log]; ring
    have hioC_le : ioC ≤ 1160 * sortIO M B L := Nat.le_of_mul_le_mul_right hC_B (by omega)
    have hioU_le : ioU ≤ 240 * sortIO M B L := Nat.le_of_mul_le_mul_right hU_B (by omega)
    omega
  -- Assemble EMProg.Run for emCycleRank
  let inp : Fin W × Fin W × Fin W × Fin W := (lF, inBase, outBase, scrBase)
  have hmap₁' : (emScanMap (by omega : 3 ≤ M / B) idFn).Run (inBase, qF, outBase, ()) cfg
      ((), lF) cfg₁ (Q + Q) := by
    have hl : (stepBlock idFn () (permArray W L succ w orig)).2.length = L := by
      rw [stepBlock_id_eq, permArray_length]
    simpa only [permArray_length, hl, qF, Q, lF] using hmap₁
  refine ⟨cid₀, rank₀, clen₀, cfg₄, (Q + Q) + (ioC + (ioB + ioU)), hcr₀, ?_, hio_total, hcur₄,
    fun a haO haS => ?_⟩
  · dsimp only [emCycleRank]
    refine EMProg.run_comp (c := inp) (cfg₁ := cfg₁) hwf ?_ ?_
    · rw [← Nat.zero_add (Q + Q)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      dsimp only [inp, lF]; rw [hfn_q, ← Nat.add_zero (Q + Q)]
      exact EMProg.run_comp hwf (EMProg.run_first _ hmap₁') (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp
        (c := (⟨Lbase, by omega⟩, outBase, topSp, ⟨depth', by omega⟩, scrBase))
        (cfg₁ := cfg₂) hwf₁ ?_ ?_
      · rw [← Nat.zero_add ioC]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        dsimp only [inp, lF]; rw [hfn_sb]
        exact hrunC
      · refine EMProg.run_comp (c := (topSp, ⟨depth', by omega⟩, outBase, scrBase))
          (cfg₁ := cfg₃) hwf₂ ?_ hrunU
        rw [← Nat.zero_add ioB]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        rw [← Nat.add_zero ioB]
        exact EMProg.run_comp hwf₂ (EMProg.run_first _ hrunB) (EMProg.run_pure _ _ cfg₃)
  · have hnbB : numBlocks B Lbase ≤ Q := numBlocks_mono hLbL0
    rw [hpresU a haO (by rcases haS with h | h <;> [left; right] <;> omega),
      hpresB a (by rcases haO with h | h <;> [left; right] <;> omega),
      hpresC a haO (by rcases haS with h | h <;> [left; right] <;> omega)
        (by dsimp only [stackBase, stackEnd]; rcases haS with h | h <;> [left; right] <;> omega),
      hpres₁ a (by rw [permArray_length]; exact haO)]

end Papers.arxiv_2210_13057
