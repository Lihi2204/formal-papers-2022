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

public import Papers.arxiv_2210_13057.EMModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming External-Memory Disk-Slice Reversal

This module implements `emReverse`, reversing a contiguous `DiskSlice` into a disjoint output slice
in exact `2 * numBlocks B N` I/Os using 3 RAM frames (`3 ≤ M / B`).
-/

public section

namespace Papers.arxiv_2210_13057

/-- Control state for reversing a `DiskSlice` from `inBase` into a disjoint `outBase` using
3 RAM frames (`3 ≤ M / B`). -/
@[ext]
structure RevCtrl (W : ℕ) where
  /-- Execution phase (`0` load last block, `1` reverse into output buffer, `2` write, `3` halt). -/
  phase : Fin 4
  /-- Disk base block address of the input slice. -/
  inBase : Fin W
  /-- Number of input blocks remaining to read in reverse order. -/
  remBlks : Fin W
  /-- Disk base block address of the output slice. -/
  outBase : Fin W
  /-- Number of output blocks already written. -/
  outIdx : Fin W

instance instBoundedCtrlRev (W : ℕ) : BoundedCtrl W (RevCtrl W) where
  numStates := 4
  numRegs := 4
  enc :=
    let T := Fin 4 × (Fin W × Fin W × Fin W × Fin W)
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 4 := by
      change 4 * (1 * (1 * (1 * 1))) = 4; rfl
    have hnr : BoundedCtrl.numRegs W T = 4 := by
      change 0 + (1 + (1 + (1 + 1))) = 4; rfl
    ⟨fun c =>
      let p := e (c.phase, (c.inBase, c.remBlks, c.outBase, c.outIdx))
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.inBase, c₁.remBlks, c₁.outBase, c₁.outIdx))).1 =
          (e (c₂.phase, (c₂.inBase, c₂.remBlks, c₂.outBase, c₂.outIdx))).1 :=
        Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.inBase, c₁.remBlks, c₁.outBase, c₁.outIdx))).2 =
          (e (c₂.phase, (c₂.inBase, c₂.remBlks, c₂.outBase, c₂.outIdx))).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3, h4, h5⟩
      cases c₁; cases c₂; simp_all⟩

/-- Core of `emReverse`: reads blocks from `inBase` in reverse order, reverses each block in RAM,
re-packs into `B`-element blocks, and writes to `outBase`. -/
def emReverseCore {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W) Unit where
  Ctrl := RevCtrl W
  init inp :=
    let inBase := inp.1; let len := inp.2.1; let outBase := inp.2.2
    ⟨0, inBase, finOfNat W (numBlocks B len.val), outBase, ⟨0, NeZero.pos W⟩⟩
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let f1 : Fin (M / B) := ⟨1, by omega⟩
    let f2 : Fin (M / B) := ⟨2, by omega⟩
    match c.phase.val with
    | 0 =>
        if c.remBlks.val = 0 then
          if (frames f1).isEmpty then .halt ()
          else .write (c.outBase.val + c.outIdx.val) f1
            ⟨3, c.inBase, c.remBlks, c.outBase, c.outIdx⟩
        else
          .read (c.inBase.val + (c.remBlks.val - 1)) f0
            ⟨1, c.inBase, c.remBlks, c.outBase, c.outIdx⟩
    | 1 =>
        let piece := (frames f0).reverse
        let buf := frames f1 ++ piece
        if B ≤ buf.length then
          .internal
            ⟨2, c.inBase, finOfNat W (c.remBlks.val - 1), c.outBase, c.outIdx⟩
            (updateAt (updateAt frames f2 (buf.take B)) f1 (buf.drop B))
        else
          .internal
            ⟨0, c.inBase, finOfNat W (c.remBlks.val - 1), c.outBase, c.outIdx⟩
            (updateAt frames f1 buf)
    | 2 =>
        .write (c.outBase.val + c.outIdx.val) f2
          ⟨0, c.inBase, c.remBlks, c.outBase, finOfNat W (c.outIdx.val + 1)⟩
    | _ => .halt ()

/-- Clean wrapper for `emReverseCore` clearing frame `1` first. -/
def emReverse {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W) Unit :=
  let clearF1 : EMProg W M B (Fin W × Fin W × Fin W) (Fin W × Fin W × Fin W) :=
    { Ctrl := Bool × (Fin W × Fin W × Fin W)
      init x := (false, x)
      step
        | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
        | (true, x), _ => .halt x }
  clearF1.comp (emReverseCore hF)

private theorem emReverseCore_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {remBlks : ℕ} (hrem_le : remBlks ≤ numBlocks B xs.length)
    (emitted : List (EMElem W))
    (hem_eq : emitted = (xs.drop (remBlks * B)).reverse)
    (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs)
    (hbuf_eq : cfg.frames ⟨1, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    ∃ cfg',
      EMExecFrom (emReverseCore (W := W) (M := M) (B := B) hF)
        (⟨0, inBase, ⟨remBlks, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          outBase, ⟨emitted.length / B, by
            have := Nat.div_le_self emitted.length B
            have : emitted.length ≤ xs.length := by rw [hem_eq]; simp
            omega⟩⟩, cfg)
        ((), cfg')
        (remBlks + (numBlocks B xs.length - emitted.length / B)) ∧
      DiskSlice cfg'.disk B outBase.val xs.reverse ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  induction remBlks generalizing emitted cfg with
  | zero =>
      have hem_rev : emitted = xs.reverse := by simpa using hem_eq
      have hlen_eq : emitted.length = xs.length := by rw [hem_rev, List.length_reverse]
      by_cases hmod0 : emitted.length % B = 0
      · have hdiv_eq : numBlocks B xs.length = emitted.length / B := by
          rw [← hlen_eq]; exact numBlocks_of_mod_zero hB hmod0
        have hbuf_nil : cfg.frames ⟨1, by omega⟩ = [] := by
          rw [hbuf_eq]; apply List.drop_eq_nil_of_le
          have hd := Nat.div_add_mod emitted.length B
          have hc := Nat.mul_comm B (emitted.length / B)
          omega
        refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
        · rw [show 0 + (numBlocks B xs.length - emitted.length / B) = 0 by omega]
          exact EMExecFrom.halt (by simp [emReverseCore, hbuf_nil])
        · intro j hj
          rw [List.length_reverse, hdiv_eq] at hj
          rw [← hem_rev]; exact hfull j hj
      · have hpos : 0 < emitted.length % B := Nat.pos_of_ne_zero hmod0
        have hdiv_eq : numBlocks B xs.length = emitted.length / B + 1 := by
          rw [← hlen_eq]; exact numBlocks_of_mod_pos hB hpos
        have hbuf_ne : (cfg.frames ⟨1, by omega⟩).isEmpty = false := by
          rw [hbuf_eq, List.isEmpty_eq_false_iff_exists_mem]
          have hlt : emitted.length / B * B < emitted.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            omega
          exact List.exists_mem_of_length_pos (by simp only [List.length_drop]; omega)
        let disk' := updateAt cfg.disk (outBase.val + emitted.length / B) (cfg.frames ⟨1, by omega⟩)
        refine ⟨⟨cfg.frames, disk'⟩, ?_, ?_, ?_⟩
        · rw [show 0 + (numBlocks B xs.length - emitted.length / B) = 1 by omega]
          have hwr : (emReverseCore (W := W) (M := M) (B := B) hF).step
              ⟨0, inBase, ⟨0, NeZero.pos W⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
              cfg.frames =
              .write (outBase.val + emitted.length / B) ⟨1, by omega⟩
                ⟨3, inBase, ⟨0, NeZero.pos W⟩, outBase,
                  ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩ := by
            simp [emReverseCore, hbuf_ne]
          simpa using EMExecFrom.of_write hwr (EMExecFrom.halt (by simp [emReverseCore]))
        · intro j hj
          rw [List.length_reverse, hdiv_eq] at hj
          rw [← hem_rev]
          by_cases hjeq : j = emitted.length / B
          · subst hjeq; simp only [disk', updateAt_self, hbuf_eq]
            have hle : (emitted.drop (emitted.length / B * B)).length ≤ B := by
              simp only [List.length_drop]
              have hd := Nat.div_add_mod emitted.length B
              have hlt := Nat.mod_lt emitted.length hB
              have hc := Nat.mul_comm B (emitted.length / B)
              omega
            exact (List.take_of_length_le hle).symm
          · have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
            simp only [disk', updateAt_of_ne _ _ hne]
            exact hfull j (by omega)
        · intro a ha
          rw [hdiv_eq] at ha
          have hne : a ≠ outBase.val + emitted.length / B := by
            rcases ha with ha | ha
            · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) ha)
          simp [disk', hne]
  | succ r ih =>
      have hr_lt : r < numBlocks B xs.length := by omega
      have hblk := hslice r hr_lt
      let f0 : Fin (M / B) := ⟨0, by omega⟩
      let f1 : Fin (M / B) := ⟨1, by omega⟩
      let f2 : Fin (M / B) := ⟨2, by omega⟩
      have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
      have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
      let frames₁ := updateAt cfg.frames f0 (cfg.disk (inBase.val + r))
      have hf0_eq : frames₁ f0 = (xs.drop (r * B)).take B := by simp [frames₁, hblk]
      have hf1_eq : frames₁ f1 = cfg.frames f1 := by simp [frames₁, hf01.symm]
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun slot => ?_, hwf.2⟩
        by_cases hs : slot = f0
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 slot]
      let piece := (frames₁ f0).reverse
      let buf := frames₁ f1 ++ piece
      let emitted₁ := emitted ++ piece
      have hem₁_eq : emitted₁ = (xs.drop (r * B)).reverse := by
        simp only [emitted₁, piece, hem_eq, hf0_eq, ← List.reverse_append]
        congr 1
        have hmul : (r + 1) * B = r * B + B := by ring
        rw [hmul, ← List.drop_drop, List.take_append_drop]
      have hem_len_le : emitted.length ≤ xs.length := by rw [hem_eq]; simp
      have hem₁_len_le : emitted₁.length ≤ xs.length := by rw [hem₁_eq]; simp
      have hpiece_leB : piece.length ≤ B := by simp [piece, hf0_eq]
      have hbuf_len0 : (frames₁ f1).length = emitted.length % B := by
        rw [hf1_eq, hbuf_eq, List.length_drop]
        have hd := Nat.div_add_mod emitted.length B
        have hc := Nat.mul_comm B (emitted.length / B)
        omega
      have hbuf_lt0 : (frames₁ f1).length < B := by rw [hbuf_len0]; exact Nat.mod_lt _ hB
      have hbuf_lt2B : buf.length < 2 * B := by simp only [buf, List.length_append]; omega
      have hdrop_em₁ : emitted₁.drop ((emitted.length / B) * B) = buf := by
        dsimp only [emitted₁, buf]
        rw [hf1_eq, show cfg.frames f1 = emitted.drop (emitted.length / B * B) from hbuf_eq]
        exact List.drop_append_of_le_length (Nat.div_mul_le_self emitted.length B)
      have hread_step : (emReverseCore (W := W) (M := M) (B := B) hF).step
          ⟨0, inBase, ⟨r + 1, by omega⟩, outBase,
            ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
          cfg.frames =
          .read (inBase.val + r) f0
            ⟨1, inBase, ⟨r + 1, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩ := by
        simp [emReverseCore, f0]
      by_cases hflush : B ≤ buf.length
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B + 1 := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            simp only [emitted₁, buf, List.length_append, hbuf_len0]; omega
          have h2 : buf.length = B + (buf.length - B) := by omega
          rw [h1, h2, ← Nat.add_assoc,
            show (emitted.length / B) * B + B = (emitted.length / B + 1) * B by ring,
            Nat.mul_comm (emitted.length / B + 1) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (by omega : buf.length - B < B), Nat.add_zero]
        have hdiv_lt_tot : emitted.length / B < numBlocks B xs.length := by
          have h1 : (emitted.length / B + 1) * B ≤ emitted₁.length := by
            rw [← hdiv_em₁]; exact Nat.div_mul_le_self emitted₁.length B
          have h3 := le_numBlocks_mul (B := B) (N := xs.length) hB
          nlinarith
        let frames₂ := updateAt (updateAt frames₁ f2 (buf.take B)) f1 (buf.drop B)
        let disk₂ := updateAt cfg.disk (outBase.val + emitted.length / B) (buf.take B)
        have hwf₂ : (EMConfig.mk frames₂ disk₂).WellFormed B := by
          refine ⟨fun slot => ?_, fun a => ?_⟩
          · by_cases hs1 : slot = f1
            · subst hs1; simp only [frames₂, updateAt_self, List.length_drop]; omega
            · by_cases hs2 : slot = f2
              · subst hs2; simp only [frames₂, updateAt_of_ne _ _ hs1, updateAt_self,
                  List.length_take]; omega
              · simp [frames₂, hs1, hs2, hwf₁.1 slot]
          · by_cases ha : a = outBase.val + emitted.length / B
            · subst ha; simp only [disk₂, updateAt_self, List.length_take]; omega
            · simp [disk₂, ha, hwf.2 a]
        have hslice₂ : DiskSlice disk₂ B inBase.val xs := by
          apply hslice.updateAt_of_disjoint
          rcases hdisj with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (h.trans (Nat.le_add_right _ _))
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          simp only [frames₂, updateAt_self, hdiv_em₁,
            show (emitted.length / B + 1) * B = emitted.length / B * B + B by ring,
            ← List.drop_drop, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            disk₂ (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          by_cases hjeq : j = emitted.length / B
          · subst hjeq; simp only [disk₂, updateAt_self, hdrop_em₁]
          · have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
            simp only [disk₂, updateAt_of_ne _ _ hne, hfull j (by omega)]
            have hle : j * B + B ≤ emitted.length := by
              have h1 : (j + 1) * B ≤ (emitted.length / B) * B := Nat.mul_le_mul_right B (by omega)
              have h2 := Nat.div_mul_le_self emitted.length B
              nlinarith
            simp only [emitted₁]
            rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
              simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (by omega) emitted₁ hem₁_eq ⟨frames₂, disk₂⟩ hwf₂ hslice₂ hbuf₂ hfull₂
        have hint : (emReverseCore (W := W) (M := M) (B := B) hF).step
            ⟨1, inBase, ⟨r + 1, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₁ =
            .internal
              ⟨2, inBase, ⟨r, by omega⟩, outBase,
                ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
              frames₂ := by
          dsimp only [emReverseCore]
          change (if B ≤ buf.length then _ else _) = _
          simp only [hflush, ↓reduceIte]
          have hr_eq : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ :=
            finOfNat_eq_mk (by omega : r + 1 - 1 < W)
          rw [hr_eq]
        have hwr : (emReverseCore (W := W) (M := M) (B := B) hF).step
            ⟨2, inBase, ⟨r, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₂ =
            .write (outBase.val + emitted.length / B) f2
              ⟨0, inBase, ⟨r, by omega⟩, outBase,
                ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩⟩ := by
          dsimp only [emReverseCore, f2]
          have hoidx : finOfNat W (emitted.length / B + 1) =
              ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩ := by
            apply Fin.ext; dsimp only
            rw [finOfNat_val (by have := Nat.div_le_self emitted₁.length B; omega), ← hdiv_em₁]
          rw [hoidx]; rfl
        have hframes₂_f2 : frames₂ f2 = buf.take B := by
          simp only [frames₂, updateAt_of_ne _ _ hf12.symm, updateAt_self]
        have hstep2 := EMExecFrom.of_write hwr (by simpa [disk₂, hframes₂_f2] using hrest)
        have hstep1 := EMExecFrom.of_internal hint hwf₂.1 hstep2
        have hstep0 := EMExecFrom.of_read hread_step hstep1
        have hio_eq : 1 + (1 + (r + (numBlocks B xs.length - emitted₁.length / B))) =
            r + 1 + (numBlocks B xs.length - emitted.length / B) := by
          rw [hdiv_em₁]; omega
        refine ⟨cfg', by simpa [hio_eq] using hstep0, hds', fun a ha => ?_⟩
        have hne : a ≠ outBase.val + emitted.length / B := by
          rcases ha with ha | ha
          · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
          · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hdiv_lt_tot _) ha)
        rw [hout' a ha]; simp [disk₂, hne]
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            simp only [emitted₁, buf, List.length_append, hbuf_len0]; omega
          rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (by omega : buf.length < B), Nat.add_zero]
        let frames₂ := updateAt frames₁ f1 buf
        have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
          refine ⟨fun slot => ?_, hwf.2⟩
          by_cases hs1 : slot = f1
          · subst hs1; simp only [frames₂, updateAt_self]; omega
          · simp [frames₂, hs1, hwf₁.1 slot]
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          simp only [frames₂, updateAt_self, hdiv_em₁, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            cfg.disk (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          rw [hfull j hj]
          have hle : j * B + B ≤ emitted.length := by
            have h1 : (j + 1) * B ≤ (emitted.length / B) * B := Nat.mul_le_mul_right B (by omega)
            have h2 := Nat.div_mul_le_self emitted.length B
            nlinarith
          simp only [emitted₁]
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
            simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (by omega) emitted₁ hem₁_eq ⟨frames₂, cfg.disk⟩ hwf₂ hslice hbuf₂ hfull₂
        have hint : (emReverseCore (W := W) (M := M) (B := B) hF).step
            ⟨1, inBase, ⟨r + 1, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩⟩
            frames₁ =
            .internal
              ⟨0, inBase, ⟨r, by omega⟩, outBase,
                ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩⟩
              frames₂ := by
          dsimp only [emReverseCore]
          change (if B ≤ buf.length then _ else _) = _
          simp only [hflush, ↓reduceIte]
          have hr_eq : finOfNat W (r + 1 - 1) = ⟨r, by omega⟩ :=
            finOfNat_eq_mk (by omega : r + 1 - 1 < W)
          have hdiv_fin : (⟨emitted.length / B, by
              have := Nat.div_le_self emitted.length B; omega⟩ : Fin W) =
              ⟨emitted₁.length / B, by
              have := Nat.div_le_self emitted₁.length B; omega⟩ := Fin.ext hdiv_em₁.symm
          rw [hr_eq, hdiv_fin]
        have hstep1 := EMExecFrom.of_internal hint hwf₂.1 hrest
        have hstep0 := EMExecFrom.of_read hread_step hstep1
        have hio_eq : 1 + (r + (numBlocks B xs.length - emitted₁.length / B)) =
            r + 1 + (numBlocks B xs.length - emitted.length / B) := by
          rw [hdiv_em₁]; omega
        exact ⟨cfg', by simpa [hio_eq] using hstep0, hds', hout'⟩

/-- **Reversing a `DiskSlice` in `2 * numBlocks B xs.length` I/Os (`emReverse_run`)**:
writes `xs.reverse` to a disjoint `outBase` without touching outside disk blocks. -/
theorem emReverse_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase len outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W) (hlen : len.val = xs.length)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    ∃ cfg',
      (emReverse (W := W) (M := M) (B := B) hF).Run (inBase, len, outBase) cfg () cfg'
        (2 * numBlocks B xs.length) ∧
      DiskSlice cfg'.disk B outBase.val xs.reverse ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  let frames0 := updateAt cfg.frames ⟨1, by omega⟩ []
  have hwf0 : (EMConfig.mk frames0 cfg.disk).WellFormed B := by
    refine ⟨fun slot => ?_, hwf.2⟩
    by_cases hs : slot = ⟨1, by omega⟩
    · subst hs; simp [frames0]
    · simp [frames0, hs, hwf.1 slot]
  have hdrop_nil : xs.drop (numBlocks B xs.length * B) = [] :=
    List.drop_eq_nil_of_le (le_numBlocks_mul hB)
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  obtain ⟨cfg', hcore, hds, hout⟩ :=
    emReverseCore_loop_run (W := W) (M := M) (B := B) hB hF hxsW hdisj
      (remBlks := numBlocks B xs.length) le_rfl [] (by simp [hdrop_nil])
      ⟨frames0, cfg.disk⟩ hwf0 hslice (by simp [frames0]) (by intro j hj; simp at hj)
  have hinit_eq : (emReverseCore (W := W) (M := M) (B := B) hF).init (inBase, len, outBase) =
      ⟨0, inBase, ⟨numBlocks B xs.length, by omega⟩, outBase, ⟨0, NeZero.pos W⟩⟩ := by
    apply RevCtrl.ext <;>
      simp [emReverseCore, hlen, finOfNat_eq_mk (show numBlocks B xs.length < W by omega)]
  have hclear : EMProg.Run
      ({ Ctrl := Bool × (Fin W × Fin W × Fin W)
         init := fun x => (false, x)
         step := fun
           | (false, x), frames => .internal (true, x) (updateAt frames ⟨1, by omega⟩ [])
           | (true, x), _ => .halt x } : EMProg W M B _ _)
      (inBase, len, outBase) cfg
      (inBase, len, outBase) ⟨frames0, cfg.disk⟩ 0 :=
    EMExecFrom.of_internal rfl hwf0.1 (EMExecFrom.halt rfl)
  have hcore' : EMProg.Run (emReverseCore (W := W) (M := M) (B := B) hF)
      (inBase, len, outBase) ⟨frames0, cfg.disk⟩ () cfg' (2 * numBlocks B xs.length) := by
    change EMExecFrom _ _ _ _
    rw [hinit_eq]
    simpa [Nat.two_mul] using hcore
  exact ⟨cfg', by simpa [emReverse] using EMProg.run_comp hwf hclear hcore', hds, hout⟩

end Papers.arxiv_2210_13057
