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

public import Papers.arxiv_2210_13057.EMScan

import Mathlib.Tactic.Ring

/-!
# Synchronized Two-Stream External-Memory Verification (`emTwoStream_run`)

This module proves the exact operational specification and `O(scan)` I/O bound for `emTwoStream`:
synchronized two-stream merge/join/set-op/concatenation in exact
`numBlocks B xs.length + numBlocks B ys.length + numBlocks B out.length` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

private theorem emTwoStream_done_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    {baseL baseR outBase : Fin W} {idxL idxR : ℕ} (hidxLW : idxL < W) (hidxRW : idxR < W)
    (acc : S) (emitted : List (EMElem W)) (hemW : emitted.length < W)
    (cfg : EMConfig W (M / B))
    (h0 : cfg.frames ⟨0, by omega⟩ = []) (h1 : cfg.frames ⟨1, by omega⟩ = [])
    (hbuf_eq : cfg.frames ⟨2, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    ∃ cfg',
      EMExecFrom (emTwoStreamCore (W := W) (M := M) (B := B) hF step)
        (⟨0, baseL, ⟨0, NeZero.pos W⟩, ⟨idxL, hidxLW⟩, baseR, ⟨0, NeZero.pos W⟩, ⟨idxR, hidxRW⟩,
          outBase, ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
          ⟨emitted.length, hemW⟩, acc⟩, cfg)
        ((acc, ⟨emitted.length, hemW⟩), cfg')
        (numBlocks B emitted.length - emitted.length / B) ∧
      DiskSlice cfg'.disk B outBase.val emitted ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B emitted.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  by_cases hmod0 : emitted.length % B = 0
  · have hdiv_eq := numBlocks_of_mod_zero hB hmod0
    have hbuf_nil : cfg.frames ⟨2, by omega⟩ = [] := by
      rw [hbuf_eq]; apply List.drop_eq_nil_of_le
      have hdm := Nat.div_add_mod emitted.length B
      rw [Nat.mul_comm, hmod0, Nat.add_zero] at hdm; omega
    refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
    · rw [hdiv_eq, Nat.sub_self]
      exact EMExecFrom.halt (emTwoStreamCore_step_phase0_halt hF step baseL ⟨idxL, hidxLW⟩
        baseR ⟨idxR, hidxRW⟩ outBase
        ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩
        ⟨emitted.length, hemW⟩ acc cfg.frames h0 h1 hbuf_nil)
    · intro j hj; rw [hdiv_eq] at hj; exact hfull j hj
  · have hpos : 0 < emitted.length % B := Nat.pos_of_ne_zero hmod0
    have hdiv_eq := numBlocks_of_mod_pos hB hpos
    have hbuf_ne : (cfg.frames ⟨2, by omega⟩).isEmpty = false := by
      rw [hbuf_eq, List.isEmpty_eq_false_iff_exists_mem]
      have hlt : emitted.length / B * B < emitted.length := by
        have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm; omega
      exact List.exists_mem_of_length_pos (by simp only [List.length_drop]; omega)
    let disk' := updateAt cfg.disk (outBase.val + emitted.length / B) (cfg.frames ⟨2, by omega⟩)
    refine ⟨⟨cfg.frames, disk'⟩, ?_, ?_, ?_⟩
    · rw [hdiv_eq, Nat.add_sub_cancel_left]
      have hwr := emTwoStreamCore_step_phase0_flush hF step baseL ⟨idxL, hidxLW⟩
        baseR ⟨idxR, hidxRW⟩ outBase
        ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩
        ⟨emitted.length, hemW⟩ acc cfg.frames h0 h1 hbuf_ne
      have hhalt := emTwoStreamCore_step_phase3 hF step baseL ⟨0, NeZero.pos W⟩ ⟨idxL, hidxLW⟩
        baseR ⟨0, NeZero.pos W⟩ ⟨idxR, hidxRW⟩ outBase
        ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩
        ⟨emitted.length, hemW⟩ acc cfg.frames
      simpa using EMExecFrom.of_write hwr (EMExecFrom.halt hhalt)
    · intro j hj
      rw [hdiv_eq] at hj
      by_cases hjeq : j = emitted.length / B
      · subst hjeq; simp only [disk', updateAt_self, hbuf_eq]
        have hle : (emitted.drop (emitted.length / B * B)).length ≤ B := by
          simp only [List.length_drop]
          have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
          have := Nat.mod_lt emitted.length hB; omega
        exact (List.take_of_length_le hle).symm
      · simp [disk', hjeq, hfull j (by omega)]
    · intro a ha
      rw [hdiv_eq] at ha
      have hne : a ≠ outBase.val + emitted.length / B := by
        rcases ha with ha | ha
        · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
        · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) ha)
      simp [disk', hne]

private theorem runTwoStream_step_eq {W : ℕ} {S : Type}
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    (acc : S) (bL tL bR tR : List (EMElem W))
    (hnotBoth : (bL.isEmpty && bR.isEmpty) = false)
    (hnilL : bL = [] → tL = []) (hnilR : bR = [] → tR = []) :
    let r := step acc bL.head? bR.head?
    let xs' := if !bL.isEmpty && (r.2.1 || !r.2.2.1 || bR.isEmpty) then bL.tail else bL
    let ys' := if !bR.isEmpty && (r.2.2.1 || bL.isEmpty) then bR.tail else bR
    xs'.length ≤ bL.length ∧ ys'.length ≤ bR.length ∧
      xs'.length + ys'.length < bL.length + bR.length ∧
      runTwoStream step acc (bL ++ tL) (bR ++ tR) =
        let rrest := runTwoStream step r.1 (xs' ++ tL) (ys' ++ tR)
        match r.2.2.2 with
        | none => rrest
        | some z => (rrest.1, z :: rrest.2) := by
  dsimp only
  set r := step acc bL.head? bR.head?
  refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_, ?_⟩
  · cases hbL : bL with
    | nil =>
        cases hbR : bR with
        | nil => simp [hbL, hbR] at hnotBoth
        | cons _ _ => simp
    | cons _ _ =>
        cases hbR : bR with
        | nil => simp
        | cons _ _ =>
            cases h1 : r.2.1 <;> cases h2 : r.2.2.1 <;> simp; omega
  · cases hbL : bL with
    | nil =>
        cases hbR : bR with
        | nil => simp [hbL, hbR] at hnotBoth
        | cons y yt =>
            rw [hnilL hbL, List.nil_append, List.cons_append, runTwoStream_nil_cons]
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.not_true,
              Bool.not_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, List.nil_append]
            have hr : step acc none (some y) = r := by simp [r, hbL, hbR]
            rw [hr]; rfl
    | cons x xt =>
        cases hbR : bR with
        | nil =>
            rw [hnilR hbR, List.nil_append, List.cons_append, runTwoStream_cons_nil]
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.not_true,
              Bool.not_false, Bool.false_and, Bool.true_and, Bool.or_true, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, List.nil_append]
            have hr : step acc (some x) none = r := by simp [r, hbL, hbR]
            rw [hr]; rfl
        | cons y yt =>
            rw [List.cons_append, List.cons_append, runTwoStream_cons_cons]
            simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and,
              Bool.or_false, List.tail_cons]
            have hr : step acc (some x) (some y) = r := by simp [r, hbL, hbR]
            rw [hr]
            cases r.2.1 <;> cases r.2.2.1 <;>
              (simp only [Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
                ↓reduceIte]; rfl)

private theorem emTwoStreamCore_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    {baseL baseR outBase : Fin W} {xs ys : List (EMElem W)}
    (hlenW : xs.length + ys.length < W)
    (hdisjL : outBase.val + numBlocks B (xs.length + ys.length) ≤ baseL.val ∨
      baseL.val + numBlocks B xs.length ≤ outBase.val)
    (hdisjR : outBase.val + numBlocks B (xs.length + ys.length) ≤ baseR.val ∨
      baseR.val + numBlocks B ys.length ≤ outBase.val)
    {remL idxL remR idxR : ℕ}
    (hsumL : idxL + remL = numBlocks B xs.length)
    (hsumR : idxR + remR = numBlocks B ys.length)
    (acc : S) (emitted : List (EMElem W))
    (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hsliceL : DiskSlice cfg.disk B baseL.val xs)
    (hsliceR : DiskSlice cfg.disk B baseR.val ys)
    (hemBound : emitted.length + (cfg.frames ⟨0, by omega⟩).length +
      (xs.drop (idxL * B)).length + (cfg.frames ⟨1, by omega⟩).length +
      (ys.drop (idxR * B)).length ≤ xs.length + ys.length)
    (hbuf_eq : cfg.frames ⟨2, by omega⟩ = emitted.drop ((emitted.length / B) * B))
    (hfull : ∀ j < emitted.length / B,
      cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) :
    let leftRem := cfg.frames ⟨0, by omega⟩ ++ xs.drop (idxL * B)
    let rightRem := cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B)
    let res := runTwoStream step acc leftRem rightRem
    let totalOut := emitted ++ res.2
    ∃ cfg',
      EMExecFrom (emTwoStreamCore (W := W) (M := M) (B := B) hF step)
        (⟨0, baseL, ⟨remL, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨idxL, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          baseR, ⟨remR, by have := numBlocks_le_self (B := B) (N := ys.length) hB; omega⟩,
          ⟨idxR, by have := numBlocks_le_self (B := B) (N := ys.length) hB; omega⟩,
          outBase,
          ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩,
          ⟨emitted.length, by omega⟩, acc⟩, cfg)
        ((res.1, ⟨totalOut.length, by
          have := runTwoStream_length_le step acc leftRem rightRem
          simp only [totalOut, res, leftRem, rightRem, List.length_append] at this ⊢; omega⟩), cfg')
        (remL + remR + (numBlocks B totalOut.length - emitted.length / B)) ∧
      DiskSlice cfg'.disk B outBase.val totalOut ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B totalOut.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnbL : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  have hnbR : numBlocks B ys.length ≤ ys.length := numBlocks_le_self hB
  generalize hmeas :
    2 * ((cfg.frames ⟨0, by omega⟩).length + (xs.drop (idxL * B)).length +
      (cfg.frames ⟨1, by omega⟩).length + (ys.drop (idxR * B)).length) + remL + remR = meas
  induction meas using Nat.strongRecOn generalizing remL idxL remR idxR acc emitted cfg with
  | ind meas ih =>
      dsimp only
      have hremLW : remL < W := by omega
      have hidxLW : idxL < W := by omega
      have hremRW : remR < W := by omega
      have hidxRW : idxR < W := by omega
      have hemW : emitted.length < W := by omega
      have hdivW : emitted.length / B < W := by
        have := Nat.div_le_self emitted.length B; omega
      let f0 : Fin (M / B) := ⟨0, by omega⟩
      let f1 : Fin (M / B) := ⟨1, by omega⟩
      let f2 : Fin (M / B) := ⟨2, by omega⟩
      let f3 : Fin (M / B) := ⟨3, by omega⟩
      have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
      have hf02 : f0 ≠ f2 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)
      have hf03 : f0 ≠ f3 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 3 by decide)
      have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
      have hf13 : f1 ≠ f3 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 3 by decide)
      have hf23 : f2 ≠ f3 := Fin.ne_of_val_ne (show (2 : ℕ) ≠ 3 by decide)
      by_cases hloadL : (cfg.frames f0).isEmpty && remL > 0
      · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hloadL
        obtain ⟨hf0_nil, hremL_pos⟩ := hloadL
        have hblkL := hsliceL idxL (by omega)
        let frames₁ := updateAt cfg.frames f0 (cfg.disk (baseL.val + idxL))
        have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
          refine ⟨fun slot => ?_, hwf.2⟩
          by_cases hs : slot = f0
          · subst hs; simp only [frames₁, updateAt_self]; exact hwf.2 _
          · simp only [frames₁, updateAt_of_ne _ _ hs]; exact hwf.1 slot
        have hleft_eq : frames₁ ⟨0, by omega⟩ ++ xs.drop ((idxL + 1) * B) =
            cfg.frames ⟨0, by omega⟩ ++ xs.drop (idxL * B) := by
          simp only [frames₁, f0, updateAt_self, hblkL, show cfg.frames ⟨0, by omega⟩ = []
            from hf0_nil, List.nil_append]
          rw [show (idxL + 1) * B = idxL * B + B by ring, ← List.drop_drop, List.take_append_drop]
        have hleft_len : (frames₁ ⟨0, by omega⟩).length + (xs.drop ((idxL + 1) * B)).length =
            (cfg.frames ⟨0, by omega⟩).length + (xs.drop (idxL * B)).length := by
          have := congrArg List.length hleft_eq; simpa only [List.length_append] using this
        have hf1_eq : frames₁ ⟨1, by omega⟩ = cfg.frames ⟨1, by omega⟩ := by
          change updateAt cfg.frames f0 _ f1 = cfg.frames f1
          exact updateAt_of_ne _ _ hf01.symm
        have hf2_eq : frames₁ ⟨2, by omega⟩ = cfg.frames ⟨2, by omega⟩ := by
          change updateAt cfg.frames f0 _ f2 = cfg.frames f2
          exact updateAt_of_ne _ _ hf02.symm
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (meas - 1) (by omega) (remL := remL - 1) (idxL := idxL + 1) (remR := remR)
            (idxR := idxR) (by omega) hsumR acc emitted ⟨frames₁, cfg.disk⟩ hwf₁ hsliceL hsliceR
            (by simp only [hf1_eq]; omega) (by simp only [hf2_eq]; exact hbuf_eq) hfull
            (by simp only [hf1_eq]; omega)
        have hread : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
            ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
              ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩, ⟨emitted.length, hemW⟩,
              acc⟩ cfg.frames =
            .read (baseL.val + idxL) f0
              ⟨0, baseL, ⟨remL - 1, by omega⟩, ⟨idxL + 1, by omega⟩, baseR, ⟨remR, hremRW⟩,
                ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩, ⟨emitted.length, hemW⟩,
                acc⟩ :=
          emTwoStreamCore_step_phase0_readL hF step baseL ⟨remL, hremLW⟩ ⟨remL - 1, by omega⟩
            ⟨idxL, hidxLW⟩ ⟨idxL + 1, by omega⟩ baseR ⟨remR, hremRW⟩ ⟨idxR, hidxRW⟩ outBase
            ⟨emitted.length / B, hdivW⟩ ⟨emitted.length, hemW⟩ acc cfg.frames
            hf0_nil hremL_pos rfl rfl
        have hstep := EMExecFrom.of_read hread hrest
        have hio : 1 + (remL - 1 + remR +
            (numBlocks B (emitted ++ (runTwoStream step acc (frames₁ ⟨0, by omega⟩ ++
              xs.drop ((idxL + 1) * B))
              (frames₁ ⟨1, by omega⟩ ++ ys.drop (idxR * B))).2).length - emitted.length / B)) =
            remL + remR +
            (numBlocks B (emitted ++ (runTwoStream step acc (cfg.frames ⟨0, by omega⟩ ++
              xs.drop (idxL * B))
              (cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B))).2).length -
              emitted.length / B) := by
          rw [hleft_eq, hf1_eq]; omega
        rw [hio] at hstep
        exact ⟨cfg', by simpa only [hleft_eq, hf1_eq] using hstep,
          by simpa only [hleft_eq, hf1_eq] using hds',
          by simpa only [hleft_eq, hf1_eq] using hout'⟩
      · by_cases hloadR : (cfg.frames f1).isEmpty && remR > 0
        · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hloadR
          obtain ⟨hf1_nil, hremR_pos⟩ := hloadR
          have hblkR := hsliceR idxR (by omega)
          let frames₁ := updateAt cfg.frames f1 (cfg.disk (baseR.val + idxR))
          have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
            refine ⟨fun slot => ?_, hwf.2⟩
            by_cases hs : slot = f1
            · subst hs; simp only [frames₁, updateAt_self]; exact hwf.2 _
            · simp only [frames₁, updateAt_of_ne _ _ hs]; exact hwf.1 slot
          have hright_eq : frames₁ ⟨1, by omega⟩ ++ ys.drop ((idxR + 1) * B) =
              cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B) := by
            simp only [frames₁, f1, updateAt_self, hblkR, show cfg.frames ⟨1, by omega⟩ = []
              from hf1_nil, List.nil_append]
            rw [show (idxR + 1) * B = idxR * B + B by ring, ← List.drop_drop, List.take_append_drop]
          have hright_len : (frames₁ ⟨1, by omega⟩).length + (ys.drop ((idxR + 1) * B)).length =
              (cfg.frames ⟨1, by omega⟩).length + (ys.drop (idxR * B)).length := by
            have := congrArg List.length hright_eq; simpa only [List.length_append] using this
          have hf0_eq : frames₁ ⟨0, by omega⟩ = cfg.frames ⟨0, by omega⟩ := by
            change updateAt cfg.frames f1 _ f0 = cfg.frames f0
            exact updateAt_of_ne _ _ hf01
          have hf2_eq : frames₁ ⟨2, by omega⟩ = cfg.frames ⟨2, by omega⟩ := by
            change updateAt cfg.frames f1 _ f2 = cfg.frames f2
            exact updateAt_of_ne _ _ hf12.symm
          obtain ⟨cfg', hrest, hds', hout'⟩ :=
            ih (meas - 1) (by omega) (remL := remL) (idxL := idxL) (remR := remR - 1)
              (idxR := idxR + 1) hsumL (by omega) acc emitted ⟨frames₁, cfg.disk⟩ hwf₁ hsliceL
              hsliceR (by simp only [hf0_eq]; omega) (by simp only [hf2_eq]; exact hbuf_eq) hfull
              (by simp only [hf0_eq]; omega)
          have hloadL_false :
              ((cfg.frames ⟨0, by omega⟩).isEmpty && decide (remL > 0)) = false := by
            cases h : ((cfg.frames ⟨0, by omega⟩).isEmpty && decide (remL > 0))
            · rfl
            · exact absurd h hloadL
          have hread : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
              ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩, ⟨emitted.length, hemW⟩,
                acc⟩ cfg.frames =
              .read (baseR.val + idxR) f1
                ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR - 1, by omega⟩,
                  ⟨idxR + 1, by omega⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                  ⟨emitted.length, hemW⟩, acc⟩ :=
            emTwoStreamCore_step_phase0_readR hF step baseL ⟨remL, hremLW⟩ ⟨idxL, hidxLW⟩ baseR
              ⟨remR, hremRW⟩ ⟨remR - 1, by omega⟩ ⟨idxR, hidxRW⟩ ⟨idxR + 1, by omega⟩ outBase
              ⟨emitted.length / B, hdivW⟩ ⟨emitted.length, hemW⟩ acc cfg.frames
              hloadL_false hf1_nil hremR_pos rfl rfl
          have hstep := EMExecFrom.of_read hread hrest
          have hio : 1 + (remL + (remR - 1) +
              (numBlocks B (emitted ++ (runTwoStream step acc (frames₁ ⟨0, by omega⟩ ++
                xs.drop (idxL * B))
                (frames₁ ⟨1, by omega⟩ ++ ys.drop ((idxR + 1) * B))).2).length -
                  emitted.length / B)) =
              remL + remR +
              (numBlocks B (emitted ++ (runTwoStream step acc (cfg.frames ⟨0, by omega⟩ ++
                xs.drop (idxL * B))
                (cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B))).2).length -
                  emitted.length / B) := by
            rw [hf0_eq, hright_eq]; omega
          rw [hio] at hstep
          exact ⟨cfg', by simpa only [hf0_eq, hright_eq] using hstep,
            by simpa only [hf0_eq, hright_eq] using hds',
            by simpa only [hf0_eq, hright_eq] using hout'⟩
        · have hloadL_false :
              ((cfg.frames ⟨0, by omega⟩).isEmpty && decide (remL > 0)) = false := by
            cases h : ((cfg.frames ⟨0, by omega⟩).isEmpty && decide (remL > 0))
            · rfl
            · exact absurd h hloadL
          have hloadR_false :
              ((cfg.frames ⟨1, by omega⟩).isEmpty && decide (remR > 0)) = false := by
            cases h : ((cfg.frames ⟨1, by omega⟩).isEmpty && decide (remR > 0))
            · rfl
            · exact absurd h hloadR
          have hnilL : cfg.frames ⟨0, by omega⟩ = [] → remL = 0 ∧ xs.drop (idxL * B) = [] := by
            intro h0
            have hrem0 : remL = 0 := by
              by_contra hne
              have : ((cfg.frames ⟨0, by omega⟩).isEmpty && decide (remL > 0)) = true := by
                simp [h0, Nat.pos_of_ne_zero hne]
              exact absurd this hloadL
            refine ⟨hrem0, List.drop_eq_nil_of_le ?_⟩
            have h1 := le_numBlocks_mul (B := B) (N := xs.length) hB
            have h2 : numBlocks B xs.length = idxL := by omega
            rwa [h2] at h1
          have hnilR : cfg.frames ⟨1, by omega⟩ = [] → remR = 0 ∧ ys.drop (idxR * B) = [] := by
            intro h1
            have hrem0 : remR = 0 := by
              by_contra hne
              have : ((cfg.frames ⟨1, by omega⟩).isEmpty && decide (remR > 0)) = true := by
                simp [h1, Nat.pos_of_ne_zero hne]
              exact absurd this hloadR
            refine ⟨hrem0, List.drop_eq_nil_of_le ?_⟩
            have h1 := le_numBlocks_mul (B := B) (N := ys.length) hB
            have h2 : numBlocks B ys.length = idxR := by omega
            rwa [h2] at h1
          by_cases hdone : (cfg.frames ⟨0, by omega⟩).isEmpty && (cfg.frames ⟨1, by omega⟩).isEmpty
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            obtain ⟨h0, h1⟩ := hdone
            obtain ⟨hremL0, hdropL0⟩ := hnilL h0
            obtain ⟨hremR0, hdropR0⟩ := hnilR h1
            subst hremL0; subst hremR0
            simp only [h0, h1, hdropL0, hdropR0, List.append_nil, runTwoStream_nil_nil,
              Nat.zero_add]
            exact emTwoStream_done_run hB hF step hidxLW hidxRW acc emitted hemW
              cfg h0 h1 hbuf_eq hfull
          · have hdone_false :
                ((cfg.frames ⟨0, by omega⟩).isEmpty &&
                  (cfg.frames ⟨1, by omega⟩).isEmpty) = false := by
              cases h : ((cfg.frames ⟨0, by omega⟩).isEmpty && (cfg.frames ⟨1, by omega⟩).isEmpty)
              · rfl
              · exact absurd h hdone
            set r := step acc (cfg.frames ⟨0, by omega⟩).head? (cfg.frames ⟨1, by omega⟩).head?
            set s' := r.1; set cL := r.2.1; set cR := r.2.2.1; set out? := r.2.2.2
            let xs' := if !(cfg.frames ⟨0, by omega⟩).isEmpty &&
                (cL || !cR || (cfg.frames ⟨1, by omega⟩).isEmpty) then
              (cfg.frames ⟨0, by omega⟩).tail else cfg.frames ⟨0, by omega⟩
            let ys' := if !(cfg.frames ⟨1, by omega⟩).isEmpty &&
                (cR || (cfg.frames ⟨0, by omega⟩).isEmpty) then
              (cfg.frames ⟨1, by omega⟩).tail else cfg.frames ⟨1, by omega⟩
            have hst := runTwoStream_step_eq step acc (cfg.frames ⟨0, by omega⟩)
              (xs.drop (idxL * B)) (cfg.frames ⟨1, by omega⟩) (ys.drop (idxR * B)) hdone_false
              (fun h => (hnilL h).2) (fun h => (hnilR h).2)
            dsimp only at hst
            have hxs'_len : xs'.length ≤ (cfg.frames ⟨0, by omega⟩).length := hst.1
            have hys'_len : ys'.length ≤ (cfg.frames ⟨1, by omega⟩).length := hst.2.1
            have hstrict : xs'.length + ys'.length <
                (cfg.frames ⟨0, by omega⟩).length + (cfg.frames ⟨1, by omega⟩).length := hst.2.2.1
            have hrun_step : runTwoStream step acc
                (cfg.frames ⟨0, by omega⟩ ++ xs.drop (idxL * B))
                (cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B)) =
                let rrest := runTwoStream step s'
                  (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))
                match out? with
                | none => rrest
                | some z => (rrest.1, z :: rrest.2) := hst.2.2.2
            let frames₁ := updateAt (updateAt cfg.frames f0 xs') f1 ys'
            have hf0_1 : frames₁ ⟨0, by omega⟩ = xs' := by
              change updateAt (updateAt cfg.frames f0 xs') f1 ys' f0 = xs'
              rw [updateAt_of_ne _ _ hf01, updateAt_self]
            have hf1_1 : frames₁ ⟨1, by omega⟩ = ys' := by
              change updateAt (updateAt cfg.frames f0 xs') f1 ys' f1 = ys'
              rw [updateAt_self]
            have hf2_1 : frames₁ ⟨2, by omega⟩ = cfg.frames ⟨2, by omega⟩ := by
              change updateAt (updateAt cfg.frames f0 xs') f1 ys' f2 = cfg.frames f2
              rw [updateAt_of_ne _ _ hf12.symm, updateAt_of_ne _ _ hf02.symm]
            have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
              refine ⟨fun slot => ?_, hwf.2⟩
              by_cases hs1 : slot = f1
              · subst hs1; simp only [frames₁, updateAt_self]; exact hys'_len.trans (hwf.1 f1)
              · by_cases hs0 : slot = f0
                · subst hs0; simp only [frames₁, updateAt_of_ne _ _ hs1, updateAt_self]
                  exact hxs'_len.trans (hwf.1 f0)
                · simp only [frames₁, updateAt_of_ne _ _ hs1, updateAt_of_ne _ _ hs0]
                  exact hwf.1 slot
            have hmeas_lt : 2 * (xs'.length + (xs.drop (idxL * B)).length +
                ys'.length + (ys.drop (idxR * B)).length) + remL + remR < meas := by omega
            cases hout_eq : out? with
            | none =>
                obtain ⟨cfg', hrest, hds', hout'⟩ :=
                  ih _ hmeas_lt hsumL hsumR s' emitted ⟨frames₁, cfg.disk⟩ hwf₁ hsliceL hsliceR
                    (by simp only [hf0_1, hf1_1]; omega) (by simp only [hf2_1]; exact hbuf_eq) hfull
                    (by simp only [hf0_1, hf1_1])
                have hint : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
                    ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                      ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                      ⟨emitted.length, hemW⟩, acc⟩ cfg.frames =
                    .internal
                      ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                        ⟨emitted.length, hemW⟩, s'⟩ frames₁ :=
                  emTwoStreamCore_step_phase0_none hF step baseL ⟨remL, hremLW⟩ ⟨idxL, hidxLW⟩
                    baseR ⟨remR, hremRW⟩ ⟨idxR, hidxRW⟩ outBase ⟨emitted.length / B, hdivW⟩
                    ⟨emitted.length, hemW⟩ acc cfg.frames hloadL_false hloadR_false hdone_false
                    hout_eq
                have hstep := EMExecFrom.of_internal hint hwf₁.1 hrest
                have hrun_step' : runTwoStream step acc
                    (cfg.frames ⟨0, by omega⟩ ++ xs.drop (idxL * B))
                    (cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B)) =
                    runTwoStream step s' (xs' ++ xs.drop (idxL * B))
                      (ys' ++ ys.drop (idxR * B)) := by
                  rw [hrun_step, hout_eq]
                exact ⟨cfg', by simpa only [hf0_1, hf1_1, hrun_step'] using hstep,
                  by simpa only [hf0_1, hf1_1, hrun_step'] using hds',
                  by simpa only [hf0_1, hf1_1, hrun_step'] using hout'⟩
            | some z =>
                let buf := cfg.frames ⟨2, by omega⟩ ++ [z]
                let emitted₁ := emitted ++ [z]
                have hem₁_len : emitted₁.length = emitted.length + 1 := by simp [emitted₁]
                have hem₁_bound : emitted₁.length + xs'.length + (xs.drop (idxL * B)).length +
                    ys'.length + (ys.drop (idxR * B)).length ≤ xs.length + ys.length := by omega
                have hem₁W : emitted₁.length < W := by omega
                have hdiv_em₁_leW : emitted₁.length / B < W := by
                  have := Nat.div_le_self emitted₁.length B; omega
                have hbuf_len : (cfg.frames ⟨2, by omega⟩).length = emitted.length % B := by
                  rw [hbuf_eq, List.length_drop]
                  have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm; omega
                have hbuf_lt : (cfg.frames ⟨2, by omega⟩).length < B := by
                  rw [hbuf_len]; exact Nat.mod_lt _ hB
                have hbuf_leB : buf.length ≤ B := by
                  simp only [buf, List.length_append, List.length_singleton]; omega
                have hdrop_em₁ : emitted₁.drop ((emitted.length / B) * B) = buf := by
                  simp only [emitted₁, buf, hbuf_eq]
                  rw [List.drop_append_of_le_length (Nat.div_mul_le_self emitted.length B)]
                have htot_eq : emitted ++ (z :: (runTwoStream step s'
                    (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2) =
                    emitted₁ ++ (runTwoStream step s'
                    (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2 := by
                  simp [emitted₁]
                have hrun_step' : runTwoStream step acc
                    (cfg.frames ⟨0, by omega⟩ ++ xs.drop (idxL * B))
                    (cfg.frames ⟨1, by omega⟩ ++ ys.drop (idxR * B)) =
                    let rrest := runTwoStream step s'
                      (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))
                    (rrest.1, z :: rrest.2) := by
                  rw [hrun_step, hout_eq]
                have hs0 := emTwoStreamCore_step_phase0_some hF step
                  baseL ⟨remL, hremLW⟩ ⟨idxL, hidxLW⟩ baseR ⟨remR, hremRW⟩
                  ⟨idxR, hidxRW⟩ outBase ⟨emitted.length / B, hdivW⟩
                  ⟨emitted.length, hemW⟩ ⟨emitted₁.length, hem₁W⟩ acc
                  (by dsimp only; omega) cfg.frames hloadL_false hloadR_false hdone_false hout_eq
                by_cases hflush : B ≤ buf.length
                · have hbuf_eqB : buf.length = B := le_antisymm hbuf_leB hflush
                  have hdiv_em₁ : emitted₁.length / B = emitted.length / B + 1 := by
                    have h1 : emitted₁.length = (emitted.length / B) * B + B := by
                      have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
                      simp only [buf, List.length_append, List.length_singleton, hbuf_len]
                        at hbuf_eqB
                      omega
                    rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.add_div_right _ hB,
                      Nat.mul_div_right _ hB]
                  let frames₂ := updateAt (updateAt frames₁ f3 buf) f2 []
                  let disk₂ := updateAt cfg.disk (outBase.val + emitted.length / B) buf
                  have hf0_2 : frames₂ ⟨0, by omega⟩ = xs' := by
                    change updateAt (updateAt frames₁ f3 buf) f2 [] f0 = xs'
                    rw [updateAt_of_ne _ _ hf02, updateAt_of_ne _ _ hf03]; exact hf0_1
                  have hf1_2 : frames₂ ⟨1, by omega⟩ = ys' := by
                    change updateAt (updateAt frames₁ f3 buf) f2 [] f1 = ys'
                    rw [updateAt_of_ne _ _ hf12, updateAt_of_ne _ _ hf13]; exact hf1_1
                  have hf2_2 : frames₂ ⟨2, by omega⟩ = [] := by
                    change updateAt (updateAt frames₁ f3 buf) f2 [] f2 = []
                    rw [updateAt_self]
                  have hf3_2 : frames₂ f3 = buf := by
                    dsimp only [frames₂]; rw [updateAt_of_ne _ _ hf23.symm, updateAt_self]
                  have hwf₂ : (EMConfig.mk frames₂ disk₂).WellFormed B := by
                    refine ⟨fun slot => ?_, fun a => ?_⟩
                    · by_cases hs2 : slot = f2
                      · subst hs2; simp only [frames₂, updateAt_self, List.length_nil]; omega
                      · by_cases hs3 : slot = f3
                        · subst hs3; simp only [frames₂, updateAt_of_ne _ _ hs2, updateAt_self]
                          exact hbuf_leB
                        · simp only [frames₂, updateAt_of_ne _ _ hs2, updateAt_of_ne _ _ hs3]
                          exact hwf₁.1 slot
                    · by_cases ha : a = outBase.val + emitted.length / B
                      · subst ha; simp only [disk₂, updateAt_self]; exact hbuf_leB
                      · simp only [disk₂, updateAt_of_ne _ _ ha]; exact hwf.2 a
                  have hdiv_lt_tot : emitted.length / B < numBlocks B (xs.length + ys.length) := by
                    have h1 : emitted₁.length ≤ xs.length + ys.length := by omega
                    have h2 : (emitted.length / B + 1) * B ≤ xs.length + ys.length := by
                      rw [← hdiv_em₁]; exact (Nat.div_mul_le_self emitted₁.length B).trans h1
                    have h3 := le_numBlocks_mul (B := B) (N := xs.length + ys.length) hB
                    have h4 : emitted.length / B * B + B = (emitted.length / B + 1) * B := by ring
                    have hlt : emitted.length / B * B <
                        numBlocks B (xs.length + ys.length) * B := by
                      omega
                    exact Nat.lt_of_mul_lt_mul_right hlt
                  have hsliceL₂ : DiskSlice disk₂ B baseL.val xs :=
                    hsliceL.updateAt_of_disjoint (by
                      rcases hdisjL with h | h
                      · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hdiv_lt_tot _) h)
                      · exact Or.inr (h.trans (Nat.le_add_right _ _)))
                  have hsliceR₂ : DiskSlice disk₂ B baseR.val ys :=
                    hsliceR.updateAt_of_disjoint (by
                      rcases hdisjR with h | h
                      · exact Or.inl (lt_of_lt_of_le (Nat.add_lt_add_left hdiv_lt_tot _) h)
                      · exact Or.inr (h.trans (Nat.le_add_right _ _)))
                  have hbuf₂ :
                      frames₂ ⟨2, by omega⟩ = emitted₁.drop ((emitted₁.length / B) * B) := by
                    rw [hf2_2, hdiv_em₁]; symm; apply List.drop_eq_nil_of_le
                    have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
                    simp only [buf, List.length_append, List.length_singleton, hbuf_len] at hbuf_eqB
                    have hmul : (emitted.length / B + 1) * B = emitted.length / B * B + B := by ring
                    omega
                  have hfull₂ : ∀ j < emitted₁.length / B,
                      disk₂ (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
                    intro j hj
                    rw [hdiv_em₁] at hj
                    by_cases hjeq : j = emitted.length / B
                    · subst hjeq; simp only [disk₂, updateAt_self, hdrop_em₁]
                      exact (List.take_of_length_le hbuf_leB).symm
                    · have hne : outBase.val + j ≠ outBase.val + emitted.length / B := by omega
                      simp only [disk₂, updateAt_of_ne _ _ hne, hfull j (by omega)]
                      have hle : j * B + B ≤ emitted.length := by
                        have h1 : (j + 1) * B ≤ (emitted.length / B) * B :=
                          Nat.mul_le_mul_right B (by omega)
                        have h2 := Nat.div_mul_le_self emitted.length B
                        have h3 : j * B + B = (j + 1) * B := by ring
                        omega
                      simp only [emitted₁]
                      rw [List.drop_append_of_le_length (by omega),
                        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
                  obtain ⟨cfg', hrest, hds', hout'⟩ :=
                    ih _ hmeas_lt hsumL hsumR s' emitted₁ ⟨frames₂, disk₂⟩ hwf₂ hsliceL₂ hsliceR₂
                      (by simp only [hf0_2, hf1_2]; exact hem₁_bound)
                      hbuf₂ hfull₂ (by simp only [hf0_2, hf1_2])
                  have hint : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
                      ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                        ⟨emitted.length, hemW⟩, acc⟩ cfg.frames =
                      .internal
                        ⟨2, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                          ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                          ⟨emitted₁.length, hem₁W⟩, s'⟩ frames₂ := by
                    dsimp only at hs0
                    simp only [show B ≤ (cfg.frames ⟨2, by omega⟩ ++ [z]).length from hflush,
                      ↓reduceIte] at hs0
                    exact hs0
                  have hwr : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
                      ⟨2, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                        ⟨emitted₁.length, hem₁W⟩, s'⟩ frames₂ =
                      .write (outBase.val + emitted.length / B) f3
                        ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                          ⟨idxR, hidxRW⟩, outBase, ⟨emitted₁.length / B, hdiv_em₁_leW⟩,
                          ⟨emitted₁.length, hem₁W⟩, s'⟩ :=
                    emTwoStreamCore_step_phase2 hF step
                      baseL ⟨remL, hremLW⟩ ⟨idxL, hidxLW⟩ baseR ⟨remR, hremRW⟩
                      ⟨idxR, hidxRW⟩ outBase ⟨emitted.length / B, hdivW⟩
                      ⟨emitted₁.length / B, hdiv_em₁_leW⟩ ⟨emitted₁.length, hem₁W⟩ s'
                      (by dsimp only; exact hdiv_em₁.symm) frames₂
                  have hrest_disk : EMExecFrom (emTwoStreamCore (W := W) (M := M) (B := B) hF step)
                      (⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted₁.length / B, hdiv_em₁_leW⟩,
                        ⟨emitted₁.length, hem₁W⟩, s'⟩,
                        ⟨frames₂, updateAt cfg.disk (outBase.val + emitted.length / B)
                          (frames₂ f3)⟩)
                      (((runTwoStream step s' (xs' ++ xs.drop (idxL * B))
                          (ys' ++ ys.drop (idxR * B))).1,
                        ⟨(emitted₁ ++ (runTwoStream step s' (xs' ++ xs.drop (idxL * B))
                          (ys' ++ ys.drop (idxR * B))).2).length, by
                          have := runTwoStream_length_le step s' (xs' ++ xs.drop (idxL * B))
                            (ys' ++ ys.drop (idxR * B))
                          simp only [List.length_append] at this ⊢; omega⟩), cfg')
                      (remL + remR + (numBlocks B (emitted₁ ++ (runTwoStream step s'
                        (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length -
                        emitted₁.length / B)) := by
                    rw [hf3_2]
                    simpa only [hf0_2, hf1_2] using hrest
                  have hstep := EMExecFrom.of_internal hint hwf₂.1
                    (EMExecFrom.of_write hwr hrest_disk)
                  have h1 := div_le_numBlocks (B := B)
                    (N := (emitted₁ ++ (runTwoStream step s'
                      (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length) hB
                  have h2 : emitted₁.length / B ≤ (emitted₁ ++ (runTwoStream step s'
                      (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length / B :=
                    Nat.div_le_div_right (by simp)
                  have hio : 1 + (remL + remR +
                      (numBlocks B (emitted₁ ++ (runTwoStream step s'
                        (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length -
                        emitted₁.length / B)) =
                      remL + remR +
                      (numBlocks B (emitted₁ ++ (runTwoStream step s'
                        (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length -
                        emitted.length / B) := by
                    rw [hdiv_em₁]; omega
                  rw [hio] at hstep
                  refine ⟨cfg', by simpa only [hrun_step', htot_eq] using hstep,
                    by simpa only [hf0_2, hf1_2, hrun_step', htot_eq] using hds', ?_⟩
                  intro a ha
                  rw [hrun_step'] at ha; dsimp only at ha; rw [htot_eq] at ha
                  rw [hout' a (by simpa only [hf0_2, hf1_2] using ha)]
                  have hne : a ≠ outBase.val + emitted.length / B := by
                    rcases ha with ha | ha
                    · exact Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))
                    · exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) ha)
                  simp only [disk₂, updateAt_of_ne _ _ hne]
                · have hbuf_ltB : buf.length < B := Nat.lt_of_not_ge hflush
                  have hdiv_em₁ : emitted₁.length / B = emitted.length / B := by
                    have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
                      have hdm := Nat.div_add_mod emitted.length B; rw [Nat.mul_comm] at hdm
                      simp only [buf, List.length_append, List.length_singleton, hbuf_len]; omega
                    rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.mul_add_div hB,
                      Nat.div_eq_of_lt hbuf_ltB, Nat.add_zero]
                  let frames₂ := updateAt frames₁ f2 buf
                  have hf0_2 : frames₂ ⟨0, by omega⟩ = xs' := by
                    change updateAt frames₁ f2 buf f0 = xs'
                    rw [updateAt_of_ne _ _ hf02]; exact hf0_1
                  have hf1_2 : frames₂ ⟨1, by omega⟩ = ys' := by
                    change updateAt frames₁ f2 buf f1 = ys'
                    rw [updateAt_of_ne _ _ hf12]; exact hf1_1
                  have hf2_2 : frames₂ ⟨2, by omega⟩ = buf := by
                    change updateAt frames₁ f2 buf f2 = buf
                    rw [updateAt_self]
                  have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
                    refine ⟨fun slot => ?_, hwf.2⟩
                    by_cases hs2 : slot = f2
                    · subst hs2; simp only [frames₂, updateAt_self]; exact hbuf_leB
                    · simp only [frames₂, updateAt_of_ne _ _ hs2]; exact hwf₁.1 slot
                  have hbuf₂ :
                      frames₂ ⟨2, by omega⟩ = emitted₁.drop ((emitted₁.length / B) * B) := by
                    rw [hf2_2, hdiv_em₁, hdrop_em₁]
                  have hfull₂ : ∀ j < emitted₁.length / B,
                      cfg.disk (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
                    intro j hj
                    rw [hdiv_em₁] at hj
                    rw [hfull j hj]
                    have hle : j * B + B ≤ emitted.length := by
                      have h1 : (j + 1) * B ≤ (emitted.length / B) * B :=
                        Nat.mul_le_mul_right B (by omega)
                      have h2 := Nat.div_mul_le_self emitted.length B
                      have h3 : j * B + B = (j + 1) * B := by ring
                      omega
                    simp only [emitted₁]
                    rw [List.drop_append_of_le_length (by omega),
                      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
                  obtain ⟨cfg', hrest, hds', hout'⟩ :=
                    ih _ hmeas_lt hsumL hsumR s' emitted₁ ⟨frames₂, cfg.disk⟩ hwf₂ hsliceL hsliceR
                      (by simp only [hf0_2, hf1_2]; exact hem₁_bound)
                      hbuf₂ hfull₂ (by simp only [hf0_2, hf1_2])
                  have hint : (emTwoStreamCore (W := W) (M := M) (B := B) hF step).step
                      ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                        ⟨emitted.length, hemW⟩, acc⟩ cfg.frames =
                      .internal
                        ⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                          ⟨idxR, hidxRW⟩, outBase, ⟨emitted₁.length / B, hdiv_em₁_leW⟩,
                          ⟨emitted₁.length, hem₁W⟩, s'⟩ frames₂ := by
                    have hdiv_fin : (⟨emitted.length / B, hdivW⟩ : Fin W) =
                        ⟨emitted₁.length / B, hdiv_em₁_leW⟩ := Fin.ext hdiv_em₁.symm
                    dsimp only at hs0
                    simp only [show ¬ B ≤ (cfg.frames ⟨2, by omega⟩ ++ [z]).length from hflush,
                      ↓reduceIte] at hs0
                    rw [← hdiv_fin]
                    exact hs0
                  have hstep := EMExecFrom.of_internal hint hwf₂.1 hrest
                  have hstep' : EMExecFrom (emTwoStreamCore (W := W) (M := M) (B := B) hF step)
                      (⟨0, baseL, ⟨remL, hremLW⟩, ⟨idxL, hidxLW⟩, baseR, ⟨remR, hremRW⟩,
                        ⟨idxR, hidxRW⟩, outBase, ⟨emitted.length / B, hdivW⟩,
                        ⟨emitted.length, hemW⟩, acc⟩, cfg)
                      (((runTwoStream step s' (xs' ++ xs.drop (idxL * B))
                          (ys' ++ ys.drop (idxR * B))).1,
                        ⟨(emitted₁ ++ (runTwoStream step s' (xs' ++ xs.drop (idxL * B))
                          (ys' ++ ys.drop (idxR * B))).2).length, by
                          have := runTwoStream_length_le step s' (xs' ++ xs.drop (idxL * B))
                            (ys' ++ ys.drop (idxR * B))
                          simp only [List.length_append] at this ⊢; omega⟩), cfg')
                      (remL + remR + (numBlocks B (emitted₁ ++ (runTwoStream step s'
                        (xs' ++ xs.drop (idxL * B)) (ys' ++ ys.drop (idxR * B))).2).length -
                        emitted.length / B)) := by
                    simpa only [hf0_2, hf1_2, hdiv_em₁] using hstep
                  exact ⟨cfg', by simpa only [hrun_step', htot_eq] using hstep',
                    by simpa only [hf0_2, hf1_2, hrun_step', htot_eq] using hds',
                    by simpa only [hf0_2, hf1_2, hrun_step', htot_eq] using hout'⟩

/-- Exact operational specification of `emTwoStream`: merges/joins/concatenates `xs` (at `baseL`)
and `ys` (at `baseR`) into `out = (runTwoStream step initAcc xs ys).2` (at `outBase`) in
`numBlocks B xs.length + numBlocks B ys.length + numBlocks B out.length` I/Os! -/
theorem emTwoStream_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {S : Type} [BoundedCtrl W S]
    (step : S → Option (EMElem W) → Option (EMElem W) → S × Bool × Bool × Option (EMElem W))
    {baseL baseR outBase : Fin W} {xs ys : List (EMElem W)}
    (hlenW : xs.length + ys.length < W)
    (hdisjL : outBase.val + numBlocks B (xs.length + ys.length) ≤ baseL.val ∨
      baseL.val + numBlocks B xs.length ≤ outBase.val)
    (hdisjR : outBase.val + numBlocks B (xs.length + ys.length) ≤ baseR.val ∨
      baseR.val + numBlocks B ys.length ≤ outBase.val)
    (initAcc : S) (cfg : EMConfig W (M / B))
    (hwf : cfg.WellFormed B)
    (hsliceL : DiskSlice cfg.disk B baseL.val xs)
    (hsliceR : DiskSlice cfg.disk B baseR.val ys) :
    let res := runTwoStream step initAcc xs ys
    ∃ cfg',
      (emTwoStream (W := W) (M := M) (B := B) hF step).Run
        (baseL, ⟨numBlocks B xs.length, by
          have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          baseR, ⟨numBlocks B ys.length, by
          have := numBlocks_le_self (B := B) (N := ys.length) hB; omega⟩,
          outBase, initAcc) cfg
        (res.1, ⟨res.2.length, by
          dsimp only [res]; have := runTwoStream_length_le step initAcc xs ys; omega⟩) cfg'
        (numBlocks B xs.length + numBlocks B ys.length + numBlocks B res.2.length) ∧
      DiskSlice cfg'.disk B outBase.val res.2 ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B res.2.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  have hnbL : numBlocks B xs.length < W := by
    have := numBlocks_le_self (B := B) (N := xs.length) hB; omega
  have hnbR : numBlocks B ys.length < W := by
    have := numBlocks_le_self (B := B) (N := ys.length) hB; omega
  let f0 : Fin (M / B) := ⟨0, by omega⟩
  let f1 : Fin (M / B) := ⟨1, by omega⟩
  let f2 : Fin (M / B) := ⟨2, by omega⟩
  let frames0 := updateAt (updateAt (updateAt cfg.frames f0 []) f1 []) f2 []
  have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
  have hf02 : f0 ≠ f2 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)
  have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
  have hwf0 : (EMConfig.mk frames0 cfg.disk).WellFormed B := by
    refine ⟨fun slot => ?_, hwf.2⟩
    by_cases hs2 : slot = f2
    · subst hs2; simp [frames0]
    · by_cases hs1 : slot = f1
      · subst hs1; simp [frames0, hs2]
      · by_cases hs0 : slot = f0
        · subst hs0; simp [frames0, hs1, hs2]
        · simp [frames0, hs0, hs1, hs2, hwf.1 slot]
  obtain ⟨cfg', hrun, hds, hout⟩ :=
    emTwoStreamCore_loop_run hB hF step hlenW hdisjL hdisjR
      (remL := numBlocks B xs.length) (idxL := 0) (remR := numBlocks B ys.length) (idxR := 0)
      (by omega) (by omega) initAcc [] ⟨frames0, cfg.disk⟩ hwf0 hsliceL hsliceR
      (by simp [frames0, f0, f1, f2, hf01, hf02, hf12])
      (by simp [frames0, f2]) (by intro j hj; simp at hj)
  refine ⟨cfg', ?_, by simpa [frames0, f0, f1, f2, hf01, hf02, hf12] using hds,
    by simpa [frames0, f0, f1, f2, hf01, hf02, hf12] using hout⟩
  exact emTwoStream_run_of_core_exec hF step hwf
    (by simpa [frames0, f0, f1, f2, hf01, hf02, hf12] using hrun)

end Papers.arxiv_2210_13057
