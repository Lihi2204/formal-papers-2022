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

public import Papers.arxiv_2210_13057.EMMonoStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External-Memory Deterministic 2-Coloring of Monotone Paths (`emMonoColor`)

This module formalizes deterministic external-memory 2-coloring of an injective strictly increasing
partial successor function `next : Fin N → Option (Fin N)` (maximum in-degree `≤ 1`, out-degree
`≤ 1`, `next u = some w → u < w`) in `≤ 64 * sortIO M B N` I/Os and `25 * numBlocks B N` scratch
blocks under `1 ≤ B` and `8 ≤ M / B` (zero tall-cache assumption), via `k = monoK M B`-way
multi-way recursion (`emMonoColorRec`) calling `emCompact`, `emMonoLeaf`, and `emDistributeK`.

This provides the core deterministic external-memory symmetry-breaking primitive needed for
`emIndepSet` and `emCycleRank` and hence Euler-tour bipartiteness certification (`lem_cycle`,
Lemma 4 of `arXiv:2210.13057`).
-/

public section

namespace Papers.arxiv_2210_13057

/-- Inductive loop lemma over remaining chunks `r = c - j` using `emMonoColorRec_split_step`. -/
private theorem emMonoColorRec_split_loop {W M B N : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hNW : N < W) {next : Fin N → Option (Fin N)}
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {d' : ℕ} (ih : MonoRecSpec hB hF8 hNW next d')
    {lo len arcBase inMsgBase inMsgBlks colOutBase outMsgBase scrBase : Fin W}
    {cfg : EMConfig W (M / B)}
    (hhi : lo.val + len.val ≤ N)
    (sb : SplitBounds (monoK M B) B d' len.val)
    (harcW : arcBase.val + numBlocks B len.val < W)
    (hcolW : colOutBase.val + numBlocks B len.val < W)
    (hscrW : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) < W)
    (hdisj_ca : colOutBase.val + numBlocks B len.val ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ colOutBase.val)
    (hdisj_co : outMsgBase.val + numBlocks B len.val ≤ colOutBase.val ∨
      colOutBase.val + numBlocks B len.val ≤ outMsgBase.val)
    (hdisj_sa : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ arcBase.val ∨
      arcBase.val + numBlocks B len.val ≤ scrBase.val)
    (hdisj_sc : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤
      colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ scrBase.val)
    (hdisj_so : scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤
      outMsgBase.val ∨ outMsgBase.val + numBlocks B len.val ≤ scrBase.val) :
    let stepBlks := (monoK M B) ^ (d' + 1)
    let step := stepBlks * B
    let c := numBlocks step len.val
    let inp : MonoIn W :=
      ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
    ∀ (r j : ℕ) (hr : 1 ≤ r) (hrj : j + r = c)
      (bBlks : Fin (monoK M B + 1) → Fin W) (cfgJ : EMConfig W (M / B)),
      SplitLoopInv next d' lo len arcBase colOutBase outMsgBase scrBase cfg sb.c_le_k j bBlks cfgJ →
      ∃ (outMsgs : List (EMElem W)) (cfg' : EMConfig W (M / B)) (ioL : ℕ)
        (hout_ex : IsExactMsgs W next lo.val (lo.val + len.val) (lo.val + len.val) N outMsgs),
        (emMonoLoopBody hF8 stepBlks (emMonoColorRec hF8 d')).loop.Run
          (false, inp, ⟨j, by
            have := numBlocks_le_self (B := step) (N := len.val) sb.step_pos; omega⟩, bBlks)
          cfgJ
          ⟨numBlocks B outMsgs.length, by
            have h1 : outMsgs.length ≤ len.val := by
              have := isExactMsgs_length_le_src hout_ex; omega
            have h2 := numBlocks_le_self (B := B) (N := outMsgs.length) hB; omega⟩
          cfg' ioL ∧
        ioL ≤ (16 * d' + 8) * (numBlocks B len.val - j * stepBlks) + r * (2 * c + 1) +
          2 * numBlocks B len.val + c ∧
        DiskSlice cfg'.disk B colOutBase.val (colorSlice W next lo.val len.val) ∧
        DiskSlice cfg'.disk B outMsgBase.val outMsgs ∧
        (∀ a,
          (a < colOutBase.val ∨ colOutBase.val + numBlocks B len.val ≤ a) →
          (a < outMsgBase.val ∨ outMsgBase.val + numBlocks B outMsgs.length ≤ a) →
          (a < scrBase.val ∨
            scrBase.val + monoScrNeed (monoK M B) (d' + 1) (numBlocks B len.val) ≤ a) →
          cfg'.disk a = cfg.disk a) := by
  dsimp only
  set k := monoK M B
  set Q := numBlocks B len.val
  set stepBlks := k ^ (d' + 1)
  set step := stepBlks * B
  set c := numBlocks step len.val
  set slotSz := stepBlks + c
  set rawOutBase := scrBase.val + c * slotSz
  have hstep_pos : 1 ≤ step := sb.step_pos
  have hc_le_k : c ≤ k := sb.c_le_k
  have hc_ge_2 : 2 ≤ c := sb.c_ge_2
  have hcm1_step_lt : (c - 1) * step < len.val := sb.cm1_step_lt
  have hcm1_sb_lt : (c - 1) * stepBlks < Q := sb.cm1_sb_lt
  have hlen_le_cstep : len.val ≤ c * step := sb.len_le_cstep
  have hc_le_sb : c ≤ stepBlks := sb.c_le_sb
  have hmin_c : min k c = c := min_eq_right hc_le_k
  have hcslot_le : c * slotSz ≤ 4 * Q := sb.cslot_le
  have hS_eq : monoScrNeed k (d' + 1) Q = 8 * Q + monoScrNeed k d' stepBlks := sb.scr_eq
  have hscrW' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) < W := by rwa [← hS_eq]
  have hdisj_so' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ outMsgBase.val ∨
      outMsgBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
  have hc_lt_Q : c < Q := by
    have : 1 * stepBlks ≤ (c - 1) * stepBlks := Nat.mul_le_mul_right stepBlks (by omega)
    omega
  have hrawW : rawOutBase < W := by omega
  let rawOutF : Fin W := ⟨rawOutBase, hrawW⟩
  have hfn_raw : finOfNat W rawOutBase = rawOutF := Fin.ext (finOfNat_val hrawW)
  let inp : MonoIn W :=
    ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r' ih_r =>
      intro j _ hrj bBlks cfgJ hinv
      have hrj' : j + (r' + 1) = c := hrj
      have hj : j < c := by omega
      obtain ⟨bBlks', cfg₃, ioStep, hioStep, hwf₃, harcs₃, hcols₃, hlt₃, hbuck₃, hov₃, hpres₃,
        hpref⟩ :=
        emMonoColorRec_split_step hB hF8 hNW hindeg ih (inMsgBase := inMsgBase)
          (inMsgBlks := inMsgBlks) hhi sb harcW hcolW hscrW
          hdisj_ca hdisj_sa hdisj_sc hj hinv
      set lenJ := min step (len.val - j * step)
      set QJ := numBlocks B lenJ
      have hioStep' : ioStep ≤ (16 * d' + 8) * QJ + (2 * c + 1) := hioStep
      have hjstep_lt_len : j * step < len.val := by
        have : j * step ≤ (c - 1) * step := Nat.mul_le_mul_right step (by omega)
        omega
      have hhiJ_eq : lo.val + j * step + lenJ = min (lo.val + len.val) (lo.val + (j + 1) * step) :=
        by
          have : (j + 1) * step = j * step + step := by ring
          omega
      cases r' with
      | zero =>
          have hj_last : j + 1 = c := by omega
          have hhiJ_last : lo.val + j * step + lenJ = lo.val + len.val := by
            rw [hhiJ_eq, hj_last]; exact min_eq_left (by omega)
          have hov₃' : IsExactMsgs W next lo.val (lo.val + j * step + lenJ) (lo.val + len.val) N
              ((List.range (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
                fun t => cfg₃.disk (rawOutBase + t)) ∧
              (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val ≤
                ((List.range (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
                  fun t => cfg₃.disk (rawOutBase + t)).length / B + (j + 1) := hov₃
          rw [hhiJ_last] at hov₃'
          obtain ⟨hout_ex, hqo_le⟩ := hov₃'
          set outMsgs := (List.range (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
            fun t => cfg₃.disk (rawOutBase + t)
          have hout_len : outMsgs.length ≤ len.val := by
            have := isExactMsgs_length_le_src hout_ex; omega
          have hout_nb : numBlocks B outMsgs.length ≤ Q := numBlocks_mono hout_len
          have hdivO : outMsgs.length / B ≤ Q := (div_le_numBlocks hB).trans hout_nb
          have hdisj_fin : outMsgBase.val + numBlocks B outMsgs.length ≤ rawOutF.val ∨
              rawOutF.val + (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val ≤ outMsgBase.val := by
            rcases hdisj_so' with h | h
            · right; dsimp only [rawOutF]; omega
            · left; dsimp only [rawOutF]; omega
          obtain ⟨cfg₄, hcomp₄, hds_out₄, hpres₄⟩ :=
            emCompact_run hB (by omega : 3 ≤ M / B) (inBase := rawOutF)
              (outBase := outMsgBase) (Q := (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val)
              (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).isLt hwf₃
              (by omega : outMsgs.length < W) hdisj_fin
          have hcol_all : DiskSlice cfg₄.disk B colOutBase.val
              (colorSlice W next lo.val len.val) := by
            refine diskSlice_colorSlice_assemble hB sb.sb_pos sb.len_le_cstep fun i hi => ?_
            have hi_c : i < c := hi
            refine (hcols₃ i (by omega)).frame_unchanged fun t ht => ?_
            rw [colorSlice_length] at ht
            change t < numBlocks B (min step (len.val - i * step)) at ht
            have hi_sb : i * stepBlks + numBlocks B (min step (len.val - i * step)) ≤ Q := by
              have hsc : numBlocks B (min step (len.val - i * step)) =
                  if i + 1 < c then stepBlks else Q - i * stepBlks := splitChunk_numBlocks hB sb hi
              rw [hsc]; split_ifs with hlt
              · have h1 : (i + 1) * stepBlks ≤ (c - 1) * stepBlks :=
                  Nat.mul_le_mul_right stepBlks (by omega)
                have h2 : (i + 1) * stepBlks = i * stepBlks + stepBlks := by ring
                omega
              · have hieq : i = c - 1 := by omega
                rw [hieq]; omega
            have hdisj_co' : outMsgBase.val + Q ≤ colOutBase.val ∨
                colOutBase.val + Q ≤ outMsgBase.val := hdisj_co
            have hflat_eq : ((List.range (bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
                fun t => cfg₃.disk (rawOutF.val + t)) = outMsgs := rfl
            change cfg₄.disk (colOutBase.val + i * stepBlks + t) =
              cfg₃.disk (colOutBase.val + i * stepBlks + t)
            exact hpres₄ _ (by
              rw [hflat_eq]; rcases hdisj_co' with h | h <;> [right; left] <;> omega)
          have hQJ_rem : QJ = Q - j * stepBlks := by
            have h : QJ = if j + 1 < c then stepBlks else Q - j * stepBlks :=
              splitChunk_numBlocks hB sb hj
            simpa only [show ¬ (j + 1 < c) by omega, ↓reduceIte] using h
          refine ⟨outMsgs, cfg₄,
            ioStep + ((bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val + numBlocks B outMsgs.length),
            hout_ex, ?_, ?_, hcol_all, hds_out₄, fun a ha1 ha2 ha3 => ?_⟩
          · apply EMProg.run_loop_done
            refine hpref ?_
            rw [emMonoStage3Tail_eq_comp]
            rw [← Nat.zero_add
              ((bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val + numBlocks B outMsgs.length)]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            have hdisp :
                ((if j + 1 < min k (numBlocks (stepBlks * B) len.val) then
                  Sum.inl (Sum.inl (false, inp, finOfNat W (j + 1), bBlks'))
                else
                  Sum.inr (finOfNat W (scrBase.val + min k (numBlocks (stepBlks * B) len.val) *
                    (stepBlks + min k (numBlocks (stepBlks * B) len.val))),
                    bBlks' ⟨min k (numBlocks (stepBlks * B) len.val), by omega⟩, outMsgBase)) :
                  (MonoLoopSt W k ⊕ Fin W) ⊕ (Fin W × Fin W × Fin W)) =
                Sum.inr (rawOutF, bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩, outMsgBase) := by
              have hnot : ¬ (j + 1 < min k (numBlocks (stepBlks * B) len.val)) := by
                change ¬ (j + 1 < min k c); rw [hmin_c]; omega
              simp only [hnot, ↓reduceIte]
              have h1 : finOfNat W (scrBase.val + min k (numBlocks (stepBlks * B) len.val) *
                  (stepBlks + min k (numBlocks (stepBlks * B) len.val))) = rawOutF := by
                change finOfNat W (scrBase.val + min k c * (stepBlks + min k c)) = rawOutF
                rw [hmin_c]; exact hfn_raw
              have h2 : bBlks' ⟨min k (numBlocks (stepBlks * B) len.val), by omega⟩ =
                  bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩ :=
                congrArg bBlks' (Fin.ext hmin_c)
              exact congrArg Sum.inr (congrArg₂ Prod.mk h1 (congrArg₂ Prod.mk h2 rfl))
            dsimp only [inp]; rw [hdisp]
            apply EMProg.run_cond_inr
            rw [← Nat.add_zero
              ((bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val + numBlocks B outMsgs.length)]
            exact EMProg.run_comp hwf₃ hcomp₄ (EMProg.run_pure Sum.inr _ cfg₄)
          · change ioStep + ((bBlks' ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val +
              numBlocks B outMsgs.length) ≤
              (16 * d' + 8) * (Q - j * stepBlks) + 1 * (2 * c + 1) + 2 * Q + c
            rw [← hQJ_rem]; omega
          · rw [hpres₄ a ha2, hpres₃ a ha1 ha3]
      | succ r'' =>
          have hj1_lt : j + 1 < c := by omega
          have hhiJ_step : lo.val + j * step + lenJ = lo.val + (j + 1) * step := by
            have h1 : (j + 1) * step ≤ (c - 1) * step := Nat.mul_le_mul_right step (by omega)
            rw [hhiJ_eq]; exact min_eq_right (by omega)
          have hinv' : SplitLoopInv next d' lo len arcBase colOutBase outMsgBase scrBase cfg
              sb.c_le_k (j + 1) bBlks' cfg₃ :=
            ⟨hwf₃, harcs₃, hcols₃, hlt₃,
              fun b hb1 hb2 => by
                have hb := hbuck₃ b hb1 hb2
                rw [hhiJ_step] at hb
                exact hb,
              by
                have ho := hov₃
                rw [hhiJ_step] at ho
                exact ho,
              hpres₃⟩
          obtain ⟨outMsgs, cfg₄, ioRest, hout_ex, hrest, hioRest, hcol₄, hout₄, hpres₄⟩ :=
            ih_r (j + 1) (by omega) (by omega) bBlks' cfg₃ hinv'
          have hioRest' : ioRest ≤
              (16 * d' + 8) * (Q - (j + 1) * stepBlks) + (r'' + 1) * (2 * c + 1) + 2 * Q + c :=
            hioRest
          have hfn_j1 : finOfNat W (j + 1) = ⟨j + 1, by
            have := numBlocks_le_self (B := step) (N := len.val) hstep_pos; omega⟩ :=
            Fin.ext (finOfNat_val (by
              have := numBlocks_le_self (B := step) (N := len.val) hstep_pos; omega))
          have hQJ_sb : QJ = stepBlks := by
            have h : QJ = if j + 1 < c then stepBlks else Q - j * stepBlks :=
              splitChunk_numBlocks hB sb hj
            simpa only [hj1_lt, ↓reduceIte] using h
          have hsub_eq : Q - j * stepBlks = QJ + (Q - (j + 1) * stepBlks) := by
            have h1 : (j + 1) * stepBlks = j * stepBlks + stepBlks := by ring
            have h2 : (j + 1) * stepBlks ≤ (c - 1) * stepBlks :=
              Nat.mul_le_mul_right stepBlks (by omega)
            omega
          have hio_tot : (ioStep + 0) + ioRest ≤
              (16 * d' + 8) * (Q - j * stepBlks) + (r'' + 2) * (2 * c + 1) + 2 * Q + c := by
            have hmul1 : (16 * d' + 8) * (Q - j * stepBlks) =
                (16 * d' + 8) * QJ + (16 * d' + 8) * (Q - (j + 1) * stepBlks) := by
              rw [hsub_eq, Nat.mul_add]
            have hmul2 : (r'' + 2) * (2 * c + 1) =
                (2 * c + 1) + (r'' + 1) * (2 * c + 1) := by ring
            omega
          refine ⟨outMsgs, cfg₄, (ioStep + 0) + ioRest, hout_ex, ?_, hio_tot, hcol₄, hout₄, hpres₄⟩
          refine EMProg.run_loop_step hinv.wf (hpref ?_) hrest
          rw [emMonoStage3Tail_eq_comp]
          refine EMProg.run_comp (io₁ := 0) (io₂ := 0) hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          have hdisp :
              ((if j + 1 < min k (numBlocks (stepBlks * B) len.val) then
                Sum.inl (Sum.inl (false, inp, finOfNat W (j + 1), bBlks'))
              else
                Sum.inr (finOfNat W (scrBase.val + min k (numBlocks (stepBlks * B) len.val) *
                  (stepBlks + min k (numBlocks (stepBlks * B) len.val))),
                  bBlks' ⟨min k (numBlocks (stepBlks * B) len.val), by omega⟩, outMsgBase)) :
                (MonoLoopSt W k ⊕ Fin W) ⊕ (Fin W × Fin W × Fin W)) =
              Sum.inl (Sum.inl (false, inp, ⟨j + 1, by
                have := numBlocks_le_self (B := step) (N := len.val) hstep_pos; omega⟩, bBlks')) :=
            by
              have hlt' : j + 1 < min k (numBlocks (stepBlks * B) len.val) := by
                change j + 1 < min k c; rw [hmin_c]; exact hj1_lt
              simp only [hlt', ↓reduceIte, hfn_j1]
          dsimp only [inp]; rw [hdisp]
          exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg₃)

/-- Operational correctness and I/O bound of `emMonoColorRec` at arbitrary depth `d`. -/
private theorem emMonoColorRec_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (hW2 : 2 ≤ W) {N : ℕ} (hNW : N < W) {next : Fin N → Option (Fin N)}
    (hmono : ∀ u w, next u = some w → u.val < w.val)
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂) :
    ∀ d, MonoRecSpec (W := W) (M := M) (B := B) hB hF8 hNW next d := by
  intro d
  induction d with
  | zero =>
      intro lo len arcBase inMsgBase colOutBase outMsgBase scrBase inMsgs cfg
        hhi hQk harcW hcolW houtW _ _ hdisj_co _ _ _ _ hwf hin harcs hmsgs
      dsimp only
      have hin_len : inMsgs.length ≤ len.val := by
        have := isExactMsgs_length_le_dst hNW hin; omega
      have hinW : inMsgs.length < W := by omega
      have harc_len : (arcSlice W next lo.val len.val).length = len.val :=
        arcSlice_length W next lo.val len.val
      have hQk1 : numBlocks B len.val ≤ monoK M B := by
        simpa only [Nat.zero_add, pow_one] using hQk
      have harcs_k : numBlocks B (arcSlice W next lo.val len.val).length ≤ monoK M B := by
        rw [harc_len]; exact hQk1
      have hmsgs_k : numBlocks B inMsgs.length ≤ monoK M B :=
        (numBlocks_mono hin_len).trans hQk1
      have hhiW : lo.val + len.val < W := by omega
      have hQW : numBlocks B len.val < W := by
        have := numBlocks_le_self (B := B) (N := len.val) hB; omega
      have hfn_hi : finOfNat W (lo.val + len.val) = ⟨lo.val + len.val, hhiW⟩ :=
        Fin.ext (finOfNat_val hhiW)
      have hfn_Q : finOfNat W (numBlocks B len.val) = ⟨numBlocks B len.val, hQW⟩ :=
        Fin.ext (finOfNat_val hQW)
      obtain ⟨cfg', hleaf, hcol_ds, hout_ds, hpres⟩ :=
        emMonoLeaf_run hB hF8 (hi := ⟨lo.val + len.val, hhiW⟩) (arcBase := arcBase)
          (msgBase := inMsgBase) (colOutBase := colOutBase) (outMsgBase := outMsgBase)
          (by rw [harc_len]; omega) hinW harcs_k hmsgs_k
          (by rw [harc_len]; exact hdisj_co) hwf harcs hmsgs
      have ⟨hres1, hres2⟩ := monoLeafPure_spec hNW hW2 hmono hindeg hhi hin
      set res := monoLeafPure (lo.val + len.val) (arcSlice W next lo.val len.val) inMsgs
      have hout_len : res.2.length ≤ len.val := by
        have := isExactMsgs_length_le_src hres2; omega
      have hout_nb : numBlocks B res.2.length ≤ numBlocks B len.val := numBlocks_mono hout_len
      have hin_nb : numBlocks B inMsgs.length ≤ numBlocks B len.val := numBlocks_mono hin_len
      refine ⟨res.2, cfg', numBlocks B (arcSlice W next lo.val len.val).length +
          numBlocks B inMsgs.length + numBlocks B (arcSlice W next lo.val len.val).length +
          numBlocks B res.2.length, hres2, ?_, ?_, ?_, hout_ds, fun a ha1 ha2 _ => ?_⟩
      · rw [emMonoColorRec_zero]
        rw [← Nat.zero_add (_ + _)]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        dsimp only; rw [hfn_hi, hfn_Q]
        simpa only [harc_len] using hleaf
      · rw [harc_len]; simp only [Nat.zero_min, Nat.mul_zero, Nat.zero_add]; omega
      · rw [← hres1]; exact hcol_ds
      · exact hpres a (by rw [harc_len]; exact ha1) ha2
  | succ d' ih =>
      intro lo len arcBase inMsgBase colOutBase outMsgBase scrBase inMsgs cfg
        hhi hQk harcW hcolW houtW hscrW hdisj_ca hdisj_co hdisj_sa hdisj_si hdisj_sc hdisj_so
        hwf hin harcs hmsgs
      dsimp only
      set k := monoK M B
      set Q := numBlocks B len.val
      set stepBlks := k ^ (d' + 1)
      set step := stepBlks * B
      have hk2 : 2 ≤ k := two_le_monoK hF8
      have hin_len : inMsgs.length ≤ len.val := by
        have := isExactMsgs_length_le_dst hNW hin; omega
      have hin_nbW : numBlocks B inMsgs.length < W := by
        have := numBlocks_le_self (B := B) (N := inMsgs.length) hB; omega
      have hQ_le_sb_iff : len.val ≤ step ↔ Q ≤ stepBlks := by
        constructor
        · intro hle; exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
        · intro hle; exact (le_numBlocks_mul hB).trans (Nat.mul_le_mul_right B hle)
      by_cases hfast : len.val ≤ step
      · have hQ_le_sb : Q ≤ stepBlks := hQ_le_sb_iff.mp hfast
        have hS_eq : monoScrNeed k (d' + 1) Q = monoScrNeed k d' Q := by
          rw [monoScrNeed_succ]; simp [hQ_le_sb, stepBlks]
        rw [hS_eq] at hscrW hdisj_sa hdisj_si hdisj_sc hdisj_so
        obtain ⟨outMsgs, cfg', io, hout_ex, hrun_c, hio_c, hcol_ds, hout_ds, hpres_c⟩ :=
          ih lo len arcBase inMsgBase colOutBase outMsgBase scrBase inMsgs cfg
            hhi hQ_le_sb harcW hcolW houtW hscrW hdisj_ca hdisj_co hdisj_sa hdisj_si hdisj_sc
            hdisj_so hwf hin harcs hmsgs
        have hio_bound : io ≤ (16 * min (d' + 1) (Nat.log k Q) + 4) * Q := by
          have : 16 * min d' (Nat.log k Q) + 4 ≤ 16 * min (d' + 1) (Nat.log k Q) + 4 := by omega
          exact hio_c.trans (Nat.mul_le_mul_right Q this)
        refine ⟨outMsgs, cfg', io, hout_ex, ?_, hio_bound, hcol_ds, hout_ds,
          fun a ha1 ha2 ha3 => hpres_c a ha1 ha2 (by rwa [← hS_eq])⟩
        rw [emMonoColorRec_succ]
        rw [← Nat.zero_add io]
        let inpFast : MonoIn W :=
          ((lo, len), (arcBase, inMsgBase, ⟨numBlocks B inMsgs.length, hin_nbW⟩,
            colOutBase, outMsgBase, scrBase))
        let stFast : MonoLoopSt W k :=
          (true, inpFast, ⟨0, NeZero.pos W⟩, fun _ => ⟨0, NeZero.pos W⟩)
        have hsetup_fast : (emMonoSetup (W := W) (M := M) (B := B) hF8 stepBlks).Run
            inpFast cfg stFast cfg 0 := by
          rw [emMonoSetup_eq_comp]
          refine EMProg.run_comp (io₁ := 0) (io₂ := 0) hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [show len.val ≤ stepBlks * B from hfast, ↓reduceIte, stFast, inpFast]
          exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg)
        refine EMProg.run_comp hwf hsetup_fast ?_
        apply EMProg.run_loop_done
        rw [emMonoLoopBody_eq_comp]
        rw [← Nat.zero_add io]
        have hst1_fast : (emMonoStage1 (W := W) (M := M) (B := B) hF8 stepBlks).Run
            stFast cfg (stFast, inpFast) cfg 0 := by
          rw [emMonoStage1_eq_comp]
          refine EMProg.run_comp (io₁ := 0) (io₂ := 0) hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [↓reduceIte, stFast]
          exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg)
        refine EMProg.run_comp hwf hst1_fast ?_
        rw [← Nat.add_zero io]
        refine EMProg.run_comp hwf (EMProg.run_first _ hrun_c) ?_
        rw [emMonoStage3_eq_comp]
        refine EMProg.run_comp (io₁ := 0) (io₂ := 0) (hrun_c.wellFormed hwf)
          (EMProg.run_pure _ _ cfg') ?_
        simp only [↓reduceIte, stFast]
        exact EMProg.run_cond_inl (EMProg.run_pure Sum.inr _ cfg')
      · have hsb_lt_Q : stepBlks < Q := by
          by_contra hle; exact hfast (hQ_le_sb_iff.mpr (Nat.le_of_not_lt hle))
        have sb := mkSplitBounds hB hk2 hQk hsb_lt_Q
        set c := numBlocks step len.val
        set slotSz := stepBlks + c
        set rawOutBase := scrBase.val + c * slotSz
        set overSz := Q + c
        have hstep_pos : 1 ≤ step := sb.step_pos
        have hlen_gt_step : step < len.val := sb.len_gt_step
        have hc_le_k : c ≤ k := sb.c_le_k
        have hc_ge_2 : 2 ≤ c := sb.c_ge_2
        have hlen_le_cstep : len.val ≤ c * step := sb.len_le_cstep
        have hc_le_sb : c ≤ stepBlks := sb.c_le_sb
        have hcc_le : c * c ≤ 2 * Q := sb.cc_le
        have hmin_c : min k c = c := min_eq_right hc_le_k
        have hcslot_le : c * slotSz ≤ 4 * Q := sb.cslot_le
        have hS_eq : monoScrNeed k (d' + 1) Q = 8 * Q + monoScrNeed k d' stepBlks := sb.scr_eq
        have hscrW' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) < W := by rwa [← hS_eq]
        have hdisj_sa' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ arcBase.val ∨
            arcBase.val + Q ≤ scrBase.val := by rwa [← hS_eq]
        have hdisj_si' : scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ inMsgBase.val ∨
            inMsgBase.val + numBlocks B inMsgs.length ≤ scrBase.val := by rwa [← hS_eq]
        have hhiW : lo.val + len.val < W := by omega
        have hstepW : step < W := by omega
        have hcW : c < W := by have := numBlocks_le_self (B := step) (N := len.val) hstep_pos; omega
        have hslotSzW : slotSz < W := by omega
        have hrawW : rawOutBase < W := by omega
        let hiF : Fin W := ⟨lo.val + len.val, hhiW⟩
        let stepF : Fin W := ⟨step, hstepW⟩
        let cF : Fin W := ⟨c, hcW⟩
        let slotSzF : Fin W := ⟨slotSz, hslotSzW⟩
        let rawOutF : Fin W := ⟨rawOutBase, hrawW⟩
        have hfn_hi : finOfNat W (lo.val + len.val) = hiF := Fin.ext (finOfNat_val hhiW)
        have hfn_step : finOfNat W step = stepF := Fin.ext (finOfNat_val hstepW)
        have hfn_c : finOfNat W c = cF := Fin.ext (finOfNat_val hcW)
        have hfn_slotSz : finOfNat W slotSz = slotSzF := Fin.ext (finOfNat_val hslotSzW)
        have hfn_raw : finOfNat W rawOutBase = rawOutF := Fin.ext (finOfNat_val hrawW)
        have hdisj_ov : rawOutF.val + overSz ≤ scrBase.val ∨
            scrBase.val + cF.val * slotSzF.val ≤ rawOutF.val := Or.inr le_rfl
        let bBlksInit : Fin (k + 1) → Fin W := fun _ => ⟨0, NeZero.pos W⟩
        have hfit0 : ∀ b : Fin (k + 1), b.val ≤ cF.val →
            let totB := inMsgs.filter
              (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))
            (bBlksInit b).val + numBlocks B totB.length ≤
              (if b.val < cF.val then slotSzF.val else overSz) ∧
            (bBlksInit b).val + numBlocks B totB.length < W := by
          intro b hb; dsimp only [bBlksInit, cF, slotSzF, hiF, stepF] at hb ⊢
          by_cases hbc : b.val < c
          · simp only [hbc, ↓reduceIte]
            have hex := isExactMsgs_filter_bucket_lt hNW hstep_pos le_rfl
              (by omega : lo.val + len.val ≤ lo.val + c * step) hbc hin
            have hlenB := isExactMsgs_length_le_dst hNW hex
            have hnbB : numBlocks B (inMsgs.filter
                (fun e => decide (bucketOf lo.val (lo.val + len.val) step c e = b.val))).length ≤
                stepBlks := by
              have hle : (inMsgs.filter
                  (fun e => decide (bucketOf lo.val (lo.val + len.val) step c e = b.val))).length ≤
                  step := by
                have : (b.val + 1) * step = b.val * step + step := by ring
                omega
              exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
            omega
          · simp only [hbc, ↓reduceIte]
            have hb_eq : b.val = c := by omega
            have hex := isExactMsgs_filter_bucket_eq hNW hstep_pos le_rfl
              (by omega : lo.val + len.val ≤ lo.val + c * step) hin
            have hnil := isExactMsgs_eq_nil_of_empty hex (by omega)
            rw [hb_eq, hnil, List.length_nil, numBlocks_zero]; omega
        obtain ⟨cfg₀, io₀, hdist₀, hio₀, hds₀, hpres₀⟩ :=
          emDistributeK_run hB hF8 (inBase := inMsgBase) (lo := lo) (hi := hiF) (stepSz := stepF)
            (c := cF) (outBase0 := scrBase) (slotSz := slotSzF) (outOver := rawOutF)
            (overSz := overSz) hc_le_k (by omega : inMsgs.length < W) hdisj_ov
            (fun b hb => by
              have hbd_end : bucketAddr scrBase.val slotSzF.val rawOutF.val cF.val b.val +
                  (if b.val < cF.val then slotSzF.val else overSz) ≤
                  scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) := by
                rw [bucketAddr_eq_ite]
                by_cases hbc : b.val < cF.val
                · simp only [hbc, ↓reduceIte]
                  have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
                    Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
                  have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
                  dsimp only [slotSzF, cF] at *; omega
                · simp only [hbc, ↓reduceIte]; dsimp only [rawOutF]; omega
              have hbd_ge : scrBase.val ≤
                  bucketAddr scrBase.val slotSzF.val rawOutF.val cF.val b.val := by
                rw [bucketAddr_eq_ite]; split_ifs
                · exact Nat.le_add_right _ _
                · dsimp only [rawOutF]; exact Nat.le_add_right _ _
              rcases hdisj_si' with h | h <;> [left; right] <;> omega)
            bBlksInit hfit0 hwf hmsgs
        have hwf₀ : cfg₀.WellFormed B := hdist₀.wellFormed hwf
        let bBlks0 : Fin (k + 1) → Fin W := fun b =>
          if hb : b.val ≤ cF.val then
            ⟨0 + numBlocks B (inMsgs.filter
              (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))).length,
              (hfit0 b hb).2⟩
          else bBlksInit b
        have hinv₀ : SplitLoopInv next d' lo len arcBase colOutBase outMsgBase scrBase cfg
            sb.c_le_k 0 bBlks0 cfg₀ := by
          refine ⟨hwf₀, ?_, fun _ h => by omega, fun _ h => by omega, ?_, ?_, ?_⟩
          · refine harcs.frame_unchanged fun t ht => hpres₀ _ fun b hb => ?_
            rw [arcSlice_length] at ht
            have hfb := hfit0 b hb
            rw [bucketAddr_eq_ite]
            by_cases hbc : b.val < cF.val
            · simp only [hbc, ↓reduceIte] at hfb ⊢
              have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
                Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
              have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
              dsimp only [slotSzF, cF, bBlksInit] at *
              rcases hdisj_sa' with h | h <;> [right; left] <;> omega
            · simp only [hbc, ↓reduceIte] at hfb ⊢
              dsimp only [rawOutF, bBlksInit] at *
              rcases hdisj_sa' with h | h <;> [right; left] <;> omega
          · intro b _ hb
            have hbc : b.val ≤ cF.val := by
              have : b.val < c := hb; dsimp only [cF]; omega
            set piece := inMsgs.filter
              (fun e => decide (bucketOf lo.val hiF.val stepF.val cF.val e = b.val))
            have hbq0 : (bBlks0 b).val = numBlocks B piece.length := by
              simp only [bBlks0, hbc, ↓reduceDIte, Nat.zero_add, piece]
            have hds_b := hds₀ b hbc
            simp only [bucketAddr_eq_ite, show b.val < cF.val by
                have : b.val < c := hb; dsimp only [cF]; omega, ↓reduceIte, slotSzF,
              bBlksInit, Nat.add_zero] at hds_b
            have hfm : ((List.range (bBlks0 b).val).flatMap
                fun t => cfg₀.disk (scrBase.val + b.val * slotSz + t)) = piece := by
              rw [hbq0]; exact diskSlice_flatMap_blocks hB hds_b
            change IsExactMsgs W next 0 (lo.val + 0 * step) (lo.val + b.val * step)
                (min (lo.val + len.val) (lo.val + (b.val + 1) * step))
                ((List.range (bBlks0 b).val).flatMap
                  fun t => cfg₀.disk (scrBase.val + b.val * slotSz + t)) ∧
              (bBlks0 b).val ≤ ((List.range (bBlks0 b).val).flatMap
                fun t => cfg₀.disk (scrBase.val + b.val * slotSz + t)).length / B + (0 + 1)
            rw [hfm]
            have hex := isExactMsgs_filter_bucket_lt hNW hstep_pos le_rfl
              (by omega : lo.val + len.val ≤ lo.val + c * step) (hb : b.val < c) hin
            have hmax : max lo.val (lo.val + b.val * step) = lo.val + b.val * step := by omega
            have hmin : min (lo.val + len.val)
                (min (lo.val + len.val) (lo.val + (b.val + 1) * step)) =
                min (lo.val + len.val) (lo.val + (b.val + 1) * step) := by omega
            rw [hmax, hmin] at hex
            exact ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hex,
              by rw [hbq0]; exact numBlocks_le_add_one hB⟩
          · have hc_le : (⟨c, Nat.lt_succ_of_le hc_le_k⟩ : Fin (k + 1)).val ≤ cF.val := le_rfl
            have hex := isExactMsgs_filter_bucket_eq hNW hstep_pos le_rfl
              (by omega : lo.val + len.val ≤ lo.val + c * step) hin
            have hnil := isExactMsgs_eq_nil_of_empty hex (by omega)
            have hbq0 : (bBlks0 ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val = 0 := by
              simp only [bBlks0, hc_le, ↓reduceDIte, Nat.zero_add, hiF, stepF, cF]
              rw [hnil, List.length_nil, numBlocks_zero]
            change IsExactMsgs W next lo.val (lo.val + 0 * step) (lo.val + len.val) N
                ((List.range (bBlks0 ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
                  fun t => cfg₀.disk (rawOutBase + t)) ∧
              (bBlks0 ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val ≤
                ((List.range (bBlks0 ⟨c, Nat.lt_succ_of_le hc_le_k⟩).val).flatMap
                  fun t => cfg₀.disk (rawOutBase + t)).length / B + 0
            rw [hbq0]
            simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_div,
              Nat.add_zero, Nat.zero_mul]
            exact ⟨isExactMsgs_nil next (Or.inl le_rfl), le_rfl⟩
          · intro a _ ha3
            have ha3' : a < scrBase.val ∨
                scrBase.val + (8 * Q + monoScrNeed k d' stepBlks) ≤ a := by rwa [← hS_eq]
            exact hpres₀ a fun b hb => by
              have hfb := hfit0 b hb
              rw [bucketAddr_eq_ite]
              by_cases hbc : b.val < cF.val
              · simp only [hbc, ↓reduceIte] at hfb ⊢
                have h1 : (b.val + 1) * slotSz ≤ c * slotSz :=
                  Nat.mul_le_mul_right slotSz (by dsimp only [cF] at hbc; omega)
                have h2 : (b.val + 1) * slotSz = b.val * slotSz + slotSz := by ring
                dsimp only [slotSzF, cF, bBlksInit] at *
                rcases ha3' with h | h <;> [left; right] <;> omega
              · simp only [hbc, ↓reduceIte] at hfb ⊢
                dsimp only [rawOutF, bBlksInit] at *
                rcases ha3' with h | h <;> [left; right] <;> omega
        obtain ⟨outMsgs, cfg', ioL, hout_ex, hrunL, hioL, hcol', hout', hpres'⟩ :=
          emMonoColorRec_split_loop hB hF8 hNW hindeg ih hhi sb harcW hcolW hscrW
            hdisj_ca hdisj_co hdisj_sa hdisj_sc hdisj_so
            c 0 (by omega) (by change 0 + c = c; omega) bBlks0 cfg₀ hinv₀
        have hioL' : ioL ≤ (16 * d' + 8) * (Q - 0 * stepBlks) + c * (2 * c + 1) + 2 * Q + c :=
          hioL
        have hlog_ge : d' + 1 ≤ Nat.log k Q :=
          Nat.le_log_of_pow_le (by omega : 1 < k) (by omega : k ^ (d' + 1) ≤ Q)
        have hmin_eq : min (d' + 1) (Nat.log k Q) = d' + 1 := min_eq_left hlog_ge
        have hio_final : io₀ + ioL ≤ (16 * min (d' + 1) (Nat.log k Q) + 4) * Q := by
          rw [hmin_eq]
          have hin_nb : numBlocks B inMsgs.length ≤ Q := numBlocks_mono hin_len
          have hio₀' : io₀ ≤ 2 * Q + (c + 1) := by dsimp only [cF] at hio₀; omega
          have hmul_c : c * (2 * c + 1) = 2 * (c * c) + c := by ring
          simp only [Nat.zero_mul, Nat.sub_zero] at hioL'
          have hmul_d : (16 * (d' + 1) + 4) * Q = (16 * d' + 8) * Q + 12 * Q := by ring
          omega
        refine ⟨outMsgs, cfg', io₀ + ioL, hout_ex, ?_, hio_final, hcol', hout', hpres'⟩
        rw [emMonoColorRec_succ]
        refine EMProg.run_comp hwf ?_ hrunL
        rw [emMonoSetup_eq_comp]
        rw [← Nat.zero_add io₀]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        dsimp only
        rw [show (if len.val ≤ stepBlks * B then _ else _) =
            Sum.inr (((lo, len), (arcBase, inMsgBase, ⟨numBlocks B inMsgs.length, hin_nbW⟩,
              colOutBase, outMsgBase, scrBase)),
              ((inMsgBase, ⟨numBlocks B inMsgs.length, hin_nbW⟩, lo, hiF, stepF, cF),
                (scrBase, slotSzF, rawOutF), bBlksInit)) by
          simp only [show ¬ (len.val ≤ stepBlks * B) from hfast, ↓reduceIte]
          change Sum.inr (_, ((_, _, _, finOfNat W (lo.val + len.val), finOfNat W step,
            finOfNat W (min k c)), (_, finOfNat W (stepBlks + min k c),
            finOfNat W (scrBase.val + min k c * (stepBlks + min k c))), bBlksInit)) = _
          rw [hmin_c, hfn_hi, hfn_step, hfn_c, hfn_slotSz, hfn_raw]]
        apply EMProg.run_cond_inr
        rw [← Nat.add_zero io₀]
        exact EMProg.run_comp hwf (EMProg.run_first _ hdist₀) (EMProg.run_pure _ _ cfg₀)

/-! ### Top-level uniform external-memory monotone-path 2-coloring (`emMonoColor`) -/

/-- Uniform first-order external-memory program 2-coloring any injective strictly increasing
partial function `next : Fin N → Option (Fin N)` (given `N`, `arcBase`, `colOutBase`, `scrBase`)
in `≤ 64 * sortIO M B N` I/Os and `25 * numBlocks B N` scratch blocks under `1 ≤ B`, `8 ≤ M / B`. -/
def emMonoColor {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
  EMProg.pure (fun (nF, arcBase, colOutBase, scrBase) =>
    let Q := numBlocks B nF.val
    let recScrBase := finOfNat W (scrBase.val + Q)
    ((⟨0, NeZero.pos W⟩, nF),
      (arcBase, scrBase, ⟨0, NeZero.pos W⟩, colOutBase, scrBase, recScrBase)))
  |>.comp ((emMonoColorRec hF8 (Nat.log (monoK M B) W)).comp (EMProg.pure fun _ => ()))

/-- **Operational Monotone-Path 2-Coloring Theorem (`emMonoColor_run`)**:
Given an injective strictly increasing partial map `next : Fin N → Option (Fin N)` stored as
`arcSlice W next 0 N` at `arcBase`, `emMonoColor` writes `colorSlice W next 0 N` to `colOutBase`
in `≤ 64 * sortIO M B N` I/Os using `25 * numBlocks B N` scratch blocks at `scrBase` (zero
tall-cache assumption, only `1 ≤ B` and `8 ≤ M / B`). -/
theorem emMonoColor_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW2 : 2 ≤ W)
    {N : ℕ} (hNW : N < W) {next : Fin N → Option (Fin N)}
    (hmono : ∀ u w, next u = some w → u.val < w.val)
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {arcBase colOutBase scrBase : Fin W}
    (harcW : arcBase.val + numBlocks B N < W)
    (hcolW : colOutBase.val + numBlocks B N < W)
    (hscrW : scrBase.val + 25 * numBlocks B N < W)
    (hdisj_ca : colOutBase.val + numBlocks B N ≤ arcBase.val ∨
      arcBase.val + numBlocks B N ≤ colOutBase.val)
    (hdisj_sa : scrBase.val + 25 * numBlocks B N ≤ arcBase.val ∨
      arcBase.val + numBlocks B N ≤ scrBase.val)
    (hdisj_sc : scrBase.val + 25 * numBlocks B N ≤ colOutBase.val ∨
      colOutBase.val + numBlocks B N ≤ scrBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (harcs : DiskSlice cfg.disk B arcBase.val (arcSlice W next 0 N)) :
    ∃ cfg' io,
      (emMonoColor (W := W) (M := M) (B := B) hF8).Run
        (⟨N, hNW⟩, arcBase, colOutBase, scrBase) cfg () cfg' io ∧
      io ≤ 64 * sortIO M B N ∧
      DiskSlice cfg'.disk B colOutBase.val (colorSlice W next 0 N) ∧
      (∀ a,
        (a < colOutBase.val ∨ colOutBase.val + numBlocks B N ≤ a) →
        (a < scrBase.val ∨ scrBase.val + 25 * numBlocks B N ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  have hk2 : 2 ≤ monoK M B := two_le_monoK hF8
  have hQ_le_pow : numBlocks B N ≤ (monoK M B) ^ (Nat.log (monoK M B) W + 1) := by
    have h1 := numBlocks_le_self (B := B) (N := N) hB
    have h2 : W < (monoK M B) ^ (Nat.log (monoK M B) W + 1) :=
      Nat.lt_pow_succ_log_self (by omega) W
    omega
  have hS_le : monoScrNeed (monoK M B) (Nat.log (monoK M B) W) (numBlocks B N) ≤
      24 * numBlocks B N :=
    monoScrNeed_le hk2 (Nat.log (monoK M B) W) (numBlocks B N)
  let recScrBase : Fin W := ⟨scrBase.val + numBlocks B N, by omega⟩
  have hfn_rec : finOfNat W (scrBase.val + numBlocks B N) = recScrBase :=
    Fin.ext (finOfNat_val (by omega))
  have hin0 : IsExactMsgs W next 0 0 0 (0 + N) [] := isExactMsgs_nil next (Or.inl le_rfl)
  have hds0 : DiskSlice cfg.disk B scrBase.val ([] : List (EMElem W)) := fun t ht => by
    simp [numBlocks_zero] at ht
  let nF : Fin W := ⟨N, hNW⟩
  have hnF : nF.val = N := rfl
  obtain ⟨outMsgs, cfg', io, hout_ex, hrun, hio, hcol', _, hpres⟩ :=
    emMonoColorRec_run hB hF8 hW2 hNW hmono hindeg (Nat.log (monoK M B) W)
      ⟨0, NeZero.pos W⟩ nF arcBase scrBase colOutBase scrBase recScrBase [] cfg
      (by simp [hnF]) hQ_le_pow harcW hcolW
      (by dsimp only [nF]; omega)
      (by dsimp only [recScrBase, nF]; omega)
      hdisj_ca
      (by dsimp only [nF]; rcases hdisj_sc with h | h <;> [left; right] <;> omega)
      (by dsimp only [recScrBase, nF]; rcases hdisj_sa with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [recScrBase]; simp [numBlocks_zero]))
      (by dsimp only [recScrBase, nF]; rcases hdisj_sc with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [recScrBase, nF]; omega))
      hwf hin0 harcs hds0
  have hout_nil : outMsgs = [] := isExactMsgs_eq_nil_of_empty hout_ex (by simp [hnF])
  have hio_sort : io ≤ 64 * sortIO M B N := by
    have hlog := log_monoK_le (M := M) (B := B) (Q := numBlocks B N) hF8
    have hmin_le : min (Nat.log (monoK M B) W) (Nat.log (monoK M B) (numBlocks B N)) ≤
        Nat.log (monoK M B) (numBlocks B N) := Nat.min_le_right _ _
    have hQ_le_scan : numBlocks B N ≤ scanIO B N := le_max_right 1 (numBlocks B N)
    have hlog_mono : Nat.log (M / B) (numBlocks B N) ≤ Nat.log (M / B) (scanIO B N) :=
      Nat.log_mono_right hQ_le_scan
    have hcoeff : 16 * min (Nat.log (monoK M B) W) (Nat.log (monoK M B) (numBlocks B N)) + 4 ≤
        64 * (Nat.log (M / B) (scanIO B N) + 1) := by omega
    calc io ≤ (16 * min (Nat.log (monoK M B) W) (Nat.log (monoK M B) (numBlocks B N)) + 4) *
          numBlocks B N := hio
      _ ≤ (64 * (Nat.log (M / B) (scanIO B N) + 1)) * scanIO B N :=
          Nat.mul_le_mul hcoeff hQ_le_scan
      _ = 64 * sortIO M B N := by rw [sortIO_eq_mul_log]; ring
  refine ⟨cfg', io, ?_, hio_sort, hcol', fun a ha1 ha2 => ?_⟩
  · dsimp only [emMonoColor]
    rw [← Nat.zero_add io]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    dsimp only
    rw [hfn_rec, ← Nat.add_zero io]
    exact EMProg.run_comp hwf (by simpa only [List.length_nil, numBlocks_zero] using hrun)
      (EMProg.run_pure _ _ cfg')
  · exact hpres a ha1
      (by rw [hout_nil, List.length_nil, numBlocks_zero]
          rcases ha2 with h | h <;> [left; right] <;> omega)
      (by dsimp only [recScrBase, nF]; rcases ha2 with h | h <;> [left; right] <;> omega)

end Papers.arxiv_2210_13057
