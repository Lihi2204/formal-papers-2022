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

public import Papers.arxiv_2210_13057.EMSort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External-Memory Compaction & Leaf Primitives for Monotone-Path 2-Coloring

This module defines:
- `monoK M B := (M / B) / 4 ≥ 2` (for `8 ≤ M / B`, zero tall-cache assumption) and proves
  `M / B ≤ (monoK M B)^4` and `Nat.log (monoK M B) Q ≤ 4 * Nat.log (M / B) Q + 3`.
- `emCompact`: compacts `Q` arbitrary well-formed disk blocks into a tightly packed `DiskSlice` in
  exact `Q + numBlocks B flat.length` I/Os.
- `emMonoLeaf`: solves the monotone-path 2-coloring base case (`≤ monoK M B` blocks of arcs and
  incoming messages) completely in RAM (`4 * monoK M B ≤ M / B` frames) in
  `≤ 4 * numBlocks B len` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Fan-out `monoK` and logarithmic comparison -/

/-- Branching factor `k = (M / B) / 4 ≥ 2` (for `8 ≤ M / B`), reserving `4 * k ≤ M / B` RAM
frames for leaf computation and `k + 2 ≤ M / B` frames for `k`-way bucket distribution. -/
@[expose]
def monoK (M B : ℕ) : ℕ :=
  (M / B) / 4

theorem two_le_monoK {M B : ℕ} (hF8 : 8 ≤ M / B) : 2 ≤ monoK M B := by
  unfold monoK; omega

theorem four_mul_monoK_le {M B : ℕ} : 4 * monoK M B ≤ M / B := by
  unfold monoK; omega

theorem monoK_add_two_le {M B : ℕ} (hF8 : 8 ≤ M / B) : monoK M B + 2 ≤ M / B := by
  unfold monoK; omega

theorem div_le_monoK_pow4 {M B : ℕ} (hF8 : 8 ≤ M / B) : M / B ≤ (monoK M B) ^ 4 := by
  have hk : 2 ≤ monoK M B := two_le_monoK hF8
  have h4 : M / B ≤ 4 * monoK M B + 3 := by unfold monoK; omega
  have hsq : 4 * monoK M B + 3 ≤ (monoK M B) ^ 4 := by
    have h1 : 4 ≤ monoK M B * monoK M B := by nlinarith
    have h2 : 8 ≤ monoK M B * monoK M B * monoK M B := by nlinarith
    nlinarith [show (monoK M B) ^ 4 = monoK M B * monoK M B * monoK M B * monoK M B by ring]
  omega

theorem log_monoK_le {M B Q : ℕ} (hF8 : 8 ≤ M / B) :
    Nat.log (monoK M B) Q ≤ 4 * Nat.log (M / B) Q + 3 := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · have hk2 : 2 ≤ monoK M B := two_le_monoK hF8
    have hlt1 : Q < (M / B) ^ (Nat.log (M / B) Q + 1) :=
      Nat.lt_pow_succ_log_self (by omega) Q
    have hpow : (M / B) ^ (Nat.log (M / B) Q + 1) ≤
        ((monoK M B) ^ 4) ^ (Nat.log (M / B) Q + 1) :=
      Nat.pow_le_pow_left (div_le_monoK_pow4 hF8) _
    have hmul : ((monoK M B) ^ 4) ^ (Nat.log (M / B) Q + 1) =
        (monoK M B) ^ (4 * Nat.log (M / B) Q + 4) := by
      rw [← pow_mul, Nat.mul_add, Nat.mul_one]
    have hlt2 : Q < (monoK M B) ^ (4 * Nat.log (M / B) Q + 4) := by omega
    have hlog := Nat.log_lt_of_lt_pow hQ hlt2
    omega

/-! ### Primitive 1: `emCompact` (compact `Q` blocks into a packed `DiskSlice`) -/

private abbrev CompactCtrl5 (W : ℕ) :=
  Fin 5 × Fin W × Fin W × Fin W × Fin W × Fin W

/-- First-order EM program compacting `Q` well-formed disk blocks at `[inBase, inBase + Q)` into a
tightly packed `DiskSlice` at `outBase`, returning `⟨numBlocks B flat.length, _⟩` in exact
`Q + numBlocks B flat.length` I/Os. -/
def emCompact {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W) (Fin W) where
  Ctrl := CompactCtrl5 W
  init := fun (inBase, q, outBase) =>
    (0, inBase, q, ⟨0, NeZero.pos W⟩, outBase, ⟨0, NeZero.pos W⟩)
  step c frames :=
    let (ph, inBase, rem, idx, outBase, outIdx) := c
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let f1 : Fin (M / B) := ⟨1, by omega⟩
    let f2 : Fin (M / B) := ⟨2, by omega⟩
    match ph.val with
    | 0 =>
        .internal (1, inBase, rem, idx, outBase, outIdx) (updateAt frames f1 [])
    | 1 =>
        if rem.val = 0 then
          if (frames f1).isEmpty then .halt outIdx
          else .write (outBase.val + outIdx.val) f1
            (4, inBase, rem, idx, outBase, finOfNat W (outIdx.val + 1))
        else
          .read (inBase.val + idx.val) f0 (2, inBase, rem, idx, outBase, outIdx)
    | 2 =>
        let buf := frames f1 ++ frames f0
        if B ≤ buf.length then
          let frames' := updateAt (updateAt frames f2 (buf.take B)) f1 (buf.drop B)
          .internal (3, inBase, finOfNat W (rem.val - 1), finOfNat W (idx.val + 1),
            outBase, outIdx) frames'
        else
          let frames' := updateAt frames f1 buf
          .internal (1, inBase, finOfNat W (rem.val - 1), finOfNat W (idx.val + 1),
            outBase, outIdx) frames'
    | 3 =>
        .write (outBase.val + outIdx.val) f2
          (1, inBase, rem, idx, outBase, finOfNat W (outIdx.val + 1))
    | _ => .halt outIdx

private theorem emCompact_loop {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    (inBase outBase : Fin W) (Q : ℕ) (hQW : Q < W)
    (blks : ℕ → List (EMElem W)) (hblks_le : ∀ j < Q, (blks j).length ≤ B)
    (hflatW : ((List.range Q).flatMap blks).length < W)
    (hdisj : outBase.val + numBlocks B ((List.range Q).flatMap blks).length ≤ inBase.val ∨
      inBase.val + Q ≤ outBase.val) :
    let flat := (List.range Q).flatMap blks
    ∀ (r idx : ℕ) (hri : idx + r = Q) (emitted : List (EMElem W))
      (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      (∀ j, idx ≤ j → j < Q → cfg.disk (inBase.val + j) = blks j) →
      (hem : emitted = (List.range idx).flatMap blks) →
      cfg.frames ⟨1, by omega⟩ = emitted.drop ((emitted.length / B) * B) →
      (∀ j < emitted.length / B,
        cfg.disk (outBase.val + j) = (emitted.drop (j * B)).take B) →
      ∃ cfg',
        EMExecFrom (emCompact (W := W) (M := M) (B := B) hF)
          ((1, inBase, ⟨r, by omega⟩, ⟨idx, by omega⟩, outBase,
            ⟨emitted.length / B, by
              have hle : emitted.length ≤ flat.length := by
                rw [hem]
                have hsp : List.range Q = List.range idx ++ (List.range r).map (idx + ·) := by
                  rw [← hri, List.range_add]
                simp only [flat, hsp, List.flatMap_append, List.length_append]; omega
              have := Nat.div_le_self emitted.length B
              have hfW : flat.length < W := hflatW; omega⟩), cfg)
          (⟨numBlocks B flat.length, by
              have := numBlocks_le_self (B := B) (N := flat.length) hB
              have hfW : flat.length < W := hflatW; omega⟩, cfg')
          (r + (numBlocks B flat.length - emitted.length / B)) ∧
        DiskSlice cfg'.disk B outBase.val flat ∧
        (∀ a, a < outBase.val ∨ outBase.val + numBlocks B flat.length ≤ a →
          cfg'.disk a = cfg.disk a) := by
  dsimp only
  set flat := (List.range Q).flatMap blks
  change outBase.val + numBlocks B flat.length ≤ inBase.val ∨ inBase.val + Q ≤ outBase.val at hdisj
  have hnbW : numBlocks B flat.length < W := by
    have := numBlocks_le_self (B := B) (N := flat.length) hB; omega
  intro r
  induction r with
  | zero =>
      intro idx hri emitted cfg hwf _ hem hbuf hfull
      have hidx : idx = Q := by omega
      subst hidx
      subst hem
      change cfg.frames ⟨1, by omega⟩ = flat.drop (flat.length / B * B) at hbuf
      have hf1_len : (cfg.frames ⟨1, by omega⟩).length = flat.length % B := by
        rw [hbuf, List.length_drop]
        have hd := Nat.div_add_mod flat.length B
        have hc := Nat.mul_comm B (flat.length / B); omega
      by_cases hmod : flat.length % B = 0
      · have hnb : numBlocks B flat.length = flat.length / B := numBlocks_of_mod_zero hB hmod
        have hempty : (cfg.frames ⟨1, by omega⟩).isEmpty = true := by
          rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hf1_len, hmod]
        have hio0 : 0 + (numBlocks B flat.length - flat.length / B) = 0 := by omega
        refine ⟨cfg, ?_, fun j hj => by
          change j < numBlocks B flat.length at hj; rw [hnb] at hj; exact hfull j hj,
          fun _ _ => rfl⟩
        rw [hio0]
        have hhalt : (emCompact (W := W) (M := M) (B := B) hF).step
            (1, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨flat.length / B, by
                have := Nat.div_le_self flat.length B; omega⟩) cfg.frames =
            .halt ⟨numBlocks B flat.length, hnbW⟩ := by
          simp only [emCompact, Fin.val_one, ↓reduceIte, hempty]
          congr 1; exact Fin.ext hnb.symm
        exact EMExecFrom.halt hhalt
      · have hpos : 0 < flat.length % B := Nat.pos_of_ne_zero hmod
        have hnb : numBlocks B flat.length = flat.length / B + 1 := numBlocks_of_mod_pos hB hpos
        have hne : (cfg.frames ⟨1, by omega⟩).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]; intro hnil; rw [hnil] at hf1_len; simp at hf1_len; omega
        let disk' := updateAt cfg.disk (outBase.val + flat.length / B) (cfg.frames ⟨1, by omega⟩)
        have hfn : finOfNat W (flat.length / B + 1) = ⟨numBlocks B flat.length, hnbW⟩ := by
          ext; dsimp only; rw [finOfNat_val (by omega), hnb]
        have hwr : (emCompact (W := W) (M := M) (B := B) hF).step
            (1, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨flat.length / B, by have := Nat.div_le_self flat.length B; omega⟩) cfg.frames =
            .write (outBase.val + flat.length / B) ⟨1, by omega⟩
              (4, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
                ⟨numBlocks B flat.length, hnbW⟩) := by
          simp only [emCompact, Fin.val_one, ↓reduceIte, hne, Bool.false_eq_true, hfn]
        have hhalt : (emCompact (W := W) (M := M) (B := B) hF).step
            (4, inBase, ⟨0, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨numBlocks B flat.length, hnbW⟩) cfg.frames =
            .halt ⟨numBlocks B flat.length, hnbW⟩ := by
          simp [emCompact]
        refine ⟨⟨cfg.frames, disk'⟩, ?_, ?_, ?_⟩
        · have hio1 : 0 + (numBlocks B flat.length - flat.length / B) = 1 + 0 := by omega
          rw [hio1]
          exact EMExecFrom.of_write hwr (EMExecFrom.halt hhalt)
        · intro j hj
          change j < numBlocks B flat.length at hj
          by_cases hjeq : j = flat.length / B
          · subst hjeq
            simp only [disk', updateAt_self, hbuf]
            have hlt : (flat.drop (flat.length / B * B)).length ≤ B := by
              rw [← hbuf, hf1_len]; exact Nat.le_of_lt (Nat.mod_lt _ hB)
            rw [List.take_of_length_le hlt]
          · have hlt : j < flat.length / B := by omega
            simp only [disk', updateAt_of_ne _ _ (by omega : outBase.val + j ≠
              outBase.val + flat.length / B)]
            exact hfull j hlt
        · intro a ha
          change a < outBase.val ∨ outBase.val + numBlocks B flat.length ≤ a at ha
          have hne_a : a ≠ outBase.val + flat.length / B := by
            rcases ha with h | h
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (by omega)
          simp [disk', hne_a]
  | succ r' ih =>
      intro idx hri emitted cfg hwf hin hem hbuf hfull
      have hidx_lt : idx < Q := by omega
      have hblk_eq : cfg.disk (inBase.val + idx) = blks idx := hin idx le_rfl hidx_lt
      have hblk_len : (blks idx).length ≤ B := hblks_le idx hidx_lt
      let emitted₁ := emitted ++ blks idx
      have hem₁ : emitted₁ = (List.range (idx + 1)).flatMap blks := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hem]
      have hflat_split : flat = emitted₁ ++ ((List.range r').map (idx + 1 + ·)).flatMap blks := by
        have hsp : List.range Q = List.range (idx + 1) ++ (List.range r').map (idx + 1 + ·) := by
          rw [show Q = idx + 1 + r' by omega, List.range_add]
        simp only [flat, hsp, List.flatMap_append, ← hem₁]
      have hem₁_len : emitted₁.length = emitted.length + (blks idx).length := List.length_append
      have hem₁_le : emitted₁.length ≤ flat.length := by
        have hlen := congrArg List.length hflat_split
        have happ : (emitted₁ ++ ((List.range r').map (idx + 1 + ·)).flatMap blks).length =
            emitted₁.length + (((List.range r').map (idx + 1 + ·)).flatMap blks).length :=
          List.length_append
        omega
      have hem_le : emitted.length ≤ flat.length := by omega
      let f0 : Fin (M / B) := ⟨0, by omega⟩
      let f1 : Fin (M / B) := ⟨1, by omega⟩
      let f2 : Fin (M / B) := ⟨2, by omega⟩
      have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne (by dsimp [f0, f1]; decide)
      have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne (by dsimp [f1, f2]; decide)
      have hbuf_f1 : cfg.frames f1 = emitted.drop ((emitted.length / B) * B) := hbuf
      have hbuf_len : (cfg.frames f1).length = emitted.length % B := by
        rw [hbuf_f1, List.length_drop]
        have hd := Nat.div_add_mod emitted.length B
        have hc := Nat.mul_comm B (emitted.length / B); omega
      have hbuf_lt : (cfg.frames f1).length < B := by
        rw [hbuf_len]; exact Nat.mod_lt _ hB
      let frames₁ := updateAt cfg.frames f0 (cfg.disk (inBase.val + idx))
      have hf1_eq : frames₁ f1 = cfg.frames f1 := by simp [frames₁, hf01.symm]
      have hf0_eq : frames₁ f0 = blks idx := by simp [frames₁, hblk_eq]
      let buf := frames₁ f1 ++ frames₁ f0
      have hbuf_tot : buf.length < 2 * B := by
        simp only [buf, List.length_append, hf1_eq, hf0_eq]; omega
      have hdrop_em₁ : emitted₁.drop ((emitted.length / B) * B) = buf := by
        simp only [emitted₁, buf, hf1_eq, hf0_eq, hbuf_f1]
        exact List.drop_append_of_le_length (Nat.div_mul_le_self emitted.length B)
      have hread : (emCompact (W := W) (M := M) (B := B) hF).step
          (1, inBase, ⟨r' + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
            ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩) cfg.frames =
          .read (inBase.val + idx) f0
            (2, inBase, ⟨r' + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩) := by
        simp [emCompact, f0]
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun s => ?_, hwf.2⟩
        by_cases hs : s = f0
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 s]
      have hfn_r : finOfNat W (r' + 1 - 1) = ⟨r', by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      have hfn_i : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      by_cases hflush : B ≤ buf.length
      · have hdiv_em₁ : emitted₁.length / B = emitted.length / B + 1 := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            simp only [emitted₁, buf, List.length_append, hf1_eq, hf0_eq, hbuf_len]; omega
          have hmul : (emitted.length / B + 1) * B = (emitted.length / B) * B + B := by ring
          have h2 : emitted₁.length = B * (emitted.length / B + 1) + (buf.length - B) := by
            have := Nat.mul_comm B (emitted.length / B + 1); omega
          rw [h2, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (by omega : buf.length - B < B), Nat.add_zero]
        let frames₂ := updateAt (updateAt frames₁ f2 (buf.take B)) f1 (buf.drop B)
        let disk₂ := updateAt cfg.disk (outBase.val + emitted.length / B) (buf.take B)
        have hwf₂ : (EMConfig.mk frames₂ disk₂).WellFormed B := by
          refine ⟨fun s => ?_, fun a => ?_⟩
          · by_cases hs1 : s = f1
            · subst hs1; simp only [frames₂, updateAt_self, List.length_drop]; omega
            · by_cases hs2 : s = f2
              · subst hs2; simp only [frames₂, updateAt_of_ne _ _ hs1, updateAt_self]
                exact List.length_take_le B buf
              · simp [frames₂, hs1, hs2, hwf₁.1 s]
          · by_cases ha : a = outBase.val + emitted.length / B
            · subst ha; simp only [disk₂, updateAt_self]; exact List.length_take_le B buf
            · simp [disk₂, ha, hwf.2 a]
        have hdiv_lt : emitted.length / B < numBlocks B flat.length := by
          have h1 : emitted₁.length / B ≤ flat.length / B := Nat.div_le_div_right hem₁_le
          have h2 := div_le_numBlocks (B := B) (N := flat.length) hB
          omega
        have hin₂ : ∀ j, idx + 1 ≤ j → j < Q → disk₂ (inBase.val + j) = blks j := by
          intro j hj1 hj2
          have hne : inBase.val + j ≠ outBase.val + emitted.length / B := by
            rcases hdisj with h | h
            · exact Nat.ne_of_gt (by omega)
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by omega : inBase.val + j < outBase.val)
                (Nat.le_add_right _ _))
          simp only [disk₂, updateAt_of_ne _ _ hne]; exact hin j (by omega) hj2
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          rw [hdiv_em₁]; simp only [frames₂, updateAt_self]
          rw [show (emitted.length / B + 1) * B = emitted.length / B * B + B by ring,
            ← List.drop_drop, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            disk₂ (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          by_cases hjeq : j = emitted.length / B
          · subst hjeq; simp only [disk₂, updateAt_self, ← hdrop_em₁]
          · have hlt : j < emitted.length / B := by omega
            simp only [disk₂, updateAt_of_ne _ _ (by omega : outBase.val + j ≠
              outBase.val + emitted.length / B), hfull j hlt]
            have hle : j * B + B ≤ emitted.length := by
              have := Nat.div_mul_le_self emitted.length B; nlinarith
            simp only [emitted₁]
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (idx + 1) (by omega) emitted₁ ⟨frames₂, disk₂⟩ hwf₂ hin₂ hem₁ hbuf₂ hfull₂
        have hint : (emCompact (W := W) (M := M) (B := B) hF).step
            (2, inBase, ⟨r' + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩) frames₁ =
            .internal (3, inBase, ⟨r', by omega⟩, ⟨idx + 1, by omega⟩, outBase,
              ⟨emitted.length / B,
                by have := Nat.div_le_self emitted.length B; omega⟩) frames₂ := by
          dsimp only [emCompact]
          have hfl' : B ≤ (frames₁ f1 ++ frames₁ f0).length := hflush
          change (if B ≤ (frames₁ f1 ++ frames₁ f0).length then
              EMAction.internal (3, inBase, finOfNat W (r' + 1 - 1), finOfNat W (idx + 1),
                outBase, (⟨emitted.length / B,
                  by have := Nat.div_le_self emitted.length B; omega⟩ : Fin W))
                frames₂
            else _) = _
          simp only [hfl', ↓reduceIte, hfn_r, hfn_i]
        have hfn_o : finOfNat W (emitted.length / B + 1) =
            ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩ := by
          ext; rw [finOfNat_val (by have := Nat.div_le_self emitted₁.length B; omega), ← hdiv_em₁]
        have hwr : (emCompact (W := W) (M := M) (B := B) hF).step
            (3, inBase, ⟨r', by omega⟩, ⟨idx + 1, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩) frames₂ =
            .write (outBase.val + emitted.length / B) f2
              (1, inBase, ⟨r', by omega⟩, ⟨idx + 1, by omega⟩, outBase,
                ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩) := by
          dsimp only [emCompact]
          change EMAction.write (outBase.val + emitted.length / B) f2
            ((1 : Fin 5), inBase, (⟨r', by omega⟩ : Fin W), (⟨idx + 1, by omega⟩ : Fin W), outBase,
              finOfNat W (emitted.length / B + 1)) = _
          rw [hfn_o]
        have hf2_eq : frames₂ f2 = buf.take B := by simp [frames₂, hf12.symm]
        have hio_eq : 1 + (1 + (r' + (numBlocks B flat.length - emitted₁.length / B))) =
            r' + 1 + (numBlocks B flat.length - emitted.length / B) := by omega
        refine ⟨cfg', ?_, hds', fun a ha => ?_⟩
        · rw [← hio_eq]
          exact EMExecFrom.of_read hread (EMExecFrom.of_internal hint hwf₂.1
            (EMExecFrom.of_write hwr (by simpa only [disk₂, hf2_eq] using hrest)))
        · rw [hout' a ha]
          change a < outBase.val ∨ outBase.val + numBlocks B flat.length ≤ a at ha
          have hne : a ≠ outBase.val + emitted.length / B := by
            rcases ha with h | h
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (by omega)
          simp [disk₂, hne]
      · have hbuf_lt_B : buf.length < B := Nat.lt_of_not_ge hflush
        have hdiv_em₁ : emitted₁.length / B = emitted.length / B := by
          have h1 : emitted₁.length = (emitted.length / B) * B + buf.length := by
            have hd := Nat.div_add_mod emitted.length B
            have hc := Nat.mul_comm B (emitted.length / B)
            simp only [emitted₁, buf, List.length_append, hf1_eq, hf0_eq, hbuf_len]; omega
          rw [h1, Nat.mul_comm (emitted.length / B) B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt hbuf_lt_B, Nat.add_zero]
        let frames₂ := updateAt frames₁ f1 buf
        have hwf₂ : (EMConfig.mk frames₂ cfg.disk).WellFormed B := by
          refine ⟨fun s => ?_, hwf.2⟩
          by_cases hs1 : s = f1
          · subst hs1; simp only [frames₂, updateAt_self]; omega
          · simp [frames₂, hs1, hwf₁.1 s]
        have hbuf₂ : frames₂ f1 = emitted₁.drop ((emitted₁.length / B) * B) := by
          rw [hdiv_em₁]; simp [frames₂, hdrop_em₁]
        have hfull₂ : ∀ j < emitted₁.length / B,
            cfg.disk (outBase.val + j) = (emitted₁.drop (j * B)).take B := by
          intro j hj
          rw [hdiv_em₁] at hj
          rw [hfull j hj]
          have hle : j * B + B ≤ emitted.length := by
            have := Nat.div_mul_le_self emitted.length B; nlinarith
          simp only [emitted₁]
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        obtain ⟨cfg', hrest, hds', hout'⟩ :=
          ih (idx + 1) (by omega) emitted₁ ⟨frames₂, cfg.disk⟩ hwf₂
            (fun j hj1 hj2 => hin j (by omega) hj2) hem₁ hbuf₂ hfull₂
        have hint : (emCompact (W := W) (M := M) (B := B) hF).step
            (2, inBase, ⟨r' + 1, by omega⟩, ⟨idx, by omega⟩, outBase,
              ⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩) frames₁ =
            .internal (1, inBase, ⟨r', by omega⟩, ⟨idx + 1, by omega⟩, outBase,
              ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩)
              frames₂ := by
          dsimp only [emCompact]
          have hfl' : ¬ B ≤ (frames₁ f1 ++ frames₁ f0).length := hflush
          change (if B ≤ (frames₁ f1 ++ frames₁ f0).length then _ else
              EMAction.internal (1, inBase, finOfNat W (r' + 1 - 1), finOfNat W (idx + 1),
                outBase, (⟨emitted.length / B,
                  by have := Nat.div_le_self emitted.length B; omega⟩ : Fin W))
                frames₂) = _
          simp only [hfl', ↓reduceIte, hfn_r, hfn_i]
          have hfeq : (⟨emitted.length / B, by have := Nat.div_le_self emitted.length B; omega⟩ :
              Fin W) = ⟨emitted₁.length / B, by have := Nat.div_le_self emitted₁.length B; omega⟩ :=
            Fin.ext hdiv_em₁.symm
          rw [hfeq]
        have hio_eq : 1 + (r' + (numBlocks B flat.length - emitted₁.length / B)) =
            r' + 1 + (numBlocks B flat.length - emitted.length / B) := by omega
        refine ⟨cfg', ?_, hds', hout'⟩
        rw [← hio_eq]
        exact EMExecFrom.of_read hread (EMExecFrom.of_internal hint hwf₂.1 hrest)

/-- **Operational Block Compaction Theorem (`emCompact_run`)**: compacts `Q` arbitrary well-formed
disk blocks at `[inBase, inBase + Q)` into a tightly packed `DiskSlice` of their concatenation
`flat` at `outBase`, returning `⟨numBlocks B flat.length, _⟩` in exact `Q + numBlocks B flat.length`
I/Os. -/
theorem emCompact_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {inBase outBase : Fin W} {Q : ℕ} (hQW : Q < W)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hflatW : ((List.range Q).flatMap fun j => cfg.disk (inBase.val + j)).length < W)
    (hdisj :
      outBase.val + numBlocks B
          ((List.range Q).flatMap fun j => cfg.disk (inBase.val + j)).length ≤ inBase.val ∨
        inBase.val + Q ≤ outBase.val) :
    let flat := (List.range Q).flatMap fun j => cfg.disk (inBase.val + j)
    ∃ cfg',
      (emCompact (W := W) (M := M) (B := B) hF).Run (inBase, ⟨Q, hQW⟩, outBase) cfg
        ⟨numBlocks B flat.length, by
          have hfw : flat.length < W := hflatW
          have := numBlocks_le_self (B := B) (N := flat.length) hB; omega⟩
        cfg' (Q + numBlocks B flat.length) ∧
      DiskSlice cfg'.disk B outBase.val flat ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B flat.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  let blks : ℕ → List (EMElem W) := fun j => cfg.disk (inBase.val + j)
  let frames₀ := updateAt cfg.frames ⟨1, by omega⟩ []
  have hwf₀ : (EMConfig.mk frames₀ cfg.disk).WellFormed B := by
    refine ⟨fun s => ?_, hwf.2⟩
    by_cases hs : s = ⟨1, by omega⟩
    · subst hs; simp [frames₀]
    · simp [frames₀, hs, hwf.1 s]
  obtain ⟨cfg', hrest, hds', hout'⟩ :=
    emCompact_loop hB hF inBase outBase Q hQW blks (fun j _ => hwf.2 _) hflatW hdisj
      Q 0 (by omega) [] ⟨frames₀, cfg.disk⟩ hwf₀ (fun _ _ _ => rfl) (by simp)
      (by simp [frames₀]) (fun j hj => by simp at hj)
  have hstep0 : (emCompact (W := W) (M := M) (B := B) hF).step
      ((emCompact (W := W) (M := M) (B := B) hF).init (inBase, ⟨Q, hQW⟩, outBase)) cfg.frames =
      .internal (1, inBase, ⟨Q, hQW⟩, ⟨0, NeZero.pos W⟩, outBase, ⟨0, NeZero.pos W⟩) frames₀ := by
    simp [emCompact, frames₀]
  refine ⟨cfg', ?_, hds', hout'⟩
  have hflatW' : ((List.range Q).flatMap blks).length < W := hflatW
  have hrest' : EMExecFrom (emCompact (W := W) (M := M) (B := B) hF)
      ((1, inBase, ⟨Q, hQW⟩, ⟨0, NeZero.pos W⟩, outBase, ⟨0, NeZero.pos W⟩), ⟨frames₀, cfg.disk⟩)
      (⟨numBlocks B ((List.range Q).flatMap blks).length, by
          have := numBlocks_le_self (B := B) (N := ((List.range Q).flatMap blks).length) hB
          omega⟩, cfg')
      (Q + numBlocks B ((List.range Q).flatMap blks).length) := by
    simpa only [List.length_nil, Nat.zero_div, Nat.sub_zero] using hrest
  exact EMExecFrom.of_internal hstep0 hwf₀.1 hrest'

/-! ### Primitive 2: `emMonoLeaf` (RAM base case for `len ≤ monoK M B * B`) -/

/-- Single-vertex fold step of `monoLeafPure`. -/
@[expose]
def monoLeafStep {W : ℕ} [NeZero W] (hi : ℕ)
    (st : List (EMElem W) × List (EMElem W) × List (EMElem W)) (e : EMElem W) :
    List (EMElem W) × List (EMElem W) × List (EMElem W) :=
  let (colsRev, allMsgs, outsRev) := st
  let col : Bool :=
    match allMsgs.find? (fun m => decide (m.f0 = e.f0)) with
    | some m => decide (m.f1.val ≠ 0)
    | none => false
  let cElem := mkElem W e.f0.val (cond col 1 0) 0 0
  if e.f2.val ≠ 0 then
    let msg := mkElem W e.f1.val (cond (!col) 1 0) 0 0
    let outsRev' := if hi ≤ e.f1.val then msg :: outsRev else outsRev
    (cElem :: colsRev, msg :: allMsgs, outsRev')
  else
    (cElem :: colsRev, allMsgs, outsRev)

theorem monoLeafStep_eq {W : ℕ} [NeZero W] (hi : ℕ)
    (colsRev allMsgs outsRev : List (EMElem W)) (e : EMElem W) :
    monoLeafStep hi (colsRev, allMsgs, outsRev) e =
      let col : Bool :=
        match allMsgs.find? (fun m => decide (m.f0 = e.f0)) with
        | some m => decide (m.f1.val ≠ 0)
        | none => false
      let cElem := mkElem W e.f0.val (cond col 1 0) 0 0
      if e.f2.val ≠ 0 then
        let msg := mkElem W e.f1.val (cond (!col) 1 0) 0 0
        let outsRev' := if hi ≤ e.f1.val then msg :: outsRev else outsRev
        (cElem :: colsRev, msg :: allMsgs, outsRev')
      else
        (cElem :: colsRev, allMsgs, outsRev) := rfl

/-- Pure RAM 2-coloring sweep over monotone arcs `arcs` on `[lo, hi)` with incoming messages
`inMsgs` (each `mkElem W target col 0 0`). Returns `(colors, outMsgs)` where `outMsgs` contains
messages sent to vertices `≥ hi`. -/
@[expose]
def monoLeafPure {W : ℕ} [NeZero W] (hi : ℕ) (arcs inMsgs : List (EMElem W)) :
    List (EMElem W) × List (EMElem W) :=
  let res := arcs.foldl (monoLeafStep hi) ([], inMsgs, [])
  (res.1.reverse, res.2.2.reverse)

theorem monoLeafPure_lengths {W : ℕ} [NeZero W] (hi : ℕ) (arcs inMsgs : List (EMElem W)) :
    (monoLeafPure hi arcs inMsgs).1.length = arcs.length ∧
      (monoLeafPure hi arcs inMsgs).2.length ≤ arcs.length := by
  unfold monoLeafPure
  have hgen : ∀ (l cR mA oR : List (EMElem W)),
      (l.foldl (monoLeafStep hi) (cR, mA, oR)).1.length = cR.length + l.length ∧
        (l.foldl (monoLeafStep hi) (cR, mA, oR)).2.2.length ≤ oR.length + l.length := by
    intro l
    induction l with
    | nil => intro cR mA oR; simp
    | cons e tl ih =>
        intro cR mA oR
        rw [List.foldl_cons, List.length_cons]
        have hlen : (monoLeafStep hi (cR, mA, oR) e).1.length = cR.length + 1 ∧
            (monoLeafStep hi (cR, mA, oR) e).2.2.length ≤ oR.length + 1 := by
          unfold monoLeafStep
          split_ifs <;> simp
        rcases hst : monoLeafStep hi (cR, mA, oR) e with ⟨cR', mA', oR'⟩
        rw [hst] at hlen; dsimp only at hlen
        have hstep := ih cR' mA' oR'
        omega
  have ⟨h1, h2⟩ := hgen arcs [] inMsgs []
  simp only [List.length_reverse, List.length_nil, Nat.zero_add] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- Input for `emMonoLeaf`: `(hi, arcBase, arcBlks, msgBase, msgBlks, colOutBase, outMsgBase)`. -/
abbrev LeafIn (W : ℕ) := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W

private abbrev LeafCtrl (W : ℕ) := Fin 5 × LeafIn W × Fin W × Fin W

/-- First-order EM program solving a monotone-coloring leaf of at most `monoK M B` blocks of arcs
and at most `monoK M B` blocks of incoming messages completely in RAM (`4 * monoK M B ≤ M / B`
frames), returning `⟨numBlocks B outMsgs.length, _⟩`. -/
def emMonoLeaf {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (LeafIn W) (Fin W) where
  Ctrl := LeafCtrl W
  init := fun inp => (0, inp, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  step st frames :=
    let k := monoK M B
    let h4k : 4 * k ≤ M / B := four_mul_monoK_le
    let (ph, inp, idx, outMsgBlks) := st
    let (hi, arcBase, arcBlks, msgBase, msgBlks, colOutBase, outMsgBase) := inp
    match ph.val with
    | 0 =>
        if h : idx.val < min k arcBlks.val then
          .read (arcBase.val + idx.val) ⟨idx.val, by omega⟩
            (0, inp, finOfNat W (idx.val + 1), outMsgBlks)
        else
          .internal (1, inp, ⟨0, NeZero.pos W⟩, outMsgBlks) frames
    | 1 =>
        if h : idx.val < min k msgBlks.val then
          .read (msgBase.val + idx.val) ⟨k + idx.val, by omega⟩
            (1, inp, finOfNat W (idx.val + 1), outMsgBlks)
        else
          .internal (2, inp, ⟨0, NeZero.pos W⟩, outMsgBlks) frames
    | 2 =>
        let arcs := ((List.range (min k arcBlks.val)).flatMap fun j =>
          if hj : j < k then frames ⟨j, by omega⟩ else [])
        let msgs := ((List.range (min k msgBlks.val)).flatMap fun j =>
          if hj : j < k then frames ⟨k + j, by omega⟩ else [])
        let (cols, outs) := monoLeafPure hi.val arcs msgs
        let outBlks := finOfNat W (min k (numBlocks B outs.length))
        let frames' : Fin (M / B) → List (EMElem W) := fun s =>
          if 2 * k ≤ s.val ∧ s.val < 3 * k then
            (cols.drop ((s.val - 2 * k) * B)).take B
          else if 3 * k ≤ s.val ∧ s.val < 4 * k then
            (outs.drop ((s.val - 3 * k) * B)).take B
          else frames s
        .internal (3, inp, ⟨0, NeZero.pos W⟩, outBlks) frames'
    | 3 =>
        if h : idx.val < min k arcBlks.val then
          .write (colOutBase.val + idx.val) ⟨2 * k + idx.val, by omega⟩
            (3, inp, finOfNat W (idx.val + 1), outMsgBlks)
        else
          .internal (4, inp, ⟨0, NeZero.pos W⟩, outMsgBlks) frames
    | _ =>
        if h : idx.val < min k outMsgBlks.val then
          .write (outMsgBase.val + idx.val) ⟨3 * k + idx.val, by omega⟩
            (4, inp, finOfNat W (idx.val + 1), outMsgBlks)
        else
          .halt outMsgBlks

theorem diskSlice_flatMap_blocks {W : ℕ} {B : ℕ} (hB : 1 ≤ B)
    {disk : ℕ → List (EMElem W)} {base : ℕ} {xs : List (EMElem W)}
    (hds : DiskSlice disk B base xs) :
    ((List.range (numBlocks B xs.length)).flatMap fun j => disk (base + j)) = xs := by
  have hcongr : ((List.range (numBlocks B xs.length)).flatMap fun j => disk (base + j)) =
      ((List.range (numBlocks B xs.length)).flatMap fun j => (xs.drop (j * B)).take B) := by
    apply List.flatMap_congr; intro j hj
    simp only [List.mem_range] at hj
    exact hds j hj
  rw [hcongr]
  exact flatMap_chunks_all hB xs

private theorem emMonoLeaf_readLoop {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B)
    (ph : Fin 5) (inp : LeafIn W) (outMsgBlks : Fin W)
    (base limit offset : ℕ)
    (hlim_W : limit < W) (hoff_le : offset + limit ≤ M / B)
    (hcfg_match : ph.val = 0 ∧ inp.2.1.val = base ∧ min (monoK M B) inp.2.2.1.val = limit ∧
        offset = 0 ∨
      ph.val = 1 ∧ inp.2.2.2.1.val = base ∧ min (monoK M B) inp.2.2.2.2.1.val = limit ∧
        offset = monoK M B)
    (nextPh : Fin 5) (hnext : (ph.val = 0 → nextPh = 1) ∧ (ph.val = 1 → nextPh = 2))
    (outF : Fin W) (restIO : ℕ) (Post : EMConfig W (M / B) → Prop) :
    ∀ (r idx : ℕ) (hri : idx + r = limit) (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      (∀ (j : ℕ) (hj : j < idx), cfg.frames ⟨offset + j, by omega⟩ = cfg.disk (base + j)) →
      (∀ frames' : Fin (M / B) → List (EMElem W),
        (EMConfig.mk frames' cfg.disk).WellFormed B →
        (∀ (j : ℕ) (hj : j < limit), frames' ⟨offset + j, by omega⟩ = cfg.disk (base + j)) →
        (∀ s : Fin (M / B), s.val < offset ∨ offset + limit ≤ s.val → frames' s = cfg.frames s) →
        ∃ cfgEnd, EMExecFrom (emMonoLeaf (W := W) (M := M) (B := B) hF8)
          ((nextPh, inp, ⟨0, NeZero.pos W⟩, outMsgBlks), ⟨frames', cfg.disk⟩)
          (outF, cfgEnd) restIO ∧ Post cfgEnd) →
      ∃ cfgEnd, EMExecFrom (emMonoLeaf (W := W) (M := M) (B := B) hF8)
        ((ph, inp, ⟨idx, by omega⟩, outMsgBlks), cfg)
        (outF, cfgEnd) (r + restIO) ∧ Post cfgEnd := by
  intro r
  induction r with
  | zero =>
      intro idx hri cfg hwf hloaded hk
      have hidx : idx = limit := by omega
      subst hidx
      obtain ⟨cfgEnd, hexec, hpost⟩ := hk cfg.frames hwf hloaded (fun _ _ => rfl)
      rw [Nat.zero_add]
      have hint : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
          (ph, inp, ⟨idx, by omega⟩, outMsgBlks) cfg.frames =
          .internal (nextPh, inp, ⟨0, NeZero.pos W⟩, outMsgBlks) cfg.frames := by
        rcases hcfg_match with ⟨hp0, _, hlim, _⟩ | ⟨hp1, _, hlim, _⟩
        · have hn := hnext.1 hp0; subst hn
          simp only [emMonoLeaf, hp0, hlim, lt_irrefl, ↓reduceDIte]
        · have hn := hnext.2 hp1; subst hn
          simp only [emMonoLeaf, hp1, hlim, lt_irrefl, ↓reduceDIte]
      exact ⟨cfgEnd, EMExecFrom.of_internal hint hwf.1 hexec, hpost⟩
  | succ r' ih =>
      intro idx hri cfg hwf hloaded hk
      let slot : Fin (M / B) := ⟨offset + idx, by omega⟩
      let frames₁ := updateAt cfg.frames slot (cfg.disk (base + idx))
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun s => ?_, hwf.2⟩
        by_cases hs : s = slot
        · subst hs; simp [frames₁, hwf.2]
        · simp [frames₁, hs, hwf.1 s]
      have hloaded₁ : ∀ (j : ℕ) (hj : j < idx + 1),
          frames₁ ⟨offset + j, by omega⟩ = cfg.disk (base + j) := by
        intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · have hne : (⟨offset + j, by omega⟩ : Fin (M / B)) ≠ slot :=
            Fin.ne_of_val_ne (by dsimp [slot]; omega)
          simp only [frames₁, updateAt_of_ne _ _ hne]; exact hloaded j hlt
        · simp [frames₁, slot]
      obtain ⟨cfgEnd, hexec, hpost⟩ := ih (idx + 1) (by omega) ⟨frames₁, cfg.disk⟩ hwf₁ hloaded₁
        (fun frames' hwf' hld hpres => hk frames' hwf' hld fun s hs => by
          rw [hpres s hs]
          have hne : s ≠ slot := Fin.ne_of_val_ne (by dsimp [slot]; rcases hs with h | h <;> omega)
          simp [frames₁, hne])
      have hfn : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
      have hread : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
          (ph, inp, ⟨idx, by omega⟩, outMsgBlks) cfg.frames =
          .read (base + idx) slot (ph, inp, ⟨idx + 1, by omega⟩, outMsgBlks) := by
        rcases hcfg_match with ⟨hp0, hb, hlim, ho⟩ | ⟨hp1, hb, hlim, ho⟩
        · have hph0 : ph = 0 := Fin.ext hp0; subst hph0
          simp only [emMonoLeaf, Fin.val_zero, hb, hlim, show idx < limit by omega, ↓reduceDIte,
            hfn, slot, ho, Nat.zero_add]
        · have hph1 : ph = 1 := Fin.ext hp1; subst hph1
          simp only [emMonoLeaf, Fin.val_one, hb, hlim, show idx < limit by omega, ↓reduceDIte,
            hfn, slot, ho]
      have hio : r' + 1 + restIO = 1 + (r' + restIO) := by omega
      rw [hio]
      exact ⟨cfgEnd, EMExecFrom.of_read hread hexec, hpost⟩

private theorem emMonoLeaf_writeLoop {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B)
    (ph : Fin 5) (inp : LeafIn W) (outMsgBlks : Fin W)
    (base limit offset : ℕ)
    (hlim_W : limit < W) (hoff_le : offset + limit ≤ M / B)
    (hcfg_match : ph.val = 3 ∧ inp.2.2.2.2.2.1.val = base ∧
        min (monoK M B) inp.2.2.1.val = limit ∧ offset = 2 * monoK M B ∨
      ph.val = 4 ∧ inp.2.2.2.2.2.2.val = base ∧
        min (monoK M B) outMsgBlks.val = limit ∧ offset = 3 * monoK M B)
    (restIO : ℕ) (Post : EMConfig W (M / B) → Prop) :
    ∀ (r idx : ℕ) (hri : idx + r = limit) (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      (∀ (j : ℕ) (hj : j < idx), cfg.disk (base + j) = cfg.frames ⟨offset + j, by omega⟩) →
      (∀ disk' : ℕ → List (EMElem W),
        (EMConfig.mk cfg.frames disk').WellFormed B →
        (∀ (j : ℕ) (hj : j < limit), disk' (base + j) = cfg.frames ⟨offset + j, by omega⟩) →
        (∀ a, a < base ∨ base + limit ≤ a → disk' a = cfg.disk a) →
        ∃ cfgEnd,
          (if ph.val = 3 then
            EMExecFrom (emMonoLeaf (W := W) (M := M) (B := B) hF8)
              ((4, inp, ⟨0, NeZero.pos W⟩, outMsgBlks), ⟨cfg.frames, disk'⟩)
              (outMsgBlks, cfgEnd) restIO
          else cfgEnd = ⟨cfg.frames, disk'⟩ ∧ restIO = 0) ∧ Post cfgEnd) →
      ∃ cfgEnd, EMExecFrom (emMonoLeaf (W := W) (M := M) (B := B) hF8)
        ((ph, inp, ⟨idx, by omega⟩, outMsgBlks), cfg)
        (outMsgBlks, cfgEnd) (r + restIO) ∧ Post cfgEnd := by
  intro r
  induction r with
  | zero =>
      intro idx hri cfg hwf hwritten hk
      have hidx : idx = limit := by omega
      subst hidx
      obtain ⟨cfgEnd, hcont, hpost⟩ := hk cfg.disk hwf hwritten (fun _ _ => rfl)
      rw [Nat.zero_add]
      rcases hcfg_match with ⟨hp3, _, hlim, _⟩ | ⟨hp4, _, hlim, _⟩
      · simp only [hp3, ↓reduceIte] at hcont
        have hint : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
            (ph, inp, ⟨idx, by omega⟩, outMsgBlks) cfg.frames =
            .internal (4, inp, ⟨0, NeZero.pos W⟩, outMsgBlks) cfg.frames := by
          simp only [emMonoLeaf, hp3, hlim, lt_irrefl, ↓reduceDIte]
        exact ⟨cfgEnd, EMExecFrom.of_internal hint hwf.1 hcont, hpost⟩
      · simp only [hp4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hcont
        rcases hcont with ⟨rfl, hr0⟩
        rw [hr0]
        have hhalt : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
            (ph, inp, ⟨idx, by omega⟩, outMsgBlks) cfg.frames = .halt outMsgBlks := by
          simp only [emMonoLeaf, hp4, hlim, lt_irrefl, ↓reduceDIte]
        exact ⟨cfg, EMExecFrom.halt hhalt, hpost⟩
  | succ r' ih =>
      intro idx hri cfg hwf hwritten hk
      let slot : Fin (M / B) := ⟨offset + idx, by omega⟩
      let disk₁ := updateAt cfg.disk (base + idx) (cfg.frames slot)
      have hwf₁ : (EMConfig.mk cfg.frames disk₁).WellFormed B := by
        refine ⟨hwf.1, fun a => ?_⟩
        by_cases ha : a = base + idx
        · subst ha; simp [disk₁, hwf.1]
        · simp [disk₁, ha, hwf.2 a]
      have hwritten₁ : ∀ (j : ℕ) (hj : j < idx + 1),
          disk₁ (base + j) = cfg.frames ⟨offset + j, by omega⟩ := by
        intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · simp only [disk₁, updateAt_of_ne _ _ (by omega : base + j ≠ base + idx)]
          exact hwritten j hlt
        · simp [disk₁, slot]
      obtain ⟨cfgEnd, hexec, hpost⟩ := ih (idx + 1) (by omega) ⟨cfg.frames, disk₁⟩ hwf₁ hwritten₁
        (fun disk' hwf' hwr hpres => hk disk' hwf' hwr fun a ha => by
          rw [hpres a ha]
          have hne : a ≠ base + idx := by omega
          simp [disk₁, hne])
      have hfn : finOfNat W (idx + 1) = ⟨idx + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
      have hwr : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
          (ph, inp, ⟨idx, by omega⟩, outMsgBlks) cfg.frames =
          .write (base + idx) slot (ph, inp, ⟨idx + 1, by omega⟩, outMsgBlks) := by
        rcases hcfg_match with ⟨hp3, hb, hlim, ho⟩ | ⟨hp4, hb, hlim, ho⟩
        · have hph3 : ph = 3 := Fin.ext hp3; subst hph3
          simp only [emMonoLeaf, show (3 : Fin 5).val = 3 from rfl, hb, hlim,
            show idx < limit by omega, ↓reduceDIte, hfn, slot, ho]
        · have hph4 : ph = 4 := Fin.ext hp4; subst hph4
          simp only [emMonoLeaf, show (4 : Fin 5).val = 4 from rfl, hb, hlim,
            show idx < limit by omega, ↓reduceDIte, hfn, slot, ho]
      have hio : r' + 1 + restIO = 1 + (r' + restIO) := by omega
      rw [hio]
      exact ⟨cfgEnd, EMExecFrom.of_write hwr hexec, hpost⟩

/-- **Operational Monotone-Coloring Leaf Theorem (`emMonoLeaf_run`)**: given `arcs` (`≤ k` blocks)
at `arcBase` and `inMsgs` (`≤ k` blocks) at `msgBase`, computes `(cols, outs) = monoLeafPure hi arcs
inMsgs` completely in RAM, writing `cols` to `colOutBase` and `outs` to `outMsgBase` and returning
`⟨numBlocks B outs.length, _⟩` in exact
`2 * numBlocks B arcs.length + numBlocks B inMsgs.length + numBlocks B outs.length` I/Os. -/
theorem emMonoLeaf_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    {hi arcBase msgBase colOutBase outMsgBase : Fin W}
    {arcs inMsgs : List (EMElem W)}
    (harcsW : arcs.length < W) (hmsgsW : inMsgs.length < W)
    (harcs_k : numBlocks B arcs.length ≤ monoK M B)
    (hmsgs_k : numBlocks B inMsgs.length ≤ monoK M B)
    (hdisj_co : outMsgBase.val + numBlocks B arcs.length ≤ colOutBase.val ∨
      colOutBase.val + numBlocks B arcs.length ≤ outMsgBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (harcs : DiskSlice cfg.disk B arcBase.val arcs)
    (hmsgs : DiskSlice cfg.disk B msgBase.val inMsgs) :
    let res := monoLeafPure hi.val arcs inMsgs
    let arcBlks : Fin W := ⟨numBlocks B arcs.length, by
      have := numBlocks_le_self (B := B) (N := arcs.length) hB; omega⟩
    let msgBlks : Fin W := ⟨numBlocks B inMsgs.length, by
      have := numBlocks_le_self (B := B) (N := inMsgs.length) hB; omega⟩
    let outBlks : Fin W := ⟨numBlocks B res.2.length, by
      have h1 : res.2.length ≤ arcs.length := (monoLeafPure_lengths hi.val arcs inMsgs).2
      have h2 := numBlocks_le_self (B := B) (N := res.2.length) hB; omega⟩
    ∃ cfg',
      (emMonoLeaf (W := W) (M := M) (B := B) hF8).Run
        (hi, arcBase, arcBlks, msgBase, msgBlks, colOutBase, outMsgBase) cfg
        outBlks cfg'
        (numBlocks B arcs.length + numBlocks B inMsgs.length +
          numBlocks B arcs.length + numBlocks B res.2.length) ∧
      DiskSlice cfg'.disk B colOutBase.val res.1 ∧
      DiskSlice cfg'.disk B outMsgBase.val res.2 ∧
      (∀ a,
        (a < colOutBase.val ∨ colOutBase.val + numBlocks B arcs.length ≤ a) →
        (a < outMsgBase.val ∨ outMsgBase.val + numBlocks B res.2.length ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  let k := monoK M B
  have h4k : 4 * k ≤ M / B := four_mul_monoK_le
  set res := monoLeafPure hi.val arcs inMsgs
  have hlen1 : res.1.length = arcs.length := (monoLeafPure_lengths hi.val arcs inMsgs).1
  have hlen2 : res.2.length ≤ arcs.length := (monoLeafPure_lengths hi.val arcs inMsgs).2
  have hnb2_le_nb1 : numBlocks B res.2.length ≤ numBlocks B arcs.length := numBlocks_mono hlen2
  have hnb2_k : numBlocks B res.2.length ≤ k := hnb2_le_nb1.trans harcs_k
  have haW : numBlocks B arcs.length < W := by
    have := numBlocks_le_self (B := B) (N := arcs.length) hB; omega
  have hmW : numBlocks B inMsgs.length < W := by
    have := numBlocks_le_self (B := B) (N := inMsgs.length) hB; omega
  have hoW : numBlocks B res.2.length < W := by
    have := numBlocks_le_self (B := B) (N := res.2.length) hB; omega
  let inp : LeafIn W :=
    (hi, arcBase, ⟨numBlocks B arcs.length, haW⟩, msgBase, ⟨numBlocks B inMsgs.length, hmW⟩,
      colOutBase, outMsgBase)
  let outBlks : Fin W := ⟨numBlocks B res.2.length, hoW⟩
  let Post : EMConfig W (M / B) → Prop := fun cfg' =>
    DiskSlice cfg'.disk B colOutBase.val res.1 ∧
    DiskSlice cfg'.disk B outMsgBase.val res.2 ∧
    (∀ a,
      (a < colOutBase.val ∨ colOutBase.val + numBlocks B arcs.length ≤ a) →
      (a < outMsgBase.val ∨ outMsgBase.val + numBlocks B res.2.length ≤ a) →
      cfg'.disk a = cfg.disk a)
  have hio_assoc :
      numBlocks B arcs.length + (numBlocks B inMsgs.length +
        (numBlocks B arcs.length + numBlocks B res.2.length)) =
      numBlocks B arcs.length + numBlocks B inMsgs.length +
        numBlocks B arcs.length + numBlocks B res.2.length := by omega
  rw [← hio_assoc]
  -- Phase 0: read arcs
  refine emMonoLeaf_readLoop hF8 0 inp ⟨0, NeZero.pos W⟩
    arcBase.val (numBlocks B arcs.length) 0 haW (by omega)
    (Or.inl ⟨rfl, rfl, min_eq_right harcs_k, rfl⟩) 1 ⟨fun _ => rfl, fun h => by simp at h⟩
    outBlks (numBlocks B inMsgs.length + (numBlocks B arcs.length + numBlocks B res.2.length))
    Post (numBlocks B arcs.length) 0 (by omega) cfg hwf (fun _ h => by omega)
    (fun frames₁ hwf₁ hld₁ _ => ?_)
  -- Phase 1: read msgs
  refine emMonoLeaf_readLoop hF8 1 inp ⟨0, NeZero.pos W⟩
    msgBase.val (numBlocks B inMsgs.length) k hmW (by omega)
    (Or.inr ⟨rfl, rfl, min_eq_right hmsgs_k, rfl⟩) 2 ⟨fun h => by simp at h, fun _ => rfl⟩
    outBlks (numBlocks B arcs.length + numBlocks B res.2.length)
    Post (numBlocks B inMsgs.length) 0 (by omega) ⟨frames₁, cfg.disk⟩ hwf₁ (fun _ h => by omega)
    (fun frames₂ hwf₂ hld₂ hpres₂ => ?_)
  -- Phase 2: RAM computation
  have harcs_rec : ((List.range (min k (numBlocks B arcs.length))).flatMap fun j =>
      if hj : j < k then frames₂ ⟨j, by omega⟩ else []) = arcs := by
    rw [min_eq_right harcs_k]
    have hcongr : ((List.range (numBlocks B arcs.length)).flatMap fun j =>
        if hj : j < k then frames₂ ⟨j, by omega⟩ else []) =
        ((List.range (numBlocks B arcs.length)).flatMap fun j => cfg.disk (arcBase.val + j)) := by
      apply List.flatMap_congr; intro j hj
      simp only [List.mem_range] at hj
      have hjk : j < k := lt_of_lt_of_le hj harcs_k
      simp only [hjk, ↓reduceDIte]
      rw [hpres₂ ⟨j, by omega⟩ (Or.inl hjk)]
      simpa only [Nat.zero_add] using hld₁ j hj
    rw [hcongr]; exact diskSlice_flatMap_blocks hB harcs
  have hmsgs_rec : ((List.range (min k (numBlocks B inMsgs.length))).flatMap fun j =>
      if hj : j < k then frames₂ ⟨k + j, by omega⟩ else []) = inMsgs := by
    rw [min_eq_right hmsgs_k]
    have hcongr : ((List.range (numBlocks B inMsgs.length)).flatMap fun j =>
        if hj : j < k then frames₂ ⟨k + j, by omega⟩ else []) =
        ((List.range (numBlocks B inMsgs.length)).flatMap fun j => cfg.disk (msgBase.val + j)) := by
      apply List.flatMap_congr; intro j hj
      simp only [List.mem_range] at hj
      have hjk : j < k := lt_of_lt_of_le hj hmsgs_k
      simp only [hjk, ↓reduceDIte]; exact hld₂ j hj
    rw [hcongr]; exact diskSlice_flatMap_blocks hB hmsgs
  let frames₃ : Fin (M / B) → List (EMElem W) := fun s =>
    if 2 * k ≤ s.val ∧ s.val < 3 * k then
      (res.1.drop ((s.val - 2 * k) * B)).take B
    else if 3 * k ≤ s.val ∧ s.val < 4 * k then
      (res.2.drop ((s.val - 3 * k) * B)).take B
    else frames₂ s
  have hwf₃ : (EMConfig.mk frames₃ cfg.disk).WellFormed B := by
    refine ⟨fun s => ?_, hwf₂.2⟩
    dsimp only [frames₃]
    split_ifs <;> [exact List.length_take_le B _; exact List.length_take_le B _; exact hwf₂.1 s]
  have hfn_out : finOfNat W (min k (numBlocks B res.2.length)) = outBlks := by
    ext; rw [min_eq_right hnb2_k, finOfNat_val hoW]
  have hint2 : (emMonoLeaf (W := W) (M := M) (B := B) hF8).step
      (2, inp, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) frames₂ =
      .internal (3, inp, ⟨0, NeZero.pos W⟩, outBlks) frames₃ := by
    dsimp only [emMonoLeaf]
    change EMAction.internal ((3 : Fin 5), inp, (⟨0, NeZero.pos W⟩ : Fin W),
        finOfNat W (min k (numBlocks B (monoLeafPure hi.val
          ((List.range (min k (numBlocks B arcs.length))).flatMap fun j =>
            if hj : j < k then frames₂ (⟨j, by omega⟩ : Fin (M / B)) else [])
          ((List.range (min k (numBlocks B inMsgs.length))).flatMap fun j =>
            if hj : j < k then frames₂ (⟨k + j, by omega⟩ : Fin (M / B)) else [])).2.length)))
        (fun s =>
          if 2 * k ≤ s.val ∧ s.val < 3 * k then
            ((monoLeafPure hi.val
              ((List.range (min k (numBlocks B arcs.length))).flatMap fun j =>
                if hj : j < k then frames₂ (⟨j, by omega⟩ : Fin (M / B)) else [])
              ((List.range (min k (numBlocks B inMsgs.length))).flatMap fun j =>
                if hj : j < k then frames₂ (⟨k + j, by omega⟩ : Fin (M / B)) else [])).1.drop
              ((s.val - 2 * k) * B)).take B
          else if 3 * k ≤ s.val ∧ s.val < 4 * k then
            ((monoLeafPure hi.val
              ((List.range (min k (numBlocks B arcs.length))).flatMap fun j =>
                if hj : j < k then frames₂ (⟨j, by omega⟩ : Fin (M / B)) else [])
              ((List.range (min k (numBlocks B inMsgs.length))).flatMap fun j =>
                if hj : j < k then frames₂ (⟨k + j, by omega⟩ : Fin (M / B)) else [])).2.drop
              ((s.val - 3 * k) * B)).take B
          else frames₂ s) = _
    rw [harcs_rec, hmsgs_rec]
    simp only [hfn_out, frames₃, res]
  -- Phase 3 & Phase 4: write cols then write outMsgs
  obtain ⟨cfgEnd, hwr3, hpost⟩ :=
    emMonoLeaf_writeLoop hF8 3 inp outBlks colOutBase.val (numBlocks B arcs.length) (2 * k)
      haW (by omega) (Or.inl ⟨rfl, rfl, min_eq_right harcs_k, rfl⟩) (numBlocks B res.2.length) Post
      (numBlocks B arcs.length) 0 (by omega) ⟨frames₃, cfg.disk⟩ hwf₃ (fun _ h => by omega)
      (fun disk₃ hwf_d3 hwr_c hpres_c => by
        simp only [show (3 : Fin 5).val = 3 from rfl, ↓reduceIte]
        have hio4 : numBlocks B res.2.length = numBlocks B res.2.length + 0 := by omega
        rw [hio4]
        exact emMonoLeaf_writeLoop hF8 4 inp outBlks outMsgBase.val (numBlocks B res.2.length)
          (3 * k) hoW (by omega) (Or.inr ⟨rfl, rfl, min_eq_right hnb2_k, rfl⟩) 0 Post
          (numBlocks B res.2.length) 0 (by omega) ⟨frames₃, disk₃⟩ hwf_d3 (fun _ h => by omega)
          (fun disk₄ _ hwr_o hpres_o => by
            refine ⟨⟨frames₃, disk₄⟩, ⟨by simp, ?_, ?_, ?_⟩⟩
            · intro j hj
              dsimp only
              rw [hlen1] at hj
              have hne_o : colOutBase.val + j < outMsgBase.val ∨
                  outMsgBase.val + numBlocks B res.2.length ≤ colOutBase.val + j := by
                rcases hdisj_co with h | h <;> [right; left] <;> omega
              rw [hpres_o _ hne_o]; dsimp only; rw [hwr_c j hj]
              have hlt_k : j < k := lt_of_lt_of_le hj harcs_k
              simp [frames₃, show 2 * k ≤ 2 * k + j ∧ 2 * k + j < 3 * k by omega]
            · intro j hj
              dsimp only
              rw [hwr_o j hj]
              have hlt_k : j < k := lt_of_lt_of_le hj hnb2_k
              simp [frames₃, show 3 * k ≤ 3 * k + j ∧ 3 * k + j < 4 * k by omega]
            · intro a ha1 ha2
              dsimp only
              rw [hpres_o a ha2]; dsimp only; rw [hpres_c a ha1]))
  exact ⟨cfgEnd, EMExecFrom.of_internal hint2 hwf₃.1 hwr3, hpost⟩

end Papers.arxiv_2210_13057
