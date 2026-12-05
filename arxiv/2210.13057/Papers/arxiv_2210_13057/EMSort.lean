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

public import Papers.arxiv_2210_13057.EMSortMerge

import Mathlib.Tactic.Ring

/-!
# Aggarwal–Vitter External-Memory Merge Sort (`emSort`)

This module builds full external-memory merge sort on top of `emMakeRuns` (`EMSortCore`) and
`emMergeGroup` (`EMSortMerge`):

- `emMergePass` & `emMergePass_run`: merges all `k`-way groups (`k = mergeK M B = (M / B - 1) / 2`)
  in exact `2 * numBlocks B xs.length` I/Os.
- `emSort` & `emSort_run`: runs Phase 0 (`emMakeRuns`) into `outBase` or `scratchBase` based on
  pass-count parity, then executes ping-pong `emMergePass`es landing directly in `outBase` in at
  most `6 * sortIO M B xs.length` I/Os for any total preorder `le`, `1 ≤ B`, `6 ≤ M / B`, and
  `xs.length < W`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Operational full merge pass (`emMergePass`) -/

/-- Loop body of `emMergePass`: merges one group of at most `mergeK M B * runBlks` blocks and
advances `groupStart`. State: `(inBase, outBase, totalBlks, runBlks, groupStart)`. -/
@[expose]
def emMergePassBody {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W × Fin W) ⊕ Unit) :=
  let St := Fin W × Fin W × Fin W × Fin W × Fin W
  let dispatch : EMProg W M B St (Unit ⊕ (St × St)) :=
    EMProg.pure fun s =>
      let (inBase, outBase, totalBlks, runBlks, groupStart) := s
      if totalBlks.val ≤ groupStart.val then .inl ()
      else
        let gBlks := min (totalBlks.val - groupStart.val) (mergeK M B * runBlks.val)
        let nextStart := finOfNat W (groupStart.val + gBlks)
        .inr ((inBase, outBase, totalBlks, runBlks, nextStart),
          (inBase, outBase, groupStart, finOfNat W gBlks, runBlks))
  let branchDone : EMProg W M B Unit (St ⊕ Unit) := EMProg.pure fun () => .inr ()
  let branchRun : EMProg W M B (St × St) (St ⊕ Unit) :=
    ((emMergeGroup (W := W) (M := M) (B := B) le).first St).comp
      (EMProg.pure fun (stNext, ()) => .inl stNext)
  dispatch.comp (branchDone.cond branchRun)

/-- Operational `k`-way merge pass (`emMergePass`): input `(inBase, outBase, totalBlks, runBlks)`,
merges all groups of `k = mergeK M B` runs of `runBlks` blocks into `outBase` in exact
`2 * totalBlks` I/Os. -/
@[expose]
def emMergePass {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
  (EMProg.pure fun (inBase, outBase, totalBlks, runBlks) =>
      (inBase, outBase, totalBlks, runBlks, (⟨0, NeZero.pos W⟩ : Fin W))).comp
    (emMergePassBody (W := W) (M := M) (B := B) le).loop

private theorem groupRuns_eq_emRuns {α : Type*} {B : ℕ} (hB : 1 ≤ B)
    (xs : List α) (k rBlks g : ℕ)
    (hgs : g * (k * rBlks) ≤ numBlocks B xs.length) :
    let gStart := g * (k * rBlks)
    let gBlks := min (numBlocks B xs.length - gStart) (k * rBlks)
    ((List.range k).map fun i =>
      let s := min (gStart + gBlks) (gStart + i * rBlks)
      let e := min (gStart + gBlks) (gStart + (i + 1) * rBlks)
      (xs.drop (s * B)).take ((e - s) * B)) =
      groupRuns (rBlks * B) k xs g := by
  rw [groupRuns_eq_map]; dsimp only
  apply List.map_congr_left
  intro i hi_mem
  have hi : i < k := List.mem_range.mp hi_mem
  have hxs_le : xs.length ≤ numBlocks B xs.length * B := le_numBlocks_mul hB
  set gStart := g * (k * rBlks)
  set gBlks := min (numBlocks B xs.length - gStart) (k * rBlks)
  have haddr : (g * k + i) * (rBlks * B) = (gStart + i * rBlks) * B := by
    dsimp only [gStart]; ring
  rw [haddr]
  by_cases h1 : gStart + (i + 1) * rBlks ≤ gStart + gBlks
  · have h2 : gStart + i * rBlks ≤ gStart + gBlks := by
      have : i * rBlks ≤ (i + 1) * rBlks := Nat.mul_le_mul_right rBlks (Nat.le_succ i)
      omega
    rw [min_eq_right h2, min_eq_right h1]
    have hsub : gStart + (i + 1) * rBlks - (gStart + i * rBlks) = rBlks := by
      have : (i + 1) * rBlks = i * rBlks + rBlks := by ring
      omega
    rw [hsub]
  · by_cases h2 : gStart + i * rBlks ≤ gStart + gBlks
    · rw [min_eq_right h2, min_eq_left (by omega)]
      have hge_nb : gStart + gBlks = numBlocks B xs.length := by
        have : (i + 1) * rBlks ≤ k * rBlks := Nat.mul_le_mul_right rBlks hi
        omega
      have hdrop_le : (xs.drop ((gStart + i * rBlks) * B)).length ≤
          (gStart + gBlks - (gStart + i * rBlks)) * B := by
        rw [List.length_drop, hge_nb]
        have hsub : (numBlocks B xs.length - (gStart + i * rBlks)) * B =
            numBlocks B xs.length * B - (gStart + i * rBlks) * B := Nat.sub_mul _ _ _
        omega
      have hle_rB : gStart + gBlks - (gStart + i * rBlks) ≤ rBlks := by
        have : (i + 1) * rBlks = i * rBlks + rBlks := by ring
        omega
      rw [List.take_of_length_le hdrop_le,
        List.take_of_length_le (hdrop_le.trans (Nat.mul_le_mul_right B hle_rB))]
    · rw [min_eq_left (by omega), min_eq_left (by omega), Nat.sub_self, Nat.zero_mul,
        List.take_zero]
      have hge_nb : gStart + gBlks = numBlocks B xs.length := by
        have : i * rBlks ≤ k * rBlks := Nat.mul_le_mul_right rBlks (by omega)
        omega
      have hdrop0 : xs.length ≤ (gStart + i * rBlks) * B := by
        have : numBlocks B xs.length * B ≤ (gStart + i * rBlks) * B :=
          Nat.mul_le_mul_right B (by omega)
        omega
      rw [List.drop_eq_nil_of_le hdrop0, List.take_nil]

private theorem emMergePass_loop_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (hkW : mergeK M B < W)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {rBlks : ℕ} (hrBlks_pos : 1 ≤ rBlks) (hrBlksW : rBlks < W)
    {xs : List (EMElem W)} (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    (rem g : ℕ) (hd : g * (mergeK M B * rBlks) + rem = numBlocks B xs.length)
    (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B)
    (hsliceIn : DiskSlice cfg.disk B inBase.val xs)
    (hdiskOut : ∀ j < g * (mergeK M B * rBlks),
      cfg.disk (outBase.val + j) =
        ((mergePassList le (mergeK M B) (rBlks * B) xs).drop (j * B)).take B) :
    let ys := mergePassList le (mergeK M B) (rBlks * B) xs
    ∃ cfg',
      (emMergePassBody (W := W) (M := M) (B := B) le).loop.Run
        (inBase, outBase,
          ⟨numBlocks B xs.length, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨rBlks, hrBlksW⟩,
          ⟨g * (mergeK M B * rBlks), by
            have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩)
        cfg () cfg' (2 * rem) ∧
      DiskSlice cfg'.disk B outBase.val ys ∧
      (∀ a, a < outBase.val + g * (mergeK M B * rBlks) ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hk_ge2 : 2 ≤ mergeK M B := two_le_mergeK hF6
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  have hnbW : numBlocks B xs.length < W := by omega
  induction rem using Nat.strongRecOn generalizing g cfg with
  | ind rem ih =>
      dsimp only
      let ys := mergePassList le (mergeK M B) (rBlks * B) xs
      have hgStartW : g * (mergeK M B * rBlks) < W := by omega
      by_cases hrem0 : rem = 0
      · subst hrem0
        have hgs_eq : g * (mergeK M B * rBlks) = numBlocks B xs.length := by omega
        have hbody : (emMergePassBody (W := W) (M := M) (B := B) le).Run
            (inBase, outBase, ⟨numBlocks B xs.length, hnbW⟩, ⟨rBlks, hrBlksW⟩,
              ⟨g * (mergeK M B * rBlks), hgStartW⟩)
            cfg (.inr ()) cfg 0 := by
          dsimp only [emMergePassBody]
          rw [← Nat.zero_add 0]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [show numBlocks B xs.length ≤ g * (mergeK M B * rBlks) by omega, ↓reduceIte]
          exact EMProg.run_cond_inl (EMProg.run_pure _ () cfg)
        refine ⟨cfg, EMProg.run_loop_done hbody, fun j hj => ?_, fun _ _ => rfl⟩
        rw [mergePassList_length] at hj
        exact hdiskOut j (by omega)
      · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
        set gBlks := min rem (mergeK M B * rBlks)
        have hgBlks_pos : 0 < gBlks := by
          have : 0 < mergeK M B * rBlks := Nat.mul_pos (by omega) hrBlks_pos
          simp only [gBlks]; omega
        have hgBlksW : gBlks < W := by have : gBlks ≤ rem := min_le_left _ _; omega
        have hgEnd : g * (mergeK M B * rBlks) + gBlks ≤ numBlocks B xs.length := by
          have : gBlks ≤ rem := min_le_left _ _; omega
        have hgCover : gBlks ≤ mergeK M B * rBlks := min_le_right _ _
        have hnextW : g * (mergeK M B * rBlks) + gBlks < W := by omega
        obtain ⟨cfg₁, hmg, hds₁, hout₁⟩ := emMergeGroup_run hB hF6 hkW le hgStartW hgBlksW hrBlksW
          hxsW hgEnd hgCover hdisj hwf hsliceIn
        have hwf₁ : cfg₁.WellFormed B := hmg.wellFormed hwf
        have hsliceIn₁ : DiskSlice cfg₁.disk B inBase.val xs := by
          refine hsliceIn.frame_unchanged fun j hj => hout₁ _ ?_
          rcases hdisj with h0 | h0 <;> [right; left] <;> omega
        have hsub_rem : numBlocks B xs.length - g * (mergeK M B * rBlks) = rem := by omega
        have hfn1 : finOfNat W (g * (mergeK M B * rBlks) + gBlks) =
            ⟨g * (mergeK M B * rBlks) + gBlks, hnextW⟩ := by ext; exact finOfNat_val hnextW
        have hfn2 : finOfNat W gBlks = ⟨gBlks, hgBlksW⟩ := by ext; exact finOfNat_val hgBlksW
        have hbody : (emMergePassBody (W := W) (M := M) (B := B) le).Run
            (inBase, outBase, ⟨numBlocks B xs.length, hnbW⟩, ⟨rBlks, hrBlksW⟩,
              ⟨g * (mergeK M B * rBlks), hgStartW⟩)
            cfg
            (.inl (inBase, outBase, ⟨numBlocks B xs.length, hnbW⟩, ⟨rBlks, hrBlksW⟩,
              ⟨g * (mergeK M B * rBlks) + gBlks, hnextW⟩))
            cfg₁ (2 * gBlks) := by
          dsimp only [emMergePassBody]
          rw [← Nat.zero_add (2 * gBlks)]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [show ¬ (numBlocks B xs.length ≤ g * (mergeK M B * rBlks)) by omega, ↓reduceIte,
            hsub_rem]
          rw [show min rem (mergeK M B * rBlks) = gBlks from rfl, hfn1, hfn2]
          apply EMProg.run_cond_inr
          rw [← Nat.add_zero (2 * gBlks)]
          exact EMProg.run_comp hwf (EMProg.run_first _ hmg) (EMProg.run_pure _ _ cfg₁)
        have hgroup_eq : ((List.range (mergeK M B)).map fun i =>
            let s := min (g * (mergeK M B * rBlks) + gBlks) (g * (mergeK M B * rBlks) + i * rBlks)
            let e := min (g * (mergeK M B * rBlks) + gBlks)
              (g * (mergeK M B * rBlks) + (i + 1) * rBlks)
            (xs.drop (s * B)).take ((e - s) * B)) = groupRuns (rBlks * B) (mergeK M B) xs g := by
          have := groupRuns_eq_emRuns hB xs (mergeK M B) rBlks g (by omega)
          simpa only [hsub_rem] using this
        have hblock_in_pass : ∀ j < gBlks,
            ((ys.drop ((g * (mergeK M B * rBlks) + j) * B)).take B) =
              ((kMerge le (groupRuns (rBlks * B) (mergeK M B) xs g)).drop (j * B)).take B := by
          intro j hj
          have hgl_pos : 1 ≤ mergeK M B * (rBlks * B) :=
            Nat.mul_pos (by omega) (Nat.mul_pos hrBlks_pos hB)
          have hg_lt : g < numBlocks (mergeK M B * (rBlks * B)) xs.length := by
            by_contra hge; push Not at hge
            have h1 := le_numBlocks_mul (B := mergeK M B * (rBlks * B)) (N := xs.length) hgl_pos
            have h2 : xs.length ≤ g * (mergeK M B * rBlks) * B := by
              have hle1 : numBlocks (mergeK M B * (rBlks * B)) xs.length *
                  (mergeK M B * (rBlks * B)) ≤ g * (mergeK M B * (rBlks * B)) :=
                Nat.mul_le_mul_right _ hge
              have hmul : g * (mergeK M B * (rBlks * B)) = g * (mergeK M B * rBlks) * B := by ring
              omega
            have hnb := numBlocks_mono (B := B) h2
            rw [numBlocks_of_mod_zero hB (Nat.mul_mod_left _ _), Nat.mul_div_cancel _ hB] at hnb
            omega
          have hslice_g : (ys.drop (g * (mergeK M B * (rBlks * B)))).take
              (mergeK M B * (rBlks * B)) =
              kMerge le (groupRuns (rBlks * B) (mergeK M B) xs g) := by
            dsimp only [ys]
            have hrB : rBlks * B ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hrBlks_pos hB)
            rw [mergePassList_of_pos le (by omega) hrB]
            have hdt := drop_take_flatMap_chunks (chunkLen := mergeK M B * (rBlks * B))
              (n := numBlocks (mergeK M B * (rBlks * B)) xs.length)
              (f := fun r => kMerge le (groupRuns (rBlks * B) (mergeK M B) xs r))
              (fun i _ hi1 => by
                rw [(kMerge_perm le _).length_eq, groupRuns_flatten, List.length_take,
                  List.length_drop]
                have hgt : (i + 1) * (mergeK M B * (rBlks * B)) < xs.length := by
                  by_contra hle; push Not at hle
                  have hnb := numBlocks_mono (B := mergeK M B * (rBlks * B)) hle
                  rw [numBlocks_of_mod_zero hgl_pos (Nat.mul_mod_left _ _),
                    Nat.mul_div_cancel _ hgl_pos] at hnb
                  omega
                have : (i + 1) * (mergeK M B * (rBlks * B)) =
                    i * (mergeK M B * (rBlks * B)) + mergeK M B * (rBlks * B) := by ring
                omega)
              (fun i _ => by
                rw [(kMerge_perm le _).length_eq, groupRuns_flatten]
                exact List.length_take_le _ _) g
            rw [hdt]; simp only [hg_lt, ↓reduceIte]
          have haddr : (g * (mergeK M B * rBlks) + j) * B =
              g * (mergeK M B * (rBlks * B)) + j * B := by ring
          have hjB : j * B + B ≤ mergeK M B * (rBlks * B) := by
            have h1 : (j + 1) * B ≤ (mergeK M B * rBlks) * B := Nat.mul_le_mul_right B (by omega)
            have h2 : (j + 1) * B = j * B + B := by ring
            have h3 : (mergeK M B * rBlks) * B = mergeK M B * (rBlks * B) := by ring
            omega
          rw [haddr, ← hslice_g, List.drop_take, List.take_take,
            Nat.min_eq_left (by omega : B ≤ mergeK M B * (rBlks * B) - j * B), List.drop_drop,
            Nat.add_comm]
        have hdiskOut₁ : ∀ j < g * (mergeK M B * rBlks) + gBlks,
            cfg₁.disk (outBase.val + j) = (ys.drop (j * B)).take B := by
          intro j hj
          by_cases hlt : j < g * (mergeK M B * rBlks)
          · rw [hout₁ _ (by left; omega)]
            exact hdiskOut j hlt
          · have hsub : j - g * (mergeK M B * rBlks) < gBlks := by omega
            have haddr : outBase.val + j =
                outBase.val + g * (mergeK M B * rBlks) + (j - g * (mergeK M B * rBlks)) := by omega
            rw [haddr, hds₁ (j - g * (mergeK M B * rBlks)) hsub, hgroup_eq,
              ← hblock_in_pass (j - g * (mergeK M B * rBlks)) hsub]
            have : g * (mergeK M B * rBlks) + (j - g * (mergeK M B * rBlks)) = j := by omega
            rw [this]
        by_cases hleKR : mergeK M B * rBlks ≤ rem
        · have hgb : gBlks = mergeK M B * rBlks := min_eq_right hleKR
          have hnext_eq : g * (mergeK M B * rBlks) + gBlks = (g + 1) * (mergeK M B * rBlks) := by
            rw [hgb]; ring
          obtain ⟨cfg', hrest, hds', hout'⟩ := ih (rem - gBlks) (by omega) (g + 1) (by omega) cfg₁
            hwf₁ hsliceIn₁ (fun j hj => hdiskOut₁ j (by omega))
          have hrest' : (emMergePassBody (W := W) (M := M) (B := B) le).loop.Run
              (inBase, outBase, ⟨numBlocks B xs.length, hnbW⟩, ⟨rBlks, hrBlksW⟩,
                ⟨g * (mergeK M B * rBlks) + gBlks, hnextW⟩)
              cfg₁ () cfg' (2 * (rem - gBlks)) := by
            simpa only [hnext_eq] using hrest
          have hfull := EMProg.run_loop_step hwf hbody hrest'
          have hio : 2 * gBlks + 2 * (rem - gBlks) = 2 * rem := by omega
          rw [hio] at hfull
          refine ⟨cfg', hfull, hds', fun a ha => ?_⟩
          rw [hout' a (by rcases ha with ha | ha <;> [left; right] <;> omega),
            hout₁ a (by rcases ha with ha | ha <;> [left; right] <;> omega)]
        · have hgb : gBlks = rem := min_eq_left (by omega)
          have hdone_body : (emMergePassBody (W := W) (M := M) (B := B) le).Run
              (inBase, outBase, ⟨numBlocks B xs.length, hnbW⟩, ⟨rBlks, hrBlksW⟩,
                ⟨g * (mergeK M B * rBlks) + gBlks, hnextW⟩)
              cfg₁ (.inr ()) cfg₁ 0 := by
            dsimp only [emMergePassBody]
            rw [← Nat.zero_add 0]
            refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
            simp only [show numBlocks B xs.length ≤ g * (mergeK M B * rBlks) + gBlks by omega,
              ↓reduceIte]
            exact EMProg.run_cond_inl (EMProg.run_pure _ () cfg₁)
          have hfull := EMProg.run_loop_step hwf hbody (EMProg.run_loop_done hdone_body)
          have hio : 2 * gBlks + 0 = 2 * rem := by omega
          rw [hio] at hfull
          refine ⟨cfg₁, hfull, fun j hj => ?_, fun a ha => ?_⟩
          · rw [mergePassList_length] at hj
            exact hdiskOut₁ j (by omega)
          · exact hout₁ a (by rcases ha with ha | ha <;> [left; right] <;> omega)

/-- **Operational `k`-way merge pass theorem (`emMergePass_run`)**: transforms `xs` at `inBase` into
`mergePassList le (mergeK M B) (rBlks * B) xs` at `outBase` in exact `2 * numBlocks B xs.length`
I/Os! -/
theorem emMergePass_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (hkW : mergeK M B < W)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {rBlks : ℕ} (hrBlks_pos : 1 ≤ rBlks) (hrBlksW : rBlks < W)
    {xs : List (EMElem W)} (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hsliceIn : DiskSlice cfg.disk B inBase.val xs) :
    let ys := mergePassList le (mergeK M B) (rBlks * B) xs
    ∃ cfg',
      (emMergePass (W := W) (M := M) (B := B) le).Run
        (inBase, outBase,
          ⟨numBlocks B xs.length, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨rBlks, hrBlksW⟩)
        cfg () cfg' (2 * numBlocks B xs.length) ∧
      DiskSlice cfg'.disk B outBase.val ys ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  obtain ⟨cfg', hloop, hds', hout'⟩ := emMergePass_loop_run hB hF6 hkW le hrBlks_pos hrBlksW hxsW
    hdisj (numBlocks B xs.length) 0 (by simp) cfg hwf hsliceIn (by intro j hj; simp at hj)
  refine ⟨cfg', ?_, hds', by simpa using hout'⟩
  dsimp only [emMergePass]
  rw [← Nat.zero_add (2 * numBlocks B xs.length)]
  exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (by simpa using hloop)

/-! ### Pass-count arithmetic and full `emSort` -/

/-- Exact number of `k`-way merge passes needed to grow initial run length `runBlks` to `≥ Q`. -/
@[expose]
def mergePassCountAux (k Q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, runBlks =>
      if Q ≤ runBlks then 0
      else 1 + mergePassCountAux k Q fuel (k * runBlks)

/-- Number of `k`-way merge passes needed after Phase 0 (`F`-block runs) for `Q` total blocks. -/
@[expose]
def mergePassCount (k F Q : ℕ) : ℕ :=
  mergePassCountAux k Q Q F

private theorem mergePassCountAux_le_of_pow {k Q fuel r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (t : ℕ) (hle : Q ≤ r * k ^ t) :
    mergePassCountAux k Q fuel r ≤ t := by
  induction fuel generalizing r t with
  | zero => simp [mergePassCountAux]
  | succ f ih =>
      unfold mergePassCountAux
      split_ifs with hQ
      · exact Nat.zero_le _
      · cases t with
        | zero => simp at hle; omega
        | succ t' =>
            have hle' : Q ≤ (k * r) * k ^ t' := by
              have : (k * r) * k ^ t' = r * k ^ (t' + 1) := by rw [pow_succ]; ring
              omega
            have hrec := ih (r := k * r) (Nat.mul_pos (by omega) hr) t' hle'
            omega

private theorem le_cube_half_sub_one {F : ℕ} (hF : 6 ≤ F) :
    F ≤ ((F - 1) / 2) ^ 3 := by
  set k := (F - 1) / 2
  have hk2 : 2 ≤ k := by omega
  have hF_le : F ≤ 2 * k + 2 := by omega
  by_cases hk3 : k = 2
  · have : F ≤ 6 := by omega
    rw [hk3]; omega
  · have hk_ge3 : 3 ≤ k := by omega
    have hk2_ge : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge3
    have hk3_ge : 3 * k ≤ k ^ 3 := by
      calc 3 * k ≤ k * k := hk2_ge
        _ ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
        _ = k ^ 3 := by ring
    omega

private theorem mergePassCount_le_three_log {M B Q : ℕ} (hF : 6 ≤ M / B) :
    mergePassCount (mergeK M B) (M / B) Q ≤ 3 * Nat.log (M / B) (max 1 Q) := by
  unfold mergePassCount
  have hk2 : 2 ≤ mergeK M B := two_le_mergeK hF
  have hcube : M / B ≤ (mergeK M B) ^ 3 := le_cube_half_sub_one hF
  set L := Nat.log (M / B) (max 1 Q)
  have hpow : Q ≤ (M / B) * (mergeK M B) ^ (3 * L) := by
    have hlt : max 1 Q < (M / B) ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (max 1 Q)
    have hle1 : Q ≤ (M / B) ^ (L + 1) := by have : Q ≤ max 1 Q := le_max_right _ _; omega
    have hle2 : (M / B) ^ L ≤ ((mergeK M B) ^ 3) ^ L := Nat.pow_le_pow_left hcube L
    rw [pow_succ'] at hle1
    calc Q ≤ (M / B) * (M / B) ^ L := hle1
      _ ≤ (M / B) * ((mergeK M B) ^ 3) ^ L := Nat.mul_le_mul_left (M / B) hle2
      _ = (M / B) * (mergeK M B) ^ (3 * L) := by rw [← pow_mul]
  exact mergePassCountAux_le_of_pow hk2 (by omega) (3 * L) hpow

/-- Loop body for the ping-pong merge phase of `emSort`.
State: `(curBuf, altBuf, totalBlks, runBlks)`. -/
@[expose]
def emSortLoopBody {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W) ⊕ Unit) :=
  let St := Fin W × Fin W × Fin W × Fin W
  let dispatch : EMProg W M B St (Unit ⊕ (St × St)) :=
    EMProg.pure fun s =>
      let (curBuf, altBuf, totalBlks, runBlks) := s
      if totalBlks.val ≤ runBlks.val then .inl ()
      else
        let nextRun := finOfNat W (min totalBlks.val (mergeK M B * runBlks.val))
        .inr ((altBuf, curBuf, totalBlks, nextRun), (curBuf, altBuf, totalBlks, runBlks))
  let branchDone : EMProg W M B Unit (St ⊕ Unit) := EMProg.pure fun () => .inr ()
  let branchPass : EMProg W M B (St × St) (St ⊕ Unit) :=
    ((emMergePass (W := W) (M := M) (B := B) le).first St).comp
      (EMProg.pure fun (stNext, ()) => .inl stNext)
  dispatch.comp (branchDone.cond branchPass)

/-- **Aggarwal–Vitter External-Memory Merge Sort (`emSort`)**:
Input `(inBase, totalBlks, scratchBase, outBase)`.
Runs Phase 0 (`emMakeRuns`) into `outBase` or `scratchBase` according to pass-count parity, then
runs ping-pong `k`-way `emMergePass`es landing directly in `outBase` with zero extra copy pass. -/
@[expose]
def emSort {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
  let St := Fin W × Fin W × Fin W × Fin W
  let setup : EMProg W M B St (St × (Fin W × Fin W × Fin W)) :=
    EMProg.pure fun (inBase, totalBlks, scratchBase, outBase) =>
      let t := mergePassCount (mergeK M B) (M / B) totalBlks.val
      let initRun := finOfNat W (min totalBlks.val (M / B))
      if t % 2 = 0 then
        ((outBase, scratchBase, totalBlks, initRun), (inBase, totalBlks, outBase))
      else
        ((scratchBase, outBase, totalBlks, initRun), (inBase, totalBlks, scratchBase))
  setup.comp
    (((emMakeRuns (W := W) (M := M) (B := B) le).first St).comp
      ((EMProg.pure fun (st, ()) => st).comp
        (emSortLoopBody (W := W) (M := M) (B := B) le).loop))

private theorem emSort_pingpong_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    (le : EMElem W → EMElem W → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {xs0 : List (EMElem W)} (hxsW : xs0.length < W)
    (fuel rBlks : ℕ) (hrF : M / B ≤ rBlks)
    (hfuel : numBlocks B xs0.length - rBlks ≤ fuel)
    (curBuf altBuf : Fin W)
    (hdisj : altBuf.val + numBlocks B xs0.length ≤ curBuf.val ∨
      curBuf.val + numBlocks B xs0.length ≤ altBuf.val)
    (xs : List (EMElem W)) (hperm : xs.Perm xs0)
    (hsorted : SortedRuns le (rBlks * B) xs)
    (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B curBuf.val xs) :
    let Q := numBlocks B xs0.length
    let t := mergePassCountAux (mergeK M B) Q fuel rBlks
    let finalBuf := if t % 2 = 0 then curBuf else altBuf
    ∃ ys cfg',
      (emSortLoopBody (W := W) (M := M) (B := B) le).loop.Run
        (curBuf, altBuf,
          ⟨Q, by have := numBlocks_le_self (B := B) (N := xs0.length) hB; omega⟩,
          ⟨min Q rBlks, by have := numBlocks_le_self (B := B) (N := xs0.length) hB; omega⟩)
        cfg () cfg' (t * (2 * Q)) ∧
      ys.Perm xs0 ∧
      ys.Pairwise (fun a b => le a b = true) ∧
      DiskSlice cfg'.disk B finalBuf.val ys ∧
      (∀ a, (a < curBuf.val ∨ curBuf.val + Q ≤ a) → (a < altBuf.val ∨ altBuf.val + Q ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  have hk2 : 2 ≤ mergeK M B := two_le_mergeK hF6
  have hk_lt : mergeK M B < M / B := mergeK_lt_div hF6
  have hnb_le : numBlocks B xs0.length ≤ xs0.length := numBlocks_le_self hB
  have hQW : numBlocks B xs0.length < W := by omega
  induction fuel generalizing rBlks curBuf altBuf xs cfg with
  | zero =>
      dsimp only
      have hQ_le : numBlocks B xs0.length ≤ rBlks := by omega
      have hmin_eq : min (numBlocks B xs0.length) rBlks = numBlocks B xs0.length :=
        min_eq_left hQ_le
      have hbody : (emSortLoopBody (W := W) (M := M) (B := B) le).Run
          (curBuf, altBuf, ⟨numBlocks B xs0.length, hQW⟩,
            ⟨min (numBlocks B xs0.length) rBlks, by omega⟩)
          cfg (.inr ()) cfg 0 := by
        dsimp only [emSortLoopBody]
        rw [← Nat.zero_add 0]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        simp only [hmin_eq, le_refl, ↓reduceIte]
        exact EMProg.run_cond_inl (EMProg.run_pure _ () cfg)
      have hpw : xs.Pairwise (fun a b => le a b = true) := by
        apply sortedRuns_pairwise_of_le hsorted
        rw [hperm.length_eq]
        exact (le_numBlocks_mul hB).trans (Nat.mul_le_mul_right B hQ_le)
      refine ⟨xs, cfg, ?_, hperm, hpw, ?_, fun _ _ _ => rfl⟩
      · simpa [mergePassCountAux] using EMProg.run_loop_done hbody
      · simpa [mergePassCountAux] using hslice
  | succ f ih =>
      dsimp only
      set Q := numBlocks B xs0.length
      by_cases hQ_le : Q ≤ rBlks
      · have ht0 : mergePassCountAux (mergeK M B) (numBlocks B xs0.length) (f + 1) rBlks = 0 := by
          unfold mergePassCountAux; simp [show numBlocks B xs0.length ≤ rBlks from hQ_le]
        have hmin_eq : min Q rBlks = Q := min_eq_left hQ_le
        have hbody : (emSortLoopBody (W := W) (M := M) (B := B) le).Run
            (curBuf, altBuf, ⟨Q, hQW⟩, ⟨min Q rBlks, by omega⟩) cfg (.inr ()) cfg 0 := by
          dsimp only [emSortLoopBody]
          rw [← Nat.zero_add 0]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [hmin_eq, le_refl, ↓reduceIte]
          exact EMProg.run_cond_inl (EMProg.run_pure _ () cfg)
        have hpw : xs.Pairwise (fun a b => le a b = true) := by
          apply sortedRuns_pairwise_of_le hsorted
          rw [hperm.length_eq]
          exact (le_numBlocks_mul hB).trans (Nat.mul_le_mul_right B hQ_le)
        refine ⟨xs, cfg, ?_, hperm, hpw, ?_, fun _ _ _ => rfl⟩
        · simpa only [ht0, Nat.zero_mul] using EMProg.run_loop_done hbody
        · simpa only [ht0, Nat.zero_mod, ↓reduceIte] using hslice
      · have hr_lt : rBlks < Q := by omega
        have hmin_eq : min Q rBlks = rBlks := min_eq_right (by omega)
        have hrPos : 1 ≤ rBlks := by omega
        have hrW : rBlks < W := by omega
        have hkW : mergeK M B < W := by omega
        have hxs_len : xs.length = xs0.length := hperm.length_eq
        have hQ_xs : numBlocks B xs.length = Q := by rw [hxs_len]
        obtain ⟨cfg₁, hpass, hds₁, hout₁⟩ := emMergePass_run hB hF6 hkW le hrPos hrW
          (by omega : xs.length < W) (by rwa [hQ_xs]) hwf hslice
        have hwf₁ : cfg₁.WellFormed B := hpass.wellFormed hwf
        have hnextRunW : min Q (mergeK M B * rBlks) < W := by
          have : min Q (mergeK M B * rBlks) ≤ Q := min_le_left _ _; omega
        have hfn : finOfNat W (min Q (mergeK M B * rBlks)) =
            ⟨min Q (mergeK M B * rBlks), hnextRunW⟩ := by
          ext; exact finOfNat_val hnextRunW
        have hpass' : (emMergePass (W := W) (M := M) (B := B) le).Run
            (curBuf, altBuf, ⟨Q, hQW⟩, ⟨rBlks, hrW⟩) cfg () cfg₁ (2 * Q) := by
          simpa only [hQ_xs] using hpass
        have hbody : (emSortLoopBody (W := W) (M := M) (B := B) le).Run
            (curBuf, altBuf, ⟨Q, hQW⟩, ⟨min Q rBlks, by omega⟩)
            cfg (.inl (altBuf, curBuf, ⟨Q, hQW⟩, ⟨min Q (mergeK M B * rBlks), hnextRunW⟩))
            cfg₁ (2 * Q) := by
          dsimp only [emSortLoopBody]
          rw [← Nat.zero_add (2 * Q)]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [hmin_eq, show ¬ (Q ≤ rBlks) by omega, ↓reduceIte, hfn]
          apply EMProg.run_cond_inr
          rw [← Nat.add_zero (2 * Q)]
          exact EMProg.run_comp hwf (EMProg.run_first _ hpass') (EMProg.run_pure _ _ cfg₁)
        have hkr_gt : rBlks < mergeK M B * rBlks := by
          have : 2 * rBlks ≤ mergeK M B * rBlks := Nat.mul_le_mul_right rBlks hk2
          omega
        have hkr_F : M / B ≤ mergeK M B * rBlks := by omega
        have hxs₁_perm : (mergePassList le (mergeK M B) (rBlks * B) xs).Perm xs0 :=
          (mergePassList_perm le (mergeK M B) (rBlks * B) xs).trans hperm
        have hxs₁_sorted : SortedRuns le (mergeK M B * rBlks * B)
            (mergePassList le (mergeK M B) (rBlks * B) xs) := by
          have h := mergePassList_sortedRuns htrans htotal (by omega : 1 ≤ mergeK M B)
            (Nat.mul_pos hrPos hB) hsorted
          simpa [Nat.mul_assoc] using h
        obtain ⟨ys, cfg₂, hrest, hys_perm, hys_pw, hys_ds, hys_out⟩ :=
          ih (mergeK M B * rBlks) hkr_F (by omega) altBuf curBuf hdisj.symm
            (mergePassList le (mergeK M B) (rBlks * B) xs) hxs₁_perm hxs₁_sorted cfg₁ hwf₁ hds₁
        have ht_step : mergePassCountAux (mergeK M B) Q (f + 1) rBlks =
            1 + mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks) := by
          conv_lhs => unfold mergePassCountAux
          simp only [hQ_le, ↓reduceIte]
        have hfull := EMProg.run_loop_step hwf hbody hrest
        have hio : 2 * Q + mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks) * (2 * Q) =
            mergePassCountAux (mergeK M B) Q (f + 1) rBlks * (2 * Q) := by
          rw [ht_step]; ring
        rw [hio] at hfull
        have hbuf_eq :
            (if mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks) % 2 = 0 then altBuf
              else curBuf) =
            (if mergePassCountAux (mergeK M B) Q (f + 1) rBlks % 2 = 0 then curBuf
              else altBuf) := by
          rw [ht_step]
          by_cases he : mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks) % 2 = 0
          · simp [he, show (1 + mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks)) % 2 ≠ 0
              by omega]
          · simp [he, show (1 + mergePassCountAux (mergeK M B) Q f (mergeK M B * rBlks)) % 2 = 0
              by omega]
        refine ⟨ys, cfg₂, hfull, hys_perm, hys_pw, by rwa [← hbuf_eq], fun a ha1 ha2 => ?_⟩
        rw [hys_out a ha2 ha1, hout₁ a (by rwa [hQ_xs])]

/-- **Aggarwal–Vitter External Merge Sort Operational Theorem (`emSort_run`)**:
For any total preorder `le` on `EMElem W`, block size `1 ≤ B`, memory `6 ≤ M / B`, and input
`xs` with `xs.length < W` stored at `inBase`, with `inBase`, `scratchBase`, and `outBase`
pairwise disjoint by at least `numBlocks B xs.length` blocks, `emSort le` produces a sorted
permutation `ys` of `xs` at `outBase` in at most `6 * sortIO M B xs.length` I/Os while leaving all
blocks outside `[outBase, outBase + numBlocks B xs.length)` and
`[scratchBase, scratchBase + numBlocks B xs.length)` unchanged. -/
theorem emSort_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    (le : EMElem W → EMElem W → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {inBase scratchBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj_io : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    (hdisj_is : scratchBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ scratchBase.val)
    (hdisj_so : outBase.val + numBlocks B xs.length ≤ scratchBase.val ∨
      scratchBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    ∃ ys cfg' ios,
      (emSort (W := W) (M := M) (B := B) le).Run
        (inBase,
          ⟨numBlocks B xs.length, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          scratchBase, outBase)
        cfg () cfg' ios ∧
      ios ≤ 6 * sortIO M B xs.length ∧
      ys.Perm xs ∧
      ys.Pairwise (fun a b => le a b = true) ∧
      DiskSlice cfg'.disk B outBase.val ys ∧
      (∀ a, (a < outBase.val ∨ outBase.val + numBlocks B xs.length ≤ a) →
          (a < scratchBase.val ∨ scratchBase.val + numBlocks B xs.length ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set Q := numBlocks B xs.length
  set t := mergePassCount (mergeK M B) (M / B) Q
  have hF1 : 1 ≤ M / B := by omega
  have hnb_le : Q ≤ xs.length := numBlocks_le_self hB
  have hQW : Q < W := by omega
  have hinitRunW : min Q (M / B) < W := by have : min Q (M / B) ≤ Q := min_le_left _ _; omega
  have hfnInit : finOfNat W (min Q (M / B)) = ⟨min Q (M / B), hinitRunW⟩ := by
    ext; exact finOfNat_val hinitRunW
  have hio_bound : 2 * Q + t * (2 * Q) ≤ 6 * sortIO M B xs.length := by
    have ht_le : t ≤ 3 * Nat.log (M / B) (max 1 Q) := mergePassCount_le_three_log hF6
    have hQ_le_scan : Q ≤ scanIO B xs.length := numBlocks_le_scanIO B xs.length
    have h1 : 2 * Q + t * (2 * Q) = (1 + t) * (2 * Q) := by ring
    have h2 : 1 + t ≤ 3 * (Nat.log (M / B) (scanIO B xs.length) + 1) := by
      have : max 1 Q = scanIO B xs.length := rfl
      rw [this] at ht_le
      omega
    have h3 : (1 + t) * (2 * Q) ≤
        (3 * (Nat.log (M / B) (scanIO B xs.length) + 1)) * (2 * scanIO B xs.length) :=
      Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 hQ_le_scan)
    have h4 : (3 * (Nat.log (M / B) (scanIO B xs.length) + 1)) * (2 * scanIO B xs.length) =
        6 * sortIO M B xs.length := by
      rw [sortIO_eq_mul_log]; ring
    omega
  have hruns_perm : (makeRunsList le ((M / B) * B) xs).Perm xs :=
    makeRunsList_perm le ((M / B) * B) xs
  have hruns_sorted : SortedRuns le ((M / B) * B) (makeRunsList le ((M / B) * B) xs) :=
    makeRunsList_sortedRuns htrans htotal (Nat.mul_pos hF1 hB) xs
  by_cases heven : t % 2 = 0
  · obtain ⟨cfg₁, hmk, hds₁, hout₁⟩ :=
      emMakeRuns_run hB hF1 le hxsW hdisj_io hwf hslice
    have hwf₁ : cfg₁.WellFormed B := hmk.wellFormed hwf
    obtain ⟨ys, cfg₂, hpp, hys_perm, hys_pw, hys_ds, hys_out⟩ :=
      emSort_pingpong_run hB hF6 le htrans htotal hxsW Q (M / B) le_rfl (by omega) outBase
        scratchBase hdisj_so.symm (makeRunsList le ((M / B) * B) xs) hruns_perm hruns_sorted
        cfg₁ hwf₁ hds₁
    have heven' : mergePassCountAux (mergeK M B) (numBlocks B xs.length) Q (M / B) % 2 = 0 := heven
    have hds_out : DiskSlice cfg₂.disk B outBase.val ys := by
      simpa only [heven', ↓reduceIte] using hys_ds
    have hrun : (emSort (W := W) (M := M) (B := B) le).Run
        (inBase, ⟨Q, hQW⟩, scratchBase, outBase) cfg () cfg₂ (2 * Q + t * (2 * Q)) := by
      dsimp only [emSort]
      rw [← Nat.zero_add (2 * Q + t * (2 * Q))]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [show mergePassCount (mergeK M B) (M / B) Q % 2 = 0 from heven, ↓reduceIte,
        hfnInit]
      refine EMProg.run_comp hwf (EMProg.run_first _ hmk) ?_
      rw [← Nat.zero_add (t * (2 * Q))]
      exact EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) hpp
    refine ⟨ys, cfg₂, 2 * Q + t * (2 * Q), hrun, hio_bound, hys_perm, hys_pw, hds_out,
      fun a ha1 ha2 => ?_⟩
    rw [hys_out a ha1 ha2, hout₁ a ha1]
  · obtain ⟨cfg₁, hmk, hds₁, hout₁⟩ :=
      emMakeRuns_run hB hF1 le hxsW hdisj_is hwf hslice
    have hwf₁ : cfg₁.WellFormed B := hmk.wellFormed hwf
    obtain ⟨ys, cfg₂, hpp, hys_perm, hys_pw, hys_ds, hys_out⟩ :=
      emSort_pingpong_run hB hF6 le htrans htotal hxsW Q (M / B) le_rfl (by omega) scratchBase
        outBase hdisj_so (makeRunsList le ((M / B) * B) xs) hruns_perm hruns_sorted
        cfg₁ hwf₁ hds₁
    have hodd' : ¬ mergePassCountAux (mergeK M B) (numBlocks B xs.length) Q (M / B) % 2 = 0 := heven
    have hds_out : DiskSlice cfg₂.disk B outBase.val ys := by
      simpa only [hodd', ↓reduceIte] using hys_ds
    have hrun : (emSort (W := W) (M := M) (B := B) le).Run
        (inBase, ⟨Q, hQW⟩, scratchBase, outBase) cfg () cfg₂ (2 * Q + t * (2 * Q)) := by
      dsimp only [emSort]
      rw [← Nat.zero_add (2 * Q + t * (2 * Q))]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [show ¬ (mergePassCount (mergeK M B) (M / B) Q % 2 = 0) from heven, ↓reduceIte,
        hfnInit]
      refine EMProg.run_comp hwf (EMProg.run_first _ hmk) ?_
      rw [← Nat.zero_add (t * (2 * Q))]
      exact EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) hpp
    refine ⟨ys, cfg₂, 2 * Q + t * (2 * Q), hrun, hio_bound, hys_perm, hys_pw, hds_out,
      fun a ha1 ha2 => ?_⟩
    rw [hys_out a ha2 ha1, hout₁ a ha2]

end Papers.arxiv_2210_13057
