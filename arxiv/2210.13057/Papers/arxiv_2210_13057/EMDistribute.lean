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

public import Papers.arxiv_2210_13057.EMCompact

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# External-Memory `k`-Way Bucket Distribution (`emDistributeK`)

This module defines `emDistributeK`, which distributes a `DiskSlice` into `c + 1 ≤ monoK M B + 1`
bucket streams on disk (buckets `0 .. c - 1` for `[lo, hi)` of width `step` and overflow bucket `c`
for `≥ hi`), appending packed `B`-element blocks plus at most 1 final tail block per bucket to
existing per-bucket block cursors `bBlksInit` in `≤ 2 * numBlocks B xs.length + c + 1` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-- Bucket index in `{0, ..., c}` for element `e`: routes keys `≥ hi` to overflow bucket `c`, and
keys `< hi` to `min c ((e.f0 - lo) / step)`. -/
@[expose]
def bucketOf {W : ℕ} (lo hi step c : ℕ) (e : EMElem W) : ℕ :=
  if hi ≤ e.f0.val then c else min c ((e.f0.val - lo) / step)

theorem bucketOf_le {W : ℕ} (lo hi step c : ℕ) (e : EMElem W) :
    bucketOf lo hi step c e ≤ c := by
  unfold bucketOf; split_ifs
  · exact le_rfl
  · exact Nat.min_le_left _ _

theorem bucketOf_eq_ite {W : ℕ} (lo hi step c : ℕ) (e : EMElem W) :
    bucketOf lo hi step c e =
      if hi ≤ e.f0.val then c else min c ((e.f0.val - lo) / step) := rfl

theorem bucketOf_of_ge {W : ℕ} {lo hi step c : ℕ} {e : EMElem W} (h : hi ≤ e.f0.val) :
    bucketOf lo hi step c e = c := by
  unfold bucketOf; simp [h]

theorem bucketOf_of_lt {W : ℕ} {lo hi step c : ℕ} {e : EMElem W} (h : e.f0.val < hi) :
    bucketOf lo hi step c e = min c ((e.f0.val - lo) / step) := by
  unfold bucketOf; simp [not_le.mpr h]

/-- Starting disk block address for bucket `b` (`0 ≤ b < c` uses `outBase0 + b * slotSz`,
while `b = c` uses `outOverflowBase`). -/
@[expose]
def bucketAddr (outBase0 slotSz outOverflowBase c b : ℕ) : ℕ :=
  if b < c then outBase0 + b * slotSz else outOverflowBase

theorem bucketAddr_eq_ite (outBase0 slotSz outOverflowBase c b : ℕ) :
    bucketAddr outBase0 slotSz outOverflowBase c b =
      if b < c then outBase0 + b * slotSz else outOverflowBase := rfl

theorem bucketAddr_of_lt {outBase0 slotSz outOverflowBase c b : ℕ} (h : b < c) :
    bucketAddr outBase0 slotSz outOverflowBase c b = outBase0 + b * slotSz := by
  unfold bucketAddr; simp [h]

theorem bucketAddr_of_ge {outBase0 slotSz outOverflowBase c b : ℕ} (h : c ≤ b) :
    bucketAddr outBase0 slotSz outOverflowBase c b = outOverflowBase := by
  unfold bucketAddr; simp [not_lt.mpr h]

/-- Input type for `emDistributeK`:
`((inBase, inBlks, lo, hi, step, c), (outBase0, slotSz, outOverflowBase), bBlksInit)`. -/
abbrev DistIn (W k : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) ×
    (Fin W × Fin W × Fin W) × (Fin (k + 1) → Fin W)

private abbrev DistCtrl (W k : ℕ) :=
  Fin 6 × DistIn W k × Fin W × Fin (k + 1) × Fin (k + 1)

/-- First-order EM program distributing `inBlks` blocks at `inBase` into `c + 1 ≤ monoK M B + 1`
disk buckets (appending full `B`-element blocks plus at most 1 final tail block per bucket to the
cursors `bBlksInit`), returning the updated per-bucket block counts `bBlksFinal`. -/
def emDistributeK {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (DistIn W (monoK M B)) (Fin (monoK M B + 1) → Fin W) where
  Ctrl := DistCtrl W (monoK M B)
  init := fun inp => (0, inp, ⟨0, NeZero.pos W⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  step st frames :=
    let k := monoK M B
    let hfk : k + 2 ≤ M / B := monoK_add_two_le hF8
    let (ph, inp, idx, fullB, flushJ) := st
    let ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks) := inp
    let slot0 : Fin (M / B) := ⟨0, by omega⟩
    match ph.val with
    | 0 =>
        let frames' : Fin (M / B) → List (EMElem W) := fun s =>
          if 1 ≤ s.val ∧ s.val ≤ k + 1 then [] else frames s
        .internal (1, inp, ⟨0, NeZero.pos W⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) frames'
    | 1 =>
        if idx.val < inBlks.val then
          .read (inBase.val + idx.val) slot0 (2, inp, idx, fullB, flushJ)
        else
          .internal (3, inp, idx, fullB, ⟨0, by omega⟩) frames
    | 2 =>
        match frames slot0 with
        | [] =>
            .internal (1, inp, finOfNat W (idx.val + 1), fullB, flushJ) frames
        | e :: rest =>
            let bVal := min k (bucketOf lo.val hi.val stepSz.val c.val e)
            let bFin : Fin (k + 1) := ⟨bVal, by omega⟩
            let slotB : Fin (M / B) := ⟨1 + bVal, by omega⟩
            let nb := frames slotB ++ [e]
            if nb.length < B then
              let frames' := updateAt (updateAt frames slot0 rest) slotB nb
              .internal (2, inp, idx, fullB, flushJ) frames'
            else
              let frames' := updateAt (updateAt frames slot0 rest) slotB (nb.take B)
              .internal (4, inp, idx, bFin, flushJ) frames'
    | 3 =>
        if c.val < flushJ.val then
          .halt bBlks
        else
          let slotJ : Fin (M / B) := ⟨1 + flushJ.val, by omega⟩
          if (frames slotJ).isEmpty then
            if h : flushJ.val + 1 ≤ k then
              .internal (3, inp, idx, fullB, ⟨flushJ.val + 1, by omega⟩) frames
            else .halt bBlks
          else
            let addr := bucketAddr outBase0.val slotSz.val outOver.val c.val flushJ.val +
              (bBlks flushJ).val
            let bBlks' := updateAt bBlks flushJ (finOfNat W ((bBlks flushJ).val + 1))
            let inp' := ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks')
            if h : flushJ.val + 1 ≤ k then
              .write addr slotJ (3, inp', idx, fullB, ⟨flushJ.val + 1, by omega⟩)
            else
              .write addr slotJ (5, inp', idx, fullB, flushJ)
    | 4 =>
        let slotB : Fin (M / B) := ⟨1 + fullB.val, by omega⟩
        let addr := bucketAddr outBase0.val slotSz.val outOver.val c.val fullB.val +
          (bBlks fullB).val
        let bBlks' := updateAt bBlks fullB (finOfNat W ((bBlks fullB).val + 1))
        let inp' := ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks')
        .write addr slotB (5, inp', idx, fullB, flushJ)
    | _ =>
        if idx.val < inBlks.val then
          let slotB : Fin (M / B) := ⟨1 + fullB.val, by omega⟩
          .internal (2, inp, idx, fullB, flushJ) (updateAt frames slotB [])
        else
          .halt bBlks

private theorem bucketAddr_slot_disjoint {outBase0 slotSz outOver overSz c b₁ b₂ a₁ a₂ : ℕ}
    (hb₁ : b₁ ≤ c) (hb₂ : b₂ ≤ c) (hne : b₁ ≠ b₂)
    (ha₁ : a₁ < if b₁ < c then slotSz else overSz)
    (ha₂ : a₂ < if b₂ < c then slotSz else overSz)
    (hdisj_ov : outOver + overSz ≤ outBase0 ∨ outBase0 + c * slotSz ≤ outOver) :
    bucketAddr outBase0 slotSz outOver c b₁ + a₁ ≠
      bucketAddr outBase0 slotSz outOver c b₂ + a₂ := by
  unfold bucketAddr
  by_cases h1 : b₁ < c
  · by_cases h2 : b₂ < c
    · simp only [h1, h2, ↓reduceIte] at ha₁ ha₂ ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (b₁ + 1) * slotSz ≤ b₂ * slotSz := Nat.mul_le_mul_right slotSz (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (b₂ + 1) * slotSz ≤ b₁ * slotSz := Nat.mul_le_mul_right slotSz (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    · simp only [h1, h2, ↓reduceIte] at ha₁ ha₂ ⊢
      have : (b₁ + 1) * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rcases hdisj_ov with h | h <;> omega
  · have h2 : b₂ < c := by omega
    simp only [h1, h2, ↓reduceIte] at ha₁ ha₂ ⊢
    have : (b₂ + 1) * slotSz ≤ c * slotSz := Nat.mul_le_mul_right slotSz (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rcases hdisj_ov with h | h <;> omega

private theorem list_sum_div_le (B : ℕ) (hB : 1 ≤ B) (ls : List ℕ) :
    (ls.map (· / B)).sum ≤ ls.sum / B := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hadd : a / B + tl.sum / B ≤ (a + tl.sum) / B := by
        have h1 := Nat.div_add_mod a B
        have h2 := Nat.div_add_mod tl.sum B
        have hm : B * (a / B + tl.sum / B) ≤ a + tl.sum := by rw [Nat.mul_add]; omega
        exact (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hm)
      omega

private theorem sum_filter_bucketOf_length {W : ℕ} (lo hi step c : ℕ) (xs : List (EMElem W)) :
    ((List.range (c + 1)).map fun b =>
      (xs.filter (fun e => decide (bucketOf lo hi step c e = b))).length).sum = xs.length := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      exact List.sum_eq_zero (fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl)
  | cons e xt ih =>
      have hb_le : bucketOf lo hi step c e ≤ c := bucketOf_le lo hi step c e
      have hsplit : ∀ b : ℕ,
          ((e :: xt).filter (fun x => decide (bucketOf lo hi step c x = b))).length =
            (if bucketOf lo hi step c e = b then 1 else 0) +
              (xt.filter (fun x => decide (bucketOf lo hi step c x = b))).length := fun b => by
        simp only [List.filter_cons]
        by_cases h : bucketOf lo hi step c e = b
        · simp [h, Nat.add_comm]
        · simp [h]
      have hmap : ((List.range (c + 1)).map fun b =>
            ((e :: xt).filter (fun x => decide (bucketOf lo hi step c x = b))).length) =
          (List.range (c + 1)).map fun b =>
            (if bucketOf lo hi step c e = b then 1 else 0) +
              (xt.filter (fun x => decide (bucketOf lo hi step c x = b))).length :=
        List.map_congr_left fun b _ => hsplit b
      have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := fun l f g => by
        induction l with
        | nil => simp
        | cons a tl ihl => simp [ihl]; omega
      have hind : ((List.range (c + 1)).map fun b =>
          if bucketOf lo hi step c e = b then 1 else 0).sum = 1 := by
        have hgen : ∀ n m : ℕ, m < n →
            ((List.range n).map fun b => if m = b then 1 else 0).sum = 1 := by
          intro n; induction n with
          | zero => intro m hm; omega
          | succ n' ihn =>
              intro m hm
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton]
              by_cases heq : m = n'
              · subst heq
                have hz : ((List.range m).map fun b => if m = b then 1 else 0).sum = 0 :=
                  List.sum_eq_zero fun x hx => by
                    simp only [List.mem_map, List.mem_range] at hx
                    obtain ⟨b, hb, rfl⟩ := hx; simp [show m ≠ b by omega]
                simp [hz]
              · simp [heq, ihn m (by omega)]
        exact hgen (c + 1) (bucketOf lo hi step c e) (by omega)
      rw [hmap, hsum_add, hind, ih, List.length_cons, Nat.add_comm]

private theorem sum_numBlocks_bucketOf_le {W : ℕ} {B : ℕ} (hB : 1 ≤ B)
    (lo hi step c : ℕ) (xs : List (EMElem W)) :
    ((List.range (c + 1)).map fun b =>
      numBlocks B (xs.filter (fun e => decide (bucketOf lo hi step c e = b))).length).sum ≤
      numBlocks B xs.length + (c + 1) := by
  let ls := (List.range (c + 1)).map fun b =>
    (xs.filter (fun e => decide (bucketOf lo hi step c e = b))).length
  have hle1 : ((List.range (c + 1)).map fun b =>
        numBlocks B (xs.filter (fun e => decide (bucketOf lo hi step c e = b))).length).sum ≤
      (ls.map (fun t => t / B + 1)).sum := by
    have h1 : ls.map (fun t => t / B + 1) = (List.range (c + 1)).map fun b =>
        (xs.filter (fun e => decide (bucketOf lo hi step c e = b))).length / B + 1 := by
      simp [ls]
    rw [h1]
    have hmono : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
        (l.map f).sum ≤ (l.map g).sum := fun l f g h => by
      induction l with
      | nil => simp
      | cons a tl ihl =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a (by simp)) (ihl fun x hx => h x (by simp [hx]))
    exact hmono _ _ _ fun b _ => numBlocks_le_add_one hB
  have hsum_add : (ls.map (fun t => t / B + 1)).sum = (ls.map (· / B)).sum + ls.length := by
    induction ls with
    | nil => simp
    | cons a tl ih => simp [ih]; omega
  have hdiv : (ls.map (· / B)).sum ≤ ls.sum / B := list_sum_div_le B hB ls
  have hls_sum : ls.sum = xs.length := sum_filter_bucketOf_length lo hi step c xs
  rw [hls_sum] at hdiv
  have hls_len : ls.length = c + 1 := by simp [ls]
  have hdiv_nb := div_le_numBlocks (B := B) (N := xs.length) hB
  omega

private theorem emDistributeK_flush {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (inBase inBlks lo hi stepSz c outBase0 slotSz outOver : Fin W) (overSz : ℕ)
    (hc : c.val ≤ monoK M B)
    (hdisj_ov : outOver.val + overSz ≤ outBase0.val ∨
      outBase0.val + c.val * slotSz.val ≤ outOver.val)
    (bBlks0 : Fin (monoK M B + 1) → Fin W)
    (emitted : Fin (monoK M B + 1) → List (EMElem W))
    (hslot_fit : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
      (bBlks0 b).val + numBlocks B (emitted b).length ≤
        (if b.val < c.val then slotSz.val else overSz) ∧
      (bBlks0 b).val + numBlocks B (emitted b).length < W)
    (fullB : Fin (monoK M B + 1)) :
    ∀ (r j : ℕ) (hrj : j + r = c.val + 1)
      (bBlks : Fin (monoK M B + 1) → Fin W) (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      (∀ b : Fin (monoK M B + 1), b.val < j →
        (bBlks b).val = (bBlks0 b).val + numBlocks B (emitted b).length) →
      (∀ b : Fin (monoK M B + 1), j ≤ b.val → b.val ≤ c.val →
        (bBlks b).val = (bBlks0 b).val + (emitted b).length / B) →
      (∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks b = bBlks0 b) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        cfg.frames ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
          (emitted b).drop (((emitted b).length / B) * B)) →
      (∀ b : Fin (monoK M B + 1), b.val < j →
        DiskSlice cfg.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
          (bBlks0 b).val) (emitted b)) →
      (∀ b : Fin (monoK M B + 1), j ≤ b.val → b.val ≤ c.val →
        ∀ t < (emitted b).length / B,
          cfg.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val + t) = ((emitted b).drop (t * B)).take B) →
      let bBlksF : Fin (monoK M B + 1) → Fin W := fun b =>
        if hb : b.val ≤ c.val then
          ⟨(bBlks0 b).val + numBlocks B (emitted b).length, (hslot_fit b hb).2⟩
        else bBlks0 b
      let remIO := ((List.range r).map fun t =>
        let bVal := j + t
        if hb : bVal ≤ c.val then
          numBlocks B (emitted ⟨bVal, by omega⟩).length - (emitted ⟨bVal, by omega⟩).length / B
        else 0).sum
      ∃ cfg',
        EMExecFrom (emDistributeK (W := W) (M := M) (B := B) hF8)
          ((if hj : j ≤ monoK M B then
              (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, ⟨j, by omega⟩)
            else
              (5, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, ⟨monoK M B, by omega⟩)), cfg)
          (bBlksF, cfg') remIO ∧
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          DiskSlice cfg'.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val) (emitted b)) ∧
        (∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
          bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
            numBlocks B (emitted b).length ≤ a) → cfg'.disk a = cfg.disk a) := by
  intro r
  induction r with
  | zero =>
      intro j hrj bBlks cfg hwf hlt_b _ hgt_b _ hds_lt _
      have hj_eq : j = c.val + 1 := by omega
      have hb_eq : bBlks = fun b =>
          if hb : b.val ≤ c.val then
            ⟨(bBlks0 b).val + numBlocks B (emitted b).length, (hslot_fit b hb).2⟩
          else bBlks0 b := by
        funext b
        by_cases hb : b.val ≤ c.val
        · simp only [hb, ↓reduceDIte]; exact Fin.ext (hlt_b b (by omega))
        · simp only [hb, ↓reduceDIte]; exact hgt_b b (by omega)
      refine ⟨cfg, ?_, fun b hb => hds_lt b (by omega), fun _ _ => rfl⟩
      by_cases hj : j ≤ monoK M B
      · simp only [hj, ↓reduceDIte, List.range_zero, List.map_nil, List.sum_nil]
        have hhalt : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              inBlks, fullB, ⟨j, by omega⟩) cfg.frames = .halt bBlks := by
          simp [emDistributeK, show c.val < j by omega]
        rw [← hb_eq]; exact EMExecFrom.halt hhalt
      · simp only [hj, ↓reduceDIte, List.range_zero, List.map_nil, List.sum_nil]
        have hhalt : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (5, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              inBlks, fullB, ⟨monoK M B, by omega⟩) cfg.frames = .halt bBlks := by
          simp [emDistributeK]
        rw [← hb_eq]; exact EMExecFrom.halt hhalt
  | succ r' ih =>
      intro j hrj bBlks cfg hwf hlt_b hge_b hgt_b hfr hds_lt hfull_ge
      have hj_le_c : j ≤ c.val := by omega
      have hj_le_k : j ≤ monoK M B := by omega
      let jF : Fin (monoK M B + 1) := ⟨j, by omega⟩
      have hjF_val : jF.val = j := rfl
      let slotJ : Fin (M / B) := ⟨1 + j, by have := monoK_add_two_le hF8; omega⟩
      have hfrJ : cfg.frames slotJ = (emitted jF).drop (((emitted jF).length / B) * B) :=
        hfr jF hj_le_c
      have hlenJ : (cfg.frames slotJ).length = (emitted jF).length % B := by
        rw [hfrJ, List.length_drop]
        have hd := Nat.div_add_mod (emitted jF).length B
        have hc_m := Nat.mul_comm B ((emitted jF).length / B); omega
      have hsum_split :
          ((List.range (r' + 1)).map fun t =>
            let bVal := j + t
            if hb : bVal ≤ c.val then
              numBlocks B (emitted ⟨bVal, by omega⟩).length - (emitted ⟨bVal, by omega⟩).length / B
            else 0).sum =
          (numBlocks B (emitted jF).length - (emitted jF).length / B) +
          ((List.range r').map fun t =>
            let bVal := (j + 1) + t
            if hb : bVal ≤ c.val then
              numBlocks B (emitted ⟨bVal, by omega⟩).length - (emitted ⟨bVal, by omega⟩).length / B
            else 0).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [Nat.add_zero, hj_le_c, ↓reduceDIte]
        congr 1; congr 1
        apply List.map_congr_left
        intro t _; simp only [Function.comp_apply, show j + (t + 1) = j + 1 + t by omega]
      by_cases hmod : (emitted jF).length % B = 0
      · have hnbJ : numBlocks B (emitted jF).length = (emitted jF).length / B :=
          numBlocks_of_mod_zero hB hmod
        have hemp : (cfg.frames slotJ).isEmpty = true := by
          rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hlenJ, hmod]
        have hlt_b' : ∀ b : Fin (monoK M B + 1), b.val < j + 1 →
            (bBlks b).val = (bBlks0 b).val + numBlocks B (emitted b).length := by
          intro b hb
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | heq
          · exact hlt_b b hlt
          · have hbe : b = jF := Fin.ext heq; subst hbe
            rw [hge_b jF le_rfl hj_le_c, hnbJ]
        have hds_lt' : ∀ b : Fin (monoK M B + 1), b.val < j + 1 →
            DiskSlice cfg.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
              (bBlks0 b).val) (emitted b) := by
          intro b hb
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | heq
          · exact hds_lt b hlt
          · have hbe : b = jF := Fin.ext heq; subst hbe
            intro t ht; rw [hnbJ] at ht; exact hfull_ge jF le_rfl hj_le_c t ht
        obtain ⟨cfg', hrest, hds', hout'⟩ := ih (j + 1) (by omega) bBlks cfg hwf hlt_b'
          (fun b h1 h2 => hge_b b (by omega) h2) hgt_b hfr hds_lt'
          (fun b h1 h2 => hfull_ge b (by omega) h2)
        have hio_eq : (numBlocks B (emitted jF).length - (emitted jF).length / B) = 0 := by omega
        dsimp only
        rw [hsum_split, hio_eq, Nat.zero_add]
        simp only [hj_le_k, ↓reduceDIte]
        by_cases hj1 : j + 1 ≤ monoK M B
        · have hint : (emDistributeK (W := W) (M := M) (B := B) hF8).step
              (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, jF) cfg.frames =
              .internal
                (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                  inBlks, fullB, ⟨j + 1, by omega⟩) cfg.frames := by
            dsimp only [emDistributeK]
            simp only [show (3 : Fin 6).val = 3 from rfl]
            simp only [hjF_val, show ¬ (c.val < j) by omega, ↓reduceIte,
              show (cfg.frames ⟨1 + j, by have := monoK_add_two_le hF8; omega⟩).isEmpty = true from
                hemp,
              hj1, ↓reduceDIte]
          simp only [hj1, ↓reduceDIte] at hrest
          exact ⟨cfg', EMExecFrom.of_internal hint hwf.1 hrest, hds', hout'⟩
        · have hr0 : r' = 0 := by omega
          subst hr0
          have hb_eq : bBlks = fun b =>
              if hb : b.val ≤ c.val then
                ⟨(bBlks0 b).val + numBlocks B (emitted b).length, (hslot_fit b hb).2⟩
              else bBlks0 b := by
            funext b
            by_cases hb : b.val ≤ c.val
            · simp only [hb, ↓reduceDIte]; exact Fin.ext (hlt_b' b (by omega))
            · simp only [hb, ↓reduceDIte]; exact hgt_b b (by omega)
          have hhalt : (emDistributeK (W := W) (M := M) (B := B) hF8).step
              (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, jF) cfg.frames = .halt bBlks := by
            dsimp only [emDistributeK]
            simp only [show (3 : Fin 6).val = 3 from rfl]
            simp only [hjF_val, show ¬ (c.val < j) by omega, ↓reduceIte,
              show (cfg.frames ⟨1 + j, by have := monoK_add_two_le hF8; omega⟩).isEmpty = true from
                hemp,
              hj1, ↓reduceDIte]
          refine ⟨cfg, ?_, fun b hb => hds_lt' b (by omega), fun _ _ => rfl⟩
          simp only [List.range_zero, List.map_nil, List.sum_nil]
          rw [← hb_eq]; exact EMExecFrom.halt hhalt
      · have hpos : 0 < (emitted jF).length % B := Nat.pos_of_ne_zero hmod
        have hnbJ : numBlocks B (emitted jF).length = (emitted jF).length / B + 1 :=
          numBlocks_of_mod_pos hB hpos
        have hne_emp : (cfg.frames slotJ).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]; intro hn; rw [hn] at hlenJ; simp at hlenJ; omega
        let addr := bucketAddr outBase0.val slotSz.val outOver.val c.val j + (bBlks jF).val
        have haddr_eq : addr = bucketAddr outBase0.val slotSz.val outOver.val c.val j +
            (bBlks0 jF).val + (emitted jF).length / B := by
          simp only [addr, hge_b jF le_rfl hj_le_c]; omega
        let bBlks' := updateAt bBlks jF (finOfNat W ((bBlks jF).val + 1))
        let disk' := updateAt cfg.disk addr (cfg.frames slotJ)
        have hwf' : (EMConfig.mk cfg.frames disk').WellFormed B := by
          refine ⟨hwf.1, fun a => ?_⟩
          by_cases ha : a = addr
          · subst ha; simp [disk', hwf.1]
          · simp [disk', ha, hwf.2 a]
        have hfitJ := hslot_fit jF hj_le_c
        rw [hjF_val] at hfitJ
        have hvalJ' : (bBlks' jF).val = (bBlks0 jF).val + numBlocks B (emitted jF).length := by
          simp only [bBlks', updateAt_self, hge_b jF le_rfl hj_le_c]
          rw [finOfNat_val (by omega), hnbJ]; omega
        have hlt_b' : ∀ b : Fin (monoK M B + 1), b.val < j + 1 →
            (bBlks' b).val = (bBlks0 b).val + numBlocks B (emitted b).length := by
          intro b hb
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | heq
          · have hne : b ≠ jF := Fin.ne_of_val_ne (by rw [hjF_val]; omega)
            simp only [bBlks', updateAt_of_ne _ _ hne]; exact hlt_b b hlt
          · have hbe : b = jF := Fin.ext heq; subst hbe; exact hvalJ'
        have hge_b' : ∀ b : Fin (monoK M B + 1), j + 1 ≤ b.val → b.val ≤ c.val →
            (bBlks' b).val = (bBlks0 b).val + (emitted b).length / B := by
          intro b h1 h2
          have hne : b ≠ jF := Fin.ne_of_val_ne (by rw [hjF_val]; omega)
          simp only [bBlks', updateAt_of_ne _ _ hne]; exact hge_b b (by omega) h2
        have hgt_b' : ∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks' b = bBlks0 b := by
          intro b hb
          have hne : b ≠ jF := Fin.ne_of_val_ne (by rw [hjF_val]; omega)
          simp only [bBlks', updateAt_of_ne _ _ hne]; exact hgt_b b hb
        have haddr_ne : ∀ (b : Fin (monoK M B + 1)) (hb : b.val ≤ c.val) (hne : b ≠ jF) (t : ℕ),
            t < numBlocks B (emitted b).length →
            bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val + t ≠
              addr := by
          intro b hb hne t ht
          have hfb := hslot_fit b hb
          rw [haddr_eq, Nat.add_assoc, Nat.add_assoc]
          exact bucketAddr_slot_disjoint hb hj_le_c
            (fun h => hne (Fin.ext (by rw [hjF_val]; exact h)))
            (by omega) (by omega) hdisj_ov
        have hds_lt' : ∀ b : Fin (monoK M B + 1), b.val < j + 1 →
            DiskSlice disk' B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
              (bBlks0 b).val) (emitted b) := by
          intro b hb t ht
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | heq
          · have hne := haddr_ne b (by omega) (Fin.ne_of_val_ne (by rw [hjF_val]; omega)) t ht
            simp only [disk', updateAt_of_ne _ _ hne]; exact hds_lt b hlt t ht
          · have hbe : b = jF := Fin.ext heq; subst hbe
            rw [hjF_val]
            by_cases hteq : t = (emitted jF).length / B
            · subst hteq
              have hEqA : bucketAddr outBase0.val slotSz.val outOver.val c.val j +
                  (bBlks0 jF).val + (emitted jF).length / B = addr := haddr_eq.symm
              simp only [disk', hEqA, updateAt_self, hfrJ]
              rw [List.take_of_length_le
                (by rw [← hfrJ, hlenJ]; exact Nat.le_of_lt (Nat.mod_lt _ hB))]
            · have hneA : bucketAddr outBase0.val slotSz.val outOver.val c.val j +
                  (bBlks0 jF).val + t ≠ addr := by rw [haddr_eq]; omega
              simp only [disk', updateAt_of_ne _ _ hneA]
              have hfg := hfull_ge jF le_rfl hj_le_c t (by omega)
              rwa [hjF_val] at hfg
        have hfull_ge' : ∀ b : Fin (monoK M B + 1), j + 1 ≤ b.val → b.val ≤ c.val →
            ∀ t < (emitted b).length / B,
              disk' (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
                (bBlks0 b).val + t) = ((emitted b).drop (t * B)).take B := by
          intro b h1 h2 t ht
          have hdiv_nb := div_le_numBlocks (B := B) (N := (emitted b).length) hB
          have hne := haddr_ne b h2 (Fin.ne_of_val_ne (by rw [hjF_val]; omega)) t (by omega)
          simp only [disk', updateAt_of_ne _ _ hne]; exact hfull_ge b (by omega) h2 t ht
        obtain ⟨cfg', hrest, hds', hout'⟩ := ih (j + 1) (by omega) bBlks' ⟨cfg.frames, disk'⟩ hwf'
          hlt_b' hge_b' hgt_b' hfr hds_lt' hfull_ge'
        have hio1 : numBlocks B (emitted jF).length - (emitted jF).length / B = 1 := by omega
        dsimp only
        rw [hsum_split, hio1]
        simp only [hj_le_k, ↓reduceDIte]
        have hout_all : ∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
            bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
              numBlocks B (emitted b).length ≤ a) → cfg'.disk a = cfg.disk a := by
          intro a ha
          rw [hout' a ha]
          have hne_a : a ≠ addr := by
            have h := ha jF hj_le_c; rw [hjF_val] at h; rw [haddr_eq]
            rcases h with h | h
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
            · exact Nat.ne_of_gt (by omega)
          simp [disk', hne_a]
        by_cases hj1 : j + 1 ≤ monoK M B
        · have hwr : (emDistributeK (W := W) (M := M) (B := B) hF8).step
              (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, jF) cfg.frames =
              .write addr slotJ
                (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks'),
                  inBlks, fullB, ⟨j + 1, by omega⟩) := by
            dsimp only [emDistributeK]
            simp only [show (3 : Fin 6).val = 3 from rfl]
            simp only [hjF_val, show ¬ (c.val < j) by omega, ↓reduceIte,
              show (cfg.frames ⟨1 + j, by have := monoK_add_two_le hF8; omega⟩).isEmpty = false from
                hne_emp,
              Bool.false_eq_true, hj1, ↓reduceDIte]
            rfl
          simp only [hj1, ↓reduceDIte] at hrest
          exact ⟨cfg', EMExecFrom.of_write hwr hrest, hds', hout_all⟩
        · have hjeq_k : j = monoK M B := by omega
          have hjF_eq : jF = ⟨monoK M B, by omega⟩ := Fin.ext hjeq_k
          have hwr : (emDistributeK (W := W) (M := M) (B := B) hF8).step
              (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                inBlks, fullB, jF) cfg.frames =
              .write addr slotJ
                (5, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks'),
                  inBlks, fullB, ⟨monoK M B, by omega⟩) := by
            dsimp only [emDistributeK]
            simp only [show (3 : Fin 6).val = 3 from rfl]
            simp only [hjF_val, show ¬ (c.val < j) by omega, ↓reduceIte,
              show (cfg.frames ⟨1 + j, by have := monoK_add_two_le hF8; omega⟩).isEmpty = false from
                hne_emp,
              Bool.false_eq_true, hj1, ↓reduceDIte]
            congr 1; congr 1
            simp only [Prod.mk.injEq, true_and]; exact ⟨rfl, hjF_eq⟩
          simp only [hj1, ↓reduceDIte] at hrest
          exact ⟨cfg', EMExecFrom.of_write hwr hrest, hds', hout_all⟩

private theorem emDistributeK_processBlock {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (inBase inBlks lo hi stepSz c outBase0 slotSz outOver : Fin W) (overSz : ℕ)
    (hc : c.val ≤ monoK M B)
    (hdisj_ov : outOver.val + overSz ≤ outBase0.val ∨
      outBase0.val + c.val * slotSz.val ≤ outOver.val)
    (bBlks0 : Fin (monoK M B + 1) → Fin W)
    (idx : Fin W) (hidx_lt : idx.val < inBlks.val) (hidx_W : idx.val + 1 < W)
    (outF : Fin (monoK M B + 1) → Fin W) (restIO : ℕ)
    (Post : EMConfig W (M / B) → Prop) (rem : List (EMElem W)) :
    ∀ (emitted : Fin (monoK M B + 1) → List (EMElem W))
      (bBlks : Fin (monoK M B + 1) → Fin W)
      (fullB flushJ : Fin (monoK M B + 1)) (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      cfg.frames ⟨0, by have := monoK_add_two_le hF8; omega⟩ = rem →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        let totB := emitted b ++
          rem.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
        (bBlks0 b).val + numBlocks B totB.length ≤
          (if b.val < c.val then slotSz.val else overSz) ∧
        (bBlks0 b).val + numBlocks B totB.length < W) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        (bBlks b).val = (bBlks0 b).val + (emitted b).length / B) →
      (∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks b = bBlks0 b) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        cfg.frames ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
          (emitted b).drop (((emitted b).length / B) * B)) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        ∀ t < (emitted b).length / B,
          cfg.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val + t) = ((emitted b).drop (t * B)).take B) →
      (∀ (bBlks' : Fin (monoK M B + 1) → Fin W) (fullB' : Fin (monoK M B + 1))
          (cfg' : EMConfig W (M / B)),
        cfg'.WellFormed B →
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          (bBlks' b).val = (bBlks0 b).val +
            (emitted b ++ rem.filter
              (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))).length / B) →
        (∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks' b = bBlks0 b) →
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          let eb := emitted b ++ rem.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
          cfg'.frames ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
            eb.drop ((eb.length / B) * B)) →
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          let eb := emitted b ++ rem.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
          ∀ t < eb.length / B,
            cfg'.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
              (bBlks0 b).val + t) = (eb.drop (t * B)).take B) →
        (∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          let eb := emitted b ++ rem.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
          a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
          bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
            eb.length / B ≤ a) → cfg'.disk a = cfg.disk a) →
        ∃ cfgEnd,
          EMExecFrom (emDistributeK (W := W) (M := M) (B := B) hF8)
            ((1, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks'),
              ⟨idx.val + 1, hidx_W⟩, fullB', flushJ), cfg')
            (outF, cfgEnd) restIO ∧ Post cfgEnd) →
      let ioBlk := ((List.range (c.val + 1)).map fun bVal =>
        if hb : bVal ≤ c.val then
          (emitted ⟨bVal, by omega⟩ ++ rem.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B -
          (emitted ⟨bVal, by omega⟩).length / B
        else 0).sum
      ∃ cfgEnd,
        EMExecFrom (emDistributeK (W := W) (M := M) (B := B) hF8)
          ((2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
            idx, fullB, flushJ), cfg)
          (outF, cfgEnd) (ioBlk + restIO) ∧ Post cfgEnd := by
  induction rem with
  | nil =>
      intro emitted bBlks fullB flushJ cfg hwf hf0 _ hblk hgt hfr hfull hk
      have hio0 : ((List.range (c.val + 1)).map fun bVal =>
          if hb : bVal ≤ c.val then
            (emitted ⟨bVal, by omega⟩ ++ []).length / B - (emitted ⟨bVal, by omega⟩).length / B
          else 0).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨bVal, _, rfl⟩ := hx; split_ifs <;> simp
      have hfn : finOfNat W (idx.val + 1) = ⟨idx.val + 1, hidx_W⟩ := by
        ext; exact finOfNat_val hidx_W
      have hint : (emDistributeK (W := W) (M := M) (B := B) hF8).step
          (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
            idx, fullB, flushJ) cfg.frames =
          .internal
            (1, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              ⟨idx.val + 1, hidx_W⟩, fullB, flushJ) cfg.frames := by
        dsimp only [emDistributeK]
        simp only [show (2 : Fin 6).val = 2 from rfl]
        rw [hf0, hfn]
      obtain ⟨cfgEnd, hexec, hpost⟩ := hk bBlks fullB cfg hwf
        (fun b hb => by simp only [List.filter_nil, List.append_nil]; exact hblk b hb)
        hgt
        (fun b hb => by simp only [List.filter_nil, List.append_nil]; exact hfr b hb)
        (fun b hb => by simp only [List.filter_nil, List.append_nil]; exact hfull b hb)
        (fun _ _ => rfl)
      dsimp only
      simp only [List.filter_nil, hio0, Nat.zero_add]
      exact ⟨cfgEnd, EMExecFrom.of_internal hint hwf.1 hexec, hpost⟩
  | cons e rest ih =>
      intro emitted bBlks fullB flushJ cfg hwf hf0 hfit hblk hgt hfr hfull hk
      let bVal := bucketOf lo.val hi.val stepSz.val c.val e
      have hbVal_le_c : bVal ≤ c.val := bucketOf_le lo.val hi.val stepSz.val c.val e
      have hbVal_le_k : bVal ≤ monoK M B := le_trans hbVal_le_c hc
      have hmin_eq : min (monoK M B) bVal = bVal := min_eq_right hbVal_le_k
      let bFin : Fin (monoK M B + 1) := ⟨bVal, by omega⟩
      have hbFin_val : bFin.val = bVal := rfl
      let slot0 : Fin (M / B) := ⟨0, by have := monoK_add_two_le hF8; omega⟩
      let slotB : Fin (M / B) := ⟨1 + bVal, by have := monoK_add_two_le hF8; omega⟩
      have hs0B : slot0 ≠ slotB := Fin.ne_of_val_ne (by dsimp [slot0, slotB]; omega)
      let emitted₁ : Fin (monoK M B + 1) → List (EMElem W) :=
        updateAt emitted bFin (emitted bFin ++ [e])
      have hem_eq : ∀ b : Fin (monoK M B + 1),
          emitted₁ b ++
            rest.filter (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = b.val)) =
          emitted b ++
            (e :: rest).filter
              (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = b.val)) := by
        intro b
        by_cases hb : b = bFin
        · subst hb
          simp only [emitted₁, updateAt_self, List.filter_cons, hbFin_val,
            show decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal) = true from
              decide_eq_true rfl,
            ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        · have hne : bVal ≠ b.val := fun h => hb (Fin.ext (by rw [hbFin_val]; exact h.symm))
          simp only [emitted₁, updateAt_of_ne _ _ hb, List.filter_cons,
            show decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val) = false from
              decide_eq_false hne,
            Bool.false_eq_true, ↓reduceIte]
      have hfit₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          let totB := emitted₁ b ++
            rest.filter (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = b.val))
          (bBlks0 b).val + numBlocks B totB.length ≤
            (if b.val < c.val then slotSz.val else overSz) ∧
          (bBlks0 b).val + numBlocks B totB.length < W := fun b hb => by
        dsimp only; rw [hem_eq b]; exact hfit b hb
      have hfrB : cfg.frames slotB = (emitted bFin).drop (((emitted bFin).length / B) * B) :=
        hfr bFin hbVal_le_c
      have hfrB_len : (cfg.frames slotB).length = (emitted bFin).length % B := by
        rw [hfrB, List.length_drop]
        have hd := Nat.div_add_mod (emitted bFin).length B
        have hm := Nat.mul_comm B ((emitted bFin).length / B); omega
      have hfrB_lt : (cfg.frames slotB).length < B := by rw [hfrB_len]; exact Nat.mod_lt _ hB
      let nb := cfg.frames slotB ++ [e]
      have hnb_len : nb.length = (emitted bFin).length % B + 1 := by simp [nb, hfrB_len]
      have hdrop_em₁ : (emitted₁ bFin).drop (((emitted bFin).length / B) * B) = nb := by
        simp only [emitted₁, updateAt_self, nb, hfrB]
        exact List.drop_append_of_le_length (Nat.div_mul_le_self _ B)
      have hsum_diff : ∀ (Δ : ℕ),
          (emitted₁ bFin).length / B = (emitted bFin).length / B + Δ →
          ((List.range (c.val + 1)).map fun k =>
            if hb : k ≤ c.val then
              (emitted ⟨k, by omega⟩ ++ (e :: rest).filter
                (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = k))).length / B -
              (emitted ⟨k, by omega⟩).length / B
            else 0).sum =
          Δ + ((List.range (c.val + 1)).map fun k =>
            if hb : k ≤ c.val then
              (emitted₁ ⟨k, by omega⟩ ++ rest.filter
                (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = k))).length / B -
              (emitted₁ ⟨k, by omega⟩).length / B
            else 0).sum := by
        intro Δ hΔ
        have hgen : ∀ (n : ℕ) (hn : n ≤ c.val + 1),
            ((List.range n).map fun k =>
              if hb : k ≤ c.val then
                (emitted ⟨k, by omega⟩ ++ (e :: rest).filter
                  (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = k))).length / B -
                (emitted ⟨k, by omega⟩).length / B
              else 0).sum =
            (if bVal < n then Δ else 0) + ((List.range n).map fun k =>
              if hb : k ≤ c.val then
                (emitted₁ ⟨k, by omega⟩ ++ rest.filter
                  (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = k))).length / B -
                (emitted₁ ⟨k, by omega⟩).length / B
              else 0).sum := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n' ihn =>
              intro hn
              simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton]
              rw [ihn (by omega)]
              have hn_le : n' ≤ c.val := by omega
              simp only [hn_le, ↓reduceDIte]
              have heq_n := hem_eq ⟨n', by omega⟩
              rw [← heq_n]
              by_cases hbn : bVal = n'
              · have hbf : (⟨n', by omega⟩ : Fin (monoK M B + 1)) = bFin := Fin.ext hbn.symm
                have hle_div : (emitted₁ bFin).length / B ≤
                    (emitted₁ bFin ++ rest.filter (fun x =>
                      decide (bucketOf lo.val hi.val stepSz.val c.val x = n'))).length / B :=
                  Nat.div_le_div_right (by simp)
                simp only [hbf, show bVal < n' + 1 by omega, show ¬ (bVal < n') by omega,
                  ↓reduceIte]
                omega
              · have hne_f : (⟨n', by omega⟩ : Fin (monoK M B + 1)) ≠ bFin :=
                  Fin.ne_of_val_ne (by rw [hbFin_val]; exact Ne.symm hbn)
                have hem_id : emitted₁ ⟨n', by omega⟩ = emitted ⟨n', by omega⟩ := by
                  simp [emitted₁, hne_f]
                simp only [hem_id, show (bVal < n' + 1) ↔ (bVal < n') by omega]
                omega
        simpa only [show bVal < c.val + 1 by omega, ↓reduceIte] using hgen (c.val + 1) le_rfl
      by_cases hltB : nb.length < B
      · have hdiv_eq : (emitted₁ bFin).length / B = (emitted bFin).length / B := by
          have hlen1 : (emitted₁ bFin).length =
              B * ((emitted bFin).length / B) + nb.length := by
            have hd := Nat.div_add_mod (emitted bFin).length B
            simp only [emitted₁, updateAt_self, List.length_append, List.length_singleton, hnb_len]
            omega
          rw [hlen1, Nat.mul_add_div hB, Nat.div_eq_of_lt hltB, Nat.add_zero]
        let frames₁ := updateAt (updateAt cfg.frames slot0 rest) slotB nb
        have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
          refine ⟨fun s => ?_, hwf.2⟩
          by_cases hsB : s = slotB
          · subst hsB; simp only [frames₁, updateAt_self]; omega
          · by_cases hs0 : s = slot0
            · subst hs0; simp only [frames₁, updateAt_of_ne _ _ hsB, updateAt_self]
              have := hwf.1 slot0; rw [hf0, List.length_cons] at this; omega
            · simp [frames₁, hsB, hs0, hwf.1 s]
        have hblk₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            (bBlks b).val = (bBlks0 b).val + (emitted₁ b).length / B := by
          intro b hb
          by_cases hbe : b = bFin
          · subst hbe; rw [hdiv_eq]; exact hblk bFin hb
          · simp only [emitted₁, updateAt_of_ne _ _ hbe]; exact hblk b hb
        have hfr₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            frames₁ ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
              (emitted₁ b).drop (((emitted₁ b).length / B) * B) := by
          intro b hb
          by_cases hbe : b = bFin
          · subst hbe; rw [hdiv_eq, hdrop_em₁]; simp [frames₁, slotB, bFin]
          · have hsne : (⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ :
                Fin (M / B)) ≠ slotB :=
              Fin.ne_of_val_ne (by
                dsimp only [slotB]; intro h; exact hbe (Fin.ext (by rw [hbFin_val]; omega)))
            have hsne0 : (⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ :
                Fin (M / B)) ≠ slot0 :=
              Fin.ne_of_val_ne (by dsimp only [slot0]; omega)
            simp only [frames₁, updateAt_of_ne _ _ hsne, updateAt_of_ne _ _ hsne0,
              emitted₁, updateAt_of_ne _ _ hbe]
            exact hfr b hb
        have hfull₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            ∀ t < (emitted₁ b).length / B,
              cfg.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
                (bBlks0 b).val + t) = ((emitted₁ b).drop (t * B)).take B := by
          intro b hb t ht
          by_cases hbe : b = bFin
          · subst hbe; rw [hdiv_eq] at ht
            rw [hfull bFin hb t ht]
            have hle : t * B + B ≤ (emitted bFin).length := by
              have := Nat.div_mul_le_self (emitted bFin).length B; nlinarith
            simp only [emitted₁, updateAt_self]
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
          · simp only [emitted₁, updateAt_of_ne _ _ hbe]; exact hfull b hb t (by
              simp only [emitted₁, updateAt_of_ne _ _ hbe] at ht; exact ht)
        have hf0₁ : frames₁ slot0 = rest := by simp [frames₁, hs0B]
        obtain ⟨cfgEnd, hexec, hpost⟩ :=
          ih emitted₁ bBlks fullB flushJ ⟨frames₁, cfg.disk⟩ hwf₁ hf0₁ hfit₁ hblk₁ hgt hfr₁ hfull₁
            (fun bBlks' fullB' cfg' hwf' h1 h2 h3 h4 h5 =>
              hk bBlks' fullB' cfg' hwf'
                (fun b hb => by rw [← hem_eq b]; exact h1 b hb) h2
                (fun b hb => by dsimp only; rw [← hem_eq b]; exact h3 b hb)
                (fun b hb => by dsimp only; rw [← hem_eq b]; exact h4 b hb)
                (fun a ha => h5 a fun b hb => by dsimp only; rw [hem_eq b]; exact ha b hb))
        have hint : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              idx, fullB, flushJ) cfg.frames =
            .internal
              (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                idx, fullB, flushJ) frames₁ := by
          dsimp only [emDistributeK]
          simp only [show (2 : Fin 6).val = 2 from rfl]
          rw [hf0]; dsimp only
          have hsb : (⟨1 + min (monoK M B) bVal, by have := monoK_add_two_le hF8; omega⟩ :
              Fin (M / B)) = slotB := Fin.ext (by dsimp only [slotB]; rw [hmin_eq])
          simp only [show bucketOf lo.val hi.val stepSz.val c.val e = bVal from rfl, hsb,
            show (cfg.frames slotB ++ [e]).length < B from hltB, ↓reduceIte, frames₁, nb, slot0]
        dsimp only
        rw [hsum_diff 0 (by omega), Nat.zero_add]
        exact ⟨cfgEnd, EMExecFrom.of_internal hint hwf₁.1 hexec, hpost⟩
      · have hnb_eqB : nb.length = B := by omega
        have hdiv_eq : (emitted₁ bFin).length / B = (emitted bFin).length / B + 1 := by
          have hlen1 : (emitted₁ bFin).length = B * ((emitted bFin).length / B + 1) := by
            have hd := Nat.div_add_mod (emitted bFin).length B
            simp only [emitted₁, updateAt_self, List.length_append, List.length_singleton]
            nlinarith [hnb_len, hnb_eqB]
          rw [hlen1, Nat.mul_div_cancel_left _ hB]
        let frames₁ := updateAt (updateAt cfg.frames slot0 rest) slotB (nb.take B)
        have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
          refine ⟨fun s => ?_, hwf.2⟩
          by_cases hsB : s = slotB
          · subst hsB; simp only [frames₁, updateAt_self]; exact List.length_take_le B nb
          · by_cases hs0 : s = slot0
            · subst hs0; simp only [frames₁, updateAt_of_ne _ _ hsB, updateAt_self]
              have := hwf.1 slot0; rw [hf0, List.length_cons] at this; omega
            · simp [frames₁, hsB, hs0, hwf.1 s]
        let addr := bucketAddr outBase0.val slotSz.val outOver.val c.val bVal + (bBlks bFin).val
        have haddr_eq : addr = bucketAddr outBase0.val slotSz.val outOver.val c.val bVal +
            (bBlks0 bFin).val + (emitted bFin).length / B := by
          simp only [addr, hblk bFin hbVal_le_c]; omega
        let bBlks₁ := updateAt bBlks bFin (finOfNat W ((bBlks bFin).val + 1))
        let disk₁ := updateAt cfg.disk addr (frames₁ slotB)
        let frames₂ := updateAt frames₁ slotB []
        have hwf₂ : (EMConfig.mk frames₂ disk₁).WellFormed B := by
          refine ⟨fun s => ?_, fun a => ?_⟩
          · by_cases hsB : s = slotB
            · subst hsB; simp [frames₂]
            · simp [frames₂, hsB, hwf₁.1 s]
          · by_cases ha : a = addr
            · subst ha; simp [disk₁, hwf₁.1]
            · simp [disk₁, ha, hwf.2 a]
        have hfitB := hfit₁ bFin hbVal_le_c
        rw [hbFin_val] at hfitB
        have hdivB_le_nb : (emitted₁ bFin).length / B ≤
            numBlocks B (emitted₁ bFin ++ rest.filter
              (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = bVal))).length := by
          have h1 : (emitted₁ bFin).length / B ≤ (emitted₁ bFin ++ rest.filter
              (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = bVal))).length / B :=
            Nat.div_le_div_right (by simp)
          exact h1.trans (div_le_numBlocks hB)
        have hblk₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            (bBlks₁ b).val = (bBlks0 b).val + (emitted₁ b).length / B := by
          intro b hb
          by_cases hbe : b = bFin
          · subst hbe
            simp only [bBlks₁, updateAt_self, hblk bFin hb]
            rw [finOfNat_val (by omega), hdiv_eq]; omega
          · simp only [bBlks₁, emitted₁, updateAt_of_ne _ _ hbe]
            exact hblk b hb
        have hgt₁ : ∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks₁ b = bBlks0 b := by
          intro b hb
          have hne : b ≠ bFin := Fin.ne_of_val_ne (by rw [hbFin_val]; omega)
          simp only [bBlks₁, updateAt_of_ne _ _ hne]; exact hgt b hb
        have hfr₂ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            frames₂ ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
              (emitted₁ b).drop (((emitted₁ b).length / B) * B) := by
          intro b hb
          by_cases hbe : b = bFin
          · subst hbe
            have hdrop_nil : (emitted₁ bFin).drop (((emitted₁ bFin).length / B) * B) = [] := by
              rw [List.drop_eq_nil_iff, hdiv_eq]
              have hd := Nat.div_add_mod (emitted bFin).length B
              simp only [emitted₁, updateAt_self, List.length_append, List.length_singleton]
              nlinarith [hnb_len, hnb_eqB]
            rw [hdrop_nil]; simp [frames₂, slotB, bFin]
          · have hsne : (⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ :
                Fin (M / B)) ≠ slotB :=
              Fin.ne_of_val_ne (by
                dsimp only [slotB]; intro h; exact hbe (Fin.ext (by rw [hbFin_val]; omega)))
            have hsne0 : (⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ :
                Fin (M / B)) ≠ slot0 :=
              Fin.ne_of_val_ne (by dsimp only [slot0]; omega)
            simp only [frames₂, frames₁, updateAt_of_ne _ _ hsne, updateAt_of_ne _ _ hsne0,
              emitted₁, updateAt_of_ne _ _ hbe]
            exact hfr b hb
        have hfull₂ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
            ∀ t < (emitted₁ b).length / B,
              disk₁ (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
                (bBlks0 b).val + t) = ((emitted₁ b).drop (t * B)).take B := by
          intro b hb t ht
          by_cases hbe : b = bFin
          · subst hbe
            rw [hbFin_val]
            by_cases hteq : t = (emitted bFin).length / B
            · subst hteq
              have heqA : bucketAddr outBase0.val slotSz.val outOver.val c.val bVal +
                  (bBlks0 bFin).val + (emitted bFin).length / B = addr := haddr_eq.symm
              simp only [disk₁, heqA, updateAt_self, frames₁, hdrop_em₁]
            · have hlt : t < (emitted bFin).length / B := by omega
              have hneA : bucketAddr outBase0.val slotSz.val outOver.val c.val bVal +
                  (bBlks0 bFin).val + t ≠ addr := by rw [haddr_eq]; omega
              simp only [disk₁, updateAt_of_ne _ _ hneA]
              have hfb := hfull bFin hb t hlt
              rw [hbFin_val] at hfb
              rw [hfb]
              have hle : t * B + B ≤ (emitted bFin).length := by
                have := Nat.div_mul_le_self (emitted bFin).length B; nlinarith
              simp only [emitted₁, updateAt_self]
              rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
          · have hfb := hfit₁ b hb
            have hle_b : (emitted₁ b).length / B ≤
                numBlocks B (emitted₁ b ++ rest.filter
                  (fun x => decide (bucketOf lo.val hi.val stepSz.val c.val x = b.val))).length :=
              (Nat.div_le_div_right (by simp)).trans (div_le_numBlocks hB)
            have hneA : bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
                (bBlks0 b).val + t ≠ addr := by
              rw [haddr_eq, Nat.add_assoc, Nat.add_assoc]
              exact bucketAddr_slot_disjoint hb hbVal_le_c
                (fun h => hbe (Fin.ext (by rw [hbFin_val]; exact h)))
                (by omega) (by omega) hdisj_ov
            simp only [disk₁, updateAt_of_ne _ _ hneA, emitted₁, updateAt_of_ne _ _ hbe]
            exact hfull b hb t (by simp only [emitted₁, updateAt_of_ne _ _ hbe] at ht; exact ht)
        have hf0₂ : frames₂ slot0 = rest := by simp [frames₂, frames₁, hs0B]
        obtain ⟨cfgEnd, hexec, hpost⟩ :=
          ih emitted₁ bBlks₁ bFin flushJ ⟨frames₂, disk₁⟩ hwf₂ hf0₂ hfit₁ hblk₁ hgt₁ hfr₂ hfull₂
            (fun bBlks' fullB' cfg' hwf' h1 h2 h3 h4 h5 => by
              refine hk bBlks' fullB' cfg' hwf'
                (fun b hb => by rw [← hem_eq b]; exact h1 b hb) h2
                (fun b hb => by dsimp only; rw [← hem_eq b]; exact h3 b hb)
                (fun b hb => by dsimp only; rw [← hem_eq b]; exact h4 b hb)
                (fun a ha => ?_)
              rw [h5 a fun b hb => by dsimp only; rw [hem_eq b]; exact ha b hb]
              have hne_a : a ≠ addr := by
                have hB_a := ha bFin hbVal_le_c
                dsimp only at hB_a; rw [hbFin_val] at hB_a
                have hdiv_le : (emitted₁ bFin).length / B ≤
                    (emitted bFin ++ (e :: rest).filter
                      (fun x =>
                        decide (bucketOf lo.val hi.val stepSz.val c.val x = bVal))).length / B := by
                  have h := hem_eq bFin; rw [hbFin_val] at h
                  rw [← h]; exact Nat.div_le_div_right (by simp)
                rw [haddr_eq]
                rcases hB_a with h | h
                · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
                · exact Nat.ne_of_gt (by omega)
              simp [disk₁, hne_a])
        have hint1 : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              idx, fullB, flushJ) cfg.frames =
            .internal
              (4, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
                idx, bFin, flushJ) frames₁ := by
          dsimp only [emDistributeK]
          simp only [show (2 : Fin 6).val = 2 from rfl]
          rw [hf0]; dsimp only
          have hbf_eq : (⟨min (monoK M B) bVal, by omega⟩ : Fin (monoK M B + 1)) = bFin :=
            Fin.ext (by dsimp only [bFin]; exact hmin_eq)
          have hsb : (⟨1 + min (monoK M B) bVal, by have := monoK_add_two_le hF8; omega⟩ :
              Fin (M / B)) = slotB := Fin.ext (by dsimp only [slotB]; rw [hmin_eq])
          simp only [show bucketOf lo.val hi.val stepSz.val c.val e = bVal from rfl, hsb, hbf_eq,
            show ¬ ((cfg.frames slotB ++ [e]).length < B) from hltB, ↓reduceIte, frames₁, nb, slot0]
        have hwr : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (4, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              idx, bFin, flushJ) frames₁ =
            .write addr slotB
              (5, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks₁),
                idx, bFin, flushJ) := by
          dsimp only [emDistributeK]; rfl
        have hint2 : (emDistributeK (W := W) (M := M) (B := B) hF8).step
            (5, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks₁),
              idx, bFin, flushJ) frames₁ =
            .internal
              (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks₁),
                idx, bFin, flushJ) frames₂ := by
          dsimp only [emDistributeK]
          simp only [show (5 : Fin 6).val = 5 from rfl]
          simp only [hidx_lt, ↓reduceIte, frames₂, slotB, hbFin_val]
        dsimp only
        rw [hsum_diff 1 hdiv_eq, Nat.add_assoc]
        exact ⟨cfgEnd, EMExecFrom.of_internal hint1 hwf₁.1
          (EMExecFrom.of_write hwr (EMExecFrom.of_internal hint2 hwf₂.1 hexec)), hpost⟩

private theorem emDistributeK_readLoop {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    (inBase lo hi stepSz c outBase0 slotSz outOver : Fin W) (overSz : ℕ)
    (hc : c.val ≤ monoK M B)
    (xs : List (EMElem W)) (hxsW : xs.length < W)
    (hdisj_ov : outOver.val + overSz ≤ outBase0.val ∨
      outBase0.val + c.val * slotSz.val ≤ outOver.val)
    (hdisj_in : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
      bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
          (if b.val < c.val then slotSz.val else overSz) ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤
        bucketAddr outBase0.val slotSz.val outOver.val c.val b.val)
    (bBlks0 : Fin (monoK M B + 1) → Fin W)
    (hslot_fit : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
      let totB := xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
      (bBlks0 b).val + numBlocks B totB.length ≤
        (if b.val < c.val then slotSz.val else overSz) ∧
      (bBlks0 b).val + numBlocks B totB.length < W) :
    let Q := numBlocks B xs.length
    have hQW : Q < W := by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega
    let inBlks : Fin W := ⟨Q, hQW⟩
    let allB : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
      xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
    let bBlksF : Fin (monoK M B + 1) → Fin W := fun b =>
      if hb : b.val ≤ c.val then
        ⟨(bBlks0 b).val + numBlocks B (allB b).length, (hslot_fit b hb).2⟩
      else bBlks0 b
    ∀ (r idx : ℕ) (hri : idx + r = Q)
      (bBlks : Fin (monoK M B + 1) → Fin W) (fullB flushJ : Fin (monoK M B + 1))
      (cfg : EMConfig W (M / B)),
      cfg.WellFormed B →
      DiskSlice cfg.disk B inBase.val xs →
      let emitted : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
        (xs.take (idx * B)).filter
          (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        (bBlks b).val = (bBlks0 b).val + (emitted b).length / B) →
      (∀ b : Fin (monoK M B + 1), c.val < b.val → bBlks b = bBlks0 b) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        cfg.frames ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
          (emitted b).drop (((emitted b).length / B) * B)) →
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        ∀ t < (emitted b).length / B,
          cfg.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val + t) = ((emitted b).drop (t * B)).take B) →
      let remIO := r + ((List.range (c.val + 1)).map fun bVal =>
        if hb : bVal ≤ c.val then
          numBlocks B (allB ⟨bVal, by omega⟩).length - (emitted ⟨bVal, by omega⟩).length / B
        else 0).sum
      ∃ cfg',
        EMExecFrom (emDistributeK (W := W) (M := M) (B := B) hF8)
          ((1, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
            ⟨idx, by omega⟩, fullB, flushJ), cfg)
          (bBlksF, cfg') remIO ∧
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          DiskSlice cfg'.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val) (allB b)) ∧
        (∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
          bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
            numBlocks B (allB b).length ≤ a) → cfg'.disk a = cfg.disk a) := by
  dsimp only
  let Q := numBlocks B xs.length
  have hQW : Q < W := by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega
  let inBlks : Fin W := ⟨Q, hQW⟩
  let allB : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
    xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
  intro r
  induction r with
  | zero =>
      intro idx hri bBlks fullB flushJ cfg hwf _ hblk hgt hfr hfull
      have hidx : idx = Q := by omega
      subst hidx
      have htake_all : xs.take (Q * B) = xs :=
        List.take_of_length_le (le_numBlocks_mul hB)
      have hblk' : ∀ b : Fin (monoK M B + 1), 0 ≤ b.val → b.val ≤ c.val →
          (bBlks b).val = (bBlks0 b).val + (allB b).length / B := fun b _ hb => by
        simpa only [htake_all, allB] using hblk b hb
      have hfr' : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          cfg.frames ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
            (allB b).drop (((allB b).length / B) * B) := fun b hb => by
        simpa only [htake_all, allB] using hfr b hb
      have hfull' : ∀ b : Fin (monoK M B + 1), 0 ≤ b.val → b.val ≤ c.val →
          ∀ t < (allB b).length / B,
            cfg.disk (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
              (bBlks0 b).val + t) = ((allB b).drop (t * B)).take B := fun b _ hb => by
        simpa only [htake_all, allB] using hfull b hb
      obtain ⟨cfg', hfl, hds', hout'⟩ := emDistributeK_flush hB hF8 inBase inBlks lo hi stepSz c
        outBase0 slotSz outOver overSz hc hdisj_ov bBlks0 allB hslot_fit fullB
        (c.val + 1) 0 (by omega) bBlks cfg hwf (fun _ h => by omega) hblk' hgt hfr'
        (fun _ h => by omega) hfull'
      simp only [Nat.zero_le, ↓reduceDIte, Nat.zero_add] at hfl
      have hint : (emDistributeK (W := W) (M := M) (B := B) hF8).step
          (1, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
            inBlks, fullB, flushJ) cfg.frames =
          .internal
            (3, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              inBlks, fullB, ⟨0, by omega⟩) cfg.frames := by
        dsimp only [emDistributeK]
        simp only [show (1 : Fin 6).val = 1 from rfl]
        simp
      refine ⟨cfg', ?_, hds', hout'⟩
      have hrem_eq : 0 + ((List.range (c.val + 1)).map fun bVal =>
          if hb : bVal ≤ c.val then
            numBlocks B (allB ⟨bVal, by omega⟩).length -
              ((xs.take (Q * B)).filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B
          else 0).sum =
          ((List.range (c.val + 1)).map fun t =>
            if hb : t ≤ c.val then
              numBlocks B (allB ⟨t, by omega⟩).length - (allB ⟨t, by omega⟩).length / B
            else 0).sum := by
        simp only [Nat.zero_add, htake_all, allB]
      rw [hrem_eq]
      exact EMExecFrom.of_internal hint hwf.1 hfl
  | succ r' ih =>
      intro idx hri bBlks fullB flushJ cfg hwf hslice hblk hgt hfr hfull
      have hidx_lt : idx < Q := by omega
      let slot0 : Fin (M / B) := ⟨0, by have := monoK_add_two_le hF8; omega⟩
      let blk := (xs.drop (idx * B)).take B
      have hdisk_idx : cfg.disk (inBase.val + idx) = blk := hslice idx hidx_lt
      let frames₁ := updateAt cfg.frames slot0 blk
      have hwf₁ : (EMConfig.mk frames₁ cfg.disk).WellFormed B := by
        refine ⟨fun s => ?_, hwf.2⟩
        by_cases hs : s = slot0
        · subst hs; simp only [frames₁, updateAt_self, blk]; exact List.length_take_le B _
        · simp [frames₁, hs, hwf.1 s]
      have htake_succ : xs.take ((idx + 1) * B) = xs.take (idx * B) ++ blk := by
        rw [show (idx + 1) * B = idx * B + B by ring, List.take_add]
      let emitted : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
        (xs.take (idx * B)).filter
          (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
      let emitted₁ : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
        (xs.take ((idx + 1) * B)).filter
          (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
      have hem₁_eq : ∀ b : Fin (monoK M B + 1),
          emitted₁ b = emitted b ++ blk.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val)) := fun b => by
        simp only [emitted₁, emitted, htake_succ, List.filter_append]
      have hfit_blk : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          let totB := emitted b ++ blk.filter
            (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
          (bBlks0 b).val + numBlocks B totB.length ≤
            (if b.val < c.val then slotSz.val else overSz) ∧
          (bBlks0 b).val + numBlocks B totB.length < W := fun b hb => by
        dsimp only; rw [← hem₁_eq b]
        have hlen_le : (emitted₁ b).length ≤ (allB b).length := by
          have hsp := (List.take_append_drop ((idx + 1) * B) xs).symm
          have hf : allB b = emitted₁ b ++ (xs.drop ((idx + 1) * B)).filter
              (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val)) := by
            simp only [allB, emitted₁]; conv_lhs => rw [hsp]; rw [List.filter_append]
          rw [hf, List.length_append]; omega
        have hnb := numBlocks_mono (B := B) hlen_le
        have hsf := hslot_fit b hb
        dsimp only at hsf
        change (bBlks0 b).val + numBlocks B (allB b).length ≤
            (if b.val < c.val then slotSz.val else overSz) ∧
          (bBlks0 b).val + numBlocks B (allB b).length < W at hsf
        omega
      have hfr₁ : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          frames₁ ⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ =
            (emitted b).drop (((emitted b).length / B) * B) := fun b hb => by
        have hne : (⟨1 + b.val, by have := monoK_add_two_le hF8; omega⟩ : Fin (M / B)) ≠ slot0 :=
          Fin.ne_of_val_ne (by dsimp [slot0]; omega)
        simp only [frames₁, updateAt_of_ne _ _ hne]; exact hfr b hb
      let bBlksF : Fin (monoK M B + 1) → Fin W := fun b =>
        if hb : b.val ≤ c.val then
          ⟨(bBlks0 b).val + numBlocks B (allB b).length, (hslot_fit b hb).2⟩
        else bBlks0 b
      let restIO := r' + ((List.range (c.val + 1)).map fun bVal =>
        if hb : bVal ≤ c.val then
          numBlocks B (allB ⟨bVal, by omega⟩).length - (emitted₁ ⟨bVal, by omega⟩).length / B
        else 0).sum
      let Post : EMConfig W (M / B) → Prop := fun cfg' =>
        (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          DiskSlice cfg'.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
            (bBlks0 b).val) (allB b)) ∧
        (∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
          a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
          bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
            numBlocks B (allB b).length ≤ a) → cfg'.disk a = cfg.disk a)
      obtain ⟨cfgEnd, hproc, hpost⟩ :=
        emDistributeK_processBlock hB hF8 inBase inBlks lo hi stepSz c outBase0 slotSz outOver
          overSz hc hdisj_ov bBlks0 ⟨idx, by omega⟩ hidx_lt (by dsimp only; omega) bBlksF restIO
          Post blk emitted bBlks fullB flushJ ⟨frames₁, cfg.disk⟩ hwf₁ (by simp [frames₁, slot0])
          hfit_blk hblk hgt hfr₁ hfull (fun bBlks' fullB' cfg' hwf' h1 h2 h3 h4 h5 => by
            have hslice' : DiskSlice cfg'.disk B inBase.val xs :=
              hslice.frame_unchanged fun t ht => h5 _ fun b hb => by
                dsimp only
                have hfb := hfit_blk b hb
                have hdiv_le : (emitted b ++ blk.filter
                    (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))).length /
                      B ≤
                    numBlocks B (emitted b ++ blk.filter
                      (fun e => decide
                        (bucketOf lo.val hi.val stepSz.val c.val e = b.val))).length :=
                  div_le_numBlocks hB
                rcases hdisj_in b hb with hd | hd <;> [right; left] <;> omega
            obtain ⟨cfgEnd, hexec, hdsEnd, houtEnd⟩ :=
              ih (idx + 1) (by omega) bBlks' fullB' flushJ cfg' hwf' hslice'
                (fun b hb => by have h := h1 b hb; rwa [← hem₁_eq b] at h) h2
                (fun b hb => by have h := h3 b hb; dsimp only at h; rwa [← hem₁_eq b] at h)
                (fun b hb => by have h := h4 b hb; dsimp only at h; rwa [← hem₁_eq b] at h)
            refine ⟨cfgEnd, hexec, hdsEnd, fun a ha => ?_⟩
            rw [houtEnd a ha, h5 a fun b hb => ?_]
            dsimp only
            have hlen_le : (emitted₁ b).length ≤ (allB b).length := by
              have hsp := (List.take_append_drop ((idx + 1) * B) xs).symm
              have hf : allB b = emitted₁ b ++ (xs.drop ((idx + 1) * B)).filter
                  (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val)) := by
                simp only [allB, emitted₁]; conv_lhs => rw [hsp]; rw [List.filter_append]
              rw [hf, List.length_append]; omega
            have hdiv_nb : (emitted b ++ blk.filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))).length / B ≤
                numBlocks B (allB b).length := by
              rw [← hem₁_eq b]
              exact (Nat.div_le_div_right hlen_le).trans (div_le_numBlocks hB)
            rcases ha b hb with h | h <;> [left; right] <;> omega)
      have hread : (emDistributeK (W := W) (M := M) (B := B) hF8).step
          (1, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
            ⟨idx, by omega⟩, fullB, flushJ) cfg.frames =
          .read (inBase.val + idx) slot0
            (2, ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks),
              ⟨idx, by omega⟩, fullB, flushJ) := by
        dsimp only [emDistributeK]
        simp only [show (1 : Fin 6).val = 1 from rfl]
        simp only [inBlks, hidx_lt, ↓reduceIte, slot0]
      have hio_sum :
          1 + (((List.range (c.val + 1)).map fun bVal =>
            if hb : bVal ≤ c.val then
              (emitted ⟨bVal, by omega⟩ ++ blk.filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B -
              (emitted ⟨bVal, by omega⟩).length / B
            else 0).sum + restIO) =
          r' + 1 + ((List.range (c.val + 1)).map fun bVal =>
            if hb : bVal ≤ c.val then
              numBlocks B (allB ⟨bVal, by omega⟩).length -
                (emitted ⟨bVal, by omega⟩).length / B
            else 0).sum := by
        have hcomb : ∀ (l : List ℕ) (f g h : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x ∧ g x ≤ h x) →
            (l.map fun x => g x - f x).sum + (l.map fun x => h x - g x).sum =
              (l.map fun x => h x - f x).sum := fun l f g h hle => by
          induction l with
          | nil => simp
          | cons a tl ihl =>
              simp only [List.map_cons, List.sum_cons]
              have ha := hle a (by simp)
              have ht := ihl fun x hx => hle x (by simp [hx])
              omega
        have hsum_eq :
            ((List.range (c.val + 1)).map fun bVal =>
              if hb : bVal ≤ c.val then
                (emitted ⟨bVal, by omega⟩ ++ blk.filter
                  (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B -
                (emitted ⟨bVal, by omega⟩).length / B
              else 0).sum +
            ((List.range (c.val + 1)).map fun bVal =>
              if hb : bVal ≤ c.val then
                numBlocks B (allB ⟨bVal, by omega⟩).length -
                  (emitted₁ ⟨bVal, by omega⟩).length / B
              else 0).sum =
            ((List.range (c.val + 1)).map fun bVal =>
              if hb : bVal ≤ c.val then
                numBlocks B (allB ⟨bVal, by omega⟩).length -
                  (emitted ⟨bVal, by omega⟩).length / B
              else 0).sum := by
          have h1 : ((List.range (c.val + 1)).map fun bVal =>
                if hb : bVal ≤ c.val then
                  (emitted ⟨bVal, by omega⟩ ++ blk.filter
                    (fun e => decide
                      (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B -
                  (emitted ⟨bVal, by omega⟩).length / B
                else 0) =
              ((List.range (c.val + 1)).map fun bVal =>
                if hb : bVal ≤ c.val then
                  (emitted₁ ⟨bVal, by omega⟩).length / B - (emitted ⟨bVal, by omega⟩).length / B
                else 0) :=
            List.map_congr_left fun bVal _ => by split_ifs with hb <;> [rw [hem₁_eq]; rfl]
          rw [h1]
          have h2 := hcomb (List.range (c.val + 1))
            (fun bVal => if hb : bVal ≤ c.val then (emitted ⟨bVal, by omega⟩).length / B else 0)
            (fun bVal => if hb : bVal ≤ c.val then (emitted₁ ⟨bVal, by omega⟩).length / B else 0)
            (fun bVal => if hb : bVal ≤ c.val then
              numBlocks B (allB ⟨bVal, by omega⟩).length else 0)
            (fun bVal hb => by
              simp only [List.mem_range] at hb
              have hbc : bVal ≤ c.val := by omega
              simp only [hbc, ↓reduceDIte]
              have hle1 : (emitted ⟨bVal, by omega⟩).length ≤
                  (emitted₁ ⟨bVal, by omega⟩).length := by
                rw [hem₁_eq]; simp
              have hle2 : (emitted₁ ⟨bVal, by omega⟩).length ≤ (allB ⟨bVal, by omega⟩).length := by
                have hsp := (List.take_append_drop ((idx + 1) * B) xs).symm
                have hf : allB ⟨bVal, by omega⟩ = emitted₁ ⟨bVal, by omega⟩ ++
                    (xs.drop ((idx + 1) * B)).filter
                      (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal)) := by
                  simp only [allB, emitted₁]; conv_lhs => rw [hsp]; rw [List.filter_append]
                rw [hf, List.length_append]; omega
              exact ⟨Nat.div_le_div_right hle1,
                (Nat.div_le_div_right hle2).trans (div_le_numBlocks hB)⟩)
          have hm : ∀ (f g : (bVal : ℕ) → bVal ≤ c.val → ℕ),
              ((List.range (c.val + 1)).map fun bVal =>
                (if hb : bVal ≤ c.val then g bVal hb else 0) -
                (if hb : bVal ≤ c.val then f bVal hb else 0)) =
              ((List.range (c.val + 1)).map fun bVal =>
                if hb : bVal ≤ c.val then g bVal hb - f bVal hb else 0) := fun f g =>
            List.map_congr_left fun bVal _ => by split_ifs <;> simp
          simpa only [hm] using h2
        dsimp only [restIO]; omega
      refine ⟨cfgEnd, ?_, hpost.1, hpost.2⟩
      rw [← hio_sum]
      exact EMExecFrom.of_read hread (by simpa [frames₁, hdisk_idx] using hproc)

/-- **Operational `k`-Way Distribution Theorem (`emDistributeK_run`)**: distributes a `DiskSlice`
of `xs` at `inBase` into `c + 1 ≤ monoK M B + 1` disk buckets (buckets `0 .. c - 1` of capacity
`slotSz` and overflow bucket `c` of capacity `overSz`), appending packed slices directly after
`bBlks0` in `≤ 2 * numBlocks B xs.length + (c + 1)` I/Os. -/
theorem emDistributeK_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    {inBase lo hi stepSz c outBase0 slotSz outOver : Fin W} {overSz : ℕ}
    (hc : c.val ≤ monoK M B)
    {xs : List (EMElem W)} (hxsW : xs.length < W)
    (hdisj_ov : outOver.val + overSz ≤ outBase0.val ∨
      outBase0.val + c.val * slotSz.val ≤ outOver.val)
    (hdisj_in : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
      bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
          (if b.val < c.val then slotSz.val else overSz) ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤
        bucketAddr outBase0.val slotSz.val outOver.val c.val b.val)
    (bBlks0 : Fin (monoK M B + 1) → Fin W)
    (hslot_fit : ∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
      let totB := xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
      (bBlks0 b).val + numBlocks B totB.length ≤
        (if b.val < c.val then slotSz.val else overSz) ∧
      (bBlks0 b).val + numBlocks B totB.length < W)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    let allB : Fin (monoK M B + 1) → List (EMElem W) := fun b =>
      xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = b.val))
    let bBlksF : Fin (monoK M B + 1) → Fin W := fun b =>
      if hb : b.val ≤ c.val then
        ⟨(bBlks0 b).val + numBlocks B (allB b).length, (hslot_fit b hb).2⟩
      else bBlks0 b
    let inBlks : Fin W := ⟨numBlocks B xs.length, by
      have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩
    ∃ cfg' io,
      (emDistributeK (W := W) (M := M) (B := B) hF8).Run
        ((inBase, inBlks, lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks0) cfg
        bBlksF cfg' io ∧
      io ≤ 2 * numBlocks B xs.length + (c.val + 1) ∧
      (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        DiskSlice cfg'.disk B (bucketAddr outBase0.val slotSz.val outOver.val c.val b.val +
          (bBlks0 b).val) (allB b)) ∧
      (∀ a, (∀ b : Fin (monoK M B + 1), b.val ≤ c.val →
        a < bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val ∨
        bucketAddr outBase0.val slotSz.val outOver.val c.val b.val + (bBlks0 b).val +
          numBlocks B (allB b).length ≤ a) → cfg'.disk a = cfg.disk a) := by
  dsimp only
  let k := monoK M B
  let frames₀ : Fin (M / B) → List (EMElem W) := fun s =>
    if 1 ≤ s.val ∧ s.val ≤ k + 1 then [] else cfg.frames s
  have hwf₀ : (EMConfig.mk frames₀ cfg.disk).WellFormed B := by
    refine ⟨fun s => ?_, hwf.2⟩
    dsimp only [frames₀]; split_ifs <;> [simp; exact hwf.1 s]
  obtain ⟨cfg', hloop, hds', hout'⟩ :=
    emDistributeK_readLoop hB hF8 inBase lo hi stepSz c outBase0 slotSz outOver overSz hc xs hxsW
      hdisj_ov hdisj_in bBlks0 hslot_fit (numBlocks B xs.length) 0 (by omega)
      bBlks0 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨frames₀, cfg.disk⟩ hwf₀ hslice
      (fun _ _ => by simp) (fun _ _ => rfl)
      (fun b hb => by
        have h1 : 1 ≤ 1 + b.val ∧ 1 + b.val ≤ k + 1 := by omega
        simp [frames₀, h1])
      (fun _ _ t ht => by simp at ht)
  have hnbW : numBlocks B xs.length < W := by
    have := numBlocks_le_self (B := B) (N := xs.length) hB; omega
  have hstep0 : (emDistributeK (W := W) (M := M) (B := B) hF8).step
      ((emDistributeK (W := W) (M := M) (B := B) hF8).init
        ((inBase, ⟨numBlocks B xs.length, hnbW⟩,
          lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks0)) cfg.frames =
      .internal
        (1, ((inBase, ⟨numBlocks B xs.length, hnbW⟩,
          lo, hi, stepSz, c), (outBase0, slotSz, outOver), bBlks0),
          ⟨0, NeZero.pos W⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) frames₀ := by
    simp [emDistributeK, frames₀, k]
  have hio_le :
      numBlocks B xs.length + ((List.range (c.val + 1)).map fun bVal =>
        if hb : bVal ≤ c.val then
          numBlocks B
              (xs.filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length
            - ((xs.take (0 * B)).filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B
        else 0).sum ≤ 2 * numBlocks B xs.length + (c.val + 1) := by
    have hsum_eq :
        ((List.range (c.val + 1)).map fun bVal =>
          if hb : bVal ≤ c.val then
            numBlocks B
                (xs.filter
                  (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length -
              ((xs.take (0 * B)).filter
                (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length / B
          else 0) =
        ((List.range (c.val + 1)).map fun bVal =>
          numBlocks B
            (xs.filter (fun e => decide (bucketOf lo.val hi.val stepSz.val c.val e = bVal))).length)
        :=
      List.map_congr_left fun bVal hb => by
        simp only [List.mem_range] at hb
        simp [show bVal ≤ c.val by omega]
    rw [hsum_eq]
    have hsb := sum_numBlocks_bucketOf_le (W := W) hB lo.val hi.val stepSz.val c.val xs
    omega
  exact ⟨cfg', _, EMExecFrom.of_internal hstep0 hwf₀.1 hloop, hio_le, hds', hout'⟩

end Papers.arxiv_2210_13057
