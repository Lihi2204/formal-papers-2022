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

public import Papers.arxiv_2210_13057.EMDistribute

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specification & Slicing Lemmas for External-Memory Monotone-Path 2-Coloring

This module provides the pure mathematical specification, message-set invariants, RAM leaf
correctness (`monoLeafPure_spec`), block-aligned `DiskSlice` chunking/assembly lemmas, and linear
scratch-space recurrence (`monoScrNeed ≤ 24 * Q`) for `EMMonoColor`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Pure 2-coloring of a monotone in-degree-`≤ 1` functional graph -/

/-- Auxiliary strong recursion computing the canonical 2-coloring of a monotone functional graph
(`false` at sources, toggling along every directed arc `u → w`). -/
@[expose]
def monoColorAux {N : ℕ} (next : Fin N → Option (Fin N)) (v : ℕ) (hv : v < N) : Bool :=
  match (List.range v).find? (fun u =>
      if hu : u < N then decide (next ⟨u, hu⟩ = some ⟨v, hv⟩) else false) with
  | some u =>
      if hu : u < v then !monoColorAux next u (lt_trans hu hv) else false
  | none => false
termination_by v

/-- Canonical 2-coloring of an injective monotone partial map `next : Fin N → Option (Fin N)`. -/
@[expose]
def monoColorOf {N : ℕ} (next : Fin N → Option (Fin N)) (v : Fin N) : Bool :=
  monoColorAux next v.val v.isLt

theorem monoColorOf_of_next {N : ℕ} {next : Fin N → Option (Fin N)}
    (hmono : ∀ u w, next u = some w → u.val < w.val)
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {u w : Fin N} (h : next u = some w) :
    monoColorOf next w = !monoColorOf next u := by
  unfold monoColorOf
  conv_lhs => rw [monoColorAux]
  have hu_lt : u.val < w.val := hmono u w h
  let p : ℕ → Bool := fun x =>
    if hx : x < N then decide (next ⟨x, hx⟩ = some w) else false
  have hfind : (List.range w.val).find? p = some u.val := by
    cases hf : (List.range w.val).find? p with
    | none =>
        have hfalse := List.find?_eq_none.mp hf u.val (List.mem_range.mpr hu_lt)
        simp only [p, u.isLt, ↓reduceDIte, Fin.eta, h, decide_true] at hfalse
        exact absurd trivial hfalse
    | some x =>
        have hpx := List.find?_some hf
        have hxmem := List.mem_of_find?_eq_some hf
        have hxlt : x < w.val := List.mem_range.mp hxmem
        have hxN : x < N := lt_trans hxlt w.isLt
        simp only [p, hxN, ↓reduceDIte, decide_eq_true_eq] at hpx
        have heq : (⟨x, hxN⟩ : Fin N) = u := hindeg ⟨x, hxN⟩ u w hpx h
        exact congrArg some (congrArg Fin.val heq)
  have hfind' : (List.range w.val).find?
      (fun x => if hx : x < N then decide (next ⟨x, hx⟩ = some ⟨w.val, w.isLt⟩) else false) =
      some u.val := hfind
  rw [hfind']
  simp only [hu_lt, ↓reduceDIte]

theorem monoColorOf_of_none {N : ℕ} {next : Fin N → Option (Fin N)}
    {w : Fin N} (h : ∀ u, next u ≠ some w) :
    monoColorOf next w = false := by
  unfold monoColorOf
  rw [monoColorAux]
  have hfind : (List.range w.val).find?
      (fun x => if hx : x < N then decide (next ⟨x, hx⟩ = some ⟨w.val, w.isLt⟩) else false) =
      none := by
    rw [List.find?_eq_none]
    intro x _
    by_cases hx : x < N
    · simp only [hx, ↓reduceDIte, decide_eq_true_eq]
      exact h ⟨x, hx⟩
    · simp [hx]
  rw [hfind]

/-! ### Encodings of arcs, colors, and exact message sets -/

/-- Arc record for vertex `u`: `(u, w, 1, 0)` if `next u = some w`, else `(u, 0, 0, 0)`. -/
@[expose]
def arcElem (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (u : Fin N) : EMElem W :=
  match next u with
  | some w => mkElem W u.val w.val 1 0
  | none => mkElem W u.val 0 0 0

/-- Slice of arc records for vertices `[lo, lo + len)`. -/
@[expose]
def arcSlice (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    List (EMElem W) :=
  (List.range len).map fun t =>
    if h : lo + t < N then arcElem W next ⟨lo + t, h⟩ else zeroElem W

theorem arcSlice_length (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    (arcSlice W next lo len).length = len := by
  simp [arcSlice]

theorem arcElem_eq_match (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (u : Fin N) :
    arcElem W next u = match next u with
      | some w => mkElem W u.val w.val 1 0
      | none => mkElem W u.val 0 0 0 := rfl

theorem arcSlice_eq_map (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    arcSlice W next lo len = (List.range len).map fun t =>
      if h : lo + t < N then arcElem W next ⟨lo + t, h⟩ else zeroElem W := rfl

/-- Color record `(u, monoColorOf next u, 0, 0)` for vertex `u`. -/
@[expose]
def colorElem (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (u : Fin N) : EMElem W :=
  mkElem W u.val (cond (monoColorOf next u) 1 0) 0 0

theorem colorElem_eq_mkElem (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (u : Fin N) :
    colorElem W next u = mkElem W u.val (cond (monoColorOf next u) 1 0) 0 0 := rfl

/-- Slice of color records for vertices `[lo, lo + len)`. -/
@[expose]
def colorSlice (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    List (EMElem W) :=
  (List.range len).map fun t =>
    if h : lo + t < N then colorElem W next ⟨lo + t, h⟩ else zeroElem W

theorem colorSlice_length (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    (colorSlice W next lo len).length = len := by
  simp [colorSlice]

theorem colorSlice_eq_map (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N)) (lo len : ℕ) :
    colorSlice W next lo len = (List.range len).map fun t =>
      if h : lo + t < N then colorElem W next ⟨lo + t, h⟩ else zeroElem W := rfl

/-- Exact duplicate-free message set for all arcs from `[srcLo, srcHi)` to `[dstLo, dstHi)`. -/
@[expose]
def IsExactMsgs (W : ℕ) [NeZero W] {N : ℕ} (next : Fin N → Option (Fin N))
    (srcLo srcHi dstLo dstHi : ℕ) (msgs : List (EMElem W)) : Prop :=
  msgs.Nodup ∧
  ∀ e, e ∈ msgs ↔
    ∃ (u w : Fin N), srcLo ≤ u.val ∧ u.val < srcHi ∧ dstLo ≤ w.val ∧ w.val < dstHi ∧
      next u = some w ∧ e = colorElem W next w

theorem colorElem_f0_val {W N : ℕ} [NeZero W] (hNW : N < W)
    (next : Fin N → Option (Fin N)) (w : Fin N) :
    (colorElem W next w).f0.val = w.val := by
  simp only [colorElem, mkElem_eq_mk]
  exact finOfNat_val (lt_trans w.isLt hNW)

theorem isExactMsgs_nil {W N : ℕ} [NeZero W] (next : Fin N → Option (Fin N))
    {srcLo srcHi dstLo dstHi : ℕ} (h : srcHi ≤ srcLo ∨ dstHi ≤ dstLo) :
    IsExactMsgs W next srcLo srcHi dstLo dstHi [] := by
  refine ⟨List.nodup_nil, fun e => ?_⟩
  simp only [List.not_mem_nil, false_iff]
  rintro ⟨u, w, h1, h2, h3, h4, _, _⟩
  omega

theorem isExactMsgs_length_le_dst {W N : ℕ} [NeZero W] (hNW : N < W)
    {next : Fin N → Option (Fin N)} {srcLo srcHi dstLo dstHi : ℕ} {msgs : List (EMElem W)}
    (hm : IsExactMsgs W next srcLo srcHi dstLo dstHi msgs) :
    msgs.length ≤ dstHi - dstLo := by
  let S : Finset ℕ := (Finset.range (dstHi - dstLo)).image (dstLo + ·)
  have hcardS : S.card ≤ dstHi - dstLo := by
    calc S.card ≤ (Finset.range (dstHi - dstLo)).card := Finset.card_image_le
      _ = dstHi - dstLo := Finset.card_range _
  have hnodup_map : (msgs.map (fun e => e.f0.val)).Nodup := by
    rw [List.nodup_map_iff_inj_on hm.1]
    intro e₁ h1 e₂ h2 hf0
    obtain ⟨_, w₁, _, _, _, _, _, rfl⟩ := (hm.2 e₁).mp h1
    obtain ⟨_, w₂, _, _, _, _, _, rfl⟩ := (hm.2 e₂).mp h2
    rw [colorElem_f0_val hNW, colorElem_f0_val hNW] at hf0
    exact congrArg (colorElem W next) (Fin.ext hf0)
  have hsub : (msgs.map (fun e => e.f0.val)).toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨_, w, _, _, hd1, hd2, _, rfl⟩ := (hm.2 e).mp he
    rw [colorElem_f0_val hNW]
    exact Finset.mem_image.mpr ⟨w.val - dstLo, Finset.mem_range.mpr (by omega), by omega⟩
  have hlen : msgs.length = (msgs.map (fun e => e.f0.val)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  exact hlen ▸ (Finset.card_le_card hsub).trans hcardS

theorem isExactMsgs_length_le_src {W N : ℕ} [NeZero W]
    {next : Fin N → Option (Fin N)}
    {srcLo srcHi dstLo dstHi : ℕ} {msgs : List (EMElem W)}
    (hm : IsExactMsgs W next srcLo srcHi dstLo dstHi msgs) :
    msgs.length ≤ srcHi - srcLo := by
  let S : Finset (Fin N) := Finset.univ.filter fun u => srcLo ≤ u.val ∧ u.val < srcHi
  have hcardS : S.card ≤ srcHi - srcLo := by
    let T : Finset ℕ := (Finset.range (srcHi - srcLo)).image (srcLo + ·)
    have hT : T.card ≤ srcHi - srcLo :=
      Finset.card_image_le.trans (by rw [Finset.card_range])
    have hinj : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun u => u.val) ?_ ?_
      · intro u hu
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr
            ⟨u.val - srcLo, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩)
      · intro u₁ _ u₂ _ h; exact Fin.ext h
    exact hinj.trans hT
  have himg : msgs.toFinset ⊆
      S.image (fun u => match next u with | some w => colorElem W next w | none => zeroElem W) := by
    intro e he
    rw [List.mem_toFinset] at he
    obtain ⟨u, w, hs1, hs2, _, _, hnw, rfl⟩ := (hm.2 e).mp he
    refine Finset.mem_image.mpr ⟨u, ?_, by simp [hnw]⟩
    simp [S, hs1, hs2]
  have h1 : msgs.length = msgs.toFinset.card := (List.toFinset_card_of_nodup hm.1).symm
  exact h1 ▸ (Finset.card_le_card himg).trans (Finset.card_image_le.trans hcardS)

theorem isExactMsgs_append_src {W N : ℕ} [NeZero W] (hNW : N < W)
    {next : Fin N → Option (Fin N)}
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {a b c dstLo dstHi : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {m₁ m₂ : List (EMElem W)}
    (h1 : IsExactMsgs W next a b dstLo dstHi m₁)
    (h2 : IsExactMsgs W next b c dstLo dstHi m₂) :
    IsExactMsgs W next a c dstLo dstHi (m₁ ++ m₂) := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, fun e₁ he1 e₂ he2 heq => ?_⟩, fun e => ?_⟩
  · subst heq
    obtain ⟨u₁, w₁, _, hu1, _, _, hn1, rfl⟩ := (h1.2 e₁).mp he1
    obtain ⟨u₂, w₂, hu2, _, _, _, hn2, heq'⟩ := (h2.2 _).mp he2
    have hw : w₁ = w₂ := Fin.ext (by
      have hf := congrArg (fun x : EMElem W => x.f0.val) heq'
      rwa [colorElem_f0_val hNW, colorElem_f0_val hNW] at hf)
    subst hw
    have hu := hindeg u₁ u₂ w₁ hn1 hn2
    subst hu; omega
  · rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨u, w, ha, hb, hd1, hd2, hn, rfl⟩ | ⟨u, w, hb, hc, hd1, hd2, hn, rfl⟩)
      · exact ⟨u, w, ha, by omega, hd1, hd2, hn, rfl⟩
      · exact ⟨u, w, by omega, hc, hd1, hd2, hn, rfl⟩
    · rintro ⟨u, w, ha, hc, hd1, hd2, hn, rfl⟩
      by_cases hlt : u.val < b
      · exact Or.inl ⟨u, w, ha, hlt, hd1, hd2, hn, rfl⟩
      · exact Or.inr ⟨u, w, by omega, hc, hd1, hd2, hn, rfl⟩

theorem isExactMsgs_filter_bucket_lt {W N : ℕ} [NeZero W] (hNW : N < W)
    {next : Fin N → Option (Fin N)}
    {srcLo srcHi dstLo dstHi lo hi step c b : ℕ}
    (hstep : 1 ≤ step) (hlo_le : lo ≤ dstLo) (hhi_le : hi ≤ lo + c * step)
    (hb : b < c) {msgs : List (EMElem W)}
    (hm : IsExactMsgs W next srcLo srcHi dstLo dstHi msgs) :
    IsExactMsgs W next srcLo srcHi (max dstLo (lo + b * step))
      (min dstHi (min hi (lo + (b + 1) * step)))
      (msgs.filter fun e => decide (bucketOf lo hi step c e = b)) := by
  refine ⟨hm.1.filter _, fun e => ?_⟩
  rw [List.mem_filter, hm.2, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, w, hs1, hs2, hd1, hd2, hn, rfl⟩, hbuck⟩
    have hf0 : (colorElem W next w).f0.val = w.val := colorElem_f0_val hNW next w
    rw [bucketOf_eq_ite] at hbuck; rw [hf0] at hbuck
    by_cases hge : hi ≤ w.val
    · simp only [hge, ↓reduceIte] at hbuck; omega
    · simp only [hge, ↓reduceIte] at hbuck
      have hdiv_lt : (w.val - lo) / step < c := by
        rw [Nat.div_lt_iff_lt_mul hstep]; omega
      rw [min_eq_right (Nat.le_of_lt hdiv_lt)] at hbuck
      have hdiv_mul := Nat.div_add_mod (w.val - lo) step
      rw [hbuck] at hdiv_mul
      have hmod_lt := Nat.mod_lt (w.val - lo) hstep
      have hcomm : step * b = b * step := Nat.mul_comm step b
      have hsucc : (b + 1) * step = b * step + step := by ring
      exact ⟨u, w, hs1, hs2, by omega, by omega, hn, rfl⟩
  · rintro ⟨u, w, hs1, hs2, hd1, hd2, hn, rfl⟩
    refine ⟨⟨u, w, hs1, hs2, by omega, by omega, hn, rfl⟩, ?_⟩
    have hf0 : (colorElem W next w).f0.val = w.val := colorElem_f0_val hNW next w
    rw [bucketOf_eq_ite]; rw [hf0]
    have hnotge : ¬ (hi ≤ w.val) := by omega
    simp only [hnotge, ↓reduceIte]
    have hdiv_eq : (w.val - lo) / step = b := by
      have hsucc : (b + 1) * step = b * step + step := by ring
      have h1 : w.val - lo = step * b + (w.val - lo - b * step) := by
        rw [Nat.mul_comm]; omega
      rw [h1, Nat.mul_add_div hstep, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv_eq, min_eq_right (Nat.le_of_lt hb)]

theorem isExactMsgs_filter_bucket_eq {W N : ℕ} [NeZero W] (hNW : N < W)
    {next : Fin N → Option (Fin N)}
    {srcLo srcHi dstLo dstHi lo hi step c : ℕ}
    (hstep : 1 ≤ step) (hlo_le : lo ≤ dstLo) (hhi_le : hi ≤ lo + c * step)
    {msgs : List (EMElem W)}
    (hm : IsExactMsgs W next srcLo srcHi dstLo dstHi msgs) :
    IsExactMsgs W next srcLo srcHi (max dstLo hi) dstHi
      (msgs.filter fun e => decide (bucketOf lo hi step c e = c)) := by
  refine ⟨hm.1.filter _, fun e => ?_⟩
  rw [List.mem_filter, hm.2, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, w, hs1, hs2, hd1, hd2, hn, rfl⟩, hbuck⟩
    have hf0 : (colorElem W next w).f0.val = w.val := colorElem_f0_val hNW next w
    rw [bucketOf_eq_ite] at hbuck; rw [hf0] at hbuck
    by_cases hge : hi ≤ w.val
    · exact ⟨u, w, hs1, hs2, by omega, hd2, hn, rfl⟩
    · simp only [hge, ↓reduceIte] at hbuck
      have hdiv_lt : (w.val - lo) / step < c := by
        rw [Nat.div_lt_iff_lt_mul hstep]; omega
      rw [min_eq_right (Nat.le_of_lt hdiv_lt)] at hbuck; omega
  · rintro ⟨u, w, hs1, hs2, hd1, hd2, hn, rfl⟩
    refine ⟨⟨u, w, hs1, hs2, by omega, hd2, hn, rfl⟩, ?_⟩
    have hf0 : (colorElem W next w).f0.val = w.val := colorElem_f0_val hNW next w
    rw [bucketOf_eq_ite]; rw [hf0]
    simp [show hi ≤ w.val by omega]

theorem isExactMsgs_eq_nil_of_empty {W N : ℕ} [NeZero W]
    {next : Fin N → Option (Fin N)} {srcLo srcHi dstLo dstHi : ℕ} {msgs : List (EMElem W)}
    (hm : IsExactMsgs W next srcLo srcHi dstLo dstHi msgs) (h : dstHi ≤ dstLo) :
    msgs = [] := by
  cases msgs with
  | nil => rfl
  | cons e tl =>
      obtain ⟨_, w, _, _, hd1, hd2, _, _⟩ := (hm.2 e).mp (by simp)
      omega

/-! ### Correctness of `monoLeafPure` -/

theorem monoLeafPure_spec {W N : ℕ} [NeZero W] (hNW : N < W) (hW2 : 2 ≤ W)
    {next : Fin N → Option (Fin N)}
    (hmono : ∀ u w, next u = some w → u.val < w.val)
    (hindeg : ∀ u₁ u₂ w, next u₁ = some w → next u₂ = some w → u₁ = u₂)
    {lo len : ℕ} (hhi : lo + len ≤ N) {inMsgs : List (EMElem W)}
    (hin : IsExactMsgs W next 0 lo lo (lo + len) inMsgs) :
    (monoLeafPure (lo + len) (arcSlice W next lo len) inMsgs).1 = colorSlice W next lo len ∧
      IsExactMsgs W next lo (lo + len) (lo + len) N
        (monoLeafPure (lo + len) (arcSlice W next lo len) inMsgs).2 := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ len),
      let res := (arcSlice W next lo m).foldl (monoLeafStep (lo + len)) ([], inMsgs, [])
      res.1.reverse = colorSlice W next lo m ∧
      (∀ e ∈ res.2.1, ∃ (p w : Fin N), p.val < lo + m ∧ next p = some w ∧
        e = colorElem W next w) ∧
      (∀ (p w : Fin N), p.val < lo + m → lo + m ≤ w.val → w.val < lo + len →
        next p = some w → colorElem W next w ∈ res.2.1) ∧
      IsExactMsgs W next lo (lo + m) (lo + len) N res.2.2.reverse := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [arcSlice, colorSlice, List.range_zero, List.map_nil, List.foldl_nil,
          List.reverse_nil, Nat.add_zero]
        refine ⟨trivial, ?_, ?_, isExactMsgs_nil next (Or.inl le_rfl)⟩
        · intro e he
          obtain ⟨p, w, _, hp, _, _, hnw, rfl⟩ := (hin.2 e).mp he
          exact ⟨p, w, hp, hnw, rfl⟩
        · intro p w hp hw1 hw2 hnw
          exact (hin.2 _).mpr ⟨p, w, Nat.zero_le _, hp, hw1, hw2, hnw, rfl⟩
    | succ m' ih =>
        intro hm
        have hm' : m' ≤ len := by omega
        obtain ⟨hcol, hall1, hall2, hout⟩ := ih hm'
        have huN : lo + m' < N := by omega
        let u : Fin N := ⟨lo + m', huN⟩
        have harc_succ : arcSlice W next lo (m' + 1) =
            arcSlice W next lo m' ++ [arcElem W next u] := by
          simp only [arcSlice, List.range_succ, List.map_append, List.map_singleton, huN,
            ↓reduceDIte, u]
        have hcol_succ : colorSlice W next lo (m' + 1) =
            colorSlice W next lo m' ++ [colorElem W next u] := by
          simp only [colorSlice, List.range_succ, List.map_append, List.map_singleton, huN,
            ↓reduceDIte, u]
        dsimp only
        rw [harc_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (arcSlice W next lo m').foldl (monoLeafStep (lo + len)) ([], inMsgs, [])
        rcases hst : st with ⟨cR, mA, oR⟩
        rw [hst] at hcol hall1 hall2 hout; dsimp only at hcol hall1 hall2 hout
        have hf0_arc : (arcElem W next u).f0.val = u.val := by
          unfold arcElem
          cases next u <;> simp only [mkElem_eq_mk,
            u] <;> exact finOfNat_val (lt_trans huN hNW)
        have hcol_some : ∀ msg,
            mA.find? (fun m => decide (m.f0 = (arcElem W next u).f0)) = some msg →
            decide (msg.f1.val ≠ 0) = monoColorOf next u := by
          intro msg hf
          have hmem := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨p, w, _, hnw, rfl⟩ := hall1 msg hmem
          have hwu : w = u := Fin.ext (by
            have := congrArg Fin.val hpred
            rwa [colorElem_f0_val hNW, hf0_arc] at this)
          subst hwu
          simp only [colorElem, mkElem_eq_mk]
          rcases Bool.eq_false_or_eq_true (monoColorOf next u) with hc | hc <;>
            simp [hc, finOfNat_val (by omega : 1 < W), finOfNat_val (by omega : 0 < W)]
        have hcol_none : mA.find? (fun m => decide (m.f0 = (arcElem W next u).f0)) = none →
            false = monoColorOf next u := by
          intro hf
          symm; apply monoColorOf_of_none; intro p hpu
          have hplt : p.val < lo + m' := hmono p u hpu
          have hmem := hall2 p u hplt le_rfl (by dsimp only [u]; omega) hpu
          have hno := List.find?_eq_none.mp hf (colorElem W next u) hmem
          have hfeq : (colorElem W next u).f0 = (arcElem W next u).f0 :=
            Fin.ext (by rw [colorElem_f0_val hNW, hf0_arc])
          simp [hfeq] at hno
        have hstep_val : monoLeafStep (lo + len) (cR, mA, oR) (arcElem W next u) =
            let col := monoColorOf next u
            let cElem := mkElem W u.val (cond col 1 0) 0 0
            if (arcElem W next u).f2.val ≠ 0 then
              let msg := mkElem W (arcElem W next u).f1.val (cond (!col) 1 0) 0 0
              let outsRev' := if lo + len ≤ (arcElem W next u).f1.val then msg :: oR else oR
              (cElem :: cR, msg :: mA, outsRev')
            else (cElem :: cR, mA, oR) := by
          rw [monoLeafStep_eq]; dsimp only; rw [hf0_arc]
          cases hf : mA.find? (fun m => decide (m.f0 = (arcElem W next u).f0)) with
          | some msg => simp only [hcol_some msg hf]
          | none => simp only [hcol_none hf]
        rw [hstep_val]; dsimp only
        cases hnu : next u with
        | none =>
            have hf2 : (arcElem W next u).f2.val = 0 := by
              simp [arcElem, hnu, finOfNat_val (by omega : 0 < W)]
            simp only [hf2, ne_eq, not_true_eq_false, ↓reduceIte]
            refine ⟨by simp [hcol_succ, hcol, colorElem], ?_, ?_, ?_⟩
            · intro e he; obtain ⟨p, w, hp, hnw, rfl⟩ := hall1 e he
              exact ⟨p, w, by omega, hnw, rfl⟩
            · intro p w hp hw1 hw2 hnw
              have hne : p ≠ u := fun h => by subst h; simp [hnu] at hnw
              have hplt : p.val < lo + m' := by
                have : p.val ≠ lo + m' := fun h => hne (Fin.ext h)
                omega
              exact hall2 p w hplt (by omega) hw2 hnw
            · refine ⟨hout.1, fun e => ?_⟩
              rw [hout.2]
              constructor
              · rintro ⟨p, w, hs1, hs2, hd1, hd2, hnw, rfl⟩
                exact ⟨p, w, hs1, by omega, hd1, hd2, hnw, rfl⟩
              · rintro ⟨p, w, hs1, hs2, hd1, hd2, hnw, rfl⟩
                have hne : p ≠ u := fun h => by subst h; simp [hnu] at hnw
                have hplt : p.val < lo + m' := by
                  have : p.val ≠ lo + m' := fun h => hne (Fin.ext h)
                  omega
                exact ⟨p, w, hs1, hplt, hd1, hd2, hnw, rfl⟩
        | some w0 =>
            have hf1 : (arcElem W next u).f1.val = w0.val := by
              simp [arcElem, hnu, finOfNat_val (lt_trans w0.isLt hNW)]
            have hf2 : (arcElem W next u).f2.val = 1 := by
              simp [arcElem, hnu, finOfNat_val (by omega : 1 < W)]
            have hmsg_eq : mkElem W w0.val (cond (!monoColorOf next u) 1 0) 0 0 =
                colorElem W next w0 := by
              rw [← monoColorOf_of_next hmono hindeg hnu]; rfl
            simp only [hf2, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hf1, hmsg_eq]
            refine ⟨by simp [hcol_succ, hcol, colorElem], ?_, ?_, ?_⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · exact ⟨u, w0, by dsimp [u]; omega, hnu, rfl⟩
              · obtain ⟨p, w, hp, hnw, rfl⟩ := hall1 e he
                exact ⟨p, w, by omega, hnw, rfl⟩
            · intro p w hp hw1 hw2 hnw
              by_cases hpu : p = u
              · subst hpu; rw [hnu] at hnw; cases hnw; exact List.mem_cons_self
              · have hplt : p.val < lo + m' := by
                  have : p.val ≠ lo + m' := fun h => hpu (Fin.ext h)
                  omega
                exact List.mem_cons_of_mem _ (hall2 p w hplt (by omega) hw2 hnw)
            · by_cases hge : lo + len ≤ w0.val
              · simp only [hge, ↓reduceIte, List.reverse_cons]
                have hsingle : IsExactMsgs W next (lo + m') (lo + (m' + 1)) (lo + len) N
                    [colorElem W next w0] := by
                  refine ⟨List.nodup_singleton _, fun e => ?_⟩
                  simp only [List.mem_singleton]
                  constructor
                  · rintro rfl; exact ⟨u, w0, le_rfl, by dsimp [u]; omega, hge, w0.isLt, hnu, rfl⟩
                  · rintro ⟨p, w, hs1, hs2, _, _, hnw, rfl⟩
                    have hpu : p = u := Fin.ext (by dsimp [u]; omega)
                    subst hpu; rw [hnu] at hnw; cases hnw; rfl
                exact isExactMsgs_append_src hNW hindeg (by omega) (by omega) hout hsingle
              · simp only [hge, ↓reduceIte]
                refine ⟨hout.1, fun e => ?_⟩
                rw [hout.2]
                constructor
                · rintro ⟨p, w, hs1, hs2, hd1, hd2, hnw, rfl⟩
                  exact ⟨p, w, hs1, by omega, hd1, hd2, hnw, rfl⟩
                · rintro ⟨p, w, hs1, hs2, hd1, hd2, hnw, rfl⟩
                  have hne : p ≠ u := fun h => by subst h; rw [hnu] at hnw; cases hnw; omega
                  have hplt : p.val < lo + m' := by
                    have : p.val ≠ lo + m' := fun h => hne (Fin.ext h)
                    omega
                  exact ⟨p, w, hs1, hplt, hd1, hd2, hnw, rfl⟩
  have ⟨h1, _, _, h4⟩ := hstep len le_rfl
  exact ⟨h1, h4⟩

/-! ### Block-aligned slicing helpers for `arcSlice`, `colorSlice`, and `numBlocks` -/

theorem numBlocks_mul_left {B m : ℕ} (hB : 1 ≤ B) : numBlocks B (m * B) = m := by
  rw [numBlocks_of_mod_zero hB (Nat.mul_mod_left m B), Nat.mul_div_cancel m hB]

theorem numBlocks_sub_mul {B len m : ℕ} (hB : 1 ≤ B) (hle : m * B ≤ len) :
    numBlocks B (len - m * B) = numBlocks B len - m := by
  exact numBlocks_sub_mul_left hB hle

theorem diskSlice_arcSlice_chunk {W N B : ℕ} [NeZero W] (hB : 1 ≤ B)
    {disk : ℕ → List (EMElem W)} {next : Fin N → Option (Fin N)}
    {arcBase lo len stepBlks j : ℕ}
    (hds : DiskSlice disk B arcBase (arcSlice W next lo len))
    (hj : j * (stepBlks * B) < len) :
    DiskSlice disk B (arcBase + j * stepBlks)
      (arcSlice W next (lo + j * (stepBlks * B)) (min (stepBlks * B) (len - j * (stepBlks * B)))) :=
  by
  intro t ht
  rw [arcSlice_length] at ht
  have ht_lt_sb : t < stepBlks := by
    have hle : numBlocks B (min (stepBlks * B) (len - j * (stepBlks * B))) ≤ stepBlks :=
      (numBlocks_mono (Nat.min_le_left _ _)).trans (le_of_eq (numBlocks_mul_left hB))
    omega
  have htB_lt : t * B < min (stepBlks * B) (len - j * (stepBlks * B)) := by
    by_contra hge
    have hle : min (stepBlks * B) (len - j * (stepBlks * B)) ≤ t * B := Nat.le_of_not_lt hge
    have : numBlocks B (min (stepBlks * B) (len - j * (stepBlks * B))) ≤ t :=
      (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
    omega
  have hj_add_lt : j * stepBlks + t < numBlocks B len := by
    have hlt_len : (j * stepBlks + t) * B < len := by
      have : (j * stepBlks + t) * B = j * (stepBlks * B) + t * B := by ring
      omega
    have hmul := le_numBlocks_mul (B := B) (N := len) hB
    by_contra hge
    have : numBlocks B len * B ≤ (j * stepBlks + t) * B :=
      Nat.mul_le_mul_right B (Nat.le_of_not_lt hge)
    omega
  have hblock := hds (j * stepBlks + t) (by rw [arcSlice_length]; exact hj_add_lt)
  rw [Nat.add_assoc, hblock]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, arcSlice_length]
    have hmul_eq : (j * stepBlks + t) * B = j * (stepBlks * B) + t * B := by ring
    have hsb_mul : (t + 1) * B ≤ stepBlks * B := Nat.mul_le_mul_right B (by omega)
    have : (t + 1) * B = t * B + B := by ring
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop, arcSlice, List.getElem_map,
      List.getElem_range]
    have hmul_eq : (j * stepBlks + t) * B = j * (stepBlks * B) + t * B := by ring
    have heq_idx : lo + ((j * stepBlks + t) * B + i) = lo + j * (stepBlks * B) + (t * B + i) := by
      omega
    simp only [heq_idx]

theorem diskSlice_colorSlice_assemble {W N B : ℕ} [NeZero W] (hB : 1 ≤ B)
    {disk : ℕ → List (EMElem W)} {next : Fin N → Option (Fin N)}
    {colOutBase lo len stepBlks c : ℕ}
    (hsb : 1 ≤ stepBlks) (hlen_le : len ≤ c * (stepBlks * B))
    (hchunks : ∀ j < c,
      DiskSlice disk B (colOutBase + j * stepBlks)
        (colorSlice W next (lo + j * (stepBlks * B))
          (min (stepBlks * B) (len - j * (stepBlks * B))))) :
    DiskSlice disk B colOutBase (colorSlice W next lo len) := by
  intro t ht
  rw [colorSlice_length] at ht
  set j := t / stepBlks
  set r := t % stepBlks
  have htr : t = j * stepBlks + r := by
    have hdm := Nat.div_add_mod t stepBlks
    rw [Nat.mul_comm] at hdm
    change j * stepBlks + r = t at hdm; omega
  have hr_lt : r < stepBlks := Nat.mod_lt t hsb
  have htB_lt : t * B < len := by
    by_contra hge
    have : numBlocks B len ≤ t :=
      (numBlocks_mono (Nat.le_of_not_lt hge)).trans (le_of_eq (numBlocks_mul_left hB))
    omega
  have hj_lt_c : j < c := by
    have hmul : j * (stepBlks * B) ≤ t * B := by
      have h1 : j * stepBlks ≤ t := by omega
      calc j * (stepBlks * B) = (j * stepBlks) * B := by ring
        _ ≤ t * B := Nat.mul_le_mul_right B h1
    by_contra hge
    have : c * (stepBlks * B) ≤ j * (stepBlks * B) :=
      Nat.mul_le_mul_right (stepBlks * B) (Nat.le_of_not_lt hge)
    omega
  have h2_mul : t * B = j * (stepBlks * B) + r * B := by
    calc t * B = (j * stepBlks + r) * B := by rw [htr]
      _ = j * (stepBlks * B) + r * B := by ring
  have hr_lt_nb : r < numBlocks B (min (stepBlks * B) (len - j * (stepBlks * B))) := by
    have hrB_lt : r * B < min (stepBlks * B) (len - j * (stepBlks * B)) := by
      have h1 : (r + 1) * B ≤ stepBlks * B := Nat.mul_le_mul_right B (by omega)
      have h3 : (r + 1) * B = r * B + B := by ring
      omega
    have hmul := le_numBlocks_mul (B := B) (N := min (stepBlks * B) (len - j * (stepBlks * B))) hB
    by_contra hge
    have : numBlocks B (min (stepBlks * B) (len - j * (stepBlks * B))) * B ≤ r * B :=
      Nat.mul_le_mul_right B (Nat.le_of_not_lt hge)
    omega
  have hblk := hchunks j hj_lt_c r (by rw [colorSlice_length]; exact hr_lt_nb)
  rw [htr, ← Nat.add_assoc, hblk]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, colorSlice_length]
    have h3 : (r + 1) * B ≤ stepBlks * B := Nat.mul_le_mul_right B (by omega)
    have h4 : (r + 1) * B = r * B + B := by ring
    have h5 : (j * stepBlks + r) * B = j * (stepBlks * B) + r * B := by ring
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop, colorSlice, List.getElem_map,
      List.getElem_range]
    have h5 : (j * stepBlks + r) * B = j * (stepBlks * B) + r * B := by ring
    have heq : lo + j * (stepBlks * B) + (r * B + i) = lo + ((j * stepBlks + r) * B + i) := by
      omega
    simp only [heq]

/-! ### Scratch-space recurrence and linear bound (`≤ 24 * Q`) -/

/-- Exact scratch block budget required by `emMonoColorRec` at depth `d` for `Q` arc blocks. -/
@[expose]
def monoScrNeed (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, Q =>
      if Q ≤ k ^ (d + 1) then monoScrNeed k d Q
      else 8 * Q + monoScrNeed k d (k ^ (d + 1))

theorem monoScrNeed_succ (k d Q : ℕ) :
    monoScrNeed k (d + 1) Q =
      if Q ≤ k ^ (d + 1) then monoScrNeed k d Q
      else 8 * Q + monoScrNeed k d (k ^ (d + 1)) := rfl

theorem monoScrNeed_pow_le {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    monoScrNeed k d (k ^ (d + 1)) ≤ 16 * k ^ (d + 1) := by
  induction d with
  | zero => simp [monoScrNeed]
  | succ d' ih =>
      unfold monoScrNeed
      have hmul : k ^ (d' + 1 + 1) = k ^ (d' + 1) * k := pow_succ k (d' + 1)
      have hp : 0 < k ^ (d' + 1) := Nat.pow_pos (by omega)
      have h2 : 2 * k ^ (d' + 1) ≤ k ^ (d' + 1 + 1) := by rw [hmul]; nlinarith
      have hnot : ¬ (k ^ (d' + 1 + 1) ≤ k ^ (d' + 1)) := by omega
      simp only [hnot, ↓reduceIte]
      omega

theorem monoScrNeed_le {k : ℕ} (hk : 2 ≤ k) (d Q : ℕ) :
    monoScrNeed k d Q ≤ 24 * Q := by
  induction d generalizing Q with
  | zero => simp [monoScrNeed]
  | succ d' ih =>
      unfold monoScrNeed
      by_cases hle : Q ≤ k ^ (d' + 1)
      · simp only [hle, ↓reduceIte]; exact ih Q
      · simp only [hle, ↓reduceIte]
        have hpow := monoScrNeed_pow_le hk d'
        omega

theorem monoScrNeed_mono_Q {k : ℕ} (d : ℕ) {Q₁ Q₂ : ℕ} (hle : Q₁ ≤ Q₂) :
    monoScrNeed k d Q₁ ≤ monoScrNeed k d Q₂ := by
  induction d generalizing Q₁ Q₂ with
  | zero => simp [monoScrNeed]
  | succ d' ih =>
      unfold monoScrNeed
      by_cases h1 : Q₁ ≤ k ^ (d' + 1)
      · by_cases h2 : Q₂ ≤ k ^ (d' + 1)
        · simp only [h1, h2, ↓reduceIte]; exact ih hle
        · simp only [h1, h2, ↓reduceIte]
          exact (ih h1).trans (Nat.le_add_left _ _)
      · have h2 : ¬ (Q₂ ≤ k ^ (d' + 1)) := by omega
        simp only [h1, h2, ↓reduceIte]; omega

/-! ### Block-flattening and split-branch arithmetic bounds -/

theorem flatMap_range_add_blocks {W B : ℕ} (hB : 1 ≤ B)
    (disk : ℕ → List (EMElem W)) (base q r : ℕ) (xs : List (EMElem W))
    (hslice : DiskSlice disk B (base + q) xs) (hr : r = numBlocks B xs.length) :
    ((List.range (q + r)).flatMap fun t => disk (base + t)) =
      ((List.range q).flatMap fun t => disk (base + t)) ++ xs := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  have hcongr : ((List.range r).flatMap fun t => disk (base + (q + t))) =
      ((List.range (numBlocks B xs.length)).flatMap fun t => disk (base + q + t)) := by
    subst hr
    apply List.flatMap_congr; intro t _
    rw [Nat.add_assoc]
  rw [hcongr]
  exact diskSlice_flatMap_blocks hB hslice

theorem div_add_le_div {B : ℕ} (hB : 1 ≤ B) (x y : ℕ) :
    x / B + y / B ≤ (x + y) / B := by
  have hx := Nat.div_add_mod x B; have hy := Nat.div_add_mod y B
  have hm : B * (x / B + y / B) ≤ x + y := by rw [Nat.mul_add]; omega
  exact (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hm)

/-- Shared arithmetic bounds for the split branch (`k^(d'+1) < Q ≤ k^(d'+2)`). -/
structure SplitBounds (k B d' len : ℕ) : Prop where
  sb_pos : 1 ≤ k ^ (d' + 1)
  step_pos : 1 ≤ k ^ (d' + 1) * B
  len_gt_step : k ^ (d' + 1) * B < len
  c_le_k : numBlocks (k ^ (d' + 1) * B) len ≤ k
  c_ge_2 : 2 ≤ numBlocks (k ^ (d' + 1) * B) len
  cm1_step_lt : (numBlocks (k ^ (d' + 1) * B) len - 1) * (k ^ (d' + 1) * B) < len
  cm1_sb_lt : (numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1) < numBlocks B len
  len_le_cstep : len ≤ numBlocks (k ^ (d' + 1) * B) len * (k ^ (d' + 1) * B)
  c_le_sb : numBlocks (k ^ (d' + 1) * B) len ≤ k ^ (d' + 1)
  csb_le : numBlocks (k ^ (d' + 1) * B) len * k ^ (d' + 1) ≤ 2 * numBlocks B len
  cc_le : numBlocks (k ^ (d' + 1) * B) len * numBlocks (k ^ (d' + 1) * B) len ≤
    2 * numBlocks B len
  cslot_le : numBlocks (k ^ (d' + 1) * B) len *
      (k ^ (d' + 1) + numBlocks (k ^ (d' + 1) * B) len) ≤ 4 * numBlocks B len
  scr_eq : monoScrNeed k (d' + 1) (numBlocks B len) =
    8 * numBlocks B len + monoScrNeed k d' (k ^ (d' + 1))

theorem mkSplitBounds {k B d' len : ℕ} (hB : 1 ≤ B) (hk2 : 2 ≤ k)
    (hQk : numBlocks B len ≤ k ^ (d' + 2)) (hsb_lt_Q : k ^ (d' + 1) < numBlocks B len) :
    SplitBounds k B d' len := by
  have hsb_pos : 1 ≤ k ^ (d' + 1) := Nat.one_le_pow _ _ (by omega)
  have hstep_pos : 1 ≤ k ^ (d' + 1) * B := Nat.mul_pos hsb_pos hB
  have hlen_gt_step : k ^ (d' + 1) * B < len := by
    by_contra hle
    have : numBlocks B len ≤ k ^ (d' + 1) :=
      (numBlocks_mono (Nat.le_of_not_lt hle)).trans (le_of_eq (numBlocks_mul_left hB))
    omega
  have hc_le_k : numBlocks (k ^ (d' + 1) * B) len ≤ k := by
    have hlen_le : len ≤ k * (k ^ (d' + 1) * B) :=
      calc len ≤ numBlocks B len * B := le_numBlocks_mul hB
        _ ≤ k ^ (d' + 2) * B := Nat.mul_le_mul_right B hQk
        _ = k * (k ^ (d' + 1) * B) := by rw [pow_succ]; ring
    exact (numBlocks_mono hlen_le).trans (le_of_eq (numBlocks_mul_left hstep_pos))
  have hc_ge_2 : 2 ≤ numBlocks (k ^ (d' + 1) * B) len := by
    by_contra hlt
    have h1 := le_numBlocks_mul (B := k ^ (d' + 1) * B) (N := len) hstep_pos
    have h2 : numBlocks (k ^ (d' + 1) * B) len * (k ^ (d' + 1) * B) ≤ 1 * (k ^ (d' + 1) * B) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h2; omega
  have hcm1_step_lt : (numBlocks (k ^ (d' + 1) * B) len - 1) * (k ^ (d' + 1) * B) < len := by
    by_contra hge
    have : numBlocks (k ^ (d' + 1) * B) len ≤ numBlocks (k ^ (d' + 1) * B) len - 1 :=
      (numBlocks_mono (Nat.le_of_not_lt hge)).trans (le_of_eq (numBlocks_mul_left hstep_pos))
    omega
  have hcm1_sb_lt : (numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1) < numBlocks B len := by
    have hmul := le_numBlocks_mul (B := B) (N := len) hB
    have h1 : (numBlocks (k ^ (d' + 1) * B) len - 1) * (k ^ (d' + 1) * B) =
        ((numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1)) * B := by ring
    by_contra hge
    have : numBlocks B len * B ≤ ((numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1)) * B :=
      Nat.mul_le_mul_right B (Nat.le_of_not_lt hge)
    omega
  have hlen_le_cstep := le_numBlocks_mul (B := k ^ (d' + 1) * B) (N := len) hstep_pos
  have hk_le_sb : k ≤ k ^ (d' + 1) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 1 ≤ d' + 1)
    simpa only [pow_one] using h
  have hc_le_sb : numBlocks (k ^ (d' + 1) * B) len ≤ k ^ (d' + 1) := hc_le_k.trans hk_le_sb
  have hcsb_le : numBlocks (k ^ (d' + 1) * B) len * k ^ (d' + 1) ≤ 2 * numBlocks B len := by
    have h1 : numBlocks (k ^ (d' + 1) * B) len * k ^ (d' + 1) =
        (numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1) + k ^ (d' + 1) := by
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ numBlocks (k ^ (d' + 1) * B) len)
      calc numBlocks (k ^ (d' + 1) * B) len * k ^ (d' + 1)
          = (numBlocks (k ^ (d' + 1) * B) len - 1 + 1) * k ^ (d' + 1) := by rw [hsub]
        _ = (numBlocks (k ^ (d' + 1) * B) len - 1) * k ^ (d' + 1) + k ^ (d' + 1) := by ring
    omega
  have hcc_le : numBlocks (k ^ (d' + 1) * B) len * numBlocks (k ^ (d' + 1) * B) len ≤
      2 * numBlocks B len :=
    (Nat.mul_le_mul_left _ hc_le_sb).trans hcsb_le
  have hcslot_le : numBlocks (k ^ (d' + 1) * B) len *
      (k ^ (d' + 1) + numBlocks (k ^ (d' + 1) * B) len) ≤ 4 * numBlocks B len := by
    rw [Nat.mul_add]; omega
  have hscr_eq : monoScrNeed k (d' + 1) (numBlocks B len) =
      8 * numBlocks B len + monoScrNeed k d' (k ^ (d' + 1)) := by
    rw [monoScrNeed]; simp [show ¬ (numBlocks B len ≤ k ^ (d' + 1)) by omega]
  exact ⟨hsb_pos, hstep_pos, hlen_gt_step, hc_le_k, hc_ge_2, hcm1_step_lt, hcm1_sb_lt,
    hlen_le_cstep, hc_le_sb, hcsb_le, hcc_le, hcslot_le, hscr_eq⟩

theorem splitChunk_numBlocks {k B d' len j : ℕ} (hB : 1 ≤ B) (sb : SplitBounds k B d' len)
    (hj : j < numBlocks (k ^ (d' + 1) * B) len) :
    numBlocks B (min (k ^ (d' + 1) * B) (len - j * (k ^ (d' + 1) * B))) =
      if j + 1 < numBlocks (k ^ (d' + 1) * B) len then k ^ (d' + 1)
      else numBlocks B len - j * k ^ (d' + 1) := by
  have hcm1 := sb.cm1_step_lt
  have hle_c := sb.len_le_cstep
  by_cases hlt : j + 1 < numBlocks (k ^ (d' + 1) * B) len
  · simp only [hlt, ↓reduceIte]
    have hle : k ^ (d' + 1) * B ≤ len - j * (k ^ (d' + 1) * B) := by
      have h1 : (j + 1) * (k ^ (d' + 1) * B) ≤
          (numBlocks (k ^ (d' + 1) * B) len - 1) * (k ^ (d' + 1) * B) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * (k ^ (d' + 1) * B) =
          j * (k ^ (d' + 1) * B) + k ^ (d' + 1) * B := by ring
      omega
    rw [min_eq_left hle]; exact numBlocks_mul_left hB
  · simp only [hlt, ↓reduceIte]
    have hjeq : j = numBlocks (k ^ (d' + 1) * B) len - 1 := by omega
    have hle : len - j * (k ^ (d' + 1) * B) ≤ k ^ (d' + 1) * B := by
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ numBlocks (k ^ (d' + 1) * B) len)
      have h1 : numBlocks (k ^ (d' + 1) * B) len * (k ^ (d' + 1) * B) =
          j * (k ^ (d' + 1) * B) + k ^ (d' + 1) * B := by
        calc numBlocks (k ^ (d' + 1) * B) len * (k ^ (d' + 1) * B)
            = (numBlocks (k ^ (d' + 1) * B) len - 1 + 1) * (k ^ (d' + 1) * B) := by rw [hsub]
          _ = j * (k ^ (d' + 1) * B) + k ^ (d' + 1) * B := by rw [← hjeq]; ring
      omega
    rw [min_eq_right hle]
    have hmul : j * (k ^ (d' + 1) * B) = (j * k ^ (d' + 1)) * B := by ring
    have hle_len : (j * k ^ (d' + 1)) * B ≤ len := by
      rw [← hmul, hjeq]; exact Nat.le_of_lt hcm1
    rw [hmul]; exact numBlocks_sub_mul hB hle_len

/-! ### Recursive `k`-way external-memory monotone coloring programs -/

/-- Input tuple to `emMonoColorRec`:
`((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, scrBase))`. -/
abbrev MonoIn (W : ℕ) :=
  (Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)

/-- Loop state for one recursion level of `emMonoColorRec`: `(isFast, origInp, j, bBlks)`. -/
abbrev MonoLoopSt (W k : ℕ) :=
  Bool × MonoIn W × Fin W × (Fin (k + 1) → Fin W)

/-- Initial setup stage for one recursion level of `emMonoColorRec`: either takes the fast path
(`len ≤ step`) or distributes incoming messages into `c` bucket buffers. -/
@[expose]
def emMonoSetup {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    EMProg W M B (MonoIn W) (MonoLoopSt W (monoK M B)) :=
  let k := monoK M B
  let step := stepBlks * B
  EMProg.pure (fun inp : MonoIn W =>
    let ((lo, len), (_, inMsgBase, inMsgBlks, _, _, scrBase)) := inp
    if len.val ≤ step then
      Sum.inl (true, inp, ⟨0, NeZero.pos W⟩, fun _ => ⟨0, NeZero.pos W⟩)
    else
      let c := min k (numBlocks step len.val)
      let slotSz := stepBlks + c
      let rawOutBase := scrBase.val + c * slotSz
      Sum.inr (inp, ((inMsgBase, inMsgBlks, lo, finOfNat W (lo.val + len.val),
        finOfNat W step, finOfNat W c),
        (scrBase, finOfNat W slotSz, finOfNat W rawOutBase),
        fun _ => ⟨0, NeZero.pos W⟩)))
  |>.comp (EMProg.cond
    (EMProg.pure id)
    ((emDistributeK hF8).first (MonoIn W)
      |>.comp (EMProg.pure fun (inp, bBlks0) =>
        (false, inp, ⟨0, NeZero.pos W⟩, bBlks0))))

/-- Pre-child stage of one `emMonoColorRec` loop iteration: compacts bucket `j`'s incoming
messages and constructs the recursive `MonoIn W` input for subinterval `j`. -/
@[expose]
def emMonoStage1 {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    EMProg W M B (MonoLoopSt W (monoK M B)) (MonoLoopSt W (monoK M B) × MonoIn W) :=
  let k := monoK M B
  let step := stepBlks * B
  let hF3 : 3 ≤ M / B := by omega
  EMProg.pure (fun st : MonoLoopSt W k =>
    let (isFast, inp, j, bBlks) := st
    if isFast then Sum.inl (st, inp)
    else
      let ((_, len), (_, _, _, _, _, scrBase)) := inp
      let Q := numBlocks B len.val
      let c := min k (numBlocks step len.val)
      let slotSz := stepBlks + c
      let rawOutBase := scrBase.val + c * slotSz
      let compInBase := rawOutBase + (Q + c)
      let jF : Fin (k + 1) := ⟨min k j.val, by omega⟩
      let mBaseJ := scrBase.val + j.val * slotSz
      Sum.inr (st, (finOfNat W mBaseJ, bBlks jF, finOfNat W compInBase)))
  |>.comp (EMProg.cond
    (EMProg.pure id)
    ((emCompact hF3).first (MonoLoopSt W k)
      |>.comp (EMProg.pure fun (st, compBlks) =>
        let (_, inp, j, _) := st
        let ((lo, len), (arcBase, _, _, colOutBase, _, scrBase)) := inp
        let Q := numBlocks B len.val
        let c := min k (numBlocks step len.val)
        let slotSz := stepBlks + c
        let rawOutBase := scrBase.val + c * slotSz
        let compInBase := rawOutBase + (Q + c)
        let childOutBase := compInBase + stepBlks
        let childScrBase := childOutBase + stepBlks
        let childInp : MonoIn W :=
          ((finOfNat W (lo.val + j.val * step),
            finOfNat W (min step (len.val - j.val * step))),
           (finOfNat W (arcBase.val + j.val * stepBlks),
            finOfNat W compInBase, compBlks,
            finOfNat W (colOutBase.val + j.val * stepBlks),
            finOfNat W childOutBase, finOfNat W childScrBase))
        (st, childInp))))

/-- Tail of `emMonoStage3`: advances the bucket index `j` or compacts the final outgoing message
stream when all `c` subintervals have completed. -/
@[expose]
def emMonoStage3Tail {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    EMProg W M B (MonoLoopSt W (monoK M B) × (Fin (monoK M B + 1) → Fin W))
      (MonoLoopSt W (monoK M B) ⊕ Fin W) :=
  let k := monoK M B
  let step := stepBlks * B
  let hF3 : 3 ≤ M / B := by omega
  EMProg.pure (fun (st, bBlks') =>
    let (_, inp, j, _) := st
    let ((_, len), (_, _, _, _, outMsgBase, scrBase)) := inp
    let c := min k (numBlocks step len.val)
    let slotSz := stepBlks + c
    let rawOutBase := scrBase.val + c * slotSz
    if j.val + 1 < c then
      Sum.inl (Sum.inl (false, inp, finOfNat W (j.val + 1), bBlks'))
    else
      Sum.inr (finOfNat W rawOutBase, bBlks' ⟨c, by omega⟩, outMsgBase))
  |>.comp (EMProg.cond
    (EMProg.pure id)
    ((emCompact hF3).comp (EMProg.pure Sum.inr)))

/-- Post-child stage of one `emMonoColorRec` loop iteration: distributes messages emitted by child
`j` into later buckets and the outgoing buffer, then runs `emMonoStage3Tail`. -/
@[expose]
def emMonoStage3 {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    EMProg W M B (MonoLoopSt W (monoK M B) × Fin W) (MonoLoopSt W (monoK M B) ⊕ Fin W) :=
  let k := monoK M B
  let step := stepBlks * B
  EMProg.pure (fun (st, childOutBlks) =>
    let (isFast, inp, _, bBlks) := st
    if isFast then Sum.inl childOutBlks
    else
      let ((lo, len), (_, _, _, _, _, scrBase)) := inp
      let Q := numBlocks B len.val
      let c := min k (numBlocks step len.val)
      let slotSz := stepBlks + c
      let rawOutBase := scrBase.val + c * slotSz
      let compInBase := rawOutBase + (Q + c)
      let childOutBase := compInBase + stepBlks
      Sum.inr (st, ((finOfNat W childOutBase, childOutBlks, lo,
        finOfNat W (lo.val + len.val), finOfNat W step, finOfNat W c),
        (scrBase, finOfNat W slotSz, finOfNat W rawOutBase), bBlks)))
  |>.comp (EMProg.cond
    (EMProg.pure Sum.inr)
    ((emDistributeK hF8).first (MonoLoopSt W k) |>.comp (emMonoStage3Tail hF8 stepBlks)))

/-- Loop body for one level of `emMonoColorRec`: runs `emMonoStage1`, invokes the recursive
`child` program once, and finalizes via `emMonoStage3`. -/
@[expose]
def emMonoLoopBody {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ)
    (child : EMProg W M B (MonoIn W) (Fin W)) :
    EMProg W M B (MonoLoopSt W (monoK M B)) (MonoLoopSt W (monoK M B) ⊕ Fin W) :=
  (emMonoStage1 hF8 stepBlks).comp
    ((child.first (MonoLoopSt W (monoK M B))).comp (emMonoStage3 hF8 stepBlks))

/-- Single-call-per-level `k`-way external-memory monotone-path 2-coloring program of depth `d`.
Calls `emMonoColorRec d` exactly once inside `EMProg.loop` (linear `O(d)` program AST size),
taking a zero-I/O fast path whenever `len ≤ monoK M B ^ (d + 1) * B`. -/
@[expose]
def emMonoColorRec {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    ℕ → EMProg W M B (MonoIn W) (Fin W)
  | 0 =>
      EMProg.pure (fun ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, _)) =>
        (finOfNat W (lo.val + len.val), arcBase, finOfNat W (numBlocks B len.val),
          inMsgBase, inMsgBlks, colOutBase, outMsgBase))
      |>.comp (emMonoLeaf hF8)
  | d + 1 =>
      let stepBlks := (monoK M B) ^ (d + 1)
      (emMonoSetup hF8 stepBlks).comp (emMonoLoopBody hF8 stepBlks (emMonoColorRec hF8 d)).loop

theorem emMonoColorRec_zero {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    emMonoColorRec (W := W) (M := M) (B := B) hF8 0 =
      (EMProg.pure (fun ((lo, len), (arcBase, inMsgBase, inMsgBlks, colOutBase, outMsgBase, _)) =>
        (finOfNat W (lo.val + len.val), arcBase, finOfNat W (numBlocks B len.val),
          inMsgBase, inMsgBlks, colOutBase, outMsgBase))).comp (emMonoLeaf hF8) := rfl

theorem emMonoColorRec_succ {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (d : ℕ) :
    emMonoColorRec (W := W) (M := M) (B := B) hF8 (d + 1) =
      let stepBlks := (monoK M B) ^ (d + 1)
      (emMonoSetup hF8 stepBlks).comp
        (emMonoLoopBody hF8 stepBlks (emMonoColorRec hF8 d)).loop := rfl

theorem emMonoLoopBody_eq_comp {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ)
    (child : EMProg W M B (MonoIn W) (Fin W)) :
    emMonoLoopBody hF8 stepBlks child =
      (emMonoStage1 hF8 stepBlks).comp
        ((child.first (MonoLoopSt W (monoK M B))).comp (emMonoStage3 hF8 stepBlks)) := rfl

theorem emMonoSetup_eq_comp {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    emMonoSetup (W := W) (M := M) (B := B) hF8 stepBlks =
      let k := monoK M B
      let step := stepBlks * B
      (EMProg.pure (fun inp : MonoIn W =>
        let ((lo, len), (_, inMsgBase, inMsgBlks, _, _, scrBase)) := inp
        if len.val ≤ step then
          Sum.inl (true, inp, ⟨0, NeZero.pos W⟩, fun _ => ⟨0, NeZero.pos W⟩)
        else
          let c := min k (numBlocks step len.val)
          let slotSz := stepBlks + c
          let rawOutBase := scrBase.val + c * slotSz
          Sum.inr (inp, ((inMsgBase, inMsgBlks, lo, finOfNat W (lo.val + len.val),
            finOfNat W step, finOfNat W c),
            (scrBase, finOfNat W slotSz, finOfNat W rawOutBase),
            fun _ => ⟨0, NeZero.pos W⟩)))).comp
        (EMProg.cond
          (EMProg.pure (id : MonoLoopSt W k → MonoLoopSt W k))
          (((emDistributeK hF8).first (MonoIn W)).comp
            (EMProg.pure fun (inp, bBlks0) =>
              (false, inp, ⟨0, NeZero.pos W⟩, bBlks0)))) := rfl

theorem emMonoStage1_eq_comp {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    emMonoStage1 (W := W) (M := M) (B := B) hF8 stepBlks =
      let k := monoK M B
      let step := stepBlks * B
      let hF3 : 3 ≤ M / B := by omega
      (EMProg.pure (fun st : MonoLoopSt W k =>
        let (isFast, inp, j, bBlks) := st
        if isFast then Sum.inl (st, inp)
        else
          let ((_, len), (_, _, _, _, _, scrBase)) := inp
          let Q := numBlocks B len.val
          let c := min k (numBlocks step len.val)
          let slotSz := stepBlks + c
          let rawOutBase := scrBase.val + c * slotSz
          let compInBase := rawOutBase + (Q + c)
          let jF : Fin (k + 1) := ⟨min k j.val, by omega⟩
          let mBaseJ := scrBase.val + j.val * slotSz
          Sum.inr (st, (finOfNat W mBaseJ, bBlks jF, finOfNat W compInBase)))).comp
        (EMProg.cond
          (EMProg.pure (id : MonoLoopSt W k × MonoIn W → MonoLoopSt W k × MonoIn W))
          (((emCompact hF3).first (MonoLoopSt W k)).comp
            (EMProg.pure fun (st, compBlks) =>
              let (_, inp, j, _) := st
              let ((lo, len), (arcBase, _, _, colOutBase, _, scrBase)) := inp
              let Q := numBlocks B len.val
              let c := min k (numBlocks step len.val)
              let slotSz := stepBlks + c
              let rawOutBase := scrBase.val + c * slotSz
              let compInBase := rawOutBase + (Q + c)
              let childOutBase := compInBase + stepBlks
              let childScrBase := childOutBase + stepBlks
              let childInp : MonoIn W :=
                ((finOfNat W (lo.val + j.val * step),
                  finOfNat W (min step (len.val - j.val * step))),
                 (finOfNat W (arcBase.val + j.val * stepBlks),
                  finOfNat W compInBase, compBlks,
                  finOfNat W (colOutBase.val + j.val * stepBlks),
                  finOfNat W childOutBase, finOfNat W childScrBase))
              (st, childInp)))) := rfl

theorem emMonoStage3Tail_eq_comp {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    emMonoStage3Tail (W := W) (M := M) (B := B) hF8 stepBlks =
      let k := monoK M B
      let step := stepBlks * B
      let hF3 : 3 ≤ M / B := by omega
      (EMProg.pure (fun (st, bBlks') =>
        let (_, inp, j, _) := st
        let ((_, len), (_, _, _, _, outMsgBase, scrBase)) := inp
        let c := min k (numBlocks step len.val)
        let slotSz := stepBlks + c
        let rawOutBase := scrBase.val + c * slotSz
        if j.val + 1 < c then
          Sum.inl (Sum.inl (false, inp, finOfNat W (j.val + 1), bBlks'))
        else
          Sum.inr (finOfNat W rawOutBase, bBlks' ⟨c, by omega⟩, outMsgBase))).comp
        (EMProg.cond
          (EMProg.pure (id : MonoLoopSt W k ⊕ Fin W → MonoLoopSt W k ⊕ Fin W))
          ((emCompact hF3).comp (EMProg.pure Sum.inr))) := rfl

theorem emMonoStage3_eq_comp {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) (stepBlks : ℕ) :
    emMonoStage3 (W := W) (M := M) (B := B) hF8 stepBlks =
      let k := monoK M B
      let step := stepBlks * B
      (EMProg.pure (fun (st, childOutBlks) =>
        let (isFast, inp, _, bBlks) := st
        if isFast then Sum.inl childOutBlks
        else
          let ((lo, len), (_, _, _, _, _, scrBase)) := inp
          let Q := numBlocks B len.val
          let c := min k (numBlocks step len.val)
          let slotSz := stepBlks + c
          let rawOutBase := scrBase.val + c * slotSz
          let compInBase := rawOutBase + (Q + c)
          let childOutBase := compInBase + stepBlks
          Sum.inr (st, ((finOfNat W childOutBase, childOutBlks, lo,
            finOfNat W (lo.val + len.val), finOfNat W step, finOfNat W c),
            (scrBase, finOfNat W slotSz, finOfNat W rawOutBase), bBlks)))).comp
        (EMProg.cond
          (EMProg.pure (Sum.inr : Fin W → MonoLoopSt W k ⊕ Fin W))
          (((emDistributeK hF8).first (MonoLoopSt W k)).comp
            (emMonoStage3Tail hF8 stepBlks))) := rfl

end Papers.arxiv_2210_13057
