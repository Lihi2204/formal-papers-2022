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
public import Papers.arxiv_2210_13057.EMMonoColor

import Mathlib.Tactic.Ring

/-!
# External-Memory Deterministic `L / 4` Independent Set on Permutations (`emIndepSet`)

This module implements deterministic external-memory symmetry breaking (`emIndepSet`) on any
fixed-point-free permutation `succ : Fin L ≃ Fin L` stored as `permArray W L succ w orig`:
using `emScanFold`, `emReverse`, `emScanMap`, `emMonoColor`, and `emTwoStream`, it computes a
boolean indicator `inI : Fin L → Bool` (written as `indepFlagArray W L inI` to `outBase`) such that:
- `∀ x, inI x = true → inI (succ x) = false` (valid independent set of `succ`),
- `L ≤ 4 * ((List.finRange L).filter inI).length` (`≥ ⌈L / 4⌉` elements selected),
- total I/Os `≤ 80 * sortIO M B L` using `29 * numBlocks B L` scratch blocks under `1 ≤ B`,
  `8 ≤ M / B`, and `3 ≤ W` (zero tall-cache assumption).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Permutation array & independent-set flag representations -/

/-- Canonical `L`-element disk array for weighted tagged permutation `(x, succ x, w x, orig x)`. -/
@[expose]
def permArray (W L : ℕ) [NeZero W] (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    List (EMElem W) :=
  (List.finRange L).map fun x => mkElem W x.val (succ x).val (w x) (orig x)

theorem permArray_length (W L : ℕ) [NeZero W] (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    (permArray W L succ w orig).length = L := by
  simp [permArray]

theorem permArray_eq_map (W L : ℕ) [NeZero W] (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    permArray W L succ w orig =
      (List.finRange L).map fun x => mkElem W x.val (succ x).val (w x) (orig x) := rfl

/-- Canonical `L`-element disk array for a boolean independent-set indicator `(x, inI x, 0, 0)`. -/
@[expose]
def indepFlagArray (W L : ℕ) [NeZero W] (inI : Fin L → Bool) : List (EMElem W) :=
  (List.finRange L).map fun x => mkElem W x.val (if inI x then 1 else 0) 0 0

theorem indepFlagArray_length (W L : ℕ) [NeZero W] (inI : Fin L → Bool) :
    (indepFlagArray W L inI).length = L := by
  simp [indepFlagArray]

theorem indepFlagArray_eq_map (W L : ℕ) [NeZero W] (inI : Fin L → Bool) :
    indepFlagArray W L inI =
      (List.finRange L).map fun x => mkElem W x.val (if inI x then 1 else 0) 0 0 := rfl

/-! ### Pure monotone sub-maps (`nextUp` and `nextDown`) -/

/-- Index reversal involution `x ↦ L - 1 - x` on `Fin L`. -/
@[expose]
def revFin {L : ℕ} (x : Fin L) : Fin L :=
  ⟨L - 1 - x.val, by omega⟩

theorem revFin_invol {L : ℕ} (x : Fin L) : revFin (revFin x) = x := by
  ext; dsimp only [revFin]; omega

theorem revFin_inj {L : ℕ} {a b : Fin L} (h : revFin a = revFin b) : a = b := by
  have := congrArg revFin h; simpa [revFin_invol] using this

/-- Strictly increasing partial map keeping only upward arcs `x < succ x`. -/
@[expose]
def nextUp {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) : Option (Fin L) :=
  if x.val < (succ x).val then some (succ x) else none

theorem nextUp_mono {L : ℕ} (succ : Fin L ≃ Fin L) :
    ∀ u w, nextUp succ u = some w → u.val < w.val := by
  intro u w h
  by_cases hlt : u.val < (succ u).val
  · simp only [nextUp, hlt, ↓reduceIte, Option.some.injEq] at h; subst h; exact hlt
  · simp only [nextUp, hlt, ↓reduceIte, reduceCtorEq] at h

theorem nextUp_indeg {L : ℕ} (succ : Fin L ≃ Fin L) :
    ∀ u₁ u₂ w, nextUp succ u₁ = some w → nextUp succ u₂ = some w → u₁ = u₂ := by
  intro u₁ u₂ w h1 h2
  by_cases h1' : u₁.val < (succ u₁).val
  · by_cases h2' : u₂.val < (succ u₂).val
    · simp only [nextUp, h1', h2', ↓reduceIte, Option.some.injEq] at h1 h2
      exact succ.injective (h1.trans h2.symm)
    · simp only [nextUp, h2', ↓reduceIte, reduceCtorEq] at h2
  · simp only [nextUp, h1', ↓reduceIte, reduceCtorEq] at h1

/-- Strictly increasing partial map keeping downward arcs `succ x < x` in reversed coordinates. -/
@[expose]
def nextDown {L : ℕ} (succ : Fin L ≃ Fin L) (y : Fin L) : Option (Fin L) :=
  let x := revFin y
  if (succ x).val < x.val then some (revFin (succ x)) else none

theorem nextDown_mono {L : ℕ} (succ : Fin L ≃ Fin L) :
    ∀ u w, nextDown succ u = some w → u.val < w.val := by
  intro u w h
  by_cases hlt : (succ (revFin u)).val < (revFin u).val
  · simp only [nextDown, hlt, ↓reduceIte, Option.some.injEq] at h
    subst h; simp only [revFin] at hlt ⊢; omega
  · simp only [nextDown, hlt, ↓reduceIte, reduceCtorEq] at h

theorem nextDown_indeg {L : ℕ} (succ : Fin L ≃ Fin L) :
    ∀ u₁ u₂ w, nextDown succ u₁ = some w → nextDown succ u₂ = some w → u₁ = u₂ := by
  intro u₁ u₂ w h1 h2
  by_cases h1' : (succ (revFin u₁)).val < (revFin u₁).val
  · by_cases h2' : (succ (revFin u₂)).val < (revFin u₂).val
    · simp only [nextDown, h1', h2', ↓reduceIte, Option.some.injEq] at h1 h2
      exact revFin_inj (succ.injective (revFin_inj (h1.trans h2.symm)))
    · simp only [nextDown, h2', ↓reduceIte, reduceCtorEq] at h2
  · simp only [nextDown, h1', ↓reduceIte, reduceCtorEq] at h1

/-! ### Streaming steps for `emIndepSet` -/

/-- Scan-fold step counting upward (`f0 < f1`) vs. downward (`¬ f0 < f1`) arcs. -/
@[expose]
def dirCountStep {W : ℕ} [NeZero W] : (Fin W × Fin W) → EMElem W → (Fin W × Fin W)
  | (up, dn), e =>
      if e.f0.val < e.f1.val then (finOfNat W (up.val + 1), dn)
      else (up, finOfNat W (dn.val + 1))

/-- Scan-map step extracting `arcSlice W (nextUp succ) 0 L` from `permArray`. -/
@[expose]
def arcUpMapStep {W : ℕ} [NeZero W] : Unit → EMElem W → Unit × Option (EMElem W)
  | (), e =>
      ((), some (if e.f0.val < e.f1.val then mkElem W e.f0.val e.f1.val 1 0
        else mkElem W e.f0.val 0 0 0))

/-- Scan-map step extracting `arcSlice W (nextDown succ) 0 L` from `permArray.reverse`.
State is `L : Fin W`. -/
@[expose]
def arcDownMapStep {W : ℕ} [NeZero W] : Fin W → EMElem W → Fin W × Option (EMElem W)
  | lF, e =>
      let y := lF.val - 1 - e.f0.val
      let sy := lF.val - 1 - e.f1.val
      (lF, some (if e.f1.val < e.f0.val then mkElem W y sy 1 0 else mkElem W y 0 0 0))

/-- Two-stream step zipping `permArray` (left) with a `L`-element color stream (right):
tags active arcs (`f0 < f1` if `isUp`, `f1 < f0` otherwise) with `1` (`col = 0`) or `2` (`col ≠ 0`),
inactive arcs with `0`, and accumulates `(cnt1, cnt2)`. -/
@[expose]
def tagColorStep {W : ℕ} [NeZero W] (isUp : Bool) :
    (Fin W × Fin W) → Option (EMElem W) → Option (EMElem W) →
      (Fin W × Fin W) × Bool × Bool × Option (EMElem W)
  | (c1, c2), some p, some c =>
      let act := if isUp then decide (p.f0.val < p.f1.val) else decide (p.f1.val < p.f0.val)
      if act then
        if c.f1.val = 0 then
          ((finOfNat W (c1.val + 1), c2), true, true, some (mkElem W p.f0.val 1 0 0))
        else
          ((c1, finOfNat W (c2.val + 1)), true, true, some (mkElem W p.f0.val 2 0 0))
      else
        ((c1, c2), true, true, some (mkElem W p.f0.val 0 0 0))
  | st, some _, none => (st, true, false, none)
  | st, none, some _ => (st, false, true, none)
  | st, none, none => (st, false, false, none)

/-- Scan-map step converting tagged elements `(x, tag, 0, 0)` into `(x, [tag = chosen], 0, 0)`. -/
@[expose]
def selectColorStep {W : ℕ} [NeZero W] : Fin W → EMElem W → Fin W × Option (EMElem W)
  | chosen, e =>
      (chosen, some (mkElem W e.f0.val (if e.f1.val = chosen.val then 1 else 0) 0 0))

/-! ### Pure streaming specifications -/

private theorem foldl_dirCount_spec {W L : ℕ} [NeZero W] (hLW : L < W)
    (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    let r := (permArray W L succ w orig).foldl (dirCountStep (W := W))
      (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
    r.1.val = ((List.finRange L).filter fun x => decide (x.val < (succ x).val)).length ∧
    r.2.val = ((List.finRange L).filter fun x => decide (¬ x.val < (succ x).val)).length := by
  have hgen : ∀ (xs : List (Fin L)) (u0 d0 : ℕ) (hu : u0 + xs.length < W) (hd : d0 + xs.length < W),
      let r := (xs.map fun x => mkElem W x.val (succ x).val (w x) (orig x)).foldl
        (dirCountStep (W := W)) (⟨u0, by omega⟩, ⟨d0, by omega⟩)
      r.1.val = u0 + (xs.filter fun x => decide (x.val < (succ x).val)).length ∧
      r.2.val = d0 + (xs.filter fun x => decide (¬ x.val < (succ x).val)).length := by
    intro xs
    induction xs with
    | nil => intro u0 d0 _ _; simp
    | cons a tl ih =>
        intro u0 d0 hu hd
        dsimp only
        simp only [List.map_cons, List.foldl_cons, List.filter_cons, dirCountStep,
          show (mkElem W a.val (succ a).val (w a) (orig a)).f0.val = a.val from
            finOfNat_val (by omega),
          show (mkElem W a.val (succ a).val (w a) (orig a)).f1.val = (succ a).val from
            finOfNat_val (by omega)]
        by_cases hlt : a.val < (succ a).val
        · have hfn : finOfNat W (u0 + 1) = ⟨u0 + 1, by simp at hu; omega⟩ :=
            Fin.ext (finOfNat_val (by simp at hu; omega))
          simp only [hlt, ↓reduceIte, hfn, decide_true, not_true_eq_false, decide_false,
            Bool.false_eq_true, List.length_cons]
          have h := ih (u0 + 1) d0 (by simp at hu; omega) (by simp at hd; omega)
          dsimp only at h
          exact ⟨by omega, h.2⟩
        · have hfn : finOfNat W (d0 + 1) = ⟨d0 + 1, by simp at hd; omega⟩ :=
            Fin.ext (finOfNat_val (by simp at hd; omega))
          simp only [hlt, ↓reduceIte, hfn, decide_false, Bool.false_eq_true, not_false_eq_true,
            decide_true, List.length_cons]
          have h := ih u0 (d0 + 1) (by simp at hu; omega) (by simp at hd; omega)
          dsimp only at h
          exact ⟨h.1, by omega⟩
  simpa [permArray] using hgen (List.finRange L) 0 0 (by simp; omega) (by simp; omega)

private theorem stepBlock_arcUp {W L : ℕ} [NeZero W] (hLW : L < W)
    (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    (stepBlock (arcUpMapStep (W := W)) () (permArray W L succ w orig)).2 =
      arcSlice W (nextUp succ) 0 L := by
  have hmap : ∀ (xs : List (EMElem W)),
      (stepBlock (arcUpMapStep (W := W)) () xs).2 =
        xs.map fun e => if e.f0.val < e.f1.val then mkElem W e.f0.val e.f1.val 1 0
          else mkElem W e.f0.val 0 0 0 := by
    intro xs
    induction xs with
    | nil => simp [stepBlock_nil]
    | cons x tl ih => rw [stepBlock_cons]; simp [arcUpMapStep, ih]
  rw [hmap]
  apply List.ext_getElem
  · simp [permArray_length, arcSlice_length]
  · intro i hi1 hi2
    have hiL : i < L := by
      simp only [permArray, List.length_map, List.length_finRange] at hi1; exact hi1
    simp only [permArray, arcSlice_eq_map, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      List.getElem_range, Nat.zero_add, hiL, ↓reduceDIte, arcElem_eq_match, nextUp]
    have hf0 : (mkElem W i (succ ⟨i, hiL⟩).val (w ⟨i, hiL⟩) (orig ⟨i, hiL⟩)).f0.val = i :=
      finOfNat_val (by omega)
    have hf1 : (mkElem W i (succ ⟨i, hiL⟩).val (w ⟨i, hiL⟩) (orig ⟨i, hiL⟩)).f1.val =
        (succ ⟨i, hiL⟩).val := finOfNat_val (by omega)
    rw [hf0, hf1]
    by_cases hlt : i < (succ ⟨i, hiL⟩).val <;> simp [hlt]

private theorem finRange_reverse_eq_map_revFin (L : ℕ) :
    (List.finRange L).reverse = (List.finRange L).map revFin := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hiL : i < L := by simp only [List.length_reverse, List.length_finRange] at hi1; exact hi1
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_map,
      List.getElem_finRange, Fin.cast_mk, revFin]

private theorem stepBlock_arcDown {W L : ℕ} [NeZero W] (hLW : L < W)
    (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) :
    (stepBlock (arcDownMapStep (W := W)) ⟨L, hLW⟩ (permArray W L succ w orig).reverse).2 =
      arcSlice W (nextDown succ) 0 L := by
  have hmap : ∀ (xs : List (EMElem W)),
      (stepBlock (arcDownMapStep (W := W)) ⟨L, hLW⟩ xs).2 =
        xs.map fun e =>
          if e.f1.val < e.f0.val then
            mkElem W (L - 1 - e.f0.val) (L - 1 - e.f1.val) 1 0
          else mkElem W (L - 1 - e.f0.val) 0 0 0 := by
    intro xs
    induction xs with
    | nil => simp [stepBlock_nil]
    | cons x tl ih => rw [stepBlock_cons]; simp [arcDownMapStep, ih]
  rw [hmap, permArray, ← List.map_reverse, finRange_reverse_eq_map_revFin, List.map_map]
  apply List.ext_getElem
  · simp [arcSlice_length]
  · intro i hi1 hi2
    have hiL : i < L := by
      simp only [List.length_map, List.length_finRange] at hi1; exact hi1
    simp only [arcSlice_eq_map, List.getElem_map, Function.comp_apply, List.getElem_finRange,
      Fin.cast_mk, List.getElem_range, Nat.zero_add, hiL, ↓reduceDIte, arcElem_eq_match, nextDown]
    set x : Fin L := revFin ⟨i, hiL⟩
    have hf0 : (mkElem W x.val (succ x).val (w x) (orig x)).f0.val = x.val :=
      finOfNat_val (by omega)
    have hf1 : (mkElem W x.val (succ x).val (w x) (orig x)).f1.val = (succ x).val :=
      finOfNat_val (by omega)
    rw [hf0, hf1]
    have hsub : L - 1 - x.val = i := by simp only [x, revFin]; omega
    rw [hsub]
    by_cases hlt : (succ x).val < x.val
    · simp only [hlt, ↓reduceIte, revFin]
    · simp only [hlt, ↓reduceIte]

private theorem runTwoStream_tagColor {W L : ℕ} [NeZero W] (hLW : L < W)
    (isUp : Bool) (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ) (col : Fin L → Bool)
    (colList : List (EMElem W)) (hcol_len : colList.length = L)
    (hcol_val : ∀ (i : ℕ) (hi : i < L), (colList[i]'(by omega)).f1.val =
      if col ⟨i, hi⟩ then 1 else 0) :
    let act (x : Fin L) : Bool :=
      if isUp then decide (x.val < (succ x).val) else decide ((succ x).val < x.val)
    let r := runTwoStream (tagColorStep (W := W) isUp) (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (permArray W L succ w orig) colList
    r.1.1.val = ((List.finRange L).filter fun x => act x && !col x).length ∧
    r.1.2.val = ((List.finRange L).filter fun x => act x && col x).length ∧
    r.2 = (List.finRange L).map fun x =>
      mkElem W x.val (if act x then (if !col x then 1 else 2) else 0) 0 0 := by
  dsimp only
  set act : Fin L → Bool := fun x =>
    if isUp then decide (x.val < (succ x).val) else decide ((succ x).val < x.val)
  have hgen : ∀ (xs : List (Fin L)) (cs : List (EMElem W)) (c1 c2 : ℕ)
      (_hlen : xs.length = cs.length) (_hc1 : c1 + xs.length < W) (_hc2 : c2 + xs.length < W)
      (_hcs : ∀ (i : ℕ) (hi : i < xs.length),
        (cs[i]'(by omega)).f1.val = if col (xs[i]'hi) then 1 else 0),
      let r := runTwoStream (tagColorStep (W := W) isUp) (⟨c1, by omega⟩, ⟨c2, by omega⟩)
        (xs.map fun x => mkElem W x.val (succ x).val (w x) (orig x)) cs
      r.1.1.val = c1 + (xs.filter fun x => act x && !col x).length ∧
      r.1.2.val = c2 + (xs.filter fun x => act x && col x).length ∧
      r.2 = xs.map fun x =>
        mkElem W x.val (if act x then (if !col x then 1 else 2) else 0) 0 0 := by
    intro xs
    induction xs with
    | nil =>
        intro cs c1 c2 hlen _ _ _
        cases cs with
        | nil => dsimp only; simp [runTwoStream_nil_nil]
        | cons _ _ => simp at hlen
    | cons a tl ih =>
        intro cs c1 c2 hlen hc1 hc2 hcs
        cases cs with
        | nil => simp at hlen
        | cons ce ctl =>
            have hce : ce.f1.val = if col a then 1 else 0 := by
              have := hcs 0 (by simp); simpa using this
            have htl_len : tl.length = ctl.length := by simpa using hlen
            have htl_cs : ∀ (i : ℕ) (hi : i < tl.length),
                (ctl[i]'(by omega)).f1.val = if col (tl[i]'hi) then 1 else 0 := fun i hi => by
              have := hcs (i + 1) (by simp; omega); simpa using this
            have hf0 : (mkElem W a.val (succ a).val (w a) (orig a)).f0.val = a.val :=
              finOfNat_val (by omega)
            have hf1 : (mkElem W a.val (succ a).val (w a) (orig a)).f1.val = (succ a).val :=
              finOfNat_val (by omega)
            have hact_eq : (if isUp = true then decide (a.val < (succ a).val)
                else decide ((succ a).val < a.val)) = act a := rfl
            dsimp only
            have hstep_ts :
                runTwoStream (tagColorStep (W := W) isUp) (⟨c1, by omega⟩, ⟨c2, by omega⟩)
                  ((a :: tl).map fun x => mkElem W x.val (succ x).val (w x) (orig x)) (ce :: ctl) =
                let st' : Fin W × Fin W :=
                  if act a = true then
                    if col a = false then (finOfNat W (c1 + 1), ⟨c2, by omega⟩)
                    else (⟨c1, by omega⟩, finOfNat W (c2 + 1))
                  else (⟨c1, by omega⟩, ⟨c2, by omega⟩)
                let out1 := mkElem W a.val (if act a then (if !col a then 1 else 2) else 0) 0 0
                let tail := runTwoStream (tagColorStep (W := W) isUp) st'
                  (tl.map fun x => mkElem W x.val (succ x).val (w x) (orig x)) ctl
                (tail.1, out1 :: tail.2) := by
              rw [List.map_cons, runTwoStream_cons_cons]
              simp only [tagColorStep, hf0, hf1, hce, hact_eq]
              cases hact : act a
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or]
              · cases hcol_a : col a
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.not_false]
                · simp only [↓reduceIte, Bool.true_or, show (1 : ℕ) ≠ 0 by omega, Bool.not_true,
                    Bool.false_eq_true, Bool.true_eq_false]
            rw [hstep_ts]
            cases hact : act a
            · simp only [hact, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.false_and,
                List.map_cons]
              have h := ih ctl c1 c2 htl_len (by simp at hc1; omega) (by simp at hc2; omega) htl_cs
              dsimp only at h
              exact ⟨h.1, h.2.1, congrArg (mkElem W a.val 0 0 0 :: ·) h.2.2⟩
            · cases hcol_a : col a
              · have hfn : finOfNat W (c1 + 1) = ⟨c1 + 1, by simp at hc1; omega⟩ :=
                  Fin.ext (finOfNat_val (by simp at hc1; omega))
                simp only [hact, hcol_a, ↓reduceIte, hfn, List.filter_cons, Bool.true_and,
                  Bool.not_false, Bool.false_eq_true, List.length_cons, List.map_cons]
                have h := ih ctl (c1 + 1) c2 htl_len (by simp at hc1; omega)
                  (by simp at hc2; omega) htl_cs
                dsimp only at h
                exact ⟨by omega, h.2.1, congrArg (mkElem W a.val 1 0 0 :: ·) h.2.2⟩
              · have hfn : finOfNat W (c2 + 1) = ⟨c2 + 1, by simp at hc2; omega⟩ :=
                  Fin.ext (finOfNat_val (by simp at hc2; omega))
                simp only [hact, hcol_a, ↓reduceIte, hfn, List.filter_cons, Bool.true_and,
                  Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, List.length_cons,
                  List.map_cons]
                have h := ih ctl c1 (c2 + 1) htl_len (by simp at hc1; omega)
                  (by simp at hc2; omega) htl_cs
                dsimp only at h
                exact ⟨h.1, by omega, congrArg (mkElem W a.val 2 0 0 :: ·) h.2.2⟩
  simpa only [permArray, Nat.zero_add, act] using
    hgen (List.finRange L) colList 0 0 (by simp [hcol_len]) (by simp; omega) (by simp; omega)
      (fun i hi => by
        have hiL : i < L := by simp only [List.length_finRange] at hi; exact hi
        simpa [List.getElem_finRange] using hcol_val i hiL)

private theorem stepBlock_selectColor {W L : ℕ} [NeZero W] (hW3 : 3 ≤ W)
    (act col : Fin L → Bool) (chosen : Bool) :
    let chF : Fin W := ⟨if chosen then 2 else 1, by split_ifs <;> omega⟩
    (stepBlock (selectColorStep (W := W)) chF
      ((List.finRange L).map fun x =>
        mkElem W x.val (if act x then (if !col x then 1 else 2) else 0) 0 0)).2 =
      indepFlagArray W L (fun x => act x && (col x == chosen)) := by
  dsimp only
  set chF : Fin W := ⟨if chosen then 2 else 1, by split_ifs <;> omega⟩
  have hmap : ∀ (xs : List (EMElem W)),
      (stepBlock (selectColorStep (W := W)) chF xs).2 =
        xs.map fun e => mkElem W e.f0.val (if e.f1.val = chF.val then 1 else 0) 0 0 := by
    intro xs
    induction xs with
    | nil => simp [stepBlock_nil]
    | cons x tl ih => rw [stepBlock_cons]; simp [selectColorStep, ih]
  rw [hmap]
  apply List.ext_getElem
  · simp [indepFlagArray]
  · intro i hi1 hi2
    have hiL : i < L := by
      simp only [List.length_map, List.length_finRange] at hi1; exact hi1
    simp only [indepFlagArray, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hlt1 : (if act ⟨i, hiL⟩ = true then if (!col ⟨i, hiL⟩) = true then 1 else 2 else 0) < W :=
      by split_ifs <;> omega
    have hf0 : (mkElem W i
        (if act ⟨i, hiL⟩ = true then if (!col ⟨i, hiL⟩) = true then 1 else 2 else 0) 0 0).f0.val =
        (finOfNat W i).val := rfl
    have hf1 : (mkElem W i
        (if act ⟨i, hiL⟩ = true then if (!col ⟨i, hiL⟩) = true then 1 else 2 else 0) 0 0).f1.val =
        if act ⟨i, hiL⟩ = true then if (!col ⟨i, hiL⟩) = true then 1 else 2 else 0 :=
      finOfNat_val hlt1
    rw [hf0, hf1]
    have hfin0 : finOfNat W (finOfNat W i).val = finOfNat W i :=
      Fin.ext (finOfNat_val (finOfNat W i).isLt)
    cases act ⟨i, hiL⟩ <;> cases col ⟨i, hiL⟩ <;> cases chosen <;>
      simp [chF, mkElem_eq_mk, hfin0]

/-! ### Complete external-memory `L / 4` independent-set program (`emIndepSet`) -/

/-- Scratch layout (`29 * Q` blocks at `scrBase`, `Q = numBlocks B L`):
`arcBuf = scrBase`, `colBuf = scrBase + Q`, `revBuf = scrBase + 2*Q`,
`tmpBuf = scrBase + 3*Q`, `monoScr = scrBase + 4*Q` (`25 * Q` blocks). -/
private def emIndepUpBranch {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) (Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let s1 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, inB, _, scrB) := inp
      (inp, (inB, finOfNat W (numBlocks B lF.val), scrB, ())))
    |>.comp (((emScanMap hF3 (arcUpMapStep (W := W))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, _, _, scrB) := inp
      let Q := numBlocks B lF.val
      (inp, (lF, scrB, finOfNat W (scrB.val + Q), finOfNat W (scrB.val + 4 * Q))))
    |>.comp (((emMonoColor hF8).first In).comp (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In (In × (Fin W × Fin W)) :=
    EMProg.pure (fun inp : In =>
      let (lF, inB, _, scrB) := inp
      let Q := numBlocks B lF.val
      let qF := finOfNat W Q
      (inp, (inB, qF, finOfNat W (scrB.val + Q), qF, finOfNat W (scrB.val + 3 * Q),
        (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp (((emTwoStream hF4 (tagColorStep (W := W) true)).first In).comp
      (EMProg.pure fun (inp, (cnts, _)) => (inp, cnts)))
  let s4 : EMProg W M B (In × (Fin W × Fin W)) (Fin W) :=
    EMProg.pure (fun (inp, (c1, c2)) =>
      let (lF, _, outB, scrB) := inp
      let Q := numBlocks B lF.val
      let chosen := if c1.val ≤ c2.val then finOfNat W 2 else finOfNat W 1
      let best := if c1.val ≤ c2.val then c2 else c1
      (best, (finOfNat W (scrB.val + 3 * Q), finOfNat W Q, outB, chosen)))
    |>.comp (((emScanMap hF3 (selectColorStep (W := W))).first (Fin W)).comp
      (EMProg.pure fun (best, _) => best))
  s1.comp (s2.comp (s3.comp s4))

private def emIndepDownBranch {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) (Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let s0 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, inB, _, scrB) := inp
      let Q := numBlocks B lF.val
      (inp, (inB, lF, finOfNat W (scrB.val + 2 * Q))))
    |>.comp (((emReverse hF3).first In).comp (EMProg.pure fun (inp, _) => inp))
  let s1 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, _, _, scrB) := inp
      let Q := numBlocks B lF.val
      (inp, (finOfNat W (scrB.val + 2 * Q), finOfNat W Q, scrB, lF)))
    |>.comp (((emScanMap hF3 (arcDownMapStep (W := W))).first In).comp
      (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, _, _, scrB) := inp
      let Q := numBlocks B lF.val
      (inp, (lF, scrB, finOfNat W (scrB.val + Q), finOfNat W (scrB.val + 4 * Q))))
    |>.comp (((emMonoColor hF8).first In).comp (EMProg.pure fun (inp, _) => inp))
  let s2r : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      let (lF, _, _, scrB) := inp
      let Q := numBlocks B lF.val
      (inp, (finOfNat W (scrB.val + Q), lF, finOfNat W (scrB.val + 2 * Q))))
    |>.comp (((emReverse hF3).first In).comp (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In (In × (Fin W × Fin W)) :=
    EMProg.pure (fun inp : In =>
      let (lF, inB, _, scrB) := inp
      let Q := numBlocks B lF.val
      let qF := finOfNat W Q
      (inp, (inB, qF, finOfNat W (scrB.val + 2 * Q), qF, finOfNat W (scrB.val + 3 * Q),
        (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp (((emTwoStream hF4 (tagColorStep (W := W) false)).first In).comp
      (EMProg.pure fun (inp, (cnts, _)) => (inp, cnts)))
  let s4 : EMProg W M B (In × (Fin W × Fin W)) (Fin W) :=
    EMProg.pure (fun (inp, (c1, c2)) =>
      let (lF, _, outB, scrB) := inp
      let Q := numBlocks B lF.val
      let chosen := if c1.val ≤ c2.val then finOfNat W 2 else finOfNat W 1
      let best := if c1.val ≤ c2.val then c2 else c1
      (best, (finOfNat W (scrB.val + 3 * Q), finOfNat W Q, outB, chosen)))
    |>.comp (((emScanMap hF3 (selectColorStep (W := W))).first (Fin W)).comp
      (EMProg.pure fun (best, _) => best))
  s0.comp (s1.comp (s2.comp (s2r.comp (s3.comp s4))))

/-- Deterministic external-memory independent set on a fixed-point-free permutation:
input `(L, inBase, outBase, scrBase)`, returns `|I|` and writes `indepFlagArray W L inI` to
`outBase` in `≤ 80 * sortIO M B L` I/Os using `29 * numBlocks B L` scratch blocks. -/
def emIndepSet {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) (Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W
  let p0 : EMProg W M B In (In × (Fin W × Fin W × (Fin W × Fin W))) :=
    EMProg.pure fun inp : In =>
      let (lF, inB, _, _) := inp
      (inp, (inB, finOfNat W (numBlocks B lF.val), (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)))
  let p1 : EMProg W M B (In × (Fin W × Fin W × (Fin W × Fin W))) (In × (Fin W × Fin W)) :=
    (emScanFold (by omega : 0 < M / B) (dirCountStep (W := W))).first In
  let p2 : EMProg W M B (In × (Fin W × Fin W)) (In ⊕ In) :=
    EMProg.pure fun (inp, (upCnt, dnCnt)) =>
      if dnCnt.val ≤ upCnt.val then Sum.inl inp else Sum.inr inp
  p0.comp (p1.comp (p2.comp (EMProg.cond (emIndepUpBranch hF8) (emIndepDownBranch hF8))))

/-! ### Operational verification (`emIndepSet_run`) -/

private theorem filter_split_length {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x => p x && !q x).length + (l.filter fun x => p x && q x).length =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp <;> omega

private theorem filter_not_split_length {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

/-- **Operational `L / 4` Permutation Independent Set Theorem (`emIndepSet_run`)**:
Given a fixed-point-free permutation `succ : Fin L ≃ Fin L` stored as `permArray W L succ w orig`
at `inBase`, `emIndepSet` computes an independent set `inI : Fin L → Bool`
(`inI x → ¬ inI (succ x)`) of size `4 * |I| ≥ L`, writes `indepFlagArray W L inI` to `outBase`,
uses `29 * numBlocks B L` scratch blocks at `scrBase`, and incurs `≤ 80 * sortIO M B L` I/Os. -/
theorem emIndepSet_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W) {succ : Fin L ≃ Fin L}
    (hfpf : ∀ x : Fin L, succ x ≠ x) {w orig : Fin L → ℕ}
    {inBase outBase scrBase : Fin W}
    (hinW : inBase.val + numBlocks B L < W)
    (hscrW : scrBase.val + 29 * numBlocks B L < W)
    (hdisj_si : scrBase.val + 29 * numBlocks B L ≤ inBase.val ∨
      inBase.val + numBlocks B L ≤ scrBase.val)
    (hdisj_so : scrBase.val + 29 * numBlocks B L ≤ outBase.val ∨
      outBase.val + numBlocks B L ≤ scrBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B inBase.val (permArray W L succ w orig)) :
    ∃ (inI : Fin L → Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emIndepSet (W := W) (M := M) (B := B) hF8).Run
        (⟨L, hLW⟩, inBase, outBase, scrBase) cfg
        ⟨((List.finRange L).filter inI).length, by
          have := List.length_filter_le inI (List.finRange L); simp at this; omega⟩
        cfg' io ∧
      io ≤ 80 * sortIO M B L ∧
      (∀ x : Fin L, inI x = true → inI (succ x) = false) ∧
      L ≤ 4 * ((List.finRange L).filter inI).length ∧
      DiskSlice cfg'.disk B outBase.val (indepFlagArray W L inI) ∧
      (∀ a,
        (a < outBase.val ∨ outBase.val + numBlocks B L ≤ a) →
        (a < scrBase.val ∨ scrBase.val + 29 * numBlocks B L ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set Q := numBlocks B L
  have hQW : Q < W := by have := numBlocks_le_self (B := B) (N := L) hB; omega
  have hQ_le_sort : Q ≤ sortIO M B L := by
    have h1 : Q ≤ scanIO B L := numBlocks_le_scanIO B L
    have h2 : scanIO B L ≤ sortIO M B L := by
      exact scanIO_le_sortIO _ _ _
    exact h1.trans h2
  let lF : Fin W := ⟨L, hLW⟩
  let qF : Fin W := ⟨Q, hQW⟩
  let colB : Fin W := ⟨scrBase.val + Q, by omega⟩
  let revB : Fin W := ⟨scrBase.val + 2 * Q, by omega⟩
  let tmpB : Fin W := ⟨scrBase.val + 3 * Q, by omega⟩
  let monoScrB : Fin W := ⟨scrBase.val + 4 * Q, by omega⟩
  have hfn_Q : finOfNat W Q = qF := Fin.ext (finOfNat_val hQW)
  have hfn_col : finOfNat W (scrBase.val + Q) = colB := Fin.ext (finOfNat_val (by omega))
  have hfn_rev : finOfNat W (scrBase.val + 2 * Q) = revB := Fin.ext (finOfNat_val (by omega))
  have hfn_tmp : finOfNat W (scrBase.val + 3 * Q) = tmpB := Fin.ext (finOfNat_val (by omega))
  have hfn_mscr : finOfNat W (scrBase.val + 4 * Q) = monoScrB := Fin.ext (finOfNat_val (by omega))
  let inp : Fin W × Fin W × Fin W × Fin W := (lF, inBase, outBase, scrBase)
  -- Pass 1: count upward vs downward arcs
  have hplen : (permArray W L succ w orig).length = L := permArray_length W L succ w orig
  obtain ⟨frames₀, hfold₀⟩ :=
    emScanFold_run hB (by omega : 0 < M / B) (dirCountStep (W := W)) (base := inBase)
      (xs := permArray W L succ w orig) (by rw [hplen]; exact hQW)
      (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg hwf hperm
  let cfg₀ : EMConfig W (M / B) := ⟨frames₀, cfg.disk⟩
  have hwf₀ : cfg₀.WellFormed B := hfold₀.wellFormed hwf
  set rCnt := (permArray W L succ w orig).foldl (dirCountStep (W := W))
    (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  obtain ⟨hup_cnt, hdn_cnt⟩ := foldl_dirCount_spec hLW succ w orig
  have htot_cnt : rCnt.1.val + rCnt.2.val = L := by
    rw [hup_cnt, hdn_cnt]
    have hnot : (fun x : Fin L => decide (¬ x.val < (succ x).val)) =
        (fun x : Fin L => !decide (x.val < (succ x).val)) := by
      funext x; by_cases h : x.val < (succ x).val <;> simp [h]
    rw [hnot, filter_not_split_length, List.length_finRange]
  have hdn_eq_lt : (fun x : Fin L => decide (¬ x.val < (succ x).val)) =
      (fun x : Fin L => decide ((succ x).val < x.val)) := by
    funext x
    have hne : (succ x).val ≠ x.val := fun h => hfpf x (Fin.ext h)
    by_cases h : x.val < (succ x).val <;> simp [h, show (succ x).val < x.val ↔
      ¬ x.val < (succ x).val by omega]
  by_cases hdir : rCnt.2.val ≤ rCnt.1.val
  · -- UP branch: `2 * upCnt ≥ L`
    let next := nextUp succ
    let col := monoColorOf next
    obtain ⟨cfg₁, hmap₁, hds₁, hpres₁⟩ :=
      emScanMap_run hB (by omega : 3 ≤ M / B) (arcUpMapStep (W := W)) (inBase := inBase)
        (outBase := scrBase) (xs := permArray W L succ w orig) (by rw [hplen]; exact hLW)
        (by rw [hplen]; rcases hdisj_si with h | h <;> [left; right] <;> omega) () cfg₀ hwf₀ hperm
    have hwf₁ : cfg₁.WellFormed B := hmap₁.wellFormed hwf₀
    have hstep₁ := stepBlock_arcUp hLW succ w orig
    rw [hstep₁] at hds₁ hpres₁
    have harcs₁ : DiskSlice cfg₁.disk B scrBase.val (arcSlice W next 0 L) := hds₁
    obtain ⟨cfg₂, ioM, hmono₂, hioM, hcol₂, hpres₂⟩ :=
      emMonoColor_run hB hF8 (by omega : 2 ≤ W) hLW (nextUp_mono succ) (nextUp_indeg succ)
        (arcBase := scrBase) (colOutBase := colB) (scrBase := monoScrB)
        (by omega) (by dsimp only [colB]; omega) (by dsimp only [monoScrB]; omega)
        (Or.inr (by dsimp only [colB]; omega))
        (Or.inr (by dsimp only [monoScrB]; omega))
        (Or.inr (by dsimp only [monoScrB, colB]; omega))
        hwf₁ harcs₁
    have hwf₂ : cfg₂.WellFormed B := hmono₂.wellFormed hwf₁
    have hperm₂ : DiskSlice cfg₂.disk B inBase.val (permArray W L succ w orig) :=
      hperm.frame_unchanged fun t ht => by
        rw [hplen] at ht
        rw [hpres₂ _ (by dsimp only [colB]; rcases hdisj_si with h | h <;> [right; left] <;> omega)
            (by dsimp only [monoScrB]; rcases hdisj_si with h | h <;> [right; left] <;> omega),
          hpres₁ _ (by
            rw [arcSlice_length]; rcases hdisj_si with h | h <;> [right; left] <;> omega)]
    have hclen₂ : (colorSlice W next 0 L).length = L := colorSlice_length W next 0 L
    obtain ⟨cfg₃, hts₃, hds₃, hpres₃⟩ :=
      emTwoStream_run hB (by omega : 4 ≤ M / B) (tagColorStep (W := W) true)
        (baseL := inBase) (baseR := colB) (outBase := tmpB)
        (xs := permArray W L succ w orig) (ys := colorSlice W next 0 L)
        (by rw [hplen, hclen₂]; omega)
        (by rw [hplen, hclen₂]; dsimp only [tmpB]
            have hnb2 : numBlocks B (L + L) ≤ 2 * Q := by
              have hle : L + L ≤ (2 * Q) * B := by
                have := le_numBlocks_mul (B := B) (N := L) hB; nlinarith
              exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
            rcases hdisj_si with h | h <;> [left; right] <;> omega)
        (Or.inr (by rw [hclen₂]; dsimp only [colB, tmpB]; omega))
        (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₂ hwf₂ hperm₂ hcol₂
    have hwf₃ : cfg₃.WellFormed B := hts₃.wellFormed hwf₂
    have hts_spec := runTwoStream_tagColor hLW true succ w orig col
      (colorSlice W next 0 L) hclen₂ (fun i hi => by
        simp only [colorSlice_eq_map, List.getElem_map, List.getElem_range, Nat.zero_add, hi,
          ↓reduceDIte, colorElem_eq_mkElem, mkElem_f1, col]
        by_cases hmc : monoColorOf next ⟨i, hi⟩ = true
        · simp only [hmc, Bool.cond_true, ↓reduceIte]; exact finOfNat_val (by omega)
        · simp only [Bool.eq_false_iff.mpr hmc, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
          exact finOfNat_val (by omega))
    set rTag := runTwoStream (tagColorStep (W := W) true) (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (permArray W L succ w orig) (colorSlice W next 0 L)
    obtain ⟨hc1_eq, hc2_eq, hout_tag⟩ := hts_spec
    let chosen : Bool := decide (rTag.1.1.val ≤ rTag.1.2.val)
    let chF : Fin W := ⟨if chosen then 2 else 1, by split_ifs <;> omega⟩
    have hfn_ch : (if rTag.1.1.val ≤ rTag.1.2.val then finOfNat W 2 else finOfNat W 1) = chF := by
      by_cases h : rTag.1.1.val ≤ rTag.1.2.val
      · simp only [chF, chosen, h, ↓reduceIte, decide_true]; exact Fin.ext (finOfNat_val (by omega))
      · simp only [chF, chosen, h, ↓reduceIte, decide_false, Bool.false_eq_true]
        exact Fin.ext (finOfNat_val (by omega))
    let inI : Fin L → Bool := fun x => decide (x.val < (succ x).val) && (col x == chosen)
    have hlen_tag : rTag.2.length = L := by rw [hout_tag]; simp
    obtain ⟨cfg₄, hmap₄, hds₄, hpres₄⟩ :=
      emScanMap_run hB (by omega : 3 ≤ M / B) (selectColorStep (W := W)) (inBase := tmpB)
        (outBase := outBase) (xs := rTag.2) (by rw [hlen_tag]; exact hLW)
        (by
          rw [hlen_tag]; dsimp only [tmpB]
          rcases hdisj_so with h | h <;> [right; left] <;> omega)
        chF cfg₃ hwf₃ hds₃
    have hstep₄ : (stepBlock (selectColorStep (W := W)) chF rTag.2).2 = indepFlagArray W L inI := by
      rw [hout_tag]; exact stepBlock_selectColor hW3 _ col chosen
    rw [hstep₄] at hds₄ hpres₄
    have hcard_eq : (if rTag.1.1.val ≤ rTag.1.2.val then rTag.1.2 else rTag.1.1).val =
        ((List.finRange L).filter inI).length := by
      dsimp only [inI, chosen]
      by_cases h : rTag.1.1.val ≤ rTag.1.2.val
      · simp only [h, ↓reduceIte, decide_true]; rw [hc2_eq]
        exact congrArg List.length (List.filter_congr fun x _ => by cases col x <;> simp)
      · simp only [h, ↓reduceIte, decide_false]; rw [hc1_eq]
        exact congrArg List.length (List.filter_congr fun x _ => by cases col x <;> simp)
    have hcard_ge : L ≤ 4 * ((List.finRange L).filter inI).length := by
      rw [← hcard_eq]
      have hsum : rTag.1.1.val + rTag.1.2.val = rCnt.1.val := by
        rw [hc1_eq, hc2_eq, hup_cnt]
        exact filter_split_length (List.finRange L) (fun x => decide (x.val < (succ x).val)) col
      split_ifs <;> omega
    have hindep : ∀ x : Fin L, inI x = true → inI (succ x) = false := by
      intro x hx
      by_contra hne
      have hsx : inI (succ x) = true := Bool.eq_true_of_not_eq_false hne
      simp only [inI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx hsx
      have hnext_x : next x = some (succ x) := by simp [next, nextUp, hx.1]
      have hcol_sx : col (succ x) = !(col x) :=
        monoColorOf_of_next (nextUp_mono succ) (nextUp_indeg succ) hnext_x
      rw [hx.2, hsx.2] at hcol_sx
      cases chosen <;> simp at hcol_sx
    have hio_le : Q + (Q + Q + (ioM + (Q + Q + Q + (Q + Q)))) ≤ 80 * sortIO M B L := by omega
    refine ⟨inI, cfg₄, Q + (Q + Q + (ioM + (Q + Q + Q + (Q + Q)))), ?_, hio_le, hindep, hcard_ge,
      hds₄, fun a ha1 ha2 => ?_⟩
    · dsimp only [emIndepSet]
      rw [← Nat.zero_add (Q + _)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      dsimp only; rw [hfn_Q]
      refine EMProg.run_comp hwf (EMProg.run_first _ (by simpa only [hplen] using hfold₀)) ?_
      rw [← Nat.zero_add (Q + Q + _)]
      refine EMProg.run_comp hwf₀ (EMProg.run_pure _ _ cfg₀) ?_
      simp only [show rCnt.2.val ≤ rCnt.1.val from hdir, ↓reduceIte]
      apply EMProg.run_cond_inl
      dsimp only [emIndepUpBranch]
      refine EMProg.run_comp (c := inp) (cfg₁ := cfg₁) hwf₀ ?_ ?_
      · rw [← Nat.zero_add (Q + Q)]
        refine EMProg.run_comp hwf₀ (EMProg.run_pure _ _ cfg₀) ?_
        dsimp only [inp]; rw [hfn_Q, ← Nat.add_zero (Q + Q)]
        refine EMProg.run_comp hwf₀
          (EMProg.run_first _ (by simpa only [hplen, hstep₁, arcSlice_length] using hmap₁))
          (EMProg.run_pure _ _ cfg₁)
      · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₂) hwf₁ ?_ ?_
        · rw [← Nat.zero_add ioM]
          refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
          dsimp only [inp]; rw [hfn_col, hfn_mscr, ← Nat.add_zero ioM]
          exact EMProg.run_comp hwf₁ (EMProg.run_first _ hmono₂) (EMProg.run_pure _ _ cfg₂)
        · refine EMProg.run_comp (c := (inp, rTag.1)) (cfg₁ := cfg₃) hwf₂ ?_ ?_
          · rw [← Nat.zero_add (Q + Q + Q)]
            refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
            dsimp only [inp]; rw [hfn_Q, hfn_col, hfn_tmp, ← Nat.add_zero (Q + Q + Q)]
            have hts₃' : (emTwoStream (by omega : 4 ≤ M / B) (tagColorStep (W := W) true)).Run
                (inBase, qF, colB, qF, tmpB, (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)) cfg₂
                (rTag.1, ⟨L, hLW⟩) cfg₃ (Q + Q + Q) := by
              have hlen2 : (runTwoStream (tagColorStep (W := W) true)
                  (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) (permArray W L succ w orig)
                  (colorSlice W next 0 L)).2.length = L := hlen_tag
              simpa only [hplen, hclen₂, hlen2, qF, Q] using hts₃
            exact EMProg.run_comp hwf₂ (EMProg.run_first _ hts₃') (EMProg.run_pure _ _ cfg₃)
          · rw [← Nat.zero_add (Q + Q)]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            dsimp only [inp]; rw [hfn_tmp, hfn_Q, hfn_ch, ← Nat.add_zero (Q + Q)]
            refine EMProg.run_comp hwf₃
              (EMProg.run_first _ (by simpa only [hlen_tag, hstep₄,
                indepFlagArray_length] using hmap₄))
              ?_
            have hbest_eq : (if rTag.1.1.val ≤ rTag.1.2.val then rTag.1.2 else rTag.1.1) =
                ⟨((List.finRange L).filter inI).length, by
                  have := List.length_filter_le inI (List.finRange L); simp at this; omega⟩ :=
              Fin.ext hcard_eq
            rw [← hbest_eq]
            exact EMProg.run_pure _ _ cfg₄
    · rw [hpres₄ a (by rw [indepFlagArray_length]; exact ha1),
        hpres₃ a (by
          rw [hlen_tag]; dsimp only [tmpB]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpres₂ a (by dsimp only [colB]; rcases ha2 with h | h <;> [left; right] <;> omega)
          (by dsimp only [monoScrB]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpres₁ a (by rw [arcSlice_length]; rcases ha2 with h | h <;> [left; right] <;> omega)]
  · -- DOWN branch: `2 * downCnt ≥ L`
    let next := nextDown succ
    let col := monoColorOf next
    obtain ⟨cfgR, hrev₀, hdsR, hpresR⟩ :=
      emReverse_run hB (by omega : 3 ≤ M / B) (inBase := inBase) (len := lF) (outBase := revB)
        (xs := permArray W L succ w orig) (by rw [hplen]; exact hLW) (by rw [hplen])
        (by rw [hplen]; dsimp only [revB]; rcases hdisj_si with h | h <;> [left; right] <;> omega)
        hwf₀ hperm
    have hwfR : cfgR.WellFormed B := hrev₀.wellFormed hwf₀
    have hplenR : (permArray W L succ w orig).reverse.length = L := by simp [hplen]
    obtain ⟨cfg₁, hmap₁, hds₁, hpres₁⟩ :=
      emScanMap_run hB (by omega : 3 ≤ M / B) (arcDownMapStep (W := W)) (inBase := revB)
        (outBase := scrBase) (xs := (permArray W L succ w orig).reverse)
        (by rw [hplenR]; exact hLW) (Or.inl (by rw [hplenR]; dsimp only [revB]; omega))
        lF cfgR hwfR hdsR
    have hwf₁ : cfg₁.WellFormed B := hmap₁.wellFormed hwfR
    have hstep₁ := stepBlock_arcDown hLW succ w orig
    rw [hstep₁] at hds₁ hpres₁
    have harcs₁ : DiskSlice cfg₁.disk B scrBase.val (arcSlice W next 0 L) := hds₁
    obtain ⟨cfg₂, ioM, hmono₂, hioM, hcol₂, hpres₂⟩ :=
      emMonoColor_run hB hF8 (by omega : 2 ≤ W) hLW (nextDown_mono succ) (nextDown_indeg succ)
        (arcBase := scrBase) (colOutBase := colB) (scrBase := monoScrB)
        (by omega) (by dsimp only [colB]; omega) (by dsimp only [monoScrB]; omega)
        (Or.inr (by dsimp only [colB]; omega))
        (Or.inr (by dsimp only [monoScrB]; omega))
        (Or.inr (by dsimp only [monoScrB, colB]; omega))
        hwf₁ harcs₁
    have hwf₂ : cfg₂.WellFormed B := hmono₂.wellFormed hwf₁
    have hclen₂ : (colorSlice W next 0 L).length = L := colorSlice_length W next 0 L
    obtain ⟨cfg₂r, hrev₂, hds₂r, hpres₂r⟩ :=
      emReverse_run hB (by omega : 3 ≤ M / B) (inBase := colB) (len := lF) (outBase := revB)
        (xs := colorSlice W next 0 L) (by rw [hclen₂]; exact hLW) (by rw [hclen₂])
        (Or.inr (by rw [hclen₂]; dsimp only [colB, revB]; omega)) hwf₂ hcol₂
    have hwf₂r : cfg₂r.WellFormed B := hrev₂.wellFormed hwf₂
    have hperm₂r : DiskSlice cfg₂r.disk B inBase.val (permArray W L succ w orig) :=
      hperm.frame_unchanged fun t ht => by
        rw [hplen] at ht
        rw [hpres₂r _ (by
            rw [hclen₂]; dsimp only [revB]; rcases hdisj_si with h | h <;> [right; left] <;> omega),
          hpres₂ _ (by dsimp only [colB]; rcases hdisj_si with h | h <;> [right; left] <;> omega)
            (by dsimp only [monoScrB]; rcases hdisj_si with h | h <;> [right; left] <;> omega),
          hpres₁ _ (by
            rw [arcSlice_length]; rcases hdisj_si with h | h <;> [right; left] <;> omega),
          hpresR _ (by
            rw [hplen]; dsimp only [revB]; rcases hdisj_si with h | h <;> [right; left] <;> omega)]
    have hclen₂r : (colorSlice W next 0 L).reverse.length = L := by simp [hclen₂]
    obtain ⟨cfg₃, hts₃, hds₃, hpres₃⟩ :=
      emTwoStream_run hB (by omega : 4 ≤ M / B) (tagColorStep (W := W) false)
        (baseL := inBase) (baseR := revB) (outBase := tmpB)
        (xs := permArray W L succ w orig) (ys := (colorSlice W next 0 L).reverse)
        (by rw [hplen, hclen₂r]; omega)
        (by rw [hplen, hclen₂r]; dsimp only [tmpB]
            have hnb2 : numBlocks B (L + L) ≤ 2 * Q := by
              have hle : L + L ≤ (2 * Q) * B := by
                have := le_numBlocks_mul (B := B) (N := L) hB; nlinarith
              exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
            rcases hdisj_si with h | h <;> [left; right] <;> omega)
        (Or.inr (by rw [hclen₂r]; dsimp only [revB, tmpB]; omega))
        (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₂r hwf₂r hperm₂r hds₂r
    have hwf₃ : cfg₃.WellFormed B := hts₃.wellFormed hwf₂r
    let colRev : Fin L → Bool := fun x => col (revFin x)
    have hts_spec := runTwoStream_tagColor hLW false succ w orig colRev
      (colorSlice W next 0 L).reverse hclen₂r (fun i hi => by
        have hidx : L - 1 - i < L := by omega
        simp only [colorSlice_eq_map, List.getElem_reverse, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range, Nat.zero_add, hidx, ↓reduceDIte,
          colorElem_eq_mkElem, mkElem_f1,
          colRev, col, revFin]
        by_cases hmc : monoColorOf next ⟨L - 1 - i, hidx⟩ = true
        · simp only [hmc, Bool.cond_true, ↓reduceIte]; exact finOfNat_val (by omega)
        · simp only [Bool.eq_false_iff.mpr hmc, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
          exact finOfNat_val (by omega))
    set rTag := runTwoStream (tagColorStep (W := W) false) (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (permArray W L succ w orig) (colorSlice W next 0 L).reverse
    obtain ⟨hc1_eq, hc2_eq, hout_tag⟩ := hts_spec
    let chosen : Bool := decide (rTag.1.1.val ≤ rTag.1.2.val)
    let chF : Fin W := ⟨if chosen then 2 else 1, by split_ifs <;> omega⟩
    have hfn_ch : (if rTag.1.1.val ≤ rTag.1.2.val then finOfNat W 2 else finOfNat W 1) = chF := by
      by_cases h : rTag.1.1.val ≤ rTag.1.2.val
      · simp only [chF, chosen, h, ↓reduceIte, decide_true]; exact Fin.ext (finOfNat_val (by omega))
      · simp only [chF, chosen, h, ↓reduceIte, decide_false, Bool.false_eq_true]
        exact Fin.ext (finOfNat_val (by omega))
    let inI : Fin L → Bool := fun x => decide ((succ x).val < x.val) && (colRev x == chosen)
    have hlen_tag : rTag.2.length = L := by rw [hout_tag]; simp
    obtain ⟨cfg₄, hmap₄, hds₄, hpres₄⟩ :=
      emScanMap_run hB (by omega : 3 ≤ M / B) (selectColorStep (W := W)) (inBase := tmpB)
        (outBase := outBase) (xs := rTag.2) (by rw [hlen_tag]; exact hLW)
        (by
          rw [hlen_tag]; dsimp only [tmpB]
          rcases hdisj_so with h | h <;> [right; left] <;> omega)
        chF cfg₃ hwf₃ hds₃
    have hstep₄ : (stepBlock (selectColorStep (W := W)) chF rTag.2).2 = indepFlagArray W L inI := by
      rw [hout_tag]; exact stepBlock_selectColor hW3 _ colRev chosen
    rw [hstep₄] at hds₄ hpres₄
    have hcard_eq : (if rTag.1.1.val ≤ rTag.1.2.val then rTag.1.2 else rTag.1.1).val =
        ((List.finRange L).filter inI).length := by
      dsimp only [inI, chosen]
      by_cases h : rTag.1.1.val ≤ rTag.1.2.val
      · simp only [h, ↓reduceIte, decide_true]; rw [hc2_eq]
        exact congrArg List.length (List.filter_congr fun x _ => by cases colRev x <;> simp)
      · simp only [h, ↓reduceIte, decide_false]; rw [hc1_eq]
        exact congrArg List.length (List.filter_congr fun x _ => by cases colRev x <;> simp)
    have hcard_ge : L ≤ 4 * ((List.finRange L).filter inI).length := by
      rw [← hcard_eq]
      have hsum : rTag.1.1.val + rTag.1.2.val = rCnt.2.val := by
        rw [hc1_eq, hc2_eq, hdn_cnt, hdn_eq_lt]
        exact filter_split_length (List.finRange L) (fun x => decide ((succ x).val < x.val)) colRev
      split_ifs <;> omega
    have hindep : ∀ x : Fin L, inI x = true → inI (succ x) = false := by
      intro x hx
      by_contra hne
      have hsx : inI (succ x) = true := Bool.eq_true_of_not_eq_false hne
      simp only [inI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx hsx
      have hnext_x : next (revFin x) = some (revFin (succ x)) := by
        simp [next, nextDown, revFin_invol, hx.1]
      have hcol_sx : col (revFin (succ x)) = !(col (revFin x)) :=
        monoColorOf_of_next (nextDown_mono succ) (nextDown_indeg succ) hnext_x
      change colRev (succ x) = !(colRev x) at hcol_sx
      rw [hx.2, hsx.2] at hcol_sx
      cases chosen <;> simp at hcol_sx
    have hio_le :
        Q + (2 * Q + (Q + Q + (ioM + (2 * Q + (Q + Q + Q + (Q + Q)))))) ≤ 80 * sortIO M B L := by
      omega
    refine ⟨inI, cfg₄, Q + (2 * Q + (Q + Q + (ioM + (2 * Q + (Q + Q + Q + (Q + Q)))))), ?_, hio_le,
      hindep, hcard_ge, hds₄, fun a ha1 ha2 => ?_⟩
    · dsimp only [emIndepSet]
      rw [← Nat.zero_add (Q + _)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      dsimp only; rw [hfn_Q]
      refine EMProg.run_comp hwf (EMProg.run_first _ (by simpa only [hplen] using hfold₀)) ?_
      rw [← Nat.zero_add (2 * Q + _)]
      refine EMProg.run_comp hwf₀ (EMProg.run_pure _ _ cfg₀) ?_
      simp only [show ¬ (rCnt.2.val ≤ rCnt.1.val) from hdir, ↓reduceIte]
      apply EMProg.run_cond_inr
      dsimp only [emIndepDownBranch]
      refine EMProg.run_comp (c := inp) (cfg₁ := cfgR) hwf₀ ?_ ?_
      · rw [← Nat.zero_add (2 * Q)]
        refine EMProg.run_comp hwf₀ (EMProg.run_pure _ _ cfg₀) ?_
        dsimp only [inp]; rw [hfn_rev, ← Nat.add_zero (2 * Q)]
        exact EMProg.run_comp hwf₀ (EMProg.run_first _ (by simpa only [hplen] using hrev₀))
          (EMProg.run_pure _ _ cfgR)
      · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₁) hwfR ?_ ?_
        · rw [← Nat.zero_add (Q + Q)]
          refine EMProg.run_comp hwfR (EMProg.run_pure _ _ cfgR) ?_
          dsimp only [inp]; rw [hfn_rev, hfn_Q, ← Nat.add_zero (Q + Q)]
          refine EMProg.run_comp hwfR
            (EMProg.run_first _
              (by simpa only [hplenR, lF, hstep₁, arcSlice_length, qF, Q] using hmap₁))
            (EMProg.run_pure _ _ cfg₁)
        · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₂) hwf₁ ?_ ?_
          · rw [← Nat.zero_add ioM]
            refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
            dsimp only [inp]; rw [hfn_col, hfn_mscr, ← Nat.add_zero ioM]
            exact EMProg.run_comp hwf₁ (EMProg.run_first _ hmono₂) (EMProg.run_pure _ _ cfg₂)
          · refine EMProg.run_comp (c := inp) (cfg₁ := cfg₂r) hwf₂ ?_ ?_
            · rw [← Nat.zero_add (2 * Q)]
              refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
              dsimp only [inp]; rw [hfn_col, hfn_rev, ← Nat.add_zero (2 * Q)]
              exact EMProg.run_comp hwf₂ (EMProg.run_first _ (by simpa only [hclen₂] using hrev₂))
                (EMProg.run_pure _ _ cfg₂r)
            · refine EMProg.run_comp (c := (inp, rTag.1)) (cfg₁ := cfg₃) hwf₂r ?_ ?_
              · rw [← Nat.zero_add (Q + Q + Q)]
                refine EMProg.run_comp hwf₂r (EMProg.run_pure _ _ cfg₂r) ?_
                dsimp only [inp]; rw [hfn_Q, hfn_rev, hfn_tmp, ← Nat.add_zero (Q + Q + Q)]
                have hts₃' : (emTwoStream (by omega : 4 ≤ M / B)
                    (tagColorStep (W := W) false)).Run
                    (inBase, qF, revB, qF, tmpB, (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)) cfg₂r
                    (rTag.1, ⟨L, hLW⟩) cfg₃ (Q + Q + Q) := by
                  have hlen2 : (runTwoStream (tagColorStep (W := W) false)
                      (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) (permArray W L succ w orig)
                      (colorSlice W next 0 L).reverse).2.length = L := hlen_tag
                  simpa only [hplen, hclen₂r, hlen2, qF, Q] using hts₃
                exact EMProg.run_comp hwf₂r (EMProg.run_first _ hts₃') (EMProg.run_pure _ _ cfg₃)
              · rw [← Nat.zero_add (Q + Q)]
                refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
                dsimp only [inp]; rw [hfn_tmp, hfn_Q, hfn_ch, ← Nat.add_zero (Q + Q)]
                refine EMProg.run_comp hwf₃
                  (EMProg.run_first _
                    (by simpa only [hlen_tag, hstep₄, indepFlagArray_length] using hmap₄)) ?_
                have hbest_eq : (if rTag.1.1.val ≤ rTag.1.2.val then rTag.1.2 else rTag.1.1) =
                    ⟨((List.finRange L).filter inI).length, by
                      have := List.length_filter_le inI (List.finRange L); simp at this; omega⟩ :=
                  Fin.ext hcard_eq
                rw [← hbest_eq]
                exact EMProg.run_pure _ _ cfg₄
    · rw [hpres₄ a (by rw [indepFlagArray_length]; exact ha1),
        hpres₃ a (by
          rw [hlen_tag]; dsimp only [tmpB]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpres₂r a (by
          rw [hclen₂]; dsimp only [revB]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpres₂ a (by dsimp only [colB]; rcases ha2 with h | h <;> [left; right] <;> omega)
          (by dsimp only [monoScrB]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpres₁ a (by rw [arcSlice_length]; rcases ha2 with h | h <;> [left; right] <;> omega),
        hpresR a (by
          rw [hplen]; dsimp only [revB]; rcases ha2 with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
