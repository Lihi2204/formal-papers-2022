module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.RevResToGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-Box Collapse Theorems (`PLS ∩ PPADS ⊆ SOPL`, `PLS ∩ PPAD ⊆ EOPL`, Section 8)

Formalizes the two black-box collapse theorems of Section 8 (`main.tex:1801-1811`):
- `theorem_collapse_sod_sol`: a depth-`d₁` `SoD_{s₁}` pointer formulation and a depth-`d₂`
  `SoL_{s₂}` pointer formulation of `R` combine via the path-pigeonhole gadget into a depth-`O(d)`
  `SoPL_{s^3}` pointer formulation of `R` (`s = max s₁ s₂`, `d = max d₁ d₂`).
- `theorem_collapse_sopl_eol`: a depth-`d₁` `SoPL_{L₁}` pointer formulation and a depth-`d₂`
  `EoL_{s₂}` pointer formulation combine into a depth-`O(d₁ + d₂)` `EoPL_L` pointer formulation
  (`L = 1 + s₂ * L₁ * (L₁ + 2)`).
- `theorem_collapse_sod_eol`: combining the two yields a depth-`O(d)` `EoPL_{s^{O(1)}}` pointer
  formulation from `SoD_{s₁}` and `EoL_{s₂}` formulations.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Local decision-tree helpers for line and grid formulations -/

/-- Test whether vertex `v` has an active outgoing edge (`lineHasOut`) in a `LinePtrFormulation`,
returning `some w` on an active edge `v → w` and `none` otherwise. -/
@[expose] public def dtLineOut {ι : Type*} {L : ℕ}
    (succ pred : Fin L → DecisionTree ι (Fin L)) (v : Fin L) : DecisionTree ι (Option (Fin L)) :=
  (succ v).bind fun w =>
    if w.val = 0 then DecisionTree.leaf none
    else (pred w).map fun pw => if pw = v then some w else none

public theorem depth_dtLineOut_le {ι : Type*} {L d : ℕ}
    {succ pred : Fin L → DecisionTree ι (Fin L)}
    (hs : ∀ u, (succ u).depth ≤ d) (hp : ∀ u, (pred u).depth ≤ d) (v : Fin L) :
    (dtLineOut succ pred v).depth ≤ 2 * d := by
  unfold dtLineOut
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun w => ?_) (by have := hs v; omega)
  split_ifs
  · simp [DecisionTree.depth_leaf]
  · rw [DecisionTree.depth_map]; exact hp w

public theorem eval_dtLineOut_eq_some {ι : Type*} {L : ℕ}
    {succ pred : Fin L → DecisionTree ι (Fin L)} (x : ι → Bool) (v w : Fin L) :
    (dtLineOut succ pred v).eval x = some w ↔
      w = (succ v).eval x ∧ w.val ≠ 0 ∧ (pred w).eval x = v := by
  unfold dtLineOut
  rw [DecisionTree.eval_bind]
  by_cases hw0 : ((succ v).eval x).val = 0
  · simp only [hw0, ↓reduceIte, DecisionTree.eval_leaf, reduceCtorEq, false_iff]
    rintro ⟨rfl, hne, _⟩; exact hne hw0
  · simp only [hw0, ↓reduceIte, DecisionTree.eval_map]
    split_ifs with hpw
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hw0, hpw⟩
      · rintro ⟨rfl, _, _⟩; rfl
    · simp only [false_iff]
      rintro ⟨rfl, _, h⟩; exact hpw h

/-- Test whether vertex `v` has an active incoming edge (`lineHasIn`) in a `LinePtrFormulation`,
returning `some u` on an active edge `u → v` and `none` otherwise. -/
@[expose] public def dtLineIn {ι : Type*} {L : ℕ}
    (succ pred : Fin L → DecisionTree ι (Fin L)) (v : Fin L) : DecisionTree ι (Option (Fin L)) :=
  if v.val = 0 then DecisionTree.leaf none
  else (pred v).bind fun u => (succ u).map fun su => if su = v then some u else none

public theorem depth_dtLineIn_le {ι : Type*} {L d : ℕ}
    {succ pred : Fin L → DecisionTree ι (Fin L)}
    (hs : ∀ u, (succ u).depth ≤ d) (hp : ∀ u, (pred u).depth ≤ d) (v : Fin L) :
    (dtLineIn succ pred v).depth ≤ 2 * d := by
  unfold dtLineIn
  split_ifs
  · simp [DecisionTree.depth_leaf]
  · refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun u => ?_) (by have := hp v; omega)
    rw [DecisionTree.depth_map]; exact hs u

public theorem eval_dtLineIn_eq_some {ι : Type*} {L : ℕ}
    {succ pred : Fin L → DecisionTree ι (Fin L)} (x : ι → Bool) (v u : Fin L) :
    (dtLineIn succ pred v).eval x = some u ↔
      v.val ≠ 0 ∧ u = (pred v).eval x ∧ (succ u).eval x = v := by
  unfold dtLineIn
  by_cases hv0 : v.val = 0
  · simp only [hv0, ↓reduceIte, DecisionTree.eval_leaf, reduceCtorEq, false_iff]
    rintro ⟨hne, _, _⟩; exact hne rfl
  · simp only [hv0, ↓reduceIte, DecisionTree.eval_bind, DecisionTree.eval_map]
    split_ifs with hsu
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hv0, rfl, hsu⟩
      · rintro ⟨_, rfl, _⟩; rfl
    · simp only [false_iff]
      rintro ⟨_, rfl, h⟩; exact hsu h

/-- Test whether grid node `u` is active in a `GridPtrFormulation`, returning `some k` on an active
matched edge `u → (u.1 + 1, k)` (or `some k` on the last row when `succ u = some k`). -/
@[expose] public def dtGridAct {ι : Type*} {L : ℕ}
    (succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L)))
    (u : Fin L × Fin L) : DecisionTree ι (Option (Fin L)) :=
  (succ u).bind fun opt =>
    match opt with
    | none => DecisionTree.leaf none
    | some k =>
      if h : u.1.val + 1 < L then
        (pred (⟨u.1.val + 1, h⟩, k)).map fun p => if p = some u.2 then some k else none
      else DecisionTree.leaf (some k)

public theorem depth_dtGridAct_le {ι : Type*} {L d : ℕ}
    {succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L))}
    (hs : ∀ v, (succ v).depth ≤ d) (hp : ∀ v, (pred v).depth ≤ d) (u : Fin L × Fin L) :
    (dtGridAct succ pred u).depth ≤ 2 * d := by
  unfold dtGridAct
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun opt => ?_) (by have := hs u; omega)
  cases opt with
  | none => simp [DecisionTree.depth_leaf]
  | some k =>
    split_ifs with h
    · rw [DecisionTree.depth_map]; exact hp _
    · simp [DecisionTree.depth_leaf]

public theorem eval_dtGridAct_eq_some {ι : Type*} {L : ℕ}
    {succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L))}
    (x : ι → Bool) (u : Fin L × Fin L) (k : Fin L) :
    (dtGridAct succ pred u).eval x = some k ↔
      (succ u).eval x = some k ∧
        ∀ h : u.1.val + 1 < L, (pred (⟨u.1.val + 1, h⟩, k)).eval x = some u.2 := by
  unfold dtGridAct
  rw [DecisionTree.eval_bind]
  cases hs : (succ u).eval x with
  | none => simp [DecisionTree.eval_leaf]
  | some k' =>
    dsimp only
    by_cases h : u.1.val + 1 < L
    · rw [dite_eq_left h, DecisionTree.eval_map]
      split_ifs with hp
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, fun _ => hp⟩
        · rintro ⟨hk, _⟩; exact hk
      · simp only [false_iff]
        rintro ⟨hk, h'⟩; cases Option.some.inj hk; exact hp (h' h)
    · rw [dite_eq_right h, DecisionTree.eval_leaf]
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, fun h' => (h h').elim⟩
      · rintro ⟨hk, _⟩; exact hk

/-- Test whether grid node `u` has an active matched predecessor `(u.1 - 1, a)`, returning `some a`
if so and `none` otherwise. -/
@[expose] public def dtGridPredAct {ι : Type*} {L : ℕ}
    (succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L)))
    (u : Fin L × Fin L) : DecisionTree ι (Option (Fin L)) :=
  if h : 0 < u.1.val then
    (pred u).bind fun opt =>
      match opt with
      | none => DecisionTree.leaf none
      | some a =>
        (succ (⟨u.1.val - 1, by omega⟩, a)).map fun s => if s = some u.2 then some a else none
  else DecisionTree.leaf none

public theorem depth_dtGridPredAct_le {ι : Type*} {L d : ℕ}
    {succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L))}
    (hs : ∀ v, (succ v).depth ≤ d) (hp : ∀ v, (pred v).depth ≤ d) (u : Fin L × Fin L) :
    (dtGridPredAct succ pred u).depth ≤ 2 * d := by
  unfold dtGridPredAct
  split_ifs with h
  · refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun opt => ?_) (by have := hp u; omega)
    cases opt with
    | none => simp [DecisionTree.depth_leaf]
    | some a => rw [DecisionTree.depth_map]; exact hs _
  · simp [DecisionTree.depth_leaf]

public theorem eval_dtGridPredAct_eq_some {ι : Type*} {L : ℕ}
    {succ pred : Fin L × Fin L → DecisionTree ι (Option (Fin L))}
    (x : ι → Bool) (u : Fin L × Fin L) (a : Fin L) :
    (dtGridPredAct succ pred u).eval x = some a ↔
      ∃ h : 0 < u.1.val,
        (pred u).eval x = some a ∧ (succ (⟨u.1.val - 1, by omega⟩, a)).eval x = some u.2 := by
  unfold dtGridPredAct
  by_cases h : 0 < u.1.val
  · rw [dite_eq_left h, DecisionTree.eval_bind]
    cases hp : (pred u).eval x with
    | none => simp [DecisionTree.eval_leaf]
    | some a' =>
      dsimp only
      rw [DecisionTree.eval_map]
      split_ifs with hs
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨h, rfl, hs⟩
        · rintro ⟨_, ha, _⟩; exact ha
      · simp only [false_iff]
        rintro ⟨_, ha, hs'⟩; cases Option.some.inj ha; exact hs hs'
  · rw [dite_eq_right h, DecisionTree.eval_leaf]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h', _, _⟩; exact h h'

/-! ## Black-box collapse 1: `SoD_{s₁} + SoL_{s₂} → SoPL_{s^3}` (`main.tex:1801-1805`) -/

/-- **Black-box `PLS ∩ PPADS ⊆ SOPL` (`main.tex:1801-1805`)**: Given a depth-`d₁` `SoD_{s₁}`
pointer formulation and a depth-`d₂` `SoL_{s₂}` pointer formulation of `R`, there is a
depth-`6 * max d₁ d₂` `SoPL_{s^3}` pointer formulation of `R` (`s = max s₁ s₂`). -/
public theorem theorem_collapse_sod_sol {ι O : Type*} {R : TotalSearchProblem ι O}
    {s₁ s₂ d₁ d₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (F₁ : SoDPtrFormulation R s₁) (F₂ : LinePtrFormulation R s₂ false)
    (hd₁ : F₁.HasDepth d₁) (hd₂ : F₂.HasDepth d₂) :
    let s := max s₁ s₂
    have : NeZero (s ^ 3) := ⟨by
      have h1 : 0 < s₁ := Nat.pos_of_ne_zero (NeZero.ne s₁)
      have hs : 0 < s := lt_of_lt_of_le h1 (le_max_left s₁ s₂)
      exact Nat.ne_of_gt (pow_pos hs 3)⟩
    ∃ F : GridPtrFormulation R (s ^ 3) false, F.HasDepth (6 * max d₁ d₂) := by
  intro s
  have hs₁_pos : 0 < s₁ := Nat.pos_of_ne_zero (NeZero.ne s₁)
  have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero (NeZero.ne s₂)
  have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos (le_max_left s₁ s₂)
  let L := s ^ 3
  have hL_pos : 0 < L := pow_pos hs_pos 3
  have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
  -- Degenerate case `s₁ = 1`: `(0, 0)` is unconditionally a `SoD_1` solution.
  by_cases hs₁1 : s₁ = 1
  · refine ⟨{
      succ := fun _ => DecisionTree.leaf none
      pred := fun _ => DecisionTree.leaf none
      sol := fun _ => F₁.sol (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)
      correct := fun x _ _ => by
        refine F₁.correct x (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩) ?_
        by_cases hact : sodActive (fun p => encodeOpt s₁ (ptrBits s₁) ((F₁.succ p.1).eval x) p.2)
            (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)
        · exact Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)
        · exact Or.inl ⟨rfl, rfl, hact⟩
    }, ?_⟩
    exact ⟨fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => le_trans (hd₁.2 _) (by have := le_max_left d₁ d₂; omega)⟩
  -- Degenerate case `s₂ = 1`: `0` is unconditionally a `SoL_1` solution.
  by_cases hs₂1 : s₂ = 1
  · refine ⟨{
      succ := fun _ => DecisionTree.leaf none
      pred := fun _ => DecisionTree.leaf none
      sol := fun _ => F₂.sol ⟨0, hs₂_pos⟩
      correct := fun x _ _ => by
        refine F₂.correct x ⟨0, hs₂_pos⟩ ?_
        left
        refine ⟨rfl, fun ⟨hne, _⟩ => hne (by
          have hlt := (lineSucc (fun
            | (false, u, t) => bitOfNat (finBits s₂) ((F₂.succ u).eval x).val t
            | (true, u, t) => bitOfNat (finBits s₂) ((F₂.pred u).eval x).val t)
            ⟨0, hs₂_pos⟩).isLt
          omega)⟩
    }, ?_⟩
    exact ⟨fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => by simp [DecisionTree.depth_leaf],
      fun _ => le_trans (hd₂.2.2 _) (by have := le_max_right d₁ d₂; omega)⟩
  -- Main case: `2 ≤ s₁` and `2 ≤ s₂`.
  have hs₁2 : 2 ≤ s₁ := by omega
  have hs₂2 : 2 ≤ s₂ := by omega
  let T : ℕ := s₁ * s₂
  let K : ℕ := s₂
  let M : ℕ := (s₁ - 1) * s₂
  have hT_pos : 0 < T := Nat.mul_pos hs₁_pos hs₂_pos
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hs₂_pos
  have hMK : M + K = T := by
    dsimp only [M, K, T]
    calc (s₁ - 1) * s₂ + s₂ = (s₁ - 1 + 1) * s₂ := by ring
      _ = s₁ * s₂ := by rw [Nat.sub_add_cancel hs₁_pos]
  have hM1_le_T : M + 1 ≤ T := by omega
  have hcols_le_L : s₁ * T ≤ L := by
    have h1 : s₁ ≤ s := le_max_left s₁ s₂
    have h2 : s₂ ≤ s := le_max_right s₁ s₂
    dsimp only [L, T]
    calc s₁ * (s₁ * s₂) ≤ s * (s * s) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
      _ = s ^ 3 := by ring
  have hrows_le_L : s₁ * (M + 1) ≤ L :=
    le_trans (Nat.mul_le_mul_left s₁ hM1_le_T) hcols_le_L
  have hM1_pos : 0 < M + 1 := Nat.succ_pos M
  let defOut : DecisionTree ι O := F₁.sol (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)
  -- Successor tree on `Fin L × Fin L`.
  let succDT (u : Fin L × Fin L) : DecisionTree ι (Option (Fin L)) :=
    let i := u.1.val / (M + 1)
    let k := u.1.val % (M + 1)
    let j := u.2.val / T
    let α := u.2.val % T
    if hi : i < s₁ - 1 then
      if hj : j < s₁ then
        let node : Fin s₁ × Fin s₁ := (⟨i, by omega⟩, ⟨j, hj⟩)
        if hk : k < M then
          if hαK : α < K then
            (F₁.succ node).bind fun sOpt =>
              match sOpt with
              | none => DecisionTree.leaf none
              | some _ =>
                (dtLineOut F₂.succ F₂.pred ⟨α, hαK⟩).bind fun outOpt =>
                  match outOpt with
                  | some w =>
                    DecisionTree.leaf (some ⟨j * T + (w.val - 1), by
                      have hw : w.val < T := lt_of_lt_of_le w.isLt (by omega)
                      have h1 : (j + 1) * T ≤ s₁ * T :=
                        Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
                      have h2 : (j + 1) * T = j * T + T := by ring
                      omega⟩)
                  | none =>
                    if α = 0 then DecisionTree.leaf none
                    else (dtLineIn F₂.succ F₂.pred ⟨α, hαK⟩).map fun inOpt =>
                      match inOpt with
                      | some _ => none
                      | none =>
                        some ⟨j * T + (α - 1), by
                          have hαT : α < T := Nat.mod_lt _ hT_pos
                          have h1 : (j + 1) * T ≤ s₁ * T :=
                            Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
                          have h2 : (j + 1) * T = j * T + T := by ring
                          omega⟩
          else if α < T - k then
            (F₁.succ node).map fun sOpt =>
              match sOpt with
              | none => none
              | some _ =>
                some ⟨j * T + (α - 1), by
                  have hαT : α < T := Nat.mod_lt _ hT_pos
                  have h1 : (j + 1) * T ≤ s₁ * T :=
                    Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
                  have h2 : (j + 1) * T = j * T + T := by ring
                  omega⟩
          else DecisionTree.leaf none
        else -- `k = M`: inter-gadget step `(i, j, α, M) → (i + 1, j', j * K + α, 0)`
          if hαK : α < K then
            (F₁.succ node).map fun sOpt =>
              match sOpt with
              | none => none
              | some j' =>
                some ⟨j'.val * T + (j * K + α), by
                  have hj' : j'.val + 1 ≤ s₁ := j'.isLt
                  have h1 : j * K + α < T := by
                    have : (j + 1) * K ≤ T := Nat.mul_le_mul_right K (show j + 1 ≤ s₁ by omega)
                    nlinarith
                  have h2 : (j'.val + 1) * T ≤ s₁ * T := Nat.mul_le_mul_right T hj'
                  nlinarith⟩
          else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  -- Predecessor tree on `Fin L × Fin L`.
  let predDT (u : Fin L × Fin L) : DecisionTree ι (Option (Fin L)) :=
    let i' := u.1.val / (M + 1)
    let k' := u.1.val % (M + 1)
    let j' := u.2.val / T
    let α' := u.2.val % T
    if hi' : i' < s₁ then
      if hj' : j' < s₁ then
        if hk0 : k' = 0 then
          if hi_pos : 0 < i' then
            let j0 := α' / K
            let β := α' % K
            have hj0 : j0 < s₁ := by
              have hαT : α' < s₁ * K := Nat.mod_lt _ hT_pos
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            (F₁.succ (⟨i' - 1, by omega⟩, ⟨j0, hj0⟩)).map fun sOpt =>
              if sOpt = some ⟨j', hj'⟩ then
                some ⟨j0 * T + β, by
                  have hβ : β < T := lt_of_lt_of_le (Nat.mod_lt _ hs₂_pos) (by omega)
                  have := Nat.mul_le_mul_right T (show j0 + 1 ≤ s₁ by omega)
                  nlinarith⟩
              else none
          else DecisionTree.leaf none
        else if hi_lt : i' < s₁ - 1 then
          let node : Fin s₁ × Fin s₁ := (⟨i', by omega⟩, ⟨j', hj'⟩)
          if hα1 : α' + 1 < K then
            (F₁.succ node).bind fun sOpt =>
              match sOpt with
              | none => DecisionTree.leaf none
              | some _ =>
                (dtLineIn F₂.succ F₂.pred ⟨α' + 1, hα1⟩).bind fun inOpt =>
                  match inOpt with
                  | some u0 =>
                    DecisionTree.leaf (some ⟨j' * T + u0.val, by
                      have hu0 : u0.val < T := lt_of_lt_of_le u0.isLt (by omega)
                      have := Nat.mul_le_mul_right T (show j' + 1 ≤ s₁ by omega)
                      nlinarith⟩)
                  | none =>
                    (dtLineOut F₂.succ F₂.pred ⟨α' + 1, hα1⟩).map fun outOpt =>
                      match outOpt with
                      | some _ => none
                      | none =>
                        some ⟨j' * T + (α' + 1), by
                          have := Nat.mul_le_mul_right T (show j' + 1 ≤ s₁ by omega)
                          nlinarith⟩
          else if hαTk : α' < T - k' then
            (F₁.succ node).map fun sOpt =>
              match sOpt with
              | none => none
              | some _ =>
                some ⟨j' * T + (α' + 1), by
                  have h1 : (j' + 1) * T ≤ s₁ * T :=
                    Nat.mul_le_mul_right T (show j' + 1 ≤ s₁ by omega)
                  have h2 : (j' + 1) * T = j' * T + T := by ring
                  omega⟩
          else DecisionTree.leaf none
        else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  -- Solution tree on `Fin L × Fin L`.
  let solDT (u : Fin L × Fin L) : DecisionTree ι O :=
    let i := u.1.val / (M + 1)
    let k := u.1.val % (M + 1)
    let j := u.2.val / T
    let α := u.2.val % T
    if hi : i < s₁ then
      if hj : j < s₁ then
        if hk0 : k = 0 then
          if hi0 : i = 0 then
            (F₁.succ (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)).bind fun sOpt =>
              match sOpt with
              | none => F₁.sol (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)
              | some _ => F₂.sol ⟨0, hs₂_pos⟩
          else if hilast : i = s₁ - 1 then
            let j0 := α / K
            have hj0 : j0 < s₁ := Nat.div_lt_of_lt_mul (by
              have := Nat.mod_lt u.2.val hT_pos; dsimp only [T] at this; rwa [mul_comm])
            (F₁.succ (⟨i, hi⟩, ⟨j, hj⟩)).bind fun sOpt =>
              match sOpt with
              | some _ => F₁.sol (⟨i, hi⟩, ⟨j, hj⟩)
              | none => F₁.sol (⟨i - 1, by omega⟩, ⟨j0, hj0⟩)
          else
            let j0 := α / K
            have hj0 : j0 < s₁ := Nat.div_lt_of_lt_mul (by
              have := Nat.mod_lt u.2.val hT_pos; dsimp only [T] at this; rwa [mul_comm])
            (F₁.succ (⟨i, hi⟩, ⟨j, hj⟩)).bind fun sOpt =>
              match sOpt with
              | none => F₁.sol (⟨i - 1, by omega⟩, ⟨j0, hj0⟩)
              | some _ =>
                if hαK : α < K then F₂.sol ⟨α, hαK⟩ else defOut
        else if hαK : α < K then F₂.sol ⟨α, hαK⟩ else defOut
      else defOut
    else defOut
  -- Helper lemmas on `(r, c)` decomposition and `F₁`/`F₂` correctness.
  refine ⟨⟨succDT, predDT, solDT, ?_⟩, ?_⟩
  · intro x u y hu
    let y₁ : SoDVar s₁ → Bool := fun p => encodeOpt s₁ (ptrBits s₁) ((F₁.succ p.1).eval x) p.2
    let y₂ : LineVar s₂ → Bool := fun
      | (false, v, t) => bitOfNat (finBits s₂) ((F₂.succ v).eval x).val t
      | (true, v, t) => bitOfNat (finBits s₂) ((F₂.pred v).eval x).val t
    have hy₁_succ : ∀ v, sodSucc y₁ v = (F₁.succ v).eval x := fun v => by
      simp only [sodSucc_eq_decodeOpt]; dsimp only [y₁];
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits s₁) _
    have hy₂_succ : ∀ v, lineSucc y₂ v = (F₂.succ v).eval x := fun v => by
      simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F₂.succ v).eval x).val < 2 ^ finBits s₂ :=
        lt_of_lt_of_le ((F₂.succ v).eval x).isLt (le_two_pow_finBits s₂)
      simp [y₂, decodeNat_bitOfNat hlt, ((F₂.succ v).eval x).isLt]
    have hy₂_pred : ∀ v, linePred y₂ v = (F₂.pred v).eval x := fun v => by
      simp only [linePred_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F₂.pred v).eval x).val < 2 ^ finBits s₂ :=
        lt_of_lt_of_le ((F₂.pred v).eval x).isLt (le_two_pow_finBits s₂)
      simp [y₂, decodeNat_bitOfNat hlt, ((F₂.pred v).eval x).isLt]
    have hgy_succ : ∀ v, gridSucc y v = (succDT v).eval x := fun v => by
      simp only [gridSucc_eq_decodeOpt]; dsimp only [y];
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    have hgy_pred : ∀ v, gridPred y v = (predDT v).eval x := fun v => by
      simp only [gridPred_eq_decodeOpt]; dsimp only [y];
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    have hsol₁ : ∀ v, sodRel y₁ v → R.rel x ((F₁.sol v).eval x) := fun v hv => F₁.correct x v hv
    have hsol₂ : ∀ v, solRel y₂ v → R.rel x ((F₂.sol v).eval x) := fun v hv => by
      refine F₂.correct x v ?_
      change solRel _ v
      convert hv using 1
      funext ⟨b, w, t⟩; cases b <;> rfl
    -- Key intra-gadget & inter-gadget matching lemma: if `u` is on row `r` with `i < s₁ - 1`,
    -- `j < s₁`, `(i, j)` active in `SoD`, and either `k = M ∧ α < K` or `k < M ∧ K ≤ α < T - k`
    -- or `k < M ∧ α < K ∧ ¬ solRel y₂ ⟨α, _⟩`, then `u` IS active in `SoPL_L`!
    have hactive_of_good : ∀ (v : Fin L × Fin L),
        let i := v.1.val / (M + 1)
        let k := v.1.val % (M + 1)
        let j := v.2.val / T
        let α := v.2.val % T
        ∀ (hi : i < s₁ - 1) (hj : j < s₁),
        ((F₁.succ (⟨i, by omega⟩, ⟨j, hj⟩)).eval x).isSome = true →
        ((k = M ∧ α < K) ∨
         (k < M ∧ K ≤ α ∧ α < T - k) ∨
         (∃ hαK : α < K, k < M ∧ ¬ solRel y₂ ⟨α, hαK⟩)) →
        gridActive y v := by
      intro v i k j α hi hj hact₁ hcase
      have hv1_lt : v.1.val + 1 < s ^ 3 := by
        have hdm := Nat.div_add_mod v.1.val (M + 1)
        have hmc : (M + 1) * i = i * (M + 1) := mul_comm _ _
        have h1 : v.1.val = i * (M + 1) + k := by dsimp only [i, k] at hmc ⊢; omega
        have h2 : k ≤ M := by have := Nat.mod_lt v.1.val hM1_pos; dsimp only [k]; omega
        have h3 : (i + 1) * (M + 1) ≤ (s₁ - 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
        have h4 : (s₁ - 1) * (M + 1) + 1 ≤ s₁ * (M + 1) := by
          have : s₁ * (M + 1) = (s₁ - 1) * (M + 1) + (M + 1) := by
            calc s₁ * (M + 1) = (s₁ - 1 + 1) * (M + 1) := by rw [Nat.sub_add_cancel hs₁_pos]
              _ = (s₁ - 1) * (M + 1) + (M + 1) := by ring
          omega
        have hstep : (i + 1) * (M + 1) = i * (M + 1) + (M + 1) := by ring
        have hrows' : s₁ * (M + 1) ≤ s ^ 3 := hrows_le_L
        omega
      simp only [gridActive_iff]
      simp only [hv1_lt, ↓reduceDIte, hgy_succ, hgy_pred]
      cases hs₁_eq : (F₁.succ (⟨i, by omega⟩, ⟨j, hj⟩)).eval x with
      | none => simp [hs₁_eq] at hact₁
      | some j' =>
        have hs₁_raw :
            (F₁.succ (⟨v.1.val / (M + 1), by omega⟩, ⟨v.2.val / T, hj⟩)).eval x = some j' := hs₁_eq
        rcases hcase with ⟨hkM, hαK⟩ | ⟨hkM, hKα, hαTk⟩ | ⟨hαK, hkM, hnotSol⟩
        · -- Inter-gadget edge `k = M, α < K`: steps to `((i+1)*(M+1) + 0, j'*T + (j*K + α))`.
          have hnot_lt : ¬ (k < M) := by omega
          have hc'_lt : j * K + α < T := by
            have h1 : (j + 1) * K ≤ T := Nat.mul_le_mul_right K (show j + 1 ≤ s₁ by omega)
            have h2 : (j + 1) * K = j * K + K := by ring
            omega
          let c' : Fin L := ⟨j'.val * T + (j * K + α), by
            have h2 : (j'.val + 1) * T ≤ s₁ * T := Nat.mul_le_mul_right T j'.isLt
            have h3 : (j'.val + 1) * T = j'.val * T + T := by ring
            omega⟩
          refine ⟨c', ?_, ?_⟩
          · dsimp only [succDT]
            rw [dite_eq_left hi, dite_eq_left hj, dite_eq_right hnot_lt, dite_eq_left hαK,
              DecisionTree.eval_map, hs₁_raw]
          · have h1 : v.1.val + 1 = (i + 1) * (M + 1) := by
              have hdm := Nat.div_add_mod v.1.val (M + 1)
              have hmc : (M + 1) * i = i * (M + 1) := mul_comm _ _
              have hstep : (i + 1) * (M + 1) = i * (M + 1) + (M + 1) := by ring
              dsimp only [i, k] at hkM hmc hstep ⊢; omega
            have hr1_div : (v.1.val + 1) / (M + 1) = i + 1 := by
              rw [h1, Nat.mul_div_cancel _ hM1_pos]
            have hr1_mod : (v.1.val + 1) % (M + 1) = 0 := by
              rw [h1, Nat.mul_mod_left]
            have hc'_div : c'.val / T = j'.val := by
              dsimp only [c']
              rw [mul_comm j'.val T, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt hc'_lt, add_zero]
            have hc'_mod : c'.val % T = j * K + α := by
              dsimp only [c']
              rw [mul_comm j'.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt hc'_lt]
            have hj0_eq : (j * K + α) / K = j := by
              rw [mul_comm j K, Nat.mul_add_div hs₂_pos, Nat.div_eq_of_lt hαK, add_zero]
            have hβ_eq : (j * K + α) % K = α := by
              rw [mul_comm j K, Nat.mul_add_mod, Nat.mod_eq_of_lt hαK]
            have hi'1 : i + 1 < s₁ := by omega
            have hi'pos : 0 < i + 1 := Nat.succ_pos i
            dsimp only [predDT]
            rw [dite_eq_left (by rw [hr1_div]; exact hi'1),
              dite_eq_left (by rw [hc'_div]; exact j'.isLt),
              dite_eq_left hr1_mod,
              dite_eq_left (by rw [hr1_div]; exact hi'pos),
              DecisionTree.eval_map]
            have harg : (⟨(v.1.val + 1) / (M + 1) - 1, by rw [hr1_div]; omega⟩,
                ⟨c'.val % T / K, by rw [hc'_mod, hj0_eq]; exact hj⟩) =
                ((⟨i, by omega⟩, ⟨j, hj⟩) : Fin s₁ × Fin s₁) :=
              Prod.ext (Fin.ext (by dsimp; rw [hr1_div]; omega))
                (Fin.ext (by dsimp; rw [hc'_mod, hj0_eq]))
            have hj'_fin : (⟨c'.val / T, by rw [hc'_div]; exact j'.isLt⟩ : Fin s₁) = j' :=
              Fin.ext hc'_div
            rw [harg, hs₁_eq, hj'_fin, ite_eq_left rfl]
            apply congrArg some
            apply Fin.ext
            dsimp only
            rw [hc'_mod, hj0_eq, hβ_eq]
            have hdm := Nat.div_add_mod v.2.val T
            have hmc : T * j = j * T := mul_comm _ _
            dsimp only [j, α] at hmc ⊢; omega
        · -- Intra-gadget shift `k < M, K ≤ α < T - k`: steps to `(r + 1, j * T + (α - 1))`.
          have hnotK : ¬ (α < K) := by omega
          let c' : Fin L := ⟨j * T + (α - 1), by
            have h1 := Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
            have h2 : (j + 1) * T = j * T + T := by ring
            omega⟩
          refine ⟨c', ?_, ?_⟩
          · dsimp only [succDT]
            rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hkM, dite_eq_right hnotK,
              ite_eq_left hαTk, DecisionTree.eval_map, hs₁_raw]
          · have h1 : v.1.val + 1 = i * (M + 1) + (k + 1) := by
              have hdm := Nat.div_add_mod v.1.val (M + 1)
              have hmc : (M + 1) * i = i * (M + 1) := mul_comm _ _
              dsimp only [i, k] at hmc ⊢; omega
            have hr1_div : (v.1.val + 1) / (M + 1) = i := by
              rw [h1, mul_comm i (M + 1), Nat.mul_add_div hM1_pos,
                Nat.div_eq_of_lt (by omega), add_zero]
            have hr1_mod : (v.1.val + 1) % (M + 1) = k + 1 := by
              rw [h1, mul_comm i (M + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hc'_div : c'.val / T = j := by
              dsimp only [c']
              rw [mul_comm j T, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (by omega), add_zero]
            have hc'_mod : c'.val % T = α - 1 := by
              dsimp only [c']
              rw [mul_comm j T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hi_lt : i < s₁ := by omega
            have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
            have hnotα1 : ¬ (α - 1 + 1 < K) := by omega
            have hα1_lt : α - 1 < T - (k + 1) := by omega
            dsimp only [predDT]
            rw [dite_eq_left (by rw [hr1_div]; exact hi_lt),
              dite_eq_left (by rw [hc'_div]; exact hj),
              dite_eq_right (by rw [hr1_mod]; exact hk1_ne0),
              dite_eq_left (by rw [hr1_div]; exact hi),
              dite_eq_right (by rw [hc'_mod]; exact hnotα1),
              dite_eq_left (by rw [hc'_mod, hr1_mod]; exact hα1_lt),
              DecisionTree.eval_map]
            have harg : (⟨(v.1.val + 1) / (M + 1), by rw [hr1_div]; omega⟩,
                ⟨c'.val / T, by rw [hc'_div]; exact hj⟩) =
                ((⟨i, by omega⟩, ⟨j, hj⟩) : Fin s₁ × Fin s₁) :=
              Prod.ext (Fin.ext hr1_div) (Fin.ext hc'_div)
            rw [harg, hs₁_eq]
            apply congrArg some
            apply Fin.ext
            dsimp only
            rw [hc'_div, hc'_mod]
            have hdm := Nat.div_add_mod v.2.val T
            have hmc : T * j = j * T := mul_comm _ _
            dsimp only [j, α] at hmc ⊢; omega
        · -- Intra-gadget `SoL` compression `k < M, α < K, ¬ solRel y₂ ⟨α, hαK⟩`.
          have h1 : v.1.val + 1 = i * (M + 1) + (k + 1) := by
            have hdm := Nat.div_add_mod v.1.val (M + 1)
            have hmc : (M + 1) * i = i * (M + 1) := mul_comm _ _
            dsimp only [i, k] at hmc ⊢; omega
          have hr1_div : (v.1.val + 1) / (M + 1) = i := by
            rw [h1, mul_comm i (M + 1), Nat.mul_add_div hM1_pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have hr1_mod : (v.1.val + 1) % (M + 1) = k + 1 := by
            rw [h1, mul_comm i (M + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hi_lt : i < s₁ := by omega
          have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          cases hout : (dtLineOut F₂.succ F₂.pred ⟨α, hαK⟩).eval x with
          | some w =>
            obtain ⟨hw_s, hw_ne0, hw_p⟩ := (eval_dtLineOut_eq_some x ⟨α, hαK⟩ w).mp hout
            let c' : Fin L := ⟨j * T + (w.val - 1), by
              have hw := w.isLt
              have h1 := Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
              have h2 : (j + 1) * T = j * T + T := by ring
              omega⟩
            refine ⟨c', ?_, ?_⟩
            · dsimp only [succDT]
              rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hkM, dite_eq_left hαK,
                DecisionTree.eval_bind, hs₁_raw]
              dsimp only
              rw [DecisionTree.eval_bind, hout, DecisionTree.eval_leaf]
            · have hc'_div : c'.val / T = j := by
                dsimp only [c']
                rw [mul_comm j T, Nat.mul_add_div hT_pos,
                  Nat.div_eq_of_lt (by have := w.isLt; omega), add_zero]
              have hc'_mod : c'.val % T = w.val - 1 := by
                dsimp only [c']
                rw [mul_comm j T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
              have hw1 : w.val - 1 + 1 < K := by have := w.isLt; omega
              have hweq : (⟨c'.val % T + 1, by rw [hc'_mod]; exact hw1⟩ : Fin s₂) = w :=
                Fin.ext (by dsimp; rw [hc'_mod]; omega)
              have hin_w : (dtLineIn F₂.succ F₂.pred
                  ⟨c'.val % T + 1, by rw [hc'_mod]; exact hw1⟩).eval x = some ⟨α, hαK⟩ := by
                rw [hweq, eval_dtLineIn_eq_some]
                exact ⟨hw_ne0, hw_p.symm, hw_s.symm⟩
              dsimp only [predDT]
              rw [dite_eq_left (by rw [hr1_div]; exact hi_lt),
                dite_eq_left (by rw [hc'_div]; exact hj),
                dite_eq_right (by rw [hr1_mod]; exact hk1_ne0),
                dite_eq_left (by rw [hr1_div]; exact hi),
                dite_eq_left (by rw [hc'_mod]; exact hw1),
                DecisionTree.eval_bind]
              have harg : (⟨(v.1.val + 1) / (M + 1), by rw [hr1_div]; omega⟩,
                  ⟨c'.val / T, by rw [hc'_div]; exact hj⟩) =
                  ((⟨i, by omega⟩, ⟨j, hj⟩) : Fin s₁ × Fin s₁) :=
                Prod.ext (Fin.ext hr1_div) (Fin.ext hc'_div)
              rw [harg, hs₁_eq]
              dsimp only
              rw [DecisionTree.eval_bind, hin_w, DecisionTree.eval_leaf]
              apply congrArg some
              apply Fin.ext
              dsimp only
              rw [hc'_div]
              have hdm := Nat.div_add_mod v.2.val T
              have hmc : T * j = j * T := mul_comm _ _
              dsimp only [j, α] at hmc ⊢; omega
          | none =>
            have hnotOut : ¬ lineHasOut y₂ ⟨α, hαK⟩ := by
              intro ho
              have hs_ev : (dtLineOut F₂.succ F₂.pred ⟨α, hαK⟩).eval x =
                  some ((F₂.succ ⟨α, hαK⟩).eval x) := by
                rw [eval_dtLineOut_eq_some]
                exact ⟨rfl, by simpa [hy₂_succ] using ho.1,
                  by simpa [hy₂_succ, hy₂_pred] using ho.2⟩
              rw [hout] at hs_ev; cases hs_ev
            have hα_ne0 : α ≠ 0 := fun h0 => hnotSol (Or.inl ⟨h0, hnotOut⟩)
            have hnotIn : ¬ lineHasIn y₂ ⟨α, hαK⟩ := fun hi2 =>
              hnotSol (Or.inr ⟨hα_ne0, hi2, hnotOut⟩)
            have hin_none : (dtLineIn F₂.succ F₂.pred ⟨α, hαK⟩).eval x = none := by
              cases h : (dtLineIn F₂.succ F₂.pred ⟨α, hαK⟩).eval x with
              | none => rfl
              | some u0 =>
                obtain ⟨_, hu0, hsu0⟩ := (eval_dtLineIn_eq_some x ⟨α, hαK⟩ u0).mp h
                exact (hnotIn ⟨hα_ne0, by rw [hy₂_succ, hy₂_pred, ← hu0, hsu0]⟩).elim
            let c' : Fin L := ⟨j * T + (α - 1), by
              have h1 := Nat.mul_le_mul_right T (show j + 1 ≤ s₁ by omega)
              have h2 : (j + 1) * T = j * T + T := by ring
              omega⟩
            refine ⟨c', ?_, ?_⟩
            · dsimp only [succDT]
              rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hkM, dite_eq_left hαK,
                DecisionTree.eval_bind, hs₁_raw]
              dsimp only
              rw [DecisionTree.eval_bind, hout]
              dsimp only
              rw [ite_eq_right hα_ne0, DecisionTree.eval_map, hin_none]
            · have hc'_div : c'.val / T = j := by
                dsimp only [c']
                rw [mul_comm j T, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have hc'_mod : c'.val % T = α - 1 := by
                dsimp only [c']
                rw [mul_comm j T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hα1 : α - 1 + 1 < K := by omega
              have hαeq : (⟨c'.val % T + 1, by rw [hc'_mod]; exact hα1⟩ : Fin s₂) = ⟨α, hαK⟩ :=
                Fin.ext (by dsimp; rw [hc'_mod]; omega)
              have hin_α : (dtLineIn F₂.succ F₂.pred
                  ⟨c'.val % T + 1, by rw [hc'_mod]; exact hα1⟩).eval x = none := by
                rwa [hαeq]
              have hout_α : (dtLineOut F₂.succ F₂.pred
                  ⟨c'.val % T + 1, by rw [hc'_mod]; exact hα1⟩).eval x = none := by
                rwa [hαeq]
              dsimp only [predDT]
              rw [dite_eq_left (by rw [hr1_div]; exact hi_lt),
                dite_eq_left (by rw [hc'_div]; exact hj),
                dite_eq_right (by rw [hr1_mod]; exact hk1_ne0),
                dite_eq_left (by rw [hr1_div]; exact hi),
                dite_eq_left (by rw [hc'_mod]; exact hα1),
                DecisionTree.eval_bind]
              have harg : (⟨(v.1.val + 1) / (M + 1), by rw [hr1_div]; omega⟩,
                  ⟨c'.val / T, by rw [hc'_div]; exact hj⟩) =
                  ((⟨i, by omega⟩, ⟨j, hj⟩) : Fin s₁ × Fin s₁) :=
                Prod.ext (Fin.ext hr1_div) (Fin.ext hc'_div)
              rw [harg, hs₁_eq]
              dsimp only
              rw [DecisionTree.eval_bind, hin_α]
              dsimp only
              rw [DecisionTree.eval_map, hout_α]
              apply congrArg some
              apply Fin.ext
              dsimp only
              rw [hc'_div, hc'_mod]
              have hdm := Nat.div_add_mod v.2.val T
              have hmc : T * j = j * T := mul_comm _ _
              dsimp only [j, α] at hmc ⊢; omega
    -- Case split on the 3 `soplRel y u` solution types.
    rcases hu with ⟨hu1, hu2, hnotact⟩ | ⟨hulast, hact⟩ | ⟨hnotact, hpos, a, hpred, hsucc⟩
    · -- Type 1: `u = (0, 0)` inactive.
      have hdiv1 : u.1.val / (M + 1) = 0 := by rw [hu1]; simp
      have hmod1 : u.1.val % (M + 1) = 0 := by rw [hu1]; simp
      have hdiv2 : u.2.val / T = 0 := by rw [hu2]; simp
      have hmod2 : u.2.val % T = 0 := by rw [hu2]; simp
      dsimp only [solDT]
      rw [dite_eq_left (by rw [hdiv1]; exact hs₁_pos),
        dite_eq_left (by rw [hdiv2]; exact hs₁_pos),
        dite_eq_left hmod1, dite_eq_left hdiv1, DecisionTree.eval_bind]
      cases hs0 : (F₁.succ (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩)).eval x with
      | none =>
        dsimp only
        refine hsol₁ (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩) (Or.inl ⟨rfl, rfl, ?_⟩)
        simp only [sodActive_iff]; rw [hy₁_succ, hs0]; simp
      | some _ =>
        dsimp only
        refine hsol₂ ⟨0, hs₂_pos⟩ ?_
        by_contra hnotSol
        apply hnotact
        refine hactive_of_good u (by rw [hdiv1]; omega) (by rw [hdiv2]; omega) ?_ ?_
        · have harg : (⟨u.1.val / (M + 1), by rw [hdiv1]; omega⟩,
              ⟨u.2.val / T, by rw [hdiv2]; omega⟩) =
              ((⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩) : Fin s₁ × Fin s₁) :=
            Prod.ext (Fin.ext hdiv1) (Fin.ext hdiv2)
          rw [harg, hs0]; rfl
        · right; right
          exact ⟨by rw [hmod2]; exact hs₂_pos, by rw [hmod1]; exact hM_pos,
            by simpa [hmod2] using hnotSol⟩
    · -- Type 2: last row `u.1 = L - 1` active — impossible since `succDT u = none` on `i ≥ s₁ - 1`!
      exfalso
      simp only [gridActive_iff] at hact
      have hnl : ¬ (u.1.val + 1 < s ^ 3) := by omega
      simp only [hnl, ↓reduceDIte, hgy_succ] at hact
      have hi_ge : ¬ (u.1.val / (M + 1) < s₁ - 1) := by
        intro hlt
        have h1 : u.1.val < (s₁ - 1) * (M + 1) := by
          have hdm := Nat.div_add_mod u.1.val (M + 1)
          have hmc : (M + 1) * (u.1.val / (M + 1)) = (u.1.val / (M + 1)) * (M + 1) := mul_comm _ _
          have hmod := Nat.mod_lt u.1.val hM1_pos
          have hmul := Nat.mul_le_mul_right (M + 1) (show u.1.val / (M + 1) + 1 ≤ s₁ - 1 by omega)
          have hstep : (u.1.val / (M + 1) + 1) * (M + 1) =
              (u.1.val / (M + 1)) * (M + 1) + (M + 1) := by ring
          omega
        have h2 : (s₁ - 1) * (M + 1) + 1 ≤ s₁ * (M + 1) := by
          have : s₁ * (M + 1) = (s₁ - 1) * (M + 1) + (M + 1) := by
            calc s₁ * (M + 1) = (s₁ - 1 + 1) * (M + 1) := by rw [Nat.sub_add_cancel hs₁_pos]
              _ = (s₁ - 1) * (M + 1) + (M + 1) := by ring
          omega
        have hrows' : s₁ * (M + 1) ≤ s ^ 3 := hrows_le_L
        omega
      dsimp only [succDT] at hact
      rw [dite_eq_right hi_ge, DecisionTree.eval_leaf] at hact
      cases hact
    · -- Type 3: proper sink `u` (`¬ gridActive y u`, matched predecessor `a` on row `u.1 - 1`).
      rw [hgy_pred] at hpred
      let i' := u.1.val / (M + 1)
      let k' := u.1.val % (M + 1)
      let j' := u.2.val / T
      let α' := u.2.val % T
      have hi' : i' < s₁ := by
        by_contra hnot
        dsimp only [predDT] at hpred; rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hpred
        cases hpred
      have hj' : j' < s₁ := by
        by_contra hnot
        dsimp only [predDT] at hpred
        rw [dite_eq_left hi', dite_eq_right hnot, DecisionTree.eval_leaf] at hpred
        cases hpred
      by_cases hk0 : k' = 0
      · -- Inter-gadget incoming edge (`k' = 0, 0 < i' < s₁`).
        have hi_pos : 0 < i' := by
          by_contra hnot
          dsimp only [predDT] at hpred
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_left hk0, dite_eq_right hnot,
            DecisionTree.eval_leaf] at hpred
          cases hpred
        let j0 := α' / K
        have hj0 : j0 < s₁ := by
          have hαT : α' < s₁ * K := Nat.mod_lt u.2.val hT_pos
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hprev_succ : (F₁.succ (⟨i' - 1, by omega⟩, ⟨j0, hj0⟩)).eval x = some ⟨j', hj'⟩ := by
          dsimp only [predDT] at hpred
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_left hk0, dite_eq_left hi_pos,
            DecisionTree.eval_map] at hpred
          split_ifs at hpred with heq
          exact heq
        have hi_ne0 : i' ≠ 0 := by omega
        by_cases hilast : i' = s₁ - 1
        · -- Arrived on last `SoD` row `i' = s₁ - 1`.
          dsimp only [solDT]
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_left hk0, dite_eq_right hi_ne0,
            dite_eq_left hilast, DecisionTree.eval_bind]
          cases hs_u : (F₁.succ (⟨i', hi'⟩, ⟨j', hj'⟩)).eval x with
          | some _ =>
            refine hsol₁ (⟨i', hi'⟩, ⟨j', hj'⟩) (Or.inr (Or.inl ⟨by dsimp; omega, ?_⟩))
            simp [sodActive_iff, hy₁_succ, hs_u]
          | none =>
            refine hsol₁ (⟨i' - 1, by omega⟩, ⟨j0, hj0⟩)
              (Or.inr (Or.inr ⟨by dsimp; omega, ⟨j', hj'⟩, ?_, ?_⟩))
            · rw [hy₁_succ]; exact hprev_succ
            · have hrow_eq : (⟨i' - 1 + 1, by omega⟩ : Fin s₁) = ⟨i', hi'⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hrow_eq]; simp [sodActive_iff, hy₁_succ, hs_u]
        · -- Arrived on intermediate `SoD` row `0 < i' < s₁ - 1`.
          dsimp only [solDT]
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_left hk0, dite_eq_right hi_ne0,
            dite_eq_right hilast, DecisionTree.eval_bind]
          cases hs_u : (F₁.succ (⟨i', hi'⟩, ⟨j', hj'⟩)).eval x with
          | none =>
            refine hsol₁ (⟨i' - 1, by omega⟩, ⟨j0, hj0⟩)
              (Or.inr (Or.inr ⟨by dsimp; omega, ⟨j', hj'⟩, ?_, ?_⟩))
            · rw [hy₁_succ]; exact hprev_succ
            · have hrow_eq : (⟨i' - 1 + 1, by omega⟩ : Fin s₁) = ⟨i', hi'⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hrow_eq]; simp [sodActive_iff, hy₁_succ, hs_u]
          | some _ =>
            have hi'_lt : i' < s₁ - 1 := by omega
            have hαK : α' < K := by
              by_contra hge
              apply hnotact
              refine hactive_of_good u hi'_lt hj' (by simp [i', j', hs_u]) ?_
              right; left
              have hαT : α' < T := Nat.mod_lt _ hT_pos
              exact ⟨by omega, by omega, by omega⟩
            dsimp only
            rw [dite_eq_left hαK]
            refine hsol₂ ⟨α', hαK⟩ ?_
            by_contra hnotSol
            apply hnotact
            refine hactive_of_good u hi'_lt hj' (by simp [i', j', hs_u]) ?_
            right; right
            exact ⟨hαK, by omega, hnotSol⟩
      · -- Intra-gadget incoming edge (`0 < k' ≤ M`, `i' < s₁ - 1`).
        have hi_lt : i' < s₁ - 1 := by
          by_contra hnot
          dsimp only [predDT] at hpred
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_right hk0, dite_eq_right hnot,
            DecisionTree.eval_leaf] at hpred
          cases hpred
        have hact₁ : ((F₁.succ (⟨i', by omega⟩, ⟨j', hj'⟩)).eval x).isSome = true := by
          dsimp only [predDT] at hpred
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_right hk0, dite_eq_left hi_lt] at hpred
          by_cases hα1 : α' + 1 < K
          · rw [dite_eq_left hα1, DecisionTree.eval_bind] at hpred
            cases hs_u : (F₁.succ (⟨i', by omega⟩, ⟨j', hj'⟩)).eval x with
            | none =>
              dsimp only [i', j'] at hs_u
              rw [hs_u] at hpred
              simp [DecisionTree.eval_leaf] at hpred
            | some _ => simp
          · rw [dite_eq_right hα1] at hpred
            by_cases hαTk : α' < T - k'
            · rw [dite_eq_left hαTk, DecisionTree.eval_map] at hpred
              cases hs_u : (F₁.succ (⟨i', by omega⟩, ⟨j', hj'⟩)).eval x with
              | none =>
                dsimp only [i', j'] at hs_u
                rw [hs_u] at hpred
                simp at hpred
              | some _ => simp
            · rw [dite_eq_right hαTk, DecisionTree.eval_leaf] at hpred
              cases hpred
        have hα_lt_Tk : α' < T - k' := by
          by_contra hge
          have hnotα1 : ¬ (α' + 1 < K) := by
            have hk_le : k' ≤ M := by
              have := Nat.mod_lt u.1.val hM1_pos; dsimp only [k']; omega
            omega
          dsimp only [predDT] at hpred
          rw [dite_eq_left hi', dite_eq_left hj', dite_eq_right hk0, dite_eq_left hi_lt,
            dite_eq_right hnotα1, dite_eq_right hge, DecisionTree.eval_leaf] at hpred
          cases hpred
        have hk_lt_M : k' < M := by
          by_contra hnotM
          have hkM : k' = M := by
            have := Nat.mod_lt u.1.val hM1_pos; dsimp only [k']; omega
          have hαK : α' < K := by omega
          exact hnotact (hactive_of_good u hi_lt hj' hact₁ (Or.inl ⟨hkM, hαK⟩))
        have hαK : α' < K := by
          by_contra hge
          exact hnotact (hactive_of_good u hi_lt hj' hact₁
            (Or.inr (Or.inl ⟨hk_lt_M, by omega, hα_lt_Tk⟩)))
        dsimp only [solDT]
        rw [dite_eq_left hi', dite_eq_left hj', dite_eq_right hk0, dite_eq_left hαK]
        refine hsol₂ ⟨α', hαK⟩ ?_
        by_contra hnotSol
        exact hnotact (hactive_of_good u hi_lt hj' hact₁
          (Or.inr (Or.inr ⟨hαK, hk_lt_M, hnotSol⟩)))
  · -- Depth bound `≤ 6 * max d₁ d₂`.
    have hd₁_le : d₁ ≤ max d₁ d₂ := le_max_left d₁ d₂
    have hd₂_le : d₂ ≤ max d₁ d₂ := le_max_right d₁ d₂
    have hdef : defOut.depth ≤ d₁ := hd₁.2 _
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
    · dsimp only [succDT]
      by_cases hi : u.1.val / (M + 1) < s₁ - 1
      · rw [dite_eq_left hi]
        by_cases hj : u.2.val / T < s₁
        · rw [dite_eq_left hj]
          by_cases hk : u.1.val % (M + 1) < M
          · rw [dite_eq_left hk]
            by_cases hαK : u.2.val % T < K
            · rw [dite_eq_left hαK]
              refine le_trans (DecisionTree.depth_bind_le _ _ (d := 4 * d₂) fun sOpt => ?_)
                (by have := hd₁.1 (⟨u.1.val / (M + 1), by omega⟩, ⟨u.2.val / T, hj⟩); omega)
              cases sOpt with
              | none => simp [DecisionTree.depth_leaf]
              | some _ =>
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d₂) fun outOpt => ?_)
                  (by have := depth_dtLineOut_le hd₂.1 hd₂.2.1 ⟨u.2.val % T, hαK⟩; omega)
                cases outOpt with
                | some _ => simp [DecisionTree.depth_leaf]
                | none =>
                  split_ifs
                  · simp [DecisionTree.depth_leaf]
                  · rw [DecisionTree.depth_map]
                    exact depth_dtLineIn_le hd₂.1 hd₂.2.1 _
            · rw [dite_eq_right hαK]
              split_ifs
              · rw [DecisionTree.depth_map]
                have := hd₁.1 (⟨u.1.val / (M + 1), by omega⟩, ⟨u.2.val / T, hj⟩); omega
              · simp [DecisionTree.depth_leaf]
          · rw [dite_eq_right hk]
            split_ifs
            · rw [DecisionTree.depth_map]
              have := hd₁.1 (⟨u.1.val / (M + 1), by omega⟩, ⟨u.2.val / T, hj⟩); omega
            · simp [DecisionTree.depth_leaf]
        · rw [dite_eq_right hj]; simp [DecisionTree.depth_leaf]
      · rw [dite_eq_right hi]; simp [DecisionTree.depth_leaf]
    · dsimp only [predDT]
      by_cases hi' : u.1.val / (M + 1) < s₁
      · rw [dite_eq_left hi']
        by_cases hj' : u.2.val / T < s₁
        · rw [dite_eq_left hj']
          by_cases hk0 : u.1.val % (M + 1) = 0
          · rw [dite_eq_left hk0]
            by_cases hi_pos : 0 < u.1.val / (M + 1)
            · rw [dite_eq_left hi_pos, DecisionTree.depth_map]
              have := hd₁.1 (⟨u.1.val / (M + 1) - 1, by omega⟩, ⟨(u.2.val % T) / K, by
                have hαT : u.2.val % T < s₁ * K := Nat.mod_lt _ hT_pos
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)
              omega
            · rw [dite_eq_right hi_pos]; simp [DecisionTree.depth_leaf]
          · rw [dite_eq_right hk0]
            by_cases hi_lt : u.1.val / (M + 1) < s₁ - 1
            · rw [dite_eq_left hi_lt]
              by_cases hα1 : u.2.val % T + 1 < K
              · rw [dite_eq_left hα1]
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := 4 * d₂) fun sOpt => ?_)
                  (by have := hd₁.1 (⟨u.1.val / (M + 1), by omega⟩, ⟨u.2.val / T, hj'⟩); omega)
                cases sOpt with
                | none => simp [DecisionTree.depth_leaf]
                | some _ =>
                  refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d₂) fun inOpt => ?_)
                    (by have := depth_dtLineIn_le hd₂.1 hd₂.2.1 ⟨u.2.val % T + 1, hα1⟩; omega)
                  cases inOpt with
                  | some _ => simp [DecisionTree.depth_leaf]
                  | none =>
                    rw [DecisionTree.depth_map]
                    exact depth_dtLineOut_le hd₂.1 hd₂.2.1 _
              · rw [dite_eq_right hα1]
                split_ifs
                · rw [DecisionTree.depth_map]
                  have := hd₁.1 (⟨u.1.val / (M + 1), by omega⟩, ⟨u.2.val / T, hj'⟩); omega
                · simp [DecisionTree.depth_leaf]
            · rw [dite_eq_right hi_lt]; simp [DecisionTree.depth_leaf]
        · rw [dite_eq_right hj']; simp [DecisionTree.depth_leaf]
      · rw [dite_eq_right hi']; simp [DecisionTree.depth_leaf]
    · dsimp only [solDT]
      by_cases hi : u.1.val / (M + 1) < s₁
      · rw [dite_eq_left hi]
        by_cases hj : u.2.val / T < s₁
        · rw [dite_eq_left hj]
          by_cases hk0 : u.1.val % (M + 1) = 0
          · rw [dite_eq_left hk0]
            by_cases hi0 : u.1.val / (M + 1) = 0
            · rw [dite_eq_left hi0]
              refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d₁ d₂) fun sOpt => ?_)
                (by have := hd₁.1 (⟨0, hs₁_pos⟩, ⟨0, hs₁_pos⟩); omega)
              cases sOpt with
              | none => exact le_trans (hd₁.2 _) hd₁_le
              | some _ => exact le_trans (hd₂.2.2 _) hd₂_le
            · rw [dite_eq_right hi0]
              by_cases hilast : u.1.val / (M + 1) = s₁ - 1
              · rw [dite_eq_left hilast]
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := d₁) fun sOpt => ?_)
                  (by have := hd₁.1 (⟨u.1.val / (M + 1), hi⟩, ⟨u.2.val / T, hj⟩); omega)
                cases sOpt <;> exact hd₁.2 _
              · rw [dite_eq_right hilast]
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d₁ d₂) fun sOpt => ?_)
                  (by have := hd₁.1 (⟨u.1.val / (M + 1), hi⟩, ⟨u.2.val / T, hj⟩); omega)
                cases sOpt with
                | none => exact le_trans (hd₁.2 _) hd₁_le
                | some _ =>
                  split_ifs
                  · exact le_trans (hd₂.2.2 _) hd₂_le
                  · exact le_trans hdef hd₁_le
          · rw [dite_eq_right hk0]
            split_ifs
            · exact le_trans (hd₂.2.2 _) (by omega)
            · exact le_trans hdef (by omega)
        · rw [dite_eq_right hj]; exact le_trans hdef (by omega)
      · rw [dite_eq_right hi]; exact le_trans hdef (by omega)


end

end Papers.arxiv_2205_02168
