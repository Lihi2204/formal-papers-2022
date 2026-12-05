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
public import Papers.arxiv_2205_02168.CollapseSOPL
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.RevResToGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-Box `SOPL ∩ PPAD ⊆ EOPL` Gadget Construction and Matching Lemmas

Supporting gadget definitions, column-decoding lemmas, bidirectional edge-matching theorems, and
depth bounds for the `SoPL_{L₁} + EoL_{s₂} → EoPL_L` black-box collapse in `Collapse.lean`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-- Column-block size `L₁ * (L₁ + 2)` per `EoL_{s₂}` vertex in the `SOPL ∩ PPAD ⊆ EOPL` gadget. -/
public abbrev collapseBlockSz (L₁ : ℕ) : ℕ := L₁ * (L₁ + 2)

/-- Grid dimension `L = 1 + s₂ * L₁ * (L₁ + 2)` of the combined `EoPL_L` gadget. -/
public abbrev collapseL (L₁ s₂ : ℕ) : ℕ := 1 + s₂ * L₁ * (L₁ + 2)

/-- Column encoding for `1 ≤ c < collapseL L₁ s₂`:
`c = 1 + y * (L₁ * (L₁ + 2)) + tag * L₁ + col` where `y < s₂`, `tag < L₁ + 2`, `col < L₁`. -/
@[expose] public def collapseColOf {L₁ s₂ : ℕ} (y : Fin s₂) (tag : ℕ) (htag : tag < L₁ + 2)
    (c : Fin L₁) : Fin (collapseL L₁ s₂) :=
  ⟨1 + y.val * collapseBlockSz L₁ + tag * L₁ + c.val, by
    have h1 : tag * L₁ + c.val < collapseBlockSz L₁ := by
      have : (tag + 1) * L₁ ≤ collapseBlockSz L₁ := by
        dsimp only [collapseBlockSz]; rw [mul_comm]; exact Nat.mul_le_mul_left L₁ htag
      nlinarith [c.isLt]
    have h2 : (y.val + 1) * collapseBlockSz L₁ ≤ s₂ * collapseBlockSz L₁ :=
      Nat.mul_le_mul_right (collapseBlockSz L₁) y.isLt
    dsimp only [collapseL, collapseBlockSz] at h1 h2 ⊢
    nlinarith⟩

/-- Zero column `0 : Fin (collapseL L₁ s₂)`. -/
@[expose] public def collapseZL (L₁ s₂ : ℕ) : Fin (collapseL L₁ s₂) :=
  ⟨0, by unfold collapseL; omega⟩

/-- Reversed-copy column (`tag = 0`). -/
@[expose] public def collapseRevCol {L₁ s₂ : ℕ} (y : Fin s₂) (c : Fin L₁) :
    Fin (collapseL L₁ s₂) :=
  collapseColOf y 0 (by omega) c

/-- Forward-copy column (`tag = 1`). -/
@[expose] public def collapseFwdCol {L₁ s₂ : ℕ} (y : Fin s₂) (c : Fin L₁) :
    Fin (collapseL L₁ s₂) :=
  collapseColOf y 1 (by omega) c

/-- Vertical bridge-wire column (`tag = 2 + p.val`). -/
@[expose] public def collapseWireCol {L₁ s₂ : ℕ} (y : Fin s₂) (p c : Fin L₁) :
    Fin (collapseL L₁ s₂) :=
  collapseColOf y (2 + p.val) (by have := p.isLt; omega) c

public theorem collapseColOf_ne0 {L₁ s₂ : ℕ} (y : Fin s₂) (tag : ℕ) (htag : tag < L₁ + 2)
    (c : Fin L₁) : (collapseColOf y tag htag c).val ≠ 0 := by
  dsimp only [collapseColOf]; omega

public theorem collapseColOf_div {L₁ s₂ : ℕ} (hL₁ : 0 < L₁) (y : Fin s₂) (tag : ℕ)
    (htag : tag < L₁ + 2) (c : Fin L₁) :
    ((collapseColOf y tag htag c).val - 1) / collapseBlockSz L₁ = y.val := by
  dsimp only [collapseColOf]
  have hblock_pos : 0 < collapseBlockSz L₁ := Nat.mul_pos hL₁ (by omega)
  have h1 : 1 + y.val * collapseBlockSz L₁ + tag * L₁ + c.val - 1 =
      y.val * collapseBlockSz L₁ + (tag * L₁ + c.val) := by omega
  have hlt : tag * L₁ + c.val < collapseBlockSz L₁ := by
    have : (tag + 1) * L₁ ≤ collapseBlockSz L₁ := by
      dsimp only [collapseBlockSz]; rw [mul_comm]; exact Nat.mul_le_mul_left L₁ htag
    nlinarith [c.isLt]
  rw [h1, mul_comm y.val (collapseBlockSz L₁), Nat.mul_add_div hblock_pos,
    Nat.div_eq_of_lt hlt, add_zero]

public theorem collapseColOf_rem {L₁ s₂ : ℕ} (y : Fin s₂) (tag : ℕ) (htag : tag < L₁ + 2)
    (c : Fin L₁) :
    ((collapseColOf y tag htag c).val - 1) % collapseBlockSz L₁ = tag * L₁ + c.val := by
  dsimp only [collapseColOf]
  have h1 : 1 + y.val * collapseBlockSz L₁ + tag * L₁ + c.val - 1 =
      y.val * collapseBlockSz L₁ + (tag * L₁ + c.val) := by omega
  have hlt : tag * L₁ + c.val < collapseBlockSz L₁ := by
    have : (tag + 1) * L₁ ≤ collapseBlockSz L₁ := by
      dsimp only [collapseBlockSz]; rw [mul_comm]; exact Nat.mul_le_mul_left L₁ htag
    nlinarith [c.isLt]
  rw [h1, mul_comm y.val (collapseBlockSz L₁), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

public theorem collapseColOf_tag {L₁ s₂ : ℕ} (hL₁ : 0 < L₁) (y : Fin s₂) (tag : ℕ)
    (htag : tag < L₁ + 2) (c : Fin L₁) :
    (((collapseColOf y tag htag c).val - 1) % collapseBlockSz L₁) / L₁ = tag := by
  rw [collapseColOf_rem y tag htag c, mul_comm tag L₁, Nat.mul_add_div hL₁,
    Nat.div_eq_of_lt c.isLt, add_zero]

public theorem collapseColOf_col {L₁ s₂ : ℕ} (y : Fin s₂) (tag : ℕ) (htag : tag < L₁ + 2)
    (c : Fin L₁) :
    (((collapseColOf y tag htag c).val - 1) % collapseBlockSz L₁) % L₁ = c.val := by
  rw [collapseColOf_rem y tag htag c, mul_comm tag L₁, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- Successor decision tree of the `SoPL_{L₁} + EoL_{s₂} → EoPL_L` gadget. -/
@[expose] public def collapseSuccDT {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) :
    DecisionTree ι (Option (Fin (collapseL L₁ s₂))) :=
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero (NeZero.ne s₂)
  if hc0 : u.2.val = 0 then
    if hr : u.1.val + 1 < L₁ then DecisionTree.leaf (some (collapseZL L₁ s₂))
    else if hr1 : u.1.val = L₁ - 1 then
      (dtLineOut F₂.succ F₂.pred ⟨0, hs₂_pos⟩).map fun outOpt =>
        match outOpt with
        | some w => some (collapseFwdCol w ⟨0, hL₁_pos⟩)
        | none => none
    else DecisionTree.leaf none
  else
    let idx := u.2.val - 1
    let yv := idx / collapseBlockSz L₁
    let rem := idx % collapseBlockSz L₁
    let tag := rem / L₁
    let cv := rem % L₁
    if hy : yv < s₂ then
      if hy0 : yv = 0 then DecisionTree.leaf none
      else
        let yF : Fin s₂ := ⟨yv, hy⟩
        let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
        if htag0 : tag = 0 then
          if hr : u.1.val < L₁ then
            let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
            if hp0c0 : pF.val = 0 ∧ cF.val = 0 then
              (dtLineOut F₂.succ F₂.pred yF).bind fun outOpt =>
                match outOpt with
                | some w => DecisionTree.leaf (some (collapseFwdCol w ⟨0, hL₁_pos⟩))
                | none =>
                  (dtLineIn F₂.succ F₂.pred yF).map fun inOpt =>
                    match inOpt with
                    | some _ => none
                    | none => some (collapseFwdCol yF ⟨0, hL₁_pos⟩)
            else
              (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                match predOpt with
                | some a => DecisionTree.leaf (some (collapseRevCol yF a))
                | none =>
                  (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                    match actOpt with
                    | none => none
                    | some _ =>
                      if pF.val = 0 then some (collapseFwdCol yF cF)
                      else some (collapseWireCol yF pF cF)
          else DecisionTree.leaf none
        else if htag1 : tag = 1 then
          if hr1 : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁ then
            let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
            (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
              match actOpt with
              | none => none
              | some k => some (collapseFwdCol yF k)
          else DecisionTree.leaf none
        else if htagW : 3 ≤ tag ∧ tag < L₁ + 2 then
          let pF : Fin L₁ := ⟨tag - 2, by omega⟩
          if hrW : L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 then
            (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
              match predOpt with
              | some _ => DecisionTree.leaf none
              | none =>
                (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                  match actOpt with
                  | none => none
                  | some _ =>
                    if u.1.val = L₁ + pF.val - 1 then some (collapseFwdCol yF cF)
                    else some (collapseWireCol yF pF cF)
          else DecisionTree.leaf none
        else DecisionTree.leaf none
    else DecisionTree.leaf none

/-- Predecessor decision tree of the `SoPL_{L₁} + EoL_{s₂} → EoPL_L` gadget. -/
@[expose] public def collapsePredDT {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) :
    DecisionTree ι (Option (Fin (collapseL L₁ s₂))) :=
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  if hc0 : u.2.val = 0 then
    if hr : 0 < u.1.val ∧ u.1.val < L₁ then DecisionTree.leaf (some (collapseZL L₁ s₂))
    else DecisionTree.leaf none
  else
    let idx := u.2.val - 1
    let yv := idx / collapseBlockSz L₁
    let rem := idx % collapseBlockSz L₁
    let tag := rem / L₁
    let cv := rem % L₁
    if hy : yv < s₂ then
      if hy0 : yv = 0 then DecisionTree.leaf none
      else
        let yF : Fin s₂ := ⟨yv, hy⟩
        let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
        if htag0 : tag = 0 then
          if hr : 0 < u.1.val ∧ u.1.val < L₁ then
            let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
            (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
              match actOpt with
              | none => none
              | some k => some (collapseRevCol yF k)
          else DecisionTree.leaf none
        else if htag1 : tag = 1 then
          if hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ then
            let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
            if hp0c0 : pF.val = 0 ∧ cF.val = 0 then
              (dtLineIn F₂.succ F₂.pred yF).bind fun inOpt =>
                match inOpt with
                | some w =>
                  DecisionTree.leaf
                    (some (if w.val = 0 then collapseZL L₁ s₂
                      else collapseRevCol w ⟨0, hL₁_pos⟩))
                | none =>
                  (dtLineOut F₂.succ F₂.pred yF).map fun outOpt =>
                    match outOpt with
                    | some _ => none
                    | none => some (collapseRevCol yF ⟨0, hL₁_pos⟩)
            else
              (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                match predOpt with
                | some a => DecisionTree.leaf (some (collapseFwdCol yF a))
                | none =>
                  (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                    match actOpt with
                    | none => none
                    | some _ =>
                      if pF.val = 0 then some (collapseRevCol yF cF)
                      else some (collapseWireCol yF pF cF)
          else DecisionTree.leaf none
        else if htagW : 3 ≤ tag ∧ tag < L₁ + 2 then
          let pF : Fin L₁ := ⟨tag - 2, by omega⟩
          if hrW : L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 then
            (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
              match predOpt with
              | some _ => DecisionTree.leaf none
              | none =>
                (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                  match actOpt with
                  | none => none
                  | some _ =>
                    if u.1.val = L₁ - pF.val then some (collapseRevCol yF cF)
                    else some (collapseWireCol yF pF cF)
          else DecisionTree.leaf none
        else DecisionTree.leaf none
    else DecisionTree.leaf none

/-- Solution decision tree of the `SoPL_{L₁} + EoL_{s₂} → EoPL_L` gadget. -/
@[expose] public def collapseSolDT {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) : DecisionTree ι O :=
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero (NeZero.ne s₂)
  let defOut : DecisionTree ι O := F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)
  if u.2.val = 0 then F₂.sol ⟨0, hs₂_pos⟩
  else
    let idx := u.2.val - 1
    let yv := idx / collapseBlockSz L₁
    let rem := idx % collapseBlockSz L₁
    let tag := rem / L₁
    let cv := rem % L₁
    if hy : yv < s₂ then
      let yF : Fin s₂ := ⟨yv, hy⟩
      let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
      if tag = 0 then
        if hr : u.1.val < L₁ then
          let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
          if pF.val = 0 ∧ cF.val = 0 then
            (dtGridAct F₁.succ F₁.pred (pF, cF)).bind fun actOpt =>
              match actOpt with
              | none => F₁.sol (pF, cF)
              | some _ => F₂.sol yF
          else F₁.sol (pF, cF)
        else defOut
      else if tag = 1 then
        if hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ then
          let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
          if pF.val = 0 ∧ cF.val = 0 then
            (dtGridAct F₁.succ F₁.pred (pF, cF)).bind fun actOpt =>
              match actOpt with
              | none => F₁.sol (pF, cF)
              | some _ => F₂.sol yF
          else F₁.sol (pF, cF)
        else defOut
      else defOut
    else defOut

/-! ## Direct column-evaluation lemmas for `collapsePredDT` and `collapseSuccDT` -/

public theorem collapseSuccDT_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val = 0) :
    collapseSuccDT F₁ F₂ u =
      have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
      have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero (NeZero.ne s₂)
      if u.1.val + 1 < L₁ then DecisionTree.leaf (some (collapseZL L₁ s₂))
      else if u.1.val = L₁ - 1 then
        (dtLineOut F₂.succ F₂.pred ⟨0, hs₂_pos⟩).map fun outOpt =>
          match outOpt with
          | some w => some (collapseFwdCol w ⟨0, hL₁_pos⟩)
          | none => none
      else DecisionTree.leaf none := by
  unfold collapseSuccDT
  simp [hc0]

public theorem collapseSuccDT_ne_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val ≠ 0) :
    collapseSuccDT F₁ F₂ u =
      have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
      let idx := u.2.val - 1
      let yv := idx / collapseBlockSz L₁
      let rem := idx % collapseBlockSz L₁
      let tag := rem / L₁
      let cv := rem % L₁
      if hy : yv < s₂ then
        if yv = 0 then DecisionTree.leaf none
        else
          let yF : Fin s₂ := ⟨yv, hy⟩
          let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
          if tag = 0 then
            if hr : u.1.val < L₁ then
              let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
              if pF.val = 0 ∧ cF.val = 0 then
                (dtLineOut F₂.succ F₂.pred yF).bind fun outOpt =>
                  match outOpt with
                  | some w => DecisionTree.leaf (some (collapseFwdCol w ⟨0, hL₁_pos⟩))
                  | none =>
                    (dtLineIn F₂.succ F₂.pred yF).map fun inOpt =>
                      match inOpt with
                      | some _ => none
                      | none => some (collapseFwdCol yF ⟨0, hL₁_pos⟩)
              else
                (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                  match predOpt with
                  | some a => DecisionTree.leaf (some (collapseRevCol yF a))
                  | none =>
                    (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                      match actOpt with
                      | none => none
                      | some _ =>
                        if pF.val = 0 then some (collapseFwdCol yF cF)
                        else some (collapseWireCol yF pF cF)
            else DecisionTree.leaf none
          else if tag = 1 then
            if hr1 : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁ then
              let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
              (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                match actOpt with
                | none => none
                | some k => some (collapseFwdCol yF k)
            else DecisionTree.leaf none
          else if htagW : 3 ≤ tag ∧ tag < L₁ + 2 then
            let pF : Fin L₁ := ⟨tag - 2, by omega⟩
            if L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 then
              (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                match predOpt with
                | some _ => DecisionTree.leaf none
                | none =>
                  (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                    match actOpt with
                    | none => none
                    | some _ =>
                      if u.1.val = L₁ + pF.val - 1 then some (collapseFwdCol yF cF)
                      else some (collapseWireCol yF pF cF)
            else DecisionTree.leaf none
          else DecisionTree.leaf none
      else DecisionTree.leaf none := by
  unfold collapseSuccDT
  rw [dite_eq_right hc0]
  simp only [dite_eq_ite]

public theorem collapsePredDT_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val = 0) :
    collapsePredDT F₁ F₂ u =
      if 0 < u.1.val ∧ u.1.val < L₁ then DecisionTree.leaf (some (collapseZL L₁ s₂))
      else DecisionTree.leaf none := by
  unfold collapsePredDT
  simp [hc0]

public theorem collapsePredDT_ne_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val ≠ 0) :
    collapsePredDT F₁ F₂ u =
      have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
      let yv := (u.2.val - 1) / collapseBlockSz L₁
      let rem := (u.2.val - 1) % collapseBlockSz L₁
      let tag := rem / L₁
      let cv := rem % L₁
      if hy : yv < s₂ then
        if yv = 0 then DecisionTree.leaf none
        else
          let yF : Fin s₂ := ⟨yv, hy⟩
          let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
          if tag = 0 then
            if hr : 0 < u.1.val ∧ u.1.val < L₁ then
              let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
              (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                match actOpt with
                | none => none
                | some k => some (collapseRevCol yF k)
            else DecisionTree.leaf none
          else if tag = 1 then
            if hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ then
              let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
              if pF.val = 0 ∧ cF.val = 0 then
                (dtLineIn F₂.succ F₂.pred yF).bind fun inOpt =>
                  match inOpt with
                  | some w =>
                    DecisionTree.leaf
                      (some (if w.val = 0 then collapseZL L₁ s₂
                        else collapseRevCol w ⟨0, hL₁_pos⟩))
                  | none =>
                    (dtLineOut F₂.succ F₂.pred yF).map fun outOpt =>
                      match outOpt with
                      | some _ => none
                      | none => some (collapseRevCol yF ⟨0, hL₁_pos⟩)
              else
                (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                  match predOpt with
                  | some a => DecisionTree.leaf (some (collapseFwdCol yF a))
                  | none =>
                    (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                      match actOpt with
                      | none => none
                      | some _ =>
                        if pF.val = 0 then some (collapseRevCol yF cF)
                        else some (collapseWireCol yF pF cF)
            else DecisionTree.leaf none
          else if htagW : 3 ≤ tag ∧ tag < L₁ + 2 then
            let pF : Fin L₁ := ⟨tag - 2, by omega⟩
            if L₁ - pF.val ≤ u.1.val ∧ u.1.val ≤ L₁ + pF.val - 1 then
              (dtGridPredAct F₁.succ F₁.pred (pF, cF)).bind fun predOpt =>
                match predOpt with
                | some _ => DecisionTree.leaf none
                | none =>
                  (dtGridAct F₁.succ F₁.pred (pF, cF)).map fun actOpt =>
                    match actOpt with
                    | none => none
                    | some _ =>
                      if u.1.val = L₁ - pF.val then some (collapseRevCol yF cF)
                      else some (collapseWireCol yF pF cF)
            else DecisionTree.leaf none
          else DecisionTree.leaf none
      else DecisionTree.leaf none := by
  unfold collapsePredDT
  rw [dite_eq_right hc0]
  simp only [dite_eq_ite]

public theorem collapseSolDT_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val = 0) :
    collapseSolDT F₁ F₂ u = F₂.sol ⟨0, Nat.pos_of_ne_zero (NeZero.ne s₂)⟩ := by
  unfold collapseSolDT
  simp [hc0]

public theorem collapseSolDT_ne_col0 {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (u : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (hc0 : u.2.val ≠ 0) :
    collapseSolDT F₁ F₂ u =
      have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
      let defOut : DecisionTree ι O := F₁.sol (⟨0, hL₁_pos⟩, ⟨0, hL₁_pos⟩)
      let yv := (u.2.val - 1) / collapseBlockSz L₁
      let rem := (u.2.val - 1) % collapseBlockSz L₁
      let tag := rem / L₁
      let cv := rem % L₁
      if hy : yv < s₂ then
        let yF : Fin s₂ := ⟨yv, hy⟩
        let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
        if tag = 0 then
          if hr : u.1.val < L₁ then
            let pF : Fin L₁ := ⟨L₁ - 1 - u.1.val, by omega⟩
            if pF.val = 0 ∧ cF.val = 0 then
              (dtGridAct F₁.succ F₁.pred (pF, cF)).bind fun actOpt =>
                match actOpt with
                | none => F₁.sol (pF, cF)
                | some _ => F₂.sol yF
            else F₁.sol (pF, cF)
          else defOut
        else if tag = 1 then
          if hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁ then
            let pF : Fin L₁ := ⟨u.1.val - L₁, by omega⟩
            if pF.val = 0 ∧ cF.val = 0 then
              (dtGridAct F₁.succ F₁.pred (pF, cF)).bind fun actOpt =>
                match actOpt with
                | none => F₁.sol (pF, cF)
                | some _ => F₂.sol yF
            else F₁.sol (pF, cF)
          else defOut
        else defOut
      else defOut := by
  unfold collapseSolDT
  rw [ite_eq_right hc0]

public theorem collapsePredDT_revCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (c : Fin L₁)
    (hr : 0 < r.val ∧ r.val < L₁) :
    collapsePredDT F₁ F₂ (r, collapseRevCol y c) =
      (dtGridAct F₁.succ F₁.pred (⟨L₁ - 1 - r.val, by omega⟩, c)).map fun actOpt =>
        match actOpt with | none => none | some k => some (collapseRevCol y k) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y 0 (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y 0 (by omega) c
  have htag := collapseColOf_tag hL₁_pos y 0 (by omega) c
  have hcol := collapseColOf_col y 0 (by omega) c
  simp only [collapsePredDT, collapseRevCol, hne0, hdiv, htag, hcol, y.isLt, hy0, hr, and_self,
    ↓reduceDIte]

public theorem collapsePredDT_fwdCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (c : Fin L₁)
    (hr1 : L₁ ≤ r.val ∧ r.val < 2 * L₁) :
    collapsePredDT F₁ F₂ (r, collapseFwdCol y c) =
      let pF : Fin L₁ := ⟨r.val - L₁, by omega⟩
      if pF.val = 0 ∧ c.val = 0 then
        (dtLineIn F₂.succ F₂.pred y).bind fun inOpt =>
          match inOpt with
          | some w =>
            DecisionTree.leaf
              (some (if w.val = 0 then collapseZL L₁ s₂
                else collapseRevCol w ⟨0, Nat.pos_of_ne_zero (NeZero.ne L₁)⟩))
          | none =>
            (dtLineOut F₂.succ F₂.pred y).map fun outOpt =>
              match outOpt with
              | some _ => none
              | none => some (collapseRevCol y ⟨0, Nat.pos_of_ne_zero (NeZero.ne L₁)⟩)
      else
        (dtGridPredAct F₁.succ F₁.pred (pF, c)).bind fun predOpt =>
          match predOpt with
          | some a => DecisionTree.leaf (some (collapseFwdCol y a))
          | none =>
            (dtGridAct F₁.succ F₁.pred (pF, c)).map fun actOpt =>
              match actOpt with
              | none => none
              | some _ =>
                if pF.val = 0 then some (collapseRevCol y c)
                else some (collapseWireCol y pF c) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y 1 (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y 1 (by omega) c
  have htag := collapseColOf_tag hL₁_pos y 1 (by omega) c
  have hcol := collapseColOf_col y 1 (by omega) c
  simp only [collapsePredDT, collapseFwdCol, hne0, hdiv, htag, hcol, y.isLt, hy0, hr1, and_self,
    show ¬ (1 = 0) by decide, ↓reduceDIte, Fin.eta]
  by_cases h00 : r.val - L₁ = 0 ∧ c.val = 0 <;>
    simp only [h00, and_self, ↓reduceDIte, ↓reduceIte]

public theorem collapsePredDT_wireCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (p c : Fin L₁) (hp : 0 < p.val)
    (hrW : L₁ - p.val ≤ r.val ∧ r.val ≤ L₁ + p.val - 1) :
    collapsePredDT F₁ F₂ (r, collapseWireCol y p c) =
      (dtGridPredAct F₁.succ F₁.pred (p, c)).bind fun predOpt =>
        match predOpt with
        | some _ => DecisionTree.leaf none
        | none =>
          (dtGridAct F₁.succ F₁.pred (p, c)).map fun actOpt =>
            match actOpt with
            | none => none
            | some _ =>
              if r.val = L₁ - p.val then some (collapseRevCol y c)
              else some (collapseWireCol y p c) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y (2 + p.val) (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y (2 + p.val) (by omega) c
  have htag := collapseColOf_tag hL₁_pos y (2 + p.val) (by omega) c
  have hcol := collapseColOf_col y (2 + p.val) (by omega) c
  have h2p : 2 + p.val - 2 = p.val := by omega
  simp only [collapsePredDT, collapseWireCol, hne0, hdiv, htag, hcol, y.isLt, hy0,
    show ¬ (2 + p.val = 0) by omega, show ¬ (2 + p.val = 1) by omega,
    show 3 ≤ 2 + p.val by omega, show 2 + p.val < L₁ + 2 by omega, and_self, h2p,
    hrW, ↓reduceDIte, Fin.eta]

public theorem collapseSuccDT_revCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (c : Fin L₁) (hr : r.val < L₁) :
    collapseSuccDT F₁ F₂ (r, collapseRevCol y c) =
      let pF : Fin L₁ := ⟨L₁ - 1 - r.val, by omega⟩
      if pF.val = 0 ∧ c.val = 0 then
        (dtLineOut F₂.succ F₂.pred y).bind fun outOpt =>
          match outOpt with
          | some w =>
            DecisionTree.leaf (some (collapseFwdCol w ⟨0, Nat.pos_of_ne_zero (NeZero.ne L₁)⟩))
          | none =>
            (dtLineIn F₂.succ F₂.pred y).map fun inOpt =>
              match inOpt with
              | some _ => none
              | none => some (collapseFwdCol y ⟨0, Nat.pos_of_ne_zero (NeZero.ne L₁)⟩)
      else
        (dtGridPredAct F₁.succ F₁.pred (pF, c)).bind fun predOpt =>
          match predOpt with
          | some a => DecisionTree.leaf (some (collapseRevCol y a))
          | none =>
            (dtGridAct F₁.succ F₁.pred (pF, c)).map fun actOpt =>
              match actOpt with
              | none => none
              | some _ =>
                if pF.val = 0 then some (collapseFwdCol y c)
                else some (collapseWireCol y pF c) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y 0 (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y 0 (by omega) c
  have htag := collapseColOf_tag hL₁_pos y 0 (by omega) c
  have hcol := collapseColOf_col y 0 (by omega) c
  simp only [collapseSuccDT, collapseRevCol, hne0, hdiv, htag, hcol, y.isLt, hy0, hr,
    ↓reduceDIte, Fin.eta]
  by_cases h00 : L₁ - 1 - r.val = 0 ∧ c.val = 0 <;>
    simp only [h00, and_self, ↓reduceDIte, ↓reduceIte]

public theorem collapseSuccDT_fwdCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (c : Fin L₁)
    (hr1 : L₁ ≤ r.val ∧ r.val + 1 < 2 * L₁) :
    collapseSuccDT F₁ F₂ (r, collapseFwdCol y c) =
      (dtGridAct F₁.succ F₁.pred (⟨r.val - L₁, by omega⟩, c)).map fun actOpt =>
        match actOpt with | none => none | some k => some (collapseFwdCol y k) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y 1 (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y 1 (by omega) c
  have htag := collapseColOf_tag hL₁_pos y 1 (by omega) c
  have hcol := collapseColOf_col y 1 (by omega) c
  simp only [collapseSuccDT, collapseFwdCol, hne0, hdiv, htag, hcol, y.isLt, hy0,
    show ¬ (1 = 0) by decide, hr1, and_self, ↓reduceDIte, Fin.eta]

public theorem collapseSuccDT_wireCol {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (r : Fin (collapseL L₁ s₂)) (y : Fin s₂) (hy0 : y.val ≠ 0) (p c : Fin L₁) (hp : 0 < p.val)
    (hrW : L₁ - p.val ≤ r.val ∧ r.val ≤ L₁ + p.val - 1) :
    collapseSuccDT F₁ F₂ (r, collapseWireCol y p c) =
      (dtGridPredAct F₁.succ F₁.pred (p, c)).bind fun predOpt =>
        match predOpt with
        | some _ => DecisionTree.leaf none
        | none =>
          (dtGridAct F₁.succ F₁.pred (p, c)).map fun actOpt =>
            match actOpt with
            | none => none
            | some _ =>
              if r.val = L₁ + p.val - 1 then some (collapseFwdCol y c)
              else some (collapseWireCol y p c) := by
  have hL₁_pos : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hne0 := collapseColOf_ne0 y (2 + p.val) (by omega) c
  have hdiv := collapseColOf_div hL₁_pos y (2 + p.val) (by omega) c
  have htag := collapseColOf_tag hL₁_pos y (2 + p.val) (by omega) c
  have hcol := collapseColOf_col y (2 + p.val) (by omega) c
  have h2p : 2 + p.val - 2 = p.val := by omega
  simp only [collapseSuccDT, collapseWireCol, hne0, hdiv, htag, hcol, y.isLt, hy0,
    show ¬ (2 + p.val = 0) by omega, show ¬ (2 + p.val = 1) by omega,
    show 3 ≤ 2 + p.val by omega, show 2 + p.val < L₁ + 2 by omega, and_self, h2p,
    hrW, ↓reduceDIte, Fin.eta]

/-! ## Bidirectional edge matching between `collapseSuccDT` and `collapsePredDT` -/

private theorem collapseColOf_decode_eq {L₁ s₂ : ℕ} (hL₁_pos : 0 < L₁)
    (c : Fin (collapseL L₁ s₂)) (hc0 : c.val ≠ 0)
    (hy : (c.val - 1) / collapseBlockSz L₁ < s₂)
    (htag : ((c.val - 1) % collapseBlockSz L₁) / L₁ < L₁ + 2) :
    collapseColOf ⟨(c.val - 1) / collapseBlockSz L₁, hy⟩
      (((c.val - 1) % collapseBlockSz L₁) / L₁) htag
      ⟨((c.val - 1) % collapseBlockSz L₁) % L₁, Nat.mod_lt _ hL₁_pos⟩ = c := by
  apply Fin.ext; dsimp only [collapseColOf]
  set idx := c.val - 1
  set rem := idx % collapseBlockSz L₁
  have h1 := Nat.div_add_mod idx (collapseBlockSz L₁)
  have h2 := Nat.div_add_mod rem L₁
  have hm1 : collapseBlockSz L₁ * (idx / collapseBlockSz L₁) =
      (idx / collapseBlockSz L₁) * collapseBlockSz L₁ := mul_comm _ _
  have hm2 : L₁ * (rem / L₁) = (rem / L₁) * L₁ := mul_comm _ _
  omega

/-- Every valid edge of `collapseSuccDT` is matched by `collapsePredDT` on the next row. -/
public theorem collapse_succ_matched {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂] (hL₁2 : 2 ≤ L₁) (hs₂2 : 2 ≤ s₂)
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true) (x : ι → Bool)
    (v : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (c' : Fin (collapseL L₁ s₂))
    (hs : (collapseSuccDT F₁ F₂ v).eval x = some c') :
    ∃ hlt : v.1.val + 1 < collapseL L₁ s₂,
      (collapsePredDT F₁ F₂ (⟨v.1.val + 1, hlt⟩, c')).eval x = some v.2 := by
  have hL₁_pos : 0 < L₁ := by omega
  have hs₂_pos : 0 < s₂ := by omega
  have h2L₁_lt : 2 * L₁ < collapseL L₁ s₂ := by
    dsimp only [collapseL]
    have : 2 * L₁ * 4 ≤ s₂ * L₁ * (L₁ + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right L₁ hs₂2) (by omega)
    omega
  by_cases hc0 : v.2.val = 0
  · have hv2 : v.2 = collapseZL L₁ s₂ := Fin.ext hc0
    simp only [collapseSuccDT, hc0, ↓reduceDIte] at hs
    by_cases hr : v.1.val + 1 < L₁
    · simp only [hr, ↓reduceDIte, DecisionTree.eval_leaf, Option.some.injEq] at hs
      subst hs
      refine ⟨by omega, ?_⟩
      simp only [collapsePredDT, collapseZL, Nat.succ_pos, hr, and_self, ↓reduceDIte,
        DecisionTree.eval_leaf, hv2]
    · simp only [hr, ↓reduceDIte] at hs
      by_cases hr1 : v.1.val = L₁ - 1
      · simp only [hr1, ↓reduceDIte, DecisionTree.eval_map] at hs
        cases hout : (dtLineOut F₂.succ F₂.pred ⟨0, hs₂_pos⟩).eval x with
        | none => rw [hout] at hs; cases hs
        | some w =>
          rw [hout] at hs; simp only [Option.some.injEq] at hs; subst hs
          obtain ⟨hws, hwne0, hwp⟩ := (eval_dtLineOut_eq_some x ⟨0, hs₂_pos⟩ w).mp hout
          refine ⟨by omega, ?_⟩
          have hin_w : (dtLineIn F₂.succ F₂.pred w).eval x = some ⟨0, hs₂_pos⟩ :=
            (eval_dtLineIn_eq_some x w ⟨0, hs₂_pos⟩).mpr ⟨hwne0, hwp.symm, hws.symm⟩
          rw [collapsePredDT_fwdCol F₁ F₂ _ w hwne0 ⟨0, hL₁_pos⟩ (by dsimp; omega)]
          simp only [show v.1.val + 1 - L₁ = 0 by omega, and_self, ↓reduceIte,
            DecisionTree.eval_bind, hin_w, DecisionTree.eval_leaf, hv2]
      · simp [hr1, DecisionTree.eval_leaf] at hs
  · dsimp only [collapseSuccDT] at hs
    rw [dite_eq_right hc0] at hs
    let idx := v.2.val - 1
    let yv := idx / collapseBlockSz L₁
    let rem := idx % collapseBlockSz L₁
    let tag := rem / L₁
    let cv := rem % L₁
    by_cases hy : yv < s₂
    · rw [dite_eq_left hy] at hs
      by_cases hy0 : yv = 0
      · rw [dite_eq_left hy0, DecisionTree.eval_leaf] at hs; cases hs
      · rw [dite_eq_right hy0] at hs
        let yF : Fin s₂ := ⟨yv, hy⟩
        let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
        by_cases htag0 : tag = 0
        · rw [dite_eq_left htag0] at hs
          by_cases hr : v.1.val < L₁
          · rw [dite_eq_left hr] at hs
            let pF : Fin L₁ := ⟨L₁ - 1 - v.1.val, by omega⟩
            have hv2_rev : collapseRevCol yF cF = v.2 := by
              have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy
                (by dsimp only [tag, rem, idx] at htag0; omega)
              apply Fin.ext
              have hval := congrArg Fin.val hdec
              dsimp only [collapseRevCol, collapseColOf, yF, cF, yv, rem, tag, cv,
                idx] at htag0 hval ⊢
              rw [htag0] at hval; exact hval
            by_cases hp0c0 : pF.val = 0 ∧ cF.val = 0
            · rw [dite_eq_left hp0c0, DecisionTree.eval_bind] at hs
              have hc0' : cF = ⟨0, hL₁_pos⟩ := Fin.ext hp0c0.2
              rw [hc0'] at hv2_rev
              cases hout : (dtLineOut F₂.succ F₂.pred yF).eval x with
              | some w =>
                rw [hout] at hs; simp only [DecisionTree.eval_leaf, Option.some.injEq] at hs
                subst hs
                obtain ⟨hws, hwne0, hwp⟩ := (eval_dtLineOut_eq_some x yF w).mp hout
                have hin_w : (dtLineIn F₂.succ F₂.pred w).eval x = some yF :=
                  (eval_dtLineIn_eq_some x w yF).mpr ⟨hwne0, hwp.symm, hws.symm⟩
                refine ⟨by omega, ?_⟩
                rw [collapsePredDT_fwdCol F₁ F₂ _ w hwne0 ⟨0, hL₁_pos⟩
                  (by dsimp [pF] at hp0c0 ⊢; omega)]
                simp only [show v.1.val + 1 - L₁ = 0 by dsimp [pF] at hp0c0; omega, and_self,
                  ↓reduceIte, DecisionTree.eval_bind, hin_w, DecisionTree.eval_leaf, yF, hy0,
                  hv2_rev]
              | none =>
                rw [hout] at hs; dsimp only at hs; rw [DecisionTree.eval_map] at hs
                cases hin : (dtLineIn F₂.succ F₂.pred yF).eval x with
                | some _ => rw [hin] at hs; cases hs
                | none =>
                  rw [hin] at hs; simp only [Option.some.injEq] at hs; subst hs
                  refine ⟨by omega, ?_⟩
                  rw [collapsePredDT_fwdCol F₁ F₂ _ yF hy0 ⟨0, hL₁_pos⟩
                    (by dsimp [pF] at hp0c0 ⊢; omega)]
                  simp only [show v.1.val + 1 - L₁ = 0 by dsimp [pF] at hp0c0; omega, and_self,
                    ↓reduceIte, DecisionTree.eval_bind, hin, DecisionTree.eval_map, hout, hv2_rev]
            · rw [dite_eq_right hp0c0, DecisionTree.eval_bind] at hs
              cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
              | some a =>
                rw [hpr] at hs; simp only [DecisionTree.eval_leaf, Option.some.injEq] at hs
                subst hs
                obtain ⟨hp_pos, hp_ev, hs_ev⟩ :=
                  (eval_dtGridPredAct_eq_some x (pF, cF) a).mp hpr
                have hr1_lt : v.1.val + 1 < L₁ := by dsimp [pF] at hp_pos; omega
                refine ⟨by omega, ?_⟩
                rw [collapsePredDT_revCol F₁ F₂ _ yF hy0 a ⟨Nat.succ_pos _, hr1_lt⟩,
                  DecisionTree.eval_map]
                have hp_prev : (⟨L₁ - 1 - (v.1.val + 1), by omega⟩ : Fin L₁) =
                    ⟨pF.val - 1, by omega⟩ := Fin.ext (by dsimp [pF]; omega)
                have hact_a : (dtGridAct F₁.succ F₁.pred (⟨pF.val - 1, by omega⟩, a)).eval x =
                    some cF := by
                  rw [eval_dtGridAct_eq_some]
                  refine ⟨hs_ev, fun hlt => ?_⟩
                  have : (⟨pF.val - 1 + 1, hlt⟩ : Fin L₁) = pF :=
                    Fin.ext (by dsimp [pF] at hp_pos ⊢; omega)
                  rw [this]; exact hp_ev
                rw [hp_prev, hact_a]; dsimp only; rw [hv2_rev]
              | none =>
                rw [hpr] at hs; dsimp only at hs; rw [DecisionTree.eval_map] at hs
                cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                | none => rw [hact] at hs; cases hs
                | some k =>
                  rw [hact] at hs; dsimp only at hs
                  by_cases hp0 : pF.val = 0
                  · rw [ite_eq_left hp0] at hs; simp only [Option.some.injEq] at hs; subst hs
                    have hc_ne0 : cF.val ≠ 0 := fun h0 => hp0c0 ⟨hp0, h0⟩
                    refine ⟨by omega, ?_⟩
                    rw [collapsePredDT_fwdCol F₁ F₂ _ yF hy0 cF
                      (by dsimp [pF] at hp0 ⊢; omega)]
                    have hp0_eq : (⟨v.1.val + 1 - L₁, by dsimp [pF] at hp0; omega⟩ : Fin L₁) =
                        pF := Fin.ext (by dsimp [pF] at hp0 ⊢; omega)
                    dsimp only
                    rw [ite_eq_right (fun h : (v.1.val + 1 - L₁ = 0 ∧ cF.val = 0) => hc_ne0 h.2)]
                    simp only [hp0_eq, DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact]
                    simp only [show v.1.val + 1 - L₁ = 0 by dsimp [pF] at hp0; omega,
                      ↓reduceIte, hv2_rev]
                  · rw [ite_eq_right hp0] at hs; simp only [Option.some.injEq] at hs; subst hs
                    have hp_pos : 0 < pF.val := Nat.pos_of_ne_zero hp0
                    refine ⟨by omega, ?_⟩
                    have hp_val : pF.val = L₁ - 1 - v.1.val := rfl
                    rw [collapsePredDT_wireCol F₁ F₂ _ yF hy0 pF cF hp_pos (by dsimp; omega)]
                    simp only [DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                      show v.1.val + 1 = L₁ - pF.val by omega, ↓reduceIte, hv2_rev]
          · rw [dite_eq_right hr, DecisionTree.eval_leaf] at hs; cases hs
        · rw [dite_eq_right htag0] at hs
          by_cases htag1 : tag = 1
          · rw [dite_eq_left htag1] at hs
            by_cases hr1 : L₁ ≤ v.1.val ∧ v.1.val + 1 < 2 * L₁
            · rw [dite_eq_left hr1, DecisionTree.eval_map] at hs
              let pF : Fin L₁ := ⟨v.1.val - L₁, by omega⟩
              cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
              | none => rw [hact] at hs; cases hs
              | some k =>
                rw [hact] at hs; simp only [Option.some.injEq] at hs; subst hs
                obtain ⟨hs_ev, hp_ev⟩ := (eval_dtGridAct_eq_some x (pF, cF) k).mp hact
                have hp_lt : pF.val + 1 < L₁ := by dsimp [pF]; omega
                have hv2_fwd : collapseFwdCol yF cF = v.2 := by
                  have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy
                    (by dsimp only [tag, rem, idx] at htag1; omega)
                  apply Fin.ext
                  have hval := congrArg Fin.val hdec
                  dsimp only [collapseFwdCol, collapseColOf, yF, cF, yv, rem, tag, cv,
                    idx] at htag1 hval ⊢
                  rw [htag1] at hval; exact hval
                refine ⟨by omega, ?_⟩
                rw [collapsePredDT_fwdCol F₁ F₂ _ yF hy0 k (by dsimp; omega)]
                have hp_next : (⟨v.1.val + 1 - L₁, by omega⟩ : Fin L₁) =
                    ⟨pF.val + 1, hp_lt⟩ := Fin.ext (by dsimp [pF]; omega)
                have hpr_k : (dtGridPredAct F₁.succ F₁.pred (⟨pF.val + 1, hp_lt⟩, k)).eval x =
                    some cF := by
                  rw [eval_dtGridPredAct_eq_some]
                  refine ⟨Nat.succ_pos _, hp_ev hp_lt, ?_⟩
                  have : (⟨pF.val + 1 - 1, by omega⟩ : Fin L₁) = pF := Fin.ext (by simp)
                  rw [this]; exact hs_ev
                dsimp only
                rw [ite_eq_right (fun h : (v.1.val + 1 - L₁ = 0 ∧ k.val = 0) => by
                  have := h.1; omega)]
                simp only [hp_next, DecisionTree.eval_bind, hpr_k, DecisionTree.eval_leaf, hv2_fwd]
            · rw [dite_eq_right hr1, DecisionTree.eval_leaf] at hs; cases hs
          · rw [dite_eq_right htag1] at hs
            by_cases htagW : 3 ≤ tag ∧ tag < L₁ + 2
            · rw [dite_eq_left htagW] at hs
              let pF : Fin L₁ := ⟨tag - 2, by omega⟩
              have hp_pos : 0 < pF.val := by dsimp [pF]; omega
              by_cases hrW : L₁ - pF.val ≤ v.1.val ∧ v.1.val ≤ L₁ + pF.val - 1
              · rw [dite_eq_left hrW, DecisionTree.eval_bind] at hs
                cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
                | some _ => rw [hpr] at hs; simp [DecisionTree.eval_leaf] at hs
                | none =>
                  rw [hpr] at hs; dsimp only at hs; rw [DecisionTree.eval_map] at hs
                  cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                  | none => rw [hact] at hs; cases hs
                  | some k =>
                    rw [hact] at hs; dsimp only at hs
                    have hv2_wire : collapseWireCol yF pF cF = v.2 := by
                      have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy htagW.2
                      apply Fin.ext
                      have hval := congrArg Fin.val hdec
                      dsimp only [collapseWireCol, collapseColOf, yF, cF, pF, yv, rem, tag, cv,
                        idx] at hval ⊢
                      have ht : 2 + ((v.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) =
                          (v.2.val - 1) % collapseBlockSz L₁ / L₁ := by
                        dsimp only [tag, rem, idx] at htagW; omega
                      rw [ht]; exact hval
                    by_cases hbot : v.1.val = L₁ + pF.val - 1
                    · rw [ite_eq_left hbot] at hs; simp only [Option.some.injEq] at hs; subst hs
                      refine ⟨by omega, ?_⟩
                      rw [collapsePredDT_fwdCol F₁ F₂ _ yF hy0 cF
                        (by have := pF.isLt; dsimp; omega)]
                      have hp_eq : (⟨v.1.val + 1 - L₁, by have := pF.isLt; omega⟩ : Fin L₁) =
                          pF := Fin.ext (by dsimp; omega)
                      dsimp only
                      rw [ite_eq_right (fun h : (v.1.val + 1 - L₁ = 0 ∧ cF.val = 0) => by
                        have := h.1; omega)]
                      simp only [hp_eq, DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                        show v.1.val + 1 - L₁ ≠ 0 by omega, ↓reduceIte, hv2_wire]
                    · rw [ite_eq_right hbot] at hs; simp only [Option.some.injEq] at hs
                      subst hs
                      refine ⟨by omega, ?_⟩
                      rw [collapsePredDT_wireCol F₁ F₂ _ yF hy0 pF cF hp_pos (by dsimp; omega)]
                      have hne_top : v.1.val + 1 ≠ L₁ - pF.val := by omega
                      simp only [DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                        hne_top, ↓reduceIte, hv2_wire]
              · rw [dite_eq_right hrW, DecisionTree.eval_leaf] at hs; cases hs
            · rw [dite_eq_right htagW, DecisionTree.eval_leaf] at hs; cases hs
    · rw [dite_eq_right hy, DecisionTree.eval_leaf] at hs; cases hs

/-- Every valid edge of `collapsePredDT` is matched by `collapseSuccDT` on the previous row. -/
public theorem collapse_pred_matched {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ : ℕ}
    [NeZero L₁] [NeZero s₂] (hL₁2 : 2 ≤ L₁) (hs₂2 : 2 ≤ s₂)
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true) (x : ι → Bool)
    (v : Fin (collapseL L₁ s₂) × Fin (collapseL L₁ s₂)) (a : Fin (collapseL L₁ s₂))
    (hp : (collapsePredDT F₁ F₂ v).eval x = some a) :
    ∃ hpos : 0 < v.1.val,
      (collapseSuccDT F₁ F₂ (⟨v.1.val - 1, by omega⟩, a)).eval x = some v.2 := by
  have hL₁_pos : 0 < L₁ := by omega
  have hs₂_pos : 0 < s₂ := by omega
  have h2L₁_lt : 2 * L₁ < collapseL L₁ s₂ := by
    dsimp only [collapseL]
    have : 2 * L₁ * 4 ≤ s₂ * L₁ * (L₁ + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right L₁ hs₂2) (by omega)
    omega
  by_cases hc0 : v.2.val = 0
  · have hv2 : v.2 = collapseZL L₁ s₂ := Fin.ext hc0
    simp only [collapsePredDT, hc0, ↓reduceDIte] at hp
    by_cases hr : 0 < v.1.val ∧ v.1.val < L₁
    · simp only [hr, and_self, ↓reduceDIte, DecisionTree.eval_leaf, Option.some.injEq] at hp
      subst hp
      refine ⟨hr.1, ?_⟩
      have hr' : v.1.val - 1 + 1 < L₁ := by omega
      simp only [collapseSuccDT, collapseZL, hr', ↓reduceDIte, DecisionTree.eval_leaf, hv2]
    · rw [dite_eq_right hr, DecisionTree.eval_leaf] at hp; cases hp
  · dsimp only [collapsePredDT] at hp
    rw [dite_eq_right hc0] at hp
    let idx := v.2.val - 1
    let yv := idx / collapseBlockSz L₁
    let rem := idx % collapseBlockSz L₁
    let tag := rem / L₁
    let cv := rem % L₁
    by_cases hy : yv < s₂
    · rw [dite_eq_left hy] at hp
      by_cases hy0 : yv = 0
      · rw [dite_eq_left hy0, DecisionTree.eval_leaf] at hp; cases hp
      · rw [dite_eq_right hy0] at hp
        let yF : Fin s₂ := ⟨yv, hy⟩
        let cF : Fin L₁ := ⟨cv, Nat.mod_lt rem hL₁_pos⟩
        by_cases htag0 : tag = 0
        · rw [dite_eq_left htag0] at hp
          by_cases hr : 0 < v.1.val ∧ v.1.val < L₁
          · rw [dite_eq_left hr, DecisionTree.eval_map] at hp
            let pF : Fin L₁ := ⟨L₁ - 1 - v.1.val, by omega⟩
            cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
            | none => rw [hact] at hp; cases hp
            | some k =>
              rw [hact] at hp; simp only [Option.some.injEq] at hp; subst hp
              obtain ⟨hs_ev, hp_ev⟩ := (eval_dtGridAct_eq_some x (pF, cF) k).mp hact
              have hp_lt : pF.val + 1 < L₁ := by dsimp [pF]; omega
              have hv2_rev : collapseRevCol yF cF = v.2 := by
                have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy
                  (by dsimp only [tag, rem, idx] at htag0; omega)
                apply Fin.ext
                have hval := congrArg Fin.val hdec
                dsimp only [collapseRevCol, collapseColOf, yF, cF, yv, rem, tag, cv,
                  idx] at htag0 hval ⊢
                rw [htag0] at hval; exact hval
              refine ⟨hr.1, ?_⟩
              rw [collapseSuccDT_revCol F₁ F₂ _ yF hy0 k (by dsimp; omega)]
              have hp_next : (⟨L₁ - 1 - (v.1.val - 1), by omega⟩ : Fin L₁) =
                  ⟨pF.val + 1, hp_lt⟩ := Fin.ext (by dsimp [pF]; omega)
              have hpr_k : (dtGridPredAct F₁.succ F₁.pred (⟨pF.val + 1, hp_lt⟩, k)).eval x =
                  some cF := by
                rw [eval_dtGridPredAct_eq_some]
                refine ⟨Nat.succ_pos _, hp_ev hp_lt, ?_⟩
                have : (⟨pF.val + 1 - 1, by omega⟩ : Fin L₁) = pF := Fin.ext (by simp)
                rw [this]; exact hs_ev
              dsimp only
              rw [ite_eq_right (fun h : (L₁ - 1 - (v.1.val - 1) = 0 ∧ k.val = 0) => by
                have := h.1; omega)]
              simp only [hp_next, DecisionTree.eval_bind, hpr_k, DecisionTree.eval_leaf, hv2_rev]
          · rw [dite_eq_right hr, DecisionTree.eval_leaf] at hp; cases hp
        · rw [dite_eq_right htag0] at hp
          by_cases htag1 : tag = 1
          · rw [dite_eq_left htag1] at hp
            by_cases hr1 : L₁ ≤ v.1.val ∧ v.1.val < 2 * L₁
            · rw [dite_eq_left hr1] at hp
              let pF : Fin L₁ := ⟨v.1.val - L₁, by omega⟩
              have hv2_fwd : collapseFwdCol yF cF = v.2 := by
                have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy
                  (by dsimp only [tag, rem, idx] at htag1; omega)
                apply Fin.ext
                have hval := congrArg Fin.val hdec
                dsimp only [collapseFwdCol, collapseColOf, yF, cF, yv, rem, tag, cv,
                  idx] at htag1 hval ⊢
                rw [htag1] at hval; exact hval
              by_cases hp0c0 : pF.val = 0 ∧ cF.val = 0
              · rw [dite_eq_left hp0c0, DecisionTree.eval_bind] at hp
                have hr_eq : v.1.val - 1 = L₁ - 1 := by dsimp [pF] at hp0c0; omega
                have hc0' : cF = ⟨0, hL₁_pos⟩ := Fin.ext hp0c0.2
                rw [hc0'] at hv2_fwd
                cases hin : (dtLineIn F₂.succ F₂.pred yF).eval x with
                | some w =>
                  rw [hin] at hp; simp only [DecisionTree.eval_leaf, Option.some.injEq] at hp
                  subst hp
                  obtain ⟨_, hwp, hws⟩ := (eval_dtLineIn_eq_some x yF w).mp hin
                  have hout_w : (dtLineOut F₂.succ F₂.pred w).eval x = some yF :=
                    (eval_dtLineOut_eq_some x w yF).mpr ⟨hws.symm, hy0, hwp.symm⟩
                  refine ⟨by omega, ?_⟩
                  by_cases hw0 : w.val = 0
                  · have hw_eq : w = ⟨0, hs₂_pos⟩ := Fin.ext hw0
                    rw [hw_eq] at hout_w
                    simp only [hw0, ↓reduceIte, collapseSuccDT, collapseZL, hr_eq,
                      show ¬ (L₁ - 1 + 1 < L₁) by omega, ↓reduceDIte, DecisionTree.eval_map,
                      hout_w, hv2_fwd]
                  · simp only [hw0, ↓reduceIte]
                    rw [collapseSuccDT_revCol F₁ F₂ _ w hw0 ⟨0, hL₁_pos⟩ (by dsimp; omega)]
                    simp only [show L₁ - 1 - (v.1.val - 1) = 0 by omega, and_self, ↓reduceIte,
                      DecisionTree.eval_bind, hout_w, DecisionTree.eval_leaf, hv2_fwd]
                | none =>
                  rw [hin] at hp; dsimp only at hp; rw [DecisionTree.eval_map] at hp
                  cases hout : (dtLineOut F₂.succ F₂.pred yF).eval x with
                  | some _ => rw [hout] at hp; cases hp
                  | none =>
                    rw [hout] at hp; simp only [Option.some.injEq] at hp; subst hp
                    refine ⟨by omega, ?_⟩
                    rw [collapseSuccDT_revCol F₁ F₂ _ yF hy0 ⟨0, hL₁_pos⟩ (by dsimp; omega)]
                    simp only [show L₁ - 1 - (v.1.val - 1) = 0 by omega, and_self, ↓reduceIte,
                      DecisionTree.eval_bind, hout, DecisionTree.eval_map, hin, hv2_fwd]
              · rw [dite_eq_right hp0c0, DecisionTree.eval_bind] at hp
                cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
                | some a0 =>
                  rw [hpr] at hp; simp only [DecisionTree.eval_leaf, Option.some.injEq] at hp
                  subst hp
                  obtain ⟨hp_pos, hp_ev, hs_ev⟩ :=
                    (eval_dtGridPredAct_eq_some x (pF, cF) a0).mp hpr
                  refine ⟨by omega, ?_⟩
                  rw [collapseSuccDT_fwdCol F₁ F₂ _ yF hy0 a0
                    (by dsimp [pF] at hp_pos ⊢; omega), DecisionTree.eval_map]
                  have hp_prev : (⟨v.1.val - 1 - L₁, by dsimp [pF] at hp_pos; omega⟩ : Fin L₁) =
                      ⟨pF.val - 1, by omega⟩ := Fin.ext (by dsimp [pF]; omega)
                  have hact_a : (dtGridAct F₁.succ F₁.pred
                      (⟨pF.val - 1, by omega⟩, a0)).eval x = some cF := by
                    rw [eval_dtGridAct_eq_some]
                    refine ⟨hs_ev, fun hlt => ?_⟩
                    have : (⟨pF.val - 1 + 1, hlt⟩ : Fin L₁) = pF :=
                      Fin.ext (by dsimp [pF] at hp_pos ⊢; omega)
                    rw [this]; exact hp_ev
                  rw [hp_prev, hact_a]; dsimp only; rw [hv2_fwd]
                | none =>
                  rw [hpr] at hp; dsimp only at hp; rw [DecisionTree.eval_map] at hp
                  cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                  | none => rw [hact] at hp; cases hp
                  | some k =>
                    rw [hact] at hp; dsimp only at hp
                    by_cases hp0 : pF.val = 0
                    · rw [ite_eq_left hp0] at hp; simp only [Option.some.injEq] at hp; subst hp
                      have hc_ne0 : cF.val ≠ 0 := fun h0 => hp0c0 ⟨hp0, h0⟩
                      refine ⟨by omega, ?_⟩
                      rw [collapseSuccDT_revCol F₁ F₂ _ yF hy0 cF
                        (by dsimp [pF] at hp0 ⊢; omega)]
                      have hp0_eq : (⟨L₁ - 1 - (v.1.val - 1), by dsimp [pF] at hp0; omega⟩ :
                          Fin L₁) = pF := Fin.ext (by dsimp [pF] at hp0 ⊢; omega)
                      dsimp only
                      rw [ite_eq_right (fun h : (L₁ - 1 - (v.1.val - 1) = 0 ∧ cF.val = 0) =>
                        hc_ne0 h.2)]
                      simp only [hp0_eq, DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact]
                      simp only [show L₁ - 1 - (v.1.val - 1) = 0 by dsimp [pF] at hp0; omega,
                        ↓reduceIte, hv2_fwd]
                    · rw [ite_eq_right hp0] at hp; simp only [Option.some.injEq] at hp
                      subst hp
                      have hp_pos : 0 < pF.val := Nat.pos_of_ne_zero hp0
                      refine ⟨by omega, ?_⟩
                      have hp_val : pF.val = v.1.val - L₁ := rfl
                      rw [collapseSuccDT_wireCol F₁ F₂ _ yF hy0 pF cF hp_pos (by dsimp; omega)]
                      simp only [DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                        show v.1.val - 1 = L₁ + pF.val - 1 by omega, ↓reduceIte, hv2_fwd]
            · rw [dite_eq_right hr1, DecisionTree.eval_leaf] at hp; cases hp
          · rw [dite_eq_right htag1] at hp
            by_cases htagW : 3 ≤ tag ∧ tag < L₁ + 2
            · rw [dite_eq_left htagW] at hp
              let pF : Fin L₁ := ⟨tag - 2, by omega⟩
              have hp_pos : 0 < pF.val := by dsimp [pF]; omega
              by_cases hrW : L₁ - pF.val ≤ v.1.val ∧ v.1.val ≤ L₁ + pF.val - 1
              · rw [dite_eq_left hrW, DecisionTree.eval_bind] at hp
                cases hpr : (dtGridPredAct F₁.succ F₁.pred (pF, cF)).eval x with
                | some _ => rw [hpr] at hp; simp [DecisionTree.eval_leaf] at hp
                | none =>
                  rw [hpr] at hp; dsimp only at hp; rw [DecisionTree.eval_map] at hp
                  cases hact : (dtGridAct F₁.succ F₁.pred (pF, cF)).eval x with
                  | none => rw [hact] at hp; cases hp
                  | some k =>
                    rw [hact] at hp; dsimp only at hp
                    have hv2_wire : collapseWireCol yF pF cF = v.2 := by
                      have hdec := collapseColOf_decode_eq hL₁_pos v.2 hc0 hy htagW.2
                      apply Fin.ext
                      have hval := congrArg Fin.val hdec
                      dsimp only [collapseWireCol, collapseColOf, yF, cF, pF, yv, rem, tag, cv,
                        idx] at hval ⊢
                      have ht : 2 + ((v.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) =
                          (v.2.val - 1) % collapseBlockSz L₁ / L₁ := by
                        dsimp only [tag, rem, idx] at htagW; omega
                      rw [ht]; exact hval
                    by_cases htop : v.1.val = L₁ - pF.val
                    · rw [ite_eq_left htop] at hp; simp only [Option.some.injEq] at hp
                      subst hp
                      refine ⟨by have := pF.isLt; omega, ?_⟩
                      rw [collapseSuccDT_revCol F₁ F₂ _ yF hy0 cF (by dsimp; omega)]
                      have hp_eq : (⟨L₁ - 1 - (v.1.val - 1), by omega⟩ : Fin L₁) = pF :=
                        Fin.ext (by dsimp; omega)
                      dsimp only
                      rw [ite_eq_right (fun h : (L₁ - 1 - (v.1.val - 1) = 0 ∧ cF.val = 0) => by
                        have := h.1; omega)]
                      simp only [hp_eq, DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                        show L₁ - 1 - (v.1.val - 1) ≠ 0 by omega, ↓reduceIte, hv2_wire]
                    · rw [ite_eq_right htop] at hp; simp only [Option.some.injEq] at hp
                      subst hp
                      refine ⟨by have := pF.isLt; omega, ?_⟩
                      rw [collapseSuccDT_wireCol F₁ F₂ _ yF hy0 pF cF hp_pos (by dsimp; omega)]
                      have hne_bot : v.1.val - 1 ≠ L₁ + pF.val - 1 := by omega
                      simp only [DecisionTree.eval_bind, hpr, DecisionTree.eval_map, hact,
                        hne_bot, ↓reduceIte, hv2_wire]
              · rw [dite_eq_right hrW, DecisionTree.eval_leaf] at hp; cases hp
            · rw [dite_eq_right htagW, DecisionTree.eval_leaf] at hp; cases hp
    · rw [dite_eq_right hy, DecisionTree.eval_leaf] at hp; cases hp

/-! ## Depth bounds for `collapseSuccDT`, `collapsePredDT`, and `collapseSolDT` -/

public theorem collapse_depth_bounds {ι O : Type*} {R : TotalSearchProblem ι O} {L₁ s₂ d₁ d₂ : ℕ}
    [NeZero L₁] [NeZero s₂]
    (F₁ : GridPtrFormulation R L₁ false) (F₂ : LinePtrFormulation R s₂ true)
    (hd₁ : F₁.HasDepth d₁) (hd₂ : F₂.HasDepth d₂) :
    (∀ u, (collapseSuccDT F₁ F₂ u).depth ≤ 4 * d₁ + 4 * d₂) ∧
    (∀ u, (collapsePredDT F₁ F₂ u).depth ≤ 4 * d₁ + 4 * d₂) ∧
    (∀ u, (collapseSolDT F₁ F₂ u).depth ≤ 4 * d₁ + 4 * d₂) := by
  have hleaf : ∀ {α : Type} (a : α),
      (DecisionTree.leaf (ι := ι) a).depth ≤ 4 * d₁ + 4 * d₂ := fun a => by
    simp [DecisionTree.depth_leaf]
  have hpr_act : ∀ (v : Fin L₁ × Fin L₁)
      (f : Option (Fin L₁) → DecisionTree ι (Option (Fin (collapseL L₁ s₂))))
      (g : Option (Fin L₁) → Option (Fin (collapseL L₁ s₂))),
      (∀ a, (f (some a)).depth = 0) →
      f none = (dtGridAct F₁.succ F₁.pred v).map g →
      ((dtGridPredAct F₁.succ F₁.pred v).bind f).depth ≤ 4 * d₁ + 4 * d₂ := by
    intro v f g hfs hfn
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d₁) fun o => ?_)
      (by have := depth_dtGridPredAct_le hd₁.1 hd₁.2.1 v; omega)
    cases o with
    | some a => rw [hfs a]; exact Nat.zero_le _
    | none => rw [hfn, DecisionTree.depth_map]; exact depth_dtGridAct_le hd₁.1 hd₁.2.1 v
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
  · dsimp only [collapseSuccDT]
    by_cases hc0 : u.2.val = 0
    · rw [dite_eq_left hc0]
      by_cases hr : u.1.val + 1 < L₁
      · rw [dite_eq_left hr]; exact hleaf _
      · rw [dite_eq_right hr]
        by_cases hr1 : u.1.val = L₁ - 1
        · rw [dite_eq_left hr1, DecisionTree.depth_map]
          exact le_trans (depth_dtLineOut_le hd₂.1 hd₂.2.1 _) (by omega)
        · rw [dite_eq_right hr1]; exact hleaf _
    · rw [dite_eq_right hc0]
      by_cases hy : (u.2.val - 1) / collapseBlockSz L₁ < s₂
      · rw [dite_eq_left hy]
        by_cases hy0 : (u.2.val - 1) / collapseBlockSz L₁ = 0
        · rw [dite_eq_left hy0]; exact hleaf _
        · rw [dite_eq_right hy0]
          by_cases ht0 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 0
          · rw [dite_eq_left ht0]
            by_cases hr : u.1.val < L₁
            · rw [dite_eq_left hr]
              by_cases h00 :
                  L₁ - 1 - u.1.val = 0 ∧ (u.2.val - 1) % collapseBlockSz L₁ % L₁ = 0
              · rw [dite_eq_left h00]
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d₂) fun o => ?_)
                  (by have := depth_dtLineOut_le hd₂.1 hd₂.2.1
                        ⟨(u.2.val - 1) / collapseBlockSz L₁, hy⟩
                      omega)
                cases o with
                | some _ => simp [DecisionTree.depth_leaf]
                | none => rw [DecisionTree.depth_map]; exact depth_dtLineIn_le hd₂.1 hd₂.2.1 _
              · rw [dite_eq_right h00]
                exact hpr_act _ _ _ (fun _ => DecisionTree.depth_leaf _) rfl
            · rw [dite_eq_right hr]; exact hleaf _
          · rw [dite_eq_right ht0]
            by_cases ht1 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 1
            · rw [dite_eq_left ht1]
              by_cases hr1 : L₁ ≤ u.1.val ∧ u.1.val + 1 < 2 * L₁
              · rw [dite_eq_left hr1, DecisionTree.depth_map]
                exact le_trans (depth_dtGridAct_le hd₁.1 hd₁.2.1 _) (by omega)
              · rw [dite_eq_right hr1]; exact hleaf _
            · rw [dite_eq_right ht1]
              by_cases htW : 3 ≤ (u.2.val - 1) % collapseBlockSz L₁ / L₁ ∧
                  (u.2.val - 1) % collapseBlockSz L₁ / L₁ < L₁ + 2
              · rw [dite_eq_left htW]
                by_cases hrW :
                    L₁ - ((u.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) ≤ u.1.val ∧
                    u.1.val ≤ L₁ + ((u.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) - 1
                · rw [dite_eq_left hrW]
                  exact hpr_act _ _ _ (fun _ => DecisionTree.depth_leaf _) rfl
                · rw [dite_eq_right hrW]; exact hleaf _
              · rw [dite_eq_right htW]; exact hleaf _
      · rw [dite_eq_right hy]; exact hleaf _
  · dsimp only [collapsePredDT]
    by_cases hc0 : u.2.val = 0
    · rw [dite_eq_left hc0]
      by_cases hr : 0 < u.1.val ∧ u.1.val < L₁
      · rw [dite_eq_left hr]; exact hleaf _
      · rw [dite_eq_right hr]; exact hleaf _
    · rw [dite_eq_right hc0]
      by_cases hy : (u.2.val - 1) / collapseBlockSz L₁ < s₂
      · rw [dite_eq_left hy]
        by_cases hy0 : (u.2.val - 1) / collapseBlockSz L₁ = 0
        · rw [dite_eq_left hy0]; exact hleaf _
        · rw [dite_eq_right hy0]
          by_cases ht0 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 0
          · rw [dite_eq_left ht0]
            by_cases hr : 0 < u.1.val ∧ u.1.val < L₁
            · rw [dite_eq_left hr, DecisionTree.depth_map]
              exact le_trans (depth_dtGridAct_le hd₁.1 hd₁.2.1 _) (by omega)
            · rw [dite_eq_right hr]; exact hleaf _
          · rw [dite_eq_right ht0]
            by_cases ht1 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 1
            · rw [dite_eq_left ht1]
              by_cases hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁
              · rw [dite_eq_left hr1]
                by_cases h00 : u.1.val - L₁ = 0 ∧ (u.2.val - 1) % collapseBlockSz L₁ % L₁ = 0
                · rw [dite_eq_left h00]
                  refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d₂) fun o => ?_)
                    (by have := depth_dtLineIn_le hd₂.1 hd₂.2.1
                          ⟨(u.2.val - 1) / collapseBlockSz L₁, hy⟩
                        omega)
                  cases o with
                  | some _ => simp [DecisionTree.depth_leaf]
                  | none => rw [DecisionTree.depth_map]; exact depth_dtLineOut_le hd₂.1 hd₂.2.1 _
                · rw [dite_eq_right h00]
                  exact hpr_act _ _ _ (fun _ => DecisionTree.depth_leaf _) rfl
              · rw [dite_eq_right hr1]; exact hleaf _
            · rw [dite_eq_right ht1]
              by_cases htW : 3 ≤ (u.2.val - 1) % collapseBlockSz L₁ / L₁ ∧
                  (u.2.val - 1) % collapseBlockSz L₁ / L₁ < L₁ + 2
              · rw [dite_eq_left htW]
                by_cases hrW :
                    L₁ - ((u.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) ≤ u.1.val ∧
                    u.1.val ≤ L₁ + ((u.2.val - 1) % collapseBlockSz L₁ / L₁ - 2) - 1
                · rw [dite_eq_left hrW]
                  exact hpr_act _ _ _ (fun _ => DecisionTree.depth_leaf _) rfl
                · rw [dite_eq_right hrW]; exact hleaf _
              · rw [dite_eq_right htW]; exact hleaf _
      · rw [dite_eq_right hy]; exact hleaf _
  · dsimp only [collapseSolDT]
    by_cases hc0 : u.2.val = 0
    · rw [ite_eq_left hc0]; exact le_trans (hd₂.2.2 _) (by omega)
    · rw [ite_eq_right hc0]
      by_cases hy : (u.2.val - 1) / collapseBlockSz L₁ < s₂
      · rw [dite_eq_left hy]
        by_cases ht0 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 0
        · rw [ite_eq_left ht0]
          by_cases hr : u.1.val < L₁
          · rw [dite_eq_left hr]
            by_cases h00 : L₁ - 1 - u.1.val = 0 ∧ (u.2.val - 1) % collapseBlockSz L₁ % L₁ = 0
            · rw [ite_eq_left h00]
              refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d₁ d₂) fun o => ?_)
                (by
                  have hL₁p : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
                  have := depth_dtGridAct_le hd₁.1 hd₁.2.1
                    (⟨L₁ - 1 - u.1.val, by omega⟩,
                      ⟨(u.2.val - 1) % collapseBlockSz L₁ % L₁, Nat.mod_lt _ hL₁p⟩)
                  omega)
              cases o with
              | none => exact le_trans (hd₁.2.2 _) (le_max_left _ _)
              | some _ => exact le_trans (hd₂.2.2 _) (le_max_right _ _)
            · rw [ite_eq_right h00]; exact le_trans (hd₁.2.2 _) (by omega)
          · rw [dite_eq_right hr]; exact le_trans (hd₁.2.2 _) (by omega)
        · rw [ite_eq_right ht0]
          by_cases ht1 : (u.2.val - 1) % collapseBlockSz L₁ / L₁ = 1
          · rw [ite_eq_left ht1]
            by_cases hr1 : L₁ ≤ u.1.val ∧ u.1.val < 2 * L₁
            · rw [dite_eq_left hr1]
              by_cases h00 : u.1.val - L₁ = 0 ∧ (u.2.val - 1) % collapseBlockSz L₁ % L₁ = 0
              · rw [ite_eq_left h00]
                refine le_trans (DecisionTree.depth_bind_le _ _ (d := max d₁ d₂) fun o => ?_)
                  (by
                    have hL₁p : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
                    have := depth_dtGridAct_le hd₁.1 hd₁.2.1
                      (⟨u.1.val - L₁, by omega⟩,
                        ⟨(u.2.val - 1) % collapseBlockSz L₁ % L₁, Nat.mod_lt _ hL₁p⟩)
                    omega)
                cases o with
                | none => exact le_trans (hd₁.2.2 _) (le_max_left _ _)
                | some _ => exact le_trans (hd₂.2.2 _) (le_max_right _ _)
              · rw [ite_eq_right h00]; exact le_trans (hd₁.2.2 _) (by omega)
            · rw [dite_eq_right hr1]; exact le_trans (hd₁.2.2 _) (by omega)
          · rw [ite_eq_right ht1]; exact le_trans (hd₁.2.2 _) (by omega)
      · rw [dite_eq_right hy]; exact le_trans (hd₁.2.2 _) (by omega)

end

end Papers.arxiv_2205_02168
