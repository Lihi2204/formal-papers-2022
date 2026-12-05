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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Aggarwal–Vitter External Memory (I/O) Model

This module defines a genuine, first-order operational model of the Aggarwal–Vitter (1988)
external-memory (I/O) machine with block size `B ≥ 1`, internal memory capacity `M`
(organized as `F = M / B` block frames of capacity `B`), and bounded `O(log W)`-bit records
`EMElem W` (`4` fields of `Fin W`).

## Main definitions

- `EMElem W`: fixed-width external-memory record of four `Fin W` words.
- `BoundedCtrl W Ctrl`: witness that a control state fits into a fixed number `numStates` of
  control tags and `numRegs` scalar `Fin W` registers, preventing hidden memory outside RAM.
- `EMConfig W F` & `EMConfig.WellFormed B`: machine configuration (`F = M / B` RAM frames and
  external disk blocks `ℕ → List (EMElem W)`), each holding at most `B` elements.
- `EMProg W M B In Out` & `EMProg.Run`: first-order block-I/O programs and their big-step
  operational semantics counting exact disk block transfers (`read` and `write`).
- `EMProg.pure`, `EMProg.comp`, `EMProg.first`, `EMProg.cond`, `EMProg.loop`: first-order
  composition combinators with exact I/O additivity and bounded control state.
- `scanIO B N` & `sortIO M B N`: discrete scan and sort I/O bounds, together with two-sided
  asymptotic comparison theorems against `(N / B) * log_{M/B}(N / B)`.
- `DiskSlice`, `packBlocks`, `writeSlice`: contiguous block-packed disk arrays.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Bounded-width records and control states -/

/-- A fixed-width external-memory record consisting of four bounded `Fin W` machine words. -/
@[ext]
structure EMElem (W : ℕ) where
  /-- First word field. -/
  f0 : Fin W
  /-- Second word field. -/
  f1 : Fin W
  /-- Third word field. -/
  f2 : Fin W
  /-- Fourth word field. -/
  f3 : Fin W
deriving DecidableEq

/-- Construct a `Fin W` safely from a natural number using a proof of `x < W`, or `0` when
out of range. -/
@[expose]
def finOfNat (W : ℕ) [NeZero W] (x : ℕ) : Fin W :=
  if h : x < W then ⟨x, h⟩ else ⟨0, NeZero.pos W⟩

@[simp]
theorem finOfNat_val {W : ℕ} [NeZero W] {x : ℕ} (hx : x < W) :
    (finOfNat W x).val = x := by
  simp [finOfNat, hx]

theorem finOfNat_eq_mk {W : ℕ} [NeZero W] {x : ℕ} (hx : x < W) :
    finOfNat W x = ⟨x, hx⟩ :=
  Fin.ext (finOfNat_val hx)

/-- Construct an `EMElem W` from four natural numbers. -/
@[expose]
def mkElem (W : ℕ) [NeZero W] (a b c d : ℕ) : EMElem W :=
  ⟨finOfNat W a, finOfNat W b, finOfNat W c, finOfNat W d⟩

theorem mkElem_eq_mk (W : ℕ) [NeZero W] (a b c d : ℕ) :
    mkElem W a b c d = ⟨finOfNat W a, finOfNat W b, finOfNat W c, finOfNat W d⟩ := rfl

@[simp]
theorem mkElem_f0 {W : ℕ} [NeZero W] (a b c d : ℕ) : (mkElem W a b c d).f0 = finOfNat W a := rfl

@[simp]
theorem mkElem_f1 {W : ℕ} [NeZero W] (a b c d : ℕ) : (mkElem W a b c d).f1 = finOfNat W b := rfl

@[simp]
theorem mkElem_f2 {W : ℕ} [NeZero W] (a b c d : ℕ) : (mkElem W a b c d).f2 = finOfNat W c := rfl

@[simp]
theorem mkElem_f3 {W : ℕ} [NeZero W] (a b c d : ℕ) : (mkElem W a b c d).f3 = finOfNat W d := rfl

/-- The zero record `(0, 0, 0, 0)`. -/
@[expose]
def zeroElem (W : ℕ) [NeZero W] : EMElem W :=
  mkElem W 0 0 0 0

/-- Witness that a control state `Ctrl` fits into a finite number `numStates` of program tags and
`numRegs` bounded `Fin W` scalar registers, ensuring zero hidden memory outside RAM frames. -/
class BoundedCtrl (W : ℕ) (Ctrl : Type) where
  /-- Number of discrete control tags. -/
  numStates : ℕ
  /-- Number of scalar `Fin W` registers. -/
  numRegs : ℕ
  /-- Injective encoding into tags and bounded registers. -/
  enc : Ctrl ↪ Fin numStates × (Fin numRegs → Fin W)

instance instBoundedCtrlUnit (W : ℕ) : BoundedCtrl W Unit where
  numStates := 1
  numRegs := 0
  enc := ⟨fun _ => (⟨0, by omega⟩, Fin.elim0), fun _ _ _ => rfl⟩

instance instBoundedCtrlBool (W : ℕ) : BoundedCtrl W Bool where
  numStates := 2
  numRegs := 0
  enc :=
    ⟨fun b => (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩, Fin.elim0), by
      intro a b h
      cases a <;> cases b <;> simp_all⟩

instance instBoundedCtrlFin (W k : ℕ) : BoundedCtrl W (Fin k) where
  numStates := k
  numRegs := 0
  enc := ⟨fun i => (i, Fin.elim0), fun _ _ h => congrArg Prod.fst h⟩

instance instBoundedCtrlFinWord (W : ℕ) : BoundedCtrl W (Fin W) where
  numStates := 1
  numRegs := 1
  enc :=
    ⟨fun x => (⟨0, by omega⟩, fun _ => x), by
      intro a b h
      exact congrArg (fun p => p.2 ⟨0, by omega⟩) h⟩

instance instBoundedCtrlWordVec (W r : ℕ) : BoundedCtrl W (Fin r → Fin W) where
  numStates := 1
  numRegs := r
  enc := ⟨fun v => (⟨0, by omega⟩, v), fun _ _ h => congrArg Prod.snd h⟩

instance instBoundedCtrlEMElem (W : ℕ) : BoundedCtrl W (EMElem W) where
  numStates := 1
  numRegs := 4
  enc :=
    ⟨fun e => (⟨0, by omega⟩, ![e.f0, e.f1, e.f2, e.f3]), by
      intro a b h
      have h2 : (![a.f0, a.f1, a.f2, a.f3] : Fin 4 → Fin W) = ![b.f0, b.f1, b.f2, b.f3] :=
        congrArg Prod.snd h
      apply EMElem.ext
      · exact congrFun h2 0
      · exact congrFun h2 1
      · exact congrFun h2 2
      · exact congrFun h2 3⟩

instance instBoundedCtrlOption (W : ℕ) [NeZero W] (α : Type) [BoundedCtrl W α] :
    BoundedCtrl W (Option α) where
  numStates := BoundedCtrl.numStates W α + 1
  numRegs := BoundedCtrl.numRegs W α
  enc :=
    ⟨fun
      | none => (⟨0, by omega⟩, fun _ => ⟨0, NeZero.pos W⟩)
      | some a =>
          let p := BoundedCtrl.enc (W := W) a
          (⟨p.1.val + 1, by omega⟩, p.2), by
      intro x y h
      cases x <;> cases y
      · rfl
      · simp at h
      · simp at h
      · simp only [Prod.mk.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
        congr 1
        apply (BoundedCtrl.enc (W := W)).injective
        exact Prod.ext (Fin.ext h.1) h.2⟩

instance instBoundedCtrlProd (W : ℕ) (α β : Type) [BoundedCtrl W α] [BoundedCtrl W β] :
    BoundedCtrl W (α × β) where
  numStates := BoundedCtrl.numStates W α * BoundedCtrl.numStates W β
  numRegs := BoundedCtrl.numRegs W α + BoundedCtrl.numRegs W β
  enc :=
    ⟨fun (a, b) =>
      let pa := BoundedCtrl.enc (W := W) a
      let pb := BoundedCtrl.enc (W := W) b
      have hlt : pa.1.val * BoundedCtrl.numStates W β + pb.1.val <
          BoundedCtrl.numStates W α * BoundedCtrl.numStates W β := by
        have h1 : pa.1.val + 1 ≤ BoundedCtrl.numStates W α := pa.1.isLt
        have h2 : pb.1.val < BoundedCtrl.numStates W β := pb.1.isLt
        nlinarith
      (⟨pa.1.val * BoundedCtrl.numStates W β + pb.1.val, hlt⟩,
        fun i =>
          if hi : i.val < BoundedCtrl.numRegs W α then pa.2 ⟨i.val, hi⟩
          else pb.2 ⟨i.val - BoundedCtrl.numRegs W α, by omega⟩), by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      have hnb : 0 < BoundedCtrl.numStates W β :=
        Nat.pos_of_ne_zero (by
          intro hz; have := (BoundedCtrl.enc (W := W) b₁).1.isLt; omega)
      have hb1 := (BoundedCtrl.enc (W := W) b₁).1.isLt
      have hb2 := (BoundedCtrl.enc (W := W) b₂).1.isLt
      have hfst1 : (BoundedCtrl.enc (W := W) a₁).1.val = (BoundedCtrl.enc (W := W) a₂).1.val := by
        have hq := congrArg (· / BoundedCtrl.numStates W β) h.1
        rw [Nat.mul_comm _ (BoundedCtrl.numStates W β),
          Nat.mul_comm _ (BoundedCtrl.numStates W β),
          Nat.mul_add_div hnb, Nat.mul_add_div hnb,
          Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hq
        omega
      have hfst2 : (BoundedCtrl.enc (W := W) b₁).1.val = (BoundedCtrl.enc (W := W) b₂).1.val := by
        rw [hfst1] at h; omega
      have hregs1 : (BoundedCtrl.enc (W := W) a₁).2 = (BoundedCtrl.enc (W := W) a₂).2 := by
        funext i
        have hi := congrFun h.2 ⟨i.val, by omega⟩
        simp only [i.isLt, ↓reduceDIte] at hi
        exact hi
      have hregs2 : (BoundedCtrl.enc (W := W) b₁).2 = (BoundedCtrl.enc (W := W) b₂).2 := by
        funext j
        have hj := congrFun h.2 ⟨BoundedCtrl.numRegs W α + j.val, by omega⟩
        have hnot : ¬ (BoundedCtrl.numRegs W α + j.val < BoundedCtrl.numRegs W α) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hj
        exact hj
      exact Prod.ext
        ((BoundedCtrl.enc (W := W)).injective (Prod.ext (Fin.ext hfst1) hregs1))
        ((BoundedCtrl.enc (W := W)).injective (Prod.ext (Fin.ext hfst2) hregs2))⟩

instance instBoundedCtrlSum (W : ℕ) [NeZero W] (α β : Type)
    [BoundedCtrl W α] [BoundedCtrl W β] : BoundedCtrl W (α ⊕ β) where
  numStates := BoundedCtrl.numStates W α + BoundedCtrl.numStates W β
  numRegs := max (BoundedCtrl.numRegs W α) (BoundedCtrl.numRegs W β)
  enc :=
    ⟨fun
      | .inl a =>
          let pa := BoundedCtrl.enc (W := W) a
          (⟨pa.1.val, by omega⟩,
            fun i => if hi : i.val < BoundedCtrl.numRegs W α then pa.2 ⟨i.val, hi⟩
              else ⟨0, NeZero.pos W⟩)
      | .inr b =>
          let pb := BoundedCtrl.enc (W := W) b
          (⟨BoundedCtrl.numStates W α + pb.1.val, by omega⟩,
            fun i => if hi : i.val < BoundedCtrl.numRegs W β then pb.2 ⟨i.val, hi⟩
              else ⟨0, NeZero.pos W⟩), by
      intro x y h
      cases x with
      | inl a₁ =>
          cases y with
          | inl a₂ =>
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              congr 1
              apply (BoundedCtrl.enc (W := W)).injective
              refine Prod.ext (Fin.ext h.1) ?_
              funext i
              have hi := congrFun h.2 ⟨i.val, by omega⟩
              simp only [i.isLt, ↓reduceDIte] at hi
              exact hi
          | inr b₂ =>
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              have := (BoundedCtrl.enc (W := W) a₁).1.isLt
              omega
      | inr b₁ =>
          cases y with
          | inl a₂ =>
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              have := (BoundedCtrl.enc (W := W) a₂).1.isLt
              omega
          | inr b₂ =>
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              congr 1
              apply (BoundedCtrl.enc (W := W)).injective
              refine Prod.ext (Fin.ext (by omega)) ?_
              funext i
              have hi := congrFun h.2 ⟨i.val, by omega⟩
              simp only [i.isLt, ↓reduceDIte] at hi
              exact hi⟩

/-! ### Operational Aggarwal–Vitter External Memory Machine -/

/-- Computable single-point update for functions on types with `DecidableEq`. -/
@[expose]
def updateAt {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp]
theorem updateAt_self {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    updateAt f k v k = v := by
  simp [updateAt]

@[simp]
theorem updateAt_of_ne {α β : Type*} [DecidableEq α] (f : α → β) {k x : α} (v : β)
    (h : x ≠ k) : updateAt f k v x = f x := by
  simp [updateAt, h]

/-- Configuration of an Aggarwal–Vitter external-memory machine with `F = M / B` internal memory
block frames and an unbounded external disk `ℕ → List (EMElem W)`. -/
@[ext]
structure EMConfig (W F : ℕ) where
  /-- Internal memory organized into `F = M / B` block frames. -/
  frames : Fin F → List (EMElem W)
  /-- External memory (disk) indexed by block address. -/
  disk : ℕ → List (EMElem W)

/-- Block-capacity invariant: every internal memory frame and every external disk block holds at
most `B` elements. -/
@[expose]
def EMConfig.WellFormed {W F : ℕ} (B : ℕ) (cfg : EMConfig W F) : Prop :=
  (∀ f : Fin F, (cfg.frames f).length ≤ B) ∧ (∀ a : ℕ, (cfg.disk a).length ≤ B)

/-- Total number of elements currently stored across all internal memory frames. -/
@[expose]
def EMConfig.totalRam {W F : ℕ} (cfg : EMConfig W F) : ℕ :=
  ∑ f : Fin F, (cfg.frames f).length

/-- Every well-formed configuration holds at most `M` elements in internal memory. -/
theorem EMConfig.WellFormed.totalRam_le {W M B : ℕ} {cfg : EMConfig W (M / B)}
    (hwf : cfg.WellFormed B) : cfg.totalRam ≤ M := by
  unfold EMConfig.totalRam
  calc ∑ f : Fin (M / B), (cfg.frames f).length
      ≤ ∑ _f : Fin (M / B), B := Finset.sum_le_sum (fun f _ => hwf.1 f)
    _ = (M / B) * B := by simp
    _ ≤ M := Nat.div_mul_le_self M B

/-- Empty internal memory frames with a given disk. -/
@[expose]
def EMConfig.emptyRam {W F : ℕ} (disk : ℕ → List (EMElem W)) : EMConfig W F :=
  ⟨fun _ => [], disk⟩

theorem EMConfig.wellFormed_emptyRam {W F B : ℕ} {disk : ℕ → List (EMElem W)}
    (hd : ∀ a, (disk a).length ≤ B) : (EMConfig.emptyRam (F := F) disk).WellFormed B :=
  ⟨fun _ => Nat.zero_le B, hd⟩

/-- A single first-order step of an Aggarwal–Vitter external-memory program. -/
inductive EMAction (W F : ℕ) (Out Ctrl : Type)
  | halt (out : Out)
  | internal (nextCtrl : Ctrl) (nextFrames : Fin F → List (EMElem W))
  | read (addr : ℕ) (slot : Fin F) (nextCtrl : Ctrl)
  | write (addr : ℕ) (slot : Fin F) (nextCtrl : Ctrl)

/-- A first-order Aggarwal–Vitter external-memory program with parameters `(M, B)`, word bound `W`,
input type `In`, and output type `Out`. -/
structure EMProg (W M B : ℕ) (In Out : Type) where
  /-- Control state type (bounded by `BoundedCtrl`). -/
  Ctrl : Type
  /-- Proof that control states fit in a fixed number of tags and `Fin W` registers. -/
  [bounded : BoundedCtrl W Ctrl]
  /-- Initial control state for an input. -/
  init : In → Ctrl
  /-- First-order transition function seeing only `(ctrl, frames)`. -/
  step : Ctrl → (Fin (M / B) → List (EMElem W)) → EMAction W (M / B) Out Ctrl

instance instBoundedCtrlEMProg {W M B : ℕ} {In Out : Type}
    (p : EMProg W M B In Out) : BoundedCtrl W p.Ctrl := p.bounded

/-- Single operational step relation with exact I/O cost (`0` for internal, `1` for read/write). -/
inductive EMStep {W M B : ℕ} {In Out : Type} (p : EMProg W M B In Out) :
    p.Ctrl × EMConfig W (M / B) → p.Ctrl × EMConfig W (M / B) → ℕ → Prop
  | internal {c c' frames frames' disk}
      (hstep : p.step c frames = .internal c' frames')
      (hvalid : ∀ f, (frames' f).length ≤ B) :
      EMStep p (c, ⟨frames, disk⟩) (c', ⟨frames', disk⟩) 0
  | read {c c' addr slot frames disk}
      (hstep : p.step c frames = .read addr slot c') :
      EMStep p (c, ⟨frames, disk⟩)
        (c', ⟨updateAt frames slot (disk addr), disk⟩) 1
  | write {c c' addr slot frames disk}
      (hstep : p.step c frames = .write addr slot c') :
      EMStep p (c, ⟨frames, disk⟩)
        (c', ⟨frames, updateAt disk addr (frames slot)⟩) 1

/-- Single steps preserve `EMConfig.WellFormed B`. -/
theorem EMStep.wellFormed {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {st₁ st₂ : p.Ctrl × EMConfig W (M / B)} {io : ℕ}
    (hstep : EMStep p st₁ st₂ io) (hwf : st₁.2.WellFormed B) : st₂.2.WellFormed B := by
  cases hstep with
  | internal _ hvalid => exact ⟨hvalid, hwf.2⟩
  | @read _ _ addr slot _ _ _ =>
      refine ⟨fun f => ?_, hwf.2⟩
      by_cases hf : f = slot
      · subst hf; simp [hwf.2]
      · simp [hf, hwf.1 f]
  | @write _ _ addr slot _ _ _ =>
      refine ⟨hwf.1, fun a => ?_⟩
      by_cases ha : a = addr
      · subst ha; simp [hwf.1]
      · simp [ha, hwf.2 a]

/-- Multi-step halting execution starting from `(c, cfg)` and terminating with output `out`,
final configuration `cfg'`, and exact total block-transfer count `ios`. -/
inductive EMExecFrom {W M B : ℕ} {In Out : Type} (p : EMProg W M B In Out) :
    p.Ctrl × EMConfig W (M / B) → Out × EMConfig W (M / B) → ℕ → Prop
  | halt {c cfg out} (h : p.step c cfg.frames = .halt out) :
      EMExecFrom p (c, cfg) (out, cfg) 0
  | step {st₁ st₂ res io₁ io₂}
      (hs : EMStep p st₁ st₂ io₁)
      (hrest : EMExecFrom p st₂ res io₂) :
      EMExecFrom p st₁ res (io₁ + io₂)

/-- Complete execution of `p` on input `x` from initial configuration `cfg` to output `out`,
final configuration `cfg'`, using exact total I/O count `ios`. -/
@[expose]
def EMProg.Run {W M B : ℕ} {In Out : Type} (p : EMProg W M B In Out)
    (x : In) (cfg : EMConfig W (M / B)) (out : Out) (cfg' : EMConfig W (M / B))
    (ios : ℕ) : Prop :=
  EMExecFrom p (p.init x, cfg) (out, cfg') ios

theorem EMProg.run_of_execFrom {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {x : In} {cfg cfg' : EMConfig W (M / B)} {out : Out} {ios : ℕ}
    (h : EMExecFrom p (p.init x, cfg) (out, cfg') ios) : p.Run x cfg out cfg' ios :=
  h

/-- Multi-step execution preserves `EMConfig.WellFormed B`. -/
theorem EMExecFrom.wellFormed {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {st : p.Ctrl × EMConfig W (M / B)} {res : Out × EMConfig W (M / B)} {ios : ℕ}
    (h : EMExecFrom p st res ios) (hwf : st.2.WellFormed B) : res.2.WellFormed B := by
  induction h with
  | halt _ => exact hwf
  | step hs _ ih => exact ih (hs.wellFormed hwf)

theorem EMProg.Run.wellFormed {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {x cfg out cfg' ios} (h : p.Run x cfg out cfg' ios) (hwf : cfg.WellFormed B) :
    cfg'.WellFormed B :=
  EMExecFrom.wellFormed h hwf

/-- Operational single-step determinism. -/
theorem EMStep.deterministic {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {st st₁ st₂ io₁ io₂}
    (h₁ : EMStep p st st₁ io₁) (h₂ : EMStep p st st₂ io₂) :
    st₁ = st₂ ∧ io₁ = io₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Operational determinism of `EMExecFrom`. -/
theorem EMExecFrom.deterministic {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {st res₁ res₂ io₁ io₂}
    (h₁ : EMExecFrom p st res₁ io₁) (h₂ : EMExecFrom p st res₂ io₂) :
    res₁ = res₂ ∧ io₁ = io₂ := by
  induction h₁ generalizing res₂ io₂ with
  | halt hh₁ =>
      cases h₂ with
      | halt hh₂ => simp_all
      | step hs₂ _ => cases hs₂ <;> simp_all
  | step hs₁ _ ih =>
      cases h₂ with
      | halt hh₂ => cases hs₁ <;> simp_all
      | step hs₂ hr₂ =>
          obtain ⟨rfl, rfl⟩ := hs₁.deterministic hs₂
          obtain ⟨rfl, rfl⟩ := ih hr₂
          exact ⟨rfl, rfl⟩

/-- Operational determinism of `EMProg.Run`. -/
theorem EMProg.Run.deterministic {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {x cfg out₁ out₂ cfg₁ cfg₂ io₁ io₂}
    (h₁ : p.Run x cfg out₁ cfg₁ io₁) (h₂ : p.Run x cfg out₂ cfg₂ io₂) :
    out₁ = out₂ ∧ cfg₁ = cfg₂ ∧ io₁ = io₂ := by
  obtain ⟨hres, hio⟩ := EMExecFrom.deterministic h₁ h₂
  exact ⟨congrArg Prod.fst hres, congrArg Prod.snd hres, hio⟩

/-- Helper lemma to build a `0`-IO internal step in `EMExecFrom`. -/
theorem EMExecFrom.of_internal {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {c c' frames frames' disk res ios}
    (hstep : p.step c frames = .internal c' frames')
    (hvalid : ∀ f, (frames' f).length ≤ B)
    (hrest : EMExecFrom p (c', ⟨frames', disk⟩) res ios) :
    EMExecFrom p (c, ⟨frames, disk⟩) res ios := by
  simpa using EMExecFrom.step (EMStep.internal hstep hvalid) hrest

/-- Helper lemma to build a `1`-IO read step in `EMExecFrom`. -/
theorem EMExecFrom.of_read {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {c c' addr slot frames disk res ios}
    (hstep : p.step c frames = .read addr slot c')
    (hrest : EMExecFrom p (c', ⟨updateAt frames slot (disk addr), disk⟩) res ios) :
    EMExecFrom p (c, ⟨frames, disk⟩) res (1 + ios) :=
  EMExecFrom.step (EMStep.read hstep) hrest

/-- Helper lemma to build a `1`-IO write step in `EMExecFrom`. -/
theorem EMExecFrom.of_write {W M B : ℕ} {In Out : Type} {p : EMProg W M B In Out}
    {c c' addr slot frames disk res ios}
    (hstep : p.step c frames = .write addr slot c')
    (hrest : EMExecFrom p (c', ⟨frames, updateAt disk addr (frames slot)⟩) res ios) :
    EMExecFrom p (c, ⟨frames, disk⟩) res (1 + ios) :=
  EMExecFrom.step (EMStep.write hstep) hrest

/-! ### First-order program combinators -/

/-- Pure 0-I/O computation transforming bounded scalar control values. -/
@[expose]
def EMProg.pure {W M B : ℕ} {A C : Type} [BoundedCtrl W A] (f : A → C) :
    EMProg W M B A C where
  Ctrl := A
  init a := a
  step a _ := .halt (f a)

theorem EMProg.run_pure {W M B : ℕ} {A C : Type} [BoundedCtrl W A] (f : A → C)
    (a : A) (cfg : EMConfig W (M / B)) :
    (EMProg.pure (W := W) (M := M) (B := B) f).Run a cfg (f a) cfg 0 :=
  EMExecFrom.halt rfl

/-- Sequential composition of two first-order EM programs (`io₁ + io₂` I/Os). -/
@[expose]
def EMProg.comp {W M B : ℕ} [NeZero W] {A C D : Type}
    (p : EMProg W M B A C) (q : EMProg W M B C D) : EMProg W M B A D where
  Ctrl := p.Ctrl ⊕ q.Ctrl
  init a := .inl (p.init a)
  step
    | .inl cp, frames =>
        match p.step cp frames with
        | .halt c => .internal (.inr (q.init c)) frames
        | .internal cp' frames' => .internal (.inl cp') frames'
        | .read addr slot cp' => .read addr slot (.inl cp')
        | .write addr slot cp' => .write addr slot (.inl cp')
    | .inr cq, frames =>
        match q.step cq frames with
        | .halt d => .halt d
        | .internal cq' frames' => .internal (.inr cq') frames'
        | .read addr slot cq' => .read addr slot (.inr cq')
        | .write addr slot cq' => .write addr slot (.inr cq')

private theorem emExecFrom_comp_inr {W M B : ℕ} [NeZero W] {A C D : Type}
    {p : EMProg W M B A C} {q : EMProg W M B C D}
    {st : q.Ctrl × EMConfig W (M / B)} {res : D × EMConfig W (M / B)} {io : ℕ}
    (hq : EMExecFrom q st res io) :
    EMExecFrom (p.comp q) (Sum.inr st.1, st.2) res io := by
  induction hq with
  | halt hh => exact EMExecFrom.halt (by simp [EMProg.comp, hh])
  | step hs _ ih =>
      cases hs with
      | @internal c c' frames frames' disk hstep hvalid =>
          simpa using EMExecFrom.of_internal (p := p.comp q) (c' := Sum.inr c')
            (by simp [EMProg.comp, hstep]) hvalid ih
      | @read c c' addr slot frames disk hstep =>
          exact EMExecFrom.of_read (p := p.comp q) (c' := Sum.inr c')
            (by simp [EMProg.comp, hstep]) ih
      | @write c c' addr slot frames disk hstep =>
          exact EMExecFrom.of_write (p := p.comp q) (c' := Sum.inr c')
            (by simp [EMProg.comp, hstep]) ih

private theorem emExecFrom_comp_inl {W M B : ℕ} [NeZero W] {A C D : Type}
    {p : EMProg W M B A C} {q : EMProg W M B C D}
    {st : p.Ctrl × EMConfig W (M / B)} {res₁ : C × EMConfig W (M / B)}
    {res₂ : D × EMConfig W (M / B)} {io₁ io₂ : ℕ}
    (hwf : st.2.WellFormed B)
    (hp : EMExecFrom p st res₁ io₁)
    (hq : EMExecFrom q (q.init res₁.1, res₁.2) res₂ io₂) :
    EMExecFrom (p.comp q) (Sum.inl st.1, st.2) res₂ (io₁ + io₂) := by
  induction hp with
  | halt hh =>
      simpa using EMExecFrom.of_internal (p := p.comp q) (c' := Sum.inr (q.init _))
        (by simp [EMProg.comp, hh]) hwf.1 (emExecFrom_comp_inr hq)
  | step hs _ ih =>
      have hwf' := hs.wellFormed hwf
      cases hs with
      | @internal c c' frames frames' disk hstep hvalid =>
          simpa [Nat.add_assoc] using
            EMExecFrom.of_internal (p := p.comp q) (c' := Sum.inl c')
              (by simp [EMProg.comp, hstep]) hvalid (ih hwf' hq)
      | @read c c' addr slot frames disk hstep =>
          simpa [Nat.add_assoc] using
            EMExecFrom.of_read (p := p.comp q) (c' := Sum.inl c')
              (by simp [EMProg.comp, hstep]) (ih hwf' hq)
      | @write c c' addr slot frames disk hstep =>
          simpa [Nat.add_assoc] using
            EMExecFrom.of_write (p := p.comp q) (c' := Sum.inl c')
              (by simp [EMProg.comp, hstep]) (ih hwf' hq)

/-- Composed programs add their exact I/O counts. -/
theorem EMProg.run_comp {W M B : ℕ} [NeZero W] {A C D : Type}
    {p : EMProg W M B A C} {q : EMProg W M B C D}
    {a cfg c cfg₁ d cfg₂ io₁ io₂}
    (hwf : cfg.WellFormed B)
    (hp : p.Run a cfg c cfg₁ io₁)
    (hq : q.Run c cfg₁ d cfg₂ io₂) :
    (p.comp q).Run a cfg d cfg₂ (io₁ + io₂) :=
  emExecFrom_comp_inl hwf hp hq

/-- Carry a bounded scalar environment `E` alongside an EM program `p` with zero extra I/Os. -/
@[expose]
def EMProg.first {W M B : ℕ} (E : Type) [BoundedCtrl W E] {A C : Type}
    (p : EMProg W M B A C) : EMProg W M B (E × A) (E × C) where
  Ctrl := E × p.Ctrl
  init ea := (ea.1, p.init ea.2)
  step
    | (e, cp), frames =>
        match p.step cp frames with
        | .halt c => .halt (e, c)
        | .internal cp' frames' => .internal (e, cp') frames'
        | .read addr slot cp' => .read addr slot (e, cp')
        | .write addr slot cp' => .write addr slot (e, cp')

theorem EMProg.run_first {W M B : ℕ} (E : Type) [BoundedCtrl W E] {A C : Type}
    {p : EMProg W M B A C} {e : E} {a cfg c cfg' io}
    (hp : p.Run a cfg c cfg' io) :
    (p.first E).Run (e, a) cfg (e, c) cfg' io := by
  have hrec : ∀ {st' : p.Ctrl × EMConfig W (M / B)} {res : C × EMConfig W (M / B)} {io'},
      EMExecFrom p st' res io' →
      EMExecFrom (p.first E) ((e, st'.1), st'.2) ((e, res.1), res.2) io' := by
    intro st' res io' h
    induction h with
    | halt hh => exact EMExecFrom.halt (by simp [EMProg.first, hh])
    | step hs _ ih =>
        cases hs with
        | @internal c c' frames frames' disk hstep hvalid =>
            simpa using EMExecFrom.of_internal (p := p.first E) (c' := (e, c'))
              (by simp [EMProg.first, hstep]) hvalid ih
        | @read c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_read (p := p.first E) (c' := (e, c'))
              (by simp [EMProg.first, hstep]) ih
        | @write c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_write (p := p.first E) (c' := (e, c'))
              (by simp [EMProg.first, hstep]) ih
  exact hrec hp

/-- Conditional dispatch between two EM programs on a sum input `A ⊕ D`. -/
@[expose]
def EMProg.cond {W M B : ℕ} [NeZero W] {A D C : Type}
    (p : EMProg W M B A C) (q : EMProg W M B D C) : EMProg W M B (A ⊕ D) C where
  Ctrl := p.Ctrl ⊕ q.Ctrl
  init
    | .inl a => .inl (p.init a)
    | .inr d => .inr (q.init d)
  step
    | .inl cp, frames =>
        match p.step cp frames with
        | .halt c => .halt c
        | .internal cp' frames' => .internal (.inl cp') frames'
        | .read addr slot cp' => .read addr slot (.inl cp')
        | .write addr slot cp' => .write addr slot (.inl cp')
    | .inr cq, frames =>
        match q.step cq frames with
        | .halt c => .halt c
        | .internal cq' frames' => .internal (.inr cq') frames'
        | .read addr slot cq' => .read addr slot (.inr cq')
        | .write addr slot cq' => .write addr slot (.inr cq')

theorem EMProg.run_cond_inl {W M B : ℕ} [NeZero W] {A D C : Type}
    {p : EMProg W M B A C} {q : EMProg W M B D C} {a cfg c cfg' io}
    (hp : p.Run a cfg c cfg' io) :
    (p.cond q).Run (.inl a) cfg c cfg' io := by
  have hrec : ∀ {st' : p.Ctrl × EMConfig W (M / B)} {res io'},
      EMExecFrom p st' res io' → EMExecFrom (p.cond q) (Sum.inl st'.1, st'.2) res io' := by
    intro st' res io' h
    induction h with
    | halt hh => exact EMExecFrom.halt (by simp [EMProg.cond, hh])
    | step hs _ ih =>
        cases hs with
        | @internal c c' frames frames' disk hstep hvalid =>
            simpa using EMExecFrom.of_internal (p := p.cond q) (c' := Sum.inl c')
              (by simp [EMProg.cond, hstep]) hvalid ih
        | @read c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_read (p := p.cond q) (c' := Sum.inl c')
              (by simp [EMProg.cond, hstep]) ih
        | @write c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_write (p := p.cond q) (c' := Sum.inl c')
              (by simp [EMProg.cond, hstep]) ih
  exact hrec hp

theorem EMProg.run_cond_inr {W M B : ℕ} [NeZero W] {A D C : Type}
    {p : EMProg W M B A C} {q : EMProg W M B D C} {d cfg c cfg' io}
    (hq : q.Run d cfg c cfg' io) :
    (p.cond q).Run (.inr d) cfg c cfg' io := by
  have hrec : ∀ {st' : q.Ctrl × EMConfig W (M / B)} {res io'},
      EMExecFrom q st' res io' → EMExecFrom (p.cond q) (Sum.inr st'.1, st'.2) res io' := by
    intro st' res io' h
    induction h with
    | halt hh => exact EMExecFrom.halt (by simp [EMProg.cond, hh])
    | step hs _ ih =>
        cases hs with
        | @internal c c' frames frames' disk hstep hvalid =>
            simpa using EMExecFrom.of_internal (p := p.cond q) (c' := Sum.inr c')
              (by simp [EMProg.cond, hstep]) hvalid ih
        | @read c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_read (p := p.cond q) (c' := Sum.inr c')
              (by simp [EMProg.cond, hstep]) ih
        | @write c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_write (p := p.cond q) (c' := Sum.inr c')
              (by simp [EMProg.cond, hstep]) ih
  exact hrec hq

/-- Tail-recursive loop combinator: runs `body` repeatedly while it outputs `.inl a'`, and halts
with `c` as soon as `body` outputs `.inr c`. -/
@[expose]
def EMProg.loop {W M B : ℕ} {A C : Type}
    (body : EMProg W M B A (A ⊕ C)) : EMProg W M B A C where
  Ctrl := body.Ctrl
  init := body.init
  step c frames :=
    match body.step c frames with
    | .halt (.inl a') => .internal (body.init a') frames
    | .halt (.inr cOut) => .halt cOut
    | .internal c' frames' => .internal c' frames'
    | .read addr slot c' => .read addr slot c'
    | .write addr slot c' => .write addr slot c'

private theorem emExecFrom_loop_gen {W M B : ℕ} {A C : Type}
    {body : EMProg W M B A (A ⊕ C)}
    {st : body.Ctrl × EMConfig W (M / B)} {res : (A ⊕ C) × EMConfig W (M / B)} {io : ℕ}
    (hb : EMExecFrom body st res io) :
    (∀ cOut, res.1 = .inr cOut → EMExecFrom body.loop st (cOut, res.2) io) ∧
    (∀ a' cOut cfg₂ io₂, st.2.WellFormed B → res.1 = .inl a' →
      EMExecFrom body.loop (body.init a', res.2) (cOut, cfg₂) io₂ →
      EMExecFrom body.loop st (cOut, cfg₂) (io + io₂)) := by
  induction hb with
  | @halt c cfg out hh =>
      refine ⟨fun cOut heq => ?_, fun a' cOut cfg₂ io₂ hwf heq hrest => ?_⟩
      · dsimp only at heq; subst heq
        exact EMExecFrom.halt (p := body.loop) (by simp [EMProg.loop, hh])
      · dsimp only at heq; subst heq
        cases cfg with
        | mk frames disk =>
            rw [Nat.zero_add]
            exact EMExecFrom.of_internal (p := body.loop) (c' := body.init a')
              (by simp [EMProg.loop, hh]) hwf.1 hrest
  | step hs _ ih =>
      refine ⟨fun cOut heq => ?_, fun a' cOut cfg₂ io₂ hwf heq hrest => ?_⟩
      · cases hs with
        | @internal c c' frames frames' disk hstep hvalid =>
            rw [Nat.zero_add]
            exact EMExecFrom.of_internal (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) hvalid (ih.1 cOut heq)
        | @read c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_read (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) (ih.1 cOut heq)
        | @write c c' addr slot frames disk hstep =>
            exact EMExecFrom.of_write (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) (ih.1 cOut heq)
      · have hwf' := hs.wellFormed hwf
        cases hs with
        | @internal c c' frames frames' disk hstep hvalid =>
            rw [Nat.zero_add]
            exact EMExecFrom.of_internal (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) hvalid (ih.2 a' cOut cfg₂ io₂ hwf' heq hrest)
        | @read c c' addr slot frames disk hstep =>
            rw [Nat.add_assoc]
            exact EMExecFrom.of_read (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) (ih.2 a' cOut cfg₂ io₂ hwf' heq hrest)
        | @write c c' addr slot frames disk hstep =>
            rw [Nat.add_assoc]
            exact EMExecFrom.of_write (p := body.loop) (c' := c')
              (by simp [EMProg.loop, hstep]) (ih.2 a' cOut cfg₂ io₂ hwf' heq hrest)

theorem EMProg.run_loop_done {W M B : ℕ} {A C : Type}
    {body : EMProg W M B A (A ⊕ C)} {a cfg cOut cfg' io}
    (hb : body.Run a cfg (.inr cOut) cfg' io) :
    body.loop.Run a cfg cOut cfg' io :=
  (emExecFrom_loop_gen hb).1 cOut rfl

theorem EMProg.run_loop_step {W M B : ℕ} {A C : Type}
    {body : EMProg W M B A (A ⊕ C)} {a a' cfg cfg₁ cOut cfg₂ io₁ io₂}
    (hwf : cfg.WellFormed B)
    (hb : body.Run a cfg (.inl a') cfg₁ io₁)
    (hrest : body.loop.Run a' cfg₁ cOut cfg₂ io₂) :
    body.loop.Run a cfg cOut cfg₂ (io₁ + io₂) :=
  (emExecFrom_loop_gen hb).2 a' cOut cfg₂ io₂ hwf rfl hrest

/-! ### Scan and sort I/O complexity bounds -/

/-- Exact number of blocks of size `B` needed to store `N` elements (`⌈N / B⌉`). -/
@[expose]
def numBlocks (B N : ℕ) : ℕ :=
  (N + B - 1) / B

theorem numBlocks_zero (B : ℕ) : numBlocks B 0 = 0 := by
  unfold numBlocks
  cases B with
  | zero => rfl
  | succ b => simp

theorem numBlocks_mono {B N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : numBlocks B N₁ ≤ numBlocks B N₂ := by
  unfold numBlocks
  exact Nat.div_le_div_right (by omega)

theorem numBlocks_le_self {B N : ℕ} (hB : 1 ≤ B) : numBlocks B N ≤ N := by
  unfold numBlocks
  have h1 : N + B - 1 ≤ N * B + (B - 1) := by
    have : N ≤ N * B := Nat.le_mul_of_pos_right N hB
    omega
  calc (N + B - 1) / B ≤ (N * B + (B - 1)) / B := Nat.div_le_div_right h1
    _ = (B * N + (B - 1)) / B := by rw [Nat.mul_comm]
    _ = N := by rw [Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem numBlocks_le_add_one {B N : ℕ} (hB : 1 ≤ B) : numBlocks B N ≤ N / B + 1 := by
  unfold numBlocks
  have : N + B - 1 ≤ N + B := by omega
  calc (N + B - 1) / B ≤ (N + B) / B := Nat.div_le_div_right this
    _ = N / B + 1 := Nat.add_div_right N hB

theorem div_le_numBlocks {B N : ℕ} (hB : 1 ≤ B) : N / B ≤ numBlocks B N := by
  unfold numBlocks
  exact Nat.div_le_div_right (by omega)

theorem le_numBlocks_mul {B N : ℕ} (hB : 1 ≤ B) : N ≤ numBlocks B N * B := by
  unfold numBlocks
  have h1 := Nat.div_add_mod (N + B - 1) B
  have h2 := Nat.mod_lt (N + B - 1) hB
  have h3 : B * ((N + B - 1) / B) = ((N + B - 1) / B) * B := Nat.mul_comm _ _
  omega

theorem numBlocks_of_mod_zero {B N : ℕ} (hB : 1 ≤ B) (hmod : N % B = 0) :
    numBlocks B N = N / B := by
  unfold numBlocks
  have hd := Nat.div_add_mod N B
  rw [hmod, Nat.add_zero] at hd
  have hsub : N + B - 1 = B * (N / B) + (B - 1) := by omega
  have hlt : B - 1 < B := by omega
  rw [hsub, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem numBlocks_of_mod_pos {B N : ℕ} (hB : 1 ≤ B) (hmod : 0 < N % B) :
    numBlocks B N = N / B + 1 := by
  unfold numBlocks
  have hd := Nat.div_add_mod N B
  have hlt := Nat.mod_lt N hB
  have hmul : B * (N / B + 1) = B * (N / B) + B := by ring
  have h1 : N + B - 1 = B * (N / B + 1) + (N % B - 1) := by omega
  have hlt2 : N % B - 1 < B := by omega
  rw [h1, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hlt2, Nat.add_zero]

theorem numBlocks_add_le {B N₁ N₂ : ℕ} (hB : 1 ≤ B) :
    numBlocks B (N₁ + N₂) ≤ numBlocks B N₁ + numBlocks B N₂ := by
  have h1 := le_numBlocks_mul (B := B) (N := N₁) hB
  have h2 := le_numBlocks_mul (B := B) (N := N₂) hB
  unfold numBlocks at h1 h2 ⊢
  have hsum : N₁ + N₂ + B - 1 < ((N₁ + B - 1) / B + (N₂ + B - 1) / B + 1) * B := by
    have hmul : ((N₁ + B - 1) / B + (N₂ + B - 1) / B + 1) * B =
        ((N₁ + B - 1) / B) * B + ((N₂ + B - 1) / B) * B + B := by ring
    omega
  have hdiv := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hsum)
  omega

theorem numBlocks_mul_le_add_pred (B N : ℕ) :
    numBlocks B N * B ≤ N + B - 1 :=
  Nat.div_mul_le_self (N + B - 1) B

theorem div_lt_numBlocks {B N idx : ℕ} (hB : 1 ≤ B) (hidx : idx < N) :
    idx / B < numBlocks B N := by
  unfold numBlocks
  exact Nat.succ_le_iff.mp ((Nat.le_div_iff_mul_le hB).mpr (by
    have h1 := Nat.div_mul_le_self idx B
    have h2 := Nat.succ_mul (idx / B) B
    omega))

theorem numBlocks_add_B {B L : ℕ} (hB : 1 ≤ B) :
    numBlocks B (B + L) = 1 + numBlocks B L := by
  unfold numBlocks
  have h1 : B + L + B - 1 = (L + B - 1) + B := by omega
  rw [h1, Nat.add_div_right _ hB]
  omega

theorem numBlocks_of_pos_le {B L : ℕ} (h1 : 1 ≤ L) (h2 : L ≤ B) :
    numBlocks B L = 1 := by
  unfold numBlocks
  have hlo : 1 ≤ (L + B - 1) / B := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hhi : (L + B - 1) / B < 2 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem numBlocks_sub_mul_left {B len m : ℕ} (hB : 1 ≤ B) (hle : m * B ≤ len) :
    numBlocks B (len - m * B) = numBlocks B len - m := by
  by_cases heq : len = m * B
  · subst heq
    rw [Nat.sub_self, numBlocks_zero, numBlocks_of_mod_zero hB (Nat.mul_mod_left m B),
      Nat.mul_div_cancel m hB, Nat.sub_self]
  · have hlt : m * B < len := lt_of_le_of_ne hle (Ne.symm heq)
    unfold numBlocks
    have h1 : len + B - 1 = (len - m * B + B - 1) + m * B := by omega
    rw [h1, Nat.add_mul_div_right _ _ hB, Nat.add_sub_cancel]

theorem numBlocks_mul_add_one {B m : ℕ} (hB : 1 ≤ B) :
    numBlocks B (m * B + 1) = m + 1 := by
  unfold numBlocks
  have hmul : m * B + B = B * (m + 1) := by ring
  have h1 : m * B + 1 + B - 1 = B * (m + 1) := by omega
  rw [h1, Nat.mul_div_cancel_left _ hB]

theorem div_add_one_le_numBlocks {B k N : ℕ} (hB : 1 ≤ B) (hk : k + B ≤ N + B - 1) :
    k / B + 1 ≤ numBlocks B N := by
  unfold numBlocks
  have h2 := Nat.div_le_div_right (c := B) hk
  rwa [Nat.add_div_right k hB] at h2

/-- Discrete external-memory scan I/O bound `scan(N) = max(1, ⌈N / B⌉)`. -/
@[expose]
def scanIO (B N : ℕ) : ℕ :=
  max 1 (numBlocks B N)

/-- Discrete external-memory sorting I/O bound
`sort(N) = scan(N) * (⌊log_{M/B}(scan(N))⌋ + 1)`. -/
@[expose]
def sortIO (M B N : ℕ) : ℕ :=
  scanIO B N * (Nat.log (M / B) (scanIO B N) + 1)

theorem scanIO_eq_numBlocks_of_pos {B N : ℕ} (h : 1 ≤ numBlocks B N) :
    scanIO B N = numBlocks B N :=
  max_eq_right h

theorem sortIO_eq_mul_log (M B N : ℕ) :
    sortIO M B N = scanIO B N * (Nat.log (M / B) (scanIO B N) + 1) :=
  rfl

theorem one_le_scanIO (B N : ℕ) : 1 ≤ scanIO B N := le_max_left _ _

theorem numBlocks_le_scanIO (B N : ℕ) : numBlocks B N ≤ scanIO B N := le_max_right _ _

theorem scanIO_mono {B N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : scanIO B N₁ ≤ scanIO B N₂ :=
  max_le_max_left 1 (numBlocks_mono h)

theorem scanIO_le_sortIO (M B N : ℕ) : scanIO B N ≤ sortIO M B N := by
  unfold sortIO
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem one_le_sortIO (M B N : ℕ) : 1 ≤ sortIO M B N :=
  (one_le_scanIO B N).trans (scanIO_le_sortIO M B N)

theorem sortIO_mono {M B N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : sortIO M B N₁ ≤ sortIO M B N₂ := by
  unfold sortIO
  have hs := scanIO_mono (B := B) h
  exact Nat.mul_le_mul hs (Nat.add_le_add_right (Nat.log_mono_right hs) 1)

theorem scanIO_add_le {B N₁ N₂ : ℕ} (hB : 1 ≤ B) :
    scanIO B (N₁ + N₂) ≤ scanIO B N₁ + scanIO B N₂ := by
  unfold scanIO
  have hnb := numBlocks_add_le (B := B) (N₁ := N₁) (N₂ := N₂) hB
  omega

theorem scanIO_mul_le {B c N : ℕ} (hB : 1 ≤ B) (hc : 1 ≤ c) :
    scanIO B (c * N) ≤ c * scanIO B N := by
  induction c with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
          have h1 : (k' + 2) * N = (k' + 1) * N + N := by ring
          rw [h1]
          calc scanIO B ((k' + 1) * N + N)
              ≤ scanIO B ((k' + 1) * N) + scanIO B N := scanIO_add_le hB
            _ ≤ (k' + 1) * scanIO B N + scanIO B N := Nat.add_le_add_right (ih (by omega)) _
            _ = (k' + 2) * scanIO B N := by ring

theorem sortIO_mul_le {M B c N : ℕ} (hB : 1 ≤ B) (hM : 2 * B ≤ M) (hc : 1 ≤ c) :
    sortIO M B (c * N) ≤ c * (Nat.log (M / B) c + 2) * sortIO M B N := by
  unfold sortIO
  have hF : 2 ≤ M / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hs : scanIO B (c * N) ≤ c * scanIO B N := scanIO_mul_le hB hc
  have hlog_le : Nat.log (M / B) (scanIO B (c * N)) ≤
      Nat.log (M / B) c + Nat.log (M / B) (scanIO B N) + 1 := by
    calc Nat.log (M / B) (scanIO B (c * N))
        ≤ Nat.log (M / B) (c * scanIO B N) := Nat.log_mono_right hs
      _ ≤ Nat.log (M / B) c + Nat.log (M / B) (scanIO B N) + 1 := by
          have hpow : c * scanIO B N <
              (M / B) ^ (Nat.log (M / B) c + 1 + (Nat.log (M / B) (scanIO B N) + 1)) := by
            rw [pow_add]
            exact Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by omega) c)
              (Nat.lt_pow_succ_log_self (by omega) (scanIO B N))
          have hlt := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero (by omega)
            (Nat.ne_of_gt (one_le_scanIO B N))) hpow
          omega
  have h1 : Nat.log (M / B) (scanIO B (c * N)) + 1 ≤
      (Nat.log (M / B) c + 2) * (Nat.log (M / B) (scanIO B N) + 1) := by
    nlinarith
  calc scanIO B (c * N) * (Nat.log (M / B) (scanIO B (c * N)) + 1)
      ≤ (c * scanIO B N) * ((Nat.log (M / B) c + 2) * (Nat.log (M / B) (scanIO B N) + 1)) :=
        Nat.mul_le_mul hs h1
    _ = c * (Nat.log (M / B) c + 2) *
        (scanIO B N * (Nat.log (M / B) (scanIO B N) + 1)) := by ring

/-- Two-sided asymptotic equivalence between `sortIO M B N` and the real-valued Aggarwal–Vitter
formula `(N / B) * log_{M/B}(N / B)` whenever `2 * B ≤ M ≤ N`. -/
theorem sortIO_asymptotic_equiv {M B N : ℕ} (hB : 1 ≤ B) (hM : 2 * B ≤ M) (hN : M ≤ N) :
    ((N : ℝ) / B) * (Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B)) ≤
        2 * (sortIO M B N : ℝ) ∧
      (sortIO M B N : ℝ) ≤
        16 * (((N : ℝ) / B) * (Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B))) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hF : 2 ≤ M / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hFpos : (1 : ℝ) < (M / B : ℕ) := by exact_mod_cast (by omega : 1 < M / B)
  have hMB_gt1 : (1 : ℝ) < (M : ℝ) / B := by
    rw [one_lt_div hBpos]; exact_mod_cast (by omega : B < M)
  have hq_ge : 2 ≤ numBlocks B N := by
    have := div_le_numBlocks (B := B) (N := N) hB
    have hdiv : 2 ≤ N / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
    omega
  have hq_pos : (0 : ℝ) < (numBlocks B N : ℝ) := by exact_mod_cast (by omega : 0 < numBlocks B N)
  have hscan_eq : scanIO B N = numBlocks B N := max_eq_right (by omega)
  have hNB_le_q : (N : ℝ) / B ≤ (numBlocks B N : ℝ) := by
    rw [div_le_iff₀ hBpos]
    exact_mod_cast le_numBlocks_mul (B := B) (N := N) hB
  have hq_le_2NB : (numBlocks B N : ℝ) ≤ 2 * ((N : ℝ) / B) := by
    have h1 : numBlocks B N ≤ N / B + 1 := numBlocks_le_add_one hB
    have h3 : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / B := by
      rw [le_div_iff₀ hBpos]; exact_mod_cast Nat.div_mul_le_self N B
    have h4 : (1 : ℝ) ≤ (N : ℝ) / B := by
      rw [one_le_div hBpos]; exact_mod_cast (by omega : B ≤ N)
    have h5 : (numBlocks B N : ℝ) ≤ ((N / B : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hq_ge_F : M / B ≤ numBlocks B N :=
    (Nat.div_le_div_right (c := B) hN).trans (div_le_numBlocks hB)
  have hlog_ge1 : 1 ≤ Nat.log (M / B) (numBlocks B N) :=
    Nat.le_log_of_pow_le (by omega) (by simpa using hq_ge_F)
  have hF_le_MB : ((M / B : ℕ) : ℝ) ≤ (M : ℝ) / B := by
    rw [le_div_iff₀ hBpos]; exact_mod_cast Nat.div_mul_le_self M B
  have hMB_le_2F : (M : ℝ) / B ≤ 2 * ((M / B : ℕ) : ℝ) := by
    rw [div_le_iff₀ hBpos]
    have hmod : M < (M / B + 1) * B := by
      have h1 := Nat.div_add_mod M B
      have h2 := Nat.mod_lt M hB
      nlinarith
    have hle : M ≤ 2 * (M / B) * B := by nlinarith
    exact_mod_cast hle
  have hlogF_pos : 0 < Real.log ((M / B : ℕ) : ℝ) := Real.log_pos hFpos
  have hlogMB_pos : 0 < Real.log ((M : ℝ) / B) := Real.log_pos hMB_gt1
  have hlogF_le_logMB : Real.log ((M / B : ℕ) : ℝ) ≤ Real.log ((M : ℝ) / B) :=
    Real.log_le_log (by linarith) hF_le_MB
  have hlt_pow : (numBlocks B N : ℝ) <
      ((M / B : ℕ) : ℝ) ^ (Nat.log (M / B) (numBlocks B N) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega) (numBlocks B N)
  have hlogq_le : Real.log (numBlocks B N : ℝ) ≤
      ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) * Real.log ((M / B : ℕ) : ℝ) := by
    have h := Real.log_le_log hq_pos hlt_pow.le
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hpow_le : ((M / B : ℕ) : ℝ) ^ (Nat.log (M / B) (numBlocks B N)) ≤ (numBlocks B N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self (M / B) (by omega : numBlocks B N ≠ 0)
  have hlogq_ge : (Nat.log (M / B) (numBlocks B N) : ℝ) * Real.log ((M / B : ℕ) : ℝ) ≤
      Real.log (numBlocks B N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h
  have hlogMB_le_2logF : Real.log ((M : ℝ) / B) ≤ 2 * Real.log ((M / B : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((M / B : ℕ) : ℝ) := by exact_mod_cast hF
    have hle : (M : ℝ) / B ≤ ((M / B : ℕ) : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsort : (sortIO M B N : ℝ) =
      (numBlocks B N : ℝ) * ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) := by
    unfold sortIO; rw [hscan_eq]; push_cast; rfl
  have hNB_pos : (0 : ℝ) < (N : ℝ) / B := by
    exact div_pos (by exact_mod_cast (by omega : 0 < N)) hBpos
  have hlogNB_nn : 0 ≤ Real.log ((N : ℝ) / B) :=
    Real.log_nonneg (by rw [one_le_div hBpos]; exact_mod_cast (by omega : B ≤ N))
  constructor
  · have hlogNB_le : Real.log ((N : ℝ) / B) ≤ Real.log (numBlocks B N : ℝ) :=
      Real.log_le_log hNB_pos hNB_le_q
    have hdiv_le : Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B) ≤
        ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) := by
      rw [div_le_iff₀ hlogMB_pos]
      calc Real.log ((N : ℝ) / B)
          ≤ ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) * Real.log ((M / B : ℕ) : ℝ) :=
            hlogNB_le.trans hlogq_le
        _ ≤ ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) * Real.log ((M : ℝ) / B) :=
            mul_le_mul_of_nonneg_left hlogF_le_logMB (by positivity)
    rw [hsort]
    have hprod : ((N : ℝ) / B) * (Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B)) ≤
        (numBlocks B N : ℝ) * ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) :=
      mul_le_mul hNB_le_q hdiv_le (div_nonneg hlogNB_nn hlogMB_pos.le) hq_pos.le
    nlinarith
  · have h2le : (2 : ℝ) ≤ (N : ℝ) / B := by
      rw [le_div_iff₀ hBpos]; exact_mod_cast (by omega : 2 * B ≤ N)
    have hsq : (numBlocks B N : ℝ) ≤ ((N : ℝ) / B) ^ 2 := by nlinarith
    have hlogq_le_2logNB : Real.log (numBlocks B N : ℝ) ≤ 2 * Real.log ((N : ℝ) / B) := by
      have h := Real.log_le_log hq_pos hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hnat_le : ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) ≤
        2 * (Nat.log (M / B) (numBlocks B N) : ℝ) := by
      have : (1 : ℝ) ≤ (Nat.log (M / B) (numBlocks B N) : ℝ) := by exact_mod_cast hlog_ge1
      linarith
    have hlog_bound : (Nat.log (M / B) (numBlocks B N) : ℝ) ≤
        2 * (Real.log ((N : ℝ) / B) / Real.log ((M / B : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogF_pos]
      exact hlogq_ge.trans hlogq_le_2logNB
    have hdiv_step : Real.log ((N : ℝ) / B) / Real.log ((M / B : ℕ) : ℝ) ≤
        2 * (Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hlogF_pos hlogMB_pos]
      nlinarith
    have hlog_final : ((Nat.log (M / B) (numBlocks B N) : ℝ) + 1) ≤
        8 * (Real.log ((N : ℝ) / B) / Real.log ((M : ℝ) / B)) := by
      linarith
    rw [hsort]
    have hmul := mul_le_mul hq_le_2NB hlog_final (by positivity) (by positivity)
    linarith

/-! ### Contiguous block-packed disk slices -/

/-- Split a list `xs` into contiguous blocks of size `B` (all full of length `B` except possibly
the final block). -/
@[expose]
def packBlocks {α : Type*} (B : ℕ) : List α → List (List α)
  | [] => []
  | x :: xs =>
      if B = 0 then []
      else
        (x :: xs).take B :: packBlocks B ((x :: xs).drop B)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem packBlocks_nil {α : Type*} (B : ℕ) : packBlocks B ([] : List α) = [] := by
  simp [packBlocks]

theorem packBlocks_flatten {α : Type*} {B : ℕ} (hB : 1 ≤ B) (xs : List α) :
    (packBlocks B xs).flatten = xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      subst hn
      cases xs with
      | nil => simp [packBlocks]
      | cons x tl =>
          unfold packBlocks
          have hne : B ≠ 0 := by omega
          simp only [hne, ↓reduceIte, List.flatten_cons]
          have hlt : ((x :: tl).drop B).length < (x :: tl).length := by
            simp only [List.length_drop, List.length_cons]; omega
          rw [ih _ hlt _ rfl, List.take_append_drop]

theorem packBlocks_length {α : Type*} {B : ℕ} (hB : 1 ≤ B) (xs : List α) :
    (packBlocks B xs).length = numBlocks B xs.length := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      subst hn
      cases xs with
      | nil => simp [packBlocks, numBlocks_zero]
      | cons x tl =>
          unfold packBlocks
          have hne : B ≠ 0 := by omega
          simp only [hne, ↓reduceIte, List.length_cons]
          have hlt : ((x :: tl).drop B).length < (x :: tl).length := by
            simp only [List.length_drop, List.length_cons]; omega
          rw [ih _ hlt _ rfl]
          simp only [List.length_drop, List.length_cons]
          unfold numBlocks
          by_cases hle : B ≤ tl.length + 1
          · have h1 : tl.length + 1 - B + B - 1 = tl.length := by omega
            have h2 : tl.length + 1 + B - 1 = tl.length + B := by omega
            rw [h1, h2, Nat.add_div_right _ hB]
          · have h1 : tl.length + 1 - B = 0 := by omega
            rw [h1]
            have h0 : (0 + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
            have h2 : (tl.length + 1 + B - 1) / B = 1 :=
              Nat.le_antisymm
                (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
                ((Nat.le_div_iff_mul_le hB).mpr (by omega))
            omega

theorem packBlocks_block_length_le {α : Type*} {B : ℕ} (hB : 1 ≤ B) (xs : List α) :
    ∀ blk ∈ packBlocks B xs, blk.length ≤ B := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil => simp [packBlocks]
      | cons x tl =>
          unfold packBlocks
          have hne : B ≠ 0 := by omega
          simp only [hne, ↓reduceIte, List.mem_cons]
          rintro blk (rfl | hmem)
          · exact List.length_take_le B (x :: tl)
          · have hlt : ((x :: tl).drop B).length < n := by
              simp only [List.length_drop, List.length_cons] at hn ⊢; omega
            exact ih _ hlt _ rfl blk hmem

/-- `DiskSlice disk B base xs` means the list `xs` is stored contiguously in blocks of size `B`
starting at disk address `base`, i.e., for each `i < numBlocks B xs.length`,
`disk (base + i) = (xs.drop (i * B)).take B`. -/
@[expose]
def DiskSlice {W : ℕ} (disk : ℕ → List (EMElem W)) (B base : ℕ)
    (xs : List (EMElem W)) : Prop :=
  ∀ i : ℕ, i < numBlocks B xs.length →
    disk (base + i) = (xs.drop (i * B)).take B

theorem diskSlice_nil {W : ℕ} (disk : ℕ → List (EMElem W)) (B base : ℕ) :
    DiskSlice disk B base [] := by
  intro i hi
  rw [List.length_nil, numBlocks_zero] at hi
  omega

theorem DiskSlice.frame_unchanged {W : ℕ} {disk₁ disk₂ : ℕ → List (EMElem W)}
    {B base : ℕ} {xs : List (EMElem W)}
    (h : DiskSlice disk₁ B base xs)
    (heq : ∀ i < numBlocks B xs.length, disk₂ (base + i) = disk₁ (base + i)) :
    DiskSlice disk₂ B base xs := fun i hi => (heq i hi).trans (h i hi)

theorem DiskSlice.updateAt_of_disjoint {W : ℕ} {disk : ℕ → List (EMElem W)}
    {B base addr : ℕ} {blk : List (EMElem W)} {xs : List (EMElem W)}
    (h : DiskSlice disk B base xs)
    (hdisj : addr < base ∨ base + numBlocks B xs.length ≤ addr) :
    DiskSlice (updateAt disk addr blk) B base xs := by
  refine h.frame_unchanged fun i hi => ?_
  have hne : base + i ≠ addr := by omega
  simp [hne]

/-- Write a list `xs` into `disk` starting at `base` in `B`-sized blocks (functional helper for
specifying initial/final disk states). -/
@[expose]
def writeSlice {W : ℕ} (disk : ℕ → List (EMElem W)) (B base : ℕ)
    (xs : List (EMElem W)) : ℕ → List (EMElem W) :=
  fun a =>
    if base ≤ a ∧ a < base + numBlocks B xs.length then
      (xs.drop ((a - base) * B)).take B
    else disk a

theorem diskSlice_writeSlice {W : ℕ} (disk : ℕ → List (EMElem W)) (B base : ℕ)
    (xs : List (EMElem W)) :
    DiskSlice (writeSlice disk B base xs) B base xs := by
  intro i hi
  unfold writeSlice
  have hcond : base ≤ base + i ∧ base + i < base + numBlocks B xs.length := by omega
  simp [hcond]

theorem writeSlice_wellFormed {W : ℕ} {disk : ℕ → List (EMElem W)} {B base : ℕ}
    (hd : ∀ a, (disk a).length ≤ B) (xs : List (EMElem W)) :
    ∀ a, (writeSlice disk B base xs a).length ≤ B := by
  intro a
  unfold writeSlice
  split_ifs
  · exact List.length_take_le B _
  · exact hd a

theorem writeSlice_of_outside {W : ℕ} {disk : ℕ → List (EMElem W)} {B base a : ℕ}
    {xs : List (EMElem W)} (hout : a < base ∨ base + numBlocks B xs.length ≤ a) :
    writeSlice disk B base xs a = disk a := by
  unfold writeSlice
  have : ¬ (base ≤ a ∧ a < base + numBlocks B xs.length) := by omega
  simp [this]

end Papers.arxiv_2210_13057
