module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.ComplexityMask
public import Papers.arxiv_2208_14729.SegmentTreeQuery
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Shared Additive Word-RAM Building Blocks for `NrNFAwtl` Simulation

This module builds the reusable `Fin 28` additive-fragment `Cslib.WordRAM` subroutines shared by
both the deterministic simulator (`ComplexityDet.lean`, Theorem 18) and the nondeterministic
certificate verifier (`Complexity.lean`, Corollary 19):

* `dispatchAux`: constant-depth additive case dispatch on a register holding a bounded index.
* `setTreeBaseCode`: computes `treeBase + c * (2 * M)` via `c` additions (zero multiplication).
* `initTreesLoopCode`: populates `k` disjoint segment trees from the input word in `O_k(n log n)`.
* `queryNonTransAux`: computes `minNextGe` across all non-translucent letters in `O_k(log n)`.
* `deleteAtBestCode`: deletes position `sBestPos` from the tree of letter `sBestLet` in
  `O_k(log n)`.
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Simulator Register Layout (`Fin 28`) -/

/-- Embedding of the 18 segment-tree registers into the 28 simulator registers. -/
def segEmb : Fin 18 → Fin 28 := Fin.castAdd 10

/-- `segEmb` is injective. -/
theorem segEmb_injective : Function.Injective segEmb := Fin.castAdd_injective 18 10

/-- Constant `0` register. -/
abbrev sZero : Fin 28 := 0
/-- Constant `1` register. -/
abbrev sOne : Fin 28 := 1
/-- Word length `n`. -/
abbrev sN : Fin 28 := 2
/-- Segment tree height `h`. -/
abbrev sH : Fin 28 := 3
/-- Leaf capacity `M = 2 ^ h`. -/
abbrev sM : Fin 28 := 4
/-- Base address of `pow2[0..h]` table. -/
abbrev sPowBase : Fin 28 := 5
/-- Base address of active segment tree. -/
abbrev sBase : Fin 28 := 6
/-- Leaf position `pos`. -/
abbrev sPos : Fin 28 := 7
/-- Output of `nextGe`. -/
abbrev sAns : Fin 28 := 8
/-- Scratch register 1 (shared with segment tree). -/
abbrev sTmp1 : Fin 28 := 12
/-- Scratch register 2 (shared with segment tree). -/
abbrev sTmp2 : Fin 28 := 13
/-- Current automaton state index. -/
abbrev sState : Fin 28 := 18
/-- Current head position `0 ≤ head ≤ n`. -/
abbrev sHead : Fin 28 := 19
/-- Best (minimum) active non-translucent position found so far. -/
abbrev sBestPos : Fin 28 := 20
/-- Letter index achieving `sBestPos`. -/
abbrev sBestLet : Fin 28 := 21
/-- Base address of letter-`0` segment tree. -/
abbrev sTreeBase : Fin 28 := 22
/-- Per-tree address stride `2 * M`. -/
abbrev sTreeStride : Fin 28 := 23
/-- Halting flag (`0` = running, `1` = halted). -/
abbrev sDone : Fin 28 := 24
/-- Final acceptance flag (`0` = reject, `1` = accept). -/
abbrev sResult : Fin 28 := 25
/-- Pointer to next certificate word (used by verifier). -/
abbrev sCertPtr : Fin 28 := 26
/-- End pointer of certificate region (used by verifier). -/
abbrev sCertEnd : Fin 28 := 27

/-- Memory invariant asserting all `k` per-letter segment trees accurately represent `alive`. -/
def AllTreesRep {α : Type*} {k : ℕ} (mem : ℕ → ℕ) (treeBase h : ℕ)
    (w : List α) (alive : ℕ → Bool) (eα : α ≃ Fin k) : Prop :=
  ∀ c : Fin k, SegTreeRep mem (treeBase + c.val * (2 * 2 ^ h)) h (letterAct w alive eα c)

/-- Framing for `AllTreesRep`. -/
theorem AllTreesRep.of_eqOn {α : Type*} {k : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    {treeBase h : ℕ} {w : List α} {alive : ℕ → Bool} {eα : α ≃ Fin k}
    (hrep : AllTreesRep mem₁ treeBase h w alive eα)
    (heq : ∀ a, treeBase + 1 ≤ a → a < treeBase + k * (2 * 2 ^ h) → mem₂ a = mem₁ a) :
    AllTreesRep mem₂ treeBase h w alive eα := by
  intro c
  refine (hrep c).of_eqOn fun u hu1 hu2 => heq _ (by omega) ?_
  have hle : (c.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
    Nat.mul_le_mul_right _ c.isLt
  rw [Nat.add_mul, one_mul] at hle
  omega

/-- Zeroed memory in `[treeBase + 1, treeBase + k * (2 * 2 ^ h))` represents the empty mask. -/
theorem allTreesRep_of_zero {α : Type*} {k : ℕ} {mem : ℕ → ℕ}
    {treeBase h : ℕ} (w : List α) (eα : α ≃ Fin k)
    (hz : ∀ a, treeBase + 1 ≤ a → a < treeBase + k * (2 * 2 ^ h) → mem a = 0) :
    AllTreesRep mem treeBase h w (fun _ => false) eα := by
  intro c
  rw [letterAct_false]
  refine segTreeRep_of_zero fun u hu1 hu2 => hz _ (by omega) ?_
  have hle : (c.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
    Nat.mul_le_mul_right _ c.isLt
  rw [Nat.add_mul, one_mul] at hle
  omega

/-! ## Helper 1: Additive Constant-Depth Index Dispatch -/

/-- Additive dispatch on register `rIdx` over indices `0 .. m - 1`, using scratch `rCmp`. -/
def dispatchAux {r : ℕ} (rIdx rCmp : Fin r) (branches : ℕ → Code .standard r)
    (fallback : Code .standard r) : ℕ → Code .standard r
  | 0 => fallback
  | m + 1 => ram[
      rCmp ← #m;
      if rIdx = rCmp then [⟪branches m⟫] else [⟪dispatchAux rIdx rCmp branches fallback m⟫]
    ]

/-- `dispatchAux` is additive whenever all branches and fallback are additive. -/
theorem codeIsAdditive_dispatchAux {r : ℕ} (rIdx rCmp : Fin r)
    (branches : ℕ → Code .standard r) (fallback : Code .standard r) (m : ℕ)
    (hb : ∀ j < m, codeIsAdditive (branches j)) (hf : codeIsAdditive fallback) :
    codeIsAdditive (dispatchAux rIdx rCmp branches fallback m) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    exact ⟨trivial, hb m (Nat.lt_succ_self m), ih (fun j hj => hb j (by omega))⟩

/-- Execution of `dispatchAux` when `x.regs rIdx = j < m`. -/
theorem execWithin_dispatchAux_hit {r w m j T : ℕ} {rIdx rCmp : Fin r}
    (hne : rIdx ≠ rCmp) (hj : j < m) (hfit : Fits w m)
    {branches : ℕ → Code .standard r} {fallback : Code .standard r}
    {x : Data r} {P : Data r → Prop}
    (hr : x.regs rIdx = j)
    (hbr : ∀ x' : Data r, (∀ i, i ≠ rCmp → x'.regs i = x.regs i) → x'.mem = x.mem →
      ∃ y, ExecWithin w (branches j) x' y T ∧ P y) :
    ∃ y, ExecWithin w (dispatchAux rIdx rCmp branches fallback m) x y (T + 4 * m) ∧ P y := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    have hfit_m : Fits w m := hfit.of_le (Nat.le_succ m)
    let x₁ := x.set rCmp m
    have hconst : ExecWithin (B := .standard) w ram[rCmp ← #m] x x₁ 1 :=
      ExecWithin.const hfit_m
    have hIdx1 : x₁.regs rIdx = j := by
      simp [x₁, Function.update_of_ne hne, hr]
    have hCmp1 : x₁.regs rCmp = m := by simp [x₁]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · obtain ⟨y, hy_exec, hyP⟩ := hbr x₁
        (fun i hi => by simp [x₁, Function.update_of_ne hi]) rfl
      refine ⟨y, ?_, hyP⟩
      have hbr_exec : ExecWithin w
          (Code.branch (.eq rIdx rCmp) (branches j) (dispatchAux rIdx rCmp branches fallback j))
          x₁ y (T + 1) :=
        ExecWithin.branch_pos (by simp [Cond.holds_eq, hIdx1, hCmp1]) hy_exec
      exact (hconst.seq hbr_exec).mono (by omega)
    · obtain ⟨y, hy_exec, hyP⟩ := ih hlt hfit_m hIdx1 (fun x' hx' hm' =>
        hbr x' (fun i hi => (hx' i hi).trans (by simp [x₁, Function.update_of_ne hi])) hm')
      refine ⟨y, ?_, hyP⟩
      have hne_jm : j ≠ m := by omega
      have hbr_exec : ExecWithin w
          (Code.branch (.eq rIdx rCmp) (branches m) (dispatchAux rIdx rCmp branches fallback m))
          x₁ y (T + 4 * m + 2) :=
        ExecWithin.branch_neg (by simp [Cond.holds_eq, hIdx1, hCmp1, hne_jm]) hy_exec
      exact (hconst.seq hbr_exec).mono (by omega)

/-- Execution of `dispatchAux` when `m ≤ x.regs rIdx` (takes `fallback`). -/
theorem execWithin_dispatchAux_miss {r w m T : ℕ} {rIdx rCmp : Fin r}
    (hne : rIdx ≠ rCmp) (hfit : Fits w m)
    {branches : ℕ → Code .standard r} {fallback : Code .standard r}
    {x : Data r} {P : Data r → Prop}
    (hr : m ≤ x.regs rIdx)
    (hfb : ∀ x' : Data r, (∀ i, i ≠ rCmp → x'.regs i = x.regs i) → x'.mem = x.mem →
      ∃ y, ExecWithin w fallback x' y T ∧ P y) :
    ∃ y, ExecWithin w (dispatchAux rIdx rCmp branches fallback m) x y (T + 4 * m) ∧ P y := by
  induction m generalizing x with
  | zero =>
    obtain ⟨y, hy_exec, hyP⟩ := hfb x (fun _ _ => rfl) rfl
    exact ⟨y, hy_exec.mono (by omega), hyP⟩
  | succ m ih =>
    have hfit_m : Fits w m := hfit.of_le (Nat.le_succ m)
    let x₁ := x.set rCmp m
    have hconst : ExecWithin (B := .standard) w ram[rCmp ← #m] x x₁ 1 :=
      ExecWithin.const hfit_m
    have hIdx1 : x₁.regs rIdx = x.regs rIdx := by simp [x₁, Function.update_of_ne hne]
    have hCmp1 : x₁.regs rCmp = m := by simp [x₁]
    obtain ⟨y, hy_exec, hyP⟩ := ih hfit_m (x := x₁) (by rw [hIdx1]; omega) (fun x' hx' hm' =>
      hfb x' (fun i hi => (hx' i hi).trans (by simp [x₁, Function.update_of_ne hi])) hm')
    refine ⟨y, ?_, hyP⟩
    have hne_im : x.regs rIdx ≠ m := by omega
    have hbr_exec : ExecWithin w
        (Code.branch (.eq rIdx rCmp) (branches m) (dispatchAux rIdx rCmp branches fallback m))
        x₁ y (T + 4 * m + 2) :=
      ExecWithin.branch_neg (by simp [Cond.holds_eq, hIdx1, hCmp1, hne_im]) hy_exec
    exact (hconst.seq hbr_exec).mono (by omega)

/-! ## Helper 2: Additive Tree Base Offset (`setTreeBaseCode`) -/

/-- Add `sTreeStride` to `sBase` exactly `c` times. -/
def addStrideCode : ℕ → Code .standard 28
  | 0 => ram[sZero ← #0]
  | 1 => ram[sBase ← sBase + sTreeStride]
  | c + 2 => ram[sBase ← sBase + sTreeStride; ⟪addStrideCode (c + 1)⟫]

/-- Compute `sBase := sTreeBase + c * sTreeStride` using only `c` additions (no multiplication). -/
def setTreeBaseCode : ℕ → Code .standard 28
  | 0 => ram[sBase ← sTreeBase]
  | c + 1 => ram[sBase ← sTreeBase; ⟪addStrideCode (c + 1)⟫]

/-- `addStrideCode c` is additive. -/
theorem codeIsAdditive_addStride (c : ℕ) : codeIsAdditive (addStrideCode c) := by
  induction c with
  | zero => exact codeIsAdditive_const _ _
  | succ c ih =>
    cases c with
    | zero => exact codeIsAdditive_add _ _ _
    | succ c => exact codeIsAdditive_seq (codeIsAdditive_add _ _ _) ih

/-- `setTreeBaseCode c` is additive. -/
theorem codeIsAdditive_setTreeBase (c : ℕ) : codeIsAdditive (setTreeBaseCode c) := by
  cases c with
  | zero => trivial
  | succ c => exact ⟨trivial, codeIsAdditive_addStride (c + 1)⟩

private theorem execWithin_addStride {w c base0 stride : ℕ} {x : Data 28}
    (hc : 1 ≤ c)
    (hfit : Fits w (base0 + c * stride))
    (hB : x.regs sBase = base0) (hS : x.regs sTreeStride = stride) :
    ExecWithin w (addStrideCode c) x (x.set sBase (base0 + c * stride)) c := by
  induction c generalizing x base0 with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero =>
      simpa [addStrideCode, BinOp.eval, hB, hS] using
        ExecWithin.bin (w := w) (f := .add) (d := sBase) (i := sBase) (j := sTreeStride) (x := x)
          (by simpa [BinOp.eval, hB, hS] using hfit)
    | succ c =>
      have hfit1 : Fits w (base0 + stride) := by
        apply hfit.of_le
        have h1 : 1 * stride ≤ (c + 1 + 1) * stride := Nat.mul_le_mul_right stride (by omega)
        omega
      have hstep1 : ExecWithin (B := .standard) w ram[sBase ← sBase + sTreeStride] x
          (x.set sBase (base0 + stride)) 1 := by
        simpa [BinOp.eval, hB, hS] using
          ExecWithin.bin (w := w) (f := .add) (d := sBase) (i := sBase) (j := sTreeStride) (x := x)
            (by simpa [BinOp.eval, hB, hS] using hfit1)
      have heq_mul : base0 + stride + (c + 1) * stride = base0 + (c + 1 + 1) * stride := by ring
      have hrest := ih (x := x.set sBase (base0 + stride)) (base0 := base0 + stride)
        (by omega) (heq_mul.symm ▸ hfit) (by wram_simp) (by wram_simp [hS])
      rw [Data.set_set, heq_mul] at hrest
      exact (hstep1.seq hrest).mono (by omega)

/-- Correctness of `setTreeBaseCode c`: sets `sBase` to `treeBase + c * stride` in `c + 1` steps. -/
theorem execWithin_setTreeBase {w c treeBase stride : ℕ} {x : Data 28}
    (hfit : Fits w (treeBase + c * stride))
    (hTB : x.regs sTreeBase = treeBase) (hS : x.regs sTreeStride = stride) :
    ExecWithin w (setTreeBaseCode c) x (x.set sBase (treeBase + c * stride)) (c + 1) := by
  cases c with
  | zero =>
    simpa [setTreeBaseCode, hTB] using
      ExecWithin.copy (B := .standard) (w := w) (x := x) (d := sBase) (s := sTreeBase)
  | succ c =>
    have hcopy : ExecWithin (B := .standard) w ram[sBase ← sTreeBase] x
        (x.set sBase treeBase) 1 := by
      simpa [hTB] using
        ExecWithin.copy (B := .standard) (w := w) (x := x) (d := sBase) (s := sTreeBase)
    have hadd := execWithin_addStride (x := x.set sBase treeBase) (c := c + 1)
      (base0 := treeBase) (stride := stride) (by omega) hfit (by wram_simp) (by wram_simp [hS])
    rw [Data.set_set] at hadd
    exact (hcopy.seq hadd).mono (by omega)

/-! ## Helper 3: Lifting Segment-Tree Subroutines via `segEmb` -/

/-- Lifted `buildPow2Code` on `Fin 28`. -/
theorem execWithin_buildPow2_emb {w n powBase : ℕ} {x : Data 28}
    (hw : 1 ≤ w)
    (hfitM : Fits w (2 ^ segHeight n))
    (hfitAddr : Fits w (powBase + segHeight n))
    (hrN : x.regs sN = n)
    (hrPB : x.regs sPowBase = powBase) :
    ∃ y, ExecWithin w (buildPow2Code.rename segEmb) x y (6 * segHeight n + 7) ∧
      y.regs sZero = 0 ∧ y.regs sOne = 1 ∧ y.regs sN = n ∧ y.regs sPowBase = powBase ∧
      y.regs sH = segHeight n ∧ y.regs sM = 2 ^ segHeight n ∧
      (∀ r : Fin 28, 18 ≤ r.val → y.regs r = x.regs r) ∧
      Pow2Rep y.mem powBase (segHeight n) ∧
      (∀ a, a < powBase ∨ powBase + segHeight n < a → y.mem a = x.mem a) := by
  obtain ⟨y₀, hy₀, h0, h1, hN, hPB, hH, hM, hPow, hFr⟩ :=
    execWithin_buildPow2 (x := x.comap segEmb) hw hfitM hfitAddr hrN hrPB
  refine ⟨y₀.extend segEmb x, hy₀.rename segEmb_injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPow, hFr⟩
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rZero).trans h0
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rOne).trans h1
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rN).trans hN
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPowBase).trans hPB
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rH).trans hH
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rM).trans hM
  · intro r hr
    apply Function.extend_apply'
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [segEmb, Fin.val_castAdd] at this
    omega

/-- Lifted `insertLeafCode` on `Fin 28`. -/
theorem execWithin_insertLeaf_emb {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 28}
    (hw : 1 ≤ w) (hpos : pos < 2 ^ h) (hf : act pos = false)
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase) (hrBase : x.regs sBase = base)
    (hrPos : x.regs sPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w (insertLeafCode.rename segEmb) x y (15 * h + 9) ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ r = sBase ∨ r = sPos ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      SegTreeRep y.mem base h (Function.update act pos true) ∧
      (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y₀, hy₀, hPres, hSeg', hFr⟩ :=
    execWithin_insertLeaf (x := x.comap segEmb) hw hpos hf hdisj hfit
      hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg
  refine ⟨y₀.extend segEmb x, hy₀.rename segEmb_injective, ?_, hSeg', hFr⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rZero).trans (hPres rZero (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rOne).trans (hPres rOne (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rN).trans (hPres rN (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rH).trans (hPres rH (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rM).trans (hPres rM (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPowBase).trans (hPres rPowBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rBase).trans (hPres rBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPos).trans (hPres rPos (by simp))
  · apply Function.extend_apply'
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [segEmb, Fin.val_castAdd] at this
    omega

/-- Lifted `deleteLeafCode` on `Fin 28`. -/
theorem execWithin_deleteLeaf_emb {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 28}
    (hw : 1 ≤ w) (hpos : pos < 2 ^ h) (ht : act pos = true)
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase) (hrBase : x.regs sBase = base)
    (hrPos : x.regs sPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w (deleteLeafCode.rename segEmb) x y (15 * h + 9) ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ r = sBase ∨ r = sPos ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      SegTreeRep y.mem base h (Function.update act pos false) ∧
      (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y₀, hy₀, hPres, hSeg', hFr⟩ :=
    execWithin_deleteLeaf (x := x.comap segEmb) hw hpos ht hdisj hfit
      hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg
  refine ⟨y₀.extend segEmb x, hy₀.rename segEmb_injective, ?_, hSeg', hFr⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rZero).trans (hPres rZero (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rOne).trans (hPres rOne (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rN).trans (hPres rN (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rH).trans (hPres rH (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rM).trans (hPres rM (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPowBase).trans (hPres rPowBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rBase).trans (hPres rBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPos).trans (hPres rPos (by simp))
  · apply Function.extend_apply'
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [segEmb, Fin.val_castAdd] at this
    omega

/-- Lifted `nextGeCode` on `Fin 28`. -/
theorem execWithin_nextGe_emb {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 28}
    (hw : 1 ≤ w) (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase) (hrBase : x.regs sBase = base)
    (hrPos : x.regs sPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w (nextGeCode.rename segEmb) x y (28 * h + 22) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ r = sBase ∨ r = sPos ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      y.regs sAns = nextGeSpec act (2 ^ h) pos := by
  obtain ⟨y₀, hy₀, hMem, hPres, hAns⟩ :=
    execWithin_nextGe (x := x.comap segEmb) hw hdisj hfit
      hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg
  refine ⟨y₀.extend segEmb x, hy₀.rename segEmb_injective, hMem, ?_,
    (segEmb_injective.extend_apply y₀.regs x.regs rAns).trans hAns⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rZero).trans (hPres rZero (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rOne).trans (hPres rOne (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rN).trans (hPres rN (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rH).trans (hPres rH (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rM).trans (hPres rM (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPowBase).trans (hPres rPowBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rBase).trans (hPres rBase (by simp))
  · exact (segEmb_injective.extend_apply y₀.regs x.regs rPos).trans (hPres rPos (by simp))
  · apply Function.extend_apply'
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [segEmb, Fin.val_castAdd] at this
    omega

/-! ## Helper 4: Initializing All `k` Segment Trees (`initTreesLoopCode`) -/

/-- Insert all `n` input letters (stored at memory addresses `wordOffset .. wordOffset + n - 1`)
into the `k` per-letter segment trees. -/
def initTreesLoopCode (k wordOffset : ℕ) : Code .standard 28 := ram[
  sPos ← #0;
  while sPos < sN do [
    sTmp1 ← #wordOffset;
    sTmp1 ← sPos + sTmp1;
    sTmp1 ← *sTmp1;
    ⟪dispatchAux sTmp1 sTmp2
      (fun c => ram[⟪setTreeBaseCode c⟫; ⟪insertLeafCode.rename segEmb⟫])
      ram[sZero ← #0] k⟫;
    sPos ← sPos + sOne
  ]
]

/-- `initTreesLoopCode` is additive. -/
theorem codeIsAdditive_initTreesLoop (k wordOffset : ℕ) :
    codeIsAdditive (initTreesLoopCode k wordOffset) := by
  refine ⟨trivial, trivial, codeIsAdditive_add _ _ _, trivial, ?_,
    codeIsAdditive_add _ _ _⟩
  exact codeIsAdditive_dispatchAux _ _ _ _ k
    (fun c _ => ⟨codeIsAdditive_setTreeBase c, codeIsAdditive_rename insertLeafCode_isAdditive _⟩)
    trivial

/-- Correctness and `O_k(n (h + 1))` time bound for `initTreesLoopCode`. -/
theorem execWithin_initTreesLoop {α : Type*} {w k wordOffset powBase treeBase h : ℕ}
    (word : List α) (eα : α ≃ Fin k) {x : Data 28}
    (hw : 1 ≤ w)
    (hM : word.length ≤ 2 ^ h)
    (hdisj_in : wordOffset + word.length ≤ treeBase + 1)
    (hdisj_pow : powBase + h ≤ treeBase)
    (hfit_k : Fits w k)
    (hfit_mem : Fits w (treeBase + k * (2 * 2 ^ h)))
    (hfit_off : Fits w (wordOffset + word.length))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrN : x.regs sN = word.length) (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase)
    (hrTB : x.regs sTreeBase = treeBase) (hrTS : x.regs sTreeStride = 2 * 2 ^ h)
    (hWord : ∀ i, i < word.length → x.mem (i + wordOffset) = (encodeWord eα word).getD i 0)
    (hPow : Pow2Rep x.mem powBase h)
    (hTrees0 : AllTreesRep x.mem treeBase h word (fun _ => false) eα) :
    ∃ y, ExecWithin w (initTreesLoopCode k wordOffset) x y
        (word.length * (15 * h + 5 * k + 18) + 3) ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      Pow2Rep y.mem powBase h ∧
      AllTreesRep y.mem treeBase h word (fun i => decide (i < word.length)) eα ∧
      (∀ a, a < treeBase + 1 ∨ treeBase + k * (2 * 2 ^ h) ≤ a → y.mem a = x.mem a) := by
  have hfit0 : Fits w 0 := fits_zero w
  let x₁ := x.set sPos 0
  have hinit : ExecWithin (B := .standard) w ram[sPos ← #0] x x₁ 1 := ExecWithin.const hfit0
  let I : Data 28 → Prop := fun s =>
    s.regs sZero = 0 ∧ s.regs sOne = 1 ∧ s.regs sN = word.length ∧
    s.regs sH = h ∧ s.regs sM = 2 ^ h ∧ s.regs sPowBase = powBase ∧
    (∀ r : Fin 28, 18 ≤ r.val → s.regs r = x.regs r) ∧
    s.regs sPos ≤ word.length ∧
    AllTreesRep s.mem treeBase h word (fun i => decide (i < s.regs sPos)) eα ∧
    (∀ a, a < treeBase + 1 ∨ treeBase + k * (2 * 2 ^ h) ≤ a → s.mem a = x.mem a)
  have hx₁_I : I x₁ := by
    refine ⟨by wram_simp [x₁, hrZero], by wram_simp [x₁, hrOne], by wram_simp [x₁, hrN],
      by wram_simp [x₁, hrH], by wram_simp [x₁, hrM], by wram_simp [x₁, hrPB],
      fun r hr => by
        have hne : r ≠ sPos := fun heq => by subst heq; simp [sPos] at hr
        simp only [x₁, Data.set_regs, Function.update_of_ne hne],
      by wram_simp [x₁]; omega, ?_, fun a _ => rfl⟩
    have hp0 : x₁.regs sPos = 0 := by wram_simp [x₁]
    rw [hp0]
    simpa [x₁] using hTrees0
  let body : Code .standard 28 := ram[
    sTmp1 ← #wordOffset;
    sTmp1 ← sPos + sTmp1;
    sTmp1 ← *sTmp1;
    ⟪dispatchAux sTmp1 sTmp2
      (fun c => ram[⟪setTreeBaseCode c⟫; ⟪insertLeafCode.rename segEmb⟫])
      ram[sZero ← #0] k⟫;
    sPos ← sPos + sOne
  ]
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt sPos sN) (body := body)
    I (fun s => word.length - s.regs sPos) (T := 15 * h + 5 * k + 16) (by
    intro s hIs hcond
    rcases hIs with ⟨h0, h1, hN, hH, hM', hPB, hHigh, hPle, hTrees, hFr⟩
    set pos := s.regs sPos
    have hlt : pos < word.length := by simpa [Cond.holds_lt, hN] using hcond
    have hTB : s.regs sTreeBase = treeBase := (hHigh sTreeBase (by decide)).trans hrTB
    have hTS : s.regs sTreeStride = 2 * 2 ^ h := (hHigh sTreeStride (by decide)).trans hrTS
    have hfit_wOff : Fits w wordOffset := hfit_off.of_le (by omega)
    have hfit_addr : Fits w (pos + wordOffset) := hfit_off.of_le (by omega)
    have hfit_pos1 : Fits w (pos + 1) := hfit_off.of_le (by omega)
    have hmem_pos : s.mem (pos + wordOffset) = (eα word[pos]).val := by
      rw [hFr _ (Or.inl (by omega)), hWord pos hlt, encodeWord_getD eα word hlt]
    let s₁ := s.set sTmp1 wordOffset
    let s₂ := s₁.set sTmp1 (pos + wordOffset)
    let s₃ := s₂.set sTmp1 (eα word[pos]).val
    have hs_1 : ExecWithin (B := .standard) w ram[sTmp1 ← #wordOffset] s s₁ 1 :=
      ExecWithin.const hfit_wOff
    have hs_2 : ExecWithin (B := .standard) w ram[sTmp1 ← sPos + sTmp1] s₁ s₂ 1 := by
      have h1P : s₁.regs sPos = pos := by wram_simp [s₁]; rfl
      have h1T : s₁.regs sTmp1 = wordOffset := by wram_simp [s₁]
      simpa [s₂, BinOp.eval, h1P, h1T] using
        ExecWithin.bin (w := w) (f := .add) (d := sTmp1) (i := sPos) (j := sTmp1) (x := s₁)
          (by simpa [BinOp.eval, h1P, h1T] using hfit_addr)
    have hs_3 : ExecWithin (B := .standard) w ram[sTmp1 ← *sTmp1] s₂ s₃ 1 := by
      have h2A : s₂.regs sTmp1 = pos + wordOffset := by wram_simp [s₂]
      have h2M : s₂.mem (pos + wordOffset) = (eα word[pos]).val := by
        wram_simp [s₂, s₁, hmem_pos]
      simpa [s₃, h2A, h2M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₂) (d := sTmp1) (a := sTmp1)
    set c₀ : Fin k := eα word[pos]
    have hPow_s : Pow2Rep s.mem powBase h :=
      hPow.of_eqOn fun d hd => hFr _ (Or.inl (by omega))
    obtain ⟨s₄, hs₄_exec, hs₄_pres, hs₄_trees, hs₄_fr⟩ :=
      execWithin_dispatchAux_hit (w := w) (m := k) (j := c₀.val) (T := 15 * h + k + 10)
        (rIdx := sTmp1) (rCmp := sTmp2) (by decide) c₀.isLt hfit_k
        (branches := fun c => ram[⟪setTreeBaseCode c⟫; ⟪insertLeafCode.rename segEmb⟫])
        (fallback := ram[sZero ← #0])
        (x := s₃) (by wram_simp [s₃]; rfl)
        (P := fun u =>
          (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
            r = sPowBase ∨ r = sPos ∨ 18 ≤ r.val → u.regs r = s.regs r) ∧
          AllTreesRep u.mem treeBase h word (fun i => decide (i < pos + 1)) eα ∧
          (∀ a, a < treeBase + 1 ∨ treeBase + k * (2 * 2 ^ h) ≤ a → u.mem a = x.mem a))
        (by
          intro s₃' hregs hmem
          have hTreeBase_fit : Fits w (treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h) := by
            apply hfit_mem.of_le
            have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
              Nat.mul_le_mul_right _ c₀.isLt
            rw [Nat.add_mul, one_mul] at h1'; omega
          have hsetB := execWithin_setTreeBase (w := w) (c := c₀.val)
            (treeBase := treeBase) (stride := 2 * 2 ^ h) (x := s₃')
            (hTreeBase_fit.of_le (by omega))
            ((hregs sTreeBase (by decide)).trans (by wram_simp [s₃, s₂, s₁, hTB]))
            ((hregs sTreeStride (by decide)).trans (by wram_simp [s₃, s₂, s₁, hTS]))
          let s₃'' := s₃'.set sBase (treeBase + c₀.val * (2 * 2 ^ h))
          have hs3''_mem : s₃''.mem = s.mem := by
            simpa [s₃'', s₃, s₂, s₁] using hmem
          have hact_f : letterAct word (fun i => decide (i < pos)) eα c₀ pos = false := by
            rw [Bool.eq_false_iff]
            intro ht
            have := (letterAct_eq_true_iff word _ eα c₀ pos).mp ht
            simp at this
          obtain ⟨u, hu_exec, hu_pres, hu_seg, hu_fr⟩ :=
            execWithin_insertLeaf_emb (x := s₃'') hw (by omega) hact_f
              (by omega) hTreeBase_fit
              (by rw [show s₃''.regs sZero = s₃'.regs sZero from by wram_simp [s₃''],
                hregs sZero (by decide)]; wram_simp [s₃, s₂, s₁, h0])
              (by rw [show s₃''.regs sOne = s₃'.regs sOne from by wram_simp [s₃''],
                hregs sOne (by decide)]; wram_simp [s₃, s₂, s₁, h1])
              (by rw [show s₃''.regs sH = s₃'.regs sH from by wram_simp [s₃''],
                hregs sH (by decide)]; wram_simp [s₃, s₂, s₁, hH])
              (by rw [show s₃''.regs sM = s₃'.regs sM from by wram_simp [s₃''],
                hregs sM (by decide)]; wram_simp [s₃, s₂, s₁, hM'])
              (by rw [show s₃''.regs sPowBase = s₃'.regs sPowBase from by wram_simp [s₃''],
                hregs sPowBase (by decide)]; wram_simp [s₃, s₂, s₁, hPB])
              (by wram_simp [s₃''])
              (by rw [show s₃''.regs sPos = s₃'.regs sPos from by wram_simp [s₃''],
                hregs sPos (by decide)]; wram_simp [s₃, s₂, s₁]; rfl)
              (hs3''_mem ▸ hPow_s) (hs3''_mem ▸ hTrees c₀)
          refine ⟨u, ?_, ?_, ?_, ?_⟩
          · refine (hsetB.seq hu_exec).mono ?_; have := c₀.isLt; omega
          · intro r hr
            have hpres' : u.regs r = s₃''.regs r := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
              · exact hu_pres sZero (by simp)
              · exact hu_pres sOne (by simp)
              · exact hu_pres sN (by simp)
              · exact hu_pres sH (by simp)
              · exact hu_pres sM (by simp)
              · exact hu_pres sPowBase (by simp)
              · exact hu_pres sPos (by simp)
              · exact hu_pres r (by omega)
            rw [hpres']
            have hne_base : r ≠ sBase := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
                first | decide | (intro heq; subst heq; simp [sBase] at hge)
            have hne_cmp : r ≠ sTmp2 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
                first | decide | (intro heq; subst heq; simp [sTmp2] at hge)
            have hne_t1 : r ≠ sTmp1 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
                first | decide | (intro heq; subst heq; simp [sTmp1] at hge)
            simp only [s₃'', Data.set_regs, Function.update_of_ne hne_base]
            rw [hregs r hne_cmp]
            simp only [s₃, s₂, s₁, Data.set_regs, Function.update_of_ne hne_t1]
          · have hupd_mask : (fun i => decide (i < pos + 1)) =
                Function.update (fun i => decide (i < pos)) pos true := by
              funext i
              by_cases hi : i = pos
              · subst hi; simp
              · rw [Function.update_of_ne hi]
                by_cases hlt' : i < pos
                · simp [hlt', show i < pos + 1 by omega]
                · simp [hlt', show ¬(i < pos + 1) by omega]
            have hw_pos : word[pos]? = some (eα.symm c₀) := by
              rw [List.getElem?_eq_getElem hlt, Equiv.symm_apply_apply]
            intro c
            rw [hupd_mask]
            by_cases hc : c = c₀
            · subst hc
              rw [letterAct_update_same word _ eα hw_pos true]
              exact hu_seg
            · rw [letterAct_update_ne word _ eα hw_pos hc true]
              refine (hTrees c).of_eqOn fun v hv1 hv2 => ?_
              have hdis : treeBase + c.val * (2 * 2 ^ h) + v <
                    treeBase + c₀.val * (2 * 2 ^ h) + 1 ∨
                  treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h ≤
                    treeBase + c.val * (2 * 2 ^ h) + v := by
                rcases Nat.lt_or_gt_of_ne (fun h => hc (Fin.ext h)) with hltc | hgtc
                · left
                  have h1' : (c.val + 1) * (2 * 2 ^ h) ≤ c₀.val * (2 * 2 ^ h) :=
                    Nat.mul_le_mul_right _ hltc
                  rw [Nat.add_mul, one_mul] at h1'; omega
                · right
                  have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ c.val * (2 * 2 ^ h) :=
                    Nat.mul_le_mul_right _ hgtc
                  rw [Nat.add_mul, one_mul] at h1'; omega
              exact (hu_fr _ hdis).trans (by rw [hs3''_mem])
          · intro a ha
            have hdis : a < treeBase + c₀.val * (2 * 2 ^ h) + 1 ∨
                treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h ≤ a := by
              have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
                Nat.mul_le_mul_right _ c₀.isLt
              rw [Nat.add_mul, one_mul] at h1'
              rcases ha with hlo | hhi
              · left; omega
              · right; omega
            exact (hu_fr a hdis).trans (by rw [hs3''_mem]; exact hFr a ha))
    let s₅ := s₄.set sPos (pos + 1)
    have hs_inc : ExecWithin (B := .standard) w ram[sPos ← sPos + sOne] s₄ s₅ 1 := by
      have h4P : s₄.regs sPos = pos := hs₄_pres sPos (by simp)
      have h4One : s₄.regs sOne = 1 := (hs₄_pres sOne (by simp)).trans h1
      simpa [s₅, BinOp.eval, h4P, h4One] using
        ExecWithin.bin (w := w) (f := .add) (d := sPos) (i := sPos) (j := sOne) (x := s₄)
          (by simpa [BinOp.eval, h4P, h4One] using hfit_pos1)
    have hbody_exec : ExecWithin w body s s₅ (15 * h + 5 * k + 16) := by
      refine (hs_1.seq (hs_2.seq (hs_3.seq (hs₄_exec.seq hs_inc)))).mono ?_
      omega
    refine ⟨s₅, hbody_exec, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · wram_simp [s₅]; exact (hs₄_pres sZero (by simp)).trans h0
    · wram_simp [s₅]; exact (hs₄_pres sOne (by simp)).trans h1
    · wram_simp [s₅]; exact (hs₄_pres sN (by simp)).trans hN
    · wram_simp [s₅]; exact (hs₄_pres sH (by simp)).trans hH
    · wram_simp [s₅]; exact (hs₄_pres sM (by simp)).trans hM'
    · wram_simp [s₅]; exact (hs₄_pres sPowBase (by simp)).trans hPB
    · intro r hr
      have hne : r ≠ sPos := fun heq => by subst heq; simp [sPos] at hr
      simp only [s₅, Data.set_regs, Function.update_of_ne hne]
      exact (hs₄_pres r (by omega)).trans (hHigh r hr)
    · wram_simp [s₅]; omega
    · simpa [s₅] using hs₄_trees
    · simpa [s₅] using hs₄_fr
    · wram_simp [s₅]; omega)
    hx₁_I
  obtain ⟨y, hy_exec, ⟨h0, h1, hN, hH, hM', hPB, hHigh, hPle, hTrees, hFr⟩, hstop⟩ := hloop
  have hPeq : y.regs sPos = word.length := by
    simp only [Cond.holds_lt, hN, not_lt] at hstop; omega
  have hx₁P : x₁.regs sPos = 0 := by wram_simp [x₁]
  refine ⟨y, (hinit.seq hy_exec).mono (by rw [hx₁P, Nat.sub_zero]; nlinarith), ?_, ?_, ?_, hFr⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · exact h0.trans hrZero.symm
    · exact h1.trans hrOne.symm
    · exact hN.trans hrN.symm
    · exact hH.trans hrH.symm
    · exact hM'.trans hrM.symm
    · exact hPB.trans hrPB.symm
    · exact hHigh r hge
  · exact hPow.of_eqOn fun d hd => hFr _ (Or.inl (by omega))
  · simpa [hPeq] using hTrees

/-! ## Helper 5: Querying Non-Translucent Letters (`queryNonTransAux`) -/

/-- Unrolled additive code computing `minNextGe` across letters `0 .. m - 1`. -/
def queryNonTransAux (k : ℕ) (isNonTrans : Fin k → Bool) : ℕ → Code .standard 28
  | 0 => ram[sBestPos ← sM; sBestLet ← #k]
  | j + 1 =>
    let prev := queryNonTransAux k isNonTrans j
    if hj : j < k then
      if isNonTrans ⟨j, hj⟩ then
        ram[
          ⟪prev⟫;
          ⟪setTreeBaseCode j⟫;
          sPos ← sHead;
          ⟪nextGeCode.rename segEmb⟫;
          if sAns < sBestPos then [
            sBestPos ← sAns;
            sBestLet ← #j
          ] else [
            sZero ← #0
          ]
        ]
      else prev
    else prev

/-- `queryNonTransAux` is additive. -/
theorem codeIsAdditive_queryNonTransAux (k : ℕ) (isNonTrans : Fin k → Bool) (m : ℕ) :
    codeIsAdditive (queryNonTransAux k isNonTrans m) := by
  induction m with
  | zero => exact ⟨trivial, trivial⟩
  | succ j ih =>
    unfold queryNonTransAux
    dsimp only
    split_ifs
    · exact ⟨ih, codeIsAdditive_setTreeBase j, trivial,
        codeIsAdditive_rename nextGeCode_isAdditive _, ⟨trivial, trivial⟩, trivial⟩
    · exact ih
    · exact ih

/-- Correctness and `O_k(h + 1)` time bound for `queryNonTransAux`. -/
theorem execWithin_queryNonTransAux {α : Type*} {w k powBase treeBase h head m : ℕ}
    (word : List α) (alive : ℕ → Bool) (eα : α ≃ Fin k)
    (isNonTrans : Fin k → Bool) {x : Data 28}
    (hw : 1 ≤ w) (hm : m ≤ k)
    (hdisj : powBase + h ≤ treeBase)
    (hfit_k : Fits w k)
    (hfit_mem : Fits w (treeBase + k * (2 * 2 ^ h)))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase)
    (hrHead : x.regs sHead = head)
    (hrTB : x.regs sTreeBase = treeBase) (hrTS : x.regs sTreeStride = 2 * 2 ^ h)
    (hPow : Pow2Rep x.mem powBase h)
    (hTrees : AllTreesRep x.mem treeBase h word alive eα) :
    ∃ y, ExecWithin w (queryNonTransAux k isNonTrans m) x y (m * (28 * h + k + 30) + 2) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ r = sState ∨ r = sHead ∨ r = sTreeBase ∨ r = sTreeStride ∨
        r = sDone ∨ r = sResult ∨ r = sCertPtr ∨ r = sCertEnd → y.regs r = x.regs r) ∧
      y.regs sBestPos = (minNextGe (letterAct word alive eα) (2 ^ h) head isNonTrans m).1 ∧
      y.regs sBestLet = (minNextGe (letterAct word alive eα) (2 ^ h) head isNonTrans m).2 := by
  have hfit0 : Fits w 0 := fits_zero w
  induction m with
  | zero =>
    let y := (x.set sBestPos (2 ^ h)).set sBestLet k
    have h1 : ExecWithin (B := .standard) w ram[sBestPos ← sM] x (x.set sBestPos (2 ^ h)) 1 := by
      simpa [hrM] using
        ExecWithin.copy (B := .standard) (w := w) (x := x) (d := sBestPos) (s := sM)
    have h2 : ExecWithin (B := .standard) w ram[sBestLet ← #k] (x.set sBestPos (2 ^ h)) y 1 :=
      ExecWithin.const hfit_k
    refine ⟨y, (h1.seq h2).mono (by omega), by wram_simp [y], ?_,
      by rw [minNextGe_zero]; wram_simp [y], by rw [minNextGe_zero]; wram_simp [y]⟩
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> wram_simp [y]
  | succ j ih =>
    have hj : j < k := by omega
    obtain ⟨y₁, hy₁_exec, hy₁_mem, hy₁_pres, hy₁_bp, hy₁_bl⟩ := ih (by omega)
    rw [minNextGe_succ_of_lt _ _ _ _ hj]
    unfold queryNonTransAux
    dsimp only
    simp only [dite_eq_left hj]
    cases hnt : isNonTrans ⟨j, hj⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨y₁, hy₁_exec.mono (by nlinarith), hy₁_mem, hy₁_pres, hy₁_bp, hy₁_bl⟩
    | true =>
      simp only [↓reduceIte]
      have hTree_fit : Fits w (treeBase + j * (2 * 2 ^ h) + 2 * 2 ^ h) := by
        apply hfit_mem.of_le
        have h1' : (j + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at h1'; omega
      let y₂ := y₁.set sBase (treeBase + j * (2 * 2 ^ h))
      have hsetB : ExecWithin w (setTreeBaseCode j) y₁ y₂ (j + 1) :=
        execWithin_setTreeBase (hTree_fit.of_le (by omega))
          ((hy₁_pres sTreeBase (by simp)).trans hrTB)
          ((hy₁_pres sTreeStride (by simp)).trans hrTS)
      let y₃ := y₂.set sPos head
      have hsetP : ExecWithin (B := .standard) w ram[sPos ← sHead] y₂ y₃ 1 := by
        have h2Head : y₂.regs sHead = head := by
          wram_simp [y₂]; exact (hy₁_pres sHead (by simp)).trans hrHead
        simpa [y₃, h2Head] using
          ExecWithin.copy (B := .standard) (w := w) (x := y₂) (d := sPos) (s := sHead)
      have hy₃_mem : y₃.mem = x.mem := by simpa [y₃, y₂] using hy₁_mem
      obtain ⟨y₄, hy₄_exec, hy₄_mem, hy₄_pres, hy₄_ans⟩ :=
        execWithin_nextGe_emb (x := y₃) (pos := head) hw (by omega) hTree_fit
          (by wram_simp [y₃, y₂]; exact (hy₁_pres sZero (by simp)).trans hrZero)
          (by wram_simp [y₃, y₂]; exact (hy₁_pres sOne (by simp)).trans hrOne)
          (by wram_simp [y₃, y₂]; exact (hy₁_pres sH (by simp)).trans hrH)
          (by wram_simp [y₃, y₂]; exact (hy₁_pres sM (by simp)).trans hrM)
          (by wram_simp [y₃, y₂]; exact (hy₁_pres sPowBase (by simp)).trans hrPB)
          (by wram_simp [y₃, y₂])
          (by wram_simp [y₃])
          (hy₃_mem ▸ hPow) (hy₃_mem ▸ hTrees ⟨j, hj⟩)
      have hy₄_bp : y₄.regs sBestPos =
          (minNextGe (letterAct word alive eα) (2 ^ h) head isNonTrans j).1 := by
        rw [hy₄_pres sBestPos (by decide)]; wram_simp [y₃, y₂, hy₁_bp]
      have hy₄_bl : y₄.regs sBestLet =
          (minNextGe (letterAct word alive eα) (2 ^ h) head isNonTrans j).2 := by
        rw [hy₄_pres sBestLet (by decide)]; wram_simp [y₃, y₂, hy₁_bl]
      have hy₄_pres_x : ∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
          r = sPowBase ∨ r = sState ∨ r = sHead ∨ r = sTreeBase ∨ r = sTreeStride ∨
          r = sDone ∨ r = sResult ∨ r = sCertPtr ∨ r = sCertEnd → y₄.regs r = x.regs r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl
        · rw [hy₄_pres sZero (by simp)]; wram_simp [y₃, y₂, hy₁_pres sZero (by simp)]
        · rw [hy₄_pres sOne (by simp)]; wram_simp [y₃, y₂, hy₁_pres sOne (by simp)]
        · rw [hy₄_pres sN (by simp)]; wram_simp [y₃, y₂, hy₁_pres sN (by simp)]
        · rw [hy₄_pres sH (by simp)]; wram_simp [y₃, y₂, hy₁_pres sH (by simp)]
        · rw [hy₄_pres sM (by simp)]; wram_simp [y₃, y₂, hy₁_pres sM (by simp)]
        · rw [hy₄_pres sPowBase (by simp)]; wram_simp [y₃, y₂, hy₁_pres sPowBase (by simp)]
        · rw [hy₄_pres sState (by decide)]; wram_simp [y₃, y₂, hy₁_pres sState (by simp)]
        · rw [hy₄_pres sHead (by decide)]; wram_simp [y₃, y₂, hy₁_pres sHead (by simp)]
        · rw [hy₄_pres sTreeBase (by decide)]; wram_simp [y₃, y₂, hy₁_pres sTreeBase (by simp)]
        · rw [hy₄_pres sTreeStride (by decide)]; wram_simp [y₃, y₂, hy₁_pres sTreeStride (by simp)]
        · rw [hy₄_pres sDone (by decide)]; wram_simp [y₃, y₂, hy₁_pres sDone (by simp)]
        · rw [hy₄_pres sResult (by decide)]; wram_simp [y₃, y₂, hy₁_pres sResult (by simp)]
        · rw [hy₄_pres sCertPtr (by decide)]; wram_simp [y₃, y₂, hy₁_pres sCertPtr (by simp)]
        · rw [hy₄_pres sCertEnd (by decide)]; wram_simp [y₃, y₂, hy₁_pres sCertEnd (by simp)]
      set cand := nextGeSpec (letterAct word alive eα ⟨j, hj⟩) (2 ^ h) head
      by_cases hlt : cand < (minNextGe (letterAct word alive eα) (2 ^ h) head isNonTrans j).1
      · simp only [hlt, ↓reduceIte]
        let y := (y₄.set sBestPos cand).set sBestLet j
        have hbr : ExecWithin (B := .standard) w
            ram[if sAns < sBestPos then [sBestPos ← sAns; sBestLet ← #j] else [sZero ← #0]]
            y₄ y 4 := by
          refine (ExecWithin.branch_pos (by simp [Cond.holds_lt, hy₄_ans, hy₄_bp, hlt])
            (T := 1 + 1) ?_).mono (by omega)
          refine ExecWithin.seq (y := y₄.set sBestPos cand) ?_ ?_
          · simpa [hy₄_ans] using
              ExecWithin.copy (B := .standard) (w := w) (x := y₄) (d := sBestPos) (s := sAns)
          · exact ExecWithin.const (hfit_k.of_le (by omega))
        refine ⟨y, ?_, by simpa [y] using hy₄_mem.trans hy₃_mem, ?_,
          by wram_simp [y], by wram_simp [y]⟩
        · refine (hy₁_exec.seq (hsetB.seq (hsetP.seq (hy₄_exec.seq hbr)))).mono ?_
          nlinarith
        · intro r hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> (wram_simp [y]; exact hy₄_pres_x _ (by simp))
      · simp only [hlt, ↓reduceIte]
        let y := y₄.set sZero 0
        have hbr : ExecWithin (B := .standard) w
            ram[if sAns < sBestPos then [sBestPos ← sAns; sBestLet ← #j] else [sZero ← #0]]
            y₄ y 4 :=
          (ExecWithin.branch_neg (by simp [Cond.holds_lt, hy₄_ans, hy₄_bp, hlt])
            (ExecWithin.const hfit0)).mono (by omega)
        refine ⟨y, ?_, by simpa [y] using hy₄_mem.trans hy₃_mem, ?_,
          by wram_simp [y, hy₄_bp], by wram_simp [y, hy₄_bl]⟩
        · refine (hy₁_exec.seq (hsetB.seq (hsetP.seq (hy₄_exec.seq hbr)))).mono ?_
          nlinarith
        · intro r hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl
          · wram_simp [y, hrZero]
          all_goals (wram_simp [y]; exact hy₄_pres_x _ (by simp))

/-! ## Helper 6: Deleting Position `sBestPos` from Tree `sBestLet` (`deleteAtBestCode`) -/

/-- Delete active index `sBestPos` from the segment tree of letter `sBestLet`. -/
def deleteAtBestCode (k : ℕ) : Code .standard 28 := ram[
  sPos ← sBestPos;
  ⟪dispatchAux sBestLet sTmp2
    (fun c => ram[⟪setTreeBaseCode c⟫; ⟪deleteLeafCode.rename segEmb⟫])
    ram[sZero ← #0] k⟫
]

/-- `deleteAtBestCode` is additive. -/
theorem codeIsAdditive_deleteAtBest (k : ℕ) : codeIsAdditive (deleteAtBestCode k) :=
  ⟨trivial, codeIsAdditive_dispatchAux _ _ _ _ k
    (fun c _ => ⟨codeIsAdditive_setTreeBase c, codeIsAdditive_rename deleteLeafCode_isAdditive _⟩)
    trivial⟩

/-- Correctness and `O_k(h + 1)` time bound for `deleteAtBestCode`. -/
theorem execWithin_deleteAtBest {α : Type*} {w k powBase treeBase h pos : ℕ} {c₀ : Fin k}
    (word : List α) (alive : ℕ → Bool) (eα : α ≃ Fin k) {x : Data 28}
    (hw : 1 ≤ w)
    (hpos : pos < 2 ^ h)
    (halive : alive pos = true)
    (hw_pos : word[pos]? = some (eα.symm c₀))
    (hdisj : powBase + h ≤ treeBase)
    (hfit_k : Fits w k)
    (hfit_mem : Fits w (treeBase + k * (2 * 2 ^ h)))
    (hrZero : x.regs sZero = 0) (hrOne : x.regs sOne = 1)
    (hrH : x.regs sH = h) (hrM : x.regs sM = 2 ^ h)
    (hrPB : x.regs sPowBase = powBase)
    (hrBP : x.regs sBestPos = pos) (hrBL : x.regs sBestLet = c₀.val)
    (hrTB : x.regs sTreeBase = treeBase) (hrTS : x.regs sTreeStride = 2 * 2 ^ h)
    (hPow : Pow2Rep x.mem powBase h)
    (hTrees : AllTreesRep x.mem treeBase h word alive eα) :
    ∃ y, ExecWithin w (deleteAtBestCode k) x y (15 * h + 5 * k + 12) ∧
      (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
        r = sPowBase ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      Pow2Rep y.mem powBase h ∧
      AllTreesRep y.mem treeBase h word (Function.update alive pos false) eα ∧
      (∀ a, a < treeBase + 1 ∨ treeBase + k * (2 * 2 ^ h) ≤ a → y.mem a = x.mem a) := by
  let x₁ := x.set sPos pos
  have hcopyP : ExecWithin (B := .standard) w ram[sPos ← sBestPos] x x₁ 1 := by
    simpa [x₁, hrBP] using
      ExecWithin.copy (B := .standard) (w := w) (x := x) (d := sPos) (s := sBestPos)
  obtain ⟨y, hy_exec, hy_pres, hy_trees, hy_fr⟩ :=
    execWithin_dispatchAux_hit (w := w) (m := k) (j := c₀.val) (T := 15 * h + k + 10)
      (rIdx := sBestLet) (rCmp := sTmp2) (by decide) c₀.isLt hfit_k
      (branches := fun c => ram[⟪setTreeBaseCode c⟫; ⟪deleteLeafCode.rename segEmb⟫])
      (fallback := ram[sZero ← #0])
      (x := x₁) (by wram_simp [x₁, hrBL])
      (P := fun u =>
        (∀ r : Fin 28, r = sZero ∨ r = sOne ∨ r = sN ∨ r = sH ∨ r = sM ∨
          r = sPowBase ∨ 18 ≤ r.val → u.regs r = x.regs r) ∧
        AllTreesRep u.mem treeBase h word (Function.update alive pos false) eα ∧
        (∀ a, a < treeBase + 1 ∨ treeBase + k * (2 * 2 ^ h) ≤ a → u.mem a = x.mem a))
      (by
        intro x₁' hregs hmem
        have hTree_fit : Fits w (treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h) := by
          apply hfit_mem.of_le
          have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
            Nat.mul_le_mul_right _ c₀.isLt
          rw [Nat.add_mul, one_mul] at h1'; omega
        have hsetB := execWithin_setTreeBase (w := w) (c := c₀.val)
          (treeBase := treeBase) (stride := 2 * 2 ^ h) (x := x₁')
          (hTree_fit.of_le (by omega))
          ((hregs sTreeBase (by decide)).trans (by wram_simp [x₁, hrTB]))
          ((hregs sTreeStride (by decide)).trans (by wram_simp [x₁, hrTS]))
        let x₂ := x₁'.set sBase (treeBase + c₀.val * (2 * 2 ^ h))
        have hx₂_mem : x₂.mem = x.mem := by simpa [x₂, x₁] using hmem
        have hact_t : letterAct word alive eα c₀ pos = true := by
          rw [letterAct_eq_true_iff]; exact ⟨halive, hw_pos⟩
        obtain ⟨u, hu_exec, hu_pres, hu_seg, hu_fr⟩ :=
          execWithin_deleteLeaf_emb (x := x₂) hw hpos hact_t (by omega) hTree_fit
            (by rw [show x₂.regs sZero = x₁'.regs sZero from by wram_simp [x₂],
              hregs sZero (by decide)]; wram_simp [x₁, hrZero])
            (by rw [show x₂.regs sOne = x₁'.regs sOne from by wram_simp [x₂],
              hregs sOne (by decide)]; wram_simp [x₁, hrOne])
            (by rw [show x₂.regs sH = x₁'.regs sH from by wram_simp [x₂],
              hregs sH (by decide)]; wram_simp [x₁, hrH])
            (by rw [show x₂.regs sM = x₁'.regs sM from by wram_simp [x₂],
              hregs sM (by decide)]; wram_simp [x₁, hrM])
            (by rw [show x₂.regs sPowBase = x₁'.regs sPowBase from by wram_simp [x₂],
              hregs sPowBase (by decide)]; wram_simp [x₁, hrPB])
            (by wram_simp [x₂])
            (by rw [show x₂.regs sPos = x₁'.regs sPos from by wram_simp [x₂],
              hregs sPos (by decide)]; wram_simp [x₁])
            (hx₂_mem ▸ hPow) (hx₂_mem ▸ hTrees c₀)
        refine ⟨u, ?_, ?_, ?_, ?_⟩
        · refine (hsetB.seq hu_exec).mono ?_; have := c₀.isLt; omega
        · intro r hr
          have hpres' : u.regs r = x₂.regs r := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hge
            · exact hu_pres sZero (by simp)
            · exact hu_pres sOne (by simp)
            · exact hu_pres sN (by simp)
            · exact hu_pres sH (by simp)
            · exact hu_pres sM (by simp)
            · exact hu_pres sPowBase (by simp)
            · exact hu_pres r (by omega)
          rw [hpres']
          have hne_base : r ≠ sBase := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
              first | decide | (intro heq; subst heq; simp [sBase] at hge)
          have hne_cmp : r ≠ sTmp2 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
              first | decide | (intro heq; subst heq; simp [sTmp2] at hge)
          have hne_pos : r ≠ sPos := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
              first | decide | (intro heq; subst heq; simp [sPos] at hge)
          simp only [x₂, Data.set_regs, Function.update_of_ne hne_base]
          rw [hregs r hne_cmp]
          simp only [x₁, Data.set_regs, Function.update_of_ne hne_pos]
        · intro c
          by_cases hc : c = c₀
          · subst hc
            rw [letterAct_update_same word alive eα hw_pos false]
            exact hu_seg
          · rw [letterAct_update_ne word alive eα hw_pos hc false]
            refine (hTrees c).of_eqOn fun v hv1 hv2 => ?_
            have hdis : treeBase + c.val * (2 * 2 ^ h) + v <
                  treeBase + c₀.val * (2 * 2 ^ h) + 1 ∨
                treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h ≤
                  treeBase + c.val * (2 * 2 ^ h) + v := by
              rcases Nat.lt_or_gt_of_ne (fun h => hc (Fin.ext h)) with hltc | hgtc
              · left
                have h1' : (c.val + 1) * (2 * 2 ^ h) ≤ c₀.val * (2 * 2 ^ h) :=
                  Nat.mul_le_mul_right _ hltc
                rw [Nat.add_mul, one_mul] at h1'; omega
              · right
                have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ c.val * (2 * 2 ^ h) :=
                  Nat.mul_le_mul_right _ hgtc
                rw [Nat.add_mul, one_mul] at h1'; omega
            exact (hu_fr _ hdis).trans (by rw [hx₂_mem])
        · intro a ha
          have hdis : a < treeBase + c₀.val * (2 * 2 ^ h) + 1 ∨
              treeBase + c₀.val * (2 * 2 ^ h) + 2 * 2 ^ h ≤ a := by
            have h1' : (c₀.val + 1) * (2 * 2 ^ h) ≤ k * (2 * 2 ^ h) :=
              Nat.mul_le_mul_right _ c₀.isLt
            rw [Nat.add_mul, one_mul] at h1'
            rcases ha with hlo | hhi
            · left; omega
            · right; omega
          exact (hu_fr a hdis).trans (by rw [hx₂_mem]))
  refine ⟨y, ?_, hy_pres, ?_, hy_trees, hy_fr⟩
  · refine (hcopyP.seq hy_exec).mono ?_; omega
  exact hPow.of_eqOn fun d hd => hy_fr _ (Or.inl (by omega))

end Papers.arxiv_2208_14729
