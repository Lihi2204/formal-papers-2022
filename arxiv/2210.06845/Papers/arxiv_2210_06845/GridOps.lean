/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.GridScan

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid Encodings, Streaming Transducers, and Macro Combinators (`arXiv:2210.06845`, Section 3)

Mixed-radix `B ^ m` boolean grid tables (`encodeGrid`), streaming axis-rotation and block
functional transducers (`pickModT`, `blockPredT`), and macro combinators (`pushScalarTrueCmds`,
`onCoordCmds`, `onSecondCoordCmds`, `andTop2Cmds`, `orTop2Cmds`, `sumOverFinBCmds`).
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set
open Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

/-! ### 3. Fixed-$B^m$ Grid Virtual Machine and Macro Combinators (`2 ≤ B`) -/

section GridVM

/-- Encode an `m`-dimensional table `f : (Fin m → Fin B) → Bool` into a flat bitstring of length
`B ^ m` in big-endian mixed-radix order (coordinate `0` outermost, coordinate `m - 1` innermost). -/
@[expose]
def encodeGrid (B : ℕ) : ∀ (m : ℕ), ((Fin m → Fin B) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | m + 1, f =>
      (List.finRange B).flatMap fun c ↦ encodeGrid B m (fun tail ↦ f (Fin.cons c tail))

theorem length_encodeGrid (B : ℕ) :
    ∀ (m : ℕ) (f : (Fin m → Fin B) → Bool), (encodeGrid B m f).length = B ^ m
  | 0, _ => by simp [encodeGrid]
  | m + 1, f => by
      simp only [encodeGrid, List.length_flatMap, length_encodeGrid B m, List.map_const',
        List.length_finRange, List.sum_replicate, smul_eq_mul, pow_succ']

theorem headD_encodeGrid {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) (f : (Fin m → Fin B) → Bool),
      (encodeGrid B m f).headD false = f (fun _ ↦ ⟨0, hB⟩)
  | 0, f => by
      simp only [encodeGrid, List.headD_cons]
      exact congrArg f (funext fun i ↦ Fin.elim0 i)
  | m + 1, f => by
      have hfr : List.finRange B = ⟨0, hB⟩ :: (List.finRange B).tail := by
        cases B with
        | zero => omega
        | succ B' => rw [List.finRange_succ]; rfl
      conv_lhs => rw [encodeGrid, hfr, List.flatMap_cons]
      have hne : encodeGrid B m (fun tail ↦ f (Fin.cons ⟨0, hB⟩ tail)) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [length_encodeGrid] at this
        exact (Nat.pow_pos hB).ne' this
      rcases he : encodeGrid B m (fun tail ↦ f (Fin.cons ⟨0, hB⟩ tail)) with _ | ⟨hd, tl⟩
      · exact (hne he).elim
      · have ih := headD_encodeGrid hB m (fun tail ↦ f (Fin.cons ⟨0, hB⟩ tail))
        rw [he, List.headD_cons] at ih
        simp only [List.cons_append, List.headD_cons, ih]
        exact congrArg f (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

/-- Concatenate `r` copies of `w`. -/
@[expose]
def repBits : ℕ → List Bool → List Bool
  | 0, _ => []
  | r + 1, w => w ++ repBits r w

theorem length_repBits : ∀ (r : ℕ) (w : List Bool), (repBits r w).length = r * w.length
  | 0, _ => by simp [repBits]
  | r + 1, w => by simp [repBits, length_repBits r w, Nat.add_one_mul]; omega

/-- Concatenate `r` all-`false` copies of `w.length`. -/
@[expose]
def repFalseBits : ℕ → List Bool → List Bool
  | 0, _ => []
  | r + 1, w => w.map (fun _ ↦ false) ++ repFalseBits r w

private theorem encodeGrid_const_false (B : ℕ) :
    ∀ (m : ℕ), encodeGrid B m (fun _ ↦ false) = List.replicate (B ^ m) false
  | 0 => rfl
  | m + 1 => by
      rw [encodeGrid, pow_succ']
      simp only [encodeGrid_const_false B m]
      have hflat : ∀ (l : List (Fin B)),
          (l.flatMap fun _ ↦ List.replicate (B ^ m) false) =
            List.replicate (l.length * B ^ m) false := by
        intro l
        induction l with
        | nil => simp
        | cons _ tl ih =>
            simp only [List.flatMap_cons, ih, List.length_cons, Nat.add_one_mul,
              Nat.add_comm _ (B ^ m), List.replicate_add]
      rw [hflat, List.length_finRange]

/-- Pad a new coordinate `0` (MSB) restricted to `x 0 = 0`: `w ++ repFalseBits (B - 1) w`. -/
@[expose]
def padZeroMSBBits (B : ℕ) (w : List Bool) : List Bool :=
  w ++ repFalseBits (B - 1) w

private theorem repFalseBits_eq_replicate :
    ∀ (r : ℕ) (w : List Bool), repFalseBits r w = List.replicate (r * w.length) false
  | 0, _ => by simp [repFalseBits]
  | r + 1, w => by
      simp only [repFalseBits, List.map_const', repFalseBits_eq_replicate r w, Nat.add_one_mul,
        Nat.add_comm _ w.length, List.replicate_add]

theorem length_padZeroMSBBits {B : ℕ} (hB : 0 < B) (w : List Bool) :
    (padZeroMSBBits B w).length = B * w.length := by
  simp only [padZeroMSBBits, repFalseBits_eq_replicate, List.length_append, List.length_replicate]
  have : w.length + (B - 1) * w.length = (1 + (B - 1)) * w.length := by ring
  rw [this, show 1 + (B - 1) = B by omega]

theorem padZeroMSBBits_encodeGrid {B : ℕ} (hB : 0 < B) (m : ℕ)
    (f : (Fin m → Fin B) → Bool) :
    padZeroMSBBits B (encodeGrid B m f) =
      encodeGrid B (m + 1) (fun x ↦ decide ((x 0).1 = 0) && f (Fin.tail x)) := by
  cases B with
  | zero => omega
  | succ B' =>
      conv_rhs => rw [encodeGrid, List.finRange_succ, List.flatMap_cons]
      have hhead : (fun tail : Fin m → Fin (B' + 1) ↦
          decide (((Fin.cons (α := fun _ ↦ Fin (B' + 1)) (0 : Fin (B' + 1)) tail) 0).1 = 0) &&
            f (Fin.tail (Fin.cons (α := fun _ ↦ Fin (B' + 1)) (0 : Fin (B' + 1)) tail))) = f := by
        funext tail; simp
      rw [hhead]
      unfold padZeroMSBBits
      rw [repFalseBits_eq_replicate, length_encodeGrid, Nat.add_sub_cancel]
      congr 1
      rw [List.flatMap_map]
      have hconst : ∀ i : Fin B',
          (encodeGrid (B' + 1) m fun tail ↦
            decide (((Fin.cons (α := fun _ ↦ Fin (B' + 1)) i.succ tail) 0).1 = 0) &&
              f (Fin.tail (Fin.cons (α := fun _ ↦ Fin (B' + 1)) i.succ tail))) =
            List.replicate ((B' + 1) ^ m) false := fun i ↦ by
        simpa [Fin.cons_zero] using encodeGrid_const_false (B' + 1) m
      simp only [hconst]
      have hflat : ∀ l : List (Fin B'),
          (l.flatMap fun _ ↦ List.replicate ((B' + 1) ^ m) false) =
            List.replicate (l.length * (B' + 1) ^ m) false := by
        intro l
        induction l with
        | nil => simp
        | cons _ tl ih =>
            simp only [List.flatMap_cons, ih, List.length_cons, Nat.add_one_mul,
              Nat.add_comm _ ((B' + 1) ^ m), List.replicate_add]
      rw [hflat, List.length_finRange]

/-- Transducer picking every `B`-th bit at residue `c : Fin B`. -/
def pickModT {B : ℕ} (hB : 0 < B) (c : Fin B) : Transducer Bool (Fin B) where
  q₀ := ⟨0, hB⟩
  step q b := (⟨(q.1 + 1) % B, Nat.mod_lt _ hB⟩, if q = c then [b] else [])
  final _ := []
  length_step_le _ _ := by split_ifs <;> simp
  length_final_le _ := by simp

@[simp]
theorem pickModT_q0 {B : ℕ} (hB : 0 < B) (c : Fin B) :
    (pickModT hB c).q₀ = ⟨0, hB⟩ := by rfl

@[simp]
private theorem pickModT_step {B : ℕ} (hB : 0 < B) (c q : Fin B) (b : Bool) :
    (pickModT hB c).step q b =
      (⟨(q.1 + 1) % B, Nat.mod_lt _ hB⟩, if q = c then [b] else []) := rfl

@[simp]
private theorem pickModT_final {B : ℕ} (hB : 0 < B) (c q : Fin B) :
    (pickModT hB c).final q = [] := rfl

private theorem pickModT_run_append {B : ℕ} (hB : 0 < B) (c : Fin B) :
    ∀ (u v : List Bool), B ∣ u.length →
      (pickModT hB c).run ⟨0, hB⟩ (u ++ v) =
        (pickModT hB c).run ⟨0, hB⟩ u ++ (pickModT hB c).run ⟨0, hB⟩ v := by
  suffices hgen : ∀ (u v : List Bool) (q : Fin B),
      (pickModT hB c).run q (u ++ v) =
        (pickModT hB c).run q u ++
          (pickModT hB c).run ⟨(q.1 + u.length) % B, Nat.mod_lt _ hB⟩ v by
    intro u v ⟨d, hd⟩
    rw [hgen u v ⟨0, hB⟩]
    exact congrArg ((pickModT hB c).run ⟨0, hB⟩ u ++ (pickModT hB c).run · v)
      (Fin.ext (by simp [hd]))
  intro u
  induction u with
  | nil =>
      intro v q
      have hq : (⟨(q.1 + 0) % B, Nat.mod_lt _ hB⟩ : Fin B) = q :=
        Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt])
      rw [List.nil_append, Transducer.run_nil, pickModT_final, List.nil_append,
        List.length_nil, hq]
  | cons b u ih =>
      intro v q
      rw [List.cons_append, Transducer.run_cons, Transducer.run_cons, pickModT_step,
        ih v ⟨(q.1 + 1) % B, Nat.mod_lt _ hB⟩, List.append_assoc]
      congr 2
      refine congrArg ((pickModT hB c).run · v) (Fin.ext ?_)
      simp only [List.length_cons, Nat.mod_add_mod]
      congr 1; omega

private theorem pickModT_run_single_block {B : ℕ} (hB : 0 < B) (c : Fin B)
    (g : Fin B → Bool) :
    (pickModT hB c).run ⟨0, hB⟩ ((List.finRange B).map g) = [g c] := by
  have hgen : ∀ (k : ℕ), k ≤ B →
      (pickModT hB c).run ⟨(B - k) % B, Nat.mod_lt _ hB⟩
        (((List.finRange B).drop (B - k)).map g) =
        if B - k ≤ c.1 then [g c] else [] := by
    intro k
    induction k with
    | zero =>
        intro _
        have hdrop : (List.finRange B).drop (B - 0) = [] := by simp
        rw [hdrop, List.map_nil, Transducer.run_nil, pickModT_final]
        simp
    | succ k ih =>
        intro hk
        have hdrop : (List.finRange B).drop (B - (k + 1)) =
            ⟨B - (k + 1), by omega⟩ :: (List.finRange B).drop (B - k) := by
          have hlt : B - (k + 1) < (List.finRange B).length := by simp; omega
          rw [List.drop_eq_getElem_cons hlt]
          simp [show B - (k + 1) + 1 = B - k by omega]
        rw [hdrop, List.map_cons, Transducer.run_cons, pickModT_step]
        have hnext : (⟨((B - (k + 1)) % B + 1) % B, Nat.mod_lt _ hB⟩ : Fin B) =
            ⟨(B - k) % B, Nat.mod_lt _ hB⟩ := by
          apply Fin.ext
          simp only [Nat.mod_add_mod]
          congr 1; omega
        rw [hnext, ih (by omega)]
        have hq_eq : (⟨(B - (k + 1)) % B, Nat.mod_lt _ hB⟩ : Fin B) = ⟨B - (k + 1), by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hq_eq]
        by_cases heq : (⟨B - (k + 1), by omega⟩ : Fin B) = c
        · subst heq
          have hnle : ¬ (B - k ≤ B - (k + 1)) := by omega
          have hle1 : B - (k + 1) ≤ B - (k + 1) := le_rfl
          simp [hnle]
        · have hne_val : B - (k + 1) ≠ c.1 := fun h ↦ heq (Fin.ext h)
          have hiff : (B - k ≤ c.1) ↔ (B - (k + 1) ≤ c.1) := by omega
          simp [heq, hiff]
  have hB0 : (⟨(B - B) % B, Nat.mod_lt _ hB⟩ : Fin B) = ⟨0, hB⟩ := Fin.ext (by simp)
  simpa [hB0] using hgen B le_rfl

private theorem pickModT_encodeGrid {B : ℕ} (hB : 0 < B) (c : Fin B) :
    ∀ (r : ℕ) (f : (Fin (r + 1) → Fin B) → Bool),
      (pickModT hB c).run ⟨0, hB⟩ (encodeGrid B (r + 1) f) =
        encodeGrid B r (fun init ↦ f (Fin.snoc init c))
  | 0, f => by
      have heq : encodeGrid B 1 f = (List.finRange B).map (fun a ↦ f (Fin.cons a Fin.elim0)) := by
        rw [encodeGrid]
        have h1 : ∀ l : List (Fin B),
            (l.flatMap fun a ↦ encodeGrid B 0 (fun tail ↦ f (Fin.cons a tail))) =
              l.map (fun a ↦ f (Fin.cons a Fin.elim0)) := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
              rw [List.flatMap_cons, encodeGrid, List.singleton_append, List.map_cons, ih]
        exact h1 (List.finRange B)
      rw [heq, pickModT_run_single_block hB c, encodeGrid]
      exact congrArg (· :: []) (congrArg f (funext fun i ↦ by fin_cases i; rfl))
  | r + 1, f => by
      have hdvd : ∀ a : Fin B,
          B ∣ (encodeGrid B (r + 1) (fun tail ↦ f (Fin.cons a tail))).length := fun a ↦ by
        rw [length_encodeGrid, pow_succ']; exact dvd_mul_right B (B ^ r)
      have hflat : ∀ (l : List (Fin B)),
          (pickModT hB c).run ⟨0, hB⟩
            (l.flatMap fun a ↦ encodeGrid B (r + 1) (fun tail ↦ f (Fin.cons a tail))) =
          l.flatMap fun a ↦
            (pickModT hB c).run ⟨0, hB⟩
              (encodeGrid B (r + 1) (fun tail ↦ f (Fin.cons a tail))) := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ih =>
            rw [List.flatMap_cons, pickModT_run_append hB c _ _ (hdvd a), ih, List.flatMap_cons]
      conv_lhs => rw [encodeGrid]
      conv_rhs => rw [encodeGrid]
      rw [hflat]
      refine List.flatMap_congr fun a _ ↦ ?_
      rw [pickModT_encodeGrid hB c r]
      refine congrArg (encodeGrid B r) (funext fun tail ↦ congrArg f (funext fun i ↦ ?_))
      refine Fin.cases (by simp) (fun j ↦ ?_) i
      simp only [Fin.cons_succ]
      by_cases hj : j.1 < r
      · have hj' : (j : Fin (r + 1)) = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
        have hsucc : (Fin.castSucc ⟨j.1, hj⟩).succ =
            Fin.castSucc (⟨j.1, hj⟩ : Fin r).succ := Fin.ext rfl
        rw [hj', hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
      · have hjeq : j.1 = r := by have := j.isLt; omega
        have hj' : (j : Fin (r + 1)) = Fin.last r := Fin.ext hjeq
        have hsucc : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
        rw [hj', hsucc, Fin.snoc_last, Fin.snoc_last]

/-- Cyclic axis rotation (`LSB → MSB`): concatenates `pickModT hB c` over all `c : Fin B`. -/
@[expose]
def rotLeftBits {B : ℕ} (hB : 0 < B) (w : List Bool) : List Bool :=
  (List.finRange B).flatMap fun c ↦ (pickModT hB c).run ⟨0, hB⟩ w

theorem length_rotLeftBits {B : ℕ} (hB : 0 < B) (w : List Bool) :
    (rotLeftBits hB w).length = w.length := by
  suffices hgen : ∀ (u : List Bool) (q : Fin B),
      ((List.finRange B).map fun c ↦ ((pickModT hB c).run q u).length).sum = u.length by
    unfold rotLeftBits
    rw [List.length_flatMap]
    exact hgen w ⟨0, hB⟩
  intro u
  induction u with
  | nil => intro _; simp
  | cons b u ih =>
      intro q
      let q' : Fin B := ⟨(q.1 + 1) % B, Nat.mod_lt _ hB⟩
      have hstep : ∀ c : Fin B, ((pickModT hB c).run q (b :: u)).length =
          (if c = q then 1 else 0) + ((pickModT hB c).run q' u).length := by
        intro c
        rw [Transducer.run_cons, pickModT_step, List.length_append]
        by_cases hcq : q = c
        · subst hcq; simp [q']
        · have hne : c ≠ q := Ne.symm hcq; simp [hcq, hne, q']
      have hsum_add : ∀ (l : List (Fin B)),
          (l.map fun c ↦ (if c = q then 1 else 0) + ((pickModT hB c).run q' u).length).sum =
            (l.map fun c ↦ if c = q then 1 else 0).sum +
              (l.map fun c ↦ ((pickModT hB c).run q' u).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ihl => simp [ihl]; omega
      have hone_aux : ∀ (l : List (Fin B)), q ∈ l → l.Nodup →
          (l.map fun c ↦ if c = q then 1 else 0).sum = 1 := by
        intro l
        induction l with
        | nil => intro hmem; cases hmem
        | cons a tl ihl =>
            intro hmem hnd
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hmem with rfl | htl
            · have hzero : (tl.map fun c ↦ if c = q then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro x hx
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
                have : c ≠ q := fun h ↦ hnd.1 (h ▸ hc)
                simp [this]
              rw [List.map_cons, List.sum_cons, hzero]
              simp
            · have hne : a ≠ q := fun h ↦ hnd.1 (h ▸ htl)
              simp [hne, ihl htl hnd.2]
      have hone := hone_aux (List.finRange B) (List.mem_finRange q) (List.nodup_finRange B)
      simp only [hstep]
      rw [hsum_add, hone, ih q', List.length_cons, Nat.add_comm]

/-- Cyclic index shift on `Fin (r + 1)` moving index `0` to `r` (`snoc (tail x) (x 0)`). -/
@[expose]
def rotPerm {B r : ℕ} (x : Fin (r + 1) → Fin B) : Fin (r + 1) → Fin B :=
  Fin.snoc (α := fun _ ↦ Fin B) (Fin.tail x) (x 0)

private theorem rotPerm_apply {B r : ℕ} (x : Fin (r + 1) → Fin B) (i : Fin (r + 1)) :
    rotPerm x i = x ⟨(i.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ := by
  unfold rotPerm
  by_cases hilt : i.1 < r
  · have hi : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
    rw [hi, Fin.snoc_castSucc, Fin.tail]
    exact congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
  · have hir : i.1 = r := by have := i.isLt; omega
    have hi : i = Fin.last r := Fin.ext hir
    rw [hi, Fin.snoc_last]
    exact congrArg x (Fin.ext (by simp))

private theorem rotPerm_iterate_apply {B r : ℕ} (t : ℕ) (x : Fin (r + 1) → Fin B)
    (i : Fin (r + 1)) :
    ((@rotPerm B r)^[t] x) i = x ⟨(i.1 + t) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ := by
  induction t generalizing x i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih (rotPerm x) i, rotPerm_apply]
      refine congrArg x (Fin.ext ?_)
      dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc]

theorem rotLeftBits_encodeGrid {B : ℕ} (hB : 0 < B) (r : ℕ)
    (f : (Fin (r + 1) → Fin B) → Bool) :
    rotLeftBits hB (encodeGrid B (r + 1) f) =
      encodeGrid B (r + 1) (fun x ↦ f (rotPerm x)) := by
  unfold rotLeftBits
  conv_rhs => rw [encodeGrid]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [pickModT_encodeGrid hB c r f]
  exact congrArg (encodeGrid B r) (funext fun tail ↦
    congrArg f (funext fun i ↦ by simp [rotPerm]))

/-- Transducer evaluating a boolean functional `pred : (Fin B → Bool) → Bool` on each contiguous
`B`-bit block. -/
def blockPredT {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool) :
    Transducer Bool (Fin B × (Fin B → Bool)) where
  q₀ := (⟨0, hB⟩, fun _ ↦ false)
  step st b :=
    let idx := st.1
    let buf' := Function.update st.2 idx b
    if h : idx.1 + 1 < B then
      ((⟨idx.1 + 1, h⟩, buf'), [])
    else
      ((⟨0, hB⟩, fun _ ↦ false), [pred buf'])
  final _ := []
  length_step_le _ _ := by dsimp; split_ifs <;> simp
  length_final_le _ := by simp

@[simp]
private theorem blockPredT_q0 {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool) :
    (blockPredT hB pred).q₀ = (⟨0, hB⟩, fun _ ↦ false) := rfl

@[simp]
private theorem blockPredT_step {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool)
    (st : Fin B × (Fin B → Bool)) (b : Bool) :
    (blockPredT hB pred).step st b =
      if h : st.1.1 + 1 < B then
        ((⟨st.1.1 + 1, h⟩, Function.update st.2 st.1 b), [])
      else
        ((⟨0, hB⟩, fun _ ↦ false), [pred (Function.update st.2 st.1 b)]) := rfl

@[simp]
private theorem blockPredT_final {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool)
    (st : Fin B × (Fin B → Bool)) :
    (blockPredT hB pred).final st = [] := rfl

theorem mul_length_blockPredT_le {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool)
    (w : List Bool) :
    B * ((blockPredT hB pred).run (blockPredT hB pred).q₀ w).length ≤ w.length := by
  suffices hgen : ∀ (u : List Bool) (idx : Fin B) (buf : Fin B → Bool),
      B * ((blockPredT hB pred).run (idx, buf) u).length ≤ idx.1 + u.length by
    simpa using hgen w ⟨0, hB⟩ (fun _ ↦ false)
  intro u
  induction u with
  | nil => intro idx _; simp
  | cons b u ih =>
      intro idx buf
      rw [Transducer.run_cons, blockPredT_step]
      dsimp only
      by_cases hlt : idx.1 + 1 < B
      · simp only [hlt, ↓reduceDIte, List.nil_append, List.length_cons]
        have hrec := ih ⟨idx.1 + 1, hlt⟩ (Function.update buf idx b)
        dsimp only at hrec
        omega
      · have hidx : idx.1 + 1 = B := by have := idx.isLt; omega
        simp only [hlt, ↓reduceDIte, List.singleton_append, List.length_cons, Nat.mul_add,
          Nat.mul_one]
        have hrec := ih ⟨0, hB⟩ (fun _ ↦ false)
        dsimp only at hrec
        omega

private theorem blockPredT_run_block_append {B : ℕ} (hB : 0 < B)
    (pred : (Fin B → Bool) → Bool) (g : Fin B → Bool) (rest : List Bool) :
    (blockPredT hB pred).run (blockPredT hB pred).q₀ (((List.finRange B).map g) ++ rest) =
      pred g :: (blockPredT hB pred).run (blockPredT hB pred).q₀ rest := by
  have hgen : ∀ (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ B) (buf : Fin B → Bool),
      (∀ i : Fin B, i.1 < B - k → buf i = g i) →
      (blockPredT hB pred).run (⟨B - k, by omega⟩, buf)
        ((((List.finRange B).drop (B - k)).map g) ++ rest) =
      pred g :: (blockPredT hB pred).run (⟨0, hB⟩, fun _ ↦ false) rest := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
        intro _ hle buf hbuf
        have hdrop : (List.finRange B).drop (B - (k + 1)) =
            ⟨B - (k + 1), by omega⟩ :: (List.finRange B).drop (B - k) := by
          have hlt : B - (k + 1) < (List.finRange B).length := by simp; omega
          rw [List.drop_eq_getElem_cons hlt]
          simp [show B - (k + 1) + 1 = B - k by omega]
        rw [hdrop, List.map_cons, List.cons_append, Transducer.run_cons, blockPredT_step]
        dsimp only
        by_cases hk0 : k = 0
        · subst hk0
          have hnlt : ¬ ((B - 1) + 1 < B) := by omega
          have hdropB : (List.finRange B).drop B = [] := by simp
          simp only [hnlt, ↓reduceDIte, Nat.sub_zero, hdropB, List.map_nil,
            List.nil_append, List.singleton_append]
          congr 2; funext i
          by_cases hi : i = ⟨B - 1, by omega⟩
          · rw [hi, Function.update_self]
          · have hilt : i.1 < B - 1 := by
              have hne : i.1 ≠ B - 1 := fun h ↦ hi (Fin.ext h)
              have := i.isLt; omega
            rw [Function.update_of_ne hi, hbuf i hilt]
        · have hlt : (B - (k + 1)) + 1 < B := by omega
          simp only [hlt, ↓reduceDIte, List.nil_append]
          have hidx_eq : (⟨(B - (k + 1)) + 1, hlt⟩ : Fin B) = ⟨B - k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx_eq]
          refine ih (by omega) (by omega) _ fun i hi ↦ ?_
          by_cases hieq : i = ⟨B - (k + 1), by omega⟩
          · rw [hieq, Function.update_self]
          · rw [Function.update_of_ne hieq]
            exact hbuf i (by have hne : i.1 ≠ B - (k + 1) := fun h ↦ hieq (Fin.ext h); omega)
  have h0 : (⟨B - B, by omega⟩ : Fin B) = ⟨0, hB⟩ := Fin.ext (Nat.sub_self B)
  have hres := hgen B hB le_rfl (fun _ ↦ false) (fun _ h ↦ by simp at h)
  simpa [h0] using hres

private theorem blockPredT_encodeGrid {B : ℕ} (hB : 0 < B)
    (pred : (Fin B → Bool) → Bool) :
    ∀ (r : ℕ) (f : (Fin (r + 1) → Fin B) → Bool),
      (blockPredT hB pred).run (blockPredT hB pred).q₀ (encodeGrid B (r + 1) f) =
        encodeGrid B r (fun init ↦ pred (fun c ↦ f (Fin.snoc init c)))
  | 0, f => by
      have heq : encodeGrid B 1 f =
          ((List.finRange B).map fun c ↦ f (Fin.snoc Fin.elim0 c)) ++ [] := by
        rw [List.append_nil, encodeGrid]
        have h1 : ∀ l : List (Fin B),
            (l.flatMap fun c ↦ encodeGrid B 0 (fun tail ↦ f (Fin.cons c tail))) =
              l.map (fun c ↦ f (Fin.snoc Fin.elim0 c)) := by
          intro l; induction l with
          | nil => rfl
          | cons c tl ih =>
              rw [List.flatMap_cons, encodeGrid, List.singleton_append, List.map_cons, ih]
              congr 1; exact congrArg f (funext fun i ↦ by fin_cases i; rfl)
        exact h1 (List.finRange B)
      rw [heq, blockPredT_run_block_append hB pred]
      simp [encodeGrid]
  | r + 1, f => by
      have happend : ∀ (u v : List Bool) (d : ℕ), u.length = d * B →
          (blockPredT hB pred).run (blockPredT hB pred).q₀ (u ++ v) =
            (blockPredT hB pred).run (blockPredT hB pred).q₀ u ++
              (blockPredT hB pred).run (blockPredT hB pred).q₀ v := by
        intro u v d
        induction d generalizing u with
        | zero =>
            intro hu
            have hnil : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
            subst hnil; simp
        | succ d ih =>
            intro hu
            have hB_le : B ≤ u.length := by
              rw [hu]; exact Nat.le_mul_of_pos_left B (Nat.succ_pos d)
            have hsplit : u = ((List.finRange B).map fun i : Fin B ↦
                u[i.1]'(i.isLt.trans_le hB_le)) ++ u.drop B := by
              conv_lhs => rw [← List.take_append_drop B u]
              congr 1
              apply List.ext_getElem (by simp [hB_le]) fun _ _ _ ↦ by simp
            have hdrop_len : (u.drop B).length = d * B := by
              rw [List.length_drop, hu, Nat.add_one_mul, Nat.add_sub_cancel]
            rw [hsplit, List.append_assoc, blockPredT_run_block_append hB pred,
              blockPredT_run_block_append hB pred, ih (u.drop B) hdrop_len, List.cons_append]
      have hflat : ∀ (l : List (Fin B)),
          (blockPredT hB pred).run (blockPredT hB pred).q₀
            (l.flatMap fun a ↦ encodeGrid B (r + 1) (fun tail ↦ f (Fin.cons a tail))) =
          l.flatMap fun a ↦
            (blockPredT hB pred).run (blockPredT hB pred).q₀
              (encodeGrid B (r + 1) (fun tail ↦ f (Fin.cons a tail))) := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ih =>
            rw [List.flatMap_cons,
              happend _ _ (B ^ r) (by rw [length_encodeGrid, pow_succ', mul_comm]), ih,
              List.flatMap_cons]
      conv_lhs => rw [encodeGrid]
      conv_rhs => rw [encodeGrid]
      rw [hflat]
      refine List.flatMap_congr fun a _ ↦ ?_
      rw [blockPredT_encodeGrid hB pred r]
      refine congrArg (encodeGrid B r) (funext fun tail ↦ congrArg pred (funext fun c ↦ ?_))
      refine congrArg f (funext fun i ↦ Fin.cases rfl (fun j ↦ ?_) i)
      simp only [Fin.cons_succ]
      by_cases hj : j.1 < r
      · have hj' : (j : Fin (r + 1)) = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
        have hsucc : (Fin.castSucc ⟨j.1, hj⟩).succ =
            Fin.castSucc (⟨j.1, hj⟩ : Fin r).succ := Fin.ext rfl
        rw [hj', hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
      · have hjeq : j.1 = r := by have := j.isLt; omega
        have hj' : (j : Fin (r + 1)) = Fin.last r := Fin.ext hjeq
        have hsucc : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
        rw [hj', hsucc, Fin.snoc_last, Fin.snoc_last]

/-- Apply a 1-coordinate map `M : (Fin B → Bool) → (Fin B → Bool)` at the LSB and place the
resulting coordinate at the MSB. -/
@[expose]
def applyLSBToMSB {B : ℕ} (hB : 0 < B) (M : (Fin B → Bool) → (Fin B → Bool))
    (w : List Bool) : List Bool :=
  (List.finRange B).flatMap fun cOut ↦
    (blockPredT hB (fun blk ↦ M blk cOut)).run (blockPredT hB (fun blk ↦ M blk cOut)).q₀ w

theorem length_applyLSBToMSB_le {B : ℕ} (hB : 0 < B) (M : (Fin B → Bool) → (Fin B → Bool))
    (w : List Bool) : (applyLSBToMSB hB M w).length ≤ w.length := by
  unfold applyLSBToMSB
  rw [List.length_flatMap]
  have hle : ∀ cOut : Fin B,
      ((blockPredT hB (fun blk ↦ M blk cOut)).run
        (blockPredT hB (fun blk ↦ M blk cOut)).q₀ w).length ≤ w.length / B := fun cOut ↦
    Nat.le_div_iff_mul_le hB |>.mpr
      (by rw [mul_comm]; exact mul_length_blockPredT_le hB _ w)
  have hsum : ∀ l : List (Fin B),
      (l.map fun cOut ↦ ((blockPredT hB (fun blk ↦ M blk cOut)).run
        (blockPredT hB (fun blk ↦ M blk cOut)).q₀ w).length).sum ≤ l.length * (w.length / B) := by
    intro l
    induction l with
    | nil => simp
    | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have := hle c; omega
  exact (hsum (List.finRange B)).trans (by rw [List.length_finRange]; exact Nat.mul_div_le _ _)

theorem applyLSBToMSB_encodeGrid {B : ℕ} (hB : 0 < B)
    (M : (Fin B → Bool) → (Fin B → Bool)) (r : ℕ)
    (f : (Fin (r + 1) → Fin B) → Bool) :
    applyLSBToMSB hB M (encodeGrid B (r + 1) f) =
      encodeGrid B (r + 1) (fun x ↦ M (fun c ↦ f (Fin.snoc (Fin.tail x) c)) (x 0)) := by
  unfold applyLSBToMSB
  conv_rhs => rw [encodeGrid]
  refine List.flatMap_congr fun cOut _ ↦ ?_
  rw [blockPredT_encodeGrid hB _ r f]
  exact congrArg (encodeGrid B r) (funext fun tail ↦ by simp)

theorem catPair_encodeGrid {B : ℕ} (hB : 2 ≤ B) (m : ℕ)
    (f₁ f₂ : (Fin m → Fin B) → Bool) :
    encodeGrid B m f₁ ++ repBits (B - 1) (encodeGrid B m f₂) =
      encodeGrid B (m + 1)
        (fun x ↦ if (x 0).1 = 0 then f₁ (Fin.tail x) else f₂ (Fin.tail x)) := by
  cases B with
  | zero => omega
  | succ B' =>
      conv_rhs => rw [encodeGrid, List.finRange_succ, List.flatMap_cons]
      simp only [Fin.cons_zero, Fin.val_zero, ↓reduceIte, Fin.tail_cons, Nat.add_sub_cancel]
      congr 1
      rw [List.flatMap_map]
      have htail : ∀ i : Fin B',
          (encodeGrid (B' + 1) m fun tail ↦
            if (i.succ : Fin (B' + 1)).1 = 0 then f₁ tail else f₂ tail) =
            encodeGrid (B' + 1) m f₂ := fun _ ↦ by simp
      simp only [htail]
      have hrep : ∀ l : List (Fin B'),
          repBits l.length (encodeGrid (B' + 1) m f₂) =
            l.flatMap (fun _ ↦ encodeGrid (B' + 1) m f₂) := by
        intro l
        induction l with
        | nil => rfl
        | cons _ tl ih => simp [repBits, ih]
      rw [← hrep, List.length_finRange]

/-- Single-coordinate functional table `coordFn` (`fnId < 4 + 4 * B`) parameterized by `H` and
`sigEquiv : Fin B ≃ SignatureSets H`. -/
@[expose]
noncomputable def coordFn {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (fnId : ℕ) (blk : Fin B → Bool) (out : Fin B) : Bool := by
  classical
  exact
    let hBpos : 0 < B := by omega
    if fnId = 0 then
      blk ⟨0, hBpos⟩ && decide (∃ u : W, (sigEquiv out).1 ⊆ H.neighborSet u)
    else if fnId = 1 then
      blk ⟨0, hBpos⟩
    else if fnId = 2 then
      decide (∃ a' : Fin B, (sigEquiv out).1 ⊆ (sigEquiv a').1 ∧ blk a' = true)
    else if fnId = 3 then
      decide (out.1 = 0) && decide (∃ a' : Fin B, blk a' = true)
    else if h1 : fnId < 4 + B then
      let c : Fin B := ⟨fnId - 4, by omega⟩
      decide (out.1 = 0) && blk c
    else if h2 : fnId < 4 + 2 * B then
      let c : Fin B := ⟨fnId - (4 + B), by omega⟩
      decide (out = c) && blk out
    else if h3 : fnId < 4 + 3 * B then
      let c : Fin B := ⟨fnId - (4 + 2 * B), by omega⟩
      decide (sigSet H (sigEquiv c).1 ⊆ (sigEquiv out).1) && blk out
    else if h4 : fnId < 4 + 4 * B then
      let c : Fin B := ⟨fnId - (4 + 3 * B), by omega⟩
      decide (out = c) && blk ⟨0, hBpos⟩
    else
      blk out

theorem coordFn_zero_eq_true_iff {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv 0 blk out = true ↔
      blk ⟨0, by omega⟩ = true ∧ ∃ u : W, (sigEquiv out).1 ⊆ H.neighborSet u := by
  unfold coordFn
  simp [Bool.and_eq_true]

@[simp]
theorem coordFn_one {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv 1 blk out = blk ⟨0, by omega⟩ := by
  unfold coordFn
  simp

theorem coordFn_two_eq_true_iff {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv 2 blk out = true ↔
      ∃ a' : Fin B, (sigEquiv out).1 ⊆ (sigEquiv a').1 ∧ blk a' = true := by
  unfold coordFn
  simp

theorem coordFn_three_eq_true_iff {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv 3 blk out = true ↔
      out.1 = 0 ∧ ∃ a' : Fin B, blk a' = true := by
  unfold coordFn
  simp [Bool.and_eq_true]

theorem coordFn_band0 {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (c : Fin B) (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv (4 + c.1) blk out = (decide (out.1 = 0) && blk c) := by
  have hlt : 4 + c.1 < 4 + B := by have := c.isLt; omega
  have hc : (⟨4 + c.1 - 4, by omega⟩ : Fin B) = c := Fin.ext (by dsimp; omega)
  unfold coordFn
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left hlt, hc]

theorem coordFn_band1 {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (c : Fin B) (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv (4 + B + c.1) blk out = (decide (out = c) && blk out) := by
  have hn1 : ¬ 4 + B + c.1 < 4 + B := by omega
  have hlt : 4 + B + c.1 < 4 + 2 * B := by have := c.isLt; omega
  have hc : (⟨4 + B + c.1 - (4 + B), by omega⟩ : Fin B) = c := Fin.ext (by dsimp; omega)
  unfold coordFn
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right hn1, dite_eq_left hlt, hc]

theorem coordFn_band2_eq_true_iff {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (c : Fin B) (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv (4 + 2 * B + c.1) blk out = true ↔
      sigSet H (sigEquiv c).1 ⊆ (sigEquiv out).1 ∧ blk out = true := by
  classical
  have hn1 : ¬ 4 + 2 * B + c.1 < 4 + B := by omega
  have hn2 : ¬ 4 + 2 * B + c.1 < 4 + 2 * B := by omega
  have hlt : 4 + 2 * B + c.1 < 4 + 3 * B := by have := c.isLt; omega
  have hc : (⟨4 + 2 * B + c.1 - (4 + 2 * B), by omega⟩ : Fin B) = c := Fin.ext (by dsimp; omega)
  unfold coordFn
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hlt, hc,
    Bool.and_eq_true, decide_eq_true_eq]

theorem coordFn_band3 {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (c : Fin B) (blk : Fin B → Bool) (out : Fin B) :
    coordFn hB sigEquiv (4 + 3 * B + c.1) blk out = (decide (out = c) && blk ⟨0, by omega⟩) := by
  have hn1 : ¬ 4 + 3 * B + c.1 < 4 + B := by omega
  have hn2 : ¬ 4 + 3 * B + c.1 < 4 + 2 * B := by omega
  have hn3 : ¬ 4 + 3 * B + c.1 < 4 + 3 * B := by omega
  have hlt : 4 + 3 * B + c.1 < 4 + 4 * B := by have := c.isLt; omega
  have hc : (⟨4 + 3 * B + c.1 - (4 + 3 * B), by omega⟩ : Fin B) = c := Fin.ext (by dsimp; omega)
  unfold coordFn
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3,
    dite_eq_left hlt, hc]

/-- Execute one GridVM opcode on `stk : List (List Bool)`. -/
@[expose]
noncomputable def execOneGridOp {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (op : ℕ) (stk : List (List Bool)) : List (List Bool) :=
  have hBpos : 0 < B := by omega
  if op = 0 then
    [true] :: stk
  else if op = 1 then
    match stk with
    | w :: rest => padZeroMSBBits B w :: rest
    | [] => []
  else if op = 2 then
    match stk with
    | w :: rest => rotLeftBits hBpos w :: rest
    | [] => []
  else if op = 3 then
    match stk with
    | w :: rest => w :: w :: rest
    | [] => []
  else if op = 4 then
    match stk with
    | w₁ :: w₂ :: rest => w₂ :: w₁ :: rest
    | _ => stk
  else if op = 5 then
    match stk with
    | w₂ :: w₁ :: rest => (w₁ ++ repBits (B - 1) w₂) :: rest
    | _ => stk
  else if op = 6 then
    match stk with
    | w :: rest =>
        let pAnd : (Fin B → Bool) → Bool := fun blk ↦ blk ⟨0, hBpos⟩ && blk ⟨1, hB⟩
        (blockPredT hBpos pAnd).run (blockPredT hBpos pAnd).q₀ w :: rest
    | [] => []
  else if op = 7 then
    match stk with
    | w :: rest =>
        let pOr : (Fin B → Bool) → Bool := fun blk ↦ blk ⟨0, hBpos⟩ || blk ⟨1, hB⟩
        (blockPredT hBpos pOr).run (blockPredT hBpos pOr).q₀ w :: rest
    | [] => []
  else if 10 ≤ op ∧ op < 10 + (4 + 4 * B) then
    match stk with
    | w :: rest => applyLSBToMSB hBpos (coordFn hB sigEquiv (op - 10)) w :: rest
    | [] => []
  else
    stk

@[simp]
theorem execOneGridOp_zero {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) (stk : List (List Bool)) :
    execOneGridOp hB sigEquiv 0 stk = [true] :: stk :=
  rfl

@[simp]
theorem execOneGridOp_one_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (w : List Bool) (rest : List (List Bool)) :
    execOneGridOp hB sigEquiv 1 (w :: rest) = padZeroMSBBits B w :: rest :=
  rfl

@[simp]
theorem execOneGridOp_two_nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) :
    execOneGridOp hB sigEquiv 2 [] = [] :=
  rfl

@[simp]
theorem execOneGridOp_two_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (w : List Bool) (rest : List (List Bool)) :
    execOneGridOp hB sigEquiv 2 (w :: rest) =
      @rotLeftBits B (Nat.zero_lt_of_lt hB) w :: rest :=
  rfl

@[simp]
theorem execOneGridOp_five_nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) :
    execOneGridOp hB sigEquiv 5 [] = [] :=
  rfl

@[simp]
theorem execOneGridOp_five_singleton {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) (w : List Bool) :
    execOneGridOp hB sigEquiv 5 [w] = [w] :=
  rfl

@[simp]
theorem execOneGridOp_five_cons_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (w₂ w₁ : List Bool) (rest : List (List Bool)) :
    execOneGridOp hB sigEquiv 5 (w₂ :: w₁ :: rest) = (w₁ ++ repBits (B - 1) w₂) :: rest :=
  rfl

@[simp]
theorem execOneGridOp_six_nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) :
    execOneGridOp hB sigEquiv 6 [] = [] :=
  rfl

theorem execOneGridOp_six_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (w : List Bool) (rest : List (List Bool)) :
    execOneGridOp hB sigEquiv 6 (w :: rest) =
      (@blockPredT B (Nat.zero_lt_of_lt hB)
        fun blk : Fin B → Bool ↦ blk ⟨0, Nat.zero_lt_of_lt hB⟩ && blk ⟨1, hB⟩).run
        (@blockPredT B (Nat.zero_lt_of_lt hB)
          fun blk : Fin B → Bool ↦ blk ⟨0, Nat.zero_lt_of_lt hB⟩ && blk ⟨1, hB⟩).q₀ w ::
        rest :=
  rfl

@[simp]
theorem execOneGridOp_seven_nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) :
    execOneGridOp hB sigEquiv 7 [] = [] :=
  rfl

theorem execOneGridOp_seven_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (w : List Bool) (rest : List (List Bool)) :
    execOneGridOp hB sigEquiv 7 (w :: rest) =
      (@blockPredT B (Nat.zero_lt_of_lt hB)
        fun blk : Fin B → Bool ↦ blk ⟨0, Nat.zero_lt_of_lt hB⟩ || blk ⟨1, hB⟩).run
        (@blockPredT B (Nat.zero_lt_of_lt hB)
          fun blk : Fin B → Bool ↦ blk ⟨0, Nat.zero_lt_of_lt hB⟩ || blk ⟨1, hB⟩).q₀ w ::
        rest :=
  rfl

theorem length_execOneGridOp_le {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (op : ℕ) (stk : List (List Bool)) :
    (execOneGridOp hB sigEquiv op stk).length ≤ stk.length + 1 := by
  unfold execOneGridOp
  split_ifs <;> rcases stk with _ | ⟨_, _ | _⟩ <;> simp

theorem elem_length_le_execOneGridOp_nonExpanding {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {op : ℕ} (hop : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 5)
    {L : ℕ} {stk : List (List Bool)} (hstk : ∀ w ∈ stk, w.length ≤ L) :
    ∀ w ∈ execOneGridOp hB sigEquiv op stk, w.length ≤ L := by
  have hBpos : 0 < B := by omega
  unfold execOneGridOp
  simp only [hop.1, hop.2.1, hop.2.2, ↓reduceIte]
  by_cases h2 : op = 2
  · subst h2; simp only [↓reduceIte]
    rcases stk with _ | ⟨w, rest⟩
    · exact hstk
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [length_rotLeftBits]; exact hstk w List.mem_cons_self
      · exact hstk x (List.mem_cons_of_mem _ hxr)
  · by_cases h3 : op = 3
    · subst h3; simp only [Nat.reduceEqDiff, ↓reduceIte]
      rcases stk with _ | ⟨w, rest⟩
      · exact hstk
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hstk x List.mem_cons_self
        · exact hstk x hxr
    · by_cases h4 : op = 4
      · subst h4; simp only [Nat.reduceEqDiff, ↓reduceIte]
        rcases stk with _ | ⟨w₁, _ | ⟨w₂, rest⟩⟩
        · exact hstk
        · exact hstk
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hstk x (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hxr with rfl | hxrest
            · exact hstk x List.mem_cons_self
            · exact hstk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxrest))
      · by_cases h6 : op = 6
        · subst h6; simp only [Nat.reduceEqDiff, ↓reduceIte]
          rcases stk with _ | ⟨w, rest⟩
          · exact hstk
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · have hm := mul_length_blockPredT_le hBpos
                (fun blk ↦ blk ⟨0, hBpos⟩ && blk ⟨1, hB⟩) w
              exact (Nat.le_mul_of_pos_left _ hBpos).trans (hm.trans (hstk w List.mem_cons_self))
            · exact hstk x (List.mem_cons_of_mem _ hxr)
        · by_cases h7 : op = 7
          · subst h7; simp only [Nat.reduceEqDiff, ↓reduceIte]
            rcases stk with _ | ⟨w, rest⟩
            · exact hstk
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxr
              · have hm := mul_length_blockPredT_le hBpos
                  (fun blk ↦ blk ⟨0, hBpos⟩ || blk ⟨1, hB⟩) w
                exact (Nat.le_mul_of_pos_left _ hBpos).trans (hm.trans (hstk w List.mem_cons_self))
              · exact hstk x (List.mem_cons_of_mem _ hxr)
          · simp only [h2, h3, h4, h6, h7, ↓reduceIte]
            split_ifs
            · rcases stk with _ | ⟨w, rest⟩
              · exact hstk
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxr
                · exact (length_applyLSBToMSB_le hBpos _ w).trans (hstk w List.mem_cons_self)
                · exact hstk x (List.mem_cons_of_mem _ hxr)
            · exact hstk

/-- Fold a list of GridVM opcodes over `stk`. -/
@[expose]
noncomputable def execGridOps {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (cmds : List ℕ) (stk : List (List Bool)) : List (List Bool) :=
  cmds.foldl (fun s op ↦ execOneGridOp hB sigEquiv op s) stk

@[simp]
theorem execGridOps_nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (stk : List (List Bool)) :
    execGridOps hB sigEquiv [] stk = stk :=
  rfl

@[simp]
theorem execGridOps_cons {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (op : ℕ) (cmds : List ℕ) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (op :: cmds) stk =
      execGridOps hB sigEquiv cmds (execOneGridOp hB sigEquiv op stk) :=
  rfl

@[simp]
theorem execGridOps_append {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (c₁ c₂ : List ℕ) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (c₁ ++ c₂) stk =
      execGridOps hB sigEquiv c₂ (execGridOps hB sigEquiv c₁ stk) :=
  List.foldl_append

private theorem execGridOps_replicate_rot {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (r : ℕ) (f : (Fin (r + 1) → Fin B) → Bool)
    (stk : List (List Bool)) :
    ∀ t : ℕ,
      execGridOps hB sigEquiv (List.replicate t 2) (encodeGrid B (r + 1) f :: stk) =
        encodeGrid B (r + 1) (fun x ↦ f ((@rotPerm B r)^[t] x)) :: stk
  | 0 => rfl
  | t + 1 => by
      rw [List.replicate_succ', execGridOps_append, execGridOps_replicate_rot hB sigEquiv r f stk t]
      simp only [execGridOps, List.foldl_cons, List.foldl_nil, execOneGridOp, Nat.reduceEqDiff,
        ↓reduceIte, rotLeftBits_encodeGrid]
      rfl

/-- Macro pushing the `m`-dimensional unit grid supported at `(0, ..., 0)`. -/
@[expose]
def pushScalarTrueCmds (m : ℕ) : List ℕ :=
  [0] ++ List.replicate m 1

theorem pushScalarTrueCmds_eq_append (m : ℕ) :
    pushScalarTrueCmds m = [0] ++ List.replicate m 1 :=
  rfl

@[simp]
theorem length_pushScalarTrueCmds (m : ℕ) : (pushScalarTrueCmds m).length = m + 1 := by
  simp [pushScalarTrueCmds]

theorem le_of_mem_pushScalarTrueCmds {m c : ℕ} (hc : c ∈ pushScalarTrueCmds m) : c ≤ 1 := by
  simp only [pushScalarTrueCmds, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
  rcases hc with rfl | ⟨_, rfl⟩ <;> omega

theorem execGridOps_pushScalarTrueCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (pushScalarTrueCmds m) stk =
      encodeGrid B m (fun x ↦ decide (∀ j : Fin m, (x j).1 = 0)) :: stk := by
  have hBpos : 0 < B := by omega
  have hpad : ∀ t : ℕ,
      execGridOps hB sigEquiv (List.replicate t 1)
        (encodeGrid B 0 (fun _ ↦ true) :: stk) =
      encodeGrid B t (fun x ↦ decide (∀ j : Fin t, (x j).1 = 0)) :: stk := by
    intro t
    induction t with
    | zero =>
        simp only [List.replicate_zero, execGridOps_nil, encodeGrid]
        refine congrArg (· :: stk) (congrArg (· :: []) ?_)
        exact Bool.eq_iff_iff.mpr ⟨fun _ ↦ decide_eq_true fun j ↦ j.elim0, fun _ ↦ rfl⟩
    | succ t ih =>
        rw [List.replicate_succ', execGridOps_append, ih]
        simp only [execGridOps_cons, execGridOps_nil, execOneGridOp, one_ne_zero, ↓reduceIte,
          padZeroMSBBits_encodeGrid hBpos]
        refine congrArg (· :: stk) (congrArg (encodeGrid B (t + 1)) (funext fun x ↦ ?_))
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
          Fin.forall_fin_succ]
        rfl
  unfold pushScalarTrueCmds
  rw [execGridOps_append]
  simpa [execOneGridOp, encodeGrid] using hpad m

/-- Macro applying `coordFn fnId` to coordinate `p` of the top `m`-dimensional grid. -/
@[expose]
def onCoordCmds (m p fnId : ℕ) : List ℕ :=
  List.replicate (m - 1 - p) 2 ++ [10 + fnId] ++ List.replicate p 2

theorem length_onCoordCmds_le {m p : ℕ} (fnId : ℕ) (hp : p ≤ m) :
    (onCoordCmds m p fnId).length ≤ m + 2 := by
  simp [onCoordCmds]; omega

theorem le_of_mem_onCoordCmds {m p fnId c : ℕ} (hc : c ∈ onCoordCmds m p fnId) :
    c ≤ 10 + fnId := by
  simp only [onCoordCmds, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

theorem execGridOps_onCoordCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {m : ℕ} (p : Fin m)
    {fnId : ℕ} (hfn : fnId < 4 + 4 * B)
    (f : (Fin m → Fin B) → Bool) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (onCoordCmds m p.1 fnId) (encodeGrid B m f :: stk) =
      encodeGrid B m
        (fun x ↦ coordFn hB sigEquiv fnId (fun c ↦ f (Function.update x p c)) (x p)) :: stk := by
  cases m with
  | zero => exact p.elim0
  | succ r =>
      unfold onCoordCmds
      simp only [Nat.add_sub_cancel]
      rw [execGridOps_append, execGridOps_append,
        execGridOps_replicate_rot hB sigEquiv r f stk (r - p.1)]
      have hop : 10 ≤ 10 + fnId ∧ 10 + fnId < 10 + (4 + 4 * B) := ⟨by omega, by omega⟩
      have hmid : execGridOps hB sigEquiv [10 + fnId]
          (encodeGrid B (r + 1) (fun x ↦ f ((@rotPerm B r)^[r - p.1] x)) :: stk) =
          encodeGrid B (r + 1) (fun x ↦
            coordFn hB sigEquiv fnId
              (fun c ↦ f ((@rotPerm B r)^[r - p.1] (Fin.snoc (Fin.tail x) c))) (x 0)) :: stk := by
        have hne : ∀ k < 8, 10 + fnId ≠ k := fun _ _ ↦ by omega
        simp only [execGridOps_cons, execGridOps_nil, execOneGridOp,
          hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
          hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
          hop, and_self, ↓reduceIte, Nat.add_sub_cancel_left, applyLSBToMSB_encodeGrid]
      rw [hmid, execGridOps_replicate_rot hB sigEquiv r _ stk p.1]
      congr 2; funext x
      have hp0 : ((@rotPerm B r)^[p.1] x) 0 = x p := by
        rw [rotPerm_iterate_apply]
        exact congrArg x (Fin.ext (by simp [Nat.mod_eq_of_lt p.isLt]))
      rw [hp0]
      refine congrArg (coordFn hB sigEquiv fnId · (x p))
        (funext fun c ↦ congrArg f (funext fun j ↦ ?_))
      rw [rotPerm_iterate_apply]
      let q := (j.1 + (r - p.1)) % (r + 1)
      change Fin.snoc (α := fun _ ↦ Fin B) (Fin.tail ((@rotPerm B r)^[p.1] x)) c
        ⟨q, Nat.mod_lt _ (Nat.succ_pos r)⟩ = Function.update x p c j
      by_cases hjp : j = p
      · subst hjp
        have hjr : j.1 + (r - j.1) = r := by have := j.isLt; omega
        have hqr : q = r := by
          dsimp [q]
          rw [hjr, Nat.mod_eq_of_lt (Nat.lt_succ_self r)]
        have hfin : (⟨q, Nat.mod_lt _ (Nat.succ_pos r)⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hqr
        rw [hfin, Fin.snoc_last, Function.update_self]
      · have hne_val : j.1 ≠ p.1 := fun h ↦ hjp (Fin.ext h)
        have hq_lt_r : q < r := by
          dsimp [q]
          by_cases hsum_lt : j.1 + (r - p.1) < r + 1
          · rw [Nat.mod_eq_of_lt hsum_lt]
            have := j.isLt; have := p.isLt; omega
          · have hlt2 : j.1 + (r - p.1) - (r + 1) < r + 1 := by
              have := j.isLt; have := p.isLt; omega
            have heq : j.1 + (r - p.1) = (j.1 + (r - p.1) - (r + 1)) + (r + 1) := by omega
            have hmod_sub : (j.1 + (r - p.1)) % (r + 1) = j.1 + (r - p.1) - (r + 1) := by
              conv_lhs => rw [heq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod_sub]; have := j.isLt; omega
        have hfin : (⟨q, Nat.mod_lt _ (Nat.succ_pos r)⟩ : Fin (r + 1)) =
            Fin.castSucc ⟨q, hq_lt_r⟩ := Fin.ext rfl
        rw [hfin, Fin.snoc_castSucc, Fin.tail, Fin.succ, rotPerm_iterate_apply,
          Function.update_of_ne hjp]
        congr 1; apply Fin.ext
        dsimp [q]
        by_cases hsum_lt : j.1 + (r - p.1) < r + 1
        · have hsum_eq : j.1 + (r - p.1) + 1 + p.1 = j.1 + (r + 1) := by
            have := p.isLt; omega
          rw [Nat.mod_eq_of_lt hsum_lt, hsum_eq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have hlt2 : j.1 + (r - p.1) - (r + 1) < r + 1 := by
            have := j.isLt; have := p.isLt; omega
          have heq : j.1 + (r - p.1) = (j.1 + (r - p.1) - (r + 1)) + (r + 1) := by omega
          have hsum_eq2 : j.1 + (r - p.1) - (r + 1) + 1 + p.1 = j.1 := by
            have := p.isLt; omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2, hsum_eq2, Nat.mod_eq_of_lt j.isLt]

/-- Macro applying `coordFn fnId` to coordinate `p` of the second grid on the stack
(`w₂ :: w₁ :: s`). -/
@[expose]
def onSecondCoordCmds (m p fnId : ℕ) : List ℕ :=
  [4] ++ onCoordCmds m p fnId ++ [4]

theorem length_onSecondCoordCmds_le {m p : ℕ} (fnId : ℕ) (hp : p ≤ m) :
    (onSecondCoordCmds m p fnId).length ≤ m + 4 := by
  have := length_onCoordCmds_le fnId hp
  simp [onSecondCoordCmds]; omega

theorem le_of_mem_onSecondCoordCmds {m p fnId c : ℕ} (hc : c ∈ onSecondCoordCmds m p fnId) :
    c ≤ 10 + fnId := by
  simp only [onSecondCoordCmds, List.mem_append, List.mem_singleton] at hc
  rcases hc with (rfl | hc') | rfl
  · omega
  · exact le_of_mem_onCoordCmds hc'
  · omega

theorem execGridOps_onSecondCoordCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {m : ℕ} (p : Fin m)
    {fnId : ℕ} (hfn : fnId < 4 + 4 * B)
    (w₂ : List Bool) (f₁ : (Fin m → Fin B) → Bool) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (onSecondCoordCmds m p.1 fnId) (w₂ :: encodeGrid B m f₁ :: stk) =
      w₂ :: encodeGrid B m
        (fun x ↦ coordFn hB sigEquiv fnId (fun c ↦ f₁ (Function.update x p c)) (x p)) :: stk := by
  unfold onSecondCoordCmds
  rw [execGridOps_append, execGridOps_append]
  have hsw1 : execGridOps hB sigEquiv [4] (w₂ :: encodeGrid B m f₁ :: stk) =
      encodeGrid B m f₁ :: w₂ :: stk := by simp [execOneGridOp]
  rw [hsw1, execGridOps_onCoordCmds hB sigEquiv p hfn]
  simp [execOneGridOp]

/-- Binary pointwise `&&` macro on the top two `m`-dimensional grids (`w₂ :: w₁ :: stk`). -/
@[expose]
def andTop2Cmds (m : ℕ) : List ℕ :=
  [5] ++ List.replicate m 2 ++ [6]

@[simp]
theorem length_andTop2Cmds (m : ℕ) : (andTop2Cmds m).length = m + 2 := by
  simp [andTop2Cmds]

theorem le_of_mem_andTop2Cmds {m c : ℕ} (hc : c ∈ andTop2Cmds m) : c ≤ 6 := by
  simp only [andTop2Cmds, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
  rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> omega

/-- Binary pointwise `||` macro on the top two `m`-dimensional grids (`w₂ :: w₁ :: stk`). -/
@[expose]
def orTop2Cmds (m : ℕ) : List ℕ :=
  [5] ++ List.replicate m 2 ++ [7]

@[simp]
theorem length_orTop2Cmds (m : ℕ) : (orTop2Cmds m).length = m + 2 := by
  simp [orTop2Cmds]

theorem le_of_mem_orTop2Cmds {m c : ℕ} (hc : c ∈ orTop2Cmds m) : c ≤ 7 := by
  simp only [orTop2Cmds, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
  rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> omega

private theorem rotPerm_m_snoc {B m : ℕ} (init : Fin m → Fin B) (c : Fin B) :
    ((@rotPerm B m)^[m] (Fin.snoc (α := fun _ ↦ Fin B) init c)) 0 = c ∧
      Fin.tail ((@rotPerm B m)^[m] (Fin.snoc (α := fun _ ↦ Fin B) init c)) = init := by
  refine ⟨?_, funext fun k ↦ ?_⟩
  · rw [rotPerm_iterate_apply]
    have hlast : (⟨((0 : Fin (m + 1)).1 + m) % (m + 1),
        Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by dsimp only; simp [Nat.mod_eq_of_lt (Nat.lt_succ_self m)])
    rw [hlast, Fin.snoc_last]
  · simp only [Fin.tail, Fin.succ, rotPerm_iterate_apply]
    have hcast : (⟨(k.1 + 1 + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
        Fin.castSucc k := Fin.ext (by
          dsimp only
          rw [show k.1 + 1 + m = k.1 + (m + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Nat.lt_succ_of_lt k.isLt)]
          rfl)
    rw [hcast, Fin.snoc_castSucc]

theorem execGridOps_andTop2Cmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ)
    (f₁ f₂ : (Fin m → Fin B) → Bool) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (andTop2Cmds m) (encodeGrid B m f₂ :: encodeGrid B m f₁ :: stk) =
      encodeGrid B m (fun x ↦ f₁ x && f₂ x) :: stk := by
  have hBpos : 0 < B := by omega
  unfold andTop2Cmds
  rw [execGridOps_append, execGridOps_append]
  have h5 : execGridOps hB sigEquiv [5] (encodeGrid B m f₂ :: encodeGrid B m f₁ :: stk) =
      encodeGrid B (m + 1)
        (fun x ↦ if (x 0).1 = 0 then f₁ (Fin.tail x) else f₂ (Fin.tail x)) :: stk := by
    simp [execOneGridOp, catPair_encodeGrid hB]
  rw [h5, execGridOps_replicate_rot hB sigEquiv m _ stk m]
  simp only [execGridOps_cons, execGridOps_nil, execOneGridOp, Nat.reduceEqDiff, ↓reduceIte,
    blockPredT_encodeGrid hBpos]
  congr 2; funext init
  obtain ⟨h0_0, htail_0⟩ := rotPerm_m_snoc init (⟨0, hBpos⟩ : Fin B)
  obtain ⟨h0_1, htail_1⟩ := rotPerm_m_snoc init (⟨1, hB⟩ : Fin B)
  simp [h0_0, htail_0, h0_1, htail_1]

theorem execGridOps_orTop2Cmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ)
    (f₁ f₂ : (Fin m → Fin B) → Bool) (stk : List (List Bool)) :
    execGridOps hB sigEquiv (orTop2Cmds m) (encodeGrid B m f₂ :: encodeGrid B m f₁ :: stk) =
      encodeGrid B m (fun x ↦ f₁ x || f₂ x) :: stk := by
  have hBpos : 0 < B := by omega
  unfold orTop2Cmds
  rw [execGridOps_append, execGridOps_append]
  have h5 : execGridOps hB sigEquiv [5] (encodeGrid B m f₂ :: encodeGrid B m f₁ :: stk) =
      encodeGrid B (m + 1)
        (fun x ↦ if (x 0).1 = 0 then f₁ (Fin.tail x) else f₂ (Fin.tail x)) :: stk := by
    simp [execOneGridOp, catPair_encodeGrid hB]
  rw [h5, execGridOps_replicate_rot hB sigEquiv m _ stk m]
  simp only [execGridOps_cons, execGridOps_nil, execOneGridOp, Nat.reduceEqDiff, ↓reduceIte,
    blockPredT_encodeGrid hBpos]
  congr 2; funext init
  obtain ⟨h0_0, htail_0⟩ := rotPerm_m_snoc init (⟨0, hBpos⟩ : Fin B)
  obtain ⟨h0_1, htail_1⟩ := rotPerm_m_snoc init (⟨1, hB⟩ : Fin B)
  simp [h0_0, htail_0, h0_1, htail_1]

/-- Fold pointwise `||` across a non-empty list of single-grid branch command lists. -/
@[expose]
def sumBranchesCmds (m : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | [c] => c
  | c₁ :: c₂ :: cs => [3] ++ c₁ ++ [4] ++ sumBranchesCmds m (c₂ :: cs) ++ orTop2Cmds m

@[simp]
theorem sumBranchesCmds_nil (m : ℕ) : sumBranchesCmds m [] = [] :=
  rfl

@[simp]
theorem sumBranchesCmds_singleton (m : ℕ) (c : List ℕ) : sumBranchesCmds m [c] = c :=
  rfl

theorem sumBranchesCmds_cons_cons (m : ℕ) (c₁ c₂ : List ℕ) (cs : List (List ℕ)) :
    sumBranchesCmds m (c₁ :: c₂ :: cs) =
      [3] ++ c₁ ++ [4] ++ sumBranchesCmds m (c₂ :: cs) ++ orTop2Cmds m :=
  rfl

/-- Fold pointwise `||` across all `c : Fin B`. -/
@[expose]
def sumOverFinBCmds (B m : ℕ) (branch : Fin B → List ℕ) : List ℕ :=
  sumBranchesCmds m ((List.finRange B).map branch)

theorem sumOverFinBCmds_eq_sumBranchesCmds (B m : ℕ) (branch : Fin B → List ℕ) :
    sumOverFinBCmds B m branch = sumBranchesCmds m ((List.finRange B).map branch) :=
  rfl

theorem execGridOps_sumOverFinBCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ)
    (branch : Fin B → List ℕ) (f : (Fin m → Fin B) → Bool)
    (G : Fin B → (Fin m → Fin B) → Bool)
    (hbranch : ∀ (c : Fin B) (s : List (List Bool)),
      execGridOps hB sigEquiv (branch c) (encodeGrid B m f :: s) = encodeGrid B m (G c) :: s)
    (stk : List (List Bool)) :
    execGridOps hB sigEquiv (sumOverFinBCmds B m branch) (encodeGrid B m f :: stk) =
      encodeGrid B m (fun x ↦ decide (∃ c : Fin B, G c x = true)) :: stk := by
  have hlist : ∀ (cs : List (Fin B)) (hne : cs ≠ []) (s : List (List Bool)),
      execGridOps hB sigEquiv (sumBranchesCmds m (cs.map branch)) (encodeGrid B m f :: s) =
        encodeGrid B m (fun x ↦ cs.any fun c ↦ G c x) :: s := by
    intro cs
    induction cs with
    | nil => intro hne; exact (hne rfl).elim
    | cons c tl ih =>
        intro _ s
        cases tl with
        | nil =>
            simp only [List.map_cons, List.map_nil, sumBranchesCmds, hbranch c s, List.any_cons,
              List.any_nil, Bool.or_false]
        | cons c' tl' =>
            rw [List.map_cons, List.map_cons, sumBranchesCmds, ← List.map_cons]
            rw [execGridOps_append, execGridOps_append, execGridOps_append, execGridOps_append]
            have h3 : execGridOps hB sigEquiv [3] (encodeGrid B m f :: s) =
                encodeGrid B m f :: encodeGrid B m f :: s := by simp [execOneGridOp]
            rw [h3, hbranch c]
            have h4 : execGridOps hB sigEquiv [4] (encodeGrid B m (G c) :: encodeGrid B m f :: s) =
                encodeGrid B m f :: encodeGrid B m (G c) :: s := by simp [execOneGridOp]
            rw [h4, ih (List.cons_ne_nil c' tl'), execGridOps_orTop2Cmds hB sigEquiv m]
            congr 2
  have hne : List.finRange B ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  unfold sumOverFinBCmds
  rw [hlist (List.finRange B) hne stk]
  congr 2; funext x
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

end GridVM

end Papers.arxiv_2210_06845
