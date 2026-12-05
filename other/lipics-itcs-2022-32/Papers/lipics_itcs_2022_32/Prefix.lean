module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Papers.lipics_itcs_2022_32.Circuits
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Parallel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ladner–Fischer Parallel Prefix Circuits and Prefix Matrix Multiplication

This module implements the generic Ladner–Fischer parallel prefix circuit (`parallelPrefixCircuit`)
over an arbitrary associative block operation, together with its specialization to hazard-free
Boolean matrix multiplication (`prefixMatMulCircuit`, Corollary 22 of Bund, Lenzen, and Medina,
"Small Hazard-Free Transducers", LIPIcs ITCS 2022, DOI: 10.4230/LIPIcs.ITCS.2022.32).
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-- Left-to-right prefix product `op (... (op (a 0) (a 1)) ...) (a j)` on `Fin n`. -/
def leftPrefixProd {U : Type*} (op : U → U → U) {n : ℕ} (a : Fin n → U) (j : Fin n) : U :=
  Nat.recOn j.val (fun h0 ↦ a ⟨0, h0⟩)
    (fun m ih hm ↦ op (ih (Nat.lt_of_succ_lt hm)) (a ⟨m + 1, hm⟩)) j.isLt

/-- Base case of `leftPrefixProd` at index `0`. -/
@[simp]
theorem leftPrefixProd_zero {U : Type*} (op : U → U → U) {n : ℕ} (h0 : 0 < n) (a : Fin n → U) :
    leftPrefixProd op a ⟨0, h0⟩ = a ⟨0, h0⟩ := by rfl

/-- Inductive step of `leftPrefixProd` at index `m + 1`. -/
@[simp]
theorem leftPrefixProd_succ {U : Type*} (op : U → U → U) {n : ℕ} {m : ℕ} (hm : m + 1 < n)
    (a : Fin n → U) :
    leftPrefixProd op a ⟨m + 1, hm⟩ =
      op (leftPrefixProd op a ⟨m, Nat.lt_of_succ_lt hm⟩) (a ⟨m + 1, hm⟩) := by rfl

/-- Unpack `Fin (n * w) → U` into `n` blocks of width `w`. -/
def unpackBlocks {U : Type*} {n w : ℕ} (x : Fin (n * w) → U) : Fin n → Fin w → U :=
  fun i r ↦ x (finProdFinEquiv (i, r))

/-- Coordinate formula for `unpackBlocks`. -/
@[simp]
theorem unpackBlocks_apply {U : Type*} {n w : ℕ} (x : Fin (n * w) → U) (i : Fin n) (r : Fin w) :
    unpackBlocks x i r = x (finProdFinEquiv (i, r)) := by rfl

/-- Pack `n` blocks of width `w` into `Fin (n * w) → U`. -/
def packBlocks {U : Type*} {n w : ℕ} (a : Fin n → Fin w → U) : Fin (n * w) → U :=
  fun p ↦ a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Coordinate formula for `packBlocks`. -/
@[simp]
theorem packBlocks_apply {U : Type*} {n w : ℕ} (a : Fin n → Fin w → U) (p : Fin (n * w)) :
    packBlocks a p = a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by rfl

/-- Unpacking a packed sequence of blocks recovers the original blocks. -/
@[simp]
theorem unpackBlocks_packBlocks {U : Type*} {n w : ℕ} (a : Fin n → Fin w → U) :
    unpackBlocks (packBlocks a) = a := by
  funext i r
  simp [unpackBlocks, packBlocks]

/-- Packing an unpacked flat vector recovers the original vector. -/
@[simp]
theorem packBlocks_unpackBlocks {U : Type*} {n w : ℕ} (x : Fin (n * w) → U) :
    packBlocks (unpackBlocks x) = x := by
  funext p
  simp only [packBlocks, unpackBlocks, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Run `k` circuits of signature `σ` with `m` inputs and `w` outputs side-by-side on shared
inputs, packing their outputs into `Fin (k * w)`. -/
def piBlocks {σ : Signature} {m w : ℕ} :
    {k : ℕ} → (Fin k → Circuit σ m w) → Circuit σ m (k * w)
  | 0, _ => Circuit.wiring σ (fun i ↦ (Fin.cast (Nat.zero_mul w) i).elim0)
  | k + 1, cs =>
    have hmul : k * w + w = (k + 1) * w := by ring
    castCircuit rfl hmul ((piBlocks fun i ↦ cs i.castSucc).append (cs (Fin.last k)))

/-- Size of `piBlocks` is the sum of the sizes. -/
theorem size_piBlocks {σ : Signature} {m w k : ℕ} (cs : Fin k → Circuit σ m w) :
    (piBlocks cs).size = ∑ i : Fin k, (cs i).size := by
  induction k with
  | zero => simp [piBlocks]
  | succ k ih =>
    simp only [piBlocks, size_castCircuit, Circuit.size_append, ih, Fin.sum_univ_castSucc]

/-- Depth of `piBlocks` is at most the maximum depth of its components. -/
theorem depth_piBlocks_le {σ : Signature} {m w k D : ℕ} (cs : Fin k → Circuit σ m w)
    (hD : ∀ i, (cs i).depth ≤ D) : (piBlocks cs).depth ≤ D := by
  induction k with
  | zero => simp [piBlocks]
  | succ k ih =>
    unfold piBlocks
    refine (depth_castCircuit_le rfl _ _).trans ?_
    exact (Circuit.depth_append_le _ _).trans
      (max_le (ih _ fun i ↦ hD i.castSucc) (hD (Fin.last k)))

/-- Evaluating `piBlocks` recovers the `i`-th circuit on block `i`. -/
theorem eval_piBlocks {σ : Signature} {U : Type*} {m w k : ℕ} (cs : Fin k → Circuit σ m w)
    (I : Interpretation σ U) (x : Fin m → U) (i : Fin k) (r : Fin w) :
    (piBlocks cs).eval I x (finProdFinEquiv (i, r)) = (cs i).eval I x r := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    unfold piBlocks
    rw [eval_castCircuit, Circuit.eval_append]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have heq : Fin.cast (by ring : k * w + w = (k + 1) * w).symm
          (finProdFinEquiv (Fin.last k, r)) = Fin.natAdd (k * w) r := by
        apply Fin.ext
        simp [finProdFinEquiv]
        ring
      rw [heq, Fin.append_right]
      rfl
    · have heq : Fin.cast (by ring : k * w + w = (k + 1) * w).symm
          (finProdFinEquiv (j.castSucc, r)) = Fin.castAdd w (finProdFinEquiv (j, r)) := by
        apply Fin.ext
        simp [finProdFinEquiv]
      rw [heq, Fin.append_left]
      exact ih (fun t ↦ cs t.castSucc) j

/-- Ladner–Fischer parallel prefix circuit for an associative binary block operation `mulCirc` of
width `w`. On `n ≥ 1` blocks, it uses at most `2 * (n - 1) * mulCirc.size` gates and has depth at
most `2 * Nat.clog 2 n * mulCirc.depth`. -/
def parallelPrefixCircuit {σ : Signature} {w : ℕ} (mulCirc : Circuit σ (w + w) w) :
    (n : ℕ) → Circuit σ (n * w) (n * w)
  | 0 => Circuit.wiring σ id
  | 1 => Circuit.wiring σ id
  | n + 2 =>
    let N := n + 2
    let q := N / 2
    have hq_lt : q < N := Nat.div_lt_self (by omega) (by omega)
    let pairWire (j : Fin q) : Fin (w + w) → Fin (N * w) :=
      Fin.addCases
        (fun r ↦ finProdFinEquiv (⟨2 * j.val, by omega⟩, r))
        (fun r ↦ finProdFinEquiv (⟨2 * j.val + 1, by omega⟩, r))
    let stage1Pairs : Circuit σ (N * w) (q * w) :=
      piBlocks fun j : Fin q ↦ mulCirc.comp (Circuit.wiring σ (pairWire j))
    let stage1 : Circuit σ (N * w) (N * w + q * w) :=
      (Circuit.wiring σ id).append stage1Pairs
    let stage2 : Circuit σ (N * w + q * w) (N * w + q * w) :=
      (Circuit.wiring σ id).parallel (parallelPrefixCircuit mulCirc q)
    let stage3 : Circuit σ (N * w + q * w) (N * w) :=
      piBlocks fun i : Fin N ↦
        if hi0 : i.val = 0 then
          Circuit.wiring σ (fun r ↦ Fin.castAdd (q * w) (finProdFinEquiv (⟨0, by omega⟩, r)))
        else if hodd : i.val % 2 = 1 then
          Circuit.wiring σ (fun r ↦
            Fin.natAdd (N * w) (finProdFinEquiv (⟨i.val / 2, by omega⟩, r)))
        else
          let sel : Fin (w + w) → Fin (N * w + q * w) :=
            Fin.addCases
              (fun r ↦ Fin.natAdd (N * w) (finProdFinEquiv (⟨i.val / 2 - 1, by omega⟩, r)))
              (fun r ↦ Fin.castAdd (q * w) (finProdFinEquiv (i, r)))
          mulCirc.comp (Circuit.wiring σ sel)
    stage3.comp (stage2.comp stage1)

/-- Number of even positive indices `< N` (those with `i > 0` and `i % 2 = 0`). -/
private theorem card_pos_even_fin (N : ℕ) :
    (Finset.univ.filter fun i : Fin N ↦ i.val ≠ 0 ∧ i.val % 2 = 0).card = (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (N + 1) ↦ i.val ≠ 0 ∧ i.val % 2 = 0) =
        (Finset.univ.filter fun i : Fin N ↦ i.val ≠ 0 ∧ i.val % 2 = 0).map
          ⟨Fin.castSucc, Fin.castSucc_injective N⟩ ∪
        (if N ≠ 0 ∧ N % 2 = 0 then {Fin.last N} else ∅) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_ne_last, and_false,
          exists_false, false_or]
        split_ifs with h <;> simp [h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
          Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_inj,
          exists_eq_right]
        split_ifs <;> simp [Fin.castSucc_ne_last]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, ih]
    · split_ifs <;> simp <;> omega
    · split_ifs
      · simp [Finset.disjoint_singleton_right, Fin.castSucc_ne_last]
      · exact Finset.disjoint_empty_right _

/-- Size bound for `parallelPrefixCircuit`: at most `2 * (n - 1) * mulCirc.size` gates. -/
theorem size_parallelPrefixCircuit_le {σ : Signature} {w : ℕ}
    (mulCirc : Circuit σ (w + w) w) (n : ℕ) :
    (parallelPrefixCircuit mulCirc n).size ≤ 2 * (n - 1) * mulCirc.size := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [parallelPrefixCircuit]
    | 1 => simp [parallelPrefixCircuit]
    | k + 2 =>
      let q := (k + 2) / 2
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have ihq := ih q hq_lt
      conv_lhs => unfold parallelPrefixCircuit
      dsimp only
      simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_parallel,
        Circuit.size_wiring, Nat.zero_add, size_piBlocks, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hsum3 : (∑ i : Fin (k + 2),
          (if hi0 : i.val = 0 then
            Circuit.wiring σ (fun r ↦
              Fin.castAdd ((k + 2) / 2 * w) (finProdFinEquiv (⟨0, by omega⟩, r)))
          else if hodd : i.val % 2 = 1 then
            Circuit.wiring σ (fun r ↦
              Fin.natAdd ((k + 2) * w) (finProdFinEquiv (⟨i.val / 2, by omega⟩, r)))
          else
            mulCirc.comp (Circuit.wiring σ (Fin.addCases
              (fun r ↦ Fin.natAdd ((k + 2) * w) (finProdFinEquiv (⟨i.val / 2 - 1, by omega⟩, r)))
              (fun r ↦ Fin.castAdd ((k + 2) / 2 * w) (finProdFinEquiv (i, r)))))).size) =
          ((k + 2 - 1) / 2) * mulCirc.size := by
        have hterm : ∀ i : Fin (k + 2),
            (if hi0 : i.val = 0 then
              Circuit.wiring σ (fun r ↦
                Fin.castAdd ((k + 2) / 2 * w) (finProdFinEquiv (⟨0, by omega⟩, r)))
            else if hodd : i.val % 2 = 1 then
              Circuit.wiring σ (fun r ↦
                Fin.natAdd ((k + 2) * w) (finProdFinEquiv (⟨i.val / 2, by omega⟩, r)))
            else
              mulCirc.comp (Circuit.wiring σ (Fin.addCases
                (fun r ↦
                  Fin.natAdd ((k + 2) * w) (finProdFinEquiv (⟨i.val / 2 - 1, by omega⟩, r)))
                (fun r ↦ Fin.castAdd ((k + 2) / 2 * w) (finProdFinEquiv (i, r)))))).size =
            if i.val ≠ 0 ∧ i.val % 2 = 0 then mulCirc.size else 0 := by
          intro i
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val % 2 = 1
            · simp [h0, h1]
            · have he : i.val % 2 = 0 := by omega
              simp [h0, he]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, card_pos_even_fin]
      rw [hsum3]
      change q * mulCirc.size + (parallelPrefixCircuit mulCirc q).size +
          ((k + 2 - 1) / 2) * mulCirc.size ≤
          2 * (k + 2 - 1) * mulCirc.size
      calc q * mulCirc.size + (parallelPrefixCircuit mulCirc q).size +
              ((k + 2 - 1) / 2) * mulCirc.size
          ≤ q * mulCirc.size + 2 * (q - 1) * mulCirc.size +
              ((k + 2 - 1) / 2) * mulCirc.size := by omega
        _ = (q + (k + 2 - 1) / 2 + 2 * (q - 1)) * mulCirc.size := by ring
        _ ≤ (2 * (k + 2 - 1)) * mulCirc.size :=
            Nat.mul_le_mul_right mulCirc.size (by omega)

/-- Depth bound for `parallelPrefixCircuit`: at most `2 * Nat.clog 2 n * mulCirc.depth`. -/
theorem depth_parallelPrefixCircuit_le {σ : Signature} {w : ℕ}
    (mulCirc : Circuit σ (w + w) w) (n : ℕ) :
    (parallelPrefixCircuit mulCirc n).depth ≤ 2 * Nat.clog 2 n * mulCirc.depth := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [parallelPrefixCircuit]
    | 1 => simp [parallelPrefixCircuit]
    | k + 2 =>
      let q := (k + 2) / 2
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have ihq := ih q hq_lt
      conv_lhs => unfold parallelPrefixCircuit
      dsimp only
      refine (Circuit.depth_comp_le _ _).trans ?_
      have hclog : Nat.clog 2 q + 1 ≤ Nat.clog 2 (k + 2) :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : q ≤ (k + 2 + 1) / 2)) 1).trans
          (clog_div_two_add_one_le (m := k + 2) (by omega))
      have hmul_step : 2 * Nat.clog 2 q * mulCirc.depth + 2 * mulCirc.depth ≤
          2 * Nat.clog 2 (k + 2) * mulCirc.depth := by
        have : (2 * Nat.clog 2 q + 2) * mulCirc.depth ≤
            (2 * Nat.clog 2 (k + 2)) * mulCirc.depth :=
          Nat.mul_le_mul_right mulCirc.depth (by omega)
        linarith
      refine (Nat.add_le_add (b := mulCirc.depth)
          (d := (parallelPrefixCircuit mulCirc q).depth + mulCirc.depth) ?_ ?_).trans (by omega)
      · refine depth_piBlocks_le _ fun i ↦ ?_
        split_ifs
        · rw [Circuit.depth_wiring]; exact Nat.zero_le _
        · rw [Circuit.depth_wiring]; exact Nat.zero_le _
        · refine (Circuit.depth_comp_le _ _).trans ?_
          rw [Circuit.depth_wiring]
          omega
      · refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (depth_parallel_le _ _).trans ?_
          rw [Circuit.depth_wiring]
          exact max_le (Nat.zero_le _) le_rfl
        · refine (Circuit.depth_append_le _ _).trans ?_
          rw [Circuit.depth_wiring]
          refine max_le (Nat.zero_le _) (depth_piBlocks_le _ fun j ↦ ?_)
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [Circuit.depth_wiring]
          omega

/-- Prefix product of pairwise products `op (a (2j)) (a (2j+1))` equals the odd-indexed prefix
product `leftPrefixProd op a (2j+1)` when `op` is associative. -/
private theorem leftPrefixProd_pairs {U : Type*} (op : U → U → U)
    (hop : ∀ x y z, op (op x y) z = op x (op y z)) {N q : ℕ} (hq : 2 * q ≤ N)
    (a : Fin N → U) (j : Fin q) :
    leftPrefixProd op
        (fun t : Fin q ↦ op (a ⟨2 * t.val, by omega⟩) (a ⟨2 * t.val + 1, by omega⟩)) j =
      leftPrefixProd op a ⟨2 * j.val + 1, by omega⟩ := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    simp [leftPrefixProd_succ, leftPrefixProd_zero]
  | succ j ih =>
    rw [leftPrefixProd_succ, ih (by omega)]
    calc op (leftPrefixProd op a ⟨2 * j + 1, by omega⟩)
          (op (a ⟨2 * (j + 1), by omega⟩) (a ⟨2 * (j + 1) + 1, by omega⟩))
        = op (op (leftPrefixProd op a ⟨2 * j + 1, by omega⟩)
            (a ⟨2 * (j + 1), by omega⟩)) (a ⟨2 * (j + 1) + 1, by omega⟩) :=
          (hop _ _ _).symm
      _ = leftPrefixProd op a ⟨2 * (j + 1) + 1, by omega⟩ := by
          have hs1 : leftPrefixProd op a ⟨2 * (j + 1), by omega⟩ =
              op (leftPrefixProd op a ⟨2 * j + 1, by omega⟩) (a ⟨2 * (j + 1), by omega⟩) :=
            leftPrefixProd_succ op (m := 2 * j + 1) (by omega) a
          have hs2 : leftPrefixProd op a ⟨2 * (j + 1) + 1, by omega⟩ =
              op (leftPrefixProd op a ⟨2 * (j + 1), by omega⟩)
                (a ⟨2 * (j + 1) + 1, by omega⟩) :=
            leftPrefixProd_succ op (m := 2 * (j + 1)) (by omega) a
          rw [hs2, hs1]

/-- Correctness of `parallelPrefixCircuit`: if `mulCirc` computes an associative binary operation
`op` on `Fin w → U` under interpretation `I`, then `parallelPrefixCircuit mulCirc n` computes all
prefixes `leftPrefixProd op` of its `n` input blocks. -/
theorem eval_parallelPrefixCircuit {σ : Signature} {U : Type*} {w : ℕ}
    (I : Interpretation σ U) (mulCirc : Circuit σ (w + w) w)
    (op : (Fin w → U) → (Fin w → U) → (Fin w → U))
    (hmul : ∀ u v, mulCirc.eval I (Fin.append u v) = op u v)
    (hop : ∀ x y z, op (op x y) z = op x (op y z))
    (n : ℕ) (x : Fin (n * w) → U) :
    unpackBlocks ((parallelPrefixCircuit mulCirc n).eval I x) =
      leftPrefixProd op (unpackBlocks x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      funext i
      exact i.elim0
    | 1 =>
      funext i r
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0, leftPrefixProd_zero]
      simp [parallelPrefixCircuit, unpackBlocks]
    | k + 2 =>
      let q := (k + 2) / 2
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by omega)
      let a : Fin (k + 2) → Fin w → U := unpackBlocks x
      let pairs : Fin q → Fin w → U :=
        fun j ↦ op (a ⟨2 * j.val, by omega⟩) (a ⟨2 * j.val + 1, by omega⟩)
      have hstage1 : (piBlocks fun j : Fin q ↦ mulCirc.comp (Circuit.wiring σ
          (Fin.addCases (fun r ↦ finProdFinEquiv (⟨2 * j.val, by omega⟩, r))
            (fun r ↦ finProdFinEquiv (⟨2 * j.val + 1, by omega⟩, r))))).eval I x =
          packBlocks pairs := by
        funext p
        rw [← finProdFinEquiv.apply_symm_apply p]
        set j := (finProdFinEquiv.symm p).1
        set r := (finProdFinEquiv.symm p).2
        rw [eval_piBlocks, Circuit.eval_comp, Circuit.eval_wiring]
        have happ : x ∘ Fin.addCases
            (fun r' ↦ finProdFinEquiv (⟨2 * j.val, by omega⟩, r'))
            (fun r' ↦ finProdFinEquiv (⟨2 * j.val + 1, by omega⟩, r')) =
            Fin.append (a ⟨2 * j.val, by omega⟩) (a ⟨2 * j.val + 1, by omega⟩) := by
          funext t
          refine Fin.addCases (fun r' ↦ ?_) (fun r' ↦ ?_) t
          · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, a, unpackBlocks]
          · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, a, unpackBlocks]
        rw [happ, hmul]
        simp [packBlocks, pairs, j]
      have hstage2 : (parallelPrefixCircuit mulCirc ((k + 2) / 2)).eval I (packBlocks pairs) =
          packBlocks (leftPrefixProd op pairs) := by
        have h := ih q hq_lt (packBlocks pairs)
        rw [unpackBlocks_packBlocks] at h
        rw [← packBlocks_unpackBlocks ((parallelPrefixCircuit mulCirc q).eval I (packBlocks pairs)),
          h]
      funext i r
      change (parallelPrefixCircuit mulCirc (k + 2)).eval I x (finProdFinEquiv (i, r)) = _
      unfold parallelPrefixCircuit
      rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
        hstage1, Circuit.eval_parallel, Circuit.eval_wiring]
      simp only [Function.comp_id, Fin.append_comp_castAdd, Fin.append_comp_natAdd]
      rw [hstage2, eval_piBlocks]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply, Fin.append_left]
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, leftPrefixProd_zero]
        rfl
      · by_cases hodd : i.val % 2 = 1
        · simp only [hi0, hodd, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply,
            Fin.append_right]
          change unpackBlocks (packBlocks (leftPrefixProd op pairs)) ⟨i.val / 2, by omega⟩ r = _
          rw [unpackBlocks_packBlocks]
          have hlp := leftPrefixProd_pairs op hop (by omega : 2 * q ≤ k + 2) a
            ⟨i.val / 2, by omega⟩
          have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (k + 2)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hlp
          exact congrFun hlp r
        · simp only [hi0, hodd, ↓reduceDIte, Circuit.eval_comp, Circuit.eval_wiring]
          have happ : (Fin.append x (packBlocks (leftPrefixProd op pairs))) ∘
              Fin.addCases
                (fun r' ↦ Fin.natAdd ((k + 2) * w)
                  (finProdFinEquiv (⟨i.val / 2 - 1, by omega⟩, r')))
                (fun r' ↦ Fin.castAdd (q * w) (finProdFinEquiv (i, r'))) =
              Fin.append (leftPrefixProd op pairs ⟨i.val / 2 - 1, by omega⟩) (a i) := by
            funext t
            refine Fin.addCases (fun r' ↦ ?_) (fun r' ↦ ?_) t
            · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_right, Fin.append_left]
              change unpackBlocks (packBlocks (leftPrefixProd op pairs))
                ⟨i.val / 2 - 1, by omega⟩ r' = _
              rw [unpackBlocks_packBlocks]
            · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_left, Fin.append_right]
              rfl
          rw [happ, hmul]
          have hlp := leftPrefixProd_pairs op hop (by omega : 2 * q ≤ k + 2) a
            ⟨i.val / 2 - 1, by omega⟩
          have hidx : (⟨2 * (i.val / 2 - 1) + 1, by omega⟩ : Fin (k + 2)) =
              ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hlp
          rw [hlp]
          have hsucc : leftPrefixProd op a i =
              op (leftPrefixProd op a ⟨i.val - 1, by omega⟩) (a i) := by
            have heq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [heq]
            rw [leftPrefixProd_succ]
            congr 2
            exact Fin.ext (by dsimp; omega)
          rw [hsucc]

/-- Right-to-left prefix matrix product `A_i ·_u A_{i-1} ·_u ... ·_u A_0` of `n` ternary
`α × α` matrices (used in Step 2 of the PPC framework and Corollary 22). -/
def prefixMatProd {α n : ℕ} (A : Fin n → Matrix (Fin α) (Fin α) KleeneVal) (i : Fin n) :
    Matrix (Fin α) (Fin α) KleeneVal :=
  leftPrefixProd (fun X Y ↦ kleeneMatMul Y X) A i

/-- Base case of `prefixMatProd` at index `0`. -/
@[simp]
theorem prefixMatProd_zero {α n : ℕ} (h0 : 0 < n)
    (A : Fin n → Matrix (Fin α) (Fin α) KleeneVal) :
    prefixMatProd A ⟨0, h0⟩ = A ⟨0, h0⟩ := by rfl

/-- Inductive step of `prefixMatProd` at index `m + 1`. -/
@[simp]
theorem prefixMatProd_succ {α n m : ℕ} (hm : m + 1 < n)
    (A : Fin n → Matrix (Fin α) (Fin α) KleeneVal) :
    prefixMatProd A ⟨m + 1, hm⟩ =
      kleeneMatMul (A ⟨m + 1, hm⟩) (prefixMatProd A ⟨m, Nat.lt_of_succ_lt hm⟩) := by rfl

/-- Swapped matrix multiplication circuit computing `B ·_u A` on input `(A, B)`. -/
private def swappedMatMulCircuit (α : ℕ) :
    Circuit Boolean.signature (α * α + α * α) (α * α) :=
  (matMulCircuit α α α).comp (Circuit.wiring Boolean.signature
    (Fin.addCases (Fin.natAdd (α * α)) (Fin.castAdd (α * α))))

/-- Hazard-free prefix matrix multiplication circuit (Corollary 22), computing
`A_i ·_u ... ·_u A_0` for every `i : Fin n`. -/
def prefixMatMulCircuit (α n : ℕ) :
    Circuit Boolean.signature (n * (α * α)) (n * (α * α)) :=
  parallelPrefixCircuit (swappedMatMulCircuit α) n

/-- **Corollary 22 (Hazard-Free Prefix Matrix Multiplication)**: For `α ≥ 1` and `n ≥ 1`,
`prefixMatMulCircuit α n` computes `A_i ·_u ... ·_u A_0` for all `i : Fin n`, with size at most
`2 * (n - 1) * (2 * α - 1) * α ^ 2` (hence `≤ 4 * α ^ 3 * n`) and depth at most
`2 * Nat.clog 2 n * (Nat.clog 2 α + 1)`. -/
theorem corollary_22 {α n : ℕ} (hα : 1 ≤ α) :
    (∀ A : Fin n → Matrix (Fin α) (Fin α) KleeneVal,
      ∀ i : Fin n,
        unpackMatrix (unpackBlocks ((prefixMatMulCircuit α n).eval kleeneInterpretation
          (packBlocks (fun j ↦ packMatrix (A j)))) i) = prefixMatProd A i) ∧
    (prefixMatMulCircuit α n).size ≤ 2 * (n - 1) * ((2 * α - 1) * α * α) ∧
    (prefixMatMulCircuit α n).depth ≤ 2 * Nat.clog 2 n * (Nat.clog 2 α + 1) := by
  let op : (Fin (α * α) → KleeneVal) → (Fin (α * α) → KleeneVal) → (Fin (α * α) → KleeneVal) :=
    fun u v ↦ packMatrix (kleeneMatMul (unpackMatrix v) (unpackMatrix u))
  have hmul : ∀ u v, (swappedMatMulCircuit α).eval kleeneInterpretation (Fin.append u v) =
      op u v := by
    intro u v
    unfold swappedMatMulCircuit
    rw [Circuit.eval_comp, Circuit.eval_wiring]
    have hswap : Fin.append u v ∘ Fin.addCases (Fin.natAdd (α * α)) (Fin.castAdd (α * α)) =
        Fin.append (packMatrix (unpackMatrix v)) (packMatrix (unpackMatrix u)) := by
      rw [packMatrix_unpackMatrix, packMatrix_unpackMatrix]
      funext t
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
      · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_right, Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_left, Fin.append_right]
    rw [hswap, eval_matMulCircuit_kleene]
  have hop : ∀ x y z, op (op x y) z = op x (op y z) := by
    intro x y z
    simp only [op, unpackMatrix_packMatrix, observation_15]
  refine ⟨?_, ?_, ?_⟩
  · intro A i
    have hev := eval_parallelPrefixCircuit kleeneInterpretation (swappedMatMulCircuit α) op
      hmul hop n (packBlocks (fun j ↦ packMatrix (A j)))
    have hblk := congrFun hev i
    rw [unpackBlocks_packBlocks] at hblk
    change unpackMatrix (unpackBlocks ((parallelPrefixCircuit (swappedMatMulCircuit α) n).eval
      kleeneInterpretation (packBlocks (fun j ↦ packMatrix (A j)))) i) = _
    rw [hblk]
    clear hblk hev
    rcases i with ⟨m, hm⟩
    induction m with
    | zero =>
      simp [leftPrefixProd_zero, prefixMatProd_zero]
    | succ m ih =>
      rw [leftPrefixProd_succ, prefixMatProd_succ, ← ih (Nat.lt_of_succ_lt hm)]
      simp [op]
  · have hsz := size_parallelPrefixCircuit_le (swappedMatMulCircuit α) n
    have hsw : (swappedMatMulCircuit α).size = (2 * α - 1) * α * α := by
      simp [swappedMatMulCircuit, size_matMulCircuit hα]
    simpa [prefixMatMulCircuit, hsw] using hsz
  · have hd := depth_parallelPrefixCircuit_le (swappedMatMulCircuit α) n
    have hsw : (swappedMatMulCircuit α).depth ≤ Nat.clog 2 α + 1 := by
      unfold swappedMatMulCircuit
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring, Nat.add_zero]
      exact depth_matMulCircuit_le hα
    exact hd.trans (Nat.mul_le_mul_left _ hsw)

end Papers.lipics_itcs_2022_32
