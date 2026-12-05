module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2211_01776.SymmetrySpace
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Circuit Symmetry Decision Problem (`SIMCIRC`) and Hardness

Formalizes Section 3 of Hans Zantema, *"Complexity of Simon's problem in classical sense"*
(`arXiv:2211.01776`).

Given a Boolean circuit `C` over the De Morgan basis (`Cslib.Circuits.Boolean.signature`) with `n`
inputs and one output, the decision problem `SIMCIRC` asks whether its Boolean function
`f : BitString n → Bool` has a nonzero symmetry vector `s ∈ V(f)`.

Following Zantema's construction, for any `C` on `n` inputs `p_1, …, p_n`, we construct the
circuit `F(C)` on `2n + 1` inputs `p, p_1, …, p_n, q_1, …, q_n`:
* `h(C)` replaces every input `p_i` in `C` by `p_i ∧ q_i`,
* `D = (⋀_i p_i) ∧ (⋀_i ¬q_i)`,
* `F(C) = (p ∨ (h(C) ⊕ D)) ∧ (¬p ∨ D)`.

## Main definitions

* `Papers.arxiv_2211_01776.SIMCIRC`: the single-output circuit symmetry decision problem.
* `Papers.arxiv_2211_01776.SIMCIRCMulti`: the `m`-output generalization (`m ≥ 1`).
* `Papers.arxiv_2211_01776.transformCircuit`: Zantema's circuit transformation `C ↦ F(C)`.
* `Papers.arxiv_2211_01776.transformCircuitMulti`: multi-output replication of `F(C)`.

## Main results

* `Papers.arxiv_2211_01776.thmcirc`: Theorem 1 of `arXiv:2211.01776` (`simonarx.tex:196-200`):
  `C` is unsatisfiable if and only if `F(C) ∈ SIMCIRC`.
* `Papers.arxiv_2211_01776.computableInPolyTime_transformCircuit`: `C ↦ F(C)` is computable in
  polynomial time with respect to `Cslib.Circuits.Boolean.encCircuit 1`.
* `Papers.arxiv_2211_01776.polyTimeReducible_circuitUNSAT_simcirc`: polynomial-time many-one
  reduction from `CircuitSATᶜ` (circuit unsatisfiability) to `SIMCIRC`.
* `Papers.arxiv_2211_01776.simcirc_coNPHard`, `Papers.arxiv_2211_01776.simcirc_compl_npHard`,
  `Papers.arxiv_2211_01776.simcirc_mem_P_imp_P_eq_NP`: `SIMCIRC` is `coNP`-hard under
  polynomial-time many-one reductions (hence `NP`-hard under Cook/Turing reductions: `SIMCIRC ∈ P`
  implies `P = NP`).
* `Papers.arxiv_2211_01776.simcircMulti_coNPHard`: multi-output hardness for every `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### The `SIMCIRC` decision problem -/

/-- The single-output circuit symmetry problem `SIMCIRC` (`simonarx.tex:180-182`):
circuits `C` with `n` inputs and one output whose Boolean function `f` satisfies
`∃ s ≠ 0, s ∈ V(f)`. -/
def SIMCIRC : Set (Σ n, Circuit signature n 1) :=
  {c | ∃ s : BitString c.1, s ≠ 0 ∧ s ∈ symmetrySet (fun x => c.2.eval interpretation x 0)}

/-- Membership characterization for `SIMCIRC`. -/
theorem mem_SIMCIRC_iff {c : Σ n, Circuit signature n 1} :
    c ∈ SIMCIRC ↔
      ∃ s : BitString c.1, s ≠ 0 ∧ s ∈ symmetrySet (fun x => c.2.eval interpretation x 0) :=
  Iff.rfl

/-- The `m`-output generalization of `SIMCIRC` (`simonarx.tex:227-229`). -/
def SIMCIRCMulti (m : ℕ) : Set (Σ n, Circuit signature n m) :=
  {c | ∃ s : BitString c.1, s ≠ 0 ∧ s ∈ symmetrySet (c.2.eval interpretation)}

/-- Membership characterization for `SIMCIRCMulti`. -/
theorem mem_SIMCIRCMulti_iff {m : ℕ} {c : Σ n, Circuit signature n m} :
    c ∈ SIMCIRCMulti m ↔
      ∃ s : BitString c.1, s ≠ 0 ∧ s ∈ symmetrySet (c.2.eval interpretation) :=
  Iff.rfl

/-! ### Construction of Zantema's circuit `F(C)` -/

/-- Block 1 of `F(C)`: `n` AND gates computing `p_i ∧ q_i` on inputs `0 = p`,
`1..n = p_i`, `n+1..2n = q_i`. -/
def andPQGates (n : ℕ) : List (Op × List ℕ) :=
  (List.range n).map fun i => (.and, [i + 1, n + 1 + i])

/-- Block 2 of `F(C)`: shifted copy of `C`'s gates reading wire `w + (2n + 1)` for every wire `w`,
so input `i` reads `p_i ∧ q_i` (wire `2n + 1 + i`) and gate `j` reads gate `j` of `h(C)`
(wire `3n + 1 + j`). -/
def shiftGates (n : ℕ) (gates : List (Op × List ℕ)) : List (Op × List ℕ) :=
  gates.map fun g => (g.1, g.2.map fun w => w + (2 * n + 1))

/-- Block 3 of `F(C)`: `n` NOT gates computing `¬q_i`. -/
def notQGates (n : ℕ) : List (Op × List ℕ) :=
  (List.range n).map fun i => (.not, [n + 1 + i])

/-- Block 4 of `F(C)`: `2n + 1` gates computing `D = (⋀_i p_i) ∧ (⋀_i ¬q_i)` starting from a
constant `true` gate at wire `4n + g + 1`. -/
def conjDGates (n g : ℕ) : List (Op × List ℕ) :=
  [(.const true, [])] ++
    ((List.range n).map fun i => (.and, [4 * n + g + 1 + i, i + 1])) ++
    ((List.range n).map fun i => (.and, [5 * n + g + 1 + i, 3 * n + g + 1 + i]))

/-- Block 5 of `F(C)`: 9 gates combining `wH = h(C)` and `wD = D` with input `0 = p` into
`F(C) = (p ∨ (h(C) ⊕ D)) ∧ (¬p ∨ D)`. -/
def combineGates (wH wD wBase : ℕ) : List (Op × List ℕ) :=
  [ (.not, [wH]),
    (.not, [wD]),
    (.and, [wH, wBase + 1]),
    (.and, [wBase, wD]),
    (.or, [wBase + 2, wBase + 3]),
    (.or, [0, wBase + 4]),
    (.not, [0]),
    (.or, [wBase + 6, wD]),
    (.and, [wBase + 5, wBase + 7]) ]

/-- Complete gate list of `F(C)` for a circuit with `n` inputs, gate list `gates`, and output
wire `out`. -/
def transformGates (n : ℕ) (gates : List (Op × List ℕ)) (out : ℕ) : List (Op × List ℕ) :=
  andPQGates n ++ shiftGates n gates ++ notQGates n ++
    conjDGates n gates.length ++
    combineGates (out + (2 * n + 1)) (6 * n + gates.length + 1) (6 * n + gates.length + 2)

/-- Complete raw code of `F(C)` (single output). -/
def transformCode (n : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  (transformGates n code.1 (code.2.headD 0), [6 * n + code.1.length + 10])

private theorem length_andPQGates (n : ℕ) : (andPQGates n).length = n := by
  simp [andPQGates]

private theorem length_shiftGates (n : ℕ) (gates : List (Op × List ℕ)) :
    (shiftGates n gates).length = gates.length := by
  simp [shiftGates]

private theorem length_notQGates (n : ℕ) : (notQGates n).length = n := by
  simp [notQGates]

private theorem length_conjDGates (n g : ℕ) : (conjDGates n g).length = 2 * n + 1 := by
  simp [conjDGates]
  omega

private theorem length_combineGates (wH wD wBase : ℕ) :
    (combineGates wH wD wBase).length = 9 := rfl

private theorem length_transformGates (n : ℕ) (gates : List (Op × List ℕ)) (out : ℕ) :
    (transformGates n gates out).length = 4 * n + gates.length + 10 := by
  simp only [transformGates, List.length_append, length_andPQGates, length_shiftGates,
    length_notQGates, length_conjDGates, length_combineGates]
  omega

private theorem isCodeFrom_andPQGates (n : ℕ) :
    Program.IsCodeFrom signature (2 * n + 1) 0 (andPQGates n) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  rw [length_andPQGates] at hj
  simp only [andPQGates, List.getElem_map, List.getElem_range, List.length_cons,
    List.length_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨trivial, by omega, by omega⟩

private theorem isCodeFrom_shiftGates {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) :
    Program.IsCodeFrom signature (2 * n + 1) n (shiftGates n gates) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  rw [length_shiftGates] at hj
  obtain ⟨harity, hbound⟩ := h.getElem j hj
  simp only [shiftGates, List.getElem_map, List.length_map]
  refine ⟨harity, fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have := hbound u hu
  omega

private theorem isCodeFrom_notQGates (n g : ℕ) :
    Program.IsCodeFrom signature (2 * n + 1) (n + g) (notQGates n) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  rw [length_notQGates] at hj
  simp only [notQGates, List.getElem_map, List.getElem_range, List.length_cons,
    List.length_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact ⟨trivial, by omega⟩

private theorem isCodeFrom_conjDGates (n g : ℕ) :
    Program.IsCodeFrom signature (2 * n + 1) (2 * n + g) (conjDGates n g) := by
  unfold conjDGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Program.IsCodeFrom]
  · refine Program.isCodeFrom_of_getElem fun j hj => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.length_cons, List.length_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, by omega, by omega⟩
  · refine Program.isCodeFrom_of_getElem fun j hj => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.getElem_map, List.getElem_range, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, by omega, by omega⟩

private theorem isCodeFrom_combineGates {n g wH wD : ℕ}
    (hwH : wH < 6 * n + g + 2) (hwD : wD < 6 * n + g + 2) :
    Program.IsCodeFrom signature (2 * n + 1) (4 * n + g + 1)
      (combineGates wH wD (6 * n + g + 2)) := by
  unfold combineGates
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
    ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega

/-- Well-formedness of `transformCode` for any valid single-output De Morgan circuit `c`. -/
theorem isSome_ofCode_transformCode (c : Σ n, Circuit signature n 1) :
    (Circuit.ofCode (2 * c.1 + 1) 1 (transformCode c.1 c.2.code) :
      Option (Circuit signature (2 * c.1 + 1) 1)).isSome := by
  have hvalid : Program.IsCodeFrom signature c.1 0 c.2.code.1 ∧
      c.2.code.2.length = 1 ∧ ∀ i ∈ c.2.code.2, i < c.1 + c.2.code.1.length := by
    rw [← Circuit.isSome_ofCode_iff, Circuit.ofCode_code]
    exact Option.isSome_some
  rw [Circuit.isSome_ofCode_iff]
  have hout : c.2.code.2.headD 0 < c.1 + c.2.code.1.length := by
    rcases hlist : c.2.code.2 with _ | ⟨o, os⟩
    · simp [hlist] at hvalid
    · exact hvalid.2.2 o (by simp [hlist])
  refine ⟨?_, rfl, ?_⟩
  · simp only [transformCode, transformGates]
    rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append,
      Program.isCodeFrom_append]
    refine ⟨⟨⟨⟨isCodeFrom_andPQGates c.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa only [Nat.zero_add, length_andPQGates] using isCodeFrom_shiftGates hvalid.1
    · simpa only [List.length_append, length_andPQGates, length_shiftGates, Nat.zero_add] using
        isCodeFrom_notQGates c.1 c.2.code.1.length
    · simpa only [List.length_append, length_andPQGates, length_shiftGates, length_notQGates,
        show c.1 + c.2.code.1.length + c.1 = 2 * c.1 + c.2.code.1.length by omega,
        Nat.zero_add] using isCodeFrom_conjDGates c.1 c.2.code.1.length
    · simpa only [List.length_append, length_andPQGates, length_shiftGates, length_notQGates,
        length_conjDGates,
        show 0 + (c.1 + c.2.code.1.length + c.1 + (2 * c.1 + 1)) =
          4 * c.1 + c.2.code.1.length + 1 by omega] using
        isCodeFrom_combineGates (n := c.1) (g := c.2.code.1.length)
          (wH := c.2.code.2.headD 0 + (2 * c.1 + 1))
          (wD := 6 * c.1 + c.2.code.1.length + 1) (by omega) (by omega)
  · simp only [transformCode, length_transformGates, List.mem_singleton, forall_eq]
    omega

/-- Underlying `2n + 1`-input circuit of Zantema's transformation `F(C)`. -/
def transformCircuitBody (c : Σ n, Circuit signature n 1) : Circuit signature (2 * c.1 + 1) 1 :=
  (Circuit.ofCode (2 * c.1 + 1) 1 (transformCode c.1 c.2.code)).get
    (isSome_ofCode_transformCode c)

/-- Zantema's circuit transformation `C ↦ F(C)` (`simonarx.tex:184-189`), mapping a single-output
circuit on `n` inputs to a single-output circuit on `2n + 1` inputs. -/
abbrev transformCircuit (c : Σ n, Circuit signature n 1) : Σ n, Circuit signature n 1 :=
  ⟨2 * c.1 + 1, transformCircuitBody c⟩

private theorem code_transformCircuit (c : Σ n, Circuit signature n 1) :
    (transformCircuit c).2.code = transformCode c.1 c.2.code :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-! ### Semantic evaluation of `F(C)` -/

/-- Extract the `p` coordinate from a `2n + 1`-bit assignment. -/
@[expose] def getP {n : ℕ} (x : BitString (2 * n + 1)) : Bool :=
  x ⟨0, by omega⟩

/-- Extract the `p_i` coordinates (`i = 0, …, n - 1`) from a `2n + 1`-bit assignment. -/
@[expose] def getPVec {n : ℕ} (x : BitString (2 * n + 1)) : BitString n :=
  fun i => x ⟨i.val + 1, by omega⟩

/-- Extract the `q_i` coordinates (`i = 0, …, n - 1`) from a `2n + 1`-bit assignment. -/
@[expose] def getQVec {n : ℕ} (x : BitString (2 * n + 1)) : BitString n :=
  fun i => x ⟨n + 1 + i.val, by omega⟩

/-- Construct a `2n + 1`-bit assignment from `(p, pVec, qVec)`. -/
@[expose] def mkInput {n : ℕ} (p : Bool) (pVec qVec : BitString n) : BitString (2 * n + 1) :=
  fun idx =>
    if h0 : idx.val = 0 then p
    else if h1 : idx.val ≤ n then pVec ⟨idx.val - 1, by omega⟩
    else qVec ⟨idx.val - (n + 1), by omega⟩

@[simp]
theorem getP_mkInput {n : ℕ} (p : Bool) (pVec qVec : BitString n) :
    getP (mkInput p pVec qVec) = p := by
  simp [getP, mkInput]

@[simp]
theorem getPVec_mkInput {n : ℕ} (p : Bool) (pVec qVec : BitString n) :
    getPVec (mkInput p pVec qVec) = pVec := by
  ext i
  simp only [getPVec, mkInput, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    show i.val + 1 ≤ n by omega, Nat.add_sub_cancel]

@[simp]
theorem getQVec_mkInput {n : ℕ} (p : Bool) (pVec qVec : BitString n) :
    getQVec (mkInput p pVec qVec) = qVec := by
  ext i
  simp only [getQVec, mkInput]
  have h2 : ¬ (n + 1 + i.val ≤ n) := by omega
  simp [h2]

theorem mkInput_get {n : ℕ} (x : BitString (2 * n + 1)) :
    mkInput (getP x) (getPVec x) (getQVec x) = x := by
  ext idx
  simp only [mkInput, getP, getPVec, getQVec]
  split_ifs with h0 h1
  · congr 1; exact Fin.ext h0.symm
  · congr 1; exact Fin.ext (show idx.val - 1 + 1 = idx.val by omega)
  · congr 1; exact Fin.ext (show n + 1 + (idx.val - (n + 1)) = idx.val by omega)

theorem getP_add {n : ℕ} (x s : BitString (2 * n + 1)) :
    getP (x + s) = xor (getP x) (getP s) := by
  simp [getP, Pi.add_apply, Bool.add_eq_xor]

theorem getPVec_add {n : ℕ} (x s : BitString (2 * n + 1)) :
    getPVec (x + s) = getPVec x + getPVec s := by
  ext i
  simp [getPVec, Pi.add_apply]

theorem getQVec_add {n : ℕ} (x s : BitString (2 * n + 1)) :
    getQVec (x + s) = getQVec x + getQVec s := by
  ext i
  simp [getQVec, Pi.add_apply]

/-- Semantic definition of `D(x) = (⋀_i p_i) ∧ (⋀_i ¬q_i)`. -/
@[expose] def evalD {n : ℕ} (x : BitString (2 * n + 1)) : Bool :=
  decide (∀ i : Fin n, getPVec x i = true ∧ getQVec x i = false)

/-- Semantic definition of `h(C)(x) = C(p_1 ∧ q_1, …, p_n ∧ q_n)`. -/
@[expose] def evalH (c : Σ n, Circuit signature n 1) (x : BitString (2 * c.1 + 1)) : Bool :=
  c.2.eval interpretation (fun i => getPVec x i && getQVec x i) 0

/-- Semantic evaluation of `F(C)`. -/
@[expose] def evalF (c : Σ n, Circuit signature n 1) (x : BitString (2 * c.1 + 1)) : Bool :=
  (getP x || xor (evalH c x) (evalD x)) && (!getP x || evalD x)

/-- `D(x) = true` if and only if every `p_i = true` and every `q_i = false`. -/
theorem evalD_eq_true_iff {n : ℕ} (x : BitString (2 * n + 1)) :
    evalD x = true ↔ ∀ i : Fin n, getPVec x i = true ∧ getQVec x i = false := by
  simp [evalD]

private theorem interpretation_const (b : Bool) (x : Fin 0 → Bool) :
    interpretation (.const b) x = b := rfl

private theorem interpretation_not (x : Fin 1 → Bool) :
    interpretation .not x = !x 0 := rfl

private theorem interpretation_and (x : Fin 2 → Bool) :
    interpretation .and x = (x 0 && x 1) := rfl

private theorem interpretation_or (x : Fin 2 → Bool) :
    interpretation .or x = (x 0 || x 1) := rfl

private theorem evalCode_andPQGates {n : ℕ} (x : BitString (2 * n + 1)) :
    evalCode interpretation false (List.ofFn x) (andPQGates n) =
      List.ofFn x ++ List.ofFn (fun i : Fin n => getPVec x i && getQVec x i) := by
  have hstep : ∀ k (hk : k ≤ n),
      evalCode interpretation false (List.ofFn x)
        ((List.range k).map fun i => (Op.and, [i + 1, n + 1 + i])) =
      List.ofFn x ++ (List.range k).map fun i =>
        if h : i < n then x ⟨i + 1, by omega⟩ && x ⟨n + 1 + i, by omega⟩ else false := by
    intro k hk
    induction k with
    | zero => simp [evalCode]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
        ih (by omega), List.map_append, List.map_singleton, List.append_assoc]
      congr 1
      have h1 : k + 1 < (List.ofFn x).length := by simp; omega
      have h2 : n + 1 + k < (List.ofFn x).length := by simp; omega
      simp only [interpretation_and, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim_some, List.getD_append _ _ _ _ h1,
        List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
        List.getElem_ofFn, show k < n by omega, ↓reduceDIte]
  rw [andPQGates, hstep n le_rfl]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.length_ofFn] at hi'
  simp [getPVec, getQVec, hi']

private theorem evalCode_shiftGates_aux {n : ℕ} (P : List Bool) (hP : P.length = 2 * n + 1)
    (y : BitString n) (gates : List (Op × List ℕ))
    (hvalid : Program.IsCodeFrom signature n 0 gates) :
    evalCode interpretation false (P ++ List.ofFn y) (shiftGates n gates) =
      P ++ evalCode interpretation false (List.ofFn y) gates := by
  suffices h : ∀ k (gs : List (Op × List ℕ)),
      Program.IsCodeFrom signature n k gs →
      ∀ (V : List Bool), V.length = n + k →
        evalCode interpretation false (P ++ V) (shiftGates n gs) =
          P ++ evalCode interpretation false V gs by
    exact h 0 gates hvalid (List.ofFn y) (by simp)
  intro k gs hgs
  induction gs generalizing k with
  | nil => intro V _; rfl
  | cons g gs ih =>
    intro V hV
    have hgs' : (g.2.length = signature.Arity g.1 ∧ ∀ i ∈ g.2, i < n + k) ∧
        Program.IsCodeFrom signature n (k + 1) gs :=
      (Program.isCodeFrom_cons (σ := signature) (n := n) k g gs).mp hgs
    simp only [shiftGates, List.map_cons, evalCode, List.foldl_cons]
    have hstep : evalCodeStep interpretation false (P ++ V,
        (g.1, g.2.map fun w => w + (2 * n + 1))) =
        P ++ evalCodeStep interpretation false (V, g) := by
      simp only [evalCodeStep, List.append_assoc]
      congr 4
      funext a
      rcases ha : g.2[a.val]? with _ | w
      · simp only [List.getElem?_map, ha, Option.map_none, Option.elim_none]
      · simp only [List.getElem?_map, ha, Option.map_some, Option.elim_some]
        have hw : w < n + k := hgs'.1.2 w (List.mem_of_getElem? ha)
        rw [List.getD_append_right _ _ _ _ (by omega), hP,
          show w + (2 * n + 1) - (2 * n + 1) = w by omega]
    rw [hstep]
    exact ih (k + 1) hgs'.2
      (V ++ [interpretation g.1 fun a => g.2[a.val]?.elim false (V.getD · false)])
      (by simp [hV]; omega)

private theorem evalCode_notQGates {n : ℕ} (x : BitString (2 * n + 1)) (R : List Bool) :
    evalCode interpretation false (List.ofFn x ++ R) (notQGates n) =
      (List.ofFn x ++ R) ++ List.ofFn (fun i : Fin n => !getQVec x i) := by
  have hstep : ∀ k (hk : k ≤ n),
      evalCode interpretation false (List.ofFn x ++ R)
        ((List.range k).map fun i => (Op.not, [n + 1 + i])) =
      (List.ofFn x ++ R) ++ (List.range k).map fun i =>
        if h : i < n then !(x ⟨n + 1 + i, by omega⟩) else false := by
    intro k hk
    induction k with
    | zero => simp [evalCode]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
        ih (by omega), List.map_append, List.map_singleton, List.append_assoc]
      congr 1
      have h1 : n + 1 + k < (List.ofFn x).length := by simp; omega
      have h2 : n + 1 + k < (List.ofFn x ++ R).length := by simp; omega
      simp only [interpretation_not, Fin.val_zero, List.getElem?_cons_zero, Option.elim_some,
        List.getD_append _ _ _ _ h2, List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1,
        List.getElem_ofFn, show k < n by omega, ↓reduceDIte]
  rw [notQGates, hstep n le_rfl]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.length_ofFn] at hi'
  simp [getQVec, hi']

private theorem evalCode_conjAndRange {n : ℕ} (V : List Bool) (base : ℕ) (init : Bool)
    (src : ℕ → ℕ) (val : ℕ → Bool)
    (hV : V.length = base + 1)
    (hinit : V.getD base false = init)
    (hsrc : ∀ i < n, V.getD (src i) false = val i)
    (hsrc_lt : ∀ i < n, src i < base) :
    ∀ k ≤ n,
      (evalCode interpretation false V
        ((List.range k).map fun i => (Op.and, [base + i, src i]))).length = base + k + 1 ∧
      ∀ j ≤ k,
        (evalCode interpretation false V
          ((List.range k).map fun i => (Op.and, [base + i, src i]))).getD (base + j) false =
          (init && decide (∀ i < j, val i = true)) ∧
        ∀ i < n,
          (evalCode interpretation false V
            ((List.range k).map fun i => (Op.and, [base + i, src i]))).getD (src i) false =
            val i := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simpa [evalCode] using hV, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨by simpa [evalCode] using hinit, fun i hi => by simpa [evalCode] using hsrc i hi⟩
  | succ k ih =>
    obtain ⟨hlen, hinv⟩ := ih (by omega)
    set W := evalCode interpretation false V
      ((List.range k).map fun i => (Op.and, [base + i, src i]))
    have hstep : evalCode interpretation false V
        ((List.range (k + 1)).map fun i => (Op.and, [base + i, src i])) =
        W ++ [W.getD (base + k) false && W.getD (src k) false] := by
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append]
      simp [W, evalCode, evalCodeStep, interpretation_and]
    rw [hstep]
    refine ⟨by simp [hlen]; omega, fun j hj => ?_⟩
    have hprev := hinv k le_rfl
    have hWk : W.getD (base + k) false = (init && decide (∀ i < k, val i = true)) := hprev.1
    have hWsrc : W.getD (src k) false = val k := hprev.2 k (by omega)
    refine ⟨?_, fun i hi => ?_⟩
    · by_cases hjk : j ≤ k
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact (hinv j hjk).1
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        rw [show base + (k + 1) = W.length by omega,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        simp only [List.getD_cons_zero, hWk, hWsrc]
        rw [Bool.and_assoc]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact h1 i hlt
          · exact h2
        · intro h
          exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
    · rw [List.getD_append _ _ _ _ (by have := hsrc_lt i hi; omega)]
      exact hprev.2 i hi

/-- Core evaluation theorem: `transformCircuit c` evaluates identically to `evalF c`. -/
theorem eval_transformCircuit (c : Σ n, Circuit signature n 1) (x : BitString (2 * c.1 + 1)) :
    (transformCircuit c).2.eval interpretation x 0 = evalF c x := by
  rcases c with ⟨n, circ⟩
  dsimp only at x ⊢
  let c : Σ n, Circuit signature n 1 := ⟨n, circ⟩
  change (transformCircuit c).2.eval interpretation x 0 = evalF c x
  set g := circ.code.1.length
  have hvalid : Program.IsCodeFrom signature n 0 circ.code.1 ∧
      circ.code.2.length = 1 ∧ ∀ i ∈ circ.code.2, i < n + g := by
    rw [← Circuit.isSome_ofCode_iff, Circuit.ofCode_code]
    exact Option.isSome_some
  have hcode : (transformCircuit c).2.code = transformCode n circ.code :=
    code_transformCircuit c
  have hout : ((transformCircuit c).2.outputs 0).toNat = 6 * n + g + 10 := by
    have h := congrArg (fun p => p.2.headD 0) hcode
    simpa only [Circuit.code, transformCode, List.ofFn_succ, List.ofFn_zero,
      List.headD_cons, g, Program.length_code] using h
  have hgates : (transformCircuit c).2.code.1 =
      transformGates n circ.code.1 (circ.code.2.headD 0) := by
    rw [hcode]; rfl
  rw [Circuit.eval_eq_evalOutput, hout, hgates, evalOutput, transformGates]
  -- Evaluate Blocks 1, 2, 3
  set y : BitString n := fun i => getPVec x i && getQVec x i
  have hB12 : evalCode interpretation false (List.ofFn x)
      (andPQGates n ++ shiftGates n circ.code.1) =
      List.ofFn x ++ evalCode interpretation false (List.ofFn y) circ.code.1 := by
    rw [evalCode_append, evalCode_andPQGates]
    exact evalCode_shiftGates_aux (List.ofFn x) (by simp) y circ.code.1 hvalid.1
  set R := evalCode interpretation false (List.ofFn y) circ.code.1
  have hlenH : R.length = n + g := by
    rw [length_evalCode, List.length_ofFn]
  set B3 := (List.ofFn x ++ R) ++ List.ofFn (fun i : Fin n => !getQVec x i)
  have hB123 : evalCode interpretation false (List.ofFn x)
      (andPQGates n ++ shiftGates n circ.code.1 ++ notQGates n) = B3 := by
    rw [evalCode_append, hB12, evalCode_notQGates]
  have hlenB3 : B3.length = 4 * n + g + 1 := by
    simp only [B3, List.length_append, List.length_ofFn, hlenH]; omega
  -- Evaluate Block 4 (`conjDGates`)
  set V0 := B3 ++ [true]
  have hlenV0 : V0.length = (4 * n + g + 1) + 1 := by simp [V0, hlenB3]
  have hV0_last : V0.getD (4 * n + g + 1) false = true := by
    rw [show 4 * n + g + 1 = B3.length from hlenB3.symm,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have hV0_p : ∀ (i : ℕ) (hi : i < n), V0.getD (i + 1) false = getPVec x ⟨i, hi⟩ := by
    intro i hi
    have h1 : i + 1 < (List.ofFn x).length := by simp; omega
    simp only [V0, B3, List.append_assoc]
    rw [List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1]
    simp [getPVec]
  have hV0_nq : ∀ (i : ℕ) (hi : i < n),
      V0.getD (3 * n + g + 1 + i) false = !getQVec x ⟨i, hi⟩ := by
    intro i hi
    have h1 : 3 * n + g + 1 + i < B3.length := by omega
    rw [List.getD_append _ _ _ _ h1]
    have hlen1 : (List.ofFn x ++ R).length = 3 * n + g + 1 := by
      simp only [List.length_append, List.length_ofFn, hlenH]; omega
    change ((List.ofFn x ++ R) ++ List.ofFn (fun i : Fin n => !getQVec x i)).getD
        (3 * n + g + 1 + i) false = !getQVec x ⟨i, hi⟩
    rw [List.getD_append_right _ _ _ _ (by omega), hlen1,
      show 3 * n + g + 1 + i - (3 * n + g + 1) = i by omega,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have hPart1 := evalCode_conjAndRange (n := n) V0 (4 * n + g + 1) true (fun i => i + 1)
    (fun i => if h : i < n then getPVec x ⟨i, h⟩ else false) hlenV0 hV0_last
    (fun i hi => by rw [dite_eq_left hi]; exact hV0_p i hi) (fun i hi => by omega) n le_rfl
  set V1 := evalCode interpretation false V0
    ((List.range n).map fun i => (Op.and, [4 * n + g + 1 + i, i + 1]))
  have hlenV1 : V1.length = (5 * n + g + 1) + 1 := by
    have := hPart1.1; omega
  have hV1_last : V1.getD (5 * n + g + 1) false =
      decide (∀ i < n, (if h : i < n then getPVec x ⟨i, h⟩ else false) = true) := by
    have := (hPart1.2 n le_rfl).1
    simpa only [show 4 * n + g + 1 + n = 5 * n + g + 1 by omega, Bool.true_and] using this
  have hV1_nq : ∀ (i : ℕ) (hi : i < n),
      V1.getD (3 * n + g + 1 + i) false = !getQVec x ⟨i, hi⟩ := by
    intro i hi
    have h1 : 3 * n + g + 1 + i < V0.length := by omega
    have hpref : V0 <+: V1 := prefix_evalCode _ _ _ _
    rw [List.getD_eq_getElem _ _ (by omega), ← hpref.getElem h1,
      ← List.getD_eq_getElem _ _ h1, hV0_nq i hi]
  have hPart2 := evalCode_conjAndRange (n := n) V1 (5 * n + g + 1)
    (decide (∀ i < n, (if h : i < n then getPVec x ⟨i, h⟩ else false) = true))
    (fun i => 3 * n + g + 1 + i)
    (fun i => if h : i < n then !getQVec x ⟨i, h⟩ else false) hlenV1 hV1_last
    (fun i hi => by rw [dite_eq_left hi]; exact hV1_nq i hi) (fun i hi => by omega) n le_rfl
  set V2 := evalCode interpretation false V1
    ((List.range n).map fun i => (Op.and, [5 * n + g + 1 + i, 3 * n + g + 1 + i]))
  have hB1234 : evalCode interpretation false (List.ofFn x)
      (andPQGates n ++ shiftGates n circ.code.1 ++ notQGates n ++ conjDGates n g) = V2 := by
    rw [evalCode_append, hB123]
    unfold conjDGates
    rw [evalCode_append, evalCode_append]
    have hconst : evalCode interpretation false B3 [(.const true, [])] = V0 := by
      simp [V0, evalCode, evalCodeStep, interpretation_const]
    rw [hconst]
  have hlenV2 : V2.length = 6 * n + g + 2 := by
    have := hPart2.1; omega
  have hV2_D : V2.getD (6 * n + g + 1) false = evalD x := by
    have hD := (hPart2.2 n le_rfl).1
    rw [show 5 * n + g + 1 + n = 6 * n + g + 1 by omega] at hD
    rw [hD, evalD, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hp, hq⟩ i
      have h1 := hp i.val i.isLt
      have h2 := hq i.val i.isLt
      rw [dite_eq_left i.isLt] at h1 h2
      exact ⟨h1, by simpa using h2⟩
    · intro hall
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [dite_eq_left hi]; exact (hall ⟨i, hi⟩).1
      · rw [dite_eq_left hi]; simp [(hall ⟨i, hi⟩).2]
  have hV0_pref_V2 : V0 <+: V2 :=
    (prefix_evalCode _ _ _ _).trans (prefix_evalCode _ _ _ _)
  have hB3_pref_V2 : B3 <+: V2 := (List.prefix_append _ _).trans hV0_pref_V2
  have hx_pref_V2 : List.ofFn x <+: V2 :=
    ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hB3_pref_V2
  have hV2_p : V2.getD 0 false = getP x := by
    have h0 : 0 < (List.ofFn x).length := by simp
    rw [List.getD_eq_getElem _ _ (by omega), ← hx_pref_V2.getElem h0]
    simp [getP]
  have hV2_H : V2.getD (circ.code.2.headD 0 + (2 * n + 1)) false = evalH c x := by
    have hidx : circ.code.2.headD 0 < n + g := by
      rcases hlist : circ.code.2 with _ | ⟨o, os⟩
      · simp [hlist] at hvalid
      · exact hvalid.2.2 o (by simp [hlist])
    have h1 : circ.code.2.headD 0 + (2 * n + 1) < (List.ofFn x ++ R).length := by
      simp only [List.length_append, List.length_ofFn, hlenH]; omega
    have h2 : circ.code.2.headD 0 + (2 * n + 1) < V2.length := by omega
    have hpref : List.ofFn x ++ R <+: V2 := (List.prefix_append _ _).trans hB3_pref_V2
    rw [List.getD_eq_getElem _ _ h2, ← hpref.getElem h1, ← List.getD_eq_getElem _ _ h1]
    rw [List.getD_append_right (List.ofFn x) R false _ (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn, Nat.add_sub_cancel]
    have heval := circ.eval_eq_evalOutput y 0
    rw [evalOutput] at heval
    have hout0 : (circ.outputs 0).toNat = circ.code.2.headD 0 := by
      simp [Circuit.code]
    rw [← hout0]
    exact heval.symm
  -- Evaluate Block 5 (`combineGates`)
  rw [evalCode_append]
  change (evalCode interpretation false
      (evalCode interpretation false (List.ofFn x)
        (andPQGates n ++ shiftGates n circ.code.1 ++ notQGates n ++ conjDGates n g))
      (combineGates (circ.code.2.headD 0 + (2 * n + 1)) (6 * n + g + 1) (6 * n + g + 2))).getD
      (6 * n + g + 10) false = evalF c x
  rw [hB1234]
  simp only [combineGates, evalCode, evalCodeStep, interpretation_not, interpretation_and,
    interpretation_or, evalF, List.foldl_cons,
    List.foldl_nil, List.append_assoc, List.cons_append, List.nil_append,
    Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
  have hidx_wH : circ.code.2.headD 0 + (2 * n + 1) < V2.length := by
    have : circ.code.2.headD 0 < n + g := by
      rcases hlist : circ.code.2 with _ | ⟨o, os⟩
      · simp [hlist] at hvalid
      · exact hvalid.2.2 o (by simp [hlist])
    omega
  have hidx_wD : 6 * n + g + 1 < V2.length := by omega
  have hidx_0 : 0 < V2.length := by omega
  simp only [show 6 * n + g + 2 = V2.length by omega,
    show 6 * n + g + 10 = V2.length + 8 by omega]
  simp only [List.getD_append _ _ _ _ hidx_wH, List.getD_append _ _ _ _ hidx_wD,
    List.getD_append _ _ _ _ hidx_0,
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length from le_rfl),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 1 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 2 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 3 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 4 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 5 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 6 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 7 from by omega),
    List.getD_append_right _ _ _ _ (show V2.length ≤ V2.length + 8 from by omega),
    Nat.sub_self, Nat.add_sub_cancel_left,
    List.getD_cons_zero, List.getD_cons_succ, hV2_p, hV2_D, hV2_H]
  cases evalH c x <;> cases evalD x <;> cases getP x <;> rfl

/-! ### Theorem 1 (`thmcirc`, `simonarx.tex:196-200`) -/

/-- **Theorem 1 (`thmcirc`, `simonarx.tex:196-200`)**: A single-output De Morgan circuit `C` on
`n` inputs is unsatisfiable if and only if `F(C)` has a nonzero symmetry vector
(`F(C) ∈ SIMCIRC`). -/
theorem thmcirc (c : Σ n, Circuit signature n 1) :
    c ∉ CircuitSAT ↔ transformCircuit c ∈ SIMCIRC := by
  have heval : ∀ x : BitString (2 * c.1 + 1),
      (transformCircuit c).2.eval interpretation x 0 = evalF c x :=
    eval_transformCircuit c
  simp only [mem_CircuitSAT, mem_SIMCIRC_iff, mem_symmetrySet_iff, not_exists]
  change (∀ x : BitString c.1, c.2.eval interpretation x 0 ≠ true) ↔
    ∃ s : BitString (2 * c.1 + 1), s ≠ 0 ∧ ∀ x,
      (transformCircuit c).2.eval interpretation (x + s) 0 =
        (transformCircuit c).2.eval interpretation x 0
  simp only [heval]
  constructor
  · -- Only if: assume C is unsatisfiable; take s = (1, 0, …, 0) (flipping only p).
    intro hunsat
    refine ⟨mkInput true 0 0, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [mkInput] at this
    · intro x
      have hH : ∀ z, evalH c z = false := fun z =>
        Bool.eq_false_iff.mpr (hunsat (fun i => getPVec z i && getQVec z i))
      have hp : getP (x + mkInput true 0 0) = !getP x := by
        rw [getP_add, getP_mkInput]; cases getP x <;> rfl
      have hD : evalD (x + mkInput true 0 0) = evalD x := by
        simp [evalD, getPVec_add, getQVec_add]
      simp only [evalF, hH, hp, hD, Bool.false_xor]
      cases getP x <;> cases evalD x <;> rfl
  · -- If: assume s ≠ 0 with s ∈ V(F(C)).
    rintro ⟨s, hs0, hs⟩
    by_cases hsp : getP s = true
    · -- Case (2): s_p = true.
      have hrel : ∀ pVec qVec : BitString c.1,
          evalH c (mkInput false pVec qVec) =
            xor (evalD (mkInput false pVec qVec))
              (evalD (mkInput false pVec qVec + s)) := by
        intro pVec qVec
        have h1 := hs (mkInput false pVec qVec)
        have hpx : getP (mkInput false pVec qVec) = false := getP_mkInput ..
        have hpxs : getP (mkInput false pVec qVec + s) = true := by
          rw [getP_add, hpx, hsp]; rfl
        simp only [evalF, hpx, hpxs, Bool.false_or, Bool.not_false, Bool.true_or,
          Bool.and_true, Bool.not_true, Bool.true_and] at h1
        cases hH : evalH c (mkInput false pVec qVec) <;>
          cases hD1 : evalD (mkInput false pVec qVec) <;>
          cases hD2 : evalD (mkInput false pVec qVec + s) <;>
          simp_all
      intro a ha
      set x₀ : BitString (2 * c.1 + 1) := mkInput false a (fun _ => true)
      have hx₀_H : evalH c x₀ = true := by
        simpa [evalH, x₀] using ha
      have hx₀_xor : xor (evalD x₀) (evalD (x₀ + s)) = true := by
        rw [← hrel a (fun _ => true)]; exact hx₀_H
      have hex : ∃ pVec qVec : BitString c.1,
          evalD (mkInput false pVec qVec) = true ∧
          evalD (mkInput false pVec qVec + s) = false ∧
          evalH c (mkInput false pVec qVec) = true := by
        cases hD0 : evalD x₀
        · have hD1 : evalD (x₀ + s) = true := by
            rw [hD0] at hx₀_xor; simpa using hx₀_xor
          set p' := getPVec (x₀ + s)
          set q' := getQVec (x₀ + s)
          have h1 : evalD (mkInput false p' q' + s) = evalD x₀ := by
            rw [evalD, evalD]
            refine decide_eq_decide.mpr (forall_congr' fun i => ?_)
            simp only [p', q', getPVec_add, getQVec_add, getPVec_mkInput, getQVec_mkInput,
              Pi.add_apply, Bool.add_eq_xor]
            cases getPVec x₀ i <;> cases getPVec s i <;> cases getQVec x₀ i <;>
              cases getQVec s i <;> decide
          refine ⟨p', q', ?_, ?_, ?_⟩
          · simpa [evalD, p', q'] using hD1
          · rw [h1, hD0]
          · rw [hrel p' q']
            have h1' : evalD (mkInput false p' q') = true := by simpa [evalD, p', q'] using hD1
            have h2 : evalD (mkInput false p' q' + s) = false := by rw [h1, hD0]
            rw [h1', h2]; rfl
        · have hD1 : evalD (x₀ + s) = false := by
            rw [hD0] at hx₀_xor; cases h : evalD (x₀ + s) <;> simp_all
          exact ⟨a, fun _ => true, hD0, hD1, hx₀_H⟩
      obtain ⟨pVec, qVec, hDx, hDxs, hHx⟩ := hex
      rcases Nat.eq_zero_or_pos c.1 with hn0 | hn_pos
      · have htrue : ∀ z : BitString (2 * c.1 + 1), evalD z = true := fun z => by
          rw [evalD_eq_true_iff]; intro i; exact absurd (i.isLt.trans_eq hn0) (Nat.not_lt_zero _)
        rw [htrue] at hDxs; exact Bool.noConfusion hDxs
      · have hxpq : ∀ i : Fin c.1, pVec i = true ∧ qVec i = false := by
          have := (evalD_eq_true_iff _).mp hDx
          simpa using this
        let i0 : Fin c.1 := ⟨0, hn_pos⟩
        let p' : BitString c.1 := Function.update pVec i0 false
        let q' : BitString c.1 := Function.update qVec i0 false
        let q'' : BitString c.1 := Function.update qVec i0 true
        have hH' : evalH c (mkInput false p' q') = true := by
          have : (fun i => getPVec (mkInput false p' q') i && getQVec (mkInput false p' q') i) =
              (fun i => getPVec (mkInput false pVec qVec) i &&
                getQVec (mkInput false pVec qVec) i) := by
            ext i; simp only [getPVec_mkInput, getQVec_mkInput, p', q']
            by_cases hi : i = i0
            · subst hi; simp [(hxpq i0).2]
            · simp [Function.update, hi]
          rw [evalH, this]; exact hHx
        have hH'' : evalH c (mkInput false p' q'') = true := by
          have : (fun i => getPVec (mkInput false p' q'') i && getQVec (mkInput false p' q'') i) =
              (fun i => getPVec (mkInput false pVec qVec) i &&
                getQVec (mkInput false pVec qVec) i) := by
            ext i; simp only [getPVec_mkInput, getQVec_mkInput, p', q'']
            by_cases hi : i = i0
            · subst hi; simp [(hxpq i0).2]
            · simp [Function.update, hi]
          rw [evalH, this]; exact hHx
        have hD' : evalD (mkInput false p' q') = false := by
          rw [Bool.eq_false_iff]
          intro h; have := ((evalD_eq_true_iff _).mp h i0).1; simp [p'] at this
        have hD'' : evalD (mkInput false p' q'') = false := by
          rw [Bool.eq_false_iff]
          intro h; have := ((evalD_eq_true_iff _).mp h i0).1; simp [p'] at this
        have hDs' : evalD (mkInput false p' q' + s) = true := by
          have := hrel p' q'; rw [hH', hD'] at this; simpa using this.symm
        have hDs'' : evalD (mkInput false p' q'' + s) = true := by
          have := hrel p' q''; rw [hH'', hD''] at this; simpa using this.symm
        have hq1 := ((evalD_eq_true_iff _).mp hDs' i0).2
        have hq2 := ((evalD_eq_true_iff _).mp hDs'' i0).2
        simp only [getQVec_add, getQVec_mkInput, Pi.add_apply, Bool.add_eq_xor, q', q'',
          Function.update_self] at hq1 hq2
        cases hsi : getQVec s i0 <;> simp_all
    · -- Case (1): s_p = false.
      have hsp0 : getP s = false := Bool.eq_false_iff.mpr hsp
      exfalso
      have hDsym : ∀ pVec qVec : BitString c.1,
          evalD (mkInput true pVec qVec) = evalD (mkInput true pVec qVec + s) := by
        intro pVec qVec
        have h1 := hs (mkInput true pVec qVec)
        have hpx : getP (mkInput true pVec qVec) = true := getP_mkInput ..
        have hpxs : getP (mkInput true pVec qVec + s) = true := by
          rw [getP_add, hpx, hsp0]; rfl
        simpa only [evalF, hpx, hpxs, Bool.true_or, Bool.not_true, Bool.false_or,
          Bool.true_and] using h1.symm
      have hDuniq := hDsym (fun _ => true) (fun _ => false)
      have hDtrue : evalD (mkInput (n := c.1) true (fun _ => true) (fun _ => false)) = true := by
        rw [evalD_eq_true_iff]; intro i; simp
      rw [hDtrue, eq_comm, evalD_eq_true_iff] at hDuniq
      apply hs0
      rw [← mkInput_get s]
      ext idx
      simp only [mkInput, hsp0, Pi.zero_apply, Bool.zero_eq_false]
      split_ifs with h0 h1
      · rfl
      · let i : Fin c.1 := ⟨idx.val - 1, by omega⟩
        have hi := (hDuniq i).1
        simp only [getPVec_add, getPVec_mkInput, Pi.add_apply, Bool.add_eq_xor] at hi
        cases h : getPVec s i <;> simp_all [i]
      · let i : Fin c.1 := ⟨idx.val - (c.1 + 1), by omega⟩
        have hi := (hDuniq i).2
        simp only [getQVec_add, getQVec_mkInput, Pi.add_apply, Bool.add_eq_xor] at hi
        cases h : getQVec s i <;> simp_all [i]

/-! ### Polynomial-time computability of `transformCircuit` and `coNP`-hardness -/

private theorem computableInPolyTime_andPQGates :
    ComputableInPolyTime andPQGates encUnary (encList encGate) := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ => (Op.and, [p.2 + 1, p.1 + 1 + p.2]))
      (encPair encUnary encUnary) encGate := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encPair encUnary encUnary) encNat :=
      unary_to_binary.comp (unary_add' (snd _ _) (const 1))
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1 + p.2)
        (encPair encUnary encUnary) encNat :=
      unary_to_binary.comp (unary_add' (unary_add' (fst _ _) (const 1)) (snd _ _))
    exact (const Op.and).prod (cons' h1 (cons' h2 (const [])))
  exact mapWith hstep id' hrange

private theorem computableInPolyTime_shiftGates :
    ComputableInPolyTime (fun p : ℕ × List (Op × List ℕ) => shiftGates p.1 p.2)
      (encPair encUnary (encList encGate)) (encList encGate) := by
  have hshift : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + (2 * p.1 + 1))
      (encPair encUnary encNat) encNat := by
    have h2n1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 1)
        (encPair encUnary encNat) encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const 2) (fst _ _)) (const 1))
    exact binary_add' (snd encUnary encNat) h2n1
  have hgate : ComputableInPolyTime
      (fun p : ℕ × (Op × List ℕ) => (p.2.1, p.2.2.map fun w => w + (2 * p.1 + 1)))
      (encPair encUnary encGate) encGate := by
    have hfst : ComputableInPolyTime (fun p : ℕ × (Op × List ℕ) => p.2.1)
        (encPair encUnary encGate) encOp := (snd encUnary encGate).fst'
    have hsnd : ComputableInPolyTime
        (fun p : ℕ × (Op × List ℕ) => p.2.2.map fun w => w + (2 * p.1 + 1))
        (encPair encUnary encGate) (encList encNat) :=
      mapWith hshift (fst encUnary encGate) (snd encUnary encGate).snd'
    exact hfst.prod hsnd
  exact mapWith hgate (fst encUnary (encList encGate)) (snd encUnary (encList encGate))

private theorem computableInPolyTime_notQGates :
    ComputableInPolyTime notQGates encUnary (encList encGate) := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => (Op.not, [p.1 + 1 + p.2]))
      (encPair encUnary encUnary) encGate := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1 + p.2)
        (encPair encUnary encUnary) encNat :=
      unary_to_binary.comp (unary_add' (unary_add' (fst _ _) (const 1)) (snd _ _))
    exact (const Op.not).prod (cons' h1 (const []))
  exact mapWith hstep id' hrange

private theorem computableInPolyTime_conjDGates :
    ComputableInPolyTime (fun p : ℕ × ℕ => conjDGates p.1 p.2)
      (encPair encUnary encUnary) (encList encGate) := by
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) := by fun_prop
  have hstep1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (Op.and, [4 * p.1.1 + p.1.2 + 1 + p.2, p.2 + 1]))
      (encPair (encPair encUnary encUnary) encUnary) encGate := by
    have hp11 := (fst (encPair encUnary encUnary) encUnary).fst'
    have hp12 := (fst (encPair encUnary encUnary) encUnary).snd'
    have hp2 := snd (encPair encUnary encUnary) encUnary
    have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.1.1 + p.1.2 + 1 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      unary_to_binary.comp
        (unary_add' (unary_add' (unary_add' (unary_mul' (const 4) hp11) hp12) (const 1)) hp2)
    have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 1)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      unary_to_binary.comp (unary_add' hp2 (const 1))
    exact (const Op.and).prod (cons' h1 (cons' h2 (const [])))
  have hstep2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (Op.and, [5 * p.1.1 + p.1.2 + 1 + p.2, 3 * p.1.1 + p.1.2 + 1 + p.2]))
      (encPair (encPair encUnary encUnary) encUnary) encGate := by
    have hp11 := (fst (encPair encUnary encUnary) encUnary).fst'
    have hp12 := (fst (encPair encUnary encUnary) encUnary).snd'
    have hp2 := snd (encPair encUnary encUnary) encUnary
    have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 5 * p.1.1 + p.1.2 + 1 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      unary_to_binary.comp
        (unary_add' (unary_add' (unary_add' (unary_mul' (const 5) hp11) hp12) (const 1)) hp2)
    have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 3 * p.1.1 + p.1.2 + 1 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      unary_to_binary.comp
        (unary_add' (unary_add' (unary_add' (unary_mul' (const 3) hp11) hp12) (const 1)) hp2)
    exact (const Op.and).prod (cons' h1 (cons' h2 (const [])))
  unfold conjDGates
  exact listAppend'
    (listAppend' (const [(Op.const true, [])]) (mapWith hstep1 id' hrange))
    (mapWith hstep2 id' hrange)

private theorem computableInPolyTime_combineGates :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => combineGates p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) (encList encGate) := by
  have hwH : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encNat encNat) encNat) encNat := (fst _ _).fst'
  have hwD : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat := (fst _ _).snd'
  have hB (k : ℕ) : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + k)
      (encPair (encPair encNat encNat) encNat) encNat :=
    binary_add' (snd _ _) (const k)
  have hg (op : Op) {args : (ℕ × ℕ) × ℕ → List ℕ}
      (h : ComputableInPolyTime args (encPair (encPair encNat encNat) encNat) (encList encNat)) :
      ComputableInPolyTime (fun p => (op, args p))
        (encPair (encPair encNat encNat) encNat) encGate :=
    (const op).prod h
  unfold combineGates
  exact cons' (hg .not (cons' hwH (const [])))
    (cons' (hg .not (cons' hwD (const [])))
      (cons' (hg .and (cons' hwH (cons' (hB 1) (const []))))
        (cons' (hg .and (cons' (hB 0) (cons' hwD (const []))))
          (cons' (hg .or (cons' (hB 2) (cons' (hB 3) (const []))))
            (cons' (hg .or (cons' (const 0) (cons' (hB 4) (const []))))
              (cons' (hg .not (cons' (const 0) (const [])))
                (cons' (hg .or (cons' (hB 6) (cons' hwD (const []))))
                  (cons' (hg .and (cons' (hB 5) (cons' (hB 7) (const [])))) (const [])))))))))

private theorem computableInPolyTime_codeArity :
    ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1)
      (encPair encUnary encCode) encUnary := fst _ _

private theorem computableInPolyTime_codeGates :
    ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.1)
      (encPair encUnary encCode) (encList encGate) := (snd _ _).fst'

private theorem computableInPolyTime_codeGatesLen :
    ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.1.length)
      (encPair encUnary encCode) encUnary :=
  (length_list encGate).comp computableInPolyTime_codeGates

private theorem computableInPolyTime_transformGates_prefix :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        andPQGates p.1 ++ shiftGates p.1 p.2.1 ++ notQGates p.1 ++ conjDGates p.1 p.2.1.length)
      (encPair encUnary encCode) (encList encGate) := by
  have hB1 := computableInPolyTime_andPQGates.comp computableInPolyTime_codeArity
  have hB2 := computableInPolyTime_shiftGates.comp
    (computableInPolyTime_codeArity.prod computableInPolyTime_codeGates)
  have hB3 := computableInPolyTime_notQGates.comp computableInPolyTime_codeArity
  have hB4 := computableInPolyTime_conjDGates.comp
    (computableInPolyTime_codeArity.prod computableInPolyTime_codeGatesLen)
  exact listAppend' (listAppend' (listAppend' hB1 hB2) hB3) hB4

private theorem computableInPolyTime_transformGates_hwH :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2.headD 0 + (2 * p.1 + 1))
      (encPair encUnary encCode) encNat := by
  have hos : ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2)
      (encPair encUnary encCode) (encList encNat) := (snd _ _).snd'
  have h2n1 := unary_add' (unary_mul' (const 2) computableInPolyTime_codeArity) (const 1)
  have hout0 : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2.headD 0)
      (encPair encUnary encCode) encNat := (headD 0).comp hos
  exact binary_add' hout0 (unary_to_binary.comp h2n1)

private theorem computableInPolyTime_transformGates_wires :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        ((p.2.2.headD 0 + (2 * p.1 + 1), 6 * p.1 + p.2.1.length + 1),
          6 * p.1 + p.2.1.length + 2))
      (encPair encUnary encCode) (encPair (encPair encNat encNat) encNat) := by
  have h6ng := unary_add' (unary_mul' (const 6) computableInPolyTime_codeArity)
    computableInPolyTime_codeGatesLen
  have hwD := unary_to_binary.comp (unary_add' h6ng (const 1))
  have hwBase := unary_to_binary.comp (unary_add' h6ng (const 2))
  exact (computableInPolyTime_transformGates_hwH.prod hwD).prod hwBase

private theorem computableInPolyTime_transformGates_suffix :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        combineGates (p.2.2.headD 0 + (2 * p.1 + 1)) (6 * p.1 + p.2.1.length + 1)
          (6 * p.1 + p.2.1.length + 2))
      (encPair encUnary encCode) (encList encGate) := by
  have h := computableInPolyTime_combineGates.comp computableInPolyTime_transformGates_wires
  have heq : ((fun p : (ℕ × ℕ) × ℕ => combineGates p.1.1 p.1.2 p.2) ∘
      fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        ((p.2.2.headD 0 + (2 * p.1 + 1), 6 * p.1 + p.2.1.length + 1),
          6 * p.1 + p.2.1.length + 2)) =
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        combineGates (p.2.2.headD 0 + (2 * p.1 + 1)) (6 * p.1 + p.2.1.length + 1)
          (6 * p.1 + p.2.1.length + 2)) := by
    funext p
    simp only [Function.comp_apply]
  exact heq ▸ h

private theorem computableInPolyTime_transformCode :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => (2 * p.1 + 1, transformCode p.1 p.2))
      (encPair encUnary encCode) (encPair encUnary encCode) := by
  have h2n1 := unary_add' (unary_mul' (const 2) computableInPolyTime_codeArity) (const 1)
  have h6ng := unary_add' (unary_mul' (const 6) computableInPolyTime_codeArity)
    computableInPolyTime_codeGatesLen
  have hwOut := unary_to_binary.comp (unary_add' h6ng (const 10))
  have htransGates : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        transformGates p.1 p.2.1 (p.2.2.headD 0))
      (encPair encUnary encCode) (encList encGate) := by
    unfold transformGates
    exact listAppend' computableInPolyTime_transformGates_prefix
      computableInPolyTime_transformGates_suffix
  have houts := cons' hwOut (const [])
  have hcode : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => transformCode p.1 p.2)
      (encPair encUnary encCode) encCode := by
    unfold transformCode
    exact htransGates.prod houts
  exact h2n1.prod hcode

/-- Zantema's circuit transformation `C ↦ F(C)` is computable in polynomial time with respect to
`Cslib.Circuits.Boolean.encCircuit 1`. -/
theorem computableInPolyTime_transformCircuit :
    ComputableInPolyTime transformCircuit (encCircuit 1) (encCircuit 1) := by
  have hcomp := computableInPolyTime_transformCode.comp (Boolean.computableInPolyTime_arity_code 1)
  exact hcomp.of_enc_eq fun c => by
    rw [encCircuit_apply, code_transformCircuit]; rfl

/-- Polynomial-time many-one reduction from circuit unsatisfiability (`CircuitSATᶜ`) to
`SIMCIRC`. -/
theorem polyTimeReducible_circuitUNSAT_simcirc :
    PolyTimeReducible (encCircuit 1) (encCircuit 1) CircuitSATᶜ SIMCIRC :=
  ⟨transformCircuit, computableInPolyTime_transformCircuit, fun c => thmcirc c⟩

/-- **`SIMCIRC` is `coNP`-hard** under polynomial-time many-one (Karp) reductions
(`simonarx.tex:194`). -/
theorem simcirc_coNPHard : coNPHard (encCircuit 1) SIMCIRC :=
  CircuitSAT_npHard.compl.trans polyTimeReducible_circuitUNSAT_simcirc

/-- The complement of `SIMCIRC` is `NP`-hard under polynomial-time many-one reductions. -/
theorem simcirc_compl_npHard : NPHard (encCircuit 1) SIMCIRCᶜ :=
  simcirc_coNPHard.compl

/-- Consequence of `simcirc_coNPHard` under Turing/Cook reductions: if `SIMCIRC ∈ P`, then
`P = NP` for every problem encoding (Section 3 of `arXiv:2211.01776`). -/
theorem simcirc_mem_P_imp_P_eq_NP (h : SIMCIRC ∈ P (encCircuit 1)) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  have hunsatP : CircuitSATᶜ ∈ P (encCircuit 1) :=
    polyTimeReducible_circuitUNSAT_simcirc.mem_P h
  have hsatP : CircuitSAT ∈ P (encCircuit 1) := by
    simpa only [compl_compl] using compl_mem_P hunsatP
  exact fun {_} enc => CircuitSAT_npComplete.P_eq_NP_of_mem_P hsatP enc

/-! ### Multi-output generalization (`simonarx.tex:227-229`) -/

/-- Replicate the single output of `transformCircuit c` across `m` output wires. -/
abbrev transformCircuitMulti (m : ℕ) (c : Σ n, Circuit signature n 1) :
    Σ n, Circuit signature n m :=
  ⟨(transformCircuit c).1, (transformCircuit c).2.comapOutputs (fun _ => 0)⟩

/-- Multi-output evaluation of `transformCircuitMulti m c`: every output equals `evalF c`. -/
theorem eval_transformCircuitMulti (m : ℕ) (c : Σ n, Circuit signature n 1)
    (x : BitString (2 * c.1 + 1)) (j : Fin m) :
    (transformCircuitMulti m c).2.eval interpretation x j = evalF c x := by
  change (transformCircuit c).2.eval interpretation x 0 = evalF c x
  exact eval_transformCircuit c x

/-- Multi-output Theorem 1 (`simonarx.tex:227-229`): for every `m ≥ 1`, `C` is unsatisfiable
if and only if the `m`-output replicated circuit `transformCircuitMulti m C` lies in
`SIMCIRCMulti m`. -/
theorem thmcirc_multi {m : ℕ} (hm : 0 < m) (c : Σ n, Circuit signature n 1) :
    c ∉ CircuitSAT ↔ transformCircuitMulti m c ∈ SIMCIRCMulti m := by
  rw [thmcirc c, mem_SIMCIRC_iff, mem_SIMCIRCMulti_iff]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [mem_symmetrySet_iff, mem_symmetrySet_iff]
  constructor
  · intro h x; ext j
    rw [eval_transformCircuitMulti, eval_transformCircuitMulti, ← eval_transformCircuit,
      ← eval_transformCircuit, h x]
  · intro h x
    have hj := congrFun (h x) ⟨0, hm⟩
    rw [eval_transformCircuitMulti, eval_transformCircuitMulti, ← eval_transformCircuit,
      ← eval_transformCircuit] at hj
    exact hj

/-- Replicating a single-output circuit into `m` equal outputs is polynomial-time. -/
theorem computableInPolyTime_transformCircuitMulti (m : ℕ) :
    ComputableInPolyTime (transformCircuitMulti m) (encCircuit 1) (encCircuit m) := by
  have hbase := computableInPolyTime_transformCircuit
  have hview := (Boolean.computableInPolyTime_arity_code 1).comp hbase
  have hout0 : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 => (transformCircuit c).2.code.2.headD 0)
      (encCircuit 1) encNat := (headD 0).comp hview.snd'.snd'
  have hrep : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 =>
        List.replicate m ((transformCircuit c).2.code.2.headD 0))
      (encCircuit 1) (encList encNat) := by
    have hmap := mapConst (List.range m)
      (f := fun (c : Σ n, Circuit signature n 1) (_ : ℕ) =>
        (transformCircuit c).2.code.2.headD 0) (fun _ _ => hout0)
    simpa only [List.map_const', List.length_range] using hmap
  exact (hview.fst'.prod (hview.snd'.fst'.prod hrep)).of_enc_eq fun c => by
    rw [encCircuit_apply]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [transformCircuitMulti, Circuit.code, Circuit.comapOutputs]
    change List.ofFn (fun _ : Fin m => ((transformCircuitBody c).outputs 0).toNat) = _
    rw [List.ofFn_const]
    congr 1

/-- For every `m ≥ 1`, `SIMCIRCMulti m` is `coNP`-hard. -/
theorem simcircMulti_coNPHard {m : ℕ} (hm : 0 < m) :
    coNPHard (encCircuit m) (SIMCIRCMulti m) :=
  CircuitSAT_npHard.compl.trans
    ⟨transformCircuitMulti m, computableInPolyTime_transformCircuitMulti m, thmcirc_multi hm⟩

/-! ### Joint non-vacuity witnesses -/

/-- Non-vacuity witness for `SIMCIRC`: an unsatisfiable 1-input circuit maps via `transformCircuit`
to a 3-input circuit in `SIMCIRC`. -/
theorem simcirc_nonempty_witness :
    ∃ c : Σ n, Circuit signature n 1, c ∉ CircuitSAT ∧ transformCircuit c ∈ SIMCIRC := by
  let c0 : Circuit signature 1 1 :=
    ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ => .gate ⟨0, by omega⟩⟩
  have hunsat : (⟨1, c0⟩ : Σ n, Circuit signature n 1) ∉ CircuitSAT := by
    intro ⟨x, hx⟩
    have hfalse : c0.eval interpretation x 0 = false := rfl
    rw [hfalse] at hx
    exact Bool.noConfusion hx
  exact ⟨⟨1, c0⟩, hunsat, (thmcirc ⟨1, c0⟩).mp hunsat⟩

/-- Non-vacuity witness for `SIMCIRCᶜ`: a satisfiable 1-input circuit maps via `transformCircuit`
to a 3-input circuit outside `SIMCIRC`. -/
theorem simcirc_compl_nonempty_witness :
    ∃ c : Σ n, Circuit signature n 1, c ∈ CircuitSAT ∧ transformCircuit c ∉ SIMCIRC := by
  let c1 : Circuit signature 1 1 :=
    ⟨Program.empty.gate ⟨.const true, Fin.elim0⟩, fun _ => .gate ⟨0, by omega⟩⟩
  have hsat : (⟨1, c1⟩ : Σ n, Circuit signature n 1) ∈ CircuitSAT :=
    ⟨fun _ => false, rfl⟩
  exact ⟨⟨1, c1⟩, hsat, fun hmem => ((thmcirc ⟨1, c1⟩).mpr hmem) hsat⟩

end Papers.arxiv_2211_01776
