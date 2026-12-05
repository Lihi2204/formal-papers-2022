module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.Gadgets
public import Papers.arxiv_2207_05865.CircuitUncompute
public import Papers.arxiv_2207_05865.HardnessCompilation
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases

/-!
# Explicit Quantum Evaluation Circuit for `k`-Forrelation (`PromiseBQP` Membership)

This module constructs an explicit quantum circuit family `forrelationEvalCodes L` on
`forrelationEvalWidth L = L + 4 * n + 1` qubits (where `(n, k) = Nat.unpair L`) over the
universal gate set `{Hadamard, NOT, CNOT, Toffoli}` (`Cslib.Quantum.GateCode`) that evaluates the
`k`-Forrelation circuit of any `MultiHotInstance` directly from its binary encoding `encMultiHot`.

## Circuit Architecture

Given an encoded instance of length `L = Nat.pair n k` (`1 ≤ n`, so `k * n ≤ L`), the register of
width `W = L + 4 * n + 1` is partitioned into six disjoint blocks:
- `0, …, L - 1`: read-only input register holding `encMultiHot inst` (`bit (r * n + j) = bits r j`);
- `L, …, L + n - 1`: `n`-qubit working register initialized to `|0^n⟩`;
- `L + n, …, L + 2*n - 1`: prefix-OR ancillas computing `⋁_{j < n} x_{r, j}`;
- `L + 2*n, …, L + 3*n - 1`: implication ancillas (`x_{r, j} → w_j`);
- `L + 3*n, …, L + 4*n - 1`: prefix-AND ancillas computing `⋀_{j < n} (x_{r, j} → w_j)`;
- `L + 4*n`: phase-kickback ancilla applying `H X H = Z` followed by reverse uncomputation.

After executing `H^{⊗ n} U_{f_k} H^{⊗ n} ⋯ U_{f_1} H^{⊗ n}` on the working register, an all-zero
detector swaps the indicator `∀ j < n, w_j = false` into qubit `0`, yielding
`Cslib.Quantum.acceptProb (forrelationEvalWidth L) (forrelationEvalCodes L) (encMultiHot inst) =`
`inst.phi ^ 2` (`acceptProb_forrelationEvalCodes`).
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum
open Matrix Finset BigOperators

/-! ### Circuit Gate-Code Construction -/

/-- Register width `L + 4 * n + 1` for inputs of length `L` with `(n, k) = Nat.unpair L`. -/
def forrelationEvalWidth (L : ℕ) : ℕ :=
  L + 4 * (Nat.unpair L).1 + 1

/-- Hadamard layer on the `n`-qubit working register `L, …, L + n - 1`. -/
def hadamardWorkCodes (L n : ℕ) : List GateCode :=
  (List.range n).map (fun j => (true, L + j, []))

/-- Step `j` of the prefix-OR chain on ancillas `L + n + j` for row `r`. -/
def prefixOrStepCodes (L n r j : ℕ) : List GateCode :=
  if j = 0 then
    [(false, L + n, [r * n])]
  else
    [ (false, L + n + j, [L + n + (j - 1)]),
      (false, L + n + j, [r * n + j]),
      (false, L + n + j, [L + n + (j - 1), r * n + j]) ]

/-- Prefix-OR circuit computing `⋁_{j < n} x_{r, j}` into wire `L + n + (n - 1)`. -/
def prefixOrCodes (L n r : ℕ) : List GateCode :=
  (List.range n).flatMap (prefixOrStepCodes L n r)

/-- Step `j` computing the implication `x_{r, j} → w_j = 1 ⊕ x_{r, j} ⊕ (x_{r, j} ∧ w_j)`
into ancilla `L + 2 * n + j` without modifying `x_{r, j}` or `w_j`. -/
def impStepCodes (L n r j : ℕ) : List GateCode :=
  [ (false, L + 2 * n + j, []),
    (false, L + 2 * n + j, [r * n + j]),
    (false, L + 2 * n + j, [r * n + j, L + j]) ]

/-- Compute all `n` implications `x_{r, j} → w_j` into wires `L + 2 * n + j`. -/
def impCodes (L n r : ℕ) : List GateCode :=
  (List.range n).flatMap (impStepCodes L n r)

/-- Step `j` of the prefix-AND chain from `L + 2 * n + j` into `L + 3 * n + j`. -/
def prefixAndStepCodes (L n j : ℕ) : List GateCode :=
  if j = 0 then
    [(false, L + 3 * n, [L + 2 * n])]
  else
    [(false, L + 3 * n + j, [L + 3 * n + (j - 1), L + 2 * n + j])]

/-- Prefix-AND circuit computing `⋀_{j < n} c_j` from `L + 2 * n + j` into `L + 3 * n + (n - 1)`. -/
def prefixAndCodes (L n : ℕ) : List GateCode :=
  (List.range n).flatMap (prefixAndStepCodes L n)

/-- Classical compute circuit writing the Boolean condition of `monomialBoolFun (bits r) w`
into the phase-kickback ancilla `L + 4 * n`. -/
def layerComputeCodes (L n r : ℕ) : List GateCode :=
  prefixOrCodes L n r ++ impCodes L n r ++ prefixAndCodes L n ++
    [(false, L + 4 * n, [L + n + (n - 1), L + 3 * n + (n - 1)])]

/-- Single-qubit phase-flip `Z = H X H` on wire `q`. -/
def phaseKickbackCodes (q : ℕ) : List GateCode :=
  [(true, q, []), (false, q, []), (true, q, [])]

/-- Reversible phase oracle for row `r`: compute into `L + 4 * n`, apply `Z`, and uncompute. -/
def layerOracleCodes (L n r : ℕ) : List GateCode :=
  layerComputeCodes L n r ++ phaseKickbackCodes (L + 4 * n) ++ (layerComputeCodes L n r).reverse

/-- One Forrelation layer: phase oracle for row `r` followed by `H^{⊗ n}` on the work register. -/
def forrelationLayerCodes (L n r : ℕ) : List GateCode :=
  layerOracleCodes L n r ++ hadamardWorkCodes L n

/-- Full `k`-Forrelation unitary body `H^{⊗ n} U_{f_k} ⋯ U_{f_1} H^{⊗ n}` on the work register. -/
def forrelationBodyCodes (L n k : ℕ) : List GateCode :=
  hadamardWorkCodes L n ++ (List.range k).flatMap (forrelationLayerCodes L n)

/-- Negated working-register copy computing `¬w_j` into wire `L + 2 * n + j`. -/
def negWorkCodes (L n : ℕ) : List GateCode :=
  (List.range n).flatMap (fun j => [(false, L + 2 * n + j, []), (false, L + 2 * n + j, [L + j])])

/-- Final all-zero detector: computes `∀ j < n, w_j = false` and swaps it into qubit `0`. -/
def allZeroDetectCodes (L n : ℕ) : List GateCode :=
  negWorkCodes L n ++ prefixAndCodes L n ++ GateCode.swapCodes (L + 3 * n + (n - 1))

/-- Full evaluation circuit for inputs of length `L` with `(n, k) = Nat.unpair L`. -/
def forrelationEvalCodes (L : ℕ) : List GateCode :=
  let p := Nat.unpair L
  if p.1 = 0 then []
  else forrelationBodyCodes L p.1 p.2 ++ allZeroDetectCodes L p.1

/-! ### Well-Formedness and Classicality -/

theorem le_forrelationEvalWidth (L : ℕ) : L ≤ forrelationEvalWidth L := by
  unfold forrelationEvalWidth
  omega

theorem forrelationEvalWidth_pos (L : ℕ) : 0 < forrelationEvalWidth L := by
  unfold forrelationEvalWidth
  omega

private theorem isClassical_prefixOrStepCodes {L n r j : ℕ} (hj : j < n) (hr : r * n + j < L) :
    GateCode.IsClassical (L + 4 * n + 1) (prefixOrStepCodes L n r j) := by
  unfold prefixOrStepCodes
  split_ifs with hj0
  · subst hj0
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    refine ⟨rfl, ?_⟩
    simp [GateCode.WellFormed]
    omega
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
    · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
    · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega

private theorem isClassical_prefixOrCodes {L n r : ℕ} (hr : (r + 1) * n ≤ L) :
    GateCode.IsClassical (L + 4 * n + 1) (prefixOrCodes L n r) := by
  refine GateCode.IsClassical.flatMap fun j hj => ?_
  have hjn : j < n := List.mem_range.mp hj
  have hlt : r * n + j < L := by
    have : r * n + n = (r + 1) * n := by ring
    omega
  exact isClassical_prefixOrStepCodes hjn hlt

private theorem isClassical_impStepCodes {L n r j : ℕ} (hj : j < n) (hr : r * n + j < L) :
    GateCode.IsClassical (L + 4 * n + 1) (impStepCodes L n r j) := by
  intro g hg
  unfold impStepCodes at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
  · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
  · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega

private theorem isClassical_impCodes {L n r : ℕ} (hr : (r + 1) * n ≤ L) :
    GateCode.IsClassical (L + 4 * n + 1) (impCodes L n r) := by
  refine GateCode.IsClassical.flatMap fun j hj => ?_
  have hjn : j < n := List.mem_range.mp hj
  have hlt : r * n + j < L := by
    have : r * n + n = (r + 1) * n := by ring
    omega
  exact isClassical_impStepCodes hjn hlt

private theorem isClassical_prefixAndStepCodes {L n j : ℕ} (hj : j < n) :
    GateCode.IsClassical (L + 4 * n + 1) (prefixAndStepCodes L n j) := by
  unfold prefixAndStepCodes
  split_ifs with hj0
  · subst hj0
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
  · intro g hg
    rcases List.mem_singleton.mp hg with rfl
    refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega

private theorem isClassical_prefixAndCodes (L n : ℕ) :
    GateCode.IsClassical (L + 4 * n + 1) (prefixAndCodes L n) :=
  GateCode.IsClassical.flatMap fun _ hj => isClassical_prefixAndStepCodes (List.mem_range.mp hj)

private theorem isClassical_layerComputeCodes {L n r : ℕ} (hn : 1 ≤ n) (hr : (r + 1) * n ≤ L) :
    GateCode.IsClassical (L + 4 * n + 1) (layerComputeCodes L n r) := by
  unfold layerComputeCodes
  rw [GateCode.IsClassical.append, GateCode.IsClassical.append, GateCode.IsClassical.append]
  refine ⟨⟨⟨isClassical_prefixOrCodes hr, isClassical_impCodes hr⟩,
    isClassical_prefixAndCodes L n⟩, ?_⟩
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  refine ⟨rfl, ?_⟩
  simp [GateCode.WellFormed]
  omega

private theorem isClassical_negWorkCodes (L n : ℕ) :
    GateCode.IsClassical (L + 4 * n + 1) (negWorkCodes L n) := by
  refine GateCode.IsClassical.flatMap fun j hj => ?_
  have hjn : j < n := List.mem_range.mp hj
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega
  · refine ⟨rfl, ?_⟩; simp [GateCode.WellFormed]; omega

private theorem isClassical_allZeroDetectCodes {L n : ℕ} (hn : 1 ≤ n) :
    GateCode.IsClassical (L + 4 * n + 1) (allZeroDetectCodes L n) := by
  unfold allZeroDetectCodes
  rw [GateCode.IsClassical.append, GateCode.IsClassical.append]
  refine ⟨⟨isClassical_negWorkCodes L n, isClassical_prefixAndCodes L n⟩,
    GateCode.isClassical_swapCodes (by omega) (by omega)⟩

private theorem wellFormed_hadamardWorkCodes (L n : ℕ) :
    ∀ g ∈ hadamardWorkCodes L n, GateCode.WellFormed (L + 4 * n + 1) g := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
  have hjn : j < n := List.mem_range.mp hj
  simp [GateCode.WellFormed]
  omega

private theorem wellFormed_phaseKickbackCodes {W q : ℕ} (hq : q < W) :
    ∀ g ∈ phaseKickbackCodes q, GateCode.WellFormed W g := by
  intro g hg
  unfold phaseKickbackCodes at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [GateCode.WellFormed, hq]

/-- Every gate code in `forrelationEvalCodes L` is well-formed on `forrelationEvalWidth L`, for
every input length `L : ℕ`. -/
theorem wellFormed_forrelationEvalCodes (L : ℕ) :
    ∀ g ∈ forrelationEvalCodes L, GateCode.WellFormed (forrelationEvalWidth L) g := by
  unfold forrelationEvalCodes forrelationEvalWidth
  set n := (Nat.unpair L).1
  set k := (Nat.unpair L).2
  have hkn : k * n ≤ L := by
    have hpair : Nat.pair n k = L := Nat.pair_unpair L
    rw [← hpair]
    exact MultiHotInstance.mul_le_pair n k
  dsimp only
  split_ifs with hn0
  · intro g hg; simp at hg
  · have hn : 1 ≤ n := by omega
    intro g hg
    rcases List.mem_append.mp hg with hbody | hdet
    · unfold forrelationBodyCodes at hbody
      rcases List.mem_append.mp hbody with hhad | hflat
      · exact wellFormed_hadamardWorkCodes L n g hhad
      · rcases List.mem_flatMap.mp hflat with ⟨r, hr, hlayer⟩
        have hrk : r < k := List.mem_range.mp hr
        have hrL : (r + 1) * n ≤ L :=
          (Nat.mul_le_mul_right n hrk).trans hkn
        unfold forrelationLayerCodes layerOracleCodes at hlayer
        simp only [List.mem_append, List.mem_reverse] at hlayer
        rcases hlayer with ((hc | hp) | hcr) | hh
        · exact (isClassical_layerComputeCodes hn hrL g hc).2
        · exact wellFormed_phaseKickbackCodes (by omega) g hp
        · exact (isClassical_layerComputeCodes hn hrL g hcr).2
        · exact wellFormed_hadamardWorkCodes L n g hh
    · exact (isClassical_allZeroDetectCodes hn g hdet).2

/-! ### Classical Semantics of the Prefix-OR, Implication, Prefix-AND, and All-Zero Circuits -/

private theorem target_prefixOrCodes_mem {L n r : ℕ} {g : GateCode}
    (hg : g ∈ prefixOrCodes L n r) : L + n ≤ GateCode.target g ∧ GateCode.target g < L + 2 * n := by
  rcases List.mem_flatMap.mp hg with ⟨j, hj, hgj⟩
  have hjn : j < n := List.mem_range.mp hj
  unfold prefixOrStepCodes at hgj
  split_ifs at hgj with hj0
  · rcases List.mem_singleton.mp hgj with rfl; simp; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
    rcases hgj with rfl | rfl | rfl <;> (simp; omega)

private theorem target_impCodes_mem {L n r : ℕ} {g : GateCode}
    (hg : g ∈ impCodes L n r) : L + 2 * n ≤ GateCode.target g ∧ GateCode.target g < L + 3 * n := by
  rcases List.mem_flatMap.mp hg with ⟨j, hj, hgj⟩
  have hjn : j < n := List.mem_range.mp hj
  unfold impStepCodes at hgj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
  rcases hgj with rfl | rfl | rfl <;> (simp; omega)

private theorem target_prefixAndCodes_mem {L n : ℕ} {g : GateCode}
    (hg : g ∈ prefixAndCodes L n) :
    L + 3 * n ≤ GateCode.target g ∧ GateCode.target g < L + 4 * n := by
  rcases List.mem_flatMap.mp hg with ⟨j, hj, hgj⟩
  have hjn : j < n := List.mem_range.mp hj
  unfold prefixAndStepCodes at hgj
  split_ifs at hgj with hj0
  · rcases List.mem_singleton.mp hgj with rfl; simp; omega
  · rcases List.mem_singleton.mp hgj with rfl; simp; omega

private theorem target_negWorkCodes_mem {L n : ℕ} {g : GateCode}
    (hg : g ∈ negWorkCodes L n) :
    L + 2 * n ≤ GateCode.target g ∧ GateCode.target g < L + 3 * n := by
  rcases List.mem_flatMap.mp hg with ⟨j, hj, hgj⟩
  have hjn : j < n := List.mem_range.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
  rcases hgj with rfl | rfl <;> (simp; omega)

private theorem readBit_classicalRun_prefixOr_range {L n r : ℕ} (hr : (r + 1) * n ≤ L)
    (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ j < n, readBit z (L + n + j) = false) :
    ∀ m ≤ n,
      (∀ q, (q < L + n ∨ L + n + m ≤ q) →
        readBit (GateCode.classicalRun ((List.range m).flatMap (prefixOrStepCodes L n r)) z) q =
          readBit z q) ∧
      (∀ j < m,
        readBit (GateCode.classicalRun ((List.range m).flatMap (prefixOrStepCodes L n r)) z)
            (L + n + j) =
          (List.range (j + 1)).any (fun t => readBit z (r * n + t))) := by
  intro m hm
  induction m with
  | zero =>
    simp [GateCode.classicalRun_nil]
  | succ m ih =>
    obtain ⟨hpres, hval⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append]
    set z' := GateCode.classicalRun ((List.range m).flatMap (prefixOrStepCodes L n r)) z
    have hzm : readBit z' (L + n + m) = false := by
      rw [hpres (L + n + m) (Or.inr le_rfl)]
      exact hanc m (by omega)
    have hrx : readBit z' (r * n + m) = readBit z (r * n + m) := by
      apply hpres
      left
      have : r * n + n = (r + 1) * n := by ring
      omega
    have hstep_ne : ∀ q, q ≠ L + n + m →
        readBit (GateCode.classicalRun (prefixOrStepCodes L n r m) z') q = readBit z' q := by
      intro q hq
      apply GateCode.readBit_classicalRun_of_forall_ne
      intro g hg
      unfold prefixOrStepCodes at hg
      split_ifs at hg with hm0
      · rcases List.mem_singleton.mp hg with rfl; simp; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> (simp; omega)
    have hstep_m :
        readBit (GateCode.classicalRun (prefixOrStepCodes L n r m) z') (L + n + m) =
          (List.range (m + 1)).any (fun t => readBit z (r * n + t)) := by
      unfold prefixOrStepCodes
      split_ifs with hm0
      · subst hm0
        simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, Nat.add_zero, Nat.zero_add, List.range_one, List.any_cons,
          List.any_nil, Bool.or_false, show L + n < L + 4 * n + 1 by omega, and_true, decide_true,
          Bool.true_and]
        have hz0 : readBit z' (L + n) = false := by simpa using hzm
        have hx0 : readBit z' (r * n) = readBit z (r * n) := by simpa using hrx
        rw [hz0, hx0, Bool.false_xor]
      · have hm1 : m - 1 < m := by omega
        have hprev : readBit z' (L + n + (m - 1)) =
            (List.range m).any (fun t => readBit z (r * n + t)) := by
          have := hval (m - 1) hm1
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
        have hlt1 : L + n + m < L + 4 * n + 1 := by omega
        have hne1 : L + n + (m - 1) ≠ L + n + m := by omega
        have hne2 : r * n + m ≠ L + n + m := by
          have : r * n + n = (r + 1) * n := by ring
          omega
        simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, hlt1, hne1, hne2, decide_false, Bool.false_and,
          Bool.xor_false, decide_true, Bool.true_and, and_true]
        rw [hzm, hprev, hrx, List.range_succ, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false]
        cases (List.range m).any (fun t => readBit z (r * n + t)) <;>
          cases readBit z (r * n + m) <;> rfl
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [hstep_ne q (by omega), hpres q (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · rw [hstep_ne (L + n + j) (by omega), hval j hjm]
      · exact hstep_m

private theorem readBit_classicalRun_imp_range {L n r : ℕ} (hr : (r + 1) * n ≤ L)
    (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ j < n, readBit z (L + 2 * n + j) = false) :
    ∀ m ≤ n,
      (∀ q, (q < L + 2 * n ∨ L + 2 * n + m ≤ q) →
        readBit (GateCode.classicalRun ((List.range m).flatMap (impStepCodes L n r)) z) q =
          readBit z q) ∧
      (∀ j < m,
        readBit (GateCode.classicalRun ((List.range m).flatMap (impStepCodes L n r)) z)
            (L + 2 * n + j) =
          (!readBit z (r * n + j) || readBit z (L + j))) := by
  intro m hm
  induction m with
  | zero => simp [GateCode.classicalRun_nil]
  | succ m ih =>
    obtain ⟨hpres, hval⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append]
    set z' := GateCode.classicalRun ((List.range m).flatMap (impStepCodes L n r)) z
    have hzm : readBit z' (L + 2 * n + m) = false := by
      rw [hpres (L + 2 * n + m) (Or.inr le_rfl)]
      exact hanc m (by omega)
    have hrx : readBit z' (r * n + m) = readBit z (r * n + m) := by
      apply hpres; left
      have : r * n + n = (r + 1) * n := by ring
      omega
    have hrw : readBit z' (L + m) = readBit z (L + m) := by
      apply hpres; left; omega
    have hstep_ne : ∀ q, q ≠ L + 2 * n + m →
        readBit (GateCode.classicalRun (impStepCodes L n r m) z') q = readBit z' q := by
      intro q hq
      apply GateCode.readBit_classicalRun_of_forall_ne
      intro g hg
      unfold impStepCodes at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> (simp; omega)
    have hstep_m :
        readBit (GateCode.classicalRun (impStepCodes L n r m) z') (L + 2 * n + m) =
          (!readBit z (r * n + m) || readBit z (L + m)) := by
      unfold impStepCodes
      have hlt : L + 2 * n + m < L + 4 * n + 1 := by omega
      have hne1 : r * n + m ≠ L + 2 * n + m := by
        have : r * n + n = (r + 1) * n := by ring
        omega
      have hne2 : L + m ≠ L + 2 * n + m := by omega
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hlt, hne1, hne2, decide_false, Bool.false_and,
        Bool.xor_false, decide_true, Bool.true_and, and_true]
      rw [hzm, hrx, hrw]
      cases readBit z (r * n + m) <;> cases readBit z (L + m) <;> rfl
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [hstep_ne q (by omega), hpres q (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · rw [hstep_ne (L + 2 * n + j) (by omega), hval j hjm]
      · exact hstep_m

private theorem readBit_classicalRun_prefixAnd_range (L n : ℕ)
    (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ j < n, readBit z (L + 3 * n + j) = false) :
    ∀ m ≤ n,
      (∀ q, (q < L + 3 * n ∨ L + 3 * n + m ≤ q) →
        readBit (GateCode.classicalRun ((List.range m).flatMap (prefixAndStepCodes L n)) z) q =
          readBit z q) ∧
      (∀ j < m,
        readBit (GateCode.classicalRun ((List.range m).flatMap (prefixAndStepCodes L n)) z)
            (L + 3 * n + j) =
          (List.range (j + 1)).all (fun t => readBit z (L + 2 * n + t))) := by
  intro m hm
  induction m with
  | zero => simp [GateCode.classicalRun_nil]
  | succ m ih =>
    obtain ⟨hpres, hval⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append]
    set z' := GateCode.classicalRun ((List.range m).flatMap (prefixAndStepCodes L n)) z
    have hzm : readBit z' (L + 3 * n + m) = false := by
      rw [hpres (L + 3 * n + m) (Or.inr le_rfl)]
      exact hanc m (by omega)
    have hrc : readBit z' (L + 2 * n + m) = readBit z (L + 2 * n + m) := by
      apply hpres; left; omega
    have hstep_ne : ∀ q, q ≠ L + 3 * n + m →
        readBit (GateCode.classicalRun (prefixAndStepCodes L n m) z') q = readBit z' q := by
      intro q hq
      apply GateCode.readBit_classicalRun_of_forall_ne
      intro g hg
      unfold prefixAndStepCodes at hg
      split_ifs at hg with hm0
      · rcases List.mem_singleton.mp hg with rfl; simp; omega
      · rcases List.mem_singleton.mp hg with rfl; simp; omega
    have hstep_m :
        readBit (GateCode.classicalRun (prefixAndStepCodes L n m) z') (L + 3 * n + m) =
          (List.range (m + 1)).all (fun t => readBit z (L + 2 * n + t)) := by
      unfold prefixAndStepCodes
      split_ifs with hm0
      · subst hm0
        simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, Nat.add_zero, Nat.zero_add, List.range_one,
          show L + 3 * n < L + 4 * n + 1 by omega, and_true, decide_true, Bool.true_and]
        have hz0 : readBit z' (L + 3 * n) = false := by simpa using hzm
        have hc0 : readBit z' (L + 2 * n) = readBit z (L + 2 * n) := by simpa using hrc
        rw [hz0, hc0, Bool.false_xor]
      · have hm1 : m - 1 < m := by omega
        have hprev : readBit z' (L + 3 * n + (m - 1)) =
            (List.range m).all (fun t => readBit z (L + 2 * n + t)) := by
          have := hval (m - 1) hm1
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
        have hlt : L + 3 * n + m < L + 4 * n + 1 := by omega
        simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, hlt, decide_true, Bool.true_and, and_true]
        rw [hzm, hprev, hrc, Bool.false_xor, List.range_succ, List.all_append, List.all_cons,
          List.all_nil, Bool.and_true]
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [hstep_ne q (by omega), hpres q (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · rw [hstep_ne (L + 3 * n + j) (by omega), hval j hjm]
      · exact hstep_m

private theorem readBit_classicalRun_negWork_range (L n : ℕ)
    (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ j < n, readBit z (L + 2 * n + j) = false) :
    ∀ m ≤ n,
      (∀ q, (q < L + 2 * n ∨ L + 2 * n + m ≤ q) →
        readBit (GateCode.classicalRun ((List.range m).flatMap fun j =>
          [(false, L + 2 * n + j, []), (false, L + 2 * n + j, [L + j])]) z) q =
          readBit z q) ∧
      (∀ j < m,
        readBit (GateCode.classicalRun ((List.range m).flatMap fun j =>
          [(false, L + 2 * n + j, []), (false, L + 2 * n + j, [L + j])]) z) (L + 2 * n + j) =
          !readBit z (L + j)) := by
  intro m hm
  induction m with
  | zero => simp [GateCode.classicalRun_nil]
  | succ m ih =>
    obtain ⟨hpres, hval⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append]
    set z' := GateCode.classicalRun ((List.range m).flatMap fun j =>
      [(false, L + 2 * n + j, []), (false, L + 2 * n + j, [L + j])]) z
    have hzm : readBit z' (L + 2 * n + m) = false := by
      rw [hpres (L + 2 * n + m) (Or.inr le_rfl)]
      exact hanc m (by omega)
    have hrw : readBit z' (L + m) = readBit z (L + m) := by
      apply hpres; left; omega
    have hstep_ne : ∀ q, q ≠ L + 2 * n + m →
        readBit (GateCode.classicalRun
          [(false, L + 2 * n + m, []), (false, L + 2 * n + m, [L + m])] z') q = readBit z' q := by
      intro q hq
      apply GateCode.readBit_classicalRun_of_forall_ne
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> (simp; omega)
    have hstep_m :
        readBit (GateCode.classicalRun
          [(false, L + 2 * n + m, []), (false, L + 2 * n + m, [L + m])] z') (L + 2 * n + m) =
          !readBit z (L + m) := by
      have hlt : L + 2 * n + m < L + 4 * n + 1 := by omega
      have hne : L + m ≠ L + 2 * n + m := by omega
      simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hlt, hne, decide_false, Bool.xor_false, decide_true,
        Bool.true_and, and_true]
      rw [hzm, hrw]
      cases readBit z (L + m) <;> rfl
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [hstep_ne q (by omega), hpres q (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · rw [hstep_ne (L + 2 * n + j) (by omega), hval j hjm]
      · exact hstep_m

private theorem readBit_classicalRun_layerComputeCodes {L n r : ℕ} (hn : 1 ≤ n)
    (hr : (r + 1) * n ≤ L) (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false) :
    readBit (GateCode.classicalRun (layerComputeCodes L n r) z) (L + 4 * n) =
      ((List.range n).any (fun j => readBit z (r * n + j)) &&
        (List.range n).all (fun j => !readBit z (r * n + j) || readBit z (L + j))) := by
  have hanc_rb : ∀ q, L + n ≤ q → readBit z q = false := by
    intro q hq
    by_cases hlt : q < L + 4 * n + 1
    · rw [readBit_of_lt _ hlt]; exact hanc ⟨q, hlt⟩ hq
    · rw [readBit_of_le _ (not_lt.mp hlt)]
  unfold layerComputeCodes prefixOrCodes impCodes prefixAndCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append]
  set z1 := GateCode.classicalRun ((List.range n).flatMap (prefixOrStepCodes L n r)) z
  obtain ⟨h1pres, h1val⟩ := readBit_classicalRun_prefixOr_range hr z
    (fun j _ => hanc_rb _ (by omega)) n le_rfl
  set z2 := GateCode.classicalRun ((List.range n).flatMap (impStepCodes L n r)) z1
  obtain ⟨h2pres, h2val⟩ := readBit_classicalRun_imp_range hr z1
    (fun j hj => by
      rw [h1pres (L + 2 * n + j) (Or.inr (by omega))]
      exact hanc_rb _ (by omega)) n le_rfl
  set z3 := GateCode.classicalRun ((List.range n).flatMap (prefixAndStepCodes L n)) z2
  obtain ⟨h3pres, h3val⟩ := readBit_classicalRun_prefixAnd_range L n z2
    (fun j hj => by
      rw [h2pres (L + 3 * n + j) (Or.inr (by omega)), h1pres (L + 3 * n + j) (Or.inr (by omega))]
      exact hanc_rb _ (by omega)) n le_rfl
  have hz3_phase : readBit z3 (L + 4 * n) = false := by
    rw [h3pres (L + 4 * n) (Or.inr (by omega)), h2pres (L + 4 * n) (Or.inr (by omega)),
      h1pres (L + 4 * n) (Or.inr (by omega))]
    exact hanc_rb _ (by omega)
  have hz3_or : readBit z3 (L + n + (n - 1)) =
      (List.range n).any (fun j => readBit z (r * n + j)) := by
    rw [h3pres (L + n + (n - 1)) (Or.inl (by omega)),
      h2pres (L + n + (n - 1)) (Or.inl (by omega)), h1val (n - 1) (by omega),
      Nat.sub_add_cancel hn]
  have hz3_and : readBit z3 (L + 3 * n + (n - 1)) =
      (List.range n).all (fun j => !readBit z (r * n + j) || readBit z (L + j)) := by
    rw [h3val (n - 1) (by omega), Nat.sub_add_cancel hn]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    have hjn : j < n := List.mem_range.mp hj
    have hlt1 : r * n + j < L + n := by
      have : r * n + n = (r + 1) * n := by ring
      omega
    rw [h2val j hjn, h1pres (r * n + j) (Or.inl hlt1), h1pres (L + j) (Or.inl (by omega))]
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
    List.all_nil, Bool.and_true, show L + 4 * n < L + 4 * n + 1 by omega, decide_true,
    Bool.true_and, and_true]
  rw [hz3_phase, hz3_or, hz3_and, Bool.false_xor]

private theorem readBit_classicalRun_allZeroDetectCodes {L n : ℕ} (hn : 1 ≤ n)
    (z : Fin (L + 4 * n + 1) → Bool)
    (hanc : ∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false) :
    readBit (GateCode.classicalRun (allZeroDetectCodes L n) z) 0 =
      (List.range n).all (fun j => !readBit z (L + j)) := by
  have hanc_rb : ∀ q, L + n ≤ q → readBit z q = false := by
    intro q hq
    by_cases hlt : q < L + 4 * n + 1
    · rw [readBit_of_lt _ hlt]; exact hanc ⟨q, hlt⟩ hq
    · rw [readBit_of_le _ (not_lt.mp hlt)]
  unfold allZeroDetectCodes negWorkCodes prefixAndCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append,
    GateCode.readBit_classicalRun_swapCodes (by omega) (by omega)]
  set z1 := GateCode.classicalRun ((List.range n).flatMap fun j =>
    [(false, L + 2 * n + j, []), (false, L + 2 * n + j, [L + j])]) z
  obtain ⟨h1pres, h1val⟩ := readBit_classicalRun_negWork_range L n z
    (fun j _ => hanc_rb _ (by omega)) n le_rfl
  obtain ⟨_, h2val⟩ := readBit_classicalRun_prefixAnd_range L n z1
    (fun j _ => by
      rw [h1pres (L + 3 * n + j) (Or.inr (by omega))]
      exact hanc_rb _ (by omega)) n le_rfl
  rw [h2val (n - 1) (by omega), Nat.sub_add_cancel hn]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [h1val j (List.mem_range.mp hj)]

/-! ### Embedded Working-Register State Semantics -/

/-- Embed an `n`-qubit state `ψ` into the working register `[L, L + n)` of a `(L + 4 * n + 1)`-qubit
system whose input register `[0, L)` holds `x` and whose ancillas `[L + n, L + 4 * n]` are `0`. -/
noncomputable def embedWorkState (L n : ℕ) (x : List Bool) (ψ : Qubits n) :
    Qubits (L + 4 * n + 1) :=
  WithLp.toLp 2 fun z =>
    if (∀ q : Fin L, z ⟨q.1, by omega⟩ = x.getD q.1 false) ∧
       (∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false) then
      ψ.ofLp (fun j : Fin n => z ⟨L + j.1, by omega⟩)
    else 0

private theorem embedWorkState_apply (L n : ℕ) (x : List Bool) (ψ : Qubits n)
    (z : Fin (L + 4 * n + 1) → Bool) :
    (embedWorkState L n x ψ).ofLp z =
      if (∀ q : Fin L, z ⟨q.1, by omega⟩ = x.getD q.1 false) ∧
         (∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false) then
        ψ.ofLp (fun j : Fin n => z ⟨L + j.1, by omega⟩)
      else 0 := by
  rfl

private def embedWorkBits (L n : ℕ) (x : List Bool) (w : Fin n → Bool) :
    Fin (L + 4 * n + 1) → Bool :=
  fun q =>
    if h1 : q.1 < L then x.getD q.1 false
    else if h2 : q.1 < L + n then w ⟨q.1 - L, by omega⟩
    else false

private theorem embedWorkState_ket (L n : ℕ) (x : List Bool) (w : Fin n → Bool) :
    embedWorkState L n x (ket w) = ket (embedWorkBits L n x w) := by
  ext z
  rw [embedWorkState_apply, ket_apply]
  by_cases hcond : (∀ q : Fin L, z ⟨q.1, by omega⟩ = x.getD q.1 false) ∧
      (∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false)
  · rw [ite_eq_left hcond, ket_apply]
    have heq : (fun j : Fin n => z ⟨L + j.1, by omega⟩) = w ↔ z = embedWorkBits L n x w := by
      constructor
      · intro hw
        funext q
        unfold embedWorkBits
        by_cases h1 : q.1 < L
        · simp only [h1, ↓reduceDIte]
          exact hcond.1 ⟨q.1, h1⟩
        · by_cases h2 : q.1 < L + n
          · simp only [h1, h2, ↓reduceDIte]
            have := congrFun hw ⟨q.1 - L, by omega⟩
            simpa [Nat.add_sub_cancel' (not_lt.mp h1)] using this
          · simp only [h1, h2, ↓reduceDIte]
            exact hcond.2 q (not_lt.mp h2)
      · intro hz
        funext j
        rw [hz]
        unfold embedWorkBits
        have h1 : ¬L + j.1 < L := by omega
        have h2 : L + j.1 < L + n := by omega
        simp [h1, h2]
    by_cases h1 : (fun j : Fin n => z ⟨L + j.1, by omega⟩) = w
    · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
  · rw [ite_eq_right hcond]
    have hne : z ≠ embedWorkBits L n x w := by
      intro hz
      apply hcond
      refine ⟨fun q => ?_, fun q hq => ?_⟩
      · rw [hz]; unfold embedWorkBits; simp [q.isLt]
      · rw [hz]; unfold embedWorkBits
        have h1 : ¬q.1 < L := by omega
        have h2 : ¬q.1 < L + n := by omega
        simp [h1, h2]
    rw [ket_apply, ite_eq_right hne]

private theorem embedWorkState_linear_expand (L n : ℕ) (x : List Bool) (ψ : Qubits n) :
    embedWorkState L n x ψ = ∑ w : Fin n → Bool, ψ.ofLp w • ket (embedWorkBits L n x w) := by
  have hψ : ψ = ∑ w : Fin n → Bool, ψ.ofLp w • ket w := by
    ext y
    simp [ket_apply]
  ext z
  rw [embedWorkState_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases hcond : (∀ q : Fin L, z ⟨q.1, by omega⟩ = x.getD q.1 false) ∧
      (∀ q : Fin (L + 4 * n + 1), L + n ≤ q.1 → z q = false)
  · rw [ite_eq_left hcond]
    set w0 : Fin n → Bool := fun j => z ⟨L + j.1, by omega⟩
    rw [Finset.sum_eq_single w0]
    · have hz0 : z = embedWorkBits L n x w0 := by
        funext q
        unfold embedWorkBits
        by_cases h1 : q.1 < L
        · simp only [h1, ↓reduceDIte]; exact hcond.1 ⟨q.1, h1⟩
        · by_cases h2 : q.1 < L + n
          · simp only [h1, h2, ↓reduceDIte, w0]
            exact congrArg z (Fin.ext (show q.1 = L + (q.1 - L) by omega))
          · simp only [h1, h2, ↓reduceDIte]; exact hcond.2 q (not_lt.mp h2)
      rw [ite_eq_left hz0, mul_one]
    · intro w _ hne
      have hzne : z ≠ embedWorkBits L n x w := by
        intro hz
        apply hne
        funext j
        dsimp only [w0]
        rw [hz]
        unfold embedWorkBits
        simp [show ¬L + j.1 < L by omega, show L + j.1 < L + n by omega]
      rw [ite_eq_right hzne, mul_zero]
    · intro hw0; exact absurd (mem_univ w0) hw0
  · rw [ite_eq_right hcond]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hzne : z ≠ embedWorkBits L n x w := by
      intro hz
      apply hcond
      refine ⟨fun q => ?_, fun q hq => ?_⟩
      · rw [hz]; unfold embedWorkBits; simp [q.isLt]
      · rw [hz]; unfold embedWorkBits
        simp [show ¬q.1 < L by omega, show ¬q.1 < L + n by omega]
    rw [ite_eq_right hzne, mul_zero]

private theorem eval_phaseKickbackCodes_ket {W q : ℕ} (hq : q < W) (y : Fin W → Bool) :
    (Circuit.ofCodes W (phaseKickbackCodes q)).eval (ket y) =
      (((if y ⟨q, hq⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ)) • ket y := by
  have hH_wf : GateCode.WellFormed W (true, q, []) := by simp [GateCode.WellFormed, hq]
  have hX_wf : GateCode.WellFormed W (false, q, []) := by simp [GateCode.WellFormed, hq]
  obtain ⟨pgH, hpgH⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hH_wf)
  obtain ⟨pgX, hpgX⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hX_wf)
  have hpgH_eq : pgH.matrix = singleHadamard W ⟨q, hq⟩ := by
    apply unitary_eq_of_eval_ket; intro z
    change pgH.eval (ket z) = _
    rw [GateCode.eval_toPlacedGate_hadamard_ket hpgH hq z, singleHadamard_eval_ket]
    refine sum_congr rfl fun c _ => ?_; congr 1; cases z ⟨q, hq⟩ && c <;> simp
  have hpgX_eq : pgX.matrix = pauliXUnitary W ⟨q, hq⟩ := by
    apply unitary_eq_of_eval_ket; intro z
    change pgX.eval (ket z) = _
    rw [GateCode.eval_toPlacedGate_ket hpgX hq z, pauliXUnitary_eval_ket]
    simp
  have hof : Circuit.ofCodes W (phaseKickbackCodes q) = [pgH, pgX, pgH] := by
    simp [phaseKickbackCodes, Circuit.ofCodes, hpgH, hpgX]
  rw [hof]
  simp only [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, hpgH_eq, hpgX_eq]
  rw [← unitaryEquiv_mul, ← unitaryEquiv_mul]
  have hHXH :
      singleHadamard W ⟨q, hq⟩ * pauliXUnitary W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩ =
        diagZ W ⟨q, hq⟩ := by
    have hconj :
        singleHadamard W ⟨q, hq⟩ * diagZ W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩ =
          pauliXUnitary W ⟨q, hq⟩ := by
      apply Subtype.ext
      ext u z
      simp only [Submonoid.coe_mul, Matrix.mul_apply, pauliXUnitary_apply]
      have hmid : ∀ v : Fin W → Bool,
          (∑ t : Fin W → Bool,
            (singleHadamard W ⟨q, hq⟩ : Matrix _ _ ℂ) u t *
              (diagZ W ⟨q, hq⟩ : Matrix _ _ ℂ) t v) =
            (singleHadamard W ⟨q, hq⟩ : Matrix _ _ ℂ) u v *
              (((if v ⟨q, hq⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ)) := fun v => by
        rw [Finset.sum_eq_single v]
        · rw [diagZ_apply, ite_eq_left rfl]
        · intro t _ htv; rw [diagZ_apply, ite_eq_right htv, mul_zero]
        · intro hv; exact absurd (mem_univ v) hv
      simp_rw [hmid]
      by_cases hagree : ∀ r, r ≠ ⟨q, hq⟩ → u r = z r
      · have hv_supp : ∀ v : Fin W → Bool,
            v ≠ Function.update z ⟨q, hq⟩ false → v ≠ Function.update z ⟨q, hq⟩ true →
              (singleHadamard W ⟨q, hq⟩ : Matrix _ _ ℂ) u v *
                (((if v ⟨q, hq⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ)) *
                (singleHadamard W ⟨q, hq⟩ : Matrix _ _ ℂ) v z = 0 := by
          intro v hvf hvt
          have hnot : ¬∀ r, r ≠ ⟨q, hq⟩ → v r = z r := by
            intro hall
            cases hvq : v ⟨q, hq⟩
            · apply hvf; funext r
              by_cases hr : r = ⟨q, hq⟩
              · subst hr; simp [hvq]
              · rw [Function.update_of_ne hr]; exact hall r hr
            · apply hvt; funext r
              by_cases hr : r = ⟨q, hq⟩
              · subst hr; simp [hvq]
              · rw [Function.update_of_ne hr]; exact hall r hr
          rw [singleHadamard_apply (y := v) (x := z), ite_eq_right hnot, mul_zero]
        have hpair_ne : Function.update z ⟨q, hq⟩ false ≠ Function.update z ⟨q, hq⟩ true := by
          intro h; have := congrFun h ⟨q, hq⟩; simp at this
        rw [← Finset.sum_subset (s₁ := {Function.update z ⟨q, hq⟩ false,
            Function.update z ⟨q, hq⟩ true}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpair_ne, singleHadamard_apply, singleHadamard_apply,
            singleHadamard_apply, singleHadamard_apply]
          have ha1 : ∀ r, r ≠ ⟨q, hq⟩ → u r = Function.update z ⟨q, hq⟩ false r :=
            fun r hr => by rw [Function.update_of_ne hr]; exact hagree r hr
          have ha2 : ∀ r, r ≠ ⟨q, hq⟩ → Function.update z ⟨q, hq⟩ false r = z r :=
            fun r hr => Function.update_of_ne hr _ _
          have ha3 : ∀ r, r ≠ ⟨q, hq⟩ → u r = Function.update z ⟨q, hq⟩ true r :=
            fun r hr => by rw [Function.update_of_ne hr]; exact hagree r hr
          have ha4 : ∀ r, r ≠ ⟨q, hq⟩ → Function.update z ⟨q, hq⟩ true r = z r :=
            fun r hr => Function.update_of_ne hr _ _
          rw [ite_eq_left ha1, ite_eq_left ha2, ite_eq_left ha3, ite_eq_left ha4]
          simp only [Function.update_self, Function.eq_update_iff]
          have htrue : (∀ r, ¬r = ⟨q, hq⟩ → u r = z r) ↔ True := iff_true_intro hagree
          simp only [htrue, and_true]
          have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
            have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
            have h2c : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) :=
              congrArg ((↑) : ℝ → ℂ) h2
            simpa using h2c
          cases u ⟨q, hq⟩ <;> cases z ⟨q, hq⟩ <;> simp
          · linear_combination 2 * hsq
          · linear_combination 2 * hsq
        · intro v _ hvm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvm
          exact hv_supp v hvm.1 hvm.2
      · have hne : u ≠ Function.update z ⟨q, hq⟩ (!z ⟨q, hq⟩) := by
          intro h; apply hagree; intro r hr; rw [h, Function.update_of_ne hr]
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases h1 : ∀ r, r ≠ ⟨q, hq⟩ → v r = z r
        · have h2 : ¬∀ r, r ≠ ⟨q, hq⟩ → u r = v r := fun hu =>
            hagree fun r hr => (hu r hr).trans (h1 r hr)
          rw [singleHadamard_apply (y := u) (x := v), ite_eq_right h2, zero_mul, zero_mul]
        · rw [singleHadamard_apply (y := v) (x := z), ite_eq_right h1, mul_zero]
    calc
      singleHadamard W ⟨q, hq⟩ * pauliXUnitary W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩
          = singleHadamard W ⟨q, hq⟩ *
              (singleHadamard W ⟨q, hq⟩ * diagZ W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩) *
              singleHadamard W ⟨q, hq⟩ := by rw [hconj]
      _ = (singleHadamard W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩) * diagZ W ⟨q, hq⟩ *
            (singleHadamard W ⟨q, hq⟩ * singleHadamard W ⟨q, hq⟩) := by simp only [mul_assoc]
      _ = diagZ W ⟨q, hq⟩ := by rw [singleHadamard_mul_self, one_mul, mul_one]
  rw [hHXH, diagZ_eval_ket]

private theorem eval_hadamardWorkCodes_embedWorkState (L n : ℕ) (x : List Bool) (ψ : Qubits n) :
    (Circuit.ofCodes (L + 4 * n + 1) (hadamardWorkCodes L n)).eval (embedWorkState L n x ψ) =
      embedWorkState L n x (unitaryEquiv (hadamardLayer n) ψ) := by
  have hsingle : ∀ (j : Fin n) (φ : Qubits n),
      (Circuit.ofCodes (L + 4 * n + 1) [(true, L + j.1, [])]).eval (embedWorkState L n x φ) =
        embedWorkState L n x (unitaryEquiv (singleHadamard n j) φ) := by
    intro j φ
    have hwf : GateCode.WellFormed (L + 4 * n + 1) (true, L + j.1, []) := by
      simp [GateCode.WellFormed]; omega
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
    have hof : Circuit.ofCodes (L + 4 * n + 1) [(true, L + j.1, [])] = [pg] := by
      simp [Circuit.ofCodes, hpg]
    rw [hof, Circuit.eval_cons, Circuit.eval_nil]
    rw [embedWorkState_linear_expand L n x φ, map_sum]
    have hφ : φ = ∑ w : Fin n → Bool, φ.ofLp w • ket w := by ext u; simp [ket_apply]
    conv_rhs => rw [hφ, map_sum]
    have hlin : ∀ {ι : Type} (s : Finset ι) (f : ι → Qubits n),
        embedWorkState L n x (∑ w ∈ s, f w) = ∑ w ∈ s, embedWorkState L n x (f w) := by
      intro ι s f
      ext z
      simp only [embedWorkState_apply, WithLp.ofLp_sum, Finset.sum_apply]
      split_ifs <;> simp
    have hsmul : ∀ (c : ℂ) (v : Qubits n),
        embedWorkState L n x (c • v) = c • embedWorkState L n x v := by
      intro c v; ext z
      simp only [embedWorkState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hlin]
    refine sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, hsmul]
    congr 1
    rw [GateCode.eval_toPlacedGate_hadamard_ket hpg (by omega : L + j.1 < L + 4 * n + 1),
      singleHadamard_eval_ket, hlin]
    refine sum_congr rfl fun c _ => ?_
    rw [hsmul, embedWorkState_ket]
    have hbit : embedWorkBits L n x w ⟨L + j.1, by omega⟩ = w j := by
      unfold embedWorkBits
      simp [show ¬L + j.1 < L by omega, show L + j.1 < L + n by omega]
    have hupd :
        Function.update (embedWorkBits L n x w) ⟨L + j.1, by omega⟩ c =
          embedWorkBits L n x (Function.update w j c) := by
      funext q
      by_cases hq : q = ⟨L + j.1, by omega⟩
      · subst hq
        rw [Function.update_self]
        unfold embedWorkBits
        simp [show ¬L + j.1 < L by omega, show L + j.1 < L + n by omega]
      · rw [Function.update_of_ne hq]
        unfold embedWorkBits
        by_cases h1 : q.1 < L
        · simp [h1]
        · by_cases h2 : q.1 < L + n
          · simp only [h1, h2, ↓reduceDIte]
            have hne : (⟨q.1 - L, by omega⟩ : Fin n) ≠ j := by
              intro heq; apply hq; apply Fin.ext
              have := congrArg Fin.val heq; simp only at this ⊢; omega
            rw [Function.update_of_ne hne]
          · simp [h1, h2]
    rw [hbit, hupd]
    congr 1
    cases w j && c <;> simp
  have hrange : ∀ (t : ℕ) (ht : t ≤ n),
      (Circuit.ofCodes (L + 4 * n + 1)
          ((List.range t).map (fun j => (true, L + j, [])))).eval (embedWorkState L n x ψ) =
        embedWorkState L n x (unitaryEquiv (hadamardRange n t ht) ψ) := by
    intro t ht
    induction t with
    | zero =>
      simp [Circuit.ofCodes, hadamardRange_zero]
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, Circuit.ofCodes_append,
        Circuit.eval_append, ih (by omega), hsingle ⟨t, ht⟩, ← unitaryEquiv_mul,
        ← hadamardRange_succ n t ht]
  simpa [hadamardWorkCodes, hadamardRange_eq_hadamardLayer] using hrange n le_rfl

private theorem eval_layerOracleCodes_embedWorkState (inst : MultiHotInstance) (hn : 1 ≤ inst.n)
    (r : Fin inst.k) (ψ : Qubits inst.n) :
    (Circuit.ofCodes (inst.encode.length + 4 * inst.n + 1)
        (layerOracleCodes inst.encode.length inst.n r.1)).eval
        (embedWorkState inst.encode.length inst.n inst.encode ψ) =
      embedWorkState inst.encode.length inst.n inst.encode
        (unitaryEquiv (diagPhaseUnitary (inst.funcs r) (inst.funcs_isSignValued r)) ψ) := by
  set L := inst.encode.length
  set W := L + 4 * inst.n + 1
  have hrL : (r.1 + 1) * inst.n ≤ L := by
    have hL : L = Nat.pair inst.n inst.k := MultiHotInstance.length_encode inst
    rw [hL]
    exact (Nat.mul_le_mul_right inst.n r.isLt).trans (MultiHotInstance.mul_le_pair inst.n inst.k)
  have hcl : GateCode.IsClassical W (layerComputeCodes L inst.n r.1) :=
    isClassical_layerComputeCodes hn hrL
  have hlin : ∀ (s : Finset (Fin inst.n → Bool)) (f : (Fin inst.n → Bool) → Qubits inst.n),
      embedWorkState L inst.n inst.encode (∑ w ∈ s, f w) =
        ∑ w ∈ s, embedWorkState L inst.n inst.encode (f w) := by
    intro s f; ext z
    simp only [embedWorkState_apply, WithLp.ofLp_sum, Finset.sum_apply]
    split_ifs <;> simp
  have hsmul : ∀ (c : ℂ) (v : Qubits inst.n),
      embedWorkState L inst.n inst.encode (c • v) = c • embedWorkState L inst.n inst.encode v := by
    intro c v; ext z
    simp only [embedWorkState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [embedWorkState_linear_expand L inst.n inst.encode ψ, map_sum]
  have hψ : ψ = ∑ w : Fin inst.n → Bool, ψ.ofLp w • ket w := by ext u; simp [ket_apply]
  conv_rhs => rw [hψ, map_sum, hlin]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul, map_smul, hsmul]
  congr 1
  rw [diagPhaseUnitary_eval_ket, hsmul, embedWorkState_ket]
  set y := embedWorkBits L inst.n inst.encode w
  set C := layerComputeCodes L inst.n r.1
  unfold layerOracleCodes
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append, Circuit.eval_append]
  have hCy : (Circuit.ofCodes W C).eval (ket y) = ket (GateCode.classicalRun C y) :=
    Circuit.eval_ofCodes_ket hcl y
  have hkick :
      (Circuit.ofCodes W (phaseKickbackCodes (L + 4 * inst.n))).eval
          (ket (GateCode.classicalRun C y)) =
        (((if readBit (GateCode.classicalRun C y) (L + 4 * inst.n) then (-1 : ℝ) else 1 : ℝ) : ℂ)) •
          ket (GateCode.classicalRun C y) := by
    rw [eval_phaseKickbackCodes_ket (by omega : L + 4 * inst.n < W),
      readBit_of_lt _ (by omega : L + 4 * inst.n < W)]
  have huncomp :
      (Circuit.ofCodes W C.reverse).eval ((Circuit.ofCodes W C).eval (ket y)) = ket y := by
    have hmul :
        star (Circuit.matrix (Circuit.ofCodes W C)) * Circuit.matrix (Circuit.ofCodes W C) = 1 :=
      Subtype.ext (Unitary.star_mul_self_of_mem (Circuit.matrix (Circuit.ofCodes W C)).2)
    rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, circuit_matrix_ofCodes_reverse, hmul,
      unitaryEquiv_one]
  rw [hCy, hkick, ← hCy, map_smul, huncomp]
  congr 1
  have hanc : ∀ q : Fin W, L + inst.n ≤ q.1 → y q = false := by
    intro q hq; dsimp only [y, embedWorkBits]
    simp [show ¬q.1 < L by omega, show ¬q.1 < L + inst.n by omega]
  have hrb := readBit_classicalRun_layerComputeCodes hn hrL y hanc
  have hread_x : ∀ j : Fin inst.n, readBit y (r.1 * inst.n + j.1) = inst.bits r j := by
    intro j
    have hltL : r.1 * inst.n + j.1 < L := by
      have : r.1 * inst.n + inst.n = (r.1 + 1) * inst.n := by ring
      omega
    rw [readBit_of_lt _ (by omega : r.1 * inst.n + j.1 < W)]
    dsimp only [y, embedWorkBits]
    simp only [hltL, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hltL, Option.getD_some]
    exact MultiHotInstance.encode_getElem_of_lt inst r j
  have hread_w : ∀ j : Fin inst.n, readBit y (L + j.1) = w j := by
    intro j
    rw [readBit_of_lt _ (by omega : L + j.1 < W)]
    dsimp only [y, embedWorkBits]
    simp [show ¬L + j.1 < L by omega, show L + j.1 < L + inst.n by omega]
  have hbool_iff :
      readBit (GateCode.classicalRun C y) (L + 4 * inst.n) = true ↔
        (monomialSupport (inst.bits r)).Nonempty ∧
          ∀ j ∈ monomialSupport (inst.bits r), w j = true := by
    rw [hrb, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨⟨j, hj, hxj⟩, hall⟩
      have hjn : j < inst.n := List.mem_range.mp hj
      refine ⟨⟨⟨j, hjn⟩, ?_⟩, fun i hi => ?_⟩
      · rw [mem_monomialSupport_iff, ← hread_x ⟨j, hjn⟩]; exact hxj
      · have hbi : inst.bits r i = true := mem_monomialSupport_iff.mp hi
        have h1 := hall i.1 (List.mem_range.mpr i.isLt)
        rw [hread_x i, hread_w i, hbi] at h1
        simpa using h1
    · rintro ⟨⟨j0, hj0⟩, hall⟩
      refine ⟨⟨j0.1, List.mem_range.mpr j0.isLt, ?_⟩, fun j hj => ?_⟩
      · rw [hread_x j0]; exact mem_monomialSupport_iff.mp hj0
      · have hjn : j < inst.n := List.mem_range.mp hj
        rw [hread_x ⟨j, hjn⟩, hread_w ⟨j, hjn⟩]
        cases hbj : inst.bits r ⟨j, hjn⟩
        · simp
        · have hwj : w ⟨j, hjn⟩ = true := hall ⟨j, hjn⟩ (mem_monomialSupport_iff.mpr hbj)
          simp [hwj]
  rw [MultiHotInstance.funcs_apply]
  by_cases hcond : (monomialSupport (inst.bits r)).Nonempty ∧
      ∀ j ∈ monomialSupport (inst.bits r), w j = true
  · rw [monomialBoolFun_of_nonempty hcond.1, ite_eq_left hcond.2, hbool_iff.mpr hcond]; simp
  · have hbf : readBit (GateCode.classicalRun C y) (L + 4 * inst.n) = false :=
      Bool.eq_false_iff.mpr (mt hbool_iff.mp hcond)
    rw [hbf]
    by_cases hne : (monomialSupport (inst.bits r)).Nonempty
    · have hnotall : ¬∀ j ∈ monomialSupport (inst.bits r), w j = true := fun h => hcond ⟨hne, h⟩
      rw [monomialBoolFun_of_nonempty hne, ite_eq_right hnotall]; simp
    · rw [monomialBoolFun_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]; simp

private theorem eval_forrelationBodyCodes_embedWorkState (inst : MultiHotInstance)
    (hn : 1 ≤ inst.n) :
    (Circuit.ofCodes (inst.encode.length + 4 * inst.n + 1)
        (forrelationBodyCodes inst.encode.length inst.n inst.k)).eval
        (embedWorkState inst.encode.length inst.n inst.encode (ket (zeroBits inst.n))) =
      embedWorkState inst.encode.length inst.n inst.encode inst.featureState := by
  set L := inst.encode.length
  set n := inst.n
  set W := L + 4 * n + 1
  have hprefix : ∀ (t : ℕ) (ht : t ≤ inst.k),
      (Circuit.ofCodes W (forrelationBodyCodes L n t)).eval
          (embedWorkState L n inst.encode (ket (zeroBits n))) =
        embedWorkState L n inst.encode
          (unitaryEquiv
            (forrelationUnitary
              (fun i : Fin t => inst.funcs ⟨i.1, lt_of_lt_of_le i.isLt ht⟩)
              (fun i => inst.funcs_isSignValued ⟨i.1, lt_of_lt_of_le i.isLt ht⟩))
            (ket (zeroBits n))) := by
    intro t ht
    induction t with
    | zero =>
      unfold forrelationBodyCodes
      simp only [List.range_zero, List.flatMap_nil, List.append_nil, forrelationUnitary_zero]
      exact eval_hadamardWorkCodes_embedWorkState L n inst.encode (ket (zeroBits n))
    | succ t ih =>
      unfold forrelationBodyCodes
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Circuit.ofCodes_append, Circuit.eval_append]
      change (Circuit.ofCodes W (forrelationLayerCodes L n t)).eval
          ((Circuit.ofCodes W (forrelationBodyCodes L n t)).eval
            (embedWorkState L n inst.encode (ket (zeroBits n)))) = _
      rw [ih (by omega)]
      unfold forrelationLayerCodes
      rw [Circuit.ofCodes_append, Circuit.eval_append,
        eval_layerOracleCodes_embedWorkState inst hn ⟨t, ht⟩,
        eval_hadamardWorkCodes_embedWorkState]
      congr 1
      rw [forrelationUnitary_succ, unitaryEquiv_mul, unitaryEquiv_mul]
      rfl
  rw [hprefix inst.k le_rfl]
  congr 1
  rw [MultiHotInstance.featureState_eq, MultiHotInstance.unitary_eq]

/-! ### Main Evaluation Theorem (`acceptProb = inst.phi ^ 2`) -/

/-- **Exact `k`-Forrelation quantum evaluation theorem**: for every `MultiHotInstance` with
`1 ≤ inst.n`, the explicit evaluation circuit `forrelationEvalCodes` on `forrelationEvalWidth`
qubits accepts `encMultiHot inst` with probability **identically** equal to `inst.phi ^ 2`. -/
theorem acceptProb_forrelationEvalCodes (inst : MultiHotInstance) (hn : 1 ≤ inst.n) :
    Cslib.Quantum.acceptProb
        (forrelationEvalWidth (encMultiHot inst).length)
        (forrelationEvalCodes (encMultiHot inst).length)
        (encMultiHot inst) =
      inst.phi ^ 2 := by
  set L := inst.encode.length
  set n := inst.n
  set k := inst.k
  set W := L + 4 * n + 1
  have hLpair : L = Nat.pair n k := MultiHotInstance.length_encode inst
  have hunpair : Nat.unpair L = (n, k) := by rw [hLpair, Nat.unpair_pair]
  have hW : forrelationEvalWidth (encMultiHot inst).length = W := by
    rw [encMultiHot_apply]
    change L + 4 * (Nat.unpair L).1 + 1 = W
    rw [hunpair]
  have hcodes :
      forrelationEvalCodes (encMultiHot inst).length =
        forrelationBodyCodes L n k ++ allZeroDetectCodes L n := by
    rw [encMultiHot_apply]
    change (let p := Nat.unpair L
      if p.1 = 0 then [] else forrelationBodyCodes L p.1 p.2 ++ allZeroDetectCodes L p.1) = _
    rw [hunpair]
    simp [show n ≠ 0 by omega]
  rw [hW, hcodes, encMultiHot_apply]
  unfold Cslib.Quantum.acceptProb Circuit.run
  rw [Circuit.ofCodes_append, Circuit.eval_append]
  have hinit :
      ket (inputState W inst.encode) = embedWorkState L n inst.encode (ket (zeroBits n)) := by
    rw [embedWorkState_ket]
    congr 1
    funext q
    unfold inputState embedWorkBits
    by_cases h1 : q.1 < L
    · simp [h1]
    · have hget : inst.encode[q.1]?.getD false = false := by
        simp [List.getElem?_eq_none (not_lt.mp h1)]
      by_cases h2 : q.1 < L + n
      · simp [h1, h2, hget, zeroBits_apply]
      · simp [h1, h2, hget]
  rw [hinit, eval_forrelationBodyCodes_embedWorkState inst hn,
    Circuit.measureProb_eval_ofCodes (isClassical_allZeroDetectCodes hn)]
  set z0 := embedWorkBits L n inst.encode (zeroBits n)
  rw [Finset.sum_eq_single z0]
  · have hanc0 : ∀ q : Fin W, L + n ≤ q.1 → z0 q = false := by
      intro q hq; dsimp only [z0, embedWorkBits]
      simp [show ¬q.1 < L by omega, show ¬q.1 < L + n by omega]
    have hacc : GateCode.classicalRun (allZeroDetectCodes L n) z0 ∈ accepting W := by
      rw [mem_accepting (by omega : 0 < W),
        ← readBit_of_lt (GateCode.classicalRun (allZeroDetectCodes L n) z0) (by omega : 0 < W),
        readBit_classicalRun_allZeroDetectCodes hn z0 hanc0, List.all_eq_true]
      intro j hj
      have hjn : j < n := List.mem_range.mp hj
      rw [readBit_of_lt _ (by omega : L + j < W)]
      dsimp only [z0, embedWorkBits]
      simp [show ¬L + j < L by omega, show L + j < L + n by omega, zeroBits_apply]
    have hcond0 :
        (∀ q : Fin L, z0 ⟨q.1, by omega⟩ = inst.encode.getD q.1 false) ∧
          (∀ q : Fin W, L + n ≤ q.1 → z0 q = false) := by
      refine ⟨fun q => ?_, hanc0⟩
      dsimp only [z0, embedWorkBits]; simp [q.isLt]
    have hwork0 : (fun j : Fin n => z0 ⟨L + j.1, by omega⟩) = zeroBits n := by
      funext j; dsimp only [z0, embedWorkBits]
      simp [show ¬L + j.1 < L by omega, show L + j.1 < L + n by omega]
    rw [ite_eq_left hacc, embedWorkState_apply, ite_eq_left hcond0, hwork0,
      MultiHotInstance.featureState_apply_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro z _ hzne
    by_cases hcond :
        (∀ q : Fin L, z ⟨q.1, by omega⟩ = inst.encode.getD q.1 false) ∧
          (∀ q : Fin W, L + n ≤ q.1 → z q = false)
    · have hnotacc : GateCode.classicalRun (allZeroDetectCodes L n) z ∉ accepting W := by
        intro hacc
        rw [mem_accepting (by omega : 0 < W),
          ← readBit_of_lt (GateCode.classicalRun (allZeroDetectCodes L n) z) (by omega : 0 < W),
          readBit_classicalRun_allZeroDetectCodes hn z hcond.2, List.all_eq_true] at hacc
        apply hzne
        funext q
        dsimp only [z0, embedWorkBits]
        by_cases h1 : q.1 < L
        · simp only [h1, ↓reduceDIte]; exact hcond.1 ⟨q.1, h1⟩
        · by_cases h2 : q.1 < L + n
          · simp only [h1, h2, ↓reduceDIte, zeroBits_apply]
            have hq := hacc (q.1 - L) (List.mem_range.mpr (by omega))
            rw [readBit_of_lt _ (by omega : L + (q.1 - L) < W)] at hq
            have hidx : (⟨L + (q.1 - L), by omega⟩ : Fin W) = q :=
              Fin.ext (show L + (q.1 - L) = q.1 by omega)
            rw [hidx] at hq
            simpa using hq
          · simp only [h1, h2, ↓reduceDIte]; exact hcond.2 q (not_lt.mp h2)
      rw [ite_eq_right hnotacc]
    · rw [embedWorkState_apply, ite_eq_right hcond, norm_zero, zero_pow (by decide : 2 ≠ 0),
        ite_self]
  · intro hz0; exact absurd (mem_univ z0) hz0

/-! ### Polynomial-Time Uniformity (`forrelationEvalFamily : UniformCircuitFamily`) -/

private theorem length_filter_sq_le (L : ℕ) :
    ∀ M : ℕ, ((List.range M).filter (fun m => decide (m * m ≤ L))).length =
      min M (Nat.sqrt L + 1) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
      List.filter_nil]
    have hiff : M * M ≤ L ↔ M ≤ Nat.sqrt L := Nat.le_sqrt.symm
    by_cases h : M * M ≤ L
    · have hle : M ≤ Nat.sqrt L := hiff.mp h
      simp [h]; omega
    · have hgt : Nat.sqrt L < M := not_le.mp (mt hiff.mpr h)
      simp [h]; omega

private theorem sqrt_eq_filter_length (L : ℕ) :
    Nat.sqrt L = ((List.range (L + 1)).filter (fun m => decide (m * m ≤ L))).length - 1 := by
  rw [length_filter_sq_le L (L + 1)]
  have hle : Nat.sqrt L ≤ L := Nat.sqrt_le_self L
  omega

private theorem computableInPolyTime_sqrt :
    Turing.MultiTapeTM.ComputableInPolyTime Nat.sqrt
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have h : ComputableInPolyTime
      (fun L : ℕ => ((List.range (L + 1)).filter (fun m => decide (m * m ≤ L))).length - 1)
      encUnary encUnary := by
    fun_prop
  convert h using 1
  funext L
  exact sqrt_eq_filter_length L

private theorem computableInPolyTime_unpair :
    Turing.MultiTapeTM.ComputableInPolyTime Nat.unpair
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hsqrt := computableInPolyTime_sqrt
  have hleft : ComputableInPolyTime
      (fun L : ℕ => (L - Nat.sqrt L * Nat.sqrt L, Nat.sqrt L))
      encUnary (encPair encUnary encUnary) := by
    have h1 : ComputableInPolyTime (fun L : ℕ => L - Nat.sqrt L * Nat.sqrt L)
        encUnary encUnary := by fun_prop
    exact h1.prod hsqrt
  have hright : ComputableInPolyTime
      (fun L : ℕ => (Nat.sqrt L, L - Nat.sqrt L * Nat.sqrt L - Nat.sqrt L))
      encUnary (encPair encUnary encUnary) := by
    have h2 : ComputableInPolyTime
        (fun L : ℕ => L - Nat.sqrt L * Nat.sqrt L - Nat.sqrt L) encUnary encUnary := by
      fun_prop
    exact hsqrt.prod h2
  have hcond : ComputableInPolyTime
      (fun L : ℕ => decide (L - Nat.sqrt L * Nat.sqrt L < Nat.sqrt L)) encUnary encBool := by
    fun_prop
  have hite := hcond.ite' hleft hright
  convert hite using 1
  funext L
  by_cases h : L - Nat.sqrt L * Nat.sqrt L < Nat.sqrt L <;> simp [Nat.unpair, h]

private theorem computableInPolyTime_forrelationEvalWidth :
    Turing.MultiTapeTM.ComputableInPolyTime forrelationEvalWidth
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hunp := computableInPolyTime_unpair
  unfold forrelationEvalWidth
  fun_prop

private theorem computableInPolyTime_hadamardWorkCodes :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => hadamardWorkCodes p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  unfold hadamardWorkCodes
  fun_prop

private theorem computableInPolyTime_prefixOrStepCodes :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => prefixOrStepCodes p.1.1.1 p.1.1.2 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hcond : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2 == 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => [(false, p.1.1.1 + p.1.1.2, [p.1.2 * p.1.1.2])])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList encGateCode) := by fun_prop
  have hpos : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        [ (false, p.1.1.1 + p.1.1.2 + p.2, [p.1.1.1 + p.1.1.2 + (p.2 - 1)]),
          (false, p.1.1.1 + p.1.1.2 + p.2, [p.1.2 * p.1.1.2 + p.2]),
          (false, p.1.1.1 + p.1.1.2 + p.2,
            [p.1.1.1 + p.1.1.2 + (p.2 - 1), p.1.2 * p.1.1.2 + p.2]) ])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList encGateCode) := by fun_prop
  have hite := hcond.ite' hzero hpos
  convert hite using 1
  funext p
  unfold prefixOrStepCodes
  by_cases h0 : p.2 = 0 <;> simp [h0]

private theorem computableInPolyTime_prefixOrCodes :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => prefixOrCodes p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hstep := computableInPolyTime_prefixOrStepCodes
  unfold prefixOrCodes
  exact flatMapWithInput (by fun_prop) hstep

private theorem computableInPolyTime_impCodes :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => impCodes p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  unfold impCodes impStepCodes
  fun_prop

private theorem computableInPolyTime_prefixAndStepCodes :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => prefixAndStepCodes p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hcond : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 == 0)
      (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [(false, p.1.1 + 3 * p.1.2, [p.1.1 + 2 * p.1.2])])
      (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by fun_prop
  have hpos : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [(false, p.1.1 + 3 * p.1.2 + p.2,
          [p.1.1 + 3 * p.1.2 + (p.2 - 1), p.1.1 + 2 * p.1.2 + p.2])])
      (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by fun_prop
  have hite := hcond.ite' hzero hpos
  convert hite using 1
  funext p
  unfold prefixAndStepCodes
  by_cases h0 : p.2 = 0 <;> simp [h0]

private theorem computableInPolyTime_prefixAndCodes :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => prefixAndCodes p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hstep := computableInPolyTime_prefixAndStepCodes
  unfold prefixAndCodes
  exact flatMapWithInput (by fun_prop) hstep

private theorem computableInPolyTime_layerComputeCodes :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => layerComputeCodes p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have h1 := computableInPolyTime_prefixOrCodes
  have h2 := computableInPolyTime_impCodes
  have h3 := computableInPolyTime_prefixAndCodes.comp (fst (encPair encUnary encUnary) encUnary)
  unfold layerComputeCodes
  fun_prop

private theorem computableInPolyTime_forrelationLayerCodes :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => forrelationLayerCodes p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hcomp := computableInPolyTime_layerComputeCodes
  have hhad := computableInPolyTime_hadamardWorkCodes.comp
    (fst (encPair encUnary encUnary) encUnary)
  unfold forrelationLayerCodes layerOracleCodes phaseKickbackCodes
  fun_prop

private theorem computableInPolyTime_forrelationEvalCodes :
    Turing.MultiTapeTM.ComputableInPolyTime forrelationEvalCodes
      Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList encGateCode) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hunp := computableInPolyTime_unpair
  have hhad := computableInPolyTime_hadamardWorkCodes
  have hlayer := computableInPolyTime_forrelationLayerCodes
  have hpand := computableInPolyTime_prefixAndCodes
  have hbody : ComputableInPolyTime
      (fun L : ℕ => forrelationBodyCodes L (Nat.unpair L).1 (Nat.unpair L).2)
      encUnary (encList encGateCode) := by
    have h1 : ComputableInPolyTime
        (fun L : ℕ => hadamardWorkCodes L (Nat.unpair L).1) encUnary (encList encGateCode) :=
      hhad.comp (id'.prod hunp.fst')
    have h2 : ComputableInPolyTime
        (fun L : ℕ => (List.range (Nat.unpair L).2).flatMap
          (forrelationLayerCodes L (Nat.unpair L).1))
        encUnary (encList encGateCode) := by
      refine flatMapWithInput (range.comp hunp.snd') ?_
      have harg : ComputableInPolyTime
          (fun p : ℕ × ℕ => ((p.1, (Nat.unpair p.1).1), p.2))
          (encPair encUnary encUnary) (encPair (encPair encUnary encUnary) encUnary) := by
        have hfst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
            (encPair encUnary encUnary) encUnary := fst encUnary encUnary
        exact (hfst.prod (hunp.fst'.comp hfst)).prod (snd encUnary encUnary)
      simpa only [Function.comp_def] using hlayer.comp harg
    unfold forrelationBodyCodes
    simpa only [Function.comp_def] using (listAppend encGateCode).comp (h1.prod h2)
  have hdet : ComputableInPolyTime
      (fun L : ℕ => allZeroDetectCodes L (Nat.unpair L).1)
      encUnary (encList encGateCode) := by
    have hneg : ComputableInPolyTime
        (fun L : ℕ => negWorkCodes L (Nat.unpair L).1) encUnary (encList encGateCode) := by
      unfold negWorkCodes
      fun_prop
    have hand : ComputableInPolyTime
        (fun L : ℕ => prefixAndCodes L (Nat.unpair L).1) encUnary (encList encGateCode) := by
      simpa only [Function.comp_def] using hpand.comp (id'.prod hunp.fst')
    have hswap : ComputableInPolyTime
        (fun L : ℕ => GateCode.swapCodes (L + 3 * (Nat.unpair L).1 + ((Nat.unpair L).1 - 1)))
        encUnary (encList encGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes]
      fun_prop
    unfold allZeroDetectCodes
    simpa only [Function.comp_def] using
      (listAppend encGateCode).comp (((listAppend encGateCode).comp (hneg.prod hand)).prod hswap)
  have hcond : ComputableInPolyTime (fun L : ℕ => (Nat.unpair L).1 == 0) encUnary encBool := by
    fun_prop
  have hite := hcond.ite' (const []) ((listAppend encGateCode).comp (hbody.prod hdet))
  convert hite using 1
  funext L
  unfold forrelationEvalCodes
  dsimp only [Function.comp_def]
  by_cases h0 : (Nat.unpair L).1 = 0 <;> simp [h0]

/-- **Polynomial-time uniform quantum circuit family evaluating `k`-Forrelation**: on every
`MultiHotInstance` with `1 ≤ inst.n`, `forrelationEvalFamily.acceptProb (encMultiHot inst)` equals
`inst.phi ^ 2` identically. -/
def forrelationEvalFamily : UniformCircuitFamily where
  width := forrelationEvalWidth
  gates := forrelationEvalCodes
  computableInPolyTime_width := computableInPolyTime_forrelationEvalWidth
  computableInPolyTime_gates := computableInPolyTime_forrelationEvalCodes
  le_width := le_forrelationEvalWidth
  width_pos := forrelationEvalWidth_pos
  wellFormed := wellFormed_forrelationEvalCodes

theorem acceptProb_forrelationEvalFamily (inst : MultiHotInstance) (hn : 1 ≤ inst.n) :
    forrelationEvalFamily.acceptProb (encMultiHot inst) = inst.phi ^ 2 := by
  exact acceptProb_forrelationEvalCodes inst hn

end Papers.arxiv_2207_05865
