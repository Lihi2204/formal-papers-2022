module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haesol Han, Jeonghyeon Shin, Minjin Choi,
   Byung Chan Kim, Soojoon Lee, "Quantum advantage through the magic pentagram problem",
   arXiv:2209.15188, https://arxiv.org/abs/2209.15188, DOI:
   https://doi.org/10.1007/s11128-022-03684-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2209_15188.QuantumStrategy
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Magic Pentagram Problem, `QNC⁰` Circuit, and Entanglement Swapping

Formalization of Section 3 (`Figure 4`, `Eq. (1)`, Definition 1, Theorem 1) of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

- Qubit register layout for `6n` data qubits `p_s(t)` (`s ∈ {1, 2, 3}`, `t ∈ {1, …, 2n}`) via
  `qubitIdx` and `mppEquiv`.
- Gate `V(y, x)` (`Eq. (1)`, `main.tex:425-433`) built explicitly from 1- and 2-qubit gates
  (`H`, `CNOT`, `CZ`) via `circuitV`.
- Layered constant-depth quantum circuit `mppLayeredCircuit n X` (exact depth `14`, gate arity
  `≤ 2`, size `≤ 78n`) whose flattened unitary equals `mppCircuit n X`.
- **Definition 1** (`IsMPPSolution`, `mppSuccessProbOn`) and **Theorem 1** (`thm_mpp_in_QNC0`):
  the magic pentagram problem is solved with certainty by a constant-depth, 2-qubit-gate,
  linear-size (`QNC⁰`) quantum circuit family.
-/

public section

namespace Papers.arxiv_2209_15188

open Matrix Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Register layout and `6n`-bit string splitting -/

/-- Index of data qubit `p_s(2j + 1)` (`side = false`, block `A_j`) or `p_s(2j + 2)`
(`side = true`, block `B_j`) inside the `6n`-qubit register `Fin (6 * n)`. -/
@[expose] def qubitIdx (n : ℕ) (j : Fin n) (side : Bool) (s : Fin 3) : Fin (6 * n) :=
  ⟨6 * j.val + (if side then 3 else 0) + s.val, by
    have hj := j.isLt; have hs := s.isLt; cases side <;> simp <;> omega⟩

theorem qubitIdx_val (n : ℕ) (j : Fin n) (side : Bool) (s : Fin 3) :
    (qubitIdx n j side s).val = 6 * j.val + (if side then 3 else 0) + s.val := rfl

/-- Equivalence `Fin n × Bool × Fin 3 ≃ Fin (6 * n)` organizing the `6n` qubits into `n` blocks
of left (`x_j`/`z_j`) and right (`y_j`/`w_j`) 3-qubit subregisters. -/
@[expose] def qubitEquiv (n : ℕ) : (Fin n × Bool × Fin 3) ≃ Fin (6 * n) where
  toFun p := qubitIdx n p.1 p.2.1 p.2.2
  invFun k := (⟨k.val / 6, by omega⟩, decide (3 ≤ k.val % 6), ⟨k.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨j, side, s⟩
    have hj := j.isLt; have hs := s.isLt
    cases side <;> ext <;> simp [qubitIdx] <;> omega
  right_inv k := by
    ext
    have hk := k.isLt
    by_cases h : 3 ≤ k.val % 6 <;> simp [qubitIdx, h] <;> omega

/-- Split a `6n`-bit string into `(x₁, …, x_n)` and `(y₁, …, y_n)` (each `Fin 3 → Bool`). -/
@[expose] def mppSplit (n : ℕ) (X : Fin (6 * n) → Bool) :
    (Fin n → Fin 3 → Bool) × (Fin n → Fin 3 → Bool) :=
  (fun j s => X (qubitIdx n j false s), fun j s => X (qubitIdx n j true s))

theorem mppSplit_fst_apply (n : ℕ) (X : Fin (6 * n) → Bool) (j : Fin n) (s : Fin 3) :
    (mppSplit n X).1 j s = X (qubitIdx n j false s) := rfl

theorem mppSplit_snd_apply (n : ℕ) (X : Fin (6 * n) → Bool) (j : Fin n) (s : Fin 3) :
    (mppSplit n X).2 j s = X (qubitIdx n j true s) := rfl

/-- Join `(x₁, …, x_n)` and `(y₁, …, y_n)` into a `6n`-bit string. -/
@[expose] def mppJoin (n : ℕ) (xs ys : Fin n → Fin 3 → Bool) : Fin (6 * n) → Bool :=
  fun k =>
    let p := (qubitEquiv n).symm k
    if p.2.1 then ys p.1 p.2.2 else xs p.1 p.2.2

@[simp]
theorem mppJoin_qubitIdx_false (n : ℕ) (xs ys : Fin n → Fin 3 → Bool) (j : Fin n) (s : Fin 3) :
    mppJoin n xs ys (qubitIdx n j false s) = xs j s := by
  have h : (qubitEquiv n).symm (qubitIdx n j false s) = (j, false, s) :=
    (qubitEquiv n).left_inv (j, false, s)
  simp [mppJoin, h]

@[simp]
theorem mppJoin_qubitIdx_true (n : ℕ) (xs ys : Fin n → Fin 3 → Bool) (j : Fin n) (s : Fin 3) :
    mppJoin n xs ys (qubitIdx n j true s) = ys j s := by
  have h : (qubitEquiv n).symm (qubitIdx n j true s) = (j, true, s) :=
    (qubitEquiv n).left_inv (j, true, s)
  simp [mppJoin, h]

/-- Equivalence `(Fin (6 * n) → Bool) ≃ (Fin n → Fin 3 → Bool) × (Fin n → Fin 3 → Bool)`. -/
def mppEquiv (n : ℕ) :
    (Fin (6 * n) → Bool) ≃ (Fin n → Fin 3 → Bool) × (Fin n → Fin 3 → Bool) where
  toFun := mppSplit n
  invFun p := mppJoin n p.1 p.2
  left_inv X := by
    funext k
    have hk : qubitIdx n ((qubitEquiv n).symm k).1 ((qubitEquiv n).symm k).2.1
        ((qubitEquiv n).symm k).2.2 = k := (qubitEquiv n).right_inv k
    simp only [mppJoin, mppSplit]
    cases hside : ((qubitEquiv n).symm k).2.1 <;>
      simpa [hside] using congrArg X hk
  right_inv p := by
    ext j s <;> simp [mppSplit]

/-- Embedding of block `j`'s 6 qubits `(A_j, B_j)` into `Fin (6 * n)`. -/
@[expose] def mppBlockEmb (n : ℕ) (j : Fin n) : Fin 6 ↪ Fin (6 * n) :=
  ⟨fun a => if h : a.val < 3 then qubitIdx n j false ⟨a.val, h⟩
    else qubitIdx n j true ⟨a.val - 3, by omega⟩, by
    intro a b hab
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
      simp only [ha, hb, ↓reduceDIte, qubitIdx, Bool.false_eq_true, ↓reduceIte,
        Fin.ext_iff] at hab ⊢ <;> omega⟩

theorem mppBlockEmb_apply_lt (n : ℕ) (j : Fin n) (a : Fin 6) (ha : a.val < 3) :
    mppBlockEmb n j a = qubitIdx n j false ⟨a.val, ha⟩ := by
  simp [mppBlockEmb, ha]

theorem mppBlockEmb_apply_ge (n : ℕ) (j : Fin n) (a : Fin 6) (ha : ¬ a.val < 3) :
    mppBlockEmb n j a = qubitIdx n j true ⟨a.val - 3, by omega⟩ := by
  simp [mppBlockEmb, ha]

/-- Embedding of the 6 swap-pair qubits `(B_j, A_{j+1})` into `Fin (6 * n)` for `j < n - 1`. -/
@[expose] def mppSwapEmb (n : ℕ) (j : Fin (n - 1)) : Fin 6 ↪ Fin (6 * n) :=
  ⟨fun a =>
    if h : a.val < 3 then qubitIdx n ⟨j.val, by omega⟩ true ⟨a.val, h⟩
    else qubitIdx n ⟨j.val + 1, by omega⟩ false ⟨a.val - 3, by omega⟩, by
    intro a b hab
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
      simp only [ha, hb, ↓reduceDIte, qubitIdx, Bool.false_eq_true, ↓reduceIte,
        Fin.ext_iff] at hab ⊢ <;> omega⟩

theorem mppSwapEmb_apply_lt (n : ℕ) (j : Fin (n - 1)) (a : Fin 6) (ha : a.val < 3) :
    mppSwapEmb n j a = qubitIdx n ⟨j.val, by omega⟩ true ⟨a.val, ha⟩ := by
  simp [mppSwapEmb, ha]

theorem mppSwapEmb_apply_ge (n : ℕ) (j : Fin (n - 1)) (a : Fin 6) (ha : ¬ a.val < 3) :
    mppSwapEmb n j a = qubitIdx n ⟨j.val + 1, by omega⟩ false ⟨a.val - 3, by omega⟩ := by
  simp [mppSwapEmb, ha]

theorem mppBlockEmb_disjoint (n : ℕ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (a b : Fin 6) :
    mppBlockEmb n j₁ a ≠ mppBlockEmb n j₂ b := by
  intro h
  have hval : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
    simp only [mppBlockEmb, Function.Embedding.coeFn_mk, ha, hb, ↓reduceDIte, qubitIdx,
      Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at h <;> omega

theorem mppSwapEmb_disjoint (n : ℕ) {j₁ j₂ : Fin (n - 1)} (hne : j₁ ≠ j₂) (a b : Fin 6) :
    mppSwapEmb n j₁ a ≠ mppSwapEmb n j₂ b := by
  intro h
  have hval : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
    simp only [mppSwapEmb, Function.Embedding.coeFn_mk, ha, hb, ↓reduceDIte, qubitIdx,
      Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at h <;> omega

/-! ### Layered quantum circuits and `QNC⁰` depth -/

/-- A parallel layer of quantum gates acts on pairwise disjoint sets of wires. -/
def IsDisjointLayer {n : ℕ} (L : List (PlacedGate n)) : Prop :=
  L.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j

/-- A **layered quantum circuit** on `n` qubits: a sequence of parallel gate layers whose
depth is the number of layers. -/
@[ext]
structure LayeredQuantumCircuit (n : ℕ) where
  /-- The sequence of parallel layers of gates. -/
  layers : List (List (PlacedGate n))
  /-- Gates within the same layer act on pairwise disjoint wires. -/
  disjoint : ∀ L ∈ layers, IsDisjointLayer L

namespace LayeredQuantumCircuit

/-- The depth of a layered quantum circuit (number of parallel layers). -/
def depth {n : ℕ} (C : LayeredQuantumCircuit n) : ℕ :=
  C.layers.length

/-- Flatten a layered quantum circuit into a `Cslib.Quantum.Circuit n`. -/
def toCircuit {n : ℕ} (C : LayeredQuantumCircuit n) : Cslib.Quantum.Circuit n :=
  C.layers.flatten

/-- Total gate count of a layered quantum circuit. -/
def size {n : ℕ} (C : LayeredQuantumCircuit n) : ℕ :=
  C.toCircuit.length

/-- Every gate in the layered circuit has arity at most `k`. -/
def MaxArityLe {n : ℕ} (C : LayeredQuantumCircuit n) (k : ℕ) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L, g.arity ≤ k

end LayeredQuantumCircuit

/-! ### Gate `V(y, x)` (`Eq. (1)`) and parallel layers for `U` and `V` -/

/-- Parallel 5-layer decomposition of `circuitU x` into 1- and 2-qubit gates (`H`, `CZ`). -/
noncomputable def layersU (x : Fin 3 → Bool) : List (List (PlacedGate 3)) :=
  match x 0, x 1, x 2 with
  | false, false, false => [[placedH3 1, placedH3 2], [], [], [], []]
  | false, false, true => [[], [], [], [], []]
  | false, true, false => [[placedH3 0, placedH3 1], [], [], [], []]
  | false, true, true => [[placedH3 0, placedH3 2], [], [], [], []]
  | true, false, false =>
      [[placedH3 0, placedH3 1, placedH3 2],
       [placedCZ3 0 1 (by decide)],
       [placedCZ3 1 2 (by decide)],
       [placedCZ3 0 2 (by decide)],
       [placedH3 0, placedH3 1, placedH3 2]]
  | _, _, _ => [[], [], [], [], []]

theorem layersU_length (x : Fin 3 → Bool) : (layersU x).length = 5 := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [layersU, hx0, hx1, hx2, List.length_cons, List.length_nil]

theorem layersU_flatten (x : Fin 3 → Bool) : (layersU x).flatten = circuitU x := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [layersU, circuitU_eq_match, hx0, hx1, hx2, List.flatten_cons, List.flatten_nil,
      List.cons_append, List.nil_append, List.append_nil]

theorem layersU_disjoint (x : Fin 3 → Bool) :
    ∀ L ∈ layersU x, IsDisjointLayer L := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [layersU, hx0, hx1, hx2, List.mem_cons, List.not_mem_nil, or_false] <;>
    intro L hL <;> rcases hL with rfl | rfl | rfl | rfl | rfl <;>
    simp only [IsDisjointLayer, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
      List.not_mem_nil, or_false, false_implies, implies_true, and_true, forall_eq,
      forall_eq_or_imp] <;> trivial

theorem layersU_arity (x : Fin 3 → Bool) :
    ∀ L ∈ layersU x, ∀ g ∈ L, g.arity ≤ 2 := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [layersU, hx0, hx1, hx2, List.mem_cons, List.not_mem_nil, or_false] <;>
    intro L hL g hg <;>
    rcases hL with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl <;> decide

theorem layersU_layer_length_le (x : Fin 3 → Bool) (r : Fin 5) :
    ((layersU x).get (r.cast (layersU_length x).symm)).length ≤ 3 := by
  suffices ∀ M ∈ layersU x, M.length ≤ 3 from this _ (List.get_mem _ _)
  intro M hM
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [layersU, hx0, hx1, hx2, List.mem_cons, List.not_mem_nil, or_false] at hM <;>
    rcases hM with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Adjoint circuit `U(x)†`, obtained by reversing the Hermitian gates of `circuitU x`. -/
@[expose] noncomputable def circuitUAdj (x : Fin 3 → Bool) : Cslib.Quantum.Circuit 3 :=
  (circuitU x).reverse

/-- Bell basis change `M_{14} M_{25} M_{36}` on 6 qubits (`M_{ij} = (H_i ⊗ I_j) CNOT_{ij}`),
mapping the Bell basis to the computational basis (`main.tex:433`). -/
@[expose] noncomputable def bellChangeCircuit : Cslib.Quantum.Circuit 6 :=
  [⟨2, Gate.cnot, gmpgBellPairEmb 0⟩, ⟨2, Gate.cnot, gmpgBellPairEmb 1⟩,
   ⟨2, Gate.cnot, gmpgBellPairEmb 2⟩,
   ⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
   ⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
   ⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩]

theorem bellChangeCircuit_eq_list :
    bellChangeCircuit =
      [⟨2, Gate.cnot, gmpgBellPairEmb 0⟩, ⟨2, Gate.cnot, gmpgBellPairEmb 1⟩,
       ⟨2, Gate.cnot, gmpgBellPairEmb 2⟩,
       ⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
       ⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
       ⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩] := rfl

/-- Condition in Eq. (1) (`main.tex:428`) triggering entanglement swapping in `V(y, x)`:
`x, y ∈ {101, 110, 111}` or `x = y`. -/
@[expose] def shouldSwap (y x : Fin 3 → Bool) : Bool :=
  (isAncillaBits x && isAncillaBits y) || decide (x = y)

/-- The 6-qubit gate `V(y, x)` of Eq. (1) (`main.tex:425-433`), decomposed into 1- and 2-qubit
gates (`H`, `CNOT`, `CZ`):
if `x, y ∈ {101, 110, 111}` or `x = y`, applies `U(y)† ⊗ U(x)†` followed by `M_{14} M_{25} M_{36}`;
otherwise the identity circuit `[]` (`I^{⊗ 6}`). -/
@[expose] noncomputable def circuitV (y x : Fin 3 → Bool) : Cslib.Quantum.Circuit 6 :=
  if shouldSwap y x then
    (circuitUAdj y).map (PlacedGate.mapWires gmpgAliceEmb) ++
      (circuitUAdj x).map (PlacedGate.mapWires gmpgBobEmb) ++
      bellChangeCircuit
  else []

theorem circuitV_allOnes3 : circuitV allOnes3 allOnes3 = bellChangeCircuit := by
  have hUAdj : circuitUAdj allOnes3 = [] := rfl
  simp [circuitV, shouldSwap, isAncillaBits_allOnes3, hUAdj]

theorem circuitV_allOnes3_encodeEdge (u : Fin 5) : circuitV allOnes3 (encodeEdge u) = [] := by
  simp [circuitV, shouldSwap, isAncillaBits_encodeEdge, isAncillaBits_allOnes3,
    encodeEdge_ne_allOnes3]

theorem circuitV_encodeEdge_allOnes3 (v : Fin 5) : circuitV (encodeEdge v) allOnes3 = [] := by
  simp [circuitV, shouldSwap, isAncillaBits_encodeEdge, isAncillaBits_allOnes3,
    (encodeEdge_ne_allOnes3 v).symm]

/-- 7-layer parallel decomposition of `circuitV y x` into 1- and 2-qubit gates. -/
noncomputable def layersV (y x : Fin 3 → Bool) : List (List (PlacedGate 6)) :=
  if shouldSwap y x then
    let ly := (layersU y).reverse.map fun L => L.map (PlacedGate.mapWires gmpgAliceEmb)
    let lx := (layersU x).reverse.map fun L => L.map (PlacedGate.mapWires gmpgBobEmb)
    (List.zipWith (· ++ ·) ly lx) ++
      [[⟨2, Gate.cnot, gmpgBellPairEmb 0⟩, ⟨2, Gate.cnot, gmpgBellPairEmb 1⟩,
        ⟨2, Gate.cnot, gmpgBellPairEmb 2⟩],
       [⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
        ⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
        ⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩]]
  else [[], [], [], [], [], [], []]

theorem layersV_length (y x : Fin 3 → Bool) : (layersV y x).length = 7 := by
  unfold layersV
  split_ifs
  · simp [layersU_length]
  · rfl

private theorem layersV_mem_cases (y x : Fin 3 → Bool) {M : List (PlacedGate 6)}
    (hM : M ∈ layersV y x) :
    (∃ L₁ ∈ layersU y, ∃ L₂ ∈ layersU x,
      M = L₁.map (PlacedGate.mapWires gmpgAliceEmb) ++ L₂.map (PlacedGate.mapWires gmpgBobEmb)) ∨
    M = [⟨2, Gate.cnot, gmpgBellPairEmb 0⟩, ⟨2, Gate.cnot, gmpgBellPairEmb 1⟩,
         ⟨2, Gate.cnot, gmpgBellPairEmb 2⟩] ∨
    M = [⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
         ⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
         ⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩] ∨
    M = [] := by
  unfold layersV at hM
  split_ifs at hM
  · rw [List.mem_append] at hM
    rcases hM with hzip | hbell
    · left
      rw [List.mem_iff_getElem] at hzip
      obtain ⟨i, hi, rfl⟩ := hzip
      rw [List.getElem_zipWith]
      simp only [List.length_zipWith, List.length_map, List.length_reverse] at hi
      have h1 : i < (layersU y).reverse.length := by rw [List.length_reverse]; omega
      have h2 : i < (layersU x).reverse.length := by rw [List.length_reverse]; omega
      refine ⟨(layersU y).reverse[i], List.mem_reverse.mp (List.getElem_mem h1),
        (layersU x).reverse[i], List.mem_reverse.mp (List.getElem_mem h2), ?_⟩
      simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbell
      rcases hbell with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inr rfl))

private theorem isDisjointLayer_map {m N : ℕ} (e : Fin m ↪ Fin N) {L : List (PlacedGate m)}
    (hL : IsDisjointLayer L) : IsDisjointLayer (L.map (PlacedGate.mapWires e)) := by
  unfold IsDisjointLayer at *
  rw [List.pairwise_map]
  exact hL.imp fun h i j heq => h i j (e.injective heq)

private theorem layersV_disjoint (y x : Fin 3 → Bool) :
    ∀ M ∈ layersV y x, IsDisjointLayer M := by
  intro M hM
  rcases layersV_mem_cases y x hM with ⟨L₁, hL₁, L₂, hL₂, rfl⟩ | rfl | rfl | rfl
  · unfold IsDisjointLayer
    rw [List.pairwise_append]
    refine ⟨isDisjointLayer_map gmpgAliceEmb (layersU_disjoint y L₁ hL₁),
      isDisjointLayer_map gmpgBobEmb (layersU_disjoint x L₂ hL₂), ?_⟩
    intro g₁ hg₁ g₂ hg₂ i₁ i₂ heq
    rw [List.mem_map] at hg₁ hg₂
    obtain ⟨a₁, _, rfl⟩ := hg₁; obtain ⟨a₂, _, rfl⟩ := hg₂
    change gmpgAliceEmb (a₁.wires i₁) = gmpgBobEmb (a₂.wires i₂) at heq
    have hv := congrArg Fin.val heq
    simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at hv
    omega
  · simp only [IsDisjointLayer, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
      List.not_mem_nil, or_false, false_implies, implies_true, and_true, forall_eq,
      forall_eq_or_imp]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      (intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.ext_iff] at h)
  · simp only [IsDisjointLayer, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
      List.not_mem_nil, or_false, false_implies, implies_true, and_true, forall_eq,
      forall_eq_or_imp]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro _ _ h; simp [Fin.ext_iff] at h)
  · simp [IsDisjointLayer]

private theorem layersV_arity (y x : Fin 3 → Bool) :
    ∀ M ∈ layersV y x, ∀ g ∈ M, g.arity ≤ 2 := by
  intro M hM g hg
  rcases layersV_mem_cases y x hM with ⟨L₁, hL₁, L₂, hL₂, rfl⟩ | rfl | rfl | rfl
  · rw [List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact layersU_arity y L₁ hL₁ a ha
    · exact layersU_arity x L₂ hL₂ a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  · cases hg

private theorem layersV_layer_length_le (y x : Fin 3 → Bool) :
    ∀ M ∈ layersV y x, M.length ≤ 6 := by
  intro M hM
  rcases layersV_mem_cases y x hM with ⟨L₁, hL₁, L₂, hL₂, rfl⟩ | rfl | rfl | rfl
  · rw [List.length_append, List.length_map, List.length_map]
    obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.mp hL₁
    obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.mp hL₂
    have h1 : L₁.length ≤ 3 := by
      rw [← hk₁]; exact layersU_layer_length_le y (k₁.cast (layersU_length y))
    have h2 : L₂.length ≤ 3 := by
      rw [← hk₂]; exact layersU_layer_length_le x (k₂.cast (layersU_length x))
    omega
  · decide
  · decide
  · decide

/-! ### Disjoint-gate commutation and block-product matrix formula -/

theorem placedGate_commute_of_disjoint {N : ℕ} {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  have h1 :
      ∑ z : Fin N → Bool,
        (if ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j then
          if ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j then
            (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) *
              (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires)
          else 0
        else 0) =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
    by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
    · rw [ite_eq_left hoff]
      let z₀ : Fin N → Bool := fun j => if ∃ i, g₁.wires i = j then x j else y j
      rw [Finset.sum_eq_single z₀]
      · have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj => by simp [z₀, hj]
        have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := fun j hj => by
          by_cases h1' : ∃ i, g₁.wires i = j
          · simp [z₀, h1']
          · simp [z₀, h1', hoff j h1' hj]
        have hc1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := by
          funext i; simp [z₀]
        have hc2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := by
          funext i
          have hno : ¬ ∃ k, g₁.wires k = g₂.wires i := fun ⟨k, hk⟩ => hdisj k i hk
          simp [z₀, hno]
        rw [ite_eq_left hz2, ite_eq_left hz1, hc1, hc2]
      · intro z _ hz
        split_ifs with h2' h1'
        · exfalso; apply hz; funext j
          by_cases hj1 : ∃ i, g₁.wires i = j
          · simp only [z₀, ite_eq_left hj1]
            obtain ⟨i, rfl⟩ := hj1
            have hj2 : ¬ ∃ k, g₂.wires k = g₁.wires i := fun ⟨k, hk⟩ => hdisj i k hk.symm
            exact h2' _ hj2
          · simp only [z₀, ite_eq_right hj1]
            exact (h1' j hj1).symm
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · rw [ite_eq_right hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with h2' h1'
      · exfalso; apply hoff; intro j hj1 hj2; exact (h1' j hj1).trans (h2' j hj2)
      · rfl
      · rfl
  have h2 :
      ∑ z : Fin N → Bool,
        (if ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j then
          if ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j then
            (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) *
              (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires)
          else 0
        else 0) =
      if ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
      else 0 := by
    by_cases hoff : ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j
    · rw [ite_eq_left hoff]
      let z₀ : Fin N → Bool := fun j => if ∃ i, g₂.wires i = j then x j else y j
      rw [Finset.sum_eq_single z₀]
      · have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z₀ j := fun j hj => by simp [z₀, hj]
        have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → z₀ j = x j := fun j hj => by
          by_cases h2' : ∃ i, g₂.wires i = j
          · simp [z₀, h2']
          · simp [z₀, h2', hoff j h2' hj]
        have hc2 : z₀ ∘ g₂.wires = x ∘ g₂.wires := by
          funext i; simp [z₀]
        have hc1 : z₀ ∘ g₁.wires = y ∘ g₁.wires := by
          funext i
          have hno : ¬ ∃ k, g₂.wires k = g₁.wires i := fun ⟨k, hk⟩ => hdisj i k hk.symm
          simp [z₀, hno]
        rw [ite_eq_left hz1, ite_eq_left hz2, hc2, hc1]
      · intro z _ hz
        split_ifs with h1' h2'
        · exfalso; apply hz; funext j
          by_cases hj2 : ∃ i, g₂.wires i = j
          · simp only [z₀, ite_eq_left hj2]
            obtain ⟨i, rfl⟩ := hj2
            have hj1 : ¬ ∃ k, g₁.wires k = g₂.wires i := fun ⟨k, hk⟩ => hdisj k i hk
            exact h1' _ hj1
          · simp only [z₀, ite_eq_right hj2]
            exact (h2' j hj2).symm
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · rw [ite_eq_right hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with h1' h2'
      · exfalso; apply hoff; intro j hj2 hj1; exact (h2' j hj2).trans (h1' j hj1)
      · rfl
      · rfl
  rw [h1, h2]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun h j a b => h j b a, fun h j a b => h j b a⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · ring
  · rfl

private theorem circuit_matrix_commute_of_disjoint {N : ℕ} {C₁ C₂ : Cslib.Quantum.Circuit N}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Cslib.Quantum.Circuit.matrix (C₁ ++ C₂) = Cslib.Quantum.Circuit.matrix (C₂ ++ C₁) := by
  have hcomm_one (g₁ : PlacedGate N) (C : Cslib.Quantum.Circuit N)
      (hg : ∀ g₂ ∈ C, ∀ i j, g₁.wires i ≠ g₂.wires j) :
      Cslib.Quantum.Circuit.matrix C * g₁.matrix = g₁.matrix * Cslib.Quantum.Circuit.matrix C := by
    induction C with
    | nil => simp
    | cons g₂ C ihC =>
      simp only [Cslib.Quantum.Circuit.matrix_cons]
      rw [mul_assoc, ← placedGate_commute_of_disjoint (hg g₂ List.mem_cons_self),
        ← mul_assoc, ihC (fun g₂' hg₂' => hg g₂' (List.mem_cons_of_mem _ hg₂')), mul_assoc]
  rw [Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_append]
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    simp only [Cslib.Quantum.Circuit.matrix_cons]
    rw [← mul_assoc, ih (fun g₁' hg₁' g₂' hg₂' => hdisj g₁' (by simp [hg₁']) g₂' hg₂'),
      mul_assoc, hcomm_one g₁ C₂ (fun g₂ hg₂ => hdisj g₁ List.mem_cons_self g₂ hg₂),
      ← mul_assoc]

/-- General block-product formula for circuits running on pairwise disjoint subregisters of the
same width `m`. -/
theorem circuit_matrix_flatMap_disjoint {m N : ℕ}
    (L : List ((Fin m ↪ Fin N) × Cslib.Quantum.Circuit m))
    (hL : L.Pairwise fun a b => ∀ i j, a.1 i ≠ b.1 j) (y x : Fin N → Bool) :
    (Cslib.Quantum.Circuit.matrix (L.flatMap fun p => Cslib.Quantum.Circuit.mapWires p.1 p.2) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ j, (∀ p ∈ L, ∀ i, p.1 i ≠ j) → y j = x j then
        (L.map fun p => (Cslib.Quantum.Circuit.matrix p.2 : Matrix _ _ ℂ)
          (y ∘ p.1) (x ∘ p.1)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp only [List.flatMap_nil, Cslib.Quantum.Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply, List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_const,
      List.map_nil, List.prod_nil]
    exact if_congr funext_iff rfl rfl
  | cons p L ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hpL, hLL⟩ := hL
    rw [List.flatMap_cons, Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul,
      Matrix.mul_apply]
    simp_rw [ih hLL, Cslib.Quantum.Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases hyx : ∀ j, (∀ q ∈ p :: L, ∀ i, q.1 i ≠ j) → y j = x j
    · rw [ite_eq_left hyx, List.map_cons, List.prod_cons]
      have hterm (z : Fin N → Bool) :
          (if ∀ j, (∀ q ∈ L, ∀ i, q.1 i ≠ j) → y j = z j then
            if AgreeOff p.1 z x then
              (L.map fun q => (Cslib.Quantum.Circuit.matrix q.2 : Matrix _ _ ℂ)
                (y ∘ q.1) (z ∘ q.1)).prod *
                (Cslib.Quantum.Circuit.matrix p.2 : Matrix _ _ ℂ) (z ∘ p.1) (x ∘ p.1)
            else 0
          else 0) =
          if z = glue p.1 (y ∘ p.1) x then
            (Cslib.Quantum.Circuit.matrix p.2 : Matrix _ _ ℂ) (y ∘ p.1) (x ∘ p.1) *
              (L.map fun q => (Cslib.Quantum.Circuit.matrix q.2 : Matrix _ _ ℂ)
                (y ∘ q.1) (x ∘ q.1)).prod
          else 0 := by
        let z₀ : Fin N → Bool := glue p.1 (y ∘ p.1) x
        by_cases hz : z = z₀
        · subst hz
          have h1 : ∀ j, (∀ q ∈ L, ∀ i, q.1 i ≠ j) → y j = z₀ j := by
            intro j hj
            by_cases hjp : ∃ i, p.1 i = j
            · obtain ⟨i, rfl⟩ := hjp
              simp [z₀, glue_apply_emb]
            · dsimp only [z₀]
              rw [glue_of_not p.1 (y ∘ p.1) x (fun i hi => hjp ⟨i, hi⟩)]
              exact hyx j fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hqL
                · exact fun i hi => hjp ⟨i, hi⟩
                · exact hj q hqL
          have h2 : AgreeOff p.1 z₀ x := agreeOff_glue p.1 (y ∘ p.1) x
          rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left h2]
          have hzc : z₀ ∘ p.1 = y ∘ p.1 := glue_comp p.1 (y ∘ p.1) x
          rw [hzc]
          have hmap :
              (L.map fun q => (Cslib.Quantum.Circuit.matrix q.2 : Matrix _ _ ℂ)
                (y ∘ q.1) (z₀ ∘ q.1)) =
              (L.map fun q => (Cslib.Quantum.Circuit.matrix q.2 : Matrix _ _ ℂ)
                (y ∘ q.1) (x ∘ q.1)) := by
            refine List.map_congr_left fun q hq => ?_
            have hqeq : z₀ ∘ q.1 = x ∘ q.1 := by
              funext i
              exact glue_of_not p.1 (y ∘ p.1) x fun k hk => hpL q hq k i hk
            rw [hqeq]
          rw [hmap, mul_comm]
        · rw [ite_eq_right hz]
          split_ifs with h1 h2
          · exfalso; apply hz; funext j
            by_cases hjp : ∃ i, p.1 i = j
            · obtain ⟨i, rfl⟩ := hjp
              dsimp only [z₀]
              rw [glue_apply_emb]
              exact (h1 (p.1 i) fun q hq k hk => hpL q hq i k hk.symm).symm
            · dsimp only [z₀]
              rw [glue_of_not p.1 (y ∘ p.1) x (fun i hi => hjp ⟨i, hi⟩)]
              exact h2 j fun i hi => hjp ⟨i, hi⟩
          · rfl
          · rfl
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    · rw [ite_eq_right hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hyx; intro j hj
        have hjp : ∀ i, p.1 i ≠ j := hj p List.mem_cons_self
        have hjL : ∀ q ∈ L, ∀ i, q.1 i ≠ j := fun q hq => hj q (List.mem_cons_of_mem _ hq)
        exact (h1 j hjL).trans (h2 j hjp)
      · rfl
      · rfl

/-! ### Construction of `𝒞^{MPP}(X^{in})` (`Figure 4`) and Theorem 1 (`MPP ∈ QNC⁰`) -/

/-- Block-level circuit for block `j` before the `V` layer: prepares `|Φ⟩^{⊗ 3}` and applies
`U(x_j) ⊗ U(y_j)`. -/
@[expose] noncomputable def mppBlockCircuit (x y : Fin 3 → Bool) : Cslib.Quantum.Circuit 6 :=
  gmpgCircuit x y

theorem mppBlockCircuit_eq_gmpgCircuit (x y : Fin 3 → Bool) :
    mppBlockCircuit x y = gmpgCircuit x y := rfl

/-- Stage 1+2 of `𝒞^{MPP}(X^{in})`: runs `mppBlockCircuit (x_j) (y_j)` on each of the `n`
disjoint 6-qubit blocks `(A_j, B_j)`. -/
@[expose] noncomputable def mppStage12 (n : ℕ) (X : Fin (6 * n) → Bool) :
    Cslib.Quantum.Circuit (6 * n) :=
  let (xs, ys) := mppSplit n X
  (List.finRange n).flatMap fun j =>
    Cslib.Quantum.Circuit.mapWires (mppBlockEmb n j) (mppBlockCircuit (xs j) (ys j))

theorem mppStage12_eq_flatMap (n : ℕ) (X : Fin (6 * n) → Bool) :
    mppStage12 n X =
      (List.finRange n).flatMap fun j =>
        Cslib.Quantum.Circuit.mapWires (mppBlockEmb n j)
          (mppBlockCircuit ((mppSplit n X).1 j) ((mppSplit n X).2 j)) := rfl

/-- Stage 3 of `𝒞^{MPP}(X^{in})`: runs `circuitV (y_j) (x_{j+1})` on each of the `n - 1`
disjoint 6-qubit swap blocks `(B_j, A_{j+1})`. -/
@[expose] noncomputable def mppStage3 (n : ℕ) (X : Fin (6 * n) → Bool) :
    Cslib.Quantum.Circuit (6 * n) :=
  let (xs, ys) := mppSplit n X
  (List.finRange (n - 1)).flatMap fun j =>
    Cslib.Quantum.Circuit.mapWires (mppSwapEmb n j)
      (circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))

theorem mppStage3_eq_flatMap (n : ℕ) (X : Fin (6 * n) → Bool) :
    mppStage3 n X =
      (List.finRange (n - 1)).flatMap fun j =>
        Cslib.Quantum.Circuit.mapWires (mppSwapEmb n j)
          (circuitV ((mppSplit n X).2 ⟨j.val, by omega⟩)
            ((mppSplit n X).1 ⟨j.val + 1, by omega⟩)) := rfl

/-- The quantum circuit `𝒞^{MPP}(X^{in})` of `Figure 4` (`main.tex:406-433`) on `6n` data qubits,
built exclusively from 1- and 2-qubit gates (`H`, `CNOT`, `CZ`). -/
@[expose] noncomputable def mppCircuit (n : ℕ) (X : Fin (6 * n) → Bool) :
    Cslib.Quantum.Circuit (6 * n) :=
  mppStage12 n X ++ mppStage3 n X

theorem mppCircuit_eq_append (n : ℕ) (X : Fin (6 * n) → Bool) :
    mppCircuit n X = mppStage12 n X ++ mppStage3 n X := rfl

/-- The 14-layer parallel constant-depth (`QNC⁰`) realization of `𝒞^{MPP}(X^{in})` using only
1- and 2-qubit gates (`H`, `CNOT`, `CZ`). -/
noncomputable def mppLayeredCircuit (n : ℕ) (X : Fin (6 * n) → Bool) :
    LayeredQuantumCircuit (6 * n) where
  layers :=
    let (xs, ys) := mppSplit n X
    let bellH : List (PlacedGate (6 * n)) :=
      (List.finRange n).flatMap fun j =>
        (List.finRange 3).map fun s =>
          (⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).mapWires (mppBlockEmb n j)
    let bellCNOT : List (PlacedGate (6 * n)) :=
      (List.finRange n).flatMap fun j =>
        (List.finRange 3).map fun s =>
          (⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6).mapWires (mppBlockEmb n j)
    let uLayers : List (List (PlacedGate (6 * n))) :=
      (List.finRange 5).map fun r =>
        (List.finRange n).flatMap fun j =>
          (((layersU (xs j)).get (r.cast (layersU_length (xs j)).symm)).map
              (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
          (((layersU (ys j)).get (r.cast (layersU_length (ys j)).symm)).map
              (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))
    let vLayers : List (List (PlacedGate (6 * n))) :=
      (List.finRange 7).map fun r =>
        (List.finRange (n - 1)).flatMap fun j =>
          ((layersV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)).get
              (r.cast (layersV_length _ _).symm)).map
            (PlacedGate.mapWires (mppSwapEmb n j))
    [bellH, bellCNOT] ++ uLayers ++ vLayers
  disjoint := by
    have hflat_disj {α : Type} {N : ℕ} (l : List α) (f : α → List (PlacedGate N))
        (hwithin : ∀ a ∈ l, IsDisjointLayer (f a))
        (hbetween : l.Pairwise fun a b =>
          ∀ g₁ ∈ f a, ∀ g₂ ∈ f b, ∀ i j, g₁.wires i ≠ g₂.wires j) :
        IsDisjointLayer (l.flatMap f) := by
      induction l with
      | nil => simp [IsDisjointLayer]
      | cons a l ih =>
        rw [List.pairwise_cons] at hbetween
        rw [List.flatMap_cons]
        unfold IsDisjointLayer at *
        rw [List.pairwise_append]
        refine ⟨hwithin a List.mem_cons_self,
          ih (fun b hb => hwithin b (List.mem_cons_of_mem _ hb)) hbetween.2, ?_⟩
        intro g₁ hg₁ g₂ hg₂
        rw [List.mem_flatMap] at hg₂
        obtain ⟨b, hb, hg₂⟩ := hg₂
        exact hbetween.1 b hb g₁ hg₁ g₂ hg₂
    have hmap_disj {m N : ℕ} (e : Fin m ↪ Fin N) {L : List (PlacedGate m)}
        (hL : IsDisjointLayer L) : IsDisjointLayer (L.map (PlacedGate.mapWires e)) := by
      unfold IsDisjointLayer at *
      rw [List.pairwise_map]
      exact hL.imp fun h i j heq => h i j (e.injective heq)
    have hfinRange_pw {k : ℕ} : (List.finRange k).Pairwise (· ≠ ·) :=
      List.nodup_finRange k
    intro L hL
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_finRange, true_and] at hL
    rcases hL with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · -- bellH
      refine hflat_disj _ _ (fun j _ => ?_) ?_
      · unfold IsDisjointLayer
        rw [List.pairwise_map]
        refine hfinRange_pw.imp fun hne i₁ i₂ heq => hne ?_
        simp only [PlacedGate.mapWires] at heq
        have h1 := (mppBlockEmb n j).injective heq
        simp only [Fin.ext_iff] at h1
        exact Fin.ext h1
      · refine hfinRange_pw.imp fun hne g₁ hg₁ g₂ hg₂ i₁ i₂ => ?_
        rw [List.mem_map] at hg₁ hg₂
        obtain ⟨s₁, _, rfl⟩ := hg₁; obtain ⟨s₂, _, rfl⟩ := hg₂
        exact mppBlockEmb_disjoint n hne _ _
    · -- bellCNOT
      have hmod (s : Fin 3) (i : Fin 2) : (gmpgBellPairEmb s i).val % 3 = s.val := by
        fin_cases i <;> simp
      refine hflat_disj _ _ (fun j _ => ?_) ?_
      · unfold IsDisjointLayer
        rw [List.pairwise_map]
        refine hfinRange_pw.imp fun hne i₁ i₂ heq => hne ?_
        change mppBlockEmb n j (gmpgBellPairEmb _ i₁) = mppBlockEmb n j (gmpgBellPairEmb _ i₂)
          at heq
        have h1 : gmpgBellPairEmb _ (i₁ : Fin 2) = gmpgBellPairEmb _ (i₂ : Fin 2) :=
          (mppBlockEmb n j).injective heq
        exact Fin.ext
          ((hmod _ i₁).symm.trans ((congrArg (fun k : Fin 6 => k.val % 3) h1).trans (hmod _ i₂)))
      · refine hfinRange_pw.imp fun hne g₁ hg₁ g₂ hg₂ i₁ i₂ => ?_
        rw [List.mem_map] at hg₁ hg₂
        obtain ⟨s₁, _, rfl⟩ := hg₁; obtain ⟨s₂, _, rfl⟩ := hg₂
        exact mppBlockEmb_disjoint n hne _ _
    · -- uLayers
      refine hflat_disj _ _ (fun j _ => ?_) ?_
      · unfold IsDisjointLayer
        rw [List.pairwise_append]
        refine ⟨hmap_disj _ (layersU_disjoint _ _ (List.get_mem _ _)),
          hmap_disj _ (layersU_disjoint _ _ (List.get_mem _ _)), ?_⟩
        intro g₁ hg₁ g₂ hg₂ i₁ i₂ heq
        rw [List.mem_map] at hg₁ hg₂
        obtain ⟨a₁, _, rfl⟩ := hg₁; obtain ⟨a₂, _, rfl⟩ := hg₂
        have h1 := (mppBlockEmb n j).injective heq
        have h2 := congrArg Fin.val h1
        simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at h2
        omega
      · refine hfinRange_pw.imp fun hne g₁ hg₁ g₂ hg₂ i₁ i₂ => ?_
        rw [List.mem_append, List.mem_map, List.mem_map] at hg₁ hg₂
        rcases hg₁ with ⟨a₁, _, rfl⟩ | ⟨a₁, _, rfl⟩ <;>
          rcases hg₂ with ⟨a₂, _, rfl⟩ | ⟨a₂, _, rfl⟩ <;>
          exact mppBlockEmb_disjoint n hne _ _
    · -- vLayers
      refine hflat_disj _ _ (fun j _ => ?_) ?_
      · exact isDisjointLayer_map (mppSwapEmb n j) (layersV_disjoint _ _ _ (List.get_mem _ _))
      · refine hfinRange_pw.imp fun hne g₁ hg₁ g₂ hg₂ i₁ i₂ => ?_
        rw [List.mem_map] at hg₁ hg₂
        obtain ⟨a₁, _, rfl⟩ := hg₁; obtain ⟨a₂, _, rfl⟩ := hg₂
        exact mppSwapEmb_disjoint n hne _ _

theorem mppLayeredCircuit_depth (n : ℕ) (X : Fin (6 * n) → Bool) :
    (mppLayeredCircuit n X).depth = 14 := by
  simp [LayeredQuantumCircuit.depth, mppLayeredCircuit]

theorem mppLayeredCircuit_maxArityLe (n : ℕ) (X : Fin (6 * n) → Bool) :
    (mppLayeredCircuit n X).MaxArityLe 2 := by
  intro L hL g hg
  simp only [mppLayeredCircuit, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hL
  rcases hL with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [List.mem_flatMap] at hg; obtain ⟨_, _, hg⟩ := hg
    rw [List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; simp [PlacedGate.mapWires]
  · rw [List.mem_flatMap] at hg; obtain ⟨_, _, hg⟩ := hg
    rw [List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; simp [PlacedGate.mapWires]
  · rw [List.mem_flatMap] at hg; obtain ⟨j, _, hg⟩ := hg
    rw [List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact layersU_arity _ _ (List.get_mem _ _) a ha
    · exact layersU_arity _ _ (List.get_mem _ _) a ha
  · rw [List.mem_flatMap] at hg; obtain ⟨j, _, hg⟩ := hg
    rw [List.mem_map] at hg; obtain ⟨a, ha, rfl⟩ := hg
    exact layersV_arity _ _ _ (List.get_mem _ _) a ha

theorem mppLayeredCircuit_size_le (n : ℕ) (X : Fin (6 * n) → Bool) :
    (mppLayeredCircuit n X).size ≤ 78 * n := by
  have hflat_le {α : Type} {β : Type} (l : List α) (f : α → List β) (k : ℕ)
      (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega
  simp only [LayeredQuantumCircuit.size, LayeredQuantumCircuit.toCircuit, mppLayeredCircuit,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
  have h1 : ((List.finRange n).flatMap fun j => (List.finRange 3).map fun s =>
      (⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
        fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).mapWires (mppBlockEmb n j)).length ≤
      n * 3 := by
    simp [List.length_finRange]
  have h2 : ((List.finRange n).flatMap fun j => (List.finRange 3).map fun s =>
      (⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6).mapWires (mppBlockEmb n j)).length ≤
      n * 3 := by
    simp [List.length_finRange]
  have h3 : (((List.finRange 5).map fun r => (List.finRange n).flatMap fun j =>
      (((layersU ((mppSplit n X).1 j)).get (r.cast (layersU_length _).symm)).map
          (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
      (((layersU ((mppSplit n X).2 j)).get (r.cast (layersU_length _).symm)).map
          (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))).flatten).length ≤
      5 * (n * 6) := by
    rw [List.flatten_eq_flatMap]
    have houter := hflat_le ((List.finRange 5).map fun r => (List.finRange n).flatMap fun j =>
        (((layersU ((mppSplit n X).1 j)).get (r.cast (layersU_length _).symm)).map
            (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
        (((layersU ((mppSplit n X).2 j)).get (r.cast (layersU_length _).symm)).map
            (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))) id (n * 6) fun L hL => by
      rw [List.mem_map] at hL; obtain ⟨r, _, rfl⟩ := hL
      have hinner := hflat_le (List.finRange n)
        (fun j =>
          (((layersU ((mppSplit n X).1 j)).get (r.cast (layersU_length _).symm)).map
              (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
          (((layersU ((mppSplit n X).2 j)).get (r.cast (layersU_length _).symm)).map
              (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))) 6 fun j _ => by
        rw [List.length_append, List.length_map, List.length_map]
        have := layersU_layer_length_le ((mppSplit n X).1 j) r
        have := layersU_layer_length_le ((mppSplit n X).2 j) r
        omega
      simpa [List.length_finRange] using hinner
    simpa [List.length_map, List.length_finRange] using houter
  have h4 : (((List.finRange 7).map fun r => (List.finRange (n - 1)).flatMap fun j =>
      ((layersV ((mppSplit n X).2 ⟨j.val, by omega⟩) ((mppSplit n X).1 ⟨j.val + 1, by omega⟩)).get
          (r.cast (layersV_length _ _).symm)).map
        (PlacedGate.mapWires (mppSwapEmb n j))).flatten).length ≤
      7 * ((n - 1) * 6) := by
    rw [List.flatten_eq_flatMap]
    have houter := hflat_le ((List.finRange 7).map fun r => (List.finRange (n - 1)).flatMap fun j =>
        ((layersV ((mppSplit n X).2 ⟨j.val, by omega⟩)
            ((mppSplit n X).1 ⟨j.val + 1, by omega⟩)).get
            (r.cast (layersV_length _ _).symm)).map
          (PlacedGate.mapWires (mppSwapEmb n j))) id ((n - 1) * 6) fun L hL => by
      rw [List.mem_map] at hL; obtain ⟨r, _, rfl⟩ := hL
      have hinner := hflat_le (List.finRange (n - 1))
        (fun j => ((layersV ((mppSplit n X).2 ⟨j.val, by omega⟩)
            ((mppSplit n X).1 ⟨j.val + 1, by omega⟩)).get
            (r.cast (layersV_length _ _).symm)).map
          (PlacedGate.mapWires (mppSwapEmb n j))) 6 fun j _ => by
        rw [List.length_map]
        exact layersV_layer_length_le _ _ _ (List.get_mem _ _)
      simpa [List.length_finRange] using hinner
    simpa [List.length_map, List.length_finRange] using houter
  have hsub : 7 * ((n - 1) * 6) ≤ 42 * n := by omega
  omega

private theorem circuit_matrix_interleave {α : Type} {m N : ℕ} (k : ℕ) (l : List α)
    (e : α → Fin m ↪ Fin N) (hdisj : l.Pairwise fun a b => ∀ i j, e a i ≠ e b j)
    (L : α → List (List (PlacedGate m))) (hlen : ∀ a, (L a).length = k) :
    Cslib.Quantum.Circuit.matrix
      (((List.finRange k).map fun r =>
        l.flatMap fun a =>
          ((L a).get (r.cast (hlen a).symm)).map (PlacedGate.mapWires (e a))).flatten) =
    Cslib.Quantum.Circuit.matrix
      (l.flatMap fun a => ((L a).flatten).map (PlacedGate.mapWires (e a))) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Cslib.Quantum.Circuit.matrix_nil]
    have hemp : ((List.finRange k).map fun _ => ([] : List (PlacedGate N))).flatten = [] := by
      induction List.finRange k with
      | nil => rfl
      | cons _ _ _ => simp
    rw [hemp, Cslib.Quantum.Circuit.matrix_nil]
  | cons a l ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatMap_cons, Cslib.Quantum.Circuit.matrix_append, ← ih hdisj.2]
    have hcomm (C₁ C₂ : Cslib.Quantum.Circuit N)
        (h1 : ∀ g ∈ C₁, ∀ i, ∃ j, e a j = g.wires i)
        (h2 : ∀ g ∈ C₂, ∀ i, ∃ b ∈ l, ∃ j, e b j = g.wires i) :
        Cslib.Quantum.Circuit.matrix (C₁ ++ C₂) = Cslib.Quantum.Circuit.matrix (C₂ ++ C₁) := by
      refine circuit_matrix_commute_of_disjoint fun g₁ hg₁ g₂ hg₂ i₁ i₂ heq => ?_
      obtain ⟨j₁, hj₁⟩ := h1 g₁ hg₁ i₁
      obtain ⟨b, hb, j₂, hj₂⟩ := h2 g₂ hg₂ i₂
      exact hdisj.1 b hb j₁ j₂ (hj₁.trans (heq.trans hj₂.symm))
    have hpull (rs : List (Fin k)) :
        Cslib.Quantum.Circuit.matrix
          ((rs.map fun r =>
            ((L a).get (r.cast (hlen a).symm)).map (PlacedGate.mapWires (e a)) ++
              l.flatMap fun b =>
                ((L b).get (r.cast (hlen b).symm)).map (PlacedGate.mapWires (e b))).flatten) =
        Cslib.Quantum.Circuit.matrix
          ((rs.map fun r =>
            l.flatMap fun b =>
              ((L b).get (r.cast (hlen b).symm)).map (PlacedGate.mapWires (e b))).flatten) *
        Cslib.Quantum.Circuit.matrix
          ((rs.map fun r =>
            ((L a).get (r.cast (hlen a).symm)).map (PlacedGate.mapWires (e a))).flatten) := by
      induction rs with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.flatten_cons, Cslib.Quantum.Circuit.matrix_append, ihr]
        set A₁ := ((L a).get (r.cast (hlen a).symm)).map (PlacedGate.mapWires (e a))
        set B₁ := l.flatMap fun b =>
          ((L b).get (r.cast (hlen b).symm)).map (PlacedGate.mapWires (e b))
        set A₂ := (rs.map fun r' =>
          ((L a).get (r'.cast (hlen a).symm)).map (PlacedGate.mapWires (e a))).flatten
        set B₂ := (rs.map fun r' =>
          l.flatMap fun b =>
            ((L b).get (r'.cast (hlen b).symm)).map (PlacedGate.mapWires (e b))).flatten
        have hBA : Cslib.Quantum.Circuit.matrix A₂ * Cslib.Quantum.Circuit.matrix B₁ =
            Cslib.Quantum.Circuit.matrix B₁ * Cslib.Quantum.Circuit.matrix A₂ := by
          have := hcomm A₂ B₁ (by
            intro g hg i
            rw [List.mem_flatten] at hg; obtain ⟨M, hM, hg⟩ := hg
            rw [List.mem_map] at hM; obtain ⟨_, _, rfl⟩ := hM
            rw [List.mem_map] at hg; obtain ⟨g', _, rfl⟩ := hg
            exact ⟨g'.wires i, rfl⟩) (by
            intro g hg i
            rw [List.mem_flatMap] at hg; obtain ⟨b, hb, hg⟩ := hg
            rw [List.mem_map] at hg; obtain ⟨g', _, rfl⟩ := hg
            exact ⟨b, hb, g'.wires i, rfl⟩)
          rw [Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_append] at this
          exact this.symm
        calc (Cslib.Quantum.Circuit.matrix B₂ * Cslib.Quantum.Circuit.matrix A₂) *
              (Cslib.Quantum.Circuit.matrix B₁ * Cslib.Quantum.Circuit.matrix A₁)
            = Cslib.Quantum.Circuit.matrix B₂ *
                (Cslib.Quantum.Circuit.matrix A₂ * Cslib.Quantum.Circuit.matrix B₁) *
                Cslib.Quantum.Circuit.matrix A₁ := by simp only [mul_assoc]
          _ = Cslib.Quantum.Circuit.matrix B₂ *
                (Cslib.Quantum.Circuit.matrix B₁ * Cslib.Quantum.Circuit.matrix A₂) *
                Cslib.Quantum.Circuit.matrix A₁ := by rw [hBA]
          _ = (Cslib.Quantum.Circuit.matrix B₂ * Cslib.Quantum.Circuit.matrix B₁) *
                (Cslib.Quantum.Circuit.matrix A₂ * Cslib.Quantum.Circuit.matrix A₁) := by
              simp only [mul_assoc]
    have hget_all : ((List.finRange k).map fun r =>
        ((L a).get (r.cast (hlen a).symm)).map (PlacedGate.mapWires (e a))).flatten =
        ((L a).flatten).map (PlacedGate.mapWires (e a)) := by
      rw [List.map_flatten]
      congr 1
      refine List.ext_get (by simp [hlen a]) fun i hi1 hi2 => ?_
      simp [List.get_eq_getElem]
    simpa only [List.flatMap_cons, hget_all] using hpull (List.finRange k)

private theorem circuit_matrix_mapWires_congr {m N : ℕ} (e : Fin m ↪ Fin N)
    {C₁ C₂ : Cslib.Quantum.Circuit m}
    (h : Cslib.Quantum.Circuit.matrix C₁ = Cslib.Quantum.Circuit.matrix C₂) :
    Cslib.Quantum.Circuit.matrix (C₁.map (PlacedGate.mapWires e)) =
      Cslib.Quantum.Circuit.matrix (C₂.map (PlacedGate.mapWires e)) := by
  apply Subtype.ext; ext a b
  change (Cslib.Quantum.Circuit.matrix (Cslib.Quantum.Circuit.mapWires e C₁) :
      Matrix _ _ ℂ) a b =
    (Cslib.Quantum.Circuit.matrix (Cslib.Quantum.Circuit.mapWires e C₂) :
      Matrix _ _ ℂ) a b
  rw [Cslib.Quantum.Circuit.matrix_mapWires, Cslib.Quantum.Circuit.matrix_mapWires, h]

private noncomputable def blockLayers6 (x y : Fin 3 → Bool) : List (List (PlacedGate 6)) :=
  [(List.finRange 3).map fun s =>
      ⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
   (List.finRange 3).map fun s => ⟨2, Gate.cnot, gmpgBellPairEmb s⟩] ++
  (List.finRange 5).map fun r =>
    (((layersU x).get (r.cast (layersU_length x).symm)).map
        (PlacedGate.mapWires gmpgAliceEmb)) ++
    (((layersU y).get (r.cast (layersU_length y).symm)).map
        (PlacedGate.mapWires gmpgBobEmb))

private theorem blockLayers6_length (x y : Fin 3 → Bool) : (blockLayers6 x y).length = 7 := by
  simp [blockLayers6]

private theorem blockLayers6_flatten_matrix (x y : Fin 3 → Bool) :
    Cslib.Quantum.Circuit.matrix (blockLayers6 x y).flatten =
      Cslib.Quantum.Circuit.matrix (mppBlockCircuit x y) := by
  simp only [blockLayers6, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, Cslib.Quantum.Circuit.matrix_append, mppBlockCircuit, gmpgCircuit_eq_append]
  have hbell :
      Cslib.Quantum.Circuit.matrix
        (((List.finRange 3).map fun s =>
          (⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6)) ++
        ((List.finRange 3).map fun s =>
          (⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6))) =
      Cslib.Quantum.Circuit.matrix
        (gmpgBellPrepPair 0 ++ gmpgBellPrepPair 1 ++ gmpgBellPrepPair 2) := by
    have hcomm_pair (s₁ s₂ : Fin 3) (hne : s₁ ≠ s₂) :
        (⟨2, Gate.cnot, gmpgBellPairEmb s₁⟩ : PlacedGate 6).matrix *
          (⟨1, Gate.hadamard, ⟨fun _ => ⟨s₂.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix =
        (⟨1, Gate.hadamard, ⟨fun _ => ⟨s₂.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix *
          (⟨2, Gate.cnot, gmpgBellPairEmb s₁⟩ : PlacedGate 6).matrix := by
      refine placedGate_commute_of_disjoint fun i₁ i₂ heq => hne ?_
      change gmpgBellPairEmb s₁ i₁ = ⟨s₂.val, by omega⟩ at heq
      fin_cases i₁ <;> simp [Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, gmpgBellPrepPair_eq_list,
      Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.val_succ]
    set H0 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set H1 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set H2 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set C0 := (⟨2, Gate.cnot, gmpgBellPairEmb 0⟩ : PlacedGate 6).matrix
    set C1 := (⟨2, Gate.cnot, gmpgBellPairEmb 1⟩ : PlacedGate 6).matrix
    set C2 := (⟨2, Gate.cnot, gmpgBellPairEmb 2⟩ : PlacedGate 6).matrix
    have hC0H1 : C0 * H1 = H1 * C0 := hcomm_pair 0 1 (by decide)
    have hC0H2 : C0 * H2 = H2 * C0 := hcomm_pair 0 2 (by decide)
    have hC1H2 : C1 * H2 = H2 * C1 := hcomm_pair 1 2 (by decide)
    calc C2 * C1 * C0 * H2 * H1 * H0
        = C2 * C1 * (C0 * H2) * H1 * H0 := by simp only [mul_assoc]
      _ = C2 * C1 * (H2 * C0) * H1 * H0 := by rw [hC0H2]
      _ = C2 * (C1 * H2) * C0 * H1 * H0 := by simp only [mul_assoc]
      _ = C2 * (H2 * C1) * C0 * H1 * H0 := by rw [hC1H2]
      _ = C2 * H2 * C1 * (C0 * H1) * H0 := by simp only [mul_assoc]
      _ = C2 * H2 * C1 * (H1 * C0) * H0 := by rw [hC0H1]
      _ = C2 * H2 * C1 * H1 * C0 * H0 := by simp only [mul_assoc]
  have hU :
      Cslib.Quantum.Circuit.matrix
        (((List.finRange 5).map fun r =>
          (((layersU x).get (r.cast (layersU_length x).symm)).map
              (PlacedGate.mapWires gmpgAliceEmb)) ++
          (((layersU y).get (r.cast (layersU_length y).symm)).map
              (PlacedGate.mapWires gmpgBobEmb))).flatten) =
      Cslib.Quantum.Circuit.matrix
        ((circuitU x).map (PlacedGate.mapWires gmpgAliceEmb) ++
          (circuitU y).map (PlacedGate.mapWires gmpgBobEmb)) := by
    have hi := circuit_matrix_interleave 5 [false, true]
      (fun b => if b then gmpgBobEmb else gmpgAliceEmb)
      (by
        simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
          or_false, false_implies, implies_true, and_true, forall_eq, Bool.false_eq_true,
          ↓reduceIte]
        intro i₁ i₂ heq
        have hv := congrArg Fin.val heq
        simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at hv; omega)
      (fun b => if b then layersU y else layersU x)
      (fun b => by cases b <;> exact layersU_length _)
    simpa [-List.map_flatten, layersU_flatten] using hi
  have hmap_eq_alice :
      (circuitU x).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgAliceEmb⟩) =
        (circuitU x).map (PlacedGate.mapWires gmpgAliceEmb) := rfl
  have hmap_eq_bob :
      (circuitU y).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgBobEmb⟩) =
        (circuitU y).map (PlacedGate.mapWires gmpgBobEmb) := rfl
  rw [hmap_eq_alice, hmap_eq_bob, hU]
  rw [Cslib.Quantum.Circuit.matrix_append] at hbell ⊢
  rw [mul_assoc, hbell]
  simp only [Cslib.Quantum.Circuit.matrix_append]

private theorem layersV_flatten_matrix (y x : Fin 3 → Bool) :
    Cslib.Quantum.Circuit.matrix (layersV y x).flatten =
      Cslib.Quantum.Circuit.matrix (circuitV y x) := by
  unfold layersV circuitV
  split_ifs
  · rw [List.flatten_append, Cslib.Quantum.Circuit.matrix_append,
      Cslib.Quantum.Circuit.matrix_append]
    have hbc :
        ([ [⟨2, Gate.cnot, gmpgBellPairEmb 0⟩, ⟨2, Gate.cnot, gmpgBellPairEmb 1⟩,
            ⟨2, Gate.cnot, gmpgBellPairEmb 2⟩],
           [⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
            ⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
            ⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩] ] :
          List (List (PlacedGate 6))).flatten = bellChangeCircuit := rfl
    rw [hbc]
    congr 1
    have hrev_mat (u : Fin 3 → Bool) :
        Cslib.Quantum.Circuit.matrix (layersU u).reverse.flatten =
          Cslib.Quantum.Circuit.matrix (circuitUAdj u) := by
      have hlayer_rev (M : List (PlacedGate 3)) (hM : IsDisjointLayer M) :
          Cslib.Quantum.Circuit.matrix M.reverse = Cslib.Quantum.Circuit.matrix M := by
        induction M with
        | nil => rfl
        | cons g M ih =>
          rw [List.reverse_cons, Cslib.Quantum.Circuit.matrix_append,
            Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
            Cslib.Quantum.Circuit.matrix_cons]
          rw [IsDisjointLayer, List.pairwise_cons] at hM
          rw [ih hM.2]
          have := circuit_matrix_commute_of_disjoint (C₁ := [g]) (C₂ := M)
            (fun g₁ hg₁ g₂ hg₂ => by
              simp only [List.mem_singleton] at hg₁; subst hg₁; exact hM.1 g₂ hg₂)
          simpa [Cslib.Quantum.Circuit.matrix_append] using this.symm
      have hrev_flatten (LL : List (List (PlacedGate 3)))
          (hLL : ∀ M ∈ LL, IsDisjointLayer M) :
          Cslib.Quantum.Circuit.matrix LL.reverse.flatten =
            Cslib.Quantum.Circuit.matrix LL.flatten.reverse := by
        induction LL with
        | nil => rfl
        | cons M LL ih =>
          rw [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil, Cslib.Quantum.Circuit.matrix_append,
            List.flatten_cons, List.reverse_append, Cslib.Quantum.Circuit.matrix_append,
            ih (fun N hN => hLL N (List.mem_cons_of_mem _ hN)),
            hlayer_rev M (hLL M List.mem_cons_self)]
      rw [hrev_flatten (layersU u) (layersU_disjoint u), layersU_flatten, circuitUAdj]
    have hi := circuit_matrix_interleave 5 [false, true]
      (fun b => if b then gmpgBobEmb else gmpgAliceEmb)
      (by
        simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
          or_false, false_implies, implies_true, and_true, forall_eq, Bool.false_eq_true,
          ↓reduceIte]
        intro i₁ i₂ heq
        have hv := congrArg Fin.val heq
        simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at hv; omega)
      (fun b => if b then (layersU x).reverse else (layersU y).reverse)
      (fun b => by cases b <;> simp [layersU_length])
    have hzip_eq :
        List.zipWith (· ++ ·)
          ((layersU y).reverse.map fun L => L.map (PlacedGate.mapWires gmpgAliceEmb))
          ((layersU x).reverse.map fun L => L.map (PlacedGate.mapWires gmpgBobEmb)) =
        (List.finRange 5).map fun r =>
          (((layersU y).reverse.get (r.cast (by simp [layersU_length]))).map
            (PlacedGate.mapWires gmpgAliceEmb)) ++
          (((layersU x).reverse.get (r.cast (by simp [layersU_length]))).map
            (PlacedGate.mapWires gmpgBobEmb)) := by
      refine List.ext_get (by simp [layersU_length]) fun i hi1 hi2 => ?_
      simp [List.get_eq_getElem]
    rw [hzip_eq]
    have hi' : Cslib.Quantum.Circuit.matrix
        (((List.finRange 5).map fun r =>
          (((layersU y).reverse.get (r.cast (by simp [layersU_length]))).map
            (PlacedGate.mapWires gmpgAliceEmb)) ++
          (((layersU x).reverse.get (r.cast (by simp [layersU_length]))).map
            (PlacedGate.mapWires gmpgBobEmb))).flatten) =
        Cslib.Quantum.Circuit.matrix
          (((layersU y).reverse.flatten).map (PlacedGate.mapWires gmpgAliceEmb) ++
            ((layersU x).reverse.flatten).map (PlacedGate.mapWires gmpgBobEmb)) := by
      simpa [-List.map_flatten] using hi
    rw [hi', Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_append,
      circuit_matrix_mapWires_congr gmpgAliceEmb (hrev_mat y),
      circuit_matrix_mapWires_congr gmpgBobEmb (hrev_mat x)]
  · simp

/-- The flattened layered circuit `mppLayeredCircuit n X` implements the exact same unitary as
`mppCircuit n X`. -/
theorem mppLayeredCircuit_matrix_eq (n : ℕ) (X : Fin (6 * n) → Bool) :
    Cslib.Quantum.Circuit.matrix (mppLayeredCircuit n X).toCircuit =
      Cslib.Quantum.Circuit.matrix (mppCircuit n X) := by
  set xs := (mppSplit n X).1
  set ys := (mppSplit n X).2
  have hfin_pw {k : ℕ} : (List.finRange k).Pairwise (· ≠ ·) := List.nodup_finRange k
  have hflat_congr {α : Type} {N : ℕ} (l : List α) (f g : α → Cslib.Quantum.Circuit N)
      (h : ∀ a ∈ l, Cslib.Quantum.Circuit.matrix (f a) = Cslib.Quantum.Circuit.matrix (g a)) :
      Cslib.Quantum.Circuit.matrix (l.flatMap f) = Cslib.Quantum.Circuit.matrix (l.flatMap g) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, Cslib.Quantum.Circuit.matrix_append]
      rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
  have hpart1 :
      Cslib.Quantum.Circuit.matrix
        (((List.finRange 7).map fun r =>
          (List.finRange n).flatMap fun j =>
            ((blockLayers6 (xs j) (ys j)).get (r.cast (blockLayers6_length _ _).symm)).map
              (PlacedGate.mapWires (mppBlockEmb n j))).flatten) =
      Cslib.Quantum.Circuit.matrix (mppStage12 n X) := by
    rw [circuit_matrix_interleave 7 (List.finRange n) (mppBlockEmb n)
      (hfin_pw.imp fun hne => mppBlockEmb_disjoint n hne)
      (fun j => blockLayers6 (xs j) (ys j)) (fun j => blockLayers6_length _ _)]
    exact hflat_congr (List.finRange n) _ _ fun j _ =>
      circuit_matrix_mapWires_congr (mppBlockEmb n j) (blockLayers6_flatten_matrix (xs j) (ys j))
  have hpart2 :
      Cslib.Quantum.Circuit.matrix
        (((List.finRange 7).map fun r =>
          (List.finRange (n - 1)).flatMap fun j =>
            ((layersV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)).get
                (r.cast (layersV_length _ _).symm)).map
              (PlacedGate.mapWires (mppSwapEmb n j))).flatten) =
      Cslib.Quantum.Circuit.matrix (mppStage3 n X) := by
    rw [circuit_matrix_interleave 7 (List.finRange (n - 1)) (mppSwapEmb n)
      (hfin_pw.imp fun hne => mppSwapEmb_disjoint n hne)
      (fun j => layersV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))
      (fun j => layersV_length _ _)]
    exact hflat_congr (List.finRange (n - 1)) _ _ fun j _ =>
      circuit_matrix_mapWires_congr (mppSwapEmb n j) (layersV_flatten_matrix _ _)
  have hl1 :
      ([ (List.finRange n).flatMap fun j =>
            (List.finRange 3).map fun s =>
              (⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
                fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).mapWires (mppBlockEmb n j),
         (List.finRange n).flatMap fun j =>
            (List.finRange 3).map fun s =>
              (⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6).mapWires (mppBlockEmb n j) ] ++
        (List.finRange 5).map fun r =>
          (List.finRange n).flatMap fun j =>
            (((layersU (xs j)).get (r.cast (layersU_length (xs j)).symm)).map
                (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
            (((layersU (ys j)).get (r.cast (layersU_length (ys j)).symm)).map
                (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))) =
      (List.finRange 7).map fun r =>
        (List.finRange n).flatMap fun j =>
          ((blockLayers6 (xs j) (ys j)).get (r.cast (blockLayers6_length _ _).symm)).map
            (PlacedGate.mapWires (mppBlockEmb n j)) := by
    have hfin7 : List.finRange 7 =
        [0, 1] ++ (List.finRange 5).map fun r => ⟨r.val + 2, by omega⟩ := by
      decide
    have hbl0 (j : Fin n) :
        (blockLayers6 (xs j) (ys j)).get ((0 : Fin 7).cast (blockLayers6_length _ _).symm) =
          (List.finRange 3).map fun s =>
            ⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
              fun a b _ => Subsingleton.elim a b⟩⟩ := rfl
    have hbl1 (j : Fin n) :
        (blockLayers6 (xs j) (ys j)).get ((1 : Fin 7).cast (blockLayers6_length _ _).symm) =
          (List.finRange 3).map fun s => ⟨2, Gate.cnot, gmpgBellPairEmb s⟩ := rfl
    have hbl2 (j : Fin n) (r : Fin 5) :
        (blockLayers6 (xs j) (ys j)).get
            ((⟨r.val + 2, by omega⟩ : Fin 7).cast (blockLayers6_length _ _).symm) =
          (((layersU (xs j)).get (r.cast (layersU_length (xs j)).symm)).map
              (PlacedGate.mapWires gmpgAliceEmb)) ++
          (((layersU (ys j)).get (r.cast (layersU_length (ys j)).symm)).map
              (PlacedGate.mapWires gmpgBobEmb)) := by
      fin_cases r <;> rfl
    rw [hfin7, List.map_append, List.map_cons, List.map_cons, List.map_nil, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
      · refine congrArg (List.flatMap · (List.finRange n)) (funext fun j => ?_)
        rw [hbl0 j, List.map_map]; rfl
      · refine congrArg (List.flatMap · (List.finRange n)) (funext fun j => ?_)
        rw [hbl1 j, List.map_map]; rfl
    · refine List.map_congr_left fun r _ => ?_
      refine congrArg (List.flatMap · (List.finRange n)) (funext fun j => ?_)
      simp only [hbl2 j r, List.map_append, List.map_map]
      have hmw : ∀ {m k p : ℕ} (e₁ : Fin m ↪ Fin k) (e₂ : Fin k ↪ Fin p) (g : PlacedGate m),
          (g.mapWires e₁).mapWires e₂ = g.mapWires (e₁.trans e₂) := fun _ _ _ => rfl
      simp only [Function.comp_def, hmw]
  have hlayers :
      (mppLayeredCircuit n X).layers =
        ([ (List.finRange n).flatMap fun j =>
              (List.finRange 3).map fun s =>
                (⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
                  fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).mapWires (mppBlockEmb n j),
           (List.finRange n).flatMap fun j =>
              (List.finRange 3).map fun s =>
                (⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6).mapWires (mppBlockEmb n j) ] ++
          (List.finRange 5).map fun r =>
            (List.finRange n).flatMap fun j =>
              (((layersU (xs j)).get (r.cast (layersU_length (xs j)).symm)).map
                  (PlacedGate.mapWires (gmpgAliceEmb.trans (mppBlockEmb n j)))) ++
              (((layersU (ys j)).get (r.cast (layersU_length (ys j)).symm)).map
                  (PlacedGate.mapWires (gmpgBobEmb.trans (mppBlockEmb n j))))) ++
        (List.finRange 7).map fun r =>
          (List.finRange (n - 1)).flatMap fun j =>
            ((layersV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)).get
                (r.cast (layersV_length _ _).symm)).map
              (PlacedGate.mapWires (mppSwapEmb n j)) := rfl
  rw [LayeredQuantumCircuit.toCircuit, hlayers, List.flatten_append,
    Cslib.Quantum.Circuit.matrix_append, mppCircuit, Cslib.Quantum.Circuit.matrix_append,
    hl1, hpart1, hpart2]

/-! ### Definition 1 (Magic Pentagram Problem) and Theorem 1 (`MPP ∈ QNC⁰`) -/

/-- **Definition 1 (Magic Pentagram Problem, `main.tex:448-456`)**:
output string `Z^{out} ∈ {0, 1}^{6n}` is a valid solution for input `X^{in} ∈ {0, 1}^{6n}` iff
`Pr_{X^{in}}[Z^{out}] = |⟨Z^{out} | 𝒞^{MPP}(X^{in}) | 0^{6n}⟩|² > 0`. -/
@[expose] def IsMPPSolution (n : ℕ) (X Z : Fin (6 * n) → Bool) : Prop :=
  0 < ‖(Cslib.Quantum.Circuit.run (mppCircuit n X) (fun _ => false)).ofLp Z‖ ^ 2

/-- Probability that a probabilistic output distribution `μ` solves the magic pentagram problem
on input `X`. -/
@[expose] noncomputable def mppSuccessProbOn (n : ℕ) (μ : PMF (Fin (6 * n) → Bool))
    (X : Fin (6 * n) → Bool) : ℝ :=
  (μ.toOuterMeasure {Z | IsMPPSolution n X Z}).toReal

theorem mppSuccessProbOn_eq_toOuterMeasure (n : ℕ) (μ : PMF (Fin (6 * n) → Bool))
    (X : Fin (6 * n) → Bool) :
    mppSuccessProbOn n μ X = (μ.toOuterMeasure {Z | IsMPPSolution n X Z}).toReal := rfl

/-- **Theorem 1 (Magic pentagram problem is in `QNC⁰`, `main.tex:460-462`)**:
for every `n` and every input `X^{in} ∈ {0, 1}^{6n}`, the constant-depth (`depth = 14`),
2-qubit-gate (`arity ≤ 2`), linear-size (`size ≤ 78n`) quantum circuit `mppLayeredCircuit n X`
solves the magic pentagram problem with certainty (probability `1`). -/
theorem thm_mpp_in_QNC0 (n : ℕ) (X : Fin (6 * n) → Bool) :
    (mppLayeredCircuit n X).depth = 14 ∧
    (mppLayeredCircuit n X).MaxArityLe 2 ∧
    mppSuccessProbOn n (Cslib.Quantum.Circuit.measure (mppLayeredCircuit n X).toCircuit
      (fun _ => false)) X = 1 := by
  refine ⟨mppLayeredCircuit_depth n X, mppLayeredCircuit_maxArityLe n X, ?_⟩
  rw [mppSuccessProbOn]
  have hmeas_eq :
      Cslib.Quantum.Circuit.measure (mppLayeredCircuit n X).toCircuit (fun _ => false) =
        Cslib.Quantum.Circuit.measure (mppCircuit n X) (fun _ => false) := by
    ext Z
    simp only [Cslib.Quantum.Circuit.measure_apply, Cslib.Quantum.Circuit.run,
      Cslib.Quantum.Circuit.eval, mppLayeredCircuit_matrix_eq]
  rw [hmeas_eq]
  have hsub : (Cslib.Quantum.Circuit.measure (mppCircuit n X) (fun _ => false)).support ⊆
      {Z | IsMPPSolution n X Z} := by
    intro Z hZ
    rw [PMF.mem_support_iff, Cslib.Quantum.Circuit.measure_apply] at hZ
    change 0 < ‖(Cslib.Quantum.Circuit.run (mppCircuit n X) (fun _ => false)).ofLp Z‖ ^ 2
    by_contra hle
    push Not at hle
    have hzero : ‖(Cslib.Quantum.Circuit.run (mppCircuit n X) (fun _ => false)).ofLp Z‖ ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    exact hZ (by rw [hzero, ENNReal.ofReal_zero])
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub, ENNReal.toReal_one]

end Papers.arxiv_2209_15188
