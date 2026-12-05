module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.SparseBlockEncoding
public import Papers.arxiv_2212_13969.TensorCircuits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Taylor-Series Linear Combination of Unitaries (LCU)

This module constructs the truncated Taylor-series Linear Combination of Unitaries (LCU) circuit
`taylorSegmentLCUSmall` implementing the exact `(1 / 2) S_K(Δt, H̃)` block-encoding for sparse
Hamiltonian simulation (Lemma 2, `eq:lemmasimulation`, `main.tex:130-133`).

## Main definitions

* `Papers.arxiv_2212_13969.taylorTruncMatrix`: truncated Taylor polynomial
  `S_K(Δt, H̃) = ∑_{k=0}^K (1 / k!) ((-i Δt) • H̃)^k`.
* `Papers.arxiv_2212_13969.taylorSegmentLCUSmall`: LCU circuit on `m + taylorActiveAncillas m b K`
  qubits implementing the exact `(1 / 2) S_K` block-encoding using `4 * K` sparse oracle queries.

## Main results

* `Papers.arxiv_2212_13969.selectTaylorSeqAux_inner`: exact `((-i / α) H̃)^{min t k}` power
  induction for the sequential controlled sparse block-encoding circuit.
* `Papers.arxiv_2212_13969.taylorSegmentLCUSmall_block`: exact `(2 : ℂ)⁻¹ * S_K y x` block
  encoding on the all-zero ancilla subspace.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Truncated Taylor polynomial and register layout -/

/-- Truncated degree-`K` Taylor polynomial `S_K(Δt, H̃) = ∑_{k=0}^K (1 / k!) ((-i Δt) • H̃)^k`. -/
noncomputable def taylorTruncMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H : Matrix ι ι ℂ) (K : ℕ) : Matrix ι ι ℂ :=
  ∑ k : Fin (K + 1), (((k.val.factorial : ℝ) : ℂ)⁻¹) • (((-Complex.I * (Δt : ℂ)) • H) ^ k.val)

theorem toEuclideanCLM_taylorTruncMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H : Matrix ι ι ℂ) (K : ℕ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (taylorTruncMatrix Δt H K) =
      ∑ n ∈ Finset.range (K + 1),
        ((n.factorial : ℂ)⁻¹) •
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((-Complex.I * (Δt : ℂ)) • H) ^ n) := by
  unfold taylorTruncMatrix
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n ↦
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      ((((n.factorial : ℝ) : ℂ)⁻¹) • (((-Complex.I * (Δt : ℂ)) • H) ^ n))) (K + 1)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, map_pow]
  simp

/-- Sum of Taylor weights `s_K(z) = ∑_{k=0}^K z^k / k!`. -/
noncomputable def taylorWeightSum (z : ℝ) (K : ℕ) : ℝ :=
  ∑ k : Fin (K + 1), z ^ k.val / (k.val.factorial : ℝ)

/-- Normalized Taylor weights `w_k(z) = (z^k / k!) / s_K(z)`. -/
noncomputable def taylorWeights (z : ℝ) (K : ℕ) (k : Fin (K + 1)) : ℝ :=
  (z ^ k.val / (k.val.factorial : ℝ)) / taylorWeightSum z K

theorem one_le_taylorWeightSum {z : ℝ} (hz : 0 ≤ z) (K : ℕ) : 1 ≤ taylorWeightSum z K := by
  unfold taylorWeightSum
  have h0 : (1 : ℝ) = z ^ (0 : Fin (K + 1)).val / ((0 : Fin (K + 1)).val.factorial : ℝ) := by
    simp
  rw [h0]
  exact Finset.single_le_sum (f := fun k : Fin (K + 1) ↦ z ^ k.val / (k.val.factorial : ℝ))
    (fun k _ ↦ by positivity) (Finset.mem_univ (0 : Fin (K + 1)))

theorem taylorWeightSum_pos {z : ℝ} (hz : 0 ≤ z) (K : ℕ) : 0 < taylorWeightSum z K :=
  lt_of_lt_of_le zero_lt_one (one_le_taylorWeightSum hz K)

theorem taylorWeightSum_le_exp {z : ℝ} (hz : 0 ≤ z) (K : ℕ) :
    taylorWeightSum z K ≤ Real.exp z := by
  unfold taylorWeightSum
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k / (k.factorial : ℝ)) (K + 1)]
  exact Real.sum_le_exp_of_nonneg hz (K + 1)

theorem taylorWeightSum_le_two {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ Real.log 2) (K : ℕ) :
    taylorWeightSum z K ≤ 2 := by
  calc
    taylorWeightSum z K ≤ Real.exp z := taylorWeightSum_le_exp hz0 K
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hz1
    _ = 2 := Real.exp_log (by norm_num)

theorem taylorWeights_nonneg {z : ℝ} (hz : 0 ≤ z) (K : ℕ) (k : Fin (K + 1)) :
    0 ≤ taylorWeights z K k := by
  unfold taylorWeights
  exact div_nonneg (by positivity) (taylorWeightSum_pos hz K).le

theorem taylorWeights_sum {z : ℝ} (hz : 0 ≤ z) (K : ℕ) :
    ∑ k : Fin (K + 1), taylorWeights z K k = 1 := by
  unfold taylorWeights
  rw [← Finset.sum_div]
  exact div_self (taylorWeightSum_pos hz K).ne'

/-- Active LCU ancilla count for one Taylor segment: `K` clock qubits, `K` disjoint sparse
block-encoding ancilla blocks of size `sparseAncillaCount m b`, and `1` padding qubit. -/
abbrev taylorActiveAncillas (m b K : ℕ) : ℕ :=
  K + K * sparseAncillaCount m b + 1

/-- Total ancilla count for one OAA segment (reused across all `r` segments): `A` active LCU
ancillas, `A` reflection scratch ancillas, and `1` reflection phase target qubit. -/
abbrev taylorSegmentAncillas (m b K : ℕ) : ℕ :=
  taylorActiveAncillas m b K + (taylorActiveAncillas m b K + 1)

theorem taylorActiveAncillas_gt_add_mul (m b K : ℕ) :
    K + K * sparseAncillaCount m b < taylorActiveAncillas m b K := by
  dsimp [taylorActiveAncillas]; omega

theorem taylorSegmentAncillas_eq_two_mul_add_one (m b K : ℕ) :
    taylorSegmentAncillas m b K = 2 * taylorActiveAncillas m b K + 1 := by
  dsimp [taylorSegmentAncillas]; omega

theorem taylorSegmentAncillas_le (m b K : ℕ) (hK : 1 ≤ K) :
    taylorSegmentAncillas m b K ≤ 25 * K * (m + b + 1) := by
  have hs := sparseAncillaCount_le_linear m b
  dsimp [taylorSegmentAncillas, taylorActiveAncillas]
  nlinarith

/-- Canonical `SparseReg` layout on `1 + m + sparseAncillaCount m b` wires:
wire `0` is `clk`, wires `1..m` are `sys`, and wires `m+1..m+B` are `anc`. -/
def canonicalSparseReg (m b : ℕ) : SparseReg m b (1 + m + sparseAncillaCount m b) where
  clk := ⟨0, by omega⟩
  sys := ⟨fun i ↦ ⟨1 + i.val, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  anc := ⟨fun i ↦ ⟨1 + m + i.val, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  clk_ne_sys i h := by have := congrArg Fin.val h; change 0 = 1 + i.val at this; omega
  clk_ne_anc i h := by have := congrArg Fin.val h; change 0 = 1 + m + i.val at this; omega
  sys_ne_anc i j h := by
    have := congrArg Fin.val h
    change 1 + i.val = 1 + m + j.val at this
    omega

theorem canonicalSparseReg_clk_val (m b : ℕ) : (canonicalSparseReg m b).clk.val = 0 := by rfl

theorem canonicalSparseReg_sys_val (m b : ℕ) (i : Fin m) :
    ((canonicalSparseReg m b).sys i).val = 1 + i.val := by rfl

theorem canonicalSparseReg_anc_val (m b : ℕ) (i : Fin (sparseAncillaCount m b)) :
    ((canonicalSparseReg m b).anc i).val = 1 + m + i.val := by rfl

/-- Wire embedding of the `j`-th sparse block-encoding call (`1 + m + B` wires) into the
`(m + A)`-qubit small LCU register: `clk ↦ m + j`, `sys i ↦ i`, `anc i ↦ m + K + j * B + i`. -/
def taylorCallEmb (m b K : ℕ) (j : Fin K) :
    Fin (1 + m + sparseAncillaCount m b) ↪ Fin (m + taylorActiveAncillas m b K) :=
  ⟨fun w ↦
    if h0 : w.val = 0 then
      ⟨m + j.val, by dsimp [taylorActiveAncillas]; omega⟩
    else if h1 : w.val < 1 + m then
      ⟨w.val - 1, by dsimp [taylorActiveAncillas]; omega⟩
    else
      ⟨m + K + j.val * sparseAncillaCount m b + (w.val - (1 + m)), by
        have hlt : (j.val + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
          Nat.mul_le_mul_right _ j.isLt
        have hmul : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
            K * sparseAncillaCount m b := by
          linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
        dsimp [taylorActiveAncillas]
        omega⟩, by
    intro w₁ w₂ heq
    have hval := congrArg Fin.val heq
    by_cases h01 : w₁.val = 0 <;> by_cases h02 : w₂.val = 0
    · exact Fin.ext (by omega)
    · by_cases h12 : w₂.val < 1 + m <;> simp [h01, h02, h12] at hval <;> omega
    · by_cases h11 : w₁.val < 1 + m <;> simp [h01, h02, h11] at hval <;> omega
    · by_cases h11 : w₁.val < 1 + m <;> by_cases h12 : w₂.val < 1 + m <;>
        simp [h01, h02, h11, h12] at hval
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)⟩

/-- Clock register embedding `clk[0..K-1]` inside `m + taylorActiveAncillas m b K` wires. -/
def taylorClkEmb (m b K : ℕ) : Fin K ↪ Fin (m + taylorActiveAncillas m b K) :=
  ⟨fun j ↦ ⟨m + j.val, by dsimp [taylorActiveAncillas]; omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- System register embedding `sys[0..m-1]` inside `m + taylorActiveAncillas m b K` wires. -/
def taylorSysEmb (m b K : ℕ) : Fin m ↪ Fin (m + taylorActiveAncillas m b K) :=
  Fin.castAddEmb (taylorActiveAncillas m b K)

/-- `j`-th ancilla block embedding inside `m + taylorActiveAncillas m b K` wires. -/
def taylorBlockEmb (m b K : ℕ) (j : Fin K) :
    Fin (sparseAncillaCount m b) ↪ Fin (m + taylorActiveAncillas m b K) :=
  ⟨fun i ↦ ⟨m + K + j.val * sparseAncillaCount m b + i.val, by
      have hlt : (j.val + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
        Nat.mul_le_mul_right _ j.isLt
      have hmul : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
          K * sparseAncillaCount m b := by
        linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
      dsimp [taylorActiveAncillas]
      omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Padding qubit wire inside `m + taylorActiveAncillas m b K` wires. -/
def taylorPadWire (m b K : ℕ) : Fin (m + taylorActiveAncillas m b K) :=
  ⟨m + K + K * sparseAncillaCount m b, by dsimp [taylorActiveAncillas]; omega⟩

theorem taylorClkEmb_val (m b K : ℕ) (j : Fin K) :
    (taylorClkEmb m b K j).val = m + j.val := by rfl

theorem taylorSysEmb_val (m b K : ℕ) (i : Fin m) :
    (taylorSysEmb m b K i).val = i.val := by rfl

theorem taylorBlockEmb_val (m b K : ℕ) (j : Fin K) (i : Fin (sparseAncillaCount m b)) :
    (taylorBlockEmb m b K j i).val = m + K + j.val * sparseAncillaCount m b + i.val := by rfl

theorem taylorPadWire_val (m b K : ℕ) :
    (taylorPadWire m b K).val = m + K + K * sparseAncillaCount m b := by rfl

theorem taylorCallEmb_val (m b K : ℕ) (j : Fin K) (w : Fin (1 + m + sparseAncillaCount m b)) :
    (taylorCallEmb m b K j w).val =
      if w.val = 0 then m + j.val
      else if w.val < 1 + m then w.val - 1
      else m + K + j.val * sparseAncillaCount m b + (w.val - (1 + m)) := by
  change (if h0 : w.val = 0 then
      (⟨m + j.val, _⟩ : Fin (m + taylorActiveAncillas m b K))
    else if h1 : w.val < 1 + m then
      ⟨w.val - 1, _⟩
    else
      ⟨m + K + j.val * sparseAncillaCount m b + (w.val - (1 + m)), _⟩).val = _
  split_ifs <;> rfl

theorem taylorCallEmb_clk (m b K : ℕ) (j : Fin K) :
    taylorCallEmb m b K j (canonicalSparseReg m b).clk = taylorClkEmb m b K j := by
  apply Fin.ext
  rw [taylorCallEmb_val, taylorClkEmb_val, canonicalSparseReg_clk_val]
  simp

theorem taylorCallEmb_sys (m b K : ℕ) (j : Fin K) (i : Fin m) :
    taylorCallEmb m b K j ((canonicalSparseReg m b).sys i) = taylorSysEmb m b K i := by
  apply Fin.ext
  rw [taylorCallEmb_val, taylorSysEmb_val, canonicalSparseReg_sys_val]
  have h1 : ¬ (1 + i.val = 0) := by omega
  have h2 : 1 + i.val < 1 + m := by omega
  simp only [eq_false h1, eq_true h2, ↓reduceIte]
  omega

theorem taylorCallEmb_anc (m b K : ℕ) (j : Fin K) (i : Fin (sparseAncillaCount m b)) :
    taylorCallEmb m b K j ((canonicalSparseReg m b).anc i) = taylorBlockEmb m b K j i := by
  apply Fin.ext
  rw [taylorCallEmb_val, taylorBlockEmb_val, canonicalSparseReg_anc_val]
  have h1 : ¬ (1 + m + i.val = 0) := by omega
  have h2 : ¬ (1 + m + i.val < 1 + m) := by omega
  simp only [eq_false h1, eq_false h2, ↓reduceIte]
  omega

/-- Sequential controlled sparse block-encoding calls `j = 0, ..., t - 1` on `m + A` wires. -/
noncomputable def selectTaylorSeqAux {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    (t : ℕ) → t ≤ K → OracleCircuit (OracleCircuit.sparseOracles sa)
      (m + taylorActiveAncillas m b K)
  | 0, _ => []
  | t' + 1, ht =>
    selectTaylorSeqAux sa K t' (by omega) ++
    OracleCircuit.mapWires (taylorCallEmb m b K ⟨t', ht⟩)
      (ctrlSparseBlockEncode sa (canonicalSparseReg m b))

/-- Full `K`-step controlled sparse block-encoding sequence on `m + A` wires. -/
noncomputable def selectTaylorSeq {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) (m + taylorActiveAncillas m b K) :=
  selectTaylorSeqAux sa K K le_rfl

theorem queryCount_selectTaylorSeqAux {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ K),
      OracleCircuit.queryCount (selectTaylorSeqAux sa K t ht) = 4 * t
  | 0, _ => by simp [selectTaylorSeqAux]
  | t' + 1, ht => by
    simp only [selectTaylorSeqAux, OracleCircuit.queryCount_append,
      OracleCircuit.queryCount_mapWires, queryCount_ctrlSparseBlockEncode,
      queryCount_selectTaylorSeqAux sa K t' (by omega)]
    omega

theorem gateCount_selectTaylorSeqAux_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ K),
      OracleCircuit.gateCount (selectTaylorSeqAux sa K t ht) ≤ t * (9 * m + 24 * b + 71)
  | 0, _ => by simp [selectTaylorSeqAux]
  | t' + 1, ht => by
    simp only [selectTaylorSeqAux, OracleCircuit.gateCount_append,
      OracleCircuit.gateCount_mapWires]
    have ih := gateCount_selectTaylorSeqAux_le sa K t' (by omega)
    have hstep := gateCount_ctrlSparseBlockEncode_le sa (canonicalSparseReg m b)
    calc
      OracleCircuit.gateCount (selectTaylorSeqAux sa K t' (by omega)) +
          OracleCircuit.gateCount (ctrlSparseBlockEncode sa (canonicalSparseReg m b))
          ≤ t' * (9 * m + 24 * b + 71) + (9 * m + 24 * b + 71) := Nat.add_le_add ih hstep
      _ = (t' + 1) * (9 * m + 24 * b + 71) := by ring

/-- Basis bitstring on `m + taylorActiveAncillas m b K` with `sys = x`, `clk = prefixOnes k`,
and all block ancillas + padding qubit set to `false`. -/
noncomputable def taylorBasisBits (m b K : ℕ) (x : Fin m → Bool) (k : Fin (K + 1)) :
    Fin (m + taylorActiveAncillas m b K) → Bool :=
  prefixOnesState (taylorClkEmb m b K)
    ((splitBitsEquiv m (taylorActiveAncillas m b K)).symm (x, zeroBits _)) k.val

theorem taylorBasisBits_sys (m b K : ℕ) (x : Fin m → Bool) (k : Fin (K + 1)) (i : Fin m) :
    taylorBasisBits m b K x k (taylorSysEmb m b K i) = x i := by
  unfold taylorBasisBits
  rw [prefixOnesState_apply_of_not_mem _ _ _ (fun j heq ↦ by
    have hval := congrArg Fin.val heq
    rw [taylorClkEmb_val, taylorSysEmb_val] at hval
    omega)]
  exact splitBitsEquiv_symm_castAdd x (zeroBits _) i

theorem taylorBasisBits_clk (m b K : ℕ) (x : Fin m → Bool) (k : Fin (K + 1)) (j : Fin K) :
    taylorBasisBits m b K x k (taylorClkEmb m b K j) = decide (j.val < k.val) :=
  prefixOnesState_apply_emb (taylorClkEmb m b K) _ k.val j

theorem taylorBasisBits_block (m b K : ℕ) (x : Fin m → Bool) (k : Fin (K + 1))
    (j : Fin K) (i : Fin (sparseAncillaCount m b)) :
    taylorBasisBits m b K x k (taylorBlockEmb m b K j i) = false := by
  unfold taylorBasisBits
  rw [prefixOnesState_apply_of_not_mem _ _ _ (fun j' heq ↦ by
    have hval := congrArg Fin.val heq
    rw [taylorClkEmb_val, taylorBlockEmb_val] at hval
    omega)]
  have hge : ¬ (taylorBlockEmb m b K j i).val < m := by rw [taylorBlockEmb_val]; omega
  rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]

theorem taylorBasisBits_pad (m b K : ℕ) (x : Fin m → Bool) (k : Fin (K + 1)) :
    taylorBasisBits m b K x k (taylorPadWire m b K) = false := by
  unfold taylorBasisBits
  rw [prefixOnesState_apply_of_not_mem _ _ _ (fun j' heq ↦ by
    have hval := congrArg Fin.val heq
    rw [taylorClkEmb_val, taylorPadWire_val] at hval
    omega)]
  have hge : ¬ (taylorPadWire m b K).val < m := by rw [taylorPadWire_val]; omega
  rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]

/-- Every wire of `Fin (m + taylorActiveAncillas m b K)` falls into `sys`, `clk`, some `block j`,
or `pad`. -/
theorem taylorActive_wire_cases {m b K : ℕ}
    (w : Fin (m + taylorActiveAncillas m b K)) :
    (∃ i : Fin m, taylorSysEmb m b K i = w) ∨
    (∃ j : Fin K, taylorClkEmb m b K j = w) ∨
    (∃ (j : Fin K) (i : Fin (sparseAncillaCount m b)), taylorBlockEmb m b K j i = w) ∨
    w = taylorPadWire m b K := by
  by_cases h1 : w.val < m
  · exact Or.inl ⟨⟨w.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : w.val < m + K
    · refine Or.inr (Or.inl ⟨⟨w.val - m, by omega⟩, Fin.ext ?_⟩)
      rw [taylorClkEmb_val]; dsimp; omega
    · by_cases h3 : w.val < m + K + K * sparseAncillaCount m b
      · right; right; left
        set B := sparseAncillaCount m b
        have hB : 0 < B := sparseAncillaCount_pos m b
        set d := w.val - (m + K)
        have hd : d < K * B := by omega
        have hj : d / B < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hi : d % B < B := Nat.mod_lt d hB
        refine ⟨⟨d / B, hj⟩, ⟨d % B, hi⟩, Fin.ext ?_⟩
        rw [taylorBlockEmb_val]
        have hdm : B * (d / B) + d % B = d := Nat.div_add_mod d B
        have hcomm : d / B * B = B * (d / B) := mul_comm _ _
        dsimp [B, d] at hdm hcomm ⊢
        omega
      · right; right; right
        apply Fin.ext
        have hlt := w.isLt
        rw [taylorPadWire_val]
        dsimp [taylorActiveAncillas] at hlt
        omega

/-- Helper: `selectTaylorSeqAux sa K t ht` never touches wires outside all `taylorCallEmb j`
for `j < t`. -/
private theorem selectTaylorSeqAux_preserves_future {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ)
    (t : ℕ) (ht : t ≤ K) (u v : Fin (m + taylorActiveAncillas m b K) → Bool)
    (w : Fin (m + taylorActiveAncillas m b K))
    (hw : ∀ (j : Fin K), j.val < t → ∀ q, taylorCallEmb m b K j q ≠ w)
    (hne : v w ≠ u w) :
    inner ℂ (ket v) (OracleCircuit.eval (selectTaylorSeqAux sa K t ht) (ket u)) = 0 := by
  induction t generalizing u v with
  | zero =>
    simp only [selectTaylorSeqAux, OracleCircuit.eval_nil, ket_inner_ket_eq]
    have hvu : v ≠ u := fun h ↦ hne (congrFun h w)
    simp [hvu]
  | succ t' ih =>
    simp only [selectTaylorSeqAux, OracleCircuit.eval_append]
    rw [← sum_smul_ket (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket u)),
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [map_smul, inner_smul_right, eval_ket_ofLp_eq_inner]
    by_cases hzw : z w = u w
    · rw [inner_ket_eval_mapWires]
      have hnot : ¬ ∀ w', (∀ q, taylorCallEmb m b K ⟨t', ht⟩ q ≠ w') → v w' = z w' := by
        intro hall
        have hvw : v w = z w := hall w (hw ⟨t', ht⟩ (by dsimp; omega))
        exact hne (hvw.trans hzw)
      simp [hnot]
    · have h0 := ih (by omega) u z (fun j hj q ↦ hw j (by omega) q) hzw
      rw [h0, zero_mul]

/-- **Exact Taylor power induction for `selectTaylorSeqAux`**: for every `t ≤ K`,
`⟨y_{k'} | selectTaylorSeqAux t | x_k⟩ = if k' = k then ((-i/α) H̃)^{min t k} y x else 0`. -/
theorem selectTaylorSeqAux_inner {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ K) (k k' : Fin (K + 1)) (x y : Fin m → Bool),
      inner ℂ (ket (taylorBasisBits m b K y k'))
          (OracleCircuit.eval (selectTaylorSeqAux sa K t ht)
            (ket (taylorBasisBits m b K x k))) =
        if k' = k then
          ((((-Complex.I / (blockAlpha m s b scale : ℂ)) • sa.approxMatrix) ^ (min t k.val)) y x)
        else 0 := by
  intro t
  set M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    (-Complex.I / (blockAlpha m s b scale : ℂ)) • sa.approxMatrix
  induction t with
  | zero =>
    intro _ k k' x y
    simp only [selectTaylorSeqAux, OracleCircuit.eval_nil, ket_inner_ket_eq, Nat.zero_min,
      pow_zero, Matrix.one_apply]
    have hiff : taylorBasisBits m b K y k' = taylorBasisBits m b K x k ↔ k' = k ∧ y = x := by
      constructor
      · intro heq
        refine ⟨?_, ?_⟩
        · apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbit := congrFun heq (taylorClkEmb m b K ⟨k'.val, by omega⟩)
            rw [taylorBasisBits_clk, taylorBasisBits_clk] at hbit
            simp [hlt] at hbit
          · have hbit := congrFun heq (taylorClkEmb m b K ⟨k.val, by omega⟩)
            rw [taylorBasisBits_clk, taylorBasisBits_clk] at hbit
            simp [hgt] at hbit
        · ext i
          have := congrFun heq (taylorSysEmb m b K i)
          rwa [taylorBasisBits_sys, taylorBasisBits_sys] at this
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hkk : k' = k
    · subst hkk
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : taylorBasisBits m b K y k' ≠ taylorBasisBits m b K x k' :=
          fun h ↦ hyx (hiff.mp h).2
        simp only [eq_false hyx, eq_false hne, ↓reduceIte]
    · have hne : taylorBasisBits m b K y k' ≠ taylorBasisBits m b K x k :=
        fun h ↦ hkk (hiff.mp h).1
      simp only [eq_false hkk, eq_false hne, ↓reduceIte]
  | succ t' ih =>
    intro ht k k' x y
    set yB := taylorBasisBits m b K y k'
    set xB := taylorBasisBits m b K x k
    set reg0 := canonicalSparseReg m b
    set emb := taylorCallEmb m b K ⟨t', ht⟩
    simp only [selectTaylorSeqAux, OracleCircuit.eval_append]
    rw [← sum_smul_ket (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)),
      map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, eval_ket_ofLp_eq_inner]
    have hsurv : ∀ z : Fin (m + taylorActiveAncillas m b K) → Bool,
        inner ℂ (ket z) (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
          inner ℂ (ket yB)
            (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
              (ket z)) ≠ 0 →
        z = taylorBasisBits m b K (z ∘ taylorSysEmb m b K) k' := by
      intro z hnz
      have h1 : inner ℂ (ket z)
          (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) ≠ 0 :=
        left_ne_zero_of_mul hnz
      have h2 : inner ℂ (ket yB)
          (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
            (ket z)) ≠ 0 := right_ne_zero_of_mul hnz
      have hz_bt : ∀ i : Fin (sparseAncillaCount m b),
          z (taylorBlockEmb m b K ⟨t', ht⟩ i) = false := by
        intro i
        by_contra hne
        have hfalse : xB (taylorBlockEmb m b K ⟨t', ht⟩ i) = false :=
          taylorBasisBits_block m b K x k ⟨t', ht⟩ i
        have hneq : z (taylorBlockEmb m b K ⟨t', ht⟩ i) ≠
            xB (taylorBlockEmb m b K ⟨t', ht⟩ i) := by rw [hfalse]; exact hne
        apply h1
        refine selectTaylorSeqAux_preserves_future sa K t' (by omega) xB z
          (taylorBlockEmb m b K ⟨t', ht⟩ i) ?_ hneq
        intro j hj q heq
        have hval := congrArg Fin.val heq
        rw [taylorCallEmb_val, taylorBlockEmb_val] at hval
        have hlt_j : (j.val + 1) * sparseAncillaCount m b ≤ t' * sparseAncillaCount m b :=
          Nat.mul_le_mul_right (sparseAncillaCount m b) hj
        have hmul_j : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
            t' * sparseAncillaCount m b := by
          linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
        by_cases h0 : q.val = 0
        · simp only [eq_true h0, ↓reduceIte] at hval; omega
        · by_cases h1q : q.val < 1 + m
          · simp only [eq_false h0, eq_true h1q, ↓reduceIte] at hval; omega
          · simp only [eq_false h0, eq_false h1q, ↓reduceIte] at hval
            have hqlt : q.val - (1 + m) < sparseAncillaCount m b := by omega
            omega
      rw [inner_ket_eval_mapWires] at h2
      have hout : ∀ w, (∀ q, emb q ≠ w) → yB w = z w := by
        by_contra hnot; simp [hnot] at h2
      simp only [eq_true hout, ↓reduceIte] at h2
      have hanc_z : ∀ i, (z ∘ emb) (reg0.anc i) = false := fun i ↦ by
        simp only [Function.comp_apply, emb, reg0, taylorCallEmb_anc]; exact hz_bt i
      have hanc_y : ∀ i, (yB ∘ emb) (reg0.anc i) = false := fun i ↦ by
        simp only [Function.comp_apply, emb, reg0, taylorCallEmb_anc]
        exact taylorBasisBits_block m b K y k' ⟨t', ht⟩ i
      have hz_clk : z (taylorClkEmb m b K ⟨t', ht⟩) = yB (taylorClkEmb m b K ⟨t', ht⟩) := by
        cases hc : (z ∘ emb) reg0.clk
        · rw [ctrlSparseBlockEncode_eval_clk_false sa reg0 (z ∘ emb) hc hanc_z,
            ket_inner_ket_eq] at h2
          have heq : yB ∘ emb = z ∘ emb := by by_contra hne; simp [hne] at h2
          have := congrFun heq reg0.clk
          simpa [emb, reg0, taylorCallEmb_clk] using this.symm
        · rw [ctrlSparseBlockEncode_block_clk_true_ite sa reg0 (z ∘ emb) (yB ∘ emb) hc hanc_z
            hanc_y] at h2
          have hext : ∀ w, (∀ i, reg0.sys i ≠ w) → (∀ i, reg0.anc i ≠ w) →
              (yB ∘ emb) w = (z ∘ emb) w := by
            by_contra hnot
            simp only [eq_false hnot, ↓reduceIte] at h2
            exact h2 rfl
          have := hext reg0.clk (fun i h ↦ reg0.clk_ne_sys i h.symm)
            (fun i h ↦ reg0.clk_ne_anc i h.symm)
          simpa [emb, reg0, taylorCallEmb_clk] using this.symm
      ext w
      rcases taylorActive_wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, i, rfl⟩ | rfl
      · rw [taylorBasisBits_sys]; rfl
      · rw [taylorBasisBits_clk]
        by_cases hjt : j = ⟨t', ht⟩
        · subst hjt; rw [hz_clk]; exact taylorBasisBits_clk m b K y k' ⟨t', ht⟩
        · have hout_j : ∀ q, emb q ≠ taylorClkEmb m b K j := by
            intro q heq
            have hval := congrArg Fin.val heq
            dsimp only [emb] at hval
            rw [taylorCallEmb_val, taylorClkEmb_val] at hval
            by_cases h0 : q.val = 0
            · simp only [eq_true h0, ↓reduceIte] at hval
              exact hjt (Fin.ext (by dsimp; omega))
            · by_cases h1q : q.val < 1 + m
              · simp only [eq_false h0, eq_true h1q, ↓reduceIte] at hval; omega
              · simp only [eq_false h0, eq_false h1q, ↓reduceIte] at hval; omega
          rw [← hout _ hout_j]; exact taylorBasisBits_clk m b K y k' j
      · rw [taylorBasisBits_block]
        by_cases hjt : j = ⟨t', ht⟩
        · subst hjt; exact hz_bt i
        · have hout_b : ∀ q, emb q ≠ taylorBlockEmb m b K j i := by
            intro q heq
            have hval := congrArg Fin.val heq
            dsimp only [emb] at hval
            rw [taylorCallEmb_val, taylorBlockEmb_val] at hval
            by_cases h0 : q.val = 0
            · simp only [eq_true h0, ↓reduceIte] at hval; omega
            · by_cases h1q : q.val < 1 + m
              · simp only [eq_false h0, eq_true h1q, ↓reduceIte] at hval; omega
              · simp only [eq_false h0, eq_false h1q, ↓reduceIte] at hval
                have hqlt : q.val - (1 + m) < sparseAncillaCount m b := by omega
                have hilt : i.val < sparseAncillaCount m b := i.isLt
                have hne_val : t' ≠ j.val := fun h ↦ hjt (Fin.ext h.symm)
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (t' + 1) * sparseAncillaCount m b ≤ j.val * sparseAncillaCount m b :=
                    Nat.mul_le_mul_right (sparseAncillaCount m b) hlt
                  have : t' * sparseAncillaCount m b + sparseAncillaCount m b ≤
                      j.val * sparseAncillaCount m b := by
                    linarith [Nat.add_mul t' 1 (sparseAncillaCount m b)]
                  omega
                · have : (j.val + 1) * sparseAncillaCount m b ≤ t' * sparseAncillaCount m b :=
                    Nat.mul_le_mul_right (sparseAncillaCount m b) hgt
                  have : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
                      t' * sparseAncillaCount m b := by
                    linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
                  omega
          rw [← hout _ hout_b]; exact taylorBasisBits_block m b K y k' j i
      · rw [taylorBasisBits_pad]
        have hout_p : ∀ q, emb q ≠ taylorPadWire m b K := by
          intro q heq
          have hval := congrArg Fin.val heq
          dsimp only [emb] at hval
          rw [taylorCallEmb_val, taylorPadWire_val] at hval
          have hlt : (t' + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
            Nat.mul_le_mul_right (sparseAncillaCount m b) ht
          have hmul : t' * sparseAncillaCount m b + sparseAncillaCount m b ≤
              K * sparseAncillaCount m b := by
            linarith [Nat.add_mul t' 1 (sparseAncillaCount m b)]
          by_cases h0 : q.val = 0
          · simp only [eq_true h0, ↓reduceIte] at hval; omega
          · by_cases h1q : q.val < 1 + m
            · simp only [eq_false h0, eq_true h1q, ↓reduceIte] at hval; omega
            · simp only [eq_false h0, eq_false h1q, ↓reduceIte] at hval
              have hqlt : q.val - (1 + m) < sparseAncillaCount m b := by omega
              omega
        rw [← hout _ hout_p]; exact taylorBasisBits_pad m b K y k'
    have hsum_eq : (∑ z : Fin (m + taylorActiveAncillas m b K) → Bool,
        inner ℂ (ket z) (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
          inner ℂ (ket yB)
            (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
              (ket z))) =
        ∑ u : Fin m → Bool,
          inner ℂ (ket (taylorBasisBits m b K u k'))
            (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
          inner ℂ (ket yB)
            (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
              (ket (taylorBasisBits m b K u k'))) := by
      have hfilt : (∑ z : Fin (m + taylorActiveAncillas m b K) → Bool,
          inner ℂ (ket z) (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
            inner ℂ (ket yB)
              (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
                (ket z))) =
          ∑ z ∈ Finset.univ.filter
              (fun z ↦ z = taylorBasisBits m b K (z ∘ taylorSysEmb m b K) k'),
            inner ℂ (ket z)
              (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
            inner ℂ (ket yB)
              (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
                (ket z)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_
        by_contra hnz
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hsurv z hnz⟩)
      rw [hfilt]
      symm
      refine Finset.sum_nbij (fun u : Fin m → Bool ↦ taylorBasisBits m b K u k') ?_ ?_ ?_ ?_
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsys : taylorBasisBits m b K u k' ∘ taylorSysEmb m b K = u := by
          ext i; exact taylorBasisBits_sys m b K u k' i
        rw [hsys]
      · intro u₁ _ u₂ _ heq
        ext i
        have := congrFun heq (taylorSysEmb m b K i)
        dsimp only at this
        rwa [taylorBasisBits_sys, taylorBasisBits_sys] at this
      · intro z hz
        exact ⟨z ∘ taylorSysEmb m b K, Finset.mem_univ _, ((Finset.mem_filter.mp hz).2).symm⟩
      · intro u _; rfl
    rw [hsum_eq]
    have hstep_u : ∀ u : Fin m → Bool,
        inner ℂ (ket yB)
          (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
            (ket (taylorBasisBits m b K u k'))) =
        if t' < k'.val then M y u else if y = u then 1 else 0 := by
      intro u
      rw [inner_ket_eval_mapWires]
      have hout : ∀ w, (∀ q, emb q ≠ w) → yB w = taylorBasisBits m b K u k' w := by
        intro w hw
        dsimp only [yB]
        rcases taylorActive_wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, i, rfl⟩ | rfl
        · exact absurd (taylorCallEmb_sys m b K ⟨t', ht⟩ i) (hw (reg0.sys i))
        · rw [taylorBasisBits_clk, taylorBasisBits_clk]
        · rw [taylorBasisBits_block, taylorBasisBits_block]
        · rw [taylorBasisBits_pad, taylorBasisBits_pad]
      simp only [eq_true hout, ↓reduceIte]
      have hanc_u : ∀ i, (taylorBasisBits m b K u k' ∘ emb) (reg0.anc i) = false := fun i ↦ by
        simp only [Function.comp_apply, emb, reg0, taylorCallEmb_anc]
        exact taylorBasisBits_block m b K u k' ⟨t', ht⟩ i
      have hanc_y : ∀ i, (yB ∘ emb) (reg0.anc i) = false := fun i ↦ by
        simp only [Function.comp_apply, emb, reg0, taylorCallEmb_anc]
        exact taylorBasisBits_block m b K y k' ⟨t', ht⟩ i
      have hclk_u : (taylorBasisBits m b K u k' ∘ emb) reg0.clk = decide (t' < k'.val) := by
        simp only [Function.comp_apply, emb, reg0, taylorCallEmb_clk]
        exact taylorBasisBits_clk m b K u k' ⟨t', ht⟩
      by_cases hlt : t' < k'.val
      · have hct : (taylorBasisBits m b K u k' ∘ emb) reg0.clk = true := by
          rw [hclk_u]; simp [hlt]
        rw [ctrlSparseBlockEncode_block_clk_true sa reg0 _ _ hct hanc_u hanc_y]
        · have hsys_y : (yB ∘ emb) ∘ reg0.sys = y := by
            ext i; simp only [Function.comp_apply, emb, reg0, taylorCallEmb_sys]
            exact taylorBasisBits_sys m b K y k' i
          have hsys_u : (taylorBasisBits m b K u k' ∘ emb) ∘ reg0.sys = u := by
            ext i; simp only [Function.comp_apply, emb, reg0, taylorCallEmb_sys]
            exact taylorBasisBits_sys m b K u k' i
          simp only [hlt, ↓reduceIte, hsys_y, hsys_u, M, Matrix.smul_apply, smul_eq_mul]
        · intro w hns hna
          have hw0 : w = reg0.clk := by
            by_cases h0 : w.val = 0
            · exact Fin.ext h0
            · by_cases h1 : w.val < 1 + m
              · exact absurd (Fin.ext (by
                  rw [show reg0 = canonicalSparseReg m b from rfl, canonicalSparseReg_sys_val]
                  dsimp; omega))
                  (hns ⟨w.val - 1, by omega⟩)
              · exact absurd (Fin.ext (by
                  rw [show reg0 = canonicalSparseReg m b from rfl, canonicalSparseReg_anc_val]
                  dsimp; omega))
                  (hna ⟨w.val - (1 + m), by omega⟩)
          subst hw0
          dsimp only [yB]
          simp only [Function.comp_apply, emb, reg0, taylorCallEmb_clk, taylorBasisBits_clk]
      · have hcf : (taylorBasisBits m b K u k' ∘ emb) reg0.clk = false := by
          rw [hclk_u]; simp [hlt]
        rw [ctrlSparseBlockEncode_eval_clk_false sa reg0 _ hcf hanc_u, ket_inner_ket_eq]
        simp only [hlt, ↓reduceIte]
        have hiff : yB ∘ emb = taylorBasisBits m b K u k' ∘ emb ↔ y = u := by
          constructor
          · intro heq; ext i
            have := congrFun heq (reg0.sys i)
            dsimp only [yB] at this
            simpa [Function.comp_apply, emb, reg0, taylorCallEmb_sys, taylorBasisBits_sys]
              using this
          · rintro rfl; rfl
        simp only [hiff]
    have hrewrite : (∑ u : Fin m → Bool,
        inner ℂ (ket (taylorBasisBits m b K u k'))
          (OracleCircuit.eval (selectTaylorSeqAux sa K t' (by omega)) (ket xB)) *
        inner ℂ (ket yB)
          (OracleCircuit.eval (OracleCircuit.mapWires emb (ctrlSparseBlockEncode sa reg0))
            (ket (taylorBasisBits m b K u k')))) =
        ∑ u : Fin m → Bool,
          (if k' = k then (M ^ min t' k.val) u x else 0) *
            (if t' < k'.val then M y u else if y = u then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show xB = taylorBasisBits m b K x k from rfl, ih (by omega) k k' x u, hstep_u u]
    rw [hrewrite]
    by_cases hkk : k' = k
    · subst hkk
      simp only [↓reduceIte]
      by_cases hlt : t' < k'.val
      · have hmin1 : min t' k'.val = t' := Nat.min_eq_left (by omega)
        have hmin2 : min (t' + 1) k'.val = t' + 1 := Nat.min_eq_left (by omega)
        simp only [hlt, ↓reduceIte, hmin1, hmin2, pow_succ', Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
      · have hmin1 : min t' k'.val = k'.val := Nat.min_eq_right (by omega)
        have hmin2 : min (t' + 1) k'.val = k'.val := Nat.min_eq_right (by omega)
        simp only [hlt, ↓reduceIte, hmin1, hmin2, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [eq_false hkk, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-! ### Exact `(1 / 2) S_K` LCU circuit (`taylorSegmentLCUSmall`) -/

/-- Padding 1-qubit `RY` gate mapping `|0⟩ ↦ p |0⟩ + √(1 - p²) |1⟩` with
`p = clamp_{[0,1]}(s_K / 2)`, scaling `1 / s_K` to exact `1 / 2` whenever `s_K ≤ 2`. -/
noncomputable def taylorPadGate (z : ℝ) (K : ℕ) : Gate 1 :=
  let p : ℝ := max 0 (min 1 (taylorWeightSum z K / 2))
  let q : ℝ := Real.sqrt (1 - p ^ 2)
  have hab : p ^ 2 + q ^ 2 = 1 := by
    have hp0 : 0 ≤ p := le_max_left _ _
    have hp1 : p ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hsq : p ^ 2 ≤ 1 := by nlinarith
    rw [Real.sq_sqrt (by linarith)]
    ring
  gateRY p q hab

theorem taylorPadGate_apply_false_false {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ Real.log 2) (K : ℕ) :
    (taylorPadGate z K : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = ((taylorWeightSum z K / 2 : ℝ) : ℂ) := by
  unfold taylorPadGate
  rw [gateRY_apply]
  have hle : taylorWeightSum z K / 2 ≤ 1 := by linarith [taylorWeightSum_le_two hz0 hz1 K]
  have hnn : 0 ≤ taylorWeightSum z K / 2 := by linarith [taylorWeightSum_pos hz0 K]
  simp [min_eq_right hle, max_eq_right hnn]

/-- Small LCU circuit on `m + taylorActiveAncillas m b K` qubits implementing the exact
`(1 / 2) S_K` block-encoding on the all-zero ancilla subspace. -/
noncomputable def taylorSegmentLCUSmall {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) (m + taylorActiveAncillas m b K) :=
  let prep := preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
    (taylorClkEmb m b K) (taylorWeights z K)
  prep ++
  selectTaylorSeq sa K ++
  OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep ++
  elem1 (taylorPadGate z K) (taylorPadWire m b K)

theorem queryCount_taylorSegmentLCUSmall {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.queryCount (taylorSegmentLCUSmall sa K z) = 4 * K := by
  simp [taylorSegmentLCUSmall, selectTaylorSeq, queryCount_selectTaylorSeqAux]

theorem gateCount_taylorSegmentLCUSmall_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.gateCount (taylorSegmentLCUSmall sa K z) ≤
      K * (9 * m + 24 * b + 73) + 1 := by
  simp only [taylorSegmentLCUSmall, OracleCircuit.gateCount_append, OracleCircuit.gateCount_inv,
    gateCount_preparePrefixUnary, gateCount_elem1, selectTaylorSeq]
  have hsel := gateCount_selectTaylorSeqAux_le sa K K le_rfl
  nlinarith

/-- **Exact `(1 / 2) S_K` block-encoding theorem**: for `Δt ≥ 0` with `z = α Δt ≤ ln 2`,
`⟨y, 0^A | taylorSegmentLCUSmall | x, 0^A⟩ = (2 : ℂ)⁻¹ * S_K(Δt, H̃) y x`. -/
theorem taylorSegmentLCUSmall_block {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hz1 : blockAlpha m s b scale * Δt ≤ Real.log 2) (x y : Fin m → Bool) :
    let α := blockAlpha m s b scale
    let z := α * Δt
    inner ℂ (ket ((splitBitsEquiv m (taylorActiveAncillas m b K)).symm (y, zeroBits _)))
      (OracleCircuit.eval (taylorSegmentLCUSmall sa K z)
        (ket ((splitBitsEquiv m (taylorActiveAncillas m b K)).symm (x, zeroBits _)))) =
      (2 : ℂ)⁻¹ * taylorTruncMatrix Δt sa.approxMatrix K y x := by
  intro α z
  have hα_pos : 0 < α := blockAlpha_pos m s b sa.scale_pos
  have hz0 : 0 ≤ z := mul_nonneg hα_pos.le hΔt
  set x₀ := (splitBitsEquiv m (taylorActiveAncillas m b K)).symm (x, zeroBits _)
  set y₀ := (splitBitsEquiv m (taylorActiveAncillas m b K)).symm (y, zeroBits _)
  set prep := preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
    (taylorClkEmb m b K) (taylorWeights z K)
  set sel := selectTaylorSeq sa K
  set padGate := elem1 (oracles := OracleCircuit.sparseOracles sa)
    (taylorPadGate z K) (taylorPadWire m b K)
  have hy_pad : y₀ (taylorPadWire m b K) = false := by
    have hge : ¬ (taylorPadWire m b K).val < m := by rw [taylorPadWire_val]; omega
    dsimp only [y₀]
    rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]
  have hpad_move : ∀ φ : Qubits (m + taylorActiveAncillas m b K),
      (∀ w : Fin (m + taylorActiveAncillas m b K) → Bool,
        w (taylorPadWire m b K) = true → φ.ofLp w = 0) →
      inner ℂ (ket y₀) (OracleCircuit.eval padGate φ) =
        ((taylorWeightSum z K / 2 : ℝ) : ℂ) * inner ℂ (ket y₀) φ := by
    intro φ hφ0
    rw [← sum_smul_ket φ, map_sum, inner_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, inner_smul_right, inner_smul_right]
    cases hwf : w (taylorPadWire m b K)
    · dsimp only [padGate]
      rw [elem1_eval_ket, hwf]
      have hupd_f : Function.update w (taylorPadWire m b K) false = w :=
        Function.update_eq_self_iff.mpr hwf.symm
      have hne_t : y₀ ≠ Function.update w (taylorPadWire m b K) true := fun h ↦ by
        have := congrFun h (taylorPadWire m b K)
        rw [hy_pad, Function.update_self] at this
        exact Bool.noConfusion this
      rw [hupd_f, inner_add_right, inner_smul_right, inner_smul_right,
        ket_inner_ket_eq, ket_inner_ket_eq, taylorPadGate_apply_false_false hz0 hz1 K]
      simp only [eq_false hne_t, ↓reduceIte, mul_zero, add_zero]
      ring
    · rw [hφ0 w hwf, zero_mul, zero_mul, mul_zero]
  have hpad_zero : ∀ w : Fin (m + taylorActiveAncillas m b K) → Bool,
      w (taylorPadWire m b K) = true →
      (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
        (OracleCircuit.eval sel (OracleCircuit.eval prep (ket x₀)))).ofLp w = 0 := by
    intro w hwt
    rw [← inner_ket_eq_ofLp]
    have hmove : inner ℂ (ket w)
        (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
          (OracleCircuit.eval sel (OracleCircuit.eval prep (ket x₀)))) =
        inner ℂ (OracleCircuit.eval prep (ket w))
          (OracleCircuit.eval sel (OracleCircuit.eval prep (ket x₀))) := by
      rw [← (OracleCircuit.eval prep).inner_map_map]
      have hcancel : ∀ ψ, OracleCircuit.eval prep
          (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
            ψ) = ψ := fun ψ ↦ by
        rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
          OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
      rw [hcancel]
    rw [hmove]
    have hx_clk : ∀ j : Fin K, x₀ (taylorClkEmb m b K j) = false := fun j ↦ by
      have hge : ¬ (taylorClkEmb m b K j).val < m := by rw [taylorClkEmb_val]; omega
      dsimp only [x₀]
      rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]
    rw [preparePrefixUnaryCircuit_eval_ket (taylorClkEmb m b K) (taylorWeights z K)
      (taylorWeights_nonneg hz0 K) (taylorWeights_sum hz0 K) x₀ hx_clk,
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, inner_smul_right]
    suffices h0 : inner ℂ (OracleCircuit.eval prep (ket w))
        (OracleCircuit.eval sel (ket (prefixOnesState (taylorClkEmb m b K) x₀ k.val))) = 0 by
      rw [h0, mul_zero]
    rw [← sum_smul_ket (OracleCircuit.eval prep (ket w)), sum_inner]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [inner_smul_left]
    by_cases hup : u (taylorPadWire m b K) = true
    · have hxp : prefixOnesState (taylorClkEmb m b K) x₀ k.val (taylorPadWire m b K) = false :=
        taylorBasisBits_pad m b K x k
      have hne : u (taylorPadWire m b K) ≠
          prefixOnesState (taylorClkEmb m b K) x₀ k.val (taylorPadWire m b K) := by
        rw [hup, hxp]; decide
      have hsel0 := selectTaylorSeqAux_preserves_future sa K K le_rfl
        (prefixOnesState (taylorClkEmb m b K) x₀ k.val) u (taylorPadWire m b K) (fun j _ q heq ↦ by
          have hval := congrArg Fin.val heq
          rw [taylorCallEmb_val, taylorPadWire_val] at hval
          have hlt : (j.val + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
            Nat.mul_le_mul_right (sparseAncillaCount m b) j.isLt
          have hmul : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
              K * sparseAncillaCount m b := by
            linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
          by_cases h0 : q.val = 0
          · simp only [eq_true h0, ↓reduceIte] at hval; omega
          · by_cases h1 : q.val < 1 + m
            · simp only [eq_false h0, eq_true h1, ↓reduceIte] at hval; omega
            · simp only [eq_false h0, eq_false h1, ↓reduceIte] at hval
              have hqlt : q.val - (1 + m) < sparseAncillaCount m b := by omega
              omega) hne
      rw [show sel = selectTaylorSeqAux sa K K le_rfl from rfl, hsel0, mul_zero]
    · have hprep_map : prep = OracleCircuit.mapWires (taylorClkEmb m b K)
          (preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
            (Function.Embedding.refl (Fin K)) (taylorWeights z K)) := by
        rw [preparePrefixUnaryCircuit_mapWires]; rfl
      have hprep0 : (OracleCircuit.eval prep (ket w)).ofLp u = 0 := by
        rw [eval_ket_ofLp_eq_inner, hprep_map, inner_ket_eval_mapWires]
        have hnot : ¬ ∀ v, (∀ j, taylorClkEmb m b K j ≠ v) → u v = w v := fun hall ↦ by
          have heq := hall (taylorPadWire m b K) (fun j h ↦ by
            have := congrArg Fin.val h
            rw [taylorClkEmb_val, taylorPadWire_val] at this; omega)
          exact hup (heq.trans hwt)
        simp only [eq_false hnot, ↓reduceIte]
      rw [hprep0, map_zero, zero_mul]
  unfold taylorSegmentLCUSmall
  simp only [OracleCircuit.eval_append]
  rw [hpad_move _ hpad_zero]
  have hprep_move : inner ℂ (ket y₀)
      (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
        (OracleCircuit.eval sel (OracleCircuit.eval prep (ket x₀)))) =
      inner ℂ (OracleCircuit.eval prep (ket y₀))
        (OracleCircuit.eval sel (OracleCircuit.eval prep (ket x₀))) := by
    rw [← (OracleCircuit.eval prep).inner_map_map]
    have hcancel : ∀ ψ, OracleCircuit.eval prep
        (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
          ψ) = ψ := fun ψ ↦ by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    rw [hcancel]
  rw [hprep_move]
  have hx_clk : ∀ j : Fin K, x₀ (taylorClkEmb m b K j) = false := fun j ↦ by
    have hge : ¬ (taylorClkEmb m b K j).val < m := by rw [taylorClkEmb_val]; omega
    dsimp only [x₀]
    rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]
  have hy_clk : ∀ j : Fin K, y₀ (taylorClkEmb m b K j) = false := fun j ↦ by
    have hge : ¬ (taylorClkEmb m b K j).val < m := by rw [taylorClkEmb_val]; omega
    dsimp only [y₀]
    rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hge, zeroBits_apply]
  rw [preparePrefixUnaryCircuit_eval_ket (taylorClkEmb m b K) (taylorWeights z K)
      (taylorWeights_nonneg hz0 K) (taylorWeights_sum hz0 K) x₀ hx_clk,
    preparePrefixUnaryCircuit_eval_ket (taylorClkEmb m b K) (taylorWeights z K)
      (taylorWeights_nonneg hz0 K) (taylorWeights_sum hz0 K) y₀ hy_clk,
    map_sum, sum_inner]
  simp only [inner_smul_left, Complex.conj_ofReal]
  simp only [inner_sum, map_smul, inner_smul_right]
  have hsel_eq : ∀ k' k : Fin (K + 1),
      inner ℂ (ket (prefixOnesState (taylorClkEmb m b K) y₀ k'.val))
        (OracleCircuit.eval sel (ket (prefixOnesState (taylorClkEmb m b K) x₀ k.val))) =
      if k' = k then
        ((((-Complex.I / (α : ℂ)) • sa.approxMatrix) ^ k.val) y x)
      else 0 := fun k' k ↦ by
    have h := selectTaylorSeqAux_inner sa K K le_rfl k k' x y
    have hmin : min K k.val = k.val := Nat.min_eq_right (Nat.le_of_lt_succ k.isLt)
    simpa [sel, selectTaylorSeq, taylorBasisBits, x₀, y₀, α, hmin] using h
  simp_rw [hsel_eq]
  have hdiag : (∑ k' : Fin (K + 1),
      ((Real.sqrt (taylorWeights z K k') : ℝ) : ℂ) *
        ∑ k : Fin (K + 1),
          ((Real.sqrt (taylorWeights z K k) : ℝ) : ℂ) *
            if k' = k then ((((-Complex.I / (α : ℂ)) • sa.approxMatrix) ^ k.val) y x) else 0) =
      ∑ k : Fin (K + 1),
        ((taylorWeights z K k : ℝ) : ℂ) *
          ((((-Complex.I / (α : ℂ)) • sa.approxMatrix) ^ k.val) y x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (taylorWeights_nonneg hz0 K k)]
    · intro k' _ hk'
      have hne : k ≠ k' := Ne.symm hk'
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hdiag, Finset.mul_sum]
  simp only [taylorTruncMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hscale_pow : ((((-Complex.I / (α : ℂ)) • sa.approxMatrix) ^ k.val) y x) =
      (-Complex.I / (α : ℂ)) ^ k.val * (sa.approxMatrix ^ k.val) y x := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  have hrhs_pow : ((((-Complex.I * (Δt : ℂ)) • sa.approxMatrix) ^ k.val) y x) =
      (-Complex.I * (Δt : ℂ)) ^ k.val * (sa.approxMatrix ^ k.val) y x := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  rw [hscale_pow, hrhs_pow]
  unfold taylorWeights
  have hsK : ((taylorWeightSum z K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (taylorWeightSum_pos hz0 K).ne'
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hfac : ((k.val.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hz_eq : (z : ℂ) ^ k.val * (-Complex.I / (α : ℂ)) ^ k.val =
      (-Complex.I * (Δt : ℂ)) ^ k.val := by
    rw [← mul_pow]
    congr 1
    dsimp only [z]
    push_cast
    field_simp [hαc]
  push_cast
  calc
    ((taylorWeightSum z K : ℂ) / 2) *
        (((z : ℂ) ^ k.val / (k.val.factorial : ℂ)) / (taylorWeightSum z K : ℂ) *
          ((-Complex.I / (α : ℂ)) ^ k.val * (sa.approxMatrix ^ k.val) y x))
        = (2 : ℂ)⁻¹ * ((k.val.factorial : ℂ)⁻¹ *
            (((z : ℂ) ^ k.val * (-Complex.I / (α : ℂ)) ^ k.val) *
              (sa.approxMatrix ^ k.val) y x)) := by
          field_simp [hsK, hfac]
    _ = (2 : ℂ)⁻¹ * ((k.val.factorial : ℂ)⁻¹ *
          ((-Complex.I * (Δt : ℂ)) ^ k.val * (sa.approxMatrix ^ k.val) y x)) := by
          rw [hz_eq]


theorem queryCount_selectTaylorSeq {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    OracleCircuit.queryCount (selectTaylorSeq sa K) = 4 * K :=
  queryCount_selectTaylorSeqAux sa K K le_rfl

theorem gateCount_selectTaylorSeq_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ) :
    OracleCircuit.gateCount (selectTaylorSeq sa K) ≤ K * (9 * m + 24 * b + 71) :=
  gateCount_selectTaylorSeqAux_le sa K K le_rfl

theorem selectTaylorSeq_inner_zero {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) (K : ℕ)
    (x : Fin m → Bool) :
    inner ℂ (ket (taylorBasisBits m b K x 0))
      (OracleCircuit.eval (selectTaylorSeq sa K) (ket (taylorBasisBits m b K x 0))) = 1 := by
  have h := selectTaylorSeqAux_inner sa K K le_rfl 0 0 x x
  simpa [selectTaylorSeq] using h

theorem taylorSegmentLCUSmall_eval {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) (φ : Qubits (m + taylorActiveAncillas m b K)) :
    let prep := preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
      (taylorClkEmb m b K) (taylorWeights z K)
    OracleCircuit.eval (taylorSegmentLCUSmall sa K z) φ =
      OracleCircuit.eval (elem1 (oracles := OracleCircuit.sparseOracles sa)
        (taylorPadGate z K) (taylorPadWire m b K))
        (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep)
          (OracleCircuit.eval (selectTaylorSeq sa K)
            (OracleCircuit.eval prep φ))) := by
  simp [taylorSegmentLCUSmall, OracleCircuit.eval_append]

end Papers.arxiv_2212_13969
