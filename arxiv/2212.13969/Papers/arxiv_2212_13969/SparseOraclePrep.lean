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

public import Papers.arxiv_2212_13969.QuantumCircuits
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Oracle Register Layout, State Preparation, and Bit-Lookup Primitives

This module provides the wire-layout, state-preparation, sparse-oracle step, and binary bit-lookup
primitives used by `SparseBlockEncoding` to build a `4`-query controlled block-encoding of any
`s`-sparse Hermitian matrix given via `SparseAccess` (Definition 1, `main.tex:125-128`).

## Main definitions

* `Papers.arxiv_2212_13969.setWires`, `Papers.arxiv_2212_13969.oneHotState`: bitstring
  register overwrite and one-hot state helpers.
* `Papers.arxiv_2212_13969.prefixToOneHotCircuit`: `(b + 1)`-gate circuit converting a
  prefix-ones unary state `|0⟩|1^k 0^{b-k}⟩` into the one-hot state `|e_k⟩`.
* `Papers.arxiv_2212_13969.SparseReg`: disjoint wire layout `(clk, sys, anc)` for one controlled
  block-encoding call.
* `Papers.arxiv_2212_13969.blockAlpha`: exact block-encoding normalization factor
  `2^{min(m, ⌈log₂ s⌉)} · 2 · (∑_{q=0}^b 2^{-q}) · scale`.
* `Papers.arxiv_2212_13969.sparsePrepCircuit`, `Papers.arxiv_2212_13969.oracleFStep`,
  `Papers.arxiv_2212_13969.oracleFInvStep`, `Papers.arxiv_2212_13969.oracleMStep`,
  `Papers.arxiv_2212_13969.bitLookupLoop`: preparation, oracle, and bit-lookup subcircuits.

## Main results

* `Papers.arxiv_2212_13969.blockAlpha_le`: for `1 ≤ s`, `blockAlpha m s b scale ≤ 8 * s * scale`.
* `Papers.arxiv_2212_13969.sparsePrepCircuit_eval_ket`: exact expansion of `sparsePrepCircuit`
  on zeroed ancillas.
* `Papers.arxiv_2212_13969.oracleFStep_eval_ket`,
  `Papers.arxiv_2212_13969.oracleMStep_eval_ket`: exact basis action of the placed sparse
  oracles `O_F` and `O_M`.
* `Papers.arxiv_2212_13969.bitLookupLoop_eval_oneHot`,
  `Papers.arxiv_2212_13969.bitLookupLoop_twice_eval_ket`: exact one-hot lookup and involution.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Bitstring update helpers and placed permutation oracle semantics -/

/-- Overwrite the bits of `x` on the wires `emb` with `v : Fin k → Bool`. -/
noncomputable def setWires {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n)
    (v : Fin k → Bool) : Fin n → Bool :=
  fun w ↦ if h : ∃ i : Fin k, emb i = w then v h.choose else x w

theorem setWires_apply_emb {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n)
    (v : Fin k → Bool) (i : Fin k) :
    setWires x emb v (emb i) = v i := by
  have hex : ∃ j : Fin k, emb j = emb i := ⟨i, rfl⟩
  have hch : hex.choose = i := emb.injective hex.choose_spec
  simp only [setWires, hex, ↓reduceDIte, hch]

theorem setWires_apply_of_not_mem {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n)
    (v : Fin k → Bool) {w : Fin n} (hw : ∀ i : Fin k, emb i ≠ w) :
    setWires x emb v w = x w := by
  have hnex : ¬ ∃ i : Fin k, emb i = w := by rintro ⟨i, hi⟩; exact hw i hi
  simp [setWires, hnex]

theorem setWires_comp_self {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n)
    (v : Fin k → Bool) :
    setWires x emb v ∘ emb = v := by
  ext i
  exact setWires_apply_emb x emb v i

theorem setWires_idem {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n)
    (v₁ v₂ : Fin k → Bool) :
    setWires (setWires x emb v₁) emb v₂ = setWires x emb v₂ := by
  ext w
  by_cases h : ∃ i : Fin k, emb i = w
  · simp [setWires, h]
  · simp [setWires, h]

theorem setWires_self {n k : ℕ} (x : Fin n → Bool) (emb : Fin k ↪ Fin n) :
    setWires x emb (x ∘ emb) = x := by
  ext w
  by_cases h : ∃ i : Fin k, emb i = w
  · simp only [setWires, h, ↓reduceDIte, Function.comp_apply, h.choose_spec]
  · simp [setWires, h]

/-- Inverse of a permutation gate `Gate.ofPerm p` is `Gate.ofPerm p.symm`. -/
theorem gate_ofPerm_inv {k : ℕ} (p : Equiv.Perm (Fin k → Bool)) :
    (Gate.ofPerm p)⁻¹ = Gate.ofPerm p.symm := by
  apply inv_eq_of_mul_eq_one_right
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Gate.ofPerm_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    Equiv.apply_symm_apply]

/-- Exact action of any placed permutation gate `Gate.ofPerm p` on a basis state `|x⟩`. -/
theorem placedGate_ofPerm_eval_ket {n k : ℕ} (p : Equiv.Perm (Fin k → Bool))
    (emb : Fin k ↪ Fin n) (x : Fin n → Bool) :
    PlacedGate.eval ⟨k, Gate.ofPerm p, emb⟩ (ket x) = ket (setWires x emb (p (x ∘ emb))) := by
  ext y
  simp only [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.ofPerm_apply, ket_apply]
  have hiff : ((∀ j, (¬ ∃ i : Fin k, emb i = j) → y j = x j) ∧
      (y ∘ emb = p (x ∘ emb))) ↔ y = setWires x emb (p (x ∘ emb)) := by
    constructor
    · rintro ⟨hoff, hon⟩
      ext w
      by_cases h : ∃ i : Fin k, emb i = w
      · have hw := h.choose_spec
        rw [← hw, setWires_apply_emb, ← Function.comp_apply (f := y) (g := emb), hon]
      · rw [setWires_apply_of_not_mem x emb _ (fun i hi ↦ h ⟨i, hi⟩)]
        exact hoff w h
    · rintro rfl
      refine ⟨fun w hw ↦ setWires_apply_of_not_mem x emb _ (fun i hi ↦ hw ⟨i, hi⟩),
        setWires_comp_self x emb _⟩
  by_cases h1 : ∀ j, (¬ ∃ i : Fin k, emb i = j) → y j = x j
  · by_cases h2 : y ∘ emb = p (x ∘ emb)
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte]
    · simp only [eq_true h1, eq_false h2, eq_false (fun heq ↦ h2 (hiff.mpr heq).2), ↓reduceIte]
  · simp only [eq_false h1, eq_false (fun heq ↦ h1 (hiff.mpr heq).1), ↓reduceIte]

/-! ### Prefix-ones unary to one-hot conversion circuit (`b + 1` gates) -/

/-- One-hot bitstring on `wires : Fin (b + 1) ↪ Fin n` with a single `true` at index `q`. -/
noncomputable def oneHotState {n b : ℕ} (wires : Fin (b + 1) ↪ Fin n) (x : Fin n → Bool)
    (q : Fin (b + 1)) : Fin n → Bool :=
  setWires x wires fun i ↦ decide (i = q)

theorem oneHotState_eq {n b : ℕ} (wires : Fin (b + 1) ↪ Fin n) (x : Fin n → Bool)
    (q : Fin (b + 1)) :
    oneHotState wires x q = setWires x wires fun i ↦ decide (i = q) := by rfl

/-- Apply `CNOT(wires (i + 1), wires i)` for `i = 0, 1, ..., s - 1`. -/
noncomputable def cnotShiftDownAux {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) : (s : ℕ) → s ≤ b → OracleCircuit oracles n
  | 0, _ => []
  | s' + 1, hs =>
    cnotShiftDownAux wires s' (by omega) ++
    elem2 Gate.cnot (wires ⟨s' + 1, by omega⟩) (wires ⟨s', by omega⟩)
      (fun h ↦ by
        have := congrArg Fin.val (wires.injective h)
        simp at this)

/-- Convert `|0⟩ |1^k 0^{b-k}⟩` on `wires[0..b]` into the one-hot state `|e_k⟩` using `1` X gate
and `b` CNOT gates (`b + 1` elementary gates, `0` queries). -/
noncomputable def prefixToOneHotCircuit {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) : OracleCircuit oracles n :=
  elem1 Gate.not (wires 0) ++ cnotShiftDownAux wires b le_rfl

theorem queryCount_cnotShiftDownAux {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) :
    ∀ (s : ℕ) (hs : s ≤ b),
      OracleCircuit.queryCount (cnotShiftDownAux (oracles := oracles) wires s hs) = 0
  | 0, _ => by simp [cnotShiftDownAux]
  | s' + 1, hs => by
    simp [cnotShiftDownAux, queryCount_cnotShiftDownAux wires s' (by omega)]

theorem gateCount_cnotShiftDownAux {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) :
    ∀ (s : ℕ) (hs : s ≤ b),
      OracleCircuit.gateCount (cnotShiftDownAux (oracles := oracles) wires s hs) = s
  | 0, _ => by simp [cnotShiftDownAux]
  | s' + 1, hs => by
    simp [cnotShiftDownAux, gateCount_cnotShiftDownAux wires s' (by omega)]

@[simp]
theorem queryCount_prefixToOneHot {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) :
    OracleCircuit.queryCount (prefixToOneHotCircuit (oracles := oracles) wires) = 0 := by
  simp [prefixToOneHotCircuit, queryCount_cnotShiftDownAux]

@[simp]
theorem gateCount_prefixToOneHot {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) :
    OracleCircuit.gateCount (prefixToOneHotCircuit (oracles := oracles) wires) = b + 1 := by
  simp only [prefixToOneHotCircuit, OracleCircuit.gateCount_append, gateCount_elem1,
    gateCount_cnotShiftDownAux]
  omega

/-- Exact semantics of `prefixToOneHotCircuit`: maps `|0⟩_0 |1^k 0^{b-k}⟩_{1..b}` to `|e_k⟩`. -/
theorem prefixToOneHotCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n b : ℕ}
    (wires : Fin (b + 1) ↪ Fin n) (x : Fin n → Bool) (k : Fin (b + 1)) :
    let tailEmb : Fin b ↪ Fin n :=
      ⟨fun i ↦ wires i.succ, fun _ _ h ↦ Fin.succ_injective _ (wires.injective h)⟩
    x (wires 0) = false →
    OracleCircuit.eval (prefixToOneHotCircuit (oracles := oracles) wires)
        (ket (prefixOnesState tailEmb x k.val)) =
      ket (oneHotState wires x k) := by
  intro tailEmb hx0
  have hstep1 : OracleCircuit.eval (elem1 (oracles := oracles) Gate.not (wires 0))
      (ket (prefixOnesState tailEmb x k.val)) =
      ket (setWires x wires fun i ↦ decide (i.val ≤ k.val)) := by
    rw [elem1_not_eval_ket]
    have hbit0 : prefixOnesState tailEmb x k.val (wires 0) = false := by
      rw [prefixOnesState_apply_of_not_mem tailEmb x k.val (fun i hi ↦ by
        have := congrArg Fin.val (wires.injective hi); simp at this), hx0]
    rw [hbit0]
    congr 1
    ext w
    by_cases hw0 : w = wires 0
    · subst hw0
      rw [Function.update_self, setWires_apply_emb]
      simp
    · rw [Function.update_of_ne hw0]
      by_cases hex : ∃ i : Fin (b + 1), wires i = w
      · obtain ⟨i, rfl⟩ := hex
        have hi0 : i ≠ 0 := fun h ↦ hw0 (by rw [h])
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        have htail_j : tailEmb j = wires j.succ := rfl
        rw [setWires_apply_emb, ← htail_j, prefixOnesState_apply_emb]
        have hiff : (j.val < k.val) ↔ (j.succ.val ≤ k.val) := by
          simp only [Fin.val_succ]; omega
        simp only [hiff]
      · rw [setWires_apply_of_not_mem x wires _ (fun i hi ↦ hex ⟨i, hi⟩),
          prefixOnesState_apply_of_not_mem tailEmb x k.val (fun j hj ↦ hex ⟨j.succ, hj⟩)]
  have hshift : ∀ (s : ℕ) (hs : s ≤ b),
      OracleCircuit.eval (cnotShiftDownAux (oracles := oracles) wires s hs)
        (ket (setWires x wires fun i ↦ decide (i.val ≤ k.val))) =
      ket (setWires x wires fun i ↦
        if i.val < s then decide (i = k) else decide (i.val ≤ k.val)) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp [cnotShiftDownAux]
    | succ s' ih =>
      intro hs
      simp only [cnotShiftDownAux, OracleCircuit.eval_append]
      rw [ih (by omega), elem2_cnot_eval_ket]
      congr 1
      ext w
      by_cases hw : w = wires ⟨s', by omega⟩
      · subst hw
        rw [Function.update_self, setWires_apply_emb, setWires_apply_emb, setWires_apply_emb]
        have hlt : s' < s' + 1 := by omega
        have hnlt : ¬ (s' < s') := by omega
        have hnlt1 : ¬ (s' + 1 < s') := by omega
        simp only [hlt, hnlt, hnlt1, ↓reduceIte]
        by_cases h1 : s' = k.val
        · have hfin : (⟨s', by omega⟩ : Fin (b + 1)) = k := Fin.ext h1
          have hle1 : s' ≤ k.val := by omega
          have hnle2 : ¬ (s' + 1 ≤ k.val) := by omega
          simp [hfin, hle1, hnle2]
        · have hfin : (⟨s', by omega⟩ : Fin (b + 1)) ≠ k := fun h ↦ h1 (congrArg Fin.val h)
          by_cases hle : s' ≤ k.val
          · have hle2 : s' + 1 ≤ k.val := by omega
            simp [hfin, hle, hle2]
          · have hnle2 : ¬ (s' + 1 ≤ k.val) := by omega
            simp [hfin, hle, hnle2]
      · rw [Function.update_of_ne hw]
        by_cases hex : ∃ i : Fin (b + 1), wires i = w
        · obtain ⟨i, rfl⟩ := hex
          have hne : i.val ≠ s' := fun h ↦ hw (by congr 1; exact Fin.ext h)
          rw [setWires_apply_emb, setWires_apply_emb]
          have hiff : (i.val < s') ↔ (i.val < s' + 1) := by omega
          simp [hiff]
        · rw [setWires_apply_of_not_mem x wires _ (fun i hi ↦ hex ⟨i, hi⟩),
            setWires_apply_of_not_mem x wires _ (fun i hi ↦ hex ⟨i, hi⟩)]
  unfold prefixToOneHotCircuit
  rw [OracleCircuit.eval_append, hstep1, hshift b le_rfl]
  congr 1
  unfold oneHotState
  congr 1
  ext i
  by_cases hlt : i.val < b
  · simp [hlt]
  · have hib : i.val = b := by omega
    have hiff : (i.val ≤ k.val) ↔ (i = k) := by
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; exact le_rfl
    simp [hlt, hiff]

/-! ### Wire layout and normalization factor `blockAlpha` for sparse block-encoding -/

/-- Exact number of clean ancilla qubits required for one controlled sparse block-encoding call
on `m` system qubits and `b`-bit entry precision:
`col` (`m`), `val` (`2*(b+2)`), `pow` (`b+1`), `cbit`, `flag`, `tmpRe`, `tmpIm`, `tmpCtrl`. -/
abbrev sparseAncillaCount (m b : ℕ) : ℕ := m + 3 * b + 10

theorem sparseAncillaCount_pos (m b : ℕ) : 0 < sparseAncillaCount m b := by
  dsimp [sparseAncillaCount]; omega

theorem sparseAncillaCount_le_linear (m b : ℕ) :
    sparseAncillaCount m b ≤ m + 3 * b + 10 := by
  dsimp [sparseAncillaCount]; omega

/-- Number of Hadamard index qubits `r = min m ⌈log₂ s⌉` covering all `s` nonzero column slots. -/
def sparsityBits (m s : ℕ) : ℕ := min m (Nat.clog 2 s)

theorem sparsityBits_le_left (m s : ℕ) : sparsityBits m s ≤ m := min_le_left _ _

theorem two_pow_sparsityBits_le {m s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ sparsityBits m s ≤ 2 * (s : ℝ) := by
  have h1 : 2 ^ sparsityBits m s ≤ 2 ^ Nat.clog 2 s :=
    Nat.pow_le_pow_right (by omega) (min_le_right _ _)
  have h2 : 2 ^ Nat.clog 2 s ≤ 2 * s := by
    by_cases hlt : s ≤ 1
    · have hs1 : s = 1 := by omega
      subst hs1
      simp
    · have hclog_pos : 0 < Nat.clog 2 s := Nat.clog_pos (by omega) (by omega)
      have hpred : 2 ^ (Nat.clog 2 s - 1) < s := by
        simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (x := s) (by omega)
      have heq : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
        conv_lhs => rw [show Nat.clog 2 s = (Nat.clog 2 s - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      omega
  exact_mod_cast le_trans h1 h2

theorem bitstring_high_bits_false_of_lt_s {m s : ℕ} {l : Fin m → Bool}
    (hl : bitstringToNat l < s) (i : Fin m) (hi : sparsityBits m s ≤ i.val) :
    l i = false := by
  by_contra htrue
  have hlt_m : sparsityBits m s < m := lt_of_le_of_lt hi i.isLt
  have hmin : sparsityBits m s = Nat.clog 2 s := by
    unfold sparsityBits at hlt_m ⊢
    omega
  have hs_le : s ≤ 2 ^ sparsityBits m s := by
    rw [hmin]
    exact Nat.le_pow_clog (by omega) s
  have hterm : 2 ^ i.val ≤ bitstringToNat l := by
    rw [bitstringToNat_apply]
    have hli : l i = true := by cases h : l i <;> simp_all
    have hmem := Finset.single_le_sum (f := fun j : Fin m ↦ if l j then 2 ^ j.val else 0)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa [hli] using hmem
  have hpow : 2 ^ sparsityBits m s ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) hi
  omega

/-- Geometric weight sum `W_b = ∑_{q=0}^b 2^{-q} = 2 - 2^{-b} ∈ [1, 2)`. -/
noncomputable def dyadicWeightSum (b : ℕ) : ℝ :=
  ∑ q : Fin (b + 1), (2 : ℝ) ^ (-(q.val : ℤ))

theorem one_le_dyadicWeightSum (b : ℕ) : 1 ≤ dyadicWeightSum b := by
  unfold dyadicWeightSum
  have h0 : (1 : ℝ) = (2 : ℝ) ^ (-((0 : Fin (b + 1)).val : ℤ)) := by simp
  rw [h0]
  exact Finset.single_le_sum (f := fun q : Fin (b + 1) ↦ (2 : ℝ) ^ (-(q.val : ℤ)))
    (fun q _ ↦ by positivity) (Finset.mem_univ (0 : Fin (b + 1)))

theorem dyadicWeightSum_pos (b : ℕ) : 0 < dyadicWeightSum b :=
  lt_of_lt_of_le zero_lt_one (one_le_dyadicWeightSum b)

theorem dyadicWeightSum_le_two (b : ℕ) : dyadicWeightSum b ≤ 2 := by
  unfold dyadicWeightSum
  have hgeom : ∀ k : ℕ, (∑ q : Fin (k + 1), (2 : ℝ) ^ (-(q.val : ℤ))) =
      2 - (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k' ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpow : (2 : ℝ) ^ (-((k' + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(k' : ℤ)) := by
        rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      linarith
  rw [hgeom b]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  linarith

/-- Normalization factor `α = 2^{sparsityBits m s} · 2 · dyadicWeightSum b · scale` of the
controlled sparse block-encoding. -/
noncomputable def blockAlpha (m s b : ℕ) (scale : ℝ) : ℝ :=
  (2 : ℝ) ^ sparsityBits m s * 2 * dyadicWeightSum b * scale

theorem blockAlpha_eq (m s b : ℕ) (scale : ℝ) :
    blockAlpha m s b scale = (2 : ℝ) ^ sparsityBits m s * 2 * dyadicWeightSum b * scale := by rfl

theorem blockAlpha_pos (m s b : ℕ) {scale : ℝ} (hscale : 0 < scale) :
    0 < blockAlpha m s b scale := by
  unfold blockAlpha
  have hW := dyadicWeightSum_pos b
  positivity

theorem two_mul_scale_le_blockAlpha (m s b : ℕ) {scale : ℝ} (hscale : 0 < scale) :
    2 * scale ≤ blockAlpha m s b scale := by
  unfold blockAlpha
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ sparsityBits m s := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ dyadicWeightSum b := one_le_dyadicWeightSum b
  have h3 : 2 ≤ (2 : ℝ) ^ sparsityBits m s * 2 * dyadicWeightSum b := by nlinarith
  nlinarith

theorem blockAlpha_le (m : ℕ) {s : ℕ} (hs : 1 ≤ s) (b : ℕ) {scale : ℝ} (hscale : 0 < scale) :
    blockAlpha m s b scale ≤ 8 * (s : ℝ) * scale := by
  unfold blockAlpha
  have h1 := two_pow_sparsityBits_le (m := m) hs
  have h2 := dyadicWeightSum_le_two b
  have hnn : 0 ≤ (2 : ℝ) ^ sparsityBits m s := by positivity
  have h3 : (2 : ℝ) ^ sparsityBits m s * 2 * dyadicWeightSum b ≤ 8 * (s : ℝ) := by nlinarith
  nlinarith

/-- Disjoint wire register layout for one controlled sparse block-encoding call inside `N`
qubits. -/
@[ext]
structure SparseReg (m b N : ℕ) where
  /-- Control qubit (`clk = false` gives identity; `clk = true` gives `(-i / α) H̃`). -/
  clk : Fin N
  /-- System register (`m` qubits). -/
  sys : Fin m ↪ Fin N
  /-- Clean ancilla block (`m + 3 * b + 10` qubits, initialized to `|0⟩`). -/
  anc : Fin (sparseAncillaCount m b) ↪ Fin N
  /-- `clk` is disjoint from `sys`. -/
  clk_ne_sys : ∀ i, clk ≠ sys i
  /-- `clk` is disjoint from `anc`. -/
  clk_ne_anc : ∀ i, clk ≠ anc i
  /-- `sys` is disjoint from `anc`. -/
  sys_ne_anc : ∀ i j, sys i ≠ anc j

namespace SparseReg

variable {m b N : ℕ} (reg : SparseReg m b N)

/-- Column index ancilla register (`m` qubits). -/
@[expose] def col : Fin m ↪ Fin N :=
  ⟨fun i ↦ reg.anc ⟨i.val, by dsimp [sparseAncillaCount]; omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val (reg.anc.injective h); simpa using this)⟩

/-- Entry value ancilla register (`2 * (b + 2)` qubits). -/
@[expose] def val : Fin (2 * (b + 2)) ↪ Fin N :=
  ⟨fun i ↦ reg.anc ⟨m + i.val, by dsimp [sparseAncillaCount]; omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val (reg.anc.injective h); simp at this; omega)⟩

/-- One-hot binary-digit power ancilla register (`b + 1` qubits). -/
@[expose] def pow : Fin (b + 1) ↪ Fin N :=
  ⟨fun i ↦ reg.anc ⟨m + 2 * (b + 2) + i.val, by dsimp [sparseAncillaCount]; omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val (reg.anc.injective h); simp at this; omega)⟩

/-- Real/imaginary selection qubit. -/
@[expose] def cbit : Fin N := reg.anc ⟨m + 3 * b + 5, by dsimp [sparseAncillaCount]; omega⟩

/-- Failure flag qubit (`|0⟩` = success, `|1⟩` = zero bit / reject). -/
@[expose] def flag : Fin N := reg.anc ⟨m + 3 * b + 6, by dsimp [sparseAncillaCount]; omega⟩

/-- Temporary ancilla for real magnitude bit lookup. -/
@[expose] def tmpRe : Fin N := reg.anc ⟨m + 3 * b + 7, by dsimp [sparseAncillaCount]; omega⟩

/-- Temporary ancilla for imaginary magnitude bit lookup. -/
@[expose] def tmpIm : Fin N := reg.anc ⟨m + 3 * b + 8, by dsimp [sparseAncillaCount]; omega⟩

/-- Temporary ancilla for `(clk ∧ cbit)` control conjunction. -/
@[expose] def tmpCtrl : Fin N := reg.anc ⟨m + 3 * b + 9, by dsimp [sparseAncillaCount]; omega⟩

/-- Combined `(sys, col)` embedding of length `2 * m` for oracle `O_F`. -/
def sysColEmb : Fin (2 * m) ↪ Fin N :=
  ⟨fun i ↦ if h : i.val < m then reg.sys ⟨i.val, h⟩ else reg.col ⟨i.val - m, by omega⟩, by
    intro i j hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (reg.sys.injective hij)
      exact Fin.ext (by simpa using this)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (reg.sys_ne_anc _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (reg.sys_ne_anc _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (reg.col.injective hij)
      simp at this
      exact Fin.ext (by omega)⟩

/-- Combined `(sys, col, val)` embedding of length `2 * m + 2 * (b + 2)` for oracle `O_M`. -/
def sysColValEmb : Fin (2 * m + 2 * (b + 2)) ↪ Fin N :=
  ⟨fun i ↦ if h : i.val < 2 * m then reg.sysColEmb ⟨i.val, h⟩
      else reg.val ⟨i.val - 2 * m, by omega⟩, by
    intro i j hij
    by_cases hi : i.val < 2 * m <;> by_cases hj : j.val < 2 * m
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (reg.sysColEmb.injective hij)
      exact Fin.ext (by simpa using this)
    · simp only [hi, hj, ↓reduceDIte] at hij
      unfold sysColEmb at hij
      change (if h : i.val < m then reg.sys ⟨i.val, h⟩ else reg.col ⟨i.val - m, by omega⟩) =
        reg.val ⟨j.val - 2 * m, by omega⟩ at hij
      split_ifs at hij with hlt
      · exact absurd hij (reg.sys_ne_anc _ _)
      · have := congrArg Fin.val (reg.anc.injective hij)
        simp at this
        omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      unfold sysColEmb at hij
      change reg.val ⟨i.val - 2 * m, by omega⟩ =
        (if h : j.val < m then reg.sys ⟨j.val, h⟩ else reg.col ⟨j.val - m, by omega⟩) at hij
      split_ifs at hij with hlt
      · exact absurd hij.symm (reg.sys_ne_anc _ _)
      · have := congrArg Fin.val (reg.anc.injective hij)
        simp at this
        omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (reg.val.injective hij)
      simp at this
      exact Fin.ext (by omega)⟩

theorem sysColEmb_apply (i : Fin (2 * m)) :
    reg.sysColEmb i =
      if h : i.val < m then reg.sys ⟨i.val, h⟩ else reg.col ⟨i.val - m, by omega⟩ := by rfl

theorem sysColValEmb_apply (i : Fin (2 * m + 2 * (b + 2))) :
    reg.sysColValEmb i =
      if h : i.val < 2 * m then reg.sysColEmb ⟨i.val, h⟩
      else reg.val ⟨i.val - 2 * m, by omega⟩ := by rfl

/-- Helper: distinct `anc` indices map to distinct wires. -/
theorem anc_ne_of_val_ne {i j : Fin (sparseAncillaCount m b)} (h : i.val ≠ j.val) :
    reg.anc i ≠ reg.anc j :=
  fun heq ↦ h (congrArg Fin.val (reg.anc.injective heq))

/-- Tail `b` wires `pow[1..b]` used by `preparePrefixUnaryCircuit`. -/
@[expose] def pow_tail_emb : Fin b ↪ Fin N :=
  ⟨fun i ↦ reg.pow i.succ, fun _ _ h ↦ Fin.succ_injective _ (reg.pow.injective h)⟩

theorem clk_ne_col (i : Fin m) : reg.clk ≠ reg.col i := reg.clk_ne_anc _
theorem clk_ne_val (i : Fin (2 * (b + 2))) : reg.clk ≠ reg.val i := reg.clk_ne_anc _
theorem clk_ne_pow (q : Fin (b + 1)) : reg.clk ≠ reg.pow q := reg.clk_ne_anc _
theorem clk_ne_cbit : reg.clk ≠ reg.cbit := reg.clk_ne_anc _
theorem clk_ne_flag : reg.clk ≠ reg.flag := reg.clk_ne_anc _
theorem clk_ne_tmpRe : reg.clk ≠ reg.tmpRe := reg.clk_ne_anc _
theorem clk_ne_tmpIm : reg.clk ≠ reg.tmpIm := reg.clk_ne_anc _
theorem clk_ne_tmpCtrl : reg.clk ≠ reg.tmpCtrl := reg.clk_ne_anc _
theorem sys_ne_col (i j : Fin m) : reg.sys i ≠ reg.col j := reg.sys_ne_anc _ _
theorem sys_ne_val (i : Fin m) (j : Fin (2 * (b + 2))) : reg.sys i ≠ reg.val j :=
  reg.sys_ne_anc _ _
theorem sys_ne_pow (i : Fin m) (q : Fin (b + 1)) : reg.sys i ≠ reg.pow q := reg.sys_ne_anc _ _
theorem sys_ne_cbit (i : Fin m) : reg.sys i ≠ reg.cbit := reg.sys_ne_anc _ _
theorem sys_ne_flag (i : Fin m) : reg.sys i ≠ reg.flag := reg.sys_ne_anc _ _
theorem col_ne_val (i : Fin m) (j : Fin (2 * (b + 2))) : reg.col i ≠ reg.val j :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_pow (i : Fin m) (q : Fin (b + 1)) : reg.col i ≠ reg.pow q :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_cbit (i : Fin m) : reg.col i ≠ reg.cbit := reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_flag (i : Fin m) : reg.col i ≠ reg.flag := reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_tmpRe (i : Fin m) : reg.col i ≠ reg.tmpRe := reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_tmpIm (i : Fin m) : reg.col i ≠ reg.tmpIm := reg.anc_ne_of_val_ne (by simp; omega)
theorem col_ne_tmpCtrl (i : Fin m) : reg.col i ≠ reg.tmpCtrl :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem val_ne_cbit (i : Fin (2 * (b + 2))) : reg.val i ≠ reg.cbit :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem val_ne_flag (i : Fin (2 * (b + 2))) : reg.val i ≠ reg.flag :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem val_ne_tmpRe (i : Fin (2 * (b + 2))) : reg.val i ≠ reg.tmpRe :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem val_ne_tmpIm (i : Fin (2 * (b + 2))) : reg.val i ≠ reg.tmpIm :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem val_ne_tmpCtrl (i : Fin (2 * (b + 2))) : reg.val i ≠ reg.tmpCtrl :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem pow_ne_cbit (q : Fin (b + 1)) : reg.pow q ≠ reg.cbit :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem pow_ne_flag (q : Fin (b + 1)) : reg.pow q ≠ reg.flag :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem pow_ne_tmpRe (q : Fin (b + 1)) : reg.pow q ≠ reg.tmpRe :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem pow_ne_tmpIm (q : Fin (b + 1)) : reg.pow q ≠ reg.tmpIm :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem pow_ne_tmpCtrl (q : Fin (b + 1)) : reg.pow q ≠ reg.tmpCtrl :=
  reg.anc_ne_of_val_ne (by simp; omega)
theorem cbit_ne_flag : reg.cbit ≠ reg.flag := reg.anc_ne_of_val_ne (by simp)
theorem cbit_ne_tmpRe : reg.cbit ≠ reg.tmpRe := reg.anc_ne_of_val_ne (by simp)
theorem cbit_ne_tmpIm : reg.cbit ≠ reg.tmpIm := reg.anc_ne_of_val_ne (by simp)
theorem cbit_ne_tmpCtrl : reg.cbit ≠ reg.tmpCtrl := reg.anc_ne_of_val_ne (by simp)
theorem flag_ne_tmpRe : reg.flag ≠ reg.tmpRe := reg.anc_ne_of_val_ne (by simp)
theorem flag_ne_tmpIm : reg.flag ≠ reg.tmpIm := reg.anc_ne_of_val_ne (by simp)
theorem flag_ne_tmpCtrl : reg.flag ≠ reg.tmpCtrl := reg.anc_ne_of_val_ne (by simp)
theorem tmpRe_ne_tmpIm : reg.tmpRe ≠ reg.tmpIm := reg.anc_ne_of_val_ne (by simp)
theorem tmpRe_ne_tmpCtrl : reg.tmpRe ≠ reg.tmpCtrl := reg.anc_ne_of_val_ne (by simp)
theorem tmpIm_ne_tmpCtrl : reg.tmpIm ≠ reg.tmpCtrl := reg.anc_ne_of_val_ne (by simp)

end SparseReg

/-! ### Component circuits: `Prep`, `O_F`, `O_M`, and bit-lookup loop -/

/-- Apply Hadamard `H` to `col[0], ..., col[r - 1]`. -/
noncomputable def hadamardPrefixAux {oracles : Set (Σ k, Gate k)} {n m : ℕ}
    (col : Fin m ↪ Fin n) : (r : ℕ) → r ≤ m → OracleCircuit oracles n
  | 0, _ => []
  | r' + 1, hr =>
    hadamardPrefixAux col r' (by omega) ++ elem1 Gate.hadamard (col ⟨r', hr⟩)

theorem queryCount_hadamardPrefixAux {oracles : Set (Σ k, Gate k)} {n m : ℕ}
    (col : Fin m ↪ Fin n) :
    ∀ (r : ℕ) (hr : r ≤ m),
      OracleCircuit.queryCount (hadamardPrefixAux (oracles := oracles) col r hr) = 0
  | 0, _ => by simp [hadamardPrefixAux]
  | r' + 1, hr => by
    simp [hadamardPrefixAux, queryCount_hadamardPrefixAux col r' (by omega)]

theorem gateCount_hadamardPrefixAux {oracles : Set (Σ k, Gate k)} {n m : ℕ}
    (col : Fin m ↪ Fin n) :
    ∀ (r : ℕ) (hr : r ≤ m),
      OracleCircuit.gateCount (hadamardPrefixAux (oracles := oracles) col r hr) = r
  | 0, _ => by simp [hadamardPrefixAux]
  | r' + 1, hr => by
    simp [hadamardPrefixAux, gateCount_hadamardPrefixAux col r' (by omega)]

/-- Exact action of `hadamardPrefixAux` on a state with `col` initialized to `|0^m⟩`. -/
theorem hadamardPrefixAux_eval_ket {oracles : Set (Σ k, Gate k)} {n m : ℕ}
    (col : Fin m ↪ Fin n) (x : Fin n → Bool) (hx : ∀ i : Fin m, x (col i) = false) :
    ∀ (r : ℕ) (hr : r ≤ m),
      OracleCircuit.eval (hadamardPrefixAux (oracles := oracles) col r hr) (ket x) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r •
          ∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦ ∀ i : Fin m, r ≤ i.val → l i = false),
            ket (setWires x col l) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [hadamardPrefixAux, OracleCircuit.eval_nil, pow_zero, one_smul]
    have hfilt : (Finset.univ.filter (fun l : Fin m → Bool ↦
        ∀ i : Fin m, 0 ≤ i.val → l i = false)) = {fun _ ↦ false} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
      exact ⟨fun h i ↦ h i (Nat.zero_le _), fun h i _ ↦ h i⟩
    rw [hfilt, Finset.sum_singleton]
    congr 1
    have hcomp : (fun _ : Fin m ↦ false) = x ∘ col := by ext i; exact (hx i).symm
    rw [hcomp, setWires_self]
  | succ r' ih =>
    intro hr
    simp only [hadamardPrefixAux, OracleCircuit.eval_append]
    rw [ih (by omega), map_smul, map_sum]
    have hstep : ∀ l : Fin m → Bool, (∀ i : Fin m, r' ≤ i.val → l i = false) →
        OracleCircuit.eval (elem1 (oracles := oracles) Gate.hadamard (col ⟨r', hr⟩))
          (ket (setWires x col l)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (setWires x col (Function.update l ⟨r', hr⟩ false)) +
           ket (setWires x col (Function.update l ⟨r', hr⟩ true))) := by
      intro l hl
      rw [elem1_eval_ket, setWires_apply_emb, hl ⟨r', hr⟩ le_rfl]
      have hH0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ false) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [Gate.hadamard_apply]
      have hH1 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ true) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [Gate.hadamard_apply]
      have hupd : ∀ b : Bool, Function.update (setWires x col l) (col ⟨r', hr⟩) b =
          setWires x col (Function.update l ⟨r', hr⟩ b) := by
        intro b; ext w
        by_cases hw : w = col ⟨r', hr⟩
        · subst hw; simp [setWires_apply_emb]
        · rw [Function.update_of_ne hw]
          by_cases hex : ∃ i : Fin m, col i = w
          · obtain ⟨i, rfl⟩ := hex
            have hne : i ≠ ⟨r', hr⟩ := fun h ↦ hw (by rw [h])
            simp [setWires_apply_emb, Function.update_of_ne hne]
          · rw [setWires_apply_of_not_mem x col _ (fun i hi ↦ hex ⟨i, hi⟩),
              setWires_apply_of_not_mem x col _ (fun i hi ↦ hex ⟨i, hi⟩)]
      rw [hH0, hH1, hupd false, hupd true, ← smul_add]
    have hsum : (∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
          ∀ i : Fin m, r' ≤ i.val → l i = false),
        OracleCircuit.eval (elem1 (oracles := oracles) Gate.hadamard (col ⟨r', hr⟩))
          (ket (setWires x col l))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
          ∀ i : Fin m, r' + 1 ≤ i.val → l i = false),
          ket (setWires x col l) := by
      have hcongr : (∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
            ∀ i : Fin m, r' ≤ i.val → l i = false),
          OracleCircuit.eval (elem1 (oracles := oracles) Gate.hadamard (col ⟨r', hr⟩))
            (ket (setWires x col l))) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
              ∀ i : Fin m, r' ≤ i.val → l i = false),
            ket (setWires x col (Function.update l ⟨r', hr⟩ false))) +
           (∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
              ∀ i : Fin m, r' ≤ i.val → l i = false),
            ket (setWires x col (Function.update l ⟨r', hr⟩ true)))) := by
        rw [smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hstep l (Finset.mem_filter.mp hl).2, smul_add]
      rw [hcongr]
      congr 1
      set S0 := Finset.univ.filter (fun l : Fin m → Bool ↦ ∀ i : Fin m, r' ≤ i.val → l i = false)
      set S1 := Finset.univ.filter
        (fun l : Fin m → Bool ↦ ∀ i : Fin m, r' + 1 ≤ i.val → l i = false)
      have hsplit := (Finset.sum_filter_add_sum_filter_not S1 (fun l ↦ l ⟨r', hr⟩ = false)
        (fun l ↦ ket (setWires x col l))).symm
      rw [hsplit]
      congr 1
      · have heq : S1.filter (fun l ↦ l ⟨r', hr⟩ = false) = S0 := by
          ext l
          simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hie : i.val = r'
            · have : i = ⟨r', hr⟩ := Fin.ext hie; rwa [this]
            · exact h1 i (by omega)
          · intro h
            exact ⟨fun i hi ↦ h i (by omega), h ⟨r', hr⟩ le_rfl⟩
        rw [heq]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlr := (Finset.mem_filter.mp hl).2 ⟨r', hr⟩ le_rfl
        rw [Function.update_eq_self_iff.mpr hlr.symm]
      · refine Finset.sum_nbij (fun l ↦ Function.update l ⟨r', hr⟩ true) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro l hl
          have h0 := (Finset.mem_filter.mp hl).2
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩, ?_⟩
          · have hne : i ≠ ⟨r', hr⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [Function.update_of_ne hne]
            exact h0 i (by omega)
          · simp
        · intro l₁ hl₁ l₂ hl₂ heq
          ext i
          by_cases hi : i = ⟨r', hr⟩
          · subst hi
            rw [(Finset.mem_filter.mp hl₁).2 _ le_rfl, (Finset.mem_filter.mp hl₂).2 _ le_rfl]
          · have h := congrFun heq i
            dsimp only at h
            rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h
        · intro l hl
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
          have ht : l ⟨r', hr⟩ = true := by
            have := (Finset.mem_filter.mp hl).2
            cases h : l ⟨r', hr⟩ <;> simp_all
          refine ⟨Function.update l ⟨r', hr⟩ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i hi ↦ ?_⟩, ?_⟩
          · by_cases hie : i = ⟨r', hr⟩
            · subst hie; simp
            · rw [Function.update_of_ne hie]
              have hne : i.val ≠ r' := fun h ↦ hie (Fin.ext h)
              exact h1 i (by omega)
          · ext i
            by_cases hie : i = ⟨r', hr⟩
            · subst hie; simp [ht]
            · simp [Function.update_of_ne hie]
    rw [hsum, smul_smul, pow_succ, mul_comm]

/-- Normalized binary-digit weights `w q = 2^{-q} / dyadicWeightSum b`. -/
noncomputable def dyadicWeights (b : ℕ) : Fin (b + 1) → ℝ :=
  fun q ↦ (2 : ℝ) ^ (-(q.val : ℤ)) / dyadicWeightSum b

theorem dyadicWeights_apply (b : ℕ) (q : Fin (b + 1)) :
    dyadicWeights b q = (2 : ℝ) ^ (-(q.val : ℤ)) / dyadicWeightSum b := by rfl

theorem dyadicWeights_nonneg (b : ℕ) (q : Fin (b + 1)) : 0 ≤ dyadicWeights b q := by
  unfold dyadicWeights
  have hW := dyadicWeightSum_pos b
  positivity

theorem dyadicWeights_sum (b : ℕ) : ∑ q : Fin (b + 1), dyadicWeights b q = 1 := by
  unfold dyadicWeights
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (dyadicWeightSum_pos b))

/-- Preparation circuit `Prep` for sparse block-encoding (`0` queries, `r + 2*b + 2` gates):
prepares uniform superposition on `col[0..r-1]`, `|+⟩` on `cbit`, and
`∑_q √(2^{-q} / W_b) |e_q⟩` on `pow`. -/
noncomputable def sparsePrepCircuit {oracles : Set (Σ k, Gate k)} {m s b N : ℕ}
    (reg : SparseReg m b N) : OracleCircuit oracles N :=
  hadamardPrefixAux reg.col (sparsityBits m s) (sparsityBits_le_left m s) ++
  elem1 Gate.hadamard reg.cbit ++
  preparePrefixUnaryCircuit reg.pow_tail_emb (dyadicWeights b) ++
  prefixToOneHotCircuit reg.pow

@[simp]
theorem queryCount_sparsePrep {oracles : Set (Σ k, Gate k)} {m s b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (sparsePrepCircuit (oracles := oracles) (s := s) reg) = 0 := by
  simp [sparsePrepCircuit, queryCount_hadamardPrefixAux]

theorem gateCount_sparsePrep_le {oracles : Set (Σ k, Gate k)} {m s b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (sparsePrepCircuit (oracles := oracles) (s := s) reg) ≤
      m + 2 * b + 2 := by
  simp only [sparsePrepCircuit, OracleCircuit.gateCount_append, gateCount_hadamardPrefixAux,
    gateCount_elem1, gateCount_preparePrefixUnary, gateCount_prefixToOneHot]
  have hr := sparsityBits_le_left m s
  omega

/-- Exact expansion of `sparsePrepCircuit` on a state with zeroed `anc`. -/
theorem sparsePrepCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {m s b N : ℕ}
    (reg : SparseReg m b N) (x : Fin N → Bool) (hanc : ∀ i, x (reg.anc i) = false) :
    OracleCircuit.eval (sparsePrepCircuit (oracles := oracles) (s := s) reg) (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (sparsityBits m s + 1) •
        ∑ l ∈ Finset.univ.filter (fun l : Fin m → Bool ↦
            ∀ i : Fin m, sparsityBits m s ≤ i.val → l i = false),
          ∑ c : Bool,
            ∑ q : Fin (b + 1),
              ((Real.sqrt (dyadicWeights b q) : ℝ) : ℂ) •
                ket (oneHotState reg.pow
                  (Function.update (setWires x reg.col l) reg.cbit c) q) := by
  unfold sparsePrepCircuit
  simp only [OracleCircuit.eval_append]
  have hcol0 : ∀ i : Fin m, x (reg.col i) = false := fun i ↦ hanc _
  rw [hadamardPrefixAux_eval_ket reg.col x hcol0 (sparsityBits m s) (sparsityBits_le_left m s)]
  rw [map_smul, map_sum, map_smul, map_sum, map_smul, map_sum]
  conv_rhs => rw [pow_succ, mul_smul, smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcbit0 : setWires x reg.col l reg.cbit = false := by
    have hne : ∀ i : Fin m, reg.col i ≠ reg.cbit := fun i ↦ reg.anc_ne_of_val_ne (by simp; omega)
    rw [setWires_apply_of_not_mem x reg.col l hne]
    exact hanc _
  rw [elem1_eval_ket, hcbit0]
  have hH0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamard_apply]
  have hH1 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ true) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamard_apply]
  rw [hH0, hH1, ← smul_add, map_smul, map_smul]
  congr 1
  rw [Fintype.sum_bool, add_comm, map_add, map_add]
  have hbranch : ∀ c : Bool,
      OracleCircuit.eval (prefixToOneHotCircuit (oracles := oracles) reg.pow)
        (OracleCircuit.eval
          (preparePrefixUnaryCircuit (oracles := oracles) reg.pow_tail_emb (dyadicWeights b))
          (ket (Function.update (setWires x reg.col l) reg.cbit c))) =
      ∑ q : Fin (b + 1),
        ((Real.sqrt (dyadicWeights b q) : ℝ) : ℂ) •
          ket (oneHotState reg.pow (Function.update (setWires x reg.col l) reg.cbit c) q) := by
    intro c
    set z := Function.update (setWires x reg.col l) reg.cbit c
    have hz_tail : ∀ i : Fin b, z (reg.pow_tail_emb i) = false := by
      intro i
      have h1 : reg.pow_tail_emb i ≠ reg.cbit := reg.anc_ne_of_val_ne (by simp; omega)
      have h2 : ∀ j : Fin m, reg.col j ≠ reg.pow_tail_emb i := fun j ↦
        reg.anc_ne_of_val_ne (by simp; omega)
      simp only [z]
      rw [Function.update_of_ne h1, setWires_apply_of_not_mem x reg.col l h2]
      exact hanc _
    have hz_pow0 : z (reg.pow 0) = false := by
      have h1 : reg.pow 0 ≠ reg.cbit := reg.anc_ne_of_val_ne (by simp; omega)
      have h2 : ∀ j : Fin m, reg.col j ≠ reg.pow 0 := fun j ↦
        reg.anc_ne_of_val_ne (by simp; omega)
      simp only [z]
      rw [Function.update_of_ne h1, setWires_apply_of_not_mem x reg.col l h2]
      exact hanc _
    rw [preparePrefixUnaryCircuit_eval_ket reg.pow_tail_emb (dyadicWeights b)
      (dyadicWeights_nonneg b) (dyadicWeights_sum b) z hz_tail, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul]
    have htail : reg.pow_tail_emb =
        ⟨fun i : Fin b ↦ reg.pow i.succ, fun _ _ h ↦ Fin.succ_injective _ (reg.pow.injective h)⟩ :=
      rfl
    rw [htail, prefixToOneHotCircuit_eval_ket reg.pow z q hz_pow0]
  rw [hbranch false, hbranch true]

/-- Single oracle query `O_F` placed on `(sys, col)`. -/
noncomputable def oracleFStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) : OracleCircuit (OracleCircuit.sparseOracles sa) N :=
  [.oracle ⟨2 * m, sa.oracleF, reg.sysColEmb⟩ (OracleCircuit.mem_sparseOracles_oracleF sa)]

/-- Single inverse oracle query `O_F⁻¹` placed on `(sys, col)`. -/
noncomputable def oracleFInvStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) : OracleCircuit (OracleCircuit.sparseOracles sa) N :=
  [.oracle ⟨2 * m, sa.oracleF⁻¹, reg.sysColEmb⟩ (OracleCircuit.mem_sparseOracles_oracleF_inv sa)]

/-- Single oracle query `O_M` placed on `(sys, col, val)`. -/
noncomputable def oracleMStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) : OracleCircuit (OracleCircuit.sparseOracles sa) N :=
  [.oracle ⟨2 * m + 2 * (b + 2), sa.oracleM, reg.sysColValEmb⟩
    (OracleCircuit.mem_sparseOracles_oracleM sa)]

@[simp]
theorem queryCount_oracleFStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (oracleFStep sa reg) = 1 := by
  simp [oracleFStep, OracleCircuit.queryCount_cons_oracle]

@[simp]
theorem queryCount_oracleFInvStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (oracleFInvStep sa reg) = 1 := by
  simp [oracleFInvStep, OracleCircuit.queryCount_cons_oracle]

@[simp]
theorem queryCount_oracleMStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (oracleMStep sa reg) = 1 := by
  simp [oracleMStep, OracleCircuit.queryCount_cons_oracle]

@[simp]
theorem gateCount_oracleFStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (oracleFStep sa reg) = 0 := by
  simp [oracleFStep, OracleCircuit.gateCount_cons_oracle]

@[simp]
theorem gateCount_oracleFInvStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (oracleFInvStep sa reg) = 0 := by
  simp [oracleFInvStep, OracleCircuit.gateCount_cons_oracle]

@[simp]
theorem gateCount_oracleMStep {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (oracleMStep sa reg) = 0 := by
  simp [oracleMStep, OracleCircuit.gateCount_cons_oracle]

theorem oracleFStep_eval_ket {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x : Fin N → Bool) :
    OracleCircuit.eval (oracleFStep sa reg) (ket x) =
      ket (setWires x reg.col (sa.colIndex (x ∘ reg.sys) (x ∘ reg.col))) := by
  have h1 : OracleCircuit.eval (oracleFStep sa reg) (ket x) =
      ket (setWires x reg.sysColEmb (sa.oracleFPerm (x ∘ reg.sysColEmb))) := by
    rw [oracleFStep, OracleCircuit.eval_singleton_oracle, sa.oracleF_eq_ofPerm]
    exact placedGate_ofPerm_eval_ket sa.oracleFPerm reg.sysColEmb x
  rw [h1]
  congr 1
  have hcomp_sys : (fun r : Fin m ↦ (x ∘ reg.sysColEmb) ⟨r.val, by omega⟩) = x ∘ reg.sys := by
    ext r
    simp only [Function.comp_apply, SparseReg.sysColEmb_apply, r.isLt, ↓reduceDIte]
  have hcomp_col : (fun r : Fin m ↦ (x ∘ reg.sysColEmb) ⟨r.val + m, by omega⟩) = x ∘ reg.col := by
    ext r
    have hnot : ¬ (r.val + m < m) := by omega
    simp only [Function.comp_apply, SparseReg.sysColEmb_apply, hnot, ↓reduceDIte,
      Nat.add_sub_cancel]
  ext w
  by_cases hcol : ∃ r : Fin m, reg.col r = w
  · obtain ⟨r, rfl⟩ := hcol
    rw [setWires_apply_emb]
    have hsc : reg.sysColEmb ⟨r.val + m, by omega⟩ = reg.col r := by
      have hnot : ¬ (r.val + m < m) := by omega
      simp only [SparseReg.sysColEmb_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel]
    rw [← hsc, setWires_apply_emb, sa.oracleFPerm_apply, hcomp_sys, hcomp_col]
    have hnot : ¬ (r.val + m < m) := by omega
    simp [hnot]
  · rw [setWires_apply_of_not_mem x reg.col _ (fun r hr ↦ hcol ⟨r, hr⟩)]
    by_cases hsys : ∃ r : Fin m, reg.sys r = w
    · obtain ⟨r, rfl⟩ := hsys
      have hsc : reg.sysColEmb ⟨r.val, by omega⟩ = reg.sys r := by
        simp only [SparseReg.sysColEmb_apply, r.isLt, ↓reduceDIte]
      rw [← hsc, setWires_apply_emb, sa.oracleFPerm_apply]
      simp [r.isLt, hsc]
    · rw [setWires_apply_of_not_mem x reg.sysColEmb _]
      intro i hi
      rw [SparseReg.sysColEmb_apply] at hi
      split_ifs at hi with hlt
      · exact hsys ⟨⟨i.val, hlt⟩, hi⟩
      · exact hcol ⟨⟨i.val - m, by omega⟩, hi⟩

theorem oracleMStep_eval_ket {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x : Fin N → Bool) :
    OracleCircuit.eval (oracleMStep sa reg) (ket x) =
      ket (setWires x reg.val ((x ∘ reg.val) + sa.entryBits (x ∘ reg.sys) (x ∘ reg.col))) := by
  have h1 : OracleCircuit.eval (oracleMStep sa reg) (ket x) =
      ket (setWires x reg.sysColValEmb (sa.oracleMPerm (x ∘ reg.sysColValEmb))) := by
    rw [oracleMStep, OracleCircuit.eval_singleton_oracle, sa.oracleM_eq_ofPerm]
    exact placedGate_ofPerm_eval_ket sa.oracleMPerm reg.sysColValEmb x
  rw [h1]
  congr 1
  have hcomp_sys : (fun r : Fin m ↦ (x ∘ reg.sysColValEmb) ⟨r.val, by omega⟩) = x ∘ reg.sys := by
    ext r
    have hlt1 : r.val < 2 * m := by omega
    simp only [Function.comp_apply, SparseReg.sysColValEmb_apply, SparseReg.sysColEmb_apply,
      hlt1, r.isLt, ↓reduceDIte]
  have hcomp_col : (fun r : Fin m ↦ (x ∘ reg.sysColValEmb) ⟨r.val + m, by omega⟩) =
      x ∘ reg.col := by
    ext r
    have hlt1 : r.val + m < 2 * m := by omega
    have hnot : ¬ (r.val + m < m) := by omega
    simp only [Function.comp_apply, SparseReg.sysColValEmb_apply, SparseReg.sysColEmb_apply,
      hlt1, hnot, ↓reduceDIte, Nat.add_sub_cancel]
  ext w
  by_cases hval : ∃ r : Fin (2 * (b + 2)), reg.val r = w
  · obtain ⟨r, rfl⟩ := hval
    rw [setWires_apply_emb]
    have hscv : reg.sysColValEmb ⟨r.val + 2 * m, by omega⟩ = reg.val r := by
      have hnot : ¬ (r.val + 2 * m < 2 * m) := by omega
      simp only [SparseReg.sysColValEmb_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel]
    rw [← hscv, setWires_apply_emb, sa.oracleMPerm_apply, hcomp_sys, hcomp_col]
    have hnot : ¬ (r.val + 2 * m < 2 * m) := by omega
    simp [hnot, hscv, Pi.add_apply]
  · rw [setWires_apply_of_not_mem x reg.val _ (fun r hr ↦ hval ⟨r, hr⟩)]
    by_cases hsc : ∃ r : Fin (2 * m), reg.sysColEmb r = w
    · obtain ⟨r, rfl⟩ := hsc
      have hscv : reg.sysColValEmb ⟨r.val, by omega⟩ = reg.sysColEmb r := by
        simp only [SparseReg.sysColValEmb_apply, r.isLt, ↓reduceDIte]
      rw [← hscv, setWires_apply_emb, sa.oracleMPerm_apply]
      simp [r.isLt, hscv]
    · rw [setWires_apply_of_not_mem x reg.sysColValEmb _]
      intro i hi
      rw [SparseReg.sysColValEmb_apply] at hi
      split_ifs at hi with hlt
      · exact hsc ⟨⟨i.val, hlt⟩, hi⟩
      · exact hval ⟨⟨i.val - 2 * m, by omega⟩, hi⟩

/-- `O_M` followed by `O_M` cancels identically on any basis state `|x⟩`. -/
theorem oracleMStep_cancel {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x : Fin N → Bool) :
    OracleCircuit.eval (oracleMStep sa reg) (OracleCircuit.eval (oracleMStep sa reg) (ket x)) =
      ket x := by
  rw [oracleMStep_eval_ket, oracleMStep_eval_ket]
  set v := (x ∘ reg.val) + sa.entryBits (x ∘ reg.sys) (x ∘ reg.col)
  have hsys : setWires x reg.val v ∘ reg.sys = x ∘ reg.sys := by
    ext i; exact setWires_apply_of_not_mem _ _ _ (fun j ↦ (reg.sys_ne_anc i _).symm)
  have hcol : setWires x reg.val v ∘ reg.col = x ∘ reg.col := by
    ext i; exact setWires_apply_of_not_mem _ _ _ (fun j ↦ reg.anc_ne_of_val_ne (by simp; omega))
  rw [hsys, hcol, setWires_comp_self, setWires_idem]
  have hxor : v + sa.entryBits (x ∘ reg.sys) (x ∘ reg.col) = x ∘ reg.val := by
    ext i; simp only [v, Pi.add_apply]; cases (x ∘ reg.val) i <;> cases sa.entryBits _ _ i <;> rfl
  rw [hxor, setWires_self]

/-- `O_F⁻¹` cancels `O_F` on any state `ψ`. -/
theorem oracleFInv_cancel {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (ψ : Qubits N) :
    OracleCircuit.eval (oracleFInvStep sa reg) (OracleCircuit.eval (oracleFStep sa reg) ψ) = ψ := by
  have hmat : OracleCircuit.matrix (oracleFStep sa reg ++ oracleFInvStep sa reg) = 1 := by
    rw [OracleCircuit.matrix_append, oracleFStep, oracleFInvStep,
      OracleCircuit.matrix_singleton_oracle, OracleCircuit.matrix_singleton_oracle]
    simp only [PlacedGate.matrix, map_inv]
    exact inv_mul_cancel _
  rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix, hmat,
    unitaryEquiv_one]

/-- `O_F` cancels `O_F⁻¹` on any state `ψ`. -/
theorem oracleF_oracleFInv_cancel {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (ψ : Qubits N) :
    OracleCircuit.eval (oracleFStep sa reg) (OracleCircuit.eval (oracleFInvStep sa reg) ψ) = ψ := by
  have hmat : OracleCircuit.matrix (oracleFInvStep sa reg ++ oracleFStep sa reg) = 1 := by
    rw [OracleCircuit.matrix_append, oracleFStep, oracleFInvStep,
      OracleCircuit.matrix_singleton_oracle, OracleCircuit.matrix_singleton_oracle]
    simp only [PlacedGate.matrix, map_inv]
    exact mul_inv_cancel _
  rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix, hmat,
    unitaryEquiv_one]

/-- `OracleCircuit.inv C` cancels `C` on any state `ψ`. -/
theorem oracleCircuit_inv_cancel {oracles : Set (Σ k, Gate k)} {N : ℕ}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Gate k) ∈ oracles)
    (C : OracleCircuit oracles N) (ψ : Qubits N) :
    OracleCircuit.eval (OracleCircuit.inv hInv C) (OracleCircuit.eval C ψ) = ψ := by
  rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
    OracleCircuit.matrix_append, OracleCircuit.matrix_inv, inv_mul_cancel, unitaryEquiv_one]

theorem SparseReg.pow_ne_val {m b N : ℕ} (reg : SparseReg m b N)
    (q : Fin (b + 1)) (i : Fin (2 * (b + 2))) : reg.pow q ≠ reg.val i :=
  reg.anc_ne_of_val_ne (by simp; omega)

/-- XOR lookup loop: flips `dst` by `pow[q] ∧ val[offset + q]` for `q = 0, ..., s - 1`. -/
noncomputable def bitLookupLoop {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst) :
    (s : ℕ) → s ≤ b + 1 → OracleCircuit oracles N
  | 0, _ => []
  | s' + 1, hs =>
    bitLookupLoop reg offset hoff dst hdst_pow hdst_val s' (by omega) ++
    toffoliCircuit (reg.pow ⟨s', hs⟩) (reg.val ⟨offset + s', by omega⟩) dst
      (reg.pow_ne_val ⟨s', hs⟩ ⟨offset + s', by omega⟩)
      (hdst_pow ⟨s', hs⟩)
      (hdst_val ⟨offset + s', by omega⟩)

theorem queryCount_bitLookupLoop {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst) :
    ∀ (s : ℕ) (hs : s ≤ b + 1),
      OracleCircuit.queryCount
        (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val s hs) = 0
  | 0, _ => by simp [bitLookupLoop]
  | s' + 1, hs => by
    simp [bitLookupLoop,
      queryCount_bitLookupLoop reg offset hoff dst hdst_pow hdst_val s' (by omega)]

theorem gateCount_bitLookupLoop {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst) :
    ∀ (s : ℕ) (hs : s ≤ b + 1),
      OracleCircuit.gateCount
        (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val s hs) = 5 * s
  | 0, _ => by simp [bitLookupLoop]
  | s' + 1, hs => by
    simp only [bitLookupLoop, OracleCircuit.gateCount_append, gateCount_toffoliCircuit,
      gateCount_bitLookupLoop reg offset hoff dst hdst_pow hdst_val s' (by omega)]
    omega

theorem bitLookupLoop_eval_ket {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst)
    (x : Fin N → Bool) :
    ∀ (s : ℕ) (hs : s ≤ b + 1),
      OracleCircuit.eval
        (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val s hs) (ket x) =
      ket (Function.update x dst
        (x dst ^^ (Finset.univ.filter (fun q : Fin (b + 1) ↦
          q.val < s ∧ x (reg.pow q) = true ∧ x (reg.val ⟨offset + q.val, by omega⟩) = true)).card
            % 2 == 1)) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [bitLookupLoop]
  | succ s' ih =>
    intro hs
    simp only [bitLookupLoop, OracleCircuit.eval_append]
    rw [ih (by omega), toffoliCircuit_eval_ket]
    have hpow_ne : reg.pow ⟨s', hs⟩ ≠ dst := hdst_pow ⟨s', hs⟩
    have hval_ne : reg.val ⟨offset + s', by omega⟩ ≠ dst := hdst_val ⟨offset + s', by omega⟩
    rw [Function.update_self, Function.update_of_ne hpow_ne, Function.update_of_ne hval_ne,
      Function.update_idem]
    congr 1; congr 1
    set F1 := Finset.univ.filter (fun q : Fin (b + 1) ↦
      q.val < s' ∧ x (reg.pow q) = true ∧ x (reg.val ⟨offset + q.val, by omega⟩) = true)
    set F2 := Finset.univ.filter (fun q : Fin (b + 1) ↦
      q.val < s' + 1 ∧ x (reg.pow q) = true ∧ x (reg.val ⟨offset + q.val, by omega⟩) = true)
    have hcard : F2.card = F1.card +
        if x (reg.pow ⟨s', hs⟩) && x (reg.val ⟨offset + s', by omega⟩) then 1 else 0 := by
      by_cases hb : x (reg.pow ⟨s', hs⟩) = true ∧ x (reg.val ⟨offset + s', by omega⟩) = true
      · have hmem : (⟨s', hs⟩ : Fin (b + 1)) ∉ F1 := by simp [F1]
        have heq : F2 = insert ⟨s', hs⟩ F1 := by
          ext q
          simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hp, hv⟩
            by_cases hq : q = ⟨s', hs⟩
            · exact Or.inl hq
            · have hne : q.val ≠ s' := fun h ↦ hq (Fin.ext h)
              exact Or.inr ⟨by omega, hp, hv⟩
          · rintro (rfl | ⟨hlt, hp, hv⟩)
            · exact ⟨by dsimp; omega, hb.1, hb.2⟩
            · exact ⟨by omega, hp, hv⟩
        rw [heq, Finset.card_insert_of_notMem hmem, hb.1, hb.2]
        simp [add_comm]
      · have hbf : (x (reg.pow ⟨s', hs⟩) && x (reg.val ⟨offset + s', by omega⟩)) = false := by
          cases h1 : x (reg.pow ⟨s', hs⟩) <;> cases h2 : x (reg.val ⟨offset + s', by omega⟩) <;>
            simp_all
        have heq : F2 = F1 := by
          ext q
          simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp, hv⟩
            refine ⟨?_, hp, hv⟩
            by_contra hge
            have hq : q = ⟨s', hs⟩ := Fin.ext (by dsimp; omega)
            subst hq
            exact hb ⟨hp, hv⟩
          · rintro ⟨hlt, hp, hv⟩; exact ⟨by omega, hp, hv⟩
        rw [heq, hbf]
        simp
    rw [hcard]
    cases x (reg.pow ⟨s', hs⟩) && x (reg.val ⟨offset + s', by omega⟩) <;>
      cases hx : x dst <;>
      rcases Nat.mod_two_eq_zero_or_one F1.card with hpar | hpar <;>
      simp [hpar, Nat.add_mod]

/-- When `pow` holds the one-hot state `|e_{q₀}⟩`, `bitLookupLoop` flips `dst` by
`val[offset + q₀]`. -/
theorem bitLookupLoop_eval_oneHot {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst)
    (x : Fin N → Bool) (q₀ : Fin (b + 1))
    (hpow : ∀ q : Fin (b + 1), x (reg.pow q) = decide (q = q₀)) :
    OracleCircuit.eval
        (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val (b + 1) le_rfl)
        (ket x) =
      ket (Function.update x dst (x dst ^^ x (reg.val ⟨offset + q₀.val, by omega⟩))) := by
  rw [bitLookupLoop_eval_ket]
  congr 1; congr 1
  set F := Finset.univ.filter (fun q : Fin (b + 1) ↦
    q.val < b + 1 ∧ x (reg.pow q) = true ∧ x (reg.val ⟨offset + q.val, by omega⟩) = true)
  cases hv : x (reg.val ⟨offset + q₀.val, by omega⟩)
  · have hF : F = ∅ := by
      ext q
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hp
      have hq : q = q₀ := by simpa [hpow q] using hp
      subst hq
      simp [hv]
    simp [hF]
  · have hF : F = {q₀} := by
      ext q
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hp, _⟩; simpa [hpow q] using hp
      · rintro rfl; exact ⟨q.isLt, by simp [hpow q], hv⟩
    simp [hF]

/-- Running `bitLookupLoop` twice cancels identically on every basis state `|x⟩`. -/
theorem bitLookupLoop_twice_eval_ket {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (offset : ℕ) (hoff : offset + (b + 1) ≤ 2 * (b + 2))
    (dst : Fin N) (hdst_pow : ∀ q, reg.pow q ≠ dst) (hdst_val : ∀ i, reg.val i ≠ dst)
    (x : Fin N → Bool) :
    OracleCircuit.eval
        (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val (b + 1) le_rfl)
        (OracleCircuit.eval
          (bitLookupLoop (oracles := oracles) reg offset hoff dst hdst_pow hdst_val (b + 1) le_rfl)
          (ket x)) = ket x := by
  rw [bitLookupLoop_eval_ket, bitLookupLoop_eval_ket]
  set bit : Bool := (Finset.univ.filter (fun q : Fin (b + 1) ↦
    q.val < b + 1 ∧ x (reg.pow q) = true ∧ x (reg.val ⟨offset + q.val, by omega⟩) = true)).card
      % 2 == 1
  have hfilt : (Finset.univ.filter (fun q : Fin (b + 1) ↦
      q.val < b + 1 ∧
      Function.update x dst (x dst ^^ bit) (reg.pow q) = true ∧
      Function.update x dst (x dst ^^ bit) (reg.val ⟨offset + q.val, by omega⟩) = true)) =
    (Finset.univ.filter (fun q : Fin (b + 1) ↦
      q.val < b + 1 ∧
      x (reg.pow q) = true ∧
      x (reg.val ⟨offset + q.val, by omega⟩) = true)) := by
    ext q
    simp [Function.update_of_ne (hdst_pow q), Function.update_of_ne (hdst_val _)]
  rw [hfilt, Function.update_self, Function.update_idem]
  have hcancel : ((x dst ^^ bit) ^^ bit) = x dst := by
    cases x dst <;> cases bit <;> rfl
  change ket (Function.update x dst ((x dst ^^ bit) ^^ bit)) = ket x
  rw [hcancel, Function.update_eq_self]

end Papers.arxiv_2212_13969
