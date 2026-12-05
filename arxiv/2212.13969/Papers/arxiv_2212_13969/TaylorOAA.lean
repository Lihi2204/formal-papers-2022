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

public import Papers.arxiv_2212_13969.AmplitudeAmplification
public import Papers.arxiv_2212_13969.TaylorLCU
import Papers.arxiv_2212_13969.WarpedPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlled 1-Step Oblivious Amplitude Amplification Taylor Segment

This module lifts the exact `(1 / 2) S_K` Taylor-LCU block encoding from `TaylorLCU` to a
1-qubit-controlled 1-step Oblivious Amplitude Amplification (OAA) segment circuit
`ctrlTaylorSegmentOAA` on `m + taylorSegmentAncillas m b K + 1` qubits.

## Main definitions

* `Papers.arxiv_2212_13969.ctrlTaylorSegmentLCU`: controlled Taylor LCU circuit `W_ctrl` acting
  as identity on `ctrl = false` and `taylorSegmentLCUSmall ⊗ I` on `ctrl = true`.
* `Papers.arxiv_2212_13969.taylorReflCircuit`: reflection `R = 2 Π_{active = 0} - I`.
* `Papers.arxiv_2212_13969.ctrlTaylorSegmentOAA`: 1-qubit-controlled 1-step OAA segment using
  `12 * K` sparse oracle queries and `≤ K * (51 * m + 144 * b + 483) + 16` elementary gates.

## Main results

* `Papers.arxiv_2212_13969.ctrlTaylorSegmentOAA_eval_ctrl_false`: exact identity on
  `ctrl = false` with zeroed ancillas.
* `Papers.arxiv_2212_13969.ctrlTaylorSegmentOAA_error_ctrl_true`: `√(8 δ) ‖ψ‖` approximation
  error on `ctrl = true` with zeroed ancillas.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-- Wire embedding of the `m + A` active LCU wires into the `(m + 2A + 2)`-qubit controlled OAA
segment register `(sys[m], active[A], refl[A], tgt[1], ctrl[1])`. -/
def taylorActiveIntoCtrlEmb (m b K : ℕ) :
    Fin (m + taylorActiveAncillas m b K) ↪
      Fin (m + taylorSegmentAncillas m b K + 1) :=
  prefixAssocEmb m (taylorActiveAncillas m b K) (taylorActiveAncillas m b K + 2)

/-- Reflection control wires `active[0..A-1]` inside `m + taylorSegmentAncillas m b K + 1`. -/
def taylorReflCtrlWire (m b K : ℕ) :
    Fin (K + K * sparseAncillaCount m b + 1) →
      Fin (m + taylorSegmentAncillas m b K + 1) :=
  fun i ↦ ⟨m + i.val, by
    have hi : i.val < taylorActiveAncillas m b K := i.isLt
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

/-- Reflection scratch ancillas `refl[0..A-1]` inside `m + taylorSegmentAncillas m b K + 1`. -/
def taylorReflAncWire (m b K : ℕ) :
    Fin (K + K * sparseAncillaCount m b + 1) →
      Fin (m + taylorSegmentAncillas m b K + 1) :=
  fun i ↦ ⟨m + taylorActiveAncillas m b K + i.val, by
    have hi : i.val < taylorActiveAncillas m b K := i.isLt
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

/-- Reflection phase target wire `tgt` inside `m + taylorSegmentAncillas m b K + 1`. -/
def taylorReflTgtWire (m b K : ℕ) : Fin (m + taylorSegmentAncillas m b K + 1) :=
  ⟨m + taylorActiveAncillas m b K + taylorActiveAncillas m b K, by
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

/-- External control qubit wire `ctrl` (last wire) inside `m + taylorSegmentAncillas m b K + 1`. -/
def taylorCtrlWire (m b K : ℕ) : Fin (m + taylorSegmentAncillas m b K + 1) :=
  ⟨m + taylorSegmentAncillas m b K, by omega⟩

theorem taylorActiveIntoCtrlEmb_val (m b K : ℕ) (w : Fin (m + taylorActiveAncillas m b K)) :
    (taylorActiveIntoCtrlEmb m b K w).val = w.val := by
  exact prefixAssocEmb_val m (taylorActiveAncillas m b K) (taylorActiveAncillas m b K + 2) w

theorem taylorReflCtrlWire_val (m b K : ℕ) (i : Fin (K + K * sparseAncillaCount m b + 1)) :
    (taylorReflCtrlWire m b K i).val = m + i.val := by rfl

theorem taylorReflAncWire_val (m b K : ℕ) (i : Fin (K + K * sparseAncillaCount m b + 1)) :
    (taylorReflAncWire m b K i).val = m + taylorActiveAncillas m b K + i.val := by rfl

theorem taylorReflTgtWire_val (m b K : ℕ) :
    (taylorReflTgtWire m b K).val =
      m + taylorActiveAncillas m b K + taylorActiveAncillas m b K := by rfl

theorem taylorCtrlWire_val (m b K : ℕ) :
    (taylorCtrlWire m b K).val = m + taylorSegmentAncillas m b K := by rfl

private theorem taylorCtrl_ne_clk (m b K : ℕ) :
    ∀ i, taylorCtrlWire m b K ≠
      ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K)) i := by
  intro i h
  have hval := congrArg Fin.val h
  change (taylorCtrlWire m b K).val =
    (taylorActiveIntoCtrlEmb m b K (taylorClkEmb m b K i)).val at hval
  rw [taylorCtrlWire_val, taylorActiveIntoCtrlEmb_val, taylorClkEmb_val,
    taylorSegmentAncillas_eq_two_mul_add_one] at hval
  have hgt := taylorActiveAncillas_gt_add_mul m b K
  omega

private theorem taylorCtrl_ne_pad (m b K : ℕ) :
    taylorCtrlWire m b K ≠ taylorActiveIntoCtrlEmb m b K (taylorPadWire m b K) := by
  intro h
  have hval := congrArg Fin.val h
  rw [taylorCtrlWire_val, taylorActiveIntoCtrlEmb_val, taylorPadWire_val,
    taylorSegmentAncillas_eq_two_mul_add_one] at hval
  have hgt := taylorActiveAncillas_gt_add_mul m b K
  omega

/-- Controlled LCU unitary `W_ctrl` on `m + 2A + 2` qubits: identity on `|ψ, 0^{2A+1}, false⟩` and
identically `taylorSegmentLCUSmall ⊗ I` on `|ψ, _, 0^{A+1}, true⟩`. -/
noncomputable def ctrlTaylorSegmentLCU {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) (m + taylorSegmentAncillas m b K + 1) :=
  let emb := taylorActiveIntoCtrlEmb m b K
  let clkE := (taylorClkEmb m b K).trans emb
  let prep := ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
    (taylorCtrlWire m b K) clkE (taylorCtrl_ne_clk m b K) (taylorWeights z K)
  prep ++
  OracleCircuit.mapWires emb (selectTaylorSeq sa K) ++
  OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep ++
  elem2 (Gate.controlled (taylorPadGate z K))
    (taylorCtrlWire m b K) (emb (taylorPadWire m b K)) (taylorCtrl_ne_pad m b K)

private def taylorReflCtrlInner (m b K : ℕ) :
    Fin (K + K * sparseAncillaCount m b + 1) → Fin (m + taylorSegmentAncillas m b K) :=
  fun i ↦ ⟨m + i.val, by
    have hi : i.val < taylorActiveAncillas m b K := i.isLt
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

private def taylorReflAncInner (m b K : ℕ) :
    Fin (K + K * sparseAncillaCount m b + 1) → Fin (m + taylorSegmentAncillas m b K) :=
  fun i ↦ ⟨m + taylorActiveAncillas m b K + i.val, by
    have hi : i.val < taylorActiveAncillas m b K := i.isLt
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

private def taylorReflTgtInner (m b K : ℕ) : Fin (m + taylorSegmentAncillas m b K) :=
  ⟨m + taylorActiveAncillas m b K + taylorActiveAncillas m b K, by
    rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩

private theorem taylorReflInner_disj (m b K : ℕ) :
    ∀ i j, taylorReflCtrlInner m b K i ≠ taylorReflAncInner m b K j := by
  intro i j h
  have hi : i.val < taylorActiveAncillas m b K := i.isLt
  have hval := congrArg Fin.val h
  dsimp [taylorReflCtrlInner, taylorReflAncInner] at hval
  omega

private theorem taylorReflInner_anc_inj (m b K : ℕ) :
    Function.Injective (taylorReflAncInner m b K) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  dsimp [taylorReflAncInner] at hval
  omega

private theorem taylorReflInner_tgt_anc (m b K : ℕ) :
    ∀ j, taylorReflTgtInner m b K ≠ taylorReflAncInner m b K j := by
  intro j h
  have hj : j.val < taylorActiveAncillas m b K := j.isLt
  have hval := congrArg Fin.val h
  dsimp [taylorReflTgtInner, taylorReflAncInner] at hval
  omega

/-- Reflection `R = 2 Π_{active=0} - I = -(I - 2 Π_{active=0})` on `m + 2A + 2` qubits (`0` queries,
`≤ 12 * A + 6` elementary gates), lifted along `Fin.castAddEmb 1` so it never touches `ctrl`. -/
noncomputable def taylorReflCircuit {oracles : Set (Σ k, Gate k)} (m b K : ℕ) :
    OracleCircuit oracles (m + taylorSegmentAncillas m b K + 1) :=
  OracleCircuit.mapWires (Fin.castAddEmb 1)
    (reflectPatternCircuit
      (taylorReflCtrlInner m b K)
      (taylorReflAncInner m b K)
      (taylorReflTgtInner m b K)
      (fun _ ↦ false)
      (taylorReflInner_disj m b K)
      (taylorReflInner_anc_inj m b K)
      (taylorReflInner_tgt_anc m b K) ++
    elem1 (gateGlobalPhase Real.pi) (taylorReflTgtInner m b K))

/-- **1-qubit-controlled 1-step OAA Taylor segment circuit** on `m + 2A + 2` qubits:
`W_ctrl ++ R ++ W_ctrl† ++ R ++ W_ctrl ++ Z(ctrl)`. Uses exactly `12 * K` oracle queries and
`O(K (m + b))` elementary 1- and 2-qubit gates. -/
noncomputable def ctrlTaylorSegmentOAA {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) (m + taylorSegmentAncillas m b K + 1) :=
  let W := ctrlTaylorSegmentLCU sa K z
  let R := taylorReflCircuit (oracles := OracleCircuit.sparseOracles sa) m b K
  W ++ R ++ OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) W ++ R ++ W ++
    elem1 (gatePhase Real.pi) (taylorCtrlWire m b K)

theorem queryCount_ctrlTaylorSegmentLCU {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.queryCount (ctrlTaylorSegmentLCU sa K z) = 4 * K := by
  simp [ctrlTaylorSegmentLCU, queryCount_selectTaylorSeq]

theorem gateCount_ctrlTaylorSegmentLCU_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.gateCount (ctrlTaylorSegmentLCU sa K z) ≤
      K * (9 * m + 24 * b + 73) + 1 := by
  simp only [ctrlTaylorSegmentLCU, OracleCircuit.gateCount_append, OracleCircuit.gateCount_inv,
    OracleCircuit.gateCount_mapWires, gateCount_ctrlPreparePrefixUnaryCircuit, gateCount_elem2]
  have hsel := gateCount_selectTaylorSeq_le sa K
  nlinarith

theorem queryCount_taylorReflCircuit {oracles : Set (Σ k, Gate k)} (m b K : ℕ) :
    OracleCircuit.queryCount (taylorReflCircuit (oracles := oracles) m b K) = 0 := by
  simp [taylorReflCircuit, queryCount_reflectPatternCircuit]

theorem gateCount_taylorReflCircuit_le {oracles : Set (Σ k, Gate k)} (m b K : ℕ) :
    OracleCircuit.gateCount (taylorReflCircuit (oracles := oracles) m b K) ≤
      K * (12 * m + 36 * b + 132) + 6 := by
  simp only [taylorReflCircuit, OracleCircuit.gateCount_mapWires, OracleCircuit.gateCount_append,
    gateCount_elem1]
  have h1 := gateCount_reflectPatternCircuit_le (oracles := oracles)
    (taylorReflCtrlInner m b K) (taylorReflAncInner m b K) (taylorReflTgtInner m b K)
    (fun _ ↦ false)
    (taylorReflInner_disj m b K) (taylorReflInner_anc_inj m b K) (taylorReflInner_tgt_anc m b K)
  have hs := sparseAncillaCount_le_linear m b
  nlinarith

theorem queryCount_ctrlTaylorSegmentOAA {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.queryCount (ctrlTaylorSegmentOAA sa K z) = 12 * K := by
  simp only [ctrlTaylorSegmentOAA, OracleCircuit.queryCount_append, OracleCircuit.queryCount_inv,
    queryCount_ctrlTaylorSegmentLCU, queryCount_taylorReflCircuit, queryCount_elem1]
  omega

theorem gateCount_ctrlTaylorSegmentOAA_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) :
    OracleCircuit.gateCount (ctrlTaylorSegmentOAA sa K z) ≤
      K * (51 * m + 144 * b + 483) + 16 := by
  simp only [ctrlTaylorSegmentOAA, OracleCircuit.gateCount_append, OracleCircuit.gateCount_inv,
    gateCount_elem1]
  have hW := gateCount_ctrlTaylorSegmentLCU_le sa K z
  have hR := gateCount_taylorReflCircuit_le (oracles := OracleCircuit.sparseOracles sa) m b K
  nlinarith

/-- Helper: `taylorReflCircuit` multiplies `|u⟩` (with zeroed `refl`) by `+1` if `active = 0^A`
and `-1` otherwise. -/
private theorem taylorReflCircuit_eval_ket {oracles : Set (Σ k, Gate k)} (m b K : ℕ)
    (u : Fin (m + taylorSegmentAncillas m b K + 1) → Bool)
    (hrefl : ∀ j, u (taylorReflAncWire m b K j) = false) :
    OracleCircuit.eval (taylorReflCircuit (oracles := oracles) m b K) (ket u) =
      if ∀ i, u (taylorReflCtrlWire m b K i) = false then ket u else (-1 : ℂ) • ket u := by
  set p := (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 u).1
  set c := (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 u).2
  have hu_eq : ket u = tensorQubits (ket p) (ket c) := by
    rw [tensorQubits_ket]
    congr 1
    exact (Equiv.symm_apply_apply (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1) u).symm
  rw [hu_eq]
  unfold taylorReflCircuit
  rw [eval_mapWires_castAddEmb, OracleCircuit.eval_append, reflectPatternCircuit_eval_ket]
  · have hgp : OracleCircuit.eval
        (elem1 (oracles := oracles) (gateGlobalPhase Real.pi) (taylorReflTgtInner m b K)) (ket p) =
        (-1 : ℂ) • ket p := by
      rw [elem1_eval_ket]
      simp only [gateGlobalPhase_apply, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      cases hp : p (taylorReflTgtInner m b K)
      · have hupd : Function.update p (taylorReflTgtInner m b K) false = p :=
          Function.update_eq_self_iff.mpr hp.symm
        have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
          have := congrFun h 0; simp at this
        simp [hupd, hne]
      · have hupd : Function.update p (taylorReflTgtInner m b K) true = p :=
          Function.update_eq_self_iff.mpr hp.symm
        have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
          have := congrFun h 0; simp at this
        simp [hupd, hne]
    have hiff : (∀ i, p (taylorReflCtrlInner m b K i) = false) ↔
        (∀ i, u (taylorReflCtrlWire m b K i) = false) := by
      refine forall_congr' fun i ↦ ?_
      dsimp only [p]
      rw [splitBitsEquiv_fst_apply]
      have hw : Fin.castAdd 1 (taylorReflCtrlInner m b K i) = taylorReflCtrlWire m b K i :=
        Fin.ext (by
          rw [Fin.val_castAdd, taylorReflCtrlWire_val]
          rfl)
      rw [hw]
    by_cases h : ∀ i, u (taylorReflCtrlWire m b K i) = false
    · simp only [eq_true (hiff.mpr h), eq_true h, ↓reduceIte, map_smul, hgp, smul_smul, neg_mul,
        one_mul, neg_neg, one_smul]
    · simp only [eq_false (fun hp ↦ h (hiff.mp hp)), eq_false h, ↓reduceIte, hgp,
        tensorQubits_smul_left]
  · intro i j h
    exact Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp [taylorReflCtrlInner] at hval; omega)
  · intro i h
    have hi : i.val < taylorActiveAncillas m b K := i.isLt
    have hval := congrArg Fin.val h
    dsimp [taylorReflTgtInner, taylorReflCtrlInner] at hval; omega
  · intro j
    dsimp only [p]
    rw [splitBitsEquiv_fst_apply]
    have hw : Fin.castAdd 1 (taylorReflAncInner m b K j) = taylorReflAncWire m b K j :=
      Fin.ext (by rw [Fin.val_castAdd, taylorReflAncWire_val]; rfl)
    rw [hw]
    exact hrefl j

/-- Helper: `elem1 (gatePhase π) ctrl` acts as `+1` on `ctrl = false` and `-1` on `ctrl = true`. -/
private theorem elem1_gatePhase_pi_ctrl {oracles : Set (Σ k, Gate k)} (m b K : ℕ)
    (u : Fin (m + taylorSegmentAncillas m b K + 1) → Bool) :
    OracleCircuit.eval
      (elem1 (oracles := oracles) (gatePhase Real.pi) (taylorCtrlWire m b K)) (ket u) =
      if u (taylorCtrlWire m b K) then (-1 : ℂ) • ket u else ket u := by
  rw [elem1_eval_ket]
  cases hu : u (taylorCtrlWire m b K)
  · have hupd : Function.update u (taylorCtrlWire m b K) false = u :=
      Function.update_eq_self_iff.mpr hu.symm
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [gatePhase_apply, hupd, hne]
  · have hupd : Function.update u (taylorCtrlWire m b K) true = u :=
      Function.update_eq_self_iff.mpr hu.symm
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; simp at this
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    simp [gatePhase_apply, hupd, hne, hexp]

/-- **Exact identity on `ctrl = false`**: when the ancillas are zeroed and `ctrl = false`,
`ctrlTaylorSegmentOAA` leaves `|ψ⟩ ⊗ |0^{2A+1}⟩ ⊗ |0⟩` completely unchanged. -/
theorem ctrlTaylorSegmentOAA_eval_ctrl_false {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) (ψ : Qubits m) :
    OracleCircuit.eval (ctrlTaylorSegmentOAA sa K z)
      (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false))) =
      tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ false)) := by
  rw [← sum_smul_ket ψ, tensorQubits_sum_left, tensorQubits_sum_left, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorQubits_smul_left, tensorQubits_smul_left, map_smul, tensorQubits_ket, tensorQubits_ket]
  congr 1
  set u := (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1).symm
    ((splitBitsEquiv m (taylorSegmentAncillas m b K)).symm (x, zeroBits _), fun _ ↦ false)
  have hu_ctrl : u (taylorCtrlWire m b K) = false := by
    have h : taylorCtrlWire m b K = Fin.natAdd (m + taylorSegmentAncillas m b K) 0 :=
      Fin.ext (by rw [taylorCtrlWire_val]; simp)
    dsimp only [u]
    rw [h, splitBitsEquiv_symm_natAdd]
  have hu_anc : ∀ j : Fin (taylorSegmentAncillas m b K),
      u ⟨m + j.val, by omega⟩ = false := by
    intro j
    have h1 : (⟨m + j.val, by omega⟩ : Fin (m + taylorSegmentAncillas m b K + 1)) =
        Fin.castAdd 1 (Fin.natAdd m j) := Fin.ext (by simp)
    dsimp only [u]
    rw [h1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd, zeroBits_apply]
  have hW_id : OracleCircuit.eval (ctrlTaylorSegmentLCU sa K z) (ket u) = ket u := by
    unfold ctrlTaylorSegmentLCU
    simp only [OracleCircuit.eval_append]
    have hu_clk : ∀ i : Fin K,
        u (((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K)) i) = false := fun i ↦ by
      have hgt := taylorActiveAncillas_gt_add_mul m b K
      have hw : ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K)) i =
          ⟨m + i.val, by rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩ :=
        Fin.ext (by
          change (taylorActiveIntoCtrlEmb m b K (taylorClkEmb m b K i)).val = m + i.val
          rw [taylorActiveIntoCtrlEmb_val, taylorClkEmb_val])
      rw [hw]
      exact hu_anc ⟨i.val, by rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩
    rw [ctrlPreparePrefixUnaryCircuit_eval_false _ _ _ _ u hu_ctrl hu_clk]
    have hsel_id : OracleCircuit.eval
        (OracleCircuit.mapWires (taylorActiveIntoCtrlEmb m b K) (selectTaylorSeq sa K))
        (ket u) = ket u := by
      ext v
      rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, ket_apply]
      have hu_emb : u ∘ taylorActiveIntoCtrlEmb m b K = taylorBasisBits m b K x 0 := by
        ext w
        rcases taylorActive_wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, i, rfl⟩ | rfl
        · rw [taylorBasisBits_sys]
          have h1 : taylorActiveIntoCtrlEmb m b K (taylorSysEmb m b K i) =
              Fin.castAdd 1 (Fin.castAdd (taylorSegmentAncillas m b K) i) :=
            Fin.ext (by rw [taylorActiveIntoCtrlEmb_val, taylorSysEmb_val]; rfl)
          dsimp only [u, Function.comp_apply]
          rw [h1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
        · rw [taylorBasisBits_clk]
          simpa [Function.comp_apply] using hu_clk j
        · rw [taylorBasisBits_block]
          have hgt := taylorActiveAncillas_gt_add_mul m b K
          have hw : taylorActiveIntoCtrlEmb m b K (taylorBlockEmb m b K j i) =
              ⟨m + (K + j.val * sparseAncillaCount m b + i.val), by
                have hlt : (j.val + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
                  Nat.mul_le_mul_right _ j.isLt
                have hmul : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
                    K * sparseAncillaCount m b := by
                  linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
                rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩ :=
            Fin.ext (by rw [taylorActiveIntoCtrlEmb_val, taylorBlockEmb_val]; dsimp; omega)
          rw [Function.comp_apply, hw]
          exact hu_anc ⟨K + j.val * sparseAncillaCount m b + i.val, by
            have hlt : (j.val + 1) * sparseAncillaCount m b ≤ K * sparseAncillaCount m b :=
              Nat.mul_le_mul_right _ j.isLt
            have hmul : j.val * sparseAncillaCount m b + sparseAncillaCount m b ≤
                K * sparseAncillaCount m b := by
              linarith [Nat.add_mul j.val 1 (sparseAncillaCount m b)]
            rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩
        · rw [taylorBasisBits_pad]
          have hgt := taylorActiveAncillas_gt_add_mul m b K
          have hw : taylorActiveIntoCtrlEmb m b K (taylorPadWire m b K) =
              ⟨m + (K + K * sparseAncillaCount m b), by
                rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩ :=
            Fin.ext (by rw [taylorActiveIntoCtrlEmb_val, taylorPadWire_val]; dsimp; omega)
          rw [Function.comp_apply, hw]
          exact hu_anc ⟨K + K * sparseAncillaCount m b, by
            rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩
      have hsel_u : OracleCircuit.eval (selectTaylorSeq sa K)
          (ket (taylorBasisBits m b K x 0)) = ket (taylorBasisBits m b K x 0) := by
        have h1 : inner ℂ (ket (taylorBasisBits m b K x 0))
            (OracleCircuit.eval (selectTaylorSeq sa K) (ket (taylorBasisBits m b K x 0))) = 1 :=
          selectTaylorSeq_inner_zero sa K x
        have hnorm : ‖OracleCircuit.eval (selectTaylorSeq sa K)
            (ket (taylorBasisBits m b K x 0)) - ket (taylorBasisBits m b K x 0)‖ ^ 2 = 0 := by
          have hexp : ∀ a b' : Qubits (m + taylorActiveAncillas m b K),
              ‖a - b'‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ b' a).re + ‖b'‖ ^ 2 := fun a b' ↦ by
            rw [norm_sub_sq_real]
            have hre : inner ℝ a b' = (inner ℂ b' a).re := by
              rw [real_inner_comm]
              simp [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re]
            rw [hre]
          rw [hexp, LinearIsometryEquiv.norm_map, norm_ket, h1, Complex.one_re]
          ring
        have h0 : ‖OracleCircuit.eval (selectTaylorSeq sa K)
            (ket (taylorBasisBits m b K x 0)) - ket (taylorBasisBits m b K x 0)‖ = 0 := by
          nlinarith [norm_nonneg (OracleCircuit.eval (selectTaylorSeq sa K)
            (ket (taylorBasisBits m b K x 0)) - ket (taylorBasisBits m b K x 0))]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      rw [hu_emb, hsel_u, ket_inner_ket_eq, ← hu_emb]
      have hiff : v = u ↔ (∀ w, (∀ i, taylorActiveIntoCtrlEmb m b K i ≠ w) → v w = u w) ∧
          v ∘ taylorActiveIntoCtrlEmb m b K = u ∘ taylorActiveIntoCtrlEmb m b K := by
        constructor
        · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
        · rintro ⟨hout, hin⟩
          ext w
          by_cases hm : ∃ i, taylorActiveIntoCtrlEmb m b K i = w
          · obtain ⟨i, rfl⟩ := hm; exact congrFun hin i
          · exact hout w (fun i hi ↦ hm ⟨i, hi⟩)
      by_cases hout : ∀ w, (∀ i, taylorActiveIntoCtrlEmb m b K i ≠ w) → v w = u w
      · by_cases hin : v ∘ taylorActiveIntoCtrlEmb m b K = u ∘ taylorActiveIntoCtrlEmb m b K
        · simp only [eq_true hout, eq_true hin, eq_true (hiff.mpr ⟨hout, hin⟩), ↓reduceIte]
        · have hne : v ≠ u := fun h ↦ hin (hiff.mp h).2
          simp only [eq_true hout, eq_false hin, eq_false hne, ↓reduceIte]
      · have hne : v ≠ u := fun h ↦ hout (hiff.mp h).1
        simp only [eq_false hout, eq_false hne, ↓reduceIte]
    rw [hsel_id]
    have hprep_inv : OracleCircuit.eval
        (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
          (ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
            (taylorCtrlWire m b K) ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K))
            (taylorCtrl_ne_clk m b K) (taylorWeights z K))) (ket u) = ket u := by
      conv_lhs =>
        arg 2
        rw [← ctrlPreparePrefixUnaryCircuit_eval_false (oracles := OracleCircuit.sparseOracles sa)
          (taylorCtrlWire m b K) ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K))
          (taylorCtrl_ne_clk m b K) (taylorWeights z K) u hu_ctrl hu_clk]
      exact oracleCircuit_inv_cancel (OracleCircuit.sparseOracles_inv_closed sa) _ (ket u)
    rw [hprep_inv, elem2_controlled_eval_ket, hu_ctrl]
    rfl
  have hWinv_id : OracleCircuit.eval
      (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
        (ctrlTaylorSegmentLCU sa K z)) (ket u) = ket u := by
    conv_lhs => arg 2; rw [← hW_id]
    exact oracleCircuit_inv_cancel (OracleCircuit.sparseOracles_inv_closed sa) _ (ket u)
  have hR_id : OracleCircuit.eval
      (taylorReflCircuit (oracles := OracleCircuit.sparseOracles sa) m b K) (ket u) = ket u := by
    rw [taylorReflCircuit_eval_ket]
    · have hact : ∀ i, u (taylorReflCtrlWire m b K i) = false := fun i ↦ by
        have hi : i.val < taylorActiveAncillas m b K := i.isLt
        have hw : taylorReflCtrlWire m b K i =
            ⟨m + i.val, by rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩ :=
          Fin.ext (by rw [taylorReflCtrlWire_val])
        rw [hw]
        exact hu_anc ⟨i.val, by rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩
      simp [hact]
    · intro j
      have hj : j.val < taylorActiveAncillas m b K := j.isLt
      have hw : taylorReflAncWire m b K j =
          ⟨m + (taylorActiveAncillas m b K + j.val), by
            rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩ :=
        Fin.ext (by rw [taylorReflAncWire_val]; dsimp only; omega)
      rw [hw]
      exact hu_anc ⟨taylorActiveAncillas m b K + j.val, by
        rw [taylorSegmentAncillas_eq_two_mul_add_one]; omega⟩
  unfold ctrlTaylorSegmentOAA
  simp only [OracleCircuit.eval_append]
  rw [hW_id, hR_id, hWinv_id, hR_id, hW_id, elem1_gatePhase_pi_ctrl, hu_ctrl]
  rfl

/-- Helper: on `ctrl = true` and `refl = 0^A, tgt = false`, `ctrlTaylorSegmentLCU` acts identically
to `taylorSegmentLCUSmall ⊗ I` under `tensorQubitsAssoc`. -/
private theorem ctrlTaylorSegmentLCU_eval_ctrl_true {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) (φ : Qubits (m + taylorActiveAncillas m b K)) :
    let tail0 : Qubits (taylorActiveAncillas m b K + 2) :=
      ket ((splitBitsEquiv (taylorActiveAncillas m b K + 1) 1).symm
        (zeroBits _, fun _ ↦ true))
    OracleCircuit.eval (ctrlTaylorSegmentLCU sa K z)
        (tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
          (c := taylorActiveAncillas m b K + 2) φ tail0) =
      tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
        (c := taylorActiveAncillas m b K + 2)
        (OracleCircuit.eval (taylorSegmentLCUSmall sa K z) φ) tail0 := by
  intro tail0
  set tailBits : Fin (taylorActiveAncillas m b K + 2) → Bool :=
    (splitBitsEquiv (taylorActiveAncillas m b K + 1) 1).symm (zeroBits _, fun _ ↦ true)
  set emb := taylorActiveIntoCtrlEmb m b K
  have hctrl_of : ∀ v : Fin (m + taylorActiveAncillas m b K) → Bool,
      ((splitBitsAssocEquiv m (taylorActiveAncillas m b K)
        (taylorActiveAncillas m b K + 2)).symm (v, tailBits)) (taylorCtrlWire m b K) = true := by
    intro v
    have hw : taylorCtrlWire m b K =
        suffixAssocEmb m (taylorActiveAncillas m b K) (taylorActiveAncillas m b K + 2)
          (Fin.natAdd (taylorActiveAncillas m b K + 1) (0 : Fin 1)) :=
      Fin.ext (by
        rw [taylorCtrlWire_val, suffixAssocEmb_val, Fin.val_natAdd, Fin.val_zero,
          taylorSegmentAncillas_eq_two_mul_add_one]
        omega)
    rw [hw, splitBitsAssocEquiv_symm_suffix]
    exact splitBitsEquiv_symm_natAdd _ _ (0 : Fin 1)
  have hprep_eq : ∀ v : Qubits (m + taylorActiveAncillas m b K),
      OracleCircuit.eval
        (ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
          (taylorCtrlWire m b K) ((taylorClkEmb m b K).trans emb)
          (taylorCtrl_ne_clk m b K) (taylorWeights z K))
        (tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
          (c := taylorActiveAncillas m b K + 2) v tail0) =
      tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
        (c := taylorActiveAncillas m b K + 2)
        (OracleCircuit.eval
          (preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
            (taylorClkEmb m b K) (taylorWeights z K)) v)
        tail0 := by
    intro v
    rw [← sum_smul_ket v, tensorQubitsAssoc_sum_left, map_sum, map_sum,
      tensorQubitsAssoc_sum_left]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [tensorQubitsAssoc_smul_left, map_smul, map_smul, tensorQubitsAssoc_smul_left]
    congr 1
    dsimp only [tail0]
    rw [tensorQubitsAssoc_ket, ctrlPreparePrefixUnaryCircuit_eval_true _ _ _ _ _ (hctrl_of b'),
      ← preparePrefixUnaryCircuit_mapWires emb, ← tensorQubitsAssoc_ket]
    exact eval_mapWires_prefixAssocEmb _ _ _
  have hprep_inv_eq : ∀ v : Qubits (m + taylorActiveAncillas m b K),
      OracleCircuit.eval
        (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
          (ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
            (taylorCtrlWire m b K) ((taylorClkEmb m b K).trans emb)
            (taylorCtrl_ne_clk m b K) (taylorWeights z K)))
        (tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
          (c := taylorActiveAncillas m b K + 2) v tail0) =
      tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
        (c := taylorActiveAncillas m b K + 2)
        (OracleCircuit.eval
          (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
            (preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
              (taylorClkEmb m b K) (taylorWeights z K))) v)
        tail0 := by
    intro v
    set pSmall := preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
      (taylorClkEmb m b K) (taylorWeights z K)
    have hv : v = OracleCircuit.eval pSmall
        (OracleCircuit.eval (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) pSmall)
          v) := by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    conv_lhs => rw [hv, ← hprep_eq]
    exact oracleCircuit_inv_cancel (OracleCircuit.sparseOracles_inv_closed sa) _ _
  have hpad_eq : ∀ v : Qubits (m + taylorActiveAncillas m b K),
      OracleCircuit.eval
        (elem2 (oracles := OracleCircuit.sparseOracles sa)
          (Gate.controlled (taylorPadGate z K))
          (taylorCtrlWire m b K) (emb (taylorPadWire m b K)) (taylorCtrl_ne_pad m b K))
        (tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
          (c := taylorActiveAncillas m b K + 2) v tail0) =
      tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
        (c := taylorActiveAncillas m b K + 2)
        (OracleCircuit.eval
          (elem1 (oracles := OracleCircuit.sparseOracles sa)
            (taylorPadGate z K) (taylorPadWire m b K)) v)
        tail0 := by
    intro v
    rw [← sum_smul_ket v, tensorQubitsAssoc_sum_left, map_sum, map_sum,
      tensorQubitsAssoc_sum_left]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [tensorQubitsAssoc_smul_left, map_smul, map_smul, tensorQubitsAssoc_smul_left]
    congr 1
    dsimp only [tail0]
    rw [tensorQubitsAssoc_ket, elem2_controlled_eval_ket, hctrl_of b']
    simp only [↓reduceIte]
    rw [← elem1_mapWires emb, ← tensorQubitsAssoc_ket]
    exact eval_mapWires_prefixAssocEmb _ _ _
  have hsel_eq : ∀ v : Qubits (m + taylorActiveAncillas m b K),
      OracleCircuit.eval
        (OracleCircuit.mapWires (taylorActiveIntoCtrlEmb m b K) (selectTaylorSeq sa K))
        (tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
          (c := taylorActiveAncillas m b K + 2) v tail0) =
      tensorQubitsAssoc (a := m) (b := taylorActiveAncillas m b K)
        (c := taylorActiveAncillas m b K + 2)
        (OracleCircuit.eval (selectTaylorSeq sa K) v) tail0 :=
    fun v ↦ eval_mapWires_prefixAssocEmb (selectTaylorSeq sa K) v tail0
  unfold ctrlTaylorSegmentLCU
  simp only [OracleCircuit.eval_append]
  rw [hprep_eq, hsel_eq, hprep_inv_eq, hpad_eq, ← taylorSegmentLCUSmall_eval]

/-- **Controlled 1-step OAA Taylor segment error bound**: for `Δt ≥ 0` with `α Δt ≤ ln 2`, if
`‖S_K(Δt, H̃) - exp(-i Δt H̃)‖_op ≤ δ ≤ 1/2`, then on `ctrl = true` and zeroed ancillas,
`‖ctrlTaylorSegmentOAA (ψ ⊗ |0^{2A+1}⟩ ⊗ |1⟩) - (exp(-i Δt H̃) ψ) ⊗ |0^{2A+1}⟩ ⊗ |1⟩‖ ≤ √(8 δ) ‖ψ‖`.
-/
theorem ctrlTaylorSegmentOAA_error_ctrl_true {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) {Δt δ : ℝ} (hΔt : 0 ≤ Δt)
    (hz1 : blockAlpha m s b scale * Δt ≤ Real.log 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (herr : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (taylorTruncMatrix Δt sa.approxMatrix K -
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix))‖ ≤ δ)
    (ψ : Qubits m) :
    let z := blockAlpha m s b scale * Δt
    let V := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • sa.approxMatrix)
    ‖OracleCircuit.eval (ctrlTaylorSegmentOAA sa K z)
        (tensorQubits (tensorQubits ψ (ket (zeroBits (taylorSegmentAncillas m b K))))
          (ket (fun _ : Fin 1 ↦ true))) -
      tensorQubits
        (tensorQubits (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V ψ)
          (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ true))‖ ≤
      Real.sqrt (8 * δ) * ‖ψ‖ := by
  intro z V
  set A := taylorActiveAncillas m b K
  set tailBits : Fin (A + 2) → Bool :=
    (splitBitsEquiv (A + 1) 1).symm (zeroBits _, fun _ ↦ true)
  set tail0 : Qubits (A + 2) := ket tailBits
  have hreassoc : ∀ φ : Qubits m,
      tensorQubits (tensorQubits φ (ket (zeroBits (taylorSegmentAncillas m b K))))
        (ket (fun _ : Fin 1 ↦ true)) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (tensorQubits φ (ket (zeroBits A))) tail0 := by
    intro φ
    ext w
    rw [tensorQubits_ofLp, tensorQubits_ofLp, tensorQubitsAssoc_ofLp, tensorQubits_ofLp]
    simp only [ket_apply, tail0]
    have hsys_eq : (splitBitsEquiv m (taylorSegmentAncillas m b K)
        (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 w).1).1 =
        (splitBitsEquiv m A (splitBitsAssocEquiv m A (A + 2) w).1).1 := by
      ext i
      rw [splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply,
        splitBitsAssocEquiv_fst_apply]
      exact congrArg w (Fin.ext (by rw [prefixAssocEmb_val]; simp))
    rw [hsys_eq, mul_assoc, mul_assoc]
    congr 1
    have htail_iff : ((splitBitsEquiv m (taylorSegmentAncillas m b K)
          (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 w).1).2 = zeroBits _ ∧
        (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 w).2 = fun _ : Fin 1 ↦ true) ↔
        ((splitBitsEquiv m A (splitBitsAssocEquiv m A (A + 2) w).1).2 = zeroBits A ∧
        (splitBitsAssocEquiv m A (A + 2) w).2 = tailBits) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · ext i
          have hi := congrFun h1 ⟨i.val, by
            rw [taylorSegmentAncillas_eq_two_mul_add_one]; dsimp only [A] at i ⊢; omega⟩
          rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply] at hi
          rw [splitBitsEquiv_snd_apply, splitBitsAssocEquiv_fst_apply, zeroBits_apply]
          have hidx : prefixAssocEmb m A (A + 2) (Fin.natAdd m i) =
              Fin.castAdd 1 (Fin.natAdd m ⟨i.val, by change i.val < A + (A + 1); omega⟩) :=
            Fin.ext (by rw [prefixAssocEmb_val]; simp)
          rwa [hidx]
        · ext i
          rw [splitBitsAssocEquiv_snd_apply]
          by_cases hlt : i.val < A + 1
          · have hi := congrFun h1 ⟨A + i.val, by
              rw [taylorSegmentAncillas_eq_two_mul_add_one]; dsimp only [A] at hlt ⊢; omega⟩
            rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply] at hi
            have ht : tailBits i = false := by
              dsimp only [tailBits]
              rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hlt, zeroBits_apply]
            rw [ht]
            have hidx : suffixAssocEmb m A (A + 2) i =
                Fin.castAdd 1 (Fin.natAdd m ⟨A + i.val, by
                  change A + i.val < A + (A + 1); omega⟩) :=
              Fin.ext (by rw [suffixAssocEmb_val]; simp; omega)
            rwa [hidx]
          · have hi := congrFun h2 0
            rw [splitBitsEquiv_snd_apply] at hi
            have heq : i = Fin.natAdd (A + 1) (0 : Fin 1) := Fin.ext (by dsimp; omega)
            rw [heq]
            dsimp only [tailBits]
            rw [splitBitsEquiv_symm_natAdd]
            have hidx : suffixAssocEmb m A (A + 2) (Fin.natAdd (A + 1) (0 : Fin 1)) =
                Fin.natAdd (m + taylorSegmentAncillas m b K) (0 : Fin 1) :=
              Fin.ext (by
                rw [suffixAssocEmb_val, Fin.val_natAdd, Fin.val_natAdd,
                  taylorSegmentAncillas_eq_two_mul_add_one]
                dsimp only [A]; omega)
            rwa [hidx]
      · rintro ⟨h3, h4⟩
        refine ⟨?_, ?_⟩
        · ext j
          rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply]
          by_cases hlt : j.val < A
          · have hi := congrFun h3 ⟨j.val, hlt⟩
            rw [splitBitsEquiv_snd_apply, splitBitsAssocEquiv_fst_apply, zeroBits_apply] at hi
            have hidx : Fin.castAdd 1 (Fin.natAdd m j) =
                prefixAssocEmb m A (A + 2) (Fin.natAdd m ⟨j.val, hlt⟩) :=
              Fin.ext (by rw [prefixAssocEmb_val]; simp)
            rwa [hidx]
          · have hjlt : j.val < A + (A + 1) := j.isLt
            have hlt2 : j.val - A < A + 1 := by omega
            have hlt3 : j.val - A < A + 2 := by omega
            have hi := congrFun h4 ⟨j.val - A, hlt3⟩
            rw [splitBitsAssocEquiv_snd_apply] at hi
            have ht : tailBits ⟨j.val - A, hlt3⟩ = false := by
              dsimp only [tailBits]
              rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hlt2, zeroBits_apply]
            rw [ht] at hi
            have hidx : Fin.castAdd 1 (Fin.natAdd m j) =
                suffixAssocEmb m A (A + 2) ⟨j.val - A, hlt3⟩ :=
              Fin.ext (by rw [suffixAssocEmb_val]; simp; omega)
            rwa [hidx]
        · ext j
          have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          rw [splitBitsEquiv_snd_apply]
          have hi := congrFun h4 (Fin.natAdd (A + 1) (0 : Fin 1))
          rw [splitBitsAssocEquiv_snd_apply] at hi
          dsimp only [tailBits] at hi
          rw [splitBitsEquiv_symm_natAdd] at hi
          have hidx : Fin.natAdd (m + taylorSegmentAncillas m b K) (0 : Fin 1) =
              suffixAssocEmb m A (A + 2) (Fin.natAdd (A + 1) (0 : Fin 1)) :=
            Fin.ext (by
              rw [suffixAssocEmb_val, Fin.val_natAdd, Fin.val_natAdd,
                taylorSegmentAncillas_eq_two_mul_add_one]
              dsimp only [A]; omega)
          rwa [hidx]
    by_cases h1 : (splitBitsEquiv m (taylorSegmentAncillas m b K)
        (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 w).1).2 = zeroBits _
    · by_cases h2 : (splitBitsEquiv (m + taylorSegmentAncillas m b K) 1 w).2 =
          fun _ : Fin 1 ↦ true
      · obtain ⟨h3, h4⟩ := htail_iff.mp ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, eq_true h3, eq_true h4, ↓reduceIte]
      · by_cases h3 : (splitBitsEquiv m A (splitBitsAssocEquiv m A (A + 2) w).1).2 = zeroBits A
        · have h4 : (splitBitsAssocEquiv m A (A + 2) w).2 ≠ tailBits :=
            fun h4 ↦ h2 (htail_iff.mpr ⟨h3, h4⟩).2
          simp only [eq_true h1, eq_false h2, eq_true h3, eq_false h4, ↓reduceIte, mul_zero]
        · simp only [eq_true h1, eq_false h2, eq_false h3, ↓reduceIte, mul_zero, zero_mul]
    · by_cases h3 : (splitBitsEquiv m A (splitBitsAssocEquiv m A (A + 2) w).1).2 = zeroBits A
      · have h4 : (splitBitsAssocEquiv m A (A + 2) w).2 ≠ tailBits :=
          fun h4 ↦ h1 (htail_iff.mpr ⟨h3, h4⟩).1
        simp only [eq_false h1, eq_true h3, eq_false h4, ↓reduceIte, zero_mul, mul_zero]
      · simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
  set Wcirc := taylorSegmentLCUSmall sa K z
  set eSplit := splitBitsEquiv m A
  set W_mat : Matrix ((Fin m → Bool) × (Fin A → Bool))
      ((Fin m → Bool) × (Fin A → Bool)) ℂ :=
    Matrix.reindex eSplit eSplit (OracleCircuit.matrix Wcirc).1
  have hW_unit : W_mat ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin A → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change W_mat * W_matᴴ = 1
    have hU : (OracleCircuit.matrix Wcirc).1 * (OracleCircuit.matrix Wcirc).1ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (OracleCircuit.matrix Wcirc).2
    ext p q
    simp only [W_mat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv eSplit.symm _
      (fun u ↦ (OracleCircuit.matrix Wcirc).1 (eSplit.symm p) u *
        star ((OracleCircuit.matrix Wcirc).1 (eSplit.symm q) u))
      (fun _ ↦ rfl)]
    have hpq := congrFun (congrFun hU (eSplit.symm p)) (eSplit.symm q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hpq
    rw [hpq]
    simp [eSplit.symm.injective.eq_iff]
  have hW_block : ∀ i j : Fin m → Bool,
      W_mat (i, zeroBits A) (j, zeroBits A) =
        (2 : ℂ)⁻¹ * taylorTruncMatrix Δt sa.approxMatrix K i j := by
    intro i j
    have h1 : W_mat (i, zeroBits A) (j, zeroBits A) =
        inner ℂ (ket (eSplit.symm (i, zeroBits A)))
          (OracleCircuit.eval Wcirc (ket (eSplit.symm (j, zeroBits A)))) := by
      rw [← eval_ket_ofLp_eq_inner, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        Cslib.Quantum.unitaryEquiv_apply]
      simp [W_mat, Matrix.reindex_apply, Matrix.mulVec, dotProduct, ket_apply]
    rw [h1]
    exact taylorSegmentLCUSmall_block sa K hΔt hz1 j i
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
    exp_neg_I_smul_mem_unitaryGroup sa.approxMatrix_isHermitian Δt
  have hOAA := oblivious_amplitude_amplification_state_error hW_unit (zeroBits A)
    (taylorTruncMatrix Δt sa.approxMatrix K) V hV_unit hW_block hδ0 hδ1 herr ψ
  set P_mat : Matrix ((Fin m → Bool) × (Fin A → Bool))
      ((Fin m → Bool) × (Fin A → Bool)) ℂ :=
    (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
      Matrix.diagonal (fun k : Fin A → Bool ↦ if k = zeroBits A then (1 : ℂ) else 0)
  set R_mat : Matrix ((Fin m → Bool) × (Fin A → Bool))
      ((Fin m → Bool) × (Fin A → Bool)) ℂ := (2 : ℂ) • P_mat - 1
  set Q_mat : Matrix ((Fin m → Bool) × (Fin A → Bool))
      ((Fin m → Bool) × (Fin A → Bool)) ℂ := -(W_mat * R_mat * W_matᴴ * R_mat * W_mat)
  let fromProd : EuclideanSpace ℂ ((Fin m → Bool) × (Fin A → Bool)) → Qubits (m + A) :=
    fun v ↦ WithLp.toLp 2 fun z ↦ v.ofLp (eSplit z)
  have hfromProd_norm : ∀ v, ‖fromProd v‖ = ‖v‖ := by
    intro v
    have hsq : ‖fromProd v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl)
    nlinarith [norm_nonneg v, norm_nonneg (fromProd v)]
  have hfromProd_sub : ∀ v₁ v₂, fromProd (v₁ - v₂) = fromProd v₁ - fromProd v₂ := by
    intro v₁ v₂; ext z; rfl
  have hfromProd_prod : ∀ (u : Qubits m) (a : Qubits A),
      fromProd (prodState u a) = tensorQubits u a := by
    intro u a; ext w
    rw [tensorQubits_ofLp]
    exact prodState_apply u a (eSplit w)
  have hW_act : ∀ v,
      OracleCircuit.eval (ctrlTaylorSegmentLCU sa K z)
        (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (fromProd v) tail0) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (fromProd (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_mat v)) tail0 := by
    intro v
    rw [ctrlTaylorSegmentLCU_eval_ctrl_true]
    congr 1
    ext u
    rw [OracleCircuit.eval_eq_unitaryEquiv_matrix, Cslib.Quantum.unitaryEquiv_apply]
    simp only [fromProd, Matrix.ofLp_toEuclideanCLM, W_mat, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eSplit _ _ (fun w ↦ by simp [Wcirc])
  have hWinv_act : ∀ v,
      OracleCircuit.eval
        (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
          (ctrlTaylorSegmentLCU sa K z))
        (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (fromProd v) tail0) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (fromProd (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_matᴴ v)) tail0 := by
    intro v
    have hWWh : W_mat * W_matᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
    have hv : v = Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_mat
        (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_matᴴ v) := by
      change v = (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_mat *
        Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) W_matᴴ) v
      rw [← map_mul, hWWh, map_one]; rfl
    conv_lhs => rw [hv, ← hW_act]
    exact oracleCircuit_inv_cancel (OracleCircuit.sparseOracles_inv_closed sa) _ _
  have hR_act : ∀ v,
      OracleCircuit.eval
        (taylorReflCircuit (oracles := OracleCircuit.sparseOracles sa) m b K)
        (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (fromProd v) tail0) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (fromProd (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) R_mat v)) tail0 := by
    intro v
    rw [← sum_smul_ket (fromProd v), tensorQubitsAssoc_sum_left, map_sum]
    have hsum : ∀ p : Fin (m + A) → Bool,
        OracleCircuit.eval
          (taylorReflCircuit (oracles := OracleCircuit.sparseOracles sa) m b K)
          (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (ket p) tail0) =
        (if (eSplit p).2 = zeroBits A then (1 : ℂ) else -1) •
          tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (ket p) tail0 := by
      intro p
      rw [tensorQubitsAssoc_ket, taylorReflCircuit_eval_ket]
      · have hiff : (∀ i, ((splitBitsAssocEquiv m A (A + 2)).symm (p, tailBits))
              (taylorReflCtrlWire m b K i) = false) ↔ (eSplit p).2 = zeroBits A := by
          constructor
          · intro h; ext i
            have hi := h i
            have hw : taylorReflCtrlWire m b K i = prefixAssocEmb m A (A + 2) (Fin.natAdd m i) :=
              Fin.ext (by rw [taylorReflCtrlWire_val, prefixAssocEmb_val]; simp)
            rw [hw, splitBitsAssocEquiv_symm_prefix] at hi
            rw [splitBitsEquiv_snd_apply, zeroBits_apply]
            exact hi
          · intro h i
            have hw : taylorReflCtrlWire m b K i = prefixAssocEmb m A (A + 2) (Fin.natAdd m i) :=
              Fin.ext (by rw [taylorReflCtrlWire_val, prefixAssocEmb_val]; simp)
            rw [hw, splitBitsAssocEquiv_symm_prefix]
            have hi := congrFun h i
            rwa [splitBitsEquiv_snd_apply, zeroBits_apply] at hi
        by_cases hp : (eSplit p).2 = zeroBits A
        · simp only [eq_true (hiff.mpr hp), eq_true hp, ↓reduceIte, one_smul]
        · have hnot : ¬ ∀ i, ((splitBitsAssocEquiv m A (A + 2)).symm (p, tailBits))
                (taylorReflCtrlWire m b K i) = false := fun h ↦ hp (hiff.mp h)
          simp only [eq_false hnot, eq_false hp, ↓reduceIte]
      · intro j
        have hw : taylorReflAncWire m b K j = suffixAssocEmb m A (A + 2) (Fin.castAdd 2 j) :=
          Fin.ext (by rw [taylorReflAncWire_val, suffixAssocEmb_val]; dsimp only [A]; simp)
        rw [hw, splitBitsAssocEquiv_symm_suffix]
        have hlt : (Fin.castAdd 2 j).val < A + 1 := by
          simp only [Fin.val_castAdd]
          exact Nat.lt_succ_of_lt j.isLt
        dsimp only [tailBits]
        rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hlt, zeroBits_apply]
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply, tensorQubitsAssoc_ofLp]
    simp_rw [tensorQubitsAssoc_smul_left, map_smul, hsum, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, tensorQubitsAssoc_ofLp, ket_apply]
    rw [Finset.sum_eq_single (splitBitsAssocEquiv m A (A + 2) w).1]
    · simp only [↓reduceIte, one_mul, fromProd, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
        dotProduct]
      set q := eSplit (splitBitsAssocEquiv m A (A + 2) w).1
      rw [Finset.sum_eq_single q]
      · simp only [R_mat, P_mat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, ↓reduceIte]
        split_ifs <;> ring
      · intro r _ hrq
        have h0 : R_mat q r = 0 := by
          simp only [R_mat, P_mat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases h1 : q.1 = r.1
          · have h2 : q.2 ≠ r.2 := fun h ↦ hrq (Prod.ext h1 h).symm
            simp [h1, h2, hrq.symm]
          · simp [h1, hrq.symm]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ_act : ∀ v,
      OracleCircuit.eval
        (elem1 (oracles := OracleCircuit.sparseOracles sa)
          (gatePhase Real.pi) (taylorCtrlWire m b K))
        (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (fromProd v) tail0) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (fromProd (-v)) tail0 := by
    intro v
    rw [← sum_smul_ket (fromProd v), tensorQubitsAssoc_sum_left, map_sum]
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply, tensorQubitsAssoc_ofLp]
    have hstep : ∀ p : Fin (m + A) → Bool,
        OracleCircuit.eval
          (elem1 (oracles := OracleCircuit.sparseOracles sa)
            (gatePhase Real.pi) (taylorCtrlWire m b K))
          (tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (ket p) tail0) =
        (-1 : ℂ) • tensorQubitsAssoc (a := m) (b := A) (c := A + 2) (ket p) tail0 := by
      intro p
      rw [tensorQubitsAssoc_ket, elem1_gatePhase_pi_ctrl]
      have hc : ((splitBitsAssocEquiv m A (A + 2)).symm (p, tailBits))
          (taylorCtrlWire m b K) = true := by
        have hw : taylorCtrlWire m b K =
            suffixAssocEmb m A (A + 2) (Fin.natAdd (A + 1) (0 : Fin 1)) :=
          Fin.ext (by
            rw [taylorCtrlWire_val, suffixAssocEmb_val, Fin.val_natAdd, Fin.val_zero,
              taylorSegmentAncillas_eq_two_mul_add_one]
            dsimp only [A]; omega)
        rw [hw, splitBitsAssocEquiv_symm_suffix]
        exact splitBitsEquiv_symm_natAdd _ _ (0 : Fin 1)
      simp [hc]
    simp_rw [tensorQubitsAssoc_smul_left, map_smul, hstep, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, tensorQubitsAssoc_ofLp, ket_apply]
    rw [Finset.sum_eq_single (splitBitsAssocEquiv m A (A + 2) w).1]
    · simp [fromProd]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hreassoc ψ, hreassoc (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V ψ),
    ← hfromProd_prod ψ (ket (zeroBits A)),
    ← hfromProd_prod (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V ψ) (ket (zeroBits A))]
  have hQ_eval : OracleCircuit.eval (ctrlTaylorSegmentOAA sa K z)
      (tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (fromProd (prodState ψ (ket (zeroBits A)))) tail0) =
      tensorQubitsAssoc (a := m) (b := A) (c := A + 2)
        (fromProd (Matrix.toEuclideanCLM (n := _ × _) (𝕜 := ℂ) Q_mat
          (prodState ψ (ket (zeroBits A)))))
        tail0 := by
    unfold ctrlTaylorSegmentOAA
    simp only [OracleCircuit.eval_append]
    rw [hW_act, hR_act, hWinv_act, hR_act, hW_act, hZ_act]
    congr 2
    simp only [Q_mat, map_neg, map_mul]
    rfl
  rw [hQ_eval, ← tensorQubitsAssoc_sub_left, norm_tensorQubitsAssoc, norm_ket, mul_one,
    ← hfromProd_sub, hfromProd_norm]
  exact hOAA

/-- If two unitaries `U, P` agree on all basis states with `x w = true` and `P` preserves wire `w`,
then `U` also preserves wire `w` on all basis states. -/
private theorem unitary_preserves_wire_of_eq_on_true {n : ℕ} (w : Fin n)
    (U P : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (hP : ∀ u v : Fin n → Bool, v w ≠ u w → inner ℂ (ket v) (P (ket u)) = 0)
    (heq : ∀ u : Fin n → Bool, u w = true → U (ket u) = P (ket u)) :
    ∀ u v : Fin n → Bool, v w ≠ u w → inner ℂ (ket v) (U (ket u)) = 0 := by
  have hparseval : ∀ (V : Qubits n ≃ₗᵢ[ℂ] Qubits n) (v : Fin n → Bool),
      ∑ x : Fin n → Bool, ‖inner ℂ (ket v) (V (ket x))‖ ^ 2 = 1 := by
    intro V v
    have hterm : ∀ x, ‖inner ℂ (ket v) (V (ket x))‖ ^ 2 = ‖(V.symm (ket v)).ofLp x‖ ^ 2 := by
      intro x
      have h1 : inner ℂ (ket v) (V (ket x)) = inner ℂ (V.symm (ket v)) (ket x) := by
        rw [← V.inner_map_map (V.symm (ket v)) (ket x), V.apply_symm_apply]
      rw [h1, ← inner_conj_symm, RCLike.norm_conj, inner_ket_eq_ofLp]
    simp_rw [hterm]
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, norm_ket, one_pow]
  intro u v huv
  cases hu : u w
  · have hv : v w = true := by
      cases hv' : v w
      · exact absurd (hv'.trans hu.symm) huv
      · rfl
    have hsumU := hparseval U v
    have hsumP := hparseval P v
    have hP_true : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x w = true),
        ‖inner ℂ (ket v) (P (ket x))‖ ^ 2) = 1 := by
      rw [← hsumP]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
      have hxf : x w ≠ true := by simpa using hx
      have hne_vx : v w ≠ x w := by rw [hv]; exact Ne.symm hxf
      rw [hP x v hne_vx, norm_zero, zero_pow (by norm_num)]
    have hU_true : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x w = true),
        ‖inner ℂ (ket v) (U (ket x))‖ ^ 2) = 1 := by
      rw [← hP_true]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [heq x (Finset.mem_filter.mp hx).2]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun x : Fin n → Bool ↦ x w = true)
      (f := fun x ↦ ‖inner ℂ (ket v) (U (ket x))‖ ^ 2)
    rw [hU_true, hsumU] at hsplit
    have hfalse_zero : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ x w = true),
        ‖inner ℂ (ket v) (U (ket x))‖ ^ 2) = 0 := by linarith
    have hu_mem : u ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ x w = true) := by simp [hu]
    have hsq0 : ‖inner ℂ (ket v) (U (ket u))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hfalse_zero u hu_mem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rw [heq u hu]
    exact hP u v huv

/-- Every gate in `ctrlTaylorSegmentOAA` preserves the computational-basis value of the control
wire `taylorCtrlWire m b K` on ALL basis states (including arbitrary ancilla states). -/
theorem ctrlTaylorSegmentOAA_preserves_ctrl {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (K : ℕ) (z : ℝ) (a b' : Fin (m + taylorSegmentAncillas m b K + 1) → Bool)
    (hne : b' (taylorCtrlWire m b K) ≠ a (taylorCtrlWire m b K)) :
    inner ℂ (ket b') (OracleCircuit.eval (ctrlTaylorSegmentOAA sa K z) (ket a)) = 0 := by
  have hdiag_step : ∀ (C1 C2 : OracleCircuit (OracleCircuit.sparseOracles sa)
        (m + taylorSegmentAncillas m b K + 1)),
      (∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval C1 (ket u)) = 0) →
      (∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval C2 (ket u)) = 0) →
      ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval (C1 ++ C2) (ket u)) = 0 := by
    intro C1 C2 h1 h2 u v huv
    rw [OracleCircuit.eval_append, ← sum_smul_ket (OracleCircuit.eval C1 (ket u)),
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, inner_smul_right, eval_ket_ofLp_eq_inner]
    by_cases hw : w (taylorCtrlWire m b K) = u (taylorCtrlWire m b K)
    · rw [h2 w v (by rwa [hw]), mul_zero]
    · rw [h1 u w hw, zero_mul]
  have hinv_step : ∀ (C1 : OracleCircuit (OracleCircuit.sparseOracles sa)
        (m + taylorSegmentAncillas m b K + 1)),
      (∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval C1 (ket u)) = 0) →
      ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
        inner ℂ (ket v) (OracleCircuit.eval
          (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) C1) (ket u)) = 0 := by
    intro C1 h1 u v huv
    have hmove : inner ℂ (ket v)
        (OracleCircuit.eval
          (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) C1) (ket u)) =
        inner ℂ (OracleCircuit.eval C1 (ket v)) (ket u) := by
      rw [← (OracleCircuit.eval C1).inner_map_map]
      have hc : OracleCircuit.eval C1 (OracleCircuit.eval
          (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) C1) (ket u)) = ket u := by
        rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
          OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
      rw [hc]
    rw [hmove, ← inner_conj_symm, h1 v u huv.symm, map_zero]
  have hprep_pres : ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
      inner ℂ (ket v) (OracleCircuit.eval
        (ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
          (taylorCtrlWire m b K)
          ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K))
          (taylorCtrl_ne_clk m b K) (taylorWeights z K)) (ket u)) = 0 := by
    refine unitary_preserves_wire_of_eq_on_true (taylorCtrlWire m b K)
      (OracleCircuit.eval
        (ctrlPreparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
          (taylorCtrlWire m b K)
          ((taylorClkEmb m b K).trans (taylorActiveIntoCtrlEmb m b K))
          (taylorCtrl_ne_clk m b K) (taylorWeights z K)))
      (OracleCircuit.eval
        (OracleCircuit.mapWires (taylorActiveIntoCtrlEmb m b K)
          (preparePrefixUnaryCircuit (oracles := OracleCircuit.sparseOracles sa)
            (taylorClkEmb m b K) (taylorWeights z K)))) ?_ ?_
    · intro u v huv
      rw [inner_ket_eval_mapWires]
      have hnot : ¬ ∀ w, (∀ i, taylorActiveIntoCtrlEmb m b K i ≠ w) → v w = u w :=
        fun hall ↦ huv (hall (taylorCtrlWire m b K) (fun i hi ↦ by
          have hval := congrArg Fin.val hi
          rw [taylorActiveIntoCtrlEmb_val, taylorCtrlWire_val,
            taylorSegmentAncillas_eq_two_mul_add_one] at hval; omega))
      simp [hnot]
    · intro u hu
      rw [ctrlPreparePrefixUnaryCircuit_eval_true _ _ _ _ u hu,
        preparePrefixUnaryCircuit_mapWires (taylorActiveIntoCtrlEmb m b K)]
  have hW_pres : ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
      inner ℂ (ket v) (OracleCircuit.eval (ctrlTaylorSegmentLCU sa K z) (ket u)) = 0 := by
    unfold ctrlTaylorSegmentLCU
    refine hdiag_step _ _
      (hdiag_step _ _ (hdiag_step _ _ hprep_pres ?_) (hinv_step _ hprep_pres)) ?_
    · intro u v huv
      rw [inner_ket_eval_mapWires]
      have hnot : ¬ ∀ w, (∀ i, taylorActiveIntoCtrlEmb m b K i ≠ w) → v w = u w :=
        fun hall ↦ huv (hall (taylorCtrlWire m b K) (fun i hi ↦ by
          have hval := congrArg Fin.val hi
          rw [taylorActiveIntoCtrlEmb_val, taylorCtrlWire_val,
            taylorSegmentAncillas_eq_two_mul_add_one] at hval; omega))
      simp [hnot]
    · intro u v huv
      rw [elem2_controlled_eval_ket]
      split_ifs
      · rw [elem1_eval_ket, inner_add_right, inner_smul_right, inner_smul_right,
          ket_inner_ket_eq, ket_inner_ket_eq]
        have hne_w := taylorCtrl_ne_pad m b K
        have h1' : v ≠ Function.update u _ false := fun h ↦
          huv (by rw [h, Function.update_of_ne hne_w])
        have h2' : v ≠ Function.update u _ true := fun h ↦
          huv (by rw [h, Function.update_of_ne hne_w])
        simp [h1', h2']
      · rw [ket_inner_ket_eq]
        have : v ≠ u := fun h ↦ huv (congrFun h _)
        simp [this]
  have hR_pres : ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
      inner ℂ (ket v) (OracleCircuit.eval
        (taylorReflCircuit (oracles := OracleCircuit.sparseOracles sa) m b K) (ket u)) = 0 := by
    intro u v huv
    unfold taylorReflCircuit
    rw [inner_ket_eval_mapWires]
    have hnot : ¬ ∀ w, (∀ i, Fin.castAdd 1 i ≠ w) → v w = u w :=
      fun hall ↦ huv (hall (taylorCtrlWire m b K) (fun i hi ↦ by
        have hval := congrArg Fin.val hi
        rw [Fin.val_castAdd, taylorCtrlWire_val] at hval
        omega))
    simp [hnot]
  have hZ_pres : ∀ u v, v (taylorCtrlWire m b K) ≠ u (taylorCtrlWire m b K) →
      inner ℂ (ket v) (OracleCircuit.eval
        (elem1 (oracles := OracleCircuit.sparseOracles sa)
          (gatePhase Real.pi) (taylorCtrlWire m b K)) (ket u)) = 0 := by
    intro u v huv
    rw [elem1_gatePhase_pi_ctrl]
    have hne_uv : v ≠ u := fun h ↦ huv (congrFun h _)
    split_ifs
    · rw [inner_smul_right, ket_inner_ket_eq]; simp [hne_uv]
    · rw [ket_inner_ket_eq]; simp [hne_uv]
  unfold ctrlTaylorSegmentOAA
  exact hdiag_step _ _ (hdiag_step _ _ (hdiag_step _ _ (hdiag_step _ _ (hdiag_step _ _
    hW_pres hR_pres) (hinv_step _ hW_pres)) hR_pres) hW_pres) hZ_pres a b' hne

end Papers.arxiv_2212_13969
