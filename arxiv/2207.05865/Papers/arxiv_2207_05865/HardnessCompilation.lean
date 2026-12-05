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
public import Papers.arxiv_2207_05865.TrainingData
public import Papers.arxiv_2207_05865.CircuitUncompute
public import CslibFrontier.Computability.Circuit.Quantum.Uniform

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Compilation to Explicit Odd-`k`-Forrelation

This module compiles any `Cslib.Quantum` circuit (`m` qubits, gate list `gs`, input `x`) into a
restricted odd-`k`-Forrelation `MultiHotInstance` on `N = m + 3` qubits (`s = m + 1` scratch,
`b = m + 2` Hadamard-toggle) whose Forrelation value `phi` equals `Cslib.Quantum.acceptProb m gs x`
**identically** (`compileCircuitToMultiHot_phi`), providing the unconditional hardness compilation
for both Theorem 1 (`explicitOddKForrelation`) and Theorem 2 (`explicitKForrelation`).
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum
open Matrix Finset BigOperators

/-! ### List-based monomial rows and separator composition law -/

/-- Boolean row `Fin N → Bool` indicating membership in a list of wire indices `ws`. -/
def rowOfList (N : ℕ) (ws : List ℕ) : Fin N → Bool :=
  fun j => ws.any (fun w => decide (w = j.1))

theorem rowOfList_nil (N : ℕ) : rowOfList N [] = zeroBits N := by
  funext j
  simp [rowOfList, zeroBits_apply]

theorem rowOfList_singleton {N : ℕ} (a : Fin N) :
    rowOfList N [a.1] = rowOfFinset {a} := by
  funext j
  simp only [rowOfList, rowOfFinset_apply, List.any_cons, List.any_nil, Bool.or_false,
    mem_singleton, Fin.ext_iff]
  by_cases h : a.1 = j.1 <;> simp [h, eq_comm]

theorem rowOfList_pair {N : ℕ} (a b : Fin N) :
    rowOfList N [a.1, b.1] = rowOfFinset {a, b} := by
  funext j
  simp only [rowOfList, rowOfFinset_apply, List.any_cons, List.any_nil, Bool.or_false,
    mem_insert, mem_singleton, Fin.ext_iff]
  by_cases ha : a.1 = j.1 <;> by_cases hb : b.1 = j.1 <;> simp [ha, hb, eq_comm]

theorem rowOfList_triple {N : ℕ} (a b c : Fin N) :
    rowOfList N [a.1, b.1, c.1] = rowOfFinset {a, b, c} := by
  funext j
  simp only [rowOfList, rowOfFinset_apply, List.any_cons, List.any_nil, Bool.or_false,
    mem_insert, mem_singleton, Fin.ext_iff]
  by_cases ha : a.1 = j.1 <;> by_cases hb : b.1 = j.1 <;> by_cases hc : c.1 = j.1 <;>
    simp [ha, hb, hc, eq_comm]

theorem card_monomialSupport_rowOfList_le {N : ℕ} (ws : List ℕ) :
    (monomialSupport (rowOfList N ws)).card ≤ ws.length := by
  induction ws with
  | nil => simp [rowOfList_nil]
  | cons w ws ih =>
    by_cases hw : w < N
    · have hsub :
          monomialSupport (rowOfList N (w :: ws)) ⊆
            insert ⟨w, hw⟩ (monomialSupport (rowOfList N ws)) := by
        intro j hj
        rw [mem_monomialSupport_iff, rowOfList, List.any_cons, Bool.or_eq_true] at hj
        rw [mem_insert, mem_monomialSupport_iff]
        rcases hj with h1 | h2
        · left; exact Fin.ext (of_decide_eq_true h1).symm
        · right; exact h2
      calc
        (monomialSupport (rowOfList N (w :: ws))).card
            ≤ (insert ⟨w, hw⟩ (monomialSupport (rowOfList N ws))).card :=
              Finset.card_le_card hsub
        _ ≤ (monomialSupport (rowOfList N ws)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ws.length + 1 := Nat.add_le_add_right ih 1
    · have heq : monomialSupport (rowOfList N (w :: ws)) = monomialSupport (rowOfList N ws) := by
        ext j
        simp only [mem_monomialSupport_iff, rowOfList, List.any_cons, Bool.or_eq_true]
        have hne : w ≠ j.1 := fun h => hw (h ▸ j.isLt)
        simp [hne]
      rw [heq]
      exact ih.trans (Nat.le_succ _)

/-- Forrelation unitary associated to a list of monomial wire lists `rows`. -/
noncomputable def forrelationUnitaryRows (N : ℕ) (rows : List (List ℕ)) :
    unitaryGroup (Fin N → Bool) ℂ :=
  forrelationUnitary (fun i : Fin rows.length => monomialBoolFun (rowOfList N (rows.get i)))
    (fun _ => monomialBoolFun_isSignValued _)

theorem forrelationUnitaryRows_append (N : ℕ) (A B : List (List ℕ)) :
    forrelationUnitaryRows N (A ++ B) =
      forrelationUnitaryRows N B * hadamardLayer N * forrelationUnitaryRows N A := by
  unfold forrelationUnitaryRows
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  have hcongr :
      forrelationUnitary (fun i : Fin (A ++ B).length =>
          monomialBoolFun (rowOfList N ((A ++ B).get i)))
        (fun _ => monomialBoolFun_isSignValued _) =
        forrelationUnitary
          (appendFuncs
            (fun i : Fin A.length => monomialBoolFun (rowOfList N (A.get i)))
            (fun i : Fin B.length => monomialBoolFun (rowOfList N (B.get i))))
          (appendFuncs_isSignValued
            (fun _ => monomialBoolFun_isSignValued _)
            (fun _ => monomialBoolFun_isSignValued _)) := by
    refine forrelationUnitary_congr_len hlen _ _ _ _ fun i => ?_
    by_cases hi : i.1 < A.length
    · have hcast : (⟨i.1, hlen ▸ i.isLt⟩ : Fin (A.length + B.length)) =
          Fin.castAdd B.length ⟨i.1, hi⟩ := rfl
      rw [hcast, appendFuncs_left]
      simp [List.getElem_append_left hi]
    · have hcast : (⟨i.1, hlen ▸ i.isLt⟩ : Fin (A.length + B.length)) =
          Fin.natAdd A.length ⟨i.1 - A.length, by omega⟩ := by ext; simp; omega
      rw [hcast, appendFuncs_right]
      simp [List.getElem_append_right (not_lt.mp hi)]
  rw [hcongr, forrelationUnitary_append]

/-- Separator composition law: inserting an empty monomial `[]` (constant `+1` function) between
two blocks `A` and `B` composes their unitaries directly as `U(B) * U(A)`. -/
theorem forrelationUnitaryRows_sep (N : ℕ) (A B : List (List ℕ)) :
    forrelationUnitaryRows N (A ++ [] :: B) =
      forrelationUnitaryRows N B * forrelationUnitaryRows N A := by
  have hsplit : A ++ [] :: B = A ++ ([[]] ++ B) := rfl
  rw [hsplit, forrelationUnitaryRows_append, forrelationUnitaryRows_append]
  have hnil : forrelationUnitaryRows N [[]] = 1 := by
    unfold forrelationUnitaryRows
    have hcongr :
        forrelationUnitary (fun i : Fin ([[]] : List (List ℕ)).length =>
            monomialBoolFun (rowOfList N ([[]].get i)))
          (fun _ => monomialBoolFun_isSignValued _) =
          forrelationUnitary (fun (_ : Fin 1) (_ : Fin N → Bool) => (1 : ℝ))
            (fun _ => isSignValued_const_one) := by
      refine forrelationUnitary_congr_len rfl _ _ _ _ fun i => ?_
      fin_cases i
      funext x
      change monomialBoolFun (rowOfList N []) x = 1
      rw [rowOfList_nil]
      exact monomialBoolFun_zero x
    rw [hcongr, forrelationUnitary_const_ones N 1]
    simp
  rw [hnil, mul_one, mul_assoc (forrelationUnitaryRows N B), hadamardLayer_mul_self, mul_one]

/-! ### Single-gate Forrelation blocks and basis-state identities -/

/-- Action of `singleHadamard N t` on a computational basis ket `|x⟩`. -/
theorem singleHadamard_eval_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    unitaryEquiv (singleHadamard N t) (ket x) =
      ∑ c : Bool,
        (((if x t && c then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ket (Function.update x t c) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [singleHadamard_apply, ket_apply, ite_eq_left rfl, mul_one, Fintype.sum_bool]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Function.eq_update_iff]
    by_cases hagree : ∀ r, r ≠ t → y r = x r
    · rw [ite_eq_left hagree]
      have htrue : (∀ r, ¬r = t → y r = x r) ↔ True := iff_true_intro hagree
      simp only [htrue, and_true]
      cases y t <;> cases x t <;> simp
    · rw [ite_eq_right hagree]
      have hagree' : ¬∀ r, ¬r = t → y r = x r := hagree
      simp [hagree']
  · intro z _ hzx; simp [ket_apply, hzx]
  · intro hx; exact absurd (mem_univ x) hx

/-- Conjugating a diagonal phase unitary `D` (whose sign flips on `x t = true` iff `P x`) by
`singleHadamard N t` yields the controlled-NOT unitary flipping qubit `t` iff `P x`. -/
private theorem singleHadamard_mul_diag_mul_singleHadamard {N : ℕ} (t : Fin N)
    (D : unitaryGroup (Fin N → Bool) ℂ) (P : (Fin N → Bool) → Bool)
    (hD_false : ∀ x, unitaryEquiv D (ket (Function.update x t false)) =
      ket (Function.update x t false))
    (hD_true : ∀ x, unitaryEquiv D (ket (Function.update x t true)) =
      (((if P x then (-1 : ℝ) else 1 : ℝ) : ℂ)) • ket (Function.update x t true))
    (x : Fin N → Bool) :
    unitaryEquiv (singleHadamard N t * D * singleHadamard N t) (ket x) =
      ket (Function.update x t (x t ^^ P x)) := by
  have hstep :
      unitaryEquiv (D * singleHadamard N t) (ket x) =
        unitaryEquiv (singleHadamard N t) (ket (Function.update x t (x t ^^ P x))) := by
    rw [unitaryEquiv_mul, singleHadamard_eval_ket, singleHadamard_eval_ket]
    rw [Fintype.sum_bool, Fintype.sum_bool, map_add, map_smul, map_smul, hD_false x, hD_true x,
      smul_smul, Function.update_self, Function.update_idem, Function.update_idem]
    congr 1
    · congr 1
      cases x t <;> cases P x <;> simp
    · simp only [Bool.and_false]
  rw [mul_assoc, unitaryEquiv_mul, hstep, ← unitaryEquiv_mul, singleHadamard_mul_self,
    unitaryEquiv_one]

/-- Commutation of `swapUnitary N i j` with `singleHadamard N i * singleHadamard N j`. -/
private theorem swapUnitary_mul_hadamard_pair {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    swapUnitary N i j * singleHadamard N i * singleHadamard N j =
      singleHadamard N i * singleHadamard N j * swapUnitary N i j := by
  apply unitary_eq_of_eval_ket
  intro x
  have hcomm_one : ∀ a b : Fin N,
      swapUnitary N a b * singleHadamard N a = singleHadamard N b * swapUnitary N a b := by
    intro a b
    apply unitary_eq_of_eval_ket
    intro z
    rw [unitaryEquiv_mul, unitaryEquiv_mul, singleHadamard_eval_ket, swapUnitary_eval_ket,
      singleHadamard_eval_ket, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_smul, swapUnitary_eval_ket, wireSwapPerm_apply, Equiv.swap_apply_right]
    congr 2
    funext r
    rw [wireSwapPerm_apply, Function.update_apply, Function.update_apply]
    by_cases hrb : r = b
    · subst hrb; simp [Equiv.swap_apply_right]
    · by_cases hra : r = a
      · have hba : b ≠ a := Ne.symm (hra ▸ hrb)
        rw [hra, Equiv.swap_apply_left, ite_eq_right hba, ite_eq_right hba.symm,
          wireSwapPerm_apply, Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_of_ne_of_ne hra hrb, hrb, hra, wireSwapPerm_apply]
  calc
    unitaryEquiv (swapUnitary N i j * singleHadamard N i * singleHadamard N j) (ket x)
        = unitaryEquiv (singleHadamard N j * (swapUnitary N i j * singleHadamard N j)) (ket x) := by
          rw [hcomm_one i j, mul_assoc]
    _ = unitaryEquiv (singleHadamard N j * (singleHadamard N i * swapUnitary N i j)) (ket x) := by
          have hswap_symm : swapUnitary N i j = swapUnitary N j i := by
            apply unitary_eq_of_eval_ket; intro z
            rw [swapUnitary_eval_ket, swapUnitary_eval_ket]
            congr 1; funext r; simp [wireSwapPerm_apply, Equiv.swap_comm]
          rw [hswap_symm, hcomm_one j i]
    _ = unitaryEquiv (singleHadamard N i * singleHadamard N j * swapUnitary N i j) (ket x) := by
          rw [← mul_assoc, singleHadamard_comm N hij.symm]

/-- Degree-3 identity prefix `[[0, 1, 2], [], [0, 1, 2]]` (3 monomials, unitary `I`). -/
def idPrefixRows : List (List ℕ) :=
  [[0, 1, 2], [], [0, 1, 2]]

theorem forrelationUnitaryRows_idPrefix {N : ℕ} (hN : 3 ≤ N) :
    forrelationUnitaryRows N idPrefixRows = 1 := by
  unfold forrelationUnitaryRows idPrefixRows
  rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
    forrelationUnitary_zero]
  have hd0 :
      diagPhaseUnitary (monomialBoolFun (rowOfList N [0, 1, 2]))
          (monomialBoolFun_isSignValued _) =
        diagCCZ N ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [diagCCZ_eq]; congr 1
    exact congrArg monomialBoolFun
      (rowOfList_triple (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ ⟨2, by omega⟩)
  have hd1 :
      diagPhaseUnitary (monomialBoolFun (rowOfList N [])) (monomialBoolFun_isSignValued _) = 1 := by
    rw [← diagPhaseUnitary_const_one (n := N)]
    congr 1; funext x; rw [rowOfList_nil]; exact monomialBoolFun_zero x
  change hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [0, 1, 2])) _ *
    (hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [])) _ *
      (hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [0, 1, 2])) _ *
        hadamardLayer N)) = 1
  rw [hd0, hd1]
  simp only [mul_assoc, mul_one]
  rw [← mul_assoc (hadamardLayer N) (hadamardLayer N), hadamardLayer_mul_self, one_mul,
    ← mul_assoc (diagCCZ N _ _ _) (diagCCZ N _ _ _), diagCCZ_mul_self, one_mul,
    hadamardLayer_mul_self]

/-- Single-qubit NOT block `[[t]]` (1 monomial, unitary `X_t`). -/
def notBlockRows (t : ℕ) : List (List ℕ) :=
  [[t]]

theorem forrelationUnitaryRows_notBlock {N : ℕ} (t : Fin N) :
    forrelationUnitaryRows N (notBlockRows t.1) = pauliXUnitary N t := by
  unfold forrelationUnitaryRows notBlockRows
  rw [forrelationUnitary_succ, forrelationUnitary_zero]
  have hd :
      diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1])) (monomialBoolFun_isSignValued _) =
        diagZ N t := by
    rw [diagZ_eq]; congr 1; exact congrArg monomialBoolFun (rowOfList_singleton t)
  change hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1])) _ *
    hadamardLayer N = pauliXUnitary N t
  rw [hd, hadamardLayer_mul_diagZ_mul_hadamardLayer]

/-- Three-monomial SWAP–Hadamard block `[[t, s], [t, s], [t, s]]` producing `SWAP_{t,s} H_t H_s`. -/
private def cz3BlockRows (t s : ℕ) : List (List ℕ) :=
  [[t, s], [t, s], [t, s]]

private theorem forrelationUnitaryRows_cz3Block {N : ℕ} {t s : Fin N} (hts : t ≠ s) :
    forrelationUnitaryRows N (cz3BlockRows t.1 s.1) =
      swapUnitary N t s * singleHadamard N t * singleHadamard N s := by
  unfold forrelationUnitaryRows cz3BlockRows
  rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
    forrelationUnitary_zero]
  have hd :
      diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1, s.1]))
          (monomialBoolFun_isSignValued _) =
        diagCZ N t s := by
    rw [diagCZ_eq]; congr 1; exact congrArg monomialBoolFun (rowOfList_pair t s)
  change hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1, s.1])) _ *
    (hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1, s.1])) _ *
      (hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [t.1, s.1])) _ *
        hadamardLayer N)) = _
  rw [hd]
  simpa [mul_assoc] using hadamard_cz_gadget_eq_swap_hadamard hts

/-- Seven-monomial `CNOT(c → t)` block using scratch qubit `s`. -/
def cnotBlockRows (s c t : ℕ) : List (List ℕ) :=
  [[t, s], [t, s], [t, s], [c, s], [t, s], [t, s], [t, s]]

theorem forrelationUnitaryRows_cnotBlock_eval_ket {N : ℕ} {s c t : Fin N}
    (hct : c ≠ t) (hcs : c ≠ s) (hts : t ≠ s) (x : Fin N → Bool) :
    unitaryEquiv (forrelationUnitaryRows N (cnotBlockRows s.1 c.1 t.1)) (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  have hsplit :
      cnotBlockRows s.1 c.1 t.1 = cz3BlockRows t.1 s.1 ++ ([[c.1, s.1]] ++ cz3BlockRows t.1 s.1) :=
    rfl
  have hsingle :
      forrelationUnitaryRows N [[c.1, s.1]] = hadamardLayer N * diagCZ N c s * hadamardLayer N := by
    unfold forrelationUnitaryRows
    rw [forrelationUnitary_succ, forrelationUnitary_zero]
    have hd :
        diagPhaseUnitary (monomialBoolFun (rowOfList N [c.1, s.1]))
            (monomialBoolFun_isSignValued _) =
          diagCZ N c s := by
      rw [diagCZ_eq]; congr 1; exact congrArg monomialBoolFun (rowOfList_pair c s)
    change hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [c.1, s.1])) _ *
      hadamardLayer N = _
    rw [hd]
  set G := swapUnitary N t s * singleHadamard N t * singleHadamard N s
  have hU : forrelationUnitaryRows N (cnotBlockRows s.1 c.1 t.1) = G * diagCZ N c s * G := by
    rw [hsplit, forrelationUnitaryRows_append, forrelationUnitaryRows_append,
      forrelationUnitaryRows_cz3Block hts, hsingle]
    simp only [mul_assoc]
    rw [← mul_assoc (hadamardLayer N) (hadamardLayer N), hadamardLayer_mul_self, one_mul,
      ← mul_assoc (hadamardLayer N) (hadamardLayer N), hadamardLayer_mul_self, one_mul]
    simp only [G, mul_assoc]
  have hconj_swap : swapUnitary N t s * diagCZ N c s * swapUnitary N t s = diagCZ N c t := by
    apply unitary_eq_of_eval_ket
    intro z
    rw [unitaryEquiv_mul, unitaryEquiv_mul, swapUnitary_eval_ket, diagCZ_eval_ket, map_smul,
      swapUnitary_eval_ket, wireSwapPerm_involutive, diagCZ_eval_ket]
    have hzc : wireSwapPerm t s z c = z c := by
      rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hct hcs]
    have hzs : wireSwapPerm t s z s = z t := by
      rw [wireSwapPerm_apply, Equiv.swap_apply_right]
    rw [hzc, hzs]
  have hcomm_hs : singleHadamard N s * diagCZ N c t = diagCZ N c t * singleHadamard N s := by
    apply unitary_eq_of_eval_ket
    intro z
    rw [unitaryEquiv_mul, unitaryEquiv_mul, diagCZ_eval_ket, map_smul, singleHadamard_eval_ket,
      map_sum, Finset.smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, diagCZ_eval_ket, smul_smul, smul_smul,
      Function.update_of_ne hcs, Function.update_of_ne hts, mul_comm]
  have hGeq : G * diagCZ N c s * G = singleHadamard N t * diagCZ N c t * singleHadamard N t := by
    have hG2 : G = singleHadamard N t * singleHadamard N s * swapUnitary N t s :=
      swapUnitary_mul_hadamard_pair hts
    have hstep1 :
        G * diagCZ N c s * G =
          (singleHadamard N t * singleHadamard N s * swapUnitary N t s) * diagCZ N c s *
            (swapUnitary N t s * singleHadamard N t * singleHadamard N s) :=
      congrArg (fun u => u * diagCZ N c s * G) hG2
    calc
      G * diagCZ N c s * G
          = (singleHadamard N t * singleHadamard N s * swapUnitary N t s) * diagCZ N c s *
              (swapUnitary N t s * singleHadamard N t * singleHadamard N s) := hstep1
      _ = singleHadamard N t * singleHadamard N s *
            (swapUnitary N t s * diagCZ N c s * swapUnitary N t s) *
            singleHadamard N t * singleHadamard N s := by simp [mul_assoc]
      _ = singleHadamard N t * (singleHadamard N s * diagCZ N c t) *
            singleHadamard N t * singleHadamard N s := by rw [hconj_swap]; simp [mul_assoc]
      _ = singleHadamard N t * diagCZ N c t *
            (singleHadamard N s * singleHadamard N t) * singleHadamard N s := by
            rw [hcomm_hs]; simp [mul_assoc]
      _ = singleHadamard N t * diagCZ N c t * singleHadamard N t *
            (singleHadamard N s * singleHadamard N s) := by
            rw [singleHadamard_comm N hts.symm]; simp [mul_assoc]
      _ = singleHadamard N t * diagCZ N c t * singleHadamard N t := by
            rw [singleHadamard_mul_self, mul_one]
  rw [hU, hGeq]
  exact singleHadamard_mul_diag_mul_singleHadamard t (diagCZ N c t) (fun z => z c)
    (fun z => by rw [diagCZ_eval_ket]; simp [Function.update_self])
    (fun z => by
      rw [diagCZ_eval_ket, Function.update_of_ne hct, Function.update_self, Bool.and_true])
    x

/-- Seven-monomial `Toffoli(c₁, c₂ → t)` block using scratch qubit `s`. -/
def toffoliBlockRows (s c₁ c₂ t : ℕ) : List (List ℕ) :=
  [[t, s], [t, s], [t, s], [c₁, c₂, s], [t, s], [t, s], [t, s]]

theorem forrelationUnitaryRows_toffoliBlock_eval_ket {N : ℕ} {s c₁ c₂ t : Fin N}
    (hc1t : c₁ ≠ t) (hc2t : c₂ ≠ t) (hc1s : c₁ ≠ s) (hc2s : c₂ ≠ s) (hts : t ≠ s)
    (x : Fin N → Bool) :
    unitaryEquiv (forrelationUnitaryRows N (toffoliBlockRows s.1 c₁.1 c₂.1 t.1)) (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  have hsplit :
      toffoliBlockRows s.1 c₁.1 c₂.1 t.1 =
        cz3BlockRows t.1 s.1 ++ ([[c₁.1, c₂.1, s.1]] ++ cz3BlockRows t.1 s.1) :=
    rfl
  have hsingle :
      forrelationUnitaryRows N [[c₁.1, c₂.1, s.1]] =
        hadamardLayer N * diagCCZ N c₁ c₂ s * hadamardLayer N := by
    unfold forrelationUnitaryRows
    rw [forrelationUnitary_succ, forrelationUnitary_zero]
    have hd :
        diagPhaseUnitary (monomialBoolFun (rowOfList N [c₁.1, c₂.1, s.1]))
            (monomialBoolFun_isSignValued _) =
          diagCCZ N c₁ c₂ s := by
      rw [diagCCZ_eq]; congr 1; exact congrArg monomialBoolFun (rowOfList_triple c₁ c₂ s)
    change hadamardLayer N * diagPhaseUnitary (monomialBoolFun (rowOfList N [c₁.1, c₂.1, s.1])) _ *
      hadamardLayer N = _
    rw [hd]
  set G := swapUnitary N t s * singleHadamard N t * singleHadamard N s
  have hU : forrelationUnitaryRows N (toffoliBlockRows s.1 c₁.1 c₂.1 t.1) =
      G * diagCCZ N c₁ c₂ s * G := by
    rw [hsplit, forrelationUnitaryRows_append, forrelationUnitaryRows_append,
      forrelationUnitaryRows_cz3Block hts, hsingle]
    simp only [mul_assoc]
    rw [← mul_assoc (hadamardLayer N) (hadamardLayer N), hadamardLayer_mul_self, one_mul,
      ← mul_assoc (hadamardLayer N) (hadamardLayer N), hadamardLayer_mul_self, one_mul]
    simp only [G, mul_assoc]
  have hconj_swap :
      swapUnitary N t s * diagCCZ N c₁ c₂ s * swapUnitary N t s = diagCCZ N c₁ c₂ t := by
    apply unitary_eq_of_eval_ket
    intro z
    rw [unitaryEquiv_mul, unitaryEquiv_mul, swapUnitary_eval_ket, diagCCZ_eval_ket, map_smul,
      swapUnitary_eval_ket, wireSwapPerm_involutive, diagCCZ_eval_ket]
    have hz1 : wireSwapPerm t s z c₁ = z c₁ := by
      rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hc1t hc1s]
    have hz2 : wireSwapPerm t s z c₂ = z c₂ := by
      rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hc2t hc2s]
    have hzs : wireSwapPerm t s z s = z t := by
      rw [wireSwapPerm_apply, Equiv.swap_apply_right]
    rw [hz1, hz2, hzs]
  have hcomm_hs :
      singleHadamard N s * diagCCZ N c₁ c₂ t = diagCCZ N c₁ c₂ t * singleHadamard N s := by
    apply unitary_eq_of_eval_ket
    intro z
    rw [unitaryEquiv_mul, unitaryEquiv_mul, diagCCZ_eval_ket, map_smul, singleHadamard_eval_ket,
      map_sum, Finset.smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, diagCCZ_eval_ket, smul_smul, smul_smul,
      Function.update_of_ne hc1s, Function.update_of_ne hc2s, Function.update_of_ne hts, mul_comm]
  have hGeq :
      G * diagCCZ N c₁ c₂ s * G = singleHadamard N t * diagCCZ N c₁ c₂ t * singleHadamard N t := by
    have hG2 : G = singleHadamard N t * singleHadamard N s * swapUnitary N t s :=
      swapUnitary_mul_hadamard_pair hts
    have hstep1 :
        G * diagCCZ N c₁ c₂ s * G =
          (singleHadamard N t * singleHadamard N s * swapUnitary N t s) * diagCCZ N c₁ c₂ s *
            (swapUnitary N t s * singleHadamard N t * singleHadamard N s) :=
      congrArg (fun u => u * diagCCZ N c₁ c₂ s * G) hG2
    calc
      G * diagCCZ N c₁ c₂ s * G
          = (singleHadamard N t * singleHadamard N s * swapUnitary N t s) * diagCCZ N c₁ c₂ s *
              (swapUnitary N t s * singleHadamard N t * singleHadamard N s) := hstep1
      _ = singleHadamard N t * singleHadamard N s *
            (swapUnitary N t s * diagCCZ N c₁ c₂ s * swapUnitary N t s) *
            singleHadamard N t * singleHadamard N s := by simp [mul_assoc]
      _ = singleHadamard N t * (singleHadamard N s * diagCCZ N c₁ c₂ t) *
            singleHadamard N t * singleHadamard N s := by rw [hconj_swap]; simp [mul_assoc]
      _ = singleHadamard N t * diagCCZ N c₁ c₂ t *
            (singleHadamard N s * singleHadamard N t) * singleHadamard N s := by
            rw [hcomm_hs]; simp [mul_assoc]
      _ = singleHadamard N t * diagCCZ N c₁ c₂ t * singleHadamard N t *
            (singleHadamard N s * singleHadamard N s) := by
            rw [singleHadamard_comm N hts.symm]; simp [mul_assoc]
      _ = singleHadamard N t * diagCCZ N c₁ c₂ t * singleHadamard N t := by
            rw [singleHadamard_mul_self, mul_one]
  rw [hU, hGeq]
  exact singleHadamard_mul_diag_mul_singleHadamard t (diagCCZ N c₁ c₂ t) (fun z => z c₁ && z c₂)
    (fun z => by rw [diagCCZ_eval_ket]; simp [Function.update_self])
    (fun z => by
      rw [diagCCZ_eval_ket, Function.update_of_ne hc1t, Function.update_of_ne hc2t,
        Function.update_self, Bool.and_true])
    x

/-- Twenty-seven-monomial `Hadamard t` block producing `H_t * H_b` using scratch `s` and toggle
qubit `b`. -/
def hadamardBlockRows (s b t : ℕ) : List (List ℕ) :=
  [[t, b], [t, b], [t, b]] ++
    ([] :: cnotBlockRows s t b) ++
    ([] :: cnotBlockRows s b t) ++
    ([] :: cnotBlockRows s t b)

theorem forrelationUnitaryRows_hadamardBlock {N : ℕ} {s b t : Fin N}
    (hts : t ≠ s) (hbs : b ≠ s) (htb : t ≠ b) :
    forrelationUnitaryRows N (hadamardBlockRows s.1 b.1 t.1) =
      singleHadamard N t * singleHadamard N b := by
  unfold hadamardBlockRows
  rw [forrelationUnitaryRows_sep, forrelationUnitaryRows_sep, forrelationUnitaryRows_sep]
  have hcz :
      forrelationUnitaryRows N [[t.1, b.1], [t.1, b.1], [t.1, b.1]] =
        swapUnitary N t b * singleHadamard N t * singleHadamard N b :=
    forrelationUnitaryRows_cz3Block htb
  have hswap :
      forrelationUnitaryRows N (cnotBlockRows s.1 t.1 b.1) *
          forrelationUnitaryRows N (cnotBlockRows s.1 b.1 t.1) *
          forrelationUnitaryRows N (cnotBlockRows s.1 t.1 b.1) =
        swapUnitary N t b := by
    apply unitary_eq_of_eval_ket
    intro x
    rw [unitaryEquiv_mul, unitaryEquiv_mul,
      forrelationUnitaryRows_cnotBlock_eval_ket htb hts hbs,
      forrelationUnitaryRows_cnotBlock_eval_ket htb.symm hbs hts,
      forrelationUnitaryRows_cnotBlock_eval_ket htb hts hbs,
      swapUnitary_eval_ket]
    congr 1
    funext r
    simp only [Function.update_apply, wireSwapPerm_apply]
    by_cases hrb : r = b
    · rw [hrb]
      simp only [↓reduceIte, htb, htb.symm, Equiv.swap_apply_right]
      cases x t <;> cases x b <;> rfl
    · by_cases hrt : r = t
      · rw [hrt]
        simp only [htb, ↓reduceIte, Equiv.swap_apply_left]
        cases x t <;> cases x b <;> rfl
      · simp [hrb, hrt, Equiv.swap_apply_of_ne_of_ne hrt hrb]
  rw [hcz, ← mul_assoc (forrelationUnitaryRows N (cnotBlockRows s.1 t.1 b.1)),
    ← mul_assoc (forrelationUnitaryRows N (cnotBlockRows s.1 t.1 b.1) * _), hswap,
    ← mul_assoc, ← mul_assoc, swapUnitary_mul_self, one_mul]

/-! ### Full gate-list compilation to odd-`k`-Forrelation (`N = m + 3`) -/

/-- Compile a single gate code on `m + 1` qubits into an odd-length list of degree-`≤ 3` monomials
on `N = m + 3` qubits (`s = m + 1`, `b = m + 2`). -/
def compileGateRows (m : ℕ) : GateCode → List (List ℕ)
  | (true, t, []) => hadamardBlockRows (m + 1) (m + 2) t
  | (false, t, []) => notBlockRows t
  | (false, t, [c]) => cnotBlockRows (m + 1) c t
  | (false, t, [c₁, c₂]) => toffoliBlockRows (m + 1) c₁ c₂ t
  | _ => [[]]

theorem odd_length_compileGateRows (m : ℕ) (g : GateCode) :
    Odd (compileGateRows m g).length := by
  match g with
  | (true, t, []) => exact ⟨13, rfl⟩
  | (true, _, _ :: _) => exact ⟨0, rfl⟩
  | (false, t, []) => exact ⟨0, rfl⟩
  | (false, t, [c]) => exact ⟨3, rfl⟩
  | (false, t, [c₁, c₂]) => exact ⟨3, rfl⟩
  | (false, _, _ :: _ :: _ :: _) => exact ⟨0, rfl⟩

theorem row_length_le_three_compileGateRows (m : ℕ) (g : GateCode) :
    ∀ row ∈ compileGateRows m g, row.length ≤ 3 := by
  match g with
  | (true, t, []) =>
    intro row hrow
    simp only [compileGateRows, hadamardBlockRows, cnotBlockRows, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrow
    rcases hrow with (((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  | (true, _, _ :: _) =>
    intro row hrow
    simp only [compileGateRows, List.mem_singleton] at hrow
    subst hrow; decide
  | (false, t, []) =>
    intro row hrow
    simp only [compileGateRows, notBlockRows, List.mem_singleton] at hrow
    subst hrow; simp
  | (false, t, [c]) =>
    intro row hrow
    simp only [compileGateRows, cnotBlockRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | (false, t, [c₁, c₂]) =>
    intro row hrow
    simp only [compileGateRows, toffoliBlockRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | (false, _, _ :: _ :: _ :: _) =>
    intro row hrow
    simp only [compileGateRows, List.mem_singleton] at hrow
    subst hrow; decide

private theorem compileGateRows_unitary {m : ℕ} {g : GateCode} (hg : GateCode.WellFormed (m + 1) g)
    {pg : PlacedGate (m + 3)} (hpg : GateCode.toPlacedGate? (m + 3) g = some pg) :
    forrelationUnitaryRows (m + 3) (compileGateRows m g) =
      pg.matrix * (if g.1 then singleHadamard (m + 3) ⟨m + 2, by omega⟩ else 1) := by
  match g, hg, hpg with
  | (true, t, []), hg, hpg =>
    have ht : t < m + 1 := hg.1
    have ht3 : t < m + 3 := by omega
    have hpg_eq : pg.matrix = singleHadamard (m + 3) ⟨t, ht3⟩ := by
      apply unitary_eq_of_eval_ket
      intro x
      change pg.eval (ket x) = _
      rw [GateCode.eval_toPlacedGate_hadamard_ket hpg ht3 x, singleHadamard_eval_ket]
      refine sum_congr rfl fun c _ => ?_
      congr 1
      cases x ⟨t, ht3⟩ && c <;> simp
    rw [compileGateRows, forrelationUnitaryRows_hadamardBlock (s := ⟨m + 1, by omega⟩)
      (b := ⟨m + 2, by omega⟩) (t := ⟨t, ht3⟩) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega), hpg_eq]
    simp
  | (true, _, _ :: _), hg, _ => exact absurd hg.2 (by simp)
  | (false, t, []), hg, hpg =>
    have ht : t < m + 1 := hg.2.2 t (List.mem_cons_self ..)
    have ht3 : t < m + 3 := by omega
    have hpg_eq : pg.matrix = pauliXUnitary (m + 3) ⟨t, ht3⟩ := by
      apply unitary_eq_of_eval_ket
      intro x
      change pg.eval (ket x) = _
      rw [GateCode.eval_toPlacedGate_ket hpg ht3 x, pauliXUnitary_eval_ket]
      simp
    rw [compileGateRows, forrelationUnitaryRows_notBlock ⟨t, ht3⟩, hpg_eq]
    simp
  | (false, t, [c]), hg, hpg =>
    have ht : t < m + 1 := hg.2.2 t (by simp)
    have hc : c < m + 1 := hg.2.2 c (by simp)
    have htc : t ≠ c := by simpa using hg.2.1
    have ht3 : t < m + 3 := by omega
    have hc3 : c < m + 3 := by omega
    rw [compileGateRows]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    apply unitary_eq_of_eval_ket
    intro x
    change _ = pg.eval (ket x)
    rw [forrelationUnitaryRows_cnotBlock_eval_ket (s := ⟨m + 1, by omega⟩) (c := ⟨c, hc3⟩)
      (t := ⟨t, ht3⟩) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega), GateCode.eval_toPlacedGate_ket hpg ht3 x]
    have hrc : (List.ofFn x).getD c false = x ⟨c, hc3⟩ := readBit_of_lt x hc3
    rw [List.all_cons, List.all_nil, Bool.and_true, hrc]
  | (false, t, [c₁, c₂]), hg, hpg =>
    have ht : t < m + 1 := hg.2.2 t (by simp)
    have hc1 : c₁ < m + 1 := hg.2.2 c₁ (by simp)
    have hc2 : c₂ < m + 1 := hg.2.2 c₂ (by simp)
    have hnd := hg.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have ht3 : t < m + 3 := by omega
    have hc13 : c₁ < m + 3 := by omega
    have hc23 : c₂ < m + 3 := by omega
    rw [compileGateRows]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    apply unitary_eq_of_eval_ket
    intro x
    change _ = pg.eval (ket x)
    rw [forrelationUnitaryRows_toffoliBlock_eval_ket (s := ⟨m + 1, by omega⟩) (c₁ := ⟨c₁, hc13⟩)
      (c₂ := ⟨c₂, hc23⟩) (t := ⟨t, ht3⟩) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
      GateCode.eval_toPlacedGate_ket hpg ht3 x]
    have hrc1 : (List.ofFn x).getD c₁ false = x ⟨c₁, hc13⟩ := readBit_of_lt x hc13
    have hrc2 : (List.ofFn x).getD c₂ false = x ⟨c₂, hc23⟩ := readBit_of_lt x hc23
    rw [List.all_cons, List.all_cons, List.all_nil, Bool.and_true, hrc1, hrc2]
  | (false, _, _ :: _ :: _ :: _), hg, _ =>
    have := hg.1; simp at this

private theorem comm_singleHadamard_toggle {m : ℕ} {g : GateCode}
    (hg : GateCode.WellFormed (m + 1) g) {pg : PlacedGate (m + 3)}
    (hpg : GateCode.toPlacedGate? (m + 3) g = some pg) :
    pg.matrix * singleHadamard (m + 3) ⟨m + 2, by omega⟩ =
      singleHadamard (m + 3) ⟨m + 2, by omega⟩ * pg.matrix := by
  match g, hg, hpg with
  | (true, t, []), hg, hpg =>
    have ht : t < m + 1 := hg.1
    have ht3 : t < m + 3 := by omega
    have hpg_eq : pg.matrix = singleHadamard (m + 3) ⟨t, ht3⟩ := by
      apply unitary_eq_of_eval_ket; intro x
      change pg.eval (ket x) = _
      rw [GateCode.eval_toPlacedGate_hadamard_ket hpg ht3 x, singleHadamard_eval_ket]
      refine sum_congr rfl fun c _ => ?_; congr 1; cases x ⟨t, ht3⟩ && c <;> simp
    rw [hpg_eq, singleHadamard_comm (m + 3) (by simp [Fin.ext_iff]; omega)]
  | (true, _, _ :: _), hg, _ => exact absurd hg.2 (by simp)
  | (false, t, cs), hg, hpg =>
    have ht : t < m + 1 := hg.2.2 t (List.mem_cons_self ..)
    have ht3 : t < m + 3 := by omega
    have hcs : ∀ c ∈ cs, c < m + 1 := fun c hc => hg.2.2 c (List.mem_cons_of_mem _ hc)
    apply unitary_eq_of_eval_ket
    intro x
    rw [unitaryEquiv_mul, unitaryEquiv_mul]
    change pg.eval (unitaryEquiv (singleHadamard (m + 3) ⟨m + 2, by omega⟩) (ket x)) =
      unitaryEquiv (singleHadamard (m + 3) ⟨m + 2, by omega⟩) (pg.eval (ket x))
    rw [singleHadamard_eval_ket, map_sum, GateCode.eval_toPlacedGate_ket hpg ht3 x,
      singleHadamard_eval_ket]
    have htb : (⟨t, ht3⟩ : Fin (m + 3)) ≠ ⟨m + 2, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hupd_eq : ∀ (l : List ℕ), (∀ c ∈ l, c < m + 1) → ∀ b : Bool,
        l.all (fun c => (List.ofFn (Function.update x ⟨m + 2, by omega⟩ b)).getD c false) =
          l.all (fun c => (List.ofFn x).getD c false) := by
      intro l hl b
      induction l with
      | nil => rfl
      | cons c cs' ih =>
        have hc : c < m + 1 := hl c (List.mem_cons_self ..)
        have hc3 : c < m + 3 := by omega
        have hrc1 : (List.ofFn (Function.update x ⟨m + 2, by omega⟩ b)).getD c false =
            (Function.update x ⟨m + 2, by omega⟩ b) ⟨c, hc3⟩ := readBit_of_lt _ hc3
        have hrc2 : (List.ofFn x).getD c false = x ⟨c, hc3⟩ := readBit_of_lt _ hc3
        have hcb : (⟨c, hc3⟩ : Fin (m + 3)) ≠ ⟨m + 2, by omega⟩ := by simp [Fin.ext_iff]; omega
        rw [List.all_cons, List.all_cons, hrc1, hrc2, Function.update_of_ne hcb,
          ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, GateCode.eval_toPlacedGate_ket hpg ht3, hupd_eq cs hcs b,
      Function.update_of_ne htb, Function.update_of_ne htb.symm, Function.update_comm htb]

/-- Compile a gate list `gs` on `m + 1` qubits into an odd-length list of degree-`≤ 3` monomial
wire lists on `N = m + 3` qubits, prefixed by `idPrefixRows`. -/
def compileCircuitRows (m : ℕ) (gs : List GateCode) : List (List ℕ) :=
  idPrefixRows ++ gs.flatMap (fun g => [] :: compileGateRows m g)

theorem odd_length_compileCircuitRows (m : ℕ) (gs : List GateCode) :
    Odd (compileCircuitRows m gs).length := by
  unfold compileCircuitRows
  rw [List.length_append]
  have hpref : Odd idPrefixRows.length := ⟨1, rfl⟩
  have hflat : Even (gs.flatMap (fun g => [] :: compileGateRows m g)).length := by
    induction gs with
    | nil => exact ⟨0, rfl⟩
    | cons g gs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      obtain ⟨r, hr⟩ := odd_length_compileGateRows m g
      obtain ⟨q, hq⟩ := ih
      exact ⟨r + 1 + q, by omega⟩
  obtain ⟨a, ha⟩ := hpref
  obtain ⟨b, hb⟩ := hflat
  exact ⟨a + b, by omega⟩

theorem three_le_length_compileCircuitRows (m : ℕ) (gs : List GateCode) :
    3 ≤ (compileCircuitRows m gs).length := by
  unfold compileCircuitRows
  rw [List.length_append]
  have : idPrefixRows.length = 3 := rfl
  omega

theorem row_length_le_three_compileCircuitRows (m : ℕ) (gs : List GateCode) :
    ∀ row ∈ compileCircuitRows m gs, row.length ≤ 3 := by
  intro row hrow
  unfold compileCircuitRows at hrow
  rcases List.mem_append.mp hrow with h1 | h2
  · simp only [idPrefixRows, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> decide
  · rcases List.mem_flatMap.mp h2 with ⟨g, _, hrowg⟩
    rcases List.mem_cons.mp hrowg with rfl | hrowg'
    · decide
    · exact row_length_le_three_compileGateRows m g row hrowg'

/-- **Compiled circuit unitary identity**: for any well-formed gate list `gs` on `m + 1` qubits,
`forrelationUnitaryRows (m + 3) (compileCircuitRows m gs)` equals the `(m + 3)`-qubit circuit
unitary times `H_b^{hadamardCount gs}` on the toggle qubit `b = m + 2`. -/
theorem forrelationUnitaryRows_compileCircuitRows {m : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed (m + 1) g) :
    forrelationUnitaryRows (m + 3) (compileCircuitRows m gs) =
      Circuit.matrix (Circuit.ofCodes (m + 3) gs) *
        (singleHadamard (m + 3) ⟨m + 2, by omega⟩) ^ (hadamardCount gs) := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp only [compileCircuitRows, List.flatMap_nil, List.append_nil, Circuit.ofCodes_nil,
      Circuit.matrix_nil, hadamardCount_nil, pow_zero, mul_one]
    exact forrelationUnitaryRows_idPrefix (by omega)
  | append_singleton gs g ih =>
    have hgs' : ∀ g' ∈ gs, GateCode.WellFormed (m + 1) g' :=
      fun g' hg' => hgs g' (List.mem_append_left _ hg')
    have hg : GateCode.WellFormed (m + 1) g :=
      hgs g (List.mem_append_right _ (List.mem_singleton_self g))
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
      (GateCode.isSome_toPlacedGate?_iff.mpr (wellFormed_mono (by omega : m + 1 ≤ m + 3) hg))
    have hrows :
        compileCircuitRows m (gs ++ [g]) =
          compileCircuitRows m gs ++ [] :: compileGateRows m g := by
      unfold compileCircuitRows
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [hrows, forrelationUnitaryRows_sep, ih hgs', compileGateRows_unitary hg hpg,
      Circuit.ofCodes_append, Circuit.matrix_append, hadamardCount_append]
    have hsingle_ofCodes :
        Circuit.matrix (Circuit.ofCodes (m + 3) [g]) = pg.matrix := by
      simp [Circuit.ofCodes, hpg]
    rw [hsingle_ofCodes]
    have h1 :
        Circuit.matrix (Circuit.ofCodes (m + 3) gs) *
            singleHadamard (m + 3) ⟨m + 2, by omega⟩ =
          singleHadamard (m + 3) ⟨m + 2, by omega⟩ *
            Circuit.matrix (Circuit.ofCodes (m + 3) gs) := by
      have hcomm_list : ∀ (l : List GateCode), (∀ g' ∈ l, GateCode.WellFormed (m + 1) g') →
          Circuit.matrix (Circuit.ofCodes (m + 3) l) *
              singleHadamard (m + 3) ⟨m + 2, by omega⟩ =
            singleHadamard (m + 3) ⟨m + 2, by omega⟩ *
              Circuit.matrix (Circuit.ofCodes (m + 3) l) := by
        intro l hl
        induction l with
        | nil => simp [Circuit.ofCodes]
        | cons g₀ gs₀ ih₀ =>
          have hg₀ := hl g₀ (List.mem_cons_self ..)
          have hgs₀ : ∀ g' ∈ gs₀, GateCode.WellFormed (m + 1) g' :=
            fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
          obtain ⟨pg₀, hpg₀⟩ := Option.isSome_iff_exists.mp
            (GateCode.isSome_toPlacedGate?_iff.mpr
              (wellFormed_mono (show m + 1 ≤ m + 3 by omega) hg₀))
          have hcons :
              Circuit.ofCodes (m + 3) (g₀ :: gs₀) = pg₀ :: Circuit.ofCodes (m + 3) gs₀ := by
            simp [Circuit.ofCodes, hpg₀]
          rw [hcons, Circuit.matrix_cons, mul_assoc, comm_singleHadamard_toggle hg₀ hpg₀,
            ← mul_assoc, ih₀ hgs₀, mul_assoc]
      exact hcomm_list gs hgs'
    have hhc_g : hadamardCount [g] = if g.1 then 1 else 0 := by
      rw [hadamardCount_cons, hadamardCount_nil, Nat.add_zero]
    rw [hhc_g]
    cases hg1 : g.1
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Nat.add_zero, mul_assoc]
    · simp only [↓reduceIte, pow_add, pow_one]
      calc
        pg.matrix * singleHadamard (m + 3) ⟨m + 2, by omega⟩ *
            (Circuit.matrix (Circuit.ofCodes (m + 3) gs) *
              singleHadamard (m + 3) ⟨m + 2, by omega⟩ ^ hadamardCount gs)
            = pg.matrix * (singleHadamard (m + 3) ⟨m + 2, by omega⟩ *
                Circuit.matrix (Circuit.ofCodes (m + 3) gs)) *
                singleHadamard (m + 3) ⟨m + 2, by omega⟩ ^ hadamardCount gs := by
              simp [mul_assoc]
        _ = pg.matrix * (Circuit.matrix (Circuit.ofCodes (m + 3) gs) *
                singleHadamard (m + 3) ⟨m + 2, by omega⟩) *
                singleHadamard (m + 3) ⟨m + 2, by omega⟩ ^ hadamardCount gs := by
              rw [h1]
        _ = pg.matrix * Circuit.matrix (Circuit.ofCodes (m + 3) gs) *
              (singleHadamard (m + 3) ⟨m + 2, by omega⟩ ^ hadamardCount gs *
                singleHadamard (m + 3) ⟨m + 2, by omega⟩) := by
              simp only [mul_assoc]
              congr 2
              rw [← pow_succ, ← pow_succ']

/-! ### Top-level circuit-to-`MultiHotInstance` compiler -/

/-- Compile an arbitrary `m`-qubit `Cslib.Quantum` circuit `gs` and input `x` into a restricted
odd-`k`-Forrelation `MultiHotInstance` whose `phi = Cslib.Quantum.acceptProb m gs x` exactly. -/
def compileCircuitToMultiHot (m : ℕ) (x : List Bool) (gs : List GateCode) : MultiHotInstance :=
  if m = 0 then
    negTrainingSample 3 3 le_rfl 0
  else
    let rows := compileCircuitRows m (acceptInnerCodes m x gs)
    ⟨m + 3, rows.length, fun i => rowOfList (m + 3) (rows.get i)⟩

theorem compileCircuitToMultiHot_isValidRestricted (m : ℕ) (x : List Bool) (gs : List GateCode) :
    (compileCircuitToMultiHot m x gs).IsValidRestricted := by
  unfold compileCircuitToMultiHot
  split_ifs with hm
  · exact negTrainingSample_isValidRestricted le_rfl le_rfl 0
  · set rows := compileCircuitRows m (acceptInnerCodes m x gs)
    have hlen3 : 3 ≤ rows.length :=
      three_le_length_compileCircuitRows m (acceptInnerCodes m x gs)
    rw [MultiHotInstance.isValidRestricted_iff]
    refine ⟨fun i => ?_, ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hlen3⟩, ?_⟩⟩
    · exact (card_monomialSupport_rowOfList_le _).trans
        (row_length_le_three_compileCircuitRows m (acceptInnerCodes m x gs) _ (List.get_mem _ _))
    · have hget0 : rows.get ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hlen3⟩ = [0, 1, 2] := rfl
      change (monomialSupport (rowOfList (m + 3) (rows.get _))).card = 3
      rw [hget0, rowOfList_triple (⟨0, by omega⟩ : Fin (m + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩,
        monomialSupport_rowOfFinset]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]

theorem compileCircuitToMultiHot_odd_k (m : ℕ) (x : List Bool) (gs : List GateCode) :
    Odd (compileCircuitToMultiHot m x gs).k := by
  unfold compileCircuitToMultiHot
  split_ifs
  · exact ⟨1, rfl⟩
  · exact odd_length_compileCircuitRows m (acceptInnerCodes m x gs)

theorem compileCircuitToMultiHot_three_le_k (m : ℕ) (x : List Bool) (gs : List GateCode) :
    3 ≤ (compileCircuitToMultiHot m x gs).k := by
  unfold compileCircuitToMultiHot
  split_ifs
  · exact le_rfl
  · exact three_le_length_compileCircuitRows m (acceptInnerCodes m x gs)

/-- **Master circuit-to-Forrelation compilation theorem**: for EVERY `m : ℕ`, `x : List Bool`, and
`gs : List GateCode`, the compiled restricted odd-`k`-Forrelation instance has Forrelation value
equal to `Cslib.Quantum.acceptProb m gs x` **identically**. -/
theorem compileCircuitToMultiHot_phi (m : ℕ) (x : List Bool) (gs : List GateCode) :
    (compileCircuitToMultiHot m x gs).phi = Cslib.Quantum.acceptProb m gs x := by
  unfold compileCircuitToMultiHot
  split_ifs with hm
  · subst hm
    rw [negTrainingSample_phi le_rfl (by decide) le_rfl 0]
    have hempty : accepting 0 = ∅ := by
      ext y; simp [accepting, onesAt]
    simp [Cslib.Quantum.acceptProb, hempty, measureProb]
  · have hm1 : 1 ≤ m := by omega
    set codes := acceptInnerCodes m x gs
    set rows := compileCircuitRows m codes
    have hwf : ∀ g ∈ codes, GateCode.WellFormed (m + 1) g :=
      wellFormed_acceptInnerCodes hm1 x gs
    have heven : Even (hadamardCount codes) := even_hadamardCount_acceptInnerCodes m x gs
    have hpow1 : (singleHadamard (m + 3) ⟨m + 2, by omega⟩) ^ (hadamardCount codes) = 1 := by
      obtain ⟨r, hr⟩ := heven
      rw [hr, ← two_mul, pow_mul, sq, singleHadamard_mul_self, one_pow]
    have hU :
        (⟨m + 3, rows.length, fun i => rowOfList (m + 3) (rows.get i)⟩ : MultiHotInstance).unitary =
          Circuit.matrix (Circuit.ofCodes (m + 3) codes) := by
      rw [MultiHotInstance.unitary_eq]
      have hcongr :
          forrelationUnitary
              (⟨m + 3, rows.length, fun i => rowOfList (m + 3) (rows.get i)⟩ :
                MultiHotInstance).funcs
              (⟨m + 3, rows.length, fun i => rowOfList (m + 3) (rows.get i)⟩ :
                MultiHotInstance).funcs_isSignValued =
            forrelationUnitaryRows (m + 3) rows :=
        forrelationUnitary_congr_len rfl _ _ _ _ (fun i => MultiHotInstance.funcs_apply _ i)
      rw [hcongr, forrelationUnitaryRows_compileCircuitRows hwf, hpow1, mul_one]
    have hzero_lift :
        ket (zeroBits (m + 3)) =
          liftState (show m + 1 ≤ m + 3 by omega) (ket (zeroBits (m + 1))) (zeroBits (m + 3)) := by
      rw [liftState_ket]
      congr 1; funext j; by_cases hj : j.1 < m + 1 <;> simp [hj, zeroBits_apply]
    have hamp :
        ((⟨m + 3, rows.length, fun i => rowOfList (m + 3) (rows.get i)⟩ :
            MultiHotInstance).phi : ℂ) =
          (Cslib.Quantum.acceptProb m gs x : ℂ) := by
      rw [← MultiHotInstance.featureState_apply_zero, MultiHotInstance.featureState_eq, hU]
      change ((Circuit.ofCodes (m + 3) codes).eval (ket (zeroBits (m + 3)))).ofLp
        (zeroBits (m + 3)) = _
      have hrestr :
          (fun i : Fin (m + 1) => zeroBits (m + 3) ⟨i.1, by omega⟩) = zeroBits (m + 1) := by
        funext i; simp [zeroBits_apply]
      rw [hzero_lift, circuit_eval_ofCodes_liftState (show m + 1 ≤ m + 3 by omega) hwf,
        liftState_apply, ite_eq_left (fun _ _ => rfl), hrestr]
      exact acceptInnerCodes_apply_zero hm1 x gs
    exact Complex.ofReal_injective hamp

/-! ### Polynomial-time computability of the circuit-to-`MultiHotInstance` compiler -/

private theorem computableInPolyTime_compileGateRows :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × GateCode => compileGateRows p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encGateCode)
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hm : ComputableInPolyTime (fun p : ℕ × GateCode => p.1)
      (encPair encUnary encGateCode) encUnary := fst encUnary encGateCode
  have hg : ComputableInPolyTime (fun p : ℕ × GateCode => p.2)
      (encPair encUnary encGateCode) encGateCode := snd encUnary encGateCode
  have hh : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.1)
      (encPair encUnary encGateCode) encBool := hg.fst'
  have ht : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.1)
      (encPair encUnary encGateCode) encUnary := hg.snd'.fst'
  have hcs : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2)
      (encPair encUnary encGateCode) (encList encUnary) := hg.snd'.snd'
  have hlen : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.length)
      (encPair encUnary encGateCode) encUnary := (length_list encUnary).comp hcs
  have hc0 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.getD 0 0)
      (encPair encUnary encGateCode) encUnary := listGetDWithInput hcs (const 0) 0
  have hc1 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.getD 1 0)
      (encPair encUnary encGateCode) encUnary := listGetDWithInput hcs (const 1) 0
  have hhad : ComputableInPolyTime
      (fun p : ℕ × GateCode => hadamardBlockRows (p.1 + 1) (p.1 + 2) p.2.2.1)
      (encPair encUnary encGateCode) (encList (encList encUnary)) := by
    unfold hadamardBlockRows cnotBlockRows
    fun_prop
  have hnot : ComputableInPolyTime
      (fun p : ℕ × GateCode => notBlockRows p.2.2.1)
      (encPair encUnary encGateCode) (encList (encList encUnary)) := by
    unfold notBlockRows
    fun_prop
  have hcnot : ComputableInPolyTime
      (fun p : ℕ × GateCode => cnotBlockRows (p.1 + 1) (p.2.2.2.getD 0 0) p.2.2.1)
      (encPair encUnary encGateCode) (encList (encList encUnary)) := by
    unfold cnotBlockRows
    fun_prop
  have htoff : ComputableInPolyTime
      (fun p : ℕ × GateCode =>
        toffoliBlockRows (p.1 + 1) (p.2.2.2.getD 0 0) (p.2.2.2.getD 1 0) p.2.2.1)
      (encPair encUnary encGateCode) (encList (encList encUnary)) := by
    unfold toffoliBlockRows
    fun_prop
  have hcond0 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.length == 0)
      (encPair encUnary encGateCode) encBool := unary_beq hlen (const 0)
  have hcond1 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.length == 1)
      (encPair encUnary encGateCode) encBool := unary_beq hlen (const 1)
  have hcond2 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.length == 2)
      (encPair encUnary encGateCode) encBool := unary_beq hlen (const 2)
  have htrueBranch := hcond0.ite' hhad (const [[]])
  have hfalseBranch :=
    hcond0.ite' hnot (hcond1.ite' hcnot (hcond2.ite' htoff (const [[]])))
  have hall := hh.ite' htrueBranch hfalseBranch
  convert hall using 1
  funext ⟨m, g⟩
  match g with
  | (true, t, []) => simp [compileGateRows]
  | (true, t, c :: cs) => simp [compileGateRows]
  | (false, t, []) => simp [compileGateRows]
  | (false, t, [c]) => simp [compileGateRows]
  | (false, t, [c₁, c₂]) => simp [compileGateRows]
  | (false, t, c₁ :: c₂ :: c₃ :: cs) => simp [compileGateRows]

private theorem encode_of_rows_eq (N : ℕ) (rows : List (List ℕ)) :
    ({ n := N, k := rows.length, bits := fun i => rowOfList N (rows.get i) } :
        MultiHotInstance).encode =
      rows.flatMap (fun row => (List.range N).map (fun j => row.any (fun w => w == j))) ++
        List.replicate (Nat.pair N rows.length - rows.length * N) false := by
  rw [MultiHotInstance.encode_eq, MultiHotInstance.flatBits_eq]
  congr 1
  have hmap_row : ∀ row : List ℕ,
      (List.finRange N).map (rowOfList N row) =
        (List.range N).map (fun j => row.any (fun w => w == j)) := by
    intro row
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, rowOfList]
    rfl
  have hfin : (List.finRange rows.length).map (fun i => rows.get i) = rows :=
    List.map_get_finRange rows
  conv_rhs => rw [← hfin, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  exact hmap_row (rows.get i)

/-- **Polynomial-time computability of circuit compilation**: for any uniform quantum circuit
family `G`, compiling `(G.width x.length, x, G.gates x.length)` into `encMultiHot` runs in
deterministic polynomial time. -/
theorem computableInPolyTime_compileFamily (G : UniformCircuitFamily) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool =>
        encMultiHot (compileCircuitToMultiHot (G.width x.length) x (G.gates x.length)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  have hm : ComputableInPolyTime (fun x : List Bool => G.width x.length) encBits encUnary :=
    G.computableInPolyTime_width.comp length_bits
  have hgs : ComputableInPolyTime (fun x : List Bool => G.gates x.length)
      encBits (encList encGateCode) :=
    G.computableInPolyTime_gates.comp length_bits
  have hprep : ComputableInPolyTime (fun x : List Bool => prepCodes (G.width x.length) x)
      encBits (encList encGateCode) := by
    have hfilt : ComputableInPolyTime
        (fun x : List Bool => (List.range (G.width x.length)).filter (fun i => x.getD i false))
        encBits (encList encUnary) :=
      filterWithInput (range.comp hm)
        (bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false)
    have hmap : ComputableInPolyTime
        (fun x : List Bool =>
          ((List.range (G.width x.length)).filter (fun i => x.getD i false)).map
            (fun i => (false, i, [])))
        encBits (encList encGateCode) :=
      mapWithInput hfilt (by fun_prop)
    convert hmap using 1
    funext x
    exact prepCodes_eq (G.width x.length) x
  have hV : ComputableInPolyTime
      (fun x : List Bool => prepCodes (G.width x.length) x ++ G.gates x.length)
      encBits (encList encGateCode) :=
    (listAppend encGateCode).comp (hprep.prod hgs)
  have hcodes : ComputableInPolyTime
      (fun x : List Bool =>
        let V := prepCodes (G.width x.length) x ++ G.gates x.length
        V ++ [(false, G.width x.length, [0])] ++ V.reverse ++ [(false, G.width x.length, [])])
      encBits (encList encGateCode) := by
    have hcnot : ComputableInPolyTime
        (fun x : List Bool => [(false, G.width x.length, [0])])
        encBits (encList encGateCode) := by fun_prop
    have hnot : ComputableInPolyTime
        (fun x : List Bool => [(false, G.width x.length, [])])
        encBits (encList encGateCode) := by fun_prop
    have hVrev : ComputableInPolyTime
        (fun x : List Bool => (prepCodes (G.width x.length) x ++ G.gates x.length).reverse)
        encBits (encList encGateCode) :=
      (listReverse encGateCode).comp hV
    exact (listAppend encGateCode).comp
      (((listAppend encGateCode).comp
        (((listAppend encGateCode).comp (hV.prod hcnot)).prod hVrev)).prod hnot)
  set fCodes : List Bool → List GateCode := fun x =>
    let V := prepCodes (G.width x.length) x ++ G.gates x.length
    V ++ [(false, G.width x.length, [0])] ++ V.reverse ++ [(false, G.width x.length, [])]
  have hrows : ComputableInPolyTime
      (fun x : List Bool => compileCircuitRows (G.width x.length) (fCodes x))
      encBits (encList (encList encUnary)) := by
    have hgate := computableInPolyTime_compileGateRows
    have hflat : ComputableInPolyTime
        (fun x : List Bool =>
          (fCodes x).flatMap (fun g => [] :: compileGateRows (G.width x.length) g))
        encBits (encList (encList encUnary)) := by
      refine flatMapWithInput hcodes ?_
      have harg : ComputableInPolyTime
          (fun p : List Bool × GateCode => (G.width p.1.length, p.2))
          (encPair encBits encGateCode) (encPair encUnary encGateCode) :=
        (hm.comp (fst encBits encGateCode)).prod (snd encBits encGateCode)
      exact (ComputableInPolyTime.cons (encList encUnary)).comp ((const []).prod (hgate.comp harg))
    unfold compileCircuitRows
    exact (listAppend (encList encUnary)).comp ((const idPrefixRows).prod hflat)
  set fRows : List Bool → List (List ℕ) :=
    fun x => compileCircuitRows (G.width x.length) (fCodes x)
  have hN : ComputableInPolyTime (fun x : List Bool => G.width x.length + 3) encBits encUnary :=
    unary_add' hm (const 3)
  have hflatBits : ComputableInPolyTime
      (fun x : List Bool =>
        (fRows x).flatMap (fun row =>
          (List.range (G.width x.length + 3)).map (fun j => row.any (fun w => w == j))))
      encBits encBits := by
    refine flatMapToBitsWithInput hrows ?_
    refine mapToBitsWithInput (range.comp (hN.comp (fst encBits (encList encUnary)))) ?_
    have hrow : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encBits (encList encUnary)) encUnary) (encList encUnary) :=
      (snd encBits (encList encUnary)).comp (fst (encPair encBits (encList encUnary)) encUnary)
    have hj : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × ℕ => p.2)
        (encPair (encPair encBits (encList encUnary)) encUnary) encUnary :=
      snd (encPair encBits (encList encUnary)) encUnary
    refine anyWithInput hrow ?_
    exact unary_beq (snd (encPair (encPair encBits (encList encUnary)) encUnary) encUnary)
      (hj.comp (fst (encPair (encPair encBits (encList encUnary)) encUnary) encUnary))
  have hpad : ComputableInPolyTime
      (fun x : List Bool =>
        List.replicate
          (Nat.pair (G.width x.length + 3) (fRows x).length -
            (fRows x).length * (G.width x.length + 3))
          false)
      encBits encBits := by
    have hk : ComputableInPolyTime (fun x : List Bool => (fRows x).length) encBits encUnary :=
      (length_list (encList encUnary)).comp hrows
    have hlen : ComputableInPolyTime
        (fun x : List Bool =>
          Nat.pair (G.width x.length + 3) (fRows x).length -
            (fRows x).length * (G.width x.length + 3))
        encBits encUnary :=
      unary_sub' (unary_pair.comp (hN.prod hk)) (unary_mul' hk hN)
    exact (bitsReplicate false).comp hlen
  have hfull : ComputableInPolyTime
      (fun x : List Bool =>
        (fRows x).flatMap (fun row =>
          (List.range (G.width x.length + 3)).map (fun j => row.any (fun w => w == j))) ++
          List.replicate
            (Nat.pair (G.width x.length + 3) (fRows x).length -
              (fRows x).length * (G.width x.length + 3))
            false)
      encBits encBits :=
    bitsAppend hflatBits hpad
  convert hfull using 1
  funext x
  have hmne : G.width x.length ≠ 0 := Nat.ne_of_gt (G.width_pos x.length)
  have hwf_eq : filterWellFormed (G.width x.length) (G.gates x.length) = G.gates x.length :=
    filterWellFormed_eq_self (G.wellFormed x.length)
  have hcodes_eq : acceptInnerCodes (G.width x.length) x (G.gates x.length) = fCodes x := by
    rw [acceptInnerCodes_eq, hwf_eq]
  rw [encMultiHot_apply]
  unfold compileCircuitToMultiHot
  rw [ite_eq_right hmne, hcodes_eq]
  exact encode_of_rows_eq (G.width x.length + 3) (fRows x)

end Papers.arxiv_2207_05865
