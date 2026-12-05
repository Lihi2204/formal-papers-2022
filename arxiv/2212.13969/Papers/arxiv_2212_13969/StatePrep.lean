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
public import Papers.arxiv_2212_13969.TensorCircuits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary `q`-Qubit State Preparation, Centered QFT, and Dyadic Interval Reflection

This module constructs three elementary zero-query circuit primitives used by the discrete
Schrödingerisation algorithm (`SmoothedDiscretization`, `MainTheorems`):

## Main definitions

* `Papers.arxiv_2212_13969.gatePrepPair`: 1-qubit unitary mapping `|0⟩ ↦ z₀ |0⟩ + z₁ |1⟩` for any
  `z₀, z₁ : ℂ` with `‖z₀‖² + ‖z₁‖² = 1`.
* `Papers.arxiv_2212_13969.prepareArbitraryStateCircuit`: exact zero-query circuit preparing any
  unit vector `v : Qubits q` (`q ≥ 1`) from `|0^q⟩ ⊗ |0^q⟩` using `≤ 25 * q * 2^q` elementary
  1- and 2-qubit gates.
* `Papers.arxiv_2212_13969.centeredQftCircuit`: `Z_0 ++ qftCircuit q ++ Z_0` implementing the
  centered discrete Fourier transform `(1 / √(2^q)) exp(i η_k p_j)` for `q ≥ 2`.
* `Papers.arxiv_2212_13969.dyadicIntervalPat`: exact `(ℓ + 1)`-bit prefix pattern selecting the
  spatial grid interval `p_j ∈ [1, 2)` when `L = 2^ℓ` and `q ≥ ℓ + 2`.

## Main results

* `Papers.arxiv_2212_13969.prepareArbitraryStateCircuit_eval`: exact preparation of any unit
  vector `v : Qubits q` with clean ancillas, `0` queries, and `≤ 25 * q * 2^q` elementary gates.
* `Papers.arxiv_2212_13969.centeredQftCircuit_eval_ket`,
  `Papers.arxiv_2212_13969.centeredQftCircuit_inv_eval_ket`: exact centered Fourier amplitudes
  `(1 / √(2^q)) exp(±i η_k p_j)` for `q ≥ 2`.
* `Papers.arxiv_2212_13969.dyadicInterval_iff`: exact equivalence `p_j ∈ [1, 2) ↔` bit-prefix
  match on `ℓ + 1` qubits.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Complex Cslib.Quantum
open scoped Real

/-! ### Arbitrary 1-qubit state-preparation gate and multi-controlled pattern gate -/

/-- Elementary 1-qubit unitary mapping `|0⟩ ↦ z₀ |0⟩ + z₁ |1⟩` for `‖z₀‖² + ‖z₁‖² = 1`. -/
noncomputable def gatePrepPair (z₀ z₁ : ℂ) (h : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1) : Gate 1 :=
  ⟨Matrix.of fun r c : Fin 1 → Bool ↦
    match r 0, c 0 with
    | false, false => z₀
    | false, true  => -star z₁
    | true,  false => z₁
    | true,  true  => star z₀, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
        (fun b : Bool ↦
          (Matrix.of fun r c : Fin 1 → Bool ↦
            match r 0, c 0 with
            | false, false => z₀
            | false, true  => -star z₁
            | true,  false => z₁
            | true,  true  => star z₀)ᴴ r (fun _ ↦ b) *
          (Matrix.of fun r c : Fin 1 → Bool ↦
            match r 0, c 0 with
            | false, false => z₀
            | false, true  => -star z₁
            | true,  false => z₁
            | true,  true  => star z₀) (fun _ ↦ b) c)
        (fun j ↦ by
          have hj : j = fun _ ↦ j 0 := by ext i; fin_cases i; rfl
          conv_lhs => rw [hj]
          rfl),
      Fintype.sum_bool]
    have hnorm0 : star z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm1 : star z₁ * z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum : ((‖z₀‖ ^ 2 : ℝ) : ℂ) + ((‖z₁‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, h, Complex.ofReal_one]
    have hr_eq : ∀ b : Bool, (r = c ↔ r 0 = c 0) := fun _ ↦
      ⟨fun h' ↦ congrFun h' 0, fun h' ↦ by ext i; fin_cases i; exact h'⟩
    cases hr : r 0 <;> cases hc : c 0 <;>
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, hr_eq true, hr, hc, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        star_neg, star_star, neg_mul, mul_neg, neg_neg]
    · rw [hnorm0, hnorm1, add_comm, hsum]
    · ring
    · ring
    · rw [mul_comm z₁ (star z₁), hnorm1, mul_comm z₀ (star z₀), hnorm0, hsum]⟩

theorem gatePrepPair_apply_false (z₀ z₁ : ℂ) (h : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1)
    (r : Fin 1 → Bool) :
    (gatePrepPair z₀ z₁ h : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r (fun _ ↦ false) =
      if r 0 then z₁ else z₀ := by
  change (match r 0, false with
    | false, false => z₀
    | false, true => -star z₁
    | true, false => z₁
    | true, true => star z₀) = _
  cases r 0 <;> rfl

/-- Multi-controlled 1-qubit gate conditioned on `∀ i, x (ctrl i) = pat i` (`0` queries,
`≤ 12 * k + 5` elementary gates). -/
noncomputable def ctrlPatternGate {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) : OracleCircuit oracles n :=
  flipFalsePattern ctrl pat (k + 1) le_rfl ++
  mcGateCircuit U ctrl anc t hdisj hanc_inj ht_anc ++
  flipFalsePattern ctrl pat (k + 1) le_rfl

theorem queryCount_ctrlPatternGate {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.queryCount
      (ctrlPatternGate (oracles := oracles) U ctrl anc t pat hdisj hanc_inj ht_anc) = 0 := by
  simp [ctrlPatternGate, queryCount_flipFalsePattern, queryCount_mcGateCircuit]

theorem gateCount_ctrlPatternGate_le {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.gateCount
      (ctrlPatternGate (oracles := oracles) U ctrl anc t pat hdisj hanc_inj ht_anc) ≤
      12 * k + 5 := by
  simp only [ctrlPatternGate, OracleCircuit.gateCount_append, gateCount_mcGateCircuit]
  have h1 := gateCount_flipFalsePattern_le (oracles := oracles) ctrl pat (k + 1) le_rfl
  omega

/-- Exact basis semantics of `ctrlPatternGate`: applies `U` on wire `t` iff
`∀ i, x (ctrl i) = pat i` (on clean ancillas `anc`, when `t ∉ range ctrl`). -/
theorem ctrlPatternGate_eval_ket {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (hctrl : Function.Injective ctrl)
    (anc : Fin (k + 1) → Fin n) (t : Fin n) (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) (ht_ctrl : ∀ i, t ≠ ctrl i)
    (x : Fin n → Bool) (hclean : ∀ j, x (anc j) = false) :
    OracleCircuit.eval
      (ctrlPatternGate (oracles := oracles) U ctrl anc t pat hdisj hanc_inj ht_anc) (ket x) =
      if ∀ i, x (ctrl i) = pat i then
        OracleCircuit.eval (elem1 (oracles := oracles) U t) (ket x)
      else ket x := by
  unfold ctrlPatternGate
  simp only [OracleCircuit.eval_append]
  rw [flipFalsePattern_eval_ket ctrl hctrl pat x (k + 1) le_rfl]
  set y : Fin n → Bool := fun w ↦
    if h : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w then
      if pat h.choose then x w else !x w
    else x w
  have hy_clean : ∀ j, y (anc j) = false := by
    intro j
    have hnex : ¬ ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = anc j := by
      rintro ⟨i, _, hi⟩; exact hdisj i j hi
    simp only [y, hnex, ↓reduceDIte, hclean j]
  have hy_ctrl : ∀ i, y (ctrl i) = true ↔ x (ctrl i) = pat i := by
    intro i
    have hex : ∃ j : Fin (k + 1), j.val < k + 1 ∧ ctrl j = ctrl i := ⟨i, i.isLt, rfl⟩
    have hch : hex.choose = i := hctrl hex.choose_spec.2
    simp only [y, hex, ↓reduceDIte, hch]
    cases pat i <;> cases x (ctrl i) <;> simp
  have hy_t : y t = x t := by
    have hnex : ¬ ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = t := by
      rintro ⟨i, _, hi⟩; exact ht_ctrl i hi.symm
    simp only [y, hnex, ↓reduceDIte]
  have hy_inv_upd : ∀ b : Bool,
      (fun w ↦
        if h : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w then
          if pat h.choose then Function.update y t b w else !Function.update y t b w
        else Function.update y t b w) = Function.update x t b := by
    intro b; ext w
    by_cases hwt : w = t
    · subst hwt
      have hnex : ¬ ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w := by
        rintro ⟨i, _, hi⟩; exact ht_ctrl i hi.symm
      simp only [hnex, ↓reduceDIte, Function.update_self]
    · rw [Function.update_of_ne hwt, Function.update_of_ne hwt]
      by_cases hex : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w
      · simp only [hex, ↓reduceDIte, y]
        cases pat hex.choose <;> simp
      · simp only [hex, ↓reduceDIte, y]
  have hy_inv : (fun w ↦
      if h : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w then
        if pat h.choose then y w else !y w
      else y w) = x := by
    ext w
    by_cases hex : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w
    · simp only [hex, ↓reduceDIte, y]; cases pat hex.choose <;> simp
    · simp only [hex, ↓reduceDIte, y]
  rw [mcGateCircuit_eval_ket U ctrl anc t hdisj hanc_inj ht_anc ht_ctrl y hy_clean]
  have hcond : (∀ i, y (ctrl i) = true) ↔ (∀ i, x (ctrl i) = pat i) := forall_congr' hy_ctrl
  by_cases h : ∀ i, x (ctrl i) = pat i
  · simp only [eq_true (hcond.mpr h), eq_true h, ↓reduceIte]
    rw [elem1_eval_ket, elem1_eval_ket, map_add, map_smul, map_smul,
      flipFalsePattern_eval_ket ctrl hctrl pat _ (k + 1) le_rfl,
      flipFalsePattern_eval_ket ctrl hctrl pat _ (k + 1) le_rfl,
      hy_inv_upd false, hy_inv_upd true, hy_t]
  · simp only [eq_false (fun h' ↦ h (hcond.mp h')), eq_false h, ↓reduceIte]
    rw [flipFalsePattern_eval_ket ctrl hctrl pat y (k + 1) le_rfl, hy_inv]

/-! ### Recursive exact arbitrary `q`-qubit state preparation (`0` queries, `≤ 25 q 2^q` gates) -/

/-- Branch-conditional 1-qubit gate for prefix `x : Fin (k + 1) → Bool` splitting `v : Qubits (k+2)`
on wire `k + 1`. -/
private noncomputable def splitBranchGate {k : ℕ} (v : Qubits (k + 2))
    (x : Fin (k + 1) → Bool) : Gate 1 :=
  let v0 : ℂ := v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false))
  let v1 : ℂ := v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true))
  let r : ℝ := Real.sqrt (‖v0‖ ^ 2 + ‖v1‖ ^ 2)
  if hr : 0 < r then
    gatePrepPair (v0 / (r : ℂ)) (v1 / (r : ℂ)) (by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow, div_pow,
        ← add_div]
      have hsq : r ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [hsq, div_self (by nlinarith)])
  else 1

private theorem splitBranchGate_apply_zero {oracles : Set (Σ d, Gate d)} {k : ℕ}
    (v : Qubits (k + 2)) (x : Fin (k + 1) → Bool) (r_sc : ℝ)
    (hr_eq : r_sc = Real.sqrt
      (‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false))‖ ^ 2 +
       ‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true))‖ ^ 2)) :
    (r_sc : ℂ) • OracleCircuit.eval
        (elem1 (oracles := oracles) (splitBranchGate v x) (0 : Fin 1))
        (ket (fun _ : Fin 1 ↦ false)) =
      v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false)) • ket (fun _ : Fin 1 ↦ false) +
      v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true)) • ket (fun _ : Fin 1 ↦ true) := by
  set v0 := v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false))
  set v1 := v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true))
  set r := Real.sqrt (‖v0‖ ^ 2 + ‖v1‖ ^ 2)
  subst hr_eq
  rw [elem1_eval_ket]
  have hupd0 : Function.update (fun _ : Fin 1 ↦ false) 0 false = fun _ ↦ false := by
    ext i; fin_cases i; simp
  have hupd1 : Function.update (fun _ : Fin 1 ↦ false) 0 true = fun _ ↦ true := by
    ext i; fin_cases i; simp
  rw [hupd0, hupd1, smul_add, smul_smul, smul_smul]
  by_cases hr : 0 < r
  · have hbr : splitBranchGate v x = gatePrepPair (v0 / (r : ℂ)) (v1 / (r : ℂ)) (by
        rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow, div_pow,
          ← add_div]
        have hsq : r ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := Real.sq_sqrt (by positivity)
        rw [hsq, div_self (by nlinarith)]) := by
      change (if hr' : 0 < r then gatePrepPair (v0 / (r : ℂ)) (v1 / (r : ℂ)) _ else 1) = _
      split_ifs
      rfl
    rw [hbr, gatePrepPair_apply_false, gatePrepPair_apply_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [mul_div_cancel₀ _ hrc, mul_div_cancel₀ _ hrc]
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) (Real.sqrt_nonneg _)
    have hsq0 : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 0 := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖v0‖ ^ 2 + ‖v1‖ ^ 2)
      rw [← this]; change r ^ 2 = 0; rw [hr0]; norm_num
    have hv0 : v0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v1‖]))
    have hv1 : v1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v0‖]))
    simp [hr0, hv0, hv1]

private def prepLevelCtrl (k : ℕ) (i : Fin (k + 1)) : Fin ((k + 2) + (k + 2)) :=
  ⟨i.val, by omega⟩

private def prepLevelAnc (k : ℕ) (i : Fin (k + 1)) : Fin ((k + 2) + (k + 2)) :=
  ⟨(k + 2) + i.val, by omega⟩

private def prepLevelTgt (k : ℕ) : Fin ((k + 2) + (k + 2)) :=
  ⟨k + 1, by omega⟩

private theorem prepLevelCtrl_inj (k : ℕ) : Function.Injective (prepLevelCtrl k) := by
  intro i j h; have := congrArg Fin.val h; dsimp [prepLevelCtrl] at this; exact Fin.ext this

private theorem prepLevelAnc_inj (k : ℕ) : Function.Injective (prepLevelAnc k) := by
  intro i j h; have := congrArg Fin.val h; dsimp [prepLevelAnc] at this; exact Fin.ext (by omega)

private theorem prepLevel_disj (k : ℕ) (i j : Fin (k + 1)) :
    prepLevelCtrl k i ≠ prepLevelAnc k j := by
  intro h; have := congrArg Fin.val h; dsimp [prepLevelCtrl, prepLevelAnc] at this; omega

private theorem prepLevel_tgt_anc (k : ℕ) (j : Fin (k + 1)) :
    prepLevelTgt k ≠ prepLevelAnc k j := by
  intro h; have := congrArg Fin.val h; dsimp [prepLevelTgt, prepLevelAnc] at this; omega

private theorem prepLevel_tgt_ctrl (k : ℕ) (i : Fin (k + 1)) :
    prepLevelTgt k ≠ prepLevelCtrl k i := by
  intro h; have := congrArg Fin.val h; dsimp [prepLevelTgt, prepLevelCtrl] at this; omega

/-- Sequential controlled rotations over prefixes `0, ..., num - 1` on `k + 2` system wires plus
`k + 2` clean ancillas. -/
private noncomputable def prepLevelAux {oracles : Set (Σ d, Gate d)} {k : ℕ}
    (v : Qubits (k + 2)) :
    (num : ℕ) → num ≤ 2 ^ (k + 1) → OracleCircuit oracles ((k + 2) + (k + 2))
  | 0, _ => []
  | num' + 1, hnum =>
    let pat : Fin (k + 1) → Bool := (bitstringEquivFin (k + 1)).symm ⟨num', hnum⟩
    prepLevelAux v num' (by omega) ++
      ctrlPatternGate (splitBranchGate v pat) (prepLevelCtrl k) (prepLevelAnc k)
        (prepLevelTgt k) pat (prepLevel_disj k) (prepLevelAnc_inj k) (prepLevel_tgt_anc k)

private theorem queryCount_prepLevelAux {oracles : Set (Σ d, Gate d)} {k : ℕ}
    (v : Qubits (k + 2)) :
    ∀ (num : ℕ) (hnum : num ≤ 2 ^ (k + 1)),
      OracleCircuit.queryCount (prepLevelAux (oracles := oracles) v num hnum) = 0
  | 0, _ => by simp [prepLevelAux]
  | num' + 1, hnum => by
    simp only [prepLevelAux, OracleCircuit.queryCount_append]
    rw [queryCount_prepLevelAux v num' (by omega), queryCount_ctrlPatternGate]

private theorem gateCount_prepLevelAux_le {oracles : Set (Σ d, Gate d)} {k : ℕ}
    (v : Qubits (k + 2)) :
    ∀ (num : ℕ) (hnum : num ≤ 2 ^ (k + 1)),
      OracleCircuit.gateCount (prepLevelAux (oracles := oracles) v num hnum) ≤
        num * (12 * k + 5)
  | 0, _ => by simp [prepLevelAux]
  | num' + 1, hnum => by
    simp only [prepLevelAux, OracleCircuit.gateCount_append]
    have h1 := gateCount_prepLevelAux_le (oracles := oracles) v num' (by omega)
    refine le_trans (Nat.add_le_add h1 (gateCount_ctrlPatternGate_le _ _ _ _ _ _ _ _)) ?_
    nlinarith

/-- Embedding `(sys[0..k], anc[0..k])` into `(sys[0..k+1], anc[0..k+1])`. -/
private def prepRecEmb (k : ℕ) : Fin ((k + 1) + (k + 1)) ↪ Fin ((k + 2) + (k + 2)) :=
  ⟨fun w ↦
    if h : w.val < k + 1 then ⟨w.val, by omega⟩
    else ⟨(k + 2) + (w.val - (k + 1)), by omega⟩, by
    intro w₁ w₂ h
    have hval := congrArg Fin.val h
    by_cases h1 : w₁.val < k + 1 <;> by_cases h2 : w₂.val < k + 1 <;>
      simp only [h1, h2, ↓reduceDIte] at hval
    · exact Fin.ext hval
    · omega
    · omega
    · exact Fin.ext (by omega)⟩

private theorem prepRecEmb_val (k : ℕ) (w : Fin ((k + 1) + (k + 1))) :
    (prepRecEmb k w).val =
      if w.val < k + 1 then w.val else (k + 2) + (w.val - (k + 1)) := by
  change (if h : w.val < k + 1 then (⟨w.val, _⟩ : Fin ((k + 2) + (k + 2)))
    else ⟨(k + 2) + (w.val - (k + 1)), _⟩).val = _
  split_ifs <;> rfl

/-- Marginal prefix amplitude vector on `k + 1` qubits obtained from `v : Qubits (k + 2)`. -/
private noncomputable def marginalPrefix {k : ℕ} (v : Qubits (k + 2)) : Qubits (k + 1) :=
  WithLp.toLp 2 fun x ↦
    ((Real.sqrt
      (‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false))‖ ^ 2 +
       ‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true))‖ ^ 2) : ℝ) : ℂ)

private theorem norm_marginalPrefix {k : ℕ} (v : Qubits (k + 2)) :
    ‖marginalPrefix v‖ = ‖v‖ := by
  have hsq : ‖marginalPrefix v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hlhs : ∑ x : Fin (k + 1) → Bool, ‖(marginalPrefix v).ofLp x‖ ^ 2 =
        ∑ x : Fin (k + 1) → Bool,
          (‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ false))‖ ^ 2 +
           ‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ true))‖ ^ 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [marginalPrefix]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    rw [hlhs]
    symm
    rw [Fintype.sum_equiv (splitBitsEquiv (k + 1) 1) _
        (fun p : (Fin (k + 1) → Bool) × (Fin 1 → Bool) ↦
          ‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm p)‖ ^ 2)
        (fun z ↦ by simp),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b : Bool ↦ ‖v.ofLp ((splitBitsEquiv (k + 1) 1).symm (x, fun _ ↦ b))‖ ^ 2)
      (fun y ↦ by
        have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
        conv_lhs => rw [hy]
        rfl),
      Fintype.sum_bool, add_comm]
  nlinarith [norm_nonneg (marginalPrefix v), norm_nonneg v]

/-- **Exact zero-query arbitrary `q`-qubit state preparation circuit** (`q = k + 1 ≥ 1`):
prepares any unit vector `v : Qubits (k + 1)` from `|0^{k+1}⟩ ⊗ |0^{k+1}⟩` using `0` queries and
`≤ 25 * (k + 1) * 2 ^ (k + 1)` elementary 1- and 2-qubit gates. -/
noncomputable def prepareArbitraryStateCircuit {oracles : Set (Σ d, Gate d)} :
    (k : ℕ) → (v : Qubits (k + 1)) → ‖v‖ = 1 → OracleCircuit oracles ((k + 1) + (k + 1))
  | 0, v, hv =>
    let z₀ : ℂ := v.ofLp (fun _ ↦ false)
    let z₁ : ℂ := v.ofLp (fun _ ↦ true)
    have hnorm : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      rw [EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b : Bool ↦ ‖v.ofLp (fun _ ↦ b)‖ ^ 2)
          (fun y ↦ by
            have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
            conv_lhs => rw [hy]
            rfl),
        Fintype.sum_bool, add_comm] at hsq
      exact hsq
    elem1 (gatePrepPair z₀ z₁ hnorm) ⟨0, by omega⟩
  | k' + 1, v, hv =>
    let prev := prepareArbitraryStateCircuit k' (marginalPrefix v)
      (by rw [norm_marginalPrefix, hv])
    OracleCircuit.mapWires (prepRecEmb k') prev ++ prepLevelAux v (2 ^ (k' + 1)) le_rfl

theorem queryCount_prepareArbitraryStateCircuit {oracles : Set (Σ d, Gate d)} :
    ∀ (k : ℕ) (v : Qubits (k + 1)) (hv : ‖v‖ = 1),
      OracleCircuit.queryCount (prepareArbitraryStateCircuit (oracles := oracles) k v hv) = 0
  | 0, _, _ => by simp [prepareArbitraryStateCircuit]
  | k' + 1, v, hv => by
    simp [prepareArbitraryStateCircuit, queryCount_prepareArbitraryStateCircuit k',
      queryCount_prepLevelAux]

theorem gateCount_prepareArbitraryStateCircuit_le {oracles : Set (Σ d, Gate d)} :
    ∀ (k : ℕ) (v : Qubits (k + 1)) (hv : ‖v‖ = 1),
      OracleCircuit.gateCount (prepareArbitraryStateCircuit (oracles := oracles) k v hv) ≤
        25 * (k + 1) * 2 ^ (k + 1)
  | 0, _, _ => by simp [prepareArbitraryStateCircuit]
  | k' + 1, v, hv => by
    simp only [prepareArbitraryStateCircuit, OracleCircuit.gateCount_append,
      OracleCircuit.gateCount_mapWires]
    have h1 := gateCount_prepareArbitraryStateCircuit_le (oracles := oracles) k'
      (marginalPrefix v) (by rw [norm_marginalPrefix, hv])
    have h2 := gateCount_prepLevelAux_le (oracles := oracles) v (2 ^ (k' + 1)) le_rfl
    have hpow : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [pow_succ]; ring
    nlinarith [Nat.one_le_two_pow (n := k' + 1)]

/-- **Exact semantics of `prepareArbitraryStateCircuit`**: maps `|0^{k+1}⟩ ⊗ |0^{k+1}⟩` identically
to `v ⊗ |0^{k+1}⟩` for every unit vector `v : Qubits (k + 1)`. -/
theorem prepareArbitraryStateCircuit_eval {oracles : Set (Σ d, Gate d)} :
    ∀ (k : ℕ) (v : Qubits (k + 1)) (hv : ‖v‖ = 1),
      OracleCircuit.eval (prepareArbitraryStateCircuit (oracles := oracles) k v hv)
        (tensorQubits (ket (zeroBits (k + 1))) (ket (zeroBits (k + 1)))) =
      tensorQubits v (ket (zeroBits (k + 1)))
  | 0, v, hv => by
    unfold prepareArbitraryStateCircuit
    have hnorm : ‖v.ofLp (fun _ ↦ false)‖ ^ 2 + ‖v.ofLp (fun _ ↦ true)‖ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      rw [EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b : Bool ↦ ‖v.ofLp (fun _ ↦ b)‖ ^ 2)
          (fun y ↦ by
            have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
            conv_lhs => rw [hy]
            rfl),
        Fintype.sum_bool, add_comm] at hsq
      exact hsq
    have hmap : elem1 (oracles := oracles) (gatePrepPair (v.ofLp (fun _ ↦ false))
          (v.ofLp (fun _ ↦ true)) hnorm) ⟨0, by omega⟩ =
        OracleCircuit.mapWires (Fin.castAddEmb 1)
          (elem1 (oracles := oracles) (gatePrepPair (v.ofLp (fun _ ↦ false))
            (v.ofLp (fun _ ↦ true)) hnorm) (0 : Fin 1)) := by
      rw [elem1_mapWires]; exact congrArg _ (Fin.ext rfl)
    dsimp only
    rw [hmap, eval_mapWires_castAddEmb]
    congr 1
    rw [elem1_eval_ket]
    have hz : zeroBits 1 = fun _ : Fin 1 ↦ false := by ext i; simp [zeroBits_apply]
    have hupd0 : Function.update (fun _ : Fin 1 ↦ false) 0 false = fun _ ↦ false := by
      ext i; fin_cases i; simp
    have hupd1 : Function.update (fun _ : Fin 1 ↦ false) 0 true = fun _ ↦ true := by
      ext i; fin_cases i; simp
    rw [hz, hupd0, hupd1, gatePrepPair_apply_false, gatePrepPair_apply_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ext w
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    cases hw : w 0
    · have hwf : w = fun _ ↦ false := by ext i; fin_cases i; exact hw
      have hne : (fun _ : Fin 1 ↦ false) ≠ fun _ ↦ true := fun h ↦ by
        have := congrFun h 0; simp at this
      simp [hwf, hne]
    · have hwt : w = fun _ ↦ true := by ext i; fin_cases i; exact hw
      have hne : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
        have := congrFun h 0; simp at this
      simp [hwt, hne]
  | k' + 1, v, hv => by
    simp only [prepareArbitraryStateCircuit, OracleCircuit.eval_append]
    set vp := marginalPrefix v
    have hvp_norm : ‖vp‖ = 1 := by rw [norm_marginalPrefix, hv]
    -- Step 1: action of lifted recursive circuit on `|0^{k'+2}⟩ ⊗ |0^{k'+2}⟩`
    have hrec_act : OracleCircuit.eval
        (OracleCircuit.mapWires (prepRecEmb k')
          (prepareArbitraryStateCircuit (oracles := oracles) k' vp hvp_norm))
        (tensorQubits (ket (zeroBits (k' + 2))) (ket (zeroBits (k' + 2)))) =
        tensorQubits (tensorQubits vp (ket (fun _ : Fin 1 ↦ false))) (ket (zeroBits (k' + 2))) := by
      ext w
      have hinit_ket : tensorQubits (ket (zeroBits (k' + 2))) (ket (zeroBits (k' + 2))) =
          ket (zeroBits ((k' + 2) + (k' + 2))) := by
        rw [tensorQubits_ket]; congr 1; ext i
        by_cases hi : i.val < k' + 2
        · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply, zeroBits_apply]
        · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply, zeroBits_apply]
      rw [hinit_ket, eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires]
      have hz_comp : zeroBits ((k' + 2) + (k' + 2)) ∘ prepRecEmb k' =
          zeroBits ((k' + 1) + (k' + 1)) := by ext i; simp [zeroBits_apply]
      have hprev_ket : ket (zeroBits ((k' + 1) + (k' + 1))) =
          tensorQubits (ket (zeroBits (k' + 1))) (ket (zeroBits (k' + 1))) := by
        rw [tensorQubits_ket]; congr 1; ext i
        by_cases hi : i.val < k' + 1
        · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply, zeroBits_apply]
        · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply, zeroBits_apply]
      rw [hz_comp, hprev_ket, prepareArbitraryStateCircuit_eval k' vp hvp_norm, inner_ket_eq_ofLp,
        tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, ket_apply, ket_apply, ket_apply]
      have hout_iff : (∀ z, (∀ i, prepRecEmb k' i ≠ z) →
            w z = zeroBits ((k' + 2) + (k' + 2)) z) ↔
          (w ⟨k' + 1, by omega⟩ = false ∧ w ⟨(k' + 2) + (k' + 1), by omega⟩ = false) := by
        constructor
        · intro hall
          refine ⟨?_, ?_⟩
          · have h1 := hall ⟨k' + 1, by omega⟩ (fun i hi ↦ by
              have hiLt := i.isLt
              have hval := congrArg Fin.val hi; rw [prepRecEmb_val] at hval
              dsimp only at hval
              split_ifs at hval <;> omega)
            simpa [zeroBits_apply] using h1
          · have h2 := hall ⟨(k' + 2) + (k' + 1), by omega⟩ (fun i hi ↦ by
              have hiLt := i.isLt
              have hval := congrArg Fin.val hi; rw [prepRecEmb_val] at hval
              dsimp only at hval
              split_ifs at hval <;> omega)
            simpa [zeroBits_apply] using h2
        · rintro ⟨hf1, hf2⟩ z hnot
          have hzLt := z.isLt
          rw [zeroBits_apply]
          by_cases hz1 : z.val < k' + 1
          · exact absurd (Fin.ext (by rw [prepRecEmb_val]; simp [hz1])) (hnot ⟨z.val, by omega⟩)
          · by_cases hz2 : z.val = k' + 1
            · have : z = ⟨k' + 1, by omega⟩ := Fin.ext hz2; rwa [this]
            · by_cases hz3 : z.val < (k' + 2) + (k' + 1)
              · refine absurd ?_ (hnot ⟨(k' + 1) + (z.val - (k' + 2)), by omega⟩)
                apply Fin.ext
                rw [prepRecEmb_val]
                have hge : ¬ ((k' + 1) + (z.val - (k' + 2)) < k' + 1) := by omega
                simp only [hge, ↓reduceIte]; omega
              · have : z = ⟨(k' + 2) + (k' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [this]
      have hsys_eq : (splitBitsEquiv (k' + 1) (k' + 1) (w ∘ prepRecEmb k')).1 =
          (splitBitsEquiv (k' + 1) 1 (splitBitsEquiv (k' + 2) (k' + 2) w).1).1 := by
        ext i
        rw [splitBitsEquiv_fst_apply, Function.comp_apply, splitBitsEquiv_fst_apply,
          splitBitsEquiv_fst_apply]
        congr 1; exact Fin.ext (by rw [prepRecEmb_val]; simp [i.isLt])
      rw [hsys_eq]
      by_cases hout : ∀ z, (∀ i, prepRecEmb k' i ≠ z) → w z = zeroBits ((k' + 2) + (k' + 2)) z
      · obtain ⟨hf1, hf2⟩ := hout_iff.mp hout
        have hbit : (splitBitsEquiv (k' + 1) 1 (splitBitsEquiv (k' + 2) (k' + 2) w).1).2 =
            fun _ : Fin 1 ↦ false := by
          ext i; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
          rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply]
          have hw1 : Fin.castAdd (k' + 2) (Fin.natAdd (k' + 1) (0 : Fin 1)) =
              ⟨k' + 1, by omega⟩ := Fin.ext (by simp)
          rwa [hw1]
        have hanc_iff : (splitBitsEquiv (k' + 1) (k' + 1) (w ∘ prepRecEmb k')).2 =
              zeroBits (k' + 1) ↔
            (splitBitsEquiv (k' + 2) (k' + 2) w).2 = zeroBits (k' + 2) := by
          constructor
          · intro h; ext j
            rw [splitBitsEquiv_snd_apply, zeroBits_apply]
            by_cases hj : j.val < k' + 1
            · have h1 := congrFun h ⟨j.val, hj⟩
              rw [splitBitsEquiv_snd_apply, Function.comp_apply, zeroBits_apply] at h1
              have hw1 : prepRecEmb k' (Fin.natAdd (k' + 1) ⟨j.val, hj⟩) =
                  Fin.natAdd (k' + 2) j := by
                apply Fin.ext; rw [prepRecEmb_val, Fin.val_natAdd, Fin.val_natAdd]
                dsimp only; split_ifs <;> omega
              rwa [hw1] at h1
            · have hw1 : Fin.natAdd (k' + 2) j = ⟨(k' + 2) + (k' + 1), by omega⟩ :=
                Fin.ext (by simp; omega)
              rwa [hw1]
          · intro h; ext j
            rw [splitBitsEquiv_snd_apply, Function.comp_apply, zeroBits_apply]
            have h1 := congrFun h ⟨j.val, by omega⟩
            rw [splitBitsEquiv_snd_apply, zeroBits_apply] at h1
            have hw1 : prepRecEmb k' (Fin.natAdd (k' + 1) j) =
                Fin.natAdd (k' + 2) ⟨j.val, by omega⟩ := by
              apply Fin.ext; rw [prepRecEmb_val, Fin.val_natAdd, Fin.val_natAdd]
              dsimp only; split_ifs <;> omega
            rwa [hw1]
        simp only [eq_true hout, eq_true hbit, ↓reduceIte, mul_one]
        by_cases ha : (splitBitsEquiv (k' + 2) (k' + 2) w).2 = zeroBits (k' + 2)
        · simp [hanc_iff.mpr ha, ha]
        · have ha' : (splitBitsEquiv (k' + 1) (k' + 1) (w ∘ prepRecEmb k')).2 ≠ zeroBits (k' + 1) :=
            fun h ↦ ha (hanc_iff.mp h)
          simp [ha, ha']
      · simp only [eq_false hout, ↓reduceIte]
        have hnot_and :
            ¬ (w ⟨k' + 1, by omega⟩ = false ∧ w ⟨(k' + 2) + (k' + 1), by omega⟩ = false) :=
          fun h ↦ hout (hout_iff.mpr h)
        by_cases hb1 : w ⟨k' + 1, by omega⟩ = false
        · have hb2 : w ⟨(k' + 2) + (k' + 1), by omega⟩ ≠ false := fun h2 ↦ hnot_and ⟨hb1, h2⟩
          have hanc_ne : (splitBitsEquiv (k' + 2) (k' + 2) w).2 ≠ zeroBits (k' + 2) := fun h ↦ by
            have h2 := congrFun h ⟨k' + 1, by omega⟩
            rw [splitBitsEquiv_snd_apply, zeroBits_apply] at h2
            have hw1 : Fin.natAdd (k' + 2) (⟨k' + 1, by omega⟩ : Fin (k' + 2)) =
                ⟨(k' + 2) + (k' + 1), by omega⟩ := Fin.ext (by simp; omega)
            rw [hw1] at h2; exact hb2 h2
          simp [hanc_ne]
        · have hbit_ne : (splitBitsEquiv (k' + 1) 1 (splitBitsEquiv (k' + 2) (k' + 2) w).1).2 ≠
              fun _ : Fin 1 ↦ false := fun h ↦ by
            have h1 := congrFun h (0 : Fin 1)
            rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply] at h1
            have hw1 : Fin.castAdd (k' + 2) (Fin.natAdd (k' + 1) (0 : Fin 1)) =
                ⟨k' + 1, by omega⟩ := Fin.ext (by simp)
            rw [hw1] at h1; exact hb1 h1
          simp [hbit_ne]
    rw [hrec_act]
    -- Step 2: action of `prepLevelAux v num` by induction on `num ≤ 2^(k'+1)`
    have haux_eval : ∀ (num : ℕ) (hnum : num ≤ 2 ^ (k' + 1)),
        OracleCircuit.eval (prepLevelAux (oracles := oracles) v num hnum)
          (tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
            (tensorQubits (n₁ := k' + 1) (n₂ := 1) vp (ket (fun _ : Fin 1 ↦ false)))
            (ket (zeroBits (k' + 2)))) =
        tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
          (∑ x : Fin (k' + 1) → Bool,
            if bitstringToNat x < num then
              v.ofLp ((splitBitsEquiv (k' + 1) 1).symm (x, fun _ ↦ false)) •
                tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ false)) +
              v.ofLp ((splitBitsEquiv (k' + 1) 1).symm (x, fun _ ↦ true)) •
                tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ true))
            else
              vp.ofLp x •
                tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ false)))
          (ket (zeroBits (k' + 2))) := by
      intro num
      induction num with
      | zero =>
        intro _
        simp only [prepLevelAux, OracleCircuit.eval_nil, Nat.not_lt_zero, ↓reduceIte]
        congr 1
        conv_lhs => rw [← sum_smul_ket vp]
        rw [tensorQubits_sum_left]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [tensorQubits_smul_left]
      | succ num' ih =>
        intro hnum
        simp only [prepLevelAux, OracleCircuit.eval_append]
        rw [ih (by omega)]
        set pat := (bitstringEquivFin (k' + 1)).symm ⟨num', hnum⟩
        have hstep_ket : ∀ (x : Fin (k' + 1) → Bool) (b0 : Bool),
            OracleCircuit.eval
              (ctrlPatternGate (oracles := oracles) (splitBranchGate v pat)
                (prepLevelCtrl k') (prepLevelAnc k') (prepLevelTgt k') pat
                (prepLevel_disj k') (prepLevelAnc_inj k') (prepLevel_tgt_anc k'))
              (tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
                (tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ b0)))
                (ket (zeroBits (k' + 2)))) =
            if x = pat then
              tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
                (tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x)
                  (OracleCircuit.eval
                    (elem1 (oracles := oracles) (splitBranchGate v pat) (0 : Fin 1))
                    (ket (fun _ : Fin 1 ↦ b0))))
                (ket (zeroBits (k' + 2)))
            else
              tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
                (tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ b0)))
                (ket (zeroBits (k' + 2))) := by
          intro x b0
          rw [tensorQubits_ket, tensorQubits_ket]
          set z := (splitBitsEquiv (k' + 2) (k' + 2)).symm
            ((splitBitsEquiv (k' + 1) 1).symm (x, fun _ : Fin 1 ↦ b0), zeroBits (k' + 2))
          have hz_clean : ∀ j : Fin (k' + 1), z (prepLevelAnc k' j) = false := fun j ↦ by
            have hw : prepLevelAnc k' j = Fin.natAdd (k' + 2) ⟨j.val, by omega⟩ :=
              Fin.ext (by simp [prepLevelAnc]; omega)
            dsimp only [z]
            rw [hw, splitBitsEquiv_symm_natAdd, zeroBits_apply]
          have hz_ctrl : ∀ i : Fin (k' + 1), z (prepLevelCtrl k' i) = x i := fun i ↦ by
            have hw : prepLevelCtrl k' i = Fin.castAdd (k' + 2) (Fin.castAdd 1 i) :=
              Fin.ext (by simp [prepLevelCtrl])
            dsimp only [z]
            rw [hw, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
          rw [ctrlPatternGate_eval_ket (splitBranchGate v pat) (prepLevelCtrl k')
            (prepLevelCtrl_inj k') (prepLevelAnc k') (prepLevelTgt k') pat
            (prepLevel_disj k') (prepLevelAnc_inj k') (prepLevel_tgt_anc k')
            (prepLevel_tgt_ctrl k') z hz_clean]
          have hiff : (∀ i, z (prepLevelCtrl k' i) = pat i) ↔ x = pat := by
            simp_rw [hz_ctrl]
            exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
          by_cases hxp : x = pat
          · simp only [eq_true (hiff.mpr hxp), eq_true hxp, ↓reduceIte]
            have hmap1 : elem1 (oracles := oracles) (splitBranchGate v pat) (prepLevelTgt k') =
                OracleCircuit.mapWires (Fin.castAddEmb (k' + 2))
                  (OracleCircuit.mapWires (Fin.natAddEmb (k' + 1))
                    (elem1 (oracles := oracles) (splitBranchGate v pat) (0 : Fin 1))) := by
              rw [elem1_mapWires, elem1_mapWires]
              exact congrArg _ (Fin.ext (by dsimp [prepLevelTgt]; simp))
            have hz_back : ket z =
                tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
                  (tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket x) (ket (fun _ : Fin 1 ↦ b0)))
                  (ket (zeroBits (k' + 2))) := by
              rw [tensorQubits_ket, tensorQubits_ket]
            rw [hz_back, hmap1, eval_mapWires_castAddEmb, eval_mapWires_natAddEmb]
          · simp only [eq_false (fun h ↦ hxp (hiff.mp h)), eq_false hxp, ↓reduceIte]
        rw [tensorQubits_sum_left, tensorQubits_sum_left, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hpat_nat : bitstringToNat pat = num' := by
          have := Equiv.apply_symm_apply (bitstringEquivFin (k' + 1)) ⟨num', hnum⟩
          rw [← bitstringEquivFin_apply_val]
          exact congrArg Fin.val this
        have hxp_iff : x = pat ↔ bitstringToNat x = num' := by
          constructor
          · rintro rfl; exact hpat_nat
          · intro h
            have hfin : bitstringEquivFin (k' + 1) x = bitstringEquivFin (k' + 1) pat :=
              Fin.ext (by rw [bitstringEquivFin_apply_val, bitstringEquivFin_apply_val]; omega)
            exact (bitstringEquivFin (k' + 1)).injective hfin
        by_cases hlt : bitstringToNat x < num'
        · have hlt' : bitstringToNat x < num' + 1 := by omega
          have hne : x ≠ pat := fun h ↦ by have := hxp_iff.mp h; omega
          simp only [eq_true hlt, eq_true hlt', ↓reduceIte, tensorQubits_add_left,
            tensorQubits_smul_left, map_add, map_smul, hstep_ket, eq_false hne]
        · by_cases heq : bitstringToNat x = num'
          · have hlt' : bitstringToNat x < num' + 1 := by omega
            have hxp : x = pat := hxp_iff.mpr heq
            simp only [eq_false hlt, eq_true hlt', ↓reduceIte, tensorQubits_smul_left, map_smul,
              hstep_ket, eq_true hxp]
            subst hxp
            rw [← tensorQubits_smul_left, ← tensorQubits_smul_right]
            have hbr := splitBranchGate_apply_zero (oracles := oracles) v pat
              (Real.sqrt
                (‖v.ofLp ((splitBitsEquiv (k' + 1) 1).symm (pat, fun _ ↦ false))‖ ^ 2 +
                 ‖v.ofLp ((splitBitsEquiv (k' + 1) 1).symm (pat, fun _ ↦ true))‖ ^ 2)) rfl
            change tensorQubits (n₁ := k' + 2) (n₂ := k' + 2)
                (tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket pat)
                  ((((Real.sqrt _ : ℝ) : ℂ)) • _)) (ket (zeroBits (k' + 2))) = _
            have hadd : ∀ a b : Qubits 1,
                tensorQubits (n₁ := k' + 1) (n₂ := 1) (ket pat) (a + b) =
                  tensorQubits (ket pat) a + tensorQubits (ket pat) b := by
              intro a b; ext w; simp [tensorQubits_ofLp, mul_add]
            rw [hbr, hadd, tensorQubits_smul_right, tensorQubits_smul_right]
          · have hlt' : ¬ bitstringToNat x < num' + 1 := by omega
            have hne : x ≠ pat := fun h ↦ heq (hxp_iff.mp h)
            simp only [eq_false hlt, eq_false hlt', ↓reduceIte, tensorQubits_smul_left, map_smul,
              hstep_ket, eq_false hne]
    rw [haux_eval (2 ^ (k' + 1)) le_rfl]
    congr 1
    ext z
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hlt_all : ∀ x : Fin (k' + 1) → Bool, bitstringToNat x < 2 ^ (k' + 1) :=
      fun x ↦ by rw [← bitstringEquivFin_apply_val]; exact (bitstringEquivFin (k' + 1) x).isLt
    simp only [hlt_all, ↓reduceIte, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, tensorQubits_ofLp, ket_apply]
    set p := splitBitsEquiv (k' + 1) 1 z
    rw [Finset.sum_eq_single p.1]
    · simp only [↓reduceIte, one_mul]
      cases hp2 : p.2 0
      · have hpf : p.2 = fun _ ↦ false := by ext i; fin_cases i; exact hp2
        have hne : (fun _ : Fin 1 ↦ false) ≠ fun _ ↦ true := fun h ↦ by
          have := congrFun h 0; simp at this
        simp only [hpf, ↓reduceIte, hne, mul_one, mul_zero, add_zero]
        have hback : (splitBitsEquiv (k' + 1) 1).symm (p.1, fun _ ↦ false) = z := by
          rw [← hpf]; exact Equiv.symm_apply_apply (splitBitsEquiv (k' + 1) 1) z
        exact congrArg v.ofLp hback
      · have hpt : p.2 = fun _ ↦ true := by ext i; fin_cases i; exact hp2
        have hne : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
          have := congrFun h 0; simp at this
        simp only [hpt, ↓reduceIte, hne, mul_one, mul_zero, zero_add]
        have hback : (splitBitsEquiv (k' + 1) 1).symm (p.1, fun _ ↦ true) = z := by
          rw [← hpt]; exact Equiv.symm_apply_apply (splitBitsEquiv (k' + 1) 1) z
        exact congrArg v.ofLp hback
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ p.1) h

/-! ### Centered QFT (`Z_0 ++ qftCircuit q ++ Z_0`) for `p_j = -L + j Δp`, `η_k = (π/L)(k - N/2)` -/

/-- Centered spatial grid point `p_j = -L + j * (2 L / N)` (`main.tex:155`). -/
noncomputable def spatialGrid (N : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  -L + (j : ℝ) * (2 * L / (N : ℝ))

theorem spatialGrid_apply (N : ℕ) (L : ℝ) (j : ℕ) :
    spatialGrid N L j = -L + (j : ℝ) * (2 * L / (N : ℝ)) := by
  rfl

/-- Centered QFT circuit `Z_0 ++ qftCircuit q ++ Z_0` (`0` queries, `≤ q*(q+1)/2 + 2` gates). -/
noncomputable def centeredQftCircuit {oracles : Set (Σ d, Gate d)} (q : ℕ) (hq : 1 ≤ q) :
    OracleCircuit oracles q :=
  elem1 (gatePhase Real.pi) ⟨0, hq⟩ ++ qftCircuit q ++ elem1 (gatePhase Real.pi) ⟨0, hq⟩

theorem queryCount_centeredQftCircuit {oracles : Set (Σ d, Gate d)} (q : ℕ) (hq : 1 ≤ q) :
    OracleCircuit.queryCount (centeredQftCircuit (oracles := oracles) q hq) = 0 := by
  simp [centeredQftCircuit, queryCount_qftCircuit]

theorem gateCount_centeredQftCircuit_le {oracles : Set (Σ d, Gate d)} (q : ℕ) (hq : 1 ≤ q) :
    OracleCircuit.gateCount (centeredQftCircuit (oracles := oracles) q hq) ≤
      q * q + q + 2 := by
  simp only [centeredQftCircuit, OracleCircuit.gateCount_append, gateCount_elem1]
  have h1 := gateCount_qftCircuit_le (oracles := oracles) q
  omega

/-- Helper: `elem1 (gatePhase π) 0` multiplies `|x⟩` by `(-1)^{bitstringToNat x}`. -/
private theorem elem1_gatePhase_pi_lsb {oracles : Set (Σ d, Gate d)} (q : ℕ) (hq : 1 ≤ q)
    (x : Fin q → Bool) :
    OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase Real.pi) ⟨0, hq⟩) (ket x) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (bitstringToNat x : ℂ)) • ket x := by
  rw [elem1_eval_ket]
  have hparity : Complex.exp (Complex.I * (Real.pi : ℂ) * (bitstringToNat x : ℂ)) =
      if x ⟨0, hq⟩ then (-1 : ℂ) else 1 := by
    have hdecomp : bitstringToNat x = (if x ⟨0, hq⟩ then 1 else 0) +
        2 * ∑ r ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q),
          if x r then 2 ^ (r.val - 1) else 0 := by
      rw [bitstringToNat_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hq⟩ : Fin q))]
      simp only [pow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hr (Fin.ext h0)
      split_ifs
      · rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      · simp
    set M : ℕ := ∑ r ∈ Finset.univ.erase (⟨0, hq⟩ : Fin q), if x r then 2 ^ (r.val - 1) else 0
    rw [hdecomp, Nat.cast_add, mul_add, Complex.exp_add]
    have h2M : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * M : ℕ) : ℂ)) = 1 := by
      have heq : Complex.I * (Real.pi : ℂ) * ((2 * M : ℕ) : ℂ) =
          (M : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq, Complex.exp_nat_mul_two_pi_mul_I]
    rw [h2M, mul_one]
    cases x ⟨0, hq⟩
    · simp
    · simp only [↓reduceIte, Nat.cast_one, mul_one]
      rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [hparity]
  cases hx : x ⟨0, hq⟩
  · have hupd : Function.update x ⟨0, hq⟩ false = x := Function.update_eq_self_iff.mpr hx.symm
    have hne : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [gatePhase_apply, hupd, hne]
  · have hupd : Function.update x ⟨0, hq⟩ true = x := Function.update_eq_self_iff.mpr hx.symm
    have hne : (fun _ : Fin 1 ↦ false) ≠ fun _ ↦ true := fun h ↦ by
      have := congrFun h 0; simp at this
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    simp [gatePhase_apply, hupd, hne, hexp]

/-- **Exact centered Fourier transform kernel for `q ≥ 2`**:
`(centeredQftCircuit q).eval |j⟩` has `k`-th amplitude
`(1 / √(2^q)) * exp(i * freqGrid (2^q) L k * spatialGrid (2^q) L j)`. -/
theorem centeredQftCircuit_eval_ket {oracles : Set (Σ d, Gate d)} {q : ℕ} (hq : 2 ≤ q)
    {L : ℝ} (hL : L ≠ 0) (j k : Fin q → Bool) :
    (OracleCircuit.eval (centeredQftCircuit (oracles := oracles) q (by omega)) (ket j)).ofLp k =
      (((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((freqGrid (2 ^ q) L (bitstringEquivFin q k) *
            spatialGrid (2 ^ q) L (bitstringToNat j) : ℝ) : ℂ)) := by
  unfold centeredQftCircuit
  simp only [OracleCircuit.eval_append, elem1_gatePhase_pi_lsb q (by omega) j, map_smul]
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [← sum_smul_ket (OracleCircuit.eval (qftCircuit (oracles := oracles) q) (ket j)),
    map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [map_smul, elem1_gatePhase_pi_lsb q (by omega), WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, mul_one, qftCircuit_eval_ket_apply, Cslib.Quantum.qft_apply_eq_exp,
      bitstringEquivZMod_val]
    rw [div_eq_inv_mul]
    have hphase :
        Complex.exp (Complex.I * (Real.pi : ℂ) * (bitstringToNat j : ℂ)) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (bitstringToNat k : ℂ) *
            (bitstringToNat j : ℂ) / ((2 ^ q : ℕ) : ℂ)) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (bitstringToNat k : ℂ))) =
        Complex.exp (Complex.I *
          ((freqGrid (2 ^ q) L (bitstringEquivFin q k) *
            spatialGrid (2 ^ q) L (bitstringToNat j) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hdiv4 : ∃ M : ℕ, 2 ^ q = 4 * M := by
        refine ⟨2 ^ (q - 2), ?_⟩
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hq]
      obtain ⟨M, hM⟩ := hdiv4
      have hexp_diff :
          Complex.I *
              ((freqGrid (2 ^ q) L (bitstringEquivFin q k) *
                spatialGrid (2 ^ q) L (bitstringToNat j) : ℝ) : ℂ) =
          (Complex.I * (Real.pi : ℂ) * (bitstringToNat j : ℂ) +
            (2 * (Real.pi : ℂ) * Complex.I * (bitstringToNat k : ℂ) * (bitstringToNat j : ℂ) /
              ((2 ^ q : ℕ) : ℂ) +
            Complex.I * (Real.pi : ℂ) * (bitstringToNat k : ℂ))) -
          ((bitstringToNat j + bitstringToNat k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [freqGrid_apply]
        dsimp only [spatialGrid]
        have hval_k : ((bitstringEquivFin q k).val : ℝ) = (bitstringToNat k : ℝ) := by
          rw [bitstringEquivFin_apply_val]
        rw [hval_k]
        have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
        have h2q : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hMc : (2 : ℂ) ^ q = 4 * (M : ℂ) := by exact_mod_cast hM
        push_cast
        field_simp [hLc, h2q]
        rw [hMc]
        ring
      conv_rhs =>
        rw [hexp_diff, Complex.exp_add, Complex.exp_sub,
          Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, div_one, mul_one]
    rw [← hphase, Complex.ofReal_inv]; ring
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Exact inverse centered QFT kernel for `q ≥ 2`**:
`(centeredQftCircuit q).inv.eval |k⟩` has `j`-th amplitude
`(1 / √(2^q)) * exp(-i * freqGrid (2^q) L k * spatialGrid (2^q) L j)`. -/
theorem centeredQftCircuit_inv_eval_ket {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : L ≠ 0) (k j : Fin q → Bool) :
    (OracleCircuit.eval
        (OracleCircuit.inv hInv (centeredQftCircuit (oracles := oracles) q (by omega)))
        (ket k)).ofLp j =
      (((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((freqGrid (2 ^ q) L (bitstringEquivFin q k) *
            spatialGrid (2 ^ q) L (bitstringToNat j) : ℝ) : ℂ)) := by
  set F := centeredQftCircuit (oracles := oracles) q (by omega)
  have hadj : (OracleCircuit.eval (OracleCircuit.inv hInv F) (ket k)).ofLp j =
      star ((OracleCircuit.eval F (ket j)).ofLp k) := by
    rw [← inner_ket_eq_ofLp, ← inner_ket_eq_ofLp]
    have hmove : inner ℂ (ket j) (OracleCircuit.eval (OracleCircuit.inv hInv F) (ket k)) =
        inner ℂ (OracleCircuit.eval F (ket j)) (ket k) := by
      rw [← (OracleCircuit.eval F).inner_map_map]
      have hc : OracleCircuit.eval F (OracleCircuit.eval (OracleCircuit.inv hInv F) (ket k)) =
          ket k := by
        rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
          OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
      rw [hc]
    rw [hmove, ← inner_conj_symm]; rfl
  rw [hadj, centeredQftCircuit_eval_ket hq hL j k, star_mul', Complex.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_comm]

/-! ### Exact dyadic bit-prefix for the spatial post-selection window `p_j ∈ [1, 2)` -/

/-- The `ℓ + 1` top bit positions `q - 1 - i` (`i : Fin (ℓ + 1)`) of a `q`-qubit spatial register
(`q ≥ ℓ + 2`). -/
def dyadicPrefixWires (q ℓ : ℕ) (hq : ℓ + 2 ≤ q) (i : Fin (ℓ + 1)) : Fin q :=
  ⟨q - 1 - i.val, by omega⟩

/-- Exact `(ℓ + 1)`-bit pattern selecting `p_j ∈ [1, 2)` on `[-2^ℓ, 2^ℓ)`:
MSB `q - 1` is `true`, next `ℓ - 1` bits are `false`, and bit `q - 1 - ℓ` is `true`.
(For `ℓ = 0`, `p_j ∈ [0, 1)` is selected by MSB = `true`, or for `ℓ ≥ 1`, `p_j ∈ [1, 2)`.) -/
def dyadicIntervalPat (ℓ : ℕ) (i : Fin (ℓ + 1)) : Bool :=
  decide (i.val = 0 ∨ i.val = ℓ)

theorem dyadicPrefixWires_injective (q ℓ : ℕ) (hq : ℓ + 2 ≤ q) :
    Function.Injective (dyadicPrefixWires q ℓ hq) := by
  intro i j h
  have hval := congrArg Fin.val h
  dsimp [dyadicPrefixWires] at hval
  exact Fin.ext (by omega)

/-- **Exact characterization of the dyadic post-selection window `[1, 2)`** (`ℓ ≥ 1`, `L = 2^ℓ`,
`q ≥ ℓ + 2`): a spatial basis state `j : Fin q → Bool` matches `dyadicIntervalPat ℓ` on the top
`ℓ + 1` wires if and only if `1 ≤ spatialGrid (2^q) (2^ℓ) (bitstringToNat j) < 2`. -/
theorem dyadicInterval_iff {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hq : ℓ + 2 ≤ q) (j : Fin q → Bool) :
    (∀ i : Fin (ℓ + 1), j (dyadicPrefixWires q ℓ hq i) = dyadicIntervalPat ℓ i) ↔
      (1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) ∧
      spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) < 2 := by
  set lo := q - 1 - ℓ
  have hlo : lo + ℓ + 1 = q := by omega
  have hgrid_iff :
      ((1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) ∧
       spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) < 2) ↔
      (2 ^ (q - 1) + 2 ^ lo ≤ bitstringToNat j ∧
       bitstringToNat j < 2 ^ (q - 1) + 2 ^ (lo + 1)) := by
    dsimp only [spatialGrid]
    have h2q : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
    have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hscale : (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) = ((2 : ℝ) ^ lo)⁻¹ := by
      push_cast
      have hexp : (2 : ℝ) ^ q = (2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hexp]
      field_simp
    have hL_eq : (2 : ℝ) ^ ℓ = (2 ^ (q - 1) : ℝ) * ((2 : ℝ) ^ lo)⁻¹ := by
      have hexp : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ lo := by
        rw [← pow_add]; congr 1; omega
      rw [hexp]; field_simp
    have hgrid_eq : -((2 : ℝ) ^ ℓ) +
        (bitstringToNat j : ℝ) * (2 * (2 : ℝ) ^ ℓ / ((2 ^ q : ℕ) : ℝ)) =
        ((bitstringToNat j : ℝ) - (2 ^ (q - 1) : ℝ)) / (2 : ℝ) ^ lo := by
      rw [hscale, hL_eq]; ring
    rw [hgrid_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo),
      div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo), one_mul]
    have h2lo1 : (2 : ℝ) * (2 : ℝ) ^ lo = ((2 ^ (lo + 1) : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [h2lo1]
    constructor
    · rintro ⟨h1, h2⟩
      push_cast at h2
      have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by
        push_cast; linarith
      have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : ((2 ^ (q - 1) + 2 ^ lo : ℕ) : ℝ) ≤ (bitstringToNat j : ℝ) := by exact_mod_cast h1
      have h2' : (bitstringToNat j : ℝ) < ((2 ^ (q - 1) + 2 ^ (lo + 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h1' h2'
      refine ⟨by linarith, ?_⟩
      push_cast; linarith
  rw [hgrid_iff]
  have hdecomp : bitstringToNat j =
      (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.val < lo), if j r then 2 ^ r.val else 0) +
      ∑ i : Fin (ℓ + 1), if j (dyadicPrefixWires q ℓ hq i) then 2 ^ (q - 1 - i.val) else 0 := by
    rw [bitstringToNat_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin q ↦ r.val < lo)]
    congr 1
    symm
    refine Finset.sum_nbij (fun i ↦ dyadicPrefixWires q ℓ hq i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [dyadicPrefixWires]; omega⟩
    · intro i₁ _ i₂ _ h; exact dyadicPrefixWires_injective q ℓ hq h
    · intro r hr
      have hge : lo ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
      exact ⟨⟨q - 1 - r.val, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [dyadicPrefixWires]; omega)⟩
    · intro i _; rfl
  have hlow_lt : (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.val < lo),
      if j r then 2 ^ r.val else 0) < 2 ^ lo := by
    have hsum_le : (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.val < lo),
        if j r then 2 ^ r.val else 0) ≤ ∑ s ∈ Finset.range lo, 2 ^ s := by
      have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.val < lo),
          if j r then 2 ^ r.val else 0) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ r.val < lo), 2 ^ r.val :=
        Finset.sum_le_sum fun r _ ↦ by split_ifs <;> simp
      refine le_trans h1 (le_of_eq ?_)
      refine Finset.sum_nbij (fun r : Fin q ↦ r.val) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro s hs
        have hlt := Finset.mem_range.mp hs
        exact ⟨⟨s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro _ _; rfl
    have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, 2 ^ s + 1 = 2 ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := hgeom lo
    omega
  constructor
  · intro hall
    have hhi : (∑ i : Fin (ℓ + 1),
        if j (dyadicPrefixWires q ℓ hq i) then 2 ^ (q - 1 - i.val) else 0) =
        2 ^ (q - 1) + 2 ^ lo := by
      have h0 : (⟨0, by omega⟩ : Fin (ℓ + 1)) ≠ ⟨ℓ, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (ℓ + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (ℓ + 1))).erase ⟨ℓ, by omega⟩,
          (if j (dyadicPrefixWires q ℓ hq i) then 2 ^ (q - 1 - i.val) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne1 : i.val ≠ ℓ := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hne0 : i.val ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        rw [hall i, dyadicIntervalPat]
        simp [hne0, hne1]
      rw [hrest, add_zero, hall ⟨0, by omega⟩, hall ⟨ℓ, by omega⟩]
      simp only [dyadicIntervalPat, true_or, or_true, decide_true, ↓reduceIte, Nat.sub_zero, lo]
    rw [hdecomp, hhi]
    have h2lo : 2 ^ (lo + 1) = 2 ^ lo + 2 ^ lo := by rw [pow_succ]; ring
    omega
  · rintro ⟨hge, hlt⟩
    -- Prove by contradiction from the unique binary representation in `hdecomp`
    have htop : (∑ i : Fin (ℓ + 1),
        if j (dyadicPrefixWires q ℓ hq i) then 2 ^ (q - 1 - i.val) else 0) =
        2 ^ (q - 1) + 2 ^ lo := by
      have hdvd : 2 ^ lo ∣ ∑ i : Fin (ℓ + 1),
          if j (dyadicPrefixWires q ℓ hq i) then 2 ^ (q - 1 - i.val) else 0 := by
        refine Finset.dvd_sum fun i _ ↦ ?_
        split_ifs
        · exact Nat.pow_dvd_pow 2 (by omega)
        · exact dvd_zero _
      obtain ⟨c, hc⟩ := hdvd
      have h2lo1 : 2 ^ (lo + 1) = 2 * 2 ^ lo := by rw [pow_succ]; ring
      have h2q1 : 2 ^ (q - 1) = 2 ^ ℓ * 2 ^ lo := by rw [← pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ lo := Nat.two_pow_pos lo
      have hc_lo : 2 ^ ℓ + 1 ≤ c := by
        have h1 : 2 ^ lo * 2 ^ ℓ < 2 ^ lo * c := by nlinarith
        have h2 : 2 ^ ℓ < c := Nat.lt_of_mul_lt_mul_left h1
        omega
      have hc_hi : c ≤ 2 ^ ℓ + 1 := by
        have hsum : 2 ^ lo * (2 ^ ℓ + 2) = 2 ^ (q - 1) + 2 ^ (lo + 1) := by
          rw [h2q1, h2lo1]; ring
        have h1 : 2 ^ lo * c < 2 ^ lo * (2 ^ ℓ + 2) := by omega
        have h2 : c < 2 ^ ℓ + 2 := Nat.lt_of_mul_lt_mul_left h1
        omega
      have hc_eq : c = 2 ^ ℓ + 1 := le_antisymm hc_hi hc_lo
      rw [hc, hc_eq, mul_add, mul_one, mul_comm (2 ^ lo) (2 ^ ℓ), ← h2q1]
    intro i
    by_contra hne
    by_cases hpat : dyadicIntervalPat ℓ i = true
    · have hjf : j (dyadicPrefixWires q ℓ hq i) = false := by
        cases h' : j (dyadicPrefixWires q ℓ hq i)
        · rfl
        · exact absurd (h'.trans hpat.symm) hne
      have hi_cases : i.val = 0 ∨ i.val = ℓ := by simpa [dyadicIntervalPat] using hpat
      rcases hi_cases with hi0 | hiℓ
      · -- MSB is false, so total top sum ≤ ∑_{k=1}^ℓ 2^{q-1-k} = 2^{q-1} - 2^lo < 2^{q-1} + 2^lo
        have hsum_le : (∑ k : Fin (ℓ + 1),
            if j (dyadicPrefixWires q ℓ hq k) then 2 ^ (q - 1 - k.val) else 0) ≤
            ∑ k ∈ Finset.univ.erase i, 2 ^ (q - 1 - k.val) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hjf]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
        have hub : ∑ k ∈ Finset.univ.erase i, 2 ^ (q - 1 - k.val) < 2 ^ (q - 1) := by
          have hbij : ∑ k ∈ Finset.univ.erase i, 2 ^ (q - 1 - k.val) ≤
              ∑ s ∈ Finset.range (q - 1), 2 ^ s := by
            have hsub : (Finset.univ.erase i).image (fun k : Fin (ℓ + 1) ↦ q - 1 - k.val) ⊆
                Finset.range (q - 1) := by
              intro s hs
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
              have hkne : k.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by omega))
              exact Finset.mem_range.mpr (by omega)
            rw [← Finset.sum_image (f := fun s ↦ 2 ^ s) (g := fun k : Fin (ℓ + 1) ↦ q - 1 - k.val)]
            · exact Finset.sum_le_sum_of_subset hsub
            · intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega)
          have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, 2 ^ s + 1 = 2 ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
          have := hgeom (q - 1)
          omega
        omega
      · -- Bit `lo` is false, so every remaining term is divisible by `2^(lo + 1)`!
        have hdvd2 : 2 ^ (lo + 1) ∣ ∑ k : Fin (ℓ + 1),
            if j (dyadicPrefixWires q ℓ hq k) then 2 ^ (q - 1 - k.val) else 0 := by
          refine Finset.dvd_sum fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki; simp [hjf]
          · split_ifs
            · have hklt : k.val < ℓ := by
                have : k.val ≠ ℓ := fun h ↦ hki (Fin.ext (by omega))
                omega
              exact Nat.pow_dvd_pow 2 (by omega)
            · exact dvd_zero _
        rw [htop] at hdvd2
        have hdvd_q1 : 2 ^ (lo + 1) ∣ 2 ^ (q - 1) := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_lo : 2 ^ (lo + 1) ∣ 2 ^ lo := (Nat.dvd_add_right hdvd_q1).mp hdvd2
        have hle : 2 ^ (lo + 1) ≤ 2 ^ lo := Nat.le_of_dvd (Nat.two_pow_pos lo) hdvd_lo
        have : 2 ^ (lo + 1) = 2 * 2 ^ lo := by rw [pow_succ]; ring
        have := Nat.two_pow_pos lo
        omega
    · have hpatf : dyadicIntervalPat ℓ i = false := Bool.eq_false_iff.mpr hpat
      have hjt : j (dyadicPrefixWires q ℓ hq i) = true := by
        cases h' : j (dyadicPrefixWires q ℓ hq i)
        · exact absurd (h'.trans hpatf.symm) hne
        · rfl
      have hne0 : i.val ≠ 0 := fun h0 ↦ by simp [dyadicIntervalPat, h0] at hpatf
      have hneℓ : i.val ≠ ℓ := fun h1 ↦ by simp [dyadicIntervalPat, h1] at hpatf
      -- `0 < i.val < ℓ` gives `q - 1 - i.val ≥ lo + 1`; split on whether MSB is set.
      by_cases hmsb : j (dyadicPrefixWires q ℓ hq ⟨0, by omega⟩) = true
      · have hi_ne_0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hne0 (congrArg Fin.val h)
        have hge2 : 2 ^ (q - 1) + 2 ^ (q - 1 - i.val) ≤
            ∑ k : Fin (ℓ + 1),
              if j (dyadicPrefixWires q ℓ hq k) then 2 ^ (q - 1 - k.val) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (ℓ + 1))),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne_0, Finset.mem_univ i⟩),
            hmsb, hjt]
          simp only [↓reduceIte, Nat.sub_zero]
          omega
        have hpow_ge : 2 ^ (lo + 1) ≤ 2 ^ (q - 1 - i.val) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ (lo + 1) = 2 * 2 ^ lo := by rw [pow_succ]; ring
        have := Nat.two_pow_pos lo
        omega
      · have hmsbf : j (dyadicPrefixWires q ℓ hq ⟨0, by omega⟩) = false :=
          Bool.eq_false_iff.mpr hmsb
        have hsum_le : (∑ k : Fin (ℓ + 1),
            if j (dyadicPrefixWires q ℓ hq k) then 2 ^ (q - 1 - k.val) else 0) ≤
            ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (ℓ + 1)), 2 ^ (q - 1 - k.val) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (ℓ + 1))), hmsbf]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
        have hub : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (ℓ + 1)), 2 ^ (q - 1 - k.val) <
            2 ^ (q - 1) := by
          have hbij : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (ℓ + 1)), 2 ^ (q - 1 - k.val) ≤
              ∑ s ∈ Finset.range (q - 1), 2 ^ s := by
            have hsub : (Finset.univ.erase (⟨0, by omega⟩ : Fin (ℓ + 1))).image
                (fun k : Fin (ℓ + 1) ↦ q - 1 - k.val) ⊆ Finset.range (q - 1) := by
              intro s hs
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
              have hkne : k.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
              exact Finset.mem_range.mpr (by omega)
            rw [← Finset.sum_image (f := fun s ↦ 2 ^ s) (g := fun k : Fin (ℓ + 1) ↦ q - 1 - k.val)]
            · exact Finset.sum_le_sum_of_subset hsub
            · intro a _ b _ h; dsimp only at h; exact Fin.ext (by omega)
          have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, 2 ^ s + 1 = 2 ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
          have := hgeom (q - 1)
          omega
        omega

end Papers.arxiv_2212_13969
