module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Papers.arxiv_2209_09711.Defs
public import Papers.arxiv_2209_09711.PLSA
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Bitwise

/-!
# Binary-Addition-Tree Algorithm (BAT) and Decimal Bijections (`arXiv:2209.09711`, §3.1, §4.2)

This module formalizes the backward and forward Binary-Addition-Tree algorithms (BAT), the unique
decimal bijections $\mathrm{Dec}$ and $\mathrm{Dec}^{-1}$ between state vectors and indices
(Section 4.2, Eqs. (2)–(5)), the exact $O(2^m)$ step-complexity bound (Section 3.1), and the
exactness of BAT + PLSA for computing binary-state network reliability $R(G)$ (Eq. (1)).

It builds directly on `Cslib.BitString`, `Cslib.BitString.equivFin`, `Cslib.BitString.increment`,
`Cslib.BitString.lsbValue`, and `Cslib.BitString.binaryValue` from `Cslib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2209_09711.decBack`, `Papers.arxiv_2209_09711.decBackOne`,
  `Papers.arxiv_2209_09711.decBackEquiv`, `Papers.arxiv_2209_09711.decBackInv`:
  MSB-first decimal encoding and decoding for backward BAT (0-indexed and 1-indexed).
* `Papers.arxiv_2209_09711.decFwd`, `Papers.arxiv_2209_09711.decFwdOne`,
  `Papers.arxiv_2209_09711.decFwdEquiv`, `Papers.arxiv_2209_09711.decFwdInv`:
  LSB-first decimal encoding and decoding for forward BAT (directly recalling
  `Cslib.BitString.equivFin`).
* `Papers.arxiv_2209_09711.batBackScan`, `Papers.arxiv_2209_09711.batBackStep`,
  `Papers.arxiv_2209_09711.batBackStepCost`, `Papers.arxiv_2209_09711.batBackNext`,
  `Papers.arxiv_2209_09711.batBackVector`, `Papers.arxiv_2209_09711.batBackRun`:
  executable backward BAT procedure (STEP B0–B3) with exact bit-examination cost.
* `Papers.arxiv_2209_09711.batFwdNext`, `Papers.arxiv_2209_09711.batFwdVector`:
  forward BAT procedure backed by `Cslib.BitString.increment`.
* `Papers.arxiv_2209_09711.batReliability`: BAT + PLSA reliability algorithm (STEP B0–B4).

## Main results

* `batBackStep_eq_none_iff`, `batBackStep_spec`: exact verification of BAT Rules 1 and 2.
* `batBackVector_eq_decBackInv`, `decBack_batBackVector`: unique bijection between index $i$ and
  the $i$-th backward BAT vector (Section 4.2, Eqs. (2)–(3)).
* `batFwdVector_eq_decFwdInv`, `decFwd_batFwdVector`: unique bijection for forward BAT
  (Section 4.2, Eqs. (4)–(5)).
* `batBackTotalCost_eq`, `batBackTotalCost_le`: exact total bit-examination count
  $2^{m+1} - 2 \le 2 \cdot 2^m$ of backward BAT (Section 3.1, $O(2^m)$ complexity).
* `batReliability_eq_reliability`: BAT + PLSA computes the exact network reliability $R(G)$
  (Section 3.1, Eq. (1)).
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

/-! ### Backward and Forward Decimal Bijections (§2.2, §4.2 Eqs. (2)–(5)) -/

/-- 0-indexed MSB-first decimal value $\mathrm{Dec}(X) = \sum_{k=0}^{m-1} x_k 2^{m-1-k}$ of a
binary-state vector for the backward BAT (§2.2, §4.2 Eq. (2)). -/
def decBack {m : ℕ} (X : BitString m) : ℕ :=
  ∑ k : Fin m, (X k).toNat * 2 ^ (m - 1 - k.val)

/-- Sum formula for `decBack X`. -/
theorem decBack_eq_sum {m : ℕ} (X : BitString m) :
    decBack X = ∑ k : Fin m, (X k).toNat * 2 ^ (m - 1 - k.val) := by
  simp only [decBack]

/-- 1-indexed MSB-first decimal value $\mathrm{Dec}(X) + 1$ with $X_1 = \mathbf{0}$
(§4.2 Eq. (2)). -/
def decBackOne {m : ℕ} (X : BitString m) : ℕ :=
  decBack X + 1

/-- Relation between 1-indexed and 0-indexed backward decimal values. -/
theorem decBackOne_eq {m : ℕ} (X : BitString m) : decBackOne X = decBack X + 1 := by
  simp only [decBackOne]

/-- Bijection between `BitString m` and `Fin (2 ^ m)` ordered by MSB-first binary value
`decBack`, obtained by conjugating `Cslib.BitString.equivFin` with `Fin.revPerm`. -/
def decBackEquiv (m : ℕ) : BitString m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (Cslib.BitString.equivFin m)

/-- Inverse decimal conversion $\mathrm{Dec}^{-1}(i)$ for the backward BAT (§4.2 Eq. (3)). -/
def decBackInv (m : ℕ) (i : Fin (2 ^ m)) : BitString m :=
  (decBackEquiv m).symm i

/-- The numerical value of `decBackEquiv m X` equals `decBack X`. -/
theorem val_decBackEquiv {m : ℕ} (X : BitString m) :
    (decBackEquiv m X : ℕ) = decBack X := by
  simp only [decBackEquiv, Equiv.trans_apply, Cslib.BitString.val_equivFin_eq_sum,
    Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  rw [decBack, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsymm : Fin.revPerm.symm (Fin.revPerm k) = k := Fin.revPerm.symm_apply_apply k
  have hval : (Fin.revPerm k : ℕ) = m - 1 - k.val := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hsymm, hval]

/-- Strict upper bound `decBack X < 2 ^ m`. -/
theorem decBack_lt {m : ℕ} (X : BitString m) : decBack X < 2 ^ m := by
  rw [← val_decBackEquiv]
  exact (decBackEquiv m X).isLt

/-- Coordinate formula for `decBackInv`: the `k`-th bit of `decBackInv m i` is bit `m - 1 - k` of
the natural number `i`. -/
theorem decBackInv_apply (m : ℕ) (i : Fin (2 ^ m)) (k : Fin m) :
    decBackInv m i k = (i : ℕ).testBit (m - 1 - k.val) := by
  simp only [decBackInv, decBackEquiv, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
    Equiv.refl_symm, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Cslib.BitString.equivFin_symm_apply, Equiv.symm_symm, Fin.revPerm_apply, Fin.val_rev]
  have hsub : m - (k.val + 1) = m - 1 - k.val := by omega
  rw [hsub]

/-- `decBack` and `decBackInv` are right inverses. -/
@[simp]
theorem decBack_decBackInv (m : ℕ) (i : Fin (2 ^ m)) :
    decBack (decBackInv m i) = (i : ℕ) := by
  rw [← val_decBackEquiv, decBackInv, Equiv.apply_symm_apply]

/-- `decBack` and `decBackInv` are left inverses. -/
@[simp]
theorem decBackInv_decBack {m : ℕ} (X : BitString m) :
    decBackInv m ⟨decBack X, decBack_lt X⟩ = X := by
  have h : (⟨decBack X, decBack_lt X⟩ : Fin (2 ^ m)) = decBackEquiv m X :=
    Fin.ext (val_decBackEquiv X).symm
  rw [decBackInv, h, Equiv.symm_apply_apply]

/-- `decBackInv` is the left inverse of `decBackEquiv`. -/
@[simp]
theorem decBackInv_decBackEquiv {m : ℕ} (X : BitString m) :
    decBackInv m (decBackEquiv m X) = X :=
  (decBackEquiv m).symm_apply_apply X

/-- `decBackInv` is injective. -/
theorem decBackInv_injective (m : ℕ) : Function.Injective (decBackInv m) :=
  (decBackEquiv m).symm.injective

/-- Injectivity of `decBack`. -/
theorem decBack_injective {m : ℕ} : Function.Injective (@decBack m) := by
  intro X Y h
  have hEq : decBackEquiv m X = decBackEquiv m Y :=
    Fin.ext (by rw [val_decBackEquiv, val_decBackEquiv, h])
  exact (decBackEquiv m).injective hEq

/-- Bridge to `Cslib.BitString.binaryValue`: `decBack X` agrees with MSB-first `binaryValue` on
`List.ofFn X`. -/
theorem decBack_eq_binaryValue {m : ℕ} (X : BitString m) :
    decBack X = Cslib.BitString.binaryValue (List.ofFn X) := by
  rw [← val_decBackEquiv]
  have hrev : (List.ofFn (fun i : Fin m ↦ X (Fin.rev i))).reverse = List.ofFn X := by
    apply List.ext_getElem
    · simp only [List.length_reverse, List.length_ofFn]
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₂
      rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn, Fin.rev]
      congr 1
      ext
      dsimp only
      omega
  have hbin := Cslib.BitString.binaryValue_reverse_ofFn (fun i : Fin m ↦ X (Fin.rev i))
  rw [hrev] at hbin
  rw [hbin]
  rfl

/-- The all-zero vector has `decBack = 0`. -/
@[simp]
theorem decBack_allFalse (m : ℕ) : decBack (fun _ : Fin m ↦ false) = 0 := by
  simp only [decBack, Bool.toNat_false, zero_mul, Finset.sum_const_zero]

/-- In 1-indexed convention, the all-zero vector has index `1` ($X_1 = \mathbf{0}$). -/
@[simp]
theorem decBackOne_allFalse (m : ℕ) : decBackOne (fun _ : Fin m ↦ false) = 1 := by
  simp only [decBackOne, decBack_allFalse]

/-- The all-one vector has `decBack = 2 ^ m - 1`. -/
theorem decBack_allTrue_add_one (m : ℕ) :
    decBack (fun _ : Fin m ↦ true) + 1 = 2 ^ m := by
  rw [decBack_eq_binaryValue, List.ofFn_const]
  exact Cslib.BitString.binaryValue_replicate_true m

/-- `decBack` of a `Fin.cons` vector shifts the head bit by `2 ^ m`. -/
theorem decBack_cons {m : ℕ} (b : Bool) (s : BitString m) :
    decBack (Fin.cons b s : BitString (m + 1)) = b.toNat * 2 ^ m + decBack s := by
  simp only [decBack, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel,
    Nat.sub_zero, Fin.cons_succ, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : m - (k.val + 1) = m - 1 - k.val := by omega
  rw [hsub]

/-- 0-indexed LSB-first decimal value $\sum_{k=0}^{m-1} x_k 2^k$ for the forward BAT
(§4.2 Eq. (4)). -/
def decFwd {m : ℕ} (X : BitString m) : ℕ :=
  ∑ k : Fin m, (X k).toNat * 2 ^ k.val

/-- Sum formula for `decFwd X`. -/
theorem decFwd_eq_sum {m : ℕ} (X : BitString m) :
    decFwd X = ∑ k : Fin m, (X k).toNat * 2 ^ k.val := by
  simp only [decFwd]

/-- 1-indexed LSB-first decimal value for the forward BAT with $X_1 = \mathbf{0}$
(§4.2 Eq. (4)). -/
def decFwdOne {m : ℕ} (X : BitString m) : ℕ :=
  decFwd X + 1

/-- Relation between 1-indexed and 0-indexed forward decimal values. -/
theorem decFwdOne_eq {m : ℕ} (X : BitString m) : decFwdOne X = decFwd X + 1 := by
  simp only [decFwdOne]

/-- Forward BAT bijection `BitString m ≃ Fin (2 ^ m)`, directly recalling
`Cslib.BitString.equivFin`. -/
abbrev decFwdEquiv (m : ℕ) : BitString m ≃ Fin (2 ^ m) :=
  Cslib.BitString.equivFin m

/-- Inverse decimal conversion for the forward BAT (§4.2 Eq. (5)). -/
def decFwdInv (m : ℕ) (i : Fin (2 ^ m)) : BitString m :=
  (decFwdEquiv m).symm i

/-- `decFwd X` agrees with `Cslib.BitString.equivFin m X`. -/
theorem decFwd_eq_val_equivFin {m : ℕ} (X : BitString m) :
    decFwd X = (Cslib.BitString.equivFin m X : ℕ) :=
  (Cslib.BitString.val_equivFin_eq_sum X).symm

/-- `decFwd X` agrees with `Cslib.BitString.lsbValue (List.ofFn X)`. -/
theorem decFwd_eq_lsbValue {m : ℕ} (X : BitString m) :
    decFwd X = Cslib.BitString.lsbValue (List.ofFn X) := by
  rw [decFwd_eq_val_equivFin, Cslib.BitString.lsbValue_ofFn]

/-- Coordinate formula for `decFwdInv`. -/
theorem decFwdInv_apply (m : ℕ) (i : Fin (2 ^ m)) (k : Fin m) :
    decFwdInv m i k = (i : ℕ).testBit k.val :=
  Cslib.BitString.equivFin_symm_apply i k

/-- `decFwd` and `decFwdInv` are right inverses. -/
@[simp]
theorem decFwd_decFwdInv (m : ℕ) (i : Fin (2 ^ m)) :
    decFwd (decFwdInv m i) = (i : ℕ) := by
  rw [decFwd_eq_val_equivFin, decFwdInv, Equiv.apply_symm_apply]

/-! ### Backward BAT Algorithm (STEP B0–B3, §3.1) -/

/-- Recursive scan modeling STEP B1–B3 of the backward BAT (`paper.md`, §3.1): scans coordinates
right-to-left from `k - 1` down to `0`, flipping trailing `true`s to `false` until encountering
the first `false` (which is flipped to `true`), or halting with `none` if all scanned bits are
`true`. Returns `(nextVector?, bitExaminations)`. -/
def batBackScanAux {m : ℕ} (X : BitString m) : (k : ℕ) → k ≤ m → Option (BitString m) × ℕ
  | 0, _ => (none, 0)
  | k + 1, hk =>
    if X ⟨k, hk⟩ = false then
      (some (Function.update X ⟨k, hk⟩ true), 1)
    else
      let res := batBackScanAux (Function.update X ⟨k, hk⟩ false) k (Nat.le_of_succ_le hk)
      (res.1, res.2 + 1)

/-- Full backward BAT transition scan starting at $k = m$ (STEP B1–B3). -/
def batBackScan {m : ℕ} (X : BitString m) : Option (BitString m) × ℕ :=
  batBackScanAux X m le_rfl

/-- Next state vector produced by one backward BAT update, or `none` on halt (Rules 1–2). -/
def batBackStep {m : ℕ} (X : BitString m) : Option (BitString m) :=
  (batBackScan X).1

/-- Number of bit examinations performed by STEP B1–B3 on state vector `X`. -/
def batBackStepCost {m : ℕ} (X : BitString m) : ℕ :=
  (batBackScan X).2

/-- Totalized backward BAT transition (wrapping the halt state $\mathbf{1}$ back to
$\mathbf{0}$). -/
def batBackNext {m : ℕ} (X : BitString m) : BitString m :=
  (batBackStep X).getD (fun _ ↦ false)

/-- 0-indexed $i$-th vector generated by backward BAT starting from $\mathbf{0}$. -/
def batBackVector (m i : ℕ) : BitString m :=
  batBackNext^[i] (fun _ ↦ false)

/-- The initial (0-th) backward BAT vector is the all-zero vector. -/
@[simp]
theorem batBackVector_zero (m : ℕ) : batBackVector m 0 = fun _ ↦ false := by
  simp only [batBackVector, Function.iterate_zero, id_eq]

/-- 1-indexed $i$-th vector $X_i$ generated by backward BAT with $X_1 = \mathbf{0}$. -/
def batBackVectorOne (m i : ℕ) : BitString m :=
  batBackVector m (i - 1)

/-- Shift identity between 1-indexed and 0-indexed backward BAT vectors. -/
theorem batBackVectorOne_eq (m i : ℕ) : batBackVectorOne m i = batBackVector m (i - 1) := by
  simp only [batBackVectorOne]

private theorem batBackScanAux_eq_none_iff {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (X : BitString m),
      (batBackScanAux X k hk).1 = none ↔ ∀ j : Fin m, j.val < k → X j = true
  | 0, _, _ => by
    simp only [batBackScanAux, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | k + 1, hk, X => by
    rw [batBackScanAux]
    split_ifs with hXk
    · simp only [false_iff, not_forall]
      refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, ?_⟩
      rw [hXk]
      exact Bool.false_ne_true
    · have hXk_true : X ⟨k, hk⟩ = true := by
        cases h : X ⟨k, hk⟩
        · exact False.elim (hXk h)
        · rfl
      dsimp only
      rw [batBackScanAux_eq_none_iff k (Nat.le_of_succ_le hk)]
      constructor
      · intro h j hj
        by_cases hjk : j.val < k
        · have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          have hupd := h j hjk
          rwa [Function.update_of_ne hjne] at hupd
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rwa [hjeq]
      · intro h j hj
        have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        rw [Function.update_of_ne hjne]
        exact h j (Nat.lt_succ_of_lt hj)

private theorem batBackScanAux_cost_of_none {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (X : BitString m),
      (batBackScanAux X k hk).1 = none → (batBackScanAux X k hk).2 = k
  | 0, _, _, _ => rfl
  | k + 1, hk, X, hnone => by
    rw [batBackScanAux] at hnone ⊢
    split_ifs at hnone ⊢ with hXk
    dsimp only at hnone ⊢
    rw [batBackScanAux_cost_of_none k (Nat.le_of_succ_le hk) _ hnone]

private theorem batBackScanAux_some_spec {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (X Y : BitString m),
      (batBackScanAux X k hk).1 = some Y →
      ∃ p : Fin m, p.val < k ∧ X p = false ∧
        (∀ j : Fin m, p.val < j.val → j.val < k → X j = true) ∧
        Y p = true ∧
        (∀ j : Fin m, p.val < j.val → j.val < k → Y j = false) ∧
        (∀ j : Fin m, j.val < p.val ∨ k ≤ j.val → Y j = X j) ∧
        (batBackScanAux X k hk).2 = k - p.val
  | 0, _, _, _, h => by simp only [batBackScanAux, reduceCtorEq] at h
  | k + 1, hk, X, Y, h => by
    rw [batBackScanAux] at h ⊢
    split_ifs at h ⊢ with hXk
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hXk, ?_, ?_, ?_, ?_, ?_⟩
      · intro j h1 h2
        dsimp only at h1
        omega
      · exact Function.update_self ⟨k, hk⟩ true X
      · intro j h1 h2
        dsimp only at h1
        omega
      · intro j hj
        dsimp only at hj
        have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        exact Function.update_of_ne hjne true X
      · dsimp only
        omega
    · dsimp only at h ⊢
      have hXk_true : X ⟨k, hk⟩ = true := by
        cases hval : X ⟨k, hk⟩
        · exact False.elim (hXk hval)
        · rfl
      obtain ⟨p, hpk, hXp_upd, hX_mid, hYp, hY_mid, hY_out, hcost⟩ :=
        batBackScanAux_some_spec k (Nat.le_of_succ_le hk) (Function.update X ⟨k, hk⟩ false) Y h
      have hp_ne : p ≠ ⟨k, hk⟩ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      refine ⟨p, Nat.lt_succ_of_lt hpk, ?_, ?_, hYp, ?_, ?_, ?_⟩
      · rwa [Function.update_of_ne hp_ne] at hXp_upd
      · intro j h1 h2
        by_cases hjk : j.val < k
        · have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          have := hX_mid j h1 hjk
          rwa [Function.update_of_ne hjne] at this
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rwa [hjeq]
      · intro j h1 h2
        by_cases hjk : j.val < k
        · exact hY_mid j h1 hjk
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hY_out j (Or.inr (by omega)), hjeq, Function.update_self]
      · intro j hj
        have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        have hj' : j.val < p.val ∨ k ≤ j.val := by
          rcases hj with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (by omega)
        rw [hY_out j hj', Function.update_of_ne hjne]
      · omega

/-- Backward BAT Rule 2 (Section 3.1): `batBackStep X` halts (`none`) if and only if every
coordinate of `X` is `true` ($X = \mathbf{1}$). -/
theorem batBackStep_eq_none_iff {m : ℕ} (X : BitString m) :
    batBackStep X = none ↔ X = fun _ ↦ true := by
  rw [batBackStep, batBackScan, batBackScanAux_eq_none_iff]
  constructor
  · intro h
    funext j
    exact h j j.isLt
  · rintro rfl j _
    rfl

/-- Halt-state bit-examination cost: scanning $\mathbf{1}$ examines all `m` coordinates. -/
theorem batBackStepCost_allTrue (m : ℕ) :
    batBackStepCost (fun _ : Fin m ↦ true) = m :=
  batBackScanAux_cost_of_none m le_rfl _ ((batBackStep_eq_none_iff _).mpr rfl)

/-- Backward BAT Rule 1 (Section 3.1): when `batBackStep X = some Y`, there is a unique rightmost
zero coordinate `p` of `X` which is flipped to `true` in `Y`, all coordinates after `p` are set
to `false`, all coordinates before `p` are unchanged, and STEP B1–B3 performs `m - p` bit
examinations. -/
theorem batBackStep_spec {m : ℕ} {X Y : BitString m} (h : batBackStep X = some Y) :
    ∃ p : Fin m, X p = false ∧
      (∀ j : Fin m, p.val < j.val → X j = true) ∧
      Y p = true ∧
      (∀ j : Fin m, p.val < j.val → Y j = false) ∧
      (∀ j : Fin m, j.val < p.val → Y j = X j) ∧
      batBackStepCost X = m - p.val := by
  obtain ⟨p, -, hXp, hXhi, hYp, hYhi, hYout, hcost⟩ :=
    batBackScanAux_some_spec m le_rfl X Y h
  exact ⟨p, hXp, fun j hj ↦ hXhi j hj j.isLt, hYp, fun j hj ↦ hYhi j hj j.isLt,
    fun j hj ↦ hYout j (Or.inl hj), hcost⟩

private theorem sum_pow_two_range (r : ℕ) : ∑ i ∈ Finset.range r, 2 ^ i + 1 = 2 ^ r := by
  induction r with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

/-- Backward BAT updates `decBack` by exactly `+ 1` whenever `batBackStep X = some Y`. -/
theorem decBack_of_batBackStep_eq_some {m : ℕ} {X Y : BitString m}
    (h : batBackStep X = some Y) :
    decBack Y = decBack X + 1 := by
  obtain ⟨p, hXp, hXhi, hYp, hYhi, hYlo, -⟩ := batBackStep_spec h
  let Slt : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val < p.val
  let Sge : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ p.val ≤ j.val
  let Sgt : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ p.val < j.val
  have hpart : ∀ f : Fin m → ℕ,
      ∑ j : Fin m, f j = (∑ j ∈ Slt, f j) + f p + ∑ j ∈ Sgt, f j := by
    intro f
    have hdisj1 : Disjoint Slt Sge := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    have hunion1 : Slt ∪ Sge = Finset.univ := by
      ext j
      simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge j.val p.val
    have hp_not_Sgt : p ∉ Sgt := by
      simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
        not_false_eq_true]
    have hSge_eq : insert p Sgt = Sge := by
      ext j
      simp only [Sge, Sgt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]
      omega
    rw [← hunion1, Finset.sum_union hdisj1, ← hSge_eq, Finset.sum_insert hp_not_Sgt, Nat.add_assoc]
  rw [decBack, decBack, hpart, hpart]
  have hlt_eq : ∑ j ∈ Slt, (Y j).toNat * 2 ^ (m - 1 - j.val) =
      ∑ j ∈ Slt, (X j).toNat * 2 ^ (m - 1 - j.val) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hYlo j hj]
  have hY_gt : ∑ j ∈ Sgt, (Y j).toNat * 2 ^ (m - 1 - j.val) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hYhi j hj, Bool.toNat_false, zero_mul]
  have hX_gt : ∑ j ∈ Sgt, (X j).toNat * 2 ^ (m - 1 - j.val) + 1 = 2 ^ (m - 1 - p.val) := by
    have h1 : ∑ j ∈ Sgt, (X j).toNat * 2 ^ (m - 1 - j.val) =
        ∑ j ∈ Sgt, 2 ^ (m - 1 - j.val) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hXhi j hj, Bool.toNat_true, one_mul]
    have hbij : ∑ j ∈ Sgt, 2 ^ (m - 1 - j.val) =
        ∑ r ∈ Finset.range (m - 1 - p.val), 2 ^ r := by
      refine Finset.sum_bij (fun j _ ↦ m - 1 - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        ext
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨m - 1 - r, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _
        rfl
    rw [h1, hbij]
    exact sum_pow_two_range (m - 1 - p.val)
  rw [hlt_eq, hYp, hXp, hY_gt, Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul]
  omega

/-- Below the maximum value $2^m - 1$, `batBackStep X` succeeds with `some (batBackNext X)`. -/
theorem batBackStep_eq_some_of_lt {m : ℕ} {X : BitString m} (h : decBack X + 1 < 2 ^ m) :
    batBackStep X = some (batBackNext X) := by
  cases hstep : batBackStep X with
  | none =>
    have hX := (batBackStep_eq_none_iff X).mp hstep
    subst hX
    have hmax := decBack_allTrue_add_one m
    omega
  | some Y =>
    simp only [batBackNext, hstep, Option.getD_some]

/-- Below the maximum value $2^m - 1$, `batBackNext` increases `decBack` by `1`. -/
theorem decBack_batBackNext {m : ℕ} {X : BitString m} (h : decBack X + 1 < 2 ^ m) :
    decBack (batBackNext X) = decBack X + 1 :=
  decBack_of_batBackStep_eq_some (batBackStep_eq_some_of_lt h)

/-- Section 4.2 (Eqs. (2)–(3)): the `i`-th vector generated by backward BAT from $\mathbf{0}$ has
MSB-first decimal value `i` (for every $i < 2^m$). -/
theorem decBack_batBackVector (m : ℕ) :
    ∀ {i : ℕ}, i < 2 ^ m → decBack (batBackVector m i) = i
  | 0, _ => by simp only [batBackVector, Function.iterate_zero, id_eq, decBack_allFalse]
  | i + 1, hi => by
    have ih := decBack_batBackVector m (Nat.lt_of_succ_lt hi)
    rw [batBackVector, Function.iterate_succ_apply', ← batBackVector,
      decBack_batBackNext (by rw [ih]; exact hi), ih]

/-- Section 4.2 (Eqs. (2)–(3)): unique relationship between index `i : Fin (2 ^ m)` and the
`i`-th backward BAT vector $X_i = \mathrm{Dec}^{-1}(i)$. -/
theorem batBackVector_eq_decBackInv (m : ℕ) (i : Fin (2 ^ m)) :
    batBackVector m i.val = decBackInv m i := by
  apply decBack_injective
  rw [decBack_batBackVector m i.isLt, decBack_decBackInv]

/-- 1-indexed version of Section 4.2 (Eqs. (2)–(3)): for $1 \le i \le 2^m$,
$\mathrm{Dec}_1(X_i) = i$. -/
theorem decBackOne_batBackVectorOne (m : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) :
    decBackOne (batBackVectorOne m i) = i := by
  have hlt : i - 1 < 2 ^ m := by omega
  rw [decBackOne, batBackVectorOne, decBack_batBackVector m hlt]
  omega

/-- Bridge between backward BAT and `Cslib.BitString.increment`: below the halt state, one
backward BAT step agrees with reversing `Cslib.BitString.increment` on the reversed bit list. -/
theorem ofFn_batBackNext_eq_reverse_increment {m : ℕ} {X : BitString m}
    (h : decBack X + 1 < 2 ^ m) :
    List.ofFn (batBackNext X) =
      (Cslib.BitString.increment (List.ofFn X).reverse).reverse := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · simp only [List.length_ofFn, List.length_reverse, Cslib.BitString.length_increment]
  · rw [← decBack_eq_binaryValue, decBack_batBackNext h, decBack_eq_binaryValue]
    have hlsb : Cslib.BitString.lsbValue (List.ofFn X).reverse =
        Cslib.BitString.binaryValue (List.ofFn X) := by
      rw [Cslib.BitString.lsbValue_eq_binaryValue_reverse, List.reverse_reverse]
    have hlt : Cslib.BitString.lsbValue (List.ofFn X).reverse + 1 <
        2 ^ (List.ofFn X).reverse.length := by
      rw [hlsb, ← decBack_eq_binaryValue, List.length_reverse, List.length_ofFn]
      exact h
    rw [← Cslib.BitString.lsbValue_eq_binaryValue_reverse,
      Cslib.BitString.lsbValue_increment _ hlt, hlsb]

/-! ### Forward BAT Algorithm (§4.2 Eqs. (4)–(5)) -/

/-- Forward BAT step (Section 4.2): updates `X` from the first coordinate $a_1$ via
`Cslib.BitString.increment`. -/
def batFwdNext {m : ℕ} (X : BitString m) : BitString m :=
  fun k ↦ (Cslib.BitString.increment (List.ofFn X))[k.val]'(by
    rw [Cslib.BitString.length_increment, List.length_ofFn]
    exact k.isLt)

/-- 0-indexed $i$-th vector generated by forward BAT starting from $\mathbf{0}$. -/
def batFwdVector (m i : ℕ) : BitString m :=
  batFwdNext^[i] (fun _ ↦ false)

/-- 1-indexed $i$-th vector generated by forward BAT with $X_1 = \mathbf{0}$. -/
def batFwdVectorOne (m i : ℕ) : BitString m :=
  batFwdVector m (i - 1)

private theorem ofFn_batFwdNext {m : ℕ} (X : BitString m) :
    List.ofFn (batFwdNext X) = Cslib.BitString.increment (List.ofFn X) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, Cslib.BitString.length_increment]
  · intro i hi₁ _
    simp only [List.length_ofFn] at hi₁
    simp only [List.getElem_ofFn, batFwdNext]

private theorem ofFn_batFwdVector (m : ℕ) :
    ∀ i : ℕ, List.ofFn (batFwdVector m i) =
      Cslib.BitString.increment^[i] (List.replicate m false)
  | 0 => by
    simp only [batFwdVector, Function.iterate_zero, id_eq, List.ofFn_const]
  | i + 1 => by
    rw [batFwdVector, Function.iterate_succ_apply', ← batFwdVector, ofFn_batFwdNext,
      ofFn_batFwdVector m i, Function.iterate_succ_apply']

/-- Section 4.2 (Eqs. (4)–(5)): the `i`-th vector generated by forward BAT has LSB-first decimal
value `i` (directly proved from `Cslib.BitString.iterate_increment`). -/
theorem decFwd_batFwdVector (m : ℕ) {i : ℕ} (hi : i < 2 ^ m) :
    decFwd (batFwdVector m i) = i := by
  rw [decFwd_eq_lsbValue, ofFn_batFwdVector]
  exact (Cslib.BitString.iterate_increment m i hi).1

/-- Section 4.2 (Eqs. (4)–(5)): unique relationship between index `i : Fin (2 ^ m)` and the
`i`-th forward BAT vector. -/
theorem batFwdVector_eq_decFwdInv (m : ℕ) (i : Fin (2 ^ m)) :
    batFwdVector m i.val = decFwdInv m i := by
  apply (Cslib.BitString.equivFin m).injective
  ext
  rw [← decFwd_eq_val_equivFin, decFwd_batFwdVector m i.isLt, decFwdInv, Equiv.apply_symm_apply]

/-- 1-indexed Eqs. (4)–(5): for `1 ≤ i ≤ 2 ^ m`, `decFwdOne (batFwdVectorOne m i) = i`. -/
theorem decFwdOne_batFwdVectorOne (m : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) :
    decFwdOne (batFwdVectorOne m i) = i := by
  rw [decFwdOne, batFwdVectorOne, decFwd_batFwdVector m (by omega)]
  omega

/-! ### Full Executable Backward BAT Loop & Exact $O(2^m)$ Complexity (§3.1) -/

/-- Executable STEP B0–B3 loop running backward BAT from `X` for up to `fuel` updates, returning
`(emittedVectors, totalBitExaminations)`. -/
def batBackRunAux {m : ℕ} (X : BitString m) : ℕ → List (BitString m) × ℕ
  | 0 => ([X], 0)
  | fuel + 1 =>
    let step := batBackScan X
    match step.1 with
    | none => ([X], step.2)
    | some Y =>
      let rest := batBackRunAux Y fuel
      (X :: rest.1, step.2 + rest.2)

/-- Complete backward BAT execution starting from $\mathbf{0}$ (STEP B0–B3). -/
def batBackRun (m : ℕ) : List (BitString m) × ℕ :=
  batBackRunAux (fun _ ↦ false) (2 ^ m)

/-- List of all binary-state vectors emitted by backward BAT. -/
def batBackGenerate (m : ℕ) : List (BitString m) :=
  (batBackRun m).1

/-- Total number of STEP B1–B3 bit examinations performed by a full backward BAT run. -/
def batBackTotalCost (m : ℕ) : ℕ :=
  (batBackRun m).2

private theorem batBackRunAux_eq (m : ℕ) :
    ∀ (k : ℕ) (i : ℕ) (hk : 1 ≤ k) (hik : i + k = 2 ^ m),
      (batBackRunAux (decBackInv m ⟨i, by omega⟩) k).1 =
        (List.finRange k).map (fun j : Fin k ↦ decBackInv m ⟨i + j.val, by omega⟩) ∧
      (batBackRunAux (decBackInv m ⟨i, by omega⟩) k).2 =
        ∑ j : Fin k, batBackStepCost (decBackInv m ⟨i + j.val, by omega⟩)
  | 0, _, hk, _ => by omega
  | 1, i, _, hik => by
    have hX_all : decBackInv m ⟨i, by omega⟩ = fun _ ↦ true := by
      apply decBack_injective
      rw [decBack_decBackInv]
      have hmax := decBack_allTrue_add_one m
      dsimp only
      omega
    have hnone : (batBackScan (decBackInv m ⟨i, by omega⟩)).1 = none := by
      rw [← batBackStep, batBackStep_eq_none_iff]
      exact hX_all
    rw [batBackRunAux]
    dsimp only
    rw [hnone]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, Fin.val_zero,
      add_zero, Fin.sum_univ_one, batBackStepCost, and_self]
  | k + 2, i, _, hik => by
    have hlt : decBack (decBackInv m ⟨i, by omega⟩) + 1 < 2 ^ m := by
      rw [decBack_decBackInv]
      dsimp only
      omega
    have hsome : (batBackScan (decBackInv m ⟨i, by omega⟩)).1 =
        some (decBackInv m ⟨i + 1, by omega⟩) := by
      have hs := batBackStep_eq_some_of_lt hlt
      have hnext : batBackNext (decBackInv m ⟨i, by omega⟩) = decBackInv m ⟨i + 1, by omega⟩ := by
        apply decBack_injective
        rw [decBack_batBackNext hlt, decBack_decBackInv, decBack_decBackInv]
      rwa [hnext] at hs
    obtain ⟨ih_list, ih_cost⟩ := batBackRunAux_eq m (k + 1) (i + 1) (by omega) (by omega)
    rw [batBackRunAux]
    dsimp only
    rw [hsome]
    dsimp only
    rw [ih_list, ih_cost]
    constructor
    · conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_def, Fin.val_succ]
      congr 1
      ext
      dsimp only
      omega
    · conv_rhs => rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      ext
      simp only [Fin.val_succ]
      omega

/-- `batBackGenerate m` emits every `m`-bit state vector in exact `decBackInv` order. -/
theorem batBackGenerate_eq_map_finRange (m : ℕ) :
    batBackGenerate m = (List.finRange (2 ^ m)).map (decBackInv m) := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hzero : decBackInv m ⟨0, Nat.two_pow_pos m⟩ = fun _ ↦ false := by
    apply decBack_injective
    rw [decBack_decBackInv, decBack_allFalse]
  have hrun := (batBackRunAux_eq m (2 ^ m) 0 hpos (by omega)).1
  rw [hzero] at hrun
  change (batBackRunAux (fun _ ↦ false) (2 ^ m)).1 = _
  rw [hrun]
  refine List.map_congr_left fun j _ ↦ ?_
  congr 1
  ext
  simp only [zero_add]

/-- `batBackGenerate m` has length $2^m$, no duplicates, and covers every vector in
`BitString m`. -/
theorem batBackGenerate_length (m : ℕ) : (batBackGenerate m).length = 2 ^ m := by
  rw [batBackGenerate_eq_map_finRange, List.length_map, List.length_finRange]

/-- `batBackGenerate m` contains no duplicate state vectors. -/
theorem batBackGenerate_nodup (m : ℕ) : (batBackGenerate m).Nodup := by
  rw [batBackGenerate_eq_map_finRange]
  exact (List.nodup_finRange (2 ^ m)).map (decBackEquiv m).symm.injective

/-- Every binary-state vector $X \in B^{(m)}$ appears in `batBackGenerate m`. -/
theorem mem_batBackGenerate (m : ℕ) (X : BitString m) : X ∈ batBackGenerate m := by
  rw [batBackGenerate_eq_map_finRange, List.mem_map]
  exact ⟨decBackEquiv m X, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

private theorem batBackStepCost_cons {m : ℕ} (b : Bool) (s : BitString m) :
    batBackStepCost (Fin.cons b s : BitString (m + 1)) =
      if s = fun _ ↦ true then m + 1 else batBackStepCost s := by
  by_cases hs : s = fun _ ↦ true
  · subst hs
    simp only [↓reduceIte]
    cases b
    · have hstep : batBackStep (Fin.cons false (fun _ : Fin m ↦ true) : BitString (m + 1)) =
          some (Fin.cons true (fun _ : Fin m ↦ false) : BitString (m + 1)) := by
        have hlt : decBack (Fin.cons false (fun _ : Fin m ↦ true) : BitString (m + 1)) + 1 <
            2 ^ (m + 1) := by
          rw [decBack_cons, Bool.toNat_false, zero_mul, zero_add, decBack_allTrue_add_one,
            Nat.pow_succ]
          have := Nat.two_pow_pos m
          omega
        rw [batBackStep_eq_some_of_lt hlt]
        congr 1
        apply decBack_injective
        rw [decBack_batBackNext hlt, decBack_cons, decBack_cons, Bool.toNat_false,
          Bool.toNat_true, zero_mul, one_mul, zero_add, decBack_allFalse, add_zero,
          decBack_allTrue_add_one]
      obtain ⟨p, hXp, -, -, -, -, hcost⟩ := batBackStep_spec hstep
      have hp0 : p.val = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ :=
          Fin.exists_succ_eq.mpr (fun h0 ↦ hne (congrArg Fin.val h0))
        rw [← hk] at hXp
        simp only [Fin.cons_succ, Bool.true_eq_false] at hXp
      omega
    · have hall : (Fin.cons true (fun _ : Fin m ↦ true) : BitString (m + 1)) = fun _ ↦ true := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [hall, batBackStepCost_allTrue]
  · simp only [hs, ↓reduceIte]
    have hs_some : ∃ Ys, batBackStep s = some Ys := by
      cases hst : batBackStep s with
      | none => exact False.elim (hs ((batBackStep_eq_none_iff s).mp hst))
      | some Ys => exact ⟨Ys, rfl⟩
    obtain ⟨Ys, hYs⟩ := hs_some
    obtain ⟨p, hsp, hshi, -, -, -, hcost_s⟩ := batBackStep_spec hYs
    have hcons_not_all : (Fin.cons b s : BitString (m + 1)) ≠ fun _ ↦ true := by
      intro hall
      have := congrFun hall p.succ
      simp only [Fin.cons_succ] at this
      rw [hsp] at this
      exact Bool.false_ne_true this
    have hcons_some : ∃ Y, batBackStep (Fin.cons b s : BitString (m + 1)) = some Y := by
      cases hst : batBackStep (Fin.cons b s : BitString (m + 1)) with
      | none => exact False.elim (hcons_not_all ((batBackStep_eq_none_iff _).mp hst))
      | some Y => exact ⟨Y, rfl⟩
    obtain ⟨Y, hY⟩ := hcons_some
    obtain ⟨q, hXq, hXhi, -, -, -, hcost_q⟩ := batBackStep_spec hY
    have hq_eq : q = p.succ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have htrue := hXhi p.succ hlt
        simp only [Fin.cons_succ] at htrue
        rw [hsp] at htrue
        exact Bool.false_ne_true htrue
      · have hq_pos : q ≠ 0 := fun h0 ↦ by
          rw [h0, Fin.val_zero] at hgt
          exact Nat.not_lt_zero _ hgt
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hq_pos
        have hrp : p.val < r.val := by
          simp only [Fin.val_succ] at hgt
          omega
        have htrue := hshi r hrp
        simp only [Fin.cons_succ] at hXq
        rw [hXq] at htrue
        exact Bool.false_ne_true htrue
    rw [hcost_q, hcost_s, hq_eq, Fin.val_succ]
    omega

/-- Exact sum of STEP B1–B3 bit examinations over all $2^m$ binary-state vectors is
$2^{m+1} - 2$. -/
theorem sum_batBackStepCost_eq (m : ℕ) :
    ∑ X : BitString m, batBackStepCost X = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (BitString 0)) = {fun _ ↦ true} := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [huniq, Finset.sum_singleton, batBackStepCost_allTrue]
    rfl
  | succ m ih =>
    have hbij : ∑ X : BitString (m + 1), batBackStepCost X =
        ∑ p : Bool × BitString m, batBackStepCost (Fin.cons p.1 p.2) := by
      let e : Bool × BitString m ≃ BitString (m + 1) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun X ↦ (X 0, Fin.tail X)
          left_inv := fun ⟨b, s⟩ ↦ by
            ext
            · simp only [Fin.cons_zero]
            · simp only [Fin.tail_cons]
          right_inv := fun X ↦ Fin.cons_self_tail X }
      exact (Equiv.sum_comp e batBackStepCost).symm
    rw [hbij, Fintype.sum_prod_type, Fintype.sum_bool]
    have hhalf : ∀ b : Bool,
        ∑ s : BitString m, batBackStepCost (Fin.cons b s) =
          (∑ s : BitString m, batBackStepCost s) + 1 := by
      intro b
      calc
        ∑ s : BitString m, batBackStepCost (Fin.cons b s)
            = ∑ s : BitString m,
                if s = fun _ ↦ true then m + 1 else batBackStepCost s :=
          Finset.sum_congr rfl fun s _ ↦ batBackStepCost_cons b s
        _ = (m + 1) + ∑ s ∈ Finset.univ.erase (fun _ : Fin m ↦ true), batBackStepCost s := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ true))]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
        _ = (batBackStepCost (fun _ : Fin m ↦ true) +
              ∑ s ∈ Finset.univ.erase (fun _ : Fin m ↦ true), batBackStepCost s) + 1 := by
          rw [batBackStepCost_allTrue]
          omega
        _ = (∑ s : BitString m, batBackStepCost s) + 1 := by
          rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ true))]
    rw [hhalf true, hhalf false, ih]
    have hpow : 2 ≤ 2 ^ (m + 1) := by
      have := Nat.one_le_two_pow (n := m)
      rw [Nat.pow_succ]
      omega
    rw [Nat.pow_succ 2 (m + 1)]
    omega

/-- Section 3.1 exact step count: a complete backward BAT execution performs exactly
$2^{m+1} - 2$ bit examinations. -/
theorem batBackTotalCost_eq (m : ℕ) : batBackTotalCost m = 2 ^ (m + 1) - 2 := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hzero : decBackInv m ⟨0, Nat.two_pow_pos m⟩ = fun _ ↦ false := by
    apply decBack_injective
    rw [decBack_decBackInv, decBack_allFalse]
  have hrun := (batBackRunAux_eq m (2 ^ m) 0 hpos (by omega)).2
  rw [hzero] at hrun
  change (batBackRunAux (fun _ ↦ false) (2 ^ m)).2 = _
  rw [hrun]
  have hsum : ∑ j : Fin (2 ^ m), batBackStepCost (decBackInv m ⟨0 + j.val, by omega⟩) =
      ∑ i : Fin (2 ^ m), batBackStepCost ((decBackEquiv m).symm i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [decBackInv]
    congr 2
    ext
    simp only [zero_add]
  rw [hsum, Equiv.sum_comp (decBackEquiv m).symm batBackStepCost, sum_batBackStepCost_eq]

/-- Section 3.1 $O(2^m)$ complexity bound for BAT: total bit examinations are at most
$2 \cdot 2^m$. -/
theorem batBackTotalCost_le (m : ℕ) : batBackTotalCost m ≤ 2 * 2 ^ m := by
  rw [batBackTotalCost_eq, Nat.pow_succ]
  omega

/-- Exact transition-only bit examinations (excluding the final halt scan on $\mathbf{1}$):
$\sum_{i=0}^{2^m - 2} \mathrm{cost}(X_i) = 2^{m+1} - m - 2$. -/
theorem sum_batBackStepCost_transitions (m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ m - 1),
        batBackStepCost (batBackVector m j) = 2 ^ (m + 1) - m - 2 := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hfull : ∑ j ∈ Finset.range (2 ^ m), batBackStepCost (batBackVector m j) =
      2 ^ (m + 1) - 2 := by
    have h1 : ∑ j ∈ Finset.range (2 ^ m), batBackStepCost (batBackVector m j) =
        ∑ i : Fin (2 ^ m), batBackStepCost ((decBackEquiv m).symm i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [batBackVector_eq_decBackInv, decBackInv]
    rw [h1, Equiv.sum_comp (decBackEquiv m).symm batBackStepCost, sum_batBackStepCost_eq]
  have hsplit : 2 ^ m = (2 ^ m - 1) + 1 := by omega
  rw [hsplit, Finset.sum_range_succ] at hfull
  have hlast : batBackVector m (2 ^ m - 1) = fun _ ↦ true := by
    apply decBack_injective
    rw [decBack_batBackVector m (by omega)]
    have hmax := decBack_allTrue_add_one m
    omega
  rw [hlast, batBackStepCost_allTrue] at hfull
  omega

/-! ### BAT + PLSA Reliability Algorithm (STEP B0–B4, §3.1 Eq. (1)) -/

/-- Exact reliability computed by backward BAT combined with PLSA (Section 3.1, STEP B0–B4). -/
def batReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) : ℝ :=
  ((batBackGenerate m).map fun X ↦
    if plsaConnected (N.subgraph X) N.source N.sink then N.stateProb X else 0).sum

/-- Total BAT + PLSA layer work for sequential BAT reliability evaluation (Section 3.1 / §5.1). -/
def batWork {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) : ℕ :=
  batBackTotalCost m +
    ((batBackGenerate m).map fun X ↦ plsaLayerCount (N.subgraph X) N.source N.sink).sum

/-- Correctness of BAT + PLSA (Section 3.1, Eq. (1)): `batReliability N` equals the exact
network reliability $R(G)$. -/
theorem batReliability_eq_reliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) :
    batReliability N = N.reliability := by
  rw [batReliability, N.reliability_eq_sum_ite]
  have htoFinset : (batBackGenerate m).toFinset = Finset.univ := by
    ext X
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact mem_batBackGenerate m X
  rw [← htoFinset, List.sum_toFinset _ (batBackGenerate_nodup m)]
  congr 1
  refine List.map_congr_left fun X _ ↦ ?_
  by_cases hX : N.IsConnected X
  · have hplsa : plsaConnected (N.subgraph X) N.source N.sink = true :=
      (plsaConnected_network_iff N X).mpr hX
    simp only [hplsa, hX, ↓reduceIte]
  · have hplsa : plsaConnected (N.subgraph X) N.source N.sink = false := by
      cases hc : plsaConnected (N.subgraph X) N.source N.sink
      · rfl
      · exact False.elim (hX ((plsaConnected_network_iff N X).mp hc))
    simp only [hplsa, hX, Bool.false_eq_true, ↓reduceIte]

/-- Section 5.1 sequential BAT time-complexity bound $O(n 2^m)$: total BAT bit examinations plus
PLSA layer iterations is at most $(|V| + 2) \cdot 2^m$. -/
theorem batWork_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) :
    batWork N ≤ (Fintype.card V + 2) * 2 ^ m := by
  unfold batWork
  have hbat := batBackTotalCost_le m
  have hplsa : ((batBackGenerate m).map fun X ↦
      plsaLayerCount (N.subgraph X) N.source N.sink).sum ≤ Fintype.card V * 2 ^ m := by
    calc
      ((batBackGenerate m).map fun X ↦
          plsaLayerCount (N.subgraph X) N.source N.sink).sum
          ≤ ((batBackGenerate m).map fun _ ↦ Fintype.card V).sum := by
        exact List.sum_le_sum fun X _ ↦ plsaLayerCount_le_card (N.subgraph X) N.source N.sink
      _ = (batBackGenerate m).length * Fintype.card V := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ = Fintype.card V * 2 ^ m := by
        rw [batBackGenerate_length, Nat.mul_comm]
  calc
    batBackTotalCost m + ((batBackGenerate m).map fun X ↦
        plsaLayerCount (N.subgraph X) N.source N.sink).sum
        ≤ 2 * 2 ^ m + Fintype.card V * 2 ^ m := Nat.add_le_add hbat hplsa
    _ = (Fintype.card V + 2) * 2 ^ m := by ring

end Papers.arxiv_2209_09711
