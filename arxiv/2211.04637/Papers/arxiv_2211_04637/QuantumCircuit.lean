module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gilliam's GAS Quantum Circuit and Gate Counts

Formalization of Section II-B (Gilliam's state preparation operator $\mathbf{A}_y$,
two's-complement Pauli-$\mathbf{Z}$ oracle $\mathbf{O}$, and Grover operator $\mathbf{G}$) and
Section III-D (Table II elementary gate counts) for Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`):

1. **Gilliam's state preparation operator $\mathbf{A}_y$, oracle $\mathbf{O}$, and Grover
   operator $\mathbf{G}$**:
   - `Papers.«arxiv-2211.04637».hadamardGate`, `Papers.«arxiv-2211.04637».phaseGate`,
     `Papers.«arxiv-2211.04637».pauliZGate`, `Papers.«arxiv-2211.04637».tensorGate`,
     `Papers.«arxiv-2211.04637».hadamardTensor`, `Papers.«arxiv-2211.04637».gilliamPhaseGate`,
     `Papers.«arxiv-2211.04637».iqftMatrix`, `Papers.«arxiv-2211.04637».gilliamStatePrepMatrix`,
     `Papers.«arxiv-2211.04637».twoComplementSignOracle`,
     `Papers.«arxiv-2211.04637».groverDiffusionMatrix`,
     `Papers.«arxiv-2211.04637».groverOperator`: unitary operators in `Matrix.unitaryGroup _ ℂ`,
     exact state transitions (eqs. `(5)`, `(10)`, repaired `(11)`, `(12)`), sign-flip oracle
     correctness under eq. `(4)` / eq. `(13)`, and the normalization counterexample
     `erratum_eq_iqft_norm_counterexample` for eq. `(11)`.
2. **Quantum gate counts (Table II, eqs. `(56)`–`(59)`)**:
   - `Papers.«arxiv-2211.04637».gateCountH`, `Papers.«arxiv-2211.04637».gateCountR`,
     `Papers.«arxiv-2211.04637».gateCount1CR`, `Papers.«arxiv-2211.04637».gateCount2CR`,
     `Papers.«arxiv-2211.04637».gateCountIQFT`, `Papers.«arxiv-2211.04637».gateCountTotal`, and
     strict monotonicity under objective-qubit reduction `q₂'' < q₂'`.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section II-B (eqs. `(4)`–`(13)`): `twoComplementNat`, `hadamardGate`, `phaseGate`,
    `pauliZGate`, `hadamardTensor`, `gilliamPhaseGate`, `iqftMatrix`, `gilliamStatePrepMatrix`,
    `twoComplementSignOracle`, `groverDiffusionMatrix`, `groverOperator`, and state-transition
    theorems.
  - Section III-D (`\label{table:gate}`, eqs. `(56)`–`(59)`): `gateCountH`, `gateCountR`,
    `gateCount1CR`, `gateCount2CR`, `gateCountIQFT`, `gateCountTotal`.

## Formalization notes

- In `main.tex` (`arXiv:2211.04637v1`), Section II-B eq. `(11)`
  includes a spurious factor $1 / \sqrt{2^{q_2}}$ on $\Ket{E(\mathbf{x}_0) - y}_{q_2}$ after
  applying $\mathrm{IQFT}_{q_2}$; `iqftMatrix_mulVec_phaseState` establishes the unit-norm
  transition without that factor and `erratum_eq_iqft_norm_counterexample` proves the norm
  discrepancy at $q_2 = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2211_04637

open Complex Finset Matrix
open scoped Kronecker Matrix

/-! ### Section II-B: Gilliam's Quantum Circuit Construction and Two's-Complement Oracle -/

section QuantumCircuit

/-- Computational basis vector $\Ket{k}_q \in \mathbb{C}^{2^q}$ for `k : Fin (2 ^ q)`. -/
def basisState (q : ℕ) (k : Fin (2 ^ q)) : Fin (2 ^ q) → ℂ :=
  fun i ↦ if i = k then 1 else 0

lemma basisState_def (q : ℕ) (k : Fin (2 ^ q)) :
    basisState q k = fun i ↦ if i = k then 1 else 0 := rfl

@[simp, grind =]
lemma basisState_apply (q : ℕ) (k i : Fin (2 ^ q)) :
    basisState q k i = if i = k then 1 else 0 := rfl

/-- Uniform superposition state $\frac{1}{\sqrt{2^q}} \sum_{i=0}^{2^q - 1} \Ket{i}_q$. -/
noncomputable def uniformSuperposition (q : ℕ) : Fin (2 ^ q) → ℂ :=
  fun _ ↦ (1 / Real.sqrt (2 ^ q) : ℂ)

lemma uniformSuperposition_def (q : ℕ) :
    uniformSuperposition q = fun _ ↦ (1 / Real.sqrt (2 ^ q) : ℂ) := rfl

@[simp, grind =]
lemma uniformSuperposition_apply (q : ℕ) (i : Fin (2 ^ q)) :
    uniformSuperposition q i = (1 / Real.sqrt (2 ^ q) : ℂ) := rfl

/-- Two's-complement unsigned residue $v \bmod 2^{q_2} \in \{0, \dots, 2^{q_2} - 1\}$ for an
integer `v : ℤ`. -/
def twoComplementNat (q₂ : ℕ) (v : ℤ) : ℕ :=
  (v % (2 ^ q₂ : ℤ)).toNat

lemma twoComplementNat_def (q₂ : ℕ) (v : ℤ) :
    twoComplementNat q₂ v = (v % (2 ^ q₂ : ℤ)).toNat := rfl

@[simp, grind =]
lemma twoComplementNat_apply (q₂ : ℕ) (v : ℤ) :
    twoComplementNat q₂ v = (v % (2 ^ q₂ : ℤ)).toNat := rfl

/-- Strict upper bound `twoComplementNat q₂ v < 2 ^ q₂`. -/
theorem twoComplementNat_lt (q₂ : ℕ) (v : ℤ) : twoComplementNat q₂ v < 2 ^ q₂ := by
  rw [twoComplementNat_def]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ q₂ := by positivity
  have hlt := Int.emod_lt_of_pos v hpos
  have hnn := Int.emod_nonneg v (ne_of_gt hpos)
  exact_mod_cast (Int.toNat_of_nonneg hnn ▸ hlt : ((v % (2 : ℤ) ^ q₂).toNat : ℤ) < (2 : ℤ) ^ q₂)

/-- Two's-complement residue packaged in `Fin (2 ^ q₂)`. -/
def twoComplementFin (q₂ : ℕ) (v : ℤ) : Fin (2 ^ q₂) :=
  ⟨twoComplementNat q₂ v, twoComplementNat_lt q₂ v⟩

lemma twoComplementFin_def (q₂ : ℕ) (v : ℤ) :
    twoComplementFin q₂ v = ⟨twoComplementNat q₂ v, twoComplementNat_lt q₂ v⟩ := rfl

@[simp, grind =]
lemma val_twoComplementFin (q₂ : ℕ) (v : ℤ) :
    (twoComplementFin q₂ v).val = twoComplementNat q₂ v := rfl

/-- Sign-bit characterization: for `1 ≤ q₂` and any integer `v` in the two's-complement range
$-2^{q_2 - 1} \le v < 2^{q_2 - 1}$, `v < 0` if and only if the most significant bit of its
$q_2$-bit two's-complement representation is `1`. -/
theorem neg_iff_msb_twoComplementNat {q₂ : ℕ} (hq₂ : 1 ≤ q₂) {v : ℤ}
    (hlo : -(2 : ℤ) ^ (q₂ - 1) ≤ v) (hhi : v < (2 : ℤ) ^ (q₂ - 1)) :
    v < 0 ↔ 2 ^ (q₂ - 1) ≤ twoComplementNat q₂ v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q₂ ≠ 0)
  simp only [Nat.succ_sub_one, twoComplementNat_def] at hlo hhi ⊢
  have hpow : (2 : ℤ) ^ m.succ = 2 * ((2 ^ m : ℕ) : ℤ) := by
    push_cast [pow_succ']
    rfl
  have hpow2 : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; rfl
  rw [hpow]
  rw [hpow2] at hlo hhi
  have hpow_pos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  by_cases hv : v < 0
  · have hmod : v % (2 * ((2 ^ m : ℕ) : ℤ)) = 2 * ((2 ^ m : ℕ) : ℤ) + v := by
      have h1 := Int.add_mul_emod_self_left v (2 * ((2 ^ m : ℕ) : ℤ)) 1
      rw [mul_one, Int.emod_eq_of_lt (by linarith) (by linarith), add_comm] at h1
      exact h1.symm
    rw [hmod]
    have hnn : 0 ≤ 2 * ((2 ^ m : ℕ) : ℤ) + v := by linarith
    have hge : ((2 ^ m : ℕ) : ℤ) ≤ 2 * ((2 ^ m : ℕ) : ℤ) + v := by linarith
    exact iff_of_true hv ((Int.le_toNat hnn).mpr hge)
  · have hv0 : 0 ≤ v := not_lt.mp hv
    have hmod : v % (2 * ((2 ^ m : ℕ) : ℤ)) = v :=
      Int.emod_eq_of_lt hv0 (by linarith)
    rw [hmod]
    have hlt_int : ((v.toNat : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hv0]
      exact hhi
    exact iff_of_false hv (not_le.mpr (Int.ofNat_lt.mp hlt_int))

/-- Equivalence splitting a `(q₁ + q₂)`-qubit register into `Fin (2 ^ q₁) × Fin (2 ^ q₂)`. -/
def qubitSplitEquiv (q₁ q₂ : ℕ) : Fin (2 ^ q₁) × Fin (2 ^ q₂) ≃ Fin (2 ^ (q₁ + q₂)) where
  toFun p := ⟨p.1.val * 2 ^ q₂ + p.2.val, by
    have h1 : p.1.val + 1 ≤ 2 ^ q₁ := p.1.isLt
    calc p.1.val * 2 ^ q₂ + p.2.val
        < p.1.val * 2 ^ q₂ + 2 ^ q₂ := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * 2 ^ q₂ := by ring
      _ ≤ 2 ^ q₁ * 2 ^ q₂ := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (q₁ + q₂) := (pow_add 2 q₁ q₂).symm⟩
  invFun k :=
    (⟨k.val / 2 ^ q₂, Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq k.isLt (by rw [pow_add, mul_comm]))⟩,
     ⟨k.val % 2 ^ q₂, Nat.mod_lt _ (Nat.two_pow_pos q₂)⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [mul_comm p.1.val (2 ^ q₂), Nat.mul_add_div (Nat.two_pow_pos q₂),
        Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [mul_comm p.1.val (2 ^ q₂), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    exact Nat.div_add_mod' k.val (2 ^ q₂)

@[simp, grind =]
lemma val_qubitSplitEquiv (q₁ q₂ : ℕ) (x : Fin (2 ^ q₁)) (i : Fin (2 ^ q₂)) :
    (qubitSplitEquiv q₁ q₂ (x, i)).val = x.val * 2 ^ q₂ + i.val := rfl

@[simp, grind =]
lemma qubitSplitEquiv_symm_fst (q₁ q₂ : ℕ) (k : Fin (2 ^ (q₁ + q₂))) :
    ((qubitSplitEquiv q₁ q₂).symm k).1.val = k.val / 2 ^ q₂ := rfl

@[simp, grind =]
lemma qubitSplitEquiv_symm_snd (q₁ q₂ : ℕ) (k : Fin (2 ^ (q₁ + q₂))) :
    ((qubitSplitEquiv q₁ q₂).symm k).2.val = k.val % 2 ^ q₂ := rfl

/-- Head-tail qubit equivalence `Fin 2 × Fin (2 ^ q) ≃ Fin (2 ^ (q + 1))`. -/
def headTailQubitEquiv (q : ℕ) : Fin 2 × Fin (2 ^ q) ≃ Fin (2 ^ (q + 1)) :=
  (Equiv.prodCongr (finCongr (pow_one 2).symm) (Equiv.refl _)).trans
    ((qubitSplitEquiv 1 q).trans (finCongr (by rw [add_comm])))

@[simp, grind =]
lemma val_headTailQubitEquiv (q : ℕ) (b : Fin 2) (r : Fin (2 ^ q)) :
    (headTailQubitEquiv q (b, r)).val = b.val * 2 ^ q + r.val :=
  val_qubitSplitEquiv 1 q (finCongr (pow_one 2).symm b) r

@[simp, grind =]
lemma headTailQubitEquiv_symm_fst (q : ℕ) (k : Fin (2 ^ (q + 1))) :
    ((headTailQubitEquiv q).symm k).1.val = k.val / 2 ^ q :=
  qubitSplitEquiv_symm_fst 1 q ((finCongr (by rw [add_comm])).symm k)

@[simp, grind =]
lemma headTailQubitEquiv_symm_snd (q : ℕ) (k : Fin (2 ^ (q + 1))) :
    ((headTailQubitEquiv q).symm k).2.val = k.val % 2 ^ q :=
  qubitSplitEquiv_symm_snd 1 q ((finCongr (by rw [add_comm])).symm k)

/-- Big-endian bit `b : Fin q` (weight $2^{q - 1 - b}$) of a computational basis index `k`. -/
def qubitBit (q : ℕ) (k : Fin (2 ^ q)) (b : Fin q) : Fin 2 :=
  ⟨(k.val / 2 ^ (q - 1 - b.val)) % 2, Nat.mod_lt _ (by decide)⟩

lemma qubitBit_def (q : ℕ) (k : Fin (2 ^ q)) (b : Fin q) :
    qubitBit q k b = ⟨(k.val / 2 ^ (q - 1 - b.val)) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

@[simp, grind =]
lemma val_qubitBit (q : ℕ) (k : Fin (2 ^ q)) (b : Fin q) :
    (qubitBit q k b).val = (k.val / 2 ^ (q - 1 - b.val)) % 2 := rfl

private lemma qubitBit_zero_index (q : ℕ) (b : Fin q) :
    qubitBit q ⟨0, Nat.two_pow_pos q⟩ b = 0 := by
  ext; simp

private lemma qubitBit_succ_zero (q : ℕ) (k : Fin (2 ^ (q + 1))) :
    qubitBit (q + 1) k 0 = ((headTailQubitEquiv q).symm k).1 := by
  ext
  simp only [val_qubitBit, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
    headTailQubitEquiv_symm_fst]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (pow_succ 2 q)))

private lemma qubitBit_succ_succ (q : ℕ) (k : Fin (2 ^ (q + 1))) (j : Fin q) :
    qubitBit (q + 1) k j.succ = qubitBit q ((headTailQubitEquiv q).symm k).2 j := by
  ext
  simp only [val_qubitBit, Fin.val_succ, headTailQubitEquiv_symm_snd]
  have hsub : q + 1 - 1 - (j.val + 1) = q - 1 - j.val := by omega
  rw [hsub]
  set m := q - 1 - j.val
  have hpow : 2 ^ q = 2 ^ m * (2 * 2 ^ j.val) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma sum_qubitBit_mul_two_pow : ∀ (q : ℕ) (k : Fin (2 ^ q)),
    (∑ b : Fin q, (qubitBit q k b).val * 2 ^ (q - 1 - b.val)) = k.val
  | 0, k => by
    have hk : k.val = 0 := Nat.lt_one_iff.mp k.isLt
    exact hk.symm
  | q + 1, k => by
    rw [Fin.sum_univ_succ]
    simp only [qubitBit_succ_zero, qubitBit_succ_succ, headTailQubitEquiv_symm_fst]
    have h0 : q + 1 - 1 - (0 : Fin (q + 1)).val = q := by simp
    have hs : ∀ j : Fin q, q + 1 - 1 - j.succ.val = q - 1 - j.val := fun j ↦ by
      simp only [Fin.val_succ]; omega
    simp_rw [h0, hs]
    rw [sum_qubitBit_mul_two_pow q ((headTailQubitEquiv q).symm k).2,
      headTailQubitEquiv_symm_snd]
    exact Nat.div_add_mod' k.val (2 ^ q)

/-- Big-endian equivalence `(Fin q → ZMod 2) ≃ Fin (2 ^ q)` mapping binary vectors $\mathbf{x}$
to computational basis indices. -/
def bitsToFin (q : ℕ) : (Fin q → ZMod 2) ≃ Fin (2 ^ q) where
  toFun x := ⟨∑ b : Fin q, (x b).val * 2 ^ (q - 1 - b.val), by
    induction q with
    | zero => simp
    | succ q' ih =>
      rw [Fin.sum_univ_succ]
      have h0 : q' + 1 - 1 - (0 : Fin (q' + 1)).val = q' := by simp
      have hs : ∀ j : Fin q', q' + 1 - 1 - j.succ.val = q' - 1 - j.val := fun j ↦ by
        simp only [Fin.val_succ]; omega
      simp_rw [h0, hs]
      have htail := ih (fun j ↦ x j.succ)
      have hhead : (x 0).val + 1 ≤ 2 := ZMod.val_lt (x 0)
      calc (x 0).val * 2 ^ q' + ∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val)
          < (x 0).val * 2 ^ q' + 2 ^ q' := Nat.add_lt_add_left htail _
        _ = ((x 0).val + 1) * 2 ^ q' := by ring
        _ ≤ 2 * 2 ^ q' := Nat.mul_le_mul_right _ hhead
        _ = 2 ^ (q' + 1) := (pow_succ' 2 q').symm⟩
  invFun k b := ((qubitBit q k b).val : ZMod 2)
  left_inv x := by
    have hbound : ∀ (m : ℕ) (y : Fin m → ZMod 2),
        (∑ b : Fin m, (y b).val * 2 ^ (m - 1 - b.val)) < 2 ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m' ihm =>
        intro y
        rw [Fin.sum_univ_succ]
        have h0 : m' + 1 - 1 - (0 : Fin (m' + 1)).val = m' := by simp
        have hs : ∀ j : Fin m', m' + 1 - 1 - j.succ.val = m' - 1 - j.val := fun j ↦ by
          simp only [Fin.val_succ]; omega
        simp_rw [h0, hs]
        have htail := ihm (fun j ↦ y j.succ)
        have hhead : (y 0).val + 1 ≤ 2 := ZMod.val_lt (y 0)
        calc (y 0).val * 2 ^ m' + ∑ j : Fin m', (y j.succ).val * 2 ^ (m' - 1 - j.val)
            < (y 0).val * 2 ^ m' + 2 ^ m' := Nat.add_lt_add_left htail _
          _ = ((y 0).val + 1) * 2 ^ m' := by ring
          _ ≤ 2 * 2 ^ m' := Nat.mul_le_mul_right _ hhead
          _ = 2 ^ (m' + 1) := (pow_succ' 2 m').symm
    induction q with
    | zero => ext b; exact Fin.elim0 b
    | succ q' ih =>
      ext b
      have hsum : (∑ c : Fin (q' + 1), (x c).val * 2 ^ (q' + 1 - 1 - c.val)) =
          (x 0).val * 2 ^ q' + ∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val) := by
        rw [Fin.sum_univ_succ]
        have h0 : q' + 1 - 1 - (0 : Fin (q' + 1)).val = q' := by simp
        have hs : ∀ j : Fin q', q' + 1 - 1 - j.succ.val = q' - 1 - j.val := fun j ↦ by
          simp only [Fin.val_succ]; omega
        simp_rw [h0, hs]
      have htail_lt : (∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val)) < 2 ^ q' :=
        hbound q' (fun j ↦ x j.succ)
      have hk_lt : (∑ c : Fin (q' + 1), (x c).val * 2 ^ (q' + 1 - 1 - c.val)) < 2 ^ (q' + 1) := by
        rw [hsum, pow_succ']
        have hx0 : (x 0).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (x 0))
        calc (x 0).val * 2 ^ q' + ∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val)
            ≤ 1 * 2 ^ q' + ∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hx0) _
          _ < 2 ^ q' + 2 ^ q' := by rw [one_mul]; exact Nat.add_lt_add_left htail_lt _
          _ = 2 * 2 ^ q' := (two_mul _).symm
      obtain ⟨k, hk_eq⟩ : ∃ k : Fin (2 ^ (q' + 1)),
          k.val = ∑ c : Fin (q' + 1), (x c).val * 2 ^ (q' + 1 - 1 - c.val) :=
        ⟨⟨∑ c : Fin (q' + 1), (x c).val * 2 ^ (q' + 1 - 1 - c.val), hk_lt⟩, rfl⟩
      have hk_val : k.val =
          (x 0).val * 2 ^ q' + ∑ j : Fin q', (x j.succ).val * 2 ^ (q' - 1 - j.val) :=
        hk_eq.trans hsum
      have hk_def :
          (⟨∑ c : Fin (q' + 1), (x c).val * 2 ^ (q' + 1 - 1 - c.val), hk_lt⟩ : Fin (2 ^ (q' + 1))) =
            k :=
        Fin.ext hk_eq.symm
      dsimp only
      rw [hk_def]
      cases b using Fin.cases with
      | zero =>
        rw [val_qubitBit, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hk_val,
          mul_comm ((x 0).val) (2 ^ q'), Nat.mul_add_div (Nat.two_pow_pos q'),
          Nat.div_eq_of_lt htail_lt, add_zero, Nat.mod_eq_of_lt (ZMod.val_lt (x 0)),
          ZMod.natCast_zmod_val]
      | succ j =>
        rw [val_qubitBit, Fin.val_succ, hk_val]
        have hsub : q' + 1 - 1 - (j.val + 1) = q' - 1 - j.val := by omega
        rw [hsub]
        set m := q' - 1 - j.val
        have hpow : 2 ^ q' = 2 ^ m * (2 * 2 ^ j.val) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hpow, mul_comm ((x 0).val) _, mul_assoc,
          Nat.mul_add_div (Nat.two_pow_pos m), mul_assoc 2 (2 ^ j.val) ((x 0).val),
          Nat.mul_add_mod 2 (2 ^ j.val * (x 0).val) _]
        have hih := congr_fun (ih (fun k ↦ x k.succ)) j
        simpa [qubitBit, m] using hih
  right_inv k := by
    ext
    simp only
    have hval : ∀ b : Fin q, (((qubitBit q k b).val : ZMod 2)).val = (qubitBit q k b).val :=
      fun b ↦ ZMod.val_natCast_of_lt (qubitBit q k b).isLt
    simp_rw [hval]
    exact sum_qubitBit_mul_two_pow q k

/-- Single-qubit Hadamard gate $\mathbf{H} = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\
1 & -1 \end{bmatrix}$. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt 2 : ℂ) * if i = 1 ∧ j = 1 then -1 else 1

lemma hadamardGate_def :
    hadamardGate =
      Matrix.of fun i j : Fin 2 ↦ (1 / Real.sqrt 2 : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := rfl

@[simp, grind =]
lemma hadamardGate_apply (i j : Fin 2) :
    hadamardGate i j = (1 / Real.sqrt 2 : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- Unitarity of the single-qubit Hadamard gate. -/
theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hmul : hadamardGateᴴ * hadamardGate = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hadamardGate_apply]
    · linear_combination 2 * hsq
    · linear_combination 2 * hsq
  rw [Matrix.mem_unitaryGroup_iff']
  exact hmul

/-- Single-qubit phase gate $\mathbf{R}(\theta) = \begin{bmatrix} 1 & 0 \\ 0 & e^{j\theta}
\end{bmatrix}$. -/
noncomputable def phaseGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else Complex.exp (Complex.I * θ)

lemma phaseGate_def (θ : ℝ) :
    phaseGate θ =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else Complex.exp (Complex.I * θ) := rfl

@[simp, grind =]
lemma phaseGate_apply (θ : ℝ) (i j : Fin 2) :
    phaseGate θ i j =
      if i = j then (if i = 0 then 1 else Complex.exp (Complex.I * θ)) else 0 := by
  rw [phaseGate_def, Matrix.diagonal_apply]

/-- Unitarity of the single-qubit phase gate $\mathbf{R}(\theta)$. -/
theorem phaseGate_mem_unitaryGroup (θ : ℝ) : phaseGate θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  change phaseGate θ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
  rw [phaseGate_def, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  rw [Unitary.mem_iff, RCLike.star_def]
  fin_cases i
  · simp
  · have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [← Complex.exp_add]
    rw [neg_add_cancel, add_neg_cancel, Complex.exp_zero, and_self]

/-- Single-qubit Pauli-Z gate $\mathbf{Z} = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$. -/
def pauliZGate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1

lemma pauliZGate_def :
    pauliZGate = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1 := rfl

@[simp, grind =]
lemma pauliZGate_apply (i j : Fin 2) :
    pauliZGate i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [pauliZGate_def, Matrix.diagonal_apply]

/-- Identification of `pauliZGate` with `phaseGate Real.pi`. -/
theorem pauliZGate_eq_phaseGate_pi : pauliZGate = phaseGate Real.pi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm Complex.I]

/-- Unitarity of the single-qubit Pauli-Z gate. -/
theorem pauliZGate_mem_unitaryGroup : pauliZGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [pauliZGate_eq_phaseGate_pi]
  exact phaseGate_mem_unitaryGroup Real.pi

/-- Tensor product $\bigotimes_{b=0}^{q-1} U_b$ of `q` single-qubit operators acting on
$\mathbb{C}^{2^q}$. -/
noncomputable def tensorGate :
    {q : ℕ} → (Fin q → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  | 0, _ => 1
  | q + 1, U =>
      ((U 0) ⊗ₖ tensorGate (fun b : Fin q ↦ U b.succ)).submatrix
        (headTailQubitEquiv q).symm (headTailQubitEquiv q).symm

/-- Entry formula for the `q`-qubit tensor product gate in big-endian bit order. -/
theorem tensorGate_apply : ∀ {q : ℕ} (U : Fin q → Matrix (Fin 2) (Fin 2) ℂ)
    (i k : Fin (2 ^ q)),
    tensorGate U i k = ∏ b : Fin q, U b (qubitBit q i b) (qubitBit q k b)
  | 0, U, i, k => by
    have hik : i = k := Fin.ext (by omega)
    subst hik
    simp [tensorGate]
  | q + 1, U, i, k => by
    rw [tensorGate, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [tensorGate_apply (fun b : Fin q ↦ U b.succ), Fin.prod_univ_succ]
    simp_rw [qubitBit_succ_zero, qubitBit_succ_succ]

/-- Tensor product of `q` unitary single-qubit gates is unitary. -/
theorem tensorGate_mem_unitaryGroup : ∀ {q : ℕ} {U : Fin q → Matrix (Fin 2) (Fin 2) ℂ},
    (∀ b : Fin q, U b ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
    tensorGate U ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ
  | 0, _, _ => Submonoid.one_mem _
  | q + 1, U, hU => by
    change tensorGate U ∈ unitary (Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) ℂ)
    rw [tensorGate, Matrix.submatrix_equiv_mem_unitary]
    exact Matrix.kronecker_mem_unitary (hU 0)
      (tensorGate_mem_unitaryGroup fun b : Fin q ↦ hU b.succ)

/-- `q`-qubit Hadamard transform $\mathbf{H}^{\otimes q}$. -/
noncomputable def hadamardTensor (q : ℕ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  tensorGate (fun _ : Fin q ↦ hadamardGate)

lemma hadamardTensor_def (q : ℕ) :
    hadamardTensor q = tensorGate (fun _ : Fin q ↦ hadamardGate) := rfl

/-- Unitarity of $\mathbf{H}^{\otimes q}$. -/
theorem hadamardTensor_mem_unitaryGroup (q : ℕ) :
    hadamardTensor q ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ :=
  tensorGate_mem_unitaryGroup fun _ ↦ hadamardGate_mem_unitaryGroup

/-- Hadamard state preparation: applying $\mathbf{H}^{\otimes q}$ to $\Ket{0}_q$ produces the
uniform superposition over all $2^q$ computational basis states. -/
theorem hadamardTensor_mulVec_basisState_zero (q : ℕ) :
    hadamardTensor q *ᵥ basisState q ⟨0, Nat.two_pow_pos q⟩ = uniformSuperposition q := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, Nat.two_pow_pos q⟩]
  · simp only [basisState_apply, ↓reduceIte, mul_one, hadamardTensor_def, tensorGate_apply,
      qubitBit_zero_index, hadamardGate_apply, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
      and_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin, uniformSuperposition_apply]
    have hr : (1 / Real.sqrt 2 : ℝ) ^ q = 1 / Real.sqrt (2 ^ q) := by
      induction q with
      | zero => simp
      | succ q' ih =>
        rw [pow_succ, ih ⟨0, Nat.two_pow_pos q'⟩, pow_succ (2 : ℝ) q',
          Real.sqrt_mul (by positivity)]
        ring
    exact_mod_cast hr
  · intro k _ hk
    simp only [basisState_apply, hk, ↓reduceIte, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Gilliam's phase-shift gate $\mathbf{U}_G(\theta) = \mathbf{R}(2^{q_2 - 1}\theta) \otimes \cdots
\otimes \mathbf{R}(2^0\theta)$. -/
noncomputable def gilliamPhaseGate (q₂ : ℕ) (θ : ℝ) :
    Matrix (Fin (2 ^ q₂)) (Fin (2 ^ q₂)) ℂ :=
  tensorGate (fun b : Fin q₂ ↦ phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ))

lemma gilliamPhaseGate_def (q₂ : ℕ) (θ : ℝ) :
    gilliamPhaseGate q₂ θ =
      tensorGate (fun b : Fin q₂ ↦ phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ)) := rfl

/-- Unitarity of Gilliam's phase-shift gate $\mathbf{U}_G(\theta)$. -/
theorem gilliamPhaseGate_mem_unitaryGroup (q₂ : ℕ) (θ : ℝ) :
    gilliamPhaseGate q₂ θ ∈ Matrix.unitaryGroup (Fin (2 ^ q₂)) ℂ :=
  tensorGate_mem_unitaryGroup fun _ ↦ phaseGate_mem_unitaryGroup _

/-- Entry formula showing $\mathbf{U}_G(\theta)$ acts diagonally by $\Ket{i}_{q_2} \mapsto
e^{j i \theta} \Ket{i}_{q_2}$. -/
@[simp, grind =]
theorem gilliamPhaseGate_apply (q₂ : ℕ) (θ : ℝ) (i k : Fin (2 ^ q₂)) :
    gilliamPhaseGate q₂ θ i k =
      if i = k then Complex.exp (Complex.I * (i.val : ℂ) * θ) else 0 := by
  rw [gilliamPhaseGate_def, tensorGate_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, phaseGate_apply]
    have hterm : ∀ b : Fin q₂,
        (if qubitBit q₂ i b = 0 then (1 : ℂ)
          else Complex.exp (Complex.I * ↑((2 : ℝ) ^ (q₂ - 1 - b.val) * θ))) =
        Complex.exp (((qubitBit q₂ i b).val : ℂ) *
          (Complex.I * ((2 ^ (q₂ - 1 - b.val) : ℕ) : ℂ) * θ)) := by
      intro b
      have hbit : qubitBit q₂ i b = 0 ∨ qubitBit q₂ i b = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (i.val / 2 ^ (q₂ - 1 - b.val)) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hbit with hb | hb <;> rw [hb]
      · simp
      · simp only [Fin.reduceEq, ↓reduceIte, Fin.val_one, Nat.cast_one, one_mul]
        push_cast
        rw [mul_assoc]
    simp_rw [hterm]
    rw [← Complex.exp_sum]
    congr 1
    have hsum_cast : (∑ x : Fin q₂,
        ↑(qubitBit q₂ i x).val * (Complex.I * ((2 ^ (q₂ - 1 - x.val) : ℕ) : ℂ) * ↑θ)) =
        Complex.I * ((∑ x : Fin q₂, (qubitBit q₂ i x).val * 2 ^ (q₂ - 1 - x.val) : ℕ) : ℂ) *
          ↑θ := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hsum_cast, sum_qubitBit_mul_two_pow q₂ i]
  · simp only [hik, ↓reduceIte]
    have hbit_ne : ∃ b : Fin q₂, qubitBit q₂ i b ≠ qubitBit q₂ k b := by
      by_contra hnot
      push Not at hnot
      apply hik
      ext
      rw [← sum_qubitBit_mul_two_pow q₂ i, ← sum_qubitBit_mul_two_pow q₂ k]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hnot b]
    obtain ⟨b₀, hb₀⟩ := hbit_ne
    refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
    simp [phaseGate_apply, hb₀]

/-- Gilliam phase encoding: applying $\mathbf{U}_G(\theta')$ to the uniform superposition
produces $\frac{1}{\sqrt{2^{q_2}}} \sum_{i=0}^{2^{q_2}-1} e^{j i \theta'} \Ket{i}_{q_2}$. -/
theorem gilliamPhaseGate_mulVec_uniformSuperposition (q₂ : ℕ) (θ' : ℝ)
    (i : Fin (2 ^ q₂)) :
    (gilliamPhaseGate q₂ θ' *ᵥ uniformSuperposition q₂) i =
      (1 / Real.sqrt (2 ^ q₂) : ℂ) * Complex.exp (Complex.I * (i.val : ℂ) * θ') := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hk
    simp [gilliamPhaseGate_apply, hk.symm]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Inverse Quantum Fourier Transform matrix $\mathrm{IQFT}_{q_2}$. -/
noncomputable def iqftMatrix (q₂ : ℕ) : Matrix (Fin (2 ^ q₂)) (Fin (2 ^ q₂)) ℂ :=
  Matrix.of fun k i ↦
    (1 / Real.sqrt (2 ^ q₂) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) / ((2 ^ q₂ : ℕ) : ℂ))

lemma iqftMatrix_def (q₂ : ℕ) :
    iqftMatrix q₂ = Matrix.of fun k i : Fin (2 ^ q₂) ↦
      (1 / Real.sqrt (2 ^ q₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) /
          ((2 ^ q₂ : ℕ) : ℂ)) := rfl

@[simp, grind =]
lemma iqftMatrix_apply (q₂ : ℕ) (k i : Fin (2 ^ q₂)) :
    iqftMatrix q₂ k i =
      (1 / Real.sqrt (2 ^ q₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) /
          ((2 ^ q₂ : ℕ) : ℂ)) := rfl

private lemma sum_exp_root_of_unity {N : ℕ} (hN : 0 < N) (z : ℤ) :
    (∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) * (k.val : ℂ)) / (N : ℂ))) =
      if (N : ℤ) ∣ z then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) * (k.val : ℂ)) / (N : ℂ)) = ζ ^ k.val := by
    intro k
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hdvd : (N : ℤ) ∣ z
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨m, rfl⟩
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hζ]
    simp
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hz_eq : (z : ℂ) = (((N : ℤ) * m : ℤ) : ℂ) := by
        have hm' : 2 * Real.pi * Complex.I * (z : ℂ) =
            (2 * Real.pi * Complex.I) * (((N : ℤ) * m : ℤ) : ℂ) := by
          have hmul := congrArg (· * (N : ℂ)) hm
          rw [div_mul_cancel₀ _ hN0] at hmul
          push_cast
          linear_combination hmul
        exact mul_left_cancel₀ hpi0 hm'
      exact hdvd ⟨m, Int.cast_injective hz_eq⟩
    have hζ_pow : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I z
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- Unitarity of the Inverse Quantum Fourier Transform $\mathrm{IQFT}_{q_2}$. -/
theorem iqftMatrix_mem_unitaryGroup (q₂ : ℕ) :
    iqftMatrix q₂ ∈ Matrix.unitaryGroup (Fin (2 ^ q₂)) ℂ := by
  have hmul : (iqftMatrix q₂)ᴴ * iqftMatrix q₂ = 1 := by
    ext i₁ i₂
    have hstar : starRingEnd ℂ (1 / Real.sqrt (2 ^ q₂) : ℂ) = 1 / Real.sqrt (2 ^ q₂) := by
      simp only [map_div₀, map_one, Complex.conj_ofReal]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iqftMatrix_apply, RCLike.star_def,
      map_mul, hstar, Matrix.one_apply]
    have hconj : ∀ k : Fin (2 ^ q₂),
        starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * ((i₁.val * k.val : ℕ) : ℂ) /
          ((2 ^ q₂ : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((i₁.val * k.val : ℕ) : ℂ) /
          ((2 ^ q₂ : ℕ) : ℂ)) := by
      intro k
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    have hterm : ∀ k : Fin (2 ^ q₂),
        ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * ((i₁.val * k.val : ℕ) : ℂ) /
            ((2 ^ q₂ : ℕ) : ℂ)))) *
        ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((i₂.val * k.val : ℕ) : ℂ) /
            ((2 ^ q₂ : ℕ) : ℂ))) =
        (1 / ((2 ^ q₂ : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((i₁.val : ℤ) - (i₂.val : ℤ) : ℤ) : ℂ) * (k.val : ℂ)) /
            ((2 ^ q₂ : ℕ) : ℂ)) := by
      intro k
      rw [hconj k]
      have hr : (1 / Real.sqrt (2 ^ q₂) : ℝ) * (1 / Real.sqrt (2 ^ q₂) : ℝ) =
          1 / ((2 ^ q₂ : ℕ) : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity), Nat.cast_pow,
          Nat.cast_ofNat]
      have hsq : (1 / Real.sqrt (2 ^ q₂) : ℂ) * (1 / Real.sqrt (2 ^ q₂) : ℂ) =
          (1 / ((2 ^ q₂ : ℕ) : ℂ)) := by
        have hpush : (1 / Real.sqrt (2 ^ q₂) : ℂ) = ((1 / Real.sqrt (2 ^ q₂) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hpush, ← Complex.ofReal_mul, hr]
        push_cast
        rfl
      calc ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((i₁.val * k.val : ℕ) : ℂ) /
              ((2 ^ q₂ : ℕ) : ℂ))) *
          ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((i₂.val * k.val : ℕ) : ℂ) /
              ((2 ^ q₂ : ℕ) : ℂ)))
          = ((1 / Real.sqrt (2 ^ q₂) : ℂ) * (1 / Real.sqrt (2 ^ q₂) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((i₁.val * k.val : ℕ) : ℂ) /
                ((2 ^ q₂ : ℕ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((i₂.val * k.val : ℕ) : ℂ) /
                ((2 ^ q₂ : ℕ) : ℂ))) := by ring
        _ = (1 / ((2 ^ q₂ : ℕ) : ℂ)) * _ := by
            rw [hsq, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    simp_rw [hterm, ← Finset.mul_sum, sum_exp_root_of_unity (Nat.two_pow_pos q₂)]
    have hdvd_iff : ((2 ^ q₂ : ℕ) : ℤ) ∣ ((i₁.val : ℤ) - (i₂.val : ℤ)) ↔ i₁ = i₂ := by
      constructor
      · rintro ⟨m, hm⟩
        have hN_pos : (0 : ℤ) < ((2 ^ q₂ : ℕ) : ℤ) := by positivity
        have hlt1 : (i₁.val : ℤ) < ((2 ^ q₂ : ℕ) : ℤ) := by exact_mod_cast i₁.isLt
        have hlt2 : (i₂.val : ℤ) < ((2 ^ q₂ : ℕ) : ℤ) := by exact_mod_cast i₂.isLt
        have hm0 : m = 0 := by nlinarith
        subst hm0
        ext
        omega
      · rintro rfl
        rw [sub_self]
        exact dvd_zero _
    simp_rw [hdvd_iff]
    by_cases hij : i₁ = i₂
    · simp only [hij, ↓reduceIte]
      have hN0 : ((2 ^ q₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      exact one_div_mul_cancel hN0
    · simp only [hij, ↓reduceIte, mul_zero]
  rw [Matrix.mem_unitaryGroup_iff']
  exact hmul

/-- Inverse QFT state recovery: applying $\mathrm{IQFT}_{q_2}$ to the phase-encoded uniform
superposition for integer `m : ℤ` yields the unit-norm computational basis state
$\Ket{m \bmod 2^{q_2}}_{q_2}$. -/
theorem iqftMatrix_mulVec_phaseState (q₂ : ℕ) (m : ℤ) :
    iqftMatrix q₂ *ᵥ (fun i : Fin (2 ^ q₂) ↦
      (1 / Real.sqrt (2 ^ q₂) : ℂ) *
        Complex.exp (Complex.I * (i.val : ℂ) *
          (2 * Real.pi * (m : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))) =
      basisState q₂ (twoComplementFin q₂ m) := by
  ext k
  rw [Matrix.mulVec, dotProduct]
  have hr : (1 / Real.sqrt (2 ^ q₂) : ℝ) * (1 / Real.sqrt (2 ^ q₂) : ℝ) =
      1 / ((2 ^ q₂ : ℕ) : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity), Nat.cast_pow,
      Nat.cast_ofNat]
  have hsq : (1 / Real.sqrt (2 ^ q₂) : ℂ) * (1 / Real.sqrt (2 ^ q₂) : ℂ) =
      (1 / ((2 ^ q₂ : ℕ) : ℂ)) := by
    have hpush : (1 / Real.sqrt (2 ^ q₂) : ℂ) = ((1 / Real.sqrt (2 ^ q₂) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpush, ← Complex.ofReal_mul, hr]
    push_cast
    rfl
  have hterm : ∀ i : Fin (2 ^ q₂),
      iqftMatrix q₂ k i *
        ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
          Complex.exp (Complex.I * (i.val : ℂ) *
            (2 * Real.pi * (m : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))) =
      (1 / ((2 ^ q₂ : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((m - (k.val : ℤ) : ℤ) : ℂ) * (i.val : ℂ)) / ((2 ^ q₂ : ℕ) : ℂ)) := by
    intro i
    rw [iqftMatrix_apply]
    calc ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) /
            ((2 ^ q₂ : ℕ) : ℂ))) *
          ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
            Complex.exp (Complex.I * (i.val : ℂ) *
              (2 * Real.pi * (m : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))))
        = ((1 / Real.sqrt (2 ^ q₂) : ℂ) * (1 / Real.sqrt (2 ^ q₂) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) /
              ((2 ^ q₂ : ℕ) : ℂ)) *
            Complex.exp (Complex.I * (i.val : ℂ) *
              (2 * Real.pi * (m : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))) := by ring
      _ = (1 / ((2 ^ q₂ : ℕ) : ℂ)) * _ := by
          rw [hsq, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_root_of_unity (Nat.two_pow_pos q₂), basisState_apply]
  have hdvd_iff : ((2 ^ q₂ : ℕ) : ℤ) ∣ (m - (k.val : ℤ)) ↔ k = twoComplementFin q₂ m := by
    rw [Fin.ext_iff, val_twoComplementFin, twoComplementNat_def]
    have hpow_eq : (2 ^ q₂ : ℤ) = ((2 ^ q₂ : ℕ) : ℤ) := by push_cast; rfl
    rw [hpow_eq]
    have hpos : (0 : ℤ) < ((2 ^ q₂ : ℕ) : ℤ) := by positivity
    have hk_lt : (k.val : ℤ) < ((2 ^ q₂ : ℕ) : ℤ) := by exact_mod_cast k.isLt
    constructor
    · rintro ⟨q, hq⟩
      have hm_eq : m = ((2 ^ q₂ : ℕ) : ℤ) * q + (k.val : ℤ) := by omega
      have hmod : m % ((2 ^ q₂ : ℕ) : ℤ) = (k.val : ℤ) := by
        rw [hm_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hk_lt]
      rw [hmod]
      exact Int.toNat_natCast k.val
    · intro hval
      have hmod_nn : 0 ≤ m % ((2 ^ q₂ : ℕ) : ℤ) := Int.emod_nonneg m (ne_of_gt hpos)
      have hmod_eq : m % ((2 ^ q₂ : ℕ) : ℤ) = (k.val : ℤ) := by
        rw [hval, Int.toNat_of_nonneg hmod_nn]
      refine ⟨m / ((2 ^ q₂ : ℕ) : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod m ((2 ^ q₂ : ℕ) : ℤ)
      omega
  simp_rw [hdvd_iff]
  by_cases hk : k = twoComplementFin q₂ m
  · simp only [hk, ↓reduceIte]
    have hN0 : ((2 ^ q₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    exact one_div_mul_cancel hN0
  · simp only [hk, ↓reduceIte, mul_zero]

/-- Normalization counterexample for subnormalized IQFT outputs: for $q_2 = 1$ and $m = 0$, the
unitary output `iqftMatrix 1 *ᵥ ...` has squared $\ell^2$-norm `1`, whereas
`(1 / Real.sqrt 2 : ℂ) • basisState 1 0` has squared $\ell^2$-norm `1 / 2 ≠ 1`. -/
theorem erratum_eq_iqft_norm_counterexample :
    let ψ := iqftMatrix 1 *ᵥ (fun i : Fin (2 ^ 1) ↦
      (1 / Real.sqrt (2 ^ 1) : ℂ) *
        Complex.exp (Complex.I * (i.val : ℂ) *
          (2 * Real.pi * ((0 : ℤ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ))))
    let ψ_paper : Fin (2 ^ 1) → ℂ :=
      (1 / Real.sqrt (2 ^ 1) : ℂ) • basisState 1 (twoComplementFin 1 0)
    (∑ k : Fin (2 ^ 1), Complex.normSq (ψ k)) = 1 ∧
      (∑ k : Fin (2 ^ 1), Complex.normSq (ψ_paper k)) = 1 / 2 := by
  dsimp only
  rw [iqftMatrix_mulVec_phaseState 1 0]
  have hfin0 : twoComplementFin 1 0 = ⟨0, by decide⟩ := by
    ext; simp [twoComplementNat]
  rw [hfin0]
  constructor
  · change (∑ k : Fin 2, Complex.normSq (basisState 1 ⟨0, by decide⟩ k)) = 1
    rw [Fin.sum_univ_two]
    simp [basisState_apply]
  · change (∑ k : Fin 2,
      Complex.normSq (((1 / Real.sqrt (2 ^ 1) : ℂ) • basisState 1 ⟨0, by decide⟩) k)) = 1 / 2
    rw [Fin.sum_univ_two]
    simp [basisState_apply, Complex.normSq_ofReal, Real.mul_self_sqrt]

/-- Controlled phase-encoding unitary operator on `q₁ + q₂` qubits applying
$\mathbf{U}_G(2\pi (E(\mathbf{x}) - y) / 2^{q_2})$ conditioned on $\Ket{\mathbf{x}}_{q_1}$. -/
noncomputable def ctrlPhaseMatrix (q₁ q₂ : ℕ) (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  (Matrix.of fun (p₁ p₂ : Fin (2 ^ q₁) × Fin (2 ^ q₂)) ↦
    if p₁.1 = p₂.1 then
      gilliamPhaseGate q₂
        (2 * Real.pi * ((E ((bitsToFin q₁).symm p₁.1) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))
        p₁.2 p₂.2
    else 0).submatrix (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm

/-- Unitarity of the controlled phase-encoding matrix `ctrlPhaseMatrix`. -/
theorem ctrlPhaseMatrix_mem_unitaryGroup (q₁ q₂ : ℕ) (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    ctrlPhaseMatrix q₁ q₂ E y ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change ctrlPhaseMatrix q₁ q₂ E y ∈ unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [ctrlPhaseMatrix, Matrix.submatrix_equiv_mem_unitary]
  set B : Matrix (Fin (2 ^ q₁) × Fin (2 ^ q₂)) (Fin (2 ^ q₁) × Fin (2 ^ q₂)) ℂ :=
    Matrix.of fun p₁ p₂ ↦ if p₁.1 = p₂.1 then
      gilliamPhaseGate q₂
        (2 * Real.pi * ((E ((bitsToFin q₁).symm p₁.1) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))
        p₁.2 p₂.2
    else 0
  have hmul : Bᴴ * B = 1 := by
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hsum_x : ∀ x : Fin (2 ^ q₁),
        (∑ i : Fin (2 ^ q₂),
          star (if x = x₁ then gilliamPhaseGate q₂
            (2 * Real.pi * ((E ((bitsToFin q₁).symm x) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))
            i i₁ else 0) *
          (if x = x₂ then gilliamPhaseGate q₂
            (2 * Real.pi * ((E ((bitsToFin q₁).symm x) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))
            i i₂ else 0)) =
        if x = x₁ ∧ x = x₂ then
          if i₁ = i₂ then 1 else 0
        else 0 := by
      intro x
      by_cases hx1 : x = x₁ <;> by_cases hx2 : x = x₂
      · subst hx1 hx2
        simp only [↓reduceIte, and_self]
        have hU := Matrix.mem_unitaryGroup_iff'.mp (gilliamPhaseGate_mem_unitaryGroup q₂
          (2 * Real.pi * ((E ((bitsToFin q₁).symm x) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))
        have hent := congrFun (congrFun hU i₁) i₂
        simpa [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply] using hent
      · simp [hx2]
      · simp [hx1]
      · simp [hx1]
    simp_rw [hsum_x]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂
      · subst hx; simp [Matrix.one_apply, Prod.ext_iff]
      · simp [Prod.ext_iff, hx]
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ x₁) hmem
  rw [Matrix.mem_unitaryGroup_iff']
  exact hmul

/-- Gilliam's state preparation operator $\mathbf{A}_y$ on `q₁ + q₂` qubits. -/
noncomputable def gilliamStatePrepMatrix (q₁ q₂ : ℕ) (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
      (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) *
    ctrlPhaseMatrix q₁ q₂ E y *
    hadamardTensor (q₁ + q₂)

lemma gilliamStatePrepMatrix_def (q₁ q₂ : ℕ) (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    gilliamStatePrepMatrix q₁ q₂ E y =
      (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
          (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) *
        ctrlPhaseMatrix q₁ q₂ E y *
        hadamardTensor (q₁ + q₂) := rfl

/-- Unitarity of Gilliam's state preparation operator $\mathbf{A}_y$. -/
theorem gilliamStatePrepMatrix_mem_unitaryGroup (q₁ q₂ : ℕ)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    gilliamStatePrepMatrix q₁ q₂ E y ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change gilliamStatePrepMatrix q₁ q₂ E y ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [gilliamStatePrepMatrix_def]
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (ctrlPhaseMatrix_mem_unitaryGroup q₁ q₂ E y))
    (hadamardTensor_mem_unitaryGroup (q₁ + q₂))
  rw [Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary (Submonoid.one_mem _) (iqftMatrix_mem_unitaryGroup q₂)

/-- **Gilliam state preparation identity**:
$\mathbf{A}_y \Ket{0}_{q_1 + q_2} = \frac{1}{\sqrt{2^{q_1}}} \sum_{\mathbf{x} \in
\mathbb{F}_2^{q_1}} \Ket{\mathbf{x}}_{q_1} \Ket{(E(\mathbf{x}) - y) \bmod 2^{q_2}}_{q_2}$. -/
theorem gilliamStatePrepMatrix_mulVec_basisState_zero (q₁ q₂ : ℕ)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) (k : Fin (2 ^ (q₁ + q₂))) :
    (gilliamStatePrepMatrix q₁ q₂ E y *ᵥ basisState (q₁ + q₂) ⟨0, Nat.two_pow_pos _⟩) k =
      (1 / Real.sqrt (2 ^ q₁) : ℂ) *
        if ((qubitSplitEquiv q₁ q₂).symm k).2 =
            twoComplementFin q₂ (E ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1) - y)
          then 1 else 0 := by
  rw [gilliamStatePrepMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hadamardTensor_mulVec_basisState_zero]
  set x := ((qubitSplitEquiv q₁ q₂).symm k).1
  set i := ((qubitSplitEquiv q₁ q₂).symm k).2
  have hstep2 : ∀ m : Fin (2 ^ (q₁ + q₂)),
      (ctrlPhaseMatrix q₁ q₂ E y *ᵥ uniformSuperposition (q₁ + q₂)) m =
        (1 / Real.sqrt (2 ^ q₁) : ℂ) * ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
          Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm m).2.val : ℂ) *
            (2 * Real.pi * ((E ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm m).1) - y : ℤ) :
              ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))) := by
    intro m
    set xm := ((qubitSplitEquiv q₁ q₂).symm m).1
    set im := ((qubitSplitEquiv q₁ q₂).symm m).2
    rw [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (qubitSplitEquiv q₁ q₂)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xm]
    · rw [Finset.sum_eq_single im]
      · simp only [ctrlPhaseMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.of_apply, ↓reduceIte, gilliamPhaseGate_apply, uniformSuperposition_apply, xm, im]
        have hsqrt : (1 / Real.sqrt (2 ^ (q₁ + q₂)) : ℂ) =
            (1 / Real.sqrt (2 ^ q₁) : ℂ) * (1 / Real.sqrt (2 ^ q₂) : ℂ) := by
          have hr : (1 / Real.sqrt (2 ^ (q₁ + q₂)) : ℝ) =
              (1 / Real.sqrt (2 ^ q₁) : ℝ) * (1 / Real.sqrt (2 ^ q₂) : ℝ) := by
            rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul (by positivity)]
            congr 2
            rw [pow_add]
          have hp12 : (1 / Real.sqrt (2 ^ (q₁ + q₂)) : ℂ) =
              ((1 / Real.sqrt (2 ^ (q₁ + q₂)) : ℝ) : ℂ) := by push_cast; rfl
          have hp1 : (1 / Real.sqrt (2 ^ q₁) : ℂ) =
              ((1 / Real.sqrt (2 ^ q₁) : ℝ) : ℂ) := by push_cast; rfl
          have hp2 : (1 / Real.sqrt (2 ^ q₂) : ℂ) =
              ((1 / Real.sqrt (2 ^ q₂) : ℝ) : ℂ) := by push_cast; rfl
          rw [hp12, hp1, hp2, ← Complex.ofReal_mul, hr]
        rw [hsqrt]
        push_cast
        ring
      · intro j _ hj
        simp [ctrlPhaseMatrix, gilliamPhaseGate_apply, hj.symm, im]
      · intro hmem
        exact absurd (Finset.mem_univ im) hmem
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ctrlPhaseMatrix, hx'.symm, xm]
    · intro hmem
      exact absurd (Finset.mem_univ xm) hmem
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hstep2]
  rw [← Equiv.sum_comp (qubitSplitEquiv q₁ q₂)]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single x]
  · have hqft := congrFun (iqftMatrix_mulVec_phaseState q₂
      (E ((bitsToFin q₁).symm x) - y)) i
    rw [Matrix.mulVec, dotProduct, basisState_apply] at hqft
    calc (∑ j : Fin (2 ^ q₂),
          (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
              (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm)
            k (qubitSplitEquiv q₁ q₂ (x, j)) *
          ((1 / Real.sqrt (2 ^ q₁) : ℂ) * ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
            Complex.exp (Complex.I * (j.val : ℂ) *
              (2 * Real.pi * ((E ((bitsToFin q₁).symm x) - y : ℤ) : ℝ) /
                ((2 ^ q₂ : ℕ) : ℝ))))))
        = (1 / Real.sqrt (2 ^ q₁) : ℂ) * ∑ j : Fin (2 ^ q₂),
            iqftMatrix q₂ i j * ((1 / Real.sqrt (2 ^ q₂) : ℂ) *
              Complex.exp (Complex.I * (j.val : ℂ) *
                (2 * Real.pi * ((E ((bitsToFin q₁).symm x) - y : ℤ) : ℝ) /
                  ((2 ^ q₂ : ℕ) : ℝ)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, one_mul, x, i]
          ring
      _ = (1 / Real.sqrt (2 ^ q₁) : ℂ) *
            if i = twoComplementFin q₂ (E ((bitsToFin q₁).symm x) - y) then 1 else 0 := by
          rw [hqft]
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, hx'.symm, x]
  · intro hmem
    exact absurd (Finset.mem_univ x) hmem

/-- Single Pauli-Z gate acting on the leading qubit of the `q₂`-qubit objective register. -/
noncomputable def signOracleQ2 (q₂ : ℕ) (hq₂ : 1 ≤ q₂) :
    Matrix (Fin (2 ^ q₂)) (Fin (2 ^ q₂)) ℂ :=
  tensorGate (fun b : Fin q₂ ↦ if b = ⟨0, hq₂⟩ then pauliZGate else 1)

theorem signOracleQ2_mem_unitaryGroup (q₂ : ℕ) (hq₂ : 1 ≤ q₂) :
    signOracleQ2 q₂ hq₂ ∈ Matrix.unitaryGroup (Fin (2 ^ q₂)) ℂ := by
  refine tensorGate_mem_unitaryGroup fun b ↦ ?_
  split_ifs
  · exact pauliZGate_mem_unitaryGroup
  · exact Submonoid.one_mem _

@[simp, grind =]
theorem signOracleQ2_apply (q₂ : ℕ) (hq₂ : 1 ≤ q₂) (i k : Fin (2 ^ q₂)) :
    signOracleQ2 q₂ hq₂ i k =
      if i = k then (if 2 ^ (q₂ - 1) ≤ i.val then (-1 : ℂ) else 1) else 0 := by
  rw [signOracleQ2, tensorGate_apply]
  let b₀ : Fin q₂ := ⟨0, hq₂⟩
  have hprod_ne : ∀ b : Fin q₂, b ≠ b₀ →
      (if b = ⟨0, hq₂⟩ then pauliZGate else (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (qubitBit q₂ i b) (qubitBit q₂ k b) =
      if qubitBit q₂ i b = qubitBit q₂ k b then 1 else 0 := by
    intro b hb
    simp only [b₀, hb, ↓reduceIte, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single b₀]
    · simp only [b₀, ↓reduceIte, pauliZGate_apply, qubitBit_def, Nat.sub_zero]
      have hdiv_lt : i.val / 2 ^ (q₂ - 1) < 2 := by
        refine Nat.div_lt_of_lt_mul ?_
        have hpow : 2 * 2 ^ (q₂ - 1) = 2 ^ q₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q₂ ≠ 0)
          rw [Nat.succ_sub_one, pow_succ']
        rw [mul_comm, hpow]
        exact i.isLt
      by_cases hle : 2 ^ (q₂ - 1) ≤ i.val
      · have h1 : i.val / 2 ^ (q₂ - 1) = 1 := by
          have hge1 : 1 ≤ i.val / 2 ^ (q₂ - 1) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos (q₂ - 1))).mpr (by simpa using hle)
          omega
        simp only [hle, ↓reduceIte]
        have hfin : (⟨(i.val / 2 ^ (q₂ - 1)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by
          ext; simp [h1]
        simp [hfin]
      · have h0 : i.val / 2 ^ (q₂ - 1) = 0 := Nat.div_eq_of_lt (not_le.mp hle)
        simp only [hle, ↓reduceIte]
        have hfin : (⟨(i.val / 2 ^ (q₂ - 1)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by
          ext; simp [h0]
        simp [hfin]
    · intro b _ hb
      rw [hprod_ne b hb]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ b₀) hmem
  · simp only [hik, ↓reduceIte]
    have hbit_ne : ∃ b : Fin q₂, qubitBit q₂ i b ≠ qubitBit q₂ k b := by
      by_contra hnot
      push Not at hnot
      apply hik
      ext
      rw [← sum_qubitBit_mul_two_pow q₂ i, ← sum_qubitBit_mul_two_pow q₂ k]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hnot b]
    obtain ⟨b₁, hb₁⟩ := hbit_ne
    refine Finset.prod_eq_zero (Finset.mem_univ b₁) ?_
    by_cases hb : b₁ = b₀
    · subst hb
      simp [b₀, pauliZGate_apply, hb₁]
    · rw [hprod_ne b₁ hb]
      simp [hb₁]

/-- Quantum oracle $\mathbf{O} = \mathbf{I}_{2^{q_1}} \otimes \mathbf{Z} \otimes
\mathbf{I}_{2^{q_2 - 1}}$ acting by a single Pauli-Z gate on the sign qubit of the $q_2$-qubit
objective register. -/
noncomputable def twoComplementSignOracle (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  ((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ signOracleQ2 q₂ hq₂).submatrix
    (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm

/-- Unitarity of the Pauli-Z sign oracle `twoComplementSignOracle`. -/
theorem twoComplementSignOracle_mem_unitaryGroup (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂) :
    twoComplementSignOracle q₁ q₂ hq₂ ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change twoComplementSignOracle q₁ q₂ hq₂ ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [twoComplementSignOracle, Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary (Submonoid.one_mem _)
    (signOracleQ2_mem_unitaryGroup q₂ hq₂)

/-- **Pauli-Z oracle phase flip**: under the two's-complement range condition
$-2^{q_2 - 1} \le E(\mathbf{x}) - y < 2^{q_2 - 1}$, applying `twoComplementSignOracle` to
$\mathbf{A}_y \Ket{0}_{q_1 + q_2}$ flips the sign of
$\Ket{\mathbf{x}}_{q_1} \Ket{(E(\mathbf{x}) - y) \bmod 2^{q_2}}_{q_2}$ if and only if
$E(\mathbf{x}) < y$. -/
theorem twoComplementSignOracle_mulVec_statePrep (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ)
    (hlo : ∀ x : Fin q₁ → ZMod 2, -(2 : ℤ) ^ (q₂ - 1) ≤ E x - y)
    (hhi : ∀ x : Fin q₁ → ZMod 2, E x - y < (2 : ℤ) ^ (q₂ - 1))
    (k : Fin (2 ^ (q₁ + q₂))) :
    (twoComplementSignOracle q₁ q₂ hq₂ *ᵥ
        (gilliamStatePrepMatrix q₁ q₂ E y *ᵥ basisState (q₁ + q₂) ⟨0, Nat.two_pow_pos _⟩)) k =
      (if E ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1) < y then (-1 : ℂ) else 1) *
        (gilliamStatePrepMatrix q₁ q₂ E y *ᵥ basisState (q₁ + q₂) ⟨0, Nat.two_pow_pos _⟩) k := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (qubitSplitEquiv q₁ q₂)]
  simp only [Fintype.sum_prod_type]
  obtain ⟨⟨x, i⟩, rfl⟩ := (qubitSplitEquiv q₁ q₂).surjective k
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single i]
    · rw [gilliamStatePrepMatrix_mulVec_basisState_zero]
      simp only [twoComplementSignOracle, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, signOracleQ2_apply, ↓reduceIte]
      set xb := (bitsToFin q₁).symm x
      by_cases hi : i = twoComplementFin q₂ (E xb - y)
      · have hval_eq : i.val = twoComplementNat q₂ (E xb - y) := by
          rw [hi, val_twoComplementFin]
        have hlt_iff : 2 ^ (q₂ - 1) ≤ i.val ↔ E xb < y := by
          rw [hval_eq]
          exact (neg_iff_msb_twoComplementNat hq₂ (hlo xb) (hhi xb)).symm.trans sub_lt_zero
        by_cases hneg : E xb < y
        · have hge : 2 ^ (q₂ - 1) ≤ i.val := hlt_iff.mpr hneg
          simp only [hge, hneg, ↓reduceIte]
        · have hnge : ¬ 2 ^ (q₂ - 1) ≤ i.val := mt hlt_iff.mp hneg
          simp only [hnge, hneg, ↓reduceIte]
      · simp only [hi, ↓reduceIte, mul_zero]
    · intro j _ hj
      simp [twoComplementSignOracle, Matrix.kroneckerMap_apply, signOracleQ2_apply, hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [twoComplementSignOracle]
    simp [Matrix.kroneckerMap_apply, hx'.symm]
  · intro hmem
    exact absurd (Finset.mem_univ x) hmem

/-- Zero-state reflection matrix $\mathbf{D} = 2\Ket{0}_q\Bra{0}_q - \mathbf{I}_{2^q}$. -/
def groverDiffusionMatrix (q : ℕ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.of fun i j ↦ (if i.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) - if i = j then 1 else 0

lemma groverDiffusionMatrix_def (q : ℕ) :
    groverDiffusionMatrix q =
      Matrix.of fun i j : Fin (2 ^ q) ↦
        (if i.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) - if i = j then 1 else 0 := rfl

@[simp, grind =]
lemma groverDiffusionMatrix_apply (q : ℕ) (i j : Fin (2 ^ q)) :
    groverDiffusionMatrix q i j =
      (if i.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) - if i = j then 1 else 0 := rfl

/-- Unitarity of the zero-state reflection matrix `groverDiffusionMatrix q`. -/
theorem groverDiffusionMatrix_mem_unitaryGroup (q : ℕ) :
    groverDiffusionMatrix q ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  have hmul : (groverDiffusionMatrix q)ᴴ * groverDiffusionMatrix q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, groverDiffusionMatrix_apply,
      Matrix.one_apply]
    have hconj : ∀ a b : Fin (2 ^ q),
        star ((if a.val = 0 ∧ b.val = 0 then (2 : ℂ) else 0) - if a = b then (1 : ℂ) else 0) =
        (if b.val = 0 ∧ a.val = 0 then (2 : ℂ) else 0) - if b = a then 1 else 0 := by
      intro a b
      by_cases hab : a = b <;> by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
        simp [hab, ha, hb, eq_comm]
    simp_rw [hconj]
    have hexp : ∀ k : Fin (2 ^ q),
        ((if i.val = 0 ∧ k.val = 0 then (2 : ℂ) else 0) - if i = k then 1 else 0) *
          ((if k.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) - if k = j then 1 else 0) =
        (if k = 0 then (if i.val = 0 ∧ j.val = 0 then (4 : ℂ) else 0) else 0) -
        (if k = j then (if i.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) else 0) -
        (if k = i then (if i.val = 0 ∧ j.val = 0 then (2 : ℂ) else 0) else 0) +
        (if k = i then (if i = j then (1 : ℂ) else 0) else 0) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
        · subst hi0 hj0; simp; norm_num
        · subst hi0
          have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [Ne.symm hj0, hjv]
        · subst hj0
          have hiv : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          simp [hi0, Ne.symm hi0, hiv]
        · have hiv : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [hi0, Ne.symm hi0, Ne.symm hj0, hiv, hjv]
      · have hkv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki hkj; simp [hk0, hkv]
        · subst hki; simp [hk0, hkv, hkj]
        · subst hkj; simp [hk0, hkv, Ne.symm hki]
        · simp [hk0, hkv, hki, Ne.symm hki, hkj]
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    split_ifs <;> norm_num
  rw [Matrix.mem_unitaryGroup_iff']
  exact hmul

/-- Grover amplitude-amplification operator
$\mathbf{G} = \mathbf{A}_y \mathbf{D} \mathbf{A}_y^H \mathbf{O}$ on `q₁ + q₂` qubits. -/
noncomputable def groverOperator (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  gilliamStatePrepMatrix q₁ q₂ E y *
    groverDiffusionMatrix (q₁ + q₂) *
    (gilliamStatePrepMatrix q₁ q₂ E y)ᴴ *
    twoComplementSignOracle q₁ q₂ hq₂

lemma groverOperator_def (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    groverOperator q₁ q₂ hq₂ E y =
      gilliamStatePrepMatrix q₁ q₂ E y *
        groverDiffusionMatrix (q₁ + q₂) *
        (gilliamStatePrepMatrix q₁ q₂ E y)ᴴ *
        twoComplementSignOracle q₁ q₂ hq₂ := rfl

/-- Unitarity of the Grover amplitude-amplification operator $\mathbf{G}$. -/
theorem groverOperator_mem_unitaryGroup (q₁ q₂ : ℕ) (hq₂ : 1 ≤ q₂)
    (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    groverOperator q₁ q₂ hq₂ E y ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change groverOperator q₁ q₂ hq₂ E y ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [groverOperator_def]
  have hA : gilliamStatePrepMatrix q₁ q₂ E y ∈
      unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ) :=
    gilliamStatePrepMatrix_mem_unitaryGroup q₁ q₂ E y
  have hD : groverDiffusionMatrix (q₁ + q₂) ∈
      unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ) :=
    groverDiffusionMatrix_mem_unitaryGroup (q₁ + q₂)
  have hO : twoComplementSignOracle q₁ q₂ hq₂ ∈
      unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ) :=
    twoComplementSignOracle_mem_unitaryGroup q₁ q₂ hq₂
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hA hD)
    (Unitary.star_mem hA)) hO

end QuantumCircuit

/-! ### Section III-D: Quantum Gate Counts for State Preparation (Table II) -/

section QuantumGateCounts

/-- Number of Hadamard gates $G_{\mathrm{H}} = q_1 + q_2$. -/
def gateCountH (q₁ q₂ : ℕ) : ℕ := q₁ + q₂

lemma gateCountH_def (q₁ q₂ : ℕ) : gateCountH q₁ q₂ = q₁ + q₂ := rfl

@[simp, grind =]
lemma gateCountH_apply (q₁ q₂ : ℕ) : gateCountH q₁ q₂ = q₁ + q₂ := rfl

/-- Number of single-qubit phase gates $G_{\mathrm{R}} = q_2$. -/
def gateCountR (q₂ : ℕ) : ℕ := q₂

lemma gateCountR_def (q₂ : ℕ) : gateCountR q₂ = q₂ := rfl

@[simp, grind =]
lemma gateCountR_apply (q₂ : ℕ) : gateCountR q₂ = q₂ := rfl

/-- Number of 1-controlled phase gates $G_{\mathrm{1\text{-}CR}} = q_1 q_2$. -/
def gateCount1CR (q₁ q₂ : ℕ) : ℕ := q₁ * q₂

lemma gateCount1CR_def (q₁ q₂ : ℕ) : gateCount1CR q₁ q₂ = q₁ * q₂ := rfl

@[simp, grind =]
lemma gateCount1CR_apply (q₁ q₂ : ℕ) : gateCount1CR q₁ q₂ = q₁ * q₂ := rfl

/-- Number of 2-controlled phase gates $G_{\mathrm{2\text{-}CR}} = \binom{q_1}{2} q_2$. -/
def gateCount2CR (q₁ q₂ : ℕ) : ℕ := Nat.choose q₁ 2 * q₂

lemma gateCount2CR_def (q₁ q₂ : ℕ) : gateCount2CR q₁ q₂ = Nat.choose q₁ 2 * q₂ := rfl

@[simp, grind =]
lemma gateCount2CR_apply (q₁ q₂ : ℕ) : gateCount2CR q₁ q₂ = Nat.choose q₁ 2 * q₂ := rfl

/-- Number of $\mathrm{IQFT}$ blocks (`1`). -/
def gateCountIQFT : ℕ := 1

@[simp, grind =]
lemma gateCountIQFT_eq : gateCountIQFT = 1 := rfl

/-- Total elementary gate count $G_{\mathrm{H}} + G_{\mathrm{R}} + G_{\mathrm{1\text{-}CR}} +
G_{\mathrm{2\text{-}CR}}$. -/
def gateCountTotal (q₁ q₂ : ℕ) : ℕ :=
  gateCountH q₁ q₂ + gateCountR q₂ + gateCount1CR q₁ q₂ + gateCount2CR q₁ q₂

lemma gateCountTotal_def (q₁ q₂ : ℕ) :
    gateCountTotal q₁ q₂ =
      gateCountH q₁ q₂ + gateCountR q₂ + gateCount1CR q₁ q₂ + gateCount2CR q₁ q₂ := rfl

/-- Exact polynomial identity for `gateCount2CR` matching $q_1 (q_1 - 1) q_2 / 2$. -/
theorem gateCount2CR_eq_mul_div (q₁ q₂ : ℕ) :
    gateCount2CR q₁ q₂ = q₁ * (q₁ - 1) * q₂ / 2 := by
  rw [gateCount2CR_def, Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self q₁
  rw [hk, ← two_mul]
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k * q₂ / 2 = k * q₂ := by
    rw [mul_assoc]
    omega
  rw [h1, h2]

/-- Total elementary gate count identity
$G_{\mathrm{total}} = q_1 + (2 + q_1 + \binom{q_1}{2}) q_2$. -/
theorem gateCountTotal_eq (q₁ q₂ : ℕ) :
    gateCountTotal q₁ q₂ = q₁ + (2 + q₁ + Nat.choose q₁ 2) * q₂ := by
  rw [gateCountTotal_def, gateCountH_def, gateCountR_def, gateCount1CR_def, gateCount2CR_def]
  ring

/-- Objective-qubit reduction monotonicity: reducing objective qubits from $q_2'$ to $q_2''$
strictly reduces every elementary gate count for `2 ≤ q₁`. -/
theorem gateCount_strictMono_of_lt {q₁ q₂'' q₂' : ℕ} (hq₁ : 2 ≤ q₁) (hlt : q₂'' < q₂') :
    gateCountH q₁ q₂'' < gateCountH q₁ q₂' ∧
      gateCountR q₂'' < gateCountR q₂' ∧
      gateCount1CR q₁ q₂'' < gateCount1CR q₁ q₂' ∧
      gateCount2CR q₁ q₂'' < gateCount2CR q₁ q₂' ∧
      gateCountTotal q₁ q₂'' < gateCountTotal q₁ q₂' := by
  have hchoose : 0 < Nat.choose q₁ 2 := Nat.choose_pos hq₁
  rw [gateCountH_def, gateCountH_def, gateCountR_def, gateCountR_def]
  refine ⟨by omega, by omega, Nat.mul_lt_mul_of_pos_left hlt (by omega),
    Nat.mul_lt_mul_of_pos_left hlt hchoose, ?_⟩
  rw [gateCountTotal_eq, gateCountTotal_eq]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt (by omega)) q₁

end QuantumGateCounts

end Papers.arxiv_2211_04637
