module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11443.Model
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

/-!
# Simulation of Classical Oracles by Pseudo-Classical Oracles

Formalizes the reduction in Sections 3.2 and 4 (`main.tex:195, 294`) of Ansis Rosmanis,
"Hybrid Quantum-Classical Search Algorithms" (`arXiv:2202.11443`): every hybrid algorithm using
the classical oracle `𝒪_x` and quantum oracle `𝒬_x` is simulated with identical output
probabilities on every input `x : Fin n → Bool` by a hybrid algorithm using the pseudo-classical
oracle `𝒫_x` and quantum oracle `𝒬_x` with the exact same query schedule `(T_c, T_q)`.

The simulation adjoins `τ_c · ⌈log₂ n⌉` fresh ancilla qubits initialized to `|0⟩`. Immediately
before the `j`-th classical query, a unitary coherently XORs the binary representation of the
index register into the `j`-th ancilla block, which is never touched again. Tracing out the
ancilla register implements standard-basis index dephasing before each `𝒫_x` call, reproducing
`𝒪_x` exactly.

## Main results

* `Papers.arxiv_2202_11443.exists_pseudoClassical_simulating_classical`: for every
  `alg : HybridAlgorithm n 𝒜`, there exists `alg' : HybridAlgorithm n 𝒜` with the same query
  schedule (`numQueries`, `numClassical`, `numQuantum`) whose pseudo-classical output probabilities
  equal `alg`'s classical output probabilities on all inputs `x` and answers `a`.
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Ancilla register splitting and partial trace -/

private def leftBits {m ℓ : ℕ} (u : Fin (m + ℓ) → Bool) : Fin m → Bool :=
  fun r ↦ u ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right m ℓ)⟩

private def rightBits {m ℓ : ℕ} (u : Fin (m + ℓ) → Bool) : Fin ℓ → Bool :=
  fun r ↦ u ⟨m + r.val, Nat.add_lt_add_left r.isLt m⟩

private def mergeBits {m ℓ : ℕ} (a : Fin m → Bool) (w : Fin ℓ → Bool) : Fin (m + ℓ) → Bool :=
  fun r ↦ if h : r.val < m then a ⟨r.val, h⟩ else w ⟨r.val - m, by omega⟩

private theorem leftBits_mergeBits {m ℓ : ℕ} (a : Fin m → Bool) (w : Fin ℓ → Bool) :
    leftBits (mergeBits a w) = a := by
  ext r
  simp [leftBits, mergeBits, r.isLt]

private theorem rightBits_mergeBits {m ℓ : ℕ} (a : Fin m → Bool) (w : Fin ℓ → Bool) :
    rightBits (mergeBits a w) = w := by
  ext r
  have hnot : ¬(m + r.val < m) := by omega
  simp [rightBits, mergeBits, hnot]

private theorem mergeBits_left_right {m ℓ : ℕ} (u : Fin (m + ℓ) → Bool) :
    mergeBits (leftBits u) (rightBits u) = u := by
  ext r
  dsimp [mergeBits, leftBits, rightBits]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

private theorem mergeBits_injective {m ℓ : ℕ} {a₁ a₂ : Fin m → Bool} {w₁ w₂ : Fin ℓ → Bool}
    (h : mergeBits a₁ w₁ = mergeBits a₂ w₂) : a₁ = a₂ ∧ w₁ = w₂ := by
  refine ⟨?_, ?_⟩
  · simpa only [leftBits_mergeBits] using congrArg leftBits h
  · simpa only [rightBits_mergeBits] using congrArg rightBits h

private theorem snoc_mergeBits {m ℓ : ℕ} (a : Fin m → Bool) (w : Fin ℓ → Bool) (bit : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) (mergeBits a w) bit =
      mergeBits a (Fin.snoc (α := fun _ ↦ Bool) w bit) := by
  ext r
  dsimp [Fin.snoc, mergeBits]
  by_cases h1 : r.val < m + ℓ
  · by_cases h2 : r.val < m
    · simp only [h1, ↓reduceDIte, h2]
    · have h3 : r.val - m < ℓ := by omega
      simp only [h1, ↓reduceDIte, h2, h3]
  · have h2 : ¬(r.val < m) := by omega
    have h3 : ¬(r.val - m < ℓ) := by omega
    simp only [h1, ↓reduceDIte, h2, h3]

private def splitAncEquiv (n m ℓ : ℕ) :
    RegBasis n (m + ℓ) ≃ RegBasis n ℓ × (Fin m → Bool) where
  toFun p := ((p.1, rightBits p.2), leftBits p.2)
  invFun q := (q.1.1, mergeBits q.2 q.1.2)
  left_inv p := by
    dsimp only
    exact Prod.ext rfl (mergeBits_left_right p.2)
  right_inv q := by
    rcases q with ⟨⟨i, w⟩, a⟩
    exact Prod.ext (Prod.ext rfl (rightBits_mergeBits a w)) (leftBits_mergeBits a w)

/-- Trace out the leading `m` ancilla qubits from a matrix on `RegBasis n (m + ℓ)`. -/
private def ancTrace {n m ℓ : ℕ}
    (ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ) :
    Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p q ↦ ∑ a : Fin m → Bool, ρ (p.1, mergeBits a p.2) (q.1, mergeBits a q.2)

/-- Lift an operator `A` on the main register to act as `I` on the leading `m` ancilla qubits. -/
private def liftAnc {n m ℓ₁ ℓ₂ : ℕ}
    (A : Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ) :
    Matrix (RegBasis n (m + ℓ₁)) (RegBasis n (m + ℓ₂)) ℂ :=
  Matrix.of fun p q ↦
    if leftBits p.2 = leftBits q.2 then A (p.1, rightBits p.2) (q.1, rightBits q.2) else 0

private theorem liftAnc_conjTranspose {n m ℓ₁ ℓ₂ : ℕ}
    (A : Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ) :
    (liftAnc (m := m) A)ᴴ = liftAnc (m := m) Aᴴ := by
  ext p q
  simp only [conjTranspose_apply, liftAnc, Matrix.of_apply]
  by_cases h : leftBits p.2 = leftBits q.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

private theorem liftAnc_mul {n m ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (A : Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ)
    (B : Matrix (RegBasis n ℓ₂) (RegBasis n ℓ₃) ℂ) :
    liftAnc (m := m) A * liftAnc (m := m) B = liftAnc (m := m) (A * B) := by
  ext p r
  simp only [Matrix.mul_apply, liftAnc, Matrix.of_apply]
  rw [← Equiv.sum_comp (splitAncEquiv n m ℓ₂).symm, Fintype.sum_prod_type]
  by_cases h : leftBits p.2 = leftBits r.2
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (leftBits r.2)]
    · simp [splitAncEquiv, leftBits_mergeBits, rightBits_mergeBits]
    · intro a _ ha
      simp [splitAncEquiv, leftBits_mergeBits, Ne.symm ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [splitAncEquiv, Equiv.coe_fn_symm_mk, leftBits_mergeBits]
    by_cases ha : leftBits p.2 = a
    · subst ha; simp [h]
    · simp [ha]

private theorem liftAnc_one (n m ℓ : ℕ) :
    liftAnc (m := m) (1 : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) = 1 := by
  ext p q
  simp only [liftAnc, Matrix.of_apply, Matrix.one_apply]
  by_cases h : leftBits p.2 = leftBits q.2
  · simp only [h, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (p.1, rightBits p.2) ≠ (q.1, rightBits q.2) := by
        intro hc
        apply hpq
        obtain ⟨h1, hr⟩ := Prod.mk.inj hc
        have hm : mergeBits (leftBits p.2) (rightBits p.2) =
            mergeBits (leftBits q.2) (rightBits q.2) := by rw [h, hr]
        rw [mergeBits_left_right, mergeBits_left_right] at hm
        exact Prod.ext h1 hm
      simp [hpq, hne]
  · have hpq : p ≠ q := fun hc ↦ h (congrArg (fun x : RegBasis n (m + ℓ) ↦ leftBits x.2) hc)
    simp [h, hpq]

private theorem liftAnc_mem_unitaryGroup {n m ℓ : ℕ}
    {U : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ} (hU : U ∈ unitaryGroup (RegBasis n ℓ) ℂ) :
    liftAnc (m := m) U ∈ unitaryGroup (RegBasis n (m + ℓ)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose, liftAnc_conjTranspose, liftAnc_mul, ← star_eq_conjTranspose, hU,
    liftAnc_one]

private theorem liftAnc_sum {α : Type*} {n m ℓ₁ ℓ₂ : ℕ}
    (s : Finset α) (f : α → Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ) :
    liftAnc (m := m) (∑ a ∈ s, f a) = ∑ a ∈ s, liftAnc (m := m) (f a) := by
  ext p q
  simp only [liftAnc, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem ancTrace_sum {n m ℓ : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ) :
    ancTrace (∑ a ∈ s, f a) = ∑ a ∈ s, ancTrace (f a) := by
  ext p q
  simp only [ancTrace, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- `ancTrace` commutes with conjugation by lifted operators `A ⊗ I_anc`. -/
private theorem ancTrace_liftAnc_conj {n m ℓ₁ ℓ₂ : ℕ}
    (A : Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ)
    (ρ : Matrix (RegBasis n (m + ℓ₂)) (RegBasis n (m + ℓ₂)) ℂ) :
    ancTrace (liftAnc (m := m) A * ρ * (liftAnc (m := m) A)ᴴ) = A * ancTrace ρ * Aᴴ := by
  ext p q
  rw [liftAnc_conjTranspose]
  simp only [ancTrace, Matrix.of_apply, Matrix.mul_apply, liftAnc, conjTranspose_apply]
  have hterm : ∀ a : Fin m → Bool,
      ∑ s : RegBasis n (m + ℓ₂),
        (∑ r : RegBasis n (m + ℓ₂),
          (if leftBits (mergeBits a p.2) = leftBits r.2 then
              A (p.1, rightBits (mergeBits a p.2)) (r.1, rightBits r.2) else 0) * ρ r s) *
        (if leftBits s.2 = leftBits (mergeBits a q.2) then
            star (A (q.1, rightBits (mergeBits a q.2)) (s.1, rightBits s.2)) else 0) =
      ∑ s : RegBasis n ℓ₂, ∑ r : RegBasis n ℓ₂,
        A p r * ρ (r.1, mergeBits a r.2) (s.1, mergeBits a s.2) * star (A q s) := by
    intro a
    rw [← Equiv.sum_comp (splitAncEquiv n m ℓ₂).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [splitAncEquiv, Equiv.coe_fn_symm_mk, leftBits_mergeBits, rightBits_mergeBits,
        ↓reduceIte]
      rw [Finset.sum_mul, ← Equiv.sum_comp (splitAncEquiv n m ℓ₂).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [splitAncEquiv, leftBits_mergeBits, rightBits_mergeBits]
      · intro b _ hb
        simp [splitAncEquiv, leftBits_mergeBits, Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      simp [splitAncEquiv, leftBits_mergeBits, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- `Tr((E ⊗ I_anc) ρ) = Tr(E · ancTrace ρ)`. -/
private theorem trace_liftAnc_mul {n m ℓ : ℕ}
    (E : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ)
    (ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ) :
    (liftAnc (m := m) E * ρ).trace = (E * ancTrace ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftAnc, Matrix.of_apply, ancTrace]
  rw [← Equiv.sum_comp (splitAncEquiv n m ℓ).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner : ∀ a : Fin m → Bool,
      ∑ r : RegBasis n (m + ℓ),
        (if leftBits ((splitAncEquiv n m ℓ).symm (p, a)).2 = leftBits r.2 then
            E (((splitAncEquiv n m ℓ).symm (p, a)).1,
              rightBits ((splitAncEquiv n m ℓ).symm (p, a)).2) (r.1, rightBits r.2) else 0) *
          ρ r ((splitAncEquiv n m ℓ).symm (p, a)) =
      ∑ r : RegBasis n ℓ, E p r * ρ (r.1, mergeBits a r.2) (p.1, mergeBits a p.2) := by
    intro a
    rw [← Equiv.sum_comp (splitAncEquiv n m ℓ).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [splitAncEquiv, leftBits_mergeBits, rightBits_mergeBits]
    · intro b _ hb
      simp [splitAncEquiv, leftBits_mergeBits, Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]

/-- `liftedPseudoClassicalKraus` on `m + ℓ` qubits equals `liftAnc m` of the `ℓ`-qubit Kraus op. -/
private theorem liftedPseudoClassicalKraus_eq_liftAnc {n m ℓ : ℕ} (x : Fin n → Bool) (b : Bool) :
    liftedPseudoClassicalKraus (ℓ := m + ℓ) x b =
      liftAnc (m := m) (liftedPseudoClassicalKraus (ℓ := ℓ) x b) := by
  ext p q
  simp only [liftedPseudoClassicalKraus_apply, liftAnc, Matrix.of_apply]
  by_cases hleft : leftBits (m := m) (ℓ := ℓ + 1) p.2 = leftBits (m := m) (ℓ := ℓ) q.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hleft)]
    have hsnoc_iff :
        p.2 = Fin.snoc (α := fun _ ↦ Bool) q.2 b ↔
          rightBits (m := m) (ℓ := ℓ + 1) p.2 =
            Fin.snoc (α := fun _ ↦ Bool) (rightBits (m := m) (ℓ := ℓ) q.2) b := by
      have hq : q.2 = mergeBits (leftBits (m := m) (ℓ := ℓ) q.2)
          (rightBits (m := m) (ℓ := ℓ) q.2) :=
        (mergeBits_left_right (m := m) (ℓ := ℓ) q.2).symm
      have hp : p.2 = mergeBits (leftBits (m := m) (ℓ := ℓ + 1) p.2)
          (rightBits (m := m) (ℓ := ℓ + 1) p.2) :=
        (mergeBits_left_right (m := m) (ℓ := ℓ + 1) p.2).symm
      conv_lhs => rw [hp, hq, snoc_mergeBits, hleft]
      constructor
      · intro h; exact (mergeBits_injective h).2
      · intro h; rw [h]
    simp only [hsnoc_iff]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hleft)]
    have hne : p.2 ≠ Fin.snoc (α := fun _ ↦ Bool) q.2 b := by
      intro h
      apply hleft
      have hq : q.2 = mergeBits (leftBits q.2) (rightBits q.2) := (mergeBits_left_right q.2).symm
      have hl := congrArg (leftBits (m := m) (ℓ := ℓ + 1)) h
      rw [hq, snoc_mergeBits, leftBits_mergeBits] at hl
      exact hl
    simp [hne]

/-- `liftedQuantumOracleMatrix` on qubit `m + q` equals `liftAnc m` of the `ℓ`-qubit oracle. -/
private theorem liftedQuantumOracleMatrix_eq_liftAnc {n m ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ) :
    liftedQuantumOracleMatrix (ℓ := m + ℓ) x ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩ =
      liftAnc (m := m) (liftedQuantumOracleMatrix (ℓ := ℓ) x q) := by
  ext p r
  simp only [liftedQuantumOracleMatrix_apply, liftAnc, Matrix.of_apply]
  have hupd_merge :
      Function.update r.2 ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩
        (xor (r.2 ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩) (x r.1)) =
      mergeBits (leftBits r.2)
        (Function.update (rightBits r.2) q (xor (rightBits r.2 q) (x r.1))) := by
    ext idx
    dsimp [mergeBits, leftBits, rightBits]
    by_cases hlt : idx.val < m
    · have hne : idx ≠ ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩ := by
        intro hc; have hv := congrArg Fin.val hc; dsimp at hv; omega
      simp [hlt, Function.update_of_ne hne]
    · simp only [hlt, ↓reduceDIte]
      by_cases hq : idx.val = m + q.val
      · have hidx : idx = ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩ := Fin.ext hq
        have hq' : (⟨idx.val - m, by omega⟩ : Fin ℓ) = q := Fin.ext (by dsimp; omega)
        rw [hq', Function.update_self]
        conv_lhs => rw [hidx, Function.update_self]
      · have hidx : idx ≠ ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩ := by
          intro hc; exact hq (congrArg Fin.val hc)
        have hq' : (⟨idx.val - m, by omega⟩ : Fin ℓ) ≠ q := by
          intro hc; have hv := congrArg Fin.val hc; dsimp at hv; omega
        rw [Function.update_of_ne hidx, Function.update_of_ne hq']
        dsimp only [rightBits]
        have hfin : (⟨m + (idx.val - m), by omega⟩ : Fin (m + ℓ)) = idx :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
  rw [hupd_merge]
  by_cases hleft : leftBits p.2 = leftBits r.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hleft)]
    have hp : p.2 = mergeBits (leftBits p.2) (rightBits p.2) := (mergeBits_left_right p.2).symm
    have hiff :
        p.2 = mergeBits (leftBits r.2)
          (Function.update (rightBits r.2) q (xor (rightBits r.2 q) (x r.1))) ↔
        rightBits p.2 = Function.update (rightBits r.2) q (xor (rightBits r.2 q) (x r.1)) := by
      conv_lhs => rw [hp, hleft]
      constructor
      · intro h; exact (mergeBits_injective h).2
      · intro h; rw [h]
    simp only [hiff]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hleft)]
    have hne : p.2 ≠ mergeBits (leftBits r.2)
        (Function.update (rightBits r.2) q (xor (rightBits r.2 q) (x r.1))) := by
      intro h; apply hleft
      simpa only [leftBits_mergeBits] using congrArg leftBits h
    simp [hne]

/-! ### Coherent index-copying unitary and dephasing lemma -/

/-- Bitwise XOR of the binary encoding of index `i : Fin n` into ancilla block `j`
(bits `j * b, ..., j * b + b - 1`, where `b = Nat.clog 2 n`). -/
private def copyBlockMap {n b m ℓ : ℕ} (j : ℕ) (p : RegBasis n (m + ℓ)) :
    RegBasis n (m + ℓ) :=
  (p.1, fun idx ↦
    if j * b ≤ idx.val ∧ idx.val < (j + 1) * b ∧ idx.val < m then
      xor (p.2 idx) (Nat.testBit p.1.val (idx.val - j * b))
    else p.2 idx)

private theorem copyBlockMap_invol {n b m ℓ : ℕ} (j : ℕ) (p : RegBasis n (m + ℓ)) :
    copyBlockMap (b := b) j (copyBlockMap (b := b) j p) = p := by
  refine Prod.ext rfl ?_
  ext idx
  dsimp [copyBlockMap]
  split_ifs with h
  · cases p.2 idx <;> cases Nat.testBit p.1.val (idx.val - j * b) <;> rfl
  · rfl

/-- Permutation matrix realizing `copyBlockMap j`. -/
private def copyBlockUnitary {n b m ℓ : ℕ} (j : ℕ) :
    Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ :=
  Matrix.of fun p q ↦ if p = copyBlockMap (b := b) j q then 1 else 0

private theorem copyBlockUnitary_isHermitian {n b m ℓ : ℕ} (j : ℕ) :
    (copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, copyBlockUnitary, Matrix.of_apply]
  have hiff : q = copyBlockMap (b := b) j p ↔ p = copyBlockMap (b := b) j q := by
    constructor <;> intro h <;> rw [h, copyBlockMap_invol]
  by_cases h : p = copyBlockMap (b := b) j q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h), star_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

private theorem copyBlockUnitary_mul_self {n b m ℓ : ℕ} (j : ℕ) :
    copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j *
      copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j = 1 := by
  ext p q
  simp only [Matrix.mul_apply, copyBlockUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (copyBlockMap (b := b) j p)]
  · simp only [copyBlockMap_invol, ↓reduceIte, one_mul]
    have hiff : copyBlockMap (b := b) j p = copyBlockMap (b := b) j q ↔ p = q := by
      constructor
      · intro h
        have := congrArg (copyBlockMap (b := b) j) h
        simpa only [copyBlockMap_invol] using this
      · intro h; rw [h]
    by_cases hpq : p = q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hpq)),
        ite_eq_left_of_eq_true _ _ (eq_true hpq)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hpq)),
        ite_eq_right_of_eq_false _ _ (eq_false hpq)]
  · intro s _ hs
    have hne : p ≠ copyBlockMap (b := b) j s := by
      intro h; apply hs; rw [h, copyBlockMap_invol]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem copyBlockUnitary_mem_unitaryGroup {n b m ℓ : ℕ} (j : ℕ) :
    copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j ∈
      unitaryGroup (RegBasis n (m + ℓ)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, (copyBlockUnitary_isHermitian j).eq] using
    copyBlockUnitary_mul_self j

private theorem copyBlockUnitary_conj_apply {n b m ℓ : ℕ} (j : ℕ)
    (ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ)
    (p q : RegBasis n (m + ℓ)) :
    (copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j * ρ *
      (copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j)ᴴ) p q =
      ρ (copyBlockMap (b := b) j p) (copyBlockMap (b := b) j q) := by
  rw [(copyBlockUnitary_isHermitian j).eq]
  simp only [Matrix.mul_apply, copyBlockUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (copyBlockMap (b := b) j q)]
  · rw [Finset.sum_eq_single (copyBlockMap (b := b) j p)]
    · simp [copyBlockMap_invol]
    · intro r _ hr
      have hne : p ≠ copyBlockMap (b := b) j r := by
        intro h; apply hr; rw [h, copyBlockMap_invol]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro s _ hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Support condition: all ancilla bits at indices `≥ k * b` vanish whenever `ρ p q ≠ 0`. -/
private def ZeroFrom {n m ℓ : ℕ} (k b : ℕ)
    (ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ) : Prop :=
  ∀ p q, ρ p q ≠ 0 →
    (∀ idx : Fin m, k * b ≤ idx.val → leftBits p.2 idx = false) ∧
    (∀ idx : Fin m, k * b ≤ idx.val → leftBits q.2 idx = false)

private theorem zeroFrom_liftAnc_conj {n m ℓ₁ ℓ₂ : ℕ} {k b : ℕ}
    (A : Matrix (RegBasis n ℓ₁) (RegBasis n ℓ₂) ℂ)
    {ρ : Matrix (RegBasis n (m + ℓ₂)) (RegBasis n (m + ℓ₂)) ℂ}
    (hρ : ZeroFrom k b ρ) :
    ZeroFrom k b (liftAnc (m := m) A * ρ * (liftAnc (m := m) A)ᴴ) := by
  intro p q hne
  rw [liftAnc_conjTranspose] at hne
  simp only [Matrix.mul_apply, liftAnc, Matrix.of_apply, conjTranspose_apply] at hne
  have hex : ∃ s r,
      ((if leftBits p.2 = leftBits r.2 then A (p.1, rightBits p.2) (r.1, rightBits r.2) else 0) *
        ρ r s) *
      (if leftBits s.2 = leftBits q.2 then star (A (q.1, rightBits q.2) (s.1, rightBits s.2))
        else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun r _ ↦ hall s r
  obtain ⟨s, r, hsr⟩ := hex
  have hpr : leftBits p.2 = leftBits r.2 := by
    by_contra hc; simp [hc] at hsr
  have hsq : leftBits s.2 = leftBits q.2 := by
    by_contra hc; simp [hc] at hsr
  have hρrs : ρ r s ≠ 0 := by
    intro h0; simp [h0] at hsr
  obtain ⟨hr, hs⟩ := hρ r s hρrs
  exact ⟨fun idx hidx ↦ hpr ▸ hr idx hidx, fun idx hidx ↦ hsq ▸ hs idx hidx⟩

private theorem zeroFrom_sum {n m ℓ : ℕ} {k b : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ)
    (hf : ∀ a ∈ s, ZeroFrom k b (f a)) :
    ZeroFrom k b (∑ a ∈ s, f a) := by
  intro p q hne
  simp only [Matrix.sum_apply] at hne
  have hex : ∃ a ∈ s, f a p q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  obtain ⟨a, ha, hfa⟩ := hex
  exact hf a ha p q hfa

private theorem zeroFrom_copyBlock {n b m ℓ : ℕ} {j : ℕ}
    {ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ}
    (hρ : ZeroFrom j b ρ) :
    ZeroFrom (j + 1) b
      (copyBlockUnitary (b := b) j * ρ * (copyBlockUnitary (b := b) j)ᴴ) := by
  intro p q hne
  rw [copyBlockUnitary_conj_apply] at hne
  obtain ⟨hp, hq⟩ := hρ _ _ hne
  have hle : j * b ≤ (j + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ j)
  constructor
  · intro idx hidx
    have h1 := hp idx (hle.trans hidx)
    have hnot : ¬(j * b ≤ idx.val ∧ idx.val < (j + 1) * b ∧ idx.val < m) := by omega
    simp only [leftBits, copyBlockMap] at h1 ⊢
    rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at h1
  · intro idx hidx
    have h1 := hq idx (hle.trans hidx)
    have hnot : ¬(j * b ≤ idx.val ∧ idx.val < (j + 1) * b ∧ idx.val < m) := by omega
    simp only [leftBits, copyBlockMap] at h1 ⊢
    rwa [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at h1

/-- Lifted standard-basis dephasing on the index register of `RegBasis n ℓ`. -/
private def liftedDephaseIndex {n ℓ : ℕ}
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then ρ p q else 0

/-- Tracing out ancillas after copying the index into a fresh zero block `j` implements
`liftedDephaseIndex`. -/
private theorem ancTrace_copyBlock_eq_dephase {n m ℓ j : ℕ}
    (hj : (j + 1) * Nat.clog 2 n ≤ m)
    {ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ}
    (hρ : ZeroFrom j (Nat.clog 2 n) ρ) :
    ancTrace (copyBlockUnitary (b := Nat.clog 2 n) j * ρ *
      (copyBlockUnitary (b := Nat.clog 2 n) j)ᴴ) =
      liftedDephaseIndex (ancTrace ρ) := by
  set b := Nat.clog 2 n
  ext p q
  simp only [ancTrace, liftedDephaseIndex, Matrix.of_apply]
  have hconj : ∀ a : Fin m → Bool,
      (copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j * ρ *
        (copyBlockUnitary (n := n) (b := b) (m := m) (ℓ := ℓ) j)ᴴ)
        (p.1, mergeBits a p.2) (q.1, mergeBits a q.2) =
      ρ (copyBlockMap (b := b) j (p.1, mergeBits a p.2))
        (copyBlockMap (b := b) j (q.1, mergeBits a q.2)) :=
    fun a ↦ copyBlockUnitary_conj_apply j ρ _ _
  simp_rw [hconj]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpq)]
    let f : (Fin m → Bool) → (Fin m → Bool) := fun a idx ↦
      if j * b ≤ idx.val ∧ idx.val < (j + 1) * b then
        xor (a idx) (Nat.testBit q.1.val (idx.val - j * b))
      else a idx
    have hfinvol : ∀ a, f (f a) = a := by
      intro a; ext idx; dsimp [f]
      split_ifs with h
      · cases a idx <;> cases Nat.testBit q.1.val (idx.val - j * b) <;> rfl
      · rfl
    let ef : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := f, invFun := f, left_inv := hfinvol, right_inv := hfinvol }
    rw [← Equiv.sum_comp ef]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmerge : ∀ (w : Fin ℓ → Bool),
        copyBlockMap (b := b) j (q.1, mergeBits (ef a) w) = (q.1, mergeBits a w) := by
      intro w
      refine Prod.ext rfl ?_
      ext idx
      dsimp [copyBlockMap, mergeBits, ef, f]
      by_cases hm : idx.val < m
      · simp only [hm, ↓reduceDIte, and_true]
        split_ifs with h
        · cases a ⟨idx.val, hm⟩ <;> cases Nat.testBit q.1.val (idx.val - j * b) <;> rfl
        · rfl
      · simp [hm]
    rw [hpq, hmerge p.2, hmerge q.2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpq)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_contra hne
    obtain ⟨hp0, hq0⟩ := hρ _ _ hne
    apply hpq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < b
    · have hbm : j * b + b ≤ m := by
        have hmul : (j + 1) * b = j * b + b := by rw [Nat.add_mul, one_mul]
        omega
      let idx : Fin m := ⟨j * b + r, by omega⟩
      have hge : j * b ≤ idx.val := Nat.le_add_right _ _
      have hlt : idx.val < (j + 1) * b := by
        dsimp [idx]; rw [Nat.add_mul, one_mul]; omega
      have h1 := hp0 idx hge
      have h2 := hq0 idx hge
      have hsub : idx.val - j * b = r := by dsimp [idx]; omega
      have hcond : j * b ≤ idx.val ∧ idx.val < (j + 1) * b ∧ idx.val < m := ⟨hge, hlt, idx.isLt⟩
      simp only [leftBits, copyBlockMap, mergeBits, idx.isLt, ↓reduceDIte, hcond, hsub] at h1 h2
      have hbit : ∀ x y : Bool, xor x y = false → y = x := by
        intro x y; cases x <;> cases y <;> decide
      exact (hbit _ _ h1).trans (hbit _ _ h2).symm
    · have hpow : n ≤ 2 ^ b := Nat.le_pow_clog (by norm_num : 1 < 2) n
      have hp_lt : p.1.val < 2 ^ r :=
        lt_of_lt_of_le (lt_of_lt_of_le p.1.isLt hpow)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hr))
      have hq_lt : q.1.val < 2 ^ r :=
        lt_of_lt_of_le (lt_of_lt_of_le q.1.isLt hpow)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hr))
      rw [Nat.testBit_lt_two_pow hp_lt, Nat.testBit_lt_two_pow hq_lt]

/-- `liftedPseudoClassicalOracle x (liftedDephaseIndex ρ) = liftedClassicalOracle x ρ`. -/
private theorem liftedPseudoClassicalOracle_dephase {n ℓ : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    liftedPseudoClassicalOracle x (liftedDephaseIndex ρ) = liftedClassicalOracle x ρ := by
  ext p q
  rw [liftedPseudoClassicalOracle_eq, liftedClassicalOracle_eq]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    liftedPseudoClassicalKraus_apply, liftedClassicalKraus_apply, liftedDephaseIndex,
    Matrix.of_apply]
  have hLHS :
      ∑ b : Bool, ∑ s : RegBasis n ℓ,
        (∑ r : RegBasis n ℓ,
          (if p.1 = r.1 ∧ x r.1 = b ∧ p.2 = Fin.snoc r.2 b then (1 : ℂ) else 0) *
            if r.1 = s.1 then ρ r s else 0) *
        star (if q.1 = s.1 ∧ x s.1 = b ∧ q.2 = Fin.snoc s.2 b then (1 : ℂ) else 0) =
      if p.1 = q.1 ∧ p.2 (Fin.last ℓ) = x p.1 ∧ q.2 (Fin.last ℓ) = x p.1 then
        ρ (p.1, Fin.init p.2) (q.1, Fin.init q.2) else 0 := by
    rw [Finset.sum_eq_single (x p.1)]
    · rw [Finset.sum_eq_single (q.1, Fin.init q.2)]
      · rw [Finset.sum_eq_single (p.1, Fin.init p.2)]
        · by_cases hpq : p.1 = q.1
          · rw [← hpq]
            have hp_iff :
                p.2 = Fin.snoc (α := fun _ ↦ Bool) (Fin.init p.2) (x p.1) ↔
                  p.2 (Fin.last ℓ) = x p.1 := by
              constructor
              · intro h
                have hl := congrArg (fun f ↦ f (Fin.last ℓ)) h
                rwa [Fin.snoc_last (α := fun _ ↦ Bool)] at hl
              · intro h; rw [← h, Fin.snoc_init_self]
            have hq_iff :
                q.2 = Fin.snoc (α := fun _ ↦ Bool) (Fin.init q.2) (x p.1) ↔
                  q.2 (Fin.last ℓ) = x p.1 := by
              constructor
              · intro h
                have hl := congrArg (fun f ↦ f (Fin.last ℓ)) h
                rwa [Fin.snoc_last (α := fun _ ↦ Bool)] at hl
              · intro h; rw [← h, Fin.snoc_init_self]
            simp only [true_and, hp_iff, hq_iff, ↓reduceIte]
            by_cases h1 : p.2 (Fin.last ℓ) = x p.1 <;>
              by_cases h2 : q.2 (Fin.last ℓ) = x p.1 <;> simp [h1, h2]
          · simp [hpq]
        · intro r _ hr
          by_cases h : p.1 = r.1 ∧ x r.1 = x p.1 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x p.1)
          · exfalso; apply hr
            apply Prod.ext h.1.symm
            have hi := congrArg Fin.init h.2.2
            rw [Fin.init_snoc (α := fun _ ↦ Bool)] at hi
            exact hi.symm
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs
        by_cases h : q.1 = s.1 ∧ x s.1 = x p.1 ∧ q.2 = Fin.snoc (α := fun _ ↦ Bool) s.2 (x p.1)
        · exfalso; apply hs
          apply Prod.ext h.1.symm
          have hi := congrArg Fin.init h.2.2
          rw [Fin.init_snoc (α := fun _ ↦ Bool)] at hi
          exact hi.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), star_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : ∑ r : RegBasis n ℓ,
          (if p.1 = r.1 ∧ x r.1 = b ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 b then
            (1 : ℂ) else 0) *
            (if r.1 = s.1 then ρ r s else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hnot : ¬(p.1 = r.1 ∧ x r.1 = b ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 b) := by
          rintro ⟨h1, h2, _⟩; exact hb (h2.symm.trans (congrArg x h1.symm))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hRHS :
      ∑ i : Fin n, ∑ s : RegBasis n ℓ,
        (∑ r : RegBasis n ℓ,
          (if p.1 = i ∧ r.1 = i ∧ p.2 = Fin.snoc r.2 (x i) then (1 : ℂ) else 0) * ρ r s) *
        star (if q.1 = i ∧ s.1 = i ∧ q.2 = Fin.snoc s.2 (x i) then (1 : ℂ) else 0) =
      if p.1 = q.1 ∧ p.2 (Fin.last ℓ) = x p.1 ∧ q.2 (Fin.last ℓ) = x p.1 then
        ρ (p.1, Fin.init p.2) (q.1, Fin.init q.2) else 0 := by
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single (p.1, Fin.init q.2)]
      · rw [Finset.sum_eq_single (p.1, Fin.init p.2)]
        · by_cases hpq : p.1 = q.1
          · rw [← hpq]
            have hp_iff :
                p.2 = Fin.snoc (α := fun _ ↦ Bool) (Fin.init p.2) (x p.1) ↔
                  p.2 (Fin.last ℓ) = x p.1 := by
              constructor
              · intro h
                have hl := congrArg (fun f ↦ f (Fin.last ℓ)) h
                rwa [Fin.snoc_last (α := fun _ ↦ Bool)] at hl
              · intro h; rw [← h, Fin.snoc_init_self]
            have hq_iff :
                q.2 = Fin.snoc (α := fun _ ↦ Bool) (Fin.init q.2) (x p.1) ↔
                  q.2 (Fin.last ℓ) = x p.1 := by
              constructor
              · intro h
                have hl := congrArg (fun f ↦ f (Fin.last ℓ)) h
                rwa [Fin.snoc_last (α := fun _ ↦ Bool)] at hl
              · intro h; rw [← h, Fin.snoc_init_self]
            simp only [true_and, hp_iff, hq_iff]
            by_cases h1 : p.2 (Fin.last ℓ) = x p.1 <;>
              by_cases h2 : q.2 (Fin.last ℓ) = x p.1 <;> simp [h1, h2]
          · simp [hpq, Ne.symm hpq]
        · intro r _ hr
          by_cases h : p.1 = p.1 ∧ r.1 = p.1 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x p.1)
          · exfalso; apply hr
            apply Prod.ext h.2.1
            have hi := congrArg Fin.init h.2.2
            rw [Fin.init_snoc (α := fun _ ↦ Bool)] at hi
            exact hi.symm
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs
        by_cases h : q.1 = p.1 ∧ s.1 = p.1 ∧ q.2 = Fin.snoc (α := fun _ ↦ Bool) s.2 (x p.1)
        · exfalso; apply hs
          apply Prod.ext h.2.1
          have hi := congrArg Fin.init h.2.2
          rw [Fin.init_snoc (α := fun _ ↦ Bool)] at hi
          exact hi.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), star_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : ∑ r : RegBasis n ℓ,
          (if p.1 = i ∧ r.1 = i ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x i) then
            (1 : ℂ) else 0) *
            ρ r s = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [Ne.symm hi]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hLHS.trans hRHS.symm

/-! ### Construction of the simulating pseudo-classical algorithm -/

private theorem castMatrix_mem_unitaryGroup {n a b : ℕ} (h : a = b)
    {U : Matrix (RegBasis n a) (RegBasis n a) ℂ} (hU : U ∈ unitaryGroup (RegBasis n a) ℂ) :
    HybridAlgorithm.castMatrix h U ∈ unitaryGroup (RegBasis n b) ℂ := by
  subst h; rwa [HybridAlgorithm.castMatrix_rfl]

/-- Reindex a POVM along an equality of qubit counts. -/
private def reindexPOVM {𝒜 : Type*} [Fintype 𝒜] {n a b : ℕ} (h : a = b)
    (M : POVM 𝒜 (RegBasis n a)) : POVM 𝒜 (RegBasis n b) :=
  h ▸ M

private theorem isProjective_reindexPOVM {𝒜 : Type*} [Fintype 𝒜] {n a b : ℕ} (h : a = b)
    (M : POVM 𝒜 (RegBasis n a)) (hM : M.toMeasurement.IsProjective) :
    (reindexPOVM h M).toMeasurement.IsProjective := by
  subst h; exact hM

/-- Lift a projective POVM on `RegBasis n ℓ` to `RegBasis n (m + ℓ)` by tensoring with `I_anc`. -/
private def liftProjPOVM {𝒜 : Type*} [Fintype 𝒜] {n m ℓ : ℕ}
    (M : POVM 𝒜 (RegBasis n ℓ)) (hM : M.toMeasurement.IsProjective) :
    POVM 𝒜 (RegBasis n (m + ℓ)) where
  effect a := liftAnc (m := m) (M.effect a)
  posSemidef a := by
    have hH : (M.effect a).IsHermitian := (M.posSemidef a).isHermitian
    have hid : M.effect a * M.effect a = M.effect a := hM a
    have hfac : liftAnc (m := m) (M.effect a) =
        (liftAnc (m := m) (M.effect a))ᴴ * liftAnc (m := m) (M.effect a) := by
      rw [liftAnc_conjTranspose, hH.eq, liftAnc_mul, hid]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  sum_effect := by
    rw [← liftAnc_sum (m := m) Finset.univ M.effect, M.sum_effect, liftAnc_one]

private theorem isProjective_liftProjPOVM {𝒜 : Type*} [Fintype 𝒜] {n m ℓ : ℕ}
    (M : POVM 𝒜 (RegBasis n ℓ)) (hM : M.toMeasurement.IsProjective) :
    (liftProjPOVM (m := m) M hM).toMeasurement.IsProjective := by
  intro a
  have hMa : M.effect a * M.effect a = M.effect a := hM a
  change liftAnc (m := m) (M.effect a) * liftAnc (m := m) (M.effect a) =
    liftAnc (m := m) (M.effect a)
  rw [liftAnc_mul, hMa]

/-- Embed a state vector `ψ` on `RegBasis n ℓ` with `m` ancilla qubits initialized to `|0^m⟩`. -/
private noncomputable def embedZeroAnc {n m ℓ : ℕ} (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    EuclideanSpace ℂ (RegBasis n (m + ℓ)) :=
  WithLp.toLp 2 fun p ↦ if leftBits p.2 = fun _ ↦ false then ψ.ofLp (p.1, rightBits p.2) else 0

private theorem norm_embedZeroAnc {n m ℓ : ℕ} (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ‖embedZeroAnc (m := m) ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedZeroAnc (m := m) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp (splitAncEquiv n m ℓ).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ : Fin m ↦ false)]
    · simp [embedZeroAnc, splitAncEquiv, leftBits_mergeBits, rightBits_mergeBits]
    · intro a _ ha
      simp [embedZeroAnc, splitAncEquiv, leftBits_mergeBits, ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  nlinarith [norm_nonneg (embedZeroAnc (m := m) ψ), norm_nonneg ψ]

private theorem ancTrace_pureState_embedZeroAnc {n m ℓ : ℕ}
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ancTrace (pureState (embedZeroAnc (m := m) ψ)) = pureState ψ := by
  ext p q
  simp only [ancTrace, Matrix.of_apply, pureState_apply]
  rw [Finset.sum_eq_single (fun _ : Fin m ↦ false)]
  · simp [embedZeroAnc, leftBits_mergeBits, rightBits_mergeBits]
  · intro a _ ha
    simp [embedZeroAnc, leftBits_mergeBits, ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem zeroFrom_pureState_embedZeroAnc {n m ℓ : ℕ} (b : ℕ)
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ZeroFrom 0 b (pureState (embedZeroAnc (m := m) ψ)) := by
  intro p q hne
  simp only [pureState_apply, embedZeroAnc] at hne
  have hp : leftBits p.2 = fun _ ↦ false := by
    by_contra hc; simp [hc] at hne
  have hq : leftBits q.2 = fun _ ↦ false := by
    by_contra hc; simp [hc] at hne
  exact ⟨fun idx _ ↦ congrFun hp idx, fun idx _ ↦ congrFun hq idx⟩

private theorem classicalCountBefore_lt_numClassical {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t < alg.numQueries)
    (hc : alg.isClassical ⟨t, ht⟩ = true) :
    classicalCountBefore alg.isClassical t + 1 ≤ alg.numClassical := by
  rw [← alg.classicalCountBefore_numQueries]
  have hsucc : classicalCountBefore alg.isClassical (t + 1) =
      classicalCountBefore alg.isClassical t + 1 := by
    rw [classicalCountBefore_succ alg.isClassical t ht, hc]; simp
  rw [← hsucc]
  exact classicalCountBefore_mono alg.isClassical ht

private theorem zeroFrom_congr {n m ℓ k₁ k₂ bit : ℕ} (hk : k₁ = k₂)
    {ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ} (hρ : ZeroFrom k₁ bit ρ) :
    ZeroFrom k₂ bit ρ := hk ▸ hρ

private theorem zeroFrom_castMatrix {n m a b k bit : ℕ} (h : a = b)
    {ρ : Matrix (RegBasis n (m + a)) (RegBasis n (m + a)) ℂ} (hρ : ZeroFrom k bit ρ) :
    ZeroFrom k bit (HybridAlgorithm.castMatrix (by rw [h]) ρ) := by
  subst h; rwa [HybridAlgorithm.castMatrix_rfl]

private theorem ancTrace_castMatrix {n m a b : ℕ} (h : a = b)
    (ρ : Matrix (RegBasis n (m + a)) (RegBasis n (m + a)) ℂ) :
    ancTrace (HybridAlgorithm.castMatrix (by rw [h]) ρ) =
      HybridAlgorithm.castMatrix h (ancTrace ρ) := by
  subst h; simp only [HybridAlgorithm.castMatrix_rfl]

private theorem trace_reindexPOVM_mul {𝒜 : Type*} [Fintype 𝒜] {n a b : ℕ} (h : a = b)
    (M : POVM 𝒜 (RegBasis n a)) (σ : Matrix (RegBasis n a) (RegBasis n a) ℂ) (x : 𝒜) :
    ((reindexPOVM h M).effect x * HybridAlgorithm.castMatrix h σ).trace =
      (M.effect x * σ).trace := by
  subst h; simp only [HybridAlgorithm.castMatrix_rfl, reindexPOVM]

/-- Pre-query unitary applied right before step `t` in the simulation: copies the index register
into ancilla block `c(t)` if step `t` is classical, otherwise identity. -/
private def preCopyUnitary {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) (t : ℕ) :
    Matrix (RegBasis n (alg.numClassical * Nat.clog 2 n + alg.numQubits t))
      (RegBasis n (alg.numClassical * Nat.clog 2 n + alg.numQubits t)) ℂ :=
  if ht : t < alg.numQueries then
    if alg.isClassical ⟨t, ht⟩ = true then
      copyBlockUnitary (b := Nat.clog 2 n) (classicalCountBefore alg.isClassical t)
    else 1
  else 1

private theorem preCopyUnitary_mem_unitaryGroup {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) (t : ℕ) :
    preCopyUnitary alg t ∈ unitaryGroup _ ℂ := by
  unfold preCopyUnitary
  split_ifs
  · exact copyBlockUnitary_mem_unitaryGroup _
  · exact one_mem _
  · exact one_mem _

private theorem castMatrix_pureState_init {n a b : ℕ} (h : a = b)
    (U : Matrix (RegBasis n b) (RegBasis n b) ℂ) (ψ : EuclideanSpace ℂ (RegBasis n a)) :
    HybridAlgorithm.castMatrix h
        (pureState ((HybridAlgorithm.castMatrix h.symm U).toEuclideanLin ψ)) =
      U * HybridAlgorithm.castMatrix h (pureState ψ) * Uᴴ := by
  subst h
  simpa only [HybridAlgorithm.castMatrix_rfl, densityConj_apply] using
    (densityConj_pureState U ψ).symm

private theorem castMatrix_step_quantum {n m a b a' b' : ℕ}
    (ha : a' = m + a) (hb : b' = m + b) (hab : b = a) (hab' : b' = a')
    (U : Matrix (RegBasis n (m + b)) (RegBasis n (m + b)) ℂ)
    (x : Fin n → Bool) (q : Fin a)
    (σ : Matrix (RegBasis n (m + a)) (RegBasis n (m + a)) ℂ) :
    HybridAlgorithm.castMatrix hb
        (HybridAlgorithm.castMatrix hb.symm U *
          HybridAlgorithm.castMatrix hab'.symm
            (liftedQuantumOracle x
              ⟨m + q.val, by have := q.isLt; omega⟩
              (HybridAlgorithm.castMatrix ha.symm σ)) *
          (HybridAlgorithm.castMatrix hb.symm U)ᴴ) =
      U * HybridAlgorithm.castMatrix (by rw [hab])
          (liftedQuantumOracle x ⟨m + q.val, Nat.add_lt_add_left q.isLt m⟩ σ) * Uᴴ := by
  subst hab; subst ha; subst hb
  simp only [HybridAlgorithm.castMatrix_rfl]

private theorem castMatrix_step_classical {n m a b a' b' : ℕ}
    (ha : a' = m + a) (hb : b' = m + b) (hab : b = a + 1) (hab' : b' = a' + 1)
    (U : Matrix (RegBasis n (m + b)) (RegBasis n (m + b)) ℂ)
    (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n (m + a)) (RegBasis n (m + a)) ℂ) :
    HybridAlgorithm.castMatrix hb
        (HybridAlgorithm.castMatrix hb.symm U *
          HybridAlgorithm.castMatrix hab'.symm
            (liftedPseudoClassicalOracle x (HybridAlgorithm.castMatrix ha.symm ρ)) *
          (HybridAlgorithm.castMatrix hb.symm U)ᴴ) =
      U * HybridAlgorithm.castMatrix (by omega)
          (liftedPseudoClassicalOracle x ρ) * Uᴴ := by
  subst hab; subst ha; subst hb
  simp only [HybridAlgorithm.castMatrix_rfl]

private theorem zeroFrom_liftedPseudoClassicalOracle {n m ℓ k b : ℕ} (x : Fin n → Bool)
    {ρ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ} (hρ : ZeroFrom k b ρ) :
    ZeroFrom (m := m) (ℓ := ℓ + 1) k b (liftedPseudoClassicalOracle (ℓ := m + ℓ) x ρ) := by
  rw [liftedPseudoClassicalOracle_eq]
  refine zeroFrom_sum Finset.univ _ fun bit _ ↦ ?_
  rw [liftedPseudoClassicalKraus_eq_liftAnc (m := m) (ℓ := ℓ)]
  exact zeroFrom_liftAnc_conj (liftedPseudoClassicalKraus (ℓ := ℓ) x bit) hρ

private theorem ancTrace_liftedPseudoClassicalOracle_copyBlock {n m ℓ j : ℕ}
    (hj : (j + 1) * Nat.clog 2 n ≤ m) (x : Fin n → Bool)
    {σ : Matrix (RegBasis n (m + ℓ)) (RegBasis n (m + ℓ)) ℂ}
    (hzf : ZeroFrom j (Nat.clog 2 n) σ) :
    ancTrace (m := m) (ℓ := ℓ + 1)
        (liftedPseudoClassicalOracle (ℓ := m + ℓ) x
          (copyBlockUnitary (b := Nat.clog 2 n) j * σ *
            (copyBlockUnitary (b := Nat.clog 2 n) j)ᴴ)) =
      liftedClassicalOracle x (ancTrace (m := m) (ℓ := ℓ) σ) := by
  set ρc := copyBlockUnitary (b := Nat.clog 2 n) j * σ *
    (copyBlockUnitary (b := Nat.clog 2 n) j)ᴴ
  rw [liftedPseudoClassicalOracle_eq, ancTrace_sum]
  have hterms :
      ∑ bit : Bool, ancTrace (m := m) (ℓ := ℓ + 1)
          (liftedPseudoClassicalKraus (ℓ := m + ℓ) x bit * ρc *
            (liftedPseudoClassicalKraus (ℓ := m + ℓ) x bit)ᴴ) =
        liftedPseudoClassicalOracle x (ancTrace (m := m) (ℓ := ℓ) ρc) := by
    rw [liftedPseudoClassicalOracle_eq]
    refine Finset.sum_congr rfl fun bit _ ↦ ?_
    rw [liftedPseudoClassicalKraus_eq_liftAnc (m := m) (ℓ := ℓ), ancTrace_liftAnc_conj]
  rw [hterms, ancTrace_copyBlock_eq_dephase hj hzf, liftedPseudoClassicalOracle_dephase]

private theorem simAlg_numQubits_eq {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) (t : ℕ) :
    (alg.numClassical * Nat.clog 2 n + alg.initQubits) + classicalCountBefore alg.isClassical t =
      alg.numClassical * Nat.clog 2 n + alg.numQubits t :=
  Nat.add_assoc _ _ _

/-- The pseudo-classical algorithm simulating `alg` with `alg.numClassical * Nat.clog 2 n`
fresh ancilla qubits. -/
private noncomputable abbrev simAlg {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) : HybridAlgorithm n 𝒜 where
  numQueries := alg.numQueries
  isClassical := alg.isClassical
  initQubits := alg.numClassical * Nat.clog 2 n + alg.initQubits
  targetQubit t hq :=
    ⟨alg.numClassical * Nat.clog 2 n + (alg.targetQubit t hq).val, by
      have hlt := (alg.targetQubit t hq).isLt
      have heq := simAlg_numQubits_eq alg t.val
      omega⟩
  initState :=
    (HybridAlgorithm.castMatrix (by rw [alg.numQubits_zero]) (preCopyUnitary alg 0)).toEuclideanLin
      (embedZeroAnc (m := alg.numClassical * Nat.clog 2 n) alg.initState)
  norm_initState := by
    rw [norm_unitary_toEuclideanLin
          (castMatrix_mem_unitaryGroup _ (preCopyUnitary_mem_unitaryGroup alg 0)),
        norm_embedZeroAnc, alg.norm_initState]
  unitary t :=
    HybridAlgorithm.castMatrix (simAlg_numQubits_eq alg (t.val + 1)).symm
      (preCopyUnitary alg (t.val + 1) *
        liftAnc (m := alg.numClassical * Nat.clog 2 n) (alg.unitary t))
  unitary_mem t :=
    castMatrix_mem_unitaryGroup _
      (Submonoid.mul_mem _ (preCopyUnitary_mem_unitaryGroup alg (t.val + 1))
        (liftAnc_mem_unitaryGroup (alg.unitary_mem t)))
  finalMeas :=
    reindexPOVM (simAlg_numQubits_eq alg alg.numQueries).symm
      (liftProjPOVM (m := alg.numClassical * Nat.clog 2 n) alg.finalMeas alg.finalMeas_projective)
  finalMeas_projective :=
    isProjective_reindexPOVM (simAlg_numQubits_eq alg alg.numQueries).symm _
      (isProjective_liftProjPOVM (m := alg.numClassical * Nat.clog 2 n)
        alg.finalMeas alg.finalMeas_projective)

/-- Every hybrid `(𝒪_x, 𝒬_x)` algorithm is simulated with identical output probabilities on every
input `x` by a hybrid `(𝒫_x, 𝒬_x)` algorithm having the exact same query schedule `(T_c, T_q)`
(`main.tex:195, 294`). -/
theorem exists_pseudoClassical_simulating_classical {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]
    (alg : HybridAlgorithm n 𝒜) :
    ∃ alg' : HybridAlgorithm n 𝒜,
      alg'.numQueries = alg.numQueries ∧
      alg'.numClassical = alg.numClassical ∧
      alg'.numQuantum = alg.numQuantum ∧
      ∀ (x : Fin n → Bool) (a : 𝒜),
        alg'.outputProbPseudoClassical x a = alg.outputProbClassical x a := by
  let b := Nat.clog 2 n
  let m := alg.numClassical * b
  let alg' := simAlg alg
  have hnumQubits' : ∀ t, alg'.numQubits t = m + alg.numQubits t :=
    fun t ↦ simAlg_numQubits_eq alg t
  have h0 : m + alg.initQubits = m + alg.numQubits 0 := by rw [alg.numQubits_zero]
  have hinv : ∀ (x : Fin n → Bool) (t : ℕ) (ht : t ≤ alg.numQueries),
      ∃ σ : Matrix (RegBasis n (m + alg.numQubits t)) (RegBasis n (m + alg.numQubits t)) ℂ,
        HybridAlgorithm.castMatrix (hnumQubits' t) (alg'.runState true x t ht) =
          preCopyUnitary alg t * σ * (preCopyUnitary alg t)ᴴ ∧
        ZeroFrom (classicalCountBefore alg.isClassical t) b σ ∧
        ancTrace σ = alg.runState false x t ht := by
    intro x t
    induction t with
    | zero =>
        intro ht
        refine ⟨HybridAlgorithm.castMatrix h0
          (pureState (embedZeroAnc (m := m) alg.initState)), ?_, ?_, ?_⟩
        · rw [alg'.runState_zero true x ht, HybridAlgorithm.castMatrix_trans]
          exact castMatrix_pureState_init h0 (preCopyUnitary alg 0)
            (embedZeroAnc (m := m) alg.initState)
        · rw [classicalCountBefore_zero]
          exact zeroFrom_castMatrix alg.numQubits_zero.symm
            (zeroFrom_pureState_embedZeroAnc (m := m) b alg.initState)
        · rw [alg.runState_zero false x ht,
            ancTrace_castMatrix alg.numQubits_zero.symm
              (pureState (embedZeroAnc (m := m) alg.initState)),
            ancTrace_pureState_embedZeroAnc]
    | succ t ih =>
        intro ht
        have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
        have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
        obtain ⟨σ, hrun, hzf, htr⟩ := ih ht0
        cases hc : alg.isClassical ⟨t, ht'⟩
        · -- Quantum step `t ∈ T_q`
          have hpre : preCopyUnitary alg t = 1 := by
            unfold preCopyUnitary; simp [ht', hc]
          rw [hpre, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hrun
          have hqsucc : alg.numQubits (t + 1) = alg.numQubits t :=
            alg.numQubits_succ_of_quantum t ht' hc
          have hcsucc : classicalCountBefore alg.isClassical (t + 1) =
              classicalCountBefore alg.isClassical t := by
            rw [classicalCountBefore_succ alg.isClassical t ht', hc]; simp
          let post' : Matrix (RegBasis n (m + alg.numQubits (t + 1)))
              (RegBasis n (m + alg.numQubits (t + 1))) ℂ :=
            HybridAlgorithm.castMatrix (by rw [hqsucc])
              (liftedQuantumOracle x
                ⟨m + (alg.targetQubit ⟨t, ht'⟩ hc).val,
                  Nat.add_lt_add_left (alg.targetQubit ⟨t, ht'⟩ hc).isLt m⟩ σ)
          have hQ_eq :
              liftedQuantumOracle x
                ⟨m + (alg.targetQubit ⟨t, ht'⟩ hc).val,
                  Nat.add_lt_add_left (alg.targetQubit ⟨t, ht'⟩ hc).isLt m⟩ σ =
              liftAnc (m := m) (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, ht'⟩ hc)) * σ *
                (liftAnc (m := m)
                  (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, ht'⟩ hc)))ᴴ := by
            rw [liftedQuantumOracle_eq, liftedQuantumOracleMatrix_eq_liftAnc,
              liftAnc_conjTranspose, (liftedQuantumOracleMatrix_isHermitian _ _).eq]
          refine ⟨liftAnc (m := m) (alg.unitary ⟨t, ht'⟩) * post' *
            (liftAnc (m := m) (alg.unitary ⟨t, ht'⟩))ᴴ, ?_, ?_, ?_⟩
          · have hrun' : alg'.runState true x t ht0 =
                HybridAlgorithm.castMatrix (hnumQubits' t).symm σ := by
              rw [← hrun, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
            rw [alg'.runState_succ_quantum true x t ht hc, hrun']
            have hstep := castMatrix_step_quantum (hnumQubits' t) (hnumQubits' (t + 1)) hqsucc
              (alg'.numQubits_succ_of_quantum t ht' hc)
              (preCopyUnitary alg (t + 1) * liftAnc (m := m) (alg.unitary ⟨t, ht'⟩)) x
              (alg.targetQubit ⟨t, ht'⟩ hc) σ
            rw [hstep, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc, post']
          · refine zeroFrom_congr hcsucc.symm ?_
            apply zeroFrom_liftAnc_conj
            dsimp only [post']
            rw [hQ_eq]
            exact zeroFrom_castMatrix hqsucc.symm
              (zeroFrom_liftAnc_conj (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, ht'⟩ hc))
                hzf)
          · rw [ancTrace_liftAnc_conj, alg.runState_succ_quantum false x t ht hc]
            have hpost : ancTrace post' =
                HybridAlgorithm.castMatrix hqsucc.symm
                  (liftedQuantumOracle x (alg.targetQubit ⟨t, ht'⟩ hc)
                    (alg.runState false x t ht0)) := by
              dsimp only [post']
              rw [hQ_eq, ancTrace_castMatrix hqsucc.symm, ancTrace_liftAnc_conj, htr,
                liftedQuantumOracle_eq, (liftedQuantumOracleMatrix_isHermitian _ _).eq]
            rw [hpost]
        · -- Classical step `t ∈ T_c`
          set j := classicalCountBefore alg.isClassical t
          have hpre : preCopyUnitary alg t = copyBlockUnitary (b := b) j := by
            unfold preCopyUnitary; simp [ht', hc, j]
          rw [hpre] at hrun
          have hqsucc : alg.numQubits (t + 1) = alg.numQubits t + 1 :=
            alg.numQubits_succ_of_classical t ht' hc
          have hcsucc : classicalCountBefore alg.isClassical (t + 1) = j + 1 := by
            rw [classicalCountBefore_succ alg.isClassical t ht', hc]; simp [j]
          let ρc := copyBlockUnitary (b := b) j * σ * (copyBlockUnitary (b := b) j)ᴴ
          let post' : Matrix (RegBasis n (m + alg.numQubits (t + 1)))
              (RegBasis n (m + alg.numQubits (t + 1))) ℂ :=
            HybridAlgorithm.castMatrix (by omega) (liftedPseudoClassicalOracle x ρc)
          refine ⟨liftAnc (m := m) (alg.unitary ⟨t, ht'⟩) * post' *
            (liftAnc (m := m) (alg.unitary ⟨t, ht'⟩))ᴴ, ?_, ?_, ?_⟩
          · have hrun' : alg'.runState true x t ht0 =
                HybridAlgorithm.castMatrix (hnumQubits' t).symm ρc := by
              dsimp only [ρc]
              rw [← hrun, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
            rw [alg'.runState_succ_classical true x t ht hc, hrun']
            simp only [↓reduceIte]
            have hstep := castMatrix_step_classical (hnumQubits' t) (hnumQubits' (t + 1)) hqsucc
              (alg'.numQubits_succ_of_classical t ht' hc)
              (preCopyUnitary alg (t + 1) * liftAnc (m := m) (alg.unitary ⟨t, ht'⟩)) x ρc
            rw [hstep, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc, post']
          · refine zeroFrom_congr hcsucc.symm ?_
            apply zeroFrom_liftAnc_conj
            exact zeroFrom_castMatrix hqsucc.symm
              (zeroFrom_liftedPseudoClassicalOracle x (zeroFrom_copyBlock hzf))
          · rw [ancTrace_liftAnc_conj, alg.runState_succ_classical false x t ht hc]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hj_le : (j + 1) * b ≤ m :=
              Nat.mul_le_mul_right b (classicalCountBefore_lt_numClassical alg t ht' hc)
            have hpost : ancTrace post' =
                HybridAlgorithm.castMatrix hqsucc.symm
                  (liftedClassicalOracle x (alg.runState false x t ht0)) := by
              dsimp only [post', ρc]
              rw [ancTrace_castMatrix hqsucc.symm,
                ancTrace_liftedPseudoClassicalOracle_copyBlock hj_le x hzf, htr]
            rw [hpost]
  have hnc : alg'.numClassical = alg.numClassical := by
    rw [alg'.numClassical_eq, alg.numClassical_eq]
  have hnq : alg'.numQuantum = alg.numQuantum := by
    rw [alg'.numQuantum_eq, alg.numQuantum_eq]
  refine ⟨alg', rfl, hnc, hnq, fun x a ↦ ?_⟩
  obtain ⟨σ, hrun, _, htr⟩ := hinv x alg.numQueries le_rfl
  have hpre_end : preCopyUnitary alg alg.numQueries = 1 := by
    unfold preCopyUnitary; simp
  rw [hpre_end, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hrun
  rw [alg'.outputProbPseudoClassical_eq, alg.outputProbClassical_eq,
    alg'.finalStatePseudoClassical_eq, alg.finalStateClassical_eq]
  unfold POVM.densityProb
  have hrun' : alg'.runState true x alg.numQueries le_rfl =
      HybridAlgorithm.castMatrix (hnumQubits' alg.numQueries).symm σ := by
    rw [← hrun, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
  have htr_eq :
      (alg'.finalMeas.effect a * alg'.runState true x alg.numQueries le_rfl).trace =
        (alg.finalMeas.effect a * alg.runState false x alg.numQueries le_rfl).trace := by
    rw [hrun', ← htr, ← trace_liftAnc_mul]
    exact trace_reindexPOVM_mul (hnumQubits' alg.numQueries).symm
      (liftProjPOVM (m := m) alg.finalMeas alg.finalMeas_projective) σ a
  exact congrArg Complex.re htr_eq

end Papers.arxiv_2202_11443
