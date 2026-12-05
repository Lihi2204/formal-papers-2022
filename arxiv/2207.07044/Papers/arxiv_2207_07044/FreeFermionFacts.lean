module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.FreeFermion
public import Papers.arxiv_2207_07044.MajoranaAndPfaffian

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Facts 2 & 3 and Free-Fermion Closure Properties

Formalizes the structural free-fermion facts in Appendix A (`main.tex` L975–1022) of Bravyi,
Carleo, Gosset, and Liu (`arXiv:2207.07044`) unconditionally under standard Lean axioms:

1. **Explicit bit-string formula (`bravyiQuadraticApply_eq_bitstring_sum`)**:
   $(\Lambda(|\phi\rangle \otimes |\phi\rangle))_{x, y} =
   2 \sum_{p : x_p \ne y_p} \left(\prod_{j < p} (-1)^{x_j + y_j}\right)
   \phi(x \oplus e_p)\phi(y \oplus e_p)$.
2. **Fact 2 (`fact:fact1`, `main.tex` L975–984)**:
   complete `↔` characterization of even-weight 4-qubit free fermion states via Eq. `(ff4)`
   (`fact_free_fermion_four_qubit`).
3. **Fact 3 (`fact:fact2`, `main.tex` L985–989)**:
   closure of free fermion states under tensor products of diagonal single-qubit operators
   (`fact_free_fermion_diag_closed`) and under computational-basis projection onto complementary
   subsets of qubits (`isFreeFermionState_project_subset`).
-/

public section

namespace Papers.arxiv_2207_07044

open scoped BigOperators Matrix

/-! ### 1. Explicit Bit-String Expansion of Bravyi's Quadratic Operator $\Lambda$ -/

section BitStringFormula

/-- Flip bit `p` of bit string `x`. -/
def flipBit {n : ℕ} (x : BitString n) (p : Fin n) : BitString n :=
  Function.update x p (!(x p))

theorem flipBit_apply {n : ℕ} (x : BitString n) (p j : Fin n) :
    flipBit x p j = if j = p then !(x p) else x j := by
  simp [flipBit, Function.update_apply]

theorem flipBit_self {n : ℕ} (x : BitString n) (p : Fin n) :
    flipBit (flipBit x p) p = x := by
  funext j
  by_cases h : j = p
  · subst h; simp [flipBit_apply]
  · simp [flipBit_apply, h]

theorem hammingWeight_flipBit_mod_two {n : ℕ} (x : BitString n) (p : Fin n) :
    hammingWeight (flipBit x p) % 2 = 1 - hammingWeight x % 2 := by
  rw [hammingWeight_eq, hammingWeight_eq]
  cases hxp : x p
  · have hfilt : (Finset.univ.filter fun j : Fin n ↦ flipBit x p j = true) =
        insert p (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBit_apply]
      by_cases hj : j = p
      · subst hj; simp [hxp]
      · simp [hj]
    have hnot : p ∉ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxp]
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    omega
  · have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j = true) =
        insert p (Finset.univ.filter fun j : Fin n ↦ flipBit x p j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBit_apply]
      by_cases hj : j = p
      · subst hj; simp [hxp]
      · simp [hj]
    have hnot : p ∉ Finset.univ.filter fun j : Fin n ↦ flipBit x p j = true := by
      simp [flipBit_apply, hxp]
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    omega

private theorem majoranaOp_even_mulVec {n : ℕ} (p : Fin n) (φ : Cslib.Quantum.Qubits n)
    (x : BitString n) :
    ((majoranaOp ⟨2 * p.val, by omega⟩).toEuclideanLin φ).ofLp x =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        if x j = true then (-1 : ℂ) else 1) * φ.ofLp (flipBit x p) := by
  change ∑ y : BitString n, majoranaOp ⟨2 * p.val, by omega⟩ x y * φ.ofLp y = _
  rw [Finset.sum_eq_single (flipBit x p)]
  · rw [majoranaOp_eq, productOp_apply]
    have hdiv : (2 * p.val) / 2 = p.val := by omega
    have hmod : (2 * p.val) % 2 = 0 := by omega
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j < p)]
    have hlt : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        (if j.val < (2 * p.val) / 2 then pauliZ
          else if j.val = (2 * p.val) / 2 then (if (2 * p.val) % 2 = 0 then pauliX else pauliY)
          else 1) (x j) (flipBit x p j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
          if x j = true then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjp : j < p := (Finset.mem_filter.mp hj).2
      have hne : j ≠ p := hjp.ne
      have hlt' : j.val < (2 * p.val) / 2 := by rw [hdiv]; exact hjp
      simp only [hlt', ↓reduceIte, flipBit_apply, hne]
      cases x j <;> simp
    have hge : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < p),
        (if j.val < (2 * p.val) / 2 then pauliZ
          else if j.val = (2 * p.val) / 2 then (if (2 * p.val) % 2 = 0 then pauliX else pauliY)
          else 1) (x j) (flipBit x p j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hnotlt : ¬ j.val < p.val := (Finset.mem_filter.mp hj).2
      simp only [hdiv, hmod, hnotlt, ↓reduceIte]
      by_cases hjp : j = p
      · subst hjp
        simp only [flipBit_apply, ↓reduceIte]
        cases x j <;> simp
      · have hvne : j.val ≠ p.val := fun h ↦ hjp (Fin.ext h)
        simp only [hvne, flipBit_apply, hjp, ↓reduceIte, Matrix.one_apply]
    rw [hlt, hge, mul_one]
  · intro y _ hy
    have hzero : majoranaOp ⟨2 * p.val, by omega⟩ x y = 0 := by
      rw [majoranaOp_eq, productOp_apply]
      have hdiv : (2 * p.val) / 2 = p.val := by omega
      have hmod : (2 * p.val) % 2 = 0 := by omega
      have hex : ∃ j : Fin n, y j ≠ flipBit x p j := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [hdiv, hmod, ↓reduceIte]
      by_cases hlt : j.val < p.val
      · have hne : j ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hlt
        rw [flipBit_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hj
        simp only [hlt, ↓reduceIte]
        cases hx : x j <;> cases hy' : y j <;> simp_all
      · by_cases heq : j.val = p.val
        · have hjp : j = p := Fin.ext heq
          subst hjp
          rw [flipBit_apply] at hj; simp only [↓reduceIte] at hj
          simp only [hlt, ↓reduceIte]
          cases hx : x j <;> cases hy' : y j <;> simp_all
        · have hne : j ≠ p := fun h ↦ heq (congrArg Fin.val h)
          rw [flipBit_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hj
          simp [hlt, heq, Ne.symm hj]
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem majoranaOp_odd_mulVec {n : ℕ} (p : Fin n) (φ : Cslib.Quantum.Qubits n)
    (x : BitString n) :
    ((majoranaOp ⟨2 * p.val + 1, by omega⟩).toEuclideanLin φ).ofLp x =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        if x j = true then (-1 : ℂ) else 1) *
      (if x p = false then -Complex.I else Complex.I) * φ.ofLp (flipBit x p) := by
  change ∑ y : BitString n, majoranaOp ⟨2 * p.val + 1, by omega⟩ x y * φ.ofLp y = _
  rw [Finset.sum_eq_single (flipBit x p)]
  · rw [majoranaOp_eq, productOp_apply]
    have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
    have hmod : (2 * p.val + 1) % 2 = 1 := by omega
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j < p)]
    have hlt : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        (if j.val < (2 * p.val + 1) / 2 then pauliZ
          else if j.val = (2 * p.val + 1) / 2 then
            (if (2 * p.val + 1) % 2 = 0 then pauliX else pauliY)
          else 1) (x j) (flipBit x p j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
          if x j = true then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjp : j < p := (Finset.mem_filter.mp hj).2
      have hne : j ≠ p := hjp.ne
      have hlt' : j.val < (2 * p.val + 1) / 2 := by rw [hdiv]; exact hjp
      simp only [hlt', ↓reduceIte, flipBit_apply, hne]
      cases x j <;> simp
    have hge : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < p),
        (if j.val < (2 * p.val + 1) / 2 then pauliZ
          else if j.val = (2 * p.val + 1) / 2 then
            (if (2 * p.val + 1) % 2 = 0 then pauliX else pauliY)
          else 1) (x j) (flipBit x p j) =
        if x p = false then -Complex.I else Complex.I := by
      rw [Finset.prod_eq_single p]
      · simp only [hdiv, hmod, lt_self_iff_false, one_ne_zero, flipBit_apply, ↓reduceIte]
        cases x p <;> simp [pauliY_apply]
      · intro j hj hjp
        have hnotlt : ¬ j.val < p.val := (Finset.mem_filter.mp hj).2
        have hvne : j.val ≠ p.val := fun h ↦ hjp (Fin.ext h)
        simp only [hdiv, hnotlt, hvne, flipBit_apply, hjp, ↓reduceIte, Matrix.one_apply]
      · intro hp; exact (hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, lt_irrefl p⟩)).elim
    rw [hlt, hge]
  · intro y _ hy
    have hzero : majoranaOp ⟨2 * p.val + 1, by omega⟩ x y = 0 := by
      rw [majoranaOp_eq, productOp_apply]
      have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
      have hmod : (2 * p.val + 1) % 2 = 1 := by omega
      have hex : ∃ j : Fin n, y j ≠ flipBit x p j := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [hdiv, hmod, one_ne_zero, ↓reduceIte]
      by_cases hlt : j.val < p.val
      · have hne : j ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hlt
        rw [flipBit_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hj
        simp only [hlt, ↓reduceIte]
        cases hx : x j <;> cases hy' : y j <;> simp_all
      · by_cases heq : j.val = p.val
        · have hjp : j = p := Fin.ext heq
          subst hjp
          rw [flipBit_apply] at hj; simp only [↓reduceIte] at hj
          simp only [hlt, ↓reduceIte]
          cases hx : x j <;> cases hy' : y j <;> simp_all [pauliY_apply]
        · have hne : j ≠ p := fun h ↦ heq (congrArg Fin.val h)
          rw [flipBit_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hj
          simp [hlt, heq, Ne.symm hj]
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact computational-basis formula for Bravyi's quadratic operator $\Lambda$:
$$(\Lambda(|\phi\rangle \otimes |\phi\rangle))_{x, y} =
  2 \sum_{p : x_p \ne y_p} \left(\prod_{j < p} (-1)^{x_j + y_j}\right)
  \phi(x \oplus e_p)\phi(y \oplus e_p).$$ -/
theorem bravyiQuadraticApply_eq_bitstring_sum {n : ℕ} (φ : Cslib.Quantum.Qubits n)
    (x y : BitString n) :
    bravyiQuadraticApply φ x y =
      2 * ∑ p : Fin n,
        if x p = y p then 0
        else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
          if x j = y j then (1 : ℂ) else -1) *
          φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p) := by
  rw [bravyiQuadraticApply_eq]
  let e2 : Fin n × Bool ≃ Fin (2 * n) :=
    { toFun := fun ⟨p, b⟩ ↦ ⟨2 * p.val + if b then 1 else 0, by cases b <;> dsimp <;> omega⟩
      invFun := fun a ↦ (⟨a.val / 2, by omega⟩, decide (a.val % 2 = 1))
      left_inv := fun ⟨p, b⟩ ↦ by cases b <;> ext <;> simp; omega
      right_inv := fun a ↦ by ext; by_cases h : a.val % 2 = 1 <;> simp [h] <;> omega }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp only [e2, Equiv.coe_fn_mk]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [majoranaOp_even_mulVec, majoranaOp_even_mulVec, majoranaOp_odd_mulVec, majoranaOp_odd_mulVec]
  have hsign : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        if x j = true then (-1 : ℂ) else 1) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        if y j = true then (-1 : ℂ) else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
        if x j = y j then (1 : ℂ) else -1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases x j <;> cases y j <;> simp
  have hbit : (1 : ℂ) + (if x p = false then -Complex.I else Complex.I) *
      (if y p = false then -Complex.I else Complex.I) =
      if x p = y p then 0 else 2 := by
    cases x p <;> cases y p <;> simp [Complex.I_mul_I] <;> ring
  calc (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = true then (-1 : ℂ) else 1) *
        (if x p = false then -Complex.I else Complex.I) * φ.ofLp (flipBit x p) *
        ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if y j = true then (-1 : ℂ) else 1) *
          (if y p = false then -Complex.I else Complex.I) * φ.ofLp (flipBit y p)) +
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = true then (-1 : ℂ) else 1) *
        φ.ofLp (flipBit x p) *
        ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if y j = true then (-1 : ℂ) else 1) *
          φ.ofLp (flipBit y p))
      = ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = true then (-1 : ℂ) else 1) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if y j = true then (-1 : ℂ) else 1)) *
        ((1 : ℂ) + (if x p = false then -Complex.I else Complex.I) *
          (if y p = false then -Complex.I else Complex.I)) *
        φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p) := by ring
    _ = (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = y j then (1 : ℂ) else -1) *
        (if x p = y p then 0 else 2) * φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p) := by
        rw [hsign, hbit]
    _ = 2 * if x p = y p then 0
        else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = y j then (1 : ℂ) else -1) *
          φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p) := by
        split_ifs <;> ring

end BitStringFormula

/-! ### 2. Fact 2 (`fact:fact1`): Four-Qubit Even-Weight Characterization -/

section Fact2AndFact3

/-- The quartic polynomial from Eq. `(ff4)` (`main.tex` L980–983):
$-\langle 0000|\phi\rangle\langle 1111|\phi\rangle +
 \langle 1100|\phi\rangle\langle 0011|\phi\rangle -
 \langle 1010|\phi\rangle\langle 0101|\phi\rangle +
 \langle 1001|\phi\rangle\langle 0110|\phi\rangle$. -/
def freeFermionQuartic4 (φ : Cslib.Quantum.Qubits 4) : ℂ :=
  -(φ.ofLp ![false, false, false, false] * φ.ofLp ![true, true, true, true]) +
    φ.ofLp ![true, true, false, false] * φ.ofLp ![false, false, true, true] -
    φ.ofLp ![true, false, true, false] * φ.ofLp ![false, true, false, true] +
    φ.ofLp ![true, false, false, true] * φ.ofLp ![false, true, true, false]

theorem freeFermionQuartic4_eq (φ : Cslib.Quantum.Qubits 4) :
    freeFermionQuartic4 φ =
      -(φ.ofLp ![false, false, false, false] * φ.ofLp ![true, true, true, true]) +
        φ.ofLp ![true, true, false, false] * φ.ofLp ![false, false, true, true] -
        φ.ofLp ![true, false, true, false] * φ.ofLp ![false, true, false, true] +
        φ.ofLp ![true, false, false, true] * φ.ofLp ![false, true, true, false] := by
  simp [freeFermionQuartic4]

private theorem bravyiQuadraticApply_eq_zero_of_hammingDist_two {n : ℕ}
    (φ : Cslib.Quantum.Qubits n) {x y : BitString n} (hd : hammingDist x y = 2) :
    bravyiQuadraticApply φ x y = 0 := by
  rw [bravyiQuadraticApply_eq_bitstring_sum]
  have hcard : (Finset.univ.filter fun p : Fin n ↦ x p ≠ y p).card = 2 := by
    rwa [← hammingDist_eq]
  rw [Finset.card_eq_two] at hcard
  obtain ⟨p₁, p₂, hpne, hfilt⟩ := hcard
  wlog hlt : p₁ < p₂ generalizing p₁ p₂
  · exact this p₂ p₁ hpne.symm (by rw [Finset.pair_comm]; exact hfilt)
      (lt_of_le_of_ne (not_lt.mp hlt) hpne.symm)
  have hmem : ∀ p : Fin n, x p ≠ y p ↔ p = p₁ ∨ p = p₂ := by
    intro p
    have := Finset.ext_iff.mp hfilt p
    simpa using this
  have hp1_ne : x p₁ ≠ y p₁ := (hmem p₁).mpr (Or.inl rfl)
  have hp2_ne : x p₂ ≠ y p₂ := (hmem p₂).mpr (Or.inr rfl)
  have hsum_two :
      ∑ p : Fin n, (if x p = y p then (0 : ℂ)
        else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = y j then (1 : ℂ) else -1) *
          φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p₁), if x j = y j then (1 : ℂ) else -1) *
        φ.ofLp (flipBit x p₁) * φ.ofLp (flipBit y p₁) +
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p₂), if x j = y j then (1 : ℂ) else -1) *
        φ.ofLp (flipBit x p₂) * φ.ofLp (flipBit y p₂) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({p₁, p₂} : Finset (Fin n)))]
    · rw [Finset.sum_pair hpne]
      simp [hp1_ne, hp2_ne]
    · intro p _ hpnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
      have heq : x p = y p := by
        by_contra hne
        rcases (hmem p).mp hne with rfl | rfl
        · exact hpnot.1 rfl
        · exact hpnot.2 rfl
      simp [heq]
  rw [hsum_two]
  have hs1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p₁),
      (if x j = y j then (1 : ℂ) else -1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjlt : j < p₁ := (Finset.mem_filter.mp hj).2
    have heq : x j = y j := by
      by_contra hne
      rcases (hmem j).mp hne with rfl | rfl
      · exact lt_irrefl _ hjlt
      · exact (lt_trans hjlt hlt).ne rfl
    simp [heq]
  have hs2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p₂),
      (if x j = y j then (1 : ℂ) else -1) = -1 := by
    rw [Finset.prod_eq_single p₁]
    · simp [hp1_ne]
    · intro j hj hjp1
      have hjlt : j < p₂ := (Finset.mem_filter.mp hj).2
      have heq : x j = y j := by
        by_contra hne
        rcases (hmem j).mp hne with rfl | rfl
        · exact hjp1 rfl
        · exact lt_irrefl _ hjlt
      simp [heq]
    · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hlt⟩)).elim
  have hflip1 : flipBit x p₁ = flipBit y p₂ := by
    funext j
    simp only [flipBit_apply]
    by_cases h1 : j = p₁
    · subst h1
      simp only [↓reduceIte, hpne]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · by_cases h2 : j = p₂
      · subst h2
        simp only [h1, ↓reduceIte]
        cases hx : x j <;> cases hy : y j <;> simp_all
      · simp only [h1, h2, ↓reduceIte]
        by_contra hne
        rcases (hmem j).mp hne with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
  have hflip2 : flipBit y p₁ = flipBit x p₂ := by
    funext j
    simp only [flipBit_apply]
    by_cases h1 : j = p₁
    · subst h1
      simp only [↓reduceIte, hpne]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · by_cases h2 : j = p₂
      · subst h2
        simp only [h1, ↓reduceIte]
        cases hx : x j <;> cases hy : y j <;> simp_all
      · simp only [h1, h2, ↓reduceIte]
        by_contra hne
        rcases (hmem j).mp (Ne.symm hne) with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
  rw [hs1, hs2, hflip1, hflip2]
  ring

private theorem hammingDist_mod_two_eq {n : ℕ} (x y : BitString n) :
    hammingDist x y % 2 = (hammingWeight x + hammingWeight y) % 2 := by
  have hcount :
      hammingDist x y + 2 * (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = true).card =
      hammingWeight x + hammingWeight y := by
    rw [hammingDist_eq, hammingWeight_eq, hammingWeight_eq]
    have hdisj1 : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = false)
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = true) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.2] at h2
    have hdisj2 : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ x i = false ∧ y i = true)
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = true) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.1] at h2
    have hdisj3 : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = false)
        (Finset.univ.filter fun i : Fin n ↦ x i = false ∧ y i = true) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.1] at h2
    have hx_eq : (Finset.univ.filter fun i : Fin n ↦ x i = true) =
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = false) ∪
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = true) := by
      ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    have hy_eq : (Finset.univ.filter fun i : Fin n ↦ y i = true) =
        (Finset.univ.filter fun i : Fin n ↦ x i = false ∧ y i = true) ∪
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = true) := by
      ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    have hd_eq : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        (Finset.univ.filter fun i : Fin n ↦ x i = true ∧ y i = false) ∪
        (Finset.univ.filter fun i : Fin n ↦ x i = false ∧ y i = true) := by
      ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    rw [hx_eq, hy_eq, hd_eq, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj3]
    omega
  omega

/-- **Fact 2 (`fact:fact1`, `main.tex` L975–984)**:
A normalized four-qubit state $|\phi\rangle$ supported only on even-weight basis vectors is a free
fermion state if and only if
$$-\langle 0000|\phi\rangle\langle 1111|\phi\rangle +
  \langle 1100|\phi\rangle\langle 0011|\phi\rangle -
  \langle 1010|\phi\rangle\langle 0101|\phi\rangle +
  \langle 1001|\phi\rangle\langle 0110|\phi\rangle = 0.$$ -/
theorem fact_free_fermion_four_qubit {φ : Cslib.Quantum.Qubits 4} (hnorm : ‖φ‖ = 1)
    (heven : ∀ x : BitString 4, hammingWeight x % 2 = 1 → φ.ofLp x = 0) :
    IsFreeFermionState φ ↔ freeFermionQuartic4 φ = 0 := by
  rw [isFreeFermionState_iff_definiteParity_and_bravyiQuadratic hnorm]
  have hpar : HasDefiniteParity φ := hasDefiniteParity_iff.mpr (Or.inl heven)
  have hval_eval : ∀ (b0 b1 b2 b3 : Bool),
      bravyiQuadraticApply φ ![b0, b1, b2, b3] ![!b0, !b1, !b2, !b3] =
      2 * (φ.ofLp ![!b0, b1, b2, b3] * φ.ofLp ![b0, !b1, !b2, !b3] -
           φ.ofLp ![b0, !b1, b2, b3] * φ.ofLp ![!b0, b1, !b2, !b3] +
           φ.ofLp ![b0, b1, !b2, b3] * φ.ofLp ![!b0, !b1, b2, !b3] -
           φ.ofLp ![b0, b1, b2, !b3] * φ.ofLp ![!b0, !b1, !b2, b3]) := by
    intro b0 b1 b2 b3
    rw [bravyiQuadraticApply_eq_bitstring_sum, Fin.sum_univ_four]
    have hne : ∀ (b : Bool), b ≠ !b := by decide
    have h0 : flipBit ![b0, b1, b2, b3] 0 = ![!b0, b1, b2, b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h1 : flipBit ![b0, b1, b2, b3] 1 = ![b0, !b1, b2, b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h2 : flipBit ![b0, b1, b2, b3] 2 = ![b0, b1, !b2, b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h3 : flipBit ![b0, b1, b2, b3] 3 = ![b0, b1, b2, !b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h0' : flipBit ![!b0, !b1, !b2, !b3] 0 = ![b0, !b1, !b2, !b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h1' : flipBit ![!b0, !b1, !b2, !b3] 1 = ![!b0, b1, !b2, !b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h2' : flipBit ![!b0, !b1, !b2, !b3] 2 = ![!b0, !b1, b2, !b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have h3' : flipBit ![!b0, !b1, !b2, !b3] 3 = ![!b0, !b1, !b2, b3] := by
      funext i; fin_cases i <;> simp [flipBit_apply]
    have hs0 : (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < 0),
        if (![b0, b1, b2, b3] : BitString 4) j = ![!b0, !b1, !b2, !b3] j
        then (1 : ℂ) else -1) = 1 := by
      have hempty : (Finset.univ.filter fun j : Fin 4 ↦ j < 0) = ∅ := by decide
      rw [hempty, Finset.prod_empty]
    have hs1 : (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < 1),
        if (![b0, b1, b2, b3] : BitString 4) j = ![!b0, !b1, !b2, !b3] j
        then (1 : ℂ) else -1) = -1 := by
      have hf : (Finset.univ.filter fun j : Fin 4 ↦ j < 1) = {0} := by decide
      rw [hf, Finset.prod_singleton]
      simp [hne b0]
    have hs2 : (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < 2),
        if (![b0, b1, b2, b3] : BitString 4) j = ![!b0, !b1, !b2, !b3] j
        then (1 : ℂ) else -1) = 1 := by
      have hf : (Finset.univ.filter fun j : Fin 4 ↦ j < 2) = {0, 1} := by decide
      rw [hf, Finset.prod_pair (by decide)]
      simp [hne b0, hne b1]
    have hs3 : (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j < 3),
        if (![b0, b1, b2, b3] : BitString 4) j = ![!b0, !b1, !b2, !b3] j
        then (1 : ℂ) else -1) = -1 := by
      have hf : (Finset.univ.filter fun j : Fin 4 ↦ j < 3) = {0, 1, 2} := by decide
      rw [hf, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp [hne b0, hne b1, hne b2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hne, ↓reduceIte,
      h0, h1, h2, h3, h0', h1', h2', h3', hs0, hs1, hs2, hs3]
    ring
  constructor
  · rintro ⟨_, hquad⟩
    have h := hquad ![true, false, false, false] ![false, true, true, true]
    have hev := hval_eval true false false false
    simp only [Bool.not_true, Bool.not_false] at hev
    rw [hev] at h
    have hq : freeFermionQuartic4 φ =
        -(φ.ofLp ![false, false, false, false] * φ.ofLp ![true, true, true, true] -
          φ.ofLp ![true, true, false, false] * φ.ofLp ![false, false, true, true] +
          φ.ofLp ![true, false, true, false] * φ.ofLp ![false, true, false, true] -
          φ.ofLp ![true, false, false, true] * φ.ofLp ![false, true, true, false]) := by
      rw [freeFermionQuartic4_eq]; ring
    rw [hq]
    have h0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
    rw [h0, neg_zero]
  · intro hquart
    refine ⟨hpar, fun x y ↦ ?_⟩
    by_cases hxodd : hammingWeight x % 2 = 1
    · by_cases hyodd : hammingWeight y % 2 = 1
      · have hd_even : hammingDist x y % 2 = 0 := by
          rw [hammingDist_mod_two_eq]; omega
        have hd_le : hammingDist x y ≤ 4 := by
          rw [hammingDist_eq]
          exact (Finset.card_le_univ _).trans (by simp)
        have hcases : hammingDist x y = 0 ∨ hammingDist x y = 2 ∨ hammingDist x y = 4 := by omega
        rcases hcases with hd0 | hd2 | hd4
        · have hxy : x = y := hammingDist_eq_zero_iff.mp hd0
          subst hxy
          rw [bravyiQuadraticApply_eq_bitstring_sum]
          simp
        · exact bravyiQuadraticApply_eq_zero_of_hammingDist_two φ hd2
        · -- `hammingDist x y = 4` means `y i = !(x i)` for all `i : Fin 4`.
          have hy_eq : y = ![!(x 0), !(x 1), !(x 2), !(x 3)] := by
            have hall : ∀ i : Fin 4, x i ≠ y i := by
              have hcard : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ y i).card =
                  (Finset.univ : Finset (Fin 4)).card := by
                rw [← hammingDist_eq, hd4]; simp
              have hfull := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
              intro i
              have : i ∈ Finset.univ.filter fun j : Fin 4 ↦ x j ≠ y j := by rw [hfull]; simp
              exact (Finset.mem_filter.mp this).2
            have hnot_eq : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → b₂ = !b₁ := by decide
            funext i
            fin_cases i <;> exact hnot_eq _ _ (hall _)
          have hx_eq : x = ![x 0, x 1, x 2, x 3] := by
            funext i; fin_cases i <;> rfl
          rw [hx_eq, hy_eq, hval_eval (x 0) (x 1) (x 2) (x 3)]
          rw [freeFermionQuartic4_eq] at hquart
          have hw_val : hammingWeight ![x 0, x 1, x 2, x 3] % 2 = 1 := hx_eq ▸ hxodd
          cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
            simp only [h0, h1, h2, h3, Bool.not_true, Bool.not_false] at hw_val ⊢
          all_goals
            first
            | (exfalso; rw [hammingWeight_eq] at hw_val; revert hw_val; decide)
            | (linear_combination -2 * hquart)
            | (linear_combination 2 * hquart)
      · rw [bravyiQuadraticApply_eq_bitstring_sum]
        have hy0 : hammingWeight y % 2 = 0 := by omega
        have hzero : ∀ p : Fin 4, φ.ofLp (flipBit y p) = 0 := fun p ↦
          heven (flipBit y p) (by rw [hammingWeight_flipBit_mod_two, hy0])
        simp [hzero]
    · rw [bravyiQuadraticApply_eq_bitstring_sum]
      have hx0 : hammingWeight x % 2 = 0 := by omega
      have hzero : ∀ p : Fin 4, φ.ofLp (flipBit x p) = 0 := fun p ↦
        heven (flipBit x p) (by rw [hammingWeight_flipBit_mod_two, hx0])
      simp [hzero]

/-- A single-qubit $2 \times 2$ matrix is diagonal if both off-diagonal entries vanish. -/
def IsDiagMatrix (A : Matrix Bool Bool ℂ) : Prop :=
  A false true = 0 ∧ A true false = 0

theorem isDiagMatrix_iff {A : Matrix Bool Bool ℂ} :
    IsDiagMatrix A ↔ A false true = 0 ∧ A true false = 0 := by
  simp [IsDiagMatrix]

theorem productOp_diag_mulVec {n : ℕ} {D : Fin n → Matrix Bool Bool ℂ}
    (hdiag : ∀ j : Fin n, IsDiagMatrix (D j)) (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    ((productOp D).toEuclideanLin φ).ofLp x = (∏ j : Fin n, D j (x j) (x j)) * φ.ofLp x := by
  change ∑ y : BitString n, productOp D x y * φ.ofLp y = _
  rw [Finset.sum_eq_single x]
  · rw [productOp_apply]
  · intro y _ hyx
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hyx (funext hall).symm
    obtain ⟨j, hj⟩ := hex
    have h0 : productOp D x y = 0 := by
      rw [productOp_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hd := isDiagMatrix_iff.mp (hdiag j)
      cases hx : x j <;> cases hy : y j <;> simp_all
    rw [h0, zero_mul]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **Fact 3 (normalized form, `fact:fact2`, `main.tex` L985–989)**:
if $|\phi\rangle$ is an $n$-qubit free fermion state, $D = D_1 \otimes \cdots \otimes D_n$ is a
tensor product of diagonal single-qubit operators, and $D|\phi\rangle \ne 0$, then the normalized
state $D|\phi\rangle / \|D|\phi\rangle\|$ is a free fermion state. -/
theorem fact_free_fermion_diag_normalized {n : ℕ} {φ : Cslib.Quantum.Qubits n}
    (hφ : IsFreeFermionState φ) {D : Fin n → Matrix Bool Bool ℂ}
    (hdiag : ∀ j : Fin n, IsDiagMatrix (D j))
    (hne : (productOp D).toEuclideanLin φ ≠ 0) :
    IsFreeFermionState
      (((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) • (productOp D).toEuclideanLin φ) := by
  have hnorm_φ : ‖φ‖ = 1 := (isFreeFermionState_iff.mp hφ).1
  obtain ⟨hpar_φ, hquad_φ⟩ :=
    (isFreeFermionState_iff_definiteParity_and_bravyiQuadratic hnorm_φ).mp hφ
  let ψ := (productOp D).toEuclideanLin φ
  let c : ℂ := (‖ψ‖ : ℂ)⁻¹
  have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
  have hnorm_cψ : ‖c • ψ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  rw [isFreeFermionState_iff_definiteParity_and_bravyiQuadratic hnorm_cψ]
  constructor
  · rw [hasDefiniteParity_iff] at hpar_φ ⊢
    rcases hpar_φ with hev | hod
    · left; intro x hx
      simp [PiLp.smul_apply, ψ, productOp_diag_mulVec hdiag, hev x hx]
    · right; intro x hx
      simp [PiLp.smul_apply, ψ, productOp_diag_mulVec hdiag, hod x hx]
  · intro x y
    rw [bravyiQuadraticApply_eq_bitstring_sum]
    have hfactor : ∀ p : Fin n, x p ≠ y p →
        (∏ j : Fin n, D j (flipBit x p j) (flipBit x p j)) *
          (∏ j : Fin n, D j (flipBit y p j) (flipBit y p j)) =
        ∏ j : Fin n, D j (x j) (x j) * D j (y j) (y j) := by
      intro p hpne
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjp : j = p
      · subst hjp
        simp only [flipBit_apply, ↓reduceIte]
        cases hx : x j <;> cases hy : y j <;> simp_all [mul_comm]
      · simp [flipBit_apply, hjp]
    have hrew :
        ∑ p : Fin n,
          (if x p = y p then (0 : ℂ)
            else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
                if x j = y j then (1 : ℂ) else -1) *
              (c • ψ).ofLp (flipBit x p) * (c • ψ).ofLp (flipBit y p)) =
        c ^ 2 * (∏ j : Fin n, D j (x j) (x j) * D j (y j) (y j)) *
          ∑ p : Fin n,
            if x p = y p then (0 : ℂ)
            else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
                if x j = y j then (1 : ℂ) else -1) *
              φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : x p = y p
      · simp [hp]
      · simp only [hp, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, ψ, productOp_diag_mulVec hdiag]
        have hf := hfactor p hp
        calc (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p), if x j = y j then (1 : ℂ) else -1) *
              (c * ((∏ j : Fin n, D j (flipBit x p j) (flipBit x p j)) * φ.ofLp (flipBit x p))) *
              (c * ((∏ j : Fin n, D j (flipBit y p j) (flipBit y p j)) * φ.ofLp (flipBit y p)))
            = c ^ 2 * ((∏ j : Fin n, D j (flipBit x p j) (flipBit x p j)) *
                (∏ j : Fin n, D j (flipBit y p j) (flipBit y p j))) *
              ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
                  if x j = y j then (1 : ℂ) else -1) *
                φ.ofLp (flipBit x p) * φ.ofLp (flipBit y p)) := by ring
          _ = _ := by rw [hf]
    rw [hrew]
    have h0 := hquad_φ x y
    rw [bravyiQuadraticApply_eq_bitstring_sum] at h0
    have hsum0 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    rw [hsum0, mul_zero, mul_zero]

/-- **Fact 3 (`fact:fact2`, `main.tex` L985–989)**:
if $|\phi\rangle$ is an $n$-qubit free fermion state and $D$ is a tensor product of diagonal
single-qubit operators, then $D|\phi\rangle$ is proportional to a free fermion state. -/
theorem fact_free_fermion_diag_closed {n : ℕ} {φ : Cslib.Quantum.Qubits n}
    (hφ : IsFreeFermionState φ) {D : Fin n → Matrix Bool Bool ℂ}
    (hdiag : ∀ j : Fin n, IsDiagMatrix (D j)) :
    ∃ (c : ℂ) (φ' : Cslib.Quantum.Qubits n),
      IsFreeFermionState φ' ∧ (productOp D).toEuclideanLin φ = c • φ' := by
  by_cases h0 : (productOp D).toEuclideanLin φ = 0
  · exact ⟨0, φ, hφ, by rw [h0, zero_smul]⟩
  · refine ⟨(‖(productOp D).toEuclideanLin φ‖ : ℂ),
      ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) • (productOp D).toEuclideanLin φ,
      fact_free_fermion_diag_normalized hφ hdiag h0, ?_⟩
    have hne : (‖(productOp D).toEuclideanLin φ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Embed a $k$-bit string `u` into the qubits selected by `emb : Fin k ↪o Fin n`, filling all
other qubits with `x_B`. -/
noncomputable def embedBitString {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    (u : BitString k) : BitString n := fun j ↦
  if h : ∃ r : Fin k, emb r = j then u h.choose else x_B j

theorem embedBitString_apply_emb {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    (u : BitString k) (r : Fin k) :
    embedBitString emb x_B u (emb r) = u r := by
  have hex : ∃ s : Fin k, emb s = emb r := ⟨r, rfl⟩
  simp only [embedBitString, hex, ↓reduceDIte]
  have heq : hex.choose = r := emb.injective hex.choose_spec
  rw [heq]

theorem embedBitString_apply_not_mem {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    (u : BitString k) {j : Fin n} (hj : j ∉ Set.range emb) :
    embedBitString emb x_B u j = x_B j := by
  have hnot : ¬ ∃ r : Fin k, emb r = j := fun ⟨r, hr⟩ ↦ hj ⟨r, hr⟩
  simp [embedBitString, hnot]

/-- Post-selection / projection ${}_B\langle x_B | \phi \rangle$ onto subset
$A = \mathrm{range}(\mathrm{emb})$ with complementary qubits $B$ fixed to `x_B`
(`main.tex` L1000, L1022). -/
noncomputable def projectQubits {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    (φ : Cslib.Quantum.Qubits n) : Cslib.Quantum.Qubits k :=
  WithLp.toLp 2 fun u : BitString k ↦ φ.ofLp (embedBitString emb x_B u)

theorem projectQubits_apply {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    (φ : Cslib.Quantum.Qubits n) (u : BitString k) :
    (projectQubits emb x_B φ).ofLp u = φ.ofLp (embedBitString emb x_B u) := by
  simp [projectQubits]

/-- Subset projection closure (`main.tex` L1021–1022):
if $|\phi\rangle$ is an $n$-qubit free fermion state, then for any ordered subset $A$ of $k$ qubits
and any basis string $x_B$ on $B = A^c$, the projected $k$-qubit state ${}_B\langle x_B|\phi\rangle$
is proportional to a $k$-qubit free fermion state (whenever nonzero). -/
theorem isFreeFermionState_project_subset {n k : ℕ} (emb : Fin k ↪o Fin n) (x_B : BitString n)
    {φ : Cslib.Quantum.Qubits n} (hφ : IsFreeFermionState φ)
    (hne : projectQubits emb x_B φ ≠ 0) :
    ∃ (c : ℂ) (η : Cslib.Quantum.Qubits k),
      IsFreeFermionState η ∧ projectQubits emb x_B φ = c • η := by
  classical
  -- Apply Fact 3 with diagonal projectors fixing every qubit outside `range emb` to `x_B j`.
  let D : Fin n → Matrix Bool Bool ℂ := fun j ↦
    if j ∈ Set.range emb then 1
    else Matrix.diagonal fun b : Bool ↦ if b = x_B j then 1 else 0
  have hdiag : ∀ j : Fin n, IsDiagMatrix (D j) := by
    intro j
    rw [isDiagMatrix_iff]
    dsimp [D]
    split_ifs <;> simp
  have hD_eval_embed : ∀ u : BitString k,
      ((productOp D).toEuclideanLin φ).ofLp (embedBitString emb x_B u) =
        φ.ofLp (embedBitString emb x_B u) := by
    intro u
    rw [productOp_diag_mulVec hdiag]
    have hprod1 :
        ∏ j : Fin n, D j (embedBitString emb x_B u j) (embedBitString emb x_B u j) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      dsimp [D]
      by_cases hj : j ∈ Set.range emb
      · simp [hj]
      · simp [hj, embedBitString_apply_not_mem emb x_B u hj]
    rw [hprod1, one_mul]
  have hD_ne : (productOp D).toEuclideanLin φ ≠ 0 := by
    intro h0
    apply hne
    ext u
    have hu := congrFun (congrArg WithLp.ofLp h0) (embedBitString emb x_B u)
    rw [hD_eval_embed u] at hu
    simpa [projectQubits_apply] using hu
  let ψ' := ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) • (productOp D).toEuclideanLin φ
  have hψ' : IsFreeFermionState ψ' := fact_free_fermion_diag_normalized hφ hdiag hD_ne
  have hnorm_ψ' : ‖ψ'‖ = 1 := (isFreeFermionState_iff.mp hψ').1
  obtain ⟨hpar_ψ', hquad_ψ'⟩ :=
    (isFreeFermionState_iff_definiteParity_and_bravyiQuadratic hnorm_ψ').mp hψ'
  let proj := projectQubits emb x_B φ
  have hproj_pos : 0 < ‖proj‖ := norm_pos_iff.mpr hne
  let η : Cslib.Quantum.Qubits k := ((‖proj‖ : ℂ)⁻¹) • proj
  have hnorm_η : ‖η‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hproj_pos.le,
      inv_mul_cancel₀ hproj_pos.ne']
  have hη_free : IsFreeFermionState η := by
    rw [isFreeFermionState_iff_definiteParity_and_bravyiQuadratic hnorm_η]
    have hweight_embed : ∀ u : BitString k,
        hammingWeight (embedBitString emb x_B u) =
          hammingWeight u +
            (Finset.univ.filter fun j : Fin n ↦ j ∉ Set.range emb ∧ x_B j = true).card := by
      intro u
      rw [hammingWeight_eq, hammingWeight_eq]
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin n ↦
            j ∈ Set.range emb ∧ embedBitString emb x_B u j = true)
          (Finset.univ.filter fun j : Fin n ↦ j ∉ Set.range emb ∧ x_B j = true) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2.1 h1.1
      have hunion : (Finset.univ.filter fun j : Fin n ↦ embedBitString emb x_B u j = true) =
          (Finset.univ.filter fun j : Fin n ↦
            j ∈ Set.range emb ∧ embedBitString emb x_B u j = true) ∪
          (Finset.univ.filter fun j : Fin n ↦ j ∉ Set.range emb ∧ x_B j = true) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        by_cases hj : j ∈ Set.range emb
        · simp [hj]
        · simp [hj, embedBitString_apply_not_mem emb x_B u hj]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      refine Finset.card_bij (fun j hj ↦ ((Finset.mem_filter.mp hj).2.1.choose : Fin k)) ?_ ?_ ?_
      · intro j hj
        have hj1 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := hj1.1.choose_spec
        have hval := embedBitString_apply_emb emb x_B u hj1.1.choose
        rw [hspec] at hval
        exact hval.symm.trans hj1.2
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := (Finset.mem_filter.mp hj₁).2.1.choose_spec
        have h2 := (Finset.mem_filter.mp hj₂).2.1.choose_spec
        rw [← h1, ← h2, hEq]
      · intro r hr
        have hru : u r = true := (Finset.mem_filter.mp hr).2
        refine ⟨emb r, ?_, ?_⟩
        · simp [embedBitString_apply_emb, hru]
        · apply emb.injective
          have hmem : emb r ∈ Set.range emb := ⟨r, rfl⟩
          exact hmem.choose_spec
    have hscale : ∀ u : BitString k,
        ψ'.ofLp (embedBitString emb x_B u) =
          ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) * proj.ofLp u := by
      intro u
      simp only [ψ', PiLp.smul_apply, smul_eq_mul, hD_eval_embed u, proj, projectQubits_apply]
    constructor
    · -- Definite parity follows from definite parity of `ψ'` and constant parity shift `|x_B|`.
      let cB := (Finset.univ.filter fun j : Fin n ↦ j ∉ Set.range emb ∧ x_B j = true).card
      rw [hasDefiniteParity_iff] at hpar_ψ' ⊢
      have hDnorm_ne : ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hD_ne))
      rcases hpar_ψ' with hpar | hpar
      · by_cases hcB : cB % 2 = 0
        · left; intro u hu
          have h0 := hpar (embedBitString emb x_B u) (by rw [hweight_embed]; omega)
          rw [hscale u] at h0
          have hp0 := (mul_eq_zero.mp h0).resolve_left hDnorm_ne
          simp [η, PiLp.smul_apply, hp0]
        · right; intro u hu
          have h0 := hpar (embedBitString emb x_B u) (by rw [hweight_embed]; omega)
          rw [hscale u] at h0
          have hp0 := (mul_eq_zero.mp h0).resolve_left hDnorm_ne
          simp [η, PiLp.smul_apply, hp0]
      · by_cases hcB : cB % 2 = 0
        · right; intro u hu
          have h0 := hpar (embedBitString emb x_B u) (by rw [hweight_embed]; omega)
          rw [hscale u] at h0
          have hp0 := (mul_eq_zero.mp h0).resolve_left hDnorm_ne
          simp [η, PiLp.smul_apply, hp0]
        · left; intro u hu
          have h0 := hpar (embedBitString emb x_B u) (by rw [hweight_embed]; omega)
          rw [hscale u] at h0
          have hp0 := (mul_eq_zero.mp h0).resolve_left hDnorm_ne
          simp [η, PiLp.smul_apply, hp0]
    · -- Quadratic condition `bravyiQuadraticApply η u v = 0` from `bravyiQuadraticApply ψ'`.
      intro u v
      have h0 := hquad_ψ' (embedBitString emb x_B u) (embedBitString emb x_B v)
      rw [bravyiQuadraticApply_eq_bitstring_sum] at h0 ⊢
      have hsum0 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
      have hDnorm_ne : ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hD_ne))
      have hflip_embed : ∀ (w : BitString k) (r : Fin k),
          flipBit (embedBitString emb x_B w) (emb r) = embedBitString emb x_B (flipBit w r) := by
        intro w r; funext j
        by_cases hj : j ∈ Set.range emb
        · obtain ⟨s, rfl⟩ := hj
          simp only [flipBit_apply, embedBitString_apply_emb]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : emb s ≠ emb r := emb.injective.ne hsr
            simp [hsr, hne]
        · have hne : j ≠ emb r := fun h ↦ hj ⟨r, h.symm⟩
          simp [flipBit_apply, hne, embedBitString_apply_not_mem emb x_B _ hj]
      have hsign_eq : ∀ r : Fin k,
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < emb r),
            if embedBitString emb x_B u j = embedBitString emb x_B v j then (1 : ℂ) else -1) =
          ∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ s < r),
            if u s = v s then (1 : ℂ) else -1 := by
        intro r
        rw [← Finset.prod_filter_mul_prod_filter_not
          (Finset.univ.filter fun j : Fin n ↦ j < emb r) (fun j : Fin n ↦ j ∈ Set.range emb)]
        have hnotA : ∏ j ∈ (Finset.univ.filter fun j : Fin n ↦ j < emb r).filter
              (fun j : Fin n ↦ j ∉ Set.range emb),
              (if embedBitString emb x_B u j = embedBitString emb x_B v j
                then (1 : ℂ) else -1) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hjnot : j ∉ Set.range emb := (Finset.mem_filter.mp hj).2
          simp [embedBitString_apply_not_mem emb x_B _ hjnot]
        rw [hnotA, mul_one]
        refine Finset.prod_bij (fun j hj ↦ ((Finset.mem_filter.mp hj).2.choose : Fin k)) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 := Finset.mem_filter.mp hj
          have hjlt : j < emb r := (Finset.mem_filter.mp hj1.1).2
          have hspec := hj1.2.choose_spec
          rw [← hspec] at hjlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.lt_iff_lt.mp hjlt⟩
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := (Finset.mem_filter.mp hj₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hj₂).2.choose_spec
          rw [← h1, ← h2, hEq]
        · intro s hs
          have hslt : s < r := (Finset.mem_filter.mp hs).2
          refine ⟨emb s, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.lt_iff_lt.mpr hslt⟩, ⟨s, rfl⟩⟩, ?_⟩
          apply emb.injective
          have hmem : emb s ∈ Set.range emb := ⟨s, rfl⟩
          exact hmem.choose_spec
        · intro j hj
          have hspec := (Finset.mem_filter.mp hj).2.choose_spec
          have hu' := embedBitString_apply_emb emb x_B u (Finset.mem_filter.mp hj).2.choose
          have hv' := embedBitString_apply_emb emb x_B v (Finset.mem_filter.mp hj).2.choose
          rw [hspec] at hu' hv'
          rw [hu', hv']
      -- Reduce sum over `Fin n` to sum over `Fin k` via `emb`.
      have hsum_k :
          ∑ p : Fin n, (if embedBitString emb x_B u p = embedBitString emb x_B v p then (0 : ℂ)
            else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
                if embedBitString emb x_B u j = embedBitString emb x_B v j then (1 : ℂ) else -1) *
              ψ'.ofLp (flipBit (embedBitString emb x_B u) p) *
              ψ'.ofLp (flipBit (embedBitString emb x_B v) p)) =
          ((‖(productOp D).toEuclideanLin φ‖ : ℂ)⁻¹) ^ 2 *
            ∑ r : Fin k,
              if u r = v r then (0 : ℂ)
              else (∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ s < r),
                  if u s = v s then (1 : ℂ) else -1) *
                proj.ofLp (flipBit u r) * proj.ofLp (flipBit v r) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n ↦ p ∈ Set.range emb)]
        have hnotA : ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p ∉ Set.range emb),
            (if embedBitString emb x_B u p = embedBitString emb x_B v p then (0 : ℂ)
              else (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < p),
                  if embedBitString emb x_B u j = embedBitString emb x_B v j then (1 : ℂ) else -1) *
                ψ'.ofLp (flipBit (embedBitString emb x_B u) p) *
                ψ'.ofLp (flipBit (embedBitString emb x_B v) p)) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpnot : p ∉ Set.range emb := (Finset.mem_filter.mp hp).2
          simp [embedBitString_apply_not_mem emb x_B _ hpnot]
        rw [hnotA, add_zero, Finset.mul_sum]
        refine Finset.sum_bij (fun p hp ↦ ((Finset.mem_filter.mp hp).2.choose : Fin k)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ hEq
          have h1 := (Finset.mem_filter.mp hp₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hp₂).2.choose_spec
          rw [← h1, ← h2, hEq]
        · intro r _
          refine ⟨emb r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩, ?_⟩
          apply emb.injective
          have hmem : emb r ∈ Set.range emb := ⟨r, rfl⟩
          exact hmem.choose_spec
        · intro p hp
          have hspec : emb (Finset.mem_filter.mp hp).2.choose = p :=
            (Finset.mem_filter.mp hp).2.choose_spec
          generalize hr : (Finset.mem_filter.mp hp).2.choose = r at hspec
          subst hspec
          rw [embedBitString_apply_emb, embedBitString_apply_emb, hsign_eq r,
            hflip_embed u r, hflip_embed v r, hscale, hscale]
          split_ifs <;> ring
      rw [hsum_k] at hsum0
      have hproj_sum0 := (mul_eq_zero.mp hsum0).resolve_left (pow_ne_zero 2 hDnorm_ne)
      have hη_sum :
          ∑ r : Fin k,
            (if u r = v r then (0 : ℂ)
              else (∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ s < r),
                  if u s = v s then (1 : ℂ) else -1) *
                η.ofLp (flipBit u r) * η.ofLp (flipBit v r)) =
          ((‖proj‖ : ℂ)⁻¹) ^ 2 *
            ∑ r : Fin k,
              if u r = v r then (0 : ℂ)
              else (∏ s ∈ Finset.univ.filter (fun s : Fin k ↦ s < r),
                  if u s = v s then (1 : ℂ) else -1) *
                proj.ofLp (flipBit u r) * proj.ofLp (flipBit v r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [η, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hη_sum, hproj_sum0, mul_zero, mul_zero]
  refine ⟨(‖proj‖ : ℂ), η, hη_free, ?_⟩
  have hne_c : (‖proj‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hproj_pos.ne'
  change proj = (‖proj‖ : ℂ) • ((‖proj‖ : ℂ)⁻¹ • proj)
  rw [smul_smul, mul_inv_cancel₀ hne_c, one_smul]

end Fact2AndFact3

end Papers.arxiv_2207_07044
