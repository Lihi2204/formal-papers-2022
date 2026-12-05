module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2209_00789.Pauli

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Parameterized Quantum Circuit Gates and Algebraic Machinery

This module formalizes the parameterized 2-qubit commuting gates and circuit unitary for Stage 2
of Algorithm 1 in Eunou Lee, *"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`,
`main.tex:397-400`), together with the algebraic conjugation and site-peeling machinery used in the
proof of Lemma 6 (`Papers.arxiv_2209_00789.CircuitEnergy`).

## Main definitions

* `Papers.arxiv_2209_00789.edgePauli`: site Pauli `P(i)` determined by bit string `z`.
* `Papers.arxiv_2209_00789.edgeGen`, `Papers.arxiv_2209_00789.edgeGenSym2`: two-qubit
  generator `P(i) P(j)` and its symmetric lift to `Sym2 V`.
* `Papers.arxiv_2209_00789.edgeGate`, `Papers.arxiv_2209_00789.edgeGateSym2`: 2-qubit gate
  `exp(i θ P(i) P(j))` defined via Mathlib's `NormedSpace.exp`.
* `Papers.arxiv_2209_00789.prodEdgeGates`, `Papers.arxiv_2209_00789.circuitUnitary`,
  `Papers.arxiv_2209_00789.circuitState`: commuting gate product, circuit unitary `U(θ)`, and
  output state `|φ(θ)⟩ = U(θ)|z⟩`.
* `Papers.arxiv_2209_00789.PreservesSite`: block-diagonality predicate on a single qubit `k`.

## Main results

* `Papers.arxiv_2209_00789.exp_I_smul_of_isHermitian_sq_one`: Euler identity
  `exp(i θ A) = (cos θ) • 1 + (i sin θ) • A` for Hermitian involutions `A`.
* `Papers.arxiv_2209_00789.edgeGate_eq_cos_add_I_sin`: Euler identity for `edgeGate`.
* `Papers.arxiv_2209_00789.norm_circuitState`: unitarity of `|φ(θ)⟩`.
* `Papers.arxiv_2209_00789.prodEdgeGates_conjugate`: master conjugation identity for
  commuting/anticommuting observables.
* `Papers.arxiv_2209_00789.prodEdgeGates_star_mul_apply_diag`: iterated star site-peeling.
-/

public section

namespace Papers.arxiv_2209_00789

open Complex Matrix
open scoped InnerProductSpace

/-! ### Euler Formula for Hermitian Involutive Matrices -/

/-- Helper: affine combinations `a • 1 + b • A` and `c • 1 + d • B` commute whenever `A` and `B`
commute. -/
theorem commute_linear_comb {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (h : Commute A B) (a b c d : ℂ) :
    Commute (a • (1 : Matrix α α ℂ) + b • A) (c • (1 : Matrix α α ℂ) + d • B) := by
  unfold Commute SemiconjBy
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
    h.eq]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Euler formula for the matrix exponential of a Hermitian involution: if `Aᴴ = A` and
`A * A = 1`, then `exp((i θ) • A) = (cos θ) • 1 + (i sin θ) • A`. -/
theorem exp_I_smul_of_isHermitian_sq_one {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hHerm : A.IsHermitian) (hsq : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • A) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix α α ℂ) +
        (Complex.I * (Real.sin θ : ℂ)) • A := by
  set U : Matrix α α ℂ := (hHerm.eigenvectorUnitary : Matrix α α ℂ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, hU_mul⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  set d : α → ℂ := fun k ↦ (hHerm.eigenvalues k : ℂ)
  have hspec : A = U * Matrix.diagonal d * U⁻¹ := by
    have h := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, d, hU_inv, Function.comp_def] using h
  have hd_sq : ∀ k : α, d k = 1 ∨ d k = -1 := by
    intro k
    have hmul : A *ᵥ ⇑(hHerm.eigenvectorBasis k) =
        (hHerm.eigenvalues k : ℂ) • ⇑(hHerm.eigenvectorBasis k) := by
      simpa [Complex.real_smul] using hHerm.mulVec_eigenvectorBasis k
    have hmul2 : (A * A) *ᵥ ⇑(hHerm.eigenvectorBasis k) =
        ((hHerm.eigenvalues k : ℂ) ^ 2) • ⇑(hHerm.eigenvectorBasis k) := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
    rw [hsq, Matrix.one_mulVec] at hmul2
    have hne : (⇑(hHerm.eigenvectorBasis k) : α → ℂ) ≠ 0 := by
      intro h0
      have h1 := hHerm.eigenvectorBasis.orthonormal.1 k
      have hzero : hHerm.eigenvectorBasis k = 0 := by
        ext x
        exact congrFun h0 x
      rw [hzero, norm_zero] at h1
      norm_num at h1
    have hlam_sq : (hHerm.eigenvalues k : ℂ) ^ 2 = 1 := by
      have hsub : ((hHerm.eigenvalues k : ℂ) ^ 2 - 1) • ⇑(hHerm.eigenvectorBasis k) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hmul2.symm
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hne
    have hfac : (d k - 1) * (d k + 1) = 0 := by
      dsimp [d]
      linear_combination hlam_sq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
  have hconj : (Complex.I * (θ : ℂ)) • A =
      U * Matrix.diagonal (fun k ↦ Complex.I * (θ : ℂ) * d k) * U⁻¹ := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hconj, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal]
  have hexp_diag :
      NormedSpace.exp (fun k ↦ Complex.I * (θ : ℂ) * d k) =
        fun k ↦ (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * d k := by
    funext k
    have hpi : NormedSpace.exp (fun j : α ↦ Complex.I * (θ : ℂ) * d j) k =
        Complex.exp (Complex.I * (θ : ℂ) * d k) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact congrFun (Pi.exp_def (fun j : α ↦ Complex.I * (θ : ℂ) * d j)) k
    rw [hpi]
    rcases hd_sq k with h1 | hm1
    · rw [h1, mul_one, mul_one, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      ring
    · rw [hm1]
      have hneg : Complex.I * (θ : ℂ) * (-1) = (-(θ : ℂ)) * Complex.I := by ring
      rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
          Complex.ofReal_sin]
      ring
  rw [hexp_diag]
  have hdiag_split :
      Matrix.diagonal (fun k ↦ (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * d k) =
        ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix α α ℂ) +
          (Complex.I * (Real.sin θ : ℂ)) • Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_inv, hU_mul, ← hU_inv, ← hspec]

/-! ### Site Paulis and Site-Preservation Predicate -/

section SiteBasics

variable {V : Type*}

/-- Site Pauli `P(i)` assigned by Algorithm 1 (`main.tex:397`):
`X` if `z_i = 1`, `Y` if `z_i = 0`. -/
def edgePauli (z : V → Bool) (i : V) : PauliType :=
  if z i then .X else .Y

/-- `edgePauli z i = X` when `z i = true`. -/
@[simp]
theorem edgePauli_of_true {z : V → Bool} {i : V} (h : z i = true) :
    edgePauli z i = .X := by
  simp [edgePauli, h]

/-- `edgePauli z i = Y` when `z i = false`. -/
@[simp]
theorem edgePauli_of_false {z : V → Bool} {i : V} (h : z i = false) :
    edgePauli z i = .Y := by
  simp [edgePauli, h]

/-- `edgePauli z i` is always `X` or `Y` (never `I` or `Z`). -/
theorem edgePauli_eq_X_or_Y (z : V → Bool) (i : V) :
    edgePauli z i = .X ∨ edgePauli z i = .Y := by
  unfold edgePauli
  cases z i <;> simp

/-- `edgePauli z i` is never `I`. -/
theorem edgePauli_ne_I (z : V → Bool) (i : V) : edgePauli z i ≠ .I := by
  rcases edgePauli_eq_X_or_Y z i with h | h <;> rw [h] <;> decide

/-- A matrix `M` preserves site `k` if it has zero entries whenever the `k`-th bit changes. -/
def PreservesSite (k : V) (M : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ x y : V → Bool, x k ≠ y k → M x y = 0

/-- The identity matrix preserves every site `k`. -/
theorem preservesSite_one (k : V) [DecidableEq (V → Bool)] :
    PreservesSite k (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  intro x y hxy
  have hne : x ≠ y := fun h ↦ hxy (congrFun h k)
  simp [hne]

/-- Sums of matrices preserving site `k` preserve site `k`. -/
theorem preservesSite_add {k : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : PreservesSite k A) (hB : PreservesSite k B) : PreservesSite k (A + B) := by
  intro x y hxy
  simp [hA x y hxy, hB x y hxy]

/-- Scalar multiples of matrices preserving site `k` preserve site `k`. -/
theorem preservesSite_smul {k : V} (c : ℂ) {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : PreservesSite k A) : PreservesSite k (c • A) := by
  intro x y hxy
  simp [hA x y hxy]

end SiteBasics

/-! ### Commuting Edge Gates and Circuit Unitary -/

section CircuitGates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-qubit generator `P(i) P(j)` on qubits `i` and `j`. -/
noncomputable def edgeGen (z : V → Bool) (i j : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliAt i (edgePauli z i) * pauliAt j (edgePauli z j)

/-- `edgeGen z i j` is symmetric in `i, j` for `i ≠ j`. -/
theorem edgeGen_symm (z : V → Bool) {i j : V} (hij : i ≠ j) :
    edgeGen z i j = edgeGen z j i :=
  (pauliAt_commute_of_ne hij (edgePauli z i) (edgePauli z j)).eq

/-- `edgeGen` lifted to unordered pairs `Sym2 V` (equal to `1` on diagonal `s(i, i)`). -/
noncomputable def edgeGenSym2 (z : V → Bool) (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 1 else edgeGen z i j, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, edgeGen_symm z hij]⟩ e

@[simp]
theorem edgeGenSym2_mk (z : V → Bool) {i j : V} (hij : i ≠ j) :
    edgeGenSym2 z s(i, j) = edgeGen z i j := by
  simp [edgeGenSym2, hij]

/-- `edgeGen z i j` is Hermitian for `i ≠ j`. -/
theorem edgeGen_isHermitian (z : V → Bool) {i j : V} (hij : i ≠ j) :
    (edgeGen z i j).IsHermitian := by
  unfold edgeGen
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (pauliAt_isHermitian j _).eq, (pauliAt_isHermitian i _).eq]
  exact (pauliAt_commute_of_ne hij (edgePauli z i) (edgePauli z j)).symm.eq

/-- `edgeGen z i j` squares to the identity for `i ≠ j`. -/
@[simp]
theorem edgeGen_mul_self (z : V → Bool) {i j : V} (hij : i ≠ j) :
    edgeGen z i j * edgeGen z i j = 1 := by
  unfold edgeGen
  rw [mul_assoc, ← mul_assoc (pauliAt j _), (pauliAt_commute_of_ne hij.symm _ _).eq,
      mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]

/-- Product of two adjacent edge generators sharing vertex `k`:
`edgeGen z i k * edgeGen z j k = edgeGen z i j`. -/
theorem edgeGen_mul_edgeGen_common (z : V → Bool) {i j k : V} (hkj : j ≠ k) :
    edgeGen z i k * edgeGen z j k = edgeGen z i j := by
  unfold edgeGen
  calc (pauliAt i (edgePauli z i) * pauliAt k (edgePauli z k)) *
          (pauliAt j (edgePauli z j) * pauliAt k (edgePauli z k))
      = (pauliAt i (edgePauli z i) * pauliAt j (edgePauli z j)) *
          (pauliAt k (edgePauli z k) * pauliAt k (edgePauli z k)) := by
          rw [mul_assoc, ← mul_assoc (pauliAt k _),
              (pauliAt_commute_of_ne hkj.symm _ _).eq, mul_assoc, ← mul_assoc]
    _ = pauliAt i (edgePauli z i) * pauliAt j (edgePauli z j) := by
          rw [pauliAt_mul_self, mul_one]

/-- Helper: `edgeGen z i j` as a single `tensorOp`. -/
theorem edgeGen_eq_tensorOp (z : V → Bool) {i j : V} (hij : i ≠ j) :
    edgeGen z i j =
      tensorOp (fun k ↦ if k = i ∨ k = j then pauliMatrix (edgePauli z k) else 1) := by
  unfold edgeGen
  ext x y
  rw [pauliAt_mul_pauliAt_of_ne hij, pauliStringOp_apply, tensorOp_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- All edge generators `edgeGen z i₁ j₁` and `edgeGen z i₂ j₂` pairwise commute. -/
theorem edgeGen_commute (z : V → Bool) {i₁ j₁ i₂ j₂ : V} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    Commute (edgeGen z i₁ j₁) (edgeGen z i₂ j₂) := by
  unfold Commute SemiconjBy
  rw [edgeGen_eq_tensorOp z h₁, edgeGen_eq_tensorOp z h₂, tensorOp_mul, tensorOp_mul]
  congr 1
  ext k b c
  by_cases h1 : k = i₁ ∨ k = j₁ <;> by_cases h2 : k = i₂ ∨ k = j₂ <;> simp [h1, h2]

/-- All lifted edge generators `edgeGenSym2 z e₁` and `edgeGenSym2 z e₂` pairwise commute. -/
theorem edgeGenSym2_commute (z : V → Bool) (e₁ e₂ : Sym2 V) :
    Commute (edgeGenSym2 z e₁) (edgeGenSym2 z e₂) := by
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      by_cases h₁ : i₁ = j₁
      · subst h₁; simp [edgeGenSym2, Commute.one_left]
      · by_cases h₂ : i₂ = j₂
        · subst h₂; simp [edgeGenSym2, Commute.one_right]
        · rw [edgeGenSym2_mk z h₁, edgeGenSym2_mk z h₂]
          exact edgeGen_commute z h₁ h₂

/-- Commutation or anticommutation of `edgeGen z u v` with `X_i X_j` when `z_i = 0, z_j = 1`. -/
theorem edgeGen_rel_XX (z : V → Bool) {i j u v : V} (hij : i ≠ j) (huv : u ≠ v)
    (hzi : z i = false) (hzj : z j = true) :
    (i ∈ s(u, v) →
      edgeGen z u v * (pauliAt i .X * pauliAt j .X) =
        -((pauliAt i .X * pauliAt j .X) * edgeGen z u v)) ∧
    (i ∉ s(u, v) →
      edgeGen z u v * (pauliAt i .X * pauliAt j .X) =
        (pauliAt i .X * pauliAt j .X) * edgeGen z u v) := by
  have hPi : edgePauli z i = .Y := edgePauli_of_false hzi
  have hPj : edgePauli z j = .X := edgePauli_of_true hzj
  set Q := pauliAt i .X * pauliAt j .X
  constructor
  · intro hi_mem
    have hswap : ∃ k, k ≠ i ∧ edgeGen z u v = pauliAt i .Y * pauliAt k (edgePauli z k) := by
      rcases Sym2.mem_iff.mp hi_mem with rfl | rfl
      · exact ⟨v, huv.symm, by rw [edgeGen, hPi]⟩
      · exact ⟨u, huv, by rw [edgeGen_symm z huv, edgeGen, hPi]⟩
    rcases hswap with ⟨k, hki, hgen⟩
    rw [hgen]
    have hcomm_kj : Commute (pauliAt k (edgePauli z k)) (pauliAt j .X) := by
      by_cases hkj : k = j
      · subst hkj; rw [hPj]
      · exact pauliAt_commute_of_ne hkj _ _
    have hcomm_ki := pauliAt_commute_of_ne hki (edgePauli z k) .X
    have hcomm_ij := pauliAt_commute_of_ne hij .Y .X
    have hanti_i := pauliAt_anticommute_same i (by decide : PauliType.Y ≠ .I)
      (by decide : PauliType.X ≠ .I) (by decide)
    dsimp [Q]
    calc (pauliAt i .Y * pauliAt k (edgePauli z k)) * (pauliAt i .X * pauliAt j .X)
        = (pauliAt i .Y * pauliAt i .X) * (pauliAt k (edgePauli z k) * pauliAt j .X) := by
            rw [mul_assoc, ← mul_assoc (pauliAt k _), hcomm_ki.eq, mul_assoc, ← mul_assoc]
      _ = (-(pauliAt i .X * pauliAt i .Y)) * (pauliAt j .X * pauliAt k (edgePauli z k)) := by
            rw [hanti_i, hcomm_kj.eq]
      _ = -((pauliAt i .X * pauliAt j .X) * (pauliAt i .Y * pauliAt k (edgePauli z k))) := by
            rw [Matrix.neg_mul]
            congr 1
            rw [mul_assoc, ← mul_assoc (pauliAt i .Y), hcomm_ij.eq, mul_assoc, ← mul_assoc]
  · intro hi_not
    have hui : u ≠ i := fun h ↦ hi_not (by simp [h])
    have hvi : v ≠ i := fun h ↦ hi_not (by simp [h])
    have hcomm_u : Commute (pauliAt u (edgePauli z u)) Q := by
      dsimp [Q]
      refine Commute.mul_right (pauliAt_commute_of_ne hui _ _) ?_
      by_cases huj : u = j
      · subst huj; rw [hPj]; exact Commute.refl _
      · exact pauliAt_commute_of_ne huj _ _
    have hcomm_v : Commute (pauliAt v (edgePauli z v)) Q := by
      dsimp [Q]
      refine Commute.mul_right (pauliAt_commute_of_ne hvi _ _) ?_
      by_cases hvj : v = j
      · subst hvj; rw [hPj]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hvj _ _
    exact (hcomm_u.mul_left hcomm_v).eq

/-- Commutation or anticommutation of `edgeGen z u v` with `Y_i Y_j` when `z_i = 0, z_j = 1`. -/
theorem edgeGen_rel_YY (z : V → Bool) {i j u v : V} (hij : i ≠ j) (huv : u ≠ v)
    (hzi : z i = false) (hzj : z j = true) :
    (j ∈ s(u, v) →
      edgeGen z u v * (pauliAt i .Y * pauliAt j .Y) =
        -((pauliAt i .Y * pauliAt j .Y) * edgeGen z u v)) ∧
    (j ∉ s(u, v) →
      edgeGen z u v * (pauliAt i .Y * pauliAt j .Y) =
        (pauliAt i .Y * pauliAt j .Y) * edgeGen z u v) := by
  have hPi : edgePauli z i = .Y := edgePauli_of_false hzi
  have hPj : edgePauli z j = .X := edgePauli_of_true hzj
  set Q := pauliAt i .Y * pauliAt j .Y
  constructor
  · intro hj_mem
    have hswap : ∃ k, k ≠ j ∧ edgeGen z u v = pauliAt j .X * pauliAt k (edgePauli z k) := by
      rcases Sym2.mem_iff.mp hj_mem with rfl | rfl
      · exact ⟨v, huv.symm, by rw [edgeGen, hPj]⟩
      · exact ⟨u, huv, by rw [edgeGen_symm z huv, edgeGen, hPj]⟩
    rcases hswap with ⟨k, hkj, hgen⟩
    rw [hgen]
    have hcomm_ki : Commute (pauliAt k (edgePauli z k)) (pauliAt i .Y) := by
      by_cases hki : k = i
      · subst hki; rw [hPi]
      · exact pauliAt_commute_of_ne hki _ _
    have hcomm_kj := pauliAt_commute_of_ne hkj (edgePauli z k) .Y
    have hcomm_ji := pauliAt_commute_of_ne hij.symm .X .Y
    have hanti_j := pauliAt_anticommute_same j (by decide : PauliType.X ≠ .I)
      (by decide : PauliType.Y ≠ .I) (by decide)
    have hQswap : Q = pauliAt j .Y * pauliAt i .Y :=
      (pauliAt_commute_of_ne hij .Y .Y).eq
    rw [hQswap]
    calc (pauliAt j .X * pauliAt k (edgePauli z k)) * (pauliAt j .Y * pauliAt i .Y)
        = (pauliAt j .X * pauliAt j .Y) * (pauliAt k (edgePauli z k) * pauliAt i .Y) := by
            rw [mul_assoc, ← mul_assoc (pauliAt k _), hcomm_kj.eq, mul_assoc, ← mul_assoc]
      _ = (-(pauliAt j .Y * pauliAt j .X)) * (pauliAt i .Y * pauliAt k (edgePauli z k)) := by
            rw [hanti_j, hcomm_ki.eq]
      _ = -((pauliAt j .Y * pauliAt i .Y) * (pauliAt j .X * pauliAt k (edgePauli z k))) := by
            rw [Matrix.neg_mul]
            congr 1
            rw [mul_assoc, ← mul_assoc (pauliAt j .X), hcomm_ji.eq, mul_assoc, ← mul_assoc]
  · intro hj_not
    have huj : u ≠ j := fun h ↦ hj_not (by simp [h])
    have hvj : v ≠ j := fun h ↦ hj_not (by simp [h])
    have hcomm_u : Commute (pauliAt u (edgePauli z u)) Q := by
      dsimp [Q]
      refine Commute.mul_right ?_ (pauliAt_commute_of_ne huj _ _)
      by_cases hui : u = i
      · subst hui; rw [hPi]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hui _ _
    have hcomm_v : Commute (pauliAt v (edgePauli z v)) Q := by
      dsimp [Q]
      refine Commute.mul_right ?_ (pauliAt_commute_of_ne hvj _ _)
      by_cases hvi : v = i
      · subst hvi; rw [hPi]; exact Commute.refl _
      · exact pauliAt_commute_of_ne hvi _ _
    exact (hcomm_u.mul_left hcomm_v).eq

/-- Commutation or anticommutation of `edgeGen z u v` with `Z_i Z_j`. -/
theorem edgeGen_rel_ZZ (z : V → Bool) {i j u v : V} (hij : i ≠ j) (huv : u ≠ v) :
    (((i ∈ s(u, v) ∧ j ∉ s(u, v)) ∨ (j ∈ s(u, v) ∧ i ∉ s(u, v))) →
      edgeGen z u v * (pauliAt i .Z * pauliAt j .Z) =
        -((pauliAt i .Z * pauliAt j .Z) * edgeGen z u v)) ∧
    (¬ ((i ∈ s(u, v) ∧ j ∉ s(u, v)) ∨ (j ∈ s(u, v) ∧ i ∉ s(u, v))) →
      edgeGen z u v * (pauliAt i .Z * pauliAt j .Z) =
        (pauliAt i .Z * pauliAt j .Z) * edgeGen z u v) := by
  set Q := pauliAt i .Z * pauliAt j .Z
  have hanti_site (x : V) :
      pauliAt x (edgePauli z x) * pauliAt x .Z = -(pauliAt x .Z * pauliAt x (edgePauli z x)) :=
    pauliAt_anticommute_same x (edgePauli_ne_I z x) (by decide)
      (by rcases edgePauli_eq_X_or_Y z x with h | h <;> rw [h] <;> decide)
  have hcomm_or_anti (x : V) (hx : x = i ∨ x = j) :
      pauliAt x (edgePauli z x) * Q = -(Q * pauliAt x (edgePauli z x)) := by
    rcases hx with hx | hx
    · subst hx
      dsimp [Q]
      rw [← mul_assoc, hanti_site x, Matrix.neg_mul, mul_assoc,
          (pauliAt_commute_of_ne hij (edgePauli z x) .Z).eq, ← mul_assoc]
    · subst hx
      have hQswap : Q = pauliAt x .Z * pauliAt i .Z :=
        (pauliAt_commute_of_ne hij .Z .Z).eq
      rw [hQswap, ← mul_assoc, hanti_site x, Matrix.neg_mul, mul_assoc,
          (pauliAt_commute_of_ne hij.symm (edgePauli z x) .Z).eq, ← mul_assoc]
  have hcomm_off (x : V) (hxi : x ≠ i) (hxj : x ≠ j) :
      pauliAt x (edgePauli z x) * Q = Q * pauliAt x (edgePauli z x) :=
    ((pauliAt_commute_of_ne hxi (edgePauli z x) .Z).mul_right
      (pauliAt_commute_of_ne hxj (edgePauli z x) .Z)).eq
  have hflip_count :
      ∀ (hu_in : u = i ∨ u = j) (hv_in : v = i ∨ v = j),
        edgeGen z u v * Q = Q * edgeGen z u v := by
    intro hu_in hv_in
    dsimp [edgeGen]
    rw [mul_assoc, hcomm_or_anti v hv_in, Matrix.mul_neg, ← mul_assoc,
        hcomm_or_anti u hu_in, Matrix.neg_mul, neg_neg, mul_assoc]
  constructor
  · intro hxor
    by_cases hu : u = i ∨ u = j
    · have hv : v ≠ i ∧ v ≠ j := by
        rcases hu with rfl | rfl
        · rcases hxor with ⟨_, hjnot⟩ | ⟨_, hinot⟩
          · exact ⟨huv.symm, fun h ↦ hjnot (by simp [h])⟩
          · exact absurd (by simp : u ∈ s(u, v)) hinot
        · rcases hxor with ⟨_, hjnot⟩ | ⟨_, hinot⟩
          · exact absurd (by simp : u ∈ s(u, v)) hjnot
          · exact ⟨fun h ↦ hinot (by simp [h]), huv.symm⟩
      dsimp [edgeGen]
      rw [mul_assoc, hcomm_off v hv.1 hv.2, ← mul_assoc, hcomm_or_anti u hu,
          Matrix.neg_mul, mul_assoc]
    · push Not at hu
      have hv : v = i ∨ v = j := by
        rcases hxor with ⟨himem, _⟩ | ⟨hjmem, _⟩
        · rcases Sym2.mem_iff.mp himem with rfl | rfl
          · exact absurd rfl hu.1
          · exact Or.inl rfl
        · rcases Sym2.mem_iff.mp hjmem with rfl | rfl
          · exact absurd rfl hu.2
          · exact Or.inr rfl
      dsimp [edgeGen]
      rw [mul_assoc, hcomm_or_anti v hv, Matrix.mul_neg, ← mul_assoc,
          hcomm_off u hu.1 hu.2, mul_assoc]
  · intro hnxor
    by_cases hu : u = i ∨ u = j
    · by_cases hv : v = i ∨ v = j
      · exact hflip_count hu hv
      · push Not at hv
        exfalso
        apply hnxor
        rcases hu with rfl | rfl
        · exact Or.inl ⟨by simp, by simp [Sym2.mem_iff, hij.symm, hv.2.symm]⟩
        · exact Or.inr ⟨by simp, by simp [Sym2.mem_iff, hij, hv.1.symm]⟩
    · push Not at hu
      by_cases hv : v = i ∨ v = j
      · exfalso
        apply hnxor
        rcases hv with rfl | rfl
        · exact Or.inl ⟨by simp, by simp [Sym2.mem_iff, hij.symm, hu.2.symm]⟩
        · exact Or.inr ⟨by simp, by simp [Sym2.mem_iff, hij, hu.1.symm]⟩
      · push Not at hv
        dsimp [edgeGen]
        rw [mul_assoc, hcomm_off v hv.1 hv.2, ← mul_assoc, hcomm_off u hu.1 hu.2, mul_assoc]

/-- Product identity `edgeGen z i j * (X_i X_j) = (-i) • Z_i` when `z_i = 0, z_j = 1`. -/
theorem edgeGen_mul_XX (z : V → Bool) {i j : V} (hij : i ≠ j)
    (hzi : z i = false) (hzj : z j = true) :
    edgeGen z i j * (pauliAt i .X * pauliAt j .X) = (-Complex.I) • pauliAt i .Z := by
  have hPi : edgePauli z i = .Y := edgePauli_of_false hzi
  have hPj : edgePauli z j = .X := edgePauli_of_true hzj
  dsimp [edgeGen]
  rw [hPi, hPj]
  calc (pauliAt i .Y * pauliAt j .X) * (pauliAt i .X * pauliAt j .X)
      = (pauliAt i .Y * pauliAt i .X) * (pauliAt j .X * pauliAt j .X) := by
          rw [mul_assoc, ← mul_assoc (pauliAt j .X), (pauliAt_commute_of_ne hij.symm .X .X).eq,
              mul_assoc, ← mul_assoc]
    _ = pauliAt i .Y * pauliAt i .X := by rw [pauliAt_mul_self, mul_one]
    _ = (-Complex.I) • pauliAt i .Z := by
          rw [pauliAt_mul_same, pauliMatrix_Y, pauliMatrix_X, pauliY_mul_pauliX_eq]
          ext x y
          rw [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, pauliAt_apply,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hrest :
              ∏ k ∈ Finset.univ.erase i,
                Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i
                  ((-Complex.I) • Cslib.Quantum.pauliZ) k (x k) (y k) =
              ∏ k ∈ Finset.univ.erase i,
                Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i
                  (pauliMatrix .Z) k (x k) (y k) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [hki]
          rw [hrest]
          cases x i <;> cases y i <;> simp

/-- Product identity `edgeGen z i j * (Y_i Y_j) = i • Z_j` when `z_i = 0, z_j = 1`. -/
theorem edgeGen_mul_YY (z : V → Bool) {i j : V} (hij : i ≠ j)
    (hzi : z i = false) (hzj : z j = true) :
    edgeGen z i j * (pauliAt i .Y * pauliAt j .Y) = Complex.I • pauliAt j .Z := by
  have hPi : edgePauli z i = .Y := edgePauli_of_false hzi
  have hPj : edgePauli z j = .X := edgePauli_of_true hzj
  dsimp [edgeGen]
  rw [hPi, hPj]
  calc (pauliAt i .Y * pauliAt j .X) * (pauliAt i .Y * pauliAt j .Y)
      = (pauliAt i .Y * pauliAt i .Y) * (pauliAt j .X * pauliAt j .Y) := by
          rw [mul_assoc, ← mul_assoc (pauliAt j .X), (pauliAt_commute_of_ne hij.symm .X .Y).eq,
              mul_assoc, ← mul_assoc]
    _ = pauliAt j .X * pauliAt j .Y := by rw [pauliAt_mul_self, one_mul]
    _ = Complex.I • pauliAt j .Z := by
          rw [pauliAt_mul_same, pauliMatrix_X, pauliMatrix_Y, pauliX_mul_pauliY_eq]
          ext x y
          rw [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, pauliAt_apply,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest :
              ∏ k ∈ Finset.univ.erase j,
                Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) j
                  (Complex.I • Cslib.Quantum.pauliZ) k (x k) (y k) =
              ∏ k ∈ Finset.univ.erase j,
                Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) j
                  (pauliMatrix .Z) k (x k) (y k) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            simp [hkj]
          rw [hrest]
          simp

/-- Parameterized 2-qubit gate `exp(i θ P(i) P(j))` (Algorithm 1, `main.tex:397`). -/
noncomputable def edgeGate (z : V → Bool) (θ : ℝ) (i j : V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • edgeGen z i j)

/-- Euler formula for `edgeGate`:
`exp(i θ P(i) P(j)) = cos θ • 1 + (i sin θ) • P(i) P(j)`. -/
theorem edgeGate_eq_cos_add_I_sin (z : V → Bool) (θ : ℝ) {i j : V} (hij : i ≠ j) :
    edgeGate z θ i j =
      ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (Complex.I * (Real.sin θ : ℂ)) • edgeGen z i j :=
  exp_I_smul_of_isHermitian_sq_one (edgeGen_isHermitian z hij) (edgeGen_mul_self z hij) θ

/-- `edgeGate` is symmetric in `i, j` for `i ≠ j`. -/
theorem edgeGate_symm (z : V → Bool) (θ : ℝ) {i j : V} (hij : i ≠ j) :
    edgeGate z θ i j = edgeGate z θ j i := by
  unfold edgeGate
  rw [edgeGen_symm z hij]

/-- Lifted 2-qubit gate on unordered pairs `Sym2 V` (equal to `1` on diagonal `s(i, i)`). -/
noncomputable def edgeGateSym2 (z : V → Bool) (θ : ℝ) (e : Sym2 V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 1 else edgeGate z θ i j, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, edgeGate_symm z θ hij]⟩ e

@[simp]
theorem edgeGateSym2_mk (z : V → Bool) (θ : ℝ) {i j : V} (hij : i ≠ j) :
    edgeGateSym2 z θ s(i, j) = edgeGate z θ i j := by
  simp [edgeGateSym2, hij]

/-- On diagonal pairs `s(u, u)`, `edgeGateSym2` equals the identity matrix. -/
@[simp]
theorem edgeGateSym2_diag (z : V → Bool) (θ : ℝ) (u : V) :
    edgeGateSym2 z θ s(u, u) = 1 := by
  simp [edgeGateSym2]

/-- Euler formula for `edgeGateSym2` on any non-diagonal edge `e`. -/
theorem edgeGateSym2_eq_cos_add_I_sin (z : V → Bool) (θ : ℝ) {e : Sym2 V} (he : ¬ e.IsDiag) :
    edgeGateSym2 z θ e =
      ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (Complex.I * (Real.sin θ : ℂ)) • edgeGenSym2 z e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he
    rw [edgeGateSym2_mk z θ hij, edgeGenSym2_mk z hij]
    exact edgeGate_eq_cos_add_I_sin z θ hij

/-- Conjugate transpose of `edgeGateSym2 z θ e` is `edgeGateSym2 z (-θ) e`. -/
theorem edgeGateSym2_conjTranspose (z : V → Bool) (θ : ℝ) (e : Sym2 V) :
    (edgeGateSym2 z θ e)ᴴ = edgeGateSym2 z (-θ) e := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; simp [edgeGateSym2]
    · have hne : ¬ (s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      rw [edgeGateSym2_eq_cos_add_I_sin z θ hne, edgeGateSym2_eq_cos_add_I_sin z (-θ) hne,
          Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, edgeGenSym2_mk z hij, (edgeGen_isHermitian z hij).eq]
      simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Group law `edgeGateSym2 z θ₁ e * edgeGateSym2 z θ₂ e = edgeGateSym2 z (θ₁ + θ₂) e`. -/
theorem edgeGateSym2_mul_add (z : V → Bool) (θ₁ θ₂ : ℝ) (e : Sym2 V) :
    edgeGateSym2 z θ₁ e * edgeGateSym2 z θ₂ e = edgeGateSym2 z (θ₁ + θ₂) e := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; simp [edgeGateSym2]
    · have hne : ¬ (s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      rw [edgeGateSym2_eq_cos_add_I_sin z θ₁ hne, edgeGateSym2_eq_cos_add_I_sin z θ₂ hne,
          edgeGateSym2_eq_cos_add_I_sin z (θ₁ + θ₂) hne, edgeGenSym2_mk z hij]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, one_mul,
        edgeGen_mul_self z hij]
      rw [Real.cos_add, Real.sin_add]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring

@[simp]
theorem edgeGateSym2_zero (z : V → Bool) (e : Sym2 V) : edgeGateSym2 z 0 e = 1 := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; simp [edgeGateSym2]
    · have hne : ¬ (s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      rw [edgeGateSym2_eq_cos_add_I_sin z 0 hne]
      simp

/-- All lifted gates `edgeGateSym2 z θ₁ e₁` and `edgeGateSym2 z θ₂ e₂` pairwise commute. -/
theorem edgeGateSym2_commute (z : V → Bool) (θ₁ θ₂ : ℝ) (e₁ e₂ : Sym2 V) :
    Commute (edgeGateSym2 z θ₁ e₁) (edgeGateSym2 z θ₂ e₂) := by
  by_cases h1 : e₁.IsDiag
  · induction e₁ using Sym2.ind with
    | _ i j =>
      have hij : i = j := by simpa [Sym2.mk_isDiag_iff] using h1
      subst hij
      simp [edgeGateSym2, Commute.one_left]
  · by_cases h2 : e₂.IsDiag
    · induction e₂ using Sym2.ind with
      | _ i j =>
        have hij : i = j := by simpa [Sym2.mk_isDiag_iff] using h2
        subst hij
        simp [edgeGateSym2, Commute.one_right]
    · rw [edgeGateSym2_eq_cos_add_I_sin z θ₁ h1, edgeGateSym2_eq_cos_add_I_sin z θ₂ h2]
      exact commute_linear_comb (edgeGenSym2_commute z e₁ e₂) _ _ _ _

/-- Product of commuting gates over any finite set of edges `S : Finset (Sym2 V)`. -/
noncomputable def prodEdgeGates (z : V → Bool) (θ : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  S.noncommProd (fun e ↦ edgeGateSym2 z (θ e) e) fun e₁ _ e₂ _ _ ↦
    edgeGateSym2_commute z (θ e₁) (θ e₂) e₁ e₂

/-- The parameterized quantum circuit unitary `U(θ) = ∏_{(i,j) ∈ E} exp(i θ_{ij} P(i) P(j))`
(Algorithm 1, `main.tex:397`). -/
noncomputable def circuitUnitary (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  prodEdgeGates z θ G.edgeFinset

/-- Output quantum state `|φ(θ)⟩ = U(θ) |z⟩` (Algorithm 1, `main.tex:398-399`). -/
noncomputable def circuitState (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  Matrix.toEuclideanLin (circuitUnitary G z θ) (Cslib.Quantum.ket z)

/-- `prodEdgeGates` over `∅` is `1`. -/
@[simp]
theorem prodEdgeGates_empty (z : V → Bool) (θ : Sym2 V → ℝ) :
    prodEdgeGates z θ ∅ = 1 :=
  Finset.noncommProd_empty _ _

/-- `prodEdgeGates` over `insert e S` (`e ∉ S`). -/
theorem prodEdgeGates_insert (z : V → Bool) (θ : Sym2 V → ℝ)
    {e : Sym2 V} {S : Finset (Sym2 V)} (he : e ∉ S) :
    prodEdgeGates z θ (insert e S) = edgeGateSym2 z (θ e) e * prodEdgeGates z θ S :=
  Finset.noncommProd_insert_of_notMem S e _ _ he

/-- `prodEdgeGates` commutes with any single gate `edgeGateSym2 z c e`. -/
theorem prodEdgeGates_commute_gate (z : V → Bool) (θ : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) (c : ℝ) (e : Sym2 V) :
    Commute (prodEdgeGates z θ S) (edgeGateSym2 z c e) := by
  induction S using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact Commute.one_left _
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha]
    exact (edgeGateSym2_commute z (θ a) c a e).mul_left ih

/-- Any two `prodEdgeGates` products commute. -/
theorem prodEdgeGates_commute (z : V → Bool) (θ₁ θ₂ : Sym2 V → ℝ)
    (S₁ S₂ : Finset (Sym2 V)) :
    Commute (prodEdgeGates z θ₁ S₁) (prodEdgeGates z θ₂ S₂) := by
  induction S₁ using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact Commute.one_left _
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ₁ ha]
    exact (prodEdgeGates_commute_gate z θ₂ S₂ (θ₁ a) a).symm.mul_left ih

/-- Conjugate transpose of `prodEdgeGates z θ S` is `prodEdgeGates z (-θ) S`. -/
theorem prodEdgeGates_conjTranspose (z : V → Bool) (θ : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    (prodEdgeGates z θ S)ᴴ = prodEdgeGates z (fun e ↦ -θ e) S := by
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha, Matrix.conjTranspose_mul, ih,
        edgeGateSym2_conjTranspose, prodEdgeGates_insert z (fun e ↦ -θ e) ha]
    exact (prodEdgeGates_commute_gate z (fun e ↦ -θ e) s (-θ a) a).eq

/-- `prodEdgeGates` is unitary: `Uᴴ * U = 1`. -/
theorem prodEdgeGates_conjTranspose_mul_self (z : V → Bool) (θ : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) :
    (prodEdgeGates z θ S)ᴴ * prodEdgeGates z θ S = 1 := by
  rw [prodEdgeGates_conjTranspose]
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z (fun e ↦ -θ e) ha, prodEdgeGates_insert z θ ha]
    calc edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e ↦ -θ e) s *
            (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s)
        = (edgeGateSym2 z (-θ a) a * edgeGateSym2 z (θ a) a) *
            (prodEdgeGates z (fun e ↦ -θ e) s * prodEdgeGates z θ s) := by
          rw [mul_assoc, ← mul_assoc (prodEdgeGates z (fun e ↦ -θ e) s),
              (prodEdgeGates_commute_gate z (fun e ↦ -θ e) s (θ a) a).eq,
              mul_assoc, ← mul_assoc]
      _ = 1 := by
          rw [edgeGateSym2_mul_add, neg_add_cancel, edgeGateSym2_zero, ih, mul_one]

/-- Expectation of an operator `Q` in `circuitState G z θ` reduces to the diagonal `(z, z)` entry
of `U(θ)ᴴ * Q * U(θ)`. -/
theorem inner_circuitState_toEuclideanLin (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) (Q : Matrix (V → Bool) (V → Bool) ℂ) :
    ⟪circuitState G z θ, Matrix.toEuclideanLin Q (circuitState G z θ)⟫_ℂ =
      ((prodEdgeGates z θ G.edgeFinset)ᴴ * Q * prodEdgeGates z θ G.edgeFinset) z z := by
  unfold circuitState circuitUnitary
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, inner_toEuclideanLin_eq_dotProduct]
  simp [dotProduct, Matrix.mulVec, Cslib.Quantum.ket_apply]

/-- The circuit output state `|φ(θ)⟩ = U(θ) |z⟩` is always a unit vector (`‖|φ(θ)⟩‖ = 1`). -/
theorem norm_circuitState (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) :
    ‖circuitState G z θ‖ = 1 := by
  have hsq : ‖circuitState G z θ‖ ^ 2 = 1 := by
    have hone (x : EuclideanSpace ℂ (V → Bool)) :
        Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ) x = x := by
      ext i
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.one_apply]
    have hinner : ⟪circuitState G z θ, circuitState G z θ⟫_ℂ = 1 := by
      have h1 : ⟪circuitState G z θ,
          Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ)
            (circuitState G z θ)⟫_ℂ = 1 := by
        rw [inner_circuitState_toEuclideanLin, Matrix.mul_one,
            prodEdgeGates_conjTranspose_mul_self]
        simp
      rwa [hone] at h1
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre := congrArg Complex.re hinner
    simpa [← Complex.ofReal_pow] using hre
  have hnn : 0 ≤ ‖circuitState G z θ‖ := norm_nonneg _
  nlinarith

/-- With zero parameters `θ = 0`, the circuit output state equals `|z⟩`. -/
theorem circuitState_zero (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → Bool) :
    circuitState G z (fun _ ↦ 0) = Cslib.Quantum.ket z := by
  unfold circuitState circuitUnitary prodEdgeGates
  have h1 : G.edgeFinset.noncommProd (fun e ↦ edgeGateSym2 z 0 e)
      (fun e₁ _ e₂ _ _ ↦ edgeGateSym2_commute z 0 0 e₁ e₂) = 1 := by
    refine (Finset.noncommProd_eq_pow_card G.edgeFinset _ _ 1
      (fun e _ ↦ edgeGateSym2_zero z e)).trans (one_pow _)
  rw [h1]
  ext x
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.one_apply]

/-- Product of commuting gates splits over a disjoint union of edge sets. -/
theorem prodEdgeGates_union (z : V → Bool) (θ : Sym2 V → ℝ)
    {S₁ S₂ : Finset (Sym2 V)} (hdisj : Disjoint S₁ S₂) :
    prodEdgeGates z θ (S₁ ∪ S₂) = prodEdgeGates z θ S₁ * prodEdgeGates z θ S₂ := by
  induction S₁ using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    have hdisj' : Disjoint s S₂ := Disjoint.mono_left (Finset.subset_insert a s) hdisj
    have ha2 : a ∉ S₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have hau : a ∉ s ∪ S₂ := by simp [ha, ha2]
    rw [Finset.insert_union, prodEdgeGates_insert z θ hau, prodEdgeGates_insert z θ ha,
        ih hdisj', mul_assoc]

/-- Master conjugation formula: if every edge generator `G_e` (`e ∈ S`) either commutes or
anticommutes with `Q`, then conjugating `Q` by `prodEdgeGates z θ S` retains only the
anticommuting edges with doubled negated angles `-2 θ_e`. -/
theorem prodEdgeGates_conjugate (z : V → Bool) (θ : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) (Q : Matrix (V → Bool) (V → Bool) ℂ)
    (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hDich : ∀ e ∈ S,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) :
    (prodEdgeGates z θ S)ᴴ * Q * prodEdgeGates z θ S =
      prodEdgeGates z (fun e ↦ -2 * θ e)
        (S.filter fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) * Q := by
  rw [prodEdgeGates_conjTranspose]
  induction S using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert a s ha ih =>
    have ha_nd : ¬ a.IsDiag := hS a (Finset.mem_insert_self a s)
    have hs_nd : ∀ e ∈ s, ¬ e.IsDiag := fun e he ↦ hS e (Finset.mem_insert_of_mem he)
    have hs_dich : ∀ e ∈ s,
        edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
        edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e) :=
      fun e he ↦ hDich e (Finset.mem_insert_of_mem he)
    have hstep := ih hs_nd hs_dich
    rw [prodEdgeGates_insert z (fun e ↦ -θ e) ha, prodEdgeGates_insert z θ ha]
    have hcomm_a :
        edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e ↦ -θ e) s * Q *
          (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s) =
        edgeGateSym2 z (-θ a) a *
          (prodEdgeGates z (fun e ↦ -θ e) s * Q * prodEdgeGates z θ s) *
          edgeGateSym2 z (θ a) a := by
      have hc := (prodEdgeGates_commute_gate z θ s (θ a) a).eq
      calc edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e ↦ -θ e) s * Q *
              (edgeGateSym2 z (θ a) a * prodEdgeGates z θ s)
          = edgeGateSym2 z (-θ a) a * prodEdgeGates z (fun e ↦ -θ e) s * Q *
              (prodEdgeGates z θ s * edgeGateSym2 z (θ a) a) := by rw [hc]
        _ = edgeGateSym2 z (-θ a) a *
              (prodEdgeGates z (fun e ↦ -θ e) s * Q * prodEdgeGates z θ s) *
              edgeGateSym2 z (θ a) a := by simp [mul_assoc]
    rw [hcomm_a, hstep]
    set S_anti := s.filter fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)
    have hcomm_anti := (prodEdgeGates_commute_gate z (fun e ↦ -2 * θ e) S_anti (-θ a) a).eq
    rw [← mul_assoc (edgeGateSym2 z (-θ a) a), ← hcomm_anti, mul_assoc, mul_assoc]
    by_cases hanti : edgeGenSym2 z a * Q = -(Q * edgeGenSym2 z a)
    · have hfilter :
          (insert a s).filter (fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
            insert a S_anti := by
        simp [Finset.filter_insert, hanti, S_anti]
      have ha_not : a ∉ S_anti := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [hfilter, prodEdgeGates_insert z (fun e ↦ -2 * θ e) ha_not]
      have hQa : Q * edgeGateSym2 z (θ a) a = edgeGateSym2 z (-θ a) a * Q := by
        rw [edgeGateSym2_eq_cos_add_I_sin z (θ a) ha_nd,
            edgeGateSym2_eq_cos_add_I_sin z (-θ a) ha_nd, Real.cos_neg, Real.sin_neg]
        have hQa_gen : Q * edgeGenSym2 z a = -(edgeGenSym2 z a * Q) := by
          rw [hanti, neg_neg]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul, hQa_gen, Complex.ofReal_neg, mul_neg, smul_neg, neg_smul, Matrix.neg_mul]
      rw [hQa, ← mul_assoc (edgeGateSym2 z (-θ a) a), edgeGateSym2_mul_add,
          show -θ a + -θ a = -2 * θ a by ring, ← mul_assoc,
          (prodEdgeGates_commute_gate z (fun e ↦ -2 * θ e) S_anti (-2 * θ a) a).eq]
    · have hcomm_Q : edgeGenSym2 z a * Q = Q * edgeGenSym2 z a :=
        (hDich a (Finset.mem_insert_self a s)).resolve_right hanti
      have hfilter :
          (insert a s).filter (fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) = S_anti := by
        simp [Finset.filter_insert, hanti, S_anti]
      rw [hfilter]
      have hQa : Q * edgeGateSym2 z (θ a) a = edgeGateSym2 z (θ a) a * Q := by
        rw [edgeGateSym2_eq_cos_add_I_sin z (θ a) ha_nd]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul, hcomm_Q]
      rw [hQa, ← mul_assoc (edgeGateSym2 z (-θ a) a), edgeGateSym2_mul_add, neg_add_cancel,
          edgeGateSym2_zero, one_mul]

/-! ### Site-Preservation and Diagonal Entry Peeling -/

/-- A single-site Pauli operator `P_i` preserves every other site `k ≠ i`. -/
theorem preservesSite_pauliAt_of_ne {k i : V} (hki : k ≠ i) (P : PauliType) :
    PreservesSite k (pauliAt i P) := by
  intro x y hxy
  rw [pauliAt_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp [hki, hxy]

/-- Every diagonal single-site `Z_i` operator preserves every site `k`. -/
theorem preservesSite_pauliAt_Z (k i : V) :
    PreservesSite k (pauliAt i .Z) := by
  intro x y hxy
  rw [pauliAt_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  by_cases hki : k = i
  · subst hki; simp [hxy]
  · simp [hki, hxy]

/-- Products of matrices preserving site `k` preserve site `k`. -/
theorem preservesSite_mul {k : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : PreservesSite k A) (hB : PreservesSite k B) : PreservesSite k (A * B) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hxw : x k = w k
  · have hwy : w k ≠ y k := hxw ▸ hxy
    simp [hB w y hwy]
  · simp [hA x w hxw]

/-- An edge generator `edgeGen z i j` preserves every site `m` distinct from `i` and `j`. -/
theorem preservesSite_edgeGen {m i j : V} (z : V → Bool) (hmi : m ≠ i) (hmj : m ≠ j) :
    PreservesSite m (edgeGen z i j) :=
  preservesSite_mul (preservesSite_pauliAt_of_ne hmi _) (preservesSite_pauliAt_of_ne hmj _)

/-- An edge gate on an edge `e` not containing `k` preserves site `k`. -/
theorem preservesSite_edgeGateSym2 {k : V} (z : V → Bool) (c : ℝ) {e : Sym2 V}
    (hk : k ∉ e) : PreservesSite k (edgeGateSym2 z c e) := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; simp [edgeGateSym2, preservesSite_one]
    · have hku : k ≠ u := fun h ↦ hk (by simp [h])
      have hkv : k ≠ v := fun h ↦ hk (by simp [h])
      have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
      rw [edgeGateSym2_eq_cos_add_I_sin z c hnd, edgeGenSym2_mk z huv]
      exact preservesSite_add (preservesSite_smul _ (preservesSite_one k))
        (preservesSite_smul _ (preservesSite_mul
          (preservesSite_pauliAt_of_ne hku _) (preservesSite_pauliAt_of_ne hkv _)))

/-- A product of edge gates on edges not containing `k` preserves site `k`. -/
theorem preservesSite_prodEdgeGates {k : V} (z : V → Bool) (θ : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) (hk : ∀ e ∈ S, k ∉ e) :
    PreservesSite k (prodEdgeGates z θ S) := by
  induction S using Finset.induction with
  | empty => rw [prodEdgeGates_empty]; exact preservesSite_one k
  | insert a s ha ih =>
    rw [prodEdgeGates_insert z θ ha]
    exact preservesSite_mul
      (preservesSite_edgeGateSym2 z (θ a) (hk a (Finset.mem_insert_self a s)))
      (ih fun e he ↦ hk e (Finset.mem_insert_of_mem he))

/-- If `M` preserves site `k`, then `(edgeGen z i k * M) z z = 0` whenever `i ≠ k`
(because `edgePauli z k ∈ {X, Y}` flips bit `k`). -/
theorem edgeGen_mul_apply_diag_eq_zero {k i : V} (hik : i ≠ k)
    (z : V → Bool) {M : Matrix (V → Bool) (V → Bool) ℂ} (hM : PreservesSite k M) :
    (edgeGen z i k * M) z z = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y k = z k
  · have hzero : edgeGen z i k z y = 0 := by
      rw [edgeGen_eq_tensorOp z hik, tensorOp_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [hy]
      rcases edgePauli_eq_X_or_Y z k with h | h <;> rw [h] <;> cases z k <;> simp
    simp [hzero]
  · simp [hM y z hy]

/-- Site-peeling lemma for a single gate: if `M` preserves site `k` and `i ≠ k`, then
`(edgeGateSym2 z c s(i, k) * M) z z = cos c * M z z`. -/
theorem edgeGate_mul_apply_diag {k i : V} (hik : i ≠ k) (z : V → Bool) (c : ℝ)
    {M : Matrix (V → Bool) (V → Bool) ℂ} (hM : PreservesSite k M) :
    (edgeGateSym2 z c s(i, k) * M) z z = (Real.cos c : ℂ) * M z z := by
  have hnd : ¬ (s(i, k) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hik
  rw [edgeGateSym2_eq_cos_add_I_sin z c hnd, edgeGenSym2_mk z hik, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    edgeGen_mul_apply_diag_eq_zero hik z hM, mul_zero, add_zero]

/-- Iterated site-peeling over a star of edges `{s(i, k) | k ∈ T}` (`i ∉ T`) acting on a matrix
`M` that preserves every site `k ∈ T`. -/
theorem prodEdgeGates_star_mul_apply_diag (z : V → Bool) (θ : Sym2 V → ℝ)
    (i : V) (T : Finset V) (hi : i ∉ T) {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : ∀ k ∈ T, PreservesSite k M) :
    (prodEdgeGates z θ (T.image fun k ↦ s(i, k)) * M) z z =
      (∏ k ∈ T, (Real.cos (θ s(i, k)) : ℂ)) * M z z := by
  induction T using Finset.induction with
  | empty => simp [prodEdgeGates_empty]
  | insert k s hk ih =>
    have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    have hnotmem : s(i, k) ∉ s.image (fun m ↦ s(i, m)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmi⟩
      · exact hk (hmk ▸ hm)
      · exact his (hmi ▸ hm)
    rw [Finset.image_insert, prodEdgeGates_insert z θ hnotmem, mul_assoc,
        Finset.prod_insert hk, mul_assoc]
    have hpres_k : PreservesSite k (prodEdgeGates z θ (s.image fun m ↦ s(i, m)) * M) := by
      refine preservesSite_mul ?_ (hM k (Finset.mem_insert_self k s))
      refine preservesSite_prodEdgeGates z θ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hik.symm, fun h ↦ hk (h ▸ hm)⟩
    rw [edgeGate_mul_apply_diag hik z (θ s(i, k)) hpres_k,
        ih his (fun m hm ↦ hM m (Finset.mem_insert_of_mem hm))]

end CircuitGates

end Papers.arxiv_2209_00789
