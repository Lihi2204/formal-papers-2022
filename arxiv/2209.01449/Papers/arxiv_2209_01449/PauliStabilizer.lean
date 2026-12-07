module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v2), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01449.LinearZMod
public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Pauli Operators and Clifford Group over `ZMod d`

This module formalizes Section 2.3 of
"Counting stabiliser codes for arbitrary dimension" (`arXiv:2209.01449v2`) under standard Lean
axioms:

- **Section 2.3**: Single-qudit and `n`-qudit Weyl–Heisenberg / generalized Pauli operators over
  `ZMod d` for all `d ≥ 2` (odd `d` with `χ = ω` and even `d` with `χ = ζ`), product and
  symplectic commutation laws (Eqs. (303)–(339)), the Pauli group center `⟨χ I⟩` (Eq. (354)),
  and the Clifford-to-symplectic homomorphism (`cliffordToSymplectic`, Eqs. (358)–(363)).
-/

public section

namespace Papers.arxiv_2209_01449

open Matrix Complex

/-! ### 1. Phase Space and Symplectic Matrix Conventions -/

/-- Paper symplectic form `Λ = fromBlocks 0 1 (-1) 0` on `Fin n ⊕ Fin n`. -/
def paperLambda (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem paperLambda_def (n : ℕ) (R : Type*) [CommRing R] :
    paperLambda n R = Matrix.fromBlocks 0 1 (-1) 0 := by rfl

theorem paperLambda_eq_neg_J (n : ℕ) (R : Type*) [CommRing R] :
    paperLambda n R = -Matrix.J (Fin n) R := by
  rw [paperLambda_def, Matrix.J, Matrix.fromBlocks_neg]; simp

theorem mem_symplecticGroup_iff_paperLambda {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    M ∈ Matrix.symplecticGroup (Fin n) R ↔ Mᵀ * paperLambda n R * M = paperLambda n R := by
  rw [SymplecticGroup.mem_iff', paperLambda_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

theorem mem_symplecticGroup_iff_mul_paperLambda {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    M ∈ Matrix.symplecticGroup (Fin n) R ↔ M * paperLambda n R * Mᵀ = paperLambda n R := by
  rw [SymplecticGroup.mem_iff, paperLambda_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

@[simp] theorem paperLambda_transpose (n : ℕ) (R : Type*) [CommRing R] :
    (paperLambda n R)ᵀ = -paperLambda n R := by
  rw [paperLambda_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

@[simp] theorem paperLambda_sq (n : ℕ) (R : Type*) [CommRing R] :
    paperLambda n R * paperLambda n R = -1 := by
  rw [paperLambda_eq_neg_J, neg_mul_neg, Matrix.J_squared]

@[simp] theorem paperLambda_mulVec_inl {n : ℕ} {R : Type*} [CommRing R]
    (x : (Fin n ⊕ Fin n) → R) (i : Fin n) :
    (paperLambda n R *ᵥ x) (Sum.inl i) = x (Sum.inr i) := by
  simp [paperLambda_def, Matrix.mulVec_eq_sum, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.one_apply]

@[simp] theorem paperLambda_mulVec_inr {n : ℕ} {R : Type*} [CommRing R]
    (x : (Fin n ⊕ Fin n) → R) (i : Fin n) :
    (paperLambda n R *ᵥ x) (Sum.inr i) = -x (Sum.inl i) := by
  simp [paperLambda_def, Matrix.mulVec_eq_sum, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- Upper-triangular phase-product matrix `U = fromBlocks 0 0 1 0` from Eq. (330). -/
def phaseUpperMat (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 0 1 0

theorem phaseUpperMat_def (n : ℕ) (R : Type*) [CommRing R] :
    phaseUpperMat n R = Matrix.fromBlocks 0 0 1 0 := by rfl

@[simp] theorem dotProduct_phaseUpperMat_mulVec {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) :
    a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b) = (a ∘ Sum.inr) ⬝ᵥ (b ∘ Sum.inl) := by
  simp [phaseUpperMat_def, Matrix.mulVec_eq_sum, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]

/-- Canonical symplectic pairing `a ⬝ᵥ (paperLambda n (ZMod d) *ᵥ b)` on phase space. -/
def sympPair {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) : ZMod d :=
  a ⬝ᵥ (paperLambda n (ZMod d) *ᵥ b)

theorem sympPair_def {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a b = a ⬝ᵥ (paperLambda n (ZMod d) *ᵥ b) := by rfl

theorem sympPair_eq {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a b = (a ∘ Sum.inl) ⬝ᵥ (b ∘ Sum.inr) - (a ∘ Sum.inr) ⬝ᵥ (b ∘ Sum.inl) := by
  simp [sympPair_def, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_neg]

@[simp] theorem sympPair_self {d n : ℕ} (a : (Fin n ⊕ Fin n) → ZMod d) : sympPair a a = 0 := by
  rw [sympPair_eq, dotProduct_comm (a ∘ Sum.inr) (a ∘ Sum.inl), sub_self]

theorem sympPair_antisymm {d n : ℕ} (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a b = -sympPair b a := by
  rw [sympPair_eq, sympPair_eq, dotProduct_comm (b ∘ Sum.inl), dotProduct_comm (b ∘ Sum.inr)]
  ring

@[simp] theorem sympPair_zero_left {d n : ℕ} (b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (0 : (Fin n ⊕ Fin n) → ZMod d) b = 0 := by simp [sympPair_def]

@[simp] theorem sympPair_zero_right {d n : ℕ} (a : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (0 : (Fin n ⊕ Fin n) → ZMod d) = 0 := by simp [sympPair_def]

theorem sympPair_add_left {d n : ℕ} (a₁ a₂ b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (a₁ + a₂) b = sympPair a₁ b + sympPair a₂ b := by
  simp [sympPair_def, add_dotProduct]

theorem sympPair_add_right {d n : ℕ} (a b₁ b₂ : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (b₁ + b₂) = sympPair a b₁ + sympPair a b₂ := by
  simp [sympPair_def, Matrix.mulVec_add, dotProduct_add]

theorem sympPair_smul_left {d n : ℕ} (c : ZMod d) (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (c • a) b = c * sympPair a b := by simp [sympPair_def]

theorem sympPair_smul_right {d n : ℕ} (c : ZMod d) (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (c • b) = c * sympPair a b := by simp [sympPair_def, Matrix.mulVec_smul]

theorem sympPair_sub_left {d n : ℕ} (a₁ a₂ b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (a₁ - a₂) b = sympPair a₁ b - sympPair a₂ b := by
  simp [sympPair_def, sub_dotProduct]

theorem sympPair_sub_right {d n : ℕ} (a b₁ b₂ : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair a (b₁ - b₂) = sympPair a b₁ - sympPair a b₂ := by
  simp [sympPair_def, Matrix.mulVec_sub, dotProduct_sub]

theorem sympPair_nondegenerate {d n : ℕ} {a : (Fin n ⊕ Fin n) → ZMod d}
    (h : ∀ b, sympPair a b = 0) : a = 0 := by
  ext x
  rcases x with i | i
  · have hi := h (Sum.elim 0 (Pi.single i 1))
    simp only [sympPair_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero,
      dotProduct_single, mul_one, sub_zero] at hi
    exact hi
  · have hi := h (Sum.elim (Pi.single i 1) 0)
    simp only [sympPair_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero,
      dotProduct_single, mul_one, zero_sub, neg_eq_zero] at hi
    exact hi

/-! ### 2. Single-Qudit and `n`-Qudit Generalized Pauli Operators (Sec. 2.3) -/

/-- Primitive `d`-th root of unity `ω = exp(2πi / d)`. -/
noncomputable def omegaPhase (d : ℕ) : ℂ := WeylHeisenberg.rootOfUnity (1 : ZMod d)
theorem omegaPhase_def (d : ℕ) : omegaPhase d = WeylHeisenberg.rootOfUnity (1 : ZMod d) := by rfl

/-- Half-step phase `ζ = exp(πi / d) = rootOfUnity (1 : ZMod (2 * d))`. -/
noncomputable def zetaPhase (d : ℕ) : ℂ := WeylHeisenberg.rootOfUnity (1 : ZMod (2 * d))
theorem zetaPhase_def (d : ℕ) :
    zetaPhase d = WeylHeisenberg.rootOfUnity (1 : ZMod (2 * d)) := by rfl

/-- Paper central phase `χ(d)`: `ω` for odd `d` and `ζ` for even `d`. -/
noncomputable def chiPhase (d : ℕ) : ℂ := if Odd d then omegaPhase d else zetaPhase d
theorem chiPhase_def (d : ℕ) :
    chiPhase d = if Odd d then omegaPhase d else zetaPhase d := by rfl

/-- Order of `χ(d)`: `d` for odd `d` and `2 * d` for even `d`. -/
def chiPhaseOrder (d : ℕ) : ℕ := if Odd d then d else 2 * d
theorem chiPhaseOrder_def (d : ℕ) : chiPhaseOrder d = if Odd d then d else 2 * d := by rfl

instance instNeZeroChiPhaseOrder (d : ℕ) [NeZero d] : NeZero (chiPhaseOrder d) := by
  rw [chiPhaseOrder_def]; split_ifs
  · exact inferInstance
  · exact ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩

@[simp] theorem omegaPhase_pow_val {d : ℕ} [NeZero d] (a : ZMod d) :
    omegaPhase d ^ a.val = WeylHeisenberg.rootOfUnity a := by
  rw [omegaPhase_def, WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]

theorem omegaPhase_pow_nat {d : ℕ} [NeZero d] (k : ℕ) :
    omegaPhase d ^ k = WeylHeisenberg.rootOfUnity (k : ZMod d) := by
  rw [omegaPhase_def, WeylHeisenberg.rootOfUnity_pow, mul_one]

@[simp] theorem omegaPhase_pow_self (d : ℕ) [NeZero d] : omegaPhase d ^ d = 1 := by
  rw [omegaPhase_pow_nat, ZMod.natCast_self, WeylHeisenberg.rootOfUnity_zero]

@[simp] theorem zetaPhase_pow_nat {d : ℕ} [NeZero d] (k : ℕ) :
    zetaPhase d ^ k = WeylHeisenberg.rootOfUnity (k : ZMod (2 * d)) := by
  have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  rw [zetaPhase_def, WeylHeisenberg.rootOfUnity_pow, mul_one]

theorem zetaPhase_sq (d : ℕ) [NeZero d] : zetaPhase d ^ 2 = omegaPhase d := by
  have hdpos : 0 < d := NeZero.pos d
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h2d : ((2 * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (NeZero.ne d))
  rcases eq_or_ne d 1 with rfl | hd1
  · have : NeZero (2 * 1) := ⟨by decide⟩
    have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [zetaPhase_pow_nat, show ((2 : ℕ) : ZMod (2 * 1)) = 0 by decide,
      WeylHeisenberg.rootOfUnity_zero, omegaPhase_def, h1, WeylHeisenberg.rootOfUnity_zero]
  · have : Fact (1 < d) := ⟨by omega⟩; have : Fact (1 < 2 * d) := ⟨by omega⟩
    rw [zetaPhase_def, omegaPhase_def, WeylHeisenberg.rootOfUnity_def,
      WeylHeisenberg.rootOfUnity_def, ZMod.val_one, ZMod.val_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hd, h2d]

theorem zetaPhase_pow_self (d : ℕ) [NeZero d] : zetaPhase d ^ d = -1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have : Fact (1 < 2 * d) := ⟨by have := NeZero.pos d; omega⟩
  rw [zetaPhase_def, WeylHeisenberg.rootOfUnity_def, ZMod.val_one, ← Complex.exp_nat_mul]
  rw [show (d : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 * d : ℕ) : ℂ)) =
      Real.pi * Complex.I by push_cast; field_simp [hd], Complex.exp_pi_mul_I]

theorem zetaPhase_pow_two_mul_val {d : ℕ} [NeZero d] (a : ZMod d) :
    zetaPhase d ^ (2 * a.val) = WeylHeisenberg.rootOfUnity a := by
  rw [pow_mul, zetaPhase_sq, omegaPhase_pow_val]

theorem chiPhase_eq_rootOfUnity (d : ℕ) :
    chiPhase d = WeylHeisenberg.rootOfUnity (1 : ZMod (chiPhaseOrder d)) := by
  have hcongr : ∀ {m n : ℕ}, m = n →
      WeylHeisenberg.rootOfUnity (1 : ZMod m) = WeylHeisenberg.rootOfUnity (1 : ZMod n) := by
    rintro m _ rfl; rfl
  by_cases hd : Odd d
  · rw [chiPhase_def, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), omegaPhase_def]
    exact hcongr (by rw [chiPhaseOrder_def, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)])
  · rw [chiPhase_def, ite_eq_right_iff.mpr (fun h ↦ (hd h).elim), zetaPhase_def]
    exact hcongr (by rw [chiPhaseOrder_def, ite_eq_right_iff.mpr (fun h ↦ (hd h).elim)])

theorem chiPhase_pow_nat {d : ℕ} [NeZero d] (k : ℕ) :
    chiPhase d ^ k = WeylHeisenberg.rootOfUnity (k : ZMod (chiPhaseOrder d)) := by
  rw [chiPhase_eq_rootOfUnity, WeylHeisenberg.rootOfUnity_pow, mul_one]

@[simp] theorem chiPhase_pow_chiPhaseOrder (d : ℕ) [NeZero d] :
    chiPhase d ^ chiPhaseOrder d = 1 := by
  rw [chiPhase_pow_nat, ZMod.natCast_self, WeylHeisenberg.rootOfUnity_zero]

theorem chiPhase_ne_zero (d : ℕ) : chiPhase d ≠ 0 := by
  rw [chiPhase_eq_rootOfUnity, WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _

theorem omegaPhase_eq_chiPhase_pow (d : ℕ) [NeZero d] :
    omegaPhase d = chiPhase d ^ (if Odd d then 1 else 2) := by
  rw [chiPhase_def]; split_ifs
  · simp
  · exact (zetaPhase_sq d).symm

theorem star_chiPhase (d : ℕ) [NeZero d] :
    star (chiPhase d) = chiPhase d ^ (chiPhaseOrder d - 1) := by
  rw [chiPhase_pow_nat, chiPhase_eq_rootOfUnity, WeylHeisenberg.rootOfUnity_star]
  congr 1; have hpos : 1 ≤ chiPhaseOrder d := Nat.pos_of_ne_zero (NeZero.ne (chiPhaseOrder d))
  rw [show (-1 : ZMod (chiPhaseOrder d)) = ((chiPhaseOrder d - 1 : ℕ) : ZMod (chiPhaseOrder d))
    by rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]]

theorem omegaPhase_four : omegaPhase 4 = Complex.I := by
  rw [omegaPhase_def, WeylHeisenberg.rootOfUnity_def,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ZMod 4).val : ℂ) / (4 : ℕ) =
      (Real.pi / 2 : ℝ) * Complex.I by rw [show (1 : ZMod 4).val = 1 by decide]; push_cast; ring,
    Complex.exp_mul_I]
  simp

private lemma rootOfUnity_tri_self {d : ℕ} [NeZero d] (c : ZMod d) :
    WeylHeisenberg.rootOfUnity (((d * (d - 1) / 2 : ℕ) : ZMod d) * c) =
      if Odd d then 1 else (-1 : ℂ) ^ c.val := by
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    have hdiv : ((d * (d - 1) / 2 : ℕ) : ZMod d) = 0 := by
      rw [show d - 1 = 2 * m by omega, show d * (2 * m) = 2 * (d * m) by ring,
        Nat.mul_div_right _ two_pos]
      push_cast; simp
    rw [hdiv, zero_mul, WeylHeisenberg.rootOfUnity_zero]
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hd
    have htri : d * (d - 1) / 2 = m * (d - 1) := by
      rw [show d = 2 * m by omega, show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring,
        Nat.mul_div_right _ two_pos]
    have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
    have hdpos : 0 < d := NeZero.pos d
    obtain ⟨t, ht⟩ : ∃ t, d - 1 = 2 * t + 1 := ⟨m - 1, by omega⟩
    rw [htri, ← zetaPhase_pow_two_mul_val, zetaPhase_pow_nat, ← zetaPhase_pow_self d, ← pow_mul,
      zetaPhase_pow_nat]
    congr 1
    have hmc : (((m * (d - 1) : ℕ) : ZMod d) * c) = ((m * (d - 1) * c.val : ℕ) : ZMod d) := by
      rw [Nat.cast_mul (m * (d - 1)) c.val, ZMod.natCast_zmod_val]
    have hmod : ((((m * (d - 1) : ℕ) : ZMod d) * c).val : ℕ) = (m * (d - 1) * c.val) % d := by
      rw [hmc, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod (m * (d - 1) * c.val) d
    have heq : 2 * (m * (d - 1) * c.val) =
        2 * d * ((m * (d - 1) * c.val) / d) + 2 * ((m * (d - 1) * c.val) % d) := by
      calc 2 * (m * (d - 1) * c.val)
          = 2 * (d * ((m * (d - 1) * c.val) / d) + (m * (d - 1) * c.val) % d) := by rw [hdiv]
        _ = 2 * d * ((m * (d - 1) * c.val) / d) + 2 * ((m * (d - 1) * c.val) % d) := by ring
    have h2d : 2 * (m * (d - 1) * c.val) = d * c.val + 2 * d * (t * c.val) := by
      calc 2 * (m * (d - 1) * c.val) = (2 * m) * (d - 1) * c.val := by ring
        _ = d * (d - 1) * c.val := by rw [show 2 * m = d by omega]
        _ = d * (2 * t + 1) * c.val := by rw [ht]
        _ = d * c.val + 2 * d * (t * c.val) := by ring
    have hcast : ((2 * ((m * (d - 1) * c.val) % d) : ℕ) : ZMod (2 * d)) =
        ((d * c.val : ℕ) : ZMod (2 * d)) := by
      have h1 : ((2 * d * ((m * (d - 1) * c.val) / d) +
          2 * ((m * (d - 1) * c.val) % d) : ℕ) : ZMod (2 * d)) =
          ((d * c.val + 2 * d * (t * c.val) : ℕ) : ZMod (2 * d)) := by rw [← heq, h2d]
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h1
    rw [hmod, hcast]

/-! #### Single-qudit generalized Pauli operators (Eqs. (296)–(314)) -/

/-- Single-qudit shift operator `X |j⟩ = |j + 1⟩`. -/
def singleX (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ := Matrix.quditShift d
/-- Single-qudit phase operator `Z |j⟩ = ω^j |j⟩`. -/
noncomputable def singleZ (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ := Matrix.quditPhase d
theorem singleX_def (d : ℕ) : singleX d = Matrix.quditShift d := by rfl
theorem singleZ_def (d : ℕ) : singleZ d = Matrix.quditPhase d := by rfl
@[simp] theorem singleX_apply (d : ℕ) (y x : ZMod d) :
    singleX d y x = if y = x + 1 then 1 else 0 := by
  rw [singleX_def, Matrix.quditShift_apply]
@[simp] theorem singleZ_apply (d : ℕ) (y x : ZMod d) :
    singleZ d y x = if y = x then WeylHeisenberg.rootOfUnity x else 0 := by
  rw [singleZ_def, Matrix.quditPhase_apply]

theorem singleX_mulVec_single (d : ℕ) [NeZero d] (j : ZMod d) :
    singleX d *ᵥ Pi.single j 1 = Pi.single (j + 1) (1 : ℂ) := by
  ext y; simp [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]

theorem singleZ_mulVec_single (d : ℕ) [NeZero d] (j : ZMod d) :
    singleZ d *ᵥ Pi.single j 1 = omegaPhase d ^ j.val • Pi.single j (1 : ℂ) := by
  ext y
  rw [Matrix.mulVec_single]
  simp [singleZ_apply, Pi.single_apply, omegaPhase_pow_val]

/-- Eq. (303): Single-qudit Weyl commutation relation `Z * X = ω • (X * Z)`. -/
theorem singleZ_mul_singleX (d : ℕ) [NeZero d] :
    singleZ d * singleX d = omegaPhase d • (singleX d * singleZ d) := by
  rw [singleZ_def, singleX_def, ← Matrix.weylHeisenberg_zero_one,
    ← Matrix.weylHeisenberg_one_zero, Matrix.weylHeisenberg_mul_comm,
    mul_one, zero_mul, sub_zero, omegaPhase_def]

/-- Eq. (309): Composition law for single-qudit Pauli operators (odd-`d` phase). -/
theorem singleQudit_comp_odd {d : ℕ} [NeZero d] (j j' a b a' b' : ZMod d) :
    ((omegaPhase d ^ j.val) • Matrix.weylHeisenberg a b) *
      ((omegaPhase d ^ j'.val) • Matrix.weylHeisenberg a' b') =
      (omegaPhase d ^ (j + j' + a' * b).val) • Matrix.weylHeisenberg (a + a') (b + b') := by
  rw [smul_mul_smul_comm, Matrix.weylHeisenberg_mul, smul_smul, omegaPhase_pow_val,
    omegaPhase_pow_val, omegaPhase_pow_val, ← WeylHeisenberg.rootOfUnity_add,
    ← WeylHeisenberg.rootOfUnity_add]

/-- Eq. (313): Composition law for single-qudit Pauli operators (even-`d` `ζ` phase). -/
theorem singleQudit_comp_even {d : ℕ} [NeZero d] (j j' : ZMod (2 * d)) (a b a' b' : ZMod d) :
    ((zetaPhase d ^ j.val) • Matrix.weylHeisenberg a b) *
      ((zetaPhase d ^ j'.val) • Matrix.weylHeisenberg a' b') =
      (zetaPhase d ^ (j + j' + ((2 * (a' * b).val : ℕ) : ZMod (2 * d))).val) •
        Matrix.weylHeisenberg (a + a') (b + b') := by
  have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  rw [smul_mul_smul_comm, Matrix.weylHeisenberg_mul, smul_smul,
    ← zetaPhase_pow_two_mul_val (a' * b), ← pow_add, ← pow_add, zetaPhase_pow_nat,
    zetaPhase_pow_nat]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

theorem weylHeisenberg_pow {d : ℕ} [NeZero d] (a b : ZMod d) (k : ℕ) :
    Matrix.weylHeisenberg a b ^ k =
      WeylHeisenberg.rootOfUnity (((k * (k - 1) / 2 : ℕ) : ZMod d) * (a * b)) •
        Matrix.weylHeisenberg ((k : ZMod d) * a) ((k : ZMod d) * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.weylHeisenberg_mul, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ two_pos]
        simp [Nat.add_comm]
    congr 2
    · rw [Nat.add_sub_cancel, htri]; push_cast; ring
    · push_cast; ring
    · push_cast; ring

/-- Single-qudit Pauli group `𝒫₁(d) ≤ U(d)`: `⟨X, Z⟩` for odd `d`, `⟨ζI, X, Z⟩` for even `d`. -/
noncomputable def singlePauliGroup (d : ℕ) [NeZero d] :
    Subgroup (Matrix.unitaryGroup (ZMod d) ℂ) :=
  let uX : Matrix.unitaryGroup (ZMod d) ℂ :=
    ⟨singleX d, by simpa [singleX_def, ← Matrix.weylHeisenberg_one_zero] using
      Matrix.weylHeisenberg_mem_unitaryGroup (1 : ZMod d) 0⟩
  let uZ : Matrix.unitaryGroup (ZMod d) ℂ :=
    ⟨singleZ d, by simpa [singleZ_def, ← Matrix.weylHeisenberg_zero_one] using
      Matrix.weylHeisenberg_mem_unitaryGroup (0 : ZMod d) 1⟩
  let uZeta : Matrix.unitaryGroup (ZMod d) ℂ :=
    ⟨zetaPhase d • 1, by
      have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
      rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
        zetaPhase_def, WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add,
        add_neg_cancel, WeylHeisenberg.rootOfUnity_zero, one_smul]⟩
  if Odd d then Subgroup.closure {uX, uZ} else Subgroup.closure {uZeta, uX, uZ}

theorem singlePauliGroup_pow_self_odd {d : ℕ} [NeZero d] (hd : Odd d)
    {U : Matrix.unitaryGroup (ZMod d) ℂ} (hU : U ∈ singlePauliGroup d) : U ^ d = 1 := by
  let S : Subgroup (Matrix.unitaryGroup (ZMod d) ℂ) :=
    { carrier := {V | ∃ j a b : ZMod d, V.1 = (omegaPhase d ^ j.val) • Matrix.weylHeisenberg a b}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by rintro _ _ ⟨j, a, b, h1⟩ ⟨j', a', b', h2⟩; exact ⟨_, _, _, by
        rw [Submonoid.coe_mul, h1, h2, singleQudit_comp_odd]⟩
      inv_mem' := by
        rintro V ⟨j, a, b, h⟩
        refine ⟨-j + a * b, -a, -b, ?_⟩
        rw [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, h, conjTranspose_smul,
          Matrix.weylHeisenberg_conjTranspose, smul_smul, show star (omegaPhase d ^ j.val) =
          star (WeylHeisenberg.rootOfUnity j) by rw [omegaPhase_pow_val],
          WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, omegaPhase_pow_val] }
  have hle : singlePauliGroup d ≤ S := by
    rw [singlePauliGroup, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), Subgroup.closure_le]
    rintro V (rfl | rfl)
    · exact ⟨0, 1, 0, by simp [singleX_def, Matrix.weylHeisenberg_one_zero]⟩
    · exact ⟨0, 0, 1, by simp [singleZ_def, Matrix.weylHeisenberg_zero_one]⟩
  obtain ⟨j, a, b, hmat⟩ := hle hU
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, hmat, smul_pow, ← pow_mul, mul_comm j.val d, pow_mul,
    omegaPhase_pow_self, one_pow, one_smul, weylHeisenberg_pow, ZMod.natCast_self, zero_mul,
    zero_mul, Matrix.weylHeisenberg_zero_zero, rootOfUnity_tri_self,
    ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), one_smul]
  rfl

theorem singlePauliGroup_even_exists_zeta_pow_self {d : ℕ} [NeZero d] (hd : Even d)
    {U : Matrix.unitaryGroup (ZMod d) ℂ} (hU : U ∈ singlePauliGroup d) :
    ∃ r : Fin 2, (((zetaPhase d ^ r.val • (1 : Matrix (ZMod d) (ZMod d) ℂ)) * U.1) ^ d = 1) := by
  let S : Subgroup (Matrix.unitaryGroup (ZMod d) ℂ) :=
    { carrier := {V | ∃ (j : ZMod (2 * d)) (a b : ZMod d),
        V.1 = (zetaPhase d ^ j.val) • Matrix.weylHeisenberg a b}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by rintro _ _ ⟨j, a, b, h1⟩ ⟨j', a', b', h2⟩; exact ⟨_, _, _, by
        rw [Submonoid.coe_mul, h1, h2, singleQudit_comp_even]⟩
      inv_mem' := by
        rintro V ⟨j, a, b, h⟩
        have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
        refine ⟨-j + ((2 * (a * b).val : ℕ) : ZMod (2 * d)), -a, -b, ?_⟩
        rw [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, h, conjTranspose_smul,
          Matrix.weylHeisenberg_conjTranspose, smul_smul,
          show star (zetaPhase d ^ j.val) = star (WeylHeisenberg.rootOfUnity j) by
            rw [zetaPhase_pow_nat, ZMod.natCast_zmod_val],
          WeylHeisenberg.rootOfUnity_star, ← zetaPhase_pow_two_mul_val (a * b), zetaPhase_pow_nat,
          ← WeylHeisenberg.rootOfUnity_add, zetaPhase_pow_nat, ZMod.natCast_zmod_val] }
  have hle : singlePauliGroup d ≤ S := by
    rw [singlePauliGroup, ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr h hd).elim),
      Subgroup.closure_le]
    have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩
    have : Fact (1 < 2 * d) := ⟨by have := NeZero.pos d; omega⟩
    rintro V (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by rw [ZMod.val_one, pow_one, Matrix.weylHeisenberg_zero_zero]⟩
    · exact ⟨0, 1, 0, by simp [singleX_def, Matrix.weylHeisenberg_one_zero]⟩
    · exact ⟨0, 0, 1, by simp [singleZ_def, Matrix.weylHeisenberg_zero_one]⟩
  obtain ⟨j, a, b, hmat⟩ := hle hU
  refine ⟨⟨(j.val + (a * b).val) % 2, Nat.mod_lt _ two_pos⟩, ?_⟩
  rw [hmat, smul_mul_smul_comm, Matrix.one_mul, smul_pow, ← pow_add, ← pow_mul, mul_comm _ d,
    pow_mul, zetaPhase_pow_self, weylHeisenberg_pow, ZMod.natCast_self, zero_mul, zero_mul,
    Matrix.weylHeisenberg_zero_zero, rootOfUnity_tri_self,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr h hd).elim), smul_smul, ← pow_add]
  have hev : Even ((j.val + (a * b).val) % 2 + j.val + (a * b).val) := by rw [Nat.even_iff]; omega
  rw [hev.neg_one_pow, one_smul]

/-! #### `n`-qudit Weyl–Heisenberg operators, Pauli group, center, and Clifford group -/

/-- `n`-qudit generalized Pauli operator `⨂ i, weylHeisenberg (u i) (v i)`. -/
noncomputable def pauliWeyl (d n : ℕ) [NeZero d] (u v : Fin n → ZMod d) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (u i) (v i)

theorem pauliWeyl_def (d n : ℕ) [NeZero d] (u v : Fin n → ZMod d) :
    pauliWeyl d n u v = Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (u i) (v i) := by rfl

@[simp] theorem pauliWeyl_apply {d n : ℕ} [NeZero d] (u v y x : Fin n → ZMod d) :
    pauliWeyl d n u v y x = if y = x + u then WeylHeisenberg.rootOfUnity (v ⬝ᵥ x) else 0 := by
  rw [pauliWeyl_def, Matrix.piKronecker_apply]
  by_cases hy : y = x + u
  · subst hy; simp [WeylHeisenberg.rootOfUnity_prod]; rfl
  · simp only [hy, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Matrix.weylHeisenberg_apply, show y i ≠ x i + u i from hi])

@[simp] theorem pauliWeyl_zero_zero {d n : ℕ} [NeZero d] : pauliWeyl d n 0 0 = 1 := by
  simp [pauliWeyl_def]

private lemma piKronecker_smul {ι R : Type*} [Fintype ι] [CommSemiring R] {α : ι → Type*}
    (c : ι → R) (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

theorem pauliWeyl_mul {d n : ℕ} [NeZero d] (u v u' v' : Fin n → ZMod d) :
    pauliWeyl d n u v * pauliWeyl d n u' v' =
      WeylHeisenberg.rootOfUnity (v ⬝ᵥ u') • pauliWeyl d n (u + u') (v + v') := by
  rw [pauliWeyl_def, pauliWeyl_def, Matrix.piKronecker_mul]
  simp_rw [Matrix.weylHeisenberg_mul]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, ← pauliWeyl_def]
  congr 2; exact dotProduct_comm u' v

theorem pauliWeyl_conjTranspose {d n : ℕ} [NeZero d] (u v : Fin n → ZMod d) :
    (pauliWeyl d n u v)ᴴ = WeylHeisenberg.rootOfUnity (u ⬝ᵥ v) • pauliWeyl d n (-u) (-v) := by
  rw [pauliWeyl_def, Matrix.piKronecker_conjTranspose]
  simp_rw [Matrix.weylHeisenberg_conjTranspose]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, ← pauliWeyl_def]; rfl

@[simp] theorem pauliWeyl_conjTranspose_mul_self {d n : ℕ} [NeZero d] (u v : Fin n → ZMod d) :
    (pauliWeyl d n u v)ᴴ * pauliWeyl d n u v = 1 := by
  rw [pauliWeyl_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]; simp

@[simp] theorem pauliWeyl_mul_conjTranspose_self {d n : ℕ} [NeZero d] (u v : Fin n → ZMod d) :
    pauliWeyl d n u v * (pauliWeyl d n u v)ᴴ = 1 := by
  rw [pauliWeyl_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]; simp

theorem pauliWeyl_mem_unitaryGroup {d n : ℕ} [NeZero d] (u v : Fin n → ZMod d) :
    pauliWeyl d n u v ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, pauliWeyl_mul_conjTranspose_self])

theorem trace_pauliWeyl {d n : ℕ} [NeZero d] (u v : Fin n → ZMod d) :
    (pauliWeyl d n u v).trace = if u = 0 ∧ v = 0 then ((d ^ n : ℕ) : ℂ) else 0 := by
  rw [pauliWeyl_def, Matrix.trace_piKronecker]; simp_rw [Matrix.trace_weylHeisenberg]
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩; simp [Finset.prod_const]
  · simp only [huv, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.mp (fun (h : ∀ j, u j = 0 ∧ v j = 0) ↦
      huv ⟨funext fun j ↦ (h j).1, funext fun j ↦ (h j).2⟩)
    rw [not_and_or] at hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; rcases hi with h1 | h1 <;> simp [h1]

theorem trace_conjTranspose_pauliWeyl_mul {d n : ℕ} [NeZero d] (u v u' v' : Fin n → ZMod d) :
    ((pauliWeyl d n u v)ᴴ * pauliWeyl d n u' v').trace =
      if u = u' ∧ v = v' then ((d ^ n : ℕ) : ℂ) else 0 := by
  rw [pauliWeyl_conjTranspose, smul_mul_assoc, pauliWeyl_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, trace_smul, trace_pauliWeyl]
  have hiff : (-u + u' = 0 ∧ -v + v' = 0) ↔ (u = u' ∧ v = v') :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_add_eq_zero.mp h1, neg_add_eq_zero.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2]⟩⟩
  by_cases h : u = u' ∧ v = v'
  · rcases h with ⟨rfl, rfl⟩; simp [dotProduct_comm]
  · simp [mt hiff.mp h, h]

/-- Phase-free `n`-qudit Pauli operator `g(a)` for `a = (u, v) : (Fin n ⊕ Fin n) → ZMod d`. -/
noncomputable def gOp (d n : ℕ) [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  pauliWeyl d n (a ∘ Sum.inl) (a ∘ Sum.inr)

theorem gOp_def (d n : ℕ) [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a = pauliWeyl d n (a ∘ Sum.inl) (a ∘ Sum.inr) := by rfl

@[simp] theorem gOp_apply {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d)
    (y x : Fin n → ZMod d) :
    gOp d n a y x =
      if y = x + a ∘ Sum.inl then WeylHeisenberg.rootOfUnity ((a ∘ Sum.inr) ⬝ᵥ x) else 0 := by
  rw [gOp_def, pauliWeyl_apply]

@[simp] theorem gOp_zero {d n : ℕ} [NeZero d] : gOp d n 0 = 1 := by simp [gOp_def]

theorem gOp_mem_unitaryGroup {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ := by
  rw [gOp_def]
  exact pauliWeyl_mem_unitaryGroup _ _

/-- `gOp d n a` packaged in `Matrix.unitaryGroup (Fin n → ZMod d) ℂ`. -/
noncomputable def gOpUnitary (d n : ℕ) [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  ⟨gOp d n a, gOp_mem_unitaryGroup a⟩

theorem gOpUnitary_def (d n : ℕ) [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    gOpUnitary d n a = ⟨gOp d n a, gOp_mem_unitaryGroup a⟩ := by rfl

@[simp] theorem coe_gOpUnitary (d n : ℕ) [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    (gOpUnitary d n a : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) = gOp d n a := by rfl

/-- Eq. (330): Multiplication law `g(a) * g(b) = ω^{aᵀ U b} g(a + b)`. -/
theorem gOp_mul {d n : ℕ} [NeZero d] (a b : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a * gOp d n b =
      WeylHeisenberg.rootOfUnity (a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b)) • gOp d n (a + b) := by
  rw [gOp_def, gOp_def, pauliWeyl_mul, dotProduct_phaseUpperMat_mulVec, gOp_def]; rfl

/-- Eq. (339): Symplectic commutation law `g(a) * g(b) = ω^{-(aᵀ Λ b)} g(b) * g(a)`. -/
theorem gOp_mul_comm {d n : ℕ} [NeZero d] (a b : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a * gOp d n b =
      WeylHeisenberg.rootOfUnity (-sympPair a b) • (gOp d n b * gOp d n a) := by
  rw [gOp_mul, gOp_mul, smul_smul, ← WeylHeisenberg.rootOfUnity_add, add_comm b a]
  congr 2
  rw [dotProduct_phaseUpperMat_mulVec, dotProduct_phaseUpperMat_mulVec, sympPair_eq,
    dotProduct_comm (a ∘ Sum.inl) (b ∘ Sum.inr)]
  ring

private lemma gOp_mul_ne_zero {d n : ℕ} [NeZero d] (a b : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a * gOp d n b ≠ 0 := by
  intro h0
  have h1 : (gOp d n a * gOp d n b) * ((gOp d n b)ᴴ * (gOp d n a)ᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gOp d n b), gOp_def (a := b),
      pauliWeyl_mul_conjTranspose_self, Matrix.one_mul, gOp_def (a := a),
      pauliWeyl_mul_conjTranspose_self]
  rw [h0, Matrix.zero_mul] at h1
  have h01 : (0 : ℂ) = 1 := by simpa using congrFun (congrFun h1 0) 0
  exact zero_ne_one h01

/-- Eq. (348)–(350): `g(a)` and `g(b)` commute iff `sympPair a b = 0`. -/
theorem commute_gOp_iff {d n : ℕ} [NeZero d] (a b : (Fin n ⊕ Fin n) → ZMod d) :
    Commute (gOp d n a) (gOp d n b) ↔ sympPair a b = 0 := by
  rw [Commute, SemiconjBy]; constructor
  · intro h
    have hmul : WeylHeisenberg.rootOfUnity (-sympPair a b) • (gOp d n b * gOp d n a) =
        gOp d n b * gOp d n a := by rw [← gOp_mul_comm, h]
    have hsub : (WeylHeisenberg.rootOfUnity (-sympPair a b) - 1) • (gOp d n b * gOp d n a) = 0 := by
      rw [sub_smul, one_smul, hmul, sub_self]
    have hsc : WeylHeisenberg.rootOfUnity (-sympPair a b) = 1 := by
      by_contra hne
      have hne' : WeylHeisenberg.rootOfUnity (-sympPair a b) - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h0 := congrArg ((WeylHeisenberg.rootOfUnity (-sympPair a b) - 1)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
      exact gOp_mul_ne_zero b a h0
    rwa [WeylHeisenberg.rootOfUnity_eq_one_iff, neg_eq_zero] at hsc
  · intro h; rw [gOp_mul_comm, h, neg_zero, WeylHeisenberg.rootOfUnity_zero, one_smul]

theorem gOp_pow_self {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    gOp d n a ^ d =
      if Odd d then 1 else (-1 : ℂ) ^ ((a ∘ Sum.inr) ⬝ᵥ (a ∘ Sum.inl)).val • 1 := by
  have hpow : ∀ k : ℕ, gOp d n a ^ k =
      WeylHeisenberg.rootOfUnity
          (((k * (k - 1) / 2 : ℕ) : ZMod d) * ((a ∘ Sum.inr) ⬝ᵥ (a ∘ Sum.inl))) •
        gOp d n (k • a) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_assoc, gOp_mul, smul_smul, ← WeylHeisenberg.rootOfUnity_add]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with | zero => simp | succ k =>
          rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
            Nat.add_mul_div_left _ _ two_pos]; simp [Nat.add_comm]
      congr 2
      · rw [Nat.add_sub_cancel, htri, dotProduct_phaseUpperMat_mulVec]
        change _ + (k • (a ∘ Sum.inr)) ⬝ᵥ (a ∘ Sum.inl) = _
        rw [smul_dotProduct, nsmul_eq_mul]; push_cast; ring
      · rw [succ_nsmul]
  rw [hpow d, show d • a = 0 from funext fun _ ↦ by simp [nsmul_eq_mul, CharP.cast_eq_zero],
    gOp_zero, rootOfUnity_tri_self]
  split_ifs <;> simp

/-- Single-site Pauli shift operator `X_j` on qudit `j`. -/
noncomputable def siteX (d n : ℕ) [NeZero d] (j : Fin n) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ := gOpUnitary d n (Sum.elim (Pi.single j 1) 0)
/-- Single-site Pauli phase operator `Z_j` on qudit `j`. -/
noncomputable def siteZ (d n : ℕ) [NeZero d] (j : Fin n) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ := gOpUnitary d n (Sum.elim 0 (Pi.single j 1))
/-- Central scalar unitary `χ(d) • 1` generating the center of `pauliGroup d n`. -/
noncomputable def chiPhaseUnitary (d n : ℕ) [NeZero d] :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  ⟨chiPhase d • 1, by
    have hpos : 1 ≤ chiPhaseOrder d := Nat.pos_of_ne_zero (NeZero.ne (chiPhaseOrder d))
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      star_chiPhase, ← pow_succ', Nat.sub_add_cancel hpos, chiPhase_pow_chiPhaseOrder,
      one_smul]⟩

/-- The `n`-qudit Pauli group `𝒫ₙ(d)`: `⟨X_j, Z_j⟩` for odd `d`, `⟨ζI, X_j, Z_j⟩` for even `d`. -/
noncomputable def pauliGroup (d n : ℕ) [NeZero d] :
    Subgroup (Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :=
  if Odd d then Subgroup.closure (Set.range (siteX d n) ∪ Set.range (siteZ d n))
  else Subgroup.closure ({chiPhaseUnitary d n} ∪ Set.range (siteX d n) ∪ Set.range (siteZ d n))

private def pauliSpanSubgroup (d n : ℕ) [NeZero d] :
    Subgroup (Matrix.unitaryGroup (Fin n → ZMod d) ℂ) where
  carrier := {U | ∃ (r : ℕ) (a : (Fin n ⊕ Fin n) → ZMod d),
    U.1 = (chiPhase d ^ r) • gOp d n a}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨r₁, a₁, h1⟩ ⟨r₂, a₂, h2⟩
    refine ⟨r₁ + r₂ + (if Odd d then 1 else 2) * (a₁ ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ a₂)).val,
      a₁ + a₂, ?_⟩
    rw [Submonoid.coe_mul, h1, h2, smul_mul_smul_comm, gOp_mul, smul_smul, ← omegaPhase_pow_val,
      omegaPhase_eq_chiPhase_pow, ← pow_mul, ← pow_add, ← pow_add]
  inv_mem' := by
    rintro _ ⟨r, a, h⟩
    refine ⟨(chiPhaseOrder d - 1) * r +
      (if Odd d then 1 else 2) * ((a ∘ Sum.inl) ⬝ᵥ (a ∘ Sum.inr)).val, -a, ?_⟩
    rw [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, h, conjTranspose_smul, gOp_def,
      pauliWeyl_conjTranspose, smul_smul, star_pow, star_chiPhase, ← pow_mul,
      ← omegaPhase_pow_val, omegaPhase_eq_chiPhase_pow, ← pow_mul, ← pow_add, gOp_def]
    congr 2

private theorem pauliGroup_le_pauliSpanSubgroup (d n : ℕ) [NeZero d] :
    pauliGroup d n ≤ pauliSpanSubgroup d n := by
  rw [pauliGroup]; split_ifs <;> rw [Subgroup.closure_le]
  · rintro U (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨0, Sum.elim (Pi.single j 1) 0, by simp [siteX]⟩
    · exact ⟨0, Sum.elim 0 (Pi.single j 1), by simp [siteZ]⟩
  · rintro U ((hU | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hU; subst hU; exact ⟨1, 0, by simp [chiPhaseUnitary]⟩
    · exact ⟨0, Sum.elim (Pi.single j 1) 0, by simp [siteX]⟩
    · exact ⟨0, Sum.elim 0 (Pi.single j 1), by simp [siteZ]⟩

theorem gOpUnitary_mem_pauliGroup {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    gOpUnitary d n a ∈ pauliGroup d n := by
  let u := a ∘ Sum.inl; let v := a ∘ Sum.inr
  rw [show a = Sum.elim u v from by ext x; rcases x with i | i <;> rfl]
  suffices h : ∀ s : Finset (Fin n),
      gOpUnitary d n (Sum.elim (fun i ↦ if i ∈ s then u i else 0)
        (fun i ↦ if i ∈ s then v i else 0)) ∈ pauliGroup d n by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    convert Subgroup.one_mem (pauliGroup d n)
    apply Subtype.ext
    simp [show (fun _ : Fin n ⊕ Fin n ↦ (0 : ZMod d)) = 0 from rfl]
  | insert j s hj ih =>
    have hX : siteX d n j ∈ pauliGroup d n := by
      rw [pauliGroup]; split_ifs <;> exact Subgroup.subset_closure (by simp)
    have hZ : siteZ d n j ∈ pauliGroup d n := by
      rw [pauliGroup]; split_ifs <;> exact Subgroup.subset_closure (by simp)
    have hpowX : ∀ m : ℕ, (siteX d n j ^ m).1 =
        gOp d n (Sum.elim (Pi.single j (m : ZMod d)) 0) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Submonoid.coe_mul, ihm]
        change gOp d n _ * gOp d n (Sum.elim (Pi.single j 1) 0) = _
        rw [gOp_mul]
        simp only [dotProduct_phaseUpperMat_mulVec, Sum.elim_comp_inr, zero_dotProduct,
          WeylHeisenberg.rootOfUnity_zero, one_smul]
        refine congrArg (gOp d n) ?_; ext x; rcases x with i | i
        · simp [Pi.single_apply]; split_ifs <;> simp
        · simp
    have hpowZ : ∀ m : ℕ, (siteZ d n j ^ m).1 =
        gOp d n (Sum.elim 0 (Pi.single j (m : ZMod d))) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Submonoid.coe_mul, ihm]
        change gOp d n _ * gOp d n (Sum.elim 0 (Pi.single j 1)) = _
        rw [gOp_mul]
        simp only [dotProduct_phaseUpperMat_mulVec, Sum.elim_comp_inl, dotProduct_zero,
          WeylHeisenberg.rootOfUnity_zero, one_smul]
        refine congrArg (gOp d n) ?_; ext x; rcases x with i | i
        · simp
        · simp [Pi.single_apply]; split_ifs <;> simp
    have hstep : gOpUnitary d n (Sum.elim (fun i ↦ if i ∈ insert j s then u i else 0)
        (fun i ↦ if i ∈ insert j s then v i else 0)) =
        (siteX d n j ^ (u j).val * siteZ d n j ^ (v j).val) *
          gOpUnitary d n (Sum.elim (fun i ↦ if i ∈ s then u i else 0)
            (fun i ↦ if i ∈ s then v i else 0)) := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hpowX, hpowZ, coe_gOpUnitary, coe_gOpUnitary,
        gOp_mul, dotProduct_phaseUpperMat_mulVec]
      simp only [Sum.elim_comp_inr, Sum.elim_comp_inl, zero_dotProduct,
        WeylHeisenberg.rootOfUnity_zero, one_smul]
      rw [gOp_mul, dotProduct_phaseUpperMat_mulVec]
      have hdot : (Sum.elim (Pi.single j ((u j).val : ZMod d)) (0 : Fin n → ZMod d) +
          Sum.elim (0 : Fin n → ZMod d) (Pi.single j ((v j).val : ZMod d))) ∘ Sum.inr ⬝ᵥ
          (fun i ↦ if i ∈ s then u i else 0) = 0 := by
        simp only [Pi.add_comp, Sum.elim_comp_inr, zero_add, dotProduct, mul_ite, mul_zero]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h
          · have hne : x ≠ j := ne_of_mem_of_not_mem h hj
            simp [hne]
          · rfl
      simp only [Sum.elim_comp_inl, hdot, WeylHeisenberg.rootOfUnity_zero, one_smul]
      refine congrArg (gOp d n) ?_; ext x
      rcases x with i | i <;> simp [Finset.mem_insert, Pi.single_apply] <;>
        split_ifs <;> simp_all [add_comm]
    rw [hstep]
    exact mul_mem (mul_mem (pow_mem hX _) (pow_mem hZ _)) ih

theorem chiPhaseUnitary_mem_pauliGroup {d n : ℕ} [NeZero d] (h : Even d ∨ 1 ≤ n) :
    chiPhaseUnitary d n ∈ pauliGroup d n := by
  by_cases hd : Odd d
  · have hn : 1 ≤ n := h.resolve_left (Nat.not_even_iff_odd.mpr hd)
    let j0 : Fin n := ⟨0, hn⟩
    have hX : siteX d n j0 ∈ pauliGroup d n := by
      rw [pauliGroup, ite_eq_left_iff.mpr (fun hn' ↦ (hn' hd).elim)]
      exact Subgroup.subset_closure (Or.inl ⟨j0, rfl⟩)
    have hZ : siteZ d n j0 ∈ pauliGroup d n := by
      rw [pauliGroup, ite_eq_left_iff.mpr (fun hn' ↦ (hn' hd).elim)]
      exact Subgroup.subset_closure (Or.inr ⟨j0, rfl⟩)
    have hsp : sympPair (Sum.elim (0 : Fin n → ZMod d) (Pi.single j0 1))
        (Sum.elim (Pi.single j0 1) (0 : Fin n → ZMod d)) = -1 := by
      rw [sympPair_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
        dotProduct_zero, dotProduct_single, mul_one, Pi.single_eq_same, zero_sub]
    have hcomm : siteZ d n j0 * siteX d n j0 * (siteZ d n j0)⁻¹ * (siteX d n j0)⁻¹ =
        chiPhaseUnitary d n := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul]
      rw [siteZ, siteX, coe_gOpUnitary, coe_gOpUnitary, gOp_mul_comm, hsp, neg_neg,
        smul_mul_assoc, Matrix.mul_assoc _ (gOp d n _),
        ← coe_gOpUnitary d n (Sum.elim (0 : Fin n → ZMod d) (Pi.single j0 1)),
        ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one,
        smul_mul_assoc, ← coe_gOpUnitary d n (Sum.elim (Pi.single j0 1) (0 : Fin n → ZMod d)),
        ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
      simp [chiPhaseUnitary, chiPhase_def, hd, omegaPhase_def]
    exact hcomm ▸ mul_mem (mul_mem (mul_mem hZ hX) (inv_mem hZ)) (inv_mem hX)
  · rw [pauliGroup, ite_eq_right_iff.mpr (fun ho ↦ (hd ho).elim)]
    exact Subgroup.subset_closure (by simp)

theorem pauliGroup_repr_unique {d n : ℕ} [NeZero d] {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    {a₁ a₂ : (Fin n ⊕ Fin n) → ZMod d} (h : c₁ • gOp d n a₁ = c₂ • gOp d n a₂) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  have htr := congrArg (fun M ↦ ((gOp d n a₁)ᴴ * M).trace) h
  simp only [mul_smul_comm, trace_smul, gOp_def, pauliWeyl_conjTranspose_mul_self, trace_one,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, trace_conjTranspose_pauliWeyl_mul,
    smul_eq_mul] at htr
  have hdim : ((d ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne d))
  have ha : a₁ ∘ Sum.inl = a₂ ∘ Sum.inl ∧ a₁ ∘ Sum.inr = a₂ ∘ Sum.inr := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htr; exact mul_ne_zero hc₁ hdim htr
  have haeq : a₁ = a₂ := by
    ext x; rcases x with i | i
    · exact congrFun ha.1 i
    · exact congrFun ha.2 i
  subst haeq; simp only [and_self, ↓reduceIte] at htr
  exact ⟨rfl, mul_right_cancel₀ hdim htr⟩

theorem mem_pauliGroup_iff {d n : ℕ} [NeZero d] (hn : 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ} :
    U ∈ pauliGroup d n ↔
      ∃ (r : ℕ) (a : (Fin n ⊕ Fin n) → ZMod d), U.1 = (chiPhase d ^ r) • gOp d n a := by
  refine ⟨fun hU ↦ pauliGroup_le_pauliSpanSubgroup d n hU, fun ⟨r, a, hU⟩ ↦ ?_⟩
  have heq : U = chiPhaseUnitary d n ^ r * gOpUnitary d n a := by
    apply Subtype.ext; rw [Submonoid.coe_mul, SubmonoidClass.coe_pow]
    change U.1 = (chiPhase d • (1 : Matrix _ _ ℂ)) ^ r * gOp d n a
    rw [hU, smul_pow, one_pow, smul_mul_assoc, Matrix.one_mul]
  exact heq ▸ mul_mem (pow_mem (chiPhaseUnitary_mem_pauliGroup (Or.inr hn)) r)
    (gOpUnitary_mem_pauliGroup a)

/-- Canonical phase-space vector `pauliPhaseVec U : (Fin n ⊕ Fin n) → ZMod d` of `U ∈ 𝒫ₙ(d)`. -/
noncomputable def pauliPhaseVec {d n : ℕ} [NeZero d] (U : pauliGroup d n) :
    (Fin n ⊕ Fin n) → ZMod d :=
  (pauliGroup_le_pauliSpanSubgroup d n U.2).choose_spec.choose

/-- Canonical exponent `r : ℕ` in the representation `U = χ(d)^r • g(a)` for `U ∈ 𝒫ₙ(d)`. -/
noncomputable def pauliPhaseExp {d n : ℕ} [NeZero d] (U : pauliGroup d n) : ℕ :=
  (pauliGroup_le_pauliSpanSubgroup d n U.2).choose

theorem pauliGroup_coe_eq {d n : ℕ} [NeZero d] (U : pauliGroup d n) :
    U.1.1 = (chiPhase d ^ pauliPhaseExp U) • gOp d n (pauliPhaseVec U) :=
  (pauliGroup_le_pauliSpanSubgroup d n U.2).choose_spec.choose_spec

theorem pauliPhaseVec_eq_iff {d n : ℕ} [NeZero d] (U : pauliGroup d n)
    (a : (Fin n ⊕ Fin n) → ZMod d) :
    pauliPhaseVec U = a ↔ ∃ c : ℂ, c ≠ 0 ∧ U.1.1 = c • gOp d n a :=
  ⟨fun h ↦ ⟨_, pow_ne_zero _ (chiPhase_ne_zero d), h ▸ pauliGroup_coe_eq U⟩,
   fun ⟨_, _, hU⟩ ↦ (pauliGroup_repr_unique (pow_ne_zero _ (chiPhase_ne_zero d))
     ((pauliGroup_coe_eq U).symm.trans hU)).1⟩

@[simp] theorem pauliPhaseVec_one {d n : ℕ} [NeZero d] :
    pauliPhaseVec (1 : pauliGroup d n) = 0 :=
  (pauliPhaseVec_eq_iff 1 0).mpr ⟨1, one_ne_zero, by simp⟩

@[simp] theorem pauliPhaseVec_gOp {d n : ℕ} [NeZero d] (a : (Fin n ⊕ Fin n) → ZMod d) :
    pauliPhaseVec ⟨gOpUnitary d n a, gOpUnitary_mem_pauliGroup a⟩ = a :=
  (pauliPhaseVec_eq_iff _ a).mpr ⟨1, one_ne_zero, by simp⟩

@[simp] theorem pauliPhaseVec_mul {d n : ℕ} [NeZero d] (U V : pauliGroup d n) :
    pauliPhaseVec (U * V) = pauliPhaseVec U + pauliPhaseVec V := by
  rw [pauliPhaseVec_eq_iff]
  refine ⟨(chiPhase d ^ pauliPhaseExp U * chiPhase d ^ pauliPhaseExp V) *
      WeylHeisenberg.rootOfUnity
        (pauliPhaseVec U ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ pauliPhaseVec V)),
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (chiPhase_ne_zero d))
      (pow_ne_zero _ (chiPhase_ne_zero d)))
      (by rw [WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _), ?_⟩
  rw [Subgroup.coe_mul, Submonoid.coe_mul, pauliGroup_coe_eq U, pauliGroup_coe_eq V,
    smul_mul_smul_comm, gOp_mul, smul_smul]

/-- Surjective homomorphism `pauliToPhase : 𝒫ₙ(d) →* Multiplicative ((Fin n ⊕ Fin n) → ZMod d)`. -/
noncomputable def pauliToPhase (d n : ℕ) [NeZero d] :
    pauliGroup d n →* Multiplicative ((Fin n ⊕ Fin n) → ZMod d) where
  toFun U := Multiplicative.ofAdd (pauliPhaseVec U)
  map_one' := by simp
  map_mul' U V := by simp [pauliPhaseVec_mul]

theorem pauliToPhase_def (d n : ℕ) [NeZero d] :
    ⇑(pauliToPhase d n) = fun U ↦ Multiplicative.ofAdd (pauliPhaseVec U) := by rfl

@[simp] theorem pauliToPhase_apply {d n : ℕ} [NeZero d] (U : pauliGroup d n) :
    pauliToPhase d n U = Multiplicative.ofAdd (pauliPhaseVec U) := by rfl

theorem pauliToPhase_surjective (d n : ℕ) [NeZero d] : Function.Surjective (pauliToPhase d n) :=
  fun a ↦ ⟨⟨gOpUnitary d n (Multiplicative.toAdd a), gOpUnitary_mem_pauliGroup _⟩, by simp⟩

theorem commute_pauliGroup_iff {d n : ℕ} [NeZero d] (U V : pauliGroup d n) :
    Commute U V ↔ sympPair (pauliPhaseVec U) (pauliPhaseVec V) = 0 := by
  have hUV : Commute U V ↔ Commute U.1.1 V.1.1 :=
    ⟨fun h ↦ by simpa [Commute, SemiconjBy, Submonoid.coe_mul] using
        congrArg (fun g : pauliGroup d n ↦ g.1.1) h.eq,
     fun h ↦ Subtype.ext (Subtype.ext (by
        simpa [Commute, SemiconjBy, Submonoid.coe_mul] using h.eq))⟩
  rw [hUV, pauliGroup_coe_eq U, pauliGroup_coe_eq V]
  have hc : chiPhase d ^ pauliPhaseExp U * chiPhase d ^ pauliPhaseExp V ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (chiPhase_ne_zero d)) (pow_ne_zero _ (chiPhase_ne_zero d))
  constructor
  · intro h
    rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (chiPhase d ^ pauliPhaseExp V)] at h
    have hc_eq : gOp d n (pauliPhaseVec U) * gOp d n (pauliPhaseVec V) =
        gOp d n (pauliPhaseVec V) * gOp d n (pauliPhaseVec U) := by
      have h' := congrArg ((chiPhase d ^ pauliPhaseExp U * chiPhase d ^ pauliPhaseExp V)⁻¹ • ·) h
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h'
    exact (commute_gOp_iff _ _).mp hc_eq
  · intro h
    rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm,
      ((commute_gOp_iff _ _).mpr h).eq, mul_comm (chiPhase d ^ pauliPhaseExp U)]

theorem mem_center_pauliGroup_iff {d n : ℕ} [NeZero d] (U : pauliGroup d n) :
    U ∈ Subgroup.center (pauliGroup d n) ↔ pauliPhaseVec U = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h ↦ sympPair_nondegenerate fun b ↦ ?_, fun h V ↦
    ((commute_pauliGroup_iff V U).mpr (by rw [h, sympPair_zero_right])).eq⟩
  let V : pauliGroup d n := ⟨gOpUnitary d n b, gOpUnitary_mem_pauliGroup b⟩
  simpa [V] using (commute_pauliGroup_iff U V).mp (h V).symm

theorem pauliToPhase_ker {d n : ℕ} [NeZero d] :
    (pauliToPhase d n).ker = Subgroup.center (pauliGroup d n) := by
  ext U; simp [MonoidHom.mem_ker, mem_center_pauliGroup_iff]

/-- Eq. (354): For `1 ≤ n`, `Z(𝒫ₙ(d)) = ⟨χ(d) I⟩`. -/
theorem center_pauliGroup_eq {d n : ℕ} [NeZero d] (hn : 1 ≤ n) :
    (Subgroup.center (pauliGroup d n)).map (pauliGroup d n).subtype =
      Subgroup.closure {chiPhaseUnitary d n} := by
  ext V
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨hV, hc⟩
    have h0 := (mem_center_pauliGroup_iff ⟨V, hV⟩).mp hc
    have hcoe := pauliGroup_coe_eq ⟨V, hV⟩
    rw [h0, gOp_zero] at hcoe
    have hpow : V = chiPhaseUnitary d n ^ pauliPhaseExp ⟨V, hV⟩ := Subtype.ext <| by
      rw [SubmonoidClass.coe_pow]
      change V.1 = (chiPhase d • (1 : Matrix _ _ ℂ)) ^ pauliPhaseExp ⟨V, hV⟩
      rw [smul_pow, one_pow, hcoe]
    exact hpow ▸ pow_mem (Subgroup.subset_closure rfl) _
  · intro hV
    have hmem : V ∈ pauliGroup d n :=
      (Subgroup.closure_le _ |>.mpr
        (by rintro _ rfl; exact chiPhaseUnitary_mem_pauliGroup (Or.inr hn))) hV
    refine ⟨hmem, (mem_center_pauliGroup_iff ⟨V, hmem⟩).mpr ?_⟩
    let K : Subgroup (Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :=
      { carrier := {W | ∃ r : ℕ, W.1 = (chiPhase d ^ r) • 1}
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by rintro _ _ ⟨r₁, h1⟩ ⟨r₂, h2⟩; exact ⟨r₁ + r₂, by
          rw [Submonoid.coe_mul, h1, h2, smul_mul_smul_comm, mul_one, pow_add]⟩
        inv_mem' := by rintro _ ⟨r, h⟩; exact ⟨(chiPhaseOrder d - 1) * r, by
          rw [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, h, conjTranspose_smul,
            conjTranspose_one, star_pow, star_chiPhase, ← pow_mul]⟩ }
    have hle : Subgroup.closure {chiPhaseUnitary d n} ≤ K :=
      Subgroup.closure_le K |>.mpr (by rintro _ rfl; exact ⟨1, by simp [chiPhaseUnitary]⟩)
    obtain ⟨r, hr⟩ := hle hV
    exact (pauliPhaseVec_eq_iff ⟨V, hmem⟩ 0).mpr
      ⟨chiPhase d ^ r, pow_ne_zero _ (chiPhase_ne_zero d), by simpa using hr⟩

/-- Quotient isomorphism `𝒫ₙ(d) / Z(𝒫ₙ(d)) ≃* Multiplicative ((Fin n ⊕ Fin n) → ZMod d)`. -/
noncomputable def pauliQuotientEquiv (d n : ℕ) [NeZero d] :
    pauliGroup d n ⧸ Subgroup.center (pauliGroup d n) ≃*
      Multiplicative ((Fin n ⊕ Fin n) → ZMod d) :=
  (QuotientGroup.quotientMulEquivOfEq pauliToPhase_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (pauliToPhase d n) (pauliToPhase_surjective d n))

/-- The `n`-qudit Pauli group `𝒫ₙ(d)` is finite. -/
theorem finite_pauliGroup (d n : ℕ) [NeZero d] : Finite (pauliGroup d n) := by
  let f : pauliGroup d n → ZMod (chiPhaseOrder d) × ((Fin n ⊕ Fin n) → ZMod d) :=
    fun W ↦ ((pauliPhaseExp W : ZMod (chiPhaseOrder d)), pauliPhaseVec W)
  refine Finite.of_injective f fun W₁ W₂ h ↦ Subtype.ext <| Subtype.ext <| by
    have h1 : ((pauliPhaseExp W₁ : ℕ) : ZMod (chiPhaseOrder d)) = pauliPhaseExp W₂ :=
      congrArg Prod.fst h
    have h2 : pauliPhaseVec W₁ = pauliPhaseVec W₂ := congrArg Prod.snd h
    rw [pauliGroup_coe_eq W₁, pauliGroup_coe_eq W₂, h2, chiPhase_pow_nat, chiPhase_pow_nat, h1]

/-- Eq. (358): The `n`-qudit Clifford group `Cₙ(d) = N_{U(d^n)}(𝒫ₙ(d))`. -/
noncomputable def cliffordGroup (d n : ℕ) [NeZero d] :
    Subgroup (Matrix.unitaryGroup (Fin n → ZMod d) ℂ) where
  carrier := {U | ∀ g ∈ pauliGroup d n, U * g * U⁻¹ ∈ pauliGroup d n}
  one_mem' _ hg := by simpa using hg
  mul_mem' {U V} hU hV g hg := by
    simpa [mul_assoc] using hU (V * g * V⁻¹) (hV g hg)
  inv_mem' {U} hU g hg := by
    have := finite_pauliGroup d n
    let φ : pauliGroup d n →* pauliGroup d n :=
      { toFun := fun x ↦ ⟨U * x.1 * U⁻¹, hU x.1 x.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hinj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <|
      mul_left_cancel (mul_right_cancel (congrArg (fun z : pauliGroup d n ↦ z.1) hxy))
    obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨g, hg⟩
    have hx' : U * x.1 * U⁻¹ = g := congrArg (fun z : pauliGroup d n ↦ z.1) hx
    have hres : U⁻¹ * g * (U⁻¹)⁻¹ = x.1 := by rw [← hx']; group
    exact hres ▸ x.2

theorem mem_cliffordGroup_iff {d n : ℕ} [NeZero d]
    {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ} :
    U ∈ cliffordGroup d n ↔ ∀ g ∈ pauliGroup d n, U * g * U⁻¹ ∈ pauliGroup d n := Iff.rfl

private lemma conj_gOp_add_phaseVec {d n : ℕ} [NeZero d] (U : cliffordGroup d n)
    (a b : (Fin n ⊕ Fin n) → ZMod d) :
    pauliPhaseVec ⟨U.1 * gOpUnitary d n (a + b) * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup _)⟩ =
      pauliPhaseVec ⟨U.1 * gOpUnitary d n a * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup _)⟩ +
      pauliPhaseVec ⟨U.1 * gOpUnitary d n b * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup _)⟩ := by
  let Ua : pauliGroup d n :=
    ⟨U.1 * gOpUnitary d n a * U.1⁻¹, (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup a)⟩
  let Ub : pauliGroup d n :=
    ⟨U.1 * gOpUnitary d n b * U.1⁻¹, (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup b)⟩
  rw [pauliPhaseVec_eq_iff]
  refine ⟨(chiPhase d ^ pauliPhaseExp Ua * chiPhase d ^ pauliPhaseExp Ub *
      WeylHeisenberg.rootOfUnity
        (pauliPhaseVec Ua ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ pauliPhaseVec Ub))) *
      (WeylHeisenberg.rootOfUnity (a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b)))⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (chiPhase_ne_zero d))
      (pow_ne_zero _ (chiPhase_ne_zero d)))
      (by rw [WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _))
      (inv_ne_zero (by rw [WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _)), ?_⟩
  have hi : U.1⁻¹.1 * U.1.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hmat : Ua.1.1 * Ub.1.1 =
      WeylHeisenberg.rootOfUnity (a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b)) •
        (U.1.1 * gOp d n (a + b) * U.1⁻¹.1) := by
    calc Ua.1.1 * Ub.1.1
        = U.1.1 * (gOp d n a * (U.1⁻¹.1 * U.1.1) * gOp d n b) * U.1⁻¹.1 := by
          dsimp only [Ua, Ub]
          simp only [Submonoid.coe_mul, coe_gOpUnitary, Matrix.mul_assoc]
      _ = U.1.1 * (gOp d n a * gOp d n b) * U.1⁻¹.1 := by rw [hi, Matrix.mul_one]
      _ = _ := by rw [gOp_mul, mul_smul_comm, smul_mul_assoc]
  have hconj : ((U.1 * gOpUnitary d n (a + b) * U.1⁻¹ :
      Matrix.unitaryGroup (Fin n → ZMod d) ℂ) : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) =
      U.1.1 * gOp d n (a + b) * U.1⁻¹.1 := by
    simp only [Submonoid.coe_mul, coe_gOpUnitary]
  have hru : WeylHeisenberg.rootOfUnity (a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b)) ≠ 0 := by
    rw [WeylHeisenberg.rootOfUnity_def]; exact exp_ne_zero _
  have hmat' := congrArg ((WeylHeisenberg.rootOfUnity (a ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ b)))⁻¹ • ·)
    hmat
  rw [smul_smul, inv_mul_cancel₀ hru, one_smul] at hmat'
  rw [hconj, ← hmat', pauliGroup_coe_eq Ua, pauliGroup_coe_eq Ub, smul_mul_smul_comm, gOp_mul,
    smul_smul, smul_smul]
  congr 1; ring

private noncomputable def cliffordPhaseLin {d n : ℕ} [NeZero d] (U : cliffordGroup d n) :
    ((Fin n ⊕ Fin n) → ZMod d) →ₗ[ZMod d] ((Fin n ⊕ Fin n) → ZMod d) where
  toFun a := pauliPhaseVec ⟨U.1 * gOpUnitary d n a * U.1⁻¹,
    (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup a)⟩
  map_add' := conj_gOp_add_phaseVec U
  map_smul' c a := by
    have hnat : ∀ k : ℕ, pauliPhaseVec ⟨U.1 * gOpUnitary d n (k • a) * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup _)⟩ =
        k • pauliPhaseVec ⟨U.1 * gOpUnitary d n a * U.1⁻¹,
          (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup a)⟩ := fun k ↦ by
      induction k with
      | zero => simp only [zero_smul]; rw [pauliPhaseVec_eq_iff]; exact ⟨1, one_ne_zero, by simp⟩
      | succ k ih => rw [succ_nsmul, succ_nsmul, conj_gOp_add_phaseVec, ih]
    have hsm : ∀ v : (Fin n ⊕ Fin n) → ZMod d, c • v = c.val • v :=
      fun v ↦ funext fun _ ↦ by simp [nsmul_eq_mul]
    rw [RingHom.id_apply, hsm a, hsm]
    exact hnat c.val

private lemma sympPair_cliffordPhaseLin {d n : ℕ} [NeZero d] (U : cliffordGroup d n)
    (a b : (Fin n ⊕ Fin n) → ZMod d) :
    sympPair (cliffordPhaseLin U a) (cliffordPhaseLin U b) = sympPair a b := by
  let Ua : pauliGroup d n :=
    ⟨U.1 * gOpUnitary d n a * U.1⁻¹, (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup a)⟩
  let Ub : pauliGroup d n :=
    ⟨U.1 * gOpUnitary d n b * U.1⁻¹, (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup b)⟩
  have hi : U.1⁻¹.1 * U.1.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hconj : Ua.1.1 * Ub.1.1 =
      WeylHeisenberg.rootOfUnity (-sympPair a b) • (Ub.1.1 * Ua.1.1) := by
    calc Ua.1.1 * Ub.1.1
        = U.1.1 * (gOp d n a * (U.1⁻¹.1 * U.1.1) * gOp d n b) * U.1⁻¹.1 := by
          dsimp only [Ua, Ub]
          simp only [Submonoid.coe_mul, coe_gOpUnitary, Matrix.mul_assoc]
      _ = U.1.1 * (gOp d n a * gOp d n b) * U.1⁻¹.1 := by rw [hi, Matrix.mul_one]
      _ = WeylHeisenberg.rootOfUnity (-sympPair a b) •
          (U.1.1 * (gOp d n b * (U.1⁻¹.1 * U.1.1) * gOp d n a) * U.1⁻¹.1) := by
          rw [gOp_mul_comm, mul_smul_comm, smul_mul_assoc, hi, Matrix.mul_one]
      _ = _ := by
          dsimp only [Ua, Ub]
          simp only [Submonoid.coe_mul, coe_gOpUnitary, Matrix.mul_assoc]
  have hc : chiPhase d ^ pauliPhaseExp Ua * chiPhase d ^ pauliPhaseExp Ub ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (chiPhase_ne_zero d)) (pow_ne_zero _ (chiPhase_ne_zero d))
  rw [pauliGroup_coe_eq Ua, pauliGroup_coe_eq Ub, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul,
    show pauliPhaseVec Ua = cliffordPhaseLin U a from rfl,
    show pauliPhaseVec Ub = cliffordPhaseLin U b from rfl, gOp_mul_comm, smul_smul,
    mul_comm (chiPhase d ^ pauliPhaseExp Ub),
    mul_comm (WeylHeisenberg.rootOfUnity (-sympPair a b))] at hconj
  have hdiff : (chiPhase d ^ pauliPhaseExp Ua * chiPhase d ^ pauliPhaseExp Ub *
      (WeylHeisenberg.rootOfUnity (-sympPair (cliffordPhaseLin U a) (cliffordPhaseLin U b)) -
        WeylHeisenberg.rootOfUnity (-sympPair a b))) •
      (gOp d n (cliffordPhaseLin U b) * gOp d n (cliffordPhaseLin U a)) = 0 := by
    rw [mul_sub, sub_smul, ← hconj, sub_self]
  have hroot :
      WeylHeisenberg.rootOfUnity (-sympPair (cliffordPhaseLin U a) (cliffordPhaseLin U b)) =
        WeylHeisenberg.rootOfUnity (-sympPair a b) := by
    by_contra hne
    have hne' : chiPhase d ^ pauliPhaseExp Ua * chiPhase d ^ pauliPhaseExp Ub *
        (WeylHeisenberg.rootOfUnity (-sympPair (cliffordPhaseLin U a) (cliffordPhaseLin U b)) -
          WeylHeisenberg.rootOfUnity (-sympPair a b)) ≠ 0 :=
      mul_ne_zero hc (sub_ne_zero.mpr hne)
    have h0 := congrArg ((chiPhase d ^ pauliPhaseExp Ua * chiPhase d ^ pauliPhaseExp Ub *
        (WeylHeisenberg.rootOfUnity (-sympPair (cliffordPhaseLin U a) (cliffordPhaseLin U b)) -
          WeylHeisenberg.rootOfUnity (-sympPair a b)))⁻¹ • ·) hdiff
    rw [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
    exact gOp_mul_ne_zero _ _ h0
  exact neg_inj.mp (WeylHeisenberg.rootOfUnity_injective hroot)

/-- Eqs. (360)–(363): Clifford-to-symplectic group homomorphism `Cₙ(d) →* Sp(2n, ZMod d)`. -/
noncomputable def cliffordToSymplectic (d n : ℕ) [NeZero d] :
    cliffordGroup d n →* Matrix.symplecticGroup (Fin n) (ZMod d) where
  toFun U := ⟨LinearMap.toMatrix' (cliffordPhaseLin U), by
    rw [mem_symplecticGroup_iff_paperLambda]
    ext i j
    have hsp := sympPair_cliffordPhaseLin U (Pi.single i 1) (Pi.single j 1)
    rw [sympPair_def, sympPair_def, ← LinearMap.toMatrix'_mulVec,
      ← LinearMap.toMatrix'_mulVec] at hsp
    have hlhs : ((LinearMap.toMatrix' (cliffordPhaseLin U))ᵀ * paperLambda n (ZMod d) *
        LinearMap.toMatrix' (cliffordPhaseLin U)) i j =
        (LinearMap.toMatrix' (cliffordPhaseLin U) *ᵥ Pi.single i 1) ⬝ᵥ
          (paperLambda n (ZMod d) *ᵥ
            (LinearMap.toMatrix' (cliffordPhaseLin U) *ᵥ Pi.single j 1)) := by
      calc ((LinearMap.toMatrix' (cliffordPhaseLin U))ᵀ * paperLambda n (ZMod d) *
            LinearMap.toMatrix' (cliffordPhaseLin U)) i j
          = ((LinearMap.toMatrix' (cliffordPhaseLin U))ᵀ *
              (paperLambda n (ZMod d) * LinearMap.toMatrix' (cliffordPhaseLin U))) i j := by
              rw [Matrix.mul_assoc]
        _ = Pi.single i (1 : ZMod d) ⬝ᵥ
              (((LinearMap.toMatrix' (cliffordPhaseLin U))ᵀ *
                (paperLambda n (ZMod d) * LinearMap.toMatrix' (cliffordPhaseLin U))) *ᵥ
                Pi.single j 1) := by simp [Matrix.mulVec_single]
        _ = (Pi.single i (1 : ZMod d) ᵥ* (LinearMap.toMatrix' (cliffordPhaseLin U))ᵀ) ⬝ᵥ
              ((paperLambda n (ZMod d) * LinearMap.toMatrix' (cliffordPhaseLin U)) *ᵥ
                Pi.single j 1) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = _ := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    have hrhs : paperLambda n (ZMod d) i j =
        Pi.single i (1 : ZMod d) ⬝ᵥ (paperLambda n (ZMod d) *ᵥ Pi.single j 1) := by
      simp [Matrix.mulVec_single]
    rw [hlhs, hsp, ← hrhs]⟩
  map_one' := Subtype.ext <| ext fun i j ↦ by
    have h1 : cliffordPhaseLin (1 : cliffordGroup d n) (Pi.single j 1) = Pi.single j 1 := by
      change pauliPhaseVec ⟨1 * gOpUnitary d n (Pi.single j 1) * 1⁻¹, _⟩ = Pi.single j 1
      rw [pauliPhaseVec_eq_iff]; exact ⟨1, one_ne_zero, by simp⟩
    simp [LinearMap.toMatrix'_apply, h1, Matrix.one_apply, Pi.single_apply]
  map_mul' U V := Subtype.ext <| by
    have hlin : cliffordPhaseLin (U * V) = (cliffordPhaseLin U).comp (cliffordPhaseLin V) := by
      apply LinearMap.ext; intro a
      simp only [LinearMap.comp_apply]
      change pauliPhaseVec ⟨(U.1 * V.1) * gOpUnitary d n a * (U.1 * V.1)⁻¹, _⟩ =
        pauliPhaseVec ⟨U.1 * gOpUnitary d n (cliffordPhaseLin V a) * U.1⁻¹, _⟩
      rw [pauliPhaseVec_eq_iff]
      let Va : pauliGroup d n := ⟨V.1 * gOpUnitary d n a * V.1⁻¹,
        (mem_cliffordGroup_iff.mp V.2) _ (gOpUnitary_mem_pauliGroup a)⟩
      let UVa : pauliGroup d n := ⟨U.1 * gOpUnitary d n (cliffordPhaseLin V a) * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup _)⟩
      refine ⟨chiPhase d ^ pauliPhaseExp UVa * chiPhase d ^ pauliPhaseExp Va,
        mul_ne_zero (pow_ne_zero _ (chiPhase_ne_zero d)) (pow_ne_zero _ (chiPhase_ne_zero d)), ?_⟩
      have hconj : ((U.1 * V.1) * gOpUnitary d n a * (U.1 * V.1)⁻¹ :
          Matrix.unitaryGroup (Fin n → ZMod d) ℂ).1 = U.1.1 * Va.1.1 * U.1⁻¹.1 := by
        dsimp only [Va]
        simp only [Submonoid.coe_mul, coe_gOpUnitary, _root_.mul_inv_rev, Matrix.mul_assoc]
      rw [hconj, pauliGroup_coe_eq Va, mul_smul_comm, smul_mul_assoc]
      change _ • UVa.1.1 = _
      rw [pauliGroup_coe_eq UVa, smul_smul, mul_comm]
    change LinearMap.toMatrix' (cliffordPhaseLin (U * V)) =
      LinearMap.toMatrix' (cliffordPhaseLin U) * LinearMap.toMatrix' (cliffordPhaseLin V)
    rw [← LinearMap.toMatrix'_comp, hlin]

theorem cliffordToSymplectic_mulVec {d n : ℕ} [NeZero d] (U : cliffordGroup d n)
    (a : (Fin n ⊕ Fin n) → ZMod d) :
    ((cliffordToSymplectic d n U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) *ᵥ a) =
      pauliPhaseVec ⟨U.1 * gOpUnitary d n a * U.1⁻¹,
        (mem_cliffordGroup_iff.mp U.2) _ (gOpUnitary_mem_pauliGroup a)⟩ :=
  LinearMap.toMatrix'_mulVec _ _

end Papers.arxiv_2209_01449
