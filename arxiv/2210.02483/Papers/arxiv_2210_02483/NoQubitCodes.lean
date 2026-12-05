module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v1), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.NoFourValent
public import Papers.arxiv_2210_02483.NoFourValentIrred
public import Papers.arxiv_2210_02483.NoSixValent

import PaperLib.InformationTheory.QuantumEntropy.ScottBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.SU2.Exhaustion

/-!
# Main No-Go Corollary: No Invariant Perfect Qubit Codes

This module formalizes the main no-go corollary (`Chapters/nogo.tex`, Corollary 5.2, lines 29–40)
and its accompanying sharpness and non-vacuity witnesses (`Chapters/sufficient_cond.tex`,
line 100, and `Chapters/Limitations_on_spin.tex`, Example 3.4(2)) of Mansuroglu and Sahlmann
(`arXiv:2210.02483v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_02483.twoSpinSinglet`,
  `Papers.arxiv_2210_02483.twoQubitLeftRightEquiv`,
  `Papers.arxiv_2210_02483.exists_eq_smul_twoSpinSinglet_of_isInvariantTensor`,
  `Papers.arxiv_2210_02483.isPerfectTensor_of_isInvariantTensor_two`,
  `Papers.arxiv_2210_02483.exists_nonzero_isInvariantPerfectTensor_two`:
  explicit 2-qubit singlet state `twoSpinSinglet`, identification with the unique 2-valent bridge
  state and the identity intertwiner, automatic perfectness, and existence/uniqueness of 2-valent
  `SU(2)`-invariant perfect qubit tensors.
* `Papers.arxiv_2210_02483.even_valence_le_scott_of_isPerfectTensor`,
  `Papers.arxiv_2210_02483.even_valence_le_six_of_isPerfectTensor_qubits`:
  bridge from `IsPerfectTensor` to `Matrix.scottBound_even_of_isPerfectTensor`, yielding
  `n ≤ 2 * ((d + 1) ^ 2 - 1)` for uniform local dimension `d + 1 ≥ 2` and `n ≤ 6` for qubits.
* `Papers.arxiv_2210_02483.valence_eq_two_of_isInvariantPerfectTensor_qubits`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_qubits`,
  `Papers.arxiv_2210_02483.no_invariant_perfect_qubit_code`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_even_exists_qubit`:
  main no-go results excluding nontrivial `SU(2)`-invariant perfect qubit tensors for all
  `0 < n` with `n ≠ 2` (in particular `3 ≤ n` and `4 ≤ n`), and for even-valence mixed-spin
  tensors with at least one qubit leg.
* `Papers.arxiv_2210_02483.exists_nonzero_isInvariantPerfectTensor_fin_three`:
  non-vacuity witness of a nonzero 3-valent `SU(2)`-invariant perfect tensor on spins
  `![1, 1, 2]` (`1/2 ⊗ 1/2 ⊗ 1`).
* `Papers.arxiv_2210_02483.wheelFiveQubitState`,
  `Papers.arxiv_2210_02483.isPerfectTensor_wheelFiveQubitState`,
  `Papers.arxiv_2210_02483.not_isInvariantTensor_wheelFiveQubitState`:
  explicit 5-wheel 6-qubit graph state, proof of perfectness via `ZMod 2` rank checking, and proof
  of non-invariance under any spin-`1/2` representation.

## Source correspondence

* `Chapters/nogo.tex`:
  - Corollary 5.2 (lines 29–40): `twoSpinSinglet`,
    `exists_eq_smul_twoSpinSinglet_of_isInvariantTensor`,
    `even_valence_le_scott_of_isPerfectTensor`, `even_valence_le_six_of_isPerfectTensor_qubits`,
    `valence_eq_two_of_isInvariantPerfectTensor_qubits`,
    `eq_zero_of_isInvariantPerfectTensor_qubits`, `no_invariant_perfect_qubit_code`.
* `Chapters/sufficient_cond.tex`:
  - Line 100 (3-valent invariant perfect tensor witness):
    `exists_nonzero_isInvariantPerfectTensor_fin_three`.
* `Chapters/Limitations_on_spin.tex`:
  - Example 3.4(2) (6-qubit non-invariant perfect tensor sharpness): `wheelFiveQubitState`,
    `isPerfectTensor_wheelFiveQubitState`, `not_isInvariantTensor_wheelFiveQubitState`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Two-Valent Uniqueness, Identity Intertwiner, and Existence -/

section TwoValentQubits

private lemma isPerfectTensor_smul {n : ℕ} {d : Fin n → ℕ} (c : ℂ)
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : IsPerfectTensor I) :
    IsPerfectTensor (c • I) := by
  rw [isPerfectTensor_iff] at hI ⊢
  intro A hA
  obtain ⟨l, hl⟩ := hI A hA
  refine ⟨‖c‖ ^ 2 * l, ?_⟩
  rw [bipartitionOp_adjoint_comp_eq_smul_iff] at hl ⊢
  have hM : bipartitionMatrix A (c • I) = c • bipartitionMatrix A I := by
    ext b a; simp [bipartitionMatrix_apply]
  rw [hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hl, smul_smul, smul_smul]
  have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
  rw [hc]
  push_cast; rfl

private lemma exists_qubit_siteTransport (n : ℕ)
    (π : ∀ _ : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2)))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1))) :
    ∃ V : ∀ _ : Fin n, Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, (V i)ᴴ * V i = 1) ∧
      (∀ i, V i * (V i)ᴴ = 1) ∧
      (∀ i g, V i * siteMatrix (π i) g = siteMatrix stdSpinHalf g * V i) := by
  have hV_ex : ∀ i : Fin n, ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ g : SU2, V * siteMatrix (π i) g = siteMatrix stdSpinHalf g * V := by
    intro i
    have hirr : Representation.IsIrreducible (π i).toRepresentation :=
      Representation.isIrreducible_of_linearEquiv (hπe i).some.symm.toLinearEquiv
        (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
          (hπe i).some.symm.toIntertwiningMap g v)
        (isIrreducible_symPower 1)
    exact exists_unitary_intertwining_matrix (d := 1) (π i) stdSpinHalf
      (hπu i) isUnitary_stdSpinHalf hirr
      ⟨(hπe i).some.trans nonempty_equiv_stdSpinHalf_symPower_one.some.symm⟩
  choose V hV1 hV2 hint using hV_ex
  exact ⟨V, hV1, hV2, hint⟩

/-- The canonical 2-qubit `SU(2)` singlet state `τ ↦ leviCivita (τ 0) (τ 1)`. -/
def twoSpinSinglet : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 fun τ ↦ leviCivita (τ 0) (τ 1)

/-- Definitional expansion of `twoSpinSinglet`. -/
theorem twoSpinSinglet_def :
    twoSpinSinglet = WithLp.toLp 2 fun τ ↦ leviCivita (τ 0) (τ 1) := by rfl

/-- Entrywise evaluation of `twoSpinSinglet`. -/
@[simp, grind =]
theorem twoSpinSinglet_apply (τ : Fin 2 → Fin 2) :
    twoSpinSinglet.ofLp τ = leviCivita (τ 0) (τ 1) := by rfl

/-- `twoSpinSinglet` is nonzero. -/
theorem twoSpinSinglet_ne_zero : twoSpinSinglet ≠ 0 := by
  intro h0
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → Fin 2) ↦ v.ofLp ![0, 1]) h0
  simp [twoSpinSinglet_apply] at h

/-- Identification of `twoSpinSinglet` with the unique 2-qubit bridge basis ket. -/
theorem twoSpinSinglet_eq_bridgeKet :
    twoSpinSinglet = bridgeKet (⟨1, .base, .base⟩ : BridgeIndex 0 0) := by
  ext σ
  rw [twoSpinSinglet_apply, bridgeKet_apply, bridgeKetOfEquiv_apply, bridgeOp_def, stepMap_base,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_apply]
  have hmem0 : (0 : Fin 2) ∈ stdLeftSet 0 0 := (mem_stdLeftSet_iff 0).mpr (by decide)
  have hnot1 : (1 : Fin 2) ∉ stdLeftSet 0 0 := (mem_stdLeftSet_iff 1).not.mpr (by decide)
  let b : {i : Fin 2 // i ∉ stdLeftSet 0 0} → Fin 2 :=
    (bipartitionEquiv (stdLeftSet 0 0) (fun _ ↦ Fin 2) σ).2
  let a : stdLeftSet 0 0 → Fin 2 :=
    (bipartitionEquiv (stdLeftSet 0 0) (fun _ ↦ Fin 2) σ).1
  let x₀ : stdLeftSet 0 0 → Fin 2 := fun _ ↦ b ⟨1, hnot1⟩
  have ha0 : a ⟨0, hmem0⟩ = σ 0 := by
    have hp := congr_fun
      ((bipartitionEquiv (stdLeftSet 0 0) (fun _ ↦ Fin 2)).symm_apply_apply σ) 0
    simpa [a, bipartitionEquiv_symm_mem _ _ _ hmem0] using hp
  have hb1 : b ⟨1, hnot1⟩ = σ 1 := by
    have hp := congr_fun
      ((bipartitionEquiv (stdLeftSet 0 0) (fun _ ↦ Fin 2)).symm_apply_apply σ) 1
    simpa [b, bipartitionEquiv_symm_notMem _ _ _ hnot1] using hp
  have hsub_iff : ∀ x : stdLeftSet 0 0 → Fin 2,
      ((fun k : Fin 1 ↦ b (stdRightEquiv 0 0 k)) =
        fun k : Fin 1 ↦ x (stdLeftEquiv 0 0 k)) ↔ x = x₀ := by
    intro x
    have hR : stdRightEquiv 0 0 0 = ⟨1, hnot1⟩ := Subtype.ext (coe_stdRightEquiv_apply 0)
    constructor
    · intro h
      funext ⟨i, hi⟩
      have hi0 : i = 0 := by
        have hlt := (mem_stdLeftSet_iff i).mp hi
        fin_cases i
        · rfl
        · exact absurd hlt (by decide)
      subst hi0
      have hL : stdLeftEquiv 0 0 0 = ⟨0, hi⟩ := Subtype.ext (coe_stdLeftEquiv_apply 0)
      have h0 := congr_fun h 0
      rw [hL, hR] at h0
      exact h0.symm
    · intro h
      subst h
      funext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      have hL : stdLeftEquiv 0 0 0 = ⟨0, hmem0⟩ := Subtype.ext (coe_stdLeftEquiv_apply 0)
      rw [hL, hR]
  rw [Finset.sum_eq_single x₀]
  · have h1 : (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ).submatrix
        (fun b' k ↦ b' (stdRightEquiv 0 0 k)) (fun x' k ↦ x' (stdLeftEquiv 0 0 k)) b x₀ = 1 := by
      simp [Matrix.submatrix_apply, Matrix.one_apply, (hsub_iff x₀).mpr rfl]
    have huniv : (Finset.univ : Finset (stdLeftSet 0 0)) = {⟨0, hmem0⟩} := by
      ext ⟨i, hi⟩
      have hlt := (mem_stdLeftSet_iff i).mp hi
      fin_cases i
      · simp
      · exact absurd hlt (by decide)
    have hkr : (Matrix.piKronecker fun _ : stdLeftSet 0 0 ↦ leviCivita)ᴴ x₀ a =
        leviCivita (σ 0) (σ 1) := by
      rw [Matrix.conjTranspose_apply, Matrix.piKronecker_apply, huniv, Finset.prod_singleton]
      simp only [x₀, ha0, hb1]
      generalize σ 0 = u, σ 1 = v
      fin_cases u <;> fin_cases v <;> simp
    rw [h1, one_mul, hkr]
  · intro x _ hx
    have h0 : (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ).submatrix
        (fun b' k ↦ b' (stdRightEquiv 0 0 k)) (fun x' k ↦ x' (stdLeftEquiv 0 0 k)) b x = 0 := by
      rw [Matrix.submatrix_apply, Matrix.one_apply_ne ((hsub_iff x).not.mpr hx)]
    rw [h0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ x₀) hnot

/-- `twoSpinSinglet` is `SU(2)`-invariant under `stdSpinHalf`. -/
theorem isInvariantTensor_twoSpinSinglet :
    IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) twoSpinSinglet := by
  rw [twoSpinSinglet_eq_bridgeKet]
  exact isInvariantTensor_bridgeKet ⟨1, .base, .base⟩

/-- `twoSpinSinglet` is a perfect 2-qubit tensor. -/
theorem isPerfectTensor_twoSpinSinglet : IsPerfectTensor (d := fun _ ↦ 1) twoSpinSinglet := by
  rw [isPerfectTensor_iff]
  intro A hA
  have hcard : A.card = 0 ∨ A.card = 1 := by omega
  rcases hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨‖twoSpinSinglet‖ ^ 2, bipartitionOp_empty_adjoint_comp twoSpinSinglet⟩
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨1, ?_⟩
    rw [bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ 1)]
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bipartitionMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have ha_eq : a₁ = a₂ ↔
        a₁ ⟨i₀, Finset.mem_singleton_self i₀⟩ = a₂ ⟨i₀, Finset.mem_singleton_self i₀⟩ := by
      refine ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun ⟨k, hk⟩ ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hk
      exact h
    rw [if_congr ha_eq rfl rfl]
    by_cases hi0 : i₀ = 0
    · subst hi0
      let eB : Fin 2 ≃ (∀ _ : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}, Fin 2) :=
        { toFun y _ := y
          invFun b := b ⟨1, by decide⟩
          left_inv _ := rfl
          right_inv b := funext fun ⟨k, hk⟩ ↦ by
            fin_cases k
            · exact absurd (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) hk
            · rfl }
      rw [← Equiv.sum_comp eB]
      have h0y (a : ∀ _ : ({0} : Finset (Fin 2)), Fin 2) (y : Fin 2) :
          (bipartitionEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)).symm (a, eB y) =
            ![a ⟨0, by decide⟩, y] := by
        ext k; fin_cases k <;> simp [eB]
      simp only [Fin.sum_univ_two, h0y, twoSpinSinglet_apply, eB]
      generalize a₁ ⟨0, Finset.mem_singleton_self 0⟩ = u₁,
        a₂ ⟨0, Finset.mem_singleton_self 0⟩ = u₂
      fin_cases u₁ <;> fin_cases u₂ <;> simp
    · have hi1 : i₀ = 1 := Fin.ext (by have hne : i₀.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega)
      subst hi1
      let eB : Fin 2 ≃ (∀ _ : {i : Fin 2 // i ∉ ({1} : Finset (Fin 2))}, Fin 2) :=
        { toFun y _ := y
          invFun b := b ⟨0, by decide⟩
          left_inv _ := rfl
          right_inv b := funext fun ⟨k, hk⟩ ↦ by
            fin_cases k
            · rfl
            · exact absurd (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) hk }
      rw [← Equiv.sum_comp eB]
      have h1y (a : ∀ _ : ({1} : Finset (Fin 2)), Fin 2) (y : Fin 2) :
          (bipartitionEquiv ({1} : Finset (Fin 2)) (fun _ ↦ Fin 2)).symm (a, eB y) =
            ![y, a ⟨1, by decide⟩] := by
        ext k; fin_cases k <;> simp [eB]
      simp only [Fin.sum_univ_two, h1y, twoSpinSinglet_apply, eB]
      generalize a₁ ⟨1, Finset.mem_singleton_self 1⟩ = u₁,
        a₂ ⟨1, Finset.mem_singleton_self 1⟩ = u₂
      fin_cases u₁ <;> fin_cases u₂ <;> simp

/-- `twoSpinSinglet` is a 2-valent `SU(2)`-invariant perfect qubit tensor under `stdSpinHalf`. -/
theorem isInvariantPerfectTensor_twoSpinSinglet :
    IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) twoSpinSinglet :=
  (isInvariantPerfectTensor_iff _ _).mpr
    ⟨isInvariantTensor_twoSpinSinglet, isPerfectTensor_twoSpinSinglet⟩

/-- Canonical unitary identification between the singleton left qubit `{0}` and right qubit `{1}`
inside `Fin 2`. -/
def twoQubitLeftRightEquiv :
    EuclideanSpace ℂ (∀ _ : ({0} : Finset (Fin 2)), Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (∀ _ : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}, Fin 2) where
  toFun v := WithLp.toLp 2 fun b ↦ v.ofLp (fun _ ↦ b ⟨1, by decide⟩)
  invFun w := WithLp.toLp 2 fun a ↦ w.ofLp (fun _ ↦ a ⟨0, by decide⟩)
  left_inv v := by
    ext a
    exact congrArg v.ofLp (funext fun ⟨i, hi⟩ ↦ by
      obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      rfl)
  right_inv w := by
    ext b
    exact congrArg w.ofLp (funext fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · exact absurd (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) hj
      · rfl)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' v := by
    let e : (∀ _ : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}, Fin 2) ≃
        (∀ _ : ({0} : Finset (Fin 2)), Fin 2) :=
      { toFun b _ := b ⟨1, by decide⟩
        invFun a _ := a ⟨0, by decide⟩
        left_inv b := funext fun ⟨j, hj⟩ ↦ by
          fin_cases j
          · exact absurd (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) hj
          · rfl
        right_inv a := funext fun ⟨i, hi⟩ ↦ by
          obtain rfl : i = 0 := Finset.mem_singleton.mp hi
          rfl }
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e fun a ↦ ‖v.ofLp a‖ ^ 2

/-- Entrywise evaluation of `intertwinerOfTensor {0} (fun _ ↦ leviCivita) twoSpinSinglet`. -/
theorem intertwinerOfTensor_twoSpinSinglet_apply
    (v : EuclideanSpace ℂ (∀ _ : ({0} : Finset (Fin 2)), Fin 2))
    (b : ∀ _ : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}, Fin 2) :
    (intertwinerOfTensor (d := fun _ ↦ 1) ({0} : Finset (Fin 2)) (fun _ ↦ leviCivita)
        twoSpinSinglet v).ofLp b =
      v.ofLp (fun _ ↦ b ⟨1, by decide⟩) := by
  rw [intertwinerOfTensor_def, bipartitionOp_def, ← Matrix.toLpLin_mul, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct]
  let eA : Fin 2 ≃ (({0} : Finset (Fin 2)) → Fin 2) :=
    { toFun x _ := x
      invFun a := a ⟨0, Finset.mem_singleton_self 0⟩
      left_inv _ := rfl
      right_inv a := funext fun ⟨i, hi⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hi; rfl }
  have huniv : (Finset.univ : Finset ({0} : Finset (Fin 2))) =
      {⟨0, Finset.mem_singleton_self 0⟩} := by
    ext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finset.mem_univ _⟩
  rw [← Equiv.sum_comp eA]
  have hmul (x : Fin 2) :
      (bipartitionMatrix (d := fun _ ↦ 1) ({0} : Finset (Fin 2)) twoSpinSinglet *
        Matrix.piKronecker fun _ : ({0} : Finset (Fin 2)) ↦ leviCivita) b (eA x) =
      if x = b ⟨1, by decide⟩ then 1 else 0 := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp eA]
    have h1 : ∀ y : Fin 2,
        (bipartitionEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)).symm (eA y, b) =
          ![y, b ⟨1, by decide⟩] := fun y ↦ by
      ext k; fin_cases k <;> simp [eA]
    have h2 : ∀ y : Fin 2,
        (Matrix.piKronecker fun _ : ({0} : Finset (Fin 2)) ↦ leviCivita) (eA y) (eA x) =
          leviCivita y x := fun y ↦ by
      rw [Matrix.piKronecker_apply, huniv, Finset.prod_singleton]
      rfl
    simp only [bipartitionMatrix_apply, h1, twoSpinSinglet_apply, h2, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize b ⟨1, by decide⟩ = z
    fin_cases z <;> fin_cases x <;> simp
  simp only [hmul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (b ⟨1, by decide⟩)]
  · simp only [↓reduceIte]
    exact congrArg v.ofLp (funext fun ⟨i, hi⟩ ↦ by
      obtain rfl := Finset.mem_singleton.mp hi
      rfl)
  · intro x _ hx
    simp [hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The index-raised intertwiner of `twoSpinSinglet` equals `twoQubitLeftRightEquiv`. -/
theorem intertwinerOfTensor_twoSpinSinglet_eq :
    intertwinerOfTensor (d := fun _ ↦ 1) ({0} : Finset (Fin 2)) (fun _ ↦ leviCivita)
        twoSpinSinglet =
      twoQubitLeftRightEquiv.toLinearMap := by
  refine LinearMap.ext fun v ↦ ?_
  ext b
  exact intertwinerOfTensor_twoSpinSinglet_apply v b

/-- After canonical leg identification `twoQubitLeftRightEquiv`, the index-raised intertwiner of
`twoSpinSinglet` equals the identity map `LinearMap.id`. -/
theorem intertwinerOfTensor_twoSpinSinglet_comp_symm :
    twoQubitLeftRightEquiv.symm.toLinearMap ∘ₗ
        intertwinerOfTensor (d := fun _ ↦ 1) ({0} : Finset (Fin 2)) (fun _ ↦ leviCivita)
          twoSpinSinglet =
      LinearMap.id := by
  rw [intertwinerOfTensor_twoSpinSinglet_eq]
  refine LinearMap.ext fun v ↦ ?_
  exact twoQubitLeftRightEquiv.symm_apply_apply v

/-- Every `SU(2)`-invariant 2-qubit tensor on `stdSpinHalf` is a scalar multiple of
`twoSpinSinglet`. -/
theorem exists_eq_smul_twoSpinSinglet_of_isInvariantTensor
    {I : EuclideanSpace ℂ (Fin 2 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    ∃ c : ℂ, I = c • twoSpinSinglet := by
  refine ⟨stdBridgeCoeff I ⟨1, .base, .base⟩, ?_⟩
  have hsum := sum_stdBridgeCoeff_smul_bridgeKet (m₁ := 0) (m₂ := 0) hI
  have huniq : ∀ p : BridgeIndex 0 0, p = ⟨1, .base, .base⟩ := by
    rintro ⟨d, j, k⟩; cases j; cases k; rfl
  have huniv : (Finset.univ : Finset (BridgeIndex 0 0)) = {⟨1, .base, .base⟩} := by
    ext p; simp [huniq p]
  rw [huniv, Finset.sum_singleton, ← twoSpinSinglet_eq_bridgeKet] at hsum
  exact hsum

/-- Automatic perfectness of 2-valent `SU(2)`-invariant qubit tensors: for arbitrary unitary
site representations `π i ≃ symPower 1` on `Fin 2`, every `SU(2)`-invariant tensor is perfect. -/
theorem isPerfectTensor_of_isInvariantTensor_two
    {π : ∀ _ : Fin 2, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin 2 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) π I) :
    IsPerfectTensor (d := fun _ ↦ 1) I := by
  obtain ⟨V, hV1, hV2, hint⟩ := exists_qubit_siteTransport 2 π hπu hπe
  have hstd : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf)
      (siteTransport (d := fun _ ↦ 1) V I) :=
    (isInvariantTensor_siteTransport_iff (d := fun _ ↦ 1) hV1 hint I).mpr hI
  obtain ⟨c, hc⟩ := exists_eq_smul_twoSpinSinglet_of_isInvariantTensor hstd
  have hperf_std : IsPerfectTensor (d := fun _ ↦ 1) (siteTransport (d := fun _ ↦ 1) V I) := by
    rw [hc]
    exact isPerfectTensor_smul c isPerfectTensor_twoSpinSinglet
  exact (isPerfectTensor_siteTransport_iff (d := fun _ ↦ 1) hV1 hV2 I).mp hperf_std

/-- Existence and uniqueness up to scale of a nonzero 2-qubit `SU(2)`-invariant perfect tensor
for any unitary site representations `π i ≃ symPower 1`. -/
theorem exists_unique_up_to_smul_isInvariantPerfectTensor_two
    {π : ∀ _ : Fin 2, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1))) :
    ∃ I₀ : EuclideanSpace ℂ (Fin 2 → Fin 2),
      I₀ ≠ 0 ∧ IsInvariantPerfectTensor (d := fun _ ↦ 1) π I₀ ∧
        ∀ I : EuclideanSpace ℂ (Fin 2 → Fin 2),
          IsInvariantTensor (d := fun _ ↦ 1) π I → ∃ c : ℂ, I = c • I₀ := by
  obtain ⟨V, hV1, hV2, hint⟩ := exists_qubit_siteTransport 2 π hπu hπe
  let I₀ : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    siteTransport (d := fun _ ↦ 1) (fun i ↦ (V i)ᴴ) twoSpinSinglet
  have htr : siteTransport (d := fun _ ↦ 1) V I₀ = twoSpinSinglet := by
    dsimp only [I₀]
    rw [siteTransport_def, siteTransport_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.piKronecker_mul, show (fun i ↦ V i * (V i)ᴴ) = fun _ ↦ 1 from funext hV2,
      Matrix.piKronecker_one, Matrix.toLpLin_one, LinearMap.id_apply]
  have hI₀_ne : I₀ ≠ 0 := fun h0 ↦
    twoSpinSinglet_ne_zero (htr ▸ ((siteTransport_eq_zero_iff (d := fun _ ↦ 1) hV1 I₀).mpr h0))
  have hI₀_ipt : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I₀ := by
    rw [← isInvariantPerfectTensor_siteTransport_iff (d := fun _ ↦ 1) hV1 hV2 hint I₀, htr]
    exact isInvariantPerfectTensor_twoSpinSinglet
  refine ⟨I₀, hI₀_ne, hI₀_ipt, fun I hI ↦ ?_⟩
  have hstd : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf)
      (siteTransport (d := fun _ ↦ 1) V I) :=
    (isInvariantTensor_siteTransport_iff (d := fun _ ↦ 1) hV1 hint I).mpr hI
  obtain ⟨c, hc⟩ := exists_eq_smul_twoSpinSinglet_of_isInvariantTensor hstd
  refine ⟨c, ?_⟩
  have hzero : siteTransport (d := fun _ ↦ 1) V (I - c • I₀) = 0 := by
    rw [map_sub, map_smul, hc, htr, sub_self]
  exact sub_eq_zero.mp ((siteTransport_eq_zero_iff (d := fun _ ↦ 1) hV1 (I - c • I₀)).mp hzero)

/-- Existence of a nonzero 2-qubit `SU(2)`-invariant perfect tensor on `stdSpinHalf`. -/
theorem exists_nonzero_isInvariantPerfectTensor_two :
    ∃ (π : ∀ _ : Fin 2, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2)))
      (I : EuclideanSpace ℂ (Fin 2 → Fin 2)),
      (∀ i, Continuous (π i)) ∧
      (∀ i, ContRepresentation.IsUnitary (π i)) ∧
      (∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1))) ∧
      I ≠ 0 ∧ IsInvariantPerfectTensor (d := fun _ ↦ 1) π I :=
  ⟨fun _ ↦ stdSpinHalf, twoSpinSinglet, fun _ ↦ continuous_stdSpinHalf,
    fun _ ↦ isUnitary_stdSpinHalf, fun _ ↦ nonempty_equiv_stdSpinHalf_symPower_one,
    twoSpinSinglet_ne_zero, isInvariantPerfectTensor_twoSpinSinglet⟩

end TwoValentQubits

/-! ### 2. Scott Bound Bridge and Main No-Go Results -/

section NoGoQubitCodes

/-- General Scott bound bridge: any nontrivial even-valence perfect tensor on `n` legs of uniform
local dimension `d + 1 ≥ 2` satisfies `n ≤ 2 * ((d + 1) ^ 2 - 1)`. -/
theorem even_valence_le_scott_of_isPerfectTensor {n d : ℕ} (hd : 1 ≤ d) (heven : Even n)
    {I : EuclideanSpace ℂ (Fin n → Fin (d + 1))} (hI_ne : I ≠ 0)
    (hI : IsPerfectTensor (d := fun _ ↦ d) I) :
    n ≤ 2 * ((d + 1) ^ 2 - 1) := by
  let ψ : (Fin n → Fin (d + 1)) → ℂ := fun σ ↦ star (I.ofLp σ)
  have hψ0 : ψ ≠ 0 := by
    intro h0
    apply hI_ne
    ext σ
    have hσ := congrFun h0 σ
    simpa [ψ] using congrArg star hσ
  have hperf : ∀ S : Finset (Fin n), 2 * S.card ≤ Fintype.card (Fin n) →
      ∃ c : ℂ, Matrix.subsetMarginal S (Matrix.rankOneDensity ψ) = c • 1 := by
    intro S hS
    rw [Fintype.card_fin] at hS
    obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI S hS
    refine ⟨(l : ℂ), ?_⟩
    rw [subsetMarginal_rankOneDensity_conj_eq_bipartitionMatrix_gram]
    exact (bipartitionOp_adjoint_comp_eq_smul_iff S I (l : ℂ)).mp hl
  have hbound := Matrix.scottBound_even_of_isPerfectTensor (ι := Fin n)
    (α := fun _ ↦ Fin (d + 1)) (𝕜 := ℂ) (d := d + 1) (by omega)
    (fun _ ↦ Fintype.card_fin (d + 1)) (by simpa [Fintype.card_fin] using heven) hψ0 hperf
  simpa [Fintype.card_fin] using hbound

/-- Qubit Scott bound: any nontrivial even-valence perfect qubit tensor satisfies `n ≤ 6`. -/
theorem even_valence_le_six_of_isPerfectTensor_qubits {n : ℕ} (heven : Even n)
    {I : EuclideanSpace ℂ (Fin n → Fin 2)} (hI_ne : I ≠ 0)
    (hI : IsPerfectTensor (d := fun _ ↦ 1) I) :
    n ≤ 6 :=
  even_valence_le_scott_of_isPerfectTensor (d := 1) le_rfl heven hI_ne hI

/-- Every nontrivial `SU(2)`-invariant perfect qubit tensor of positive valence `0 < n` must
have valence `n = 2`. -/
theorem valence_eq_two_of_isInvariantPerfectTensor_qubits {n : ℕ} (hn : 0 < n)
    {π : ∀ _ : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I)
    (hI_ne : I ≠ 0) :
    n = 2 := by
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff _ I).mp hI
  have heven : Even n := even_of_isInvariantTensor_qubits hπe hI_inv hI_ne
  have hle6 : n ≤ 6 := even_valence_le_six_of_isPerfectTensor_qubits heven hI_ne hI_perf
  obtain ⟨k, hk⟩ := heven
  have hnk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hnk with hk1 | hk2 | hk3
  · omega
  · exfalso
    have h4 : n = 4 := by omega
    subst h4
    exact hI_ne (eq_zero_of_isInvariantPerfectTensor_four_qubits_uniform hπu hπe hI)
  · exfalso
    have h6 : n = 6 := by omega
    subst h6
    exact hI_ne (eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform hπu hπe hI)

/-- Every `SU(2)`-invariant perfect qubit tensor of valence `0 < n` with `n ≠ 2` vanishes
identically. -/
theorem eq_zero_of_isInvariantPerfectTensor_qubits {n : ℕ} (hn : 0 < n) (hn2 : n ≠ 2)
    {π : ∀ _ : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I) :
    I = 0 := by
  by_contra hI_ne
  exact hn2 (valence_eq_two_of_isInvariantPerfectTensor_qubits hn hπu hπe hI hI_ne)

/-- Main no-go result for invariant perfect qubit codes: for every valence `3 ≤ n` (in
particular `4 ≤ n`) and any unitary site representations `π i ≃ symPower 1`, every
`SU(2)`-invariant perfect qubit tensor vanishes identically. -/
theorem no_invariant_perfect_qubit_code {n : ℕ} (hn : 3 ≤ n)
    {π : ∀ _ : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I) :
    I = 0 :=
  eq_zero_of_isInvariantPerfectTensor_qubits (by omega) (by omega) hπu hπe hI

/-- Mixed-spin extension for even valence: if `Even n`, `0 < n`, `n ≠ 2`, and at least one leg
carries a qubit (`∃ i₀, d i₀ = 1`), then every `SU(2)`-invariant perfect tensor vanishes. -/
theorem eq_zero_of_isInvariantPerfectTensor_even_exists_qubit {n : ℕ}
    (heven : Even n) (hn : 0 < n) (hn2 : n ≠ 2) {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hq : ∃ i₀ : Fin n, d i₀ = 1)
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) :
    I = 0 := by
  by_contra hI_ne
  have hd : d = fun _ : Fin n ↦ 1 :=
    funext (all_qubits_of_even_valence_exists_qubit hπc hπu hπe heven hI hI_ne hq)
  subst hd
  exact hI_ne (eq_zero_of_isInvariantPerfectTensor_qubits hn hn2 hπu hπe hI)

end NoGoQubitCodes

/-! ### 3. Three-Valent Non-Vacuity Witness and Five-Wheel Six-Qubit Graph State -/

section SharpnessWitnesses

private def singletonTensorActionEquiv {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (i₀ : Fin n) :
    (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1)).toRepresentation.Equiv
      (π i₀).toRepresentation := by
  let idx : Fin (d i₀ + 1) ≃ (∀ i : ({i₀} : Finset (Fin n)), Fin (d i.1 + 1)) :=
    { toFun r i := Fin.cast (by rw [Finset.mem_singleton.mp i.2]) r
      invFun σ := σ ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv r := by simp
      right_inv σ := by
        funext ⟨i, hi⟩
        rcases Finset.mem_singleton.mp hi with rfl
        rfl }
  let e : EuclideanSpace ℂ (∀ i : ({i₀} : Finset (Fin n)), Fin (d i.1 + 1)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (d i₀ + 1)) :=
    { toFun v := WithLp.toLp 2 (v.ofLp ∘ idx)
      invFun w := WithLp.toLp 2 (w.ofLp ∘ idx.symm)
      left_inv v := by ext σ; simp [Function.comp_apply]
      right_inv w := by ext r; simp [Function.comp_apply]
      map_add' x y := by ext r; rfl
      map_smul' c x := by ext r; rfl }
  refine Representation.Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ ?_
  ext r
  have h1 : (e (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v)).ofLp r =
      ((Matrix.piKronecker fun i : ({i₀} : Finset (Fin n)) ↦
        siteMatrix (π i.1) g).toEuclideanLin v).ofLp (idx r) := by
    change (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v).ofLp (idx r) = _
    rw [tensorAction_apply]
  have h2 : (π i₀ g (e v)).ofLp r =
      ((siteMatrix (π i₀) g).toEuclideanLin (e v)).ofLp r := by
    rw [toEuclideanLin_siteMatrix]; rfl
  change (e (tensorAction (fun i : ({i₀} : Finset (Fin n)) ↦ π i.1) g v)).ofLp r =
    (π i₀ g (e v)).ofLp r
  rw [h1, h2, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
  rw [← Equiv.sum_comp idx]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i : ({i₀} : Finset (Fin n)), siteMatrix (π i.1) g (idx r i) (idx s i)) =
      siteMatrix (π i₀) g r s := by
    have huniv : (Finset.univ : Finset ({i₀} : Finset (Fin n))) =
        {⟨i₀, Finset.mem_singleton_self i₀⟩} := by
      ext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finset.mem_univ _⟩
    rw [huniv, Finset.prod_singleton]
    simp [idx]
  rw [hprod]
  rfl

/-- Sharpness witness for odd valence and mixed spins: there exist continuous unitary site
representations `π i ≃ symPower (![1, 1, 2] i)` and a **nonzero** 3-valent `SU(2)`-invariant
perfect tensor `I ≠ 0` on `1/2 ⊗ 1/2 ⊗ 1`. -/
theorem exists_nonzero_isInvariantPerfectTensor_fin_three :
    ∃ (π : ∀ i : Fin 3, ContRepresentation ℂ SU2
        (EuclideanSpace ℂ (Fin ((![1, 1, 2] : Fin 3 → ℕ) i + 1))))
      (I : EuclideanSpace ℂ (∀ i : Fin 3, Fin ((![1, 1, 2] : Fin 3 → ℕ) i + 1))),
      (∀ i, Continuous (π i)) ∧
      (∀ i, ContRepresentation.IsUnitary (π i)) ∧
      (∀ i, Nonempty ((π i).toRepresentation.Equiv
        (symPower ((![1, 1, 2] : Fin 3 → ℕ) i)))) ∧
      I ≠ 0 ∧ IsInvariantPerfectTensor π I := by
  let d : Fin 3 → ℕ := ![1, 1, 2]
  have hmodel : ∀ i : Fin 3,
      ∃ πi : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))),
        Continuous πi ∧ ContRepresentation.IsUnitary πi ∧
        Nonempty (πi.toRepresentation.Equiv (symPower (d i))) := by
    intro i
    obtain ⟨e, he⟩ :=
      ContRepresentation.exists_isUnitary_congr (symPowerModel (d i))
        (continuous_symPowerModel (d i))
    obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.mp
      ⟨(symPowerModel (d i)).congrEquiv e⟩
    exact ⟨ContinuousLinearEquiv.congr e (symPowerModel (d i)),
      ContinuousLinearEquiv.continuous_congr e (continuous_symPowerModel (d i)),
      he, ⟨φ.symm.trans (symPowerModelEquiv (d i)).symm⟩⟩
  choose π hπc hπu hπe using hmodel
  let A : Finset (Fin 3) := {2}
  have hU_ex : ∀ i : A, ∃ U : Matrix (Fin (d i.1 + 1)) (Fin (d i.1 + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (siteMatrix (π i.1) g)ᵀ * U * siteMatrix (π i.1) g = U :=
    fun i ↦ exists_unitary_invariantForm_matrix (π i.1) (hπu i.1) (hπe i.1)
  choose U _ hU2 hUinv using hU_ex
  obtain ⟨W, _, ⟨eW⟩⟩ := exists_irreducible_subrepresentation_sum_spin
    (π := fun i : {i : Fin 3 // i ∉ A} ↦ π i.1)
    (fun i ↦ hπc i.1) (fun i ↦ hπu i.1) (fun i ↦ hπe i.1)
  have hsum2 : (∑ i : {i : Fin 3 // i ∉ A}, d i.1) = 2 := by decide
  have liftEquiv {m₁ m₂ : ℕ} (hm : m₁ = m₂)
      (e : W.toRepresentation.Equiv (symPower m₁)) :
      W.toRepresentation.Equiv (symPower m₂) := by
    subst hm; exact e
  have eW2 : W.toRepresentation.Equiv (symPower 2) := liftEquiv hsum2 eW
  have eA2 : (tensorAction (fun i : A ↦ π i.1)).toRepresentation.Equiv (symPower 2) :=
    (singletonTensorActionEquiv π 2).trans (hπe 2).some
  let φ : (tensorAction (fun i : A ↦ π i.1)).toRepresentation.Equiv W.toRepresentation :=
    eA2.trans eW2.symm
  let T : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : {i : Fin 3 // i ∉ A}, Fin (d i.1 + 1)) :=
    W.toSubmodule.subtype ∘ₗ φ.toLinearMap
  have hUA2 : Matrix.piKronecker U * (Matrix.piKronecker U)ᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ U i * (U i)ᴴ) = fun _ ↦ 1 from funext hU2, Matrix.piKronecker_one]
  let M := Matrix.toEuclideanLin.symm (T ∘ₗ (Matrix.piKronecker U)ᴴ.toEuclideanLin)
  let I : EuclideanSpace ℂ (∀ i : Fin 3, Fin (d i + 1)) :=
    WithLp.toLp 2 fun σ ↦ M (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).2
      (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).1
  have hbM : bipartitionMatrix A I = M := by ext b a; simp [I, bipartitionMatrix_apply]
  have hJ_eq : intertwinerOfTensor A U I = T := by
    rw [intertwinerOfTensor_def, bipartitionOp_def, hbM, Matrix.toEuclideanLin.apply_symm_apply,
      LinearMap.comp_assoc, ← Matrix.toLpLin_mul_same,
      mul_eq_one_comm.mp hUA2, Matrix.toLpLin_one, LinearMap.comp_id]
  have hT_ne : T ≠ 0 := by
    intro hT0
    let v₀ : EuclideanSpace ℂ (∀ i : A, Fin (d i.1 + 1)) :=
      EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ)
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      simpa [v₀] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v.ofLp (fun _ ↦ 0)) h0
    have hφ0 : φ v₀ = 0 := Subtype.ext (LinearMap.congr_fun hT0 v₀)
    exact hv₀ (φ.injective (hφ0.trans (map_zero φ).symm))
  have hI_ne : I ≠ 0 :=
    fun hI0 ↦ hT_ne (hJ_eq ▸ (intertwinerOfTensor_eq_zero_iff A hU2 I).mpr hI0)
  have hI_inv : IsInvariantTensor π I := by
    rw [isInvariantTensor_iff_intertwinerOfTensor A hU2 hUinv I, hJ_eq]
    intro g
    refine LinearMap.ext fun v ↦ ?_
    exact congrArg Subtype.val
      (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v)
  have hI_perf : IsPerfectTensor I :=
    isPerfectTensor_of_isInvariantTensor_fin_three hπu hπe hI_inv
  exact ⟨π, I, hπc, hπu, hπe, hI_ne, (isInvariantPerfectTensor_iff π I).mpr ⟨hI_inv, hI_perf⟩⟩

/-- Unnormalized 5-wheel 6-qubit graph state (`AME(6, 2)`) on `EuclideanSpace ℂ (Fin 6 → Fin 2)`,
with hub vertex `0` and 5-cycle `1—2—3—4—5—1`. -/
def wheelFiveQubitState : EuclideanSpace ℂ (Fin 6 → Fin 2) :=
  WithLp.toLp 2 fun τ ↦
    (-1 : ℂ) ^
      ((τ 0).val * ((τ 1).val + (τ 2).val + (τ 3).val + (τ 4).val + (τ 5).val) +
        (τ 1).val * (τ 2).val + (τ 2).val * (τ 3).val + (τ 3).val * (τ 4).val +
        (τ 4).val * (τ 5).val + (τ 5).val * (τ 1).val)

/-- Definitional expansion of `wheelFiveQubitState`. -/
theorem wheelFiveQubitState_def :
    wheelFiveQubitState = WithLp.toLp 2 fun τ ↦
      (-1 : ℂ) ^
        ((τ 0).val * ((τ 1).val + (τ 2).val + (τ 3).val + (τ 4).val + (τ 5).val) +
          (τ 1).val * (τ 2).val + (τ 2).val * (τ 3).val + (τ 3).val * (τ 4).val +
          (τ 4).val * (τ 5).val + (τ 5).val * (τ 1).val) := by
  rfl

/-- Entrywise evaluation of `wheelFiveQubitState`. -/
@[simp, grind =]
theorem wheelFiveQubitState_apply (τ : Fin 6 → Fin 2) :
    wheelFiveQubitState.ofLp τ =
      (-1 : ℂ) ^
        ((τ 0).val * ((τ 1).val + (τ 2).val + (τ 3).val + (τ 4).val + (τ 5).val) +
          (τ 1).val * (τ 2).val + (τ 2).val * (τ 3).val + (τ 3).val * (τ 4).val +
          (τ 4).val * (τ 5).val + (τ 5).val * (τ 1).val) := by
  rfl

/-- `wheelFiveQubitState` is nonzero. -/
theorem wheelFiveQubitState_ne_zero : wheelFiveQubitState ≠ 0 := by
  intro h0
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 6 → Fin 2) ↦ v.ofLp (fun _ ↦ 0)) h0
  simp [wheelFiveQubitState_apply] at h

private def wheelAdj : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of
    ![![0, 1, 1, 1, 1, 1],
      ![1, 0, 1, 0, 0, 1],
      ![1, 1, 0, 1, 0, 0],
      ![1, 0, 1, 0, 1, 0],
      ![1, 0, 0, 1, 0, 1],
      ![1, 1, 0, 0, 1, 0]]

private def wheelQuad (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 * (x 1 + x 2 + x 3 + x 4 + x 5) +
    x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 1

private lemma wheelQuad_add (u v : Fin 6 → ZMod 2) :
    wheelQuad (u + v) =
      wheelQuad u + wheelQuad v + ∑ j : Fin 6, v j * ∑ i : Fin 6, wheelAdj j i * u i := by
  simp [wheelQuad, wheelAdj, Fin.sum_univ_six]
  ring

private lemma wheelQuad_self_add (x : Fin 6 → ZMod 2) : wheelQuad x + wheelQuad x = 0 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h2 _

private def signZMod2 (z : ZMod 2) : ℂ :=
  if z = 0 then 1 else -1

private lemma signZMod2_zero : signZMod2 0 = 1 := by simp [signZMod2]

private lemma signZMod2_one : signZMod2 1 = -1 := by
  simp [signZMod2, show (1 : ZMod 2) ≠ 0 by decide]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  exact h z

private lemma signZMod2_add (x y : ZMod 2) : signZMod2 (x + y) = signZMod2 x * signZMod2 y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one y with rfl | rfl
  · simp [signZMod2_zero]
  · simp [signZMod2_zero]
  · simp [signZMod2_zero]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, signZMod2_zero, signZMod2_one]; norm_num

private lemma signZMod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZMod2 (∑ i ∈ s, f i) = ∏ i ∈ s, signZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signZMod2_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signZMod2_add, ih]

private lemma star_signZMod2 (z : ZMod 2) : star (signZMod2 z) = signZMod2 z := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [signZMod2_zero]
  · simp [signZMod2_one]

private lemma neg_one_pow_nat_eq_signZMod2 (n : ℕ) :
    (-1 : ℂ) ^ n = signZMod2 (n : ZMod 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hz : ((2 * k : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rw [hz, signZMod2_zero, pow_mul]
    norm_num
  · have hz : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
        zero_mul, zero_add, Nat.cast_one]
    rw [hz, pow_add, pow_mul, signZMod2_one]
    norm_num

private lemma sum_fin2_signZMod2_mul (w : ZMod 2) :
    (∑ x : Fin 2, signZMod2 ((x.val : ZMod 2) * w)) = if w = 0 then (2 : ℂ) else 0 := by
  rcases zmod2_eq_zero_or_one w with rfl | rfl
  · simp [signZMod2_zero]
  · simp [Fin.sum_univ_two, signZMod2_zero, signZMod2_one, show (1 : ZMod 2) ≠ 0 by decide]

private def wheelAdjNat : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of
    ![![0, 1, 1, 1, 1, 1],
      ![1, 0, 1, 0, 0, 1],
      ![1, 1, 0, 1, 0, 0],
      ![1, 0, 1, 0, 1, 0],
      ![1, 0, 0, 1, 0, 1],
      ![1, 1, 0, 0, 1, 0]]

private lemma wheelAdj_eq_cast (j i : Fin 6) :
    wheelAdj j i = (wheelAdjNat j i : ZMod 2) := by
  fin_cases j <;> fin_cases i <;> rfl

private lemma wheelAdjNat_weight_ge_four (x₀ x₁ x₂ x₃ x₄ x₅ : Fin 2)
    (hx : x₀.val ≠ 0 ∨ x₁.val ≠ 0 ∨ x₂.val ≠ 0 ∨ x₃.val ≠ 0 ∨ x₄.val ≠ 0 ∨ x₅.val ≠ 0) :
    4 ≤ (Finset.univ.filter fun k : Fin 6 ↦
      (![x₀, x₁, x₂, x₃, x₄, x₅] k).val ≠ 0 ∨
        (∑ i : Fin 6, wheelAdjNat k i *
          (![x₀, x₁, x₂, x₃, x₄, x₅] i).val) % 2 ≠ 0).card := by
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;>
    fin_cases x₅ <;>
    first
    | exact absurd hx (by decide)
    | decide

private lemma wheelAdj_full_column_rank (A : Finset (Fin 6)) (hA : 2 * A.card ≤ 6)
    (u : Fin 6 → ZMod 2) (hu_supp : ∀ i ∉ A, u i = 0) (hu_ne : u ≠ 0) :
    ∃ j : Fin 6, j ∉ A ∧ (∑ i : Fin 6, wheelAdj j i * u i) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let x : Fin 6 → Fin 2 := fun k ↦ ⟨(u k).val, ZMod.val_lt (u k)⟩
  have hux : ∀ k : Fin 6, u k = ((x k).val : ZMod 2) :=
    fun k ↦ (ZMod.natCast_zmod_val (u k)).symm
  have hzero : ∀ k : Fin 6, u k = 0 ↔ (x k).val = 0 :=
    fun k ↦ (ZMod.val_eq_zero (u k)).symm
  have hmul : ∀ k : Fin 6, (∑ i : Fin 6, wheelAdj k i * u i) =
      (((∑ i : Fin 6, wheelAdjNat k i * (x i).val) : ℕ) : ZMod 2) := fun k ↦ by
    simp only [wheelAdj_eq_cast, hux, Nat.cast_sum, Nat.cast_mul]
  have hmul0 : ∀ k : Fin 6,
      (∑ i : Fin 6, wheelAdj k i * u i) = 0 ↔
        (∑ i : Fin 6, wheelAdjNat k i * (x i).val) % 2 = 0 := fun k ↦ by
    rw [hmul k, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  let S : Finset (Fin 6) := Finset.univ.filter fun k : Fin 6 ↦
    (x k).val ≠ 0 ∨ (∑ i : Fin 6, wheelAdjNat k i * (x i).val) % 2 ≠ 0
  have hSA : S ⊆ A := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hxk | hmk⟩
    · by_contra hkA; exact hxk ((hzero k).mp (hu_supp k hkA))
    · by_contra hkA; exact hmk ((hmul0 k).mp (hnone k hkA))
  have hScard : S.card ≤ 3 := (Finset.card_le_card hSA).trans (by omega)
  have hx_vec : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by ext k; fin_cases k <;> rfl
  have hne_coords : (x 0).val ≠ 0 ∨ (x 1).val ≠ 0 ∨ (x 2).val ≠ 0 ∨
      (x 3).val ≠ 0 ∨ (x 4).val ≠ 0 ∨ (x 5).val ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hu_ne
    ext k
    fin_cases k <;> exact (hzero _).mpr (by simp [hc])
  have h4 := wheelAdjNat_weight_ge_four (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hne_coords
  rw [← hx_vec] at h4
  change 4 ≤ S.card at h4
  omega

/-- `wheelFiveQubitState` is a perfect 6-qubit tensor (`IsPerfectTensor wheelFiveQubitState`),
satisfying `(I_A)† I_A = 2 ^ (6 - |A|) • 1` for every bipartition `2 * A.card ≤ 6`. -/
theorem isPerfectTensor_wheelFiveQubitState :
    IsPerfectTensor (d := fun _ ↦ 1) wheelFiveQubitState := by
  rw [isPerfectTensor_iff]
  intro A hA
  refine ⟨(2 : ℝ) ^ (6 - A.card), ?_⟩
  rw [bipartitionOp_adjoint_comp_eq_smul_iff (d := fun _ ↦ 1)]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bipartitionMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let a₀ : Fin 6 → ZMod 2 := fun i ↦ if hi : i ∈ A then ((a ⟨i, hi⟩).val : ZMod 2) else 0
  let b₀ : Fin 6 → ZMod 2 := fun i ↦ if hi : i ∈ A then ((b ⟨i, hi⟩).val : ZMod 2) else 0
  let u : Fin 6 → ZMod 2 := a₀ + b₀
  let w : {j : Fin 6 // j ∉ A} → ZMod 2 := fun j ↦ ∑ i : Fin 6, wheelAdj j.1 i * u i
  have hterm (c : {j : Fin 6 // j ∉ A} → Fin 2) :
      star (wheelFiveQubitState.ofLp
          ((bipartitionEquiv A (fun _ ↦ Fin 2)).symm (a, c))) *
        wheelFiveQubitState.ofLp
          ((bipartitionEquiv A (fun _ ↦ Fin 2)).symm (b, c)) =
      signZMod2 (wheelQuad a₀ + wheelQuad b₀) *
        ∏ j : {j : Fin 6 // j ∉ A}, signZMod2 (((c j).val : ZMod 2) * w j) := by
    let c₀ : Fin 6 → ZMod 2 := fun j ↦ if hj : j ∉ A then ((c ⟨j, hj⟩).val : ZMod 2) else 0
    have hτa : (fun i : Fin 6 ↦
        (((bipartitionEquiv A (fun _ ↦ Fin 2)).symm (a, c) i).val : ZMod 2)) = a₀ + c₀ := by
      ext i
      by_cases hi : i ∈ A
      · simp [a₀, c₀, hi]
      · simp [a₀, c₀, hi]
    have hτb : (fun i : Fin 6 ↦
        (((bipartitionEquiv A (fun _ ↦ Fin 2)).symm (b, c) i).val : ZMod 2)) = b₀ + c₀ := by
      ext i
      by_cases hi : i ∈ A
      · simp [b₀, c₀, hi]
      · simp [b₀, c₀, hi]
    have hval : ∀ τ : Fin 6 → Fin 2,
        wheelFiveQubitState.ofLp τ =
          signZMod2 (wheelQuad fun i ↦ ((τ i).val : ZMod 2)) := fun τ ↦ by
      rw [wheelFiveQubitState_apply, neg_one_pow_nat_eq_signZMod2]
      congr 1
      simp only [wheelQuad, Nat.cast_add, Nat.cast_mul]
    rw [hval, hval, hτa, hτb, star_signZMod2, ← signZMod2_add, wheelQuad_add a₀ c₀,
      wheelQuad_add b₀ c₀]
    have hquad_sum :
        (wheelQuad a₀ + wheelQuad c₀ + ∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * a₀ i) +
          (wheelQuad b₀ + wheelQuad c₀ + ∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * b₀ i) =
        (wheelQuad a₀ + wheelQuad b₀) +
          ∑ j : {j : Fin 6 // j ∉ A}, ((c j).val : ZMod 2) * w j := by
      have hcc : wheelQuad c₀ + wheelQuad c₀ = 0 := wheelQuad_self_add c₀
      have hlin : (∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * a₀ i) +
            (∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * b₀ i) =
          ∑ j : {j : Fin 6 // j ∉ A}, ((c j).val : ZMod 2) * w j := by
        rw [← Finset.sum_add_distrib]
        have hcomb : (∑ j : Fin 6, (c₀ j * (∑ i : Fin 6, wheelAdj j i * a₀ i) +
              c₀ j * (∑ i : Fin 6, wheelAdj j i * b₀ i))) =
            ∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * u i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [u]; simp only [Pi.add_apply]; ring
        rw [hcomb, ← Equiv.sum_comp (Equiv.sumCompl (fun j : Fin 6 ↦ j ∉ A)),
          Fintype.sum_sum_type]
        simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
        have hleft : (∑ j : {j : Fin 6 // j ∉ A},
              c₀ j.1 * ∑ i : Fin 6, wheelAdj j.1 i * u i) =
            ∑ j : {j : Fin 6 // j ∉ A}, ((c j).val : ZMod 2) * w j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [c₀, w, j.2]
        have hright : (∑ j : {j : Fin 6 // ¬ j ∉ A},
              c₀ j.1 * ∑ i : Fin 6, wheelAdj j.1 i * u i) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [c₀, j.2]
        rw [hleft, hright, add_zero]
      calc (wheelQuad a₀ + wheelQuad c₀ +
              ∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * a₀ i) +
            (wheelQuad b₀ + wheelQuad c₀ +
              ∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * b₀ i)
          = (wheelQuad a₀ + wheelQuad b₀) + (wheelQuad c₀ + wheelQuad c₀) +
              ((∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * a₀ i) +
                (∑ j : Fin 6, c₀ j * ∑ i : Fin 6, wheelAdj j i * b₀ i)) := by ring
        _ = (wheelQuad a₀ + wheelQuad b₀) +
              ∑ j : {j : Fin 6 // j ∉ A}, ((c j).val : ZMod 2) * w j := by
          rw [hcc, add_zero, hlin]
    rw [hquad_sum, signZMod2_add, signZMod2_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun j (x : Fin 2) ↦ signZMod2 ((x.val : ZMod 2) * w j)]
  simp_rw [sum_fin2_signZMod2_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hu0 : u = 0 := by
      ext i
      dsimp only [u, a₀, b₀]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      by_cases hi : i ∈ A
      · simp [hi, h2]
      · simp [hi]
    have hq0 : wheelQuad a₀ + wheelQuad a₀ = 0 := wheelQuad_self_add a₀
    have hw0 : ∀ j : {j : Fin 6 // j ∉ A}, w j = 0 := fun j ↦ by simp [w, hu0]
    rw [hq0, signZMod2_zero, one_mul]
    simp only [hw0, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe]
    push_cast; rfl
  · simp only [hab, ↓reduceIte, mul_zero]
    have hu_supp : ∀ i ∉ A, u i = 0 := fun i hi ↦ by simp [u, a₀, b₀, hi]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hab
      funext ⟨i, hi⟩
      have hui := congrFun hu0 i
      simp only [u, Pi.add_apply, Pi.zero_apply, a₀, b₀, hi, ↓reduceDIte] at hui
      have hz : ∀ x y : Fin 2, ((x.val : ZMod 2) + (y.val : ZMod 2) = 0) → x = y := by
        intro x y h
        fin_cases x <;> fin_cases y <;> simp at h ⊢
      exact hz _ _ hui
    obtain ⟨j₀, hj₀, hne⟩ := wheelAdj_full_column_rank A hA u hu_supp hu_ne
    have hprod0 : (∏ j : {j : Fin 6 // j ∉ A}, if w j = 0 then (2 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀⟩) (by simp [w, hne])
    rw [hprod0, mul_zero]

/-- `wheelFiveQubitState` is not `SU(2)`-invariant under any continuous unitary spin-`1/2` site
representations `π i ≃ symPower 1`. -/
theorem not_isInvariantTensor_wheelFiveQubitState
    {π : ∀ _ : Fin 6, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1))) :
    ¬ IsInvariantTensor (d := fun _ ↦ 1) π wheelFiveQubitState := by
  intro hinv
  exact wheelFiveQubitState_ne_zero
    (eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform hπu hπe
      ((isInvariantPerfectTensor_iff _ _).mpr ⟨hinv, isPerfectTensor_wheelFiveQubitState⟩))

/-- Specialization of `not_isInvariantTensor_wheelFiveQubitState` to `stdSpinHalf`. -/
theorem not_isInvariantTensor_wheelFiveQubitState_stdSpinHalf :
    ¬ IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) wheelFiveQubitState :=
  not_isInvariantTensor_wheelFiveQubitState
    (fun _ ↦ isUnitary_stdSpinHalf) (fun _ ↦ nonempty_equiv_stdSpinHalf_symPower_one)

end SharpnessWitnesses

end Papers.arxiv_2210_02483
