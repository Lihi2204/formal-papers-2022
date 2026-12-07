module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v2), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2210_02483.Repartitions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Nonexistence of Six-Valent Invariant Perfect Qubit Tensors

This module formalizes Theorem 5.1 (`Chapters/nogo.tex`, ) and Appendix E
(`Chapters/no_6v.tex`, ) of Mansuroglu and Sahlmann (`arXiv:2210.02483v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_02483.sixSpinMax`, `Papers.arxiv_2210_02483.sixSpinDU`,
  `Papers.arxiv_2210_02483.sixSpinUD`, `Papers.arxiv_2210_02483.sixB33`,
  `Papers.arxiv_2210_02483.sixB11`, `Papers.arxiv_2210_02483.sixB10`,
  `Papers.arxiv_2210_02483.sixB01`, `Papers.arxiv_2210_02483.sixB00`,
  `Papers.arxiv_2210_02483.sixBridgeEquiv`:
  the 3 spin-coupling paths on 3 qubits, the 5 balanced bridge-basis indices in `BridgeIndex 2 2`,
  and their `thetaVal` / `thetaConcat` evaluations (`4, 9/2, 6, 6, 8`).
* `Papers.arxiv_2210_02483.six_master_equations`,
  `Papers.arxiv_2210_02483.six_master_norm_relations`,
  `Papers.arxiv_2210_02483.exists_six_master_polar_params`:
  solution of the 4 six-valent master equations and unconditional polar parameterization.
* `Papers.arxiv_2210_02483.repartMatrix_swap25_sixBridge`,
  `Papers.arxiv_2210_02483.six_repart_swap25_forces`,
  `Papers.arxiv_2210_02483.repartMatrix_swap35_sixBridge`,
  `Papers.arxiv_2210_02483.repartMatrix_swap23_sixBridge`,
  `Papers.arxiv_2210_02483.noSixValent_second_repart_matrix_ne_paperRHS`:
  explicit bridge repartition matrices for `P* = Equiv.swap 2 5`, `S = Equiv.swap 3 5`, and
  `S * P* * S = Equiv.swap 2 3`, parameter reduction under `P*`, and verification of the
  arithmetic discrepancy in the final matrix of Appendix E eq. (E.22).
* `Papers.arxiv_2210_02483.no_nonzero_satisfiesAlgIPT_two`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_six_stdSpinHalf`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_six_qubits_irred`:
  nonexistence of nontrivial 6-valent `SU(2)`-invariant perfect qubit tensors.

## Source correspondence

* `Chapters/nogo.tex`:
  - Theorem 5.1: `eq_zero_of_isInvariantPerfectTensor_six_stdSpinHalf`,
    `eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform`,
    `eq_zero_of_isInvariantPerfectTensor_six_qubits_irred`.
* `Chapters/no_6v.tex`:
  - Eq. : `sixB33`, `sixB11`, `sixB10`, `sixB01`, `sixB00`,
    `sixBridgeEquiv`.
  - Eqs. – and
    –:
    `six_master_equations`, `six_master_norm_relations`, `exists_six_master_polar_params`.
  - Eq.  and `P*` constraint equations (E.13)–(E.19):
    `repartMatrix_swap25_sixBridge`, `six_repart_swap25_forces`.
  - Second repartition eq. (E.22) and contradiction: `repartMatrix_swap35_sixBridge`,
    `repartMatrix_swap23_sixBridge`, `noSixValent_second_repart_matrix_ne_paperRHS`.

## Formalization Notes

* In Appendix E (`Chapters/no_6v.tex`, eq. (E.22), lines 97–149, RHS lines 134–148 of
  `arXiv:2210.02483v2`), the evaluated product `S * P* * S` omits the right factor `S` on the
  second and fifth rows (matching Rows 2 and 5 of `S * P*` itself), displaying
  `(4/9, -1/6, -1, 0, 0)` instead of `(4/9, 5/6, -1/3, 0, 0)` and `(0, 0, 0, -3/4, -1/2)` instead
  of `(0, 0, 0, 3/4, 1/2)`. The fourth row `(0, 0, 0, -1/2, 1)` used to obtain the final
  contradiction `0 = c̃̃_{(0,1/2,1)} = c_{(0,1/2,0)}` is unaffected and holds identically
  (`noSixValent_second_repart_matrix_ne_paperRHS`).
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Six-Valent Bridge Basis and Theta Evaluations -/

section SixBridgeBasis

/-- Maximal spin-`3/2` coupling path on three spin-`1/2` legs. -/
def sixSpinMax : SpinPath 2 3 :=
  .up (.up .base)

/-- Definitional expansion of `sixSpinMax`. -/
theorem sixSpinMax_def : sixSpinMax = .up (.up .base) := by rfl

theorem sixSpinMax_eq_maxSpinPath : sixSpinMax = maxSpinPath 2 := by
  simp [sixSpinMax_def]

/-- Spin-`1/2` coupling path on three qubits going through intermediate spin `1` then down. -/
def sixSpinDU : SpinPath 2 1 :=
  .down (.up .base)

/-- Definitional expansion of `sixSpinDU`. -/
theorem sixSpinDU_def : sixSpinDU = .down (.up .base) := by rfl

/-- Spin-`1/2` coupling path on three qubits going through intermediate spin `0` then up. -/
def sixSpinUD : SpinPath 2 1 :=
  .up (.down .base)

/-- Definitional expansion of `sixSpinUD`. -/
theorem sixSpinUD_def : sixSpinUD = .up (.down .base) := by rfl

@[simp]
theorem thetaVal_sixSpinMax : thetaVal sixSpinMax = 4 := by
  rw [sixSpinMax_eq_maxSpinPath, thetaVal_maxSpinPath]
  norm_num

@[simp]
theorem thetaVal_sixSpinDU : thetaVal sixSpinDU = 3 := by
  rw [sixSpinDU_def, thetaVal_down, thetaVal_up, thetaVal_base]
  norm_num

@[simp]
theorem thetaVal_sixSpinUD : thetaVal sixSpinUD = 4 := by
  rw [sixSpinUD_def, thetaVal_up, thetaVal_down, thetaVal_base]
  norm_num

theorem sixSpinDU_ne_sixSpinUD : sixSpinDU ≠ sixSpinUD := by
  intro h
  have hθ := congrArg thetaVal h
  rw [thetaVal_sixSpinDU, thetaVal_sixSpinUD] at hθ
  norm_num at hθ

/-- Every spin-`3/2` path on 3 qubits equals `sixSpinMax`. -/
theorem eq_sixSpinMax (p : SpinPath 2 3) : p = sixSpinMax := by
  rw [sixSpinMax_eq_maxSpinPath]
  exact eq_maxSpinPath p

/-- Every spin-`1/2` path on 3 qubits equals `sixSpinDU` or `sixSpinUD`. -/
theorem eq_sixSpinDU_or_sixSpinUD (p : SpinPath 2 1) : p = sixSpinDU ∨ p = sixSpinUD := by
  cases p with
  | up q =>
    cases q with
    | down q' => cases q'; right; rfl
  | down q =>
    cases q with
    | up q' => cases q'; left; rfl
    | down q' => cases q'

/-- Only doubled spins `1` and `3` are inhabited by `SpinPath 2 d`. -/
theorem isEmpty_spinPath_two_of_ne {d : ℕ} (hd1 : d ≠ 1) (hd3 : d ≠ 3) :
    IsEmpty (SpinPath 2 d) := by
  refine ⟨fun p ↦ ?_⟩
  cases p with
  | up q =>
    cases q with
    | up q' => cases q'; exact hd3 rfl
    | down q' => cases q'; exact hd1 rfl
  | down q =>
    cases q with
    | up q' => cases q'; exact hd1 rfl
    | down q' => cases q'

theorem sum_spinPath_two_one {M : Type*} [AddCommMonoid M] (f : SpinPath 2 1 → M) :
    (∑ j : SpinPath 2 1, f j) = f sixSpinDU + f sixSpinUD := by
  have huniv : (Finset.univ : Finset (SpinPath 2 1)) = {sixSpinDU, sixSpinUD} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_sixSpinDU_or_sixSpinUD p
  rw [huniv, Finset.sum_pair sixSpinDU_ne_sixSpinUD]

theorem sum_spinPath_two_three {M : Type*} [AddCommMonoid M] (f : SpinPath 2 3 → M) :
    (∑ j : SpinPath 2 3, f j) = f sixSpinMax := by
  have huniv : (Finset.univ : Finset (SpinPath 2 3)) = {sixSpinMax} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact eq_sixSpinMax p
  rw [huniv, Finset.sum_singleton]

/-- Balanced six-valent bridge index `(1, 3/2, 1)`. -/
def sixB33 : BridgeIndex 2 2 := ⟨3, sixSpinMax, sixSpinMax⟩

/-- Balanced six-valent bridge index `(1, 1/2, 1)`. -/
def sixB11 : BridgeIndex 2 2 := ⟨1, sixSpinDU, sixSpinDU⟩

/-- Balanced six-valent bridge index `(1, 1/2, 0)`. -/
def sixB10 : BridgeIndex 2 2 := ⟨1, sixSpinDU, sixSpinUD⟩

/-- Balanced six-valent bridge index `(0, 1/2, 1)`. -/
def sixB01 : BridgeIndex 2 2 := ⟨1, sixSpinUD, sixSpinDU⟩

/-- Balanced six-valent bridge index `(0, 1/2, 0)`. -/
def sixB00 : BridgeIndex 2 2 := ⟨1, sixSpinUD, sixSpinUD⟩

theorem sixB33_def : sixB33 = ⟨3, sixSpinMax, sixSpinMax⟩ := by rfl
theorem sixB11_def : sixB11 = ⟨1, sixSpinDU, sixSpinDU⟩ := by rfl
theorem sixB10_def : sixB10 = ⟨1, sixSpinDU, sixSpinUD⟩ := by rfl
theorem sixB01_def : sixB01 = ⟨1, sixSpinUD, sixSpinDU⟩ := by rfl
theorem sixB00_def : sixB00 = ⟨1, sixSpinUD, sixSpinUD⟩ := by rfl

@[simp]
theorem thetaConcat_sixB33 : thetaConcat sixB33 = 4 := by
  rw [sixB33_def, thetaConcat_apply, thetaVal_sixSpinMax]
  norm_num

@[simp]
theorem thetaConcat_sixB11 : thetaConcat sixB11 = 9 / 2 := by
  rw [sixB11_def, thetaConcat_apply, thetaVal_sixSpinDU]
  norm_num

@[simp]
theorem thetaConcat_sixB10 : thetaConcat sixB10 = 6 := by
  rw [sixB10_def, thetaConcat_apply, thetaVal_sixSpinDU, thetaVal_sixSpinUD]
  norm_num

@[simp]
theorem thetaConcat_sixB01 : thetaConcat sixB01 = 6 := by
  rw [sixB01_def, thetaConcat_apply, thetaVal_sixSpinUD, thetaVal_sixSpinDU]
  norm_num

@[simp]
theorem thetaConcat_sixB00 : thetaConcat sixB00 = 8 := by
  rw [sixB00_def, thetaConcat_apply, thetaVal_sixSpinUD]
  norm_num

private lemma sixBridge_exhaustive (p : BridgeIndex 2 2) :
    p = sixB33 ∨ p = sixB11 ∨ p = sixB10 ∨ p = sixB01 ∨ p = sixB00 := by
  rcases p with ⟨d, j, k⟩
  have hd : d = 1 ∨ d = 3 := by
    by_contra h
    push Not at h
    exact (isEmpty_spinPath_two_of_ne h.1 h.2).false j
  rcases hd with rfl | rfl
  · rcases eq_sixSpinDU_or_sixSpinUD j with rfl | rfl <;>
      rcases eq_sixSpinDU_or_sixSpinUD k with rfl | rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; rfl
  · rw [eq_sixSpinMax j, eq_sixSpinMax k]
    left; rfl

/-- Canonical equivalence ordering the 5 balanced six-valent bridge basis indices. -/
def sixBridgeEquiv : Fin 5 ≃ BridgeIndex 2 2 where
  toFun
    | 0 => sixB33
    | 1 => sixB11
    | 2 => sixB10
    | 3 => sixB01
    | 4 => sixB00
  invFun
    | ⟨3, .up (.up .base), .up (.up .base)⟩ => 0
    | ⟨1, .down (.up .base), .down (.up .base)⟩ => 1
    | ⟨1, .down (.up .base), .up (.down .base)⟩ => 2
    | ⟨1, .up (.down .base), .down (.up .base)⟩ => 3
    | ⟨1, .up (.down .base), .up (.down .base)⟩ => 4
    | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases sixBridge_exhaustive p with rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem sixBridgeEquiv_zero : sixBridgeEquiv 0 = sixB33 := by rfl
@[simp] theorem sixBridgeEquiv_one : sixBridgeEquiv 1 = sixB11 := by rfl
@[simp] theorem sixBridgeEquiv_two : sixBridgeEquiv 2 = sixB10 := by rfl
@[simp] theorem sixBridgeEquiv_three : sixBridgeEquiv 3 = sixB01 := by rfl
@[simp] theorem sixBridgeEquiv_four : sixBridgeEquiv 4 = sixB00 := by rfl

@[simp] theorem sixBridgeEquiv_symm_sixB33 : sixBridgeEquiv.symm sixB33 = 0 :=
  sixBridgeEquiv.symm_apply_eq.mpr sixBridgeEquiv_zero.symm
@[simp] theorem sixBridgeEquiv_symm_sixB11 : sixBridgeEquiv.symm sixB11 = 1 :=
  sixBridgeEquiv.symm_apply_eq.mpr sixBridgeEquiv_one.symm
@[simp] theorem sixBridgeEquiv_symm_sixB10 : sixBridgeEquiv.symm sixB10 = 2 :=
  sixBridgeEquiv.symm_apply_eq.mpr sixBridgeEquiv_two.symm
@[simp] theorem sixBridgeEquiv_symm_sixB01 : sixBridgeEquiv.symm sixB01 = 3 :=
  sixBridgeEquiv.symm_apply_eq.mpr sixBridgeEquiv_three.symm
@[simp] theorem sixBridgeEquiv_symm_sixB00 : sixBridgeEquiv.symm sixB00 = 4 :=
  sixBridgeEquiv.symm_apply_eq.mpr sixBridgeEquiv_four.symm

theorem sum_bridgeIndex_two_two {M : Type*} [AddCommMonoid M] (f : BridgeIndex 2 2 → M) :
    (∑ p : BridgeIndex 2 2, f p) =
      f sixB33 + f sixB11 + f sixB10 + f sixB01 + f sixB00 := by
  rw [← Equiv.sum_comp sixBridgeEquiv, Fin.sum_univ_five]
  simp only [sixBridgeEquiv_zero, sixBridgeEquiv_one, sixBridgeEquiv_two,
    sixBridgeEquiv_three, sixBridgeEquiv_four]

end SixBridgeBasis

/-! ### 2. Solution of the Six-Valent Master Equations -/

section SixMasterEquations

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, mul_comm, RCLike.conj_mul]
  norm_cast

/-- Derivation of the 4 six-valent master equations from any vector satisfying the balanced
master equation identities. -/
theorem six_master_equations_of_master {c : BridgeIndex 2 2 → ℂ} {l : ℝ}
    (hc : ∀ (d : ℕ) (j j' : SpinPath 2 d),
      ∑ k : SpinPath 2 d, c ⟨d, j, k⟩ * star (c ⟨d, j', k⟩) * (thetaVal k : ℂ) =
        if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0) :
    ‖c sixB33‖ ^ 2 = l ∧
      (9 / 4 : ℝ) * ‖c sixB11‖ ^ 2 + 3 * ‖c sixB10‖ ^ 2 = l ∧
      4 * ‖c sixB00‖ ^ 2 + 3 * ‖c sixB01‖ ^ 2 = l ∧
      4 * c sixB00 * star (c sixB10) + 3 * c sixB01 * star (c sixB11) = 0 := by
  have heq33 := hc 3 sixSpinMax sixSpinMax
  rw [sum_spinPath_two_three] at heq33
  simp only [↓reduceIte, thetaVal_sixSpinMax] at heq33
  have h1c : ((‖c sixB33‖ ^ 2 : ℝ) : ℂ) = (l : ℂ) := by
    have hmul : c sixB33 * star (c sixB33) * 4 = (l : ℂ) * 4 := by
      have h' : c ⟨3, sixSpinMax, sixSpinMax⟩ * star (c ⟨3, sixSpinMax, sixSpinMax⟩) * 4 =
          (l : ℂ) * (((3 : ℂ) + 1) ^ 2 / 4) := by simpa using heq33
      rw [← sixB33_def] at h'
      refine h'.trans ?_
      congr 1; norm_num
    rw [mul_star_self_eq_norm_sq] at hmul
    exact mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hmul
  have heq11 := hc 1 sixSpinDU sixSpinDU
  rw [sum_spinPath_two_one] at heq11
  simp only [↓reduceIte, thetaVal_sixSpinDU, thetaVal_sixSpinUD] at heq11
  have h2c : (((9 / 4 : ℝ) * ‖c sixB11‖ ^ 2 + 3 * ‖c sixB10‖ ^ 2 : ℝ) : ℂ) = (l : ℂ) := by
    have hmul : 3 * (c sixB11 * star (c sixB11)) + 4 * (c sixB10 * star (c sixB10)) =
        (4 / 3 : ℂ) * (l : ℂ) := by
      have h' : c ⟨1, sixSpinDU, sixSpinDU⟩ * star (c ⟨1, sixSpinDU, sixSpinDU⟩) * 3 +
          c ⟨1, sixSpinDU, sixSpinUD⟩ * star (c ⟨1, sixSpinDU, sixSpinUD⟩) * 4 =
          (l : ℂ) * (((1 : ℂ) + 1) ^ 2 / 3) := by simpa using heq11
      rw [← sixB11_def, ← sixB10_def] at h'
      linear_combination h'
    rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hmul
    push_cast at hmul ⊢
    linear_combination (3 / 4 : ℂ) * hmul
  have heq00 := hc 1 sixSpinUD sixSpinUD
  rw [sum_spinPath_two_one] at heq00
  simp only [↓reduceIte, thetaVal_sixSpinDU, thetaVal_sixSpinUD] at heq00
  have h3c : ((4 * ‖c sixB00‖ ^ 2 + 3 * ‖c sixB01‖ ^ 2 : ℝ) : ℂ) = (l : ℂ) := by
    have hmul :
        4 * (c sixB00 * star (c sixB00)) + 3 * (c sixB01 * star (c sixB01)) = (l : ℂ) := by
      have h' : c ⟨1, sixSpinUD, sixSpinDU⟩ * star (c ⟨1, sixSpinUD, sixSpinDU⟩) * 3 +
          c ⟨1, sixSpinUD, sixSpinUD⟩ * star (c ⟨1, sixSpinUD, sixSpinUD⟩) * 4 =
          (l : ℂ) * (((1 : ℂ) + 1) ^ 2 / 4) := by simpa using heq00
      rw [← sixB01_def, ← sixB00_def] at h'
      linear_combination h'
    rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hmul
    norm_cast at hmul ⊢
  have heq01 := hc 1 sixSpinUD sixSpinDU
  rw [sum_spinPath_two_one] at heq01
  simp only [sixSpinDU_ne_sixSpinUD.symm, ↓reduceIte, thetaVal_sixSpinDU,
    thetaVal_sixSpinUD] at heq01
  have h4 : 4 * c sixB00 * star (c sixB10) + 3 * c sixB01 * star (c sixB11) = 0 := by
    have h' : c ⟨1, sixSpinUD, sixSpinDU⟩ * star (c ⟨1, sixSpinDU, sixSpinDU⟩) * 3 +
        c ⟨1, sixSpinUD, sixSpinUD⟩ * star (c ⟨1, sixSpinDU, sixSpinUD⟩) * 4 = 0 := by
      simpa using heq01
    rw [← sixB01_def, ← sixB11_def, ← sixB00_def, ← sixB10_def] at h'
    linear_combination h'
  exact ⟨Complex.ofReal_injective h1c, Complex.ofReal_injective h2c,
    Complex.ofReal_injective h3c, h4⟩

/-- The 4 six-valent master equations for an `SU(2)`-invariant 6-qubit tensor satisfying
`(I_A)† I_A = l • 1` across the balanced bipartition `stdLeftSet 2 2`. -/
theorem six_master_equations {I : EuclideanSpace ℂ (Fin 6 → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2) I = (l : ℂ) • LinearMap.id) :
    ‖stdBridgeCoeff I sixB33‖ ^ 2 = l ∧
      (9 / 4 : ℝ) * ‖stdBridgeCoeff I sixB11‖ ^ 2 + 3 * ‖stdBridgeCoeff I sixB10‖ ^ 2 = l ∧
      4 * ‖stdBridgeCoeff I sixB00‖ ^ 2 + 3 * ‖stdBridgeCoeff I sixB01‖ ^ 2 = l ∧
      4 * stdBridgeCoeff I sixB00 * star (stdBridgeCoeff I sixB10) +
        3 * stdBridgeCoeff I sixB01 * star (stdBridgeCoeff I sixB11) = 0 :=
  six_master_equations_of_master
    ((stdBipartitionOp_adjoint_comp_eq_smul_iff_master hI l).mp hl)

/-- Unconditional modulus relations for any solution of the 4 six-valent master equations with
`0 < l`, requiring no nonvanishing assumption on `‖c sixB11‖` or `c sixB10`. -/
theorem six_master_norm_relations {c : BridgeIndex 2 2 → ℂ} {l : ℝ} (hl : 0 < l)
    (h2 : (9 / 4 : ℝ) * ‖c sixB11‖ ^ 2 + 3 * ‖c sixB10‖ ^ 2 = l)
    (h3 : 4 * ‖c sixB00‖ ^ 2 + 3 * ‖c sixB01‖ ^ 2 = l)
    (h4 : 4 * c sixB00 * star (c sixB10) + 3 * c sixB01 * star (c sixB11) = 0) :
    ‖c sixB10‖ ^ 2 = l / 3 - (3 / 4) * ‖c sixB11‖ ^ 2 ∧
      ‖c sixB00‖ = (3 / 4) * ‖c sixB11‖ ∧
      ‖c sixB01‖ ^ 2 = l / 3 - (3 / 4) * ‖c sixB11‖ ^ 2 := by
  have h10_sq : ‖c sixB10‖ ^ 2 = l / 3 - (3 / 4) * ‖c sixB11‖ ^ 2 := by linarith
  have h4eq : 4 * c sixB00 * star (c sixB10) = -(3 * c sixB01 * star (c sixB11)) :=
    eq_neg_of_add_eq_zero_left h4
  have hnorm4 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h4eq
  simp only [norm_neg, norm_mul, norm_star, mul_pow, Complex.norm_ofNat] at hnorm4
  have hnorm_alg :
      16 * ‖c sixB00‖ ^ 2 * (3 * ‖c sixB10‖ ^ 2) = 9 * (3 * ‖c sixB01‖ ^ 2) * ‖c sixB11‖ ^ 2 := by
    linarith
  have h3_10 : 3 * ‖c sixB10‖ ^ 2 = l - (9 / 4) * ‖c sixB11‖ ^ 2 := by linarith
  have h3_01 : 3 * ‖c sixB01‖ ^ 2 = l - 4 * ‖c sixB00‖ ^ 2 := by linarith
  rw [h3_10, h3_01] at hnorm_alg
  have hl00 : l * (16 * ‖c sixB00‖ ^ 2 - 9 * ‖c sixB11‖ ^ 2) = 0 := by linarith
  have h00_sq : ‖c sixB00‖ ^ 2 = ((3 / 4 : ℝ) * ‖c sixB11‖) ^ 2 := by
    have hdiff := (mul_eq_zero.mp hl00).resolve_left hl.ne'
    linarith
  have h00 : ‖c sixB00‖ = (3 / 4) * ‖c sixB11‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h00_sq
  exact ⟨h10_sq, h00, by linarith⟩

/-- Polar parameterization of the general solution to the 4 six-valent master equations for
`0 < l`. -/
theorem exists_six_master_polar_params {c : BridgeIndex 2 2 → ℂ} {l : ℝ} (hl : 0 < l)
    (h1 : ‖c sixB33‖ ^ 2 = l)
    (h2 : (9 / 4 : ℝ) * ‖c sixB11‖ ^ 2 + 3 * ‖c sixB10‖ ^ 2 = l)
    (h3 : 4 * ‖c sixB00‖ ^ 2 + 3 * ‖c sixB01‖ ^ 2 = l)
    (h4 : 4 * c sixB00 * star (c sixB10) + 3 * c sixB01 * star (c sixB11) = 0) :
    ∃ φ ρ χ ψ : ℝ,
      c sixB33 = (Real.sqrt l : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
      c sixB11 = (‖c sixB11‖ : ℂ) * Complex.exp ((ρ : ℂ) * Complex.I) ∧
      c sixB10 = (Real.sqrt (l / 3 - 3 / 4 * ‖c sixB11‖ ^ 2) : ℂ) *
        Complex.exp ((χ : ℂ) * Complex.I) ∧
      c sixB00 = ((3 / 4 * ‖c sixB11‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∧
      c sixB01 = (Real.sqrt (l / 3 - 3 / 4 * ‖c sixB11‖ ^ 2) : ℂ) *
        Complex.exp (((ρ + ψ - χ + Real.pi : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨h10_sq, h00_norm, h01_sq⟩ := six_master_norm_relations hl h2 h3 h4
  have h33_norm : Real.sqrt l = ‖c sixB33‖ := by rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hr_eq10 : Real.sqrt (l / 3 - 3 / 4 * ‖c sixB11‖ ^ 2) = ‖c sixB10‖ := by
    rw [← h10_sq, Real.sqrt_sq (norm_nonneg _)]
  have hr_eq01 : Real.sqrt (l / 3 - 3 / 4 * ‖c sixB11‖ ^ 2) = ‖c sixB01‖ := by
    rw [← h01_sq, Real.sqrt_sq (norm_nonneg _)]
  by_cases hc10 : c sixB10 = 0
  · have hc01 : c sixB01 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [h01_sq, ← h10_sq, hc10, norm_zero, zero_pow two_ne_zero]))
    refine ⟨Complex.arg (c sixB33), Complex.arg (c sixB11), 0, Complex.arg (c sixB00), ?_⟩
    refine ⟨?_, (Complex.norm_mul_exp_arg_mul_I _).symm, ?_, ?_, ?_⟩
    · rw [h33_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · rw [hr_eq10, hc10, norm_zero, Complex.ofReal_zero, zero_mul]
    · rw [← h00_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · rw [hr_eq01, hc01, norm_zero, Complex.ofReal_zero, zero_mul]
  · by_cases hc11 : c sixB11 = 0
    · have hc00 : c sixB00 = 0 := norm_eq_zero.mp (by rw [h00_norm, hc11, norm_zero, mul_zero])
      let χ := Complex.arg (c sixB10)
      let ψ := Complex.arg (c sixB01) + χ - Real.pi
      refine ⟨Complex.arg (c sixB33), 0, χ, ψ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h33_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · rw [hc11, norm_zero, Complex.ofReal_zero, zero_mul]
      · rw [hr_eq10]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · rw [hc11, norm_zero, mul_zero, Complex.ofReal_zero, zero_mul, hc00]
      · rw [hr_eq01, show (0 : ℝ) + ψ - χ + Real.pi = Complex.arg (c sixB01) by dsimp [ψ]; ring]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · let φ := Complex.arg (c sixB33)
      let ρ := Complex.arg (c sixB11)
      let χ := Complex.arg (c sixB10)
      let ψ := Complex.arg (c sixB00)
      refine ⟨φ, ρ, χ, ψ, ?_, (Complex.norm_mul_exp_arg_mul_I _).symm, ?_, ?_, ?_⟩
      · rw [h33_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · rw [hr_eq10]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · rw [← h00_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      · have hA_ne : (‖c sixB11‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc11)
        have h11_pol : c sixB11 = (‖c sixB11‖ : ℂ) * Complex.exp ((ρ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I _).symm
        have h10_pol : c sixB10 = (‖c sixB10‖ : ℂ) * Complex.exp ((χ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I _).symm
        have h00_pol : c sixB00 = ((3 / 4 * ‖c sixB11‖ : ℝ) : ℂ) *
            Complex.exp ((ψ : ℂ) * Complex.I) := by
          rw [← h00_norm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
        have hst11 : star (c sixB11) =
            (‖c sixB11‖ : ℂ) * Complex.exp ((-(ρ : ℂ)) * Complex.I) := by
          rw [h11_pol, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
          simp [Complex.conj_I]
        have hst10 : star (c sixB10) =
            (‖c sixB10‖ : ℂ) * Complex.exp ((-(χ : ℂ)) * Complex.I) := by
          rw [h10_pol, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
          simp [Complex.conj_I]
        rw [h00_pol, hst10, hst11] at h4
        have h01_eq : c sixB01 * Complex.exp ((-(ρ : ℂ)) * Complex.I) =
            -(‖c sixB10‖ : ℂ) * Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I) := by
          have hfac : 3 * (‖c sixB11‖ : ℂ) *
              (c sixB01 * Complex.exp ((-(ρ : ℂ)) * Complex.I) +
                (‖c sixB10‖ : ℂ) * Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I)) = 0 := by
            have hadd : Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((-(χ : ℂ)) * Complex.I) =
                Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            calc 3 * (‖c sixB11‖ : ℂ) *
                  (c sixB01 * Complex.exp ((-(ρ : ℂ)) * Complex.I) +
                    (‖c sixB10‖ : ℂ) * Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I))
                = 3 * (‖c sixB11‖ : ℂ) * (c sixB01 * Complex.exp ((-(ρ : ℂ)) * Complex.I)) +
                    3 * (‖c sixB11‖ : ℂ) * (‖c sixB10‖ : ℂ) *
                      (Complex.exp ((ψ : ℂ) * Complex.I) *
                        Complex.exp ((-(χ : ℂ)) * Complex.I)) := by rw [hadd]; ring
              _ = 4 * (((3 / 4 * ‖c sixB11‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
                    ((‖c sixB10‖ : ℂ) * Complex.exp ((-(χ : ℂ)) * Complex.I)) +
                    3 * c sixB01 * ((‖c sixB11‖ : ℂ) * Complex.exp ((-(ρ : ℂ)) * Complex.I)) := by
                  push_cast; ring
              _ = 0 := h4
          have hzero := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hA_ne)
          simpa [neg_mul] using eq_neg_of_add_eq_zero_left hzero
        have hmul := congrArg (· * Complex.exp ((ρ : ℂ) * Complex.I)) h01_eq
        have hexp_inv : Complex.exp ((-(ρ : ℂ)) * Complex.I) *
            Complex.exp ((ρ : ℂ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
        rw [mul_assoc, hexp_inv, mul_one] at hmul
        rw [hmul, hr_eq10]
        have hpi : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) :=
          Complex.exp_pi_mul_I.symm
        calc -(‖c sixB10‖ : ℂ) * Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((ρ : ℂ) * Complex.I)
            = (‖c sixB10‖ : ℂ) * ((-1 : ℂ) * Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((ρ : ℂ) * Complex.I)) := by ring
          _ = (‖c sixB10‖ : ℂ) * (Complex.exp ((Real.pi : ℂ) * Complex.I) *
                Complex.exp (((ψ - χ : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((ρ : ℂ) * Complex.I)) := by rw [← hpi]
          _ = (‖c sixB10‖ : ℂ) * Complex.exp (((ρ + ψ - χ + Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring

end SixMasterEquations

/-! ### 3. Closed-Form Bridge Kets and Repartition Matrices -/

section SixRepartitionMatrices

private lemma leviCivita_antisymm (a b : Fin 2) : leviCivita b a = -leviCivita a b := by
  fin_cases a <;> fin_cases b <;> simp

private lemma leviCivita_schouten (a b c d : Fin 2) :
    leviCivita a b * leviCivita c d =
      leviCivita a c * leviCivita b d - leviCivita a d * leviCivita b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

private lemma sum_leviCivita_pair (a b : Fin 2) :
    (∑ x₀ : Fin 2, ∑ x₁ : Fin 2, leviCivita x₀ x₁ * leviCivita a x₀ * leviCivita b x₁) =
      leviCivita a b := by
  fin_cases a <;> fin_cases b <;> simp

private lemma sum_ite_leviCivita_eq (u a : Fin 2) :
    (∑ x : Fin 2, (if u = x then (1 : ℂ) else 0) * leviCivita a x) = leviCivita a u := by
  fin_cases u <;> simp

private lemma stepMap_sixSpinMax : stepMap sixSpinMax = symProj 3 := by
  rw [sixSpinMax_def, stepMap_up, stepMap_up, stepMap_base, appendId_one, Matrix.mul_one,
    symProj_succ_mul_appendId_symProj]

private lemma stepMap_sixSpinUD_apply (w : Fin 1 → Fin 2) (x : Fin 3 → Fin 2) :
    stepMap sixSpinUD w x = leviCivita (x 0) (x 1) * (if w 0 = x 2 then 1 else 0) := by
  rw [sixSpinUD_def, stepMap_up, stepMap_down, stepMap_base, appendId_one, Matrix.mul_one,
    symProj_one, Matrix.one_mul, appendId_apply, contractStep_apply]
  change (∑ u : Fin 2, symProj (0 + 1) (Fin.snoc (Fin.init w) u) (Fin.init (Fin.init x)) *
      leviCivita u (Fin.init x (Fin.last 1))) * (if w 0 = x 2 then 1 else 0) = _
  congr 1
  have hs1 : symProj (0 + 1) = (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) := symProj_one
  rw [hs1, Fin.sum_univ_two]
  have hx01 : Fin.init x (Fin.last 1) = x 1 := rfl
  have hsn0 : Fin.snoc (Fin.init w) (0 : Fin 2) = fun _ ↦ 0 := by
    ext i; rw [Fin.eq_zero i]; rfl
  have hsn1 : Fin.snoc (Fin.init w) (1 : Fin 2) = fun _ ↦ 1 := by
    ext i; rw [Fin.eq_zero i]; rfl
  have hin : Fin.init (Fin.init x) = fun _ ↦ x 0 := by ext i; rw [Fin.eq_zero i]; rfl
  have hconst : ∀ a b : Fin 2, ((fun _ : Fin 1 ↦ a) = fun _ : Fin 1 ↦ b) ↔ a = b :=
    fun a b ↦ ⟨fun h ↦ congr_fun h 0, fun h ↦ by subst h; rfl⟩
  rw [hx01, hsn0, hsn1, hin, Matrix.one_apply, Matrix.one_apply]
  simp only [hconst]
  generalize x 0 = a
  fin_cases a <;> simp

private lemma stepMap_sixSpinDU_apply (w : Fin 1 → Fin 2) (x : Fin 3 → Fin 2) :
    stepMap sixSpinDU w x =
      (2 : ℂ)⁻¹ * ((if w 0 = x 0 then leviCivita (x 1) (x 2) else 0) +
        (if w 0 = x 1 then leviCivita (x 0) (x 2) else 0)) := by
  have hs : stepMap sixSpinDU = contractStep 1 := by
    rw [sixSpinDU_def, stepMap_down, stepMap_up, stepMap_base, appendId_one, Matrix.mul_one,
      contractStep_mul_appendId_symProj]
  rw [hs, contractStep_apply, Fin.sum_univ_two]
  have hs2 : ∀ a b : Fin 2 → Fin 2, symProj (1 + 1) a b =
      (2 : ℂ)⁻¹ * ((if a = b then 1 else 0) + (if (a ∘ Equiv.swap 0 1) = b then 1 else 0)) :=
    symProj_two_apply
  rw [hs2, hs2]
  have hx2 : x (Fin.last 2) = x 2 := rfl
  have hsn : ∀ u : Fin 2, Fin.snoc w u = ![w 0, u] := fun u ↦ by ext i; fin_cases i <;> rfl
  have hin : Fin.init x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx2, hsn 0, hsn 1, hin]
  have hsw0 : ![w 0, (0 : Fin 2)] ∘ Equiv.swap 0 1 = ![(0 : Fin 2), w 0] := by
    ext i; fin_cases i <;> simp
  have hsw1 : ![w 0, (1 : Fin 2)] ∘ Equiv.swap 0 1 = ![(1 : Fin 2), w 0] := by
    ext i; fin_cases i <;> simp
  rw [hsw0, hsw1]
  have hvec : ∀ p q r s : Fin 2, (![p, q] = ![r, s]) ↔ (p = r ∧ q = s) := fun p q r s ↦
    ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  simp only [hvec]
  generalize w 0 = v; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
  fin_cases v <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp; ring

private def fin3TupleEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    (∑ x : Fin 3 → Fin 2, f x) =
      ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, f ![x₀, x₁, x₂] := by
  rw [← Equiv.sum_comp fin3TupleEquiv f]
  simp only [Fintype.sum_prod_type, fin3TupleEquiv, Equiv.coe_fn_mk]

private lemma conj_leviCivita_entry (a b : Fin 2) :
    starRingEnd ℂ (leviCivita a b) = leviCivita a b := by
  fin_cases a <;> fin_cases b <;> simp

private lemma star_stepMap_sixSpinUD (w : Fin 1 → Fin 2) (x : Fin 3 → Fin 2) :
    star (stepMap sixSpinUD w x) = stepMap sixSpinUD w x := by
  rw [stepMap_sixSpinUD_apply, RCLike.star_def, map_mul, conj_leviCivita_entry]
  congr 1
  by_cases h : w 0 = x 2 <;> simp [h]

private lemma star_stepMap_sixSpinDU (w : Fin 1 → Fin 2) (x : Fin 3 → Fin 2) :
    star (stepMap sixSpinDU w x) = stepMap sixSpinDU w x := by
  rw [stepMap_sixSpinDU_apply, RCLike.star_def, map_mul, map_inv₀, map_ofNat, map_add]
  congr 2
  · by_cases h : w 0 = x 0 <;> simp [h, conj_leviCivita_entry]
  · by_cases h : w 0 = x 1 <;> simp [h, conj_leviCivita_entry]

private lemma sum_fin2_ite_mul (a : Fin 2) (c : ℂ) (f : Fin 2 → ℂ) :
    (∑ v : Fin 2, (if v = a then c else 0) * f v) = c * f a := by
  rw [Finset.sum_eq_single a] <;> simp +contextual

private lemma sum_stepMap_sixSpinDU_leviCivita (a s0 s1 s2 : Fin 2) :
    (∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
      ((if a = x₀ then leviCivita x₁ x₂ else 0) +
        (if a = x₁ then leviCivita x₀ x₂ else 0)) *
      (leviCivita s0 x₀ * leviCivita s1 x₁ * leviCivita s2 x₂)) =
      leviCivita s0 a * leviCivita s1 s2 + leviCivita s1 a * leviCivita s0 s2 := by
  simp only [Fin.sum_univ_two]
  fin_cases a <;> fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;> simp

private lemma bipartitionEquiv_fst_stdLeft (σ : Fin 6 → Fin 2) (k : Fin 3) :
    (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).1 (stdLeftEquiv 2 2 k) =
      σ (Fin.castAdd 3 k) := by
  have hp := congr_fun
    ((bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2)).symm_apply_apply σ)
    (stdLeftEquiv 2 2 k : Fin 6)
  rw [bipartitionEquiv_symm_mem _ _ _ (stdLeftEquiv 2 2 k).2, Subtype.eta,
    coe_stdLeftEquiv_apply] at hp
  exact hp

private lemma bipartitionEquiv_snd_stdRight (σ : Fin 6 → Fin 2) (k : Fin 3) :
    (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).2 (stdRightEquiv 2 2 k) =
      σ (Fin.natAdd 3 k) := by
  have hp := congr_fun
    ((bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2)).symm_apply_apply σ)
    (stdRightEquiv 2 2 k : Fin 6)
  rw [bipartitionEquiv_symm_notMem _ _ _ (stdRightEquiv 2 2 k).2, Subtype.eta,
    coe_stdRightEquiv_apply] at hp
  exact hp

private lemma bridgeKet_six_expand (p : BridgeIndex 2 2) (σ : Fin 6 → Fin 2) :
    (bridgeKet p).ofLp σ =
      ∑ x : Fin 3 → Fin 2,
        bridgeOp p ![σ 3, σ 4, σ 5] x *
          (leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2)) := by
  rw [bridgeKet_apply, bridgeKetOfEquiv_apply, Matrix.mul_apply]
  let e : (Fin 3 → Fin 2) ≃ (stdLeftSet 2 2 → Fin 2) :=
    Equiv.arrowCongr (stdLeftEquiv 2 2) (Equiv.refl (Fin 2))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : (fun k : Fin 3 ↦ (e x) (stdLeftEquiv 2 2 k)) = x := by
    ext k; simp [e]
  have hR : (fun k : Fin 3 ↦
      (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).2 (stdRightEquiv 2 2 k)) =
      ![σ 3, σ 4, σ 5] := by
    ext k
    rw [bipartitionEquiv_snd_stdRight]
    fin_cases k <;> rfl
  have hconj : (Matrix.piKronecker fun _ : stdLeftSet 2 2 ↦ leviCivita)ᴴ (e x)
      (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).1 =
      leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2) := by
    rw [Matrix.conjTranspose_apply, Matrix.piKronecker_apply, star_prod]
    simp only [RCLike.star_def, conj_leviCivita_entry]
    rw [← Equiv.prod_comp (stdLeftEquiv 2 2), Fin.prod_univ_three]
    simp only [bipartitionEquiv_fst_stdLeft]
    rw [congr_fun hx 0, congr_fun hx 1, congr_fun hx 2]
    have h0 : Fin.castAdd 3 (0 : Fin 3) = 0 := rfl
    have h1 : Fin.castAdd 3 (1 : Fin 3) = 1 := rfl
    have h2 : Fin.castAdd 3 (2 : Fin 3) = 2 := rfl
    rw [h0, h1, h2]
  change (bridgeOp p).submatrix
        (fun (b : {i : Fin 6 // i ∉ stdLeftSet 2 2} → Fin 2) k ↦ b (stdRightEquiv 2 2 k))
        (fun (a : stdLeftSet 2 2 → Fin 2) k ↦ a (stdLeftEquiv 2 2 k))
      (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).2 (e x) *
      (Matrix.piKronecker fun _ : stdLeftSet 2 2 ↦ leviCivita)ᴴ (e x)
        (bipartitionEquiv (stdLeftSet 2 2) (fun _ ↦ Fin 2) σ).1 = _
  rw [Matrix.submatrix_apply, hx, hR, hconj]

private def perm3List : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 2

private lemma perm3List_inj : Function.Injective perm3List := by
  intro i j hij
  have h012 : (perm3List i 0, perm3List i 1, perm3List i 2) =
      (perm3List j 0, perm3List j 1, perm3List j 2) := by simp [hij]
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h012 (by decide)

private def perm3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective perm3List
    ((Fintype.bijective_iff_injective_and_card perm3List).mpr
      ⟨perm3List_inj, by rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; decide⟩)

private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Closed-form entry formula for the spin-`3/2` bridge basis state `bridgeKet sixB33`. -/
theorem bridgeKet_sixB33_apply (σ : Fin 6 → Fin 2) :
    (bridgeKet sixB33).ofLp σ =
      (6 : ℂ)⁻¹ *
        (leviCivita (σ 0) (σ 3) * leviCivita (σ 1) (σ 4) * leviCivita (σ 2) (σ 5) +
         leviCivita (σ 0) (σ 3) * leviCivita (σ 1) (σ 5) * leviCivita (σ 2) (σ 4) +
         leviCivita (σ 0) (σ 4) * leviCivita (σ 1) (σ 3) * leviCivita (σ 2) (σ 5) +
         leviCivita (σ 0) (σ 4) * leviCivita (σ 1) (σ 5) * leviCivita (σ 2) (σ 3) +
         leviCivita (σ 0) (σ 5) * leviCivita (σ 1) (σ 3) * leviCivita (σ 2) (σ 4) +
         leviCivita (σ 0) (σ 5) * leviCivita (σ 1) (σ 4) * leviCivita (σ 2) (σ 3)) := by
  have hop : bridgeOp sixB33 = symProj 3 := by
    rw [sixB33_def, bridgeOp_def, stepMap_sixSpinMax, symProj_conjTranspose, symProj_mul_self]
  rw [bridgeKet_six_expand, hop]
  simp only [symProj_apply, show Nat.factorial 3 = 6 from rfl, Nat.cast_ofNat]
  have hterm (π : Equiv.Perm (Fin 3)) :
      (∑ x : Fin 3 → Fin 2, wirePerm π ![σ 3, σ 4, σ 5] x *
          (leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2))) =
        leviCivita (σ 0) (![σ 3, σ 4, σ 5] (π 0)) *
          leviCivita (σ 1) (![σ 3, σ 4, σ 5] (π 1)) *
          leviCivita (σ 2) (![σ 3, σ 4, σ 5] (π 2)) := by
    rw [Finset.sum_eq_single (![σ 3, σ 4, σ 5] ∘ π)]
    · simp only [wirePerm_apply, ↓reduceIte, one_mul]; rfl
    · intro x _ hx
      rw [wirePerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsum :
      (∑ x : Fin 3 → Fin 2,
          (6 : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin 3), wirePerm π ![σ 3, σ 4, σ 5] x) *
            (leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2))) =
        (6 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 3),
          leviCivita (σ 0) (![σ 3, σ 4, σ 5] (π 0)) *
            leviCivita (σ 1) (![σ 3, σ 4, σ 5] (π 1)) *
            leviCivita (σ 2) (![σ 3, σ 4, σ 5] (π 2)) := by
    calc (∑ x : Fin 3 → Fin 2,
            (6 : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin 3), wirePerm π ![σ 3, σ 4, σ 5] x) *
              (leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2)))
        = (6 : ℂ)⁻¹ * ∑ x : Fin 3 → Fin 2, ∑ π : Equiv.Perm (Fin 3),
            wirePerm π ![σ 3, σ 4, σ 5] x *
              (leviCivita (σ 0) (x 0) * leviCivita (σ 1) (x 1) * leviCivita (σ 2) (x 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = (6 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 3), _ := by rw [Finset.sum_comm]; simp_rw [hterm]
  rw [hsum, ← Equiv.sum_comp perm3Equiv, Fin.sum_univ_succ, Fin.sum_univ_five]
  have hp : ∀ k : Fin 6, perm3Equiv k = perm3List k := fun _ ↦ rfl
  have hs : (Fin.succ (0 : Fin 5) : Fin 6) = 1 ∧ (Fin.succ (1 : Fin 5) : Fin 6) = 2 ∧
      (Fin.succ (2 : Fin 5) : Fin 6) = 3 ∧ (Fin.succ (3 : Fin 5) : Fin 6) = 4 ∧
      (Fin.succ (4 : Fin 5) : Fin 6) = 5 := by decide
  have hv : ∀ i : Fin 3,
      perm3List 0 i = ![0, 1, 2] i ∧ perm3List 1 i = ![0, 2, 1] i ∧
      perm3List 2 i = ![1, 0, 2] i ∧ perm3List 3 i = ![1, 2, 0] i ∧
      perm3List 4 i = ![2, 0, 1] i ∧ perm3List 5 i = ![2, 1, 0] i := by decide
  simp only [hp, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
    (hv 0).1, (hv 1).1, (hv 2).1, (hv 0).2.1, (hv 1).2.1, (hv 2).2.1,
    (hv 0).2.2.1, (hv 1).2.2.1, (hv 2).2.2.1, (hv 0).2.2.2.1, (hv 1).2.2.2.1, (hv 2).2.2.2.1,
    (hv 0).2.2.2.2.1, (hv 1).2.2.2.2.1, (hv 2).2.2.2.2.1,
    (hv 0).2.2.2.2.2, (hv 1).2.2.2.2.2, (hv 2).2.2.2.2.2,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  ring

/-- Closed-form entry formula for the bridge basis state `bridgeKet sixB00`. -/
theorem bridgeKet_sixB00_apply (σ : Fin 6 → Fin 2) :
    (bridgeKet sixB00).ofLp σ =
      leviCivita (σ 0) (σ 1) * leviCivita (σ 3) (σ 4) * leviCivita (σ 2) (σ 5) := by
  rw [bridgeKet_six_expand, sum_fin3_fin2]
  have hop : ∀ x₀ x₁ x₂ : Fin 2,
      bridgeOp sixB00 ![σ 3, σ 4, σ 5] ![x₀, x₁, x₂] =
        leviCivita (σ 3) (σ 4) * leviCivita x₀ x₁ * (if σ 5 = x₂ then 1 else 0) := by
    intro x₀ x₁ x₂
    rw [sixB00_def, bridgeOp_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    have he : ∀ v : Fin 2, (Equiv.funUnique (Fin 1) (Fin 2)).symm v = fun _ ↦ v := fun _ ↦ rfl
    simp only [he, Matrix.conjTranspose_apply, star_stepMap_sixSpinUD]
    rw [Finset.sum_eq_single (σ 5)]
    · rw [stepMap_sixSpinUD_apply, stepMap_sixSpinUD_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ↓reduceIte, mul_one]
      by_cases h : σ 5 = x₂ <;> simp [h]
    · intro v _ hv
      rw [stepMap_sixSpinUD_apply]
      simp [vec3_two, hv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp only [hop, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have hterm (x₀ x₁ x₂ : Fin 2) :
      leviCivita (σ 3) (σ 4) * leviCivita x₀ x₁ * (if σ 5 = x₂ then 1 else 0) *
          (leviCivita (σ 0) x₀ * leviCivita (σ 1) x₁ * leviCivita (σ 2) x₂) =
        (leviCivita (σ 3) (σ 4) *
            (leviCivita x₀ x₁ * leviCivita (σ 0) x₀ * leviCivita (σ 1) x₁)) *
          ((if σ 5 = x₂ then 1 else 0) * leviCivita (σ 2) x₂) := by ring
  simp_rw [hterm, ← Finset.mul_sum, sum_ite_leviCivita_eq, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_leviCivita_pair]
  ring

/-- Closed-form entry formula for the bridge basis state `bridgeKet sixB01`. -/
theorem bridgeKet_sixB01_apply (σ : Fin 6 → Fin 2) :
    (bridgeKet sixB01).ofLp σ =
      (2 : ℂ)⁻¹ * leviCivita (σ 0) (σ 1) *
        (leviCivita (σ 2) (σ 3) * leviCivita (σ 4) (σ 5) +
         leviCivita (σ 2) (σ 4) * leviCivita (σ 3) (σ 5)) := by
  rw [bridgeKet_six_expand, sum_fin3_fin2]
  have hop : ∀ x₀ x₁ x₂ : Fin 2,
      bridgeOp sixB01 ![σ 3, σ 4, σ 5] ![x₀, x₁, x₂] =
        (2 : ℂ)⁻¹ * leviCivita x₀ x₁ *
          ((if x₂ = σ 3 then leviCivita (σ 4) (σ 5) else 0) +
            (if x₂ = σ 4 then leviCivita (σ 3) (σ 5) else 0)) := by
    intro x₀ x₁ x₂
    rw [sixB01_def, bridgeOp_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    have he : ∀ v : Fin 2, (Equiv.funUnique (Fin 1) (Fin 2)).symm v = fun _ ↦ v := fun _ ↦ rfl
    simp only [he, Matrix.conjTranspose_apply, star_stepMap_sixSpinDU]
    rw [Finset.sum_eq_single x₂]
    · rw [stepMap_sixSpinDU_apply, stepMap_sixSpinUD_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ↓reduceIte, mul_one]
      rw [mul_right_comm]
      congr
    · intro v _ hv
      rw [stepMap_sixSpinUD_apply]
      simp [vec3_two, hv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp only [hop, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have hx2 :
      (∑ x₂ : Fin 2,
          ((if x₂ = σ 3 then leviCivita (σ 4) (σ 5) else 0) +
            (if x₂ = σ 4 then leviCivita (σ 3) (σ 5) else 0)) *
            leviCivita (σ 2) x₂) =
        leviCivita (σ 2) (σ 3) * leviCivita (σ 4) (σ 5) +
          leviCivita (σ 2) (σ 4) * leviCivita (σ 3) (σ 5) := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, sum_fin2_ite_mul, sum_fin2_ite_mul]
    ring
  have hterm (x₀ x₁ x₂ : Fin 2) :
      (2 : ℂ)⁻¹ * leviCivita x₀ x₁ *
          ((if x₂ = σ 3 then leviCivita (σ 4) (σ 5) else 0) +
            (if x₂ = σ 4 then leviCivita (σ 3) (σ 5) else 0)) *
          (leviCivita (σ 0) x₀ * leviCivita (σ 1) x₁ * leviCivita (σ 2) x₂) =
        ((2 : ℂ)⁻¹ * (leviCivita x₀ x₁ * leviCivita (σ 0) x₀ * leviCivita (σ 1) x₁)) *
          (((if x₂ = σ 3 then leviCivita (σ 4) (σ 5) else 0) +
            (if x₂ = σ 4 then leviCivita (σ 3) (σ 5) else 0)) * leviCivita (σ 2) x₂) := by
    ring
  simp_rw [hterm, ← Finset.mul_sum, hx2, ← Finset.sum_mul, ← Finset.mul_sum, sum_leviCivita_pair]

/-- Closed-form entry formula for the bridge basis state `bridgeKet sixB10`. -/
theorem bridgeKet_sixB10_apply (σ : Fin 6 → Fin 2) :
    (bridgeKet sixB10).ofLp σ =
      (2 : ℂ)⁻¹ * leviCivita (σ 3) (σ 4) *
        (leviCivita (σ 0) (σ 5) * leviCivita (σ 1) (σ 2) +
         leviCivita (σ 1) (σ 5) * leviCivita (σ 0) (σ 2)) := by
  rw [bridgeKet_six_expand, sum_fin3_fin2]
  have hop : ∀ x₀ x₁ x₂ : Fin 2,
      bridgeOp sixB10 ![σ 3, σ 4, σ 5] ![x₀, x₁, x₂] =
        (2 : ℂ)⁻¹ * leviCivita (σ 3) (σ 4) *
          ((if σ 5 = x₀ then leviCivita x₁ x₂ else 0) +
            (if σ 5 = x₁ then leviCivita x₀ x₂ else 0)) := by
    intro x₀ x₁ x₂
    rw [sixB10_def, bridgeOp_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    have he : ∀ v : Fin 2, (Equiv.funUnique (Fin 1) (Fin 2)).symm v = fun _ ↦ v := fun _ ↦ rfl
    simp only [he, Matrix.conjTranspose_apply, star_stepMap_sixSpinUD]
    rw [Finset.sum_eq_single (σ 5)]
    · rw [stepMap_sixSpinUD_apply, stepMap_sixSpinDU_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ↓reduceIte, mul_one]
      rw [← mul_assoc, mul_comm (leviCivita (σ 3) (σ 4)) (2 : ℂ)⁻¹]
      congr
    · intro v _ hv
      rw [stepMap_sixSpinUD_apply]
      simp [vec3_two, hv]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp only [hop, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  simp_rw [mul_assoc ((2 : ℂ)⁻¹ * leviCivita (σ 3) (σ 4)), ← Finset.mul_sum]
  rw [sum_stepMap_sixSpinDU_leviCivita]

/-- Closed-form entry formula for the bridge basis state `bridgeKet sixB11`. -/
theorem bridgeKet_sixB11_apply (σ : Fin 6 → Fin 2) :
    (bridgeKet sixB11).ofLp σ =
      (4 : ℂ)⁻¹ *
        (leviCivita (σ 4) (σ 5) *
            (leviCivita (σ 0) (σ 3) * leviCivita (σ 1) (σ 2) +
              leviCivita (σ 1) (σ 3) * leviCivita (σ 0) (σ 2)) +
          leviCivita (σ 3) (σ 5) *
            (leviCivita (σ 0) (σ 4) * leviCivita (σ 1) (σ 2) +
              leviCivita (σ 1) (σ 4) * leviCivita (σ 0) (σ 2))) := by
  rw [bridgeKet_six_expand, sum_fin3_fin2]
  have hop : ∀ x₀ x₁ x₂ : Fin 2,
      bridgeOp sixB11 ![σ 3, σ 4, σ 5] ![x₀, x₁, x₂] =
        (4 : ℂ)⁻¹ *
          (leviCivita (σ 4) (σ 5) *
              ((if σ 3 = x₀ then leviCivita x₁ x₂ else 0) +
                (if σ 3 = x₁ then leviCivita x₀ x₂ else 0)) +
            leviCivita (σ 3) (σ 5) *
              ((if σ 4 = x₀ then leviCivita x₁ x₂ else 0) +
                (if σ 4 = x₁ then leviCivita x₀ x₂ else 0))) := by
    intro x₀ x₁ x₂
    rw [sixB11_def, bridgeOp_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    have he : ∀ v : Fin 2, (Equiv.funUnique (Fin 1) (Fin 2)).symm v = fun _ ↦ v := fun _ ↦ rfl
    simp only [he, Matrix.conjTranspose_apply, star_stepMap_sixSpinDU]
    have hsplit : ∀ v : Fin 2,
        stepMap sixSpinDU (fun _ ↦ v) ![σ 3, σ 4, σ 5] *
          stepMap sixSpinDU (fun _ ↦ v) ![x₀, x₁, x₂] =
          (2 : ℂ)⁻¹ *
            ((if v = σ 3 then leviCivita (σ 4) (σ 5) else 0) *
                stepMap sixSpinDU (fun _ ↦ v) ![x₀, x₁, x₂] +
              (if v = σ 4 then leviCivita (σ 3) (σ 5) else 0) *
                stepMap sixSpinDU (fun _ ↦ v) ![x₀, x₁, x₂]) := by
      intro v
      rw [stepMap_sixSpinDU_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
      rw [mul_assoc, add_mul]
      congr
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, sum_fin2_ite_mul,
      stepMap_sixSpinDU_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
    rw [mul_left_comm (leviCivita (σ 4) (σ 5)), mul_left_comm (leviCivita (σ 3) (σ 5)),
      ← mul_add, ← mul_assoc, show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ by norm_num]
    congr
  simp only [hop, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  simp_rw [mul_assoc (4 : ℂ)⁻¹, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc (leviCivita (σ 4) (σ 5)), mul_assoc (leviCivita (σ 3) (σ 5)),
    ← Finset.mul_sum, sum_stepMap_sixSpinDU_leviCivita]

private lemma swap25_vals :
    Equiv.swap (2 : Fin 6) 5 0 = 0 ∧ Equiv.swap (2 : Fin 6) 5 1 = 1 ∧
      Equiv.swap (2 : Fin 6) 5 2 = 5 ∧ Equiv.swap (2 : Fin 6) 5 3 = 3 ∧
      Equiv.swap (2 : Fin 6) 5 4 = 4 ∧ Equiv.swap (2 : Fin 6) 5 5 = 2 := by
  decide

private lemma swap35_vals :
    Equiv.swap (3 : Fin 6) 5 0 = 0 ∧ Equiv.swap (3 : Fin 6) 5 1 = 1 ∧
      Equiv.swap (3 : Fin 6) 5 2 = 2 ∧ Equiv.swap (3 : Fin 6) 5 3 = 5 ∧
      Equiv.swap (3 : Fin 6) 5 4 = 4 ∧ Equiv.swap (3 : Fin 6) 5 5 = 3 := by
  decide

private lemma permuteTensor_involution_partner {σ : Equiv.Perm (Fin 6)}
    (hσ : σ.trans σ = Equiv.refl _) {a b : EuclideanSpace ℂ (Fin 6 → Fin 2)} {r : ℂ}
    (hb : permuteTensor σ b = (-1 : ℂ) • a + r • b) :
    permuteTensor σ a = (-r) • a + (r ^ 2 - 1) • b := by
  have hbb : permuteTensor σ (permuteTensor σ b) = b := by
    rw [permuteTensor_trans, hσ, permuteTensor_refl]
  have hstep : permuteTensor σ ((-1 : ℂ) • a + r • b) = b := by rw [← hb, hbb]
  rw [map_add, map_smul, map_smul, hb] at hstep
  ext x
  have hx := congr_arg (fun v : EuclideanSpace ℂ (Fin 6 → Fin 2) ↦ v.ofLp x) hstep
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx ⊢
  linear_combination -hx

private lemma swap25_trans_self :
    (Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap 2 5) = Equiv.refl _ := by
  ext x; fin_cases x <;> decide

private lemma swap35_trans_self :
    (Equiv.swap (3 : Fin 6) 5).trans (Equiv.swap 3 5) = Equiv.refl _ := by
  ext x; fin_cases x <;> decide

private lemma permuteTensor_swap25_bridgeKet_sixB11 :
    permuteTensor (Equiv.swap (2 : Fin 6) 5) (bridgeKet sixB11) =
      (-1 : ℂ) • bridgeKet sixB33 + (1 / 3 : ℂ) • bridgeKet sixB11 := by
  ext σ
  simp only [permuteTensor_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeKet_sixB33_apply, bridgeKet_sixB11_apply, Function.comp_apply,
    swap25_vals.1, swap25_vals.2.1, swap25_vals.2.2.1, swap25_vals.2.2.2.1,
    swap25_vals.2.2.2.2.1, swap25_vals.2.2.2.2.2]
  rw [leviCivita_antisymm (σ 2) (σ 4), leviCivita_antisymm (σ 2) (σ 3)]
  have h1 := leviCivita_schouten (σ 1) (σ 2) (σ 4) (σ 5)
  have h2 := leviCivita_schouten (σ 0) (σ 2) (σ 4) (σ 5)
  have h3 := leviCivita_schouten (σ 1) (σ 2) (σ 3) (σ 5)
  have h4 := leviCivita_schouten (σ 0) (σ 2) (σ 3) (σ 5)
  linear_combination -(1 / 12 : ℂ) *
    (leviCivita (σ 0) (σ 3) * h1 + leviCivita (σ 1) (σ 3) * h2 +
     leviCivita (σ 0) (σ 4) * h3 + leviCivita (σ 1) (σ 4) * h4)

private lemma permuteTensor_swap25_bridgeKet_sixB33 :
    permuteTensor (Equiv.swap (2 : Fin 6) 5) (bridgeKet sixB33) =
      (-1 / 3 : ℂ) • bridgeKet sixB33 + (-8 / 9 : ℂ) • bridgeKet sixB11 := by
  rw [permuteTensor_involution_partner swap25_trans_self permuteTensor_swap25_bridgeKet_sixB11]
  congr 2 <;> norm_num

private lemma permuteTensor_swap25_bridgeKet_sixB10 :
    permuteTensor (Equiv.swap (2 : Fin 6) 5) (bridgeKet sixB10) = bridgeKet sixB10 := by
  ext σ
  simp only [permuteTensor_apply, bridgeKet_sixB10_apply, Function.comp_apply,
    swap25_vals.1, swap25_vals.2.1, swap25_vals.2.2.1, swap25_vals.2.2.2.1,
    swap25_vals.2.2.2.2.1, swap25_vals.2.2.2.2.2]
  ring

private lemma permuteTensor_swap25_bridgeKet_sixB01 :
    permuteTensor (Equiv.swap (2 : Fin 6) 5) (bridgeKet sixB01) = bridgeKet sixB01 := by
  ext σ
  simp only [permuteTensor_apply, bridgeKet_sixB01_apply, Function.comp_apply,
    swap25_vals.1, swap25_vals.2.1, swap25_vals.2.2.1, swap25_vals.2.2.2.1,
    swap25_vals.2.2.2.2.1, swap25_vals.2.2.2.2.2]
  rw [leviCivita_antisymm (σ 3) (σ 5), leviCivita_antisymm (σ 4) (σ 5),
    leviCivita_antisymm (σ 2) (σ 4), leviCivita_antisymm (σ 2) (σ 3)]
  ring

private lemma permuteTensor_swap25_bridgeKet_sixB00 :
    permuteTensor (Equiv.swap (2 : Fin 6) 5) (bridgeKet sixB00) =
      (-1 : ℂ) • bridgeKet sixB00 := by
  ext σ
  simp only [permuteTensor_apply, PiLp.smul_apply, smul_eq_mul, bridgeKet_sixB00_apply,
    Function.comp_apply, swap25_vals.1, swap25_vals.2.1, swap25_vals.2.2.1,
    swap25_vals.2.2.2.1, swap25_vals.2.2.2.2.1, swap25_vals.2.2.2.2.2]
  rw [leviCivita_antisymm (σ 2) (σ 5)]
  ring

private lemma permuteTensor_swap35_bridgeKet_sixB33 :
    permuteTensor (Equiv.swap (3 : Fin 6) 5) (bridgeKet sixB33) = bridgeKet sixB33 := by
  ext σ
  simp only [permuteTensor_apply, bridgeKet_sixB33_apply, Function.comp_apply,
    swap35_vals.1, swap35_vals.2.1, swap35_vals.2.2.1, swap35_vals.2.2.2.1,
    swap35_vals.2.2.2.2.1, swap35_vals.2.2.2.2.2]
  ring

private lemma permuteTensor_swap35_bridgeKet_sixB10 :
    permuteTensor (Equiv.swap (3 : Fin 6) 5) (bridgeKet sixB10) =
      (-1 : ℂ) • bridgeKet sixB11 + (1 / 2 : ℂ) • bridgeKet sixB10 := by
  ext σ
  simp only [permuteTensor_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeKet_sixB11_apply, bridgeKet_sixB10_apply, Function.comp_apply,
    swap35_vals.1, swap35_vals.2.1, swap35_vals.2.2.1, swap35_vals.2.2.2.1,
    swap35_vals.2.2.2.2.1, swap35_vals.2.2.2.2.2]
  rw [leviCivita_antisymm (σ 4) (σ 5)]
  have h0 := leviCivita_schouten (σ 0) (σ 3) (σ 4) (σ 5)
  have h1 := leviCivita_schouten (σ 1) (σ 3) (σ 4) (σ 5)
  linear_combination -(1 / 4 : ℂ) * (leviCivita (σ 1) (σ 2) * h0 + leviCivita (σ 0) (σ 2) * h1)

private lemma permuteTensor_swap35_bridgeKet_sixB11 :
    permuteTensor (Equiv.swap (3 : Fin 6) 5) (bridgeKet sixB11) =
      (-1 / 2 : ℂ) • bridgeKet sixB11 + (-3 / 4 : ℂ) • bridgeKet sixB10 := by
  rw [permuteTensor_involution_partner swap35_trans_self permuteTensor_swap35_bridgeKet_sixB10]
  congr 2 <;> norm_num

private lemma permuteTensor_swap35_bridgeKet_sixB00 :
    permuteTensor (Equiv.swap (3 : Fin 6) 5) (bridgeKet sixB00) =
      (-1 : ℂ) • bridgeKet sixB01 + (1 / 2 : ℂ) • bridgeKet sixB00 := by
  ext σ
  simp only [permuteTensor_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeKet_sixB01_apply, bridgeKet_sixB00_apply, Function.comp_apply,
    swap35_vals.1, swap35_vals.2.1, swap35_vals.2.2.1, swap35_vals.2.2.2.1,
    swap35_vals.2.2.2.2.1, swap35_vals.2.2.2.2.2]
  rw [leviCivita_antisymm (σ 4) (σ 5)]
  have hs := leviCivita_schouten (σ 2) (σ 3) (σ 4) (σ 5)
  linear_combination -((1 / 2 : ℂ) * leviCivita (σ 0) (σ 1)) * hs

private lemma permuteTensor_swap35_bridgeKet_sixB01 :
    permuteTensor (Equiv.swap (3 : Fin 6) 5) (bridgeKet sixB01) =
      (-1 / 2 : ℂ) • bridgeKet sixB01 + (-3 / 4 : ℂ) • bridgeKet sixB00 := by
  rw [permuteTensor_involution_partner swap35_trans_self permuteTensor_swap35_bridgeKet_sixB00]
  congr 2 <;> norm_num

private lemma stdBridgeCoeff_add
    (I J : EuclideanSpace ℂ (Fin 6 → Fin 2)) (p : BridgeIndex 2 2) :
    stdBridgeCoeff (I + J) p = stdBridgeCoeff I p + stdBridgeCoeff J p := by
  rw [stdBridgeCoeff_def, bridgeCoeff_apply, stdBridgeCoeff_def, bridgeCoeff_apply,
    stdBridgeCoeff_def, bridgeCoeff_apply, inner_add_right, add_div]

private lemma stdBridgeCoeff_bridgeKet_sixBridge (i j : Fin 5) :
    stdBridgeCoeff (bridgeKet (sixBridgeEquiv j)) (sixBridgeEquiv i) =
      if i = j then 1 else 0 := by
  simp only [stdBridgeCoeff_bridgeKet, sixBridgeEquiv.injective.eq_iff]

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (j : Fin 5) : P j := by
  fin_cases j <;> assumption

/-- Explicit matrix of `P* = Equiv.swap 2 5` in the ordered 5-state six-valent bridge basis. -/
theorem repartMatrix_swap25_sixBridge :
    (repartMatrix 2 2 (Equiv.swap 2 5)).submatrix sixBridgeEquiv sixBridgeEquiv =
      ![![-1 / 3, -1, 0, 0, 0],
        ![-8 / 9, 1 / 3, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0],
        ![0, 0, 0, 0, -1]] := by
  ext i j
  simp only [Matrix.submatrix_apply, repartMatrix_apply]
  induction j using fin5_cases
  · rw [sixBridgeEquiv_zero, permuteTensor_swap25_bridgeKet_sixB33, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_zero, ← sixBridgeEquiv_one,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_one, permuteTensor_swap25_bridgeKet_sixB11, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_zero, ← sixBridgeEquiv_one,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_two, permuteTensor_swap25_bridgeKet_sixB10, ← sixBridgeEquiv_two,
      stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_three, permuteTensor_swap25_bridgeKet_sixB01, ← sixBridgeEquiv_three,
      stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_four, permuteTensor_swap25_bridgeKet_sixB00, stdBridgeCoeff_smul,
      ← sixBridgeEquiv_four, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp

/-- Explicit matrix of `S = Equiv.swap 3 5` in the ordered 5-state six-valent bridge basis. -/
theorem repartMatrix_swap35_sixBridge :
    (repartMatrix 2 2 (Equiv.swap 3 5)).submatrix sixBridgeEquiv sixBridgeEquiv =
      ![![1, 0, 0, 0, 0],
        ![0, -1 / 2, -1, 0, 0],
        ![0, -3 / 4, 1 / 2, 0, 0],
        ![0, 0, 0, -1 / 2, -1],
        ![0, 0, 0, -3 / 4, 1 / 2]] := by
  ext i j
  simp only [Matrix.submatrix_apply, repartMatrix_apply]
  induction j using fin5_cases
  · rw [sixBridgeEquiv_zero, permuteTensor_swap35_bridgeKet_sixB33, ← sixBridgeEquiv_zero,
      stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_one, permuteTensor_swap35_bridgeKet_sixB11, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_one, ← sixBridgeEquiv_two,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_two, permuteTensor_swap35_bridgeKet_sixB10, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_one, ← sixBridgeEquiv_two,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_three, permuteTensor_swap35_bridgeKet_sixB01, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_three, ← sixBridgeEquiv_four,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp
  · rw [sixBridgeEquiv_four, permuteTensor_swap35_bridgeKet_sixB00, stdBridgeCoeff_add,
      stdBridgeCoeff_smul, stdBridgeCoeff_smul, ← sixBridgeEquiv_three, ← sixBridgeEquiv_four,
      stdBridgeCoeff_bridgeKet_sixBridge, stdBridgeCoeff_bridgeKet_sixBridge]
    induction i using fin5_cases <;> simp

private lemma swap35_trans_swap25_trans_swap35 :
    (Equiv.swap (3 : Fin 6) 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 3 5)) =
      Equiv.swap 2 3 := by
  ext x; fin_cases x <;> decide

/-- Factorization of `repartMatrix 2 2 (Equiv.swap 2 3)` as `S * P* * S`. -/
theorem repartMatrix_swap23_eq :
    repartMatrix 2 2 (Equiv.swap 2 3) =
      repartMatrix 2 2 (Equiv.swap 3 5) * repartMatrix 2 2 (Equiv.swap 2 5) *
        repartMatrix 2 2 (Equiv.swap 3 5) := by
  rw [← swap35_trans_swap25_trans_swap35, repartMatrix_trans, repartMatrix_trans]

/-- Explicit matrix of `S * P* * S = Equiv.swap 2 3` in the ordered six-valent bridge basis. -/
theorem repartMatrix_swap23_sixBridge :
    (repartMatrix 2 2 (Equiv.swap 2 3)).submatrix sixBridgeEquiv sixBridgeEquiv =
      ![![-1 / 3, 1 / 2, 1, 0, 0],
        ![4 / 9, 5 / 6, -1 / 3, 0, 0],
        ![2 / 3, -1 / 4, 1 / 2, 0, 0],
        ![0, 0, 0, -1 / 2, 1],
        ![0, 0, 0, 3 / 4, 1 / 2]] := by
  rw [repartMatrix_swap23_eq,
    Matrix.submatrix_mul (repartMatrix 2 2 (Equiv.swap 3 5) *
        repartMatrix 2 2 (Equiv.swap 2 5))
      (repartMatrix 2 2 (Equiv.swap 3 5)) sixBridgeEquiv sixBridgeEquiv sixBridgeEquiv
      sixBridgeEquiv.bijective,
    Matrix.submatrix_mul (repartMatrix 2 2 (Equiv.swap 3 5))
      (repartMatrix 2 2 (Equiv.swap 2 5)) sixBridgeEquiv sixBridgeEquiv sixBridgeEquiv
      sixBridgeEquiv.bijective]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five]
  rw [repartMatrix_swap35_sixBridge, repartMatrix_swap25_sixBridge]
  induction i using fin5_cases <;> induction j using fin5_cases <;> simp <;> norm_num

/-- Displayed right-hand-side matrix in the second six-valent repartition step of the source. -/
def paperSecondRepartRHS : Matrix (Fin 5) (Fin 5) ℂ :=
  ![![-1 / 3, 1 / 2, 1, 0, 0],
    ![4 / 9, -1 / 6, -1, 0, 0],
    ![2 / 3, -1 / 4, 1 / 2, 0, 0],
    ![0, 0, 0, -1 / 2, 1],
    ![0, 0, 0, -3 / 4, -1 / 2]]

theorem paperSecondRepartRHS_def :
    paperSecondRepartRHS =
      ![![-1 / 3, 1 / 2, 1, 0, 0],
        ![4 / 9, -1 / 6, -1, 0, 0],
        ![2 / 3, -1 / 4, 1 / 2, 0, 0],
        ![0, 0, 0, -1 / 2, 1],
        ![0, 0, 0, -3 / 4, -1 / 2]] := by rfl

/-- The true matrix `S * P* * S` differs from the displayed RHS matrix on rows 2 and 5, while
matching identically on row 4 (`(0, 0, 0, -1/2, 1)`). -/
theorem noSixValent_second_repart_matrix_ne_paperRHS :
    (repartMatrix 2 2 (Equiv.swap 2 3)).submatrix sixBridgeEquiv sixBridgeEquiv ≠
      paperSecondRepartRHS ∧
      (∀ j : Fin 5,
        (repartMatrix 2 2 (Equiv.swap 2 3)).submatrix sixBridgeEquiv sixBridgeEquiv 3 j =
          paperSecondRepartRHS 3 j) ∧
      (repartMatrix 2 2 (Equiv.swap 2 3)).submatrix sixBridgeEquiv sixBridgeEquiv 1 1 ≠
        paperSecondRepartRHS 1 1 ∧
      (repartMatrix 2 2 (Equiv.swap 2 3)).submatrix sixBridgeEquiv sixBridgeEquiv 4 3 ≠
        paperSecondRepartRHS 4 3 := by
  rw [repartMatrix_swap23_sixBridge, paperSecondRepartRHS_def]
  have h11 : (5 / 6 : ℂ) ≠ -1 / 6 := by norm_num
  have h43 : (3 / 4 : ℂ) ≠ -3 / 4 := by norm_num
  refine ⟨fun h ↦ h11 (by simpa using congr_fun₂ h 1 1), fun j ↦ ?_, by simpa using h11,
    by simpa using h43⟩
  fin_cases j <;> simp

private lemma mulVec_sixBridge_apply (σ : Equiv.Perm (Fin 6)) (c : BridgeIndex 2 2 → ℂ)
    (i : Fin 5) :
    (repartMatrix 2 2 σ *ᵥ c) (sixBridgeEquiv i) =
      ∑ j : Fin 5, (repartMatrix 2 2 σ).submatrix sixBridgeEquiv sixBridgeEquiv i j *
        c (sixBridgeEquiv j) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp sixBridgeEquiv]
  rfl

end SixRepartitionMatrices

/-! ### 4. Parameter Forcing under `P*` and Algorithm 4.6 Termination -/

section SixRepartitionForcing

/-- Vector-level parameter forcing under `P*`: if both `c` and
`repartMatrix 2 2 (Equiv.swap 2 5) *ᵥ c` solve the balanced master equations at `0 < l`, then
`c sixB10 = 0`, `c sixB01 = 0`, `c sixB11 = (2 / 3) * c sixB33`,
`‖c sixB11‖ = (2 / 3) * Real.sqrt l`, and `‖c sixB00‖ = Real.sqrt l / 2`. -/
theorem six_repart_swap25_forces_coeff {c : BridgeIndex 2 2 → ℂ} {l : ℝ} (hl : 0 < l)
    (hc : ∀ (d : ℕ) (j j' : SpinPath 2 d),
      ∑ k : SpinPath 2 d, c ⟨d, j, k⟩ * star (c ⟨d, j', k⟩) * (thetaVal k : ℂ) =
        if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0)
    (hc' : ∀ (d : ℕ) (j j' : SpinPath 2 d),
      ∑ k : SpinPath 2 d,
          (repartMatrix 2 2 (Equiv.swap 2 5) *ᵥ c) ⟨d, j, k⟩ *
            star ((repartMatrix 2 2 (Equiv.swap 2 5) *ᵥ c) ⟨d, j', k⟩) *
            (thetaVal k : ℂ) =
        if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0) :
    c sixB10 = 0 ∧
      c sixB01 = 0 ∧
      c sixB11 = (2 / 3 : ℂ) * c sixB33 ∧
      ‖c sixB11‖ = (2 / 3) * Real.sqrt l ∧
      ‖c sixB00‖ = Real.sqrt l / 2 := by
  let c' := repartMatrix 2 2 (Equiv.swap 2 5) *ᵥ c
  obtain ⟨h1, h2, h3, h4⟩ := six_master_equations_of_master hc
  obtain ⟨h1', _, _, h4'⟩ := six_master_equations_of_master hc'
  obtain ⟨h10_sq, h00_norm, h01_sq⟩ := six_master_norm_relations hl h2 h3 h4
  have hrow (i : Fin 5) : c' (sixBridgeEquiv i) = ∑ j : Fin 5,
      (![![-1 / 3, -1, 0, 0, 0], ![-8 / 9, 1 / 3, 0, 0, 0],
         ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]] : Matrix (Fin 5) (Fin 5) ℂ)
        i j * c (sixBridgeEquiv j) := by
    have hv := mulVec_sixBridge_apply (Equiv.swap 2 5) c i
    rwa [repartMatrix_swap25_sixBridge] at hv
  simp only [Fin.sum_univ_five, sixBridgeEquiv_zero, sixBridgeEquiv_one, sixBridgeEquiv_two,
    sixBridgeEquiv_three, sixBridgeEquiv_four] at hrow
  have hc'33 : c' sixB33 = (-1 / 3 : ℂ) * c sixB33 - c sixB11 := by
    simpa [c'] using (hrow 0).trans (by norm_num; ring)
  have hc'11 : c' sixB11 = (-8 / 9 : ℂ) * c sixB33 + (1 / 3 : ℂ) * c sixB11 := by
    simpa [c'] using hrow 1
  have hc'10 : c' sixB10 = c sixB10 := by simpa [c'] using (hrow 2).trans (by norm_num)
  have hc'01 : c' sixB01 = c sixB01 := by simpa [c'] using (hrow 3).trans (by norm_num)
  have hc'00 : c' sixB00 = -c sixB00 := by simpa [c'] using (hrow 4).trans (by norm_num)
  have hc10_zero : c sixB10 = 0 := by
    by_contra hc10_ne
    have h01_ne : c sixB01 ≠ 0 := by
      intro h01_z
      have hsq : ‖c sixB10‖ ^ 2 = 0 := by
        rw [h10_sq, ← h01_sq, h01_z, norm_zero, zero_pow two_ne_zero]
      exact hc10_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    change 4 * c' sixB00 * star (c' sixB10) + 3 * c' sixB01 * star (c' sixB11) = 0 at h4'
    rw [hc'00, hc'10, hc'01] at h4'
    have hsum4 : 3 * c sixB01 * (star (c sixB11) + star (c' sixB11)) = 0 := by
      linear_combination h4 + h4'
    have hstar_eq : star (c sixB11) + star (c' sixB11) = 0 :=
      (mul_eq_zero.mp hsum4).resolve_left (mul_ne_zero (by norm_num) h01_ne)
    have hsum_c : c sixB11 + c' sixB11 = 0 := by simpa using congrArg star hstar_eq
    have hc11_eq : c sixB11 = (2 / 3 : ℂ) * c sixB33 := by
      rw [hc'11] at hsum_c
      linear_combination (3 / 4 : ℂ) * hsum_c
    have hnorm11_sq : ‖c sixB11‖ ^ 2 = (4 / 9) * l := by
      rw [hc11_eq, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        mul_pow, h1]
      norm_num
    have h10_z : ‖c sixB10‖ ^ 2 = 0 := by rw [h10_sq, hnorm11_sq]; ring
    exact hc10_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h10_z))
  have hc01_zero : c sixB01 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [h01_sq, ← h10_sq, hc10_zero, norm_zero, zero_pow two_ne_zero]))
  have h11_sq : ‖c sixB11‖ ^ 2 = (4 / 9) * l := by
    have hz : ‖c sixB10‖ ^ 2 = 0 := by rw [hc10_zero, norm_zero, zero_pow two_ne_zero]
    linarith
  have h11_norm : ‖c sixB11‖ = (2 / 3) * Real.sqrt l :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt hl.le]; linarith)
  have h00_val : ‖c sixB00‖ = Real.sqrt l / 2 := by rw [h00_norm, h11_norm]; ring
  have hc11_eq : c sixB11 = (2 / 3 : ℂ) * c sixB33 := by
    have hcross : c' sixB33 * star (c' sixB33) = (l : ℂ) := by
      rw [mul_star_self_eq_norm_sq, h1']
    have h33_c : c sixB33 * star (c sixB33) = (l : ℂ) := by
      rw [mul_star_self_eq_norm_sq, h1]
    have h11_c : c sixB11 * star (c sixB11) = ((4 / 9 : ℝ) * l : ℂ) := by
      rw [mul_star_self_eq_norm_sq]; exact_mod_cast h11_sq
    rw [hc'33] at hcross
    have hre :
        c sixB33 * star (c sixB11) + star (c sixB33) * c sixB11 = (4 / 3 : ℂ) * (l : ℂ) := by
      have hexp : ((-1 / 3 : ℂ) * c sixB33 - c sixB11) *
            star ((-1 / 3 : ℂ) * c sixB33 - c sixB11) =
          (1 / 9 : ℂ) * (c sixB33 * star (c sixB33)) + c sixB11 * star (c sixB11) +
            (1 / 3 : ℂ) * (c sixB33 * star (c sixB11) + star (c sixB33) * c sixB11) := by
        simp only [star_sub, star_mul', star_div₀, star_neg, star_one, star_ofNat]; ring
      rw [hexp, h33_c, h11_c] at hcross
      push_cast at hcross ⊢
      linear_combination 3 * hcross
    have hdiff_sq : (c sixB11 - (2 / 3 : ℂ) * c sixB33) *
        star (c sixB11 - (2 / 3 : ℂ) * c sixB33) = 0 := by
      have hexp : (c sixB11 - (2 / 3 : ℂ) * c sixB33) *
            star (c sixB11 - (2 / 3 : ℂ) * c sixB33) =
          c sixB11 * star (c sixB11) + (4 / 9 : ℂ) * (c sixB33 * star (c sixB33)) -
            (2 / 3 : ℂ) * (c sixB33 * star (c sixB11) + star (c sixB33) * c sixB11) := by
        simp only [star_sub, star_mul', star_div₀, star_ofNat]; ring
      rw [hexp, h11_c, h33_c, hre]
      push_cast; ring
    rw [mul_star_self_eq_norm_sq] at hdiff_sq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective hdiff_sq)))
  exact ⟨hc10_zero, hc01_zero, hc11_eq, h11_norm, h00_val⟩

/-- Tensor-level parameter forcing under `P* = Equiv.swap 2 5` for an `SU(2)`-invariant 6-qubit
tensor `I` when both `I` and `permuteTensor (Equiv.swap 2 5) I` satisfy the balanced partial
isometry condition with `0 < l`. -/
theorem six_repart_swap25_forces {I : EuclideanSpace ℂ (Fin 6 → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) {l : ℝ} (hl_pos : 0 < l)
    (hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2) I = (l : ℂ) • LinearMap.id)
    (hl25 : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2)
          (permuteTensor (Equiv.swap 2 5) I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 2 2)
          (permuteTensor (Equiv.swap 2 5) I) = (l : ℂ) • LinearMap.id) :
    stdBridgeCoeff I sixB10 = 0 ∧
      stdBridgeCoeff I sixB01 = 0 ∧
      stdBridgeCoeff I sixB11 = (2 / 3 : ℂ) * stdBridgeCoeff I sixB33 ∧
      ‖stdBridgeCoeff I sixB11‖ = (2 / 3) * Real.sqrt l ∧
      ‖stdBridgeCoeff I sixB00‖ = Real.sqrt l / 2 := by
  have hmaster := (stdBipartitionOp_adjoint_comp_eq_smul_iff_master hI l).mp hl
  have hinv25 := isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 2 5) hI
  have hmaster25 := (stdBipartitionOp_adjoint_comp_eq_smul_iff_master hinv25 l).mp hl25
  rw [stdBridgeCoeff_permuteTensor_eq (Equiv.swap 2 5) hI] at hmaster25
  exact six_repart_swap25_forces_coeff hl_pos hmaster hmaster25

/-- Termination of Algorithm 4.6 for 6-valent qubits: no nonzero coefficient vector satisfies
`SatisfiesAlgIPT 2 c`. -/
theorem no_nonzero_satisfiesAlgIPT_two (c : BridgeIndex 2 2 → ℂ) (hc : SatisfiesAlgIPT 2 c) :
    c = 0 := by
  obtain ⟨l, hl⟩ := (satisfiesAlgIPT_iff 2 c).mp hc
  have hl0 : ∀ d j j',
      ∑ k : SpinPath 2 d, c ⟨d, j, k⟩ * star (c ⟨d, j', k⟩) * (thetaVal k : ℂ) =
        if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 := by
    have h0 := hl 0
    simpa [algIPTPerm_zero, repartMatrix_one, Matrix.one_mulVec] using h0
  obtain ⟨h1, h2, h3, _⟩ := six_master_equations_of_master hl0
  have hl_nn : 0 ≤ l := by rw [← h1]; exact sq_nonneg _
  rcases eq_or_lt_of_le hl_nn with rfl | hl_pos
  · ext p
    have h33 : c sixB33 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have h11 : c sixB11 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖c sixB11‖, sq_nonneg ‖c sixB10‖]))
    have h10 : c sixB10 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖c sixB11‖, sq_nonneg ‖c sixB10‖]))
    have h00 : c sixB00 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖c sixB00‖, sq_nonneg ‖c sixB01‖]))
    have h01 : c sixB01 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖c sixB00‖, sq_nonneg ‖c sixB01‖]))
    rcases sixBridge_exhaustive p with rfl | rfl | rfl | rfl | rfl <;>
      simp [h33, h11, h10, h01, h00]
  · have halg1 : algIPTPerm 2 1 = Equiv.swap 2 5 := by
      rw [show (1 : Fin 4) = Fin.succ 0 from rfl, algIPTPerm_succ]
      ext x; fin_cases x <;> decide
    have halg3 : algIPTPerm 2 3 = Equiv.swap 2 3 := by
      rw [show (3 : Fin 4) = Fin.succ 2 from rfl, algIPTPerm_succ]
      ext x; fin_cases x <;> decide
    have hl1 := hl 1
    rw [halg1] at hl1
    obtain ⟨hc10, _, hc11, _, _⟩ := six_repart_swap25_forces_coeff hl_pos hl0 hl1
    have hl3 := hl 3
    rw [halg3] at hl3
    obtain ⟨h3_33, _, _, _⟩ := six_master_equations_of_master hl3
    have hc3_33 : (repartMatrix 2 2 (Equiv.swap 2 3) *ᵥ c) sixB33 = 0 := by
      have hv := mulVec_sixBridge_apply (Equiv.swap 2 3) c 0
      rw [repartMatrix_swap23_sixBridge, Fin.sum_univ_five] at hv
      simp only [sixBridgeEquiv_zero, sixBridgeEquiv_one, sixBridgeEquiv_two,
        sixBridgeEquiv_three, sixBridgeEquiv_four] at hv
      rw [hv, hc11, hc10]
      simp; ring
    rw [hc3_33, norm_zero, zero_pow two_ne_zero] at h3_33
    linarith

end SixRepartitionForcing

/-! ### 5. Nonexistence of Six-Valent Invariant Perfect Qubit Tensors -/

section SixValentVanishing

/-- Every 6-valent `SU(2)`-invariant perfect qubit tensor on `stdSpinHalf` vanishes. -/
theorem eq_zero_of_isInvariantPerfectTensor_six_stdSpinHalf
    {I : EuclideanSpace ℂ (Fin 6 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    I = 0 := by
  by_contra hI_ne
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff _ I).mp hI
  have hbal : 2 * (stdLeftSet 2 2).card ≤ 6 := by rw [card_stdLeftSet]
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf (stdLeftSet 2 2) hbal
  have hl_pos : 0 < l := IsPerfectTensor.scale_pos hI_ne (stdLeftSet 2 2) hl
  have hperf25 : IsPerfectTensor (permuteTensor (Equiv.swap 2 5) I) :=
    (isPerfectTensor_permuteTensor_iff (Equiv.swap 2 5) I).mpr hI_perf
  obtain ⟨l25, hl25⟩ := (isPerfectTensor_iff _).mp hperf25 (stdLeftSet 2 2) hbal
  rw [scale_eq_of_permuteTensor (Equiv.swap 2 5) (stdLeftSet 2 2) I hl hl25] at hl25
  obtain ⟨_, hc01, _, _, hc00_norm⟩ := six_repart_swap25_forces hI_inv hl_pos hl hl25
  let I'' := permuteTensor (Equiv.swap 2 3) I
  have hI''_inv : IsInvariantTensor (fun _ ↦ stdSpinHalf) I'' :=
    isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 2 3) hI_inv
  have hI''_perf : IsPerfectTensor I'' :=
    (isPerfectTensor_permuteTensor_iff (Equiv.swap 2 3) I).mpr hI_perf
  obtain ⟨l23, hl23⟩ := (isPerfectTensor_iff _).mp hI''_perf (stdLeftSet 2 2) hbal
  rw [scale_eq_of_permuteTensor (Equiv.swap 2 3) (stdLeftSet 2 2) I hl hl23] at hl23
  have hperf23_25 : IsPerfectTensor (permuteTensor (Equiv.swap 2 5) I'') :=
    (isPerfectTensor_permuteTensor_iff (Equiv.swap 2 5) I'').mpr hI''_perf
  obtain ⟨l23_25, hl23_25⟩ := (isPerfectTensor_iff _).mp hperf23_25 (stdLeftSet 2 2) hbal
  rw [scale_eq_of_permuteTensor (Equiv.swap 2 5) (stdLeftSet 2 2) I'' hl23 hl23_25] at hl23_25
  obtain ⟨_, hc''01, _, _, _⟩ := six_repart_swap25_forces hI''_inv hl_pos hl23 hl23_25
  have hc''01_eq : stdBridgeCoeff I'' sixB01 = stdBridgeCoeff I sixB00 := by
    dsimp only [I'']
    rw [stdBridgeCoeff_permuteTensor_eq (Equiv.swap 2 3) hI_inv]
    have hv := mulVec_sixBridge_apply (Equiv.swap 2 3) (stdBridgeCoeff I) 3
    rw [repartMatrix_swap23_sixBridge, Fin.sum_univ_five] at hv
    simp only [sixBridgeEquiv_zero, sixBridgeEquiv_one, sixBridgeEquiv_two,
      sixBridgeEquiv_three, sixBridgeEquiv_four] at hv
    rw [hv, hc01]
    simp
  have hc00_zero : ‖stdBridgeCoeff I sixB00‖ = 0 := by
    rw [← hc''01_eq, hc''01, norm_zero]
  have hsqrt_pos : 0 < Real.sqrt l / 2 := by positivity
  linarith

/-- For any continuous unitary 2-dimensional site representations `π i ≃ symPower 1`, every
6-valent `SU(2)`-invariant perfect tensor vanishes. -/
theorem eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform
    {π : ∀ _ : Fin 6, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin 6 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I) :
    I = 0 := by
  have hV_ex : ∀ i : Fin 6, ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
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
  choose V hV hV' hint using hV_ex
  have hstd : IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf)
      (siteTransport (d := fun _ ↦ 1) V I) :=
    (isInvariantPerfectTensor_siteTransport_iff (d := fun _ ↦ 1) hV hV' hint I).mpr hI
  have h0 := eq_zero_of_isInvariantPerfectTensor_six_stdSpinHalf hstd
  exact (siteTransport_eq_zero_iff (d := fun _ ↦ 1) hV I).mp h0

/-- For any continuous unitary irreducible `SU(2)` site representations `π i ≃ symPower (d i)` on
6 legs encoding at least one qubit (`∃ i₀, d i₀ = 1`), every `SU(2)`-invariant perfect tensor
vanishes. -/
theorem eq_zero_of_isInvariantPerfectTensor_six_qubits_irred {d : Fin 6 → ℕ}
    {π : ∀ i : Fin 6, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hq : ∃ i₀ : Fin 6, d i₀ = 1)
    {I : EuclideanSpace ℂ (∀ i : Fin 6, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) :
    I = 0 := by
  by_contra hI_ne
  have hd : d = fun _ : Fin 6 ↦ 1 :=
    funext (all_qubits_of_even_valence_exists_qubit hπc hπu hπe
      (by decide : Even 6) hI hI_ne hq)
  subst hd
  exact hI_ne (eq_zero_of_isInvariantPerfectTensor_six_qubits_uniform hπu hπe hI)

end SixValentVanishing

end Papers.arxiv_2210_02483
