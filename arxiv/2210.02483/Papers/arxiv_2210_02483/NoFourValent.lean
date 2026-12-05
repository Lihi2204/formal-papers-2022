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

public import Papers.arxiv_2210_02483.Repartitions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Bridge-State Proof of No Four-Valent Invariant Perfect Qubit Tensors (Proof II)

This module formalizes the bridge-state proof of Theorem 3.5 (`Chapters/nogo.tex`, lines 1–8, and
Appendix D `Chapters/no_4v.tex`, Proof II of ) of Mansuroglu and Sahlmann
(`arXiv:2210.02483v1`) under standard Lean axioms. It is structurally independent of
`NoFourValentIrred`, proceeding directly via the two-dimensional four-qubit bridge basis
`BridgeIndex 1 1`, the Master Equation, and the cross-bridge repartition matrices of Algorithm 4.6
(`algIPTPerm 1`).

## Main declarations

* `Papers.arxiv_2210_02483.fourSpin0`, `Papers.arxiv_2210_02483.fourSpin1`,
  `Papers.arxiv_2210_02483.fourBridge0`, `Papers.arxiv_2210_02483.fourBridge1`,
  `Papers.arxiv_2210_02483.fourBridgeEquiv`, `Papers.arxiv_2210_02483.sum_fourBridge`:
  enumeration of the two spin-`0` and spin-`1` four-qubit bridge basis states (`BridgeIndex 1 1`),
  their theta-network values, and explicit `leviCivita` formulas.
* `Papers.arxiv_2210_02483.four_master_norm_sq`,
  `Papers.arxiv_2210_02483.exists_phases_of_four_master`:
  exact norm-squared and polar phase parametrization of the 4-qubit Master Equation solution.
* `Papers.arxiv_2210_02483.stdBridgeCoeff_swap13_four`,
  `Papers.arxiv_2210_02483.stdBridgeCoeff_swap23_four`,
  `Papers.arxiv_2210_02483.stdBridgeCoeff_swap12_four`:
  bridge-coefficient transformations under `P^*` (`Equiv.swap 1 3`), `P_{3,4}` (`Equiv.swap 2 3`),
  and `P_{3,4} P^* P_{3,4}` (`Equiv.swap 1 2`).
* `Papers.arxiv_2210_02483.cos_phase_eq_one_of_swap13`,
  `Papers.arxiv_2210_02483.cos_phase_eq_neg_one_of_swap12`,
  `Papers.arxiv_2210_02483.eq_zero_of_satisfiesAlgIPT_one`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_four_proofII`,
  `Papers.arxiv_2210_02483.eq_zero_of_isInvariantPerfectTensor_four_proofII_irred`,
  `Papers.arxiv_2210_02483.isInvariantPerfectTensor_four_iff_satisfiesAlgIPT`:
  contradictory relative-phase constraints `cos (φ₁ - φ₀) = 1` vs `cos (φ₁ - φ₀) = -1`, Proof II
  of Theorem 3.5, and equivalence with Algorithm 4.6 (`SatisfiesAlgIPT 1`).

## Source correspondence

* `Chapters/nogo.tex` (lines 1–8):
  - Proof sketch of Theorem 3.5 via Algorithm 4.6: `four_master_norm_sq`,
    `cos_phase_eq_one_of_swap13`, `cos_phase_eq_neg_one_of_swap12`,
    `eq_zero_of_isInvariantPerfectTensor_four_proofII`.
* `Chapters/no_4v.tex` (Appendix D, lines 1–70):
  - Two-state bridge decomposition (`fourBridge0`, `fourBridge1`, `sum_fourBridge`) and explicit
    theta values (`thetaVal_fourSpin0`, `thetaVal_fourSpin1`, `thetaConcat_fourBridge0`,
    `thetaConcat_fourBridge1`).
  - Master Equation solution (eqs. (D.2)–(D.3)): `four_master_norm_sq`,
    `exists_phases_of_four_master`.
  - First repartition binor identity (eqs. ,
    ): `permuteTensor_swap13_fourBridge0_sub_id`,
    `permuteTensor_swap13_fourBridge1_sub_id`, `repartMatrix_swap13_four`,
    `stdBridgeCoeff_swap13_four`.
  - Relative-phase constraints (eqs. , ,
    ): `cos_phase_eq_one_of_swap13`.
  - Conjugated repartition `P_{3,4} P^* P_{3,4}`
    (eqs.  [eq. (D.9)], (D.10)–(D.12)):
    `stdBridgeCoeff_swap23_four`, `repartMatrix_swap12_eq`, `stdBridgeCoeff_swap12_four`,
    `cos_phase_eq_neg_one_of_swap12`, `eq_zero_of_isInvariantPerfectTensor_four_proofII`,
    `eq_zero_of_isInvariantPerfectTensor_four_proofII_irred`,
    `isInvariantPerfectTensor_four_iff_satisfiesAlgIPT`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Four-valent bridge basis (`BridgeIndex 1 1`) and explicit `leviCivita` formulas -/

section FourValentBridgeBasis

/-- Spin-`0` (`d = 0`) coupling path on two qubits (`1/2 ⊗ 1/2 → 0`). -/
def fourSpin0 : SpinPath 1 0 := .down .base

/-- Definitional expansion of `fourSpin0`. -/
theorem fourSpin0_def : fourSpin0 = SpinPath.down SpinPath.base := by rfl

/-- Spin-`1` (`d = 2`) coupling path on two qubits (`1/2 ⊗ 1/2 → 1`). -/
def fourSpin1 : SpinPath 1 2 := .up .base

/-- Definitional expansion of `fourSpin1`. -/
theorem fourSpin1_def : fourSpin1 = SpinPath.up SpinPath.base := by rfl

/-- Identification of `fourSpin1` with `maxSpinPath 1`. -/
theorem fourSpin1_eq_maxSpinPath : fourSpin1 = maxSpinPath 1 := by
  rw [fourSpin1_def, maxSpinPath_succ, maxSpinPath_zero]

@[simp]
theorem thetaVal_fourSpin0 : thetaVal fourSpin0 = 2 := by
  rw [fourSpin0_def, thetaVal_down, thetaVal_base]

@[simp]
theorem thetaVal_fourSpin1 : thetaVal fourSpin1 = 3 := by
  rw [fourSpin1_def, thetaVal_up, thetaVal_base]
  norm_num

/-- Uniqueness of `SpinPath 1 0`. -/
theorem eq_fourSpin0 (p : SpinPath 1 0) : p = fourSpin0 := by
  cases p with
  | down q =>
    cases q
    rfl

/-- `SpinPath 1 0` has `fourSpin0` as its unique inhabitant. -/
instance instUniqueSpinPathFourZero : Unique (SpinPath 1 0) where
  default := fourSpin0
  uniq := eq_fourSpin0

/-- Uniqueness of `SpinPath 1 2`. -/
theorem eq_fourSpin1 (p : SpinPath 1 2) : p = fourSpin1 := by
  rw [fourSpin1_eq_maxSpinPath]
  exact eq_maxSpinPath p

/-- Every two-qubit spin coupling path `SpinPath 1 d` ends at `d = 0` or `d = 2`. -/
theorem spinPath_one_eq_zero_or_two {d : ℕ} (p : SpinPath 1 d) : d = 0 ∨ d = 2 := by
  cases p with
  | up q => cases q; exact Or.inr rfl
  | down q => cases q; exact Or.inl rfl

/-- There are no two-qubit spin coupling paths `SpinPath 1 d` for `d ∉ {0, 2}`. -/
theorem isEmpty_spinPath_one {d : ℕ} (h0 : d ≠ 0) (h2 : d ≠ 2) : IsEmpty (SpinPath 1 d) :=
  ⟨fun p ↦ (spinPath_one_eq_zero_or_two p).elim h0 h2⟩

/-- Spin-`0` channel four-qubit bridge index `⟨0, fourSpin0, fourSpin0⟩`. -/
def fourBridge0 : BridgeIndex 1 1 := ⟨0, fourSpin0, fourSpin0⟩

/-- Definitional expansion of `fourBridge0`. -/
theorem fourBridge0_def : fourBridge0 = ⟨0, fourSpin0, fourSpin0⟩ := by rfl

/-- Spin-`1` channel four-qubit bridge index `⟨2, fourSpin1, fourSpin1⟩`. -/
def fourBridge1 : BridgeIndex 1 1 := ⟨2, fourSpin1, fourSpin1⟩

/-- Definitional expansion of `fourBridge1`. -/
theorem fourBridge1_def : fourBridge1 = ⟨2, fourSpin1, fourSpin1⟩ := by rfl

@[simp] theorem fourBridge0_fst : fourBridge0.1 = 0 := by rfl
@[simp] theorem fourBridge1_fst : fourBridge1.1 = 2 := by rfl

@[simp]
theorem thetaConcat_fourBridge0 : thetaConcat fourBridge0 = 4 := by
  rw [fourBridge0_def, thetaConcat_apply, thetaVal_fourSpin0]
  norm_num

@[simp]
theorem thetaConcat_fourBridge1 : thetaConcat fourBridge1 = 3 := by
  rw [fourBridge1_def, thetaConcat_apply, thetaVal_fourSpin1]
  norm_num

theorem fourBridge0_ne_fourBridge1 : fourBridge0 ≠ fourBridge1 := by
  intro h
  have hd := congrArg Sigma.fst h
  simp at hd

/-- Every four-qubit bridge index `p : BridgeIndex 1 1` is either `fourBridge0` or `fourBridge1`.
-/
theorem fourBridge_eq_zero_or_one (p : BridgeIndex 1 1) :
    p = fourBridge0 ∨ p = fourBridge1 := by
  rcases p with ⟨d, j, k⟩
  rcases spinPath_one_eq_zero_or_two j with rfl | rfl
  · left; rw [eq_fourSpin0 j, eq_fourSpin0 k, fourBridge0_def]
  · right; rw [eq_fourSpin1 j, eq_fourSpin1 k, fourBridge1_def]

/-- Canonical enumeration `Fin 2 ≃ BridgeIndex 1 1` sending `0 ↦ fourBridge0` and
`1 ↦ fourBridge1`. -/
def fourBridgeEquiv : Fin 2 ≃ BridgeIndex 1 1 where
  toFun i := if i = 0 then fourBridge0 else fourBridge1
  invFun p := if p.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv p := by rcases fourBridge_eq_zero_or_one p with rfl | rfl <;> simp

@[simp]
theorem fourBridgeEquiv_zero : fourBridgeEquiv 0 = fourBridge0 := by rfl

@[simp]
theorem fourBridgeEquiv_one : fourBridgeEquiv 1 = fourBridge1 := by rfl

/-- Summation over `BridgeIndex 1 1` reduces to the two channels `fourBridge0` and `fourBridge1`.
-/
theorem sum_bridgeIndex_four {M : Type*} [AddCommMonoid M] (f : BridgeIndex 1 1 → M) :
    (∑ p : BridgeIndex 1 1, f p) = f fourBridge0 + f fourBridge1 := by
  rw [← Equiv.sum_comp fourBridgeEquiv, Fin.sum_univ_two,
    fourBridgeEquiv_zero, fourBridgeEquiv_one]

/-- Two-term bridge-state expansion for any `SU(2)`-invariant 4-qubit tensor. -/
theorem sum_fourBridge {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    I = stdBridgeCoeff I fourBridge0 • bridgeKet fourBridge0 +
      stdBridgeCoeff I fourBridge1 • bridgeKet fourBridge1 := by
  refine (sum_stdBridgeCoeff_smul_bridgeKet (m₁ := 1) (m₂ := 1) hI).trans ?_
  exact sum_bridgeIndex_four fun p ↦ stdBridgeCoeff I p • bridgeKet p

private def fin2PairEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p := ![p.1, p.2]
  invFun y := (y 0, y 1)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv y := by ext i; fin_cases i <;> rfl

private lemma star_leviCivita_entry (a b : Fin 2) : star (leviCivita a b) = leviCivita a b := by
  fin_cases a <;> fin_cases b <;> simp

private lemma bridgeKet_one_one_apply (p : BridgeIndex 1 1) (σ : Fin 4 → Fin 2) :
    (bridgeKet p).ofLp σ =
      ∑ y : Fin 2 → Fin 2,
        bridgeOp p ![σ 2, σ 3] y * (leviCivita (σ 0) (y 0) * leviCivita (σ 1) (y 1)) := by
  rw [bridgeKet_apply, bridgeKetOfEquiv_apply, Matrix.mul_apply]
  let e := Equiv.arrowCongr (stdLeftEquiv 1 1) (Equiv.refl (Fin 2))
  rw [← Equiv.sum_comp e]
  have hbip := (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2)).symm_apply_apply σ
  have ha (k : Fin 2) :
      (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2) σ).1 (stdLeftEquiv 1 1 k) =
        σ (stdLeftEquiv 1 1 k).1 := by
    have hk := congr_fun hbip (stdLeftEquiv 1 1 k).1
    rwa [bipartitionEquiv_symm_mem _ _ _ (stdLeftEquiv 1 1 k).2, Subtype.coe_eta] at hk
  have hb (k : Fin 2) :
      (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2) σ).2 (stdRightEquiv 1 1 k) =
        σ (stdRightEquiv 1 1 k).1 := by
    have hk := congr_fun hbip (stdRightEquiv 1 1 k).1
    rwa [bipartitionEquiv_symm_notMem _ _ _ (stdRightEquiv 1 1 k).2, Subtype.coe_eta] at hk
  have hb_eq : (fun k : Fin 2 ↦
        (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2) σ).2 (stdRightEquiv 1 1 k)) =
      ![σ 2, σ 3] := by
    funext k
    rw [hb k, coe_stdRightEquiv_apply]
    fin_cases k <;> rfl
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy_eq : (fun k : Fin 2 ↦ e y (stdLeftEquiv 1 1 k)) = y := by ext k; simp [e]
  simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.piKronecker_apply,
    hb_eq, hy_eq]
  congr 1
  rw [← Equiv.prod_comp (stdLeftEquiv 1 1), Fin.prod_univ_two, star_mul']
  have he0 : e y (stdLeftEquiv 1 1 0) = y 0 := by simp [e]
  have he1 : e y (stdLeftEquiv 1 1 1) = y 1 := by simp [e]
  have ha0 : (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2) σ).1 (stdLeftEquiv 1 1 0) =
      σ 0 := by rw [ha 0, coe_stdLeftEquiv_apply]; rfl
  have ha1 : (bipartitionEquiv (stdLeftSet 1 1) (fun _ ↦ Fin 2) σ).1 (stdLeftEquiv 1 1 1) =
      σ 1 := by rw [ha 1, coe_stdLeftEquiv_apply]; rfl
  rw [he0, he1, ha0, ha1, star_leviCivita_entry, star_leviCivita_entry]

private lemma stepMap_fourSpin0_apply (w : Fin 0 → Fin 2) (z : Fin 2 → Fin 2) :
    stepMap fourSpin0 w z = leviCivita (z 0) (z 1) := by
  rw [fourSpin0_def, stepMap_down, stepMap_base, appendId_one, Matrix.mul_one,
    contractStep_apply, symProj_one]
  have h1 : ∀ u : Fin 2,
      (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (Fin.snoc w u) (Fin.init z) =
        if u = z 0 then 1 else 0 := by
    intro u
    have hiff : Fin.snoc w u = Fin.init z ↔ u = z 0 :=
      ⟨fun h ↦ by
          have h0 := congr_fun h (Fin.last 0)
          rw [Fin.snoc_last] at h0
          exact h0,
        fun h ↦ by subst h; ext i; rw [Fin.eq_zero i]; rfl⟩
    rw [Matrix.one_apply]
    exact if_congr hiff rfl rfl
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Explicit `leviCivita` entry formula for the spin-`0` bridge ket `bridgeKet fourBridge0`. -/
theorem bridgeKet_fourBridge0_apply (σ : Fin 4 → Fin 2) :
    (bridgeKet fourBridge0).ofLp σ = leviCivita (σ 0) (σ 1) * leviCivita (σ 2) (σ 3) := by
  rw [bridgeKet_one_one_apply]
  have hOp (y : Fin 2 → Fin 2) :
      bridgeOp fourBridge0 ![σ 2, σ 3] y =
        leviCivita (σ 2) (σ 3) * leviCivita (y 0) (y 1) := by
    rw [bridgeOp_apply, fourBridge0_def, Matrix.mul_apply, Fintype.sum_unique]
    simp only [Matrix.conjTranspose_apply, stepMap_fourSpin0_apply]
    have hz : (![σ 2, σ 3] : Fin 2 → Fin 2) 0 = σ 2 ∧
        (![σ 2, σ 3] : Fin 2 → Fin 2) 1 = σ 3 := ⟨rfl, rfl⟩
    rw [hz.1, hz.2, star_leviCivita_entry]
  simp_rw [hOp]
  rw [← Equiv.sum_comp fin2PairEquiv, Fintype.sum_prod_type]
  simp only [fin2PairEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (∑ a : Fin 2, ∑ b : Fin 2,
        leviCivita (σ 2) (σ 3) * leviCivita a b *
          (leviCivita (σ 0) a * leviCivita (σ 1) b)) =
      leviCivita (σ 2) (σ 3) *
        ∑ a : Fin 2, ∑ b : Fin 2, leviCivita a b * leviCivita (σ 0) a * leviCivita (σ 1) b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hlevi (u v : Fin 2) :
      (∑ a : Fin 2, ∑ b : Fin 2, leviCivita a b * leviCivita u a * leviCivita v b) =
        leviCivita u v := by
    fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two]
  rw [hsum, hlevi, mul_comm]

/-- Explicit `leviCivita` entry formula for the spin-`1` bridge ket `bridgeKet fourBridge1`. -/
theorem bridgeKet_fourBridge1_apply (σ : Fin 4 → Fin 2) :
    (bridgeKet fourBridge1).ofLp σ =
      (2 : ℂ)⁻¹ *
        (leviCivita (σ 0) (σ 2) * leviCivita (σ 1) (σ 3) +
          leviCivita (σ 0) (σ 3) * leviCivita (σ 1) (σ 2)) := by
  rw [bridgeKet_one_one_apply]
  have hOp : bridgeOp fourBridge1 = symProj 2 := by
    rw [fourBridge1_def, bridgeOp_def, fourSpin1_def, stepMap_up, stepMap_base, appendId_one,
      Matrix.mul_one, symProj_conjTranspose, symProj_mul_self]
  rw [hOp]
  simp_rw [symProj_two_apply]
  have hswap : (![σ 2, σ 3] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![σ 3, σ 2] := by
    ext i; fin_cases i <;> simp
  simp_rw [hswap]
  have hterm (y : Fin 2 → Fin 2) :
      (2 : ℂ)⁻¹ * ((if ![σ 2, σ 3] = y then (1 : ℂ) else 0) +
            (if ![σ 3, σ 2] = y then 1 else 0)) *
          (leviCivita (σ 0) (y 0) * leviCivita (σ 1) (y 1)) =
        (2 : ℂ)⁻¹ *
          ((if ![σ 2, σ 3] = y then leviCivita (σ 0) (y 0) * leviCivita (σ 1) (y 1) else 0) +
            (if ![σ 3, σ 2] = y then
              leviCivita (σ 0) (y 0) * leviCivita (σ 1) (y 1) else 0)) := by
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma leviCivita_swap_add (a b c d : Fin 2) :
    leviCivita a b * leviCivita c d + leviCivita a d * leviCivita b c =
      leviCivita a c * leviCivita b d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Four-qubit identity tensor across `(0, 1) → (2, 3)` in the bridge basis:
`fourIdentityKet = (1 / 2) • bridgeKet fourBridge0 + bridgeKet fourBridge1`. -/
def fourIdentityKet : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  (1 / 2 : ℂ) • bridgeKet fourBridge0 + bridgeKet fourBridge1

/-- Definitional expansion of `fourIdentityKet`. -/
theorem fourIdentityKet_def :
    fourIdentityKet = (1 / 2 : ℂ) • bridgeKet fourBridge0 + bridgeKet fourBridge1 := by rfl

/-- Explicit `leviCivita` entry formula `fourIdentityKet.ofLp σ = ε(σ 0, σ 2) * ε(σ 1, σ 3)`. -/
theorem fourIdentityKet_apply (σ : Fin 4 → Fin 2) :
    fourIdentityKet.ofLp σ = leviCivita (σ 0) (σ 2) * leviCivita (σ 1) (σ 3) := by
  rw [fourIdentityKet_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeKet_fourBridge0_apply, bridgeKet_fourBridge1_apply]
  linear_combination (2 : ℂ)⁻¹ * leviCivita_swap_add (σ 0) (σ 1) (σ 2) (σ 3)

/-- Specialization of Lemma B.6 (`sum_balanced_bridgeOp_eq_one 1`):
`(1 / 2) • bridgeOp fourBridge0 + bridgeOp fourBridge1 = 1`. -/
theorem four_identity_bridgeOp_eq_one :
    (1 / 2 : ℂ) • bridgeOp fourBridge0 + bridgeOp fourBridge1 = 1 := by
  have h := sum_balanced_bridgeOp_eq_one 1
  rw [sum_bridgeIndex_four, fourBridge0_def, fourBridge1_def] at h
  simp only [↓reduceIte, thetaVal_fourSpin0, thetaVal_fourSpin1] at h
  rw [← fourBridge0_def, ← fourBridge1_def] at h
  norm_num at h
  simpa only [one_smul] using h

/-- Squared Hilbert–Schmidt norm of any four-qubit bridge linear combination:
`‖c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1‖ ^ 2 = 4 * ‖c₀‖ ^ 2 + 3 * ‖c₁‖ ^ 2`. -/
theorem norm_sq_fourBridge_combo (c₀ c₁ : ℂ) :
    ‖c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1‖ ^ 2 =
      4 * ‖c₀‖ ^ 2 + 3 * ‖c₁‖ ^ 2 := by
  have h1 : ⟪c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1,
        c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1⟫_ℂ =
      ((‖c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1,
        c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1⟫_ℂ =
      ((4 * ‖c₀‖ ^ 2 + 3 * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_bridgeKet, fourBridge0_ne_fourBridge1, fourBridge0_ne_fourBridge1.symm, ↓reduceIte,
      thetaConcat_fourBridge0, thetaConcat_fourBridge1, mul_zero, add_zero, zero_add]
    have hc0 : (starRingEnd ℂ) c₀ * c₀ = (‖c₀‖ : ℂ) ^ 2 := RCLike.conj_mul c₀
    have hc1 : (starRingEnd ℂ) c₁ * c₁ = (‖c₁‖ : ℂ) ^ 2 := RCLike.conj_mul c₁
    push_cast
    linear_combination 4 * hc0 + 3 * hc1
  exact_mod_cast h1.symm.trans h2

end FourValentBridgeBasis

/-! ### 2. Master Equation solution for four qubits -/

section FourMasterEquation

private lemma norm_sq_complex_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [RCLike.star_def, mul_comm, RCLike.conj_mul]
  norm_cast

/-- Coefficient-level characterization of the 4-qubit Master Equation: `c` solves the balanced
Master Equation on `BridgeIndex 1 1` with scale `l` iff `‖c fourBridge1‖ ^ 2 = l` and
`‖c fourBridge0‖ ^ 2 = l / 4`. -/
theorem four_master_coeff_iff (c : BridgeIndex 1 1 → ℂ) (l : ℝ) :
    (∀ (d : ℕ) (j j' : SpinPath 1 d),
        ∑ k : SpinPath 1 d,
          c ⟨d, j, k⟩ * star (c ⟨d, j', k⟩) * (thetaVal k : ℂ) =
            if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0) ↔
      ‖c fourBridge1‖ ^ 2 = l ∧ ‖c fourBridge0‖ ^ 2 = l / 4 := by
  constructor
  · intro hm
    have h1 := hm 2 fourSpin1 fourSpin1
    rw [Fintype.sum_unique, Unique.default_eq (maxSpinPath 1), ← fourSpin1_eq_maxSpinPath] at h1
    simp only [↓reduceIte, thetaVal_fourSpin1, ← fourBridge1_def] at h1
    have hc1 : ‖c fourBridge1‖ ^ 2 = l := Complex.ofReal_injective <| by
      rw [norm_sq_complex_eq_mul_star]
      apply mul_right_cancel₀ (show (3 : ℂ) ≠ 0 by norm_num)
      calc (c fourBridge1 * star (c fourBridge1)) * 3 = (l : ℂ) * ((2 + 1) ^ 2 / 3) := by
            simpa [mul_assoc] using h1
        _ = (l : ℂ) * 3 := by ring
    have h0 := hm 0 fourSpin0 fourSpin0
    rw [Fintype.sum_unique, show default = fourSpin0 from rfl] at h0
    simp only [↓reduceIte, thetaVal_fourSpin0, ← fourBridge0_def] at h0
    have hc0 : ‖c fourBridge0‖ ^ 2 = l / 4 := Complex.ofReal_injective <| by
      rw [norm_sq_complex_eq_mul_star]
      apply mul_right_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
      push_cast
      calc (c fourBridge0 * star (c fourBridge0)) * 2 = (l : ℂ) * ((0 + 1) ^ 2 / 2) := by
            simpa [mul_assoc] using h0
        _ = (l : ℂ) / 4 * 2 := by ring
    exact ⟨hc1, hc0⟩
  · rintro ⟨hc1, hc0⟩ d j j'
    rcases spinPath_one_eq_zero_or_two j with rfl | rfl
    · rw [eq_fourSpin0 j, eq_fourSpin0 j', Fintype.sum_unique, show default = fourSpin0 from rfl]
      simp only [↓reduceIte, thetaVal_fourSpin0, ← fourBridge0_def]
      rw [← norm_sq_complex_eq_mul_star, hc0]; push_cast; ring
    · rw [eq_fourSpin1 j, eq_fourSpin1 j', Fintype.sum_unique,
        Unique.default_eq (maxSpinPath 1), ← fourSpin1_eq_maxSpinPath]
      simp only [↓reduceIte, thetaVal_fourSpin1, ← fourBridge1_def]
      rw [← norm_sq_complex_eq_mul_star, hc1]; push_cast; ring

/-- Characterization of
`(bipartitionOp (stdLeftSet 1 1) I)† ∘ (bipartitionOp (stdLeftSet 1 1) I) = l • id`
in terms of the two bridge-coefficient moduli `‖c₁‖ ^ 2 = l` and `‖c₀‖ ^ 2 = l / 4`. -/
theorem four_master_iff {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) (l : ℝ) :
    (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I = (l : ℂ) • LinearMap.id ↔
      ‖stdBridgeCoeff I fourBridge1‖ ^ 2 = l ∧ ‖stdBridgeCoeff I fourBridge0‖ ^ 2 = l / 4 :=
  (stdBipartitionOp_adjoint_comp_eq_smul_iff_master hI l).trans
    (four_master_coeff_iff (stdBridgeCoeff I) l)

/-- Master Equation norm-squared identities for a four-qubit `SU(2)`-invariant partial isometry:
`‖stdBridgeCoeff I fourBridge1‖ ^ 2 = l` and `‖stdBridgeCoeff I fourBridge0‖ ^ 2 = l / 4`. -/
theorem four_master_norm_sq {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I = (l : ℂ) • LinearMap.id) :
    ‖stdBridgeCoeff I fourBridge1‖ ^ 2 = l ∧ ‖stdBridgeCoeff I fourBridge0‖ ^ 2 = l / 4 :=
  (four_master_iff hI l).mp hl

/-- Polar-phase parametrization of any scalar pair `(c₁, c₀)` satisfying `‖c₁‖ ^ 2 = l` and
`‖c₀‖ ^ 2 = l / 4`. -/
theorem exists_phases_of_four_master_coeffs {c₁ c₀ : ℂ} {l : ℝ}
    (h₁ : ‖c₁‖ ^ 2 = l) (h₀ : ‖c₀‖ ^ 2 = l / 4) :
    ∃ φ₁ φ₀ : ℝ,
      c₁ = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I) ∧
      c₀ = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I) := by
  have hs1 : Real.sqrt l = ‖c₁‖ := by rw [← h₁, Real.sqrt_sq (norm_nonneg c₁)]
  have hs0 : Real.sqrt l / 2 = ‖c₀‖ := by
    have h4 : Real.sqrt (l / 4) = ‖c₀‖ := by rw [← h₀, Real.sqrt_sq (norm_nonneg c₀)]
    have hdiv : Real.sqrt (l / 4) = Real.sqrt l / 2 := by
      rw [Real.sqrt_div (by nlinarith [sq_nonneg ‖c₁‖]), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact hdiv.symm.trans h4
  refine ⟨Complex.arg c₁, Complex.arg c₀, ?_, ?_⟩
  · rw [hs1]; exact (Complex.norm_mul_exp_arg_mul_I c₁).symm
  · rw [hs0]; exact (Complex.norm_mul_exp_arg_mul_I c₀).symm

/-- Polar-phase parametrization of the four-qubit Master Equation solution: there exist real
phases `φ₁ φ₀ : ℝ` such that `c₁ = √l * exp (φ₁ * I)` and `c₀ = (√l / 2) * exp (φ₀ * I)`. -/
theorem exists_phases_of_four_master {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) I = (l : ℂ) • LinearMap.id) :
    ∃ φ₁ φ₀ : ℝ,
      stdBridgeCoeff I fourBridge1 = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I) ∧
      stdBridgeCoeff I fourBridge0 = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I) :=
  let ⟨h1, h0⟩ := four_master_norm_sq hI hl
  exists_phases_of_four_master_coeffs h1 h0

end FourMasterEquation

/-! ### 3. Repartition matrices for `Equiv.swap 1 3`, `Equiv.swap 2 3`, and `Equiv.swap 1 2` -/

section FourRepartitionMatrices

private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma swap13_vec (σ : Fin 4 → Fin 2) :
    σ ∘ ⇑(Equiv.swap (1 : Fin 4) 3) = ![σ 0, σ 3, σ 2, σ 1] := by
  have h0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
  have h2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma swap23_vec (σ : Fin 4 → Fin 2) :
    σ ∘ ⇑(Equiv.swap (2 : Fin 4) 3) = ![σ 0, σ 1, σ 3, σ 2] := by
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- Binor identity for the first cross-bridge repartition on `fourBridge0`:
`permuteTensor (Equiv.swap 1 3) (bridgeKet fourBridge0) =
  bridgeKet fourBridge0 - fourIdentityKet`. -/
theorem permuteTensor_swap13_fourBridge0_sub_id :
    permuteTensor (d := 1) (Equiv.swap 1 3) (bridgeKet fourBridge0) =
      bridgeKet fourBridge0 - fourIdentityKet := by
  ext σ
  rw [permuteTensor_apply, swap13_vec, PiLp.sub_apply, bridgeKet_fourBridge0_apply,
    bridgeKet_fourBridge0_apply, fourIdentityKet_apply, vec4_0, vec4_1, vec4_2, vec4_3]
  have hanti : leviCivita (σ 2) (σ 1) = -leviCivita (σ 1) (σ 2) := by
    simpa using congr_fun₂ leviCivita_transpose (σ 1) (σ 2)
  rw [hanti]
  linear_combination -leviCivita_swap_add (σ 0) (σ 1) (σ 2) (σ 3)

/-- Binor identity for the first cross-bridge repartition on `fourBridge1`:
`permuteTensor (Equiv.swap 1 3) (bridgeKet fourBridge1) =
  bridgeKet fourBridge1 - (3 / 2) • fourIdentityKet`. -/
theorem permuteTensor_swap13_fourBridge1_sub_id :
    permuteTensor (d := 1) (Equiv.swap 1 3) (bridgeKet fourBridge1) =
      bridgeKet fourBridge1 - (3 / 2 : ℂ) • fourIdentityKet := by
  ext σ
  rw [permuteTensor_apply, swap13_vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeKet_fourBridge1_apply, bridgeKet_fourBridge1_apply, fourIdentityKet_apply,
    vec4_0, vec4_1, vec4_2, vec4_3]
  have hanti1 : leviCivita (σ 3) (σ 1) = -leviCivita (σ 1) (σ 3) := by
    simpa using congr_fun₂ leviCivita_transpose (σ 1) (σ 3)
  have hanti2 : leviCivita (σ 3) (σ 2) = -leviCivita (σ 2) (σ 3) := by
    simpa using congr_fun₂ leviCivita_transpose (σ 2) (σ 3)
  rw [hanti1, hanti2]
  linear_combination -(1 / 2 : ℂ) * leviCivita_swap_add (σ 0) (σ 1) (σ 2) (σ 3)

/-- Bridge expansion of `permuteTensor (Equiv.swap 1 3) (bridgeKet fourBridge0)`. -/
theorem permuteTensor_swap13_fourBridge0 :
    permuteTensor (d := 1) (Equiv.swap 1 3) (bridgeKet fourBridge0) =
      (1 / 2 : ℂ) • bridgeKet fourBridge0 + (-1 : ℂ) • bridgeKet fourBridge1 := by
  rw [permuteTensor_swap13_fourBridge0_sub_id, fourIdentityKet_def]
  ext σ
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Bridge expansion of `permuteTensor (Equiv.swap 1 3) (bridgeKet fourBridge1)`. -/
theorem permuteTensor_swap13_fourBridge1 :
    permuteTensor (d := 1) (Equiv.swap 1 3) (bridgeKet fourBridge1) =
      -(3 / 4 : ℂ) • bridgeKet fourBridge0 + -(1 / 2 : ℂ) • bridgeKet fourBridge1 := by
  rw [permuteTensor_swap13_fourBridge1_sub_id, fourIdentityKet_def]
  ext σ
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Explicit matrix entries of `repartMatrix 1 1 (Equiv.swap 1 3)` (`P^*`). -/
theorem repartMatrix_swap13_four :
    repartMatrix 1 1 (Equiv.swap 1 3) fourBridge0 fourBridge0 = 1 / 2 ∧
      repartMatrix 1 1 (Equiv.swap 1 3) fourBridge0 fourBridge1 = -(3 / 4 : ℂ) ∧
      repartMatrix 1 1 (Equiv.swap 1 3) fourBridge1 fourBridge0 = -1 ∧
      repartMatrix 1 1 (Equiv.swap 1 3) fourBridge1 fourBridge1 = -(1 / 2 : ℂ) := by
  have heval (c₀ c₁ : ℂ) (p : BridgeIndex 1 1) :
      stdBridgeCoeff (c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1) p =
        if p = fourBridge0 then c₀ else c₁ := by
    rw [stdBridgeCoeff_def]
    have hsum : (c₀ • bridgeKet fourBridge0 + c₁ • bridgeKet fourBridge1) =
        ∑ q : BridgeIndex 1 1, (if q = fourBridge0 then c₀ else c₁) • bridgeKet q := by
      rw [sum_bridgeIndex_four]
      simp [fourBridge0_ne_fourBridge1.symm]
    rw [hsum]
    simp_rw [bridgeKet_def]
    rw [bridgeCoeff_sum_smul]
  simp only [repartMatrix_apply, permuteTensor_swap13_fourBridge0,
    permuteTensor_swap13_fourBridge1]
  rw [heval _ _ fourBridge0, heval _ _ fourBridge1, heval _ _ fourBridge0, heval _ _ fourBridge1]
  simp [fourBridge0_ne_fourBridge1.symm]

/-- Bridge-coefficient transformation law under `P^*` (`Equiv.swap 1 3`):
`c'₀ = (1/2) * c₀ - (3/4) * c₁` and `c'₁ = -c₀ - (1/2) * c₁`. -/
theorem stdBridgeCoeff_swap13_four {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 1 3) I) fourBridge0 =
        (1 / 2 : ℂ) * stdBridgeCoeff I fourBridge0 - (3 / 4 : ℂ) * stdBridgeCoeff I fourBridge1 ∧
      stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 1 3) I) fourBridge1 =
        -stdBridgeCoeff I fourBridge0 - (1 / 2 : ℂ) * stdBridgeCoeff I fourBridge1 := by
  rw [stdBridgeCoeff_permuteTensor_eq (Equiv.swap 1 3) hI]
  simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four]
  rcases repartMatrix_swap13_four with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  constructor <;> ring

/-- Action of `P_{3,4}` (`Equiv.swap 2 3`) on `bridgeKet fourBridge0`. -/
theorem permuteTensor_swap23_fourBridge0 :
    permuteTensor (d := 1) (Equiv.swap 2 3) (bridgeKet fourBridge0) = -bridgeKet fourBridge0 := by
  ext σ
  rw [permuteTensor_apply, swap23_vec, PiLp.neg_apply, bridgeKet_fourBridge0_apply,
    bridgeKet_fourBridge0_apply, vec4_0, vec4_1, vec4_2, vec4_3]
  have hanti : leviCivita (σ 3) (σ 2) = -leviCivita (σ 2) (σ 3) := by
    simpa using congr_fun₂ leviCivita_transpose (σ 2) (σ 3)
  rw [hanti, mul_neg]

/-- Action of `P_{3,4}` (`Equiv.swap 2 3`) on `bridgeKet fourBridge1`. -/
theorem permuteTensor_swap23_fourBridge1 :
    permuteTensor (d := 1) (Equiv.swap 2 3) (bridgeKet fourBridge1) = bridgeKet fourBridge1 := by
  ext σ
  rw [permuteTensor_apply, swap23_vec, bridgeKet_fourBridge1_apply, bridgeKet_fourBridge1_apply,
    vec4_0, vec4_1, vec4_2, vec4_3]
  ring

/-- Explicit matrix entries of `repartMatrix 1 1 (Equiv.swap 2 3)` (`P_{3,4} = diag(-1, 1)`). -/
theorem repartMatrix_swap23_four :
    repartMatrix 1 1 (Equiv.swap 2 3) fourBridge0 fourBridge0 = -1 ∧
      repartMatrix 1 1 (Equiv.swap 2 3) fourBridge0 fourBridge1 = 0 ∧
      repartMatrix 1 1 (Equiv.swap 2 3) fourBridge1 fourBridge0 = 0 ∧
      repartMatrix 1 1 (Equiv.swap 2 3) fourBridge1 fourBridge1 = 1 := by
  simp only [repartMatrix_apply, permuteTensor_swap23_fourBridge0,
    permuteTensor_swap23_fourBridge1,
    ← neg_one_smul ℂ (bridgeKet fourBridge0), stdBridgeCoeff_smul, stdBridgeCoeff_bridgeKet,
    fourBridge0_ne_fourBridge1, fourBridge0_ne_fourBridge1.symm, ↓reduceIte, mul_one, mul_zero,
    and_self]

/-- Bridge-coefficient transformation law under `P_{3,4}` (`Equiv.swap 2 3`):
`c'₀ = -c₀` and `c'₁ = c₁`. -/
theorem stdBridgeCoeff_swap23_four {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 2 3) I) fourBridge0 =
        -stdBridgeCoeff I fourBridge0 ∧
      stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 2 3) I) fourBridge1 =
        stdBridgeCoeff I fourBridge1 := by
  rw [stdBridgeCoeff_permuteTensor_eq (Equiv.swap 2 3) hI]
  simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four]
  rcases repartMatrix_swap23_four with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  constructor <;> ring

/-- Conjugation factorization `Equiv.swap 1 2 = Equiv.swap 2 3 * Equiv.swap 1 3 * Equiv.swap 2 3`.
-/
theorem swap12_eq_swap23_mul_swap13_mul_swap23 :
    Equiv.swap (1 : Fin 4) 2 = Equiv.swap 2 3 * Equiv.swap 1 3 * Equiv.swap 2 3 := by
  ext i; fin_cases i <;> decide

/-- Matrix composition identity for `repartMatrix 1 1 (Equiv.swap 1 2)` via `repartMatrix_trans`.
-/
theorem repartMatrix_swap12_eq :
    repartMatrix 1 1 (Equiv.swap 1 2) =
      repartMatrix 1 1 (Equiv.swap 2 3) *
        repartMatrix 1 1 (Equiv.swap 1 3) *
        repartMatrix 1 1 (Equiv.swap 2 3) := by
  have hperm : Equiv.swap (1 : Fin 4) 2 =
      ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 3) :=
    swap12_eq_swap23_mul_swap13_mul_swap23
  rw [hperm, repartMatrix_trans, repartMatrix_trans, Matrix.mul_assoc]

/-- Explicit matrix entries of `repartMatrix 1 1 (Equiv.swap 1 2)` (`P_{3,4} P^* P_{3,4}`). -/
theorem repartMatrix_swap12_four :
    repartMatrix 1 1 (Equiv.swap 1 2) fourBridge0 fourBridge0 = 1 / 2 ∧
      repartMatrix 1 1 (Equiv.swap 1 2) fourBridge0 fourBridge1 = 3 / 4 ∧
      repartMatrix 1 1 (Equiv.swap 1 2) fourBridge1 fourBridge0 = 1 ∧
      repartMatrix 1 1 (Equiv.swap 1 2) fourBridge1 fourBridge1 = -(1 / 2 : ℂ) := by
  rw [repartMatrix_swap12_eq]
  rcases repartMatrix_swap13_four with ⟨a00, a01, a10, a11⟩
  rcases repartMatrix_swap23_four with ⟨b00, b01, b10, b11⟩
  simp only [Matrix.mul_apply, sum_bridgeIndex_four, a00, a01, a10, a11, b00, b01, b10, b11]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Bridge-coefficient transformation law under `P_{3,4} P^* P_{3,4}` (`Equiv.swap 1 2`):
`c''₀ = (1/2) * c₀ + (3/4) * c₁` and `c''₁ = c₀ - (1/2) * c₁`. -/
theorem stdBridgeCoeff_swap12_four {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 1 2) I) fourBridge0 =
        (1 / 2 : ℂ) * stdBridgeCoeff I fourBridge0 + (3 / 4 : ℂ) * stdBridgeCoeff I fourBridge1 ∧
      stdBridgeCoeff (permuteTensor (d := 1) (Equiv.swap 1 2) I) fourBridge1 =
        stdBridgeCoeff I fourBridge0 - (1 / 2 : ℂ) * stdBridgeCoeff I fourBridge1 := by
  rw [stdBridgeCoeff_permuteTensor_eq (Equiv.swap 1 2) hI]
  simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four]
  rcases repartMatrix_swap12_four with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  constructor <;> ring

end FourRepartitionMatrices

/-! ### 4. Phase contradiction, Proof II of Theorem 3.5, and Algorithm 4.6 equivalence -/

section FourPhaseContradictionAndProofII

private lemma norm_sq_linear_combo (a b : ℝ) (c₀ c₁ : ℂ) :
    ‖(a : ℂ) * c₀ + (b : ℂ) * c₁‖ ^ 2 =
      a ^ 2 * ‖c₀‖ ^ 2 + b ^ 2 * ‖c₁‖ ^ 2 + 2 * a * b * (star c₀ * c₁).re := by
  have h0 : ((‖(a : ℂ) * c₀ + (b : ℂ) * c₁‖ ^ 2 : ℝ) : ℂ) =
      ((a ^ 2 : ℝ) : ℂ) * ((‖c₀‖ ^ 2 : ℝ) : ℂ) + ((b ^ 2 : ℝ) : ℂ) * ((‖c₁‖ ^ 2 : ℝ) : ℂ) +
        ((a * b : ℝ) : ℂ) * (star c₀ * c₁ + star (star c₀ * c₁)) := by
    rw [norm_sq_complex_eq_mul_star, norm_sq_complex_eq_mul_star c₀,
      norm_sq_complex_eq_mul_star c₁]
    simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, RCLike.star_def,
    Complex.conj_re] at hre
  rw [hre, RCLike.star_def]
  ring

private lemma star_c0_mul_c1_re {c₁ c₀ : ℂ} {l φ₁ φ₀ : ℝ} (hl : 0 ≤ l)
    (hc₁ : c₁ = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : c₀ = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I)) :
    (star c₀ * c₁).re = (l / 2) * Real.cos (φ₁ - φ₀) := by
  have hexp : star (Complex.exp ((φ₀ : ℂ) * Complex.I)) * Complex.exp ((φ₁ : ℂ) * Complex.I) =
      Complex.exp (((φ₁ - φ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp [Complex.conj_I]; ring
  have hs : (((Real.sqrt l / 2 : ℝ) : ℂ)) * (Real.sqrt l : ℂ) = ((l / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc (Real.sqrt l / 2) * Real.sqrt l = (Real.sqrt l * Real.sqrt l) / 2 := by ring
      _ = l / 2 := by rw [Real.mul_self_sqrt hl]
  have hmul : star c₀ * c₁ =
      ((l / 2 : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [hc₀, hc₁, star_mul', RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
    calc ((Real.sqrt l / 2 : ℝ) : ℂ) * star (Complex.exp ((φ₀ : ℂ) * Complex.I)) *
          ((Real.sqrt l : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
        = (((Real.sqrt l / 2 : ℝ) : ℂ) * (Real.sqrt l : ℂ)) *
            (star (Complex.exp ((φ₀ : ℂ) * Complex.I)) *
              Complex.exp ((φ₁ : ℂ) * Complex.I)) := by ring
      _ = ((l / 2 : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₀ : ℝ) : ℂ) * Complex.I) := by
          rw [hs, hexp]
  rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma norm_sq_phases {c₁ c₀ : ℂ} {l φ₁ φ₀ : ℝ} (hl : 0 ≤ l)
    (hc₁ : c₁ = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : c₀ = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I)) :
    ‖c₁‖ ^ 2 = l ∧ ‖c₀‖ ^ 2 = l / 4 := by
  constructor
  · rw [hc₁, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg l), Real.sq_sqrt hl]
  · rw [hc₀, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg l) (by norm_num)),
      div_pow, Real.sq_sqrt hl]
    norm_num

/-- Phase-trigonometric norm-squared formulas for the coefficients transformed by
`Equiv.swap 1 3` (`P^*`). -/
theorem norm_sq_swap13_coeffs {c₁ c₀ : ℂ} {l φ₁ φ₀ : ℝ} (hl : 0 ≤ l)
    (hc₁ : c₁ = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : c₀ = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I)) :
    ‖-c₀ - (1 / 2 : ℂ) * c₁‖ ^ 2 = (l / 2) * (1 + Real.cos (φ₁ - φ₀)) ∧
      ‖(1 / 2 : ℂ) * c₀ - (3 / 4 : ℂ) * c₁‖ ^ 2 = (l / 8) * (5 - 3 * Real.cos (φ₁ - φ₀)) := by
  obtain ⟨hn1, hn0⟩ := norm_sq_phases hl hc₁ hc₀
  have hre := star_c0_mul_c1_re hl hc₁ hc₀
  constructor
  · have hsub : -c₀ - (1 / 2 : ℂ) * c₁ = ((-1 : ℝ) : ℂ) * c₀ + ((-1 / 2 : ℝ) : ℂ) * c₁ := by
      push_cast; ring
    rw [hsub, norm_sq_linear_combo, hn0, hn1, hre]; ring
  · have hsub : (1 / 2 : ℂ) * c₀ - (3 / 4 : ℂ) * c₁ =
        ((1 / 2 : ℝ) : ℂ) * c₀ + ((-3 / 4 : ℝ) : ℂ) * c₁ := by push_cast; ring
    rw [hsub, norm_sq_linear_combo, hn0, hn1, hre]; ring

/-- Phase-trigonometric norm-squared formulas for the coefficients transformed by
`Equiv.swap 1 2` (`P_{3,4} P^* P_{3,4}`). -/
theorem norm_sq_swap12_coeffs {c₁ c₀ : ℂ} {l φ₁ φ₀ : ℝ} (hl : 0 ≤ l)
    (hc₁ : c₁ = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : c₀ = ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I)) :
    ‖c₀ - (1 / 2 : ℂ) * c₁‖ ^ 2 = (l / 2) * (1 - Real.cos (φ₁ - φ₀)) ∧
      ‖(1 / 2 : ℂ) * c₀ + (3 / 4 : ℂ) * c₁‖ ^ 2 = (l / 8) * (5 + 3 * Real.cos (φ₁ - φ₀)) := by
  obtain ⟨hn1, hn0⟩ := norm_sq_phases hl hc₁ hc₀
  have hre := star_c0_mul_c1_re hl hc₁ hc₀
  constructor
  · have hsub : c₀ - (1 / 2 : ℂ) * c₁ = ((1 : ℝ) : ℂ) * c₀ + ((-1 / 2 : ℝ) : ℂ) * c₁ := by
      push_cast; ring
    rw [hsub, norm_sq_linear_combo, hn0, hn1, hre]; ring
  · have hadd : (1 / 2 : ℂ) * c₀ + (3 / 4 : ℂ) * c₁ =
        ((1 / 2 : ℝ) : ℂ) * c₀ + ((3 / 4 : ℝ) : ℂ) * c₁ := by push_cast; ring
    rw [hadd, norm_sq_linear_combo, hn0, hn1, hre]; ring

private lemma cos_eq_one_and_scale_of_swap13_eq {l l' Δφ : ℝ} (hl : 0 < l)
    (h1 : l' = (l / 2) * (1 + Real.cos Δφ))
    (h0 : l' / 4 = (l / 8) * (5 - 3 * Real.cos Δφ)) :
    Real.cos Δφ = 1 ∧ l' = l := by
  have hc : Real.cos Δφ = 1 := mul_left_cancel₀ hl.ne' (by linarith)
  rw [hc] at h1
  exact ⟨hc, by linarith⟩

private lemma cos_eq_neg_one_and_scale_of_swap12_eq {l l'' Δφ : ℝ} (hl : 0 < l)
    (h1 : l'' = (l / 2) * (1 - Real.cos Δφ))
    (h0 : l'' / 4 = (l / 8) * (5 + 3 * Real.cos Δφ)) :
    Real.cos Δφ = -1 ∧ l'' = l := by
  have hc : Real.cos Δφ = -1 := mul_left_cancel₀ hl.ne' (by linarith)
  rw [hc] at h1
  exact ⟨hc, by linarith⟩

/-- First relative-phase constraint from `P^*` (`Equiv.swap 1 3`): the Master Equation on
`permuteTensor (Equiv.swap 1 3) I` yields `l' = (l / 2) * (1 + cos (φ₁ - φ₀))`,
`l' / 4 = (l / 8) * (5 - 3 * cos (φ₁ - φ₀))`, hence `Real.cos (φ₁ - φ₀) = 1` and `l' = l`. -/
theorem cos_phase_eq_one_of_swap13 {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I)
    {l l' φ₁ φ₀ : ℝ} (hl_pos : 0 < l)
    (hc₁ : stdBridgeCoeff I fourBridge1 = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : stdBridgeCoeff I fourBridge0 =
      ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I))
    (hl' : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
          (permuteTensor (d := 1) (Equiv.swap 1 3) I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
          (permuteTensor (d := 1) (Equiv.swap 1 3) I) = (l' : ℂ) • LinearMap.id) :
    l' = (l / 2) * (1 + Real.cos (φ₁ - φ₀)) ∧
      l' / 4 = (l / 8) * (5 - 3 * Real.cos (φ₁ - φ₀)) ∧
      Real.cos (φ₁ - φ₀) = 1 ∧ l' = l := by
  have hinv' := isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 1 3) hI
  obtain ⟨hn1', hn0'⟩ := four_master_norm_sq hinv' hl'
  obtain ⟨hs0, hs1⟩ := stdBridgeCoeff_swap13_four hI
  obtain ⟨he1, he0⟩ := norm_sq_swap13_coeffs hl_pos.le hc₁ hc₀
  have hl1' : l' = (l / 2) * (1 + Real.cos (φ₁ - φ₀)) := by rw [← hn1', hs1, he1]
  have hl0' : l' / 4 = (l / 8) * (5 - 3 * Real.cos (φ₁ - φ₀)) := by rw [← hn0', hs0, he0]
  obtain ⟨hcos, hle⟩ := cos_eq_one_and_scale_of_swap13_eq hl_pos hl1' hl0'
  exact ⟨hl1', hl0', hcos, hle⟩

/-- Second relative-phase constraint from `P_{3,4} P^* P_{3,4}` (`Equiv.swap 1 2`): the Master
Equation on `permuteTensor (Equiv.swap 1 2) I` yields `l'' = (l / 2) * (1 - cos (φ₁ - φ₀))`,
`l'' / 4 = (l / 8) * (5 + 3 * cos (φ₁ - φ₀))`, hence `Real.cos (φ₁ - φ₀) = -1` and `l'' = l`. -/
theorem cos_phase_eq_neg_one_of_swap12 {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I)
    {l l'' φ₁ φ₀ : ℝ} (hl_pos : 0 < l)
    (hc₁ : stdBridgeCoeff I fourBridge1 = (Real.sqrt l : ℂ) * Complex.exp (φ₁ * Complex.I))
    (hc₀ : stdBridgeCoeff I fourBridge0 =
      ((Real.sqrt l / 2 : ℝ) : ℂ) * Complex.exp (φ₀ * Complex.I))
    (hl'' : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
          (permuteTensor (d := 1) (Equiv.swap 1 2) I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
          (permuteTensor (d := 1) (Equiv.swap 1 2) I) = (l'' : ℂ) • LinearMap.id) :
    l'' = (l / 2) * (1 - Real.cos (φ₁ - φ₀)) ∧
      l'' / 4 = (l / 8) * (5 + 3 * Real.cos (φ₁ - φ₀)) ∧
      Real.cos (φ₁ - φ₀) = -1 ∧ l'' = l := by
  have hinv'' := isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 1 2) hI
  obtain ⟨hn1'', hn0''⟩ := four_master_norm_sq hinv'' hl''
  obtain ⟨hs0, hs1⟩ := stdBridgeCoeff_swap12_four hI
  obtain ⟨he1, he0⟩ := norm_sq_swap12_coeffs hl_pos.le hc₁ hc₀
  have hl1'' : l'' = (l / 2) * (1 - Real.cos (φ₁ - φ₀)) := by rw [← hn1'', hs1, he1]
  have hl0'' : l'' / 4 = (l / 8) * (5 + 3 * Real.cos (φ₁ - φ₀)) := by rw [← hn0'', hs0, he0]
  obtain ⟨hcos, hle⟩ := cos_eq_neg_one_and_scale_of_swap12_eq hl_pos hl1'' hl0''
  exact ⟨hl1'', hl0'', hcos, hle⟩

private lemma algIPTPerm_one_one : algIPTPerm 1 1 = Equiv.swap 1 3 := by
  change algIPTPerm 1 (0 : Fin 2).succ = Equiv.swap 1 3
  rw [algIPTPerm_succ]
  rfl

private lemma algIPTPerm_one_two : algIPTPerm 1 2 = Equiv.swap 1 2 := by
  change algIPTPerm 1 (1 : Fin 2).succ = Equiv.swap 1 2
  rw [algIPTPerm_succ]
  rfl

/-- Termination of Algorithm 4.6 for four qubits (`m = 1`): any coefficient vector
`c : BridgeIndex 1 1 → ℂ` satisfying `SatisfiesAlgIPT 1 c` vanishes identically. -/
theorem eq_zero_of_satisfiesAlgIPT_one (c : BridgeIndex 1 1 → ℂ)
    (hc : SatisfiesAlgIPT 1 c) : c = 0 := by
  obtain ⟨l, hl⟩ := (satisfiesAlgIPT_iff 1 c).mp hc
  have hm0 := hl 0
  rw [algIPTPerm_zero, repartMatrix_one, Matrix.one_mulVec] at hm0
  obtain ⟨hn1, hn0⟩ := (four_master_coeff_iff c l).mp hm0
  by_cases hl0 : l = 0
  · subst hl0
    rw [sq_eq_zero_iff, norm_eq_zero] at hn1
    have hn0' : c fourBridge0 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
    funext p
    rcases fourBridge_eq_zero_or_one p with rfl | rfl <;> assumption
  · exfalso
    have hl_pos : 0 < l := lt_of_le_of_ne (hn1 ▸ sq_nonneg _) (Ne.symm hl0)
    obtain ⟨φ₁, φ₀, hc₁, hc₀⟩ := exists_phases_of_four_master_coeffs hn1 hn0
    have hm1 := hl 1
    rw [algIPTPerm_one_one] at hm1
    obtain ⟨hn1', hn0'⟩ := (four_master_coeff_iff _ l).mp hm1
    rcases repartMatrix_swap13_four with ⟨a00, a01, a10, a11⟩
    have hmul13 : (repartMatrix 1 1 (Equiv.swap 1 3) *ᵥ c) fourBridge1 =
        -c fourBridge0 - (1 / 2 : ℂ) * c fourBridge1 := by
      simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four, a10, a11]; ring
    have hmul13' : (repartMatrix 1 1 (Equiv.swap 1 3) *ᵥ c) fourBridge0 =
        (1 / 2 : ℂ) * c fourBridge0 - (3 / 4 : ℂ) * c fourBridge1 := by
      simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four, a00, a01]; ring
    obtain ⟨he1', he0'⟩ := norm_sq_swap13_coeffs hl_pos.le hc₁ hc₀
    have hcos1 : Real.cos (φ₁ - φ₀) = 1 :=
      (cos_eq_one_and_scale_of_swap13_eq hl_pos
        (calc l = ‖(repartMatrix 1 1 (Equiv.swap 1 3) *ᵥ c) fourBridge1‖ ^ 2 := hn1'.symm
          _ = (l / 2) * (1 + Real.cos (φ₁ - φ₀)) := by rw [hmul13, he1'])
        (calc l / 4 = ‖(repartMatrix 1 1 (Equiv.swap 1 3) *ᵥ c) fourBridge0‖ ^ 2 := hn0'.symm
          _ = (l / 8) * (5 - 3 * Real.cos (φ₁ - φ₀)) := by rw [hmul13', he0'])).1
    have hm2 := hl 2
    rw [algIPTPerm_one_two] at hm2
    obtain ⟨hn1'', hn0''⟩ := (four_master_coeff_iff _ l).mp hm2
    rcases repartMatrix_swap12_four with ⟨b00, b01, b10, b11⟩
    have hmul12 : (repartMatrix 1 1 (Equiv.swap 1 2) *ᵥ c) fourBridge1 =
        c fourBridge0 - (1 / 2 : ℂ) * c fourBridge1 := by
      simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four, b10, b11]; ring
    have hmul12' : (repartMatrix 1 1 (Equiv.swap 1 2) *ᵥ c) fourBridge0 =
        (1 / 2 : ℂ) * c fourBridge0 + (3 / 4 : ℂ) * c fourBridge1 := by
      simp only [Matrix.mulVec, dotProduct, sum_bridgeIndex_four, b00, b01]
    obtain ⟨he1'', he0''⟩ := norm_sq_swap12_coeffs hl_pos.le hc₁ hc₀
    have hcos2 : Real.cos (φ₁ - φ₀) = -1 :=
      (cos_eq_neg_one_and_scale_of_swap12_eq hl_pos
        (calc l = ‖(repartMatrix 1 1 (Equiv.swap 1 2) *ᵥ c) fourBridge1‖ ^ 2 := hn1''.symm
          _ = (l / 2) * (1 - Real.cos (φ₁ - φ₀)) := by rw [hmul12, he1''])
        (calc l / 4 = ‖(repartMatrix 1 1 (Equiv.swap 1 2) *ᵥ c) fourBridge0‖ ^ 2 := hn0''.symm
          _ = (l / 8) * (5 + 3 * Real.cos (φ₁ - φ₀)) := by rw [hmul12', he0''])).1
    linarith

/-- **Theorem 3.5, Proof II** (`Chapters/no_4v.tex`, ): every 4-valent
`SU(2)`-invariant perfect qubit tensor on `stdSpinHalf` vanishes identically, proved directly
via the bridge-state decomposition and the contradicting relative-phase constraints
`cos (φ₁ - φ₀) = 1` and `cos (φ₁ - φ₀) = -1`. -/
theorem eq_zero_of_isInvariantPerfectTensor_four_proofII
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    I = 0 := by
  by_contra hI_ne
  obtain ⟨hI_inv, hI_perf⟩ := (isInvariantPerfectTensor_iff _ I).mp hI
  have hbal : 2 * (stdLeftSet 1 1).card ≤ 4 := by rw [card_stdLeftSet]
  obtain ⟨l, hl⟩ := (isPerfectTensor_iff I).mp hI_perf (stdLeftSet 1 1) hbal
  have hl_pos : 0 < l := IsPerfectTensor.scale_pos hI_ne (stdLeftSet 1 1) hl
  obtain ⟨φ₁, φ₀, hc₁, hc₀⟩ := exists_phases_of_four_master hI_inv hl
  obtain ⟨l', hl'⟩ := (isPerfectTensor_iff _).mp
    ((isPerfectTensor_permuteTensor_iff (d := 1) (Equiv.swap 1 3) I).mpr hI_perf)
    (stdLeftSet 1 1) hbal
  obtain ⟨l'', hl''⟩ := (isPerfectTensor_iff _).mp
    ((isPerfectTensor_permuteTensor_iff (d := 1) (Equiv.swap 1 2) I).mpr hI_perf)
    (stdLeftSet 1 1) hbal
  have hcos1 := (cos_phase_eq_one_of_swap13 hI_inv hl_pos hc₁ hc₀ hl').2.2.1
  have hcos2 := (cos_phase_eq_neg_one_of_swap12 hI_inv hl_pos hc₁ hc₀ hl'').2.2.1
  linarith

/-- Uniform qubit model-independence for Proof II of Theorem 3.5: for any continuous unitary
representations `π i ≃ symPower 1` on `Fin 4`, every `SU(2)`-invariant perfect tensor vanishes. -/
theorem eq_zero_of_isInvariantPerfectTensor_four_proofII_uniform
    {π : ∀ _ : Fin 4, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower 1)))
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantPerfectTensor (d := fun _ ↦ 1) π I) :
    I = 0 := by
  have hV_ex : ∀ i : Fin 4, ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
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
  exact (siteTransport_eq_zero_iff (d := fun _ ↦ 1) hV I).mp
    (eq_zero_of_isInvariantPerfectTensor_four_proofII hstd)

/-- General irreducible Proof II of **Theorem 3.5**: for arbitrary
continuous unitary irreducible `SU(2)` site representations `π i ≃ symPower (d i)` on 4 legs
encoding at least one qubit (`∃ i₀, d i₀ = 1`), every `SU(2)`-invariant perfect tensor vanishes.
-/
theorem eq_zero_of_isInvariantPerfectTensor_four_proofII_irred {d : Fin 4 → ℕ}
    {π : ∀ i : Fin 4, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπc : ∀ i, Continuous (π i))
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (symPower (d i))))
    (hq : ∃ i₀ : Fin 4, d i₀ = 1)
    {I : EuclideanSpace ℂ (∀ i : Fin 4, Fin (d i + 1))}
    (hI : IsInvariantPerfectTensor π I) :
    I = 0 := by
  by_contra hI_ne
  have hd : d = fun _ : Fin 4 ↦ 1 :=
    funext (all_qubits_of_even_valence_exists_qubit hπc hπu hπe (by decide : Even 4) hI hI_ne hq)
  subst hd
  exact hI_ne (eq_zero_of_isInvariantPerfectTensor_four_proofII_uniform hπu hπe hI)

/-- Equivalence between `IsInvariantPerfectTensor` and `IsInvariantTensor ∧ SatisfiesAlgIPT 1`
for 4-qubit tensors. -/
theorem isInvariantPerfectTensor_four_iff_satisfiesAlgIPT
    (I : EuclideanSpace ℂ (Fin 4 → Fin 2)) :
    IsInvariantPerfectTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I ↔
      IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I ∧
        SatisfiesAlgIPT 1 (stdBridgeCoeff I) := by
  constructor
  · intro hI
    exact ⟨((isInvariantPerfectTensor_iff _ I).mp hI).1, hI.satisfiesAlgIPT⟩
  · rintro ⟨hinv, halg⟩
    have h0 : I = 0 := by
      have hc0 := eq_zero_of_satisfiesAlgIPT_one (stdBridgeCoeff I) halg
      rw [sum_stdBridgeCoeff_smul_bridgeKet (m₁ := 1) (m₂ := 1) hinv, hc0]
      simp
    subst h0
    refine (isInvariantPerfectTensor_iff _ 0).mpr ⟨isInvariantTensor_zero _, ?_⟩
    rw [isPerfectTensor_iff]
    intro A _
    refine ⟨0, ?_⟩
    have hm0 : bipartitionMatrix (d := fun _ ↦ 1) A
        (0 : EuclideanSpace ℂ (Fin 4 → Fin 2)) = 0 := by
      ext b a; simp [bipartitionMatrix_apply]
    rw [bipartitionOp_def, hm0, map_zero, LinearMap.comp_zero]
    simp

/-- For an `SU(2)`-invariant 4-qubit tensor `I`, `IsPerfectTensor I` is equivalent to
`SatisfiesAlgIPT 1 (stdBridgeCoeff I)`. -/
theorem isPerfectTensor_four_iff_satisfiesAlgIPT
    {I : EuclideanSpace ℂ (Fin 4 → Fin 2)}
    (hI : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) I) :
    IsPerfectTensor I ↔ SatisfiesAlgIPT 1 (stdBridgeCoeff I) := by
  have h := isInvariantPerfectTensor_four_iff_satisfiesAlgIPT I
  rw [isInvariantPerfectTensor_iff] at h
  exact ⟨fun hp ↦ (h.mp ⟨hI, hp⟩).2, fun ha ↦ (h.mpr ⟨hI, ha⟩).2⟩

/-- Non-vacuity witness for the 4-qubit Master Equation and first repartition: `fourIdentityKet`
is nonzero, `SU(2)`-invariant, and satisfies the partial-isometry condition with `l = l' = 1 > 0`
both on `stdLeftSet 1 1` and after `Equiv.swap 1 3` (`P^*`). -/
theorem fourIdentityKet_nonvacuity :
    fourIdentityKet ≠ 0 ∧
      IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) fourIdentityKet ∧
      (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) fourIdentityKet).adjoint ∘ₗ
          bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) fourIdentityKet =
        (1 : ℂ) • LinearMap.id ∧
      (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
            (permuteTensor (d := 1) (Equiv.swap 1 3) fourIdentityKet)).adjoint ∘ₗ
          bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
            (permuteTensor (d := 1) (Equiv.swap 1 3) fourIdentityKet) =
        (1 : ℂ) • LinearMap.id := by
  have hinv : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf) fourIdentityKet := by
    rw [fourIdentityKet_def]
    exact isInvariantTensor_add
      (isInvariantTensor_smul _ (isInvariantTensor_bridgeKet fourBridge0))
      (isInvariantTensor_bridgeKet fourBridge1)
  have hc0 : stdBridgeCoeff fourIdentityKet fourBridge0 = 1 / 2 := by
    rw [fourIdentityKet_def, stdBridgeCoeff_def, bridgeCoeff_apply, inner_add_right,
      inner_smul_right, ← bridgeKet_def, inner_bridgeKet, inner_bridgeKet]
    simp [fourBridge0_ne_fourBridge1.symm]
  have hc1 : stdBridgeCoeff fourIdentityKet fourBridge1 = 1 := by
    rw [fourIdentityKet_def, stdBridgeCoeff_def, bridgeCoeff_apply, inner_add_right,
      inner_smul_right, ← bridgeKet_def, inner_bridgeKet, inner_bridgeKet]
    simp [fourBridge0_ne_fourBridge1]
  have hne : fourIdentityKet ≠ 0 := fun h0 ↦ by
    have hcoeff0 : stdBridgeCoeff fourIdentityKet fourBridge1 = 0 := by
      rw [h0, stdBridgeCoeff_def, bridgeCoeff_apply, inner_zero_right, zero_div]
    rw [hc1] at hcoeff0
    exact one_ne_zero hcoeff0
  have hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) fourIdentityKet).adjoint ∘ₗ
      bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1) fourIdentityKet =
      (1 : ℂ) • LinearMap.id := by
    simpa only [Complex.ofReal_one] using (four_master_iff hinv 1).mpr
      (by rw [hc0, hc1]; norm_num)
  have hinv' : IsInvariantTensor (d := fun _ ↦ 1) (fun _ ↦ stdSpinHalf)
      (permuteTensor (d := 1) (Equiv.swap 1 3) fourIdentityKet) :=
    isInvariantTensor_permuteTensor stdSpinHalf (Equiv.swap 1 3) hinv
  have hl' : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
        (permuteTensor (d := 1) (Equiv.swap 1 3) fourIdentityKet)).adjoint ∘ₗ
      bipartitionOp (d := fun _ ↦ 1) (stdLeftSet 1 1)
        (permuteTensor (d := 1) (Equiv.swap 1 3) fourIdentityKet) =
      (1 : ℂ) • LinearMap.id := by
    obtain ⟨hs0, hs1⟩ := stdBridgeCoeff_swap13_four hinv
    simpa only [Complex.ofReal_one] using (four_master_iff hinv' 1).mpr
      (by rw [hs0, hs1, hc0, hc1]; norm_num)
  exact ⟨hne, hinv, hl, hl'⟩

/-- Non-vacuity witness for the site-representation hypotheses of
`eq_zero_of_isInvariantPerfectTensor_four_proofII_irred`. -/
theorem stdSpinHalf_four_nonvacuity :
    (∀ _ : Fin 4, Continuous stdSpinHalf) ∧
      (∀ _ : Fin 4, ContRepresentation.IsUnitary stdSpinHalf) ∧
      (∀ _ : Fin 4, Nonempty (stdSpinHalf.toRepresentation.Equiv (symPower 1))) ∧
      (∃ i₀ : Fin 4, (fun _ : Fin 4 ↦ (1 : ℕ)) i₀ = 1) :=
  ⟨fun _ ↦ continuous_stdSpinHalf, fun _ ↦ isUnitary_stdSpinHalf,
    fun _ ↦ nonempty_equiv_stdSpinHalf_symPower_one, ⟨0, rfl⟩⟩

end FourPhaseContradictionAndProofII

end Papers.arxiv_2210_02483
