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

public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Papers.arxiv_2210_02483.BinorCalculus
public import Papers.arxiv_2210_02483.Limitations

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bridge States, Completeness, Identity Resolution, and the Master Equation

This module formalizes the qubit bridge-state calculus and master-equation characterization of
`SU(2)`-invariant perfect tensors from Section 4 (`Chapters/sufficient_cond.tex`, lines 1–68) and
Appendix B (`Chapters/thetaNet.tex`, lines 64–110, and `Chapters/master_eq.tex`, lines 1–43) of
Mansuroglu and Sahlmann (`arXiv:2210.02483v2`) under standard Lean axioms.

Throughout, `d : ℕ` denotes twice the coupled `SU(2)` spin quantum number (`d = 2j`), while
`m₁ + 1` and `m₂ + 1` denote the numbers of input and output spin-`1/2` legs across a bipartition.

## Main declarations

* `Papers.arxiv_2210_02483.BridgeIndex`, `Papers.arxiv_2210_02483.bridgeOp`,
  `Papers.arxiv_2210_02483.bridgeKetOfEquiv`, `Papers.arxiv_2210_02483.bridgeKet`:
  bridge-state index bundles, `SU(2)`-equivariant bridge matrices, and multipartite bridge kets
  across arbitrary and standard `(m₁ + 1, m₂ + 1)` bipartitions (Definition 4.1).
* `Papers.arxiv_2210_02483.thetaConcat`, `Papers.arxiv_2210_02483.concatSpinPath`,
  `Papers.arxiv_2210_02483.bridgeOp_conjTranspose_mul`,
  `Papers.arxiv_2210_02483.inner_bridgeKetOfEquiv`,
  `Papers.arxiv_2210_02483.linearIndependent_bridgeKetOfEquiv`:
  concatenated theta-network evaluation, operator contraction identity, Hilbert–Schmidt
  orthogonality, and linear independence of bridge states (Lemma B.4).
* `Papers.arxiv_2210_02483.bridgeCoeff`,
  `Papers.arxiv_2210_02483.sum_bridgeCoeff_smul_bridgeKetOfEquiv`:
  completeness of the bridge-state basis on the space of `SU(2)`-invariant qubit tensors.
* `Papers.arxiv_2210_02483.sum_thetaNetwork_div_thetaConcat_bridgeOp`,
  `Papers.arxiv_2210_02483.sum_balanced_bridgeOp_eq_one`:
  decomposition of the `(m + 1)`-qubit identity into balanced bridge operators (Lemma B.6).
* `Papers.arxiv_2210_02483.bipartitionOp_adjoint_comp_eq_smul_iff_master`,
  `Papers.arxiv_2210_02483.isPerfectTensor_iff_master_equation`,
  `Papers.arxiv_2210_02483.norm_sq_bridgeCoeff_maxSpinPath`:
  the Master Equation characterization of `SU(2)`-invariant perfect qubit tensors (Theorem 4.4) and
  the maximal-spin bridge coefficient modulus formula `|c_{j_max, j_max}|^2 = λ` (Corollary 4.5).
* `Papers.arxiv_2210_02483.fiveValentSpinOnePairs`,
  `Papers.arxiv_2210_02483.card_fiveValentSpinOnePairs`,
  `Papers.arxiv_2210_02483.integral_character_symPower_two_pow_five`:
  enumeration of admissible intermediate spin pairs for a 5-valent spin-`1` bridge coupling
  (Remark B.7).

## Source correspondence

* `Chapters/sufficient_cond.tex`:
  - Definition 4.1 (, eq. ): `BridgeIndex`,
    `bridgeOp`, `bridgeKetOfEquiv`, `bridgeKet`, `isInvariantTensor_bridgeKetOfEquiv`.
  - Bridge-state basis expansion (eq. ): `bridgeCoeff`,
    `sum_bridgeCoeff_smul_bridgeKetOfEquiv`.
  - Theorem 4.4 (, eq. ):
    `bipartitionOp_adjoint_comp_eq_smul_iff_master`, `isPerfectTensor_iff_master_equation`,
    `isPerfectTensor_iff_canonical_master_equation`.
  - Corollary 4.5: `eq_maxSpinPath`, `instUniqueSpinPathMax`,
    `norm_sq_bridgeCoeff_maxSpinPath`, `norm_sq_stdBridgeCoeff_maxSpinPath`.
* `Chapters/thetaNet.tex`:
  - Lemma B.4 (orthogonality and theta-network norm): `thetaConcat`, `concatSpinPath`,
    `thetaVal_concatSpinPath`, `inner_bridgeKetOfEquiv`, `norm_sq_bridgeKetOfEquiv`.
  - Lemma B.6: `sum_thetaNetwork_div_thetaConcat_bridgeOp`,
    `sum_balanced_bridgeOp_eq_one`.
* `Chapters/master_eq.tex`:
  - Proof of Theorem 4.4 (eqs. , ):
    `bridgeOp_conjTranspose_mul`, `thetaNetwork_div_thetaConcat`.
  - Remark B.7: `fiveValentSpinOnePairs`,
    `fiveValentSpinOnePairs_eq`, `card_fiveValentSpinOnePairs`,
    `not_mem_fiveValentSpinOnePairs_zero_two`, `integral_character_symPower_two_pow_five`.

## Formalization Notes

* In Remark B.7 (`Chapters/master_eq.tex`, lines 32–43 of `arXiv:2210.02483v2`), the illustrative
  list of intermediate spin pairs `(j, k)` for a 5-valent spin-`1` `SU(2)`-invariant tensor includes
  `(0, 2)` and states that there are seven coefficients. At the central trivalent vertex coupling
  `(j, 1, k)`, Clebsch–Gordan selection (`|j - k| ≤ 1 ≤ j + k`) excludes `(0, 2)` just as it
  excludes `(2, 0)` (`not_mem_fiveValentSpinOnePairs_zero_two`), leaving the symmetric 6-element set
  `{(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}` (`fiveValentSpinOnePairs_eq`,
  `card_fiveValentSpinOnePairs`), in agreement with the Haar character integral
  `∫ g, ((symPower 2).character g) ^ 5 = 6` (`integral_character_symPower_two_pow_five`).
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Spin-path degree bounds, bridge indices, bridge operators, and bridge kets -/

section BridgeDefinitions

/-- Every `SpinPath m d` on `m + 1` spin-`1/2` wires has final doubled spin `d ≤ m + 1`. -/
theorem spinPath_le {m d : ℕ} (p : SpinPath m d) : d ≤ m + 1 := by
  induction p with
  | base => exact le_rfl
  | up _ ih => omega
  | down _ ih => omega

/-- Every maximal-spin path in `SpinPath m (m + 1)` equals `maxSpinPath m`. -/
theorem eq_maxSpinPath {m : ℕ} (p : SpinPath m (m + 1)) : p = maxSpinPath m := by
  induction m with
  | zero => cases p; exact maxSpinPath_zero.symm
  | succ m ih =>
    cases p with
    | up q => rw [maxSpinPath_succ, ih q]
    | down q => exfalso; have hq := spinPath_le q; omega

/-- `SpinPath m (m + 1)` has `maxSpinPath m` as its unique inhabitant. -/
instance instUniqueSpinPathMax (m : ℕ) : Unique (SpinPath m (m + 1)) where
  default := maxSpinPath m
  uniq := eq_maxSpinPath

theorem subsingleton_spinPath_max (m : ℕ) : Subsingleton (SpinPath m (m + 1)) :=
  inferInstance

/-- Index bundle of `SU(2)`-invariant qubit bridge states across an `(m₁ + 1, m₂ + 1)` bipartition,
pairing the shared coupled doubled spin `d` with `(SpinPath m₁ d × SpinPath m₂ d)`. -/
abbrev BridgeIndex (m₁ m₂ : ℕ) : Type :=
  Σ d : ℕ, SpinPath m₁ d × SpinPath m₂ d

/-- Bounded-spin equivalence identifying `BridgeIndex m₁ m₂` with a finite sigma type over
`Fin (m₁ + 2)`. -/
def bridgeIndexFinEquiv (m₁ m₂ : ℕ) :
    (Σ d : Fin (m₁ + 2), SpinPath m₁ d.val × SpinPath m₂ d.val) ≃ BridgeIndex m₁ m₂ where
  toFun q := ⟨q.1.val, q.2⟩
  invFun p := ⟨⟨p.1, Nat.lt_succ_of_le (spinPath_le p.2.1)⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bounded-spin equivalence identifying `PackedSpinPath m` with a finite sigma type over
`Fin (m + 2)`. -/
def packedSpinPathFinEquiv (m : ℕ) :
    (Σ d : Fin (m + 2), SpinPath m d.val) ≃ PackedSpinPath m where
  toFun q := ⟨q.1.val, q.2⟩
  invFun p := ⟨⟨p.1, Nat.lt_succ_of_le (spinPath_le p.2)⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `BridgeIndex m₁ m₂`. -/
instance instDecidableEqBridgeIndex (m₁ m₂ : ℕ) : DecidableEq (BridgeIndex m₁ m₂) :=
  inferInstance

/-- Finite enumeration of `BridgeIndex m₁ m₂`. -/
instance instFintypeBridgeIndex (m₁ m₂ : ℕ) : Fintype (BridgeIndex m₁ m₂) :=
  Fintype.ofEquiv _ (bridgeIndexFinEquiv m₁ m₂)

/-- Summation over `PackedSpinPath m` decomposes by final doubled spin `d < m + 2`. -/
theorem sum_packedSpinPath {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : PackedSpinPath m → M) :
    (∑ s : PackedSpinPath m, f s) =
      ∑ d ∈ Finset.range (m + 2), ∑ j : SpinPath m d, f ⟨d, j⟩ := by
  rw [← Equiv.sum_comp (packedSpinPathFinEquiv m), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Summation over `BridgeIndex m₁ m₂` decomposes over `d < m₁ + 2` and pairs `(j, k)` of spin
paths with final doubled spin `d`. -/
theorem sum_bridgeIndex {M : Type*} [AddCommMonoid M] (m₁ m₂ : ℕ)
    (f : BridgeIndex m₁ m₂ → M) :
    (∑ p : BridgeIndex m₁ m₂, f p) =
      ∑ d ∈ Finset.range (m₁ + 2), ∑ j : SpinPath m₁ d, ∑ k : SpinPath m₂ d, f ⟨d, j, k⟩ := by
  rw [← Equiv.sum_comp (bridgeIndexFinEquiv m₁ m₂), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Bridge operator `(stepMap p.2.2)ᴴ * stepMap p.2.1` mapping `(ℂ²)^{⊗ (m₁ + 1)}` to
`(ℂ²)^{⊗ (m₂ + 1)}` through the coupled spin-`(p.1 / 2)` channel (Definition 4.1). -/
def bridgeOp {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ :=
  (stepMap p.2.2)ᴴ * stepMap p.2.1

/-- Definitional expansion of `bridgeOp`. -/
theorem bridgeOp_def {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    bridgeOp p = (stepMap p.2.2)ᴴ * stepMap p.2.1 := by rfl

@[simp, grind =]
theorem bridgeOp_apply {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂)
    (y : Fin (m₂ + 1) → Fin 2) (x : Fin (m₁ + 1) → Fin 2) :
    bridgeOp p y x = ((stepMap p.2.2)ᴴ * stepMap p.2.1) y x := by rfl

@[simp]
theorem bridgeOp_conjTranspose {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    (bridgeOp p)ᴴ = bridgeOp ⟨p.1, p.2.2, p.2.1⟩ := by
  rw [bridgeOp_def, bridgeOp_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma stepMap_conjTranspose_su2_equivariant {m d : ℕ} (p : SpinPath m d) (g : SU2) :
    (Matrix.piKronecker fun _ : Fin (m + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * (stepMap p)ᴴ =
      (stepMap p)ᴴ * (Matrix.piKronecker fun _ : Fin d ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hg_inv : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa only [siteMatrix_stdSpinHalf] using
        (siteMatrix_mul stdSpinHalf g⁻¹ g).symm.trans (by simp)
    have hu : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa only [siteMatrix_stdSpinHalf] using
        siteMatrix_conjTranspose_mul isUnitary_stdSpinHalf g⁻¹
    calc ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [hmul, Matrix.mul_one]
      _ = (((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)) * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Matrix.mul_assoc]
      _ = (g : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hu, Matrix.one_mul]
  have hconj := congrArg Matrix.conjTranspose (stepMap_su2_equivariant p g⁻¹)
  simpa only [Matrix.conjTranspose_mul, Matrix.piKronecker_conjTranspose, hg_inv] using hconj.symm

/-- `SU(2)`-equivariance of every bridge operator `bridgeOp p`. -/
theorem bridgeOp_su2_equivariant {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) (g : SU2) :
    (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * bridgeOp p =
      bridgeOp p * (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [bridgeOp_def, ← Matrix.mul_assoc, stepMap_conjTranspose_su2_equivariant p.2.2 g,
    Matrix.mul_assoc, stepMap_su2_equivariant p.2.1 g, ← Matrix.mul_assoc]

/-- Standard first-block subset `{0, …, m₁}` inside `Fin ((m₁ + 1) + (m₂ + 1))`. -/
def stdLeftSet (m₁ m₂ : ℕ) : Finset (Fin ((m₁ + 1) + (m₂ + 1))) :=
  Finset.univ.filter fun i ↦ i.val < m₁ + 1

/-- Definitional expansion of `stdLeftSet`. -/
theorem stdLeftSet_def (m₁ m₂ : ℕ) :
    stdLeftSet m₁ m₂ = Finset.univ.filter fun i ↦ i.val < m₁ + 1 := by rfl

@[simp, grind =]
theorem mem_stdLeftSet_iff {m₁ m₂ : ℕ} (i : Fin ((m₁ + 1) + (m₂ + 1))) :
    i ∈ stdLeftSet m₁ m₂ ↔ i.val < m₁ + 1 := by
  simp [stdLeftSet_def]

/-- Canonical index bijection `Fin (m₁ + 1) ≃ stdLeftSet m₁ m₂`. -/
def stdLeftEquiv (m₁ m₂ : ℕ) : Fin (m₁ + 1) ≃ stdLeftSet m₁ m₂ where
  toFun a := ⟨Fin.castAdd (m₂ + 1) a, by simp; omega⟩
  invFun i := ⟨i.1.val, (mem_stdLeftSet_iff i.1).mp i.2⟩
  left_inv a := by ext; simp
  right_inv i := by ext; simp

@[simp]
theorem coe_stdLeftEquiv_apply {m₁ m₂ : ℕ} (a : Fin (m₁ + 1)) :
    (stdLeftEquiv m₁ m₂ a : Fin ((m₁ + 1) + (m₂ + 1))) = Fin.castAdd (m₂ + 1) a := by rfl

@[simp]
theorem card_stdLeftSet (m₁ m₂ : ℕ) : (stdLeftSet m₁ m₂).card = m₁ + 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (stdLeftEquiv m₁ m₂), Fintype.card_fin]

/-- Canonical index bijection `Fin (m₂ + 1) ≃ {i // i ∉ stdLeftSet m₁ m₂}`. -/
def stdRightEquiv (m₁ m₂ : ℕ) :
    Fin (m₂ + 1) ≃ {i : Fin ((m₁ + 1) + (m₂ + 1)) // i ∉ stdLeftSet m₁ m₂} where
  toFun b := ⟨Fin.natAdd (m₁ + 1) b, by simp; omega⟩
  invFun j := ⟨j.1.val - (m₁ + 1), by
    have hj : ¬ j.1.val < m₁ + 1 := (mem_stdLeftSet_iff j.1).not.mp j.2
    omega⟩
  left_inv b := by ext; simp
  right_inv j := by
    ext
    have hj : ¬ j.1.val < m₁ + 1 := (mem_stdLeftSet_iff j.1).not.mp j.2
    dsimp; omega

@[simp]
theorem coe_stdRightEquiv_apply {m₁ m₂ : ℕ} (b : Fin (m₂ + 1)) :
    (stdRightEquiv m₁ m₂ b : Fin ((m₁ + 1) + (m₂ + 1))) = Fin.natAdd (m₁ + 1) b := by rfl

/-- Canonical order-preserving bijection `Fin ((A.card - 1) + 1) ≃ A` for any nonempty `A`. -/
def finsetLeftEquiv {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    Fin ((A.card - 1) + 1) ≃ A :=
  (Fin.castOrderIso (Nat.sub_add_cancel (Finset.Nonempty.card_pos hA))).toEquiv.trans
    (A.orderIsoOfFin rfl).toEquiv

/-- Canonical order-preserving bijection `Fin ((n - A.card - 1) + 1) ≃ {i // i ∉ A}` when
`A.card < n`. -/
def finsetRightEquiv {n : ℕ} (A : Finset (Fin n)) (hAc : A.card < n) :
    Fin ((n - A.card - 1) + 1) ≃ {i : Fin n // i ∉ A} :=
  have hcard : (Finset.univ \ A).card = (n - A.card - 1) + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  (Fin.castOrderIso hcard.symm).toEquiv.trans
    (((Finset.univ \ A).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun i ↦ by simp))

/-- Multipartite `n`-qubit bridge state associated with a subset `A : Finset (Fin n)`, leg
orderings `eA : Fin (m₁ + 1) ≃ A` and `eB : Fin (m₂ + 1) ≃ {i // i ∉ A}`, and bridge index
`p : BridgeIndex m₁ m₂` (Definition 4.1). -/
def bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) : EuclideanSpace ℂ (Fin n → Fin 2) :=
  WithLp.toLp 2 fun σ ↦
    ((bridgeOp p).submatrix
        (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k))
        (fun (a : A → Fin 2) k ↦ a (eA k)) *
      (Matrix.piKronecker fun _ : A ↦ leviCivita)ᴴ)
      (bipartitionEquiv A (fun _ ↦ Fin 2) σ).2
      (bipartitionEquiv A (fun _ ↦ Fin 2) σ).1

/-- Definitional expansion of `bridgeKetOfEquiv`. -/
theorem bridgeKetOfEquiv_def {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    bridgeKetOfEquiv A eA eB p =
      WithLp.toLp 2 fun σ ↦
        ((bridgeOp p).submatrix
            (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k))
            (fun (a : A → Fin 2) k ↦ a (eA k)) *
          (Matrix.piKronecker fun _ : A ↦ leviCivita)ᴴ)
          (bipartitionEquiv A (fun _ ↦ Fin 2) σ).2
          (bipartitionEquiv A (fun _ ↦ Fin 2) σ).1 := by rfl

@[simp, grind =]
theorem bridgeKetOfEquiv_apply {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) (σ : Fin n → Fin 2) :
    (bridgeKetOfEquiv A eA eB p).ofLp σ =
      ((bridgeOp p).submatrix
          (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k))
          (fun (a : A → Fin 2) k ↦ a (eA k)) *
        (Matrix.piKronecker fun _ : A ↦ leviCivita)ᴴ)
        (bipartitionEquiv A (fun _ ↦ Fin 2) σ).2
        (bipartitionEquiv A (fun _ ↦ Fin 2) σ).1 := by rfl

/-- Standard `((m₁ + 1) + (m₂ + 1))`-qubit bridge ket across `stdLeftSet m₁ m₂`. -/
def bridgeKet {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2) :=
  bridgeKetOfEquiv (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) p

/-- Definitional expansion of `bridgeKet`. -/
theorem bridgeKet_def {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    bridgeKet p =
      bridgeKetOfEquiv (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) p := by rfl

@[simp]
theorem bridgeKet_apply {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂)
    (σ : Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2) :
    (bridgeKet p).ofLp σ =
      (bridgeKetOfEquiv (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) p).ofLp σ :=
  by rw [bridgeKet_def]

/-- Bipartition matrix of `bridgeKetOfEquiv A eA eB p` across `A`. -/
@[simp]
theorem bipartitionMatrix_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    bipartitionMatrix (d := fun _ ↦ 1) A (bridgeKetOfEquiv A eA eB p) =
      (bridgeOp p).submatrix
          (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k))
          (fun (a : A → Fin 2) k ↦ a (eA k)) *
        (Matrix.piKronecker fun _ : A ↦ leviCivita)ᴴ := by
  ext b a
  rw [bipartitionMatrix_apply, bridgeKetOfEquiv_apply]
  simp only [Equiv.apply_symm_apply]

private lemma bipartitionMatrix_smul {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (c : ℂ) (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    bipartitionMatrix A (c • I) = c • bipartitionMatrix A I := by
  ext b a; simp [bipartitionMatrix_apply]

private lemma bipartitionMatrix_sum {n : ℕ} {d : Fin n → ℕ} {ι : Type*} (A : Finset (Fin n))
    (s : Finset ι) (f : ι → EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    bipartitionMatrix A (∑ i ∈ s, f i) = ∑ i ∈ s, bipartitionMatrix A (f i) := by
  ext b a; simp [bipartitionMatrix_apply, Matrix.sum_apply]

private lemma piKronecker_leviCivita_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix.piKronecker fun _ : ι ↦ leviCivita)ᴴ *
      (Matrix.piKronecker fun _ : ι ↦ leviCivita) = 1 := by
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
    show (fun _ : ι ↦ leviCivitaᴴ * leviCivita) = fun _ ↦ 1 from
      funext fun _ ↦ leviCivita_conjTranspose_mul,
    Matrix.piKronecker_one]

private lemma piKronecker_leviCivita_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix.piKronecker fun _ : ι ↦ leviCivita) *
      (Matrix.piKronecker fun _ : ι ↦ leviCivita)ᴴ = 1 := by
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
    show (fun _ : ι ↦ leviCivita * leviCivitaᴴ) = fun _ ↦ 1 from
      funext fun _ ↦ leviCivita_mul_conjTranspose,
    Matrix.piKronecker_one]

/-- The index-raised intertwiner `intertwinerOfTensor A (fun _ ↦ leviCivita)` of
`bridgeKetOfEquiv A eA eB p` has matrix `(bridgeOp p).submatrix (· ∘ eB) (· ∘ eA)` with unit sign.
-/
@[simp]
theorem intertwinerOfTensor_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    intertwinerOfTensor (d := fun _ ↦ 1) A (fun _ ↦ leviCivita) (bridgeKetOfEquiv A eA eB p) =
      ((bridgeOp p).submatrix
        (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k))
        (fun (a : A → Fin 2) k ↦ a (eA k))).toEuclideanLin := by
  rw [intertwinerOfTensor_def, bipartitionOp_def, bipartitionMatrix_bridgeKetOfEquiv,
    ← Matrix.toLpLin_mul, Matrix.mul_assoc, piKronecker_leviCivita_conjTranspose_mul,
    Matrix.mul_one]

private def reindexFun {α β : Type*} (e : α ≃ β) : (β → Fin 2) ≃ (α → Fin 2) where
  toFun f i := f (e i)
  invFun g j := g (e.symm j)
  left_inv f := by ext j; simp
  right_inv g := by ext i; simp

@[simp]
private lemma coe_reindexFun {α β : Type*} (e : α ≃ β) :
    ⇑(reindexFun e) = fun (f : β → Fin 2) i ↦ f (e i) := rfl

private lemma reindexFun_symm {α β : Type*} (e : α ≃ β) :
    (reindexFun e).symm = reindexFun e.symm := by
  ext g j; rfl

private lemma piKronecker_submatrix_reindexFun {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.piKronecker fun _ : α ↦ G).submatrix (reindexFun e) (reindexFun e) =
      Matrix.piKronecker fun _ : β ↦ G := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, coe_reindexFun]
  exact Equiv.prod_comp e fun j ↦ G (x j) (y j)

/-- Every bridge ket `bridgeKetOfEquiv A eA eB p` is an `SU(2)`-invariant qubit tensor. -/
theorem isInvariantTensor_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) (bridgeKetOfEquiv A eA eB p) := by
  rw [isInvariantTensor_iff_intertwinerOfTensor (d := fun _ ↦ 1) A
    (U := fun _ ↦ leviCivita) (fun _ ↦ leviCivita_mul_conjTranspose)
    (fun _ g ↦ by rw [siteMatrix_stdSpinHalf]; exact su2_transpose_mul_leviCivita_mul g)]
  intro g
  let rA := reindexFun eA
  let rB := reindexFun eB
  have hrA : (fun (a : A → Fin 2) k ↦ a (eA k)) = ⇑rA := rfl
  have hrB : (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k)) = ⇑rB := rfl
  rw [intertwinerOfTensor_bridgeKetOfEquiv, tensorAction_def, tensorAction_def, hrA, hrB,
    ← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul]
  congr 1
  have hsA : (Matrix.piKronecker fun i : A ↦ siteMatrix stdSpinHalf g) =
      (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        rA rA := by
    simpa only [siteMatrix_stdSpinHalf] using (piKronecker_submatrix_reindexFun eA ↑g).symm
  have hsB : (Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ siteMatrix stdSpinHalf g) =
      (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        rB rB := by
    simpa only [siteMatrix_stdSpinHalf] using (piKronecker_submatrix_reindexFun eB ↑g).symm
  rw [hsA, hsB, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    (bridgeOp_su2_equivariant p g).symm]

/-- Standard bridge kets `bridgeKet p` are `SU(2)`-invariant. -/
theorem isInvariantTensor_bridgeKet {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    IsInvariantTensor (fun _ ↦ stdSpinHalf) (bridgeKet p) :=
  isInvariantTensor_bridgeKetOfEquiv _ _ _ p

end BridgeDefinitions

/-! ### 2. Concatenated theta networks, Hilbert–Schmidt orthogonality, and completeness -/

section OrthogonalityAndCompleteness

/-- Concatenated theta-network value `thetaVal j * thetaVal k / (d + 1)` giving the squared
Hilbert–Schmidt norm of the bridge state `⟨d, j, k⟩` (Lemma B.4, eq. (B.11)). -/
def thetaConcat {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) : ℝ :=
  thetaVal p.2.1 * thetaVal p.2.2 / ((p.1 : ℝ) + 1)

/-- Definitional expansion of `thetaConcat`. -/
theorem thetaConcat_def {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    thetaConcat p = thetaVal p.2.1 * thetaVal p.2.2 / ((p.1 : ℝ) + 1) := by rfl

@[simp, grind =]
theorem thetaConcat_apply {m₁ m₂ d : ℕ} (j : SpinPath m₁ d) (k : SpinPath m₂ d) :
    thetaConcat ⟨d, j, k⟩ = thetaVal j * thetaVal k / ((d : ℝ) + 1) := by rfl

/-- Strict positivity of `thetaConcat p`. -/
theorem thetaConcat_pos {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) : 0 < thetaConcat p := by
  rw [thetaConcat_def]
  exact div_pos (mul_pos (thetaVal_pos p.2.1) (thetaVal_pos p.2.2)) (by positivity)

theorem thetaConcat_ne_zero {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) : (thetaConcat p : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (thetaConcat_pos p).ne'

/-- Recursive path concatenation appending the reversed steps of `k : SpinPath m₂ d` onto
`j : SpinPath m₁ d` to close into `SpinPath (m₁ + m₂ + 1) 0`. -/
def reverseConcatSpinPath :
    ∀ {m₁ m₂ d : ℕ}, SpinPath m₁ d → SpinPath m₂ d → SpinPath (m₁ + m₂ + 1) 0
  | _, 0, _, j, .base => SpinPath.down j
  | m₁, m₂ + 1, _, j, .up k' =>
      (by omega : (m₁ + 1) + m₂ + 1 = m₁ + (m₂ + 1) + 1) ▸
        reverseConcatSpinPath (SpinPath.down j) k'
  | m₁, m₂ + 1, _, j, .down k' =>
      (by omega : (m₁ + 1) + m₂ + 1 = m₁ + (m₂ + 1) + 1) ▸
        reverseConcatSpinPath (SpinPath.up j) k'

@[simp]
theorem reverseConcatSpinPath_base {m₁ : ℕ} (j : SpinPath m₁ 1) :
    reverseConcatSpinPath j SpinPath.base = SpinPath.down j := by rfl

@[simp]
theorem reverseConcatSpinPath_up {m₁ m₂ d : ℕ} (j : SpinPath m₁ (d + 1)) (k' : SpinPath m₂ d) :
    reverseConcatSpinPath j (SpinPath.up k') =
      (by omega : (m₁ + 1) + m₂ + 1 = m₁ + (m₂ + 1) + 1) ▸
        reverseConcatSpinPath (SpinPath.down j) k' := by rfl

@[simp]
theorem reverseConcatSpinPath_down {m₁ m₂ d : ℕ} (j : SpinPath m₁ d) (k' : SpinPath m₂ (d + 1)) :
    reverseConcatSpinPath j (SpinPath.down k') =
      (by omega : (m₁ + 1) + m₂ + 1 = m₁ + (m₂ + 1) + 1) ▸
        reverseConcatSpinPath (SpinPath.up j) k' := by rfl

private lemma thetaVal_cast_len {a b d : ℕ} (h : a = b) (p : SpinPath a d) :
    thetaVal (h ▸ p) = thetaVal p := by
  subst h; rfl

private lemma thetaVal_reverseConcatSpinPath {m₁ m₂ d : ℕ}
    (j : SpinPath m₁ d) (k : SpinPath m₂ d) :
    thetaVal (reverseConcatSpinPath j k) = thetaVal j * thetaVal k / ((d : ℝ) + 1) := by
  induction k generalizing m₁ with
  | base =>
    rw [reverseConcatSpinPath_base, thetaVal_down, thetaVal_base]
    norm_num
  | @up m₂' d' k' ih =>
    rw [reverseConcatSpinPath_up, thetaVal_cast_len, ih (SpinPath.down j), thetaVal_down,
      thetaVal_up]
    have hd1 : (d' : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : ((d' + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2]; ring
  | @down m₂' d' k' ih =>
    rw [reverseConcatSpinPath_down, thetaVal_cast_len, ih (SpinPath.up j), thetaVal_up,
      thetaVal_down]
    have hd1 : (d' : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : ((d' + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2]; ring

/-- Closed `((m₁ + 1) + (m₂ + 1))`-qubit spin-coupling path obtained by concatenating `p.2.1` with
the reversal of `p.2.2` across the spin-`(p.1 / 2)` bridge (`Chapters/thetaNet.tex`, eq. (B.12)). -/
def concatSpinPath {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) : SpinPath (m₁ + m₂ + 1) 0 :=
  reverseConcatSpinPath p.2.1 p.2.2

/-- Definitional expansion of `concatSpinPath`. -/
theorem concatSpinPath_def {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    concatSpinPath p = reverseConcatSpinPath p.2.1 p.2.2 := by rfl

/-- The diagonal theta-network evaluation `thetaVal (concatSpinPath p)` of the concatenated closed
spin path equals `thetaConcat p` (`Chapters/thetaNet.tex`, Lemma B.4, eqs. (B.11)–(B.12)). -/
theorem thetaVal_concatSpinPath {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    thetaVal (concatSpinPath p) = thetaConcat p := by
  rw [concatSpinPath_def, thetaConcat_def]
  exact thetaVal_reverseConcatSpinPath p.2.1 p.2.2

/-- Ratio simplification for balanced diagonal theta networks divided by `thetaConcat`
(`Chapters/master_eq.tex`, eq. (B.19)). -/
theorem thetaNetwork_div_thetaConcat {m d : ℕ} (j j' : SpinPath m d) :
    thetaNetwork j j' / (thetaConcat (⟨d, j, j'⟩ : BridgeIndex m m) : ℂ) =
      if j = j' then ((d : ℂ) + 1) / (thetaVal j : ℂ) else 0 := by
  rw [thetaNetwork_same, trace_stepMap_mul_conjTranspose, thetaConcat_apply]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte]
    have ht : (thetaVal j : ℂ) ≠ 0 := thetaVal_ne_zero j
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    push_cast; field_simp [ht, hd1]
  · simp [hjj]

/-- Operator contraction `(bridgeOp q)ᴴ * bridgeOp p` of two arbitrary bridge operators
(`Chapters/master_eq.tex`, eq. ). -/
theorem bridgeOp_conjTranspose_mul {m₁ m₂ : ℕ} (p q : BridgeIndex m₁ m₂) :
    (bridgeOp q)ᴴ * bridgeOp p =
      if h : (⟨p.1, p.2.2⟩ : PackedSpinPath m₂) = ⟨q.1, q.2.2⟩ then
        ((thetaVal p.2.2 : ℂ) / ((p.1 : ℂ) + 1)) •
          bridgeOp ⟨p.1, p.2.1, (congrArg Sigma.fst h).symm ▸ q.2.1⟩
      else 0 := by
  rcases p with ⟨d₁, j₁, k₁⟩
  rcases q with ⟨d₂, j₂, k₂⟩
  have hprod : (bridgeOp ⟨d₂, j₂, k₂⟩)ᴴ * bridgeOp ⟨d₁, j₁, k₁⟩ =
      (stepMap j₂)ᴴ * (stepMap k₂ * (stepMap k₁)ᴴ) * stepMap j₁ := by
    simp only [bridgeOp_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hprod]
  by_cases h : (⟨d₁, k₁⟩ : PackedSpinPath m₂) = ⟨d₂, k₂⟩
  · cases h
    simp only [↓reduceDIte, stepMap_mul_conjTranspose_self, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, symProj_mul_stepMap, bridgeOp_def]
  · simp only [h, ↓reduceDIte]
    rw [stepMap_mul_conjTranspose_eq_zero k₂ k₁ (Ne.symm h), Matrix.mul_zero, Matrix.zero_mul]

/-- Same-spin specialization of `bridgeOp_conjTranspose_mul`. -/
theorem bridgeOp_conjTranspose_mul_same_spin {m₁ m₂ d : ℕ}
    (j₁ j₂ : SpinPath m₁ d) (k₁ k₂ : SpinPath m₂ d) :
    (bridgeOp ⟨d, j₂, k₂⟩)ᴴ * bridgeOp ⟨d, j₁, k₁⟩ =
      if k₁ = k₂ then ((thetaVal k₁ : ℂ) / ((d : ℂ) + 1)) • bridgeOp ⟨d, j₁, j₂⟩ else 0 := by
  rw [bridgeOp_conjTranspose_mul]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · have hne : (⟨d, k₁⟩ : PackedSpinPath m₂) ≠ ⟨d, k₂⟩ :=
      fun h ↦ hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    simp [hk, hne]

/-- Distinct-spin specialization of `bridgeOp_conjTranspose_mul`. -/
theorem bridgeOp_conjTranspose_mul_ne_spin {m₁ m₂ d₁ d₂ : ℕ} (hd : d₁ ≠ d₂)
    (j₁ : SpinPath m₁ d₁) (k₁ : SpinPath m₂ d₁)
    (j₂ : SpinPath m₁ d₂) (k₂ : SpinPath m₂ d₂) :
    (bridgeOp ⟨d₂, j₂, k₂⟩)ᴴ * bridgeOp ⟨d₁, j₁, k₁⟩ = 0 := by
  rw [bridgeOp_conjTranspose_mul]
  have hne : (⟨d₁, k₁⟩ : PackedSpinPath m₂) ≠ ⟨d₂, k₂⟩ := fun h ↦ hd (congrArg Sigma.fst h)
  simp [hne]

/-- The trace of a balanced bridge operator `bridgeOp p` equals `thetaNetwork p.2.1 p.2.2`. -/
@[simp]
theorem trace_bridgeOp {m : ℕ} (p : BridgeIndex m m) :
    (bridgeOp p).trace = thetaNetwork p.2.1 p.2.2 := by
  rw [bridgeOp_def, Matrix.trace_mul_comm, thetaNetwork_same]

/-- Hilbert–Schmidt trace orthogonality of bridge operators:
`((bridgeOp q)ᴴ * bridgeOp p).trace = δ_{p, q} thetaConcat p`. -/
theorem trace_bridgeOp_conjTranspose_mul {m₁ m₂ : ℕ} (p q : BridgeIndex m₁ m₂) :
    ((bridgeOp q)ᴴ * bridgeOp p).trace = if p = q then (thetaConcat p : ℂ) else 0 := by
  rcases p with ⟨d₁, j₁, k₁⟩
  rcases q with ⟨d₂, j₂, k₂⟩
  by_cases hd : d₁ = d₂
  · subst hd
    rw [bridgeOp_conjTranspose_mul_same_spin]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, Matrix.trace_smul, trace_bridgeOp, thetaNetwork_same,
        trace_stepMap_mul_conjTranspose, smul_eq_mul]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, thetaConcat_apply]
        push_cast; ring
      · have hpq : (⟨d₁, j₁, k₁⟩ : BridgeIndex m₁ m₂) ≠ ⟨d₁, j₂, k₁⟩ :=
          fun h ↦ hj (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        simp [hj, hpq]
    · have hpq : (⟨d₁, j₁, k₁⟩ : BridgeIndex m₁ m₂) ≠ ⟨d₁, j₂, k₂⟩ :=
        fun h ↦ hk (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      simp [hk, hpq]
  · rw [bridgeOp_conjTranspose_mul_ne_spin hd, Matrix.trace_zero]
    have hpq : (⟨d₁, j₁, k₁⟩ : BridgeIndex m₁ m₂) ≠ ⟨d₂, j₂, k₂⟩ :=
      fun h ↦ hd (congrArg Sigma.fst h)
    simp [hpq]

/-- Bridge operators `bridgeOp` on `(m₁, m₂)` are `ℂ`-linearly independent. -/
theorem linearIndependent_bridgeOp (m₁ m₂ : ℕ) :
    LinearIndependent ℂ (bridgeOp (m₁ := m₁) (m₂ := m₂)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have htr := congrArg (fun M ↦ ((bridgeOp p)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_bridgeOp_conjTranspose_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.mul_zero, Matrix.trace_zero] at htr
  exact (mul_eq_zero.mp htr).resolve_right (thetaConcat_ne_zero p)

private lemma inner_eq_trace_bipartitionMatrix {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I J : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    ⟪I, J⟫_ℂ = ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A J).trace := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm,
    Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bipartitionMatrix_apply, RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Lemma B.4** (`Chapters/thetaNet.tex`, lines 71–87): bridge kets across any fixed
bipartition `(A, eA, eB)` are pairwise orthogonal with squared norm `thetaConcat p`. -/
theorem inner_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (q p : BridgeIndex m₁ m₂) :
    ⟪bridgeKetOfEquiv A eA eB q, bridgeKetOfEquiv A eA eB p⟫_ℂ =
      if p = q then (thetaConcat p : ℂ) else 0 := by
  let rA := reindexFun eA
  let rB := reindexFun eB
  let UA := Matrix.piKronecker fun _ : A ↦ leviCivita
  have hUA : UAᴴ * UA = 1 := piKronecker_leviCivita_conjTranspose_mul
  have hrA : (fun (a : A → Fin 2) k ↦ a (eA k)) = ⇑rA := rfl
  have hrB : (fun (b : {i : Fin n // i ∉ A} → Fin 2) k ↦ b (eB k)) = ⇑rB := rfl
  rw [inner_eq_trace_bipartitionMatrix A, bipartitionMatrix_bridgeKetOfEquiv,
    bipartitionMatrix_bridgeKetOfEquiv, hrA, hrB]
  calc (((bridgeOp q).submatrix rB rA * UAᴴ)ᴴ * ((bridgeOp p).submatrix rB rA * UAᴴ)).trace
      = (UA * (((bridgeOp q).submatrix rB rA)ᴴ * (bridgeOp p).submatrix rB rA * UAᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (((bridgeOp q).submatrix rB rA)ᴴ * (bridgeOp p).submatrix rB rA * (UAᴴ * UA)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (((bridgeOp q)ᴴ * bridgeOp p).submatrix rA rA).trace := by
        rw [hUA, Matrix.mul_one, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    _ = ((bridgeOp q)ᴴ * bridgeOp p).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp rA fun x ↦ ((bridgeOp q)ᴴ * bridgeOp p) x x
    _ = if p = q then (thetaConcat p : ℂ) else 0 := trace_bridgeOp_conjTranspose_mul p q

/-- Inner-product orthogonality for standard bridge kets `bridgeKet`. -/
theorem inner_bridgeKet {m₁ m₂ : ℕ} (q p : BridgeIndex m₁ m₂) :
    ⟪bridgeKet q, bridgeKet p⟫_ℂ = if p = q then (thetaConcat p : ℂ) else 0 :=
  inner_bridgeKetOfEquiv _ _ _ q p

/-- Squared norm formula `‖bridgeKetOfEquiv A eA eB p‖ ^ 2 = thetaConcat p`
(Lemma B.4, eq. (B.11)). -/
@[simp]
theorem norm_sq_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    ‖bridgeKetOfEquiv A eA eB p‖ ^ 2 = thetaConcat p := by
  have h := congrArg RCLike.re (inner_bridgeKetOfEquiv A eA eB p p)
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, sq] at h
  simpa [sq] using h

@[simp]
theorem norm_sq_bridgeKet {m₁ m₂ : ℕ} (p : BridgeIndex m₁ m₂) :
    ‖bridgeKet p‖ ^ 2 = thetaConcat p :=
  norm_sq_bridgeKetOfEquiv _ _ _ p

theorem bridgeKetOfEquiv_ne_zero {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (p : BridgeIndex m₁ m₂) :
    bridgeKetOfEquiv A eA eB p ≠ 0 := by
  intro h0
  have hn := norm_sq_bridgeKetOfEquiv A eA eB p
  rw [h0, norm_zero, zero_pow two_ne_zero] at hn
  linarith [thetaConcat_pos p]

/-- Linear independence of the bridge-state family `bridgeKetOfEquiv A eA eB`. -/
theorem linearIndependent_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A}) :
    LinearIndependent ℂ (bridgeKetOfEquiv A eA eB) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hin := congrArg (fun v ↦ ⟪bridgeKetOfEquiv A eA eB p, v⟫_ℂ) hc
  simp only [inner_sum, inner_smul_right, inner_bridgeKetOfEquiv, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_right] at hin
  exact (mul_eq_zero.mp hin).resolve_right (thetaConcat_ne_zero p)

/-- Bridge-state expansion coefficient `⟪bridgeKetOfEquiv A eA eB p, I⟫ / thetaConcat p` of an
`n`-qubit tensor `I` across `(A, eA, eB)` (`Chapters/sufficient_cond.tex`, eq. ).
-/
def bridgeCoeff {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (p : BridgeIndex m₁ m₂) : ℂ :=
  ⟪bridgeKetOfEquiv A eA eB p, I⟫_ℂ / (thetaConcat p : ℂ)

/-- Definitional expansion of `bridgeCoeff`. -/
theorem bridgeCoeff_def {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (p : BridgeIndex m₁ m₂) :
    bridgeCoeff A eA eB I p = ⟪bridgeKetOfEquiv A eA eB p, I⟫_ℂ / (thetaConcat p : ℂ) := by rfl

@[simp, grind =]
theorem bridgeCoeff_apply {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (I : EuclideanSpace ℂ (Fin n → Fin 2)) (p : BridgeIndex m₁ m₂) :
    bridgeCoeff A eA eB I p = ⟪bridgeKetOfEquiv A eA eB p, I⟫_ℂ / (thetaConcat p : ℂ) := by rfl

/-- Standard bridge coefficient across `stdLeftSet m₁ m₂`. -/
def stdBridgeCoeff {m₁ m₂ : ℕ}
    (I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)) (p : BridgeIndex m₁ m₂) : ℂ :=
  bridgeCoeff (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) I p

/-- Definitional expansion of `stdBridgeCoeff`. -/
theorem stdBridgeCoeff_def {m₁ m₂ : ℕ}
    (I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)) (p : BridgeIndex m₁ m₂) :
    stdBridgeCoeff I p =
      bridgeCoeff (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) I p := by rfl

theorem bridgeCoeff_sum_smul {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (c : BridgeIndex m₁ m₂ → ℂ) (p : BridgeIndex m₁ m₂) :
    bridgeCoeff A eA eB (∑ q : BridgeIndex m₁ m₂, c q • bridgeKetOfEquiv A eA eB q) p = c p := by
  rw [bridgeCoeff_apply, inner_sum]
  simp only [inner_smul_right, inner_bridgeKetOfEquiv, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel_right₀ (c p) (thetaConcat_ne_zero p)

private lemma stepMap_conj_mul_equivariant {m₁ m₂ d₁ d₂ : ℕ}
    (J : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ)
    (hJ : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * J =
        J * (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)))
    (j : SpinPath m₁ d₁) (k : SpinPath m₂ d₂) (g : SU2) :
    (Matrix.piKronecker fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) *
        (stepMap k * J * (stepMap j)ᴴ) =
      (stepMap k * J * (stepMap j)ᴴ) *
        (Matrix.piKronecker fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  calc (Matrix.piKronecker fun _ : Fin d₂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) *
          (stepMap k * J * (stepMap j)ᴴ)
      = (stepMap k *
          (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))) *
          J * (stepMap j)ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stepMap_su2_equivariant k g]
    _ = stepMap k *
          ((Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * J) *
          (stepMap j)ᴴ := by simp only [Matrix.mul_assoc]
    _ = stepMap k * J *
          ((Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) *
            (stepMap j)ᴴ) := by rw [hJ g]; simp only [Matrix.mul_assoc]
    _ = (stepMap k * J * (stepMap j)ᴴ) *
          (Matrix.piKronecker fun _ : Fin d₁ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [stepMap_conjTranspose_su2_equivariant j g, ← Matrix.mul_assoc]

/-- Completeness of `bridgeOp` on `SU(2)`-equivariant matrices: every `SU(2)`-equivariant matrix
`J : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ` expands uniquely in the `bridgeOp`
basis via Hilbert–Schmidt inner products. -/
theorem bridgeOp_decomp_of_equivariant {m₁ m₂ : ℕ}
    (J : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ)
    (hJ : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * J =
        J * (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))) :
    J = ∑ p : BridgeIndex m₁ m₂,
      (((bridgeOp p)ᴴ * J).trace / (thetaConcat p : ℂ)) • bridgeOp p := by
  suffices hex : ∃ c : BridgeIndex m₁ m₂ → ℂ, J = ∑ p : BridgeIndex m₁ m₂, c p • bridgeOp p by
    obtain ⟨c, rfl⟩ := hex
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      trace_bridgeOp_conjTranspose_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [mul_div_cancel_right₀ (c p) (thetaConcat_ne_zero p)]
  have hR_proj {d : ℕ} (j : SpinPath m₁ d) : (stepMap j)ᴴ * symProj d = (stepMap j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, symProj_conjTranspose] using
      congrArg Matrix.conjTranspose (symProj_mul_stepMap j)
  have hblock_ne {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂) (j : SpinPath m₁ d₁) (k : SpinPath m₂ d₂) :
      stepMap k * J * (stepMap j)ᴴ = 0 :=
    eq_zero_of_equivariant_symProj_ne (Ne.symm hd) (stepMap k * J * (stepMap j)ᴴ)
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symProj_mul_stepMap])
      (by rw [Matrix.mul_assoc, hR_proj j])
      (stepMap_conj_mul_equivariant J hJ j k)
  let μOf {d : ℕ} (j : SpinPath m₁ d) (k : SpinPath m₂ d) : ℂ :=
    (stepMap k * J * (stepMap j)ᴴ).trace / ((d : ℂ) + 1)
  have hμOf {d : ℕ} (j : SpinPath m₁ d) (k : SpinPath m₂ d) :
      stepMap k * J * (stepMap j)ᴴ = μOf j k • symProj d := by
    obtain ⟨μ, hμ⟩ := exists_eq_smul_symProj_of_equivariant (stepMap k * J * (stepMap j)ᴴ)
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symProj_mul_stepMap])
      (by rw [Matrix.mul_assoc, hR_proj j])
      (stepMap_conj_mul_equivariant J hJ j k)
    have htr : μOf j k = μ := by
      dsimp only [μOf]
      rw [hμ, Matrix.trace_smul, trace_symProj, smul_eq_mul,
        mul_div_cancel_right₀ μ (by exact_mod_cast Nat.succ_ne_zero d)]
    rwa [htr]
  let coeff (p : BridgeIndex m₁ m₂) : ℂ :=
    (((p.1 : ℂ) + 1) / (thetaVal p.2.2 : ℂ)) *
      (((p.1 : ℂ) + 1) / (thetaVal p.2.1 : ℂ)) * μOf p.2.1 p.2.2
  refine ⟨coeff, ?_⟩
  let I₁ : Matrix (Fin (m₁ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ := 1
  let I₂ : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₂ + 1) → Fin 2) ℂ := 1
  have h1L : I₂ = ∑ sk : PackedSpinPath m₂,
      (((sk.1 : ℂ) + 1) / (thetaVal sk.2 : ℂ)) • ((stepMap sk.2)ᴴ * stepMap sk.2) :=
    (sum_stepMap_conjTranspose_mul m₂).symm
  have h1R : I₁ = ∑ sj : PackedSpinPath m₁,
      (((sj.1 : ℂ) + 1) / (thetaVal sj.2 : ℂ)) • ((stepMap sj.2)ᴴ * stepMap sj.2) :=
    (sum_stepMap_conjTranspose_mul m₁).symm
  calc J = I₂ * J * I₁ := by simp [I₁, I₂]
    _ = ∑ sj : PackedSpinPath m₁, ∑ sk : PackedSpinPath m₂,
          ((((sk.1 : ℂ) + 1) / (thetaVal sk.2 : ℂ)) * (((sj.1 : ℂ) + 1) / (thetaVal sj.2 : ℂ))) •
            ((stepMap sk.2)ᴴ * (stepMap sk.2 * J * (stepMap sj.2)ᴴ) * stepMap sj.2) := by
        rw [h1L, h1R, Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun sj _ ↦ ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun sk _ ↦ ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm (((sj.1 : ℂ) + 1) / (thetaVal sj.2 : ℂ))]
    _ = ∑ d₁ ∈ Finset.range (m₁ + 2), ∑ j : SpinPath m₁ d₁,
          ∑ d₂ ∈ Finset.range (m₂ + 2), ∑ k : SpinPath m₂ d₂,
            ((((d₂ : ℂ) + 1) / (thetaVal k : ℂ)) * (((d₁ : ℂ) + 1) / (thetaVal j : ℂ))) •
              ((stepMap k)ᴴ * (stepMap k * J * (stepMap j)ᴴ) * stepMap j) := by
        refine (sum_packedSpinPath m₁ _).trans ?_
        exact Finset.sum_congr rfl fun d₁ _ ↦
          Finset.sum_congr rfl fun j _ ↦ sum_packedSpinPath m₂ _
    _ = ∑ d₁ ∈ Finset.range (m₁ + 2), ∑ j : SpinPath m₁ d₁, ∑ k : SpinPath m₂ d₁,
          coeff ⟨d₁, j, k⟩ • bridgeOp ⟨d₁, j, k⟩ := by
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hd₁_lt : d₁ < m₂ + 2
        · rw [Finset.sum_eq_single d₁]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hμOf j k, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, symProj_mul_stepMap,
              smul_smul, bridgeOp_def]
          · intro d₂ _ hd₂
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [hblock_ne hd₂.symm j k, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hd₁_lt) hnot
        · have hempty : IsEmpty (SpinPath m₂ d₁) :=
            ⟨fun k ↦ hd₁_lt (Nat.lt_succ_of_le (spinPath_le k))⟩
          rw [Fintype.sum_empty]
          refine Finset.sum_eq_zero fun d₂ hd₂ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          have hd_ne : d₁ ≠ d₂ := fun h ↦ hd₁_lt (h ▸ Finset.mem_range.mp hd₂)
          rw [hblock_ne hd_ne j k, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    _ = ∑ p : BridgeIndex m₁ m₂, coeff p • bridgeOp p :=
        (sum_bridgeIndex m₁ m₂ fun p ↦ coeff p • bridgeOp p).symm

/-- **Completeness of Bridge States** (`Chapters/sufficient_cond.tex`, eq. , and
`Chapters/thetaNet.tex`, Remark B.5): every `SU(2)`-invariant `n`-qubit tensor `I` expands across
any `(m₁ + 1, m₂ + 1)` bipartition `(A, eA, eB)` in the `bridgeKetOfEquiv` basis. -/
theorem sum_bridgeCoeff_smul_bridgeKetOfEquiv {n m₁ m₂ : ℕ} (A : Finset (Fin n))
    (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) I) :
    I = ∑ p : BridgeIndex m₁ m₂, bridgeCoeff A eA eB I p • bridgeKetOfEquiv A eA eB p := by
  let rA := reindexFun eA
  let rB := reindexFun eB
  let UA := Matrix.piKronecker fun _ : A ↦ leviCivita
  have hUA' : UA * UAᴴ = 1 := piKronecker_leviCivita_mul_conjTranspose
  let K := bipartitionMatrix (d := fun _ ↦ 1) A I * UA
  let J : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ := K.submatrix rB.symm rA.symm
  have hJ_eq : ∀ g : SU2,
      (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * J =
        J * (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro g
    let GA := Matrix.piKronecker fun i : A ↦ siteMatrix stdSpinHalf g
    let GB := Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ siteMatrix stdSpinHalf g
    have hint := intertwinerOfTensor_isIntertwining hI A (U := fun _ ↦ leviCivita)
      (fun _ g' ↦ by rw [siteMatrix_stdSpinHalf]; exact su2_transpose_mul_leviCivita_mul g') g
    rw [intertwinerOfTensor_def, bipartitionOp_def, tensorAction_def, tensorAction_def] at hint
    simp only [← Matrix.toLpLin_mul, ← Matrix.mul_assoc] at hint
    have hK : GB * K = K * GA := by
      dsimp only [GB, GA, K, UA]
      rw [← Matrix.mul_assoc]
      exact (Matrix.toEuclideanLin.injective hint).symm
    have hsA : GA.submatrix rA.symm rA.symm =
        Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa only [GA, rA, reindexFun_symm, siteMatrix_stdSpinHalf] using
        piKronecker_submatrix_reindexFun eA.symm ↑g
    have hsB : GB.submatrix rB.symm rB.symm =
        Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa only [GB, rB, reindexFun_symm, siteMatrix_stdSpinHalf] using
        piKronecker_submatrix_reindexFun eB.symm ↑g
    calc (Matrix.piKronecker fun _ : Fin (m₂ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) * J
        = GB.submatrix rB.symm rB.symm * K.submatrix rB.symm rA.symm := by rw [hsB]
      _ = (GB * K).submatrix rB.symm rA.symm := Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = (K * GA).submatrix rB.symm rA.symm := by rw [hK]
      _ = K.submatrix rB.symm rA.symm * GA.submatrix rA.symm rA.symm :=
          (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
      _ = J * (Matrix.piKronecker fun _ : Fin (m₁ + 1) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [hsA]
  let c : BridgeIndex m₁ m₂ → ℂ := fun p ↦ ((bridgeOp p)ᴴ * J).trace / (thetaConcat p : ℂ)
  have hJ_sum : J = ∑ p : BridgeIndex m₁ m₂, c p • bridgeOp p :=
    bridgeOp_decomp_of_equivariant J hJ_eq
  have hK_eq : K = J.submatrix rB rA := by ext b a; simp [J]
  have hsub_sum : (∑ p : BridgeIndex m₁ m₂, c p • bridgeOp p).submatrix rB rA =
      ∑ p : BridgeIndex m₁ m₂, c p • (bridgeOp p).submatrix rB rA := by
    ext b a; simp [Matrix.sum_apply]
  have hBM : bipartitionMatrix (d := fun _ ↦ 1) A I =
      bipartitionMatrix (d := fun _ ↦ 1) A
        (∑ p : BridgeIndex m₁ m₂, c p • bridgeKetOfEquiv A eA eB p) := by
    have hBI : bipartitionMatrix (d := fun _ ↦ 1) A I = K * UAᴴ := by
      dsimp only [K]; rw [Matrix.mul_assoc, hUA', Matrix.mul_one]
    rw [hBI, hK_eq, hJ_sum, hsub_sum, Matrix.sum_mul, bipartitionMatrix_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.smul_mul, bipartitionMatrix_smul, bipartitionMatrix_bridgeKetOfEquiv]
    rfl
  have hI_eq : I = ∑ p : BridgeIndex m₁ m₂, c p • bridgeKetOfEquiv A eA eB p :=
    bipartitionOp_injective A (by rw [bipartitionOp_def, bipartitionOp_def, hBM])
  have hc_eq : ∀ p, bridgeCoeff A eA eB I p = c p := fun p ↦ by
    rw [hI_eq, bridgeCoeff_sum_smul]
  simpa only [hc_eq] using hI_eq

/-- Standard-bipartition completeness `I = ∑ p, stdBridgeCoeff I p • bridgeKet p`. -/
theorem sum_stdBridgeCoeff_smul_bridgeKet {m₁ m₂ : ℕ}
    {I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) :
    I = ∑ p : BridgeIndex m₁ m₂, stdBridgeCoeff I p • bridgeKet p :=
  sum_bridgeCoeff_smul_bridgeKetOfEquiv _ _ _ hI

end OrthogonalityAndCompleteness

/-! ### 3. Lemma B.6: Balanced bridge-state resolution of the identity -/

section IdentityDecomposition

/-- **Lemma B.6** (`Chapters/thetaNet.tex`, ), theta-network ratio form:
decomposition of the `(m + 1)`-qubit identity matrix into balanced bridge operators. -/
theorem sum_thetaNetwork_div_thetaConcat_bridgeOp (m : ℕ) :
    (∑ p : BridgeIndex m m, (thetaNetwork p.2.1 p.2.2 / (thetaConcat p : ℂ)) • bridgeOp p) = 1 := by
  have h1 := bridgeOp_decomp_of_equivariant
    (1 : Matrix (Fin (m + 1) → Fin 2) (Fin (m + 1) → Fin 2) ℂ)
    (fun g ↦ by rw [Matrix.mul_one, Matrix.one_mul])
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun ⟨d, j, k⟩ _ ↦ ?_
  rw [Matrix.mul_one, bridgeOp_conjTranspose, trace_bridgeOp]
  have hsym : thetaNetwork k j = thetaNetwork j k := by
    rw [thetaNetwork_same, thetaNetwork_same, trace_stepMap_mul_conjTranspose,
      trace_stepMap_mul_conjTranspose]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hsym]

/-- **Lemma B.6** (`Chapters/thetaNet.tex`, ), simplified diagonal form. -/
theorem sum_balanced_bridgeOp_eq_one (m : ℕ) :
    (∑ p : BridgeIndex m m,
      (if p.2.1 = p.2.2 then ((p.1 : ℂ) + 1) / (thetaVal p.2.1 : ℂ) else 0) • bridgeOp p) = 1 := by
  rw [← sum_thetaNetwork_div_thetaConcat_bridgeOp m]
  refine Finset.sum_congr rfl fun ⟨d, j, j'⟩ _ ↦ ?_
  rw [thetaNetwork_div_thetaConcat]

end IdentityDecomposition

/-! ### 4. Theorem 4.4 (Master Equation) and Corollary 4.5 (Maximal-Spin Coefficient) -/

section MasterEquation

private lemma bridgeExpansion_conjTranspose_mul {m₁ m₂ : ℕ} (c : BridgeIndex m₁ m₂ → ℂ) :
    (∑ q : BridgeIndex m₁ m₂, c q • bridgeOp q)ᴴ *
        (∑ p : BridgeIndex m₁ m₂, c p • bridgeOp p) =
      ∑ r : BridgeIndex m₁ m₁,
        ((∑ k : SpinPath m₂ r.1,
            c ⟨r.1, r.2.1, k⟩ * star (c ⟨r.1, r.2.2, k⟩) * (thetaVal k : ℂ)) /
          ((r.1 : ℂ) + 1)) • bridgeOp r := by
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul]
  rw [sum_bridgeIndex m₁ m₂, sum_bridgeIndex m₁ m₂, Matrix.sum_mul]
  have hcollapse : ∀ d₂ ∈ Finset.range (m₁ + 2),
      (∑ j' : SpinPath m₁ d₂, ∑ k₂ : SpinPath m₂ d₂,
          star (c ⟨d₂, j', k₂⟩) • (bridgeOp ⟨d₂, j', k₂⟩)ᴴ) *
        (∑ d₁ ∈ Finset.range (m₁ + 2), ∑ j : SpinPath m₁ d₁, ∑ k₁ : SpinPath m₂ d₁,
          c ⟨d₁, j, k₁⟩ • bridgeOp ⟨d₁, j, k₁⟩) =
      ∑ j : SpinPath m₁ d₂, ∑ j' : SpinPath m₁ d₂,
        ((∑ k : SpinPath m₂ d₂,
            c ⟨d₂, j, k⟩ * star (c ⟨d₂, j', k⟩) * (thetaVal k : ℂ)) /
          ((d₂ : ℂ) + 1)) • bridgeOp ⟨d₂, j, j'⟩ := by
    intro d₂ hd₂
    rw [Matrix.mul_sum, Finset.sum_eq_single d₂]
    · rw [Matrix.sum_mul]
      simp_rw [Matrix.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      simp_rw [Matrix.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ k₂ : SpinPath m₂ d₂,
          (∑ k₁ : SpinPath m₂ d₂,
              (star (c ⟨d₂, j', k₂⟩) • (bridgeOp ⟨d₂, j', k₂⟩)ᴴ) *
                (c ⟨d₂, j, k₁⟩ • bridgeOp ⟨d₂, j, k₁⟩)) =
          ((c ⟨d₂, j, k₂⟩ * star (c ⟨d₂, j', k₂⟩) * (thetaVal k₂ : ℂ)) / ((d₂ : ℂ) + 1)) •
            bridgeOp ⟨d₂, j, j'⟩ := by
        intro k₂
        rw [Fintype.sum_eq_single k₂]
        · rw [Matrix.smul_mul, Matrix.mul_smul, bridgeOp_conjTranspose_mul_same_spin]
          simp only [↓reduceIte, smul_smul]
          congr 1; ring
        · intro k₁ hk₁
          rw [Matrix.smul_mul, Matrix.mul_smul, bridgeOp_conjTranspose_mul_same_spin,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk₁, smul_zero, smul_zero]
      simp_rw [hinner, ← Finset.sum_smul, Finset.sum_div]
    · intro d₁ _ hd₁
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, bridgeOp_conjTranspose_mul_ne_spin hd₁,
        smul_zero, smul_zero]
    · intro hnot; exact absurd hd₂ hnot
  rw [Finset.sum_congr rfl hcollapse]
  exact (sum_bridgeIndex m₁ m₁ fun r ↦
    ((∑ k : SpinPath m₂ r.1,
        c ⟨r.1, r.2.1, k⟩ * star (c ⟨r.1, r.2.2, k⟩) * (thetaVal k : ℂ)) /
      ((r.1 : ℂ) + 1)) • bridgeOp r).symm

/-- Single-bipartition **Master Equation** equivalence (`Chapters/sufficient_cond.tex`, eq. (4.5),
and `Chapters/master_eq.tex`, lines 1–30): for an `SU(2)`-invariant `n`-qubit tensor `I` and a
bipartition `(A, eA, eB)`, `bipartitionOp A I` satisfies `(I_A)† I_A = l • 1` if and only if its
bridge coefficients satisfy the Master Equation for every `d` and `j, j' : SpinPath m₁ d`. -/
theorem bipartitionOp_adjoint_comp_eq_smul_iff_master {n m₁ m₂ : ℕ}
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) I)
    (A : Finset (Fin n)) (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A})
    (l : ℝ) :
    (bipartitionOp (d := fun _ ↦ 1) A I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ 1) A I =
        (l : ℂ) • LinearMap.id ↔
      ∀ (d : ℕ) (j j' : SpinPath m₁ d),
        ∑ k : SpinPath m₂ d,
          bridgeCoeff A eA eB I ⟨d, j, k⟩ *
            star (bridgeCoeff A eA eB I ⟨d, j', k⟩) * (thetaVal k : ℂ) =
          if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 := by
  let rA := reindexFun eA
  let rB := reindexFun eB
  let c := bridgeCoeff A eA eB I
  let M : Matrix (Fin (m₂ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ :=
    ∑ p : BridgeIndex m₁ m₂, c p • bridgeOp p
  have hJA : intertwinerOfTensor (d := fun _ ↦ 1) A (fun _ ↦ leviCivita) I =
      (M.submatrix rB rA).toEuclideanLin := by
    have hdecomp := sum_bridgeCoeff_smul_bridgeKetOfEquiv A eA eB hI
    have hBM : bipartitionMatrix (d := fun _ ↦ 1) A I *
          (Matrix.piKronecker fun _ : A ↦ leviCivita) =
        M.submatrix rB rA := by
      nth_rw 1 [hdecomp]
      rw [bipartitionMatrix_sum, Matrix.sum_mul]
      simp_rw [bipartitionMatrix_smul, bipartitionMatrix_bridgeKetOfEquiv, Matrix.smul_mul,
        Matrix.mul_assoc, piKronecker_leviCivita_conjTranspose_mul, Matrix.mul_one]
      ext b a
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, rA, rB,
        coe_reindexFun, c]
    rw [intertwinerOfTensor_def, bipartitionOp_def, ← Matrix.toLpLin_mul, hBM]
  have hadj_iff : (bipartitionOp (d := fun _ ↦ 1) A I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) A I = (l : ℂ) • LinearMap.id ↔
      Mᴴ * M = (l : ℂ) • 1 := by
    rw [← intertwinerOfTensor_adjoint_comp_eq_iff (d := fun _ ↦ 1) A
      (U := fun _ ↦ leviCivita) (fun _ ↦ leviCivita_conjTranspose_mul)
      (fun _ ↦ leviCivita_mul_conjTranspose) I (l : ℂ),
      hJA, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    have hsub1 : ((l : ℂ) • (1 : Matrix (Fin (m₁ + 1) → Fin 2) _ ℂ)).submatrix rA rA =
        (l : ℂ) • (1 : Matrix (A → Fin 2) (A → Fin 2) ℂ) := by
      ext a₁ a₂; simp [Matrix.one_apply, rA.injective.eq_iff]
    have h1 : ((l : ℂ) • (LinearMap.id : EuclideanSpace ℂ (A → Fin 2) →ₗ[ℂ] _)) =
        (((l : ℂ) • (1 : Matrix (Fin (m₁ + 1) → Fin 2) _ ℂ)).submatrix rA rA).toEuclideanLin := by
      rw [hsub1, map_smul, Matrix.toLpLin_one]
    rw [h1, Matrix.toEuclideanLin.injective.eq_iff]
    exact ⟨fun h ↦ by ext x y; simpa using congr_fun₂ h (rA.symm x) (rA.symm y),
      fun h ↦ by rw [h]⟩
  rw [hadj_iff]
  have hRHS : (l : ℂ) • (1 : Matrix (Fin (m₁ + 1) → Fin 2) (Fin (m₁ + 1) → Fin 2) ℂ) =
      ∑ r : BridgeIndex m₁ m₁,
        (if r.2.1 = r.2.2 then (l : ℂ) * (((r.1 : ℂ) + 1) / (thetaVal r.2.1 : ℂ)) else 0) •
          bridgeOp r := by
    rw [← sum_balanced_bridgeOp_eq_one m₁, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul]; split_ifs <;> ring_nf
  have hLHS : Mᴴ * M = ∑ r : BridgeIndex m₁ m₁,
      ((∑ k : SpinPath m₂ r.1,
          c ⟨r.1, r.2.1, k⟩ * star (c ⟨r.1, r.2.2, k⟩) * (thetaVal k : ℂ)) /
        ((r.1 : ℂ) + 1)) • bridgeOp r :=
    bridgeExpansion_conjTranspose_mul c
  rw [hLHS, hRHS]
  constructor
  · intro h d j j'
    have hr := Fintype.linearIndependent_iffₛ.mp (linearIndependent_bridgeOp m₁ m₁) _ _ h ⟨d, j, j'⟩
    dsimp only at hr
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have hmul := congrArg (· * ((d : ℂ) + 1)) hr
    rw [div_mul_cancel₀ _ hd1] at hmul
    refine hmul.trans ?_
    split_ifs with hjj
    · rw [sq]; ring
    · ring
  · intro h
    refine Finset.sum_congr rfl fun ⟨d, j, j'⟩ _ ↦ congrArg (· • bridgeOp ⟨d, j, j'⟩) ?_
    dsimp only
    rw [h d j j']
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    split_ifs with hjj
    · field_simp [hd1, thetaVal_ne_zero j]
    · simp

/-- Standard-bipartition specialization of `bipartitionOp_adjoint_comp_eq_smul_iff_master`. -/
theorem stdBipartitionOp_adjoint_comp_eq_smul_iff_master {m₁ m₂ : ℕ}
    {I : EuclideanSpace ℂ (Fin ((m₁ + 1) + (m₂ + 1)) → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) (l : ℝ) :
    (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet m₁ m₂) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet m₁ m₂) I = (l : ℂ) • LinearMap.id ↔
      ∀ (d : ℕ) (j j' : SpinPath m₁ d),
        ∑ k : SpinPath m₂ d,
          stdBridgeCoeff I ⟨d, j, k⟩ * star (stdBridgeCoeff I ⟨d, j', k⟩) * (thetaVal k : ℂ) =
          if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 :=
  bipartitionOp_adjoint_comp_eq_smul_iff_master hI
    (stdLeftSet m₁ m₂) (stdLeftEquiv m₁ m₂) (stdRightEquiv m₁ m₂) l

/-- Across the empty subset `∅`, `(bipartitionOp ∅ I).adjoint ∘ₗ bipartitionOp ∅ I` automatically
equals `(‖I‖ ^ 2 : ℂ) • id`. -/
theorem bipartitionOp_empty_adjoint_comp {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    (bipartitionOp (∅ : Finset (Fin n)) I).adjoint ∘ₗ bipartitionOp (∅ : Finset (Fin n)) I =
      ((‖I‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [bipartitionOp_adjoint_comp_eq_smul_iff]
  ext a₁ a₂
  have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
  subst ha
  have htr : ((bipartitionMatrix (∅ : Finset (Fin n)) I)ᴴ *
      bipartitionMatrix (∅ : Finset (Fin n)) I) a₁ a₁ =
      ((bipartitionMatrix (∅ : Finset (Fin n)) I)ᴴ *
        bipartitionMatrix (∅ : Finset (Fin n)) I).trace := by
    rw [Matrix.trace, Fintype.sum_subsingleton _ a₁]; rfl
  rw [htr, ← inner_eq_trace_bipartitionMatrix, inner_self_eq_norm_sq_to_K, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  norm_cast

/-- **Theorem 4.4** (`Chapters/sufficient_cond.tex`, ): an `SU(2)`-invariant
`n`-qubit tensor `I` is perfect if and only if for every nonempty bipartition `A` with
`2 * A.card ≤ n` and index bijections `(eA, eB)`, there exists `l : ℝ` such that the bridge
coefficients `bridgeCoeff A eA eB I` satisfy the Master Equation (4.5). -/
theorem isPerfectTensor_iff_master_equation {n : ℕ}
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) I) :
    IsPerfectTensor I ↔
      ∀ (A : Finset (Fin n)), A.Nonempty → 2 * A.card ≤ n →
        ∀ {m₁ m₂ : ℕ} (eA : Fin (m₁ + 1) ≃ A) (eB : Fin (m₂ + 1) ≃ {i : Fin n // i ∉ A}),
          ∃ l : ℝ, ∀ (d : ℕ) (j j' : SpinPath m₁ d),
            ∑ k : SpinPath m₂ d,
              bridgeCoeff A eA eB I ⟨d, j, k⟩ *
                star (bridgeCoeff A eA eB I ⟨d, j', k⟩) * (thetaVal k : ℂ) =
              if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 := by
  rw [isPerfectTensor_iff]
  constructor
  · intro hperf A _ hA m₁ m₂ eA eB
    obtain ⟨l, hl⟩ := hperf A hA
    exact ⟨l, (bipartitionOp_adjoint_comp_eq_smul_iff_master hI A eA eB l).mp hl⟩
  · intro hmaster A hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨‖I‖ ^ 2, bipartitionOp_empty_adjoint_comp I⟩
    · have hAc : A.card < n := by
        have hpos : 0 < A.card := Finset.Nonempty.card_pos hAne
        omega
      obtain ⟨l, hl⟩ := hmaster A hAne hA (finsetLeftEquiv A hAne) (finsetRightEquiv A hAc)
      exact ⟨l, (bipartitionOp_adjoint_comp_eq_smul_iff_master hI A
        (finsetLeftEquiv A hAne) (finsetRightEquiv A hAc) l).mpr hl⟩

/-- Canonical-ordering form of **Theorem 4.4**, testing a single increasing
ordering `(finsetLeftEquiv, finsetRightEquiv)` per nonempty bipartition `A` with `2 * A.card ≤ n`.
-/
theorem isPerfectTensor_iff_canonical_master_equation {n : ℕ}
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) I) :
    IsPerfectTensor I ↔
      ∀ (A : Finset (Fin n)) (hAne : A.Nonempty) (hA : 2 * A.card ≤ n),
        ∃ l : ℝ, ∀ (d : ℕ) (j j' : SpinPath (A.card - 1) d),
          ∑ k : SpinPath (n - A.card - 1) d,
            bridgeCoeff A (finsetLeftEquiv A hAne)
                (finsetRightEquiv A (by have := Finset.Nonempty.card_pos hAne; omega)) I
                ⟨d, j, k⟩ *
              star (bridgeCoeff A (finsetLeftEquiv A hAne)
                (finsetRightEquiv A (by have := Finset.Nonempty.card_pos hAne; omega)) I
                ⟨d, j', k⟩) *
              (thetaVal k : ℂ) =
            if j = j' then (l : ℂ) * (((d : ℂ) + 1) ^ 2 / (thetaVal j : ℂ)) else 0 := by
  rw [isPerfectTensor_iff]
  constructor
  · intro hperf A hAne hA
    obtain ⟨l, hl⟩ := hperf A hA
    exact ⟨l, (bipartitionOp_adjoint_comp_eq_smul_iff_master hI A (finsetLeftEquiv A hAne)
      (finsetRightEquiv A (by have := Finset.Nonempty.card_pos hAne; omega)) l).mp hl⟩
  · intro hmaster A hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨‖I‖ ^ 2, bipartitionOp_empty_adjoint_comp I⟩
    · obtain ⟨l, hl⟩ := hmaster A hAne hA
      exact ⟨l, (bipartitionOp_adjoint_comp_eq_smul_iff_master hI A (finsetLeftEquiv A hAne)
        (finsetRightEquiv A (by have := Finset.Nonempty.card_pos hAne; omega)) l).mpr hl⟩

/-- **Corollary 4.5** (`Chapters/sufficient_cond.tex`, ): for any balanced
bipartition `(A, eA, eB)` of an `SU(2)`-invariant `2(m + 1)`-qubit tensor `I` satisfying
`(I_A)† I_A = l • 1`, the maximal-spin bridge coefficient satisfies
`‖bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩‖ ^ 2 = l`. -/
theorem norm_sq_bridgeCoeff_maxSpinPath {n m : ℕ}
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ stdSpinHalf) I)
    (A : Finset (Fin n)) (eA : Fin (m + 1) ≃ A) (eB : Fin (m + 1) ≃ {i : Fin n // i ∉ A})
    {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) A I).adjoint ∘ₗ bipartitionOp (d := fun _ ↦ 1) A I =
      (l : ℂ) • LinearMap.id) :
    ‖bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩‖ ^ 2 = l := by
  have hmaster := (bipartitionOp_adjoint_comp_eq_smul_iff_master hI A eA eB l).mp hl
    (m + 1) (maxSpinPath m) (maxSpinPath m)
  rw [Fintype.sum_unique, Unique.default_eq (maxSpinPath m)] at hmaster
  simp only [↓reduceIte, thetaVal_maxSpinPath] at hmaster
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hnum : (((m + 1 : ℕ) : ℂ) + 1) = (m : ℂ) + 2 := by push_cast; ring
  rw [hnum] at hmaster
  have hc : bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩ *
      star (bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩) = (l : ℂ) := by
    apply mul_right_cancel₀ (show (((m : ℝ) + 2 : ℝ) : ℂ) ≠ 0 from by push_cast; exact hm2)
    rw [hmaster]
    push_cast
    field_simp [hm2]
  have hnorm : ((‖bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩‖ ^ 2 : ℝ) : ℂ) =
      bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩ *
        star (bridgeCoeff A eA eB I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩) := by
    rw [RCLike.star_def, mul_comm, RCLike.conj_mul]; norm_cast
  exact Complex.ofReal_injective (hnorm.trans hc)

/-- Standard-bipartition specialization of **Corollary 4.5**. -/
theorem norm_sq_stdBridgeCoeff_maxSpinPath {m : ℕ}
    {I : EuclideanSpace ℂ (Fin ((m + 1) + (m + 1)) → Fin 2)}
    (hI : IsInvariantTensor (fun _ ↦ stdSpinHalf) I) {l : ℝ}
    (hl : (bipartitionOp (d := fun _ ↦ 1) (stdLeftSet m m) I).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ 1) (stdLeftSet m m) I = (l : ℂ) • LinearMap.id) :
    ‖stdBridgeCoeff I ⟨m + 1, maxSpinPath m, maxSpinPath m⟩‖ ^ 2 = l :=
  norm_sq_bridgeCoeff_maxSpinPath hI (stdLeftSet m m) (stdLeftEquiv m m) (stdRightEquiv m m) hl

end MasterEquation

/-! ### 5. Remark B.7: Admissible intermediate couplings for 5-valent spin-1 tensors -/

section FiveValentSpinOne

/-- Admissible intermediate integer-spin pairs `(j, k) ∈ {0, 1, 2} × {0, 1, 2}` for a 5-valent
spin-`1` (`d = 2`) `SU(2)`-invariant bridge coupling (`Chapters/master_eq.tex`, Remark B.7). -/
def fiveValentSpinOnePairs : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p ↦
    IsClebschGordanTriple 2 2 (2 * p.1.val) ∧
    IsClebschGordanTriple (2 * p.1.val) 2 (2 * p.2.val) ∧
    IsClebschGordanTriple (2 * p.2.val) 2 2

/-- Definitional expansion of `fiveValentSpinOnePairs`. -/
theorem fiveValentSpinOnePairs_def :
    fiveValentSpinOnePairs = Finset.univ.filter fun p ↦
      IsClebschGordanTriple 2 2 (2 * p.1.val) ∧
      IsClebschGordanTriple (2 * p.1.val) 2 (2 * p.2.val) ∧
      IsClebschGordanTriple (2 * p.2.val) 2 2 := by rfl

@[simp, grind =]
theorem mem_fiveValentSpinOnePairs_iff (p : Fin 3 × Fin 3) :
    p ∈ fiveValentSpinOnePairs ↔
      IsClebschGordanTriple 2 2 (2 * p.1.val) ∧
      IsClebschGordanTriple (2 * p.1.val) 2 (2 * p.2.val) ∧
      IsClebschGordanTriple (2 * p.2.val) 2 2 := by
  simp [fiveValentSpinOnePairs_def]

/-- Counterexample to `(j, k) = (0, 2)` in Remark B.7 (`Chapters/master_eq.tex`, eq. (B.20)):
spin `0` and spin `1` cannot couple to spin `2` (`¬ IsClebschGordanTriple 0 2 4`). -/
theorem not_mem_fiveValentSpinOnePairs_zero_two :
    ((0 : Fin 3), (2 : Fin 3)) ∉ fiveValentSpinOnePairs := by
  decide

/-- Explicit enumeration of `fiveValentSpinOnePairs`: the valid intermediate spin pairs are
`{(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}`. -/
theorem fiveValentSpinOnePairs_eq :
    fiveValentSpinOnePairs = {(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} := by
  decide

/-- The number of admissible intermediate spin pairs for a 5-valent spin-`1` bridge coupling is `6`
(correcting the illustrative count of `7` in Remark B.7 of `arXiv:2210.02483v2`). -/
@[simp]
theorem card_fiveValentSpinOnePairs : fiveValentSpinOnePairs.card = 6 := by
  decide

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → SU2 → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) (haarProb SU2)) :
    (∫ g : SU2, (∑ i ∈ s, f i g) ∂haarProb SU2) =
      ∑ i ∈ s, ∫ g : SU2, f i g ∂haarProb SU2 := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, MeasureTheory.Integrable (f i) (haarProb SU2)) →
      (MeasureTheory.Integrable (fun g ↦ ∑ i ∈ t, f i g) (haarProb SU2) ∧
        (∫ g : SU2, (∑ i ∈ t, f i g) ∂haarProb SU2) =
          ∑ i ∈ t, ∫ g : SU2, f i g ∂haarProb SU2) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha ih =>
      intro ht
      have hta : MeasureTheory.Integrable (f a) (haarProb SU2) :=
        ht a (Finset.mem_insert_self a t)
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hins : ∀ g : SU2, (∑ i ∈ insert a t, f i g) = f a g + ∑ i ∈ t, f i g :=
        fun g ↦ Finset.sum_insert ha
      simp_rw [hins]
      exact ⟨hta.add hsum_int,
        (MeasureTheory.integral_add hta hsum_int).trans
          (by rw [hsum_eq, Finset.sum_insert ha])⟩
  exact (hint_sum s hf).2

/-- Character-theoretic confirmation on `TauCeti.SU2`: the Haar integral of
`((symPower 2).character g) ^ 5` equals `6`, matching `card_fiveValentSpinOnePairs`. -/
theorem integral_character_symPower_two_pow_five :
    ∫ g : SU2, ((symPower 2).character g) ^ 5 ∂haarProb SU2 = 6 := by
  have hsq : ∀ g : SU2, ((symPower 2).character g) ^ 2 =
      ∑ j : Fin 3, (symPower (2 * j.val)).character g := fun g ↦ by
    rw [sq, character_symPower_mul 2 2 g]
    simp only [Nat.min_self, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have hexp : ∀ g : SU2, ((symPower 2).character g) ^ 5 =
      ∑ p : Fin 3 × Fin 3,
        (symPower (2 * p.1.val)).character g * (symPower (2 * p.2.val)).character g *
          (symPower 2).character g := fun g ↦ by
    calc ((symPower 2).character g) ^ 5
        = ((symPower 2).character g) ^ 2 * ((symPower 2).character g) ^ 2 *
            (symPower 2).character g := by ring
      _ = _ := by
        rw [hsq g, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Fintype.sum_prod_type]
  have hc (k : ℕ) : Continuous fun g : SU2 ↦ (symPower k).character g := by
    have hfun : (fun g : SU2 ↦ (symPower k).character g) = ⇑(symPowerCharacter k) :=
      funext fun g ↦ (symPowerCharacter_apply k g).symm
    rw [hfun]
    exact (symPowerCharacter k).continuous
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), MeasureTheory.Integrable
      (fun g : SU2 ↦ (symPower (2 * p.1.val)).character g *
        (symPower (2 * p.2.val)).character g * (symPower 2).character g) (haarProb SU2) :=
    fun p _ ↦ (((hc _).mul (hc _)).mul (hc 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcongr : (∫ g : SU2, ((symPower 2).character g) ^ 5 ∂haarProb SU2) =
      ∫ g : SU2, (∑ p : Fin 3 × Fin 3,
        (symPower (2 * p.1.val)).character g * (symPower (2 * p.2.val)).character g *
          (symPower 2).character g) ∂haarProb SU2 :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexp)
  rw [hcongr, integral_finset_sum_complex _ _ hint]
  have hsum : (∑ p : Fin 3 × Fin 3,
      ∫ g : SU2, (symPower (2 * p.1.val)).character g *
        (symPower (2 * p.2.val)).character g * (symPower 2).character g ∂haarProb SU2) =
      ∑ p : Fin 3 × Fin 3,
        if IsClebschGordanTriple (2 * p.1.val) (2 * p.2.val) 2 then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ integral_character_symPower_mul_mul _ _ _
  rw [hsum]
  have hval : (∑ p : Fin 3 × Fin 3,
      if IsClebschGordanTriple (2 * p.1.val) (2 * p.2.val) 2 then (1 : ℕ) else 0) = 6 := by
    decide
  exact_mod_cast hval

end FiveValentSpinOne

end Papers.arxiv_2210_02483
