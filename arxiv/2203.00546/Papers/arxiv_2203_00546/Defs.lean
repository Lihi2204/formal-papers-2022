module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin
   Wang, "Optimal quantum dataset for learning a unitary transformation", arXiv:2203.00546,
   https://arxiv.org/abs/2203.00546, DOI: https://doi.org/10.1103/PhysRevApplied.19.034017.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Core definitions for unitary learning with quantum datasets

This module formalizes the foundational definitions of Section II.A of Yu, Zhao, Zhao, and Wang,
*Optimal quantum dataset for learning a unitary transformation* (`arXiv:2203.00546`):

* `QubitBasis n`: computational basis `Fin n → Bool` for an `n`-qubit system of dimension `2 ^ n`.
* `loss`: squared trace distance `(Cslib.Quantum.traceDistance ρ σ) ^ 2` between quantum states
  (Section II.A, Eq. (1) prose convention; see `Papers/arxiv_2203_00546/README.md` for the factor of
  `1 / 2` between trace distance and trace norm).
* `empiricalRisk` and `PerfectTraining`: empirical risk on a training dataset
  `{(ρ_j, U ρ_j U†)}_{j=1}^t` (Eq. (2)) and exact zero-loss matching.
* `quantumRisk`: squared trace distance averaged over the uniform (Haar) measure on pure states
  (Eq. (3)).
* `IsSufficientDataset`: sufficiency of a training dataset under perfect training, together with
  its equivalence to unitary distinguishing up to global phase (Remark 1).
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Cslib.Quantum TauCeti.Probability
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2203_00546

/-- Computational basis index type for an `n`-qubit Hilbert space of dimension `2 ^ n`. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- The `n`-qubit computational basis has cardinality `2 ^ n`. -/
theorem card_qubitBasis (n : ℕ) : Fintype.card (QubitBasis n) = 2 ^ n := by
  simp [QubitBasis]

/-- Unitary action of `U ∈ U(ι)` on a state vector `ψ ∈ EuclideanSpace ℂ ι`. -/
def applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (U : Matrix ι ι ℂ).toEuclideanLin ψ

/-- Conjugation action `ρ ↦ U ρ U†` of a unitary matrix on a density matrix. -/
def conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ

/-- Squared trace-distance loss `ℓ(ρ, σ) = T(ρ, σ)²`, where `T(ρ, σ) = (1 / 2) ‖ρ - σ‖₁` is the
trace distance `Cslib.Quantum.traceDistance`. -/
def loss {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (traceDistance ρ σ) ^ 2

/-- Quantum empirical risk `R̂_U(V) = (1 / t) ∑ j, ℓ(U ρ_j U†, V ρ_j V†)` on a dataset of size
`t` (Eq. (2)). -/
def empiricalRisk {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) : ℝ :=
  ((t : ℝ)⁻¹) * ∑ j : Fin t, loss (conjUnitary U (ρ j)) (conjUnitary V (ρ j))

/-- Perfect training on a dataset `{ρ_j}`: the model `V` reproduces `U ρ_j U†` on every training
state `ρ_j`. -/
def PerfectTraining {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) : Prop :=
  ∀ j : Fin t, conjUnitary U (ρ j) = conjUnitary V (ρ j)

/-- Quantum risk `R_U(V)` defined as the squared trace distance between `U |ψ⟩⟨ψ| U†` and
`V |ψ⟩⟨ψ| V†`, averaged over all pure states under the uniform measure on the unit sphere
(Eq. (3)). -/
def quantumRisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : unitaryGroup ι ℂ) : ℝ :=
  ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
    loss (conjUnitary U (pureState ψ.val)) (conjUnitary V (pureState ψ.val))
    ∂uniformSphereMeasure (EuclideanSpace ℂ ι)

/-- Two unitaries agree up to a global phase `e^{iθ}`. -/
def EqUpToPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : unitaryGroup ι ℂ) : Prop :=
  ∃ θ : ℝ, (V : Matrix ι ι ℂ) = Complex.exp (θ * Complex.I) • (U : Matrix ι ι ℂ)

/-- A training dataset `{ρ_j}` is sufficient for unitary learning if every pair of unitaries with
perfect training has zero quantum risk (Section II.A). -/
def IsSufficientDataset {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (ρ : Fin t → Matrix ι ι ℂ) : Prop :=
  ∀ U V : unitaryGroup ι ℂ, PerfectTraining U V ρ → quantumRisk U V = 0

/-- A set of quantum states distinguishes any two unitaries up to a global phase (Remark 1). -/
def DistinguishesUnitaries {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (ρ : Fin t → Matrix ι ι ℂ) : Prop :=
  ∀ W : unitaryGroup ι ℂ, (∀ j : Fin t, conjUnitary W (ρ j) = ρ j) →
    EqUpToPhase (1 : unitaryGroup ι ℂ) W

section BasicAPI

variable {ι : Type*} [Fintype ι]

/-- Every unit complex number is of the form `e^{i θ}` for some real `θ`. -/
theorem exists_exp_mul_I_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ θ : ℝ, c = Complex.exp (θ * Complex.I) := by
  refine ⟨c.arg, ?_⟩
  simpa [hc] using (Complex.norm_mul_exp_arg_mul_I c).symm

section DecidableAPI

variable [DecidableEq ι]

/-- Characterization of `applyUnitary` via `Matrix.toEuclideanLin`. -/
theorem applyUnitary_eq_toEuclideanLin (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyUnitary U ψ = (U : Matrix ι ι ℂ).toEuclideanLin ψ := by
  rw [applyUnitary]

/-- Characterization of `conjUnitary`. -/
theorem conjUnitary_eq (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    conjUnitary U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by
  rw [conjUnitary]

/-- Characterization of `loss` as squared `Cslib.Quantum.traceDistance`. -/
theorem loss_eq_traceDistance_sq (ρ σ : Matrix ι ι ℂ) :
    loss ρ σ = (traceDistance ρ σ) ^ 2 := by
  rw [loss]

/-- Characterization of `empiricalRisk`. -/
theorem empiricalRisk_eq {t : ℕ} (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) :
    empiricalRisk U V ρ =
      ((t : ℝ)⁻¹) * ∑ j : Fin t, loss (conjUnitary U (ρ j)) (conjUnitary V (ρ j)) := by
  rw [empiricalRisk]

/-- Characterization of `PerfectTraining`. -/
theorem perfectTraining_iff {t : ℕ} (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) :
    PerfectTraining U V ρ ↔ ∀ j : Fin t, conjUnitary U (ρ j) = conjUnitary V (ρ j) := by
  rw [PerfectTraining]

/-- Characterization of `quantumRisk` as an integral over the unit sphere. -/
theorem quantumRisk_eq_integral (U V : unitaryGroup ι ℂ) :
    quantumRisk U V =
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        loss (conjUnitary U (pureState ψ.val)) (conjUnitary V (pureState ψ.val))
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) := by
  rw [quantumRisk]

/-- Characterization of `EqUpToPhase`. -/
theorem eqUpToPhase_iff (U V : unitaryGroup ι ℂ) :
    EqUpToPhase U V ↔
      ∃ θ : ℝ, (V : Matrix ι ι ℂ) = Complex.exp (θ * Complex.I) • (U : Matrix ι ι ℂ) := by
  rw [EqUpToPhase]

/-- Characterization of `IsSufficientDataset`. -/
theorem isSufficientDataset_iff {t : ℕ} (ρ : Fin t → Matrix ι ι ℂ) :
    IsSufficientDataset ρ ↔
      ∀ U V : unitaryGroup ι ℂ, PerfectTraining U V ρ → quantumRisk U V = 0 := by
  rw [IsSufficientDataset]

/-- Characterization of `DistinguishesUnitaries`. -/
theorem distinguishesUnitaries_iff {t : ℕ} (ρ : Fin t → Matrix ι ι ℂ) :
    DistinguishesUnitaries ρ ↔
      ∀ W : unitaryGroup ι ℂ, (∀ j : Fin t, conjUnitary W (ρ j) = ρ j) →
        EqUpToPhase (1 : unitaryGroup ι ℂ) W := by
  rw [DistinguishesUnitaries]

/-- Basic entry formula for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_ofLp (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A.toEuclideanLin ψ).ofLp = A *ᵥ ψ.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, mulVec, dotProduct]

/-- Action of a pure-state projector `|u⟩⟨u|` on a vector `v`. -/
theorem pureState_toEuclideanLin (u v : EuclideanSpace ℂ ι) :
    (pureState u).toEuclideanLin v = inner ℂ u v • u := by
  ext i
  rw [toEuclideanLin_ofLp]
  simp only [mulVec, dotProduct, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Pi.star_apply, RCLike.star_def, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Basic entry formula for `applyUnitary`. -/
@[simp]
theorem applyUnitary_ofLp (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (applyUnitary U ψ).ofLp = (U : Matrix ι ι ℂ) *ᵥ ψ.ofLp := by
  rw [applyUnitary, toEuclideanLin_ofLp]

/-- Applying a unitary preserves inner products. -/
@[simp]
theorem inner_applyUnitary (U : unitaryGroup ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (applyUnitary U ψ) (applyUnitary U φ) = inner ℂ ψ φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    applyUnitary_ofLp, applyUnitary_ofLp]
  have hmul : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp U.2
  rw [dotProduct_comm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hmul, vecMul_one,
    dotProduct_comm]

/-- Applying a unitary preserves vector norms. -/
@[simp]
theorem norm_applyUnitary (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyUnitary U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h := congrArg Complex.re (inner_applyUnitary U ψ ψ)
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using h
  nlinarith [norm_nonneg (applyUnitary U ψ), norm_nonneg ψ]

/-- Unitary action is multiplicative. -/
@[simp]
theorem applyUnitary_mul (U V : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyUnitary (U * V) ψ = applyUnitary U (applyUnitary V ψ) := by
  ext i
  simp [applyUnitary_ofLp, mulVec_mulVec]

/-- The identity unitary acts as the identity on vectors. -/
@[simp]
theorem applyUnitary_one (ψ : EuclideanSpace ℂ ι) :
    applyUnitary (1 : unitaryGroup ι ℂ) ψ = ψ := by
  ext i
  simp [applyUnitary_ofLp]

/-- Adjoint relation for `applyUnitary`. -/
theorem inner_applyUnitary_left (U : unitaryGroup ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (applyUnitary U ψ) φ = inner ℂ ψ (applyUnitary U⁻¹ φ) := by
  rw [← inner_applyUnitary U ψ (applyUnitary U⁻¹ φ), ← applyUnitary_mul, mul_inv_cancel,
    applyUnitary_one]

/-- Unitary conjugation of a pure state equals the pure state of the transformed vector. -/
@[simp]
theorem conjUnitary_pureState (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    conjUnitary U (pureState ψ) = pureState (applyUnitary U ψ) := by
  ext i j
  rw [conjUnitary, pureState_apply, applyUnitary_ofLp, Matrix.mul_apply]
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Unitary conjugation is multiplicative. -/
@[simp]
theorem conjUnitary_mul (U V : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    conjUnitary (U * V) ρ = conjUnitary U (conjUnitary V ρ) := by
  simp only [conjUnitary, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by the identity unitary fixes every matrix. -/
@[simp]
theorem conjUnitary_one (ρ : Matrix ι ι ℂ) :
    conjUnitary (1 : unitaryGroup ι ℂ) ρ = ρ := by
  simp [conjUnitary]

/-- Matching `U ρ U† = V ρ V†` is equivalent to `(U† V) ρ (U† V)† = ρ`. -/
theorem conjUnitary_eq_iff_inv_mul (U V : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    conjUnitary U ρ = conjUnitary V ρ ↔ conjUnitary (U⁻¹ * V) ρ = ρ := by
  constructor
  · intro h
    calc conjUnitary (U⁻¹ * V) ρ
        = conjUnitary U⁻¹ (conjUnitary V ρ) := conjUnitary_mul U⁻¹ V ρ
      _ = conjUnitary U⁻¹ (conjUnitary U ρ) := by rw [h]
      _ = conjUnitary (U⁻¹ * U) ρ := (conjUnitary_mul U⁻¹ U ρ).symm
      _ = ρ := by rw [inv_mul_cancel, conjUnitary_one]
  · intro h
    calc conjUnitary U ρ
        = conjUnitary U (conjUnitary (U⁻¹ * V) ρ) := by rw [h]
      _ = conjUnitary (U * (U⁻¹ * V)) ρ := (conjUnitary_mul U (U⁻¹ * V) ρ).symm
      _ = conjUnitary V ρ := by rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Unitary invariance `W ρ W† = ρ` is equivalent to commutation `W ρ = ρ W`. -/
theorem conjUnitary_eq_self_iff_comm (W : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    conjUnitary W ρ = ρ ↔ (W : Matrix ι ι ℂ) * ρ = ρ * (W : Matrix ι ι ℂ) := by
  have h1 : (W : Matrix ι ι ℂ)ᴴ * (W : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp W.2
  have h2 : (W : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp W.2
  constructor
  · intro h
    calc (W : Matrix ι ι ℂ) * ρ
        = (W : Matrix ι ι ℂ) * ρ * ((W : Matrix ι ι ℂ)ᴴ * (W : Matrix ι ι ℂ)) := by
            rw [h1, Matrix.mul_one]
      _ = ((W : Matrix ι ι ℂ) * ρ * (W : Matrix ι ι ℂ)ᴴ) * (W : Matrix ι ι ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ * (W : Matrix ι ι ℂ) := by rw [← conjUnitary, h]
  · intro h
    rw [conjUnitary, h, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The squared trace-distance loss is nonnegative. -/
theorem loss_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ loss ρ σ := sq_nonneg _

/-- The loss vanishes if and only if the two matrices are equal. -/
theorem loss_eq_zero_iff (ρ σ : Matrix ι ι ℂ) : loss ρ σ = 0 ↔ ρ = σ := by
  rw [loss, sq_eq_zero_iff, traceDistance_eq_zero_iff]

/-- The loss is invariant under unitary conjugation. -/
theorem loss_conjUnitary (U : unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    loss (conjUnitary U ρ) (conjUnitary U σ) = loss ρ σ := by
  rw [loss, loss, conjUnitary, conjUnitary, traceDistance_conj_unitary U.2]

/-- The empirical risk is nonnegative. -/
theorem empiricalRisk_nonneg {t : ℕ} (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) :
    0 ≤ empiricalRisk U V ρ := by
  unfold empiricalRisk
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))
    (Finset.sum_nonneg fun j _ ↦ loss_nonneg _ _)

/-- For a nonempty dataset (`0 < t`), zero empirical risk is equivalent to perfect training. -/
theorem empiricalRisk_eq_zero_iff {t : ℕ} (ht : 0 < t)
    (U V : unitaryGroup ι ℂ) (ρ : Fin t → Matrix ι ι ℂ) :
    empiricalRisk U V ρ = 0 ↔ PerfectTraining U V ρ := by
  unfold empiricalRisk PerfectTraining
  have ht_pos : (0 : ℝ) < (t : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ht)
  rw [mul_eq_zero, or_iff_right (ne_of_gt ht_pos),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ loss_nonneg _ _)]
  simp only [Finset.mem_univ, forall_true_left, loss_eq_zero_iff]

/-- Exact trace norm of the difference of two pure states:
`‖|φ₁⟩⟨φ₁| - |φ₂⟩⟨φ₂|‖₁ = 2 √(1 - |⟨φ₁, φ₂⟩|²)`. -/
theorem traceNorm_pureState_sub {φ₁ φ₂ : EuclideanSpace ℂ ι}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    (pureState φ₁ - pureState φ₂).traceNorm =
      2 * Real.sqrt (1 - ‖inner ℂ φ₁ φ₂‖ ^ 2) := by
  set A : Matrix ι ι ℂ := pureState φ₁ - pureState φ₂
  set c : ℂ := inner ℂ φ₁ φ₂
  set s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hc_le : ‖c‖ ≤ 1 := by
    simpa [c, h₁, h₂] using norm_inner_le_norm φ₁ φ₂
  have h1c : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h1c
  have hA_herm : A.IsHermitian :=
    (posSemidef_pureState φ₁).isHermitian.sub (posSemidef_pureState φ₂).isHermitian
  have h21 : inner ℂ φ₂ φ₁ = star c := (inner_conj_symm φ₂ φ₁).symm
  have hcc' : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    change c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hcc']
  by_cases hs0 : s = 0
  · have hc1 : ‖c‖ = 1 := by nlinarith [norm_nonneg c, hs_sq, hs0]
    have hnorm_sub : ‖φ₂ - c • φ₁‖ ^ 2 = 0 := by
      have hre : (inner ℂ (φ₂ - c • φ₁) (φ₂ - c • φ₁)).re = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h₁, h₂, h21]
        have hcomb :
            (((1 : ℝ) : ℂ) ^ 2 - c * star c -
              (star c * c - star c * (c * ((1 : ℝ) : ℂ) ^ 2)) : ℂ) =
              1 - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_one, one_pow, mul_one, hcc', hcc]
          ring
        have hst : (starRingEnd ℂ) c = star c := rfl
        simp only [RCLike.ofReal_eq_complex_ofReal]
        rw [hst]
        change (((1 : ℝ) : ℂ) ^ 2 - c * star c -
          (star c * c - star c * (c * ((1 : ℝ) : ℂ) ^ 2))).re = 0
        rw [hcomb, hc1]
        norm_num
      have hsq : ‖φ₂ - c • φ₁‖ ^ 2 = (inner ℂ (φ₂ - c • φ₁) (φ₂ - c • φ₁)).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      linarith
    have hφ2 : φ₂ = c • φ₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
    have hA0 : A = 0 := by
      simp [A, hφ2, pureState_smul_of_norm_eq_one c hc1 φ₁]
    rw [hA0, Matrix.traceNorm_zero, hs0, mul_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    -- Step 1: Prove `A^3 = s^2 • A` via the explicit rank-2 action on `φ₁` and `φ₂`.
    have hinner1 : inner ℂ φ₁ φ₁ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h₁]; simp
    have hinner2 : inner ℂ φ₂ φ₂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h₂]; simp
    have hA_mulVec : ∀ v : EuclideanSpace ℂ ι,
        A.toEuclideanLin v = inner ℂ φ₁ v • φ₁ - inner ℂ φ₂ v • φ₂ := fun v ↦ by
      change (pureState φ₁ - pureState φ₂).toEuclideanLin v = _
      rw [map_sub, LinearMap.sub_apply, pureState_toEuclideanLin, pureState_toEuclideanLin]
    have hA2_φ1 : A.toEuclideanLin (A.toEuclideanLin φ₁) = ((s ^ 2 : ℝ) : ℂ) • φ₁ := by
      rw [hA_mulVec, hA_mulVec, hinner1, h21, one_smul,
        inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hinner1, hinner2, h21]
      have hs_c : ((s ^ 2 : ℝ) : ℂ) = 1 - c * star c := by
        rw [hs_sq, hcc']; push_cast; ring
      rw [hs_c]
      simp only [c, mul_one]
      module
    have hA2_φ2 : A.toEuclideanLin (A.toEuclideanLin φ₂) = ((s ^ 2 : ℝ) : ℂ) • φ₂ := by
      rw [hA_mulVec, hA_mulVec, hinner2, one_smul,
        inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hinner1, hinner2, h21]
      have hs_c : ((s ^ 2 : ℝ) : ℂ) = 1 - star c * c := by
        rw [hs_sq, hcc]; push_cast; ring
      rw [hs_c]
      simp only [c, mul_one]
      module
    have hA3 : ∀ v : EuclideanSpace ℂ ι,
        A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v)) =
          ((s ^ 2 : ℝ) : ℂ) • A.toEuclideanLin v := by
      intro v
      calc A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v))
          = A.toEuclideanLin (A.toEuclideanLin (inner ℂ φ₁ v • φ₁ - inner ℂ φ₂ v • φ₂)) := by
              rw [hA_mulVec v]
        _ = inner ℂ φ₁ v • A.toEuclideanLin (A.toEuclideanLin φ₁) -
              inner ℂ φ₂ v • A.toEuclideanLin (A.toEuclideanLin φ₂) := by
              simp only [map_sub, map_smul]
        _ = ((s ^ 2 : ℝ) : ℂ) • (inner ℂ φ₁ v • φ₁ - inner ℂ φ₂ v • φ₂) := by
              rw [hA2_φ1, hA2_φ2]
              module
        _ = ((s ^ 2 : ℝ) : ℂ) • A.toEuclideanLin v := by rw [← hA_mulVec v]
    -- Step 2: Every eigenvalue `λ` of `A` satisfies `λ^3 = s^2 * λ`, hence `λ^2 = s * |λ|`.
    have heig_cube : ∀ i : ι, hA_herm.eigenvalues i ^ 3 = s ^ 2 * hA_herm.eigenvalues i := by
      intro i
      set v := hA_herm.eigenvectorBasis i
      have hv : A.toEuclideanLin v = (hA_herm.eigenvalues i : ℂ) • v := by
        ext k
        rw [toEuclideanLin_ofLp]
        have hm := congrFun (hA_herm.mulVec_eigenvectorBasis i) k
        simpa [PiLp.smul_apply, Complex.real_smul] using hm
      have h3 := hA3 v
      simp only [hv, map_smul, smul_smul] at h3
      have hv_ne : v ≠ 0 := hA_herm.eigenvectorBasis.orthonormal.ne_zero i
      have hcoeff : ((hA_herm.eigenvalues i : ℂ) *
          (hA_herm.eigenvalues i : ℂ) * (hA_herm.eigenvalues i : ℂ)) =
          ((s ^ 2 : ℝ) : ℂ) * (hA_herm.eigenvalues i : ℂ) :=
        smul_left_injective ℂ hv_ne h3
      have hre := congrArg Complex.re hcoeff
      simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
      ring_nf at hre ⊢
      linarith
    have heig_abs : ∀ i : ι,
        hA_herm.eigenvalues i ^ 2 = s * |hA_herm.eigenvalues i| := by
      intro i
      have h := heig_cube i
      have hfac : hA_herm.eigenvalues i * (hA_herm.eigenvalues i ^ 2 - s ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | hsq
      · simp [h0]
      · have habs : |hA_herm.eigenvalues i| = s := by
          have h1 : |hA_herm.eigenvalues i| ^ 2 = s ^ 2 := by
            rw [sq_abs]; linarith
          nlinarith [abs_nonneg (hA_herm.eigenvalues i), hs_nonneg]
        rw [habs]
        linarith
    -- Step 3: Compute `Tr(A^2) = 2 s^2` and compare with `∑ λ_i^2 = s * ∑ |λ_i|`.
    have htr_A2 : (A * A).trace = ((2 * s ^ 2 : ℝ) : ℂ) := by
      have htr_pure : ∀ u v : EuclideanSpace ℂ ι,
          (pureState u * pureState v).trace = ‖inner ℂ u v‖ ^ 2 := by
        intro u v
        rw [trace]
        have hdiag : ∑ i : ι, diag (pureState u * pureState v) i =
            ∑ i : ι, ∑ j : ι,
              u.ofLp i * star (u.ofLp j) * (v.ofLp j * star (v.ofLp i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [diag_apply, Matrix.mul_apply]
          simp only [pureState_apply]
        rw [hdiag]
        have h1' : ∑ i : ι, ∑ j : ι,
            u.ofLp i * star (u.ofLp j) * (v.ofLp j * star (v.ofLp i)) =
            (∑ j : ι, star (u.ofLp j) * v.ofLp j) *
            (∑ i : ι, star (v.ofLp i) * u.ofLp i) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h1']
        have huv : (∑ j : ι, star (u.ofLp j) * v.ofLp j) = inner ℂ u v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hvu : (∑ i : ι, star (v.ofLp i) * u.ofLp i) = star (inner ℂ u v) := by
          rw [show star (inner ℂ u v) = inner ℂ v u from inner_conj_symm v u,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [huv, hvu]
        change inner ℂ u v * starRingEnd ℂ (inner ℂ u v) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp only [A, mul_sub, sub_mul, trace_sub, htr_pure, hinner1, hinner2, h21,
        norm_one, one_pow, Complex.ofReal_one, norm_star, hs_sq]
      push_cast
      ring
    have htr_eig : (A * A).trace.re = ∑ i : ι, hA_herm.eigenvalues i ^ 2 := by
      have hspec := hA_herm.spectral_theorem
      have hU := hA_herm.eigenvectorUnitary.2
      have hUU : (hA_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hA_herm.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp hU
      have hsq : A * A = (hA_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
          (diagonal (RCLike.ofReal ∘ hA_herm.eigenvalues) *
            diagonal (RCLike.ofReal ∘ hA_herm.eigenvalues)) *
          (hA_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        conv_lhs => rw [hspec]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hA_herm.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ, hUU, Matrix.one_mul]
      rw [hsq, trace_mul_cycle, hUU, Matrix.one_mul,
        diagonal_mul_diagonal, trace_diagonal]
      simp [sq]
    have hsum : s * ∑ i : ι, |hA_herm.eigenvalues i| = 2 * s ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ i : ι, s * |hA_herm.eigenvalues i|
          = ∑ i : ι, hA_herm.eigenvalues i ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (heig_abs i).symm
        _ = (A * A).trace.re := htr_eig.symm
        _ = 2 * s ^ 2 := by
            rw [htr_A2]
            exact Complex.ofReal_re (2 * s ^ 2)
    rw [hA_herm.traceNorm_eq_sum_abs_eigenvalues]
    nlinarith

/-- Exact trace distance between two pure states:
`T(|φ₁⟩⟨φ₁|, |φ₂⟩⟨φ₂|) = √(1 - |⟨φ₁, φ₂⟩|²)`. -/
theorem traceDistance_pureState {φ₁ φ₂ : EuclideanSpace ℂ ι}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    traceDistance (pureState φ₁) (pureState φ₂) = Real.sqrt (1 - ‖inner ℂ φ₁ φ₂‖ ^ 2) := by
  rw [traceDistance, traceNorm_pureState_sub h₁ h₂]
  ring

/-- Squared trace-distance loss between two pure states equals `1 - |⟨φ₁, φ₂⟩|²`. -/
theorem loss_pureState {φ₁ φ₂ : EuclideanSpace ℂ ι}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    loss (pureState φ₁) (pureState φ₂) = 1 - ‖inner ℂ φ₁ φ₂‖ ^ 2 := by
  rw [loss, traceDistance_pureState h₁ h₂]
  have hc_le : ‖inner ℂ φ₁ φ₂‖ ≤ 1 := by
    simpa [h₁, h₂] using norm_inner_le_norm φ₁ φ₂
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (inner ℂ φ₁ φ₂)])

/-- Squared trace-distance loss between `U |ψ⟩⟨ψ| U†` and `V |ψ⟩⟨ψ| V†` equals
`1 - |⟨ψ | U† V | ψ⟩|²` for any unit vector `ψ`. -/
theorem loss_conjUnitary_pureState (U V : unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    loss (conjUnitary U (pureState ψ)) (conjUnitary V (pureState ψ)) =
      1 - ‖inner ℂ ψ (applyUnitary (U⁻¹ * V) ψ)‖ ^ 2 := by
  rw [conjUnitary_pureState, conjUnitary_pureState,
    loss_pureState (by simp [hψ]) (by simp [hψ]),
    inner_applyUnitary_left, ← applyUnitary_mul]

end DecidableAPI

/-- Two unit vectors define the same pure state if and only if they differ by a global phase. -/
theorem pureState_eq_iff_exists_phase {φ₁ φ₂ : EuclideanSpace ℂ ι}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) :
    pureState φ₁ = pureState φ₂ ↔ ∃ θ : ℝ, φ₂ = Complex.exp (θ * Complex.I) • φ₁ := by
  classical
  constructor
  · intro h
    have hmul : (pureState φ₁).toEuclideanLin φ₂ = (pureState φ₂).toEuclideanLin φ₂ := by
      rw [h]
    rw [pureState_toEuclideanLin, pureState_toEuclideanLin, inner_self_eq_norm_sq_to_K, h₂] at hmul
    simp only [one_pow, RCLike.ofReal_one, one_smul] at hmul
    have hnorm : ‖inner ℂ φ₁ φ₂‖ = 1 := by
      have := congrArg norm hmul
      rw [norm_smul, h₁, h₂, mul_one] at this
      exact this
    obtain ⟨θ, hθ⟩ := exists_exp_mul_I_of_norm_eq_one hnorm
    exact ⟨θ, by rw [← hmul, hθ]⟩
  · rintro ⟨θ, rfl⟩
    rw [pureState_smul_of_norm_eq_one _ (Complex.norm_exp_ofReal_mul_I θ)]

end BasicAPI

end Papers.arxiv_2203_00546
