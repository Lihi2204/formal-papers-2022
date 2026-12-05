module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Feasibility and method of
   multi-step Hermitization of crypto-Hermitian quantum Hamiltonians", arXiv:2203.02674 (v1),
   https://arxiv.org/abs/2203.02674, DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02674.MultiSpaceHierarchy
public import Mathlib.LinearAlgebra.Trace

/-!
# Observability of Charges, Conjugation Recurrences, and Density Operators

Formalization of Section 5 (Subsections 5.1 and 5.2) of Miloslav Znojil, *"Feasibility and
method of multi-step Hermitization of crypto-Hermitian quantum Hamiltonians"*
(`arXiv:2203.02674v1`).

## Main declarations

* `Papers.arxiv_2203_02674.gsp_physical_inner_eq`,
  `Papers.arxiv_2203_02674.observability_iff_cryptoHermitian`: physical inner product comparison
  and observability characterization in `R_0 = H_phys` vs `R_N = H_math`.
* `Papers.arxiv_2203_02674.gsp_hamiltonian_and_charge_observable`,
  `Papers.arxiv_2203_02674.gsp_higher_charge_observable_iff`,
  `Papers.arxiv_2203_02674.gsp_k4_charge_observability`: automatic observability of the
  Hamiltonian `H = Z 0`, first charge `C = Z 1`, and prefix metrics `levelMetric Z m 0` for
  arbitrary `K = N + 1`, plus commutativity characterization for higher charges `Z j` (`j ≥ 2`)
  and the `K = 4` second charge `D = Z 2`.
* `Papers.arxiv_2203_02674.gsp_conjugation_recurrence`,
  `Papers.arxiv_2203_02674.gsp_conjugation_closedForm`,
  `Papers.arxiv_2203_02674.k3_relegation_to_hmath`,
  `Papers.arxiv_2203_02674.k4_relegation_to_hmath`,
  `Papers.arxiv_2203_02674.general_k_hamiltonian_relegation`: one-step and closed-form
  conjugation recurrences and explicit relegation derivations for `K = 3`, `K = 4`, and general
  `K ≥ 2`.
* `Papers.arxiv_2203_02674.pureStateProjector`,
  `Papers.arxiv_2203_02674.pureStateProjector_idem`,
  `Papers.arxiv_2203_02674.isLevelSelfAdjoint_pureStateProjector`,
  `Papers.arxiv_2203_02674.densityOperator`,
  `Papers.arxiv_2203_02674.isLevelSelfAdjoint_densityOperator`,
  `Papers.arxiv_2203_02674.trace_densityOperator`,
  `Papers.arxiv_2203_02674.densityOperator_inner_nonneg`: non-Hermitian pure-state projectors
  and statistical density operators in `R_0`, proving idempotence, physical self-adjointness,
  unit trace in finite dimensions, and physical expectation nonnegativity.

## Source correspondence

* Section 5.1, Eq. (32): observability of `H = Z 0` and charge `C = Z 1` at arbitrary `K`.
* Section 5.2, Eqs. (33)–(48) (, , –,
  and pure-state / density operators): conjugation recurrences, `K = 3` and `K = 4` relegations,
  general `K` Hamiltonian quasi-Hermiticity, pure-state projectors, and density operators.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2203_02674

section ObservabilityAndRecurrences

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- Comparison between the mathematical inner product in `R_N = H_math` and the physical inner
product in `R_0 = H_phys`: `levelInner Z N 0 x y = ⟪x, levelMetric Z N 0 y⟫_𝕜` and
`levelInner Z N N x y = ⟪x, y⟫_𝕜`. -/
theorem gsp_physical_inner_eq (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (x y : E) :
    levelInner Z N N x y = ⟪x, y⟫_𝕜 ∧
      levelInner Z N 0 x y = ⟪x, levelMetric Z N 0 y⟫_𝕜 ∧
      levelInner Z N 0 x y = levelInner Z N N x (levelMetric Z N 0 y) :=
  ⟨levelInner_self Z N x y, rfl, (levelInner_self Z N x (levelMetric Z N 0 y)).symm⟩

/-- General observability characterization: when all metric factors `Z k` (`1 ≤ k ≤ N`) are units,
an operator `Λ` is self-adjoint in `R_0 = H_phys` (`IsLevelSelfAdjoint Z N 0 Λ`) if and only if
it is crypto-Hermitian in `R_N = H_math` relative to `Θ_N = levelMetric Z N 0`. -/
theorem observability_iff_cryptoHermitian {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k)) (Λ : E →L[𝕜] E) :
    IsLevelSelfAdjoint Z N 0 Λ ↔ IsCryptoHermitian (levelMetric Z N 0) Λ := by
  have hunits0 : ∀ k, 0 < k → k ≤ N → IsUnit (Z k) := fun k hk1 hk2 ↦ hunits k ⟨hk1, hk2⟩
  rw [isLevelSelfAdjoint_iff_quasiHermitian (Nat.zero_le N) le_rfl hunits0 Λ,
    levelAdjoint_self, isCryptoHermitian_iff]

/-- Observability of the Hamiltonian `H = Z 0`, the charge `C = Z 1`, and every intermediate
prefix metric `levelMetric Z m 0` (`1 ≤ m ≤ N`) in `R_0 = H_phys` at arbitrary `K = N + 1`. -/
theorem gsp_hamiltonian_and_charge_observable {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ≤ N, IsLevelSelfAdjoint Z N k (Z k)) :
    IsLevelSelfAdjoint Z N 0 (Z 0) ∧
      IsCryptoHermitian (levelMetric Z N 0) (Z 0) ∧
      (1 ≤ N → IsLevelSelfAdjoint Z N 0 (Z 1) ∧ IsCryptoHermitian (levelMetric Z N 0) (Z 1)) ∧
      (∀ m ∈ Set.Icc 1 N, IsLevelSelfAdjoint Z N 0 (levelMetric Z m 0)) := by
  have hZ0 : IsLevelSelfAdjoint Z N 0 (Z 0) := hsa 0 (Nat.zero_le N)
  have hZ0_qh : IsCryptoHermitian (levelMetric Z N 0) (Z 0) :=
    (observability_iff_cryptoHermitian hunits (Z 0)).mp hZ0
  have hprefix : ∀ m ∈ Set.Icc 1 N, IsLevelSelfAdjoint Z N 0 (levelMetric Z m 0) :=
    fun m hm ↦ isLevelSelfAdjoint_zero_levelMetric hm.1 hm.2 hunits
      fun k hk ↦ hsa k hk.2
  refine ⟨hZ0, hZ0_qh, fun hN ↦ ?_, hprefix⟩
  have hZ1 : IsLevelSelfAdjoint Z N 0 (Z 1) := by
    have h := hprefix 1 ⟨le_rfl, hN⟩
    rwa [levelMetric_def, descendProd_one_zero] at h
  exact ⟨hZ1, (observability_iff_cryptoHermitian hunits (Z 1)).mp hZ1⟩

/-- Exact observability criterion for higher charges `Z j` (`1 ≤ j ≤ N`): `Z j` is observable
(`IsLevelSelfAdjoint Z N 0 (Z j)`) iff `Z j` commutes with `levelMetric Z (j - 1) 0`. -/
theorem gsp_higher_charge_observable_iff {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (hj1 : 1 ≤ j)
    (hjN : j ≤ N) (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ≤ N, IsLevelSelfAdjoint Z N k (Z k)) :
    IsLevelSelfAdjoint Z N 0 (Z j) ↔ Commute (Z j) (levelMetric Z (j - 1) 0) :=
  isLevelSelfAdjoint_zero_iff_commute hj1 hjN hunits fun k hk ↦ hsa k hk.2

/-- Observability analysis at `K = 4` (`N = 3`, Section 5.2.2):
* `Z 0`, `Z 1`, `Z 2 ∘L Z 1`, and `Z 3 ∘L Z 2 ∘L Z 1` are unconditionally observable in `R_0`;
* the second charge `D = Z 2` is observable in `R_0` iff `D` commutes with `C = Z 1`;
* the sub-product `Z 3 ∘L Z 2` is observable in `R_0` iff `Z 3 ∘L Z 2` commutes with `Z 1`;
* the top metric `Z 3` is observable in `R_0` iff `Z 3` commutes with `Z 2 ∘L Z 1`. -/
theorem gsp_k4_charge_observability {Z : ℕ → (E →L[𝕜] E)}
    (hunits : ∀ k ∈ Set.Icc 1 3, IsUnit (Z k))
    (hsa : ∀ k ≤ 3, IsLevelSelfAdjoint Z 3 k (Z k)) :
    (IsLevelSelfAdjoint Z 3 0 (Z 0) ∧
        IsLevelSelfAdjoint Z 3 0 (Z 1) ∧
        IsLevelSelfAdjoint Z 3 0 (Z 2 ∘L Z 1) ∧
        IsLevelSelfAdjoint Z 3 0 (Z 3 ∘L Z 2 ∘L Z 1)) ∧
      (IsLevelSelfAdjoint Z 3 0 (Z 2) ↔ Commute (Z 2) (Z 1)) ∧
      (IsLevelSelfAdjoint Z 3 0 (Z 3 ∘L Z 2) ↔ Commute (Z 3 ∘L Z 2) (Z 1)) ∧
      (IsLevelSelfAdjoint Z 3 0 (Z 3) ↔ Commute (Z 3) (Z 2 ∘L Z 1)) := by
  have hobs := gsp_hamiltonian_and_charge_observable hunits hsa
  have hZ1 : IsLevelSelfAdjoint Z 3 0 (Z 1) := (hobs.2.2.1 (by omega)).1
  have hZ21 : IsLevelSelfAdjoint Z 3 0 (Z 2 ∘L Z 1) := by
    have h := hobs.2.2.2 2 ⟨by omega, by omega⟩
    rwa [levelMetric_def, descendProd_two_zero, mul_def] at h
  have hZ321 : IsLevelSelfAdjoint Z 3 0 (Z 3 ∘L Z 2 ∘L Z 1) := by
    have h := hobs.2.2.2 3 ⟨by omega, by omega⟩
    rwa [levelMetric_def, descendProd_three_zero, mul_def, mul_def, comp_assoc] at h
  have hM0_sp : IsUnit (levelMetric Z 3 0) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
  have hZ2_comm : IsLevelSelfAdjoint Z 3 0 (Z 2) ↔ Commute (Z 2) (Z 1) := by
    have h := gsp_higher_charge_observable_iff (j := 2) (N := 3) (by omega) (by omega) hunits hsa
    rwa [show 2 - 1 = 1 by rfl, levelMetric_def, descendProd_one_zero] at h
  have hZ3_comm : IsLevelSelfAdjoint Z 3 0 (Z 3) ↔ Commute (Z 3) (Z 2 ∘L Z 1) := by
    have h := gsp_higher_charge_observable_iff (j := 3) (N := 3) (by omega) (by omega) hunits hsa
    rwa [show 3 - 1 = 2 by rfl, levelMetric_def, descendProd_two_zero, mul_def] at h
  have hZ1_unit : IsUnit (Z 1) := hunits 1 ⟨by omega, by omega⟩
  have hZ32_comm : IsLevelSelfAdjoint Z 3 0 (Z 3 ∘L Z 2) ↔ Commute (Z 3 ∘L Z 2) (Z 1) := by
    have hZ321_eq : levelAdjoint Z 3 0 (Z 3 ∘L Z 2 ∘L Z 1) = Z 3 ∘L Z 2 ∘L Z 1 := hZ321
    have hZ1_eq : levelAdjoint Z 3 0 (Z 1) = Z 1 := hZ1
    rw [← comp_assoc (Z 3) (Z 2) (Z 1), levelAdjoint_def, metricAdjoint_comp hM0_sp,
      ← levelAdjoint_def, ← levelAdjoint_def, hZ1_eq] at hZ321_eq
    rw [isLevelSelfAdjoint_iff]
    constructor
    · intro hZ32
      rw [hZ32] at hZ321_eq
      change (Z 3 ∘L Z 2) ∘L Z 1 = Z 1 ∘L (Z 3 ∘L Z 2)
      exact hZ321_eq.symm
    · intro hcomm
      have hc : (Z 3 ∘L Z 2) ∘L Z 1 = Z 1 ∘L (Z 3 ∘L Z 2) := hcomm
      rw [hc] at hZ321_eq
      calc
        levelAdjoint Z 3 0 (Z 3 ∘L Z 2)
            = (Ring.inverse (Z 1) ∘L Z 1) ∘L levelAdjoint Z 3 0 (Z 3 ∘L Z 2) := by
              rw [← mul_def (Ring.inverse (Z 1)) (Z 1), Ring.inverse_mul_cancel (Z 1) hZ1_unit,
                one_def, id_comp]
        _ = Ring.inverse (Z 1) ∘L (Z 1 ∘L levelAdjoint Z 3 0 (Z 3 ∘L Z 2)) := by
              simp only [comp_assoc]
        _ = Ring.inverse (Z 1) ∘L (Z 1 ∘L (Z 3 ∘L Z 2)) := by rw [hZ321_eq]
        _ = (Ring.inverse (Z 1) ∘L Z 1) ∘L (Z 3 ∘L Z 2) := by
              simp only [comp_assoc]
        _ = Z 3 ∘L Z 2 := by
              rw [← mul_def (Ring.inverse (Z 1)) (Z 1), Ring.inverse_mul_cancel (Z 1) hZ1_unit,
                one_def, id_comp]
  exact ⟨⟨hobs.1, hZ1, hZ21, hZ321⟩, hZ2_comm, hZ32_comm, hZ3_comm⟩

/-- One-step conjugation recurrence: for `j < N` and invertible `Z k` (`j < k ≤ N`),
`levelAdjoint Z N j Λ = Ring.inverse (Z (j + 1)) ∘L levelAdjoint Z N (j + 1) Λ ∘L Z (j + 1)`. -/
theorem gsp_conjugation_recurrence {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (hjN : j < N)
    (hunits : ∀ k, j < k → k ≤ N → IsUnit (Z k)) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ =
      Ring.inverse (Z (j + 1)) ∘L levelAdjoint Z N (j + 1) Λ ∘L Z (j + 1) :=
  levelAdjoint_succ_right hjN hunits Λ

/-- Closed-form representation of `levelAdjoint`:
`levelAdjoint Z N j Λ = Ring.inverse (levelMetric Z N j) ∘L Λ.adjoint ∘L levelMetric Z N j`. -/
theorem gsp_conjugation_closedForm (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ =
      Ring.inverse (levelMetric Z N j) ∘L Λ.adjoint ∘L levelMetric Z N j :=
  levelAdjoint_eq_closedForm Z N j Λ

/-- Explicit relegation derivation at `K = 3` (`N = 2`, Eqs. –):
from `Z 2 = Z 2^{\ddagger(2)}`, `Z 1 = Z 1^{\ddagger(1)}`, and `Z 0 = Z 0^{\ddagger(0)}`, derive
sequentially `Z 1^{\ddagger(2)} ∘L Z 2 = Z 2 ∘L Z 1`, `Y_1^{\ddagger(1)} = Y_1`,
`Y_1^{\ddagger(2)} ∘L Z 2 = Z 2 ∘L Y_1`,
`(Z 0)^{\ddagger(2)} ∘L (Z 1)^{\ddagger(2)} ∘L Z 2 = Z 2 ∘L Z 1 ∘L Z 0`, and
`(Z 0).adjoint ∘L (Z 2 ∘L Z 1) = (Z 2 ∘L Z 1) ∘L Z 0`. -/
theorem k3_relegation_to_hmath {Z : ℕ → (E →L[𝕜] E)}
    (hunits : ∀ k ∈ Set.Icc 1 2, IsUnit (Z k))
    (hsa : ∀ k ≤ 2, IsLevelSelfAdjoint Z 2 k (Z k)) :
    (levelAdjoint Z 2 1 (Z 0) ∘L Z 1 = Z 1 ∘L Z 0) ∧
      (levelAdjoint Z 2 2 (Z 1) ∘L Z 2 = Z 2 ∘L Z 1) ∧
      IsLevelSelfAdjoint Z 2 1 (antilexY Z 1) ∧
      (levelAdjoint Z 2 2 (antilexY Z 1) ∘L Z 2 = Z 2 ∘L antilexY Z 1) ∧
      (levelAdjoint Z 2 2 (Z 0) ∘L levelAdjoint Z 2 2 (Z 1) ∘L Z 2 =
        Z 2 ∘L Z 1 ∘L Z 0) ∧
      ((Z 0).adjoint ∘L (Z 2 ∘L Z 1) = (Z 2 ∘L Z 1) ∘L Z 0) := by
  have hunits' : ∀ j k, j < k → k ≤ 2 → IsUnit (Z k) :=
    fun j k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
  have h1 : levelAdjoint Z 2 1 (Z 0) ∘L Z 1 = Z 1 ∘L Z 0 :=
    (gsp_neighbor_quasiHermitian (by omega) (hunits' 0)).mp (hsa 0 (by omega))
  have h2 : levelAdjoint Z 2 2 (Z 1) ∘L Z 2 = Z 2 ∘L Z 1 :=
    (gsp_neighbor_quasiHermitian (by omega) (hunits' 1)).mp (hsa 1 (by omega))
  have hrounds := gsp_relegation_rounds hunits hsa
  have hY1 : IsLevelSelfAdjoint Z 2 1 (antilexY Z 1) :=
    (hrounds.1 1 ⟨by omega, by omega⟩).1
  have hY1_2 : levelAdjoint Z 2 2 (antilexY Z 1) ∘L Z 2 = Z 2 ∘L antilexY Z 1 :=
    (hrounds.1 1 ⟨by omega, by omega⟩).2 (by omega)
  have hM2 : IsUnit (levelMetric Z 2 2) := by
    rw [levelMetric_self]
    exact isUnit_one
  have hY1_expand : levelAdjoint Z 2 2 (antilexY Z 1) =
      levelAdjoint Z 2 2 (Z 0) ∘L levelAdjoint Z 2 2 (Z 1) := by
    rw [antilexY_def, Nat.sub_self, levelAdjoint_def, metricAdjoint_comp hM2, ← levelAdjoint_def,
      ← levelAdjoint_def]
  have h5 : levelAdjoint Z 2 2 (Z 0) ∘L levelAdjoint Z 2 2 (Z 1) ∘L Z 2 =
      Z 2 ∘L Z 1 ∘L Z 0 := by
    calc
      levelAdjoint Z 2 2 (Z 0) ∘L levelAdjoint Z 2 2 (Z 1) ∘L Z 2
          = (levelAdjoint Z 2 2 (Z 0) ∘L levelAdjoint Z 2 2 (Z 1)) ∘L Z 2 := by
            simp only [comp_assoc]
      _ = levelAdjoint Z 2 2 (antilexY Z 1) ∘L Z 2 := by rw [← hY1_expand]
      _ = Z 2 ∘L antilexY Z 1 := hY1_2
      _ = Z 2 ∘L Z 1 ∘L Z 0 := by rw [antilexY_def, Nat.sub_self]
  have h6 : (Z 0).adjoint ∘L (Z 2 ∘L Z 1) = (Z 2 ∘L Z 1) ∘L Z 0 := by
    have htab := (gsp_table2_quasiHermiticity hunits hsa).2 0 (by omega)
    rwa [levelMetric_def, descendProd_two_zero, mul_def] at htab
  exact ⟨h1, h2, hY1, hY1_2, h5, h6⟩

/-- Explicit relegation derivation at `K = 4` (`N = 3`, Eqs. –):
obtains in `H_math = R_3` all three relegated pseudo-Hermiticities
`(Z 2).adjoint ∘L Z 3 = Z 3 ∘L Z 2`,
`(Z 1).adjoint ∘L (Z 3 ∘L Z 2) = (Z 3 ∘L Z 2) ∘L Z 1`, and
`(Z 0).adjoint ∘L (Z 3 ∘L Z 2 ∘L Z 1) = (Z 3 ∘L Z 2 ∘L Z 1) ∘L Z 0`,
together with the intermediate `X_2^{\ddagger(3)} ∘L Z 3 = Z 3 ∘L X_2`. -/
theorem k4_relegation_to_hmath {Z : ℕ → (E →L[𝕜] E)}
    (hunits : ∀ k ∈ Set.Icc 1 3, IsUnit (Z k))
    (hsa : ∀ k ≤ 3, IsLevelSelfAdjoint Z 3 k (Z k)) :
    ((Z 2).adjoint ∘L Z 3 = Z 3 ∘L Z 2) ∧
      ((Z 1).adjoint ∘L (Z 3 ∘L Z 2) = (Z 3 ∘L Z 2) ∘L Z 1) ∧
      (levelAdjoint Z 3 3 (antilexX Z 2) ∘L Z 3 = Z 3 ∘L antilexX Z 2) ∧
      ((Z 0).adjoint ∘L (Z 3 ∘L Z 2 ∘L Z 1) = (Z 3 ∘L Z 2 ∘L Z 1) ∘L Z 0) := by
  have htab := (gsp_table2_quasiHermiticity hunits hsa).2
  have hrounds := gsp_relegation_rounds hunits hsa
  refine ⟨?_, ?_, (hrounds.2.1 2 ⟨by omega, by omega⟩).2 (by omega), ?_⟩
  · have h := htab 2 (by omega)
    rwa [levelMetric_def, descendProd_three_two] at h
  · have h := htab 1 (by omega)
    rwa [levelMetric_def, descendProd_three_one, mul_def] at h
  · have h := htab 0 (by omega)
    rwa [levelMetric_def, descendProd_three_zero, mul_def, mul_def, comp_assoc] at h

/-- General-`K` Hamiltonian quasi-Hermiticity theorem: for any `K ≥ 1`
(`N = K - 1`), if `Z k` is invertible for `1 ≤ k ≤ N` and `IsLevelSelfAdjoint Z N k (Z k)` for
`0 ≤ k ≤ N`, then the Hamiltonian `H = Z 0` satisfies
`(Z 0).adjoint ∘L Θ_N = Θ_N ∘L Z 0` in `R_N = H_math`, where `Θ_N = levelMetric Z N 0`. -/
theorem general_k_hamiltonian_relegation {Z : ℕ → (E →L[𝕜] E)} (N : ℕ)
    (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ≤ N, IsLevelSelfAdjoint Z N k (Z k)) :
    (Z 0).adjoint ∘L levelMetric Z N 0 = levelMetric Z N 0 ∘L Z 0 :=
  (gsp_hamiltonian_and_charge_observable hunits hsa).2.1

end ObservabilityAndRecurrences

section PureAndMixedStates

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Rank-one pure-state projector `π_ψ = |ψ⟩ (levelInner Z N 0 ψ ψ)⁻¹ ⟨_[0] ψ|` in
`R_0 = H_phys`. -/
def pureStateProjector (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (ψ : E) : E →L[𝕜] E :=
  (levelInner Z N 0 ψ ψ)⁻¹ • (levelBra Z N 0 ψ).smulRight ψ

/-- Definitional expansion of `pureStateProjector`. -/
theorem pureStateProjector_def (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (ψ : E) :
    pureStateProjector Z N ψ =
      (levelInner Z N 0 ψ ψ)⁻¹ • (levelBra Z N 0 ψ).smulRight ψ := rfl

/-- Action of `pureStateProjector Z N ψ` on a ket vector `φ : E`. -/
@[simp]
theorem pureStateProjector_apply (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (ψ φ : E) :
    pureStateProjector Z N ψ φ =
      ((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ) • ψ := by
  rw [pureStateProjector_def, smul_apply, smulRight_apply, levelBra_apply, smul_smul]

private lemma levelInner_zero_self_ne_zero {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    {ψ : E} (hψ : ψ ≠ 0) : ⟪ψ, M ψ⟫_𝕜 ≠ 0 := by
  intro heq
  apply hψ
  exact (metricInnerProductCore hM).definite ψ heq

private lemma levelInner_zero_conj_symm {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (x y : E) : starRingEnd 𝕜 ⟪y, M x⟫_𝕜 = ⟪x, M y⟫_𝕜 := by
  calc
    starRingEnd 𝕜 ⟪y, M x⟫_𝕜 = ⟪M x, y⟫_𝕜 := inner_conj_symm (M x) y
    _ = ⟪x, M.adjoint y⟫_𝕜 := (adjoint_inner_right M x y).symm
    _ = ⟪x, M y⟫_𝕜 := by rw [(nonneg_iff_isPositive.mp hM.nonneg).isSelfAdjoint.adjoint_eq]

/-- Idempotence `π_ψ ∘L π_ψ = π_ψ` of `pureStateProjector` when `levelMetric Z N 0` is strictly
positive and `ψ ≠ 0`. -/
theorem pureStateProjector_idem {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) {ψ : E} (hψ : ψ ≠ 0) :
    pureStateProjector Z N ψ ∘L pureStateProjector Z N ψ = pureStateProjector Z N ψ := by
  have hnorm : levelInner Z N 0 ψ ψ ≠ 0 := levelInner_zero_self_ne_zero hM hψ
  ext φ
  rw [comp_apply, pureStateProjector_apply, pureStateProjector_apply]
  have hlin : levelInner Z N 0 ψ
      (((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ) • ψ) =
      ((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ) * levelInner Z N 0 ψ ψ := by
    rw [levelInner_def, map_smul, inner_smul_right, ← levelInner_def]
  rw [hlin]
  congr 1
  calc
    (levelInner Z N 0 ψ ψ)⁻¹ *
        (((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ) * levelInner Z N 0 ψ ψ)
        = ((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ ψ) *
            ((levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ) := by ring
    _ = (levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ φ := by
          rw [inv_mul_cancel₀ hnorm, one_mul]

/-- Self-adjointness of `pureStateProjector Z N ψ` in `R_0 = H_phys` when `levelMetric Z N 0`
is strictly positive. -/
theorem isLevelSelfAdjoint_pureStateProjector {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) (ψ : E) :
    IsLevelSelfAdjoint Z N 0 (pureStateProjector Z N ψ) := by
  rw [isLevelSelfAdjoint_iff, levelAdjoint_def, metricAdjoint_eq_iff hM.isUnit]
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right]
  set d : 𝕜 := levelInner Z N 0 ψ ψ
  have hd_real : starRingEnd 𝕜 d = d := levelInner_zero_conj_symm hM ψ ψ
  have hinner_x : ⟪y, levelMetric Z N 0 (pureStateProjector Z N ψ x)⟫_𝕜 =
      (d⁻¹ * levelInner Z N 0 ψ x) * levelInner Z N 0 y ψ := by
    rw [pureStateProjector_apply, map_smul, inner_smul_right, ← levelInner_def]
  have hinner_y : ⟪pureStateProjector Z N ψ y, levelMetric Z N 0 x⟫_𝕜 =
      (d⁻¹ * levelInner Z N 0 y ψ) * levelInner Z N 0 ψ x := by
    rw [pureStateProjector_apply, inner_smul_left, map_mul, map_inv₀, hd_real,
      levelInner_def (x := ψ) (y := y), levelInner_zero_conj_symm hM y ψ, ← levelInner_def,
      ← levelInner_def]
  rw [hinner_x, hinner_y]
  ring

/-- Non-Hermitian statistical density operator
`ϱ = ∑ k ∈ s, (p k : 𝕜) • pureStateProjector Z N (ψ k)` in `R_0 = H_phys`. -/
def densityOperator (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (ψ : ι → E) : E →L[𝕜] E :=
  ∑ k ∈ s, (p k : 𝕜) • pureStateProjector Z N (ψ k)

/-- Definitional expansion of `densityOperator`. -/
theorem densityOperator_def (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (ψ : ι → E) :
    densityOperator Z N s p ψ = ∑ k ∈ s, (p k : 𝕜) • pureStateProjector Z N (ψ k) := rfl

/-- Physical self-adjointness `IsLevelSelfAdjoint Z N 0 (densityOperator Z N s p ψ)` of the
density operator in `R_0 = H_phys`. -/
theorem isLevelSelfAdjoint_densityOperator {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (ψ : ι → E) :
    IsLevelSelfAdjoint Z N 0 (densityOperator Z N s p ψ) := by
  rw [isLevelSelfAdjoint_iff, levelAdjoint_def, metricAdjoint_eq_iff hM.isUnit]
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, densityOperator_def, sum_apply, sum_apply,
    map_sum, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := (metricAdjoint_eq_iff hM.isUnit).mp
    ((isLevelSelfAdjoint_iff _ _ _ _).mp (isLevelSelfAdjoint_pureStateProjector hM (ψ k)))
  have hkx := congr_arg (fun T : E →L[𝕜] E ↦ ⟪y, T x⟫_𝕜) hk
  rw [comp_apply, comp_apply, adjoint_inner_right] at hkx
  simp only [smul_apply, map_smul, inner_smul_right, inner_smul_left, RCLike.conj_ofReal, hkx]

/-- Unit-trace property of `pureStateProjector Z N ψ` in finite dimensions when `ψ ≠ 0`. -/
theorem trace_pureStateProjector [FiniteDimensional 𝕜 E] {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) {ψ : E} (hψ : ψ ≠ 0) :
    LinearMap.trace 𝕜 E (pureStateProjector Z N ψ).toLinearMap = 1 := by
  have hnorm : levelInner Z N 0 ψ ψ ≠ 0 := levelInner_zero_self_ne_zero hM hψ
  have hrank : ((levelBra Z N 0 ψ).smulRight ψ).toLinearMap =
      (levelBra Z N 0 ψ).toLinearMap.smulRight ψ := rfl
  have hsmul : ((levelInner Z N 0 ψ ψ)⁻¹ • (levelBra Z N 0 ψ).smulRight ψ).toLinearMap =
      (levelInner Z N 0 ψ ψ)⁻¹ • ((levelBra Z N 0 ψ).smulRight ψ).toLinearMap := rfl
  rw [pureStateProjector_def, hsmul, map_smul, hrank, LinearMap.trace_smulRight]
  change (levelInner Z N 0 ψ ψ)⁻¹ * levelInner Z N 0 ψ ψ = 1
  exact inv_mul_cancel₀ hnorm

/-- Unit-trace normalization `LinearMap.trace 𝕜 E (densityOperator Z N s p ψ).toLinearMap = 1`
when `∑ k ∈ s, p k = 1` and `ψ k ≠ 0` for all `k ∈ s`. -/
theorem trace_densityOperator [FiniteDimensional 𝕜 E] {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (ψ : ι → E) (hp : ∑ k ∈ s, p k = 1) (hψ : ∀ k ∈ s, ψ k ≠ 0) :
    LinearMap.trace 𝕜 E (densityOperator Z N s p ψ).toLinearMap = 1 := by
  rw [densityOperator_def]
  have hcoe : (∑ k ∈ s, (p k : 𝕜) • pureStateProjector Z N (ψ k)).toLinearMap =
      ∑ k ∈ s, (p k : 𝕜) • (pureStateProjector Z N (ψ k)).toLinearMap := by
    ext x
    simp
  rw [hcoe, map_sum]
  calc
    ∑ k ∈ s, LinearMap.trace 𝕜 E ((p k : 𝕜) • (pureStateProjector Z N (ψ k)).toLinearMap)
        = ∑ k ∈ s, (p k : 𝕜) *
            LinearMap.trace 𝕜 E (pureStateProjector Z N (ψ k)).toLinearMap := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ = ∑ k ∈ s, (p k : 𝕜) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [trace_pureStateProjector hM (hψ k hk), mul_one]
    _ = ((∑ k ∈ s, p k : ℝ) : 𝕜) := by push_cast; rfl
    _ = 1 := by rw [hp, RCLike.ofReal_one]

/-- Physical positivity of `densityOperator Z N s p ψ` in `R_0 = H_phys` when weights `p k` are
nonnegative and `levelMetric Z N 0` is strictly positive:
`0 ≤ RCLike.re (levelInner Z N 0 x (densityOperator Z N s p ψ x))` for all `x : E`. -/
theorem densityOperator_inner_nonneg {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hM : IsStrictlyPositive (levelMetric Z N 0)) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (ψ : ι → E) (hp : ∀ k ∈ s, 0 ≤ p k) (x : E) :
    0 ≤ RCLike.re (levelInner Z N 0 x (densityOperator Z N s p ψ x)) := by
  rw [densityOperator_def, levelInner_def, sum_apply, map_sum, inner_sum, map_sum]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  rw [smul_apply, map_smul, inner_smul_right, RCLike.re_ofReal_mul]
  refine mul_nonneg (hp k hk) ?_
  rw [pureStateProjector_apply, map_smul, inner_smul_right, ← levelInner_def]
  set d : 𝕜 := levelInner Z N 0 (ψ k) (ψ k)
  set α : 𝕜 := levelInner Z N 0 (ψ k) x
  have hd_nn : 0 ≤ RCLike.re d :=
    (nonneg_iff_isPositive.mp hM.nonneg).re_inner_nonneg_right (ψ k)
  have hd_real : starRingEnd 𝕜 d = d := levelInner_zero_conj_symm hM (ψ k) (ψ k)
  have hd_eq : (RCLike.re d : 𝕜) = d := by
    rw [RCLike.conj_eq_iff_re.mp hd_real]
  have hxy : levelInner Z N 0 x (ψ k) = starRingEnd 𝕜 α :=
    (levelInner_zero_conj_symm hM x (ψ k)).symm
  rw [hxy, mul_assoc, RCLike.mul_conj, ← hd_eq, ← RCLike.ofReal_inv, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr hd_nn) (sq_nonneg ‖α‖)

end PureAndMixedStates

end Papers.arxiv_2203_02674
