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

public import Papers.arxiv_2203_02674.ObservabilityAndRecurrences
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Multi-Step Dyson Refactorization and Matrix Bridge (Theorem 3, )

Multi-step twisted Gram refactorization theorems for arbitrary `K`-plets (`K = N + 1 ≥ 2`) on
bounded operators (`E →L[𝕜] E`) over complete Hilbert spaces and finite-dimensional matrices
(`Matrix n n 𝕜`) mapped via Mathlib's canonical `*`-algebra equivalence
`Matrix.toEuclideanCLM : Matrix n n 𝕜 ≃⋆ₐ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)`.

## Main declarations

* `Papers.arxiv_2203_02674.adjoint_descendProd_comp_descendProd`: forward telescopic identity
  `(descendProd Ω N 0).adjoint ∘L descendProd Ω N 0 = levelMetric Z N 0`.
* `Papers.arxiv_2203_02674.exists_chainedFactorization_of_isLevelStrictlyPositive`: existence of
  canonical level-`j` self-adjoint square-root factors `Ω j`.
* `Papers.arxiv_2203_02674.exists_chainedFactorization_eq_of_factor`,
  `Papers.arxiv_2203_02674.chainedFactorization_iff`,
  `Papers.arxiv_2203_02674.chainedFactorization_iff_unrestricted`: constructive step
  refactorization of any composite Dyson factor `Ω_tot` and equivalence results.
* `Papers.arxiv_2203_02674.matrixLevelMetric`,
  `Papers.arxiv_2203_02674.matrixLevelAdjoint`,
  `Papers.arxiv_2203_02674.IsMatrixLevelPosDef`: chained hierarchy and level-`j` positive
  definiteness on `Matrix n n 𝕜`, bridged directly through `Matrix.toEuclideanCLM`.

## Source correspondence

* Section 6.2, Theorem 3 (, Eqs. (49)–(55)): multi-step Dyson factorization,
  constructive refactorization of `Ω_tot`, and finite-dimensional matrix correspondence.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped ComplexOrder InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2203_02674

section ChainedRefactorization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

section ExplicitCFC

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma descendProd_adjoint_comp_eq_aux {Z Ω : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hΩ : ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) :
    ∀ j ≤ N, IsStrictlyPositive (levelMetric Z N j) ∧
      (descendProd Ω N j).adjoint ∘L descendProd Ω N j = levelMetric Z N j := by
  intro j hj
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N = j + d := ⟨N - j, by omega⟩
  subst hd
  induction d generalizing j with
  | zero =>
      rw [add_zero, levelMetric_self, descendProd_self, adjoint_one, one_def, id_comp]
      exact ⟨isStrictlyPositive_one, rfl⟩
  | succ d ih =>
      have hj1 : j + 1 ≤ j + (d + 1) := by omega
      have hΩ1 : ∀ k ∈ Set.Icc 1 (j + 1 + d),
          IsUnit (Ω k) ∧ Z k = levelAdjoint Z (j + 1 + d) k (Ω k) ∘L Ω k := by
        intro k hk
        have heq : j + 1 + d = j + (d + 1) := by omega
        simpa only [heq] using hΩ k ⟨hk.1, hk.2.trans_eq heq⟩
      obtain ⟨hM, hprod⟩ := by
        simpa only [show j + 1 + d = j + (d + 1) by omega] using ih (j + 1) hΩ1 (by omega)
      obtain ⟨hΩunit, hZeq⟩ := hΩ (j + 1) ⟨by omega, hj1⟩
      have hsp := isStrictlyPositive_comp_of_eq_metricAdjoint_comp hM hΩunit hZeq
      have hMnext : IsStrictlyPositive (levelMetric Z (j + (d + 1)) j) := by
        rw [levelMetric_succ_right Z (by omega)]
        exact hsp.2.2.2
      have hprod_next : (descendProd Ω (j + (d + 1)) j).adjoint ∘L
          descendProd Ω (j + (d + 1)) j = levelMetric Z (j + (d + 1)) j := by
        rw [descendProd_eq_mul_succ_right Ω (by omega), mul_def, adjoint_comp]
        calc
          ((Ω (j + 1)).adjoint ∘L (descendProd Ω (j + (d + 1)) (j + 1)).adjoint) ∘L
              (descendProd Ω (j + (d + 1)) (j + 1) ∘L Ω (j + 1))
              = (Ω (j + 1)).adjoint ∘L
                  ((descendProd Ω (j + (d + 1)) (j + 1)).adjoint ∘L
                    descendProd Ω (j + (d + 1)) (j + 1)) ∘L Ω (j + 1) := by
                simp only [comp_assoc]
          _ = (Ω (j + 1)).adjoint ∘L levelMetric Z (j + (d + 1)) (j + 1) ∘L Ω (j + 1) := by
                rw [hprod]
          _ = (levelMetric Z (j + (d + 1)) (j + 1) ∘L
                levelAdjoint Z (j + (d + 1)) (j + 1) (Ω (j + 1))) ∘L Ω (j + 1) := by
                rw [levelAdjoint_def, metricAdjoint_def, ← comp_assoc, ← comp_assoc,
                  ← mul_def (levelMetric Z _ _) (Ring.inverse _),
                  Ring.mul_inverse_cancel _ hM.isUnit, one_def, id_comp]
          _ = levelMetric Z (j + (d + 1)) (j + 1) ∘L
                (levelAdjoint Z (j + (d + 1)) (j + 1) (Ω (j + 1)) ∘L Ω (j + 1)) := by
                simp only [comp_assoc]
          _ = levelMetric Z (j + (d + 1)) (j + 1) ∘L Z (j + 1) := by rw [← hZeq]
          _ = levelMetric Z (j + (d + 1)) j := (levelMetric_succ_right Z (by omega)).symm
      exact ⟨hMnext, hprod_next⟩

end ExplicitCFC

/-- Forward multi-step factorization identity: if each `Ω j` (`1 ≤ j ≤ N`) is invertible and
`Z j = levelAdjoint Z N j (Ω j) ∘L Ω j`, then `Ω_tot = descendProd Ω N 0` is invertible,
`(descendProd Ω N 0).adjoint ∘L descendProd Ω N 0 = levelMetric Z N 0`, and every `Z j` is
level-`j` strictly positive. -/
theorem adjoint_descendProd_comp_descendProd {Z Ω : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hΩ : ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) :
    IsUnit (descendProd Ω N 0) ∧
      (descendProd Ω N 0).adjoint ∘L descendProd Ω N 0 = levelMetric Z N 0 ∧
      (∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) := by
  have haux := @descendProd_adjoint_comp_eq_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower Z Ω N hΩ
  have hunit : IsUnit (descendProd Ω N 0) :=
    isUnit_descendProd fun k hk1 hk2 ↦ (hΩ k ⟨by omega, hk2⟩).1
  have hpos : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j) := by
    intro j hj
    have hM : IsStrictlyPositive (levelMetric Z N j) := (haux j hj.2).1
    have hsp := isStrictlyPositive_comp_of_eq_metricAdjoint_comp hM (hΩ j hj).1 (hΩ j hj).2
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  exact ⟨hunit, (haux 0 (Nat.zero_le N)).2, hpos⟩

/-- Constructive existence of step square-root factors: if each `Z j` (`1 ≤ j ≤ N`) is level-`j`
strictly positive, then there exists `Ω : ℕ → (E →L[𝕜] E)` such that for every `1 ≤ j ≤ N`,
`IsUnit (Ω j)`, `IsLevelSelfAdjoint Z N j (Ω j)`, and `Z j = levelAdjoint Z N j (Ω j) ∘L Ω j`. -/
theorem exists_chainedFactorization_of_isLevelStrictlyPositive {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hZ : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) :
    ∃ Ω : ℕ → (E →L[𝕜] E),
      ∀ j ∈ Set.Icc 1 N,
        IsUnit (Ω j) ∧ IsLevelSelfAdjoint Z N j (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j := by
  have hM : ∀ j ≤ N, IsStrictlyPositive (levelMetric Z N j) := isStrictlyPositive_levelMetric hZ
  have hstep : ∀ j : ℕ, ∃ S : E →L[𝕜] E,
      j ∈ Set.Icc 1 N →
        IsUnit S ∧ IsLevelSelfAdjoint Z N j S ∧ Z j = levelAdjoint Z N j S ∘L S := by
    intro j
    by_cases hj : j ∈ Set.Icc 1 N
    · obtain ⟨S, hSunit, hSsa, hSS, _⟩ :=
        exists_metricAdjoint_comp_self_eq (hM j hj.2) (hZ j hj).1 (hZ j hj).2.1 (hZ j hj).2.2
      exact ⟨S, fun _ ↦ ⟨hSunit, hSsa, hSS.symm⟩⟩
    · exact ⟨1, fun h ↦ absurd h hj⟩
  choose Ω hΩ using hstep
  exact ⟨Ω, fun j hj ↦ hΩ j hj⟩

/-- Constructive refactorization of a given composite factor: if `1 ≤ N`, each `Z j`
(`1 ≤ j ≤ N`) is level-`j` strictly positive, and `Ω_tot : E →L[𝕜] E` is any invertible operator
satisfying `Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0`, then there exists `Ω : ℕ → (E →L[𝕜] E)`
such that `descendProd Ω N 0 = Ω_tot` and `IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j`
for every `1 ≤ j ≤ N`. -/
theorem exists_chainedFactorization_eq_of_factor {Z : ℕ → (E →L[𝕜] E)} {N : ℕ} (hN : 1 ≤ N)
    (hZ : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) {Ω_tot : E →L[𝕜] E}
    (hΩunit : IsUnit Ω_tot) (hΩeq : Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0) :
    ∃ Ω : ℕ → (E →L[𝕜] E),
      descendProd Ω N 0 = Ω_tot ∧
        ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j := by
  obtain ⟨Ω₀, hΩ₀⟩ := exists_chainedFactorization_of_isLevelStrictlyPositive hZ
  set P : E →L[𝕜] E := descendProd Ω₀ N 1
  have hPunit : IsUnit P := isUnit_descendProd fun k hk1 hk2 ↦ (hΩ₀ k ⟨by omega, hk2⟩).1
  set Ω : ℕ → (E →L[𝕜] E) := fun j ↦ if j = 1 then Ring.inverse P ∘L Ω_tot else Ω₀ j
  have hPeq : descendProd Ω N 1 = P :=
    descendProd_congr fun k hk1 _ ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (by omega)
  have hprod_tot : descendProd Ω N 0 = Ω_tot := by
    rw [descendProd_eq_mul_succ_right Ω hN, mul_def, hPeq]
    simp only [Ω, ↓reduceIte]
    rw [← comp_assoc, ← mul_def P (Ring.inverse P), Ring.mul_inverse_cancel P hPunit, one_def,
      id_comp]
  have hPgram : P.adjoint ∘L P = levelMetric Z N 1 := by
    let Z' : ℕ → (E →L[𝕜] E) := fun j ↦ if j ≤ 1 then 1 else Z j
    let Ω' : ℕ → (E →L[𝕜] E) := fun j ↦ if j ≤ 1 then 1 else Ω₀ j
    have hM' : ∀ j ≤ N,
        levelMetric Z' N j = if j ≤ 1 then levelMetric Z N 1 else levelMetric Z N j := by
      intro j _
      rw [levelMetric_def, levelMetric_def, levelMetric_def]
      exact descendProd_cutoff_one Z N j
    have hΩ' : ∀ j ∈ Set.Icc 1 N, IsUnit (Ω' j) ∧ Z' j = levelAdjoint Z' N j (Ω' j) ∘L Ω' j := by
      intro j hj
      have hj_ge : 1 ≤ j := hj.1
      by_cases hj1 : j ≤ 1
      · obtain rfl : j = 1 := by omega
        have hM1 : levelMetric Z' N 1 = levelMetric Z N 1 := by simpa using hM' 1 hN
        have hM1unit : IsUnit (levelMetric Z N 1) :=
          (isStrictlyPositive_levelMetric hZ 1 hN).isUnit
        simp only [Ω', Z', le_rfl, ↓reduceIte, isUnit_one, true_and]
        rw [levelAdjoint_def, hM1, metricAdjoint_one_right hM1unit, one_def, id_comp]
      · have hMj : levelMetric Z' N j = levelMetric Z N j := by
          rw [hM' j hj.2, ite_eq_right_iff.mpr fun h ↦ False.elim (hj1 h)]
        have hZj : Z' j = Z j := ite_eq_right_iff.mpr fun h ↦ False.elim (hj1 h)
        have hΩj : Ω' j = Ω₀ j := ite_eq_right_iff.mpr fun h ↦ False.elim (hj1 h)
        rw [hΩj, hZj, levelAdjoint_def, hMj, ← levelAdjoint_def]
        exact ⟨(hΩ₀ j hj).1, (hΩ₀ j hj).2.2⟩
    have hadj' := (adjoint_descendProd_comp_descendProd hΩ').2.1
    have hΩ'prod : descendProd Ω' N 0 = P := by
      rw [descendProd_eq_mul_succ_right Ω' hN, mul_def]
      have h1 : Ω' 1 = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)
      have hcongr : descendProd Ω' N 1 = P :=
        descendProd_congr fun k hk1 _ ↦ ite_eq_right_iff.mpr fun hk ↦
          False.elim (Nat.not_le_of_gt hk1 hk)
      rw [h1, hcongr, one_def, comp_id]
    have hZ'metric : levelMetric Z' N 0 = levelMetric Z N 1 := by
      simpa using hM' 0 (Nat.zero_le N)
    rwa [hΩ'prod, hZ'metric] at hadj'
  have hM1 : IsStrictlyPositive (levelMetric Z N 1) := isStrictlyPositive_levelMetric hZ 1 hN
  refine ⟨Ω, hprod_tot, fun j hj ↦ ?_⟩
  by_cases hj1 : j = 1
  · subst hj1
    refine ⟨hPunit.ringInverse.mul hΩunit, ?_⟩
    rw [levelAdjoint_def, metricAdjoint_def]
    simp only [Ω, ↓reduceIte, adjoint_comp, ← ContinuousLinearMap.ringInverse_adjoint]
    have hPinv_adj : Ring.inverse P.adjoint ∘L P.adjoint = 1 :=
      Ring.inverse_mul_cancel P.adjoint (ContinuousLinearMap.isUnit_adjoint_iff.mpr hPunit)
    calc
      Z 1 = (Ring.inverse (levelMetric Z N 1) ∘L levelMetric Z N 1) ∘L Z 1 := by
            rw [← mul_def (Ring.inverse _), Ring.inverse_mul_cancel _ hM1.isUnit, one_def, id_comp]
      _ = Ring.inverse (levelMetric Z N 1) ∘L (levelMetric Z N 1 ∘L Z 1) := by
            simp only [comp_assoc]
      _ = Ring.inverse (levelMetric Z N 1) ∘L levelMetric Z N 0 := by
            rw [← levelMetric_succ_right Z hN]
      _ = Ring.inverse (levelMetric Z N 1) ∘L (Ω_tot.adjoint ∘L Ω_tot) := by rw [← hΩeq]
      _ = Ring.inverse (levelMetric Z N 1) ∘L
            (Ω_tot.adjoint ∘L ((Ring.inverse P.adjoint ∘L P.adjoint) ∘L
              (P ∘L Ring.inverse P)) ∘L Ω_tot) := by
            rw [hPinv_adj, ← mul_def P (Ring.inverse P), Ring.mul_inverse_cancel P hPunit]
            simp only [one_def, id_comp]
      _ = (Ring.inverse (levelMetric Z N 1) ∘L
            (Ω_tot.adjoint ∘L Ring.inverse P.adjoint) ∘L (P.adjoint ∘L P)) ∘L
            (Ring.inverse P ∘L Ω_tot) := by
            simp only [comp_assoc]
      _ = (Ring.inverse (levelMetric Z N 1) ∘L
            (Ω_tot.adjoint ∘L Ring.inverse P.adjoint) ∘L levelMetric Z N 1) ∘L
            (Ring.inverse P ∘L Ω_tot) := by
            rw [hPgram]
  · simp only [Ω, hj1, ↓reduceIte]
    exact ⟨(hΩ₀ j hj).1, (hΩ₀ j hj).2.2⟩

/-- Equivalence between multi-step Dyson factorizations `Z j = levelAdjoint Z N j (Ω j) ∘L Ω j`
(`1 ≤ j ≤ N`) and composite factorizations `levelMetric Z N 0 = Ω_tot.adjoint ∘L Ω_tot`. -/
theorem chainedFactorization_iff {Z : ℕ → (E →L[𝕜] E)} {N : ℕ} (hN : 1 ≤ N)
    (hZ : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) :
    (∃ Ω : ℕ → (E →L[𝕜] E),
        ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) ↔
      (∃ Ω_tot : E →L[𝕜] E, IsUnit Ω_tot ∧ Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Ω, hΩ⟩
    obtain ⟨hunit, heq, _⟩ := adjoint_descendProd_comp_descendProd hΩ
    exact ⟨descendProd Ω N 0, hunit, heq⟩
  · rintro ⟨Ω_tot, hunit, heq⟩
    obtain ⟨Ω, _, hΩ⟩ := exists_chainedFactorization_eq_of_factor hN hZ hunit heq
    exact ⟨Ω, hΩ⟩

/-- Unrestricted multi-step refactorization equivalence without prior positivity hypotheses on
`Z`. -/
theorem chainedFactorization_iff_unrestricted (Z : ℕ → (E →L[𝕜] E)) {N : ℕ} (hN : 1 ≤ N) :
    (∃ Ω : ℕ → (E →L[𝕜] E),
        ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) ↔
      (∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) ∧
        (∃ Ω_tot : E →L[𝕜] E, IsUnit Ω_tot ∧ Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0) := by
  refine ⟨?_, fun ⟨hZ, htot⟩ ↦ (chainedFactorization_iff hN hZ).mpr htot⟩
  rintro ⟨Ω, hΩ⟩
  obtain ⟨hunit, heq, hZ⟩ := adjoint_descendProd_comp_descendProd hΩ
  exact ⟨hZ, ⟨descendProd Ω N 0, hunit, heq⟩⟩

end ChainedRefactorization

section MatrixBridge

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Descending matrix product `Θ_{(N, j)} = Z N * Z (N - 1) * ... * Z (j + 1)`. -/
def matrixLevelMetric (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) : Matrix n n 𝕜 :=
  descendProd Z N j

/-- Definitional expansion of `matrixLevelMetric`. -/
theorem matrixLevelMetric_def (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) :
    matrixLevelMetric Z N j = descendProd Z N j := rfl

@[simp, grind =]
theorem matrixLevelMetric_self (Z : ℕ → Matrix n n 𝕜) (N : ℕ) :
    matrixLevelMetric Z N N = 1 :=
  descendProd_self Z N

/-- Level-`j` twisted conjugate transpose
`(matrixLevelMetric Z N j)⁻¹ * Λᴴ * matrixLevelMetric Z N j`. -/
def matrixLevelAdjoint (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) (Λ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (matrixLevelMetric Z N j)⁻¹ * Λᴴ * matrixLevelMetric Z N j

/-- Definitional expansion of `matrixLevelAdjoint`. -/
theorem matrixLevelAdjoint_def (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) (Λ : Matrix n n 𝕜) :
    matrixLevelAdjoint Z N j Λ = (matrixLevelMetric Z N j)⁻¹ * Λᴴ * matrixLevelMetric Z N j := rfl

@[simp, grind =]
theorem matrixLevelAdjoint_self (Z : ℕ → Matrix n n 𝕜) (N : ℕ) (Λ : Matrix n n 𝕜) :
    matrixLevelAdjoint Z N N Λ = Λᴴ := by
  simp [matrixLevelAdjoint_def]

/-- Level-`j` positive definiteness of a matrix `Λ` relative to `Z`:
`(matrixLevelMetric Z N j * Λ).PosDef`. -/
def IsMatrixLevelPosDef (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) (Λ : Matrix n n 𝕜) : Prop :=
  (matrixLevelMetric Z N j * Λ).PosDef

/-- Definitional expansion of `IsMatrixLevelPosDef`. -/
theorem isMatrixLevelPosDef_def (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) (Λ : Matrix n n 𝕜) :
    IsMatrixLevelPosDef Z N j Λ = (matrixLevelMetric Z N j * Λ).PosDef := rfl

@[simp, grind =]
theorem isMatrixLevelPosDef_iff (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) (Λ : Matrix n n 𝕜) :
    IsMatrixLevelPosDef Z N j Λ ↔ (matrixLevelMetric Z N j * Λ).PosDef := Iff.rfl

theorem isMatrixLevelPosDef_self_iff (Z : ℕ → Matrix n n 𝕜) (N : ℕ) (Λ : Matrix n n 𝕜) :
    IsMatrixLevelPosDef Z N N Λ ↔ Λ.PosDef := by
  simp [isMatrixLevelPosDef_iff]

/-- Equivalence between `IsStrictlyPositive (Matrix.toEuclideanCLM (𝕜 := 𝕜) A)` and `A.PosDef`. -/
theorem isStrictlyPositive_toEuclideanCLM_iff (A : Matrix n n 𝕜) :
    IsStrictlyPositive (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) ↔ A.PosDef := by
  rw [IsStrictlyPositive.iff_of_unital, ContinuousLinearMap.nonneg_iff_isPositive,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.isPositive_toEuclideanLin_iff,
    MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.posDef_iff_isUnit.mpr h2, fun h ↦ ⟨h.posSemidef, h.isUnit⟩⟩

/-- Compatibility of `Matrix.toEuclideanCLM` with `descendProd`. -/
theorem toEuclideanCLM_descendProd (Z : ℕ → Matrix n n 𝕜) (i j : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (descendProd Z i j) =
      descendProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)) i j := by
  induction i with
  | zero => simp
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [descendProd_succ_left Z hjm, descendProd_succ_left _ hjm, map_mul, ih]
      · rw [descendProd_eq_one_of_le Z (by omega), descendProd_eq_one_of_le _ (by omega), map_one]

/-- Compatibility of `(Matrix.toEuclideanCLM).symm` with `descendProd`. -/
theorem toEuclideanCLM_symm_descendProd
    (Ω : ℕ → (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)) (i j : ℕ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm (descendProd Ω i j) =
      descendProd (fun k ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm (Ω k)) i j := by
  induction i with
  | zero => simp
  | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [descendProd_succ_left Ω hjm, descendProd_succ_left _ hjm, map_mul, ih]
      · rw [descendProd_eq_one_of_le Ω (by omega), descendProd_eq_one_of_le _ (by omega), map_one]

/-- Compatibility of `Matrix.toEuclideanCLM` with `matrixLevelMetric`. -/
theorem toEuclideanCLM_matrixLevelMetric (Z : ℕ → Matrix n n 𝕜) (N j : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (matrixLevelMetric Z N j) =
      levelMetric (fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)) N j :=
  toEuclideanCLM_descendProd Z N j

/-- Compatibility of `Matrix.toEuclideanCLM` with matrix inversion for invertible matrices. -/
theorem toEuclideanCLM_inv {A : Matrix n n 𝕜} (hA : IsUnit A) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) A⁻¹ = Ring.inverse (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact IsUnit.map_ringInverse (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) hA

/-- Compatibility of `Matrix.toEuclideanCLM` with `matrixLevelAdjoint`. -/
theorem toEuclideanCLM_matrixLevelAdjoint {Z : ℕ → Matrix n n 𝕜} {N j : ℕ}
    (hM : IsUnit (matrixLevelMetric Z N j)) (Λ : Matrix n n 𝕜) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (matrixLevelAdjoint Z N j Λ) =
      levelAdjoint (fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)) N j
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) Λ) := by
  rw [matrixLevelAdjoint_def, levelAdjoint_def, metricAdjoint_def, map_mul, map_mul,
    toEuclideanCLM_inv hM, ← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_matrixLevelMetric,
    mul_def, mul_def, comp_assoc]

/-- Equivalence between matrix level-`j` positive definiteness `IsMatrixLevelPosDef` and
operator level-`j` strict positivity `IsLevelStrictlyPositive`. -/
theorem isMatrixLevelPosDef_iff_operator {Z : ℕ → Matrix n n 𝕜} {N : ℕ} :
    (∀ j ∈ Set.Icc 1 N, IsMatrixLevelPosDef Z N j (Z j)) ↔
      (∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive
        (fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)) N j
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z j))) := by
  let Zop : ℕ → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (Z k)
  refine ⟨fun hZ ↦ ?_, fun hZop j hj ↦ ?_⟩
  · have hMpos : ∀ j ≤ N, (matrixLevelMetric Z N j).PosDef := by
      intro j hj
      obtain ⟨d, hd⟩ : ∃ d : ℕ, N = j + d := ⟨N - j, by omega⟩
      subst hd
      induction d generalizing j with
      | zero =>
          rw [add_zero, matrixLevelMetric_self]
          exact Matrix.PosDef.one
      | succ d _ =>
          have h1 : j + 1 ≤ j + (d + 1) := by omega
          have hstep := hZ (j + 1) ⟨by omega, h1⟩
          rwa [isMatrixLevelPosDef_iff, matrixLevelMetric_def,
            ← descendProd_eq_mul_succ_right Z (by omega), ← matrixLevelMetric_def] at hstep
    intro j hj
    have hMj_pd : (matrixLevelMetric Z N j).PosDef := hMpos j hj.2
    have hMj_sp : IsStrictlyPositive (levelMetric Zop N j) := by
      rw [← toEuclideanCLM_matrixLevelMetric]
      exact (isStrictlyPositive_toEuclideanCLM_iff _).mpr hMj_pd
    have hMB_sp : IsStrictlyPositive (levelMetric Zop N j ∘L Zop j) := by
      rw [← toEuclideanCLM_matrixLevelMetric, ← mul_def, ← map_mul]
      exact (isStrictlyPositive_toEuclideanCLM_iff _).mpr (hZ j hj)
    have hBunit_mat : IsUnit (Z j) := by
      have hprod_unit : IsUnit (matrixLevelMetric Z N j * Z j) := (hZ j hj).isUnit
      have hinv : Ring.inverse (matrixLevelMetric Z N j) * (matrixLevelMetric Z N j * Z j) =
          Z j := by
        rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hMj_pd.isUnit, Matrix.one_mul]
      rw [← hinv]
      exact hMj_pd.isUnit.ringInverse.mul hprod_unit
    have hBunit : IsUnit (Zop j) :=
      (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))).mpr hBunit_mat
    have hBsa : IsLevelSelfAdjoint Zop N j (Zop j) := by
      rw [isLevelSelfAdjoint_iff, levelAdjoint_def, metricAdjoint_self_iff hMj_sp.isUnit,
        ← toEuclideanCLM_matrixLevelMetric, Matrix.adjoint_toEuclideanCLM, ← mul_def, ← mul_def,
        ← map_mul, ← map_mul]
      congr 1
      have hherm := (hZ j hj).isHermitian.eq
      rw [Matrix.conjTranspose_mul, hMj_pd.isHermitian.eq] at hherm
      exact hherm
    have hBpos : ∀ x, 0 ≤ RCLike.re (levelInner Zop N j x (Zop j x)) := by
      intro x
      rw [levelInner_def, ← comp_apply]
      simpa [inner_re_symm] using (nonneg_iff_isPositive.mp hMB_sp.nonneg).re_inner_nonneg_right x
    exact ⟨hBsa, hBunit, hBpos⟩
  · have hMsp : IsStrictlyPositive (levelMetric Zop N j) :=
      isStrictlyPositive_levelMetric hZop j hj.2
    have hZj := hZop j hj
    have hMBsp : IsStrictlyPositive (levelMetric Zop N j ∘L Zop j) :=
      isStrictlyPositive_comp_of_metricAdjoint hMsp hZj.1 hZj.2.1 hZj.2.2
    rw [← toEuclideanCLM_matrixLevelMetric, ← mul_def, ← map_mul,
      isStrictlyPositive_toEuclideanCLM_iff] at hMBsp
    exact hMBsp

end MatrixBridge

end Papers.arxiv_2203_02674
