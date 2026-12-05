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

public import Papers.arxiv_2203_02674.DysonComposition

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Non-Commuting Realizations and Joint Consistency for $K = 3, 4$ and Arbitrary $K \ge 2$

Concrete non-Hermitian, non-commuting $2 \times 2$ matrix and bounded-operator realizations on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)` verifying joint consistency of all
main theorems of `arXiv:2203.02674v1`:

* `Papers.arxiv_2203_02674.noncommutingChainMatrix`: explicit non-commuting $2 \times 2$
  matrix hierarchy for any chain length `N ≥ 1` (`K = N + 1 ≥ 2`).
* `Papers.arxiv_2203_02674.noncommutingChain_satisfies_theorem1`: joint satisfaction of
  strict positivity, level-`j` self-adjointness, multi-step Dyson factorization, and similarity
  Hermitization for every `K ≥ 2`.
* `Papers.arxiv_2203_02674.noncommutingChain_charge_nonHermitian`: proof that the charge
  `Z 1` is non-Hermitian in `H_math` (`(Z 1).adjoint ≠ Z 1`) yet observable in `H_phys`
  (`IsLevelSelfAdjoint Z (K - 1) 0 (Z 1)`) for every `K ≥ 3`.
* `Papers.arxiv_2203_02674.noncommutingChain_second_charge_nonObservable`: proof that for
  every `K ≥ 4`, the second charge `D = Z 2` fails to commute with `C = Z 1` and consequently
  is not level-`0` self-adjoint (`¬ IsLevelSelfAdjoint Z (K - 1) 0 (Z 2)`), confirming the
  commutativity threshold in Section 5.2.2.
* `Papers.arxiv_2203_02674.k3_noncommuting_example`,
  `Papers.arxiv_2203_02674.k4_noncommuting_example`,
  `Papers.arxiv_2203_02674.complex_k3_noncommuting_example`: explicit realizations of
  Lemma 1 (`K = 3`), Lemma 2 (`K = 4`), Theorem 3, and complex
  $2 \times 2$ crypto-Hermitian operators.
* `Papers.arxiv_2203_02674.noncommutingChain_deformedHilbert_and_states`,
  `Papers.arxiv_2203_02674.bender_noncommuting_realization`: explicit non-commuting $2 \times 2$
  instantiations of `DeformedHilbert` (`levelSpace`), `dysonUnitaryEquiv`, `physicalRieszDual`,
  `benderMetric`, `pureStateProjector`, and `densityOperator`.

## Source correspondence

* Sections 2–3, 5.2, and Lemma 1, Lemma 2, Theorem 3: joint non-vacuity and
  non-commuting sharpness realizations across `K = 3`, `K = 4`, and general `K ≥ 2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped ComplexOrder InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2203_02674

section NonCommutingRealFamily

/-- Two-dimensional real Euclidean Hilbert space `EuclideanSpace ℝ (Fin 2)`. -/
abbrev E2R := EuclideanSpace ℝ (Fin 2)

/-- Two-by-two real matrix algebra `Matrix (Fin 2) (Fin 2) ℝ`. -/
abbrev M2R := Matrix (Fin 2) (Fin 2) ℝ

private def mat2 (a b c d : ℝ) : M2R :=
  Matrix.of ![![a, b], ![c, d]]

private lemma m2r_mul_eq (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    mat2 a₁₁ a₁₂ a₂₁ a₂₂ * mat2 b₁₁ b₁₂ b₂₁ b₂₂ =
      mat2 (a₁₁ * b₁₁ + a₁₂ * b₂₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₁ * b₁₂ + a₂₂ * b₂₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2r_conjTranspose_eq (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (mat2 a₁₁ a₁₂ a₂₁ a₂₂)ᴴ = mat2 a₁₁ a₂₁ a₁₂ a₂₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma m2r_isUnit_and_inv (A B : M2R) (h1 : A * B = 1) (h2 : B * A = 1) :
    IsUnit A ∧ A⁻¹ = B :=
  ⟨⟨⟨A, B, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩

private lemma m2r_eq_one_of_entries {A : M2R} (h00 : A 0 0 = 1) (h01 : A 0 1 = 0)
    (h10 : A 1 0 = 0) (h11 : A 1 1 = 1) : A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma m2r_shear_mul (m n : ℝ) :
    mat2 1 m 0 1 * mat2 1 n 0 1 = mat2 1 (m + n) 0 1 := by
  rw [m2r_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]; ring

private lemma m2r_q_gram (m : ℝ) :
    (mat2 2 (2 * m) 0 1)ᴴ * mat2 2 (2 * m) 0 1 = mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1) := by
  rw [m2r_conjTranspose_eq, m2r_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2] <;> ring

private lemma m2r_q_gram_isUnit_and_inv (m : ℝ) :
    IsUnit (mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1)) ∧
      (mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1))⁻¹ = mat2 (m ^ 2 + 1 / 4) (-m) (-m) 1 := by
  refine m2r_isUnit_and_inv _ _ ?_ ?_
  · rw [m2r_mul_eq]
    apply m2r_eq_one_of_entries <;> simp [mat2] <;> ring
  · rw [m2r_mul_eq]
    apply m2r_eq_one_of_entries <;> simp [mat2] <;> ring

private lemma m2r_q_gram_inv_mul_succ (m : ℝ) :
    mat2 (m ^ 2 + 1 / 4) (-m) (-m) 1 * mat2 4 (4 * (m + 1)) (4 * (m + 1)) (4 * (m + 1) ^ 2 + 1) =
      mat2 (1 - 4 * m) (1 - 4 * m - 4 * m ^ 2) 4 (4 * m + 5) := by
  rw [m2r_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2] <;> ring

private lemma m2r_tot_isUnit_and_inv (m : ℝ) :
    IsUnit (mat2 2 (2 * m) 0 1) ∧ (mat2 2 (2 * m) 0 1)⁻¹ = mat2 (1 / 2) (-m) 0 1 := by
  refine m2r_isUnit_and_inv _ _ ?_ ?_
  · rw [m2r_mul_eq]
    apply m2r_eq_one_of_entries <;> simp [mat2]
  · rw [m2r_mul_eq]
    apply m2r_eq_one_of_entries <;> simp [mat2]

/-- Step Dyson matrix sequence `Ω_N` of size `2 × 2` over `ℝ` for arbitrary chain depth `N ≥ 1`:
`Ω_N N = diag(2, 1)` and `Ω_N j = Matrix.of ![![1, 1], ![0, 1]]` for `j < N`. -/
def exampleDysonMatrix (N j : ℕ) : M2R :=
  if j = N then Matrix.of ![![2, 0], ![0, 1]] else Matrix.of ![![1, 1], ![0, 1]]

/-- Definitional expansion of `exampleDysonMatrix`. -/
theorem exampleDysonMatrix_def (N j : ℕ) :
    exampleDysonMatrix N j =
      if j = N then Matrix.of ![![2, 0], ![0, 1]] else Matrix.of ![![1, 1], ![0, 1]] := rfl

/-- Step Dyson bounded operator sequence `Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N j)`
on `EuclideanSpace ℝ (Fin 2)`. -/
def exampleDysonOp (N j : ℕ) : E2R →L[ℝ] E2R :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N j)

/-- Definitional expansion of `exampleDysonOp`. -/
theorem exampleDysonOp_def (N j : ℕ) :
    exampleDysonOp N j = Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N j) := rfl

private lemma exampleDysonMatrix_isUnit (N j : ℕ) : IsUnit (exampleDysonMatrix N j) := by
  rw [exampleDysonMatrix_def]
  split_ifs
  · simpa [mat2] using (m2r_tot_isUnit_and_inv 0).1
  · exact (m2r_isUnit_and_inv (mat2 1 1 0 1) (mat2 1 (-1) 0 1)
      (by rw [m2r_shear_mul]; apply m2r_eq_one_of_entries <;> simp [mat2])
      (by rw [m2r_shear_mul]; apply m2r_eq_one_of_entries <;> simp [mat2])).1

private lemma exampleDysonOp_isUnit (N j : ℕ) : IsUnit (exampleDysonOp N j) := by
  rw [exampleDysonOp_def]
  exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))).mpr
    (exampleDysonMatrix_isUnit N j)

private lemma descendProd_exampleDysonMatrix {N j : ℕ} (hj : j ≤ N) :
    descendProd (exampleDysonMatrix N) N j =
      if j = N then 1 else Matrix.of ![![2, 2 * ((N - 1 - j : ℕ) : ℝ)], ![0, 1]] := by
  by_cases hjN : j = N
  · subst hjN
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjN]
    have hrec : ∀ m k : ℕ, k + m + 1 = N →
        descendProd (exampleDysonMatrix N) N k = mat2 2 (2 * (m : ℝ)) 0 1 := by
      intro m
      induction m with
      | zero =>
          intro k hk
          have hkN : N = k + 1 := by omega
          rw [hkN, descendProd_succ_self, exampleDysonMatrix_def,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp [mat2]
      | succ m ih =>
          intro k hk
          have ih' := ih (k + 1) (by omega)
          have hklt : k < N := by omega
          rw [descendProd_eq_mul_succ_right _ hklt, ih']
          have hstep : exampleDysonMatrix N (k + 1) = mat2 1 1 0 1 := by
            rw [exampleDysonMatrix_def, ite_eq_right_iff.mpr (by omega)]
            rfl
          rw [hstep, m2r_mul_eq]
          ext a b
          fin_cases a <;> fin_cases b <;> simp [mat2]; ring
    exact hrec (N - 1 - j) j (by omega)

/-- Explicit non-commuting $2 \times 2$ matrix hierarchy `noncommutingChainMatrix N` for arbitrary
chain depth `N ≥ 1` (`K = N + 1 ≥ 2`), with Hermitized Hamiltonian `diag(1, 3)` at `j = 0` and
multi-step Dyson factorizations `Z j = matrixLevelAdjoint Z N j (Ω j) * Ω j` for `1 ≤ j ≤ N`. -/
def noncommutingChainMatrix (N j : ℕ) : M2R :=
  if j = 0 then
    let Ωtot := descendProd (exampleDysonMatrix N) N 0
    Ωtot⁻¹ * Matrix.of ![![1, 0], ![0, 3]] * Ωtot
  else if j ≤ N then
    let Q := descendProd (exampleDysonMatrix N) N j
    let M := Qᴴ * Q
    M⁻¹ * (exampleDysonMatrix N j)ᴴ * M * exampleDysonMatrix N j
  else 1

/-- Definitional expansion of `noncommutingChainMatrix`. -/
theorem noncommutingChainMatrix_def (N j : ℕ) :
    noncommutingChainMatrix N j =
      if j = 0 then
        let Ωtot := descendProd (exampleDysonMatrix N) N 0
        Ωtot⁻¹ * Matrix.of ![![1, 0], ![0, 3]] * Ωtot
      else if j ≤ N then
        let Q := descendProd (exampleDysonMatrix N) N j
        let M := Qᴴ * Q
        M⁻¹ * (exampleDysonMatrix N j)ᴴ * M * exampleDysonMatrix N j
      else 1 := rfl

/-- Bounded-operator version `noncommutingChainOp N j` on `EuclideanSpace ℝ (Fin 2)`. -/
def noncommutingChainOp (N j : ℕ) : E2R →L[ℝ] E2R :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix N j)

/-- Definitional expansion of `noncommutingChainOp`. -/
theorem noncommutingChainOp_def (N j : ℕ) :
    noncommutingChainOp N j = Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix N j) := rfl

private lemma descendProd_noncommutingChainOp {N : ℕ} :
    ∀ j ≤ N,
      descendProd (noncommutingChainOp N) N j =
        (descendProd (exampleDysonOp N) N j).adjoint ∘L descendProd (exampleDysonOp N) N j ∧
      IsUnit (descendProd (noncommutingChainOp N) N j) := by
  have hrec : ∀ d j : ℕ, j + d = N →
      descendProd (noncommutingChainOp N) N j =
        (descendProd (exampleDysonOp N) N j).adjoint ∘L descendProd (exampleDysonOp N) N j ∧
      IsUnit (descendProd (noncommutingChainOp N) N j) := by
    intro d
    induction d with
    | zero =>
        intro j hj
        have hjN : j = N := by omega
        rw [hjN, descendProd_self, descendProd_self, adjoint_one, one_def, id_comp]
        exact ⟨rfl, isUnit_one⟩
    | succ d ih =>
        intro j hj
        obtain ⟨hM_eq, hM_unit⟩ := ih (j + 1) (by omega)
        have hMmat_unit : IsUnit ((descendProd (exampleDysonMatrix N) N (j + 1))ᴴ *
            descendProd (exampleDysonMatrix N) N (j + 1)) := by
          rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)), map_mul,
            ← Matrix.adjoint_toEuclideanCLM, mul_def, toEuclideanCLM_descendProd]
          exact hM_eq ▸ hM_unit
        have hZ_eq : noncommutingChainOp N (j + 1) =
            Ring.inverse (descendProd (noncommutingChainOp N) N (j + 1)) ∘L
              (exampleDysonOp N (j + 1)).adjoint ∘L
              descendProd (noncommutingChainOp N) N (j + 1) ∘L
              exampleDysonOp N (j + 1) := by
          rw [noncommutingChainOp_def, noncommutingChainMatrix_def,
            ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
          dsimp only
          simp only [map_mul, toEuclideanCLM_inv hMmat_unit, ← Matrix.adjoint_toEuclideanCLM,
            toEuclideanCLM_descendProd, mul_def]
          have hM_op_eq :
              (descendProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N k)) N
                (j + 1)).adjoint ∘L
              descendProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N k)) N
                (j + 1) =
              descendProd (noncommutingChainOp N) N (j + 1) := by
            have heq : (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N k)) =
                exampleDysonOp N := rfl
            rw [heq]
            exact hM_eq.symm
          rw [hM_op_eq]
          simp only [exampleDysonOp_def, comp_assoc]
        have hprod_eq : descendProd (noncommutingChainOp N) N j =
            (descendProd (exampleDysonOp N) N j).adjoint ∘L
              descendProd (exampleDysonOp N) N j := by
          rw [descendProd_eq_mul_succ_right (noncommutingChainOp N) (by omega), mul_def, hZ_eq]
          have hjN : j < N := by omega
          have h1 : descendProd (noncommutingChainOp N) N (j + 1) ∘L
              Ring.inverse (descendProd (noncommutingChainOp N) N (j + 1)) = 1 := by
            rw [← mul_def, Ring.mul_inverse_cancel _ hM_unit]
          calc
            descendProd (noncommutingChainOp N) N (j + 1) ∘L
                (Ring.inverse (descendProd (noncommutingChainOp N) N (j + 1)) ∘L
                  (exampleDysonOp N (j + 1)).adjoint ∘L
                  descendProd (noncommutingChainOp N) N (j + 1) ∘L
                  exampleDysonOp N (j + 1))
                = (descendProd (noncommutingChainOp N) N (j + 1) ∘L
                    Ring.inverse (descendProd (noncommutingChainOp N) N (j + 1))) ∘L
                    (exampleDysonOp N (j + 1)).adjoint ∘L
                    descendProd (noncommutingChainOp N) N (j + 1) ∘L
                    exampleDysonOp N (j + 1) := by simp only [comp_assoc]
            _ = (exampleDysonOp N (j + 1)).adjoint ∘L
                  ((descendProd (exampleDysonOp N) N (j + 1)).adjoint ∘L
                    descendProd (exampleDysonOp N) N (j + 1)) ∘L
                  exampleDysonOp N (j + 1) := by
                  rw [h1, one_def, id_comp, hM_eq]
            _ = (descendProd (exampleDysonOp N) N (j + 1) ∘L
                    exampleDysonOp N (j + 1)).adjoint ∘L
                  (descendProd (exampleDysonOp N) N (j + 1) ∘L
                    exampleDysonOp N (j + 1)) := by
                  rw [adjoint_comp]
                  simp only [comp_assoc]
            _ = (descendProd (exampleDysonOp N) N j).adjoint ∘L
                  descendProd (exampleDysonOp N) N j := by
                  rw [descendProd_eq_mul_succ_right (exampleDysonOp N) hjN, mul_def]
        refine ⟨hprod_eq, ?_⟩
        rw [hprod_eq]
        have hQj : IsUnit (descendProd (exampleDysonOp N) N j) := by
          have heq : exampleDysonOp N = fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
              (exampleDysonMatrix N k) := rfl
          rw [heq, ← toEuclideanCLM_descendProd]
          exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))).mpr
            (isUnit_descendProd fun k _ _ ↦ exampleDysonMatrix_isUnit N k)
        obtain ⟨u, hu⟩ := hQj
        have huadj : IsUnit ((u : E2R →L[ℝ] E2R).adjoint) := by
          refine ⟨⟨(u : E2R →L[ℝ] E2R).adjoint, (↑u⁻¹ : E2R →L[ℝ] E2R).adjoint, ?_, ?_⟩, rfl⟩
          · change (u : E2R →L[ℝ] E2R).adjoint ∘L (↑u⁻¹ : E2R →L[ℝ] E2R).adjoint = 1
            rw [← adjoint_comp, ← mul_def, u.inv_mul, adjoint_one]
          · change (↑u⁻¹ : E2R →L[ℝ] E2R).adjoint ∘L (u : E2R →L[ℝ] E2R).adjoint = 1
            rw [← adjoint_comp, ← mul_def, u.mul_inv, adjoint_one]
        rw [← hu]
        exact huadj.mul u.isUnit
  intro j hj
  exact hrec (N - j) j (by omega)

/-- Joint consistency theorem for arbitrary `K ≥ 2` (`N = K - 1 ≥ 1`): the explicit family
`noncommutingChainOp (K - 1)` with Dyson maps `exampleDysonOp (K - 1)` satisfies every
hypothesis and conclusion of Theorem 3, level-`j` strict positivity,
level-`j` self-adjointness (`0 ≤ j ≤ K - 1`), and Dyson Hermitization to `diag(1, 3)`. -/
theorem noncommutingChain_satisfies_theorem1 {K : ℕ} (hK : 2 ≤ K) :
    let N := K - 1
    let Z := noncommutingChainOp N
    let Ω := exampleDysonOp N
    let Ω_tot := descendProd Ω N 0
    (∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j) ∧
      (∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) ∧
      (∀ j ≤ N, IsLevelSelfAdjoint Z N j (Z j)) ∧
      IsStrictlyPositive (levelMetric Z N 0) ∧
      Ω_tot.adjoint ∘L Ω_tot = levelMetric Z N 0 ∧
      dysonTransform Ω_tot (Z 0) = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![1, 0], ![0, 3]]) ∧
      IsSelfAdjoint (dysonTransform Ω_tot (Z 0)) := by
  dsimp only
  have hK' : 1 ≤ K - 1 := by omega
  set N := K - 1
  set Z := noncommutingChainOp N
  set Ω := exampleDysonOp N
  have hM : ∀ j ≤ N, levelMetric Z N j = (descendProd Ω N j).adjoint ∘L descendProd Ω N j :=
    fun j hj ↦ (descendProd_noncommutingChainOp j hj).1
  have hΩ_step : ∀ j ∈ Set.Icc 1 N, IsUnit (Ω j) ∧ Z j = levelAdjoint Z N j (Ω j) ∘L Ω j := by
    intro j hj
    refine ⟨exampleDysonOp_isUnit N j, ?_⟩
    have hMmat_unit : IsUnit ((descendProd (exampleDysonMatrix N) N j)ᴴ *
        descendProd (exampleDysonMatrix N) N j) := by
      rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)), map_mul,
        ← Matrix.adjoint_toEuclideanCLM, mul_def, toEuclideanCLM_descendProd]
      exact (hM j hj.2) ▸ (descendProd_noncommutingChainOp j hj.2).2
    rw [levelAdjoint_def, metricAdjoint_def, hM j hj.2]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix N j) = _
    have hj0 : j ≠ 0 := by
      have hj1 : 1 ≤ j := hj.1
      omega
    rw [noncommutingChainMatrix_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj.2 h)]
    dsimp only
    simp only [map_mul, toEuclideanCLM_inv hMmat_unit, ← Matrix.adjoint_toEuclideanCLM,
      toEuclideanCLM_descendProd, mul_def]
    simp only [Ω, exampleDysonOp_def, comp_assoc]
    rfl
  obtain ⟨hZpos, hMpos⟩ := dysonStep_implies_isLevelStrictlyPositive hΩ_step
  have hΩtot_mat : IsUnit (descendProd (exampleDysonMatrix N) N 0) :=
    isUnit_descendProd fun k _ _ ↦ exampleDysonMatrix_isUnit N k
  have hΩtot_op : IsUnit (descendProd Ω N 0) := by
    have heq : exampleDysonOp N = fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (exampleDysonMatrix N k) := rfl
    rw [show Ω = exampleDysonOp N from rfl, heq, ← toEuclideanCLM_descendProd]
    exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))).mpr hΩtot_mat
  have hdyson_eq : dysonTransform (descendProd Ω N 0) (Z 0) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3) := by
    rw [dysonTransform_def]
    change descendProd Ω N 0 ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix N 0) ∘L
      Ring.inverse (descendProd Ω N 0) = _
    rw [noncommutingChainMatrix_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    dsimp only
    simp only [map_mul, toEuclideanCLM_inv hΩtot_mat, toEuclideanCLM_descendProd, mul_def]
    have heqΩ : descendProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (exampleDysonMatrix N k)) N 0 =
        descendProd Ω N 0 := rfl
    have hcancel : descendProd Ω N 0 ∘L Ring.inverse (descendProd Ω N 0) = 1 := by
      rw [← mul_def]
      exact Ring.mul_inverse_cancel _ hΩtot_op
    rw [heqΩ]
    calc
      descendProd Ω N 0 ∘L ((Ring.inverse (descendProd Ω N 0) ∘L
          Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3)) ∘L descendProd Ω N 0) ∘L
          Ring.inverse (descendProd Ω N 0)
          = (descendProd Ω N 0 ∘L Ring.inverse (descendProd Ω N 0)) ∘L
              Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3) ∘L
              (descendProd Ω N 0 ∘L Ring.inverse (descendProd Ω N 0)) := by
            simp only [comp_assoc]
      _ = 1 ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3) ∘L 1 := by rw [hcancel]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3) := by simp only [one_def, id_comp, comp_id]
  have hherm_diag : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 1 0 0 3)) := by
    rw [isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM]
    congr 1
    rw [m2r_conjTranspose_eq]
  have hZsa : ∀ j ≤ N, IsLevelSelfAdjoint Z N j (Z j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hherm_thm := (theorem1_hermitization_operators hΩ_step).2.2
      exact hherm_thm.mp (hdyson_eq ▸ hherm_diag)
    · exact (hZpos j ⟨hjpos, hj⟩).1
  refine ⟨hΩ_step, hZpos, hZsa, hMpos 0 (Nat.zero_le N), (hM 0 (Nat.zero_le N)).symm,
    hdyson_eq, hdyson_eq ▸ hherm_diag⟩

private lemma noncommutingChainMatrix_formula {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    noncommutingChainMatrix N j =
      mat2 (1 - 4 * ((N - 1 - j : ℕ) : ℝ))
        (1 - 4 * ((N - 1 - j : ℕ) : ℝ) - 4 * ((N - 1 - j : ℕ) : ℝ) ^ 2)
        4 (4 * ((N - 1 - j : ℕ) : ℝ) + 5) := by
  set m : ℝ := ((N - 1 - j : ℕ) : ℝ)
  have hQ_eq : descendProd (exampleDysonMatrix N) N j = mat2 2 (2 * m) 0 1 := by
    rw [descendProd_exampleDysonMatrix hjN.le, ite_eq_right_iff.mpr (by omega)]
    rfl
  have hM_eq : (descendProd (exampleDysonMatrix N) N j)ᴴ *
      descendProd (exampleDysonMatrix N) N j = mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1) := by
    rw [hQ_eq, m2r_q_gram]
  have hMinv : (mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1))⁻¹ = mat2 (m ^ 2 + 1 / 4) (-m) (-m) 1 :=
    (m2r_q_gram_isUnit_and_inv m).2
  have hΩj : exampleDysonMatrix N j = mat2 1 1 0 1 := by
    rw [exampleDysonMatrix_def, ite_eq_right_iff.mpr (by omega)]
    rfl
  have hconj : (mat2 1 1 0 1)ᴴ * mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1) * mat2 1 1 0 1 =
      mat2 4 (4 * (m + 1)) (4 * (m + 1)) (4 * (m + 1) ^ 2 + 1) := by
    rw [m2r_conjTranspose_eq, m2r_mul_eq, m2r_mul_eq]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mat2] <;> ring
  rw [noncommutingChainMatrix_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hjN.le h)]
  dsimp only
  rw [hM_eq, hMinv, hΩj]
  calc
    mat2 (m ^ 2 + 1 / 4) (-m) (-m) 1 * (mat2 1 1 0 1)ᴴ *
        mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1) * mat2 1 1 0 1
        = mat2 (m ^ 2 + 1 / 4) (-m) (-m) 1 *
            ((mat2 1 1 0 1)ᴴ * mat2 4 (4 * m) (4 * m) (4 * m ^ 2 + 1) * mat2 1 1 0 1) := by
          simp only [Matrix.mul_assoc]
    _ = mat2 (1 - 4 * m) (1 - 4 * m - 4 * m ^ 2) 4 (4 * m + 5) := by
          rw [hconj, m2r_q_gram_inv_mul_succ]

/-- For every `K ≥ 3` (`N = K - 1 ≥ 2`), the charge `Z 1 = noncommutingChainOp (K - 1) 1` is
strictly non-Hermitian in `H_math = R_{K-1}` (`(Z 1).adjoint ≠ Z 1`) yet observable in `H_phys`
(`IsLevelSelfAdjoint Z (K - 1) 0 (Z 1)`). -/
theorem noncommutingChain_charge_nonHermitian {K : ℕ} (hK : 3 ≤ K) :
    let N := K - 1
    let Z := noncommutingChainOp N
    (Z 1).adjoint ≠ Z 1 ∧ IsLevelSelfAdjoint Z N 0 (Z 1) := by
  dsimp only
  set N := K - 1
  have hsat := noncommutingChain_satisfies_theorem1 (K := K) (by omega)
  have hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (noncommutingChainOp N k) :=
    fun k hk ↦ (hsat.2.1 k hk).2.1
  have hobs : IsLevelSelfAdjoint (noncommutingChainOp N) N 0 (noncommutingChainOp N 1) :=
    ((gsp_hamiltonian_and_charge_observable hunits hsat.2.2.1).2.2.1 (by omega)).1
  refine ⟨fun hadj ↦ ?_, hobs⟩
  have hmat_adj : (noncommutingChainMatrix N 1)ᴴ = noncommutingChainMatrix N 1 := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    rw [← Matrix.adjoint_toEuclideanCLM]
    exact hadj
  rw [noncommutingChainMatrix_formula le_rfl (by omega), m2r_conjTranspose_eq] at hmat_adj
  have hentry := congr_fun (congr_fun hmat_adj 0) 1
  simp only [mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero] at hentry
  set m : ℝ := ((N - 1 - 1 : ℕ) : ℝ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  nlinarith

/-- For every `K ≥ 4` (`N = K - 1 ≥ 3`), the second charge `D = noncommutingChainOp (K - 1) 2`
does not commute with `C = noncommutingChainOp (K - 1) 1`, and consequently is provably NOT
observable in `H_phys = R_0` (`¬ IsLevelSelfAdjoint Z (K - 1) 0 (Z 2)`). -/
theorem noncommutingChain_second_charge_nonObservable {K : ℕ} (hK : 4 ≤ K) :
    let N := K - 1
    let Z := noncommutingChainOp N
    ¬ Commute (Z 2) (Z 1) ∧ ¬ IsLevelSelfAdjoint Z N 0 (Z 2) := by
  dsimp only
  set N := K - 1
  have hsat := noncommutingChain_satisfies_theorem1 (K := K) (by omega)
  have hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (noncommutingChainOp N k) :=
    fun k hk ↦ (hsat.2.1 k hk).2.1
  have hnotcomm : ¬ Commute (noncommutingChainOp N 2) (noncommutingChainOp N 1) := by
    intro hcomm
    have hc_mat : noncommutingChainMatrix N 2 * noncommutingChainMatrix N 1 =
        noncommutingChainMatrix N 1 * noncommutingChainMatrix N 2 := by
      apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
      rw [map_mul, map_mul, mul_def, mul_def]
      exact hcomm
    rw [noncommutingChainMatrix_formula (by omega) (by omega),
      noncommutingChainMatrix_formula le_rfl (by omega), m2r_mul_eq, m2r_mul_eq] at hc_mat
    have hentry := congr_fun (congr_fun hc_mat 1) 0
    simp only [mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero] at hentry
    have hm1 : ((N - 1 - 1 : ℕ) : ℝ) = ((N - 1 - 2 : ℕ) : ℝ) + 1 := by
      have hsub : N - 1 - 1 = (N - 1 - 2) + 1 := by omega
      rw [hsub]
      push_cast
      ring
    rw [hm1] at hentry
    linarith
  have hiff : IsLevelSelfAdjoint (noncommutingChainOp N) N 0 (noncommutingChainOp N 2) ↔
      Commute (noncommutingChainOp N 2) (noncommutingChainOp N 1) := by
    have h := gsp_higher_charge_observable_iff (j := 2) (N := N) (by omega) (by omega)
      hunits hsat.2.2.1
    rwa [show 2 - 1 = 1 by rfl, levelMetric_def, descendProd_one_zero] at h
  exact ⟨hnotcomm, fun hobs ↦ hnotcomm (hiff.mp hobs)⟩

/-- Explicit `K = 3` (`N = 2`) non-commuting, non-Hermitian realization of Lemma 1 and the
three-space ISP formalism (`Z 0`, `Z 1`, `Z 2` non-commuting;
`Z 0, Z 1` non-Hermitian in `R_2` yet observable in `R_0`; `Θ_2 = Ω_21† ∘L Ω_21`;
`dysonTransform Ω_21 (Z 0) = diag(1, 3)`). -/
theorem k3_noncommuting_example :
    let Z := noncommutingChainOp 2
    let Ω := exampleDysonOp 2
    let Ω_21 := Ω 2 ∘L Ω 1
    (Z 0).adjoint ≠ Z 0 ∧
      (Z 1).adjoint ≠ Z 1 ∧
      ¬ Commute (Z 2) (Z 1) ∧
      IsUnit Ω_21 ∧
      Z 2 ∘L Z 1 = Ω_21.adjoint ∘L Ω_21 ∧
      IsLevelSelfAdjoint Z 2 0 (Z 0) ∧
      IsLevelSelfAdjoint Z 2 0 (Z 1) ∧
      IsSelfAdjoint (dysonTransform Ω_21 (Z 0)) := by
  dsimp only
  have hsat := noncommutingChain_satisfies_theorem1 (K := 3) (by omega)
  have hcharge := noncommutingChain_charge_nonHermitian (K := 3) (by omega)
  have hΩ21_eq : descendProd (exampleDysonOp 2) 2 0 =
      exampleDysonOp 2 2 ∘L exampleDysonOp 2 1 := by
    rw [descendProd_two_zero, mul_def]
  have hlem1 := lemma1_k3_dysonComposition
    (hsat.1 1 ⟨by omega, by omega⟩) (hsat.1 2 ⟨by omega, by omega⟩)
  have hnotcomm : ¬ Commute (noncommutingChainOp 2 2) (noncommutingChainOp 2 1) := by
    intro hcomm
    have hc_mat : noncommutingChainMatrix 2 2 * noncommutingChainMatrix 2 1 =
        noncommutingChainMatrix 2 1 * noncommutingChainMatrix 2 2 := by
      apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
      rw [map_mul, map_mul, mul_def, mul_def]
      exact hcomm
    have hZ2 : noncommutingChainMatrix 2 2 = mat2 4 0 0 1 := by
      rw [noncommutingChainMatrix_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      dsimp only
      rw [descendProd_self]
      have hΩ2 : exampleDysonMatrix 2 2 = mat2 2 0 0 1 := by
        rw [exampleDysonMatrix_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rfl
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      have h1inv : (1 : M2R)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
      rw [h1inv, Matrix.one_mul, hΩ2, m2r_conjTranspose_eq, m2r_mul_eq]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mat2]; norm_num
    have hZ1 : noncommutingChainMatrix 2 1 = mat2 1 1 4 5 := by
      rw [noncommutingChainMatrix_formula (N := 2) (j := 1) le_rfl (by omega)]
      simp [mat2]
    rw [hZ2, hZ1, m2r_mul_eq, m2r_mul_eq] at hc_mat
    have hentry := congr_fun (congr_fun hc_mat 0) 1
    simp only [mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero] at hentry
    norm_num at hentry
  have hZ0_nonHerm : (noncommutingChainOp 2 0).adjoint ≠ noncommutingChainOp 2 0 := by
    intro hadj
    have hmat : (noncommutingChainMatrix 2 0)ᴴ = noncommutingChainMatrix 2 0 := by
      apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
      rw [← Matrix.adjoint_toEuclideanCLM]
      exact hadj
    have hZ0 : noncommutingChainMatrix 2 0 = mat2 1 (-2) 0 3 := by
      rw [noncommutingChainMatrix_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      dsimp only
      have hΩ21 : descendProd (exampleDysonMatrix 2) 2 0 = mat2 2 2 0 1 := by
        rw [descendProd_exampleDysonMatrix (Nat.zero_le 2), ite_eq_right_iff.mpr (by omega)]
        simp [mat2]
      have hinv22 : (mat2 2 2 0 1)⁻¹ = mat2 (1 / 2) (-1) 0 1 := by
        simpa using (m2r_tot_isUnit_and_inv 1).2
      change _ * mat2 1 0 0 3 * _ = _
      rw [hΩ21, hinv22, m2r_mul_eq, m2r_mul_eq]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mat2]; ring
    rw [hZ0, m2r_conjTranspose_eq] at hmat
    have hentry := congr_fun (congr_fun hmat 0) 1
    simp only [mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero] at hentry
    norm_num at hentry
  refine ⟨hZ0_nonHerm, hcharge.1, hnotcomm, hlem1.1, hlem1.2.2, hsat.2.2.1 0 (by omega),
    hcharge.2, ?_⟩
  rw [← hΩ21_eq]
  exact hsat.2.2.2.2.2.2

/-- Explicit `K = 4` (`N = 3`) non-commuting realization of Lemma 2 and the
four-space GSP formalism (`Z 0`, `Z 1`, `Z 2 ∘L Z 1`, and `Z 3 ∘L Z 2 ∘L Z 1` observable in `R_0`,
while `D = Z 2` does not commute with `C = Z 1` and is not observable in `R_0`). -/
theorem k4_noncommuting_example :
    let Z := noncommutingChainOp 3
    let Ω := exampleDysonOp 3
    let Ω_321 := Ω 3 ∘L Ω 2 ∘L Ω 1
    IsUnit Ω_321 ∧
      Z 3 ∘L Z 2 ∘L Z 1 = Ω_321.adjoint ∘L Ω_321 ∧
      IsLevelSelfAdjoint Z 3 0 (Z 0) ∧
      IsLevelSelfAdjoint Z 3 0 (Z 1) ∧
      IsLevelSelfAdjoint Z 3 0 (Z 2 ∘L Z 1) ∧
      IsLevelSelfAdjoint Z 3 0 (Z 3 ∘L Z 2 ∘L Z 1) ∧
      ¬ IsLevelSelfAdjoint Z 3 0 (Z 2) ∧
      IsSelfAdjoint (dysonTransform Ω_321 (Z 0)) := by
  dsimp only
  have hsat := noncommutingChain_satisfies_theorem1 (K := 4) (by omega)
  have h2not := noncommutingChain_second_charge_nonObservable (K := 4) (by omega)
  have hunits : ∀ k ∈ Set.Icc 1 3, IsUnit (noncommutingChainOp 3 k) :=
    fun k hk ↦ (hsat.2.1 k hk).2.1
  have hk4obs := gsp_k4_charge_observability hunits hsat.2.2.1
  have hlem2 := lemma2_k4_dysonComposition (hsat.1 1 ⟨by omega, by omega⟩)
    (hsat.1 2 ⟨by omega, by omega⟩) (hsat.1 3 ⟨by omega, by omega⟩)
  have hΩ321_eq : descendProd (exampleDysonOp 3) 3 0 =
      exampleDysonOp 3 3 ∘L exampleDysonOp 3 2 ∘L exampleDysonOp 3 1 := by
    rw [descendProd_three_zero, mul_def, mul_def, comp_assoc]
  refine ⟨hlem2.2.2.1, hlem2.2.2.2.2, hk4obs.1.1, hk4obs.1.2.1, hk4obs.1.2.2.1, hk4obs.1.2.2.2,
    h2not.2, ?_⟩
  rw [← hΩ321_eq]
  exact hsat.2.2.2.2.2.2

/-- Concrete instantiation of the Section 2–3 carriers `DeformedHilbert` (`levelSpace`),
`dysonUnitaryEquiv`, `physicalRieszDual` (`levelBra`), `pureStateProjector`, and
`densityOperator` on the non-commuting `K = 3` chain (`noncommutingChainOp 2`). -/
theorem noncommutingChain_deformedHilbert_and_states :
    let Z := noncommutingChainOp 2
    let Ω := exampleDysonOp 2
    let Ω_21 := descendProd Ω 2 0
    let hsat := noncommutingChain_satisfies_theorem1 (K := 3) (by omega)
    let Hphys := levelSpace hsat.2.1 (j := 0) (by omega)
    let U := dysonUnitaryEquiv (Ω := Ω_21) hsat.2.2.2.1
      (theorem1_hermitization_operators hsat.1).1
      hsat.2.2.2.2.1
    let e0 : E2R := EuclideanSpace.single 0 1
    let e1 : E2R := EuclideanSpace.single 1 1
    let ρ := densityOperator Z 2 ({0, 1} : Finset (Fin 2)) (![1 / 3, 2 / 3]) ![e0, e1]
    (∀ x : E2R, levelBra Z 2 0 x =
        physicalRieszDual hsat.2.2.2.1.isUnit x) ∧
      (∀ x y : Hphys, ⟪U x, U y⟫_ℝ = levelInner Z 2 0 x.toKet y.toKet) ∧
      pureStateProjector Z 2 e0 ∘L pureStateProjector Z 2 e0 = pureStateProjector Z 2 e0 ∧
      IsLevelSelfAdjoint Z 2 0 ρ ∧
      LinearMap.trace ℝ E2R ρ.toLinearMap = 1 ∧
      ∀ x : E2R, 0 ≤ RCLike.re (levelInner Z 2 0 x (ρ x)) := by
  dsimp only
  have hsat := noncommutingChain_satisfies_theorem1 (K := 3) (by omega)
  set e0 : E2R := EuclideanSpace.single 0 1
  set e1 : E2R := EuclideanSpace.single 1 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [e0] at h0
  have he1 : e1 ≠ 0 := by
    intro h
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [e1] at h1
  have hp_sum : ∑ k ∈ ({0, 1} : Finset (Fin 2)), (![1 / 3, 2 / 3] : Fin 2 → ℝ) k = 1 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hp_nonneg : ∀ k ∈ ({0, 1} : Finset (Fin 2)), 0 ≤ (![1 / 3, 2 / 3] : Fin 2 → ℝ) k := by
    intro k _
    fin_cases k <;> norm_num
  have hψ_ne : ∀ k ∈ ({0, 1} : Finset (Fin 2)), (![e0, e1] : Fin 2 → E2R) k ≠ 0 := by
    intro k _
    fin_cases k
    · exact he0
    · exact he1
  refine ⟨fun x ↦ levelBra_eq_metricDualEquiv hsat.2.2.2.1.isUnit x, fun x y ↦ ?_,
    pureStateProjector_idem hsat.2.2.2.1 he0,
    isLevelSelfAdjoint_densityOperator hsat.2.2.2.1 _ _ _,
    trace_densityOperator hsat.2.2.2.1 _ _ _ hp_sum hψ_ne,
    densityOperator_inner_nonneg hsat.2.2.2.1 _ _ _ hp_nonneg⟩
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

/-- Concrete non-commuting, indefinite-parity realization of Bender's `Θ = P ∘L C` ansatz
(`isStrictlyPositive_benderMetric` and `isCryptoHermitian_bender_iff_selfAdjoint_parityMul`)
on `EuclideanSpace ℝ (Fin 2)`: `P = mat2 2 1 1 0` (indefinite, `P ≠ 1`) and
`C = H = mat2 1 1 0 (-1)` (non-Hermitian involution). -/
theorem bender_noncommuting_realization :
    let P : E2R →L[ℝ] E2R := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![2, 1], ![1, 0]])
    let C : E2R →L[ℝ] E2R := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![1, 1], ![0, -1]])
    IsSelfAdjoint P ∧
      C.adjoint ≠ C ∧
      IsStrictlyPositive (benderMetric P C) ∧
      IsCryptoHermitian (benderMetric P C) C ∧
      IsSelfAdjoint (P ∘L C) := by
  dsimp only
  set Pmat : M2R := mat2 2 1 1 0
  set Cmat : M2R := mat2 1 1 0 (-1)
  set P : E2R →L[ℝ] E2R := Matrix.toEuclideanCLM (𝕜 := ℝ) Pmat
  set C : E2R →L[ℝ] E2R := Matrix.toEuclideanCLM (𝕜 := ℝ) Cmat
  have hPsa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM]
    congr 1
    rw [m2r_conjTranspose_eq]
  have hCnonHerm : C.adjoint ≠ C := by
    intro heq
    have hm : Cmatᴴ = Cmat := by
      apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
      rw [← Matrix.adjoint_toEuclideanCLM]
      exact heq
    have h01 := congr_fun (congr_fun hm 0) 1
    simp [Cmat, mat2] at h01
  have hPunit : IsUnit P := by
    refine (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))).mpr ?_
    exact (m2r_isUnit_and_inv Pmat (mat2 0 1 1 (-2))
      (by rw [m2r_mul_eq]; apply m2r_eq_one_of_entries <;> simp [mat2])
      (by rw [m2r_mul_eq]; apply m2r_eq_one_of_entries <;> simp [mat2])).1
  have hCsq : C ∘L C = 1 := by
    rw [← mul_def, ← map_mul]
    have hmat : Cmat * Cmat = 1 := by
      rw [m2r_mul_eq]
      apply m2r_eq_one_of_entries <;> simp [mat2]
    rw [hmat, map_one]
  have hCunit : IsUnit C := ⟨⟨C, C, hCsq, hCsq⟩, rfl⟩
  have hPCmat : Pmat * Cmat = mat2 2 1 1 1 := by
    rw [m2r_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]; norm_num
  have hPC_qh : IsCryptoHermitian P C := by
    rw [isCryptoHermitian_iff, Matrix.adjoint_toEuclideanCLM, ← mul_def, ← mul_def, ← map_mul,
      ← map_mul]
    congr 1
    rw [hPCmat, m2r_conjTranspose_eq, m2r_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]; norm_num
  have hpos : ∀ x : E2R, 0 ≤ RCLike.re ⟪x, (P ∘L C) x⟫_ℝ := by
    intro x
    have hcomp : P ∘L C = Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) := by
      rw [← mul_def, ← map_mul, hPCmat]
    rw [hcomp, RCLike.re_to_real]
    have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) x 0 = 2 * x 0 + 1 * x 1 := by
      simpa [Fin.sum_univ_two, mat2] using
        Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) (mat2 2 1 1 1) x 0
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) x 1 = 1 * x 0 + 1 * x 1 := by
      simpa [Fin.sum_univ_two, mat2] using
        Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) (mat2 2 1 1 1) x 1
    change 0 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) x⟫_ℝ
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, inner]
    change 0 ≤ RCLike.re (Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) x 0 * star (x 0)) +
      RCLike.re (Matrix.toEuclideanCLM (𝕜 := ℝ) (mat2 2 1 1 1) x 1 * star (x 1))
    rw [h0, h1]
    simp only [RCLike.re_to_real, star_trivial]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hPC_sp : IsStrictlyPositive (benderMetric P C) :=
    isStrictlyPositive_benderMetric hPsa hPunit hCunit hPC_qh hpos
  have hPH : IsSelfAdjoint (P ∘L C) := hPC_sp.nonneg.isSelfAdjoint
  have hBCC : IsCryptoHermitian (benderMetric P C) C :=
    (isCryptoHermitian_bender_iff_selfAdjoint_parityMul hPsa hCsq (Commute.refl C)).mpr hPH
  exact ⟨hPsa, hCnonHerm, hPC_sp, hBCC, hPH⟩

/-- Complex $2 \times 2$ crypto-Hermitian realization on `EuclideanSpace ℂ (Fin 2)` (`Z 0`, `Z 1`
non-Hermitian and non-commuting, `Θ_2 = Z 2 ∘L Z 1` strictly positive, `Z 0` and `Z 1` observable
in `R_0`, and multi-step Dyson factorization verified in `ℂ`). -/
theorem complex_k3_noncommuting_example :
    let liftC : M2R → Matrix (Fin 2) (Fin 2) ℂ := fun A ↦ A.map (RCLike.ofReal (K := ℂ))
    let ZC : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 j))
    let ΩC : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (exampleDysonMatrix 2 j))
    (∀ j ∈ Set.Icc 1 2, IsUnit (ΩC j) ∧ ZC j = levelAdjoint ZC 2 j (ΩC j) ∘L ΩC j) ∧
      (ZC 1).adjoint ≠ ZC 1 ∧
      IsLevelSelfAdjoint ZC 2 0 (ZC 0) ∧
      IsLevelSelfAdjoint ZC 2 0 (ZC 1) := by
  dsimp only
  set liftC : M2R → Matrix (Fin 2) (Fin 2) ℂ := fun A ↦ A.map (RCLike.ofReal (K := ℂ))
  have hsat := noncommutingChain_satisfies_theorem1 (K := 3) (by omega)
  have hcharge := noncommutingChain_charge_nonHermitian (K := 3) (by omega)
  have hΩ1_mat : IsUnit (exampleDysonMatrix 2 1) ∧
      noncommutingChainMatrix 2 1 =
        matrixLevelAdjoint (noncommutingChainMatrix 2) 2 1 (exampleDysonMatrix 2 1) *
          exampleDysonMatrix 2 1 := by
    refine ⟨exampleDysonMatrix_isUnit 2 1, ?_⟩
    have hM1 : IsUnit (matrixLevelMetric (noncommutingChainMatrix 2) 2 1) := by
      rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)),
        toEuclideanCLM_matrixLevelMetric]
      exact (isStrictlyPositive_levelMetric hsat.2.1 1 (by omega)).isUnit
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    rw [map_mul, mul_def, toEuclideanCLM_matrixLevelAdjoint hM1]
    exact (hsat.1 1 ⟨by omega, by omega⟩).2
  have hΩ2_mat : IsUnit (exampleDysonMatrix 2 2) ∧
      noncommutingChainMatrix 2 2 =
        matrixLevelAdjoint (noncommutingChainMatrix 2) 2 2 (exampleDysonMatrix 2 2) *
          exampleDysonMatrix 2 2 := by
    refine ⟨exampleDysonMatrix_isUnit 2 2, ?_⟩
    have hM2 : IsUnit (matrixLevelMetric (noncommutingChainMatrix 2) 2 2) := by
      rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)),
        toEuclideanCLM_matrixLevelMetric]
      exact (isStrictlyPositive_levelMetric hsat.2.1 2 le_rfl).isUnit
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    rw [map_mul, mul_def, toEuclideanCLM_matrixLevelAdjoint hM2]
    exact (hsat.1 2 ⟨by omega, by omega⟩).2
  have hM1_unit : IsUnit (matrixLevelMetric (noncommutingChainMatrix 2) 2 1) := by
    rw [← MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)),
      toEuclideanCLM_matrixLevelMetric]
    exact (isStrictlyPositive_levelMetric hsat.2.1 1 (by omega)).isUnit
  have hmap_mul : ∀ A B : M2R, liftC (A * B) = liftC A * liftC B := by
    intro A B
    change (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom
    exact Matrix.map_mul
  have hmap_adj : ∀ A : M2R, (liftC A)ᴴ = liftC Aᴴ := by
    intro A
    ext i j
    simp [liftC]
  have hmap_unit : ∀ A : M2R, IsUnit A → IsUnit (liftC A) := by
    intro A hA
    obtain ⟨u, rfl⟩ := hA
    refine ⟨⟨liftC (u : M2R), liftC (↑u⁻¹ : M2R), ?_, ?_⟩, rfl⟩
    · rw [← hmap_mul, u.mul_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [liftC]
    · rw [← hmap_mul, u.inv_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [liftC]
  have hmap_inv : ∀ A : M2R, IsUnit A → (liftC A)⁻¹ = liftC A⁻¹ := by
    intro A hA
    obtain ⟨u, rfl⟩ := hA
    have hinv : (u : M2R)⁻¹ = (↑u⁻¹ : M2R) := Matrix.inv_eq_right_inv u.mul_inv
    rw [hinv]
    have h1 : liftC (u : M2R) * liftC (↑u⁻¹ : M2R) = 1 := by
      rw [← hmap_mul, u.mul_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [liftC]
    exact Matrix.inv_eq_right_inv h1
  have hM1C_unit :
      IsUnit (matrixLevelMetric (fun j ↦ liftC (noncommutingChainMatrix 2 j)) 2 1) := by
    rw [matrixLevelMetric_def, descendProd_two_one]
    exact hmap_unit _ (by simpa [matrixLevelMetric_def, descendProd_two_one] using hM1_unit)
  have hM2C_unit :
      IsUnit (matrixLevelMetric (fun j ↦ liftC (noncommutingChainMatrix 2 j)) 2 2) := by
    rw [matrixLevelMetric_def, descendProd_self]
    exact isUnit_one
  have hstepC : ∀ j ∈ Set.Icc 1 2,
      IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (exampleDysonMatrix 2 j))) ∧
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 j)) =
          levelAdjoint
            (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) 2 j
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (exampleDysonMatrix 2 j))) ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (exampleDysonMatrix 2 j)) := by
    intro j hj
    rcases hj with ⟨hj1, hj2⟩
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))).mpr
        (hmap_unit _ hΩ1_mat.1), ?_⟩
      rw [← toEuclideanCLM_matrixLevelAdjoint hM1C_unit, ← mul_def, ← map_mul]
      congr 1
      have h1eq := hΩ1_mat.2
      rw [matrixLevelAdjoint_def, matrixLevelMetric_def, descendProd_two_one] at h1eq ⊢
      have h1_c := congr_arg liftC h1eq
      rw [hmap_mul, hmap_mul, hmap_mul,
        ← hmap_inv _ (by simpa [matrixLevelMetric_def, descendProd_two_one] using hM1_unit),
        ← hmap_adj] at h1_c
      exact h1_c
    · refine ⟨(MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))).mpr
        (hmap_unit _ hΩ2_mat.1), ?_⟩
      rw [← toEuclideanCLM_matrixLevelAdjoint hM2C_unit, ← mul_def, ← map_mul]
      congr 1
      have h2eq := hΩ2_mat.2
      have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (Matrix.one_mul 1)
      have h1invR : (1 : M2R)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
      rw [matrixLevelAdjoint_def, matrixLevelMetric_def, descendProd_self] at h2eq ⊢
      rw [h1invR, Matrix.one_mul, Matrix.mul_one] at h2eq
      rw [h1inv, Matrix.one_mul, Matrix.mul_one]
      have h2_c := congr_arg liftC h2eq
      rw [hmap_mul, ← hmap_adj] at h2_c
      exact h2_c
  have hZ0_sa : IsLevelSelfAdjoint (noncommutingChainOp 2) 2 0 (noncommutingChainOp 2 0) :=
    hsat.2.2.1 0 (by omega)
  have hZ0_mat_qh : (noncommutingChainMatrix 2 0)ᴴ *
      matrixLevelMetric (noncommutingChainMatrix 2) 2 0 =
      matrixLevelMetric (noncommutingChainMatrix 2) 2 0 * noncommutingChainMatrix 2 0 := by
    have hunits2 : ∀ k ∈ Set.Icc 1 2, IsUnit (noncommutingChainOp 2 k) :=
      fun k hk ↦ (hsat.2.1 k hk).2.1
    have hqh := (observability_iff_cryptoHermitian hunits2 (noncommutingChainOp 2 0)).mp hZ0_sa
    rw [isCryptoHermitian_iff] at hqh
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    rw [map_mul, map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_def, mul_def,
      toEuclideanCLM_matrixLevelMetric]
    exact hqh
  have hZ0C_qh : IsCryptoHermitian
      (levelMetric
        (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) 2 0)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 0))) := by
    rw [isCryptoHermitian_iff, ← toEuclideanCLM_matrixLevelMetric, Matrix.adjoint_toEuclideanCLM,
      ← mul_def, ← mul_def, ← map_mul, ← map_mul, matrixLevelMetric_def, descendProd_two_zero]
    congr 1
    rw [matrixLevelMetric_def, descendProd_two_zero] at hZ0_mat_qh
    have h0_c := congr_arg liftC hZ0_mat_qh
    rw [hmap_mul, hmap_mul, ← hmap_adj, hmap_mul, hmap_mul] at h0_c
    exact h0_c
  have hunitsC : ∀ k ∈ Set.Icc 1 2,
      IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) := by
    intro k hk
    have hZk := (hsat.2.1 k hk).2.1
    have hZk_mat : IsUnit (noncommutingChainMatrix 2 k) :=
      (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))).mp hZk
    exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))).mpr
      (hmap_unit _ hZk_mat)
  have hZ0C_obs : IsLevelSelfAdjoint
      (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) 2 0
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 0))) :=
    (observability_iff_cryptoHermitian hunitsC _).mpr hZ0C_qh
  have hZ1C_obs : IsLevelSelfAdjoint
      (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) 2 0
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 1))) := by
    have h1sa : IsLevelSelfAdjoint
        (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 k))) 2 1
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 1))) := by
      have hsp := (adjoint_descendProd_comp_descendProd hstepC).2.2 1 ⟨by omega, by omega⟩
      exact hsp.1
    exact (isp_charge_and_hamiltonian_observable
      (hunitsC 2 ⟨by omega, by omega⟩) (hunitsC 1 ⟨by omega, by omega⟩) h1sa hZ0C_obs).2.1
  have hZ1C_nonHerm :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 1))).adjoint ≠
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftC (noncommutingChainMatrix 2 1)) := by
    intro hadj
    apply hcharge.1
    have hmatC : (liftC (noncommutingChainMatrix 2 1))ᴴ = liftC (noncommutingChainMatrix 2 1) := by
      apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
      rw [← Matrix.adjoint_toEuclideanCLM]
      exact hadj
    rw [hmap_adj] at hmatC
    have hmatR : (noncommutingChainMatrix 2 1)ᴴ = noncommutingChainMatrix 2 1 := by
      ext i j
      exact RCLike.ofReal_inj.mp (congr_fun (congr_fun hmatC i) j)
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix 2 1)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (noncommutingChainMatrix 2 1)
    rw [Matrix.adjoint_toEuclideanCLM, hmatR]
  exact ⟨hstepC, hZ1C_nonHerm, hZ0C_obs, hZ1C_obs⟩

end NonCommutingRealFamily

end Papers.arxiv_2203_02674
