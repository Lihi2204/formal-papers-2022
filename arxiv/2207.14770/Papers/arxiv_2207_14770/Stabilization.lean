module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_14770.Defs

import PaperLib.Optimization.Conic.MatrixSLemma

/-!
# Data-Driven Quadratic Stabilization LMI Equivalence

Formalizes Theorem 3.3 and the multi-agent trajectory bridge of
Eising and Cortés (`arXiv:2207.14770v1`, 2022-07-29), Sections 2–3:

1. **Multi-agent dynamics equivalence**: `networkSystem_step_iff` relates the per-agent networked
   difference equations `x_i(t+1) = ∑_j A_{ij} x_j(t) + B_i u_i(t) + w_i(t)` to the global
   state-space form `\eqref{eq:system}` with `networkInputMatrix`.
2. **LMI sufficiency for a fixed `(P, L)` pair**: `isQuadraticallyStabilizingFor_of_stabLMI` shows
   that any solution `(P, L, α, β)` of `\eqref{eq:lmi stab}` with `P.PosDef`, `0 ≤ α`, `0 < β`
   produces the quadratically stabilizing gain `K = L * P⁻¹` for all systems in `Σ`, and
   `isSchurStable_of_stabLMI` records closed-loop Schur stability of `A + B * (L * P⁻¹)`.
3. **Fixed-`(K, P)` and existential LMI equivalences (Theorem 3.3)**:
   `isQuadraticallyStabilizingFor_iff_exists_stabLMI` characterizes when a fixed pair `(K, P)`
   quadratically stabilizes `Σ` via `\eqref{eq:lmi stab}` with `L = K * P`, and
   `isInformativeForQuadStab_iff_exists_stabLMI` proves Theorem 3.3 without any Slater condition
   under the standing noise-model hypotheses (`Φ.IsSymm`, `(-Φ.toBlocks₂₂).PosDef`, and
   `(consistentMatrices Φ B X_plus X_minus U_minus).Nonempty`), together with the trajectory
   corollary `isInformativeForQuadStab_iff_exists_stabLMI_of_traj`.
4. **Non-vacuity and sharpness**: `exists_stabLMI_witness_fin_two` constructs a non-trivial unstable
   `2 × 2` system stabilized via `stabLMI`, and
   `exists_empty_consistentMatrices_stabLMI_sharpness` proves necessity of nonemptiness of `Σ` for
   LMI feasibility.

## Main declarations

- `Papers.arxiv_2207_14770.networkSystem_step_iff`
- `Papers.arxiv_2207_14770.isQuadraticallyStabilizingFor_of_stabLMI`
- `Papers.arxiv_2207_14770.isSchurStable_of_stabLMI`
- `Papers.arxiv_2207_14770.isQuadraticallyStabilizingFor_iff_exists_stabLMI`
- `Papers.arxiv_2207_14770.isInformativeForQuadStab_iff_exists_stabLMI`
- `Papers.arxiv_2207_14770.isInformativeForQuadStab_iff_exists_stabLMI_of_traj`
- `Papers.arxiv_2207_14770.exists_stabLMI_witness_fin_two`
- `Papers.arxiv_2207_14770.exists_empty_consistentMatrices_stabLMI_sharpness`

## Source correspondence

Formalizes `\eqref{eq:system}` (Section 2, ) and Theorem 3.3
(, `\eqref{eq:lmi stab}`, Section 3, ) of
`arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

In Section 3's compiled Theorem 3.3, the standing paper assumption that a generating trajectory
exists (so `Σ.Nonempty`) is stated explicitly.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14770

/-! ### Multi-agent dynamics equivalence -/

section NetworkSystem

/-- The global networked discrete-time state update
`x(t + 1) = A_s x(t) + blockdiag(B₁, ..., B_r) u(t) + w(t)` holds if and only if each agent
`i` satisfies `x_i(t + 1) = ∑ j, A_{ij} x_j(t) + B_i u_i(t) + w_i(t)`. -/
theorem networkSystem_step_iff {r T : ℕ} {ni mi : Fin r → ℕ}
    (A : Matrix ((i : Fin r) × Fin (ni i)) ((j : Fin r) × Fin (ni j)) ℝ)
    (B : ∀ i : Fin r, Matrix (Fin (ni i)) (Fin (mi i)) ℝ)
    (x : Fin (T + 1) → ((i : Fin r) × Fin (ni i)) → ℝ)
    (u : Fin T → ((i : Fin r) × Fin (mi i)) → ℝ)
    (w : Fin T → ((i : Fin r) × Fin (ni i)) → ℝ) :
    (∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + networkInputMatrix B *ᵥ u t + w t) ↔
      ∀ (t : Fin T) (i : Fin r) (a : Fin (ni i)),
        x t.succ ⟨i, a⟩ =
          (∑ j : Fin r, ((Matrix.of fun b c ↦ A ⟨i, b⟩ ⟨j, c⟩) *ᵥ
              fun c ↦ x t.castSucc ⟨j, c⟩) a) +
            (B i *ᵥ fun b ↦ u t ⟨i, b⟩) a + w t ⟨i, a⟩ := by
  refine forall_congr' fun t ↦ ?_
  rw [funext_iff, Sigma.forall]
  refine forall_congr' fun i ↦ forall_congr' fun a ↦ ?_
  have hA : (A *ᵥ x t.castSucc) ⟨i, a⟩ =
      ∑ j : Fin r, ((Matrix.of fun b c ↦ A ⟨i, b⟩ ⟨j, c⟩) *ᵥ
        fun c ↦ x t.castSucc ⟨j, c⟩) a := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma, Matrix.of_apply]
  have hB : (networkInputMatrix B *ᵥ u t) ⟨i, a⟩ = (B i *ᵥ fun b ↦ u t ⟨i, b⟩) a := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp only [networkInputMatrix_apply_eq]
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [networkInputMatrix_apply_ne B a b hj.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp only [Pi.add_apply, hA, hB]

end NetworkSystem

/-! ### LMI Sufficiency and Equivalence for Quadratic Stabilization -/

section StabilizationLMI

variable {n m T : Type*}

private lemma isSymm_lyapQuadMatrix [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P)).IsSymm := by
  simp only [IsSymm, fromBlocks_transpose, transpose_sub, transpose_neg, transpose_mul,
    transpose_transpose, hP.eq, Matrix.mul_assoc]

private lemma quadMatForm_lyap_eq [Fintype n] [Fintype m] [DecidableEq n]
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (P : Matrix n n ℝ) (Z : Matrix n n ℝ) :
    quadMatForm
        (fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P)) Z =
      P - (Zᵀ + B * K) * P * (Zᵀ + B * K)ᵀ := by
  rw [lyapunovDiff_eq_qmi B K P Zᵀ, transpose_transpose, quadMatForm_def]

/-- **LMI sufficiency for quadratic stabilization**: if `P` is positive definite, `α ≥ 0`,
`β > 0`, and `stabLMI N B P L α β` is positive semidefinite, then `K := L * P⁻¹` and `P`
quadratically stabilize every system `A ∈ consistentMatrices Φ B X_plus X_minus U_minus`. -/
theorem isQuadraticallyStabilizingFor_of_stabLMI [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {P : Matrix n n ℝ} {L : Matrix m n ℝ} {α β : ℝ}
    (hP : P.PosDef) (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef) :
    IsQuadraticallyStabilizingFor B
      (consistentMatrices Φ B X_plus X_minus U_minus) (L * P⁻¹) P := by
  refine ⟨hP, fun A hA ↦ ?_⟩
  let N := dataInfoMatrix Φ B X_plus X_minus U_minus
  have hSchur :
      (fromBlocks (P - β • (1 : Matrix n n ℝ) - B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
        (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) - α • N).PosSemidef :=
    (stabLMI_posSemidef_iff_schur B hP L α β).mp hLMI
  let K := L * P⁻¹
  let M : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P)
  have hM_sym : M.IsSymm := isSymm_lyapQuadMatrix B K (isHermitian_iff_isSymm.mp hP.isHermitian)
  have hMeq : M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 =
      fromBlocks (P - β • (1 : Matrix n n ℝ) - B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
        (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) - α • N := by
    ext (i | i) (j | j) <;> simp [M, K, sub_eq_add_neg]; ring
  have hNA : (quadMatForm N Aᵀ).PosSemidef := by
    rw [quadMatForm_def]
    exact (mem_consistentMatrices_iff_qmi Φ B X_plus X_minus U_minus A).mp hA
  have hMZ : (quadMatForm M Aᵀ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hM_sym.quadMatForm Aᵀ))
      fun x hx ↦ ?_
    have hLMI_psd : (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
      rwa [hMeq]
    have hnonneg := hLMI_psd.dotProduct_mulVec_nonneg (x ⊕ᵥ (Aᵀ *ᵥ x))
    have hNnn : 0 ≤ x ⬝ᵥ quadMatForm N Aᵀ *ᵥ x := by
      simpa only [star_trivial] using hNA.dotProduct_mulVec_nonneg x
    have hblock :
        (x ⊕ᵥ (Aᵀ *ᵥ x)) ⬝ᵥ fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 *ᵥ (x ⊕ᵥ (Aᵀ *ᵥ x)) =
          β * (x ⬝ᵥ x) := by
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [smul_mulVec, one_mulVec, zero_mulVec, add_zero, dotProduct_zero,
        dotProduct_smul, smul_eq_mul]
      rfl
    have hexp :
        (x ⊕ᵥ (Aᵀ *ᵥ x)) ⬝ᵥ
            (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) *ᵥ (x ⊕ᵥ (Aᵀ *ᵥ x)) =
          x ⬝ᵥ quadMatForm M Aᵀ *ᵥ x - α * (x ⬝ᵥ quadMatForm N Aᵀ *ᵥ x) - β * (x ⬝ᵥ x) := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← dotProduct_quadMatForm_mulVec, hblock]
    rw [star_trivial, hexp] at hnonneg
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    rw [star_trivial]
    nlinarith [mul_nonneg hα hNnn, mul_pos hβ hxx]
  have hlyap : quadMatForm M Aᵀ = P - (A + B * K) * P * (A + B * K)ᵀ := by
    rw [quadMatForm_lyap_eq, transpose_transpose]
  rwa [← hlyap]

/-- Every solution `(P, L, α, β)` of `\eqref{eq:lmi stab}` with `P.PosDef`, `0 ≤ α`, `0 < β`
renders `A + B * (L * P⁻¹)` Schur stable for all `A ∈ consistentMatrices Φ B X_plus X_minus
U_minus`. -/
theorem isSchurStable_of_stabLMI [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {P : Matrix n n ℝ} {L : Matrix m n ℝ} {α β : ℝ}
    (hP : P.PosDef) (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef)
    {A : Matrix n n ℝ} (hA : A ∈ consistentMatrices Φ B X_plus X_minus U_minus) :
    (A + B * (L * P⁻¹)).IsSchurStable :=
  (isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI).isSchurStable hA

/-- **Fixed-`(K, P)` LMI equivalence**: under the standing noise-model assumptions (`Φ.IsSymm`,
`(-Φ.toBlocks₂₂).PosDef`, and `(consistentMatrices Φ B X_plus X_minus U_minus).Nonempty`), a fixed
pair `(K, P)` quadratically stabilizes all consistent systems if and only if `P.PosDef` and there
exist `α ≥ 0, β > 0` satisfying `\eqref{eq:lmi stab}` with `L = K * P`. -/
theorem isQuadraticallyStabilizingFor_iff_exists_stabLMI [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm)
    (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty)
    (K : Matrix m n ℝ) (P : Matrix n n ℝ) :
    IsQuadraticallyStabilizingFor B (consistentMatrices Φ B X_plus X_minus U_minus) K P ↔
      P.PosDef ∧ ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P (K * P) α β).PosSemidef := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · refine ⟨fun ⟨hP, _⟩ ↦ ⟨hP, 0, le_rfl, 1, zero_lt_one, ?_⟩,
        fun ⟨hP, _⟩ ↦ ⟨hP, fun A _ ↦ ?_⟩⟩
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · rw [isHermitian_iff_isSymm]; ext i; exact isEmptyElim i
      · rw [Subsingleton.elim v 0]; simp
    · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
      · rw [isHermitian_iff_isSymm]; ext i; exact isEmptyElim i
      · exact absurd (Subsingleton.elim x 0) hx
  · refine ⟨fun ⟨hP, hstab⟩ ↦ ?_, fun ⟨hP, α, hα, β, hβ, hLMI⟩ ↦ ?_⟩
    · let _ : Invertible P := hP.isUnit.invertible
      let H₁₁ : Matrix n n ℝ := 1
      let H₁₂ : Matrix n T ℝ := X_plus - B * U_minus
      let H₂₂ : Matrix n T ℝ := -X_minus
      let M : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
        fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P)
      have hM_sym : M.IsSymm := isSymm_lyapQuadMatrix B K (isHermitian_iff_isSymm.mp hP.isHermitian)
      have hM₂₂ : (-M.toBlocks₂₂).PosDef := by
        change (-(-P)).PosDef; rwa [neg_neg]
      obtain ⟨A₀, hA₀⟩ := hne
      have hne_Z : ∃ Z₀ : Matrix n n ℝ,
          (quadMatForm (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ)
            Z₀).PosSemidef := by
        refine ⟨A₀ᵀ, ?_⟩
        rw [← dataInfoMatrix_def Φ B X_plus X_minus U_minus, quadMatForm_def]
        exact (mem_consistentMatrices_iff_qmi Φ B X_plus X_minus U_minus A₀).mp hA₀
      have himp : ∀ Z : Matrix n n ℝ,
          (quadMatForm (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ)
            Z).PosSemidef →
          (quadMatForm M Z).PosDef := fun Z hNZ ↦ by
        rw [← dataInfoMatrix_def Φ B X_plus X_minus U_minus, quadMatForm_def] at hNZ
        have hmem : Zᵀ ∈ consistentMatrices Φ B X_plus X_minus U_minus := by
          rw [mem_consistentMatrices_iff_qmi]
          simpa only [transpose_transpose] using hNZ
        have hpos := hstab Zᵀ hmem
        rwa [quadMatForm_lyap_eq]
      obtain ⟨α, hα, β, hβ, hSL⟩ :=
        (sLemma_matrix_of_factor_iff hM_sym hM₂₂ hΦ hΦ₂₂ H₁₁ H₁₂ H₂₂ hne_Z).mp himp
      rw [← dataInfoMatrix_def Φ B X_plus X_minus U_minus] at hSL
      refine ⟨hP, α, hα, β, hβ, ?_⟩
      rw [stabLMI_posSemidef_iff_schur B hP (K * P) α β]
      have hKP : (K * P) * P⁻¹ = K := by
        rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      have heq :
          fromBlocks (P - β • (1 : Matrix n n ℝ) - B * ((K * P) * P⁻¹) * P * ((K * P) * P⁻¹)ᵀ * Bᵀ)
              (-(B * ((K * P) * P⁻¹) * P)) (-(P * ((K * P) * P⁻¹)ᵀ * Bᵀ)) (-P) -
            α • dataInfoMatrix Φ B X_plus X_minus U_minus =
          M - α • dataInfoMatrix Φ B X_plus X_minus U_minus -
            fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
        rw [hKP]
        ext (i | i) (j | j) <;> simp [M, sub_eq_add_neg]; ring
      rwa [heq]
    · let _ : Invertible P := hP.isUnit.invertible
      have hKP : (K * P) * P⁻¹ = K := by
        rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      simpa only [hKP] using isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI

/-- **Theorem 3.3 (LMI conditions for quadratic stabilization, )**:
under the standing Section 3 assumptions (`Φ.IsSymm`, `(-Φ.toBlocks₂₂).PosDef`, and
`(consistentMatrices Φ B X_plus X_minus U_minus).Nonempty`), data `(U_minus, X_minus, X_plus)` are
informative for quadratic stabilization if and only if there exist `P.PosDef`, `L`, `α ≥ 0`, and
`β > 0` satisfying `\eqref{eq:lmi stab}`. -/
theorem isInformativeForQuadStab_iff_exists_stabLMI [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm)
    (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    IsInformativeForQuadStab Φ B X_plus X_minus U_minus ↔
      ∃ P : Matrix n n ℝ, ∃ L : Matrix m n ℝ, ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef := by
  constructor
  · rintro ⟨K, P, hKP⟩
    obtain ⟨hP, α, hα, β, hβ, hLMI⟩ :=
      (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K P).mp hKP
    exact ⟨P, K * P, α, hα, β, hβ, hP, hLMI⟩
  · rintro ⟨P, L, α, hα, β, hβ, hP, hLMI⟩
    exact ⟨L * P⁻¹, P, isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩

/-- **Trajectory specialization of Theorem 3.3**: when data
`(trajPlus x, trajMinus x, inputMinus u)` are generated by a system `A_s` with unmeasured noise `w`
satisfying `Φ`, nonemptiness of `Σ` holds automatically, yielding the full LMI equivalence for
quadratic stabilization. -/
theorem isInformativeForQuadStab_iff_exists_stabLMI_of_traj [Fintype n] [Fintype m]
    [DecidableEq n] {T : ℕ} {Φ : Matrix (n ⊕ Fin T) (n ⊕ Fin T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (A_s : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) (w : Fin T → n → ℝ)
    (hstep : ∀ t : Fin T, x t.succ = A_s *ᵥ x t.castSucc + B *ᵥ u t + w t)
    (hnoise : satisfiesNoiseModel Φ (noiseMinus w)) :
    IsInformativeForQuadStab Φ B (trajPlus x) (trajMinus x) (inputMinus u) ↔
      ∃ P : Matrix n n ℝ, ∃ L : Matrix m n ℝ, ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧
        (stabLMI (dataInfoMatrix Φ B (trajPlus x) (trajMinus x) (inputMinus u))
          B P L α β).PosSemidef :=
  isInformativeForQuadStab_iff_exists_stabLMI hΦ hΦ₂₂
    ⟨A_s, mem_consistentMatrices_of_traj A_s B x u w hstep hnoise⟩

end StabilizationLMI

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-trivial `Fin 2` non-vacuity witness for Theorem 3.3**: for the unstable open-loop matrix
`A_s = !![0, 2; 2, 0]` (`B = 1`), exact trajectory `x(0) = ![1, 0]`, `u(0) = ![0, -1]`,
`x(1) = ![0, 1]`, `u(1) = ![0, 0]`, `x(2) = ![2, 0]`, and energy bound
`W * Wᵀ ≤ (1 / 10000) • 1`, `P = 2 • 1`, `L = -(4 • !![0, 1; 1, 0])`, `α = 4`, `β = 1`
satisfy `\eqref{eq:lmi stab}`, certifying informativity and stabilizing gain `K = L * P⁻¹`. -/
theorem exists_stabLMI_witness_fin_two :
    let As : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (-1)
    let x : Fin 3 → Fin 2 → ℝ :=
      fun t i ↦ match t with
        | 0 => if i = 0 then 1 else 0
        | 1 => if i = 0 then 0 else 1
        | 2 => if i = 0 then 2 else 0
    let u : Fin 2 → Fin 2 → ℝ :=
      fun t i ↦ match t with
        | 0 => if i = 0 then 0 else -1
        | 1 => 0
    let w : Fin 2 → Fin 2 → ℝ := 0
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel Φ (noiseMinus w) ∧
      ¬ As.IsSchurStable ∧
      IsInformativeForQuadStab Φ B (trajPlus x) (trajMinus x) (inputMinus u) ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧
        (stabLMI (dataInfoMatrix Φ B (trajPlus x) (trajMinus x) (inputMinus u))
          B P L α β).PosSemidef := by
  dsimp only
  let As : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    noiseMatrix ((1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (-1)
  let x : Fin 3 → Fin 2 → ℝ :=
    fun t i ↦ match t with
      | 0 => if i = 0 then 1 else 0
      | 1 => if i = 0 then 0 else 1
      | 2 => if i = 0 then 2 else 0
  let u : Fin 2 → Fin 2 → ℝ :=
    fun t i ↦ match t with
      | 0 => if i = 0 then 0 else -1
      | 1 => 0
  let w : Fin 2 → Fin 2 → ℝ := 0
  have hΦ : Φ.IsSymm := by
    rw [noiseMatrix_isSymm_iff]
    exact ⟨isSymm_one.smul _, isSymm_one.neg⟩
  have hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef
    rw [neg_neg]
    exact PosDef.one
  have hstep : ∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t := fun t ↦ by
    fin_cases t <;> ext i <;> fin_cases i <;>
      simp [As, B, x, u, w, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hnoise : satisfiesNoiseModel Φ (noiseMinus w) := by
    rw [← satisfiesNoiseModel_energyBound_iff]
    have hW : noiseMinus w = 0 := by ext; simp [w]
    rw [hW, Matrix.zero_mul, Matrix.le_iff, sub_zero]
    exact PosSemidef.one.smul (by norm_num)
  have hAs_unstab : ¬ As.IsSchurStable := by
    intro hstab
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ((As ^ k) *ᵥ ![1, 0]) 0) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (As ^ k) 0 0) Filter.atTop (nhds 0) :=
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hstab) 0) 0)
      refine h0.congr fun k ↦ ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have hpow : ∀ k : ℕ, (As ^ (2 * k)) 0 0 = 4 ^ k := by
      intro k
      have hsq : As ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [As, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [pow_mul, hsq, smul_pow, one_pow]
      simp
    have h2k : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have heven : Filter.Tendsto (fun k : ℕ ↦ ((As ^ (2 * k)) *ᵥ ![1, 0]) 0) Filter.atTop
        (nhds 0) :=
      hlim.comp h2k
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ((As ^ (2 * k)) *ᵥ ![1, 0]) 0 := fun k ↦ by
      have hval : ((As ^ (2 * k)) *ᵥ ![1, 0]) 0 = 4 ^ k := by
        simp [mulVec, dotProduct, Fin.sum_univ_two, hpow k]
      rw [hval]
      exact one_le_pow₀ (by norm_num)
    have hle0 := ge_of_tendsto heven (Filter.Eventually.of_forall hge1)
    norm_num at hle0
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := (-4 : ℝ) • S
  have hP : P.PosDef := PosDef.one.smul (by norm_num)
  have hXm : trajMinus x = 1 := by
    ext i t; fin_cases i <;> fin_cases t <;> simp [x]
  have hXpU : trajPlus x - B * inputMinus u = As := by
    ext i t; fin_cases i <;> fin_cases t <;> simp [As, B, x, u]; norm_num
  have hLMI :
      (stabLMI (dataInfoMatrix Φ B (trajPlus x) (trajMinus x) (inputMinus u))
        B P L 4 1).PosSemidef := by
    rw [stabLMI_posSemidef_iff_schur B hP L 4 1]
    have hPinv : P⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp [P]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hK : L * P⁻¹ = (-2 : ℝ) • S := by
      dsimp [L]; rw [hPinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
    have hST : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    have hN_eq :
        dataInfoMatrix Φ B (trajPlus x) (trajMinus x) (inputMinus u) =
          fromBlocks (((1 / 10000 : ℝ) - 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            As As (-1) := by
      rw [dataInfoMatrix_def, hXm, hXpU]
      dsimp [Φ]; rw [noiseMatrix_def]
      rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg, transpose_one,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;>
          simp [As, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · fin_cases i <;> fin_cases j <;> simp [As]
      · fin_cases i <;> fin_cases j <;> simp [As]
      · simp
    have hschur_eq :
        fromBlocks (P - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
          (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) -
          (4 : ℝ) • dataInfoMatrix Φ B (trajPlus x) (trajMinus x) (inputMinus u) =
          fromBlocks ((9 - 1 / 2500 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            ((-4 : ℝ) • S) ((-4 : ℝ) • S) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hN_eq, hK, transpose_smul, hST]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [B, P, S, As, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hschur_eq]
    have hSymm :
        (fromBlocks ((9 - 1 / 2500 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-4 : ℝ) • S) ((-4 : ℝ) • S) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsSymm := by
      rw [IsSymm, fromBlocks_transpose, transpose_smul, transpose_one, transpose_smul, hST,
        transpose_smul, transpose_one]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
    rw [star_trivial]
    have hv : v = (v ∘ Sum.inl) ⊕ᵥ (v ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_rhs => arg 1; rw [hv]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    have hmul :
        (v ∘ Sum.inl) ⬝ᵥ (((9 - 1 / 2500 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
              (v ∘ Sum.inl) + ((-4 : ℝ) • S) *ᵥ (v ∘ Sum.inr)) +
            (v ∘ Sum.inr) ⬝ᵥ (((-4 : ℝ) • S) *ᵥ (v ∘ Sum.inl) +
              ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (v ∘ Sum.inr)) =
          (9 - 1 / 2500 : ℝ) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) -
            8 * (v (Sum.inl 0) * v (Sum.inr 1) + v (Sum.inl 1) * v (Sum.inr 0)) +
            2 * (v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2) := by
      simp [dotProduct, mulVec, S, Fin.sum_univ_two]
      ring
    change 0 ≤ (v ∘ Sum.inl) ⬝ᵥ _ + (v ∘ Sum.inr) ⬝ᵥ _
    rw [hmul]
    nlinarith [sq_nonneg (2 * v (Sum.inl 0) - v (Sum.inr 1)),
      sq_nonneg (2 * v (Sum.inl 1) - v (Sum.inr 0)),
      sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)),
      sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 1))]
  have hInf : IsInformativeForQuadStab Φ B (trajPlus x) (trajMinus x) (inputMinus u) :=
    (isInformativeForQuadStab_iff_exists_stabLMI_of_traj hΦ hΦ₂₂ As B x u w hstep hnoise).mpr
      ⟨P, L, 4, by norm_num, 1, zero_lt_one, hP, hLMI⟩
  exact ⟨hΦ, hΦ₂₂, hstep, hnoise, hAs_unstab, hInf, P, L, 4, by norm_num, 1, zero_lt_one, hP, hLMI⟩

/-- **Empty-`Σ` sharpness witness**: when `Φ = noiseMatrix (-1) 0 (-1)` and `X_minus = 0`, no
`A` satisfies the noise model (so `consistentMatrices Φ B X_plus 0 U_minus = ∅` and
`IsInformativeForQuadStab` holds vacuously), yet `stabLMI` has no feasible solution
`(P > 0, L, α ≥ 0, β > 0)`. -/
theorem exists_empty_consistentMatrices_stabLMI_sharpness :
    let Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := noiseMatrix (-1) 0 (-1)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Xp : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Xm : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Um : Matrix (Fin 2) (Fin 2) ℝ := 0
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      consistentMatrices Φ B Xp Xm Um = ∅ ∧
      IsInformativeForQuadStab Φ B Xp Xm Um ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧
        (stabLMI (dataInfoMatrix Φ B Xp Xm Um) B P L α β).PosSemidef := by
  dsimp only
  let Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := noiseMatrix (-1) 0 (-1)
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Xp : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Xm : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Um : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hΦ : Φ.IsSymm := (noiseMatrix_isSymm_iff).mpr ⟨isSymm_one.neg, isSymm_one.neg⟩
  have hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef; rw [neg_neg]; exact PosDef.one
  have hempty : consistentMatrices Φ B Xp Xm Um = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_consistentMatrices_iff] at hA
    dsimp only [Φ] at hA
    rw [← satisfiesNoiseModel_energyBound_iff, Matrix.le_iff] at hA
    have hdiag := hA.diag_nonneg (i := 0)
    have hW0 : (Xp - A * Xm - B * Um) = 0 := by simp [Xp, Xm, Um]
    rw [hW0, Matrix.zero_mul, sub_zero] at hdiag
    norm_num at hdiag
  have hvac : IsInformativeForQuadStab Φ B Xp Xm Um :=
    ⟨0, 1, PosDef.one, fun A hA ↦ False.elim (by rw [hempty] at hA; exact hA)⟩
  refine ⟨hΦ, hΦ₂₂, hempty, hvac, ?_⟩
  rintro ⟨P, L, α, _, β, _, hP, hLMI⟩
  have hschur := (stabLMI_posSemidef_iff_schur B hP L α β).mp hLMI
  have hN_eq :
      dataInfoMatrix Φ B Xp Xm Um = fromBlocks (-1) 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [dataInfoMatrix_def]
    have hXm0 : Xm = 0 := rfl
    have hXpU0 : Xp - B * Um = 0 := by simp [Xp, Um]
    rw [hXm0, hXpU0, neg_zero]
    dsimp [Φ]; rw [noiseMatrix_def]
    rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      fromBlocks_multiply]
    simp
  rw [hN_eq] at hschur
  have hdiag := hschur.diag_nonneg (i := Sum.inr (0 : Fin 2))
  simp only [Matrix.sub_apply, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.zero_apply, mul_zero, sub_zero, neg_nonneg] at hdiag
  have hPdiag : 0 < P 0 0 := by
    have h := hP.dotProduct_mulVec_pos (x := Pi.single 0 1)
      (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 0))
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  linarith

end Witnesses

end Papers.arxiv_2207_14770
