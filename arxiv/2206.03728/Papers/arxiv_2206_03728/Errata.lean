/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03728.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Statement Discrepancies and Counterexamples for B-Transformable Quadratic Systems

Formalization of four statement discrepancies identified in Ádám Bácsi and Albert Tihamér Kocsis,
*Exactly solvable quadratic differential equation systems through generalized inversion*
(`arXiv:2206.03728v1`, `quadratic.tex`), together with explicit
counterexamples satisfying every standing hypothesis of the paper and the repaired formulations.

## Main declarations

- **Discrepancy 1 (Step 1 real eigenvector dyad span completeness)**:
  - `Papers.arxiv_2206_03728.erratum1_rotation_not_in_real_dyad_span`: `2 × 2` rotation matrix `V`
    whose transpose has no nonzero real eigenvectors, with `B = 1` still yielding a
    $B$-transform-linearizable quadratic system.
  - `Papers.arxiv_2206_03728.erratum1_jordan3_not_in_dyad_span`: `3 × 3` nilpotent Jordan block
    `V` whose transpose has a nonzero real eigenvector, yet admits a symmetric eigenmatrix `B`
    outside the span of symmetric dyads of real right eigenvectors of `Vᵀ`.
  - `Papers.arxiv_2206_03728.isSymmEigenmatrix_iff_kroneckerSum`,
    `Papers.arxiv_2206_03728.erratum1_repaired_characterization`: repaired characterization via
    the Kronecker sum, conditional eigenbasis dyadic span, and trajectory-level linearization
    equivalence.
- **Discrepancy 2 (Step 4 particular solution in singular `M` case)**:
  - `Papers.arxiv_2206_03728.erratum2_singular_M_quadratic_particularSol`: `2 × 2` singular `M`
    with `M *ᵥ w ≠ 0` producing quadratic time-dependence `t ^ 2 / 2` in `ker M`.
  - `Papers.arxiv_2206_03728.erratum2_repaired_particularSol`: repaired integral characterization
    and sufficient condition `M *ᵥ w = 0` for linear time-dependence.
- **Discrepancy 3 (Section 4 Step 2 table entry `\tilde{B}^1` for `P₁₁`)**:
  - `Papers.arxiv_2206_03728.errata2dA`, `Papers.arxiv_2206_03728.errata2dP11`,
    `Papers.arxiv_2206_03728.erratum3_table1_p11_delRowCol`: `delRowCol errata2dP11 0` equals
    `(4 : ℝ) • 1` rather than `(1 : ℝ) • 1`, while
    `passesPropCond errata2dA errata2dP11 ![0, 1 / 4]` holds.
- **Discrepancy 4 (Section 5 Step 2 table entries and parameter `b` restriction)**:
  - `Papers.arxiv_2206_03728.errata3dA`, `Papers.arxiv_2206_03728.errata3dP11`,
    `Papers.arxiv_2206_03728.errata3dP22`, `Papers.arxiv_2206_03728.errata3dP12`,
    `Papers.arxiv_2206_03728.errata3dP13`, `Papers.arxiv_2206_03728.errata3dP4`.
  - `Papers.arxiv_2206_03728.erratum4_p11_fails_step2_at_first_index`,
    `Papers.arxiv_2206_03728.erratum4_p12_fails_step2_at_first_two_indices`,
    `Papers.arxiv_2206_03728.erratum4_p13_fails_step2_at_first_index`,
    `Papers.arxiv_2206_03728.erratum4_p4_step2_requires_nonzero`.

## Source correspondence

Corresponds to `quadratic.tex`:
- Section 3, Step 1 (lines 224–228, 233):
  `Papers.arxiv_2206_03728.erratum1_rotation_not_in_real_dyad_span`,
  `Papers.arxiv_2206_03728.erratum1_jordan3_not_in_dyad_span`,
  `Papers.arxiv_2206_03728.erratum1_repaired_characterization`.
- Section 3, Step 4 (line 247):
  `Papers.arxiv_2206_03728.erratum2_singular_M_quadratic_particularSol`,
  `Papers.arxiv_2206_03728.erratum2_repaired_particularSol`.
- Section 4, Step 2 proportionality table (line 319):
  `Papers.arxiv_2206_03728.erratum3_table1_p11_delRowCol`.
- Section 5, Step 2 proportionality table and accompanying text (lines 469, 477–478, 486, 491):
  `Papers.arxiv_2206_03728.erratum4_p11_fails_step2_at_first_index`,
  `Papers.arxiv_2206_03728.erratum4_p12_fails_step2_at_first_two_indices`,
  `Papers.arxiv_2206_03728.erratum4_p13_fails_step2_at_first_index`,
  `Papers.arxiv_2206_03728.erratum4_p4_step2_requires_nonzero`.
-/

public section

namespace Papers.arxiv_2206_03728

open Filter Matrix

/-! ### 1. Discrepancy 1: Step 1 Eigenmatrix Generation via Real Eigenvector Dyads -/

section Discrepancy1

/-- Rotation counterexample to Step 1 (`quadratic.tex:224–228, 233`): for the `2 × 2` rotation
matrix `V` with rows `(0, -1)` and `(1, 0)`, `B = 1`, `w = ![1, 0]`, `A i = quadKernel B w i`,
and `v i j = V i j`, all `A i` and `B` are symmetric, `B ≠ 0`, `isBTransformLinearizable A v B w 0`
holds, and `bTransform B` transforms every local QDE trajectory in `nonNullQuadric B` to an LDE
`(V, w)` trajectory at `t = 0`, even though `Vᵀ` has no nonzero real eigenvector and `B` does not
lie in the span of real eigenvector dyads. -/
theorem erratum1_rotation_not_in_real_dyad_span :
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![1, 0]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ quadKernel B w i
    let v : Fin 2 → (Fin 2 → ℝ) := fun i j ↦ V i j
    (∀ i, (A i).IsSymm) ∧ B.IsSymm ∧ B ≠ 0 ∧ isBTransformLinearizable A v B w 0 ∧
      (∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → Fin 2 → ℝ) (ε : ℝ), 0 < ε →
        x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
        HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField V w (bTransform B x₀)) 0) ∧
      (∀ r : Fin 2 → ℝ, ∀ s : ℝ, Vᵀ *ᵥ r = s • r → r = 0) ∧
      B ∉ Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 2 → ℝ, ∃ s₁ s₂ : ℝ,
        Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } := by
  intro V B w A v
  have hAsymm : ∀ i, (A i).IsSymm := fun i ↦ isSymm_quadKernel Matrix.isSymm_one w i
  have hBsymm : B.IsSymm := Matrix.isSymm_one
  have hBne : B ≠ 0 := one_ne_zero
  have hVcoeff : coeffMatrix v = V := by
    ext i j
    rw [coeffMatrix_apply]
  have hEig : isSymmEigenmatrix (coeffMatrix v) B 0 := by
    rw [isSymmEigenmatrix_iff, isEigenmatrix_iff, hVcoeff]
    refine ⟨hBsymm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, B, Function.swap]
  have hlin : isBTransformLinearizable A v B w 0 :=
    (isBTransformLinearizable_iff_conditions hAsymm).mpr ⟨hEig, fun _ ↦ rfl⟩
  have htraj :
      ∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → Fin 2 → ℝ) (ε : ℝ), 0 < ε →
        x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
        HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField V w (bTransform B x₀)) 0 := by
    have hM : V = coeffMatrix v - (0 : ℝ) • 1 := by
      rw [hVcoeff, zero_smul, sub_zero]
    exact (algo_iff_solvable_by_bTransform hAsymm hBsymm hBne).mp ⟨0, hlin, hM⟩
  have hnoeig : ∀ r : Fin 2 → ℝ, ∀ s : ℝ, Vᵀ *ᵥ r = s • r → r = 0 := by
    intro r s hrs
    have h0 : r 1 = s * r 0 := by
      simpa [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hrs 0
    have h1 : -r 0 = s * r 1 := by
      simpa [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hrs 1
    have hsq : (s ^ 2 + 1) * r 0 = 0 := by linear_combination -h1 - s * h0
    have hpos : s ^ 2 + 1 ≠ 0 := by positivity
    have hr0 : r 0 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos
    have hr1 : r 1 = 0 := by rw [hr0, mul_zero] at h0; exact h0
    ext i
    fin_cases i <;> assumption
  have hnotmem :
      B ∉ Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 2 → ℝ, ∃ s₁ s₂ : ℝ,
        Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } := by
    have hsub :
        Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 2 → ℝ, ∃ s₁ s₂ : ℝ,
          Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro P hP
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [ha, smul_zero]) hP
      rintro Q ⟨r₁, r₂, s₁, s₂, hr₁, hr₂, rfl⟩
      rw [hnoeig r₁ s₁ hr₁, symmDyad_zero_left]
    rw [hsub, Submodule.mem_bot]
    exact hBne
  exact ⟨hAsymm, hBsymm, hBne, hlin, htraj, hnoeig, hnotmem⟩

/-- Defective nilpotent Jordan-block counterexample to Step 1 (`quadratic.tex:224–228, 233`):
even though the `3 × 3` nilpotent Jordan block `V` has nonzero real right eigenvector `![0, 0, 1]`
for `Vᵀ`, the symmetric matrix `B` with rows `(0, 0, 1)`, `(0, -1, 0)`, `(1, 0, 0)` passes all
Steps 1–3 with `w = ![1, 0, 0]` and `λ = 0` yet lies outside the span of symmetric dyads of real
right eigenvectors of `Vᵀ`. -/
theorem erratum1_jordan3_not_in_dyad_span :
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 1 else 0)
        else if i = 1 then (if j = 2 then 1 else 0)
        else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 2 then 1 else 0)
        else if i = 1 then (if j = 1 then -1 else 0)
        else (if j = 0 then 1 else 0)
    let w : Fin 3 → ℝ := ![1, 0, 0]
    let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ quadKernel B w i
    let v : Fin 3 → (Fin 3 → ℝ) := fun i j ↦ V i j
    (∀ i, (A i).IsSymm) ∧ B.IsSymm ∧ B ≠ 0 ∧ isBTransformLinearizable A v B w 0 ∧
      ((![0, 0, 1] : Fin 3 → ℝ) ≠ 0 ∧ Vᵀ *ᵥ ![0, 0, 1] = (0 : ℝ) • ![0, 0, 1]) ∧
      B ∉ Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 3 → ℝ, ∃ s₁ s₂ : ℝ,
        Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } := by
  intro V B w A v
  have hBsymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hAsymm : ∀ i, (A i).IsSymm := fun i ↦ isSymm_quadKernel hBsymm w i
  have hBne : B ≠ 0 := by
    intro h0
    have h02 := congrFun₂ h0 0 2
    simp [B] at h02
  have hVcoeff : coeffMatrix v = V := by
    ext i j
    rw [coeffMatrix_apply]
  have hEig : isSymmEigenmatrix (coeffMatrix v) B 0 := by
    rw [isSymmEigenmatrix_iff, isEigenmatrix_iff, hVcoeff]
    refine ⟨hBsymm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, B, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  have hlin : isBTransformLinearizable A v B w 0 :=
    (isBTransformLinearizable_iff_conditions hAsymm).mpr ⟨hEig, fun _ ↦ rfl⟩
  have heigvec :
      (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 ∧ Vᵀ *ᵥ ![0, 0, 1] = (0 : ℝ) • ![0, 0, 1] := by
    refine ⟨?_, ?_⟩
    · intro h0
      have h2 := congrFun h0 2
      simp at h2
    · ext i
      fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnotmem :
      B ∉ Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 3 → ℝ, ∃ s₁ s₂ : ℝ,
        Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } := by
    let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ M 0 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfirst_zero : ∀ r : Fin 3 → ℝ, ∀ s : ℝ, Vᵀ *ᵥ r = s • r → r 0 = 0 := by
      intro r s hrs
      have h0 : s = 0 ∨ r 0 = 0 := by
        simpa [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.swap] using
          congrFun hrs 0
      have h1 : r 0 = s * r 1 := by
        simpa [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.swap] using
          congrFun hrs 1
      rcases h0 with rfl | hr0
      · simpa using h1
      · exact hr0
    have hker :
        Submodule.span ℝ { P | ∃ r₁ r₂ : Fin 3 → ℝ, ∃ s₁ s₂ : ℝ,
          Vᵀ *ᵥ r₁ = s₁ • r₁ ∧ Vᵀ *ᵥ r₂ = s₂ • r₂ ∧ P = symmDyad r₁ r₂ } ≤
          LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro P ⟨r₁, r₂, s₁, s₂, hr₁, hr₂, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change symmDyad r₁ r₂ 0 2 = 0
      rw [symmDyad_apply, hfirst_zero r₁ s₁ hr₁, hfirst_zero r₂ s₂ hr₂]
      ring
    intro hmem
    have hL : L B = 0 := LinearMap.mem_ker.mp (hker hmem)
    change B 0 2 = 0 at hL
    simp [B] at hL
  exact ⟨hAsymm, hBsymm, hBne, hlin, heigvec, hnotmem⟩

/-- Characterization of symmetric eigenmatrices via the Kronecker sum `Matrix.kroneckerSum Vᵀ Vᵀ`,
valid for arbitrary real square matrices `V` without assuming diagonalizability over `ℝ`. -/
theorem isSymmEigenmatrix_iff_kroneckerSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V B : Matrix ι ι ℝ) (lam : ℝ) :
    isSymmEigenmatrix V B lam ↔
      B.IsSymm ∧ Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ B.vec = lam • B.vec := by
  rw [isSymmEigenmatrix_iff, isEigenmatrix_iff_kroneckerSum]

/-- Repaired Step 1 characterization: symmetric eigenmatrices are characterized universally by
symmetry together with the Kronecker-sum eigenvector equation, specialize to the span of symmetric
dyads when `Vᵀ` admits a real eigenbasis, and govern QDE-to-LDE solvability via
`algo_iff_solvable_by_bTransform`. -/
theorem erratum1_repaired_characterization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0) :
    (∀ (V B' : Matrix ι ι ℝ) (lam : ℝ),
      isSymmEigenmatrix V B' lam ↔
        B'.IsSymm ∧ Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ B'.vec = lam • B'.vec) ∧
    (∀ (V : Matrix ι ι ℝ) {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ)),
      (∀ j, Vᵀ *ᵥ b j = s j • b j) →
      ∀ (B' : Matrix ι ι ℝ) (lam : ℝ),
        isSymmEigenmatrix V B' lam ↔
          B' ∈ Submodule.span ℝ { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) }) ∧
    ((∃ lam : ℝ, isBTransformLinearizable A v B w lam ∧ M = coeffMatrix v - lam • 1) ↔
      ∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → ι → ℝ) (ε : ℝ), 0 < ε →
        x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
        HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B x₀)) 0) :=
  ⟨fun V B' lam ↦ isSymmEigenmatrix_iff_kroneckerSum V B' lam,
    fun _ _ b hb _ _ ↦ isSymmEigenmatrix_iff_mem_span_symmDyad b hb,
    algo_iff_solvable_by_bTransform hA hB hBne⟩

end Discrepancy1

/-! ### 2. Discrepancy 2: Step 4 Particular Solution When `M` Is Singular -/

section Discrepancy2

/-- Counterexample to Step 4 (`quadratic.tex:247`): for the singular upper-triangular matrix `M`
with rows `(0, 1)` and `(0, 0)` and `w = ![0, 1]` (so `M *ᵥ w ≠ 0`), `(A, v, B, w, 0)` with
symmetric rank-one `B` (nonzero entry `B 1 1 = 1`) satisfies all standing hypotheses and
`isBTransformLinearizable A v B w 0`, `exp (t • M)` has rows `(1, t)` and `(0, 1)`, and
`particularSol M w t = ![t ^ 2 / 2, t]`, whose component along `ker M = span {![1, 0]}` grows
quadratically rather than linearly in `t`. -/
theorem erratum2_singular_M_quadratic_particularSol :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let w : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → (Fin 2 → ℝ) := fun i j ↦ M i j
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ quadKernel B w i
    (∀ i, (A i).IsSymm) ∧ B.IsSymm ∧ B ≠ 0 ∧ isBTransformLinearizable A v B w 0 ∧
      M = coeffMatrix v - (0 : ℝ) • 1 ∧ M.det = 0 ∧
      Pi.single 0 (1 : ℝ) ∈ LinearMap.ker M.mulVecLin ∧
      (∀ u : Fin 2 → ℝ, M *ᵥ u ≠ w) ∧
      (∀ t : ℝ, NormedSpace.exp (t • M) =
        Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1)) ∧
      (∀ t : ℝ, particularSol M w t = ![t ^ 2 / 2, t]) ∧
      (¬ ∃ c₀ c₁ : ℝ, ∀ t : ℝ, particularSol M w t 0 = c₀ + c₁ * t) ∧
      (¬ ∃ y₀ c₁ : Fin 2 → ℝ, ∀ t : ℝ, particularSol M w t = y₀ + t • c₁) := by
  intro M B w v A
  have hBsymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hAsymm : ∀ i, (A i).IsSymm := fun i ↦ isSymm_quadKernel hBsymm w i
  have hBne : B ≠ 0 := by
    intro h0
    have h11 := congrFun₂ h0 1 1
    simp [B] at h11
  have hVcoeff : coeffMatrix v = M := by
    ext i j
    rw [coeffMatrix_apply]
  have hEig : isSymmEigenmatrix (coeffMatrix v) B 0 := by
    rw [isSymmEigenmatrix_iff, isEigenmatrix_iff, hVcoeff]
    refine ⟨hBsymm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, B, Matrix.mul_apply, Function.swap]
  have hlin : isBTransformLinearizable A v B w 0 :=
    (isBTransformLinearizable_iff_conditions hAsymm).mpr ⟨hEig, fun _ ↦ rfl⟩
  have hMsub : M = coeffMatrix v - (0 : ℝ) • 1 := by
    rw [hVcoeff, zero_smul, sub_zero]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
  have hker : Pi.single 0 (1 : ℝ) ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  have hnorange : ∀ u : Fin 2 → ℝ, M *ᵥ u ≠ w := by
    intro u hu
    have h1 := congrFun hu 1
    simp [M, w, Matrix.mulVec, dotProduct] at h1
  have hM2 : M ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hexp :
      ∀ t : ℝ, NormedSpace.exp (t • M) =
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1) := by
    intro t
    have htm2 : (t • M) ^ 2 = 0 := by
      rw [smul_pow, hM2, smul_zero]
    have hpow_zero : ∀ n : ℕ, 2 ≤ n → (Nat.factorial n : ℝ)⁻¹ • (t • M) ^ n = 0 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, htm2, zero_mul, smul_zero]
    have htsum :
        (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • (t • M) ^ n) =
          ∑ n ∈ Finset.range 2, (Nat.factorial n : ℝ)⁻¹ • (t • M) ^ n :=
      tsum_eq_sum fun n hn ↦ hpow_zero n (not_lt.mp (Finset.mem_range.not.mp hn))
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [htsum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hpart : ∀ t : ℝ, particularSol M w t = ![t ^ 2 / 2, t] := by
    intro t
    let y : ℝ → Fin 2 → ℝ := fun s ↦ ![s ^ 2 / 2, s]
    have hy0 : y 0 = 0 := by
      ext i
      fin_cases i <;> simp [y]
    have hy : ∀ s : ℝ, HasDerivAt y (ldeField M w (y s)) s := by
      intro s
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      constructor
      · have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
          have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          have hdiv := hsq.div_const (2 : ℝ)
          have hmul : (2 * s) / (2 : ℝ) = s := by ring
          rwa [hmul] at hdiv
        have hlde : ldeField M w (y s) 0 = s := by
          simp [ldeField_apply, M, w, y, Matrix.mulVec, dotProduct]
        rw [hlde]
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [y])
      · have hlde : ldeField M w (y s) 1 = 1 := by
          simp [ldeField_apply, M, w, y, Matrix.mulVec, dotProduct]
        rw [hlde]
        exact (hasDerivAt_id s).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [y])
    have heq := eq_ldeSol_of_hasDerivAt hy hy0
    have hval := congrFun heq t
    simpa only [ldeSol_def, Matrix.mulVec_zero, zero_add] using hval.symm
  have hnotaffine0 : ¬ ∃ c₀ c₁ : ℝ, ∀ t : ℝ, particularSol M w t 0 = c₀ + c₁ * t := by
    rintro ⟨c₀, c₁, hc⟩
    have h0 : (0 : ℝ) ^ 2 / 2 = c₀ + c₁ * 0 := by simpa [hpart 0] using hc 0
    have h1 : (1 : ℝ) ^ 2 / 2 = c₀ + c₁ * 1 := by simpa [hpart 1] using hc 1
    have h2 : (2 : ℝ) ^ 2 / 2 = c₀ + c₁ * 2 := by simpa [hpart 2] using hc 2
    linarith
  have hnotaffine : ¬ ∃ y₀ c₁ : Fin 2 → ℝ, ∀ t : ℝ, particularSol M w t = y₀ + t • c₁ := by
    rintro ⟨y₀, c₁, hc⟩
    refine hnotaffine0 ⟨y₀ 0, c₁ 0, fun t ↦ ?_⟩
    have ht := congrFun (hc t) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
    linarith
  exact ⟨hAsymm, hBsymm, hBne, hlin, hMsub, hdet, hker, hnorange, hexp, hpart,
    hnotaffine0, hnotaffine⟩

/-- Repaired Step 4 particular solution statement: `particularSol M w` solves `y' = M *ᵥ y + w`
with `particularSol M w 0 = 0` for arbitrary `M`, and exhibits linear time-dependence `t • w`
under the sufficient condition `M *ᵥ w = 0`. -/
theorem erratum2_repaired_particularSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    (particularSol M w 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (particularSol M w) (M *ᵥ particularSol M w t + w) t) ∧
    (M *ᵥ w = 0 → ∀ t : ℝ, particularSol M w t = t • w) :=
  ⟨⟨particularSol_zero M w, hasDerivAt_particularSol M w⟩,
    fun hw t ↦ particularSol_of_mulVec_eq_zero hw t⟩

end Discrepancy2

/-! ### 3. Discrepancy 3: Section 4 Table 1 Deleted Submatrix for `P₁₁` -/

section Discrepancy3

/-- Quadratic coefficient matrices `A₁, A₂` for the two-dimensional example in Section 4. -/
def errata2dA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 2 else 0)
  | 1 => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)

theorem errata2dA_def :
    errata2dA = fun
      | (0 : Fin 2) =>
        Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 2 else 0)
      | 1 =>
        Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j =
          0 then 0 else 2) := by
  ext k i j
  fin_cases k <;> rfl

@[simp, grind =]
theorem errata2dA_apply (k i j : Fin 2) :
    errata2dA k i j =
      if k = 0 then (if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 2 else 0))
      else (if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)) := by
  fin_cases k <;> rfl

/-- Symmetric dyadic matrix `P₁₁ = r₁ ∘ r₁ᵀ` from Section 4 (`r₁ = ![2, -2]`). -/
noncomputable def errata2dP11 : Matrix (Fin 2) (Fin 2) ℝ :=
  symmDyad (![2, -2] : Fin 2 → ℝ) ![2, -2]

@[simp, grind =]
theorem errata2dP11_apply (i j : Fin 2) :
    errata2dP11 i j = (![2, -2] : Fin 2 → ℝ) i * (![2, -2] : Fin 2 → ℝ) j := by
  rw [errata2dP11, symmDyad_apply]
  ring

/-- Section 4 Table 1 discrepancy (`quadratic.tex:319`): deleting row `0` and column `0` from
`errata2dP11` yields `(4 : ℝ) • 1` (`[4]`) rather than `(1 : ℝ) • 1` (`[1]`), while the
proportionality check `passesPropCond errata2dA errata2dP11 ![0, 1 / 4]` holds. -/
theorem erratum3_table1_p11_delRowCol :
    delRowCol errata2dP11 0 ≠ (1 : ℝ) • 1 ∧
      delRowCol errata2dP11 0 = (4 : ℝ) • 1 ∧
      passesPropCond errata2dA errata2dP11 ![0, 1 / 4] := by
  have h4 : delRowCol errata2dP11 0 = (4 : ℝ) • 1 := by
    ext ⟨j, hj⟩ ⟨k, hk⟩
    fin_cases j <;> fin_cases k
    · exact False.elim (hj rfl)
    · exact False.elim (hj rfl)
    · exact False.elim (hk rfl)
    · simp [delRowCol_apply]
      norm_num
  have hne1 : delRowCol errata2dP11 0 ≠ (1 : ℝ) • 1 := by
    intro h1
    have hentry := congrFun₂ (h4.symm.trans h1) ⟨1, by decide⟩ ⟨1, by decide⟩
    simp at hentry
  have hprop : passesPropCond errata2dA errata2dP11 ![0, 1 / 4] := by
    have hq : (4⁻¹ : ℝ) * (2 * 2) = 1 := by norm_num
    rw [passesPropCond_iff]
    intro i
    ext ⟨j, hj⟩ ⟨k, hk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact False.elim (hj rfl)
      | exact False.elim (hk rfl)
      | simp [delRowCol_apply, hq]
  exact ⟨hne1, h4, hprop⟩

end Discrepancy3

/-! ### 4. Discrepancy 4: Section 5 Table 2 Entries and Parameter Restriction -/

section Discrepancy4

/-- Quadratic coefficient matrices `A₁, A₂, A₃` for the three-dimensional example in Section 5. -/
noncomputable def errata3dA : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -2 else 0)
    else if i = 1 then (if j = 0 then -2 else if j = 1 then 7 else 0)
    else 0
  | 1 => Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else if j = 1 then 1 / 2 else 1)
    else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then -2 else -7 / 2)
    else (if j = 0 then 1 else if j = 1 then -7 / 2 else 0)
  | 2 => Matrix.of fun i j ↦
    if i = 0 then 0
    else if i = 1 then (if j = 0 then 0 else if j = 1 then -1 else -2)
    else (if j = 0 then 0 else if j = 1 then -2 else -7)

theorem errata3dA_def :
    errata3dA = fun
      | (0 : Fin 3) => Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else if j = 1 then -2 else 0)
        else if i = 1 then (if j = 0 then -2 else if j = 1 then 7 else 0)
        else 0
      | 1 => Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else if j = 1 then 1 / 2 else 1)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then -2 else -7 / 2)
        else (if j = 0 then 1 else if j = 1 then -7 / 2 else 0)
      | 2 => Matrix.of fun i j ↦
        if i = 0 then 0
        else if i = 1 then (if j = 0 then 0 else if j = 1 then -1 else -2)
        else (if j = 0 then 0 else if j = 1 then -2 else -7) := by
  ext k i j
  fin_cases k <;> rfl

@[simp, grind =]
theorem errata3dA_apply (k i j : Fin 3) :
    errata3dA k i j =
      if k = 0 then
        (if i = 0 then (if j = 0 then 1 else if j = 1 then -2 else 0)
        else if i = 1 then (if j = 0 then -2 else if j = 1 then 7 else 0)
        else 0)
      else if k = 1 then
        (if i = 0 then (if j = 0 then 0 else if j = 1 then 1 / 2 else 1)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then -2 else -7 / 2)
        else (if j = 0 then 1 else if j = 1 then -7 / 2 else 0))
      else
        (if i = 0 then 0
        else if i = 1 then (if j = 0 then 0 else if j = 1 then -1 else -2)
        else (if j = 0 then 0 else if j = 1 then -2 else -7)) := by
  fin_cases k <;> rfl

/-- Symmetric dyad `P₁₁ = e₀ ∘ e₀ᵀ` from Section 5. -/
noncomputable def errata3dP11 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 0)

@[simp, grind =]
theorem errata3dP11_apply (i j : Fin 3) :
    errata3dP11 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [errata3dP11, symmDyad_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Symmetric dyad `P₂₂ = e₁ ∘ e₁ᵀ` from Section 5. -/
noncomputable def errata3dP22 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 1) (Pi.basisFun ℝ (Fin 3) 1)

@[simp, grind =]
theorem errata3dP22_apply (i j : Fin 3) :
    errata3dP22 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [errata3dP22, symmDyad_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Symmetric dyad `P₁₂ = (e₀ ∘ e₁ᵀ + e₁ ∘ e₀ᵀ) / 2` from Section 5. -/
noncomputable def errata3dP12 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 1)

@[simp, grind =]
theorem errata3dP12_apply (i j : Fin 3) :
    errata3dP12 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0 := by
  rw [errata3dP12, symmDyad_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Symmetric dyad `P₁₃ = (e₀ ∘ e₂ᵀ + e₂ ∘ e₀ᵀ) / 2` from Section 5. -/
noncomputable def errata3dP13 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 2)

@[simp, grind =]
theorem errata3dP13_apply (i j : Fin 3) :
    errata3dP13 i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 2 else 0 := by
  rw [errata3dP13, symmDyad_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Linear combination `P₄(b) = P₂₂ + b • P₁₃` of the degenerate `λ = 4` eigenmatrices in
Section 5. -/
noncomputable def errata3dP4 (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  errata3dP22 + b • errata3dP13

@[simp, grind =]
theorem errata3dP4_apply (b : ℝ) (i j : Fin 3) :
    errata3dP4 b i j = errata3dP22 i j + b * errata3dP13 i j := by
  simp [errata3dP4]

/-- Section 5 Table 2 discrepancy for `P₁₁` (`quadratic.tex:469`): proportionality already fails
at the first index `0` because `delRowCol errata3dP11 0 = 0` while `delRowCol (errata3dA 0) 0 ≠ 0`.
-/
theorem erratum4_p11_fails_step2_at_first_index :
    ¬ ∃ w₀ : ℝ, delRowCol (errata3dA 0) 0 = w₀ • delRowCol errata3dP11 0 := by
  rintro ⟨w₀, hw⟩
  have h11 := congrFun₂ hw ⟨1, by decide⟩ ⟨1, by decide⟩
  simp [delRowCol_apply] at h11

/-- Section 5 Table 2 discrepancy for `P₁₂` (`quadratic.tex:477–478`): proportionality already
fails at both of the first two indices `0` and `1` because `delRowCol errata3dP12 0 = 0` and
`delRowCol errata3dP12 1 = 0`, whereas `delRowCol (errata3dA 0) 0 ≠ 0` and
`delRowCol (errata3dA 1) 1 ≠ 0`. -/
theorem erratum4_p12_fails_step2_at_first_two_indices :
    (¬ ∃ w₀ : ℝ, delRowCol (errata3dA 0) 0 = w₀ • delRowCol errata3dP12 0) ∧
      (¬ ∃ w₁ : ℝ, delRowCol (errata3dA 1) 1 = w₁ • delRowCol errata3dP12 1) := by
  constructor
  · rintro ⟨w₀, hw⟩
    have h11 := congrFun₂ hw ⟨1, by decide⟩ ⟨1, by decide⟩
    simp [delRowCol_apply] at h11
  · rintro ⟨w₁, hw⟩
    have h02 := congrFun₂ hw ⟨0, by decide⟩ ⟨2, by decide⟩
    simp [delRowCol_apply] at h02

/-- Section 5 Table 2 omission (`quadratic.tex:460–490`): the degenerate `λ = 4` generator `P₁₃`
fails the Step 2 proportionality check at the first index `0`. -/
theorem erratum4_p13_fails_step2_at_first_index :
    ¬ ∃ w₀ : ℝ, delRowCol (errata3dA 0) 0 = w₀ • delRowCol errata3dP13 0 := by
  rintro ⟨w₀, hw⟩
  have h11 := congrFun₂ hw ⟨1, by decide⟩ ⟨1, by decide⟩
  simp [delRowCol_apply] at h11

/-- Section 5 Table 2 parameter discrepancy for `P₄(b)` (`quadratic.tex:486, 491`): Step 2 already
restricts `b` to `b ≠ 0` (at `b = 0`, `delRowCol (errata3dP4 0) 1 = 0` fails proportionality with
`delRowCol (errata3dA 1) 1`), and `passesPropCond errata3dA (errata3dP4 b) w` holds if and only
if `b ≠ 0 ∧ w = ![7, 2 / b, -1]`. -/
theorem erratum4_p4_step2_requires_nonzero (b : ℝ) :
    ((∃ w : Fin 3 → ℝ, passesPropCond errata3dA (errata3dP4 b) w) ↔ b ≠ 0) ∧
      (∀ w : Fin 3 → ℝ,
        passesPropCond errata3dA (errata3dP4 b) w ↔ b ≠ 0 ∧ w = ![7, 2 / b, -1]) := by
  have hiff :
      ∀ w : Fin 3 → ℝ,
        passesPropCond errata3dA (errata3dP4 b) w ↔ b ≠ 0 ∧ w = ![7, 2 / b, -1] := by
    intro w
    constructor
    · intro hw
      rw [passesPropCond_iff] at hw
      have h0 : 7 = w 0 * 1 := by
        simpa [delRowCol_apply] using
          congrFun₂ (hw 0) ⟨1, by decide⟩ ⟨1, by decide⟩
      have h1 : 1 = w 1 * (b * 2⁻¹) := by
        simpa [delRowCol_apply] using
          congrFun₂ (hw 1) ⟨0, by decide⟩ ⟨2, by decide⟩
      have h2 : -1 = w 2 * 1 := by
        simpa [delRowCol_apply] using
          congrFun₂ (hw 2) ⟨1, by decide⟩ ⟨1, by decide⟩
      have hw0 : w 0 = 7 := by linarith
      have hb : b ≠ 0 := by
        intro hb0
        rw [hb0] at h1
        norm_num at h1
      have hw1 : w 1 = 2 / b := by
        have hmul : w 1 * b = 2 := by linarith
        exact eq_div_of_mul_eq hb hmul
      have hw2 : w 2 = -1 := by linarith
      refine ⟨hb, ?_⟩
      ext k
      fin_cases k <;> simp [hw0, hw1, hw2]
    · rintro ⟨hb, rfl⟩
      have hinv : (2 / b) * (b * 2⁻¹) = 1 := by field_simp
      rw [passesPropCond_iff]
      intro i
      ext ⟨j, hj⟩ ⟨k, hk⟩
      fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals first
        | exact False.elim (hj rfl)
        | exact False.elim (hk rfl)
        | simp [delRowCol_apply, hinv]
  refine ⟨?_, hiff⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ((hiff w).mp hw).1
  · intro hb
    exact ⟨![7, 2 / b, -1], (hiff _).mpr ⟨hb, rfl⟩⟩

end Discrepancy4

end Papers.arxiv_2206_03728
