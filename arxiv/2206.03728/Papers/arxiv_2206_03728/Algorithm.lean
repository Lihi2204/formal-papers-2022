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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_03728.Eigenmatrix
public import Papers.arxiv_2206_03728.Transform

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linearization Algorithm and Linear System Solution for Quadratic Differential Equations

Formalization of Section 3, Steps 1–4 ("Algorithm" and linear system solution) of Ádám Bácsi and
Albert Tihamér Kocsis, *Exactly solvable quadratic differential equation systems through generalized
inversion* (`arXiv:2206.03728v1`), providing the Step 2–3 compatibility predicates, proportionality
criterion, soundness and trajectory-level completeness of the algorithm, and the Step 4 linear
system particular and general solutions.

## Main declarations

- **Steps 2–3 compatibility predicates and proportionality criterion**:
  - `Papers.arxiv_2206_03728.passesPropCond`, `Papers.arxiv_2206_03728.passesColCond`,
    `Papers.arxiv_2206_03728.isBTransformLinearizable`: the Step 2 submatrix proportionality
    predicate `\tilde{A}_i^i = w_i \tilde{B}^i`, Step 3 column compatibility predicate, and
    combined Steps 1–3 linearizability predicate.
  - `Papers.arxiv_2206_03728.exists_propCoeff_iff`,
    `Papers.arxiv_2206_03728.propCoeff_unique_of_delRowCol_ne_zero`,
    `Papers.arxiv_2206_03728.propCoeff_eq_div_of_delRowCol_apply_ne_zero`,
    `Papers.arxiv_2206_03728.not_bTransformSolvable_of_no_step2`,
    `Papers.arxiv_2206_03728.not_bTransformTrajectorySolvable_of_no_step2`: existence, uniqueness,
    explicit ratio formula for proportionality constants `w_i`, and vector-field and
    trajectory-level Step 2 obstructions to $B$-transform solvability.
- **Algorithm soundness, completeness, and eigenbasis characterization**:
  - `Papers.arxiv_2206_03728.isBTransformLinearizable_iff_conditions`,
    `Papers.arxiv_2206_03728.algorithm_sound_vectorField`,
    `Papers.arxiv_2206_03728.algorithm_sound_trajectory`,
    `Papers.arxiv_2206_03728.algorithm_complete_of_trajectory_map`,
    `Papers.arxiv_2206_03728.algo_iff_solvable_by_bTransform`,
    `Papers.arxiv_2206_03728.isBTransformLinearizable_mem_span_symmDyad`: full equivalence
    between passing Steps 1–3 and transforming QDE trajectories to LDE trajectories via
    `bTransform B`, together with the symmetric-dyad eigenbasis span characterization.
- **Step 4 linear system particular and general solutions**:
  - `Papers.arxiv_2206_03728.particularSol`, `Papers.arxiv_2206_03728.particularSol_zero`,
    `Papers.arxiv_2206_03728.particularSol_apply`,
    `Papers.arxiv_2206_03728.hasDerivAt_particularSol`,
    `Papers.arxiv_2206_03728.continuous_particularSol`,
    `Papers.arxiv_2206_03728.particularSol_eq_exp_sub_one_mulVec_inv`,
    `Papers.arxiv_2206_03728.particularSol_of_mulVec_eq_zero`: integral formula
    `∫_0^t e^{Ms} w ds` for the inhomogeneous LDE particular solution, its ODE verification,
    invertible closed form `(e^{Mt} - I) M⁻¹ w`, and linear time-dependence in the nullspace of `M`.
  - `Papers.arxiv_2206_03728.ldeSol`, `Papers.arxiv_2206_03728.ldeSol_zero`,
    `Papers.arxiv_2206_03728.continuous_ldeSol`,
    `Papers.arxiv_2206_03728.hasDerivAt_ldeSol`,
    `Papers.arxiv_2206_03728.eqOn_ldeSol_of_hasDerivAt`,
    `Papers.arxiv_2206_03728.eq_ldeSol_of_hasDerivAt`: general LDE solution
    `e^{Mt} y₀ + particularSol M w t` and uniqueness on open intervals and all of `ℝ`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:algo}`, Steps 1–4, lines 214–253) of
`quadratic.tex`:
- Step 1 (lines 220–228): `Papers.arxiv_2206_03728.isBTransformLinearizable_mem_span_symmDyad`.
- Step 2 and `\eqref{eq:prop}` (lines 230–237): `Papers.arxiv_2206_03728.passesPropCond`,
  `Papers.arxiv_2206_03728.exists_propCoeff_iff`,
  `Papers.arxiv_2206_03728.propCoeff_unique_of_delRowCol_ne_zero`,
  `Papers.arxiv_2206_03728.propCoeff_eq_div_of_delRowCol_apply_ne_zero`,
  `Papers.arxiv_2206_03728.not_bTransformSolvable_of_no_step2`,
  `Papers.arxiv_2206_03728.not_bTransformTrajectorySolvable_of_no_step2`.
- Step 3 and `\eqref{eq:ai}` (lines 239–241): `Papers.arxiv_2206_03728.passesColCond`,
  `Papers.arxiv_2206_03728.isBTransformLinearizable`,
  `Papers.arxiv_2206_03728.isBTransformLinearizable_iff_conditions`,
  `Papers.arxiv_2206_03728.algorithm_sound_vectorField`,
  `Papers.arxiv_2206_03728.algorithm_sound_trajectory`,
  `Papers.arxiv_2206_03728.algorithm_complete_of_trajectory_map`,
  `Papers.arxiv_2206_03728.algo_iff_solvable_by_bTransform`.
- Step 4 (lines 243–247): `Papers.arxiv_2206_03728.particularSol`,
  `Papers.arxiv_2206_03728.particularSol_eq_exp_sub_one_mulVec_inv`,
  `Papers.arxiv_2206_03728.particularSol_of_mulVec_eq_zero`,
  `Papers.arxiv_2206_03728.ldeSol`,
  `Papers.arxiv_2206_03728.hasDerivAt_ldeSol`,
  `Papers.arxiv_2206_03728.eqOn_ldeSol_of_hasDerivAt`.
- Non-vacuity and sharpness witnesses (Section 4, lines 273–399):
  `Papers.arxiv_2206_03728.ex2d_isBTransformLinearizable`,
  `Papers.arxiv_2206_03728.ex2d_passesPropCond_not_passesColCond`.
-/

public section

namespace Papers.arxiv_2206_03728

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Steps 2–3 Compatibility Predicates and Proportionality Criterion -/

section CompatibilityPredicates

variable {ι : Type*}

/-- Step 2 proportionality condition: for every index `i`, deleting the `i`-th row and column of
`A i` yields `w i • delRowCol B i`. -/
def passesPropCond (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, delRowCol (A i) i = w i • delRowCol B i

/-- Definitional unfolding of `passesPropCond`. -/
theorem passesPropCond_def (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ) :
    passesPropCond A B w = ∀ i, delRowCol (A i) i = w i • delRowCol B i := by
  rfl

@[simp, grind =]
theorem passesPropCond_iff {A : ι → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {w : ι → ℝ} :
    passesPropCond A B w ↔ ∀ i, delRowCol (A i) i = w i • delRowCol B i := by
  rfl

/-- Rescaling `B` by a nonzero scalar `c` and `w` by `c⁻¹` preserves `passesPropCond`. -/
theorem passesPropCond_smul_iff (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    passesPropCond A (c • B) (c⁻¹ • w) ↔ passesPropCond A B w := by
  simp only [passesPropCond_iff, delRowCol_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  refine forall_congr' fun i ↦ ?_
  rw [mul_comm c⁻¹ (w i), mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Existence of a proportionality vector `w` satisfying `passesPropCond A B w` holds if and only
if each deleted submatrix `delRowCol (A i) i` is a scalar multiple of `delRowCol B i`. -/
theorem exists_propCoeff_iff (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) :
    (∃ w : ι → ℝ, passesPropCond A B w) ↔
      ∀ i, ∃ wi : ℝ, delRowCol (A i) i = wi • delRowCol B i := by
  constructor
  · rintro ⟨w, hw⟩ i
    exact ⟨w i, passesPropCond_iff.mp hw i⟩
  · intro h
    choose w hw using h
    exact ⟨w, passesPropCond_iff.mpr hw⟩

/-- When `delRowCol B i ≠ 0`, the `i`-th proportionality constant `w i` is uniquely determined. -/
theorem propCoeff_unique_of_delRowCol_ne_zero {A : ι → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {i : ι}
    {w₁ w₂ : ℝ} (hB : delRowCol B i ≠ 0)
    (h₁ : delRowCol (A i) i = w₁ • delRowCol B i)
    (h₂ : delRowCol (A i) i = w₂ • delRowCol B i) : w₁ = w₂ := by
  have hdiff : (w₁ - w₂) • delRowCol B i = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h₁.symm.trans h₂
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hB)

/-- Explicit formula for the proportionality coefficient `wi` from any nonzero entry of
`delRowCol B i`. -/
theorem propCoeff_eq_div_of_delRowCol_apply_ne_zero {A : ι → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    {i : ι} {j k : {r : ι // r ≠ i}} {wi : ℝ} (hB : delRowCol B i j k ≠ 0)
    (h : delRowCol (A i) i = wi • delRowCol B i) :
    wi = delRowCol (A i) i j k / delRowCol B i j k := by
  have hjk := congrFun₂ h j k
  simp only [Matrix.smul_apply, smul_eq_mul] at hjk
  exact eq_div_of_mul_eq hB hjk.symm

/-- Step 2 obstruction: if no nonzero symmetric eigenmatrix `(B, lam)` of `coeffMatrix v` admits a
proportionality vector `w` with `passesPropCond A B w`, then no nonzero symmetric `B` can transform
the QDE `(A, v)` into an LDE on `nonNullQuadric B`. -/
theorem not_bTransformSolvable_of_no_step2 [Fintype ι] {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    (hA : ∀ i, (A i).IsSymm)
    (hno : ∀ B : Matrix ι ι ℝ, ∀ lam : ℝ, ∀ w : ι → ℝ,
      B ≠ 0 → isSymmEigenmatrix (coeffMatrix v) B lam → ¬ passesPropCond A B w) :
    ¬ ∃ (B M : Matrix ι ι ℝ) (w : ι → ℝ),
      B.IsSymm ∧ B ≠ 0 ∧ ∀ x ∈ nonNullQuadric B, invBTransformField B M w x = qdeField A v x := by
  classical
  rintro ⟨B, M, w, hSymm, hBne, heq⟩
  obtain ⟨lam, _, _, hVcond, _, hprop, _⟩ :=
    conditions_of_invBTransformField_eq_qdeField hA hSymm hBne heq
  have hEig : isSymmEigenmatrix (coeffMatrix v) B lam :=
    isSymmEigenmatrix_iff.mpr ⟨hSymm, isEigenmatrix_iff.mpr hVcond⟩
  exact hno B lam w hBne hEig (passesPropCond_iff.mpr hprop)

variable [Fintype ι] [DecidableEq ι]

/-- Step 3 column compatibility condition: for every `i`, the `i`-th column `A i *ᵥ e_i` matches
`w i • (B *ᵥ e_i) - B *ᵥ w - (e_i ⬝ᵥ B *ᵥ w) • e_i`. -/
def passesColCond (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, A i *ᵥ Pi.single i 1 =
    w i • (B *ᵥ Pi.single i 1) - B *ᵥ w - ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1

/-- Definitional unfolding of `passesColCond`. -/
theorem passesColCond_def (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ) :
    passesColCond A B w = ∀ i, A i *ᵥ Pi.single i 1 =
      w i • (B *ᵥ Pi.single i 1) - B *ᵥ w -
        ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1 := by
  rfl

@[simp, grind =]
theorem passesColCond_iff {A : ι → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {w : ι → ℝ} :
    passesColCond A B w ↔ ∀ i, A i *ᵥ Pi.single i 1 =
      w i • (B *ᵥ Pi.single i 1) - B *ᵥ w -
        ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1 := by
  rfl

/-- Rescaling `B` by a nonzero scalar `c` and `w` by `c⁻¹` preserves `passesColCond`. -/
theorem passesColCond_smul_iff (A : ι → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (w : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    passesColCond A (c • B) (c⁻¹ • w) ↔ passesColCond A B w := by
  simp only [passesColCond_iff, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine forall_congr' fun i ↦ ?_
  rw [mul_comm c⁻¹ (w i), mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Combined Steps 1–3 linearizability predicate: `B` is a symmetric eigenmatrix of
`coeffMatrix v` with eigenvalue `lam`, and `(B, w)` satisfies both the Step 2 submatrix
proportionality condition and the Step 3 column compatibility condition. -/
def isBTransformLinearizable (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ))
    (B : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) : Prop :=
  isSymmEigenmatrix (coeffMatrix v) B lam ∧ passesPropCond A B w ∧ passesColCond A B w

/-- Definitional unfolding of `isBTransformLinearizable`. -/
theorem isBTransformLinearizable_def (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ))
    (B : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) :
    isBTransformLinearizable A v B w lam =
      (isSymmEigenmatrix (coeffMatrix v) B lam ∧ passesPropCond A B w ∧ passesColCond A B w) := by
  rfl

@[simp, grind =]
theorem isBTransformLinearizable_iff {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} :
    isBTransformLinearizable A v B w lam ↔
      isSymmEigenmatrix (coeffMatrix v) B lam ∧ passesPropCond A B w ∧ passesColCond A B w := by
  rfl

/-- Rescaling `B` by a nonzero scalar `c` and `w` by `c⁻¹` preserves `isBTransformLinearizable`. -/
theorem isBTransformLinearizable_smul_iff (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ))
    (B : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) {c : ℝ} (hc : c ≠ 0) :
    isBTransformLinearizable A v (c • B) (c⁻¹ • w) lam ↔
      isBTransformLinearizable A v B w lam := by
  simp only [isBTransformLinearizable_iff, isSymmEigenmatrix_smul_iff _ _ _ hc,
    passesPropCond_smul_iff _ _ _ hc, passesColCond_smul_iff _ _ _ hc]

end CompatibilityPredicates

/-! ### 2. Algorithm Soundness, Completeness, and Eigenbasis Characterization -/

section SoundnessAndCompleteness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between passing Steps 1–3 (`isBTransformLinearizable`) and satisfying the symmetric
eigenmatrix condition together with the full quadratic kernel equations `A i = quadKernel B w i`
when every `A i` is symmetric. -/
theorem isBTransformLinearizable_iff_conditions {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hA : ∀ i, (A i).IsSymm) :
    isBTransformLinearizable A v B w lam ↔
      isSymmEigenmatrix (coeffMatrix v) B lam ∧ ∀ i, A i = quadKernel B w i := by
  rw [isBTransformLinearizable_iff, passesPropCond_iff, passesColCond_iff]
  refine and_congr_right fun hEig ↦ ?_
  have hB : B.IsSymm := (isSymmEigenmatrix_iff.mp hEig).1
  rw [← forall_and]
  exact forall_congr' fun i ↦ (quadKernel_eq_iff_delRowCol_and_mulVec_single (hA i) hB).symm

private lemma conditions_of_isBTransformLinearizable {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hA : ∀ i, (A i).IsSymm)
    (hlin : isBTransformLinearizable A v B w lam) (hM : M = coeffMatrix v - lam • 1) :
    B.IsSymm ∧ Mᵀ * B + B * M = -(lam • B) ∧ coeffMatrix v = M + lam • 1 ∧
      ∀ i, A i = quadKernel B w i := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions hA).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix v) B lam).mp hEig
  rw [← hM] at hMeig
  exact ⟨hSymm, hMeig, by rw [hM, sub_add_cancel], hKer⟩

/-- Vector-field soundness of the algorithm: if `isBTransformLinearizable A v B w lam` holds and
`M = coeffMatrix v - lam • 1`, then `invBTransformField B M w` agrees with `qdeField A v` on
`nonNullQuadric B`. -/
theorem algorithm_sound_vectorField {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hA : ∀ i, (A i).IsSymm)
    (hlin : isBTransformLinearizable A v B w lam) (hM : M = coeffMatrix v - lam • 1) :
    ∀ x ∈ nonNullQuadric B, invBTransformField B M w x = qdeField A v x := by
  obtain ⟨hSymm, hMeig, hV, hKer⟩ := conditions_of_isBTransformLinearizable hA hlin hM
  exact fun _ hx ↦ invBTransformField_eq_qdeField_of_conditions hSymm hMeig hV hKer hx

/-- Trajectory-level soundness of the algorithm: if `(B, w, lam)` passes Steps 1–3 and
`M = coeffMatrix v - lam • 1`, then any solution `y` of the LDE `(M, w)` at `t` inside
`nonNullQuadric B` pulls back via `bTransform B` to a solution of the QDE `(A, v)` at `t` inside
`nonNullQuadric B`. -/
theorem algorithm_sound_trajectory {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hA : ∀ i, (A i).IsSymm)
    (hlin : isBTransformLinearizable A v B w lam) (hM : M = coeffMatrix v - lam • 1)
    {y : ℝ → ι → ℝ} {t : ℝ} (hy : HasDerivAt y (ldeField M w (y t)) t)
    (hne : y t ∈ nonNullQuadric B) :
    HasDerivAt (fun s ↦ bTransform B (y s)) (qdeField A v (bTransform B (y t))) t ∧
      bTransform B (y t) ∈ nonNullQuadric B := by
  obtain ⟨hSymm, hMeig, hV, hKer⟩ := conditions_of_isBTransformLinearizable hA hlin hM
  exact ⟨hasDerivAt_bTransform_lde_eq_qde hSymm hMeig hV hKer hy hne,
    bTransform_mem_nonNullQuadric hne⟩

/-- Trajectory-level completeness of the algorithm: if `B` is symmetric and nonzero, and every local
solution `x` of the QDE `(A, v)` starting at `x₀ ∈ nonNullQuadric B` transforms under
`bTransform B` into a solution of the LDE `(M, w)` at `t = 0`, then there exists `lam : ℝ` such
that `isBTransformLinearizable A v B w lam` and `M = coeffMatrix v - lam • 1`. -/
theorem algorithm_complete_of_trajectory_map {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} (hA : ∀ i, (A i).IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0)
    (htraj : ∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → ι → ℝ) (ε : ℝ), 0 < ε →
      x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
      HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B x₀)) 0) :
    ∃ lam : ℝ, isBTransformLinearizable A v B w lam ∧ M = coeffMatrix v - lam • 1 := by
  have heq_field : ∀ x₀ ∈ nonNullQuadric B, invBTransformField B M w x₀ = qdeField A v x₀ := by
    intro x₀ hx₀
    have hcd : ContDiffAt ℝ 1 (qdeField A v) x₀ := (contDiff_qdeField A v (n := 1)).contDiffAt
    obtain ⟨x, hx0, ε, hε, hxderiv⟩ :=
      hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    simp only [zero_sub, zero_add] at hxderiv
    have hy0 : HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B x₀)) 0 :=
      htraj x₀ hx₀ x ε hε hx0 hxderiv
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hxderiv0 : HasDerivAt x (qdeField A v x₀) 0 := by
      simpa only [hx0] using hxderiv 0 h0mem
    have hx_cont : ContinuousAt x 0 := hxderiv0.continuousAt
    have hx_mem_ev : ∀ᶠ s in 𝓝 (0 : ℝ), x s ∈ nonNullQuadric B :=
      hx_cont.preimage_mem_nhds ((isOpen_nonNullQuadric B).mem_nhds (by simpa only [hx0] using hx₀))
    have hinv_ev : (fun s ↦ bTransform B (bTransform B (x s))) =ᶠ[𝓝 (0 : ℝ)] x :=
      hx_mem_ev.mono fun s hs ↦ bTransform_bTransform B hs
    have hy0' : HasDerivAt (fun s ↦ bTransform B (x s))
        (ldeField M w (bTransform B (x 0))) 0 := by
      simpa only [hx0] using hy0
    have hback := hasDerivAt_bTransform_of_hasDerivAt_lde hB hy0'
      (bTransform_mem_nonNullQuadric (by simpa only [hx0] using hx₀))
    have hback' : HasDerivAt x (invBTransformField B M w x₀) 0 := by
      have hcongr := hback.congr_of_eventuallyEq hinv_ev.symm
      simpa only [hx0, bTransform_bTransform B hx₀] using hcongr
    exact hback'.unique hxderiv0
  obtain ⟨lam, hV, _, hVcond, _, hprop, hcol⟩ :=
    conditions_of_invBTransformField_eq_qdeField hA hB hBne heq_field
  refine ⟨lam, ?_, eq_sub_of_add_eq hV.symm⟩
  rw [isBTransformLinearizable_iff, isSymmEigenmatrix_iff, isEigenmatrix_iff,
    passesPropCond_iff, passesColCond_iff]
  exact ⟨⟨hB, hVcond⟩, hprop, hcol⟩

/-- Equivalence between `invBTransformField B M w = qdeField A v` on `nonNullQuadric B` and the
existence of an eigenvalue `lam` for which `(B, w, lam)` passes Steps 1–3 with
`M = coeffMatrix v - lam • 1`. -/
theorem isBTransformLinearizable_iff_invBTransformField_eq {A : ι → Matrix ι ι ℝ}
    {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ} (hA : ∀ i, (A i).IsSymm)
    (hB : B.IsSymm) (hBne : B ≠ 0) :
    (∃ lam : ℝ, isBTransformLinearizable A v B w lam ∧ M = coeffMatrix v - lam • 1) ↔
      ∀ x ∈ nonNullQuadric B, invBTransformField B M w x = qdeField A v x := by
  constructor
  · rintro ⟨lam, hlin, hM⟩
    exact algorithm_sound_vectorField hA hlin hM
  · intro heq
    obtain ⟨lam, hV, _, hVcond, _, hprop, hcol⟩ :=
      conditions_of_invBTransformField_eq_qdeField hA hB hBne heq
    refine ⟨lam, ?_, eq_sub_of_add_eq hV.symm⟩
    rw [isBTransformLinearizable_iff, isSymmEigenmatrix_iff, isEigenmatrix_iff,
      passesPropCond_iff, passesColCond_iff]
    exact ⟨⟨hB, hVcond⟩, hprop, hcol⟩

/-- Full soundness-and-completeness characterization of the algorithm: for symmetric `A i` and
nonzero symmetric `B`, `(B, w)` passes Steps 1–3 for `lam` with `M = coeffMatrix v - lam • 1` if
and only if `bTransform B` maps every local QDE solution starting in `nonNullQuadric B` to an LDE
`(M, w)` trajectory at `t = 0`. -/
theorem algo_iff_solvable_by_bTransform {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} (hA : ∀ i, (A i).IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0) :
    (∃ lam : ℝ, isBTransformLinearizable A v B w lam ∧ M = coeffMatrix v - lam • 1) ↔
      ∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → ι → ℝ) (ε : ℝ), 0 < ε →
        x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
        HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B x₀)) 0 := by
  constructor
  · rintro ⟨lam, hlin, hM⟩ x₀ hx₀ x ε hε hx0 hxderiv
    obtain ⟨hSymm, hMeig, hV, hKer⟩ := conditions_of_isBTransformLinearizable hA hlin hM
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hback := hasDerivAt_bTransform_qde_eq_lde hSymm hMeig hV hKer (hxderiv 0 h0mem)
      (by simpa only [hx0] using hx₀)
    simpa only [hx0] using hback
  · exact algorithm_complete_of_trajectory_map hA hB hBne

omit [DecidableEq ι] in
/-- Trajectory-level Step 2 obstruction: if no nonzero symmetric eigenmatrix `(B, lam)` of
`coeffMatrix v` admits `passesPropCond A B w`, then no nonzero symmetric `B` and `(M, w)` can
map every local QDE trajectory in `nonNullQuadric B` via `bTransform B` to an LDE `(M, w)`
trajectory at `t = 0`. -/
theorem not_bTransformTrajectorySolvable_of_no_step2 {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    (hA : ∀ i, (A i).IsSymm)
    (hno : ∀ B : Matrix ι ι ℝ, ∀ lam : ℝ, ∀ w : ι → ℝ,
      B ≠ 0 → isSymmEigenmatrix (coeffMatrix v) B lam → ¬ passesPropCond A B w) :
    ¬ ∃ (B M : Matrix ι ι ℝ) (w : ι → ℝ), B.IsSymm ∧ B ≠ 0 ∧
      ∀ x₀ ∈ nonNullQuadric B, ∀ (x : ℝ → ι → ℝ) (ε : ℝ), 0 < ε →
        x 0 = x₀ → (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
        HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B x₀)) 0 := by
  classical
  rintro ⟨B, M, w, hSymm, hBne, htraj⟩
  obtain ⟨lam, hlin, _⟩ := algorithm_complete_of_trajectory_map hA hSymm hBne htraj
  obtain ⟨hEig, hprop, _⟩ := isBTransformLinearizable_iff.mp hlin
  exact hno B lam w hBne hEig hprop

/-- Eigenbasis span corollary: if `b` is an eigenbasis of `(coeffMatrix v)ᵀ` with eigenvalues `s`,
then any `B` passing Steps 1–3 (`isBTransformLinearizable A v B w lam`) lies in the `ℝ`-span of
the symmetric dyads `symmDyad (b j) (b m)` with `s j + s m = lam`. -/
theorem isBTransformLinearizable_mem_span_symmDyad {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ))
    (hb : ∀ j, (coeffMatrix v)ᵀ *ᵥ b j = s j • b j)
    (hlin : isBTransformLinearizable A v B w lam) :
    B ∈ Submodule.span ℝ { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) } :=
  (isSymmEigenmatrix_iff_mem_span_symmDyad b hb).mp (isBTransformLinearizable_iff.mp hlin).1

end SoundnessAndCompleteness

/-! ### 3. Step 4 Linear System Particular and General Solution -/

section LinearSystemSolution

variable {ι : Type*} [Fintype ι]

private noncomputable def mulVecLeftCLM (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (Matrix.mulVecLin M).toContinuousLinearMap

private lemma mulVecLeftCLM_apply (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    mulVecLeftCLM M x = M *ᵥ x :=
  rfl

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecRightCLM (w : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ w
      map_add' := fun A B ↦ Matrix.add_mulVec A B w
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A w }

private lemma mulVecRightCLM_apply (w : ι → ℝ) (A : Matrix ι ι ℝ) :
    mulVecRightCLM w A = A *ᵥ w :=
  rfl

private lemma hasDerivAt_exp_smul_mulVec [DecidableEq ι] (M : Matrix ι ι ℝ) (w : ι → ℝ)
    (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) *ᵥ w)
      (M *ᵥ (NormedSpace.exp (s • M) *ᵥ w)) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M))
      (M * NormedSpace.exp (s • M)) s :=
    hasDerivAt_exp_smul_const' M s
  have hmul : HasDerivAt (fun u : ℝ ↦ mulVecRightCLM w (NormedSpace.exp (u • M)))
      (mulVecRightCLM w (M * NormedSpace.exp (s • M))) s :=
    (mulVecRightCLM w).hasFDerivAt.comp_hasDerivAt s hexp
  simpa only [mulVecRightCLM_apply, Matrix.mulVec_mulVec] using hmul

private lemma hasDerivAt_exp_smul_mulVec_right [DecidableEq ι] (M : Matrix ι ι ℝ) (w : ι → ℝ)
    (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) *ᵥ w)
      (NormedSpace.exp (s • M) *ᵥ (M *ᵥ w)) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M))
      (NormedSpace.exp (s • M) * M) s :=
    hasDerivAt_exp_smul_const M s
  have hmul : HasDerivAt (fun u : ℝ ↦ mulVecRightCLM w (NormedSpace.exp (u • M)))
      (mulVecRightCLM w (NormedSpace.exp (s • M) * M)) s :=
    (mulVecRightCLM w).hasFDerivAt.comp_hasDerivAt s hexp
  simpa only [mulVecRightCLM_apply, Matrix.mulVec_mulVec] using hmul

private lemma continuous_exp_smul_mulVec [DecidableEq ι] (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_mulVec M w s).continuousAt

end L2OpHelpers

variable [DecidableEq ι]

/-- Particular solution `t ↦ ∫ s in (0 : ℝ)..t, exp (s • M) *ᵥ w` of the inhomogeneous linear
system `y' = M *ᵥ y + w` with `particularSol M w 0 = 0`. -/
@[expose] noncomputable def particularSol (M : Matrix ι ι ℝ) (w : ι → ℝ) (t : ℝ) : ι → ℝ :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • M) *ᵥ w

/-- Definitional unfolding of `particularSol`. -/
theorem particularSol_def (M : Matrix ι ι ℝ) (w : ι → ℝ) (t : ℝ) :
    particularSol M w t = ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • M) *ᵥ w :=
  rfl

@[simp, grind =]
theorem particularSol_zero (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    particularSol M w 0 = 0 := by
  simp only [particularSol_def, intervalIntegral.integral_same]

/-- Coordinatewise formula for `particularSol M w t i`. -/
theorem particularSol_apply (M : Matrix ι ι ℝ) (w : ι → ℝ) (t : ℝ) (i : ι) :
    particularSol M w t i = ∫ s in (0 : ℝ)..t, (NormedSpace.exp (s • M) *ᵥ w) i := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w) volume 0 t :=
    (continuous_exp_smul_mulVec M w).intervalIntegrable 0 t
  have hcomm :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm hint
  exact hcomm.symm

/-- Additivity of `particularSol` in the inhomogeneous term `w`. -/
theorem particularSol_add (M : Matrix ι ι ℝ) (w₁ w₂ : ι → ℝ) (t : ℝ) :
    particularSol M (w₁ + w₂) t = particularSol M w₁ t + particularSol M w₂ t := by
  have h₁ : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w₁) volume 0 t :=
    (continuous_exp_smul_mulVec M w₁).intervalIntegrable 0 t
  have h₂ : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w₂) volume 0 t :=
    (continuous_exp_smul_mulVec M w₂).intervalIntegrable 0 t
  simp only [particularSol_def, Matrix.mulVec_add]
  exact intervalIntegral.integral_add h₁ h₂

/-- Homogeneity of `particularSol` in the inhomogeneous term `w`. -/
theorem particularSol_smul (M : Matrix ι ι ℝ) (c : ℝ) (w : ι → ℝ) (t : ℝ) :
    particularSol M (c • w) t = c • particularSol M w t := by
  simp only [particularSol_def, Matrix.mulVec_smul, intervalIntegral.integral_smul]

/-- Derivative of `particularSol M w`: it solves `y' = M *ᵥ y + w` everywhere on `ℝ`. -/
theorem hasDerivAt_particularSol (M : Matrix ι ι ℝ) (w : ι → ℝ) (t : ℝ) :
    HasDerivAt (particularSol M w) (M *ᵥ particularSol M w t + w) t := by
  have hcont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w :=
    continuous_exp_smul_mulVec M w
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w) volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hftc1 : HasDerivAt (particularSol M w) (NormedSpace.exp (t • M) *ᵥ w) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hcont_deriv : Continuous fun s : ℝ ↦ M *ᵥ (NormedSpace.exp (s • M) *ᵥ w) :=
    (mulVecLeftCLM M).continuous.comp hcont
  have hftc2 :
      ∫ s in (0 : ℝ)..t, M *ᵥ (NormedSpace.exp (s • M) *ᵥ w) =
        NormedSpace.exp (t • M) *ᵥ w - w := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_smul_mulVec M w s) (hcont_deriv.intervalIntegrable 0 t)
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using heq
  have hcomm :
      ∫ s in (0 : ℝ)..t, M *ᵥ (NormedSpace.exp (s • M) *ᵥ w) = M *ᵥ particularSol M w t := by
    simpa only [mulVecLeftCLM_apply, particularSol_def] using
      (mulVecLeftCLM M).intervalIntegral_comp_comm hint
  have hident : NormedSpace.exp (t • M) *ᵥ w = M *ᵥ particularSol M w t + w := by
    rw [← hcomm, hftc2, sub_add_cancel]
  rwa [hident] at hftc1

/-- Continuity of `particularSol M w`. -/
@[continuity, fun_prop]
theorem continuous_particularSol (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    Continuous (particularSol M w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_particularSol M w t).continuousAt

/-- When `w = M *ᵥ u` lies in the range of `M`, `particularSol M w t = (exp (t • M) - 1) *ᵥ u`.
-/
theorem particularSol_of_mulVec_eq {M : Matrix ι ι ℝ} {u w : ι → ℝ} (hu : M *ᵥ u = w) (t : ℝ) :
    particularSol M w t = (NormedSpace.exp (t • M) - 1) *ᵥ u := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • M) *ᵥ u)
        (NormedSpace.exp (s • M) *ᵥ w) s := fun s ↦ by
    simpa only [hu] using hasDerivAt_exp_smul_mulVec_right M u s
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ w) volume 0 t :=
    (continuous_exp_smul_mulVec M w).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
  rw [particularSol_def, hftc, zero_smul, NormedSpace.exp_zero, Matrix.sub_mulVec]

/-- Closed form for `particularSol` when `M` is invertible:
`particularSol M w t = (NormedSpace.exp (t • M) - 1) *ᵥ (M⁻¹ *ᵥ w)`. -/
theorem particularSol_eq_exp_sub_one_mulVec_inv {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (w : ι → ℝ) (t : ℝ) :
    particularSol M w t = (NormedSpace.exp (t • M) - 1) *ᵥ (M⁻¹ *ᵥ w) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine particularSol_of_mulVec_eq ?_ t
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- Nullspace behavior of `particularSol`: when `M *ᵥ w = 0`, `particularSol M w t = t • w`. -/
theorem particularSol_of_mulVec_eq_zero {M : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : M *ᵥ w = 0) (t : ℝ) : particularSol M w t = t • w := by
  have hderiv0 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • M) *ᵥ w) 0 s := fun s ↦ by
    simpa only [hw, Matrix.mulVec_zero] using hasDerivAt_exp_smul_mulVec_right M w s
  have hdiff : Differentiable ℝ fun r : ℝ ↦ NormedSpace.exp (r • M) *ᵥ w :=
    fun s ↦ (hderiv0 s).differentiableAt
  have hconst : ∀ s : ℝ, NormedSpace.exp (s • M) *ᵥ w = w := fun s ↦ by
    have h := is_const_of_deriv_eq_zero hdiff (fun r ↦ (hderiv0 r).deriv) s 0
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using h
  rw [particularSol_def]
  simp only [hconst, intervalIntegral.integral_const, sub_zero]

/-- Coordinatewise formula for `particularSol` of a diagonal matrix `Matrix.diagonal d`. -/
theorem particularSol_of_diagonal (d w : ι → ℝ) (t : ℝ) (i : ι) :
    particularSol (Matrix.diagonal d) w t i =
      if d i = 0 then t * w i else ((Real.exp (d i * t) - 1) / d i) * w i := by
  rw [particularSol_apply]
  have hfun : ∀ s : ℝ,
      (NormedSpace.exp (s • Matrix.diagonal d) *ᵥ w) i = Real.exp (d i * s) * w i := fun s ↦ by
    have hsmul : s • Matrix.diagonal d = Matrix.diagonal (s • d) := by
      ext j k
      simp [Matrix.diagonal_apply]
    rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ,
      Pi.smul_apply, smul_eq_mul, mul_comm s (d i)]
  simp_rw [hfun]
  split_ifs with hdi
  · simp [hdi]
  · have hderiv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ (Real.exp (d i * r) / d i) * w i)
          (Real.exp (d i * s) * w i) s := fun s ↦ by
      have hexp := (Real.hasDerivAt_exp (d i * s)).comp s ((hasDerivAt_id s).const_mul (d i))
      exact ((hexp.div_const (d i)).mul_const (w i)).congr_deriv (by simp [hdi])
    have hcont : Continuous fun s : ℝ ↦ Real.exp (d i * s) * w i := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable 0 t)
    rw [hftc]
    simp only [mul_zero, Real.exp_zero]
    ring

/-- General solution `t ↦ exp (t • M) *ᵥ y₀ + particularSol M w t` of the inhomogeneous linear
system `y' = M *ᵥ y + w` with initial condition `ldeSol M w y₀ 0 = y₀`. -/
@[expose] noncomputable def ldeSol (M : Matrix ι ι ℝ) (w y₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • M) *ᵥ y₀ + particularSol M w t

/-- Definitional unfolding of `ldeSol`. -/
theorem ldeSol_def (M : Matrix ι ι ℝ) (w y₀ : ι → ℝ) (t : ℝ) :
    ldeSol M w y₀ t = NormedSpace.exp (t • M) *ᵥ y₀ + particularSol M w t :=
  rfl

@[simp, grind =]
theorem ldeSol_zero (M : Matrix ι ι ℝ) (w y₀ : ι → ℝ) :
    ldeSol M w y₀ 0 = y₀ := by
  simp only [ldeSol_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, particularSol_zero,
    add_zero]

/-- `ldeSol M w y₀` solves the LDE `y' = ldeField M w y` everywhere on `ℝ`. -/
theorem hasDerivAt_ldeSol (M : Matrix ι ι ℝ) (w y₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (ldeSol M w y₀) (ldeField M w (ldeSol M w y₀ t)) t := by
  have hhom := hasDerivAt_exp_smul_mulVec M y₀ t
  have hpart := hasDerivAt_particularSol M w t
  have hsum : HasDerivAt (fun u ↦ NormedSpace.exp (u • M) *ᵥ y₀ + particularSol M w u)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) + (M *ᵥ particularSol M w t + w)) t :=
    hhom.add hpart
  have hderiv_eq :
      M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) + (M *ᵥ particularSol M w t + w) =
        ldeField M w (ldeSol M w y₀ t) := by
    rw [ldeField_def, ldeSol_def, Matrix.mulVec_add, add_assoc]
  rw [hderiv_eq] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (ldeSol_def M w y₀ u).symm)

/-- Continuity of `ldeSol M w y₀`. -/
@[continuity, fun_prop]
theorem continuous_ldeSol (M : Matrix ι ι ℝ) (w y₀ : ι → ℝ) :
    Continuous (ldeSol M w y₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ldeSol M w y₀ t).continuousAt

omit [DecidableEq ι] in
private lemma lipschitzWith_ldeField (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∃ K : NNReal, LipschitzWith K (ldeField M w) := by
  refine ⟨‖mulVecLeftCLM M‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [ldeField_def, ldeField_def, dist_add_right]
  exact (mulVecLeftCLM M).lipschitzWith.dist_le_mul x y

/-- Uniqueness of solutions to `y' = ldeField M w y` on any open interval containing `0`:
any solution `y` on `Set.Ioo a b` with `0 ∈ Set.Ioo a b` and `y 0 = y₀` coincides with
`ldeSol M w y₀` on `Set.Ioo a b`. -/
theorem eqOn_ldeSol_of_hasDerivAt {M : Matrix ι ι ℝ} {w y₀ : ι → ℝ} {a b : ℝ}
    {y : ℝ → ι → ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hy : ∀ t ∈ Set.Ioo a b, HasDerivAt y (ldeField M w (y t)) t) (hy0 : y 0 = y₀) :
    Set.EqOn y (ldeSol M w y₀) (Set.Ioo a b) := by
  obtain ⟨K, hK⟩ := lipschitzWith_ldeField M w
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ ldeField M w) (s := fun _ ↦ Set.univ)
    (fun _ _ ↦ hK.lipschitzOnWith) h0 (fun t ht ↦ ⟨hy t ht, trivial⟩)
    (fun t _ ↦ ⟨hasDerivAt_ldeSol M w y₀ t, trivial⟩) (by rw [hy0, ldeSol_zero])

/-- Global uniqueness of solutions to `y' = ldeField M w y`: any global solution `y` with
`y 0 = y₀` equals `ldeSol M w y₀`. -/
theorem eq_ldeSol_of_hasDerivAt {M : Matrix ι ι ℝ} {w y₀ : ι → ℝ} {y : ℝ → ι → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt y (ldeField M w (y t)) t) (hy0 : y 0 = y₀) :
    y = ldeSol M w y₀ := by
  obtain ⟨K, hK⟩ := lipschitzWith_ldeField M w
  exact ODE_solution_unique_univ (v := fun _ ↦ ldeField M w) (s := fun _ ↦ Set.univ)
    (fun _ ↦ hK.lipschitzOnWith) (fun t ↦ ⟨hy t, trivial⟩)
    (fun t ↦ ⟨hasDerivAt_ldeSol M w y₀ t, trivial⟩) (by rw [hy0, ldeSol_zero])

end LinearSystemSolution

/-! ### 4. Non-Vacuity and Step 3 Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness from Section 4: the two-dimensional QDE from `\eqref{eq:example}` satisfies
`isBTransformLinearizable` with `B = symmDyad ![2, -2] ![1, 2]`, `w = ![0, 1 / 2]`, and
`lam = -1`. -/
theorem ex2d_isBTransformLinearizable :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ match i with
      | 0 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
      | 1 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)
    let v : Fin 2 → (Fin 2 → ℝ) := fun i ↦ match i with
      | 0 => ![-1, 2]
      | 1 => ![1, 0]
    let B := symmDyad (![2, -2] : Fin 2 → ℝ) ![1, 2]
    let w : Fin 2 → ℝ := ![0, 1 / 2]
    isBTransformLinearizable A v B w (-1) := by
  intro A v B w
  have hEig : isSymmEigenmatrix (coeffMatrix v) B (-1) := by
    have hV : coeffMatrix v = Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 1 else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coeffMatrix_apply, v]
    rw [hV]
    exact ex2d_symmEigenmatrix_witness.1
  refine isBTransformLinearizable_iff.mpr ⟨hEig, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext ⟨j, hj⟩ ⟨k, hk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [delRowCol_apply, A, B, w, symmDyad_apply] at hj hk ⊢
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, w, Matrix.mulVec, dotProduct, symmDyad_apply, Fin.sum_univ_two] <;>
      norm_num

/-- Sharpness witness from Section 4: the symmetric eigenmatrix `B = symmDyad ![2, -2] ![2, -2]`
of the two-dimensional QDE satisfies Step 2 (`passesPropCond`) with `w = ![0, 1 / 4]`, but fails
Step 3 (`passesColCond`) for every choice of `w`. -/
theorem ex2d_passesPropCond_not_passesColCond :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ match i with
      | 0 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
      | 1 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)
    let B := symmDyad (![2, -2] : Fin 2 → ℝ) ![2, -2]
    passesPropCond A B ![0, 1 / 4] ∧ ¬ ∃ w : Fin 2 → ℝ, passesColCond A B w := by
  intro A B
  refine ⟨fun i ↦ ?_, ?_⟩
  · ext ⟨j, hj⟩ ⟨k, hk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [delRowCol_apply, A, B] at hj hk ⊢; norm_num
  · rintro ⟨w, hw⟩
    have h00 := congrFun (hw 0) 0
    have h01 := congrFun (hw 0) 1
    have h11 := congrFun (hw 1) 1
    simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap] at h00 h01 h11
    linarith

end Witnesses

end Papers.arxiv_2206_03728
