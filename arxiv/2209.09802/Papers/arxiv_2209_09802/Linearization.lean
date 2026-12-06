module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2209_09802.System

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Admissible Communities, Equilibria, and Jacobian Linearization

Formalizes Section 3.1 (`arXiv:2209.09802v6`) and Section 4.2, Remark 25:
admissible communities $\mathcal{E}$ and their unique equilibria $u^*$, the Lotka–Volterra
Jacobian matrix $DF(u)$ and its block upper-triangular decomposition `(2)`,
Hurwitz stability of the active species block $B^{11}$ (Lemma 10), the nonnegative
eigenvalue/eigenvector characterization (Lemma 11), and the equivalence of spectral
hyperbolicity with nonvanishing external invasion rates (Remark 25).

## Main declarations

- `IsAdmissibleCommunity`, `admissibleCommunities`, `equilibriumOfCommunity`,
  `isAdmissibleCommunity_iff_inv_neg_pos`, `IsAdmissibleCommunity.existsUnique_equilibrium`:
  admissible communities $\mathcal{E}$ and explicit equilibria $u^*(I)$.
- `lvJacobianMatrix`, `lvField_add_eq`, `hasFDerivAt_lvField`, `communityEquiv`, `lvBlock11`,
  `lvBlock12`, `lvBlock22`, `lvJacobianMatrix_reindex_equilibrium`: Jacobian, quadratic remainder
  expansion, and block upper-triangular form `\eqref{eqn:linearized}`.
- `isHurwitzStable_lvBlock11`, `charpoly_lvJacobian_equilibrium`,
  `spectrum_lvJacobian_equilibrium`, `isSpectrallyHyperbolic_lvJacobian_iff`: Lemmas
  `\label{lem:stab}`, `\label{lem:res}`, and Remark `\label{rem:hypo}`.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  - Section 3.1: `(2)`, Definition 9, Lemma 10, Lemma 11.
  - Section 4.2: Remark 25.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric NormedSpace Polynomial Set Topology

/-! ### 2. Admissible Communities and Equilibria (Section 3.2) -/

section AdmissibleCommunities

variable {ι : Type*}

/-- A subset of species `I : Finset ι` is an **admissible community** of `\eqref{lv}` if there
exists a nonnegative equilibrium `u` whose strictly positive support is `I` (Section 3.2, L393). -/
def IsAdmissibleCommunity [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) : Prop :=
  ∃ u : ι → ℝ, u ∈ nonnegCone ι ∧ lvField A b u = 0 ∧ supportFinset u = I

theorem isAdmissibleCommunity_def [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) :
    IsAdmissibleCommunity A b I =
      (∃ u : ι → ℝ, u ∈ nonnegCone ι ∧ lvField A b u = 0 ∧ supportFinset u = I) := by
  rfl

@[grind =]
theorem isAdmissibleCommunity_iff [Fintype ι] {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Finset ι} :
    IsAdmissibleCommunity A b I ↔
      ∃ u : ι → ℝ, u ∈ nonnegCone ι ∧ lvField A b u = 0 ∧ supportFinset u = I := by
  rfl

/-- The finite family $\mathcal{E} \subset 2^\iota$ of all admissible communities of
`\eqref{lv}`. -/
noncomputable def admissibleCommunities [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Finset (Finset ι) := by
  classical exact Finset.univ.filter (IsAdmissibleCommunity A b)

@[simp]
theorem mem_admissibleCommunities_iff [Fintype ι] {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Finset ι} :
    I ∈ admissibleCommunities A b ↔ IsAdmissibleCommunity A b I := by
  classical simp [admissibleCommunities]

/-- Explicit equilibrium candidate `u^*(I)` associated with a community `I`, obtained by solving
`A(I) v = -b(I)` on `I` and extending by zero outside `I`. -/
noncomputable def equilibriumOfCommunity [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) : ι → ℝ :=
  extendByZero I (-((principalSubmatrix A I)⁻¹ *ᵥ subvector b I))

theorem equilibriumOfCommunity_def [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) :
    equilibriumOfCommunity A b I =
      extendByZero I (-((principalSubmatrix A I)⁻¹ *ᵥ subvector b I)) := by
  rfl

@[simp]
theorem equilibriumOfCommunity_eq_zero_of_notMem [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    equilibriumOfCommunity A b I i = 0 := by
  exact extendByZero_apply_of_notMem _ hi

@[simp]
theorem equilibriumOfCommunity_apply_of_mem [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {I : Finset ι} {i : ι} (hi : i ∈ I) :
    equilibriumOfCommunity A b I i = -((principalSubmatrix A I)⁻¹ *ᵥ subvector b I) ⟨i, hi⟩ := by
  exact extendByZero_apply_of_mem _ hi

section VLCommunity

variable [Fintype ι] [DecidableEq ι]

private lemma mulVec_subvector_equilibrium {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    (b : ι → ℝ) (I : Finset ι) :
    principalSubmatrix A I *ᵥ subvector (equilibriumOfCommunity A b I) I = -subvector b I := by
  have hdet : (principalSubmatrix A I).det ≠ 0 :=
    (appendixC_vlStable_principalSubmatrix hA I).det_ne_zero
  rw [equilibriumOfCommunity, subvector_extendByZero, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- On active coordinates `i ∈ I`, `b_i + (A u*)_i = 0` at `u* = equilibriumOfCommunity A b I`. -/
theorem add_mulVec_equilibriumOfCommunity_of_mem {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {I : Finset ι} {i : ι} (hi : i ∈ I) :
    b i + (A *ᵥ equilibriumOfCommunity A b I) i = 0 := by
  rw [equilibriumOfCommunity, mulVec_extendByZero_of_mem A I _ hi]
  have hmv := congrFun (mulVec_subvector_equilibrium hA b I) ⟨i, hi⟩
  rw [equilibriumOfCommunity, subvector_extendByZero] at hmv
  simp only [Pi.neg_apply, subvector_apply] at hmv
  linarith

/-- For a Volterra–Lyapunov stable matrix `A`, `equilibriumOfCommunity A b I` is an equilibrium of
`lvField A b` for every subset `I`. -/
theorem lvField_equilibriumOfCommunity_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) (I : Finset ι) :
    lvField A b (equilibriumOfCommunity A b I) = 0 := by
  ext i
  rw [lvField_apply, Pi.zero_apply]
  by_cases hi : i ∈ I
  · rw [add_mulVec_equilibriumOfCommunity_of_mem hA b hi, mul_zero]
  · rw [equilibriumOfCommunity_eq_zero_of_notMem A b hi, zero_mul]

/-- Characterization of admissible communities: `I` is admissible iff the solution of
`A(I) v = -b(I)` has strictly positive coordinates. -/
theorem isAdmissibleCommunity_iff_inv_neg_pos {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) (I : Finset ι) :
    IsAdmissibleCommunity A b I ↔
      ∀ i : I, 0 < -((principalSubmatrix A I)⁻¹ *ᵥ subvector b I) i := by
  have hdet : (principalSubmatrix A I).det ≠ 0 :=
    (appendixC_vlStable_principalSubmatrix hA I).det_ne_zero
  constructor
  · rintro ⟨u, hu_nn, hu_eq, rfl⟩
    have hu_ext : u = extendByZero (supportFinset u) (subvector u (supportFinset u)) := by
      ext i
      by_cases hi : i ∈ supportFinset u
      · simp [hi]
      · rw [extendByZero_apply_of_notMem _ hi]
        have hle : u i ≤ 0 := not_lt.mp (by simpa [mem_supportFinset_iff] using hi)
        exact le_antisymm hle (hu_nn i)
    have hsys : principalSubmatrix A (supportFinset u) *ᵥ subvector u (supportFinset u) =
        -subvector b (supportFinset u) := by
      ext ⟨i, hi⟩
      have hpos : 0 < u i := mem_supportFinset_iff.mp hi
      have hF : lvField A b u i = 0 := congrFun hu_eq i
      rw [lvField_apply] at hF
      have hzero : b i + (A *ᵥ u) i = 0 := (mul_eq_zero.mp hF).resolve_left hpos.ne'
      have hmv : (principalSubmatrix A (supportFinset u) *ᵥ
          subvector u (supportFinset u)) ⟨i, hi⟩ = (A *ᵥ u) i := by
        conv_rhs => rw [hu_ext]
        rw [mulVec_extendByZero_of_mem A (supportFinset u) _ hi]
      rw [hmv, Pi.neg_apply, subvector_apply]
      linarith
    have hsol : subvector u (supportFinset u) =
        -((principalSubmatrix A (supportFinset u))⁻¹ *ᵥ subvector b (supportFinset u)) := by
      calc subvector u (supportFinset u)
          = (principalSubmatrix A (supportFinset u))⁻¹ *ᵥ
              (principalSubmatrix A (supportFinset u) *ᵥ subvector u (supportFinset u)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
              Matrix.one_mulVec]
        _ = -((principalSubmatrix A (supportFinset u))⁻¹ *ᵥ subvector b (supportFinset u)) := by
            rw [hsys, Matrix.mulVec_neg]
    intro ⟨i, hi⟩
    have hpos : 0 < u i := mem_supportFinset_iff.mp hi
    have hval := congrFun hsol ⟨i, hi⟩
    simp only [subvector_apply, Pi.neg_apply] at hval
    rw [← hval]
    exact hpos
  · intro hpos
    refine ⟨equilibriumOfCommunity A b I, fun i ↦ ?_, lvField_equilibriumOfCommunity_eq_zero hA b I,
      ?_⟩
    · by_cases hi : i ∈ I
      · rw [equilibriumOfCommunity_apply_of_mem A b hi]
        exact (hpos ⟨i, hi⟩).le
      · rw [equilibriumOfCommunity_eq_zero_of_notMem A b hi]
    · ext i
      rw [mem_supportFinset_iff]
      by_cases hi : i ∈ I
      · rw [equilibriumOfCommunity_apply_of_mem A b hi]
        exact ⟨fun _ ↦ hi, fun _ ↦ hpos ⟨i, hi⟩⟩
      · rw [equilibriumOfCommunity_eq_zero_of_notMem A b hi]
        exact ⟨fun h ↦ False.elim ((lt_irrefl 0) h), fun h ↦ False.elim (hi h)⟩

/-- Every active coordinate `i ∈ I` of `equilibriumOfCommunity A b I` is strictly positive when
`I` is admissible and `A` is Volterra–Lyapunov stable. -/
theorem equilibriumOfCommunity_pos_of_mem {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) {i : ι} (hi : i ∈ I) :
    0 < equilibriumOfCommunity A b I i := by
  rw [equilibriumOfCommunity_apply_of_mem A b hi]
  exact (isAdmissibleCommunity_iff_inv_neg_pos hA b I).mp hI ⟨i, hi⟩

/-- `equilibriumOfCommunity A b I` lies in `nonnegCone ι` for every admissible `I`. -/
theorem equilibriumOfCommunity_mem_nonnegCone {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) :
    equilibriumOfCommunity A b I ∈ nonnegCone ι := fun i ↦ by
  by_cases hi : i ∈ I
  · exact (equilibriumOfCommunity_pos_of_mem hA hI hi).le
  · rw [equilibriumOfCommunity_eq_zero_of_notMem A b hi]

@[simp]
theorem supportFinset_equilibriumOfCommunity {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) :
    supportFinset (equilibriumOfCommunity A b I) = I := by
  ext i
  rw [mem_supportFinset_iff]
  by_cases hi : i ∈ I
  · exact ⟨fun _ ↦ hi, fun _ ↦ equilibriumOfCommunity_pos_of_mem hA hI hi⟩
  · rw [equilibriumOfCommunity_eq_zero_of_notMem A b hi]
    exact ⟨fun h ↦ False.elim ((lt_irrefl 0) h), fun h ↦ False.elim (hi h)⟩

/-- Every admissible community `I` of a Volterra–Lyapunov stable system admits a unique
nonnegative equilibrium supported on `I`, namely `equilibriumOfCommunity A b I`. -/
theorem IsAdmissibleCommunity.existsUnique_equilibrium {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) :
    ∃! u : ι → ℝ, u ∈ nonnegCone ι ∧ lvField A b u = 0 ∧ supportFinset u = I := by
  refine ⟨equilibriumOfCommunity A b I,
    ⟨equilibriumOfCommunity_mem_nonnegCone hA hI,
      lvField_equilibriumOfCommunity_eq_zero hA b I,
      supportFinset_equilibriumOfCommunity hA hI⟩, ?_⟩
  rintro u ⟨hu_nn, hu_eq, rfl⟩
  have hdet : (principalSubmatrix A (supportFinset u)).det ≠ 0 :=
    (appendixC_vlStable_principalSubmatrix hA (supportFinset u)).det_ne_zero
  have hu_ext : u = extendByZero (supportFinset u) (subvector u (supportFinset u)) := by
    ext i
    by_cases hi : i ∈ supportFinset u
    · simp [hi]
    · rw [extendByZero_apply_of_notMem _ hi]
      exact le_antisymm (not_lt.mp (by simpa [mem_supportFinset_iff] using hi)) (hu_nn i)
  have hsys : principalSubmatrix A (supportFinset u) *ᵥ subvector u (supportFinset u) =
      -subvector b (supportFinset u) := by
    ext ⟨i, hi⟩
    have hzero : b i + (A *ᵥ u) i = 0 :=
      (mul_eq_zero.mp (congrFun hu_eq i)).resolve_left (mem_supportFinset_iff.mp hi).ne'
    have hmv : (principalSubmatrix A (supportFinset u) *ᵥ
        subvector u (supportFinset u)) ⟨i, hi⟩ = (A *ᵥ u) i := by
      conv_rhs => rw [hu_ext]
      rw [mulVec_extendByZero_of_mem A (supportFinset u) _ hi]
    rw [hmv, Pi.neg_apply, subvector_apply]
    linarith
  have hsol : subvector u (supportFinset u) =
      -((principalSubmatrix A (supportFinset u))⁻¹ *ᵥ subvector b (supportFinset u)) := by
    calc subvector u (supportFinset u)
        = (principalSubmatrix A (supportFinset u))⁻¹ *ᵥ
            (principalSubmatrix A (supportFinset u) *ᵥ subvector u (supportFinset u)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec]
      _ = -((principalSubmatrix A (supportFinset u))⁻¹ *ᵥ subvector b (supportFinset u)) := by
          rw [hsys, Matrix.mulVec_neg]
  exact hu_ext.trans (by rw [hsol, ← equilibriumOfCommunity_def])

/-- Uniqueness of the nonnegative equilibrium supported on `I ∈ admissibleCommunities A b`. -/
theorem existsUnique_equilibrium_of_mem_admissibleCommunities {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : I ∈ admissibleCommunities A b) :
    ∃! u : ι → ℝ, u ∈ nonnegCone ι ∧ lvField A b u = 0 ∧ supportFinset u = I :=
  (mem_admissibleCommunities_iff.mp hI).existsUnique_equilibrium hA

end VLCommunity

end AdmissibleCommunities

/-! ### 3. Linearization, Jacobian Matrix, and Block Triangular Form (Section 3.2) -/

section LinearizationBlocks

variable {ι : Type*}

/-- Jacobian matrix $DF(u)$ of the Lotka–Volterra vector field `\eqref{lv}` at `u`, given by
$\mathrm{diag}(b + A u) + \mathrm{diag}(u) A$ (Section 3.2, L354–356). -/
def lvJacobianMatrix [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ) :
    Matrix ι ι ℝ :=
  diagonal (fun i ↦ b i + (A *ᵥ u) i) + diagonal u * A

theorem lvJacobianMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ) :
    lvJacobianMatrix A b u = diagonal (fun i ↦ b i + (A *ᵥ u) i) + diagonal u * A := by
  rfl

@[simp]
theorem lvJacobianMatrix_apply [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ)
    (i j : ι) :
    lvJacobianMatrix A b u i j =
      (if i = j then b i + (A *ᵥ u) i else 0) + u i * A i j := by
  simp [lvJacobianMatrix, diagonal_apply, diagonal_mul]

/-- Exact Taylor expansion `F(u + v) - F(u) = DF(u) v + G(v)` with quadratic remainder
`G_i(v) = v_i (A v)_i` (Section 3.2, L352–360). -/
theorem lvField_add_eq [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u v : ι → ℝ) :
    lvField A b (u + v) - lvField A b u =
      lvJacobianMatrix A b u *ᵥ v + fun i ↦ v i * (A *ᵥ v) i := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, lvField_apply, lvJacobianMatrix, Matrix.add_mulVec,
    Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  ring

/-- Fréchet derivative `HasFDerivAt` of `lvField A b` at any `u : ι → ℝ`. -/
theorem hasFDerivAt_lvField [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ) :
    HasFDerivAt (lvField A b)
      (LinearMap.toContinuousLinearMap (lvJacobianMatrix A b u).mulVecLin) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let KA : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let δ : ℝ := c / (‖KA‖ + 1)
  have hδ : 0 < δ := div_pos hc (by positivity)
  filter_upwards [ball_mem_nhds (0 : ι → ℝ) hδ] with v hv
  rw [mem_ball_zero_iff] at hv
  have hdiff : lvField A b (u + v) - lvField A b u -
      (LinearMap.toContinuousLinearMap (lvJacobianMatrix A b u).mulVecLin) v =
      fun i ↦ v i * (A *ᵥ v) i := by
    change lvField A b (u + v) - lvField A b u - lvJacobianMatrix A b u *ᵥ v = _
    rw [lvField_add_eq, add_sub_cancel_left]
  rw [hdiff]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  have hvi : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  have hAvi : |(A *ᵥ v) i| ≤ ‖KA‖ * ‖v‖ :=
    (norm_le_pi_norm (A *ᵥ v) i).trans (KA.le_opNorm v)
  have hsq : ‖KA‖ * ‖v‖ ≤ c := by
    have h1 : (‖KA‖ + 1) * ‖v‖ < c := by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖KA‖ + 1)).mp hv
    nlinarith [norm_nonneg v]
  calc |v i| * |(A *ᵥ v) i| ≤ ‖v‖ * (‖KA‖ * ‖v‖) :=
        mul_le_mul hvi hAvi (abs_nonneg _) (norm_nonneg _)
    _ = (‖KA‖ * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)

@[simp]
theorem fderiv_lvField [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ) :
    fderiv ℝ (lvField A b) u =
      LinearMap.toContinuousLinearMap (lvJacobianMatrix A b u).mulVecLin :=
  (hasFDerivAt_lvField A b u).fderiv

private lemma charpoly_mulVecLin [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).charpoly =
      M.charpoly := by
  simp

@[simp]
theorem isSpectrallyHyperbolic_mulVecLin_iff [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin).IsSpectrallyHyperbolic ↔
      M.IsSpectrallyHyperbolic := by
  simp [ContinuousLinearMap.isSpectrallyHyperbolic_iff, Matrix.isSpectrallyHyperbolic_iff]

/-- Community partition equivalence splitting `ι` into active species `I` and absent species
`{i : ι // i ∉ I}`. -/
noncomputable def communityEquiv (I : Finset ι) : ι ≃ I ⊕ {i : ι // i ∉ I} := by
  classical
  exact
    { toFun := fun i ↦ if h : i ∈ I then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases h : i ∈ I <;> simp [h]
      right_inv := by rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [hi] }

@[simp]
theorem communityEquiv_apply_of_mem {I : Finset ι} {i : ι} (hi : i ∈ I) :
    communityEquiv I i = Sum.inl ⟨i, hi⟩ := by
  classical simp [communityEquiv, hi]

@[simp]
theorem communityEquiv_apply_of_notMem {I : Finset ι} {i : ι} (hi : i ∉ I) :
    communityEquiv I i = Sum.inr ⟨i, hi⟩ := by
  classical simp [communityEquiv, hi]

@[simp]
theorem communityEquiv_symm_inl (I : Finset ι) (i : I) :
    (communityEquiv I).symm (Sum.inl i) = i.1 := by
  rfl

@[simp]
theorem communityEquiv_symm_inr (I : Finset ι) (j : {k : ι // k ∉ I}) :
    (communityEquiv I).symm (Sum.inr j) = j.1 := by
  rfl

/-- Active-species Jacobian block `B^{11}_{ij} = u_i a_{ij}` on `I × I` (`\eqref{eqn:linearized}`,
L390). -/
def lvBlock11 [DecidableEq ι] (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι) :
    Matrix I I ℝ :=
  diagonal (subvector u I) * principalSubmatrix A I

theorem lvBlock11_def [DecidableEq ι] (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι) :
    lvBlock11 A u I = diagonal (subvector u I) * principalSubmatrix A I := by
  rfl

@[simp]
theorem lvBlock11_apply [DecidableEq ι] (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι)
    (i j : I) : lvBlock11 A u I i j = u i.1 * A i.1 j.1 := by
  simp [lvBlock11, diagonal_mul]

/-- Off-diagonal coupling block `B^{12}_{ij} = u_i a_{ij}` for `i ∈ I` and `j ∉ I`
(`\eqref{eqn:linearized}`, L386). -/
def lvBlock12 (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι) :
    Matrix I {k : ι // k ∉ I} ℝ :=
  Matrix.of fun i j ↦ u i.1 * A i.1 j.1

theorem lvBlock12_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι) :
    lvBlock12 A u I = Matrix.of fun i j ↦ u i.1 * A i.1 j.1 := by
  rfl

@[simp]
theorem lvBlock12_apply (A : Matrix ι ι ℝ) (u : ι → ℝ) (I : Finset ι)
    (i : I) (j : {k : ι // k ∉ I}) : lvBlock12 A u I i j = u i.1 * A i.1 j.1 := by
  rfl

/-- Diagonal external-invasion Jacobian block `B^{22}_{jj} = b_j + (Au)_j` on `{k // k ∉ I}`
(`\eqref{eqn:linearized}`, L390). -/
def lvBlock22 [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ) (I : Finset ι) :
    Matrix {k : ι // k ∉ I} {k : ι // k ∉ I} ℝ :=
  diagonal fun j ↦ b j.1 + (A *ᵥ u) j.1

theorem lvBlock22_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ)
    (I : Finset ι) : lvBlock22 A b u I = diagonal fun j ↦ b j.1 + (A *ᵥ u) j.1 := by
  rfl

@[simp]
theorem lvBlock22_apply [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b u : ι → ℝ)
    (I : Finset ι) (i j : {k : ι // k ∉ I}) :
    lvBlock22 A b u I i j = if i = j then b i.1 + (A *ᵥ u) i.1 else 0 := by
  simp [lvBlock22, diagonal_apply]

/-- Block upper-triangular representation `\eqref{eqn:linearized}` of `lvJacobianMatrix A b u`
along `communityEquiv I` whenever `u` vanishes off `I` and balances `b + A u = 0` on `I`. -/
theorem lvJacobianMatrix_reindex_equilibrium [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b u : ι → ℝ} {I : Finset ι}
    (hu_on : ∀ i ∈ I, b i + (A *ᵥ u) i = 0) (hu_off : ∀ i ∉ I, u i = 0) :
    reindex (communityEquiv I) (communityEquiv I) (lvJacobianMatrix A b u) =
      fromBlocks (lvBlock11 A u I) (lvBlock12 A u I) 0 (lvBlock22 A b u I) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij; simp [Matrix.reindex_apply, hu_on i.1 i.2]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [Matrix.reindex_apply, hval]
  · have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
    simp [Matrix.reindex_apply, hne]
  · have hne : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
    simp [Matrix.reindex_apply, hne, hu_off i.1 i.2]
  · by_cases hij : i = j
    · subst hij; simp [Matrix.reindex_apply, hu_off i.1 i.2]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [Matrix.reindex_apply, hij, hval, hu_off i.1 i.2]

end LinearizationBlocks

/-! ### 4. Stability of `B^{11}`, Spectrum of `DF(u^*)`, and Hyperbolicity -/

section SpectrumAndHyperbolicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma `\label{lem:stab}` (L398–403)**: when `A` is Volterra–Lyapunov stable and `I` is an
admissible community, the active-species Jacobian block `B^{11} = \mathrm{diag}(u^*(I)) A(I)` at
`u^* = equilibriumOfCommunity A b I` is Hurwitz stable. -/
theorem isHurwitzStable_lvBlock11 {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {b : ι → ℝ} {I : Finset ι} (hI : IsAdmissibleCommunity A b I) :
    (lvBlock11 A (equilibriumOfCommunity A b I) I).IsHurwitzStable := by
  have hD : (principalSubmatrix A I).IsDStable :=
    appendixC_vlStable_isDStable (appendixC_vlStable_principalSubmatrix hA I)
  exact hD (subvector (equilibriumOfCommunity A b I) I) fun i ↦
    equilibriumOfCommunity_pos_of_mem hA hI i.2

/-- **Characteristic polynomial factorization** (`\label{lem:res}`, L405–407): at an admissible
equilibrium `u^* = equilibriumOfCommunity A b I`, `(lvJacobianMatrix A b u^*).charpoly` factors
into `(lvBlock11 A u^* I).charpoly` times the linear factors `X - C (b_j + (A u^*)_j)` for
`j ∉ I`. -/
theorem charpoly_lvJacobian_equilibrium {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    (b : ι → ℝ) (I : Finset ι) :
    let u := equilibriumOfCommunity A b I
    (lvJacobianMatrix A b u).charpoly =
      (lvBlock11 A u I).charpoly *
        ∏ j : {k : ι // k ∉ I}, (X - C (b j.1 + (A *ᵥ u) j.1)) := by
  intro u
  have hre := lvJacobianMatrix_reindex_equilibrium (A := A) (b := b) (u := u) (I := I)
    (fun i hi ↦ add_mulVec_equilibriumOfCommunity_of_mem hA b hi)
    (fun i hi ↦ equilibriumOfCommunity_eq_zero_of_notMem A b hi)
  rw [← Matrix.charpoly_reindex (communityEquiv I), hre, Matrix.charpoly_fromBlocks_zero₂₁,
    lvBlock22_def, Matrix.charpoly_diagonal]

/-- Root characterization for the factored characteristic polynomial of `lvJacobianMatrix`. -/
theorem aeval_charpoly_lvJacobian_equilibrium_iff {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) (I : Finset ι) (z : ℂ) :
    let u := equilibriumOfCommunity A b I
    aeval z (lvJacobianMatrix A b u).charpoly = 0 ↔
      aeval z (lvBlock11 A u I).charpoly = 0 ∨
        ∃ j : {k : ι // k ∉ I}, z = ((b j.1 + (A *ᵥ u) j.1 : ℝ) : ℂ) := by
  intro u
  have hchar : (lvJacobianMatrix A b u).charpoly =
      (lvBlock11 A u I).charpoly * ∏ j : {k : ι // k ∉ I}, (X - C (b j.1 + (A *ᵥ u) j.1)) :=
    charpoly_lvJacobian_equilibrium hA b I
  rw [hchar, map_mul, mul_eq_zero, map_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- **Lemma `\label{lem:res}` (L405–421)**: for an admissible community `I` of a Volterra–Lyapunov
stable system, every eigenvalue `z` of `lvJacobianMatrix A b u^*` with `0 ≤ z.re` is real and
equals an external invasion rate `b_j + (A u^*)_j` for some `j ∉ I`, and every such `j ∉ I` with
`0 ≤ b_j + (A u^*)_j` has a real eigenvector `x` with `x_j = 1` and `x_k = 0` for `k ∉ I, k ≠ j`.
-/
theorem spectrum_lvJacobian_equilibrium {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {b : ι → ℝ} {I : Finset ι} (hI : IsAdmissibleCommunity A b I) :
    let u := equilibriumOfCommunity A b I
    (∀ z : ℂ, aeval z (lvJacobianMatrix A b u).charpoly = 0 → 0 ≤ z.re →
      ∃ j : {k : ι // k ∉ I}, z = ((b j.1 + (A *ᵥ u) j.1 : ℝ) : ℂ)) ∧
    (∀ j ∉ I, 0 ≤ b j + (A *ᵥ u) j →
      ∃ x : ι → ℝ, x j = 1 ∧ (∀ k ∉ I, k ≠ j → x k = 0) ∧
        lvJacobianMatrix A b u *ᵥ x = (b j + (A *ᵥ u) j) • x) := by
  intro u
  have hB11 := Matrix.isHurwitzStable_iff.mp (isHurwitzStable_lvBlock11 hA hI)
  refine ⟨fun z hz hre ↦ ?_, fun j hj hμ ↦ ?_⟩
  · rcases (aeval_charpoly_lvJacobian_equilibrium_iff hA b I z).mp hz with h11 | ⟨j, hj⟩
    · exact absurd (hB11 z h11) (not_lt.mpr hre)
    · exact ⟨j, hj⟩
  · let μ : ℝ := b j + (A *ᵥ u) j
    have hμ_ne : (lvBlock11 A u I).charpoly.eval μ ≠ 0 := by
      intro heval
      have haeval : aeval (μ : ℂ) (lvBlock11 A u I).charpoly = 0 := by
        have hcast : aeval (algebraMap ℝ ℂ μ) (lvBlock11 A u I).charpoly =
            algebraMap ℝ ℂ ((lvBlock11 A u I).charpoly.eval μ) := by
          rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
            Polynomial.eval₂_id]
        change aeval (algebraMap ℝ ℂ μ) (lvBlock11 A u I).charpoly = 0
        rw [hcast, heval, map_zero]
      have hlt : (μ : ℂ).re < 0 := hB11 (μ : ℂ) haeval
      exact (not_lt.mpr hμ) (by simpa using hlt)
    let M : Matrix I I ℝ := Matrix.scalar I μ - lvBlock11 A u I
    have hM_det : M.det ≠ 0 := by
      rwa [← Matrix.eval_charpoly (lvBlock11 A u I) μ]
    let e_j : {k : ι // k ∉ I} → ℝ := Pi.single ⟨j, hj⟩ (1 : ℝ)
    let x_I : I → ℝ := M⁻¹ *ᵥ (lvBlock12 A u I *ᵥ e_j)
    let x : ι → ℝ := (Sum.elim x_I e_j) ∘ communityEquiv I
    have hx_block : (Sum.elim x_I e_j : I ⊕ {k : ι // k ∉ I} → ℝ) =
        x ∘ (communityEquiv I).symm := by
      ext s; simp [x]
    have hB11_eq : lvBlock11 A u I *ᵥ x_I + lvBlock12 A u I *ᵥ e_j = μ • x_I := by
      have hinv : M *ᵥ x_I = lvBlock12 A u I *ᵥ e_j := by
        dsimp [x_I]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
          Matrix.one_mulVec]
      have hsub : μ • x_I - lvBlock11 A u I *ᵥ x_I = lvBlock12 A u I *ᵥ e_j := by
        simpa [M, Matrix.sub_mulVec, Matrix.scalar_apply] using hinv
      exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hsub).symm
    have hB22_eq : lvBlock22 A b u I *ᵥ e_j = μ • e_j := by
      ext k
      by_cases hk : k = ⟨j, hj⟩
      · subst hk
        simp [lvBlock22, e_j, μ]
      · simp [lvBlock22, e_j, hk]
    have hre := lvJacobianMatrix_reindex_equilibrium (A := A) (b := b) (u := u) (I := I)
      (fun i hi ↦ add_mulVec_equilibriumOfCommunity_of_mem hA b hi)
      (fun i hi ↦ equilibriumOfCommunity_eq_zero_of_notMem A b hi)
    have hblock_mv :
        reindex (communityEquiv I) (communityEquiv I) (lvJacobianMatrix A b u) *ᵥ
          Sum.elim x_I e_j = μ • Sum.elim x_I e_j := by
      rw [hre, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, zero_add, hB11_eq, hB22_eq]
      ext (k | k) <;> simp
    have hfull : lvJacobianMatrix A b u *ᵥ x = μ • x := by
      ext k
      have hk := congrFun hblock_mv (communityEquiv I k)
      have hrow : (reindex (communityEquiv I) (communityEquiv I) (lvJacobianMatrix A b u) *ᵥ
          Sum.elim x_I e_j) (communityEquiv I k) = (lvJacobianMatrix A b u *ᵥ x) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, submatrix_apply,
          Equiv.symm_apply_apply]
        refine Fintype.sum_equiv (communityEquiv I).symm _ _ fun s ↦ ?_
        simp [x]
      rw [← hrow, hk, Pi.smul_apply, Pi.smul_apply]
      simp [x]
    refine ⟨x, ?_, fun k hk hkj ↦ ?_, hfull⟩
    · simp [x, hj, e_j]
    · have hne : (⟨k, hk⟩ : {m : ι // m ∉ I}) ≠ ⟨j, hj⟩ := fun h ↦ hkj (congrArg Subtype.val h)
      simp [x, hk, e_j, hne]

/-- **Remark `\label{rem:hypo}` (L583–585)**: when `A` is Volterra–Lyapunov stable and `I` is an
admissible community, the Jacobian `lvJacobianMatrix A b (equilibriumOfCommunity A b I)` is
spectrally hyperbolic if and only if all external invasion rates `b_j + (A u^*)_j` (`j ∉ I`) are
nonzero. -/
theorem isSpectrallyHyperbolic_lvJacobian_iff {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) :
    let u := equilibriumOfCommunity A b I
    (lvJacobianMatrix A b u).IsSpectrallyHyperbolic ↔
      ∀ j ∉ I, b j + (A *ᵥ u) j ≠ 0 := by
  intro u
  rw [Matrix.isSpectrallyHyperbolic_iff]
  constructor
  · intro hhyp j hj hzero
    have haeval : aeval (0 : ℂ) (lvJacobianMatrix A b u).charpoly = 0 :=
      (aeval_charpoly_lvJacobian_equilibrium_iff hA b I 0).mpr
        (Or.inr ⟨⟨j, hj⟩, by simp [u, hzero]⟩)
    exact hhyp 0 haeval Complex.zero_re
  · intro hne z hz hre
    rcases (aeval_charpoly_lvJacobian_equilibrium_iff hA b I z).mp hz with h11 | ⟨j, hj⟩
    · have hlt : z.re < 0 := Matrix.isHurwitzStable_iff.mp (isHurwitzStable_lvBlock11 hA hI) z h11
      linarith
    · have hre0 : b j.1 + (A *ᵥ u) j.1 = 0 := by
        simpa [hj] using hre
      exact hne j.1 j.2 hre0

end SpectrumAndHyperbolicity

end Papers.arxiv_2209_09802
