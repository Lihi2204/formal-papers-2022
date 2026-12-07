module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995v1, https://arxiv.org/abs/2208.02995v1 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Papers.arxiv_2208_02995.PreconditionedKrylov

/-!
# Repaired Projected Preconditioned CG (`EMIN_PCG`), All-Step Nullspace Equivalence, and Convergence

Formalization of Algorithm 3 (`EMIN_PCG`, `EMIN.tex:778-830`), its exact all-step equivalence with
split-preconditioned Conjugate Gradients on the reduced nullspace operator `Zᵀ * K * Z`, sharp
Chebyshev energy-norm contraction, Krylov error optimality and finite termination, the Erratum 5
counterexample on unprojected initial residuals, and the joint intended-domain witness combining
rowwise `(Q, Z)` bases, diagonal projection identities, Schur complements, Jacobi / block-SGS
preconditioners, and multi-step `EMIN_PCG` convergence.

## Main declarations

- **Algorithm sequence & observables**: `eminPcgSeq`, `eminPcgSeq_zero`, `eminPcgDeltaW`,
  `eminPcgResidual`, `eminPcgSearchDir`, `eminPcgGamma`, `eminPcgAlpha`, `eminPcgEnergyDiff`,
  `nullspacePcgDeltaW`.
- **Invariants & KKT stationarity**: `eminPcg_invariants`, `eminPcg_fixed_point_of_kkt`.
- **All-step nullspace equivalence & convergence**: `eminPcgDeltaW_eq_nullspacePcgDeltaW`,
  `nullspacePcg_chebyshev_sharp_le`, `eminPcg_chebyshev_sharp_le`,
  `eminPcg_krylov_optimality_and_termination`.
- **Erratum 5 witness & joint intended-domain witness**: `erratum_pcg_unprojected_rhs`,
  `full_paper_emin_pcg_witness`.

## Source correspondence

- `EMIN.tex`:
  - Algorithm 3 & Section 3.4.1 (`EMIN.tex:778-830`): `eminPcgSeq`,
    `eminPcgDeltaW`, `eminPcgResidual`, `eminPcgSearchDir`, `eminPcgGamma`, `eminPcgAlpha`,
    `eminPcgEnergyDiff`, `nullspacePcgDeltaW`, `eminPcg_invariants`,
    `eminPcg_fixed_point_of_kkt`, `eminPcgDeltaW_eq_nullspacePcgDeltaW`,
    `nullspacePcg_chebyshev_sharp_le`, `eminPcg_chebyshev_sharp_le`,
    `eminPcg_krylov_optimality_and_termination`.

## Formalization notes

- **Sign on single-step energy change (`EMIN.tex:806`)**: Algorithm 3 line 806 omits the minus
  sign in the single-step energy change (`eminPcgEnergyDiff` restores `-(γ_k * α_k)`).
- **Initial residual projection (`EMIN.tex:793, 826-827`)**: Algorithm 3 line 793 initializes
  `r = f - Π_B K w₀` without projecting `f` onto `ker Bᵀ`, violating `Bᵀ r = 0`, KKT stationarity,
  and positivity of `γ_0` under non-diagonal SPD preconditioners; witnessed in
  `Papers.arxiv_2208_02995.erratum_pcg_unprojected_rhs` and repaired via `r_0 = Π_B (f - K w₀)`.
-/

public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace MatrixOrder

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

private lemma isUnitaryCols_iff_transpose_mul_self {m k : Type*} [Fintype m] [DecidableEq k]
    (Z : Matrix m k ℝ) : Z.IsUnitaryCols ↔ Zᵀ * Z = 1 := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma blockDiagonal'_smul_one_eq_diagonal {ι : Type*} [DecidableEq ι] {m : ι → Type*}
    [∀ i, DecidableEq (m i)] (d : ι → ℝ) :
    Matrix.blockDiagonal' (fun i : ι ↦ d i • (1 : Matrix (m i) (m i) ℝ)) =
      Matrix.diagonal (fun x : Σ i : ι, m i ↦ d x.1) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [Matrix.diagonal_apply]; by_cases hi : i₁ = i₂
  · subst hi; rw [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, show (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₁, j₂⟩ from fun h ↦ by cases h; exact hj rfl]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi,
      show (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₂, j₂⟩ from fun h ↦ by cases h; exact hi rfl]

/-! ### 1. Repaired Projected Preconditioned CG Recurrence and Invariants -/

section EminPCG
section AlgorithmSequence
variable {m : Type*} [Fintype m]

/-- Pure recursive state `(Δw_k, r_k, y_k, γ_{k-1})` of repaired projected preconditioned CG with
energy matrix `K`, orthogonal projector `piB`, and SPD preconditioner inverse `M_inv`. -/
@[expose]
noncomputable def eminPcgSeq (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    ℕ → (m → ℝ) × (m → ℝ) × (m → ℝ) × ℝ
  | 0 => (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0)
  | k + 1 =>
    let st := eminPcgSeq K piB M_inv f w₀ k
    let z := piB *ᵥ (M_inv *ᵥ st.2.1); let γ := st.2.1 ⬝ᵥ z
    let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
    let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
    (st.1 + α • y, st.2.1 - α • y_breve, y, γ)

@[simp, grind =] theorem eminPcgSeq_zero (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    eminPcgSeq K piB M_inv f w₀ 0 = (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0) := by rfl

/-- Correction vector `Δw_k` after `k` steps of repaired projected preconditioned CG. -/
@[expose]
noncomputable def eminPcgDeltaW (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  (eminPcgSeq K piB M_inv f w₀ k).1

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgDeltaW`. -/
theorem eminPcgDeltaW_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgDeltaW K piB M_inv f w₀ k = (eminPcgSeq K piB M_inv f w₀ k).1 := by rfl

@[simp, grind =] theorem eminPcgDeltaW_zero (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    eminPcgDeltaW K piB M_inv f w₀ 0 = 0 := by rfl

/-- Projected residual vector `r_k` after `k` steps of repaired projected preconditioned CG. -/
@[expose]
noncomputable def eminPcgResidual (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  (eminPcgSeq K piB M_inv f w₀ k).2.1

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgResidual`. -/
theorem eminPcgResidual_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgResidual K piB M_inv f w₀ k = (eminPcgSeq K piB M_inv f w₀ k).2.1 := by rfl

@[simp, grind =] theorem eminPcgResidual_zero (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    eminPcgResidual K piB M_inv f w₀ 0 = piB *ᵥ (f - K *ᵥ w₀) := by rfl

/-- Search direction `y_k` computed at step `k` of repaired projected preconditioned CG. -/
@[expose]
noncomputable def eminPcgSearchDir (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  let st := eminPcgSeq K piB M_inv f w₀ k; let z := piB *ᵥ (M_inv *ᵥ st.2.1)
  if k = 0 then z else z + ((st.2.1 ⬝ᵥ z) / st.2.2.2) • st.2.2.1

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgSearchDir`. -/
theorem eminPcgSearchDir_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgSearchDir K piB M_inv f w₀ k =
      let st := eminPcgSeq K piB M_inv f w₀ k; let z := piB *ᵥ (M_inv *ᵥ st.2.1)
      if k = 0 then z else z + ((st.2.1 ⬝ᵥ z) / st.2.2.2) • st.2.2.1 := by rfl

/-- Preconditioned residual inner product `γ_k = r_k ⬝ᵥ (piB *ᵥ (M_inv *ᵥ r_k))`. -/
@[expose]
noncomputable def eminPcgGamma (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : ℝ :=
  let r := eminPcgResidual K piB M_inv f w₀ k; r ⬝ᵥ (piB *ᵥ (M_inv *ᵥ r))

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgGamma`. -/
theorem eminPcgGamma_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgGamma K piB M_inv f w₀ k =
      let r := eminPcgResidual K piB M_inv f w₀ k; r ⬝ᵥ (piB *ᵥ (M_inv *ᵥ r)) := by rfl

/-- Step length `α_k = γ_k / (y_k ⬝ᵥ (piB *ᵥ (K *ᵥ y_k)))`. -/
@[expose]
noncomputable def eminPcgAlpha (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : ℝ :=
  let y := eminPcgSearchDir K piB M_inv f w₀ k
  eminPcgGamma K piB M_inv f w₀ k / (y ⬝ᵥ (piB *ᵥ (K *ᵥ y)))

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgAlpha`. -/
theorem eminPcgAlpha_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgAlpha K piB M_inv f w₀ k =
      let y := eminPcgSearchDir K piB M_inv f w₀ k
      eminPcgGamma K piB M_inv f w₀ k / (y ⬝ᵥ (piB *ᵥ (K *ᵥ y))) := by rfl

/-- Repaired signed single-step energy decrement `ΔE_k = -(γ_k * α_k)`. -/
noncomputable def eminPcgEnergyDiff (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) : ℝ :=
  -(eminPcgGamma K piB M_inv f w₀ k * eminPcgAlpha K piB M_inv f w₀ k)

/-- Definitional expansion of `Papers.«arxiv-2208.02995».eminPcgEnergyDiff`. -/
theorem eminPcgEnergyDiff_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgEnergyDiff K piB M_inv f w₀ k =
      -(eminPcgGamma K piB M_inv f w₀ k * eminPcgAlpha K piB M_inv f w₀ k) := by rfl

/-- Nullspace PCG correction `Z *ᵥ ((Zᵀ * K * Z).pcgIterate (Zᵀ * M_inv * Z) b_Z 0 k).ofLp`. -/
noncomputable def nullspacePcgDeltaW {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    (K M_inv : Matrix m m ℝ) (Z : Matrix m k₁ ℝ) (f w₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  Z *ᵥ ((Zᵀ * K * Z).pcgIterate (Zᵀ * M_inv * Z) (WithLp.toLp 2 (Zᵀ *ᵥ (f - K *ᵥ w₀))) 0 k).ofLp

/-- Definitional expansion of `Papers.«arxiv-2208.02995».nullspacePcgDeltaW`. -/
theorem nullspacePcgDeltaW_def {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    (K M_inv : Matrix m m ℝ) (Z : Matrix m k₁ ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    nullspacePcgDeltaW K M_inv Z f w₀ k =
      Z *ᵥ ((Zᵀ * K * Z).pcgIterate (Zᵀ * M_inv * Z)
        (WithLp.toLp 2 (Zᵀ *ᵥ (f - K *ᵥ w₀))) 0 k).ofLp := by rfl
end AlgorithmSequence

section InvariantsAndEquivalence
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Subspace, residual, and feasibility invariants of repaired projected PCG** at step `k`. -/
theorem eminPcg_invariants (K M_inv : Matrix m m ℝ) (B : Matrix m n ℝ)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ) (k : ℕ) :
    let piB := orthoProjB B
    let Δw := eminPcgDeltaW K piB M_inv f w₀ k
    let r := eminPcgResidual K piB M_inv f w₀ k
    let y := eminPcgSearchDir K piB M_inv f w₀ k
    piB *ᵥ Δw = Δw ∧ Bᵀ *ᵥ Δw = 0 ∧ Bᵀ *ᵥ (w₀ + Δw) = g ∧
      piB *ᵥ r = r ∧ Bᵀ *ᵥ r = 0 ∧ piB *ᵥ y = y ∧ Bᵀ *ᵥ y = 0 ∧
      r = piB *ᵥ (f - K *ᵥ (w₀ + Δw)) := by
  let piB := orthoProjB B
  have hpi_idem : ∀ v : m → ℝ, piB *ᵥ (piB *ᵥ v) = piB *ᵥ v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, orthoProjB_mul_self]
  have hcore : ∀ j : ℕ,
      let st := eminPcgSeq K piB M_inv f w₀ j
      piB *ᵥ st.1 = st.1 ∧ piB *ᵥ st.2.1 = st.2.1 ∧ piB *ᵥ st.2.2.1 = st.2.2.1 ∧
        st.2.1 = piB *ᵥ (f - K *ᵥ (w₀ + st.1)) := fun j ↦ by
    induction j with
    | zero =>
      dsimp only [eminPcgSeq]; rw [Matrix.mulVec_zero, add_zero]
      exact ⟨rfl, hpi_idem _, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hΔw, hr, hy_prev, hr_eq⟩ := ih
      set st := eminPcgSeq K piB M_inv f w₀ j; set z := piB *ᵥ (M_inv *ᵥ st.2.1)
      set y := if j = 0 then z else z + ((st.2.1 ⬝ᵥ z) / st.2.2.2) • st.2.2.1
      set y_breve := piB *ᵥ (K *ᵥ y); set α := (st.2.1 ⬝ᵥ z) / (y ⬝ᵥ y_breve)
      have hy_pi : piB *ᵥ y = y := by
        dsimp only [y]; split_ifs
        · exact hpi_idem _
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hpi_idem _, hy_prev]
      have hr_eq_next : st.2.1 - α • y_breve = piB *ᵥ (f - K *ᵥ (w₀ + (st.1 + α • y))) := by
        have hstep : f - K *ᵥ (w₀ + (st.1 + α • y)) = (f - K *ᵥ (w₀ + st.1)) - α • (K *ᵥ y) := by
          rw [show w₀ + (st.1 + α • y) = (w₀ + st.1) + α • y by abel, Matrix.mulVec_add,
            Matrix.mulVec_smul, sub_add_eq_sub_sub]
        rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hr_eq]
      dsimp only [eminPcgSeq]
      exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΔw, hy_pi],
        by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr, hpi_idem _], hy_pi, hr_eq_next⟩
  obtain ⟨hΔw_pi, hr_pi, hy_prev_pi, hr_eq⟩ := hcore k
  set st := eminPcgSeq K piB M_inv f w₀ k
  have hy_pi : piB *ᵥ eminPcgSearchDir K piB M_inv f w₀ k =
      eminPcgSearchDir K piB M_inv f w₀ k := by
    rw [eminPcgSearchDir_def]; dsimp only; split_ifs
    · exact hpi_idem _
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hpi_idem _, hy_prev_pi]
  have hΔw_ker : Bᵀ *ᵥ st.1 = 0 := (orthoProjB_mulVec_eq_self_iff B st.1).mp hΔw_pi
  have hr_ker : Bᵀ *ᵥ st.2.1 = 0 := (orthoProjB_mulVec_eq_self_iff B st.2.1).mp hr_pi
  have hy_ker : Bᵀ *ᵥ eminPcgSearchDir K piB M_inv f w₀ k = 0 :=
    (orthoProjB_mulVec_eq_self_iff B _).mp hy_pi
  exact ⟨hΔw_pi, hΔw_ker, (transpose_mulVec_add_eq_iff hw₀ st.1).mpr hΔw_ker,
    hr_pi, hr_ker, hy_pi, hy_ker, hr_eq⟩

/-- **Exact stationarity at the KKT solution**: if `K *ᵥ w₀ + B *ᵥ lam = f`, repaired projected
PCG produces zero residual, search direction, correction, and energy change for all `k`. -/
theorem eminPcg_fixed_point_of_kkt (K M_inv : Matrix m m ℝ) (B : Matrix m n ℝ)
    {w₀ f : m → ℝ} {lam : n → ℝ} (hkkt : K *ᵥ w₀ + B *ᵥ lam = f) :
    let piB := orthoProjB B
    eminPcgResidual K piB M_inv f w₀ 0 = 0 ∧
      piB *ᵥ (M_inv *ᵥ eminPcgResidual K piB M_inv f w₀ 0) = 0 ∧
      ∀ k : ℕ, eminPcgDeltaW K piB M_inv f w₀ k = 0 ∧ eminPcgResidual K piB M_inv f w₀ k = 0 ∧
        eminPcgSearchDir K piB M_inv f w₀ k = 0 ∧ eminPcgEnergyDiff K piB M_inv f w₀ k = 0 := by
  intro piB
  have hr₀ : piB *ᵥ (f - K *ᵥ w₀) = 0 := by
    dsimp only [piB]; rw [show f - K *ᵥ w₀ = B *ᵥ lam by rw [← hkkt]; abel, Matrix.mulVec_mulVec,
      orthoProjB_mul, Matrix.zero_mulVec]
  have hseq : ∀ k : ℕ, eminPcgSeq K piB M_inv f w₀ k = (0, 0, 0, 0) := fun k ↦ by
    induction k with
    | zero => rw [eminPcgSeq_zero, hr₀]
    | succ k ih => simp [eminPcgSeq, ih]
  refine ⟨by rw [eminPcgResidual_zero, hr₀],
    by rw [eminPcgResidual_zero, hr₀, Matrix.mulVec_zero, Matrix.mulVec_zero], fun k ↦ ?_⟩
  have hk := hseq k
  exact ⟨by rw [eminPcgDeltaW_def, hk], by rw [eminPcgResidual_def, hk],
    by rw [eminPcgSearchDir_def, hk]; simp,
    by rw [eminPcgEnergyDiff_def, eminPcgGamma_def, eminPcgResidual_def, hk]; simp⟩

/-! ### 2. All-Step Equivalence with Nullspace Preconditioned CG and Convergence -/

private noncomputable def hsCgStepP {I : Type*} [Fintype I]
    (st : EuclideanSpace ℝ I × EuclideanSpace ℝ I × EuclideanSpace ℝ I × ℝ) (k : ℕ) :
    EuclideanSpace ℝ I :=
  let r := st.2.1
  let γ := ⟪r, r⟫_ℝ
  if k = 0 then r else r + (γ / st.2.2.2) • st.2.2.1

private noncomputable def hsCgSeq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    ℕ → EuclideanSpace ℝ I × EuclideanSpace ℝ I × EuclideanSpace ℝ I × ℝ
  | 0 => (0, b, 0, 0)
  | k + 1 =>
    let st := hsCgSeq A b k
    let γ := ⟪st.2.1, st.2.1⟫_ℝ
    let p := hsCgStepP st k
    let q := A.toEuclideanLin p
    let α := γ / ⟪p, q⟫_ℝ
    (st.1 + α • p, st.2.1 - α • q, p, γ)

private lemma hsCgStepP_zero {I : Type*} [Fintype I]
    (st : EuclideanSpace ℝ I × EuclideanSpace ℝ I × EuclideanSpace ℝ I × ℝ) :
    hsCgStepP st 0 = st.2.1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma hsCgStepP_succ {I : Type*} [Fintype I]
    (st : EuclideanSpace ℝ I × EuclideanSpace ℝ I × EuclideanSpace ℝ I × ℝ) (k : ℕ) (hk : k ≠ 0) :
    hsCgStepP st k = st.2.1 + (⟪st.2.1, st.2.1⟫_ℝ / st.2.2.2) • st.2.2.1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma hsCgSeq_zero_stable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) (hr : (hsCgSeq A b k).2.1 = 0) :
    (hsCgSeq A b (k + 1)).2.1 = 0 ∧ (hsCgSeq A b (k + 1)).1 = (hsCgSeq A b k).1 := by
  dsimp only [hsCgSeq]
  have hγ : ⟪(hsCgSeq A b k).2.1, (hsCgSeq A b k).2.1⟫_ℝ = 0 := by rw [hr, inner_zero_left]
  simp only [hγ, zero_div, zero_smul, sub_zero, add_zero]
  exact ⟨hr, trivial⟩

private lemma krylovSubspace_succ_eq_sup {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) :
    Module.End.krylovSubspace (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) b (j + 1) =
      (ℝ ∙ b) ⊔ (Module.End.krylovSubspace A.toEuclideanLin b j).map A.toEuclideanLin := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def]
  have hmap : (Submodule.span ℝ ((fun t : ℕ ↦ (A.toEuclideanLin ^ t) b) '' Set.Iio j)).map
        A.toEuclideanLin ≤
      Submodule.span ℝ ((fun t : ℕ ↦ (A.toEuclideanLin ^ t) b) '' Set.Iio (j + 1)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
    change (A.toEuclideanLin ^ (t + 1)) b = A.toEuclideanLin ((A.toEuclideanLin ^ t) b)
    rw [pow_succ', mul_apply_eq_comp]
  refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.subset_span ⟨0, Nat.succ_pos j, by simp⟩)) hmap)
  rw [Submodule.span_le]; rintro _ ⟨_ | t, ht, rfl⟩
  · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
  · refine Submodule.mem_sup_right ⟨(A.toEuclideanLin ^ t) b,
      Submodule.subset_span ⟨t, Nat.lt_of_succ_lt_succ ht, rfl⟩, ?_⟩
    change A.toEuclideanLin ((A.toEuclideanLin ^ t) b) = (A.toEuclideanLin ^ (t + 1)) b
    rw [pow_succ', mul_apply_eq_comp]

private lemma hsCgSeq_invariants {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
    let st := hsCgSeq A b k
    st.2.1 = b - A.toEuclideanLin st.1 ∧
    st.1 ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
    (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin b k, ⟪st.2.1, w⟫_ℝ = 0) ∧
    (∀ j, 1 ≤ k → j + 1 = k →
      st.2.2.2 = ⟪(hsCgSeq A b j).2.1, (hsCgSeq A b j).2.1⟫_ℝ ∧
      (hsCgSeq A b j).2.1 ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      st.2.2.1 ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin b j,
        ⟪A.toEuclideanLin st.2.2.1, w⟫_ℝ = 0) ∧
      ((hsCgSeq A b j).2.1 = 0 → st.2.2.1 = 0) ∧
      ⟪(hsCgSeq A b j).2.1, st.2.2.1⟫_ℝ = st.2.2.2 ∧
      ((hsCgSeq A b j).2.1 ≠ 0 →
        Module.End.krylovSubspace A.toEuclideanLin b k =
          Module.End.krylovSubspace A.toEuclideanLin b j ⊔ (ℝ ∙ st.2.2.1))) := by
  have hA_symm : ∀ u v : EuclideanSpace ℝ I,
      ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := fun u v ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq]
  have hA_pos : ∀ p : EuclideanSpace ℝ I, p ≠ 0 → 0 < ⟪p, A.toEuclideanLin p⟫_ℝ := fun p hp ↦ by
    have h := hA.dotProduct_mulVec_pos (fun h0 ↦ hp (WithLp.ofLp_injective 2 h0))
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply] using h
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [hsCgSeq], by simp [hsCgSeq], fun w hw ↦ by
      rw [Module.End.krylovSubspace_zero, Submodule.mem_bot] at hw; subst hw; simp,
      fun j h1 _ ↦ absurd h1 (by omega)⟩
  | succ k ih =>
    rcases ih with ⟨hr_eq, hx_mem, hr_orth, hprev⟩
    set st := hsCgSeq A b k
    set x := st.1; set r := st.2.1; set p_prev := st.2.2.1; set γ_prev := st.2.2.2
    set γ := ⟪r, r⟫_ℝ; set p := hsCgStepP st k; set q := A.toEuclideanLin p
    set α := γ / ⟪p, q⟫_ℝ
    have hr_next : r - α • q = b - A.toEuclideanLin (x + α • p) := by
      rw [map_add, map_smul, hr_eq]; abel
    have hr_in_next : r ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) := by
      rw [hr_eq, krylovSubspace_succ_eq_sup A b k]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self b))
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx_mem))
    have hp_in_next : p ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [show p = r from hsCgStepP_zero st]; exact hr_in_next
      · obtain ⟨_, _, hp_prev_mem, _, _, _, _⟩ := hprev (k - 1) (Nat.pos_of_ne_zero hk0) (by omega)
        rw [show p = r + (γ / γ_prev) • p_prev from hsCgStepP_succ st k hk0]
        exact Submodule.add_mem _ hr_in_next (Submodule.smul_mem _ _
          (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ k) hp_prev_mem))
    have hx_next_mem : x + α • p ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) :=
      Submodule.add_mem _
        (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ k) hx_mem)
        (Submodule.smul_mem _ _ hp_in_next)
    have hrp_inner : ⟪r, p⟫_ℝ = γ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [show p = r from hsCgStepP_zero st]
      · obtain ⟨_, _, hp_prev_mem, _, _, _, _⟩ := hprev (k - 1) (Nat.pos_of_ne_zero hk0) (by omega)
        rw [show p = r + (γ / γ_prev) • p_prev from hsCgStepP_succ st k hk0,
          inner_add_right, inner_smul_right, hr_orth p_prev hp_prev_mem, mul_zero, add_zero]
    have hp_zero_of_r_zero : r = 0 → p = 0 := fun hr0 ↦ by
      have hγ0 : γ = 0 := by simp [γ, hr0]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [show p = r from hsCgStepP_zero st, hr0]
      · rw [show p = r + (γ / γ_prev) • p_prev from hsCgStepP_succ st k hk0,
          hr0, hγ0, zero_div, zero_smul, add_zero]
    have hp_A_orth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin b k, ⟪q, w⟫_ℝ = 0 := by
      intro w hw
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Module.End.krylovSubspace_zero, Submodule.mem_bot] at hw; subst hw; simp
      · obtain ⟨hγ_prev_eq, hr_prev_in, hp_prev_mem, hp_prev_Aorth, _, hrp_prev, hsplit_k⟩ :=
          hprev (k - 1) (Nat.pos_of_ne_zero hk0) (by omega)
        by_cases hr0 : r = 0
        · simp [q, hp_zero_of_r_zero hr0]
        · have hk_eq : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)).symm
          have hr_prev_ne : (hsCgSeq A b (k - 1)).2.1 ≠ 0 := fun hrp0 ↦ hr0 <| by
            change (hsCgSeq A b k).2.1 = 0
            rw [hk_eq]; exact (hsCgSeq_zero_stable A b (k - 1) hrp0).1
          rw [hsplit_k hr_prev_ne] at hw
          rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
          rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
          have hAu_mem : A.toEuclideanLin u ∈ Module.End.krylovSubspace A.toEuclideanLin b k := by
            rw [hk_eq, krylovSubspace_succ_eq_sup A b (k - 1)]
            exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
          have hp_eq : p = r + (γ / γ_prev) • p_prev := hsCgStepP_succ st k hk0
          have hqu : ⟪q, u⟫_ℝ = 0 := by
            rw [show q = A.toEuclideanLin (r + (γ / γ_prev) • p_prev) by rw [← hp_eq],
              map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              hA_symm r u, hr_orth _ hAu_mem, hp_prev_Aorth u hu, mul_zero, add_zero]
          have hγ_prev_pos : 0 < γ_prev := by
            rw [hγ_prev_eq]; exact real_inner_self_pos.mpr hr_prev_ne
          have hp_prev_ne : p_prev ≠ 0 := fun hp0 ↦ by
            rw [hp0, inner_zero_right] at hrp_prev; linarith
          have hden_prev_pos : 0 < ⟪p_prev, A.toEuclideanLin p_prev⟫_ℝ := hA_pos p_prev hp_prev_ne
          let α_prev := γ_prev / ⟪p_prev, A.toEuclideanLin p_prev⟫_ℝ
          have hα_prev_ne : α_prev ≠ 0 := (div_pos hγ_prev_pos hden_prev_pos).ne'
          have hpp_prev : hsCgStepP (hsCgSeq A b (k - 1)) (k - 1) = p_prev := by
            change (hsCgSeq A b ((k - 1) + 1)).2.2.1 = p_prev; rw [← hk_eq]
          have hr_step : r = (hsCgSeq A b (k - 1)).2.1 - α_prev • A.toEuclideanLin p_prev := by
            change (hsCgSeq A b k).2.1 = _
            conv_lhs => rw [hk_eq]; dsimp only [hsCgSeq]
            rw [hpp_prev, ← hγ_prev_eq]
          have hAp_prev_eq :
              A.toEuclideanLin p_prev = α_prev⁻¹ • ((hsCgSeq A b (k - 1)).2.1 - r) := by
            rw [hr_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα_prev_ne, one_smul]
          have hAr_p_prev : ⟪A.toEuclideanLin r, p_prev⟫_ℝ = -(γ / α_prev) := by
            rw [hA_symm r p_prev, hAp_prev_eq, inner_smul_right, inner_sub_right,
              hr_orth _ hr_prev_in, show ⟪r, r⟫_ℝ = γ from rfl, zero_sub, mul_neg,
              inv_mul_eq_div]
          have hApp_prev : ⟪A.toEuclideanLin p_prev, p_prev⟫_ℝ = γ_prev / α_prev := by
            rw [real_inner_comm]; dsimp only [α_prev]; field_simp [hden_prev_pos.ne']
          have hqp_prev : ⟪q, p_prev⟫_ℝ = 0 := by
            rw [show q = A.toEuclideanLin (r + (γ / γ_prev) • p_prev) by rw [← hp_eq],
              map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              hAr_p_prev, hApp_prev]
            field_simp [hγ_prev_pos.ne', hα_prev_ne]; ring
          rw [inner_add_right, inner_smul_right, hqu, hqp_prev, mul_zero, add_zero]
    have hsplit_next : r ≠ 0 →
        Module.End.krylovSubspace A.toEuclideanLin b (k + 1) =
          Module.End.krylovSubspace A.toEuclideanLin b k ⊔ (ℝ ∙ p) := fun hr0 ↦ by
      refine le_antisymm ?_ (sup_le
        (Module.End.krylovSubspace_mono A.toEuclideanLin b (Nat.le_succ k))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hp_in_next))
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Module.End.krylovSubspace_zero, bot_sup_eq, Module.End.krylovSubspace_one,
          show p = r from hsCgStepP_zero st]
        exact le_refl _
      · obtain ⟨hγ_prev_eq, hr_prev_in, hp_prev_mem, _, _, hrp_prev, hsplit_k⟩ :=
          hprev (k - 1) (Nat.pos_of_ne_zero hk0) (by omega)
        have hk_eq : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)).symm
        have hr_prev_ne : (hsCgSeq A b (k - 1)).2.1 ≠ 0 := fun hrp0 ↦ hr0 <| by
          change (hsCgSeq A b k).2.1 = 0
          rw [hk_eq]; exact (hsCgSeq_zero_stable A b (k - 1) hrp0).1
        have hγ_prev_pos : 0 < γ_prev := by
          rw [hγ_prev_eq]; exact real_inner_self_pos.mpr hr_prev_ne
        have hp_prev_ne : p_prev ≠ 0 := fun hp0 ↦ by
          rw [hp0, inner_zero_right] at hrp_prev; linarith
        have hden_prev_pos : 0 < ⟪p_prev, A.toEuclideanLin p_prev⟫_ℝ := hA_pos p_prev hp_prev_ne
        let α_prev := γ_prev / ⟪p_prev, A.toEuclideanLin p_prev⟫_ℝ
        have hα_prev_ne : α_prev ≠ 0 := (div_pos hγ_prev_pos hden_prev_pos).ne'
        have hpp_prev : hsCgStepP (hsCgSeq A b (k - 1)) (k - 1) = p_prev := by
          change (hsCgSeq A b ((k - 1) + 1)).2.2.1 = p_prev; rw [← hk_eq]
        have hr_step : r = (hsCgSeq A b (k - 1)).2.1 - α_prev • A.toEuclideanLin p_prev := by
          change (hsCgSeq A b k).2.1 = _
          conv_lhs => rw [hk_eq]; dsimp only [hsCgSeq]
          rw [hpp_prev, ← hγ_prev_eq]
        have hr_eq_sub : r = p - (γ / γ_prev) • p_prev := by
          rw [show p = r + (γ / γ_prev) • p_prev from hsCgStepP_succ st k hk0, add_sub_cancel_right]
        have hAp_prev_in : A.toEuclideanLin p_prev ∈
            Module.End.krylovSubspace A.toEuclideanLin b k ⊔ (ℝ ∙ p) := by
          have h1 : A.toEuclideanLin p_prev = α_prev⁻¹ • ((hsCgSeq A b (k - 1)).2.1 - r) := by
            rw [hr_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα_prev_ne, one_smul]
          rw [h1]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.mem_sup_left hr_prev_in) ?_)
          rw [hr_eq_sub]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left hp_prev_mem))
        conv_lhs => rw [krylovSubspace_succ_eq_sup A b k]
        refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_left (Module.End.mem_krylovSubspace_self (Nat.pos_of_ne_zero hk0)))) ?_
        have hmap_split : (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin =
            (Module.End.krylovSubspace A.toEuclideanLin b (k - 1) ⊔ (ℝ ∙ p_prev)).map
              A.toEuclideanLin := by rw [← hsplit_k hr_prev_ne]
        rw [hmap_split, Submodule.map_sup, Submodule.map_span]
        refine sup_le ?_ ?_
        · have hK_prev_le :
              (Module.End.krylovSubspace A.toEuclideanLin b (k - 1)).map A.toEuclideanLin ≤
              Module.End.krylovSubspace A.toEuclideanLin b k := by
            conv_rhs => rw [hk_eq, krylovSubspace_succ_eq_sup A b (k - 1)]
            exact le_sup_right
          exact hK_prev_le.trans le_sup_left
        · rw [Set.image_singleton, Submodule.span_singleton_le_iff_mem]
          exact hAp_prev_in
    have hr_next_orth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1),
        ⟪r - α • q, w⟫_ℝ = 0 := fun w hw ↦ by
      by_cases hr0 : r = 0
      · simp [hr0, hp_zero_of_r_zero hr0, q]
      · rw [hsplit_next hr0] at hw
        rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
        rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
        have hp_ne : p ≠ 0 := fun hp0 ↦ by
          rw [hp0, inner_zero_right] at hrp_inner
          exact hr0 (inner_self_eq_zero.mp hrp_inner.symm)
        have hden_pos : 0 < ⟪p, q⟫_ℝ := hA_pos p hp_ne
        have hu_orth : ⟪r - α • q, u⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hr_orth u hu,
            hp_A_orth u hu, mul_zero, sub_zero]
        have hp_orth : ⟪r - α • q, p⟫_ℝ = 0 := by
          have hqp : ⟪q, p⟫_ℝ = ⟪p, q⟫_ℝ := real_inner_comm p q
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hrp_inner, hqp]
          dsimp only [α]; rw [div_mul_cancel₀ γ hden_pos.ne', sub_self]
        rw [inner_add_right, inner_smul_right, hu_orth, hp_orth, mul_zero, add_zero]
    refine ⟨hr_next, hx_next_mem, hr_next_orth, fun j _ hj ↦ ?_⟩
    have hj_eq : j = k := by omega
    subst hj_eq
    exact ⟨rfl, hr_in_next, hp_in_next, hp_A_orth, hp_zero_of_r_zero, hrp_inner, hsplit_next⟩

private lemma hsCgSeq_eq_cgIterate {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (hsCgSeq A b k).1 = A.cgIterate b 0 k := by
  obtain ⟨hr_eq, hx_mem, hr_orth, _⟩ := hsCgSeq_invariants hA b k
  have hx_sub : (hsCgSeq A b k).1 - 0 ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) k := by
    simpa only [sub_zero, map_zero] using hx_mem
  have horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) k,
      ⟪b - A.toEuclideanLin (hsCgSeq A b k).1, w⟫_ℝ = 0 := by
    intro w hw; rw [← hr_eq]; exact hr_orth w (by simpa only [map_zero, sub_zero] using hw)
  exact ((Matrix.existsUnique_cgIterate_orthog hA b 0 k).2 _ hx_sub).2.mp horth

private lemma isUnit_sqrt_of_posDef_real {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    rw [hM.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hM.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hM.det_pos).ne'
  exact (CFC.sqrt M).isUnit_iff_isUnit_det.mpr hdet.isUnit

omit [DecidableEq m] in
private lemma dotProduct_Z_mulVec {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (u v : k₁ → ℝ) :
    (Z *ᵥ u) ⬝ᵥ (Z *ᵥ v) = u ⬝ᵥ v := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hZ,
    Matrix.vecMul_one]

private lemma eminPcgSeq_eq_hsCgSeq {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {K M_inv : Matrix m m ℝ} (hK : K.PosDef) (hM : M_inv.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (hZZ : Z * Zᵀ = orthoProjB B)
    (f w₀ : m → ℝ) (k : ℕ) :
    let K_Z := Zᵀ * K * Z
    let M_Z := Zᵀ * M_inv * Z
    let S := CFC.sqrt M_Z
    let b_Z : EuclideanSpace ℝ k₁ := WithLp.toLp 2 (Zᵀ *ᵥ (f - K *ᵥ w₀))
    let st := hsCgSeq (K_Z.pcgPrecondMatrix M_Z) (S.toEuclideanLin b_Z) k
    eminPcgSeq K (orthoProjB B) M_inv f w₀ k =
      (Z *ᵥ (S.toEuclideanLin st.1).ofLp,
       Z *ᵥ (S⁻¹.toEuclideanLin st.2.1).ofLp,
       Z *ᵥ (S.toEuclideanLin st.2.2.1).ofLp,
       st.2.2.2) := by
  intro K_Z M_Z S b_Z
  have hKZ : K_Z.PosDef := (reducedEnergyOp_quad_and_posDef hK hZ).2
  have hMZ : M_Z.PosDef := (reducedEnergyOp_quad_and_posDef hM hZ).2
  have hMZ_nn : 0 ≤ M_Z := hMZ.posSemidef.nonneg
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_Z)).isHermitian
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hSinv_t : S⁻¹ᵀ = S⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.inv.eq
  have hS_sq : S * S = M_Z := CFC.sqrt_mul_sqrt_self M_Z
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef_real hMZ
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  let piB := orthoProjB B
  induction k with
  | zero =>
    dsimp only [eminPcgSeq, hsCgSeq]
    simp only [map_zero, WithLp.ofLp_zero, Matrix.mulVec_zero]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
    have h1 : (S⁻¹.toEuclideanLin (S.toEuclideanLin b_Z)).ofLp = b_Z.ofLp := by
      change S⁻¹ *ᵥ (S *ᵥ b_Z.ofLp) = b_Z.ofLp
      rw [Matrix.mulVec_mulVec, hS_inv_mul, Matrix.one_mulVec]
    rw [h1]
    change orthoProjB B *ᵥ (f - K *ᵥ w₀) = Z *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀))
    rw [Matrix.mulVec_mulVec, hZZ]
  | succ k ih =>
    set st := hsCgSeq (K_Z.pcgPrecondMatrix M_Z) (S.toEuclideanLin b_Z) k
    have hst : eminPcgSeq K (orthoProjB B) M_inv f w₀ k =
        (Z *ᵥ (S.toEuclideanLin st.1).ofLp,
         Z *ᵥ (S⁻¹.toEuclideanLin st.2.1).ofLp,
         Z *ᵥ (S.toEuclideanLin st.2.2.1).ofLp,
         st.2.2.2) := ih
    dsimp only [eminPcgSeq, hsCgSeq]
    rw [hst]
    change (let z := piB *ᵥ (M_inv *ᵥ (Z *ᵥ (S⁻¹.toEuclideanLin st.2.1).ofLp))
      let γ := (Z *ᵥ (S⁻¹.toEuclideanLin st.2.1).ofLp) ⬝ᵥ z
      let y := if k = 0 then z else z + (γ / st.2.2.2) • (Z *ᵥ (S.toEuclideanLin st.2.2.1).ofLp)
      let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
      (Z *ᵥ (S.toEuclideanLin st.1).ofLp + α • y,
       Z *ᵥ (S⁻¹.toEuclideanLin st.2.1).ofLp - α • y_breve, y, γ)) = _
    dsimp only
    let r_hat := st.2.1; let p_hat := hsCgStepP st k
    let q_hat := (K_Z.pcgPrecondMatrix M_Z).toEuclideanLin p_hat
    have hz_eq : piB *ᵥ (M_inv *ᵥ (Z *ᵥ (S⁻¹.toEuclideanLin r_hat).ofLp)) =
        Z *ᵥ (S.toEuclideanLin r_hat).ofLp := by
      change piB *ᵥ (M_inv *ᵥ (Z *ᵥ (S⁻¹ *ᵥ r_hat.ofLp))) = Z *ᵥ (S *ᵥ r_hat.ofLp)
      rw [show piB = Z * Zᵀ from hZZ.symm]
      simp only [Matrix.mulVec_mulVec]; congr 1
      calc (Z * Zᵀ) * (M_inv * (Z * S⁻¹))
          = Z * ((Zᵀ * M_inv * Z) * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Z * ((S * S) * S⁻¹) := by change Z * (M_Z * S⁻¹) = _; rw [← hS_sq]
        _ = Z * (S * (S * S⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = Z * S := by rw [hS_mul_inv, Matrix.mul_one]
    have hγ_eq : (Z *ᵥ (S⁻¹.toEuclideanLin r_hat).ofLp) ⬝ᵥ
        (Z *ᵥ (S.toEuclideanLin r_hat).ofLp) = ⟪r_hat, r_hat⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_Z_mulVec hZ]
      change (S⁻¹ *ᵥ r_hat.ofLp) ⬝ᵥ (S *ᵥ r_hat.ofLp) = r_hat.ofLp ⬝ᵥ r_hat.ofLp
      rw [← Matrix.vecMul_transpose, hSinv_t, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hS_inv_mul, Matrix.vecMul_one]
    have hy_eq : (if k = 0 then Z *ᵥ (S.toEuclideanLin r_hat).ofLp
        else Z *ᵥ (S.toEuclideanLin r_hat).ofLp +
          (⟪r_hat, r_hat⟫_ℝ / st.2.2.2) • (Z *ᵥ (S.toEuclideanLin st.2.2.1).ofLp)) =
        Z *ᵥ (S.toEuclideanLin p_hat).ofLp := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [↓reduceIte]; dsimp only [p_hat]; rw [hsCgStepP_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        dsimp only [p_hat]; rw [hsCgStepP_succ st k hk0, map_add, map_smul,
          WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hy_breve_eq : piB *ᵥ (K *ᵥ (Z *ᵥ (S.toEuclideanLin p_hat).ofLp)) =
        Z *ᵥ (S⁻¹.toEuclideanLin q_hat).ofLp := by
      dsimp only [q_hat]; rw [Matrix.pcgPrecondMatrix_def]
      change piB *ᵥ (K *ᵥ (Z *ᵥ (S *ᵥ p_hat.ofLp))) =
        Z *ᵥ (S⁻¹ *ᵥ ((S * K_Z * S) *ᵥ p_hat.ofLp))
      rw [show piB = Z * Zᵀ from hZZ.symm]
      simp only [Matrix.mulVec_mulVec]; congr 1
      calc (Z * Zᵀ) * (K * (Z * S))
          = Z * (K_Z * S) := by dsimp only [K_Z]; simp only [Matrix.mul_assoc]
        _ = Z * (1 * (K_Z * S)) := by rw [Matrix.one_mul]
        _ = Z * ((S⁻¹ * S) * (K_Z * S)) := by rw [hS_inv_mul]
        _ = Z * (S⁻¹ * (S * K_Z * S)) := by simp only [Matrix.mul_assoc]
    have hden_eq : (Z *ᵥ (S.toEuclideanLin p_hat).ofLp) ⬝ᵥ
        (Z *ᵥ (S⁻¹.toEuclideanLin q_hat).ofLp) = ⟪p_hat, q_hat⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_Z_mulVec hZ]
      change (S *ᵥ p_hat.ofLp) ⬝ᵥ (S⁻¹ *ᵥ q_hat.ofLp) = q_hat.ofLp ⬝ᵥ p_hat.ofLp
      rw [← Matrix.vecMul_transpose, hSt, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hS_mul_inv, Matrix.vecMul_one, dotProduct_comm]
    rw [hz_eq, hγ_eq, hy_eq, hy_breve_eq, hden_eq]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
    · rw [map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul]
    · rw [map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- **All-step equivalence between repaired projected PCG and reduced nullspace PCG**:
for SPD `K` and `M_inv` and any orthonormal basis `Z` of `ker Bᵀ` (`Zᵀ * Z = 1`,
`Z * Zᵀ = orthoProjB B`), `eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k` equals
`nullspacePcgDeltaW K M_inv Z f w₀ k` at every iteration `k : ℕ`. -/
theorem eminPcgDeltaW_eq_nullspacePcgDeltaW {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {K M_inv : Matrix m m ℝ} (hK : K.PosDef) (hM : M_inv.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (hZZ : Z * Zᵀ = orthoProjB B)
    (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k = nullspacePcgDeltaW K M_inv Z f w₀ k := by
  have hKZ : (Zᵀ * K * Z).PosDef := (reducedEnergyOp_quad_and_posDef hK hZ).2
  have hMZ : (Zᵀ * M_inv * Z).PosDef := (reducedEnergyOp_quad_and_posDef hM hZ).2
  have hAhat : ((Zᵀ * K * Z).pcgPrecondMatrix (Zᵀ * M_inv * Z)).PosDef :=
    Matrix.posDef_pcgPrecondMatrix hKZ hMZ
  rw [eminPcgDeltaW_def, eminPcgSeq_eq_hsCgSeq hK hM B hZ hZZ f w₀ k, nullspacePcgDeltaW_def,
    Matrix.pcgIterate_def, map_zero]
  dsimp only
  rw [hsCgSeq_eq_cgIterate hAhat]

private lemma energyNorm_Z_mulVec_eq {k : Type*} [Fintype k] [DecidableEq k]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) (Z : Matrix m k ℝ) (v : k → ℝ) :
    K.energyNorm (WithLp.toLp 2 (Z *ᵥ v)) = (Zᵀ * K * Z).energyNorm (WithLp.toLp 2 v) := by
  have hKZ : (Zᵀ * K * Z).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Z
  have hsq1 : K.energyNorm (WithLp.toLp 2 (Z *ᵥ v)) ^ 2 = (Z *ᵥ v) ⬝ᵥ (K *ᵥ (Z *ᵥ v)) := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]; simp only [Matrix.toLpLin_apply, star_trivial]
    exact Real.sq_sqrt (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (Z *ᵥ v))
  have hsq2 : (Zᵀ * K * Z).energyNorm (WithLp.toLp 2 v) ^ 2 = v ⬝ᵥ ((Zᵀ * K * Z) *ᵥ v) := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]; simp only [Matrix.toLpLin_apply, star_trivial]
    exact Real.sq_sqrt (by simpa only [star_trivial] using hKZ.dotProduct_mulVec_nonneg v)
  refine (sq_eq_sq₀ (Matrix.energyNorm_nonneg _ _) (Matrix.energyNorm_nonneg _ _)).mp ?_
  rw [hsq1, hsq2, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- **Sharp Chebyshev energy-contraction bound for reduced nullspace PCG** via
`Matrix.energyNorm_pcgIterate_sub_le_chebyshev_sharp`. -/
theorem nullspacePcg_chebyshev_sharp_le {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {K M_inv : Matrix m m ℝ} (hK : K.PosDef) (hM : M_inv.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (hZZ : Z * Zᵀ = orthoProjB B)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (h_rayleigh : ∀ u : EuclideanSpace ℝ k₁,
      μ * RCLike.re ⟪u, (Zᵀ * M_inv * Z)⁻¹.toEuclideanLin u⟫_ℝ ≤
        RCLike.re ⟪u, (Zᵀ * K * Z).toEuclideanLin u⟫_ℝ ∧
      RCLike.re ⟪u, (Zᵀ * K * Z).toEuclideanLin u⟫_ℝ ≤
        L * RCLike.re ⟪u, (Zᵀ * M_inv * Z)⁻¹.toEuclideanLin u⟫_ℝ)
    (k : ℕ) :
    let K_Z := Zᵀ * K * Z; let w_k := w₀ + nullspacePcgDeltaW K M_inv Z f w₀ k
    let w_star := w₀ + Z *ᵥ (K_Z⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
    let κ := L / μ; let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    Bᵀ *ᵥ w_k = g ∧
      K.energyNorm (WithLp.toLp 2 (w_k - w_star)) ≤
        (2 * q ^ k / (1 + q ^ (2 * k))) * K.energyNorm (WithLp.toLp 2 (w₀ - w_star)) := by
  intro K_Z w_k w_star κ q
  have hKZ : K_Z.PosDef := (reducedEnergyOp_quad_and_posDef hK hZ).2
  have hMZ : (Zᵀ * M_inv * Z).PosDef := (reducedEnergyOp_quad_and_posDef hM hZ).2
  have hBtZ : Bᵀ * Z = 0 := calc
    Bᵀ * Z = Bᵀ * (Z * (1 : Matrix k₁ k₁ ℝ)) := by rw [Matrix.mul_one]
    _ = Bᵀ * (Z * (Zᵀ * Z)) := by rw [hZ]
    _ = (Bᵀ * orthoProjB B) * Z := by rw [← Matrix.mul_assoc Z Zᵀ Z, hZZ, Matrix.mul_assoc]
    _ = 0 := by rw [transpose_mul_orthoProjB, Matrix.zero_mul]
  have hfeas : Bᵀ *ᵥ w_k = g := by
    dsimp only [w_k]; rw [nullspacePcgDeltaW_def, Matrix.mulVec_add, hw₀, Matrix.mulVec_mulVec,
      hBtZ, Matrix.zero_mulVec, add_zero]
  let b_Z : EuclideanSpace ℝ k₁ := WithLp.toLp 2 (Zᵀ *ᵥ (f - K *ᵥ w₀))
  let u_star : EuclideanSpace ℝ k₁ := K_Z⁻¹.toEuclideanLin b_Z
  have hu_star_ofLp : u_star.ofLp = K_Z⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)) := by rfl
  have hlhs : K.energyNorm (WithLp.toLp 2 (w_k - w_star)) =
      K_Z.energyNorm (K_Z.pcgIterate (Zᵀ * M_inv * Z) b_Z 0 k - u_star) := by
    have hdiff : w_k - w_star =
        Z *ᵥ (K_Z.pcgIterate (Zᵀ * M_inv * Z) b_Z 0 k - u_star).ofLp := by
      dsimp only [w_k, w_star]; rw [nullspacePcgDeltaW_def, add_sub_add_left_eq_sub,
        WithLp.ofLp_sub, hu_star_ofLp, ← Matrix.mulVec_sub]
    rw [hdiff, energyNorm_Z_mulVec_eq hK.posSemidef Z]
  have hrhs : K.energyNorm (WithLp.toLp 2 (w₀ - w_star)) = K_Z.energyNorm (0 - u_star) := by
    have hdiff : w₀ - w_star = Z *ᵥ (0 - u_star).ofLp := by
      dsimp only [w_star]; rw [sub_add_cancel_left, WithLp.ofLp_sub, WithLp.ofLp_zero, zero_sub,
        hu_star_ofLp, Matrix.mulVec_neg]
    rw [hdiff, energyNorm_Z_mulVec_eq hK.posSemidef Z]
  rw [hlhs, hrhs]
  exact ⟨hfeas,
    Matrix.energyNorm_pcgIterate_sub_le_chebyshev_sharp hKZ hMZ hμ hμL h_rayleigh b_Z 0 k⟩

/-- **Sharp all-step Chebyshev energy-contraction bound for repaired projected PCG**:
under Rayleigh spectral bounds `[μ, L]` between `Zᵀ * K * Z` and `(Zᵀ * M_inv * Z)⁻¹`, every
iterate `w_k = w₀ + eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k` preserves the constraint
`Bᵀ *ᵥ w_k = g` and contracts the `K`-energy error to the unique constrained KKT minimizer `w_star`
by at most `(2 * q ^ k) / (1 + q ^ (2 * k))` with `q = (√(L / μ) - 1) / (√(L / μ) + 1)`. -/
theorem eminPcg_chebyshev_sharp_le {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {K M_inv : Matrix m m ℝ} (hK : K.PosDef) (hM : M_inv.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (hZZ : Z * Zᵀ = orthoProjB B)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (h_rayleigh : ∀ u : EuclideanSpace ℝ k₁,
      μ * RCLike.re ⟪u, (Zᵀ * M_inv * Z)⁻¹.toEuclideanLin u⟫_ℝ ≤
        RCLike.re ⟪u, (Zᵀ * K * Z).toEuclideanLin u⟫_ℝ ∧
      RCLike.re ⟪u, (Zᵀ * K * Z).toEuclideanLin u⟫_ℝ ≤
        L * RCLike.re ⟪u, (Zᵀ * M_inv * Z)⁻¹.toEuclideanLin u⟫_ℝ)
    (k : ℕ) :
    let K_Z := Zᵀ * K * Z; let w_k := w₀ + eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k
    let w_star := w₀ + Z *ᵥ (K_Z⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
    let κ := L / μ; let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    Bᵀ *ᵥ w_k = g ∧
      K.energyNorm (WithLp.toLp 2 (w_k - w_star)) ≤
        (2 * q ^ k / (1 + q ^ (2 * k))) * K.energyNorm (WithLp.toLp 2 (w₀ - w_star)) := by
  intro K_Z w_k w_star κ q
  dsimp only [w_k]
  rw [eminPcgDeltaW_eq_nullspacePcgDeltaW hK hM B hZ hZZ f w₀ k]
  exact nullspacePcg_chebyshev_sharp_le hK hM B hZ hZZ hw₀ f hμ hμL h_rayleigh k

/-- **Preconditioned Krylov energy optimality and finite termination for repaired projected PCG**:
at every step `k`, `eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k` minimizes the `K`-energy distance
to `w_star` over the lifted preconditioned Krylov subspace
`(Z * S) (𝒦_k(S K_Z S, S Zᵀ (f - K w₀)))`, and for `Fintype.card k₁ ≤ k` it terminates at the
exact constrained KKT solution `w_star` with zero projected residual. -/
theorem eminPcg_krylov_optimality_and_termination {k₁ : Type*} [Fintype k₁] [DecidableEq k₁]
    {K M_inv : Matrix m m ℝ} (hK : K.PosDef) (hM : M_inv.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) (hZZ : Z * Zᵀ = orthoProjB B)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ) (k : ℕ) :
    let K_Z := Zᵀ * K * Z; let M_Z := Zᵀ * M_inv * Z; let S := CFC.sqrt M_Z
    let Ahat := K_Z.pcgPrecondMatrix M_Z
    let b_Z : EuclideanSpace ℝ k₁ := WithLp.toLp 2 (Zᵀ *ᵥ (f - K *ᵥ w₀))
    let b_hat := S.toEuclideanLin b_Z
    let Δw_k := eminPcgDeltaW K (orthoProjB B) M_inv f w₀ k
    let w_star := w₀ + Z *ᵥ (K_Z⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
    (∃ y ∈ Module.End.krylovSubspace Ahat.toEuclideanLin b_hat k,
      Δw_k = Z *ᵥ (S.toEuclideanLin y).ofLp) ∧
    (∀ y ∈ Module.End.krylovSubspace Ahat.toEuclideanLin b_hat k,
      K.energyNorm (WithLp.toLp 2 (w₀ + Δw_k - w_star)) ≤
        K.energyNorm (WithLp.toLp 2 (w₀ + Z *ᵥ (S.toEuclideanLin y).ofLp - w_star))) ∧
    (Fintype.card k₁ ≤ k →
      w₀ + Δw_k = w_star ∧ eminPcgResidual K (orthoProjB B) M_inv f w₀ k = 0 ∧
        ∃ lam : n → ℝ,
          Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ Sum.elim (w₀ + Δw_k) lam =
            Sum.elim f g) := by
  intro K_Z M_Z S Ahat b_Z b_hat Δw_k w_star
  have hKZ : K_Z.PosDef := (reducedEnergyOp_quad_and_posDef hK hZ).2
  have hMZ : M_Z.PosDef := (reducedEnergyOp_quad_and_posDef hM hZ).2
  have hAhat : Ahat.PosDef := Matrix.posDef_pcgPrecondMatrix hKZ hMZ
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef_real hMZ
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hKZ_det : IsUnit K_Z.det := K_Z.isUnit_iff_isUnit_det.mp hKZ.isUnit
  have hAhat_inv : Ahat⁻¹ = S⁻¹ * K_Z⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    dsimp only [Ahat]; rw [Matrix.pcgPrecondMatrix_def]; dsimp only [S]
    calc (CFC.sqrt M_Z * K_Z * CFC.sqrt M_Z) * (S⁻¹ * K_Z⁻¹ * S⁻¹)
        = S * (K_Z * ((S * S⁻¹) * K_Z⁻¹)) * S⁻¹ := by dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hS_mul_inv, Matrix.one_mul, Matrix.mul_nonsing_inv K_Z hKZ_det, Matrix.mul_one,
          hS_mul_inv]
  let y_k := Ahat.cgIterate b_hat 0 k
  let y_star := Ahat⁻¹.toEuclideanLin b_hat
  have hSy_star : (S.toEuclideanLin y_star).ofLp = K_Z⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)) := by
    change S *ᵥ (Ahat⁻¹ *ᵥ (S *ᵥ b_Z.ofLp)) = K_Z⁻¹ *ᵥ b_Z.ofLp
    rw [hAhat_inv]; simp only [Matrix.mulVec_mulVec]
    have hmat : S * (S⁻¹ * K_Z⁻¹ * S⁻¹ * S) = K_Z⁻¹ := by
      calc S * (S⁻¹ * K_Z⁻¹ * S⁻¹ * S)
          = (S * S⁻¹) * K_Z⁻¹ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = K_Z⁻¹ := by rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hmat]
  have hΔw_eq : Δw_k = Z *ᵥ (S.toEuclideanLin y_k).ofLp := by
    dsimp only [Δw_k]
    rw [eminPcgDeltaW_eq_nullspacePcgDeltaW hK hM B hZ hZZ f w₀ k, nullspacePcgDeltaW_def,
      Matrix.pcgIterate_def, map_zero]
  have hy_k_mem : y_k ∈ Module.End.krylovSubspace Ahat.toEuclideanLin b_hat k := by
    simpa only [sub_zero, map_zero] using Matrix.cgIterate_sub_mem_krylovSubspace hAhat b_hat 0 k
  have hnorm_eq : ∀ y : EuclideanSpace ℝ k₁,
      K.energyNorm (WithLp.toLp 2 (w₀ + Z *ᵥ (S.toEuclideanLin y).ofLp - w_star)) =
        Ahat.energyNorm (y - y_star) := fun y ↦ by
    have hdiff : w₀ + Z *ᵥ (S.toEuclideanLin y).ofLp - w_star =
        Z *ᵥ (S.toEuclideanLin (y - y_star)).ofLp := by
      dsimp only [w_star]
      rw [add_sub_add_left_eq_sub, map_sub, WithLp.ofLp_sub, hSy_star, ← Matrix.mulVec_sub]
    rw [hdiff, energyNorm_Z_mulVec_eq hK.posSemidef Z, ← Matrix.energyNorm_pcgPrecondMatrix_eq]
  refine ⟨⟨y_k, hy_k_mem, hΔw_eq⟩, fun y hy ↦ ?_, fun hcard ↦ ?_⟩
  · rw [hΔw_eq, hnorm_eq y_k, hnorm_eq y]
    have hy_sub : y_k - 0 ∈ Module.End.krylovSubspace Ahat.toEuclideanLin
        (b_hat - Ahat.toEuclideanLin 0) k :=
      Matrix.cgIterate_sub_mem_krylovSubspace hAhat b_hat 0 k
    exact (((Matrix.existsUnique_cgIterate_orthog hAhat b_hat 0 k).2 y_k hy_sub).1.mpr
      ((((Matrix.existsUnique_cgIterate_orthog hAhat b_hat 0 k).2 y_k hy_sub).2).mpr rfl))
        y (by simpa only [sub_zero, map_zero] using hy)
  · have hy_eq : y_k = y_star := Matrix.cgIterate_eq_of_card_le hAhat b_hat 0 hcard
    have hw_eq : w₀ + Δw_k = w_star := by
      dsimp only [w_star]; rw [hΔw_eq, hy_eq, hSy_star]
    have hZ_unit : Z.IsUnitaryCols := (isUnitaryCols_iff_transpose_mul_self Z).mpr hZ
    obtain ⟨_, hforZ⟩ := existsUnique_nullspace_of_kkt hK B hw₀ f
    obtain ⟨_, _, hproj_star, hkkt_star, _⟩ := hforZ hZ_unit hZZ
    have hr_eq := (eminPcg_invariants K M_inv B hw₀ f k).2.2.2.2.2.2.2
    have hr_zero : eminPcgResidual K (orthoProjB B) M_inv f w₀ k = 0 := by
      rw [hr_eq, hw_eq]
      dsimp only [w_star, K_Z]
      set δw_star := Z *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
      rw [show f - K *ᵥ (w₀ + δw_star) = (f - K *ᵥ w₀) - K *ᵥ δw_star by
        rw [Matrix.mulVec_add]; abel, Matrix.mulVec_sub]
      have hZ_pi : orthoProjB B *ᵥ δw_star = δw_star := by
        dsimp only [δw_star]; rw [← hZZ]; simp only [Matrix.mulVec_mulVec]
        rw [show (Z * Zᵀ) * (Z * ((Zᵀ * K * Z)⁻¹ * Zᵀ)) =
            Z * ((Zᵀ * Z) * ((Zᵀ * K * Z)⁻¹ * Zᵀ)) by simp only [Matrix.mul_assoc],
          hZ, Matrix.one_mul]
      have hproj_apply : orthoProjB B *ᵥ (K *ᵥ δw_star) = orthoProjB B *ᵥ (f - K *ᵥ w₀) := by
        have hp := hproj_star
        rw [projEnergyOp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZ_pi] at hp
        exact hp
      rw [hproj_apply, sub_self]
    rw [hw_eq]
    exact ⟨rfl, hr_zero, hkkt_star⟩
end InvariantsAndEquivalence
end EminPCG

/-! ### 3. Erratum 5 Counterexample and Joint Intended-Domain Witness -/

section ErrataAndWitness

private lemma posDef_two_sub_one : (Matrix.of ![![2, -1], ![-1, (2 : ℝ)]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  have hSymm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hx (funext fun i ↦ by fin_cases i <;> simp [hc])
  have hq : star x ⬝ᵥ (M *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hq]; rcases hne with h0 | h1
  · nlinarith [sq_nonneg (x 0 - x 1), mul_self_pos.mpr h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), mul_self_pos.mpr h1, sq_nonneg (x 0)]

/-- **Counterexample to unprojected initial residual `r_raw = f - Π_B K w₀`**: exhibits a `2 × 2`
SPD system (`K = 1`, non-diagonal SPD `M_inv`) where `r_raw` violates `Bᵀ r = 0`, fails KKT
fixed-point stationarity at `w_star`, and produces `r_raw ⬝ᵥ (Π_B M_inv r_raw) < 0` at a feasible
starting iterate `w₀`, whereas repaired `r₀ = Π_B (f - K w₀)` satisfies `Bᵀ r₀ = 0`, `0 < γ₀`,
1-step convergence to `w_star`, and stationarity at `w_star`. -/
theorem erratum_pcg_unprojected_rhs :
    ∃ (K M_inv : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f w₀ w_star : Fin 2 → ℝ) (lam : Fin 1 → ℝ),
      K.PosDef ∧ M_inv.PosDef ∧ Bᵀ *ᵥ w₀ = Bᵀ *ᵥ w_star ∧
      K *ᵥ w_star + B *ᵥ lam = f ∧ w₀ ≠ w_star ∧
      let piB := orthoProjB B
      let r_raw := f - piB *ᵥ (K *ᵥ w₀); let r_raw_star := f - piB *ᵥ (K *ᵥ w_star)
      Bᵀ *ᵥ r_raw ≠ 0 ∧ piB *ᵥ (M_inv *ᵥ r_raw_star) ≠ 0 ∧
      r_raw ⬝ᵥ (piB *ᵥ (M_inv *ᵥ r_raw)) < 0 ∧
      Bᵀ *ᵥ eminPcgResidual K piB M_inv f w₀ 0 = 0 ∧ 0 < eminPcgGamma K piB M_inv f w₀ 0 ∧
      w₀ + eminPcgDeltaW K piB M_inv f w₀ 1 = w_star ∧
      eminPcgResidual K piB M_inv f w_star 0 = 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let f : Fin 2 → ℝ := ![3, 1]; let w₀ : Fin 2 → ℝ := ![1, 0]
  let w_star : Fin 2 → ℝ := ![1, 1]; let lam : Fin 1 → ℝ := ![2]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := B; let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hQ_unit : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff_transpose_mul_self]; ext i j; fin_cases i; fin_cases j
    simp [Q, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hQZ_sum : Q * Qᵀ + Z * Zᵀ = 1 := by
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [Q, B, Z]
  have hpiB : orthoProjB B = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [orthoProjB_eq_Z_mul_transpose_of_add hQ_unit rfl hQZ_sum]
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Z]
  have hkkt : K *ᵥ w_star + B *ᵥ lam = f := by
    ext i; fin_cases i
    · simp [K, B, w_star, lam, f]; norm_num
    · simp [K, B, w_star, lam, f]
  refine ⟨K, M_inv, B, f, w₀, w_star, lam, Matrix.PosDef.one, posDef_two_sub_one,
    ?_, hkkt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j; simp [B, w₀, w_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h; have h1 := congrFun h 1; norm_num [w₀, w_star] at h1
  · intro h; have h0 := congrFun h 0
    simp [hpiB, K, B, f, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · intro h; have h1 := congrFun h 1
    simp [hpiB, K, M_inv, f, w_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  · simp [hpiB, K, M_inv, f, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · exact (eminPcg_invariants K M_inv B rfl f 0).2.2.2.2.1
  · simp [eminPcgGamma_def, eminPcgResidual_zero, hpiB, K, M_inv, f, w₀, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [eminPcgDeltaW_def, eminPcgSeq, hpiB, K, M_inv, f, w₀, w_star,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact (eminPcg_fixed_point_of_kkt K M_inv B hkkt).1

/-- **Joint intended-domain witness on `F = Fin 2`, `C = Fin 2`, `K = Fin 1`** verifying rowwise
orthogonal bases `(Q, Z)`, diagonal projection identities, Schur complement inverse formula, Jacobi
`M₁⁻¹`, SPD `colSGSPrecond` and `rowSGSPrecond`, all-step `eminPcgDeltaW_eq_nullspacePcgDeltaW`
equivalence, strict initial energy decrease, and exact 2-step finite termination at the KKT
solution on the 2-dimensional reduced nullspace. -/
theorem full_paper_emin_pcg_witness :
    let A_ff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let A_fc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 0], ![0, -2]]
    let V_c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let pat : Finset (Fin 2 × Fin 2) := Finset.univ
    A_ff.PosDef ∧ A_ff 0 1 ≠ 0 ∧ (rowEnergyMatrix A_ff pat).PosDef ∧
      (colSGSPrecond A_ff pat).PosDef ∧ (rowSGSPrecond A_ff pat).PosDef ∧
      ∃ (Q_i Z_i : ∀ i : Fin 2, Matrix {c : Fin 2 // (i, c) ∈ pat} (Fin 1) ℝ)
        (w₀ : (Σ i : Fin 2, {c : Fin 2 // (i, c) ∈ pat}) → ℝ),
        let K_row := rowEnergyMatrix A_ff pat; let D_K := diagEnergyMatrixRow A_ff pat
        let B_row := rowConstraintMatrix V_c pat; let Q := blockQ Q_i; let Z := blockZ Z_i
        let piB := orthoProjB B_row
        let f_row : (Σ i : Fin 2, {c : Fin 2 // (i, c) ∈ pat}) → ℝ := fun x ↦ -(A_fc x.1 x.2.1)
        (Matrix.fromCols Q Z)ᵀ * Matrix.fromCols Q Z = 1 ∧
        Matrix.fromCols Q Z * (Matrix.fromCols Q Z)ᵀ = 1 ∧
        Matrix.diag (Zᵀ * K_row * Z) = Matrix.diag (Zᵀ * D_K * Z) ∧ Zᵀ * D_K * Q = 0 ∧
        (Zᵀ * K_row * Z)⁻¹ =
          Zᵀ * K_row⁻¹ * Z - (Zᵀ * K_row⁻¹ * Q) * (Qᵀ * K_row⁻¹ * Q)⁻¹ * (Qᵀ * K_row⁻¹ * Z) ∧
        (Zᵀ * rowSGSPrecond A_ff pat * Z).PosDef ∧
        (∀ k : ℕ,
          eminPcgDeltaW K_row piB (rowSGSPrecond A_ff pat) f_row w₀ k =
            nullspacePcgDeltaW K_row (rowSGSPrecond A_ff pat) Z f_row w₀ k) ∧
        0 < eminPcgGamma K_row piB D_K⁻¹ f_row w₀ 0 ∧
        eminPcgEnergyDiff K_row piB D_K⁻¹ f_row w₀ 0 < 0 ∧
        eminPcgResidual K_row piB (rowSGSPrecond A_ff pat) f_row w₀ 2 = 0 ∧
        (∃ lam,
          Matrix.fromBlocks K_row B_row B_rowᵀ 0 *ᵥ
            Sum.elim (w₀ + eminPcgDeltaW K_row piB (rowSGSPrecond A_ff pat) f_row w₀ 2) lam =
              Sum.elim f_row (B_rowᵀ *ᵥ w₀)) := by
  intro A_ff A_fc V_c pat
  have hff : A_ff.PosDef := posDef_two_sub_one
  have hK_pd : (rowEnergyMatrix A_ff pat).PosDef := posDef_rowEnergyMatrix hff pat
  have hSGS_row : (rowSGSPrecond A_ff pat).PosDef := posDef_rowSGSPrecond hff pat
  refine ⟨hff, by simp [A_ff], hK_pd, posDef_colSGSPrecond hff pat, hSGS_row, ?_⟩
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = 2⁻¹ := by dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  let Q_i : ∀ i : Fin 2, Matrix {c : Fin 2 // (i, c) ∈ pat} (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ s
  let Z_i : ∀ i : Fin 2, Matrix {c : Fin 2 // (i, c) ∈ pat} (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun c _ ↦ if c.1 = 0 then s else -s
  have hsub_sum : ∀ (i : Fin 2) (g : {c : Fin 2 // (i, c) ∈ pat} → ℝ),
      (∑ c : {c : Fin 2 // (i, c) ∈ pat}, g c) =
        g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ := fun i g ↦ by
    have heq : (Finset.univ : Finset {c : Fin 2 // (i, c) ∈ pat}) =
        {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩} := by ext ⟨c, _⟩; fin_cases c <;> simp
    rw [heq, Finset.sum_pair fun h ↦ by cases h]
  have hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1 := fun i ↦ by
    ext j₁ j₂; fin_cases j₁; fin_cases j₂; rw [Matrix.mul_apply, hsub_sum]; simp [Q_i, hs_sq]; ring
  have hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1 := fun i ↦ by
    ext j₁ j₂; fin_cases j₁; fin_cases j₂; rw [Matrix.mul_apply, hsub_sum]; simp [Z_i, hs_sq]; ring
  have hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1 := fun i ↦ by
    ext ⟨c₁, _⟩ ⟨c₂, _⟩; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [Q_i, Z_i, hs_sq] <;> ring
  have hQR : ∀ i, LinearMap.range (Q_i i).mulVecLin =
      LinearMap.range (localConstraintBlock V_c pat i).mulVecLin := fun i ↦ by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    constructor
    · rintro ⟨u, rfl⟩; refine ⟨fun j ↦ s * u j, funext fun ⟨c, _⟩ ↦ ?_⟩
      fin_cases c <;> simp [Q_i, V_c, localConstraintBlock_apply, Matrix.mulVec, dotProduct,
        mul_comm]
    · rintro ⟨v, rfl⟩; refine ⟨fun j ↦ s⁻¹ * v j, funext fun ⟨c, _⟩ ↦ ?_⟩
      fin_cases c <;> simp [Q_i, V_c, localConstraintBlock_apply, Matrix.mulVec, dotProduct,
        mul_inv_cancel_left₀ hs_ne]
  let w₀ : (Σ i : Fin 2, {c : Fin 2 // (i, c) ∈ pat}) → ℝ := fun _ ↦ 2⁻¹
  refine ⟨Q_i, Z_i, w₀, ?_⟩
  let K_row := rowEnergyMatrix A_ff pat; let D_K := diagEnergyMatrixRow A_ff pat
  let B_row := rowConstraintMatrix V_c pat; let Q := blockQ Q_i; let Z := blockZ Z_i
  let piB := orthoProjB B_row
  let f_row : (Σ i : Fin 2, {c : Fin 2 // (i, c) ∈ pat}) → ℝ := fun x ↦ -(A_fc x.1 x.2.1)
  obtain ⟨hU_left, hU_right⟩ := fromCols_blockQ_blockZ_orth hQ hZ hadd
  have hZQ_left : (Matrix.fromCols Z Q)ᵀ * Matrix.fromCols Z Q = 1 := by
    obtain ⟨hZQ, hQZ⟩ := transpose_blockZ_mul_blockQ_of_add hQ hZ hadd
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, transpose_blockZ_mul_blockZ hZ,
      hZQ, hQZ, transpose_blockQ_mul_blockQ hQ, Matrix.fromBlocks_one]
  have hZQ_right : Matrix.fromCols Z Q * (Matrix.fromCols Z Q)ᵀ = 1 := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, add_comm,
      blockQ_mul_transpose_add_blockZ_mul_transpose hadd]
  have hpiB_eq : piB = Z * Zᵀ := (block_orth_bases_orthoProjB V_c pat hQ hZ hadd hQR).2.2.2.1.symm
  have hZ_orth := transpose_blockZ_mul_blockZ hZ
  have hDK_inv : D_K⁻¹ = (2⁻¹ : ℝ) • 1 := by
    rw [show D_K = diagEnergyMatrixRow A_ff pat from rfl,
      diagEnergyMatrixRow_inv_eq (A_ff := A_ff) (fun i ↦ by fin_cases i <;> simp [A_ff]) pat,
      blockDiagonal'_smul_one_eq_diagonal (m := fun i ↦ {c : Fin 2 // (i, c) ∈ pat}) _]
    ext x y; rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h; rcases x with ⟨i, _⟩; fin_cases i <;> simp [A_ff]
    · simp [h]
  let bZ := Zᵀ *ᵥ (f_row - K_row *ᵥ w₀)
  have hbZ_0 : bZ ⟨0, 0⟩ = 2 * s := by
    dsimp only [bZ]; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      hsub_sum 0, hsub_sum 1]
    have hKw : ∀ x : Σ i : Fin 2, {c : Fin 2 // (i, c) ∈ pat}, (K_row *ᵥ w₀) x = 2⁻¹ := by
      rintro ⟨i, ⟨c, _⟩⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        hsub_sum 0, hsub_sum 1]; fin_cases i <;> fin_cases c <;> simp [K_row, A_ff, w₀] <;> ring
    simp [Z, blockZ_def, Matrix.blockDiagonal'_apply, Z_i, f_row, A_fc, hKw]; ring
  have hbZ_ne : bZ ≠ 0 := fun h0 ↦ by
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have h : bZ ⟨0, 0⟩ = 0 := congrFun h0 ⟨0, 0⟩; rw [hbZ_0] at h; linarith
  have hr₀_ne : eminPcgResidual K_row piB D_K⁻¹ f_row w₀ 0 ≠ 0 := fun h0 ↦ hbZ_ne <| by
    have h := congrArg (Zᵀ *ᵥ ·) h0
    rw [eminPcgResidual_zero, hpiB_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hZ_orth,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h; exact h
  have hr₀_pi : piB *ᵥ eminPcgResidual K_row piB D_K⁻¹ f_row w₀ 0 =
      eminPcgResidual K_row piB D_K⁻¹ f_row w₀ 0 :=
    (eminPcg_invariants K_row D_K⁻¹ B_row rfl f_row 0).2.2.2.1
  have hDK_mulVec : ∀ v, D_K⁻¹ *ᵥ v = (2⁻¹ : ℝ) • v := fun v ↦ by
    rw [hDK_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hγ_pos : 0 < eminPcgGamma K_row piB D_K⁻¹ f_row w₀ 0 := by
    rw [eminPcgGamma_def]; dsimp only
    rw [hDK_mulVec, Matrix.mulVec_smul, hr₀_pi, dotProduct_smul, smul_eq_mul]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hr₀_ne
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun x _ ↦ mul_self_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, mul_self_pos.mpr hx₀⟩)
  have hy₀_ne : eminPcgSearchDir K_row piB D_K⁻¹ f_row w₀ 0 ≠ 0 := by
    rw [show eminPcgSearchDir K_row piB D_K⁻¹ f_row w₀ 0 =
        (2⁻¹ : ℝ) • eminPcgResidual K_row piB D_K⁻¹ f_row w₀ 0 by
      rw [eminPcgSearchDir_def]; simp only [↓reduceIte, ← eminPcgResidual_def, hDK_mulVec,
        Matrix.mulVec_smul, hr₀_pi]]
    exact smul_ne_zero (by norm_num) hr₀_ne
  have hα_pos : 0 < eminPcgAlpha K_row piB D_K⁻¹ f_row w₀ 0 := by
    rw [eminPcgAlpha_def]; dsimp only; set y₀ := eminPcgSearchDir K_row piB D_K⁻¹ f_row w₀ 0
    have hy_pi : piB *ᵥ y₀ = y₀ := (eminPcg_invariants K_row D_K⁻¹ B_row rfl f_row 0).2.2.2.2.2.1
    rw [show y₀ ⬝ᵥ (piB *ᵥ (K_row *ᵥ y₀)) = y₀ ⬝ᵥ (K_row *ᵥ y₀) by
      rw [dotProduct_comm, mulVec_dotProduct_eq, orthoProjB_transpose, hy_pi, dotProduct_comm]]
    exact div_pos hγ_pos (by simpa only [star_trivial] using hK_pd.dotProduct_mulVec_pos hy₀_ne)
  have hcard_z : Fintype.card (Σ _ : Fin 2, Fin 1) ≤ 2 := by decide
  obtain ⟨_, _, hterm⟩ := eminPcg_krylov_optimality_and_termination hK_pd hSGS_row B_row
    hZ_orth hpiB_eq.symm (g := B_rowᵀ *ᵥ w₀) rfl f_row 2
  obtain ⟨_, hr2_zero, hkkt_2⟩ := hterm hcard_z
  exact ⟨hU_left, hU_right, (diag_transpose_blockZ_mul_rowEnergy_mul_blockZ A_ff pat hZ).1,
    (transpose_blockZ_mul_diagEnergy_mul_blockQ A_ff pat hQ hZ hadd).1,
    (inv_reducedEnergyOp_eq_schurComplement hK_pd hZQ_left hZQ_right).2.2,
    (posDef_projectedSGS hSGS_row hZ_orth).2,
    fun k ↦ eminPcgDeltaW_eq_nullspacePcgDeltaW hK_pd hSGS_row B_row hZ_orth hpiB_eq.symm
      f_row w₀ k,
    hγ_pos,
    by rw [eminPcgEnergyDiff_def]; exact neg_lt_zero.mpr (mul_pos hγ_pos hα_pos),
    hr2_zero, hkkt_2⟩

end ErrataAndWitness
end Papers.arxiv_2208_02995
