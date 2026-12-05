module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2204_08059.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2204_08059.PoissonTrigIntegrals
import Papers.arxiv_2204_08059.QuasiToeplitz
import Papers.arxiv_2204_08059.TrajectoryGaussian

/-!
# Normal-Drift Spectral Diagonalization, Closed-Form Formulas, and Boundary Positivity

This module formalizes the explicit spectral analysis and boundary-matrix decomposition for the
entropy production rate `e_N` of a stable Gauss–Markov chain with a normal drift matrix `S`
(`Sᵀ * S = S * Sᵀ`) in `arXiv:2204.08059` under standard Lean axioms:
- simultaneous unitary diagonalization of `S`, `Sᴴ`, and `Σ_s⁻¹ = I - S Sᵀ` with eigenvalue
  bound `α_k^2 + β_k^2 < 1` (`isStarNormal_toComplexMatrix_iff`,
  `exists_unitary_diag_of_normal_drift`);
- amplitude `ϱ_k` (`eprNormalRho`) and principal-branch phase `ϑ_k` (`eprNormalTheta`), the
  unconditional trigonometric identity (`eprNormal_trig_identity`), and a 2×2 normal stable
  counterexample to the paper's `arctan` phase formula (`arctanErratum_counterexample`);
- unitary diagonalization of the spectral symbol `F_λ(θ)` (`eprSymbolMatrix_conj_diag`), the
  Rayleigh infimum `f_λ` (`symbolInf_epr_normal`, `symbolInf_epr_normal_pos_iff`), the asymptotic
  cumulant generating function `φ(λ)` (`asymptoticCGF_epr_normal`), and the inverse-symbol
  Fourier coefficients `Φ_λ(n)` (`invSymbolFourier_epr_normal_conj_diag`,
  `invSymbolFourier_epr_normal_conj_diag_eq`);
- general `Σ₀`-cancellation formulas and positive-definiteness of the stationary boundary matrix
  `M_λ` whenever `f_λ > 0` (`boundaryLeft_epr_eq`, `eprNormalM_conj_diag`,
  `boundaryRight_epr_eq`, `posDef_eprNormalM`).

## Main declarations

- `Papers.arxiv_2204_08059.isStarNormal_toComplexMatrix_iff`,
  `Papers.arxiv_2204_08059.exists_unitary_diag_of_normal_drift`
- `Papers.arxiv_2204_08059.eprNormalRho`,
  `Papers.arxiv_2204_08059.eprNormalTheta`,
  `Papers.arxiv_2204_08059.eprNormal_trig_identity`,
  `Papers.arxiv_2204_08059.arctanErratumS`,
  `Papers.arxiv_2204_08059.arctanErratum_counterexample`
- `Papers.arxiv_2204_08059.eprSymbolMatrix_conj_diag`,
  `Papers.arxiv_2204_08059.symbolInf_epr_normal`,
  `Papers.arxiv_2204_08059.symbolInf_epr_normal_pos_iff`,
  `Papers.arxiv_2204_08059.asymptoticCGF_epr_normal`,
  `Papers.arxiv_2204_08059.invSymbolFourier_epr_normal_conj_diag`,
  `Papers.arxiv_2204_08059.invSymbolFourier_epr_normal_conj_diag_eq`
- `Papers.arxiv_2204_08059.boundaryLeft_epr_eq`,
  `Papers.arxiv_2204_08059.eprNormalM_conj_diag`,
  `Papers.arxiv_2204_08059.boundaryRight_epr_eq`,
  `Papers.arxiv_2204_08059.posDef_eprNormalM`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1.1 (, lines 515–520) and Section 1.2 (,
    lines 634–711, , , ).

## Formalization Notes

- In `main.tex` (`arXiv:2204.08059`, line 658), the phase angle is written as
  `ϑ_k := arctan ((β_k + 2 λ β_k) / α_k)`. Because `arctan` maps into `(-π/2, π/2)`, we have
  `cos ϑ_k > 0`, whereas matching `-2 α_k cos θ - 2 β_k (2 λ + 1) sin θ` requires
  `cos ϑ_k = α_k / √(α_k^2 + (2 λ + 1)^2 β_k^2)`. For `α_k < 0` (witnessed by
  `arctanErratumS = ![![-1/2, -1/2], ![1/2, -1/2]]` at `λ = 0`, `θ = π`), the `arctan` formula
  fails (`arctanErratum_counterexample`). Using `Complex.arg (α_k + (2 λ + 1) β_k i)`
  (`eprNormalTheta`) restores the identity unconditionally (`eprNormal_trig_identity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 0. Internal Matrix Complexification and Unitary Conjugation Helpers -/

section Helpers

private lemma toComplexMatrix_injective {d : ℕ} :
    Function.Injective (toComplexMatrix (d := d)) := by
  intro A B h; ext i j; exact Complex.ofReal_injective (by simpa using congr_fun₂ h i j)

private lemma toComplexMatrix_zero {d : ℕ} :
    toComplexMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by ext i j; simp

private lemma toComplexMatrix_one {d : ℕ} :
    toComplexMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma toComplexMatrix_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by ext i j; simp

private lemma toComplexMatrix_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A - B) = toComplexMatrix A - toComplexMatrix B := by ext i j; simp

private lemma toComplexMatrix_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (c • A) = (c : ℂ) • toComplexMatrix A := by ext i j; simp

private lemma toComplexMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A * B) = toComplexMatrix A * toComplexMatrix B := by
  ext i j; simp [Matrix.mul_apply]

private lemma toComplexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toComplexMatrix A)ᴴ = toComplexMatrix (Aᵀ) := by ext i j; simp [Matrix.conjTranspose_apply]

private lemma unitary_mul_star {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : Γ * star Γ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hΓ

private lemma star_mul_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : star Γ * Γ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hΓ

private lemma star_mem_unitaryGroup {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : star Γ ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_star]
  exact star_mul_unitary hΓ

private lemma isUnit_of_mem_unitaryGroup {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : IsUnit Γ :=
  ⟨⟨Γ, star Γ, unitary_mul_star hΓ, star_mul_unitary hΓ⟩, rfl⟩

private lemma conj_one_of_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) :
    Γ * (1 : Matrix (Fin d) (Fin d) ℂ) * star Γ = 1 := by
  rw [Matrix.mul_one, unitary_mul_star hΓ]

private lemma conj_add_of_unitary {d : ℕ} (Γ A B : Matrix (Fin d) (Fin d) ℂ) :
    Γ * (A + B) * star Γ = Γ * A * star Γ + Γ * B * star Γ := by
  rw [Matrix.mul_add, Matrix.add_mul]

private lemma conj_sub_of_unitary {d : ℕ} (Γ A B : Matrix (Fin d) (Fin d) ℂ) :
    Γ * (A - B) * star Γ = Γ * A * star Γ - Γ * B * star Γ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

private lemma conj_smul_of_unitary {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Γ * (c • A) * star Γ = c • (Γ * A * star Γ) := by simp

private lemma conj_mul_of_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    Γ * (A * B) * star Γ = (Γ * A * star Γ) * (Γ * B * star Γ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star Γ) Γ, star_mul_unitary hΓ, Matrix.one_mul]

private lemma conj_conjTranspose {d : ℕ} (Γ A : Matrix (Fin d) (Fin d) ℂ) :
    (Γ * A * star Γ)ᴴ = Γ * Aᴴ * star Γ := by
  simp only [← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]

private lemma eq_star_conj_of_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : Γ * A * star Γ = B) : A = star Γ * B * Γ := by
  calc A = (star Γ * Γ) * A * (star Γ * Γ) := by
          rw [star_mul_unitary hΓ, Matrix.one_mul, Matrix.mul_one]
    _ = star Γ * (Γ * A * star Γ) * Γ := by simp only [Matrix.mul_assoc]
    _ = star Γ * B * Γ := by rw [h]

private lemma conj_unitary_inj {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : Γ * A * star Γ = Γ * B * star Γ) : A = B := by
  calc A = star Γ * (Γ * A * star Γ) * Γ := eq_star_conj_of_unitary hΓ rfl
    _ = star Γ * (Γ * B * star Γ) * Γ := by rw [h]
    _ = B := (eq_star_conj_of_unitary hΓ rfl).symm

private lemma det_conj_of_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (Γ * A * star Γ).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    unitary_mul_star hΓ, Matrix.det_one, one_mul]

private lemma conj_inv_of_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnit (Γ * A * star Γ)) :
    Γ * A⁻¹ * star Γ = (Γ * A * star Γ)⁻¹ := by
  have hΓ_u := isUnit_of_mem_unitaryGroup hΓ
  have hΓs_u := isUnit_of_mem_unitaryGroup (star_mem_unitaryGroup hΓ)
  have hA_u : IsUnit A := by
    have hprod : IsUnit (star Γ * (Γ * A * star Γ) * Γ) := (hΓs_u.mul hunit).mul hΓ_u
    simpa only [← eq_star_conj_of_unitary hΓ rfl] using hprod
  have hinv : (Γ * A * star Γ) * (Γ * A⁻¹ * star Γ) = 1 := by
    rw [← conj_mul_of_unitary hΓ,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_u), conj_one_of_unitary hΓ]
  exact (Matrix.inv_eq_right_inv hinv).symm

private lemma rayleighMin_conj_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    rayleighMin (Γ * A * star Γ) = rayleighMin A := by
  let f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun z ↦ WithLp.toLp 2 ((star Γ) *ᵥ z.ofLp)
  let g : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun w ↦ WithLp.toLp 2 (Γ *ᵥ w.ofLp)
  have hfg : ∀ z, g (f z) = z := fun z ↦ by
    apply WithLp.ofLp_injective 2; simp [f, g, Matrix.mulVec_mulVec, unitary_mul_star hΓ]
  have hgf : ∀ w, f (g w) = w := fun w ↦ by
    apply WithLp.ofLp_injective 2; simp [f, g, Matrix.mulVec_mulVec, star_mul_unitary hΓ]
  have hf_norm : ∀ z : EuclideanSpace ℂ (Fin d), ‖f z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    have hdot : star (f z).ofLp ⬝ᵥ (f z).ofLp = star z.ofLp ⬝ᵥ z.ofLp := by
      simp only [f]
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, unitary_mul_star hΓ, Matrix.one_mulVec]
    have hnorm_dot : ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re :=
      fun u ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm_dot (f z), hnorm_dot z, hdot]
  have hf_ne : ∀ z : EuclideanSpace ℂ (Fin d), f z ≠ 0 ↔ z ≠ 0 := fun z ↦ by
    constructor
    · intro h hz; apply h; rw [hz]; apply WithLp.ofLp_injective 2; simp [f]
    · intro hz h; apply hz; rw [← hfg z, h]; apply WithLp.ofLp_injective 2; simp [g]
  have hf_inner : ∀ z : EuclideanSpace ℂ (Fin d),
      inner ℂ (f z) (A.toEuclideanLin (f z)) = inner ℂ z ((Γ * A * star Γ).toEuclideanLin z) :=
    fun z ↦ by
      have hid : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (u : EuclideanSpace ℂ (Fin d)),
          inner ℂ u (M.toEuclideanLin u) = star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := fun M u ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
      rw [hid, hid]
      simp only [f]
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [rayleighMin_def, rayleighMin_def]
  congr 1; ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨f z, (hf_ne z).mpr hz, ?_⟩
    dsimp only; rw [hf_inner z, hf_norm z]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g w, fun h0 ↦ hw (by rw [← hgf w, h0]; apply WithLp.ofLp_injective 2; simp [f]), ?_⟩
    have hgw := hf_inner (g w)
    have hgn := hf_norm (g w)
    rw [hgf w] at hgw hgn
    dsimp only; rw [← hgw, ← hgn]

private lemma rayleighMin_diagonal_ofReal {d : ℕ} [NeZero d] (c : Fin d → ℝ) :
    rayleighMin (Matrix.diagonal fun k ↦ (c k : ℂ)) =
      Finset.univ.inf' Finset.univ_nonempty c := by
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun k ↦ (c k : ℂ)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hid : ∀ z : EuclideanSpace ℂ (Fin d),
      (inner ℂ z (D.toEuclideanLin z)).re = ∑ k : Fin d, c k * ‖z.ofLp k‖ ^ 2 := fun z ↦ by
    have h1 : inner ℂ z (D.toEuclideanLin z) = star z.ofLp ⬝ᵥ (D *ᵥ z.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [D, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
    rw [show (starRingEnd ℂ) (z.ofLp k) * ((c k : ℂ) * z.ofLp k) =
          (c k : ℂ) * ((starRingEnd ℂ) (z.ofLp k) * z.ofLp k) by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    let z₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single k₀ 1
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      have h1 : (EuclideanSpace.single k₀ (1 : ℂ)).ofLp k₀ = 0 := by simp [z₀, h0]
      simp at h1
    have hz₀_val : (inner ℂ z₀ (D.toEuclideanLin z₀)).re / ‖z₀‖ ^ 2 = m := by
      rw [hid z₀, show ‖z₀‖ = 1 by simp [z₀], one_pow, div_one, Finset.sum_eq_single k₀]
      · simp [z₀, ← hk₀, m]
      · intro k _ hk; simp [z₀, hk]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    exact (rayleighMin_le_div_norm_sq hz₀_ne).trans_eq hz₀_val
  · rw [le_rayleighMin_iff]
    intro z
    rw [hid z, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)

end Helpers

/-! ### 1. Unitary Diagonalization of Normal Stable Drift Matrices -/

section NormalDiagonalization

/-- A complexified real matrix `toComplexMatrix S` is normal (`IsStarNormal`) if and only if
`Sᵀ * S = S * Sᵀ`. -/
theorem isStarNormal_toComplexMatrix_iff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    IsStarNormal (toComplexMatrix S) ↔ Sᵀ * S = S * Sᵀ := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    toComplexMatrix_conjTranspose, ← toComplexMatrix_mul, ← toComplexMatrix_mul,
    toComplexMatrix_injective.eq_iff]

/-- Conjugation by `Γ` preserves diagonalizability of the conjugate transpose: if
`Γ * toComplexMatrix S * star Γ = diag(α_k + i β_k)`, then
`Γ * (toComplexMatrix S)ᴴ * star Γ = diag(α_k - i β_k)`. -/
theorem conjTranspose_diag_of_unitary_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) :
    Γ * (toComplexMatrix S)ᴴ * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) - (β k : ℂ) * Complex.I := by
  have h1 := congrArg Matrix.conjTranspose hdiag
  rw [conj_conjTranspose, Matrix.diagonal_conjTranspose] at h1
  refine h1.trans (congrArg Matrix.diagonal ?_)
  ext k; simp [RCLike.star_def, sub_eq_add_neg]

/-- Simultaneous unitary diagonalization from `Γ * toComplexMatrix S * star Γ = diag(...)` implies
real normality `Sᵀ * S = S * Sᵀ`. -/
theorem isNormal_of_unitary_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) :
    Sᵀ * S = S * Sᵀ := by
  rw [← isStarNormal_toComplexMatrix_iff,
    Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
  refine ⟨star Γ, star_mem_unitaryGroup hΓ, fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I, ?_⟩
  rw [star_star]
  exact eq_star_conj_of_unitary hΓ hdiag

/-- Every real normal stable drift matrix `S` (`Sᵀ * S = S * Sᵀ`, `IsStableDrift S`) admits a
unitary matrix `Γ ∈ unitaryGroup (Fin d) ℂ` and real eigenvalue components `α, β : Fin d → ℝ`
simultaneously diagonalizing `S`, `Sᵀ`, and `(stationaryCov S)⁻¹`, with `α k ^ 2 + β k ^ 2 < 1`
for all `k : Fin d`. -/
theorem exists_unitary_diag_of_normal_drift {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hnorm : Sᵀ * S = S * Sᵀ) (hS : IsStableDrift S) :
    ∃ Γ ∈ unitaryGroup (Fin d) ℂ, ∃ α β : Fin d → ℝ,
      Γ * toComplexMatrix S * star Γ =
        Matrix.diagonal (fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) ∧
      Γ * (toComplexMatrix S)ᴴ * star Γ =
        Matrix.diagonal (fun k ↦ (α k : ℂ) - (β k : ℂ) * Complex.I) ∧
      (∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) ∧
      Γ * toComplexMatrix (stationaryCov S)⁻¹ * star Γ =
        Matrix.diagonal (fun k ↦ ((1 - α k ^ 2 - β k ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨U, hU, μ, hUeq⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star
      (toComplexMatrix S)).mp ((isStarNormal_toComplexMatrix_iff S).mpr hnorm)
  let Γ : Matrix (Fin d) (Fin d) ℂ := star U
  have hΓ : Γ ∈ unitaryGroup (Fin d) ℂ := star_mem_unitaryGroup hU
  let α : Fin d → ℝ := fun k ↦ (μ k).re
  let β : Fin d → ℝ := fun k ↦ (μ k).im
  have hμ_eq : ∀ k : Fin d, (α k : ℂ) + (β k : ℂ) * Complex.I = μ k := fun k ↦
    Complex.re_add_im (μ k)
  have hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal (fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) := by
    calc Γ * toComplexMatrix S * star Γ
        = (star U * U) * Matrix.diagonal μ * (star U * U) := by
          simp only [Γ, hUeq, star_star, Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by
          rw [star_mul_unitary hU, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) := by
          congr 1; ext k; exact (hμ_eq k).symm
  have hdiag_conj := conjTranspose_diag_of_unitary_diag hdiag
  have hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1 := fun k ↦ by
    have hnorm_lt : ‖μ k‖ < 1 := by
      by_contra hle
      push Not at hle
      have hsr : spectralRadius ℂ (toComplexMatrix S) < (‖μ k‖₊ : ℝ≥0∞) := by
        have h1 : (1 : ℝ≥0∞) ≤ (‖μ k‖₊ : ℝ≥0∞) := by exact_mod_cast hle
        exact lt_of_lt_of_le ((isStableDrift_iff S).mp hS) h1
      have hunit : IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ k) - toComplexMatrix S) :=
        spectrum.mem_resolventSet_of_spectralRadius_lt hsr
      have hconj_unit :
          IsUnit (Γ * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ k) - toComplexMatrix S) *
            star Γ) :=
        ((isUnit_of_mem_unitaryGroup hΓ).mul hunit).mul
          (isUnit_of_mem_unitaryGroup (star_mem_unitaryGroup hΓ))
      have hconj_eq :
          Γ * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ k) - toComplexMatrix S) * star Γ =
            Matrix.diagonal (fun j ↦ μ k - μ j) := by
        have halg : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ k) =
            (μ k) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
        rw [conj_sub_of_unitary, halg, conj_smul_of_unitary, conj_one_of_unitary hΓ, hdiag]
        ext i j; by_cases hij : i = j <;> simp [hij, hμ_eq]
      rw [hconj_eq, Matrix.isUnit_diagonal, Pi.isUnit_iff] at hconj_unit
      exact (not_isUnit_zero : ¬ IsUnit (0 : ℂ)) (by simpa using hconj_unit k)
    have hsq : α k ^ 2 + β k ^ 2 = ‖μ k‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq]; nlinarith [norm_nonneg (μ k)]
  have hcov_inv : (stationaryCov S)⁻¹ = 1 - S * Sᵀ := by
    have hsc := stationaryCov_eq_inv_one_sub_mul_transpose hS hnorm
    have hunit := isUnit_one_sub_mul_transpose_of_isStableDrift hS hnorm
    rw [hsc, Matrix.nonsing_inv_nonsing_inv (1 - S * Sᵀ)
      ((Matrix.isUnit_iff_isUnit_det (1 - S * Sᵀ)).mp hunit)]
  have hdiag_cov : Γ * toComplexMatrix (stationaryCov S)⁻¹ * star Γ =
      Matrix.diagonal (fun k ↦ ((1 - α k ^ 2 - β k ^ 2 : ℝ) : ℂ)) := by
    rw [hcov_inv, toComplexMatrix_sub, toComplexMatrix_one, toComplexMatrix_mul,
      ← toComplexMatrix_conjTranspose, conj_sub_of_unitary, conj_one_of_unitary hΓ,
      conj_mul_of_unitary hΓ, hdiag, hdiag_conj, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    · simp [hij]
  exact ⟨Γ, hΓ, α, β, hdiag, hdiag_conj, hstab, hdiag_cov⟩

end NormalDiagonalization

/-! ### 2. Amplitude, Principal-Branch Phase, and the `arctan` Erratum -/

section AmplitudeAndPhase

/-- Amplitude parameter `ϱ_k(λ) := 2 √(α^2 + (2λ + 1)^2 β^2) / (1 + α^2 + β^2) ≥ 0`. -/
def eprNormalRho (α β lam : ℝ) : ℝ :=
  2 * Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) / (1 + α ^ 2 + β ^ 2)

/-- Definitional expansion of `eprNormalRho`. -/
theorem eprNormalRho_def (α β lam : ℝ) :
    eprNormalRho α β lam =
      2 * Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) / (1 + α ^ 2 + β ^ 2) := by rfl

/-- Nonnegativity of `eprNormalRho α β lam`. -/
theorem eprNormalRho_nonneg (α β lam : ℝ) : 0 ≤ eprNormalRho α β lam := by
  rw [eprNormalRho_def]; positivity

/-- Principal-branch phase angle `ϑ_k(λ) := arg(α + (2λ + 1) β i) ∈ (-π, π]`, replacing the
erroneous `arctan(((2λ + 1) β) / α)` formula when `α ≤ 0`. -/
def eprNormalTheta (α β lam : ℝ) : ℝ :=
  Complex.arg ((α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I)

/-- Definitional expansion of `eprNormalTheta`. -/
theorem eprNormalTheta_def (α β lam : ℝ) :
    eprNormalTheta α β lam =
      Complex.arg ((α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I) := by rfl

private lemma norm_eprPhaseComplex (α β lam : ℝ) :
    ‖(α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I‖ =
      Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) := by
  have hre : ((α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I).re = α := by simp
  have him : ((α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I).im = (2 * lam + 1) * β := by simp
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  congr 1; ring

private lemma norm_mul_cos_eprNormalTheta (α β lam : ℝ) :
    Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) * Real.cos (eprNormalTheta α β lam) = α := by
  let z : ℂ := (α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I
  have hz_re : z.re = α := by dsimp [z]; simp
  have h := congrArg Complex.re (Complex.norm_mul_cos_add_sin_mul_I z)
  rw [hz_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have hre : ((‖z‖ : ℂ) * ((Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I)).re =
      ‖z‖ * Real.cos z.arg := by simp
  rw [hre, norm_eprPhaseComplex α β lam] at h
  exact h

private lemma norm_mul_sin_eprNormalTheta (α β lam : ℝ) :
    Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) * Real.sin (eprNormalTheta α β lam) =
      (2 * lam + 1) * β := by
  let z : ℂ := (α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I
  have hz_im : z.im = (2 * lam + 1) * β := by dsimp [z]; simp
  have h := congrArg Complex.im (Complex.norm_mul_cos_add_sin_mul_I z)
  rw [hz_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have him : ((‖z‖ : ℂ) * ((Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I)).im =
      ‖z‖ * Real.sin z.arg := by simp
  rw [him, norm_eprPhaseComplex α β lam] at h
  exact h

/-- Unconditional trigonometric identity for the diagonal symbol entries using `eprNormalRho` and
`eprNormalTheta`, valid for all `α, β, lam, θ : ℝ` (including `α ≤ 0` and degenerate `z = 0`). -/
theorem eprNormal_trig_identity (α β lam θ : ℝ) :
    (1 + α ^ 2 + β ^ 2) *
        (1 - eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam)) =
      1 + α ^ 2 + β ^ 2 - 2 * α * Real.cos θ - 2 * β * (2 * lam + 1) * Real.sin θ := by
  have hden : 1 + α ^ 2 + β ^ 2 ≠ 0 := by positivity
  rw [eprNormalRho_def, Real.cos_sub, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hden]
  calc 1 + α ^ 2 + β ^ 2 -
        2 * Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) *
          (Real.cos θ * Real.cos (eprNormalTheta α β lam) +
            Real.sin θ * Real.sin (eprNormalTheta α β lam))
      = 1 + α ^ 2 + β ^ 2 -
          2 * (Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) *
            Real.cos (eprNormalTheta α β lam)) * Real.cos θ -
          2 * (Real.sqrt (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) *
            Real.sin (eprNormalTheta α β lam)) * Real.sin θ := by ring
    _ = 1 + α ^ 2 + β ^ 2 - 2 * α * Real.cos θ - 2 * ((2 * lam + 1) * β) * Real.sin θ := by
          rw [norm_mul_cos_eprNormalTheta, norm_mul_sin_eprNormalTheta]
    _ = 1 + α ^ 2 + β ^ 2 - 2 * α * Real.cos θ - 2 * β * (2 * lam + 1) * Real.sin θ := by ring

/-- Concrete 2×2 real normal stable drift matrix `![![-1/2, -1/2], ![1/2, -1/2]]` with eigenvalues
`-1/2 ± i/2` (`α = -1/2 < 0`, `β = ±1/2`), witnessing the failure of the naive `arctan` phase
formula in the left half-plane. -/
def arctanErratumS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1 / 2, -1 / 2], ![1 / 2, -1 / 2]]

/-- Normality (`Sᵀ * S = S * Sᵀ`) of `arctanErratumS`. -/
theorem arctanErratumS_isNormal :
    arctanErratumSᵀ * arctanErratumS = arctanErratumS * arctanErratumSᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [arctanErratumS] <;> norm_num

/-- Stability (`IsStableDrift`) of `arctanErratumS`, whose eigenvalues have modulus `1 / √2 < 1`. -/
theorem isStableDrift_arctanErratumS : IsStableDrift arctanErratumS := by
  rw [isStableDrift_iff]
  let S : Matrix (Fin 2) (Fin 2) ℂ := toComplexMatrix arctanErratumS
  have hchar : ∀ z : ℂ, z ∈ spectrum ℂ S ↔ z = (-1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∨
      z = (-1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I := fun z ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have halg : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - S =
        Matrix.of ![![z + 1 / 2, 1 / 2], ![-1 / 2, z + 1 / 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, arctanErratumS, Algebra.algebraMap_eq_smul_one] <;> ring
    rw [halg, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hdet
      have hsq : (z + 1 / 2) ^ 2 = ((1 / 2 : ℂ) * Complex.I) ^ 2 := by
        have h1 : (z + 1 / 2) ^ 2 = -1 / 4 := by linear_combination hdet
        rw [h1, mul_pow, Complex.I_sq]; norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  have hlt : ∀ k ∈ spectrum ℂ S, (‖k‖₊ : ℝ≥0∞) ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) := fun k hk ↦ by
    have hnormSq : Complex.normSq k = 1 / 2 := by
      rcases (hchar k).mp hk with rfl | rfl <;> simp [Complex.normSq_apply] <;> norm_num
    have hnorm_le : ‖k‖ ≤ 3 / 4 := by
      have hsq : ‖k‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hnormSq]; norm_num
      nlinarith [norm_nonneg k]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by simpa using hnorm_le))
  rw [spectralRadius_eq_of_unital]
  have hsup : (⨆ k ∈ spectrum ℂ S, (‖k‖₊ : ℝ≥0∞)) ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) :=
    iSup₂_le hlt
  have hlt1 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) < 1 := by
    exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) < 1)
  exact lt_of_le_of_lt hsup hlt1

/-- Explicit eigenvector and eigenvalue witness for `arctanErratumS` with real part `-1/2 < 0` and
imaginary part `1/2`. -/
theorem arctanErratumS_eigenvalue :
    let α : ℝ := -1 / 2
    let β : ℝ := 1 / 2
    let v : Fin 2 → ℂ := ![1, -Complex.I]
    v ≠ 0 ∧ (toComplexMatrix arctanErratumS) *ᵥ v = ((α : ℂ) + (β : ℂ) * Complex.I) • v ∧
      ((α : ℂ) + (β : ℂ) * Complex.I) ∈ spectrum ℂ (toComplexMatrix arctanErratumS) ∧ α < 0 := by
  intro α β v
  refine ⟨fun h ↦ by simpa [v] using congr_fun h 0, ?_, ?_, by norm_num [α]⟩
  · ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    (fin_cases i <;> (simp [v, arctanErratumS, α, β]; ring_nf)); rw [Complex.I_sq]; ring
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have halg : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((α : ℂ) + (β : ℂ) * Complex.I) -
        toComplexMatrix arctanErratumS =
        Matrix.of ![![(1 / 2 : ℂ) * Complex.I, 1 / 2], ![-1 / 2, (1 / 2 : ℂ) * Complex.I]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [arctanErratumS, Algebra.algebraMap_eq_smul_one, α, β] <;> ring
    rw [halg, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [Complex.I_sq]; ring

/-- Counterexample to the naive `arctan` phase formula: for the eigenvalue `(-1/2) + (1/2) i` of
`arctanErratumS` at `λ = 0`, `θ = π`, the `arctan` formula yields `5/2` whereas the true diagonal
entry is `1/2`. -/
theorem arctanErratum_counterexample :
    let α : ℝ := -1 / 2
    let β : ℝ := 1 / 2
    (1 + α ^ 2 + β ^ 2) *
        (1 - eprNormalRho α β 0 * Real.cos (Real.pi - Real.arctan ((β + 2 * 0 * β) / α))) ≠
      1 + α ^ 2 + β ^ 2 - 2 * α * Real.cos Real.pi - 2 * β * (2 * 0 + 1) * Real.sin Real.pi := by
  intro α β
  have harg : (β + 2 * 0 * β) / α = -1 := by norm_num [α, β]
  have hcos_art : Real.cos (Real.pi - Real.arctan (-1)) = -(1 / Real.sqrt 2) := by
    rw [Real.cos_pi_sub, Real.cos_arctan]; norm_num
  have hrho : eprNormalRho α β 0 = 2 * Real.sqrt (1 / 2) / (3 / 2) := by
    rw [eprNormalRho_def]; norm_num [α, β]
  have hsqrt_prod : Real.sqrt (1 / 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, div_mul_div_comm, one_mul, ← sq,
      Real.sq_sqrt (by norm_num)]
  have hlhs : (1 + α ^ 2 + β ^ 2) *
      (1 - eprNormalRho α β 0 * Real.cos (Real.pi - Real.arctan ((β + 2 * 0 * β) / α))) =
      5 / 2 := by
    rw [harg, hcos_art, hrho, show (1 + α ^ 2 + β ^ 2) = 3 / 2 by norm_num [α, β]]
    calc (3 / 2 : ℝ) * (1 - 2 * Real.sqrt (1 / 2) / (3 / 2) * -(1 / Real.sqrt 2))
        = 3 / 2 + 2 * (Real.sqrt (1 / 2) * (1 / Real.sqrt 2)) := by ring
      _ = 5 / 2 := by rw [hsqrt_prod]; norm_num
  have hrhs : 1 + α ^ 2 + β ^ 2 - 2 * α * Real.cos Real.pi -
      2 * β * (2 * 0 + 1) * Real.sin Real.pi = 1 / 2 := by
    rw [Real.cos_pi, Real.sin_pi]; norm_num [α, β]
  rw [hlhs, hrhs]; norm_num

end AmplitudeAndPhase

/-! ### 3. Diagonalization and Closed-Form Spectral Formulas -/

section SpectralFormulas

private lemma cexp_I_mul_add_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
    ← Complex.two_cos, Complex.ofReal_cos]

private lemma cexp_I_mul_sub_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

private lemma cexp_I_mul_mul_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
    Complex.exp_zero]

private lemma eprSymbolDiag_entry_eq (α β lam θ : ℝ) :
    let ei := Complex.exp (Complex.I * (θ : ℂ))
    let emi := Complex.exp (-Complex.I * (θ : ℂ))
    let μ := (α : ℂ) + (β : ℂ) * Complex.I
    let μ' := (α : ℂ) - (β : ℂ) * Complex.I
    (1 - ei * μ') * (1 - emi * μ) - (lam : ℂ) * (emi * (μ - μ') + ei * (μ' - μ)) =
      (((1 + α ^ 2 + β ^ 2) *
        (1 - eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam)) : ℝ) : ℂ) := by
  intro ei emi μ μ'
  have htrig := congrArg Complex.ofRealHom (eprNormal_trig_identity α β lam θ)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] at htrig ⊢
  rw [htrig]
  calc (1 - ei * μ') * (1 - emi * μ) - (lam : ℂ) * (emi * (μ - μ') + ei * (μ' - μ))
      = 1 + (ei * emi) * (μ' * μ) - (α : ℂ) * (ei + emi) +
          (β : ℂ) * Complex.I * (ei - emi) +
          2 * (lam : ℂ) * (β : ℂ) * Complex.I * (ei - emi) := by dsimp only [μ, μ']; ring
    _ = 1 + 1 * ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) - (α : ℂ) * (2 * (Real.cos θ : ℂ)) +
          (β : ℂ) * Complex.I * (2 * Complex.I * (Real.sin θ : ℂ)) +
          2 * (lam : ℂ) * (β : ℂ) * Complex.I * (2 * Complex.I * (Real.sin θ : ℂ)) := by
          rw [cexp_I_mul_mul_neg θ, cexp_I_mul_add_neg θ, cexp_I_mul_sub_neg θ]
          congr 3; dsimp only [μ', μ]; ring_nf; rw [Complex.I_sq]; ring
    _ = 1 + (α : ℂ) ^ 2 + (β : ℂ) ^ 2 - 2 * (α : ℂ) * (Real.cos θ : ℂ) -
          2 * (β : ℂ) * (2 * (lam : ℂ) + 1) * (Real.sin θ : ℂ) := by
          ring_nf; rw [Complex.I_sq]; ring

private lemma one_sub_smul_diagonal {d : ℕ} (c : ℂ) (u : Fin d → ℂ) :
    1 - c • Matrix.diagonal u = Matrix.diagonal fun k ↦ 1 - c * u k := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Unitary diagonalization of the entropy-production spectral symbol `eprSymbolMatrix S lam θ`. -/
theorem eprSymbolMatrix_conj_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (lam θ : ℝ) :
    Γ * eprSymbolMatrix S lam θ * star Γ =
      Matrix.diagonal fun k ↦ (((1 + α k ^ 2 + β k ^ 2) *
        (1 - eprNormalRho (α k) (β k) lam * Real.cos (θ - eprNormalTheta (α k) (β k) lam)) : ℝ) :
          ℂ) := by
  have hdiag_conj := conjTranspose_diag_of_unitary_diag hdiag
  have hV : Γ * toComplexMatrix (eprCross S) * star Γ =
      Matrix.diagonal fun k ↦
        ((α k : ℂ) + (β k : ℂ) * Complex.I) - ((α k : ℂ) - (β k : ℂ) * Complex.I) := by
    rw [eprCross_def, toComplexMatrix_sub, ← toComplexMatrix_conjTranspose, conj_sub_of_unitary,
      hdiag, hdiag_conj]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hVc : Γ * (toComplexMatrix (eprCross S))ᴴ * star Γ =
      Matrix.diagonal fun k ↦
        ((α k : ℂ) - (β k : ℂ) * Complex.I) - ((α k : ℂ) + (β k : ℂ) * Complex.I) := by
    rw [← conj_conjTranspose, hV, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [RCLike.star_def, sub_eq_add_neg, hij]
  rw [eprSymbolMatrix_def, symbolMatrix_def, toComplexMatrix_zero, conj_sub_of_unitary,
    conj_mul_of_unitary hΓ, conj_sub_of_unitary, conj_sub_of_unitary, conj_one_of_unitary hΓ,
    conj_smul_of_unitary, conj_smul_of_unitary, conj_smul_of_unitary, conj_add_of_unitary,
    conj_add_of_unitary, Matrix.mul_zero, Matrix.zero_mul, zero_add, conj_smul_of_unitary,
    conj_smul_of_unitary, hdiag, hdiag_conj, hV, hVc, one_sub_smul_diagonal,
    one_sub_smul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul] using eprSymbolDiag_entry_eq (α i) (β i) lam θ
  · simp [hij]

private lemma abs_rho_lt_one {α β lam : ℝ} (hϱ : eprNormalRho α β lam < 1) :
    |eprNormalRho α β lam| < 1 :=
  abs_lt.mpr ⟨by linarith [eprNormalRho_nonneg α β lam], hϱ⟩

private lemma one_sub_rho_cos_pos {α β lam : ℝ} (hϱ : eprNormalRho α β lam < 1) (θ : ℝ) :
    0 < 1 - eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam) := by
  have hle : eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam) ≤
      |eprNormalRho α β lam| := by
    calc eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam)
        ≤ |eprNormalRho α β lam * Real.cos (θ - eprNormalTheta α β lam)| := le_abs_self _
      _ = |eprNormalRho α β lam| * |Real.cos (θ - eprNormalTheta α β lam)| := abs_mul _ _
      _ ≤ |eprNormalRho α β lam| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |eprNormalRho α β lam| := mul_one _
  linarith [abs_rho_lt_one hϱ]

/-- Closed-form Rayleigh infimum `f_λ = min_k (1 + α_k^2 + β_k^2)(1 - ϱ_k)` for a normal drift
matrix `S`. -/
theorem symbolInf_epr_normal {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (lam : ℝ) :
    symbolInf S 0 (eprCross S) lam =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        (1 + α k ^ 2 + β k ^ 2) * (1 - eprNormalRho (α k) (β k) lam) := by
  let g : Fin d → ℝ → ℝ := fun k θ ↦
    (1 + α k ^ 2 + β k ^ 2) *
      (1 - eprNormalRho (α k) (β k) lam * Real.cos (θ - eprNormalTheta (α k) (β k) lam))
  have hray : ∀ θ : ℝ, rayleighMin (symbolMatrix S 0 (eprCross S) lam θ) =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ g k θ := fun θ ↦ by
    rw [← rayleighMin_conj_unitary hΓ (symbolMatrix S 0 (eprCross S) lam θ),
      ← eprSymbolMatrix_def, eprSymbolMatrix_conj_diag hΓ hdiag lam θ, rayleighMin_diagonal_ofReal]
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦
    (1 + α k ^ 2 + β k ^ 2) * (1 - eprNormalRho (α k) (β k) lam)
  have hlb : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      m₀ ≤ rayleighMin (symbolMatrix S 0 (eprCross S) lam θ) := fun θ _ ↦ by
    rw [hray θ, Finset.le_inf'_iff]
    intro k _
    have hle : (1 + α k ^ 2 + β k ^ 2) * (1 - eprNormalRho (α k) (β k) lam) ≤ g k θ :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_of_le_one_right (eprNormalRho_nonneg _ _ _) (Real.cos_le_one _))
          1) (by positivity)
    exact (Finset.inf'_le (fun j ↦ (1 + α j ^ 2 + β j ^ 2) * (1 - eprNormalRho (α j) (β j) lam))
      (Finset.mem_univ k)).trans hle
  rw [symbolInf_def]
  change _ = m₀
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, ⟨le_refl 0, by positivity⟩, rfl⟩⟩ ?_)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k ↦ (1 + α k ^ 2 + β k ^ 2) * (1 - eprNormalRho (α k) (β k) lam))
    let x : ℝ := eprNormalTheta (α k₀) (β k₀) lam
    let n : ℤ := Int.floor (x / (2 * Real.pi))
    let θ₀ : ℝ := x - (n : ℝ) * (2 * Real.pi)
    have hpi : 0 < 2 * Real.pi := by positivity
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨
      by linarith [(le_div_iff₀ hpi).mp (Int.floor_le (x / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]⟩
    have hg0 : g k₀ θ₀ = m₀ := by
      have hcos1 : Real.cos (θ₀ - x) = 1 := by
        rw [show θ₀ - x = -((n : ℝ) * (2 * Real.pi)) by dsimp only [θ₀]; ring,
          Real.cos_neg, Real.cos_int_mul_two_pi]
      dsimp only [g, x]; rw [hcos1, mul_one]; exact hk₀.symm
    have hbdd : BddBelow ((fun θ : ℝ ↦ rayleighMin (symbolMatrix S 0 (eprCross S) lam θ)) ''
        Set.Icc 0 (2 * Real.pi)) := ⟨m₀, by rintro _ ⟨θ, hθ, rfl⟩; exact hlb θ hθ⟩
    have hle0 : rayleighMin (symbolMatrix S 0 (eprCross S) lam θ₀) ≤ m₀ := by
      rw [hray θ₀, ← hg0]
      exact Finset.inf'_le (fun k ↦ g k θ₀) (Finset.mem_univ k₀)
    exact (csInf_le hbdd ⟨θ₀, hθ₀_mem, rfl⟩).trans hle0
  · rintro _ ⟨θ, hθ, rfl⟩; exact hlb θ hθ

/-- Equivalence `f_λ > 0 ↔ ∀ k, ϱ_k(λ) < 1` for normal drift matrices when `d ≥ 1`. -/
theorem symbolInf_epr_normal_pos_iff {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (lam : ℝ) :
    0 < symbolInf S 0 (eprCross S) lam ↔ ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1 := by
  rw [symbolInf_epr_normal hΓ hdiag lam, Finset.lt_inf'_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ mul_pos (by positivity) (sub_pos.mpr (h k))⟩
  have hk := h k (Finset.mem_univ k)
  have hc : 0 < 1 + α k ^ 2 + β k ^ 2 := by positivity
  nlinarith

/-- Explicit closed-form asymptotic CGF `φ(λ)` for a normal drift matrix whenever
`∀ k, ϱ_k(λ) < 1`. -/
theorem asymptoticCGF_epr_normal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    asymptoticCGF S 0 (eprCross S) lam =
      -(1 / 2 : ℝ) *
          ∑ k : Fin d, Real.log ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)) / 2) -
        (1 / 2 : ℝ) * ∑ k : Fin d, Real.log (1 + α k ^ 2 + β k ^ 2) := by
  let g : Fin d → ℝ → ℝ := fun k θ ↦
    (1 + α k ^ 2 + β k ^ 2) *
      (1 - eprNormalRho (α k) (β k) lam * Real.cos (θ - eprNormalTheta (α k) (β k) lam))
  have hg_pos : ∀ k θ, 0 < g k θ := fun k θ ↦
    mul_pos (by positivity) (one_sub_rho_cos_pos (hϱ k) θ)
  have hdet : ∀ θ : ℝ, (symbolMatrix S 0 (eprCross S) lam θ).det.re = ∏ k : Fin d, g k θ :=
    fun θ ↦ by
      have h1 := det_conj_of_unitary hΓ (eprSymbolMatrix S lam θ)
      rw [eprSymbolMatrix_conj_diag hΓ hdiag lam θ, Matrix.det_diagonal] at h1
      rw [← eprSymbolMatrix_def, ← h1]
      have hprod : (∏ k : Fin d, (g k θ : ℂ)) = ((∏ k : Fin d, g k θ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hprod, Complex.ofReal_re]
  have hlog_eq : ∀ θ : ℝ, Real.log ((symbolMatrix S 0 (eprCross S) lam θ).det.re) =
      ∑ k : Fin d, (Real.log (1 + α k ^ 2 + β k ^ 2) +
        Real.log (1 - eprNormalRho (α k) (β k) lam *
          Real.cos (θ - eprNormalTheta (α k) (β k) lam))) := fun θ ↦ by
    rw [hdet θ, Real.log_prod fun k _ ↦ (hg_pos k θ).ne']
    exact Finset.sum_congr rfl fun k _ ↦
      Real.log_mul (by positivity) (one_sub_rho_cos_pos (hϱ k) θ).ne'
  have hint_k : ∀ k : Fin d, IntervalIntegrable
      (fun θ ↦ Real.log (1 + α k ^ 2 + β k ^ 2) + Real.log (1 - eprNormalRho (α k) (β k) lam *
        Real.cos (θ - eprNormalTheta (α k) (β k) lam))) volume 0 (2 * Real.pi) := fun k ↦
    (continuous_const.add
      (Continuous.log (by fun_prop) fun θ ↦ (one_sub_rho_cos_pos (hϱ k) θ).ne')).intervalIntegrable
      _ _
  have hint_sum : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ((symbolMatrix S 0 (eprCross S) lam θ).det.re) =
      2 * Real.pi * ∑ k : Fin d, (Real.log (1 + α k ^ 2 + β k ^ 2) +
        Real.log ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)) / 2)) := by
    simp_rw [hlog_eq]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi2 : IntervalIntegrable
        (fun θ ↦ Real.log (1 - eprNormalRho (α k) (β k) lam *
          Real.cos (θ - eprNormalTheta (α k) (β k) lam))) volume 0 (2 * Real.pi) :=
      (Continuous.log (by fun_prop) fun θ ↦ (one_sub_rho_cos_pos (hϱ k) θ).ne').intervalIntegrable
        _ _
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hi2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      integral_log_one_sub_mul_cos_sub (abs_rho_lt_one (hϱ k)), mul_add]
  rw [asymptoticCGF_def, hint_sum, Finset.sum_add_distrib]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Closed-form diagonalization of the inverse-symbol Fourier matrix `Φ_λ(n)` for a normal drift
matrix using the rationalized ratio `ϱ / (1 + √(1 - ϱ²))`. -/
theorem invSymbolFourier_epr_normal_conj_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) (n : ℤ) :
    Γ * invSymbolFourier S 0 (eprCross S) lam n * star Γ =
      Matrix.diagonal fun k ↦
        let ϱ := eprNormalRho (α k) (β k) lam
        let c := 1 + α k ^ 2 + β k ^ 2
        let s := Real.sqrt (1 - ϱ ^ 2)
        (((c * s)⁻¹ : ℝ) : ℂ) * (((ϱ / (1 + s) : ℝ) : ℂ) ^ n.natAbs) *
          Complex.exp (-Complex.I * (n : ℂ) * (eprNormalTheta (α k) (β k) lam : ℂ)) := by
  let g : Fin d → ℝ → ℝ := fun k θ ↦
    (1 + α k ^ 2 + β k ^ 2) *
      (1 - eprNormalRho (α k) (β k) lam * Real.cos (θ - eprNormalTheta (α k) (β k) lam))
  have hg_pos : ∀ k θ, 0 < g k θ := fun k θ ↦
    mul_pos (by positivity) (one_sub_rho_cos_pos (hϱ k) θ)
  have hFinv : ∀ θ : ℝ, (symbolMatrix S 0 (eprCross S) lam θ)⁻¹ =
      star Γ * Matrix.diagonal (fun k ↦ (((g k θ)⁻¹ : ℝ) : ℂ)) * Γ := fun θ ↦ by
    have hF : symbolMatrix S 0 (eprCross S) lam θ =
        star Γ * Matrix.diagonal (fun k ↦ (g k θ : ℂ)) * Γ := by
      rw [← eprSymbolMatrix_def]
      exact eq_star_conj_of_unitary hΓ (eprSymbolMatrix_conj_diag hΓ hdiag lam θ)
    refine Matrix.inv_eq_right_inv ?_
    rw [hF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Γ (star Γ), unitary_mul_star hΓ, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hid : Matrix.diagonal (fun k ↦ (g k θ : ℂ) * (((g k θ)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (hg_pos i θ).ne', Complex.ofReal_one]
      · simp [hij]
    rw [hid, Matrix.one_mul, star_mul_unitary hΓ]
  have hint_k : ∀ k : Fin d, IntervalIntegrable
      (fun θ ↦ (((g k θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) := fun k ↦
    ((Complex.continuous_ofReal.comp
      (Continuous.inv₀ (by fun_prop) fun θ ↦ (hg_pos k θ).ne')).mul
      (by fun_prop)).intervalIntegrable _ _
  have hfourier_k : ∀ k : Fin d, ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((g k θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      let ϱ := eprNormalRho (α k) (β k) lam
      let c := 1 + α k ^ 2 + β k ^ 2
      let s := Real.sqrt (1 - ϱ ^ 2)
      (((c * s)⁻¹ : ℝ) : ℂ) * (((ϱ / (1 + s) : ℝ) : ℂ) ^ n.natAbs) *
        Complex.exp (-Complex.I * (n : ℂ) * (eprNormalTheta (α k) (β k) lam : ℂ)) := fun k ↦ by
    let c : ℝ := 1 + α k ^ 2 + β k ^ 2
    let ϱ : ℝ := eprNormalRho (α k) (β k) lam
    let ϑ : ℝ := eprNormalTheta (α k) (β k) lam
    have hrew : ∀ θ : ℝ, (((g k θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        ((c⁻¹ : ℝ) : ℂ) * ((((1 - ϱ * Real.cos (θ - ϑ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := fun θ ↦ by
      dsimp only [g, c, ϱ, ϑ]; rw [mul_inv, Complex.ofReal_mul, mul_assoc]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      integral_inv_one_sub_mul_cos_sub_mul_cexp (abs_rho_lt_one (hϱ k)) n ϑ]
    simp only [← mul_assoc, ← Complex.ofReal_mul]; rw [mul_inv]
  let Idiag : Fin d → ℂ := fun k ↦
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((g k θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have hmat : invSymbolFourier S 0 (eprCross S) lam n =
      star Γ * Matrix.diagonal Idiag * Γ := by
    ext i j
    rw [invSymbolFourier_apply]
    have hint_f : ∀ θ : ℝ,
        (symbolMatrix S 0 (eprCross S) lam θ)⁻¹ i j *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        ∑ k : Fin d, (star Γ i k * Γ k j) *
          ((((g k θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := fun θ ↦ by
      rw [hFinv θ, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hdiag_ij : (star Γ * Matrix.diagonal Idiag * Γ) i j =
        ∑ k : Fin d, (star Γ i k * Γ k j) * Idiag k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hint_f]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hint_k k).const_mul _, Finset.mul_sum,
      hdiag_ij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    dsimp only [Idiag]; ring
  calc Γ * invSymbolFourier S 0 (eprCross S) lam n * star Γ
      = (Γ * star Γ) * Matrix.diagonal Idiag * (Γ * star Γ) := by
        rw [hmat]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal Idiag := by
        rw [unitary_mul_star hΓ, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal fun k ↦
          let ϱ := eprNormalRho (α k) (β k) lam
          let c := 1 + α k ^ 2 + β k ^ 2
          let s := Real.sqrt (1 - ϱ ^ 2)
          (((c * s)⁻¹ : ℝ) : ℂ) * (((ϱ / (1 + s) : ℝ) : ℂ) ^ n.natAbs) *
            Complex.exp (-Complex.I * (n : ℂ) * (eprNormalTheta (α k) (β k) lam : ℂ)) := by
        congr 1; ext k; exact hfourier_k k

/-- Inverse-symbol Fourier matrix diagonalization for `Γ * Φ_λ(n) * star Γ` expressing
`ϱ / (1 + √(1 - ϱ²))` as `(1 - √(1 - ϱ²)) / ϱ` (with `0 / 0 = 0` when `ϱ = 0`). -/
theorem invSymbolFourier_epr_normal_conj_diag_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) (n : ℤ) :
    Γ * invSymbolFourier S 0 (eprCross S) lam n * star Γ =
      Matrix.diagonal fun k ↦
        let ϱ := eprNormalRho (α k) (β k) lam
        let c := 1 + α k ^ 2 + β k ^ 2
        let s := Real.sqrt (1 - ϱ ^ 2)
        (((c * s)⁻¹ : ℝ) : ℂ) * ((((1 - s) / ϱ : ℝ) : ℂ) ^ n.natAbs) *
          Complex.exp (-Complex.I * (n : ℂ) * (eprNormalTheta (α k) (β k) lam : ℂ)) := by
  rw [invSymbolFourier_epr_normal_conj_diag hΓ hdiag hϱ n]
  congr 1; ext k
  by_cases hk : eprNormalRho (α k) (β k) lam = 0
  · simp [hk]
  · have hle : eprNormalRho (α k) (β k) lam ^ 2 ≤ 1 := by
      nlinarith [eprNormalRho_nonneg (α k) (β k) lam, hϱ k]
    dsimp only; rw [div_one_add_sqrt_eq_one_sub_sqrt_div hk hle]

end SpectralFormulas

/-! ### 4. Boundary Matrix Decomposition and Positive Definiteness -/

section BoundaryDecomposition

/-- General `Σ₀`-separation identity for the left boundary matrix, requiring neither normality nor
stability: `L_λ = (λ + 1)(Σ₀⁻¹ - Σ_s⁻¹) + M_λ`. -/
theorem boundaryLeft_epr_eq {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam =
      ((lam + 1 : ℝ) : ℂ) • toComplexMatrix (S₀⁻¹ - (stationaryCov S)⁻¹) +
        boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam := by
  rw [boundaryLeft_def, boundaryLeft_def, eprLeft_def, eprLeft_def]
  have hreal : S₀⁻¹ + Sᵀ * S - lam • (1 - S₀⁻¹ - Sᵀ * S) =
      (lam + 1) • (S₀⁻¹ - (stationaryCov S)⁻¹) +
        ((stationaryCov S)⁻¹ + Sᵀ * S - lam • (1 - (stationaryCov S)⁻¹ - Sᵀ * S)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hreal, toComplexMatrix_add, toComplexMatrix_smul]; abel

/-- General `Σ₀`-separation identity for the right boundary matrix:
`R_λ(Σ₀) = λ(Σ_s⁻¹ - Σ₀⁻¹) + R_λ(Σ_s)`. -/
theorem boundaryRight_epr_stationary_diff {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    boundaryRight S 0 (eprRight S S₀) (eprCross S) lam =
      (lam : ℂ) • toComplexMatrix ((stationaryCov S)⁻¹ - S₀⁻¹) +
        boundaryRight S 0 (eprRight S (stationaryCov S)) (eprCross S) lam := by
  rw [boundaryRight_def, boundaryRight_def, eprRight_def, eprRight_def]
  have hreal : 1 - lam • (S₀⁻¹ + Sᵀ * S - 1) =
      lam • ((stationaryCov S)⁻¹ - S₀⁻¹) +
        (1 - lam • ((stationaryCov S)⁻¹ + Sᵀ * S - 1)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hreal, toComplexMatrix_add, toComplexMatrix_smul]; abel

private lemma conj_driftCross_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (lam : ℝ) :
    Γ * toComplexMatrix (S + lam • eprCross S) * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + ((2 * lam + 1) * β k : ℂ) * Complex.I := by
  have hdiag_conj := conjTranspose_diag_of_unitary_diag hdiag
  rw [eprCross_def, smul_sub, toComplexMatrix_add, toComplexMatrix_sub, toComplexMatrix_smul,
    toComplexMatrix_smul, ← toComplexMatrix_conjTranspose, conj_add_of_unitary,
    conj_sub_of_unitary, conj_smul_of_unitary, conj_smul_of_unitary, hdiag, hdiag_conj]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq]
    ring
  · simp [hij]

private lemma eprPhaseComplex_eq_polar (α β lam : ℝ) :
    (α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I =
      ((((1 + α ^ 2 + β ^ 2) * eprNormalRho α β lam / 2 : ℝ) : ℂ)) *
        Complex.exp ((eprNormalTheta α β lam : ℂ) * Complex.I) := by
  let z : ℂ := (α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I
  have hnorm : ‖z‖ = (1 + α ^ 2 + β ^ 2) * eprNormalRho α β lam / 2 := by
    have hden : 1 + α ^ 2 + β ^ 2 ≠ 0 := by positivity
    rw [norm_eprPhaseComplex, eprNormalRho_def, mul_div_cancel₀ _ hden]; ring
  simpa [z, hnorm, eprNormalTheta_def] using (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Unitary diagonalization of `H_λ` for a normal drift matrix whenever `∀ k, ϱ_k(λ) < 1`:
diagonal entries are `(1 + √(1 - ϱ_k²)) / (2 √(1 - ϱ_k²)) > 0`. -/
theorem techH_epr_normal_conj_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    Γ * techH S 0 (eprCross S) lam * star Γ =
      Matrix.diagonal fun k ↦
        let s := Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)
        (((1 + s) / (2 * s) : ℝ) : ℂ) := by
  rw [techH_def, conj_add_of_unitary, conj_one_of_unitary hΓ, conj_mul_of_unitary hΓ,
    conj_driftCross_eq hdiag lam, invSymbolFourier_epr_normal_conj_diag hΓ hdiag hϱ 1,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Int.natAbs_one,
      pow_one, Int.cast_one, mul_one]
    set c : ℝ := 1 + α i ^ 2 + β i ^ 2
    set ϱ : ℝ := eprNormalRho (α i) (β i) lam
    set ϑ : ℝ := eprNormalTheta (α i) (β i) lam
    set s : ℝ := Real.sqrt (1 - ϱ ^ 2)
    have hϱ_sq : ϱ ^ 2 < 1 := by nlinarith [eprNormalRho_nonneg (α i) (β i) lam, hϱ i]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hϱ_sq)
    have hs_sq : s ^ 2 = 1 - ϱ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hϱ_sq.le)
    have hexp : Complex.exp ((ϑ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (ϑ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show (ϑ : ℂ) * Complex.I + -Complex.I * (ϑ : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [eprPhaseComplex_eq_polar]
    have hterm : ((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) *
        ((((c * s)⁻¹ : ℝ) : ℂ) * ((ϱ / (1 + s) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ϑ : ℂ))) =
        (((c * ϱ / 2) * (c * s)⁻¹ * (ϱ / (1 + s)) : ℝ) : ℂ) := by
      calc ((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) *
            ((((c * s)⁻¹ : ℝ) : ℂ) * ((ϱ / (1 + s) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ϑ : ℂ)))
          = ((c * ϱ / 2 : ℝ) : ℂ) * (((c * s)⁻¹ : ℝ) : ℂ) * ((ϱ / (1 + s) : ℝ) : ℂ) *
              (Complex.exp ((ϑ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (ϑ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]; push_cast; ring
    rw [hterm, ← Complex.ofReal_one, ← Complex.ofReal_add]
    congr 1
    have h1s : 1 + s ≠ 0 := by linarith
    have hc_pos : 0 < c := by positivity
    field_simp [hc_pos.ne', hs_pos.ne', h1s]
    nlinarith [hs_sq]
  · simp [hij]

/-- Unitary diagonalization of `K_λ` for a normal drift matrix whenever `∀ k, ϱ_k(λ) < 1`,
agreeing with `Γ * H_λ * star Γ`. -/
theorem techK_epr_normal_conj_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    Γ * techK S 0 (eprCross S) lam * star Γ =
      Matrix.diagonal fun k ↦
        let s := Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)
        (((1 + s) / (2 * s) : ℝ) : ℂ) := by
  have hcomm : Γ * techK S 0 (eprCross S) lam * star Γ =
      Γ * techH S 0 (eprCross S) lam * star Γ := by
    rw [techK_def, techH_def, conj_add_of_unitary, conj_add_of_unitary, conj_one_of_unitary hΓ,
      conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ, conj_driftCross_eq hdiag lam,
      invSymbolFourier_epr_normal_conj_diag hΓ hdiag hϱ 1, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; congr 1; ext k; exact mul_comm _ _
  rw [hcomm]; exact techH_epr_normal_conj_diag hΓ hdiag hϱ

private lemma isUnit_techH_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    IsUnit (Γ * techH S 0 (eprCross S) lam * star Γ) := by
  rw [techH_epr_normal_conj_diag hΓ hdiag hϱ, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro k
  have hϱ_sq : eprNormalRho (α k) (β k) lam ^ 2 < 1 := by
    nlinarith [eprNormalRho_nonneg (α k) (β k) lam, hϱ k]
  have hs_pos : 0 < Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hϱ_sq)
  have hne : ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)) /
      (2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2))) ≠ 0 := by positivity
  exact Ne.isUnit (Complex.ofReal_ne_zero.mpr hne)

private lemma conj_techH_inv_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    Γ * (techH S 0 (eprCross S) lam)⁻¹ * star Γ =
      Matrix.diagonal fun k ↦
        let s := Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)
        (((2 * s / (1 + s) : ℝ) : ℂ)) := by
  rw [conj_inv_of_unitary hΓ (isUnit_techH_diag hΓ hdiag hϱ),
    techH_epr_normal_conj_diag hΓ hdiag hϱ]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    set s := Real.sqrt (1 - eprNormalRho (α i) (β i) lam ^ 2)
    have hϱ_sq : eprNormalRho (α i) (β i) lam ^ 2 < 1 := by
      nlinarith [eprNormalRho_nonneg (α i) (β i) lam, hϱ i]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hϱ_sq)
    have h1s : 1 + s ≠ 0 := by linarith
    rw [← Complex.ofReal_mul, show (1 + s) / (2 * s) * (2 * s / (1 + s)) = 1 by
      field_simp [hs_pos.ne', h1s], Complex.ofReal_one]
  · simp [hij]

private lemma stationaryCov_inv_eq_of_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) :
    (stationaryCov S)⁻¹ = 1 - S * Sᵀ := by
  have hnorm := isNormal_of_unitary_diag hΓ hdiag
  have hsc := stationaryCov_eq_inv_one_sub_mul_transpose hS hnorm
  have hunit := isUnit_one_sub_mul_transpose_of_isStableDrift hS hnorm
  rw [hsc, Matrix.nonsing_inv_nonsing_inv (1 - S * Sᵀ)
    ((Matrix.isUnit_iff_isUnit_det (1 - S * Sᵀ)).mp hunit)]

/-- Unitary diagonalization of the stationary boundary matrix
`M_λ := boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam`. -/
theorem eprNormalM_conj_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    Γ * boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam *
        star Γ =
      Matrix.diagonal fun k ↦
        (((1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) : ℝ) :
            ℂ) := by
  have hnorm := isNormal_of_unitary_diag hΓ hdiag
  have hcov_inv := stationaryCov_inv_eq_of_diag hΓ hdiag hS
  have hlead : (stationaryCov S)⁻¹ + Sᵀ * S - lam • eprLeft S (stationaryCov S) = 1 := by
    rw [eprLeft_def, hcov_inv, hnorm]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hV_conj : Γ * (toComplexMatrix (S + lam • eprCross S))ᴴ * star Γ =
      Matrix.diagonal fun k ↦
        ((((1 + α k ^ 2 + β k ^ 2) * eprNormalRho (α k) (β k) lam / 2 : ℝ) : ℂ)) *
          Complex.exp (-(eprNormalTheta (α k) (β k) lam : ℂ) * Complex.I) := by
    rw [← conj_conjTranspose, conj_driftCross_eq hdiag lam, Matrix.diagonal_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, RCLike.star_def]
      rw [eprPhaseComplex_eq_polar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp
    · simp [hij]
  have hV_conj' : Γ * toComplexMatrix (S + lam • eprCross S) * star Γ =
      Matrix.diagonal fun k ↦
        ((((1 + α k ^ 2 + β k ^ 2) * eprNormalRho (α k) (β k) lam / 2 : ℝ) : ℂ)) *
          Complex.exp ((eprNormalTheta (α k) (β k) lam : ℂ) * Complex.I) := by
    rw [conj_driftCross_eq hdiag lam]; congr 1; ext k; exact eprPhaseComplex_eq_polar _ _ _
  rw [boundaryLeft_def, hlead, toComplexMatrix_one, conj_sub_of_unitary, conj_one_of_unitary hΓ,
    conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ, hV_conj,
    invSymbolFourier_epr_normal_conj_diag hΓ hdiag hϱ 0, conj_techH_inv_diag hΓ hdiag hϱ,
    hV_conj', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Int.natAbs_zero,
      pow_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    set c : ℝ := 1 + α i ^ 2 + β i ^ 2
    set ϱ : ℝ := eprNormalRho (α i) (β i) lam
    set ϑ : ℝ := eprNormalTheta (α i) (β i) lam
    set s : ℝ := Real.sqrt (1 - ϱ ^ 2)
    have hϱ_sq : ϱ ^ 2 < 1 := by nlinarith [eprNormalRho_nonneg (α i) (β i) lam, hϱ i]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hϱ_sq)
    have hs_sq : s ^ 2 = 1 - ϱ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hϱ_sq.le)
    have hexp : Complex.exp (-(ϑ : ℂ) * Complex.I) * Complex.exp ((ϑ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show -(ϑ : ℂ) * Complex.I + (ϑ : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    have hterm : ((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp (-(ϑ : ℂ) * Complex.I) *
        (((c * s)⁻¹ : ℝ) : ℂ) * ((2 * s / (1 + s) : ℝ) : ℂ) *
        (((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) =
        (((c * ϱ / 2) * (c * s)⁻¹ * (2 * s / (1 + s)) * (c * ϱ / 2) : ℝ) : ℂ) := by
      calc ((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp (-(ϑ : ℂ) * Complex.I) *
            (((c * s)⁻¹ : ℝ) : ℂ) * ((2 * s / (1 + s) : ℝ) : ℂ) *
            (((c * ϱ / 2 : ℝ) : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I))
          = ((c * ϱ / 2 : ℝ) : ℂ) * (((c * s)⁻¹ : ℝ) : ℂ) * ((2 * s / (1 + s) : ℝ) : ℂ) *
              ((c * ϱ / 2 : ℝ) : ℂ) *
              (Complex.exp (-(ϑ : ℂ) * Complex.I) * Complex.exp ((ϑ : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [hexp, mul_one]; push_cast; ring
    rw [hterm, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    have hc_pos : 0 < c := by positivity
    have h1s : 1 + s ≠ 0 := by linarith
    dsimp only [c]; field_simp [hc_pos.ne', hs_pos.ne', h1s]; nlinarith [hs_sq]
  · simp [hij]

/-- Right boundary decomposition `R_λ = λ(Σ_s⁻¹ - Σ₀⁻¹) + M_λ` for a normal stable drift
matrix whenever `∀ k, ϱ_k(λ) < 1`. -/
theorem boundaryRight_epr_eq {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    boundaryRight S 0 (eprRight S S₀) (eprCross S) lam =
      (lam : ℂ) • toComplexMatrix ((stationaryCov S)⁻¹ - S₀⁻¹) +
        boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam := by
  rw [boundaryRight_epr_stationary_diff]
  congr 1
  have hnorm := isNormal_of_unitary_diag hΓ hdiag
  have hcov_inv := stationaryCov_inv_eq_of_diag hΓ hdiag hS
  have hR_lead : 1 - lam • eprRight S (stationaryCov S) = 1 := by
    rw [eprRight_def, hcov_inv, hnorm]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hL_lead : (stationaryCov S)⁻¹ + Sᵀ * S - lam • eprLeft S (stationaryCov S) = 1 := by
    rw [eprLeft_def, hcov_inv, hnorm]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hKH : Γ * techK S 0 (eprCross S) lam * star Γ =
      Γ * techH S 0 (eprCross S) lam * star Γ := by
    rw [techK_epr_normal_conj_diag hΓ hdiag hϱ, techH_epr_normal_conj_diag hΓ hdiag hϱ]
  have hK_eq_H : Γ * (techK S 0 (eprCross S) lam)⁻¹ * star Γ =
      Γ * (techH S 0 (eprCross S) lam)⁻¹ * star Γ := by
    have hunit := isUnit_techH_diag hΓ hdiag hϱ
    rw [conj_inv_of_unitary hΓ (hKH ▸ hunit), conj_inv_of_unitary hΓ hunit, hKH]
  have hV_conj : Γ * (toComplexMatrix (S + lam • eprCross S))ᴴ * star Γ =
      Matrix.diagonal fun k ↦ star ((α k : ℂ) + ((2 * lam + 1) * β k : ℂ) * Complex.I) := by
    rw [← conj_conjTranspose, conj_driftCross_eq hdiag lam, Matrix.diagonal_conjTranspose]; rfl
  refine conj_unitary_inj hΓ ?_
  rw [boundaryRight_def, boundaryLeft_def, hR_lead, hL_lead, toComplexMatrix_one,
    conj_sub_of_unitary, conj_sub_of_unitary, conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ,
    conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ, conj_mul_of_unitary hΓ,
    hK_eq_H, conj_driftCross_eq hdiag lam, hV_conj,
    invSymbolFourier_epr_normal_conj_diag hΓ hdiag hϱ 0, conj_techH_inv_diag hΓ hdiag hϱ]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1; congr 1; ext k; ring

/-- Basis-free form of `boundaryRight_epr_eq` assuming only `Sᵀ * S = S * Sᵀ`, `IsStableDrift S`,
and `0 < symbolInf S 0 (eprCross S) lam`. -/
theorem boundaryRight_epr_eq_of_symbolInf_pos {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hnorm : Sᵀ * S = S * Sᵀ) (hS : IsStableDrift S)
    {lam : ℝ} (hinf : 0 < symbolInf S 0 (eprCross S) lam) :
    boundaryRight S 0 (eprRight S S₀) (eprCross S) lam =
      (lam : ℂ) • toComplexMatrix ((stationaryCov S)⁻¹ - S₀⁻¹) +
        boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨Γ, hΓ, α, β, hdiag, _, _, _⟩ := exists_unitary_diag_of_normal_drift hnorm hS
    exact boundaryRight_epr_eq S₀ hΓ hdiag hS ((symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp hinf)

/-- Positive-definiteness of the stationary normal-drift boundary matrix
`M_λ := boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam`
whenever `f_λ > 0`. -/
theorem posDef_eprNormalM {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hnorm : Sᵀ * S = S * Sᵀ)
    (hS : IsStableDrift S) {lam : ℝ} (hinf : 0 < symbolInf S 0 (eprCross S) lam) :
    (boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam).PosDef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun x hx ↦ False.elim (hx (funext fun i ↦ Fin.elim0 i))⟩
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨Γ, hΓ, α, β, hdiag, _, hstab, _⟩ := exists_unitary_diag_of_normal_drift hnorm hS
    have hϱ := (symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp hinf
    have hM_diag := eprNormalM_conj_diag hΓ hdiag hS hϱ
    have hdiag_pd : (Γ * boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprCross S) lam * star Γ).PosDef := by
      rw [hM_diag, Matrix.posDef_diagonal_iff]
      intro k
      have h1 : 0 < 1 - α k ^ 2 - β k ^ 2 := sub_pos.mpr (by linarith [hstab k])
      have h2 : 0 < 1 + α k ^ 2 + β k ^ 2 := by positivity
      have hϱ_sq : eprNormalRho (α k) (β k) lam ^ 2 < 1 := by
        nlinarith [eprNormalRho_nonneg (α k) (β k) lam, hϱ k]
      have h3 : 0 < Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hϱ_sq)
      have hpos_real : 0 < (1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) := by
        positivity
      rw [Complex.pos_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hpos_real, (Complex.ofReal_im _).symm⟩
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_mem_unitaryGroup hΓ)).mp
      hdiag_pd

end BoundaryDecomposition

end Papers.arxiv_2204_08059
