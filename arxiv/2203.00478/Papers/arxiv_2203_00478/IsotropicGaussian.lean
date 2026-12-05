module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00478.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Isotropic Systems, Gaussian GLE, and Effective $\delta$-Process

This module formalizes Sections 4 and 5 of Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2203.00478`),
proven under standard Lean axioms:

* **Orthogonal conjugation invariance and rate function decomposition (`\ref{Rate-X}`,
  `\ref{RateX-sum}`)**:
  Invariance of the Lagrangian density under orthogonal conjugation `M ↦ O * M * Oᵀ` (`O ∈ O(d)`)
  eliminates the orthogonal Iwasawa factor `R` from `J_X(X)`, decomposing `J_X(X)` into the
  Jacobian trace shift `-tr(η_0 X)`, the static rate function `J_A(X)`, the commutator remainder
  `δJ(X)`, and the normalization constant `C`.
* **Diagonal saddle point and Legendre shift (`\ref{5-12}`, `\ref{5-13}`, `\ref{xi-s}`,
  `\ref{w-intermed}`, `\ref{5-4}`, `\ref{5-5}`)**:
  Using diagonal sign reflections `diagSignReflect r ∈ O(d)`, off-diagonal partial derivatives
  `∂J_A/∂X_{qr}(ξ)` (`q ≠ r`) vanish at any diagonal matrix `diag(ξ)`, and commutator remainder
  terms vanish to first order on the diagonal. Consequently, `X_s = diag(ξ_s)` solves the matrix
  saddle-point equations (`\ref{5-12}`) and yields the global convex Legendre shift
  `w_ξ(η) = w_α(η + η_0) - w_α(η_0)` (`\ref{5-4}`) and Lyapunov spectrum
  `λ_k = ∂_{η_k} w_α(η_0)` (`\ref{5-5}`).
* **Gaussian isotropic specialization and erratum for `\ref{5-15}` (`\ref{5-14}`, `\ref{5-15}`)**:
  Specializing to the isotropic Gaussian diagonal CGF yields the exact closed-form GLE
  `gaussianIsotropicGLE_eq` (`\ref{5-14}`), the repaired Lyapunov spectrum
  `λ_k = ((b + c) / 2) * (d + 1 - 2 * k)` (`gaussianIsotropicLyapunov_eq`, with an explicit
  counterexample `errata_5_15_counterexample` to the missing factor `1/2` in `\ref{5-15}`), and
  the traceless specialization `b + c - a d = 0`.
* **Effective $\delta$-process scale invariance (`\ref{last-formula}`)**:
  Under the time-rescaling `τ_i ↦ τ_i / ε` (`ε > 0`), the rescaled `(m)`-fold connected
  correlation integral `(ε^m)⁻¹ ∫ W(τ / ε) dτ` is independent of `ε`.

## Main declarations

* `IsOrthogonalConjugationInvariant`, `isotropic_rate_decomposition`:
  Elimination of `R ∈ O(d)` and rate function decomposition `\ref{RateX-sum}`.
* `diagSignReflect`, `fderiv_offDiag_eq_zero_of_isOrthogonalConjugationInvariant`:
  Diagonal sign-reflection symmetry and vanishing of off-diagonal derivatives of `J_A`.
* `IsCommutatorRemainder`, `diagonal_saddle_stationarity`, `isotropic_gle_eq_diag_cgf_shift`:
  Commutator remainder vanishing, diagonal saddle point `\ref{5-12}`–`\ref{5-13}`, and Legendre
  shift `\ref{5-4}`–`\ref{5-5}`.
* `gaussianIsotropicGLE`, `gaussianIsotropicGLE_eq`, `gaussianIsotropicLyapunov_eq`,
  `errata_5_15_counterexample`, `traceless_isotropicCov4_iff`:
  Gaussian isotropic GLE `\ref{5-14}`, repaired Lyapunov exponents, erratum counterexample, and
  traceless constraint.
* `rescaledCumulant_integral_eq`:
  Scale invariance of integrated connected correlations (`\ref{last-formula}`).

## Source correspondence

* `main.tex`:
  `\ref{Rate-X}`, `\ref{RateX-sum}`, `\ref{Legendre-X}`, `\ref{wxi-wX}`, `\ref{5-12}`,
  `\ref{5-13}`, `\ref{xi-s}`, `\ref{w-intermed}`, `\ref{5-4}`, `\ref{5-5}`, `\ref{5-14}`,
  `\ref{5-15}`, `\ref{last-formula}`.

## Formalization Notes

* `\ref{5-15}` (`main.tex` line 665): states `\lambda_k = (b + c)(d + 1 - 2k)` instead of
  `\lambda_k = \frac{b + c}{2}(d + 1 - 2k)` when differentiating `\ref{5-14}` at `\eta = 0`
  (disproved by `errata_5_15_counterexample` for `d = 2, k = 1, a = 0, b = 1, c = 0`).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2203_00478

/-! ### 1. Orthogonal Conjugation Invariance & Rate Function Decomposition -/

section OrthogonalInvariance

/-- A functional `f : M_d(ℝ) → ℝ` is invariant under orthogonal conjugation if
`f (O * M * Oᵀ) = f M` for every orthogonal matrix `O ∈ O(d)` (`\ref{Rate-X}`, line 510). -/
def IsOrthogonalConjugationInvariant {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ∀ (O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
    ∀ M : Matrix (Fin d) (Fin d) ℝ, f (O * M * Oᵀ) = f M

/-- Characterization lemma for `IsOrthogonalConjugationInvariant`. -/
theorem isOrthogonalConjugationInvariant_iff {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    IsOrthogonalConjugationInvariant f ↔
      ∀ (O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
        ∀ M : Matrix (Fin d) (Fin d) ℝ, f (O * M * Oᵀ) = f M := by
  unfold IsOrthogonalConjugationInvariant
  exact Iff.rfl

/-- Applying orthogonal conjugation invariance with `O * M * Oᵀ`. -/
theorem IsOrthogonalConjugationInvariant.conj_eq {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : IsOrthogonalConjugationInvariant f)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    f (O * M * Oᵀ) = f M :=
  hf O hO M

/-- For an orthogonal matrix `O ∈ O(d)`, its matrix inverse equals its transpose (`O⁻¹ = Oᵀ`). -/
theorem orthogonal_inv_eq_transpose {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    O⁻¹ = Oᵀ := by
  have hmul : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hO
  exact Matrix.inv_eq_right_inv hmul

private theorem orthogonal_conj_inv_eq_conj_transpose {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    O * M * O⁻¹ = O * M * Oᵀ := by
  rw [orthogonal_inv_eq_transpose hO]

/-- An orthogonal-conjugation-invariant functional satisfies `f (O * M * O⁻¹) = f M` for
`O ∈ O(d)`. -/
theorem IsOrthogonalConjugationInvariant.conj_inv_eq {d : ℕ}
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : IsOrthogonalConjugationInvariant f)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    f (O * M * O⁻¹) = f M := by
  rw [orthogonal_conj_inv_eq_conj_transpose hO]
  exact hf O hO M

/-- Iterated Lie commutator `ad_θ^p(X)` defined by `ad_θ^0(X) = X` and
`ad_θ^{p+1}(X) = [θ, ad_θ^p(X)]` (`\ref{Rate-X}`, line 523). -/
@[expose] def iterCommutator {d : ℕ} (θ X : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => X
  | p + 1 => θ * iterCommutator θ X p - iterCommutator θ X p * θ

@[simp]
theorem iterCommutator_zero {d : ℕ} (θ X : Matrix (Fin d) (Fin d) ℝ) :
    iterCommutator θ X 0 = X :=
  rfl

@[simp]
theorem iterCommutator_succ {d : ℕ} (θ X : Matrix (Fin d) (Fin d) ℝ) (p : ℕ) :
    iterCommutator θ X (p + 1) =
      θ * iterCommutator θ X p - iterCommutator θ X p * θ :=
  rfl

/-- On time-independent matrices, the iterated gauge covariant derivative `D_t^p X` reduces to
the iterated commutator `ad_θ^p(X)` (`\ref{Rate-X}`, lines 518–523). -/
theorem iterGaugeCovDeriv_const {d : ℕ} (θ X : Matrix (Fin d) (Fin d) ℝ) (p : ℕ) (t : ℝ) :
    iterGaugeCovDeriv (fun _ ↦ θ) p (fun _ ↦ X) t = iterCommutator θ X p := by
  induction p generalizing t with
  | zero => rfl
  | succ n ih =>
      simp only [iterGaugeCovDeriv_succ, gaugeCovDeriv_def, iterCommutator_succ]
      have hfun : iterGaugeCovDeriv (fun _ ↦ θ) n (fun _ ↦ X) =
          fun _ ↦ iterCommutator θ X n := funext fun s ↦ ih s
      have h0 : deriv (fun _ : ℝ ↦ iterCommutator θ X n) t = 0 := by
        simp [deriv]
      rw [hfun, h0, zero_add]

/-- Orthogonal conjugation is equivariant with respect to `iterCommutator`. -/
theorem orthogonal_conj_iterCommutator {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ X : Matrix (Fin d) (Fin d) ℝ) (p : ℕ) :
    O * iterCommutator θ X p * O⁻¹ =
      iterCommutator (O * θ * O⁻¹) (O * X * O⁻¹) p := by
  have hinv : O⁻¹ * O = 1 := by
    rw [orthogonal_inv_eq_transpose hO]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO
  have hmul_conj : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      O * (A * B) * O⁻¹ = (O * A * O⁻¹) * (O * B * O⁻¹) := by
    intro A B
    calc
      O * (A * B) * O⁻¹ = O * A * 1 * B * O⁻¹ := by simp [Matrix.mul_assoc]
      _ = O * A * (O⁻¹ * O) * B * O⁻¹ := by rw [hinv]
      _ = (O * A * O⁻¹) * (O * B * O⁻¹) := by simp [Matrix.mul_assoc]
  induction p with
  | zero => simp
  | succ n ih =>
      rw [iterCommutator_succ, iterCommutator_succ, Matrix.mul_sub, Matrix.sub_mul,
        hmul_conj, hmul_conj, ih]

/-- Rate function decomposition (`\ref{Rate-X}`, `\ref{RateX-sum}`): for an isotropic Lagrangian
functional `L_A` invariant under simultaneous orthogonal conjugation, the conjugation plates
`R` and `R⁻¹` (`R ∈ O(d)`) cancel, giving `J_A` orthogonal-conjugation-invariant and
`J_X(X) = -tr(η_0 X) + J_A(X) + δJ(X) + C`. -/
theorem isotropic_rate_decomposition {d : ℕ}
    (L_A : (ℕ → Matrix (Fin d) (Fin d) ℝ) → ℝ)
    (hL_A : ∀ (O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ F : ℕ → Matrix (Fin d) (Fin d) ℝ, L_A (fun p ↦ O * F p * Oᵀ) = L_A F)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (J_X J_A δJ : Matrix (Fin d) (Fin d) ℝ → ℝ) (C : ℝ)
    (hJX : ∀ X, J_X X =
      -Matrix.trace (jacobianShiftMatrix d * X) +
        L_A (fun p ↦ R * iterCommutator (skewPart X) X p * R⁻¹) + C)
    (hJA : ∀ X, J_A X = L_A (fun p ↦ if p = 0 then X else 0))
    (hδJ : ∀ X, δJ X =
      L_A (fun p ↦ iterCommutator (skewPart X) X p) -
        L_A (fun p ↦ if p = 0 then X else 0)) :
    IsOrthogonalConjugationInvariant J_A ∧
      ∀ X, J_X X = -Matrix.trace (jacobianShiftMatrix d * X) + J_A X + δJ X + C := by
  refine ⟨?_, ?_⟩
  · intro O hO M
    rw [hJA, hJA]
    have hseq : (fun p : ℕ ↦ if p = 0 then O * M * Oᵀ else 0) =
        fun p : ℕ ↦ O * (if p = 0 then M else 0) * Oᵀ := by
      funext p
      split_ifs <;> simp
    rw [hseq]
    exact hL_A O hO _
  · intro X
    have hcancel : L_A (fun p ↦ R * iterCommutator (skewPart X) X p * R⁻¹) =
        L_A (fun p ↦ iterCommutator (skewPart X) X p) := by
      have hseq : (fun p ↦ R * iterCommutator (skewPart X) X p * R⁻¹) =
          fun p ↦ R * iterCommutator (skewPart X) X p * Rᵀ := by
        funext p
        exact orthogonal_conj_inv_eq_conj_transpose hR _
      rw [hseq]
      exact hL_A R hR _
    rw [hJX X, hcancel, hJA X, hδJ X]
    ring

end OrthogonalInvariance

/-! ### 2. Diagonal Saddle Point & Legendre Shift Theorem -/

section DiagonalSaddlePoint

/-- Diagonal sign reflection matrix `diag(1, ..., -1, ..., 1)` with `-1` in coordinate `r`
and `1` elsewhere. -/
def diagSignReflect {d : ℕ} (r : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ if i = r then -1 else 1

/-- Entry formula for `diagSignReflect`. -/
@[simp]
theorem diagSignReflect_apply {d : ℕ} (r i j : Fin d) :
    diagSignReflect r i j = if i = j then (if i = r then -1 else 1) else 0 := by
  unfold diagSignReflect
  simp [Matrix.diagonal_apply]

/-- `diagSignReflect r` is symmetric. -/
theorem diagSignReflect_transpose {d : ℕ} (r : Fin d) :
    (diagSignReflect r)ᵀ = diagSignReflect r := by
  ext i j
  simp only [Matrix.transpose_apply, diagSignReflect_apply]
  split_ifs <;> simp_all

/-- `diagSignReflect r` is an involution (`S_r^2 = 1`). -/
theorem diagSignReflect_mul_self {d : ℕ} (r : Fin d) :
    diagSignReflect r * diagSignReflect r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, diagSignReflect_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · split_ifs <;> simp_all
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- `diagSignReflect r` belongs to the orthogonal group `O(d)`. -/
theorem diagSignReflect_mem_orthogonalGroup {d : ℕ} (r : Fin d) :
    diagSignReflect r ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin d) ℝ, diagSignReflect_transpose]
  exact diagSignReflect_mul_self r

/-- Conjugation by `diagSignReflect r` leaves every diagonal matrix `diag(ξ)` invariant. -/
theorem diagSignReflect_conj_diagonal {d : ℕ} (r : Fin d) (ξ : Fin d → ℝ) :
    diagSignReflect r * Matrix.diagonal ξ * (diagSignReflect r)ᵀ = Matrix.diagonal ξ := by
  ext i j
  simp only [Matrix.mul_apply, diagSignReflect_transpose, diagSignReflect_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hir : i = r <;> simp [hir]
      · simp [hij]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Conjugation by `diagSignReflect r` negates any off-diagonal elementary matrix
`Matrix.single q r 1` (`q ≠ r`). -/
theorem diagSignReflect_conj_single_of_ne {d : ℕ} {q r : Fin d} (hqr : q ≠ r) :
    diagSignReflect r * Matrix.single q r 1 * (diagSignReflect r)ᵀ = -Matrix.single q r 1 := by
  ext i j
  simp only [Matrix.mul_apply, diagSignReflect_transpose, diagSignReflect_apply,
    Matrix.single_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hjr : j = r
      · subst hjr
        by_cases hiq : i = q
        · subst hiq
          simp [hqr]
        · simp [Ne.symm hiq]
      · simp [Ne.symm hjr]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

open scoped Matrix.Norms.Elementwise

private def diagSignReflectCLM {d : ℕ} (r : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ((LinearMap.mulRight ℝ (diagSignReflect r)ᵀ).comp
    (LinearMap.mulLeft ℝ (diagSignReflect r))).toContinuousLinearMap

private theorem diagSignReflectCLM_apply {d : ℕ} (r : Fin d)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    diagSignReflectCLM r M = diagSignReflect r * M * (diagSignReflect r)ᵀ :=
  rfl

/-- Vanishing of off-diagonal directional derivatives of an orthogonal-conjugation-invariant
functional at any diagonal matrix (`∂J_A/∂X_{qr}(ξ) = 0` for `q ≠ r`, lines 592–593). -/
theorem fderiv_offDiag_eq_zero_of_isOrthogonalConjugationInvariant {d : ℕ}
    {J_A : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hJ : IsOrthogonalConjugationInvariant J_A)
    (ξ : Fin d → ℝ)
    (hdiff : DifferentiableAt ℝ J_A (Matrix.diagonal ξ))
    {q r : Fin d} (hqr : q ≠ r) :
    fderiv ℝ J_A (Matrix.diagonal ξ) (Matrix.single q r 1) = 0 := by
  have hcomp_eq : J_A ∘ diagSignReflectCLM r = J_A := by
    ext M
    exact hJ (diagSignReflect r) (diagSignReflect_mem_orthogonalGroup r) M
  have hfix : diagSignReflectCLM r (Matrix.diagonal ξ) = Matrix.diagonal ξ :=
    diagSignReflect_conj_diagonal r ξ
  have hdiff' : DifferentiableAt ℝ J_A (diagSignReflectCLM r (Matrix.diagonal ξ)) := by
    rw [hfix]
    exact hdiff
  have hfderiv : fderiv ℝ (J_A ∘ diagSignReflectCLM r) (Matrix.diagonal ξ) =
      (fderiv ℝ J_A (Matrix.diagonal ξ)).comp (diagSignReflectCLM r) := by
    have h := (hdiff'.hasFDerivAt.comp (Matrix.diagonal ξ)
      (diagSignReflectCLM r).hasFDerivAt).fderiv
    rwa [hfix] at h
  rw [hcomp_eq] at hfderiv
  have heval := DFunLike.congr_fun hfderiv (Matrix.single q r 1)
  simp only [ContinuousLinearMap.comp_apply, diagSignReflectCLM_apply,
    diagSignReflect_conj_single_of_ne hqr, map_neg] at heval
  linarith

/-- A functional `δJ : M_d(ℝ) → ℝ` is a commutator remainder if it vanishes at every diagonal
matrix together with its Fréchet derivative at every diagonal matrix
(`\ref{5-12}`, lines 580–584). -/
def IsCommutatorRemainder {d : ℕ} (δJ : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ∀ ξ : Fin d → ℝ, δJ (Matrix.diagonal ξ) = 0 ∧ fderiv ℝ δJ (Matrix.diagonal ξ) = 0

/-- Characterization lemma for `IsCommutatorRemainder`. -/
theorem isCommutatorRemainder_iff {d : ℕ} (δJ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    IsCommutatorRemainder δJ ↔
      ∀ ξ : Fin d → ℝ, δJ (Matrix.diagonal ξ) = 0 ∧ fderiv ℝ δJ (Matrix.diagonal ξ) = 0 := by
  unfold IsCommutatorRemainder
  exact Iff.rfl

/-- The skew-symmetric part `skewPart (Matrix.diagonal ξ)` of any diagonal matrix vanishes. -/
@[simp]
theorem skewPart_diagonal {d : ℕ} (ξ : Fin d → ℝ) :
    skewPart (Matrix.diagonal ξ) = 0 := by
  ext i j
  simp only [skewPart_apply, Matrix.diagonal_apply, Matrix.zero_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [not_lt.mpr hij.le, hij, hij.ne']
  · simp
  · simp [hji, hji.ne']

private def skewEntryCLM {d : ℕ} (w : Fin d → ℝ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun X ↦ w j * skewPart X i j
     map_add' := fun X Y ↦ by
       simp only [skewPart_apply, Matrix.add_apply]
       split_ifs <;> ring
     map_smul' := fun c X ↦ by
       simp only [skewPart_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
       split_ifs <;> ring } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem skewEntryCLM_apply {d : ℕ} (w : Fin d → ℝ) (i j : Fin d)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    skewEntryCLM w i j X = w j * skewPart X i j :=
  rfl

private def entryCLM {d : ℕ} (j i : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun X ↦ X j i
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem entryCLM_apply {d : ℕ} (j i : Fin d) (X : Matrix (Fin d) (Fin d) ℝ) :
    entryCLM j i X = X j i :=
  rfl

/-- Every commutator trace quadratic form `X ↦ tr(skewPart X * diag(w) * X)` satisfies
`IsCommutatorRemainder`. -/
theorem isCommutatorRemainder_trace_skew_mul_diagonal_mul {d : ℕ} (w : Fin d → ℝ) :
    IsCommutatorRemainder fun X : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.trace (skewPart X * Matrix.diagonal w * X) := by
  intro ξ
  refine ⟨by simp, ?_⟩
  have htrace_eq : (fun X : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.trace (skewPart X * Matrix.diagonal w * X)) =
      ∑ i : Fin d, ∑ j : Fin d, fun X ↦ skewEntryCLM w i j X * entryCLM j i X := by
    ext X
    simp only [Finset.sum_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, skewEntryCLM_apply, entryCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      ring
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hterm : ∀ i j : Fin d, HasFDerivAt
      (fun X : Matrix (Fin d) (Fin d) ℝ ↦ skewEntryCLM w i j X * entryCLM j i X)
      (skewEntryCLM w i j (Matrix.diagonal ξ) • entryCLM j i +
        entryCLM j i (Matrix.diagonal ξ) • skewEntryCLM w i j)
      (Matrix.diagonal ξ) := fun i j ↦
    (skewEntryCLM w i j).hasFDerivAt.mul (entryCLM j i).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm i j
  rw [htrace_eq]
  refine hsum.fderiv.trans ?_
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  ext H
  simp only [add_apply, smul_apply, smul_eq_mul, skewEntryCLM_apply,
    entryCLM_apply, skewPart_diagonal, Matrix.zero_apply]
  by_cases hji : j = i
  · subst hji
    simp [skewPart_apply]
    rfl
  · simp [hji]
    rfl

/-- The commutator trace quadratic form `X ↦ tr(skewPart X * X)` satisfies
`IsCommutatorRemainder`. -/
theorem isCommutatorRemainder_trace_skew_mul_self {d : ℕ} :
    IsCommutatorRemainder fun X : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.trace (skewPart X * X) := by
  have h := isCommutatorRemainder_trace_skew_mul_diagonal_mul (fun _ : Fin d ↦ (1 : ℝ))
  simpa only [Matrix.diagonal_one, Matrix.mul_one] using h

/-- Sum of two commutator remainders is a commutator remainder. -/
theorem IsCommutatorRemainder.add {d : ℕ}
    {f g : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hf : IsCommutatorRemainder f) (hg : IsCommutatorRemainder g)
    (hf_diff : ∀ ξ : Fin d → ℝ, DifferentiableAt ℝ f (Matrix.diagonal ξ))
    (hg_diff : ∀ ξ : Fin d → ℝ, DifferentiableAt ℝ g (Matrix.diagonal ξ)) :
    IsCommutatorRemainder fun X ↦ f X + g X := by
  intro ξ
  refine ⟨by simp [(hf ξ).1, (hg ξ).1], ?_⟩
  ext H
  have h := DFunLike.congr_fun ((hf_diff ξ).hasFDerivAt.add (hg_diff ξ).hasFDerivAt).fderiv H
  have hf0 := DFunLike.congr_fun (hf ξ).2 H
  have hg0 := DFunLike.congr_fun (hg ξ).2 H
  change (fderiv ℝ (f + g) (Matrix.diagonal ξ)) H =
    (fderiv ℝ f (Matrix.diagonal ξ)) H + (fderiv ℝ g (Matrix.diagonal ξ)) H at h
  change (fderiv ℝ f (Matrix.diagonal ξ)) H = 0 at hf0
  change (fderiv ℝ g (Matrix.diagonal ξ)) H = 0 at hg0
  change (fderiv ℝ (f + g) (Matrix.diagonal ξ)) H = 0
  linarith

/-- Scalar multiple of a commutator remainder is a commutator remainder. -/
theorem IsCommutatorRemainder.smul {d : ℕ} (c : ℝ)
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : IsCommutatorRemainder f)
    (hf_diff : ∀ ξ : Fin d → ℝ, DifferentiableAt ℝ f (Matrix.diagonal ξ)) :
    IsCommutatorRemainder fun X ↦ c * f X := by
  intro ξ
  refine ⟨by simp [(hf ξ).1], ?_⟩
  ext H
  have h := DFunLike.congr_fun ((hf_diff ξ).hasFDerivAt.const_mul c).fderiv H
  have hf0 := DFunLike.congr_fun (hf ξ).2 H
  change (fderiv ℝ (fun y ↦ c * f y) (Matrix.diagonal ξ)) H =
    c * (fderiv ℝ f (Matrix.diagonal ξ)) H at h
  change (fderiv ℝ f (Matrix.diagonal ξ)) H = 0 at hf0
  simp only [zero_apply]
  rw [h, hf0, mul_zero]

private theorem trace_jacobianShiftMatrix_mul_single {d : ℕ} (q r : Fin d) :
    Matrix.trace (jacobianShiftMatrix d * Matrix.single q r 1) =
      if q = r then jacobianShiftMatrix d q q else 0 := by
  rw [trace_jacobianShiftMatrix_mul]
  simp only [Matrix.single_apply, jacobianShiftMatrix_apply, ↓reduceIte]
  split_ifs with hqr
  · subst hqr
    rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hkq
      simp [Ne.symm hkq]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))
  · apply Finset.sum_eq_zero
    intro k _
    by_cases hkq : k = q
    · subst hkq
      simp [Ne.symm hqr]
    · simp [Ne.symm hkq]

/-- Diagonal saddle-point stationarity (`\ref{5-12}`, `\ref{5-13}`, `\ref{xi-s}`,
`\ref{w-intermed}`): if `ξ_s` satisfies `∂J_A/∂X_{qq}(ξ_s) - (η_0)_{qq} = η_q` for all `q`, then
`X_s = diag(ξ_s)` solves the full matrix stationarity equations `∂J_X/∂X_{qr}(X_s) = η_q δ_{qr}`
and evaluates the Legendre objective to `∑_q (η_q + (η_0)_{qq}) (ξ_s)_q - J_A(diag(ξ_s)) - C`. -/
theorem diagonal_saddle_stationarity {d : ℕ}
    (J_X J_A δJ : Matrix (Fin d) (Fin d) ℝ → ℝ) (C : ℝ)
    (hdecomp : ∀ X, J_X X =
      -Matrix.trace (jacobianShiftMatrix d * X) + J_A X + δJ X + C)
    (hJA_inv : IsOrthogonalConjugationInvariant J_A)
    (hδJ : IsCommutatorRemainder δJ)
    (ξ_s η : Fin d → ℝ)
    (hJA_diff : DifferentiableAt ℝ J_A (Matrix.diagonal ξ_s))
    (hδJ_diff : DifferentiableAt ℝ δJ (Matrix.diagonal ξ_s))
    (hξ_s : ∀ q : Fin d,
      fderiv ℝ J_A (Matrix.diagonal ξ_s) (Matrix.single q q 1) -
        jacobianShiftMatrix d q q = η q) :
    (∀ q r : Fin d,
      fderiv ℝ J_X (Matrix.diagonal ξ_s) (Matrix.single q r 1) =
        if q = r then η q else 0) ∧
      Matrix.trace (Matrix.diagonal η * Matrix.diagonal ξ_s) - J_X (Matrix.diagonal ξ_s) =
        ∑ q : Fin d, (η q + jacobianShiftMatrix d q q) * ξ_s q -
          J_A (Matrix.diagonal ξ_s) - C := by
  let linShift : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    -(Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.comp
      (LinearMap.mulLeft ℝ (jacobianShiftMatrix d)).toContinuousLinearMap
  have hJX_fun : J_X = fun X ↦ linShift X + J_A X + δJ X + C := by
    ext X
    rw [hdecomp X]
    simp only [linShift, neg_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
      LinearMap.mulLeft_apply]
  have hfderiv_JX : fderiv ℝ J_X (Matrix.diagonal ξ_s) =
      linShift + fderiv ℝ J_A (Matrix.diagonal ξ_s) + fderiv ℝ δJ (Matrix.diagonal ξ_s) := by
    have hd := (((linShift.hasFDerivAt.add hJA_diff.hasFDerivAt).add
      hδJ_diff.hasFDerivAt).add_const C).fderiv
    rw [hJX_fun]
    exact hd
  refine ⟨?_, ?_⟩
  · intro q r
    rw [hfderiv_JX]
    simp only [add_apply, (hδJ ξ_s).2, add_zero, linShift, neg_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply,
      trace_jacobianShiftMatrix_mul_single]
    by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte]
      linarith [hξ_s q]
    · simp only [hqr, ↓reduceIte, neg_zero, zero_add]
      exact fderiv_offDiag_eq_zero_of_isOrthogonalConjugationInvariant
        hJA_inv ξ_s hJA_diff hqr
  · rw [hdecomp (Matrix.diagonal ξ_s), (hδJ ξ_s).1, trace_jacobianShiftMatrix_mul]
    have htr_η : Matrix.trace (Matrix.diagonal η * Matrix.diagonal ξ_s) =
        ∑ q : Fin d, η q * ξ_s q := by
      simp [Matrix.trace]
    have hdiag_ξ : ∀ q : Fin d, Matrix.diagonal ξ_s q q = ξ_s q := fun q ↦ by simp
    simp only [htr_η, hdiag_ξ, jacobianShiftMatrix_apply, ↓reduceIte, add_zero]
    have hsum_eq : ∑ q : Fin d, (η q + (((d : ℝ) + 1) / 2 - ((q.1 : ℝ) + 1))) * ξ_s q =
        ∑ q : Fin d, (η q * ξ_s q + (((d : ℝ) + 1) / 2 - ((q.1 : ℝ) + 1)) * ξ_s q) := by
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum_eq, Finset.sum_add_distrib]
    ring

/-- Fenchel-Legendre transform `w_X(\mu) = \sup_X (\mathrm{tr}(\mu X) - J(X))`
(`\ref{Legendre-X}`). -/
@[expose] def matrixLegendre {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (μ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ X : Matrix (Fin d) (Fin d) ℝ, (Matrix.trace (μ * X) - J X)

/-- Unfolding lemma for `matrixLegendre`. -/
theorem matrixLegendre_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (μ : Matrix (Fin d) (Fin d) ℝ) :
    matrixLegendre J μ = ⨆ X : Matrix (Fin d) (Fin d) ℝ, (Matrix.trace (μ * X) - J X) :=
  rfl

/-- Diagonal Fenchel-Legendre transform
`w_\alpha(\eta) = \sup_\xi (\sum_k \eta_k \xi_k - J_\alpha(\xi))` (`\ref{cumm}`, line 606). -/
@[expose] def diagLegendre {d : ℕ} (J_α : (Fin d → ℝ) → ℝ) (η : Fin d → ℝ) : ℝ :=
  ⨆ ξ : Fin d → ℝ, ((∑ k : Fin d, η k * ξ k) - J_α ξ)

/-- Unfolding lemma for `diagLegendre`. -/
theorem diagLegendre_def {d : ℕ} (J_α : (Fin d → ℝ) → ℝ) (η : Fin d → ℝ) :
    diagLegendre J_α η = ⨆ ξ : Fin d → ℝ, ((∑ k : Fin d, η k * ξ k) - J_α ξ) :=
  rfl

private theorem iSup_linear_sub_eq_of_convexOn_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (L : E →L[ℝ] ℝ) {x₀ : E} (hL : HasFDerivAt f L x₀) :
    (⨆ x : E, (L x - f x)) = L x₀ - f x₀ := by
  have hub : ∀ x : E, L x - f x ≤ L x₀ - f x₀ := by
    intro x
    set v : E := x - x₀
    have hg : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • v)) (L v) 0 :=
      hL.comp_hasDerivAt_of_eq 0 hg (by simp)
    have htendsto : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t • v) - f x₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (L v)) := by
      simpa using hcomp.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x₀ + t • v) - f x₀) ≤ f x - f x₀ := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hcomb : x₀ + t • v = (1 - t) • x₀ + t • x := by
        simp only [v]
        module
      have hconv := hf.2 (Set.mem_univ x₀) (Set.mem_univ x)
        (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, ← hcomb] at hconv
      have hdiff : f (x₀ + t • v) - f x₀ ≤ t * (f x - f x₀) := by linarith
      calc
        t⁻¹ * (f (x₀ + t • v) - f x₀) ≤ t⁻¹ * (t * (f x - f x₀)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
        _ = f x - f x₀ := inv_mul_cancel_left₀ ht.1.ne' _
    have hLv : L v ≤ f x - f x₀ := le_of_tendsto htendsto hev
    have hsub : L x - L x₀ = L v := by
      simp only [v, map_sub]
    linarith
  refine le_antisymm (ciSup_le hub) ?_
  exact le_ciSup ⟨L x₀ - f x₀, Set.forall_mem_range.mpr hub⟩ x₀

private def diagCLM {d : ℕ} :
    (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ({ toFun := Matrix.diagonal
     map_add' := fun ξ η ↦ (Matrix.diagonal_add ξ η).symm
     map_smul' := fun c ξ ↦ by
       ext i j
       simp [Matrix.diagonal_apply] } :
    (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ).toContinuousLinearMap

private theorem diagCLM_apply {d : ℕ} (ξ : Fin d → ℝ) :
    diagCLM ξ = Matrix.diagonal ξ :=
  rfl

private theorem trace_diagonal_mul_single {d : ℕ} (η : Fin d → ℝ) (q r : Fin d) :
    Matrix.trace (Matrix.diagonal η * Matrix.single q r 1) =
      if q = r then η q else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.single_apply]
  split_ifs with hqr
  · subst hqr
    rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hkq
      simp [Ne.symm hkq]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))
  · apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro x _
    by_cases hqx : q = x
    · subst hqx
      by_cases hrk : r = k
      · subst hrk
        simp [Ne.symm hqr]
      · simp [hrk]
    · simp [hqx]

/-- Global convex Legendre shift theorem (`\ref{5-4}`, `\ref{5-5}`): under convexity of `J_X` and
`J_A` and existence of diagonal saddle points `\ref{xi-s}`, the diagonal GLE `w_\xi(\eta)`
equals `w_\alpha(\eta + \eta_0) - C` (and `w_\alpha(\eta + \eta_0) - w_\alpha(\eta_0)` under the
normalization `w_\xi(0) = 0`), and the Lyapunov exponents satisfy `\lambda_k = \partial_{\eta_k}
w_\alpha(\eta_0)`. -/
theorem isotropic_gle_eq_diag_cgf_shift {d : ℕ}
    (J_X J_A δJ : Matrix (Fin d) (Fin d) ℝ → ℝ) (C : ℝ)
    (hJX_conv : ConvexOn ℝ Set.univ J_X)
    (hJA_conv : ConvexOn ℝ Set.univ J_A)
    (hdecomp : ∀ X, J_X X =
      -Matrix.trace (jacobianShiftMatrix d * X) + J_A X + δJ X + C)
    (hJA_inv : IsOrthogonalConjugationInvariant J_A)
    (hδJ : IsCommutatorRemainder δJ)
    (hJA_diff : ∀ ξ : Fin d → ℝ, DifferentiableAt ℝ J_A (Matrix.diagonal ξ))
    (hδJ_diff : ∀ ξ : Fin d → ℝ, DifferentiableAt ℝ δJ (Matrix.diagonal ξ))
    (hsaddle : ∀ η : Fin d → ℝ, ∃ ξ_s : Fin d → ℝ, ∀ q : Fin d,
      fderiv ℝ J_A (Matrix.diagonal ξ_s) (Matrix.single q q 1) -
        jacobianShiftMatrix d q q = η q) :
    let w_X := matrixLegendre J_X
    let w_ξ := fun η : Fin d → ℝ ↦ w_X (Matrix.diagonal η)
    let w_α := diagLegendre fun ξ : Fin d → ℝ ↦ J_A (Matrix.diagonal ξ)
    (∀ η : Fin d → ℝ,
      w_ξ η = w_α (fun k ↦ η k + jacobianShiftMatrix d k k) - C) ∧
    (w_ξ 0 = 0 →
      C = w_α (fun k ↦ jacobianShiftMatrix d k k) ∧
        ∀ η : Fin d → ℝ,
          w_ξ η = w_α (fun k ↦ η k + jacobianShiftMatrix d k k) -
            w_α (fun k ↦ jacobianShiftMatrix d k k)) ∧
    (∀ k : Fin d,
      deriv (fun t : ℝ ↦ w_ξ (Function.update 0 k t)) 0 =
        deriv (fun t : ℝ ↦ w_α (Function.update (fun j ↦ jacobianShiftMatrix d j j) k
          (jacobianShiftMatrix d k k + t))) 0) := by
  intro w_X w_ξ w_α
  have hshift : ∀ η : Fin d → ℝ,
      w_ξ η = w_α (fun k ↦ η k + jacobianShiftMatrix d k k) - C := by
    intro η
    obtain ⟨ξ_s, hξ_s⟩ := hsaddle η
    have hstat := diagonal_saddle_stationarity J_X J_A δJ C hdecomp hJA_inv hδJ
      ξ_s η (hJA_diff ξ_s) (hδJ_diff ξ_s) hξ_s
    let L_X : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.comp
        (LinearMap.mulLeft ℝ (Matrix.diagonal η)).toContinuousLinearMap
    have hLX_apply : ∀ X, L_X X = Matrix.trace (Matrix.diagonal η * X) := fun _ ↦ rfl
    let linShift : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      -(Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.comp
        (LinearMap.mulLeft ℝ (jacobianShiftMatrix d)).toContinuousLinearMap
    have hJX_fun : J_X = fun X ↦ linShift X + J_A X + δJ X + C := by
      ext X
      rw [hdecomp X]
      simp only [linShift, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
        LinearMap.mulLeft_apply]
    have hJX_diff : DifferentiableAt ℝ J_X (Matrix.diagonal ξ_s) := by
      rw [hJX_fun]
      exact ((linShift.differentiableAt.add (hJA_diff ξ_s)).add (hδJ_diff ξ_s)).add_const C
    have hfderiv_eq : fderiv ℝ J_X (Matrix.diagonal ξ_s) = L_X := by
      ext H
      have hsingle : ∀ x y : Fin d,
          Matrix.single x y (H x y) = H x y • Matrix.single x y 1 := by
        intro x y
        ext a b
        simp [Matrix.single_apply]
      have h1 : fderiv ℝ J_X (Matrix.diagonal ξ_s) H =
          ∑ x : Fin d, ∑ y : Fin d, H x y * (if x = y then η x else 0) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single H]
        simp only [hsingle, map_sum, map_smul, smul_eq_mul, hstat.1]
      have h2 : L_X H = ∑ x : Fin d, ∑ y : Fin d, H x y * (if x = y then η x else 0) := by
        have hH : L_X H = L_X (∑ x : Fin d, ∑ y : Fin d, H x y • Matrix.single x y 1) := by
          congr 1
          calc
            H = ∑ x : Fin d, ∑ y : Fin d, Matrix.single x y (H x y) :=
              Matrix.matrix_eq_sum_single H
            _ = ∑ x : Fin d, ∑ y : Fin d, H x y • Matrix.single x y 1 := by
              simp only [hsingle]
        rw [hH]
        simp only [L_X, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply, map_sum, map_smul,
          smul_eq_mul, trace_diagonal_mul_single]
      rw [h1, h2]
    have hHasFDeriv_X : HasFDerivAt J_X L_X (Matrix.diagonal ξ_s) := by
      rw [← hfderiv_eq]
      exact hJX_diff.hasFDerivAt
    have hwξ_eq : w_ξ η =
        Matrix.trace (Matrix.diagonal η * Matrix.diagonal ξ_s) - J_X (Matrix.diagonal ξ_s) := by
      change (⨆ X : Matrix (Fin d) (Fin d) ℝ, L_X X - J_X X) =
        L_X (Matrix.diagonal ξ_s) - J_X (Matrix.diagonal ξ_s)
      exact iSup_linear_sub_eq_of_convexOn_hasFDerivAt hJX_conv L_X hHasFDeriv_X
    let J_α : (Fin d → ℝ) → ℝ := fun ξ ↦ J_A (Matrix.diagonal ξ)
    have hJα_conv : ConvexOn ℝ Set.univ J_α := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin : Matrix.diagonal (a • x + b • y) =
          a • Matrix.diagonal x + b • Matrix.diagonal y := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      simpa only [J_α, hlin] using hJA_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    let L_α : (Fin d → ℝ) →L[ℝ] ℝ :=
      (fderiv ℝ J_A (Matrix.diagonal ξ_s)).comp diagCLM
    have hLα_apply : ∀ v : Fin d → ℝ,
        L_α v = ∑ q : Fin d, (η q + jacobianShiftMatrix d q q) * v q := by
      intro v
      have hdiag_sum : Matrix.diagonal v = ∑ q : Fin d, v q • Matrix.single q q 1 := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.single_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp
          · intro q _ hqi
            simp [hqi]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        · simp only [hij, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro q _
          by_cases hqi : q = i
          · subst hqi
            simp [hij]
          · simp [hqi]
      simp only [L_α, ContinuousLinearMap.comp_apply, diagCLM_apply]
      rw [hdiag_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hq := hξ_s q
      calc
        v q * (fderiv ℝ J_A (Matrix.diagonal ξ_s)) (Matrix.single q q 1) =
            v q * (η q + jacobianShiftMatrix d q q) := by
          congr 1
          linarith
        _ = (η q + jacobianShiftMatrix d q q) * v q := mul_comm _ _
    have hHasFDeriv_α : HasFDerivAt J_α L_α ξ_s :=
      HasFDerivAt.comp (𝕜 := ℝ) (g := J_A) (f := diagCLM) ξ_s
        (hJA_diff ξ_s).hasFDerivAt diagCLM.hasFDerivAt
    have hwα_eq : w_α (fun k ↦ η k + jacobianShiftMatrix d k k) =
        (∑ q : Fin d, (η q + jacobianShiftMatrix d q q) * ξ_s q) - J_A (Matrix.diagonal ξ_s) := by
      simp only [w_α, diagLegendre_def, ← hLα_apply]
      exact iSup_linear_sub_eq_of_convexOn_hasFDerivAt hJα_conv L_α hHasFDeriv_α
    rw [hwξ_eq, hstat.2, hwα_eq]
  refine ⟨hshift, ?_, ?_⟩
  · intro h0
    have hC : C = w_α (fun k ↦ jacobianShiftMatrix d k k) := by
      have h0' := hshift 0
      simp only [Pi.zero_apply, zero_add] at h0'
      linarith
    refine ⟨hC, fun η ↦ ?_⟩
    rw [hshift η, hC]
  · intro k
    have hfun : (fun t : ℝ ↦ w_ξ (Function.update 0 k t)) =
        fun t : ℝ ↦ w_α (Function.update (fun j ↦ jacobianShiftMatrix d j j) k
          (jacobianShiftMatrix d k k + t)) - C := by
      ext t
      rw [hshift (Function.update 0 k t)]
      congr 2
      ext j
      simp only [Function.update_apply, Pi.zero_apply]
      split_ifs with hjk
      · subst hjk
        ring
      · ring
    rw [hfun, deriv_sub_const]

end DiagonalSaddlePoint

/-! ### 3. Gaussian Isotropic Specialization & Erratum `\ref{5-15}` -/

section GaussianIsotropic

/-- Generalized Lyapunov exponent for an isotropic Gaussian matrix process
`w_\xi(\eta) = w_\alpha(\eta + \eta_0) - w_\alpha(\eta_0)` (`\ref{5-14}`). -/
@[expose] def gaussianIsotropicGLE {d : ℕ} (a b c : ℝ) (η : Fin d → ℝ) : ℝ :=
  gaussianDiagCGF a b c (fun k ↦ η k + jacobianShiftMatrix d k k) -
    gaussianDiagCGF a b c (fun k ↦ jacobianShiftMatrix d k k)

/-- Unfolding lemma for `gaussianIsotropicGLE`. -/
theorem gaussianIsotropicGLE_def {d : ℕ} (a b c : ℝ) (η : Fin d → ℝ) :
    gaussianIsotropicGLE a b c η =
      gaussianDiagCGF a b c (fun k ↦ η k + jacobianShiftMatrix d k k) -
        gaussianDiagCGF a b c (fun k ↦ jacobianShiftMatrix d k k) :=
  rfl

/-- Exact closed-form Gaussian isotropic GLE (`\ref{5-14}`, line 662):
`w_\xi(\eta) = (b + c) \sum_k ((d + 1)/2 - (k + 1)) \eta_k + \frac{1}{2} \sum_{k,p}
((b + c)\delta_{kp} - a) \eta_k \eta_p`. -/
theorem gaussianIsotropicGLE_eq {d : ℕ} (a b c : ℝ) (η : Fin d → ℝ) :
    gaussianIsotropicGLE a b c η =
      (b + c) * ∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * η k +
        (1 / 2) * ∑ k : Fin d, ∑ p : Fin d, ((if k = p then b + c else 0) - a) * η k * η p := by
  have htrace : ∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, jacobianShiftMatrix_apply] using
      trace_jacobianShiftMatrix_eq_zero d
  have hsum_shift : ∑ k : Fin d, (η k + jacobianShiftMatrix d k k) = ∑ k : Fin d, η k := by
    simp only [jacobianShiftMatrix_apply, ↓reduceIte]
    rw [Finset.sum_add_distrib, htrace, add_zero]
  have hdouble :
      ∑ k : Fin d, ∑ p : Fin d, ((if k = p then b + c else 0) - a) * η k * η p =
        (b + c) * (∑ k : Fin d, η k ^ 2) - a * (∑ k : Fin d, η k) ^ 2 := by
    have hsplit : ∀ k p : Fin d,
        ((if k = p then b + c else 0) - a) * η k * η p =
          (if k = p then (b + c) * η k ^ 2 else 0) - a * (η k * η p) := by
      intro k p
      split_ifs with hkp
      · subst hkp
        ring
      · ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [gaussianIsotropicGLE_def, gaussianDiagCGF_def, gaussianDiagCGF_def, hsum_shift, hdouble]
  simp only [jacobianShiftMatrix_apply, ↓reduceIte]
  have hsq : ∑ k : Fin d, (η k + (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1))) ^ 2 =
      (∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) ^ 2) +
        2 * (∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * η k) +
        ∑ k : Fin d, η k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, htrace]
  linarith

/-- Exact Lyapunov exponent spectrum of the Gaussian isotropic process (repaired `\ref{5-15}`):
`\lambda_k = \frac{b + c}{2}(d + 1 - 2(k + 1))` in 0-indexed coordinates `k : Fin d`. -/
theorem gaussianIsotropicLyapunov_eq {d : ℕ} (a b c : ℝ) (k : Fin d) :
    deriv (fun t : ℝ ↦ gaussianIsotropicGLE a b c (Function.update (0 : Fin d → ℝ) k t)) 0 =
      ((b + c) / 2) * ((d : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)) := by
  have hquad :
      (fun t : ℝ ↦ gaussianIsotropicGLE a b c (Function.update (0 : Fin d → ℝ) k t)) =
      fun t : ℝ ↦
        ((b + c) / 2) * ((d : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)) * t +
          (1 / 2) * ((b + c) - a) * t ^ 2 := by
    ext t
    rw [gaussianIsotropicGLE_eq]
    have hsum1 : ∑ j : Fin d,
        (((d : ℝ) + 1) / 2 - ((j.1 : ℝ) + 1)) * Function.update (0 : Fin d → ℝ) k t j =
        (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * t := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have hsum2 : ∑ j : Fin d, ∑ p : Fin d,
        ((if j = p then b + c else 0) - a) *
          Function.update (0 : Fin d → ℝ) k t j * Function.update (0 : Fin d → ℝ) k t p =
          ((b + c) - a) * t ^ 2 := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp only [Function.update_self, ↓reduceIte]
          ring
        · intro p _ hpk
          simp [hpk]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    rw [hsum1, hsum2]
    ring
  rw [hquad]
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ ((b + c) / 2) * ((d : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)) * t)
      (((b + c) / 2) * ((d : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1))) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul
      (((b + c) / 2) * ((d : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)))
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * ((b + c) - a) * t ^ 2) 0 0 := by
    have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * ((b + c) - a))
    simpa using hp
  have hd := hd1.add hd2
  rw [add_zero] at hd
  exact hd.deriv

/-- Counterexample disproving `\ref{5-15}` (`main.tex` line 665): for `d = 2`, 1-based index
`k = 1` (`⟨0, by decide⟩`), `a = 0`, `b = 1`, `c = 0`, the true Lyapunov exponent is `1 / 2`,
whereas `(b + c) * (d + 1 - 2 * k)` evaluates to `1 ≠ 1 / 2`. -/
theorem errata_5_15_counterexample :
    let k : Fin 2 := ⟨0, by decide⟩
    deriv (fun t : ℝ ↦ gaussianIsotropicGLE (d := 2) 0 1 0 (Function.update 0 k t)) 0 = 1 / 2 ∧
      ((1 : ℝ) + 0) * ((2 : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)) = 1 ∧
      deriv (fun t : ℝ ↦ gaussianIsotropicGLE (d := 2) 0 1 0 (Function.update 0 k t)) 0 ≠
        ((1 : ℝ) + 0) * ((2 : ℝ) + 1 - 2 * ((k.1 : ℝ) + 1)) := by
  dsimp only
  rw [gaussianIsotropicLyapunov_eq]
  norm_num

/-- Traceless covariance constraint (`main.tex` line 671): for `1 ≤ d`, the trace variance
`\sum_{k,p} K_{(kk)(pp)}` vanishes if and only if `b + c - a d = 0`. -/
theorem traceless_isotropicCov4_iff {d : ℕ} (hd : 1 ≤ d) (a b c : ℝ) :
    (∑ k : Fin d, ∑ p : Fin d, isotropicCov4 a b c k k p p = 0) ↔
      b + c - a * (d : ℝ) = 0 := by
  have hsum : ∑ k : Fin d, ∑ p : Fin d, isotropicCov4 a b c k k p p =
      (d : ℝ) * (b + c - a * (d : ℝ)) := by
    simp only [isotropicCov4_diag, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hd_ne, fun h ↦ Or.inr h⟩

/-- Traceless specialization of the Gaussian isotropic GLE (`main.tex` lines 670–672, `\ref{5-14}`):
when `b + c - a d = 0`,
`w_\xi(\eta) = a d \sum_k ((d+1)/2 - (k+1)) \eta_k`
`+ \frac{1}{2} a \sum_{k,p} (d \delta_{kp} - 1) \eta_k \eta_p`. -/
theorem gaussianIsotropicGLE_of_traceless {d : ℕ} (a b c : ℝ)
    (hbc : b + c - a * (d : ℝ) = 0) (η : Fin d → ℝ) :
    gaussianIsotropicGLE a b c η =
      a * (d : ℝ) * ∑ k : Fin d, (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) * η k +
        (1 / 2) * a * ∑ k : Fin d, ∑ p : Fin d,
          ((if k = p then (d : ℝ) else 0) - 1) * η k * η p := by
  have hbc' : b + c = a * (d : ℝ) := sub_eq_zero.mp hbc
  rw [gaussianIsotropicGLE_eq, hbc']
  congr 1
  have hterm : ∑ k : Fin d, ∑ p : Fin d, ((if k = p then a * (d : ℝ) else 0) - a) * η k * η p =
      a * ∑ k : Fin d, ∑ p : Fin d, ((if k = p then (d : ℝ) else 0) - 1) * η k * η p := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  rw [hterm]
  ring

/-- Traceless specialization of the Gaussian isotropic Lyapunov exponents (`main.tex`
lines 670–672, `\ref{5-14}`): when `b + c - a d = 0`,
`\lambda_k = a d ((d + 1)/2 - (k + 1))`. -/
theorem gaussianIsotropicLyapunov_of_traceless {d : ℕ} (a b c : ℝ)
    (hbc : b + c - a * (d : ℝ) = 0) (k : Fin d) :
    deriv (fun t : ℝ ↦ gaussianIsotropicGLE a b c (Function.update 0 k t)) 0 =
      a * (d : ℝ) * (((d : ℝ) + 1) / 2 - ((k.1 : ℝ) + 1)) := by
  have hbc' : b + c = a * (d : ℝ) := sub_eq_zero.mp hbc
  rw [gaussianIsotropicLyapunov_eq, hbc']
  ring

end GaussianIsotropic

/-! ### 4. Effective $\delta$-Process Scale Invariance -/

section EffectiveDeltaProcess

/-- Scale invariance of integrated connected correlations (`\ref{last-formula}`, lines 708–718):
for every `0 < ε` and `W : (Fin m → ℝ) → ℝ`, the rescaled integral
`∫ τ, (ε^m)⁻¹ * W(τ / ε)` equals `∫ u, W(u)`. -/
theorem rescaledCumulant_integral_eq {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (W : (Fin m → ℝ) → ℝ) :
    ∫ τ : Fin m → ℝ, (ε ^ m)⁻¹ * W (fun i ↦ τ i / ε) = ∫ u : Fin m → ℝ, W u := by
  have hscale : (fun τ : Fin m → ℝ ↦ W (fun i ↦ τ i / ε)) = fun τ ↦ W (ε⁻¹ • τ) := by
    ext τ
    congr 1
    ext i
    simp [div_eq_inv_mul]
  rw [integral_const_mul, hscale,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin m → ℝ)))
      W ε⁻¹ (hR := inv_nonneg.mpr hε.le)]
  simp only [Module.finrank_fin_fun, inv_pow, inv_inv, smul_eq_mul]
  exact inv_mul_cancel_left₀ (pow_ne_zero m hε.ne') _

/-- Integrability is preserved under the connected-correlation time rescaling `τ ↦ τ / ε`
for `0 < ε`. -/
theorem integrable_rescaledCumulant_iff {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (W : (Fin m → ℝ) → ℝ) :
    Integrable (fun τ : Fin m → ℝ ↦ (ε ^ m)⁻¹ * W (fun i ↦ τ i / ε)) ↔ Integrable W := by
  have hscale : (fun τ : Fin m → ℝ ↦ W (fun i ↦ τ i / ε)) = fun τ ↦ W (ε⁻¹ • τ) := by
    ext τ
    congr 1
    ext i
    simp [div_eq_inv_mul]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero m hε.ne'))),
    hscale]
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')).toMeasurableEquiv
  have he_fun : (e : (Fin m → ℝ) → (Fin m → ℝ)) = fun x ↦ ε⁻¹ • x := rfl
  change Integrable (W ∘ e) ↔ Integrable W
  rw [← e.measurableEmbedding.integrable_map_iff]
  have hmap : Measure.map e volume =
      ENNReal.ofReal |((ε⁻¹) ^ Module.finrank ℝ (Fin m → ℝ))⁻¹| • volume := by
    rw [he_fun]
    exact Measure.map_addHaar_smul (μ := (volume : Measure (Fin m → ℝ))) (inv_ne_zero hε.ne')
  rw [hmap]
  have hfin : ENNReal.ofReal |((ε⁻¹) ^ Module.finrank ℝ (Fin m → ℝ))⁻¹| ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hne : ENNReal.ofReal |((ε⁻¹) ^ Module.finrank ℝ (Fin m → ℝ))⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hε.ne')))
  exact integrable_smul_measure hne hfin

end EffectiveDeltaProcess

end Papers.arxiv_2203_00478
