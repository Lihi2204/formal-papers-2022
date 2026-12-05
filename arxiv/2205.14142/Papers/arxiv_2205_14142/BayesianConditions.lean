module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.Normal

/-!
# Bayesian Optimality Conditions (Lemmas A.1, B.1, and B.2)

This module formalizes Appendix A (`lem:uniq_bayes_ad`), Lemma B.1 (`lem:optimal_for_Bayes`),
the Lyapunov/anticommutator uniqueness theorem, and Lemma B.2 (`lem:bayesian_conditions`) of
*Only Classical Parameterised States have Optimal Measurements under Least Squares Loss*
(`arXiv:2205.14142`).

## Main definitions

* `IsFineGrainingOfEigenproj`: POVM fine-graining of an operator eigenprojection.
* `AreSimultaneouslyDiag`: simultaneous unitary diagonalisability of two Hermitian matrices.

## Main results

* `uniqueBayesEstimator_isAdmissible` (Lemma A.1 / `lem:uniq_bayes_ad`).
* `optimalMeasurement_isBayes` (Lemma B.1 / `lem:optimal_for_Bayes`).
* `existsUnique_hermitian_anticommutator_eq`: unique Hermitian solution to `{X, R} = 2 S`.
* `isBayesPair_iff_spectral_and_anticommutator` and
  `isBayesMeasurement_iff_spectral_and_anticommutator` (Lemma B.2 / `lem:bayesian_conditions`).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Lemma A.1 (`lem:uniq_bayes_ad`) and Lemma B.1 (`lem:optimal_for_Bayes`) -/

/-- **Lemma A.1 (`lem:uniq_bayes_ad`)**: a unique Bayes estimator `estB` for a prior `μ` supported
on `Θ` (`μ Θᶜ = 0`) is admissible. -/
theorem uniqueBayesEstimator_isAdmissible {E A : Type*} [MeasurableSpace E] [Fintype A]
    {p : E → A → ℝ} {Θ : Set E} {L : E → E → ℝ} {μ : Measure E}
    (hμΘ : μ Θᶜ = 0)
    {estB : A → E} (huniq : IsUniqueBayesEstimator p Θ L μ estB)
    (hint : ∀ est : A → E, (∀ a, est a ∈ Θ) → Integrable (classicalRisk p L est) μ) :
    IsAdmissibleEstimator p Θ L estB := by
  refine ⟨huniq.1.1, fun est hest hdom => ?_⟩
  have hae : ∀ᵐ θ ∂μ, classicalRisk p L est θ ≤ classicalRisk p L estB θ := by
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    exact hdom.1 θ hθ
  have hle : classicalBayesRisk p L μ est ≤ classicalBayesRisk p L μ estB :=
    integral_mono_ae (hint est hest) (hint estB huniq.1.1) hae
  have heq : est = estB := huniq.2 est hest hle
  obtain ⟨θ₀, _, hlt⟩ := hdom.2
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Lemma B.1 (`lem:optimal_for_Bayes`)**: if `M` is an optimal measurement for `ρ` on `Θ`, then
`M` is a Bayes measurement for any prior `μ` supported on `Θ` (`μ Θᶜ = 0`) that admits a Bayes
pair. -/
theorem optimalMeasurement_isBayes {E A B ι : Type*} [MeasurableSpace E]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {μ : Measure E}
    (hμΘ : μ Θᶜ = 0)
    {M : POVM A ι} (hM : IsOptimalMeasurement ρ Θ L M)
    {F : POVM B ι} {estF : B → E} (hF : IsBayesPair ρ Θ L μ F estF)
    (hintM : ∀ est : A → E, (∀ a, est a ∈ Θ) → Integrable (quantumRisk ρ L M est) μ)
    (hintF : Integrable (quantumRisk ρ L F estF) μ) :
    IsBayesMeasurement ρ Θ L μ M := by
  obtain ⟨estM, hM_mem, hle⟩ := hM.atLeastAsGood F estF hF.1
  refine ⟨estM, hM_mem, fun n G estG hG => ?_⟩
  have hae : ∀ᵐ θ ∂μ, quantumRisk ρ L M estM θ ≤ quantumRisk ρ L F estF θ := by
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    exact hle θ hθ
  have hle_bayes : quantumBayesRisk ρ L μ M estM ≤ quantumBayesRisk ρ L μ F estF :=
    integral_mono_ae (hintM estM hM_mem) hintF hae
  exact hle_bayes.trans (hF.2 n G estG hG)

/-! ### Lyapunov / anticommutator equation and simultaneous diagonalization helpers -/

/-- A POVM `F` is a fine-graining of the eigenspace projective measurement of a Hermitian operator
`Λ` with outcome labels `est : A → ℝ` if `Λ * F_a = est(a) • F_a` for every outcome `a`
(condition (i) of Lemma B.2 / `lem:bayesian_conditions`). -/
@[expose] def IsFineGrainingOfEigenproj {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (Λ : Matrix ι ι ℂ) : Prop :=
  ∃ est : A → ℝ, ∀ a, Λ * F.effect a = (est a : ℂ) • F.effect a

/-- Two Hermitian matrices `Γ, Γ'` are simultaneously unitarily diagonalisable over `ℂ`. -/
@[expose] def AreSimultaneouslyDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ Γ' : Matrix ι ι ℂ) : Prop :=
  ∃ U ∈ unitaryGroup ι ℂ, ∃ d d' : ι → ℝ,
    Uᴴ * Γ * U = diagonal (fun i => (d i : ℂ)) ∧
    Uᴴ * Γ' * U = diagonal (fun i => (d' i : ℂ))

theorem isStarNormal_of_isHermitian {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : IsStarNormal A := by
  refine ⟨?_⟩
  change Commute Aᴴ A
  rw [hA.eq]

/-- Any two commuting Hermitian matrices are simultaneously unitarily diagonalisable. -/
theorem areSimultaneouslyDiag_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ Γ' : Matrix ι ι ℂ} (hΓ : Γ.IsHermitian) (hΓ' : Γ'.IsHermitian) (hcomm : Commute Γ Γ') :
    AreSimultaneouslyDiag Γ Γ' := by
  let fam : Bool → Matrix ι ι ℂ := fun b => bif b then Γ' else Γ
  have hnorm : ∀ b, IsStarNormal (fam b) := fun b => by
    cases b
    · exact isStarNormal_of_isHermitian hΓ
    · exact isStarNormal_of_isHermitian hΓ'
  have hpair : Pairwise fun b₁ b₂ => Commute (fam b₁) (fam b₂) := fun b₁ b₂ hne => by
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hcomm
    · exact hcomm.symm
    · exact absurd rfl hne
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal fam hnorm hpair
  have hreal : ∀ (b : Bool) (hH : (fam b).IsHermitian) (i : ι), ((d b i).re : ℂ) = d b i := by
    intro b hH i
    have hdiagH : (diagonal (d b)).IsHermitian := by
      rw [← hd b]
      change (Uᴴ * fam b * U).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
    have hii := congrFun (congrFun hdiagH.eq i) i
    simp only [Matrix.conjTranspose_apply, diagonal_apply_eq, Complex.star_def] at hii
    exact Complex.conj_eq_iff_re.mp hii
  refine ⟨U, hU, fun i => (d false i).re, fun i => (d true i).re, ?_, ?_⟩
  · have h0 := hd false
    change Uᴴ * Γ * U = diagonal (d false) at h0
    rw [h0]
    congr 1; ext i; exact (hreal false hΓ i).symm
  · have h1 := hd true
    change Uᴴ * Γ' * U = diagonal (d true) at h1
    rw [h1]
    congr 1; ext i; exact (hreal true hΓ' i).symm

/-- Existence and uniqueness of a Hermitian solution `X` to the anticommutator equation
`{X, R} = 2 S` for positive definite `R` and Hermitian `S`. -/
theorem existsUnique_hermitian_anticommutator_eq {ι : Type*} [Fintype ι]
    {R S : Matrix ι ι ℂ} (hR : R.PosDef) (hS : S.IsHermitian) :
    ∃! X : Matrix ι ι ℂ, X.IsHermitian ∧ anticommutator X R = (2 : ℂ) • S := by
  classical
  have hHR : R.IsHermitian := hR.isHermitian
  let U : Matrix ι ι ℂ := hHR.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hHR.eigenvectorUnitary.prop
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  let r : ι → ℝ := hHR.eigenvalues
  have hr_pos : ∀ i, 0 < r i := fun i => hR.eigenvalues_pos i
  have hR_diag : Uᴴ * R * U = diagonal (fun i => (r i : ℂ)) := by
    simpa [U, r, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hHR.conjStarAlgAut_star_eigenvectorUnitary
  let S' : Matrix ι ι ℂ := Uᴴ * S * U
  have hS' : S'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.eq, ← Matrix.mul_assoc]
  let X' : Matrix ι ι ℂ := Matrix.of fun i j => ((2 / (r i + r j) : ℝ) : ℂ) * S' i j
  have hX'_H : X'.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, X', Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hSji : star (S' j i) = S' i j := congrFun (congrFun hS'.eq i) j
    rw [← Complex.star_def, hSji, add_comm (r j) (r i), mul_comm]
  have hX'_eq : anticommutator X' (diagonal (fun i => (r i : ℂ))) = (2 : ℂ) • S' := by
    ext i j
    simp only [anticommutator_eq_add, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      X', Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum_ne : (r i + r j : ℝ) ≠ 0 := (add_pos (hr_pos i) (hr_pos j)).ne'
    have hsum_neC : ((r i : ℂ) + (r j : ℂ)) ≠ 0 := by exact_mod_cast hsum_ne
    push_cast
    field_simp [hsum_neC]
    ring
  let X : Matrix ι ι ℂ := U * X' * Uᴴ
  have hX_H : X.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX'_H.eq, ← Matrix.mul_assoc]
  have hX_eq : anticommutator X R = (2 : ℂ) • S := by
    have hR_eq : R = U * diagonal (fun i => (r i : ℂ)) * Uᴴ := by
      calc R = (U * Uᴴ) * R * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * R * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (r i : ℂ)) * Uᴴ := by rw [hR_diag]
    have hS_eq : S = U * S' * Uᴴ := by
      calc S = (U * Uᴴ) * S * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U * S' * Uᴴ := by simp only [S', Matrix.mul_assoc]
    rw [hR_eq, hS_eq]
    calc
      anticommutator (U * X' * Uᴴ) (U * diagonal (fun i => (r i : ℂ)) * Uᴴ)
          = U * anticommutator X' (diagonal (fun i => (r i : ℂ))) * Uᴴ := by
              simp only [anticommutator_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              congr 1
              · rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
              · rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      _ = U * ((2 : ℂ) • S') * Uᴴ := by rw [hX'_eq]
      _ = (2 : ℂ) • (U * S' * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨X, ⟨hX_H, hX_eq⟩, fun Y ⟨_, hY_eq⟩ => ?_⟩
  let Y' : Matrix ι ι ℂ := Uᴴ * Y * U
  have hY'_eq : anticommutator Y' (diagonal (fun i => (r i : ℂ))) = (2 : ℂ) • S' := by
    calc
      anticommutator Y' (diagonal (fun i => (r i : ℂ)))
          = Uᴴ * anticommutator Y R * U := by
              rw [← hR_diag]
              simp only [anticommutator_eq_add, Y', Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_assoc]
              congr 1
              · rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
              · rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
      _ = Uᴴ * ((2 : ℂ) • S) * U := by rw [hY_eq]
      _ = (2 : ℂ) • S' := by simp only [S', Matrix.mul_smul, Matrix.smul_mul]
  have hY'X' : Y' = X' := by
    ext i j
    have hij := congrFun (congrFun hY'_eq i) j
    simp only [anticommutator_eq_add, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, X', Matrix.of_apply] at hij ⊢
    have hsum_ne : (r i + r j : ℝ) ≠ 0 := (add_pos (hr_pos i) (hr_pos j)).ne'
    have hsum_neC : ((r i : ℂ) + (r j : ℂ)) ≠ 0 := by exact_mod_cast hsum_ne
    have hfac : ((r i : ℂ) + (r j : ℂ)) * Y' i j = 2 * S' i j := by linear_combination hij
    push_cast
    field_simp [hsum_neC]
    linear_combination hfac
  calc Y = (U * Uᴴ) * Y * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = U * Y' * Uᴴ := by simp only [Y', Matrix.mul_assoc]
    _ = U * X' * Uᴴ := by rw [hY'X']

private theorem sum_norm_sq_eq_trace_conjTranspose_mul {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem trace_conjTranspose_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace = (Aᴴ * A).trace := by
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  calc
    ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace
        = (Uᴴ * Aᴴ * (U * Uᴴ) * A * U).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
    _ = (Uᴴ * Aᴴ * A * U).trace := by rw [hUU, Matrix.mul_one]
    _ = (Aᴴ * A * (U * Uᴴ)).trace := by
            rw [show Uᴴ * Aᴴ * A * U = Uᴴ * (Aᴴ * A * U) by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hUU, Matrix.mul_one]

/-- Frobenius-norm bound for the Lyapunov equation `{X, R} = 2 S`: if all eigenvalues of `R` are
at least `lam > 0`, then `∑ i, ∑ j, ‖X i j‖² ≤ lam⁻² * ∑ i, ∑ j, ‖S i j‖²`. -/
theorem sum_norm_sq_le_of_anticommutator_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X R S : Matrix ι ι ℂ} (hR : R.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ i, lam ≤ hR.isHermitian.eigenvalues i)
    (heq : anticommutator X R = (2 : ℂ) • S) :
    ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ lam⁻¹ ^ 2 * ∑ i, ∑ j, ‖S i j‖ ^ 2 := by
  have hHR := hR.isHermitian
  let U : Matrix ι ι ℂ := hHR.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hHR.eigenvectorUnitary.prop
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  let r : ι → ℝ := hHR.eigenvalues
  have hR_diag : Uᴴ * R * U = diagonal (fun i => (r i : ℂ)) := by
    simpa [U, r, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hHR.conjStarAlgAut_star_eigenvectorUnitary
  let X' := Uᴴ * X * U
  let S' := Uᴴ * S * U
  have heq' : anticommutator X' (diagonal (fun i => (r i : ℂ))) = (2 : ℂ) • S' := by
    calc
      anticommutator X' (diagonal (fun i => (r i : ℂ)))
          = Uᴴ * anticommutator X R * U := by
              rw [← hR_diag]
              simp only [anticommutator_eq_add, X', Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_assoc]
              congr 1
              · rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
              · rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
      _ = Uᴴ * ((2 : ℂ) • S) * U := by rw [heq]
      _ = (2 : ℂ) • S' := by simp only [S', Matrix.mul_smul, Matrix.smul_mul]
  rw [sum_norm_sq_eq_trace_conjTranspose_mul X, sum_norm_sq_eq_trace_conjTranspose_mul S,
    ← trace_conjTranspose_mul_unitary hU X, ← trace_conjTranspose_mul_unitary hU S,
    ← sum_norm_sq_eq_trace_conjTranspose_mul X', ← sum_norm_sq_eq_trace_conjTranspose_mul S']
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := congrFun (congrFun heq' i) j
  simp only [anticommutator_eq_add, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul] at hij
  have hfac : ((r i + r j : ℝ) : ℂ) * X' i j = 2 * S' i j := by
    push_cast; linear_combination hij
  have hnorm := congrArg norm hfac
  have hsum_pos : 0 < r i + r j := by linarith [heig i, heig j]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le,
    Complex.norm_ofNat] at hnorm
  have h2lam : 2 * lam ≤ r i + r j := by linarith [heig i, heig j]
  have hle : ‖X' i j‖ ≤ lam⁻¹ * ‖S' i j‖ := by
    have h1 : 2 * lam * ‖X' i j‖ ≤ 2 * ‖S' i j‖ := by
      calc 2 * lam * ‖X' i j‖ ≤ (r i + r j) * ‖X' i j‖ :=
              mul_le_mul_of_nonneg_right h2lam (norm_nonneg _)
        _ = 2 * ‖S' i j‖ := hnorm
    have h2 : lam * ‖X' i j‖ ≤ ‖S' i j‖ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀' hlam]
    exact h2
  have hsq : ‖X' i j‖ ^ 2 ≤ (lam⁻¹ * ‖S' i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa [mul_pow] using hsq

/-! ### Lemma B.2 (`lem:bayesian_conditions`): Single-parameter least-squares Bayes criterion -/

private theorem integral_entry_trace_mul_re {ι : Type*} [Fintype ι]
    {μ : Measure ℝ} {A : Matrix ι ι ℂ} {f : ℝ → Matrix ι ι ℂ}
    (hint : ∀ i j, Integrable (fun θ => f θ i j) μ) :
    (A * Matrix.of (fun i j => ∫ θ, f θ i j ∂μ)).trace.re =
      ∫ θ, (A * f θ).trace.re ∂μ := by
  have hcomp : ∀ i j, Integrable (fun θ => A i j * f θ j i) μ := fun i j =>
    (hint j i).const_mul (A i j)
  have hinner : ∀ i, ∫ θ, (∑ j, A i j * f θ j i) ∂μ = ∑ j, A i j * ∫ θ, f θ j i ∂μ := by
    intro i
    rw [integral_finsetSum _ fun j _ => hcomp i j]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have htr : (A * Matrix.of (fun i j => ∫ θ, f θ i j ∂μ)).trace =
      ∫ θ, (A * f θ).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcomp i j]
    refine Finset.sum_congr rfl fun i _ => (hinner i).symm
  rw [htr]
  exact (Complex.reCLM.integral_comp_comm
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcomp i j)).symm

private theorem avgState_isHermitian {ι : Type*} [Fintype ι] {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ}
    {μ : Measure ℝ} (hμΘ : μ Θᶜ = 0)
    (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    (avgState ρ μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, avgState_apply]
  have hstar : star (∫ θ, ρ θ j i ∂μ) = ∫ θ, star (ρ θ j i) ∂μ := by
    simpa [Complex.star_def] using (integral_conj (f := fun θ => ρ θ j i) (μ := μ)).symm
  rw [hstar]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμΘ] with θ hθ
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (hρ θ hθ).posSemidef.isHermitian.eq i) j

theorem avgWeightedState_isHermitian {ι : Type*} [Fintype ι] {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ}
    {μ : Measure ℝ} (hμΘ : μ Θᶜ = 0)
    (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    (avgWeightedState ρ μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, avgWeightedState_apply]
  have hstar : star (∫ θ, (θ : ℂ) * ρ θ j i ∂μ) = ∫ θ, star ((θ : ℂ) * ρ θ j i) ∂μ := by
    simpa [Complex.star_def] using
      (integral_conj (f := fun θ => (θ : ℂ) * ρ θ j i) (μ := μ)).symm
  rw [hstar]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμΘ] with θ hθ
  have hH : star (ρ θ j i) = ρ θ i j := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hρ θ hθ).posSemidef.isHermitian.eq i) j
  rw [star_mul', hH, Complex.star_def, Complex.conj_ofReal, mul_comm]

private theorem densityMatrix_entry_norm_le_one {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i j : ι) :
    ‖ρ i j‖ ≤ 1 := by
  classical
  have hpsd := hρ.posSemidef
  have htr_re : ∑ k : ι, (ρ k k).re = 1 := by
    have htr := congrArg Complex.re hρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr
  have hdiag_nn : ∀ k : ι, 0 ≤ (ρ k k).re := fun k => by
    have h := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (Pi.single k 1))).1
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  have hdiag_le : ∀ k : ι, (ρ k k).re ≤ 1 := fun k => by
    rw [← htr_re]
    exact Finset.single_le_sum (fun m _ => hdiag_nn m) (Finset.mem_univ k)
  have hcs : ‖ρ i j‖ ^ 2 ≤ (ρ i i).re * (ρ j j).re := by
    have h0 : ∀ c : ℂ, 0 ≤ (star (Pi.single i (1 : ℂ) + Pi.single j c) ⬝ᵥ
        (ρ *ᵥ (Pi.single i (1 : ℂ) + Pi.single j c))).re := fun c =>
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg _)).1
    by_cases hij : i = j
    · subst hij
      have hre : ((ρ i i).re : ℂ) = ρ i i := by
        have him := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (Pi.single i 1))).2
        apply Complex.ext
        · simp
        · simpa [dotProduct, mulVec, Pi.single_apply] using him
      conv_lhs => rw [← hre]
      rw [Complex.norm_real, Real.norm_of_nonneg (hdiag_nn i), sq]
    · have hexp (z : ℂ) : (star (Pi.single i (1 : ℂ) + Pi.single j z) ⬝ᵥ
          (ρ *ᵥ (Pi.single i (1 : ℂ) + Pi.single j z))).re =
          (ρ i i).re + 2 * (z * ρ i j).re + ‖z‖ ^ 2 * (ρ j j).re := by
        have hH : ρ j i = star (ρ i j) := by
          have := congrFun (congrFun hpsd.isHermitian.eq j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        have hvv : star (Pi.single i (1 : ℂ) + Pi.single j z) ⬝ᵥ
            (ρ *ᵥ (Pi.single i (1 : ℂ) + Pi.single j z)) =
            ρ i i + z * ρ i j + star z * ρ j i + (star z * z) * ρ j j := by
          have hsingle (k : ι) (a : ℂ) : ρ *ᵥ Pi.single k a = fun r => a * ρ r k := by
            ext r; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
          have hdot (k : ι) (a : ℂ) (f : ι → ℂ) :
              star (Pi.single k a) ⬝ᵥ f = star a * f k := by
            simp [dotProduct, Pi.single_apply, apply_ite star]
          rw [Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, add_dotProduct,
            hsingle, hsingle, hdot, hdot, hdot, hdot]
          simp only [star_one, one_mul]
          ring
        rw [hvv, hH]
        have hpair : (z * ρ i j + star z * star (ρ i j)).re = 2 * (z * ρ i j).re := by
          rw [Complex.add_re, mul_comm (star z), ← star_mul, Complex.star_def, Complex.conj_re]
          ring
        have hzz : ((star z * z) * ρ j j).re = ‖z‖ ^ 2 * (ρ j j).re := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rw [add_assoc (ρ i i), Complex.add_re, Complex.add_re, hpair, hzz]
      by_cases hjj : (ρ j j).re = 0
      · have hzero : ρ i j = 0 := by
          by_contra hne
          have hnorm_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hne
          let t : ℝ := ((ρ i i).re + 1) / (‖ρ i j‖ ^ 2)
          have hneg := h0 ((-t : ℂ) * star (ρ i j))
          rw [hexp, hjj, mul_zero, add_zero] at hneg
          have hmul : ((-t : ℂ) * star (ρ i j) * ρ i j).re = -t * ‖ρ i j‖ ^ 2 := by
            rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
          rw [hmul] at hneg
          have ht : t * ‖ρ i j‖ ^ 2 = (ρ i i).re + 1 :=
            div_mul_cancel₀ _ (sq_pos_of_pos hnorm_pos).ne'
          linarith [hdiag_nn i]
        simp [hzero, hjj]
      · have hjj_pos : 0 < (ρ j j).re := lt_of_le_of_ne (hdiag_nn j) (Ne.symm hjj)
        have hval := h0 (-(star (ρ i j) / ((ρ j j).re : ℂ)))
        rw [hexp] at hval
        have h1 : (-(star (ρ i j) / ((ρ j j).re : ℂ)) * ρ i j).re =
            -(‖ρ i j‖ ^ 2 / (ρ j j).re) := by
          have : -(star (ρ i j) / ((ρ j j).re : ℂ)) * ρ i j =
              -((star (ρ i j) * ρ i j) / ((ρ j j).re : ℂ)) := by ring
          rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
        have h2 : ‖-(star (ρ i j) / ((ρ j j).re : ℂ))‖ ^ 2 * (ρ j j).re =
            ‖ρ i j‖ ^ 2 / (ρ j j).re := by
          rw [norm_neg, norm_div, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hjj_pos.le, div_pow]
          field_simp [hjj_pos.ne']
        rw [h1, h2] at hval
        have : ‖ρ i j‖ ^ 2 / (ρ j j).re ≤ (ρ i i).re := by linarith
        exact (div_le_iff₀ hjj_pos).mp this
  have h1 : (ρ i i).re * (ρ j j).re ≤ 1 := by
    nlinarith [hdiag_nn i, hdiag_nn j, hdiag_le i, hdiag_le j]
  nlinarith [norm_nonneg (ρ i j)]

private theorem integrable_entries_of_density {ι : Type*} [Fintype ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ) :
    (∀ i j, Integrable (fun θ => ρ θ i j) μ) ∧
      (∀ i j, Integrable (fun θ : ℝ => (θ : ℂ) * ρ θ i j) μ) := by
  have hθ1 : Integrable (fun θ : ℝ => |θ|) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hθ2)
      continuous_abs.aestronglyMeasurable ?_
    filter_upwards with θ
    have hsq : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]
    simpa [Real.norm_eq_abs, abs_abs] using hsq
  constructor
  · intro i j
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas i j) ?_
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    exact densityMatrix_entry_norm_le_one (hρ θ hθ) i j
  · intro i j
    refine Integrable.mono' hθ1
      ((Complex.continuous_ofReal.measurable.aestronglyMeasurable).mul (hmeas i j)) ?_
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |θ| * ‖ρ θ i j‖ ≤ |θ| * 1 :=
            mul_le_mul_of_nonneg_left (densityMatrix_entry_norm_le_one (hρ θ hθ) i j) (abs_nonneg θ)
      _ = |θ| := mul_one _

private theorem quantumBayesRisk_leastSquares_eq {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ)
    (F : POVM A ι) (est : A → ℝ) :
    quantumBayesRisk ρ leastSquaresLoss μ F est =
      (opLambdaSq F est * avgState ρ μ).trace.re -
        2 * (opLambda F est * avgWeightedState ρ μ).trace.re +
        ∫ θ, θ ^ 2 ∂μ := by
  obtain ⟨hint0, hint1⟩ := integrable_entries_of_density hμΘ hρ hmeas hθ2
  have hpoint : ∀ θ ∈ Θ, quantumRisk ρ leastSquaresLoss F est θ =
      (opLambdaSq F est * ρ θ).trace.re -
        2 * (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re + θ ^ 2 := by
    intro θ hθ
    have hsum1 : ∑ a : A, F.densityProb (ρ θ) a = 1 := by
      rw [F.sum_densityProb, (hρ θ hθ).trace_eq_one, Complex.one_re]
    have hL2 : (opLambdaSq F est * ρ θ).trace.re =
        ∑ a : A, F.densityProb (ρ θ) a * est a ^ 2 := by
      simp only [opLambdaSq_eq_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, POVM.densityProb]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hL1 : (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re =
        ∑ a : A, F.densityProb (ρ θ) a * (est a * θ) := by
      simp only [opLambda_eq_sum, Matrix.mul_smul, Finset.sum_mul, Matrix.smul_mul,
        Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, POVM.densityProb]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [quantumRisk_eq_sum, hL2, hL1]
    have hexp : ∑ a : A, F.densityProb (ρ θ) a * leastSquaresLoss (est a) θ =
        ∑ a : A, F.densityProb (ρ θ) a * est a ^ 2 -
          2 * ∑ a : A, F.densityProb (ρ θ) a * (est a * θ) +
          (∑ a : A, F.densityProb (ρ θ) a) * θ ^ 2 := by
      simp only [leastSquaresLoss_real, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexp, hsum1, one_mul]
  have hint_t1 : Integrable (fun θ => (opLambdaSq F est * ρ θ).trace.re) μ := by
    have h := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hint0 j i).const_mul (opLambdaSq F est i j)
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using Complex.reCLM.integrable_comp h
  have hint_t2 : Integrable (fun θ : ℝ => (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re) μ := by
    have h := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hint1 j i).const_mul (opLambda F est i j)
    refine (Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun θ => ?_)
    change (∑ i, ∑ j, opLambda F est i j * ((θ : ℂ) * ρ θ j i)).re =
      (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re
    congr 1
  have hae : quantumRisk ρ leastSquaresLoss F est =ᵐ[μ] fun θ =>
      (opLambdaSq F est * ρ θ).trace.re -
        2 * (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re + θ ^ 2 := by
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    exact hpoint θ hθ
  have hint_sub : Integrable (fun θ : ℝ =>
      (opLambdaSq F est * ρ θ).trace.re -
        2 * (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re) μ :=
    hint_t1.sub (hint_t2.const_mul 2)
  rw [quantumBayesRisk_eq_integral, integral_congr_ae hae, integral_add hint_sub hθ2,
    integral_sub hint_t1 (hint_t2.const_mul 2), integral_const_mul]
  have heq1 := integral_entry_trace_mul_re (A := opLambdaSq F est) hint0
  have heq2 := integral_entry_trace_mul_re (A := opLambda F est) hint1
  change (opLambdaSq F est * avgState ρ μ).trace.re =
    ∫ θ : ℝ, (opLambdaSq F est * ρ θ).trace.re ∂μ at heq1
  change (opLambda F est * avgWeightedState ρ μ).trace.re =
    ∫ θ : ℝ, (opLambda F est * ((θ : ℂ) • ρ θ)).trace.re ∂μ at heq2
  rw [← heq1, ← heq2]

private theorem opLambdaSq_sub_sq_eq {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) :
    opLambdaSq F est - opLambda F est * opLambda F est =
      ∑ i : A, ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect i *
        ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est) := by
  have hH : (opLambda F est).IsHermitian := isHermitian_opLambda F est
  have hterm : ∀ i : A,
      ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect i *
          ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est) =
        ((est i ^ 2 : ℝ) : ℂ) • F.effect i -
          (est i : ℂ) • (F.effect i * opLambda F est) -
          opLambda F est * ((est i : ℂ) • F.effect i) +
          opLambda F est * F.effect i * opLambda F est := fun i => by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, sq, Complex.ofReal_mul]
    abel
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : A, (est i : ℂ) • (F.effect i * opLambda F est) =
      opLambda F est * opLambda F est := by
    simp only [← Matrix.smul_mul, ← Finset.sum_mul, opLambda_eq_sum]
  have h2 : ∑ i : A, opLambda F est * ((est i : ℂ) • F.effect i) =
      opLambda F est * opLambda F est := by
    rw [← Finset.mul_sum]; rfl
  have h3 : ∑ i : A, opLambda F est * F.effect i * opLambda F est =
      opLambda F est * opLambda F est := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, F.sum_effect, Matrix.mul_one]
  rw [h1, h2, h3]
  change opLambdaSq F est - opLambda F est * opLambda F est =
    opLambdaSq F est - opLambda F est * opLambda F est - opLambda F est * opLambda F est +
      opLambda F est * opLambda F est
  abel

private theorem posSemidef_opLambdaSq_sub_sq {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) :
    (opLambdaSq F est - opLambda F est * opLambda F est).PosSemidef := by
  rw [opLambdaSq_sub_sq_eq]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun i _ => (F.posSemidef i).conjTranspose_mul_mul_same _

private theorem opLambdaSq_eq_sq_iff {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) :
    opLambdaSq F est = opLambda F est * opLambda F est ↔
      ∀ i : A, opLambda F est * F.effect i = (est i : ℂ) • F.effect i := by
  have hH : (opLambda F est).IsHermitian := isHermitian_opLambda F est
  constructor
  · intro heq i
    have hsum0 : ∑ j : A, ((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect j *
        ((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est) = 0 := by
      rw [← opLambdaSq_sub_sq_eq, heq, sub_self]
    have hterm0 : ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect i *
        ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est) = 0 := by
      have hpsd : ∀ j : A, (((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect j *
          ((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)).PosSemidef := fun j =>
        (F.posSemidef j).conjTranspose_mul_mul_same _
      have hquad : ∀ v : ι → ℂ,
          star v ⬝ᵥ ((((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect i *
            ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)) *ᵥ v) = 0 := fun v => by
        have htot : ∑ j : A, star v ⬝ᵥ ((((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ *
            F.effect j * ((est j : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)) *ᵥ v) = 0 := by
          rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum0, Matrix.zero_mulVec, dotProduct_zero]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          (hpsd j).dotProduct_mulVec_nonneg v).mp htot i (Finset.mem_univ i)
      ext r c
      have hmul : (((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)ᴴ * F.effect i *
          ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est)) *ᵥ Pi.single c 1 = 0 :=
        (hpsd i).dotProduct_mulVec_zero_iff.mp (hquad (Pi.single c 1))
      have := congrFun hmul r
      simpa [mulVec_single, Matrix.col_apply] using this
    have hFeq : F.effect i * ((est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est) = 0 := by
      ext r c
      let B := (est i : ℂ) • (1 : Matrix ι ι ℂ) - opLambda F est
      have hq : star (B *ᵥ Pi.single c 1) ⬝ᵥ (F.effect i *ᵥ (B *ᵥ Pi.single c 1)) = 0 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        change star (Pi.single c 1) ⬝ᵥ ((Bᴴ * F.effect i * B) *ᵥ Pi.single c 1) = 0
        rw [hterm0, Matrix.zero_mulVec, dotProduct_zero]
      have hmv : F.effect i *ᵥ (B *ᵥ Pi.single c 1) = 0 :=
        (F.posSemidef i).dotProduct_mulVec_zero_iff.mp hq
      rw [Matrix.mulVec_mulVec] at hmv
      have := congrFun hmv r
      simpa [B, mulVec_single, Matrix.col_apply] using this
    have hadj := congrArg Matrix.conjTranspose hFeq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (F.posSemidef i).isHermitian.eq, hH.eq,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_zero,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
    exact (sub_eq_zero.mp hadj).symm
  · intro hall
    symm
    calc
      opLambda F est * opLambda F est
          = ∑ i : A, opLambda F est * ((est i : ℂ) • F.effect i) := by
              rw [← Finset.mul_sum]; rfl
      _ = ∑ i : A, (est i : ℂ) • (opLambda F est * F.effect i) := by
              refine Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
      _ = ∑ i : A, ((est i ^ 2 : ℝ) : ℂ) • F.effect i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hall i, smul_smul, Complex.ofReal_pow, sq]
      _ = opLambdaSq F est := rfl

/-- Every eigenvalue of the unique Hermitian solution `Λ` to `{Λ, ρ̄} = 2 ρ̄'` lies in the convex
support `Θ` of the prior `μ`. -/
private theorem eigenvalues_mem_convex_of_anticommutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hΘ : Convex ℝ Θ) (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ)
    (hfull : (avgState ρ μ).PosDef)
    {Λ : Matrix ι ι ℂ} (hΛ : Λ.IsHermitian)
    (hanti : anticommutator Λ (avgState ρ μ) = (2 : ℂ) • avgWeightedState ρ μ) (k : ι) :
    hΛ.eigenvalues k ∈ Θ := by
  obtain ⟨hint0, hint1⟩ := integrable_entries_of_density hμΘ hρ hmeas hθ2
  let v : ι → ℂ := (hΛ.eigenvectorBasis k).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hn : ‖hΛ.eigenvectorBasis k‖ = 1 := hΛ.eigenvectorBasis.orthonormal.1 k
    have hzero : hΛ.eigenvectorBasis k = 0 := by
      ext i; exact congrFun h0 i
    simp [hzero] at hn
  have hv_eig : Λ *ᵥ v = (hΛ.eigenvalues k : ℂ) • v := by
    simpa [v] using hΛ.mulVec_eigenvectorBasis k
  let lam : ℝ := hΛ.eigenvalues k
  let w : ℝ → ℝ := fun θ => (star v ⬝ᵥ (ρ θ *ᵥ v)).re
  have hw_eq : ∀ θ, w θ = (pureState (hΛ.eigenvectorBasis k) * ρ θ).trace.re := fun θ => by
    have hp : pureState (hΛ.eigenvectorBasis k) = Matrix.vecMulVec v (star v) := by
      ext i j; exact pureState_apply (hΛ.eigenvectorBasis k) i j
    rw [hp, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm]
    dsimp only [w]
    rw [Matrix.dotProduct_mulVec]
  have hw_int : Integrable w μ := by
    have h := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (hint0 j i).const_mul (pureState (hΛ.eigenvectorBasis k) i j)
    refine (Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun θ => ?_)
    rw [hw_eq]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hθw_int : Integrable (fun θ => θ * w θ) μ := by
    have h := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (hint1 j i).const_mul (pureState (hΛ.eigenvectorBasis k) i j)
    have hre := Complex.reCLM.integrable_comp h
    refine hre.congr ?_
    filter_upwards with θ
    have h1 : (pureState (hΛ.eigenvectorBasis k) * ((θ : ℂ) • ρ θ)).trace.re = θ * w θ := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hw_eq]
    rw [← h1]
    change (∑ i, ∑ j, pureState (hΛ.eigenvectorBasis k) i j * ((θ : ℂ) * ρ θ j i)).re =
      (pureState (hΛ.eigenvectorBasis k) * ((θ : ℂ) • ρ θ)).trace.re
    congr 1
  have hint_w : ∫ θ, w θ ∂μ = (star v ⬝ᵥ (avgState ρ μ *ᵥ v)).re := by
    have h1 := integral_entry_trace_mul_re (A := pureState (hΛ.eigenvectorBasis k)) hint0
    have h2 : (pureState (hΛ.eigenvectorBasis k) * avgState ρ μ).trace.re =
        (star v ⬝ᵥ (avgState ρ μ *ᵥ v)).re := by
      have hp : pureState (hΛ.eigenvectorBasis k) = Matrix.vecMulVec v (star v) := by
        ext i j; exact pureState_apply (hΛ.eigenvectorBasis k) i j
      rw [hp, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
        Matrix.dotProduct_mulVec]
    rw [← h2]
    change ∫ θ, w θ ∂μ =
      (pureState (hΛ.eigenvectorBasis k) * Matrix.of fun i j => ∫ θ, ρ θ i j ∂μ).trace.re
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall hw_eq)
  have hint_θw : ∫ θ, θ * w θ ∂μ = (star v ⬝ᵥ (avgWeightedState ρ μ *ᵥ v)).re := by
    have h1 := integral_entry_trace_mul_re (A := pureState (hΛ.eigenvectorBasis k)) hint1
    have h2 : (pureState (hΛ.eigenvectorBasis k) * avgWeightedState ρ μ).trace.re =
        (star v ⬝ᵥ (avgWeightedState ρ μ *ᵥ v)).re := by
      have hp : pureState (hΛ.eigenvectorBasis k) = Matrix.vecMulVec v (star v) := by
        ext i j; exact pureState_apply (hΛ.eigenvectorBasis k) i j
      rw [hp, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
        Matrix.dotProduct_mulVec]
    rw [← h2]
    change ∫ θ, θ * w θ ∂μ =
      (pureState (hΛ.eigenvectorBasis k) *
        Matrix.of fun i j => ∫ θ : ℝ, (θ : ℂ) * ρ θ i j ∂μ).trace.re
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have h3 : (pureState (hΛ.eigenvectorBasis k) *
        Matrix.of fun i j => (θ : ℂ) * ρ θ i j).trace.re = θ * w θ := by
      have hm : (Matrix.of fun i j => (θ : ℂ) * ρ θ i j) = (θ : ℂ) • ρ θ := rfl
      rw [hm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hw_eq]
    exact h3.symm
  have hpos_w : 0 < ∫ θ, w θ ∂μ := by
    rw [hint_w]
    exact (Complex.pos_iff.mp (hfull.dotProduct_mulVec_pos hv_ne)).1
  have hbal : lam * ∫ θ, w θ ∂μ = ∫ θ, θ * w θ ∂μ := by
    have hquad := congrArg (fun M : Matrix ι ι ℂ => (star v ⬝ᵥ (M *ᵥ v)).re) hanti
    have hlhs : (star v ⬝ᵥ (anticommutator Λ (avgState ρ μ) *ᵥ v)).re =
        2 * lam * (star v ⬝ᵥ (avgState ρ μ *ᵥ v)).re := by
      simp only [anticommutator_eq_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have ht1 : star v ⬝ᵥ ((Λ * avgState ρ μ) *ᵥ v) =
          (lam : ℂ) * (star v ⬝ᵥ (avgState ρ μ *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hΛ.eq, ← Matrix.star_mulVec,
          hv_eig, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
      have ht2 : star v ⬝ᵥ ((avgState ρ μ * Λ) *ᵥ v) =
          (lam : ℂ) * (star v ⬝ᵥ (avgState ρ μ *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [ht1, ht2, Complex.re_ofReal_mul]
      ring
    have hrhs : (star v ⬝ᵥ (((2 : ℂ) • avgWeightedState ρ μ) *ᵥ v)).re =
        2 * (star v ⬝ᵥ (avgWeightedState ρ μ *ᵥ v)).re := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp
    rw [hlhs, hrhs] at hquad
    rw [hint_w, hint_θw]
    linarith
  by_contra hnot
  have hside : (∀ θ ∈ Θ, θ < lam) ∨ (∀ θ ∈ Θ, lam < θ) := by
    by_contra hneither
    push Not at hneither
    obtain ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := hneither
    exact hnot (hΘ.ordConnected.out hb ha ⟨hlb, hla⟩)
  have hw_nn : ∀ᵐ θ ∂μ, 0 ≤ w θ := by
    filter_upwards [ae_iff.mpr hμΘ] with θ hθ
    exact (Complex.nonneg_iff.mp ((hρ θ hθ).posSemidef.dotProduct_mulVec_nonneg v)).1
  rcases hside with hlt | hgt
  · have hzero : ∫ θ, (lam - θ) * w θ ∂μ = 0 := by
      have : (fun θ => (lam - θ) * w θ) = fun θ => lam * w θ - θ * w θ := by ext θ; ring
      rw [this, integral_sub (hw_int.const_mul lam) hθw_int, integral_const_mul, hbal, sub_self]
    have hnn : 0 ≤ᵐ[μ] fun θ => (lam - θ) * w θ := by
      filter_upwards [ae_iff.mpr hμΘ, hw_nn] with θ hθ hw
      exact mul_nonneg (sub_nonneg.mpr (hlt θ hθ).le) hw
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((hw_int.const_mul lam).sub hθw_int |>.congr
        (Eventually.of_forall fun θ => by simp only [Pi.sub_apply]; ring))).mp hzero
    have hw0 : ∀ᵐ θ ∂μ, w θ = 0 := by
      filter_upwards [ae_iff.mpr hμΘ, hae0] with θ hθ hprod
      have hne : lam - θ ≠ 0 := sub_ne_zero.mpr (hlt θ hθ).ne'
      exact (mul_eq_zero.mp hprod).resolve_left hne
    have : ∫ θ, w θ ∂μ = 0 := by rw [integral_congr_ae hw0, integral_zero]
    linarith
  · have hzero : ∫ θ, (θ - lam) * w θ ∂μ = 0 := by
      have : (fun θ => (θ - lam) * w θ) = fun θ => θ * w θ - lam * w θ := by ext θ; ring
      rw [this, integral_sub hθw_int (hw_int.const_mul lam), integral_const_mul, hbal, sub_self]
    have hnn : 0 ≤ᵐ[μ] fun θ => (θ - lam) * w θ := by
      filter_upwards [ae_iff.mpr hμΘ, hw_nn] with θ hθ hw
      exact mul_nonneg (sub_nonneg.mpr (hgt θ hθ).le) hw
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
      (hθw_int.sub (hw_int.const_mul lam) |>.congr
        (Eventually.of_forall fun θ => by simp only [Pi.sub_apply]; ring))).mp hzero
    have hw0 : ∀ᵐ θ ∂μ, w θ = 0 := by
      filter_upwards [ae_iff.mpr hμΘ, hae0] with θ hθ hprod
      have hne : θ - lam ≠ 0 := sub_ne_zero.mpr (hgt θ hθ).ne'
      exact (mul_eq_zero.mp hprod).resolve_left hne
    have : ∫ θ, w θ ∂μ = 0 := by rw [integral_congr_ae hw0, integral_zero]
    linarith

private theorem bayesian_quad_identity {ι : Type*} [Fintype ι]
    {ρ : ℝ → Matrix ι ι ℂ} {μ : Measure ℝ}
    {Λstar Λ : Matrix ι ι ℂ}
    (hΛstar_eq : anticommutator Λstar (avgState ρ μ) = (2 : ℂ) • avgWeightedState ρ μ) :
    (Λ * Λ * avgState ρ μ).trace.re - 2 * (Λ * avgWeightedState ρ μ).trace.re =
      ((Λstar * Λstar * avgState ρ μ).trace.re - 2 * (Λstar * avgWeightedState ρ μ).trace.re) +
        ((Λ - Λstar) * (Λ - Λstar) * avgState ρ μ).trace.re := by
  set Δ := Λ - Λstar
  have hΛeq : Λ = Λstar + Δ := (add_sub_cancel _ _).symm
  have hcross : (Λstar * Δ * avgState ρ μ).trace + (Δ * Λstar * avgState ρ μ).trace =
      (2 : ℂ) * (Δ * avgWeightedState ρ μ).trace := by
    have h1 : (Λstar * Δ * avgState ρ μ).trace = (Δ * (avgState ρ μ * Λstar)).trace := by
      rw [Matrix.mul_assoc Λstar, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h2 : (Δ * Λstar * avgState ρ μ).trace = (Δ * (Λstar * avgState ρ μ)).trace := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add, add_comm (avgState ρ μ * Λstar)]
    change (Δ * anticommutator Λstar (avgState ρ μ)).trace = _
    rw [hΛstar_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hexp : (Λ * Λ * avgState ρ μ).trace - (2 : ℂ) * (Λ * avgWeightedState ρ μ).trace =
      ((Λstar * Λstar * avgState ρ μ).trace - (2 : ℂ) * (Λstar * avgWeightedState ρ μ).trace) +
        (Δ * Δ * avgState ρ μ).trace := by
    rw [hΛeq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    linear_combination hcross
  have hre := congrArg Complex.re hexp
  have h2re (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by simp
  simpa [Complex.add_re, Complex.sub_re, h2re, Δ] using hre

private theorem quantumBayesRisk_leastSquares_ge {B ι : Type*}
    [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ)
    (hfull : (avgState ρ μ).PosDef)
    {Λstar : Matrix ι ι ℂ} (hΛstar_H : Λstar.IsHermitian)
    (hΛstar_eq : anticommutator Λstar (avgState ρ μ) = (2 : ℂ) • avgWeightedState ρ μ)
    (G : POVM B ι) (estG : B → ℝ) :
    ((Λstar * Λstar * avgState ρ μ).trace.re - 2 * (Λstar * avgWeightedState ρ μ).trace.re +
      ∫ θ, θ ^ 2 ∂μ) ≤ quantumBayesRisk ρ leastSquaresLoss μ G estG := by
  rw [quantumBayesRisk_leastSquares_eq hμΘ hρ hmeas hθ2 G estG]
  have hdiff_psd := posSemidef_opLambdaSq_sub_sq G estG
  have htr1 : 0 ≤ ((opLambdaSq G estG - opLambda G estG * opLambda G estG) *
      avgState ρ μ).trace.re :=
    (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hfull.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at htr1
  have hΔ_H : (opLambda G estG - Λstar).IsHermitian :=
    (isHermitian_opLambda G estG).sub hΛstar_H
  have hΔ2_psd : ((opLambda G estG - Λstar) * (opLambda G estG - Λstar)).PosSemidef := by
    have : (opLambda G estG - Λstar) * (opLambda G estG - Λstar) =
        (opLambda G estG - Λstar)ᴴ * (opLambda G estG - Λstar) := by rw [hΔ_H.eq]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have htr2 : 0 ≤ ((opLambda G estG - Λstar) * (opLambda G estG - Λstar) *
      avgState ρ μ).trace.re :=
    (Complex.nonneg_iff.mp (hΔ2_psd.trace_mul_nonneg hfull.posSemidef)).1
  have hc := bayesian_quad_identity (Λ := opLambda G estG) hΛstar_eq
  linarith

/-- **Lemma B.2 (`lem:bayesian_conditions`, pair form)**: characterization of Bayes
measurement-estimator pairs `(F, est)` in the single-parameter least-squares setting when `ρ̄` has
full rank. -/
theorem isBayesPair_iff_spectral_and_anticommutator {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hΘ : Convex ℝ Θ) (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ)
    (hfull : (avgState ρ μ).PosDef)
    (F : POVM A ι) (est : A → ℝ) :
    IsBayesPair ρ Θ leastSquaresLoss μ F est ↔
      (∀ a, est a ∈ Θ) ∧
      (∀ a, opLambda F est * F.effect a = (est a : ℂ) • F.effect a) ∧
      anticommutator (opLambda F est) (avgState ρ μ) = (2 : ℂ) • avgWeightedState ρ μ := by
  have hS_H : (avgWeightedState ρ μ).IsHermitian := avgWeightedState_isHermitian hμΘ hρ
  obtain ⟨Λstar, ⟨hΛstar_H, hΛstar_eq⟩, hΛstar_uniq⟩ :=
    existsUnique_hermitian_anticommutator_eq hfull hS_H
  -- Construct achieving projective pair `(Fstar, estStar)` from `Λstar`
  let Fstar : POVM ι ι := basisPOVM hΛstar_H.eigenvectorBasis
  let estStar : ι → ℝ := hΛstar_H.eigenvalues
  have hestStar_mem : ∀ k, estStar k ∈ Θ := fun k =>
    eigenvalues_mem_convex_of_anticommutator hΘ hμΘ hρ hmeas hθ2 hfull hΛstar_H hΛstar_eq k
  have hFstar_L : opLambda Fstar estStar = Λstar := by
    have hspec := hΛstar_H.spectral_theorem
    let U : Matrix ι ι ℂ := hΛstar_H.eigenvectorUnitary
    have hspec' : Λstar = U * diagonal (fun k => (estStar k : ℂ)) * Uᴴ := by
      simpa [U, estStar, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hspec
    rw [hspec']
    ext i j
    simp only [opLambda_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fstar,
      basisPOVM_effect,
      pureState_apply, Matrix.mul_apply, diagonal_apply, Matrix.conjTranspose_apply]
    have hcol : ∀ a b : ι, U a b = (hΛstar_H.eigenvectorBasis b).ofLp a := fun a b =>
      hΛstar_H.eigenvectorUnitary_apply a b
    have hrhs : ∑ x : ι, (∑ y : ι, U i y * if y = x then (estStar y : ℂ) else 0) * star (U j x) =
        ∑ x : ι, (estStar x : ℂ) * ((hΛstar_H.eigenvectorBasis x).ofLp i *
          star ((hΛstar_H.eigenvectorBasis x).ofLp j)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hcol]; ring
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    exact hrhs.symm
  have hFstar_eig :
      ∀ k, opLambda Fstar estStar * Fstar.effect k = (estStar k : ℂ) • Fstar.effect k := by
    intro k
    rw [hFstar_L]
    ext i j
    have hmv : Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp =
        (estStar k : ℂ) • (hΛstar_H.eigenvectorBasis k).ofLp := by
      simpa [estStar] using hΛstar_H.mulVec_eigenvectorBasis k
    simp only [Fstar, basisPOVM_effect, Matrix.mul_apply, pureState_apply, Matrix.smul_apply,
      smul_eq_mul]
    have h1 : ∑ x : ι, Λstar i x * ((hΛstar_H.eigenvectorBasis k).ofLp x *
        star ((hΛstar_H.eigenvectorBasis k).ofLp j)) =
        (Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp) i *
          star ((hΛstar_H.eigenvectorBasis k).ofLp j) := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hmv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hFstar_risk : quantumBayesRisk ρ leastSquaresLoss μ Fstar estStar =
      (Λstar * Λstar * avgState ρ μ).trace.re - 2 * (Λstar * avgWeightedState ρ μ).trace.re +
        ∫ θ, θ ^ 2 ∂μ := by
    rw [quantumBayesRisk_leastSquares_eq hμΘ hρ hmeas hθ2 Fstar estStar,
      (opLambdaSq_eq_sq_iff Fstar estStar).mpr hFstar_eig, hFstar_L]
  constructor
  · intro hB
    refine ⟨hB.1, ?_, ?_⟩
    · have hle := hB.le_any Fstar estStar hestStar_mem
      have hge := quantumBayesRisk_leastSquares_ge hμΘ hρ hmeas hθ2 hfull hΛstar_H hΛstar_eq F est
      rw [hFstar_risk] at hle
      have heq_risk : quantumBayesRisk ρ leastSquaresLoss μ F est =
          (Λstar * Λstar * avgState ρ μ).trace.re - 2 * (Λstar * avgWeightedState ρ μ).trace.re +
            ∫ θ, θ ^ 2 ∂μ := le_antisymm hle hge
      rw [quantumBayesRisk_leastSquares_eq hμΘ hρ hmeas hθ2 F est] at heq_risk
      have hdiff_psd := posSemidef_opLambdaSq_sub_sq F est
      have htr1_nn : 0 ≤ ((opLambdaSq F est - opLambda F est * opLambda F est) *
          avgState ρ μ).trace.re :=
        (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hfull.posSemidef)).1
      have hΔ_H : (opLambda F est - Λstar).IsHermitian := (isHermitian_opLambda F est).sub hΛstar_H
      have hΔ2_psd : ((opLambda F est - Λstar) * (opLambda F est - Λstar)).PosSemidef := by
        have : (opLambda F est - Λstar) * (opLambda F est - Λstar) =
            (opLambda F est - Λstar)ᴴ * (opLambda F est - Λstar) := by rw [hΔ_H.eq]
        rw [this]
        exact posSemidef_conjTranspose_mul_self _
      have htr2_nn : 0 ≤ ((opLambda F est - Λstar) * (opLambda F est - Λstar) *
          avgState ρ μ).trace.re :=
        (Complex.nonneg_iff.mp (hΔ2_psd.trace_mul_nonneg hfull.posSemidef)).1
      have hc := bayesian_quad_identity (Λ := opLambda F est) hΛstar_eq
      have htr1_eq : ((opLambdaSq F est - opLambda F est * opLambda F est) *
          avgState ρ μ).trace.re = 0 := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at htr1_nn ⊢
        linarith
      have htr1_C : ((opLambdaSq F est - opLambda F est * opLambda F est) *
          avgState ρ μ).trace = 0 := by
        apply Complex.ext
        · simpa using htr1_eq
        · exact (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hfull.posSemidef)).2.symm
      have hmul0 := (hdiff_psd.trace_mul_eq_zero_iff hfull.posSemidef).mp htr1_C
      have hsub0 : opLambdaSq F est - opLambda F est * opLambda F est = 0 := by
        have hu : IsUnit (avgState ρ μ) := hfull.isUnit
        exact hu.mul_left_eq_zero.mp hmul0
      exact (opLambdaSq_eq_sq_iff F est).mp (sub_eq_zero.mp hsub0)
    · have hle := hB.le_any Fstar estStar hestStar_mem
      have hge := quantumBayesRisk_leastSquares_ge hμΘ hρ hmeas hθ2 hfull hΛstar_H hΛstar_eq F est
      rw [hFstar_risk] at hle
      have heq_risk : quantumBayesRisk ρ leastSquaresLoss μ F est =
          (Λstar * Λstar * avgState ρ μ).trace.re - 2 * (Λstar * avgWeightedState ρ μ).trace.re +
            ∫ θ, θ ^ 2 ∂μ := le_antisymm hle hge
      rw [quantumBayesRisk_leastSquares_eq hμΘ hρ hmeas hθ2 F est] at heq_risk
      have hdiff_psd := posSemidef_opLambdaSq_sub_sq F est
      have htr1_nn : 0 ≤ ((opLambdaSq F est - opLambda F est * opLambda F est) *
          avgState ρ μ).trace.re :=
        (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hfull.posSemidef)).1
      have hΔ_H : (opLambda F est - Λstar).IsHermitian := (isHermitian_opLambda F est).sub hΛstar_H
      have hΔ2_psd : ((opLambda F est - Λstar) * (opLambda F est - Λstar)).PosSemidef := by
        have : (opLambda F est - Λstar) * (opLambda F est - Λstar) =
            (opLambda F est - Λstar)ᴴ * (opLambda F est - Λstar) := by rw [hΔ_H.eq]
        rw [this]
        exact posSemidef_conjTranspose_mul_self _
      have htr2_nn : 0 ≤ ((opLambda F est - Λstar) * (opLambda F est - Λstar) *
          avgState ρ μ).trace.re :=
        (Complex.nonneg_iff.mp (hΔ2_psd.trace_mul_nonneg hfull.posSemidef)).1
      have hc := bayesian_quad_identity (Λ := opLambda F est) hΛstar_eq
      have htr2_eq : ((opLambda F est - Λstar) * (opLambda F est - Λstar) *
          avgState ρ μ).trace.re = 0 := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at htr1_nn
        linarith
      have htr2_C : ((opLambda F est - Λstar) * (opLambda F est - Λstar) *
          avgState ρ μ).trace = 0 := by
        apply Complex.ext
        · simpa using htr2_eq
        · exact (Complex.nonneg_iff.mp (hΔ2_psd.trace_mul_nonneg hfull.posSemidef)).2.symm
      have hmul0 := (hΔ2_psd.trace_mul_eq_zero_iff hfull.posSemidef).mp htr2_C
      have hΔ2_0 : (opLambda F est - Λstar) * (opLambda F est - Λstar) = 0 :=
        hfull.isUnit.mul_left_eq_zero.mp hmul0
      have hΔ_0 : opLambda F est - Λstar = 0 := by
        have htrΔ : ((opLambda F est - Λstar)ᴴ * (opLambda F est - Λstar)).trace = 0 := by
          rw [hΔ_H.eq, hΔ2_0, Matrix.trace_zero]
        exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrΔ
      rw [sub_eq_zero.mp hΔ_0]
      exact hΛstar_eq
  · rintro ⟨hmem, heig, hanti⟩
    have hΛeq : opLambda F est = Λstar :=
      hΛstar_uniq (opLambda F est) ⟨isHermitian_opLambda F est, hanti⟩
    refine ⟨hmem, fun n G estG _ => ?_⟩
    rw [quantumBayesRisk_leastSquares_eq hμΘ hρ hmeas hθ2 F est,
      (opLambdaSq_eq_sq_iff F est).mpr heig, hΛeq]
    exact quantumBayesRisk_leastSquares_ge hμΘ hρ hmeas hθ2 hfull hΛstar_H hΛstar_eq G estG

/-- **Lemma B.2 (`lem:bayesian_conditions`)**: in the single-parameter least-squares setting with
convex `Θ ⊆ ℝ` and full-rank `ρ̄`, a measurement `F` is Bayesian if and only if there exists a
Hermitian operator `Λ` such that `(i)` `F` is a fine-graining of `Λ`'s eigenspace projective
measurement and `(ii)` `{Λ, ρ̄} = 2 ρ̄'`. -/
theorem isBayesMeasurement_iff_spectral_and_anticommutator {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hΘ : Convex ℝ Θ) (hμΘ : μ Θᶜ = 0) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ)
    (hθ2 : Integrable (fun θ => θ ^ 2) μ)
    (hfull : (avgState ρ μ).PosDef)
    (F : POVM A ι) :
    IsBayesMeasurement ρ Θ leastSquaresLoss μ F ↔
      ∃ Λ : Matrix ι ι ℂ, Λ.IsHermitian ∧
        anticommutator Λ (avgState ρ μ) = (2 : ℂ) • avgWeightedState ρ μ ∧
        IsFineGrainingOfEigenproj F Λ := by
  constructor
  · rintro ⟨est, hpair⟩
    obtain ⟨_, heig, hanti⟩ :=
      (isBayesPair_iff_spectral_and_anticommutator hΘ hμΘ hρ hmeas hθ2 hfull F est).mp hpair
    exact ⟨opLambda F est, isHermitian_opLambda F est, hanti, ⟨est, heig⟩⟩
  · rintro ⟨Λ, hΛ, hanti, ⟨est₀, heig₀⟩⟩
    have hΘ_ne : Θ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hμΘ
    obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
    classical
    let est : A → ℝ := fun a => if F.effect a = 0 then θ₀ else est₀ a
    have heig : ∀ a, Λ * F.effect a = (est a : ℂ) • F.effect a := fun a => by
      dsimp only [est]
      split_ifs with h0
      · simp [h0]
      · exact heig₀ a
    have hΛeq : opLambda F est = Λ := by
      calc opLambda F est = ∑ a, (est a : ℂ) • F.effect a := rfl
        _ = ∑ a, Λ * F.effect a := Finset.sum_congr rfl fun a _ => (heig a).symm
        _ = Λ * ∑ a, F.effect a := (Finset.mul_sum _ _ _).symm
        _ = Λ := by rw [F.sum_effect, Matrix.mul_one]
    have hmem : ∀ a, est a ∈ Θ := fun a => by
      dsimp only [est]
      split_ifs with h0
      · exact hθ₀
      · have hex : ∃ v : ι → ℂ, F.effect a *ᵥ v ≠ 0 := by
          by_contra h
          push Not at h
          apply h0
          ext i j
          simpa [mulVec_single, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i
        obtain ⟨v, hv⟩ := hex
        let w : ι → ℂ := F.effect a *ᵥ v
        have hΛw : Λ *ᵥ w = (est₀ a : ℂ) • w := by
          dsimp only [w]
          rw [Matrix.mulVec_mulVec, heig₀ a, Matrix.smul_mulVec]
        -- Express `est₀ a` as an eigenvalue of `Λ`
        have hex_k : ∃ k : ι, hΛ.eigenvalues k = est₀ a := by
          let U : Matrix ι ι ℂ := hΛ.eigenvectorUnitary
          have hU : U ∈ unitaryGroup ι ℂ := hΛ.eigenvectorUnitary.prop
          have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
          let c : ι → ℂ := Uᴴ *ᵥ w
          have hc_ne : c ≠ 0 := by
            intro hc0
            apply hv
            calc w = (U * Uᴴ) *ᵥ w := by rw [hUU, Matrix.one_mulVec]
              _ = U *ᵥ c := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [hc0, Matrix.mulVec_zero]
          have hex_i : ∃ k : ι, c k ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hc_ne (funext hall)
          obtain ⟨k, hck⟩ := hex_i
          have hdiag : Uᴴ * Λ * U = diagonal (fun j => (hΛ.eigenvalues j : ℂ)) := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
              Matrix.star_eq_conjTranspose] using hΛ.conjStarAlgAut_star_eigenvectorUnitary
          have hmul : diagonal (fun j => (hΛ.eigenvalues j : ℂ)) *ᵥ c = (est₀ a : ℂ) • c := by
            calc
              diagonal (fun j => (hΛ.eigenvalues j : ℂ)) *ᵥ c
                  = (Uᴴ * Λ * U) *ᵥ (Uᴴ *ᵥ w) := by rw [hdiag]
              _ = (Uᴴ * Λ) *ᵥ ((U * Uᴴ) *ᵥ w) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = Uᴴ *ᵥ (Λ *ᵥ w) := by rw [hUU, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
              _ = (est₀ a : ℂ) • c := by rw [hΛw, Matrix.mulVec_smul]
          have hk := congrFun hmul k
          simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
          have heqC : (hΛ.eigenvalues k : ℂ) = (est₀ a : ℂ) := mul_right_cancel₀ hck hk
          exact ⟨k, Complex.ofReal_injective heqC⟩
        obtain ⟨k, hk⟩ := hex_k
        rw [← hk]
        exact eigenvalues_mem_convex_of_anticommutator hΘ hμΘ hρ hmeas hθ2 hfull hΛ hanti k
    refine ⟨est, (isBayesPair_iff_spectral_and_anticommutator hΘ hμΘ hρ hmeas hθ2 hfull F est).mpr
      ⟨hmem, fun a => by rw [hΛeq]; exact heig a, by rw [hΛeq]; exact hanti⟩⟩


end Papers.arxiv_2205_14142
