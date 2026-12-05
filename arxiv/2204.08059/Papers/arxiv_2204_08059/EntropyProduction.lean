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

public import Papers.arxiv_2204_08059.QuadraticLDP

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2204_08059.NormalDriftSpectral
import Papers.arxiv_2204_08059.PencilHQT
import Papers.arxiv_2204_08059.TrajectoryQuadratic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Large Deviation Principle for Entropy Production and Gallavotti–Cohen Symmetries

This module formalizes the entropy-production specialization (`Theorem 1.2`, ),
Section `sec:simmetria` (Gallavotti–Cohen symmetries), and `Example 1.2`
of `arXiv:2204.08059` under standard Lean axioms:
- explicit product and trigonometric expansions of the entropy-production spectral symbol `F_λ(θ)`;
- unconditional Gallavotti–Cohen symmetries `F_{-λ-1}(θ) = F_λ(2π - θ)`, `f_{-λ-1} = f_λ`,
  `φ(-λ - 1) = φ(λ)`, `Φ_{-λ-1}(n) = Φ_λ(-n) = Φ_λ(n)ᴴ`, `H_{-λ-1} = K_λᴴ`, `K_{-λ-1} = H_λᴴ`,
  boundary swaps `L_{-λ-1} = R_λ` and `R_{-λ-1} = L_λ`, domain reflection `-λ - 1 ∈ Λ ↔ λ ∈ Λ`,
  `λ_- = -λ_+ - 1`, and `I(-w) = I(w) + w`;
- the large deviation principle for the empirical entropy production rate `e_N` (`thm_ldp_eN` and
  `thm_ldp_eN_borel_bounds`);
- closed-form spectral, boundary, effective-domain, and piecewise-linear rate formulas for
  non-stationary chains with symmetric stable drift matrix `S` (`Example 1.2`).

## Main declarations

- `Papers.arxiv_2204_08059.eprSymbolMatrix_eq`,
  `Papers.arxiv_2204_08059.eprSymbolMatrix_trig`
- `Papers.arxiv_2204_08059.eprSymbolMatrix_symm`,
  `Papers.arxiv_2204_08059.symbolInf_epr_symm`,
  `Papers.arxiv_2204_08059.asymptoticCGF_epr_symm`,
  `Papers.arxiv_2204_08059.invSymbolFourier_epr_symm_neg`,
  `Papers.arxiv_2204_08059.invSymbolFourier_epr_symm`,
  `Papers.arxiv_2204_08059.techH_epr_symm`,
  `Papers.arxiv_2204_08059.techK_epr_symm`,
  `Papers.arxiv_2204_08059.boundaryLeft_epr_symm`,
  `Papers.arxiv_2204_08059.boundaryRight_epr_symm`,
  `Papers.arxiv_2204_08059.mem_effectiveDomainSet_epr_symm`,
  `Papers.arxiv_2204_08059.eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one`,
  `Papers.arxiv_2204_08059.eprRateFunction_symm`,
  `Papers.arxiv_2204_08059.eprRateFunction_symm_toReal`
- `Papers.arxiv_2204_08059.thm_ldp_eN`,
  `Papers.arxiv_2204_08059.thm_ldp_eN_borel_bounds`
- `Papers.arxiv_2204_08059.eprSymDelta`,
  `Papers.arxiv_2204_08059.symbolInf_epr_sym`,
  `Papers.arxiv_2204_08059.asymptoticCGF_epr_sym`,
  `Papers.arxiv_2204_08059.boundaryLeft_epr_sym`,
  `Papers.arxiv_2204_08059.boundaryRight_epr_sym`,
  `Papers.arxiv_2204_08059.realMatrixSpectralRadius_eprSymDelta_pos`,
  `Papers.arxiv_2204_08059.mem_effectiveDomainSet_epr_sym_iff`,
  `Papers.arxiv_2204_08059.eprLambdaPlus_sym`,
  `Papers.arxiv_2204_08059.eprLambdaMinus_sym`,
  `Papers.arxiv_2204_08059.eprRateFunction_sym`,
  `Papers.arxiv_2204_08059.hasLDP_eN_sym`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1.1 (, lines 509–534): `eprSymbolMatrix_eq`, `eprSymbolMatrix_trig`,
    `thm_ldp_eN`, `thm_ldp_eN_borel_bounds`.
  - Section 1.1, Example 1.2 (, lines 540–580): `eprSymDelta`,
    `symbolInf_epr_sym`, `asymptoticCGF_epr_sym`, `boundaryLeft_epr_sym`, `boundaryRight_epr_sym`,
    `realMatrixSpectralRadius_eprSymDelta_pos`, `mem_effectiveDomainSet_epr_sym_iff`,
    `eprLambdaPlus_sym`, `eprLambdaMinus_sym`, `eprRateFunction_sym`, `hasLDP_eN_sym`.
  - Section 3 (, lines 1878–1943): `eprSymbolMatrix_symm`,
    `symbolInf_epr_symm`, `asymptoticCGF_epr_symm`, `invSymbolFourier_epr_symm_neg`,
    `invSymbolFourier_epr_symm`, `techH_epr_symm`, `techK_epr_symm`, `boundaryLeft_epr_symm`,
    `boundaryRight_epr_symm`, `mem_effectiveDomainSet_epr_symm`,
    `eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one`, `eprRateFunction_symm`,
    `eprRateFunction_symm_toReal`.

## Formalization Notes

- In `main.tex` (`arXiv:2204.08059`, line 1940), the reflection
  identity for `K` is written `$K_{\lambda-1}=H_\lambda^\dagger$`, omitting the minus sign on
  `\lambda`. The mathematically intended and valid identity is `K_{-\lambda-1}=H_\lambda^\dagger`
  (`techK_epr_symm`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory TauCeti.Probability Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 0. Internal Matrix Complexification and Symmetry Helpers -/

section Helpers

private lemma toComplexMatrix_injective {d : ℕ} :
    Function.Injective (toComplexMatrix (d := d)) := by
  intro A B h; ext i j; exact Complex.ofReal_injective (by simpa using congr_fun₂ h i j)

private lemma toComplexMatrix_zero {d : ℕ} :
    toComplexMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j; simp

private lemma toComplexMatrix_one {d : ℕ} :
    toComplexMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma toComplexMatrix_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by
  ext i j; simp

private lemma toComplexMatrix_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A - B) = toComplexMatrix A - toComplexMatrix B := by
  ext i j; simp

private lemma toComplexMatrix_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (c • A) = (c : ℂ) • toComplexMatrix A := by
  ext i j; simp

private lemma toComplexMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A * B) = toComplexMatrix A * toComplexMatrix B := by
  ext i j; simp [Matrix.mul_apply]

private lemma toComplexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toComplexMatrix A)ᴴ = toComplexMatrix (Aᵀ) := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma toComplexMatrix_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    IsUnit (toComplexMatrix A) := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨toComplexMatrix (u : Matrix (Fin d) (Fin d) ℝ),
    toComplexMatrix ((u⁻¹ : Units _) : Matrix (Fin d) (Fin d) ℝ), ?_, ?_⟩, rfl⟩
  · rw [← toComplexMatrix_mul, u.mul_inv, toComplexMatrix_one]
  · rw [← toComplexMatrix_mul, u.inv_mul, toComplexMatrix_one]

private lemma toComplexMatrix_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    toComplexMatrix (A⁻¹) = (toComplexMatrix A)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← toComplexMatrix_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    toComplexMatrix_one]

private lemma isSymm_eprLeft {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (eprLeft S S₀).IsSymm := by
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hS₀_inv_symm : (S₀⁻¹).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mpr hS₀_symm).inv
  have hSS : (Sᵀ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [eprLeft_def]
  exact (Matrix.isSymm_one.sub hS₀_inv_symm).sub hSS

private lemma isSymm_eprRight {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (eprRight S S₀).IsSymm := by
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hS₀_inv_symm : (S₀⁻¹).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mpr hS₀_symm).inv
  have hSS : (Sᵀ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [eprRight_def]
  exact (hS₀_inv_symm.add hSS).sub Matrix.isSymm_one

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

private lemma unitary_mul_star {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : Γ * star Γ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hΓ

private lemma star_mul_unitary {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : star Γ * Γ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hΓ

private lemma isUnit_of_mem_unitaryGroup {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : IsUnit Γ :=
  ⟨⟨Γ, star Γ, unitary_mul_star hΓ, star_mul_unitary hΓ⟩, rfl⟩

private lemma star_mem_unitaryGroup {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : star Γ ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_star]; exact star_mul_unitary hΓ

private lemma conj_unitary_inj {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : Γ * A * star Γ = Γ * B * star Γ) : A = B := by
  calc A = (star Γ * Γ) * A * (star Γ * Γ) := by
          rw [star_mul_unitary hΓ, Matrix.one_mul, Matrix.mul_one]
    _ = star Γ * (Γ * A * star Γ) * Γ := by simp only [Matrix.mul_assoc]
    _ = star Γ * (Γ * B * star Γ) * Γ := by rw [h]
    _ = (star Γ * Γ) * B * (star Γ * Γ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [star_mul_unitary hΓ, Matrix.one_mul, Matrix.mul_one]

private lemma realMatrixSpectralRadius_of_unitary_diag {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {z : Fin d → ℂ}
    (hdiag : Γ * toComplexMatrix M * star Γ = Matrix.diagonal z) :
    (realMatrixSpectralRadius M).toReal = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖z k‖) ∧
      realMatrixSpectralRadius M < ⊤ := by
  have hΓ_u := isUnit_of_mem_unitaryGroup hΓ
  have hΓs_u := isUnit_of_mem_unitaryGroup (star_mem_unitaryGroup hΓ)
  have hspec : ∀ w : ℂ, w ∈ spectrum ℂ (toComplexMatrix M) ↔ ∃ k : Fin d, w = z k := by
    intro w
    rw [spectrum.mem_iff]
    have halg : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w =
        w • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    have hconj : Γ * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) * star Γ =
        Matrix.diagonal fun k ↦ w - z k := by
      rw [Matrix.mul_sub, Matrix.sub_mul, halg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_mul_star hΓ, hdiag]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hunit_iff :
        IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) ↔
          IsUnit (Matrix.diagonal fun k ↦ w - z k) := by
      rw [← hconj]
      refine ⟨fun hu ↦ (hΓ_u.mul hu).mul hΓs_u, fun hu ↦ ?_⟩
      have heq : star Γ * (Γ *
          (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) * star Γ) * Γ =
          algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M := by
        calc star Γ * (Γ *
              (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) * star Γ) * Γ
            = (star Γ * Γ) *
                (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) *
                (star Γ * Γ) := by simp only [Matrix.mul_assoc]
          _ = algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M := by
                rw [star_mul_unitary hΓ, Matrix.one_mul, Matrix.mul_one]
      exact heq ▸ (hΓs_u.mul hu).mul hΓ_u
    rw [hunit_iff, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    simp [isUnit_iff_ne_zero, sub_eq_zero]
  let m_nn : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖z k‖₊)
  have hsr_eq : realMatrixSpectralRadius M = (m_nn : ℝ≥0∞) := by
    rw [realMatrixSpectralRadius_def, spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun w hw ↦ ?_) ?_
    · obtain ⟨k, rfl⟩ := (hspec w).mp hw
      exact ENNReal.coe_le_coe.mpr (Finset.le_sup' (fun j ↦ ‖z j‖₊) (Finset.mem_univ k))
    · obtain ⟨k₀, _, hk₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖z k‖₊)
      dsimp only [m_nn]
      rw [hk₀]
      exact le_trans
        (le_iSup (fun _ : z k₀ ∈ spectrum ℂ (toComplexMatrix M) ↦ (‖z k₀‖₊ : ℝ≥0∞))
          ((hspec (z k₀)).mpr ⟨k₀, rfl⟩))
        (le_iSup
          (fun w : ℂ ↦ ⨆ (_ : w ∈ spectrum ℂ (toComplexMatrix M)), (‖w‖₊ : ℝ≥0∞))
          (z k₀))
  refine ⟨?_, ?_⟩
  · rw [hsr_eq, ENNReal.coe_toReal]
    have hcoe : (m_nn : ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖z k‖) := by
      obtain ⟨k₀, _, hk₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖z k‖₊)
      refine le_antisymm ?_ ?_
      · dsimp only [m_nn]; rw [hk₀]
        exact Finset.le_sup' (fun k ↦ ‖z k‖) (Finset.mem_univ k₀)
      · dsimp only [m_nn]
        obtain ⟨k₁, _, hk₁⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖z k‖)
        rw [hk₁]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup' (fun j ↦ ‖z j‖₊) (Finset.mem_univ k₁))
    exact hcoe
  · rw [hsr_eq]; exact ENNReal.coe_lt_top

end Helpers

/-! ### 1. Entropy-Production Symbol -/

section SymbolExpansion

/-- Product form of the entropy-production spectral symbol `F_λ(θ)`. -/
theorem eprSymbolMatrix_eq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    eprSymbolMatrix S lam θ =
      (1 - Complex.exp (Complex.I * (θ : ℂ)) • (toComplexMatrix S)ᴴ) *
        (1 - Complex.exp (-Complex.I * (θ : ℂ)) • toComplexMatrix S) +
      (2 * Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) • toComplexMatrix (S - Sᵀ) := by
  rw [eprSymbolMatrix_def, symbolMatrix_def, eprCross_def, toComplexMatrix_zero, zero_add,
    toComplexMatrix_sub, ← toComplexMatrix_conjTranspose, conjTranspose_sub,
    conjTranspose_conjTranspose]
  set A := toComplexMatrix S - (toComplexMatrix S)ᴴ
  have hA : (toComplexMatrix S)ᴴ - toComplexMatrix S = -A := by dsimp only [A]; abel
  rw [hA, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  have hdiff : Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -(2 * Complex.I * (Real.sin θ : ℂ)) := by
    rw [← cexp_I_mul_sub_neg θ]; ring
  rw [hdiff, neg_smul, smul_neg, sub_neg_eq_add, smul_smul]
  congr 2; ring

/-- Trigonometric expansion of the entropy-production spectral symbol `F_λ(θ)`. -/
theorem eprSymbolMatrix_trig {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    eprSymbolMatrix S lam θ =
      toComplexMatrix (1 + Sᵀ * S) - (Real.cos θ : ℂ) • toComplexMatrix (S + Sᵀ) +
        (Complex.I * (2 * (lam : ℂ) + 1) * (Real.sin θ : ℂ)) • toComplexMatrix (S - Sᵀ) := by
  rw [eprSymbolMatrix_eq]
  set ei := Complex.exp (Complex.I * (θ : ℂ))
  set emi := Complex.exp (-Complex.I * (θ : ℂ))
  set Sc := toComplexMatrix S
  have hprod : (1 - ei • Scᴴ) * (1 - emi • Sc) =
      1 + (ei * emi) • (Scᴴ * Sc) - ei • Scᴴ - emi • Sc := by
    calc (1 - ei • Scᴴ) * (1 - emi • Sc)
        = 1 * (1 - emi • Sc) - (ei • Scᴴ) * (1 - emi • Sc) := sub_mul _ _ _
      _ = (1 - emi • Sc) - ((ei • Scᴴ) * 1 - (ei • Scᴴ) * (emi • Sc)) := by
            rw [one_mul, mul_sub]
      _ = (1 - emi • Sc) - (ei • Scᴴ - (ei * emi) • (Scᴴ * Sc)) := by
            rw [mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 + (ei * emi) • (Scᴴ * Sc) - ei • Scᴴ - emi • Sc := by abel
  have hcross : ei • Scᴴ + emi • Sc =
      (Real.cos θ : ℂ) • (Sc + Scᴴ) - (Complex.I * (Real.sin θ : ℂ)) • (Sc - Scᴴ) := by
    have hs : (Real.cos θ : ℂ) • (Sc + Scᴴ) - (Complex.I * (Real.sin θ : ℂ)) • (Sc - Scᴴ) =
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) • Scᴴ +
          ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) • Sc := by
      simp only [smul_add, smul_sub, add_smul, sub_smul]; abel
    have hei : ei = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      dsimp only [ei]; rw [mul_comm Complex.I _, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]; ring
    have hemi : emi = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      dsimp only [emi]; rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]; ring
    rw [hs, hei, hemi]
  rw [hprod, cexp_I_mul_mul_neg θ, one_smul]
  have hsub : 1 + Scᴴ * Sc - ei • Scᴴ - emi • Sc = 1 + Scᴴ * Sc - (ei • Scᴴ + emi • Sc) := by
    abel
  rw [hsub, hcross, toComplexMatrix_add, toComplexMatrix_one, toComplexMatrix_mul,
    toComplexMatrix_conjTranspose, toComplexMatrix_add, toComplexMatrix_sub,
    ← toComplexMatrix_conjTranspose]
  simp only [Sc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end SymbolExpansion

/-! ### 2. Gallavotti–Cohen Symmetries -/

section GallavottiCohenSymmetries

/-- Symbol reflection symmetry `F_{-λ-1}(θ) = F_λ(2π - θ)`. -/
theorem eprSymbolMatrix_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    eprSymbolMatrix S (-lam - 1) θ = eprSymbolMatrix S lam (2 * Real.pi - θ) := by
  rw [eprSymbolMatrix_trig, eprSymbolMatrix_trig, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  have hcoeff : Complex.I * (2 * ((-lam - 1 : ℝ) : ℂ) + 1) * (Real.sin θ : ℂ) =
      Complex.I * (2 * (lam : ℂ) + 1) * ((-Real.sin θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoeff]

/-- Rayleigh-infimum reflection symmetry `f_{-λ-1} = f_λ`. -/
theorem symbolInf_epr_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    symbolInf S 0 (eprCross S) (-lam - 1) = symbolInf S 0 (eprCross S) lam := by
  rw [symbolInf_def, symbolInf_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, ⟨h0, h2π⟩, rfl⟩
    refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← eprSymbolMatrix_def, ← eprSymbolMatrix_def, eprSymbolMatrix_symm]
  · rintro ⟨θ, ⟨h0, h2π⟩, rfl⟩
    refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_⟩
    have hsym := eprSymbolMatrix_symm S lam (2 * Real.pi - θ)
    rw [sub_sub_cancel] at hsym
    rw [← eprSymbolMatrix_def, ← eprSymbolMatrix_def, hsym]

/-- Asymptotic CGF reflection symmetry `φ(-λ - 1) = φ(λ)`. -/
theorem asymptoticCGF_epr_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    asymptoticCGF S 0 (eprCross S) (-lam - 1) = asymptoticCGF S 0 (eprCross S) lam := by
  rw [asymptoticCGF_def, asymptoticCGF_def]
  have hfun : (fun θ : ℝ ↦ Real.log (symbolMatrix S 0 (eprCross S) (-lam - 1) θ).det.re) =
      fun θ ↦ Real.log (symbolMatrix S 0 (eprCross S) lam (2 * Real.pi - θ)).det.re := by
    ext θ; rw [← eprSymbolMatrix_def, eprSymbolMatrix_symm, eprSymbolMatrix_def]
  rw [hfun, intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.log (symbolMatrix S 0 (eprCross S) lam θ).det.re) (2 * Real.pi),
    sub_zero, sub_self]

/-- Inverse-symbol Fourier coefficient reflection symmetry `Φ_{-λ-1}(n) = Φ_λ(-n)`. -/
theorem invSymbolFourier_epr_symm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ) :
    invSymbolFourier S 0 (eprCross S) (-lam - 1) n =
      invSymbolFourier S 0 (eprCross S) lam (-n) := by
  ext a b
  rw [invSymbolFourier_apply, invSymbolFourier_apply]
  congr 1
  have hfun :
      (fun θ : ℝ ↦
        (symbolMatrix S 0 (eprCross S) (-lam - 1) θ)⁻¹ a b *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦
        (symbolMatrix S 0 (eprCross S) lam (2 * Real.pi - θ))⁻¹ a b *
          Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ)) := by
    ext θ
    rw [← eprSymbolMatrix_def, eprSymbolMatrix_symm, eprSymbolMatrix_def]
    congr 1
    have hsplit : -Complex.I * ((-n : ℤ) : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (θ : ℂ) + (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hfun, intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (symbolMatrix S 0 (eprCross S) lam θ)⁻¹ a b *
      Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ))) (2 * Real.pi),
    sub_zero, sub_self]

private lemma invSymbolFourier_neg_eq_conjTranspose {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ)
    (hU : U.IsSymm) (lam : ℝ) (n : ℤ) :
    invSymbolFourier S U V lam (-n) = (invSymbolFourier S U V lam n)ᴴ := by
  ext a b
  rw [conjTranspose_apply, invSymbolFourier_apply, invSymbolFourier_apply, RCLike.star_def,
    map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
  congr 1
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  have hHerm : ((symbolMatrix S U V lam θ)⁻¹).IsHermitian :=
    (isHermitian_symbolMatrix hU lam θ).inv
  have hinv : starRingEnd ℂ ((symbolMatrix S U V lam θ)⁻¹ b a) =
      (symbolMatrix S U V lam θ)⁻¹ a b := by
    simpa [conjTranspose_apply, RCLike.star_def] using congr_fun₂ hHerm.eq a b
  rw [hinv, show (starRingEnd ℂ) (-Complex.I * (n : ℂ) * (θ : ℂ)) =
    -Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) by simp]

/-- Inverse-symbol Fourier coefficient adjoint reflection symmetry `Φ_{-λ-1}(n) = Φ_λ(n)ᴴ`. -/
theorem invSymbolFourier_epr_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ) :
    invSymbolFourier S 0 (eprCross S) (-lam - 1) n =
      (invSymbolFourier S 0 (eprCross S) lam n)ᴴ :=
  (invSymbolFourier_epr_symm_neg S lam n).trans
    (invSymbolFourier_neg_eq_conjTranspose S 0 (eprCross S) isSymm_zero lam n)

private lemma conjTranspose_driftCross_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    (toComplexMatrix (S + lam • eprCross S))ᴴ =
      toComplexMatrix (S + (-lam - 1) • eprCross S) := by
  rw [toComplexMatrix_conjTranspose]
  congr 1
  rw [eprCross_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  ring

/-- Auxiliary matrix reflection symmetry `H_{-λ-1} = K_λᴴ`. -/
theorem techH_epr_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    techH S 0 (eprCross S) (-lam - 1) = (techK S 0 (eprCross S) lam)ᴴ := by
  rw [techH_def, techK_def, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    conjTranspose_driftCross_symm, invSymbolFourier_epr_symm]

/-- Auxiliary matrix reflection symmetry `K_{-λ-1} = H_λᴴ`. -/
theorem techK_epr_symm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    techK S 0 (eprCross S) (-lam - 1) = (techH S 0 (eprCross S) lam)ᴴ := by
  have h := congrArg Matrix.conjTranspose (techH_epr_symm S (-lam - 1))
  rw [conjTranspose_conjTranspose, show -(-lam - 1 : ℝ) - 1 = lam by ring] at h
  exact h.symm

private lemma boundaryLeft_conjTranspose_epr_symm {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (lam : ℝ) :
    (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) (-lam - 1))ᴴ =
      boundaryRight S 0 (eprRight S S₀) (eprCross S) lam := by
  have hlead : S₀⁻¹ + Sᵀ * S - (-lam - 1) • eprLeft S S₀ = 1 - lam • eprRight S S₀ := by
    rw [eprLeft_def, eprRight_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  have hlead_herm : (toComplexMatrix (1 - lam • eprRight S S₀)).IsHermitian := by
    rw [Matrix.IsHermitian, toComplexMatrix_conjTranspose]
    congr 1
    exact (Matrix.isSymm_one.sub ((isSymm_eprRight hS₀).smul lam)).eq
  have hPhi0 : (invSymbolFourier S 0 (eprCross S) (-lam - 1) 0)ᴴ =
      invSymbolFourier S 0 (eprCross S) lam 0 := by
    rw [invSymbolFourier_epr_symm, conjTranspose_conjTranspose]
  have hH_inv : ((techH S 0 (eprCross S) (-lam - 1))⁻¹)ᴴ = (techK S 0 (eprCross S) lam)⁻¹ := by
    rw [techH_epr_symm, Matrix.conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
  rw [boundaryLeft_def, boundaryRight_def, hlead, conjTranspose_sub, hlead_herm.eq,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_driftCross_symm, show (-(-lam - 1 : ℝ) - 1) = lam by ring, hPhi0, hH_inv,
    show toComplexMatrix (S + (-lam - 1) • eprCross S) =
      (toComplexMatrix (S + lam • eprCross S))ᴴ from (conjTranspose_driftCross_symm S lam).symm]
  simp only [Matrix.mul_assoc]

/-- Left-to-right boundary reflection `L_{-λ-1} = R_λ`. -/
theorem boundaryLeft_epr_symm {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {lam : ℝ} (hf : 0 < symbolInf S 0 (eprCross S) lam) :
    boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) (-lam - 1) =
      boundaryRight S 0 (eprRight S S₀) (eprCross S) lam := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd.ne'⟩
    have hR_herm := (lem_tech (L := eprLeft S S₀) (U := 0) (R := eprRight S S₀) (V := eprCross S)
      hS₀ (isSymm_eprLeft (S := S) hS₀) isSymm_zero (isSymm_eprRight (S := S) hS₀) hf).2.2
    have h1 := congrArg Matrix.conjTranspose (boundaryLeft_conjTranspose_epr_symm (S := S) hS₀ lam)
    rw [conjTranspose_conjTranspose, hR_herm.eq] at h1
    exact h1

/-- Right-to-left boundary reflection `R_{-λ-1} = L_λ`. -/
theorem boundaryRight_epr_symm {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    {lam : ℝ} (hf : 0 < symbolInf S 0 (eprCross S) lam) :
    boundaryRight S 0 (eprRight S S₀) (eprCross S) (-lam - 1) =
      boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam := by
  have hf' : 0 < symbolInf S 0 (eprCross S) (-lam - 1) := by rwa [symbolInf_epr_symm]
  simpa [show -(-lam - 1 : ℝ) - 1 = lam by ring] using
    (boundaryLeft_epr_symm (S := S) hS₀ hf').symm

/-- Reflection invariance of the entropy-production effective domain: `-λ - 1 ∈ Λ ↔ λ ∈ Λ`. -/
theorem mem_effectiveDomainSet_epr_symm {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (lam : ℝ) :
    -lam - 1 ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ↔
      lam ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
  have himp : ∀ t : ℝ,
      t ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) →
        -t - 1 ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
    intro t ht
    rw [mem_effectiveDomainSet_iff] at ht ⊢
    obtain ⟨hf, hL_pd, hR_pd⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · rwa [symbolInf_epr_symm]
    · rwa [boundaryLeft_epr_symm hS₀ hf]
    · rwa [boundaryRight_epr_symm hS₀ hf]
  refine ⟨fun h ↦ ?_, himp lam⟩
  have h' := himp (-lam - 1) h
  rwa [show -(-lam - 1 : ℝ) - 1 = lam by ring] at h'

private lemma ereal_le_neg_sub_one_iff {x y : EReal} : x ≤ -y - 1 ↔ y ≤ -x - 1 := by
  induction x using EReal.rec <;> induction y using EReal.rec <;>
    first
    | (simp [← EReal.coe_one, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; done)
    | (
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma ereal_neg_sub_one_le_iff {x y : EReal} : -x - 1 ≤ y ↔ -y - 1 ≤ x := by
  induction x using EReal.rec <;> induction y using EReal.rec <;>
    first
    | (simp [← EReal.coe_one, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; done)
    | (
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma ereal_neg_sub_one_eq_iff {a b : EReal} : a = -b - 1 ↔ b = -a - 1 := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    first
    | (simp [← EReal.coe_one, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; done)
    | (
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma ereal_neg_sub_one_lt_iff {a : EReal} {t : ℝ} :
    -a - 1 < (t : EReal) ↔ ((-t - 1 : ℝ) : EReal) < a := by
  induction a using EReal.rec <;>
    first
    | (simp [← EReal.coe_one, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; done)
    | (
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma ereal_lt_neg_sub_one_iff {b : EReal} {t : ℝ} :
    (t : EReal) < -b - 1 ↔ b < ((-t - 1 : ℝ) : EReal) := by
  induction b using EReal.rec <;>
    first
    | (simp [← EReal.coe_one, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]; done)
    | (
      rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Endpoint reflection symmetry `λ_- = -λ_+ - 1`. -/
theorem eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) :
    eprLambdaMinus S S₀ = -eprLambdaPlus S S₀ - 1 := by
  rw [eprLambdaMinus_def, eprLambdaPlus_def, lambdaMinus_def, lambdaPlus_def]
  refine le_antisymm ?_ ?_
  · rw [ereal_le_neg_sub_one_iff]
    refine sSup_le fun _ ⟨lam, hlam, h⟩ ↦ ?_
    subst h
    rw [ereal_le_neg_sub_one_iff]
    have hmem := (mem_effectiveDomainSet_epr_symm hS₀ lam).mpr hlam
    have hle : sInf (((↑) : ℝ → EReal) ''
        effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S)) ≤
        ((-lam - 1 : ℝ) : EReal) :=
      sInf_le ⟨-lam - 1, hmem, rfl⟩
    exact hle.trans_eq (by rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub])
  · refine le_sInf fun _ ⟨lam, hlam, h⟩ ↦ ?_
    subst h
    rw [ereal_neg_sub_one_le_iff]
    have hmem := (mem_effectiveDomainSet_epr_symm hS₀ lam).mpr hlam
    have hle : ((-lam - 1 : ℝ) : EReal) ≤
        sSup (((↑) : ℝ → EReal) ''
          effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S)) :=
      le_sSup ⟨-lam - 1, hmem, rfl⟩
    exact (by rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub] :
      -(lam : EReal) - 1 = ((-lam - 1 : ℝ) : EReal)).trans_le hle

private lemma mem_openEffectiveDomain_epr_symm {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (lam : ℝ) :
    -lam - 1 ∈ openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ↔
      lam ∈ openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
  have heq : eprLambdaMinus S S₀ = -eprLambdaPlus S S₀ - 1 :=
    eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one hS₀
  have heq' : eprLambdaPlus S S₀ = -eprLambdaMinus S S₀ - 1 := ereal_neg_sub_one_eq_iff.mp heq
  rw [eprLambdaMinus_def] at heq heq'
  rw [eprLambdaPlus_def] at heq heq'
  rw [mem_openEffectiveDomain_iff, mem_openEffectiveDomain_iff]
  have hL1 : lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) <
      ((-lam - 1 : ℝ) : EReal) ↔
      (lam : EReal) < lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
    rw [heq, ereal_neg_sub_one_lt_iff, show -(-lam - 1 : ℝ) - 1 = lam by ring]
  have hR1 : ((-lam - 1 : ℝ) : EReal) <
      lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ↔
      lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) < (lam : EReal) := by
    rw [heq', ereal_lt_neg_sub_one_iff, show -(-lam - 1 : ℝ) - 1 = lam by ring]
  rw [hL1, hR1, and_comm]

private lemma eprRateFunction_neg_le {d : ℕ} [NeZero d] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (u : ℝ) :
    ((eprRateFunction S S₀ (-u) : ℝ≥0∞) : EReal) ≤
      ((eprRateFunction S S₀ u : ℝ≥0∞) : EReal) + (u : EReal) := by
  by_cases htop : eprRateFunction S S₀ u = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  · have hL := isSymm_eprLeft (S := S) hS₀
    have hR := isSymm_eprRight (S := S) hS₀
    have h0_mem :
        (0 : ℝ) ∈ openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) :=
      zero_mem_openEffectiveDomain hS hS₀ hL isSymm_zero hR
    have hm1_mem : (-1 : ℝ) ∈
        openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
      simpa using (mem_openEffectiveDomain_epr_symm hS₀ 0).mpr h0_mem
    have hphi0 : asymptoticCGF S 0 (eprCross S) 0 = 0 := asymptoticCGF_zero hS
    have hphim1 : asymptoticCGF S 0 (eprCross S) (-1) = 0 := by
      simpa using (asymptoticCGF_epr_symm S 0).trans hphi0
    set r : ℝ := (eprRateFunction S S₀ u).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hcoe_r : (ENNReal.ofReal r : ℝ≥0∞) = eprRateFunction S S₀ u :=
      ENNReal.ofReal_toReal htop
    have hm_u_le : -u ≤ r := by
      have hle : ENNReal.ofReal (-u) ≤ eprRateFunction S S₀ u := by
        rw [eprRateFunction_def, rateFunction_def]
        refine le_sSup ⟨-1, hm1_mem, ?_⟩
        dsimp only
        rw [hphim1, mul_neg_one, sub_zero]
      rw [← hcoe_r, ENNReal.ofReal_le_ofReal_iff hr_nn] at hle
      exact hle
    have hru_nn : 0 ≤ r + u := by linarith
    have hle_ofReal : eprRateFunction S S₀ (-u) ≤ ENNReal.ofReal (r + u) := by
      rw [eprRateFunction_def, rateFunction_def]
      refine sSup_le ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hlam' : -lam - 1 ∈
          openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) :=
        (mem_openEffectiveDomain_epr_symm hS₀ lam).mpr hlam
      have hle_lam :
          ENNReal.ofReal (u * (-lam - 1) - asymptoticCGF S 0 (eprCross S) (-lam - 1)) ≤
            eprRateFunction S S₀ u := by
        rw [eprRateFunction_def, rateFunction_def]
        exact le_sSup ⟨-lam - 1, hlam', rfl⟩
      rw [← hcoe_r, ENNReal.ofReal_le_ofReal_iff hr_nn] at hle_lam
      rw [asymptoticCGF_epr_symm] at hle_lam
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ((eprRateFunction S S₀ (-u) : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal (r + u) : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_ofReal
      _ = ((r + u : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hru_nn]
      _ = ((r : ℝ) : EReal) + (u : EReal) := EReal.coe_add r u
      _ = ((eprRateFunction S S₀ u : ℝ≥0∞) : EReal) + (u : EReal) := by
            rw [EReal.coe_ennreal_toReal htop]

/-- Gallavotti–Cohen fluctuation symmetry `I(-w) = I(w) + w` for the entropy-production rate
function. -/
theorem eprRateFunction_symm {d : ℕ} [NeZero d] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (w : ℝ) :
    ((eprRateFunction S S₀ (-w) : ℝ≥0∞) : EReal) =
      ((eprRateFunction S S₀ w : ℝ≥0∞) : EReal) + (w : EReal) := by
  refine le_antisymm (eprRateFunction_neg_le hS hS₀ w) ?_
  have h2 := eprRateFunction_neg_le hS hS₀ (-w)
  rw [neg_neg] at h2
  have h3 := add_le_add_left h2 (w : EReal)
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h3

/-- Finite-value corollary of `eprRateFunction_symm`. -/
theorem eprRateFunction_symm_toReal {d : ℕ} [NeZero d] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) {w : ℝ} (hw : eprRateFunction S S₀ w ≠ ⊤) :
    eprRateFunction S S₀ (-w) ≠ ⊤ ∧
      (eprRateFunction S S₀ (-w)).toReal = (eprRateFunction S S₀ w).toReal + w := by
  have hsym := eprRateFunction_symm hS hS₀ w
  rw [← EReal.coe_ennreal_toReal hw, ← EReal.coe_add] at hsym
  have hne : eprRateFunction S S₀ (-w) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hsym
    exact EReal.top_ne_coe _ hsym
  rw [← EReal.coe_ennreal_toReal hne, EReal.coe_eq_coe_iff] at hsym
  exact ⟨hne, hsym⟩

end GallavottiCohenSymmetries

/-! ### 3. Theorem 1.2: Large Deviation Principle for Entropy Production -/

section TheoremEPR

/-- For a `d`-dimensional (`d ≥ 1`) centered stable Gauss–Markov chain with positive-definite
initial covariance `S₀`, the entropy production rate `e_N` satisfies a large deviation principle
with speed `N⁻¹` and convex good rate function `eprRateFunction S S₀` obeying the Gallavotti–Cohen
symmetries `λ_- = -λ_+ - 1` and `I(-w) = I(w) + w`. -/
theorem thm_ldp_eN {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef) :
    eprLambdaMinus S S₀ < 0 ∧
      0 < eprLambdaPlus S S₀ ∧
      ConvexOn ℝ≥0 Set.univ (eprRateFunction S S₀) ∧
      IsGoodRateFunction (eprRateFunction S S₀) ∧
      HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
        (fun N : ℕ ↦ P.map (entropyProductionRate X P N)) (eprRateFunction S S₀) ∧
      eprLambdaMinus S S₀ = -eprLambdaPlus S S₀ - 1 ∧
      ∀ w : ℝ,
        ((eprRateFunction S S₀ (-w) : ℝ≥0∞) : EReal) =
          ((eprRateFunction S S₀ w : ℝ≥0∞) : EReal) + (w : EReal) := by
  have hL := isSymm_eprLeft (S := S) hS₀
  have hR := isSymm_eprRight (S := S) hS₀
  obtain ⟨hlam_m, hlam_p, hconv, hgood, hldp_W⟩ :=
    thm_main (V := eprCross S) hchain hS hS₀ hL isSymm_zero hR
  rw [← eprLambdaMinus_def] at hlam_m
  rw [← eprLambdaPlus_def] at hlam_p
  rw [← funext (eprRateFunction_def S S₀)] at hconv hgood hldp_W
  have hldp_eN : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ P.map (entropyProductionRate X P N)) (eprRateFunction S S₀) := by
    rw [hasLDP_inv_nat_iff_succ]
    have hldp_W_succ := (hasLDP_inv_nat_iff_succ _ _).mp hldp_W
    have heq_succ :
        (fun n : ℕ ↦ P.map (fun ω ↦
          quadraticFunctional (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) X (n + 1) ω /
            ((n + 1 : ℕ) : ℝ))) =
        (fun n : ℕ ↦ P.map (entropyProductionRate X P (n + 1))) := by
      funext n
      exact (map_entropyProductionRate_eq hchain hS₀ (Nat.succ_pos n)).symm
    rwa [heq_succ] at hldp_W_succ
  exact ⟨hlam_m, hlam_p, hconv, hgood, hldp_eN,
    eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one hS₀,
    fun w ↦ eprRateFunction_symm hS hS₀ w⟩

/-- Interior/closure large deviation bounds for `entropyProductionRate X P N` implied by
`thm_ldp_eN` for arbitrary subsets `B ⊆ ℝ`. -/
theorem thm_ldp_eN_borel_bounds {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    {B : Set ℝ} :
    -((⨅ w ∈ interior B, eprRateFunction S S₀ w : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (entropyProductionRate X P N)) B)) atTop ∧
    limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (entropyProductionRate X P N)) B)) atTop ≤
      -((⨅ w ∈ closure B, eprRateFunction S S₀ w : ℝ≥0∞) : EReal) :=
  hasLDP_borel_bounds (thm_ldp_eN hchain hS hS₀).2.2.2.2.1

end TheoremEPR

/-! ### 4. Example 1.2: Symmetric Drift Matrix -/

section SymmetricDriftExample

/-- Similarity-diagonal matrix `Δ := (Σ_s - Σ₀)(Σ_s + Σ₀)⁻¹` characterizing the effective
entropy-production domain when `S` is symmetric. -/
def eprSymDelta {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (stationaryCov S - S₀) * (stationaryCov S + S₀)⁻¹

/-- Definitional expansion of `eprSymDelta`. -/
theorem eprSymDelta_def {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ) :
    eprSymDelta S S₀ = (stationaryCov S - S₀) * (stationaryCov S + S₀)⁻¹ := by
  rfl

private lemma imaginary_diag_zero_of_isSymm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) {Γ : Matrix (Fin d) (Fin d) ℂ} {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hdiag_conj : Γ * (toComplexMatrix S)ᴴ * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) - (β k : ℂ) * Complex.I) :
    ∀ k : Fin d, β k = 0 := by
  have hS_herm : (toComplexMatrix S)ᴴ = toComplexMatrix S := by
    rw [toComplexMatrix_conjTranspose, hSymm.eq]
  rw [hS_herm, hdiag] at hdiag_conj
  intro k
  have hk := congrArg Complex.im (congr_fun₂ hdiag_conj k k)
  simp only [Matrix.diagonal_apply_eq] at hk
  have him1 : ((α k : ℂ) + (β k : ℂ) * Complex.I).im = β k := by simp
  have him2 : ((α k : ℂ) - (β k : ℂ) * Complex.I).im = -β k := by simp
  rw [him1, him2] at hk
  linarith

private lemma eprNormalRho_sym {α lam : ℝ} :
    eprNormalRho α 0 lam = 2 * |α| / (1 + α ^ 2) := by
  rw [eprNormalRho_def]
  simp [Real.sqrt_sq_eq_abs]

private lemma one_sub_eprNormalRho_sym {α lam : ℝ} :
    (1 + α ^ 2) * (1 - eprNormalRho α 0 lam) = (1 - |α|) ^ 2 := by
  rw [eprNormalRho_sym]
  have hden : 1 + α ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  rw [sub_sq, sq_abs]
  ring

private lemma sqrt_one_sub_eprNormalRho_sq_sym {α lam : ℝ} (hα : α ^ 2 < 1) :
    Real.sqrt (1 - eprNormalRho α 0 lam ^ 2) = (1 - α ^ 2) / (1 + α ^ 2) := by
  rw [eprNormalRho_sym]
  have hden : 1 + α ^ 2 ≠ 0 := by positivity
  have hid : 1 - (2 * |α| / (1 + α ^ 2)) ^ 2 = ((1 - α ^ 2) / (1 + α ^ 2)) ^ 2 := by
    field_simp [hden]
    rw [sq_abs]
    ring
  rw [hid, Real.sqrt_sq]
  exact div_nonneg (sub_nonneg.mpr hα.le) (by positivity)

/-- Closed-form Rayleigh infimum `f_λ = (1 - ρ(S))² > 0` for a stable symmetric drift matrix
`S`. -/
theorem symbolInf_epr_sym {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (lam : ℝ) :
    symbolInf S 0 (eprCross S) lam = (1 - (realMatrixSpectralRadius S).toReal) ^ 2 ∧
      0 < symbolInf S 0 (eprCross S) lam := by
  have hnorm : Sᵀ * S = S * Sᵀ := by rw [hSymm.eq]
  obtain ⟨Γ, hΓ, α, β, hdiag, hdiag_conj, hstab, _⟩ :=
    exists_unitary_diag_of_normal_drift hnorm hS
  have hβ : ∀ k : Fin d, β k = 0 := imaginary_diag_zero_of_isSymm hSymm hdiag hdiag_conj
  have hdiag0 : Γ * toComplexMatrix S * star Γ = Matrix.diagonal fun k ↦ (α k : ℂ) := by
    rw [hdiag]; congr 1; ext k; rw [hβ k]; simp
  obtain ⟨hsr, hsr_top⟩ := realMatrixSpectralRadius_of_unitary_diag hΓ hdiag0
  have hnorm_α : ∀ k : Fin d, ‖(α k : ℂ)‖ = |α k| := fun k ↦ Complex.norm_real (α k)
  simp_rw [hnorm_α] at hsr
  have hlt : realMatrixSpectralRadius S < 1 := by
    rw [realMatrixSpectralRadius_def]; exact (isStableDrift_iff S).mp hS
  have hsr_lt_one : (realMatrixSpectralRadius S).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hsr_top.ne ENNReal.one_ne_top).mpr hlt
  have hinf_eq :
      symbolInf S 0 (eprCross S) lam = (1 - (realMatrixSpectralRadius S).toReal) ^ 2 := by
    rw [symbolInf_epr_normal hΓ hdiag lam]
    simp only [hβ, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_sub_eprNormalRho_sym]
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |α k|)
    refine le_antisymm ?_ ?_
    · rw [hsr, hk₀]
      exact Finset.inf'_le (fun k ↦ (1 - |α k|) ^ 2) (Finset.mem_univ k₀)
    · rw [Finset.le_inf'_iff]
      intro k _
      have hk_le : |α k| ≤ (realMatrixSpectralRadius S).toReal := by
        rw [hsr]; exact Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ k)
      have h0_le : 0 ≤ 1 - (realMatrixSpectralRadius S).toReal := sub_nonneg.mpr hsr_lt_one.le
      have hle_sub : 1 - (realMatrixSpectralRadius S).toReal ≤ 1 - |α k| :=
        sub_le_sub_left hk_le 1
      nlinarith
  refine ⟨hinf_eq, ?_⟩
  rw [hinf_eq]
  exact sq_pos_of_pos (sub_pos.mpr hsr_lt_one)

/-- Vanishing of the asymptotic cumulant generating function `φ(λ) = 0` for a stable symmetric
drift matrix `S`. -/
theorem asymptoticCGF_epr_sym {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (lam : ℝ) :
    asymptoticCGF S 0 (eprCross S) lam = 0 := by
  have hepr : eprCross S = 0 := by rw [eprCross_def, hSymm.eq, sub_self]
  have hsym : ∀ θ : ℝ, symbolMatrix S 0 (eprCross S) lam θ = symbolMatrix S 0 0 0 θ :=
    fun θ ↦ by
      rw [hepr, symbolMatrix_def, symbolMatrix_def, toComplexMatrix_zero]
      simp only [conjTranspose_zero, smul_zero, add_zero, sub_zero]
  rw [asymptoticCGF_def, show (fun θ ↦ Real.log (symbolMatrix S 0 (eprCross S) lam θ).det.re) =
      fun θ ↦ Real.log (symbolMatrix S 0 0 0 θ).det.re from
    funext fun θ ↦ by rw [hsym θ], ← asymptoticCGF_def]
  exact asymptoticCGF_zero hS

private lemma boundaryLeft_epr_stationary_sym {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (lam : ℝ) :
    boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam =
      toComplexMatrix (stationaryCov S)⁻¹ := by
  have hnorm : Sᵀ * S = S * Sᵀ := by rw [hSymm.eq]
  obtain ⟨Γ, hΓ, α, β, hdiag, hdiag_conj, hstab, hdiag_cov⟩ :=
    exists_unitary_diag_of_normal_drift hnorm hS
  have hβ : ∀ k : Fin d, β k = 0 := imaginary_diag_zero_of_isSymm hSymm hdiag hdiag_conj
  have hinf : 0 < symbolInf S 0 (eprCross S) lam := (symbolInf_epr_sym hS hSymm lam).2
  have hϱ := (symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp hinf
  have hM := eprNormalM_conj_diag hΓ hdiag hS hϱ
  refine conj_unitary_inj hΓ ?_
  rw [hM, hdiag_cov]
  congr 1; ext k
  have hk_sq : α k ^ 2 < 1 := by simpa [hβ k] using hstab k
  simp only [hβ k, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero]
  rw [sqrt_one_sub_eprNormalRho_sq_sym hk_sq]
  have hden : 1 + α k ^ 2 ≠ 0 := by positivity
  congr 1; field_simp [hden]; ring

/-- Closed-form left boundary matrix `L_λ = (λ + 1) Σ₀⁻¹ - λ Σ_s⁻¹` for a stable symmetric
drift matrix `S`. -/
theorem boundaryLeft_epr_sym {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (lam : ℝ) :
    boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam =
      toComplexMatrix ((lam + 1) • S₀⁻¹ - lam • (stationaryCov S)⁻¹) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd.ne'⟩
    rw [boundaryLeft_epr_eq, boundaryLeft_epr_stationary_sym hS hSymm lam,
      ← toComplexMatrix_smul, ← toComplexMatrix_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Closed-form right boundary matrix `R_λ = (λ + 1) Σ_s⁻¹ - λ Σ₀⁻¹` for a stable symmetric
drift matrix `S`. -/
theorem boundaryRight_epr_sym {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS : IsStableDrift S) (hSymm : S.IsSymm) (lam : ℝ) :
    boundaryRight S 0 (eprRight S S₀) (eprCross S) lam =
      toComplexMatrix ((lam + 1) • (stationaryCov S)⁻¹ - lam • S₀⁻¹) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd.ne'⟩
    have hnorm : Sᵀ * S = S * Sᵀ := by rw [hSymm.eq]
    have hinf := (symbolInf_epr_sym hS hSymm lam).2
    rw [boundaryRight_epr_eq_of_symbolInf_pos S₀ hnorm hS hinf,
      boundaryLeft_epr_stationary_sym hS hSymm lam, ← toComplexMatrix_smul,
      ← toComplexMatrix_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma neZero_of_ne_matrix {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hne : A ≠ B) :
    NeZero d := by
  refine ⟨fun hd ↦ hne ?_⟩
  subst hd
  exact Subsingleton.elim _ _

private lemma posDef_half_sum_inv {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) :
    ((1 / 2 : ℝ) • (S₀⁻¹ + (stationaryCov S)⁻¹)).PosDef := by
  have hStat := posDef_stationaryCov hS
  exact (hS₀.inv.add hStat.inv).smul (by norm_num : (0 : ℝ) < 1 / 2)

private lemma symm_B_of_GL {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ((1 / 2 : ℝ) • ((A : Matrix (Fin d) (Fin d) ℝ)⁻¹ * (S₀⁻¹ - (stationaryCov S)⁻¹) *
      ((A : Matrix (Fin d) (Fin d) ℝ)ᵀ)⁻¹)).IsSymm := by
  have hStat := posDef_stationaryCov hS
  have hdiff : (S₀⁻¹ - (stationaryCov S)⁻¹).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact hS₀.inv.isHermitian.sub hStat.inv.isHermitian
  have hinv_tr : (((A : Matrix (Fin d) (Fin d) ℝ)ᵀ)⁻¹)ᵀ =
      (A : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hmul : ((A : Matrix (Fin d) (Fin d) ℝ)⁻¹ * (S₀⁻¹ - (stationaryCov S)⁻¹) *
      ((A : Matrix (Fin d) (Fin d) ℝ)ᵀ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hinv_tr, hdiff.eq,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  exact hmul.smul (1 / 2 : ℝ)

private lemma conj_B_eq_eprSymDelta {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    {A : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hA : (A : Matrix (Fin d) (Fin d) ℝ) * (A : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      (1 / 2 : ℝ) • (S₀⁻¹ + (stationaryCov S)⁻¹)) :
    let Am : Matrix (Fin d) (Fin d) ℝ := A
    let B : Matrix (Fin d) (Fin d) ℝ :=
      (1 / 2 : ℝ) • (Am⁻¹ * (S₀⁻¹ - (stationaryCov S)⁻¹) * (Amᵀ)⁻¹)
    let P : Matrix (Fin d) (Fin d) ℝ := stationaryCov S * Am
    IsUnit P ∧ P * B * P⁻¹ = eprSymDelta S S₀ := by
  intro Am B P
  have hStat := posDef_stationaryCov hS
  have hu_Am : IsUnit Am := A.isUnit
  have hu_Am_det : IsUnit Am.det := (Matrix.isUnit_iff_isUnit_det Am).mp hu_Am
  have hu_AmT_det : IsUnit (Amᵀ).det := by simpa [Matrix.det_transpose] using hu_Am_det
  have hu_stat : IsUnit (stationaryCov S) := hStat.isUnit
  have hu_S₀ : IsUnit S₀ := hS₀.isUnit
  have hu_sum : IsUnit (stationaryCov S + S₀) := (hStat.add hS₀).isUnit
  have hu_sum_inv : IsUnit (S₀⁻¹ + (stationaryCov S)⁻¹) := (hS₀.inv.add hStat.inv).isUnit
  have hu_P : IsUnit P := hu_stat.mul hu_Am
  have hAm_inv_mul : Am * Am⁻¹ = 1 := Matrix.mul_nonsing_inv Am hu_Am_det
  have hAm_mul_inv : Am⁻¹ * Am = 1 := Matrix.nonsing_inv_mul Am hu_Am_det
  have hAmT_inv_mul : (Amᵀ)⁻¹ * Amᵀ = 1 := Matrix.nonsing_inv_mul (Amᵀ) hu_AmT_det
  have hP_inv : P⁻¹ = Am⁻¹ * (stationaryCov S)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc P * (Am⁻¹ * (stationaryCov S)⁻¹)
        = stationaryCov S * (Am * Am⁻¹) * (stationaryCov S)⁻¹ := by simp only [P, Matrix.mul_assoc]
      _ = stationaryCov S * (stationaryCov S)⁻¹ := by rw [hAm_inv_mul, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_stat)
  have hAm_inv_pair : (Amᵀ)⁻¹ * Am⁻¹ = (Am * Amᵀ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc (Am * Amᵀ) * ((Amᵀ)⁻¹ * Am⁻¹)
        = Am * (Amᵀ * (Amᵀ)⁻¹) * Am⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Am * Am⁻¹ := by rw [Matrix.mul_nonsing_inv (Amᵀ) hu_AmT_det, Matrix.mul_one]
      _ = 1 := hAm_inv_mul
  have hT_inv : (Amᵀ)⁻¹ * Am⁻¹ = (2 : ℝ) • (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ := by
    rw [hAm_inv_pair, hA]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_sum_inv)]
  have hAmBAm : Am * B * Am⁻¹ =
      (S₀⁻¹ - (stationaryCov S)⁻¹) * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ := by
    calc Am * B * Am⁻¹
        = (1 / 2 : ℝ) • ((Am * Am⁻¹) * (S₀⁻¹ - (stationaryCov S)⁻¹) * ((Amᵀ)⁻¹ * Am⁻¹)) := by
            dsimp only [B]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) •
            ((S₀⁻¹ - (stationaryCov S)⁻¹) * ((2 : ℝ) • (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹)) := by
            rw [hAm_inv_mul, Matrix.one_mul, hT_inv]
      _ = (S₀⁻¹ - (stationaryCov S)⁻¹) * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ := by
            rw [Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hnum : stationaryCov S * (S₀⁻¹ - (stationaryCov S)⁻¹) * S₀ = stationaryCov S - S₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_stat), Matrix.one_mul,
      Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_S₀), Matrix.mul_one]
  have hden : S₀⁻¹ * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ * (stationaryCov S)⁻¹ =
      (stationaryCov S + S₀)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hfac : stationaryCov S * (S₀⁻¹ + (stationaryCov S)⁻¹) * S₀ = stationaryCov S + S₀ := by
      rw [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_stat), Matrix.one_mul,
        Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_S₀), Matrix.mul_one]
    calc (S₀⁻¹ * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ * (stationaryCov S)⁻¹) * (stationaryCov S + S₀)
        = S₀⁻¹ * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ *
            ((stationaryCov S)⁻¹ * stationaryCov S) * (S₀⁻¹ + (stationaryCov S)⁻¹) * S₀ := by
              rw [← hfac]; simp only [Matrix.mul_assoc]
      _ = S₀⁻¹ * ((S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ * (S₀⁻¹ + (stationaryCov S)⁻¹)) * S₀ := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_stat),
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_sum_inv),
              Matrix.mul_one,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_S₀)]
  refine ⟨hu_P, ?_⟩
  have hS0_id : S₀ * S₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_S₀)
  calc P * B * P⁻¹
      = stationaryCov S * (Am * B * Am⁻¹) * (stationaryCov S)⁻¹ := by
          dsimp only [P]; rw [hP_inv]; simp only [Matrix.mul_assoc]
    _ = stationaryCov S * ((S₀⁻¹ - (stationaryCov S)⁻¹) * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹) *
          (stationaryCov S)⁻¹ := by rw [hAmBAm]
    _ = stationaryCov S * (S₀⁻¹ - (stationaryCov S)⁻¹) * (S₀ * S₀⁻¹) *
          (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ * (stationaryCov S)⁻¹ := by
          rw [hS0_id, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (stationaryCov S * (S₀⁻¹ - (stationaryCov S)⁻¹) * S₀) *
          (S₀⁻¹ * (S₀⁻¹ + (stationaryCov S)⁻¹)⁻¹ * (stationaryCov S)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = eprSymDelta S S₀ := by rw [hnum, hden, eprSymDelta_def]

private lemma realMatrixSpectralRadius_conj_eq {d : ℕ} {P B Δ : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsUnit P) (hconj : P * B * P⁻¹ = Δ) :
    realMatrixSpectralRadius Δ = realMatrixSpectralRadius B := by
  have hPc : IsUnit (toComplexMatrix P) := toComplexMatrix_isUnit hP
  have hPcs : IsUnit (toComplexMatrix P⁻¹) := by
    rw [toComplexMatrix_inv hP]
    exact Matrix.isUnit_nonsing_inv_iff.mpr hPc
  have hconj_c : toComplexMatrix P * toComplexMatrix B * toComplexMatrix P⁻¹ =
      toComplexMatrix Δ := by
    rw [← toComplexMatrix_mul, ← toComplexMatrix_mul, hconj]
  have hPmul : toComplexMatrix P * toComplexMatrix P⁻¹ = 1 := by
    rw [← toComplexMatrix_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      toComplexMatrix_one]
  have hPmul' : toComplexMatrix P⁻¹ * toComplexMatrix P = 1 := by
    rw [← toComplexMatrix_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      toComplexMatrix_one]
  have hspec : spectrum ℂ (toComplexMatrix Δ) = spectrum ℂ (toComplexMatrix B) := by
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff]
    have halg : algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z =
        z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    have hc : toComplexMatrix P *
        (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B) * toComplexMatrix P⁻¹ =
        algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix Δ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, halg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hPmul, hconj_c]
    have hu :
        IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix Δ) ↔
          IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B) := by
      rw [← hc]
      refine ⟨fun h ↦ ?_, fun h ↦ (hPc.mul h).mul hPcs⟩
      have heq : toComplexMatrix P⁻¹ *
          (toComplexMatrix P *
            (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B) *
            toComplexMatrix P⁻¹) * toComplexMatrix P =
          algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B := by
        calc toComplexMatrix P⁻¹ *
              (toComplexMatrix P *
                (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B) *
                toComplexMatrix P⁻¹) * toComplexMatrix P
            = (toComplexMatrix P⁻¹ * toComplexMatrix P) *
                (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B) *
                (toComplexMatrix P⁻¹ * toComplexMatrix P) := by simp only [Matrix.mul_assoc]
          _ = algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - toComplexMatrix B := by
                rw [hPmul', Matrix.one_mul, Matrix.mul_one]
      exact heq ▸ (hPcs.mul h).mul hPc
    rw [hu]
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

private lemma spectralRadius_symm_pos_of_ne_zero {d : ℕ} [NeZero d]
    {B : Matrix (Fin d) (Fin d) ℝ} (hSymm : B.IsSymm) (hne : B ≠ 0) :
    0 < realMatrixSpectralRadius B ∧ realMatrixSpectralRadius B < ⊤ := by
  have hHerm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix (Fin d) (Fin d) ℂ := toComplexMatrix (hHerm.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_mem : (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) ∈
      unitaryGroup (Fin d) ℝ := hHerm.eigenvectorUnitary.2
  have hU : U ∈ unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hm := Matrix.mem_unitaryGroup_iff.mp hU_mem
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm
    rw [Matrix.star_eq_conjTranspose, toComplexMatrix_conjTranspose, ← toComplexMatrix_mul, hm,
      toComplexMatrix_one]
  have hspec_thm : B = (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal hHerm.eigenvalues *
      (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    have hsp := hHerm.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
  have hdiag : star U * toComplexMatrix B * U =
      Matrix.diagonal fun k ↦ (hHerm.eigenvalues k : ℂ) := by
    have hm1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm1
    have hU_hm1 : star U * U = 1 := by
      rw [Matrix.star_eq_conjTranspose, toComplexMatrix_conjTranspose, ← toComplexMatrix_mul, hm1,
        toComplexMatrix_one]
    have hBc : toComplexMatrix B = U * Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k : ℂ)) *
        star U := by
      conv_lhs => rw [hspec_thm]
      rw [toComplexMatrix_mul, toComplexMatrix_mul, Matrix.star_eq_conjTranspose,
        toComplexMatrix_conjTranspose]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    calc star U * toComplexMatrix B * U
        = (star U * U) * Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k : ℂ)) * (star U * U) := by
            rw [hBc]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun k ↦ (hHerm.eigenvalues k : ℂ) := by
            rw [hU_hm1, Matrix.one_mul, Matrix.mul_one]
  have hdiag' : star U * toComplexMatrix B * star (star U) =
      Matrix.diagonal fun k ↦ (hHerm.eigenvalues k : ℂ) := by
    rwa [star_star]
  obtain ⟨hsr_eq, hsr_top⟩ :=
    realMatrixSpectralRadius_of_unitary_diag (star_mem_unitaryGroup hU) hdiag'
  have hex : ∃ k : Fin d, hHerm.eigenvalues k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hdiag0 : Matrix.diagonal hHerm.eigenvalues = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    rw [hspec_thm, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨k₀, hk₀⟩ := hex
  have htoReal_pos : 0 < (realMatrixSpectralRadius B).toReal := by
    rw [hsr_eq]
    refine lt_of_lt_of_le (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hk₀)) ?_
    exact Finset.le_sup' (fun k ↦ ‖(hHerm.eigenvalues k : ℂ)‖) (Finset.mem_univ k₀)
  refine ⟨?_, hsr_top⟩
  rw [← ENNReal.ofReal_toReal hsr_top.ne]
  exact ENNReal.ofReal_pos.mpr htoReal_pos

/-- Strict positivity and finiteness of `ρ(Δ)` whenever `S` is stable and `S₀ ≠ Σ_s`. -/
theorem realMatrixSpectralRadius_eprSymDelta_pos {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S) :
    0 < realMatrixSpectralRadius (eprSymDelta S S₀) ∧
      realMatrixSpectralRadius (eprSymDelta S S₀) < ⊤ := by
  have : NeZero d := neZero_of_ne_matrix hne
  have hStat := posDef_stationaryCov hS
  obtain ⟨A, hA⟩ := (posDef_half_sum_inv hS hS₀).exists_generalLinearGroup_mul_transpose_eq
  let Am : Matrix (Fin d) (Fin d) ℝ := A
  let B : Matrix (Fin d) (Fin d) ℝ :=
    (1 / 2 : ℝ) • (Am⁻¹ * (S₀⁻¹ - (stationaryCov S)⁻¹) * (Amᵀ)⁻¹)
  have hB_symm : B.IsSymm := symm_B_of_GL hS hS₀ A
  have hB_ne : B ≠ 0 := by
    intro h0
    have hdiff : S₀⁻¹ - (stationaryCov S)⁻¹ = 0 := by
      have hu_Am : IsUnit Am := A.isUnit
      have hu_Am_det : IsUnit Am.det := (Matrix.isUnit_iff_isUnit_det Am).mp hu_Am
      have hu_AmT_det : IsUnit (Amᵀ).det := by simpa [Matrix.det_transpose] using hu_Am_det
      have h1 : Am * ((2 : ℝ) • B) * Amᵀ = 0 := by
        rw [h0, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
      have h2 : Am * ((2 : ℝ) • B) * Amᵀ = S₀⁻¹ - (stationaryCov S)⁻¹ := by
        dsimp only [B]
        rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
          Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul (Amᵀ) hu_AmT_det, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Am hu_Am_det, Matrix.one_mul]
      exact h2.symm.trans h1
    apply hne
    have hinv_eq : S₀⁻¹ = (stationaryCov S)⁻¹ := sub_eq_zero.mp hdiff
    have hs0 : (S₀⁻¹)⁻¹ = S₀ :=
      Matrix.nonsing_inv_nonsing_inv S₀ ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀.isUnit)
    have hs_stat : ((stationaryCov S)⁻¹)⁻¹ = stationaryCov S :=
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hStat.isUnit)
    rw [← hs0, ← hs_stat, hinv_eq]
  obtain ⟨hu_P, hconj⟩ := conj_B_eq_eprSymDelta hS hS₀ hA
  rw [realMatrixSpectralRadius_conj_eq hu_P hconj]
  exact spectralRadius_symm_pos_of_ne_zero hB_symm hB_ne

private lemma posDef_boundary_sym_iff_spectralRadius {d : ℕ} [NeZero d]
    {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) (hSymm : S.IsSymm)
    (hS₀ : S₀.PosDef) (lam : ℝ) :
    ((boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ∧
        (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef) ↔
      |2 * lam + 1| * (realMatrixSpectralRadius (eprSymDelta S S₀)).toReal < 1 := by
  obtain ⟨A, hA⟩ := (posDef_half_sum_inv hS hS₀).exists_generalLinearGroup_mul_transpose_eq
  let Am : Matrix (Fin d) (Fin d) ℝ := A
  let B : Matrix (Fin d) (Fin d) ℝ :=
    (1 / 2 : ℝ) • (Am⁻¹ * (S₀⁻¹ - (stationaryCov S)⁻¹) * (Amᵀ)⁻¹)
  have hB_symm : B.IsSymm := symm_B_of_GL hS hS₀ A
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  have hu_Am : IsUnit Am := A.isUnit
  have hu_Am_det : IsUnit Am.det := (Matrix.isUnit_iff_isUnit_det Am).mp hu_Am
  have hu_AmT_det : IsUnit (Amᵀ).det := by simpa [Matrix.det_transpose] using hu_Am_det
  have hAmBAmT : Am * B * Amᵀ = (1 / 2 : ℝ) • (S₀⁻¹ - (stationaryCov S)⁻¹) := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (Amᵀ) hu_AmT_det, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Am hu_Am_det, Matrix.one_mul]
  have hL_eq : Am * (1 + (2 * lam + 1) • B) * Amᵀ =
      (lam + 1) • S₀⁻¹ - lam • (stationaryCov S)⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hA, Matrix.mul_smul, Matrix.smul_mul,
      hAmBAmT, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR_eq : Am * (1 - (2 * lam + 1) • B) * Amᵀ =
      (lam + 1) • (stationaryCov S)⁻¹ - lam • S₀⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA, Matrix.mul_smul, Matrix.smul_mul,
      hAmBAmT, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hL_pd : (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ↔
      (1 - (-(2 * lam + 1)) • B).PosDef := by
    rw [boundaryLeft_epr_sym S₀ hS hSymm lam, toComplexMatrix_def, posDef_map_ofRealHom_iff,
      ← hL_eq, show Am * (1 + (2 * lam + 1) • B) * Amᵀ =
        Am * (1 - (-(2 * lam + 1)) • B) * star Am by
        rw [neg_smul, sub_neg_eq_add, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff hu_Am
  have hR_pd : (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef ↔
      (1 - (2 * lam + 1) • B).PosDef := by
    rw [boundaryRight_epr_sym S₀ hS hSymm lam, toComplexMatrix_def, posDef_map_ofRealHom_iff,
      ← hR_eq, show Amᵀ = star Am from (Matrix.conjTranspose_eq_transpose_of_trivial Am).symm]
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff hu_Am
  rw [hL_pd, hR_pd, hB_herm.posDef_one_sub_smul_iff (-(2 * lam + 1)),
    hB_herm.posDef_one_sub_smul_iff (2 * lam + 1)]
  obtain ⟨hu_P, hconj⟩ := conj_B_eq_eprSymDelta hS hS₀ hA
  have hsr_eq : realMatrixSpectralRadius (eprSymDelta S S₀) = realMatrixSpectralRadius B :=
    realMatrixSpectralRadius_conj_eq hu_P hconj
  have hU_mem : (hB_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) ∈
      unitaryGroup (Fin d) ℝ := hB_herm.eigenvectorUnitary.2
  let Uc : Matrix (Fin d) (Fin d) ℂ := toComplexMatrix (hB_herm.eigenvectorUnitary : Matrix _ _ ℝ)
  have hUc : Uc ∈ unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hm := Matrix.mem_unitaryGroup_iff.mp hU_mem
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm
    rw [Matrix.star_eq_conjTranspose, toComplexMatrix_conjTranspose, ← toComplexMatrix_mul, hm,
      toComplexMatrix_one]
  have hspec_thm : B = (hB_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal hB_herm.eigenvalues *
      (hB_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hB_herm.spectral_theorem
  have hdiag' : star Uc * toComplexMatrix B * star (star Uc) =
      Matrix.diagonal fun k ↦ (hB_herm.eigenvalues k : ℂ) := by
    have hm1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm1
    have hUc_hm1 : star Uc * Uc = 1 := by
      rw [Matrix.star_eq_conjTranspose, toComplexMatrix_conjTranspose, ← toComplexMatrix_mul, hm1,
        toComplexMatrix_one]
    have hBc : toComplexMatrix B = Uc * Matrix.diagonal (fun k ↦ (hB_herm.eigenvalues k : ℂ)) *
        star Uc := by
      conv_lhs => rw [hspec_thm]
      rw [toComplexMatrix_mul, toComplexMatrix_mul, Matrix.star_eq_conjTranspose,
        toComplexMatrix_conjTranspose]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [star_star]
    calc star Uc * toComplexMatrix B * Uc
        = (star Uc * Uc) * Matrix.diagonal (fun k ↦ (hB_herm.eigenvalues k : ℂ)) *
            (star Uc * Uc) := by rw [hBc]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun k ↦ (hB_herm.eigenvalues k : ℂ) := by
            rw [hUc_hm1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hsr_B, _⟩ := realMatrixSpectralRadius_of_unitary_diag (star_mem_unitaryGroup hUc) hdiag'
  have hnorm_ev : ∀ k : Fin d, ‖(hB_herm.eigenvalues k : ℂ)‖ = |hB_herm.eigenvalues k| :=
    fun k ↦ Complex.norm_real _
  simp_rw [hnorm_ev] at hsr_B
  rw [hsr_eq, hsr_B]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |hB_herm.eigenvalues k|)
    rw [hk₀, ← abs_mul]
    rw [abs_lt]
    have h1k := h1 k₀
    have h2k := h2 k₀
    rw [neg_mul] at h1k
    exact ⟨by linarith, by linarith⟩
  · intro h
    have hall : ∀ k : Fin d, |(2 * lam + 1) * hB_herm.eigenvalues k| < 1 := fun k ↦ by
      rw [abs_mul]
      have hk_le : |hB_herm.eigenvalues k| ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |hB_herm.eigenvalues j|) :=
        Finset.le_sup' (fun j ↦ |hB_herm.eigenvalues j|) (Finset.mem_univ k)
      exact (mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)).trans_lt h
    exact ⟨fun k ↦ by rw [neg_mul]; linarith [(abs_lt.mp (hall k)).1],
      fun k ↦ (abs_lt.mp (hall k)).2⟩

/-- Effective domain characterization `λ ∈ Λ ↔ |2λ + 1| ρ(Δ) < 1` for symmetric stable drift. -/
theorem mem_effectiveDomainSet_epr_sym_iff {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S)
    (lam : ℝ) :
    lam ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ↔
      |2 * lam + 1| * (realMatrixSpectralRadius (eprSymDelta S S₀)).toReal < 1 := by
  have : NeZero d := neZero_of_ne_matrix hne
  rw [mem_effectiveDomainSet_iff]
  have hf : 0 < symbolInf S 0 (eprCross S) lam := (symbolInf_epr_sym hS hSymm lam).2
  rw [posDef_boundary_sym_iff_spectralRadius hS hSymm hS₀ lam]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

private lemma realMatrixSpectralRadius_eprSymDelta_toReal_pos {d : ℕ}
    {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hne : S₀ ≠ stationaryCov S) :
    0 < (realMatrixSpectralRadius (eprSymDelta S S₀)).toReal := by
  obtain ⟨hpos, htop⟩ := realMatrixSpectralRadius_eprSymDelta_pos hS hS₀ hne
  exact ENNReal.toReal_pos hpos.ne' htop.ne

private lemma abs_two_mul_add_one_mul_lt_iff {r lam : ℝ} (hr : 0 < r) :
    |2 * lam + 1| * r < 1 ↔ (-1 - r⁻¹) / 2 < lam ∧ lam < (-1 + r⁻¹) / 2 := by
  rw [← lt_div_iff₀ hr, one_div, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Explicit upper effective-domain endpoint `λ_+ = (-1 + ρ(Δ)⁻¹) / 2` for symmetric stable
drift. -/
theorem eprLambdaPlus_sym {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S) :
    eprLambdaPlus S S₀ =
      ((((-1 + ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2 : ℝ)) : EReal) := by
  set r : ℝ := (realMatrixSpectralRadius (eprSymDelta S S₀)).toReal
  have hr : 0 < r := realMatrixSpectralRadius_eprSymDelta_toReal_pos hS hS₀ hne
  set a : ℝ := (-1 - r⁻¹) / 2
  set b : ℝ := (-1 + r⁻¹) / 2
  have hab : a < b := by dsimp [a, b]; linarith [inv_pos.mpr hr]
  have hset : effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) =
      Set.Ioo a b := by
    ext lam
    rw [mem_effectiveDomainSet_epr_sym_iff hS hSymm hS₀ hne lam, abs_two_mul_add_one_mul_lt_iff hr]
    rfl
  rw [eprLambdaPlus_def, lambdaPlus_def, hset]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨lam, ⟨_, h2⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr h2.le
  · refine le_of_forall_lt fun y hy ↦ ?_
    have hy_lt : max (a : EReal) y < (b : EReal) := max_lt (EReal.coe_lt_coe_iff.mpr hab) hy
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hy_lt
    have hta : a < t := EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt ht1)
    have hty : y < (t : EReal) := (le_max_right _ _).trans_lt ht1
    have htb : t < b := EReal.coe_lt_coe_iff.mp ht2
    exact hty.trans_le (le_sSup ⟨t, ⟨hta, htb⟩, rfl⟩)

/-- Explicit lower effective-domain endpoint `λ_- = (-1 - ρ(Δ)⁻¹) / 2` for symmetric stable
drift. -/
theorem eprLambdaMinus_sym {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S) :
    eprLambdaMinus S S₀ =
      ((((-1 - ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2 : ℝ)) : EReal) := by
  rw [eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one hS₀, eprLambdaPlus_sym hS hSymm hS₀ hne]
  rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Explicit piecewise-linear entropy-production rate function for symmetric stable drift. -/
theorem eprRateFunction_sym {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hSymm : S.IsSymm) (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S)
    (w : ℝ) :
    eprRateFunction S S₀ w =
      ENNReal.ofReal
        (if w < 0 then w * (eprLambdaMinus S S₀).toReal else w * (eprLambdaPlus S S₀).toReal) := by
  have : NeZero d := neZero_of_ne_matrix hne
  have hL := isSymm_eprLeft (S := S) hS₀
  have hR := isSymm_eprRight (S := S) hS₀
  have ha_lt : eprLambdaMinus S S₀ < 0 := by
    rw [eprLambdaMinus_def]; exact lambdaMinus_lt_zero hS hS₀ hL isSymm_zero hR
  have hb_gt : 0 < eprLambdaPlus S S₀ := by
    rw [eprLambdaPlus_def]; exact zero_lt_lambdaPlus hS hS₀ hL isSymm_zero hR
  set a : ℝ := (eprLambdaMinus S S₀).toReal
  set b : ℝ := (eprLambdaPlus S S₀).toReal
  have ha_coe : (a : EReal) = eprLambdaMinus S S₀ := by
    dsimp only [a]; rw [eprLambdaMinus_sym hS hSymm hS₀ hne, EReal.toReal_coe]
  have hb_coe : (b : EReal) = eprLambdaPlus S S₀ := by
    dsimp only [b]; rw [eprLambdaPlus_sym hS hSymm hS₀ hne, EReal.toReal_coe]
  have ha_neg : a < 0 := by
    rw [← EReal.coe_lt_coe_iff, ha_coe]; exact ha_lt
  have hb_pos : 0 < b := by
    rw [← EReal.coe_lt_coe_iff, hb_coe]; exact hb_gt
  have hab : a < b := ha_neg.trans hb_pos
  have hopen : openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) =
      Set.Ioo a b := by
    ext lam
    rw [mem_openEffectiveDomain_iff, ← eprLambdaMinus_def, ← eprLambdaPlus_def,
      ← ha_coe, ← hb_coe, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    rfl
  rw [eprRateFunction_def, rateFunction_def, hopen]
  have hcgf : ∀ lam : ℝ, asymptoticCGF S 0 (eprCross S) lam = 0 := asymptoticCGF_epr_sym hS hSymm
  simp_rw [hcgf, sub_zero]
  by_cases hw : w < 0
  · simp only [hw, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨lam, ⟨hlam_a, _⟩, rfl⟩
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonpos_left hlam_a.le hw.le)
    · have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (w * t)) (𝓝[>] a)
          (𝓝 (ENNReal.ofReal (w * a))) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact le_sSup ⟨t, ht, rfl⟩
  · simp only [hw, ↓reduceIte]
    have hw_nn : 0 ≤ w := not_lt.mp hw
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨lam, ⟨_, hlam_b⟩, rfl⟩
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlam_b.le hw_nn)
    · have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (w * t)) (𝓝[<] b)
          (𝓝 (ENNReal.ofReal (w * b))) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      exact le_sSup ⟨t, ht, rfl⟩

/-- Explicit closed-form `HasLDP` for `e_N` with symmetric stable drift and the piecewise-linear
rate function expressed directly in terms of `ρ(Δ)`. -/
theorem hasLDP_eN_sym {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hSymm : S.IsSymm)
    (hS₀ : S₀.PosDef) (hne : S₀ ≠ stationaryCov S) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N : ℕ ↦ P.map (entropyProductionRate X P N))
      (fun w : ℝ ↦ ENNReal.ofReal
        (if w < 0 then
          w * ((-1 - ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2)
        else
          w * ((-1 + ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2))) := by
  have : NeZero d := neZero_of_ne_matrix hne
  have hldp := (thm_ldp_eN hchain hS hS₀).2.2.2.2.1
  have hrate : eprRateFunction S S₀ =
      fun w : ℝ ↦ ENNReal.ofReal
        (if w < 0 then
          w * ((-1 - ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2)
        else
          w * ((-1 + ((realMatrixSpectralRadius (eprSymDelta S S₀)).toReal)⁻¹) / 2)) := by
    ext w
    rw [eprRateFunction_sym hS hSymm hS₀ hne w, eprLambdaMinus_sym hS hSymm hS₀ hne,
      eprLambdaPlus_sym hS hSymm hS₀ hne, EReal.toReal_coe, EReal.toReal_coe]
  rwa [hrate] at hldp

end SymmetricDriftExample

end Papers.arxiv_2204_08059
