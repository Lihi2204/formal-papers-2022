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

public import Papers.arxiv_2204_08059.EntropyProduction
public import Papers.arxiv_2204_08059.NormalDriftSpectral

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2204_08059.CumulantDomain
import Papers.arxiv_2204_08059.QuadraticLDP
import Papers.arxiv_2204_08059.QuasiToeplitz
import Papers.arxiv_2204_08059.TrajectoryGaussian

/-!
# Normal-Drift Entropy Production: Active Modes and Stationary Steepness

Specializes the general quadratic large-deviation framework to normal stable non-symmetric drift
matrices `S` (`Sᵀ * S = S * Sᵀ`, `¬ S.IsSymm`, unitary diagonalization
`Γ * S * Γᴴ = diag(α + i β)`), characterizing active complex modes, the `main.tex:726`
real-mode singularity erratum and repair, and stationary (`Σ₀ = Σ_s`) effective domain, closed-form
CGF derivative, strict monotonicity, steepness, and unique tilting points. Non-stationary boundary
extensions, concavity, and the steepness vs affine-stretch dichotomy are formalized in
`Papers.arxiv_2204_08059.NormalDriftNonStationary`.

## Main declarations

- `Papers.arxiv_2204_08059.eprNormalModeBound`,
  `Papers.arxiv_2204_08059.eprNormalLambdaO`,
  `Papers.arxiv_2204_08059.eprNormalLambdaOPaper`: active-mode endpoint `λ_o` restricted to
  `{k | β k ≠ 0}` vs the unguarded formula taking the minimum over all `1 ≤ k ≤ d`.
- `Papers.arxiv_2204_08059.exists_imag_ne_zero_iff_not_isSymm`,
  `Papers.arxiv_2204_08059.eprNormalModeBound_gt_half`,
  `Papers.arxiv_2204_08059.eprNormalLambdaO_pos`,
  `Papers.arxiv_2204_08059.symbolInf_epr_normal_pos_iff_lambdaO`,
  `Papers.arxiv_2204_08059.symbolInf_epr_normal_nonneg_iff_Icc`: active-mode positivity and exact
  symbol-positivity interval `(-λ_o - 1, λ_o)`.
- `Papers.arxiv_2204_08059.eprNormalLambdaOErratumS`,
  `Papers.arxiv_2204_08059.eprNormalLambdaOErratum_counterexample`: explicit 3×3 real normal
  stable non-symmetric counterexample showing the `β_k = 0` division-by-zero singularity.
- `Papers.arxiv_2204_08059.mem_effectiveDomainSet_epr_normal_stationary_iff`,
  `Papers.arxiv_2204_08059.eprLambdaPlus_normal_stationary`,
  `Papers.arxiv_2204_08059.eprLambdaMinus_normal_stationary`,
  `Papers.arxiv_2204_08059.deriv_asymptoticCGF_epr_normal`,
  `Papers.arxiv_2204_08059.strictMonoOn_deriv_asymptoticCGF_epr_normal`,
  `Papers.arxiv_2204_08059.slopePlus_epr_normal_eq_top_of_endpoints`,
  `Papers.arxiv_2204_08059.slopeMinus_epr_normal_eq_bot_of_endpoints`,
  `Papers.arxiv_2204_08059.slopePlus_epr_normal_stationary`,
  `Papers.arxiv_2204_08059.slopeMinus_epr_normal_stationary`,
  `Papers.arxiv_2204_08059.existsUnique_deriv_eq_epr_normal_stationary`,
  `Papers.arxiv_2204_08059.stab_of_unitary_diag`: stationary normal-drift
  effective domain, explicit derivative, strict monotonicity, steepness, and unique tilting point
  for every `w : ℝ`.
- `Papers.arxiv_2204_08059.techKErratumS`,
  `Papers.arxiv_2204_08059.techK_epr_typo_counterexample`: 2×2 skew-rotation witness refuting
  the `main.tex:1940` sign typo `K_{\lambda-1} = H_\lambda^\dagger`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2204.08059`), Section 1.2
(lines 600–743): active-mode threshold `λ_o` and stationary normal-drift steepness, plus the
counterexample for the Section 3 (`main.tex:1940`) sign typo.

## Formalization Notes

- **`main.tex:726` (`min_{1 ≤ k ≤ d}` in the definition of `λ_o`)**: The source formula takes
  `λ_o := -1/2 + min_{1 ≤ k ≤ d} √(((1 + α_k² + β_k²)² - 4 α_k²) / (16 β_k²))` over all modes
  `k = 1, ..., d` without restricting to `β_k ≠ 0` (`\beta_k \neq 0`). Whenever a non-symmetric
  normal stable drift matrix `S` also has a real eigenvalue (`β_{k₀} = 0`), as in
  `eprNormalLambdaOErratumS = diag(1/2, [[0, -1/2], [1/2, 0]])`, mode `k₀` has positive numerator
  and `16 β_{k₀}² = 0`, making the totalized formula evaluate to `-1/2 < 0` instead of the true
  effective-domain endpoint `λ_+ = 1/8`. Restricting the minimum to active modes `{k | β_k ≠ 0}`
  (`eprNormalLambdaO`) repairs the formula (`eprNormalLambdaOErratum_counterexample`).
- **`main.tex:1940` (`K_{\lambda-1} = H_\lambda^\dagger`)**: The identity omits the minus sign on
  `λ`, which should read `K_{-\lambda-1} = H_\lambda^\dagger` (`techK_epr_symm`). Witnessed by
  `techK_epr_typo_counterexample` on `techKErratumS = ![![0, -1/10], ![1/10, 0]]` at `λ = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 0. Internal Matrix, Positivity, and Domain-Reflection Helpers -/

section Helpers

private lemma toComplexMatrix_zero {d : ℕ} :
    toComplexMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by ext i j; simp

private lemma toComplexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toComplexMatrix A)ᴴ = toComplexMatrix (Aᵀ) := by ext i j; simp [Matrix.conjTranspose_apply]

private lemma toComplexMatrix_injective {d : ℕ} :
    Function.Injective (toComplexMatrix (d := d)) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (by simpa using congr_fun₂ h i j)

private lemma isUnit_of_mem_unitaryGroup {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) : IsUnit Γ :=
  ⟨⟨Γ, star Γ, Matrix.mem_unitaryGroup_iff.mp hΓ, Matrix.mem_unitaryGroup_iff'.mp hΓ⟩, rfl⟩

private lemma conj_unitary_inj {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : Γ * A * star Γ = Γ * B * star Γ) : A = B := by
  have hc : ∀ M : Matrix (Fin d) (Fin d) ℂ, star Γ * (Γ * M * star Γ) * Γ = M := fun M ↦ by
    calc star Γ * (Γ * M * star Γ) * Γ
        = (star Γ * Γ) * M * (star Γ * Γ) := by simp only [Matrix.mul_assoc]
      _ = M := by
        rw [Matrix.mem_unitaryGroup_iff'.mp hΓ, Matrix.one_mul, Matrix.mul_one]
  rw [← hc A, ← hc B, h]

private lemma isSymm_eprLeft {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (eprLeft S S₀).IsSymm := by
  have hS₀_inv : (S₀⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.inv.isHermitian
  have hSS : (Sᵀ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [eprLeft_def]; exact (Matrix.isSymm_one.sub hS₀_inv).sub hSS

private lemma isSymm_eprRight {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (eprRight S S₀).IsSymm := by
  have hS₀_inv : (S₀⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.inv.isHermitian
  have hSS : (Sᵀ * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [eprRight_def]; exact (hS₀_inv.add hSS).sub Matrix.isSymm_one

private lemma neZero_of_exists_ne {d : ℕ} {β : Fin d → ℝ} (h : ∃ k, β k ≠ 0) : NeZero d :=
  let ⟨k, _⟩ := h; ⟨(Fin.pos k).ne'⟩

private lemma mem_spectrum_of_unitary_diag {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {z : Fin d → ℂ}
    (hdiag : Γ * toComplexMatrix M * star Γ = Matrix.diagonal z) (w : ℂ) :
    w ∈ spectrum ℂ (toComplexMatrix M) ↔ ∃ k : Fin d, w = z k := by
  rw [spectrum.mem_iff]
  have hΓ_u := isUnit_of_mem_unitaryGroup hΓ
  have hΓs_u := isUnit_of_mem_unitaryGroup (by
    rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hΓ)
  have hconj : Γ * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) * star Γ =
      Matrix.diagonal fun k ↦ w - z k := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp hΓ, hdiag]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hu_iff : IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M) ↔
      IsUnit (Matrix.diagonal fun k ↦ w - z k) := by
    rw [← hconj]; refine ⟨fun h ↦ (hΓ_u.mul h).mul hΓs_u, fun h ↦ ?_⟩
    have hback : star Γ * (Γ * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w -
          toComplexMatrix M) * star Γ) * Γ =
        algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w - toComplexMatrix M := by
      calc _ = (star Γ * Γ) * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) w -
            toComplexMatrix M) * (star Γ * Γ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.mem_unitaryGroup_iff'.mp hΓ, Matrix.one_mul, Matrix.mul_one]
    exact hback ▸ (hΓs_u.mul h).mul hΓ_u
  rw [hu_iff, Matrix.isUnit_diagonal, Pi.isUnit_iff]; simp [sub_eq_zero]

private lemma lambdaPlus_Ioo_eq {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ)
    {a b : ℝ} (hab : a < b) (hdom : effectiveDomainSet S S₀ L U R V = Set.Ioo a b) :
    lambdaPlus S S₀ L U R V = (b : EReal) := by
  rw [lambdaPlus_def, hdom]
  refine le_antisymm (sSup_le fun _ ⟨lam, ⟨_, hhi⟩, h⟩ ↦
    h ▸ EReal.coe_le_coe_iff.mpr hhi.le) (le_of_forall_lt fun y hy ↦ ?_)
  obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real
    (max_lt (EReal.coe_lt_coe_iff.mpr hab) hy)
  exact ((le_max_right _ _).trans_lt ht1).trans_le
    (le_sSup ⟨t, ⟨EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt ht1),
      EReal.coe_lt_coe_iff.mp ht2⟩, rfl⟩)

end Helpers

/-! ### 1. Active Modes, `λ_o`, and `main.tex:726` Erratum Counterexample & Repair -/

section ActiveModesAndErratum

/-- Stability `IsStableDrift S` forces `α k ^ 2 + β k ^ 2 < 1` for every diagonal eigenvalue
`α k + i β k` in any unitary diagonalization of `S`. -/
theorem stab_of_unitary_diag {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1 := fun k ↦ by
  have hk_spec : ((α k : ℂ) + (β k : ℂ) * Complex.I) ∈ spectrum ℂ (toComplexMatrix S) :=
    (mem_spectrum_of_unitary_diag hΓ hdiag _).mpr ⟨k, rfl⟩
  have hle : (‖(α k : ℂ) + (β k : ℂ) * Complex.I‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ (toComplexMatrix S) := by
    rw [spectralRadius_eq_of_unital]; exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hk_spec
  have hlt := hle.trans_lt ((isStableDrift_iff S).mp hS)
  rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_lt_coe] at hlt
  have hsq : α k ^ 2 + β k ^ 2 = ‖(α k : ℂ) + (β k : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hsq]; nlinarith [norm_nonneg ((α k : ℂ) + (β k : ℂ) * Complex.I), show
    ‖(α k : ℂ) + (β k : ℂ) * Complex.I‖ < 1 from hlt]

/-- Modewise threshold bound `√(((1 + α² + β²)² - 4 α²) / (16 β²))` for active modes
`β ≠ 0`. -/
def eprNormalModeBound (α β : ℝ) : ℝ :=
  Real.sqrt (((1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2) / (16 * β ^ 2))

/-- Definitional expansion of `eprNormalModeBound`. -/
theorem eprNormalModeBound_def (α β : ℝ) :
    eprNormalModeBound α β =
      Real.sqrt (((1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2) / (16 * β ^ 2)) := by rfl

/-- Repaired upper endpoint `λ_o` minimizing `eprNormalModeBound (α k) (β k)` strictly over active
complex modes `{k | β k ≠ 0}` (defaulting to `0` if every `β k = 0`). -/
def eprNormalLambdaO {d : ℕ} (α β : Fin d → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).Nonempty then
    -1 / 2 + (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).inf' h
      (fun k ↦ eprNormalModeBound (α k) (β k))
  else 0

/-- Definitional expansion of `eprNormalLambdaO`. -/
theorem eprNormalLambdaO_def {d : ℕ} (α β : Fin d → ℝ) :
    eprNormalLambdaO α β =
      if h : (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).Nonempty then
        -1 / 2 + (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).inf' h
          (fun k ↦ eprNormalModeBound (α k) (β k))
      else 0 := by rfl

/-- Explicit `inf'` formula for `eprNormalLambdaO` whenever `∃ k, β k ≠ 0`. -/
theorem eprNormalLambdaO_eq {d : ℕ} {α β : Fin d → ℝ} (hβ : ∃ k : Fin d, β k ≠ 0) :
    eprNormalLambdaO α β =
      (-1 / 2 : ℝ) + (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).inf'
        (let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        (fun k ↦ eprNormalModeBound (α k) (β k)) := by
  have hne : (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).Nonempty :=
    let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  rw [eprNormalLambdaO_def]; split_ifs; rfl

/-- Unguarded formula taking the minimum of `eprNormalModeBound` over all modes `1 ≤ k ≤ d`
(including real eigenvalues with `β k = 0`). -/
def eprNormalLambdaOPaper {d : ℕ} [NeZero d] (α β : Fin d → ℝ) : ℝ :=
  -1 / 2 + Finset.univ.inf' Finset.univ_nonempty (fun k ↦ eprNormalModeBound (α k) (β k))

/-- Definitional expansion of `eprNormalLambdaOPaper`. -/
theorem eprNormalLambdaOPaper_def {d : ℕ} [NeZero d] (α β : Fin d → ℝ) :
    eprNormalLambdaOPaper α β =
      -1 / 2 + Finset.univ.inf' Finset.univ_nonempty (fun k ↦ eprNormalModeBound (α k) (β k)) := by
  rfl

/-- Characterization of non-symmetry of a normal drift matrix by presence of a nonzero imaginary
eigenvalue component: `(∃ k, β k ≠ 0) ↔ ¬ S.IsSymm`. -/
theorem exists_imag_ne_zero_iff_not_isSymm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) :
    (∃ k : Fin d, β k ≠ 0) ↔ ¬ S.IsSymm := by
  have hdiag_conj := conjTranspose_diag_of_unitary_diag hdiag
  constructor
  · rintro ⟨k, hk⟩ hSymm
    have hHerm : (toComplexMatrix S)ᴴ = toComplexMatrix S := by
      rw [toComplexMatrix_conjTranspose, hSymm.eq]
    rw [hHerm, hdiag] at hdiag_conj
    have him := congrArg Complex.im (congr_fun₂ hdiag_conj k k)
    simp only [Matrix.diagonal_apply_eq, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add] at him
    exact hk (by linarith)
  · intro hnot; by_contra hall; push Not at hall; apply hnot
    have hdiag_eq : Γ * (toComplexMatrix S)ᴴ * star Γ = Γ * toComplexMatrix S * star Γ := by
      rw [hdiag_conj, hdiag]; congr 1; ext k; rw [hall k]; simp
    have hS_herm := conj_unitary_inj hΓ hdiag_eq
    rwa [toComplexMatrix_conjTranspose, toComplexMatrix_injective.eq_iff] at hS_herm

/-- Each active stable mode satisfies `1 / 2 < eprNormalModeBound α β`. -/
theorem eprNormalModeBound_gt_half {α β : ℝ} (hstab : α ^ 2 + β ^ 2 < 1) (hβ : β ≠ 0) :
    1 / 2 < eprNormalModeBound α β := by
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hid : (1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2 = (1 - α ^ 2 - β ^ 2) ^ 2 + 4 * β ^ 2 := by ring
  have hstab_pos : 0 < (1 - α ^ 2 - β ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hgt : 1 / 4 < ((1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2) / (16 * β ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 16 * β ^ 2), hid]; linarith
  have hsqrt := Real.sqrt_lt_sqrt (by norm_num) hgt
  rw [show Real.sqrt (1 / 4) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt
  rwa [eprNormalModeBound_def]

/-- Strict positivity `0 < eprNormalLambdaO α β` whenever all modes are stable and at least one
mode is non-real (`∃ k, β k ≠ 0`). -/
theorem eprNormalLambdaO_pos {d : ℕ} {α β : Fin d → ℝ}
    (hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) (hβ : ∃ k : Fin d, β k ≠ 0) :
    0 < eprNormalLambdaO α β := by
  rw [eprNormalLambdaO_eq hβ]
  have hlt : (1 / 2 : ℝ) < (Finset.univ.filter fun k : Fin d ↦ β k ≠ 0).inf'
      (let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
      (fun k ↦ eprNormalModeBound (α k) (β k)) := by
    rw [Finset.lt_inf'_iff]
    exact fun k hk ↦ eprNormalModeBound_gt_half (hstab k) (Finset.mem_filter.mp hk).2
  linarith

private lemma eprNormalModeBound_nonneg (α β : ℝ) : 0 ≤ eprNormalModeBound α β := by
  rw [eprNormalModeBound_def]; exact Real.sqrt_nonneg _

private lemma eprNormalModeBound_sq {α β : ℝ} (hβ : β ≠ 0) :
    eprNormalModeBound α β ^ 2 = ((1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2) / (16 * β ^ 2) := by
  have hid : (1 + α ^ 2 + β ^ 2) ^ 2 - 4 * α ^ 2 = (1 - α ^ 2 - β ^ 2) ^ 2 + 4 * β ^ 2 := by ring
  rw [eprNormalModeBound_def, Real.sq_sqrt (by rw [hid]; positivity)]

private lemma eprNormalRho_sq_eq (α β lam : ℝ) :
    eprNormalRho α β lam ^ 2 =
      4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) / (1 + α ^ 2 + β ^ 2) ^ 2 := by
  rw [eprNormalRho_def, div_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2)]; ring

private lemma eprNormalRho_lt_one_zero {α lam : ℝ} (hstab : α ^ 2 + (0 : ℝ) ^ 2 < 1) :
    eprNormalRho α 0 lam < 1 := by
  rw [eprNormalRho_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, Real.sqrt_sq_eq_abs, div_lt_one (by positivity : 0 < 1 + α ^ 2)]
  have hα_lt : |α| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  nlinarith [sq_abs α]

/-- Modewise sub-unit spectral condition `eprNormalRho α β lam < 1` for stable modes
`α² + β² < 1`: always true if `β = 0`, and equivalent to
`-eprNormalModeBound α β - 1 / 2 < lam ∧ lam < eprNormalModeBound α β - 1 / 2` if `β ≠ 0`. -/
theorem eprNormalRho_lt_one_iff_normal {α β lam : ℝ} (hstab : α ^ 2 + β ^ 2 < 1) :
    (β = 0 → eprNormalRho α β lam < 1) ∧
      (β ≠ 0 → (eprNormalRho α β lam < 1 ↔
        -eprNormalModeBound α β - 1 / 2 < lam ∧ lam < eprNormalModeBound α β - 1 / 2)) := by
  have hc : 0 < 1 + α ^ 2 + β ^ 2 := by positivity
  refine ⟨fun hβ0 ↦ hβ0 ▸ eprNormalRho_lt_one_zero (hβ0 ▸ hstab), fun hβne ↦ ?_⟩
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβne
  have hsq1 : eprNormalRho α β lam < 1 ↔
      4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) < (1 + α ^ 2 + β ^ 2) ^ 2 := by
    rw [← div_lt_one (sq_pos_of_pos hc), ← eprNormalRho_sq_eq,
      sq_lt_one_iff₀ (eprNormalRho_nonneg α β lam)]
  have hsq2 : 4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) < (1 + α ^ 2 + β ^ 2) ^ 2 ↔
      (lam + 1 / 2) ^ 2 < eprNormalModeBound α β ^ 2 := by
    rw [eprNormalModeBound_sq hβne, lt_div_iff₀ (by positivity : 0 < 16 * β ^ 2)]
    constructor <;> intro h <;> linarith
  rw [hsq1, hsq2, sq_lt_sq, abs_of_nonneg (eprNormalModeBound_nonneg α β), abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma eprNormalRho_le_one_iff_normal {α β lam : ℝ} (hstab : α ^ 2 + β ^ 2 < 1) :
    (β = 0 → eprNormalRho α β lam ≤ 1) ∧
      (β ≠ 0 → (eprNormalRho α β lam ≤ 1 ↔
        -eprNormalModeBound α β - 1 / 2 ≤ lam ∧ lam ≤ eprNormalModeBound α β - 1 / 2)) := by
  have hc : 0 < 1 + α ^ 2 + β ^ 2 := by positivity
  refine ⟨fun hβ0 ↦ ((eprNormalRho_lt_one_iff_normal hstab).1 hβ0).le, fun hβne ↦ ?_⟩
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβne
  have hsq1 : eprNormalRho α β lam ≤ 1 ↔
      4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) ≤ (1 + α ^ 2 + β ^ 2) ^ 2 := by
    rw [← div_le_one (sq_pos_of_pos hc), ← eprNormalRho_sq_eq]
    have hnn := eprNormalRho_nonneg α β lam; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hsq2 : 4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) ≤ (1 + α ^ 2 + β ^ 2) ^ 2 ↔
      (lam + 1 / 2) ^ 2 ≤ eprNormalModeBound α β ^ 2 := by
    rw [eprNormalModeBound_sq hβne, le_div_iff₀ (by positivity : 0 < 16 * β ^ 2)]
    constructor <;> intro h <;> linarith
  rw [hsq1, hsq2, sq_le_sq, abs_of_nonneg (eprNormalModeBound_nonneg α β), abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Strict positivity `f_λ > 0` for a normal stable non-symmetric drift matrix is equivalent to
`-λ_o - 1 < λ < λ_o`. -/
theorem symbolInf_epr_normal_pos_iff_lambdaO {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) (lam : ℝ) :
    0 < symbolInf S 0 (eprCross S) lam ↔
      -eprNormalLambdaO α β - 1 < lam ∧ lam < eprNormalLambdaO α β := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hstab := stab_of_unitary_diag hΓ hdiag hS
  rw [symbolInf_epr_normal_pos_iff hΓ hdiag lam, eprNormalLambdaO_eq hβ]
  set Sact := Finset.univ.filter fun k : Fin d ↦ β k ≠ 0
  have hSact : Sact.Nonempty :=
    let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  set m := Sact.inf' hSact (fun k ↦ eprNormalModeBound (α k) (β k))
  rw [show (-(-1 / 2 + m) - 1 < lam ∧ lam < -1 / 2 + m) ↔
    (-m - 1 / 2 < lam ∧ lam < m - 1 / 2) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ k ↦ ?_⟩
  · obtain ⟨k₀, hk₀, hmin⟩ :=
      Finset.exists_mem_eq_inf' hSact (fun k ↦ eprNormalModeBound (α k) (β k))
    rw [show m = eprNormalModeBound (α k₀) (β k₀) from hmin]
    exact ((eprNormalRho_lt_one_iff_normal (hstab k₀)).2
      (Finset.mem_filter.mp hk₀).2).mp (hall k₀)
  · by_cases hk : β k = 0
    · exact (eprNormalRho_lt_one_iff_normal (hstab k)).1 hk
    · have hm_le := Finset.inf'_le (s := Sact) (fun j ↦ eprNormalModeBound (α j) (β j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      exact ((eprNormalRho_lt_one_iff_normal (hstab k)).2 hk).mpr ⟨by linarith, by linarith⟩

/-- Closed interval characterization `(∀ k, ϱ_k(λ) ≤ 1) ↔ λ ∈ [-λ_o - 1, λ_o]` for normal stable
non-symmetric drift matrices. -/
theorem symbolInf_epr_normal_nonneg_iff_Icc {d : ℕ} {α β : Fin d → ℝ}
    (hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) (hβ : ∃ k : Fin d, β k ≠ 0) (lam : ℝ) :
    (∀ k : Fin d, eprNormalRho (α k) (β k) lam ≤ 1) ↔
      lam ∈ Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
  rw [Set.mem_Icc, eprNormalLambdaO_eq hβ]
  set Sact := Finset.univ.filter fun k : Fin d ↦ β k ≠ 0
  have hSact : Sact.Nonempty :=
    let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  set m := Sact.inf' hSact (fun k ↦ eprNormalModeBound (α k) (β k))
  rw [show (-(-1 / 2 + m) - 1 ≤ lam ∧ lam ≤ -1 / 2 + m) ↔
    (-m - 1 / 2 ≤ lam ∧ lam ≤ m - 1 / 2) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ k ↦ ?_⟩
  · obtain ⟨k₀, hk₀, hmin⟩ :=
      Finset.exists_mem_eq_inf' hSact (fun k ↦ eprNormalModeBound (α k) (β k))
    rw [show m = eprNormalModeBound (α k₀) (β k₀) from hmin]
    exact ((eprNormalRho_le_one_iff_normal (hstab k₀)).2
      (Finset.mem_filter.mp hk₀).2).mp (hall k₀)
  · by_cases hk : β k = 0
    · exact (eprNormalRho_le_one_iff_normal (hstab k)).1 hk
    · have hm_le := Finset.inf'_le (s := Sact) (fun j ↦ eprNormalModeBound (α j) (β j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      exact ((eprNormalRho_le_one_iff_normal (hstab k)).2 hk).mpr ⟨by linarith, by linarith⟩

/-- Concrete 3×3 real normal stable non-symmetric drift matrix
`diag(1/2, [[0, -1/2], [1/2, 0]])` with one real eigenvalue `1/2` (`β = 0`) and complex pair
`± i / 2` (`α = 0, β = ±1/2`), witnessing the `β_k = 0` singularity of the unfiltered minimum. -/
def eprNormalLambdaOErratumS : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 0, 0], ![0, 0, -1 / 2], ![0, 1 / 2, 0]]

/-- Normality (`Sᵀ * S = S * Sᵀ`) of `eprNormalLambdaOErratumS`. -/
theorem eprNormalLambdaOErratumS_isNormal :
    eprNormalLambdaOErratumSᵀ * eprNormalLambdaOErratumS =
      eprNormalLambdaOErratumS * eprNormalLambdaOErratumSᵀ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [eprNormalLambdaOErratumS] <;> norm_num

/-- Non-symmetry (`¬ S.IsSymm`) of `eprNormalLambdaOErratumS`. -/
theorem not_isSymm_eprNormalLambdaOErratumS : ¬ eprNormalLambdaOErratumS.IsSymm := fun h ↦ by
  have h12 := congr_fun₂ h.eq 1 2; simp [eprNormalLambdaOErratumS] at h12; norm_num at h12

private lemma mem_spectrum_erratumS_iff (z : ℂ) :
    z ∈ spectrum ℂ (toComplexMatrix eprNormalLambdaOErratumS) ↔
      z = 1 / 2 ∨ z = (1 / 2 : ℂ) * Complex.I ∨ z = -((1 / 2 : ℂ) * Complex.I) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - toComplexMatrix eprNormalLambdaOErratumS
  have hM : M = Matrix.of ![![z - 1 / 2, 0, 0], ![0, z, 1 / 2], ![0, -1 / 2, z]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Algebra.algebraMap_eq_smul_one, eprNormalLambdaOErratumS] <;> norm_num
  have hdet : M.det = (z - 1 / 2) * (z ^ 2 - ((1 / 2 : ℂ) * Complex.I) ^ 2) := by
    rw [hM, Matrix.det_fin_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, cons_val, mul_zero, zero_mul, sub_zero,
      add_zero]
    rw [mul_pow, Complex.I_sq]; ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    show (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z -
      toComplexMatrix eprNormalLambdaOErratumS).det = M.det from rfl,
    hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- Stability (`IsStableDrift`) of `eprNormalLambdaOErratumS` (all eigenvalues have modulus
`1 / 2 < 1`). -/
theorem isStableDrift_eprNormalLambdaOErratumS : IsStableDrift eprNormalLambdaOErratumS := by
  rw [isStableDrift_iff, spectralRadius_eq_of_unital]
  have hlt : ∀ k ∈ spectrum ℂ (toComplexMatrix eprNormalLambdaOErratumS),
      (‖k‖₊ : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := fun k hk ↦ by
    rcases (mem_spectrum_erratumS_iff k).mp hk with rfl | rfl | rfl <;>
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by simp))
  exact (iSup₂_le hlt).trans_lt (by rw [ENNReal.coe_lt_one_iff]; norm_num)

/-- Counterexample to the unguarded `min_{1 ≤ k ≤ d}` formula for `λ_o`: for ANY unitary
diagonalization `(Γ, α, β)` of `eprNormalLambdaOErratumS`, (1) some real mode `k₀` has
`β k₀ = 0`, positive numerator, and zero denominator `16 * β k₀ ^ 2 = 0`, (2) the totalized
unfiltered formula evaluates to `eprNormalLambdaOPaper α β = -1 / 2 < 0`, whereas (3) the true
effective-domain upper endpoint is `eprLambdaPlus S (stationaryCov S) = 1 / 8`. -/
theorem eprNormalLambdaOErratum_counterexample
    {Γ : Matrix (Fin 3) (Fin 3) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin 3) ℂ) {α β : Fin 3 → ℝ}
    (hdiag : Γ * toComplexMatrix eprNormalLambdaOErratumS * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) :
    (∃ k₀ : Fin 3, β k₀ = 0 ∧ 0 < (1 + α k₀ ^ 2 + β k₀ ^ 2) ^ 2 - 4 * α k₀ ^ 2 ∧
        16 * β k₀ ^ 2 = 0) ∧
      eprNormalLambdaOPaper α β = -1 / 2 ∧
      eprLambdaPlus eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS) =
        ((1 / 8 : ℝ) : EReal) := by
  have hspec_iff := mem_spectrum_of_unitary_diag hΓ hdiag
  obtain ⟨k₀, hk₀⟩ := (hspec_iff (1 / 2 : ℂ)).mp ((mem_spectrum_erratumS_iff _).mpr (Or.inl rfl))
  have hk₀_α : α k₀ = 1 / 2 := by simpa using (congrArg Complex.re hk₀).symm
  have hk₀_β : β k₀ = 0 := by simpa using (congrArg Complex.im hk₀).symm
  have hinf_zero : Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ eprNormalModeBound (α k) (β k)) = 0 :=
    le_antisymm ((by rw [eprNormalModeBound_def, hk₀_β]; simp :
      eprNormalModeBound (α k₀) (β k₀) = 0) ▸ Finset.inf'_le _ (Finset.mem_univ k₀))
      (Finset.le_inf' _ _ fun k _ ↦ Real.sqrt_nonneg _)
  obtain ⟨k₁, hk₁⟩ := (hspec_iff ((1 / 2 : ℂ) * Complex.I)).mp
    ((mem_spectrum_erratumS_iff _).mpr (Or.inr (Or.inl rfl)))
  have hk₁_β : β k₁ = 1 / 2 := by simpa using (congrArg Complex.im hk₁).symm
  have hβ_ex : ∃ k : Fin 3, β k ≠ 0 := ⟨k₁, by rw [hk₁_β]; norm_num⟩
  have hact_val : ∀ k : Fin 3, β k ≠ 0 →
      eprNormalModeBound (α k) (β k) = 5 / 8 := fun k hk_ne ↦ by
    rcases (mem_spectrum_erratumS_iff _).mp ((hspec_iff _).mpr ⟨k, rfl⟩) with hz | hz | hz
    · exact absurd (by simpa using congrArg Complex.im hz) hk_ne
    · have hα0 : α k = 0 := by simpa using congrArg Complex.re hz
      have hβ1 : β k = 1 / 2 := by simpa using congrArg Complex.im hz
      rw [eprNormalModeBound_def, hα0, hβ1,
        show (((1 + 0 ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2 - 4 * 0 ^ 2) / (16 * (1 / 2) ^ 2)) =
          (5 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · have hα0 : α k = 0 := by simpa using congrArg Complex.re hz
      have hβm : β k = -1 / 2 := by simpa [Complex.neg_im, neg_div] using congrArg Complex.im hz
      rw [eprNormalModeBound_def, hα0, hβm,
        show (((1 + 0 ^ 2 + (-1 / 2 : ℝ) ^ 2) ^ 2 - 4 * 0 ^ 2) / (16 * (-1 / 2) ^ 2)) =
          (5 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlamO_eq : eprNormalLambdaO α β = 1 / 8 := by
    rw [eprNormalLambdaO_eq hβ_ex]
    set Sact := Finset.univ.filter fun k : Fin 3 ↦ β k ≠ 0
    have hinf_eq : Sact.inf' ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, by
        rw [hk₁_β]; norm_num⟩⟩ (fun k ↦ eprNormalModeBound (α k) (β k)) = 5 / 8 :=
      le_antisymm ((hact_val k₁ (by rw [hk₁_β]; norm_num)) ▸ Finset.inf'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, by rw [hk₁_β]; norm_num⟩))
        (Finset.le_inf' _ _ fun k hk ↦ (hact_val k (Finset.mem_filter.mp hk).2).ge)
    rw [hinf_eq]; norm_num
  have hset : effectiveDomainSet eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS)
        (eprLeft eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS)) 0
        (eprRight eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS))
        (eprCross eprNormalLambdaOErratumS) =
      Set.Ioo (-1 / 8 - 1 : ℝ) (1 / 8) := by
    ext lam; rw [mem_effectiveDomainSet_iff]
    have hpos_iff := symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag
      isStableDrift_eprNormalLambdaOErratumS hβ_ex lam
    rw [hlamO_eq] at hpos_iff
    refine ⟨fun ⟨hf, _, _⟩ ↦ by have hp := hpos_iff.mp hf; exact ⟨by linarith [hp.1], hp.2⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    have hf := hpos_iff.mpr ⟨by linarith, h2⟩
    have hM := posDef_eprNormalM eprNormalLambdaOErratumS_isNormal
      isStableDrift_eprNormalLambdaOErratumS hf
    have hR : boundaryRight eprNormalLambdaOErratumS 0
          (eprRight eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS))
          (eprCross eprNormalLambdaOErratumS) lam =
        boundaryLeft eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS)
          (eprLeft eprNormalLambdaOErratumS (stationaryCov eprNormalLambdaOErratumS)) 0
          (eprCross eprNormalLambdaOErratumS) lam := by
      rw [boundaryRight_epr_eq_of_symbolInf_pos (stationaryCov eprNormalLambdaOErratumS)
        eprNormalLambdaOErratumS_isNormal isStableDrift_eprNormalLambdaOErratumS hf,
        sub_self, toComplexMatrix_zero, smul_zero, zero_add]
    exact ⟨hf, hM, hR ▸ hM⟩
  refine ⟨⟨k₀, hk₀_β, by rw [hk₀_α, hk₀_β]; norm_num, by rw [hk₀_β]; norm_num⟩,
    by rw [eprNormalLambdaOPaper_def, hinf_zero, add_zero], ?_⟩
  rw [eprLambdaPlus_def]
  exact lambdaPlus_Ioo_eq _ _ _ _ _ _ (by norm_num) hset

end ActiveModesAndErratum

/-! ### 2. Stationary Normal Drift (`Σ₀ = Σ_s`, `main.tex:714–743`) -/

section StationaryNormalDrift

private def eprNormalDerivTerm (α β lam : ℝ) : ℝ :=
  (4 * (2 * lam + 1) * β ^ 2) /
    ((1 + α ^ 2 + β ^ 2) ^ 2 * Real.sqrt (1 - eprNormalRho α β lam ^ 2) *
      (1 + Real.sqrt (1 - eprNormalRho α β lam ^ 2)))

private lemma eprNormalDerivTerm_nonneg {α β lam : ℝ} (hlam : -1 / 2 ≤ lam) :
    0 ≤ eprNormalDerivTerm α β lam := by
  have h2l : 0 ≤ 2 * lam + 1 := by linarith
  have hs : 0 ≤ Real.sqrt (1 - eprNormalRho α β lam ^ 2) := Real.sqrt_nonneg _
  dsimp only [eprNormalDerivTerm]; positivity

private lemma eprNormalDerivTerm_reflect (α β lam : ℝ) :
    eprNormalDerivTerm α β (-lam - 1) = -eprNormalDerivTerm α β lam := by
  have hrho : eprNormalRho α β (-lam - 1) = eprNormalRho α β lam := by
    rw [eprNormalRho_def, eprNormalRho_def,
      show 2 * (-lam - 1) + 1 = -(2 * lam + 1) by ring, neg_sq]
  dsimp only [eprNormalDerivTerm]; rw [hrho]; ring

private lemma eprNormalDerivTerm_strictMonoOn {α β : ℝ} (hstab : α ^ 2 + β ^ 2 < 1) (hβ : β ≠ 0) :
    StrictMonoOn (eprNormalDerivTerm α β)
      (Set.Ioo (-eprNormalModeBound α β - 1 / 2) (eprNormalModeBound α β - 1 / 2)) := by
  let c : ℝ := 1 + α ^ 2 + β ^ 2
  have hc_pos : 0 < c := by positivity
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hr_pos : ∀ {lam : ℝ},
      lam ∈ Set.Ioo (-eprNormalModeBound α β - 1 / 2) (eprNormalModeBound α β - 1 / 2) →
      eprNormalRho α β lam < 1 := ((eprNormalRho_lt_one_iff_normal hstab).2 hβ).mpr
  have hs_pos : ∀ {lam : ℝ},
      lam ∈ Set.Ioo (-eprNormalModeBound α β - 1 / 2) (eprNormalModeBound α β - 1 / 2) →
      0 < Real.sqrt (1 - eprNormalRho α β lam ^ 2) := fun {lam} hlam ↦
    Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [eprNormalRho_nonneg α β lam, hr_pos hlam]))
  have hmono_nn : ∀ {x y : ℝ},
      x ∈ Set.Ioo (-eprNormalModeBound α β - 1 / 2) (eprNormalModeBound α β - 1 / 2) →
      y ∈ Set.Ioo (-eprNormalModeBound α β - 1 / 2) (eprNormalModeBound α β - 1 / 2) →
      -1 / 2 ≤ x → x < y → eprNormalDerivTerm α β x < eprNormalDerivTerm α β y := by
    intro x y hx hy hx0 hxy
    have h2x_nn : 0 ≤ 2 * x + 1 := by linarith
    have h2y_pos : 0 < 2 * y + 1 := by linarith
    have hsq_lt : (2 * x + 1) ^ 2 < (2 * y + 1) ^ 2 := by nlinarith
    have hrho_sq_lt : eprNormalRho α β x ^ 2 < eprNormalRho α β y ^ 2 := by
      rw [eprNormalRho_sq_eq, eprNormalRho_sq_eq, div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hsx_pos := hs_pos hx
    have hsy_pos := hs_pos hy
    have hrho_y_sq : eprNormalRho α β y ^ 2 < 1 := by
      nlinarith [eprNormalRho_nonneg α β y, hr_pos hy]
    have hsy_lt : Real.sqrt (1 - eprNormalRho α β y ^ 2) <
        Real.sqrt (1 - eprNormalRho α β x ^ 2) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr hrho_y_sq.le) (by linarith)
    have hdenx_pos : 0 < c ^ 2 * Real.sqrt (1 - eprNormalRho α β x ^ 2) *
        (1 + Real.sqrt (1 - eprNormalRho α β x ^ 2)) := by positivity
    have hden_pos : 0 < c ^ 2 * Real.sqrt (1 - eprNormalRho α β y ^ 2) *
        (1 + Real.sqrt (1 - eprNormalRho α β y ^ 2)) := by positivity
    have hden_le : c ^ 2 * Real.sqrt (1 - eprNormalRho α β y ^ 2) *
          (1 + Real.sqrt (1 - eprNormalRho α β y ^ 2)) <
        c ^ 2 * Real.sqrt (1 - eprNormalRho α β x ^ 2) *
          (1 + Real.sqrt (1 - eprNormalRho α β x ^ 2)) := by
      have h1 : Real.sqrt (1 - eprNormalRho α β y ^ 2) *
            (1 + Real.sqrt (1 - eprNormalRho α β y ^ 2)) <
          Real.sqrt (1 - eprNormalRho α β x ^ 2) *
            (1 + Real.sqrt (1 - eprNormalRho α β x ^ 2)) := by nlinarith
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hc_pos)
    dsimp only [eprNormalDerivTerm]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (by nlinarith) hdenx_pos)
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le.le)
  intro x hx y hy hxy
  rcases le_or_gt (-1 / 2 : ℝ) x with hx0 | hx0
  · exact hmono_nn hx hy hx0 hxy
  · rcases le_or_gt (-1 / 2 : ℝ) y with hy0 | hy0
    · have hden : 0 < c ^ 2 * Real.sqrt (1 - eprNormalRho α β x ^ 2) *
          (1 + Real.sqrt (1 - eprNormalRho α β x ^ 2)) := by have := hs_pos hx; positivity
      have hx_neg : eprNormalDerivTerm α β x < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hβ_sq) hden
      exact hx_neg.trans_le (eprNormalDerivTerm_nonneg hy0)
    · have hlt := hmono_nn (x := -y - 1) (y := -x - 1) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith) (by linarith)
      rw [eprNormalDerivTerm_reflect, eprNormalDerivTerm_reflect] at hlt; linarith

/-- Stationary normal-drift effective domain characterization: when `S₀ = stationaryCov S`,
`λ ∈ Λ ↔ -λ_o - 1 < λ ∧ λ < λ_o`. -/
theorem mem_effectiveDomainSet_epr_normal_stationary_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) (lam : ℝ) :
    lam ∈ effectiveDomainSet S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) ↔
      -eprNormalLambdaO α β - 1 < lam ∧ lam < eprNormalLambdaO α β := by
  have hnorm := isNormal_of_unitary_diag hΓ hdiag
  rw [mem_effectiveDomainSet_iff]
  refine ⟨fun ⟨hf, _, _⟩ ↦ (symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mp hf, ?_⟩
  intro hlam
  have hf := (symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mpr hlam
  have hM := posDef_eprNormalM hnorm hS hf
  have hR : boundaryRight S 0 (eprRight S (stationaryCov S)) (eprCross S) lam =
      boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam := by
    rw [boundaryRight_epr_eq_of_symbolInf_pos (stationaryCov S) hnorm hS hf, sub_self,
      toComplexMatrix_zero, smul_zero, zero_add]
  exact ⟨hf, hM, hR ▸ hM⟩

/-- Upper effective-domain endpoint `λ_+ = λ_o` for stationary normal non-symmetric drift. -/
theorem eprLambdaPlus_normal_stationary {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) :
    eprLambdaPlus S (stationaryCov S) = (eprNormalLambdaO α β : EReal) := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hpos := eprNormalLambdaO_pos (stab_of_unitary_diag hΓ hdiag hS) hβ
  have hdom : effectiveDomainSet S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) =
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
    ext lam; exact mem_effectiveDomainSet_epr_normal_stationary_iff hΓ hdiag hS hβ lam
  rw [eprLambdaPlus_def]
  exact lambdaPlus_Ioo_eq _ _ _ _ _ _ (by linarith) hdom

/-- Lower effective-domain endpoint `λ_- = -λ_o - 1` for stationary normal non-symmetric drift. -/
theorem eprLambdaMinus_normal_stationary {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) :
    eprLambdaMinus S (stationaryCov S) = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) := by
  rw [eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one (posDef_stationaryCov hS),
    eprLambdaPlus_normal_stationary hΓ hdiag hS hβ, ← EReal.coe_one, ← EReal.coe_neg,
    ← EReal.coe_sub]

/-- Explicit closed-form derivative of `asymptoticCGF S 0 (eprCross S)` for normal drift whenever
`∀ k, ϱ_k(λ) < 1`. -/
theorem deriv_asymptoticCGF_epr_normal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    deriv (asymptoticCGF S 0 (eprCross S)) lam =
      ∑ k : Fin d, (4 * (2 * lam + 1) * β k ^ 2) /
        ((1 + α k ^ 2 + β k ^ 2) ^ 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) *
          (1 + Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2))) := by
  let U := {t : ℝ | ∀ k : Fin d, eprNormalRho (α k) (β k) t < 1}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ k : Fin d, (fun t : ℝ ↦ eprNormalRho (α k) (β k) t) ⁻¹' Set.Iio 1 by
      ext t; simp [U]]
    refine isOpen_iInter_of_finite fun k ↦ isOpen_Iio.preimage ?_
    simp only [eprNormalRho_def]
    exact (continuous_const.mul ((continuous_const.add
      (((continuous_const.mul continuous_id).add continuous_const).pow 2 |>.mul
        continuous_const)).sqrt)).div_const _
  have hformula : ∀ᶠ t in 𝓝 lam, asymptoticCGF S 0 (eprCross S) t =
      -(1 / 2 : ℝ) * ∑ k : Fin d,
          Real.log ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) t ^ 2)) / 2) -
        (1 / 2 : ℝ) * ∑ k : Fin d, Real.log (1 + α k ^ 2 + β k ^ 2) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hϱ) fun _ ht ↦ asymptoticCGF_epr_normal hΓ hdiag ht
  have hterm_deriv : ∀ k : Fin d, HasDerivAt
      (fun t : ℝ ↦ Real.log ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) t ^ 2)) / 2))
      (-2 * eprNormalDerivTerm (α k) (β k) lam) lam := fun k ↦ by
    let c : ℝ := 1 + α k ^ 2 + β k ^ 2
    have hc_pos : 0 < c := by positivity
    let f : ℝ → ℝ := fun t ↦ 1 - 4 * (α k ^ 2 + (2 * t + 1) ^ 2 * β k ^ 2) / c ^ 2
    have hf_eq : ∀ t : ℝ, 1 - eprNormalRho (α k) (β k) t ^ 2 = f t := fun t ↦ by
      rw [eprNormalRho_sq_eq]
    have hf_pos : 0 < f lam := by
      rw [← hf_eq]; nlinarith [eprNormalRho_nonneg (α k) (β k) lam, hϱ k]
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 lam := by
      simpa using ((hasDerivAt_id lam).const_mul 2).add_const 1
    have hf_deriv : HasDerivAt f (-(16 * (2 * lam + 1) * β k ^ 2) / c ^ 2) lam := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (2 * t + 1) ^ 2) (4 * (2 * lam + 1)) lam :=
        (h2t.pow 2).congr_deriv (by simp; ring)
      have h4 := ((((hsq.mul_const (β k ^ 2)).const_add (α k ^ 2)).div_const (c ^ 2)).const_mul
        4).const_sub (1 : ℝ)
      rw [show (fun x : ℝ ↦ 1 - 4 * ((α k ^ 2 + (2 * x + 1) ^ 2 * β k ^ 2) / c ^ 2)) = f by
        ext x; dsimp only [f]; ring] at h4
      exact h4.congr_deriv (by ring)
    have harg_pos : 0 < (1 + Real.sqrt (f lam)) / 2 := by
      have := Real.sqrt_pos.mpr hf_pos; positivity
    have hlog := (((hf_deriv.sqrt hf_pos.ne').const_add 1).div_const 2).log harg_pos.ne'
    rw [show (fun t : ℝ ↦ Real.log ((1 + Real.sqrt (1 - eprNormalRho (α k) (β k) t ^ 2)) / 2)) =
        fun t ↦ Real.log ((1 + Real.sqrt (f t)) / 2) by ext t; rw [hf_eq]]
    convert hlog using 1
    rw [← hf_eq lam]
    have hs_pos : 0 < Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) :=
      Real.sqrt_pos.mpr (hf_eq lam ▸ hf_pos)
    have h1s_pos : 0 < 1 + Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) := by positivity
    dsimp only [eprNormalDerivTerm, c]; field_simp [hc_pos.ne', hs_pos.ne', h1s_pos.ne']; ring
  have hsum_deriv := ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm_deriv k).const_mul
    (-(1 / 2 : ℝ))).sub_const ((1 / 2 : ℝ) * ∑ k : Fin d, Real.log (1 + α k ^ 2 + β k ^ 2))
  rw [(hsum_deriv.congr_of_eventuallyEq hformula).deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [eprNormalDerivTerm]; ring

/-- Strict monotonicity of `deriv (asymptoticCGF S 0 (eprCross S))` on `(-λ_o - 1, λ_o)` for
normal stable non-symmetric drift matrices. -/
theorem strictMonoOn_deriv_asymptoticCGF_epr_normal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) :
    StrictMonoOn (deriv (asymptoticCGF S 0 (eprCross S)))
      (Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β)) := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hstab := stab_of_unitary_diag hΓ hdiag hS
  have hϱ : ∀ {lam : ℝ}, lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) →
      ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1 := fun hlam ↦
    (symbolInf_epr_normal_pos_iff hΓ hdiag _).mp
      ((symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ _).mpr hlam)
  obtain ⟨k₀, hk₀_ne⟩ := hβ
  have hIoo_sub : ∀ {k : Fin d}, β k ≠ 0 →
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) ⊆
        Set.Ioo (-eprNormalModeBound (α k) (β k) - 1 / 2)
          (eprNormalModeBound (α k) (β k) - 1 / 2) := fun {k} hk lam hlam ↦ by
    have hm_le : eprNormalLambdaO α β ≤ eprNormalModeBound (α k) (β k) - 1 / 2 := by
      rw [eprNormalLambdaO_eq ⟨k, hk⟩]
      have hmem : k ∈ Finset.univ.filter fun j : Fin d ↦ β j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hle := Finset.inf'_le (fun j ↦ eprNormalModeBound (α j) (β j)) hmem
      linarith
    exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  intro x hx y hy hxy
  rw [deriv_asymptoticCGF_epr_normal hΓ hdiag (hϱ hx),
    deriv_asymptoticCGF_epr_normal hΓ hdiag (hϱ hy)]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_)
    ⟨k₀, Finset.mem_univ k₀, eprNormalDerivTerm_strictMonoOn (hstab k₀) hk₀_ne
      (hIoo_sub hk₀_ne hx) (hIoo_sub hk₀_ne hy) hxy⟩
  by_cases hk : β k = 0
  · simp [hk]
  · exact (eprNormalDerivTerm_strictMonoOn (hstab k) hk
      (hIoo_sub hk hx) (hIoo_sub hk hy) hxy).le

/-- Whenever a normal stable non-symmetric drift matrix has `λ_- = -λ_o - 1` and `λ_+ = λ_o`,
the right endpoint derivative supremum satisfies `slopePlus = ⊤`. -/
theorem slopePlus_epr_normal_eq_top_of_endpoints {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0)
    (hmin_eq : eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal))
    (hplus_eq : eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal)) :
    slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) = ⊤ := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hstab := stab_of_unitary_diag hΓ hdiag hS
  have hlamO_pos := eprNormalLambdaO_pos hstab hβ
  rw [hmin_eq, hplus_eq]
  set Sact := Finset.univ.filter fun k : Fin d ↦ β k ≠ 0
  have hSact : Sact.Nonempty :=
    let ⟨k, hk⟩ := hβ; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_mem_eq_inf' hSact
    (fun k ↦ eprNormalModeBound (α k) (β k))
  have hk₀_ne : β k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hlamO_eq_k₀ : eprNormalLambdaO α β = eprNormalModeBound (α k₀) (β k₀) - 1 / 2 := by
    rw [eprNormalLambdaO_eq ⟨k₀, hk₀_ne⟩]; linarith [hk₀_min]
  have hrho_at_lamO : eprNormalRho (α k₀) (β k₀) (eprNormalLambdaO α β) = 1 := by
    have hc : 0 < 1 + α k₀ ^ 2 + β k₀ ^ 2 := by positivity
    have hden : 0 < 16 * β k₀ ^ 2 := by positivity
    have hinner : α k₀ ^ 2 + (2 * eprNormalLambdaO α β + 1) ^ 2 * β k₀ ^ 2 =
        ((1 + α k₀ ^ 2 + β k₀ ^ 2) / 2) ^ 2 := by
      rw [show (2 * eprNormalLambdaO α β + 1) ^ 2 = 4 * eprNormalModeBound (α k₀) (β k₀) ^ 2 by
        rw [hlamO_eq_k₀]; ring, eprNormalModeBound_sq hk₀_ne]
      field_simp [hden.ne']; ring
    rw [eprNormalRho_def, hinner, Real.sqrt_sq (by positivity)]; field_simp [hc.ne']
  have hs_tend : Tendsto (fun lam : ℝ ↦ Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2))
      (𝓝[<] (eprNormalLambdaO α β)) (𝓝 0) := by
    have hcont_rho : Continuous (fun lam : ℝ ↦ eprNormalRho (α k₀) (β k₀) lam) := by
      simp only [eprNormalRho_def]
      exact (continuous_const.mul ((continuous_const.add
        (((continuous_const.mul continuous_id).add continuous_const).pow 2 |>.mul
          continuous_const)).sqrt)).div_const _
    have hrad : Tendsto (fun lam : ℝ ↦ 1 - eprNormalRho (α k₀) (β k₀) lam ^ 2)
        (𝓝[<] (eprNormalLambdaO α β)) (𝓝 0) := by
      have h0 : 1 - eprNormalRho (α k₀) (β k₀) (eprNormalLambdaO α β) ^ 2 = 0 := by
        rw [hrho_at_lamO]; norm_num
      have ht := (((continuous_sub_left (1 : ℝ)).comp (hcont_rho.pow 2)).tendsto
        (eprNormalLambdaO α β)).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (eprNormalLambdaO α β)))
      simpa only [Function.comp_def, Pi.pow_apply, h0] using ht
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hrad
  have ht_term : Tendsto (eprNormalDerivTerm (α k₀) (β k₀))
      (𝓝[<] (eprNormalLambdaO α β)) atTop := by
    rw [tendsto_atTop]; intro M
    let c : ℝ := 1 + α k₀ ^ 2 + β k₀ ^ 2
    have hc_pos : 0 < c := by positivity
    let num₀ : ℝ := 4 * (2 * (eprNormalLambdaO α β / 2) + 1) * β k₀ ^ 2
    have hβ_sq : 0 < β k₀ ^ 2 := sq_pos_of_ne_zero hk₀_ne
    have hnum₀_pos : 0 < num₀ := by positivity
    let ε : ℝ := min (1 / 2) (num₀ / (2 * c ^ 2 * (max M 1)))
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hlamO_pos),
      hs_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε))] with lam hlam_Ioo hs_lt
    have hϱ_lam : eprNormalRho (α k₀) (β k₀) lam < 1 :=
      ((eprNormalRho_lt_one_iff_normal (hstab k₀)).2 hk₀_ne).mpr
        ⟨by linarith [hlamO_eq_k₀, hlamO_pos, hlam_Ioo.1], by linarith [hlamO_eq_k₀, hlam_Ioo.2]⟩
    have hs_pos : 0 < Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [eprNormalRho_nonneg (α k₀) (β k₀) lam]))
    have hs_le_half : 1 + Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2) ≤ 2 := by
      linarith [hs_lt.trans_le (min_le_left _ _)]
    have hden_le : c ^ 2 * Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2) *
        (1 + Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2)) < 2 * c ^ 2 * ε := by
      have h1 : Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2) *
          (1 + Real.sqrt (1 - eprNormalRho (α k₀) (β k₀) lam ^ 2)) < 2 * ε := by nlinarith
      nlinarith [sq_pos_of_pos hc_pos]
    have hnum_ge : num₀ ≤ 4 * (2 * lam + 1) * β k₀ ^ 2 := by
      dsimp only [num₀]; nlinarith [hlam_Ioo.1]
    have hM_le : max M 1 ≤ num₀ / (2 * c ^ 2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      calc max M 1 * (2 * c ^ 2 * ε)
          ≤ max M 1 * (2 * c ^ 2 * (num₀ / (2 * c ^ 2 * max M 1))) := by
            gcongr; exact min_le_right _ _
        _ = num₀ := by
            have hM1 : max M 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
            field_simp [hc_pos.ne', hM1]
    dsimp only [eprNormalDerivTerm]
    calc M ≤ max M 1 := le_max_left _ _
      _ ≤ num₀ / (2 * c ^ 2 * ε) := hM_le
      _ ≤ (4 * (2 * lam + 1) * β k₀ ^ 2) / (2 * c ^ 2 * ε) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (hnum₀_pos.le.trans hnum_ge) (by positivity) hden_le.le
  rw [slopePlus_def, eq_top_iff]; refine le_of_forall_lt fun y hy ↦ ?_
  rcases eq_or_ne y ⊥ with rfl | hyb
  · exact (EReal.bot_lt_coe _).trans_le (le_sSup ⟨_, ⟨0, by
      rw [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact ⟨by linarith, hlamO_pos⟩, rfl⟩, rfl⟩)
  lift y to ℝ using ⟨hy.ne, hyb⟩
  obtain ⟨lam, hlam_M, hlam_pos, hlam_hi⟩ :=
    ((tendsto_atTop.mp ht_term (y + 1)).and (Ioo_mem_nhdsLT hlamO_pos)).exists
  have hϱ := (symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp
    ((symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mpr ⟨by linarith, hlam_hi⟩)
  have hle_sum : y + 1 ≤ deriv (asymptoticCGF S 0 (eprCross S)) lam := by
    rw [deriv_asymptoticCGF_epr_normal hΓ hdiag hϱ]
    exact hlam_M.trans (Finset.single_le_sum
      (fun k _ ↦ eprNormalDerivTerm_nonneg (by linarith)) (Finset.mem_univ k₀))
  refine (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (le_sSup ⟨_, ⟨lam, ?_, rfl⟩, rfl⟩)
  rw [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; exact ⟨by linarith, hlam_hi⟩

/-- Whenever a normal stable non-symmetric drift matrix has `λ_- = -λ_o - 1` and `λ_+ = λ_o`,
the left endpoint derivative infimum satisfies `slopeMinus = ⊥`. -/
theorem slopeMinus_epr_normal_eq_bot_of_endpoints {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0)
    (hmin_eq : eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal))
    (hplus_eq : eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal)) :
    slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) = ⊥ := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hsp := slopePlus_epr_normal_eq_top_of_endpoints hΓ hdiag hS hβ hmin_eq hplus_eq
  have hmem_symm : ∀ {t : ℝ},
      t ∈ {u : ℝ | eprLambdaMinus S S₀ < (u : EReal) ∧ (u : EReal) < eprLambdaPlus S S₀} →
      -t - 1 ∈ {u : ℝ | eprLambdaMinus S S₀ < (u : EReal) ∧ (u : EReal) < eprLambdaPlus S S₀} :=
    fun {t} ht ↦ by
      rw [hmin_eq, hplus_eq, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at ht ⊢
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv_shift : ∀ lam : ℝ,
      lam ∈ {t : ℝ | eprLambdaMinus S S₀ < (t : EReal) ∧ (t : EReal) < eprLambdaPlus S S₀} →
      deriv (asymptoticCGF S 0 (eprCross S)) (-lam - 1) =
        -deriv (asymptoticCGF S 0 (eprCross S)) lam := fun lam hlam ↦ by
    have hlam_mem : lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
      rwa [hmin_eq, hplus_eq, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff] at hlam
    have hϱ := (symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp
      ((symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mpr hlam_mem)
    have hϱ' : ∀ k : Fin d, eprNormalRho (α k) (β k) (-lam - 1) < 1 := fun k ↦ by
      rw [show eprNormalRho (α k) (β k) (-lam - 1) = eprNormalRho (α k) (β k) lam by
        rw [eprNormalRho_def, eprNormalRho_def, show 2 * (-lam - 1) + 1 = -(2 * lam + 1) by ring,
          neg_sq]]
      exact hϱ k
    rw [deriv_asymptoticCGF_epr_normal hΓ hdiag hϱ, deriv_asymptoticCGF_epr_normal hΓ hdiag hϱ',
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ eprNormalDerivTerm_reflect (α k) (β k) lam
  have h_eq :
      slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) =
        -slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
          (asymptoticCGF S 0 (eprCross S)) := by
    rw [slopeMinus_def, slopePlus_def]
    refine le_antisymm (EReal.le_neg.mpr (sSup_le fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_))
      (le_sInf fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_)
    · subst h; subst hv; rw [EReal.le_neg, ← EReal.coe_neg]
      have hd := hderiv_shift (-t - 1) (hmem_symm ht)
      rw [show -(-t - 1) - 1 = t by ring] at hd
      rw [show -deriv (asymptoticCGF S 0 (eprCross S)) t =
        deriv (asymptoticCGF S 0 (eprCross S)) (-t - 1) by linarith]
      exact sInf_le ⟨_, ⟨-t - 1, hmem_symm ht, rfl⟩, rfl⟩
    · subst h; subst hv; rw [EReal.neg_le]
      exact le_sSup ⟨_, ⟨-t - 1, hmem_symm ht, rfl⟩, by rw [hderiv_shift t ht, EReal.coe_neg]⟩
  rw [h_eq, hsp, EReal.neg_top]

/-- Right endpoint derivative supremum `slopePlus = ⊤` for stationary normal non-symmetric
drift. -/
theorem slopePlus_epr_normal_stationary {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) :
    slopePlus (eprLambdaMinus S (stationaryCov S)) (eprLambdaPlus S (stationaryCov S))
        (asymptoticCGF S 0 (eprCross S)) = ⊤ :=
  slopePlus_epr_normal_eq_top_of_endpoints hΓ hdiag hS hβ
    (eprLambdaMinus_normal_stationary hΓ hdiag hS hβ)
    (eprLambdaPlus_normal_stationary hΓ hdiag hS hβ)

/-- Left endpoint derivative infimum `slopeMinus = ⊥` for stationary normal non-symmetric
drift. -/
theorem slopeMinus_epr_normal_stationary {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) :
    slopeMinus (eprLambdaMinus S (stationaryCov S)) (eprLambdaPlus S (stationaryCov S))
        (asymptoticCGF S 0 (eprCross S)) = ⊥ :=
  slopeMinus_epr_normal_eq_bot_of_endpoints hΓ hdiag hS hβ
    (eprLambdaMinus_normal_stationary hΓ hdiag hS hβ)
    (eprLambdaPlus_normal_stationary hΓ hdiag hS hβ)

/-- Steepness Legendre identity for stationary normal non-symmetric drift: every `w : ℝ` admits a
unique `λ ∈ (-λ_o - 1, λ_o)` with `φ'(λ) = w`, and `I(w) = ENNReal.ofReal (w * λ - φ(λ))`. -/
theorem existsUnique_deriv_eq_epr_normal_stationary {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hβ : ∃ k : Fin d, β k ≠ 0) (w : ℝ) :
    ∃! lam : ℝ,
      lam ∈ openEffectiveDomain S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) ∧
      deriv (asymptoticCGF S 0 (eprCross S)) lam = w ∧
      eprRateFunction S (stationaryCov S) w =
        ENNReal.ofReal (w * lam - asymptoticCGF S 0 (eprCross S) lam) := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hS₀ := posDef_stationaryCov hS
  have hL := isSymm_eprLeft (S := S) hS₀
  have hR := isSymm_eprRight (S := S) hS₀
  have heq : {lam : ℝ | eprLambdaMinus S (stationaryCov S) < (lam : EReal) ∧
        (lam : EReal) < eprLambdaPlus S (stationaryCov S)} =
      openEffectiveDomain S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) := by
    ext lam; simp only [Set.mem_ofPred_eq, mem_openEffectiveDomain_iff, eprLambdaMinus_def,
      eprLambdaPlus_def]
  have hconv : ConvexOn ℝ {lam : ℝ | eprLambdaMinus S (stationaryCov S) < (lam : EReal) ∧
      (lam : EReal) < eprLambdaPlus S (stationaryCov S)} (asymptoticCGF S 0 (eprCross S)) :=
    heq ▸ convexOn_asymptoticCGF hS hS₀ hL isSymm_zero hR
  have hdiff : ∀ x ∈ {lam : ℝ | eprLambdaMinus S (stationaryCov S) < (lam : EReal) ∧
        (lam : EReal) < eprLambdaPlus S (stationaryCov S)},
      DifferentiableAt ℝ (asymptoticCGF S 0 (eprCross S)) x := fun x hx ↦
    differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL isSymm_zero hR (heq ▸ hx)
  have hlo : slopeMinus (eprLambdaMinus S (stationaryCov S)) (eprLambdaPlus S (stationaryCov S))
      (asymptoticCGF S 0 (eprCross S)) < (w : EReal) := by
    rw [slopeMinus_epr_normal_stationary hΓ hdiag hS hβ]; exact EReal.bot_lt_coe w
  have hhi : (w : EReal) < slopePlus (eprLambdaMinus S (stationaryCov S))
      (eprLambdaPlus S (stationaryCov S)) (asymptoticCGF S 0 (eprCross S)) := by
    rw [slopePlus_epr_normal_stationary hΓ hdiag hS hβ]; exact EReal.coe_lt_top w
  obtain ⟨lam, hlam_Ioo, hderiv⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hlo hhi
  have hlam_dom : lam ∈ openEffectiveDomain S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
      (eprRight S (stationaryCov S)) (eprCross S) := heq ▸ hlam_Ioo
  have hrate : eprRateFunction S (stationaryCov S) w =
      ENNReal.ofReal (w * lam - asymptoticCGF S 0 (eprCross S) lam) := by
    rw [eprRateFunction_def]
    exact rateFunction_of_deriv_eq hS hS₀ hL isSymm_zero hR hlam_dom hderiv.symm
  have hopen_eq : openEffectiveDomain S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) =
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
    ext t; rw [mem_openEffectiveDomain_iff, ← eprLambdaMinus_def, ← eprLambdaPlus_def,
      eprLambdaMinus_normal_stationary hΓ hdiag hS hβ,
      eprLambdaPlus_normal_stationary hΓ hdiag hS hβ, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    rfl
  refine ⟨lam, ⟨hlam_dom, hderiv, hrate⟩, fun lam' ⟨hlam'_dom, hderiv', _⟩ ↦ ?_⟩
  rw [hopen_eq] at hlam_dom hlam'_dom
  exact (strictMonoOn_deriv_asymptoticCGF_epr_normal hΓ hdiag hS hβ).injOn
    hlam'_dom hlam_dom (hderiv'.trans hderiv.symm)

end StationaryNormalDrift

/-! ### 3. Counterexample to the `main.tex:1940` Sign Typo `K_{\lambda-1} = H_\lambda^\dagger` -/

section TechKErratum

/-- Concrete 2×2 real normal stable non-symmetric drift matrix `![![0, -1/10], ![1/10, 0]]` with
eigenvalues `± i / 10`, witnessing that `K_{\lambda-1} = H_\lambda^\dagger` fails at `λ = 1`. -/
def techKErratumS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1 / 10], ![1 / 10, 0]]

/-- Normality (`Sᵀ * S = S * Sᵀ`) of `techKErratumS`. -/
theorem techKErratumS_isNormal :
    techKErratumSᵀ * techKErratumS = techKErratumS * techKErratumSᵀ := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [techKErratumS] <;> norm_num

/-- Non-symmetry (`¬ S.IsSymm`) of `techKErratumS`. -/
theorem not_isSymm_techKErratumS : ¬ techKErratumS.IsSymm := fun h ↦ by
  have h01 := congr_fun₂ h.eq 0 1; simp [techKErratumS] at h01; norm_num at h01

private lemma mem_spectrum_techKErratumS_iff (z : ℂ) :
    z ∈ spectrum ℂ (toComplexMatrix techKErratumS) ↔
      z = (1 / 10 : ℂ) * Complex.I ∨ z = -((1 / 10 : ℂ) * Complex.I) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - toComplexMatrix techKErratumS
  have hM : M = Matrix.of ![![z, 1 / 10], ![-1 / 10, z]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Algebra.algebraMap_eq_smul_one, techKErratumS] <;> norm_num
  have hdet : M.det = z ^ 2 - ((1 / 10 : ℂ) * Complex.I) ^ 2 := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, Complex.I_sq]; ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    show (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      toComplexMatrix techKErratumS).det = M.det from rfl,
    hdet, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- Stability (`IsStableDrift`) of `techKErratumS` (all eigenvalues have modulus `1 / 10 < 1`). -/
theorem isStableDrift_techKErratumS : IsStableDrift techKErratumS := by
  rw [isStableDrift_iff, spectralRadius_eq_of_unital]
  have hlt : ∀ k ∈ spectrum ℂ (toComplexMatrix techKErratumS),
      (‖k‖₊ : ℝ≥0∞) ≤ ((1 / 10 : ℝ≥0) : ℝ≥0∞) := fun k hk ↦ by
    rcases (mem_spectrum_techKErratumS_iff k).mp hk with rfl | rfl <;>
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by simp))
  exact (iSup₂_le hlt).trans_lt (by rw [ENNReal.coe_lt_one_iff]; norm_num)

/-- Counterexample to the sign typo `K_{\lambda-1} = H_\lambda^\dagger`: for the normal stable
non-symmetric drift `techKErratumS` (`S₀ = stationaryCov techKErratumS`), `1` lies inside the
effective domain (`0 < symbolInf ... 1` and `(boundaryLeft ... 1).PosDef`), yet
`techK techKErratumS 0 (eprCross techKErratumS) (1 - 1) ≠
  (techH techKErratumS 0 (eprCross techKErratumS) 1)ᴴ`. -/
theorem techK_epr_typo_counterexample :
    1 ∈ effectiveDomainSet techKErratumS (stationaryCov techKErratumS)
        (eprLeft techKErratumS (stationaryCov techKErratumS)) 0
        (eprRight techKErratumS (stationaryCov techKErratumS)) (eprCross techKErratumS) ∧
      techK techKErratumS 0 (eprCross techKErratumS) (1 - 1) ≠
        (techH techKErratumS 0 (eprCross techKErratumS) 1)ᴴ := by
  obtain ⟨Γ, hΓ, α, β, hdiag, _, _, _⟩ :=
    exists_unitary_diag_of_normal_drift techKErratumS_isNormal isStableDrift_techKErratumS
  have hspec := mem_spectrum_of_unitary_diag hΓ hdiag
  have hmode : ∀ k : Fin 2, α k = 0 ∧ (β k = 1 / 10 ∨ β k = -1 / 10) := fun k ↦ by
    rcases (mem_spectrum_techKErratumS_iff _).mp ((hspec _).mpr ⟨k, rfl⟩) with hz | hz
    · exact ⟨by simpa using congrArg Complex.re hz,
        Or.inl (by simpa using congrArg Complex.im hz)⟩
    · exact ⟨by simpa using congrArg Complex.re hz,
        Or.inr (by simpa [Complex.neg_im, neg_div] using congrArg Complex.im hz)⟩
  have hrho_val : ∀ (k : Fin 2) (t : ℝ),
      eprNormalRho (α k) (β k) t = (20 / 101 : ℝ) * |2 * t + 1| := fun k t ↦ by
    obtain ⟨hα, hβ⟩ := hmode k
    have hβ_sq : β k ^ 2 = 1 / 100 := by rcases hβ with h | h <;> rw [h] <;> norm_num
    rw [eprNormalRho_def, hα, zero_pow two_ne_zero, zero_add, hβ_sq,
      Real.sqrt_mul (sq_nonneg (2 * t + 1)), Real.sqrt_sq_eq_abs,
      show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hϱ1 : ∀ k : Fin 2, eprNormalRho (α k) (β k) 1 < 1 := fun k ↦ by
    rw [hrho_val k 1]; norm_num
  have hϱm1 : ∀ k : Fin 2, eprNormalRho (α k) (β k) (-1) < 1 := fun k ↦ by
    rw [hrho_val k (-1)]; norm_num
  have hf1 : 0 < symbolInf techKErratumS 0 (eprCross techKErratumS) 1 :=
    (symbolInf_epr_normal_pos_iff hΓ hdiag 1).mpr hϱ1
  have hM1 := posDef_eprNormalM techKErratumS_isNormal isStableDrift_techKErratumS hf1
  have hR1 : boundaryRight techKErratumS 0
        (eprRight techKErratumS (stationaryCov techKErratumS)) (eprCross techKErratumS) 1 =
      boundaryLeft techKErratumS (stationaryCov techKErratumS)
        (eprLeft techKErratumS (stationaryCov techKErratumS)) 0 (eprCross techKErratumS) 1 := by
    rw [boundaryRight_epr_eq_of_symbolInf_pos (stationaryCov techKErratumS)
      techKErratumS_isNormal isStableDrift_techKErratumS hf1,
      sub_self, toComplexMatrix_zero, smul_zero, zero_add]
  refine ⟨(mem_effectiveDomainSet_iff _ _ _ _ _ _ _).mpr ⟨hf1, hM1, hR1 ▸ hM1⟩, fun heq ↦ ?_⟩
  rw [show (1 - 1 : ℝ) = (-(-1) - 1 : ℝ) by norm_num, techK_epr_symm] at heq
  have hconj := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (Γ * M * star Γ).trace) heq
  have hdiag_conj : ∀ t : ℝ, (∀ k : Fin 2, eprNormalRho (α k) (β k) t < 1) →
      Γ * (techH techKErratumS 0 (eprCross techKErratumS) t)ᴴ * star Γ =
        Matrix.diagonal fun k : Fin 2 ↦
          let s := Real.sqrt (1 - eprNormalRho (α k) (β k) t ^ 2)
          (((1 + s) / (2 * s) : ℝ) : ℂ) := fun t hϱ ↦ by
    have hd := techH_epr_normal_conj_diag hΓ hdiag hϱ
    have hdiag_herm : (Matrix.diagonal fun k : Fin 2 ↦
        let s := Real.sqrt (1 - eprNormalRho (α k) (β k) t ^ 2)
        (((1 + s) / (2 * s) : ℝ) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
    calc Γ * (techH techKErratumS 0 (eprCross techKErratumS) t)ᴴ * star Γ
        = (Γ * techH techKErratumS 0 (eprCross techKErratumS) t * star Γ)ᴴ := by
          simp only [← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
      _ = _ := by rw [hd, hdiag_herm.eq]
  rw [hdiag_conj (-1) hϱm1, hdiag_conj 1 hϱ1, Matrix.trace_diagonal, Matrix.trace_diagonal]
    at hconj
  set s₀ : ℝ := Real.sqrt (1 - (20 / 101 : ℝ) ^ 2)
  set s₁ : ℝ := Real.sqrt (1 - (60 / 101 : ℝ) ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by norm_num)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by norm_num)
  have hs₀_eq : ∀ k : Fin 2, Real.sqrt (1 - eprNormalRho (α k) (β k) (-1) ^ 2) = s₀ := fun k ↦ by
    rw [hrho_val k (-1)]; norm_num [s₀]
  have hs₁_eq : ∀ k : Fin 2, Real.sqrt (1 - eprNormalRho (α k) (β k) 1 ^ 2) = s₁ := fun k ↦ by
    rw [hrho_val k 1]; norm_num [s₁]
  have hre := congrArg Complex.re hconj
  simp only [hs₀_eq, hs₁_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hre
  rw [show ((2 : ℂ) * ((1 + s₀) / (2 * s₀) : ℝ)).re = 2 * ((1 + s₀) / (2 * s₀)) by
      norm_cast,
    show ((2 : ℂ) * ((1 + s₁) / (2 * s₁) : ℝ)).re = 2 * ((1 + s₁) / (2 * s₁)) by
      norm_cast] at hre
  have hs_eq : s₀ = s₁ := by
    have h1 : (1 + s₀) / (2 * s₀) = (1 + s₁) / (2 * s₁) := by linarith
    have h2 : (1 + s₀) * (2 * s₁) = (1 + s₁) * (2 * s₀) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp h1
    linarith
  have hsq : s₀ ^ 2 = s₁ ^ 2 := congrArg (· ^ 2) hs_eq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end TechKErratum

end Papers.arxiv_2204_08059
