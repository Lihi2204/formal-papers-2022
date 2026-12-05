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
public import Papers.arxiv_2204_08059.NormalDrift
public import Papers.arxiv_2204_08059.NormalDriftSpectral

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2204_08059.CumulantDomain
import Papers.arxiv_2204_08059.QuadraticLDP
import Papers.arxiv_2204_08059.QuasiToeplitz
import Papers.arxiv_2204_08059.TrajectoryGaussian

/-!
# Non-Stationary Normal-Drift Entropy Production: Extensions, Concavity, and Steepness

Formalizes the non-stationary (`Σ₀ ≠ Σ_s`) normal-drift analysis of `arXiv:2204.08059` under
standard Lean axioms:
- continuous closed-interval extensions `eprNormalMExt`, `eprNormalLExt`, `eprNormalRExt` of the
  boundary matrices `M_λ`, `L_λ`, `R_λ` onto `[-λ_o - 1, λ_o]` and reflection symmetry;
- concavity of `λ ↦ Re ⟨z, L_λ z⟩` and `λ ↦ Re ⟨z, R_λ z⟩` on `[-λ_o - 1, λ_o]`;
- endpoint steepness criterion (`L_{λ_o}, R_{λ_o} ≻ 0` implies `λ_+ = λ_o` and steepness);
- non-steep regime (`λ_+ < λ_o`, `-λ_o - 1 < λ_-`, finite endpoint slopes, and the 3-branch
  piecewise Legendre + affine-stretch formula for `eprRateFunction S S₀`);
- breakdown of steepness for small initial variance `Σ₀ = σ I`.

## Main declarations

- `Papers.arxiv_2204_08059.eprNormalMExt`,
  `Papers.arxiv_2204_08059.eprNormalLExt`,
  `Papers.arxiv_2204_08059.eprNormalRExt`,
  `Papers.arxiv_2204_08059.eprNormalMExt_symm`,
  `Papers.arxiv_2204_08059.eprNormalLExt_symm`,
  `Papers.arxiv_2204_08059.eprNormalRExt_symm`,
  `Papers.arxiv_2204_08059.eprNormalMExt_eq`,
  `Papers.arxiv_2204_08059.eprNormalLExt_eq`,
  `Papers.arxiv_2204_08059.eprNormalRExt_eq`
- `Papers.arxiv_2204_08059.concaveOn_re_inner_eprNormalLExt`,
  `Papers.arxiv_2204_08059.concaveOn_re_inner_eprNormalRExt`
- `Papers.arxiv_2204_08059.steep_of_forall_posDef_normal`,
  `Papers.arxiv_2204_08059.steep_of_posDef_eprNormalExt_at_lambdaO`,
  `Papers.arxiv_2204_08059.nonsteep_of_exists_not_posDef_normal`,
  `Papers.arxiv_2204_08059.exists_small_sigma_nonsteep_normal`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`), Section 1.2 (,
  lines 744–775): boundary extensions, concavity, steep vs non-steep dichotomy, piecewise rate
  function with affine stretches, and small-`σ` initial covariance `Σ₀ = σ I`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 0. Internal Matrix, Positivity, and Domain Helpers -/

section Helpers

private lemma toComplexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toComplexMatrix A)ᴴ = toComplexMatrix (Aᵀ) := by ext i j; simp [Matrix.conjTranspose_apply]

private lemma toComplexMatrix_injective {d : ℕ} :
    Function.Injective (toComplexMatrix (d := d)) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (by simpa using congr_fun₂ h i j)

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

private lemma eprNormalRho_sq_eq (α β lam : ℝ) :
    eprNormalRho α β lam ^ 2 =
      4 * (α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2) / (1 + α ^ 2 + β ^ 2) ^ 2 := by
  rw [eprNormalRho_def, div_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + (2 * lam + 1) ^ 2 * β ^ 2)]; ring

end Helpers

/-! ### 1. Continuous Boundary Extensions, Symmetry, and Concavity -/

section NonStationaryNormalDrift

/-- Continuous closed-interval extension of the stationary normal-drift boundary matrix `M_λ` onto
`[-λ_o - 1, λ_o]`. -/
def eprNormalMExt {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ)
    (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  star Γ * Matrix.diagonal (fun k ↦
    (((1 - α k ^ 2 - β k ^ 2) / 2 +
      (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) : ℝ) :
      ℂ)) * Γ

/-- Definitional expansion of `eprNormalMExt`. -/
theorem eprNormalMExt_def {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalMExt Γ α β lam =
      star Γ * Matrix.diagonal (fun k ↦
        (((1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 *
            Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) : ℝ) : ℂ)) * Γ := by rfl

/-- Continuous closed-interval extension of `L_λ` onto `[-λ_o - 1, λ_o]`. -/
def eprNormalLExt {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((lam + 1 : ℝ) : ℂ) • toComplexMatrix (S₀⁻¹ - (stationaryCov S)⁻¹) + eprNormalMExt Γ α β lam

/-- Definitional expansion of `eprNormalLExt`. -/
theorem eprNormalLExt_def {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalLExt S S₀ Γ α β lam =
      ((lam + 1 : ℝ) : ℂ) • toComplexMatrix (S₀⁻¹ - (stationaryCov S)⁻¹) +
        eprNormalMExt Γ α β lam := by rfl

/-- Continuous closed-interval extension of `R_λ` onto `[-λ_o - 1, λ_o]`. -/
def eprNormalRExt {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (lam : ℂ) • toComplexMatrix ((stationaryCov S)⁻¹ - S₀⁻¹) + eprNormalMExt Γ α β lam

/-- Definitional expansion of `eprNormalRExt`. -/
theorem eprNormalRExt_def {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalRExt S S₀ Γ α β lam =
      (lam : ℂ) • toComplexMatrix ((stationaryCov S)⁻¹ - S₀⁻¹) + eprNormalMExt Γ α β lam := by
  rfl

private lemma isHermitian_eprNormalMExt {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ)
    (α β : Fin d → ℝ) (lam : ℝ) : (eprNormalMExt Γ α β lam).IsHermitian := by
  rw [eprNormalMExt_def]
  have hdiag : (Matrix.diagonal fun k : Fin d ↦
      (((1 - α k ^ 2 - β k ^ 2) / 2 + (1 + α k ^ 2 + β k ^ 2) / 2 *
        Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) : ℝ) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ by simp)
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul (A := Matrix.diagonal _) Γ hdiag

private lemma isHermitian_realDiff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (toComplexMatrix (A⁻¹ - B⁻¹)).IsHermitian := by
  rw [Matrix.IsHermitian, toComplexMatrix_conjTranspose, toComplexMatrix_injective.eq_iff]
  exact (Matrix.isHermitian_iff_isSymm.mp (hA.inv.isHermitian.sub hB.inv.isHermitian)).eq

private lemma isHermitian_eprNormalLExt {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (Γ : Matrix (Fin d) (Fin d) ℂ)
    (α β : Fin d → ℝ) (lam : ℝ) : (eprNormalLExt S S₀ Γ α β lam).IsHermitian := by
  rw [eprNormalLExt_def]
  exact ((isHermitian_realDiff hS₀ (posDef_stationaryCov hS)).smul
    (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])).add
    (isHermitian_eprNormalMExt Γ α β lam)

private lemma isHermitian_eprNormalRExt {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (Γ : Matrix (Fin d) (Fin d) ℂ)
    (α β : Fin d → ℝ) (lam : ℝ) : (eprNormalRExt S S₀ Γ α β lam).IsHermitian := by
  rw [eprNormalRExt_def]
  exact ((isHermitian_realDiff (posDef_stationaryCov hS) hS₀).smul
    (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])).add
    (isHermitian_eprNormalMExt Γ α β lam)

/-- Reflection symmetry `eprNormalMExt (-λ - 1) = eprNormalMExt λ`. -/
theorem eprNormalMExt_symm {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalMExt Γ α β (-lam - 1) = eprNormalMExt Γ α β lam := by
  have hrho : ∀ k : Fin d, eprNormalRho (α k) (β k) (-lam - 1) = eprNormalRho (α k) (β k) lam :=
    fun k ↦ by
      rw [eprNormalRho_def, eprNormalRho_def,
        show 2 * (-lam - 1) + 1 = -(2 * lam + 1) by ring, neg_sq]
  simp only [eprNormalMExt_def, hrho]

/-- Reflection symmetry `eprNormalLExt (-λ - 1) = eprNormalRExt λ`. -/
theorem eprNormalLExt_symm {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalLExt S S₀ Γ α β (-lam - 1) = eprNormalRExt S S₀ Γ α β lam := by
  rw [eprNormalLExt_def, eprNormalRExt_def, eprNormalMExt_symm]
  congr 1; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, toComplexMatrix_apply, Matrix.sub_apply]
  push_cast; ring

/-- Reflection symmetry `eprNormalRExt (-λ - 1) = eprNormalLExt λ`. -/
theorem eprNormalRExt_symm {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ) (lam : ℝ) :
    eprNormalRExt S S₀ Γ α β (-lam - 1) = eprNormalLExt S S₀ Γ α β lam := by
  simpa [show -(-lam - 1 : ℝ) - 1 = lam by ring] using
    (eprNormalLExt_symm S S₀ Γ α β (-lam - 1)).symm

/-- `eprNormalMExt` agrees with the stationary boundary matrix `M_λ` whenever
`∀ k, ϱ_k(λ) < 1`. -/
theorem eprNormalMExt_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {Γ : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    eprNormalMExt Γ α β lam =
      boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0 (eprCross S) lam := by
  calc eprNormalMExt Γ α β lam
      = star Γ * (Γ * boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
          (eprCross S) lam * star Γ) * Γ := by
        rw [eprNormalMExt_def, eprNormalM_conj_diag hΓ hdiag hS hϱ]
    _ = (star Γ * Γ) * boundaryLeft S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
          (eprCross S) lam * (star Γ * Γ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mem_unitaryGroup_iff'.mp hΓ, Matrix.one_mul, Matrix.mul_one]

/-- `eprNormalLExt` agrees with `boundaryLeft` whenever `∀ k, ϱ_k(λ) < 1`. -/
theorem eprNormalLExt_eq {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    eprNormalLExt S S₀ Γ α β lam =
      boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam := by
  rw [eprNormalLExt_def, eprNormalMExt_eq hΓ hdiag hS hϱ, ← boundaryLeft_epr_eq]

/-- `eprNormalRExt` agrees with `boundaryRight` whenever `∀ k, ϱ_k(λ) < 1`. -/
theorem eprNormalRExt_eq {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) {lam : ℝ} (hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1) :
    eprNormalRExt S S₀ Γ α β lam =
      boundaryRight S 0 (eprRight S S₀) (eprCross S) lam := by
  rw [eprNormalRExt_def, eprNormalMExt_eq hΓ hdiag hS hϱ, boundaryRight_epr_eq S₀ hΓ hdiag hS hϱ]

private lemma concaveOn_sqrt_sq_sub {r : ℝ} (hr : 0 ≤ r) :
    ConcaveOn ℝ (Set.Icc (-r) r) fun t : ℝ ↦ Real.sqrt (r ^ 2 - t ^ 2) := by
  refine ⟨convex_Icc (-r) r, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hrx : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hry : 0 ≤ r ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hrxy : 0 ≤ r ^ 2 - (a * x + b * y) ^ 2 := by
    have hlo : -r ≤ a * x + b * y := by nlinarith [hx.1, hy.1]
    have hhi : a * x + b * y ≤ r := by nlinarith [hx.2, hy.2]
    nlinarith
  have hcs : x * y + Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - y ^ 2) ≤ r ^ 2 := by
    have hprod_nn : 0 ≤ Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - y ^ 2) := by positivity
    have hsq : (Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - y ^ 2)) ^ 2 ≤
        (r ^ 2 - x * y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrx, Real.sq_sqrt hry]; nlinarith [sq_nonneg (x - y)]
    rcases le_or_gt (x * y) (r ^ 2) with hxy_le | hxy_gt
    · have h1 := sq_le_sq.mp hsq
      rw [abs_of_nonneg hprod_nn, abs_of_nonneg (sub_nonneg.mpr hxy_le)] at h1; linarith
    · exfalso; nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hsq_goal : (a * Real.sqrt (r ^ 2 - x ^ 2) + b * Real.sqrt (r ^ 2 - y ^ 2)) ^ 2 ≤
      (Real.sqrt (r ^ 2 - (a * x + b * y) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hrxy]
    calc (a * Real.sqrt (r ^ 2 - x ^ 2) + b * Real.sqrt (r ^ 2 - y ^ 2)) ^ 2
        = a ^ 2 * (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 + b ^ 2 * (Real.sqrt (r ^ 2 - y ^ 2)) ^ 2 +
            2 * a * b * (Real.sqrt (r ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - y ^ 2)) := by ring
      _ ≤ a ^ 2 * (r ^ 2 - x ^ 2) + b ^ 2 * (r ^ 2 - y ^ 2) + 2 * a * b * (r ^ 2 - x * y) := by
          rw [Real.sq_sqrt hrx, Real.sq_sqrt hry]
          have h2ab : 0 ≤ 2 * a * b := by positivity
          nlinarith [hcs]
      _ = (a + b) ^ 2 * r ^ 2 - (a * x + b * y) ^ 2 := by ring
      _ = r ^ 2 - (a * x + b * y) ^ 2 := by rw [hab]; ring
  have h_abs := sq_le_sq.mp hsq_goal
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at h_abs
  simpa [smul_eq_mul] using h_abs

private lemma concaveOn_sqrt_one_sub_eprNormalRho_sq {d : ℕ} {α β : Fin d → ℝ}
    (hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) (hβ : ∃ k : Fin d, β k ≠ 0) (k : Fin d) :
    ConcaveOn ℝ (Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β))
      fun lam : ℝ ↦ Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) := by
  let S_dom := Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β)
  have hS_conv : Convex ℝ S_dom := convex_Icc _ _
  by_cases hk : β k = 0
  · have hconst : ∀ lam : ℝ,
        Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) =
          Real.sqrt (1 - 4 * α k ^ 2 / (1 + α k ^ 2) ^ 2) := fun lam ↦ by
      rw [eprNormalRho_sq_eq, hk]; ring_nf
    simp_rw [hconst]; exact concaveOn_const _ hS_conv
  · let c : ℝ := 1 + α k ^ 2 + β k ^ 2
    have hc : 0 < c := by positivity
    let r : ℝ := c * Real.sqrt (1 - 4 * α k ^ 2 / c ^ 2)
    have hr_inner : 0 ≤ 1 - 4 * α k ^ 2 / c ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hc)]
      nlinarith [sq_nonneg (1 - α k ^ 2 - β k ^ 2), sq_nonneg (β k)]
    have hr_nn : 0 ≤ r := by positivity
    have hr_sq : r ^ 2 = c ^ 2 - 4 * α k ^ 2 := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt hr_inner]; field_simp [hc.ne']
    let f_aff : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun lam ↦ 2 * β k * (2 * lam + 1)
        linear := (4 * β k) • LinearMap.id
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring }
    have hcomp : ConcaveOn ℝ (f_aff ⁻¹' Set.Icc (-r) r)
        ((fun t : ℝ ↦ Real.sqrt (r ^ 2 - t ^ 2)) ∘ f_aff) :=
      (concaveOn_sqrt_sq_sub hr_nn).comp_affineMap f_aff
    have hsub : S_dom ⊆ f_aff ⁻¹' Set.Icc (-r) r := fun lam hlam ↦ by
      have hrho := ((symbolInf_epr_normal_nonneg_iff_Icc hstab hβ lam).mpr hlam) k
      have hrho_sq : eprNormalRho (α k) (β k) lam ^ 2 ≤ 1 := by
        have := eprNormalRho_nonneg (α k) (β k) lam; nlinarith
      rw [eprNormalRho_sq_eq] at hrho_sq
      have h1 : 4 * (α k ^ 2 + (2 * lam + 1) ^ 2 * β k ^ 2) ≤ c ^ 2 := by
        rwa [div_le_one (sq_pos_of_pos hc)] at hrho_sq
      have hf_sq : (f_aff lam) ^ 2 ≤ r ^ 2 := by
        dsimp only [f_aff, AffineMap.coe_mk]; rw [hr_sq]; linarith
      exact abs_le_of_sq_le_sq' hf_sq hr_nn
    have hfun : ∀ lam : ℝ, Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2) =
        c⁻¹ • Real.sqrt (r ^ 2 - (f_aff lam) ^ 2) := fun lam ↦ by
      have hrad : 1 - eprNormalRho (α k) (β k) lam ^ 2 =
          (c⁻¹) ^ 2 * (r ^ 2 - (f_aff lam) ^ 2) := by
        rw [eprNormalRho_sq_eq, hr_sq]; dsimp only [f_aff, AffineMap.coe_mk]
        field_simp [hc.ne']; ring
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), smul_eq_mul]
    simpa only [Function.comp_def, hfun] using
      (hcomp.subset hsub hS_conv).smul (inv_nonneg.mpr hc.le)

private lemma inner_re_eprNormalMExt_eq {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℂ)
    (α β : Fin d → ℝ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin d)) :
    (inner ℂ z ((eprNormalMExt Γ α β lam).toEuclideanLin z)).re =
      ∑ k : Fin d, ‖((Γ.toEuclideanLin z) k)‖ ^ 2 *
        ((1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)) := by
  let D : Fin d → ℝ := fun k ↦
    (1 - α k ^ 2 - β k ^ 2) / 2 +
      (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) lam ^ 2)
  let w : Fin d → ℂ := fun k ↦ (Γ *ᵥ z.ofLp) k
  have hinner_eq : inner ℂ z ((eprNormalMExt Γ α β lam).toEuclideanLin z) =
      star w ⬝ᵥ (Matrix.diagonal (fun k ↦ (D k : ℂ)) *ᵥ w) := by
    rw [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toEuclideanCLM, dotProduct_comm, eprNormalMExt_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hsw : star z.ofLp ᵥ* star Γ = star w := by
      ext k; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm, star_apply]
    rw [hsw]
  rw [hinner_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw_eq : w k = (Γ.toEuclideanLin z) k := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]
  rw [← hw_eq, Complex.star_def, mul_comm (D k : ℂ) (w k), ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Concavity of `λ ↦ Re ⟨z, eprNormalLExt(λ) z⟩` on `[-λ_o - 1, λ_o]` for every `z`. -/
theorem concaveOn_re_inner_eprNormalLExt {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ)
    (hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) (hβ : ∃ k : Fin d, β k ≠ 0)
    (z : EuclideanSpace ℂ (Fin d)) :
    ConcaveOn ℝ (Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β))
      fun lam : ℝ ↦ (inner ℂ z ((eprNormalLExt S S₀ Γ α β lam).toEuclideanLin z)).re := by
  let S_dom := Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β)
  have hS_conv : Convex ℝ S_dom := convex_Icc _ _
  let q : ℝ := (inner ℂ z ((toComplexMatrix (S₀⁻¹ - (stationaryCov S)⁻¹)).toEuclideanLin z)).re
  have hlin : ConcaveOn ℝ S_dom fun lam : ℝ ↦ (lam + 1) * q :=
    ⟨hS_conv, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have hid : a * ((x + 1) * q) + b * ((y + 1) * q) = (a * x + b * y + (a + b)) * q := by ring
      rw [hid, hab]⟩
  have hm_conc : ConcaveOn ℝ S_dom
      fun lam : ℝ ↦ (inner ℂ z ((eprNormalMExt Γ α β lam).toEuclideanLin z)).re := by
    simp_rw [inner_re_eprNormalMExt_eq]
    refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (concaveOn_sqrt_one_sub_eprNormalRho_sq hstab hβ k).2 hx hy ha hb hab
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul] at hk
    have h_eq : a * (‖(Γ.toEuclideanLin z) k‖ ^ 2 * ((1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) x ^ 2))) +
        b * (‖(Γ.toEuclideanLin z) k‖ ^ 2 * ((1 - α k ^ 2 - β k ^ 2) / 2 +
          (1 + α k ^ 2 + β k ^ 2) / 2 * Real.sqrt (1 - eprNormalRho (α k) (β k) y ^ 2))) =
        ‖(Γ.toEuclideanLin z) k‖ ^ 2 * ((a + b) * ((1 - α k ^ 2 - β k ^ 2) / 2) +
          (1 + α k ^ 2 + β k ^ 2) / 2 *
            (a * Real.sqrt (1 - eprNormalRho (α k) (β k) x ^ 2) +
              b * Real.sqrt (1 - eprNormalRho (α k) (β k) y ^ 2))) := by ring
    rw [h_eq, hab, one_mul]
    have hcoef : 0 ≤ ‖(Γ.toEuclideanLin z) k‖ ^ 2 := sq_nonneg _
    have hc2 : 0 ≤ (1 + α k ^ 2 + β k ^ 2) / 2 := by positivity
    dsimp only at hk
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hk hc2) _) hcoef
  have hsplit : ∀ lam : ℝ,
      (inner ℂ z ((eprNormalLExt S S₀ Γ α β lam).toEuclideanLin z)).re =
        (lam + 1) * q +
          (inner ℂ z ((eprNormalMExt Γ α β lam).toEuclideanLin z)).re := fun lam ↦ by
    have hlin_app : (eprNormalLExt S S₀ Γ α β lam).toEuclideanLin z =
        ((lam + 1 : ℝ) : ℂ) •
          (toComplexMatrix (S₀⁻¹ - (stationaryCov S)⁻¹)).toEuclideanLin z +
          (eprNormalMExt Γ α β lam).toEuclideanLin z := by
      apply PiLp.ext; intro i
      simp only [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM, eprNormalLExt_def,
        Matrix.add_mulVec, Matrix.smul_mulVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rfl
    rw [hlin_app, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hsplit]
  exact hlin.add hm_conc

/-- Concavity of `λ ↦ Re ⟨z, eprNormalRExt(λ) z⟩` on `[-λ_o - 1, λ_o]` for every `z`. -/
theorem concaveOn_re_inner_eprNormalRExt {d : ℕ} (S S₀ : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ)
    (hstab : ∀ k : Fin d, α k ^ 2 + β k ^ 2 < 1) (hβ : ∃ k : Fin d, β k ≠ 0)
    (z : EuclideanSpace ℂ (Fin d)) :
    ConcaveOn ℝ (Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β))
      fun lam : ℝ ↦ (inner ℂ z ((eprNormalRExt S S₀ Γ α β lam).toEuclideanLin z)).re := by
  let g : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun lam ↦ -lam - 1
      linear := -LinearMap.id
      map_vadd' := fun x v ↦ by simp [vadd_eq_add]; ring }
  have hpre : g ⁻¹' Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) =
      Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
    ext lam; simp only [Set.mem_preimage, Set.mem_Icc, g, AffineMap.coe_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp := (concaveOn_re_inner_eprNormalLExt S S₀ Γ α β hstab hβ z).comp_affineMap g
  rw [hpre] at hcomp
  simpa only [Function.comp_def, g, AffineMap.coe_mk, eprNormalLExt_symm] using hcomp

/-! ### 2. Steepness Criterion, Affine-Stretch Breakdown, and Small-`σ` Counterexample -/

/-- If `L_λ` and `R_λ` are positive definite throughout `(-λ_o - 1, λ_o)`, then the effective
domain equals `(-λ_o - 1, λ_o)` and `φ` is steep (`slopePlus = ⊤`, `slopeMinus = ⊥`). -/
theorem steep_of_forall_posDef_normal {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hβ : ∃ k : Fin d, β k ≠ 0)
    (hLR : ∀ lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β),
      (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ∧
      (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef) :
    eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal) ∧
      eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) ∧
      slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) = ⊤ ∧
      slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) =
        ⊥ := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hpos := eprNormalLambdaO_pos (stab_of_unitary_diag hΓ hdiag hS) hβ
  have hdom : effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) =
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
    ext lam; rw [mem_effectiveDomainSet_iff]
    refine ⟨fun ⟨hf, _, _⟩ ↦ (symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mp hf,
      fun hlam ↦ ⟨(symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mpr hlam,
        hLR lam hlam⟩⟩
  have hplus : eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal) := by
    rw [eprLambdaPlus_def]; exact lambdaPlus_Ioo_eq _ _ _ _ _ _ (by linarith) hdom
  have hmin : eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) := by
    rw [eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one hS₀, hplus,
      ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub]
  exact ⟨hplus, hmin,
    slopePlus_epr_normal_eq_top_of_endpoints hΓ hdiag hS hβ hmin hplus,
    slopeMinus_epr_normal_eq_bot_of_endpoints hΓ hdiag hS hβ hmin hplus⟩

/-- Steepness endpoint criterion: if `eprNormalLExt` and `eprNormalRExt` are positive definite at
`λ_o` (equivalently at `-λ_o - 1`), then `L_λ ≻ 0` and `R_λ ≻ 0` on all of `(-λ_o - 1, λ_o)`, so
`λ_+ = λ_o`, `λ_- = -λ_o - 1`, and `φ` is steep. -/
theorem steep_of_posDef_eprNormalExt_at_lambdaO {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hβ : ∃ k : Fin d, β k ≠ 0)
    (hL_at : (eprNormalLExt S S₀ Γ α β (eprNormalLambdaO α β)).PosDef)
    (hR_at : (eprNormalRExt S S₀ Γ α β (eprNormalLambdaO α β)).PosDef) :
    (∀ lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β),
      (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ∧
      (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef) ∧
      eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal) ∧
      eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) ∧
      slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) = ⊤ ∧
      slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) =
        ⊥ := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hstab := stab_of_unitary_diag hΓ hdiag hS
  have hpos := eprNormalLambdaO_pos hstab hβ
  have hL_neg : (eprNormalLExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)).PosDef := by
    rw [eprNormalLExt_symm]; exact hR_at
  have hR_neg : (eprNormalRExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)).PosDef := by
    rw [eprNormalRExt_symm]; exact hL_at
  let cL : ℝ := min (rayleighMin (eprNormalLExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
    (rayleighMin (eprNormalLExt S S₀ Γ α β (eprNormalLambdaO α β)))
  let cR : ℝ := min (rayleighMin (eprNormalRExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
    (rayleighMin (eprNormalRExt S S₀ Γ α β (eprNormalLambdaO α β)))
  have hcL : 0 < cL := lt_min
    ((posDef_iff_rayleighMin_pos (isHermitian_eprNormalLExt hS hS₀ Γ α β _)).mp hL_neg)
    ((posDef_iff_rayleighMin_pos (isHermitian_eprNormalLExt hS hS₀ Γ α β _)).mp hL_at)
  have hcR : 0 < cR := lt_min
    ((posDef_iff_rayleighMin_pos (isHermitian_eprNormalRExt hS hS₀ Γ α β _)).mp hR_neg)
    ((posDef_iff_rayleighMin_pos (isHermitian_eprNormalRExt hS hS₀ Γ α β _)).mp hR_at)
  have hlen : 0 < 2 * eprNormalLambdaO α β + 1 := by linarith
  have hLR : ∀ lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β),
      (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ∧
      (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef := fun lam hlam ↦ by
    have hϱ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam < 1 :=
      (symbolInf_epr_normal_pos_iff hΓ hdiag lam).mp
        ((symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mpr hlam)
    rw [← eprNormalLExt_eq S₀ hΓ hdiag hS hϱ, ← eprNormalRExt_eq S₀ hΓ hdiag hS hϱ,
      posDef_iff_rayleighMin_pos (isHermitian_eprNormalLExt hS hS₀ Γ α β lam),
      posDef_iff_rayleighMin_pos (isHermitian_eprNormalRExt hS hS₀ Γ α β lam)]
    let a : ℝ := (eprNormalLambdaO α β - lam) / (2 * eprNormalLambdaO α β + 1)
    let b : ℝ := (lam - (-eprNormalLambdaO α β - 1)) / (2 * eprNormalLambdaO α β + 1)
    have ha : 0 ≤ a := div_nonneg (by linarith [hlam.2]) hlen.le
    have hb : 0 ≤ b := div_nonneg (by linarith [hlam.1]) hlen.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hlen.ne']; ring
    have hcomb : a • (-eprNormalLambdaO α β - 1) + b • eprNormalLambdaO α β = lam := by
      dsimp only [a, b]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hlen.ne']; ring
    have hlo : -eprNormalLambdaO α β - 1 ∈
        Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := ⟨le_rfl, by linarith⟩
    have hhi : eprNormalLambdaO α β ∈
        Set.Icc (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := ⟨by linarith, le_rfl⟩
    refine ⟨lt_of_lt_of_le hcL (le_rayleighMin_iff.mpr fun z ↦ ?_),
      lt_of_lt_of_le hcR (le_rayleighMin_iff.mpr fun z ↦ ?_)⟩
    · have hc := (concaveOn_re_inner_eprNormalLExt S S₀ Γ α β hstab hβ z).2 hlo hhi ha hb hab
      rw [smul_eq_mul, smul_eq_mul, hcomb] at hc
      have h1 := (mul_le_mul_of_nonneg_right
          (min_le_left (rayleighMin (eprNormalLExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
            (rayleighMin (eprNormalLExt S S₀ Γ α β (eprNormalLambdaO α β))))
          (sq_nonneg ‖z‖)).trans (rayleighMin_mul_norm_sq_le _ z)
      have h2 := (mul_le_mul_of_nonneg_right
          (min_le_right (rayleighMin (eprNormalLExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
            (rayleighMin (eprNormalLExt S S₀ Γ α β (eprNormalLambdaO α β))))
          (sq_nonneg ‖z‖)).trans (rayleighMin_mul_norm_sq_le _ z)
      have hc' : a * (cL * ‖z‖ ^ 2) + b * (cL * ‖z‖ ^ 2) ≤
          (inner ℂ z ((eprNormalLExt S S₀ Γ α β lam).toEuclideanLin z)).re :=
        (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans hc
      rwa [show a * (cL * ‖z‖ ^ 2) + b * (cL * ‖z‖ ^ 2) = (a + b) * (cL * ‖z‖ ^ 2) by ring,
        hab, one_mul] at hc'
    · have hc := (concaveOn_re_inner_eprNormalRExt S S₀ Γ α β hstab hβ z).2 hlo hhi ha hb hab
      rw [smul_eq_mul, smul_eq_mul, hcomb] at hc
      have h1 := (mul_le_mul_of_nonneg_right
          (min_le_left (rayleighMin (eprNormalRExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
            (rayleighMin (eprNormalRExt S S₀ Γ α β (eprNormalLambdaO α β))))
          (sq_nonneg ‖z‖)).trans (rayleighMin_mul_norm_sq_le _ z)
      have h2 := (mul_le_mul_of_nonneg_right
          (min_le_right (rayleighMin (eprNormalRExt S S₀ Γ α β (-eprNormalLambdaO α β - 1)))
            (rayleighMin (eprNormalRExt S S₀ Γ α β (eprNormalLambdaO α β))))
          (sq_nonneg ‖z‖)).trans (rayleighMin_mul_norm_sq_le _ z)
      have hc' : a * (cR * ‖z‖ ^ 2) + b * (cR * ‖z‖ ^ 2) ≤
          (inner ℂ z ((eprNormalRExt S S₀ Γ α β lam).toEuclideanLin z)).re :=
        (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans hc
      rwa [show a * (cR * ‖z‖ ^ 2) + b * (cR * ‖z‖ ^ 2) = (a + b) * (cR * ‖z‖ ^ 2) by ring,
        hab, one_mul] at hc'
  exact ⟨hLR, steep_of_forall_posDef_normal hΓ hdiag hS hS₀ hβ hLR⟩

private lemma nhdsLT_le_Icc {a b : ℝ} (hab : a < b) : 𝓝[<] b ≤ 𝓝[Set.Icc a b] b :=
  nhdsWithin_le_iff.mpr
    (mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨a, hab, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩)

private lemma nhdsGT_le_Icc {a b : ℝ} (hab : a < b) : 𝓝[>] a ≤ 𝓝[Set.Icc a b] a :=
  nhdsWithin_le_iff.mpr
    (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b, hab, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩⟩)

private lemma comap_coe_Ioo_right {a b : EReal} (hab : a < b) (hbt : b ≠ ⊤) (hbb : b ≠ ⊥) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b) = 𝓝[<] b.toReal := by
  have hc : a < (b.toReal : EReal) := by rwa [EReal.coe_toReal hbt hbb]
  have h1 : 𝓝[Set.Ioo a (b.toReal : EReal)] (b.toReal : EReal) = 𝓝[<] (b.toReal : EReal) := by
    rw [show Set.Ioo a (b.toReal : EReal) = Set.Iio (b.toReal : EReal) ∩ Set.Ioi a by
      ext x; simp [and_comm]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hc))
  conv_lhs => rw [← EReal.coe_toReal hbt hbb, h1]
  rw [nhdsWithin, EReal.nhds_coe, Filter.comap_inf, Filter.comap_map EReal.coe_injective,
    Filter.comap_principal,
    show ((↑) : ℝ → EReal) ⁻¹' Set.Iio (b.toReal : EReal) = Set.Iio b.toReal by ext x; simp,
    ← nhdsWithin]

private lemma comap_coe_Ioo_left {a b : EReal} (hab : a < b) (hat : a ≠ ⊤) (habot : a ≠ ⊥) :
    Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a) = 𝓝[>] a.toReal := by
  have hc : (a.toReal : EReal) < b := by rwa [EReal.coe_toReal hat habot]
  have h1 : 𝓝[Set.Ioo (a.toReal : EReal) b] (a.toReal : EReal) = 𝓝[>] (a.toReal : EReal) := by
    rw [show Set.Ioo (a.toReal : EReal) b = Set.Ioi (a.toReal : EReal) ∩ Set.Iio b by
      ext x; simp]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hc))
  conv_lhs => rw [← EReal.coe_toReal hat habot, h1]
  rw [nhdsWithin, EReal.nhds_coe, Filter.comap_inf, Filter.comap_map EReal.coe_injective,
    Filter.comap_principal,
    show ((↑) : ℝ → EReal) ⁻¹' Set.Ioi (a.toReal : EReal) = Set.Ioi a.toReal by ext x; simp,
    ← nhdsWithin]

private lemma sSup_ofReal_left_eq {φ : ℝ → ℝ} {a b d_minus : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hle : ∀ lam ∈ Set.Ioo a b, d_minus * lam - φ lam ≤ d_minus * a - φ a) :
    sSup ((fun lam : ℝ ↦ ENNReal.ofReal (d_minus * lam - φ lam)) '' Set.Ioo a b) =
      ENNReal.ofReal (d_minus * a - φ a) := by
  refine le_antisymm
    (sSup_le fun _ ⟨lam, hlam, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal (hle lam hlam)) ?_
  have ht : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (d_minus * lam - φ lam)) (𝓝[>] a)
      (𝓝 (ENNReal.ofReal (d_minus * a - φ a))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((((continuousOn_const (c := d_minus)).mul continuousOn_id).sub hcont).continuousWithinAt
        ⟨le_rfl, hab.le⟩ |>.tendsto.mono_left (nhdsGT_le_Icc hab))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with lam hlam
  exact le_sSup ⟨lam, hlam, rfl⟩

private lemma sSup_ofReal_right_eq {φ : ℝ → ℝ} {a b d_plus : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hle : ∀ lam ∈ Set.Ioo a b, d_plus * lam - φ lam ≤ d_plus * b - φ b) :
    sSup ((fun lam : ℝ ↦ ENNReal.ofReal (d_plus * lam - φ lam)) '' Set.Ioo a b) =
      ENNReal.ofReal (d_plus * b - φ b) := by
  refine le_antisymm
    (sSup_le fun _ ⟨lam, hlam, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal (hle lam hlam)) ?_
  have ht : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (d_plus * lam - φ lam)) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (d_plus * b - φ b))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((((continuousOn_const (c := d_plus)).mul continuousOn_id).sub hcont).continuousWithinAt
        ⟨hab.le, le_rfl⟩ |>.tendsto.mono_left (nhdsLT_le_Icc hab))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with lam hlam
  exact le_sSup ⟨lam, hlam, rfl⟩

/-- Non-steep normal-drift regime: if either `L_λ` or `R_λ` fails to be positive definite at some
`λ ∈ (-λ_o - 1, λ_o)`, then `λ_+ < λ_o`, `-λ_o - 1 < λ_-`, `λ_- = -λ_+ - 1`, `⊥ < slopeMinus`,
`slopePlus < ⊤`, and `eprRateFunction S S₀ w` is given by the exact 3-branch piecewise Legendre +
affine-stretch formula for all `w : ℝ`. -/
theorem nonsteep_of_exists_not_posDef_normal {d : ℕ} {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I)
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hβ : ∃ k : Fin d, β k ≠ 0)
    (hfail : ∃ lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β),
      ¬ (boundaryLeft S S₀ (eprLeft S S₀) 0 (eprCross S) lam).PosDef ∨
      ¬ (boundaryRight S 0 (eprRight S S₀) (eprCross S) lam).PosDef) :
    eprLambdaPlus S S₀ < (eprNormalLambdaO α β : EReal) ∧
      ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) < eprLambdaMinus S S₀ ∧
      eprLambdaMinus S S₀ = -eprLambdaPlus S S₀ - 1 ∧
      ⊥ < slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) ∧
      slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀) (asymptoticCGF S 0 (eprCross S)) < ⊤ ∧
      (∀ w : ℝ,
        (w ≤ (slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
            (asymptoticCGF S 0 (eprCross S))).toReal →
          eprRateFunction S S₀ w =
            ENNReal.ofReal (w * (eprLambdaMinus S S₀).toReal -
              asymptoticCGF S 0 (eprCross S) (eprLambdaMinus S S₀).toReal)) ∧
        ((slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
            (asymptoticCGF S 0 (eprCross S))).toReal < w ∧
          w < (slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
            (asymptoticCGF S 0 (eprCross S))).toReal →
          ∃! lam : ℝ,
            lam ∈ openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ∧
            deriv (asymptoticCGF S 0 (eprCross S)) lam = w ∧
            eprRateFunction S S₀ w =
              ENNReal.ofReal (w * lam - asymptoticCGF S 0 (eprCross S) lam)) ∧
        ((slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
            (asymptoticCGF S 0 (eprCross S))).toReal ≤ w →
          eprRateFunction S S₀ w =
            ENNReal.ofReal (w * (eprLambdaPlus S S₀).toReal -
              asymptoticCGF S 0 (eprCross S) (eprLambdaPlus S S₀).toReal))) := by
  have : NeZero d := neZero_of_exists_ne hβ
  have hL := isSymm_eprLeft (S := S) hS₀
  have hR := isSymm_eprRight (S := S) hS₀
  have hpos := eprNormalLambdaO_pos (stab_of_unitary_diag hΓ hdiag hS) hβ
  have hmin_eq : eprLambdaMinus S S₀ = -eprLambdaPlus S S₀ - 1 :=
    eprLambdaMinus_eq_neg_eprLambdaPlus_sub_one hS₀
  have hdom_sub : effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) ⊆
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := fun lam hlam ↦
    (symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS hβ lam).mp
      ((mem_effectiveDomainSet_iff _ _ _ _ _ _ _).mp hlam).1
  have hopen_sub :=
    openEffectiveDomain_subset_effectiveDomainSet (V := eprCross S) hS hS₀ hL isSymm_zero hR
  have hplus_le : eprLambdaPlus S S₀ ≤ (eprNormalLambdaO α β : EReal) := by
    rw [eprLambdaPlus_def, lambdaPlus_def]
    exact sSup_le fun _ ⟨lam, hlam, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hdom_sub hlam).2.le
  obtain ⟨lam₀, hlam₀_Ioo, hlam₀_fail⟩ := hfail
  have hstrict_bound : eprLambdaPlus S S₀ < (eprNormalLambdaO α β : EReal) := by
    by_contra hnot
    have hplus_eq : eprLambdaPlus S S₀ = (eprNormalLambdaO α β : EReal) :=
      le_antisymm hplus_le (le_of_not_gt hnot)
    have hmin_eq' : eprLambdaMinus S S₀ = ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) := by
      rw [hmin_eq, hplus_eq, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub]
    have hmem : lam₀ ∈ effectiveDomainSet S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) :=
      hopen_sub (by
        rw [mem_openEffectiveDomain_iff, ← eprLambdaMinus_def, ← eprLambdaPlus_def,
          hmin_eq', hplus_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        exact hlam₀_Ioo)
    rw [mem_effectiveDomainSet_iff] at hmem
    rcases hlam₀_fail with h | h <;> exact h (by tauto)
  have hplus_pos_e : (0 : EReal) < eprLambdaPlus S S₀ := by
    rw [eprLambdaPlus_def]; exact zero_lt_lambdaPlus hS hS₀ hL isSymm_zero hR
  have hplus_coe : ((eprLambdaPlus S S₀).toReal : EReal) = eprLambdaPlus S S₀ :=
    EReal.coe_toReal (hstrict_bound.trans (EReal.coe_lt_top _)).ne
      (ne_of_gt ((EReal.bot_lt_coe 0).trans hplus_pos_e))
  have hmin_strict : ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) < eprLambdaMinus S S₀ := by
    have h1 : (eprLambdaPlus S S₀).toReal < eprNormalLambdaO α β := by
      rw [← EReal.coe_lt_coe_iff, hplus_coe]; exact hstrict_bound
    rw [hmin_eq, ← hplus_coe, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff]
    linarith
  have hmin_coe : ((eprLambdaMinus S S₀).toReal : EReal) = eprLambdaMinus S S₀ := by
    rw [hmin_eq, ← hplus_coe, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_sub, EReal.toReal_coe]
  have hplus_lt_lamO : (eprLambdaPlus S S₀).toReal < eprNormalLambdaO α β := by
    rw [← EReal.coe_lt_coe_iff, hplus_coe]; exact hstrict_bound
  have hplus_pos : (0 : ℝ) < (eprLambdaPlus S S₀).toReal := by
    rw [← EReal.coe_lt_coe_iff, hplus_coe]; exact hplus_pos_e
  have hmin_toReal : (eprLambdaMinus S S₀).toReal = -(eprLambdaPlus S S₀).toReal - 1 := by
    rw [← EReal.coe_eq_coe_iff, hmin_coe, hmin_eq, ← hplus_coe, ← EReal.coe_one, ← EReal.coe_neg,
      ← EReal.coe_sub]
    rfl
  have hmin_lt_plus : (eprLambdaMinus S S₀).toReal < (eprLambdaPlus S S₀).toReal := by linarith
  have hmin_lt_plus_e : eprLambdaMinus S S₀ < eprLambdaPlus S S₀ := by
    rw [← hmin_coe, ← hplus_coe, EReal.coe_lt_coe_iff]; exact hmin_lt_plus
  have hplus_Ioo : (eprLambdaPlus S S₀).toReal ∈
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := ⟨by linarith, hplus_lt_lamO⟩
  have hmin_Ioo : (eprLambdaMinus S S₀).toReal ∈
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := ⟨by linarith, by linarith⟩
  have hopen_eq : openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) =
      Set.Ioo (eprLambdaMinus S S₀).toReal (eprLambdaPlus S S₀).toReal := by
    ext lam; rw [mem_openEffectiveDomain_iff, ← eprLambdaMinus_def, ← eprLambdaPlus_def,
      ← hmin_coe, ← hplus_coe, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; rfl
  have hIoo_sub : Set.Ioo (eprLambdaMinus S S₀).toReal (eprLambdaPlus S S₀).toReal ⊆
      Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmem_st : ∀ {lam : ℝ},
      lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) →
      lam ∈ openEffectiveDomain S (stationaryCov S) (eprLeft S (stationaryCov S)) 0
        (eprRight S (stationaryCov S)) (eprCross S) := fun hlam ↦ by
    rw [mem_openEffectiveDomain_iff, ← eprLambdaMinus_def, ← eprLambdaPlus_def,
      eprLambdaMinus_normal_stationary hΓ hdiag hS hβ,
      eprLambdaPlus_normal_stationary hΓ hdiag hS hβ, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact hlam
  have hSst := posDef_stationaryCov hS
  have hdiff_on_st : ∀ lam ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β),
      DifferentiableAt ℝ (asymptoticCGF S 0 (eprCross S)) lam := fun _ hlam ↦
    differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hSst (isSymm_eprLeft hSst)
      isSymm_zero (isSymm_eprRight hSst) (hmem_st hlam)
  have hcont_phi : ContinuousOn (asymptoticCGF S 0 (eprCross S))
      (Set.Icc (eprLambdaMinus S S₀).toReal (eprLambdaPlus S S₀).toReal) := fun _ hlam ↦
    (hdiff_on_st _ ⟨by linarith [hlam.1], by linarith [hlam.2]⟩).continuousAt.continuousWithinAt
  have hcont_deriv : ContinuousOn (deriv (asymptoticCGF S 0 (eprCross S)))
      (Set.Icc (eprLambdaMinus S S₀).toReal (eprLambdaPlus S S₀).toReal) :=
    (continuousOn_deriv_asymptoticCGF hS hSst (isSymm_eprLeft hSst) isSymm_zero
      (isSymm_eprRight hSst)).mono fun _ hlam ↦
        hmem_st ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hstrict := strictMonoOn_deriv_asymptoticCGF_epr_normal hΓ hdiag hS hβ
  have hplus_ne_top : eprLambdaPlus S S₀ ≠ ⊤ := (hstrict_bound.trans (EReal.coe_lt_top _)).ne
  have hplus_ne_bot : eprLambdaPlus S S₀ ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans hplus_pos_e)
  have hmin_ne_top : eprLambdaMinus S S₀ ≠ ⊤ :=
    ne_of_lt (hmin_lt_plus_e.trans (hstrict_bound.trans (EReal.coe_lt_top _)))
  have hmin_ne_bot : eprLambdaMinus S S₀ ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans hmin_strict)
  have hcomap_R := comap_coe_Ioo_right hmin_lt_plus_e hplus_ne_top hplus_ne_bot
  have hcomap_L := comap_coe_Ioo_left hmin_lt_plus_e hmin_ne_top hmin_ne_bot
  have hslopePlus_eq : slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) =
      ((deriv (asymptoticCGF S 0 (eprCross S)) (eprLambdaPlus S S₀).toReal : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [slopePlus_def]; refine sSup_le fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_
      subst h; subst hv; rw [EReal.coe_le_coe_iff]
      rw [Set.mem_ofPred_eq, ← hmin_coe, ← hplus_coe, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff] at ht
      exact (hstrict ⟨by linarith [ht.1], by linarith [ht.2]⟩ hplus_Ioo ht.2).le
    · have ht := tendsto_slopePlus_asymptoticCGF (V := eprCross S) hS hS₀ hL isSymm_zero hR
      rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hcomap_R] at ht
      have hd : Tendsto
          (fun lam : ℝ ↦ ((deriv (asymptoticCGF S 0 (eprCross S)) lam : ℝ) : EReal))
          (𝓝[<] (eprLambdaPlus S S₀).toReal)
          (𝓝 ((deriv (asymptoticCGF S 0 (eprCross S))
            (eprLambdaPlus S S₀).toReal : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr
          (((hcont_deriv _ ⟨hmin_lt_plus.le, le_rfl⟩).tendsto).mono_left
            (nhdsLT_le_Icc hmin_lt_plus))
      exact le_of_eq (tendsto_nhds_unique ht hd).symm
  have hslopeMinus_eq : slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) =
      ((deriv (asymptoticCGF S 0 (eprCross S)) (eprLambdaMinus S S₀).toReal : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · have ht := tendsto_slopeMinus_asymptoticCGF (V := eprCross S) hS hS₀ hL isSymm_zero hR
      rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hcomap_L] at ht
      have hd : Tendsto
          (fun lam : ℝ ↦ ((deriv (asymptoticCGF S 0 (eprCross S)) lam : ℝ) : EReal))
          (𝓝[>] (eprLambdaMinus S S₀).toReal)
          (𝓝 ((deriv (asymptoticCGF S 0 (eprCross S))
            (eprLambdaMinus S S₀).toReal : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr
          (((hcont_deriv _ ⟨le_rfl, hmin_lt_plus.le⟩).tendsto).mono_left
            (nhdsGT_le_Icc hmin_lt_plus))
      exact le_of_eq (tendsto_nhds_unique ht hd)
    · rw [slopeMinus_def]; refine le_sInf fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_
      subst h; subst hv; rw [EReal.coe_le_coe_iff]
      rw [Set.mem_ofPred_eq, ← hmin_coe, ← hplus_coe, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff] at ht
      exact (hstrict hmin_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1).le
  have hcgfPlus_eq : cgfPlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) =
      ((asymptoticCGF S 0 (eprCross S) (eprLambdaPlus S S₀).toReal : ℝ) : EReal) := by
    have ht := tendsto_cgfPlus_asymptoticCGF (V := eprCross S) hS hS₀ hL isSymm_zero hR
    rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hcomap_R] at ht
    have hc : Tendsto (fun lam : ℝ ↦ (asymptoticCGF S 0 (eprCross S) lam : EReal))
        (𝓝[<] (eprLambdaPlus S S₀).toReal)
        (𝓝 (asymptoticCGF S 0 (eprCross S) (eprLambdaPlus S S₀).toReal : EReal)) :=
      EReal.tendsto_coe.mpr
        (((hcont_phi _ ⟨hmin_lt_plus.le, le_rfl⟩).tendsto).mono_left (nhdsLT_le_Icc hmin_lt_plus))
    exact tendsto_nhds_unique ht hc
  have hcgfMinus_eq : cgfMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) =
      ((asymptoticCGF S 0 (eprCross S) (eprLambdaMinus S S₀).toReal : ℝ) : EReal) := by
    have ht := tendsto_cgfMinus_asymptoticCGF (V := eprCross S) hS hS₀ hL isSymm_zero hR
    rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hcomap_L] at ht
    have hc : Tendsto (fun lam : ℝ ↦ (asymptoticCGF S 0 (eprCross S) lam : EReal))
        (𝓝[>] (eprLambdaMinus S S₀).toReal)
        (𝓝 (asymptoticCGF S 0 (eprCross S) (eprLambdaMinus S S₀).toReal : EReal)) :=
      EReal.tendsto_coe.mpr
        (((hcont_phi _ ⟨le_rfl, hmin_lt_plus.le⟩).tendsto).mono_left (nhdsGT_le_Icc hmin_lt_plus))
    exact tendsto_nhds_unique ht hc
  refine ⟨hstrict_bound, hmin_strict, hmin_eq, hslopeMinus_eq ▸ EReal.bot_lt_coe _,
    hslopePlus_eq ▸ EReal.coe_lt_top _, fun w ↦ ?_⟩
  have heq_open : {lam : ℝ | eprLambdaMinus S S₀ < (lam : EReal) ∧
        (lam : EReal) < eprLambdaPlus S S₀} =
      openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) := by
    ext lam; simp only [Set.mem_ofPred_eq, mem_openEffectiveDomain_iff, eprLambdaMinus_def,
      eprLambdaPlus_def]
  have hconv : ConvexOn ℝ {lam : ℝ | eprLambdaMinus S S₀ < (lam : EReal) ∧
        (lam : EReal) < eprLambdaPlus S S₀} (asymptoticCGF S 0 (eprCross S)) :=
    heq_open ▸ convexOn_asymptoticCGF hS hS₀ hL isSymm_zero hR
  have hdiff : ∀ x ∈ {lam : ℝ | eprLambdaMinus S S₀ < (lam : EReal) ∧
        (lam : EReal) < eprLambdaPlus S S₀},
      DifferentiableAt ℝ (asymptoticCGF S 0 (eprCross S)) x := fun _ hx ↦
    differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL isSymm_zero hR
      (heq_open ▸ hx)
  refine ⟨fun hw_le ↦ ?_, fun ⟨hw_lo, hw_hi⟩ ↦ ?_, fun hw_ge ↦ ?_⟩
  · rcases lt_or_eq_of_le hw_le with hw_lt | rfl
    · have hw_lt' : (w : EReal) < slopeMinus (lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀)
          (eprCross S)) (lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S))
          (asymptoticCGF S 0 (eprCross S)) := by
        rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hslopeMinus_eq]
        exact EReal.coe_lt_coe_iff.mpr (by rwa [hslopeMinus_eq, EReal.toReal_coe] at hw_lt)
      have hres := (rateFunction_of_lt_slopeMinus hS hS₀ hL isSymm_zero hR hw_lt').2
        (by rw [← eprLambdaMinus_def]; exact (EReal.bot_lt_coe _).trans hmin_strict)
      rw [← eprRateFunction_def, ← eprLambdaMinus_def, ← eprLambdaPlus_def] at hres
      rw [hres.2.2, hcgfMinus_eq, EReal.toReal_coe]
    · rw [eprRateFunction_def, rateFunction_def, hopen_eq, hslopeMinus_eq, EReal.toReal_coe]
      refine sSup_ofReal_left_eq hmin_lt_plus hcont_phi fun lam hlam ↦ ?_
      have hlam_st := hIoo_sub hlam
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (asymptoticCGF S 0 (eprCross S))
        (deriv (asymptoticCGF S 0 (eprCross S))) hlam.1
        (hcont_phi.mono (Set.Icc_subset_Icc le_rfl hlam.2.le))
        (fun x hx ↦ (hdiff_on_st x ⟨by linarith [hmin_Ioo.1, hx.1],
          by linarith [hlam_st.2, hx.2]⟩).hasDerivAt)
      rw [eq_div_iff (sub_ne_zero.mpr hlam.1.ne')] at hce
      have hc_lt := hstrict hmin_Ioo ⟨by linarith [hmin_Ioo.1, hc.1],
        by linarith [hlam_st.2, hc.2]⟩ hc.1
      have hdiff_pos : 0 < lam - (eprLambdaMinus S S₀).toReal := sub_pos.mpr hlam.1
      nlinarith
  · have hw_lo' : slopeMinus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) < (w : EReal) := by
      rw [hslopeMinus_eq]
      exact EReal.coe_lt_coe_iff.mpr (by rwa [hslopeMinus_eq, EReal.toReal_coe] at hw_lo)
    have hw_hi' : (w : EReal) < slopePlus (eprLambdaMinus S S₀) (eprLambdaPlus S S₀)
        (asymptoticCGF S 0 (eprCross S)) := by
      rw [hslopePlus_eq]
      exact EReal.coe_lt_coe_iff.mpr (by rwa [hslopePlus_eq, EReal.toReal_coe] at hw_hi)
    obtain ⟨lam, hlam_Ioo, hderiv⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hw_lo' hw_hi'
    have hlam_dom : lam ∈ openEffectiveDomain S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) :=
      heq_open ▸ hlam_Ioo
    refine ⟨lam, ⟨hlam_dom, hderiv, by
      rw [eprRateFunction_def]
      exact rateFunction_of_deriv_eq hS hS₀ hL isSymm_zero hR hlam_dom hderiv.symm⟩,
      fun lam' ⟨hlam'_dom, hderiv', _⟩ ↦ ?_⟩
    rw [hopen_eq] at hlam_dom hlam'_dom
    exact hstrict.injOn (hIoo_sub hlam'_dom) (hIoo_sub hlam_dom) (hderiv'.trans hderiv.symm)
  · rcases lt_or_eq_of_le hw_ge with hw_gt | rfl
    · have hw_gt' : slopePlus (lambdaMinus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S))
          (lambdaPlus S S₀ (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S))
          (asymptoticCGF S 0 (eprCross S)) < (w : EReal) := by
        rw [← eprLambdaMinus_def, ← eprLambdaPlus_def, hslopePlus_eq]
        exact EReal.coe_lt_coe_iff.mpr (by rwa [hslopePlus_eq, EReal.toReal_coe] at hw_gt)
      have hres := (rateFunction_of_slopePlus_lt hS hS₀ hL isSymm_zero hR hw_gt').2
        (by rw [← eprLambdaPlus_def]; exact hstrict_bound.trans (EReal.coe_lt_top _))
      rw [← eprRateFunction_def, ← eprLambdaMinus_def, ← eprLambdaPlus_def] at hres
      rw [hres.2.2, hcgfPlus_eq, EReal.toReal_coe]
    · rw [eprRateFunction_def, rateFunction_def, hopen_eq, hslopePlus_eq, EReal.toReal_coe]
      refine sSup_ofReal_right_eq hmin_lt_plus hcont_phi fun lam hlam ↦ ?_
      have hlam_st := hIoo_sub hlam
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (asymptoticCGF S 0 (eprCross S))
        (deriv (asymptoticCGF S 0 (eprCross S))) hlam.2
        (hcont_phi.mono (Set.Icc_subset_Icc hlam.1.le le_rfl))
        (fun x hx ↦ (hdiff_on_st x ⟨by linarith [hlam_st.1, hx.1],
          by linarith [hplus_Ioo.2, hx.2]⟩).hasDerivAt)
      rw [eq_div_iff (sub_ne_zero.mpr hlam.2.ne')] at hce
      have hc_lt := hstrict ⟨by linarith [hlam_st.1, hc.1],
        by linarith [hplus_Ioo.2, hc.2]⟩ hplus_Ioo hc.2
      have hdiff_pos : 0 < (eprLambdaPlus S S₀).toReal - lam := sub_pos.mpr hlam.2
      nlinarith

/-- Small initial variance breaks steepness: for any normal stable non-symmetric drift matrix `S`
with unitary diagonalization `(Γ, α, β)`, taking `Σ₀ = σ I` with sufficiently small `σ > 0`
yields a non-steep rate function (`λ_+ < λ_o`, `-λ_o - 1 < λ_-`, `⊥ < slopeMinus`,
`slopePlus < ⊤`). -/
theorem exists_small_sigma_nonsteep_normal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hnot : ¬ S.IsSymm)
    {Γ : Matrix (Fin d) (Fin d) ℂ} (hΓ : Γ ∈ unitaryGroup (Fin d) ℂ) {α β : Fin d → ℝ}
    (hdiag : Γ * toComplexMatrix S * star Γ =
      Matrix.diagonal fun k ↦ (α k : ℂ) + (β k : ℂ) * Complex.I) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
      eprLambdaPlus S (σ • 1) < (eprNormalLambdaO α β : EReal) ∧
      ((-eprNormalLambdaO α β - 1 : ℝ) : EReal) < eprLambdaMinus S (σ • 1) ∧
      ⊥ < slopeMinus (eprLambdaMinus S (σ • 1)) (eprLambdaPlus S (σ • 1))
        (asymptoticCGF S 0 (eprCross S)) ∧
      slopePlus (eprLambdaMinus S (σ • 1)) (eprLambdaPlus S (σ • 1))
        (asymptoticCGF S 0 (eprCross S)) < ⊤ := by
  have hβ : ∃ k : Fin d, β k ≠ 0 := (exists_imag_ne_zero_iff_not_isSymm hΓ hdiag).mpr hnot
  have : NeZero d := neZero_of_exists_ne hβ
  have hpos := eprNormalLambdaO_pos (stab_of_unitary_diag hΓ hdiag hS) hβ
  obtain ⟨k₀, hk₀_ne⟩ := hβ
  let lam₀ : ℝ := eprNormalLambdaO α β / 2
  have hlam₀_Ioo : lam₀ ∈ Set.Ioo (-eprNormalLambdaO α β - 1) (eprNormalLambdaO α β) := by
    dsimp only [lam₀]; exact ⟨by linarith, by linarith⟩
  have hϱ_lam₀ : ∀ k : Fin d, eprNormalRho (α k) (β k) lam₀ < 1 :=
    (symbolInf_epr_normal_pos_iff hΓ hdiag lam₀).mp
      ((symbolInf_epr_normal_pos_iff_lambdaO hΓ hdiag hS ⟨k₀, hk₀_ne⟩ lam₀).mpr hlam₀_Ioo)
  let rM : ℝ := (eprNormalMExt Γ α β lam₀ 0 0).re
  let inv_s_00 : ℝ := ((stationaryCov S)⁻¹) 0 0
  let A : ℝ := inv_s_00 + rM / lam₀
  let σ₀ : ℝ := (max A 1)⁻¹
  refine ⟨σ₀, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := hσ.1
  have hS₀_pos : (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hσ_pos
  have hS₀_inv :
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij, hσ_pos.ne'])
  have hR_not : ¬ (boundaryRight S 0 (eprRight S (σ • 1)) (eprCross S) lam₀).PosDef := by
    intro hR_pos
    rw [(eprNormalRExt_eq (σ • 1) hΓ hdiag hS hϱ_lam₀).symm] at hR_pos
    have h00_pos : 0 < ((eprNormalRExt S (σ • 1) Γ α β lam₀) 0 0).re := by
      let e0 : Fin d → ℂ := Pi.single 0 1
      have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congr_fun h 0
      have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hR_pos).2 he0_ne
      have hdot : star e0 ⬝ᵥ (eprNormalRExt S (σ • 1) Γ α β lam₀ *ᵥ e0) =
          eprNormalRExt S (σ • 1) Γ α β lam₀ 0 0 := by
        rw [dotProduct, Finset.sum_eq_single 0]
        · simp [e0, Matrix.mulVec_single]
        · intro b _ hb; simp [e0, hb]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hdot, Complex.pos_iff] at hquad; exact hquad.1
    have hre_00 : ((eprNormalRExt S (σ • 1) Γ α β lam₀) 0 0).re =
        lam₀ * (inv_s_00 - σ⁻¹) + rM := by
      rw [eprNormalRExt_def, hS₀_inv]
      simp [toComplexMatrix_apply, inv_s_00, rM]
    have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
    have hσ_inv_lt : σ⁻¹ < A := by
      rw [hre_00, show lam₀ * (inv_s_00 - σ⁻¹) + rM = lam₀ * (A - σ⁻¹) by
        dsimp only [A]; field_simp [hlam₀_pos.ne']; ring,
        mul_pos_iff_of_pos_left hlam₀_pos] at h00_pos
      linarith
    have hσ₀_inv_lt : σ₀⁻¹ < σ⁻¹ := (inv_lt_inv₀ (inv_pos.mpr
      (lt_of_lt_of_le zero_lt_one (le_max_right A 1))) hσ_pos).mpr hσ.2
    have hA_le : A ≤ σ₀⁻¹ := by dsimp only [σ₀]; rw [inv_inv]; exact le_max_left _ _
    linarith
  have hns := nonsteep_of_exists_not_posDef_normal hΓ hdiag hS hS₀_pos ⟨k₀, hk₀_ne⟩
    ⟨lam₀, hlam₀_Ioo, Or.inr hR_not⟩
  exact ⟨hS₀_pos, hns.1, hns.2.1, hns.2.2.2.1, hns.2.2.2.2.1⟩

end NonStationaryNormalDrift

end Papers.arxiv_2204_08059
