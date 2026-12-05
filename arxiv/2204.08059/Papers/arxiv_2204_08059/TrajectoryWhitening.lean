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

public import Papers.arxiv_2204_08059.TrajectoryQuadratic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Spectral Whitening of Finite-Horizon Quadratic Functionals and Tilted Chains

This module develops the finite-horizon spectral whitening of centered Gauss–Markov trajectory
quadratic functionals `W_{N+2} = (1/2)⟨X, M_N X⟩` via `A := √(Σ_N)` (`CFC.sqrt (trajectoryCovGen S
S₀ (N + 2))`) under standard Lean axioms:
- the symmetric whitened quadratic matrix `A M_N A` and the eigenvalue characterization of
  `Σ_N⁻¹ - λ M_N ≻ 0`;
- the eigenvalue expansion, convexity, differentiability, and derivative monotonicity of the
  finite-horizon scaled cumulant generating function `λ ↦ (N + 2)⁻¹ ln E[e^{λ W_{N+2}}]`;
- the generalized complex Rayleigh quotient `Re⟨z, M_N z⟩ / Re⟨z, Σ_N⁻¹ z⟩` and identification of
  its supremum and infimum with the extremal eigenvalues of `A M_N A`;
- the exponential-tilting whitening construction realizing `(X_1, ..., X_{N+2})` under `P_{η, N+2}`
  as an orthogonal diagonalization of independent standard Gaussians `Y_i ~ N(0, 1)` such that
  `W_{N+2} = (1/2) ∑_i (m_i / (1 - η m_i)) Y_i^2`.

## Main declarations

- `Papers.arxiv_2204_08059.whitenedQuadMatrix`,
  `Papers.arxiv_2204_08059.isHermitian_whitenedQuadMatrix`,
  `Papers.arxiv_2204_08059.isSymm_whitenedQuadMatrix`,
  `Papers.arxiv_2204_08059.posDef_invTrajectoryCov_sub_smul_iff_eigenvalues`
- `Papers.arxiv_2204_08059.log_integral_exp_quadraticFunctional_eq_sum_eigenvalues`,
  `Papers.arxiv_2204_08059.convexOn_finiteCGF`,
  `Papers.arxiv_2204_08059.hasDerivAt_finiteCGF`,
  `Papers.arxiv_2204_08059.deriv_finiteCGF`,
  `Papers.arxiv_2204_08059.continuousOn_whitenedCGFDeriv`,
  `Papers.arxiv_2204_08059.monotoneOn_whitenedCGFDeriv`,
  `Papers.arxiv_2204_08059.tendsto_whitenedCGFDeriv_nhdsLT`
- `Papers.arxiv_2204_08059.genRayleigh`,
  `Papers.arxiv_2204_08059.sSup_genRayleigh_eq_sup'_eigenvalues`,
  `Papers.arxiv_2204_08059.sInf_genRayleigh_eq_inf'_eigenvalues`
- `Papers.arxiv_2204_08059.exists_tilted_whitened_gaussian`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 2.2 (, lines 1337–1391): `whitenedQuadMatrix`,
    `posDef_invTrajectoryCov_sub_smul_iff_eigenvalues`, `genRayleigh`,
    `sSup_genRayleigh_eq_sup'_eigenvalues`.
  - Section 2.4 (, , lines 1655–1705, 1800–1839):
    `log_integral_exp_quadraticFunctional_eq_sum_eigenvalues`, `convexOn_finiteCGF`,
    `hasDerivAt_finiteCGF`, `continuousOn_whitenedCGFDeriv`, `monotoneOn_whitenedCGFDeriv`,
    `sInf_genRayleigh_eq_inf'_eigenvalues`, `exists_tilted_whitened_gaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Whitened Quadratic Matrix and Precision Spectrum -/

section WhitenedMatrixAndSpectrum

/-- Whitened quadratic-form matrix `A M_N A`, where `A = √(Σ_N)` is the positive-definite matrix
square root of the `(N + 2)`-step trajectory covariance matrix `trajectoryCovGen S S₀ (N + 2)`. -/
def whitenedQuadMatrix {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℝ :=
  CFC.sqrt (trajectoryCovGen S S₀ (N + 2)) * quadMatrix L U R V N *
    CFC.sqrt (trajectoryCovGen S S₀ (N + 2))

theorem whitenedQuadMatrix_def {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    whitenedQuadMatrix S S₀ L U R V N =
      CFC.sqrt (trajectoryCovGen S S₀ (N + 2)) * quadMatrix L U R V N *
        CFC.sqrt (trajectoryCovGen S S₀ (N + 2)) := by rfl

/-- Hermiticity of the whitened quadratic-form matrix `whitenedQuadMatrix S S₀ L U R V N` when
`L`, `U`, and `R` are symmetric. -/
theorem isHermitian_whitenedQuadMatrix {d : ℕ} {L U R : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (whitenedQuadMatrix S S₀ L U R V N).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt _
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_quadMatrix hL hU hR V N))

/-- Symmetry of the whitened quadratic-form matrix `whitenedQuadMatrix S S₀ L U R V N` when `L`,
`U`, and `R` are symmetric. -/
theorem isSymm_whitenedQuadMatrix {d : ℕ} {L U R : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (whitenedQuadMatrix S S₀ L U R V N).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N)

/-- Eigenvalue criterion for positive definiteness of `Σ_N⁻¹ - λ M_N`: it holds if and only if
`λ m_i < 1` for every eigenvalue `m_i` of the whitened matrix `A M_N A`. -/
theorem posDef_invTrajectoryCov_sub_smul_iff_eigenvalues {d : ℕ}
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (lam : ℝ) :
    (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef ↔
      ∀ i : Fin (N + 2) × Fin d,
        lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i < 1 := by
  have hcov : (trajectoryCovGen S S₀ (N + 2)).PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  rw [← inv_trajectoryCovGen_add_two S hS₀ N,
    hcov.posDef_inv_sub_smul_iff (quadMatrix L U R V N) lam]
  exact (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).posDef_one_sub_smul_iff lam

/-- Openness of the finite-horizon positive-definite parameter set `{λ | Σ_N⁻¹ - λ M_N ≻ 0}`. -/
theorem isOpen_posDef_invTrajectoryCov_sub_smul {d : ℕ}
    (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    IsOpen {lam : ℝ | (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef} := by
  have heq : {lam : ℝ | (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef} =
      ⋂ i : Fin (N + 2) × Fin d,
        {lam : ℝ |
          lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i < 1} := by
    ext lam
    simp [posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N lam]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_lt (continuous_id.mul continuous_const) continuous_const

/-- Convexity of the finite-horizon positive-definite parameter set `{λ | Σ_N⁻¹ - λ M_N ≻ 0}`. -/
theorem convex_posDef_invTrajectoryCov_sub_smul {d : ℕ}
    (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Convex ℝ {lam : ℝ | (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef} := by
  let f : ℝ →ᵃ[ℝ]
      Matrix (Fin (N + 2) × Fin d) (Fin (N + 2) × Fin d) ℝ :=
    { toFun := fun lam ↦ invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N
      linear := -(LinearMap.id.smulRight (quadMatrix L U R V N))
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, add_smul, LinearMap.neg_apply, LinearMap.smulRight_apply,
          LinearMap.id_coe, id_eq]
        abel }
  simpa [f] using (TauCeti.convex_setOfPred_posDef).affine_preimage f

end WhitenedMatrixAndSpectrum

/-! ### 2. Eigenvalue Expansion of Finite-N CGF, Convexity, and Derivative -/

section FiniteCGFAndDerivative

/-- Exact product formula for `E[e^{λ W_{N+2}}]` in terms of the eigenvalues of
`whitenedQuadMatrix S S₀ L U R V N`. -/
theorem integral_exp_quadraticFunctional_eq_prod_eigenvalues {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (lam : ℝ)
    (hpos : (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef) :
    (∫ ω, Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω) ∂P) =
      (∏ i : Fin (N + 2) × Fin d,
        (1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i)) ^
        (-(1 / 2 : ℝ)) := by
  let covN := trajectoryCovGen S S₀ (N + 2)
  let M_N := quadMatrix L U R V N
  have hM_herm : M_N.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_quadMatrix hL hU hR V N)
  have hcov : covN.PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  have h1pos : (1 - (2 * (lam / 2)) • (CFC.sqrt covN * M_N * CFC.sqrt covN)).PosDef := by
    have htwo : 2 * (lam / 2) = lam := by ring
    rw [htwo, ← hcov.posDef_inv_sub_smul_iff M_N lam, inv_trajectoryCovGen_add_two S hS₀ N]
    exact hpos
  have hlaw := hasLaw_flatTraj hchain hS₀.posSemidef (N + 2)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (N + 2) × Fin d) ↦
      Real.exp ((lam / 2) * inner ℝ z (M_N.toEuclideanLin z))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M_N).continuous))
  have hint_eq : (∫ ω, Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω) ∂P) =
      mgf (fun z ↦ inner ℝ z (M_N.toEuclideanLin z)) (multivariateGaussian 0 covN) (lam / 2) := by
    rw [mgf, ← hlaw.map_eq,
      integral_map (measurable_flatTraj hchain.measurable_X (N + 2)).aemeasurable
        hcont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [quadraticFunctional_add_two_eq_inner]
    congr 1; ring
  have hmgf := mgf_inner_toEuclideanLin_multivariateGaussian_sqrt covN hM_herm h1pos
  have htwo : 2 * (lam / 2) = lam := by ring
  rw [hint_eq, hmgf, htwo]
  have hdet := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).det_one_sub_smul lam
  change ((1 - lam • whitenedQuadMatrix S S₀ L U R V N).det) ^ (-1 / 2 : ℝ) = _
  rw [hdet]
  congr 1
  ring

/-- Eigenvalue expansion of the finite-horizon cumulant generating function:
`ln E[e^{λ W_{N+2}}] = -(1/2) ∑_i ln(1 - λ m_i)` whenever `Σ_N⁻¹ - λ M_N ≻ 0`. -/
theorem log_integral_exp_quadraticFunctional_eq_sum_eigenvalues {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (lam : ℝ)
    (hpos : (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef) :
    Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω) ∂P) =
      -(1 / 2 : ℝ) * ∑ i : Fin (N + 2) × Fin d,
        Real.log
          (1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i) := by
  have heig : ∀ i : Fin (N + 2) × Fin d,
      0 < 1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i := fun i ↦
    sub_pos.mpr ((posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N lam).mp hpos i)
  have hprod_pos : 0 < ∏ i : Fin (N + 2) × Fin d,
      (1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i) :=
    Finset.prod_pos fun i _ ↦ heig i
  rw [integral_exp_quadraticFunctional_eq_prod_eigenvalues hchain hS₀ hL hU hR N lam hpos,
    Real.log_rpow hprod_pos, Real.log_prod fun i _ ↦ (heig i).ne']

private theorem convexOn_sum_finset {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) hD
  | @insert a s ha ih =>
    have hsub : ∀ i ∈ s, ConvexOn ℝ D (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : ConvexOn ℝ D (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add (ih hsub)
    simpa only [Finset.sum_insert ha] using hsum

/-- Convexity of the finite-horizon scaled cumulant generating function
`λ ↦ (N + 2)⁻¹ ln E[e^{λ W_{N+2}}]` on `{λ | Σ_N⁻¹ - λ M_N ≻ 0}`. -/
theorem convexOn_finiteCGF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    ConvexOn ℝ {lam : ℝ | (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef}
      (fun lam : ℝ ↦
        ((N + 2 : ℝ)⁻¹) *
          Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω) ∂P)) := by
  let s : Set ℝ := {lam : ℝ | (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef}
  let m := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  have hs_conv : Convex ℝ s := convex_posDef_invTrajectoryCov_sub_smul S S₀ L U R V N
  have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ -Real.log y) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hterm : ∀ i : Fin (N + 2) × Fin d,
      ConvexOn ℝ s (fun lam : ℝ ↦ -Real.log (1 - lam * m i)) := fun i ↦ by
    let g : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := fun lam ↦ 1 - lam * m i
        linear := -(m i) • LinearMap.id
        map_vadd' := fun p v ↦ by simp only [vadd_eq_add, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]; ring }
    have hsub : s ⊆ g ⁻¹' Set.Ioi 0 := fun lam hlam ↦ by
      have hpos := (posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N lam).mp hlam i
      change 0 < 1 - lam * m i
      linarith
    exact (hneg_log.comp_affineMap g).subset hsub hs_conv
  have hsum : ConvexOn ℝ s (fun lam : ℝ ↦ ∑ i : Fin (N + 2) × Fin d, -Real.log (1 - lam * m i)) :=
    convexOn_sum_finset Finset.univ hs_conv fun i _ ↦ hterm i
  have hc_nonneg : (0 : ℝ) ≤ (2 * (N + 2 : ℝ))⁻¹ := by positivity
  have hscaled := hsum.smul hc_nonneg
  refine hscaled.congr fun lam hlam ↦ ?_
  rw [log_integral_exp_quadraticFunctional_eq_sum_eigenvalues hchain hS₀ hL hU hR N lam hlam]
  simp only [smul_eq_mul, Finset.sum_neg_distrib, m]
  rw [mul_inv]
  ring

/-- Derivative of the finite-horizon scaled cumulant generating function at every `λ` with
`Σ_N⁻¹ - λ M_N ≻ 0`. -/
theorem hasDerivAt_finiteCGF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) {lam : ℝ}
    (hpos : (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef) :
    HasDerivAt
      (fun t : ℝ ↦
        ((N + 2 : ℝ)⁻¹) *
          Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X (N + 2) ω) ∂P))
      ((2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d,
          (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i))
      lam := by
  let m := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  have hopen := isOpen_posDef_invTrajectoryCov_sub_smul S S₀ L U R V N hS₀ hL hU hR
  have hev : (fun t : ℝ ↦ ((N + 2 : ℝ)⁻¹) *
        Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X (N + 2) ω) ∂P)) =ᶠ[𝓝 lam]
      (fun t : ℝ ↦ -(2 * (N + 2 : ℝ))⁻¹ * ∑ i, Real.log (1 - t * m i)) := by
    filter_upwards [hopen.mem_nhds hpos] with t ht
    rw [log_integral_exp_quadraticFunctional_eq_sum_eigenvalues hchain hS₀ hL hU hR N t ht]
    dsimp only [m]
    rw [mul_inv]
    ring
  have hterm : ∀ i : Fin (N + 2) × Fin d,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 - t * m i)) (-(m i) / (1 - lam * m i)) lam := by
    intro i
    have hne : 1 - lam * m i ≠ 0 :=
      (sub_pos.mpr ((posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N lam).mp
        hpos i)).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * m i) (-(m i)) lam := by
      simpa using (hasDerivAt_const lam (1 : ℝ)).fun_sub ((hasDerivAt_id lam).mul_const (m i))
    exact hlin.log hne
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i, Real.log (1 - t * m i))
      (∑ i, -(m i) / (1 - lam * m i)) lam :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hmul : HasDerivAt (fun t : ℝ ↦ -(2 * (N + 2 : ℝ))⁻¹ * ∑ i, Real.log (1 - t * m i))
      (-(2 * (N + 2 : ℝ))⁻¹ * ∑ i, -(m i) / (1 - lam * m i)) lam :=
    hsum.const_mul _
  have hd_eq : -(2 * (N + 2 : ℝ))⁻¹ * ∑ i, -(m i) / (1 - lam * m i) =
      (2 * (N + 2 : ℝ))⁻¹ * ∑ i, m i / (1 - lam * m i) := by
    simp_rw [neg_div, Finset.sum_neg_distrib]
    ring
  rw [hd_eq] at hmul
  exact hmul.congr_of_eventuallyEq hev

/-- Value of `deriv` of the finite-horizon scaled CGF at every `λ` with `Σ_N⁻¹ - λ M_N ≻ 0`. -/
theorem deriv_finiteCGF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) {lam : ℝ}
    (hpos : (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef) :
    deriv
      (fun t : ℝ ↦
        ((N + 2 : ℝ)⁻¹) *
          Real.log (∫ ω, Real.exp (t * quadraticFunctional L U R V X (N + 2) ω) ∂P))
      lam =
      (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d,
          (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - lam * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i) :=
  (hasDerivAt_finiteCGF hchain hS₀ hL hU hR N hpos).deriv

private theorem one_sub_mul_eigenvalue_pos_of_mem_Ico {d : ℕ} [NeZero d]
    {L U R : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (hξ : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹)
    (i : Fin (N + 2) × Fin d) :
    0 < 1 - t * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i := by
  let m := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  let ξ := Finset.univ.sup' Finset.univ_nonempty m
  change 0 < 1 - t * m i
  have hmi : m i ≤ ξ := Finset.le_sup' m (Finset.mem_univ i)
  have ht_mul : t * m i ≤ t * ξ := mul_le_mul_of_nonneg_left hmi ht.1
  have htξ : t * ξ < 1 := (lt_div_iff₀ hξ).mp (by simpa [div_eq_mul_inv, one_mul] using ht.2)
  linarith

/-- Whenever the largest whitened eigenvalue `ξ_N := sup' m_i` is positive, every `t ∈ [0, ξ_N⁻¹)`
keeps `Σ_N⁻¹ - t M_N` positive definite. -/
theorem posDef_invTrajectoryCov_sub_smul_of_mem_Ico {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ)
    (hξ : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹) :
    (invTrajectoryCov S S₀ N - t • quadMatrix L U R V N).PosDef :=
  (posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N t).mpr fun i ↦
    sub_pos.mp (one_sub_mul_eigenvalue_pos_of_mem_Ico hL hU hR S S₀ V N hξ ht i)

/-- Continuity of the finite-horizon CGF derivative `t ↦ (2(N + 2))⁻¹ ∑_i m_i / (1 - t m_i)` on
`[0, (sup' m_i)⁻¹)` whenever `0 < sup' m_i`. -/
theorem continuousOn_whitenedCGFDeriv {d : ℕ} [NeZero d]
    {L U R : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (hξ : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues) :
    ContinuousOn
      (fun t : ℝ ↦ (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d,
          (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - t * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i))
      (Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹) := by
  refine continuousOn_const.mul ?_
  fun_prop (disch :=
    exact fun t ht ↦ (one_sub_mul_eigenvalue_pos_of_mem_Ico hL hU hR S S₀ V N hξ ht _).ne')

/-- Monotonicity of the finite-horizon CGF derivative `t ↦ (2(N + 2))⁻¹ ∑_i m_i / (1 - t m_i)` on
`[0, (sup' m_i)⁻¹)` whenever `0 < sup' m_i`. -/
theorem monotoneOn_whitenedCGFDeriv {d : ℕ} [NeZero d]
    {L U R : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (hξ : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues) :
    MonotoneOn
      (fun t : ℝ ↦ (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d,
          (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - t * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i))
      (Set.Ico 0 (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹) := by
  let m := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hpos₁ := one_sub_mul_eigenvalue_pos_of_mem_Ico hL hU hR S S₀ V N hξ ht₁ i
  have hpos₂ := one_sub_mul_eigenvalue_pos_of_mem_Ico hL hU hR S S₀ V N hξ ht₂ i
  have hdiff : 0 ≤ m i / (1 - t₂ * m i) - m i / (1 - t₁ * m i) := by
    have hm₁ : 1 - t₁ * m i ≠ 0 := hpos₁.ne'
    have hm₂ : 1 - t₂ * m i ≠ 0 := hpos₂.ne'
    have heq : m i / (1 - t₂ * m i) - m i / (1 - t₁ * m i) =
        (t₂ - t₁) * (m i) ^ 2 / ((1 - t₂ * m i) * (1 - t₁ * m i)) := by
      rw [div_sub_div _ _ hm₂ hm₁]
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁₂) (sq_nonneg _))
      (mul_pos hpos₂ hpos₁).le
  linarith

/-- As `t → (ξ_N)⁻¹` from the left with `ξ_N := sup' m_i > 0`, the finite-horizon CGF derivative
diverges to `+∞`. -/
theorem tendsto_whitenedCGFDeriv_nhdsLT {d : ℕ} [NeZero d]
    {L U R : Matrix (Fin d) (Fin d) ℝ} (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S S₀ V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (hξ : 0 < Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues) :
    Tendsto
      (fun t : ℝ ↦ (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d,
          (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - t * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i))
      (𝓝[<] (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹)
      atTop := by
  let m := (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  let ξ := Finset.univ.sup' Finset.univ_nonempty m
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  have h1t_pos : Tendsto (fun t : ℝ ↦ 1 - t * ξ) (𝓝[<] ξ⁻¹) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have htend : Tendsto (fun t : ℝ ↦ 1 - t * ξ) (𝓝 ξ⁻¹) (𝓝 (1 - ξ⁻¹ * ξ)) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.tendsto
      rw [inv_mul_cancel₀ hξ.ne', sub_self] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < ξ⁻¹)
      change 0 < 1 - t * ξ
      have htξ : t * ξ < 1 := (lt_div_iff₀ hξ).mp (by simpa [div_eq_mul_inv, one_mul] using ht)
      linarith
  have hi₀_top : Tendsto (fun t : ℝ ↦ ξ / (1 - t * ξ)) (𝓝[<] ξ⁻¹) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop hξ (tendsto_inv_nhdsGT_zero.comp h1t_pos)
  let B : ℝ := ∑ i ∈ Finset.univ.erase i₀, min 0 (m i)
  have hsum_ge : ∀ᶠ t in 𝓝[<] ξ⁻¹,
      (2 * (N + 2 : ℝ))⁻¹ * (ξ / (1 - t * ξ) + B) ≤
        (2 * (N + 2 : ℝ))⁻¹ * ∑ i : Fin (N + 2) × Fin d, m i / (1 - t * m i) := by
    have hIco : Set.Ico 0 ξ⁻¹ ∈ 𝓝[<] ξ⁻¹ := Ico_mem_nhdsLT (inv_pos.mpr hξ)
    filter_upwards [hIco] with t ht
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← hi₀]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hpos_i := one_sub_mul_eigenvalue_pos_of_mem_Ico hL hU hR S S₀ V N hξ ht i
    by_cases hmi : 0 ≤ m i
    · exact (min_le_left 0 (m i)).trans (div_nonneg hmi hpos_i.le)
    · have hmi_lt : m i < 0 := not_le.mp hmi
      have hden_ge : 1 ≤ 1 - t * m i := by nlinarith [ht.1]
      have hdiv : m i ≤ m i / (1 - t * m i) := by
        rw [le_div_iff₀ hpos_i]
        nlinarith [ht.1]
      exact (min_le_right 0 (m i)).trans hdiv
  have hc_pos : (0 : ℝ) < (2 * (N + 2 : ℝ))⁻¹ := by positivity
  have hlower_top : Tendsto (fun t : ℝ ↦ (2 * (N + 2 : ℝ))⁻¹ * (ξ / (1 - t * ξ) + B))
      (𝓝[<] ξ⁻¹) atTop :=
    Tendsto.const_mul_atTop hc_pos (hi₀_top.atTop_add tendsto_const_nhds)
  exact tendsto_atTop_mono' _ hsum_ge hlower_top

end FiniteCGFAndDerivative

/-! ### 3. Generalized Complex Rayleigh Quotient and Eigenvalue Extrema -/

section GeneralizedRayleigh

/-- Generalized complex Rayleigh quotient
`Re⟨z, M_N z⟩ / Re⟨z, Σ_N⁻¹ z⟩` appearing in the spectral characterization of the domain `Λ`. -/
def genRayleigh {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)) : ℝ :=
  (inner ℂ z ((quadMatrix L U R V N).map Complex.ofRealHom |>.toEuclideanLin z)).re /
    (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re

theorem genRayleigh_def {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)) :
    genRayleigh S S₀ L U R V N z =
      (inner ℂ z ((quadMatrix L U R V N).map Complex.ofRealHom |>.toEuclideanLin z)).re /
        (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re := by
  rfl

private theorem map_ofRealHom_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom :=
  Matrix.map_mul

private theorem map_ofRealHom_conjTranspose_eq_transpose {ι : Type*} (A : Matrix ι ι ℝ) :
    (A.map Complex.ofRealHom)ᴴ = (Aᵀ).map Complex.ofRealHom := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem re_inner_complex_ofReal_eq_re_add_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℂ ι) :
    (inner ℂ z ((A.map Complex.ofRealHom).toEuclideanLin z)).re =
      inner ℝ (WithLp.toLp 2 fun i ↦ (z.ofLp i).re)
        (A.toEuclideanLin (WithLp.toLp 2 fun i ↦ (z.ofLp i).re)) +
      inner ℝ (WithLp.toLp 2 fun i ↦ (z.ofLp i).im)
        (A.toEuclideanLin (WithLp.toLp 2 fun i ↦ (z.ofLp i).im)) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_sq_complex_eq_re_sq_add_im_sq {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℂ ι) :
    ‖z‖ ^ 2 =
      ‖(WithLp.toLp 2 fun i ↦ (z.ofLp i).re : EuclideanSpace ℝ ι)‖ ^ 2 +
      ‖(WithLp.toLp 2 fun i ↦ (z.ofLp i).im : EuclideanSpace ℝ ι)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hns := Complex.normSq_eq_norm_sq (z.ofLp i)
  rw [Complex.normSq_apply] at hns
  linarith [sq (z.ofLp i).re, sq (z.ofLp i).im]

private theorem inner_toEuclideanLin_between_extrema {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * ‖x‖ ^ 2 ≤
      inner ℝ x (A.toEuclideanLin x) ∧
    inner ℝ x (A.toEuclideanLin x) ≤
      Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * ‖x‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ j : ι, (b.repr x).ofLp j • b j := (b.sum_repr x).symm
  have hnorm : ‖x‖ ^ 2 = ∑ j : ι, ((b.repr x).ofLp j) ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hquad := hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ (b.repr x).ofLp j)
  simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] at hquad
  rw [← hx] at hquad
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ j)) (sq_nonneg _)

private theorem genRayleigh_eq_whitened {d : ℕ} {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (N : ℕ) (z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)) :
    let A := CFC.sqrt (trajectoryCovGen S S₀ (N + 2))
    let w := ((A⁻¹).map Complex.ofRealHom).toEuclideanLin z
    (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re =
        ‖w‖ ^ 2 ∧
      (w ≠ 0 ↔ z ≠ 0) ∧
      genRayleigh S S₀ L U R V N z =
        (inner ℂ w ((whitenedQuadMatrix S S₀ L U R V N).map Complex.ofRealHom
          |>.toEuclideanLin w)).re / ‖w‖ ^ 2 := by
  let covN := trajectoryCovGen S S₀ (N + 2)
  let A := CFC.sqrt covN
  have hcov : covN.PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  have hA_det : A.det ≠ 0 := by
    have hpos := hcov.det_pos
    rw [hcov.posSemidef.det_sqrt, RCLike.sqrt_real]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det)
  have hA_symm : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg covN)).isHermitian.eq
  let w := ((A⁻¹).map Complex.ofRealHom).toEuclideanLin z
  have hz_eq : z = (A.map Complex.ofRealHom).toEuclideanLin w := by
    dsimp only [w]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← map_ofRealHom_mul, hA_mul_inv,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hw_ne : w ≠ 0 ↔ z ≠ 0 := by
    constructor
    · intro hw hz
      apply hw
      dsimp only [w]
      rw [hz, map_zero]
    · intro hz hw
      apply hz
      rw [hz_eq, hw, map_zero]
  have hAc_herm : (A.map Complex.ofRealHom)ᴴ = A.map Complex.ofRealHom := by
    rw [map_ofRealHom_conjTranspose_eq_transpose, hA_symm]
  have hcov_inv_fac : invTrajectoryCov S S₀ N = A⁻¹ * A⁻¹ := by
    have h := hcov.inv_sub_eq_conjugate 0
    rw [inv_trajectoryCovGen_add_two S hS₀ N, sub_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, Matrix.mul_one] at h
    exact h
  have hden :
      (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re =
        ‖w‖ ^ 2 := by
    conv_lhs => rw [hz_eq]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, hAc_herm, ← map_ofRealHom_mul,
      ← map_ofRealHom_mul, hcov_inv_fac, ← Matrix.mul_assoc A A⁻¹ A⁻¹,
      hA_mul_inv, Matrix.one_mul, hA_inv_mul,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.toLpLin_one,
      LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hnum :
      (inner ℂ z ((quadMatrix L U R V N).map Complex.ofRealHom |>.toEuclideanLin z)).re =
        (inner ℂ w ((whitenedQuadMatrix S S₀ L U R V N).map Complex.ofRealHom
          |>.toEuclideanLin w)).re := by
    conv_lhs => rw [hz_eq]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, hAc_herm, ← map_ofRealHom_mul,
      ← map_ofRealHom_mul, whitenedQuadMatrix_def]
  refine ⟨hden, hw_ne, ?_⟩
  rw [genRayleigh_def, hnum, hden]

/-- Strict positivity of the denominator `Re⟨z, Σ_N⁻¹ z⟩` in `genRayleigh` for every `z ≠ 0`. -/
theorem inner_invTrajectoryCov_pos_of_ne_zero {d : ℕ}
    {S S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (N : ℕ)
    {z : EuclideanSpace ℂ (Fin (N + 2) × Fin d)} (hz : z ≠ 0) :
    0 < (inner ℂ z ((invTrajectoryCov S S₀ N).map Complex.ofRealHom |>.toEuclideanLin z)).re := by
  obtain ⟨hden, hw_ne, _⟩ := genRayleigh_eq_whitened (L := 0) (U := 0) (R := 0) (V := 0) hS₀ N z
  rw [hden]
  exact sq_pos_of_pos (norm_pos_iff.mpr (hw_ne.mpr hz))

/-- Upper boundedness of the image of `genRayleigh` over nonzero vectors, with explicit upper bound
`sup' m_i`. -/
theorem genRayleigh_bddAbove {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    BddAbove (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) := by
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  refine ⟨Finset.univ.sup' Finset.univ_nonempty hW.eigenvalues, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, hw_ne, hray⟩ := genRayleigh_eq_whitened (L := L) (U := U) (R := R) (V := V) hS₀ N z
  let w := (((CFC.sqrt (trajectoryCovGen S S₀ (N + 2)))⁻¹).map Complex.ofRealHom).toEuclideanLin z
  have hw0 : w ≠ 0 := hw_ne.mpr hz
  have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  rw [hray, div_le_iff₀ hwnorm, re_inner_complex_ofReal_eq_re_add_im,
    norm_sq_complex_eq_re_sq_add_im_sq, mul_add]
  exact add_le_add
    (inner_toEuclideanLin_between_extrema hW _).2
    (inner_toEuclideanLin_between_extrema hW _).2

/-- Lower boundedness of the image of `genRayleigh` over nonzero vectors, with explicit lower bound
`inf' m_i`. -/
theorem genRayleigh_bddBelow {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    BddBelow (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) := by
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  refine ⟨Finset.univ.inf' Finset.univ_nonempty hW.eigenvalues, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, hw_ne, hray⟩ := genRayleigh_eq_whitened (L := L) (U := U) (R := R) (V := V) hS₀ N z
  let w := (((CFC.sqrt (trajectoryCovGen S S₀ (N + 2)))⁻¹).map Complex.ofRealHom).toEuclideanLin z
  have hw0 : w ≠ 0 := hw_ne.mpr hz
  have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  rw [hray, le_div_iff₀ hwnorm, re_inner_complex_ofReal_eq_re_add_im,
    norm_sq_complex_eq_re_sq_add_im_sq, mul_add]
  exact add_le_add
    (inner_toEuclideanLin_between_extrema hW _).1
    (inner_toEuclideanLin_between_extrema hW _).1

private theorem exists_genRayleigh_eq_eigenvalue {d : ℕ}
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ)
    (i : Fin (N + 2) × Fin d) :
    ∃ z : EuclideanSpace ℂ (Fin (N + 2) × Fin d), z ≠ 0 ∧
      genRayleigh S S₀ L U R V N z =
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i := by
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  let W := whitenedQuadMatrix S S₀ L U R V N
  let A := CFC.sqrt (trajectoryCovGen S S₀ (N + 2))
  have hcov : (trajectoryCovGen S S₀ (N + 2)).PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  have hA_det : A.det ≠ 0 := by
    have hpos := hcov.det_pos
    rw [hcov.posSemidef.det_sqrt, RCLike.sqrt_real]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  let v : EuclideanSpace ℝ (Fin (N + 2) × Fin d) := hW.eigenvectorBasis i
  let w : EuclideanSpace ℂ (Fin (N + 2) × Fin d) := WithLp.toLp 2 fun p ↦ (v.ofLp p : ℂ)
  let z : EuclideanSpace ℂ (Fin (N + 2) × Fin d) := (A.map Complex.ofRealHom).toEuclideanLin w
  have hv_norm : ‖v‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    rw [norm_sq_complex_eq_re_sq_add_im_sq]
    have hre : (WithLp.toLp 2 fun p ↦ (w.ofLp p).re) = v := by ext p; rfl
    have him : (WithLp.toLp 2 fun p ↦ (w.ofLp p).im) = 0 := by ext p; rfl
    rw [hre, him, hv_norm, norm_zero]
    ring
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith
  have hw_back : ((A⁻¹).map Complex.ofRealHom).toEuclideanLin z = w := by
    dsimp only [z]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, ← map_ofRealHom_mul, hA_inv_mul,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hz0 : z ≠ 0 := fun hz ↦ hw0 (by rw [← hw_back, hz, map_zero])
  obtain ⟨_, _, hray⟩ := genRayleigh_eq_whitened (L := L) (U := U) (R := R) (V := V) hS₀ N z
  refine ⟨z, hz0, ?_⟩
  change genRayleigh S S₀ L U R V N z = hW.eigenvalues i
  rw [hray, hw_back, hw_norm, div_one, re_inner_complex_ofReal_eq_re_add_im]
  have hre : (WithLp.toLp 2 fun p ↦ (w.ofLp p).re) = v := by ext p; rfl
  have him : (WithLp.toLp 2 fun p ↦ (w.ofLp p).im) = 0 := by ext p; rfl
  rw [hre, him, map_zero, inner_zero_left, add_zero]
  have hv_eig : W.toEuclideanLin v = hW.eigenvalues i • v :=
    hW.toEuclideanLin_eigenvectorBasis i
  rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
  ring

/-- Identification of `sSup {genRayleigh S S₀ L U R V N z | z ≠ 0}` with the largest eigenvalue
of `whitenedQuadMatrix S S₀ L U R V N`. -/
theorem sSup_genRayleigh_eq_sup'_eigenvalues {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    sSup (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) =
      Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues := by
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  let Sset := genRayleigh S S₀ L U R V N '' {z | z ≠ 0}
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hW.eigenvalues
  obtain ⟨z₀, hz₀, hray₀⟩ := exists_genRayleigh_eq_eigenvalue hS₀ hL hU hR N i₀
  have hne : Sset.Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hw_ne, hray⟩ :=
      genRayleigh_eq_whitened (L := L) (U := U) (R := R) (V := V) hS₀ N z
    let w := (((CFC.sqrt (trajectoryCovGen S S₀ (N + 2)))⁻¹).map
      Complex.ofRealHom).toEuclideanLin z
    have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw_ne.mpr hz))
    rw [hray, div_le_iff₀ hwnorm, re_inner_complex_ofReal_eq_re_add_im,
      norm_sq_complex_eq_re_sq_add_im_sq, mul_add]
    exact add_le_add
      (inner_toEuclideanLin_between_extrema hW _).2
      (inner_toEuclideanLin_between_extrema hW _).2
  · rw [hi₀, ← hray₀]
    exact le_csSup (genRayleigh_bddAbove hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩

/-- Identification of `sInf {genRayleigh S S₀ L U R V N z | z ≠ 0}` with the smallest eigenvalue
of `whitenedQuadMatrix S S₀ L U R V N`. -/
theorem sInf_genRayleigh_eq_inf'_eigenvalues {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) :
    sInf (genRayleigh S S₀ L U R V N '' {z | z ≠ 0}) =
      Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues := by
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  let Sset := genRayleigh S S₀ L U R V N '' {z | z ≠ 0}
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hW.eigenvalues
  obtain ⟨z₀, hz₀, hray₀⟩ := exists_genRayleigh_eq_eigenvalue hS₀ hL hU hR N i₀
  have hne : Sset.Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [hi₀, ← hray₀]
    exact csInf_le (genRayleigh_bddBelow hS₀ hL hU hR N) ⟨z₀, hz₀, rfl⟩
  · refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hw_ne, hray⟩ :=
      genRayleigh_eq_whitened (L := L) (U := U) (R := R) (V := V) hS₀ N z
    let w := (((CFC.sqrt (trajectoryCovGen S S₀ (N + 2)))⁻¹).map
      Complex.ofRealHom).toEuclideanLin z
    have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw_ne.mpr hz))
    rw [hray, le_div_iff₀ hwnorm, re_inner_complex_ofReal_eq_re_add_im,
      norm_sq_complex_eq_re_sq_add_im_sq, mul_add]
    exact add_le_add
      (inner_toEuclideanLin_between_extrema hW _).1
      (inner_toEuclideanLin_between_extrema hW _).1

end GeneralizedRayleigh

/-! ### 4. Tilted Standard Gaussian Whitening -/

section TiltedWhitening

/-- Under the exponentially tilted probability measure `μ := P_{η, N+2}` (with `Σ_N⁻¹ - η M_N ≻ 0`),
there exists a family `Y` of i.i.d. standard normal random variables realizing the quadratic
functional as `W_{N+2} = (1/2) ∑_i (m_i / (1 - η m_i)) Y_i^2`. -/
theorem exists_tilted_whitened_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (η : ℝ)
    (hpos : (invTrajectoryCov S S₀ N - η • quadMatrix L U R V N).PosDef) :
    ∃ Y : (Fin (N + 2) × Fin d) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧
      iIndepFun Y (tiltedProb P (quadraticFunctional L U R V X) η (N + 2)) ∧
      (∀ i, HasLaw (Y i) (gaussianReal 0 1)
        (tiltedProb P (quadraticFunctional L U R V X) η (N + 2))) ∧
      ∀ ω, quadraticFunctional L U R V X (N + 2) ω =
        (1 / 2 : ℝ) * ∑ i : Fin (N + 2) × Fin d,
          ((isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
            (1 - η * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i)) *
            (Y i ω) ^ 2 := by
  let ι := Fin (N + 2) × Fin d
  let covN := trajectoryCovGen S S₀ (N + 2)
  let M_N := quadMatrix L U R V N
  let W := whitenedQuadMatrix S S₀ L U R V N
  let hW := isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N
  let m := hW.eigenvalues
  let A := CFC.sqrt covN
  let Umat : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
  let O : Matrix ι ι ℝ := Umatᵀ
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (1 - η * m i)
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (1 - η * m i))⁻¹
  let B : Matrix ι ι ℝ := D * O * A⁻¹
  let Binv : Matrix ι ι ℝ := A * Umat * Dinv
  have hcov : covN.PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  have hA_det_pos : 0 < A.det := by
    rw [hcov.posSemidef.det_sqrt, RCLike.sqrt_real]
    exact Real.sqrt_pos.mpr hcov.det_pos
  have hA_det : A.det ≠ 0 := hA_det_pos.ne'
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det)
  have hA_symm : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg covN)).isHermitian.eq
  have heig_pos : ∀ i : ι, 0 < 1 - η * m i := fun i ↦
    sub_pos.mpr ((posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N η).mp hpos i)
  have hsqrt_pos : ∀ i : ι, 0 < Real.sqrt (1 - η * m i) := fun i ↦ Real.sqrt_pos.mpr (heig_pos i)
  have hU_mul : Umat * O = 1 := by
    change (hW.eigenvectorUnitary : Matrix ι ι ℝ) *
        (star hW.eigenvectorUnitary : Matrix ι ι ℝ) = 1
    exact Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hO_mul : O * Umat = 1 := by
    change (star hW.eigenvectorUnitary : Matrix ι ι ℝ) *
        (hW.eigenvectorUnitary : Matrix ι ι ℝ) = 1
    exact Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hD_mul : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (hsqrt_pos i).ne'
  have hDinv_mul : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (hsqrt_pos i).ne'
  have hBinv_B : Binv * B = 1 := by
    calc (A * Umat * Dinv) * (D * O * A⁻¹)
        = A * Umat * (Dinv * D) * O * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * (Umat * O) * A⁻¹ := by rw [hDinv_mul, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, mul_one, hA_mul_inv]
  have hB_Binv : B * Binv = 1 := by
    calc (D * O * A⁻¹) * (A * Umat * Dinv)
        = D * O * (A⁻¹ * A) * Umat * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * (O * Umat) * Dinv := by rw [hA_inv_mul, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hO_mul, mul_one, hD_mul]
  have hB_det : B.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hBinv_B
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hB_inv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hB_Binv
  have hBinv_tr : Binvᵀ = Dinv * O * A := by
    simp only [Binv, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hA_symm, O, Dinv, Matrix.mul_assoc]
  have hspec : O * W * Umat = Matrix.diagonal m := by
    have hs := hW.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      RCLike.ofReal_real_eq_id, Function.id_comp, O, Umat, W, m] using hs
  have hquad_mat : Binvᵀ * M_N * Binv = Matrix.diagonal fun i ↦ m i / (1 - η * m i) := by
    calc Binvᵀ * M_N * Binv
        = Dinv * O * (A * M_N * A) * Umat * Dinv := by
            rw [hBinv_tr]
            simp only [Binv, Matrix.mul_assoc]
      _ = Dinv * (O * W * Umat) * Dinv := by
            dsimp only [W, A, covN, M_N]
            rw [← whitenedQuadMatrix_def]
            simp only [Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal m * Dinv := by rw [hspec]
      _ = Matrix.diagonal fun i ↦ m i / (1 - η * m i) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext i
            rw [← div_eq_mul_inv, inv_mul_eq_div, div_div,
              Real.mul_self_sqrt (heig_pos i).le]
  let Z := flatTraj X (N + 2)
  let Yvec : Ω → EuclideanSpace ℝ ι := fun ω ↦ B.toEuclideanLin (Z ω)
  let Y : ι → Ω → ℝ := fun i ω ↦ (Yvec ω).ofLp i
  have hZ_meas : Measurable Z := measurable_flatTraj hchain.measurable_X (N + 2)
  have hYvec_meas : Measurable Yvec :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.measurable.comp hZ_meas
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    ((measurable_pi_apply i).comp (EuclideanSpace.equiv ι ℝ).continuous.measurable).comp hYvec_meas
  have hW_eq : ∀ ω, quadraticFunctional L U R V X (N + 2) ω =
      (1 / 2 : ℝ) * ∑ i : ι, (m i / (1 - η * m i)) * (Y i ω) ^ 2 := by
    intro ω
    have hZ_eq : Z ω = Binv.toEuclideanLin (Yvec ω) := by
      dsimp only [Yvec]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hBinv_B, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [quadraticFunctional_add_two_eq_inner]
    change (1 / 2 : ℝ) * inner ℝ (Z ω) (M_N.toEuclideanLin (Z ω)) = _
    conv_lhs => rw [hZ_eq]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      hquad_mat]
    congr 1
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial, Y]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let μ := tiltedProb P (quadraticFunctional L U R V X) η (N + 2)
  have hint_exp : Integrable
      (fun ω ↦ Real.exp (η * quadraticFunctional L U R V X (N + 2) ω)) P :=
    (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR N η).mpr hpos
  have : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [tiltedProb_def]
    exact isProbabilityMeasure_tilted hint_exp
  let C : ℝ := ∫ ω, Real.exp (η * quadraticFunctional L U R V X (N + 2) ω) ∂P
  have hC_pos : 0 < C :=
    integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hint_exp |>.mpr (by
      have hsupp : Function.support
          (fun ω ↦ Real.exp (η * quadraticFunctional L U R V X (N + 2) ω)) = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (Real.exp_pos _).ne'
      rw [hsupp]
      simp)
  have hC_eq : C = (∏ i : ι, (1 - η * m i)) ^ (-(1 / 2 : ℝ)) :=
    integral_exp_quadraticFunctional_eq_prod_eigenvalues hchain hS₀ hL hU hR N η hpos
  let g : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (η * ((1 / 2 : ℝ) * inner ℝ x (M_N.toEuclideanLin x))) / C)
  have hg_meas : Measurable g := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (η * ((1 / 2 : ℝ) * inner ℝ x (M_N.toEuclideanLin x))) / C) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M_N).continuous)))).div_const C
    exact hcont.measurable.ennreal_ofReal
  have hμ_eq : μ = P.withDensity (g ∘ Z) := by
    dsimp only [μ]
    rw [tiltedProb_def, tilted_eq_withDensity_nnreal]
    refine withDensity_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [g, Z, M_N, C]
    rw [Function.comp_apply, ← quadraticFunctional_add_two_eq_inner,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg (Real.exp_pos _).le hC_pos.le)]
  have hmap_Z : μ.map Z =
      volume.withDensity (fun x ↦ multivariateGaussianPDF 0 covN x * g x) := by
    rw [hμ_eq, Measure.map_withDensity_comp hZ_meas hg_meas,
      (hasLaw_flatTraj hchain hS₀.posSemidef (N + 2)).map_eq,
      multivariateGaussian_eq_withDensity hcov 0,
      ← MeasureTheory.withDensity_mul volume (measurable_multivariateGaussianPDF 0 covN) hg_meas]
    rfl
  let eB : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := B.toEuclideanCLE hB_det
  have hYvec_eq : Yvec = (fun x ↦ 0 + eB x) ∘ Z := by
    funext ω
    simp [Yvec, eB, Matrix.toEuclideanCLE_apply]
  have hO_det_abs : |O.det| = 1 := by
    have hsq : O.det ^ 2 = 1 := by
      have hd := congrArg Matrix.det hO_mul
      have hUdet : Umat.det = O.det := (Matrix.det_transpose Umat).symm
      rw [Matrix.det_mul, hUdet, ← sq, Matrix.det_one] at hd
      exact hd
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hD_det_pos : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hsqrt_pos i
  have hD_det_inv_C : (D.det)⁻¹ / C = 1 := by
    have hD_eq : D.det = (∏ i : ι, (1 - η * m i)) ^ (1 / 2 : ℝ) := by
      rw [Matrix.det_diagonal]
      have hr : ∀ i : ι, Real.sqrt (1 - η * m i) = (1 - η * m i) ^ (1 / 2 : ℝ) := fun i ↦
        Real.sqrt_eq_rpow _
      simp_rw [hr]
      have hprod_pos : 0 < ∏ i : ι, (1 - η * m i) := Finset.prod_pos fun i _ ↦ heig_pos i
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Real.mul_rpow (heig_pos a).le (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le)]
    rw [hD_eq, hC_eq, Real.rpow_neg (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le),
      div_inv_eq_mul, inv_mul_cancel₀]
    exact (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ heig_pos i) _).ne'
  have hB_det_inv_abs : |(B.det)⁻¹| = A.det * (D.det)⁻¹ := by
    have hBd : B.det = D.det * O.det * (A.det)⁻¹ := by
      simp only [B, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hBd, abs_inv, abs_mul, abs_mul, abs_inv, hO_det_abs, mul_one,
      abs_of_pos hD_det_pos, abs_of_pos hA_det_pos, mul_inv, inv_inv, mul_comm]
  have hcov_det_cancel : A.det * covN.det ^ (-(1 : ℝ) / 2) = 1 := by
    have hA_eq : A.det = Real.sqrt covN.det := by
      rw [hcov.posSemidef.det_sqrt, RCLike.sqrt_real]
    rw [hA_eq, Real.sqrt_eq_rpow, ← Real.rpow_add hcov.det_pos]
    norm_num
  have hquad_exp : ∀ y : EuclideanSpace ℝ ι,
      -inner ℝ (Binv.toEuclideanLin y) (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) / 2 +
          η * ((1 / 2 : ℝ) * inner ℝ (Binv.toEuclideanLin y)
            (M_N.toEuclideanLin (Binv.toEuclideanLin y))) =
        -‖y‖ ^ 2 / 2 := by
    intro y
    have hsub_mat : Binvᵀ * (covN⁻¹ - η • M_N) * Binv = 1 := by
      have hconj := hcov.inv_sub_smul_eq_conjugate M_N η
      rw [hconj, hBinv_tr]
      have h1 : (1 - η • (A * M_N * A)) =
          Umat * Matrix.diagonal (fun i ↦ 1 - η * m i) * O := by
        have hd := hW.one_sub_smul_eq_conjStarAlgAut_diagonal η
        dsimp only [A, covN, M_N]
        rw [← whitenedQuadMatrix_def]
        simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
          id_eq, Umat, O, m] using hd
      calc (Dinv * O * A) * (A⁻¹ * (1 - η • (A * M_N * A)) * A⁻¹) * (A * Umat * Dinv)
          = Dinv * O * (A * A⁻¹) * (1 - η • (A * M_N * A)) * (A⁻¹ * A) * Umat * Dinv := by
              simp only [Matrix.mul_assoc]
        _ = Dinv * (O * Umat) * Matrix.diagonal (fun i ↦ 1 - η * m i) * (O * Umat) * Dinv := by
              rw [hA_mul_inv, hA_inv_mul]
              simp only [mul_one]
              rw [h1]
              simp only [Matrix.mul_assoc]
        _ = Dinv * Matrix.diagonal (fun i ↦ 1 - η * m i) * Dinv := by
              rw [hO_mul, mul_one, mul_one]
        _ = 1 := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              convert Matrix.diagonal_one with i
              calc (Real.sqrt (1 - η * m i))⁻¹ * (1 - η * m i) *
                    (Real.sqrt (1 - η * m i))⁻¹
                  = (1 - η * m i) *
                      ((Real.sqrt (1 - η * m i))⁻¹ * (Real.sqrt (1 - η * m i))⁻¹) := by ring
                _ = (1 - η * m i) *
                      (Real.sqrt (1 - η * m i) * Real.sqrt (1 - η * m i))⁻¹ := by
                    rw [mul_inv]
                _ = (1 - η * m i) * (1 - η * m i)⁻¹ := by
                    rw [Real.mul_self_sqrt (heig_pos i).le]
                _ = 1 := mul_inv_cancel₀ (heig_pos i).ne'
    have hinner_diff :
        inner ℝ (Binv.toEuclideanLin y) (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) -
          η * inner ℝ (Binv.toEuclideanLin y) (M_N.toEuclideanLin (Binv.toEuclideanLin y)) =
          ‖y‖ ^ 2 := by
      have h1 :
          inner ℝ (Binv.toEuclideanLin y)
            ((covN⁻¹ - η • M_N).toEuclideanLin (Binv.toEuclideanLin y)) =
            inner ℝ (Binv.toEuclideanLin y) (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) -
              η * inner ℝ (Binv.toEuclideanLin y) (M_N.toEuclideanLin (Binv.toEuclideanLin y)) := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          inner_sub_right, inner_smul_right]
      rw [← h1, Matrix.inner_toEuclideanLin_toEuclideanLin,
        Matrix.conjTranspose_eq_transpose_of_trivial, hsub_mat, Matrix.toLpLin_one,
        LinearMap.id_apply, real_inner_self_eq_norm_sq]
    linarith
  have hmap_Yvec : μ.map Yvec = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    rw [hYvec_eq, ← Measure.map_map (by fun_prop) hZ_meas, hmap_Z]
    have haff := Measure.map_affine_withDensity (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      eB 0 (fun x ↦ multivariateGaussianPDF 0 covN x * g x)
    rw [haff, Matrix.det_toEuclideanCLE]
    rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    have heB_symm : eB.symm (y - 0) = Binv.toEuclideanLin y := by
      simp only [sub_zero, eB, Matrix.toEuclideanCLE_symm_apply, hB_inv_eq]
    dsimp only
    rw [heB_symm, multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    simp only [sub_zero, Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq, hB_det_inv_abs]
    have hdens :
        A.det * (D.det)⁻¹ *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * covN.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-inner ℝ (Binv.toEuclideanLin y)
              (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) / 2) *
            (Real.exp (η * ((1 / 2 : ℝ) * inner ℝ (Binv.toEuclideanLin y)
              (M_N.toEuclideanLin (Binv.toEuclideanLin y)))) / C)) =
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := by
      calc A.det * (D.det)⁻¹ *
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * covN.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-inner ℝ (Binv.toEuclideanLin y)
                (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) / 2) *
              (Real.exp (η * ((1 / 2 : ℝ) * inner ℝ (Binv.toEuclideanLin y)
                (M_N.toEuclideanLin (Binv.toEuclideanLin y)))) / C))
          = (A.det * covN.det ^ (-(1 : ℝ) / 2)) * ((D.det)⁻¹ / C) *
              (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              (Real.exp (-inner ℝ (Binv.toEuclideanLin y)
                (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) / 2) *
                Real.exp (η * ((1 / 2 : ℝ) * inner ℝ (Binv.toEuclideanLin y)
                  (M_N.toEuclideanLin (Binv.toEuclideanLin y))))) := by ring
        _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              Real.exp (-inner ℝ (Binv.toEuclideanLin y)
                (covN⁻¹.toEuclideanLin (Binv.toEuclideanLin y)) / 2 +
                η * ((1 / 2 : ℝ) * inner ℝ (Binv.toEuclideanLin y)
                  (M_N.toEuclideanLin (Binv.toEuclideanLin y)))) := by
            rw [hcov_det_cancel, hD_det_inv_C, one_mul, one_mul, Real.exp_add]
        _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := by
            rw [hquad_exp]
    exact hdens
  have hmap_pi : μ.map (fun ω i ↦ Y i ω) = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
    have hcomp : (fun ω i ↦ Y i ω) = WithLp.ofLp ∘ Yvec := rfl
    rw [hcomp, ← Measure.map_map (WithLp.measurable_ofLp 2 _) hYvec_meas,
      hmap_Yvec, multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := rfl
    simp [hid]
  have hindep : iIndepFun Y μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY_meas i).aemeasurable)).mpr (by
      rw [hmap_pi]
      congr 1; funext i
      have heval : Y i = Function.eval i ∘ (fun ω j ↦ Y j ω) := rfl
      rw [heval, ← Measure.map_map (measurable_pi_apply i)
        (Measurable.of_eval hY_meas), hmap_pi,
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq])
  have hlaw_each : ∀ i, HasLaw (Y i) (gaussianReal 0 1) μ := fun i ↦ by
    refine ⟨(hY_meas i).aemeasurable, ?_⟩
    have heval : Y i = Function.eval i ∘ (fun ω j ↦ Y j ω) := rfl
    rw [heval, ← Measure.map_map (measurable_pi_apply i)
      (Measurable.of_eval hY_meas), hmap_pi,
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq]
  exact ⟨Y, hY_meas, hindep, hlaw_each, hW_eq⟩

end TiltedWhitening

end Papers.arxiv_2204_08059
