module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.GaussFactorization
public import Papers.arxiv_2205_03844.RiemannHilbert

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Sets of Scattering Data and Uniqueness Theorem (`\label{thm:1}`)

Formalization of Section 5.1 (`\label{thm:1}`, Theorem 1) of Gerdjikov, Grahovski, and Stefanov
(`arXiv:2205.03844v1`):

1. **Minimal sets of scattering data (`\label{eq:58}`):** `MinimalScatteringDataT₁`,
   `MinimalScatteringDataT₂`, and `recover{S₀,S₁,T₀,T₁}{Plus,Minus}`.
2. **Analytic diagonal RHP factor (`\label{eq:dpm}`):** `HasAnalyticDiagonalFactor` and
   `HasAnalyticDiagonalFactor.isRegularRHPSolution` for `(D_ν^-)⁻¹ D_ν^+`.
3. **Theorem 1, Parts B and C:** `theorem1_partB_rhp_unique` and `theorem1_partC_potential_unique`
   (without redundant `hG` jump-invertibility hypotheses).
4. **Theorem 1, Part A (`\label{thm:1}`):** `theorem1_partA_sewing_from_T₁`,
   `theorem1_partA_from_T₁`, and `theorem1_partA_from_T₂` (deriving `D₁^± = D₂^±` via
   principal-minor extraction and diagonal RHP uniqueness from data on `l_0, l_1` only).
5. **Weight-pairing (`\label{eq:dpm}`) and `A₁⁽¹⁾` witness:** `weight_pairing_highest`,
   `weight_pairing_lowest`, and `sl2_theorem1_nontrivial_witness`.

## Source correspondence

In `main.tex` (Section 5.1): `\label{eq:58}`
(`MinimalScatteringDataT₁`, `MinimalScatteringDataT₂`, `recover*`); `\label{eq:dpm}`
(`HasAnalyticDiagonalFactor`, `weight_pairing_highest`, `weight_pairing_lowest`); `\label{thm:1}`
(`theorem1_partA_*`, `theorem1_partB_rhp_unique`, `theorem1_partC_potential_unique`).

## Notes

No errata in this module (`\label{eq:dpm}` L1056's printed ket typo is formalized in
`Errata.lean`, and
the proof of Theorem 1 in `main.tex` has a typographical duplicate `𝒯₁ and 𝒯₁` for `𝒯₁ and 𝒯₂`).
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix BigOperators Filter Topology

/-! ### Minimal Sets of Scattering Data `𝒯₁` and `𝒯₂` -/

/-- Minimal set `𝒯₁` (`\label{thm:1}`, `\label{eq:58}`): `τ_{0,α}^±(λ)` on `l_0` and
`τ_{1,α}^±(λ)` on `l_1`. -/
structure MinimalScatteringDataT₁ (r : ℕ) where
  /-- Plus reflection-type coefficients `τ_{0,α}^+(λ)` along ray `l_0`. -/
  tau0Plus : Fin (r + 1) → ℂ → ℂ
  /-- Minus reflection-type coefficients `τ_{0,α}^-(λ)` along ray `l_0`. -/
  tau0Minus : Fin (r + 1) → ℂ → ℂ
  /-- Plus reflection-type coefficients `τ_{1,α}^+(λ)` along ray `l_1`. -/
  tau1Plus : Fin (r + 1) → ℂ → ℂ
  /-- Minus reflection-type coefficients `τ_{1,α}^-(λ)` along ray `l_1`. -/
  tau1Minus : Fin (r + 1) → ℂ → ℂ

/-- Minimal set `𝒯₂` (`\label{thm:1}`, `\label{eq:58}`): `ρ_{0,α}^±(λ)` on `l_0` and
`ρ_{1,α}^±(λ)` on `l_1`. -/
structure MinimalScatteringDataT₂ (r : ℕ) where
  /-- Plus reflection-type coefficients `ρ_{0,α}^+(λ)` along ray `l_0`. -/
  rho0Plus : Fin (r + 1) → ℂ → ℂ
  /-- Minus reflection-type coefficients `ρ_{0,α}^-(λ)` along ray `l_0`. -/
  rho0Minus : Fin (r + 1) → ℂ → ℂ
  /-- Plus reflection-type coefficients `ρ_{1,α}^+(λ)` along ray `l_1`. -/
  rho1Plus : Fin (r + 1) → ℂ → ℂ
  /-- Minus reflection-type coefficients `ρ_{1,α}^-(λ)` along ray `l_1`. -/
  rho1Minus : Fin (r + 1) → ℂ → ℂ

section ExponentialRecovery
variable {r N : ℕ} {d : AdmissibleRootDatum r} (G : ExtendedChevalleyGenerators d N)

/-- Exponential recovery `S_0^+(λ) = exp(∑_{α ∈ δ_0} τ_{0,α}^+(λ) E_α)` (`\label{eq:58}`). -/
noncomputable def recoverS₀Plus (isDelta0 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta0 j = true, T₁.tau0Plus j lam • G.E j)
theorem recoverS₀Plus_def (isDelta0 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : recoverS₀Plus G isDelta0 T₁ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta0 j = true, T₁.tau0Plus j lam • G.E j) := by rfl

/-- Exponential recovery `S_0^-(λ) = exp(∑_{α ∈ δ_0} τ_{0,α}^-(λ) E_{-α})` (`\label{eq:58}`). -/
noncomputable def recoverS₀Minus (isDelta0 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta0 j = true, T₁.tau0Minus j lam • G.F j)
theorem recoverS₀Minus_def (isDelta0 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : recoverS₀Minus G isDelta0 T₁ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta0 j = true, T₁.tau0Minus j lam • G.F j) := by rfl

/-- Exponential recovery `S_1^+(λ) = exp(∑_{α ∈ δ_1} τ_{1,α}^+(λ) E_α)` (`\label{eq:58}`). -/
noncomputable def recoverS₁Plus (isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta1 j = true, T₁.tau1Plus j lam • G.E j)
theorem recoverS₁Plus_def (isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : recoverS₁Plus G isDelta1 T₁ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta1 j = true, T₁.tau1Plus j lam • G.E j) := by rfl

/-- Exponential recovery `S_1^-(λ) = exp(∑_{α ∈ δ_1} τ_{1,α}^-(λ) E_{-α})` (`\label{eq:58}`). -/
noncomputable def recoverS₁Minus (isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta1 j = true, T₁.tau1Minus j lam • G.F j)
theorem recoverS₁Minus_def (isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    (lam : ℂ) : recoverS₁Minus G isDelta1 T₁ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta1 j = true, T₁.tau1Minus j lam • G.F j) := by rfl

/-- Exponential recovery `T_0^-(λ) = exp(∑_{α ∈ δ_0} ρ_{0,α}^+(λ) E_{-α})` (`\label{eq:58}`). -/
noncomputable def recoverT₀Minus (isDelta0 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta0 j = true, T₂.rho0Plus j lam • G.F j)
theorem recoverT₀Minus_def (isDelta0 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : recoverT₀Minus G isDelta0 T₂ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta0 j = true, T₂.rho0Plus j lam • G.F j) := by rfl

/-- Exponential recovery `T_0^+(λ) = exp(∑_{α ∈ δ_0} ρ_{0,α}^-(λ) E_α)` (`\label{eq:58}`). -/
noncomputable def recoverT₀Plus (isDelta0 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta0 j = true, T₂.rho0Minus j lam • G.E j)
theorem recoverT₀Plus_def (isDelta0 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : recoverT₀Plus G isDelta0 T₂ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta0 j = true, T₂.rho0Minus j lam • G.E j) := by rfl

/-- Exponential recovery `T_1^-(λ) = exp(∑_{α ∈ δ_1} ρ_{1,α}^+(λ) E_{-α})` (`\label{eq:58}`). -/
noncomputable def recoverT₁Minus (isDelta1 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta1 j = true, T₂.rho1Plus j lam • G.F j)
theorem recoverT₁Minus_def (isDelta1 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : recoverT₁Minus G isDelta1 T₂ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta1 j = true, T₂.rho1Plus j lam • G.F j) := by rfl

/-- Exponential recovery `T_1^+(λ) = exp(∑_{α ∈ δ_1} ρ_{1,α}^-(λ) E_α)` (`\label{eq:58}`). -/
noncomputable def recoverT₁Plus (isDelta1 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (∑ j : Fin (r + 1) with isDelta1 j = true, T₂.rho1Minus j lam • G.E j)
theorem recoverT₁Plus_def (isDelta1 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    (lam : ℂ) : recoverT₁Plus G isDelta1 T₂ lam = NormedSpace.exp
      (∑ j : Fin (r + 1) with isDelta1 j = true, T₂.rho1Minus j lam • G.E j) := by rfl

end ExponentialRecovery

/-! ### Analytic Diagonal RHP Factor (`\label{eq:dpm}`) -/

/-- Sectorwise analytic invertible diagonal factor `Δ^ν(λ)` realizing the diagonal
Riemann--Hilbert problem `\label{eq:dpm}` with jump `(D_ν^-)⁻¹ D_ν^+` across each ray `l_ν`. -/
structure HasAnalyticDiagonalFactor {N h : ℕ} (GF : GaussFactorData N h)
    (Δ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  continuousOn_sector : ∀ ν < 2 * h, ContinuousOn (Δ ν) (spectralSector h ν)
  differentiableOn_interior : ∀ ν < 2 * h,
    DifferentiableOn ℂ (Δ ν) (interior (spectralSector h ν))
  isUnit : ∀ ν < 2 * h, ∀ lam ∈ spectralSector h ν, IsUnit (Δ ν lam)
  isDiag : ∀ ν < 2 * h, ∀ lam ∈ spectralSector h ν, (Δ ν lam).IsDiag
  tendsto_one : ∀ ν < 2 * h,
    Tendsto (Δ ν) (cocompact ℂ ⊓ Filter.principal (spectralSector h ν)) (𝓝 1)
  boundary_plus : ∀ ν < 2 * h, ∀ lam ∈ spectralHalfRay h ν, Δ ν lam = GF.DPlus ν lam
  boundary_minus : ∀ ν < 2 * h, ∀ lam ∈ spectralHalfRay h ν,
    Δ ((ν + 2 * h - 1) % (2 * h)) lam = GF.DMinus ν lam

/-- Every analytic diagonal factor `Δ` solves the regular Riemann--Hilbert problem with sewing
matrices `G_ν^{diag}(λ) = (D_ν^-(λ))⁻¹ D_ν^+(λ)`. -/
theorem HasAnalyticDiagonalFactor.isRegularRHPSolution {N h : ℕ}
    {GF : GaussFactorData N h} {Δ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΔ : HasAnalyticDiagonalFactor GF Δ) :
    IsRegularRHPSolution h N (fun ν lam ↦ (GF.DMinus ν lam)⁻¹ * GF.DPlus ν lam) Δ where
  continuousOn_sector := hΔ.continuousOn_sector
  differentiableOn_interior := hΔ.differentiableOn_interior
  jump ν hν lam hlam := by
    have hDM := (Matrix.isUnit_iff_isUnit_det _).mp (GF.isUnit_DMinus ν lam)
    rw [hΔ.boundary_plus ν hν lam hlam, hΔ.boundary_minus ν hν lam hlam, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hDM, Matrix.one_mul]
  tendsto_one := hΔ.tendsto_one
  isUnit := hΔ.isUnit

/-! ### Theorem 1, Parts B and C: Uniqueness of Regular RHP Solution and Potential `Q_x` -/

/-- **Theorem 1, Part B (`\label{thm:1}`):** uniqueness of the regular Riemann--Hilbert problem
solution `ξ^ν(x, t, λ)` directly from `IsRegularRHPSolution` via `rhpRatioGlobal`, Morera ray
gluing, and Liouville uniqueness. -/
theorem theorem1_partB_rhp_unique {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁) (hξ₂ : IsRegularRHPSolution h N G ξ₂) :
    ∀ ν < 2 * h, ∀ lam ∈ spectralSector h ν, ξ₁ ν lam = ξ₂ ν lam := by
  let Ψ := rhpRatioGlobal hh ξ₁ ξ₂
  have hΨ_one : Ψ = Function.const ℂ 1 := by
    ext lam i j
    have hcont_ij : Continuous (fun z : ℂ ↦ Ψ z i j) :=
      (continuous_apply_apply i j).comp (continuous_rhpRatioGlobal hh hξ₁ hξ₂)
    have hdiff_ij : DifferentiableOn ℂ (fun z ↦ Ψ z i j)
        (Set.univ \ ⋃ k : Fin (2 * h),
          {(r : ℂ) * Complex.exp ((spectralRayAngle h k.val : ℂ) * Complex.I) | r : ℝ}) := by
      simp_rw [← spectralFullRay_def]
      exact fun z hz ↦ (differentiableWithinAt_pi.mp ((differentiableWithinAt_pi.mp
        (differentiableOn_rhpRatioGlobal hh hξ₁ hξ₂ z hz)) i)) j
    have htend_ij : Tendsto (fun z ↦ Ψ z i j) (cocompact ℂ)
        (𝓝 ((1 : Matrix (Fin N) (Fin N) ℂ) i j)) :=
      ((continuous_apply_apply i j).continuousAt
        (x := (1 : Matrix (Fin N) (Fin N) ℂ))).tendsto.comp
        (tendsto_rhpRatioGlobal_one hh hξ₁ hξ₂)
    exact congrFun (Complex.eq_const_of_differentiable_off_rays_tendsto_cocompact
      (fun k : Fin (2 * h) ↦ spectralRayAngle h k.val) hcont_ij hdiff_ij htend_ij) lam
  intro ν hν lam hlam
  have hratio : ξ₁ ν lam * (ξ₂ ν lam)⁻¹ = 1 := by
    rw [← rhpRatioGlobal_eq_on_sector hh hξ₁ hξ₂ hν hlam]; exact congrFun hΨ_one lam
  rw [← Matrix.mul_one (ξ₁ ν lam),
    ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hξ₂.isUnit ν hν lam hlam)),
    ← Matrix.mul_assoc, hratio, Matrix.one_mul]

/-- **Theorem 1, Part C (`\label{thm:1}`):** unique recovery of the Lax potential `Q_x(x, t)`
from the `λ → ∞` asymptotic limit (`\label{eq:q-CBC}`) along any sector `Ω_ν` (`ν < 2h`), deduced
directly from Part B (`theorem1_partB_rhp_unique`). -/
theorem theorem1_partC_potential_unique {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁) (hξ₂ : IsRegularRHPSolution h N G ξ₂)
    {ν : ℕ} (hν : ν < 2 * h) (Jtilde Q₁ Q₂ : Matrix (Fin N) (Fin N) ℂ)
    (hQ₁ : Tendsto (reconstructedPotential Jtilde (ξ₁ ν))
      (cocompact ℂ ⊓ Filter.principal (spectralSector h ν)) (𝓝 Q₁))
    (hQ₂ : Tendsto (reconstructedPotential Jtilde (ξ₂ ν))
      (cocompact ℂ ⊓ Filter.principal (spectralSector h ν)) (𝓝 Q₂)) :
    Q₁ = Q₂ := by
  have heq_on : ∀ᶠ lam : ℂ in cocompact ℂ ⊓ Filter.principal (spectralSector h ν),
      reconstructedPotential Jtilde (ξ₁ ν) lam =
        reconstructedPotential Jtilde (ξ₂ ν) lam := by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with lam hlam
    simp only [reconstructedPotential_def, theorem1_partB_rhp_unique hh hξ₁ hξ₂ ν hν lam hlam]
  have hne : NeBot (cocompact ℂ ⊓ Filter.principal (spectralSector h ν)) := by
    rw [Filter.inf_principal_neBot_iff]; intro s hs
    obtain ⟨t, ht_c, ht_s⟩ := Filter.mem_cocompact.mp hs
    obtain ⟨R, hR⟩ := ht_c.isBounded.subset_closedBall (0 : ℂ)
    let r : ℝ := max R 0 + 1
    refine ⟨(r : ℂ) * Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I), ht_s fun hzt ↦ ?_,
      spectralHalfRay_subset_spectralSector_right h ν
        (by rw [spectralHalfRay_def]; exact ⟨r, by positivity, rfl⟩)⟩
    have hnorm := mem_closedBall_zero_iff.mp (hR hzt)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r),
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    linarith [le_max_left R 0]
  exact tendsto_nhds_unique (hQ₁.congr' heq_on) hQ₂

/-! ### Theorem 1, Part A: Unique Recovery of Gauss Factors, Sewing Functions, and `T_ν(λ)` -/

section Theorem1PartA
variable {r N h : ℕ} {d : AdmissibleRootDatum r} (G : ExtendedChevalleyGenerators d N)

private lemma isUnit_matrix_inv {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  obtain ⟨u, rfl⟩ := hA; exact ⟨u⁻¹, (Matrix.inv_eq_right_inv u.mul_inv).symm⟩

private lemma isDiag_comm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]

private lemma diag_inv_mul_eq_of_mul_inv_eq {N : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin N) (Fin N) ℂ}
    (hA₁ : A₁.IsDiag) (hB₁ : B₁.IsDiag) (hA₂ : A₂.IsDiag) (hB₂ : B₂.IsDiag)
    (hA₁u : IsUnit A₁) (hB₁u : IsUnit B₁) (hA₂u : IsUnit A₂) (hB₂u : IsUnit B₂)
    (heq : A₁ * B₁⁻¹ = A₂ * B₂⁻¹) : A₁⁻¹ * B₁ = A₂⁻¹ * B₂ := by
  have h1 : (A₁⁻¹ * B₁) * (A₁ * B₁⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₁, isDiag_comm hB₁ hA₁, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB₁u), Matrix.mul_one,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₁u)]
  have h2 : (A₂ * B₂⁻¹) * (A₂⁻¹ * B₂) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₂⁻¹, isDiag_comm (isDiag_inv hB₂) (isDiag_inv hA₂),
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB₂u),
      Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₂u)]
  rw [← Matrix.mul_one (A₁⁻¹ * B₁), ← h2, ← Matrix.mul_assoc, ← heq, h1, Matrix.one_mul]

private lemma gauss_D_mul_sew_mul_D_inv {N h : ℕ} (GF : GaussFactorData N h) (ν : ℕ) (lam : ℂ) :
    GF.DMinus ν lam * GF.sewingMatrix₀ ν lam * (GF.DPlus ν lam)⁻¹ =
      (GF.TPlus ν lam)⁻¹ * GF.TMinus ν lam := by
  rw [GF.gauss_sewing_identity ν lam]
  simp only [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (GF.isUnit_DMinus ν lam)),
    Matrix.one_mul]
  simp only [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (GF.isUnit_DPlus ν lam)),
    Matrix.mul_one]

private lemma zh_eq_of_ray01 {N h : ℕ} (hh : 0 < h) {Cg : Matrix (Fin N) (Fin N) ℂ}
    {X₁ X₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h1e : ∀ k z, X₁ (2 * k) z = Cg ^ k * X₁ 0 (z * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k)
    (h2e : ∀ k z, X₂ (2 * k) z = Cg ^ k * X₂ 0 (z * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k)
    (h1o : ∀ k z, X₁ (2 * k + 1) z =
      Cg ^ k * X₁ 1 (z * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k)
    (h2o : ∀ k z, X₂ (2 * k + 1) z =
      Cg ^ k * X₂ 1 (z * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k)
    (h0 : ∀ z ∈ spectralHalfRay h 0, X₁ 0 z = X₂ 0 z)
    (h1 : ∀ z ∈ spectralHalfRay h 1, X₁ 1 z = X₂ 1 z) :
    ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν, X₁ ν lam = X₂ ν lam := fun ν lam hlam ↦ by
  rcases Nat.even_or_odd ν with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k + k = 2 * k := by ring
    rw [hk] at hlam ⊢; rw [h1e, h2e, h0 _ (mem_spectralHalfRay_zh_even hh k hlam)]
  · rw [h1o, h2o, h1 _ (mem_spectralHalfRay_zh_odd hh k hlam)]

private lemma eq_D_of_diag_jump_eq {N h : ℕ} (hh : 0 < h)
    {GF₁ GF₂ : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh₁ : GF₁.HasZhSymmetry Cg) (hzh₂ : GF₂.HasZhSymmetry Cg)
    {Δ₁ Δ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΔ₁ : HasAnalyticDiagonalFactor GF₁ Δ₁) (hΔ₂ : HasAnalyticDiagonalFactor GF₂ Δ₂)
    (hDprod : ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν,
      (GF₁.DMinus ν lam)⁻¹ * GF₁.DPlus ν lam = (GF₂.DMinus ν lam)⁻¹ * GF₂.DPlus ν lam) :
    ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν,
      GF₁.DPlus ν lam = GF₂.DPlus ν lam ∧ GF₁.DMinus ν lam = GF₂.DMinus ν lam := by
  have hReg₂ : IsRegularRHPSolution h N (fun ν lam ↦ (GF₁.DMinus ν lam)⁻¹ * GF₁.DPlus ν lam) Δ₂ :=
    { continuousOn_sector := hΔ₂.continuousOn_sector
      differentiableOn_interior := hΔ₂.differentiableOn_interior
      jump := fun ν hν lam hlam ↦ by
        rw [hDprod ν lam hlam]; exact hΔ₂.isRegularRHPSolution.jump ν hν lam hlam
      tendsto_one := hΔ₂.tendsto_one, isUnit := hΔ₂.isUnit }
  have hΔeq := theorem1_partB_rhp_unique hh hΔ₁.isRegularRHPSolution hReg₂
  have hD01 : ∀ m < 2 * h, ∀ z ∈ spectralHalfRay h m,
      GF₁.DPlus m z = GF₂.DPlus m z ∧ GF₁.DMinus m z = GF₂.DMinus m z := fun m hm z hz ↦
    ⟨by rw [← hΔ₁.boundary_plus m hm z hz, ← hΔ₂.boundary_plus m hm z hz]
        exact hΔeq m hm z (spectralHalfRay_subset_spectralSector_right h m hz),
     by rw [← hΔ₁.boundary_minus m hm z hz, ← hΔ₂.boundary_minus m hm z hz]
        exact hΔeq _ (Nat.mod_lt _ (by omega)) z
          (spectralHalfRay_subset_spectralSector_left hh m hm hz)⟩
  exact fun ν lam hlam ↦
    ⟨zh_eq_of_ray01 hh (GF₁.zh_propagate_DPlus_even hzh₁) (GF₂.zh_propagate_DPlus_even hzh₂)
        (GF₁.zh_propagate_DPlus_odd hzh₁) (GF₂.zh_propagate_DPlus_odd hzh₂)
        (fun z hz ↦ (hD01 0 (by omega) z hz).1) (fun z hz ↦ (hD01 1 (by omega) z hz).1)
        ν lam hlam,
      zh_eq_of_ray01 hh (GF₁.zh_propagate_DMinus_even hzh₁) (GF₂.zh_propagate_DMinus_even hzh₂)
        (GF₁.zh_propagate_DMinus_odd hzh₁) (GF₂.zh_propagate_DMinus_odd hzh₂)
        (fun z hz ↦ (hD01 0 (by omega) z hz).2) (fun z hz ↦ (hD01 1 (by omega) z hz).2)
        ν lam hlam⟩

/-- **Unconditional sewing recovery from `𝒯₁` (`\label{thm:1}` A.1 & A.3):** `𝒯₁` on `l_0, l_1`
via `\label{eq:58}` and `ℤ_h`-propagation determines `S_ν^±(λ)` and `G_ν(x, t, λ)` for every
`ν : ℕ` and `λ ∈ l_ν`. -/
theorem theorem1_partA_sewing_from_T₁
    (isDelta0 isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    {GF₁ GF₂ : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hh : 0 < h) (hzh₁ : GF₁.HasZhSymmetry Cg) (hzh₂ : GF₂.HasZhSymmetry Cg)
    (h1_S0P : ∀ lam ∈ spectralHalfRay h 0, GF₁.SPlus 0 lam = recoverS₀Plus G isDelta0 T₁ lam)
    (h1_S0M : ∀ lam ∈ spectralHalfRay h 0, GF₁.SMinus 0 lam = recoverS₀Minus G isDelta0 T₁ lam)
    (h1_S1P : ∀ lam ∈ spectralHalfRay h 1, GF₁.SPlus 1 lam = recoverS₁Plus G isDelta1 T₁ lam)
    (h1_S1M : ∀ lam ∈ spectralHalfRay h 1, GF₁.SMinus 1 lam = recoverS₁Minus G isDelta1 T₁ lam)
    (h2_S0P : ∀ lam ∈ spectralHalfRay h 0, GF₂.SPlus 0 lam = recoverS₀Plus G isDelta0 T₁ lam)
    (h2_S0M : ∀ lam ∈ spectralHalfRay h 0, GF₂.SMinus 0 lam = recoverS₀Minus G isDelta0 T₁ lam)
    (h2_S1P : ∀ lam ∈ spectralHalfRay h 1, GF₂.SPlus 1 lam = recoverS₁Plus G isDelta1 T₁ lam)
    (h2_S1M : ∀ lam ∈ spectralHalfRay h 1, GF₂.SMinus 1 lam = recoverS₁Minus G isDelta1 T₁ lam)
    (Jtilde Itilde : Matrix (Fin N) (Fin N) ℂ) (x t : ℝ) :
    ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν,
      GF₁.SPlus ν lam = GF₂.SPlus ν lam ∧ GF₁.SMinus ν lam = GF₂.SMinus ν lam ∧
        GF₁.sewingMatrix Jtilde Itilde x t ν lam = GF₂.sewingMatrix Jtilde Itilde x t ν lam := by
  intro ν lam hlam
  have hSP := zh_eq_of_ray01 hh
    (GF₁.zh_propagate_SPlus_even hzh₁) (GF₂.zh_propagate_SPlus_even hzh₂)
    (GF₁.zh_propagate_SPlus_odd hzh₁) (GF₂.zh_propagate_SPlus_odd hzh₂)
    (fun z hz ↦ (h1_S0P z hz).trans (h2_S0P z hz).symm)
    (fun z hz ↦ (h1_S1P z hz).trans (h2_S1P z hz).symm) ν lam hlam
  have hSM := zh_eq_of_ray01 hh (GF₁.zh_propagate_SMinus_even hzh₁)
    (GF₂.zh_propagate_SMinus_even hzh₂) (GF₁.zh_propagate_SMinus_odd hzh₁)
    (GF₂.zh_propagate_SMinus_odd hzh₂) (fun z hz ↦ (h1_S0M z hz).trans (h2_S0M z hz).symm)
    (fun z hz ↦ (h1_S1M z hz).trans (h2_S1M z hz).symm) ν lam hlam
  exact ⟨hSP, hSM, by simp [GaussFactorData.sewingMatrix_def, GaussFactorData.sewingMatrix₀_def,
    hSP, hSM]⟩

/-- **Theorem 1, Part A from `𝒯₁` (`\label{thm:1}`):** recovers `S_ν^±, D_ν^±, T_ν^±, G_ν, T_ν`
on all rays `l_ν` from `𝒯₁` on `l_0, l_1`, analytic diagonal factors (`\label{eq:dpm}`), and
`T_ν^±`-unitriangularity. -/
theorem theorem1_partA_from_T₁
    (isDelta0 isDelta1 : Fin (r + 1) → Bool) (T₁ : MinimalScatteringDataT₁ r)
    {GF₁ GF₂ : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hh : 0 < h) (ord : ℕ → Fin N → ℕ) (hord : ∀ ν, Function.Injective (ord ν))
    (hzh₁ : GF₁.HasZhSymmetry Cg) (hzh₂ : GF₂.HasZhSymmetry Cg)
    (h1_S0P : ∀ lam ∈ spectralHalfRay h 0, GF₁.SPlus 0 lam = recoverS₀Plus G isDelta0 T₁ lam)
    (h1_S0M : ∀ lam ∈ spectralHalfRay h 0, GF₁.SMinus 0 lam = recoverS₀Minus G isDelta0 T₁ lam)
    (h1_S1P : ∀ lam ∈ spectralHalfRay h 1, GF₁.SPlus 1 lam = recoverS₁Plus G isDelta1 T₁ lam)
    (h1_S1M : ∀ lam ∈ spectralHalfRay h 1, GF₁.SMinus 1 lam = recoverS₁Minus G isDelta1 T₁ lam)
    (h2_S0P : ∀ lam ∈ spectralHalfRay h 0, GF₂.SPlus 0 lam = recoverS₀Plus G isDelta0 T₁ lam)
    (h2_S0M : ∀ lam ∈ spectralHalfRay h 0, GF₂.SMinus 0 lam = recoverS₀Minus G isDelta0 T₁ lam)
    (h2_S1P : ∀ lam ∈ spectralHalfRay h 1, GF₂.SPlus 1 lam = recoverS₁Plus G isDelta1 T₁ lam)
    (h2_S1M : ∀ lam ∈ spectralHalfRay h 1, GF₂.SMinus 1 lam = recoverS₁Minus G isDelta1 T₁ lam)
    {Δ₁ Δ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΔ₁ : HasAnalyticDiagonalFactor GF₁ Δ₁) (hΔ₂ : HasAnalyticDiagonalFactor GF₂ Δ₂)
    (hT_tri₁ : ∀ ν, ∀ lam ∈ spectralHalfRay h ν,
      IsUnitUpperTriangularRel (ord ν) (GF₁.TPlus ν lam) ∧
        IsUnitLowerTriangularRel (ord ν) (GF₁.TMinus ν lam))
    (hT_tri₂ : ∀ ν, ∀ lam ∈ spectralHalfRay h ν,
      IsUnitUpperTriangularRel (ord ν) (GF₂.TPlus ν lam) ∧
        IsUnitLowerTriangularRel (ord ν) (GF₂.TMinus ν lam))
    (Jtilde Itilde : Matrix (Fin N) (Fin N) ℂ) (x t : ℝ) :
    ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν,
      GF₁.SPlus ν lam = GF₂.SPlus ν lam ∧ GF₁.SMinus ν lam = GF₂.SMinus ν lam ∧
        GF₁.DPlus ν lam = GF₂.DPlus ν lam ∧ GF₁.DMinus ν lam = GF₂.DMinus ν lam ∧
        GF₁.TPlus ν lam = GF₂.TPlus ν lam ∧ GF₁.TMinus ν lam = GF₂.TMinus ν lam ∧
        GF₁.sewingMatrix Jtilde Itilde x t ν lam = GF₂.sewingMatrix Jtilde Itilde x t ν lam ∧
        GF₁.scatteringMatrix ν lam = GF₂.scatteringMatrix ν lam := by
  have hSall := theorem1_partA_sewing_from_T₁ G isDelta0 isDelta1 T₁ hh hzh₁ hzh₂
    h1_S0P h1_S0M h1_S1P h1_S1M h2_S0P h2_S0M h2_S1P h2_S1M Jtilde Itilde x t
  have hsew₀ : ∀ m, ∀ z ∈ spectralHalfRay h m, GF₁.sewingMatrix₀ m z = GF₂.sewingMatrix₀ m z :=
    fun m z hz ↦ by
      obtain ⟨hSP, hSM, _⟩ := hSall m z hz; simp [GaussFactorData.sewingMatrix₀_def, hSP, hSM]
  have hDeq := eq_D_of_diag_jump_eq hh hzh₁ hzh₂ hΔ₁ hΔ₂ fun m z hz ↦
    diag_mul_eq_of_diag_unitUpper_mul_unitLower_eq (hord m)
      (isDiag_inv (GF₁.isDiag_DMinus m z)) (GF₁.isDiag_DPlus m z)
      (isDiag_inv (GF₂.isDiag_DMinus m z)) (GF₂.isDiag_DPlus m z)
      (isUnit_matrix_inv (GF₁.isUnit_DMinus m z)) (GF₁.isUnit_DPlus m z)
      (isUnitUpperTriangularRel_inv (hord m) (hT_tri₁ m z hz).1)
      (isUnitUpperTriangularRel_inv (hord m) (hT_tri₂ m z hz).1)
      (hT_tri₁ m z hz).2 (hT_tri₂ m z hz).2
      (by rw [← GF₁.gauss_sewing_identity m z, ← GF₂.gauss_sewing_identity m z, hsew₀ m z hz])
  intro ν lam hlam; obtain ⟨hSP, hSM, hGeq⟩ := hSall ν lam hlam
  obtain ⟨hDP, hDM⟩ := hDeq ν lam hlam
  obtain ⟨hTP, hTM⟩ := eq_of_inv_unitUpper_mul_unitLower_eq (hord ν)
    (hT_tri₁ ν lam hlam).1 (hT_tri₂ ν lam hlam).1
    (hT_tri₁ ν lam hlam).2 (hT_tri₂ ν lam hlam).2
    (by rw [← gauss_D_mul_sew_mul_D_inv GF₁, ← gauss_D_mul_sew_mul_D_inv GF₂,
      hDP, hDM, hsew₀ ν lam hlam])
  exact ⟨hSP, hSM, hDP, hDM, hTP, hTM, hGeq,
    by simp [GaussFactorData.scatteringMatrix_def, hTM, hDP, hSP]⟩

/-- **Theorem 1, Part A from `𝒯₂` (`\label{thm:1}`):** dual recovery of
`T_ν^±, D_ν^±, S_ν^±, G_ν, T_ν` on all rays `l_ν` from `𝒯₂` on `l_0, l_1`, analytic diagonal
factors (`\label{eq:dpm}`), and `S_ν^±`-unitriangularity. -/
theorem theorem1_partA_from_T₂
    (isDelta0 isDelta1 : Fin (r + 1) → Bool) (T₂ : MinimalScatteringDataT₂ r)
    {GF₁ GF₂ : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hh : 0 < h) (ord : ℕ → Fin N → ℕ) (hord : ∀ ν, Function.Injective (ord ν))
    (hzh₁ : GF₁.HasZhSymmetry Cg) (hzh₂ : GF₂.HasZhSymmetry Cg)
    (h1_T0M : ∀ lam ∈ spectralHalfRay h 0, GF₁.TMinus 0 lam = recoverT₀Minus G isDelta0 T₂ lam)
    (h1_T0P : ∀ lam ∈ spectralHalfRay h 0, GF₁.TPlus 0 lam = recoverT₀Plus G isDelta0 T₂ lam)
    (h1_T1M : ∀ lam ∈ spectralHalfRay h 1, GF₁.TMinus 1 lam = recoverT₁Minus G isDelta1 T₂ lam)
    (h1_T1P : ∀ lam ∈ spectralHalfRay h 1, GF₁.TPlus 1 lam = recoverT₁Plus G isDelta1 T₂ lam)
    (h2_T0M : ∀ lam ∈ spectralHalfRay h 0, GF₂.TMinus 0 lam = recoverT₀Minus G isDelta0 T₂ lam)
    (h2_T0P : ∀ lam ∈ spectralHalfRay h 0, GF₂.TPlus 0 lam = recoverT₀Plus G isDelta0 T₂ lam)
    (h2_T1M : ∀ lam ∈ spectralHalfRay h 1, GF₂.TMinus 1 lam = recoverT₁Minus G isDelta1 T₂ lam)
    (h2_T1P : ∀ lam ∈ spectralHalfRay h 1, GF₂.TPlus 1 lam = recoverT₁Plus G isDelta1 T₂ lam)
    {Δ₁ Δ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hΔ₁ : HasAnalyticDiagonalFactor GF₁ Δ₁) (hΔ₂ : HasAnalyticDiagonalFactor GF₂ Δ₂)
    (hS_tri₁ : ∀ ν, ∀ lam ∈ spectralHalfRay h ν,
      IsUnitUpperTriangularRel (ord ν) (GF₁.SPlus ν lam) ∧
        IsUnitLowerTriangularRel (ord ν) (GF₁.SMinus ν lam))
    (hS_tri₂ : ∀ ν, ∀ lam ∈ spectralHalfRay h ν,
      IsUnitUpperTriangularRel (ord ν) (GF₂.SPlus ν lam) ∧
        IsUnitLowerTriangularRel (ord ν) (GF₂.SMinus ν lam))
    (Jtilde Itilde : Matrix (Fin N) (Fin N) ℂ) (x t : ℝ) :
    ∀ ν : ℕ, ∀ lam ∈ spectralHalfRay h ν,
      GF₁.TPlus ν lam = GF₂.TPlus ν lam ∧ GF₁.TMinus ν lam = GF₂.TMinus ν lam ∧
        GF₁.DPlus ν lam = GF₂.DPlus ν lam ∧ GF₁.DMinus ν lam = GF₂.DMinus ν lam ∧
        GF₁.SPlus ν lam = GF₂.SPlus ν lam ∧ GF₁.SMinus ν lam = GF₂.SMinus ν lam ∧
        GF₁.sewingMatrix Jtilde Itilde x t ν lam = GF₂.sewingMatrix Jtilde Itilde x t ν lam ∧
        GF₁.scatteringMatrix ν lam = GF₂.scatteringMatrix ν lam := by
  have hTPall := zh_eq_of_ray01 hh (GF₁.zh_propagate_TPlus_even hzh₁)
    (GF₂.zh_propagate_TPlus_even hzh₂) (GF₁.zh_propagate_TPlus_odd hzh₁)
    (GF₂.zh_propagate_TPlus_odd hzh₂) (fun z hz ↦ (h1_T0P z hz).trans (h2_T0P z hz).symm)
    (fun z hz ↦ (h1_T1P z hz).trans (h2_T1P z hz).symm)
  have hTMall := zh_eq_of_ray01 hh (GF₁.zh_propagate_TMinus_even hzh₁)
    (GF₂.zh_propagate_TMinus_even hzh₂) (GF₁.zh_propagate_TMinus_odd hzh₁)
    (GF₂.zh_propagate_TMinus_odd hzh₂) (fun z hz ↦ (h1_T0M z hz).trans (h2_T0M z hz).symm)
    (fun z hz ↦ (h1_T1M z hz).trans (h2_T1M z hz).symm)
  have hDeq := eq_D_of_diag_jump_eq hh hzh₁ hzh₂ hΔ₁ hΔ₂ fun m z hz ↦
    diag_inv_mul_eq_of_mul_inv_eq (GF₁.isDiag_DMinus m z) (GF₁.isDiag_DPlus m z)
      (GF₂.isDiag_DMinus m z) (GF₂.isDiag_DPlus m z)
      (GF₁.isUnit_DMinus m z) (GF₁.isUnit_DPlus m z)
      (GF₂.isUnit_DMinus m z) (GF₂.isUnit_DPlus m z)
      (diag_mul_eq_of_diag_unitLower_mul_unitUpper_eq (hord m)
        (GF₁.isDiag_DMinus m z) (isDiag_inv (GF₁.isDiag_DPlus m z))
        (GF₂.isDiag_DMinus m z) (isDiag_inv (GF₂.isDiag_DPlus m z))
        (GF₁.isUnit_DMinus m z) (isUnit_matrix_inv (GF₁.isUnit_DPlus m z))
        (isUnitLowerTriangularRel_inv (hord m) (hS_tri₁ m z hz).2)
        (isUnitLowerTriangularRel_inv (hord m) (hS_tri₂ m z hz).2)
        (hS_tri₁ m z hz).1 (hS_tri₂ m z hz).1
        (by rw [Matrix.mul_assoc (GF₁.DMinus m z), ← GF₁.sewingMatrix₀_def,
          gauss_D_mul_sew_mul_D_inv, Matrix.mul_assoc (GF₂.DMinus m z), ← GF₂.sewingMatrix₀_def,
          gauss_D_mul_sew_mul_D_inv, hTPall m z hz, hTMall m z hz]))
  intro ν lam hlam; obtain ⟨hDP, hDM⟩ := hDeq ν lam hlam
  obtain ⟨hSM, hSP⟩ := eq_of_inv_unitLower_mul_unitUpper_eq (hord ν)
    (hS_tri₁ ν lam hlam).2 (hS_tri₂ ν lam hlam).2
    (hS_tri₁ ν lam hlam).1 (hS_tri₂ ν lam hlam).1
    (by rw [← GF₁.sewingMatrix₀_def, ← GF₂.sewingMatrix₀_def, GF₁.gauss_sewing_identity ν lam,
      GF₂.gauss_sewing_identity ν lam, hTPall ν lam hlam, hTMall ν lam hlam, hDP, hDM])
  exact ⟨hTPall ν lam hlam, hTMall ν lam hlam, hDP, hDM, hSP, hSM,
    by simp [GaussFactorData.sewingMatrix_def, GaussFactorData.sewingMatrix₀_def, hSP, hSM],
    by simp [GaussFactorData.scatteringMatrix_def, hTMall ν lam hlam, hDP, hSP]⟩

end Theorem1PartA

/-! ### Weight-Pairing Formulas (`\label{eq:dpm}`) -/

private lemma diag_left_right_mul_apply {N : ℕ} {D_L M D_R : Matrix (Fin N) (Fin N) ℂ}
    (hDL : D_L.IsDiag) (hDR : D_R.IsDiag) (i : Fin N) :
    (D_L * M * D_R) i i = D_L i i * M i i * D_R i i := by
  have hR : ((D_L * M) * D_R) i i = (D_L * M) i i * D_R i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hDR hki]) (by simp)]
  have hL : (D_L * M) i i = D_L i i * M i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hDL hki.symm]) (by simp)]
  rw [hR, hL]

/-- **Highest-weight diagonal pairing (`\label{eq:dpm}`):** for `D_L * L * U * D_R` with `L` lower
and `U` upper unitriangular in `ord`, the `(i₀, i₀)` entry at the `ord`-minimal index `i₀` equals
`D_L i₀ i₀ * D_R i₀ i₀`. -/
theorem weight_pairing_highest {N : ℕ} {ord : Fin N → ℕ}
    {D_L L U D_R : Matrix (Fin N) (Fin N) ℂ} (hDL : D_L.IsDiag) (hDR : D_R.IsDiag)
    (hL : IsUnitLowerTriangularRel ord L) (hU : IsUnitUpperTriangularRel ord U)
    {i₀ : Fin N} (hi₀ : ∀ j : Fin N, i₀ ≠ j → ord i₀ < ord j) :
    (D_L * L * U * D_R) i₀ i₀ = D_L i₀ i₀ * D_R i₀ i₀ := by
  rw [isUnitLowerTriangularRel_iff] at hL; rw [isUnitUpperTriangularRel_iff] at hU
  rw [Matrix.mul_assoc D_L L U, diag_left_right_mul_apply hDL hDR]
  have hLU : (L * U) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀
      (fun k _ hki ↦ by simp [hL.2 i₀ k (hi₀ k hki.symm)]) (by simp), hL.1 i₀, hU.1 i₀, mul_one]
  rw [hLU, mul_one]

private lemma diag_unitUpper_unitLower_diag_max {N : ℕ} {ord : Fin N → ℕ}
    {D_L U L D_R : Matrix (Fin N) (Fin N) ℂ} (hDL : D_L.IsDiag) (hDR : D_R.IsDiag)
    (hU : IsUnitUpperTriangularRel ord U) (hL : IsUnitLowerTriangularRel ord L)
    {i₁ : Fin N} (hi₁ : ∀ j : Fin N, i₁ ≠ j → ord j < ord i₁) :
    (D_L * U * L * D_R) i₁ i₁ = D_L i₁ i₁ * D_R i₁ i₁ := by
  rw [isUnitUpperTriangularRel_iff] at hU; rw [isUnitLowerTriangularRel_iff] at hL
  rw [Matrix.mul_assoc D_L U L, diag_left_right_mul_apply hDL hDR]
  have hUL : (U * L) i₁ i₁ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁
      (fun k _ hki ↦ by simp [hU.2 i₁ k (hi₁ k hki.symm)]) (by simp), hU.1 i₁, hL.1 i₁, mul_one]
  rw [hUL, mul_one]

/-- **Lowest-weight diagonal pairing (`\label{eq:dpm}`):** at the `ord`-maximal index `i₁`,
the `(i₁, i₁)` matrix element of `(S_ν^-)⁻¹ S_ν^+` extracts `(D_ν^-)⁻¹_{i₁,i₁} (D_ν^+)_{i₁,i₁}`
via `gauss_sewing_identity`. -/
theorem weight_pairing_lowest {N h : ℕ} (GF : GaussFactorData N h)
    {ord : Fin N → ℕ} (hord : Function.Injective ord) {ν : ℕ} {lam : ℂ}
    (hTP : IsUnitUpperTriangularRel ord (GF.TPlus ν lam))
    (hTM : IsUnitLowerTriangularRel ord (GF.TMinus ν lam))
    {i₁ : Fin N} (hi₁ : ∀ j : Fin N, i₁ ≠ j → ord j < ord i₁) :
    ((GF.SMinus ν lam)⁻¹ * GF.SPlus ν lam) i₁ i₁ =
      (GF.DMinus ν lam)⁻¹ i₁ i₁ * GF.DPlus ν lam i₁ i₁ := by
  rw [← GF.sewingMatrix₀_def ν lam, GF.gauss_sewing_identity ν lam]
  exact diag_unitUpper_unitLower_diag_max (isDiag_inv (GF.isDiag_DMinus ν lam))
    (GF.isDiag_DPlus ν lam) (isUnitUpperTriangularRel_inv hord hTP) hTM hi₁

/-! ### Non-Trivial `A₁⁽¹⁾` (`sl₂(ℂ)`, `h = 2`) Theorem 1 Witness -/

private noncomputable def sl2GEntry (ν : ℕ) (lam : ℂ) : ℂ :=
  if ν % 4 = 1 then 2 / (lam ^ 2 - 1) else if ν % 4 = 3 then -2 / (lam ^ 2 - 1) else 0

/-- Explicit non-constant `A₁⁽¹⁾` (`h = 2`) sewing matrix `G_ν(λ)` with non-zero jump
`2 / (λ² - 1)` on `l₁` and `-2 / (λ² - 1)` on `l₃`. -/
noncomputable def sl2NontrivialG (ν : ℕ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, sl2GEntry ν lam; 0, 1]
theorem sl2NontrivialG_def (ν : ℕ) (lam : ℂ) : sl2NontrivialG ν lam =
    !![1, if ν % 4 = 1 then 2 / (lam ^ 2 - 1) else if ν % 4 = 3 then -2 / (lam ^ 2 - 1) else 0;
      0, 1] := by rfl

/-- Explicit non-constant regular RHP solution `ξ^ν(λ)` for `sl2NontrivialG`. -/
noncomputable def sl2NontrivialXi (ν : ℕ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ν % 4 = 0 ∨ ν % 4 = 3 then !![1, (lam + 1)⁻¹; 0, 1] else !![1, (lam - 1)⁻¹; 0, 1]
theorem sl2NontrivialXi_def (ν : ℕ) (lam : ℂ) : sl2NontrivialXi ν lam =
    if ν % 4 = 0 ∨ ν % 4 = 3 then !![1, (lam + 1)⁻¹; 0, 1] else !![1, (lam - 1)⁻¹; 0, 1] := by rfl

private lemma isUnit_upperShear (c : ℂ) : IsUnit (!![(1 : ℂ), c; 0, 1]) :=
  ⟨⟨!![1, c; 0, 1], !![1, -c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, rfl⟩

/-- Non-trivial `GaussFactorData 2 2` for `A₁⁽¹⁾` with `S_ν^+ = G_ν`, `T_ν^+ = G_ν⁻¹`,
`S_ν^- = T_ν^- = D_ν^± = 1`. -/
noncomputable def sl2NontrivialGaussFactorData : GaussFactorData 2 2 where
  SPlus := sl2NontrivialG
  SMinus _ _ := 1
  TPlus ν lam := (sl2NontrivialG ν lam)⁻¹
  TMinus _ _ := 1
  DPlus _ _ := 1
  DMinus _ _ := 1
  isUnit_SPlus ν lam := by rw [sl2NontrivialG_def]; exact isUnit_upperShear _
  isUnit_SMinus _ _ := isUnit_one
  isUnit_TPlus ν lam := isUnit_matrix_inv (by rw [sl2NontrivialG_def]; exact isUnit_upperShear _)
  isUnit_TMinus _ _ := isUnit_one
  isUnit_DPlus _ _ := isUnit_one
  isUnit_DMinus _ _ := isUnit_one
  isDiag_DPlus _ _ := Matrix.isDiag_one
  isDiag_DMinus _ _ := Matrix.isDiag_one
  gauss_factor_eq _ _ := by simp

/-- Minimal scattering data `𝒯₁` generating `sl2NontrivialGaussFactorData` on `l_0, l_1`. -/
noncomputable def sl2NontrivialT₁ : MinimalScatteringDataT₁ 1 where
  tau0Plus _ _ := 0
  tau0Minus _ _ := 0
  tau1Plus j lam := if j = 1 then 2 / (lam ^ 2 - 1) else 0
  tau1Minus _ _ := 0

private lemma exp_upperShear (c : ℂ) :
    NormedSpace.exp (c • !![(0 : ℂ), 1; 0, 0]) = !![(1 : ℂ), c; 0, 1] := by
  have hE2 : !![(0 : ℂ), 1; 0, 0] * !![(0 : ℂ), 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpow : ∀ n : ℕ, 2 ≤ n → (c • !![(0 : ℂ), 1; 0, 0]) ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, smul_mul_smul_comm, hE2, smul_zero, mul_zero]
  rw [NormedSpace.exp_eq_tsum_rat]; dsimp only
  rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hpow n (by omega), smul_zero]]
  rw [Finset.sum_pair zero_ne_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma tendsto_inv_add_const_cocompact (c : ℂ) :
    Tendsto (fun z : ℂ ↦ (z + c)⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z + c‖) (cocompact ℂ) atTop := tendsto_atTop_mono
    (fun z ↦ sub_le_iff_le_add.mpr (by simpa using norm_add_le (z + c) (-c)))
    (tendsto_norm_cocompact_atTop.atTop_add (tendsto_const_nhds (x := -‖c‖)))
  simp only [norm_inv]; exact tendsto_inv_atTop_zero.comp hnorm

private lemma sl2_sector_re {ν : ℕ} {z : ℂ} (hz : z ∈ spectralSector 2 ν) :
    (ν = 0 ∨ ν = 3 → 0 ≤ z.re) ∧ (ν = 1 ∨ ν = 2 → z.re ≤ 0) := by
  rw [spectralSector_def] at hz; rcases hz with ⟨r, θ, hr, hlo, hhi, rfl⟩
  rw [spectralRayAngle_def] at hlo hhi
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  refine ⟨fun h03 ↦ mul_nonneg hr ?_, fun h12 ↦ mul_nonpos_of_nonneg_of_nonpos hr ?_⟩
  · rcases h03 with rfl | rfl
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    · rw [← Real.cos_sub_two_pi]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  · rw [← neg_nonneg, ← Real.cos_sub_pi]
    rcases h12 with rfl | rfl <;> exact Real.cos_nonneg_of_mem_Icc
      ⟨by norm_num at hlo; linarith, by norm_num at hhi; linarith⟩

/-- **Non-trivial `A₁⁽¹⁾` (`sl₂(ℂ)`, `h = 2`) Theorem 1 witness:** `sl2NontrivialG`,
`sl2NontrivialXi`, `sl2NontrivialGaussFactorData`, and `sl2NontrivialT₁` jointly satisfy
`IsRegularRHPSolution`, `HasZhSymmetry sl2CoxeterElement`, `𝒯₁` recovery on `l_0, l_1`,
`HasAnalyticDiagonalFactor` for `Δ ≡ 1`, `Fin.val`-unitriangularity, potential reconstruction
`Q_x^{(λ)} → !![0, 2; 0, 0]`, and non-triviality (`!![0, 2; 0, 0] ≠ 0`, `G₁(i) ≠ 1`, `ξ⁰(0) ≠ 1`).
-/
theorem sl2_theorem1_nontrivial_witness :
    let Jtilde : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]
    let isDelta0 : Fin 2 → Bool := ![true, false]
    let isDelta1 : Fin 2 → Bool := ![false, true]
    IsRegularRHPSolution 2 2 sl2NontrivialG sl2NontrivialXi ∧
      sl2NontrivialGaussFactorData.HasZhSymmetry sl2CoxeterElement ∧
      (∀ lam ∈ spectralHalfRay 2 0, sl2NontrivialGaussFactorData.SPlus 0 lam =
        recoverS₀Plus sl2ChevalleyGenerators isDelta0 sl2NontrivialT₁ lam) ∧
      (∀ lam ∈ spectralHalfRay 2 0, sl2NontrivialGaussFactorData.SMinus 0 lam =
        recoverS₀Minus sl2ChevalleyGenerators isDelta0 sl2NontrivialT₁ lam) ∧
      (∀ lam ∈ spectralHalfRay 2 1, sl2NontrivialGaussFactorData.SPlus 1 lam =
        recoverS₁Plus sl2ChevalleyGenerators isDelta1 sl2NontrivialT₁ lam) ∧
      (∀ lam ∈ spectralHalfRay 2 1, sl2NontrivialGaussFactorData.SMinus 1 lam =
        recoverS₁Minus sl2ChevalleyGenerators isDelta1 sl2NontrivialT₁ lam) ∧
      HasAnalyticDiagonalFactor sl2NontrivialGaussFactorData (fun _ _ ↦ 1) ∧
      (∀ ν lam,
        IsUnitUpperTriangularRel Fin.val (sl2NontrivialGaussFactorData.TPlus ν lam) ∧
        IsUnitLowerTriangularRel Fin.val (sl2NontrivialGaussFactorData.TMinus ν lam)) ∧
      Tendsto (reconstructedPotential Jtilde (sl2NontrivialXi 0))
        (cocompact ℂ ⊓ Filter.principal (spectralSector 2 0)) (𝓝 Q₀) ∧
      Q₀ ≠ 0 ∧ sl2NontrivialG 1 Complex.I ≠ 1 ∧ sl2NontrivialXi 0 0 ≠ 1 := by
  intro Jtilde Q₀ isDelta0 isDelta1
  have hinv_inv : ∀ c : ℂ, (!![(1 : ℂ), c; 0, 1])⁻¹ = !![1, -c; 0, 1] := fun c ↦
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have htend_add : ∀ c : ℂ, Tendsto (fun z : ℂ ↦ !![(1 : ℂ), (z + c)⁻¹; 0, 1])
      (cocompact ℂ) (𝓝 1) := fun c ↦ by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [tendsto_inv_add_const_cocompact]
  have hshear_cd : ∀ {c : ℂ} {s : Set ℂ}, (∀ z ∈ s, z + c ≠ 0) →
      ContinuousOn (fun z : ℂ ↦ !![(1 : ℂ), (z + c)⁻¹; 0, 1]) s ∧
        DifferentiableOn ℂ (fun z : ℂ ↦ !![(1 : ℂ), (z + c)⁻¹; 0, 1]) s := fun {c s} hne ↦ by
    refine ⟨continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_,
      fun z hz ↦ differentiableWithinAt_pi.mpr fun i ↦ differentiableWithinAt_pi.mpr fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuousOn_const | exact (continuousOn_id.add continuousOn_const).inv₀ hne
    · fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact differentiableWithinAt_const _ |
          exact (differentiableWithinAt_id.add_const c).inv (hne z hz)
  have hxi_eq : ∀ ν : ℕ, sl2NontrivialXi ν =
      fun z ↦ !![1, (z + if ν % 4 = 0 ∨ ν % 4 = 3 then (1 : ℂ) else -1)⁻¹; 0, 1] := fun ν ↦ by
    ext z i j; rw [sl2NontrivialXi_def]; split_ifs <;> simp [sub_eq_add_neg]
  have hxi_cd : ∀ ν < 4, ContinuousOn (sl2NontrivialXi ν) (spectralSector 2 ν) ∧
      DifferentiableOn ℂ (sl2NontrivialXi ν) (interior (spectralSector 2 ν)) := fun ν hν ↦ by
    rw [hxi_eq]
    have h := hshear_cd (c := if ν % 4 = 0 ∨ ν % 4 = 3 then 1 else -1)
      (s := spectralSector 2 ν) fun z hz h0 ↦ by
        have hre := congrArg Complex.re h0; split_ifs at hre <;> simp at hre
        · linarith [(sl2_sector_re hz).1 (by omega)]
        · linarith [(sl2_sector_re hz).2 (by omega)]
    exact ⟨h.1, h.2.mono interior_subset⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { continuousOn_sector := fun ν hν ↦ (hxi_cd ν hν).1
        differentiableOn_interior := fun ν hν ↦ (hxi_cd ν hν).2
        jump := fun ν hν lam hlam ↦ ?_, tendsto_one := fun ν _ ↦ ?_
        isUnit := fun ν _ lam _ ↦ by
          rw [sl2NontrivialXi_def]; split_ifs <;> exact isUnit_upperShear _ }
    · have hjump_odd : ∀ (z : ℂ), 0 ≤ z.re → z.re ≤ 0 →
          (z - 1)⁻¹ = (z + 1)⁻¹ + 2 / (z ^ 2 - 1) ∧
            (z + 1)⁻¹ = (z - 1)⁻¹ + -2 / (z ^ 2 - 1) := fun z h0 h1 ↦ by
        have hp : z + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
        have hm : z - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
        have hsq : z ^ 2 - 1 ≠ 0 := by
          rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]; exact mul_ne_zero hm hp
        constructor <;> · field_simp [hm, hp, hsq]; ring
      rcases show ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 by omega with rfl | rfl | rfl | rfl
      · ext i j; fin_cases i <;> fin_cases j <;> simp [sl2NontrivialXi_def, sl2NontrivialG_def]
      · have he := (hjump_odd lam
          ((sl2_sector_re
            (spectralHalfRay_subset_spectralSector_left (by omega) 1 (by omega) hlam)).1
            (Or.inl rfl))
          ((sl2_sector_re (spectralHalfRay_subset_spectralSector_right 2 1 hlam)).2
            (Or.inl rfl))).1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2NontrivialXi_def, sl2NontrivialG_def, he]; ring
      · ext i j; fin_cases i <;> fin_cases j <;> simp [sl2NontrivialXi_def, sl2NontrivialG_def]
      · have he := (hjump_odd lam
          ((sl2_sector_re (spectralHalfRay_subset_spectralSector_right 2 3 hlam)).1 (Or.inr rfl))
          ((sl2_sector_re
            (spectralHalfRay_subset_spectralSector_left (by omega) 3 (by omega) hlam)).2
            (Or.inr rfl))).2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2NontrivialXi_def, sl2NontrivialG_def, he]; ring
    · rw [hxi_eq]; exact (htend_add _).mono_left inf_le_left
  · rw [GaussFactorData.hasZhSymmetry_iff]
    have hCsq : sl2CoxeterElement * sl2CoxeterElement = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2CoxeterElement_def]
    have hω2 : coxeterPrimitiveRoot 2 = -1 := by
      rw [coxeterPrimitiveRoot_def]; convert Complex.exp_pi_mul_I using 2; push_cast; ring
    have hconj : ∀ c : ℂ, sl2CoxeterElement * !![1, c; 0, 1] * sl2CoxeterElement⁻¹ =
        !![1, -c; 0, 1] := fun c ↦ by
      rw [Matrix.inv_eq_right_inv hCsq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2CoxeterElement_def]
    have hg : ∀ ν lam, sl2GEntry (ν + 2) (lam * coxeterPrimitiveRoot 2) = -sl2GEntry ν lam := by
      intro ν lam; rw [hω2]; simp only [sl2GEntry]
      rcases show ν % 4 = 0 ∨ ν % 4 = 1 ∨ ν % 4 = 2 ∨ ν % 4 = 3 by omega with
        h0 | h1 | h2 | h3 <;>
        [simp [h0, show (ν + 2) % 4 = 2 by omega]; (simp [h1, show (ν + 2) % 4 = 3 by omega]; ring);
         simp [h2, show (ν + 2) % 4 = 0 by omega]; (simp [h3, show (ν + 2) % 4 = 1 by omega]; ring)]
    refine ⟨sl2_isCoxeterAdjointElement.isUnit,
      fun ν lam ↦ by simp only [sl2NontrivialGaussFactorData, sl2NontrivialG, hconj, hg],
      fun _ _ ↦ by simp [sl2NontrivialGaussFactorData, Matrix.inv_eq_right_inv hCsq, hCsq],
      fun ν lam ↦ by simp only [sl2NontrivialGaussFactorData, sl2NontrivialG, hinv_inv, hconj, hg],
      fun _ _ ↦ by simp [sl2NontrivialGaussFactorData, Matrix.inv_eq_right_inv hCsq, hCsq],
      fun _ _ ↦ by simp [sl2NontrivialGaussFactorData, Matrix.inv_eq_right_inv hCsq, hCsq],
      fun _ _ ↦ by simp [sl2NontrivialGaussFactorData, Matrix.inv_eq_right_inv hCsq, hCsq]⟩
  · intro lam _; rw [recoverS₀Plus_def]
    simp only [sl2NontrivialT₁, zero_smul, Finset.sum_const_zero, NormedSpace.exp_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2NontrivialGaussFactorData, sl2NontrivialG_def]
  · intro lam _; rw [recoverS₀Minus_def]; simp [sl2NontrivialGaussFactorData, sl2NontrivialT₁]
  · intro lam _; rw [recoverS₁Plus_def]
    have hf : Finset.univ.filter (fun j : Fin 2 ↦ isDelta1 j = true) = {1} := by decide
    have hE1 : sl2ChevalleyGenerators.E 1 = !![(0 : ℂ), 1; 0, 0] := by
      simp [sl2ChevalleyGenerators_E]
    rw [hf, Finset.sum_singleton, show sl2NontrivialT₁.tau1Plus 1 lam = 2 / (lam ^ 2 - 1) from rfl,
      hE1, exp_upperShear]; rfl
  · intro lam _; rw [recoverS₁Minus_def]; simp [sl2NontrivialGaussFactorData, sl2NontrivialT₁]
  · exact
      { continuousOn_sector := fun _ _ ↦ continuousOn_const
        differentiableOn_interior := fun _ _ ↦ differentiableOn_const 1
        isUnit := fun _ _ _ _ ↦ isUnit_one, isDiag := fun _ _ _ _ ↦ Matrix.isDiag_one
        tendsto_one := fun _ _ ↦ tendsto_const_nhds
        boundary_plus := fun _ _ _ _ ↦ rfl, boundary_minus := fun _ _ _ _ ↦ rfl }
  · intro ν lam; refine ⟨?_, ?_⟩
    · rw [isUnitUpperTriangularRel_iff]
      simp only [sl2NontrivialGaussFactorData, sl2NontrivialG_def, hinv_inv]
      exact ⟨fun i ↦ by fin_cases i <;> simp,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    · rw [isUnitLowerTriangularRel_iff]
      exact ⟨fun i ↦ by simp [sl2NontrivialGaussFactorData],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sl2NontrivialGaussFactorData]⟩
  · let ξ₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    have hQ₀ : adCommutator Jtilde ξ₁ = Q₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [adCommutator_apply, Jtilde, ξ₁, Q₀]
    have hsub : Tendsto (fun lam : ℂ ↦ (1 : ℂ) - (lam + 1)⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_inv_add_const_cocompact 1)
    have hfrac : Tendsto (fun lam : ℂ ↦ lam * (lam + 1)⁻¹) (cocompact ℂ) (𝓝 1) :=
      hsub.congr' (by
        filter_upwards [(Filter.mem_cocompact.mpr ⟨{-1}, isCompact_singleton, fun z hz h0 ↦
          hz (eq_neg_of_add_eq_zero_left h0)⟩ : ∀ᶠ lam : ℂ in cocompact ℂ, lam + 1 ≠ 0)] with
          lam hlam
        field_simp [hlam]; ring)
    have hlim : Tendsto (sl2NontrivialXi 0) (cocompact ℂ) (𝓝 1) := by rw [hxi_eq]; simp [htend_add]
    have hasymp : Tendsto (fun lam : ℂ ↦ lam • (sl2NontrivialXi 0 lam - 1))
        (cocompact ℂ) (𝓝 ξ₁) := by
      rw [show (fun lam : ℂ ↦ lam • (sl2NontrivialXi 0 lam - 1)) =
          fun lam ↦ !![0, lam * (lam + 1)⁻¹; 0, 0] by
        ext lam i j; fin_cases i <;> fin_cases j <;> simp [sl2NontrivialXi_def]]
      apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
      fin_cases i <;> fin_cases j <;> simp [ξ₁, hfrac]
    rw [← hQ₀]
    exact (reconstructedPotential_tendsto_adCommutator Jtilde ξ₁ (sl2NontrivialXi 0)
      hlim hasymp).mono_left inf_le_left
  · intro h0; have := congrFun (congrFun h0 0) 1; norm_num [Q₀] at this
  · intro h1; have h01 := congrFun (congrFun h1 0) 1
    simp [sl2NontrivialG_def, Complex.I_sq] at h01; norm_num at h01
  · intro h1; have h01 := congrFun (congrFun h1 0) 1; simp [sl2NontrivialXi_def] at h01

end Papers.arxiv_2205_03844
