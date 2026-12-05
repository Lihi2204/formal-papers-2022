module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Rebenko, "Virial Expansions for
   Correlation Functions in Canonical Ensemble", arXiv:2205.07095 (v1),
   https://arxiv.org/abs/2205.07095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07095.LebesguePoisson
public import Papers.arxiv_2205_07095.CanonicalEnsemble

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Generating-Functional Solution and Nonlinear Virial Recurrence

Formalizes Section 4.1 and the recurrence, one-point density, and integrated-kernel theory of
Section 4.2 of A. L. Rebenko, *Virial Expansions for Correlation Functions in Canonical Ensemble*
(`arXiv:2205.07095v1`), under standard Lean axioms:
- **Generating-functional ansatz**: `virialAnsatz`, `virialNormPsi1`, `canonicalNormQ_virialAnsatz`,
  `virialLHS_eq_generatingFunctional`, `virialRHS_eq_generatingFunctional`,
  `virialAnsatz_satisfies_limeq1`, and `virialAnsatz_one_satisfies_canonicalKS`.
- **Nonlinear recurrence & canonical kernel**: `SatisfiesVirialRecurrence`,
  `virialConvolution_iff_recurrence`, `eq_of_satisfiesVirialRecurrence`, `virialKernel`, and
  `satisfiesVirialRecurrence_zero_potential`.
- **Forest counts & density**: `virialForestCount`, `linearForestCount`, `linearForestCount_eq_pow`,
  `virial_singleton_singleton_eq_zero`, `T_singleton_empty`, `T_singleton_of_nonempty`,
  `virialAnsatz_one_singleton`, and `T_empty_right`.
- **Integrated kernel**: `integratedVirialKernel`,
  `virialAnsatz_one_eq_tsum_integratedVirialKernel`, and `integratedVirialKernel_recurrence`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_07095

open Filter Finset Function MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Test-function canonical Kirkwood–Salsburg equation and generating-functional ansatz -/

section GeneratingFunctionalAnsatz
variable {S : Type*}

/-- Test-function virial ansatz `ρ_j(η) = e(j; η) ∫_{Γ₀} e(j; γ) T(η | γ) dλ_σ(γ)`. -/
def virialAnsatz [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (j : S → ℝ) (η : Finset S) : ℝ :=
  expProduct j η * generatingFunctional σ (T η) j
theorem virialAnsatz_def [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (j : S → ℝ) (η : Finset S) :
    virialAnsatz σ T j η = expProduct j η * generatingFunctional σ (T η) j := by rfl
@[simp, grind =] theorem virialAnsatz_one [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (η : Finset S) :
    virialAnsatz σ T (fun _ ↦ 1) η = lebesguePoissonIntegral σ 1 (T η) := by simp [virialAnsatz_def]
@[simp, grind =] theorem virialAnsatz_empty [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (j : S → ℝ) :
    virialAnsatz σ T j ∅ = generatingFunctional σ (T ∅) j := by simp [virialAnsatz_def]

/-- Normalization observable `ψ₁(γ) = ∑_{ξ ⊆ γ} K(x₁; ξ) T(ξ | γ \ ξ)` associated with `Q̃(ρ_j)`. -/
def virialNormPsi1 [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) (x₁ : S)
    (T : Finset S → Finset S → ℝ) (γ : Finset S) : ℝ :=
  ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T ξ (γ \ ξ)
theorem virialNormPsi1_def [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) (x₁ : S)
    (T : Finset S → Finset S → ℝ) (γ : Finset S) :
    virialNormPsi1 Φ β x₁ T γ = ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T ξ (γ \ ξ) := by rfl
@[simp, grind =] theorem virialNormPsi1_empty [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ)
    (x₁ : S) (T : Finset S → Finset S → ℝ) :
    virialNormPsi1 Φ β x₁ T ∅ = T ∅ ∅ := by simp [virialNormPsi1_def]

/-- `canonicalNormQ` equals the unit-activity Lebesgue–Poisson integral of `ξ ↦ K(x; ξ) ρ(ξ)`. -/
theorem canonicalNormQ_eq_lebesguePoissonIntegral [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) (ρ : Finset S → ℝ) :
    canonicalNormQ σ Φ β x ρ = lebesguePoissonIntegral σ 1 (fun ξ ↦ mayerK Φ β x ξ * ρ ξ) := by
  simp [canonicalNormQ_def, lebesguePoissonIntegral_def]

/-- **Generating-functional representation of `Q̃(ρ_j)`** via the Minlos identity. -/
theorem canonicalNormQ_virialAnsatz [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β : ℝ)
    (x₁ : S) (T : Finset S → Finset S → ℝ) (j : S → ℝ)
    (hint : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) * (mayerK Φ β x₁ (univ.image z.1) *
        T (univ.image z.1) (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsum : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (univ.image z.1) (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    canonicalNormQ σ Φ β x₁ (virialAnsatz σ T j) =
      generatingFunctional σ (virialNormPsi1 Φ β x₁ T) j := by
  rw [generatingFunctional_def]; simp_rw [virialNormPsi1_def]
  rw [lebesguePoissonIntegral_minlos σ (expProduct j) (fun ξ γ ↦ mayerK Φ β x₁ ξ * T ξ γ) hint hsum,
    canonicalNormQ_eq_lebesguePoissonIntegral]
  refine lebesguePoissonIntegral_congr fun ξ ↦ ?_
  rw [virialAnsatz_def, generatingFunctional_def, ← mul_assoc, ← lebesguePoissonIntegral_const_mul]
  exact lebesguePoissonIntegral_congr_disjoint σ 1 ξ fun γ hd ↦ by
    rw [expProduct_union_of_disjoint j hd]; ring

/-- Explicit subset expansion of the Ruelle convolution `(ψ₁ * T(η | ·))(γ)`. -/
theorem ruelleMul_virialNormPsi1_apply [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) (x₁ : S)
    (T : Finset S → Finset S → ℝ) (η γ : Finset S) :
    ruelleMul (virialNormPsi1 Φ β x₁ T) (T η) γ =
      ∑ ξ ∈ γ.powerset, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ) := by
  rw [ruelleMul_apply]; exact sum_congr rfl fun ξ _ ↦ by rw [virialNormPsi1_def, mul_comm]

/-- **Generating-functional representation of `Q̃(ρ_j) ρ_j(η)`** on the left-hand side. -/
theorem virialLHS_eq_generatingFunctional [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β : ℝ)
    (x₁ : S) (T : Finset S → Finset S → ℝ) (j : S → ℝ) (η : Finset S)
    (hintQ : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) * (mayerK Φ β x₁ (univ.image z.1) *
        T (univ.image z.1) (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumQ : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (univ.image z.1) (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintMul : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) * (virialNormPsi1 Φ β x₁ T (univ.image z.1) *
        T η (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumMul : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (virialNormPsi1 Φ β x₁ T (univ.image z.1) * T η (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    canonicalNormQ σ Φ β x₁ (virialAnsatz σ T j) * virialAnsatz σ T j η =
      expProduct j η * generatingFunctional σ (ruelleMul (virialNormPsi1 Φ β x₁ T) (T η)) j := by
  rw [canonicalNormQ_virialAnsatz σ Φ β x₁ T j hintQ hsumQ, virialAnsatz_def,
    ← mul_left_comm (expProduct j η),
    generatingFunctional_mul σ (virialNormPsi1 Φ β x₁ T) (T η) j hintMul hsumMul]

/-- **Generating-functional representation of the RHS** for `x₁ ∈ η` via the Minlos identity. -/
theorem virialRHS_eq_generatingFunctional [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) (j : S → ℝ) {η : Finset S} {x₁ : S} (hx₁ : x₁ ∈ η)
    (hint : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsum : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * j x₁ * lebesguePoissonIntegral σ 1
        (fun ξ ↦ mayerK Φ β x₁ ξ * virialAnsatz σ T j (η.erase x₁ ∪ ξ)) =
      expProduct j η * generatingFunctional σ (fun γ ↦ ϱ * boltzmannExp β
        (crossEnergy Φ {x₁} (η.erase x₁)) * ∑ ξ ∈ γ.powerset,
          mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)) j := by
  have hexp_η : j x₁ * expProduct j (η.erase x₁) = expProduct j η := by
    rw [← expProduct_insert j (notMem_erase x₁ η), insert_erase hx₁]
  have hinner : lebesguePoissonIntegral σ 1
      (fun ξ ↦ mayerK Φ β x₁ ξ * virialAnsatz σ T j (η.erase x₁ ∪ ξ)) =
      expProduct j (η.erase x₁) * lebesguePoissonIntegral σ 1 (fun ξ ↦ lebesguePoissonIntegral σ 1
        (fun γ ↦ expProduct j (ξ ∪ γ) * (mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) γ))) := by
    rw [← lebesguePoissonIntegral_const_mul]
    refine lebesguePoissonIntegral_congr_disjoint σ 1 (η.erase x₁) fun ξ hdisj_ηξ ↦ ?_
    rw [virialAnsatz_def, expProduct_union_of_disjoint j hdisj_ηξ, generatingFunctional_def,
      ← lebesguePoissonIntegral_const_mul, ← lebesguePoissonIntegral_const_mul,
      ← lebesguePoissonIntegral_const_mul]
    exact lebesguePoissonIntegral_congr_disjoint σ 1 ξ fun γ hd ↦ by
      rw [expProduct_union_of_disjoint j hd]; ring
  rw [hinner, ← lebesguePoissonIntegral_minlos σ (expProduct j)
    (fun ξ γ ↦ mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) γ) hint hsum,
    generatingFunctional_const_mul, generatingFunctional_def, ← hexp_η]; ring

/-- Generating-functional coefficient equality at `(η, γ)` and root `x₁`. -/
def virialConvolutionIdentity [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) (x₁ : S) (η γ : Finset S) : Prop :=
  (∑ ξ ∈ γ.powerset, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) =
    ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
      ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)
theorem virialConvolutionIdentity_def [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) (x₁ : S) (η γ : Finset S) :
    virialConvolutionIdentity Φ β ϱ T x₁ η γ =
      ((∑ ξ ∈ γ.powerset, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) =
        ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
          ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)) := by rfl
@[simp] theorem virialConvolutionIdentity_iff [DecidableEq S] {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    {T : Finset S → Finset S → ℝ} {x₁ : S} {η γ : Finset S} :
    virialConvolutionIdentity Φ β ϱ T x₁ η γ ↔
      (∑ ξ ∈ γ.powerset, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) =
        ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
          ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ) := by rfl

/-- **Test-function Kirkwood–Salsburg solution theorem** for `virialAnsatz σ T j`. -/
theorem virialAnsatz_satisfies_limeq1 [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) (j : S → ℝ) {η : Finset S} {x₁ : S} (hx₁ : x₁ ∈ η)
    (hconv : ∀ γ : Finset S, Disjoint η γ → virialConvolutionIdentity Φ β ϱ T x₁ η γ)
    (hintQ : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) * (mayerK Φ β x₁ (univ.image z.1) *
        T (univ.image z.1) (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumQ : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (univ.image z.1) (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintMul : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) * (virialNormPsi1 Φ β x₁ T (univ.image z.1) *
        T η (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumMul : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (virialNormPsi1 Φ β x₁ T (univ.image z.1) * T η (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintRHS : ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumRHS : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |expProduct j (univ.image z.1 ∪ univ.image z.2) *
        (mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    canonicalNormQ σ Φ β x₁ (virialAnsatz σ T j) * virialAnsatz σ T j η =
      ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * j x₁ * lebesguePoissonIntegral σ 1
        (fun ξ ↦ mayerK Φ β x₁ ξ * virialAnsatz σ T j (η.erase x₁ ∪ ξ)) := by
  rw [virialLHS_eq_generatingFunctional σ Φ β x₁ T j η hintQ hsumQ hintMul hsumMul,
    virialRHS_eq_generatingFunctional σ Φ β ϱ T j hx₁ hintRHS hsumRHS]
  congr 1; rw [generatingFunctional_def, generatingFunctional_def]
  refine lebesguePoissonIntegral_congr_disjoint σ 1 η fun γ hdisj ↦ ?_
  congr 1; rw [ruelleMul_virialNormPsi1_apply, virialConvolutionIdentity_iff.mp (hconv γ hdisj)]

end GeneratingFunctionalAnsatz

/-! ### 2. Nonlinear virial recurrence relation, initial conditions, and canonical kernel -/

private lemma card_sdiff_lt {S : Type*} [DecidableEq S] {ξ γ : Finset S} (hsub : ξ ⊆ γ)
    (hne : ξ ≠ ∅) : (γ \ ξ).card < γ.card := by
  rw [card_sdiff_of_subset hsub]
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); have := card_le_card hsub; omega

section NonlinearRecurrence
variable {S : Type*} [DecidableEq S]

/-- Initial conditions (`T(∅ | ∅) = 1`, `T(∅ | γ) = 0` for `γ ≠ ∅`, `T(η | γ) = 0` for
`¬ Disjoint η γ`) and nonlinear virial recurrence for all disjoint `(η, γ)` and `x₁ ∈ η`. -/
def SatisfiesVirialRecurrence (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (T : Finset S → Finset S → ℝ) :
    Prop :=
  T ∅ ∅ = 1 ∧ (∀ γ : Finset S, γ ≠ ∅ → T ∅ γ = 0) ∧ (∀ η γ : Finset S, ¬ Disjoint η γ → T η γ = 0) ∧
  ∀ η γ : Finset S, Disjoint η γ → ∀ x₁ ∈ η, T η γ =
    ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
      (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)) -
    ∑ ξ ∈ γ.powerset.erase ∅, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)
theorem satisfiesVirialRecurrence_def (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) : SatisfiesVirialRecurrence Φ β ϱ T =
      (T ∅ ∅ = 1 ∧ (∀ γ, γ ≠ ∅ → T ∅ γ = 0) ∧ (∀ η γ, ¬ Disjoint η γ → T η γ = 0) ∧
        ∀ η γ, Disjoint η γ → ∀ x₁ ∈ η, T η γ =
          ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
            (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)) -
          ∑ ξ ∈ γ.powerset.erase ∅, T η (γ \ ξ) *
            ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) := by rfl
@[simp] theorem satisfiesVirialRecurrence_iff {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    {T : Finset S → Finset S → ℝ} : SatisfiesVirialRecurrence Φ β ϱ T ↔
      T ∅ ∅ = 1 ∧ (∀ γ, γ ≠ ∅ → T ∅ γ = 0) ∧ (∀ η γ, ¬ Disjoint η γ → T η γ = 0) ∧
        ∀ η γ, Disjoint η γ → ∀ x₁ ∈ η, T η γ =
          ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
            (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) (γ \ ξ)) -
          ∑ ξ ∈ γ.powerset.erase ∅, T η (γ \ ξ) *
            ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ) := by rfl

private lemma sum_powerset_peel_empty (Φ : S → S → WithTop ℝ) (β : ℝ)
    {T : Finset S → Finset S → ℝ} (h00 : T ∅ ∅ = 1) (h0γ : ∀ γ, γ ≠ ∅ → T ∅ γ = 0)
    (x₁ : S) (η γ : Finset S) :
    (∑ ξ ∈ γ.powerset, T η (γ \ ξ) * ∑ ζ ∈ ξ.powerset, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) =
      T η γ + ∑ ξ ∈ γ.powerset.erase ∅, T η (γ \ ξ) *
        ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ) := by
  rw [← add_sum_erase _ _ (empty_mem_powerset γ)]; congr 1
  · simp [h00]
  · refine sum_congr rfl fun ξ hξ ↦ congrArg _ ?_
    rw [← add_sum_erase _ _ (empty_mem_powerset ξ), sdiff_empty, mayerK_empty, one_mul,
      h0γ ξ (ne_of_mem_erase hξ), zero_add]

/-- **Equivalence between `virialConvolutionIdentity` and `SatisfiesVirialRecurrence`**. -/
theorem virialConvolution_iff_recurrence (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) :
    (T ∅ ∅ = 1 ∧ (∀ γ, γ ≠ ∅ → T ∅ γ = 0) ∧ (∀ η γ, ¬ Disjoint η γ → T η γ = 0) ∧
        ∀ η γ, Disjoint η γ → ∀ x₁ ∈ η, virialConvolutionIdentity Φ β ϱ T x₁ η γ) ↔
      SatisfiesVirialRecurrence Φ β ϱ T := by
  rw [satisfiesVirialRecurrence_iff]
  refine ⟨fun ⟨h00, h0γ, hnd, hconv⟩ ↦ ⟨h00, h0γ, hnd, fun η γ hdisj x₁ hx₁ ↦ ?_⟩,
    fun ⟨h00, h0γ, hnd, hrec⟩ ↦ ⟨h00, h0γ, hnd, fun η γ hdisj x₁ hx₁ ↦ ?_⟩⟩
  · have h := virialConvolutionIdentity_iff.mp (hconv η γ hdisj x₁ hx₁)
    rw [sum_powerset_peel_empty Φ β h00 h0γ x₁ η γ] at h; linarith
  · rw [virialConvolutionIdentity_iff, sum_powerset_peel_empty Φ β h00 h0γ x₁ η γ,
      hrec η γ hdisj x₁ hx₁]; ring

/-- Any `T` satisfying `SatisfiesVirialRecurrence` equals `ruelleOne` at `η = ∅`. -/
theorem T_empty_eq_ruelleOne {Φ : S → S → WithTop ℝ} {β ϱ : ℝ} {T : Finset S → Finset S → ℝ}
    (hT : SatisfiesVirialRecurrence Φ β ϱ T) : T ∅ = ruelleOne := by
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨h00, h0γ, _, _⟩
  ext γ; by_cases hγ : γ = ∅
  · subst hγ; simp [h00]
  · simp [h0γ γ hγ, ruelleOne_of_ne_empty hγ]

/-- **Thermodynamic-limit canonical Kirkwood–Salsburg solution at `j ≡ 1`**. -/
theorem virialAnsatz_one_satisfies_canonicalKS [MeasurableSpace S] [MeasurableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (x₀ : S) (T : Finset S → Finset S → ℝ) (hT : SatisfiesVirialRecurrence Φ β ϱ T)
    (hQ_ne : canonicalNormQ σ Φ β x₀ (virialAnsatz σ T (fun _ ↦ 1)) ≠ 0)
    (hQ_const : ∀ x : S, canonicalNormQ σ Φ β x (virialAnsatz σ T (fun _ ↦ 1)) =
      canonicalNormQ σ Φ β x₀ (virialAnsatz σ T (fun _ ↦ 1)))
    (hintQ : ∀ x₁ : S, ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      mayerK Φ β x₁ (univ.image z.1) * T (univ.image z.1) (univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumQ : ∀ x₁ : S, Summable fun p : ℕ × ℕ ↦
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * ∫ z : (Fin p.1 → S) × (Fin p.2 → S),
        |mayerK Φ β x₁ (univ.image z.1) * T (univ.image z.1) (univ.image z.2)|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintMul : ∀ η : Finset S, ∀ x₁ ∈ η, ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      virialNormPsi1 Φ β x₁ T (univ.image z.1) * T η (univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumMul : ∀ η : Finset S, ∀ x₁ ∈ η, Summable fun p : ℕ × ℕ ↦
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * ∫ z : (Fin p.1 → S) × (Fin p.2 → S),
        |virialNormPsi1 Φ β x₁ T (univ.image z.1) * T η (univ.image z.2)|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintRHS : ∀ η : Finset S, ∀ x₁ ∈ η, ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumRHS : ∀ (η : Finset S), ∀ x₁ ∈ η, Summable fun p : ℕ × ℕ ↦
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * ∫ z : (Fin p.1 → S) × (Fin p.2 → S),
        |mayerK Φ β x₁ (univ.image z.1) * T (η.erase x₁ ∪ univ.image z.1) (univ.image z.2)|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    SatisfiesCanonicalKS σ Φ β ϱ x₀ (virialAnsatz σ T (fun _ ↦ 1)) := by
  have hconv_all := (virialConvolution_iff_recurrence Φ β ϱ T).mpr hT
  rw [satisfiesCanonicalKS_iff]
  refine ⟨?_, hQ_ne, hQ_const, fun η x₁ hx₁ ↦ ?_⟩
  · rw [virialAnsatz_empty, T_empty_eq_ruelleOne hT, generatingFunctional_ruelleOne]
  · have hlimeq := virialAnsatz_satisfies_limeq1 σ Φ β ϱ T (fun _ ↦ 1) hx₁
      (fun γ hdisj ↦ hconv_all.2.2.2 η γ hdisj x₁ hx₁)
      (by simpa using hintQ x₁) (by simpa using hsumQ x₁)
      (by simpa using hintMul η x₁ hx₁) (by simpa using hsumMul η x₁ hx₁)
      (by simpa using hintRHS η x₁ hx₁) (by simpa using hsumRHS η x₁ hx₁)
    rw [hQ_const x₁, mul_one, lebesguePoissonIntegral_def] at hlimeq; simp only [one_pow] at hlimeq
    have hdiv := congrArg ((1 / canonicalNormQ σ Φ β x₀ (virialAnsatz σ T (fun _ ↦ 1))) * ·) hlimeq
    field_simp [hQ_ne] at hdiv ⊢; linarith

private lemma eq_of_virial_step {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η)
    {T₁ T₂ : Finset S → Finset S → ℝ} (h1_00 : T₁ ∅ ∅ = 1) (h2_00 : T₂ ∅ ∅ = 1)
    (h1_0γ : ∀ γ, γ ≠ ∅ → T₁ ∅ γ = 0) (h2_0γ : ∀ γ, γ ≠ ∅ → T₂ ∅ γ = 0)
    (h1_nd : ∀ η γ, ¬ Disjoint η γ → T₁ η γ = 0) (h2_nd : ∀ η γ, ¬ Disjoint η γ → T₂ η γ = 0)
    (h1_rec : ∀ η γ, Disjoint η γ → ∀ hη : η.Nonempty, let x₁ := selectRoot η hη
      T₁ η γ = ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
        (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T₁ (η.erase x₁ ∪ ξ) (γ \ ξ)) -
        ∑ ξ ∈ γ.powerset.erase ∅, T₁ η (γ \ ξ) *
          ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T₁ ζ (ξ \ ζ))
    (h2_rec : ∀ η γ, Disjoint η γ → ∀ hη : η.Nonempty, let x₁ := selectRoot η hη
      T₂ η γ = ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
        (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T₂ (η.erase x₁ ∪ ξ) (γ \ ξ)) -
        ∑ ξ ∈ γ.powerset.erase ∅, T₂ η (γ \ ξ) *
          ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T₂ ζ (ξ \ ζ)) : T₁ = T₂ := by
  suffices hmain : ∀ n m : ℕ, ∀ η γ : Finset S, γ.card = n → η.card = m → T₁ η γ = T₂ η γ by
    ext η γ; exact hmain γ.card η.card η γ rfl rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ihn =>
  intro m; induction m using Nat.strong_induction_on with | ind m ihm =>
  intro η γ hγn hηm; by_cases hdisj : Disjoint η γ
  · by_cases hη : η.Nonempty
    · rw [h1_rec η γ hdisj hη, h2_rec η γ hdisj hη]; congr 1
      · congr 1; refine sum_congr rfl fun ξ hξ ↦ congrArg _ ?_
        by_cases hξ_emp : ξ = ∅
        · subst hξ_emp; simp only [union_empty, sdiff_empty]
          exact ihm _ (hηm ▸ card_erase_lt_of_mem (hselect η hη)) _ γ hγn rfl
        · exact ihn _ (hγn ▸ card_sdiff_lt (mem_powerset.mp hξ) hξ_emp) _ _ _ rfl rfl
      · refine sum_congr rfl fun ξ hξ ↦ ?_
        have hξ_sub := mem_powerset.mp (mem_of_mem_erase hξ)
        congr 1
        · exact ihn _ (hγn ▸ card_sdiff_lt hξ_sub (ne_of_mem_erase hξ)) m η _ rfl hηm
        · refine sum_congr rfl fun ζ hζ ↦ congrArg _ ?_
          have hlt := (card_sdiff_lt (mem_powerset.mp (mem_of_mem_erase hζ))
            (ne_of_mem_erase hζ)).trans_le (card_le_card hξ_sub)
          exact ihn _ (hγn ▸ hlt) _ ζ _ rfl rfl
    · rw [not_nonempty_iff_eq_empty.mp hη]
      by_cases hγ : γ = ∅ <;> [ (subst hγ; rw [h1_00, h2_00]); rw [h1_0γ γ hγ, h2_0γ γ hγ] ]
  · rw [h1_nd η γ hdisj, h2_nd η γ hdisj]

/-- **Uniqueness of solutions to the nonlinear virial recurrence**. -/
theorem eq_of_satisfiesVirialRecurrence {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    {T₁ T₂ : Finset S → Finset S → ℝ} (hT₁ : SatisfiesVirialRecurrence Φ β ϱ T₁)
    (hT₂ : SatisfiesVirialRecurrence Φ β ϱ T₂) : T₁ = T₂ := by
  rcases (satisfiesVirialRecurrence_iff.mp hT₁) with ⟨h1_00, h1_0γ, h1_nd, h1_rec⟩
  rcases (satisfiesVirialRecurrence_iff.mp hT₂) with ⟨h2_00, h2_0γ, h2_nd, h2_rec⟩
  exact eq_of_virial_step (fun _ hη ↦ hη.choose) (fun _ hη ↦ hη.choose_spec) h1_00 h2_00
    h1_0γ h2_0γ h1_nd h2_nd (fun η γ hd hη ↦ h1_rec η γ hd hη.choose hη.choose_spec)
    (fun η γ hd hη ↦ h2_rec η γ hd hη.choose hη.choose_spec)

/-- Explicit canonical kernel `virialKernel` defined recursively on `(γ.card, η.card)`. -/
def virialKernel (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (selectRoot : (η : Finset S) → η.Nonempty → S)
    (hselect : ∀ η hη, selectRoot η hη ∈ η) (η γ : Finset S) : ℝ :=
  if ¬ Disjoint η γ then 0
  else if hη : η.Nonempty then
    let x₁ := selectRoot η hη
    ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
      (∑ ξ ∈ γ.powerset.attach,
        mayerK Φ β x₁ ξ.1 * virialKernel Φ β ϱ selectRoot hselect (η.erase x₁ ∪ ξ.1) (γ \ ξ.1)) -
      ∑ ξ ∈ (γ.powerset.erase ∅).attach,
        virialKernel Φ β ϱ selectRoot hselect η (γ \ ξ.1) *
          ∑ ζ ∈ (ξ.1.powerset.erase ∅).attach,
            mayerK Φ β x₁ ζ.1 * virialKernel Φ β ϱ selectRoot hselect ζ.1 (ξ.1 \ ζ.1)
  else if γ = ∅ then 1 else 0
termination_by (γ.card, η.card)
decreasing_by
  · by_cases hξ_emp : ξ.1 = ∅
    · simp only [hξ_emp, sdiff_empty, union_empty]
      exact Prod.Lex.right _ (card_erase_lt_of_mem (hselect η hη))
    · exact Prod.Lex.left _ _ (card_sdiff_lt (mem_powerset.mp ξ.2) hξ_emp)
  · exact Prod.Lex.left _ _
      (card_sdiff_lt (mem_powerset.mp (mem_of_mem_erase ξ.2)) (ne_of_mem_erase ξ.2))
  · exact Prod.Lex.left _ _ ((card_sdiff_lt (mem_powerset.mp (mem_of_mem_erase ζ.2))
      (ne_of_mem_erase ζ.2)).trans_le (card_le_card (mem_powerset.mp (mem_of_mem_erase ξ.2))))

@[simp, grind =] theorem virialKernel_empty_empty (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η) :
    virialKernel Φ β ϱ selectRoot hselect ∅ ∅ = 1 := by rw [virialKernel]; simp
theorem virialKernel_empty_of_ne_empty (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η)
    {γ : Finset S} (hγ : γ ≠ ∅) :
    virialKernel Φ β ϱ selectRoot hselect ∅ γ = 0 := by rw [virialKernel]; simp [hγ]
theorem virialKernel_of_not_disjoint (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η)
    {η γ : Finset S} (hnd : ¬ Disjoint η γ) :
    virialKernel Φ β ϱ selectRoot hselect η γ = 0 := by rw [virialKernel]; simp [hnd]

/-- Unfolding recurrence equation for `virialKernel` at `x₁ = selectRoot η hη`. -/
theorem virialKernel_recurrence_selectRoot (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η)
    {η γ : Finset S} (hdisj : Disjoint η γ) (hη : η.Nonempty) :
    let x₁ := selectRoot η hη
    virialKernel Φ β ϱ selectRoot hselect η γ =
      ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
        (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ *
          virialKernel Φ β ϱ selectRoot hselect (η.erase x₁ ∪ ξ) (γ \ ξ)) -
        ∑ ξ ∈ γ.powerset.erase ∅, virialKernel Φ β ϱ selectRoot hselect η (γ \ ξ) *
          ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ *
            virialKernel Φ β ϱ selectRoot hselect ζ (ξ \ ζ) := by
  intro x₁; conv_lhs => rw [virialKernel]
  split_ifs; dsimp only; congr 1
  · exact congrArg _ (sum_attach γ.powerset fun ξ ↦
      mayerK Φ β x₁ ξ * virialKernel Φ β ϱ selectRoot hselect (η.erase x₁ ∪ ξ) (γ \ ξ))
  · exact (sum_congr rfl fun ξ _ ↦ congrArg _ (sum_attach _ fun ζ ↦
        mayerK Φ β x₁ ζ * virialKernel Φ β ϱ selectRoot hselect ζ (ξ.1 \ ζ))).trans
      (sum_attach _ fun ξ ↦ virialKernel Φ β ϱ selectRoot hselect η (γ \ ξ) *
        ∑ ζ ∈ ξ.powerset.erase ∅,
          mayerK Φ β x₁ ζ * virialKernel Φ β ϱ selectRoot hselect ζ (ξ \ ζ))

/-- Any solution of `SatisfiesVirialRecurrence` agrees everywhere with `virialKernel`. -/
theorem eq_virialKernel_of_satisfiesVirialRecurrence {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    (selectRoot : (η : Finset S) → η.Nonempty → S) (hselect : ∀ η hη, selectRoot η hη ∈ η)
    {T : Finset S → Finset S → ℝ} (hT : SatisfiesVirialRecurrence Φ β ϱ T) :
    T = virialKernel Φ β ϱ selectRoot hselect := by
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨h00, h0γ, hnd, hrec⟩
  exact eq_of_virial_step selectRoot hselect h00
    (virialKernel_empty_empty Φ β ϱ selectRoot hselect) h0γ
    (fun _ hγ ↦ virialKernel_empty_of_ne_empty Φ β ϱ selectRoot hselect hγ) hnd
    (fun _ _ h ↦ virialKernel_of_not_disjoint Φ β ϱ selectRoot hselect h)
    (fun η γ hd hη ↦ hrec η γ hd (selectRoot η hη) (hselect η hη))
    (fun _ _ hd hη ↦ virialKernel_recurrence_selectRoot Φ β ϱ selectRoot hselect hd hη)

/-- Ideal-gas (`Φ = 0`) solution `T(η | γ) = ϱ^{|η|} 1_{γ = ∅}` of `SatisfiesVirialRecurrence`. -/
theorem satisfiesVirialRecurrence_zero_potential (β ϱ : ℝ) :
    SatisfiesVirialRecurrence (fun _ _ : S ↦ (0 : WithTop ℝ)) β ϱ
      (fun η γ ↦ if γ = ∅ then ϱ ^ η.card else 0) := by
  have hmayer {x : S} {ξ : Finset S} (hξ : ξ ≠ ∅) :
      mayerK (fun _ _ : S ↦ (0 : WithTop ℝ)) β x ξ = 0 := by
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hξ; rw [mayerK_def]; exact prod_eq_zero hy (by simp)
  rw [satisfiesVirialRecurrence_iff]
  refine ⟨by simp, fun γ hγ ↦ by simp [hγ],
    fun η γ hnd ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ disjoint_empty_right η) hnd,
    fun η γ _ x₁ hx₁ ↦ ?_⟩
  simp only [crossEnergy_def, sum_const_zero, boltzmannExp_zero, mul_one]
  have hsum1 : (∑ ξ ∈ γ.powerset, mayerK (fun _ _ : S ↦ (0 : WithTop ℝ)) β x₁ ξ *
        (if γ \ ξ = ∅ then ϱ ^ (η.erase x₁ ∪ ξ).card else 0)) =
      if γ = ∅ then ϱ ^ (η.erase x₁).card else 0 := by
    rw [← add_sum_erase _ _ (empty_mem_powerset γ), sum_eq_zero fun _ hξ ↦ by
      rw [hmayer (ne_of_mem_erase hξ), zero_mul]]; simp
  have hsum2 : (∑ ξ ∈ γ.powerset.erase ∅, (if γ \ ξ = ∅ then ϱ ^ η.card else 0) *
        ∑ ζ ∈ ξ.powerset.erase ∅, mayerK (fun _ _ : S ↦ (0 : WithTop ℝ)) β x₁ ζ *
          (if ξ \ ζ = ∅ then ϱ ^ ζ.card else 0)) = 0 :=
    sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (sum_eq_zero fun _ hζ ↦ by
      rw [hmayer (ne_of_mem_erase hζ), zero_mul])
  rw [hsum1, hsum2, sub_zero]
  split_ifs with hγ <;> [rw [← pow_succ', card_erase_add_one hx₁]; ring]

end NonlinearRecurrence

/-! ### 3. Forest-graph count recurrence, `T({x₁} | {y}) = 0`, and one-point density -/

section ForestCountAndDensity

/-- Nonlinear forest-graph count `N(m | n)` defined recursively on `(n, m)`. -/
def virialForestCount (m n : ℕ) : ℕ :=
  if m = 0 then if n = 0 then 1 else 0
  else
    (∑ k ∈ (range (n + 1)).attach, n.choose k.1 * virialForestCount (m + k.1 - 1) (n - k.1)) +
      ∑ k ∈ (Icc 1 n).attach, n.choose k.1 * virialForestCount m (n - k.1) *
        ∑ l ∈ (Icc 1 k.1).attach, k.1.choose l.1 * virialForestCount l.1 (k.1 - l.1)
termination_by (n, m)
decreasing_by
  · have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp (mem_range.mp k.2)
    by_cases hk0 : k.1 = 0
    · simp only [hk0, Nat.sub_zero, Nat.add_zero]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)
  · have := mem_Icc.mp k.2; exact Prod.Lex.left _ _ (by omega)
  · have := mem_Icc.mp k.2; have := mem_Icc.mp l.2; exact Prod.Lex.left _ _ (by omega)

@[simp, grind =] theorem virialForestCount_zero_zero : virialForestCount 0 0 = 1 := by
  rw [virialForestCount]; simp
@[simp, grind =] theorem virialForestCount_zero_succ (n : ℕ) : virialForestCount 0 (n + 1) = 0 := by
  rw [virialForestCount]; simp

/-- Unfolding recurrence equation for `virialForestCount m n` (`1 ≤ m`). -/
theorem virialForestCount_eq_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    virialForestCount m n =
      (∑ k ∈ range (n + 1), n.choose k * virialForestCount (m + k - 1) (n - k)) +
        ∑ k ∈ Icc 1 n, n.choose k * virialForestCount m (n - k) *
          ∑ l ∈ Icc 1 k, k.choose l * virialForestCount l (k - l) := by
  conv_lhs => rw [virialForestCount]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; congr 1
  · exact sum_attach _ fun k ↦ n.choose k * virialForestCount (m + k - 1) (n - k)
  · exact (sum_congr rfl fun k _ ↦ congrArg _ (sum_attach _ fun l ↦
        k.1.choose l * virialForestCount l (k.1 - l))).trans
      (sum_attach _ fun k ↦ n.choose k * virialForestCount m (n - k) *
        ∑ l ∈ Icc 1 k, k.choose l * virialForestCount l (k - l))

/-- Linearized forest-graph count (dropping the nonlinear second sum). -/
def linearForestCount (m n : ℕ) : ℕ :=
  if m = 0 then if n = 0 then 1 else 0
  else ∑ k ∈ (range (n + 1)).attach, n.choose k.1 * linearForestCount (m + k.1 - 1) (n - k.1)
termination_by (n, m)
decreasing_by
  have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp (mem_range.mp k.2)
  by_cases hk0 : k.1 = 0
  · simp only [hk0, Nat.sub_zero, Nat.add_zero]; exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem linearForestCount_zero_zero : linearForestCount 0 0 = 1 := by
  rw [linearForestCount]; simp
@[simp, grind =] theorem linearForestCount_zero_succ (n : ℕ) : linearForestCount 0 (n + 1) = 0 := by
  rw [linearForestCount]; simp
theorem linearForestCount_eq_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    linearForestCount m n =
      ∑ k ∈ range (n + 1), n.choose k * linearForestCount (m + k - 1) (n - k) := by
  conv_lhs => rw [linearForestCount]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  exact sum_attach _ fun k ↦ n.choose k * linearForestCount (m + k - 1) (n - k)
@[simp, grind =] theorem linearForestCount_zero_right (m : ℕ) : linearForestCount m 0 = 1 := by
  induction m with
  | zero => exact linearForestCount_zero_zero
  | succ m ih => rw [linearForestCount_eq_rec (Nat.succ_pos m) 0, sum_range_one]; simpa using ih

private lemma binomial_deriv_helper (r : ℕ) (A m : ℤ) (hA : A = m + r) :
    A * ((∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * (m + (k : ℤ) - 1) * A ^ (r - k)) + 1) =
      A * (m * (A + 1) ^ r) := by
  have hpow (s : ℕ) : (A + 1) ^ s = (∑ k ∈ range s, (s.choose k : ℤ) * A ^ (s - k)) + 1 := by
    rw [add_comm A 1, add_pow 1 A s, sum_range_succ]
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]
    exact congrArg (· + 1) (sum_congr rfl fun _ _ ↦ by ring)
  have hderiv : (∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * (k : ℤ) * A ^ (r + 1 - k)) =
      (r + 1 : ℤ) * ((A + 1) ^ r - 1) := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hsum_eq : (∑ j ∈ range r,
          ((r + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) * A ^ (r + 1 - (j + 1))) =
        (r + 1 : ℤ) * ∑ j ∈ range r, (r.choose j : ℤ) * A ^ (r - j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
      have hch : ((r + 1).choose (j + 1) : ℤ) * (j + 1) = (r + 1) * r.choose j := by
        exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq r j] :
          (r + 1).choose (j + 1) * (j + 1) = (r + 1) * r.choose j)
      rw [Nat.cast_add, Nat.cast_one, Nat.succ_sub_succ_eq_sub, ← mul_assoc, hch, mul_assoc]
    rw [hsum_eq, hpow r]; ring
  have hdist : A * ((∑ k ∈ range (r + 1),
        ((r + 1).choose k : ℤ) * (m + (k : ℤ) - 1) * A ^ (r - k)) + 1) =
      (m - 1) * (∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * A ^ (r + 1 - k)) +
        (∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * (k : ℤ) * A ^ (r + 1 - k)) + A := by
    rw [mul_add, mul_one, mul_sum, mul_sum, ← sum_add_distrib]; congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hexp : A ^ (r - k) * A = A ^ (r + 1 - k) := by
      rw [← pow_succ, show r - k + 1 = r + 1 - k by omega]
    linear_combination ((r + 1).choose k : ℤ) * (m + (k : ℤ) - 1) * hexp
  rw [hdist, show (∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * A ^ (r + 1 - k)) =
      (A + 1) ^ (r + 1) - 1 by linarith [hpow (r + 1)], hderiv, pow_succ (A + 1) r, hA]; ring

/-- **Exact closed form of the linearized forest-graph count**: for `1 ≤ n`,
`linearForestCount m n = m * (m + n) ^ (n - 1)`. -/
theorem linearForestCount_eq_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    linearForestCount m n = m * (m + n) ^ (n - 1) := by
  suffices hsucc : ∀ r m : ℕ, linearForestCount m (r + 1) = m * (m + r + 1) ^ r by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [Nat.add_assoc] using hsucc r m
  intro r; induction r using Nat.strong_induction_on with | ind r ihr =>
  intro m; induction m using Nat.strong_induction_on with | ind m ihm =>
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rw [linearForestCount_eq_rec hm_pos (r + 1), sum_range_succ, Nat.sub_self,
      show (r + 1).choose (r + 1) * linearForestCount (m + (r + 1) - 1) 0 = 1 by simp]
    have hsum_eq : (∑ k ∈ range (r + 1),
          (r + 1).choose k * linearForestCount (m + k - 1) (r + 1 - k)) =
        ∑ k ∈ range (r + 1), (r + 1).choose k * ((m + k - 1) * (m + r) ^ (r - k)) := by
      refine sum_congr rfl fun k hk ↦ congrArg ((r + 1).choose k * ·) ?_
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.add_zero, Nat.sub_zero]
        rw [ihm (m - 1) (by omega), show m - 1 + r + 1 = m + r by omega]
      · rw [show r + 1 - k = (r - k) + 1 by omega, ihr (r - k) (by omega) (m + k - 1),
          show m + k - 1 + (r - k) + 1 = m + r by omega]
    rw [hsum_eq]; let A : ℤ := (m : ℤ) + (r : ℤ)
    refine Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (a := A) (by dsimp [A]; omega) ?_)
    have hlhs : (((∑ k ∈ range (r + 1),
          (r + 1).choose k * ((m + k - 1) * (m + r) ^ (r - k))) + 1 : ℕ) : ℤ) =
        (∑ k ∈ range (r + 1), ((r + 1).choose k : ℤ) * (m + (k : ℤ) - 1) * A ^ (r - k)) + 1 := by
      push_cast; congr 1; refine sum_congr rfl fun k _ ↦ ?_
      rw [show ((m + k - 1 : ℕ) : ℤ) = m + (k : ℤ) - 1 by omega]; dsimp [A]; ring
    have hrhs : ((m * (m + r + 1) ^ r : ℕ) : ℤ) = (m : ℤ) * (A + 1) ^ r := by push_cast; dsimp [A]
    rw [hlhs, hrhs]; exact binomial_deriv_helper r A (m : ℤ) rfl

/-- The nonlinear virial forest count dominates the linearized tree-graph count everywhere. -/
theorem linearForestCount_le_virialForestCount (m n : ℕ) :
    linearForestCount m n ≤ virialForestCount m n := by
  suffices h : ∀ n m : ℕ, linearForestCount m n ≤ virialForestCount m n from h n m
  intro n; induction n using Nat.strong_induction_on with | ind n ihn =>
  intro m; induction m using Nat.strong_induction_on with | ind m ihm =>
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rcases n with _ | n <;> simp
  · rw [linearForestCount_eq_rec hm_pos n, virialForestCount_eq_rec hm_pos n]
    refine le_add_of_le_left (sum_le_sum fun k hk ↦ Nat.mul_le_mul_left _ ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using ihm (m - 1) (by omega)
    · exact ihn (n - k) (by omega) (m + k - 1)

/-- Strict inequality at `(1, 1)`: `linearForestCount 1 1 = 1 < 2 = virialForestCount 1 1`. -/
theorem linearForestCount_lt_virialForestCount_one_one :
    linearForestCount 1 1 < virialForestCount 1 1 := by
  have h10 : virialForestCount 1 0 = 1 := by rw [virialForestCount_eq_rec le_rfl 0]; simp
  have hvir : virialForestCount 1 1 = 2 := by
    rw [virialForestCount_eq_rec le_rfl 1, sum_range_succ, sum_range_one, Icc_self]; simp [h10]
  have hlin := linearForestCount_eq_pow 1 le_rfl; omega

/-- **Singleton vacuum value**: `T({x₁} | ∅) = ϱ`. -/
theorem T_singleton_empty {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    {T : Finset S → Finset S → ℝ} (hT : SatisfiesVirialRecurrence Φ β ϱ T) (x₁ : S) :
    T {x₁} ∅ = ϱ := by
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨h00, _, _, hrec⟩
  rw [hrec {x₁} ∅ (disjoint_empty_right _) x₁ (mem_singleton_self x₁)]; simp [h00]

/-- Explicit cancellation `T({x₁} | {y}) = ϱ^2 (K(x₁; {y}) - K(x₁; {y})) = 0`. -/
theorem virial_singleton_singleton_eq_zero {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    {β ϱ : ℝ} {T : Finset S → Finset S → ℝ} (hT : SatisfiesVirialRecurrence Φ β ϱ T)
    (x₁ y : S) : T {x₁} {y} = 0 := by
  have h10 : ∀ z : S, T {z} ∅ = ϱ := T_singleton_empty hT
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨_, h0γ, hnd, hrec⟩
  by_cases hxy : x₁ = y
  · subst hxy; exact hnd {x₁} {x₁} (by simp)
  · rw [hrec {x₁} {y} (disjoint_singleton.mpr hxy) x₁ (mem_singleton_self x₁)]
    have hpow : ({y} : Finset S).powerset = {∅, {y}} := by ext ξ; simp [subset_singleton_iff]
    have herase : ({y} : Finset S).powerset.erase ∅ = {{y}} := by rw [hpow, erase_insert (by simp)]
    rw [erase_singleton, crossEnergy_empty_right, boltzmannExp_zero, mul_one, herase, sum_singleton,
      herase, sum_singleton, hpow, sum_pair (singleton_ne_empty y).symm]
    simp [h0γ {y} (singleton_ne_empty y), h10]

/-- **Vanishing of singleton virial kernel on nonempty configurations**: `T({x₁} | γ) = 0`. -/
theorem T_singleton_of_nonempty {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ} {β ϱ : ℝ}
    {T : Finset S → Finset S → ℝ} (hT : SatisfiesVirialRecurrence Φ β ϱ T) (x₁ : S) :
    ∀ {γ : Finset S}, γ ≠ ∅ → T {x₁} γ = 0 := by
  have h10 : T {x₁} ∅ = ϱ := T_singleton_empty hT x₁
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨_, h0γ, hnd, hrec⟩
  suffices hcard : ∀ n : ℕ, ∀ γ : Finset S, γ.card = n → γ ≠ ∅ → T {x₁} γ = 0 by
    intro γ hγ; exact hcard γ.card γ rfl hγ
  intro n; induction n using Nat.strong_induction_on with | ind n ihn =>
  intro γ hγn hγ_ne; by_cases hx₁γ : x₁ ∈ γ
  · exact hnd {x₁} γ (not_disjoint_iff.mpr ⟨x₁, mem_singleton_self x₁, hx₁γ⟩)
  · rw [hrec {x₁} γ (disjoint_singleton_left.mpr hx₁γ) x₁ (mem_singleton_self x₁),
      erase_singleton, crossEnergy_empty_right, boltzmannExp_zero, mul_one]
    have hfirst : (∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * T (∅ ∪ ξ) (γ \ ξ)) =
        ∑ ξ ∈ γ.powerset.erase ∅, mayerK Φ β x₁ ξ * T ξ (γ \ ξ) := by
      rw [← add_sum_erase _ _ (empty_mem_powerset γ)]; simp [h0γ γ hγ_ne]
    have hsecond : (∑ ξ ∈ γ.powerset.erase ∅, T {x₁} (γ \ ξ) *
          ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)) =
        ϱ * ∑ ζ ∈ γ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (γ \ ζ) := by
      rw [sum_eq_single γ]
      · rw [Finset.sdiff_self, h10]
      · intro ξ hξ hξ_ne_γ
        have hξ_sub : ξ ⊆ γ := mem_powerset.mp (mem_of_mem_erase hξ)
        have hsdiff_ne : γ \ ξ ≠ ∅ := fun hs ↦
          hξ_ne_γ (Subset.antisymm hξ_sub (sdiff_eq_empty_iff_subset.mp hs))
        rw [ihn _ (hγn ▸ card_sdiff_lt hξ_sub (ne_of_mem_erase hξ)) _ rfl hsdiff_ne, zero_mul]
      · exact fun hnot ↦ absurd (mem_erase.mpr ⟨hγ_ne, mem_powerset_self γ⟩) hnot
    rw [hfirst, hsecond, sub_self]

/-- **Exact one-point density**: evaluating the `j ≡ 1` virial ansatz at `{x₁}` gives `ϱ`. -/
theorem virialAnsatz_one_singleton {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) {Φ : S → S → WithTop ℝ} {β ϱ : ℝ} {T : Finset S → Finset S → ℝ}
    (hT : SatisfiesVirialRecurrence Φ β ϱ T) (x₁ : S) :
    virialAnsatz σ T (fun _ ↦ 1) {x₁} = ϱ := by
  rw [virialAnsatz_one, lebesguePoissonIntegral_def, tsum_eq_single 0]
  · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ σ) Fin.elim0, T_singleton_empty hT x₁]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hne (x : Fin (m + 1) → S) : univ.image x ≠ ∅ :=
      nonempty_iff_ne_empty.mp ⟨x 0, mem_image_of_mem x (mem_univ 0)⟩
    simp [fun x ↦ T_singleton_of_nonempty hT x₁ (hne x)]

/-- **Vacuum virial kernel**: for symmetric `Φ`, `T(η | ∅) = ϱ^{|η|} exp(-β U(η))`. -/
theorem T_empty_right {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {β ϱ : ℝ} {T : Finset S → Finset S → ℝ}
    (hT : SatisfiesVirialRecurrence Φ β ϱ T) (η : Finset S) :
    T η ∅ = ϱ ^ η.card * boltzmannExp β (configEnergy Φ η) := by
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨h00, _, _, hrec⟩
  induction η using Finset.induction_on with
  | empty => simp [h00]
  | @insert x₁ s hx₁ ih =>
    rw [hrec (insert x₁ s) ∅ (disjoint_empty_right _) x₁ (mem_insert_self x₁ s), erase_insert hx₁]
    simp only [powerset_empty, sum_singleton, mayerK_empty, union_empty, Finset.sdiff_self,
      one_mul, erase_singleton, sum_empty, sub_zero]
    rw [ih, card_insert_of_notMem hx₁, pow_succ', configEnergy_insert hΦ hx₁, boltzmannExp_add]
    ring

end ForestCountAndDensity

/-! ### 4. Integrated virial kernel `T̂(η | n)` and nonlinear sector recurrence -/

section IntegratedVirialKernel
variable {S : Type*}

/-- Integrated `n`-particle virial kernel `T̂(η | n) = ∫_{S^n} T(η | {y₁, ..., yₙ}) dσ^n(y)`. -/
def integratedVirialKernel [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (η : Finset S) (n : ℕ) : ℝ :=
  ∫ y : Fin n → S, T η (univ.image y) ∂Measure.pi (fun _ : Fin n ↦ σ)
theorem integratedVirialKernel_def [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (T : Finset S → Finset S → ℝ) (η : Finset S) (n : ℕ) :
    integratedVirialKernel σ T η n =
      ∫ y : Fin n → S, T η (univ.image y) ∂Measure.pi (fun _ : Fin n ↦ σ) := by rfl
@[simp, grind =] theorem integratedVirialKernel_zero [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (T : Finset S → Finset S → ℝ) (η : Finset S) :
    integratedVirialKernel σ T η 0 = T η ∅ := by
  simp [integratedVirialKernel_def, Measure.pi_of_empty (fun _ : Fin 0 ↦ σ) Fin.elim0]

/-- Factorial series expansion of the `j ≡ 1` virial ansatz in terms of `integratedVirialKernel`. -/
theorem virialAnsatz_one_eq_tsum_integratedVirialKernel [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (T : Finset S → Finset S → ℝ) (η : Finset S) :
    virialAnsatz σ T (fun _ ↦ 1) η =
      ∑' n : ℕ, (1 / (n.factorial : ℝ)) * integratedVirialKernel σ T η n := by
  simp [virialAnsatz_one, lebesguePoissonIntegral_def, integratedVirialKernel_def]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp_rw [sum_insert hi]; exact
      (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
private lemma sum_powerset_image_univ [DecidableEq S] {n : ℕ} {x : Fin n → S}
    (hx : Function.Injective x) (H : Finset S → Finset S → ℝ) :
    ∑ ξ ∈ (univ.image x).powerset, H ξ ((univ.image x) \ ξ) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, H (I.image x) (Iᶜ.image x) := by
  symm; refine sum_nbij' (fun I ↦ I.image x) (fun ξ ↦ univ.filter fun a ↦ x a ∈ ξ)
    (fun I _ ↦ mem_powerset.mpr (image_subset_image (subset_univ I)))
    (fun _ _ ↦ mem_powerset.mpr (subset_univ _)) (fun I _ ↦ by ext a; simp [hx.eq_iff]) ?_ ?_
  · intro ξ hξ; ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨a, ha, hxa⟩ ↦ hxa ▸ ha, fun hy ↦ ?_⟩
    rcases mem_image.mp (mem_powerset.mp hξ hy) with ⟨a, _, hxa⟩; exact ⟨a, hxa.symm ▸ hy, hxa⟩
  · intro I _; refine congrArg (H (I.image x)) (Finset.ext fun y ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, haI, hxa⟩ ↦ ⟨⟨a, hxa⟩, fun ⟨b, hbI, hbx⟩ ↦ haI (hx (hbx.trans hxa.symm) ▸ hbI)⟩,
      fun ⟨⟨a, hxa⟩, hnot⟩ ↦ ⟨a, fun haI ↦ hnot ⟨a, haI, hxa⟩, hxa⟩⟩
private lemma sum_powerset_erase_empty_image_univ [DecidableEq S] {n : ℕ} {x : Fin n → S}
    (hx : Function.Injective x) (H : Finset S → Finset S → ℝ) :
    ∑ ξ ∈ (univ.image x).powerset.erase ∅, H ξ ((univ.image x) \ ξ) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset.erase ∅, H (I.image x) (Iᶜ.image x) := by
  have h1 := sum_powerset_image_univ hx H
  rw [← add_sum_erase _ _ (empty_mem_powerset _), ← add_sum_erase _ _ (empty_mem_powerset _)] at h1
  simpa only [image_empty, compl_empty, sdiff_empty, add_right_inj] using h1
private lemma image_orderIsoOfFin {n d : ℕ} (A : Finset (Fin n)) (hd : A.card = d) :
    univ.image (fun a : Fin d ↦ ((A.orderIsoOfFin hd) a).1) = A := by
  ext i; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ ((A.orderIsoOfFin hd) a).2, fun hi ↦ ⟨(A.orderIsoOfFin hd).symm ⟨i, hi⟩,
    congrArg Subtype.val ((A.orderIsoOfFin hd).apply_symm_apply ⟨i, hi⟩)⟩⟩

private lemma integral_pi_image_split [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    [SigmaFinite σ] {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k) (hm : Iᶜ.card = m)
    (H : Finset S → Finset S → ℝ)
    (hInt : Integrable (fun p : (Fin k → S) × (Fin m → S) ↦ H (univ.image p.1) (univ.image p.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ))) :
    Integrable (fun z : Fin n → S ↦ H (I.image z) (Iᶜ.image z)) (Measure.pi fun _ : Fin n ↦ σ) ∧
      ∫ z : Fin n → S, H (I.image z) (Iᶜ.image z) ∂Measure.pi (fun _ : Fin n ↦ σ) =
        ∫ p : (Fin k → S) × (Fin m → S), H (univ.image p.1) (univ.image p.2)
          ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) := by
  let π : Fin k ⊕ Fin m ≃ Fin n :=
    ((I.orderIsoOfFin hk).toEquiv.sumCongr
      ((Iᶜ.orderIsoOfFin hm).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ mem_compl))).trans
      (Equiv.Set.sumCompl (I : Set (Fin n)))
  let Φe : (Fin n → S) ≃ᵐ (Fin k → S) × (Fin m → S) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ S) π).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ S))
  have hmp : MeasurePreserving Φe (Measure.pi fun _ : Fin n ↦ σ)
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ σ)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ σ) π).symm
  have hfst (z : Fin n → S) : univ.image (Φe z).1 = I.image z := by
    rw [← image_orderIsoOfFin I hk, image_image]; rfl
  have hsnd (z : Fin n → S) : univ.image (Φe z).2 = Iᶜ.image z := by
    rw [← image_orderIsoOfFin Iᶜ hm, image_image]; rfl
  let g (p : (Fin k → S) × (Fin m → S)) : ℝ := H (univ.image p.1) (univ.image p.2)
  rw [show (fun z : Fin n → S ↦ H (I.image z) (Iᶜ.image z)) = g ∘ Φe by ext z; simp [g, hfst, hsnd]]
  exact ⟨(hmp.integrable_comp_emb Φe.measurableEmbedding).mpr hInt,
    hmp.integral_comp Φe.measurableEmbedding g⟩

private lemma integral_mayerK_fubini [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    [SigmaFinite σ] (Φ : S → S → WithTop ℝ) (β : ℝ) (x₁ : S) (T : Finset S → Finset S → ℝ)
    (G : Finset S → Finset S) {m k : ℕ} (I : Finset (Fin m)) (hk : I.card = k)
    (hInt : Integrable (fun p : (Fin k → S) × (Fin (m - k) → S) ↦
      mayerK Φ β x₁ (univ.image p.1) * T (G (univ.image p.1)) (univ.image p.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin (m - k) ↦ σ))) :
    Integrable (fun z : Fin m → S ↦ mayerK Φ β x₁ (I.image z) * T (G (I.image z)) (Iᶜ.image z))
      (Measure.pi fun _ : Fin m ↦ σ) ∧
    ∫ z : Fin m → S, mayerK Φ β x₁ (I.image z) * T (G (I.image z)) (Iᶜ.image z)
        ∂Measure.pi (fun _ : Fin m ↦ σ) =
      ∫ y : Fin k → S, mayerK Φ β x₁ (univ.image y) *
        integratedVirialKernel σ T (G (univ.image y)) (m - k) ∂Measure.pi (fun _ : Fin k ↦ σ) := by
  have hsp := integral_pi_image_split σ I hk (by rw [card_compl, Fintype.card_fin, hk])
    (fun ξ θ ↦ mayerK Φ β x₁ ξ * T (G ξ) θ) hInt
  refine ⟨hsp.1, hsp.2.trans ?_⟩; rw [MeasureTheory.integral_prod _ hInt]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [integral_const_mul, integratedVirialKernel_def])

private lemma sum_powerset_fin_eq_choose {m : ℕ} {φ : Finset (Fin m) → ℝ} {g : ℕ → ℝ}
    (h : ∀ k ∈ range (m + 1), ∀ I : Finset (Fin m), I.card = k → φ I = g k) :
    ∑ I ∈ (univ : Finset (Fin m)).powerset, φ I = ∑ k ∈ range (m + 1), (m.choose k : ℝ) * g k := by
  have hpart : (univ : Finset (Fin m)).powerset =
      (range (m + 1)).biUnion (fun k ↦ (univ : Finset (Fin m)).powersetCard k) := by
    ext I; simp [I.card_le_univ.trans_eq (Fintype.card_fin m)]
  have hdisj : Set.PairwiseDisjoint (range (m + 1) : Set ℕ)
      (fun k ↦ (univ : Finset (Fin m)).powersetCard k) := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
  rw [hpart, sum_biUnion hdisj]; refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_congr rfl fun I hIk ↦ h k hk I (mem_powersetCard.mp hIk).2, sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_powerset_erase_empty_fin_eq_choose {m : ℕ} {φ : Finset (Fin m) → ℝ} {g : ℕ → ℝ}
    (h : ∀ k ∈ Icc 1 m, ∀ I : Finset (Fin m), I.card = k → φ I = g k) :
    ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅, φ J =
      ∑ l ∈ Icc 1 m, (m.choose l : ℝ) * g l := by
  have h0 : range (m + 1) = insert 0 (Icc 1 m) := by ext l; simp; omega
  have htot := sum_powerset_fin_eq_choose (m := m) (φ := φ)
    (g := fun l ↦ if l = 0 then φ ∅ else g l) fun l hl J hJc ↦ by
      split_ifs with hl0
      · subst hl0; rw [card_eq_zero.mp hJc]
      · exact h l (mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (mem_range.mp hl)⟩) J hJc
  rw [← add_sum_erase _ _ (empty_mem_powerset _), h0, sum_insert (by simp)] at htot
  simp only [Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, one_mul] at htot
  have hrhs : (∑ x ∈ Icc 1 m, (m.choose x : ℝ) * (if x = 0 then φ ∅ else g x)) =
      ∑ l ∈ Icc 1 m, (m.choose l : ℝ) * g l :=
    sum_congr rfl fun l hl ↦ by rw [ite_eq_right_iff.mpr fun h0' ↦ by have := mem_Icc.mp hl; omega]
  linarith

/-- **Nonlinear recurrence relation for the integrated virial kernel `T̂(η | n)`**. -/
theorem integratedVirialKernel_recurrence [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
    (T : Finset S → Finset S → ℝ) {η : Finset S} {x₁ : S} (hx₁ : x₁ ∈ η) (n : ℕ)
    (hT : SatisfiesVirialRecurrence Φ β ϱ T)
    (hint_lin : ∀ k ≤ n, Integrable (fun p : (Fin k → S) × (Fin (n - k) → S) ↦
      mayerK Φ β x₁ (univ.image p.1) * T (η.erase x₁ ∪ univ.image p.1) (univ.image p.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin (n - k) ↦ σ)))
    (hint_T : ∀ m < n, Integrable (fun v : Fin m → S ↦ T η (univ.image v))
      (Measure.pi fun _ : Fin m ↦ σ))
    (hint_nonlin : ∀ k ∈ Icc 1 n, ∀ l ∈ Icc 1 k, Integrable
      (fun w : (Fin l → S) × (Fin (k - l) → S) ↦
        mayerK Φ β x₁ (univ.image w.1) * T (univ.image w.1) (univ.image w.2))
      ((Measure.pi fun _ : Fin l ↦ σ).prod (Measure.pi fun _ : Fin (k - l) ↦ σ))) :
    integratedVirialKernel σ T η n =
      ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∫ y : Fin k → S, mayerK Φ β x₁ (univ.image y) *
          integratedVirialKernel σ T (η.erase x₁ ∪ univ.image y) (n - k)
          ∂Measure.pi (fun _ : Fin k ↦ σ)) -
        ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * ∑ l ∈ Icc 1 k, (k.choose l : ℝ) *
          (∫ y : Fin l → S, mayerK Φ β x₁ (univ.image y) * integratedVirialKernel σ T η (n - k) *
            integratedVirialKernel σ T (univ.image y) (k - l) ∂Measure.pi (fun _ : Fin l ↦ σ)) := by
  rcases (satisfiesVirialRecurrence_iff.mp hT) with ⟨_, _, _, hrec⟩
  let c₀ : ℝ := ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁))
  let H₁ (ξ θ : Finset S) : ℝ := mayerK Φ β x₁ ξ * T (η.erase x₁ ∪ ξ) θ
  let fNL (ξ : Finset S) : ℝ := ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * T ζ (ξ \ ζ)
  let H₂ (ξ θ : Finset S) : ℝ := T η θ * fNL ξ
  have hae_rec : (fun z : Fin n → S ↦ T η (univ.image z)) =ᵐ[Measure.pi fun _ : Fin n ↦ σ]
      fun z ↦ c₀ * (∑ I ∈ (univ : Finset (Fin n)).powerset, H₁ (I.image z) (Iᶜ.image z)) -
        ∑ I ∈ (univ : Finset (Fin n)).powerset.erase ∅, H₂ (I.image z) (Iᶜ.image z) := by
    filter_upwards [ae_injective_pi σ n, ae_disjoint_image_univ σ η n] with z hz_inj hz_disj
    rw [hrec η (univ.image z) hz_disj x₁ hx₁, sum_powerset_image_univ hz_inj H₁,
      sum_powerset_erase_empty_image_univ hz_inj H₂]
  have hfNL_eval (k : ℕ) (hk : k ∈ Icc 1 n) :
      Integrable (fun u : Fin k → S ↦ fNL (univ.image u)) (Measure.pi fun _ : Fin k ↦ σ) ∧
      ∫ u : Fin k → S, fNL (univ.image u) ∂Measure.pi (fun _ : Fin k ↦ σ) =
        ∑ l ∈ Icc 1 k, (k.choose l : ℝ) * ∫ y : Fin l → S, mayerK Φ β x₁ (univ.image y) *
          integratedVirialKernel σ T (univ.image y) (k - l) ∂Measure.pi (fun _ : Fin l ↦ σ) := by
    have hae_u : (fun u : Fin k → S ↦ ∑ J ∈ (univ : Finset (Fin k)).powerset.erase ∅,
          mayerK Φ β x₁ (J.image u) * T (J.image u) (Jᶜ.image u)) =ᵐ[
        Measure.pi fun _ : Fin k ↦ σ] fun u ↦ fNL (univ.image u) :=
      (ae_injective_pi σ k).mono fun u hu ↦
        (sum_powerset_erase_empty_image_univ hu (fun ζ τ ↦ mayerK Φ β x₁ ζ * T ζ τ)).symm
    have hJ_int (J : Finset (Fin k)) (hJm : J ∈ (univ : Finset (Fin k)).powerset.erase ∅) :
        Integrable (fun u : Fin k → S ↦ mayerK Φ β x₁ (J.image u) * T (J.image u) (Jᶜ.image u))
          (Measure.pi fun _ : Fin k ↦ σ) :=
      (integral_mayerK_fubini σ Φ β x₁ T id J rfl (hint_nonlin k hk J.card (mem_Icc.mpr
        ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hJm)),
          J.card_le_univ.trans_eq (Fintype.card_fin k)⟩))).1
    refine ⟨(integrable_sum_finset _ hJ_int).congr hae_u, ?_⟩
    rw [integral_congr_ae hae_u.symm, integral_finsetSum _ hJ_int]
    exact sum_powerset_erase_empty_fin_eq_choose fun l hl J hJc ↦
      (integral_mayerK_fubini σ Φ β x₁ T id J hJc (hint_nonlin k hk l hl)).2
  have hI_nonlin {k : ℕ} (hk : k ∈ Icc 1 n) (I : Finset (Fin n)) (hIc : I.card = k) :
      Integrable (fun z : Fin n → S ↦ H₂ (I.image z) (Iᶜ.image z)) (Measure.pi fun _ : Fin n ↦ σ) ∧
      ∫ z : Fin n → S, H₂ (I.image z) (Iᶜ.image z) ∂Measure.pi (fun _ : Fin n ↦ σ) =
        ∑ l ∈ Icc 1 k, (k.choose l : ℝ) * ∫ y : Fin l → S, mayerK Φ β x₁ (univ.image y) *
          integratedVirialKernel σ T η (n - k) *
          integratedVirialKernel σ T (univ.image y) (k - l) ∂Measure.pi (fun _ : Fin l ↦ σ) := by
    have hcomm : (fun p : (Fin k → S) × (Fin (n - k) → S) ↦ H₂ (univ.image p.1) (univ.image p.2)) =
        fun p ↦ fNL (univ.image p.1) * T η (univ.image p.2) := by ext p; simp [H₂, mul_comm]
    have hsp := integral_pi_image_split σ I hIc (by rw [card_compl, Fintype.card_fin, hIc]) H₂
      (hcomm ▸ (hfNL_eval k hk).1.mul_prod (hint_T (n - k) (by have := mem_Icc.mp hk; omega)))
    refine ⟨hsp.1, hsp.2.trans ?_⟩
    rw [hcomm, integral_prod_mul (fun u : Fin k → S ↦ fNL (univ.image u))
      (fun v : Fin (n - k) → S ↦ T η (univ.image v)), ← integratedVirialKernel_def,
      (hfNL_eval k hk).2, sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_; rw [mul_assoc, ← integral_mul_const]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))
  have hlin_int (I : Finset (Fin n)) (_ : I ∈ (univ : Finset (Fin n)).powerset) :
      Integrable (fun z : Fin n → S ↦ H₁ (I.image z) (Iᶜ.image z)) (Measure.pi fun _ : Fin n ↦ σ) :=
    (integral_mayerK_fubini σ Φ β x₁ T (η.erase x₁ ∪ ·) I rfl
      (hint_lin I.card (I.card_le_univ.trans_eq (Fintype.card_fin n)))).1
  have hnonlin_int (I : Finset (Fin n)) (hIm : I ∈ (univ : Finset (Fin n)).powerset.erase ∅) :
      Integrable (fun z : Fin n → S ↦ H₂ (I.image z) (Iᶜ.image z)) (Measure.pi fun _ : Fin n ↦ σ) :=
    (hI_nonlin (mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hIm)),
      I.card_le_univ.trans_eq (Fintype.card_fin n)⟩) I rfl).1
  rw [integratedVirialKernel_def, integral_congr_ae hae_rec,
    integral_sub ((integrable_sum_finset _ hlin_int).const_mul c₀)
      (integrable_sum_finset _ hnonlin_int),
    integral_const_mul, integral_finsetSum _ hlin_int, integral_finsetSum _ hnonlin_int]
  congr 1
  · exact congrArg (c₀ * ·) (sum_powerset_fin_eq_choose fun k hk I hIc ↦
      (integral_mayerK_fubini σ Φ β x₁ T (η.erase x₁ ∪ ·) I hIc
        (hint_lin k (Nat.lt_succ_iff.mp (mem_range.mp hk)))).2)
  · exact sum_powerset_erase_empty_fin_eq_choose fun k hk I hIc ↦ (hI_nonlin hk I hIc).2

end IntegratedVirialKernel

end Papers.arxiv_2205_07095
