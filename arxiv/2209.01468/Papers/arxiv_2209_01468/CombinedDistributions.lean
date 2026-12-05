module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_01468.ContinuousDistributions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Expanding the Search Space with Combined Inverse-Scale Distributions

Formalizes Section 4.5 (`Expanding the Search Space with Combined PDFs`, `main.tex:664–814`) of
Meisam Mohammady, *Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`):
- Corollary 4.15 (`\label{thm:mgffin}`, Eq. `\label{mgffin}`): `combined_rv_usefulness`,
  `combined_rv_optimal_usefulness_eq`, and `combined_rv_dp_feasible_usefulness_eq`.
- Equations `\label{objboth}`, $\mathsf{N}$, $\mathsf{D}$, and Algorithm 1
  (`\label{alg:analyst-actions1}`): `threeComponentNumerator`, `threeComponentDenominator`,
  `threeComponentPrivacyParam`, `threeComponentUsefulness`, `threeComponentLagrangian`,
  `threeComponent_combinedRandLaplacePrivacyParam_eq`, `threeComponent_randLaplace_isPureDP`, and
  `threeComponent_randLaplace_isUseful`.
- Intended-domain joint non-vacuity witness on `Fin 2 → Bool`:
  `exists_threeComponent_randLaplace_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_01468

/-! ### Optimal utility for combined independent random variables (Corollary 4.15) -/

section OptimalCombinedUtility

/-- **Usefulness of a linear combination of independent inverse scales** (Corollary 4.15,
`\label{thm:mgffin}`): if $X_1, \dots, X_n$ are mutually independent real random variables and
$Y = \sum_{i=1}^n a_i X_i > 0$ almost surely, then for every $\gamma \ge 0$, the Randomized DP
Laplace mechanism with inverse-scale law $P \circ Y^{-1}$ is
$\bigl(\gamma, \prod_{i=1}^n M_{X_i}(-a_i \gamma)\bigr)$-useful. -/
theorem combined_rv_usefulness {D Ω : Type*} [MeasurableSpace Ω] (q : D → ℝ)
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (a : Fin n → ℝ)
    (h_indep : iIndepFun X P) (h_meas : ∀ i, Measurable (X i))
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i * X i ω) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsUseful q (randLaplaceMechanism q (P.map fun ω ↦ ∑ i : Fin n, a i * X i ω)) γ
      (∏ i : Fin n, mgf (X i) P (-a i * γ)) := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin n, a i * X i ω
  have hY : Measurable Y :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (h_meas i).const_mul (a i)
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hu := randLaplaceMechanism_isUseful q
    ((ae_map_iff hY.aemeasurable measurableSet_Ioi).mpr hpos) hγ
  have hmgf : mgf id (P.map Y) (-γ) = ∏ i : Fin n, mgf (X i) P (-a i * γ) := by
    rw [ProbabilityTheory.mgf_id_map hY.aemeasurable, mgf_linearCombination a h_indep h_meas (-γ)]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (mgf (X i) P) (by ring)
  rwa [hmgf] at hu

/-- **Constrained usefulness maximization for combined independent random variables**
(Corollary 4.15, Eq. `\label{mgffin}`): over any nonempty feasible set $S$ on which
$(a, u) \mapsto \prod_{i=1}^n M_{X_u(i)}(-a_i \gamma)$ is bounded below,
$\sup_{(a, u) \in S} \bigl(1 - \prod_{i=1}^n M_{X_u(i)}(-a_i \gamma)\bigr) =
1 - \inf_{(a, u) \in S} \prod_{i=1}^n M_{X_u(i)}(-a_i \gamma)$. -/
theorem combined_rv_optimal_usefulness_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : ι → Fin n → Ω → ℝ)
    (S : Set ((Fin n → ℝ) × ι)) (γ : ℝ) (hS : S.Nonempty)
    (hbdd : BddBelow
      ((fun p : (Fin n → ℝ) × ι ↦ ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) '' S)) :
    sSup ((fun p : (Fin n → ℝ) × ι ↦
      1 - ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) '' S) =
      1 - sInf ((fun p : (Fin n → ℝ) × ι ↦
        ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) '' S) := by
  set T : Set ℝ := (fun p : (Fin n → ℝ) × ι ↦ ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) '' S
  have hT : T.Nonempty := hS.image _
  have himg : (fun p : (Fin n → ℝ) × ι ↦ 1 - ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) '' S =
      (fun x : ℝ ↦ 1 - x) '' T := by ext y; simp [T]
  rw [himg]
  have hbdd_above : BddAbove ((fun x : ℝ ↦ 1 - x) '' T) := by
    rcases hbdd with ⟨m, hm⟩
    exact ⟨1 - m, by rintro y ⟨x, hx, rfl⟩; linarith [hm hx]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hT.image _) ?_; rintro y ⟨x, hx, rfl⟩; linarith [csInf_le hbdd hx]
  · have hle : 1 - sSup ((fun x : ℝ ↦ 1 - x) '' T) ≤ sInf T :=
      le_csInf hT fun x hx ↦ by linarith [le_csSup hbdd_above ⟨x, hx, rfl⟩]
    linarith

/-- Specialization of `combined_rv_optimal_usefulness_eq` to the Corollary 4.4 pure
$\varepsilon$-differential privacy feasible locus
$\{(a, u) \mid \varepsilon_{\mathrm{comb}}(P, X_u, a, \Delta q) = \varepsilon\}$. -/
theorem combined_rv_dp_feasible_usefulness_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : ι → Fin n → Ω → ℝ) (Δq ε γ : ℝ)
    (hS : {p : (Fin n → ℝ) × ι |
      combinedRandLaplacePrivacyParam P (fun i ↦ X p.2 i) p.1 Δq = ε}.Nonempty)
    (hbdd : BddBelow ((fun p : (Fin n → ℝ) × ι ↦ ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) ''
      {p : (Fin n → ℝ) × ι |
        combinedRandLaplacePrivacyParam P (fun i ↦ X p.2 i) p.1 Δq = ε})) :
    sSup ((fun p : (Fin n → ℝ) × ι ↦
      1 - ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) ''
      {p : (Fin n → ℝ) × ι |
        combinedRandLaplacePrivacyParam P (fun i ↦ X p.2 i) p.1 Δq = ε}) =
      1 - sInf ((fun p : (Fin n → ℝ) × ι ↦
        ∏ i : Fin n, mgf (X p.2 i) P (-p.1 i * γ)) ''
        {p : (Fin n → ℝ) × ι |
          combinedRandLaplacePrivacyParam P (fun i ↦ X p.2 i) p.1 Δq = ε}) :=
  combined_rv_optimal_usefulness_eq P X _ γ hS hbdd

end OptimalCombinedUtility

/-! ### Three-distribution Gamma--Uniform--Truncated-Gaussian combination (Algorithm 1) -/

section ThreeComponentCombination

/-- Numerator $\mathsf{N}$ in Equation `\label{objboth}` (`main.tex:700`). -/
noncomputable def threeComponentNumerator (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) : ℝ :=
  a₁ * (k * θ) + a₂ * ((aᵤ + bᵤ) / 2) +
    a₃ * (μ + σ * (stdNormalPDF ((aₙ - μ) / σ) - stdNormalPDF ((bₙ - μ) / σ)) /
      (stdNormalCDF ((bₙ - μ) / σ) - stdNormalCDF ((aₙ - μ) / σ)))

lemma threeComponentNumerator_def (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) :
    threeComponentNumerator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ =
      a₁ * (k * θ) + a₂ * ((aᵤ + bᵤ) / 2) +
        a₃ * (μ + σ * (stdNormalPDF ((aₙ - μ) / σ) - stdNormalPDF ((bₙ - μ) / σ)) /
          (stdNormalCDF ((bₙ - μ) / σ) - stdNormalCDF ((aₙ - μ) / σ))) := rfl

@[simp, grind =]
lemma threeComponentNumerator_apply (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) :
    threeComponentNumerator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ =
      a₁ * (k * θ) + a₂ * ((aᵤ + bᵤ) / 2) +
        a₃ * (μ + σ * (stdNormalPDF ((aₙ - μ) / σ) - stdNormalPDF ((bₙ - μ) / σ)) /
          (stdNormalCDF ((bₙ - μ) / σ) - stdNormalCDF ((aₙ - μ) / σ))) := rfl

/-- Denominator $\mathsf{D}$ in Equation `\label{objboth}` (`main.tex:703`). -/
noncomputable def threeComponentDenominator (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) : ℝ :=
  a₁ * deriv (mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹)) (-a₁ * Δq) *
    mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
    mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
  a₂ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
    deriv (mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ)) (-a₂ * Δq) *
    mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
  a₃ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
    mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
    deriv (mgf id (truncatedGaussianMeasure μ σ aₙ bₙ)) (-a₃ * Δq)

lemma threeComponentDenominator_def (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) :
    threeComponentDenominator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq =
      a₁ * deriv (mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹)) (-a₁ * Δq) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
      a₂ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
        deriv (mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ)) (-a₂ * Δq) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
      a₃ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
        deriv (mgf id (truncatedGaussianMeasure μ σ aₙ bₙ)) (-a₃ * Δq) := rfl

@[simp, grind =]
lemma threeComponentDenominator_apply (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) :
    threeComponentDenominator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq =
      a₁ * deriv (mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹)) (-a₁ * Δq) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
      a₂ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
        deriv (mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ)) (-a₂ * Δq) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * Δq) +
      a₃ * mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * Δq) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * Δq) *
        deriv (mgf id (truncatedGaussianMeasure μ σ aₙ bₙ)) (-a₃ * Δq) := rfl

/-- Pure differential privacy budget $\ln(\mathsf{N} / \mathsf{D})$ (`main.tex:696–704`). -/
noncomputable def threeComponentPrivacyParam (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) : ℝ :=
  Real.log (threeComponentNumerator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ /
    threeComponentDenominator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq)

lemma threeComponentPrivacyParam_def (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) :
    threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq =
      Real.log (threeComponentNumerator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ /
        threeComponentDenominator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq) := rfl

@[simp, grind =]
lemma threeComponentPrivacyParam_apply (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ) :
    threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq =
      Real.log (threeComponentNumerator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ /
        threeComponentDenominator a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq) := rfl

/-- Usefulness probability $1 - M_{\Gamma}(-a_1 \gamma) M_U(-a_2 \gamma)
M_{\mathcal{N}^T}(-a_3 \gamma)$ at error tolerance $\gamma$. -/
noncomputable def threeComponentUsefulness (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ : ℝ) : ℝ :=
  1 - mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
    mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
    mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ)

lemma threeComponentUsefulness_def (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ : ℝ) :
    threeComponentUsefulness a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ =
      1 - mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) := rfl

@[simp, grind =]
lemma threeComponentUsefulness_apply (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ : ℝ) :
    threeComponentUsefulness a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ =
      1 - mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) := rfl

/-- Lagrange multiplier objective $\mathcal{L}$ in Equation `\label{objboth}`
(`main.tex:693–697`). -/
noncomputable def threeComponentLagrangian
    (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ Δq ε lam : ℝ) : ℝ :=
  mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
    mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
    mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) +
    lam * (threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq - ε)

lemma threeComponentLagrangian_def (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ Δq ε lam : ℝ) :
    threeComponentLagrangian a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ Δq ε lam =
      mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) +
        lam * (threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq - ε) := rfl

@[simp, grind =]
lemma threeComponentLagrangian_apply (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ Δq ε lam : ℝ) :
    threeComponentLagrangian a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ Δq ε lam =
      mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) +
        lam * (threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq - ε) := rfl

/-- Product probability measure $\Gamma(k, \theta) \otimes U(a_u, b_u) \otimes
\mathcal{N}^T(\mu, \sigma, a_n, b_n)$ on $(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
noncomputable def threeComponentProductMeasure (k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  ((ProbabilityTheory.gammaMeasure k θ⁻¹).prod
    (TauCeti.Probability.uniformMeasure aᵤ bᵤ)).prod
    (truncatedGaussianMeasure μ σ aₙ bₙ)

lemma threeComponentProductMeasure_def (k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) :
    threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ =
      ((ProbabilityTheory.gammaMeasure k θ⁻¹).prod
        (TauCeti.Probability.uniformMeasure aᵤ bᵤ)).prod
        (truncatedGaussianMeasure μ σ aₙ bₙ) := rfl

@[simp, grind =]
lemma threeComponentProductMeasure_apply (k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ) :
    threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ =
      ((ProbabilityTheory.gammaMeasure k θ⁻¹).prod
        (TauCeti.Probability.uniformMeasure aᵤ bᵤ)).prod
        (truncatedGaussianMeasure μ σ aₙ bₙ) := rfl

/-- Linear combination $1/b_r = a_1 X_1 + a_2 X_2 + a_3 X_3$ on $(\mathbb{R} \times \mathbb{R})
\times \mathbb{R}$ (`Algorithm 1`, line 807). -/
def threeComponentInvScale (a₁ a₂ a₃ : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  a₁ * ω.1.1 + a₂ * ω.1.2 + a₃ * ω.2

lemma threeComponentInvScale_def (a₁ a₂ a₃ : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    threeComponentInvScale a₁ a₂ a₃ ω = a₁ * ω.1.1 + a₂ * ω.1.2 + a₃ * ω.2 := rfl

@[simp, grind =]
lemma threeComponentInvScale_apply (a₁ a₂ a₃ : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    threeComponentInvScale a₁ a₂ a₃ ω = a₁ * ω.1.1 + a₂ * ω.1.2 + a₃ * ω.2 := rfl

/-- Coordinate projections $(X_1, X_2, X_3)$ on
$(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
noncomputable def threeComponentVars : Fin 3 → (ℝ × ℝ) × ℝ → ℝ :=
  ![fun ω ↦ ω.1.1, fun ω ↦ ω.1.2, fun ω ↦ ω.2]

lemma threeComponentVars_def :
    threeComponentVars = ![fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1, fun ω ↦ ω.1.2, fun ω ↦ ω.2] := rfl

@[simp, grind =]
lemma threeComponentVars_apply (i : Fin 3) (ω : (ℝ × ℝ) × ℝ) :
    threeComponentVars i ω = (![fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1, fun ω ↦ ω.1.2, fun ω ↦ ω.2] i) ω :=
  rfl

private lemma measurable_threeComponentVars (i : Fin 3) : Measurable (threeComponentVars i) := by
  fin_cases i <;> dsimp [threeComponentVars] <;> fun_prop

private lemma map_threeComponentVars (ν₁ ν₂ ν₃ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    ∀ i : Fin 3, ((ν₁.prod ν₂).prod ν₃).map (threeComponentVars i) = ![ν₁, ν₂, ν₃] i := by
  intro i; fin_cases i
  · change ((ν₁.prod ν₂).prod ν₃).map (Prod.fst ∘ Prod.fst) = ν₁
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · change ((ν₁.prod ν₂).prod ν₃).map (Prod.snd ∘ Prod.fst) = ν₂
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  · change ((ν₁.prod ν₂).prod ν₃).map Prod.snd = ν₃
    rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_threeComponentVars (ν₁ ν₂ ν₃ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    iIndepFun threeComponentVars ((ν₁.prod ν₂).prod ν₃) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (measurable_threeComponentVars i).aemeasurable).mpr ?_
  refine (Measure.pi_eq
    (μ := fun i ↦ Measure.map (threeComponentVars i) ((ν₁.prod ν₂).prod ν₃))
    fun s hs ↦ ?_).symm
  rw [Measure.map_apply (Measurable.of_eval measurable_threeComponentVars)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun ω i ↦ threeComponentVars i ω) ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
    ext ω; simp [Fin.forall_fin_succ, threeComponentVars, and_assoc]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  simp [map_threeComponentVars]

private lemma mgf_threeComponentVars (ν₁ ν₂ ν₃ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] (i : Fin 3) :
    mgf (threeComponentVars i) ((ν₁.prod ν₂).prod ν₃) = mgf id (![ν₁, ν₂, ν₃] i) := by
  rw [← map_threeComponentVars ν₁ ν₂ ν₃ i,
    ProbabilityTheory.mgf_id_map (measurable_threeComponentVars i).aemeasurable]

private lemma integrableExpSet_id_truncatedGaussianMeasure {μ σ a b : ℝ} :
    integrableExpSet id (truncatedGaussianMeasure μ σ a b) = Set.univ := by
  ext t; refine iff_of_true ?_ trivial
  have hcont_pdf : Continuous fun x : ℝ ↦ stdNormalPDF ((x - μ) / σ) /
      (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ))) := by
    rw [show stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 from funext stdNormalPDF_def,
      ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hmeas_pdf : Measurable (truncatedGaussianPDFReal μ σ a b) :=
    Measurable.ite measurableSet_Icc hcont_pdf.measurable measurable_const
  let dom : ℝ → ℝ := (Set.Icc a b).indicator fun x : ℝ ↦
    |stdNormalPDF ((x - μ) / σ) /
      (σ * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)))| * Real.exp (t * id x)
  have hdom : Integrable dom :=
    ((hcont_pdf.abs.mul (by fun_prop)).continuousOn.integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  rw [integrableExpSet, Set.mem_ofPred_eq, truncatedGaussianMeasure_def,
    integrable_withDensity_iff hmeas_pdf.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hdom.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hmeas_pdf.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [dom]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), truncatedGaussianPDFReal_def]
  split_ifs with hx
  · rw [Set.indicator_of_mem hx, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm,
      ENNReal.toReal_ofReal']
    exact mul_le_mul_of_nonneg_right
      (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le
  · simp [Set.indicator_of_notMem hx]

private lemma isProbabilityMeasure_threeComponent_components
    {k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (habᵤ : aᵤ < bᵤ)
    (hσ : 0 < σ) (habₙ : aₙ < bₙ) :
    IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k θ⁻¹) ∧
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure aᵤ bᵤ) ∧
      IsProbabilityMeasure (truncatedGaussianMeasure μ σ aₙ bₙ) :=
  ⟨ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk (inv_pos.mpr hθ),
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure habᵤ,
    isProbabilityMeasure_truncatedGaussianMeasure hσ habₙ⟩

private lemma ae_pos_threeComponentProductMeasure
    {a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha_pos : 0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃)
    (hk : 0 < k) (hθ : 0 < θ) (haᵤ : 0 ≤ aᵤ) (habᵤ : aᵤ < bᵤ)
    (hσ : 0 < σ) (haₙ : 0 ≤ aₙ) (habₙ : aₙ < bₙ) :
    IsProbabilityMeasure (threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ) ∧
      ∀ᵐ ω ∂threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ,
        0 < threeComponentInvScale a₁ a₂ a₃ ω := by
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_threeComponent_components (μ := μ) hk hθ habᵤ hσ habₙ
  have hpos₂ : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure aᵤ bᵤ, 0 < u := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
    exact lt_of_le_of_lt haᵤ hu.1
  have hpos₃ : ∀ᵐ u ∂truncatedGaussianMeasure μ σ aₙ bₙ, 0 < u := by
    have hcompl : truncatedGaussianMeasure μ σ aₙ bₙ (Set.Ioc aₙ bₙ)ᶜ = 0 := by
      rw [truncatedGaussianMeasure_def, withDensity_apply _ measurableSet_Ioc.compl]
      have hunion : (Set.Ioc aₙ bₙ)ᶜ = {aₙ} ∪ (Set.Icc aₙ bₙ)ᶜ := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_union,
          Set.mem_singleton_iff]; grind
      rw [hunion, lintegral_union measurableSet_Icc.compl
          (Set.disjoint_singleton_left.mpr (by simp [habₙ.le])),
        lintegral_singleton, measure_singleton, mul_zero, zero_add,
        setLIntegral_congr_fun (g := fun _ : ℝ ↦ (0 : ℝ≥0∞)) measurableSet_Icc.compl
          (fun x hx ↦ by
            rw [truncatedGaussianPDFReal_def,
              ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hx hmem)), ENNReal.ofReal_zero]),
        lintegral_zero]
    filter_upwards [ae_iff.mpr hcompl] with u hu; exact lt_of_le_of_lt haₙ hu.1
  refine ⟨by rw [threeComponentProductMeasure_def]; infer_instance, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_gammaMeasure k θ⁻¹)),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hpos₂),
    Measure.quasiMeasurePreserving_snd.ae hpos₃] with ω hω₁ hω₂ hω₃
  rw [threeComponentInvScale_def]
  rcases ha_pos with h | h | h <;> nlinarith

/-- Equivalence between `combinedRandLaplacePrivacyParam` on the three-component product space and
`threeComponentPrivacyParam` (`main.tex:696–704`). -/
theorem threeComponent_combinedRandLaplacePrivacyParam_eq
    (a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ)
    (hk : 0 < k) (hθ : 0 < θ) (habᵤ : aᵤ < bᵤ) (hσ : 0 < σ) (habₙ : aₙ < bₙ) :
    combinedRandLaplacePrivacyParam (threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ)
      threeComponentVars ![a₁, a₂, a₃] Δq =
      threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq := by
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_threeComponent_components (μ := μ) hk hθ habᵤ hσ habₙ
  have hint : ∀ i : Fin 3, ∫ ω, threeComponentVars i ω
      ∂threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ =
      ∫ u, u ∂(![ProbabilityTheory.gammaMeasure k θ⁻¹,
        TauCeti.Probability.uniformMeasure aᵤ bᵤ, truncatedGaussianMeasure μ σ aₙ bₙ] i) := by
    intro i; rw [threeComponentProductMeasure_def, ← map_threeComponentVars _ _ _ i]
    exact (integral_map (measurable_threeComponentVars i).aemeasurable
      aestronglyMeasurable_id).symm
  have hmgf : ∀ i : Fin 3, mgf (threeComponentVars i)
      (((ProbabilityTheory.gammaMeasure k θ⁻¹).prod
        (TauCeti.Probability.uniformMeasure aᵤ bᵤ)).prod
        (truncatedGaussianMeasure μ σ aₙ bₙ)) =
      mgf id (![ProbabilityTheory.gammaMeasure k θ⁻¹,
        TauCeti.Probability.uniformMeasure aᵤ bᵤ, truncatedGaussianMeasure μ σ aₙ bₙ] i) :=
    fun i ↦ by rw [← map_threeComponentVars _ _ _ i,
      ProbabilityTheory.mgf_id_map (measurable_threeComponentVars i).aemeasurable]
  rw [combinedRandLaplacePrivacyParam_def, threeComponentPrivacyParam_def,
    threeComponentNumerator_def, threeComponentDenominator_def]
  congr 1
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hint 0, hint 1, hint 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
  rw [TauCeti.Probability.integral_id_gammaMeasure hk (inv_pos.mpr hθ), div_inv_eq_mul,
    TauCeti.Probability.integral_id_uniformMeasure habᵤ,
    integral_id_truncatedGaussianMeasure hσ habₙ,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    threeComponentProductMeasure_def, hmgf 0, hmgf 1, hmgf 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
  ring

/-- **Pure differential privacy of Algorithm 1**
(`\label{alg:analyst-actions1}`, `main.tex:785–813`). -/
theorem threeComponent_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha_pos : 0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃)
    (hk : 0 < k) (hθ : 0 < θ) (haᵤ : 0 ≤ aᵤ) (habᵤ : aᵤ < bᵤ)
    (hσ : 0 < σ) (haₙ : 0 ≤ aₙ) (habₙ : aₙ < bₙ) (hΔq : 0 ≤ Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj
      (randLaplaceMechanism q
        ((threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ).map
          (threeComponentInvScale a₁ a₂ a₃)))
      (threeComponentPrivacyParam a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  obtain ⟨_, hpos⟩ := ae_pos_threeComponentProductMeasure (μ := μ)
    ha₁ ha₂ ha₃ ha_pos hk hθ haᵤ habᵤ hσ haₙ habₙ
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_threeComponent_components (μ := μ) hk hθ habᵤ hσ habₙ
  have hsum_eq : (fun ω ↦ ∑ i : Fin 3, ![a₁, a₂, a₃] i * threeComponentVars i ω) =
      threeComponentInvScale a₁ a₂ a₃ := by
    ext ω; rw [Fin.sum_univ_three, threeComponentInvScale_def]; simp [threeComponentVars]
  have hint_nonpos : ∀ i : Fin 3, ∀ t : ℝ, t ≤ 0 →
      t ∈ interior (integrableExpSet (threeComponentVars i)
        (threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ)) := by
    intro i t ht
    have heq : integrableExpSet (threeComponentVars i)
        (threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ) =
        integrableExpSet id (![ProbabilityTheory.gammaMeasure k θ⁻¹,
          TauCeti.Probability.uniformMeasure aᵤ bᵤ, truncatedGaussianMeasure μ σ aₙ bₙ] i) := by
      rw [threeComponentProductMeasure_def, ← map_threeComponentVars _ _ _ i]; ext s
      exact (integrable_map_measure
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * id x)).aestronglyMeasurable)
        (measurable_threeComponentVars i).aemeasurable).symm
    rw [heq]; fin_cases i
    · simp only [Matrix.cons_val_zero, Fin.zero_eta,
        TauCeti.Probability.integrableExpSet_id_gammaMeasure hk hr, interior_Iio, Set.mem_Iio]
      linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one,
        TauCeti.Probability.integrableExpSet_id_uniformMeasure, interior_univ, Set.mem_univ]
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
        integrableExpSet_id_truncatedGaussianMeasure, interior_univ, Set.mem_univ]
  rw [← threeComponent_combinedRandLaplacePrivacyParam_eq a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ Δq
    hk hθ habᵤ hσ habₙ, ← hsum_eq]
  refine randLaplaceMechanism_linearCombination_isPureDP ![a₁, a₂, a₃]
    (iIndepFun_threeComponentVars _ _ _) measurable_threeComponentVars
    (by filter_upwards [hpos] with ω hω; simpa only [congr_fun hsum_eq ω] using hω)
    hΔq (fun i ↦ hint_nonpos i 0 le_rfl)
    (fun i ↦ hint_nonpos i _ (by fin_cases i <;> simp <;> nlinarith)) hq

/-- **Usefulness of Algorithm 1** (`\label{alg:analyst-actions1}`, `main.tex:785–813`). -/
theorem threeComponent_randLaplace_isUseful {D : Type*} (q : D → ℝ)
    {a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha_pos : 0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃)
    (hk : 0 < k) (hθ : 0 < θ) (haᵤ : 0 ≤ aᵤ) (habᵤ : aᵤ < bᵤ)
    (hσ : 0 < σ) (haₙ : 0 ≤ aₙ) (habₙ : aₙ < bₙ) (hγ : 0 ≤ γ) :
    IsUseful q
      (randLaplaceMechanism q
        ((threeComponentProductMeasure k θ aᵤ bᵤ μ σ aₙ bₙ).map
          (threeComponentInvScale a₁ a₂ a₃)))
      γ (1 - threeComponentUsefulness a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ) := by
  obtain ⟨_, hpos⟩ := ae_pos_threeComponentProductMeasure (μ := μ)
    ha₁ ha₂ ha₃ ha_pos hk hθ haᵤ habᵤ hσ haₙ habₙ
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_threeComponent_components (μ := μ) hk hθ habᵤ hσ habₙ
  have hsum_eq : (fun ω ↦ ∑ i : Fin 3, ![a₁, a₂, a₃] i * threeComponentVars i ω) =
      threeComponentInvScale a₁ a₂ a₃ := by
    ext ω; rw [Fin.sum_univ_three, threeComponentInvScale_def]; simp [threeComponentVars]
  have hu := combined_rv_usefulness q ![a₁, a₂, a₃] (iIndepFun_threeComponentVars _ _ _)
    measurable_threeComponentVars
    (by filter_upwards [hpos] with ω hω; simpa only [congr_fun hsum_eq ω] using hω) hγ
  rw [hsum_eq, Fin.prod_univ_three, mgf_threeComponentVars _ _ _ 0,
    mgf_threeComponentVars _ _ _ 1, mgf_threeComponentVars _ _ _ 2] at hu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] at hu
  have hsub : 1 - threeComponentUsefulness a₁ a₂ a₃ k θ aᵤ bᵤ μ σ aₙ bₙ γ =
      mgf id (ProbabilityTheory.gammaMeasure k θ⁻¹) (-a₁ * γ) *
        mgf id (TauCeti.Probability.uniformMeasure aᵤ bᵤ) (-a₂ * γ) *
        mgf id (truncatedGaussianMeasure μ σ aₙ bₙ) (-a₃ * γ) := by
    rw [threeComponentUsefulness_def]; ring
  rwa [hsub]

end ThreeComponentCombination

/-! ### Intended-domain joint non-vacuity witness -/

section Witnesses

private lemma witness_truncGauss_sandwich {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 4, 0 ≤ g x) :
    (1 / 2 : ℝ) * (∫ x, g x ∂TauCeti.Probability.uniformMeasure 0 4) ≤
      ∫ x, g x ∂truncatedGaussianMeasure 0 40 0 4 ∧
    ∫ x, g x ∂truncatedGaussianMeasure 0 40 0 4 ≤
      2 * (∫ x, g x ∂TauCeti.Probability.uniformMeasure 0 4) := by
  let K : ℝ := (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹
  have hK_pos : 0 < K := by positivity
  have hpdf_eq : ∀ x : ℝ, stdNormalPDF ((x - 0) / 40) = K * Real.exp (-(x / 40) ^ 2 / 2) :=
    fun x ↦ by rw [stdNormalPDF_def, ProbabilityTheory.gaussianPDFReal_def]; simp [K]
  have hexp_bounds : ∀ x ∈ Set.Icc (0 : ℝ) 4,
      (1 / 2 : ℝ) ≤ Real.exp (-(x / 40) ^ 2 / 2) ∧ Real.exp (-(x / 40) ^ 2 / 2) ≤ 1 := by
    intro x hx
    have hsq : (x / 40) ^ 2 ≤ 1 / 100 := by nlinarith [hx.1, hx.2]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    exact ⟨le_trans hhalf (Real.exp_le_exp.mpr (by linarith)),
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x / 40)])⟩
  have hI_bounds : ∀ {h : ℝ → ℝ}, Continuous h → (∀ x ∈ Set.Icc (0 : ℝ) 4, 0 ≤ h x) →
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..4, h x) ≤
        ∫ x in (0 : ℝ)..4, Real.exp (-(x / 40) ^ 2 / 2) * h x ∧
      ∫ x in (0 : ℝ)..4, Real.exp (-(x / 40) ^ 2 / 2) * h x ≤ ∫ x in (0 : ℝ)..4, h x := by
    intro h hh hh_nn
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hh.const_mul (1 / 2)).intervalIntegrable 0 4)
        (((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / 40) ^ 2 / 2)).mul
          hh).intervalIntegrable 0 4)
        fun x hx ↦ mul_le_mul_of_nonneg_right (hexp_bounds x hx).1 (hh_nn x hx)
    · refine intervalIntegral.integral_mono_on (by norm_num)
        (((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / 40) ^ 2 / 2)).mul
          hh).intervalIntegrable 0 4)
        (hh.intervalIntegrable 0 4)
        fun x hx ↦ by simpa using mul_le_mul_of_nonneg_right (hexp_bounds x hx).2 (hh_nn x hx)
  have hint_std : Integrable stdNormalPDF := by
    rw [show stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 from funext stdNormalPDF_def]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hZ_eq : 40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40)) =
      K * ∫ x in (0 : ℝ)..4, Real.exp (-(x / 40) ^ 2 / 2) := by
    have hftc : ∫ x in (0 : ℝ)..4, stdNormalPDF ((x - 0) / 40) =
        40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40)) := by
      have hsub : (fun x : ℝ ↦ stdNormalPDF ((x - 0) / 40)) =
          fun x : ℝ ↦ stdNormalPDF (x / 40 - 0 / 40) := by ext x; ring_nf
      rw [hsub, intervalIntegral.integral_comp_div_sub (f := stdNormalPDF) (by norm_num) (0 / 40),
        smul_eq_mul, stdNormalCDF_def, stdNormalCDF_def]
      have hle : (0 : ℝ) / 40 ≤ (4 - 0) / 40 := by norm_num
      have hdisj : Disjoint (Set.Iic ((0 : ℝ) / 40)) (Set.Ioc ((0 : ℝ) / 40) ((4 - 0) / 40)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
      rw [show (0 : ℝ) / 40 - 0 / 40 = (0 : ℝ) / 40 by ring,
        show (4 : ℝ) / 40 - 0 / 40 = (4 - 0) / 40 by ring, ← Set.Iic_union_Ioc_eq_Iic hle,
        setIntegral_union hdisj measurableSet_Ioc hint_std.integrableOn hint_std.integrableOn,
        intervalIntegral.integral_of_le hle]
      ring_nf
    rw [← hftc]; simp_rw [hpdf_eq]; rw [intervalIntegral.integral_const_mul]
  have h1 := hI_bounds (h := fun _ ↦ 1) continuous_const (fun _ _ ↦ zero_le_one)
  simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  have hZ_pos : 0 < 40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40)) := by
    rw [hZ_eq]; nlinarith
  have hmeas_tg : Measurable (truncatedGaussianPDFReal 0 40 0 4) := by
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    have hc : Continuous fun x : ℝ ↦ stdNormalPDF ((x - 0) / 40) /
        (40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40))) := by
      rw [show stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 from funext stdNormalPDF_def,
        ProbabilityTheory.gaussianPDFReal_def]; fun_prop
    exact hc.measurable
  have htrunc_eq : ∫ x, g x ∂truncatedGaussianMeasure 0 40 0 4 =
      (K * ∫ x in (0 : ℝ)..4, Real.exp (-(x / 40) ^ 2 / 2) * g x) /
        (40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40))) := by
    rw [truncatedGaussianMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hmeas_tg.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦
        (ENNReal.ofReal (truncatedGaussianPDFReal 0 40 0 4 x)).toReal • g x) =
        (Set.Icc (0 : ℝ) 4).indicator (fun x : ℝ ↦
          (stdNormalPDF ((x - 0) / 40) /
            (40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40)))) * g x) := by
      ext x; rw [truncatedGaussianPDFReal_def]; split_ifs with hx
      · have hnn : 0 ≤ stdNormalPDF ((x - 0) / 40) /
            (40 * (stdNormalCDF ((4 - 0) / 40) - stdNormalCDF ((0 - 0) / 40))) := by
          rw [show stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 from
            funext stdNormalPDF_def]
          exact div_nonneg (ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero).le hZ_pos.le
        rw [Set.indicator_of_mem hx, smul_eq_mul, ENNReal.toReal_ofReal hnn]
      · simp [Set.indicator_of_notMem hx]
    rw [hcongr, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [div_mul_eq_mul_div, hpdf_eq, mul_assoc]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hKg_nn : 0 ≤ K * ∫ x in (0 : ℝ)..4, g x :=
    mul_nonneg hK_pos.le (intervalIntegral.integral_nonneg (by norm_num) hg_nn)
  have hg_bounds := hI_bounds hg hg_nn
  rw [htrunc_eq, hZ_eq, TauCeti.Probability.integral_uniformMeasure (by norm_num) g, sub_zero,
    smul_eq_mul]
  exact ⟨(le_div_iff₀ (by nlinarith)).mpr (by nlinarith [hg_bounds.1, h1.2]),
    (div_le_iff₀ (by nlinarith)).mpr (by nlinarith [hg_bounds.2, h1.1])⟩

/-- **Intended-domain joint non-vacuity witness**: on two-record Boolean datasets
`Fin 2 → Bool` with counting query $q(d) = \mathbf{1}_{d_0} + \mathbf{1}_{d_1}$ ($\Delta q = 1$),
the positive-weight three-component mixture with $(a_1, a_2, a_3) = (1, 1, 1)$ and parameters
$(k, \theta, a_u, b_u, \mu, \sigma, a_n, b_n) = (2, 1/2, 0, 4, 0, 40, 0, 4)$ is a valid
almost-surely positive probability law whose Randomized DP Laplace mechanism satisfies pure
$\varepsilon$-differential privacy ($0 < \varepsilon < 7$) and $(1, 1 - U)$-usefulness
($7/9 < U < 1$). -/
theorem exists_threeComponent_randLaplace_witness :
    let q : (Fin 2 → Bool) → ℝ := fun d ↦ (if d 0 then 1 else 0) + (if d 1 then 1 else 0)
    let P := threeComponentProductMeasure 2 (1 / 2) 0 4 0 40 0 4
    let M := randLaplaceMechanism q (P.map (threeComponentInvScale 1 1 1))
    let ε := threeComponentPrivacyParam 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1
    let u := threeComponentUsefulness 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1
    IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P, 0 < threeComponentInvScale 1 1 1 ω) ∧
      IsMechanismPureDP AdjacentDatasets M ε ∧
      (0 < ε ∧ ε < 7) ∧
      IsUseful q M 1 (1 - u) ∧
      (7 / 9 < u ∧ u < 1) := by
  dsimp only
  obtain ⟨hprobP, hposP⟩ := ae_pos_threeComponentProductMeasure
    (k := 2) (θ := 1 / 2) (bᵤ := 4) (μ := 0) (σ := 40) (bₙ := 4)
    zero_le_one zero_le_one zero_le_one (Or.inl zero_lt_one)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨_, _, _⟩ := isProbabilityMeasure_threeComponent_components
    (k := 2) (θ := 1 / 2) (aᵤ := 0) (bᵤ := 4) (μ := 0) (σ := 40) (aₙ := 0) (bₙ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsens : ∀ ⦃d d' : Fin 2 → Bool⦄, AdjacentDatasets d d' →
      |((if d 0 then (1 : ℝ) else 0) + (if d 1 then 1 else 0)) -
        ((if d' 0 then 1 else 0) + (if d' 1 then 1 else 0))| ≤ 1 := by
    rintro d d' hadj
    simp only [adjacentDatasets_iff] at hadj
    rcases hadj with ⟨i₀, hi₀⟩
    fin_cases i₀
    · rw [hi₀ 1 (by decide)]; cases d 0 <;> cases d' 0 <;> norm_num
    · rw [hi₀ 0 (by decide)]; cases d 1 <;> cases d' 1 <;> norm_num
  have hdp := threeComponent_randLaplace_isPureDP
    (Adj := AdjacentDatasets) (q := fun d : Fin 2 → Bool ↦
      (if d 0 then (1 : ℝ) else 0) + (if d 1 then 1 else 0))
    (k := 2) (θ := 1 / 2) (bᵤ := 4) (μ := 0) (σ := 40) (bₙ := 4)
    zero_le_one zero_le_one zero_le_one (Or.inl zero_lt_one)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num) zero_le_one hsens
  have huse := threeComponent_randLaplace_isUseful
    (fun d : Fin 2 → Bool ↦ (if d 0 then (1 : ℝ) else 0) + (if d 1 then 1 else 0))
    (k := 2) (θ := 1 / 2) (bᵤ := 4) (μ := 0) (σ := 40) (bₙ := 4)
    zero_le_one zero_le_one zero_le_one (Or.inl zero_lt_one)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num) zero_le_one
  have hexp4 : (53 : ℝ) < Real.exp 4 := by
    have hpow : (2.7182818283 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hexp_neg4 : Real.exp (-4) < 1 / 53 := by
    rw [Real.exp_neg]
    simpa [one_div] using (inv_lt_inv₀ (by linarith : (0 : ℝ) < Real.exp 4)
      (by norm_num : (0 : ℝ) < 53)).mpr hexp4
  have hmgf1 : mgf id (ProbabilityTheory.gammaMeasure 2 ((1 / 2 : ℝ)⁻¹)) (-1) = 4 / 9 := by
    rw [TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by norm_num) (by norm_num),
      show (-1 : ℝ) / (1 / 2 : ℝ)⁻¹ = -(1 / 2) by norm_num,
      show 1 - -(1 / 2 : ℝ) = 3 / 2 by norm_num,
      show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have hderiv1 : deriv (mgf id (ProbabilityTheory.gammaMeasure 2 ((1 / 2 : ℝ)⁻¹))) (-1) =
      8 / 27 := by
    have hev : mgf id (ProbabilityTheory.gammaMeasure 2 ((1 / 2 : ℝ)⁻¹)) =ᶠ[nhds (-1)]
        fun t : ℝ ↦ (1 - (1 / 2 : ℝ) * t) ^ (-(2 : ℝ)) := by
      filter_upwards [eventually_lt_nhds (show (-1 : ℝ) < (1 / 2 : ℝ)⁻¹ by norm_num)] with t ht
      rw [TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by norm_num) ht]; ring_nf
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) (-1) := by
      simpa using ((hasDerivAt_id (-1 : ℝ)).const_mul (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have hcomp := hlin.rpow_const (p := -(2 : ℝ)) (Or.inl (by norm_num))
    rw [hev.deriv_eq, hcomp.deriv,
      show 1 - (1 / 2 : ℝ) * (-1) = 3 / 2 by norm_num,
      show -(2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have hmgf2 : mgf id (TauCeti.Probability.uniformMeasure 0 4) (-1) =
      (1 - Real.exp (-4)) / 4 := by
    rw [TauCeti.Probability.mgf_id_uniformMeasure (by norm_num) (by norm_num)]
    norm_num; ring
  have hderiv2 : deriv (mgf id (TauCeti.Probability.uniformMeasure 0 4)) (-1) =
      (1 - 5 * Real.exp (-4)) / 4 := by
    rw [ProbabilityTheory.deriv_mgf
      (by rw [TauCeti.Probability.integrableExpSet_id_uniformMeasure, interior_univ]; trivial),
      TauCeti.Probability.integral_uniformMeasure (by norm_num)]
    have hftc : ∫ x in (0 : ℝ)..4, x * Real.exp (-1 * x) =
        (-(4 + 1) * Real.exp (-1 * 4)) - (-(0 + 1) * Real.exp (-1 * 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -(x + 1) * Real.exp (-1 * x)) (fun x _ ↦ ?_)
        ((by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-1 * x)).intervalIntegrable 0 4)
      have h1 : HasDerivAt (fun y : ℝ ↦ -(y + 1)) (-1) x :=
        ((hasDerivAt_id x).add_const (1 : ℝ)).neg
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-1 * y)) (Real.exp (-1 * x) * (-1)) x :=
        (Real.hasDerivAt_exp (-1 * x)).comp x
          (((hasDerivAt_id x).const_mul (-1 : ℝ)).congr_deriv (mul_one (-1)))
      refine (h1.mul h2).congr_deriv ?_; ring
    simp only [sub_zero, smul_eq_mul, id_eq] at hftc ⊢
    rw [hftc, show (-1 : ℝ) * 4 = -4 by ring, mul_zero, Real.exp_zero]; ring
  have hmean3 := witness_truncGauss_sandwich continuous_id fun _ hx ↦ hx.1
  simp only [id_eq] at hmean3
  rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at hmean3
  have hmgf3 := witness_truncGauss_sandwich (g := fun x : ℝ ↦ Real.exp (-1 * x))
    (by fun_prop) fun _ _ ↦ Real.exp_nonneg _
  change (1 / 2 : ℝ) * mgf id (TauCeti.Probability.uniformMeasure 0 4) (-1) ≤
      mgf id (truncatedGaussianMeasure 0 40 0 4) (-1) ∧
    mgf id (truncatedGaussianMeasure 0 40 0 4) (-1) ≤
      2 * mgf id (TauCeti.Probability.uniformMeasure 0 4) (-1) at hmgf3
  have hderiv3_eq : deriv (mgf id (truncatedGaussianMeasure 0 40 0 4)) (-1) =
      ∫ x, x * Real.exp (-1 * x) ∂truncatedGaussianMeasure 0 40 0 4 :=
    ProbabilityTheory.deriv_mgf
      (by rw [integrableExpSet_id_truncatedGaussianMeasure, interior_univ]; trivial)
  have hderiv3 := witness_truncGauss_sandwich (g := fun x : ℝ ↦ x * Real.exp (-1 * x))
    (by fun_prop) fun x hx ↦ mul_nonneg hx.1 (Real.exp_nonneg _)
  have hderiv_unif_eq : deriv (mgf id (TauCeti.Probability.uniformMeasure 0 4)) (-1) =
      ∫ x, x * Real.exp (-1 * x) ∂TauCeti.Probability.uniformMeasure 0 4 :=
    ProbabilityTheory.deriv_mgf
      (by rw [TauCeti.Probability.integrableExpSet_id_uniformMeasure, interior_univ]; trivial)
  rw [← hderiv3_eq, ← hderiv_unif_eq] at hderiv3
  have hN_bounds : (3 : ℝ) < threeComponentNumerator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 ∧
      threeComponentNumerator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 < 8 := by
    rw [threeComponentNumerator_def,
      ← integral_id_truncatedGaussianMeasure (by norm_num) (by norm_num)]
    norm_num at hmean3 ⊢; constructor <;> linarith [hmean3.1, hmean3.2]
  have hD_bounds : (1 / 100 : ℝ) < threeComponentDenominator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1 ∧
      threeComponentDenominator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1 < 1 := by
    rw [threeComponentDenominator_def]
    simp only [one_mul, mul_one, hmgf1, hderiv1, hmgf2, hderiv2] at hmgf3 hderiv3 ⊢
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    have h1_lo : (13 / 53 : ℝ) < (1 - Real.exp (-4)) / 4 := by linarith
    have h1_hi : (1 - Real.exp (-4)) / 4 < 1 / 4 := by linarith
    have h2_lo : (12 / 53 : ℝ) < (1 - 5 * Real.exp (-4)) / 4 := by linarith
    have h2_hi : (1 - 5 * Real.exp (-4)) / 4 < 1 / 4 := by linarith
    have hM3_lo : (13 / 106 : ℝ) < mgf id (truncatedGaussianMeasure 0 40 0 4) (-1) := by linarith
    have hM3_hi : mgf id (truncatedGaussianMeasure 0 40 0 4) (-1) < 1 / 2 := by linarith
    have hD3_lo : (6 / 53 : ℝ) < deriv (mgf id (truncatedGaussianMeasure 0 40 0 4)) (-1) := by
      linarith
    have hD3_hi : deriv (mgf id (truncatedGaussianMeasure 0 40 0 4)) (-1) < 1 / 2 := by linarith
    constructor <;> nlinarith
  refine ⟨hprobP, hposP, hdp, ?_, huse, ?_⟩
  · rw [threeComponentPrivacyParam_def]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← Real.log_one]
      refine Real.log_lt_log zero_lt_one ?_
      rw [lt_div_iff₀ (by linarith [hD_bounds.1])]; linarith [hN_bounds.1, hD_bounds.2]
    · have hratio_lt : threeComponentNumerator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 /
          threeComponentDenominator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1 < 800 := by
        rw [div_lt_iff₀ (by linarith [hD_bounds.1])]; linarith [hN_bounds.2, hD_bounds.1]
      have h800_lt : (800 : ℝ) < Real.exp 7 := by
        have hpow : (2.7182818283 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
          pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      calc Real.log (threeComponentNumerator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 /
              threeComponentDenominator 1 1 1 2 (1 / 2) 0 4 0 40 0 4 1)
          < Real.log (Real.exp 7) := Real.log_lt_log
              (div_pos (by linarith [hN_bounds.1]) (by linarith [hD_bounds.1]))
              (lt_trans hratio_lt h800_lt)
        _ = 7 := Real.log_exp 7
  · rw [threeComponentUsefulness_def]
    simp only [neg_mul, one_mul, hmgf1, hmgf2] at hmgf3 ⊢
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    constructor <;> nlinarith [hmgf3.1, hmgf3.2]

end Witnesses

end Papers.arxiv_2209_01468
