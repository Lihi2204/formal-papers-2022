module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.EntropicPotentialBounds
public import PaperLib.Probability.Moments.EmpiricalSubgaussian

import PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminaries on Entropic Transportation Costs

Formalization of Section 1 (Eq. (1)) and Section 2 (`sinkhornFINAL.tex` lines 106–274) of
`arXiv:2204.09105v1`:
- Quadratic entropic transportation cost $S_\varepsilon(P, Q)$ (`entropicCost`), unit-temperature
  cost $S(P, Q) = S_1(P, Q)$ (`unitEntropicCost`), dilation pushforward $P^\varepsilon$
  (`rescaledMeasure`), and scaling identity $S_\varepsilon(P, Q) = \varepsilon S_1(P^\varepsilon,
  Q^\varepsilon)$ (`entropicCost_eq_mul_unitEntropicCost_rescaled`).
- Entropic dual objective (`entropicDualObjective`), weak and strong duality (Eq. (9),
  `weak_duality_unitEntropicCost`, `strong_duality_unitEntropicCost`), everywhere Schrödinger
  optimality equations (Eq. (10), `IsOptimalPotentialPair`), symmetric normalization
  (Eq. (11), `IsNormalizedOptimalPotentialPair`,
  `isNormalizedOptimalPotentialPair_iff_integral_eq`), primal Gibbs coupling (`optimalGibbsPlan`),
  logarithmic fixed-point equations (Eq. (12), `optimalPotential_fixed_point_eq`), and
  existence, smoothness, and uniqueness up to additive constants
  (`exists_unique_normalizedOptimalPotentials`, `eq_add_const_of_isOptimalPotentialPair`).
- Shifted potential and derivative estimates (Eqs. (13)–(14),
  `shifted_potential_bounds_all_sigma`, `shifted_potential_bounds_sigma_ge_one`,
  `global_potential_bounds_subgaussian`).
- Uniform empirical subgaussian proxy (Lemma 2.1, `empirical_subgaussian_proxy`).

## Main declarations

- `Papers.arxiv_2204_09105.entropicCost`, `Papers.arxiv_2204_09105.unitEntropicCost`,
  `Papers.arxiv_2204_09105.rescaledMeasure`,
  `Papers.arxiv_2204_09105.entropicCost_eq_mul_unitEntropicCost_rescaled`.
- `Papers.arxiv_2204_09105.entropicDualObjective`,
  `Papers.arxiv_2204_09105.weak_duality_unitEntropicCost`,
  `Papers.arxiv_2204_09105.strong_duality_unitEntropicCost`.
- `Papers.arxiv_2204_09105.IsOptimalPotentialPair`,
  `Papers.arxiv_2204_09105.IsNormalizedOptimalPotentialPair`,
  `Papers.arxiv_2204_09105.isNormalizedOptimalPotentialPair_iff_integral_eq`,
  `Papers.arxiv_2204_09105.exists_unique_normalizedOptimalPotentials`,
  `Papers.arxiv_2204_09105.eq_add_const_of_isOptimalPotentialPair`,
  `Papers.arxiv_2204_09105.optimalGibbsPlan`,
  `Papers.arxiv_2204_09105.optimalPotential_fixed_point_eq`.
- `Papers.arxiv_2204_09105.shifted_potential_bounds_all_sigma`,
  `Papers.arxiv_2204_09105.shifted_potential_bounds_sigma_ge_one`,
  `Papers.arxiv_2204_09105.global_potential_bounds_subgaussian`.
- `Papers.arxiv_2204_09105.empirical_subgaussian_proxy`.

## Source correspondence

- Eq. (1) (`sinkhornFINAL.tex:106–108`): `entropicCost`, `unitEntropicCost`.
- Rescaling (`sinkhornFINAL.tex:205`): `rescaledMeasure`,
  `entropicCost_eq_mul_unitEntropicCost_rescaled`.
- Eq. (9) (`sinkhornFINAL.tex:206–225`): `entropicDualObjective`,
  `weak_duality_unitEntropicCost`, `strong_duality_unitEntropicCost`.
- Eqs. (10)–(12) (`sinkhornFINAL.tex:228–247`):
  `IsOptimalPotentialPair`, `IsNormalizedOptimalPotentialPair`,
  `isNormalizedOptimalPotentialPair_iff_integral_eq`,
  `exists_unique_normalizedOptimalPotentials`, `eq_add_const_of_isOptimalPotentialPair`,
  `optimalGibbsPlan`, `optimalPotential_fixed_point_eq`.
- Eqs. (13)–(14) (`sinkhornFINAL.tex:250–262`):
  `shifted_potential_bounds_all_sigma`, `shifted_potential_bounds_sigma_ge_one`,
  `global_potential_bounds_subgaussian`.
- Lemma 2.1 (`sinkhornFINAL.tex:267–274`): `empirical_subgaussian_proxy`.

## Formalization notes

- In Eqs. (13)–(14) (`sinkhornFINAL.tex:250–261`), the stated derivative bounds
  for $k = |\alpha| \ge 1$ omit the additive $+1$ inside $(\sigma + \sigma^2)^k$ and
  $(\sqrt{\sigma\|x\|} + \sigma\|x\|)^k$ as $\sigma \to 0^+$ (see
  `Papers.arxiv_2204_09105.not_uniform_small_sigma_bound1_bound2` in `Counterexamples.lean` and
  `README.md#formalization-notes`). They hold verbatim for $\sigma \ge 1$
  (`shifted_potential_bounds_sigma_ge_one`) and
  for $k = 0$ across all $\sigma > 0$, while `shifted_potential_bounds_all_sigma` and
  `global_potential_bounds_subgaussian` give the sharp all-$\sigma > 0$ bounds used downstream.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Entropic Transportation Cost and Temperature Rescaling -/

/-- Real-valued quadratic entropic transportation cost $S_\varepsilon(P, Q)$
(`\eqref{kanto_entrop}`, `sinkhornFINAL.tex:106–108`) for cost $\frac{1}{2}\|x - y\|^2$. -/
@[expose] def entropicCost {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal

theorem entropicCost_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    entropicCost ε P Q =
      (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal := rfl

/-- Unit-temperature quadratic entropic transportation cost $S(P, Q) := S_1(P, Q)$
(`sinkhornFINAL.tex:205`). -/
@[expose] def unitEntropicCost {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  entropicCost 1 P Q

theorem unitEntropicCost_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    unitEntropicCost P Q = entropicCost 1 P Q := rfl

/-- Pushforward measure $P^\varepsilon = (x \mapsto \varepsilon^{-1/2} x)_\# P$
(`sinkhornFINAL.tex:205`). -/
@[expose] def rescaledMeasure {d : ℕ} (ε : ℝ≥0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  P.map (fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x)

theorem rescaledMeasure_def {d : ℕ} (ε : ℝ≥0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    rescaledMeasure ε P = P.map (fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x) := rfl

/-- Pushforward $P^\varepsilon$ of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureRescaledMeasure {d : ℕ} (ε : ℝ≥0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (rescaledMeasure ε P) := by
  rw [rescaledMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul _).measurable.aemeasurable).2 inferInstance

/-- If $P$ is $\sigma^2$-subgaussian (`IsEuclideanSubgaussian σ P`), then $P^\varepsilon$ is
$(\sigma / \sqrt{\varepsilon})^2$-subgaussian for every $\varepsilon > 0$. -/
theorem isEuclideanSubgaussian_rescaledMeasure {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsEuclideanSubgaussian σ P) :
    IsEuclideanSubgaussian ((Real.sqrt (ε : ℝ))⁻¹ * σ) (rescaledMeasure ε P) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  rw [rescaledMeasure_def]
  exact hP.map_smul (inv_pos.2 (Real.sqrt_pos.2 hε_pos))

/-- Temperature-rescaling identity $S_\varepsilon(P, Q) = \varepsilon S_1(P^\varepsilon,
Q^\varepsilon)$ (`sinkhornFINAL.tex:205`). -/
theorem entropicCost_eq_mul_unitEntropicCost_rescaled {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    entropicCost ε P Q =
      (ε : ℝ) * unitEntropicCost (rescaledMeasure ε P) (rescaledMeasure ε Q) := by
  rw [entropicCost_def, unitEntropicCost_def, entropicCost_def, rescaledMeasure_def,
    rescaledMeasure_def, entropicTransportCost_quadratic_smul hε P Q, ENNReal.toReal_mul,
    ENNReal.coe_toReal]

/-! ### 2. Entropic Duality, Optimality Conditions, and Normalization -/

/-- Dual entropic objective $\int f\,dP + \int g\,dQ - \varepsilon \int e^{(f(x)+g(y)-\|x-y\|^2/2)/
\varepsilon}\,dP\,dQ + \varepsilon$ (`\eqref{dual_entrop}`, `sinkhornFINAL.tex:209–225`). -/
@[expose] def entropicDualObjective {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  TauCeti.entropicDualValue quadraticTransportCost ε P Q f g

theorem entropicDualObjective_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    entropicDualObjective ε P Q f g =
      TauCeti.entropicDualValue quadraticTransportCost ε P Q f g := rfl

/-- Explicit integral expansion of the unit-temperature dual objective (`\eqref{dual_entrop}`). -/
theorem entropicDualObjective_one_eq {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (P.prod Q)) :
    entropicDualObjective 1 P Q f g =
      ∫ x, f x ∂P + ∫ y, g y ∂Q -
        ∫ z, Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂P.prod Q + 1 := by
  have hgibbs : (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g) =
      fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
    ext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  rw [entropicDualObjective_def, TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
    NNReal.coe_one, one_mul, hgibbs, integral_sub hexp (integrable_const 1), integral_const]
  have h1 : (P.prod Q).real univ = 1 := by simp
  rw [smul_eq_mul, h1, mul_one]
  ring

/-- Weak entropic duality at unit temperature (`sinkhornFINAL.tex:215–218`): for marginals with
finite second moments, the dual objective never exceeds $S(P, Q)$. -/
theorem weak_duality_unitEntropicCost {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ2 : Integrable (fun y ↦ ‖y‖ ^ 2) Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f P) (hg : Integrable g Q)
    (hexp : Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g) (P.prod Q)) :
    entropicDualObjective 1 P Q f g ≤ unitEntropicCost P Q := by
  have hc_m : Measurable (quadraticTransportCost (d := d)) := by
    have heq : quadraticTransportCost (d := d) =
        fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
    rw [heq]; fun_prop
  exact TauCeti.entropicDualValue_le_toReal_entropicTransportCost
    (entropicTransportCost_quadratic_ne_top_of_integrable_norm_sq 1 hP2 hQ2)
    hc_m.aemeasurable one_ne_zero hf hg hexp

/-- Everywhere Schrödinger optimality conditions `\eqref{optimalli}` (`sinkhornFINAL.tex:229–233`)
at regularization $\varepsilon > 0$. -/
def IsOptimalPotentialPair {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSchroedingerPotentialPair ε P Q f g

@[simp]
theorem isOptimalPotentialPair_iff {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOptimalPotentialPair ε P Q f g ↔ IsSchroedingerPotentialPair ε P Q f g := Iff.rfl

/-- Normalized optimal potential pair satisfying `\eqref{optimalli}` and `\eqref{normalize}`
(`sinkhornFINAL.tex:236–238`). -/
def IsNormalizedOptimalPotentialPair {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsNormalizedSchroedingerPair ε P Q f g

@[simp]
theorem isNormalizedOptimalPotentialPair_iff {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNormalizedOptimalPotentialPair ε P Q f g ↔ IsNormalizedSchroedingerPair ε P Q f g := Iff.rfl

/-- Equivalence of `IsNormalizedOptimalPotentialPair` with the symmetric integral normalization
`\eqref{normalize}` $\int f^*\,dP = \int g^*\,dQ$ (`sinkhornFINAL.tex:236–238`). -/
theorem isNormalizedOptimalPotentialPair_iff_integral_eq {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNormalizedOptimalPotentialPair ε P Q f g ↔
      IsOptimalPotentialPair ε P Q f g ∧ ∫ x, f x ∂P = ∫ y, g y ∂Q := by
  rw [isNormalizedOptimalPotentialPair_iff, IsNormalizedSchroedingerPair_def,
    isOptimalPotentialPair_iff]
  refine ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h, h1.trans h2.symm⟩, fun ⟨h, heq⟩ ↦ ⟨h, ?_, ?_⟩⟩
  · have hsum := (h.entropicTransportCost_toReal_eq hε).2; linarith
  · have hsum := (h.entropicTransportCost_toReal_eq hε).2; linarith

/-- Strong entropic duality (`\eqref{dual_entrop}`, `sinkhornFINAL.tex:222–225`) for subgaussian
probability measures: $S(P, Q)$ equals the supremum of the dual objective over integrable potential
pairs with integrable Gibbs factor, and is attained by optimal potentials. -/
theorem strong_duality_unitEntropicCost {d : ℕ} [NeZero d] {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q) :
    ∃ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsNormalizedOptimalPotentialPair 1 P Q f g ∧
      Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g) (P.prod Q) ∧
      entropicDualObjective 1 P Q f g = unitEntropicCost P Q ∧
      ∀ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable φ P → Integrable ψ Q →
        Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 φ ψ) (P.prod Q) →
        entropicDualObjective 1 P Q φ ψ ≤ unitEntropicCost P Q := by
  obtain ⟨f, g, -, -, hnorm⟩ := exists_isNormalizedSchroedingerPair_subgaussian one_ne_zero hP hQ
  have hpair := hnorm.1
  have hgibbs_eq : TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g =
      fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
    ext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  have hc_m : Measurable (quadraticTransportCost (d := d)) := by
    have heq : quadraticTransportCost (d := d) =
        fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
    rw [heq]; fun_prop
  have hm_g := TauCeti.measurable_entropicGibbsFactor (ε := (1 : ℝ≥0)) hc_m hpair.1 hpair.2.1
  have hrow1 : ∀ x, ∫⁻ y,
      ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g (x, y)) ∂Q = 1 :=
    fun x ↦ by
      simp_rw [hgibbs_eq]
      have hr : Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
          ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := by
        simpa using hpair.2.2.2.2.1 x
      rw [← ofReal_integral_eq_lintegral_ofReal hr.1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        hr.2, ENNReal.ofReal_one]
  have hint_gibbs :
      Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g) (P.prod Q) := by
    refine ⟨hm_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ z, ‖TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z‖ₑ ∂P.prod Q) =
        ∫⁻ z, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z)
          ∂P.prod Q :=
      lintegral_congr fun z ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (TauCeti.entropicGibbsFactor_nonneg z)]
    rw [heq, lintegral_prod _ hm_g.ennreal_ofReal.aemeasurable]
    simp_rw [hrow1]; simp
  have hprod_int1 : ∫ z, TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z ∂P.prod Q =
      1 := by
    have hπ := hpair.isCoupling_withDensity
    exact hπ.integral_entropicGibbsFactor_eq_one rfl hint_gibbs
  have hval_eq : entropicDualObjective 1 P Q f g = unitEntropicCost P Q := by
    rw [entropicDualObjective_def, TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
      integral_sub hint_gibbs (integrable_const 1), hprod_int1, integral_const]
    have h1 : (P.prod Q).real univ = 1 := by simp
    rw [smul_eq_mul, h1, mul_one, NNReal.coe_one, one_mul, sub_self, sub_zero,
      unitEntropicCost_def, entropicCost_def, (hpair.entropicTransportCost_toReal_eq one_ne_zero).2]
  exact ⟨f, g, hnorm, hint_gibbs, hval_eq, fun φ ψ hφ hψ hexp ↦
    weak_duality_unitEntropicCost (hP.integrable_norm_pow 2) (hQ.integrable_norm_pow 2)
      hφ hψ hexp⟩

/-- Optimal Gibbs coupling $d\pi^*(x, y) = \exp((f^*(x) + g^*(y) - \frac{1}{2}\|x - y\|^2)/
\varepsilon)\,dP(x)\,dQ(y)$ (`sinkhornFINAL.tex:241–243`). -/
@[expose] def optimalGibbsPlan {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (P.prod Q).withDensity fun z ↦
    ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)

theorem optimalGibbsPlan_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    optimalGibbsPlan ε P Q f g =
      (P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z) := rfl

/-- The optimal Gibbs plan $\pi^*$ is a valid coupling of $P$ and $Q$ and attains the primal
entropic transportation cost `\eqref{kanto_entrop}` (`sinkhornFINAL.tex:241–243`). -/
theorem optimalGibbsPlan_isCoupling_and_minimizes {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsOptimalPotentialPair ε P Q f g) :
    TauCeti.IsCoupling (optimalGibbsPlan ε P Q f g) P Q ∧
      ∫⁻ z, quadraticTransportCost z ∂optimalGibbsPlan ε P Q f g +
        (ε : ℝ≥0∞) * klDiv (optimalGibbsPlan ε P Q f g) (P.prod Q) =
          TauCeti.entropicTransportCost quadraticTransportCost ε P Q := by
  rw [isOptimalPotentialPair_iff] at h
  have hπ : TauCeti.IsCoupling (optimalGibbsPlan ε P Q f g) P Q := by
    rw [optimalGibbsPlan_def]; exact h.isCoupling_withDensity
  refine ⟨hπ, ?_⟩
  have hc_m : Measurable (quadraticTransportCost (d := d)) := by
    have heq : quadraticTransportCost (d := d) =
        fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
    rw [heq]; fun_prop
  have hπ_eq : optimalGibbsPlan ε P Q f g =
      (P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((f z.1 + g z.2 - (quadraticTransportCost z).toReal) / ε)) := by
    rw [optimalGibbsPlan_def]; congr 1; funext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z)]
  exact hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε hπ_eq h.2.2.1 h.2.2.2.1

/-- Existence, $C^\infty$ smoothness, and everywhere uniqueness of normalized optimal potentials
$(f^*, g^*)$ for $\sigma^2$-subgaussian marginals (`sinkhornFINAL.tex:228–238`). -/
theorem exists_unique_normalizedOptimalPotentials {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q) :
    ∃ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      IsNormalizedOptimalPotentialPair ε P Q f g ∧
      ∀ f' g', IsNormalizedOptimalPotentialPair ε P Q f' g' → f' = f ∧ g' = g := by
  obtain ⟨f, g, hf, hg, hnorm⟩ := exists_isNormalizedSchroedingerPair_subgaussian hε hP hQ
  refine ⟨f, g, hf, hg, hnorm, fun f' g' hnorm' ↦ ?_⟩
  exact eq_of_isNormalizedSchroedingerPair hε hnorm' hnorm

/-- Uniqueness up to additive constant shifts (`sinkhornFINAL.tex:235`, `453`): any two optimal
potential pairs $(f_1, g_1)$ and $(f_2, g_2)$ satisfying `\eqref{optimalli}` differ everywhere by a
single constant $K \in \mathbb{R}$, $(f_2, g_2) = (f_1 + K, g_1 - K)$. -/
theorem eq_add_const_of_isOptimalPotentialPair {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsOptimalPotentialPair ε P Q f₁ g₁) (h₂ : IsOptimalPotentialPair ε P Q f₂ g₂) :
    ∃ K : ℝ, (∀ x, f₂ x = f₁ x + K) ∧ (∀ y, g₂ y = g₁ y - K) := by
  rw [isOptimalPotentialPair_iff] at h₁ h₂
  let a₁ : ℝ := (∫ y, g₁ y ∂Q - ∫ x, f₁ x ∂P) / 2
  let a₂ : ℝ := (∫ y, g₂ y ∂Q - ∫ x, f₂ x ∂P) / 2
  have hshift : ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSchroedingerPotentialPair ε P Q u v)
      (a : ℝ), a = (∫ y, v y ∂Q - ∫ x, u x ∂P) / 2 →
      IsNormalizedSchroedingerPair ε P Q (fun x ↦ u x + a) (fun y ↦ v y - a) := by
    intro u v hu a ha
    have hsum := (hu.entropicTransportCost_toReal_eq hε).2
    have hpair : IsSchroedingerPotentialPair ε P Q (fun x ↦ u x + a) (fun y ↦ v y - a) := by
      refine ⟨hu.1.add_const a, hu.2.1.sub_const a,
        hu.2.2.1.add (integrable_const a), hu.2.2.2.1.sub (integrable_const a),
        fun x ↦ ?_, fun y ↦ ?_⟩
      · have heq : (fun y ↦ Real.exp (((u x + a) + (v y - a) - ‖x - y‖ ^ 2 / 2) / ε)) =
            fun y ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / ε) := by
          ext y; congr 2; ring
        rw [heq]; exact hu.2.2.2.2.1 x
      · have heq : (fun x ↦ Real.exp (((u x + a) + (v y - a) - ‖x - y‖ ^ 2 / 2) / ε)) =
            fun x ↦ Real.exp ((u x + v y - ‖x - y‖ ^ 2 / 2) / ε) := by
          ext x; congr 2; ring
        rw [heq]; exact hu.2.2.2.2.2 y
    refine ⟨hpair, ?_, ?_⟩
    · rw [integral_add hu.2.2.1 (integrable_const a), integral_const]
      have h1 : P.real univ = 1 := by simp
      rw [smul_eq_mul, h1, one_mul, ha]; linarith
    · rw [integral_sub hu.2.2.2.1 (integrable_const a), integral_const]
      have h1 : Q.real univ = 1 := by simp
      rw [smul_eq_mul, h1, one_mul, ha]; linarith
  obtain ⟨heq_f, heq_g⟩ := eq_of_isNormalizedSchroedingerPair hε
    (hshift h₁ a₁ rfl) (hshift h₂ a₂ rfl)
  refine ⟨a₁ - a₂, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx : f₁ x + a₁ = f₂ x + a₂ := congr_fun heq_f x; linarith
  · have hy : g₁ y - a₁ = g₂ y - a₂ := congr_fun heq_g y; linarith

/-- Schrödinger logarithmic fixed-point equations `\eqref{optimalli2}` (`sinkhornFINAL.tex:245–246`)
at unit temperature $\varepsilon = 1$. -/
theorem optimalPotential_fixed_point_eq {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsOptimalPotentialPair 1 P Q f g) :
    (∀ x, f x = -Real.log (∫ y, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q)) ∧
      (∀ y, g y = -Real.log (∫ x, Real.exp (f x - ‖x - y‖ ^ 2 / 2) ∂P)) := by
  rw [isOptimalPotentialPair_iff] at h
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx : ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := by
      simpa using (h.2.2.2.2.1 x).2
    have hfac : (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) =
        fun y ↦ Real.exp (f x) * Real.exp (g y - ‖x - y‖ ^ 2 / 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hfac, integral_const_mul] at hx
    have hZ : ∫ y, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q = Real.exp (-f x) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hx
    rw [hZ, Real.log_exp, neg_neg]
  · have hy : ∫ x, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P = 1 := by
      simpa using (h.2.2.2.2.2 y).2
    have hfac : (fun x ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) =
        fun x ↦ Real.exp (g y) * Real.exp (f x - ‖x - y‖ ^ 2 / 2) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hfac, integral_const_mul] at hy
    have hZ : ∫ x, Real.exp (f x - ‖x - y‖ ^ 2 / 2) ∂P = Real.exp (-g y) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hy
    rw [hZ, Real.log_exp, neg_neg]

/-! ### 3. Potential Bounds `\eqref{bound1}`–`\eqref{bound2}` and Empirical Subgaussian Proxy -/

/-- Repaired shifted subgaussian potential and derivative bounds (`\eqref{bound1}`–`\eqref{bound2}`,
`sinkhornFINAL.tex:250–262`) holding across all $\sigma > 0$. -/
theorem shifted_potential_bounds_all_sigma {d : ℕ} [NeZero d] (k : ℕ) :
    ∃ C₀ C_k : ℝ, 0 < C₀ ∧ 0 < C_k ∧
      ∀ {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedOptimalPotentialPair 1 P Q f g →
        let fbar := fun x ↦ f x - ‖x‖ ^ 2 / 2
        let gbar := fun y ↦ g y - ‖y‖ ^ 2 / 2
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x,
          (‖x‖ ≤ Real.sqrt d * σ →
            |fbar x| ≤ C₀ * (1 + σ ^ 4) ∧ |gbar x| ≤ C₀ * (1 + σ ^ 4)) ∧
          (Real.sqrt d * σ ≤ ‖x‖ →
            |fbar x| ≤ C₀ * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2) ∧
            |gbar x| ≤ C₀ * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2))) ∧
        (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
          ∀ x,
            let m := ∑ i, α i
            (‖x‖ ≤ Real.sqrt d * σ →
              |Analysis.euclideanPartialDeriv α fbar x| ≤ C_k * σ ^ m * (1 + σ ^ 2) ^ m ∧
              |Analysis.euclideanPartialDeriv α gbar x| ≤ C_k * σ ^ m * (1 + σ ^ 2) ^ m) ∧
            (Real.sqrt d * σ ≤ ‖x‖ →
              |Analysis.euclideanPartialDeriv α fbar x| ≤
                C_k * σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m ∧
              |Analysis.euclideanPartialDeriv α gbar x| ≤
                C_k * σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m)) :=
  IsNormalizedSchroedingerPair.shifted_and_deriv_bounds_subgaussian k

/-- Verbatim `\eqref{bound1}`–`\eqref{bound2}` (`sinkhornFINAL.tex:250–262`) in the large-scale
regime $\sigma \ge 1$: for every multi-index $\alpha$ with $|\alpha| = k \ge 1$,
$|D^\alpha(f^* - \frac{1}{2}\|\cdot\|^2)(x)| \le C_{k,d} \sigma^k (\sigma + \sigma^2)^k$ when
$\|x\| \le \sqrt{d}\sigma$ and $\le C_{k,d} \sigma^k (\sqrt{\sigma\|x\|} + \sigma\|x\|)^k$ when
$\|x\| \ge \sqrt{d}\sigma$, and likewise for $g^*$. -/
theorem shifted_potential_bounds_sigma_ge_one {d : ℕ} [NeZero d] {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_kd : ℝ, 0 < C_kd ∧
      ∀ {σ : ℝ}, 1 ≤ σ →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedOptimalPotentialPair 1 P Q f g →
      ∀ α : Fin d → ℕ, ∑ i, α i = k → ∀ x,
        let fbar := fun z ↦ f z - ‖z‖ ^ 2 / 2
        let gbar := fun z ↦ g z - ‖z‖ ^ 2 / 2
        (‖x‖ ≤ Real.sqrt d * σ →
          |Analysis.euclideanPartialDeriv α fbar x| ≤ C_kd * σ ^ k * (σ + σ ^ 2) ^ k ∧
          |Analysis.euclideanPartialDeriv α gbar x| ≤ C_kd * σ ^ k * (σ + σ ^ 2) ^ k) ∧
        (Real.sqrt d * σ ≤ ‖x‖ →
          |Analysis.euclideanPartialDeriv α fbar x| ≤
            C_kd * σ ^ k * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ k ∧
          |Analysis.euclideanPartialDeriv α gbar x| ≤
            C_kd * σ ^ k * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ k) := by
  obtain ⟨_, C_k, _, hCk, hmain⟩ := shifted_potential_bounds_all_sigma (d := d) k
  refine ⟨C_k * (2 : ℝ) ^ k, by positivity,
    fun {σ} hσ1 {P Q} _ _ hP hQ {f g} hfg α hα x ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := d))
  obtain ⟨-, -, -, hder⟩ := hmain hP hQ hfg
  have h1 := hder hk α (by omega) (by omega) x
  simp only [hα] at h1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨hf_b, hg_b⟩ := h1.1 hx
    have hle : (1 + σ ^ 2) ^ k ≤ (2 : ℝ) ^ k * (σ + σ ^ 2) ^ k := by
      calc (1 + σ ^ 2) ^ k ≤ (σ + σ ^ 2) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (σ + σ ^ 2) ^ k :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ C_k * σ ^ k by positivity)
    exact ⟨hf_b.trans (hmul.trans_eq (by ring)), hg_b.trans (hmul.trans_eq (by ring))⟩
  · obtain ⟨hf_b, hg_b⟩ := h1.2 hx
    have hx_ge1 : 1 ≤ ‖x‖ := (by nlinarith : (1 : ℝ) ≤ Real.sqrt d * σ).trans hx
    have hσx_ge1 : 1 ≤ σ * ‖x‖ := by nlinarith
    have hbase : 1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖ ≤
        2 * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖) := by
      linarith [Real.sqrt_nonneg (σ * ‖x‖)]
    have hle : (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ k ≤
        (2 : ℝ) ^ k * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ k :=
      (pow_le_pow_left₀ (by positivity) hbase k).trans_eq (mul_pow _ _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ C_k * σ ^ k by positivity)
    exact ⟨hf_b.trans (hmul.trans_eq (by ring)), hg_b.trans (hmul.trans_eq (by ring))⟩

/-- Global polynomial growth bounds on optimal potentials and their partial derivatives across all
$\sigma > 0$ (`EntropicPotentialBounds.polynomial_and_deriv_bounds_subgaussian`). -/
theorem global_potential_bounds_subgaussian {d : ℕ} [NeZero d] (k : ℕ) :
    ∃ C₀ C_k : ℝ, 0 < C₀ ∧ 0 < C_k ∧
      ∀ {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedOptimalPotentialPair 1 P Q f g →
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x,
          |f x| ≤ C₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) ∧
          |g x| ≤ C₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2)) ∧
        (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
          ∀ x,
            |Analysis.euclideanPartialDeriv α f x| ≤ C_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) ∧
            |Analysis.euclideanPartialDeriv α g x| ≤ C_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k)) :=
  IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian k

/-- **Lemma 2.1** (, `sinkhornFINAL.tex:267–274`): for i.i.d. random variables
$X_0, X_1, \dots$ with $\sigma^2$-subgaussian law $P$ on $\mathbb{R}^d$, there exists a measurable
random variable $\tilde{\sigma} \ge \sigma$ such that (i) almost surely $P$ and every empirical
measure $P_n$ (`n ≥ 1`, encoded as `empiricalMeasure (X · ω) (n - 1)` on 0-indexed prefix `0..n-1`,
i.e., `empiricalMeasure (X · ω) m` for all `m : ℕ`) are uniformly $\tilde{\sigma}^2$-subgaussian,
and (ii) for every $k \in \mathbb{N}$, $\mathbb{E}[\tilde{\sigma}^{2k}] \le 2 k^k \sigma^{2k}$. -/
theorem empirical_subgaussian_proxy {d : ℕ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : IsEuclideanSubgaussian σ P)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hX_law : ∀ i, HasLaw (X i) P μ) :
    ∃ σ_tilde : Ω₀ → ℝ, Measurable σ_tilde ∧ (∀ ω, σ ≤ σ_tilde ω) ∧
      (∀ᵐ ω ∂μ, IsEuclideanSubgaussian (σ_tilde ω) P ∧
        ∀ n : ℕ, IsEuclideanSubgaussian (σ_tilde ω)
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ k : ℕ, Integrable (fun ω ↦ σ_tilde ω ^ (2 * k)) μ ∧
        ∫ ω, σ_tilde ω ^ (2 * k) ∂μ ≤ 2 * (k : ℝ) ^ k * σ ^ (2 * k) := by
  obtain ⟨σ_tilde, hm, hge, hae, hmom⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hP hX_meas hX_indep hX_law
  exact ⟨σ_tilde, hm, hge, hae, hmom⟩

end Papers.arxiv_2204_09105
