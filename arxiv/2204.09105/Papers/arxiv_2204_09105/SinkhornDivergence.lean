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

public import Papers.arxiv_2204_09105.PotentialRates
public import Papers.arxiv_2204_09105.WeightedConvergence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Convergence Rates for Sinkhorn Divergences (**Section 5**, **Theorem 5.1**)

Formalization of Section 5 (, `sinkhornFINAL.tex:964–1087`) of
`arXiv:2204.09105v1`:
- Quadratic Sinkhorn divergence $D_\varepsilon(P, Q) = S_\varepsilon(P, Q) - \frac{1}{2}(
  S_\varepsilon(P, P) + S_\varepsilon(Q, Q))$ (`sinkhornDiv`, `unitSinkhornDiv`), symmetry,
  diagonal vanishing, temperature rescaling, nonnegativity, strict definiteness, equivalence with
  weak convergence on compact supports (`tendsto_sinkhornDiv_zero_iff_weak_of_compact`), and almost
  sure empirical convergence (`tendsto_empirical_sinkhornDiv_ae`).
- Deterministic dual-potential inequalities `\eqref{divempBound2}` and
  `\eqref{divempBoundEMpTwosamples}` (`unitSinkhornDiv_le_holderDualNorm_mul_smoothNorm`,
  `unitSinkhornDiv_twoSample_le_holderDualNorm_mul_smoothNorm`) and **Theorem 5.1**
  (, `empirical_sinkhornDiv_rate_of_lt`,
  `empirical_sinkhornDiv_rate`, `empirical_sinkhornDiv_rate_diam_ge_one`).

## Formalization Notes

- For $d \ge 3$ and $D_\Omega \to 0^+$, the pure diameter factor $D_\Omega^{3d/2 + 1}$ in
   (`sinkhornFINAL.tex:979`, `983`) decays faster than the leading
  $O(D_\Omega^4)$ small-diameter regime of $D_1(P_n, P)$ (`Counterexamples.lean` and
  `README.md#formalization-notes`).
  `empirical_sinkhornDiv_rate` uses $(1 + D_\Omega)^{3d/2 + 1}$, and
  `empirical_sinkhornDiv_rate_diam_ge_one` recovers $D_\Omega^{3d/2 + 1}$ for $D_\Omega \ge 1$.
- On `sinkhornFINAL.tex:1074`, `\eqref{divempBoundEMpTwosamples}` writes $D_1(P_n, P)$ on the
  left-hand side where lines `1054–1070` derive the bound for $D_1(P_n, P'_m)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

private lemma empiricalMeasure_eq_fintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma holderSmoothNorm_nonneg_of_compact {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    0 ≤ holderSmoothNorm s Ω h := by
  rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
  rcases hΩ_ne with ⟨u₀, hu₀⟩
  exact (abs_nonneg _).trans (le_csSup (hΩ.image
    (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
      (hh.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)

private lemma holderSmoothNorm_neg_eq {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderSmoothNorm s Ω (-h) = holderSmoothNorm s Ω h := by
  rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
    Analysis.smoothNormOn_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; ext t; simp only [mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    iteratedFDeriv_neg_apply, neg_apply, abs_neg]

/-! ### 1. Definition, Symmetry, Definiteness, and Rescaling of Sinkhorn Divergence -/

/-- Quadratic Sinkhorn divergence $D_\varepsilon(P, Q) = S_\varepsilon(P, Q) -
\frac{1}{2}(S_\varepsilon(P, P) + S_\varepsilon(Q, Q))$ (`sinkhornFINAL.tex:968`). -/
@[expose] def sinkhornDiv {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  TauCeti.sinkhornDivergence quadraticTransportCost ε P Q

theorem sinkhornDiv_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    sinkhornDiv ε P Q = TauCeti.sinkhornDivergence quadraticTransportCost ε P Q := rfl

/-- Unit-temperature quadratic Sinkhorn divergence $D_1(P, Q)$ (`sinkhornFINAL.tex:979`). -/
@[expose] def unitSinkhornDiv {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sinkhornDiv 1 P Q

theorem unitSinkhornDiv_def {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    unitSinkhornDiv P Q = sinkhornDiv 1 P Q := rfl

/-- Explicit expansion $D_\varepsilon(P, Q) = S_\varepsilon(P, Q) - \frac{1}{2}(S_\varepsilon(P, P)
+ S_\varepsilon(Q, Q))$ (`sinkhornFINAL.tex:968`). -/
theorem sinkhornDiv_eq_entropicCost {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    sinkhornDiv ε P Q =
      entropicCost ε P Q - (entropicCost ε P P + entropicCost ε Q Q) / 2 := by
  rw [sinkhornDiv_def, TauCeti.sinkhornDivergence_def, entropicCost_def, entropicCost_def,
    entropicCost_def]
  ring

/-- Diagonal vanishing $D_\varepsilon(P, P) = 0$ (`sinkhornFINAL.tex:969`). -/
@[simp]
theorem sinkhornDiv_self {d : ℕ} (ε : ℝ≥0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    sinkhornDiv ε P P = 0 :=
  TauCeti.sinkhornDivergence_self quadraticTransportCost ε P

/-- Symmetry of quadratic entropic transportation cost $S_\varepsilon(P, Q) = S_\varepsilon(Q, P)$
for finite measures. -/
theorem entropicCost_symm {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    entropicCost ε P Q = entropicCost ε Q P := by
  let E := EuclideanSpace ℝ (Fin d)
  have hc_m : Measurable (quadraticTransportCost (d := d)) := by
    have heq : quadraticTransportCost (d := d) =
        fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
    rw [heq]; fun_prop
  have hle : ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      TauCeti.entropicTransportCost quadraticTransportCost ε μ ν ≤
        TauCeti.entropicTransportCost quadraticTransportCost ε ν μ := by
    intro μ ν _ _
    refine TauCeti.le_entropicTransportCost fun π hπ ↦ ?_
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hπ_swap : TauCeti.IsCoupling (π.map Prod.swap) μ ν :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hπ.snd_eq,
       by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hπ.fst_eq⟩
    refine (TauCeti.entropicTransportCost_le hπ_swap quadraticTransportCost ε).trans ?_
    have hcost : ∫⁻ z, quadraticTransportCost z ∂π.map Prod.swap =
        ∫⁻ z, quadraticTransportCost z ∂π := by
      rw [lintegral_map hc_m measurable_swap]
      refine lintegral_congr fun z ↦ ?_
      rw [quadraticTransportCost_def, quadraticTransportCost_def]
      dsimp only [Prod.swap]; rw [norm_sub_rev]
    have hkl : klDiv (π.map Prod.swap) (μ.prod ν) ≤ klDiv π (ν.prod μ) := by
      rw [← Measure.prod_swap (μ := ν) (ν := μ)]
      exact klDiv_map_le π (ν.prod μ) measurable_swap
    rw [hcost]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkl zero_le)
  rw [entropicCost_def, entropicCost_def]
  exact congr_arg ENNReal.toReal (le_antisymm (hle P Q) (hle Q P))

/-- Symmetry $D_\varepsilon(P, Q) = D_\varepsilon(Q, P)$ (`sinkhornFINAL.tex:969`). -/
theorem sinkhornDiv_symm {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sinkhornDiv ε P Q = sinkhornDiv ε Q P := by
  rw [sinkhornDiv_eq_entropicCost, sinkhornDiv_eq_entropicCost, entropicCost_symm ε P Q]
  ring

/-- Temperature-rescaling identity $D_\varepsilon(P, Q) = \varepsilon D_1(P^\varepsilon,
Q^\varepsilon)$. -/
theorem sinkhornDiv_eq_mul_unitSinkhornDiv_rescaled {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sinkhornDiv ε P Q =
      (ε : ℝ) * unitSinkhornDiv (rescaledMeasure ε P) (rescaledMeasure ε Q) := by
  have : IsFiniteMeasure (rescaledMeasure ε P) := by
    rw [rescaledMeasure_def]; infer_instance
  have : IsFiniteMeasure (rescaledMeasure ε Q) := by
    rw [rescaledMeasure_def]; infer_instance
  rw [sinkhornDiv_eq_entropicCost, unitSinkhornDiv_def, sinkhornDiv_eq_entropicCost,
    entropicCost_eq_mul_unitEntropicCost_rescaled hε P Q,
    entropicCost_eq_mul_unitEntropicCost_rescaled hε P P,
    entropicCost_eq_mul_unitEntropicCost_rescaled hε Q Q,
    unitEntropicCost_def, unitEntropicCost_def, unitEntropicCost_def]
  ring

/-- Nonnegativity $D_\varepsilon(P, Q) \ge 0$ for compactly supported probability measures
(`sinkhornFINAL.tex:970`). -/
theorem sinkhornDiv_nonneg_of_compact {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) :
    0 ≤ sinkhornDiv ε P Q :=
  sinkhornDivergence_quadratic_nonneg_of_compact hε hΩ hPΩ hQΩ

/-- Strict definiteness $D_\varepsilon(P, Q) = 0 \iff P = Q$ for compactly supported probability
measures (`sinkhornFINAL.tex:970`). -/
theorem sinkhornDiv_eq_zero_iff_of_compact {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) :
    sinkhornDiv ε P Q = 0 ↔ P = Q :=
  sinkhornDivergence_quadratic_eq_zero_iff_of_compact hε hΩ hPΩ hQΩ

/-- Symmetry of optimal Schrödinger potential pairs: if $(f, g)$ is optimal for $(P, Q)$, then
$(g, f)$ is optimal for $(Q, P)$. -/
theorem isOptimalPotentialPair_symm {d : ℕ} {ε : ℝ≥0}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsOptimalPotentialPair ε P Q f g) :
    IsOptimalPotentialPair ε Q P g f := by
  rw [isOptimalPotentialPair_iff] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq : (fun x ↦ Real.exp ((g y + f x - ‖y - x‖ ^ 2 / 2) / ε)) =
        fun x ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) := by
      ext x; congr 1; rw [norm_sub_rev]; ring
    rw [heq]; exact h.2.2.2.2.2 y
  · have heq : (fun y ↦ Real.exp ((g y + f x - ‖y - x‖ ^ 2 / 2) / ε)) =
        fun y ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) := by
      ext y; congr 1; rw [norm_sub_rev]; ring
    rw [heq]; exact h.2.2.2.2.1 x

/-! ### 2. Weak-Convergence Continuity, Compact Metrization, and Empirical Convergence -/

/-- Sample-space continuity of one-sample empirical Sinkhorn divergence `w ↦ D_ε(P_w, Q)`. -/
theorem continuous_sinkhornDiv_empirical_oneSample {d : ℕ} [NeZero d]
    {κ : Type*} [Fintype κ] [Nonempty κ] {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) :
    Continuous (fun w : κ → EuclideanSpace ℝ (Fin d) ↦
      sinkhornDiv ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure _) Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun w : κ → E ↦
      sinkhornDiv ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q) =
      fun w ↦ entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q -
        (entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) + entropicCost ε Q Q) /
          2 :=
    funext fun w ↦ sinkhornDiv_eq_entropicCost ε
      (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q
  rw [heq]
  have hdiag : Continuous (fun w : κ → E ↦
      entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E)) :=
    (continuous_entropicCost_empirical_twoSample (d := d) (κ := κ) (ι := κ) hε).comp
      (continuous_id.prodMk continuous_id)
  exact (continuous_entropicCost_empirical_oneSample (κ := κ) hε hQ).sub
    ((hdiag.add continuous_const).div_const 2)

/-- Sample-space continuity of two-sample empirical Sinkhorn divergence
`(w, v) ↦ D_ε(P_w, P_v)`. -/
theorem continuous_sinkhornDiv_empirical_twoSample {d : ℕ} [NeZero d]
    {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    Continuous (fun uv : (κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d)) ↦
      sinkhornDiv ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure (EuclideanSpace ℝ (Fin d)))
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 :
          Measure (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun uv : (κ → E) × (ι → E) ↦
      sinkhornDiv ε (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) =
      fun uv ↦ entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) -
        (entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E) +
         entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) / 2 :=
    funext fun uv ↦ sinkhornDiv_eq_entropicCost ε
      (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)
  rw [heq]
  have h11 : Continuous (fun uv : (κ → E) × (ι → E) ↦
      entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)) :=
    (continuous_entropicCost_empirical_twoSample (d := d) (κ := κ) (ι := κ) hε).comp
      (continuous_fst.prodMk continuous_fst)
  have h22 : Continuous (fun uv : (κ → E) × (ι → E) ↦
      entropicCost ε (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) :=
    (continuous_entropicCost_empirical_twoSample (d := d) (κ := ι) (ι := ι) hε).comp
      (continuous_snd.prodMk continuous_snd)
  exact (continuous_entropicCost_empirical_twoSample (d := d) (κ := κ) (ι := ι) hε).sub
    ((h11.add h22).div_const 2)

private lemma abs_sub_clamp_le {B : ℝ} (hB : 0 < B) (t : ℝ) :
    |t - max (-B) (min B t)| ≤ 2 * t ^ 2 / B := by
  by_cases ht : |t| ≤ B
  · have hlt := abs_le.1 ht
    have heq : max (-B) (min B t) = t := by
      rw [min_eq_right hlt.2, max_eq_right hlt.1]
    rw [heq, sub_self, abs_zero]
    positivity
  · push Not at ht
    have hlo : -B ≤ max (-B) (min B t) := le_max_left _ _
    have hhi : max (-B) (min B t) ≤ B := max_le (by linarith) (min_le_left _ _)
    have hcl_abs : |max (-B) (min B t)| ≤ B := abs_le.2 ⟨hlo, hhi⟩
    have hsum : |t - max (-B) (min B t)| ≤ 2 * |t| := by
      linarith [abs_sub t (max (-B) (min B t))]
    have hmul : 2 * |t| ≤ 2 * t ^ 2 / B := by
      rw [le_div_iff₀ hB]
      have hsq : |t| * |t| = t ^ 2 := (sq |t|).symm.trans (sq_abs t)
      nlinarith
    exact hsum.trans hmul

private lemma tendsto_integral_of_weak_subgaussian_quad {d : ℕ} [NeZero d] {σ : ℝ}
    {P_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {P₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hw : Tendsto P_seq atTop (𝓝 P₀))
    (hP₀ : IsEuclideanSubgaussian σ (P₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hPk : ∀ k, IsEuclideanSubgaussian σ (P_seq k : Measure (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_c : Continuous φ)
    {C : ℝ} (hφ_bd : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(P_seq k : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 (∫ x, φ x ∂(P₀ : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hσ_pos := hP₀.sigma_pos
  let M₄ : ℝ := 1 + 2 * (2 * (d : ℝ) * σ ^ 2) ^ 2
  have hM₄_pos : 0 < M₄ := by dsimp only [M₄]; positivity
  have hint_φ : ∀ (μ : Measure E) [IsProbabilityMeasure μ], IsEuclideanSubgaussian σ μ →
      Integrable φ μ ∧
      ∀ B : ℝ, 0 < B →
        |∫ x, φ x ∂μ - ∫ x, max (-B) (min B (φ x)) ∂μ| ≤
          (4 * C ^ 2 * M₄) / B := by
    intro μ _ hμ
    have hdom : Integrable (fun x : E ↦ C * (1 + ‖x‖ ^ 2)) μ :=
      ((integrable_const 1).add (hμ.integrable_norm_pow 2)).const_mul C
    have hφ_i : Integrable φ μ :=
      hdom.mono' hφ_c.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bd x)
    refine ⟨hφ_i, fun B hB ↦ ?_⟩
    let g_B : E → ℝ := fun x ↦ max (-B) (min B (φ x))
    have hg_c : Continuous g_B := continuous_const.max (continuous_const.min hφ_c)
    have hg_i : Integrable g_B μ :=
      (integrable_const B).mono' hg_c.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    have h4_bd : ∫ x : E, (1 + ‖x‖ ^ 4) ∂μ ≤ M₄ := by
      rw [integral_add (integrable_const 1) (hμ.integrable_norm_pow 4), integral_const]
      have h1 : μ.real univ = 1 := by simp
      rw [smul_eq_mul, h1, mul_one]
      have hm4 := hμ.integral_norm_pow_two_mul_le (k := 2) (by omega)
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [show 2 * 2 = 4 by omega, hfac] at hm4
      dsimp only [M₄]; linarith
    have hpt : ∀ x : E, |φ x - g_B x| ≤ (4 * C ^ 2 / B) * (1 + ‖x‖ ^ 4) := fun x ↦ by
      have h1 := abs_sub_clamp_le hB (φ x)
      have hsq_φ : (φ x) ^ 2 ≤ 2 * C ^ 2 * (1 + ‖x‖ ^ 4) := by
        have habs := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd x) 2
        rw [sq_abs, mul_pow] at habs
        have h14 : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
          have : (1 - ‖x‖ ^ 2) ^ 2 ≥ 0 := sq_nonneg _
          have hpow4 : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := by ring
          nlinarith
        exact habs.trans ((mul_le_mul_of_nonneg_left h14 (sq_nonneg C)).trans_eq (by ring))
      exact h1.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_φ zero_le_two) hB.le).trans_eq (by ring))
    have hmaj_i : Integrable (fun x : E ↦ (4 * C ^ 2 / B) * (1 + ‖x‖ ^ 4)) μ :=
      ((integrable_const 1).add (hμ.integrable_norm_pow 4)).const_mul _
    rw [← integral_sub hφ_i hg_i, ← Real.norm_eq_abs]
    calc ‖∫ x, (φ x - g_B x) ∂μ‖
      _ ≤ ∫ x, ‖φ x - g_B x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (4 * C ^ 2 / B) * (1 + ‖x‖ ^ 4) ∂μ :=
          integral_mono (hφ_i.sub hg_i).norm hmaj_i fun x ↦ by
            rw [Real.norm_eq_abs]; exact hpt x
      _ = (4 * C ^ 2 / B) * ∫ x, (1 + ‖x‖ ^ 4) ∂μ := integral_const_mul _ _
      _ ≤ (4 * C ^ 2 / B) * M₄ := mul_le_mul_of_nonneg_left h4_bd (by positivity)
      _ = (4 * C ^ 2 * M₄) / B := by ring
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let B : ℝ := (12 * C ^ 2 * M₄ + δ) / δ
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have htail_lt : (4 * C ^ 2 * M₄) / B < δ / 3 := by
    rw [div_lt_iff₀ hB_pos]
    dsimp only [B]
    have hmul : δ / 3 * ((12 * C ^ 2 * M₄ + δ) / δ) = 4 * C ^ 2 * M₄ + δ / 3 := by
      field_simp [hδ.ne']; ring
    linarith
  let φ_bcf : E →ᵇ ℝ :=
    ⟨⟨fun x ↦ max (-B) (min B (φ x)), continuous_const.max (continuous_const.min hφ_c)⟩,
     2 * B, fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx1 : -B ≤ max (-B) (min B (φ x)) := le_max_left _ _
      have hx2 : max (-B) (min B (φ x)) ≤ B := max_le (by linarith) (min_le_left _ _)
      have hy1 : -B ≤ max (-B) (min B (φ y)) := le_max_left _ _
      have hy2 : max (-B) (min B (φ y)) ≤ B := max_le (by linarith) (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩⟩
  have hwk_B := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw) φ_bcf
  filter_upwards [Metric.tendsto_nhds.1 hwk_B (δ / 3) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have hb_k := (hint_φ (P_seq k) (hPk k)).2 B hB_pos
  have hb_0 := (hint_φ P₀ hP₀).2 B hB_pos
  have htri1 := abs_sub_le (∫ x, φ x ∂(P_seq k : Measure E))
    (∫ x, φ_bcf x ∂(P_seq k : Measure E)) (∫ x, φ x ∂(P₀ : Measure E))
  have htri2 := abs_sub_le (∫ x, φ_bcf x ∂(P_seq k : Measure E))
    (∫ x, φ_bcf x ∂(P₀ : Measure E)) (∫ x, φ x ∂(P₀ : Measure E))
  rw [abs_sub_comm (∫ x, φ_bcf x ∂(P₀ : Measure E))] at htri2
  change |∫ x, φ_bcf x ∂(P_seq k : Measure E) - ∫ x, φ_bcf x ∂(P₀ : Measure E)| < δ / 3 at hk
  change |∫ x, φ x ∂(P_seq k : Measure E) - ∫ x, φ_bcf x ∂(P_seq k : Measure E)| ≤ _ at hb_k
  change |∫ x, φ x ∂(P₀ : Measure E) - ∫ x, φ_bcf x ∂(P₀ : Measure E)| ≤ _ at hb_0
  linarith

/-- Weak-convergence continuity of $S_\varepsilon(P_k, Q_k)$ along uniformly subgaussian sequences
(`ε ≠ 0`). -/
theorem tendsto_entropicCost_of_weak_subgaussian {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {σ : ℝ}
    {P_seq Q_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {P₀ Q₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hP_weak : Tendsto P_seq atTop (𝓝 P₀))
    (hQ_weak : Tendsto Q_seq atTop (𝓝 Q₀))
    (hP₀ : IsEuclideanSubgaussian σ (P₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ₀ : IsEuclideanSubgaussian σ (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hPk : ∀ k, IsEuclideanSubgaussian σ (P_seq k : Measure (EuclideanSpace ℝ (Fin d))))
    (hQk : ∀ k, IsEuclideanSubgaussian σ (Q_seq k : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun k ↦ entropicCost ε
        (P_seq k : Measure (EuclideanSpace ℝ (Fin d)))
        (Q_seq k : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 (entropicCost ε
        (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
        (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let T_dil : E → E := fun x ↦ a • x
  have hT_c : Continuous T_dil := continuous_const_smul a
  let P'_seq : ℕ → ProbabilityMeasure E := fun k ↦ (P_seq k).map T_dil
  let Q'_seq : ℕ → ProbabilityMeasure E := fun k ↦ (Q_seq k).map T_dil
  let P'₀ : ProbabilityMeasure E := P₀.map T_dil
  let Q'₀ : ProbabilityMeasure E := Q₀.map T_dil
  have hP'_w : Tendsto P'_seq atTop (𝓝 P'₀) :=
    (ProbabilityMeasure.continuous_map hT_c).continuousAt.tendsto.comp hP_weak
  have hQ'_w : Tendsto Q'_seq atTop (𝓝 Q'₀) :=
    (ProbabilityMeasure.continuous_map hT_c).continuousAt.tendsto.comp hQ_weak
  have hco_P : ∀ μ : ProbabilityMeasure E,
      ((μ.map T_dil : ProbabilityMeasure E) : Measure E) =
        rescaledMeasure ε (μ : Measure E) := fun μ ↦ by
    rw [ProbabilityMeasure.toMeasure_map, rescaledMeasure_def]
  have hP'₀_sub : IsEuclideanSubgaussian (a * σ) (P'₀ : Measure E) := by
    rw [hco_P]; exact isEuclideanSubgaussian_rescaledMeasure hε hP₀
  have hQ'₀_sub : IsEuclideanSubgaussian (a * σ) (Q'₀ : Measure E) := by
    rw [hco_P]; exact isEuclideanSubgaussian_rescaledMeasure hε hQ₀
  have hPk'_sub : ∀ k, IsEuclideanSubgaussian (a * σ) (P'_seq k : Measure E) := fun k ↦ by
    rw [hco_P]; exact isEuclideanSubgaussian_rescaledMeasure hε (hPk k)
  have hQk'_sub : ∀ k, IsEuclideanSubgaussian (a * σ) (Q'_seq k : Measure E) := fun k ↦ by
    rw [hco_P]; exact isEuclideanSubgaussian_rescaledMeasure hε (hQk k)
  -- Unit-temperature convergence on `(P'_seq, Q'_seq)`
  obtain ⟨hf₀_c, _, hfg₀⟩ := normalizedPotentialPair_spec one_ne_zero hP'₀_sub hQ'₀_sub
  have hf_gs := (tendsto_normGs_of_weak_subgaussian 0 hP'_w hQ'_w hP'₀_sub hQ'₀_sub
    hPk'_sub hQk'_sub hfg₀
    (fun k ↦ (normalizedPotentialPair_spec one_ne_zero (hPk'_sub k) (hQk'_sub k)).2.2)).1
  obtain ⟨C_gl, _, hCgl_pos, _, hgl⟩ := global_potential_bounds_subgaussian (d := d) 0
  obtain ⟨_, _, hbd_f₀, -⟩ := hgl hP'₀_sub hQ'₀_sub hfg₀
  let K₀ : ℝ := C_gl * (1 + (a * σ) ^ 4)
  have hf₀_quad : ∀ x : E,
      |normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E) x| ≤
        K₀ * (1 + ‖x‖ ^ 2) := fun x ↦ by
    simpa only [Analysis.euclideanPartialDeriv_zero, K₀, mul_assoc] using (hbd_f₀ x).1
  have hint_f₀_tend := tendsto_integral_of_weak_subgaussian_quad hP'_w hP'₀_sub hPk'_sub
    hf₀_c.continuous hf₀_quad
  let M₃ : ℝ := 1 + 4 * Real.sqrt 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * (a * σ) ^ 3
  have hdiff_tend : Tendsto (fun k ↦
      ∫ x, normalizedPotentialLeft 1 (P'_seq k : Measure E) (Q'_seq k : Measure E) x
          ∂(P'_seq k : Measure E) -
        ∫ x, normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E) x
          ∂(P'_seq k : Measure E)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa only [ zero_mul ] using hf_gs.mul_const M₃)
    obtain ⟨hfk_c, _, hfgk⟩ := normalizedPotentialPair_spec one_ne_zero (hPk'_sub k) (hQk'_sub k)
    rw [isNormalizedOptimalPotentialPair_iff] at hfgk
    have hf₀_ik : Integrable (normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E))
        (P'_seq k : Measure E) :=
      (((integrable_const 1).add ((hPk'_sub k).integrable_norm_pow 2)).const_mul K₀).mono'
        hf₀_c.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf₀_quad x)
    rw [← integral_sub hfgk.1.2.2.1 hf₀_ik]
    let u_k := normalizedPotentialLeft 1 (P'_seq k : Measure E) (Q'_seq k : Measure E) -
      normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E)
    have hu_mem : u_k ∈ weightedSpaceGs d 0 := by
      obtain ⟨_, _, hbd_fk, -⟩ := hgl (hPk'_sub k) (hQk'_sub k)
        (by rwa [isNormalizedOptimalPotentialPair_iff])
      rw [weightedSpaceGs_def]
      refine mem_iUnion₂.2 ⟨C_gl * (1 + (a * σ) ^ 4) * 4 + 1, by positivity, ?_⟩
      rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
      refine ⟨(hfk_c.sub hf₀_c).of_le (WithTop.coe_le_coe.2 le_top), fun x ↦ ?_,
        fun α h1 h0 _ ↦ by omega⟩
      have h1 := (hbd_fk x).1
      have h2 := (hbd_f₀ x).1
      have h23 : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 3) := by
        by_cases hx1 : ‖x‖ ≤ 1
        · have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
          have : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
          linarith
        · push Not at hx1
          have : ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := pow_le_pow_right₀ hx1.le (by omega)
          have : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
          linarith
      calc |u_k x| ≤ |normalizedPotentialLeft 1 (P'_seq k : Measure E) (Q'_seq k : Measure E) x| +
              |normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E) x| :=
            abs_sub _ _
        _ ≤ C_gl * (1 + (a * σ) ^ 4) * (1 + ‖x‖ ^ 2) +
              C_gl * (1 + (a * σ) ^ 4) * (1 + ‖x‖ ^ 2) := add_le_add h1 h2
        _ ≤ C_gl * (1 + (a * σ) ^ 4) * (4 * (1 + ‖x‖ ^ 3)) + 1 * (1 + ‖x‖ ^ 3) := by
            have := mul_le_mul_of_nonneg_left h23
              (by positivity : 0 ≤ 2 * C_gl * (1 + (a * σ) ^ 4))
            have : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
            linarith
        _ = (C_gl * (1 + (a * σ) ^ 4) * 4 + 1) * (1 + ‖x‖ ^ 3) := by ring
    have hu_cls := mem_weightedClassGs_normGs hu_mem
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hu_cls
    have hdom_k : Integrable (fun x : E ↦ normGs 0 u_k * (1 + ‖x‖ ^ 3)) (P'_seq k : Measure E) :=
      ((integrable_const 1).add ((hPk'_sub k).integrable_norm_pow 3)).const_mul _
    calc ‖∫ x, u_k x ∂(P'_seq k : Measure E)‖
      _ ≤ ∫ x, ‖u_k x‖ ∂(P'_seq k : Measure E) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, normGs 0 u_k * (1 + ‖x‖ ^ 3) ∂(P'_seq k : Measure E) :=
          integral_mono (hfgk.1.2.2.1.sub hf₀_ik).norm hdom_k fun x ↦ by
            rw [Real.norm_eq_abs]; exact hu_cls.2.1 x
      _ = normGs 0 u_k * ∫ x, (1 + ‖x‖ ^ 3) ∂(P'_seq k : Measure E) := integral_const_mul _ _
      _ ≤ normGs 0 u_k * M₃ := by
          refine mul_le_mul_of_nonneg_left ?_ (normGs_nonneg 0 u_k)
          rw [integral_add (integrable_const 1) ((hPk'_sub k).integrable_norm_pow 3),
            integral_const]
          have h1 : (P'_seq k : Measure E).real univ = 1 := by simp
          rw [smul_eq_mul, h1, mul_one]
          have hm3 := (hPk'_sub k).integral_norm_pow_three_le
          dsimp only [M₃]; linarith
  have hint_fk_tend : Tendsto (fun k ↦
      ∫ x, normalizedPotentialLeft 1 (P'_seq k : Measure E) (Q'_seq k : Measure E) x
        ∂(P'_seq k : Measure E)) atTop
      (𝓝 (∫ x, normalizedPotentialLeft 1 (P'₀ : Measure E) (Q'₀ : Measure E) x
        ∂(P'₀ : Measure E))) := by
    have hadd := hdiff_tend.add hint_f₀_tend
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ sub_add_cancel _ _
  have hunit_eq : ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      IsEuclideanSubgaussian (a * σ) μ → IsEuclideanSubgaussian (a * σ) ν →
      unitEntropicCost μ ν = 2 * ∫ x, normalizedPotentialLeft 1 μ ν x ∂μ := by
    intro μ ν _ _ hμ hν
    obtain ⟨_, _, hfg⟩ := normalizedPotentialPair_spec one_ne_zero hμ hν
    rw [isNormalizedOptimalPotentialPair_iff, IsNormalizedSchroedingerPair_def] at hfg
    rw [unitEntropicCost_def, entropicCost_def]; linarith [hfg.2.1]
  have hfn_eq : (fun k ↦ entropicCost ε (P_seq k : Measure E) (Q_seq k : Measure E)) =
      fun k ↦ (ε : ℝ) * (2 * ∫ x, normalizedPotentialLeft 1
        (P'_seq k : Measure E) (Q'_seq k : Measure E) x ∂(P'_seq k : Measure E)) :=
    funext fun k ↦ by
      rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε, ← hco_P (P_seq k),
        ← hco_P (Q_seq k), hunit_eq _ _ (hPk'_sub k) (hQk'_sub k)]
  have hlim_eq : entropicCost ε (P₀ : Measure E) (Q₀ : Measure E) =
      (ε : ℝ) * (2 * ∫ x, normalizedPotentialLeft 1
        (P'₀ : Measure E) (Q'₀ : Measure E) x ∂(P'₀ : Measure E)) := by
    rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε, ← hco_P P₀, ← hco_P Q₀,
      hunit_eq _ _ hP'₀_sub hQ'₀_sub]
  rw [hfn_eq, hlim_eq]
  exact (hint_fk_tend.const_mul 2).const_mul (ε : ℝ)

/-- Weak-convergence continuity of $D_\varepsilon(P_k, Q_k)$ along uniformly subgaussian sequences
(`ε ≠ 0`). -/
theorem tendsto_sinkhornDiv_of_weak_subgaussian {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {σ : ℝ}
    {P_seq Q_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {P₀ Q₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hP_weak : Tendsto P_seq atTop (𝓝 P₀))
    (hQ_weak : Tendsto Q_seq atTop (𝓝 Q₀))
    (hP₀ : IsEuclideanSubgaussian σ (P₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ₀ : IsEuclideanSubgaussian σ (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hPk : ∀ k, IsEuclideanSubgaussian σ (P_seq k : Measure (EuclideanSpace ℝ (Fin d))))
    (hQk : ∀ k, IsEuclideanSubgaussian σ (Q_seq k : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun k ↦ sinkhornDiv ε
        (P_seq k : Measure (EuclideanSpace ℝ (Fin d)))
        (Q_seq k : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 (sinkhornDiv ε
        (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
        (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun k ↦ sinkhornDiv ε (P_seq k : Measure E) (Q_seq k : Measure E)) =
      fun k ↦ entropicCost ε (P_seq k : Measure E) (Q_seq k : Measure E) -
        (entropicCost ε (P_seq k : Measure E) (P_seq k : Measure E) +
         entropicCost ε (Q_seq k : Measure E) (Q_seq k : Measure E)) / 2 :=
    funext fun k ↦ sinkhornDiv_eq_entropicCost ε (P_seq k : Measure E) (Q_seq k : Measure E)
  rw [heq, sinkhornDiv_eq_entropicCost ε (P₀ : Measure E) (Q₀ : Measure E)]
  exact (tendsto_entropicCost_of_weak_subgaussian hε hP_weak hQ_weak hP₀ hQ₀ hPk hQk).sub
    (((tendsto_entropicCost_of_weak_subgaussian hε hP_weak hP_weak hP₀ hP₀ hPk hPk).add
      (tendsto_entropicCost_of_weak_subgaussian hε hQ_weak hQ_weak hQ₀ hQ₀ hQk hQk)).div_const 2)

/-- Equivalence of convergence in Sinkhorn divergence and weak convergence on compact sets
(`sinkhornFINAL.tex:970`): for probability measures supported on compact $\Omega \subset
\mathbb{R}^d$ and $\varepsilon > 0$, $D_\varepsilon(P_k, P) \to 0 \iff P_k \xrightarrow{w} P$. -/
theorem tendsto_sinkhornDiv_zero_iff_weak_of_compact {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hPkΩ : ∀ k, (P_seq k : Measure (EuclideanSpace ℝ (Fin d))) Ωᶜ = 0)
    (hPΩ : (P : Measure (EuclideanSpace ℝ (Fin d))) Ωᶜ = 0) :
    Tendsto (fun k ↦ sinkhornDiv ε
        (P_seq k : Measure (EuclideanSpace ℝ (Fin d)))
        (P : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) ↔
      Tendsto P_seq atTop (𝓝 P) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hΩ_ne : Ω.Nonempty := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h1 : (P : Measure E) univ = 1 := measure_univ
      rw [compl_empty] at hPΩ; exact one_ne_zero (h1.symm.trans hPΩ)
    · exact hne
  -- Uniform subgaussian parameter on `Ω`
  let R_Ω : ℝ := sSup ((fun x : E ↦ ‖x‖) '' Ω)
  have hR_nn : 0 ≤ R_Ω := by
    rcases hΩ_ne with ⟨x₀, hx₀⟩
    exact (norm_nonneg x₀).trans
      (le_csSup (hΩ.image continuous_norm).bddAbove ⟨x₀, hx₀, rfl⟩)
  let σ_Ω : ℝ := (R_Ω + 1) / Real.sqrt (Real.log 2)
  have hsub_Ω : ∀ (μ : Measure E) [IsProbabilityMeasure μ], μ Ωᶜ = 0 →
      IsEuclideanSubgaussian σ_Ω μ := by
    intro μ _ hμΩ
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
    have hae : ∀ᵐ x ∂μ, ‖x‖ ≤ R_Ω := by
      rw [ae_iff]
      have hsub : {x : E | ¬‖x‖ ≤ R_Ω} ⊆ Ωᶜ := fun x hx hx_in ↦
        hx (le_csSup (hΩ.image continuous_norm).bddAbove ⟨x, hx_in, rfl⟩)
      exact measure_mono_null hsub hμΩ
    refine isEuclideanSubgaussian_of_norm_ae_le (by dsimp only [σ_Ω]; positivity) hR_nn hae ?_
    dsimp only [σ_Ω]
    rw [div_pow, Real.sq_sqrt hlog2.le]
    calc R_Ω ^ 2 ≤ (R_Ω + 1) ^ 2 := by nlinarith
      _ ≤ 2 * (d : ℝ) * (R_Ω + 1) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ = 2 * (d : ℝ) * ((R_Ω + 1) ^ 2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
  constructor
  · intro hD_zero
    let S : Set (ProbabilityMeasure E) := {μ | (μ : Measure E) Ωᶜ = 0}
    have hS_comp : IsCompact S := by
      apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).isCompact_iff.2
      have himg : ProbabilityMeasure.toFiniteMeasure '' S =
          {ν : FiniteMeasure E | ν.mass ≤ 1 ∧ ν Ωᶜ = 0} ∩
          {ν : FiniteMeasure E | ν.mass = 1} := by
        ext ν
        simp only [S, mem_image, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨μ, hμ, rfl⟩
          have hmass1 : μ.toFiniteMeasure.mass = 1 := by
            apply ENNReal.coe_injective
            rw [FiniteMeasure.ennreal_mass,
              ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, measure_univ,
              ENNReal.coe_one]
          refine ⟨⟨hmass1.le, ?_⟩, hmass1⟩
          rwa [FiniteMeasure.null_iff_toMeasure_null]
        · rintro ⟨⟨_, hνΩ⟩, hmass⟩
          have hprob : IsProbabilityMeasure (ν : Measure E) := ⟨by
            rw [← FiniteMeasure.ennreal_mass, hmass, ENNReal.coe_one]⟩
          let μ₀ : ProbabilityMeasure E := ⟨(ν : Measure E), hprob⟩
          refine ⟨μ₀, ?_, ?_⟩
          · change (ν : Measure E) Ωᶜ = 0
            rwa [← FiniteMeasure.null_iff_toMeasure_null]
          · apply FiniteMeasure.toMeasure_injective; rfl
      rw [himg]
      exact (isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hΩ).inter_right
        (isClosed_eq (by fun_prop) continuous_const)
    by_contra hnot_tend
    rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot_tend
    obtain ⟨U, hU_nhds, hfreq⟩ := hnot_tend
    obtain ⟨φ, hφ_mono, hφ_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨Q, hQ_mem, ψ, hψ_mono, hsub_tend⟩ := hS_comp.tendsto_subseq (fun m ↦ hPkΩ (φ m))
    have hD_sub1 : Tendsto
        (fun r ↦ sinkhornDiv ε (P_seq (φ (ψ r)) : Measure E) (P : Measure E))
        atTop (𝓝 (sinkhornDiv ε (Q : Measure E) (P : Measure E))) :=
      tendsto_sinkhornDiv_of_weak_subgaussian hε hsub_tend tendsto_const_nhds
        (hsub_Ω (Q : Measure E) hQ_mem) (hsub_Ω (P : Measure E) hPΩ)
        (fun r ↦ hsub_Ω _ (hPkΩ (φ (ψ r)))) (fun _ ↦ hsub_Ω _ hPΩ)
    have hD_sub2 : Tendsto
        (fun r ↦ sinkhornDiv ε (P_seq (φ (ψ r)) : Measure E) (P : Measure E))
        atTop (𝓝 0) :=
      hD_zero.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hD_QP : sinkhornDiv ε (Q : Measure E) (P : Measure E) = 0 :=
      tendsto_nhds_unique hD_sub1 hD_sub2
    have hQP_eq : Q = P := ProbabilityMeasure.toMeasure_injective
      ((sinkhornDiv_eq_zero_iff_of_compact hε hΩ hQ_mem hPΩ).1 hD_QP)
    subst hQP_eq
    obtain ⟨r, hr⟩ := (hsub_tend.eventually hU_nhds).exists
    exact hφ_notMem (ψ r) hr
  · intro hweak
    have ht := tendsto_sinkhornDiv_of_weak_subgaussian hε hweak tendsto_const_nhds
      (hsub_Ω (P : Measure E) hPΩ) (hsub_Ω (P : Measure E) hPΩ)
      (fun k ↦ hsub_Ω _ (hPkΩ k)) (fun _ ↦ hsub_Ω _ hPΩ)
    rwa [sinkhornDiv_self] at ht

/-- Almost sure convergence of empirical Sinkhorn divergences $D_\varepsilon(P_n, P) \to 0$ and
$D_\varepsilon(P_n, P'_m) \to 0$ (`sinkhornFINAL.tex:974`) for subgaussian $P$ (including every
compactly supported $P \in \mathcal{P}(\Omega)$). -/
theorem tendsto_empirical_sinkhornDiv_ae {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : IsEuclideanSubgaussian σ P)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) P μ) :
    ∀ᵐ ω ∂μ,
      let Pn : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _);
      let Pm : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _);
      Tendsto (fun n ↦ sinkhornDiv ε (Pn n) P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sinkhornDiv ε (Pn n) (Pm n)) atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
        |sinkhornDiv ε (Pn n) (Pm m)| < δ := by
  let E := EuclideanSpace ℝ (Fin d)
  let P_pm : ProbabilityMeasure E := ⟨P, inferInstance⟩
  obtain ⟨σX, _, _, hX_sub, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hP hX_m hX_ind hX_law
  obtain ⟨σY, _, _, hY_sub, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hP hY_m hY_ind hY_law
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦ (hX_law i).identDistrib (hX_law 0)
  have hY_id : ∀ j, IdentDistrib (Y j) (Y 0) μ μ := fun j ↦ (hY_law j).identDistrib (hY_law 0)
  have hw_X : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n) atTop (𝓝 P_pm) := by
    filter_upwards [(TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
      hX_ind hX_id).tendsto_empiricalMeasure_ae] with ω hω
    have heq : (⟨μ.map (X 0), (hX_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) = P_pm :=
      Subtype.ext (hX_law 0).map_eq
    rwa [heq] at hω
  have hw_Y : ∀ᵐ ω ∂μ,
      Tendsto (fun m ↦ TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m) atTop (𝓝 P_pm) := by
    filter_upwards [(TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
      hY_ind hY_id).tendsto_empiricalMeasure_ae] with ω hω
    have heq : (⟨μ.map (Y 0), (hY_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) = P_pm :=
      Subtype.ext (hY_law 0).map_eq
    rwa [heq] at hω
  filter_upwards [hX_sub, hY_sub, hw_X, hw_Y] with ω hXs hYs hXw hYw
  let τ : ℝ := max (σX ω) (σY ω)
  have hP_τ : IsEuclideanSubgaussian τ (P_pm : Measure E) := hXs.1.mono (le_max_left _ _)
  have hPn_τ : ∀ n, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) :=
    fun n ↦ (hXs.2 n).mono (le_max_left _ _)
  have hPm_τ : ∀ m, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) :=
    fun m ↦ (hYs.2 m).mono (le_max_right _ _)
  have h1 : Tendsto (fun n ↦ sinkhornDiv ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P) atTop (𝓝 0) := by
    have ht := tendsto_sinkhornDiv_of_weak_subgaussian hε hXw
      (tendsto_const_nhds (x := P_pm)) hP_τ hP_τ hPn_τ (fun _ ↦ hP_τ)
    rwa [show (P_pm : Measure E) = P from rfl, sinkhornDiv_self] at ht
  have h2 : Tendsto (fun n ↦ sinkhornDiv ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) n : Measure E)) atTop (𝓝 0) := by
    have ht := tendsto_sinkhornDiv_of_weak_subgaussian hε hXw hYw hP_τ hP_τ hPn_τ hPm_τ
    rwa [show (P_pm : Measure E) = P from rfl, sinkhornDiv_self] at ht
  refine ⟨h1, h2, fun δ hδ ↦ ?_⟩
  by_contra hnot; push Not at hnot
  choose n_seq m_seq hmin_ge hfail using hnot
  have hn_t : Tendsto n_seq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_left _ _)) tendsto_id
  have hm_t : Tendsto m_seq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_right _ _)) tendsto_id
  have hsub := tendsto_sinkhornDiv_of_weak_subgaussian hε (hXw.comp hn_t) (hYw.comp hm_t)
    hP_τ hP_τ (fun k ↦ hPn_τ (n_seq k)) (fun k ↦ hPm_τ (m_seq k))
  rw [show (P_pm : Measure E) = P from rfl, sinkhornDiv_self] at hsub
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hsub δ hδ).exists
  rw [Real.dist_eq, sub_zero] at hk
  exact absurd hk (not_lt.2 (hfail k))

/-! ### 3. Deterministic Dual Bounds (`\eqref{divempBound2}`, `\eqref{divempBoundEMpTwosamples}`) -/

private lemma unitSinkhornDiv_le_integral_diff {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {M₁ M₂ P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] [IsProbabilityMeasure P]
    (hM₁Ω : M₁ Ωᶜ = 0) (hM₂Ω : M₂ Ωᶜ = 0) (hPΩ : P Ωᶜ = 0)
    {u v f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (huv : IsOptimalPotentialPair 1 M₁ M₂ u v)
    (hfg_star : IsOptimalPotentialPair 1 P P f_star g_star) :
    unitSinkhornDiv M₁ M₂ ≤ (1 / 2 : ℝ) *
      ((∫ x, (u x - f_star x) ∂M₁ - ∫ x, (u x - f_star x) ∂M₂) +
       (∫ x, (g_star x - v x) ∂M₁ - ∫ x, (g_star x - v x) ∂M₂)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hu_c, hv_c, -⟩ := hreg hΩ hM₁Ω hM₂Ω huv
  obtain ⟨-, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hPΩ hfg_star
  -- Integrability of any continuous function against a compactly supported probability measure
  have hint_cont : ∀ {φ : E → ℝ}, Continuous φ → ∀ {μ : Measure E} [IsProbabilityMeasure μ],
      μ Ωᶜ = 0 → Integrable φ μ := by
    intro φ hφ μ _ hμΩ
    have hae : ∀ᵐ x ∂μ, x ∈ Ω := by rwa [ae_iff]
    exact (integrable_const (sSup ((fun x ↦ |φ x|) '' Ω))).mono' hφ.aestronglyMeasurable
      (hae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact le_csSup (hΩ.image hφ.abs).bddAbove ⟨x, hx, rfl⟩)
  have hint_norm2 : ∀ {μ : Measure E} [IsProbabilityMeasure μ], μ Ωᶜ = 0 →
      Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := fun hμΩ ↦
    hint_cont (continuous_norm.pow 2) hμΩ
  have hgibbs_eq : TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v =
      fun z ↦ Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
    ext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  have hgibbs_c : Continuous (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v) := by
    rw [hgibbs_eq]
    exact Real.continuous_exp.comp (((hu_c.continuous.comp continuous_fst).add
      (hv_c.continuous.comp continuous_snd)).sub
      ((((continuous_fst.sub continuous_snd).norm).pow 2).div_const 2))
  have hint_gibbs : ∀ {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ Ωᶜ = 0 → ν Ωᶜ = 0 →
      Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v) (μ.prod ν) := by
    intro μ ν _ _ hμΩ hνΩ
    have hae_prod : ∀ᵐ z ∂μ.prod ν, z ∈ Ω ×ˢ Ω := by
      rw [ae_iff]
      have hsub : {z : E × E | z ∉ Ω ×ˢ Ω} ⊆ Ωᶜ ×ˢ univ ∪ univ ×ˢ Ωᶜ := fun z hz ↦ by
        simp only [mem_ofPred_eq, mem_prod, not_and_or] at hz
        rcases hz with h1 | h2
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨trivial, h2⟩
      exact measure_mono_null hsub (measure_union_null
        (by rw [Measure.prod_prod, hμΩ, zero_mul])
        (by rw [Measure.prod_prod, hνΩ, mul_zero]))
    exact (integrable_const (sSup ((fun z : E × E ↦
      |TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v z|) '' (Ω ×ˢ Ω)))).mono'
      hgibbs_c.aestronglyMeasurable (hae_prod.mono fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact le_csSup ((hΩ.prod hΩ).image hgibbs_c.abs).bddAbove ⟨z, hz, rfl⟩)
  have hopt_uv := (isOptimalPotentialPair_iff 1 M₁ M₂ u v).1 huv
  -- Self-cost lower bound `S_1(M₁, M₁) ≥ ∫ u dM₁ + ∫ v dM₁` via column marginal of `(u, v)`
  have hself₁ : ∫ x, u x ∂M₁ + ∫ y, v y ∂M₁ ≤ unitEntropicCost M₁ M₁ := by
    have hwd := weak_duality_unitEntropicCost (hint_norm2 hM₁Ω) (hint_norm2 hM₁Ω)
      (hint_cont hu_c.continuous hM₁Ω) (hint_cont hv_c.continuous hM₁Ω)
      (hint_gibbs hM₁Ω hM₁Ω)
    have hgibbs_i : Integrable (fun z : E × E ↦
        Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (M₁.prod M₁) := by
      rw [← hgibbs_eq]; exact hint_gibbs hM₁Ω hM₁Ω
    rw [entropicDualObjective_one_eq hgibbs_i] at hwd
    have hint_1 : ∫ z, Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂M₁.prod M₁ = 1 := by
      rw [integral_prod_symm _ hgibbs_i]
      have hcol : ∀ y : E, ∫ x, Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2) ∂M₁ = 1 := fun y ↦ by
        simpa only [NNReal.coe_one, div_one] using (hopt_uv.2.2.2.2.2 y).2
      rw [integral_congr_ae (ae_of_all _ hcol), integral_const]
      simp
    linarith
  -- Self-cost lower bound `S_1(M₂, M₂) ≥ ∫ u dM₂ + ∫ v dM₂` via row marginal of `(u, v)`
  have hself₂ : ∫ x, u x ∂M₂ + ∫ y, v y ∂M₂ ≤ unitEntropicCost M₂ M₂ := by
    have hwd := weak_duality_unitEntropicCost (hint_norm2 hM₂Ω) (hint_norm2 hM₂Ω)
      (hint_cont hu_c.continuous hM₂Ω) (hint_cont hv_c.continuous hM₂Ω)
      (hint_gibbs hM₂Ω hM₂Ω)
    have hgibbs_i : Integrable (fun z : E × E ↦
        Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (M₂.prod M₂) := by
      rw [← hgibbs_eq]; exact hint_gibbs hM₂Ω hM₂Ω
    rw [entropicDualObjective_one_eq hgibbs_i] at hwd
    have hint_1 : ∫ z, Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂M₂.prod M₂ = 1 := by
      rw [integral_prod _ hgibbs_i]
      have hrow : ∀ x : E, ∫ y, Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2) ∂M₂ = 1 := fun x ↦ by
        have hr := (hopt_uv.2.2.2.2.1 x).2
        simpa only [NNReal.coe_one, div_one] using hr
      rw [integral_congr_ae (ae_of_all _ hrow), integral_const]
      simp
    linarith
  have hcost_M₁₂ : unitEntropicCost M₁ M₂ = ∫ x, u x ∂M₁ + ∫ y, v y ∂M₂ := by
    rw [unitEntropicCost_def, entropicCost_def]
    exact (hopt_uv.entropicTransportCost_toReal_eq one_ne_zero).2
  -- Symmetry of `(P, P)` gives `f_star = g_star + a` everywhere (`sinkhornFINAL.tex:1036`)
  have hfg_swap : IsOptimalPotentialPair 1 P P g_star f_star := isOptimalPotentialPair_symm hfg_star
  obtain ⟨a_const, ha_fg, -⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero hfg_swap hfg_star
  have hu₁ := hint_cont hu_c.continuous hM₁Ω
  have hu₂ := hint_cont hu_c.continuous hM₂Ω
  have hv₁ := hint_cont hv_c.continuous hM₁Ω
  have hv₂ := hint_cont hv_c.continuous hM₂Ω
  have hf₁ := hint_cont hf_c.continuous hM₁Ω
  have hf₂ := hint_cont hf_c.continuous hM₂Ω
  have hg₁ := hint_cont hg_c.continuous hM₁Ω
  have hg₂ := hint_cont hg_c.continuous hM₂Ω
  have hf_shift_diff : ∫ x, f_star x ∂M₁ - ∫ x, f_star x ∂M₂ =
      ∫ x, g_star x ∂M₁ - ∫ x, g_star x ∂M₂ := by
    have hfn : f_star = fun x ↦ g_star x + a_const := funext ha_fg
    rw [hfn, integral_add hg₁ (integrable_const a_const),
      integral_add hg₂ (integrable_const a_const), integral_const, integral_const]
    have hm1 : M₁.real univ = 1 := by simp
    have hm2 : M₂.real univ = 1 := by simp
    rw [smul_eq_mul, smul_eq_mul, hm1, hm2]
    ring
  rw [unitSinkhornDiv_def, sinkhornDiv_eq_entropicCost, ← unitEntropicCost_def,
    ← unitEntropicCost_def, ← unitEntropicCost_def, hcost_M₁₂,
    integral_sub hu₁ hf₁, integral_sub hu₂ hf₂,
    integral_sub hg₁ hv₁, integral_sub hg₂ hv₂]
  linarith

/-- One-sample deterministic Sinkhorn divergence bound `\eqref{divempBound2}`
(`sinkhornFINAL.tex:1038–1041`). -/
theorem unitSinkhornDiv_le_holderDualNorm_mul_smoothNorm {d : ℕ} [NeZero d] (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Pn : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Pn]
    (hPΩ : P Ωᶜ = 0) (hPnΩ : Pn Ωᶜ = 0)
    {f_star g_star fn gn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair 1 P P f_star g_star)
    (hfgn : IsOptimalPotentialPair 1 Pn P fn gn) :
    unitSinkhornDiv Pn P ≤ (1 / 2 : ℝ) * holderDualNorm s Ω P Pn *
      (holderSmoothNorm s Ω (fn - f_star) + holderSmoothNorm s Ω (gn - g_star)) := by
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hPΩ hfgn
  obtain ⟨-, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hPΩ hfg_star
  have hprop := holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hPΩ
  have hbd1 : |∫ x, (fn x - f_star x) ∂Pn - ∫ x, (fn x - f_star x) ∂P| ≤
      holderDualNorm s Ω P Pn * holderSmoothNorm s Ω (fn - f_star) :=
    hprop.2.2.2 ((hfn_c.sub hf_c).of_le (WithTop.coe_le_coe.2 le_top))
  have hbd2 : |∫ x, (g_star x - gn x) ∂Pn - ∫ x, (g_star x - gn x) ∂P| ≤
      holderDualNorm s Ω P Pn * holderSmoothNorm s Ω (gn - g_star) := by
    have hneg : (fun x ↦ g_star x - gn x) = -(gn - g_star) :=
      funext fun x ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [hneg, ← holderSmoothNorm_neg_eq s Ω (gn - g_star)]
    exact hprop.2.2.2 (((hgn_c.sub hg_c).neg).of_le (WithTop.coe_le_coe.2 le_top))
  have hmain := unitSinkhornDiv_le_integral_diff hΩ hPnΩ hPΩ hPΩ hfgn hfg_star
  linarith [le_abs_self (∫ x, (fn x - f_star x) ∂Pn - ∫ x, (fn x - f_star x) ∂P),
    le_abs_self (∫ x, (g_star x - gn x) ∂Pn - ∫ x, (g_star x - gn x) ∂P)]

/-- Two-sample deterministic Sinkhorn divergence bounds `\eqref{divempBoundEMpTwosamples}`
(`sinkhornFINAL.tex:1072–1079`, with LHS $D_1(P_n, P'_m)$ matching lines `1054–1070`). -/
theorem unitSinkhornDiv_twoSample_le_holderDualNorm_mul_smoothNorm {d : ℕ} [NeZero d] (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Pn Pm : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Pn] [IsProbabilityMeasure Pm]
    (hPΩ : P Ωᶜ = 0) (hPnΩ : Pn Ωᶜ = 0) (hPmΩ : Pm Ωᶜ = 0)
    {f_star g_star fnm gnm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair 1 P P f_star g_star)
    (hfnm : IsOptimalPotentialPair 1 Pn Pm fnm gnm) :
    unitSinkhornDiv Pn Pm ≤ (1 / 2 : ℝ) * holderDualNorm s Ω Pn Pm *
      (holderSmoothNorm s Ω (fnm - f_star) + holderSmoothNorm s Ω (gnm - g_star)) ∧
    unitSinkhornDiv Pn Pm ≤ (1 / 2 : ℝ) *
      (holderDualNorm s Ω Pm P + holderDualNorm s Ω Pn P) *
        (holderSmoothNorm s Ω (fnm - f_star) + holderSmoothNorm s Ω (gnm - g_star)) := by
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hfnm_c, hgnm_c, -⟩ := hreg hΩ hPnΩ hPmΩ hfnm
  obtain ⟨-, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hPΩ hfg_star
  have hprop_mn := holderDualNorm_properties s hΩ hΩ_ne hPmΩ hPnΩ hPΩ
  have hsym_mn : holderDualNorm s Ω Pm Pn = holderDualNorm s Ω Pn Pm := hprop_mn.2.1
  have hbd1 : |∫ x, (fnm x - f_star x) ∂Pn - ∫ x, (fnm x - f_star x) ∂Pm| ≤
      holderDualNorm s Ω Pn Pm * holderSmoothNorm s Ω (fnm - f_star) := by
    rw [← hsym_mn]
    exact hprop_mn.2.2.2 ((hfnm_c.sub hf_c).of_le (WithTop.coe_le_coe.2 le_top))
  have hbd2 : |∫ x, (g_star x - gnm x) ∂Pn - ∫ x, (g_star x - gnm x) ∂Pm| ≤
      holderDualNorm s Ω Pn Pm * holderSmoothNorm s Ω (gnm - g_star) := by
    have hneg : (fun x ↦ g_star x - gnm x) = -(gnm - g_star) :=
      funext fun x ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [← hsym_mn, hneg, ← holderSmoothNorm_neg_eq s Ω (gnm - g_star)]
    exact hprop_mn.2.2.2 (((hgnm_c.sub hg_c).neg).of_le (WithTop.coe_le_coe.2 le_top))
  have hmain := unitSinkhornDiv_le_integral_diff hΩ hPnΩ hPmΩ hPΩ hfnm hfg_star
  have hineq1 : unitSinkhornDiv Pn Pm ≤ (1 / 2 : ℝ) * holderDualNorm s Ω Pn Pm *
      (holderSmoothNorm s Ω (fnm - f_star) + holderSmoothNorm s Ω (gnm - g_star)) := by
    linarith [le_abs_self (∫ x, (fnm x - f_star x) ∂Pn - ∫ x, (fnm x - f_star x) ∂Pm),
      le_abs_self (∫ x, (g_star x - gnm x) ∂Pn - ∫ x, (g_star x - gnm x) ∂Pm)]
  have htri : holderDualNorm s Ω Pn Pm ≤ holderDualNorm s Ω Pm P + holderDualNorm s Ω Pn P := by
    have ht := (holderDualNorm_properties s hΩ hΩ_ne hPnΩ hPΩ hPmΩ).2.2.1
    have hsym_m := (holderDualNorm_properties s hΩ hΩ_ne hPΩ hPmΩ hPnΩ).2.1
    linarith
  have hsum_nn : 0 ≤ holderSmoothNorm s Ω (fnm - f_star) +
      holderSmoothNorm s Ω (gnm - g_star) :=
    add_nonneg (holderSmoothNorm_nonneg_of_compact s hΩ hΩ_ne (hfnm_c.sub hf_c))
      (holderSmoothNorm_nonneg_of_compact s hΩ hΩ_ne (hgnm_c.sub hg_c))
  refine ⟨hineq1, hineq1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri (by norm_num)) hsum_nn

/-! ### 4. **Theorem 5.1**: Empirical Sinkhorn Divergence Rates -/

/-- General-$s$ ($d < 2 s$) empirical Sinkhorn divergence convergence rate on compact supports,
underlying **Theorem 5.1** (, `sinkhornFINAL.tex:975–1086`). -/
theorem empirical_sinkhornDiv_rate_of_lt {d s : ℕ} [NeZero d] (hds : d < 2 * s) :
    ∃ c_ds c'_ds : ℝ, 0 < c_ds ∧ 0 < c'_ds ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P], P Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) P μ) →
      (∀ n : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P ∂μ ≤
          c_ds * (1 + Metric.diam Ω) ^ (2 * s + d) *
            Real.exp ((15 / 2 : ℝ) * Metric.diam Ω ^ 2) / ((n + 1 : ℕ) : ℝ)) ∧
      (∀ n m : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d)))) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d))) ∂μ ≤
          c'_ds * (1 + Metric.diam Ω) ^ (2 * s + d) *
            Real.exp ((15 / 2 : ℝ) * Metric.diam Ω ^ 2) /
              ((min (n + 1) (m + 1) : ℕ) : ℝ)) := by
  obtain ⟨c_1s, hc1_pos, h1_det⟩ := zeroMean_holderSmoothNorm_diff_le (d := d) s
  obtain ⟨c_2s, hc2_pos, h2_det⟩ := zeroMean_holderSmoothNorm_diff_twoSample_le (d := d) s
  obtain ⟨C_emp, hCemp_pos, hemp_bd⟩ := integral_holderDualNorm_empirical_convex_sq_le (d := d) hds
  let K_1 : ℝ := 2 * c_1s * C_emp + 1
  let K_2 : ℝ := 8 * Real.sqrt c_2s * C_emp + 1
  refine ⟨K_1, K_2, by dsimp only [K_1]; positivity, by dsimp only [K_2]; positivity,
    fun {Ω₀} _ {μ} _ {Ω} hΩ {P} _ hPΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hΩ_ne : Ω.Nonempty := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h1 : P univ = 1 := measure_univ
      rw [compl_empty] at hPΩ; exact one_ne_zero (h1.symm.trans hPΩ)
    · exact hne
  obtain ⟨σP, hP_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPΩ
  obtain ⟨_, _, hzm_pop, _, _⟩ := zeroMeanPotentialPair_spec hP_sub hP_sub
  -- Closed convex hull `K = closure (convexHull ℝ Ω)`
  let K : Set E := closure (convexHull ℝ Ω)
  have hsub_K : Ω ⊆ K := (subset_convexHull ℝ Ω).trans subset_closure
  have hch_bdd : Bornology.IsBounded (convexHull ℝ Ω) := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (Metric.isBounded_closedBall (x := u₀) (r := Metric.diam Ω)).subset
      (convexHull_min (fun q hq ↦ Metric.mem_closedBall.2
        (Metric.dist_le_diam_of_mem hΩ.isBounded hq hu₀)) (convex_closedBall u₀ (Metric.diam Ω)))
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hch_bdd.closure
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ Ω).closure
  have hK_ne : K.Nonempty := hΩ_ne.mono hsub_K
  have hPKc : P Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPΩ
  have hdiam_K : Metric.diam K = Metric.diam Ω := by
    rw [Metric.diam_closure]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun u hu v hv ↦ ?_)
      (Metric.diam_mono (subset_convexHull ℝ Ω) hch_bdd)
    have h1 : ∀ w ∈ convexHull ℝ Ω, ∀ z ∈ Ω, ‖w - z‖ ≤ Metric.diam Ω := fun w hw z hz ↦ by
      have hsub : Ω ⊆ Metric.closedBall z (Metric.diam Ω) := fun q hq ↦
        Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hΩ.isBounded hq hz)
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min hsub (convex_closedBall z (Metric.diam Ω)) hw
    have hsub2 : Ω ⊆ Metric.closedBall u (Metric.diam Ω) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1 u hu z hz
    have hv_b := convexHull_min hsub2 (convex_closedBall u (Metric.diam Ω)) hv
    rw [Metric.mem_closedBall, dist_comm] at hv_b; exact hv_b
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hpow_comb : (1 + D ^ d) * (1 + D) ^ (2 * s) ≤ 2 * (1 + D) ^ (2 * s + d) := by
    have h1 : 1 ≤ (1 + D) ^ d := one_le_pow₀ (by linarith)
    have h2 : D ^ d ≤ (1 + D) ^ d := pow_le_pow_left₀ hD_nn (by linarith) d
    calc (1 + D ^ d) * (1 + D) ^ (2 * s)
      _ ≤ (2 * (1 + D) ^ d) * (1 + D) ^ (2 * s) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (1 + D) ^ (2 * s + d) := by rw [pow_add]; ring
  obtain ⟨_, _, hemp_reg⟩ := empirical_compact_potential_regularity (d := d) 0
  have hae_supp := hemp_reg hΩ hPΩ hPΩ hX_m hX_law hY_m hY_law
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_⟩
  · -- (i) One-sample case
    have hm_D1 : Measurable (fun ω ↦ unitSinkhornDiv
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P) := by
      have heq : (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P) =
          (fun w : Fin (n + 1) → E ↦ sinkhornDiv 1
            (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) P) ∘
          (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
        funext fun ω ↦ by rw [unitSinkhornDiv_def, empiricalMeasure_eq_fintype]; rfl
      rw [heq]
      exact (continuous_sinkhornDiv_empirical_oneSample (κ := Fin (n + 1)) one_ne_zero
        hP_sub).measurable.comp (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)
    obtain ⟨hdual_int, hdual_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hPKc hX_m hX_ind hX_law n
    rw [hdiam_K] at hdual_bd
    let C_fac1 := c_1s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2)
    have hae_bd : ∀ᵐ ω ∂μ,
        0 ≤ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P ∧
        unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P ≤
          C_fac1 * (holderDualNorm s K P
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 := by
      filter_upwards [hae_supp] with ω hsupp
      let Pn_ω : Measure E := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
      obtain ⟨hPnΩ, -, -⟩ := hsupp n 0
      have hPnKc : Pn_ω Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPnΩ
      have hnn := sinkhornDiv_nonneg_of_compact one_ne_zero hΩ hPnΩ hPΩ
      obtain ⟨_, hPn_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ Pn_ω := by
        dsimp only [Pn_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
      obtain ⟨_, _, hzm_n, _, _⟩ := zeroMeanPotentialPair_spec hPn_sub hP_sub
      have hdiv_K := unitSinkhornDiv_le_holderDualNorm_mul_smoothNorm s hK_comp hPKc hPnKc
        hzm_pop.1 hzm_n.1
      have hstab_K := h1_det hK_comp hPKc hPKc hPnKc hzm_pop hzm_n
      rw [hdiam_K] at hstab_K
      let a := holderSmoothNorm s K (zeroMeanPotentialLeft Pn_ω P - zeroMeanPotentialLeft P P)
      let b := holderSmoothNorm s K (zeroMeanPotentialRight Pn_ω P - zeroMeanPotentialRight P P)
      have hsum_le_2sqrt : a + b ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
        have ha : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg b])
        have hb : b ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
        linarith
      have hdual_nn := (holderDualNorm_properties s hK_comp hK_ne hPKc hPnKc hPKc).1
      refine ⟨hnn, hdiv_K.trans ?_⟩
      calc (1 / 2 : ℝ) * holderDualNorm s K P Pn_ω * (a + b)
        _ ≤ (1 / 2 : ℝ) * holderDualNorm s K P Pn_ω *
              (2 * (c_1s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
                holderDualNorm s K P Pn_ω)) :=
            mul_le_mul_of_nonneg_left
              (hsum_le_2sqrt.trans (mul_le_mul_of_nonneg_left hstab_K zero_le_two))
              (mul_nonneg (by norm_num) hdual_nn)
        _ = C_fac1 * (holderDualNorm s K P Pn_ω) ^ 2 := by dsimp only [C_fac1]; ring
    have hint_D1 : Integrable (fun ω ↦ unitSinkhornDiv
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P) μ :=
      (hdual_int.const_mul C_fac1).mono' hm_D1.aestronglyMeasurable
        (hae_bd.mono fun ω h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
    refine ⟨hint_D1, ?_⟩
    calc ∫ ω, unitSinkhornDiv
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) P ∂μ
      _ ≤ ∫ ω, C_fac1 * (holderDualNorm s K P
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 ∂μ :=
          integral_mono_ae hint_D1 (hdual_int.const_mul C_fac1) (hae_bd.mono fun ω h ↦ h.2)
      _ = C_fac1 * ∫ ω, (holderDualNorm s K P
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 ∂μ :=
          integral_const_mul _ _
      _ ≤ C_fac1 * (C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdual_bd (by dsimp only [C_fac1]; positivity)
      _ ≤ K_1 * (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) /
            ((n + 1 : ℕ) : ℝ) := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          dsimp only [C_fac1, K_1]
          calc c_1s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) * (C_emp * (1 + D ^ d))
            _ = (c_1s * C_emp * Real.exp ((15 / 2 : ℝ) * D ^ 2)) *
                  ((1 + D ^ d) * (1 + D) ^ (2 * s)) := by ring
            _ ≤ (c_1s * C_emp * Real.exp ((15 / 2 : ℝ) * D ^ 2)) *
                  (2 * (1 + D) ^ (2 * s + d)) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
            _ = (2 * c_1s * C_emp) *
                  ((1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2)) := by ring
            _ ≤ (2 * c_1s * C_emp + 1) *
                  (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
                have : 0 ≤ (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by positivity
                linarith
  · -- (ii) Two-sample case
    have hm_D2 : Measurable (fun ω ↦ unitSinkhornDiv
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) := by
      have heq : (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) =
          (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦ sinkhornDiv 1
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) ∘
          (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
        funext fun ω ↦ by
          rw [unitSinkhornDiv_def, empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]; rfl
      rw [heq]
      exact (continuous_sinkhornDiv_empirical_twoSample (d := d)
        (κ := Fin (n + 1)) (ι := Fin (m + 1)) one_ne_zero).measurable.comp
        ((Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i).prodMk
         (Measurable.of_eval fun j : Fin (m + 1) ↦ hY_m j))
    obtain ⟨hdualP_int, hdualP_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hPKc hX_m hX_ind hX_law n
    obtain ⟨hdualQ_int, hdualQ_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hPKc hY_m hY_ind hY_law m
    rw [hdiam_K] at hdualP_bd hdualQ_bd
    let C_fac2 := 2 * Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2)
    have hae_bd2 : ∀ᵐ ω ∂μ,
        0 ≤ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ∧
        unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ≤
          C_fac2 *
            ((holderDualNorm s K P
                (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 +
             (holderDualNorm s K P
                (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) ^ 2) := by
      filter_upwards [hae_supp] with ω hsupp
      let Pn_ω : Measure E := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
      let Pm_ω : Measure E := (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)
      obtain ⟨hPnΩ, hPmΩ, -⟩ := hsupp n m
      have hPnKc : Pn_ω Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPnΩ
      have hPmKc : Pm_ω Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPmΩ
      have hnn := sinkhornDiv_nonneg_of_compact one_ne_zero hΩ hPnΩ hPmΩ
      obtain ⟨_, hPn_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ Pn_ω := by
        dsimp only [Pn_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
      obtain ⟨_, hPm_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ Pm_ω := by
        dsimp only [Pm_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y j ω)⟩
      obtain ⟨hfnm_c, hgnm_c, hzm_nm, _, _⟩ := zeroMeanPotentialPair_spec hPn_sub hPm_sub
      have hdiv_K := (unitSinkhornDiv_twoSample_le_holderDualNorm_mul_smoothNorm s hK_comp
        hPKc hPnKc hPmKc hzm_pop.1 hzm_nm.1).2
      obtain ⟨hstab_f, hstab_g⟩ := h2_det hK_comp hPKc hPKc hPnKc hPmKc hzm_pop hzm_nm
      rw [hdiam_K] at hstab_f hstab_g
      let dP := holderDualNorm s K P Pn_ω
      let dQ := holderDualNorm s K P Pm_ω
      have hsym_n : holderDualNorm s K Pn_ω P = dP :=
        (holderDualNorm_properties s hK_comp hK_ne hPnKc hPKc hPmKc).2.1
      have hsym_m : holderDualNorm s K Pm_ω P = dQ :=
        (holderDualNorm_properties s hK_comp hK_ne hPmKc hPKc hPnKc).2.1
      rw [hsym_m, hsym_n] at hdiv_K
      have hdP_nn := (holderDualNorm_properties s hK_comp hK_ne hPKc hPnKc hPmKc).1
      have hdQ_nn := (holderDualNorm_properties s hK_comp hK_ne hPKc hPmKc hPnKc).1
      let S_sq := dP ^ 2 + dQ ^ 2
      have hS_nn : 0 ≤ S_sq := by dsimp only [S_sq]; positivity
      have hrhs_sq : c_2s * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) * S_sq =
          (Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
            Real.sqrt S_sq) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc2_pos.le, Real.sq_sqrt hS_nn,
          ← pow_mul, show 2 * s * 2 = 4 * s by omega, sq (Real.exp _), ← Real.exp_add,
          show (15 / 2 : ℝ) * D ^ 2 + (15 / 2 : ℝ) * D ^ 2 = 15 * D ^ 2 by ring]
      have hf_le : holderSmoothNorm s K
          (zeroMeanPotentialLeft Pn_ω Pm_ω - zeroMeanPotentialLeft P P) ≤
          Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
            Real.sqrt S_sq := by
        have h := Real.sqrt_le_sqrt (hstab_f.trans_eq hrhs_sq)
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h
        exact (le_abs_self _).trans h
      have hg_le : holderSmoothNorm s K
          (zeroMeanPotentialRight Pn_ω Pm_ω - zeroMeanPotentialRight P P) ≤
          Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
            Real.sqrt S_sq := by
        have h := Real.sqrt_le_sqrt (hstab_g.trans_eq hrhs_sq)
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h
        exact (le_abs_self _).trans h
      have hdPQ_le : dQ + dP ≤ 2 * Real.sqrt S_sq := by
        have hsq : (dQ + dP) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt S_sq) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hS_nn]
          dsimp only [S_sq]; nlinarith [sq_nonneg (dQ - dP)]
        have h := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
        have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
        exact h.trans (mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _))
      refine ⟨hnn, hdiv_K.trans ?_⟩
      calc (1 / 2 : ℝ) * (dQ + dP) * (holderSmoothNorm s K _ + holderSmoothNorm s K _)
        _ ≤ (1 / 2 : ℝ) * (2 * Real.sqrt S_sq) *
              (2 * (Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
                Real.sqrt S_sq)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hdPQ_le (by norm_num))
              (by linarith) ?_ (by positivity)
            obtain ⟨_, _, hreg0⟩ := compact_potential_regularity (d := d) 0
            obtain ⟨-, hp1, hp2, -⟩ := hreg0 hK_comp hPKc hPKc hzm_pop.1
            exact add_nonneg
              (holderSmoothNorm_nonneg_of_compact s hK_comp hK_ne (hfnm_c.sub hp1))
              (holderSmoothNorm_nonneg_of_compact s hK_comp hK_ne (hgnm_c.sub hp2))
        _ = C_fac2 * ((Real.sqrt S_sq) ^ 2) := by dsimp only [C_fac2]; ring
        _ = C_fac2 * S_sq := by rw [Real.sq_sqrt hS_nn]
    have hsum_dom := (hdualP_int.add hdualQ_int).const_mul C_fac2
    have hint_D2 : Integrable (fun ω ↦ unitSinkhornDiv
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) μ :=
      hsum_dom.mono' hm_D2.aestronglyMeasurable
        (hae_bd2.mono fun ω h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
    have hmin_pos : (0 : ℝ) < ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast lt_min (Nat.succ_pos n) (Nat.succ_pos m)
    have hsum_nm : C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ) +
        C_emp * (1 + D ^ d) / ((m + 1 : ℕ) : ℝ) ≤
        2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      have hn_le : C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ) ≤
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hmin_pos
          (by exact_mod_cast min_le_left (n + 1) (m + 1))
      have hm_le : C_emp * (1 + D ^ d) / ((m + 1 : ℕ) : ℝ) ≤
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hmin_pos
          (by exact_mod_cast min_le_right (n + 1) (m + 1))
      linarith [show C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) +
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) =
        2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) by ring]
    refine ⟨hint_D2, ?_⟩
    calc ∫ ω, unitSinkhornDiv
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ∂μ
      _ ≤ ∫ ω, C_fac2 *
            ((holderDualNorm s K P
                (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 +
             (holderDualNorm s K P
                (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) ^ 2) ∂μ :=
          integral_mono_ae hint_D2 hsum_dom (hae_bd2.mono fun ω h ↦ h.2)
      _ = C_fac2 * (∫ ω, (holderDualNorm s K P
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 ∂μ +
           ∫ ω, (holderDualNorm s K P
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add hdualP_int hdualQ_int]
      _ ≤ C_fac2 * (2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ((add_le_add hdualP_bd hdualQ_bd).trans hsum_nm)
            (by dsimp only [C_fac2]; positivity)
      _ ≤ K_2 * (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hmin_pos.le
          dsimp only [C_fac2, K_2]
          calc 2 * Real.sqrt c_2s * (1 + D) ^ (2 * s) * Real.exp ((15 / 2 : ℝ) * D ^ 2) *
                (2 * C_emp * (1 + D ^ d))
            _ = (4 * Real.sqrt c_2s * C_emp * Real.exp ((15 / 2 : ℝ) * D ^ 2)) *
                  ((1 + D ^ d) * (1 + D) ^ (2 * s)) := by ring
            _ ≤ (4 * Real.sqrt c_2s * C_emp * Real.exp ((15 / 2 : ℝ) * D ^ 2)) *
                  (2 * (1 + D) ^ (2 * s + d)) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
            _ = (8 * Real.sqrt c_2s * C_emp) *
                  ((1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2)) := by ring
            _ ≤ (8 * Real.sqrt c_2s * C_emp + 1) *
                  (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by
                have : 0 ≤ (1 + D) ^ (2 * s + d) * Real.exp ((15 / 2 : ℝ) * D ^ 2) := by positivity
                linarith

private lemma pow_exp_fifteen_half_le_nineteen_half {d : ℕ} (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (1 + D) ^ k * Real.exp ((15 / 2 : ℝ) * D ^ 2) ≤
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((d + 1 : ℝ) ^ 2 / 32)) *
        ((1 + D) ^ ((3 * (d : ℝ)) / 2 + 1) * (32 / ((d + 1 : ℝ) ^ 2)) *
          Real.exp ((19 / 2 : ℝ) * D ^ 2)) := by
  have hd1_ne : (d + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  have h1_rpow : 1 ≤ (1 + D) ^ ((3 * (d : ℝ)) / 2 + 1) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hcore : (1 + D) ^ k * Real.exp ((15 / 2 : ℝ) * D ^ 2) ≤
      ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
        ((1 + D) ^ ((3 * (d : ℝ)) / 2 + 1) * Real.exp ((19 / 2 : ℝ) * D ^ 2)) := by
    by_cases hle1 : D ≤ 1
    · have hp1 : (1 + D) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos k
      have hexp : Real.exp ((15 / 2 : ℝ) * D ^ 2) ≤ Real.exp ((19 / 2 : ℝ) * D ^ 2) :=
        Real.exp_le_exp.2 (by have := sq_nonneg D; linarith)
      calc (1 + D) ^ k * Real.exp ((15 / 2 : ℝ) * D ^ 2)
        _ ≤ (2 : ℝ) ^ k * Real.exp ((19 / 2 : ℝ) * D ^ 2) :=
            mul_le_mul hp1 hexp (Real.exp_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              (1 * Real.exp ((19 / 2 : ℝ) * D ^ 2)) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) hfac1) (Real.exp_nonneg _)
        _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              ((1 + D) ^ ((3 * (d : ℝ)) / 2 + 1) * Real.exp ((19 / 2 : ℝ) * D ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1_rpow (Real.exp_nonneg _)) (by positivity)
    · push Not at hle1
      have h1D_2D : (1 + D) ^ k ≤ (2 : ℝ) ^ k * (D ^ 2) ^ k := by
        have h1 : 1 + D ≤ 2 * D := by linarith
        have h2 : D ≤ D ^ 2 := by nlinarith
        calc (1 + D) ^ k ≤ (2 * D) ^ k := pow_le_pow_left₀ (by linarith) h1 k
          _ = (2 : ℝ) ^ k * D ^ k := mul_pow 2 D k
          _ ≤ (2 : ℝ) ^ k * (D ^ 2) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD h2 k) (by positivity)
      have hpow_exp : (D ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (2 * D ^ 2) := by
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have h1 := (div_le_iff₀ hfac_pos).1
          (Real.pow_div_factorial_le_exp (D ^ 2) (sq_nonneg D) k)
        have h2 : Real.exp (D ^ 2) ≤ Real.exp (2 * D ^ 2) :=
          Real.exp_le_exp.2 (by have := sq_nonneg D; linarith)
        exact h1.trans ((mul_le_mul_of_nonneg_right h2 hfac_pos.le).trans_eq (mul_comm _ _))
      calc (1 + D) ^ k * Real.exp ((15 / 2 : ℝ) * D ^ 2)
        _ ≤ ((2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (2 * D ^ 2))) *
              Real.exp ((15 / 2 : ℝ) * D ^ 2) :=
            mul_le_mul_of_nonneg_right
              (h1D_2D.trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity)))
              (Real.exp_nonneg _)
        _ = ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              (1 * (Real.exp (2 * D ^ 2) * Real.exp ((15 / 2 : ℝ) * D ^ 2))) := by ring
        _ = ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              (1 * Real.exp ((19 / 2 : ℝ) * D ^ 2)) := by
            rw [← Real.exp_add, show 2 * D ^ 2 + (15 / 2 : ℝ) * D ^ 2 = (19 / 2 : ℝ) * D ^ 2
              by ring]
        _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              ((1 + D) ^ ((3 * (d : ℝ)) / 2 + 1) * Real.exp ((19 / 2 : ℝ) * D ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1_rpow (Real.exp_nonneg _)) (by positivity)
  refine hcore.trans_eq ?_
  field_simp [hd1_ne]

/-- **Theorem 5.1** (, `sinkhornFINAL.tex:975–986`), valid across all
compact supports $\Omega \subset \mathbb{R}^d$ with $(1 + D_\Omega)^{\frac{3d}{2} + 1}
\frac{32}{(d + 1)^2} e^{\frac{19}{2} D_\Omega^2}$. -/
theorem empirical_sinkhornDiv_rate {d : ℕ} [NeZero d] :
    ∃ c_d c'_d : ℝ, 0 < c_d ∧ 0 < c'_d ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P], P Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) P μ) →
      (∀ n : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P ∂μ ≤
          (c_d / ((n + 1 : ℕ) : ℝ)) *
            ((1 + Metric.diam Ω) ^ ((3 * (d : ℝ)) / 2 + 1) *
              (32 / ((d + 1 : ℝ) ^ 2)) *
              Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2))) ∧
      (∀ n m : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d)))) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d))) ∂μ ≤
          (c'_d / ((min (n + 1) (m + 1) : ℕ) : ℝ)) *
            ((1 + Metric.diam Ω) ^ ((3 * (d : ℝ)) / 2 + 1) *
              (32 / ((d + 1 : ℝ) ^ 2)) *
              Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2))) := by
  let s := (d + 1) / 2 + 1
  have hds : d < 2 * s := by dsimp only [s]; omega
  obtain ⟨c₀, c'₀, hc₀_pos, hc'₀_pos, hgen⟩ := empirical_sinkhornDiv_rate_of_lt (d := d) hds
  let k := 2 * s + d
  let A_k : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ) * ((d + 1 : ℝ) ^ 2 / 32)
  have hAk_pos : 0 < A_k := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    dsimp only [A_k]; positivity
  refine ⟨c₀ * A_k, c'₀ * A_k, mul_pos hc₀_pos hAk_pos, mul_pos hc'₀_pos hAk_pos,
    fun {Ω₀} _ {μ} _ {Ω} hΩ {P} _ hPΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hgen hΩ hPΩ hX_m hX_ind hX_law hY_m hY_ind hY_law
  have habs := pow_exp_fifteen_half_le_nineteen_half (d := d) k (Metric.diam_nonneg (s := Ω))
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_⟩
  · obtain ⟨hi, hb⟩ := h1 n
    refine ⟨hi, hb.trans ?_⟩
    rw [mul_assoc c₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs hc₀_pos.le) (by positivity)).trans_eq
      (by dsimp only [A_k]; ring)
  · obtain ⟨hi, hb⟩ := h2 n m
    have hmin_nn : (0 : ℝ) ≤ ((min (n + 1) (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨hi, hb.trans ?_⟩
    rw [mul_assoc c'₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs hc'₀_pos.le) hmin_nn).trans_eq
      (by dsimp only [A_k]; ring)

/-- Verbatim **Theorem 5.1** (, `sinkhornFINAL.tex:975–986`) when
$D_\Omega \ge 1$. -/
theorem empirical_sinkhornDiv_rate_diam_ge_one {d : ℕ} [NeZero d] :
    ∃ c_d c'_d : ℝ, 0 < c_d ∧ 0 < c'_d ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → 1 ≤ Metric.diam Ω →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P], P Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) P μ) →
      (∀ n : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P ∂μ ≤
          (c_d / ((n + 1 : ℕ) : ℝ)) *
            (Metric.diam Ω ^ ((3 * (d : ℝ)) / 2 + 1) *
              (32 / ((d + 1 : ℝ) ^ 2)) *
              Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2))) ∧
      (∀ n m : ℕ,
        Integrable (fun ω ↦ unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d)))) μ ∧
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
            Measure (EuclideanSpace ℝ (Fin d))) ∂μ ≤
          (c'_d / ((min (n + 1) (m + 1) : ℕ) : ℝ)) *
            (Metric.diam Ω ^ ((3 * (d : ℝ)) / 2 + 1) *
              (32 / ((d + 1 : ℝ) ^ 2)) *
              Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2))) := by
  obtain ⟨c₁, c'₁, hc₁_pos, hc'₁_pos, hrate⟩ := empirical_sinkhornDiv_rate (d := d)
  let p_d : ℝ := (3 * (d : ℝ)) / 2 + 1
  let B_p : ℝ := (2 : ℝ) ^ p_d
  have hBp_pos : 0 < B_p := Real.rpow_pos_of_pos zero_lt_two p_d
  refine ⟨c₁ * B_p, c'₁ * B_p, mul_pos hc₁_pos hBp_pos, mul_pos hc'₁_pos hBp_pos,
    fun {Ω₀} _ {μ} _ {Ω} hΩ hD1 {P} _ hPΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hrate hΩ hPΩ hX_m hX_ind hX_law hY_m hY_ind hY_law
  have hrpow : (1 + Metric.diam Ω) ^ p_d ≤ B_p * Metric.diam Ω ^ p_d :=
    (Real.rpow_le_rpow (by linarith) (by linarith : 1 + Metric.diam Ω ≤ 2 * Metric.diam Ω)
      (by dsimp only [p_d]; positivity)).trans_eq
      (Real.mul_rpow zero_le_two (by linarith))
  have hfac : (1 + Metric.diam Ω) ^ p_d * (32 / ((d + 1 : ℝ) ^ 2)) *
      Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2) ≤
      B_p * (Metric.diam Ω ^ p_d * (32 / ((d + 1 : ℝ) ^ 2)) *
        Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2)) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrpow (by positivity))
      (Real.exp_nonneg _)).trans_eq (by ring)
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_⟩
  · obtain ⟨hi, hb⟩ := h1 n
    exact ⟨hi, hb.trans ((mul_le_mul_of_nonneg_left hfac
      (div_nonneg hc₁_pos.le (by positivity))).trans_eq (by ring))⟩
  · obtain ⟨hi, hb⟩ := h2 n m
    have hmin_nn : (0 : ℝ) ≤ ((min (n + 1) (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨hi, hb.trans ((mul_le_mul_of_nonneg_left hfac
      (div_nonneg hc'₁_pos.le hmin_nn)).trans_eq (by ring))⟩

end Papers.arxiv_2204_09105
