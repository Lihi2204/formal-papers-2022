module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.DegreeDistribution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Asymptotic Joint Behaviour of Degrees

This module formalizes Theorem 1(iii) for the inhomogeneous random graph ensemble
`inhomogeneousGraphMeasure n α ε` with $\alpha \in (0, 1)$, split from
`Papers.arxiv_2212_08462.DegreeDistribution`.

## Main results

- `bivariateMixedPoissonDegreeMeasure`, `bivariateMixedPoissonDegreeMeasure_def`,
  `isProbabilityMeasure_bivariateMixedPoissonDegreeMeasure`: limiting bivariate mixed Poisson
  law for two distinct vertex degrees $(D_\infty(i), D_\infty(j))$.
- `map_fst_bivariateMixedPoissonDegreeMeasure`, `map_snd_bivariateMixedPoissonDegreeMeasure`:
  marginal identification with `mixedPoissonDegreeMeasure α`.
- `joint_pgf_bivariateMixedPoissonDegreeMeasure`: closed-form joint probability generating
  function on $[-1, 1]^2$.
- `theorem1_iii_joint_pgf_tendsto`: convergence of the joint probability generating function of
  two distinct vertex degrees at $\varepsilon_n = n^{-1/\alpha}$.
- `theorem1_iii_non_independent`: strict non-independence of the limiting joint degree
  distribution for fixed $t, s \in (0, 1)$.
- `theorem1_iii_joint_pgf_bound`: quantitative upper bound on the joint PGF factorization defect
  for $t, s \in (0, 1)$.
- `theorem1_iii_asymptotic_tail_independence`: asymptotic factorization of the joint PGF as
  $t, s \to 1^-$.

## Source correspondence

- `RevisedversionOct2024.tex`: Theorem 1(iii) (`\label{Th1}`,
  lines 328–337; eqs. `\label{NonZero}` line 330 and `\label{Zero}` lines 333–337; proof in
  Section 4 `\label{Proof: Th 1}`, line 600).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Set Asymptotics
open scoped Topology Finset ENNReal NNReal Nat

private lemma exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

/-! ### Theorem 1(iii): Asymptotic Joint Behaviour of Degrees -/

/-- Limiting bivariate mixed Poisson distribution for two distinct vertex degrees
$(D_\infty(i), D_\infty(j))$, represented as $(X_1 + Z, X_2 + Z)$ given $(W_1, W_2)$ with
independent Poisson components of rates $\Gamma(1-\alpha)((W_1+W_2)^\alpha - W_2^\alpha)$,
$\Gamma(1-\alpha)((W_1+W_2)^\alpha - W_1^\alpha)$, and
$\Gamma(1-\alpha)(W_1^\alpha + W_2^\alpha - (W_1+W_2)^\alpha)$. -/
noncomputable def bivariateMixedPoissonDegreeMeasure (α : ℝ) : Measure (ℕ × ℕ) :=
  ((paretoMeasure 1 α).prod (paretoMeasure 1 α)).bind fun p : ℝ × ℝ ↦
    (((poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α)))).prod
      (poissonMeasure
        (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))))).prod
      (poissonMeasure
        (Real.toNNReal (Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))))).map
      fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2)

/-- Unfolding lemma for `bivariateMixedPoissonDegreeMeasure`. -/
theorem bivariateMixedPoissonDegreeMeasure_def (α : ℝ) :
    bivariateMixedPoissonDegreeMeasure α =
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)).bind fun p : ℝ × ℝ ↦
        (((poissonMeasure
          (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α)))).prod
          (poissonMeasure
            (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))))).prod
          (poissonMeasure
            (Real.toNNReal (Real.Gamma (1 - α) *
              (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))))).map
          fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2) := by
  rfl

private lemma measurable_bivariateMixedPoissonKernel (α : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      (((poissonMeasure
        (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α)))).prod
        (poissonMeasure
          (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))))).prod
        (poissonMeasure
          (Real.toNNReal (Real.Gamma (1 - α) *
            (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))))).map
        fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2) := by
  let μ₁ : ℝ × ℝ → ProbabilityMeasure ℕ := fun p ↦
    ⟨poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α))),
      inferInstance⟩
  let μ₂ : ℝ × ℝ → ProbabilityMeasure ℕ := fun p ↦
    ⟨poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))),
      inferInstance⟩
  let μ₃ : ℝ × ℝ → ProbabilityMeasure ℕ := fun p ↦
    ⟨poissonMeasure
      (Real.toNNReal (Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))),
      inferInstance⟩
  have hμ₁ : Measurable μ₁ :=
    (TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)).subtype_mk
  have hμ₂ : Measurable μ₂ :=
    (TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)).subtype_mk
  have hμ₃ : Measurable μ₃ :=
    (TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)).subtype_mk
  let prod12 : ℝ × ℝ → ProbabilityMeasure (ℕ × ℕ) := fun p ↦
    ⟨(μ₁ p : Measure ℕ).prod (μ₂ p : Measure ℕ), inferInstance⟩
  have hprod12 : Measurable prod12 :=
    (ProbabilityMeasure.measurable_fun_prod.comp (hμ₁.prodMk hμ₂)).subtype_mk
  have hprod123 : Measurable fun p : ℝ × ℝ ↦ (prod12 p : Measure (ℕ × ℕ)).prod (μ₃ p : Measure ℕ) :=
    ProbabilityMeasure.measurable_fun_prod.comp (hprod12.prodMk hμ₃)
  exact (Measure.measurable_map _ (by fun_prop)).comp hprod123

/-- `bivariateMixedPoissonDegreeMeasure α` is a probability measure for $0 < \alpha$. -/
theorem isProbabilityMeasure_bivariateMixedPoissonDegreeMeasure
    {α : ℝ} (hα0 : 0 < α) :
    IsProbabilityMeasure (bivariateMixedPoissonDegreeMeasure α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  rw [bivariateMixedPoissonDegreeMeasure_def]
  exact isProbabilityMeasure_bind (measurable_bivariateMixedPoissonKernel α).aemeasurable
    (ae_of_all _ fun _ ↦
      ⟨by rw [Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, measure_univ]⟩)

private lemma rpow_add_lt_add_rpow {α x y : ℝ} (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 < y) : (x + y) ^ α < x ^ α + y ^ α := by
  have hs : 0 < x + y := add_pos hx hy
  have hxp : x / (x + y) < (x / (x + y)) ^ α := by
    have hlt : x / (x + y) < 1 := (div_lt_one hs).mpr (lt_add_of_pos_right x hy)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hx hs) hlt hα1
  have hyp : y / (x + y) < (y / (x + y)) ^ α := by
    have hlt : y / (x + y) < 1 := (div_lt_one hs).mpr (lt_add_of_pos_left y hx)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hy hs) hlt hα1
  have hsum : (1 : ℝ) < (x ^ α + y ^ α) / (x + y) ^ α := by
    calc (1 : ℝ) = x / (x + y) + y / (x + y) := by field_simp [hs.ne']
      _ < (x / (x + y)) ^ α + (y / (x + y)) ^ α := add_lt_add hxp hyp
      _ = (x ^ α + y ^ α) / (x + y) ^ α := by
          rw [Real.div_rpow hx.le hs.le, Real.div_rpow hy.le hs.le, add_div]
  exact (one_lt_div (Real.rpow_pos_of_pos hs α)).mp hsum

private lemma map_coord_bivariateMixedPoissonDegreeMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (b : Bool) :
    (bivariateMixedPoissonDegreeMeasure α).map (if b then Prod.fst else Prod.snd) =
      mixedPoissonDegreeMeasure α := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hproj_meas : Measurable (if b then (Prod.fst : ℕ × ℕ → ℕ) else Prod.snd) := by
    cases b <;> simp [measurable_fst, measurable_snd]
  have hprojR_meas : Measurable (if b then (Prod.fst : ℝ × ℝ → ℝ) else Prod.snd) := by
    cases b <;> simp [measurable_fst, measurable_snd]
  rw [bivariateMixedPoissonDegreeMeasure_def,
    Measure.map_bind (measurable_bivariateMixedPoissonKernel α).aemeasurable
      hproj_meas.aemeasurable]
  have hbind :
      (((paretoMeasure 1 α).prod (paretoMeasure 1 α)).bind fun p : ℝ × ℝ ↦
        ((((poissonMeasure
          (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α)))).prod
          (poissonMeasure
            (Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))))).prod
          (poissonMeasure
            (Real.toNNReal (Real.Gamma (1 - α) *
              (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))))).map
          fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2)).map
          (if b then Prod.fst else Prod.snd)) =
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)).bind fun p : ℝ × ℝ ↦
        poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * (if b then p.1 else p.2) ^ α)) := by
    refine Measure.bind_congr_right ((ae_paretoProd_mem_Ici α hα0).mono fun p hp ↦ ?_)
    dsimp only
    have hp1 : 0 < p.1 := zero_lt_one.trans_le hp.1
    have hp2 : 0 < p.2 := zero_lt_one.trans_le hp.2
    have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    let r₁ := Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α))
    let r₂ := Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))
    let r₃ := Real.toNNReal (Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))
    have hr₃_nonneg : 0 ≤ Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) :=
      mul_nonneg hc.le (sub_nonneg.mpr (rpow_add_lt_add_rpow hα1 hp1 hp2).le)
    rw [Measure.map_map hproj_meas Measurable.of_discrete]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomp : (Prod.snd ∘ fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2)) =
          (fun z : ℕ × ℕ ↦ z.1 + z.2) ∘ Prod.map Prod.snd id := rfl
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        ← Measure.map_prod_map _ _ measurable_snd measurable_id,
        Measure.map_snd_prod, Measure.map_id, measure_univ, one_smul]
      change (poissonMeasure r₂ ∗ poissonMeasure r₃) = _
      rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure]
      congr 1; apply NNReal.coe_injective
      have hr₂_nn : 0 ≤ Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α) :=
        mul_nonneg hc.le (sub_nonneg.mpr (Real.rpow_le_rpow hp1.le (by linarith) hα0.le))
      rw [NNReal.coe_add, Real.coe_toNNReal _ hr₂_nn, Real.coe_toNNReal _ hr₃_nonneg,
        Real.coe_toNNReal _ (mul_nonneg hc.le (Real.rpow_nonneg hp2.le _))]
      ring
    · simp only [↓reduceIte]
      have hcomp : (Prod.fst ∘ fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.2 + q.2)) =
          (fun z : ℕ × ℕ ↦ z.1 + z.2) ∘ Prod.map Prod.fst id := rfl
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        ← Measure.map_prod_map _ _ measurable_fst measurable_id,
        Measure.map_fst_prod, Measure.map_id, measure_univ, one_smul]
      change (poissonMeasure r₁ ∗ poissonMeasure r₃) = _
      rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure]
      congr 1; apply NNReal.coe_injective
      have hr₁_nn : 0 ≤ Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α) :=
        mul_nonneg hc.le (sub_nonneg.mpr (Real.rpow_le_rpow hp2.le (by linarith) hα0.le))
      rw [NNReal.coe_add, Real.coe_toNNReal _ hr₁_nn, Real.coe_toNNReal _ hr₃_nonneg,
        Real.coe_toNNReal _ (mul_nonneg hc.le (Real.rpow_nonneg hp1.le _))]
      ring
  have hcompR :
      (fun p : ℝ × ℝ ↦ poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) *
          (if b then p.1 else p.2) ^ α))) =
        fun p : ℝ × ℝ ↦
          (fun w : ℝ ↦ poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * w ^ α)))
            ((if b then Prod.fst else Prod.snd) p) := by
    cases b <;> rfl
  have hmapR : ((paretoMeasure 1 α).prod (paretoMeasure 1 α)).map
      (if b then Prod.fst else Prod.snd) = paretoMeasure 1 α := by
    cases b <;> simp
  have hmeas_w : Measurable fun w : ℝ ↦
      poissonMeasure (Real.toNNReal (Real.Gamma (1 - α) * w ^ α)) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)
  rw [hbind, hcompR, ← Measure.bind_map hprojR_meas.aemeasurable hmeas_w.aemeasurable,
    hmapR, mixedPoissonDegreeMeasure_def, TauCeti.Probability.mixedPoissonMeasure_def,
    Measure.bind_map (by fun_prop) TauCeti.Probability.measurable_poissonMeasure.aemeasurable]

/-- First marginal of `bivariateMixedPoissonDegreeMeasure α` is `mixedPoissonDegreeMeasure α`. -/
@[simp]
theorem map_fst_bivariateMixedPoissonDegreeMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (bivariateMixedPoissonDegreeMeasure α).map Prod.fst = mixedPoissonDegreeMeasure α :=
  map_coord_bivariateMixedPoissonDegreeMeasure hα0 hα1 true

/-- Second marginal of `bivariateMixedPoissonDegreeMeasure α` is `mixedPoissonDegreeMeasure α`. -/
@[simp]
theorem map_snd_bivariateMixedPoissonDegreeMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (bivariateMixedPoissonDegreeMeasure α).map Prod.snd = mixedPoissonDegreeMeasure α :=
  map_coord_bivariateMixedPoissonDegreeMeasure hα0 hα1 false

/-- Joint probability generating function of `bivariateMixedPoissonDegreeMeasure α` on
$[-1, 1]^2$. -/
theorem joint_pgf_bivariateMixedPoissonDegreeMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t s : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1) :
    ∫ q : ℕ × ℕ, t ^ q.1 * s ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α) =
      ∫ p : ℝ × ℝ,
        Real.exp (Real.Gamma (1 - α) * (1 - t) * (1 - s) *
            (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
          Real.Gamma (1 - α) * (1 - t) * p.1 ^ α -
          Real.Gamma (1 - α) * (1 - s) * p.2 ^ α)
        ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  have : IsProbabilityMeasure (bivariateMixedPoissonDegreeMeasure α) :=
    isProbabilityMeasure_bivariateMixedPoissonDegreeMeasure hα0
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hint_biv : Integrable (fun q : ℕ × ℕ ↦ t ^ q.1 * s ^ q.2)
      (bivariateMixedPoissonDegreeMeasure α) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) _)
      (pow_le_one₀ (abs_nonneg t) ht)).trans (pow_le_one₀ (abs_nonneg s) hs)
  rw [bivariateMixedPoissonDegreeMeasure_def] at hint_biv ⊢
  rw [Measure.integral_bind (measurable_bivariateMixedPoissonKernel α).aemeasurable hint_biv]
  refine integral_congr_ae ((ae_paretoProd_mem_Ici α hα0).mono fun p hp ↦ ?_)
  dsimp only
  have hp1 : 0 < p.1 := zero_lt_one.trans_le hp.1
  have hp2 : 0 < p.2 := zero_lt_one.trans_le hp.2
  have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let r₁ := Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α))
  let r₂ := Real.toNNReal (Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α))
  let r₃ := Real.toNNReal (Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α))
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hrew : (fun q : (ℕ × ℕ) × ℕ ↦ t ^ (q.1.1 + q.2) * s ^ (q.1.2 + q.2)) =
      fun q : (ℕ × ℕ) × ℕ ↦ (t ^ q.1.1 * s ^ q.1.2) * (t * s) ^ q.2 := by
    ext q; rw [pow_add, pow_add, mul_pow]; ring
  rw [hrew, integral_prod_mul (f := fun a : ℕ × ℕ ↦ t ^ a.1 * s ^ a.2)
      (g := fun c : ℕ ↦ (t * s) ^ c),
    integral_prod_mul (f := fun a : ℕ ↦ t ^ a) (g := fun b : ℕ ↦ s ^ b)]
  have hpgf :
      (∫ a : ℕ, t ^ a ∂poissonMeasure r₁) * (∫ b : ℕ, s ^ b ∂poissonMeasure r₂) *
          (∫ c : ℕ, (t * s) ^ c ∂poissonMeasure r₃) =
        TauCeti.Probability.pgf id (poissonMeasure r₁) t *
          TauCeti.Probability.pgf id (poissonMeasure r₂) s *
          TauCeti.Probability.pgf id (poissonMeasure r₃) (t * s) := by
    simp only [TauCeti.Probability.pgf_def, id_eq]
  rw [hpgf, TauCeti.Probability.pgf_poissonMeasure, TauCeti.Probability.pgf_poissonMeasure,
    TauCeti.Probability.pgf_poissonMeasure, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hr₁_nn : 0 ≤ Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.2 ^ α) :=
    mul_nonneg hc.le (sub_nonneg.mpr (Real.rpow_le_rpow hp2.le (by linarith) hα0.le))
  have hr₂_nn : 0 ≤ Real.Gamma (1 - α) * ((p.1 + p.2) ^ α - p.1 ^ α) :=
    mul_nonneg hc.le (sub_nonneg.mpr (Real.rpow_le_rpow hp1.le (by linarith) hα0.le))
  have hr₃_nn : 0 ≤ Real.Gamma (1 - α) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) :=
    mul_nonneg hc.le (sub_nonneg.mpr (rpow_add_lt_add_rpow hα1 hp1 hp2).le)
  dsimp only [r₁, r₂, r₃]
  rw [Real.coe_toNNReal _ hr₁_nn, Real.coe_toNNReal _ hr₂_nn, Real.coe_toNNReal _ hr₃_nn]
  ring

/-- Convergence of the joint probability generating function of two distinct vertex degrees at
$\varepsilon_n = n^{-1/\alpha}$ to `joint_pgf_bivariateMixedPoissonDegreeMeasure`. -/
theorem theorem1_iii_joint_pgf_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (i j : ∀ n : ℕ, 2 ≤ n → Fin n) (hij : ∀ n (hn : 2 ≤ n), i n hn ≠ j n hn) :
    Tendsto (fun n : ℕ ↦ if hn : 2 ≤ n then
        ∫ G, t ^ vertexDegree G (i n hn) * s ^ vertexDegree G (j n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      else 0)
      atTop
      (𝓝 (∫ q : ℕ × ℕ, t ^ q.1 * s ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α))) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  rw [joint_pgf_bivariateMixedPoissonDegreeMeasure hα0 hα1
    (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / α)
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ((1 - t * s) * Real.exp (-ε n * p.1 * p.2) + t * s) *
      (∫ z, ((1 - t) * Real.exp (-ε n * p.1 * z) + t) *
        ((1 - s) * Real.exp (-ε n * p.2 * z) + s) ∂(paretoMeasure 1 α)) ^ (n - 2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n)
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := fun n ↦
    ((by fun_prop : StronglyMeasurable
        (fun p : ℝ × ℝ ↦ (1 - t * s) * Real.exp (-ε n * p.1 * p.2) + t * s)).mul
      ((by fun_prop : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
        ((1 - t) * Real.exp (-ε n * q.1.1 * q.2) + t) *
        ((1 - s) * Real.exp (-ε n * q.1.2 * q.2) + s))).integral_prod_right.pow
        (n - 2))).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ p ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)),
      ‖F n p‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [ae_paretoProd_mem_Ici α hα0] with p hp
    have hp1 : 0 ≤ p.1 := zero_le_one.trans hp.1
    have hp2 : 0 ≤ p.2 := zero_le_one.trans hp.2
    have hεn : 0 ≤ ε n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hf1 := one_sub_mul_exp_add_bounds (mul_nonneg ht.1.le hs.1.le)
      ((mul_le_of_le_one_left hs.1.le ht.2.le).trans hs.2.le) hεn hp1 hp2
    obtain ⟨hinner_nn, hinner_le⟩ := integral_pareto_Icc_of_ae hα0
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun z hz ↦ by
        have h1 := one_sub_mul_exp_add_bounds ht.1.le ht.2.le hεn hp1 (zero_le_one.trans hz)
        have h2 := one_sub_mul_exp_add_bounds hs.1.le hs.2.le hεn hp2 (zero_le_one.trans hz)
        exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩)
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg hf1.1 (pow_nonneg hinner_nn _))]
    exact (mul_le_of_le_one_left (pow_nonneg hinner_nn _) hf1.2).trans
      (pow_le_one₀ hinner_nn hinner_le)
  have hF_ptwise : ∀ᵐ p ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)),
      Tendsto (fun n ↦ F n p) atTop
        (𝓝 (Real.exp (Real.Gamma (1 - α) * (1 - t) * (1 - s) *
            (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
          Real.Gamma (1 - α) * (1 - t) * p.1 ^ α -
          Real.Gamma (1 - α) * (1 - s) * p.2 ^ α))) := by
    filter_upwards [ae_paretoProd_mem_Ici α hα0] with p hp
    have hp1 : 0 ≤ p.1 := zero_le_one.trans hp.1
    have hp2 : 0 ≤ p.2 := zero_le_one.trans hp.2
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp tendsto_natCast_atTop_atTop
        |>.congr fun n ↦ by simp [ε, neg_div]
    have hf1_lim : Tendsto (fun n ↦ (1 - t * s) * Real.exp (-ε n * p.1 * p.2) + t * s)
        atTop (𝓝 1) := by
      have hexp : Tendsto (fun n ↦ Real.exp (-ε n * p.1 * p.2)) atTop (𝓝 1) := by
        simpa only [neg_zero, zero_mul, Real.exp_zero] using
          ((hε_lim.neg.mul_const p.1).mul_const p.2).rexp
      simpa using (hexp.const_mul (1 - t * s)).add_const (t * s)
    let g : ℕ → ℝ := fun n ↦
      (∫ z, ((1 - t) * Real.exp (-ε n * p.1 * z) + t) *
        ((1 - s) * Real.exp (-ε n * p.2 * z) + s) ∂(paretoMeasure 1 α)) - 1
    have hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop
        (𝓝 (Real.Gamma (1 - α) * (1 - t) * (1 - s) *
            (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
          Real.Gamma (1 - α) * (1 - t) * p.1 ^ α -
          Real.Gamma (1 - α) * (1 - s) * p.2 ^ α)) := by
      have hsub : ∀ n : ℕ, g n =
          -((1 - t) * (1 - s)) *
            (1 - ∫ z, Real.exp (-(ε n * (p.1 + p.2) * z)) ∂(paretoMeasure 1 α)) -
          (1 - t) * s * (1 - ∫ z, Real.exp (-(ε n * p.1 * z)) ∂(paretoMeasure 1 α)) -
          t * (1 - s) * (1 - ∫ z, Real.exp (-(ε n * p.2 * z)) ∂(paretoMeasure 1 α)) := by
        intro n
        have hεn : 0 ≤ ε n := Real.rpow_nonneg (Nat.cast_nonneg n) _
        have hint12 := (integrable_exp_neg_mul hα0 hεn (add_nonneg hp1 hp2)).const_mul
          ((1 - t) * (1 - s))
        have hint1 := (integrable_exp_neg_mul hα0 hεn hp1).const_mul ((1 - t) * s)
        have hint2 := (integrable_exp_neg_mul hα0 hεn hp2).const_mul (t * (1 - s))
        have hc0 : Integrable (fun _ : ℝ ↦ t * s) (paretoMeasure 1 α) := integrable_const (t * s)
        have hint2c : Integrable (fun z ↦ t * (1 - s) * Real.exp (-(ε n * p.2 * z)) + t * s)
            (paretoMeasure 1 α) := hint2.add hc0
        have hint12c : Integrable (fun z ↦ (1 - t) * s * Real.exp (-(ε n * p.1 * z)) +
            (t * (1 - s) * Real.exp (-(ε n * p.2 * z)) + t * s)) (paretoMeasure 1 α) :=
          hint1.add hint2c
        have hrew : (fun z ↦ ((1 - t) * Real.exp (-ε n * p.1 * z) + t) *
              ((1 - s) * Real.exp (-ε n * p.2 * z) + s)) =
            fun z ↦ ((1 - t) * (1 - s)) * Real.exp (-(ε n * (p.1 + p.2) * z)) +
              (((1 - t) * s) * Real.exp (-(ε n * p.1 * z)) +
              ((t * (1 - s)) * Real.exp (-(ε n * p.2 * z)) + t * s)) := by
          ext z
          have hexp_mul : Real.exp (-ε n * p.1 * z) * Real.exp (-ε n * p.2 * z) =
              Real.exp (-(ε n * (p.1 + p.2) * z)) := by rw [← Real.exp_add]; congr 1; ring
          calc ((1 - t) * Real.exp (-ε n * p.1 * z) + t) *
                ((1 - s) * Real.exp (-ε n * p.2 * z) + s)
              = (1 - t) * (1 - s) * (Real.exp (-ε n * p.1 * z) * Real.exp (-ε n * p.2 * z)) +
                  (1 - t) * s * Real.exp (-ε n * p.1 * z) +
                  t * (1 - s) * Real.exp (-ε n * p.2 * z) + t * s := by ring
            _ = _ := by rw [hexp_mul]; ring_nf
        dsimp only [g]
        rw [hrew, integral_add hint12 hint12c, integral_add hint1 hint2c, integral_add hint2 hc0,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
        ring
      have h12 := (tendsto_nat_mul_one_sub_laplace_pareto hα0 hα1 (add_nonneg hp1 hp2)).const_mul
        (-((1 - t) * (1 - s)))
      have h1' := (tendsto_nat_mul_one_sub_laplace_pareto hα0 hα1 hp1).const_mul ((1 - t) * s)
      have h2' := (tendsto_nat_mul_one_sub_laplace_pareto hα0 hα1 hp2).const_mul (t * (1 - s))
      have hcomb := (h12.sub h1').sub h2'
      rw [show -((1 - t) * (1 - s)) * (Real.Gamma (1 - α) * (p.1 + p.2) ^ α) -
          (1 - t) * s * (Real.Gamma (1 - α) * p.1 ^ α) -
          t * (1 - s) * (Real.Gamma (1 - α) * p.2 ^ α) =
          Real.Gamma (1 - α) * (1 - t) * (1 - s) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
            Real.Gamma (1 - α) * (1 - t) * p.1 ^ α -
            Real.Gamma (1 - α) * (1 - s) * p.2 ^ α by ring] at hcomb
      exact hcomb.congr fun n ↦ by rw [hsub n]; ring
    have hg_eq : ∀ n : ℕ, 1 + g n =
        ∫ z, ((1 - t) * Real.exp (-ε n * p.1 * z) + t) *
          ((1 - s) * Real.exp (-ε n * p.2 * z) + s) ∂(paretoMeasure 1 α) :=
      fun n ↦ add_sub_cancel 1 _
    simpa only [F, hg_eq, one_mul] using
      hf1_lim.mul (tendsto_one_add_pow_sub_exp_of_tendsto 2 hng_lim)
  have hint_tendsto := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) (integrable_const (1 : ℝ))
    hF_ptwise
  refine hint_tendsto.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  dsimp only; rw [dite_eq_left hn]
  exact (integral_inhomogeneousGraphMeasure_joint_degree_pgf hα0
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hij n hn) t s).symm

private lemma bivExp_bounds {α t s w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂) :
    0 ≤ Real.Gamma (1 - α) * (1 - t) * (1 - s) * (w₁ ^ α + w₂ ^ α - (w₁ + w₂) ^ α) ∧
      Real.Gamma (1 - α) * (1 - t) * (1 - s) * (w₁ ^ α + w₂ ^ α - (w₁ + w₂) ^ α) ≤
        Real.Gamma (1 - α) * (1 - t) * w₁ ^ α := by
  have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : 0 < w₁ := zero_lt_one.trans_le hw₁
  have h2 : 0 < w₂ := zero_lt_one.trans_le hw₂
  have hΔ0 : 0 ≤ w₁ ^ α + w₂ ^ α - (w₁ + w₂) ^ α :=
    sub_nonneg.mpr (rpow_add_lt_add_rpow hα1 h1 h2).le
  have hΔ_le : w₁ ^ α + w₂ ^ α - (w₁ + w₂) ^ α ≤ w₁ ^ α := by
    have := Real.rpow_le_rpow h2.le (by linarith : w₂ ≤ w₁ + w₂) hα0.le; linarith
  have hη : 0 ≤ Real.Gamma (1 - α) * (1 - t) := mul_nonneg hc.le (sub_nonneg.mpr ht.2.le)
  exact ⟨mul_nonneg (mul_nonneg hη (sub_nonneg.mpr hs.2.le)) hΔ0,
    (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hs.1] : 1 - s ≤ 1) hη)
      hΔ_le hΔ0 (mul_nonneg hη zero_le_one)).trans_eq (by ring)⟩

private lemma integrable_biv_and_prod_pgf {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ ↦
      Real.exp (Real.Gamma (1 - α) * (1 - t) * (1 - s) *
          (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
        Real.Gamma (1 - α) * (1 - t) * p.1 ^ α -
        Real.Gamma (1 - α) * (1 - s) * p.2 ^ α))
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)) ∧
    Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(Real.Gamma (1 - α) * (1 - t) * p.1 ^ α)) *
        Real.exp (-(Real.Gamma (1 - α) * (1 - s) * p.2 ^ α)))
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(integrable_const (1 : ℝ)).mono' (by fun_prop) ?_,
    (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_⟩
  · filter_upwards [ae_paretoProd_mem_Ici α hα0] with p hp
    have hA := (bivExp_bounds hα0 hα1 ht hs hp.1 hp.2).2
    have hC : 0 ≤ Real.Gamma (1 - α) * (1 - s) * p.2 ^ α :=
      mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hs.2.le))
        (Real.rpow_nonneg (zero_le_one.trans hp.2) α)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; linarith
  · filter_upwards [ae_paretoProd_mem_Ici α hα0] with p hp
    have h1 := exp_neg_le_one (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ht.2.le))
      (Real.rpow_nonneg (zero_le_one.trans hp.1) α))
    have h2 := exp_neg_le_one (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hs.2.le))
      (Real.rpow_nonneg (zero_le_one.trans hp.2) α))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) h1).trans h2

/-- Non-independence of the limiting joint degree distribution: for fixed $t, s \in (0, 1)$,
$\mathbb{E}[t^{D_\infty(1)} s^{D_\infty(2)}] \ne \mathbb{E}[t^{D_\infty(1)}]
\mathbb{E}[s^{D_\infty(2)}]$. -/
theorem theorem1_iii_non_independent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ q : ℕ × ℕ, t ^ q.1 * s ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α) ≠
      (∫ k : ℕ, t ^ k ∂(mixedPoissonDegreeMeasure α)) *
        (∫ k : ℕ, s ^ k ∂(mixedPoissonDegreeMeasure α)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  rw [joint_pgf_bivariateMixedPoissonDegreeMeasure hα0 hα1
      (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩),
    pgf_mixedPoissonDegreeMeasure_one_sub hα1 ht.1.le,
    pgf_mixedPoissonDegreeMeasure_one_sub hα1 hs.1.le,
    ← integral_prod_mul (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)
      (f := fun w ↦ Real.exp (-(Real.Gamma (1 - α) * (1 - t) * w ^ α)))
      (g := fun w ↦ Real.exp (-(Real.Gamma (1 - α) * (1 - s) * w ^ α)))]
  obtain ⟨hf_int, hg_int⟩ := integrable_biv_and_prod_pgf hα0 hα1 ht hs
  let d : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (Real.Gamma (1 - α) * (1 - t) * (1 - s) * (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) -
      Real.Gamma (1 - α) * (1 - t) * p.1 ^ α - Real.Gamma (1 - α) * (1 - s) * p.2 ^ α) -
    Real.exp (-(Real.Gamma (1 - α) * (1 - t) * p.1 ^ α)) *
      Real.exp (-(Real.Gamma (1 - α) * (1 - s) * p.2 ^ α))
  have hpos_ae : ∀ᵐ p ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)), 0 < d p := by
    filter_upwards [ae_paretoProd_mem_Ici α hα0] with p hp
    have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hΔ : 0 < p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α := sub_pos.mpr
      (rpow_add_lt_add_rpow hα1 (zero_lt_one.trans_le hp.1) (zero_lt_one.trans_le hp.2))
    have hpos_term : 0 < Real.Gamma (1 - α) * (1 - t) * (1 - s) *
        (p.1 ^ α + p.2 ^ α - (p.1 + p.2) ^ α) :=
      mul_pos (mul_pos (mul_pos hc (sub_pos.mpr ht.2)) (sub_pos.mpr hs.2)) hΔ
    dsimp only [d]; rw [← Real.exp_add]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hdiff_pos : 0 < ∫ p, d p ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
      (hf_int.sub hg_int)).mpr ?_
    have hsupp : Function.support d =ᵐ[(paretoMeasure 1 α).prod (paretoMeasure 1 α)] Set.univ :=
      ae_eq_univ.mpr (hpos_ae.mono fun _ h ↦ h.ne')
    rw [measure_congr hsupp, measure_univ]; exact zero_lt_one
  change 0 < ∫ p, (_ - _) ∂_ at hdiff_pos
  rw [integral_sub hf_int hg_int] at hdiff_pos
  exact ne_of_gt (sub_pos.mp hdiff_pos)

private lemma exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma integral_Ioi_rpow_mul_exp_neg_mul {α a : ℝ} (hα0 : 0 < α) (ha : 0 < a) :
    ∫ w in Ioi (1 : ℝ), w ^ α * Real.exp (-(a * w ^ α)) * (α * w ^ (-(α + 1))) =
      ∫ z in Ioi a, z⁻¹ * Real.exp (-z) := by
  let ψ : ℝ → ℝ := fun w ↦ a * w ^ α
  let dψ : ℝ → ℝ := fun w ↦ a * α * w ^ (α - 1)
  have himage : ψ '' Ioi 1 = Ioi a := by
    ext y; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : 1 < w ^ α := Real.one_lt_rpow hw hα0
      nlinarith
    · intro hy
      refine ⟨(y / a) ^ α⁻¹, Real.one_lt_rpow ((one_lt_div ha).mpr hy) (inv_pos.mpr hα0), ?_⟩
      dsimp only [ψ]
      rw [← Real.rpow_mul (div_pos (ha.trans hy) ha).le, inv_mul_cancel₀ hα0.ne',
        Real.rpow_one, mul_div_cancel₀ y ha.ne']
  have hderiv : ∀ w ∈ Ioi (1 : ℝ), HasDerivWithinAt ψ (dψ w) (Ioi 1) w := by
    intro w (hw : 1 < w)
    have hw0 : w ≠ 0 := (zero_lt_one.trans hw).ne'
    simpa only [ψ, dψ, mul_assoc] using
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hw0)).const_mul a).hasDerivWithinAt
  have hinj : InjOn ψ (Ioi 1) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have hw := congrArg (· ^ α⁻¹) (mul_left_cancel₀ ha.ne' h)
    rwa [← Real.rpow_mul (zero_lt_one.trans hw₁).le,
      ← Real.rpow_mul (zero_lt_one.trans hw₂).le,
      mul_inv_cancel₀ hα0.ne', Real.rpow_one, Real.rpow_one] at hw
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hinj (fun z : ℝ ↦ z⁻¹ * Real.exp (-z))
  rw [himage] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 1 < w) ↦ ?_
  have hw_pos : 0 < w := zero_lt_one.trans hw
  rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos ha hα0) (Real.rpow_pos_of_pos hw_pos _))]
  have hw1 : w ^ α * w ^ (-(α + 1)) = w ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hw_pos]; congr 1; ring
  have hw2 : w ^ (α - 1) * (w ^ α)⁻¹ = w ^ (-1 : ℝ) := by
    rw [← Real.rpow_neg hw_pos.le, ← Real.rpow_add hw_pos]; congr 1; ring
  dsimp only [ψ, dψ]
  rw [mul_inv, show a * α * w ^ (α - 1) * (a⁻¹ * (w ^ α)⁻¹ * Real.exp (-(a * w ^ α))) =
      (a * a⁻¹) * α * (w ^ (α - 1) * (w ^ α)⁻¹) * Real.exp (-(a * w ^ α)) by ring,
    mul_inv_cancel₀ ha.ne', one_mul, hw2,
    show w ^ α * Real.exp (-(a * w ^ α)) * (α * w ^ (-(α + 1))) =
      α * (w ^ α * w ^ (-(α + 1))) * Real.exp (-(a * w ^ α)) by ring,
    hw1]

private lemma integral_Ioi_inv_mul_exp_neg_le_one {b : ℝ} (hb : 1 ≤ b) :
    ∫ z in Ioi b, z⁻¹ * Real.exp (-z) ≤ 1 := by
  have hint_exp0 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hint_expb : IntegrableOn (fun z : ℝ ↦ Real.exp (-z)) (Ioi b) volume :=
    hint_exp0.mono_set (Ioi_subset_Ioi (zero_le_one.trans hb))
  have hint_inv : IntegrableOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Ioi b) volume := by
    refine hint_expb.mono'
      (((measurable_inv.mul (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : b < z)
    have hz1 : 1 ≤ z := hb.trans hz.le
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hz1))
      (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hz1)
  calc ∫ z in Ioi b, z⁻¹ * Real.exp (-z)
      ≤ ∫ z in Ioi b, Real.exp (-z) := by
        refine setIntegral_mono_on hint_inv hint_expb measurableSet_Ioi fun z (hz : b < z) ↦ ?_
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ (hb.trans hz.le))
    _ ≤ ∫ z in Ioi (0 : ℝ), Real.exp (-z) :=
        setIntegral_mono_set hint_exp0
          (ae_of_all _ fun z ↦ Real.exp_nonneg (-z))
          (Eventually.of_forall (Ioi_subset_Ioi (zero_le_one.trans hb)))
    _ = 1 := integral_exp_neg_Ioi_zero

private lemma integral_Ioi_inv_mul_exp_neg_le {a : ℝ} (ha : 0 < a) :
    ∫ z in Ioi a, z⁻¹ * Real.exp (-z) ≤ max (-Real.log a) 0 + 1 := by
  rcases le_or_gt 1 a with ha1 | ha1
  · exact (integral_Ioi_inv_mul_exp_neg_le_one ha1).trans
      (by linarith [le_max_right (-Real.log a) 0])
  · have hcont_inv : ContinuousOn (fun z : ℝ ↦ z⁻¹) (Icc a 1) :=
      continuousOn_inv₀.mono fun z hz ↦ (ha.trans_le hz.1).ne'
    have hcont_prod : ContinuousOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Icc a 1) :=
      hcont_inv.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    have hint_Ioc : IntegrableOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Ioc a 1) volume :=
      hcont_prod.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_inv_Ioc : IntegrableOn (fun z : ℝ ↦ z⁻¹) (Ioc a 1) volume :=
      hcont_inv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_Ioi1 : IntegrableOn (fun z : ℝ ↦ z⁻¹ * Real.exp (-z)) (Ioi 1) volume := by
      have hint_exp1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z)) (Ioi 1) volume := by
        simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
      refine hint_exp1.mono'
        (((measurable_inv.mul (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 1 < z)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hz).le)
        (Real.exp_nonneg _))]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hz.le)
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := a) (b := 1)) measurableSet_Ioi
      hint_Ioc hint_Ioi1
    rw [Ioc_union_Ioi_eq_Ioi ha1.le] at hsplit
    have h_Ioc_le : ∫ z in Ioc a 1, z⁻¹ * Real.exp (-z) ≤ -Real.log a := by
      calc ∫ z in Ioc a 1, z⁻¹ * Real.exp (-z)
          ≤ ∫ z in Ioc a 1, z⁻¹ := by
            refine setIntegral_mono_on hint_Ioc hint_inv_Ioc measurableSet_Ioc fun z hz ↦ ?_
            exact mul_le_of_le_one_right (inv_nonneg.mpr (ha.trans hz.1).le)
              (exp_neg_le_one (ha.trans hz.1).le)
        _ = ∫ z in a..1, z⁻¹ := (intervalIntegral.integral_of_le ha1.le).symm
        _ = Real.log (1 / a) := integral_inv_of_pos ha zero_lt_one
        _ = -Real.log a := by rw [one_div, Real.log_inv]
    have h_Ioi1_le : ∫ z in Ioi (1 : ℝ), z⁻¹ * Real.exp (-z) ≤ 1 :=
      integral_Ioi_inv_mul_exp_neg_le_one le_rfl
    rw [hsplit]
    linarith [le_max_left (-Real.log a) 0]

/-- Quantitative upper bound on the joint probability generating function factorization defect of
$(D_\infty(i), D_\infty(j))$ for $t, s \in (0, 1)$. -/
theorem theorem1_iii_joint_pgf_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t s : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Ioo (0 : ℝ) 1 →
      |(∫ q : ℕ × ℕ, t ^ q.1 * s ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α)) -
        (∫ k : ℕ, t ^ k ∂(mixedPoissonDegreeMeasure α)) *
          (∫ k : ℕ, s ^ k ∂(mixedPoissonDegreeMeasure α))| ≤
        Real.Gamma (1 - α) * (1 - s) * (1 - t) *
          Real.log ((1 + (Real.Gamma (1 - α) * (1 - s))⁻¹) *
            (1 + (Real.Gamma (1 - α) * (1 - t))⁻¹)) +
          C * ((1 - t) + (1 - s)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨c * (Real.log 2 + 1), mul_pos hc (by linarith), fun {t s} ht hs ↦ ?_⟩
  let μ := (paretoMeasure 1 α).prod (paretoMeasure 1 α)
  let η : ℝ := 1 - t
  let γ : ℝ := 1 - s
  have hη0 : 0 < η := sub_pos.mpr ht.2
  have hη1 : η < 1 := by dsimp only [η]; linarith [ht.1]
  have hγ0 : 0 < γ := sub_pos.mpr hs.2
  have hγ1 : γ < 1 := by dsimp only [γ]; linarith [hs.1]
  let a : ℝ := c * η / 2
  have ha : 0 < a := by positivity
  let F : ℝ × ℝ → ℝ := fun w ↦
    (Real.exp (c * η * γ * (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α)) - 1) *
      Real.exp (-(c * η * w.1 ^ α)) * Real.exp (-(c * γ * w.2 ^ α))
  let G : ℝ × ℝ → ℝ := fun w ↦ c * η * γ * (w.1 ^ α * Real.exp (-(a * w.1 ^ α)))
  have hF_nonneg : ∀ᵐ w ∂μ, 0 ≤ F w := (ae_paretoProd_mem_Ici α hα0).mono fun w hw ↦
    mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (Real.one_le_exp (bivExp_bounds hα0 hα1 ht hs hw.1 hw.2).1))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hF_eq :
      |(∫ q : ℕ × ℕ, t ^ q.1 * s ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α)) -
        (∫ k : ℕ, t ^ k ∂(mixedPoissonDegreeMeasure α)) *
          (∫ k : ℕ, s ^ k ∂(mixedPoissonDegreeMeasure α))| =
        ∫ w, F w ∂μ := by
    rw [joint_pgf_bivariateMixedPoissonDegreeMeasure hα0 hα1
        (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩),
      pgf_mixedPoissonDegreeMeasure_one_sub hα1 ht.1.le,
      pgf_mixedPoissonDegreeMeasure_one_sub hα1 hs.1.le,
      ← integral_prod_mul (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)
        (f := fun w ↦ Real.exp (-(c * η * w ^ α)))
        (g := fun w ↦ Real.exp (-(c * γ * w ^ α)))]
    obtain ⟨hf_int, hg_int⟩ := integrable_biv_and_prod_pgf hα0 hα1 ht hs
    have hsub_eq :
        (fun w : ℝ × ℝ ↦
          Real.exp (Real.Gamma (1 - α) * (1 - t) * (1 - s) *
              (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α) -
            Real.Gamma (1 - α) * (1 - t) * w.1 ^ α -
            Real.Gamma (1 - α) * (1 - s) * w.2 ^ α) -
          Real.exp (-(Real.Gamma (1 - α) * (1 - t) * w.1 ^ α)) *
            Real.exp (-(Real.Gamma (1 - α) * (1 - s) * w.2 ^ α))) = F := by
      ext w; dsimp only [F, c, η, γ]; rw [sub_mul, one_mul, sub_mul]; simp only [← Real.exp_add]
      exact congrArg (· - _) (congrArg Real.exp (by ring))
    rw [← integral_sub hf_int hg_int]
    change |∫ w, _ ∂μ| = _
    simp_rw [hsub_eq]
    exact abs_of_nonneg (integral_nonneg_of_ae hF_nonneg)
  have hG_int : Integrable G μ := by
    refine (integrable_const (c * η * γ * a⁻¹)).mono' (by fun_prop) ?_
    filter_upwards [ae_paretoProd_mem_Ici α hα0] with w hw
    have hw1 : 0 ≤ w.1 ^ α := Real.rpow_nonneg (zero_le_one.trans hw.1) α
    have hax : a * w.1 ^ α * Real.exp (-(a * w.1 ^ α)) ≤ 1 := by
      have h1 : a * w.1 ^ α ≤ Real.exp (a * w.1 ^ α) := by
        linarith [Real.add_one_le_exp (a * w.1 ^ α)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(a * w.1 ^ α)))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have hw_le : w.1 ^ α * Real.exp (-(a * w.1 ^ α)) ≤ a⁻¹ := by
      calc w.1 ^ α * Real.exp (-(a * w.1 ^ α))
          = a⁻¹ * (a * w.1 ^ α * Real.exp (-(a * w.1 ^ α))) := by field_simp [ha.ne']
        _ ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr ha.le)
        _ = a⁻¹ := mul_one _
    dsimp only [G]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hw1 (Real.exp_nonneg _)))]
    exact mul_le_mul_of_nonneg_left hw_le (by positivity)
  have hFG : ∀ᵐ w ∂μ, F w ≤ G w := by
    filter_upwards [ae_paretoProd_mem_Ici α hα0] with w hw
    have hw1 : 0 < w.1 := zero_lt_one.trans_le hw.1
    have hw2 : 0 < w.2 := zero_lt_one.trans_le hw.2
    have hΔ0 : 0 ≤ w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α :=
      sub_nonneg.mpr (rpow_add_lt_add_rpow hα1 hw1 hw2).le
    have hΔ1 : w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α ≤ w.1 ^ α := by
      have := Real.rpow_le_rpow hw2.le (by linarith : w.2 ≤ w.1 + w.2) hα0.le; linarith
    have hΔ2 : w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α ≤ w.2 ^ α := by
      have := Real.rpow_le_rpow hw1.le (by linarith : w.1 ≤ w.1 + w.2) hα0.le; linarith
    let u : ℝ := c * η * γ * (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α)
    have hu_le_w1 : u ≤ c * η * γ * w.1 ^ α :=
      mul_le_mul_of_nonneg_left hΔ1 (by positivity)
    have hu_le_sum : u ≤ a * w.1 ^ α + (c * γ / 2) * w.2 ^ α := by
      have havg : w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α ≤ (w.1 ^ α + w.2 ^ α) / 2 := by linarith
      have h1 : u ≤ c * η * γ * ((w.1 ^ α + w.2 ^ α) / 2) :=
        mul_le_mul_of_nonneg_left havg (by positivity)
      have h2 : (c * η / 2) * γ * w.1 ^ α ≤ (c * η / 2) * 1 * w.1 ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ1.le (by positivity))
          (Real.rpow_nonneg hw1.le α)
      have h3 : (c * γ / 2) * η * w.2 ^ α ≤ (c * γ / 2) * 1 * w.2 ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hη1.le (by positivity))
          (Real.rpow_nonneg hw2.le α)
      dsimp only [a]; linarith
    have hexp_le : Real.exp u * Real.exp (-(c * η * w.1 ^ α)) * Real.exp (-(c * γ * w.2 ^ α)) ≤
        Real.exp (-(a * w.1 ^ α)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h2 : 0 ≤ (c * γ / 2) * w.2 ^ α := mul_nonneg (by positivity) (Real.rpow_nonneg hw2.le α)
      dsimp only [a] at hu_le_sum ⊢; linarith
    calc F w = (Real.exp u - 1) * Real.exp (-(c * η * w.1 ^ α)) *
            Real.exp (-(c * γ * w.2 ^ α)) := rfl
      _ ≤ (u * Real.exp u) * Real.exp (-(c * η * w.1 ^ α)) * Real.exp (-(c * γ * w.2 ^ α)) := by
          gcongr; exact exp_sub_one_le_mul_exp u
      _ = u * (Real.exp u * Real.exp (-(c * η * w.1 ^ α)) * Real.exp (-(c * γ * w.2 ^ α))) := by
          ring
      _ ≤ (c * η * γ * w.1 ^ α) * Real.exp (-(a * w.1 ^ α)) := by
          exact mul_le_mul hu_le_w1 hexp_le (by positivity) (by positivity)
      _ = G w := by dsimp only [G]; ring
  have hG_eval : ∫ w, G w ∂μ = c * η * γ * ∫ z in Ioi a, z⁻¹ * Real.exp (-z) := by
    have hprod : ∫ w, G w ∂μ =
        c * η * γ * ∫ w : ℝ, w ^ α * Real.exp (-(a * w ^ α)) ∂(paretoMeasure 1 α) := by
      dsimp only [G, μ]
      rw [integral_const_mul]
      congr 1
      have h := integral_prod_mul (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)
        (f := fun w : ℝ ↦ w ^ α * Real.exp (-(a * w ^ α))) (g := fun _ : ℝ ↦ (1 : ℝ))
      simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h
    rw [hprod, integral_paretoMeasure_one_alpha_eq hα0, integral_Ioi_rpow_mul_exp_neg_mul hα0 ha]
  have hlog_bound : max (-Real.log a) 0 + 1 ≤
      Real.log ((1 + (c * γ)⁻¹) * (1 + (c * η)⁻¹)) + (Real.log 2 + 1) := by
    have hη_pos : 0 < (c * η)⁻¹ := inv_pos.mpr (mul_pos hc hη0)
    have hγ_pos : 0 < (c * γ)⁻¹ := inv_pos.mpr (mul_pos hc hγ0)
    have hlog_η_nonneg : 0 ≤ Real.log (1 + (c * η)⁻¹) := Real.log_nonneg (by linarith)
    have hlog_γ_nonneg : 0 ≤ Real.log (1 + (c * γ)⁻¹) := Real.log_nonneg (by linarith)
    have hneg_log_a : -Real.log a ≤ Real.log (1 + (c * η)⁻¹) + Real.log 2 := by
      have ha_inv : a⁻¹ = 2 * (c * η)⁻¹ := by
        dsimp only [a]; field_simp [hc.ne', hη0.ne']
      rw [← Real.log_inv, ha_inv, Real.log_mul (by norm_num) hη_pos.ne']
      have hmono : Real.log (c * η)⁻¹ ≤ Real.log (1 + (c * η)⁻¹) :=
        Real.log_le_log hη_pos (by linarith)
      linarith
    have hmax : max (-Real.log a) 0 ≤ Real.log (1 + (c * η)⁻¹) + Real.log 2 :=
      max_le hneg_log_a (by linarith)
    have hlog_prod : Real.log (1 + (c * η)⁻¹) ≤
        Real.log ((1 + (c * γ)⁻¹) * (1 + (c * η)⁻¹)) := by
      rw [Real.log_mul (by linarith) (by linarith)]; linarith
    linarith
  have hη_mul_γ : η * γ ≤ η + γ := by nlinarith
  rw [hF_eq]
  calc ∫ w, F w ∂μ
      ≤ ∫ w, G w ∂μ := integral_mono_of_nonneg hF_nonneg hG_int hFG
    _ = c * η * γ * ∫ z in Ioi a, z⁻¹ * Real.exp (-z) := hG_eval
    _ ≤ c * η * γ * (max (-Real.log a) 0 + 1) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_inv_mul_exp_neg_le ha) (by positivity)
    _ ≤ c * η * γ * (Real.log ((1 + (c * γ)⁻¹) * (1 + (c * η)⁻¹)) + (Real.log 2 + 1)) :=
        mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ = c * γ * η * Real.log ((1 + (c * γ)⁻¹) * (1 + (c * η)⁻¹)) +
          c * (Real.log 2 + 1) * (η * γ) := by ring
    _ ≤ c * γ * η * Real.log ((1 + (c * γ)⁻¹) * (1 + (c * η)⁻¹)) +
          c * (Real.log 2 + 1) * (η + γ) := by
        gcongr

/-- Asymptotic factorization of the joint PGF of $(D_\infty(1), D_\infty(2))$ as $t, s \to 1^-$. -/
theorem theorem1_iii_asymptotic_tail_independence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun p : ℝ × ℝ ↦
      |(∫ q : ℕ × ℕ, p.1 ^ q.1 * p.2 ^ q.2 ∂(bivariateMixedPoissonDegreeMeasure α)) -
        (∫ k : ℕ, p.1 ^ k ∂(mixedPoissonDegreeMeasure α)) *
          (∫ k : ℕ, p.2 ^ k ∂(mixedPoissonDegreeMeasure α))|)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let μ := (paretoMeasure 1 α).prod (paretoMeasure 1 α)
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun q w ↦
    (Real.exp (c * (1 - q.1) * (1 - q.2) * (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α)) - 1) *
      Real.exp (-(c * (1 - q.1) * w.1 ^ α)) * Real.exp (-(c * (1 - q.2) * w.2 ^ α))
  have hmem : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ) :=
    prod_mem_prod (Ioo_mem_nhdsLT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one)
  have hF_nonneg : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ∀ᵐ w ∂μ, 0 ≤ F q w :=
    fun q hq ↦ (ae_paretoProd_mem_Ici α hα0).mono fun w hw ↦ mul_nonneg (mul_nonneg
      (sub_nonneg.mpr (Real.one_le_exp (bivExp_bounds hα0 hα1 hq.1 hq.2 hw.1 hw.2).1))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hF_meas : ∀ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F q) μ :=
    Eventually.of_forall fun q ↦ (by fun_prop : Continuous (F q)).aestronglyMeasurable
  have hF_bound : ∀ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), ∀ᵐ w ∂μ, ‖F q w‖ ≤ (1 : ℝ) := by
    filter_upwards [hmem] with q hq
    filter_upwards [ae_paretoProd_mem_Ici α hα0, hF_nonneg q hq] with w hw hnn
    obtain ⟨hA0, hA_le_B⟩ := bivExp_bounds hα0 hα1 hq.1 hq.2 hw.1 hw.2
    have hexp_diff : (Real.exp (c * (1 - q.1) * (1 - q.2) *
          (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α)) - 1) *
        Real.exp (-(c * (1 - q.1) * w.1 ^ α)) ≤ 1 := by
      have h1 : Real.exp (c * (1 - q.1) * (1 - q.2) * (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α)) *
          Real.exp (-(c * (1 - q.1) * w.1 ^ α)) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; dsimp only [c]; linarith
      linarith [Real.exp_nonneg (-(c * (1 - q.1) * w.1 ^ α))]
    have hexp_C : Real.exp (-(c * (1 - q.2) * w.2 ^ α)) ≤ 1 := exp_neg_le_one
      (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hq.2.2.le))
        (Real.rpow_nonneg (zero_le_one.trans hw.2) _))
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) hexp_diff).trans hexp_C
  have hF_ptwise : ∀ᵐ w ∂μ,
      Tendsto (fun q : ℝ × ℝ ↦ F q w) (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 0) := by
    filter_upwards with w
    have htend : Tendsto (fun q : ℝ × ℝ ↦ F q w) (𝓝 ((1 : ℝ), (1 : ℝ))) (𝓝 (F (1, 1) w)) :=
      (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ F q w)).continuousAt.tendsto
    rw [show F (1, 1) w = 0 by simp [F]] at htend
    exact htend.mono_left
      ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm)
  have hint := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas hF_bound
    (integrable_const (1 : ℝ)) hF_ptwise
  rw [integral_zero] at hint
  refine hint.congr' ?_
  filter_upwards [hmem] with q hq
  rw [joint_pgf_bivariateMixedPoissonDegreeMeasure hα0 hα1
      (abs_le.mpr ⟨by linarith [hq.1.1], hq.1.2.le⟩)
      (abs_le.mpr ⟨by linarith [hq.2.1], hq.2.2.le⟩),
    pgf_mixedPoissonDegreeMeasure_one_sub hα1 hq.1.1.le,
    pgf_mixedPoissonDegreeMeasure_one_sub hα1 hq.2.1.le,
    ← integral_prod_mul (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)
      (f := fun w ↦ Real.exp (-(Real.Gamma (1 - α) * (1 - q.1) * w ^ α)))
      (g := fun w ↦ Real.exp (-(Real.Gamma (1 - α) * (1 - q.2) * w ^ α)))]
  obtain ⟨hf_int, hg_int⟩ := integrable_biv_and_prod_pgf hα0 hα1 hq.1 hq.2
  have h_eq_F :
      (fun w : ℝ × ℝ ↦
        Real.exp (Real.Gamma (1 - α) * (1 - q.1) * (1 - q.2) *
            (w.1 ^ α + w.2 ^ α - (w.1 + w.2) ^ α) -
          Real.Gamma (1 - α) * (1 - q.1) * w.1 ^ α -
          Real.Gamma (1 - α) * (1 - q.2) * w.2 ^ α) -
        Real.exp (-(Real.Gamma (1 - α) * (1 - q.1) * w.1 ^ α)) *
          Real.exp (-(Real.Gamma (1 - α) * (1 - q.2) * w.2 ^ α))) = F q := by
    ext w; dsimp only [F, c]; rw [sub_mul, one_mul, sub_mul]; simp only [← Real.exp_add]
    exact congrArg (· - _) (congrArg Real.exp (by ring))
  rw [← integral_sub hf_int hg_int]
  change _ = |∫ w, _ ∂μ|
  simp_rw [h_eq_F]
  exact (abs_of_nonneg (integral_nonneg_of_ae (hF_nonneg q hq))).symm

end Papers.arxiv_2212_08462
