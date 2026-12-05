module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.AffineRecurrence.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Univariate Regular Variation and Polar Limit Measures

Univariate tail regular variation, Pareto-like tail asymptotics, polar limit measure
construction on $\mathbb{R}^d$, and equivalence between polar multivariate regular variation and
limit-measure convergence on continuity sets bounded away from the origin in Section 3 of
Julian Gerstenberg, Ralph Neininger, and Denis Spiegel, *On solutions of the distributional
Bellman equation* (`arXiv:2202.00081v1`).

## Main declarations

- `Papers.«arxiv-2202.00081».IsUnivariateRegularlyVarying`,
  `Papers.«arxiv-2202.00081».IsParetoLike`,
  `Papers.«arxiv-2202.00081».IsParetoLike.isUnivariateRegularlyVarying`,
  `Papers.«arxiv-2202.00081».isUnivariateRegularlyVarying_iff_abs_and_balance`: univariate tail
  regular variation, Pareto-like distributions, and equivalence with radial regular variation plus
  tail balance ratios.
- `Papers.«arxiv-2202.00081».radialMeasure`,
  `Papers.«arxiv-2202.00081».polarMap`,
  `Papers.«arxiv-2202.00081».mrvLimitMeasure`,
  `Papers.«arxiv-2202.00081».mrvLimitMeasure_zero`,
  `Papers.«arxiv-2202.00081».mrvLimitMeasure_norm_gt`,
  `Papers.«arxiv-2202.00081».mrvLimitMeasure_ne_top_of_norm_ge`,
  `Papers.«arxiv-2202.00081».mrvLimitMeasure_smul`: polar limit measure construction on
  $\mathbb{R}^d$, scaling homogeneity, and finiteness away from the origin.
- `Papers.«arxiv-2202.00081».unitDir`,
  `Papers.«arxiv-2202.00081».polarSet`,
  `Papers.«arxiv-2202.00081».spectralMeasure_unique`,
  `Papers.«arxiv-2202.00081».tendsto_mrvLimitMeasure_of_isMultivariateRegularlyVarying`,
  `Papers.«arxiv-2202.00081».exists_spectralMeasure_of_tendsto_limitMeasure`,
  `Papers.«arxiv-2202.00081».isMultivariateRegularlyVarying_of_tendsto_limitMeasure`: uniqueness
  of the spherical spectral measure and equivalence with polar multivariate regular variation on
  bounded-away-from-zero continuity sets.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (`arXiv:2202.00081v1`):
  - Section 3 (`\label{sec:results}`, `\label{eq:reg_vag}`, `\label{ex:regvar}`):
    `IsUnivariateRegularlyVarying`, `IsParetoLike`,
    `IsParetoLike.isUnivariateRegularlyVarying`,
    `isUnivariateRegularlyVarying_iff_abs_and_balance`.
  - Section 3.3 (`\label{sec:regularly_varying_tails}`, `\label{eq:multregvag}`):
    `mrvLimitMeasure`, `mrvLimitMeasure_zero`, `mrvLimitMeasure_norm_gt`,
    `mrvLimitMeasure_ne_top_of_norm_ge`, `mrvLimitMeasure_smul`, `spectralMeasure_unique`,
    `tendsto_mrvLimitMeasure_of_isMultivariateRegularlyVarying`,
    `isMultivariateRegularlyVarying_of_tendsto_limitMeasure`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Univariate Regular Variation and Pareto-Like Tails -/

section UnivariateRegularVariation

/-- A real-valued random variable $X$ on $(\Omega, P)$ is regularly varying with index
$\alpha > 0$, slowly varying function $L$, and tail balance $q \in [0, 1]$. -/
def IsUnivariateRegularlyVarying {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∃ L : ℝ → ℝ, Asymptotics.IsSlowlyVarying L ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      Tendsto (fun x ↦ P.real {ω | x < X ω} / (x ^ (-α) * L x)) atTop (𝓝 q) ∧
      Tendsto (fun x ↦ P.real {ω | X ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 (1 - q))

/-- Definitional unfolding of `IsUnivariateRegularlyVarying`. -/
lemma isUnivariateRegularlyVarying_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α : ℝ) :
    IsUnivariateRegularlyVarying P X α =
      (0 < α ∧ ∃ L : ℝ → ℝ, Asymptotics.IsSlowlyVarying L ∧
        ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
          Tendsto (fun x ↦ P.real {ω | x < X ω} / (x ^ (-α) * L x)) atTop (𝓝 q) ∧
          Tendsto (fun x ↦ P.real {ω | X ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 (1 - q))) := rfl

/-- Characterization of `IsUnivariateRegularlyVarying`. -/
@[simp, grind =]
lemma isUnivariateRegularlyVarying_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α : ℝ) :
    IsUnivariateRegularlyVarying P X α ↔
      0 < α ∧ ∃ L : ℝ → ℝ, Asymptotics.IsSlowlyVarying L ∧
        ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
          Tendsto (fun x ↦ P.real {ω | x < X ω} / (x ^ (-α) * L x)) atTop (𝓝 q) ∧
          Tendsto (fun x ↦ P.real {ω | X ω < -x} / (x ^ (-α) * L x)) atTop (𝓝 (1 - q)) := Iff.rfl

/-- A real-valued random variable $X$ on $(\Omega, P)$ is Pareto-like with index $\alpha > 0$,
scale $c > 0$, and tail balance $q \in [0, 1]$. -/
def IsParetoLike {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α c q : ℝ) : Prop :=
  0 < α ∧ 0 < c ∧ 0 ≤ q ∧ q ≤ 1 ∧
    Tendsto (fun x ↦ P.real {ω | x < X ω} / (c * x ^ (-α))) atTop (𝓝 q) ∧
    Tendsto (fun x ↦ P.real {ω | X ω < -x} / (c * x ^ (-α))) atTop (𝓝 (1 - q))

/-- Definitional unfolding of `IsParetoLike`. -/
lemma isParetoLike_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α c q : ℝ) :
    IsParetoLike P X α c q =
      (0 < α ∧ 0 < c ∧ 0 ≤ q ∧ q ≤ 1 ∧
        Tendsto (fun x ↦ P.real {ω | x < X ω} / (c * x ^ (-α))) atTop (𝓝 q) ∧
        Tendsto (fun x ↦ P.real {ω | X ω < -x} / (c * x ^ (-α))) atTop (𝓝 (1 - q))) := rfl

/-- Characterization of `IsParetoLike`. -/
@[simp, grind =]
lemma isParetoLike_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (α c q : ℝ) :
    IsParetoLike P X α c q ↔
      0 < α ∧ 0 < c ∧ 0 ≤ q ∧ q ≤ 1 ∧
        Tendsto (fun x ↦ P.real {ω | x < X ω} / (c * x ^ (-α))) atTop (𝓝 q) ∧
        Tendsto (fun x ↦ P.real {ω | X ω < -x} / (c * x ^ (-α))) atTop (𝓝 (1 - q)) := Iff.rfl

/-- Every Pareto-like random variable is univariate regularly varying with the same index
$\alpha$. -/
theorem IsParetoLike.isUnivariateRegularlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α c q : ℝ} (h : IsParetoLike P X α c q) :
    IsUnivariateRegularlyVarying P X α := by
  rcases h with ⟨hα, hc, hq0, hq1, hR, hL⟩
  exact ⟨hα, fun _ ↦ c, Asymptotics.isSlowlyVarying_const hc, q, hq0, hq1,
    by simpa only [mul_comm (c : ℝ)] using hR, by simpa only [mul_comm (c : ℝ)] using hL⟩

/-- Equivalence between `IsUnivariateRegularlyVarying P X α` and regular variation of index
$-\alpha$ for $x \mapsto P\{|X| > x\}$ together with asymptotic tail balance ratios. -/
theorem isUnivariateRegularlyVarying_iff_abs_and_balance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (α : ℝ) :
    IsUnivariateRegularlyVarying P X α ↔
      0 < α ∧ Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < |X ω|}) (-α) ∧
        ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
          Tendsto (fun x ↦ P.real {ω | x < X ω} / P.real {ω | x < |X ω|}) atTop (𝓝 q) ∧
          Tendsto (fun x ↦ P.real {ω | X ω < -x} / P.real {ω | x < |X ω|}) atTop (𝓝 (1 - q)) := by
  have hsum : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x < |X ω|} = P.real {ω | x < X ω} + P.real {ω | X ω < -x} := fun x hx ↦ by
    have ht : NullMeasurableSet {ω | X ω < -x} P :=
      (measurableSet_Iio : MeasurableSet (Set.Iio (-x))).preimage hX.nullMeasurable
    rw [show {ω | x < |X ω|} = {ω | x < X ω} ∪ {ω | X ω < -x} by
        ext ω; simp [lt_abs, lt_neg],
      measureReal_union₀ ht
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Set.mem_ofPred_eq] at h1 h2; linarith).aedisjoint]
  constructor
  · rintro ⟨hα, L, hL, q, hq0, hq1, hR, hL_tail⟩
    have hg := hL.rpow_mul (-α)
    have hratio : Tendsto (fun x ↦ P.real {ω | x < |X ω|} / (x ^ (-α) * L x)) atTop (𝓝 1) := by
      have hadd := hR.add hL_tail; rw [add_sub_cancel] at hadd
      exact hadd.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
        simp only [hsum x hx, add_div])
    refine ⟨hα, hg.of_isEquivalent
      ((Asymptotics.isEquivalent_iff_tendsto_one hg.eventually_ne_zero).mpr hratio),
      q, hq0, hq1, ?_, ?_⟩
    · have hdiv := hR.div hratio one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hg.eventually_ne_zero, hratio.eventually_ne one_ne_zero]
        with x hgx hrx
      have habs : P.real {ω | x < |X ω|} ≠ 0 := fun h0 ↦ hrx (by rw [h0, zero_div])
      dsimp only [Pi.div_apply]
      field_simp [hgx, habs]
      rw [mul_assoc, mul_div_cancel_right₀ _ hgx]
    · have hdiv := hL_tail.div hratio one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hg.eventually_ne_zero, hratio.eventually_ne one_ne_zero]
        with x hgx hrx
      have habs : P.real {ω | x < |X ω|} ≠ 0 := fun h0 ↦ hrx (by rw [h0, zero_div])
      dsimp only [Pi.div_apply]
      field_simp [hgx, habs]
      rw [mul_assoc, mul_div_cancel_right₀ _ hgx]
  · rintro ⟨hα, hf, q, hq0, hq1, hR, hL_tail⟩
    let L : ℝ → ℝ := fun x ↦ x ^ α * P.real {ω | x < |X ω|}
    refine ⟨hα, L, by simpa only [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf, q, hq0, hq1,
      hR.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only [L]
        rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]),
      hL_tail.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp only [L]
        rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul])⟩

end UnivariateRegularVariation

/-! ### 2. Polar Limit Measure Construction -/

section LimitMeasure

/-- Radial Pareto-type tail measure
$\nu_\alpha(dr) = \alpha r^{-(\alpha + 1)} \mathbf{1}_{(0,\infty)}(r)\,dr$ on $\mathbb{R}$. -/
noncomputable def radialMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1))))

/-- Polar multiplication map $(r, \theta) \mapsto r \cdot \theta$ from
$\mathbb{R} \times \mathbb{S}^{d-1}$ to $\mathbb{R}^d$. -/
def polarMap (d : ℕ) :
    ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) :=
  fun p ↦ p.1 • (p.2 : EuclideanSpace ℝ (Fin d))

/-- Measurability of `polarMap d`. -/
lemma measurable_polarMap (d : ℕ) : Measurable (polarMap d) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

/-- Definitional unfolding of `polarMap d`. -/
lemma polarMap_def (d : ℕ) :
    polarMap d = fun p ↦ p.1 • (p.2 : EuclideanSpace ℝ (Fin d)) := rfl

/-- Evaluation of `polarMap d` on a radius-angle pair. -/
@[simp, grind =]
lemma polarMap_apply (d : ℕ) (r : ℝ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    polarMap d (r, θ) = r • (θ : EuclideanSpace ℝ (Fin d)) := rfl

/-- The radial measure `radialMeasure α` vanishes on $(0, \infty)^c$. -/
lemma radialMeasure_compl_Ioi (α : ℝ) : radialMeasure α (Set.Ioi (0 : ℝ))ᶜ = 0 := by
  rw [radialMeasure, withDensity_apply _ measurableSet_Ioi.compl,
    Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- $\sigma$-finiteness of `radialMeasure α` for every $\alpha \in \mathbb{R}$. -/
lemma sigmaFinite_radialMeasure (α : ℝ) : SigmaFinite (radialMeasure α) := by
  refine ⟨⟨fun n ↦ Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ∪ (Set.Ioi (0 : ℝ))ᶜ,
    fun _ ↦ Set.mem_univ _, fun n ↦ ?_, ?_⟩⟩
  · refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [radialMeasure_compl_Ioi, add_zero, radialMeasure, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    let M : ℝ := max 0
      (|α| * max ((1 / ((n : ℝ) + 1)) ^ (-(α + 1))) (((n : ℝ) + 1) ^ (-(α + 1))))
    have hle : ∀ r ∈ Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ∩ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α * r ^ (-(α + 1))) ≤ ENNReal.ofReal M := by
      rintro r ⟨⟨hr1, hr2⟩, hr0⟩
      refine ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _)))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      rcases le_or_gt (-(α + 1)) 0 with hexp | hexp
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hr1.le hexp) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow hr0.le hr2.le hexp.le) (le_max_right _ _)
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Ioi) hle) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp [Real.volume_Ioo]))
  · ext r
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Ioo, Set.mem_compl_iff, Set.mem_Ioi,
      not_lt, Set.mem_univ, iff_true]
    rcases le_or_gt r 0 with hr | hr
    · exact ⟨0, Or.inr hr⟩
    · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hr
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt r
      exact ⟨max n₁ n₂, Or.inl ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂))) hn₁, lt_of_lt_of_le hn₂
        (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))⟩⟩

/-- Exact value of `radialMeasure α` on open rays $(s, \infty)$ for $\alpha > 0$ and $s > 0$. -/
lemma radialMeasure_Ioi {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : 0 < s) :
    radialMeasure α (Set.Ioi s) = ENNReal.ofReal (s ^ (-α)) := by
  rw [radialMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hs.le)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by linarith) hs).const_mul α)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by positivity [hs.trans hr])]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs,
    show -(α + 1) + 1 = -α by ring,
    show α * (-s ^ (-α) / -α) = s ^ (-α) by field_simp [hα.ne']]

/-- Singletons have measure zero under `radialMeasure α`. -/
lemma radialMeasure_singleton (α r : ℝ) : radialMeasure α {r} = 0 := by
  rw [radialMeasure, withDensity_apply _ (MeasurableSet.singleton r),
    Measure.restrict_restrict (MeasurableSet.singleton r), Measure.restrict_eq_zero.mpr
      (measure_mono_null Set.inter_subset_left Real.volume_singleton), lintegral_zero_measure]

/-- Polar limit measure $\mu = \nu_\alpha \otimes P_\Theta$ on $\mathbb{R}^d$ induced by radial
index $\alpha > 0$ and spherical probability measure $P_\Theta$ on $\mathbb{S}^{d-1}$. -/
noncomputable def mrvLimitMeasure {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (polarMap d) ((radialMeasure α).prod P_Θ)

/-- Definitional unfolding of `mrvLimitMeasure`. -/
lemma mrvLimitMeasure_def {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    mrvLimitMeasure α P_Θ = Measure.map (polarMap d) ((radialMeasure α).prod P_Θ) := rfl

/-- Evaluation of `mrvLimitMeasure α P_Θ` on a measurable set restricted to $(0, \infty) \times
\mathbb{S}^{d-1}$. -/
lemma mrvLimitMeasure_eq_prod_Ioi {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    mrvLimitMeasure α P_Θ B =
      ((radialMeasure α).prod P_Θ) ((polarMap d ⁻¹' B) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  rw [mrvLimitMeasure_def, Measure.map_apply (measurable_polarMap d) hB]
  have hnull : ((radialMeasure α).prod P_Θ)
      ((polarMap d ⁻¹' B) \ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) = 0 :=
    measure_mono_null
      (fun p hp ↦ Set.mk_mem_prod (fun hr ↦ hp.2 ⟨hr, Set.mem_univ _⟩) (Set.mem_univ p.2))
      (by rw [Measure.prod_prod, radialMeasure_compl_Ioi, zero_mul])
  exact (measure_inter_add_sdiff (polarMap d ⁻¹' B)
    (measurableSet_Ioi.prod MeasurableSet.univ)).symm.trans (by rw [hnull, add_zero])

/-- The polar limit measure assigns measure zero to the origin $\{0\}$. -/
theorem mrvLimitMeasure_zero {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] : mrvLimitMeasure α P_Θ {0} = 0 := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ (MeasurableSet.singleton 0)]
  have hempty : (polarMap d ⁻¹' {0}) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, polarMap,
      smul_eq_zero, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro (hp1 | hθ) hr
    · rw [hp1] at hr; exact lt_irrefl 0 hr
    · have h1 := mem_sphere_zero_iff_norm.mp p.2.2
      rw [hθ, norm_zero] at h1
      exact zero_ne_one h1
  rw [hempty, measure_empty]

/-- On sets $\{z \mid s < \|z\|\}$ with $s > 0$, `mrvLimitMeasure α P_Θ` equals $s^{-\alpha}$. -/
theorem mrvLimitMeasure_norm_gt {d : ℕ} {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {s : ℝ} (hs : 0 < s) :
    mrvLimitMeasure α P_Θ {z | s < ‖z‖} = ENNReal.ofReal (s ^ (-α)) := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ (isOpen_lt continuous_const continuous_norm).measurableSet]
  have heq : (polarMap d ⁻¹' {z | s < ‖z‖}) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) =
      Set.Ioi s ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, polarMap, norm_smul,
      Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.2.2, mul_one, Set.mem_prod, Set.mem_Ioi,
      Set.mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [abs_of_pos h2] at h1,
      fun h1 ↦ ⟨by rwa [abs_of_pos (hs.trans h1)], hs.trans h1⟩⟩
  rw [heq, Measure.prod_prod, radialMeasure_Ioi hα hs, measure_univ, mul_one]

/-- Every set bounded away from the origin ($\|z\| \ge r > 0$) has finite `mrvLimitMeasure`. -/
theorem mrvLimitMeasure_ne_top_of_norm_ge {d : ℕ} {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {r : ℝ} (hr : 0 < r) :
    mrvLimitMeasure α P_Θ {z | r ≤ ‖z‖} < ⊤ :=
  lt_of_le_of_lt (measure_mono fun _ hz ↦ lt_of_lt_of_le (half_lt_self hr) hz)
    (mrvLimitMeasure_norm_gt hα P_Θ (half_pos hr) ▸ ENNReal.ofReal_lt_top)

/-- $\sigma$-finiteness of `mrvLimitMeasure α P_Θ` for $\alpha > 0$ and probability measure
$P_\Theta$. -/
lemma sigmaFinite_mrvLimitMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] : SigmaFinite (mrvLimitMeasure α P_Θ) := by
  refine ⟨⟨fun n ↦ {z | 1 / ((n : ℝ) + 1) ≤ ‖z‖} ∪ {0}, fun _ ↦ Set.mem_univ _,
    fun n ↦ lt_of_le_of_lt (measure_union_le _ _) ?_, ?_⟩⟩
  · rw [mrvLimitMeasure_zero, add_zero]
    exact mrvLimitMeasure_ne_top_of_norm_ge hα P_Θ (by positivity)
  · ext z
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, Or.inr rfl⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
      exact ⟨n, Or.inl hn.le⟩

/-- Pushforward of `radialMeasure α` under multiplication by $c^{-1}$ for $c > 0$. -/
lemma map_inv_mul_radialMeasure (α : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun r : ℝ ↦ c⁻¹ * r) (radialMeasure α) =
      ENNReal.ofReal (c ^ (-α)) • radialMeasure α := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul c⁻¹) hA, radialMeasure,
    withDensity_apply _ (measurable_const_mul c⁻¹ hA),
    Measure.restrict_restrict (measurable_const_mul c⁻¹ hA),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ hA, Measure.restrict_restrict hA,
    ← lintegral_indicator ((measurable_const_mul c⁻¹ hA).inter measurableSet_Ioi) _,
    ← lintegral_indicator (hA.inter measurableSet_Ioi) _]
  have hint_map : ∫⁻ r, (((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ)).indicator
      (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) r ∂volume =
      ENNReal.ofReal c * ∫⁻ u,
        (((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) (c * u) ∂volume := by
    have hmp := lintegral_map (μ := volume)
      ((by fun_prop : Measurable (fun r : ℝ ↦ ENNReal.ofReal (α * r ^ (-(α + 1))))).indicator
        ((measurable_const_mul c⁻¹ hA).inter (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))))
      (measurable_const_mul c)
    rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
      ENNReal.ofReal_inv_of_pos hc, lintegral_smul_measure, smul_eq_mul] at hmp
    rw [← hmp, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hconst_lhs : ENNReal.ofReal c * ∫⁻ u,
      (((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ)).indicator
        (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) (c * u) ∂volume =
      ∫⁻ u, ENNReal.ofReal c *
        (((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) (c * u) ∂volume :=
    (lintegral_const_mul _ (((by fun_prop :
      Measurable (fun r : ℝ ↦ ENNReal.ofReal (α * r ^ (-(α + 1))))).indicator
      ((measurable_const_mul c⁻¹ hA).inter
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))).comp
      (measurable_const_mul c))).symm
  have hconst_rhs : ENNReal.ofReal (c ^ (-α)) * ∫⁻ u,
      (A ∩ Set.Ioi (0 : ℝ)).indicator
        (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) u ∂volume =
      ∫⁻ u, ENNReal.ofReal (c ^ (-α)) *
        (A ∩ Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal (α * r ^ (-(α + 1)))) u ∂volume :=
    (lintegral_const_mul _ ((by fun_prop :
      Measurable (fun r : ℝ ↦ ENNReal.ofReal (α * r ^ (-(α + 1))))).indicator
      (hA.inter (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))))).symm
  rw [hint_map, hconst_lhs, hconst_rhs]
  refine lintegral_congr fun u ↦ ?_
  by_cases huA : u ∈ A <;> by_cases hu0 : 0 < u
  · have hcu0 : 0 < c * u := mul_pos hc hu0
    have hpre : c * u ∈ (fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A := by
      simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using huA
    have hmem1 : c * u ∈ ((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ) := ⟨hpre, hcu0⟩
    have hmem2 : u ∈ A ∩ Set.Ioi (0 : ℝ) := ⟨huA, hu0⟩
    rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-α))]
    congr 1; rw [Real.mul_rpow hc.le hu0.le]
    have hpow : c * c ^ (-(α + 1)) = c ^ (-α) := by
      calc c * c ^ (-(α + 1)) = c ^ (1 : ℝ) * c ^ (-(α + 1)) := by rw [Real.rpow_one]
        _ = c ^ (1 + -(α + 1)) := (Real.rpow_add hc 1 (-(α + 1))).symm
        _ = c ^ (-α) := by ring_nf
    calc c * (α * (c ^ (-(α + 1)) * u ^ (-(α + 1))))
        = (c * c ^ (-(α + 1))) * (α * u ^ (-(α + 1))) := by ring
      _ = c ^ (-α) * (α * u ^ (-(α + 1))) := by rw [hpow]
  · have hnot1 : c * u ∉ ((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ) :=
      fun h ↦ hu0 (pos_of_mul_pos_right h.2 hc.le)
    have hnot2 : u ∉ A ∩ Set.Ioi (0 : ℝ) := fun h ↦ hu0 h.2
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero, mul_zero]
  · have hnot1 : c * u ∉ ((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ) :=
      fun h ↦ huA (by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using h.1)
    have hnot2 : u ∉ A ∩ Set.Ioi (0 : ℝ) := fun h ↦ huA h.1
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero, mul_zero]
  · have hnot1 : c * u ∉ ((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' A) ∩ Set.Ioi (0 : ℝ) :=
      fun h ↦ hu0 (pos_of_mul_pos_right h.2 hc.le)
    have hnot2 : u ∉ A ∩ Set.Ioi (0 : ℝ) := fun h ↦ hu0 h.2
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero, mul_zero]

/-- Scaling homogeneity of `mrvLimitMeasure`: for $c > 0$ and any set $B$,
`mrvLimitMeasure α P_Θ (c • B) = ENNReal.ofReal (c ^ (-α)) * mrvLimitMeasure α P_Θ B`. -/
theorem mrvLimitMeasure_smul {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {c : ℝ} (hc : 0 < c) (B : Set (EuclideanSpace ℝ (Fin d))) :
    mrvLimitMeasure α P_Θ (c • B) = ENNReal.ofReal (c ^ (-α)) * mrvLimitMeasure α P_Θ B := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  obtain ⟨⟨s_span, hs_univ, hs_fin, hs_union⟩⟩ := sigmaFinite_radialMeasure α
  have : SigmaFinite (ENNReal.ofReal (c ^ (-α)) • radialMeasure α) :=
    ⟨⟨s_span, hs_univ, fun n ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs_fin n), hs_union⟩⟩
  let eE : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).toMeasurableEquiv
  let eR : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).toMeasurableEquiv
  let eP := MeasurableEquiv.prodCongr eR
    (MeasurableEquiv.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hpre : eE ⁻¹' B = c • B := by
    ext z
    change eE z ∈ B ↔ z ∈ c • B
    dsimp only [eE, Homeomorph.toMeasurableEquiv_coe]
    rw [Homeomorph.smulOfNeZero_apply, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  have hcomp : (eE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ polarMap d =
      polarMap d ∘ eP := by
    funext ⟨r, θ⟩
    change eE (polarMap d (r, θ)) = polarMap d (eP (r, θ))
    dsimp only [eE, eP, eR, Homeomorph.toMeasurableEquiv_coe, polarMap]
    change c⁻¹ • (r • (θ : EuclideanSpace ℝ (Fin d))) = (c⁻¹ * r) • (θ : EuclideanSpace ℝ (Fin d))
    rw [smul_smul]
  rw [← hpre, mrvLimitMeasure_def, ← MeasurableEquiv.map_apply eE,
    Measure.map_map eE.measurable (measurable_polarMap d), hcomp,
    ← Measure.map_map (measurable_polarMap d) eP.measurable]
  have hprod : Measure.map eP ((radialMeasure α).prod P_Θ) =
      (ENNReal.ofReal (c ^ (-α)) • radialMeasure α).prod P_Θ := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply eP.measurable (MeasurableSet.prod hs ht)]
    have hpre_st : eP ⁻¹' (s ×ˢ t) = ((fun r : ℝ ↦ c⁻¹ * r) ⁻¹' s) ×ˢ t := by
      ext ⟨r, θ⟩; rfl
    rw [hpre_st, Measure.prod_prod, ← Measure.map_apply (measurable_const_mul c⁻¹) hs,
      map_inv_mul_radialMeasure α hc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hprod, Measure.prod_smul_left, Measure.map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  exact (measurable_polarMap d).aemeasurable

end LimitMeasure

/-! ### 3. Polar Characterization of Multivariate Regular Variation -/

section PolarEquivalence

/-- Measurable unit-direction projection $z \mapsto z / \|z\|$ on $\mathbb{R}^d \setminus \{0\}$,
taking a default unit vector $\theta_0$ at the origin. -/
noncomputable def unitDir {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  if hz : z ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))) then θ₀
  else ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

/-- On nonzero vectors `z`, `unitDir θ₀ z` equals `‖z‖⁻¹ • z`. -/
lemma unitDir_of_ne_zero {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    (unitDir θ₀ z : EuclideanSpace ℝ (Fin d)) = ‖z‖⁻¹ • z := by
  simp [unitDir, Set.mem_singleton_iff, hz]

/-- Measurability of `unitDir θ₀`. -/
lemma measurable_unitDir {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Measurable (unitDir θ₀) := by
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) := {0}
  have hcomp : Measurable (fun z : ↥S₀ᶜ ↦ (⟨‖(z : EuclideanSpace ℝ (Fin d))‖⁻¹ • (z : _), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Set.notMem_singleton_iff.mp z.2))]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    Continuous.measurable (Continuous.codRestrict
      ((continuous_subtype_val.norm.inv₀
        fun z ↦ norm_ne_zero_iff.mpr (Set.notMem_singleton_iff.mp z.2)).smul
        continuous_subtype_val) _)
  exact Measurable.dite measurable_const hcomp
    (MeasurableSet.singleton (0 : EuclideanSpace ℝ (Fin d)))

/-- Continuity of `unitDir θ₀` away from the origin. -/
lemma continuousOn_unitDir {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContinuousOn (unitDir θ₀) {z : EuclideanSpace ℝ (Fin d) | 0 < ‖z‖} := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < ‖z‖}
  let g : EuclideanSpace ℝ (Fin d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun z ↦ if hz : 0 < ‖z‖ then ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (ne_of_gt hz)]⟩ else θ₀
  have hcont : Continuous (U.domRestrict g) := by
    have hsub : U.domRestrict g = fun z : U ↦ (⟨‖(z : EuclideanSpace ℝ (Fin d))‖⁻¹ • (z : _), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (ne_of_gt z.2)]⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      funext z
      apply Subtype.ext
      dsimp only [Set.domRestrict_apply, g]
      rw [dite_eq_left (show 0 < ‖(z : EuclideanSpace ℝ (Fin d))‖ from z.2)]
    rw [hsub]
    exact Continuous.codRestrict
      ((continuous_subtype_val.norm.inv₀ fun z ↦ ne_of_gt z.2).smul continuous_subtype_val) _
  refine (continuousOn_iff_continuous_domRestrict.mpr hcont).congr (fun z hz ↦ ?_)
  dsimp only [g]
  rw [dite_eq_left (show 0 < ‖z‖ from hz)]
  exact Subtype.ext (unitDir_of_ne_zero θ₀ (norm_ne_zero_iff.mp (ne_of_gt hz)))

/-- On nonzero vectors `z`, `evalOnUnitDirection f z` agrees with `f (unitDir θ₀ z)`. -/
lemma evalOnUnitDirection_eq_comp_unitDir {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    evalOnUnitDirection f z = f (unitDir θ₀ z) := by
  rw [evalOnUnitDirection_of_ne_zero f hz]
  congr 1; exact Subtype.ext (unitDir_of_ne_zero θ₀ hz).symm

/-- Scale invariance of `unitDir θ₀` under positive scalar multiplication. -/
lemma unitDir_smul_pos {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {x : ℝ} (hx : 0 < x) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    unitDir θ₀ (x⁻¹ • z) = unitDir θ₀ z := by
  apply Subtype.ext
  rw [unitDir_of_ne_zero θ₀ (smul_ne_zero (inv_ne_zero hx.ne') hz), unitDir_of_ne_zero θ₀ hz,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx, mul_inv_rev, inv_inv, smul_smul,
    mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]

/-- Polar sector $\{z \in \mathbb{R}^d \setminus \{0\} \mid \|z\| \in R_{\mathrm{set}},\,
z / \|z\| \in A\}$. -/
def polarSet {d : ℕ} (R_set : Set ℝ)
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ‖z‖ ∈ R_set ∧ ∃ h : z ≠ 0,
    (⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ A}

/-- Measurability of `polarSet R_set A` for measurable radial and angular sets. -/
lemma measurableSet_polarSet {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {R_set : Set ℝ}
    (hR : MeasurableSet R_set) {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA : MeasurableSet A) : MeasurableSet (polarSet R_set A) := by
  have heq : polarSet R_set A = (norm ⁻¹' R_set) ∩
      ({z : EuclideanSpace ℝ (Fin d) | z ≠ 0} ∩ unitDir θ₀ ⁻¹' A) := by
    ext z; simp only [polarSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hz, h2⟩
      exact ⟨h1, hz, by
        rwa [show unitDir θ₀ z = ⟨‖z‖⁻¹ • z, _⟩ from Subtype.ext (unitDir_of_ne_zero θ₀ hz)]⟩
    · rintro ⟨h1, hz, h2⟩
      exact ⟨h1, hz, by
        rwa [← show unitDir θ₀ z = ⟨‖z‖⁻¹ • z, _⟩ from Subtype.ext (unitDir_of_ne_zero θ₀ hz)]⟩
  rw [heq]
  exact (hR.preimage continuous_norm.measurable).inter
    (isOpen_ne.measurableSet.inter (hA.preimage (measurable_unitDir θ₀)))

/-- Membership characterization for a polar sector `polarSet R_set A`. -/
lemma polarSet_mem_iff {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (R_set : Set ℝ)
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ polarSet R_set A ↔ ‖z‖ ∈ R_set ∧ z ≠ 0 ∧ unitDir θ₀ z ∈ A := by
  simp only [polarSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, hz, h2⟩ ↦ ⟨h1, hz, ?_⟩, fun ⟨h1, hz, h2⟩ ↦ ⟨h1, hz, ?_⟩⟩
  · rwa [show unitDir θ₀ z = ⟨‖z‖⁻¹ • z, _⟩ from Subtype.ext (unitDir_of_ne_zero θ₀ hz)]
  · rwa [← show unitDir θ₀ z = ⟨‖z‖⁻¹ • z, _⟩ from Subtype.ext (unitDir_of_ne_zero θ₀ hz)]

/-- Rescaling membership in a polar sector `polarSet R_set A` with $R_{\mathrm{set}} \subseteq
(0, \infty)$. -/
lemma preimage_smul_polarSet {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {x : ℝ} (hx : 0 < x) {R_set : Set ℝ} (hR : R_set ⊆ Set.Ioi (0 : ℝ))
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (v : EuclideanSpace ℝ (Fin d)) :
    x⁻¹ • v ∈ polarSet R_set A ↔ x⁻¹ * ‖v‖ ∈ R_set ∧ unitDir θ₀ v ∈ A := by
  simp only [polarSet, Set.mem_ofPred_eq]
  conv_lhs => arg 1; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx]
  constructor
  · rintro ⟨h1, hinv_ne, h2⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ hinv_ne (by simp [h0])
    exact ⟨h1, by
      convert h2 using 1
      exact (unitDir_smul_pos θ₀ hx hv_ne).symm.trans
        (Subtype.ext (unitDir_of_ne_zero θ₀ (smul_ne_zero (inv_ne_zero hx.ne') hv_ne)))⟩
  · rintro ⟨h1, h2⟩
    have hv_ne := norm_ne_zero_iff.mp (pos_of_mul_pos_right (hR h1) (inv_nonneg.mpr hx.le)).ne'
    exact ⟨h1, smul_ne_zero (inv_ne_zero hx.ne') hv_ne, by
      convert h2 using 1
      exact (Subtype.ext (unitDir_of_ne_zero θ₀
        (smul_ne_zero (inv_ne_zero hx.ne') hv_ne))).symm.trans (unitDir_smul_pos θ₀ hx hv_ne)⟩

/-- Product evaluation of `mrvLimitMeasure α P_Θ` on a polar sector `polarSet R_set A` with
$R_{\mathrm{set}} \subseteq (0, \infty)$. -/
lemma mrvLimitMeasure_polarSet {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {R_set : Set ℝ} (hR : MeasurableSet R_set)
    (hR_pos : R_set ⊆ Set.Ioi (0 : ℝ))
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A) :
    mrvLimitMeasure α P_Θ (polarSet R_set A) = radialMeasure α R_set * P_Θ A := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P_Θ Set.univ ≠ 0)
  rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ (measurableSet_polarSet θ₀ hR hA)]
  have heq : (polarMap d ⁻¹' polarSet R_set A) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = R_set ×ˢ A := by
    ext ⟨r, θ⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, polarSet, polarMap,
      Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, _, h2⟩, hr⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp θ.2, mul_one] at h1
      exact ⟨h1, by convert h2 using 1; exact Subtype.ext (by
        simp [norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2, smul_smul,
          inv_mul_cancel₀ hr.ne'])⟩
    · rintro ⟨h1, h2⟩
      have hr : 0 < r := hR_pos h1
      have hne : r • (θ : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by
        have hn := congr_arg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2,
          mul_one, norm_zero] at hn
        exact hr.ne' hn
      exact ⟨⟨by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2,
        mul_one], hne, by convert h2 using 1; exact Subtype.ext (by
          simp [norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2, smul_smul,
            inv_mul_cancel₀ hr.ne'])⟩, hr⟩
  rw [heq, Measure.prod_prod]

/-- Every sphere $\{z \in \mathbb{R}^d \mid \|z\| = t\}$ has `mrvLimitMeasure` zero. -/
lemma mrvLimitMeasure_norm_eq_zero {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] (t : ℝ) :
    mrvLimitMeasure α P_Θ {z : EuclideanSpace ℝ (Fin d) | ‖z‖ = t} = 0 := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  have hsub : (polarMap d ⁻¹' {z : EuclideanSpace ℝ (Fin d) | ‖z‖ = t}) ∩
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ⊆ ({t} : Set ℝ) ×ˢ Set.univ := by
    rintro ⟨r, θ⟩ ⟨h1, hr, _⟩
    simp only [Set.mem_Ioi] at hr
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, polarMap, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2, mul_one] at h1
    exact ⟨h1, Set.mem_univ _⟩
  exact measure_mono_null hsub (by rw [Measure.prod_prod, radialMeasure_singleton, zero_mul])

private noncomputable def condSphereMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t x : ℝ) :
    ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  let posMeas : 0 < P.real {ω | t * x < ‖V ω‖} →
      ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := fun h ↦
    ⟨((ENNReal.ofReal (P.real {ω | t * x < ‖V ω‖})⁻¹) •
      P.restrict {ω | t * x < ‖V ω‖}).map (unitDir θ₀ ∘ V), by
      have hne_top : P {ω | t * x < ‖V ω‖} ≠ ⊤ := fun htop ↦ by
        rw [measureReal_def, htop, ENNReal.toReal_top] at h; exact lt_irrefl 0 h
      have hpos' : 0 < (P {ω | t * x < ‖V ω‖}).toReal := by rwa [← measureReal_def]
      have : IsProbabilityMeasure
          ((ENNReal.ofReal (P.real {ω | t * x < ‖V ω‖})⁻¹) •
            P.restrict {ω | t * x < ‖V ω‖}) := ⟨by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          ENNReal.ofReal_inv_of_pos h, measureReal_def, ENNReal.ofReal_toReal hne_top,
          ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos').1.ne' hne_top]⟩
      exact ⟨by
        rw [Measure.map_apply_of_aemeasurable ((measurable_unitDir θ₀).comp hV).aemeasurable
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  let negMeas : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨Measure.dirac θ₀, inferInstance⟩
  if h : 0 < P.real {ω | t * x < ‖V ω‖} then posMeas h else negMeas

private lemma condSphereMeasure_coe {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t x : ℝ} (hpos : 0 < P.real {ω | t * x < ‖V ω‖}) :
    (condSphereMeasure P hV θ₀ t x :
        Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ((ENNReal.ofReal (P.real {ω | t * x < ‖V ω‖})⁻¹) •
        P.restrict {ω | t * x < ‖V ω‖}).map (unitDir θ₀ ∘ V) := by
  simp [condSphereMeasure, hpos]

private lemma condSphereMeasure_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hpos : 0 < P.real {ω | t * x < ‖V ω‖})
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    (∫ θ, f θ ∂(condSphereMeasure P hV θ₀ t x :
        Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) =
      (∫ ω in {ω | t * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
        P.real {ω | t * x < ‖V ω‖} := by
  rw [condSphereMeasure_coe P hV θ₀ hpos,
    integral_map ((measurable_unitDir θ₀).comp hV).aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
    div_eq_inv_mul]
  congr 1
  exact setIntegral_congr_ae (measurableSet_lt measurable_const hV.norm)
    (Eventually.of_forall fun ω hω ↦
      (evalOnUnitDirection_eq_comp_unitDir θ₀ f
        (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (mul_pos ht hx) hω)))).symm)

private lemma condSphereMeasure_apply_real {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t x : ℝ} (hpos : 0 < P.real {ω | t * x < ‖V ω‖})
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A) :
    ((condSphereMeasure P hV θ₀ t x :
        Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).real A =
      P.real {ω | t * x < ‖V ω‖ ∧ unitDir θ₀ (V ω) ∈ A} / P.real {ω | t * x < ‖V ω‖} := by
  rw [condSphereMeasure_coe P hV θ₀ hpos, measureReal_def,
    Measure.map_apply ((measurable_unitDir θ₀).comp hV) hA, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.restrict_apply (hA.preimage ((measurable_unitDir θ₀).comp hV)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), div_eq_inv_mul,
    ← measureReal_def]
  congr 1; congr 1; ext ω; simp [and_comm]

private lemma tendsto_condSphereMeasure_of_mrv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V) {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V ω‖}) (-α))
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
          P.real {ω | x < ‖V ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (condSphereMeasure P hV θ₀ t) atTop
      (𝓝 (⟨P_Θ, inferInstance⟩ :
        ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have ht_pos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  have hdiv := (hSpec t ht f).div (hRV.tendsto_div ht) ht_pos.ne'
  rw [mul_div_cancel_left₀ _ ht_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.eventually_pos,
    ((tendsto_id.const_mul_atTop ht :
      Tendsto (fun x : ℝ ↦ t * x) atTop atTop)).eventually hRV.eventually_pos]
    with x hx0 hx_pos htx_pos
  rw [condSphereMeasure_integral P hV θ₀ ht hx0 htx_pos f]
  dsimp only [Pi.div_apply]
  field_simp [hx_pos.ne', htx_pos.ne']

private lemma spec_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V V' : Ω → EuclideanSpace ℝ (Fin d)} (hV' : Measurable V') (hae : V =ᵐ[P] V')
    {α : ℝ} (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
          P.real {ω | x < ‖V ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) :
    ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V' ω‖}, evalOnUnitDirection f (V' ω) ∂P) /
          P.real {ω | x < ‖V' ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)) := fun s hs f ↦
  (hSpec s hs f).congr fun x ↦ by
    have hint : ∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P =
        ∫ ω in {ω | s * x < ‖V' ω‖}, evalOnUnitDirection f (V' ω) ∂P := by
      rw [setIntegral_congr_set
        (show {ω | s * x < ‖V ω‖} =ᵐ[P] {ω | s * x < ‖V' ω‖} from
          hae.mono fun ω hω ↦ by simp [hω])]
      exact setIntegral_congr_ae (measurableSet_lt measurable_const hV'.norm)
        (hae.mono fun ω hω _ ↦ by simp [hω])
    rw [hint, measureReal_congr
      (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖V' ω‖} from hae.mono fun ω hω ↦ by simp [hω])]

/-- Uniqueness of the spherical spectral probability measure in `IsMultivariateRegularlyVarying`.
-/
theorem spectralMeasure_unique
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEMeasurable V P) {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V ω‖}) (-α))
    {P₁ P₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
          P.real {ω | x < ‖V ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P₁)))
    (h₂ : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
          P.real {ω | x < ‖V ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P₂))) :
    P₁ = P₂ := by
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P₁ Set.univ ≠ 0)
  have hRV' := hRV.congr (Eventually.of_forall fun x ↦
    measureReal_congr (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖hV.mk V ω‖} from
      hV.ae_eq_mk.mono fun ω hω ↦ by simp [hω]))
  exact congr_arg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    (tendsto_condSphereMeasure_of_mrv P hV.measurable_mk hRV' θ₀ P₁
      (spec_congr_ae hV.measurable_mk hV.ae_eq_mk P₁ h₁) one_pos)
    (tendsto_condSphereMeasure_of_mrv P hV.measurable_mk hRV' θ₀ P₂
      (spec_congr_ae hV.measurable_mk hV.ae_eq_mk P₂ h₂) one_pos))

private lemma exists_open_cover_polarSector {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {s : ℝ} (hs : 0 < s)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    (hGU : (G ∩ {z | s < ‖z‖}).Nonempty) :
    ∃ (a b : ℕ → ℝ) (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
      (∀ n, s < a n ∧ a n < b n ∧ MeasurableSet (A n) ∧ P_Θ (frontier (A n)) = 0) ∧
      (∀ n, polarSet (Set.Ioc (a n) (b n)) (A n) ⊆ G ∩ {z | s < ‖z‖}) ∧
      G ∩ {z | s < ‖z‖} = ⋃ n : ℕ, polarSet (Set.Ioc (a n) (b n)) (A n) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {z | s < ‖z‖}
  have hcover : ∀ z : ↥(G ∩ U), ∃ a b : ℝ,
      ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      s < a ∧ a < b ∧ MeasurableSet A ∧ P_Θ (frontier A) = 0 ∧
      z.1 ∈ interior (polarSet (Set.Ioc a b) A) ∧ polarSet (Set.Ioc a b) A ⊆ G ∩ U := by
    rintro ⟨z₀, hz₀G, hz₀U⟩
    have hr₀_pos : 0 < ‖z₀‖ := hs.trans hz₀U
    have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp hr₀_pos.ne'
    let θ₀' := unitDir θ₀ z₀
    have hpolar_eq : polarMap d (‖z₀‖, θ₀') = z₀ := by
      simp [polarMap, θ₀', unitDir_of_ne_zero θ₀ hz₀_ne, smul_smul, mul_inv_cancel₀ hr₀_pos.ne']
    have hmem_GU : polarMap d (‖z₀‖, θ₀') ∈ G ∩ U := hpolar_eq.symm ▸ ⟨hz₀G, hz₀U⟩
    have hnhds : polarMap d ⁻¹' (G ∩ U) ∈ 𝓝 (‖z₀‖, θ₀') :=
      (continuous_fst.smul
        (continuous_subtype_val.comp continuous_snd)).continuousAt.preimage_mem_nhds
        ((hG.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds hmem_GU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub_prod⟩ := hnhds
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hs₁
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hs₂
    let δ := min δ₁ ((‖z₀‖ - s) / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁ (half_pos (sub_pos.mpr hz₀U))
    obtain ⟨t, ht_mem, ht_null⟩ := exists_null_frontier_thickening P_Θ {θ₀'} hε
    rw [Metric.thickening_singleton] at ht_null
    let a := ‖z₀‖ - δ / 2; let b := ‖z₀‖ + δ / 2; let A := Metric.ball θ₀' t
    refine ⟨a, b, A, by have := min_le_right δ₁ ((‖z₀‖ - s) / 2); dsimp [a]; linarith,
      by dsimp [a, b]; linarith, Metric.isOpen_ball.measurableSet, ht_null, ?_, ?_⟩
    · let W₀ : Set (EuclideanSpace ℝ (Fin d)) :=
        {z | a < ‖z‖} ∩ {z | ‖z‖ < b} ∩ ({z | 0 < ‖z‖} ∩ unitDir θ₀ ⁻¹' A)
      have hW₀_open : IsOpen W₀ := isOpen_iff_mem_nhds.mpr fun w ⟨⟨hw1, hw2⟩, hw3, hw4⟩ ↦
        Filter.inter_mem
          (Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
            ((isOpen_lt continuous_norm continuous_const).mem_nhds hw2))
          (Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw3)
            (((continuousOn_unitDir θ₀).continuousAt
              ((isOpen_lt continuous_const continuous_norm).mem_nhds hw3)).preimage_mem_nhds
              (Metric.isOpen_ball.mem_nhds hw4)))
      have hzW₀ : z₀ ∈ W₀ := by
        refine ⟨⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩, hr₀_pos, ?_⟩
        change unitDir θ₀ z₀ ∈ Metric.ball θ₀' t
        exact Metric.mem_ball_self ht_mem.1
      have hW₀_sub : W₀ ⊆ polarSet (Set.Ioc a b) A := by
        rintro z ⟨⟨ha_lt, hb_lt⟩, hz_pos, hzA⟩
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
        have hz_eq : (⟨‖z‖⁻¹ • z, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = unitDir θ₀ z :=
          Subtype.ext (unitDir_of_ne_zero θ₀ hz_ne).symm
        refine ⟨⟨ha_lt, hb_lt.le⟩, hz_ne, ?_⟩
        rw [hz_eq]
        exact hzA
      exact interior_maximal hW₀_sub hW₀_open hzW₀
    · rintro z ⟨⟨ha_lt, hb_le⟩, hzne, hzA⟩
      have hdist_r : dist ‖z‖ ‖z₀‖ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have := min_le_left δ₁ ((‖z₀‖ - s) / 2)
        dsimp [a, b] at ha_lt hb_le
        constructor <;> linarith
      have hz_eq : unitDir θ₀ z = ⟨‖z‖⁻¹ • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)]⟩ :=
        Subtype.ext (unitDir_of_ne_zero θ₀ hzne)
      have hdist_θ : unitDir θ₀ z ∈ Metric.ball θ₀' ε :=
        Metric.ball_subset_ball ht_mem.2.le (hz_eq ▸ hzA)
      have hz_polar : polarMap d (‖z‖, unitDir θ₀ z) = z := by
        simp [polarMap, unitDir_of_ne_zero θ₀ hzne, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzne)]
      rw [← hz_polar]
      exact hsub_prod (Set.mk_mem_prod (hδ₁_sub hdist_r) (hε_sub hdist_θ))
  choose a b A hsa hab hA hf hint hsub using hcover
  obtain ⟨T₀, hT₀_count, hT₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : ↥(G ∩ U) ↦ interior (polarSet (Set.Ioc (a z) (b z)) (A z)))
    (fun _ ↦ isOpen_interior)
  have hT₀_ne : T₀.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨z₀, hz₀⟩ := hGU
    have hmem : z₀ ∈ ⋃ z : ↥(G ∩ U), interior (polarSet (Set.Ioc (a z) (b z)) (A z)) :=
      Set.mem_iUnion.mpr ⟨⟨z₀, hz₀⟩, hint ⟨z₀, hz₀⟩⟩
    rw [← hT₀_eq, hempty] at hmem; simp at hmem
  obtain ⟨g, hg⟩ := hT₀_count.exists_eq_range hT₀_ne
  refine ⟨fun n ↦ a (g n), fun n ↦ b (g n), fun n ↦ A (g n),
    fun n ↦ ⟨hsa (g n), hab (g n), hA (g n), hf (g n)⟩, fun n ↦ hsub (g n),
    Subset.antisymm (fun z hz ↦ ?_) (Set.iUnion_subset fun n ↦ hsub (g n))⟩
  have hmem : z ∈ ⋃ z' ∈ T₀, interior (polarSet (Set.Ioc (a z') (b z')) (A z')) := by
    rw [hT₀_eq]; exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hint ⟨z, hz⟩⟩
  rw [hg, Set.biUnion_range] at hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem; exact Set.mem_iUnion.mpr ⟨n, interior_subset hn⟩

private lemma isPiSystem_polarSector {d : ℕ}
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (s : ℝ) :
    IsPiSystem {W : Set (EuclideanSpace ℝ (Fin d)) | W = ∅ ∨ ∃ a b : ℝ,
      ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      s < a ∧ a < b ∧ MeasurableSet A ∧ P_Θ (frontier A) = 0 ∧ W = polarSet (Set.Ioc a b) A} := by
  rintro W₁ (rfl | ⟨a₁, b₁, A₁, hsa₁, hab₁, hA₁, hf₁, rfl⟩)
    W₂ (rfl | ⟨a₂, b₂, A₂, hsa₂, hab₂, hA₂, hf₂, rfl⟩) _
  · exact Or.inl (Set.empty_inter _)
  · exact Or.inl (Set.empty_inter _)
  · exact Or.inl (Set.inter_empty _)
  · by_cases hab : max a₁ a₂ < min b₁ b₂
    · refine Or.inr ⟨max a₁ a₂, min b₁ b₂, A₁ ∩ A₂, lt_max_of_lt_left hsa₁, hab, hA₁.inter hA₂,
        measure_mono_null (frontier_inter_subset A₁ A₂)
          (measure_union_null (measure_mono_null Set.inter_subset_left hf₁)
            (measure_mono_null Set.inter_subset_right hf₂)), ?_⟩
      ext z
      simp only [Set.mem_inter_iff, polarSet, Set.mem_Ioc, le_inf_iff, Set.mem_ofPred_eq]
      aesop
    · refine Or.inl ?_
      ext z; simp only [Set.mem_inter_iff, polarSet, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro ⟨⟨h1a, h1b⟩, _, _⟩ ⟨⟨h2a, h2b⟩, _, _⟩
      exact hab (lt_of_lt_of_le (max_lt h1a h2a) (le_min h1b h2b))

/-- Portmanteau open-set $\liminf$ inequality deduced from convergence on polar continuity sectors
bounded away from the origin. -/
lemma liminf_open_le_of_polarSector {d : ℕ}
    (θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {s : ℝ} (hs : 0 < s) {ι : Type*} {l : Filter ι}
    (μ : ι → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (hν_restr : ν = ν.restrict {z | s < ‖z‖})
    (h_sec : ∀ {a b : ℝ}, s < a → a < b →
      ∀ {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)},
      MeasurableSet A → P_Θ (frontier A) = 0 →
      Tendsto (fun i ↦ (μ i).real (polarSet (Set.Ioc a b) A)) l
        (𝓝 (ν.real (polarSet (Set.Ioc a b) A)))) :
    ∀ G : Set (EuclideanSpace ℝ (Fin d)), IsOpen G → ν G ≤ l.liminf (fun i ↦ μ i G) := by
  intro G hG
  let U : Set (EuclideanSpace ℝ (Fin d)) := {z | s < ‖z‖}
  have hG_eq : ν G = ν (G ∩ U) := by
    conv_lhs => rw [hν_restr]
    rw [Measure.restrict_apply hG.measurableSet]
  rw [hG_eq]
  rcases Set.eq_empty_or_nonempty (G ∩ U) with hGU_empty | hGU_ne
  · simp [hGU_empty]
  obtain ⟨a, b, A, hprop, hsub, hunion⟩ := exists_open_cover_polarSector θ₀ P_Θ hs hG hGU_ne
  let U_fin : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun N ↦ ⋃ W ∈ (Finset.range N).image (fun n ↦ polarSet (Set.Ioc (a n) (b n)) (A n)), W
  have hS_meas : ∀ W ∈ {W : Set (EuclideanSpace ℝ (Fin d)) | W = ∅ ∨ ∃ a b : ℝ,
      ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      s < a ∧ a < b ∧ MeasurableSet A ∧ P_Θ (frontier A) = 0 ∧
      W = polarSet (Set.Ioc a b) A}, MeasurableSet W := by
    rintro W (rfl | ⟨_, _, _, _, _, hA, _, rfl⟩)
    · exact MeasurableSet.empty
    · exact measurableSet_polarSet θ₀ measurableSet_Ioc hA
  by_cases hl : l.NeBot
  · have hU_fin_le : ∀ N : ℕ, ν (U_fin N) ≤ l.liminf (fun i ↦ μ i G) := fun N ↦ by
      have hpi_lim : Tendsto (fun i ↦ (μ i).real (U_fin N)) l (𝓝 (ν.real (U_fin N))) :=
        (isPiSystem_polarSector P_Θ s).tendsto_measureReal_biUnion
          (t := (Finset.range N).image (fun n ↦ polarSet (Set.Ioc (a n) (b n)) (A n)))
          (fun W hW ↦ by
            rcases Finset.mem_image.mp hW with ⟨n, _, rfl⟩
            exact Or.inr ⟨a n, b n, A n, (hprop n).1, (hprop n).2.1, (hprop n).2.2.1,
              (hprop n).2.2.2, rfl⟩)
          hS_meas
          (by rintro W (rfl | ⟨a', b', A', hsa', hab', hA', hf', rfl⟩)
              · simp only [measureReal_empty, tendsto_const_nhds]
              · exact h_sec hsa' hab' hA' hf')
      have henn_lim : Tendsto (fun i ↦ μ i (U_fin N)) l (𝓝 (ν (U_fin N))) := by
        have hof := ENNReal.tendsto_ofReal hpi_lim
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
        exact hof.congr' (Eventually.of_forall fun i ↦ by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)])
      rw [← henn_lim.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun i ↦ measure_mono ?_)
      dsimp only [U_fin]
      refine Set.iUnion₂_subset fun W hW ↦ ?_
      rcases Finset.mem_image.mp hW with ⟨n, _, rfl⟩
      exact (hsub n).trans Set.inter_subset_left
    have hacc : Tendsto (fun N ↦ ν (U_fin (N + 1))) atTop (𝓝 (ν (G ∩ U))) := by
      have ht : Tendsto
          (fun N ↦ ν (Set.accumulate (fun n ↦ polarSet (Set.Ioc (a n) (b n)) (A n)) N))
          atTop (𝓝 (ν (⋃ n, polarSet (Set.Ioc (a n) (b n)) (A n)))) :=
        tendsto_measure_iUnion_accumulate
      rw [← hunion] at ht
      refine ht.congr (fun N ↦ ?_)
      dsimp [U_fin]
      rw [Set.accumulate_def]
      congr 1
      ext z
      simp
    exact le_of_tendsto' hacc (fun N ↦ hU_fin_le (N + 1))
  · rw [Filter.not_neBot.mp hl, Filter.liminf_bot]
    exact le_top

/-- If $V$ is multivariate regularly varying with index $\alpha > 0$ and spectral probability
measure $P_\Theta$, then for every measurable set $C \subset \mathbb{R}^d$ bounded away from the
origin with $\mu(\partial C) = 0$, the rescaled tail ratio
$P\{x^{-1} V \in C\} / P\{\|V\| > x\}$ converges to $\mu.\mathrm{real}(C)$ as $x \to +\infty$,
where $\mu = \mathrm{mrvLimitMeasure}\,\alpha\,P_\Theta$. -/
theorem tendsto_mrvLimitMeasure_of_isMultivariateRegularlyVarying
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEMeasurable V P) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying P V α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
          P.real {ω | x < ‖V ω‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_meas : MeasurableSet C)
    (hC_bdd : ∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖)
    (hC_cont : mrvLimitMeasure α P_Θ (frontier C) = 0) :
    Tendsto (fun x ↦ P.real {ω | x⁻¹ • V ω ∈ C} / P.real {ω | x < ‖V ω‖})
      atTop (𝓝 ((mrvLimitMeasure α P_Θ).real C)) := by
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P_Θ Set.univ ≠ 0)
  let V' := hV.mk V
  have hV'_meas : Measurable V' := hV.measurable_mk
  have hV'_ae : V =ᵐ[P] V' := hV.ae_eq_mk
  have hRV' := hMRV.isRegularlyVarying_norm.congr (Eventually.of_forall fun x ↦
    measureReal_congr (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖V' ω‖} from
      hV'_ae.mono fun ω hω ↦ by simp [hω]))
  have hSpec' := spec_congr_ae hV'_meas hV'_ae P_Θ hSpec
  suffices h : Tendsto (fun x ↦ P.real {ω | x⁻¹ • V' ω ∈ C} / P.real {ω | x < ‖V' ω‖})
      atTop (𝓝 ((mrvLimitMeasure α P_Θ).real C)) from
    h.congr fun x ↦ by
      rw [measureReal_congr (show {ω | x⁻¹ • V ω ∈ C} =ᵐ[P] {ω | x⁻¹ • V' ω ∈ C} from
          hV'_ae.mono fun ω hω ↦ by simp [hω]),
        measureReal_congr (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖V' ω‖} from
          hV'_ae.mono fun ω hω ↦ by simp [hω])]
  obtain ⟨r, hr_pos, hr_le⟩ := hC_bdd
  let s : ℝ := r / 2
  have hs_pos : 0 < s := half_pos hr_pos
  let U : Set (EuclideanSpace ℝ (Fin d)) := {z | s < ‖z‖}
  have hC_sub_U : C ⊆ U := fun z hz ↦ lt_of_lt_of_le (half_lt_self hr_pos) (hr_le z hz)
  have hU_meas := mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hs_pos
  let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨ENNReal.ofReal (s ^ α) • (mrvLimitMeasure α P_Θ).restrict U, ⟨by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, hU_meas, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]⟩⟩
  let μ_x : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun x ↦
    let posMeas : 0 < P.real {ω | s * x < ‖V' ω‖} →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun h ↦
      ⟨((ENNReal.ofReal (P.real {ω | s * x < ‖V' ω‖})⁻¹) •
        P.restrict {ω | s * x < ‖V' ω‖}).map (x⁻¹ • V'), by
        have hne_top : P {ω | s * x < ‖V' ω‖} ≠ ⊤ := fun htop ↦ by
          rw [measureReal_def, htop, ENNReal.toReal_top] at h; exact lt_irrefl 0 h
        have hpos' : 0 < (P {ω | s * x < ‖V' ω‖}).toReal := by rwa [← measureReal_def]
        have : IsProbabilityMeasure
            ((ENNReal.ofReal (P.real {ω | s * x < ‖V' ω‖})⁻¹) •
              P.restrict {ω | s * x < ‖V' ω‖}) := ⟨by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            ENNReal.ofReal_inv_of_pos h, measureReal_def, ENNReal.ofReal_toReal hne_top,
            ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos').1.ne' hne_top]⟩
        exact ⟨by
          rw [Measure.map_apply_of_aemeasurable (hV'_meas.const_smul x⁻¹).aemeasurable
            MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
    if h : 0 < P.real {ω | s * x < ‖V' ω‖} then posMeas h else μ_lim
  have hpos_sx : ∀ᶠ x in atTop, 0 < P.real {ω | s * x < ‖V' ω‖} :=
    ((tendsto_id.const_mul_atTop hs_pos :
      Tendsto (fun x : ℝ ↦ s * x) atTop atTop)).eventually hRV'.eventually_pos
  have h_mux_apply : ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B → B ⊆ U →
      ∀ᶠ x in atTop, (μ_x x : Measure (EuclideanSpace ℝ (Fin d))).real B =
        P.real {ω | x⁻¹ • V' ω ∈ B} / P.real {ω | s * x < ‖V' ω‖} := by
    intro B hB hB_sub
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_sx] with x hx0 hsx_pos
    have hsub_sx : {ω | x⁻¹ • V' ω ∈ B} ⊆ {ω | s * x < ‖V' ω‖} := fun ω hω ↦ by
      have hlt : s < ‖x⁻¹ • V' ω‖ := hB_sub hω
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, lt_inv_mul_iff₀ hx0,
        mul_comm] at hlt
      exact hlt
    have hcoe : (μ_x x : Measure (EuclideanSpace ℝ (Fin d))) =
        ((ENNReal.ofReal (P.real {ω | s * x < ‖V' ω‖})⁻¹) •
          P.restrict {ω | s * x < ‖V' ω‖}).map (x⁻¹ • V') := by
      simp [μ_x, hsx_pos]
    have hinter : (x⁻¹ • V') ⁻¹' B ∩ {ω | s * x < ‖V' ω‖} = {ω | x⁻¹ • V' ω ∈ B} :=
      Set.inter_eq_self_of_subset_left hsub_sx
    rw [hcoe, measureReal_def,
      Measure.map_apply (hV'_meas.const_smul x⁻¹) hB, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply ((hV'_meas.const_smul x⁻¹) hB),
      hinter, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hsx_pos.le), ← measureReal_def, div_eq_inv_mul]
  have h_sector_tendsto : ∀ {a b : ℝ}, s < a → a < b →
      ∀ {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)},
      MeasurableSet A → P_Θ (frontier A) = 0 →
      Tendsto (fun x ↦ (μ_x x : Measure (EuclideanSpace ℝ (Fin d))).real (polarSet (Set.Ioc a b) A))
        atTop (𝓝 ((μ_lim : Measure (EuclideanSpace ℝ (Fin d))).real
          (polarSet (Set.Ioc a b) A))) := by
    intro a b hsa hab A hA hA_front
    have ha_pos : 0 < a := hs_pos.trans hsa
    have h_ray : ∀ {t : ℝ}, 0 < t →
        Tendsto (fun x ↦ P.real {ω | t * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} /
          P.real {ω | x < ‖V' ω‖}) atTop (𝓝 (t ^ (-α) * P_Θ.real A)) := by
      intro t ht
      have hcond := (ENNReal.tendsto_toReal (measure_ne_top P_Θ A)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
          (tendsto_condSphereMeasure_of_mrv P hV'_meas hRV' θ₀ P_Θ hSpec' ht) hA_front)
      refine ((hRV'.tendsto_div ht).mul hcond).congr' ?_
      filter_upwards [hRV'.eventually_pos,
        ((tendsto_id.const_mul_atTop ht :
          Tendsto (fun x : ℝ ↦ t * x) atTop atTop)).eventually hRV'.eventually_pos]
        with x hx_pos htx_pos
      dsimp only [Function.comp_def]
      rw [← measureReal_def, condSphereMeasure_apply_real P hV'_meas θ₀ htx_pos hA]
      field_simp [hx_pos.ne', htx_pos.ne']
    have hdiff : Tendsto (fun x ↦
        P.real {ω | x⁻¹ • V' ω ∈ polarSet (Set.Ioc a b) A} / P.real {ω | x < ‖V' ω‖})
        atTop (𝓝 ((a ^ (-α) - b ^ (-α)) * P_Θ.real A)) := by
      have hsub := (h_ray ha_pos).sub (h_ray (ha_pos.trans hab)); rw [← sub_mul] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        ((tendsto_id.const_mul_atTop ha_pos :
          Tendsto (fun x : ℝ ↦ a * x) atTop atTop)).eventually hRV'.eventually_pos]
        with x hx0 hax_pos
      have hsdiff : {ω | a * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} \
          {ω | b * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} =
          {ω | x⁻¹ • V' ω ∈ polarSet (Set.Ioc a b) A} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
        rw [preimage_smul_polarSet θ₀ hx0 (fun (_ : ℝ) (h : _ ∈ Set.Ioc a b) ↦ ha_pos.trans h.1) A]
        simp only [Set.mem_Ioc, lt_inv_mul_iff₀ hx0, inv_mul_le_iff₀ hx0, mul_comm x]
        by_cases hAω : unitDir θ₀ (V' ω) ∈ A <;>
          rcases lt_or_ge (b * x) ‖V' ω‖ with hbx | hbx <;> simp [hAω, hbx, hbx.not_gt]
      have hfin_a : P {ω | a * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} ≠ ⊤ :=
        ne_top_of_le_ne_top (fun htop ↦ by
          rw [measureReal_def, htop, ENNReal.toReal_top] at hax_pos; exact lt_irrefl 0 hax_pos)
          (measure_mono fun _ h ↦ h.1)
      have hsub_ab : {ω | b * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} ⊆
          {ω | a * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} :=
        fun ω hω ↦ ⟨lt_trans (mul_lt_mul_of_pos_right hab hx0) hω.1, hω.2⟩
      have hsdiff_real :
          P.real ({ω | a * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} \
            {ω | b * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A}) =
          P.real {ω | a * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} -
            P.real {ω | b * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} :=
        measureReal_sdiff hsub_ab
          ((measurableSet_lt measurable_const hV'_meas.norm).inter
            (hA.preimage ((measurable_unitDir θ₀).comp hV'_meas)))
          hfin_a
      rw [← hsdiff, hsdiff_real, sub_div]
    have hW_meas := measurableSet_polarSet θ₀ (measurableSet_Ioc : MeasurableSet (Set.Ioc a b)) hA
    have hW_sub_U : polarSet (Set.Ioc a b) A ⊆ U := fun _ hz ↦ lt_trans hsa hz.1.1
    have hIoc : (radialMeasure α).real (Set.Ioc a b) = a ^ (-α) - b ^ (-α) := by
      have hdiff : Set.Ioi a \ Set.Ioi b = Set.Ioc a b := by ext r; simp
      rw [measureReal_def, ← hdiff,
        measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
          (radialMeasure_Ioi hMRV.α_pos (ha_pos.trans hab) ▸ ENNReal.ofReal_ne_top),
        radialMeasure_Ioi hMRV.α_pos ha_pos, radialMeasure_Ioi hMRV.α_pos (ha_pos.trans hab),
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos ha_pos hab.le (by linarith [hMRV.α_pos])))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg ha_pos.le _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (ha_pos.trans hab).le _)]
    rw [measureReal_def, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hW_meas, Set.inter_eq_self_of_subset_left hW_sub_U,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs_pos.le _),
      mrvLimitMeasure_polarSet α P_Θ (measurableSet_Ioc : MeasurableSet (Set.Ioc a b))
        (fun _ h ↦ ha_pos.trans h.1) hA,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hIoc]
    have hdiv := hdiff.div (hRV'.tendsto_div hs_pos) (Real.rpow_pos_of_pos hs_pos (-α)).ne'
    have hEq : (a ^ (-α) - b ^ (-α)) * P_Θ.real A / s ^ (-α) =
        s ^ α * ((a ^ (-α) - b ^ (-α)) * P_Θ.real A) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, neg_neg, mul_comm]
    rw [hEq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hRV'.eventually_pos, hpos_sx, h_mux_apply hW_meas hW_sub_U]
      with x hx_pos hsx_pos hmux
    dsimp only [Pi.div_apply]
    rw [hmux]; field_simp [hx_pos.ne', hsx_pos.ne']
  have h_opens := liminf_open_le_of_polarSector θ₀ P_Θ hs_pos
    (fun x ↦ (μ_x x : Measure (EuclideanSpace ℝ (Fin d))))
    (μ_lim : Measure (EuclideanSpace ℝ (Fin d)))
    (by
      ext B hB
      simp only [μ_lim, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply hB,
        Measure.restrict_apply
          (hB.inter (isOpen_lt continuous_const continuous_norm).measurableSet)]
      rw [Set.inter_assoc, Set.inter_self])
    h_sector_tendsto
  have hlim_front : (μ_lim : Measure (EuclideanSpace ℝ (Fin d))) (frontier C) = 0 := by
    rw [ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply isClosed_frontier.measurableSet,
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans hC_cont.le), mul_zero]
  have hC_conv_real : Tendsto (fun i ↦ (μ_x i : Measure (EuclideanSpace ℝ (Fin d))).real C)
      atTop (𝓝 ((μ_lim : Measure (EuclideanSpace ℝ (Fin d))).real C)) := by
    simpa only [Function.comp_def, ← measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ C)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
          (tendsto_of_forall_isOpen_le_liminf' h_opens) hlim_front)
  have hlim_C : (μ_lim : Measure (EuclideanSpace ℝ (Fin d))).real C =
      s ^ α * (mrvLimitMeasure α P_Θ).real C := by
    rw [measureReal_def, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hC_meas, Set.inter_eq_self_of_subset_left hC_sub_U,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs_pos.le _), ← measureReal_def]
  rw [hlim_C] at hC_conv_real
  have hprod := (hRV'.tendsto_div hs_pos).mul hC_conv_real
  rw [← mul_assoc, ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hRV'.eventually_pos, hpos_sx, h_mux_apply hC_meas hC_sub_U]
    with x hx_pos hsx_pos hmux
  rw [hmux]; field_simp [hx_pos.ne', hsx_pos.ne']

/-- Converse characterization of multivariate regular variation with explicit spectral-measure
witness: if $P\{x^{-1} V \in C\} / P\{\|V\| > x\} \to \mu.\mathrm{real}(C)$ as $x \to +\infty$ for
every measurable set $C \subset \mathbb{R}^d$ bounded away from the origin with
$\mu(\partial C) = 0$, where $\mu = \mathrm{mrvLimitMeasure}\,\alpha\,P_\Theta$ for some
$\alpha > 0$ and spherical probability measure $P_\Theta$, then `P.real {ω | x < ‖V ω‖}` is
regularly varying of index `-α` and `P_Θ` itself satisfies the polar test-function limit. -/
theorem exists_spectralMeasure_of_tendsto_limitMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEMeasurable V P)
    {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ]
    (hLim : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet C → (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
      mrvLimitMeasure α P_Θ (frontier C) = 0 →
      Tendsto (fun x ↦ P.real {ω | x⁻¹ • V ω ∈ C} / P.real {ω | x < ‖V ω‖})
        atTop (𝓝 ((mrvLimitMeasure α P_Θ).real C))) :
    Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V ω‖}) (-α) ∧
      ∀ s : ℝ, 0 < s →
        ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
          Tendsto
            (fun x ↦
              (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P) /
                P.real {ω | x < ‖V ω‖})
            atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)) := by
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P_Θ Set.univ ≠ 0)
  let V' := hV.mk V
  have hV'_meas : Measurable V' := hV.measurable_mk
  have hV'_ae : V =ᵐ[P] V' := hV.ae_eq_mk
  have hLim' : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet C → (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
      mrvLimitMeasure α P_Θ (frontier C) = 0 →
      Tendsto (fun x ↦ P.real {ω | x⁻¹ • V' ω ∈ C} / P.real {ω | x < ‖V' ω‖})
        atTop (𝓝 ((mrvLimitMeasure α P_Θ).real C)) := fun C hm hb hc ↦
    (hLim C hm hb hc).congr fun x ↦ by
      rw [measureReal_congr (show {ω | x⁻¹ • V ω ∈ C} =ᵐ[P] {ω | x⁻¹ • V' ω ∈ C} from
          hV'_ae.mono fun ω hω ↦ by simp [hω]),
        measureReal_congr (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖V' ω‖} from
          hV'_ae.mono fun ω hω ↦ by simp [hω])]
  have h_radial_lim : ∀ c : ℝ, 0 < c →
      Tendsto (fun x ↦ P.real {ω | c * x < ‖V' ω‖} / P.real {ω | x < ‖V' ω‖})
        atTop (𝓝 (c ^ (-α))) := by
    intro c hc
    let C : Set (EuclideanSpace ℝ (Fin d)) := {z | c < ‖z‖}
    have hC_open : IsOpen C := isOpen_lt continuous_const continuous_norm
    have hC_front : mrvLimitMeasure α P_Θ (frontier C) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (mrvLimitMeasure_norm_eq_zero α P_Θ c)
      rw [hC_open.frontier_eq] at hz
      exact le_antisymm (not_lt.mp hz.2)
        ((isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
          (fun _ hw ↦ le_of_lt hw) hz.1)
    have ht := hLim' C hC_open.measurableSet ⟨c, hc, fun _ hz ↦ le_of_lt hz⟩ hC_front
    rw [measureReal_def, mrvLimitMeasure_norm_gt hα P_Θ hc,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] at ht
    exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ by
      congr 2; ext ω; simp [C, norm_smul, Real.norm_eq_abs, abs_of_pos hx0,
        lt_inv_mul_iff₀ hx0, mul_comm])
  have h_ev_pos : ∀ᶠ x in atTop, 0 < P.real {ω | x < ‖V' ω‖} := by
    filter_upwards [(h_radial_lim 2 two_pos).eventually
      (lt_mem_nhds (Real.rpow_pos_of_pos two_pos (-α)))] with x hx
    exact lt_of_le_of_ne measureReal_nonneg fun h0 ↦
      lt_irrefl (0 : ℝ) (by rwa [← h0, div_zero] at hx)
  have hRV' : Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V' ω‖}) (-α) :=
    ⟨h_ev_pos, h_radial_lim⟩
  have hRV := hRV'.congr (Eventually.of_forall fun x ↦
    measureReal_congr (show {ω | x < ‖V' ω‖} =ᵐ[P] {ω | x < ‖V ω‖} from
      hV'_ae.mono fun ω hω ↦ by simp [hω]))
  refine ⟨hRV, fun s hs f ↦ ?_⟩
  have hcond_conv : ∀ {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)},
      MeasurableSet A → P_Θ (frontier A) = 0 →
      Tendsto (fun x ↦ (condSphereMeasure P hV'_meas θ₀ s x :
          Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) A) atTop (𝓝 (P_Θ A)) := by
    intro A hA hA_front
    let C := polarSet (Set.Ioi s) A
    have hC_meas : MeasurableSet C := measurableSet_polarSet θ₀ measurableSet_Ioi hA
    have hC_front : mrvLimitMeasure α P_Θ (frontier C) = 0 := by
      have hsub : frontier C ⊆ {z : EuclideanSpace ℝ (Fin d) | ‖z‖ = s} ∪
          polarSet (Set.Ioi s) (frontier A) := by
        rintro z ⟨hz_cl, hz_not⟩
        have hs_le : s ≤ ‖z‖ :=
          (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
            (fun _ (hw : _ ∈ polarSet (Set.Ioi s) A) ↦ le_of_lt hw.1) hz_cl
        rcases eq_or_lt_of_le hs_le with hseq | hslt
        · exact Or.inl hseq.symm
        · have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hs.trans hslt).ne'
          refine Or.inr ⟨hslt, hz_ne, ?_⟩
          have hmem_cl : unitDir θ₀ z ∈ closure (unitDir θ₀ '' C) := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp
              ((continuousOn_unitDir θ₀).continuousAt
                ((isOpen_lt continuous_const continuous_norm).mem_nhds (hs.trans hslt))) ε hε
            obtain ⟨w, hwC, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl δ hδ
            rw [dist_comm] at hw_dist
            exact ⟨unitDir θ₀ w, ⟨w, hwC, rfl⟩,
              by simpa only [dist_comm] using hδ_map (x := w) hw_dist⟩
          have hcl_A : unitDir θ₀ z ∈ closure A := by
            refine closure_mono (fun _ h ↦ ?_) hmem_cl
            rcases h with ⟨w, ⟨_, hw_ne, hwA⟩, rfl⟩
            rwa [show unitDir θ₀ w = ⟨‖w‖⁻¹ • w, _⟩ from
              Subtype.ext (unitDir_of_ne_zero θ₀ hw_ne)]
          have hnot_int : unitDir θ₀ z ∉ interior A := by
            intro hint
            let W₀ : Set (EuclideanSpace ℝ (Fin d)) :=
              {w | s < ‖w‖} ∩ ({w | 0 < ‖w‖} ∩ unitDir θ₀ ⁻¹' interior A)
            have hW₀_open : IsOpen W₀ := isOpen_iff_mem_nhds.mpr fun w ⟨hw1, hw2, hw3⟩ ↦
              Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
                (Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw2)
                  (((continuousOn_unitDir θ₀).continuousAt
                    ((isOpen_lt continuous_const continuous_norm).mem_nhds hw2)).preimage_mem_nhds
                    (isOpen_interior.mem_nhds hw3)))
            have hzW₀ : z ∈ W₀ := ⟨hslt, hs.trans hslt, hint⟩
            have hW₀_sub : W₀ ⊆ C := by
              rintro w ⟨hw_lt, hw_pos, hw_int⟩
              have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
              have hdir_eq : (⟨‖w‖⁻¹ • w, by
                  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
                    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]⟩ :
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = unitDir θ₀ w :=
                Subtype.ext (unitDir_of_ne_zero θ₀ hw_ne).symm
              refine ⟨hw_lt, hw_ne, ?_⟩
              rw [hdir_eq]
              exact interior_subset hw_int
            exact hz_not (interior_maximal hW₀_sub hW₀_open hzW₀)
          have hz_eq : (⟨‖z‖⁻¹ • z, by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]⟩ :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = unitDir θ₀ z :=
            Subtype.ext (unitDir_of_ne_zero θ₀ hz_ne).symm
          rw [hz_eq]
          exact ⟨hcl_A, hnot_int⟩
      exact measure_mono_null hsub (measure_union_null (mrvLimitMeasure_norm_eq_zero α P_Θ s)
        (by rw [mrvLimitMeasure_polarSet α P_Θ (measurableSet_Ioi : MeasurableSet (Set.Ioi s))
          (fun _ h ↦ hs.trans h) isClosed_frontier.measurableSet, hA_front, mul_zero]))
    have ht := hLim' C hC_meas ⟨s, hs, fun _ hw ↦ le_of_lt hw.1⟩ hC_front
    rw [measureReal_def,
      mrvLimitMeasure_polarSet α P_Θ (measurableSet_Ioi : MeasurableSet (Set.Ioi s))
        (fun _ h ↦ hs.trans h) hA,
      radialMeasure_Ioi hα hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _),
      ← measureReal_def] at ht
    have hdiv := ht.div (h_radial_lim s hs) (Real.rpow_pos_of_pos hs (-α)).ne'
    rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs (-α)).ne'] at hdiv
    have hreal_tendsto : Tendsto (fun x ↦ ((condSphereMeasure P hV'_meas θ₀ s x :
        Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).real A)
        atTop (𝓝 (P_Θ.real A)) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), h_ev_pos,
        ((tendsto_id.const_mul_atTop hs :
          Tendsto (fun x : ℝ ↦ s * x) atTop atTop)).eventually h_ev_pos]
        with x hx0 hx_pos hsx_pos
      have hset : {ω | x⁻¹ • V' ω ∈ C} = {ω | s * x < ‖V' ω‖ ∧ unitDir θ₀ (V' ω) ∈ A} := by
        ext ω
        rw [Set.mem_ofPred_eq, preimage_smul_polarSet θ₀ hx0 (fun _ h ↦ hs.trans h) A]
        simp only [Set.mem_Ioi, lt_inv_mul_iff₀ hx0, mul_comm x, Set.mem_ofPred_eq]
      dsimp only [Pi.div_apply]
      rw [hset, condSphereMeasure_apply_real P hV'_meas θ₀ hsx_pos hA]
      field_simp [hx_pos.ne', hsx_pos.ne']
    have hof := ENNReal.tendsto_ofReal hreal_tendsto
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P_Θ A)] at hof
    exact hof.congr' (Eventually.of_forall fun x ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)])
  let P_Θ_prob : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨P_Θ, inferInstance⟩
  have hweak : Tendsto (condSphereMeasure P hV'_meas θ₀ s) atTop (𝓝 P_Θ_prob) :=
    tendsto_of_forall_isOpen_le_liminf'
      (le_liminf_measure_open_of_forall_tendsto_measure hcond_conv)
  have hmul : Tendsto (fun x ↦
      (P.real {ω | s * x < ‖V' ω‖} / P.real {ω | x < ‖V' ω‖}) *
        ∫ θ, f θ ∂(condSphereMeasure P hV'_meas θ₀ s x :
          Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)))
      atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)) :=
    (h_radial_lim s hs).mul
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_ev_pos,
    ((tendsto_id.const_mul_atTop hs :
      Tendsto (fun x : ℝ ↦ s * x) atTop atTop)).eventually h_ev_pos]
    with x hx0 hx_pos hsx_pos
  have hint_eq : ∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂P =
      ∫ ω in {ω | s * x < ‖V' ω‖}, evalOnUnitDirection f (V' ω) ∂P := by
    rw [setIntegral_congr_set
      (show {ω | s * x < ‖V ω‖} =ᵐ[P] {ω | s * x < ‖V' ω‖} from
        hV'_ae.mono fun ω hω ↦ by simp [hω])]
    exact setIntegral_congr_ae (measurableSet_lt measurable_const hV'_meas.norm)
      (hV'_ae.mono fun ω hω _ ↦ by simp [hω])
  rw [hint_eq,
    measureReal_congr (show {ω | x < ‖V ω‖} =ᵐ[P] {ω | x < ‖V' ω‖} from
      hV'_ae.mono fun ω hω ↦ by simp [hω]),
    condSphereMeasure_integral P hV'_meas θ₀ hs hx0 hsx_pos f]
  field_simp [hx_pos.ne', hsx_pos.ne']

/-- Converse characterization of multivariate regular variation: if $P\{x^{-1} V \in C\} /
P\{\|V\| > x\} \to \mu.\mathrm{real}(C)$ as $x \to +\infty$ for every measurable set
$C \subset \mathbb{R}^d$ bounded away from the origin with $\mu(\partial C) = 0$, where
$\mu = \mathrm{mrvLimitMeasure}\,\alpha\,P_\Theta$ for some $\alpha > 0$ and spherical probability
measure $P_\Theta$, then $V$ is multivariate regularly varying with index $\alpha$. -/
theorem isMultivariateRegularlyVarying_of_tendsto_limitMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEMeasurable V P)
    {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ]
    (hLim : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet C → (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
      mrvLimitMeasure α P_Θ (frontier C) = 0 →
      Tendsto (fun x ↦ P.real {ω | x⁻¹ • V ω ∈ C} / P.real {ω | x < ‖V ω‖})
        atTop (𝓝 ((mrvLimitMeasure α P_Θ).real C))) :
    IsMultivariateRegularlyVarying P V α := by
  obtain ⟨hRV, hSpec⟩ := exists_spectralMeasure_of_tendsto_limitMeasure P hV hα P_Θ hLim
  exact ⟨hα, hRV, P_Θ, inferInstance, hSpec⟩

end PolarEquivalence

end Papers.arxiv_2202_00081
