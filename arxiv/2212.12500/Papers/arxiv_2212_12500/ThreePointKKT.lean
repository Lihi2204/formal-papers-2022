module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v1,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2212_12500.Defs
public import Papers.arxiv_2212_12500.SupportReduction

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Variational Problem and KKT Multipliers (`arxiv-2212.12500`)

Compactness of feasible pairs `(m, r, a)` on `[0, 1/2] × ℝ`, existence of a minimizer for the
variational Sawin objective `sawinPhi`, boundary zero-support estimate, and separating-hyperplane
KKT optimality conditions (`kkt_multipliers`) for `UCconj.tex:362-380`, under standard Lean axioms.

## Main declarations

* `HalfI`, `sawinPhi`, `sawinFeasible`, `sawinSimplex`, `sawinF`, `sawinLinObj`: variational
  domain, objective, feasible region, and first-variation kernel.
* `isCompact_sawinFeasible`, `continuous_sawinPhi`, `deltaZero_mem_sawinFeasible`: compact
  existence of minimizers.
* `boundary_zero_support_gap`: handles minimizers with zero mass on `(0, 1/2]`.
* `kkt_multipliers`: separating-hyperplane Lagrange multipliers `(lamR, lamC)` with `0 ≤ lamC`
  and complementary slackness on `mstar.support`, `rstar.support`, and `astar`.

## Source correspondence

* `UCconj.tex:362-380`: compact minimization and first-variation
  KKT conditions.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory Filter Topology NNReal

section VariationalMinimization

/-- Compact half-interval `[0, 1 / 2]` supporting the reduced Sawin distributions. -/
abbrev HalfI : Type := Set.Icc (0 : ℝ) (1 / 2)

/-- Left endpoint `0 : HalfI`. -/
noncomputable def halfZero : HalfI := ⟨0, le_rfl, by norm_num⟩

/-- Dirac probability measure on `HalfI` wrapped as a `FiniteMeasure HalfI`. -/
noncomputable def diracHalf (x : HalfI) : FiniteMeasure HalfI :=
  ⟨Measure.dirac x, by infer_instance⟩

lemma diracHalf_mass (x : HalfI) : (diracHalf x).mass = 1 := by
  apply NNReal.coe_injective
  rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]; simp [diracHalf]

lemma integral_diracHalf (x : HalfI) (f : HalfI → ℝ) :
    ∫ t : HalfI, f t ∂(diracHalf x) = f x := integral_dirac f x

lemma finiteMeasure_mass_add (μ ν : FiniteMeasure HalfI) :
    (μ + ν).mass = μ.mass + ν.mass := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, ← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← ENNReal.coe_toReal,
    FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
    FiniteMeasure.toMeasure_add, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma finiteMeasure_mass_smul (c : ℝ≥0) (μ : FiniteMeasure HalfI) :
    (c • μ).mass = c * μ.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_smul, smul_apply,
    ENNReal.coe_mul, FiniteMeasure.ennreal_mass]; rfl

lemma integrable_continuous_halfI (ν : FiniteMeasure HalfI) {f : HalfI → ℝ}
    (hf : Continuous f) : Integrable f ν :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma integrable_continuous_prod_halfI (ν₁ ν₂ : FiniteMeasure HalfI)
    {f : HalfI × HalfI → ℝ} (hf : Continuous f) :
    Integrable f ((ν₁ : Measure HalfI).prod (ν₂ : Measure HalfI)) :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma continuous_sawinIndepArg_halfI :
    Continuous fun z : HalfI × HalfI ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ)) := by
  have h1 : Continuous fun z : HalfI × HalfI ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun z : HalfI × HalfI ↦ (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  rw [show (fun z : HalfI × HalfI ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ))) =
      fun z ↦ binEntropy₂ ((z.1 : ℝ) + (z.2 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ)) from
    funext fun z ↦ by rw [sawinIndepArg_def]]
  exact binEntropy₂_continuous.comp ((h1.add h2).sub (h1.mul h2))

private lemma continuous_finiteMeasure_double_integral (f : C(HalfI × HalfI, ℝ)) :
    Continuous fun ν : FiniteMeasure HalfI ↦
      ∫ x : HalfI, ∫ y : HalfI, f (x, y) ∂ν ∂ν := by
  let bcf : BoundedContinuousFunction (HalfI × HalfI) ℝ := BoundedContinuousFunction.mkOfCompact f
  have : Nonempty HalfI := ⟨halfZero⟩
  have hrew : ∀ ν : FiniteMeasure HalfI,
      (∫ x : HalfI, ∫ y : HalfI, f (x, y) ∂ν ∂ν) =
        (ν.mass : ℝ) ^ 2 * ∫ z : HalfI × HalfI,
          f z ∂(ν.normalize.prod ν.normalize : ProbabilityMeasure _) := fun ν ↦ by
    have hν : (ν : Measure HalfI) = (ν.mass : ℝ≥0) • (ν.normalize : Measure HalfI) := by
      conv_lhs => rw [FiniteMeasure.self_eq_mass_smul_normalize (μ := ν)]
      rw [FiniteMeasure.toMeasure_smul,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    have hprod : ∫ z : HalfI × HalfI, f z ∂(ν.normalize.prod ν.normalize : ProbabilityMeasure _) =
        ∫ x : HalfI, ∫ y : HalfI, f (x, y) ∂ν.normalize ∂ν.normalize := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact integral_prod f (integrable_continuous_prod_halfI
        ν.normalize.toFiniteMeasure ν.normalize.toFiniteMeasure f.continuous)
    have hinner : ∀ x : HalfI, (∫ y : HalfI, f (x, y) ∂ν) =
        (ν.mass : ℝ) * ∫ y : HalfI, f (x, y) ∂ν.normalize := fun x ↦ by
      rw [hν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    rw [hprod]
    conv_lhs => arg 2; ext x; rw [hinner x]
    rw [hν, integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def, smul_eq_mul]; ring
  simp_rw [hrew, continuous_iff_continuousAt]; intro ν₀
  by_cases h0 : ν₀ = 0
  · subst h0
    have hlim0 : Tendsto (fun ν : FiniteMeasure HalfI ↦ ‖bcf‖ * (ν.mass : ℝ) ^ 2)
        (𝓝 0) (𝓝 0) := by
      have ht : ContinuousAt (fun ν : FiniteMeasure HalfI ↦ ‖bcf‖ * (ν.mass : ℝ) ^ 2) 0 :=
        continuousAt_const.mul
          ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.pow 2)
      have hz : ((0 : FiniteMeasure HalfI).mass : ℝ) = 0 := by
        rw [(FiniteMeasure.mass_zero_iff (0 : FiniteMeasure HalfI)).2 rfl, NNReal.coe_zero]
      simpa [ContinuousAt, hz] using ht.tendsto
    have hnorm : ∀ ν : FiniteMeasure HalfI,
        |(ν.mass : ℝ) ^ 2 * ∫ z : HalfI × HalfI, f z ∂(ν.normalize.prod ν.normalize)| ≤
          ‖bcf‖ * (ν.mass : ℝ) ^ 2 := fun ν ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hint : |∫ z : HalfI × HalfI, f z ∂(ν.normalize.prod ν.normalize)| ≤ ‖bcf‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
          (μ := (ν.normalize.prod ν.normalize : Measure (HalfI × HalfI))) (f := fun z ↦ f z)
          (C := ‖bcf‖) (ae_of_all _ fun z ↦ by
            simpa [bcf, BoundedContinuousFunction.mkOfCompact_apply] using bcf.norm_coe_le_norm z)
      nlinarith [sq_nonneg (ν.mass : ℝ)]
    rw [ContinuousAt, show ((0 : FiniteMeasure HalfI).mass : ℝ) ^ 2 *
        ∫ z : HalfI × HalfI, f z ∂((0 : FiniteMeasure HalfI).normalize.prod
          (0 : FiniteMeasure HalfI).normalize) = 0 by simp]
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim0 (fun _ ↦ abs_nonneg _) hnorm)
  · have hnorm_at : ContinuousAt (fun ν : FiniteMeasure HalfI ↦ ν.normalize) ν₀ :=
      FiniteMeasure.tendsto_normalize_of_tendsto continuous_id.continuousAt h0
    have hmass_at : ContinuousAt (fun ν : FiniteMeasure HalfI ↦ (ν.mass : ℝ) ^ 2) ν₀ :=
      ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2).continuousAt
    exact hmass_at.mul ((ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.comp
      (ProbabilityMeasure.continuous_prod.continuousAt.comp (hnorm_at.prodMk hnorm_at)))

/-- Variational Sawin objective functional evaluated on measure pair `(m, r)` over `HalfI`. -/
noncomputable def sawinPhi (α : ℝ) (m r : FiniteMeasure HalfI) : ℝ :=
  (1 - α) * (∫ x : HalfI, ∫ y : HalfI,
      binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(m + r) ∂(m + r)) +
    α * (∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂m) -
    (∫ x : HalfI, binEntropy₂ (x : ℝ) ∂(m + r))

lemma sawinPhi_def (α : ℝ) (m r : FiniteMeasure HalfI) :
    sawinPhi α m r =
      (1 - α) * (∫ x : HalfI, ∫ y : HalfI,
          binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(m + r) ∂(m + r)) +
        α * (∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂m) -
        (∫ x : HalfI, binEntropy₂ (x : ℝ) ∂(m + r)) := by
  unfold sawinPhi; rfl

/-- Compact set of feasible triples `(m, r, a)` satisfying mass balance and mean at most `c`. -/
def sawinFeasible (c : ℝ) : Set (FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ (p.1.mass : ℝ) = 1 - 2 * p.2.2 ∧ (p.2.1.mass : ℝ) = p.2.2 ∧
    (∫ x : HalfI, (x : ℝ) ∂p.1) + (∫ x : HalfI, (x : ℝ) ∂p.2.1) + p.2.2 ≤ c}

lemma sawinFeasible_def (c : ℝ) :
    sawinFeasible c =
      {p | 0 ≤ p.2.2 ∧ (p.1.mass : ℝ) = 1 - 2 * p.2.2 ∧ (p.2.1.mass : ℝ) = p.2.2 ∧
        (∫ x : HalfI, (x : ℝ) ∂p.1) + (∫ x : HalfI, (x : ℝ) ∂p.2.1) + p.2.2 ≤ c} := by
  unfold sawinFeasible; rfl

/-- Compact simplex enclosing `sawinFeasible c`, enforcing total mass `m.mass + r.mass + a = 1`. -/
def sawinSimplex : Set (FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ (p.1.mass : ℝ) + (p.2.1.mass : ℝ) + p.2.2 = 1}

lemma sawinFeasible_subset_simplex {c : ℝ} : sawinFeasible c ⊆ sawinSimplex :=
  fun ⟨_, _, _⟩ ⟨ha, hm, hr, _⟩ ↦ ⟨ha, by linarith⟩

lemma continuous_sawinPhi (α : ℝ) :
    Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ sawinPhi α p.1 p.2.1 := by
  let f2 : C(HalfI × HalfI, ℝ) := ⟨_, continuous_sawinIndepArg_halfI⟩
  let f1 : C(HalfI, ℝ) := ⟨fun x ↦ minHalfBinEntropy (2 * (x : ℝ)),
    minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  let fh : C(HalfI, ℝ) :=
    ⟨fun x ↦ binEntropy₂ (x : ℝ), binEntropy₂_continuous.comp continuous_subtype_val⟩
  have hsum : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ p.1 + p.2.1 :=
    continuous_fst.add (continuous_fst.comp continuous_snd)
  exact ((continuous_const.mul ((continuous_finiteMeasure_double_integral f2).comp hsum)).add
    (continuous_const.mul ((FiniteMeasure.continuous_integral_continuousMap f1).comp
      continuous_fst))).sub ((FiniteMeasure.continuous_integral_continuousMap fh).comp hsum)

private lemma isCompact_sawinSimplex : IsCompact sawinSimplex := by
  have hbox : IsCompact
      ({m : FiniteMeasure HalfI | m.mass ≤ (1 : ℝ≥0)} ×ˢ
        ({r : FiniteMeasure HalfI | r.mass ≤ (1 : ℝ≥0)} ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (E := HalfI) (1 : ℝ≥0)).prod
      ((isCompact_setOfPred_finiteMeasure_le_of_compactSpace (E := HalfI) (1 : ℝ≥0)).prod
        isCompact_Icc)
  have hsub : sawinSimplex ⊆
      {m : FiniteMeasure HalfI | m.mass ≤ (1 : ℝ≥0)} ×ˢ
        ({r : FiniteMeasure HalfI | r.mass ≤ (1 : ℝ≥0)} ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨m, r, a⟩ ⟨ha, hsum⟩
    have hm0 : (0 : ℝ) ≤ (m.mass : ℝ) := m.mass.coe_nonneg
    have hr0 : (0 : ℝ) ≤ (r.mass : ℝ) := r.mass.coe_nonneg
    exact ⟨by exact_mod_cast (by linarith : (m.mass : ℝ) ≤ 1),
      by exact_mod_cast (by linarith : (r.mass : ℝ) ≤ 1), ha, by linarith⟩
  have ha : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have hm : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ (p.1.mass : ℝ) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst)
  have hr : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ (p.2.1.mass : ℝ) :=
    NNReal.continuous_coe.comp
      (FiniteMeasure.continuous_mass.comp (continuous_fst.comp continuous_snd))
  exact hbox.of_isClosed_subset
    ((isClosed_le continuous_const ha).inter
      (isClosed_eq ((hm.add hr).add ha) continuous_const)) hsub

lemma isCompact_sawinFeasible (c : ℝ) : IsCompact (sawinFeasible c) := by
  let fx : C(HalfI, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
  have ha : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have hm : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ (p.1.mass : ℝ) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst)
  have hr : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ (p.2.1.mass : ℝ) :=
    NNReal.continuous_coe.comp
      (FiniteMeasure.continuous_mass.comp (continuous_fst.comp continuous_snd))
  have hix : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
      ∫ x : HalfI, (x : ℝ) ∂p.1 :=
    (FiniteMeasure.continuous_integral_continuousMap fx).comp continuous_fst
  have hiy : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
      ∫ x : HalfI, (x : ℝ) ∂p.2.1 :=
    (FiniteMeasure.continuous_integral_continuousMap fx).comp (continuous_fst.comp continuous_snd)
  exact isCompact_sawinSimplex.of_isClosed_subset
    ((isClosed_le continuous_const ha).inter
      ((isClosed_eq hm (continuous_const.sub (continuous_const.mul ha))).inter
        ((isClosed_eq hr ha).inter (isClosed_le ((hix.add hiy).add ha) continuous_const))))
    sawinFeasible_subset_simplex

lemma deltaZero_mem_sawinFeasible {c : ℝ} (hc₀ : 0 ≤ c) :
    (diracHalf halfZero, (0 : FiniteMeasure HalfI), (0 : ℝ)) ∈ sawinFeasible c :=
  ⟨le_rfl, by simp [diracHalf_mass], by simp, by rw [integral_diracHalf]; simp [halfZero, hc₀]⟩

/-- First-variation kernel `F_μ(q) = 2(1 - α) E_{p ~ μ}[h(p + q - pq)] - h(q)`. -/
noncomputable def sawinF (α : ℝ) (μ : FiniteMeasure HalfI) (q : ℝ) : ℝ :=
  2 * (1 - α) * (∫ p : HalfI, binEntropy₂ (sawinIndepArg (p : ℝ) q) ∂μ) - binEntropy₂ q

lemma sawinF_def (α : ℝ) (μ : FiniteMeasure HalfI) (q : ℝ) :
    sawinF α μ q =
      2 * (1 - α) * (∫ p : HalfI, binEntropy₂ (sawinIndepArg (p : ℝ) q) ∂μ) - binEntropy₂ q := by
  unfold sawinF; rfl

lemma continuousOn_sawinF (α : ℝ) (μ : FiniteMeasure HalfI) :
    ContinuousOn (sawinF α μ) (Set.Icc 0 1) := by
  have hfun : ∀ (p : HalfI) (q : ℝ),
      binEntropy₂ (sawinIndepArg (p : ℝ) q) = binEntropy₂ ((p : ℝ) + q - (p : ℝ) * q) :=
    fun p q ↦ by rw [sawinIndepArg_def]
  have hint : Continuous fun q : Set.Icc (0 : ℝ) 1 ↦
      ∫ p : HalfI, binEntropy₂ (sawinIndepArg (p : ℝ) (q : ℝ)) ∂μ := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro q
      have hc : Continuous fun p : HalfI ↦ binEntropy₂ ((p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ)) :=
        binEntropy₂_continuous.comp ((continuous_subtype_val.add continuous_const).sub
          (continuous_subtype_val.mul continuous_const))
      simpa only [hfun] using hc.aestronglyMeasurable
    · intro q; refine ae_of_all _ fun p ↦ ?_
      have hm := sawinIndepArg_mem_Icc ⟨p.2.1, p.2.2.trans (by norm_num)⟩ q.2
      rw [Real.norm_eq_abs, abs_of_nonneg (binEntropy₂_nonneg hm.1 hm.2)]
      exact binEntropy₂_le_one _
    · refine ae_of_all _ fun p ↦ ?_
      have hc : Continuous fun q : Set.Icc (0 : ℝ) 1 ↦
          binEntropy₂ ((p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ)) :=
        binEntropy₂_continuous.comp ((continuous_const.add continuous_subtype_val).sub
          (continuous_const.mul continuous_subtype_val))
      simpa only [hfun] using hc
  exact continuousOn_iff_continuous_domRestrict.2
    ((continuous_const.mul hint).sub (binEntropy₂_continuous.comp continuous_subtype_val))

lemma continuous_sawinF_halfI (α : ℝ) (μ : FiniteMeasure HalfI) :
    Continuous fun x : HalfI ↦ sawinF α μ (x : ℝ) :=
  (continuousOn_sawinF α μ).comp_continuous continuous_subtype_val fun x ↦
    ⟨x.2.1, x.2.2.trans (by norm_num)⟩

private noncomputable def sawinLinObj (α : ℝ) (μstar m r : FiniteMeasure HalfI) : ℝ :=
  ∫ x : HalfI, sawinF α μstar (x : ℝ) ∂(m + r) +
    α * ∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂m

private lemma continuous_sawinLinObj (α : ℝ) (μstar : FiniteMeasure HalfI) :
    Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
      sawinLinObj α μstar p.1 p.2.1 := by
  let fF : C(HalfI, ℝ) := ⟨fun x ↦ sawinF α μstar (x : ℝ), continuous_sawinF_halfI α μstar⟩
  let f1 : C(HalfI, ℝ) := ⟨fun x ↦ minHalfBinEntropy (2 * (x : ℝ)),
    minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hsum : Continuous fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦ p.1 + p.2.1 :=
    continuous_fst.add (continuous_fst.comp continuous_snd)
  exact ((FiniteMeasure.continuous_integral_continuousMap fF).comp hsum).add
    (continuous_const.mul
      ((FiniteMeasure.continuous_integral_continuousMap f1).comp continuous_fst))

private lemma integral_add_smul_halfI (m₁ m₂ : FiniteMeasure HalfI) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) {f : HalfI → ℝ} (hf : Continuous f) :
    (∫ x : HalfI, f x ∂(u.toNNReal • m₁ + v.toNNReal • m₂)) =
      u * (∫ x : HalfI, f x ∂m₁) + v * (∫ x : HalfI, f x ∂m₂) := by
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
    integral_add_measure ((integrable_continuous_halfI _ hf).smul_measure_nnreal)
      ((integrable_continuous_halfI _ hf).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hv]

private lemma sawinLinObj_add_smul {α : ℝ} (μstar m₁ r₁ m₂ r₂ : FiniteMeasure HalfI)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sawinLinObj α μstar (u.toNNReal • m₁ + v.toNNReal • m₂)
        (u.toNNReal • r₁ + v.toNNReal • r₂) =
      u * sawinLinObj α μstar m₁ r₁ + v * sawinLinObj α μstar m₂ r₂ := by
  have hM_cont : Continuous fun x : HalfI ↦ minHalfBinEntropy (2 * (x : ℝ)) :=
    minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)
  have hadd_sum : (u.toNNReal • m₁ + v.toNNReal • m₂) + (u.toNNReal • r₁ + v.toNNReal • r₂) =
      u.toNNReal • (m₁ + r₁) + v.toNNReal • (m₂ + r₂) := by
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul]
    rw [smul_add, smul_add]; abel
  dsimp only [sawinLinObj]
  rw [hadd_sum, integral_add_smul_halfI _ _ hu hv (continuous_sawinF_halfI α μstar),
    integral_add_smul_halfI _ _ hu hv hM_cont]; ring

private lemma continuous_sawinIndepRow (ν : FiniteMeasure HalfI) :
    Continuous fun x : HalfI ↦ ∫ y : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂ν := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun x ↦
      (continuous_sawinIndepArg_halfI.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ by
      have hm := sawinIndepArg_mem_Icc
        ⟨x.2.1, x.2.2.trans (by norm_num)⟩ ⟨y.2.1, y.2.2.trans (by norm_num)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (binEntropy₂_nonneg hm.1 hm.2)]
      exact binEntropy₂_le_one _)
    (integrable_const 1)
    (ae_of_all _ fun y ↦ continuous_sawinIndepArg_halfI.comp (Continuous.prodMk_left y))

private lemma double_integral_convex_comb (μ₁ μ₂ : FiniteMeasure HalfI) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let k : HalfI × HalfI → ℝ := fun z ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ))
    let μt : FiniteMeasure HalfI := (1 - t).toNNReal • μ₁ + t.toNNReal • μ₂
    (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μt ∂μt) =
      (1 - t) ^ 2 * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ₁ ∂μ₁) +
      2 * t * (1 - t) * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ₁ ∂μ₂) +
      t ^ 2 * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ₂ ∂μ₂) := by
  intro k μt; have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht₁
  have hinner : ∀ x : HalfI, (∫ y : HalfI, k (x, y) ∂μt) =
      (1 - t) * (∫ y : HalfI, k (x, y) ∂μ₁) + t * (∫ y : HalfI, k (x, y) ∂μ₂) := fun x ↦
    integral_add_smul_halfI μ₁ μ₂ h1t ht₀
      (continuous_sawinIndepArg_halfI.comp (Continuous.prodMk_right x))
  have houter : ∀ ν : FiniteMeasure HalfI, (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂ν ∂μt) =
      (1 - t) * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂ν ∂μ₁) +
        t * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂ν ∂μ₂) := fun ν ↦
    integral_add_smul_halfI μ₁ μ₂ h1t ht₀ (continuous_sawinIndepRow ν)
  have hsym : (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ₂ ∂μ₁) =
      ∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ₁ ∂μ₂ := by
    rw [MeasureTheory.integral_integral_swap (f := fun x y : HalfI ↦ k (x, y))
      (integrable_continuous_prod_halfI μ₁ μ₂ continuous_sawinIndepArg_halfI)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [k]; rw [sawinIndepArg_comm]))
  simp_rw [hinner]
  rw [integral_add ((integrable_continuous_halfI _ (continuous_sawinIndepRow μ₁)).const_mul _)
    ((integrable_continuous_halfI _ (continuous_sawinIndepRow μ₂)).const_mul _),
    integral_const_mul, integral_const_mul, houter μ₁, houter μ₂, hsym]
  ring

private lemma first_variation_sawinPhi {α c : ℝ}
    {mstar rstar : FiniteMeasure HalfI} {astar : ℝ}
    (hstar : (mstar, rstar, astar) ∈ sawinFeasible c)
    (hmin : IsMinOn (fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
      sawinPhi α p.1 p.2.1) (sawinFeasible c) (mstar, rstar, astar))
    {m r : FiniteMeasure HalfI} {a : ℝ} (hmr : (m, r, a) ∈ sawinFeasible c) :
    0 ≤ sawinLinObj α (mstar + rstar) m r - sawinLinObj α (mstar + rstar) mstar rstar := by
  set μstar := mstar + rstar; set μ := m + r
  let k : HalfI × HalfI → ℝ := fun z ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ))
  have hI : ∀ ν : FiniteMeasure HalfI, (∫ x : HalfI, sawinF α μstar (x : ℝ) ∂ν) =
      2 * (1 - α) * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μstar ∂ν) -
        (∫ x : HalfI, binEntropy₂ (x : ℝ) ∂ν) := fun ν ↦ by
    have hrew : (fun x : HalfI ↦ sawinF α μstar (x : ℝ)) = fun x : HalfI ↦
        2 * (1 - α) * (∫ p : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (p : ℝ)) ∂μstar) -
          binEntropy₂ (x : ℝ) := funext fun x ↦ by
      dsimp only [sawinF]; congr 1; congr 1
      exact integral_congr_ae (ae_of_all _ fun p ↦ congrArg binEntropy₂ (sawinIndepArg_comm _ _))
    have hsub : (∫ x : HalfI, sawinF α μstar (x : ℝ) ∂ν) =
        ∫ x : HalfI, (2 * (1 - α) *
          (∫ p : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (p : ℝ)) ∂μstar) -
          binEntropy₂ (x : ℝ)) ∂ν := integral_congr_ae (ae_of_all _ fun x ↦ congrFun hrew x)
    have ha_int : Integrable (fun x : HalfI ↦
        2 * (1 - α) * (∫ p : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (p : ℝ)) ∂μstar)) ν :=
      (integrable_continuous_halfI _ (continuous_sawinIndepRow μstar)).const_mul _
    have hb_int : Integrable (fun x : HalfI ↦ binEntropy₂ (x : ℝ)) ν :=
      integrable_continuous_halfI _ (binEntropy₂_continuous.comp continuous_subtype_val)
    rw [hsub, integral_sub ha_int hb_int, integral_const_mul]
  let Q : ℝ := (1 - α) * ((∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μ ∂μ) -
    2 * (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μstar ∂μ) +
    (∫ x : HalfI, ∫ y : HalfI, k (x, y) ∂μstar ∂μstar))
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q := fun t ht₀ ht₁ ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht₁
    let mt : FiniteMeasure HalfI := (1 - t).toNNReal • mstar + t.toNNReal • m
    let rt : FiniteMeasure HalfI := (1 - t).toNNReal • rstar + t.toNNReal • r
    have hmt_fe : (mt, rt, (1 - t) * astar + t * a) ∈ sawinFeasible c := by
      rcases hstar with ⟨_, hm_s, hr_s, hx_s⟩; rcases hmr with ⟨_, hm_m, hr_m, hx_m⟩
      refine ⟨by nlinarith, ?_, ?_, ?_⟩
      · simp [mt, finiteMeasure_mass_add, finiteMeasure_mass_smul, Real.coe_toNNReal _ h1t,
          Real.coe_toNNReal _ ht₀.le, hm_s, hm_m]; ring
      · simp [rt, finiteMeasure_mass_add, finiteMeasure_mass_smul, Real.coe_toNNReal _ h1t,
          Real.coe_toNNReal _ ht₀.le, hr_s, hr_m]
      · simp only [mt, rt, integral_add_smul_halfI _ _ h1t ht₀.le continuous_subtype_val]
        nlinarith
    have hmt_rt : mt + rt = (1 - t).toNNReal • μstar + t.toNNReal • μ := by
      apply FiniteMeasure.toMeasure_injective
      simp only [mt, rt, μstar, μ, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul]
      rw [smul_add, smul_add]; abel
    have hM_eq := integral_add_smul_halfI mstar m h1t ht₀.le
      (f := fun x ↦ minHalfBinEntropy (2 * (x : ℝ)))
      (minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val))
    have hH_eq := integral_add_smul_halfI μstar μ h1t ht₀.le (f := fun x ↦ binEntropy₂ (x : ℝ))
      (binEntropy₂_continuous.comp continuous_subtype_val)
    have hphi_eq : sawinPhi α mt rt - sawinPhi α mstar rstar =
        t * (sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q) := by
      dsimp only [sawinPhi, sawinLinObj, Q]
      rw [hmt_rt, double_integral_convex_comb μstar μ ht₀.le ht₁, hM_eq, hH_eq, hI μ, hI μstar]
      dsimp only [k]; ring
    exact (mul_nonneg_iff_of_pos_left ht₀).1 (hphi_eq ▸ sub_nonneg.2 (hmin hmt_fe))
  have hlim : Tendsto
      (fun t : ℝ ↦ sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q)
      (𝓝[>] 0) (𝓝 (sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar)) := by
    have hc : Continuous
        (fun t : ℝ ↦ sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h0 : Tendsto
        (fun t : ℝ ↦ sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q)
        (𝓝 (0 : ℝ)) (𝓝 (sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar)) := by
      simpa [zero_mul, add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ sawinLinObj α μstar m r - sawinLinObj α μstar mstar rstar + t * Q := by
    filter_upwards [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (by norm_num : (0 : ℝ) < 1) |>.2
      ⟨1, ⟨by norm_num, le_rfl⟩, subset_rfl⟩] with t ht using hbound t ht.1 ht.2.le
  exact ge_of_tendsto hlim hev

theorem boundary_zero_support_gap {α c : ℝ} (h3 : ThreePointSawinBound α c)
    {mstar rstar : FiniteMeasure HalfI} {astar : ℝ}
    (hstar : (mstar, rstar, astar) ∈ sawinFeasible c)
    (hzero :
      ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) {x : HalfI | 0 < (x : ℝ)} = 0) :
    0 ≤ sawinPhi α mstar rstar := by
  rcases hstar with ⟨ha₀, hm_mass, hr_mass, hx_le⟩
  have hhalf_ae : ∀ ν : FiniteMeasure HalfI,
      (ν : Measure HalfI) ≤ ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) →
      ∀ᵐ x ∂(ν : Measure HalfI), x = halfZero := fun ν hle ↦ by
    have hnull : (ν : Measure HalfI) {x : HalfI | x ≠ halfZero} = 0 := by
      have hsub : {x : HalfI | x ≠ halfZero} ⊆ {x : HalfI | 0 < (x : ℝ)} := fun x hx ↦
        lt_of_le_of_ne x.2.1 (fun h ↦ hx (Subtype.ext h.symm))
      exact le_antisymm ((measure_mono hsub).trans ((hle _).trans hzero.le)) bot_le
    rw [ae_iff]; simpa [not_not] using hnull
  have hint_const : ∀ (ν : FiniteMeasure HalfI),
      (ν : Measure HalfI) ≤ ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) →
      ∀ f : HalfI → ℝ, ∫ x : HalfI, f x ∂ν = (ν.mass : ℝ) * f halfZero := fun ν hν f ↦ by
    have hae : f =ᵐ[(ν : Measure HalfI)] fun _ ↦ f halfZero :=
      (hhalf_ae ν hν).mono fun x hx ↦ by rw [hx]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hm_le :
      (mstar : Measure HalfI) ≤ ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) := by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl
  have hsum_mass : ((mstar + rstar).mass : ℝ) = 1 - astar := by
    rw [finiteMeasure_mass_add, NNReal.coe_add, hm_mass, hr_mass]; ring
  have hdbl : (∫ x : HalfI, ∫ y : HalfI,
      binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(mstar + rstar) ∂(mstar + rstar)) =
      (1 - astar) ^ 2 * binEntropy₂ (sawinIndepArg 0 0) := by
    have hin : ∀ x : HalfI,
        (∫ y : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(mstar + rstar)) =
          (1 - astar) * binEntropy₂ (sawinIndepArg (x : ℝ) 0) := fun x ↦ by
      rw [hint_const (mstar + rstar) le_rfl (fun y ↦ binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ))),
        hsum_mass]; rfl
    simp_rw [hin]
    rw [hint_const (mstar + rstar) le_rfl
      (fun x ↦ (1 - astar) * binEntropy₂ (sawinIndepArg (x : ℝ) 0)), hsum_mass]
    simp [halfZero]
  have hm_int : (∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂mstar) =
      (1 - 2 * astar) * minHalfBinEntropy 0 := by
    rw [hint_const mstar hm_le (fun x ↦ minHalfBinEntropy (2 * (x : ℝ))), hm_mass]
    simp [halfZero]
  have hH_int : (∫ x : HalfI, binEntropy₂ (x : ℝ) ∂(mstar + rstar)) =
      (1 - astar) * binEntropy₂ 0 := by
    rw [hint_const (mstar + rstar) le_rfl (fun x ↦ binEntropy₂ (x : ℝ)), hsum_mass]; rfl
  have ha_le : astar ≤ c := by
    have hm0 : 0 ≤ ∫ x : HalfI, (x : ℝ) ∂mstar := integral_nonneg fun x ↦ x.2.1
    have hr0 : 0 ≤ ∫ x : HalfI, (x : ℝ) ∂rstar := integral_nonneg fun x ↦ x.2.1
    linarith
  have hp1_nn : 0 ≤ 1 - astar := by
    have : (0 : ℝ) ≤ (mstar.mass : ℝ) + (rstar.mass : ℝ) := by positivity
    linarith
  have h3pt := h3 0 0 (1 - astar) 0 astar le_rfl (by norm_num) le_rfl (by norm_num)
    hp1_nn le_rfl ha₀ (by ring) (by linarith)
  rw [threePointSawinGap_def] at h3pt
  dsimp only at h3pt
  dsimp only [sawinPhi]
  rw [hdbl, hm_int, hH_int]
  simp only [mul_zero, zero_mul, add_zero] at h3pt ⊢
  simp [minHalfBinEntropy_def]

theorem kkt_multipliers {α c : ℝ} (hc₀ : 0 < c)
    {mstar rstar : FiniteMeasure HalfI} {astar : ℝ}
    (hstar : (mstar, rstar, astar) ∈ sawinFeasible c)
    (hmin : IsMinOn (fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
      sawinPhi α p.1 p.2.1) (sawinFeasible c) (mstar, rstar, astar)) :
    ∃ (lamR lamC : ℝ), 0 ≤ lamC ∧
      (let μstar := mstar + rstar
       let H0 : ℝ → ℝ := fun q ↦ sawinF α μstar q + lamC * q
       let C0 : ℝ := ∫ x : HalfI, H0 (x : ℝ) ∂μstar +
         α * ∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂mstar -
         lamR * (rstar.mass : ℝ) + (lamR + lamC) * astar
       (∀ x : HalfI, 0 ≤ H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0) ∧
       (∀ x ∈ (mstar : Measure HalfI).support,
         H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0 = 0) ∧
       (∀ x : HalfI, 0 ≤ H0 (x : ℝ) - lamR - C0) ∧
       (∀ x ∈ (rstar : Measure HalfI).support, H0 (x : ℝ) - lamR - C0 = 0) ∧
       0 ≤ lamR + lamC - C0 ∧ (0 < astar → lamR + lamC - C0 = 0)) := by
  set μstar := mstar + rstar
  set Lstar : ℝ := sawinLinObj α μstar mstar rstar
  let toE : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) := fun v ↦
    WithLp.toLp 2 ![v.1, v.2.1, v.2.2]
  have htoE_cont : Continuous toE := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  let psi : (FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ toE ((p.2.1.mass : ℝ) - p.2.2,
      (∫ x : HalfI, (x : ℝ) ∂p.1) + (∫ x : HalfI, (x : ℝ) ∂p.2.1) + p.2.2 - c,
      sawinLinObj α μstar p.1 p.2.1 - Lstar)
  have hpsi_cont : Continuous psi := by
    let fx : C(HalfI, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩
    exact htoE_cont.comp (Continuous.prodMk
      ((NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
        (continuous_fst.comp continuous_snd))).sub (continuous_snd.comp continuous_snd))
      (Continuous.prodMk
        (((((FiniteMeasure.continuous_integral_continuousMap fx).comp continuous_fst).add
          ((FiniteMeasure.continuous_integral_continuousMap fx).comp
            (continuous_fst.comp continuous_snd))).add
          (continuous_snd.comp continuous_snd)).sub continuous_const)
        ((continuous_sawinLinObj α μstar).sub continuous_const)))
  have hS_compact : IsCompact (psi '' sawinSimplex) := isCompact_sawinSimplex.image hpsi_cont
  have hS_conv : Convex ℝ (psi '' sawinSimplex) := by
    rw [convex_iff_forall_pos]
    rintro _ ⟨⟨m₁, r₁, a₁⟩, h₁, rfl⟩ _ ⟨⟨m₂, r₂, a₂⟩, h₂, rfl⟩ u v hu hv huv
    let mt : FiniteMeasure HalfI := u.toNNReal • m₁ + v.toNNReal • m₂
    let rt : FiniteMeasure HalfI := u.toNNReal • r₁ + v.toNNReal • r₂
    let at_ : ℝ := u * a₁ + v * a₂
    have hmt_sim : (mt, rt, at_) ∈ sawinSimplex := by
      refine ⟨by nlinarith [h₁.1, h₂.1], ?_⟩
      simp only [mt, rt, at_, finiteMeasure_mass_add, finiteMeasure_mass_smul, NNReal.coe_add,
        NNReal.coe_mul, Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hv.le]
      have hs1 : (m₁.mass : ℝ) + (r₁.mass : ℝ) + a₁ = 1 := h₁.2
      have hs2 : (m₂.mass : ℝ) + (r₂.mass : ℝ) + a₂ = 1 := h₂.2
      linear_combination u * hs1 + v * hs2 + huv
    refine ⟨(mt, rt, at_), hmt_sim, ?_⟩
    ext i
    have hx1 := integral_add_smul_halfI m₁ m₂ hu.le hv.le continuous_subtype_val
    have hx2 := integral_add_smul_halfI r₁ r₂ hu.le hv.le continuous_subtype_val
    have hl := sawinLinObj_add_smul (α := α) μstar m₁ r₁ m₂ r₂ hu.le hv.le
    fin_cases i
    · change (rt.mass : ℝ) - at_ =
        u * ((r₁.mass : ℝ) - a₁) + v * ((r₂.mass : ℝ) - a₂)
      simp only [rt, at_, finiteMeasure_mass_add, finiteMeasure_mass_smul, NNReal.coe_add,
        NNReal.coe_mul, Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hv.le]; ring
    · change ((∫ x : HalfI, (x : ℝ) ∂mt) + (∫ x : HalfI, (x : ℝ) ∂rt) + at_ - c) =
        u * ((∫ x : HalfI, (x : ℝ) ∂m₁) + (∫ x : HalfI, (x : ℝ) ∂r₁) + a₁ - c) +
        v * ((∫ x : HalfI, (x : ℝ) ∂m₂) + (∫ x : HalfI, (x : ℝ) ∂r₂) + a₂ - c)
      rw [hx1, hx2]; dsimp only [at_]; linear_combination c * huv
    · change sawinLinObj α μstar mt rt - Lstar =
        u * (sawinLinObj α μstar m₁ r₁ - Lstar) + v * (sawinLinObj α μstar m₂ r₂ - Lstar)
      rw [hl]; linear_combination Lstar * huv
  have hsep_n : ∀ n : ℕ, ∃ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧
      ∀ p ∈ sawinSimplex,
        -(1 / ((n : ℝ) + 1)) ≤ z 0 * psi p 0 + z 1 * psi p 1 + z 2 * psi p 2 := fun n ↦ by
    let Kn : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v | v 0 = 0 ∧ v 1 ≤ 0 ∧ v 2 ≤ -(1 / ((n : ℝ) + 1))}
    have hKn_conv : Convex ℝ Kn := fun x hx y hy u v hu hv huv ↦
      ⟨by simp [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1], by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hx2 := hx.2.2; have hy2 := hy.2.2
        have h1 : u * x 2 ≤ u * (-(1 / ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hx2 hu
        have h2 : v * y 2 ≤ v * (-(1 / ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hy2 hv
        linarith [show (u + v) * (-(1 / ((n : ℝ) + 1))) = -(1 / ((n : ℝ) + 1)) by
          rw [huv, one_mul]]⟩
    have hKn_closed : IsClosed Kn :=
      (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const))
    have hdisj : Disjoint (psi '' sawinSimplex) Kn := by
      rw [Set.disjoint_left]
      rintro v ⟨⟨m, r, a⟩, hsim, rfl⟩ ⟨hv0, hv1, hv2⟩
      simp only [psi, toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one,
        Function.comp_apply] at hv0 hv1 hv2
      have hfeas : (m, r, a) ∈ sawinFeasible c :=
        ⟨hsim.1, by linarith [hsim.2], by linarith, by linarith⟩
      have hfv := first_variation_sawinPhi hstar hmin hfeas
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨f, _, _, hfs, huv, hfK⟩ :=
      geometric_hahn_banach_compact_closed hS_conv hS_compact hKn_conv hKn_closed hdisj
    let g : EuclideanSpace ℝ (Fin 3) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
    have hg_apply : ∀ w, inner ℝ g w = f w := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hg_lt : ∀ p ∈ sawinSimplex, ∀ w ∈ Kn, inner ℝ g (psi p) < inner ℝ g w :=
      fun p hp w hw ↦ by
        rw [hg_apply, hg_apply]; exact (hfs _ ⟨p, hp, rfl⟩).trans (huv.trans (hfK _ hw))
    have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin 3),
        inner ℝ g v = g 0 * v 0 + g 1 * v 1 + g 2 * v 2 := fun v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    set Estar : ℝ :=
      (∫ x : HalfI, (x : ℝ) ∂mstar) + (∫ x : HalfI, (x : ℝ) ∂rstar) + astar
    have hEstar_le : Estar - c ≤ 0 := sub_nonpos.2 hstar.2.2.2
    have hpsi_star : psi (mstar, rstar, astar) = toE (0, Estar - c, 0) := by
      ext i; fin_cases i
      · simp [psi, toE, hstar.2.2.1]
      · simp [psi, toE, Estar]
      · simp [psi, toE, Lstar]
    have hstar_sim : (mstar, rstar, astar) ∈ sawinSimplex := sawinFeasible_subset_simplex hstar
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hw_star_mem : toE (0, Estar - c, -(1 / ((n : ℝ) + 1))) ∈ Kn := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [toE, hEstar_le]
    have hg2 : g 2 < 0 := by
      have hlt := hg_lt (mstar, rstar, astar) hstar_sim
        (toE (0, Estar - c, -(1 / ((n : ℝ) + 1)))) hw_star_mem
      rw [hpsi_star, hinner_eq, hinner_eq] at hlt
      simp only [toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
        mul_zero, zero_add, add_zero] at hlt
      have hmul : g 2 * (1 / ((n : ℝ) + 1)) < 0 := by linarith
      exact neg_of_mul_neg_left (by linarith) hn_pos.le
    have hg1 : g 1 ≤ 0 := by
      by_contra hg1_pos
      push Not at hg1_pos
      set R : ℝ := (-(g 2 / ((n : ℝ) + 1)) + 1) / g 1
      have hR_pos : 0 < R := div_pos
        (by linarith [div_neg_of_neg_of_pos hg2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]) hg1_pos
      have hwR_mem : toE (0, Estar - c - R, -(1 / ((n : ℝ) + 1))) ∈ Kn := by
        refine ⟨?_, ?_, ?_⟩ <;> simp [toE]; linarith
      have hlt := hg_lt (mstar, rstar, astar) hstar_sim
        (toE (0, Estar - c - R, -(1 / ((n : ℝ) + 1)))) hwR_mem
      rw [hpsi_star, hinner_eq, hinner_eq] at hlt
      simp only [toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
        mul_zero, zero_add, add_zero] at hlt
      have hprod : g 1 * R = -(g 2 / ((n : ℝ) + 1)) + 1 := mul_div_cancel₀ _ hg1_pos.ne'
      have hdiv : g 2 * -(1 / ((n : ℝ) + 1)) = -(g 2 / ((n : ℝ) + 1)) := by ring
      linarith
    have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg2
    have hgnorm : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
    let z : EuclideanSpace ℝ (Fin 3) := (-(‖g‖⁻¹)) • g
    have hz_norm : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hgnorm,
        inv_mul_cancel₀ hgnorm.ne']
    have hz1 : 0 ≤ z 1 := by
      change 0 ≤ -(‖g‖⁻¹) * g 1
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 hgnorm.le)) hg1
    have hz2 : 0 ≤ z 2 := by
      change 0 ≤ -(‖g‖⁻¹) * g 2
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 hgnorm.le)) hg2.le
    refine ⟨z, hz_norm, hz1, hz2, fun p hp ↦ ?_⟩
    have hw0_mem : toE (0, 0, -(1 / ((n : ℝ) + 1))) ∈ Kn := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [toE]
    have hlt := hg_lt p hp (toE (0, 0, -(1 / ((n : ℝ) + 1)))) hw0_mem
    rw [hinner_eq, hinner_eq] at hlt
    simp only [toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
      mul_zero, zero_add, add_zero] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.2 hgnorm)
    have hzg : ∀ i, z i = -(‖g‖⁻¹) * g i := fun _ ↦ rfl
    have hcomb : ‖g‖⁻¹ * (g 0 * psi p 0 + g 1 * psi p 1 + g 2 * psi p 2) =
        -(z 0 * psi p 0 + z 1 * psi p 1 + z 2 * psi p 2) := by
      rw [hzg 0, hzg 1, hzg 2]; ring
    have hcomb2 : ‖g‖⁻¹ * (g 2 * -(1 / ((n : ℝ) + 1))) = -(z 2 * -(1 / ((n : ℝ) + 1))) := by
      rw [hzg 2]; ring
    rw [hcomb, hcomb2] at hmul
    have hz2_le : z 2 ≤ 1 := by
      have hle : ‖z 2‖ ≤ ‖z‖ := PiLp.norm_apply_le z 2
      rw [hz_norm, Real.norm_eq_abs, abs_of_nonneg hz2] at hle
      exact hle
    have hneg_le : -(1 / ((n : ℝ) + 1)) ≤ z 2 * -(1 / ((n : ℝ) + 1)) := by
      nlinarith [hn_pos]
    linarith
  let F : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦
    {z | ‖z‖ = 1 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ ∀ p ∈ sawinSimplex,
      -(1 / ((n : ℝ) + 1)) ≤ z 0 * psi p 0 + z 1 * psi p 1 + z 2 * psi p 2}
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n z hz ↦ by
    refine ⟨hz.1, hz.2.1, hz.2.2.1, fun p hp ↦ ?_⟩
    have hle : -(1 / ((n : ℝ) + 1)) ≤ -(1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      linarith [one_div_le_one_div_of_le hn1 hn2]
    exact hle.trans (hz.2.2.2 p hp)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ hsep_n n
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin 3) | ‖z‖ = 1} :=
      isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z 1} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
    have h3 : IsClosed {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z 2} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)
    have h4 : IsClosed (⋂ p : sawinSimplex,
        {z : EuclideanSpace ℝ (Fin 3) |
          -(1 / ((n : ℝ) + 1)) ≤ z 0 * psi p.1 0 + z 1 * psi p.1 1 + z 2 * psi p.1 2}) :=
      isClosed_iInter fun p ↦ isClosed_le continuous_const
        ((((PiLp.continuous_apply 2 _ 0).mul continuous_const).add
          ((PiLp.continuous_apply 2 _ 1).mul continuous_const)).add
          ((PiLp.continuous_apply 2 _ 2).mul continuous_const))
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext z; simp [F]
  have hF0_compact : IsCompact (F 0) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset (hF_closed 0)
      fun z hz ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hz.1
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hF_anti hF_ne hF0_compact
      hF_closed
  have hz0 := Set.mem_iInter.1 hz 0
  have hz_norm : ‖z‖ = 1 := hz0.1
  have hz1 : 0 ≤ z 1 := hz0.2.1
  have hz2_nn : 0 ≤ z 2 := hz0.2.2.1
  have hz_ineq : ∀ p ∈ sawinSimplex, 0 ≤ z 0 * psi p 0 + z 1 * psi p 1 + z 2 * psi p 2 :=
    fun p hp ↦ by
      by_contra hlt
      push Not at hlt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (neg_pos.2 hlt)
      have hN' : -(1 / ((N : ℝ) + 1)) ≤ z 0 * psi p 0 + z 1 * psi p 1 + z 2 * psi p 2 :=
        (Set.mem_iInter.1 hz N).2.2.2 p hp
      linarith
  have hm0 : ((0 : FiniteMeasure HalfI).mass : ℝ) = 0 := by simp
  have hi0 : ∫ x : HalfI, (x : ℝ) ∂(0 : FiniteMeasure HalfI) = 0 := by simp
  have hz2_pos : 0 < z 2 := by
    refine lt_of_le_of_ne hz2_nn (fun hz2_eq ↦ ?_)
    have hp1 : (diracHalf halfZero, (0 : FiniteMeasure HalfI), (0 : ℝ)) ∈ sawinSimplex :=
      ⟨le_rfl, by simp [diracHalf_mass]⟩
    have hp2 : ((0 : FiniteMeasure HalfI), diracHalf halfZero, (0 : ℝ)) ∈ sawinSimplex :=
      ⟨le_rfl, by simp [diracHalf_mass]⟩
    have hp3 : ((0 : FiniteMeasure HalfI), (0 : FiniteMeasure HalfI), (1 : ℝ)) ∈ sawinSimplex :=
      ⟨by norm_num, by simp⟩
    have hhalfZ : (halfZero : ℝ) = 0 := rfl
    have h1 : 0 ≤ z 1 * (-c) := by
      have h := hz_ineq _ hp1
      simp only [psi, toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply] at h
      rw [← hz2_eq, hm0, hi0, integral_diracHalf, hhalfZ] at h
      linarith
    have h2 : 0 ≤ z 0 + z 1 * (-c) := by
      have h := hz_ineq _ hp2
      simp only [psi, toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply] at h
      rw [← hz2_eq, diracHalf_mass, NNReal.coe_one, hi0, integral_diracHalf, hhalfZ] at h
      linarith
    have h3 : 0 ≤ -z 0 + z 1 * (1 - c) := by
      have h := hz_ineq _ hp3
      simp only [psi, toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply] at h
      rw [← hz2_eq, hm0, hi0] at h
      linarith
    have hz1_zero : z 1 = 0 := le_antisymm (by nlinarith [hc₀]) hz1
    rw [hz1_zero, zero_mul, add_zero] at h2 h3
    have hz0_zero : z 0 = 0 := by linarith
    have hz_zero : z = 0 := by
      ext i; fin_cases i <;> simp [hz0_zero, hz1_zero, hz2_eq.symm]
    rw [hz_zero, norm_zero] at hz_norm
    norm_num at hz_norm
  set lamR : ℝ := -(z 0 / z 2)
  set lamC : ℝ := z 1 / z 2
  have hlamC : 0 ≤ lamC := div_nonneg hz1 hz2_pos.le
  have hdiv_ineq : ∀ (m r : FiniteMeasure HalfI) (a : ℝ), (m, r, a) ∈ sawinSimplex →
      0 ≤ -lamR * ((r.mass : ℝ) - a) +
        lamC * ((∫ x : HalfI, (x : ℝ) ∂m) + (∫ x : HalfI, (x : ℝ) ∂r) + a - c) +
        (sawinLinObj α μstar m r - Lstar) := fun m r a hp ↦ by
    have h := div_nonneg (hz_ineq (m, r, a) hp) hz2_pos.le
    simp only [psi, toE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply] at h
    have heq : (z 0 * ((r.mass : ℝ) - a) +
          z 1 * ((∫ x : HalfI, (x : ℝ) ∂m) + (∫ x : HalfI, (x : ℝ) ∂r) + a - c) +
          z 2 * (sawinLinObj α μstar m r - Lstar)) / z 2 =
        -lamR * ((r.mass : ℝ) - a) +
          lamC * ((∫ x : HalfI, (x : ℝ) ∂m) + (∫ x : HalfI, (x : ℝ) ∂r) + a - c) +
          (sawinLinObj α μstar m r - Lstar) := by
      dsimp [lamR, lamC]; field_simp [hz2_pos.ne']
    rwa [← heq]
  set Estar : ℝ := (∫ x : HalfI, (x : ℝ) ∂mstar) + (∫ x : HalfI, (x : ℝ) ∂rstar) + astar
  have hslack : lamC * (Estar - c) = 0 := by
    have h := hdiv_ineq mstar rstar astar (sawinFeasible_subset_simplex hstar)
    rw [hstar.2.2.1, sub_self, mul_zero, zero_add] at h
    have hL : sawinLinObj α μstar mstar rstar - Lstar = 0 := sub_self Lstar
    rw [hL, add_zero] at h
    exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos hlamC (sub_nonpos.2 hstar.2.2.2)) h
  let H0 : ℝ → ℝ := fun q ↦ sawinF α μstar q + lamC * q
  let C0 : ℝ := ∫ x : HalfI, H0 (x : ℝ) ∂μstar +
    α * ∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂mstar -
    lamR * (rstar.mass : ℝ) + (lamR + lamC) * astar
  have hH0_cont : Continuous fun x : HalfI ↦ H0 (x : ℝ) :=
    (continuous_sawinF_halfI α μstar).add (continuous_const.mul continuous_subtype_val)
  have hC0_eq : C0 = Lstar + lamC * Estar := by
    dsimp only [C0, H0, Lstar, sawinLinObj, Estar]
    rw [integral_add (integrable_continuous_halfI _ (continuous_sawinF_halfI α μstar))
      ((integrable_continuous_halfI _ continuous_subtype_val).const_mul lamC), integral_const_mul,
      FiniteMeasure.toMeasure_add,
      integral_add_measure (integrable_continuous_halfI _ continuous_subtype_val)
        (integrable_continuous_halfI _ continuous_subtype_val),
      hstar.2.2.1]
    ring
  have hlin_ge : ∀ (m r : FiniteMeasure HalfI) (a : ℝ), (m, r, a) ∈ sawinSimplex →
      0 ≤ -lamR * ((r.mass : ℝ) - a) +
        lamC * ((∫ x : HalfI, (x : ℝ) ∂m) + (∫ x : HalfI, (x : ℝ) ∂r) + a) +
        sawinLinObj α μstar m r - C0 := fun m r a hp ↦ by
    have h := hdiv_ineq m r a hp
    rw [hC0_eq]
    linarith [hslack]
  have hm_ge : ∀ x : HalfI, 0 ≤ H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0 :=
    fun x ↦ by
      have hp : (diracHalf x, (0 : FiniteMeasure HalfI), (0 : ℝ)) ∈ sawinSimplex :=
        ⟨le_rfl, by simp [diracHalf_mass]⟩
      have h := hlin_ge _ _ _ hp
      simp only [sawinLinObj, add_zero, FiniteMeasure.toMeasure_zero, integral_zero_measure,
        integral_diracHalf, H0] at h ⊢
      rw [hm0] at h
      linarith
  have hr_ge : ∀ x : HalfI, 0 ≤ H0 (x : ℝ) - lamR - C0 := fun x ↦ by
    have hp : ((0 : FiniteMeasure HalfI), diracHalf x, (0 : ℝ)) ∈ sawinSimplex :=
      ⟨le_rfl, by simp [diracHalf_mass]⟩
    have h := hlin_ge _ _ _ hp
    simp only [sawinLinObj, zero_add, FiniteMeasure.toMeasure_zero, diracHalf_mass,
      NNReal.coe_one, sub_zero, mul_one, integral_zero_measure, integral_diracHalf, H0] at h ⊢
    linarith
  have ha_ge : 0 ≤ lamR + lamC - C0 := by
    have hp : ((0 : FiniteMeasure HalfI), (0 : FiniteMeasure HalfI), (1 : ℝ)) ∈ sawinSimplex :=
      ⟨by norm_num, by simp⟩
    have h := hlin_ge _ _ _ hp
    simp only [sawinLinObj, add_zero, FiniteMeasure.toMeasure_zero, integral_zero_measure] at h
    rw [hm0] at h
    linarith
  have hm_int_ge :
      0 ≤ ∫ x : HalfI, (H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0) ∂mstar :=
    integral_nonneg hm_ge
  have hr_int_ge : 0 ≤ ∫ x : HalfI, (H0 (x : ℝ) - lamR - C0) ∂rstar :=
    integral_nonneg hr_ge
  have ha_term_ge : 0 ≤ astar * (lamR + lamC - C0) := mul_nonneg hstar.1 ha_ge
  have hsum_zero :
      (∫ x : HalfI, (H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0) ∂mstar) +
        (∫ x : HalfI, (H0 (x : ℝ) - lamR - C0) ∂rstar) + astar * (lamR + lamC - C0) = 0 := by
    have hM_cont : Continuous fun x : HalfI ↦ minHalfBinEntropy (2 * (x : ℝ)) :=
      minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)
    have ihH0 : Integrable (fun x : HalfI ↦ H0 (x : ℝ)) mstar :=
      integrable_continuous_halfI _ hH0_cont
    have ihM : Integrable (fun x : HalfI ↦ minHalfBinEntropy (2 * (x : ℝ))) mstar :=
      integrable_continuous_halfI _ hM_cont
    have ih1 : Integrable (fun x : HalfI ↦
        H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ))) mstar :=
      ihH0.add (ihM.const_mul α)
    have ihH0r : Integrable (fun x : HalfI ↦ H0 (x : ℝ)) rstar :=
      integrable_continuous_halfI _ hH0_cont
    have ih2 : Integrable (fun x : HalfI ↦ H0 (x : ℝ) - lamR) rstar :=
      ihH0r.sub (integrable_const lamR)
    have hint1 : (∫ x : HalfI, (H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0) ∂mstar) =
        (∫ x : HalfI, H0 (x : ℝ) ∂mstar) +
          α * (∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂mstar) - C0 * (mstar.mass : ℝ) := by
      rw [integral_sub ih1 (integrable_const C0), integral_add ihH0 (ihM.const_mul α),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
        ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, mul_comm C0]
    have hint2 : (∫ x : HalfI, (H0 (x : ℝ) - lamR - C0) ∂rstar) =
        (∫ x : HalfI, H0 (x : ℝ) ∂rstar) - (lamR + C0) * (rstar.mass : ℝ) := by
      rw [integral_sub ih2 (integrable_const C0), integral_sub ihH0r (integrable_const lamR),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
        ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
      ring
    have hadd_int : (∫ x : HalfI, H0 (x : ℝ) ∂mstar) + (∫ x : HalfI, H0 (x : ℝ) ∂rstar) =
        ∫ x : HalfI, H0 (x : ℝ) ∂μstar := by
      dsimp only [μstar]; rw [FiniteMeasure.toMeasure_add]
      exact (integral_add_measure ihH0 ihH0r).symm
    have hmass_tot : (mstar.mass : ℝ) + (rstar.mass : ℝ) + astar = 1 := by
      rw [hstar.2.1, hstar.2.2.1]; ring
    dsimp only [C0]
    linear_combination hint1 + hint2 + hadd_int - C0 * hmass_tot
  have hm_int_zero :
      (∫ x : HalfI, (H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0) ∂mstar) = 0 := by
    linarith
  have hr_int_zero : (∫ x : HalfI, (H0 (x : ℝ) - lamR - C0) ∂rstar) = 0 := by linarith
  have ha_term_zero : astar * (lamR + lamC - C0) = 0 := by linarith
  have hvanish_supp : ∀ (ν : FiniteMeasure HalfI) {φ : HalfI → ℝ}, Continuous φ →
      (∀ x, 0 ≤ φ x) → (∫ x : HalfI, φ x ∂ν) = 0 →
      ∀ x ∈ (ν : Measure HalfI).support, φ x = 0 := fun ν φ hφc hφ0 hint x hx ↦ by
    by_contra hne
    have hpos : 0 < φ x := lt_of_le_of_ne (hφ0 x) (Ne.symm hne)
    have hlt : ∀ᶠ y in 𝓝 x, φ x / 2 < φ y :=
      hφc.continuousAt.eventually (lt_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ0, hδ⟩ := hlt
    have hball_pos : 0 < (ν : Measure HalfI) (Metric.ball x δ) :=
      (Measure.mem_support_iff_forall x).1 hx (Metric.ball x δ) (Metric.ball_mem_nhds x hδ0)
    have hint_ge :
        (φ x / 2) * ((ν : Measure HalfI).real (Metric.ball x δ)) ≤ ∫ y : HalfI, φ y ∂ν := by
      calc (φ x / 2) * ((ν : Measure HalfI).real (Metric.ball x δ))
          = ∫ _y in Metric.ball x δ, (φ x / 2) ∂ν := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball x δ, φ y ∂ν :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              (integrable_continuous_halfI _ hφc).integrableOn measurableSet_ball
              fun y hy ↦ (hδ hy).le
        _ ≤ ∫ y : HalfI, φ y ∂ν :=
            setIntegral_le_integral (integrable_continuous_halfI _ hφc) (ae_of_all _ hφ0)
    have hreal_pos : 0 < (ν : Measure HalfI).real (Metric.ball x δ) :=
      ENNReal.toReal_pos hball_pos.ne' (measure_ne_top _ _)
    have hmul_pos : 0 < (φ x / 2) * (ν : Measure HalfI).real (Metric.ball x δ) :=
      mul_pos (by linarith) hreal_pos
    linarith
  have hm_supp : ∀ x ∈ (mstar : Measure HalfI).support,
      H0 (x : ℝ) + α * minHalfBinEntropy (2 * (x : ℝ)) - C0 = 0 :=
    hvanish_supp mstar ((hH0_cont.add (continuous_const.mul
      (minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)))).sub
      continuous_const) hm_ge hm_int_zero
  have hr_supp : ∀ x ∈ (rstar : Measure HalfI).support, H0 (x : ℝ) - lamR - C0 = 0 :=
    hvanish_supp rstar ((hH0_cont.sub continuous_const).sub continuous_const) hr_ge hr_int_zero
  refine ⟨lamR, lamC, hlamC, ?_⟩
  exact ⟨hm_ge, hm_supp, hr_ge, hr_supp, ha_ge, fun ha_pos ↦
    (mul_eq_zero.1 ha_term_zero).resolve_left ha_pos.ne'⟩

end VariationalMinimization

end Papers.arxiv_2212_12500
