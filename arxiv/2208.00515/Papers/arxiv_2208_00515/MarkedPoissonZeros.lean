module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kondratiev, "Random zeros entire
   functions", arXiv:2208.00515, https://arxiv.org/abs/2208.00515. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Data.PNat.Basic

import Papers.arxiv_2208_00515.ElementaryFactors
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Marked Poisson Zeros and Entire Canonical Products

This module formalizes Section 3 (Theorem 3.1) of Yuri Kondratiev, *Random zeros entire functions*
(`arXiv:2208.00515`), under standard Lean axioms, using `ℕ+` (`PNat`) as the positive-integer
multiplicity mark space matching `main.tex:371–399`.

## Main declarations

- `Papers.arxiv_2208_00515.IsMarkedConfig`, `Papers.arxiv_2208_00515.MarkedConfig`:
  the marked configuration space `Γ(ℂ, ℕ+) ⊂ Γ(ℂ × ℕ+)` with base projection
  `MarkedConfig.basePts` and mark extraction `MarkedConfig.mark`.
- `Papers.arxiv_2208_00515.isMarkedConfig_iff_pushforward`,
  `Papers.arxiv_2208_00515.measurableSet_isMarkedConfig`,
  `Papers.arxiv_2208_00515.poissonConfigMeasure_prod_isMarkedConfig_eq_one`:
  measurability and full-measure property of `Γ(ℂ, ℕ+)` under `π_{m ⊗ λ}`.
- `Papers.arxiv_2208_00515.markedPoissonMeasure`,
  `Papers.arxiv_2208_00515.map_val_markedPoissonMeasure`,
  `Papers.arxiv_2208_00515.isProbabilityMeasure_markedPoissonMeasure`:
  the restricted marked Poisson measure `π_m^λ` on `Γ(ℂ, ℕ+)`.
- `Papers.arxiv_2208_00515.markedDivisor`,
  `Papers.arxiv_2208_00515.isCanonicalDivisor_markedDivisor`,
  `Papers.arxiv_2208_00515.markedPoissonWeierstrassProduct`,
  `Papers.arxiv_2208_00515.markedPoissonWeierstrassProduct_eq_tprod`:
  the marked Weierstrass canonical product `Π_p(z, γ̂)`.
- `Papers.arxiv_2208_00515.lintegral_natCast_eq_tsum`,
  `Papers.arxiv_2208_00515.lintegral_natCast_lt_top_iff_integrable`,
  `Papers.arxiv_2208_00515.lintegral_marked_tail_log_le`:
  finite first-moment equivalences and the Campbell expectation bound for the logarithmic tail.
- `Papers.arxiv_2208_00515.theorem_marked_poisson_zeros_entire`:
  Theorem 3.1 establishing almost-sure entireness, multipliability, locally uniform convergence,
  exact random zero multiplicities, and uniform logarithmic tail convergence for `p ≥ 2`.
- `Papers.arxiv_2208_00515.exists_marked_poisson_witness`:
  non-vacuity witness for the standing hypotheses and marked configurations.
-/

public section

namespace Papers.arxiv_2208_00515

open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-- Discrete (`⊤`) measurable space on the mark space `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-! ### Private measure-theoretic helpers on `ℂ × ℕ+` -/

private lemma isLocallyFiniteMeasure_volume_prod (μMark : Measure ℕ+)
    [IsProbabilityMeasure μMark] :
    IsLocallyFiniteMeasure ((volume : Measure ℂ).prod μMark) := by
  refine ⟨fun p ↦ ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, ?_⟩⟩
  have hsub : Metric.ball p 1 ⊆ Metric.ball p.1 1 ×ˢ (univ : Set ℕ+) := by
    rintro ⟨x, n⟩ hxn
    refine ⟨?_, trivial⟩
    have hdist : dist x p.1 ≤ dist (x, n) p := le_max_left _ _
    exact lt_of_le_of_lt hdist (Metric.mem_ball.mp hxn)
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact measure_ball_lt_top

private lemma nullSingletonClass_volume_prod (μMark : Measure ℕ+) :
    NullSingletonClass ((volume : Measure ℂ).prod μMark) := by
  refine ⟨fun p ↦ ?_⟩
  have hsing : ({p} : Set (ℂ × ℕ+)) = {p.1} ×ˢ {p.2} := by
    ext ⟨x, n⟩
    simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod, measure_singleton, zero_mul]

private lemma measurable_map_fst :
    Measurable (fun μ : Measure (ℂ × ℕ+) ↦ μ.map Prod.fst) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun μ : Measure (ℂ × ℕ+) ↦ (μ.map Prod.fst) s) =
      fun μ : Measure (ℂ × ℕ+) ↦ μ (Prod.fst ⁻¹' s) := by
    ext μ
    exact Measure.map_apply measurable_fst hs
  rw [heq]
  exact Measure.measurable_coe (measurable_fst hs)

private lemma polar_tail_lintegral_lt_top {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (Metric.closedBall (0 : ℂ) r)ᶜ,
      ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂(volume : Measure ℂ) < ⊤ := by
  let f : ℂ → ℝ≥0∞ :=
    ((Metric.closedBall (0 : ℂ) r)ᶜ).indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))))
  have hmeas_set : MeasurableSet ((Metric.closedBall (0 : ℂ) r)ᶜ) :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [← lintegral_indicator hmeas_set]
  change ∫⁻ x, f x ∂(volume : Measure ℂ) < ⊤
  rw [← Complex.lintegral_comp_polarCoord_symm f]
  have hcongr :
      ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • f (Complex.polarCoord.symm q) ∂volume =
      ∫⁻ q in Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (q.1 ^ (-(p : ℝ))) ∂volume := by
    have hsub : Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
      exact ⟨hr.trans hρ, hθ⟩
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ polarCoord.target
    · have hq1_pos : 0 < q.1 := hq.1
      have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hq1_pos]
      by_cases hqr : r < q.1
      · have hq' : q ∈ Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hqr, hq.2⟩
        have hmem : Complex.polarCoord.symm q ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
          exact hqr
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq', smul_eq_mul]
        dsimp only [f]
        rw [Set.indicator_of_mem hmem, hnorm, ← ENNReal.ofReal_mul hq1_pos.le]
        congr 1
        calc
          q.1 * q.1 ^ (-(p + 1 : ℝ))
            = q.1 ^ (1 : ℝ) * q.1 ^ (-(p + 1 : ℝ)) := by rw [Real.rpow_one]
          _ = q.1 ^ ((1 : ℝ) + -(p + 1 : ℝ)) := (Real.rpow_add hq1_pos _ _).symm
          _ = q.1 ^ (-(p : ℝ)) := by congr 1; ring
      · have hq' : q ∉ Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hqr h.1
        have hmem : Complex.polarCoord.symm q ∉ (Metric.closedBall (0 : ℂ) r)ᶜ := by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_not]
          exact not_lt.mp hqr
        rw [Set.indicator_of_mem hq, Set.indicator_of_notMem hq', smul_eq_mul]
        dsimp only [f]
        rw [Set.indicator_of_notMem hmem, mul_zero]
    · have hq' : q ∉ Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hq (hsub h)
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
  rw [hcongr]
  have hprod :
      ∫⁻ q in Set.Ioi r ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (q.1 ^ (-(p : ℝ))) ∂(volume : Measure (ℝ × ℝ)) =
      (∫⁻ ρ in Set.Ioi r, ENNReal.ofReal (ρ ^ (-(p : ℝ))) ∂volume) *
        (volume : Measure ℝ) (Set.Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (-(p : ℝ)))) := by
      fun_prop
    rw [show (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-(p : ℝ)))) =
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-(p : ℝ))) * 1) by simp]
    rw [lintegral_prod_mul hmeas.aemeasurable aemeasurable_const]
    simp
  rw [hprod]
  refine ENNReal.mul_lt_top ?_ ?_
  · have hlt : -(p : ℝ) < -1 := by
      have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hint : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (-(p : ℝ))) (Set.Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt hlt hr
    have hfin := hint.2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ_pos : 0 < ρ := hr.trans hρ
    have hnonneg : 0 ≤ ρ ^ (-(p : ℝ)) := Real.rpow_nonneg hρ_pos.le _
    rw [Real.eNorm_eq_ofReal hnonneg]
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top

/-! ### Section 1: Marked configuration space `Γ(ℂ, ℕ+) ⊂ Γ(ℂ × ℕ+)` (`main.tex:371–377`) -/

/-- A point configuration `γ ∈ Γ(ℂ × ℕ+)` is a marked configuration (`main.tex:371–377`) if the
projected base points `Prod.fst '' γ.pts ⊆ ℂ` form a locally finite set and each base point `x ∈ ℂ`
carries at most one mark `n ∈ ℕ+`. -/
def IsMarkedConfig (γ : PointConfig (ℂ × ℕ+)) : Prop :=
  IsLocallyFiniteSet (Prod.fst '' γ.pts) ∧
    ∀ x n₁ n₂, (x, n₁) ∈ γ.pts → (x, n₂) ∈ γ.pts → n₁ = n₂

/-- Definitional unfolding of `IsMarkedConfig`. -/
theorem isMarkedConfig_def (γ : PointConfig (ℂ × ℕ+)) :
    IsMarkedConfig γ ↔
      IsLocallyFiniteSet (Prod.fst '' γ.pts) ∧
        ∀ x n₁ n₂, (x, n₁) ∈ γ.pts → (x, n₂) ∈ γ.pts → n₁ = n₂ := by
  rfl

/-- Local finiteness of the projected base points of a marked configuration. -/
theorem IsMarkedConfig.isLocallyFinite_fst {γ : PointConfig (ℂ × ℕ+)} (h : IsMarkedConfig γ) :
    IsLocallyFiniteSet (Prod.fst '' γ.pts) :=
  ((isMarkedConfig_def γ).mp h).1

/-- Uniqueness of marks at each base point of a marked configuration. -/
theorem IsMarkedConfig.eq_of_mem_pts {γ : PointConfig (ℂ × ℕ+)} (h : IsMarkedConfig γ)
    {x : ℂ} {n₁ n₂ : ℕ+} (h₁ : (x, n₁) ∈ γ.pts) (h₂ : (x, n₂) ∈ γ.pts) : n₁ = n₂ :=
  ((isMarkedConfig_def γ).mp h).2 x n₁ n₂ h₁ h₂

/-- The marked configuration space `Γ(ℂ, ℕ+) ⊂ Γ(ℂ × ℕ+)` (`main.tex:371–377`). -/
abbrev MarkedConfig : Type :=
  {γ : PointConfig (ℂ × ℕ+) // IsMarkedConfig γ}

/-- Base configuration `γ₀ ∈ Γ(ℂ)` obtained by projecting a marked configuration `γ ∈ Γ(ℂ, ℕ+)`
onto its first coordinate. -/
def MarkedConfig.basePts (γ : MarkedConfig) : PointConfig ℂ :=
  ⟨Prod.fst '' γ.1.pts, γ.2.isLocallyFinite_fst⟩

/-- Definitional unfolding of `MarkedConfig.basePts`. -/
theorem MarkedConfig.basePts_def (γ : MarkedConfig) :
    γ.basePts = ⟨Prod.fst '' γ.1.pts, γ.2.isLocallyFinite_fst⟩ := by
  rfl

/-- The underlying point set of `γ.basePts` is `Prod.fst '' γ.1.pts`. -/
@[simp]
theorem MarkedConfig.pts_basePts (γ : MarkedConfig) :
    γ.basePts.pts = Prod.fst '' γ.1.pts := by
  rw [MarkedConfig.basePts_def]

/-- Mark extraction `n_x ∈ ℕ` for `x ∈ ℂ` in a marked configuration `γ ∈ Γ(ℂ, ℕ+)`: returns the
unique positive mark `(n : ℕ)` when `(x, n) ∈ γ.1.pts`, or `0` if `x` is not a base point of `γ`. -/
noncomputable def MarkedConfig.mark (γ : MarkedConfig) (x : ℂ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ+, (x, n) ∈ γ.1.pts then (h.choose : ℕ) else 0

/-- Definitional unfolding of `MarkedConfig.mark`. -/
theorem MarkedConfig.mark_def (γ : MarkedConfig) (x : ℂ) :
    γ.mark x = by
      classical
      exact if h : ∃ n : ℕ+, (x, n) ∈ γ.1.pts then (h.choose : ℕ) else 0 := by
  rfl

/-- If `(x, n) ∈ γ.1.pts`, then `γ.mark x = (n : ℕ)`. -/
theorem MarkedConfig.mark_eq_of_mem {γ : MarkedConfig} {x : ℂ} {n : ℕ+}
    (h : (x, n) ∈ γ.1.pts) : γ.mark x = (n : ℕ) := by
  classical
  rw [MarkedConfig.mark_def]
  split_ifs with hex
  · exact congrArg PNat.val (γ.2.eq_of_mem_pts hex.choose_spec h)
  · exact (hex ⟨n, h⟩).elim

/-- If `x ∉ Prod.fst '' γ.1.pts`, then `γ.mark x = 0`. -/
theorem MarkedConfig.mark_eq_zero_of_notMem {γ : MarkedConfig} {x : ℂ}
    (h : x ∉ Prod.fst '' γ.1.pts) : γ.mark x = 0 := by
  classical
  rw [MarkedConfig.mark_def]
  split_ifs with hex
  · exact (h ⟨(x, hex.choose), hex.choose_spec, rfl⟩).elim
  · rfl

/-- If `γ.mark x ≠ 0`, then `(x, ⟨γ.mark x, Nat.pos_of_ne_zero h⟩) ∈ γ.1.pts`. -/
theorem MarkedConfig.mem_pts_of_mark_ne_zero {γ : MarkedConfig} {x : ℂ}
    (h : γ.mark x ≠ 0) : (x, (⟨γ.mark x, Nat.pos_of_ne_zero h⟩ : ℕ+)) ∈ γ.1.pts := by
  classical
  have hdef : γ.mark x = if hex : ∃ n : ℕ+, (x, n) ∈ γ.1.pts then (hex.choose : ℕ) else 0 := rfl
  by_cases hex : ∃ n : ℕ+, (x, n) ∈ γ.1.pts
  · have hmk : (⟨γ.mark x, Nat.pos_of_ne_zero h⟩ : ℕ+) = hex.choose := by
      apply Subtype.ext
      change γ.mark x = (hex.choose : ℕ)
      simp only [hex, ↓reduceDIte] at hdef
      exact hdef
    rw [hmk]
    exact hex.choose_spec
  · exfalso
    apply h
    simp [hdef, hex]

/-- The support of `γ.mark` equals the base points `Prod.fst '' γ.1.pts`. -/
theorem MarkedConfig.support_mark_eq_basePts (γ : MarkedConfig) :
    Function.support γ.mark = Prod.fst '' γ.1.pts := by
  ext x
  constructor
  · intro hx
    exact ⟨(x, ⟨γ.mark x, Nat.pos_of_ne_zero hx⟩), γ.mem_pts_of_mark_ne_zero hx, rfl⟩
  · rintro ⟨⟨y, n⟩, hy_mem, rfl⟩
    rw [Function.mem_support, γ.mark_eq_of_mem hy_mem]
    exact n.2.ne'

/-- The support of `γ.mark` is contained in the base points `Prod.fst '' γ.1.pts`. -/
theorem MarkedConfig.support_mark_subset (γ : MarkedConfig) :
    Function.support γ.mark ⊆ Prod.fst '' γ.1.pts :=
  (γ.support_mark_eq_basePts).subset

/-! ### Section 2: Measurability and Full-Measure Property (`main.tex:378–380`) -/

/-- A point configuration `γ ∈ Γ(ℂ × ℕ+)` belongs to `Γ(ℂ, ℕ+)` if and only if the pushforward
counting measure `γ.toMeasure.map Prod.fst` on `ℂ` is locally finite, integer-valued, and simple. -/
theorem isMarkedConfig_iff_pushforward (γ : PointConfig (ℂ × ℕ+)) :
    IsMarkedConfig γ ↔
      IsLocallyFiniteMeasure (γ.toMeasure.map Prod.fst) ∧
        (γ.toMeasure.map Prod.fst).IsIntegerValued ∧
        ∀ x : ℂ, (γ.toMeasure.map Prod.fst) {x} ≤ 1 := by
  constructor
  · intro h
    let γ₀ : PointConfig ℂ := ⟨Prod.fst '' γ.pts, h.isLocallyFinite_fst⟩
    have hmap : γ.toMeasure.map Prod.fst = γ₀.toMeasure := by
      ext A hA
      rw [Measure.map_apply measurable_fst hA,
        PointConfig.toMeasure_apply γ (measurable_fst hA),
        PointConfig.toMeasure_apply γ₀ hA]
      have hinj : Set.InjOn Prod.fst (γ.pts ∩ Prod.fst ⁻¹' A) := by
        rintro ⟨x₁, n₁⟩ h₁ ⟨x₂, n₂⟩ h₂ hx
        dsimp only at hx
        subst hx
        congr 1
        exact h.eq_of_mem_pts h₁.1 h₂.1
      have himg : Prod.fst '' (γ.pts ∩ Prod.fst ⁻¹' A) = γ₀.pts ∩ A := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_preimage, Prod.exists, exists_and_right,
          exists_eq_right, γ₀]
      rw [← himg, hinj.encard_image]
    rw [hmap]
    exact ⟨PointConfig.isLocallyFiniteMeasure_toMeasure γ₀,
      PointConfig.isIntegerValued_toMeasure γ₀,
      PointConfig.toMeasure_singleton_le_one γ₀⟩
  · rintro ⟨hlocM, _hint, hsimple⟩
    rw [isMarkedConfig_def]
    refine ⟨?_, ?_⟩
    · rw [isLocallyFiniteSet_iff]
      intro Λ hΛ
      have hcomp : IsCompact (closure Λ) := hΛ.isCompact_closure
      have hlt : (γ.toMeasure.map Prod.fst) (closure Λ) < ⊤ := hcomp.measure_lt_top
      rw [Measure.map_apply measurable_fst isClosed_closure.measurableSet,
        PointConfig.toMeasure_apply γ (measurable_fst isClosed_closure.measurableSet)] at hlt
      have hlt_enat : (γ.pts ∩ Prod.fst ⁻¹' closure Λ).encard < ⊤ := by
        simpa using hlt
      have hfin : (γ.pts ∩ Prod.fst ⁻¹' closure Λ).Finite := Set.encard_lt_top_iff.mp hlt_enat
      have hsub : Prod.fst '' γ.pts ∩ Λ ⊆ Prod.fst '' (γ.pts ∩ Prod.fst ⁻¹' closure Λ) := by
        rintro x ⟨⟨⟨y, n⟩, hyn, rfl⟩, hxΛ⟩
        exact ⟨(y, n), ⟨hyn, subset_closure hxΛ⟩, rfl⟩
      exact (hfin.image Prod.fst).subset hsub
    · intro x n₁ n₂ h₁ h₂
      by_contra hne
      have hle := hsimple x
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
        PointConfig.toMeasure_apply γ (measurable_fst (measurableSet_singleton x))] at hle
      have hsub : ({(x, n₁), (x, n₂)} : Set (ℂ × ℕ+)) ⊆ γ.pts ∩ Prod.fst ⁻¹' {x} := by
        rintro u (rfl | rfl)
        · exact ⟨h₁, rfl⟩
        · exact ⟨h₂, rfl⟩
      have hne_pair : (x, n₁) ≠ (x, n₂) := fun heq ↦ hne (Prod.mk.inj heq).2
      have htwo_enat : (2 : ℕ∞) ≤ (γ.pts ∩ Prod.fst ⁻¹' {x}).encard := by
        rw [← Set.encard_pair hne_pair]
        exact Set.encard_le_encard hsub
      have htwo : (2 : ℝ≥0∞) ≤ ((γ.pts ∩ Prod.fst ⁻¹' {x}).encard : ℝ≥0∞) := by
        simpa using ENat.toENNReal_mono htwo_enat
      exact not_lt_of_ge (htwo.trans hle) (by norm_num)

/-- The marked configuration space `Γ(ℂ, ℕ+)` is a measurable subset of `Γ(ℂ × ℕ+)`. -/
theorem measurableSet_isMarkedConfig :
    MeasurableSet {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ} := by
  have heq : {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ} =
      (fun γ : PointConfig (ℂ × ℕ+) ↦ γ.toMeasure.map Prod.fst) ⁻¹'
        {μ : Measure ℂ | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x : ℂ, μ {x} ≤ 1} := by
    ext γ
    exact isMarkedConfig_iff_pushforward γ
  rw [heq]
  exact measurableSet_isSimpleLocallyFiniteIntegerValued.preimage
    (measurable_map_fst.comp PointConfig.measurable_toMeasure)

/-- Full-measure theorem (`main.tex:378–380`): for any probability measure `μMark` on `ℕ+`,
`Γ(ℂ, ℕ+)` has full measure under `π_{m ⊗ λ}`. -/
theorem poissonConfigMeasure_prod_isMarkedConfig_eq_one (μMark : Measure ℕ+)
    [IsProbabilityMeasure μMark] :
    poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark)
      {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ} = 1 := by
  let ν : Measure (ℂ × ℕ+) := (volume : Measure ℂ).prod μMark
  have hloc : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_volume_prod μMark
  have hnull : NullSingletonClass ν := nullSingletonClass_volume_prod μMark
  let P : Measure (PointConfig (ℂ × ℕ+)) := poissonConfigMeasure 1 ν
  have hpois : IsPoissonRandomMeasure P PointConfig.toMeasure ((1 : ℝ≥0) • ν) :=
    isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 ν
  rw [one_smul] at hpois
  have hpois_fst : IsPoissonRandomMeasure P
      (fun γ : PointConfig (ℂ × ℕ+) ↦ γ.toMeasure.map Prod.fst) (ν.map Prod.fst) :=
    hpois.map measurable_fst
  have hν_fst : ν.map Prod.fst = (volume : Measure ℂ) := by
    dsimp only [ν]
    simp [Measure.map_fst_prod]
  rw [hν_fst] at hpois_fst
  have hlaw : P.map (fun γ : PointConfig (ℂ × ℕ+) ↦ γ.toMeasure.map Prod.fst) =
      (volume : Measure ℂ).poissonLaw :=
    hpois_fst.map_eq_poissonLaw
  let S : Set (Measure ℂ) :=
    {μ : Measure ℂ | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x : ℂ, μ {x} ≤ 1}
  have hS_meas : MeasurableSet S := measurableSet_isSimpleLocallyFiniteIntegerValued
  have hae : ∀ᵐ μ ∂(volume : Measure ℂ).poissonLaw, μ ∈ S :=
    ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℂ)
  have hSc_zero : (volume : Measure ℂ).poissonLaw Sᶜ = 0 := by
    rwa [ae_iff] at hae
  have hmeas_push : Measurable (fun γ : PointConfig (ℂ × ℕ+) ↦ γ.toMeasure.map Prod.fst) :=
    measurable_map_fst.comp PointConfig.measurable_toMeasure
  have hcompl_zero : P {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ}ᶜ = 0 := by
    have heq : {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ}ᶜ =
        (fun γ : PointConfig (ℂ × ℕ+) ↦ γ.toMeasure.map Prod.fst) ⁻¹' Sᶜ := by
      ext γ
      simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, S]
      exact not_congr (isMarkedConfig_iff_pushforward γ)
    rw [heq, ← Measure.map_apply hmeas_push hS_meas.compl, hlaw]
    exact hSc_zero
  have hprob : P univ = 1 := measure_univ
  have hadd := measure_add_measure_compl (μ := P) measurableSet_isMarkedConfig
  rw [hcompl_zero, add_zero, hprob] at hadd
  exact hadd

/-- The restricted marked Poisson measure `π_m^λ` on `Γ(ℂ, ℕ+)` (`main.tex:378–380`). -/
noncomputable def markedPoissonMeasure (μMark : Measure ℕ+) [IsProbabilityMeasure μMark] :
    Measure MarkedConfig :=
  (poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark)).comap Subtype.val

/-- Definitional unfolding of `markedPoissonMeasure`. -/
theorem markedPoissonMeasure_def (μMark : Measure ℕ+) [IsProbabilityMeasure μMark] :
    markedPoissonMeasure μMark =
      (poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark)).comap Subtype.val := by
  rfl

/-- Pushing `π_m^λ` forward along the subtype inclusion `Γ(ℂ, ℕ+) ↪ Γ(ℂ × ℕ+)` recovers
`π_{m ⊗ λ}`. -/
theorem map_val_markedPoissonMeasure (μMark : Measure ℕ+) [IsProbabilityMeasure μMark] :
    (markedPoissonMeasure μMark).map Subtype.val =
      poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark) := by
  let P : Measure (PointConfig (ℂ × ℕ+)) :=
    poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark)
  have hmap_restrict :
      (P.comap (Subtype.val : MarkedConfig → PointConfig (ℂ × ℕ+))).map Subtype.val =
      P.restrict {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ} := by
    ext A hA
    have hemb := MeasurableEmbedding.subtype_coe measurableSet_isMarkedConfig
    rw [Measure.map_apply measurable_subtype_coe hA,
      Measure.comap_apply (Subtype.val : MarkedConfig → PointConfig (ℂ × ℕ+))
        Subtype.val_injective (fun s hs ↦ hemb.measurableSet_image.mpr hs)
        P (measurable_subtype_coe hA),
      Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      Measure.restrict_apply hA]
  rw [markedPoissonMeasure_def]
  change (P.comap Subtype.val).map Subtype.val = P
  rw [hmap_restrict]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have h1 := poissonConfigMeasure_prod_isMarkedConfig_eq_one μMark
  have hadd := measure_add_measure_compl (μ := P) measurableSet_isMarkedConfig
  rw [h1, measure_univ] at hadd
  have hc : P {γ : PointConfig (ℂ × ℕ+) | IsMarkedConfig γ}ᶜ = 0 :=
    (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  exact hc

/-- The marked Poisson measure `π_m^λ` is a probability measure on `Γ(ℂ, ℕ+)`. -/
theorem isProbabilityMeasure_markedPoissonMeasure (μMark : Measure ℕ+)
    [IsProbabilityMeasure μMark] :
    IsProbabilityMeasure (markedPoissonMeasure μMark) := by
  refine ⟨?_⟩
  have hmap := map_val_markedPoissonMeasure μMark
  have h1 : ((markedPoissonMeasure μMark).map Subtype.val) univ = 1 := by
    rw [hmap]
    exact measure_univ
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h1

private lemma lintegral_markedPoissonMeasure (μMark : Measure ℕ+) [IsProbabilityMeasure μMark]
    {f : PointConfig (ℂ × ℕ+) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ γ : MarkedConfig, f γ.1 ∂markedPoissonMeasure μMark =
      ∫⁻ γ : PointConfig (ℂ × ℕ+), f γ
        ∂poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark) := by
  rw [← map_val_markedPoissonMeasure μMark,
    lintegral_map hf measurable_subtype_coe]

private lemma ae_markedPoissonMeasure_of_ae_prod (μMark : Measure ℕ+) [IsProbabilityMeasure μMark]
    {p : PointConfig (ℂ × ℕ+) → Prop}
    (hp : ∀ᵐ γ ∂poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark), p γ) :
    ∀ᵐ γ : MarkedConfig ∂markedPoissonMeasure μMark, p γ.1 := by
  have hmp : MeasurePreserving (Subtype.val : MarkedConfig → PointConfig (ℂ × ℕ+))
      (markedPoissonMeasure μMark) (poissonConfigMeasure 1 ((volume : Measure ℂ).prod μMark)) :=
    ⟨measurable_subtype_coe, map_val_markedPoissonMeasure μMark⟩
  exact hmp.quasiMeasurePreserving.ae hp

/-! ### Section 3: Marked Weierstrass Product (`main.tex:382–386`) -/

/-- The nonzero multiplicity divisor associated with a marked configuration `γ ∈ Γ(ℂ, ℕ+)`:
assigns `γ.mark w` to every `w ≠ 0` and `0` to `w = 0`. -/
noncomputable def markedDivisor (γ : MarkedConfig) (w : ℂ) : ℕ :=
  if w = 0 then 0 else γ.mark w

/-- Definitional unfolding of `markedDivisor`. -/
theorem markedDivisor_def (γ : MarkedConfig) (w : ℂ) :
    markedDivisor γ w = if w = 0 then 0 else γ.mark w := by
  rfl

/-- `markedDivisor γ 0 = 0`. -/
@[simp]
theorem markedDivisor_zero (γ : MarkedConfig) :
    markedDivisor γ 0 = 0 := by
  simp [markedDivisor_def]

/-- For `w ≠ 0`, `markedDivisor γ w = γ.mark w`. -/
theorem markedDivisor_of_ne_zero (γ : MarkedConfig) {w : ℂ} (hw : w ≠ 0) :
    markedDivisor γ w = γ.mark w := by
  simp [markedDivisor_def, hw]

/-- Every marked configuration `γ ∈ Γ(ℂ, ℕ+)` defines a canonical divisor on `ℂ`. -/
theorem isCanonicalDivisor_markedDivisor (γ : MarkedConfig) :
    PaperLib.Complex.IsCanonicalDivisor (markedDivisor γ) := by
  rw [PaperLib.Complex.isCanonicalDivisor_def]
  refine ⟨markedDivisor_zero γ, fun R ↦ ?_⟩
  have hsub : {ρ : ℂ | ρ ∈ Function.support (markedDivisor γ) ∧ ‖ρ‖ ≤ R} ⊆
      Prod.fst '' γ.1.pts ∩ Metric.closedBall (0 : ℂ) R := by
    rintro ρ ⟨hρ, hnorm⟩
    have hρ0 : ρ ≠ 0 := by
      intro h0
      subst h0
      simp at hρ
    have hmark : γ.mark ρ ≠ 0 := by
      rwa [Function.mem_support, markedDivisor_of_ne_zero γ hρ0] at hρ
    exact ⟨γ.support_mark_subset hmark,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
  exact (isLocallyFiniteSet_iff.mp γ.2.isLocallyFinite_fst Metric.isBounded_closedBall).subset hsub

/-- The marked Weierstrass canonical product `Π_p(z, γ̂)` (`main.tex:382–386`). -/
noncomputable def markedPoissonWeierstrassProduct (p : ℕ) (γ : MarkedConfig) (z : ℂ) : ℂ :=
  PaperLib.Complex.divisorCanonicalProduct p (markedDivisor γ) z

/-- Definitional unfolding of `markedPoissonWeierstrassProduct`. -/
theorem markedPoissonWeierstrassProduct_def (p : ℕ) (γ : MarkedConfig) (z : ℂ) :
    markedPoissonWeierstrassProduct p γ z =
      PaperLib.Complex.divisorCanonicalProduct p (markedDivisor γ) z := by
  rfl

private noncomputable def supportToNonzeroPts (γ : MarkedConfig) :
    Function.support (markedDivisor γ) → {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} :=
  fun ρ ↦
    have hρ0 : (ρ : ℂ) ≠ 0 :=
      (isCanonicalDivisor_markedDivisor γ).ne_zero_of_mem_support ρ.2
    have hmark : γ.mark ρ.1 ≠ 0 := by
      have h := ρ.2
      rwa [Function.mem_support, markedDivisor_of_ne_zero γ hρ0] at h
    ⟨(ρ.1, ⟨γ.mark ρ.1, Nat.pos_of_ne_zero hmark⟩),
      ⟨γ.mem_pts_of_mark_ne_zero hmark, hρ0⟩⟩

private lemma injective_supportToNonzeroPts (γ : MarkedConfig) :
    Function.Injective (supportToNonzeroPts γ) := by
  intro ρ₁ ρ₂ h
  exact Subtype.ext (congrArg (fun v : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦ v.1.1) h)

private lemma mulSupport_weierstrass_subset_range (p : ℕ) (γ : MarkedConfig) (z : ℂ) :
    Function.mulSupport (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
        Complex.weierstrassFactor p (z / u.1.1) ^ (u.1.2 : ℕ)) ⊆
      Set.range (supportToNonzeroPts γ) := by
  rintro ⟨⟨x, n⟩, hx_mem, hx0⟩ _hne
  have hmark : γ.mark x = (n : ℕ) := γ.mark_eq_of_mem hx_mem
  have hsupp : x ∈ Function.support (markedDivisor γ) := by
    rw [Function.mem_support, markedDivisor_of_ne_zero γ hx0, hmark]
    exact n.2.ne'
  refine ⟨⟨x, hsupp⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext hmark))

/-- `markedPoissonWeierstrassProduct` agrees pointwise with the product over all nonzero marked
points `(x, n) ∈ γ.1.pts` (`main.tex:384`). -/
theorem markedPoissonWeierstrassProduct_eq_tprod (p : ℕ) (γ : MarkedConfig) (z : ℂ) :
    markedPoissonWeierstrassProduct p γ z =
      ∏' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0},
        Complex.weierstrassFactor p (z / u.1.1) ^ (u.1.2 : ℕ) := by
  rw [markedPoissonWeierstrassProduct_def, PaperLib.Complex.divisorCanonicalProduct_def]
  rw [← (injective_supportToNonzeroPts γ).tprod_eq
    (mulSupport_weierstrass_subset_range p γ z)]
  refine tprod_congr fun ρ ↦ ?_
  have hρ0 : (ρ : ℂ) ≠ 0 := (isCanonicalDivisor_markedDivisor γ).ne_zero_of_mem_support ρ.2
  simp [supportToNonzeroPts, markedDivisor_of_ne_zero γ hρ0]

/-! ### Section 4: Finite First-Moment Equivalences, Expectation Bound, and Theorem 3.1 -/

/-- Equivalent series representation of the first moment `∫_{ℕ+} n dλ(n) = ∑_n n λ({n})`
(`main.tex:392`). -/
theorem lintegral_natCast_eq_tsum (μMark : Measure ℕ+) :
    ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark = ∑' n : ℕ+, ((n : ℕ) : ℝ≥0∞) * μMark {n} :=
  lintegral_countable' fun n : ℕ+ ↦ ((n : ℕ) : ℝ≥0∞)

/-- Finiteness of the `ℝ≥0∞`-valued first moment is equivalent to Bochner integrability of
`n ↦ (n : ℝ)` with respect to `μMark`. -/
theorem lintegral_natCast_lt_top_iff_integrable (μMark : Measure ℕ+) :
    ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark < ⊤ ↔
      Integrable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) μMark := by
  have heq : ∫⁻ n : ℕ+, ‖((n : ℕ) : ℝ)‖ₑ ∂μMark = ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark := by
    refine lintegral_congr fun n ↦ ?_
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg (n : ℕ)), ENNReal.ofReal_natCast]
  constructor
  · intro h
    refine ⟨(measurable_from_top : Measurable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ))).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral, heq]
    exact h
  · intro h
    have hfin := h.2
    rw [HasFiniteIntegral, heq] at hfin
    exact hfin

private lemma tsum_tail_rpow_eq_lintegral (p : ℕ) (r : ℝ) (γ : PointConfig (ℂ × ℕ+)) :
    (∑' u : {u : ℂ × ℕ+ // u ∈ γ.pts ∧ r < ‖u.1‖},
      ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) =
    ∫⁻ u, (((Metric.closedBall (0 : ℂ) r)ᶜ).indicator
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) u.1 * ((u.2 : ℕ) : ℝ≥0∞))
      ∂γ.toMeasure := by
  let S : Set ℂ := (Metric.closedBall (0 : ℂ) r)ᶜ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  let g : ℂ × ℕ+ → ℝ≥0∞ := fun u ↦
    S.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) u.1 * ((u.2 : ℕ) : ℝ≥0∞)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) := by
      fun_prop
    exact ((h1.indicator hS).comp measurable_fst).mul
      ((measurable_from_top : Measurable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ≥0∞))).comp measurable_snd)
  change _ = ∫⁻ u, g u ∂γ.toMeasure
  rw [PointConfig.lintegral_toMeasure γ hg_meas]
  let ι : {u : ℂ × ℕ+ // u ∈ γ.pts ∧ r < ‖u.1‖} → γ.pts := fun u ↦ ⟨u.1, u.2.1⟩
  have hinj : Function.Injective ι :=
    fun u₁ u₂ h ↦ Subtype.ext (congrArg (fun v : γ.pts ↦ v.1) h)
  have hsupp : Function.support (fun u : γ.pts ↦ g u.1) ⊆ Set.range ι := by
    rintro ⟨⟨x, n⟩, hmem⟩ hne
    have hxS : x ∈ S := by
      by_contra hnot
      simp [g, Set.indicator_of_notMem hnot, Function.mem_support] at hne
    have hrx : r < ‖x‖ := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hxS
    exact ⟨⟨(x, n), hmem, hrx⟩, rfl⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun ⟨⟨x, n⟩, _, hrx⟩ ↦ ?_
  have hxS : x ∈ S := by
    simpa [S, Metric.mem_closedBall, dist_zero_right] using hrx
  dsimp only [ι, g]
  rw [Set.indicator_of_mem hxS, ← ENNReal.ofReal_natCast (n : ℕ),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _), mul_comm]

private lemma lintegral_marked_tail_rpow_eq (p : ℕ) {r : ℝ} (μMark : Measure ℕ+)
    [IsProbabilityMeasure μMark] :
    ∫⁻ γ : MarkedConfig,
        (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ r < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))))
        ∂(markedPoissonMeasure μMark) =
      (∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark) *
        (∫⁻ x in (Metric.closedBall (0 : ℂ) r)ᶜ,
          ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂(volume : Measure ℂ)) := by
  let S : Set ℂ := (Metric.closedBall (0 : ℂ) r)ᶜ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  let g : ℂ × ℕ+ → ℝ≥0∞ := fun u ↦
    S.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) u.1 * ((u.2 : ℕ) : ℝ≥0∞)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) := by
      fun_prop
    exact ((h1.indicator hS).comp measurable_fst).mul
      ((measurable_from_top : Measurable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ≥0∞))).comp measurable_snd)
  have hfun_eq :
      (fun γ : MarkedConfig ↦
        ∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ r < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) =
      fun γ : MarkedConfig ↦ ∫⁻ u, g u ∂γ.1.toMeasure := by
    ext γ
    exact tsum_tail_rpow_eq_lintegral p r γ.1
  rw [hfun_eq]
  have hmeas_lint : Measurable (fun γ : PointConfig (ℂ × ℕ+) ↦ ∫⁻ u, g u ∂γ.toMeasure) :=
    (Measure.measurable_lintegral hg_meas).comp PointConfig.measurable_toMeasure
  rw [lintegral_markedPoissonMeasure μMark hmeas_lint]
  let ν : Measure (ℂ × ℕ+) := (volume : Measure ℂ).prod μMark
  have hloc : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_volume_prod μMark
  have hnull : NullSingletonClass ν := nullSingletonClass_volume_prod μMark
  have hpois : IsPoissonRandomMeasure (poissonConfigMeasure 1 ν) PointConfig.toMeasure
      ((1 : ℝ≥0) • ν) :=
    isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 ν
  rw [one_smul] at hpois
  rw [hpois.lintegral_lintegral_eq hg_meas]
  dsimp only [ν, g]
  have h1 : Measurable (S.indicator fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) :=
    (by fun_prop : Measurable (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))))).indicator hS
  have h2 : Measurable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ≥0∞)) := measurable_from_top
  rw [lintegral_prod_mul h1.aemeasurable h2.aemeasurable, lintegral_indicator hS, mul_comm]

/-- Campbell expectation bound for the logarithmic tail of the marked Weierstrass product
(`main.tex:411–419`): for `0 < R` and `z ∈ Metric.closedBall 0 R`, the expected sum of
`n_x * ‖log E_p(z / x)‖` over `‖x‖ > 2 * R` is bounded by the product of `2 * ‖z‖ ^ (p + 1)`,
the first moment `∫⁻ n, n ∂μMark`, and the polar tail integral
`∫⁻_{‖x‖ > 2R} ‖x‖^{-(p+1)} dm(x)`. -/
theorem lintegral_marked_tail_log_le {p : ℕ} {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R)
    (μMark : Measure ℕ+) [IsProbabilityMeasure μMark] :
    ∫⁻ γ : MarkedConfig,
        (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) *
            ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖))
        ∂(markedPoissonMeasure μMark) ≤
      ENNReal.ofReal (2 * ‖z‖ ^ (p + 1)) * (∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark) *
        (∫⁻ x in (Metric.closedBall (0 : ℂ) (2 * R))ᶜ,
          ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂(volume : Measure ℂ)) := by
  have hz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hpointwise : ∀ γ : MarkedConfig,
      (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
        ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) *
          ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖)) ≤
      ENNReal.ofReal (2 * ‖z‖ ^ (p + 1)) *
        (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) := by
    intro γ
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u ↦ ?_
    have hu_gt : 2 * R < ‖u.1.1‖ := u.2.2
    have hu_pos : 0 < ‖u.1.1‖ := by linarith
    have hdiv : ‖z / u.1.1‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hu_pos]
      linarith
    have hlog := norm_clog_weierstrassFactor_le p hdiv
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ‖z / u.1.1‖ ^ (p + 1) = ‖z‖ ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)) := by
      rw [norm_div, div_pow, div_eq_mul_inv, Real.rpow_neg hu_pos.le]
      norm_cast
    calc
      ((u.1.2 : ℕ) : ℝ) * ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖
        ≤ ((u.1.2 : ℕ) : ℝ) * (2 * ‖z / u.1.1‖ ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ = 2 * ‖z‖ ^ (p + 1) * (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))) := by
          rw [hpow]; ring
  calc
    ∫⁻ γ : MarkedConfig,
        (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) *
            ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖))
        ∂(markedPoissonMeasure μMark)
      ≤ ∫⁻ γ : MarkedConfig,
          ENNReal.ofReal (2 * ‖z‖ ^ (p + 1)) *
            (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
              ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))))
          ∂(markedPoissonMeasure μMark) := lintegral_mono hpointwise
    _ = ENNReal.ofReal (2 * ‖z‖ ^ (p + 1)) *
          ∫⁻ γ : MarkedConfig,
            (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
              ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))))
            ∂(markedPoissonMeasure μMark) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * ‖z‖ ^ (p + 1)) * (∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark) *
          (∫⁻ x in (Metric.closedBall (0 : ℂ) (2 * R))ᶜ,
            ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂(volume : Measure ℂ)) := by
          rw [lintegral_marked_tail_rpow_eq p μMark, mul_assoc]

/-- The expected logarithmic tail is finite whenever `p ≥ 2` and `∫⁻ n, n ∂μMark < ⊤`
(`main.tex:411–419`). -/
theorem lintegral_marked_tail_log_lt_top {p : ℕ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R)
    (μMark : Measure ℕ+) [IsProbabilityMeasure μMark]
    (hfin : ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark < ⊤) :
    ∫⁻ γ : MarkedConfig,
        (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) *
            ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖))
        ∂(markedPoissonMeasure μMark) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_marked_tail_log_le hR hz μMark) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    (polar_tail_lintegral_lt_top hp (by positivity))

private lemma ae_zero_notMem_basePts (μMark : Measure ℕ+) [IsProbabilityMeasure μMark] :
    ∀ᵐ γ : MarkedConfig ∂(markedPoissonMeasure μMark), (0 : ℂ) ∉ Prod.fst '' γ.1.pts := by
  let ν : Measure (ℂ × ℕ+) := (volume : Measure ℂ).prod μMark
  have hloc : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_volume_prod μMark
  have hnull : NullSingletonClass ν := nullSingletonClass_volume_prod μMark
  let W : Set (ℂ × ℕ+) := ({0} : Set ℂ) ×ˢ (univ : Set ℕ+)
  have hW_meas : MeasurableSet W := (measurableSet_singleton 0).prod MeasurableSet.univ
  have hνW : ν W = 0 := by
    dsimp only [ν, W]
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hempty : poissonConfigMeasure 1 ν {γ : PointConfig (ℂ × ℕ+) | γ.pts ∩ W = ∅} = 1 := by
    simp [poissonConfigMeasure_inter_eq_empty 1 ν hW_meas, hνW]
  have hae_prod : ∀ᵐ γ ∂poissonConfigMeasure 1 ν, γ.pts ∩ W = ∅ := by
    rw [ae_iff]
    have hmeas : MeasurableSet {γ : PointConfig (ℂ × ℕ+) | γ.pts ∩ W = ∅} :=
      measurableSet_pts_inter_eq_empty hW_meas
    have hadd := measure_add_measure_compl (μ := poissonConfigMeasure 1 ν) hmeas
    rw [hempty, measure_univ] at hadd
    have hc : poissonConfigMeasure 1 ν {γ : PointConfig (ℂ × ℕ+) | γ.pts ∩ W = ∅}ᶜ = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hadd)
    exact hc
  filter_upwards [ae_markedPoissonMeasure_of_ae_prod μMark hae_prod] with γ hγ
  rintro ⟨⟨x, n⟩, hx_mem, hx0⟩
  dsimp only at hx0
  subst hx0
  have : (0, n) ∈ γ.1.pts ∩ W := ⟨hx_mem, rfl, trivial⟩
  rw [hγ] at this
  exact this

private lemma ae_tail_rpow_tsum_lt_top {p : ℕ} (hp : 2 ≤ p)
    (μMark : Measure ℕ+) [IsProbabilityMeasure μMark]
    (hfin : ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark < ⊤) :
    ∀ᵐ γ : MarkedConfig ∂(markedPoissonMeasure μMark),
      (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖},
        ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) < ⊤ := by
  let S : Set ℂ := (Metric.closedBall (0 : ℂ) 1)ᶜ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  let g : ℂ × ℕ+ → ℝ≥0∞ := fun u ↦
    S.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) u.1 * ((u.2 : ℕ) : ℝ≥0∞)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) := by fun_prop
    exact ((h1.indicator hS).comp measurable_fst).mul
      ((measurable_from_top : Measurable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ≥0∞))).comp measurable_snd)
  have hmeas : Measurable (fun γ : MarkedConfig ↦
      ∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖},
        ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) := by
    have hfun : (fun γ : MarkedConfig ↦
        ∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖},
          ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) =
        fun γ : MarkedConfig ↦ ∫⁻ u, g u ∂γ.1.toMeasure :=
      funext fun γ ↦ tsum_tail_rpow_eq_lintegral p 1 γ.1
    rw [hfun]
    exact ((Measure.measurable_lintegral hg_meas).comp PointConfig.measurable_toMeasure).comp
      measurable_subtype_coe
  have hlt : ∫⁻ γ : MarkedConfig,
      (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖},
        ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))))
      ∂(markedPoissonMeasure μMark) < ⊤ := by
    rw [lintegral_marked_tail_rpow_eq p μMark]
    exact ENNReal.mul_lt_top hfin (polar_tail_lintegral_lt_top hp zero_lt_one)
  exact ae_lt_top hmeas hlt.ne

private lemma finite_pts_norm_le (γ : MarkedConfig) (R : ℝ) :
    {u : ℂ × ℕ+ | u ∈ γ.1.pts ∧ ‖u.1‖ ≤ R}.Finite := by
  have hbase : (Prod.fst '' γ.1.pts ∩ Metric.closedBall (0 : ℂ) R).Finite :=
    isLocallyFiniteSet_iff.mp γ.2.isLocallyFinite_fst Metric.isBounded_closedBall
  have hinj : Set.InjOn Prod.fst {u : ℂ × ℕ+ | u ∈ γ.1.pts ∧ ‖u.1‖ ≤ R} := by
    rintro ⟨x₁, n₁⟩ h₁ ⟨x₂, n₂⟩ h₂ hx
    dsimp only at hx
    subst hx
    congr 1
    exact γ.2.eq_of_mem_pts h₁.1 h₂.1
  have himg : Prod.fst '' {u : ℂ × ℕ+ | u ∈ γ.1.pts ∧ ‖u.1‖ ≤ R} ⊆
      Prod.fst '' γ.1.pts ∩ Metric.closedBall (0 : ℂ) R := by
    rintro x ⟨⟨y, n⟩, ⟨hmem, hnorm⟩, rfl⟩
    exact ⟨⟨(y, n), hmem, rfl⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
  exact Set.Finite.of_finite_image (hbase.subset himg) hinj

private lemma summable_tail_rpow_of_lt_top {p : ℕ} {γ : MarkedConfig}
    (hlt : (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖},
      ENNReal.ofReal (((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) < ⊤) :
    Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
      ((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))) := by
  have htail_real :
      Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖} ↦
        ((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))) := by
    have htoReal := ENNReal.summable_toReal hlt.ne
    refine htoReal.congr fun u ↦ ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  let s : Set {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} := {u | 1 < ‖u.1.1‖}
  have hcompl_fin : sᶜ.Finite := by
    have hfin := finite_pts_norm_le γ 1
    have hsub : Subtype.val '' sᶜ ⊆ {u : ℂ × ℕ+ | u ∈ γ.1.pts ∧ ‖u.1‖ ≤ 1} := by
      rintro u ⟨⟨v, hv_mem, _⟩, hv_not, rfl⟩
      exact ⟨hv_mem, not_lt.mp hv_not⟩
    exact Set.Finite.of_finite_image (hfin.subset hsub) Subtype.val_injective.injOn
  have hs_sum : Summable (fun u : s ↦ ((u.1.1.2 : ℕ) : ℝ) * ‖u.1.1.1‖ ^ (-(p + 1 : ℝ))) := by
    let ι : s → {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖} :=
      fun u ↦ ⟨u.1.1, u.1.2.1, u.2⟩
    have hinj : Function.Injective ι := fun u₁ u₂ h ↦
      Subtype.ext (Subtype.ext
        (congrArg (fun v : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 1 < ‖u.1‖} ↦ v.1) h))
    exact (htail_real.comp_injective hinj).congr fun _ ↦ rfl
  have := hcompl_fin.to_subtype
  rw [← summable_subtype_and_compl (s := s)]
  exact ⟨hs_sum, Summable.of_finite⟩

private lemma summable_markedDivisor_of_summable_pts {p : ℕ} {γ : MarkedConfig}
    (hsum : Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
      ((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) :
    Summable (fun ρ : Function.support (markedDivisor γ) ↦
      (markedDivisor γ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))) := by
  have hcomp := hsum.comp_injective (injective_supportToNonzeroPts γ)
  refine hcomp.congr fun ρ ↦ ?_
  have hρ0 : (ρ : ℂ) ≠ 0 := (isCanonicalDivisor_markedDivisor γ).ne_zero_of_mem_support ρ.2
  simp [supportToNonzeroPts, markedDivisor_of_ne_zero γ hρ0]

private lemma multipliable_pts_of_multipliable_divisor {p : ℕ} {γ : MarkedConfig} {z : ℂ}
    (hmult : Multipliable (fun ρ : Function.support (markedDivisor γ) ↦
      Complex.weierstrassFactor p (z / (ρ : ℂ)) ^ markedDivisor γ ρ)) :
    Multipliable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
      Complex.weierstrassFactor p (z / u.1.1) ^ (u.1.2 : ℕ)) := by
  rcases hmult with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [← (injective_supportToNonzeroPts γ).hasProd_iff
    (fun u hu ↦ by_contra fun hne ↦ hu (mulSupport_weierstrass_subset_range p γ z hne))]
  refine ha.congr_fun fun ρ ↦ ?_
  have hρ0 : (ρ : ℂ) ≠ 0 := (isCanonicalDivisor_markedDivisor γ).ne_zero_of_mem_support ρ.2
  simp [supportToNonzeroPts, markedDivisor_of_ne_zero γ hρ0]

/-- **Theorem 3.1** (`main.tex:389–399`): Suppose `μMark` is a probability measure on `ℕ+` with
finite first moment `∫⁻ n, n ∂μMark < ⊤` (equivalently `∑' n, n * μMark {n} < ⊤`). Then for every
genus `p ≥ 2` and `π_m^λ`-almost every marked configuration `γ ∈ Γ(ℂ, ℕ+)`:
1. `markedPoissonWeierstrassProduct p γ` is an entire function (`Differentiable ℂ`),
2. the marked Weierstrass product converges at every `z ∈ ℂ`,
3. the canonical product converges locally uniformly on every ball `Metric.ball 0 R`,
4. `analyticOrderNatAt (markedPoissonWeierstrassProduct p γ) z = γ.mark z` for all `z : ℂ`,
5. for every `R > 0`, the logarithmic tail majorant is summable and
   `Complex.exp (∑' u, n_u * log E_p(z / u.1)) = ∏' u, E_p(z / u.1) ^ n_u` on `closedBall 0 R`. -/
theorem theorem_marked_poisson_zeros_entire (μMark : Measure ℕ+) [IsProbabilityMeasure μMark]
    (hfin : ∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark < ⊤) {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ γ : MarkedConfig ∂(markedPoissonMeasure μMark),
      Differentiable ℂ (markedPoissonWeierstrassProduct p γ) ∧
      (∀ z : ℂ, Multipliable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
        Complex.weierstrassFactor p (z / u.1.1) ^ (u.1.2 : ℕ))) ∧
      (∀ R : ℝ, HasProdLocallyUniformlyOn
        (fun (ρ : Function.support (markedDivisor γ)) (z : ℂ) ↦
          Complex.weierstrassFactor p (z / (ρ : ℂ)) ^ markedDivisor γ ρ)
        (markedPoissonWeierstrassProduct p γ) (Metric.ball (0 : ℂ) R)) ∧
      (∀ z : ℂ, analyticOrderNatAt (markedPoissonWeierstrassProduct p γ) z = γ.mark z) ∧
      (∀ R > 0, Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖} ↦
        ((u.1.2 : ℕ) : ℝ) * (2 * R ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))))) ∧
      (∀ R > 0, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        Complex.exp
          (∑' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
            ((u.1.2 : ℕ) : ℂ) * Complex.log (Complex.weierstrassFactor p (z / u.1.1))) =
        ∏' u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖},
          Complex.weierstrassFactor p (z / u.1.1) ^ (u.1.2 : ℕ)) := by
  filter_upwards [ae_zero_notMem_basePts μMark, ae_tail_rpow_tsum_lt_top hp μMark hfin]
    with γ h0 hlt
  have hD : PaperLib.Complex.IsCanonicalDivisor (markedDivisor γ) :=
    isCanonicalDivisor_markedDivisor γ
  have hsum_pts : Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦
      ((u.1.2 : ℕ) : ℝ) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))) :=
    summable_tail_rpow_of_lt_top hlt
  have hsum_div : Summable (fun ρ : Function.support (markedDivisor γ) ↦
      (markedDivisor γ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))) :=
    summable_markedDivisor_of_summable_pts hsum_pts
  have hprod_eq : markedPoissonWeierstrassProduct p γ =
      PaperLib.Complex.divisorCanonicalProduct p (markedDivisor γ) :=
    funext fun w ↦ markedPoissonWeierstrassProduct_def p γ w
  have hmaj : ∀ R > 0, Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖} ↦
      ((u.1.2 : ℕ) : ℝ) * (2 * R ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) := by
    intro R hR
    let ιR : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖} →
        {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} :=
      fun u ↦ ⟨u.1, u.2.1, by
        intro hzero
        have hgt := u.2.2
        rw [hzero, norm_zero] at hgt
        linarith⟩
    have hinj : Function.Injective ιR := fun u₁ u₂ h ↦
      Subtype.ext (congrArg (fun v : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ u.1 ≠ 0} ↦ v.1) h)
    have hcomp := (hsum_pts.comp_injective hinj).mul_left (2 * R ^ (p + 1))
    refine hcomp.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, ιR]
    ring
  refine ⟨?_, ?_, ?_, ?_, hmaj, ?_⟩
  · rw [hprod_eq]
    exact PaperLib.Complex.differentiable_divisorCanonicalProduct hD hsum_div
  · intro z
    exact multipliable_pts_of_multipliable_divisor
      (PaperLib.Complex.multipliable_divisorCanonicalProduct hD hsum_div z)
  · intro R
    rw [hprod_eq]
    exact PaperLib.Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct hD hsum_div R
  · intro z
    rw [hprod_eq, PaperLib.Complex.analyticOrderNatAt_divisorCanonicalProduct hD hsum_div z]
    by_cases hz0 : z = 0
    · subst hz0
      rw [markedDivisor_zero, γ.mark_eq_zero_of_notMem h0]
    · exact markedDivisor_of_ne_zero γ hz0
  · intro R hR z hz
    have hz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hlog_sum : Summable (fun u : {u : ℂ × ℕ+ // u ∈ γ.1.pts ∧ 2 * R < ‖u.1‖} ↦
        ((u.1.2 : ℕ) : ℂ) * Complex.log (Complex.weierstrassFactor p (z / u.1.1))) := by
      refine Summable.of_norm_bounded (hmaj R hR) fun u ↦ ?_
      have hu_gt : 2 * R < ‖u.1.1‖ := u.2.2
      have hu_pos : 0 < ‖u.1.1‖ := by linarith
      have hdiv : ‖z / u.1.1‖ ≤ 1 / 2 := by
        rw [norm_div, div_le_iff₀ hu_pos]
        linarith
      have hlog := norm_clog_weierstrassFactor_le p hdiv
      rw [norm_mul, Complex.norm_natCast]
      have hpow : ‖z / u.1.1‖ ^ (p + 1) ≤ R ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)) := by
        rw [norm_div, div_pow, div_eq_mul_inv, Real.rpow_neg hu_pos.le]
        have hcast : (‖u.1.1‖ ^ (p + 1 : ℝ))⁻¹ = (‖u.1.1‖ ^ (p + 1))⁻¹ := by
          norm_cast
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_le _)
          (inv_nonneg.mpr (pow_nonneg hu_pos.le _))
      calc
        ((u.1.2 : ℕ) : ℝ) * ‖Complex.log (Complex.weierstrassFactor p (z / u.1.1))‖
          ≤ ((u.1.2 : ℕ) : ℝ) * (2 * ‖z / u.1.1‖ ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
        _ ≤ ((u.1.2 : ℕ) : ℝ) * (2 * (R ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ)))) := by
            gcongr
        _ = ((u.1.2 : ℕ) : ℝ) * (2 * R ^ (p + 1) * ‖u.1.1‖ ^ (-(p + 1 : ℝ))) := by ring
    have hprod := hlog_sum.hasSum.cexp
    rw [← hprod.tprod_eq]
    refine tprod_congr fun u ↦ ?_
    have hu_gt : 2 * R < ‖u.1.1‖ := u.2.2
    have hu_pos : 0 < ‖u.1.1‖ := by linarith
    have hdiv : ‖z / u.1.1‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hu_pos]
      linarith
    have hne0 : Complex.weierstrassFactor p (z / u.1.1) ≠ 0 := by
      rw [ne_eq, Complex.weierstrassFactor_eq_zero_iff]
      intro h1
      rw [h1, norm_one] at hdiv
      linarith
    dsimp only [Function.comp_apply]
    rw [Complex.exp_nat_mul, Complex.exp_log hne0]

/-! ### Section 5: Non-Vacuity Witness -/

/-- Non-vacuity witness showing that the standing hypotheses of Theorem 3.1 are satisfied by a
nontrivial non-Dirac mark distribution (`(1 / 2) • δ_1 + (1 / 2) • δ_2`) and that `MarkedConfig`
contains configurations with multiple distinct positive marks. -/
theorem exists_marked_poisson_witness :
    ∃ (μMark : Measure ℕ+) (_ : IsProbabilityMeasure μMark) (γ : MarkedConfig),
      (∫⁻ n : ℕ+, ((n : ℕ) : ℝ≥0∞) ∂μMark) < ⊤ ∧
      0 < μMark {(2 : ℕ+)} ∧
      ((1 : ℂ), (2 : ℕ+)) ∈ γ.1.pts ∧
      (Complex.I, (3 : ℕ+)) ∈ γ.1.pts ∧
      γ.mark 1 = 2 ∧
      γ.mark Complex.I = 3 := by
  let μMark : Measure ℕ+ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ+) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ+)
  have hprob : IsProbabilityMeasure μMark := by
    refine ⟨?_⟩
    simp only [μMark, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let S : Set (ℂ × ℕ+) := {((1 : ℂ), (2 : ℕ+)), (Complex.I, (3 : ℕ+))}
  have hS_fin : S.Finite := (Set.finite_singleton _).insert _
  let γ₀ : PointConfig (ℂ × ℕ+) := ⟨S, IsLocallyFiniteSet.of_finite hS_fin⟩
  have hmarked : IsMarkedConfig γ₀ := by
    rw [isMarkedConfig_def]
    refine ⟨IsLocallyFiniteSet.of_finite (hS_fin.image Prod.fst), ?_⟩
    intro x n₁ n₂ h₁ h₂
    simp only [γ₀, S, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rfl
    · exfalso
      have hre := congrArg Complex.re hx
      simp at hre
    · exfalso
      have hre := congrArg Complex.re hx
      simp at hre
    · rfl
  let γ : MarkedConfig := ⟨γ₀, hmarked⟩
  have h1 : ((1 : ℂ), (2 : ℕ+)) ∈ γ.1.pts := by simp [γ, γ₀, S]
  have hI : (Complex.I, (3 : ℕ+)) ∈ γ.1.pts := by simp [γ, γ₀, S]
  refine ⟨μMark, hprob, γ, ?_, ?_, h1, hI,
    γ.mark_eq_of_mem h1, γ.mark_eq_of_mem hI⟩
  · simp only [μMark, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ measurable_from_top]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) (by simp), ENNReal.mul_lt_top (by simp) (by simp)⟩
  · simp [μMark, Measure.dirac_apply' _ (measurableSet_singleton (2 : ℕ+))]

end Papers.arxiv_2208_00515
