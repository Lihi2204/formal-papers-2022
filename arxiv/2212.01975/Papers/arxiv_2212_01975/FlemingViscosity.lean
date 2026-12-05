module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import TauCeti.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.SkorokhodSpace.UnitInterval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Large Deviations, Fleming Semigroup Convergence, and Viscosity Comparison (`arXiv:2212.01975`)

Section 5 (§§5.1–5.3) and Appendix 1 of Pechersky, Presman, and Yambartsev (`arXiv:2212.01975`,
`1DCase_v20_2nd_revision.tex`).

## Main declarations
* §5 (`\label{d1.1}`, `\label{d1.2}`): `IsC1UnitPath`, `uniformRadiusLt`, `HasLocalLDP`,
  `HasPathLDP`, `hasPathLDP_iff_hasLDP`, `toSkorokhodOfContinuousOn`,
  `hasLocalLDP_skorokhod_of_hasLDP`.
* §5.1 (`\reff{10.1}`, `\reff{11.1}`): `flemingSemigroupN_eq_log_integral`,
  `flemingSemigroupN_zero`, `gridPoint`, `flemingGeneratorExtN`,
  `tendsto_uniform_flemingGeneratorN`, `tendsto_uniform_flemingGeneratorN_Icc`.
* §5.2: `prob_exit_Icc_eq_zero`, `exponentialCompactContainment`.
* §5.3 & Appendix 1 (`\label{subsupersolutions}`, `\label{CompP}`): `IsLiteralSubsolution`,
  `IsLiteralSupersolution`, `IsC1ZeroSubsolution`, `IsC1ZeroSupersolution`,
  `IsRepairedSubsolution`, `IsRepairedSupersolution`, `not_exists_literalViscositySupersolution`,
  `exists_C1Zero_comparison_counterexample`, `repairedComparisonPrinciple`,
  `repairedComparisonPrinciple_of_locallyLipschitzAtZero`, `exists_repaired_const_witness`,
  `exists_repaired_nonconstant_witness`.

## Formalization Notes
Definition 5.3 prints `(0, \infty]` for `[0, \infty]`, `T → \infty` for `N → \infty`, and subsets
of `\mathbf{C}_1[0, T]`. Appendix 1 Definition 5.4 over `C^1[0, 1]` admits no bounded
supersolution; restricting to `C1Zero` still breaks comparison without `u 0 ≤ v 0`. Replacing
`hamiltonian` with `hamiltonianBdry` and requiring `u 0 ≤ v 0` yields `repairedComparisonPrinciple`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_01975

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

private lemma scaled_log_mono {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X) {A B : Set X}
    (h : A ⊆ B) (N : ℕ) : (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N A) ≤
      (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B) :=
  mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono h))
    (by exact_mod_cast ((N : ℝ≥0)⁻¹).coe_nonneg)

private lemma bdd_abs_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M :=
  let ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.norm
  ⟨max M 0, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)⟩

private lemma diffAt_of_C1 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)

/-! ### 1. Local and Pathwise Large Deviation Principles (`\label{d1.1}`, `\label{d1.2}`) -/

/-- The class `\mathbf{C}_1[0, T]` of `C^1` paths on `[0, T]` taking values in `[0, 1]`. -/
def IsC1UnitPath (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, f t ∈ Set.Icc (0 : ℝ) 1
/-- Definitional expansion of `IsC1UnitPath`. -/
theorem isC1UnitPath_def (T : ℝ) (f : ℝ → ℝ) : IsC1UnitPath T f ↔
    ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, f t ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Uniform-distance neighborhood `\rho_T(f, g) < \varepsilon` guarded by strict sub-radius. -/
def uniformRadiusLt (T : ℝ) (f g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ r < ε, ∀ t ∈ Set.Icc 0 T, |f t - g t| ≤ r
/-- Definitional expansion of `uniformRadiusLt`. -/
theorem uniformRadiusLt_def (T : ℝ) (f g : ℝ → ℝ) (ε : ℝ) :
    uniformRadiusLt T f g ε ↔ ∃ r < ε, ∀ t ∈ Set.Icc 0 T, |f t - g t| ≤ r := by rfl

/-- Equivalence of `uniformRadiusLt` with `sSup` when `0 ≤ T` and `|f - g|` is bounded above. -/
theorem uniformRadiusLt_iff_sSup_lt {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ} {ε : ℝ}
    (hbdd : BddAbove ((fun t ↦ |f t - g t|) '' Set.Icc 0 T)) :
    uniformRadiusLt T f g ε ↔ sSup ((fun t ↦ |f t - g t|) '' Set.Icc 0 T) < ε :=
  have hne : ((fun t ↦ |f t - g t|) '' Set.Icc 0 T).Nonempty := ⟨|f 0 - g 0|, 0, ⟨le_rfl, hT⟩, rfl⟩
  ⟨fun ⟨r, hr, hle⟩ ↦ (csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht)).trans_lt hr,
    fun hlt ↦ ⟨_, hlt, fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩⟩⟩

/-- Local large deviation principle (`\label{d1.1}`) at speed `1 / N` along `N → \infty`. -/
def HasLocalLDP (T : ℝ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (ξ : ∀ N, ℝ≥0 → Ω N → ℝ) (rate : (ℝ → ℝ) → ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, IsC1UnitPath T f →
    Tendsto (fun ε : ℝ ↦ limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N
      {ω | uniformRadiusLt T f (fun t ↦ ξ N t.toNNReal ω) ε})) atTop) (𝓝[>] 0)
      (𝓝 (-(rate f : EReal))) ∧
    Tendsto (fun ε : ℝ ↦ liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N
      {ω | uniformRadiusLt T f (fun t ↦ ξ N t.toNNReal ω) ε})) atTop) (𝓝[>] 0)
      (𝓝 (-(rate f : EReal)))
/-- Definitional expansion of `HasLocalLDP`. -/
theorem hasLocalLDP_def (T : ℝ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (ξ : ∀ N, ℝ≥0 → Ω N → ℝ) (rate : (ℝ → ℝ) → ℝ≥0∞) :
    HasLocalLDP T P ξ rate ↔ ∀ f : ℝ → ℝ, IsC1UnitPath T f →
      Tendsto (fun ε : ℝ ↦ limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N
        {ω | uniformRadiusLt T f (fun t ↦ ξ N t.toNNReal ω) ε})) atTop) (𝓝[>] 0)
        (𝓝 (-(rate f : EReal))) ∧
      Tendsto (fun ε : ℝ ↦ liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N
        {ω | uniformRadiusLt T f (fun t ↦ ξ N t.toNNReal ω) ε})) atTop) (𝓝[>] 0)
        (𝓝 (-(rate f : EReal))) := by rfl

/-- Pathwise LDP (`\label{d1.2}`) at speed `1 / N` (corrects source typos `(0, \infty]` ->
`[0, \infty]`, `T → \infty` -> `N → \infty`, and `B` on the full path space). -/
def HasPathLDP {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (rate : X → ℝ≥0∞) : Prop :=
  LowerSemicontinuous rate ∧ ∀ B : Set X, MeasurableSet B →
    limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop ≤
      -((⨅ x ∈ closure B, rate x : ℝ≥0∞) : EReal) ∧ -((⨅ x ∈ interior B, rate x : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop
/-- Definitional expansion of `HasPathLDP`. -/
theorem hasPathLDP_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (rate : X → ℝ≥0∞) :
    HasPathLDP μ rate ↔ LowerSemicontinuous rate ∧ ∀ B : Set X, MeasurableSet B →
      limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop ≤
        -((⨅ x ∈ closure B, rate x : ℝ≥0∞) : EReal) ∧ -((⨅ x ∈ interior B, rate x : ℝ≥0∞) : EReal)
        ≤ liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N B)) atTop := by rfl

/-- Equivalence of `HasPathLDP` with `TauCeti.Probability.HasLDP` on any Borel space. -/
theorem hasPathLDP_iff_hasLDP {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (rate : X → ℝ≥0∞) :
    HasPathLDP μ rate ↔ TauCeti.Probability.HasLDP atTop (fun N : ℕ ↦ ((N : ℝ≥0))⁻¹) μ rate :=
  ⟨fun ⟨hr, hB⟩ ↦ ⟨hr, fun G hG ↦ by simpa [hG.interior_eq] using (hB G hG.measurableSet).2,
      fun F hF ↦ by simpa [hF.closure_eq] using (hB F hF.measurableSet).1⟩,
   fun h ↦ ⟨h.lowerSemicontinuous, fun B _ ↦
      ⟨(limsup_le_limsup (Eventually.of_forall fun N ↦ scaled_log_mono μ subset_closure N)).trans
          (h.upper_bound _ isClosed_closure), (h.lower_bound _ isOpen_interior).trans
          (liminf_le_liminf (Eventually.of_forall fun N ↦ scaled_log_mono μ interior_subset N))⟩⟩⟩

/-- Canonical embedding of a continuous function on `[0, 1]` into `SkorokhodD01`. -/
def toSkorokhodOfContinuousOn (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) : SkorokhodD01 :=
  SkorokhodD01.ofContinuous
    ⟨fun t : unitInterval ↦ f t.1, hf.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
/-- Definitional expansion of `toSkorokhodOfContinuousOn`. -/
theorem toSkorokhodOfContinuousOn_def (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    toSkorokhodOfContinuousOn f hf = SkorokhodD01.ofContinuous ⟨fun t : unitInterval ↦ f t.1,
      hf.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ := by rfl

private lemma exists_ball_skorokhod_subset_uniformRadiusLt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, Metric.ball (toSkorokhodOfContinuousOn f hf) η ⊆ {g : SkorokhodD01 |
      uniformRadiusLt 1 f (fun t ↦ if h : 0 ≤ t ∧ t ≤ 1 then g ⟨t, h⟩ else 0) ε} := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous
      (hf.comp_continuous continuous_subtype_val fun t ↦ t.2)) (ε / 3) (by positivity)
  refine ⟨min δ (ε / 3), lt_min hδ (by positivity), fun g hg ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm, SkorokhodD01.dist_eq] at hg
  obtain ⟨lam, hlam⟩ := exists_timeChange01_skorokhodJ1Cost_lt hg
  refine ⟨2 * ε / 3, by linarith, fun t ht ↦ ?_⟩
  let tI : unitInterval := ⟨t, ht⟩
  have h1 : |f t - f (lam tI : ℝ)| < ε / 3 := by
    rw [abs_sub_comm]; simpa [Real.dist_eq, tI] using hfδ ((abs_timeChange_sub_le_skorokhodJ1Cost
      (toSkorokhodOfContinuousOn f hf) g lam tI).trans_lt (hlam.trans_le (min_le_left _ _)))
  have h2 : |f (lam tI : ℝ) - g tI| < ε / 3 := (abs_apply_sub_le_skorokhodJ1Cost
    (toSkorokhodOfContinuousOn f hf) g lam tI).trans_lt (hlam.trans_le (min_le_right _ _))
  simp only [ht.1, ht.2, and_self, ↓reduceDIte]
  linarith only [h1, h2, abs_sub_le (f t) (f (lam tI : ℝ)) (g tI)]

/-- Any `HasLDP` on `SkorokhodD01` at speed `(N : ℝ≥0)⁻¹` induces `HasLocalLDP` on `[0, 1]`
over `IsC1UnitPath 1` paths. -/
theorem hasLocalLDP_skorokhod_of_hasLDP (μ : ℕ → Measure SkorokhodD01)
    {rate : SkorokhodD01 → ℝ≥0∞}
    (h : TauCeti.Probability.HasLDP atTop (fun N : ℕ ↦ ((N : ℝ≥0))⁻¹) μ rate) :
    HasLocalLDP 1 μ (fun _ t g ↦ if h : (t : ℝ) ≤ 1 then g ⟨t, t.2, h⟩ else 0)
      (fun f ↦ let _ := Classical.propDecidable
        if hf : ContinuousOn f (Set.Icc 0 1) then rate (toSkorokhodOfContinuousOn f hf)
        else ∞) := by
  classical
  intro f hf; have hfc := ((isC1UnitPath_def 1 f).mp hf).1.continuousOn
  set Ff := toSkorokhodOfContinuousOn f hfc
  let U : ℝ → Set SkorokhodD01 := fun ε ↦ {g : SkorokhodD01 | uniformRadiusLt 1 f
    (fun t ↦ if h : 0 ≤ t ∧ t ≤ 1 then g ⟨t, h⟩ else 0) ε}
  let S : ℝ → Set SkorokhodD01 := fun ε ↦ {g : SkorokhodD01 | uniformRadiusLt 1 f
    (fun t ↦ if h : (t.toNNReal : ℝ) ≤ 1 then g ⟨t.toNNReal, t.toNNReal.2, h⟩ else 0) ε}
  have hev : ∀ ε : ℝ, S ε = U ε := fun ε ↦ Set.ext fun g ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ by
      by_cases h1 : (t.toNNReal : ℝ) ≤ 1
      · simp only [h1, ↓reduceDIte, ht.1, ht.2, and_self]
        rw [show (⟨(t.toNNReal : ℝ), t.toNNReal.2, h1⟩ : unitInterval) = ⟨t, ht⟩ from
          Subtype.ext (Real.coe_toNNReal t ht.1)]
      · exact absurd ((Real.coe_toNNReal t ht.1).symm ▸ ht.2) h1
  let L : Set SkorokhodD01 → ℕ → EReal :=
    fun A N ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N A)
  have hlow : ∀ ε : ℝ, 0 < ε → -(rate Ff : EReal) ≤ liminf (L (U ε)) atTop := fun ε hε ↦ by
    obtain ⟨η, hη, hsub⟩ := exists_ball_skorokhod_subset_uniformRadiusLt hfc hε
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _
      (Metric.mem_ball_self hη)))).trans ((h.lower_bound _ Metric.isOpen_ball).trans
      (liminf_le_liminf (Eventually.of_forall fun N ↦ scaled_log_mono μ hsub N)))
  have hup : ∀ ε : ℝ, 0 < ε → limsup (L (U ε)) atTop ≤
      -((⨅ g ∈ Metric.closedBall Ff ε, rate g : ℝ≥0∞) : EReal) := fun ε _ ↦
    have hsub : U ε ⊆ Metric.closedBall Ff ε := fun g ⟨_, hr, hle⟩ ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact (dist_le_sup_abs Ff g ((abs_nonneg _).trans (hle 0 ⟨le_rfl, zero_le_one⟩))
        fun t ↦ by simpa [Ff, toSkorokhodOfContinuousOn, t.2.1, t.2.2] using hle t.1 t.2).trans
        hr.le
    (limsup_le_limsup (Eventually.of_forall fun N ↦ scaled_log_mono μ hsub N)).trans
      (h.upper_bound _ Metric.isClosed_closedBall)
  have hup_tend : Tendsto (fun ε : ℝ ↦ ((⨅ g ∈ Metric.closedBall Ff ε, rate g : ℝ≥0∞) : EReal))
      (𝓝[>] 0) (𝓝 (rate Ff : EReal)) := tendsto_order.mpr ⟨fun a ha ↦ by
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact eventually_nhdsWithin_of_forall fun _ _ ↦ ha0.trans_le (EReal.coe_ennreal_nonneg _)
    · lift a to ℝ≥0∞ using ha0
      obtain ⟨b, hab, hb⟩ := exists_between (EReal.coe_ennreal_lt_coe_ennreal_iff.1 ha)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (h.lowerSemicontinuous.isOpen_preimage b) Ff hb
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε; rw [EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact hab.trans_le (le_iInf₂ fun g hg ↦ (hball (lt_of_le_of_lt hg hε.2)).le),
    fun a ha ↦ eventually_nhdsWithin_of_forall fun ε hε ↦ (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (biInf_le _ (Metric.mem_closedBall_self hε.le))).trans_lt ha⟩
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hfc)]
  change Tendsto (fun ε ↦ limsup (L (S ε)) atTop) _ _ ∧
    Tendsto (fun ε ↦ liminf (L (S ε)) atTop) _ _; simp_rw [hev]
  have hle : (fun _ : ℝ ↦ -(rate Ff : EReal)) ≤ᶠ[𝓝[>] 0] fun ε ↦ liminf (L (U ε)) atTop :=
    eventually_nhdsWithin_of_forall fun _ hε ↦ hlow _ hε
  have hmid : (fun ε ↦ liminf (L (U ε)) atTop) ≤ᶠ[𝓝[>] 0] fun ε ↦ limsup (L (U ε)) atTop :=
    Eventually.of_forall fun _ ↦ liminf_le_limsup
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend.neg
      (hle.trans hmid) (eventually_nhdsWithin_of_forall hup),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend.neg
      hle (hmid.trans (eventually_nhdsWithin_of_forall hup))⟩

/-! ### 2. Fleming Semigroup and Uniform Generator Convergence (`\reff{10.1}`, `\reff{11.1}`) -/

/-- Logarithmic expectation formula (`\reff{10.1}`) for the discrete Fleming semigroup. -/
theorem flemingSemigroupN_eq_log_integral {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → Fin N} {m₀ : Fin N} (lam : ℝ) (t : ℝ≥0) (f : ℝ → ℝ)
    (hX : IsMarkovJumpProcess P X (Measure.dirac m₀) (birthDeathQ N lam)) :
    flemingSemigroupN N lam t f m₀ =
      (1 / (N : ℝ)) * Real.log (∫ ω, Real.exp ((N : ℝ) * f (scaledState (X t ω))) ∂P) := by
  rw [flemingSemigroupN_def, hX.integral_eval_eq t fun j ↦ Real.exp ((N : ℝ) * f (scaledState j))]
  congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single m₀ (fun _ _ hi ↦ by simp [measureReal_def, Measure.dirac_apply',
    Ne.symm hi]) (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]; simp [measureReal_def]

/-- At time `t = 0`, `flemingSemigroupN N lam 0 f m₀ = f (scaledState m₀)`. -/
@[simp] theorem flemingSemigroupN_zero {N : ℕ} (lam : ℝ) (f : ℝ → ℝ) (m₀ : Fin N) :
    flemingSemigroupN N lam 0 f m₀ = f (scaledState m₀) := by
  rw [flemingSemigroupN_def, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, Finset.sum_eq_single
    m₀ (fun _ _ hj ↦ by simp [hj.symm]) (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]
  simp [Real.log_exp]; field_simp [(Nat.cast_pos.mpr m₀.pos).ne']

/-- Nearest lower grid point `gridPoint N hN x : Fin N` approximating `x ∈ [0, 1]`. -/
def gridPoint (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N := ⟨min (N - 1) ⌊(N : ℝ) * x⌋₊, by omega⟩
/-- Definitional expansion of `gridPoint`. -/
theorem gridPoint_def (N : ℕ) (hN : 0 < N) (x : ℝ) :
    gridPoint N hN x = ⟨min (N - 1) ⌊(N : ℝ) * x⌋₊, by omega⟩ := by rfl

/-- Approximation error `|scaledState (gridPoint N hN x) - x| ≤ 1 / N` for `x ∈ [0, 1]`. -/
theorem abs_scaledState_gridPoint_sub_le {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |scaledState (gridPoint N hN x) - x| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [scaledState_apply, show (gridPoint N hN x).1 = min (N - 1) ⌊(N : ℝ) * x⌋₊ from rfl]
  by_cases hle : ⌊(N : ℝ) * x⌋₊ ≤ N - 1
  · rw [min_eq_right hle]
    have hlow : x < ((⌊(N : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / N := by
      rw [lt_div_iff₀ hNpos, mul_comm]; push_cast; exact Nat.lt_floor_add_one _
    have hup : ((⌊(N : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / N ≤ x + 1 / N := by
      rw [div_le_iff₀ hNpos]; push_cast; linarith [Nat.floor_le (mul_nonneg hNpos.le hx.1),
        show (x + 1 / (N : ℝ)) * N = (N : ℝ) * x + 1 by field_simp [hNpos.ne']]
    rw [abs_of_nonneg (by linarith only [hlow])]; linarith only [hup]
  · have hx1 : x = 1 := le_antisymm hx.2 ((le_mul_iff_one_le_right hNpos).mp ((Nat.cast_le.mpr
      (by omega : N ≤ ⌊(N : ℝ) * x⌋₊)).trans (Nat.floor_le (mul_nonneg hNpos.le hx.1))))
    rw [min_eq_left (by omega), hx1, show ((N - 1 + 1 : ℕ) : ℝ) / N = 1 by
      rw [Nat.sub_add_cancel hN, div_self hNpos.ne'], sub_self, abs_zero]; positivity

/-- Extension of `flemingGeneratorN N lam f` to `[0, 1]` via `gridPoint`. -/
def flemingGeneratorExtN (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if hN : 0 < N then flemingGeneratorN N lam f (gridPoint N hN x) else 0
/-- Definitional expansion of `flemingGeneratorExtN`. -/
theorem flemingGeneratorExtN_def (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    flemingGeneratorExtN N lam f x =
      if hN : 0 < N then flemingGeneratorN N lam f (gridPoint N hN x) else 0 := by rfl

private lemma derivWithin_Icc_eq_deriv {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin f (Set.Icc 0 1) x = deriv f x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

private lemma mvt_grid_step {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) {a b : ℝ} (hab : a < b) (hba : b - a = 1 / (N : ℝ))
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, (N : ℝ) * (f b - f a) = derivWithin f (Set.Icc 0 1) ξ ∧
      |ξ - a| ≤ 1 / (N : ℝ) ∧ |ξ - b| ≤ 1 / (N : ℝ) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab
    (hf.continuousOn.mono fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩)
    fun t ht ↦ (diffAt_of_C1 hf ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).differentiableWithinAt
  have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hξ.1, hξ.2.trans_le hb⟩
  refine ⟨ξ, Ioo_subset_Icc_self hξ_Ioo, ?_,
    by rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith only [hξ.1, hξ.2, hba],
    by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.2)]; linarith only [hξ.1, hξ.2, hba]⟩
  rw [derivWithin_Icc_eq_deriv hξ_Ioo, hslope, hba]; field_simp [(Nat.cast_pos.mpr hN).ne']

private lemma flemingGeneratorN_sub_limitingOp_bound {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam : 0 ≤ lam) {f : ℝ → ℝ} (hf : C1Zero f)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin f (Set.Icc 0 1) x| ≤ M) (m : Fin N) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ ∈ Set.Icc (0 : ℝ) 1 ∧ ξ₂ ∈ Set.Icc (0 : ℝ) 1 ∧
      |ξ₁ - scaledState m| ≤ 1 / (N : ℝ) ∧ |ξ₂ - scaledState m| ≤ 1 / (N : ℝ) ∧
      |flemingGeneratorN N lam f m - limitingOp lam f (scaledState m)| ≤
        lam * |Real.exp (derivWithin f (Set.Icc 0 1) ξ₁) -
          Real.exp (derivWithin f (Set.Icc 0 1) (scaledState m))| +
        lam * |Real.exp (-derivWithin f (Set.Icc 0 1) ξ₂) -
          Real.exp (-derivWithin f (Set.Icc 0 1) (scaledState m))| +
        lam * (Real.exp M + 1) / N := by
  have hC1 := ((C1Zero_def f).mp hf).1; have hf1 := ((C1Zero_def f).mp hf).2
  set x := scaledState m; set g := derivWithin f (Set.Icc 0 1)
  have hx_mem := scaledState_mem_Icc hN m; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : ∀ A B : ℝ, |lam * x * (A - 1) - lam * x * (B - 1)| ≤ lam * |A - B| := fun A B ↦ by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (mul_nonneg hlam hx_mem.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlam hx_mem.2) (abs_nonneg _)
  rw [limitingOp_apply, flemingGeneratorN_eq, hamiltonian_def,
    show lam * x * (Real.exp (g x) + Real.exp (-g x) - 2) =
      lam * x * (Real.exp (g x) - 1) + lam * x * (Real.exp (-g x) - 1) by ring]
  let t1 := if hup : m.1 + 1 < N then lam * x * (Real.exp ((N : ℝ) *
    (f (scaledState ⟨m.1 + 1, hup⟩) - f x)) - 1) else 0
  let t2 := if _hdn : 0 < m.1 then lam * x * (Real.exp ((N : ℝ) *
    (f (scaledState ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩) - f x)) - 1) else 0
  have hup : ∃ ξ₁ ∈ Set.Icc (0 : ℝ) 1, |ξ₁ - x| ≤ 1 / (N : ℝ) ∧
      |t1 - lam * x * (Real.exp (g x) - 1)| ≤ lam * |Real.exp (g ξ₁) - Real.exp (g x)| := by
    by_cases hm : m.1 + 1 < N
    · have hxeq : scaledState ⟨m.1 + 1, hm⟩ = x + 1 / N := by simp [x, scaledState_apply]; ring
      obtain ⟨ξ₁, h1, hg1, hxa, _⟩ := mvt_grid_step hN hC1 (lt_add_of_pos_right x
        (one_div_pos.mpr hNpos)) (by ring) hx_mem.1 (hxeq ▸ scaledState_le_one _)
      exact ⟨ξ₁, h1, hxa, by simp only [t1, hm, ↓reduceDIte, hxeq, hg1]; exact hscale _ _⟩
    · have hx1 : x = 1 := by simp [x, scaledState_apply, show m.1 + 1 = N by omega, hNpos.ne']
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hx1], by simp [t1, hm, hx1, hf1, g]⟩
  have hdn : ∃ ξ₂ ∈ Set.Icc (0 : ℝ) 1, |ξ₂ - x| ≤ 1 / (N : ℝ) ∧
      |t2 - lam * x * (Real.exp (-g x) - 1)| ≤
        lam * |Real.exp (-g ξ₂) - Real.exp (-g x)| + lam * (Real.exp M + 1) / N := by
    by_cases hm : 0 < m.1
    · have hxeq : scaledState ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ = x - 1 / N := by
        simp only [x, scaledState_apply, Nat.sub_add_cancel hm]; push_cast; ring
      obtain ⟨ξ₂, h2, hg2, _, hxb⟩ := mvt_grid_step hN hC1 (sub_lt_self x
        (one_div_pos.mpr hNpos)) (by ring) (hxeq ▸ (scaledState_pos hN _).le) hx_mem.2
      refine ⟨ξ₂, h2, hxb, ?_⟩
      simp only [t2, hm, ↓reduceDIte, hxeq,
        show (N : ℝ) * (f (x - 1 / N) - f x) = -g ξ₂ by linarith only [hg2]]
      exact (hscale _ _).trans (le_add_of_nonneg_right (by positivity))
    · have hx_1N : x = 1 / N := by simp [x, scaledState_apply, show m.1 = 0 by omega]
      have hexp : |Real.exp (-g (1 / N)) - 1| ≤ Real.exp M + 1 := (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            exact (neg_le_abs _).trans (hM _ (hx_1N ▸ hx_mem))) (by simp))
      refine ⟨x, hx_mem, by simp, ?_⟩
      simp only [t2, hm, ↓reduceDIte, zero_sub, abs_neg, hx_1N, abs_mul,
        abs_of_nonneg (mul_nonneg hlam (one_div_nonneg.mpr hNpos.le))]
      exact le_add_of_nonneg_of_le (mul_nonneg hlam (abs_nonneg _))
        ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring))
  obtain ⟨ξ₁, h1, hd1, hb1⟩ := hup; obtain ⟨ξ₂, h2, hd2, hb2⟩ := hdn
  refine ⟨ξ₁, ξ₂, h1, h2, hd1, hd2, ?_⟩
  rw [show t1 + t2 - (lam * x * (Real.exp (g x) - 1) + lam * x * (Real.exp (-g x) - 1)) =
    (t1 - lam * x * (Real.exp (g x) - 1)) + (t2 - lam * x * (Real.exp (-g x) - 1)) by ring]
  linarith only [abs_add_le (t1 - lam * x * (Real.exp (g x) - 1))
    (t2 - lam * x * (Real.exp (-g x) - 1)), hb1, hb2]

/-- Uniform Fleming generator convergence (`\reff{11.1}`) on `Fin N` for `f ∈ C1Zero`. -/
theorem tendsto_uniform_flemingGeneratorN {lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℝ}
    (hf : C1Zero f) :
    Tendsto (fun N : ℕ ↦ ⨆ m : Fin N,
      |flemingGeneratorN N lam f m - limitingOp lam f (scaledState m)|) atTop (𝓝 0) := by
  have hg_cont := ((C1Zero_def f).mp hf).1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
    le_rfl
  obtain ⟨M, hM⟩ := bdd_abs_Icc hg_cont; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁, huc1⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.rexp) (ε / (3 * (lam + 1)))
    (by positivity)
  obtain ⟨δ₂, hδ₂, huc2⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.neg.rexp) (ε / (3 * (lam + 1)))
    (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / min δ₁ δ₂) (3 * (lam * (Real.exp M + 1) + 1) / ε))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (by omega : N₀ ≤ N))
  have h1N_lt : 1 / (N : ℝ) < min δ₁ δ₂ := (div_lt_iff₀ hN_real).mpr (by
    linarith [(div_lt_iff₀ (lt_min hδ₁ hδ₂)).mp (lt_of_le_of_lt (le_max_left _ _) hN_gt)])
  have htail_lt : lam * (Real.exp M + 1) / N < ε / 3 := by
    have h2 := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hN_gt)
    rw [div_lt_iff₀ hN_real]; nlinarith only [h2, show 0 ≤ lam * (Real.exp M + 1) by positivity]
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hbd_sup : ⨆ m : Fin N, |flemingGeneratorN N lam f m - limitingOp lam f (scaledState m)| ≤
      2 * ε / 3 + lam * (Real.exp M + 1) / N := ciSup_le fun m ↦ by
    obtain ⟨ξ₁, ξ₂, hξ₁m, hξ₂m, hξ₁d, hξ₂d, hbd⟩ :=
      flemingGeneratorN_sub_limitingOp_bound hN_pos hlam hf hM m
    have he1 := huc1 ξ₁ hξ₁m (scaledState m) (scaledState_mem_Icc hN_pos m)
      ((hξ₁d.trans_lt h1N_lt).trans_le (min_le_left _ _))
    have he2 := huc2 ξ₂ hξ₂m (scaledState m) (scaledState_mem_Icc hN_pos m)
      ((hξ₂d.trans_lt h1N_lt).trans_le (min_le_right _ _))
    simp only [Real.dist_eq, Pi.neg_apply] at he1 he2
    have hmul : lam * (ε / (3 * (lam + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hε]
    linarith only [hbd, hmul, mul_le_mul_of_nonneg_left he1.le hlam,
      mul_le_mul_of_nonneg_left he2.le hlam]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  linarith only [hbd_sup, htail_lt]

/-- Uniform Fleming generator convergence (`\reff{11.1}`) extended to `[0, 1]` via `gridPoint`. -/
theorem tendsto_uniform_flemingGeneratorN_Icc {lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℝ}
    (hf : C1Zero f) :
    Tendsto (fun N : ℕ ↦ ⨆ x : Set.Icc (0 : ℝ) 1,
      |flemingGeneratorExtN N lam f x.1 - limitingOp lam f x.1|) atTop (𝓝 0) := by
  have hg_cont := ((C1Zero_def f).mp hf).1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
    le_rfl
  have hH_cont : ContinuousOn (limitingOp lam f) (Set.Icc 0 1) :=
    ((continuousOn_const.mul continuousOn_id).mul
      ((hg_cont.rexp.add hg_cont.neg.rexp).sub continuousOn_const)).congr
      fun _ _ ↦ by rw [limitingOp_apply, hamiltonian_def]; rfl
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_uniform_flemingGeneratorN hlam hf))
    (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, huc'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hH_cont) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ); refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have h1N_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by
    linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (by omega : N₂ ≤ N)))])
  have hsup_disc : ⨆ m : Fin N, |flemingGeneratorN N lam f m - limitingOp lam f (scaledState m)| <
      ε / 2 := by
    have hd := hN₁ N (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hd
  have hbd : ⨆ x : Set.Icc (0 : ℝ) 1, |flemingGeneratorExtN N lam f x.1 - limitingOp lam f x.1| ≤
      (⨆ m : Fin N, |flemingGeneratorN N lam f m - limitingOp lam f (scaledState m)|) + ε / 2 :=
    ciSup_le fun x ↦ by
      set m := gridPoint N hN_pos x.1
      have he := huc' (scaledState m) (scaledState_mem_Icc hN_pos m) x.1 x.2
        ((abs_scaledState_gridPoint_sub_le hN_pos x.2).trans_lt h1N_lt)
      rw [Real.dist_eq] at he
      have hle := le_ciSup (Finite.bddAbove_range (fun k : Fin N ↦
        |flemingGeneratorN N lam f k - limitingOp lam f (scaledState k)|)) m
      rw [flemingGeneratorExtN_def, dite_eq_left_of_eq_true (eq_true hN_pos)]
      linarith only [he, hle, abs_sub_le (flemingGeneratorN N lam f m)
        (limitingOp lam f (scaledState m)) (limitingOp lam f x.1)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  linarith only [hbd, hsup_disc]

/-! ### 3. Exponential Compact Containment (Section 5.2) -/

/-- The exit event `{ω | ∃ t ∈ [0, T], scaledState (X t ω) ∉ [0, 1]}` has probability `0`. -/
theorem prob_exit_Icc_eq_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin N) (T : ℝ≥0) :
    P {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, scaledState (X t ω) ∉ Set.Icc (0 : ℝ) 1} = 0 := by
  rw [show {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, scaledState (X t ω) ∉ Set.Icc (0 : ℝ) 1} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
      not_not]; exact fun t _ ↦ scaledState_mem_Icc (X t ω).pos (X t ω), measure_empty]

/-- Exponential compact containment (§5.2) on `K = Set.Icc (0 : ℝ) 1`. -/
theorem exponentialCompactContainment {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (X : ∀ N, ℝ≥0 → Ω N → Fin N) (T : ℝ≥0) (a : ℝ) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ∧ (∀ N t ω, scaledState (X N t ω) ∈ K) ∧
      limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N {ω | ∃ t ∈ Set.Icc
        (0 : ℝ≥0) T, scaledState (X N t ω) ∉ K})) atTop ≤ (-a : EReal) := by
  refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, Subset.rfl,
    fun N t ω ↦ scaledState_mem_Icc (X N t ω).pos (X N t ω), ?_⟩
  have hev : (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N {ω | ∃ t ∈ Set.Icc
      (0 : ℝ≥0) T, scaledState (X N t ω) ∉ Set.Icc 0 1})) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with N hN; rw [prob_exit_Icc_eq_zero, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by simp; omega))
  rw [limsup_congr hev, limsup_const_bot]; exact bot_le

/-! ### 4. Viscosity Solutions, Appendix 1 Errata Disproofs, and Repaired Comparison Principle -/

/-- Boundedness of `u` on `[0, 1]`. -/
def IsBoundedOnIcc (u : ℝ → ℝ) : Prop := ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B
/-- Definitional expansion of `IsBoundedOnIcc`. -/
theorem isBoundedOnIcc_def (u : ℝ → ℝ) :
    IsBoundedOnIcc u ↔ ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ B := by rfl

/-- Literal viscosity subsolution (`\label{subsupersolutions}`) for `φ ∈ C^1[0, 1]`. -/
def IsLiteralSubsolution (lam beta : ℝ) (h u : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧ ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x) (Set.Icc 0 1) x₀ →
      u x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0
/-- Definitional expansion of `IsLiteralSubsolution`. -/
theorem isLiteralSubsolution_def (lam beta : ℝ) (h u : ℝ → ℝ) :
    IsLiteralSubsolution lam beta h u ↔ IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧
      ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x)
        (Set.Icc 0 1) x₀ → u x₀ - beta * hamiltonian lam x₀
          (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0 := by rfl

/-- Literal viscosity supersolution (`\label{subsupersolutions}`) for `φ ∈ C^1[0, 1]`. -/
def IsLiteralSupersolution (lam beta : ℝ) (h v : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧ ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x) (Set.Icc 0 1) x₀ →
      v x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0
/-- Definitional expansion of `IsLiteralSupersolution`. -/
theorem isLiteralSupersolution_def (lam beta : ℝ) (h v : ℝ → ℝ) :
    IsLiteralSupersolution lam beta h v ↔ IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧
      ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x)
        (Set.Icc 0 1) x₀ → v x₀ - beta * hamiltonian lam x₀
          (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0 := by rfl

/-- `C1Zero`-restricted viscosity subsolution using `C1Zero φ` and `derivWithin`. -/
def IsC1ZeroSubsolution (lam beta : ℝ) (h u : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧ ∀ φ, C1Zero φ →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x) (Set.Icc 0 1) x₀ →
      u x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0
/-- Definitional expansion of `IsC1ZeroSubsolution`. -/
theorem isC1ZeroSubsolution_def (lam beta : ℝ) (h u : ℝ → ℝ) :
    IsC1ZeroSubsolution lam beta h u ↔ IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧
      ∀ φ, C1Zero φ → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x) (Set.Icc 0 1) x₀ →
        u x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0 := by rfl

/-- `C1Zero`-restricted viscosity supersolution using `C1Zero φ` and `derivWithin`. -/
def IsC1ZeroSupersolution (lam beta : ℝ) (h v : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧ ∀ φ, C1Zero φ →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x) (Set.Icc 0 1) x₀ →
      v x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0
/-- Definitional expansion of `IsC1ZeroSupersolution`. -/
theorem isC1ZeroSupersolution_def (lam beta : ℝ) (h v : ℝ → ℝ) :
    IsC1ZeroSupersolution lam beta h v ↔ IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧
      ∀ φ, C1Zero φ → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x) (Set.Icc 0 1) x₀ →
        v x₀ - beta * hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0 := by rfl

/-- Repaired viscosity subsolution using `φ ∈ C^1[0, 1]` and `hamiltonianBdry`. -/
def IsRepairedSubsolution (lam beta : ℝ) (h u : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧ ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x) (Set.Icc 0 1) x₀ →
      u x₀ - beta * hamiltonianBdry lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0
/-- Definitional expansion of `IsRepairedSubsolution`. -/
theorem isRepairedSubsolution_def (lam beta : ℝ) (h u : ℝ → ℝ) :
    IsRepairedSubsolution lam beta h u ↔ IsBoundedOnIcc u ∧ UpperSemicontinuousOn u (Set.Icc 0 1) ∧
      ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun x ↦ u x - φ x)
        (Set.Icc 0 1) x₀ → u x₀ - beta * hamiltonianBdry lam x₀
          (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≤ 0 := by rfl

/-- Repaired viscosity supersolution using `φ ∈ C^1[0, 1]` and `hamiltonianBdry`. -/
def IsRepairedSupersolution (lam beta : ℝ) (h v : ℝ → ℝ) : Prop :=
  IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧ ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) →
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x) (Set.Icc 0 1) x₀ →
      v x₀ - beta * hamiltonianBdry lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0
/-- Definitional expansion of `IsRepairedSupersolution`. -/
theorem isRepairedSupersolution_def (lam beta : ℝ) (h v : ℝ → ℝ) :
    IsRepairedSupersolution lam beta h v ↔
      IsBoundedOnIcc v ∧ LowerSemicontinuousOn v (Set.Icc 0 1) ∧
      ∀ φ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (fun x ↦ v x - φ x)
        (Set.Icc 0 1) x₀ → v x₀ - beta * hamiltonianBdry lam x₀
          (derivWithin φ (Set.Icc 0 1) x₀) - h x₀ ≥ 0 := by rfl

/-- Appendix 1 Erratum 1 disproof: for any `0 < lam`, `0 < beta`, and `h` continuous on `[0, 1]`,
no bounded literal viscosity supersolution (`\label{subsupersolutions}`) exists over `C^1[0, 1]`. -/
theorem not_exists_literalViscositySupersolution {lam beta : ℝ} (hlam : 0 < lam)
    (hbeta : 0 < beta) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ¬ ∃ v : ℝ → ℝ, IsLiteralSupersolution lam beta h v := by
  rintro ⟨v, ⟨B, hB⟩, hv_lsc, hv_sup⟩; obtain ⟨M, hM⟩ := bdd_abs_Icc hh
  set K : ℝ := max (4 * |B| + 2) (1 + 2 * (|B| + M + 1) / (beta * lam))
  let φ : ℝ → ℝ := fun x ↦ K * x
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc 0 1) := (contDiff_const.mul contDiff_id).contDiffOn
  obtain ⟨x₀, hx₀, hmin⟩ := (hv_lsc.add hφ_c1.continuousOn.neg.lowerSemicontinuousOn).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  have hx₀_gt : 1 / 2 < x₀ := by
    by_contra hle; push Not at hle
    have hmin1 := hmin ⟨zero_le_one, le_rfl⟩; rw [Set.mem_ofPred_eq] at hmin1
    dsimp only [φ] at hmin1; simp only [Pi.neg_apply] at hmin1
    nlinarith [(abs_le.mp (hB x₀ hx₀)).1, (abs_le.mp (hB 1 ⟨zero_le_one, le_rfl⟩)).2,
      le_max_left (4 * |B| + 2) (1 + 2 * (|B| + M + 1) / (beta * lam)), le_abs_self B, neg_abs_le B]
  have hder : derivWithin φ (Set.Icc 0 1) x₀ = K :=
    ((hasDerivAt_id x₀).const_mul K |>.congr_deriv (mul_one K)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x₀ hx₀)
  have hK1 : 1 ≤ K := le_trans (by linarith [abs_nonneg B]) (le_max_left _ _)
  have hH_lb : (lam / 2) * (K - 1) ≤ hamiltonian lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) := by
    rw [hder, hamiltonian_apply]
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp K, Real.exp_pos (-K)])
        (mul_nonneg hlam.le hx₀.1))
  have hbeta_lb : |B| + M + 1 ≤ beta * (lam / 2 * (K - 1)) := by
    have h1 := (div_le_iff₀ (mul_pos hbeta hlam)).mp (by
      linarith [le_max_right (4 * |B| + 2) (1 + 2 * (|B| + M + 1) / (beta * lam))] :
        2 * (|B| + M + 1) / (beta * lam) ≤ K - 1); linarith only [h1]
  linarith only [hv_sup φ hφ_c1 x₀ hx₀ hmin, (abs_le.mp (hB x₀ hx₀)).2, (abs_le.mp (hM x₀ hx₀)).1,
    le_abs_self B, hbeta_lb, mul_le_mul_of_nonneg_left hH_lb hbeta.le]

private lemma counterexample_u_continuousOn :
    ContinuousOn (fun x ↦ if x ≤ 0 then (1 : ℝ) / 10 else 1 / 10 + x * (1 + Real.log (10 / x)))
      (Set.Icc 0 1) := by
  let u : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 / 10 else 1 / 10 + x * (1 + Real.log (10 / x))
  change ContinuousOn u (Set.Icc 0 1); intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have h0 : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[𝓝[>] 0] fun t ↦ t * (1 + Real.log (10 / t)) :=
      Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ mul_nonneg ht.1.le (by
        linarith [Real.log_nonneg ((one_le_div ht.1).mpr (by linarith [ht.2] : t ≤ (10 : ℝ)))])
    have hhi : (fun t : ℝ ↦ t * (1 + Real.log (10 / t))) ≤ᶠ[𝓝[>] 0]
        fun t ↦ t + 2 * Real.sqrt (10 * t) :=
      Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        have h10p : (0 : ℝ) < 10 / t := div_pos (by norm_num) ht.1
        have hsq : Real.log (10 / t) = 2 * Real.log (Real.sqrt (10 / t)) := by
          nth_rw 1 [← Real.mul_self_sqrt h10p.le]
          rw [Real.log_mul (Real.sqrt_pos.mpr h10p).ne' (Real.sqrt_pos.mpr h10p).ne', two_mul]
        have hle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h10p)
        have hmul : t * Real.sqrt (10 / t) = Real.sqrt (10 * t) := by
          rw [← Real.sqrt_sq (mul_nonneg ht.1.le (Real.sqrt_nonneg _)), mul_pow,
            Real.sq_sqrt h10p.le]; congr 1; field_simp [ht.1.ne']
        nlinarith [ht.1]
    have hcont_hi : Continuous (fun t : ℝ ↦ t + 2 * Real.sqrt (10 * t)) := by fun_prop
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ ↦ t + 2 * Real.sqrt (10 * t)) (𝓝[>] 0) (𝓝 0) by
        simpa using (hcont_hi.tendsto 0).mono_left nhdsWithin_le_nhds) h0 hhi
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, htd⟩ := (Metric.tendsto_nhdsWithin_nhds.mp ht) ε hε
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩; rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simpa [u, Real.dist_eq] using hε
    · simpa [u, not_le.mpr hy0, Real.dist_eq] using htd hy0 hyd
  · refine ((continuousAt_const (y := (1 / 10 : ℝ))).add (continuousAt_id.mul
      ((continuousAt_const (y := (1 : ℝ))).add
        (((continuousAt_const (y := (10 : ℝ))).div continuousAt_id hx0.ne').log
          (div_pos (by norm_num) hx0).ne')))).continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono (inter_mem_nhdsWithin _ (Ioi_mem_nhds hx0)) fun y hy ↦ by
        dsimp only [u]; simp only [not_le.mpr hy.2, ↓reduceIte, Pi.add_apply, Pi.mul_apply,
          Pi.div_apply, id_eq])
      (by dsimp only [u]; simp only [not_le.mpr hx0, ↓reduceIte, Pi.add_apply, Pi.mul_apply,
        Pi.div_apply, id_eq])

private lemma counterexample_u_sub :
    IsC1ZeroSubsolution 1 1 (fun x ↦ 10 * x)
      (fun x ↦ if x ≤ 0 then (1 : ℝ) / 10 else 1 / 10 + x * (1 + Real.log (10 / x))) := by
  let u : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 / 10 else 1 / 10 + x * (1 + Real.log (10 / x))
  change IsC1ZeroSubsolution 1 1 (fun x ↦ 10 * x) u
  refine ⟨⟨11, fun x hx ↦ ?_⟩, counterexample_u_continuousOn.upperSemicontinuousOn,
    fun φ hφ x₀ hx₀ hmax ↦ ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0; · norm_num [u]
    · dsimp only [u]; simp only [not_le.mpr hx0, ↓reduceIte]
      have hlog_nn := Real.log_nonneg ((one_le_div hx0).mpr (by linarith [hx.2] : x ≤ (10 : ℝ)))
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 10) hx0)
      have h1 := (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (10 / x) ≤ 10 / x)
        hx0.le).trans_eq (mul_div_cancel₀ 10 hx0.ne')
      rw [abs_of_nonneg (by positivity)]; linarith only [h1]
  · rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
    · exfalso; have hC1 := ((C1Zero_def φ).mp hφ).1; obtain ⟨M, hM⟩ := bdd_abs_Icc
        (hC1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
      let δ : ℝ := min (1 / 2) (10 * Real.exp (-(M + 2)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (mul_pos (by norm_num) (Real.exp_pos _))
      have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hsub : Set.Icc 0 δ ⊆ Set.Icc 0 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans hδ1⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hδ0 (hC1.continuousOn.mono hsub)
        fun t ht ↦ (diffAt_of_C1 hC1 ⟨ht.1, ht.2.trans_le hδ1⟩).differentiableWithinAt
      rw [sub_zero] at hslope
      have hφ_bd : φ δ - φ 0 ≤ M * δ := (div_le_iff₀ hδ0).mp (by
        rw [← hslope, ← derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 (hξ.2.trans_le hδ1))]
        exact (abs_le.mp (hM ξ (hsub (Ioo_subset_Icc_self hξ)))).2)
      have hlog_lb : M + 2 ≤ Real.log (10 / δ) := (Real.le_log_iff_exp_le
        (div_pos (by norm_num) hδ0)).mpr ((le_div_iff₀ hδ0).mpr ((mul_le_mul_of_nonneg_left
          (min_le_right _ _) (Real.exp_pos _).le).trans_eq (by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])))
      have hmax0 := hmax ⟨hδ0.le, hδ1⟩; rw [Set.mem_ofPred_eq] at hmax0
      dsimp only [u] at hmax0; simp only [not_le.mpr hδ0, le_rfl, ↓reduceIte] at hmax0
      nlinarith only [hδ0, hφ_bd, hlog_lb, hmax0]
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx1
      · have hH_nn := hamiltonian_nonneg zero_le_one zero_le_one (derivWithin φ (Set.Icc 0 1) 1)
        have hlog10 : Real.log 10 < 3 := Real.log_lt_iff_lt_exp (by norm_num) |>.mpr (by
          have h3 := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
            (by norm_num : (0 : ℝ) ≤ 2.7) (by norm_num : 3 ≠ 0)
          rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h3])
        dsimp only [u]; simp only [not_le.mpr zero_lt_one, ↓reduceIte, div_one]
        linarith only [hH_nn, hlog10]
      · have hdφ := diffAt_of_C1 ((C1Zero_def φ).mp hφ).1 ⟨hx0, hx1⟩
        have hdf : HasDerivAt (fun z ↦ 1 / 10 + z * (1 + Real.log 10 - Real.log z))
            (Real.log (10 / x₀)) x₀ := by
          convert ((hasDerivAt_id x₀).mul ((hasDerivAt_const x₀ (1 + Real.log 10)).sub
            (Real.hasDerivAt_log hx0.ne'))).const_add (1 / 10) using 1
          · ext z; simp
          · simp only [Pi.sub_apply, id_eq]; rw [Real.log_div (by norm_num) hx0.ne']
            field_simp [hx0.ne']; ring
        have hdu : HasDerivAt u (Real.log (10 / x₀)) x₀ := hdf.congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hx0) fun z hz ↦ by
            have hz0 : 0 < z := Set.mem_Ioi.mp hz; dsimp only [u]
            simp only [not_le.mpr hz0, ↓reduceIte, Real.log_div (by norm_num : (10 : ℝ) ≠ 0)
              hz0.ne']; ring)
        have hder_eq : derivWithin φ (Set.Icc 0 1) x₀ = Real.log (10 / x₀) := by
          rw [derivWithin_Icc_eq_deriv ⟨hx0, hx1⟩]
          linarith only
            [(hmax.isLocalMax (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero (hdu.sub hdφ.hasDerivAt)]
        have hH_val : hamiltonian 1 x₀ (derivWithin φ (Set.Icc 0 1) x₀) =
            10 + x₀ ^ 2 / 10 - 2 * x₀ := by
          rw [hder_eq, hamiltonian_apply, Real.exp_log (div_pos (by norm_num) hx0), Real.exp_neg,
            Real.exp_log (div_pos (by norm_num) hx0)]; field_simp [hx0.ne']
        have hlog_bd : Real.log (10 / x₀) ≤ 5 / x₀ := by
          rw [show (10 : ℝ) / x₀ = 2 * (5 / x₀) by ring,
            Real.log_mul (by norm_num) (div_pos (by norm_num) hx0).ne']
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 5) hx0)]
        have hxlog : x₀ * Real.log (10 / x₀) ≤ 5 :=
          (mul_le_mul_of_nonneg_left hlog_bd hx0.le).trans_eq (mul_div_cancel₀ 5 hx0.ne')
        dsimp only [u]; simp only [not_le.mpr hx0, ↓reduceIte]
        linarith only [sq_nonneg x₀, hx0, hxlog, hH_val]

private lemma counterexample_v_sup :
    IsC1ZeroSupersolution 1 1 (fun x ↦ 10 * x) (fun x ↦ if 0 < x then (10 : ℝ) else 0) := by
  refine ⟨⟨10, fun x _ ↦ by dsimp only; split_ifs <;> norm_num⟩, ?_, fun φ hφ x₀ hx₀ hmin ↦ ?_⟩
  · intro x hx y hy; rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact eventually_nhdsWithin_of_forall fun _ _ ↦ by
        dsimp only at hy ⊢; split_ifs at hy ⊢ <;> linarith
    · exact Eventually.mono (inter_mem_nhdsWithin _ (Ioi_mem_nhds hx0)) fun _ hz ↦ by
        simp only [hx0, Set.mem_Ioi.mp hz.2, ↓reduceIte] at hy ⊢; exact hy
  · rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
    · simp only [lt_irrefl, ↓reduceIte, hamiltonian_zero_left]; norm_num
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx1
      · simp only [zero_lt_one, ↓reduceIte, ((C1Zero_def φ).mp hφ).2, hamiltonian_zero_right]
        norm_num
      · have hdφ := diffAt_of_C1 ((C1Zero_def φ).mp hφ).1 ⟨hx0, hx1⟩
        have hloc' : IsLocalMin (fun x ↦ 10 - φ x) x₀ := (hmin.isLocalMin
          (Icc_mem_nhds hx0 hx1)).congr (Eventually.mono (Ioi_mem_nhds hx0) fun _ hz ↦ by
            simp only [Set.mem_Ioi.mp hz, ↓reduceIte])
        have hmin0 := hloc'.hasDerivAt_eq_zero ((hasDerivAt_const x₀ (10 : ℝ)).sub hdφ.hasDerivAt)
        have hder0 : derivWithin φ (Set.Icc 0 1) x₀ = 0 := by
          rw [derivWithin_Icc_eq_deriv ⟨hx0, hx1⟩]; linarith only [hmin0]
        simp only [hx0, ↓reduceIte, hder0, hamiltonian_zero_right]; linarith only [hx₀.2]

/-- Appendix 1 Erratum 2 disproof: even restricting test functions to `C1Zero`, comparison fails
on `[0, 1]` without `u 0 ≤ v 0`. -/
theorem exists_C1Zero_comparison_counterexample :
    ∃ (lam beta : ℝ) (h u v : ℝ → ℝ), 0 < lam ∧ 0 < beta ∧ ContinuousOn h (Set.Icc 0 1) ∧
      ContinuousOn u (Set.Icc 0 1) ∧ IsC1ZeroSubsolution lam beta h u ∧
      IsC1ZeroSupersolution lam beta h v ∧ v 0 < u 0 :=
  ⟨1, 1, fun x ↦ 10 * x, fun x ↦ if x ≤ 0 then 1 / 10 else 1 / 10 + x * (1 + Real.log (10 / x)),
    fun x ↦ if 0 < x then 10 else 0, zero_lt_one, zero_lt_one,
    (continuous_const.mul continuous_id).continuousOn, counterexample_u_continuousOn,
    counterexample_u_sub, counterexample_v_sup, by norm_num⟩

private lemma hamiltonianBdry_diff_le {lam beta C x y p : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy_pos : 0 < y) (hC : 0 ≤ C)
    (hbd : beta * hamiltonianBdry lam y p ≤ C) (hp : 0 ≤ (x - y) * p) :
    hamiltonianBdry lam x p - hamiltonianBdry lam y p ≤ |x - y| * (C / (beta * y)) := by
  have hrhs_nn : 0 ≤ |x - y| * (C / (beta * y)) :=
    mul_nonneg (abs_nonneg _) (div_nonneg hC (mul_pos hbeta hy_pos).le)
  by_cases hx1 : x = 1 <;> by_cases hy1 : y = 1
  · subst hx1; subst hy1; simp
  · subst hx1; have hp0 := nonneg_of_mul_nonneg_right hp (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1))
    have h1 : hamiltonianBdry lam 1 p ≤ 0 := by
      rw [hamiltonianBdry_one]
      exact mul_nonpos_of_nonneg_of_nonpos hlam.le
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp0)))
    have hy_nn := (hamiltonianBdry_of_ne_one hy1 p) ▸ hamiltonian_nonneg hlam.le hy.1 p
    linarith only [h1, hy_nn, hrhs_nn]
  · subst hy1; have hp0 := nonpos_of_mul_nonneg_right hp (sub_neg.mpr (lt_of_le_of_ne hx.2 hx1))
    rw [hamiltonianBdry_of_ne_one hx1, hamiltonianBdry_one, hamiltonian_apply,
      show lam * x * (Real.exp p + Real.exp (-p) - 2) - lam * (Real.exp (-p) - 1) =
        lam * x * (Real.exp p - 1) + lam * (x - 1) * (Real.exp (-p) - 1) by ring]
    have ht1 : lam * x * (Real.exp p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hlam.le hx.1) (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hp0))
    have ht2 : lam * (x - 1) * (Real.exp (-p) - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith [hx.2]))
      (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hp0)))
    linarith only [ht1, ht2, hrhs_nn]
  · rw [hamiltonianBdry_of_ne_one hy1, hamiltonian_apply] at hbd
    rw [hamiltonianBdry_of_ne_one hx1, hamiltonianBdry_of_ne_one hy1, hamiltonian_apply,
      hamiltonian_apply]
    set Q := lam * (Real.exp p + Real.exp (-p) - 2)
    have hQ_nn : 0 ≤ Q := by
      simpa [hamiltonian_apply] using hamiltonian_nonneg hlam.le zero_le_one p
    have hQ_bd : Q ≤ C / (beta * y) := (le_div_iff₀ (mul_pos hbeta hy_pos)).mpr (by
      nlinarith only [hbd, show beta * (lam * y * (Real.exp p + Real.exp (-p) - 2)) =
        beta * y * Q by ring])
    rw [show lam * x * (Real.exp p + Real.exp (-p) - 2) -
      lam * y * (Real.exp p + Real.exp (-p) - 2) = (x - y) * Q by ring]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hQ_nn).trans
      (mul_le_mul_of_nonneg_left hQ_bd (abs_nonneg _))

private lemma derivWithin_quad {c a x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun t ↦ c + a * (t - y) ^ 2) (Set.Icc 0 1) x = 2 * a * (x - y) := by
  have hd : HasDerivAt (fun t ↦ c + a * (t - y) ^ 2) (2 * a * (x - y)) x := by
    convert ((((hasDerivAt_id x).sub_const y).pow 2).const_mul a).const_add c using 1
    · ext t; simp
    · norm_num; ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Sharp repaired comparison principle (fixing Appendix 1, `\label{CompP}`): for `0 < lam`,
`0 < beta`, `h` continuous on `[0, 1]`, any bounded USC `IsRepairedSubsolution u` and bounded LSC
`IsRepairedSupersolution v` satisfying `u 0 ≤ v 0` obey `u x ≤ v x` on `[0, 1]`. -/
theorem repairedComparisonPrinciple {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {h u v : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (hu : IsRepairedSubsolution lam beta h u) (hv : IsRepairedSupersolution lam beta h v)
    (h0 : u 0 ≤ v 0) : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ v x := by
  by_contra hnot; push Not at hnot; obtain ⟨x_bad, hx_bad, hbad⟩ := hnot
  obtain ⟨⟨Bu, hBu⟩, hu_usc, hu_sub⟩ := hu; obtain ⟨⟨Bv, hBv⟩, hv_lsc, hv_sup⟩ := hv
  obtain ⟨Mh, hMh⟩ := bdd_abs_Icc hh
  have hBv0 : 0 ≤ Bv := (abs_nonneg _).trans (hBv 0 ⟨le_rfl, zero_le_one⟩)
  have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨z, hz, hz_max⟩ := (hu_usc.add hv_lsc.neg).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  set δ : ℝ := u z - v z; have hδ : 0 < δ := lt_of_lt_of_le (sub_pos.mpr hbad) (hz_max hx_bad)
  let Φ : ℕ → ℝ × ℝ → ℝ := fun n q ↦ u q.1 - v q.2 - ((n : ℝ) + 1) / 2 * (q.1 - q.2) ^ 2
  have hmax_ex : ∀ n : ℕ, ∃ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      IsMaxOn (Φ n) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) q := fun n ↦
    ((hu_usc.comp (continuousOn_fst : ContinuousOn (fun q : ℝ × ℝ ↦ q.1)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) fun _ hq ↦ hq.1).add
      ((hv_lsc.comp (continuousOn_snd : ContinuousOn (fun q : ℝ × ℝ ↦ q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
        fun _ hq ↦ hq.2).neg)).add ((continuous_const.mul
      ((continuous_fst.sub continuous_snd).pow 2)).neg.continuousOn.upperSemicontinuousOn)
      |>.exists_isMaxOn ⟨⟨0, 0⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
        (isCompact_Icc.prod isCompact_Icc)
  choose q hq_mem hq_max using hmax_ex
  have hΦ_ge : ∀ n : ℕ, δ ≤ Φ n (q n) := fun n ↦ by
    have hle := @hq_max n (z, z) ⟨hz, hz⟩; rw [Set.mem_ofPred_eq] at hle
    dsimp only [Φ, δ] at hle ⊢; linarith only [hle]
  have hxy_tend : Tendsto (fun n : ℕ ↦ |(q n).1 - (q n).2|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (Bu + Bv) / ε ^ 2); refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
    have h1 := hΦ_ge n; dsimp only [Φ] at h1
    have h2 : u (q n).1 - v (q n).2 ≤ Bu + Bv :=
      by linarith only [(abs_le.mp (hBu _ (hq_mem n).1)).2, (abs_le.mp (hBv _ (hq_mem n).2)).1]
    have hsq_nn : 0 ≤ ((q n).1 - (q n).2) ^ 2 * ((n : ℝ) + 1) := by positivity
    have hsq : ((q n).1 - (q n).2) ^ 2 ≤ 4 * (Bu + Bv) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith only [hδ, h1, h2, hsq_nn, show ((n : ℝ) + 1) / 2 * ((q n).1 - (q n).2) ^ 2 =
        (((q n).1 - (q n).2) ^ 2 * ((n : ℝ) + 1)) / 2 by ring]
    have hN1 : 4 * (Bu + Bv) / ε ^ 2 < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    exact hsq.trans_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by nlinarith only [hN1, (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN1, sq_pos_of_pos hε,
        show (0 : ℝ) < (n : ℝ) + 1 by positivity]))
  obtain ⟨z', hz', φ, hφ_mono, hx_tend⟩ := isCompact_Icc.tendsto_subseq fun n ↦ (hq_mem n).1
  have hy_tend : Tendsto (fun k ↦ (q (φ k)).2) atTop (𝓝 z') := by
    simpa using hx_tend.sub (tendsto_zero_iff_norm_tendsto_zero.mpr
      (hxy_tend.comp hφ_mono.tendsto_atTop))
  have hx_w : Tendsto (fun k ↦ (q (φ k)).1) atTop (𝓝[Set.Icc 0 1] z') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
      (Eventually.of_forall fun k ↦ (hq_mem (φ k)).1)
  have hy_w : Tendsto (fun k ↦ (q (φ k)).2) atTop (𝓝[Set.Icc 0 1] z') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
      (Eventually.of_forall fun k ↦ (hq_mem (φ k)).2)
  have hz'_gap : δ ≤ u z' - v z' := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨k, hku, hkv⟩ := ((hx_w.eventually (hu_usc z' hz' (u z' + ε / 2) (by linarith))).and
      (hy_w.eventually (hv_lsc z' hz' (v z' - ε / 2) (by linarith)))).exists
    have h2 := hΦ_ge (φ k)
    have hsq : 0 ≤ (((φ k : ℝ) + 1) / 2) * ((q (φ k)).1 - (q (φ k)).2) ^ 2 := by positivity
    dsimp only [Φ] at h2; linarith only [hku, hkv, h2, hsq]
  have hz'_pos : 0 < z' := lt_of_le_of_ne hz'.1 fun heq ↦ by linarith only [h0, hδ, heq ▸ hz'_gap]
  have hrhs_tend : Tendsto (fun k ↦ beta * (|(q (φ k)).1 - (q (φ k)).2| *
      ((Bv + Mh) / (beta * (z' / 2)))) + (h (q (φ k)).1 - h (q (φ k)).2)) atTop (𝓝 0) := by
    simpa using ((((hxy_tend.comp hφ_mono.tendsto_atTop).mul_const
      ((Bv + Mh) / (beta * (z' / 2)))).const_mul beta).add
      (((hh z' hz').tendsto.comp hx_w).sub ((hh z' hz').tendsto.comp hy_w)))
  obtain ⟨k, hy_pos, hk_lt⟩ := ((hy_tend.eventually (Ioi_mem_nhds (half_lt_self hz'_pos))).and
    (hrhs_tend.eventually (Iio_mem_nhds hδ))).exists
  set α : ℝ := (φ k : ℝ) + 1; set p : ℝ := α * ((q (φ k)).1 - (q (φ k)).2)
  let φ₁ : ℝ → ℝ := fun t ↦ v (q (φ k)).2 + α / 2 * (t - (q (φ k)).2) ^ 2
  let φ₂ : ℝ → ℝ := fun s ↦ u (q (φ k)).1 + -(α / 2) * (s - (q (φ k)).1) ^ 2
  have hsub_eq := hu_sub φ₁ (contDiff_const.add (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).pow 2))).contDiffOn (q (φ k)).1 (hq_mem (φ k)).1
    fun t ht ↦ by
      have hle := @hq_max (φ k) (t, (q (φ k)).2) ⟨ht, (hq_mem (φ k)).2⟩
      rw [Set.mem_ofPred_eq] at hle ⊢; dsimp only [Φ, φ₁] at hle ⊢; linarith only [hle]
  have hsup_eq := hv_sup φ₂ (contDiff_const.add (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).pow 2))).contDiffOn (q (φ k)).2 (hq_mem (φ k)).2
    fun s hs ↦ by
      have hle := @hq_max (φ k) ((q (φ k)).1, s) ⟨(hq_mem (φ k)).1, hs⟩
      rw [Set.mem_ofPred_eq] at hle ⊢; dsimp only [Φ, φ₂] at hle ⊢; linarith only [hle]
  have hdp1 : derivWithin φ₁ (Set.Icc 0 1) (q (φ k)).1 = p := by
    dsimp only [φ₁, p]; rw [derivWithin_quad (hq_mem (φ k)).1]; ring
  have hdp2 : derivWithin φ₂ (Set.Icc 0 1) (q (φ k)).2 = p := by
    dsimp only [φ₂, p]; rw [derivWithin_quad (hq_mem (φ k)).2]; ring
  rw [hdp1] at hsub_eq; rw [hdp2] at hsup_eq
  have hH_diff := hamiltonianBdry_diff_le hlam hbeta (hq_mem (φ k)).1 (hq_mem (φ k)).2
    (lt_trans (half_pos hz'_pos) hy_pos) (add_nonneg hBv0 hMh0)
    (by linarith only [hsup_eq, (abs_le.mp (hBv _ (hq_mem (φ k)).2)).2,
      (abs_le.mp (hMh _ (hq_mem (φ k)).2)).1])
    (by dsimp only [p]; rw [show ((q (φ k)).1 - (q (φ k)).2) * (α * ((q (φ k)).1 - (q (φ k)).2)) =
      α * ((q (φ k)).1 - (q (φ k)).2) ^ 2 by ring]; positivity)
  have hC_mono := div_le_div_of_nonneg_left (add_nonneg hBv0 hMh0)
    (mul_pos hbeta (half_pos hz'_pos)) (mul_le_mul_of_nonneg_left hy_pos.le hbeta.le)
  have h2 := hΦ_ge (φ k); dsimp only [Φ] at h2
  have hsq : 0 ≤ (((φ k : ℝ) + 1) / 2) * ((q (φ k)).1 - (q (φ k)).2) ^ 2 := by positivity
  have hbm : beta * hamiltonianBdry lam (q (φ k)).1 p - beta * hamiltonianBdry lam (q (φ k)).2 p ≤
      beta * (|(q (φ k)).1 - (q (φ k)).2| * ((Bv + Mh) / (beta * (z' / 2)))) :=
    (mul_sub _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      (hH_diff.trans (mul_le_mul_of_nonneg_left hC_mono (abs_nonneg _))) hbeta.le)
  linarith only [hsub_eq, hsup_eq, hbm, hk_lt, h2, hsq]

/-- One-sided upper Lipschitz regularity at `0`. -/
def IsUpperLipschitzAtZero (u : ℝ → ℝ) : Prop :=
  ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, u x - u 0 ≤ L * x
/-- Definitional expansion of `IsUpperLipschitzAtZero`. -/
theorem isUpperLipschitzAtZero_def (u : ℝ → ℝ) : IsUpperLipschitzAtZero u ↔
    ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, u x - u 0 ≤ L * x := by rfl

/-- One-sided lower Lipschitz regularity at `0`. -/
def IsLowerLipschitzAtZero (v : ℝ → ℝ) : Prop :=
  ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, -(L * x) ≤ v x - v 0
/-- Definitional expansion of `IsLowerLipschitzAtZero`. -/
theorem isLowerLipschitzAtZero_def (v : ℝ → ℝ) : IsLowerLipschitzAtZero v ↔
    ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, -(L * x) ≤ v x - v 0 := by rfl

private lemma barrier_at_zero {w : ℝ → ℝ} (hw : IsBoundedOnIcc w) (hLw : IsUpperLipschitzAtZero w) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) ∧ IsMaxOn (fun x ↦ w x - φ x) (Set.Icc 0 1) 0 := by
  obtain ⟨B, hB⟩ := hw; obtain ⟨L, δ, hδ, hL⟩ := hLw
  set K := max (max (L + 1) 0) ((B - w 0 + 1) / δ)
  have hK_nn : 0 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨fun x ↦ K * x, (contDiff_const.mul contDiff_id).contDiffOn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · exact le_rfl
  · change w x - K * x ≤ w 0 - K * 0; rw [mul_zero, sub_zero]
    by_cases hxd : x < δ
    · have hLK : L ≤ K := le_trans (by linarith [le_max_left (L + 1) 0]) (le_max_left _ _)
      linarith only [hL x ⟨hx0, hxd⟩, mul_le_mul_of_nonneg_right hLK hx0.le]
    · push Not at hxd
      have h1 := (div_le_iff₀ hδ).mp (le_max_right (max (L + 1) 0) ((B - w 0 + 1) / δ))
      linarith only [h1, mul_le_mul_of_nonneg_left hxd hK_nn, (abs_le.mp (hB x hx)).2]

/-- Corollary of `repairedComparisonPrinciple`: one-sided local Lipschitzness at `0` forces
`u 0 ≤ h 0 ≤ v 0` and hence comparison `u x ≤ v x` on `[0, 1]`. -/
theorem repairedComparisonPrinciple_of_locallyLipschitzAtZero {lam beta : ℝ} (hlam : 0 < lam)
    (hbeta : 0 < beta) {h u v : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (hu : IsRepairedSubsolution lam beta h u) (hv : IsRepairedSupersolution lam beta h v)
    (hLu : IsUpperLipschitzAtZero u) (hLv : IsLowerLipschitzAtZero v) :
    u 0 ≤ h 0 ∧ h 0 ≤ v 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ v x := by
  have hu0 : u 0 ≤ h 0 := by
    obtain ⟨φ, hφ, hmax0⟩ := barrier_at_zero hu.1 hLu
    have hsub := hu.2.2 φ hφ 0 ⟨le_rfl, zero_le_one⟩ hmax0
    rw [hamiltonianBdry_of_ne_one zero_ne_one, hamiltonian_zero_left, mul_zero, sub_zero] at hsub
    exact sub_nonpos.mp hsub
  have hv0 : h 0 ≤ v 0 := by
    obtain ⟨Bv, hBv⟩ := hv.1; obtain ⟨Lv, δv, hδv, hLv_bd⟩ := hLv
    obtain ⟨φ, hφ, hmax0⟩ := barrier_at_zero (w := -v) ⟨Bv, fun x hx ↦ by simpa using hBv x hx⟩
      ⟨Lv, δv, hδv, fun x hx ↦ by simp only [Pi.neg_apply]; linarith [hLv_bd x hx]⟩
    have hmin0 : IsMinOn (fun x ↦ v x - (-φ) x) (Set.Icc 0 1) 0 := fun x hx ↦ by
      have hle := hmax0 hx; rw [Set.mem_ofPred_eq] at hle ⊢
      simp only [Pi.neg_apply] at hle ⊢; linarith only [hle]
    have hsup := hv.2.2 (-φ) hφ.neg 0 ⟨le_rfl, zero_le_one⟩ hmin0
    rw [hamiltonianBdry_of_ne_one zero_ne_one, hamiltonian_zero_left, mul_zero, sub_zero] at hsup
    linarith only [hsup]
  exact ⟨hu0, hv0, repairedComparisonPrinciple hlam hbeta hh hu hv (hu0.trans hv0)⟩

private lemma derivWithin_Icc_one_nonpos_of_isMinOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hmin : IsMinOn φ (Set.Icc 0 1) 1) :
    derivWithin φ (Set.Icc 0 1) 1 ≤ 0 := by
  have hd := (hφ.differentiableOn one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  have : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 \ {1} := fun x hx ↦ ⟨⟨hx.1, hx.2.le⟩, hx.2.ne⟩
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 1 hsub)) (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  rw [slope_def_field]; exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin ⟨hx.1, hx.2.le⟩)) (sub_nonpos.mpr hx.2.le)

private lemma derivWithin_Icc_one_nonneg_of_isMaxOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hmax : IsMaxOn φ (Set.Icc 0 1) 1) :
    0 ≤ derivWithin φ (Set.Icc 0 1) 1 := by
  have h1 : derivWithin (-φ) (Set.Icc 0 1) 1 ≤ 0 :=
    derivWithin_Icc_one_nonpos_of_isMinOn hφ.neg fun x hx ↦ neg_le_neg (hmax hx)
  have h2 := ((hφ.differentiableOn one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt.neg
    |>.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨zero_le_one, le_rfl⟩))
  linarith only [h1, h2]

/-- Constant subsolution witness `u ≡ sInf (h '' Set.Icc 0 1)`. -/
theorem isRepairedSubsolution_const_sInf {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsRepairedSubsolution lam beta h (fun _ ↦ sInf (h '' Set.Icc (0 : ℝ) 1)) := by
  set m := sInf (h '' Set.Icc (0 : ℝ) 1)
  refine ⟨⟨|m|, fun _ _ ↦ le_rfl⟩, continuousOn_const.upperSemicontinuousOn,
    fun φ hφ x₀ hx₀ hmax ↦ ?_⟩
  have hm_le := csInf_le (isCompact_Icc.image_of_continuousOn hh).bddBelow ⟨x₀, hx₀, rfl⟩
  have hH_nn : 0 ≤ hamiltonianBdry lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) := by
    by_cases hx1 : x₀ = 1
    · subst hx1; rw [hamiltonianBdry_one]
      have hp := derivWithin_Icc_one_nonpos_of_isMinOn hφ fun x hx ↦
        (sub_le_sub_iff_left m).mp (hmax hx)
      exact mul_nonneg hlam (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hp)))
    · rw [hamiltonianBdry_of_ne_one hx1]; exact hamiltonian_nonneg hlam hx₀.1 _
  linarith only [hm_le, mul_nonneg hbeta hH_nn]

/-- Constant supersolution witness `v ≡ sSup (h '' Set.Icc 0 1)`. -/
theorem isRepairedSupersolution_const_sSup {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsRepairedSupersolution lam beta h (fun _ ↦ sSup (h '' Set.Icc (0 : ℝ) 1)) := by
  set M := sSup (h '' Set.Icc (0 : ℝ) 1)
  refine ⟨⟨|M|, fun _ _ ↦ le_rfl⟩, continuousOn_const.lowerSemicontinuousOn,
    fun φ hφ x₀ hx₀ hmin ↦ ?_⟩
  have hM_ge := le_csSup (isCompact_Icc.image_of_continuousOn hh).bddAbove ⟨x₀, hx₀, rfl⟩
  have hH_np : hamiltonianBdry lam x₀ (derivWithin φ (Set.Icc 0 1) x₀) ≤ 0 := by
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
    · rw [hamiltonianBdry_of_ne_one zero_ne_one, hamiltonian_zero_left]
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx1
      · rw [hamiltonianBdry_one]
        have hp := derivWithin_Icc_one_nonneg_of_isMaxOn hφ fun x hx ↦
          (sub_le_sub_iff_left M).mp (hmin hx)
        exact mul_nonpos_of_nonneg_of_nonpos hlam
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)))
      · have hdφ := diffAt_of_C1 hφ ⟨hx0, hx1⟩
        have h0 := (hmin.isLocalMin (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero
          ((hasDerivAt_const x₀ M).sub hdφ.hasDerivAt)
        rw [hamiltonianBdry_of_ne_one hx1.ne, derivWithin_Icc_eq_deriv ⟨hx0, hx1⟩,
          show deriv φ x₀ = 0 by linarith only [h0], hamiltonian_zero_right]
  linarith only [hM_ge, mul_nonpos_of_nonneg_of_nonpos hbeta hH_np]

/-- Non-vacuous joint witness via constant `sInf`/`sSup` bounds. -/
theorem exists_repaired_const_witness {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ∃ u v : ℝ → ℝ, IsRepairedSubsolution lam beta h u ∧ IsRepairedSupersolution lam beta h v ∧
      u 0 ≤ v 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ v x :=
  have h0 : sInf (h '' Set.Icc (0 : ℝ) 1) ≤ sSup (h '' Set.Icc (0 : ℝ) 1) := csInf_le_csSup
    ⟨h 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (isCompact_Icc.image_of_continuousOn hh).bddBelow
    (isCompact_Icc.image_of_continuousOn hh).bddAbove
  ⟨_, _, isRepairedSubsolution_const_sInf hlam.le hbeta.le hh,
    isRepairedSupersolution_const_sSup hlam.le hbeta.le hh, h0,
    repairedComparisonPrinciple hlam hbeta hh (isRepairedSubsolution_const_sInf hlam.le hbeta.le hh)
      (isRepairedSupersolution_const_sSup hlam.le hbeta.le hh) h0⟩

/-- Non-vacuous non-constant joint witness satisfying `IsRepairedSubsolution`,
`IsRepairedSupersolution`, and local Lipschitzness at `0` (`u 0 ≤ h 0 ≤ v 0`, `u < v`). -/
theorem exists_repaired_nonconstant_witness :
    ∃ (lam beta : ℝ) (h u v : ℝ → ℝ),
      0 < lam ∧ 0 < beta ∧ ContinuousOn h (Set.Icc 0 1) ∧
      IsRepairedSubsolution lam beta h u ∧ IsRepairedSupersolution lam beta h v ∧
      IsUpperLipschitzAtZero u ∧ IsLowerLipschitzAtZero v ∧ u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧ u 0 ≤ v 0 := by
  let f : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2; let h : ℝ → ℝ := fun x ↦ f x - hamiltonian 1 x (1 - x)
  have hf_c1 : ContDiff ℝ 1 f := contDiff_id.sub ((contDiff_id.pow 2).div_const 2)
  have hf_der : ∀ x, HasDerivAt f (1 - x) x := fun x ↦ by
    convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
    · ext t; simp [f]
    · simp only [id_eq]; ring
  have hH : Continuous (fun x : ℝ ↦ hamiltonian 1 x (1 - x)) := by
    simp_rw [hamiltonian_apply]; exact (continuous_const.mul continuous_id).mul
      (((continuous_const.sub continuous_id).rexp.add
        (continuous_const.sub continuous_id).neg.rexp).sub continuous_const)
  have hBdry_eq : ∀ x, hamiltonianBdry 1 x (1 - x) = hamiltonian 1 x (1 - x) := fun x ↦ by
    by_cases hx1 : x = 1; · subst hx1; simp [hamiltonianBdry_one, hamiltonian_zero_right]
    · exact hamiltonianBdry_of_ne_one hx1 _
  have hder_sub : ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Set.Icc 0 1) →
      derivWithin (fun x ↦ φ x - f x) (Set.Icc 0 1) 1 = derivWithin φ (Set.Icc 0 1) 1 :=
    fun φ hφ ↦ by
      have hfd : HasDerivWithinAt f 0 (Set.Icc 0 1) 1 := by simpa using (hf_der 1).hasDerivWithinAt
      have hφd := (hφ.differentiableOn one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
      exact (by simpa using (hφd.sub hfd).derivWithin (uniqueDiffOn_Icc zero_lt_one _
        ⟨zero_le_one, le_rfl⟩) : derivWithin (φ - f) (Set.Icc 0 1) 1 = _)
  refine ⟨1, 1, h, f, fun x ↦ f x + 1, zero_lt_one, zero_lt_one,
    (hf_c1.continuous.sub hH).continuousOn, ?_, ?_,
    ⟨1, 1, zero_lt_one, fun x hx ↦ by dsimp only [f]; nlinarith [hx.1, sq_nonneg x]⟩,
    ⟨1, 1, zero_lt_one, fun x hx ↦ by dsimp only [f]; nlinarith [hx.1, hx.2]⟩,
    by dsimp only [f]; norm_num, by dsimp only [f]; norm_num, by dsimp only [f]; norm_num⟩
  · refine ⟨⟨1, fun x hx ↦ by dsimp only [f]; rw [abs_le]; constructor <;>
        nlinarith [hx.1, hx.2, sq_nonneg x]⟩,
      hf_c1.continuous.continuousOn.upperSemicontinuousOn, fun φ hφ x₀ hx₀ hmax ↦ ?_⟩
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
    · simp [f, h, hamiltonianBdry_of_ne_one zero_ne_one, hamiltonian_zero_left]
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx1
      · have hp : derivWithin φ (Set.Icc 0 1) 1 ≤ 0 := by
          rw [← hder_sub φ hφ]; exact derivWithin_Icc_one_nonpos_of_isMinOn
            (hφ.sub hf_c1.contDiffOn) fun x hx ↦ by
              have hx' := hmax hx; rw [Set.mem_ofPred_eq] at hx' ⊢; linarith only [hx']
        have hH_nn : 0 ≤ hamiltonianBdry 1 1 (derivWithin φ (Set.Icc 0 1) 1) := by
          rw [hamiltonianBdry_one, one_mul]
          exact sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hp))
        rw [show h 1 = f 1 by simp [h, hamiltonian_zero_right]]; linarith only [hH_nn]
      · have hdφ := diffAt_of_C1 hφ ⟨hx0, hx1⟩
        have h0 := (hmax.isLocalMax (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero
          ((hf_der x₀).sub hdφ.hasDerivAt)
        rw [show derivWithin φ (Set.Icc 0 1) x₀ = 1 - x₀ by
          rw [derivWithin_Icc_eq_deriv ⟨hx0, hx1⟩]; linarith only [h0], hBdry_eq x₀]
        dsimp only [h]; ring_nf; exact le_rfl
  · refine ⟨⟨2, fun x hx ↦ by dsimp only [f]; rw [abs_le]; constructor <;>
        nlinarith [hx.1, hx.2, sq_nonneg x]⟩,
      (hf_c1.continuous.add continuous_const).continuousOn.lowerSemicontinuousOn,
      fun φ hφ x₀ hx₀ hmin ↦ ?_⟩
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
    · simp [f, h, hamiltonianBdry_of_ne_one zero_ne_one, hamiltonian_zero_left]
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx1
      · have hp : 0 ≤ derivWithin φ (Set.Icc 0 1) 1 := by
          rw [← hder_sub φ hφ]; exact derivWithin_Icc_one_nonneg_of_isMaxOn
            (hφ.sub hf_c1.contDiffOn) fun x hx ↦ by
              have hx' := hmin hx; rw [Set.mem_ofPred_eq] at hx' ⊢; linarith only [hx']
        have hH_np : hamiltonianBdry 1 1 (derivWithin φ (Set.Icc 0 1) 1) ≤ 0 := by
          rw [hamiltonianBdry_one, one_mul]
          exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
        rw [show h 1 = f 1 by simp [h, hamiltonian_zero_right]]; linarith only [hH_np]
      · have hdφ := diffAt_of_C1 hφ ⟨hx0, hx1⟩
        have h0 := (hmin.isLocalMin (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero
          (((hf_der x₀).add_const 1).sub hdφ.hasDerivAt)
        rw [show derivWithin φ (Set.Icc 0 1) x₀ = 1 - x₀ by
          rw [derivWithin_Icc_eq_deriv ⟨hx0, hx1⟩]; linarith only [h0], hBdry_eq x₀]
        dsimp only [h]; linarith only

end Papers.arxiv_2212_01975
end
