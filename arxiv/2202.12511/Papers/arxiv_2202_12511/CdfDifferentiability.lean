module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v2),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Positive Density, CDF/Moment Differentiability, and Conditional Means

Foundational calculus and measure-theoretic lemmas for running variable distributions `μ` with a
positive derivative `f` on an open interval `I`, without assuming continuity of `f`.

## Main results

- `IsSymmetricPositiveDensity`: hypothesis predicate of Theorems 3 and 4 (`rev2.tex:1744-1750`,
  `1761-1766`), together with `_def`, `_iff`, projection API, full-mass boundary behavior,
  atomlessness, `Continuous (cdf μ)`, `StrictMonoOn (cdf μ) I`, `I = -I`, global symmetry
  `cdf μ (-x) = 1 - cdf μ x`, `μ.IsNegInvariant`, and symmetric half-line moment identities
  (`integral_Iic_zero_sq`, `integral_Iio_zero_sq`, `integral_Ici_zero_sq`, `integral_Ioi_zero_sq`).
- `integral_Ioc_eq_sub_intervalIntegral`, `integral_Ioc_id_eq`, `integral_Ioc_sq_eq`: truncated
  Fubini integration-by-parts identities on `Ioc a t`.
- `hasDerivAt_integral_Iic_id`, `hasDerivAt_integral_Iic_sq`, `hasDerivAt_integral_Ioi_id`,
  `hasDerivAt_integral_Ioi_sq`, `hasDerivAt_integral_Iio_id`, `hasDerivAt_integral_Iio_sq`,
  `hasDerivAt_integral_Ici_id`, `hasDerivAt_integral_Ici_sq`, `continuous_integral_Iic`,
  `continuous_integral_Iio`, `continuous_integral_Ioi`, `continuous_integral_Ici`: exact
  derivatives and continuity of truncated moments without continuity of `f`.
- `IsSymmetricPositiveDensity.hasDerivAt_quantile`: exact derivative `(f (μ.quantile u))⁻¹` of
  `μ.quantile` on `Ioo 0 1` via `HasDerivAt.of_local_left_inverse`.
- `condMeanGe`, `condMeanLt`: conditional expectations `E[x | x ≥ t]` and `E[x | x < t]`, their
  derivatives, strict monotonicity (`strictMonoOn_condMeanGe`, `strictMonoOn_condMeanLt`,
  `strictAntiOn_neg_condMeanLt`), and endpoint limits needed in Appendices D and E.
-/

public section

namespace Papers.arxiv_2202_12511

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Pointwise

/-! ### 1. Symmetric Positive Density Hypothesis and Basic Structure -/

section SymmetricPositiveDensity

/-- Running variable distribution `μ` satisfying `IsCenteredFiniteVar μ` whose CDF `cdf μ` has
a positive derivative `f` on an open interval `I` with `∫ x in I, f x = 1` and `cdf μ x = 1 -
cdf μ (-x)` on `I`. -/
def IsSymmetricPositiveDensity (μ : Measure ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsCenteredFiniteVar μ ∧ IsOpen I ∧ Convex ℝ I ∧
    (∀ x ∈ I, 0 < f x ∧ HasDerivAt (cdf μ) (f x) x) ∧
    IntegrableOn f I ∧ (∫ x in I, f x = 1) ∧
    (∀ x ∈ I, cdf μ x = 1 - cdf μ (-x))

theorem isSymmetricPositiveDensity_def (μ : Measure ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    IsSymmetricPositiveDensity μ f I =
      (IsCenteredFiniteVar μ ∧ IsOpen I ∧ Convex ℝ I ∧
        (∀ x ∈ I, 0 < f x ∧ HasDerivAt (cdf μ) (f x) x) ∧
        IntegrableOn f I ∧ (∫ x in I, f x = 1) ∧
        (∀ x ∈ I, cdf μ x = 1 - cdf μ (-x))) := by rfl

@[simp, grind =]
theorem isSymmetricPositiveDensity_iff {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ} :
    IsSymmetricPositiveDensity μ f I ↔
      IsCenteredFiniteVar μ ∧ IsOpen I ∧ Convex ℝ I ∧
        (∀ x ∈ I, 0 < f x ∧ HasDerivAt (cdf μ) (f x) x) ∧
        IntegrableOn f I ∧ (∫ x in I, f x = 1) ∧
        (∀ x ∈ I, cdf μ x = 1 - cdf μ (-x)) := by rfl

theorem IsSymmetricPositiveDensity.isCenteredFiniteVar {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : IsCenteredFiniteVar μ := h.1

theorem IsSymmetricPositiveDensity.isProbabilityMeasure {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : IsProbabilityMeasure μ :=
  h.isCenteredFiniteVar.isProbabilityMeasure

theorem IsSymmetricPositiveDensity.isOpen {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : IsOpen I := h.2.1

theorem IsSymmetricPositiveDensity.convex {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : Convex ℝ I := h.2.2.1

theorem IsSymmetricPositiveDensity.pos_of_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hx : x ∈ I) : 0 < f x :=
  (h.2.2.2.1 x hx).1

theorem IsSymmetricPositiveDensity.hasDerivAt_cdf {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (cdf μ) (f x) x :=
  (h.2.2.2.1 x hx).2

theorem IsSymmetricPositiveDensity.integrableOn {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : IntegrableOn f I := h.2.2.2.2.1

theorem IsSymmetricPositiveDensity.integral_eq_one {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : ∫ x in I, f x = 1 := h.2.2.2.2.2.1

theorem IsSymmetricPositiveDensity.cdf_eq_one_sub_neg_of_mem {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hx : x ∈ I) :
    cdf μ x = 1 - cdf μ (-x) :=
  h.2.2.2.2.2.2 x hx

theorem IsSymmetricPositiveDensity.ordConnected {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : I.OrdConnected :=
  h.convex.isPreconnected.ordConnected

theorem IsSymmetricPositiveDensity.measurableSet {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : MeasurableSet I :=
  h.isOpen.measurableSet

theorem IsSymmetricPositiveDensity.nonempty {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : I.Nonempty := by
  by_contra hne
  have h0 : ∫ x in I, f x = 0 := by
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, integral_zero_measure]
  linarith [h.integral_eq_one]

theorem IsSymmetricPositiveDensity.strictMonoOn_cdf {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : StrictMonoOn (cdf μ) I := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ I := fun z hz ↦ h.ordConnected.out hx hy hz
  have hcont : ContinuousOn (cdf μ) (Icc x y) := fun z hz ↦
    (h.hasDerivAt_cdf (hsub hz)).continuousAt.continuousWithinAt
  have hpos : ∀ z ∈ interior (Icc x y), 0 < deriv (cdf μ) z := fun z hz ↦ by
    have hzI := hsub (interior_subset hz)
    rw [(h.hasDerivAt_cdf hzI).deriv]
    exact h.pos_of_mem hzI
  exact strictMonoOn_of_deriv_pos (convex_Icc x y) hcont hpos
    ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

theorem IsSymmetricPositiveDensity.cdf_sub_cdf_eq_integral {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) : cdf μ b - cdf μ a = ∫ x in Ioc a b, f x := by
  have hsub : Icc a b ⊆ I := fun z hz ↦ h.ordConnected.out ha hb hz
  have hint : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact h.integrableOn.mono_set (Ioc_subset_Icc_self.trans hsub)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (cdf μ) (f x) x := fun x hx ↦
    h.hasDerivAt_cdf (hsub (uIcc_of_le hab ▸ hx))
  rw [← intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private lemma exists_lt_mem_of_isOpen {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ y ∈ I, y < x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x hx
  refine ⟨x - ε / 2, hball ?_, by linarith⟩
  rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩

private lemma exists_gt_mem_of_isOpen {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ y ∈ I, x < y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x hx
  refine ⟨x + ε / 2, hball ?_, by linarith⟩
  rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩

private lemma notMem_sInf_of_isOpen {I : Set ℝ} (hI : IsOpen I) (hb : BddBelow I) :
    sInf I ∉ I := fun hs ↦
  let ⟨_, hyI, hylt⟩ := exists_lt_mem_of_isOpen hI hs
  not_lt_of_ge (csInf_le hb hyI) hylt

private lemma notMem_sSup_of_isOpen {I : Set ℝ} (hI : IsOpen I) (hb : BddAbove I) :
    sSup I ∉ I := fun hs ↦
  let ⟨_, hyI, hylt⟩ := exists_gt_mem_of_isOpen hI hs
  not_lt_of_ge (le_csSup hb hyI) hylt

private lemma mem_of_sInf_lt_le_mem {I : Set ℝ} (hord : I.OrdConnected) (hb : BddBelow I)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ I) (hinf : sInf I < u) (hu : u ≤ x₀) : u ∈ I :=
  let ⟨_, hyI, hyu⟩ := (csInf_lt_iff hb ⟨x₀, hx₀⟩).mp hinf
  hord.out hyI hx₀ ⟨hyu.le, hu⟩

private lemma mem_of_mem_le_lt_sSup {I : Set ℝ} (hord : I.OrdConnected) (hb : BddAbove I)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ I) (hx₀u : x₀ ≤ u) (hsup : u < sSup I) : u ∈ I :=
  let ⟨_, hyI, huy⟩ := (lt_csSup_iff hb ⟨x₀, hx₀⟩).mp hsup
  hord.out hx₀ hyI ⟨hx₀u, huy.le⟩

private lemma notMem_split {I : Set ℝ} (hord : I.OrdConnected) {x : ℝ} (hx : x ∉ I) :
    (∀ y ∈ I, x ≤ y) ∨ (∀ y ∈ I, y ≤ x) := by
  by_cases hlb : ∀ y ∈ I, x ≤ y
  · exact Or.inl hlb
  · push Not at hlb
    obtain ⟨y, hyI, hyx⟩ := hlb
    refine Or.inr fun z hzI ↦ ?_
    by_contra hxz
    exact hx (hord.out hyI hzI ⟨hyx.le, (not_le.mp hxz).le⟩)

theorem IsSymmetricPositiveDensity.measure_compl {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : μ Iᶜ = 0 := by
  classical
  have _ := h.isProbabilityMeasure
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have hinf_lt : ∀ hb : BddBelow I, sInf I < x₀ := fun hb ↦
    let ⟨_, hyI, hyx₀⟩ := exists_lt_mem_of_isOpen h.isOpen hx₀
    (csInf_le hb hyI).trans_lt hyx₀
  have hlt_sup : ∀ hb : BddAbove I, x₀ < sSup I := fun hb ↦
    let ⟨_, hyI, hx₀y⟩ := exists_gt_mem_of_isOpen h.isOpen hx₀
    hx₀y.trans_le (le_csSup hb hyI)
  have hd_ge : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 2 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let a : ℕ → ℝ := fun n ↦
    if BddBelow I then sInf I + (x₀ - sInf I) / ((n : ℝ) + 2) else x₀ - ((n : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦
    if BddAbove I then sSup I - (sSup I - x₀) / ((n : ℝ) + 2) else x₀ + ((n : ℝ) + 1)
  have ha_mem : ∀ n, a n ∈ I := fun n ↦ by
    dsimp [a]; split_ifs with hb
    · refine mem_of_sInf_lt_le_mem h.ordConnected hb hx₀
        (lt_add_of_pos_right _ (div_pos (sub_pos.mpr (hinf_lt hb)) (by positivity))) ?_
      linarith [div_le_self (sub_nonneg.mpr (hinf_lt hb).le) (hd_ge n)]
    · obtain ⟨_, hyI, hy⟩ := not_bddBelow_iff.mp hb (x₀ - ((n : ℝ) + 1))
      exact h.ordConnected.out hyI hx₀ ⟨hy.le, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hb_mem : ∀ n, b n ∈ I := fun n ↦ by
    dsimp [b]; split_ifs with hb
    · refine mem_of_mem_le_lt_sSup h.ordConnected hb hx₀ ?_
        (sub_lt_self _ (div_pos (sub_pos.mpr (hlt_sup hb)) (by positivity)))
      linarith [div_le_self (sub_nonneg.mpr (hlt_sup hb).le) (hd_ge n)]
    · obtain ⟨_, hyI, hy⟩ := not_bddAbove_iff.mp hb (x₀ + ((n : ℝ) + 1))
      exact h.ordConnected.out hx₀ hyI ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], hy.le⟩
  have ha_anti : Antitone a := fun m n hmn ↦ by
    dsimp [a]; split_ifs with hb
    · have := hinf_lt hb
      have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      gcongr
    · have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      linarith
  have hb_mono : Monotone b := fun m n hmn ↦ by
    dsimp [b]; split_ifs with hb
    · have := hlt_sup hb
      have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      gcongr
    · have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      linarith
  have hab_le : ∀ n, a n ≤ b n := fun n ↦ le_trans (b := x₀)
    (by
      dsimp [a]; split_ifs with hb
      · linarith [div_le_self (sub_nonneg.mpr (hinf_lt hb).le) (hd_ge n)]
      · linarith [Nat.cast_nonneg (α := ℝ) n])
    (by
      dsimp [b]; split_ifs with hb
      · linarith [div_le_self (sub_nonneg.mpr (hlt_sup hb).le) (hd_ge n)]
      · linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsub : ∀ n, Ioc (a n) (b n) ⊆ I := fun n _ hx ↦
    h.ordConnected.out (ha_mem n) (hb_mem n) (Ioc_subset_Icc_self hx)
  have hbound_int : Integrable (fun x ↦ ‖I.indicator f x‖) volume :=
    ((integrable_indicator_iff h.measurableSet).mpr h.integrableOn).norm
  have hmeas_n : ∀ n, AEStronglyMeasurable ((Ioc (a n) (b n)).indicator f) volume := fun n ↦ by
    have heq : (Ioc (a n) (b n)).indicator f = (Ioc (a n) (b n)).indicator (I.indicator f) := by
      ext x; by_cases hx : x ∈ Ioc (a n) (b n) <;> simp [hx, fun h1 ↦ hsub n h1]
    rw [heq]
    exact (((integrable_indicator_iff h.measurableSet).mpr
      h.integrableOn).aestronglyMeasurable).indicator measurableSet_Ioc
  have hle_bound : ∀ n, ∀ᵐ x ∂volume, ‖(Ioc (a n) (b n)).indicator f x‖ ≤ ‖I.indicator f x‖ :=
    fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ioc (a n) (b n) <;> simp [hx, fun h1 ↦ hsub n h1]
  have hlim_pt : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ (Ioc (a n) (b n)).indicator f x) atTop (𝓝 (I.indicator f x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ I
    · have ha_ev : ∀ᶠ n in atTop, a n < x := by
        dsimp [a]; split_ifs with hb
        · have hlt : sInf I < x := (csInf_le hb hx).lt_of_ne
            (fun heq ↦ notMem_sInf_of_isOpen h.isOpen hb (heq ▸ hx))
          have ht : Tendsto (fun n : ℕ ↦ sInf I + (x₀ - sInf I) / ((n : ℝ) + 2))
              atTop (𝓝 (sInf I + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at ht
          exact ht.eventually (eventually_lt_nhds hlt)
        · have ht : Tendsto (fun n : ℕ ↦ x₀ - ((n : ℝ) + 1)) atTop atBot := by
            simpa only [sub_eq_add_neg, Function.comp_def] using
              (tendsto_const_nhds (x := x₀)).add_atBot (tendsto_neg_atTop_atBot.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          exact ht.eventually (eventually_lt_atBot x)
      have hb_ev : ∀ᶠ n in atTop, x ≤ b n := by
        dsimp [b]; split_ifs with hb
        · have hlt : x < sSup I := (le_csSup hb hx).lt_of_ne
            (fun heq ↦ notMem_sSup_of_isOpen h.isOpen hb (heq.symm ▸ hx))
          have ht : Tendsto (fun n : ℕ ↦ sSup I - (sSup I - x₀) / ((n : ℝ) + 2))
              atTop (𝓝 (sSup I - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at ht
          exact (ht.eventually (eventually_gt_nhds hlt)).mono fun _ hn ↦ hn.le
        · have ht : Tendsto (fun n : ℕ ↦ x₀ + ((n : ℝ) + 1)) atTop atTop :=
            tendsto_const_nhds.add_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact ht.eventually (eventually_ge_atTop x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_ev, hb_ev] with n han hbn
      have hmem : x ∈ Ioc (a n) (b n) := ⟨han, hbn⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot : x ∉ Ioc (a n) (b n) := fun hmem ↦ hx (hsub n hmem)
      simp [hx, hnot]
  have hint_lim : Tendsto (fun n ↦ ∫ x in Ioc (a n) (b n), f x) atTop (𝓝 (∫ x in I, f x)) := by
    have htd := tendsto_integral_of_dominated_convergence (fun x ↦ ‖I.indicator f x‖)
      hmeas_n hbound_int hle_bound hlim_pt
    simpa only [integral_indicator measurableSet_Ioc, integral_indicator h.measurableSet] using htd
  rw [h.integral_eq_one] at hint_lim
  have hc_lim : Tendsto (fun n ↦ cdf μ (b n) - cdf μ (a n)) atTop (𝓝 1) :=
    hint_lim.congr fun n ↦ (h.cdf_sub_cdf_eq_integral (ha_mem n) (hb_mem n) (hab_le n)).symm
  let L : ℝ := ⨅ n, cdf μ (a n)
  let U : ℝ := ⨆ n, cdf μ (b n)
  have htL : Tendsto (fun n ↦ cdf μ (a n)) atTop (𝓝 L) := tendsto_atTop_ciInf
    (fun _ _ hmn ↦ monotone_cdf μ (ha_anti hmn))
    ⟨0, forall_mem_range.mpr fun n ↦ cdf_nonneg μ (a n)⟩
  have htU : Tendsto (fun n ↦ cdf μ (b n)) atTop (𝓝 U) := tendsto_atTop_ciSup
    (fun _ _ hmn ↦ monotone_cdf μ (hb_mono hmn))
    ⟨1, forall_mem_range.mpr fun n ↦ cdf_le_one μ (b n)⟩
  have hUL : U - L = 1 := tendsto_nhds_unique (htU.sub htL) hc_lim
  have hL0 : 0 ≤ L := le_ciInf fun n ↦ cdf_nonneg μ (a n)
  have hU1 : U ≤ 1 := ciSup_le fun n ↦ cdf_le_one μ (b n)
  have hL_eq : L = 0 := by linarith
  have hU_eq : U = 1 := by linarith
  have hleft_null : ∀ hb : BddBelow I, μ (Iic (sInf I)) = 0 := fun hb ↦ by
    have hreal_le : ∀ n, μ.real (Iic (sInf I)) ≤ cdf μ (a n) := fun n ↦ by
      rw [← cdf_eq_real]; exact monotone_cdf μ (csInf_le hb (ha_mem n))
    have hreal0 : μ.real (Iic (sInf I)) ≤ 0 := by
      rw [← hL_eq]; exact ge_of_tendsto htL (Eventually.of_forall hreal_le)
    exact (measureReal_eq_zero_iff).mp (le_antisymm hreal0 measureReal_nonneg)
  have hright_null : ∀ hb : BddAbove I, μ (Ici (sSup I)) = 0 := fun hb ↦ by
    have hreal_le : ∀ n, μ.real (Ici (sSup I)) ≤ 1 - cdf μ (b n) := fun n ↦ by
      have hb_lt : b n < sSup I := (le_csSup hb (hb_mem n)).lt_of_ne
        (fun heq ↦ notMem_sSup_of_isOpen h.isOpen hb (heq ▸ hb_mem n))
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
      exact measureReal_mono fun _ hx ↦ hb_lt.trans_le hx
    have ht1U : Tendsto (fun n ↦ 1 - cdf μ (b n)) atTop (𝓝 (1 - U)) :=
      tendsto_const_nhds.sub htU
    rw [hU_eq, sub_self] at ht1U
    have hreal0 : μ.real (Ici (sSup I)) ≤ 0 := ge_of_tendsto ht1U (Eventually.of_forall hreal_le)
    exact (measureReal_eq_zero_iff).mp (le_antisymm hreal0 measureReal_nonneg)
  have hcover : Iᶜ ⊆ (if BddBelow I then Iic (sInf I) else ∅) ∪
      (if BddAbove I then Ici (sSup I) else ∅) := fun x hx ↦ by
    rcases notMem_split h.ordConnected hx with hlb | hub
    · have hb : BddBelow I := ⟨x, hlb⟩
      exact Or.inl (by simp [hb, le_csInf h.nonempty hlb])
    · have hb : BddAbove I := ⟨x, hub⟩
      exact Or.inr (by simp [hb, csSup_le h.nonempty hub])
  refine measure_mono_null hcover (measure_union_null ?_ ?_)
  · split_ifs with hb; exacts [hleft_null hb, measure_empty]
  · split_ifs with hb; exacts [hright_null hb, measure_empty]

theorem IsSymmetricPositiveDensity.ae_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : ∀ᵐ x ∂μ, x ∈ I :=
  ae_iff.mpr h.measure_compl

theorem IsSymmetricPositiveDensity.noAtoms {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : NullSingletonClass μ := by
  have _ := h.isProbabilityMeasure
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ I
  · exact (Measure.continuousAt_cdf_iff μ x).mp (h.hasDerivAt_cdf hx).continuousAt
  · exact measure_mono_null (Set.singleton_subset_iff.mpr hx) h.measure_compl

theorem IsSymmetricPositiveDensity.continuous_cdf {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : Continuous (cdf μ) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  exact Measure.continuous_cdf_of_noAtoms μ

theorem IsSymmetricPositiveDensity.cdf_mem_Ioo_of_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hx : x ∈ I) : cdf μ x ∈ Ioo 0 1 := by
  obtain ⟨y, hyI, hyx⟩ := exists_lt_mem_of_isOpen h.isOpen hx
  obtain ⟨z, hzI, hxz⟩ := exists_gt_mem_of_isOpen h.isOpen hx
  exact ⟨(cdf_nonneg μ y).trans_lt (h.strictMonoOn_cdf hyI hx hyx),
    (h.strictMonoOn_cdf hx hzI hxz).trans_le (cdf_le_one μ z)⟩

theorem IsSymmetricPositiveDensity.cdf_eq_zero_of_notMem_le {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hle : ∀ y ∈ I, x ≤ y) :
    cdf μ x = 0 := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have hsub : Iio x ⊆ Iᶜ := fun z hz hyI ↦ not_lt_of_ge (hle z hyI) hz
  exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ (measure_mono_null hsub h.measure_compl)

theorem IsSymmetricPositiveDensity.cdf_eq_one_of_notMem_ge {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} (hge : ∀ y ∈ I, y ≤ x) :
    cdf μ x = 1 := by
  have _ := h.isProbabilityMeasure
  have hsub : Ioi x ⊆ Iᶜ := fun z hz hyI ↦ not_lt_of_ge (hge z hyI) hz
  have hzero : μ.real (Ioi x) = 0 := by
    rw [measureReal_def, measure_mono_null hsub h.measure_compl, ENNReal.toReal_zero]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hzero
  linarith

theorem IsSymmetricPositiveDensity.mem_iff_cdf_mem_Ioo {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} : x ∈ I ↔ cdf μ x ∈ Ioo 0 1 := by
  refine ⟨h.cdf_mem_Ioo_of_mem, fun hmem ↦ ?_⟩
  by_contra hx
  rcases notMem_split h.ordConnected hx with hle | hge
  · linarith [h.cdf_eq_zero_of_notMem_le hle, hmem.1]
  · linarith [h.cdf_eq_one_of_notMem_ge hge, hmem.2]

theorem IsSymmetricPositiveDensity.neg_mem_iff {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {x : ℝ} : -x ∈ I ↔ x ∈ I := by
  have hfwd : ∀ y ∈ I, -y ∈ I := fun y hy ↦ by
    rw [h.mem_iff_cdf_mem_Ioo]
    have hy01 := h.cdf_mem_Ioo_of_mem hy
    have heq := h.cdf_eq_one_sub_neg_of_mem hy
    exact ⟨by linarith [hy01.2], by linarith [hy01.1]⟩
  exact ⟨fun hneg ↦ by simpa using hfwd (-x) hneg, hfwd x⟩

theorem IsSymmetricPositiveDensity.cdf_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (x : ℝ) : cdf μ (-x) = 1 - cdf μ x := by
  by_cases hx : x ∈ I
  · have h1 := h.cdf_eq_one_sub_neg_of_mem (h.neg_mem_iff.mpr hx)
    simpa using h1
  · rcases notMem_split h.ordConnected hx with hle | hge
    · have hge' : ∀ y ∈ I, y ≤ -x := fun y hy ↦ le_neg.mp (hle (-y) (h.neg_mem_iff.mpr hy))
      rw [h.cdf_eq_zero_of_notMem_le hle, h.cdf_eq_one_of_notMem_ge hge']; norm_num
    · have hle' : ∀ y ∈ I, -x ≤ y := fun y hy ↦ neg_le.mp (hge (-y) (h.neg_mem_iff.mpr hy))
      rw [h.cdf_eq_one_of_notMem_ge hge, h.cdf_eq_zero_of_notMem_le hle']; norm_num

theorem IsSymmetricPositiveDensity.cdf_eq_one_sub_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (x : ℝ) : cdf μ x = 1 - cdf μ (-x) := by
  simpa using h.cdf_neg (-x)

theorem IsSymmetricPositiveDensity.cdf_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : cdf μ 0 = 1 / 2 := by
  have h0 := h.cdf_neg 0; rw [neg_zero] at h0; linarith

theorem IsSymmetricPositiveDensity.zero_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : (0 : ℝ) ∈ I := by
  rw [h.mem_iff_cdf_mem_Ioo, h.cdf_zero]; norm_num

theorem IsSymmetricPositiveDensity.bddBelow_iff_bddAbove {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : BddBelow I ↔ BddAbove I :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨-a, fun _ hy ↦ le_neg.mp (ha (h.neg_mem_iff.mpr hy))⟩,
   fun ⟨b, hb⟩ ↦ ⟨-b, fun _ hy ↦ neg_le.mp (hb (h.neg_mem_iff.mpr hy))⟩⟩

theorem IsSymmetricPositiveDensity.sInf_eq_neg_sSup {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : sInf I = -sSup I := by
  have hneg : -I = I := by ext x; exact h.neg_mem_iff
  rw [← hneg, Real.sInf_neg, hneg]

theorem IsSymmetricPositiveDensity.sSup_pos {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) : 0 < sSup I :=
  let ⟨_, hyI, hy0⟩ := exists_gt_mem_of_isOpen h.isOpen h.zero_mem
  hy0.trans_le (le_csSup hb hyI)

theorem IsSymmetricPositiveDensity.eq_Ioo_of_bddAbove {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) : I = Ioo (-sSup I) (sSup I) := by
  have hbb : BddBelow I := h.bddBelow_iff_bddAbove.mpr hb
  ext x
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun hx ↦ ?_⟩
  · have hinf : sInf I ≤ x := csInf_le hbb hx
    rw [h.sInf_eq_neg_sSup] at hinf
    exact lt_of_le_of_ne hinf fun heq ↦ notMem_sInf_of_isOpen h.isOpen hbb
      (by rw [h.sInf_eq_neg_sSup]; exact heq ▸ hx)
  · exact lt_of_le_of_ne (le_csSup hb hx) (fun heq ↦ notMem_sSup_of_isOpen h.isOpen hb (heq ▸ hx))
  · rcases le_or_gt x 0 with hx0 | hx0
    · refine mem_of_sInf_lt_le_mem h.ordConnected hbb h.zero_mem ?_ hx0
      rw [h.sInf_eq_neg_sSup]; exact hx.1
    · exact mem_of_mem_le_lt_sSup h.ordConnected hb h.zero_mem hx0.le hx.2

theorem IsSymmetricPositiveDensity.eq_univ_of_not_bddAbove {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : ¬ BddAbove I) : I = univ := by
  have hbb : ¬ BddBelow I := fun h1 ↦ hb (h.bddBelow_iff_bddAbove.mp h1)
  rw [eq_univ_iff_forall]; intro x
  rcases le_or_gt x 0 with hx0 | hx0
  · obtain ⟨_, hyI, hyx⟩ := not_bddBelow_iff.mp hbb x
    exact h.ordConnected.out hyI h.zero_mem ⟨hyx.le, hx0⟩
  · obtain ⟨_, hyI, hxy⟩ := not_bddAbove_iff.mp hb x
    exact h.ordConnected.out h.zero_mem hyI ⟨hx0.le, hxy.le⟩

theorem IsSymmetricPositiveDensity.cdf_interval_bounds {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    (∀ x ≤ -sSup I, cdf μ x = 0) ∧ (∀ x, sSup I ≤ x → cdf μ x = 1) ∧
      (∀ x ∈ Ioo (-sSup I) (sSup I), cdf μ x ∈ Ioo 0 1) := by
  have hI : I = Ioo (-sSup I) (sSup I) := h.eq_Ioo_of_bddAbove hb
  refine ⟨fun x hx ↦ h.cdf_eq_zero_of_notMem_le fun y hy ↦ ?_,
    fun x hx ↦ h.cdf_eq_one_of_notMem_ge fun y hy ↦ ?_,
    fun x hx ↦ h.cdf_mem_Ioo_of_mem (hI ▸ hx)⟩
  · rw [hI] at hy; exact hx.trans hy.1.le
  · rw [hI] at hy; exact hy.2.le.trans hx

theorem IsSymmetricPositiveDensity.isNegInvariant {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : μ.IsNegInvariant := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have _ : IsProbabilityMeasure μ.neg := by
    rw [Measure.neg_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr
      h.isProbabilityMeasure
  refine ⟨Measure.eq_of_cdf μ.neg μ ?_⟩
  ext x
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-x)), h.cdf_neg x]
  ring

theorem IsSymmetricPositiveDensity.integral_sq_lt_sSup_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    ∫ x, x ^ 2 ∂μ < (sSup I) ^ 2 := by
  have _ := h.isProbabilityMeasure
  have hI : I = Ioo (-sSup I) (sSup I) := h.eq_Ioo_of_bddAbove hb
  have hpos_diff : 0 < ∫ x, ((sSup I) ^ 2 - x ^ 2) ∂μ := by
    have hint : Integrable (fun x : ℝ ↦ (sSup I) ^ 2 - x ^ 2) μ :=
      (integrable_const _).sub h.isCenteredFiniteVar.integrable_sq
    have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ (sSup I) ^ 2 - x ^ 2 := by
      filter_upwards [h.ae_mem] with x hx
      rw [hI] at hx
      have := abs_lt.mpr hx
      exact sub_nonneg.mpr (by nlinarith [abs_nonneg x, sq_abs x])
    rw [← setIntegral_univ,
      setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnonneg) hint.integrableOn]
    have hsub : I ⊆ Function.support (fun x : ℝ ↦ (sSup I) ^ 2 - x ^ 2) ∩ univ := fun x hx ↦ by
      rw [hI] at hx; have := abs_lt.mpr hx
      exact ⟨ne_of_gt (sub_pos.mpr (by nlinarith [abs_nonneg x, sq_abs x])), mem_univ x⟩
    have hμI : μ I = 1 := by
      have hsum := measure_add_measure_compl (μ := μ) h.measurableSet
      rw [h.measure_compl, add_zero, measure_univ] at hsum; exact hsum
    exact lt_of_lt_of_le (by rw [hμI]; exact zero_lt_one) (measure_mono hsub)
  rw [integral_sub (integrable_const _) h.isCenteredFiniteVar.integrable_sq,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hpos_diff
  linarith

end SymmetricPositiveDensity

/-! ### 2. Symmetric Integral Identities under Negation Invariance -/

section SymmetricIntegrals

theorem setIntegral_neg_eq_preimage {μ : Measure ℝ} [μ.IsNegInvariant] (g : ℝ → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) (hg : AEStronglyMeasurable g μ) :
    ∫ x in s, g x ∂μ = ∫ x in Neg.neg ⁻¹' s, g (-x) ∂μ := by
  have hneg : μ.map Neg.neg = μ := by
    rw [← Measure.neg_def]; exact Measure.IsNegInvariant.neg_eq_self
  conv_lhs => rw [← hneg]
  rw [setIntegral_map hs (by rwa [hneg]) measurable_neg.aemeasurable]

theorem integral_Iic_neg_sq {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    ∫ x in Iic (-t), x ^ 2 ∂μ = ∫ x in Ici t, x ^ 2 ∂μ := by
  rw [setIntegral_neg_eq_preimage _ measurableSet_Iic (by fun_prop),
    show Neg.neg ⁻¹' Iic (-t) = Ici t by ext x; simp]
  exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by ring

theorem integral_Iio_neg_sq {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    ∫ x in Iio (-t), x ^ 2 ∂μ = ∫ x in Ioi t, x ^ 2 ∂μ := by
  rw [setIntegral_neg_eq_preimage _ measurableSet_Iio (by fun_prop),
    show Neg.neg ⁻¹' Iio (-t) = Ioi t by ext x; simp]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring

theorem integral_Iic_neg_id {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    ∫ x in Iic (-t), x ∂μ = -∫ x in Ici t, x ∂μ := by
  rw [setIntegral_neg_eq_preimage _ measurableSet_Iic (by fun_prop),
    show Neg.neg ⁻¹' Iic (-t) = Ici t by ext x; simp, integral_neg]

theorem integral_Iio_neg_id {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    ∫ x in Iio (-t), x ∂μ = -∫ x in Ioi t, x ∂μ := by
  rw [setIntegral_neg_eq_preimage _ measurableSet_Iio (by fun_prop),
    show Neg.neg ⁻¹' Iio (-t) = Ioi t by ext x; simp, integral_neg]

theorem integral_Ioc_neg_zero_sq {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    ∫ x in Ioc (-t) 0, x ^ 2 ∂μ = ∫ x in Ico 0 t, x ^ 2 ∂μ := by
  rw [setIntegral_neg_eq_preimage _ measurableSet_Ioc (by fun_prop),
    show Neg.neg ⁻¹' Ioc (-t) 0 = Ico 0 t by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by ring

theorem integral_Iic_zero_sq {μ : Measure ℝ} [μ.IsNegInvariant] [NullSingletonClass μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x in Iic 0, x ^ 2 ∂μ = (∫ x, x ^ 2 ∂μ) / 2 := by
  have h1 : ∫ x in Iic (0 : ℝ), x ^ 2 ∂μ = ∫ x in Ioi (0 : ℝ), x ^ 2 ∂μ := by
    have h0 := integral_Iic_neg_sq (μ := μ) 0
    rw [neg_zero] at h0; rwa [setIntegral_congr_set Ioi_ae_eq_Ici]
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hsq.integrableOn
    hsq.integrableOn
  linarith

theorem integral_Iio_zero_sq {μ : Measure ℝ} [μ.IsNegInvariant] [NullSingletonClass μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x in Iio 0, x ^ 2 ∂μ = (∫ x, x ^ 2 ∂μ) / 2 := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic, integral_Iic_zero_sq hsq]

theorem integral_Ici_zero_sq {μ : Measure ℝ} [μ.IsNegInvariant] [NullSingletonClass μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x in Ici 0, x ^ 2 ∂μ = (∫ x, x ^ 2 ∂μ) / 2 := by
  have h0 := (integral_Iic_neg_sq (μ := μ) 0).symm
  rwa [neg_zero, integral_Iic_zero_sq hsq] at h0

theorem integral_Ioi_zero_sq {μ : Measure ℝ} [μ.IsNegInvariant] [NullSingletonClass μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x in Ioi 0, x ^ 2 ∂μ = (∫ x, x ^ 2 ∂μ) / 2 := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, integral_Ici_zero_sq hsq]

theorem ex2z_eq_zero_of_isSymmetricDesign {μ : Measure ℝ} [μ.IsNegInvariant]
    (hμ : IsCenteredFiniteVar μ) {p : ℝ → ℝ} (hp : IsRandomizedTest p)
    (hsym : IsSymmetricDesign p) : ex2z μ p = 0 := by
  have hneg : μ.map Neg.neg = μ := by
    rw [← Measure.neg_def]; exact Measure.IsNegInvariant.neg_eq_self
  have hint_sq := hμ.integrable_sq
  have hint_p := ex2z_integrable hμ hp
  have hsm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 * p x) (μ.map Neg.neg) := by
    rw [hneg]; exact hint_p.aestronglyMeasurable
  have hswap : ∫ x, x ^ 2 * p x ∂μ = ∫ x, x ^ 2 * (1 - p x) ∂μ := by
    conv_lhs => rw [← hneg]
    rw [integral_map measurable_neg.aemeasurable hsm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [isSymmetricDesign_iff.mp hsym x]; ring
  have hsub : ∫ x, x ^ 2 * (1 - p x) ∂μ = (∫ x, x ^ 2 ∂μ) - ∫ x, x ^ 2 * p x ∂μ := by
    have heq : (fun x : ℝ ↦ x ^ 2 * (1 - p x)) = fun x ↦ x ^ 2 - x ^ 2 * p x :=
      funext fun x ↦ by ring
    rw [heq, integral_sub hint_sq hint_p]
  rw [hsub] at hswap; rw [ex2z_def]; linarith

end SymmetricIntegrals

/-! ### 3. Truncated Fubini Integration by Parts and Exact Moment Differentiability -/

section TruncatedMoments

private lemma integrableOn_id {μ : Measure ℝ} (hint : Integrable id μ) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ x) s μ := hint.integrableOn

/-- Fubini integration by parts on `Ioc a t` for any `C¹` function `g` with continuous derivative
`g'`, requiring no continuity of a density. -/
theorem integral_Ioc_eq_sub_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {a t : ℝ} (hat : a ≤ t) :
    ∫ x in Ioc a t, g x ∂μ =
      g t * cdf μ t - g a * cdf μ a - ∫ s in a..t, g' s * cdf μ s := by
  let F : ℝ → ℝ → ℝ := fun x s ↦ if x ≤ s then g' s else 0
  have hF_meas : Measurable (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hg'.measurable.comp measurable_snd) measurable_const
  have hF_int : IntegrableOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Ioc a t ×ˢ Ioc a t) (μ.prod volume) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg'.continuousOn.norm
    have hfin : (μ.prod volume) (Ioc a t ×ˢ Ioc a t) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (measure_lt_top μ _) measure_Ioc_lt_top
    refine IntegrableOn.of_bound hfin hF_meas.aestronglyMeasurable (max C 0) ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz ↦ ?_
    dsimp [F]; split_ifs
    · exact (hC ⟨z.2, Ioc_subset_Icc_self hz.2, rfl⟩).trans (le_max_left _ _)
    · simp
  have hfub1 := setIntegral_prod (fun z : ℝ × ℝ ↦ F z.1 z.2) hF_int
  have hfub2 : ∫ z in Ioc a t ×ˢ Ioc a t, F z.1 z.2 ∂(μ.prod volume) =
      ∫ s in Ioc a t, ∫ x in Ioc a t, F x s ∂μ ∂volume := by
    have hF_int' : Integrable (fun z : ℝ × ℝ ↦ F z.1 z.2)
        ((μ.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
      rw [Measure.prod_restrict]; exact hF_int
    rw [← Measure.prod_restrict]; exact integral_prod_symm _ hF_int'
  have lhs_eq : ∫ x in Ioc a t, ∫ s in Ioc a t, F x s ∂volume ∂μ =
      g t * (cdf μ t - cdf μ a) - ∫ x in Ioc a t, g x ∂μ := by
    have hinner : ∀ x ∈ Ioc a t, ∫ s in Ioc a t, F x s ∂volume = g t - g x := fun x hx ↦ by
      have hind : (fun s ↦ F x s) = (Ici x).indicator g' := by ext s; simp [F, Set.indicator_apply]
      have hinter : Ioc a t ∩ Ici x = Icc x t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, hst⟩, hxs⟩ ↦ ⟨hxs, hst⟩, fun ⟨hxs, hst⟩ ↦ ⟨⟨hx.1.trans_le hxs, hst⟩, hxs⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Ici, hinter,
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hx.2]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg y)
        (hg'.intervalIntegrable _ _)
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
    rw [integral_sub integrableOn_const hg_cont.integrableOn_Ioc,
      setIntegral_const, smul_eq_mul, mul_comm, Measure.measureReal_Ioc_eq_cdf_sub μ hat]
  have rhs_eq : ∫ s in Ioc a t, ∫ x in Ioc a t, F x s ∂μ ∂volume =
      (∫ s in a..t, g' s * cdf μ s) - cdf μ a * (g t - g a) := by
    have hinner : ∀ s ∈ Ioc a t, ∫ x in Ioc a t, F x s ∂μ = g' s * (cdf μ s - cdf μ a) :=
      fun s hs ↦ by
        have hind : (fun x ↦ F x s) = (Iic s).indicator (fun _ ↦ g' s) := by
          ext x; simp [F, Set.indicator_apply]
        have hinter : Ioc a t ∩ Iic s = Ioc a s := by
          ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun ⟨⟨hax, _⟩, hxs⟩ ↦ ⟨hax, hxs⟩, fun ⟨hax, hxs⟩ ↦ ⟨⟨hax, hxs.trans hs.2⟩, hxs⟩⟩
        rw [hind, setIntegral_indicator measurableSet_Iic, hinter, setIntegral_const, smul_eq_mul,
          mul_comm, Measure.measureReal_Ioc_eq_cdf_sub μ hs.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hat]
    have hsplit : (fun s ↦ g' s * (cdf μ s - cdf μ a)) =
        fun s ↦ g' s * cdf μ s - cdf μ a * g' s := funext fun s ↦ by ring
    have hint1 : IntervalIntegrable (fun s ↦ g' s * cdf μ s) volume a t := by
      have hcomm : (fun s ↦ g' s * cdf μ s) = fun s ↦ cdf μ s * g' s := funext fun s ↦ mul_comm _ _
      rw [hcomm]; exact (monotone_cdf μ).intervalIntegrable.mul_continuousOn hg'.continuousOn
    rw [hsplit, intervalIntegral.integral_sub hint1 ((hg'.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg y) (hg'.intervalIntegrable _ _)]
  have heq := hfub1.symm.trans hfub2
  rw [lhs_eq, rhs_eq] at heq; linarith

theorem integral_Ioc_id_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {a t : ℝ} (hat : a ≤ t) :
    ∫ x in Ioc a t, x ∂μ = t * cdf μ t - a * cdf μ a - ∫ s in a..t, cdf μ s := by
  simpa using integral_Ioc_eq_sub_intervalIntegral (μ := μ)
    (fun x ↦ hasDerivAt_id x) continuous_const hat

theorem integral_Ioc_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {a t : ℝ} (hat : a ≤ t) :
    ∫ x in Ioc a t, x ^ 2 ∂μ =
      t ^ 2 * cdf μ t - a ^ 2 * cdf μ a - ∫ s in a..t, 2 * s * cdf μ s :=
  integral_Ioc_eq_sub_intervalIntegral (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (continuous_const.mul continuous_id) hat

theorem hasDerivAt_integral_Iic_of_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hint : Integrable g μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, g x ∂μ) (g t₀ * f₀) t₀ := by
  let a : ℝ := t₀ - 1
  let c : ℝ := (∫ x in Iic a, g x ∂μ) - g a * cdf μ a
  let F : ℝ → ℝ := fun t ↦ c + g t * cdf μ t - ∫ s in a..t, g' s * cdf μ s
  have hF_deriv : HasDerivAt F (g t₀ * f₀) t₀ := by
    have h1 := ((hg t₀).mul hcdf).const_add c
    have hint_cd : IntervalIntegrable (fun s ↦ g' s * cdf μ s) volume a t₀ := by
      have hcomm : (fun s ↦ g' s * cdf μ s) = fun s ↦ cdf μ s * g' s := funext fun s ↦ mul_comm _ _
      rw [hcomm]; exact (monotone_cdf μ).intervalIntegrable.mul_continuousOn hg'.continuousOn
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ g' s * cdf μ s) (𝓝 t₀) :=
      (hg'.measurable.mul (monotone_cdf μ).measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    have h2 := intervalIntegral.integral_hasDerivAt_right hint_cd hmeas
      (hg'.continuousAt.mul hcdf.continuousAt)
    have hsub := h1.sub h2
    have heq_f' : g' t₀ * cdf μ t₀ + g t₀ * f₀ - g' t₀ * cdf μ t₀ = g t₀ * f₀ := by ring
    rwa [heq_f'] at hsub
  have hev : (fun t ↦ ∫ x in Iic t, g x ∂μ) =ᶠ[𝓝 t₀] F := by
    filter_upwards [Ioi_mem_nhds (by linarith : a < t₀)] with t ht
    have hsub : (∫ x in Iic t, g x ∂μ) - ∫ x in Iic a, g x ∂μ = ∫ x in Ioc a t, g x ∂μ := by
      rw [intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn,
        intervalIntegral.integral_of_le ht.le]
    rw [integral_Ioc_eq_sub_intervalIntegral hg hg' ht.le] at hsub
    dsimp [F, c]; linarith
  exact hF_deriv.congr_of_eventuallyEq hev

theorem hasDerivAt_integral_Iic_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, x ∂μ) (t₀ * f₀) t₀ :=
  hasDerivAt_integral_Iic_of_hasDerivAt (fun x ↦ hasDerivAt_id x) continuous_const hint hcdf

theorem hasDerivAt_integral_Iic_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, x ^ 2 ∂μ) (t₀ ^ 2 * f₀) t₀ :=
  hasDerivAt_integral_Iic_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (continuous_const.mul continuous_id) hint hcdf

theorem hasDerivAt_integral_Ioi_of_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hint : Integrable g μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, g x ∂μ) (-(g t₀ * f₀)) t₀ := by
  have heq : (fun t ↦ ∫ x in Ioi t, g x ∂μ) = fun t ↦ (∫ x, g x ∂μ) - ∫ x in Iic t, g x ∂μ := by
    ext t
    linarith [intervalIntegral.integral_Iic_add_Ioi (b := t) hint.integrableOn hint.integrableOn]
  rw [heq]
  exact (hasDerivAt_integral_Iic_of_hasDerivAt hg hg' hint hcdf).const_sub _

theorem hasDerivAt_integral_Ioi_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, x ∂μ) (-(t₀ * f₀)) t₀ :=
  hasDerivAt_integral_Ioi_of_hasDerivAt (fun x ↦ hasDerivAt_id x) continuous_const hint hcdf

theorem hasDerivAt_integral_Ioi_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t₀ f₀ : ℝ} (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, x ^ 2 ∂μ) (-(t₀ ^ 2 * f₀)) t₀ :=
  hasDerivAt_integral_Ioi_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (continuous_const.mul continuous_id) hint hcdf

theorem integral_Iio_eq_integral_Iic {μ : Measure ℝ} [NullSingletonClass μ] (g : ℝ → ℝ) (t : ℝ) :
    ∫ x in Iio t, g x ∂μ = ∫ x in Iic t, g x ∂μ :=
  setIntegral_congr_set Iio_ae_eq_Iic

theorem integral_Ici_eq_integral_Ioi {μ : Measure ℝ} [NullSingletonClass μ] (g : ℝ → ℝ) (t : ℝ) :
    ∫ x in Ici t, g x ∂μ = ∫ x in Ioi t, g x ∂μ :=
  setIntegral_congr_set Ioi_ae_eq_Ici.symm

theorem hasDerivAt_integral_Iio_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {t₀ f₀ : ℝ}
    (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Iio t, x ∂μ) (t₀ * f₀) t₀ := by
  simpa only [integral_Iio_eq_integral_Iic] using hasDerivAt_integral_Iic_id hint hcdf

theorem hasDerivAt_integral_Iio_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t₀ f₀ : ℝ}
    (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Iio t, x ^ 2 ∂μ) (t₀ ^ 2 * f₀) t₀ := by
  simpa only [integral_Iio_eq_integral_Iic] using hasDerivAt_integral_Iic_sq hint hcdf

theorem hasDerivAt_integral_Ici_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {t₀ f₀ : ℝ}
    (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Ici t, x ∂μ) (-(t₀ * f₀)) t₀ := by
  simpa only [integral_Ici_eq_integral_Ioi] using hasDerivAt_integral_Ioi_id hint hcdf

theorem hasDerivAt_integral_Ici_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t₀ f₀ : ℝ}
    (hcdf : HasDerivAt (cdf μ) f₀ t₀) :
    HasDerivAt (fun t ↦ ∫ x in Ici t, x ^ 2 ∂μ) (-(t₀ ^ 2 * f₀)) t₀ := by
  simpa only [integral_Ici_eq_integral_Ioi] using hasDerivAt_integral_Ioi_sq hint hcdf

private lemma tendsto_integral_Iic_of_ae_pointwise {μ : Measure ℝ} {g gLim : ℝ → ℝ}
    (hg : Integrable g μ) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t ↦ (Iic t).indicator g x) l (𝓝 (gLim x))) :
    Tendsto (fun t ↦ ∫ x in Iic t, g x ∂μ) l (𝓝 (∫ x, gLim x ∂μ)) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hut
  have hmeas : ∀ n, AEStronglyMeasurable ((Iic (u n)).indicator g) μ :=
    fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Iic
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖(Iic (u n)).indicator g x‖ ≤ ‖g x‖ := fun n ↦
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Iic (u n) <;> simp [hx]
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (Iic (u n)).indicator g x) atTop (𝓝 (gLim x)) := by
    filter_upwards [hlim] with x hx; exact hx.comp hut
  simpa only [Function.comp_def, integral_indicator measurableSet_Iic] using
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖) hmeas hg.norm hbound hlim'

theorem continuous_integral_Iic {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) : Continuous (fun t ↦ ∫ x in Iic t, g x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun t ↦ (Iic t).indicator g x) (𝓝 t₀) (𝓝 ((Iic t₀).indicator g x)) := by
    have hne : ∀ᵐ x ∂μ, x ≠ t₀ := by rw [ae_iff]; simp [measure_singleton t₀]
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(eventually_gt_nhds hlt).mono fun _ hn ↦ hn.le] with t ht
      simp [Set.indicator_of_mem (mem_Iic.mpr hlt.le), Set.indicator_of_mem (mem_Iic.mpr ht)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_nhds hgt] with t ht
      simp [not_le_of_gt ht, not_le_of_gt hgt]
  change Tendsto (fun t ↦ ∫ x in Iic t, g x ∂μ) (𝓝 t₀) (𝓝 (∫ x in Iic t₀, g x ∂μ))
  rw [← integral_indicator measurableSet_Iic]
  exact tendsto_integral_Iic_of_ae_pointwise hg hlim

theorem continuous_integral_Iio {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) : Continuous (fun t ↦ ∫ x in Iio t, g x ∂μ) := by
  simpa only [integral_Iio_eq_integral_Iic] using continuous_integral_Iic hg

theorem continuous_integral_Ioi {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) : Continuous (fun t ↦ ∫ x in Ioi t, g x ∂μ) := by
  have heq : (fun t ↦ ∫ x in Ioi t, g x ∂μ) = fun t ↦ (∫ x, g x ∂μ) - ∫ x in Iic t, g x ∂μ := by
    ext t; linarith [intervalIntegral.integral_Iic_add_Ioi (b := t) hg.integrableOn hg.integrableOn]
  rw [heq]; exact continuous_const.sub (continuous_integral_Iic hg)

theorem continuous_integral_Ici {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) : Continuous (fun t ↦ ∫ x in Ici t, g x ∂μ) := by
  simpa only [integral_Ici_eq_integral_Ioi] using continuous_integral_Ioi hg

theorem tendsto_integral_Iic_atTop {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g μ) :
    Tendsto (fun t ↦ ∫ x in Iic t, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_Iic_of_ae_pointwise hg (Eventually.of_forall fun x ↦
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop x] with t ht
      simp [Set.indicator_of_mem (mem_Iic.mpr ht)])

theorem tendsto_integral_Iic_atBot {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g μ) :
    Tendsto (fun t ↦ ∫ x in Iic t, g x ∂μ) atBot (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  exact tendsto_integral_Iic_of_ae_pointwise (gLim := fun _ ↦ 0) hg
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_lt_atBot x] with t ht; simp [not_le_of_gt ht])

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Iic_id {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, x ∂μ) (t₀ * f t₀) t₀ :=
  let _ := h.isProbabilityMeasure
  Papers.arxiv_2202_12511.hasDerivAt_integral_Iic_id
    h.isCenteredFiniteVar.integrable_id (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Iic_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, x ^ 2 ∂μ) (t₀ ^ 2 * f t₀) t₀ :=
  let _ := h.isProbabilityMeasure
  Papers.arxiv_2202_12511.hasDerivAt_integral_Iic_sq
    h.isCenteredFiniteVar.integrable_sq (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Iio_id {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Iio t, x ∂μ) (t₀ * f t₀) t₀ :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  Papers.arxiv_2202_12511.hasDerivAt_integral_Iio_id
    h.isCenteredFiniteVar.integrable_id (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Iio_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Iio t, x ^ 2 ∂μ) (t₀ ^ 2 * f t₀) t₀ :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  Papers.arxiv_2202_12511.hasDerivAt_integral_Iio_sq
    h.isCenteredFiniteVar.integrable_sq (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Ioi_id {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, x ∂μ) (-(t₀ * f t₀)) t₀ :=
  let _ := h.isProbabilityMeasure
  Papers.arxiv_2202_12511.hasDerivAt_integral_Ioi_id
    h.isCenteredFiniteVar.integrable_id (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Ioi_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ioi t, x ^ 2 ∂μ) (-(t₀ ^ 2 * f t₀)) t₀ :=
  let _ := h.isProbabilityMeasure
  Papers.arxiv_2202_12511.hasDerivAt_integral_Ioi_sq
    h.isCenteredFiniteVar.integrable_sq (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Ici_id {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ici t, x ∂μ) (-(t₀ * f t₀)) t₀ :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  Papers.arxiv_2202_12511.hasDerivAt_integral_Ici_id
    h.isCenteredFiniteVar.integrable_id (h.hasDerivAt_cdf ht₀)

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Ici_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ici t, x ^ 2 ∂μ) (-(t₀ ^ 2 * f t₀)) t₀ :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  Papers.arxiv_2202_12511.hasDerivAt_integral_Ici_sq
    h.isCenteredFiniteVar.integrable_sq (h.hasDerivAt_cdf ht₀)

end TruncatedMoments

/-! ### 4. Quantile Differentiability and Endpoint Limits -/

section QuantileDifferentiability

theorem hasDerivAt_quantile_of_strictMonoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {I : Set ℝ} (hI : I.OrdConnected) (hae : ∀ᵐ x ∂μ, x ∈ I)
    (hmono : StrictMonoOn (cdf μ) I) {u f₀ : ℝ} (hu : u ∈ Ioo 0 1)
    (hcdf : HasDerivAt (cdf μ) f₀ (μ.quantile u)) (hf₀ : f₀ ≠ 0) :
    HasDerivAt μ.quantile (1 / f₀) u := by
  have hmaps : MapsTo μ.quantile (Ioo 0 1) I := fun _ hv ↦ hI.quantile_mem hae hv.1 hv.2
  have hq_cont : ContinuousAt μ.quantile u :=
    (Measure.continuousOn_quantile_of_strictMonoOn μ hI hmono hmaps).continuousAt
      (Ioo_mem_nhds hu.1 hu.2)
  have hinv : ∀ᶠ y in 𝓝 u, cdf μ (μ.quantile y) = y := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
    exact Measure.cdf_quantile μ hcont hy.1 hy.2
  simpa only [one_div] using hcdf.of_local_left_inverse hq_cont hf₀ hinv

theorem IsSymmetricPositiveDensity.quantile_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {u : ℝ} (hu : u ∈ Ioo 0 1) : μ.quantile u ∈ I :=
  let _ := h.isProbabilityMeasure; h.ordConnected.quantile_mem h.ae_mem hu.1 hu.2

theorem IsSymmetricPositiveDensity.continuousOn_quantile {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : ContinuousOn μ.quantile (Ioo 0 1) :=
  let _ := h.isProbabilityMeasure
  Measure.continuousOn_quantile_of_strictMonoOn μ h.ordConnected h.strictMonoOn_cdf
    (fun _ hu ↦ h.quantile_mem hu)

theorem IsSymmetricPositiveDensity.strictMonoOn_quantile {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) : StrictMonoOn μ.quantile (Ioo 0 1) :=
  Measure.strictMonoOn_quantile μ h.continuous_cdf

theorem IsSymmetricPositiveDensity.hasDerivAt_quantile {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt μ.quantile (1 / f (μ.quantile u)) u :=
  let _ := h.isProbabilityMeasure
  let hq := h.quantile_mem hu
  hasDerivAt_quantile_of_strictMonoOn h.continuous_cdf h.ordConnected h.ae_mem
    h.strictMonoOn_cdf hu (h.hasDerivAt_cdf hq) (h.pos_of_mem hq).ne'

theorem IsSymmetricPositiveDensity.quantile_one_sub {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    μ.quantile (1 - u) = -μ.quantile u := by
  have _ := h.isProbabilityMeasure
  have hu' : 1 - u ∈ Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn μ h.ordConnected h.ae_mem
    h.continuous_cdf h.strictMonoOn_cdf hu').mpr ⟨h.neg_mem_iff.mpr (h.quantile_mem hu), ?_⟩
  rw [h.cdf_neg, Measure.cdf_quantile μ h.continuous_cdf hu.1 hu.2]

theorem IsSymmetricPositiveDensity.quantile_half {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) : μ.quantile (1 / 2) = 0 := by
  have h1 := h.quantile_one_sub (u := 1 / 2) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1; linarith

theorem IsSymmetricPositiveDensity.tendsto_quantile_nhdsLT_one_of_bddAbove {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto μ.quantile (𝓝[<] 1) (𝓝 (sSup I)) := by
  have _ := h.isProbabilityMeasure
  have hI := h.eq_Ioo_of_bddAbove hb
  have hbound : ∀ᵐ x ∂μ, x ≤ sSup I := by
    filter_upwards [h.ae_mem] with x hx; rw [hI] at hx; exact hx.2.le
  have hlt : ∀ x, x < sSup I → cdf μ x < 1 := fun x hx ↦ by
    rcases le_or_gt x (-sSup I) with hx' | hx'
    · rw [(h.cdf_interval_bounds hb).1 x hx']; exact zero_lt_one
    · exact ((h.cdf_interval_bounds hb).2.2 x ⟨hx', hx⟩).2
  exact EReal.tendsto_coe.mp
    (Measure.tendsto_quantile_nhdsLT_one_of_ae_le_of_cdf_lt_one μ hbound hlt)

theorem IsSymmetricPositiveDensity.tendsto_quantile_nhdsGT_zero_of_bddAbove {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto μ.quantile (𝓝[>] 0) (𝓝 (-sSup I)) := by
  have _ := h.isProbabilityMeasure
  have hI := h.eq_Ioo_of_bddAbove hb
  have hbound : ∀ᵐ x ∂μ, -sSup I ≤ x := by
    filter_upwards [h.ae_mem] with x hx; rw [hI] at hx; exact hx.1.le
  have hpos : ∀ x, -sSup I < x → 0 < cdf μ x := fun x hx ↦ by
    rcases lt_or_ge x (sSup I) with hx' | hx'
    · exact ((h.cdf_interval_bounds hb).2.2 x ⟨hx, hx'⟩).1
    · rw [(h.cdf_interval_bounds hb).2.1 x hx']; exact zero_lt_one
  exact EReal.tendsto_coe.mp
    (Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos μ hbound hpos)

theorem IsSymmetricPositiveDensity.tendsto_quantile_nhdsLT_one_of_not_bddAbove {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : ¬ BddAbove I) :
    Tendsto μ.quantile (𝓝[<] 1) atTop := by
  have hI := h.eq_univ_of_not_bddAbove hb
  have hE := Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one μ
    fun x ↦ (h.cdf_mem_Ioo_of_mem (hI ▸ mem_univ x)).2
  rw [tendsto_atTop]; intro M
  exact (hE.eventually (eventually_gt_nhds (EReal.coe_lt_top M))).mono
    fun _ hu ↦ (EReal.coe_lt_coe_iff.mp hu).le

theorem IsSymmetricPositiveDensity.tendsto_quantile_nhdsGT_zero_of_not_bddAbove {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : ¬ BddAbove I) :
    Tendsto μ.quantile (𝓝[>] 0) atBot := by
  have hI := h.eq_univ_of_not_bddAbove hb
  have hE := Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos μ
    fun x ↦ (h.cdf_mem_Ioo_of_mem (hI ▸ mem_univ x)).1
  rw [tendsto_atBot]; intro M
  exact (hE.eventually (eventually_lt_nhds (EReal.bot_lt_coe M))).mono
    fun _ hu ↦ (EReal.coe_lt_coe_iff.mp hu).le

end QuantileDifferentiability

/-! ### 5. Conditional Means, Strict Monotonicity, Derivatives, and Limits -/

section ConditionalMeans

/-- Conditional expectation `E[x | x ≥ t] = (∫ x in Ici t, x ∂μ) / μ.real (Ici t)`. -/
noncomputable def condMeanGe (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ici t, x ∂μ) / μ.real (Ici t)

theorem condMeanGe_def (μ : Measure ℝ) (t : ℝ) :
    condMeanGe μ t = (∫ x in Ici t, x ∂μ) / μ.real (Ici t) := by rfl

/-- Conditional expectation `E[x | x < t] = (∫ x in Iio t, x ∂μ) / μ.real (Iio t)`. -/
noncomputable def condMeanLt (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ x in Iio t, x ∂μ) / μ.real (Iio t)

theorem condMeanLt_def (μ : Measure ℝ) (t : ℝ) :
    condMeanLt μ t = (∫ x in Iio t, x ∂μ) / μ.real (Iio t) := by rfl

theorem condMeanGe_eq_div_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (t : ℝ) :
    condMeanGe μ t = (∫ x in Ici t, x ∂μ) / (1 - cdf μ t) := by
  rw [condMeanGe_def, ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_congr Ioi_ae_eq_Ici]

theorem condMeanLt_eq_div_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (t : ℝ) :
    condMeanLt μ t = (∫ x in Iio t, x ∂μ) / cdf μ t := by
  rw [condMeanLt_def, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]

theorem condMeanLt_lt_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hint : Integrable id μ)
    {t : ℝ} (ht : 0 < μ.real (Iio t)) : condMeanLt μ t < t := by
  rw [condMeanLt_def, div_lt_iff₀ ht]
  have hdiff : 0 < ∫ x in Iio t, (t - x) ∂μ := by
    have hnn : 0 ≤ᵐ[μ.restrict (Iio t)] fun x : ℝ ↦ t - x :=
      ae_restrict_of_forall_mem measurableSet_Iio fun _ hx ↦ sub_nonneg.mpr hx.le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
      ((integrableOn_const).sub (integrableOn_id hint _))]
    have heq : Function.support (fun x : ℝ ↦ t - x) ∩ Iio t = Iio t := by
      ext x; simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_Iio,
        and_iff_right_iff_imp]
      exact fun hx htx ↦ hx.ne htx.symm
    rw [heq]
    exact pos_iff_ne_zero.mpr (mt (fun h0 ↦ by simp [measureReal_def, h0]) ht.ne')
  rw [integral_sub integrableOn_const (integrableOn_id hint _),
    setIntegral_const, smul_eq_mul] at hdiff
  linarith

theorem le_condMeanGe_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hint : Integrable id μ)
    {t : ℝ} (ht : 0 < μ.real (Ici t)) : t ≤ condMeanGe μ t := by
  rw [condMeanGe_def, le_div_iff₀ ht]
  have hle : ∫ _x in Ici t, t ∂μ ≤ ∫ x in Ici t, x ∂μ :=
    setIntegral_mono_on integrableOn_const (integrableOn_id hint _) measurableSet_Ici fun _ hx ↦ hx
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle

theorem lt_condMeanGe_of_pos_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ] (hint : Integrable id μ)
    {t : ℝ} (ht : 0 < μ.real (Ioi t)) : t < condMeanGe μ t := by
  have hci : 0 < μ.real (Ici t) := lt_of_lt_of_le ht (measureReal_mono Ioi_subset_Ici_self)
  rw [condMeanGe_def, lt_div_iff₀ hci]
  have hdiff : 0 < ∫ x in Ici t, (x - t) ∂μ := by
    have hnn : 0 ≤ᵐ[μ.restrict (Ici t)] fun x : ℝ ↦ x - t :=
      ae_restrict_of_forall_mem measurableSet_Ici fun _ hx ↦ sub_nonneg.mpr hx
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
      ((integrableOn_id hint _).sub integrableOn_const)]
    have hsub : Ioi t ⊆ Function.support (fun x : ℝ ↦ x - t) ∩ Ici t :=
      fun _ hx ↦ ⟨sub_ne_zero.mpr hx.ne', hx.le⟩
    exact lt_of_lt_of_le
      (pos_iff_ne_zero.mpr (mt (fun h0 ↦ by simp [measureReal_def, h0]) ht.ne'))
      (measure_mono hsub)
  rw [integral_sub (integrableOn_id hint _) integrableOn_const,
    setIntegral_const, smul_eq_mul] at hdiff
  linarith

theorem strictMonoOn_condMeanGe_of_strictMonoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {I : Set ℝ}
    (hmono : StrictMonoOn (cdf μ) I) (hlt1 : ∀ t ∈ I, cdf μ t < 1) :
    StrictMonoOn (condMeanGe μ) I := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hm12 : 0 < μ.real (Ico t₁ t₂) := by
    rw [measureReal_congr Ico_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ hlt.le, sub_pos]
    exact hmono ht₁ ht₂ hlt
  have hm2 : 0 < μ.real (Ici t₂) := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact sub_pos.mpr (hlt1 t₂ ht₂)
  have hunion : Ico t₁ t₂ ∪ Ici t₂ = Ici t₁ := Set.Ico_union_Ici_eq_Ici hlt.le
  have hdisj : Disjoint (Ico t₁ t₂) (Ici t₂) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2
  have hm1 : μ.real (Ici t₁) = μ.real (Ico t₁ t₂) + μ.real (Ici t₂) := by
    rw [← hunion, measureReal_union hdisj measurableSet_Ici]
  have hA1 : ∫ x in Ici t₁, x ∂μ = (∫ x in Ico t₁ t₂, x ∂μ) + ∫ x in Ici t₂, x ∂μ := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ici
      (integrableOn_id hint _) (integrableOn_id hint _)]
  have hA12_lt : ∫ x in Ico t₁ t₂, x ∂μ < t₂ * μ.real (Ico t₁ t₂) := by
    have hdiff : 0 < ∫ x in Ico t₁ t₂, (t₂ - x) ∂μ := by
      have hnn : 0 ≤ᵐ[μ.restrict (Ico t₁ t₂)] fun x : ℝ ↦ t₂ - x :=
        ae_restrict_of_forall_mem measurableSet_Ico fun _ hx ↦ sub_nonneg.mpr hx.2.le
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
        ((integrableOn_const).sub (integrableOn_id hint _)),
        show Function.support (fun x : ℝ ↦ t₂ - x) ∩ Ico t₁ t₂ = Ico t₁ t₂ by
          ext x; simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_Ico,
            and_iff_right_iff_imp]; exact fun hx htx ↦ hx.2.ne htx.symm]
      exact pos_iff_ne_zero.mpr (mt (fun h0 ↦ by simp [measureReal_def, h0]) hm12.ne')
    rw [integral_sub integrableOn_const (integrableOn_id hint _),
      setIntegral_const, smul_eq_mul] at hdiff; linarith
  have ht2_le_A2 : t₂ * μ.real (Ici t₂) ≤ ∫ x in Ici t₂, x ∂μ := by
    have hle := le_condMeanGe_of_pos hint hm2; rwa [condMeanGe_def, le_div_iff₀ hm2] at hle
  have hmul : (∫ x in Ico t₁ t₂, x ∂μ) * μ.real (Ici t₂) <
      (∫ x in Ici t₂, x ∂μ) * μ.real (Ico t₁ t₂) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hA12_lt hm2)
      (by linarith [mul_le_mul_of_nonneg_right ht2_le_A2 hm12.le])
  rw [condMeanGe_def, condMeanGe_def, hm1, hA1, div_lt_div_iff₀ (by linarith) hm2]; linarith

theorem strictMonoOn_condMeanLt_of_strictMonoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) {I : Set ℝ}
    (hmono : StrictMonoOn (cdf μ) I) (hpos0 : ∀ t ∈ I, 0 < cdf μ t) :
    StrictMonoOn (condMeanLt μ) I := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hm1 : 0 < μ.real (Iio t₁) := by
    rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]; exact hpos0 t₁ ht₁
  have hm12 : 0 < μ.real (Ico t₁ t₂) := by
    rw [measureReal_congr Ico_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub μ hlt.le, sub_pos]
    exact hmono ht₁ ht₂ hlt
  have hunion : Iio t₁ ∪ Ico t₁ t₂ = Iio t₂ := Set.Iio_union_Ico_eq_Iio hlt.le
  have hdisj : Disjoint (Iio t₁) (Ico t₁ t₂) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1 hx2.1
  have hm2 : μ.real (Iio t₂) = μ.real (Iio t₁) + μ.real (Ico t₁ t₂) := by
    rw [← hunion, measureReal_union hdisj measurableSet_Ico]
  have hA2 : ∫ x in Iio t₂, x ∂μ = (∫ x in Iio t₁, x ∂μ) + ∫ x in Ico t₁ t₂, x ∂μ := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (integrableOn_id hint _) (integrableOn_id hint _)]
  have hA1_lt : ∫ x in Iio t₁, x ∂μ < t₁ * μ.real (Iio t₁) := by
    have hlt1 := condMeanLt_lt_of_pos hint hm1; rwa [condMeanLt_def, div_lt_iff₀ hm1] at hlt1
  have ht1_le_A12 : t₁ * μ.real (Ico t₁ t₂) ≤ ∫ x in Ico t₁ t₂, x ∂μ := by
    have hle := setIntegral_mono_on integrableOn_const (integrableOn_id hint _)
      measurableSet_Ico fun _ (hx : _ ∈ Ico t₁ t₂) ↦ hx.1
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hmul : (∫ x in Iio t₁, x ∂μ) * μ.real (Ico t₁ t₂) <
      (∫ x in Ico t₁ t₂, x ∂μ) * μ.real (Iio t₁) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hA1_lt hm12)
      (by linarith [mul_le_mul_of_nonneg_right ht1_le_A12 hm1.le])
  rw [condMeanLt_def, condMeanLt_def, hm2, hA2, div_lt_div_iff₀ hm1 (by linarith)]; linarith

theorem IsSymmetricPositiveDensity.strictMonoOn_condMeanGe {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) : StrictMonoOn (condMeanGe μ) I :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  strictMonoOn_condMeanGe_of_strictMonoOn h.isCenteredFiniteVar.integrable_id
    h.strictMonoOn_cdf fun _ ht ↦ (h.cdf_mem_Ioo_of_mem ht).2

theorem IsSymmetricPositiveDensity.strictMonoOn_condMeanLt {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) : StrictMonoOn (condMeanLt μ) I :=
  let _ := h.isProbabilityMeasure; let _ := h.noAtoms
  strictMonoOn_condMeanLt_of_strictMonoOn h.isCenteredFiniteVar.integrable_id
    h.strictMonoOn_cdf fun _ ht ↦ (h.cdf_mem_Ioo_of_mem ht).1

theorem IsSymmetricPositiveDensity.strictAntiOn_neg_condMeanLt {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    StrictAntiOn (fun t ↦ -condMeanLt μ t) I :=
  fun _ ha _ hb hab ↦ neg_lt_neg (h.strictMonoOn_condMeanLt ha hb hab)

private lemma integral_Iio_add_Ici_id_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (t : ℝ) :
    (∫ x in Iio t, x ∂μ) + ∫ x in Ici t, x ∂μ = 0 := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have hint := integrableOn_id h.isCenteredFiniteVar.integrable_id
  rw [integral_Iio_eq_integral_Iic, integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_Iic_add_Ioi (hint _) (hint _),
    h.isCenteredFiniteVar.integral_id_eq_zero]

private lemma measureReal_Ici_pos_of_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {t : ℝ} (ht : t ∈ I) : 0 < μ.real (Ici t) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact sub_pos.mpr (h.cdf_mem_Ioo_of_mem ht).2

private lemma measureReal_Iio_pos_of_mem {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {t : ℝ} (ht : t ∈ I) : 0 < μ.real (Iio t) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  exact (h.cdf_mem_Ioo_of_mem ht).1

theorem IsSymmetricPositiveDensity.condMeanGe_pos {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {t : ℝ} (ht : t ∈ I) : 0 < condMeanGe μ t := by
  have _ := h.isProbabilityMeasure
  have hsum := integral_Iio_add_Ici_id_eq_zero h t
  have hci := measureReal_Ici_pos_of_mem h ht
  have hio := measureReal_Iio_pos_of_mem h ht
  rw [condMeanGe_def, lt_div_iff₀ hci, zero_mul]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hlt := condMeanLt_lt_of_pos h.isCenteredFiniteVar.integrable_id hio
    rw [condMeanLt_def, div_lt_iff₀ hio] at hlt
    linarith [hlt.trans_le (mul_nonpos_of_nonpos_of_nonneg ht0 hio.le)]
  · have hle := le_condMeanGe_of_pos h.isCenteredFiniteVar.integrable_id hci
    rw [condMeanGe_def, le_div_iff₀ hci] at hle
    exact (mul_pos ht0 hci).trans_le hle

theorem IsSymmetricPositiveDensity.condMeanLt_neg {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) {t : ℝ} (ht : t ∈ I) : condMeanLt μ t < 0 := by
  have hsum := integral_Iio_add_Ici_id_eq_zero h t
  have hci := measureReal_Ici_pos_of_mem h ht
  have hio := measureReal_Iio_pos_of_mem h ht
  have hpos_ge := h.condMeanGe_pos ht
  rw [condMeanGe_def, lt_div_iff₀ hci, zero_mul] at hpos_ge
  rw [condMeanLt_def, div_lt_iff₀ hio, zero_mul]; linarith

theorem IsSymmetricPositiveDensity.hasDerivAt_condMeanGe {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (condMeanGe μ)
      (f t₀ * (∫ x in Ici t₀, (x - t₀) ∂μ) / (1 - cdf μ t₀) ^ 2) t₀ := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [show condMeanGe μ = fun t ↦ (∫ x in Ici t, x ∂μ) / (1 - cdf μ t) from
    funext condMeanGe_eq_div_one_sub_cdf]
  have hdiv := (h.hasDerivAt_integral_Ici_id ht₀).fun_div ((h.hasDerivAt_cdf ht₀).const_sub 1)
    (sub_ne_zero.mpr (h.cdf_mem_Ioo_of_mem ht₀).2.ne')
  have hsplit : ∫ x in Ici t₀, (x - t₀) ∂μ = (∫ x in Ici t₀, x ∂μ) - t₀ * (1 - cdf μ t₀) := by
    rw [integral_sub (integrableOn_id h.isCenteredFiniteVar.integrable_id _) integrableOn_const,
      setIntegral_const, smul_eq_mul, mul_comm, ← measureReal_congr Ioi_ae_eq_Ici,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hder : (-(t₀ * f t₀) * (1 - cdf μ t₀) - (∫ x in Ici t₀, x ∂μ) * (-f t₀)) /
      (1 - cdf μ t₀) ^ 2 =
      f t₀ * (∫ x in Ici t₀, (x - t₀) ∂μ) / (1 - cdf μ t₀) ^ 2 := by rw [hsplit]; ring
  rwa [hder] at hdiv

theorem IsSymmetricPositiveDensity.hasDerivAt_condMeanLt {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (condMeanLt μ)
      (f t₀ * (∫ x in Iio t₀, (t₀ - x) ∂μ) / (cdf μ t₀) ^ 2) t₀ := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [show condMeanLt μ = fun t ↦ (∫ x in Iio t, x ∂μ) / cdf μ t from
    funext condMeanLt_eq_div_cdf]
  have hdiv := (h.hasDerivAt_integral_Iio_id ht₀).fun_div (h.hasDerivAt_cdf ht₀)
    (h.cdf_mem_Ioo_of_mem ht₀).1.ne'
  have hsplit : ∫ x in Iio t₀, (t₀ - x) ∂μ = t₀ * cdf μ t₀ - ∫ x in Iio t₀, x ∂μ := by
    rw [integral_sub integrableOn_const (integrableOn_id h.isCenteredFiniteVar.integrable_id _),
      setIntegral_const, smul_eq_mul, mul_comm, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  have hder : (t₀ * f t₀ * cdf μ t₀ - (∫ x in Iio t₀, x ∂μ) * f t₀) / (cdf μ t₀) ^ 2 =
      f t₀ * (∫ x in Iio t₀, (t₀ - x) ∂μ) / (cdf μ t₀) ^ 2 := by rw [hsplit]; ring
  rwa [hder] at hdiv

theorem IsSymmetricPositiveDensity.continuousOn_condMeanGe {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) : ContinuousOn (condMeanGe μ) I :=
  fun _ ht ↦ (h.hasDerivAt_condMeanGe ht).continuousAt.continuousWithinAt

theorem IsSymmetricPositiveDensity.continuousOn_condMeanLt {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) : ContinuousOn (condMeanLt μ) I :=
  fun _ ht ↦ (h.hasDerivAt_condMeanLt ht).continuousAt.continuousWithinAt

theorem IsSymmetricPositiveDensity.hasDerivAt_integral_Iio_sub_id {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ t * cdf μ t - ∫ x in Iio t, x ∂μ) (cdf μ t₀) t₀ := by
  have h1 : HasDerivAt (fun t ↦ t * cdf μ t) (1 * cdf μ t₀ + t₀ * f t₀) t₀ :=
    (hasDerivAt_id t₀).mul (h.hasDerivAt_cdf ht₀)
  have heq : (1 * cdf μ t₀ + t₀ * f t₀) - t₀ * f t₀ = cdf μ t₀ := by ring
  simpa only [heq] using h1.fun_sub (h.hasDerivAt_integral_Iio_id ht₀)

theorem IsSymmetricPositiveDensity.integral_Iio_sub_id_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (t : ℝ) :
    t * cdf μ t - ∫ x in Iio t, x ∂μ = ∫ x in Iio t, (t - x) ∂μ := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [integral_sub integrableOn_const (integrableOn_id h.isCenteredFiniteVar.integrable_id _),
    setIntegral_const, smul_eq_mul, mul_comm, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]

private lemma integral_Ioi_sSup_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) (g : ℝ → ℝ) :
    ∫ x in Ioi (sSup I), g x ∂μ = 0 := by
  have hsub : Ioi (sSup I) ⊆ Iᶜ := fun _ hx hyI ↦ not_le_of_gt hx (le_csSup hb hyI)
  simp [Measure.restrict_zero_set (measure_mono_null hsub h.measure_compl)]

private lemma integral_Iic_neg_sSup_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) (g : ℝ → ℝ) :
    ∫ x in Iic (-sSup I), g x ∂μ = 0 := by
  have hI := h.eq_Ioo_of_bddAbove hb
  have hsub : Iic (-sSup I) ⊆ Iᶜ := fun _ hx hyI ↦ by
    rw [hI] at hyI; exact not_lt_of_ge hx hyI.1
  simp [Measure.restrict_zero_set (measure_mono_null hsub h.measure_compl)]

theorem IsSymmetricPositiveDensity.tendsto_condMeanLt_nhdsLT_sSup {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (condMeanLt μ) (𝓝[<] (sSup I)) (𝓝 0) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [show condMeanLt μ = fun t ↦ (∫ x in Iio t, x ∂μ) / cdf μ t from
    funext condMeanLt_eq_div_cdf]
  have hnum_at : ∫ x in Iio (sSup I), x ∂μ = 0 := by
    have hsum := integral_Iio_add_Ici_id_eq_zero h (sSup I)
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_sSup_eq_zero h hb] at hsum; linarith
  have hnum : Tendsto (fun t ↦ ∫ x in Iio t, x ∂μ) (𝓝[<] (sSup I)) (𝓝 0) := by
    rw [← hnum_at]
    exact (continuous_integral_Iio h.isCenteredFiniteVar.integrable_id).continuousWithinAt
  have hden : Tendsto (cdf μ) (𝓝[<] (sSup I)) (𝓝 1) := by
    rw [← (h.cdf_interval_bounds hb).2.1 (sSup I) le_rfl]
    exact h.continuous_cdf.continuousWithinAt
  simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero

theorem IsSymmetricPositiveDensity.tendsto_condMeanLt_atTop {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    Tendsto (condMeanLt μ) atTop (𝓝 0) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [show condMeanLt μ = fun t ↦ (∫ x in Iic t, x ∂μ) / cdf μ t from
    funext fun t ↦ by rw [condMeanLt_eq_div_cdf, integral_Iio_eq_integral_Iic]]
  have hnum : Tendsto (fun t ↦ ∫ x in Iic t, x ∂μ) atTop (𝓝 0) := by
    rw [← h.isCenteredFiniteVar.integral_id_eq_zero]
    exact tendsto_integral_Iic_atTop h.isCenteredFiniteVar.integrable_id
  simpa only [Pi.div_def, zero_div] using hnum.div (tendsto_cdf_atTop μ) one_ne_zero

theorem IsSymmetricPositiveDensity.tendsto_condMeanLt_nhdsGT_neg_sSup {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (condMeanLt μ) (𝓝[>] (-sSup I)) (𝓝 (-sSup I)) := by
  have _ := h.isProbabilityMeasure
  have hR := h.sSup_pos hb; have hI := h.eq_Ioo_of_bddAbove hb
  have hpos_nhds : ∀ᶠ t in 𝓝[>] (-sSup I), 0 < μ.real (Iio t) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : -sSup I < sSup I)] with t ht
    exact measureReal_Iio_pos_of_mem h (hI ▸ ht)
  have hlow : ∀ᶠ t in 𝓝[>] (-sSup I), -sSup I ≤ condMeanLt μ t := by
    filter_upwards [hpos_nhds] with t hpos
    rw [condMeanLt_def, le_div_iff₀ hpos]
    have hae : ∀ᵐ x ∂μ.restrict (Iio t), -sSup I ≤ x := by
      filter_upwards [ae_restrict_of_ae h.ae_mem] with x hx; rw [hI] at hx; exact hx.1.le
    have hle := setIntegral_mono_ae_restrict integrableOn_const
      (integrableOn_id h.isCenteredFiniteVar.integrable_id _) hae
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hupp : ∀ᶠ t in 𝓝[>] (-sSup I), condMeanLt μ t ≤ t :=
    hpos_nhds.mono fun _ hpos ↦ (condMeanLt_lt_of_pos h.isCenteredFiniteVar.integrable_id hpos).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    continuousWithinAt_id hlow hupp

theorem IsSymmetricPositiveDensity.tendsto_condMeanLt_atBot {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : ¬ BddAbove I) :
    Tendsto (condMeanLt μ) atBot atBot := by
  have _ := h.isProbabilityMeasure; have hI := h.eq_univ_of_not_bddAbove hb
  refine tendsto_atBot_mono (fun t ↦ ?_) tendsto_id
  exact (condMeanLt_lt_of_pos h.isCenteredFiniteVar.integrable_id
    (measureReal_Iio_pos_of_mem h (hI ▸ mem_univ t))).le

theorem IsSymmetricPositiveDensity.tendsto_condMeanGe_nhdsGT_neg_sSup {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (condMeanGe μ) (𝓝[>] (-sSup I)) (𝓝 0) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  rw [show condMeanGe μ = fun t ↦ (∫ x in Ici t, x ∂μ) / (1 - cdf μ t) from
    funext condMeanGe_eq_div_one_sub_cdf]
  have hnum_at : ∫ x in Ici (-sSup I), x ∂μ = 0 := by
    have hsum := integral_Iio_add_Ici_id_eq_zero h (-sSup I)
    rw [integral_Iio_eq_integral_Iic, integral_Iic_neg_sSup_eq_zero h hb] at hsum; linarith
  have hnum : Tendsto (fun t ↦ ∫ x in Ici t, x ∂μ) (𝓝[>] (-sSup I)) (𝓝 0) := by
    rw [← hnum_at]
    exact (continuous_integral_Ici h.isCenteredFiniteVar.integrable_id).continuousWithinAt
  have hden : Tendsto (fun t ↦ 1 - cdf μ t) (𝓝[>] (-sSup I)) (𝓝 1) := by
    have hcdf : Tendsto (cdf μ) (𝓝[>] (-sSup I)) (𝓝 0) := by
      rw [← (h.cdf_interval_bounds hb).1 (-sSup I) le_rfl]
      exact h.continuous_cdf.continuousWithinAt
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
  simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero

theorem IsSymmetricPositiveDensity.tendsto_condMeanGe_atBot {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    Tendsto (condMeanGe μ) atBot (𝓝 0) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have heq : condMeanGe μ = fun t ↦ (-∫ x in Iic t, x ∂μ) / (1 - cdf μ t) := by
    ext t
    rw [condMeanGe_eq_div_one_sub_cdf, integral_Ici_eq_integral_Ioi]
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := t)
      (integrableOn_id h.isCenteredFiniteVar.integrable_id _)
      (integrableOn_id h.isCenteredFiniteVar.integrable_id _)
    rw [h.isCenteredFiniteVar.integral_id_eq_zero] at hsum
    congr 1; linarith
  rw [heq]
  have hint : Integrable (fun x : ℝ ↦ x) μ := h.isCenteredFiniteVar.integrable_id
  have hnum : Tendsto (fun t ↦ -∫ x in Iic t, x ∂μ) atBot (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_integral_Iic_atBot hint).neg
  have hden : Tendsto (fun t ↦ 1 - cdf μ t) atBot (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot μ)
  simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero

theorem IsSymmetricPositiveDensity.tendsto_condMeanGe_nhdsLT_sSup {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (condMeanGe μ) (𝓝[<] (sSup I)) (𝓝 (sSup I)) := by
  have _ := h.isProbabilityMeasure
  have hR := h.sSup_pos hb; have hI := h.eq_Ioo_of_bddAbove hb
  have hpos_nhds : ∀ᶠ t in 𝓝[<] (sSup I), 0 < μ.real (Ici t) := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -sSup I < sSup I)] with t ht
    exact measureReal_Ici_pos_of_mem h (hI ▸ ht)
  have hlow : ∀ᶠ t in 𝓝[<] (sSup I), t ≤ condMeanGe μ t :=
    hpos_nhds.mono fun _ hpos ↦ le_condMeanGe_of_pos h.isCenteredFiniteVar.integrable_id hpos
  have hupp : ∀ᶠ t in 𝓝[<] (sSup I), condMeanGe μ t ≤ sSup I := by
    filter_upwards [hpos_nhds] with t hpos
    rw [condMeanGe_def, div_le_iff₀ hpos]
    have hae : ∀ᵐ x ∂μ.restrict (Ici t), x ≤ sSup I := by
      filter_upwards [ae_restrict_of_ae h.ae_mem] with x hx; rw [hI] at hx; exact hx.2.le
    have hle := setIntegral_mono_ae_restrict
      (integrableOn_id h.isCenteredFiniteVar.integrable_id _) integrableOn_const hae
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' continuousWithinAt_id
    tendsto_const_nhds hlow hupp

theorem IsSymmetricPositiveDensity.tendsto_condMeanGe_atTop {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : ¬ BddAbove I) :
    Tendsto (condMeanGe μ) atTop atTop := by
  have _ := h.isProbabilityMeasure; have hI := h.eq_univ_of_not_bddAbove hb
  refine tendsto_atTop_mono (fun t ↦ ?_) tendsto_id
  exact le_condMeanGe_of_pos h.isCenteredFiniteVar.integrable_id
    (measureReal_Ici_pos_of_mem h (hI ▸ mem_univ t))

theorem IsSymmetricPositiveDensity.tendsto_integral_Iio_sub_id_nhdsLT_sSup {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (fun t ↦ t * cdf μ t - ∫ x in Iio t, x ∂μ) (𝓝[<] (sSup I)) (𝓝 (sSup I)) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have h1 : Tendsto (fun t ↦ t * cdf μ t) (𝓝[<] (sSup I)) (𝓝 (sSup I)) := by
    have hcdf : Tendsto (cdf μ) (𝓝[<] (sSup I)) (𝓝 1) := by
      rw [← (h.cdf_interval_bounds hb).2.1 (sSup I) le_rfl]
      exact h.continuous_cdf.continuousWithinAt
    simpa only [id_eq, mul_one] using continuousWithinAt_id.tendsto.mul hcdf
  have h2 : Tendsto (fun t ↦ ∫ x in Iio t, x ∂μ) (𝓝[<] (sSup I)) (𝓝 0) := by
    have hsum := integral_Iio_add_Ici_id_eq_zero h (sSup I)
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_sSup_eq_zero h hb, add_zero] at hsum
    rw [← hsum]
    exact (continuous_integral_Iio h.isCenteredFiniteVar.integrable_id).continuousWithinAt
  simpa only [sub_zero] using h1.sub h2

theorem IsSymmetricPositiveDensity.tendsto_integral_Iio_sub_id_atTop {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    Tendsto (fun t ↦ t * cdf μ t - ∫ x in Iio t, x ∂μ) atTop atTop := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have heq : (fun t ↦ t * cdf μ t - ∫ x in Iio t, x ∂μ) =
      fun t ↦ t * cdf μ t - ∫ x in Iic t, x ∂μ := funext fun t ↦ by
    rw [integral_Iio_eq_integral_Iic]
  rw [heq]
  have h1 : Tendsto (fun t ↦ t * cdf μ t) atTop atTop := by
    have hev := (tendsto_cdf_atTop μ).eventually
      (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t ht h0
    dsimp; nlinarith
  have h2 : Tendsto (fun t ↦ ∫ x in Iic t, x ∂μ) atTop (𝓝 0) := by
    rw [← h.isCenteredFiniteVar.integral_id_eq_zero]
    exact tendsto_integral_Iic_atTop h.isCenteredFiniteVar.integrable_id
  simpa only [sub_eq_add_neg] using h1.atTop_add h2.neg

theorem IsSymmetricPositiveDensity.tendsto_integral_Iio_sq_nhdsLT_sSup {μ : Measure ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) (hb : BddAbove I) :
    Tendsto (fun t ↦ ∫ x in Iio t, x ^ 2 ∂μ) (𝓝[<] (sSup I)) (𝓝 (∫ x, x ^ 2 ∂μ)) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := sSup I)
    h.isCenteredFiniteVar.integrable_sq.integrableOn
    h.isCenteredFiniteVar.integrable_sq.integrableOn
  rw [integral_Ioi_sSup_eq_zero h hb, add_zero, ← integral_Iio_eq_integral_Iic] at hsum
  rw [← hsum]
  exact (continuous_integral_Iio h.isCenteredFiniteVar.integrable_sq).continuousWithinAt

theorem IsSymmetricPositiveDensity.tendsto_integral_Iio_sq_atTop {μ : Measure ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (h : IsSymmetricPositiveDensity μ f I) :
    Tendsto (fun t ↦ ∫ x in Iio t, x ^ 2 ∂μ) atTop (𝓝 (∫ x, x ^ 2 ∂μ)) := by
  have _ := h.isProbabilityMeasure; have _ := h.noAtoms
  have heq : (fun t ↦ ∫ x in Iio t, x ^ 2 ∂μ) = fun t ↦ ∫ x in Iic t, x ^ 2 ∂μ :=
    funext fun t ↦ integral_Iio_eq_integral_Iic _ t
  rw [heq]; exact tendsto_integral_Iic_atTop h.isCenteredFiniteVar.integrable_sq

end ConditionalMeans

end Papers.arxiv_2202_12511
