module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daher Mohammad, "Caracterisation d'une
   norme Frechet differentiable pour les Banach duaux complexes", arXiv:2209.02773 (v1),
   https://arxiv.org/abs/2209.02773v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Weak*-Measurable Dual `Lᵖ` Banach Spaces `VB^p(Ω, X*)`

For a separable normed space `X` over a real or complex scalar field `𝕜` (`[RCLike 𝕜]`) and a
measure space `(Ω, μ)`, the dual space `StrongDual 𝕜 X` need not be separable, so elements of the
dual of the Bochner space `Lᵖ(Ω, X)` need not admit Bochner-measurable representatives. Instead,
one works with weak*-measurable functions `f : Ω → StrongDual 𝕜 X` (those for which `ω ↦ f ω x` is
measurable for every `x : X`) whose pointwise dual norm has finite `Lᵖ` seminorm.

This module constructs the Banach space `VBp 𝕜 p μ X` of almost-everywhere equivalence classes of
weak*-measurable dual functions with finite `Lᵖ` norm, provides its representative and integral-norm
API, and proves Riesz–Fischer completeness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02773.IsWeakStarMeasurable`: weak*-measurability of `f : Ω → StrongDual 𝕜 X`,
  together with measurability of `ω ↦ ‖f ω‖ₑ` and `ω ↦ ‖f ω‖` when `X` is separable.
* `Papers.arxiv_2209_02773.denseUnitBallSeq`: normalized countable dense sequence in the closed
  unit ball of a separable normed space, giving `enorm_strongDual_eq_iSup`.
* `Papers.arxiv_2209_02773.VBp`: the quotient space of weak*-measurable `Lᵖ` functions into
  `StrongDual 𝕜 X` modulo `μ`-almost-everywhere equality, equipped with `NormedAddCommGroup`,
  `NormedSpace 𝕜`, `NormedSpace ℝ`, `IsScalarTower ℝ 𝕜`, and `CompleteSpace` instances.
* `Papers.arxiv_2209_02773.VBp.norm_rpow_eq_integral_norm_rep_rpow` and
  `Papers.arxiv_2209_02773.VBp.norm_pow_eq_integral_norm_rep_pow`: integral representations of
  `‖F‖ ^ p.toReal` and `‖F‖ ^ r` in terms of pointwise dual norms.

## Source correspondence

* Lines 334–342 of `arXiv:2209.02773v1`: definition of $VB^p(\Omega, X^*)$ for separable $X$,
  formalized by `IsWeakStarMeasurable`, `vbpFunSubmodule`, and `VBp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2209_02773

/-! ### Weak*-measurable functions into the continuous dual -/

section WeakStarMeasurable

variable {𝕜 : Type*} [RCLike 𝕜] {Ω X : Type*} [MeasurableSpace Ω]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜) in
/-- A dual-valued map `f : Ω → StrongDual 𝕜 X` is weak*-measurable if every scalar evaluation
`ω ↦ f ω x` (`x : X`) is measurable. -/
def IsWeakStarMeasurable (f : Ω → StrongDual 𝕜 X) : Prop :=
  ∀ x : X, Measurable (fun ω ↦ f ω x)

@[grind =]
theorem isWeakStarMeasurable_def (f : Ω → StrongDual 𝕜 X) :
    IsWeakStarMeasurable 𝕜 f ↔ ∀ x : X, Measurable (fun ω ↦ f ω x) := Iff.rfl

/-- Constant dual-valued maps are weak*-measurable. -/
@[simp]
theorem isWeakStarMeasurable_const (φ : StrongDual 𝕜 X) :
    IsWeakStarMeasurable 𝕜 (fun _ : Ω ↦ φ) := fun _ ↦ measurable_const

/-- The zero dual-valued map is weak*-measurable. -/
@[simp]
theorem IsWeakStarMeasurable.zero : IsWeakStarMeasurable 𝕜 (0 : Ω → StrongDual 𝕜 X) :=
  fun _ ↦ measurable_const

/-- Weak*-measurable dual functions are closed under pointwise addition. -/
theorem IsWeakStarMeasurable.add {f g : Ω → StrongDual 𝕜 X}
    (hf : IsWeakStarMeasurable 𝕜 f) (hg : IsWeakStarMeasurable 𝕜 g) :
    IsWeakStarMeasurable 𝕜 (f + g) := fun x ↦ (hf x).add (hg x)

/-- Weak*-measurable dual functions are closed under pointwise negation. -/
theorem IsWeakStarMeasurable.neg {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f) :
    IsWeakStarMeasurable 𝕜 (-f) := fun x ↦ (hf x).neg

/-- Weak*-measurable dual functions are closed under pointwise subtraction. -/
theorem IsWeakStarMeasurable.sub {f g : Ω → StrongDual 𝕜 X}
    (hf : IsWeakStarMeasurable 𝕜 f) (hg : IsWeakStarMeasurable 𝕜 g) :
    IsWeakStarMeasurable 𝕜 (f - g) := fun x ↦ (hf x).sub (hg x)

/-- Weak*-measurable dual functions are closed under constant scalar multiplication. -/
theorem IsWeakStarMeasurable.smul {R : Type*} [NormedField R] [NormedSpace R 𝕜]
    [SMulCommClass 𝕜 R 𝕜] (c : R) {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f) :
    IsWeakStarMeasurable 𝕜 (c • f) := fun x ↦ (hf x).const_smul c

/-- Multiplying a weak*-measurable dual function by a measurable scalar function preserves
weak*-measurability. -/
theorem IsWeakStarMeasurable.measurable_smul {c : Ω → 𝕜} (hc : Measurable c)
    {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f) :
    IsWeakStarMeasurable 𝕜 (fun ω ↦ c ω • f ω) := fun x ↦ hc.mul (hf x)

/-- Restricting a weak*-measurable dual function to a measurable set by zero outside preserves
weak*-measurability. -/
theorem IsWeakStarMeasurable.indicator {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f) :
    IsWeakStarMeasurable 𝕜 (s.indicator f) := fun x ↦ by
  have heq : (fun ω ↦ s.indicator f ω x) = s.indicator (fun ω ↦ f ω x) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  exact heq ▸ (hf x).indicator hs

section Separable

variable [TopologicalSpace.SeparableSpace X]

variable (𝕜 X) in
/-- Normalized countable dense sequence in the closed unit ball of a separable normed space. -/
noncomputable def denseUnitBallSeq (k : ℕ) : X :=
  let d := TopologicalSpace.denseSeq X k
  if ‖d‖ ≤ 1 then d else ((‖d‖⁻¹ : ℝ) : 𝕜) • d

/-- Every point of `denseUnitBallSeq` lies in the closed unit ball. -/
theorem norm_denseUnitBallSeq_le_one (k : ℕ) : ‖denseUnitBallSeq 𝕜 X k‖ ≤ 1 := by
  dsimp only [denseUnitBallSeq]; split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖TopologicalSpace.denseSeq X k‖ := zero_lt_one.trans h
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']

private theorem norm_denseUnitBallSeq_sub_le {y : X} (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖denseUnitBallSeq 𝕜 X k - y‖ ≤ 2 * ‖TopologicalSpace.denseSeq X k - y‖ := by
  set d := TopologicalSpace.denseSeq X k
  change ‖(if ‖d‖ ≤ 1 then d else ((‖d‖⁻¹ : ℝ) : 𝕜) • d) - y‖ ≤ 2 * ‖d - y‖
  split_ifs with hd
  · linarith [norm_nonneg (d - y)]
  · push Not at hd
    have hpos : 0 < ‖d‖ := zero_lt_one.trans hd
    have hdiff : ((‖d‖⁻¹ : ℝ) : 𝕜) • d - d = (((‖d‖⁻¹ - 1 : ℝ) : 𝕜)) • d := by
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    have hnorm_diff : ‖((‖d‖⁻¹ : ℝ) : 𝕜) • d - d‖ = ‖d‖ - 1 := by
      rw [hdiff, norm_smul, RCLike.norm_ofReal,
        abs_of_nonpos (sub_nonpos.2 (inv_le_one_of_one_le₀ hd.le)),
        neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    calc ‖((‖d‖⁻¹ : ℝ) : 𝕜) • d - y‖
        ≤ ‖((‖d‖⁻¹ : ℝ) : 𝕜) • d - d‖ + ‖d - y‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (((‖d‖⁻¹ : ℝ) : 𝕜) • d - d) (d - y)
      _ = (‖d‖ - 1) + ‖d - y‖ := by rw [hnorm_diff]
      _ ≤ 2 * ‖d - y‖ := by linarith [norm_sub_norm_le d y]

private theorem subset_closure_range_denseUnitBallSeq :
    Metric.closedBall (0 : X) 1 ⊆ closure (Set.range (denseUnitBallSeq 𝕜 X)) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1
    (TopologicalSpace.denseRange_denseSeq X y) (ε / 2) (half_pos hε)
  refine ⟨denseUnitBallSeq 𝕜 X k, ⟨k, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]; rw [dist_comm, dist_eq_norm] at hk
  exact (norm_denseUnitBallSeq_sub_le (𝕜 := 𝕜) hy k).trans_lt (by linarith)

/-- Evaluating a continuous linear functional at `denseUnitBallSeq` is bounded by `‖φ‖`. -/
theorem norm_apply_denseUnitBallSeq_le (φ : StrongDual 𝕜 X) (k : ℕ) :
    ‖φ (denseUnitBallSeq 𝕜 X k)‖ ≤ ‖φ‖ :=
  (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (norm_denseUnitBallSeq_le_one (𝕜 := 𝕜) k) (norm_nonneg φ)).trans_eq (mul_one _))

private theorem norm_strongDual_eq_iSup (φ : StrongDual 𝕜 X) :
    ‖φ‖ = ⨆ k : ℕ, ‖φ (denseUnitBallSeq 𝕜 X k)‖ := by
  set u := denseUnitBallSeq 𝕜 X
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖φ (u k)‖) :=
    ⟨‖φ‖, by rintro _ ⟨k, rfl⟩; exact norm_apply_denseUnitBallSeq_le φ k⟩
  refine le_antisymm ?_ (ciSup_le (norm_apply_denseUnitBallSeq_le φ))
  set M := ⨆ k : ℕ, ‖φ (u k)‖
  have hball : Metric.closedBall (0 : X) 1 ⊆ {y : X | ‖φ y‖ ≤ M} := by
    refine (subset_closure_range_denseUnitBallSeq (𝕜 := 𝕜)).trans
      ((isClosed_le (continuous_norm.comp φ.continuous) continuous_const).closure_subset_iff.2 ?_)
    rintro _ ⟨k, rfl⟩; exact le_ciSup hbdd k
  refine φ.opNorm_le_bound ((norm_nonneg (φ (u 0))).trans (le_ciSup hbdd 0)) fun x ↦ ?_
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · exact (φ.le_opNorm x).trans_eq (by rw [← hx0, mul_zero, mul_zero])
  · have hy : (((‖x‖⁻¹ : ℝ) : 𝕜) • x) ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hφy : ‖φ (((‖x‖⁻¹ : ℝ) : 𝕜) • x)‖ ≤ M := hball hy
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le)] at hφy
    exact ((inv_mul_le_iff₀ hxpos).1 hφy).trans_eq (mul_comm _ _)

/-- The extended dual norm `‖φ‖ₑ` on a separable normed space equals the countable supremum
`⨆ k, ‖φ (denseUnitBallSeq 𝕜 X k)‖ₑ`. -/
theorem enorm_strongDual_eq_iSup (φ : StrongDual 𝕜 X) :
    ‖φ‖ₑ = ⨆ k : ℕ, ‖φ (denseUnitBallSeq 𝕜 X k)‖ₑ := by
  set u := denseUnitBallSeq 𝕜 X
  refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
  · by_cases htop : (⨆ k : ℕ, ‖φ (u k)‖ₑ) = ∞
    · exact htop ▸ le_top
    · rw [← ofReal_norm, norm_strongDual_eq_iSup (𝕜 := 𝕜) φ]
      refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun k ↦
        (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_)
      rw [ofReal_norm]; exact le_iSup (fun j : ℕ ↦ ‖φ (u j)‖ₑ) k
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_apply_denseUnitBallSeq_le φ k)

/-- When `X` is separable, the pointwise extended dual norm of a weak*-measurable map
`f : Ω → StrongDual 𝕜 X` is measurable. -/
theorem IsWeakStarMeasurable.measurable_enorm {f : Ω → StrongDual 𝕜 X}
    (hf : IsWeakStarMeasurable 𝕜 f) : Measurable (fun ω ↦ ‖f ω‖ₑ) := by
  have heq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ⨆ k : ℕ, ‖f ω (denseUnitBallSeq 𝕜 X k)‖ₑ :=
    funext fun ω ↦ enorm_strongDual_eq_iSup (f ω)
  exact heq ▸ Measurable.iSup fun k ↦ (hf (denseUnitBallSeq 𝕜 X k)).eNorm

/-- When `X` is separable, the pointwise dual norm of a weak*-measurable map
`f : Ω → StrongDual 𝕜 X` is measurable. -/
theorem IsWeakStarMeasurable.measurable_norm {f : Ω → StrongDual 𝕜 X}
    (hf : IsWeakStarMeasurable 𝕜 f) : Measurable (fun ω ↦ ‖f ω‖) := by
  simpa only [toReal_eNorm] using (IsWeakStarMeasurable.measurable_enorm hf).ennreal_toReal

/-- When `X` is separable, two dual-valued maps agree `μ`-almost everywhere on every vector `x : X`
if and only if they agree `μ`-almost everywhere as maps into `StrongDual 𝕜 X`. -/
theorem forall_apply_ae_eq_iff_ae_eq {μ : Measure Ω} {f g : Ω → StrongDual 𝕜 X} :
    (∀ x : X, (fun ω ↦ f ω x) =ᵐ[μ] (fun ω ↦ g ω x)) ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, fun h x ↦ h.mono fun _ hω ↦ congrArg (· x) hω⟩
  refine (ae_all_iff.2 fun k ↦ h (TopologicalSpace.denseSeq X k)).mono fun ω hω ↦ ?_
  exact DFunLike.coe_injective <| (TopologicalSpace.denseRange_denseSeq X).equalizer
    (f ω).continuous (g ω).continuous (funext hω)

/-- Specialization of `forall_apply_ae_eq_iff_ae_eq` to vanishing almost everywhere. -/
theorem forall_apply_ae_eq_zero_iff_ae_eq_zero {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} :
    (∀ x : X, (fun ω ↦ f ω x) =ᵐ[μ] 0) ↔ f =ᵐ[μ] 0 :=
  forall_apply_ae_eq_iff_ae_eq (g := 0)

/-- For `0 < p < ∞` and separable `X`, a weak*-measurable dual function has finite `Lᵖ` seminorm if
and only if `ω ↦ ‖f ω‖ ^ p.toReal` is `μ`-integrable. -/
theorem IsWeakStarMeasurable.eLpNorm_norm_lt_top_iff_integrable_rpow {μ : Measure Ω}
    {p : ℝ≥0∞} {f : Ω → StrongDual 𝕜 X} (hf : IsWeakStarMeasurable 𝕜 f)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞ ↔ Integrable (fun ω ↦ ‖f ω‖ ^ p.toReal) μ := by
  rw [← memLp_iff,
    ← integrable_norm_rpow_iff (IsWeakStarMeasurable.measurable_norm hf).aestronglyMeasurable
      hp0 hp_top]
  simp only [Real.norm_of_nonneg (norm_nonneg _)]

end Separable

end WeakStarMeasurable

/-! ### The Banach space `VBp 𝕜 p μ X` of weak*-measurable dual `Lᵖ` functions -/

section VBpSpace

/-- Predicate characterizing weak*-measurable dual functions with finite `Lᵖ` pointwise norm. -/
@[expose]
def MemVBp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : Ω → StrongDual 𝕜 X) : Prop :=
  IsWeakStarMeasurable 𝕜 f ∧ eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞

private theorem eLpNorm_norm_dual_add_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    {f g : Ω → StrongDual 𝕜 X} (hfg : IsWeakStarMeasurable 𝕜 (f + g)) :
    eLpNorm (fun ω ↦ ‖(f + g) ω‖) p μ ≤ eLpNorm ((fun ω ↦ ‖f ω‖) + (fun ω ↦ ‖g ω‖)) p μ :=
  eLpNorm_mono_ae_real (IsWeakStarMeasurable.measurable_norm hfg).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_add_le (f ω) (g ω))

theorem memVBp_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    MemVBp 𝕜 p μ (0 : Ω → StrongDual 𝕜 X) := ⟨IsWeakStarMeasurable.zero, by simp⟩

theorem memVBp_neg {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {f : Ω → StrongDual 𝕜 X} (hf : MemVBp 𝕜 p μ f) : MemVBp 𝕜 p μ (-f) :=
  ⟨IsWeakStarMeasurable.neg hf.1, by simpa only [Pi.neg_apply, norm_neg] using hf.2⟩

theorem memVBp_smul {𝕜 R : Type*} [RCLike 𝕜] [NormedField R] [NormedSpace R 𝕜]
    [SMulCommClass 𝕜 R 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (c : R)
    {f : Ω → StrongDual 𝕜 X} (hf : MemVBp 𝕜 p μ f) : MemVBp 𝕜 p μ (c • f) := by
  refine ⟨IsWeakStarMeasurable.smul c hf.1, ?_⟩
  have heq : (fun ω ↦ ‖(c • f) ω‖) = ‖c‖ • fun ω ↦ ‖f ω‖ := by ext ω; simp [norm_smul]
  exact heq ▸ eLpNorm_const_smul_le.trans_lt (ENNReal.mul_lt_top (by simp) hf.2)

theorem memVBp_add {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {f g : Ω → StrongDual 𝕜 X}
    (hf : MemVBp 𝕜 p μ f) (hg : MemVBp 𝕜 p μ g) : MemVBp 𝕜 p μ (f + g) := by
  have hmeas : IsWeakStarMeasurable 𝕜 (f + g) := IsWeakStarMeasurable.add hf.1 hg.1
  refine ⟨hmeas, (eLpNorm_norm_dual_add_le hmeas).trans_lt ?_⟩
  exact (eLpNorm_add_le' p).trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
    (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩))

theorem memVBp_sub {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {f g : Ω → StrongDual 𝕜 X}
    (hf : MemVBp 𝕜 p μ f) (hg : MemVBp 𝕜 p μ g) : MemVBp 𝕜 p μ (f - g) := by
  simpa only [sub_eq_add_neg] using memVBp_add hf (memVBp_neg hg)

/-- For separable `X`, the `𝕜`-submodule of weak*-measurable functions `f : Ω → StrongDual 𝕜 X`
having finite `Lᵖ` pointwise dual norm. -/
noncomputable def vbpFunSubmodule (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] :
    Submodule 𝕜 (Ω → StrongDual 𝕜 X) where
  carrier := {f | IsWeakStarMeasurable 𝕜 f ∧ eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞}
  zero_mem' := memVBp_zero 𝕜 p μ X
  add_mem' hf hg := memVBp_add hf hg
  smul_mem' c _ hf := memVBp_smul c hf

/-- The `𝕜`-submodule of functions `f : Ω → StrongDual 𝕜 X` vanishing `μ`-almost everywhere. -/
def vbpAeZeroSubmodule (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (Ω → StrongDual 𝕜 X) where
  carrier := {f | f =ᵐ[μ] 0}
  zero_mem' := Set.mem_ofPred.2 EventuallyEq.rfl
  add_mem' hf hg := Set.mem_ofPred.2 <| by filter_upwards [hf, hg] with _ h₁ h₂; simp [h₁, h₂]
  smul_mem' c _ hf := Set.mem_ofPred.2 <| by filter_upwards [hf] with _ h; simp [h]

/-- Almost-everywhere equivalence relation on weak*-measurable `Lᵖ`-bounded dual functions. -/
@[expose]
def vbpSetoid (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Setoid {f : Ω → StrongDual 𝕜 X // MemVBp 𝕜 p μ f} where
  r f g := (f.1 : Ω → StrongDual 𝕜 X) =ᵐ[μ] g.1
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The space `VBp 𝕜 p μ X` ($VB^p(\Omega, X^*)$) of `μ`-almost-everywhere equivalence classes of
weak*-measurable dual functions `f : Ω → StrongDual 𝕜 X` with finite `Lᵖ(μ)` pointwise norm. -/
@[expose]
def VBp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Type _ := Quotient (vbpSetoid 𝕜 p μ X)

namespace VBp

section BasicAPI

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Construct an element of `VBp 𝕜 p μ X` from a weak*-measurable dual function with finite `Lᵖ`
pointwise norm. -/
@[expose]
def mk (f : Ω → StrongDual 𝕜 X) (hf_meas : IsWeakStarMeasurable 𝕜 f)
    (hf_lp : MeasureTheory.eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞) : VBp 𝕜 p μ X :=
  Quotient.mk (vbpSetoid 𝕜 p μ X) ⟨f, hf_meas, hf_lp⟩

/-- Chosen weak*-measurable representative of an equivalence class in `VBp 𝕜 p μ X`. -/
@[expose]
noncomputable def rep (F : VBp 𝕜 p μ X) : Ω → StrongDual 𝕜 X := (Quotient.out F).1

/-- The representative `F.rep` of `F : VBp 𝕜 p μ X` is weak*-measurable. -/
theorem isWeakStarMeasurable_rep (F : VBp 𝕜 p μ X) : IsWeakStarMeasurable 𝕜 F.rep :=
  (Quotient.out F).2.1

/-- The representative `F.rep` of `F : VBp 𝕜 p μ X` has finite `Lᵖ` pointwise dual norm. -/
theorem eLpNorm_rep_lt_top (F : VBp 𝕜 p μ X) :
    MeasureTheory.eLpNorm (fun ω ↦ ‖F.rep ω‖) p μ < ∞ := (Quotient.out F).2.2

/-- Rebuilding an equivalence class from its representative recovers the original element. -/
@[simp]
theorem mk_rep (F : VBp 𝕜 p μ X) :
    VBp.mk F.rep F.isWeakStarMeasurable_rep F.eLpNorm_rep_lt_top = F := Quotient.out_eq F

/-- The chosen representative of `VBp.mk f hf_meas hf_lp` agrees `μ`-almost everywhere with `f`. -/
theorem rep_mk_ae (f : Ω → StrongDual 𝕜 X) (hf_meas : IsWeakStarMeasurable 𝕜 f)
    (hf_lp : MeasureTheory.eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞) :
    (VBp.mk f hf_meas hf_lp).rep =ᵐ[μ] f :=
  Quotient.mk_out (s := vbpSetoid 𝕜 p μ X) ⟨f, hf_meas, hf_lp⟩

/-- Two elements of `VBp 𝕜 p μ X` are equal if and only if their representatives agree `μ`-almost
everywhere. -/
theorem ext_iff {F G : VBp 𝕜 p μ X} : F = G ↔ F.rep =ᵐ[μ] G.rep :=
  ⟨by rintro rfl; rfl, fun h ↦ by rw [← F.mk_rep, ← G.mk_rep]; exact Quotient.sound h⟩

/-- Extensionality for `VBp 𝕜 p μ X` via almost-everywhere equality of representatives. -/
@[ext]
theorem ext {F G : VBp 𝕜 p μ X} (h : F.rep =ᵐ[μ] G.rep) : F = G := ext_iff.2 h

theorem mk_eq_mk_iff {f g : Ω → StrongDual 𝕜 X}
    (hf_meas : IsWeakStarMeasurable 𝕜 f) (hf_lp : eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞)
    (hg_meas : IsWeakStarMeasurable 𝕜 g) (hg_lp : eLpNorm (fun ω ↦ ‖g ω‖) p μ < ∞) :
    VBp.mk f hf_meas hf_lp = VBp.mk g hg_meas hg_lp ↔ f =ᵐ[μ] g :=
  Quotient.eq (r := vbpSetoid 𝕜 p μ X)

end BasicAPI

section AlgebraicStructure

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

instance : Zero (VBp 𝕜 p μ X) where
  zero := Quotient.mk (vbpSetoid 𝕜 p μ X) ⟨0, memVBp_zero 𝕜 p μ X⟩

instance : Neg (VBp 𝕜 p μ X) where
  neg := Quotient.map (sa := vbpSetoid 𝕜 p μ X) (sb := vbpSetoid 𝕜 p μ X)
    (fun f ↦ ⟨-f.1, memVBp_neg f.2⟩) fun _ _ h ↦ Filter.EventuallyEq.neg h

instance {R : Type*} [NormedField R] [NormedSpace R 𝕜] [SMulCommClass 𝕜 R 𝕜] :
    SMul R (VBp 𝕜 p μ X) where
  smul c := Quotient.map (sa := vbpSetoid 𝕜 p μ X) (sb := vbpSetoid 𝕜 p μ X)
    (fun f ↦ ⟨c • f.1, memVBp_smul c f.2⟩) fun _ _ h ↦ Filter.EventuallyEq.const_smul h c

/-- The representative of `0 : VBp 𝕜 p μ X` vanishes `μ`-almost everywhere. -/
theorem rep_zero_ae : (0 : VBp 𝕜 p μ X).rep =ᵐ[μ] 0 :=
  rep_mk_ae 0 IsWeakStarMeasurable.zero (memVBp_zero 𝕜 p μ X).2

/-- An element of `VBp 𝕜 p μ X` is zero if and only if its representative vanishes `μ`-almost
everywhere. -/
@[simp]
theorem eq_zero_iff_rep_ae_eq_zero {F : VBp 𝕜 p μ X} : F = 0 ↔ F.rep =ᵐ[μ] 0 := by
  rw [ext_iff]; exact ⟨fun h ↦ h.trans rep_zero_ae, fun h ↦ h.trans rep_zero_ae.symm⟩

/-- The representative of `-F` agrees `μ`-almost everywhere with `-F.rep`. -/
theorem rep_neg_ae (F : VBp 𝕜 p μ X) : (-F).rep =ᵐ[μ] -F.rep := by
  have heq : -F = VBp.mk (-F.rep) (IsWeakStarMeasurable.neg F.isWeakStarMeasurable_rep)
      (memVBp_neg ⟨F.isWeakStarMeasurable_rep, F.eLpNorm_rep_lt_top⟩).2 := by
    conv_lhs => rw [← F.mk_rep]
    exact Quotient.sound (s := vbpSetoid 𝕜 p μ X) EventuallyEq.rfl
  exact heq ▸ rep_mk_ae _ _ _

/-- The representative of `c • F` agrees `μ`-almost everywhere with `c • F.rep` (for scalars in
both `𝕜` and `ℝ`). -/
theorem rep_smul_ae {R : Type*} [NormedField R] [NormedSpace R 𝕜] [SMulCommClass 𝕜 R 𝕜]
    (c : R) (F : VBp 𝕜 p μ X) : (c • F).rep =ᵐ[μ] c • F.rep := by
  have heq : c • F = VBp.mk (c • F.rep) (IsWeakStarMeasurable.smul c F.isWeakStarMeasurable_rep)
      (memVBp_smul c ⟨F.isWeakStarMeasurable_rep, F.eLpNorm_rep_lt_top⟩).2 := by
    conv_lhs => rw [← F.mk_rep]
    exact Quotient.sound (s := vbpSetoid 𝕜 p μ X) EventuallyEq.rfl
  exact heq ▸ rep_mk_ae _ _ _

section SeparableAlgebra

variable [TopologicalSpace.SeparableSpace X]

instance : Add (VBp 𝕜 p μ X) where
  add := Quotient.map₂ (sa := vbpSetoid 𝕜 p μ X) (sb := vbpSetoid 𝕜 p μ X)
    (sc := vbpSetoid 𝕜 p μ X) (fun f g ↦ ⟨f.1 + g.1, memVBp_add f.2 g.2⟩)
    fun _ _ hf _ _ hg ↦ Filter.EventuallyEq.add hf hg

instance : Sub (VBp 𝕜 p μ X) where
  sub := Quotient.map₂ (sa := vbpSetoid 𝕜 p μ X) (sb := vbpSetoid 𝕜 p μ X)
    (sc := vbpSetoid 𝕜 p μ X) (fun f g ↦ ⟨f.1 - g.1, memVBp_sub f.2 g.2⟩)
    fun _ _ hf _ _ hg ↦ Filter.EventuallyEq.sub hf hg

/-- The representative of `F + G` agrees `μ`-almost everywhere with `F.rep + G.rep`. -/
theorem rep_add_ae (F G : VBp 𝕜 p μ X) : (F + G).rep =ᵐ[μ] F.rep + G.rep := by
  have heq : F + G = VBp.mk (F.rep + G.rep)
      (IsWeakStarMeasurable.add F.isWeakStarMeasurable_rep G.isWeakStarMeasurable_rep)
      (memVBp_add ⟨F.isWeakStarMeasurable_rep, F.eLpNorm_rep_lt_top⟩
        ⟨G.isWeakStarMeasurable_rep, G.eLpNorm_rep_lt_top⟩).2 := by
    conv_lhs => rw [← F.mk_rep, ← G.mk_rep]
    exact Quotient.sound (s := vbpSetoid 𝕜 p μ X) EventuallyEq.rfl
  exact heq ▸ rep_mk_ae _ _ _

/-- The representative of `F - G` agrees `μ`-almost everywhere with `F.rep - G.rep`. -/
theorem rep_sub_ae (F G : VBp 𝕜 p μ X) : (F - G).rep =ᵐ[μ] F.rep - G.rep := by
  have heq : F - G = VBp.mk (F.rep - G.rep)
      (IsWeakStarMeasurable.sub F.isWeakStarMeasurable_rep G.isWeakStarMeasurable_rep)
      (memVBp_sub ⟨F.isWeakStarMeasurable_rep, F.eLpNorm_rep_lt_top⟩
        ⟨G.isWeakStarMeasurable_rep, G.eLpNorm_rep_lt_top⟩).2 := by
    conv_lhs => rw [← F.mk_rep, ← G.mk_rep]
    exact Quotient.sound (s := vbpSetoid 𝕜 p μ X) EventuallyEq.rfl
  exact heq ▸ rep_mk_ae _ _ _

instance : AddCommGroup (VBp 𝕜 p μ X) where
  add_assoc := by rintro ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (EventuallyEq.of_eq (add_assoc _ _ _))
  zero_add := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (zero_add _))
  add_zero := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (add_zero _))
  neg_add_cancel := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (neg_add_cancel _))
  add_comm := by rintro ⟨f⟩ ⟨g⟩; exact Quotient.sound (EventuallyEq.of_eq (add_comm _ _))
  sub_eq_add_neg := by
    rintro ⟨f⟩ ⟨g⟩; exact Quotient.sound (EventuallyEq.of_eq (sub_eq_add_neg _ _))
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {R : Type*} [NormedField R] [NormedSpace R 𝕜] [SMulCommClass 𝕜 R 𝕜] :
    Module R (VBp 𝕜 p μ X) where
  one_smul := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (one_smul R f.1))
  mul_smul c d := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (mul_smul c d f.1))
  smul_zero c := Quotient.sound (EventuallyEq.of_eq (smul_zero c))
  smul_add c := by rintro ⟨f⟩ ⟨g⟩; exact Quotient.sound (EventuallyEq.of_eq (smul_add c f.1 g.1))
  add_smul c d := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (add_smul c d f.1))
  zero_smul := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (zero_smul R f.1))

instance {R R' : Type*} [NormedField R] [NormedField R'] [NormedSpace R 𝕜] [NormedSpace R' 𝕜]
    [SMulCommClass 𝕜 R 𝕜] [SMulCommClass 𝕜 R' 𝕜] [SMul R R'] [IsScalarTower R R' 𝕜] :
    IsScalarTower R R' (VBp 𝕜 p μ X) where
  smul_assoc r r' := by rintro ⟨f⟩; exact Quotient.sound (EventuallyEq.of_eq (smul_assoc r r' f.1))

/-- For `p ≠ 0` and `p ≠ ∞`, `ω ↦ ‖F.rep ω‖ ^ p.toReal` is `μ`-integrable. -/
theorem integrable_norm_rep_rpow (F : VBp 𝕜 p μ X) (hp : p ≠ 0) (hp_top : p ≠ ∞) :
    Integrable (fun ω ↦ ‖F.rep ω‖ ^ p.toReal) μ :=
  (IsWeakStarMeasurable.eLpNorm_norm_lt_top_iff_integrable_rpow
    F.isWeakStarMeasurable_rep hp hp_top).1 F.eLpNorm_rep_lt_top

end SeparableAlgebra

end AlgebraicStructure

section NormedStructure

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Auxiliary `Lᵖ`-norm functional on `VBp 𝕜 p μ X` lifting `eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ`. -/
@[expose]
noncomputable def vbpNormAux (F : VBp 𝕜 p μ X) : ℝ :=
  Quotient.liftOn F (fun f ↦ (eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ).toReal) fun _ _ hfg ↦ by
    congr 1; exact eLpNorm_congr_ae (hfg.mono fun _ hω ↦ by simp [hω])

section SeparableNorm

variable [Fact (1 ≤ p)] [TopologicalSpace.SeparableSpace X]

noncomputable instance : NormedAddCommGroup (VBp 𝕜 p μ X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := vbpNormAux
      map_zero' := by change (eLpNorm (fun _ : Ω ↦ ‖(0 : StrongDual 𝕜 X)‖) p μ).toReal = 0; simp
      neg' := by
        rintro ⟨f⟩
        change (eLpNorm (fun ω ↦ ‖(-f.1) ω‖) p μ).toReal = (eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ).toReal
        simp
      add_le' := by
        rintro ⟨f⟩ ⟨g⟩
        change (eLpNorm (fun ω ↦ ‖(f.1 + g.1) ω‖) p μ).toReal ≤
          (eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ).toReal + (eLpNorm (fun ω ↦ ‖g.1 ω‖) p μ).toReal
        have hsum :=
          (eLpNorm_norm_dual_add_le (μ := μ) (IsWeakStarMeasurable.add f.2.1 g.2.1)).trans
            (eLpNorm_add_le (f := fun ω ↦ ‖f.1 ω‖) (g := fun ω ↦ ‖g.1 ω‖) (μ := μ)
              (Fact.out : 1 ≤ p))
        rw [← ENNReal.toReal_add f.2.2.ne g.2.2.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f.2.2.ne, g.2.2.ne⟩) hsum
      eq_zero_of_map_eq_zero' := by
        rintro ⟨f⟩ hf0
        change (eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ).toReal = 0 at hf0
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
        have he0 : eLpNorm (fun ω ↦ ‖f.1 ω‖) p μ = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 hf0 |>.resolve_right f.2.2.ne
        exact Quotient.sound ((eLpNorm_eq_zero_iff hp0).1 he0 |>.mono fun ω hω ↦
          ContinuousLinearMap.ext fun x ↦ norm_eq_zero.1 <| le_antisymm
            (((f.1 ω).le_opNorm x).trans_eq (by rw [show ‖f.1 ω‖ = 0 by simpa using hω, zero_mul]))
            (norm_nonneg _)) }

/-- The norm of `VBp.mk f hf_meas hf_lp` is `(eLpNorm (fun ω ↦ ‖f ω‖) p μ).toReal`. -/
@[simp]
theorem norm_mk (f : Ω → StrongDual 𝕜 X) (hf_meas : IsWeakStarMeasurable 𝕜 f)
    (hf_lp : eLpNorm (fun ω ↦ ‖f ω‖) p μ < ∞) :
    ‖VBp.mk f hf_meas hf_lp‖ = (eLpNorm (fun ω ↦ ‖f ω‖) p μ).toReal := rfl

/-- The norm of `F : VBp 𝕜 p μ X` is the `Lᵖ` seminorm of its representative's pointwise dual
norm. -/
theorem norm_eq_eLpNorm_rep (F : VBp 𝕜 p μ X) :
    ‖F‖ = (MeasureTheory.eLpNorm (fun ω ↦ ‖F.rep ω‖) p μ).toReal := by
  conv_lhs => rw [← F.mk_rep]
  exact norm_mk _ _ _

/-- The extended norm of `F : VBp 𝕜 p μ X` equals `eLpNorm (fun ω ↦ ‖F.rep ω‖) p μ`. -/
theorem enorm_eq_eLpNorm_rep (F : VBp 𝕜 p μ X) :
    ‖F‖ₑ = MeasureTheory.eLpNorm (fun ω ↦ ‖F.rep ω‖) p μ := by
  rw [← ofReal_norm, norm_eq_eLpNorm_rep, ENNReal.ofReal_toReal F.eLpNorm_rep_lt_top.ne]

instance {R : Type*} [NormedField R] [NormedSpace R 𝕜] [SMulCommClass 𝕜 R 𝕜] :
    NormedSpace R (VBp 𝕜 p μ X) where
  norm_smul_le c F := by
    rw [norm_eq_eLpNorm_rep, norm_eq_eLpNorm_rep]
    have hae : (fun ω ↦ ‖(c • F).rep ω‖) =ᵐ[μ] ‖c‖ • fun ω ↦ ‖F.rep ω‖ :=
      (rep_smul_ae c F).mono fun _ hω ↦ by simp [hω, norm_smul]
    have hle : eLpNorm (fun ω ↦ ‖(c • F).rep ω‖) p μ ≤
        ENNReal.ofReal ‖c‖ * eLpNorm (fun ω ↦ ‖F.rep ω‖) p μ := by
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_const_smul_le (c := ‖c‖) (f := fun ω ↦ ‖F.rep ω‖) (p := p) (μ := μ)).trans_eq
        ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg c)]
    rw [← ENNReal.toReal_ofReal (norm_nonneg c), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top F.eLpNorm_rep_lt_top.ne) hle

/-- For `p ≠ 0` and `p ≠ ∞`, `‖F‖ ^ p.toReal` equals the Bochner integral
`∫ ω, ‖F.rep ω‖ ^ p.toReal ∂μ`. -/
theorem norm_rpow_eq_integral_norm_rep_rpow (F : VBp 𝕜 p μ X) (hp : p ≠ 0) (hp_top : p ≠ ∞) :
    ‖F‖ ^ p.toReal = ∫ ω, ‖F.rep ω‖ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  have hg_meas : AEStronglyMeasurable (fun ω ↦ ‖F.rep ω‖) μ :=
    (IsWeakStarMeasurable.measurable_norm F.isWeakStarMeasurable_rep).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((IsWeakStarMeasurable.measurable_norm
        F.isWeakStarMeasurable_rep).pow_const _).aestronglyMeasurable,
    norm_eq_eLpNorm_rep, ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top hg_meas,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]

end SeparableNorm

section NatPow

variable [TopologicalSpace.SeparableSpace X]

/-- Natural-power specialization: for `r ≥ 1`, `ω ↦ ‖F.rep ω‖ ^ r` is `μ`-integrable for every
`F : VBp 𝕜 (r : ℝ≥0∞) μ X`. -/
theorem integrable_norm_rep_pow {r : ℕ} (hr : 1 ≤ r) (F : VBp 𝕜 (r : ℝ≥0∞) μ X) :
    Integrable (fun ω ↦ ‖F.rep ω‖ ^ r) μ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hr)
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
    F.integrable_norm_rep_rpow hr0 (ENNReal.natCast_ne_top r)

/-- Natural-power specialization: for `r ≥ 1`, `‖F‖ ^ r = ∫ ω, ‖F.rep ω‖ ^ r ∂μ` for every
`F : VBp 𝕜 (r : ℝ≥0∞) μ X`. -/
theorem norm_pow_eq_integral_norm_rep_pow {r : ℕ} (hr : 1 ≤ r)
    [Fact (1 ≤ (r : ℝ≥0∞))] (F : VBp 𝕜 (r : ℝ≥0∞) μ X) :
    ‖F‖ ^ r = ∫ ω, ‖F.rep ω‖ ^ r ∂μ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hr)
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
    F.norm_rpow_eq_integral_norm_rep_rpow hr0 (ENNReal.natCast_ne_top r)

end NatPow

end NormedStructure

/-! ### Riesz–Fischer completeness of `VBp 𝕜 p μ X` -/

section Complete

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fact (1 ≤ p)] [TopologicalSpace.SeparableSpace X]

/-- Riesz–Fischer theorem for `VBp 𝕜 p μ X`: for `1 ≤ p` and separable `X`, `VBp 𝕜 p μ X` is a
Banach space. -/
noncomputable instance : CompleteSpace (VBp 𝕜 p μ X) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ by positivity) fun F hF ↦ ?_
  set f : ℕ → Ω → StrongDual 𝕜 X := fun n ↦ (F n).rep
  have hf_meas : ∀ n, IsWeakStarMeasurable 𝕜 (f n) := fun n ↦ (F n).isWeakStarMeasurable_rep
  have hf_step : ∀ k : ℕ, eLpNorm (fun ω ↦ ‖f (k + 1) ω - f k ω‖) p μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hdist := hF k (k + 1) k (Nat.le_succ k) le_rfl
    rw [dist_eq_norm, norm_eq_eLpNorm_rep] at hdist
    have hae : (fun ω ↦ ‖(F (k + 1) - F k).rep ω‖) =ᵐ[μ] fun ω ↦ ‖f (k + 1) ω - f k ω‖ :=
      (rep_sub_ae (F (k + 1)) (F k)).mono fun _ hω ↦ by simp [hω, f]
    exact eLpNorm_congr_ae hae ▸ (ENNReal.le_ofReal_iff_toReal_le
      (F (k + 1) - F k).eLpNorm_rep_lt_top.ne (by positivity)).2 hdist.le
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, ‖f (k + 1) ω - f k ω‖
  have hS_meas : ∀ n, AEStronglyMeasurable (S n) μ := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (IsWeakStarMeasurable.measurable_norm
        (IsWeakStarMeasurable.sub (hf_meas (k + 1)) (hf_meas k))).aestronglyMeasurable
  set B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ N)
  have hB_sum : ∑' N, B N ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_two.mul_left 3)]
    exact ENNReal.ofReal_ne_top
  have hS_le : ∀ N n m : ℕ, N ≤ n → n ≤ m → eLpNorm (S m - S n) p μ < B N := by
    intro N n m hn hnm
    have heq : S m - S n = ∑ k ∈ Finset.Ico n m, fun ω ↦ ‖f (k + 1) ω - f k ω‖ := by
      ext ω; simp only [S, Pi.sub_apply, Finset.sum_apply,
        ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖f (k + 1) ω - f k ω‖) hnm, add_sub_cancel_left]
    rw [heq]
    have h1 := (eLpNorm_sum_le (f := fun k ω ↦ ‖f (k + 1) ω - f k ω‖) (s := Finset.Ico n m)
      (μ := μ) (Fact.out : 1 ≤ p)).trans (Finset.sum_le_sum fun k _ ↦ hf_step k)
    have h2 : ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k < 3 * (1 / 2 : ℝ) ^ N := by
      have hsub : ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + k) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_of_le_one (by positivity) (by norm_num)
          (Nat.add_le_add_right hn j)).trans (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
            (summable_geometric_two.comp_injective (add_right_injective N)))
      have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + k) = 2 * (1 / 2 : ℝ) ^ N := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_two, mul_comm]
      linarith [show 0 < (1 / 2 : ℝ) ^ N by positivity]
    exact (h1.trans_eq (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 h2)
  have hS_cau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (S n - S m) p μ < B N := fun N n m hn hm ↦ by
    rcases le_total n m with hnm | hmn
    · simpa only [← neg_sub (S m) (S n), eLpNorm_neg] using hS_le N n m hn hnm
    · exact hS_le N m n hm hmn
  have hae_conv := MeasureTheory.Lp.ae_tendsto_of_cauchy_eLpNorm hS_meas Fact.out hB_sum hS_cau
  set E_good : Set Ω := {ω : Ω | (∑' k : ℕ, ‖f (k + 1) ω - f k ω‖ₑ) < ∞}
  have hE_meas : MeasurableSet E_good :=
    measurableSet_lt (Measurable.tsum fun k ↦
      IsWeakStarMeasurable.measurable_enorm
        (IsWeakStarMeasurable.sub (hf_meas (k + 1)) (hf_meas k))) measurable_const
  have hae_good : ∀ᵐ ω ∂μ, ω ∈ E_good := by
    refine hae_conv.mono fun ω ⟨l, hl⟩ ↦ ?_
    change (∑' k : ℕ, ‖f (k + 1) ω - f k ω‖ₑ) < ∞
    have hS_mono : Monotone (fun n ↦ S n ω) := monotone_nat_of_le_succ fun n ↦ by
      simp only [S, Finset.sum_range_succ, le_add_iff_nonneg_right, norm_nonneg]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := l))
    have hsum_eq : (∑ k ∈ Finset.range n, ‖f (k + 1) ω - f k ω‖ₑ) = ENNReal.ofReal (S n ω) := by
      simp only [S, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [ofReal_norm]
    exact hsum_eq ▸ ENNReal.ofReal_le_ofReal
      (ge_of_tendsto hl (eventually_atTop.2 ⟨n, fun _ hm ↦ hS_mono hm⟩))
  classical
  set f_lim : Ω → StrongDual 𝕜 X :=
    E_good.indicator fun ω ↦ f 0 ω + ∑' k : ℕ, (f (k + 1) ω - f k ω)
  have hf_lim_tendsto : ∀ ω ∈ E_good, Tendsto (fun n ↦ f n ω) atTop (𝓝 (f_lim ω)) := by
    intro ω hω
    have hsum_dual : Summable (fun k : ℕ ↦ f (k + 1) ω - f k ω) :=
      Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne)
    have ht := hsum_dual.hasSum.tendsto_sum_nat.const_add (f 0 ω)
    have htel : (fun n : ℕ ↦ f 0 ω + ∑ k ∈ Finset.range n, (f (k + 1) ω - f k ω)) =
        fun n ↦ f n ω := funext fun n ↦ by
      rw [Finset.sum_range_sub (fun m ↦ f m ω) n, add_sub_cancel]
    simpa only [htel, f_lim, Set.indicator_of_mem hω] using ht
  have hf_lim_meas : IsWeakStarMeasurable 𝕜 f_lim := fun x ↦ by
    refine measurable_of_tendsto_metrizable
      (fun n ↦ IsWeakStarMeasurable.indicator hE_meas (hf_meas n) x)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ E_good
    · simp only [Set.indicator_of_mem hω]
      exact ((ContinuousLinearMap.apply 𝕜 𝕜 x).continuous.tendsto _).comp (hf_lim_tendsto ω hω)
    · simp [f_lim, Set.indicator_of_notMem hω]
  have hdiff_le : ∀ N n : ℕ, N ≤ n →
      eLpNorm (fun ω ↦ ‖f n ω - f_lim ω‖) p μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
    intro N n hn
    refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun m ↦ (IsWeakStarMeasurable.measurable_norm
        (IsWeakStarMeasurable.sub (hf_meas n) (hf_meas m))).aestronglyMeasurable)
      (fun ω ↦ ‖f n ω - f_lim ω‖)
      (IsWeakStarMeasurable.measurable_norm
        (IsWeakStarMeasurable.sub (hf_meas n) hf_lim_meas)).aestronglyMeasurable
      (hae_good.mono fun ω hω ↦
        (continuous_norm.tendsto _).comp (tendsto_const_nhds.sub (hf_lim_tendsto ω hω)))).trans ?_
    refine liminf_le_of_frequently_le' (frequently_atTop.2 fun M ↦ ⟨max N M, le_max_right N M, ?_⟩)
    have hdist := hF N n (max N M) hn (le_max_left N M)
    rw [dist_eq_norm, norm_eq_eLpNorm_rep] at hdist
    have hae : (fun ω ↦ ‖(F n - F (max N M)).rep ω‖) =ᵐ[μ] fun ω ↦ ‖f n ω - f (max N M) ω‖ :=
      (rep_sub_ae (F n) (F (max N M))).mono fun _ hω ↦ by simp [hω, f]
    exact eLpNorm_congr_ae hae ▸ (ENNReal.le_ofReal_iff_toReal_le
      (F n - F (max N M)).eLpNorm_rep_lt_top.ne (by positivity)).2 hdist.le
  have hf_lim_lp : eLpNorm (fun ω ↦ ‖f_lim ω‖) p μ < ∞ := by
    refine (eLpNorm_mono_ae_real
      (IsWeakStarMeasurable.measurable_norm hf_lim_meas).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)).trans_lt
      ((eLpNorm_add_le Fact.out).trans_lt (ENNReal.add_lt_top.2 ⟨(F 0).eLpNorm_rep_lt_top,
        (hdiff_le 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩))
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    calc ‖f_lim ω‖ = ‖f 0 ω - (f 0 ω - f_lim ω)‖ := by abel_nf
      _ ≤ ‖f 0 ω‖ + ‖f 0 ω - f_lim ω‖ := norm_sub_le _ _
  refine ⟨VBp.mk f_lim hf_lim_meas hf_lim_lp, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_eLpNorm_rep]
  have hae : (fun ω ↦ ‖(F n - VBp.mk f_lim hf_lim_meas hf_lim_lp).rep ω‖) =ᵐ[μ]
      fun ω ↦ ‖f n ω - f_lim ω‖ := by
    filter_upwards [rep_sub_ae (F n) (VBp.mk f_lim hf_lim_meas hf_lim_lp),
      rep_mk_ae f_lim hf_lim_meas hf_lim_lp] with _ h₁ h₂
    simp [h₁, h₂, f]
  rw [eLpNorm_congr_ae hae]
  refine (le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiff_le N n hn))
    (ENNReal.toReal_ofReal (by positivity))).trans_lt hN

end Complete

end VBp

end VBpSpace

end Papers.arxiv_2209_02773
