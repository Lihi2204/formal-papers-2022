module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2204_04436.SobolevUnitInterval

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bounded-Variation Smoothness Spaces `X^s([0, 1])` and `X^1 ⊆ H¹(0, 1)`

This module formalizes the bounded-variation smoothness spaces `X^s([0, 1])`, their basic
structural properties, the spectral embedding `X^1([0, 1]) ⊆ H¹(0, 1)`, and the non-vacuity and
space-separation witnesses `|x - 1/2| ∈ X^1 \ X^2` from Felix Bartel, *Error Guarantees for Least
Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`, Subsection
4.2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.MemXSDeriv`, `Papers.arxiv_2204_04436.MemXS`: inductive
  characterization of `X^s([0, 1])` via absolutely continuous integral chains terminating in a
  bounded-variation `s`-th derivative on `[0, 1]`.
* `Papers.arxiv_2204_04436.sobolevH1OfMemXSDeriv`,
  `Papers.arxiv_2204_04436.memXS_one_mem_sobolevH1`: continuous embedding
  `X^1([0, 1]) ⊆ H¹(0, 1)`.
* `Papers.arxiv_2204_04436.memXS_one_abs_sub_half`,
  `Papers.arxiv_2204_04436.not_memXS_two_abs_sub_half`: separation witnesses showing
  `x ↦ |x - 1/2|` lies in `X^1([0, 1])` (hence `H¹(0, 1)`) but not in `X^2([0, 1])`.

## Source correspondence

* `paper_expand.tex`: Subsection 4.2 (definition of `X^s`,
  lines 782–788; embedding `X^1 ⊆ H¹(0, 1)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real

local instance instFactOneLeTwoENNRealBV : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private instance instIsFiniteMeasureUnitIntervalBV :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

/-! ### Bounded-Variation Smoothness Spaces `X^s([0, 1])` -/

/-- `MemXSDeriv s f g` asserts that `f : ℝ → E` admits an absolutely continuous derivative chain of
order `s` on `[0, 1]` whose `s`-th step agrees on `[0, 1]` with the bounded-variation function `g`.
-/
def MemXSDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (ℝ → E) → (ℝ → E) → Prop
  | 0, f, g => Set.EqOn f g (Set.Icc (0 : ℝ) 1) ∧ BoundedVariationOn f (Set.Icc (0 : ℝ) 1)
  | s + 1, f, g => ∃ u : ℝ → E,
      IntervalIntegrable u volume 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ x in (0 : ℝ)..t, u x) ∧
      MemXSDeriv s u g

theorem memXSDeriv_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) :
    MemXSDeriv 0 f g ↔
      Set.EqOn f g (Set.Icc (0 : ℝ) 1) ∧ BoundedVariationOn f (Set.Icc (0 : ℝ) 1) := by
  rw [MemXSDeriv.eq_1]

theorem memXSDeriv_succ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (f g : ℝ → E) :
    MemXSDeriv (s + 1) f g ↔ ∃ u : ℝ → E,
      IntervalIntegrable u volume 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ x in (0 : ℝ)..t, u x) ∧
      MemXSDeriv s u g := by
  rw [MemXSDeriv.eq_2]

/-- Membership in the space `X^s([0, 1])` of functions whose derivatives up to order `s - 1` are
absolutely continuous on `[0, 1]` and whose `s`-th derivative has bounded variation on `[0, 1]`. -/
def MemXS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ) (f : ℝ → E) : Prop :=
  ∃ g : ℝ → E, MemXSDeriv s f g

theorem memXS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MemXS (E := E) = fun s f ↦ ∃ g : ℝ → E, MemXSDeriv s f g := by
  unfold MemXS; rfl

theorem memXS_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (f : ℝ → E) :
    MemXS s f ↔ ∃ g : ℝ → E, MemXSDeriv s f g := by
  unfold MemXS; rfl

theorem MemXSDeriv.memXS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv s f g) : MemXS s f :=
  ⟨g, h⟩

theorem MemXSDeriv.boundedVariationOn_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv s f g) :
    BoundedVariationOn g (Set.Icc (0 : ℝ) 1) := by
  induction s generalizing f with
  | zero =>
    rw [memXSDeriv_zero_iff] at h
    rw [BoundedVariationOn, ← eVariationOn.congr h.1]; exact h.2
  | succ s ih =>
    rw [memXSDeriv_succ_iff] at h; rcases h with ⟨u, _, _, hu⟩; exact ih hu

theorem MemXSDeriv.absolutelyContinuousOnInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv (s + 1) f g) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  rw [memXSDeriv_succ_iff] at h; rcases h with ⟨u, hu_int, hu_eq, _⟩
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f 0) 0 1 :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith
      (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
  have hint : AbsolutelyContinuousOnInterval (fun t ↦ ∫ x in (0 : ℝ)..t, u x) 0 1 :=
    hu_int.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  exact (h0.add hint).congr fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact (hu_eq t ht).symm

theorem MemXSDeriv.boundedVariationOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv s f g) :
    BoundedVariationOn f (Set.Icc (0 : ℝ) 1) := by
  cases s with
  | zero => exact ((memXSDeriv_zero_iff f g).mp h).2
  | succ s =>
    simpa only [Set.uIcc_of_le zero_le_one] using
      h.absolutelyContinuousOnInterval.boundedVariationOn

theorem MemXSDeriv.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv (s + 1) f g) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  simpa only [Set.uIcc_of_le zero_le_one] using h.absolutelyContinuousOnInterval.continuousOn

theorem MemXSDeriv.clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {s : ℕ} {f g : ℝ → E} (h : MemXSDeriv s f g) :
    MemXSDeriv s (fun x ↦ T (f x)) (fun x ↦ T (g x)) := by
  induction s generalizing f with
  | zero =>
    rw [memXSDeriv_zero_iff] at h ⊢
    exact ⟨fun x hx ↦ congrArg T (h.1 hx), T.lipschitzWith.comp_boundedVariationOn h.2⟩
  | succ s ih =>
    rw [memXSDeriv_succ_iff] at h ⊢; rcases h with ⟨u, hu_int, hu_eq, hu⟩
    refine ⟨fun x ↦ T (u x), ⟨T.integrable_comp hu_int.1, T.integrable_comp hu_int.2⟩,
      fun t ht ↦ ?_, ih hu⟩
    rw [hu_eq t ht, map_add, T.intervalIntegral_comp_comm
      (hu_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc le_rfl ht.2))]

/-- Any function of bounded variation on `[0, 1]` lies in `L²(μ)` for every finite measure `μ`
supported on `[0, 1]`. -/
theorem memLp_of_boundedVariationOn_Icc {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopologyEither ℝ E] {f : ℝ → E}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp f 2 μ := by
  let φ : ℝ → ℝ := fun x ↦ (Set.projIcc 0 1 zero_le_one x : ℝ)
  have hf_ext : BoundedVariationOn (f ∘ φ) Set.univ :=
    ne_top_of_le_ne_top hf <| eVariationOn.comp_le_of_monotoneOn f φ
      (Monotone.monotoneOn
        (fun _ _ hab ↦ Subtype.coe_le_coe.mpr
          (monotone_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hab)) _)
      fun x _ ↦ (Set.projIcc 0 1 zero_le_one x).prop
  refine (hf_ext.memLp (μ := μ) (p := 2)).ae_eq ?_
  filter_upwards [hμ] with x hx; simp [φ, Set.projIcc_of_mem zero_le_one hx]

private lemma ae_mem_Icc_unitInterval : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact Set.Ioo_subset_Icc_self hx

/-- If `f : ℝ → E` has bounded variation on `[0, 1]`, then `‖f‖^2` is interval integrable on
`[0, 1]`. -/
theorem intervalIntegrable_sq_of_boundedVariationOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopologyEither ℝ E] {f : ℝ → E}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, IntegrableOn,
    ← unitIntervalMeasure_def]
  exact (memLp_of_boundedVariationOn_Icc hf unitIntervalMeasure
    ae_mem_Icc_unitInterval).norm.integrable_sq

theorem MemXS.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {f : ℝ → E} (h : MemXS (s + 1) f) : MemXS s f := by
  rcases h with ⟨g, hg⟩
  induction s generalizing f with
  | zero => exact ⟨f, (memXSDeriv_zero_iff f f).mpr ⟨fun _ _ ↦ rfl, hg.boundedVariationOn⟩⟩
  | succ s ih =>
    rw [memXSDeriv_succ_iff] at hg; rcases hg with ⟨u, hu_int, hu_eq, hu⟩
    obtain ⟨g', hg'⟩ := ih hu
    exact ⟨g', (memXSDeriv_succ_iff s f g').mpr ⟨u, hu_int, hu_eq, hg'⟩⟩

theorem MemXSDeriv.of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ {s : ℕ} {f : ℝ → E}, ContDiffOn ℝ (s + 1) f (Set.Icc (0 : ℝ) 1) →
      MemXSDeriv s f (iteratedDerivWithin s f (Set.Icc (0 : ℝ) 1))
  | 0, f, hf => by
    rw [memXSDeriv_zero_iff, iteratedDerivWithin_zero]
    have hf1 : ContDiffOn ℝ 1 f (Set.uIcc 0 1) := by
      simpa only [Nat.cast_zero, zero_add, Set.uIcc_of_le zero_le_one] using hf
    have hac := hf1.absolutelyContinuousOnInterval
    exact ⟨fun _ _ ↦ rfl, by
      simpa only [Set.uIcc_of_le zero_le_one] using hac.boundedVariationOn⟩
  | s + 1, f, hf => by
    have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hf' : ContDiffOn ℝ (s + 1) (derivWithin f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
      hf.derivWithin hu (by norm_cast)
    have ih := MemXSDeriv.of_contDiffOn hf'
    rw [← iteratedDerivWithin_succ'] at ih; rw [memXSDeriv_succ_iff]
    refine ⟨derivWithin f (Set.Icc (0 : ℝ) 1),
      hf'.continuousOn.intervalIntegrable_of_Icc zero_le_one, fun t ht ↦ ?_, ih⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.continuousOn.mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun x hx ↦ ((hf.differentiableOn (by simp) x ⟨hx.1.le, hx.2.le.trans ht.2⟩
        ).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)))
      ((hf'.continuousOn.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [hftc, add_sub_cancel]

/-! ### Spectral Embedding `X^1([0, 1]) ⊆ H¹(0, 1)` -/

private lemma integral_cos_int_mul_pi_zero_rates {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (m : ℝ) * x) = 0 := by
  have hm_real : Real.pi * (m : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm)
  let F : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F (Real.cos (Real.pi * (m : ℝ) * x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * (m : ℝ) * y) (Real.pi * (m : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi * (m : ℝ))
    simpa [F, Function.comp_def, mul_div_cancel_right₀ _ hm_real] using
      ((Real.hasDerivAt_sin (Real.pi * (m : ℝ) * x)).comp x h1).div_const (Real.pi * (m : ℝ))
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (Real.pi * (m : ℝ) * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (Real.pi * (m : ℝ) * x)).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, mul_comm Real.pi, Real.sin_int_mul_pi]

private lemma eq_zero_of_forall_inner_etaH1Lp_eq_zero {d : Lp ℝ 2 unitIntervalMeasure}
    (hd : ∀ k : ℕ, ⟪etaH1Lp k, d⟫_ℝ = 0) : d = 0 := by
  set cMap : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦
    ⟨fun x ↦ Real.cos (Real.pi * (k : ℝ) * x.1), by fun_prop⟩
  set S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := Submodule.span ℝ (Set.range cMap)
  have h1_mem : (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ S :=
    (show cMap 0 = 1 by ext x; simp [cMap]) ▸ Submodule.subset_span ⟨0, rfl⟩
  have hmul_gen (j k : ℕ) : cMap j * cMap k ∈ S := by
    have heq : cMap j * cMap k =
        (1 / 2 : ℝ) • cMap (j + k) + (1 / 2 : ℝ) • cMap (Int.natAbs ((j : ℤ) - (k : ℤ))) := by
      ext x
      change Real.cos (Real.pi * (j : ℝ) * x.1) * Real.cos (Real.pi * (k : ℝ) * x.1) = _
      have habs : Real.cos (Real.pi * ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) * x.1) =
          Real.cos (Real.pi * (j : ℝ) * x.1 - Real.pi * (k : ℝ) * x.1) := by
        rcases le_or_gt k j with hkj | hjk
        · have h1 : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]; push_cast; rfl
          rw [h1]; ring_nf
        · have h1 : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
            rw [← Int.cast_natCast, ← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg (by omega)]
            push_cast; rfl
          rw [h1, ← Real.cos_neg]; ring_nf
      have hadd : Real.pi * ((j + k : ℕ) : ℝ) * x.1 =
          Real.pi * (j : ℝ) * x.1 + Real.pi * (k : ℝ) * x.1 := by push_cast; ring
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, cMap,
        ContinuousMap.coe_mk]
      rw [habs, hadd, Real.cos_add, Real.cos_sub]; ring
    rw [heq]; exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨j + k, rfl⟩))
      (S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  have hmul_mem (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf : f ∈ S) : ∀ g ∈ S, f * g ∈ S := by
    refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
      (fun _ _ _ _ hu hv g hg ↦ by rw [add_mul]; exact S.add_mem (hu g hg) (hv g hg))
      (fun a _ _ hu g hg ↦ by rw [smul_mul_assoc]; exact S.smul_mem a (hu g hg)) hf
    rintro _ ⟨j, rfl⟩ g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
      (fun a _ _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem a hu) hg
    rintro _ ⟨k, rfl⟩; exact hmul_gen j k
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { S with
      mul_mem' := fun {f g} hf hg ↦ hmul_mem f hf g hg
      algebraMap_mem' := fun r ↦ by
        rw [show algebraMap ℝ C(Set.Icc (0 : ℝ) 1, ℝ) r = r • 1 by ext; simp]
        exact S.smul_mem r h1_mem }
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨⇑(cMap 1), ⟨cMap 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, by
      simp only [cMap, ContinuousMap.coe_mk, Nat.cast_one, mul_one]
      exact Real.strictAntiOn_cos.injOn.ne
        ⟨mul_nonneg Real.pi_pos.le x.2.1, mul_le_of_le_one_right Real.pi_pos.le x.2.2⟩
        ⟨mul_nonneg Real.pi_pos.le y.2.1, mul_le_of_le_one_right Real.pi_pos.le y.2.2⟩
        (fun hmul ↦ hxy (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hmul)))⟩
  have hdense : S.topologicalClosure = ⊤ := congrArg Subalgebra.toSubmodule
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)
  let extBCF : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (⇑f ∘ Set.projIcc 0 1 zero_le_one) (f.continuous.comp continuous_projIcc) ‖f‖
          (fun x ↦ f.norm_coe_le_norm _)
        map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl }
      1 (fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [one_mul] using BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
          (norm_nonneg f) (fun x ↦ f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)))
  let toL2 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
    (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
  have h_orth_cMap (k : ℕ) : ⟪toL2 (cMap k), d⟫_ℝ = 0 := by
    by_cases hk : k = 0
    · subst hk
      have heq : ⟪toL2 (cMap 0), d⟫_ℝ = ⟪etaH1Lp 0, d⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ
            (extBCF (cMap 0)), etaH1Lp_coeFn 0] with x hx1 hx2
        dsimp only [toL2, ContinuousLinearMap.comp_apply] at *
        rw [hx1, hx2]; simp [extBCF, cMap]
      rw [heq, hd 0]
    · have heq : Real.sqrt 2 * ⟪toL2 (cMap k), d⟫_ℝ = ⟪etaH1Lp k, d⟫_ℝ := by
        rw [← real_inner_smul_left, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (Real.sqrt 2) (toL2 (cMap k)),
          BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF (cMap k)),
          etaH1Lp_coeFn k, ae_mem_Icc_unitInterval] with x hxs hx1 hx2 hxm
        dsimp only [toL2, ContinuousLinearMap.comp_apply] at *
        rw [hxs, Pi.smul_apply, smul_eq_mul, hx1, hx2, etaH1_of_ne_zero hk]
        simp [extBCF, cMap, Set.projIcc_of_mem zero_le_one hxm]
      rw [hd k] at heq
      exact (mul_eq_zero.mp heq).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h_orth_cont (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ⟪toL2 f, d⟫_ℝ = 0 := by
    let kerSub : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
      LinearMap.ker ((innerSL ℝ d).toLinearMap.comp toL2.toLinearMap)
    have hker_closed : IsClosed (kerSub : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
      isClosed_eq ((innerSL ℝ d).continuous.comp toL2.continuous) continuous_const
    have hspan_le : S ≤ kerSub := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, kerSub, LinearMap.mem_ker, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [real_inner_comm]; exact h_orth_cMap k
    have hmem : f ∈ kerSub := by
      have hcl := Submodule.topologicalClosure_minimal _ hspan_le hker_closed
      rw [hdense] at hcl; exact hcl trivial
    rw [real_inner_comm]; exact hmem
  apply ext_inner_left ℝ; intro h; rw [inner_zero_right]
  refine (BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ
    (by norm_num)).induction_on h (isClosed_eq (continuous_id.inner continuous_const)
    continuous_const) fun b ↦ ?_
  let fb : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ b x.1, b.continuous.comp continuous_subtype_val⟩
  have hb_inner :
      ⟪BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ b, d⟫_ℝ = ⟪toL2 fb, d⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ b,
      BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF fb),
      ae_mem_Icc_unitInterval] with x hx1 hx2 hxm
    dsimp only [toL2, ContinuousLinearMap.comp_apply] at *
    rw [hx1, hx2]; simp [extBCF, fb, Set.projIcc_of_mem zero_le_one hxm]
  rw [hb_inner]; exact h_orth_cont fb

private noncomputable def sSin (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x)

private lemma sSin_memLp (k : ℕ) : MemLp (sSin k) 2 unitIntervalMeasure :=
  MemLp.of_bound (by unfold sSin; fun_prop : Continuous _).aestronglyMeasurable
    (Real.sqrt 2) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, sSin, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _))

private noncomputable def sSinLp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (sSin_memLp k).toLp (sSin k)

private lemma orthonormal_sSinLp : Orthonormal ℝ sSinLp := by
  rw [orthonormal_iff_ite]; intro j k; rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(sSinLp j : ℝ → ℝ) x, (sSinLp k : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ sSin j x * sSin k x := by
    filter_upwards [(sSin_memLp j).coeFn_toLp, (sSin_memLp k).coeFn_toLp] with x hj hk
    dsimp only [sSinLp]
    rw [hj, hk, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [integral_congr_ae hae, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hprod (x : ℝ) : sSin j x * sSin k x =
      Real.cos (Real.pi * ((((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) : ℝ) * x) -
        Real.cos (Real.pi * ((((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) : ℝ) * x) := by
    dsimp only [sSin]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : Real.pi * ((((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) : ℝ) * x =
        Real.pi * ((j + 1 : ℕ) : ℝ) * x - Real.pi * ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring
    have h2 : Real.pi * ((((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) : ℝ) * x =
        Real.pi * ((j + 1 : ℕ) : ℝ) * x + Real.pi * ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    calc Real.sqrt 2 * Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * x) *
          (Real.sqrt 2 * Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * x) *
              Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x)) := by ring
      _ = 2 * (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * x) *
            Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x)) := by rw [hsq]
      _ = _ := by ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  simp_rw [← Int.cast_add, ← Int.cast_sub]
  have hsum_ne : ((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  rw [integral_cos_int_mul_pi_zero_rates hsum_ne, sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hdiff_ne : ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [integral_cos_int_mul_pi_zero_rates hdiff_ne, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

private lemma orthonormal_scaled_etaH1Sobolev :
    Orthonormal ℝ (fun k ↦ Real.sqrt (σH1Sq k) • etaH1Sobolev k) := by
  rw [orthonormal_iff_ite]; intro k l
  rw [real_inner_smul_left, real_inner_smul_right]
  have h1 := congrArg (⟪·, etaH1Sobolev l⟫_ℝ) (sobolevH1GramOp_etaH1Sobolev k)
  rw [sobolevH1GramOp_inner, real_inner_smul_left, sobolevH1ToL2_etaH1Sobolev,
    sobolevH1ToL2_etaH1Sobolev, orthonormal_iff_ite.mp orthonormal_etaH1Lp k l] at h1
  have hk_pos : σH1Sq k ≠ 0 := (σH1Sq_pos k).ne'
  have h_inner : ⟪etaH1Sobolev k, etaH1Sobolev l⟫_ℝ = if k = l then (σH1Sq k)⁻¹ else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte] at h1 ⊢; exact eq_inv_of_mul_eq_one_right h1.symm
    · simp only [hkl, ↓reduceIte] at h1 ⊢; exact (mul_eq_zero.mp h1.symm).resolve_left hk_pos
  rw [h_inner]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hsq : Real.sqrt (σH1Sq k) * Real.sqrt (σH1Sq k) = σH1Sq k :=
      Real.mul_self_sqrt (σH1Sq_pos k).le
    calc Real.sqrt (σH1Sq k) * (Real.sqrt (σH1Sq k) * (σH1Sq k)⁻¹)
        = (Real.sqrt (σH1Sq k) * Real.sqrt (σH1Sq k)) * (σH1Sq k)⁻¹ := by ring
      _ = 1 := by rw [hsq, mul_inv_cancel₀ hk_pos]
  · simp [hkl]

private lemma summable_of_orthonormal_of_summable_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e) {c : ℕ → ℝ}
    (hc : Summable fun k ↦ (c k) ^ 2) :
    HasSum (fun k ↦ c k • e k) (∑' k, c k • e k) ∧ ‖∑' k, c k • e k‖ ^ 2 = ∑' k, (c k) ^ 2 := by
  have hnorm (t : Finset ℕ) : ‖∑ i ∈ t, c i • e i‖ ^ 2 = ∑ i ∈ t, (c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp_rw [sum_inner, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_ite_eq' t i, ite_eq_left_iff.mpr fun h ↦ absurd hi h, sq]
  have hcauchy : CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, c i • e i := by
    rw [cauchySeq_finset_iff_vanishing_norm]; intro ε hε
    obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.mp hc.hasSum.cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t hts ↦ ?_⟩
    have h1 := hs t hts
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← hnorm t] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hhas : HasSum (fun k ↦ c k • e k) u := hu
  have hsum : Summable fun k ↦ c k • e k := ⟨u, hhas⟩
  rw [hsum.hasSum.unique hhas]
  refine ⟨hhas, tendsto_nhds_unique
    (((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp hhas.tendsto_sum_nat) ?_⟩
  simpa only [Function.comp_def, hnorm] using hc.hasSum.tendsto_sum_nat

private lemma l2_norm_sq_eq_integral_unit {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(hf.toLp f : ℝ → ℝ) x, (hf.toLp f : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
      fun x ↦ f x ^ 2 := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma memXSDeriv_one_spectral_summable {f g : ℝ → ℝ} (h : MemXSDeriv 1 f g) :
    let a : ℕ → ℝ := fun k ↦ ∫ x in (0 : ℝ)..1, etaH1 k x * f x
    Summable (fun k ↦ (a k) ^ 2 / σH1Sq k) ∧
      ∑' k, (a k) ^ 2 / σH1Sq k ≤ (∫ x in (0 : ℝ)..1, f x ^ 2) + ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  intro a
  have hf_mem := memLp_of_boundedVariationOn_Icc h.boundedVariationOn unitIntervalMeasure
    ae_mem_Icc_unitInterval
  have hg_mem := memLp_of_boundedVariationOn_Icc h.boundedVariationOn_deriv unitIntervalMeasure
    ae_mem_Icc_unitInterval
  let fLp := hf_mem.toLp f; let gLp := hg_mem.toLp g
  have hinner_a (k : ℕ) : ⟪etaH1Lp k, fLp⟫_ℝ = a k := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(etaH1Lp k : ℝ → ℝ) x, (fLp : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
        fun x ↦ etaH1 k x * f x := by
      filter_upwards [etaH1Lp_coeFn k, hf_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [integral_congr_ae hae, unitIntervalMeasure_def,
      setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  have ha_sum : Summable fun k ↦ (a k) ^ 2 := by
    rw [show (fun k ↦ (a k) ^ 2) = fun k ↦ ‖⟪etaH1Lp k, fLp⟫_ℝ‖ ^ 2 from
      funext fun k ↦ by rw [hinner_a k, Real.norm_eq_abs, sq_abs]]
    exact orthonormal_etaH1Lp.inner_products_summable fLp
  have ha_le : ∑' k, (a k) ^ 2 ≤ ∫ x in (0 : ℝ)..1, f x ^ 2 := by
    rw [← l2_norm_sq_eq_integral_unit hf_mem,
      show (fun k ↦ (a k) ^ 2) = fun k ↦ ‖⟪etaH1Lp k, fLp⟫_ℝ‖ ^ 2 from
        funext fun k ↦ by rw [hinner_a k, Real.norm_eq_abs, sq_abs]]
    exact orthonormal_etaH1Lp.tsum_inner_products_le fLp
  have hibp (k : ℕ) : (Real.pi * ((k + 1 : ℕ) : ℝ)) * a (k + 1) = -⟪sSinLp k, gLp⟫_ℝ := by
    obtain ⟨u, hu_int, hu_eq, hu_base⟩ := (memXSDeriv_succ_iff 0 f g).mp h
    rw [memXSDeriv_zero_iff] at hu_base
    set ω : ℝ := Real.pi * ((k + 1 : ℕ) : ℝ)
    have hω_pos : 0 < ω := mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
    let φ : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
    have hφ_cd : ContDiff ℝ 1 φ :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const ω
    have hφ_d (x : ℝ) : deriv φ x = Real.cos (ω * x) := by
      have hd := ((Real.hasDerivAt_sin (ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul ω)).div_const ω
      exact (hd.congr_deriv (by field_simp [hω_pos.ne'])).deriv
    have hrec := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      zero_le_one hφ_cd hu_int
    simp_rw [hφ_d, smul_eq_mul] at hrec
    have hφ1 : φ 1 = 0 := by
      dsimp only [φ, ω]; rw [mul_one, mul_comm Real.pi, Real.sin_nat_mul_pi, zero_div]
    rw [hφ1, zero_mul, zero_sub] at hrec
    have ha_eq : a (k + 1) = Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
        (Real.cos (ω * x) * f 0 + Real.cos (ω * x) * ∫ t in (0 : ℝ)..x, u t) := by
      dsimp only [a]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [etaH1_of_ne_zero (Nat.succ_ne_zero k), hu_eq x hx]; ring
    have hc0 : ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * f 0 = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have h0 : ∫ x in (0 : ℝ)..1, Real.cos (ω * x) = 0 := by
        simpa [ω] using
          integral_cos_int_mul_pi_zero_rates (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k))
      rw [h0, zero_mul]
    have hint1 : IntervalIntegrable (fun x ↦ Real.cos (ω * x) * f 0) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint2 :
        IntervalIntegrable (fun x ↦ Real.cos (ω * x) * ∫ t in (0 : ℝ)..x, u t) volume 0 1 :=
      ((intervalIntegral.continuousOn_primitive_interval' hu_int (by simp [zero_le_one])).mono
        (by simp [zero_le_one])).intervalIntegrable_of_Icc zero_le_one |>.continuousOn_mul
          (by fun_prop : Continuous _).continuousOn
    have hinner_g : ⟪sSinLp k, gLp⟫_ℝ = ∫ x in (0 : ℝ)..1, sSin k x * g x := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(sSinLp k : ℝ → ℝ) x, (gLp : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
          fun x ↦ sSin k x * g x := by
        filter_upwards [(sSin_memLp k).coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2
        dsimp only [sSinLp]
        rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          mul_comm]
      rw [integral_congr_ae hae, unitIntervalMeasure_def,
        setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hug :
        (∫ x in (0 : ℝ)..1, φ x * u x) = (1 / ω) * ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * g x := by
      have heq :
          ∫ x in (0 : ℝ)..1, φ x * u x = ∫ x in (0 : ℝ)..1, (1 / ω) * (Real.sin (ω * x) * g x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hx
          rw [hu_base.1 hx]; dsimp only [φ]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [ha_eq, intervalIntegral.integral_add hint1 hint2, hc0, zero_add, hrec, hug, hinner_g]
    have hsg : (∫ x in (0 : ℝ)..1, sSin k x * g x) =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * g x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [sSin, ω]; ring
    rw [hsg]; field_simp [hω_pos.ne']
  have hcongr : (fun k : ℕ ↦ (Real.pi * ((k + 1 : ℕ) : ℝ) * a (k + 1)) ^ 2) =
      fun k ↦ ‖⟪sSinLp k, gLp⟫_ℝ‖ ^ 2 := funext fun k ↦ by
    rw [hibp k, neg_sq, Real.norm_eq_abs, sq_abs]
  have hb_sum_succ : Summable fun k : ℕ ↦ (Real.pi * ((k + 1 : ℕ) : ℝ) * a (k + 1)) ^ 2 := by
    rw [hcongr]; exact orthonormal_sSinLp.inner_products_summable gLp
  have hb_le_succ : ∑' k : ℕ, (Real.pi * ((k + 1 : ℕ) : ℝ) * a (k + 1)) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    rw [hcongr, ← l2_norm_sq_eq_integral_unit hg_mem]
    exact orthonormal_sSinLp.tsum_inner_products_le gLp
  have hb_sum : Summable fun k : ℕ ↦ (Real.pi * (k : ℝ) * a k) ^ 2 :=
    (summable_nat_add_iff 1).mp hb_sum_succ
  have hb_le : ∑' k : ℕ, (Real.pi * (k : ℝ) * a k) ^ 2 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by
    rw [hb_sum.tsum_eq_zero_add]; simpa using hb_le_succ
  have heq (k : ℕ) : (a k) ^ 2 / σH1Sq k = (a k) ^ 2 + (Real.pi * (k : ℝ) * a k) ^ 2 := by
    rw [σH1Sq_apply, one_div, div_inv_eq_mul]; ring
  simp_rw [heq]
  exact ⟨ha_sum.add hb_sum, (Summable.tsum_add ha_sum hb_sum).le.trans (add_le_add ha_le hb_le)⟩

/-- Canonical embedding of `X^1([0, 1])` real-valued functions into `SobolevH1Unit`. -/
noncomputable def sobolevH1OfMemXSDeriv {f g : ℝ → ℝ} (_ : MemXSDeriv 1 f g) : SobolevH1Unit :=
  ∑' k : ℕ, (∫ x in (0 : ℝ)..1, etaH1 k x * f x) • etaH1Sobolev k

theorem sobolevH1ToL2_ofMemXSDeriv_ae {f g : ℝ → ℝ} (h : MemXSDeriv 1 f g) :
    (sobolevH1ToL2 (sobolevH1OfMemXSDeriv h) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  have hc : CompleteSpace SobolevH1Unit := inferInstance
  let a : ℕ → ℝ := fun k ↦ ∫ x in (0 : ℝ)..1, etaH1 k x * f x
  let c : ℕ → ℝ := fun k ↦ a k / Real.sqrt (σH1Sq k)
  obtain ⟨hc_sum, _⟩ := memXSDeriv_one_spectral_summable h
  have hc2 : Summable fun k ↦ (c k) ^ 2 := by
    rw [show (fun k ↦ (c k) ^ 2) = fun k ↦ (a k) ^ 2 / σH1Sq k from
      funext fun k ↦ by dsimp only [c]; rw [div_pow, Real.sq_sqrt (σH1Sq_pos k).le]]
    exact hc_sum
  obtain ⟨hhas, _⟩ := summable_of_orthonormal_of_summable_sq orthonormal_scaled_etaH1Sobolev hc2
  have hterm (k : ℕ) : c k • (Real.sqrt (σH1Sq k) • etaH1Sobolev k) = a k • etaH1Sobolev k := by
    dsimp only [c]; rw [smul_smul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (σH1Sq_pos k))]
  have ha_has : HasSum (fun k ↦ a k • etaH1Sobolev k) (sobolevH1OfMemXSDeriv h) := by
    simp_rw [hterm] at hhas
    have hs : Summable (fun k ↦ a k • etaH1Sobolev k) := ⟨_, hhas⟩
    exact hs.hasSum
  have hl2_has :
      HasSum (fun k ↦ a k • etaH1Lp k) (sobolevH1ToL2 (sobolevH1OfMemXSDeriv h)) :=
    (ha_has.map sobolevH1ToL2 sobolevH1ToL2.continuous).congr_fun fun k ↦ by
      dsimp only [Function.comp_def]; rw [map_smul, sobolevH1ToL2_etaH1Sobolev]
  have hf_mem := memLp_of_boundedVariationOn_Icc h.boundedVariationOn unitIntervalMeasure
    ae_mem_Icc_unitInterval
  let fLp := hf_mem.toLp f
  have hinner_zero (n : ℕ) : ⟪etaH1Lp n, sobolevH1ToL2 (sobolevH1OfMemXSDeriv h) - fLp⟫_ℝ = 0 := by
    have h1 : HasSum (fun k ↦ ⟪etaH1Lp n, a k • etaH1Lp k⟫_ℝ)
        ⟪etaH1Lp n, sobolevH1ToL2 (sobolevH1OfMemXSDeriv h)⟫_ℝ :=
      hl2_has.map (innerSL ℝ (etaH1Lp n)) (innerSL ℝ (etaH1Lp n)).continuous
    have h2 : (fun k ↦ ⟪etaH1Lp n, a k • etaH1Lp k⟫_ℝ) = fun k ↦ if k = n then a n else 0 := by
      ext k; rw [real_inner_smul_right, orthonormal_iff_ite.mp orthonormal_etaH1Lp n k]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
    rw [h2] at h1
    have hlhs : ⟪etaH1Lp n, sobolevH1ToL2 (sobolevH1OfMemXSDeriv h)⟫_ℝ = a n :=
      h1.unique (hasSum_ite_eq n (a n))
    have hrhs : ⟪etaH1Lp n, fLp⟫_ℝ = a n := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(etaH1Lp n : ℝ → ℝ) x, (fLp : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
          fun x ↦ etaH1 n x * f x := by
        filter_upwards [etaH1Lp_coeFn n, hf_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          mul_comm]
      rw [integral_congr_ae hae, unitIntervalMeasure_def,
        setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [inner_sub_right, hlhs, hrhs, sub_self]
  have heq : sobolevH1ToL2 (sobolevH1OfMemXSDeriv h) = fLp :=
    sub_eq_zero.mp (eq_zero_of_forall_inner_etaH1Lp_eq_zero hinner_zero)
  rw [heq]; exact hf_mem.coeFn_toLp

theorem norm_sobolevH1OfMemXSDeriv_sq_le {f g : ℝ → ℝ} (h : MemXSDeriv 1 f g) :
    ‖sobolevH1OfMemXSDeriv h‖ ^ 2 ≤
      (∫ x in (0 : ℝ)..1, f x ^ 2) + ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  have hc : CompleteSpace SobolevH1Unit := inferInstance
  let a : ℕ → ℝ := fun k ↦ ∫ x in (0 : ℝ)..1, etaH1 k x * f x
  let c : ℕ → ℝ := fun k ↦ a k / Real.sqrt (σH1Sq k)
  obtain ⟨hc_sum, hc_le⟩ := memXSDeriv_one_spectral_summable h
  have hc2 : Summable fun k ↦ (c k) ^ 2 := by
    rw [show (fun k ↦ (c k) ^ 2) = fun k ↦ (a k) ^ 2 / σH1Sq k from
      funext fun k ↦ by dsimp only [c]; rw [div_pow, Real.sq_sqrt (σH1Sq_pos k).le]]
    exact hc_sum
  obtain ⟨_, hnorm⟩ := summable_of_orthonormal_of_summable_sq orthonormal_scaled_etaH1Sobolev hc2
  have hterm (k : ℕ) : c k • (Real.sqrt (σH1Sq k) • etaH1Sobolev k) = a k • etaH1Sobolev k := by
    dsimp only [c]; rw [smul_smul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (σH1Sq_pos k))]
  simp_rw [hterm] at hnorm
  change ‖sobolevH1OfMemXSDeriv h‖ ^ 2 ≤ _
  rw [show sobolevH1OfMemXSDeriv h = ∑' k, a k • etaH1Sobolev k from rfl, hnorm]
  exact (le_of_eq (tsum_congr fun k ↦ by
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (σH1Sq_pos k).le])).trans hc_le

/-- Every real-valued function in `X^1([0, 1])` represents an element of `SobolevH1Unit`
(`H¹(0, 1)`). -/
theorem memXS_one_mem_sobolevH1 {f : ℝ → ℝ} (hf : MemXS 1 f) :
    ∃ u : SobolevH1Unit, (sobolevH1ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  rcases hf with ⟨g, hg⟩
  exact ⟨sobolevH1OfMemXSDeriv hg, sobolevH1ToL2_ofMemXSDeriv_ae hg⟩

/-! ### Non-Vacuity and Space-Separation Witnesses -/

/-- Witness: `x ↦ |x - 1 / 2|` lies in `X^1([0, 1])` (with weak derivative `±1`) and hence in
`SobolevH1Unit`, but not in `X^2([0, 1])`. -/
theorem memXS_one_abs_sub_half : MemXS 1 (fun x : ℝ ↦ |x - 1 / 2|) := by
  let u : ℝ → ℝ := fun x ↦ if x < 1 / 2 then -1 else 1
  have hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1) := by
    intro a _ b _ hab; dsimp only [u]; split_ifs <;> linarith
  have hu_bv : BoundedVariationOn u (Set.Icc (0 : ℝ) 1) :=
    hu_mono.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [u]; split_ifs <;> norm_num
  have hu_int : IntervalIntegrable u volume 0 1 :=
    hu_bv.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  refine ⟨u, (memXSDeriv_succ_iff 0 _ u).mpr ⟨u, hu_int, fun t ht ↦ ?_,
    (memXSDeriv_zero_iff u u).mpr ⟨fun _ _ ↦ rfl, hu_bv⟩⟩⟩
  rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
  by_cases hlt : t ≤ 1 / 2
  · have h_eq : ∫ x in (0 : ℝ)..t, u x = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd (hx.2.trans_le hlt) h
    rw [h_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      abs_of_nonpos (by linarith)]; ring
  · have h12 : (1 / 2 : ℝ) ≤ t := by linarith
    have h1 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), u x = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
    have h2 : ∫ x in (1 / 2 : ℝ)..t, u x = ∫ _ in (1 / 2 : ℝ)..t, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [u]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 / 2) (c := t)
      (hu_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)))
      (hu_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h12]
        exact Set.Icc_subset_Icc (by norm_num) ht.2))
    rw [← hsplit, h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, smul_eq_mul, abs_of_nonneg (by linarith)]; ring

theorem not_memXS_two_abs_sub_half : ¬ MemXS 2 (fun x : ℝ ↦ |x - 1 / 2|) := by
  rintro ⟨g, hg⟩
  rw [memXSDeriv_succ_iff] at hg; rcases hg with ⟨u, hu_int, hu_eq, hu_mem⟩
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := hu_mem.continuousOn
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu_at : ContinuousAt u (1 / 2) := hu_cont.continuousAt (Icc_mem_nhds h12.1 h12.2)
  have hderiv_int :
      HasDerivAt (fun t ↦ |0 - 1 / 2| + ∫ x in (0 : ℝ)..t, u x) (u (1 / 2)) (1 / 2) :=
    (intervalIntegral.integral_hasDerivAt_right
      (hu_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hu_cont.mono Set.Ioo_subset_Icc_self)
        (1 / 2) h12)
      hu_at).const_add _
  have hderiv_abs : HasDerivAt (fun x : ℝ ↦ |x - 1 / 2|) (u (1 / 2)) (1 / 2) :=
    hderiv_int.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds h12.1 h12.2)
      fun t ht ↦ hu_eq t ht)
  have hslope := hderiv_abs.tendsto_slope_zero
  have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(1 / 2 + t) - 1 / 2| - |(1 / 2 : ℝ) - 1 / 2|))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp [abs_of_pos ht0, smul_eq_mul, inv_mul_cancel₀ ht0.ne']
  have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(1 / 2 + t) - 1 / 2| - |(1 / 2 : ℝ) - 1 / 2|))
      (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t < (0 : ℝ) := ht
    simp [abs_of_neg ht0, smul_eq_mul, inv_mul_cancel₀ ht0.ne]
  have h1 : u (1 / 2) = 1 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)) hr
  have h2 : u (1 / 2) = -1 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_lt ht)) hl
  linarith

end Papers.arxiv_2204_04436
