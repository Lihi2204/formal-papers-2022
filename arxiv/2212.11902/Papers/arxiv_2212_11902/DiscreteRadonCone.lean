module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.VectorRadon

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The Reflection Mapping and the Cone `𝕂(ℝ^d)` of Discrete Vector-Valued Radon Measures

Formalizes the reflection mapping `ℛ : Π(ℝ^d_0 × ℝ^d) → ℳ(ℝ^d, ℝ^d)` (`reflect`), the discrete
vector-valued Radon measure cone `𝕂(ℝ^d) = ℛ(Π(ℝ^d_0 × ℝ^d))` (`DiscreteRadonCone d`), and
**Theorem 2.2** of *Classical gases with singular densities* (`arXiv:2212.11902v1`).

## Main declarations

- `reflect`, `reflect_apply_of_isBounded`, `reflect_apply_singleton`, `reflect_injective`,
  `summable_pairTest_reflect`, `pairTest_reflect`, `measurable_reflect`,
  `measurableEmbedding_reflect`, `measurableSet_range_reflect`.
- `DiscreteRadonCone`, `DiscreteRadonCone.borel_eq_comap_toMeasure`, `reflectToCone`,
  `reflectEquiv`, `reflectMeasurableEquiv`, `DiscreteRadonCone.instStandardBorelSpace`,
  `borel_discreteRadonCone_eq_image_plato`, `DiscreteRadonCone.support`,
  `DiscreteRadonCone.velAt`, `DiscreteRadonCone.velAtPunctured`, `DiscreteRadonCone.pairTest`,
  `DiscreteRadonCone.zero`, `DiscreteRadonCone.single`, `DiscreteRadonCone.markProj`,
  `DiscreteRadonCone.measurable_markProj`, `DiscreteRadonCone.erasePt`,
  `DiscreteRadonCone.insertPt`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`):
  - `reflect`, `DiscreteRadonCone` (Section 2.1): lines 275–288.
  - Theorem 2.2 (`borel_discreteRadonCone_eq_image_plato`) and `pairTest` (Section 2.3):
    lines 413–437.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. The reflection mapping `ℛ : Π(ℝ^d_0 × ℝ^d) → ℳ(ℝ^d, ℝ^d)` -/

section Reflection

variable {d : ℕ}

private lemma abs_cc_le_norm (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ ‖φ.toBoundedContinuousFunction‖ := by
  simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x

private lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]

private lemma tsum_pts_eq_toConfig (γ : PlatoSpace d) {β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] (g : PhaseSpace d → β) :
    (∑' p : γ.pts, g p.1) = ∑' p : γ.toConfig.pts, g p.1 :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [γ.pts_def]).tsum_eq (fun p : γ.toConfig.pts ↦ g p.1)

private lemma tsum_indicator_nnnorm_lt_top (γ : PlatoSpace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    (∑' p : γ.pts, Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2) < ⊤ := by
  have hlt := (isPlatoConfig_iff_isBounded.mp γ.isPlato).2 Λ hΛb
  rw [localVelFunctional_def] at hlt
  rwa [tsum_pts_eq_toConfig γ (fun p ↦ Λ.indicator (fun _ ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p.2)]

private lemma summable_indicator_norm_of_isBounded (γ : PlatoSpace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    Summable (fun p : γ.pts ↦ ‖Λ.indicator (fun _ ↦ p.1.1.val) p.1.2‖) :=
  (ENNReal.summable_toReal (tsum_indicator_nnnorm_lt_top γ hΛb).ne).congr fun p ↦ by
    by_cases hp : p.1.2 ∈ Λ <;> simp [hp]

private lemma summable_indicator_vel_of_isBounded (γ : PlatoSpace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    Summable (fun p : γ.pts ↦ Λ.indicator (fun _ ↦ p.1.1.val) p.1.2) :=
  (summable_indicator_norm_of_isBounded γ hΛb).of_norm

private lemma tsum_ofReal_le_vel_lt_top (γ : PlatoSpace d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) {C : ℝ} (hC : 0 ≤ C) (g : PhaseSpace d → ℝ)
    (hg : ∀ p : γ.pts, g p.1 ≤ C * ‖Λ.indicator (fun _ ↦ p.1.1.val) p.1.2‖) :
    (∑' p : γ.pts, ENNReal.ofReal (max (g p.1) 0)) < ⊤ := by
  have hbound : ∀ p : γ.pts, ENNReal.ofReal (max (g p.1) 0) ≤
      ENNReal.ofReal C * Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 := fun p ↦ by
    calc ENNReal.ofReal (max (g p.1) 0)
        ≤ ENNReal.ofReal (C * ‖Λ.indicator (fun _ ↦ p.1.1.val) p.1.2‖) :=
          ENNReal.ofReal_le_ofReal (max_le (hg p) (by positivity))
      _ = ENNReal.ofReal C * ENNReal.ofReal ‖Λ.indicator (fun _ ↦ p.1.1.val) p.1.2‖ :=
          ENNReal.ofReal_mul hC
      _ = ENNReal.ofReal C * Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 := by
          congr 1; by_cases hp : p.1.2 ∈ Λ <;> simp [hp, ofReal_norm, eNorm_eq_nnNorm]
  calc ∑' p : γ.pts, ENNReal.ofReal (max (g p.1) 0)
      ≤ ∑' p : γ.pts, ENNReal.ofReal C * Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 :=
        tsum_le_tsum hbound
    _ = ENNReal.ofReal C * ∑' p : γ.pts, Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 :=
        ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_indicator_nnnorm_lt_top γ hΛb)

/-- The reflection mapping `ℛ : Π(ℝ^d_0 × ℝ^d) → ℳ(ℝ^d, ℝ^d)`, sending a Plato configuration
`γ = {(v_x, x)}` to the discrete vector-valued Radon measure `∑_{x ∈ τ(γ)} v_x δ_x`. -/
def reflect (γ : PlatoSpace d) : LocalVectorMeasure d where
  measureOf' s := by
    classical
    exact if IsBounded s ∧ MeasurableSet s then
      ∑' p : γ.pts, s.indicator (fun _ ↦ p.1.1.val) p.1.2
    else 0
  empty' := by simp
  not_bounded_or_measurable' s hs := by classical simp [hs]
  m_iUnion' f hfm hfb hfd := by
    classical
    have hfb_i : ∀ i, IsBounded (f i) := fun i ↦ hfb.subset (subset_iUnion f i)
    simp only [hfb_i, hfm, and_self, ↓reduceIte, hfb, MeasurableSet.iUnion hfm]
    let g : ℕ → γ.pts → EuclideanSpace ℝ (Fin d) :=
      fun i p ↦ (f i).indicator (fun _ ↦ p.1.1.val) p.1.2
    have hrow : ∀ p : γ.pts,
        HasSum (fun i : ℕ ↦ g i p) ((⋃ i, f i).indicator (fun _ ↦ p.1.1.val) p.1.2) ∧
        HasSum (fun i : ℕ ↦ ‖g i p‖) ‖(⋃ i, f i).indicator (fun _ ↦ p.1.1.val) p.1.2‖ := by
      intro p
      by_cases hp : p.1.2 ∈ ⋃ i, f i
      · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hp
        have hnot : ∀ j ≠ i₀, p.1.2 ∉ f j := fun j hj ↦ disjoint_right.mp (hfd hj) hi₀
        exact ⟨by simpa [g, hp, hi₀] using
            hasSum_single i₀ (f := fun i ↦ g i p) fun j hj ↦ by simp [g, hnot j hj],
          by simpa [g, hp, hi₀] using
            hasSum_single i₀ (f := fun i ↦ ‖g i p‖) fun j hj ↦ by simp [g, hnot j hj]⟩
      · have hnot : ∀ j, p.1.2 ∉ f j := fun j hj ↦ hp (mem_iUnion.mpr ⟨j, hj⟩)
        exact ⟨by simpa [hp] using hasSum_zero.congr_fun fun j ↦ by simp [g, hnot j],
          by simpa [hp] using hasSum_zero.congr_fun fun j ↦ by simp [g, hnot j]⟩
    have hswap : Summable (fun x : γ.pts × ℕ ↦ ‖g x.2 x.1‖) :=
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun p ↦ (hrow p).2.summable,
          (summable_indicator_norm_of_isBounded γ hfb).congr fun p ↦ (hrow p).2.tsum_eq.symm⟩
    have hprod' : Summable (uncurry fun (p : γ.pts) (i : ℕ) ↦ g i p) := hswap.of_norm
    have hprod : Summable (uncurry g) :=
      ((Equiv.prodComm ℕ γ.pts).summable_iff (f := uncurry fun p i ↦ g i p)).mpr hprod'
    have hsum := hprod.hasSum.prod_fiberwise fun i ↦
      (summable_indicator_vel_of_isBounded γ (hfb_i i)).hasSum
    have hcomm : ∑' x : ℕ × γ.pts, uncurry g x =
        ∑' p : γ.pts, (⋃ i, f i).indicator (fun _ ↦ p.1.1.val) p.1.2 := by
      have hpe : (∑' x : ℕ × γ.pts, uncurry g x) =
          ∑' x : γ.pts × ℕ, uncurry (fun p i ↦ g i p) x := by
        calc (∑' x : ℕ × γ.pts, uncurry g x)
            = ∑' x : ℕ × γ.pts, uncurry (fun p i ↦ g i p) (Equiv.prodComm ℕ γ.pts x) :=
              tsum_congr fun ⟨i, p⟩ ↦ rfl
          _ = ∑' x : γ.pts × ℕ, uncurry (fun p i ↦ g i p) x :=
              (Equiv.prodComm ℕ γ.pts).tsum_eq (uncurry fun p i ↦ g i p)
      rw [hpe, hprod'.tsum_prod' fun p ↦ (hrow p).1.summable]
      exact tsum_congr fun p ↦ (hrow p).1.tsum_eq
    rwa [hcomm] at hsum

/-- Explicit formula for `reflect γ` on bounded Borel sets. -/
theorem reflect_apply_of_isBounded (γ : PlatoSpace d) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hsb : IsBounded s) (hsm : MeasurableSet s) :
    reflect γ s = ∑' p : γ.pts, s.indicator (fun _ ↦ p.1.1.val) p.1.2 := by
  classical exact ite_eq_left ⟨hsb, hsm⟩

/-- On singletons `{x}`, `reflect γ {x}` recovers the velocity `γ.velAt x`. -/
@[simp] theorem reflect_apply_singleton (γ : PlatoSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    reflect γ {x} = γ.velAt x := by
  rw [reflect_apply_of_isBounded γ isBounded_singleton (MeasurableSet.singleton x)]
  by_cases hx : x ∈ γ.spatialSupport
  · let p₀ : γ.pts := ⟨(γ.velAtPunctured hx, x), γ.velAtPunctured_mem hx⟩
    rw [tsum_eq_single p₀]
    · simpa [p₀] using (γ.velAt_eq_of_mem (γ.velAtPunctured_mem hx)).symm
    · intro p hp
      have hne : p.1.2 ≠ x := fun hpx ↦ hp <| Subtype.ext <| Prod.ext
        (isPinpointed_iff.mp γ.isPinpointed (γ.pts_def ▸ p.2)
          (γ.pts_def ▸ γ.velAtPunctured_mem hx) hpx) hpx
      simp [hne]
  · rw [γ.velAt_eq_zero_of_notMem hx]
    have h0 : ∀ p : γ.pts, ({x} : Set _).indicator (fun _ ↦ p.1.1.val) p.1.2 = 0 := fun p ↦ by
      have hne : p.1.2 ≠ x := fun hpx ↦ hx (PlatoSpace.mem_spatialSupport.mpr ⟨p.1.1, hpx ▸ p.2⟩)
      simp [hne]
    simp [h0]

/-- The reflection mapping `ℛ : Π(ℝ^d_0 × ℝ^d) → ℳ(ℝ^d, ℝ^d)` is injective. -/
theorem reflect_injective : Injective (reflect (d := d)) := by
  intro γ₁ γ₂ h
  refine PlatoSpace.ext_pts (Set.ext fun ⟨v, x⟩ ↦ ?_)
  have hvx : γ₁.velAt x = γ₂.velAt x := by
    rw [← reflect_apply_singleton, ← reflect_apply_singleton, h]
  have hmem : ∀ γ : PlatoSpace d, (v, x) ∈ γ.pts ↔ γ.velAt x = v.val := fun γ ↦
    ⟨fun hp ↦ γ.velAt_eq_of_mem hp, fun hv ↦ by
      have hx : x ∈ γ.spatialSupport := γ.velAt_ne_zero_iff.mp (hv.symm ▸ v.ne_zero)
      have hp := γ.velAtPunctured_mem hx
      rwa [PuncturedEuclidean.ext ((γ.velAt_eq_of_mem hp).symm.trans hv)] at hp⟩
  rw [hmem γ₁, hmem γ₂, hvx]

/-- Summability of `p ↦ φ(x) ⟨h, v⟩` over a Plato configuration `γ`. -/
theorem summable_pairTest_reflect (γ : PlatoSpace d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Summable (fun p : γ.pts ↦ φ p.1.2 * inner ℝ h p.1.1.val) := by
  refine Summable.of_norm_bounded ((summable_indicator_norm_of_isBounded γ
    φ.hasCompactSupport.isBounded).mul_left (‖φ.toBoundedContinuousFunction‖ * ‖h‖)) fun p ↦ ?_
  by_cases hp : p.1.2 ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  · simp only [hp, indicator_of_mem, Real.norm_eq_abs, abs_mul]
    calc |φ p.1.2| * |inner ℝ h p.1.1.val|
        ≤ ‖φ.toBoundedContinuousFunction‖ * (‖h‖ * ‖p.1.1.val‖) :=
          mul_le_mul (abs_cc_le_norm φ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (norm_nonneg _)
      _ = ‖φ.toBoundedContinuousFunction‖ * ‖h‖ * ‖p.1.1.val‖ := by ring
  · simp [hp, image_eq_zero_of_notMem_tsupport hp]

/-- Explicit pairing formula `⟨h ⊗ φ, ℛ γ⟩ = ∑_{(v, x) ∈ γ} φ(x) ⟨h, v⟩`. -/
theorem pairTest_reflect (γ : PlatoSpace d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (reflect γ).pairTest h φ = ∑' p : γ.pts, φ p.1.2 * inner ℝ h p.1.1.val := by
  have : Countable γ.pts := γ.countable_pts.to_subtype
  let Λ := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hΛb : IsBounded Λ := φ.hasCompactSupport.isBounded
  have hΛm : MeasurableSet Λ := (isClosed_tsupport φ).measurableSet
  let cP : γ.pts → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (max (Λ.indicator (fun _ ↦ inner ℝ h p.1.1.val) p.1.2) 0)
  let cN : γ.pts → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (max (-(Λ.indicator (fun _ ↦ inner ℝ h p.1.1.val) p.1.2)) 0)
  let μP : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sum fun p : γ.pts ↦ cP p • .dirac p.1.2
  let μN : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sum fun p : γ.pts ↦ cN p • .dirac p.1.2
  have hfin_aux : ∀ (s : ℝ), |s| = 1 →
      (∑' p : γ.pts, ENNReal.ofReal (max (s * Λ.indicator (fun _ ↦ inner ℝ h p.1.1.val) p.1.2) 0))
        < ⊤ := fun s hs ↦
    tsum_ofReal_le_vel_lt_top γ hΛb (norm_nonneg h)
      (fun p : PhaseSpace d ↦ s * Λ.indicator (fun _ ↦ inner ℝ h p.1.val) p.2) fun p ↦ by
      by_cases hp : p.1.2 ∈ Λ
      · simp only [hp, indicator_of_mem]
        calc s * inner ℝ h p.1.1.val ≤ |s * inner ℝ h p.1.1.val| := le_abs_self _
          _ = |inner ℝ h p.1.1.val| := by rw [abs_mul, hs, one_mul]
          _ ≤ ‖h‖ * ‖p.1.1.val‖ := abs_real_inner_le_norm _ _
      · simp [hp]
  have hfinP : IsFiniteMeasure μP :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; simpa [cP] using hfin_aux 1 (by norm_num)⟩
  have hfinN : IsFiniteMeasure μN :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]; simpa [cN] using hfin_aux (-1) (by norm_num)⟩
  have hs_eq : (reflect γ).toSignedMeasureOn h hΛb hΛm =
      μP.toSignedMeasure - μN.toSignedMeasure := by
    ext A hA
    rw [(reflect γ).toSignedMeasureOn_apply h hΛb hΛm hA,
      reflect_apply_of_isBounded γ (hΛb.subset inter_subset_right) (hA.inter hΛm),
      Measure.toSignedMeasure_sub_apply hA, Measure.real, Measure.real,
      Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    have hPne : (∑' p : γ.pts, (cP p • Measure.dirac p.1.2) A) ≠ ⊤ := by
      have := measure_ne_top μP A; rwa [Measure.sum_apply _ hA] at this
    have hNne : (∑' p : γ.pts, (cN p • Measure.dirac p.1.2) A) ≠ ⊤ := by
      have := measure_ne_top μN A; rwa [Measure.sum_apply _ hA] at this
    rw [ENNReal.tsum_toReal_eq (fun p ↦ ne_top_of_le_ne_top hPne (le_tsum _ p)),
      ENNReal.tsum_toReal_eq (fun p ↦ ne_top_of_le_ne_top hNne (le_tsum _ p)),
      ← Summable.tsum_sub (ENNReal.summable_toReal hPne) (ENNReal.summable_toReal hNne)]
    change (innerSL ℝ h) _ = _
    rw [(innerSL ℝ h).map_tsum
      (summable_indicator_vel_of_isBounded γ (hΛb.subset inter_subset_right))]
    refine tsum_congr fun p ↦ ?_
    simp only [innerSL_apply_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    by_cases hpA : p.1.2 ∈ A <;> by_cases hpΛ : p.1.2 ∈ Λ
    · simp only [hpA, hpΛ, mem_inter_iff, and_self, indicator_of_mem, Pi.one_apply, mul_one, cP,
        cN, ENNReal.toReal_ofReal (le_max_right _ _)]
      exact (max_sub_max_neg _).symm
    · simp [hpA, hpΛ, cP, cN]
    · simp [hpA, hpΛ]
    · simp [hpA, hpΛ]
  rw [LocalVectorMeasure.pairTest_eq_sub_integral (reflect γ) h φ hΛb hΛm Subset.rfl hs_eq,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hsum_aux : ∀ (s : ℝ), |s| = 1 →
      Summable fun p : γ.pts ↦
        (ENNReal.ofReal (max (s * Λ.indicator (fun _ ↦ inner ℝ h p.1.1.val) p.1.2) 0)).toReal •
          φ p.1.2 := fun s hs ↦
    Summable.of_norm_bounded ((summable_indicator_norm_of_isBounded γ hΛb).mul_left
      (‖φ.toBoundedContinuousFunction‖ * ‖h‖)) fun p ↦ by
      by_cases hp : p.1.2 ∈ Λ
      · simp only [hp, indicator_of_mem, ENNReal.toReal_ofReal (le_max_right _ (0 : ℝ)),
          smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ (0 : ℝ))]
        have h2 : max (s * inner ℝ h p.1.1.val) 0 ≤ ‖h‖ * ‖p.1.1.val‖ :=
          max_le ((le_abs_self _).trans
            (by rw [abs_mul, hs, one_mul]; exact abs_real_inner_le_norm _ _)) (by positivity)
        calc max (s * inner ℝ h p.1.1.val) 0 * |φ p.1.2|
            ≤ (‖h‖ * ‖p.1.1.val‖) * ‖φ.toBoundedContinuousFunction‖ :=
              mul_le_mul h2 (abs_cc_le_norm φ _) (abs_nonneg _) (by positivity)
          _ = ‖φ.toBoundedContinuousFunction‖ * ‖h‖ * ‖p.1.1.val‖ := by ring
      · simp [hp]
  have hsumP : Summable fun p : γ.pts ↦ (cP p).toReal • φ p.1.2 := by
    simpa [cP] using hsum_aux 1 (by norm_num)
  have hsumN : Summable fun p : γ.pts ↦ (cN p).toReal • φ p.1.2 := by
    simpa [cN] using hsum_aux (-1) (by norm_num)
  rw [← hsumP.tsum_sub hsumN]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p.1.2 ∈ Λ
  · simp only [cP, cN, hp, indicator_of_mem, ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
    rw [← sub_mul, max_sub_max_neg, mul_comm]
  · simp [cP, cN, hp, image_eq_zero_of_notMem_tsupport hp]

/-- The reflection mapping `ℛ : Π(ℝ^d_0 × ℝ^d) → ℳ(ℝ^d, ℝ^d)` is Borel measurable. -/
@[fun_prop] theorem measurable_reflect : Measurable (reflect (d := d)) := by
  rw [measurable_iff_comap_le, LocalVectorMeasure.borel_localVectorMeasure_eq_iSup_comap,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun h ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun φ ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  let f : PhaseSpace d → ℝ := fun p ↦ φ p.2 * inner ℝ h p.1.val
  have hf_cont : Continuous f :=
    (φ.continuous.comp continuous_snd).mul
      (continuous_const.inner (PuncturedEuclidean.continuous_val.comp continuous_fst))
  let fP : PhaseSpace d → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (f p) 0)
  let fN : PhaseSpace d → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (-f p) 0)
  have hfP_m : Measurable fP :=
    ENNReal.measurable_ofReal.comp (hf_cont.measurable.max measurable_const)
  have hfN_m : Measurable fN :=
    ENNReal.measurable_ofReal.comp (hf_cont.neg.measurable.max measurable_const)
  have heq : (fun γ : PlatoSpace d ↦ (reflect γ).pairTest h φ) =
      fun γ ↦ (∫⁻ p, fP p ∂γ.toConfig.toMeasure).toReal -
        (∫⁻ p, fN p ∂γ.toConfig.toMeasure).toReal := by
    ext γ
    rw [pairTest_reflect, γ.toConfig.lintegral_toMeasure hfP_m,
      γ.toConfig.lintegral_toMeasure hfN_m, ← tsum_pts_eq_toConfig γ fP,
      ← tsum_pts_eq_toConfig γ fN]
    have hlt_aux : ∀ (s : ℝ), |s| = 1 →
        (∑' p : γ.pts, ENNReal.ofReal (max (s * f p.1) 0)) < ⊤ := fun s hs ↦
      tsum_ofReal_le_vel_lt_top γ φ.hasCompactSupport.isBounded
        (by positivity : 0 ≤ ‖φ.toBoundedContinuousFunction‖ * ‖h‖) (fun p ↦ s * f p) fun p ↦ by
        by_cases hp : p.1.2 ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        · simp only [hp, indicator_of_mem, f]
          calc s * (φ p.1.2 * inner ℝ h p.1.1.val)
              ≤ |s * (φ p.1.2 * inner ℝ h p.1.1.val)| := le_abs_self _
            _ = |φ p.1.2| * |inner ℝ h p.1.1.val| := by rw [abs_mul, hs, one_mul, abs_mul]
            _ ≤ ‖φ.toBoundedContinuousFunction‖ * (‖h‖ * ‖p.1.1.val‖) :=
              mul_le_mul (abs_cc_le_norm φ _) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) (norm_nonneg _)
            _ = _ := by ring
        · simp [hp, f, image_eq_zero_of_notMem_tsupport hp]
    have hP_lt : (∑' p : γ.pts, fP p.1) < ⊤ := by simpa [fP] using hlt_aux 1 (by norm_num)
    have hN_lt : (∑' p : γ.pts, fN p.1) < ⊤ := by simpa [fN] using hlt_aux (-1) (by norm_num)
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
      ← Summable.tsum_sub (ENNReal.summable_toReal hP_lt.ne) (ENNReal.summable_toReal hN_lt.ne)]
    refine tsum_congr fun p ↦ ?_
    simp only [fP, fN, ENNReal.toReal_ofReal (le_max_right _ _)]
    exact (max_sub_max_neg (f p.1)).symm
  change Measurable (fun γ : PlatoSpace d ↦ (reflect γ).pairTest h φ)
  rw [heq]
  exact (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hfP_m).comp
    (PointConfig.measurable_toMeasure.comp PlatoSpace.measurable_toConfig))).sub
    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hfN_m).comp
      (PointConfig.measurable_toMeasure.comp PlatoSpace.measurable_toConfig)))

/-- By Kuratowski's theorem, the reflection mapping `ℛ` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_reflect : MeasurableEmbedding (reflect (d := d)) :=
  measurable_reflect.measurableEmbedding reflect_injective

/-- The cone `𝕂(ℝ^d) = range ℛ` is a Borel subset of `ℳ(ℝ^d, ℝ^d)`. -/
theorem measurableSet_range_reflect : MeasurableSet (range (reflect (d := d))) :=
  measurableEmbedding_reflect.measurableSet_range

end Reflection

/-! ### 2. The cone `𝕂(ℝ^d)` of discrete vector-valued Radon measures & Theorem 2.2 -/

section DiscreteRadonCone

/-- The cone `𝕂(ℝ^d) = ℛ(Π(ℝ^d_0 × ℝ^d)) ⊂ ℳ(ℝ^d, ℝ^d)` of discrete vector-valued Radon
measures. -/
@[ext] structure DiscreteRadonCone (d : ℕ) where
  /-- Underlying vector-valued Radon measure in `ℳ(ℝ^d, ℝ^d)`. -/
  toMeasure : LocalVectorMeasure d
  /-- Membership witness in the image of the reflection mapping `ℛ`. -/
  mem_range : toMeasure ∈ range (reflect (d := d))

namespace DiscreteRadonCone

variable {d : ℕ}

/-- Coercion from `DiscreteRadonCone d` to `LocalVectorMeasure d` is injective. -/
theorem toMeasure_injective : Injective (DiscreteRadonCone.toMeasure (d := d)) :=
  fun _ _ h ↦ DiscreteRadonCone.ext h
/-- The range of `DiscreteRadonCone.toMeasure` is `range reflect`. -/
@[simp] theorem range_toMeasure :
    range (DiscreteRadonCone.toMeasure (d := d)) = range (reflect (d := d)) :=
  Set.ext fun μ ↦ ⟨fun ⟨η, hη⟩ ↦ hη ▸ η.mem_range, fun hμ ↦ ⟨⟨μ, hμ⟩, rfl⟩⟩

/-- The vague subspace topology on `DiscreteRadonCone d`, induced by `toMeasure`. -/
instance instTopologicalSpace : TopologicalSpace (DiscreteRadonCone d) :=
  TopologicalSpace.induced toMeasure inferInstance
/-- `DiscreteRadonCone.toMeasure` is a topological embedding. -/
theorem isEmbedding_toMeasure : IsEmbedding (DiscreteRadonCone.toMeasure (d := d)) :=
  ⟨⟨rfl⟩, toMeasure_injective⟩
/-- `DiscreteRadonCone d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (DiscreteRadonCone d) := isEmbedding_toMeasure.t2Space
/-- Borel measurable space on `DiscreteRadonCone d`. -/
instance instMeasurableSpace : MeasurableSpace (DiscreteRadonCone d) :=
  borel (DiscreteRadonCone d)
/-- `DiscreteRadonCone d` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace (DiscreteRadonCone d) := ⟨rfl⟩

/-- The vague Borel σ-algebra on `DiscreteRadonCone d` equals the subspace σ-algebra pulled back
along `toMeasure`. -/
theorem borel_eq_comap_toMeasure :
    (instMeasurableSpace (d := d)) =
      MeasurableSpace.comap (DiscreteRadonCone.toMeasure (d := d)) inferInstance := by
  change @borel (DiscreteRadonCone d) (TopologicalSpace.induced toMeasure inferInstance) = _
  rw [borel_comap]; rfl

/-- `DiscreteRadonCone.toMeasure` is measurable. -/
@[fun_prop] theorem measurable_toMeasure : Measurable (DiscreteRadonCone.toMeasure (d := d)) := by
  rw [measurable_iff_comap_le, borel_eq_comap_toMeasure]

/-- `DiscreteRadonCone.toMeasure` is a measurable embedding into `LocalVectorMeasure d`. -/
theorem measurableEmbedding_toMeasure :
    MeasurableEmbedding (DiscreteRadonCone.toMeasure (d := d)) where
  injective := toMeasure_injective
  measurable := measurable_toMeasure
  measurableSet_image' s hs := by
    rw [borel_eq_comap_toMeasure] at hs; obtain ⟨t, ht, rfl⟩ := hs
    rw [image_preimage_eq_inter_range, range_toMeasure]; exact ht.inter measurableSet_range_reflect

end DiscreteRadonCone

variable {d : ℕ}

/-- The reflection mapping corestricted to the cone `𝕂(ℝ^d)`. -/
def reflectToCone (γ : PlatoSpace d) : DiscreteRadonCone d := ⟨reflect γ, ⟨γ, rfl⟩⟩
/-- Underlying measure of `reflectToCone γ` is `reflect γ`. -/
@[simp] theorem toMeasure_reflectToCone (γ : PlatoSpace d) :
    (reflectToCone γ).toMeasure = reflect γ := (rfl)
/-- `reflectToCone` is injective. -/
theorem reflectToCone_injective : Injective (reflectToCone (d := d)) := fun _ _ h ↦
  reflect_injective (congrArg DiscreteRadonCone.toMeasure h)
/-- `reflectToCone` is surjective. -/
theorem reflectToCone_surjective : Surjective (reflectToCone (d := d)) := fun η ↦
  let ⟨γ, hγ⟩ := η.mem_range; ⟨γ, DiscreteRadonCone.ext hγ⟩
/-- `reflectToCone` is a bijection between `PlatoSpace d` and `DiscreteRadonCone d`. -/
theorem reflectToCone_bijective : Bijective (reflectToCone (d := d)) :=
  ⟨reflectToCone_injective, reflectToCone_surjective⟩

/-- Equivalence `Π(ℝ^d_0 × ℝ^d) ≃ 𝕂(ℝ^d)` induced by the reflection mapping `ℛ`. -/
def reflectEquiv : PlatoSpace d ≃ DiscreteRadonCone d :=
  Equiv.ofBijective reflectToCone reflectToCone_bijective
@[simp] theorem reflectEquiv_apply (γ : PlatoSpace d) : reflectEquiv γ = reflectToCone γ := (rfl)
@[simp] theorem reflectEquiv_symm_reflectToCone (γ : PlatoSpace d) :
    reflectEquiv.symm (reflectToCone γ) = γ := reflectEquiv.symm_apply_apply γ
@[simp] theorem reflectToCone_reflectEquiv_symm (η : DiscreteRadonCone d) :
    reflectToCone (reflectEquiv.symm η) = η := reflectEquiv.apply_symm_apply η

/-- `reflectToCone` is Borel measurable. -/
@[fun_prop] theorem measurable_reflectToCone : Measurable (reflectToCone (d := d)) := by
  rw [measurable_iff_comap_le, DiscreteRadonCone.borel_eq_comap_toMeasure,
    MeasurableSpace.comap_comp]
  exact measurable_reflect.comap_le

/-- The inverse reflection map `ℛ⁻¹ : 𝕂(ℝ^d) → Π(ℝ^d_0 × ℝ^d)` is Borel measurable. -/
@[fun_prop] theorem measurable_reflectEquiv_symm : Measurable (reflectEquiv (d := d)).symm := by
  intro s hs
  have hpre : reflectEquiv.symm ⁻¹' s = DiscreteRadonCone.toMeasure ⁻¹' (reflect '' s) := by
    ext η; simp only [mem_preimage, mem_image]
    refine ⟨fun h ↦ ⟨reflectEquiv.symm η, h, ?_⟩, fun ⟨γ, hγ, hmeas⟩ ↦ ?_⟩
    · rw [← toMeasure_reflectToCone, reflectToCone_reflectEquiv_symm]
    · have hη : reflectToCone γ = η := DiscreteRadonCone.ext hmeas
      simpa [← hη] using hγ
  rw [hpre]
  exact DiscreteRadonCone.measurable_toMeasure
    (measurableEmbedding_reflect.measurableSet_image.mpr hs)

/-- Borel isomorphism `Π(ℝ^d_0 × ℝ^d) ≃ᵐ 𝕂(ℝ^d)` induced by the reflection mapping `ℛ`. -/
def reflectMeasurableEquiv : PlatoSpace d ≃ᵐ DiscreteRadonCone d where
  toEquiv := reflectEquiv
  measurable_toFun := measurable_reflectToCone
  measurable_invFun := measurable_reflectEquiv_symm

/-- `DiscreteRadonCone d` is a `StandardBorelSpace`. -/
instance DiscreteRadonCone.instStandardBorelSpace : StandardBorelSpace (DiscreteRadonCone d) := by
  obtain ⟨τ, hB, hP⟩ := (inferInstance : StandardBorelSpace (PlatoSpace d)).polish
  let e := reflectMeasurableEquiv (d := d)
  let τk : TopologicalSpace (DiscreteRadonCone d) := TopologicalSpace.induced e.symm τ
  exact ⟨⟨τk,
    @MeasurableEmbedding.borelSpace _ _ _ τk _ τ hB e.symm e.symm.measurableEmbedding ⟨rfl⟩,
    @Equiv.polishSpace_induced _ _ τ hP e.symm.toEquiv⟩⟩

/-- **Theorem 2.2** (`arXiv:2212.11902v1`, lines 419–428): the Borel σ-algebra `ℬ(𝕂(ℝ^d))`
coincides with the image of `ℬ(Π(ℝ^d_0 × ℝ^d))` under `ℛ`, equivalently the images under `ℛ` of
intersections `A ∩ Π(ℝ^d_0 × ℝ^d)` for Borel sets `A ∈ ℬ(Γ(ℝ^d_0 × ℝ^d))`. -/
theorem borel_discreteRadonCone_eq_image_plato (d : ℕ) (B : Set (DiscreteRadonCone d)) :
    MeasurableSet B ↔
      ∃ A : Set (ConfigSpace d), MeasurableSet A ∧
        B = reflectToCone '' {γ : PlatoSpace d | γ.toConfig ∈ A} := by
  constructor
  · intro hB
    have hpre : MeasurableSet (reflectToCone ⁻¹' B) := measurable_reflectToCone hB
    rw [PlatoSpace.borel_eq_comap_toConfig] at hpre; obtain ⟨A, hA, hAeq⟩ := hpre
    exact ⟨A, hA, by rw [show {γ : PlatoSpace d | γ.toConfig ∈ A} = reflectToCone ⁻¹' B from hAeq,
      image_preimage_eq B reflectToCone_surjective]⟩
  · rintro ⟨A, hA, rfl⟩
    have himg : reflectToCone '' {γ : PlatoSpace d | γ.toConfig ∈ A} =
        reflectEquiv.symm ⁻¹' {γ : PlatoSpace d | γ.toConfig ∈ A} := by
      ext η; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨γ, hγ, hη⟩ ↦ by rwa [← hη, reflectEquiv_symm_reflectToCone],
        fun hη ↦ ⟨reflectEquiv.symm η, hη, reflectToCone_reflectEquiv_symm η⟩⟩
    rw [himg]; exact measurable_reflectEquiv_symm (PlatoSpace.measurable_toConfig hA)

namespace DiscreteRadonCone

/-- Spatial support `τ(η) = {x ∈ ℝ^d | η({x}) ≠ 0}` of a discrete vector-valued Radon measure. -/
def support (η : DiscreteRadonCone d) : Set (EuclideanSpace ℝ (Fin d)) := {x | η.toMeasure {x} ≠ 0}
/-- Defining equation for `DiscreteRadonCone.support`. -/
theorem support_def (η : DiscreteRadonCone d) : η.support = {x | η.toMeasure {x} ≠ 0} := (rfl)

/-- Velocity vector `v_x = η({x}) ∈ ℝ^d` of `η ∈ 𝕂(ℝ^d)` at position `x`. -/
def velAt (η : DiscreteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  η.toMeasure {x}
/-- Defining equation for `DiscreteRadonCone.velAt`. -/
theorem velAt_def (η : DiscreteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    η.velAt x = η.toMeasure {x} := (rfl)
/-- `η.velAt x` agrees with `(reflectEquiv.symm η).velAt x`. -/
theorem velAt_eq (η : DiscreteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    η.velAt x = (reflectEquiv.symm η).velAt x := by
  have h : η.toMeasure = reflect (reflectEquiv.symm η) := by
    rw [← toMeasure_reflectToCone, reflectToCone_reflectEquiv_symm]
  rw [velAt_def, h, reflect_apply_singleton]
/-- `(reflectToCone γ).velAt x = γ.velAt x`. -/
@[simp] theorem velAt_reflectToCone (γ : PlatoSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    (reflectToCone γ).velAt x = γ.velAt x := by rw [velAt_eq, reflectEquiv_symm_reflectToCone]
/-- `η.support` coincides with `(reflectEquiv.symm η).spatialSupport`. -/
theorem support_eq_spatialSupport (η : DiscreteRadonCone d) :
    η.support = (reflectEquiv.symm η).spatialSupport := by
  ext x; rw [support_def, mem_ofPred_eq, ← velAt_def, velAt_eq, PlatoSpace.velAt_ne_zero_iff]
/-- `(reflectToCone γ).support = γ.spatialSupport`. -/
@[simp] theorem support_reflectToCone (γ : PlatoSpace d) :
    (reflectToCone γ).support = γ.spatialSupport := by
  rw [support_eq_spatialSupport, reflectEquiv_symm_reflectToCone]
/-- `η.velAt x ≠ 0 ↔ x ∈ η.support`. -/
theorem velAt_ne_zero_iff (η : DiscreteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    η.velAt x ≠ 0 ↔ x ∈ η.support := Iff.rfl

/-- Punctured velocity `v_x ∈ ℝ^d_0` at a point `x ∈ τ(η)`. -/
def velAtPunctured (η : DiscreteRadonCone d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ η.support) : PuncturedEuclidean d := ⟨η.velAt x, hx⟩

/-- Linear test pairing `L_{h, φ}(η) = ⟨h ⊗ φ, η⟩` on `𝕂(ℝ^d)`. -/
def pairTest (η : DiscreteRadonCone d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ := η.toMeasure.pairTest h φ
/-- Pairing formula on `reflectToCone γ`. -/
@[simp] theorem pairTest_reflectToCone (γ : PlatoSpace d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (reflectToCone γ).pairTest h φ = ∑' p : γ.pts, φ p.1.2 * inner ℝ h p.1.1.val :=
  pairTest_reflect γ h φ

/-- Pairing formula `L_{h, φ}(η) = ∑_{x ∈ τ(η)} φ(x) ⟨h, v_x⟩` over `τ(η)`. -/
theorem pairTest_eq_tsum_support (η : DiscreteRadonCone d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    η.pairTest h φ = ∑' x : η.support, φ x.1 * inner ℝ h (η.velAt x.1) := by
  let γ := reflectEquiv.symm η
  have hη : reflectToCone γ = η := reflectToCone_reflectEquiv_symm η
  rw [← hη, pairTest_reflectToCone]
  let e : γ.pts ≃ (reflectToCone γ).support :=
    { toFun := fun p ↦ ⟨p.1.2, by rw [support_reflectToCone]; exact
        PlatoSpace.mem_spatialSupport.mpr ⟨p.1.1, p.2⟩⟩
      invFun := fun x ↦ ⟨(γ.velAtPunctured (by simpa using x.2), x.1),
        γ.velAtPunctured_mem (by simpa using x.2)⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext
        (isPinpointed_iff.mp γ.isPinpointed (γ.pts_def ▸ γ.velAtPunctured_mem _)
          (γ.pts_def ▸ p.2) rfl) rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hv : (reflectToCone γ).velAt p.1.2 = p.1.1.val := by
    rw [velAt_reflectToCone, γ.velAt_eq_of_mem p.2]
  simp [e, hv]

/-- Continuity of `η ↦ η.pairTest h φ` on `DiscreteRadonCone d`. -/
@[fun_prop] theorem continuous_pairTest (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun η : DiscreteRadonCone d ↦ η.pairTest h φ) :=
  (LocalVectorMeasure.continuous_pairTest h φ).comp isEmbedding_toMeasure.continuous
/-- Measurability of `η ↦ η.pairTest h φ` on `DiscreteRadonCone d`. -/
@[fun_prop] theorem measurable_pairTest (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Measurable (fun η : DiscreteRadonCone d ↦ η.pairTest h φ) :=
  (continuous_pairTest h φ).measurable

/-- The zero discrete vector-valued Radon measure `0 = ℛ(∅) ∈ 𝕂(ℝ^d)`. -/
def zero : DiscreteRadonCone d := reflectToCone PlatoSpace.empty
instance instZero : Zero (DiscreteRadonCone d) := ⟨zero⟩
instance instInhabited : Inhabited (DiscreteRadonCone d) := ⟨0⟩
/-- The underlying `LocalVectorMeasure` of `0 ∈ 𝕂(ℝ^d)` is `0`. -/
@[simp] theorem toMeasure_zero : (0 : DiscreteRadonCone d).toMeasure = 0 := by
  refine LocalVectorMeasure.ext fun s hsb hsm ↦ ?_
  change reflect PlatoSpace.empty s = 0
  rw [reflect_apply_of_isBounded _ hsb hsm]
  have : IsEmpty (PlatoSpace.empty (d := d)).pts := ⟨fun p ↦ by have := p.2; simp at this⟩
  exact tsum_empty
/-- The spatial support of `0 ∈ 𝕂(ℝ^d)` is empty. -/
@[simp] theorem support_zero : (0 : DiscreteRadonCone d).support = ∅ := by
  change (reflectToCone PlatoSpace.empty).support = ∅; simp

/-- Single-atom discrete vector-valued Radon measure `v δ_x = ℛ({(v, x)}) ∈ 𝕂(ℝ^d)`. -/
def single (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d)) : DiscreteRadonCone d :=
  reflectToCone (PlatoSpace.singleton (v, x))
/-- Velocity of `single v x` at `x` is `v.val`. -/
@[simp] theorem velAt_single_self (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d)) :
    (single v x).velAt x = v.val := by
  rw [single, velAt_reflectToCone]; exact PlatoSpace.velAt_eq_of_mem (by simp)
/-- Spatial support of `single v x` is `{x}`. -/
@[simp] theorem support_single (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d)) :
    (single v x).support = {x} := by
  rw [single, support_reflectToCone, PlatoSpace.spatialSupport_def]; simp
/-- Linear pairing against `single v x` evaluates to `φ(x) ⟨h, v⟩`. -/
@[simp] theorem pairTest_single (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (single v x).pairTest h φ = φ x * inner ℝ h v.val := by
  rw [single, pairTest_reflectToCone]
  let p₀ : (PlatoSpace.singleton (v, x)).pts := ⟨(v, x), by simp⟩
  rw [tsum_eq_single p₀]
  intro p hp
  have hmem := p.2
  simp only [PlatoSpace.pts_singleton, mem_singleton_iff] at hmem
  exact False.elim (hp (Subtype.ext hmem))

/-- Phase-space window projection `p_Λ(η) = ℛ(p_Λ(ℛ⁻¹ η))` on `𝕂(ℝ^d)`. -/
def markProj (Λ : Set (PhaseSpace d)) (η : DiscreteRadonCone d) : DiscreteRadonCone d :=
  reflectToCone ((reflectEquiv.symm η).window Λ)
/-- Defining equation for `DiscreteRadonCone.markProj`. -/
theorem markProj_def (Λ : Set (PhaseSpace d)) (η : DiscreteRadonCone d) :
    markProj Λ η = reflectToCone ((reflectEquiv.symm η).window Λ) := (rfl)
/-- `markProj Λ` commutes with `reflectToCone` and `PlatoSpace.window`. -/
@[simp] theorem markProj_reflectToCone (Λ : Set (PhaseSpace d)) (γ : PlatoSpace d) :
    markProj Λ (reflectToCone γ) = reflectToCone (γ.window Λ) := by
  rw [markProj_def, reflectEquiv_symm_reflectToCone]
/-- For every Borel set `Λ ⊆ ℝ^d_0 × ℝ^d`, `markProj Λ` is measurable on `𝕂(ℝ^d)`. -/
@[fun_prop] theorem measurable_markProj {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    Measurable (markProj Λ : DiscreteRadonCone d → DiscreteRadonCone d) :=
  measurable_reflectToCone.comp
    ((PlatoSpace.measurable_window hΛ).comp measurable_reflectEquiv_symm)

/-- Single-atom deletion `η - v δ_x` on `𝕂(ℝ^d)`, pulled through `ℛ`. -/
def erasePt (p : PhaseSpace d) (η : DiscreteRadonCone d) : DiscreteRadonCone d :=
  reflectToCone ((reflectEquiv.symm η).erasePt p)
/-- `erasePt` commutes with `reflectToCone` and `PlatoSpace.erasePt`. -/
@[simp] theorem erasePt_reflectToCone (p : PhaseSpace d) (γ : PlatoSpace d) :
    erasePt p (reflectToCone γ) = reflectToCone (γ.erasePt p) := by
  rw [erasePt, reflectEquiv_symm_reflectToCone]

/-- Single-atom insertion `η + v δ_x` on `𝕂(ℝ^d)` when `x ∉ τ(η)` (or `(v, x)` is already
present), pulled through `ℛ`. -/
def insertPt {p : PhaseSpace d} {η : DiscreteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectEquiv.symm η).pts) : DiscreteRadonCone d :=
  reflectToCone ((reflectEquiv.symm η).insertPt (by simpa [support_eq_spatialSupport] using hp))
/-- `insertPt` commutes with `reflectToCone` and `PlatoSpace.insertPt`. -/
@[simp] theorem insertPt_reflectToCone {p : PhaseSpace d} {γ : PlatoSpace d}
    (hp : p.2 ∉ (reflectToCone γ).support ∨ p ∈ (reflectEquiv.symm (reflectToCone γ)).pts) :
    insertPt hp = reflectToCone (γ.insertPt (p := p) (by simpa using hp)) := by
  apply congrArg reflectToCone; apply PlatoSpace.ext_pts; simp [PlatoSpace.pts_insertPt]

end DiscreteRadonCone

end DiscreteRadonCone

end Papers.arxiv_2212_11902
