module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14708.FrameOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Perturbation of Continuous Relay Fusion Frames

Perturbation stability theorems, hypothesis-sharpness and errata counterexamples, and non-tight
finite- and infinite-dimensional witnesses for continuous relay fusion frames from
`main.tex` (`arXiv:2212.14708v1`).

## Main declarations

* `IsTightContinuousRelayFusionFrame`: existential tight continuous relay fusion frame predicate.
* `isContinuousRelayFusionFrameWithBounds_of_perturbation`: general three-parameter `(C, D, ε)`
  subspace-perturbation theorem for continuous relay fusion frames.
* `isContinuousRelayFusionFrame_of_perturbation`: unconditional existential-bound version for all
  Hilbert spaces `H`.
* `counterexample_thm4_1_upper_bound_A_vs_C`, `counterexample_thm4_1_neg_C`,
  `counterexample_thm4_1_neg_eps`: counterexamples refuting the printed upper bound with `A` in
  place of `C` and showing necessity of `0 ≤ C` and `0 ≤ ε`.
* `isContinuousRelayFusionFrameWithBounds_of_const_perturbation`: uniform-constant `C < A`
  subspace-perturbation theorem with squared bounds `(√A - √C) ^ 2` and `(√B + √C) ^ 2`.
* `counterexample_thm4_2_unsquared_bounds`: counterexample refuting the printed unsquared bounds
  `√C - √A` and `√C + √B`.
* `exists_nontight_relayFusionFrame_finTwo`, `exists_perturbed_nontight_relayFusionFrame_finTwo`,
  `exists_nontight_relayFusionFrame_lp`: concrete non-tight `(1, 4)`-continuous relay fusion frame
  and perturbation witnesses on `EuclideanSpace ℂ (Fin 2)` and `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

From `main.tex` (`arXiv:2212.14708v1`):

* Section 4, Theorem 4.1 (`main.tex:458-481`):
  `isContinuousRelayFusionFrameWithBounds_of_perturbation`,
  `isContinuousRelayFusionFrame_of_perturbation`,
  `counterexample_thm4_1_upper_bound_A_vs_C`, `counterexample_thm4_1_neg_C`,
  `counterexample_thm4_1_neg_eps`.
* Section 4, Theorem 4.2 (`main.tex:482-506`):
  `isContinuousRelayFusionFrameWithBounds_of_const_perturbation`,
  `counterexample_thm4_2_unsquared_bounds`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate
open scoped Papers.arxiv_2212_14708

namespace Papers.arxiv_2212_14708

/-! ### Existential Tightness Predicate and `L²` Perturbation Helpers -/

section TightAndHelpers

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Tight continuous relay fusion frame (existential bound `A > 0`). -/
def IsTightContinuousRelayFusionFrame (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) : Prop :=
  ∃ A, IsTightContinuousRelayFusionFrameWithBound eK W V Λ α μ κ A

theorem isTightContinuousRelayFusionFrame_def (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) :
    IsTightContinuousRelayFusionFrame eK W V Λ α μ κ =
      ∃ A, IsTightContinuousRelayFusionFrameWithBound eK W V Λ α μ κ A := by rfl

@[simp, grind =]
theorem isTightContinuousRelayFusionFrame_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} :
    IsTightContinuousRelayFusionFrame eK W V Λ α μ κ ↔
      ∃ A, IsTightContinuousRelayFusionFrameWithBound eK W V Λ α μ κ A := by rfl

/-- Package a fixed-bound tight continuous relay fusion frame as existentially tight. -/
theorem IsTightContinuousRelayFusionFrameWithBound.isTightContinuousRelayFusionFrame
    {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A : ℝ}
    (h : IsTightContinuousRelayFusionFrameWithBound eK W V Λ α μ κ A) :
    IsTightContinuousRelayFusionFrame eK W V Λ α μ κ := ⟨A, h⟩

end TightAndHelpers

section ScalarL2Triangle

private lemma sqrt_integral_sq_le_add {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u v w : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hw0 : ∀ x, 0 ≤ w x)
    (hle : ∀ x, u x ≤ v x + w x) (hu2 : Integrable (fun x ↦ u x ^ 2) ν)
    (hv2 : Integrable (fun x ↦ v x ^ 2) ν) (hw2 : Integrable (fun x ↦ w x ^ 2) ν) :
    √(∫ x, u x ^ 2 ∂ν) ≤ √(∫ x, v x ^ 2 ∂ν) + √(∫ x, w x ^ 2 ∂ν) := by
  let av := √(∫ x, v x ^ 2 ∂ν)
  let aw := √(∫ x, w x ^ 2 ∂ν)
  have hv_ae : AEStronglyMeasurable v ν := by
    have heq : v = fun x ↦ √(v x ^ 2) := by ext x; exact (Real.sqrt_sq (hv0 x)).symm
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hv2.aestronglyMeasurable
  have hw_ae : AEStronglyMeasurable w ν := by
    have heq : w = fun x ↦ √(w x ^ 2) := by ext x; exact (Real.sqrt_sq (hw0 x)).symm
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hw2.aestronglyMeasurable
  have hvw_int : Integrable (fun x ↦ v x * w x) ν :=
    ((hv2.add hw2).const_mul (1 / 2 : ℝ)).mono' (hv_ae.mul hw_ae) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hv0 x) (hw0 x))]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (v x - w x)])
  have hav_sq : av ^ 2 = ∫ x, v x ^ 2 ∂ν := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have haw_sq : aw ^ 2 = ∫ x, w x ^ 2 ∂ν := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcs : (∫ x, v x * w x ∂ν) ≤ av * aw := by
    by_cases hav0 : av = 0
    · have hv_int0 : ∫ x, v x ^ 2 ∂ν = 0 := by rw [← hav_sq, hav0]; ring
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x ↦ sq_nonneg (v x)) hv2).mp hv_int0
      have hvw0 : (fun x ↦ v x * w x) =ᵐ[ν] fun _ ↦ (0 : ℝ) := hae.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [sq_eq_zero_iff.mp hx, zero_mul]
      rw [integral_congr_ae hvw0, integral_zero, hav0, zero_mul]
    · by_cases haw0 : aw = 0
      · have hw_int0 : ∫ x, w x ^ 2 ∂ν = 0 := by rw [← haw_sq, haw0]; ring
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x ↦ sq_nonneg (w x)) hw2).mp hw_int0
        have hvw0 : (fun x ↦ v x * w x) =ᵐ[ν] fun _ ↦ (0 : ℝ) := hae.mono fun x hx ↦ by
          dsimp only at hx ⊢
          rw [sq_eq_zero_iff.mp hx, mul_zero]
        rw [integral_congr_ae hvw0, integral_zero, haw0, mul_zero]
      · have hav_pos : 0 < av := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hav0)
        have haw_pos : 0 < aw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm haw0)
        have hnonneg : 0 ≤ ∫ x,
            (aw ^ 2 * v x ^ 2 - 2 * (av * aw) * (v x * w x) + av ^ 2 * w x ^ 2) ∂ν :=
          integral_nonneg fun x ↦ show (0 : ℝ) ≤ _ by
            nlinarith [sq_nonneg (aw * v x - av * w x)]
        have hint1 : Integrable (fun x ↦ aw ^ 2 * v x ^ 2 - 2 * (av * aw) * (v x * w x)) ν :=
          (hv2.const_mul (aw ^ 2)).sub (hvw_int.const_mul (2 * (av * aw)))
        have hint2 : Integrable (fun x ↦ av ^ 2 * w x ^ 2) ν := hw2.const_mul (av ^ 2)
        rw [integral_add hint1 hint2,
          integral_sub (hv2.const_mul _) (hvw_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          ← hav_sq, ← haw_sq] at hnonneg
        nlinarith [mul_pos hav_pos haw_pos]
  have hint_vw : Integrable (fun x ↦ v x ^ 2 + 2 * (v x * w x)) ν :=
    hv2.add (hvw_int.const_mul 2)
  have hsum_int : Integrable (fun x ↦ v x ^ 2 + 2 * (v x * w x) + w x ^ 2) ν :=
    hint_vw.add hw2
  have hu_le : ∫ x, u x ^ 2 ∂ν ≤ (av + aw) ^ 2 := by
    calc
      ∫ x, u x ^ 2 ∂ν ≤ ∫ x, (v x ^ 2 + 2 * (v x * w x) + w x ^ 2) ∂ν :=
        integral_mono hu2 hsum_int fun x ↦ by
          dsimp only
          have := pow_le_pow_left₀ (hu0 x) (hle x) 2
          linarith
      _ = av ^ 2 + 2 * (∫ x, v x * w x ∂ν) + aw ^ 2 := by
        rw [integral_add hint_vw hw2,
          integral_add hv2 (hvw_int.const_mul 2), integral_const_mul, ← hav_sq, ← haw_sq]
      _ ≤ (av + aw) ^ 2 := by linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hu_le⟩

end ScalarL2Triangle

/-! ### General Three-Parameter Perturbation Theorem and Counterexamples -/

section GeneralPerturbation

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

private lemma integrable_perturbation_of_diff {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V Z : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}
    (hR₁ : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (hZ : StronglyMeasurableFiberSubspace eK Z) {f : H}
    (hintDiff : Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ)) :
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) := by
  have hΛlift : ∀ x : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 x) :=
    fun x ↦ isMeasurableSection_liftFiberSeq_comp_fst (hR₁.isMeasurableSection_apply x)
  have hW_sm : StronglyMeasurable (fun p : Ω × Ω₁ ↦ (W p.1 : Submodule ℂ H).starProjection f) :=
    (hR₁.stronglyMeasurableSubspace.stronglyMeasurable f).comp_measurable measurable_fst
  have hsZ : IsMeasurableSection (liftFiberSeq eK)
      (fun p : Ω × Ω₁ ↦ (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))) :=
    hZ.isMeasurableSection_starProjection_lift heK
      (isMeasurableSection_liftFiberSeq_apply (Λ := fun w _ ↦ Λ w) hΛlift hW_sm)
  have hgZ_meas : Measurable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) :=
    (hR₁.measurable_weight.pow_const 2).mul
      (((isFundamentalMeasurableSeq_liftFiberSeq heK).measurable_norm hsZ).pow_const 2)
  refine (((hR₁.integrable f).add hintDiff).const_mul 2).mono'
    hgZ_meas.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  let xV := (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
    (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))
  let xZ := (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
    (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))
  have htri : ‖xZ‖ ≤ ‖xV‖ + ‖xV - xZ‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le xV (xV - xZ)
  have hsq : ‖xZ‖ ^ 2 ≤ 2 * (‖xV‖ ^ 2 + ‖xV - xZ‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg xZ) htri 2
    nlinarith [sq_nonneg (‖xV‖ - ‖xV - xZ‖)]
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (α p.1 p.2))
  linarith

/-- General subspace-perturbation stability for continuous relay fusion frames: on nontrivial `H`,
if `R₁` has bounds `(A, B)`, `Z` is jointly measurable with respect to a fundamental measurable
sequence `eK`, and the integrable weighted projection difference satisfies the `(C, D, ε)`
`L²(μ ⊗ₘ κ)` bound with `0 ≤ C`, `0 ≤ ε`, and `max (C + ε / √A) D < 1`, then `(W, Z, Λ, α)`
is a continuous relay fusion frame with bounds `A * ((1 - C - ε / √A) / (1 + D)) ^ 2` and
`B * ((1 + C + ε / √B) / (1 - D)) ^ 2`. -/
theorem isContinuousRelayFusionFrameWithBounds_of_perturbation [Nontrivial H]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V Z : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B C D ε : ℝ}
    (hR₁ : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (hZ : StronglyMeasurableFiberSubspace eK Z)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hmax : max (C + ε / √A) D < 1)
    (hintDiff : ∀ f : H, Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ))
    (hpert : ∀ f : H,
      √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
          (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      C * √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
      D * √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
      ε * ‖f‖) :
    IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ
      (A * ((1 - C - ε / √A) / (1 + D)) ^ 2)
      (B * ((1 + C + ε / √B) / (1 - D)) ^ 2) := by
  have hintZ (f : H) := integrable_perturbation_of_diff heK hR₁ hZ (hintDiff f)
  have hA : 0 < A := hR₁.lower_pos
  have hB : 0 < B := hR₁.upper_pos
  have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsqB : 0 < √B := Real.sqrt_pos.mpr hB
  have hCA_lt : C + ε / √A < 1 := (le_max_left _ _).trans_lt hmax
  have hD_lt : D < 1 := (le_max_right _ _).trans_lt hmax
  have hnum_lo : 0 < 1 - C - ε / √A := by linarith
  have hden_up : 0 < 1 - D := by linarith
  have hnum_up : 0 < 1 + C + ε / √B := by positivity
  let IV (f : H) : ℝ := √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
    ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ))
  let IZ (f : H) : ℝ := √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
    ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ))
  let IW (f : H) : ℝ := √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
    ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
      (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ))
  have htri_lo (f : H) : IV f ≤ IZ f + IW f := by
    let u : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    let v : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    let w : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
      (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    have hu2 : (fun p ↦ u p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [u]; ring
    have hv2 : (fun p ↦ v p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(Z p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [v]; ring
    have hw2 : (fun p ↦ w p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [w]; ring
    have hle := sqrt_integral_sq_le_add (X := Ω × Ω₁) (ν := μ ⊗ₘ κ) (u := u) (v := v) (w := w)
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ by
        dsimp only [u, v, w]; rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hR₁.weight_pos p.1 p.2).le
        have ht := norm_add_le
          ((Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))
        rwa [add_comm _ (_ - _), sub_add_cancel] at ht)
      (by rw [hu2]; exact hR₁.integrable f) (by rw [hv2]; exact hintZ f)
      (by rw [hw2]; exact hintDiff f)
    rwa [hu2, hv2, hw2] at hle
  have htri_up (f : H) : IZ f ≤ IV f + IW f := by
    let u : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    let v : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    let w : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
      (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖
    have hu2 : (fun p ↦ u p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(Z p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [u]; ring
    have hv2 : (fun p ↦ v p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [v]; ring
    have hw2 : (fun p ↦ w p ^ 2) = fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ
        (K p.1)).starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
      ext p; dsimp [w]; ring
    have hle := sqrt_integral_sq_le_add (X := Ω × Ω₁) (ν := μ ⊗ₘ κ) (u := u) (v := v) (w := w)
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ mul_nonneg (hR₁.weight_pos p.1 p.2).le (norm_nonneg _))
      (fun p ↦ by
        dsimp only [u, v, w]; rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hR₁.weight_pos p.1 p.2).le
        simpa only [sub_sub_cancel] using norm_sub_le
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))))
      (by rw [hu2]; exact hintZ f) (by rw [hv2]; exact hR₁.integrable f)
      (by rw [hw2]; exact hintDiff f)
    rwa [hu2, hv2, hw2] at hle
  have hIV_lo (f : H) : √A * ‖f‖ ≤ IV f := by
    have h1 := Real.sqrt_le_sqrt (hR₁.lower_le f)
    rwa [Real.sqrt_mul hA.le, Real.sqrt_sq (norm_nonneg f)] at h1
  have hlin_lo (f : H) : (1 - C - ε / √A) * IV f ≤ (1 + D) * IZ f := by
    have hf_le : ‖f‖ ≤ IV f / √A := (le_div_iff₀ hsqA).mpr (by linarith [hIV_lo f])
    have heps_le : ε * ‖f‖ ≤ (ε / √A) * IV f :=
      (mul_le_mul_of_nonneg_left hf_le hε).trans_eq (by ring)
    linarith [htri_lo f, hpert f, heps_le]
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀
  have hden_lo : 0 < 1 + D :=
    pos_of_mul_pos_left
      (lt_of_lt_of_le (mul_pos hnum_lo (lt_of_lt_of_le (mul_pos hsqA hf₀_pos) (hIV_lo f₀)))
        (hlin_lo f₀))
      (Real.sqrt_nonneg _)
  have hfrac_lo_pos : 0 < (1 - C - ε / √A) / (1 + D) := div_pos hnum_lo hden_lo
  have hIZ_sq (f : H) : IZ f ^ 2 = ∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
      ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlo_bd (f : H) : A * ((1 - C - ε / √A) / (1 + D)) ^ 2 * ‖f‖ ^ 2 ≤ IZ f ^ 2 := by
    have hstep1 : √A * ((1 - C - ε / √A) / (1 + D)) * ‖f‖ ≤
        ((1 - C - ε / √A) / (1 + D)) * IV f := by
      have := mul_le_mul_of_nonneg_left (hIV_lo f) hfrac_lo_pos.le; linarith
    have hstep2 : ((1 - C - ε / √A) / (1 + D)) * IV f ≤ IZ f := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_lo]; linarith [hlin_lo f]
    have hsq := pow_le_pow_left₀ (by positivity) (hstep1.trans hstep2) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le] at hsq
    exact hsq
  have hup_bd (f : H) : IZ f ^ 2 ≤ B * ((1 + C + ε / √B) / (1 - D)) ^ 2 * ‖f‖ ^ 2 := by
    have hIV_up : IV f ≤ √B * ‖f‖ := by
      have h1 := Real.sqrt_le_sqrt (hR₁.le_upper f)
      rwa [Real.sqrt_mul hB.le, Real.sqrt_sq (norm_nonneg f)] at h1
    have hC_IV : (1 + C) * IV f ≤ (1 + C) * (√B * ‖f‖) :=
      mul_le_mul_of_nonneg_left hIV_up (by linarith)
    have heps_eq : ε * ‖f‖ = √B * (ε / √B) * ‖f‖ := by field_simp [hsqB.ne']
    have hlin : (1 - D) * IZ f ≤ √B * (1 + C + ε / √B) * ‖f‖ := by
      linarith [htri_up f, hpert f, hC_IV, heps_eq]
    have hup_sqrt : IZ f ≤ √B * ((1 + C + ε / √B) / (1 - D)) * ‖f‖ := by
      calc IZ f = ((1 - D) * IZ f) / (1 - D) := (mul_div_cancel_left₀ (IZ f) hden_up.ne').symm
        _ ≤ (√B * (1 + C + ε / √B) * ‖f‖) / (1 - D) :=
          div_le_div_of_nonneg_right hlin hden_up.le
        _ = √B * ((1 + C + ε / √B) / (1 - D)) * ‖f‖ := by ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hup_sqrt 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le] at hsq
    exact hsq
  have hA'_pos : 0 < A * ((1 - C - ε / √A) / (1 + D)) ^ 2 := mul_pos hA (pow_pos hfrac_lo_pos 2)
  have hA'_le_B' :
      A * ((1 - C - ε / √A) / (1 + D)) ^ 2 ≤ B * ((1 + C + ε / √B) / (1 - D)) ^ 2 :=
    le_of_mul_le_mul_right ((hlo_bd f₀).trans (hup_bd f₀)) (sq_pos_of_pos hf₀_pos)
  rw [isContinuousRelayFusionFrameWithBounds_iff]
  exact ⟨hR₁.sfinite, hR₁.isSFiniteKernel, hR₁.isMeasurableSection_apply,
    hR₁.stronglyMeasurableSubspace, hZ, hR₁.measurable_weight, hR₁.weight_pos,
    hA'_pos, hA'_le_B', fun f ↦
      ⟨hintZ f, (hlo_bd f).trans_eq (hIZ_sq f), (hIZ_sq f).symm.trans_le (hup_bd f)⟩⟩

/-- Unconditional existential-bound version of
`isContinuousRelayFusionFrameWithBounds_of_perturbation` for every Hilbert space `H`. -/
theorem isContinuousRelayFusionFrame_of_perturbation {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V Z : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B C D ε : ℝ}
    (hR₁ : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (hZ : StronglyMeasurableFiberSubspace eK Z)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hmax : max (C + ε / √A) D < 1)
    (hintDiff : ∀ f : H, Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ))
    (hpert : ∀ f : H,
      √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
          (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      C * √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
      D * √(∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
      ε * ‖f‖) :
    IsContinuousRelayFusionFrame eK W Z Λ α μ κ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · refine isContinuousRelayFusionFrame_iff.mpr
      ⟨1, 1, isContinuousRelayFusionFrameWithBounds_iff.mpr
        ⟨hR₁.sfinite, hR₁.isSFiniteKernel, hR₁.isMeasurableSection_apply,
          hR₁.stronglyMeasurableSubspace, hZ, hR₁.measurable_weight, hR₁.weight_pos, zero_lt_one,
          le_rfl, fun f ↦ by
            rw [Subsingleton.elim f 0]; refine ⟨?_, by simp, by simp⟩
            simp⟩⟩
  · exact isContinuousRelayFusionFrame_iff.mpr
      ⟨_, _, isContinuousRelayFusionFrameWithBounds_of_perturbation heK hR₁ hZ hC hε hmax
        hintDiff hpert⟩


private lemma unitDirac_compProd :
    (Measure.dirac () : Measure Unit) ⊗ₘ Kernel.const Unit (Measure.dirac ()) =
      Measure.dirac ((), ()) := by
  rw [Measure.compProd_const, Measure.dirac_prod_dirac]

private lemma isFundamentalMeasurableSeq_finTwo (X : Type*) [MeasurableSpace X] :
    IsFundamentalMeasurableSeq (fun (n : ℕ) (_ : X) ↦
      if n = 0 then EuclideanSpace.basisFun (Fin 2) ℂ 0
      else EuclideanSpace.basisFun (Fin 2) ℂ 1) := by
  refine ⟨fun _ x ↦ subset_closure ?_, fun m n ↦ measurable_const⟩
  change x ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦
    if n = 0 then EuclideanSpace.basisFun (Fin 2) ℂ 0
    else EuclideanSpace.basisFun (Fin 2) ℂ 1)
  have hx : x = x 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      x 1 • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, by simp⟩))
    (Submodule.smul_mem _ (x 1) (Submodule.subset_span ⟨1, by simp⟩))

/-- Counterexample refuting the printed upper bound `B * ((1 + A + ε / √B) / (1 - D)) ^ 2` when `A`
is written in place of `C`: on `H = ℂ` with fiber `EuclideanSpace ℂ (Fin 2)`, rotated subspaces
`V = ℂ ∙ (3/5, 4/5)` and `Z = ℂ ∙ (0, 1)`, weight `α = 1/4`, frame bounds `A = B = 1/25`, and
parameters `C = 3/4`, `D = 0`, `ε = 0`, all hypotheses hold while the printed upper bound
`676 / 15625` is strictly smaller than the perturbed integral `1 / 16` at `f = 1`. -/
theorem counterexample_thm4_1_upper_bound_A_vs_C :
    ∃ (eK : ℕ → ∀ _ : Unit, EuclideanSpace ℂ (Fin 2))
      (W : Unit → ClosedSubmodule ℂ ℂ)
      (V Z : ∀ _ : Unit, Unit → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (Λ : ∀ _ : Unit, ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α : Unit → Unit → ℝ),
      let μ : Measure Unit := Measure.dirac ()
      let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
      let A : ℝ := 1 / 25
      let B : ℝ := 1 / 25
      let C : ℝ := 3 / 4
      let D : ℝ := 0
      let ε : ℝ := 0
      IsFundamentalMeasurableSeq eK ∧
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ∧
      StronglyMeasurableFiberSubspace eK Z ∧
      0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ ε ∧ max (C + ε / √A) D < 1 ∧
      (∀ f : ℂ,
        √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
        C * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        D * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(Z p.1 p.2 : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        ε * ‖f‖) ∧
      ¬ IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ
          (A * ((1 - C - ε / √A) / (1 + D)) ^ 2)
          (B * ((1 + A + ε / √B) / (1 - D)) ^ 2) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let u : EuclideanSpace ℂ (Fin 2) := (3 / 5 : ℂ) • e₀ + (4 / 5 : ℂ) • e₁
  let eK : ℕ → ∀ _ : Unit, EuclideanSpace ℂ (Fin 2) :=
    fun n _ ↦ if n = 0 then e₀ else e₁
  let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
  let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun _ _ ↦ InnerProductSpace.spanSingletonClosed ℂ u
  let Z : ∀ _ : Unit, Unit → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun _ _ ↦ InnerProductSpace.spanSingletonClosed ℂ e₁
  let Λ : ∀ _ : Unit, ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₁
  let α : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u, e₀, e₁, EuclideanSpace.basisFun_apply]
    norm_num
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.basisFun_apply]
  have hu_inner (f : ℂ) : ⟪u, f • e₁⟫_ℂ = (4 / 5 : ℂ) * f := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, e₀, e₁, EuclideanSpace.basisFun_apply, ← RCLike.star_def]
    norm_num; ring
  have he₁_inner (f : ℂ) : ⟪e₁, f • e₁⟫_ℂ = f := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.basisFun_apply]
  have hPV (f : ℂ) :
      (V () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁) =
        ((4 / 5 : ℂ) * f) • u := by
    change (InnerProductSpace.spanSingletonClosed ℂ u : Submodule ℂ _).starProjection (f • e₁) = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, hu_norm, hu_inner]
    simp
  have hPZ (f : ℂ) :
      (Z () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁) = f • e₁ := by
    change (InnerProductSpace.spanSingletonClosed ℂ e₁ : Submodule ℂ _).starProjection (f • e₁) = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, he₁_norm, he₁_inner]
    simp
  have hPV_norm (f : ℂ) :
      ‖(V () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁)‖ ^ 2 =
        (16 / 25 : ℝ) * ‖f‖ ^ 2 := by
    rw [hPV, norm_smul, mul_pow, hu_norm, mul_one, norm_mul]
    norm_num; ring
  have hPZ_norm (f : ℂ) :
      ‖(Z () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁)‖ ^ 2 =
        ‖f‖ ^ 2 := by
    rw [hPZ, norm_smul, mul_pow, he₁_norm, mul_one]
  have hdiff_norm (f : ℂ) :
      ‖(V () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁) -
        (Z () () : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection (f • e₁)‖ ^ 2 =
        (9 / 25 : ℝ) * ‖f‖ ^ 2 := by
    rw [hPV, hPZ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, e₀, e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      EuclideanSpace.basisFun_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
    norm_num
    have h2 : (4 / 5 * f) * (4 / 5) - f = (-9 / 25 : ℂ) * f := by ring
    rw [h2, norm_mul]
    have h9 : ‖(-9 / 25 : ℂ)‖ = 9 / 25 := by norm_num
    rw [h9]; ring
  have hΛW (f : ℂ) : Λ () ((W () : Submodule ℂ ℂ).starProjection f) = f • e₁ := by
    have hW_top : (W () : Submodule ℂ ℂ).starProjection f = f :=
      DFunLike.congr_fun Submodule.starProjection_top f
    rw [hW_top]; simp [Λ]
  refine ⟨eK, W, V, Z, Λ, α, isFundamentalMeasurableSeq_finTwo Unit, ?_,
    (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ by
      dsimp only [Z, eK]; exact Measurable.of_discrete,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ StronglyMeasurable.of_discrete,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete, fun _ _ ↦ by norm_num, by norm_num, le_rfl, fun f ↦ ?_⟩
    rw [unitDirac_compProd]
    refine ⟨Integrable.of_finite, ?_, ?_⟩ <;>
    · rw [integral_dirac]; dsimp only [α]; rw [hΛW, hPV_norm]; linarith
  · norm_num
  · intro f
    rw [unitDirac_compProd]
    simp_rw [integral_dirac]
    dsimp only [α]
    rw [hΛW, hdiff_norm, hPV_norm]
    have h1 : (1 / 4 : ℝ) ^ 2 * (9 / 25 * ‖f‖ ^ 2) = (3 / 20 * ‖f‖) ^ 2 := by ring
    have h2 : (1 / 4 : ℝ) ^ 2 * (16 / 25 * ‖f‖ ^ 2) = (1 / 5 * ‖f‖) ^ 2 := by ring
    rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    linarith
  · intro hbad
    have hup := hbad.le_upper (1 : ℂ)
    rw [unitDirac_compProd, integral_dirac] at hup
    dsimp only [α] at hup
    rw [hΛW, hPZ_norm, norm_one] at hup
    norm_num at hup

/-- Counterexample showing `0 ≤ C` is necessary in
`isContinuousRelayFusionFrameWithBounds_of_perturbation`: with `C = -2`, `D = 0`, `ε = 2`,
`A = 1`, `B = 4` on `H = ℂ`, all other hypotheses hold while the upper bound
`B * ((1 + C + ε / √B) / (1 - D)) ^ 2 = 0` fails at `f = 1`. -/
theorem counterexample_thm4_1_neg_C :
    let eK : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ 1
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Z : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    let A : ℝ := 1
    let B : ℝ := 4
    let C : ℝ := -2
    let D : ℝ := 0
    let ε : ℝ := 2
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ∧
      0 ≤ D ∧ 0 ≤ ε ∧ max (C + ε / √A) D < 1 ∧
      (∀ f : ℂ,
        √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
        C * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        D * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(Z p.1 p.2 : Submodule ℂ ℂ).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        ε * ‖f‖) ∧
      ¬ IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ
          (A * ((1 - C - ε / √A) / (1 + D)) ^ 2)
          (B * ((1 + C + ε / √B) / (1 - D)) ^ 2) := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ measurable_const,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ stronglyMeasurable_const,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ measurable_const, measurable_const,
      fun _ _ ↦ by norm_num, by norm_num, by norm_num, fun f ↦ ?_⟩
    rw [unitDirac_compProd]
    refine ⟨integrable_dirac (by simp), ?_, ?_⟩
    · rw [integral_dirac]; simp [Submodule.starProjection_top]
    · rw [integral_dirac]; simp [Submodule.starProjection_top]; nlinarith [sq_nonneg ‖f‖]
  · intro f
    rw [unitDirac_compProd]
    simp_rw [integral_dirac]
    simp [Submodule.starProjection_top, Real.sqrt_sq (norm_nonneg f)]
  · intro hbad
    have hup := hbad.le_upper (1 : ℂ)
    rw [unitDirac_compProd, integral_dirac] at hup
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [hsq4, Submodule.starProjection_top] at hup
    norm_num at hup

/-- Counterexample showing `0 ≤ ε` is necessary in
`isContinuousRelayFusionFrameWithBounds_of_perturbation`: with `A = 1/4`, `B = 1`, `C = 2`,
`D = 0`, `ε = -2` on `H = ℂ`, all other hypotheses hold while the lower bound
`A * ((1 - C - ε / √A) / (1 + D)) ^ 2 = 9 / 4` exceeds the integral `1` at `f = 1`. -/
theorem counterexample_thm4_1_neg_eps :
    let eK : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ 1
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Z : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    let A : ℝ := 1 / 4
    let B : ℝ := 1
    let C : ℝ := 2
    let D : ℝ := 0
    let ε : ℝ := -2
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ∧
      0 ≤ C ∧ 0 ≤ D ∧ max (C + ε / √A) D < 1 ∧
      (∀ f : ℂ,
        √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
        C * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        D * √(∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(Z p.1 p.2 : Submodule ℂ ℂ).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) +
        ε * ‖f‖) ∧
      ¬ IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ
          (A * ((1 - C - ε / √A) / (1 + D)) ^ 2)
          (B * ((1 + C + ε / √B) / (1 - D)) ^ 2) := by
  dsimp only
  have hsqA : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by norm_num, by norm_num, by rw [hsqA]; norm_num, ?_, ?_⟩
  · rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ measurable_const,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ stronglyMeasurable_const,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ measurable_const, measurable_const,
      fun _ _ ↦ by norm_num, by norm_num, by norm_num, fun f ↦ ?_⟩
    rw [unitDirac_compProd]
    refine ⟨integrable_dirac (by simp), ?_, ?_⟩
    · rw [integral_dirac]; simp [Submodule.starProjection_top]; nlinarith [sq_nonneg ‖f‖]
    · rw [integral_dirac]; simp [Submodule.starProjection_top]
  · intro f
    rw [unitDirac_compProd]
    simp_rw [integral_dirac]
    simp [Submodule.starProjection_top, Real.sqrt_sq (norm_nonneg f)]
  · intro hbad
    have hlo := hbad.lower_le (1 : ℂ)
    rw [unitDirac_compProd, integral_dirac, hsqA] at hlo
    simp [Submodule.starProjection_top] at hlo
    norm_num at hlo

end GeneralPerturbation

/-! ### Uniform-Constant Perturbation Theorem and Counterexample -/

section ConstPerturbation

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Uniform-constant perturbation stability for continuous relay fusion frames: if `R₁` has bounds
`(A, B)`, `Z` is jointly measurable with respect to a fundamental measurable sequence `eK`,
`0 < C < A`, and the weighted projection-difference integral is integrable and bounded by
`C * ‖f‖ ^ 2` for all `f : H`, then `(W, Z, Λ, α)` is a continuous relay fusion frame with
bounds `(√A - √C) ^ 2` and `(√B + √C) ^ 2`. -/
theorem isContinuousRelayFusionFrameWithBounds_of_const_perturbation
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V Z : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B C : ℝ}
    (hR₁ : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (hZ : StronglyMeasurableFiberSubspace eK Z) (hC₀ : 0 < C) (hCA : C < A)
    (hintDiff : ∀ f : H, Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ))
    (hpert : ∀ f : H, (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)) -
        (Z p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      C * ‖f‖ ^ 2) :
    IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ
      ((√A - √C) ^ 2) ((√B + √C) ^ 2) := by
  have hA : 0 < A := hR₁.lower_pos
  have hB : 0 < B := hR₁.upper_pos
  rcases subsingleton_or_nontrivial H with _ | _
  · have hsub_pos : 0 < √A - √C := sub_pos.mpr (Real.sqrt_lt_sqrt hC₀.le hCA)
    have hle : (√A - √C) ^ 2 ≤ (√B + √C) ^ 2 :=
      pow_le_pow_left₀ hsub_pos.le (by linarith [Real.sqrt_le_sqrt hR₁.le, Real.sqrt_nonneg C]) 2
    exact isContinuousRelayFusionFrameWithBounds_iff.mpr ⟨hR₁.sfinite, hR₁.isSFiniteKernel,
      hR₁.isMeasurableSection_apply, hR₁.stronglyMeasurableSubspace, hZ, hR₁.measurable_weight,
      hR₁.weight_pos, sq_pos_of_pos hsub_pos, hle, fun f ↦ by
        rw [Subsingleton.elim f 0]; refine ⟨?_, by simp, by simp⟩
        simp⟩
  · have hsqC_lt : √C / √A < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr hA)).mpr (Real.sqrt_lt_sqrt hC₀.le hCA)
    have hraw := isContinuousRelayFusionFrameWithBounds_of_perturbation heK hR₁ hZ
      le_rfl (Real.sqrt_pos.mpr hC₀).le
      (max_lt (by simpa using hsqC_lt) zero_lt_one) hintDiff
      (fun f ↦ by
        have h1 := Real.sqrt_le_sqrt (hpert f)
        rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq (norm_nonneg f)] at h1
        simpa using h1)
    have hlo_eq : A * ((1 - 0 - √C / √A) / (1 + 0)) ^ 2 = (√A - √C) ^ 2 := by
      have hsqA_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      have h1 : (1 - 0 - √C / √A) / (1 + 0) = (√A - √C) / √A := by
        field_simp [hsqA_ne]; ring
      rw [h1, div_pow, Real.sq_sqrt hA.le, mul_div_cancel₀ _ hA.ne']
    have hup_eq : B * ((1 + 0 + √C / √B) / (1 - 0)) ^ 2 = (√B + √C) ^ 2 := by
      have hsqB_ne : √B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      have h1 : (1 + 0 + √C / √B) / (1 - 0) = (√B + √C) / √B := by
        field_simp [hsqB_ne]; ring
      rw [h1, div_pow, Real.sq_sqrt hB.le, mul_div_cancel₀ _ hB.ne']
    rwa [hlo_eq, hup_eq] at hraw

/-- Counterexample refuting the printed unsquared bounds `√C - √A` and `√C + √B`: on `H = ℂ`
with `W = ⊤`, `V = Z = ⊤`, `α = 2`, `A = B = 4`, and `C = 1`, all hypotheses hold while
`√C - √A = -1 ≤ 0` and the printed upper bound `(√C + √B) * ‖1‖ ^ 2 = 3 < 4` fails at `f = 1`. -/
theorem counterexample_thm4_2_unsquared_bounds :
    let eK : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ 1
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Z : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 2
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    let A : ℝ := 4
    let B : ℝ := 4
    let C : ℝ := 1
    IsFundamentalMeasurableSeq eK ∧
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ∧
      StronglyMeasurableFiberSubspace eK Z ∧
      0 < C ∧ C < A ∧
      (∀ f : ℂ,
        (∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f)) -
            (Z p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
        C * ‖f‖ ^ 2) ∧
      √C - √A ≤ 0 ∧
      (√C + √B) * ‖(1 : ℂ)‖ ^ 2 <
        (∫ p : Unit × Unit, α p.1 p.2 ^ 2 *
          ‖(Z p.1 p.2 : Submodule ℂ ℂ).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection (1 : ℂ)))‖ ^ 2 ∂(μ ⊗ₘ κ)) ∧
      ¬ IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ (√C - √A) (√C + √B) := by
  dsimp only
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨isFundamentalMeasurableSeq_const_complex Unit, ?_,
    (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ measurable_const,
    by norm_num, by norm_num, ?_, by rw [hsq4]; norm_num, ?_, ?_⟩
  · rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ measurable_const,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ stronglyMeasurable_const,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ measurable_const, measurable_const,
      fun _ _ ↦ by norm_num, by norm_num, le_rfl, fun f ↦ ?_⟩
    rw [unitDirac_compProd]
    refine ⟨Integrable.of_finite, ?_, ?_⟩ <;>
    · rw [integral_dirac]; simp [Submodule.starProjection_top]; norm_num
  · intro f
    rw [unitDirac_compProd, integral_dirac]
    simp [Submodule.starProjection_top]
  · rw [unitDirac_compProd, integral_dirac, hsq4]
    simp [Submodule.starProjection_top]; norm_num
  · intro hbad
    have hpos := hbad.lower_pos
    rw [hsq4] at hpos
    norm_num at hpos

end ConstPerturbation

/-! ### Non-Tight Concrete Relay Fusion Frame and Perturbation Witnesses -/

section NonVacuityWitnesses

private lemma integrable_finTwo_compProd_count (g : Fin 2 × Fin 2 → ℝ) :
    Integrable g ((Measure.count : Measure (Fin 2)) ⊗ₘ
      Kernel.const (Fin 2) (Measure.count : Measure (Fin 2))) := by
  let _ : SFinite (Measure.count : Measure (Fin 2)) := inferInstance
  let _ : IsSFiniteKernel (Kernel.const (Fin 2) (Measure.count : Measure (Fin 2))) := inferInstance
  rw [Measure.integrable_compProd_iff
    (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)]
  exact ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, Integrable.of_finite⟩

private lemma integral_finTwo_compProd_count (g : Fin 2 × Fin 2 → ℝ) :
    (∫ p : Fin 2 × Fin 2, g p
      ∂((Measure.count : Measure (Fin 2)) ⊗ₘ
        Kernel.const (Fin 2) (Measure.count : Measure (Fin 2)))) =
      g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) := by
  let _ : SFinite (Measure.count : Measure (Fin 2)) := inferInstance
  let _ : IsSFiniteKernel (Kernel.const (Fin 2) (Measure.count : Measure (Fin 2))) := inferInstance
  rw [Measure.integral_compProd (integrable_finTwo_compProd_count g)]
  simp_rw [Kernel.const_apply, integral_count, Fin.sum_univ_two]
  ring

/-- Concrete non-tight `(1, 4)`-continuous relay fusion frame on `H = EuclideanSpace ℂ (Fin 2)`
over `Ω = Fin 2` and `Ω₁ = Fin 2` with counting measures, proper `1`-dimensional subspaces
`W i` and `V i j` (`V i 0 ≠ V i 1`), and frame operator `S_R` having distinct eigenvalues `1`
and `4`. -/
theorem exists_nontight_relayFusionFrame_finTwo :
    ∃ (eK : ℕ → ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2))
      (heK : IsFundamentalMeasurableSeq eK)
      (W : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (V : ∀ _ : Fin 2, Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (Λ : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α : Fin 2 → Fin 2 → ℝ)
      (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α
        Measure.count (Kernel.const (Fin 2) Measure.count) 1 4),
      (∀ i, Module.finrank ℂ (W i) = 1) ∧
      (∀ i j, Module.finrank ℂ (V i j) = 1) ∧
      (∀ i, V i 0 ≠ V i 1) ∧
      relayFrameCLM heK hR.toBessel (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
        EuclideanSpace.basisFun (Fin 2) ℂ 0 ∧
      relayFrameCLM heK hR.toBessel (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
        (4 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 1 ∧
      ¬ IsTightContinuousRelayFusionFrame eK W V Λ α
        Measure.count (Kernel.const (Fin 2) Measure.count) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let u₀ : EuclideanSpace ℂ (Fin 2) := (3 / 5 : ℂ) • e₀ + (4 / 5 : ℂ) • e₁
  let u₁ : EuclideanSpace ℂ (Fin 2) := (4 / 5 : ℂ) • e₀ - (3 / 5 : ℂ) • e₁
  let eK : ℕ → ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) :=
    fun n _ ↦ if n = 0 then e₀ else e₁
  have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_finTwo (Fin 2)
  let W : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun i ↦ InnerProductSpace.spanSingletonClosed ℂ (if i = 0 then e₀ else e₁)
  let V : ∀ _ : Fin 2, Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun _ j ↦ InnerProductSpace.spanSingletonClosed ℂ (if j = 0 then u₀ else u₁)
  let Λ : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.id ℂ _
  let α : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀, EuclideanSpace.basisFun_apply]
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁, EuclideanSpace.basisFun_apply]
  have hu₀_norm : ‖u₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₀, e₀, e₁, EuclideanSpace.basisFun_apply]; norm_num
  have hu₁_norm : ‖u₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₁, e₀, e₁, EuclideanSpace.basisFun_apply]; norm_num
  have hW₀ (f : EuclideanSpace ℂ (Fin 2)) :
      (W 0 : Submodule ℂ _).starProjection f = f 0 • e₀ := by
    change (InnerProductSpace.spanSingletonClosed ℂ e₀ : Submodule ℂ _).starProjection f = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, he₀_norm,
      EuclideanSpace.basisFun_inner]
    simp
  have hW₁ (f : EuclideanSpace ℂ (Fin 2)) :
      (W 1 : Submodule ℂ _).starProjection f = f 1 • e₁ := by
    change (InnerProductSpace.spanSingletonClosed ℂ e₁ : Submodule ℂ _).starProjection f = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, he₁_norm,
      EuclideanSpace.basisFun_inner]
    simp
  have hsum_V (x : EuclideanSpace ℂ (Fin 2)) :
      ‖(V 0 0 : Submodule ℂ _).starProjection x‖ ^ 2 +
        ‖(V 0 1 : Submodule ℂ _).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h0 := InnerProductSpace.norm_starProjection_spanSingletonClosed_sq (𝕜 := ℂ) u₀ x
    have h1 := InnerProductSpace.norm_starProjection_spanSingletonClosed_sq (𝕜 := ℂ) u₁ x
    rw [hu₀_norm, one_mul] at h0
    rw [hu₁_norm, one_mul] at h1
    change ‖(InnerProductSpace.spanSingletonClosed ℂ u₀ : Submodule ℂ _).starProjection x‖ ^ 2 +
      ‖(InnerProductSpace.spanSingletonClosed ℂ u₁ : Submodule ℂ _).starProjection x‖ ^ 2 = _
    rw [h0, h1, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u₀, u₁, e₀, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, smul_eq_mul, RCLike.inner_apply, PiLp.single_apply,
      Fin.isValue]
    norm_num
    simp only [← RCLike.star_def, star_ofNat]
    have hcalc (z w : ℂ) : ‖(3 / 5 : ℂ) * z + (4 / 5 : ℂ) * w‖ ^ 2 +
        ‖(4 / 5 : ℂ) * z + -(3 / 5 : ℂ) * w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
      norm_num; ring
    have hrew : ‖x 0 * (3 / 5 : ℂ) + x 1 * (4 / 5 : ℂ)‖ ^ 2 +
        ‖x 0 * (4 / 5 : ℂ) + -(x 1 * (3 / 5 : ℂ))‖ ^ 2 =
        ‖(3 / 5 : ℂ) * x 0 + (4 / 5 : ℂ) * x 1‖ ^ 2 +
          ‖(4 / 5 : ℂ) * x 0 + -(3 / 5 : ℂ) * x 1‖ ^ 2 := by
      congr 2 <;> [congr 1; congr 1] <;> ring
    rw [hrew, hcalc]
  have hint_eval (f : EuclideanSpace ℂ (Fin 2)) :
      (∫ p : Fin 2 × Fin 2, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ _).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ _).starProjection f))‖ ^ 2
        ∂(Measure.count ⊗ₘ Kernel.const (Fin 2) Measure.count)) =
        ‖f 0‖ ^ 2 + 4 * ‖f 1‖ ^ 2 := by
    rw [integral_finTwo_compProd_count]
    have hV10 : V 1 0 = V 0 0 := rfl
    have hV11 : V 1 1 = V 0 1 := rfl
    simp only [α, Λ, ContinuousLinearMap.id_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      one_pow, one_mul, hW₀, hW₁, hV10, hV11, map_smul, norm_smul, mul_pow]
    have hs0 := hsum_V e₀
    have hs1 := hsum_V e₁
    rw [he₀_norm] at hs0
    rw [he₁_norm] at hs1
    norm_num
    nlinarith [hs0, hs1, sq_nonneg ‖f 0‖, sq_nonneg ‖f 1‖]
  have hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α
      Measure.count (Kernel.const (Fin 2) Measure.count) 1 4 := by
    rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ StronglyMeasurable.of_discrete,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete, fun i _ ↦ by fin_cases i <;> simp [α],
      by norm_num, by norm_num, fun f ↦ ?_⟩
    refine ⟨integrable_finTwo_compProd_count _, ?_, ?_⟩ <;>
    · rw [hint_eval, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg ‖f 0‖, sq_nonneg ‖f 1‖]
  have horth_T : ⟪relayAnalysisCLM heK hR.toBessel e₀,
      relayAnalysisCLM heK hR.toBessel e₁⟫_ℂ = 0 := by
    rw [relayAnalysisCLM_def, genRelayAnalysisCLM_apply, genRelayAnalysisCLM_apply, inner_mk_mk]
    have hzero : (fun p : Fin 2 × Fin 2 ↦
        ⟪genRelaySection W V (fun w _ ↦ Λ w) α e₀ p,
          genRelaySection W V (fun w _ ↦ Λ w) α e₁ p⟫_ℂ) = fun _ ↦ (0 : ℂ) := by
      ext ⟨i, j⟩
      change ⟪((genRelaySection W V (fun w _ ↦ Λ w) α e₀ (i, j) :
            (V i j : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) : EuclideanSpace ℂ (Fin 2)),
          ((genRelaySection W V (fun w _ ↦ Λ w) α e₁ (i, j) :
            (V i j : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0
      rw [coe_genRelaySection, coe_genRelaySection]
      fin_cases i
      · have h0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.basisFun_apply]
        simp [hW₀, h0]
      · have h1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
        simp [hW₁, h1]
    rw [hzero, integral_zero]
  have hSR_e₀ : relayFrameCLM heK hR.toBessel e₀ = e₀ := by
    ext i
    rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ (relayFrameCLM heK hR.toBessel e₀) i,
      ← EuclideanSpace.basisFun_inner (Fin 2) ℂ e₀ i]
    have hlhs : ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, relayFrameCLM heK hR.toBessel e₀⟫_ℂ =
        starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₀,
          relayAnalysisCLM heK hR.toBessel (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ := by
      rw [← inner_conj_symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
          (relayFrameCLM heK hR.toBessel e₀),
        inner_relayFrameCLM_left]
    rw [hlhs, ← inner_conj_symm (EuclideanSpace.basisFun (Fin 2) ℂ i) e₀]
    fin_cases i
    · change starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₀,
        relayAnalysisCLM heK hR.toBessel e₀⟫_ℂ = starRingEnd ℂ ⟪e₀, e₀⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      have hLHS : ‖relayAnalysisCLM heK hR.toBessel e₀‖ ^ 2 = ‖e₀‖ ^ 2 := by
        rw [norm_relayAnalysisCLM_sq, hint_eval]
        have h0 : ‖e₀ 0‖ = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
        have h1 : ‖e₀ 1‖ = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
        rw [h0, h1, he₀_norm]
        norm_num
      change starRingEnd ℂ ((‖relayAnalysisCLM heK hR.toBessel e₀‖ : ℂ) ^ 2) =
        starRingEnd ℂ ((‖e₀‖ : ℂ) ^ 2)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hLHS]
    · change starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₀,
        relayAnalysisCLM heK hR.toBessel e₁⟫_ℂ = starRingEnd ℂ ⟪e₀, e₁⟫_ℂ
      rw [horth_T]
      have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁, EuclideanSpace.basisFun_apply]
      rw [he01]
  have hSR_e₁ : relayFrameCLM heK hR.toBessel e₁ = (4 : ℂ) • e₁ := by
    ext i
    rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ (relayFrameCLM heK hR.toBessel e₁) i,
      ← EuclideanSpace.basisFun_inner (Fin 2) ℂ ((4 : ℂ) • e₁) i]
    have hlhs : ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, relayFrameCLM heK hR.toBessel e₁⟫_ℂ =
        starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₁,
          relayAnalysisCLM heK hR.toBessel (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ := by
      rw [← inner_conj_symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
          (relayFrameCLM heK hR.toBessel e₁),
        inner_relayFrameCLM_left]
    rw [hlhs, ← inner_conj_symm (EuclideanSpace.basisFun (Fin 2) ℂ i) ((4 : ℂ) • e₁)]
    fin_cases i
    · change starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₁,
        relayAnalysisCLM heK hR.toBessel e₀⟫_ℂ = starRingEnd ℂ ⟪(4 : ℂ) • e₁, e₀⟫_ℂ
      rw [← inner_conj_symm (relayAnalysisCLM heK hR.toBessel e₁), horth_T, map_zero, map_zero]
      have he10 : ⟪(4 : ℂ) • e₁, e₀⟫_ℂ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁, EuclideanSpace.basisFun_apply]
      rw [he10, map_zero]
    · change starRingEnd ℂ ⟪relayAnalysisCLM heK hR.toBessel e₁,
        relayAnalysisCLM heK hR.toBessel e₁⟫_ℂ = starRingEnd ℂ ⟪(4 : ℂ) • e₁, e₁⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K, inner_smul_left, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      have hLHS : ‖relayAnalysisCLM heK hR.toBessel e₁‖ ^ 2 = 4 * ‖e₁‖ ^ 2 := by
        rw [norm_relayAnalysisCLM_sq, hint_eval]
        have h0 : ‖e₁ 0‖ = 0 := by simp [e₁, EuclideanSpace.basisFun_apply]
        have h1 : ‖e₁ 1‖ = 1 := by simp [e₁, EuclideanSpace.basisFun_apply]
        rw [h0, h1, he₁_norm]
        norm_num
      change starRingEnd ℂ ((‖relayAnalysisCLM heK hR.toBessel e₁‖ : ℂ) ^ 2) =
        starRingEnd ℂ (starRingEnd ℂ 4 * (‖e₁‖ : ℂ) ^ 2)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hLHS, he₁_norm, map_ofNat]
      norm_num
  refine ⟨eK, heK, W, V, Λ, α, hR, ?_, ?_, ?_, hSR_e₀, hSR_e₁, ?_⟩
  · intro i
    fin_cases i
    · change Module.finrank ℂ (InnerProductSpace.spanSingletonClosed ℂ e₀) = 1
      exact InnerProductSpace.finrank_spanSingletonClosed
        (fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm)
    · change Module.finrank ℂ (InnerProductSpace.spanSingletonClosed ℂ e₁) = 1
      exact InnerProductSpace.finrank_spanSingletonClosed
        (fun h ↦ by rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm)
  · intro i j
    fin_cases j
    · change Module.finrank ℂ (InnerProductSpace.spanSingletonClosed ℂ u₀) = 1
      exact InnerProductSpace.finrank_spanSingletonClosed
        (fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm)
    · change Module.finrank ℂ (InnerProductSpace.spanSingletonClosed ℂ u₁) = 1
      exact InnerProductSpace.finrank_spanSingletonClosed
        (fun h ↦ by rw [h, norm_zero] at hu₁_norm; norm_num at hu₁_norm)
  · intro i hEq
    have hmem : u₀ ∈ V i 0 :=
      InnerProductSpace.mem_spanSingletonClosed.mpr (Submodule.subset_span (Set.mem_singleton u₀))
    rw [hEq] at hmem
    change u₀ ∈ InnerProductSpace.spanSingletonClosed ℂ u₁ at hmem
    rw [InnerProductSpace.mem_spanSingletonClosed, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c * (4 / 5 : ℂ) = 3 / 5 := by
      simpa [u₀, u₁, e₀, e₁, EuclideanSpace.basisFun_apply] using
        congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hc
    have hc1 : -(c * (3 / 5 : ℂ)) = 4 / 5 := by
      simpa [u₀, u₁, e₀, e₁, EuclideanSpace.basisFun_apply] using
        congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hc
    have : (3 / 5 : ℂ) * (-3 / 5) = (4 / 5 : ℂ) * (4 / 5) := by
      calc (3 / 5 : ℂ) * (-3 / 5) = (c * (4 / 5)) * (-3 / 5) := by rw [hc0]
        _ = (-(c * (3 / 5))) * (4 / 5) := by ring
        _ = (4 / 5 : ℂ) * (4 / 5) := by rw [hc1]
    norm_num at this
  · rintro ⟨A, hA⟩
    rw [isTightContinuousRelayFusionFrameWithBound_iff] at hA
    have hlo0 := hA.lower_le e₀
    have hup0 := hA.le_upper e₀
    have hlo1 := hA.lower_le e₁
    have hup1 := hA.le_upper e₁
    rw [hint_eval, he₀_norm] at hlo0 hup0
    rw [hint_eval, he₁_norm] at hlo1 hup1
    have he00 : ‖e₀ 0‖ = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
    have he01 : ‖e₀ 1‖ = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
    have he10 : ‖e₁ 0‖ = 0 := by simp [e₁, EuclideanSpace.basisFun_apply]
    have he11 : ‖e₁ 1‖ = 1 := by simp [e₁, EuclideanSpace.basisFun_apply]
    rw [he00, he01] at hlo0 hup0
    rw [he10, he11] at hlo1 hup1
    linarith

/-- Non-vacuity witness for both perturbation theorems on a non-tight `(1, 4)`-continuous relay
fusion frame with `Z ≠ V`: perturbing `V 0 0` from `ℂ ∙ (1, 0)` to `ℂ ∙ (4/5, 3/5)` on
`EuclideanSpace ℂ (Fin 2)` satisfies all hypotheses of both
`isContinuousRelayFusionFrameWithBounds_of_perturbation` (`C = 4/5, D = 0, ε = 0`) and
`isContinuousRelayFusionFrameWithBounds_of_const_perturbation` (`C = 16/25 < 1`), producing a
`(1 / 25, 196 / 25)`-continuous relay fusion frame. -/
theorem exists_perturbed_nontight_relayFusionFrame_finTwo :
    ∃ (eK : ℕ → ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2))
      (W : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (V Z : ∀ _ : Fin 2, Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (Λ : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (α : Fin 2 → Fin 2 → ℝ),
      let μ : Measure (Fin 2) := Measure.count
      let κ : Kernel (Fin 2) (Fin 2) := Kernel.const (Fin 2) Measure.count
      IsFundamentalMeasurableSeq eK ∧
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ 1 4 ∧
      ¬ IsTightContinuousRelayFusionFrame eK W V Λ α μ κ ∧
      Z ≠ V ∧
      IsContinuousRelayFusionFrameWithBounds eK W Z Λ α μ κ (1 / 25) (196 / 25) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let z₀ : EuclideanSpace ℂ (Fin 2) := (4 / 5 : ℂ) • e₀ + (3 / 5 : ℂ) • e₁
  let eK' : ℕ → ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) :=
    fun n _ ↦ if n = 0 then e₀ else e₁
  have heK' : IsFundamentalMeasurableSeq eK' := isFundamentalMeasurableSeq_finTwo (Fin 2)
  let W' : Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun i ↦ InnerProductSpace.spanSingletonClosed ℂ (if i = 0 then e₀ else e₁)
  let V' : ∀ _ : Fin 2, Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun i _ ↦ InnerProductSpace.spanSingletonClosed ℂ (if i = 0 then e₀ else e₁)
  let Z' : ∀ _ : Fin 2, Fin 2 → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    fun i j ↦ if i = 0 ∧ j = 0 then InnerProductSpace.spanSingletonClosed ℂ z₀ else V' i j
  let Λ' : ∀ _ : Fin 2, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.id ℂ _
  let α' : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then √(1 / 2) else √2
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀, EuclideanSpace.basisFun_apply]
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁, EuclideanSpace.basisFun_apply]
  have hz₀_norm : ‖z₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z₀, e₀, e₁, EuclideanSpace.basisFun_apply]; norm_num
  have hW₀ (f : EuclideanSpace ℂ (Fin 2)) :
      (W' 0 : Submodule ℂ _).starProjection f = f 0 • e₀ := by
    change (InnerProductSpace.spanSingletonClosed ℂ e₀ : Submodule ℂ _).starProjection f = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, he₀_norm,
      EuclideanSpace.basisFun_inner]; simp
  have hW₁ (f : EuclideanSpace ℂ (Fin 2)) :
      (W' 1 : Submodule ℂ _).starProjection f = f 1 • e₁ := by
    change (InnerProductSpace.spanSingletonClosed ℂ e₁ : Submodule ℂ _).starProjection f = _
    rw [InnerProductSpace.starProjection_spanSingletonClosed, he₁_norm,
      EuclideanSpace.basisFun_inner]; simp
  have hintV (f : EuclideanSpace ℂ (Fin 2)) :
      (∫ p : Fin 2 × Fin 2, α' p.1 p.2 ^ 2 *
        ‖(V' p.1 p.2 : Submodule ℂ _).starProjection
          (Λ' p.1 ((W' p.1 : Submodule ℂ _).starProjection f))‖ ^ 2
        ∂(Measure.count ⊗ₘ Kernel.const (Fin 2) Measure.count)) =
        ‖f 0‖ ^ 2 + 4 * ‖f 1‖ ^ 2 := by
    rw [integral_finTwo_compProd_count]
    have hV01 : V' 0 1 = V' 0 0 := rfl
    have hV11 : V' 1 1 = V' 1 0 := rfl
    simp only [α', Λ', ContinuousLinearMap.id_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      hW₀, hW₁, hV01, hV11]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    have hP0 : (V' 0 0 : Submodule ℂ _).starProjection (f 0 • e₀) = f 0 • e₀ :=
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _
          (InnerProductSpace.mem_spanSingletonClosed.mpr
            (Submodule.subset_span (Set.mem_singleton e₀))))
    have hP1 : (V' 1 0 : Submodule ℂ _).starProjection (f 1 • e₁) = f 1 • e₁ :=
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _
          (InnerProductSpace.mem_spanSingletonClosed.mpr
            (Submodule.subset_span (Set.mem_singleton e₁))))
    rw [hP0, hP1, norm_smul, norm_smul, mul_pow, mul_pow, he₀_norm, he₁_norm]
    ring
  have hR' : IsContinuousRelayFusionFrameWithBounds eK' W' V' Λ' α'
      Measure.count (Kernel.const (Fin 2) Measure.count) 1 4 := by
    rw [isContinuousRelayFusionFrameWithBounds_iff]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ StronglyMeasurable.of_discrete,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete, fun i _ ↦ by fin_cases i <;> simp [α'],
      by norm_num, by norm_num, fun f ↦ ?_⟩
    refine ⟨integrable_finTwo_compProd_count _, ?_, ?_⟩ <;>
    · rw [hintV, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg ‖f 0‖, sq_nonneg ‖f 1‖]
  have hnontight' : ¬ IsTightContinuousRelayFusionFrame eK' W' V' Λ' α'
      Measure.count (Kernel.const (Fin 2) Measure.count) := by
    rintro ⟨A, hA⟩
    rw [isTightContinuousRelayFusionFrameWithBound_iff] at hA
    have hlo0 := hA.lower_le e₀; have hup0 := hA.le_upper e₀
    have hlo1 := hA.lower_le e₁; have hup1 := hA.le_upper e₁
    rw [hintV, he₀_norm] at hlo0 hup0
    rw [hintV, he₁_norm] at hlo1 hup1
    simp [e₀, e₁, EuclideanSpace.basisFun_apply] at hlo0 hup0 hlo1 hup1
    linarith
  have hZ'_ne : Z' ≠ V' := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [Z', V', and_self, ↓reduceIte] at h00
    have hmem : z₀ ∈ InnerProductSpace.spanSingletonClosed ℂ z₀ :=
      InnerProductSpace.mem_spanSingletonClosed.mpr (Submodule.subset_span (Set.mem_singleton z₀))
    rw [h00, InnerProductSpace.mem_spanSingletonClosed, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hc
    simp [z₀, e₀, e₁, EuclideanSpace.basisFun_apply] at hc1
    norm_num at hc1
  have hdiff_le (f : EuclideanSpace ℂ (Fin 2)) :
      (∫ p : Fin 2 × Fin 2, α' p.1 p.2 ^ 2 *
        ‖(V' p.1 p.2 : Submodule ℂ _).starProjection
            (Λ' p.1 ((W' p.1 : Submodule ℂ _).starProjection f)) -
          (Z' p.1 p.2 : Submodule ℂ _).starProjection
            (Λ' p.1 ((W' p.1 : Submodule ℂ _).starProjection f))‖ ^ 2
        ∂(Measure.count ⊗ₘ Kernel.const (Fin 2) Measure.count)) ≤
        (16 / 25 : ℝ) * ‖f‖ ^ 2 := by
    rw [integral_finTwo_compProd_count]
    have hPV0 : (V' 0 0 : Submodule ℂ _).starProjection (f 0 • e₀) = f 0 • e₀ :=
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _
          (InnerProductSpace.mem_spanSingletonClosed.mpr
            (Submodule.subset_span (Set.mem_singleton e₀))))
    have hPZ0 :
        ((InnerProductSpace.spanSingletonClosed ℂ z₀ : Submodule ℂ _).starProjection
          (f 0 • e₀)) = ((4 / 5 : ℂ) * f 0) • z₀ := by
      rw [InnerProductSpace.starProjection_spanSingletonClosed, hz₀_norm]
      have hinner : ⟪z₀, f 0 • e₀⟫_ℂ = (4 / 5 : ℂ) * f 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [z₀, e₀, e₁, EuclideanSpace.basisFun_apply, ← RCLike.star_def]
        norm_num; ring
      rw [hinner]; simp
    have ht00 : α' 0 0 ^ 2 *
        ‖(V' 0 0 : Submodule ℂ _).starProjection
            (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f)) -
          (Z' 0 0 : Submodule ℂ _).starProjection
            (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f))‖ ^ 2 ≤
        (8 / 25 : ℝ) * ‖f 0‖ ^ 2 := by
      have hZ00 : Z' 0 0 = InnerProductSpace.spanSingletonClosed ℂ z₀ :=
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl⟩).elim)
      change α' 0 0 ^ 2 *
          ‖(V' 0 0 : Submodule ℂ _).starProjection
              ((W' 0 : Submodule ℂ _).starProjection f) -
            (Z' 0 0 : Submodule ℂ _).starProjection
              ((W' 0 : Submodule ℂ _).starProjection f)‖ ^ 2 ≤ _
      rw [hW₀ f, hZ00, hPV0, hPZ0]
      dsimp only [α']
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Real.sq_sqrt (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [z₀, e₀, e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        EuclideanSpace.basisFun_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
      norm_num
      have hsub : f 0 - 4 / 5 * f 0 * (4 / 5) = (9 / 25 : ℂ) * f 0 := by ring
      have hneg : 4 / 5 * ‖f 0‖ * (3 / 5) = (12 / 25 : ℝ) * ‖f 0‖ := by ring
      rw [hsub, hneg, norm_mul]
      norm_num
      nlinarith [sq_nonneg ‖f 0‖]
    have ht01 : α' 0 1 ^ 2 *
        ‖(V' 0 1 : Submodule ℂ _).starProjection
            (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f)) -
          (Z' 0 1 : Submodule ℂ _).starProjection
            (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f))‖ ^ 2 = 0 := by
      have hZ01 : Z' 0 1 = V' 0 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h.2 one_ne_zero)
      rw [hZ01, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have ht10 : α' 1 0 ^ 2 *
        ‖(V' 1 0 : Submodule ℂ _).starProjection
            (Λ' 1 ((W' 1 : Submodule ℂ _).starProjection f)) -
          (Z' 1 0 : Submodule ℂ _).starProjection
            (Λ' 1 ((W' 1 : Submodule ℂ _).starProjection f))‖ ^ 2 = 0 := by
      have hZ10 : Z' 1 0 = V' 1 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h.1 one_ne_zero)
      rw [hZ10, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have ht11 : α' 1 1 ^ 2 *
        ‖(V' 1 1 : Submodule ℂ _).starProjection
            (Λ' 1 ((W' 1 : Submodule ℂ _).starProjection f)) -
          (Z' 1 1 : Submodule ℂ _).starProjection
            (Λ' 1 ((W' 1 : Submodule ℂ _).starProjection f))‖ ^ 2 = 0 := by
      have hZ11 : Z' 1 1 = V' 1 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h.1 one_ne_zero)
      rw [hZ11, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hnorm_eq : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm_eq]
    calc _ = α' 0 0 ^ 2 *
              ‖(V' 0 0 : Submodule ℂ _).starProjection
                  (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f)) -
                (Z' 0 0 : Submodule ℂ _).starProjection
                  (Λ' 0 ((W' 0 : Submodule ℂ _).starProjection f))‖ ^ 2 +
            0 + 0 + 0 := by rw [ht01, ht10, ht11]
      _ ≤ (8 / 25 : ℝ) * ‖f 0‖ ^ 2 := by linarith [ht00]
      _ ≤ (16 / 25 : ℝ) * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) := by
        nlinarith [sq_nonneg ‖f 0‖, sq_nonneg ‖f 1‖]
  have hpert_frame := isContinuousRelayFusionFrameWithBounds_of_const_perturbation heK' hR'
    ((stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ Measurable.of_discrete)
    (by norm_num : (0 : ℝ) < 16 / 25) (by norm_num : (16 / 25 : ℝ) < 1)
    (fun _ ↦ integrable_finTwo_compProd_count _) hdiff_le
  have hsq16 : √(16 / 25 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb1 : (√(1 : ℝ) - √(16 / 25 : ℝ)) ^ 2 = 1 / 25 := by rw [Real.sqrt_one, hsq16]; norm_num
  have hb2 : (√(4 : ℝ) + √(16 / 25 : ℝ)) ^ 2 = 196 / 25 := by
    have hsum : √(4 : ℝ) + √(16 / 25 : ℝ) = 2 + 4 / 5 := by linarith [hsq4, hsq16]
    rw [hsum]; norm_num
  rw [hb1, hb2] at hpert_frame
  exact ⟨eK', W', V', Z', Λ', α', heK', hR', hnontight', hZ'_ne, hpert_frame⟩

/-- Infinite-dimensional non-tight `(1, 4)`-continuous relay fusion frame on
`H = lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²`) with `Ω = ℕ` (`Measure.count`), `Ω₁ = Unit`
(`Kernel.const ℕ (Measure.dirac ())`), `1`-dimensional coordinate subspaces `W n`, scalar fibers
`K n = ℂ`, coordinate evaluations `Λ n`, and weights `α 0 _ = 2`, `α (n + 1) _ = 1`. -/
theorem exists_nontight_relayFusionFrame_lp :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (eK : ℕ → ∀ _ : ℕ, ℂ)
      (W : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (V : ∀ _ : ℕ, Unit → ClosedSubmodule ℂ ℂ)
      (Λ : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ)
      (α : ℕ → Unit → ℝ),
      IsFundamentalMeasurableSeq eK ∧
      (∀ n, Module.finrank ℂ (W n) = 1) ∧
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α
        Measure.count (Kernel.const ℕ (Measure.dirac ())) 1 4 ∧
      ¬ IsTightContinuousRelayFusionFrame eK W V Λ α
        Measure.count (Kernel.const ℕ (Measure.dirac ())) := by
  let δ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have hδ_norm (n : ℕ) : ‖δ n‖ = 1 := by simp [δ]
  have horth : Orthonormal ℂ δ := by
    refine ⟨hδ_norm, fun {i j} hij ↦ ?_⟩
    have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ ↦ ℂ) i (1 : ℂ)
      (lp.single 2 j (1 : ℂ))
    change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)⟫_ℂ = 0
    rw [h, show (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0 from by
      simp [lp.single_apply, hij.symm], inner_zero_right]
  have hnot_fd : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun hfd ↦ by
    have hfin := horth.linearIndependent.finite
    exact Set.infinite_univ.not_finite (Set.finite_univ_iff.mpr hfin)
  let eK : ℕ → ∀ _ : ℕ, ℂ := fun _ _ ↦ 1
  have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_const_complex ℕ
  let W : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun n ↦ InnerProductSpace.spanSingletonClosed ℂ (δ n)
  let V : ∀ _ : ℕ, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
  let Λ : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := fun n ↦ innerSL ℂ (δ n)
  let α : ℕ → Unit → ℝ := fun n _ ↦ if n = 0 then 2 else 1
  have hterm (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      (V n () : Submodule ℂ ℂ).starProjection
        (Λ n ((W n : Submodule ℂ _).starProjection f)) = f n := by
    have hWn : (W n : Submodule ℂ _).starProjection f = f n • δ n := by
      change (InnerProductSpace.spanSingletonClosed ℂ (δ n) : Submodule ℂ _).starProjection f = _
      rw [InnerProductSpace.starProjection_spanSingletonClosed, hδ_norm n]
      have hinner : ⟪δ n, f⟫_ℂ = f n := by
        simpa [δ] using lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ ↦ ℂ) n (1 : ℂ) f
      rw [hinner]; simp
    have hVtop : (V n () : Submodule ℂ ℂ).starProjection (Λ n (f n • δ n)) =
        Λ n (f n • δ n) := DFunLike.congr_fun Submodule.starProjection_top _
    rw [hWn, hVtop]
    dsimp only [Λ]
    rw [map_smul, innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hδ_norm n]
    simp
  have hnorm_lp_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
      Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) ∧ (∑' n : ℕ, ‖f n‖ ^ 2) = ‖f‖ ^ 2 := by
    have hmem := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hrpow : (fun n : ℕ ↦ ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) = fun n : ℕ ↦ ‖f n‖ ^ 2 := by
      ext n; norm_num
    rw [hrpow] at hmem
    refine ⟨hmem, ?_⟩
    have htsum := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) f
    norm_num at htsum
    exact htsum.symm
  have hiter (f : lp (fun _ : ℕ ↦ ℂ) 2) :
      Integrable (fun n : ℕ ↦ ∫ v : Unit, α n v ^ 2 *
        ‖(V n v : Submodule ℂ ℂ).starProjection
          (Λ n ((W n : Submodule ℂ _).starProjection f))‖ ^ 2 ∂Measure.dirac ()) Measure.count ∧
      (∫ n : ℕ, ∫ v : Unit, α n v ^ 2 *
        ‖(V n v : Submodule ℂ ℂ).starProjection
          (Λ n ((W n : Submodule ℂ _).starProjection f))‖ ^ 2 ∂Measure.dirac () ∂Measure.count) =
        ‖f‖ ^ 2 + 3 * ‖f 0‖ ^ 2 := by
    have hinner_eq : (fun n : ℕ ↦ ∫ v : Unit, α n v ^ 2 *
        ‖(V n v : Submodule ℂ ℂ).starProjection
          (Λ n ((W n : Submodule ℂ _).starProjection f))‖ ^ 2 ∂Measure.dirac ()) =
        fun n : ℕ ↦ ‖f n‖ ^ 2 + (if n = 0 then 3 * ‖f 0‖ ^ 2 else 0) := by
      ext n
      rw [integral_dirac, hterm f n]
      by_cases hn : n = 0 <;> simp [α, hn]; ring
    rw [hinner_eq]
    obtain ⟨hsum_f, htsum_f⟩ := hnorm_lp_sq f
    have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then 3 * ‖f 0‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0})
        (fun n hn ↦ ite_eq_right_iff.mpr fun h0 ↦ (Finset.notMem_singleton.mp hn h0).elim)
    have hsum_all : Summable (fun n : ℕ ↦
        ‖f n‖ ^ 2 + (if n = 0 then 3 * ‖f 0‖ ^ 2 else 0)) := hsum_f.add hsum_ite
    have hint_all : Integrable (fun n : ℕ ↦
        ‖f n‖ ^ 2 + (if n = 0 then 3 * ‖f 0‖ ^ 2 else 0)) Measure.count := by
      rw [integrable_count_iff]
      refine hsum_all.congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (by split_ifs <;> positivity))]
    refine ⟨hint_all, ?_⟩
    rw [MeasureTheory.integral_countable hint_all]
    simp_rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [Summable.tsum_add hsum_f hsum_ite, htsum_f, tsum_ite_eq]
  have hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α
      Measure.count (Kernel.const ℕ (Measure.dirac ())) 1 4 := by
    rw [isContinuousRelayFusionFrameWithBounds_iff_iterated heK]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      InnerProductSpace.stronglyMeasurableSubspace_spanSingletonClosed
        StronglyMeasurable.of_discrete,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete,
      fun n _ ↦ by by_cases hn : n = 0 <;> simp [α, hn],
      by norm_num, by norm_num, fun f ↦ ?_⟩
    dsimp only
    simp_rw [Kernel.const_apply]
    obtain ⟨hint_f, heval_f⟩ := hiter f
    have hf0_le : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      obtain ⟨hsum_f, htsum_f⟩ := hnorm_lp_sq f
      rw [← htsum_f]
      exact Summable.le_tsum hsum_f 0 (fun k _ ↦ sq_nonneg _)
    exact ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hint_f,
      by rw [heval_f]; nlinarith [sq_nonneg ‖f 0‖],
      by rw [heval_f]; nlinarith⟩
  have hnontight : ¬ IsTightContinuousRelayFusionFrame eK W V Λ α
      Measure.count (Kernel.const ℕ (Measure.dirac ())) := by
    rintro ⟨A, hA⟩
    rw [isTightContinuousRelayFusionFrameWithBound_iff,
      isContinuousRelayFusionFrameWithBounds_iff_iterated heK] at hA
    have h0 := hA.2.2.2.2.2.2.2.2.2 (δ 0)
    have h1 := hA.2.2.2.2.2.2.2.2.2 (δ 1)
    dsimp only at h0 h1
    simp_rw [Kernel.const_apply] at h0 h1
    rw [(hiter (δ 0)).2, hδ_norm 0] at h0
    rw [(hiter (δ 1)).2, hδ_norm 1] at h1
    have hδ00 : ‖(δ 0) 0‖ = 1 := by simp [δ]
    have hδ10 : ‖(δ 1) 0‖ = 0 := by simp [δ]
    rw [hδ00] at h0
    rw [hδ10] at h1
    linarith [h0.2.1, h0.2.2, h1.2.1, h1.2.2]
  exact ⟨hnot_fd, eK, W, V, Λ, α, heK,
    fun n ↦ InnerProductSpace.finrank_spanSingletonClosed
      (fun h ↦ by have := hδ_norm n; rw [h, norm_zero] at this; norm_num at this),
    hR, hnontight⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_14708
