module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.AsyncModel
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Delay-Adaptive Smooth Convex Asynchronous SGD

Convergence guarantees for delay-adaptive Asynchronous SGD on `L`-smooth convex objectives under
arbitrary delays and delay-independent stochastic noise (`IsDelayIndependent`), together with
co-coercivity at a global minimizer, the initial virtual-iterate bound, and causal Fubini
decoupling for virtual iterates reused in the strongly convex analysis.

## Main declarations

- `Papers.arxiv_2206_07638.inner_grad_sub_ge_inv_mul_norm_sq_of_isMin`: co-coercivity at `xStar`.
- `Papers.arxiv_2206_07638.convexWeightedAvg`: stepsize-weighted iterate average.
- `Papers.arxiv_2206_07638.expect_norm_xHat_one_sub_sq_le`: initial virtual-iterate bound.
- `Papers.arxiv_2206_07638.smoothConvexStepRule`: delay-adaptive smooth convex stepsize.
- `Papers.arxiv_2206_07638.smooth_convex_zeta_bound`: in-flight inner-product drift bound.
- `Papers.arxiv_2206_07638.smooth_convex_stepsize_lower_bound`: pathwise stepsize-sum lower bound.
- `Papers.arxiv_2206_07638.smooth_convex_suboptimality_le`: smooth convex suboptimality bound.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 4 & Appendix D.1, . and
  `\eqref{eq:convex-weighted-average}` (lines 424–433, 823–895): `smoothConvexStepRule`,
  `convexWeightedAvg`, `smooth_convex_suboptimality_le`, `expect_norm_xHat_one_sub_sq_le`.
- Section 4 & Appendix D.1,  and
   (lines 470–476, 733–809):
  `smooth_convex_zeta_bound`, `smooth_convex_stepsize_lower_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_07638

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem memLp_bdd_smul {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {q : ENNReal} {c : α → ℝ} {f : α → F} {B : ℝ}
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ a, |c a| ≤ B)
    (hf_sm : StronglyMeasurable f) (hf_L2 : MemLp f q μ) :
    MemLp (fun a ↦ c a • f a) q μ := by
  refine (hf_L2.const_smul B).of_le (hc_m.stronglyMeasurable.smul hf_sm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hc_abs a) (norm_nonneg _)

private theorem integrable_bdd_mul_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c f : α → ℝ} {B : ℝ} (hc_m : Measurable c) (hc_nn : ∀ a, 0 ≤ c a) (hc_le : ∀ a, c a ≤ B)
    (hf_int : Integrable f μ) (hf_nn : ∀ a, 0 ≤ f a) :
    Integrable (fun a ↦ c a * f a) μ := by
  refine (hf_int.const_mul B).mono' (hc_m.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hc_nn a) (hf_nn a))]
  exact mul_le_mul_of_nonneg_right (hc_le a) (hf_nn a)

private theorem sum_Icc_telescope (f : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (f k - f (k + 1)) = f 1 - f (K + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (1 + (t + 1)) = insert (1 + (t + 1)) (Finset.Icc 1 (1 + t)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
      show 1 + t + 1 = 1 + (t + 1) by omega]; ring

/-! ### 1. Co-coercivity at a global minimizer and weighted-average Jensen bounds -/

/-- Co-coercivity of the gradient of a convex `L`-smooth function (`0 < L`) at a global minimizer
`xStar`: `L⁻¹ * ‖gradF x‖ ^ 2 ≤ ⟪gradF x, x - xStar⟫`. -/
theorem inner_grad_sub_ge_inv_mul_norm_sq_of_isMin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {gradF : E → E} {L : ℝ} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hL : 0 < L) (hmin : IsMinOn F Set.univ xStar) (x : E) :
    L⁻¹ * ‖gradF x‖ ^ 2 ≤ ⟪gradF x, x - xStar⟫ := by
  let Φ : E → ℝ := fun u ↦ (F u - ⟪gradF x, u⟫) + (⟪gradF x, x⟫ - F x)
  let gΦ : E → E := fun u ↦ gradF u - gradF x
  have hΦ_smooth : TauCeti.HasLipschitzGrad L Φ gΦ := by
    refine ⟨hsmooth.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have hlin := (innerSL ℝ (gradF x)).hasFDerivAt (x := u)
      simpa [Φ, gΦ, map_sub] using ((hsmooth.hasFDerivAt u).sub hlin).add_const (⟪gradF x, x⟫ - F x)
    · dsimp only [gΦ]; rw [sub_sub_sub_cancel_right]; exact hsmooth.lipschitz u v
  have hΦ_min : IsMinOn Φ Set.univ x := fun u _ ↦ by
    have hsupp := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) u
    rw [inner_sub_right] at hsupp; change Φ x ≤ Φ u; dsimp only [Φ]; linarith
  have h1 := hΦ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hΦ_min xStar
  dsimp only [gΦ, Φ] at h1
  rw [hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg] at h1
  have h1' : ‖gradF x‖ ^ 2 ≤ 2 * L * (⟪gradF x, x - xStar⟫ - (F x - F xStar)) := by
    rw [inner_sub_right]; linarith
  have hsum : 2 * ‖gradF x‖ ^ 2 ≤ 2 * L * ⟪gradF x, x - xStar⟫ := by
    linarith [hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * L))
  have h2L : (2 * L)⁻¹ * (2 * ‖gradF x‖ ^ 2) = L⁻¹ * ‖gradF x‖ ^ 2 := by field_simp [hL.ne']
  have h2R : (2 * L)⁻¹ * (2 * L * ⟪gradF x, x - xStar⟫) = ⟪gradF x, x - xStar⟫ := by
    field_simp [hL.ne']
  linarith

/-- Normalized weighted average `(∑_{k=1}^K w_k)⁻¹ • ∑_{k=1}^K w_k • x_k` over `{1, ..., K}`. -/
noncomputable def convexWeightedAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : E :=
  (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • x k

/-- Defining formula for `convexWeightedAvg`. -/
theorem convexWeightedAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (x : ℕ → E) (K : ℕ) :
    convexWeightedAvg w x K =
      (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • x k := by
  unfold convexWeightedAvg; rfl

/-- Pointwise Jensen suboptimality bound for `convexWeightedAvg` whenever `0 < D ≤ ∑_{k=1}^K w_k`:
`F (convexWeightedAvg w x K) - F xStar ≤ D⁻¹ * ∑_{k=1}^K w_k * (F(x_k) - F(xStar))`. -/
theorem sub_le_inv_mul_sum_of_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} {xStar : E} (hconv : ConvexOn ℝ Set.univ F) (hmin : IsMinOn F Set.univ xStar)
    {w : ℕ → ℝ} {x : ℕ → E} {K : ℕ} {D : ℝ}
    (hw : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k) (hD : 0 < D)
    (hsum : D ≤ ∑ k ∈ Finset.Icc 1 K, w k) :
    F (convexWeightedAvg w x K) - F xStar ≤
      D⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * (F (x k) - F xStar) := by
  set W := ∑ k ∈ Finset.Icc 1 K, w k
  have hW_pos : 0 < W := hD.trans_le hsum
  have hnorm_sum : ∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW_pos.ne']
  have havg_eq : convexWeightedAvg w x K = ∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) • x k := by
    rw [convexWeightedAvg_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_smul W⁻¹ (w k) (x k)).symm
  have hjensen := hconv.map_sum_le (t := Finset.Icc 1 K) (w := fun k ↦ W⁻¹ * w k) (p := x)
    (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw k hk))
    hnorm_sum (fun _ _ ↦ Set.mem_univ _)
  rw [← havg_eq] at hjensen
  have hfx_eq : F xStar = ∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) * F xStar := by
    rw [← Finset.sum_mul, hnorm_sum, one_mul]
  have h1 : F (convexWeightedAvg w x K) - F xStar ≤
      W⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * (F (x k) - F xStar) := by
    have hrew : (∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) • F (x k)) - F xStar =
        W⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * (F (x k) - F xStar) := by
      conv_lhs => rw [hfx_eq]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul]; ring
    linarith [hjensen, hrew]
  exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD hsum)
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (sub_nonneg.mpr (hmin (Set.mem_univ _)))))

/-- Strong measurability of `ω ↦ convexWeightedAvg (w ω) (fun k ↦ x k ω) K`. -/
theorem convexWeightedAvg_stronglyMeasurable
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Ω → ℕ → ℝ} {x : ℕ → Ω → E} (K : ℕ)
    (hw : ∀ k ∈ Finset.Icc 1 K, Measurable (fun ω ↦ w ω k))
    (hx : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable (x k)) :
    StronglyMeasurable (fun ω ↦ convexWeightedAvg (w ω) (fun k ↦ x k ω) K) := by
  refine (Finset.measurable_sum (Finset.Icc 1 K) fun k hk ↦ hw k hk).inv.stronglyMeasurable.smul ?_
  classical
  have hsum_sm : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 K →
      StronglyMeasurable (fun ω ↦ ∑ k ∈ s, w ω k • x k ω) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp [stronglyMeasurable_const]
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hkI : k ∈ Finset.Icc 1 K := hs (Finset.mem_insert_self k s)
      exact ((hw k hkI).stronglyMeasurable.smul (hx k hkI)).add
        (ih fun j hj ↦ hs (Finset.mem_insert_of_mem hj))
  exact hsum_sm (Finset.Icc 1 K) Finset.Subset.rfl

/-- Under `L`-smoothness and a global minimizer `xStar`, `ω ↦ F (X ω) - F xStar` is integrable for
every `X ∈ L²(P; E)`. -/
theorem integrable_sub_of_hasLipschitzGrad
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : E → ℝ} {gradF : E → E} {L : ℝ} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    {X : Ω → E} (hX_sm : StronglyMeasurable X) (hX_L2 : MemLp X 2 P) :
    Integrable (fun ω ↦ F (X ω) - F xStar) P := by
  have hsq_int : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hX_sm.sub stronglyMeasurable_const).aestronglyMeasurable).mp (hX_L2.sub (memLp_const xStar))
  refine (hsq_int.const_mul (L / 2)).mono'
    ((hsmooth.continuous.measurable.comp hX_sm.measurable).sub
      measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ (X ω))))]
  exact hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (X ω)

/-! ### 2. Virtual-iterate decoupling, one-step expansion, and initial iterate bound -/

section VirtualHelpers

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

private theorem integral_inner_noise_zero
    (S : AsyncSGDModel Ω Ξ E P M) {j : ℕ} {m : Fin M} {U X : Ω → E}
    {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hind : IndepFun (fun ω ↦ (U ω, X ω, S.worker ω)) (S.ξ j m) P)
    (hU_sm : StronglyMeasurable U) (hU_L2 : MemLp U 2 P)
    (hX_sm : StronglyMeasurable X) (hX_L2 : MemLp X 2 P)
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ w, |c w| ≤ B) :
    Integrable
      (fun ω ↦ c (S.worker ω) * ⟪S.gradSample (X ω, S.ξ j m ω) - S.gradF (X ω), U ω⟫) P ∧
    ∫ ω, c (S.worker ω) * ⟪S.gradSample (X ω, S.ξ j m ω) - S.gradF (X ω), U ω⟫ ∂P = 0 := by
  obtain ⟨hg, hf, hz, _⟩ :=
    S.toHetero.integral_inner_gradSample_sub_eq_zero hind hU_sm hU_L2 hX_sm hX_L2 hc_m hB hc_abs
  have heq : (fun ω ↦ c (S.worker ω) * ⟪S.gradSample (X ω, S.ξ j m ω) - S.gradF (X ω), U ω⟫) =
      fun ω ↦ c (S.worker ω) * ⟪S.gradSample (X ω, S.ξ j m ω), U ω⟫ -
        c (S.worker ω) * ⟪S.gradF (X ω), U ω⟫ := by ext ω; rw [inner_sub_left, mul_sub]
  refine ⟨by rw [heq]; exact hg.sub hf, hz⟩

/-- Nonnegativity of `S.stepBound`. -/
theorem AsyncSGDModel.stepBound_nonneg (S : AsyncSGDModel Ω Ξ E P M) : 0 ≤ S.stepBound :=
  S.toHetero.stepBound_nonneg

/-- Nonnegativity of `S.γHat K ω k`. -/
theorem AsyncSGDModel.γHat_nonneg (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    0 ≤ S.γHat K ω k := S.toHetero.γHat_nonneg K ω k

/-- Upper bound `S.γHat K ω k ≤ S.stepBound`. -/
theorem AsyncSGDModel.γHat_le (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    S.γHat K ω k ≤ S.stepBound := S.toHetero.γHat_le K ω k

/-- Measurability of `ω ↦ S.γHat K ω k`. -/
theorem AsyncSGDModel.γHat_measurable (S : AsyncSGDModel Ω Ξ E P M) (K k : ℕ) :
    Measurable (fun ω ↦ S.γHat K ω k) := S.toHetero.γHat_measurable K k

/-- Decoupling of `⟪S.g k ω, S.x k ω - S.xHat K k ω⟫` against any bounded measurable schedule
weight `c (S.worker ω)` (`1 ≤ k ≤ K`). -/
theorem AsyncSGDModel.integral_inner_g_x_sub_xHat_eq
    (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ w, |c w| ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) P ∧
      Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫) P ∧
      ∫ ω, c (S.worker ω) * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P =
        ∫ ω, c (S.worker ω) * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ ∂P := by
  classical
  have hterm : ∀ (m : Fin M), ∀ p ∈ Finset.range k,
      let cm : (ℕ → Fin M) → ℝ := fun w ↦
        if w k ≠ m ∧ prevIter w k m = p then c w * S.stepRule w (nextIter w K k m) else 0
      Integrable (fun ω ↦ cm (S.worker ω) * ⟪S.g k ω, S.gradSample (S.x p ω, S.ξ p m ω)⟫) P ∧
      Integrable (fun ω ↦
        cm (S.worker ω) * ⟪S.gradF (S.x k ω), S.gradSample (S.x p ω, S.ξ p m ω)⟫) P ∧
      ∫ ω, cm (S.worker ω) * ⟪S.g k ω, S.gradSample (S.x p ω, S.ξ p m ω)⟫ ∂P =
        ∫ ω, cm (S.worker ω) * ⟪S.gradF (S.x k ω), S.gradSample (S.x p ω, S.ξ p m ω)⟫ ∂P := by
    intro m p hp cm
    have hpk : p < k := Finset.mem_range.mp hp
    have hind : ∀ m₀ : Fin M, IndepFun
        (fun ω ↦ (S.gradSample (S.x p ω, S.ξ p m ω), S.x k ω, S.worker ω)) (S.ξ k m₀) P :=
      fun m₀ ↦ by
        have h := S.toHetero.indepFun_ite_gradSample_x_worker_xi (cond := fun _ ↦ True)
          MeasurableSet.univ (p := p) (q := k) (j₁ := p) (j₂ := k) (m₁ := m) (m₂ := m₀) fun w _ ↦
          ⟨notMem_usedSlots_of_ge w hpk.le m₀, notMem_usedSlots_of_ge w le_rfl m₀,
            fun h ↦ absurd (congrArg Prod.fst h) (by omega)⟩
        simp only [↓reduceIte] at h; exact h
    have hind_p :=
      (S.toHetero.indepFun_x_worker_xi_of_le (le_refl p) m).comp measurable_fst measurable_id
    obtain ⟨_, hg_p_L2, _⟩ := S.toHetero.memLp_gradSample_of_indep hind_p
      (S.x_stronglyMeasurable p) (S.x_memLp p)
    have hcm_m : Measurable cm := Measurable.ite
      ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
        (measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k m) measurable_const))
      (hc_m.mul (S.toHetero.stepRule_nextIter_measurable K k m)) measurable_const
    have hcm_abs : ∀ w, |cm w| ≤ B * S.stepBound := fun w ↦ by
      dsimp only [cm]; split_ifs
      · rw [abs_mul, abs_of_nonneg (S.stepRule_nonneg _ _)]
        exact mul_le_mul (hc_abs w) (S.stepRule_le _ _) (S.stepRule_nonneg _ _) hB
      · rw [abs_zero]; exact mul_nonneg hB S.stepBound_nonneg
    exact S.integral_inner_g_eq hind
      (S.gradSample_stronglyMeasurable.comp_measurable
        ((S.x_measurable p).prodMk (S.ξ_measurable p m)))
      hg_p_L2 hcm_m (mul_nonneg hB S.stepBound_nonneg) hcm_abs
  have hexpand : ∀ (V : Ω → E) (ω : Ω),
      c (S.worker ω) * ⟪V ω, S.x k ω - S.xHat K k ω⟫ =
        ∑ m : Fin M, ∑ p ∈ Finset.range k,
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then c (S.worker ω) * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) *
            ⟪V ω, S.gradSample (S.x p ω, S.ξ p m ω)⟫ := by
    intro V ω
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
    rw [S.x_def k ω, S.xHat_def K k ω, hdiff, inner_sum, Finset.mul_sum]
    simp_rw [← S.x_def, S.toHetero_oracle, inner_smul_right]
    have hfilt : Finset.univ.erase (S.worker ω k) =
        Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
    · by_cases hne : S.worker ω k ≠ m <;> simp [hne, mul_assoc]
    · intro p _ hpne; simp [hpne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
  rw [funext (hexpand (S.g k)), funext (hexpand (fun ω ↦ S.gradF (S.x k ω)))]
  refine ⟨integrable_finset_sum_fun _ fun m _ ↦
      integrable_finset_sum_fun _ fun p hp ↦ (hterm m p hp).1,
    integrable_finset_sum_fun _ fun m _ ↦
      integrable_finset_sum_fun _ fun p hp ↦ (hterm m p hp).2.1, ?_⟩
  rw [integral_finset_sum_eq _ fun m _ ↦
      integrable_finset_sum_fun _ fun p hp ↦ (hterm m p hp).1,
    integral_finset_sum_eq _ fun m _ ↦
      integrable_finset_sum_fun _ fun p hp ↦ (hterm m p hp).2.1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finset_sum_eq _ fun p hp ↦ (hterm m p hp).1,
    integral_finset_sum_eq _ fun p hp ↦ (hterm m p hp).2.1]
  exact Finset.sum_congr rfl fun p hp ↦ (hterm m p hp).2.2

/-- Weighted one-step expansion for virtual iterates (`1 ≤ k ≤ K`) against any bounded nonnegative
measurable schedule weight `c : (ℕ → Fin M) → ℝ`. -/
theorem AsyncSGDModel.integral_mul_norm_xHat_succ_sub_sq_le
    (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (xStar : E) {c : (ℕ → Fin M) → ℝ} {Bc : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ Bc) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2) P ∧
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2) P ∧
    Integrable (fun ω ↦
      c (S.worker ω) * (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2)) P ∧
    Integrable (fun ω ↦
      c (S.worker ω) * S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫) P ∧
    Integrable (fun ω ↦
      c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) P ∧
    ∫ ω, c (S.worker ω) * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P +
        ∫ ω, c (S.worker ω) * (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P -
        2 * ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ ∂P +
        2 * ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P := by
  let γHatW : (ℕ → Fin M) → ℝ := fun w ↦ hatStepSize w K (S.stepRule w) k
  have hBc : 0 ≤ Bc := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  have hγHat_eq : ∀ ω, γHatW (S.worker ω) = S.γHat K ω k := fun ω ↦ by
    dsimp only [γHatW]; rw [S.γHat_def, hatStepSize_def]
  have hstep : ∀ ω, S.xHat K (k + 1) ω - xStar =
      (S.xHat K k ω - xStar) - S.γHat K ω k • S.g k ω := fun ω ↦ by
    rw [S.xHat_succ_of_pos K hk1 ω]; abel
  have hγHatW_m : Measurable γHatW := S.toHetero.stepRule_hat_measurable K k
  have hγHatW_nn : ∀ w, 0 ≤ γHatW w := fun w ↦ by
    dsimp only [γHatW]; rw [hatStepSize_def]; exact S.stepRule_nonneg _ _
  have hγHatW_le : ∀ w, γHatW w ≤ S.stepBound := fun w ↦ by
    dsimp only [γHatW]; rw [hatStepSize_def]; exact S.stepRule_le _ _
  have hd_curr_L2 : MemLp (fun ω ↦ S.xHat K k ω - xStar) 2 P :=
    (S.xHat_memLp hk1 hkK).sub (memLp_const xStar)
  have hd_curr_sm : StronglyMeasurable (fun ω ↦ S.xHat K k ω - xStar) :=
    (S.xHat_stronglyMeasurable hk1 hkK).sub stronglyMeasurable_const
  have hstep_term_L2 : MemLp (fun ω ↦ S.γHat K ω k • S.g k ω) 2 P :=
    memLp_bdd_smul (S.γHat_measurable K k) S.stepBound_nonneg
      (fun ω ↦ by rw [abs_of_nonneg (S.γHat_nonneg K ω k)]; exact S.γHat_le K ω k)
      (S.g_stronglyMeasurable k) (S.g_memLp k)
  have hd_next_L2 : MemLp (fun ω ↦ S.xHat K (k + 1) ω - xStar) 2 P := by
    rw [funext hstep]; exact hd_curr_L2.sub hstep_term_L2
  have hd_next_sm : StronglyMeasurable (fun ω ↦ S.xHat K (k + 1) ω - xStar) := by
    rw [funext hstep]
    exact hd_curr_sm.sub
      ((S.γHat_measurable K k).stronglyMeasurable.smul (S.g_stronglyMeasurable k))
  have hc_bdd_int : ∀ {Y : Ω → E}, StronglyMeasurable Y → MemLp Y 2 P →
      Integrable (fun ω ↦ c (S.worker ω) * ‖Y ω‖ ^ 2) P := fun hY_sm hY_L2 ↦
    integrable_bdd_mul_nonneg (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _) (fun _ ↦ hc_le _)
      ((memLp_two_iff_integrable_sq_norm hY_sm.aestronglyMeasurable).mp hY_L2) (fun _ ↦ sq_nonneg _)
  have hint_next := hc_bdd_int hd_next_sm hd_next_L2
  have hint_curr := hc_bdd_int hd_curr_sm hd_curr_L2
  obtain ⟨hg_sq_int, hg_rhs_int, hg_sq_le⟩ :=
    S.integral_norm_g_sq_le (c := fun w ↦ c w * (γHatW w) ^ 2) k
      (hc_m.mul ((continuous_pow 2).measurable.comp hγHatW_m))
      (fun w ↦ mul_nonneg (hc_nn w) (sq_nonneg _))
      (fun w ↦ mul_le_mul (hc_le w) (pow_le_pow_left₀ (hγHatW_nn w) (hγHatW_le w) 2)
        (sq_nonneg _) hBc)
  simp_rw [hγHat_eq] at hg_sq_int hg_rhs_int hg_sq_le
  have hc1_m : Measurable (fun w ↦ c w * γHatW w) := hc_m.mul hγHatW_m
  have hc1_abs : ∀ w, |c w * γHatW w| ≤ Bc * S.stepBound := fun w ↦ by
    rw [abs_of_nonneg (mul_nonneg (hc_nn w) (hγHatW_nn w))]
    exact mul_le_mul (hc_le w) (hγHatW_le w) (hγHatW_nn w) hBc
  have hind_xk : ∀ m₀ : Fin M,
      IndepFun (fun ω ↦ (S.x k ω, S.x k ω, S.worker ω)) (S.ξ k m₀) P := fun m₀ ↦
    (S.toHetero.indepFun_x_worker_xi_of_le (le_refl k) m₀).comp
      (measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id
  have hind_cst : ∀ m₀ : Fin M,
      IndepFun (fun ω ↦ (xStar, S.x k ω, S.worker ω)) (S.ξ k m₀) P := fun m₀ ↦ by
    have hconst : Measurable (fun _ : E × (ℕ → Fin M) ↦ xStar) := measurable_const
    exact (S.toHetero.indepFun_x_worker_xi_of_le (le_refl k) m₀).comp
      (hconst.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id
  obtain ⟨hig_x, hif_x, hieq_x⟩ := S.integral_inner_g_eq hind_xk
    (S.x_stronglyMeasurable k) (S.x_memLp k) hc1_m (mul_nonneg hBc S.stepBound_nonneg) hc1_abs
  obtain ⟨hig_c, hif_c, hieq_c⟩ := S.integral_inner_g_eq hind_cst
    stronglyMeasurable_const (memLp_const xStar) hc1_m (mul_nonneg hBc S.stepBound_nonneg) hc1_abs
  simp_rw [hγHat_eq] at hig_x hif_x hieq_x hig_c hif_c hieq_c
  have hlin_sub : ∀ (V : Ω → E),
      (fun ω ↦ c (S.worker ω) * S.γHat K ω k * ⟪V ω, S.x k ω - xStar⟫) =
        fun ω ↦ c (S.worker ω) * S.γHat K ω k * ⟪V ω, S.x k ω⟫ -
          c (S.worker ω) * S.γHat K ω k * ⟪V ω, xStar⟫ := fun V ↦ by
    ext ω; rw [inner_sub_right, mul_sub]
  have hinner1_g_int : Integrable
      (fun ω ↦ c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - xStar⟫) P := by
    rw [hlin_sub]; exact hig_x.sub hig_c
  have hinner1_f_int : Integrable
      (fun ω ↦ c (S.worker ω) * S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫) P := by
    rw [hlin_sub]; exact hif_x.sub hif_c
  have hinner1_eq : ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - xStar⟫ ∂P =
      ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ ∂P := by
    rw [hlin_sub (S.g k), hlin_sub (fun ω ↦ S.gradF (S.x k ω)),
      integral_sub hig_x hig_c, integral_sub hif_x hif_c, hieq_x, hieq_c]
  obtain ⟨hinner2_g_int, _, _⟩ := S.integral_inner_g_x_sub_xHat_eq hk1 hkK
    hc1_m (mul_nonneg hBc S.stepBound_nonneg) hc1_abs
  simp_rw [hγHat_eq] at hinner2_g_int
  refine ⟨hint_next, hint_curr, hg_rhs_int, hinner1_f_int, hinner2_g_int, ?_⟩
  have h12_int : Integrable (fun ω ↦ c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2 +
      c (S.worker ω) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2) P := hint_curr.add hg_sq_int
  have h123_int : Integrable (fun ω ↦ (c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2 +
      c (S.worker ω) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2) -
      2 * (c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - xStar⟫)) P :=
    h12_int.sub (hinner1_g_int.const_mul 2)
  have hpt : (fun ω ↦ c (S.worker ω) * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2) =
      fun ω ↦ ((c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2 +
        c (S.worker ω) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2) -
        2 * (c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - xStar⟫)) +
        2 * (c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) := by
    ext ω
    rw [hstep ω, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (S.γHat_nonneg K ω k),
      mul_pow, inner_smul_right, real_inner_comm (S.g k ω) (S.xHat K k ω - xStar),
      show S.xHat K k ω - xStar = (S.x k ω - xStar) - (S.x k ω - S.xHat K k ω) by abel,
      inner_sub_right]; ring
  have hexp : ∫ ω, c (S.worker ω) * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P =
      ∫ ω, c (S.worker ω) * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P +
        ∫ ω, c (S.worker ω) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2 ∂P -
        2 * ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - xStar⟫ ∂P +
        2 * ∫ ω, c (S.worker ω) * S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P := by
    rw [hpt, integral_add h123_int (hinner2_g_int.const_mul 2),
      integral_sub h12_int (hinner1_g_int.const_mul 2),
      integral_add hint_curr hg_sq_int, integral_const_mul, integral_const_mul]
  linarith [hexp, hinner1_eq, hg_sq_le]

/-- Initial virtual-iterate second-moment bound: for an `L`-smooth convex objective `F` with
global minimizer `xStar` and stepsizes `≤ (4 * M * L)⁻¹`,
`𝔼 ‖x̂_1 - x^*‖^2 ≤ 𝔼 ‖x_0 - x^*‖^2 + σ^2 𝔼 ∑_m γ_{next(1, m)}^2`. -/
theorem expect_norm_xHat_one_sub_sq_le
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L : ℝ} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hL : 0 < L) (hmin : IsMinOn F Set.univ xStar)
    {K : ℕ} (hK : 1 ≤ K)
    (hγ_le : ∀ w k, S.stepRule w k ≤ (4 * (M : ℝ) * L)⁻¹) :
    Integrable (fun ω ↦ ‖S.xHat K 1 ω - xStar‖ ^ 2) P ∧
    Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P ∧
    Integrable (fun ω ↦
      ∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2) P ∧
    ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P +
        S.σ ^ 2 * ∫ ω,
          (∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2) ∂P := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hx0_m : Measurable S.x₀ := S.x₀_stronglyMeasurable.measurable
  have hxHat1_int : Integrable (fun ω ↦ ‖S.xHat K 1 ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      ((S.xHat_stronglyMeasurable le_rfl hK).sub stronglyMeasurable_const).aestronglyMeasurable).mp
      ((S.xHat_memLp le_rfl hK).sub (memLp_const xStar))
  have hx0_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
      (S.x₀_memLp.sub (memLp_const xStar))
  let γ1 : Fin M → (ℕ → Fin M) → ℝ := fun m w ↦ S.stepRule w (nextIter w K 1 m)
  have hγ1_m : ∀ m, Measurable (γ1 m) := fun m ↦ S.toHetero.stepRule_nextIter_measurable K 1 m
  have hγ1_sq_int : ∀ m : Fin M, Integrable (fun ω ↦ (γ1 m (S.worker ω)) ^ 2) P := fun m ↦
    (integrable_bdd_mul_nonneg
      (((continuous_pow 2).measurable.comp (hγ1_m m)).comp S.worker_measurable)
      (fun _ ↦ sq_nonneg _)
      (fun _ ↦ pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2)
      (integrable_const 1) (fun _ ↦ zero_le_one)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have hsum_γ1_sq_int : Integrable (fun ω ↦ ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2) P :=
    integrable_finset_sum_fun _ fun m _ ↦ hγ1_sq_int m
  let sW : (ℕ → Fin M) → ℝ := fun w ↦ ∑ m : Fin M, γ1 m w
  have hsW_m : Measurable sW := Finset.measurable_sum Finset.univ fun m _ ↦ hγ1_m m
  have hsW_nn : ∀ w, 0 ≤ sW w := fun w ↦ Finset.sum_nonneg fun m _ ↦ S.stepRule_nonneg _ _
  have hsW_le : ∀ w, sW w ≤ (M : ℝ) * S.stepBound := fun w ↦ by
    calc ∑ m : Fin M, γ1 m w ≤ ∑ _m : Fin M, S.stepBound :=
          Finset.sum_le_sum fun m _ ↦ S.stepRule_le _ _
      _ = (M : ℝ) * S.stepBound := by simp
  let D₀ : Ω → E := fun ω ↦ (S.x₀ ω - xStar) - sW (S.worker ω) • S.gradF (S.x₀ ω)
  let N₀ : Fin M → Ω → E := fun m ω ↦
    γ1 m (S.worker ω) • (S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω))
  have hdecomp : ∀ ω, S.xHat K 1 ω - xStar = D₀ ω - ∑ m : Fin M, N₀ m ω := by
    intro ω
    rw [S.xHat_one K ω]; dsimp only [D₀, N₀, sW, γ1]; rw [Finset.sum_smul]
    have hsum_split : ∑ m : Fin M,
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) • S.gradSample (S.x₀ ω, S.ξ 0 m ω) =
        (∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) • S.gradF (S.x₀ ω)) +
          ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            (S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← smul_add, add_sub_cancel]
    rw [hsum_split]; abel
  have hgf0_L2 : MemLp (fun ω ↦ S.gradF (S.x₀ ω)) 2 P := by
    have h := S.toHetero.gradFm_x_memLp ⟨0, NeZero.pos M⟩ 0; rw [S.toHetero.x_zero_eq] at h; exact h
  have hD₀_sm : StronglyMeasurable D₀ :=
    (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).sub
      ((hsW_m.comp S.worker_measurable).stronglyMeasurable.smul
        (S.gradF_stronglyMeasurable.comp_measurable hx0_m))
  have hD₀_L2 : MemLp D₀ 2 P :=
    (S.x₀_memLp.sub (memLp_const xStar)).sub
      (memLp_bdd_smul (hsW_m.comp S.worker_measurable)
        (mul_nonneg (Nat.cast_nonneg M) S.stepBound_nonneg)
        (fun ω ↦ by rw [abs_of_nonneg (hsW_nn _)]; exact hsW_le _)
        (S.gradF_stronglyMeasurable.comp_measurable hx0_m) hgf0_L2)
  have hD₀_sq_int : Integrable (fun ω ↦ ‖D₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hD₀_sm.aestronglyMeasurable).mp hD₀_L2
  have hD₀_le : ∀ ω, ‖D₀ ω‖ ^ 2 ≤ ‖S.x₀ ω - xStar‖ ^ 2 := fun ω ↦ by
    set s := sW (S.worker ω)
    have hs_nn : 0 ≤ s := hsW_nn _
    have hs_le : s ≤ (4 * L)⁻¹ := by
      calc s ≤ ∑ _m : Fin M, (4 * (M : ℝ) * L)⁻¹ := Finset.sum_le_sum fun m _ ↦ hγ_le _ _
        _ = (M : ℝ) * (4 * (M : ℝ) * L)⁻¹ := by simp
        _ = (4 * L)⁻¹ := by field_simp [hMpos.ne', hL.ne']
    have hco := inner_grad_sub_ge_inv_mul_norm_sq_of_isMin hconv hsmooth hL hmin (S.x₀ ω)
    change ‖(S.x₀ ω - xStar) - s • S.gradF (S.x₀ ω)‖ ^ 2 ≤ ‖S.x₀ ω - xStar‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs_nn, mul_pow,
      inner_smul_right, real_inner_comm (S.gradF (S.x₀ ω)) (S.x₀ ω - xStar)]
    have h2L : s ≤ 2 * L⁻¹ := hs_le.trans (by
      rw [mul_inv]; have : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le; linarith)
    have h1 := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2 * s)
    have h2 : s ^ 2 * ‖S.gradF (S.x₀ ω)‖ ^ 2 ≤ 2 * s * (L⁻¹ * ‖S.gradF (S.x₀ ω)‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2L hs_nn; nlinarith [sq_nonneg ‖S.gradF (S.x₀ ω)‖]
    linarith
  have hind0 : ∀ m : Fin M, IndepFun (fun ω ↦ (S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := fun m ↦ by
    have h := S.toHetero.indepFun_x_worker_xi_of_le (le_refl 0) m
    rw [S.toHetero.x_zero_eq] at h; exact h
  have hN₀_L2 : ∀ m : Fin M, MemLp (N₀ m) 2 P := fun m ↦ by
    obtain ⟨hδ_L2, _, _⟩ := S.toHetero.memLp_gradSample_of_indep
      ((hind0 m).comp measurable_fst measurable_id) S.x₀_stronglyMeasurable S.x₀_memLp
    exact memLp_bdd_smul ((hγ1_m m).comp S.worker_measurable) S.stepBound_nonneg
      (fun _ ↦ by rw [abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _)
      ((S.gradSample_stronglyMeasurable.comp_measurable (hx0_m.prodMk (S.ξ_measurable 0 m))).sub
        (S.gradF_stronglyMeasurable.comp_measurable hx0_m)) hδ_L2
  have hN_sum_L2 : MemLp (fun ω ↦ ∑ m : Fin M, N₀ m ω) 2 P := by
    refine Finset.univ.induction_on (by simp) fun m s hm ih ↦ ?_
    simp_rw [Finset.sum_insert hm]; exact (hN₀_L2 m).add ih
  have hN_sum_sq_int : Integrable (fun ω ↦ ‖∑ m : Fin M, N₀ m ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hN_sum_L2.aestronglyMeasurable).mp hN_sum_L2
  have hcross_DN : ∀ m : Fin M,
      Integrable (fun ω ↦ ⟪N₀ m ω, D₀ ω⟫) P ∧ ∫ ω, ⟪N₀ m ω, D₀ ω⟫ ∂P = 0 := fun m ↦ by
    refine ⟨MemLp.integrable_inner (𝕜 := ℝ) (hN₀_L2 m) hD₀_L2, ?_⟩
    have hc1_abs : ∀ w, |γ1 m w| ≤ S.stepBound := fun w ↦ by
      rw [abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _
    have hc2_abs : ∀ w, |γ1 m w * sW w| ≤ S.stepBound * ((M : ℝ) * S.stepBound) := fun w ↦ by
      rw [abs_of_nonneg (mul_nonneg (S.stepRule_nonneg _ _) (hsW_nn w))]
      exact mul_le_mul (S.stepRule_le _ _) (hsW_le w) (hsW_nn w) S.stepBound_nonneg
    have hconst : Measurable (fun _ : E × (ℕ → Fin M) ↦ xStar) := measurable_const
    have hi_x : IndepFun (fun ω ↦ (S.x₀ ω, S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
      simpa [Function.comp_def] using
        (hind0 m).comp (measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id
    have hi_c : IndepFun (fun ω ↦ (xStar, S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
      simpa [Function.comp_def] using
        (hind0 m).comp (hconst.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id
    have hi_f : IndepFun (fun ω ↦ (S.gradF (S.x₀ ω), S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
      simpa [Function.comp_def] using (hind0 m).comp
        ((S.gradF_stronglyMeasurable.measurable.comp measurable_fst).prodMk
          (measurable_fst.prodMk measurable_snd)) measurable_id
    obtain ⟨h1_int, hzx⟩ := integral_inner_noise_zero S hi_x
      S.x₀_stronglyMeasurable S.x₀_memLp S.x₀_stronglyMeasurable S.x₀_memLp
      (hγ1_m m) S.stepBound_nonneg hc1_abs
    obtain ⟨h2_int, hzc⟩ := integral_inner_noise_zero S hi_c
      stronglyMeasurable_const (memLp_const xStar) S.x₀_stronglyMeasurable S.x₀_memLp
      (hγ1_m m) S.stepBound_nonneg hc1_abs
    obtain ⟨h3_int, hzf⟩ := integral_inner_noise_zero (c := fun w ↦ γ1 m w * sW w) S hi_f
      (S.gradF_stronglyMeasurable.comp_measurable hx0_m) hgf0_L2
      S.x₀_stronglyMeasurable S.x₀_memLp ((hγ1_m m).mul hsW_m)
      (mul_nonneg S.stepBound_nonneg (mul_nonneg (Nat.cast_nonneg M) S.stepBound_nonneg)) hc2_abs
    have h12_int : Integrable (fun ω ↦
        γ1 m (S.worker ω) * ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω), S.x₀ ω⟫ -
          γ1 m (S.worker ω) * ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω), xStar⟫) P :=
      h1_int.sub h2_int
    have hlin : (fun ω ↦ ⟪N₀ m ω, D₀ ω⟫) = fun ω ↦
        (γ1 m (S.worker ω) * ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω), S.x₀ ω⟫ -
          γ1 m (S.worker ω) * ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω), xStar⟫) -
          (γ1 m (S.worker ω) * sW (S.worker ω)) *
            ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω) - S.gradF (S.x₀ ω), S.gradF (S.x₀ ω)⟫ := by
      ext ω; dsimp only [N₀, D₀]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right, inner_smul_right]
      ring
    rw [hlin, integral_sub h12_int h3_int, integral_sub h1_int h2_int, hzx, hzc, hzf]; ring
  have hcross_NN : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      Integrable (fun ω ↦ ⟪N₀ m₁ ω, N₀ m₂ ω⟫) P ∧ ∫ ω, ⟪N₀ m₁ ω, N₀ m₂ ω⟫ ∂P = 0 :=
    fun m₁ m₂ hne ↦ by
    refine ⟨MemLp.integrable_inner (𝕜 := ℝ) (hN₀_L2 m₁) (hN₀_L2 m₂), ?_⟩
    have hind_g := S.toHetero.indepFun_ite_gradSample_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ (p := 0) (q := 0) (j₁ := 0) (j₂ := 0) (m₁ := m₂) (m₂ := m₁) fun w _ ↦
      ⟨notMem_usedSlots_of_ge w le_rfl m₁, notMem_usedSlots_of_ge w le_rfl m₁,
        fun h ↦ hne (congrArg Prod.snd h)⟩
    have hind_f := S.toHetero.indepFun_ite_gradFm_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ (p := 0) (q := 0) (j₂ := 0) m₂ m₁
      (fun w _ ↦ ⟨notMem_usedSlots_of_ge w le_rfl m₁, notMem_usedSlots_of_ge w le_rfl m₁⟩)
    simp only [↓reduceIte, S.toHetero.x_zero_eq] at hind_g hind_f
    change IndepFun (fun ω ↦ (S.gradSample (S.x₀ ω, S.ξ 0 m₂ ω), S.x₀ ω, S.worker ω)) (S.ξ 0 m₁) P
      at hind_g
    change IndepFun (fun ω ↦ (S.gradF (S.x₀ ω), S.x₀ ω, S.worker ω)) (S.ξ 0 m₁) P at hind_f
    have hc_m : Measurable (fun w ↦ γ1 m₁ w * γ1 m₂ w) := (hγ1_m m₁).mul (hγ1_m m₂)
    have hc_abs : ∀ w, |γ1 m₁ w * γ1 m₂ w| ≤ S.stepBound ^ 2 := fun w ↦ by
      rw [abs_of_nonneg (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _)), sq]
      exact mul_le_mul (S.stepRule_le _ _) (S.stepRule_le _ _)
        (S.stepRule_nonneg _ _) S.stepBound_nonneg
    obtain ⟨_, hg_m2_L2, _⟩ := S.toHetero.memLp_gradSample_of_indep
      ((hind0 m₂).comp measurable_fst measurable_id) S.x₀_stronglyMeasurable S.x₀_memLp
    obtain ⟨hi1, hz1⟩ := integral_inner_noise_zero (c := fun w ↦ γ1 m₁ w * γ1 m₂ w) S hind_g
      (S.gradSample_stronglyMeasurable.comp_measurable (hx0_m.prodMk (S.ξ_measurable 0 m₂)))
      hg_m2_L2 S.x₀_stronglyMeasurable S.x₀_memLp hc_m (sq_nonneg _) hc_abs
    obtain ⟨hi2, hz2⟩ := integral_inner_noise_zero (c := fun w ↦ γ1 m₁ w * γ1 m₂ w) S hind_f
      (S.gradF_stronglyMeasurable.comp_measurable hx0_m) hgf0_L2
      S.x₀_stronglyMeasurable S.x₀_memLp hc_m (sq_nonneg _) hc_abs
    have heq : (fun ω ↦ ⟪N₀ m₁ ω, N₀ m₂ ω⟫) = fun ω ↦
        (γ1 m₁ (S.worker ω) * γ1 m₂ (S.worker ω)) *
          ⟪S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradF (S.x₀ ω),
            S.gradSample (S.x₀ ω, S.ξ 0 m₂ ω)⟫ -
        (γ1 m₁ (S.worker ω) * γ1 m₂ (S.worker ω)) *
          ⟪S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradF (S.x₀ ω), S.gradF (S.x₀ ω)⟫ := by
      ext ω; dsimp only [N₀]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_right]; ring
    rw [heq, integral_sub hi1 hi2, hz1, hz2, sub_zero]
  have hdiag_N : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖N₀ m ω‖ ^ 2) P ∧
      ∫ ω, ‖N₀ m ω‖ ^ 2 ∂P ≤ ∫ ω, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P := fun m ↦ by
    have hN₀_sq_int : Integrable (fun ω ↦ ‖N₀ m ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hN₀_L2 m).aestronglyMeasurable).mp (hN₀_L2 m)
    refine ⟨hN₀_sq_int, ?_⟩
    let ψ : (E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
      (γ1 m q.1.2) ^ 2 * ‖S.gradSample (q.1.1, q.2) - S.gradF q.1.1‖ ^ 2
    have hψ_m : Measurable ψ :=
      (((continuous_pow 2).measurable.comp (hγ1_m m)).comp (measurable_snd.comp measurable_fst)).mul
        ((continuous_pow 2).measurable.comp
          ((S.gradSample_stronglyMeasurable.comp_measurable
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            (S.gradF_stronglyMeasurable.comp_measurable
              (measurable_fst.comp measurable_fst))).norm.measurable)
    have hψ_eq : (fun ω ↦ ψ ((S.x₀ ω, S.worker ω), S.ξ 0 m ω)) = fun ω ↦ ‖N₀ m ω‖ ^ 2 := by
      ext ω; dsimp only [ψ, N₀]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hle := indepFun_integral_comp_le (hind0 m) (hx0_m.prodMk S.worker_measurable)
      (S.ξ_measurable 0 m) hψ_m
      (hN₀_sq_int.congr (Filter.Eventually.of_forall fun ω ↦ (congrFun hψ_eq ω).symm))
      (φ := fun y : E × (ℕ → Fin M) ↦ (γ1 m y.2) ^ 2 * S.σ ^ 2)
      ((hγ1_sq_int m).mul_const (S.σ ^ 2)) fun y ↦ by
        dsimp only [ψ]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (S.gradSample_variance_le 0 m y.1).2 (sq_nonneg _)
    rwa [hψ_eq] at hle
  refine ⟨hxHat1_int, hx0_int, hsum_γ1_sq_int, ?_⟩
  have hN_sum_le : ∫ ω, ‖∑ m : Fin M, N₀ m ω‖ ^ 2 ∂P ≤
      S.σ ^ 2 * ∫ ω, (∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2) ∂P := by
    have hexp_N : (fun ω ↦ ‖∑ m : Fin M, N₀ m ω‖ ^ 2) = fun ω ↦
        (∑ m : Fin M, ‖N₀ m ω‖ ^ 2) +
          ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪N₀ m₁ ω, N₀ m₂ ω⟫ := by
      ext ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), real_inner_self_eq_norm_sq]
    have hcross_tot_int : Integrable
        (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪N₀ m₁ ω, N₀ m₂ ω⟫) P :=
      integrable_finset_sum_fun _ fun m₁ _ ↦
        integrable_finset_sum_fun _ fun m₂ hm₂ ↦
          (hcross_NN m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
    rw [hexp_N, integral_add (integrable_finset_sum_fun _ fun m _ ↦ (hdiag_N m).1) hcross_tot_int,
      integral_finset_sum_eq _ fun m _ ↦ (hdiag_N m).1,
      integral_finset_sum_eq _ fun m₁ _ ↦
        integrable_finset_sum_fun _ fun m₂ hm₂ ↦
          (hcross_NN m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
    have hz : ∑ m₁ : Fin M, ∫ ω, (∑ m₂ ∈ Finset.univ.erase m₁, ⟪N₀ m₁ ω, N₀ m₂ ω⟫) ∂P = 0 :=
      Finset.sum_eq_zero fun m₁ _ ↦ by
        rw [integral_finset_sum_eq _ fun m₂ hm₂ ↦
          (hcross_NN m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
        exact Finset.sum_eq_zero fun m₂ hm₂ ↦
          (hcross_NN m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).2
    rw [hz, add_zero]
    calc ∑ m : Fin M, ∫ ω, ‖N₀ m ω‖ ^ 2 ∂P
        ≤ ∑ m : Fin M, ∫ ω, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P :=
          Finset.sum_le_sum fun m _ ↦ (hdiag_N m).2
      _ = S.σ ^ 2 * ∫ ω, (∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2) ∂P := by
          rw [← integral_finset_sum_eq _ fun m _ ↦ (hγ1_sq_int m).mul_const (S.σ ^ 2),
            ← integral_const_mul]
          congr 1; ext ω; rw [← Finset.sum_mul, mul_comm]
  have hcross_sum_int : Integrable (fun ω ↦ ∑ m : Fin M, ⟪N₀ m ω, D₀ ω⟫) P :=
    integrable_finset_sum_fun _ fun m _ ↦ (hcross_DN m).1
  have hcross_sum_zero : ∫ ω, (∑ m : Fin M, ⟪N₀ m ω, D₀ ω⟫) ∂P = 0 := by
    rw [integral_finset_sum_eq _ fun m _ ↦ (hcross_DN m).1]
    exact Finset.sum_eq_zero fun m _ ↦ (hcross_DN m).2
  have hDN_int : Integrable (fun ω ↦ ‖D₀ ω‖ ^ 2 + ‖∑ m : Fin M, N₀ m ω‖ ^ 2) P :=
    hD₀_sq_int.add hN_sum_sq_int
  have hpt : (fun ω ↦ ‖S.xHat K 1 ω - xStar‖ ^ 2) = fun ω ↦
      (‖D₀ ω‖ ^ 2 + ‖∑ m : Fin M, N₀ m ω‖ ^ 2) - 2 * ∑ m : Fin M, ⟪N₀ m ω, D₀ ω⟫ := by
    ext ω
    rw [hdecomp ω, norm_sub_sq_real, real_inner_comm (∑ m : Fin M, N₀ m ω) (D₀ ω), sum_inner]
    ring
  have hexp : ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖D₀ ω‖ ^ 2 ∂P + ∫ ω, ‖∑ m : Fin M, N₀ m ω‖ ^ 2 ∂P := by
    rw [hpt, integral_sub hDN_int (hcross_sum_int.const_mul 2),
      integral_add hD₀_sq_int hN_sum_sq_int, integral_const_mul, hcross_sum_zero, mul_zero,
      sub_zero]
  linarith [hexp, integral_mono hD₀_sq_int hx0_int hD₀_le, hN_sum_le]

end VirtualHelpers

/-! ### 3. Delay-adaptive smooth convex stepsize, drift bound, stepsize lower bound, and rate -/

/-- Delay-adaptive stepsize rule `min (1 / (4 * L * τ_K(k))) (min (1 / (4 * M * L)) (B / (σ * √K)))`
for smooth convex Asynchronous SGD. -/
noncomputable def smoothConvexStepRule {M : ℕ} [NeZero M] (K : ℕ) (L B σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) : ℝ :=
  min (1 / (4 * L * (truncDelay w K k : ℝ)))
    (min (1 / (4 * (M : ℝ) * L)) (B / (σ * Real.sqrt (K : ℝ))))

/-- Defining formula for `smoothConvexStepRule`. -/
theorem smoothConvexStepRule_def {M : ℕ} [NeZero M] (K : ℕ) (L B σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) :
    smoothConvexStepRule K L B σ w k =
      min (1 / (4 * L * (truncDelay w K k : ℝ)))
        (min (1 / (4 * (M : ℝ) * L)) (B / (σ * Real.sqrt (K : ℝ)))) := by
  unfold smoothConvexStepRule; rfl

/-- Measurability of `w ↦ truncDelay w K k` on `ℕ → Fin M`. -/
theorem truncDelay_comp_measurable {M : ℕ} [NeZero M] (K k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ truncDelay w K k) := by
  have hp : Measurable (fun w : ℕ → Fin M ↦ prevIter w k (extWorker w K k)) := by
    have hfn : (fun w : ℕ → Fin M ↦ prevIter w k (extWorker w K k)) =
        fun w ↦ ∑ m : Fin M, if extWorker w K k = m then prevIter w k m else 0 := by
      ext w; rw [Finset.sum_ite_eq]; simp
    rw [hfn]
    refine Finset.measurable_sum _ fun m _ ↦ ?_
    exact Measurable.ite
      (measurableSet_eq_fun (HeteroAsyncSGDModel.extWorker_comp_measurable K k) measurable_const)
      (HeteroAsyncSGDModel.prevIter_comp_measurable k m) measurable_const
  have hp_ext : Measurable (fun w : ℕ → Fin M ↦
      prevIter (extWorker w K) k (extWorker w K k)) := by
    have hcomp : Measurable (fun w : ℕ → Fin M ↦ extWorker w K) :=
      measurable_pi_iff.mpr fun j ↦ HeteroAsyncSGDModel.extWorker_comp_measurable K j
    have hidem : ∀ w : ℕ → Fin M, extWorker (extWorker w K) K k = extWorker w K k := by
      intro w; by_cases hk : k ≤ K
      · simp [hk]
      · rw [extWorker_def, extWorker_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    simpa [Function.comp_def, hidem] using hp.comp hcomp
  rw [funext fun w ↦ truncDelay_def w K k]
  exact measurable_const.max (measurable_const.sub hp_ext)

/-- Measurability of `w ↦ smoothConvexStepRule K L B σ w k`. -/
theorem smoothConvexStepRule_measurable {M : ℕ} [NeZero M] (K : ℕ) (L B σ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ smoothConvexStepRule K L B σ w k) := by
  have hτ : Measurable (fun w : ℕ → Fin M ↦ (truncDelay w K k : ℝ)) :=
    (measurable_of_countable fun n : ℕ ↦ (n : ℝ)).comp (truncDelay_comp_measurable K k)
  rw [funext fun w ↦ smoothConvexStepRule_def K L B σ w k]
  exact (measurable_const.div (measurable_const.mul hτ)).min measurable_const

/-- Nonnegativity of `smoothConvexStepRule` for `0 ≤ L`, `0 ≤ B`, `0 ≤ σ`. -/
theorem smoothConvexStepRule_nonneg {M : ℕ} [NeZero M] (K : ℕ) {L B σ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (w : ℕ → Fin M) (k : ℕ) :
    0 ≤ smoothConvexStepRule K L B σ w k := by
  rw [smoothConvexStepRule_def]
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

/-- Upper bounds on `smoothConvexStepRule`. -/
theorem smoothConvexStepRule_le {M : ℕ} [NeZero M] (K : ℕ) (L B σ : ℝ) (w : ℕ → Fin M) (k : ℕ) :
    smoothConvexStepRule K L B σ w k ≤ 1 / (4 * L * (truncDelay w K k : ℝ)) ∧
    smoothConvexStepRule K L B σ w k ≤ 1 / (4 * (M : ℝ) * L) ∧
    smoothConvexStepRule K L B σ w k ≤ B / (σ * Real.sqrt (K : ℝ)) := by
  rw [smoothConvexStepRule_def]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Lower bound `(2 * K / 3) * γmin ≤ ∑_{k=1}^K hatStepSize w K γ k` whenever `γ n ≥ 0` everywhere
and `γ n ≥ γmin ≥ 0` on all steps with `truncDelay w K n ≤ 3 * M` (reused in both smooth convex
and smooth strongly convex stepsize lower bounds). -/
theorem sum_hatStepSize_ge_two_thirds_of_small_delay
    {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K) {γ : ℕ → ℝ} {γmin : ℝ}
    (hγ_nn : ∀ n, 0 ≤ γ n) (hγmin_nn : 0 ≤ γmin)
    (hsmall : ∀ n, truncDelay w K n ≤ 3 * M → γmin ≤ γ n) :
    (2 * (K : ℝ) / 3) * γmin ≤ ∑ k ∈ Finset.Icc 1 K, hatStepSize w K γ k := by
  classical
  rw [sum_hatStepSize_eq_completed_add_active w hK]
  set C1 := (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter w n (w n) ∧ iterDelay w n ≤ 3 * M)
  set C2 := Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter w K m ∧ workerDelay w K m ≤ 3 * M)
  have h1 : (C1.card : ℝ) * γmin ≤
      ∑ n ∈ (Finset.Ico 1 K).filter (fun n ↦ 0 < prevIter w n (w n)), γ n := by
    calc (C1.card : ℝ) * γmin = ∑ _n ∈ C1, γmin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ C1, γ n := Finset.sum_le_sum fun n hn ↦ by
          simp only [C1, Finset.mem_filter, Finset.mem_Ico] at hn
          exact hsmall n (by rw [truncDelay_eq_iterDelay w hn.1.1 hn.1.2.le]; exact hn.2.2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ by simp only [C1, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
          (fun n _ _ ↦ hγ_nn n)
  have h2 : (C2.card : ℝ) * γmin ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ 0 < prevIter w K m), γ (nextIter w K K m) := by
    calc (C2.card : ℝ) * γmin = ∑ _m ∈ C2, γmin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ C2, γ (nextIter w K K m) := Finset.sum_le_sum fun m hm ↦ by
          simp only [C2, Finset.mem_filter] at hm
          exact hsmall _ (by rw [truncDelay_nextIter_horizon w hK hm.2.1]; exact hm.2.2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by simp only [C2, Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
          (fun m _ _ ↦ hγ_nn _)
  have h3 : γmin ≤ hatStepSize w K γ K := by
    rw [hatStepSize_def]
    exact hsmall _ (by rw [truncDelay_nextIter_succ_self w hK]; have := NeZero.pos M; omega)
  have hcard : K - 1 - min (K / 3) (K - 3 * M) ≤ C1.card + C2.card :=
    card_completed_add_active_small_delay_ge w hK
  have hcount_real : 2 * (K : ℝ) / 3 ≤ (C1.card : ℝ) + (C2.card : ℝ) + 1 := by
    have hcast : 2 * (K : ℝ) ≤ 3 * ((C1.card : ℝ) + (C2.card : ℝ) + 1) := by
      exact_mod_cast (show 2 * K ≤ 3 * (C1.card + C2.card + 1) by omega)
    linarith
  linarith [h1, h2, h3, mul_le_mul_of_nonneg_right hcount_real hγmin_nn]

private theorem smooth_convex_stepsize_lower_bound_sharp
    {M : ℕ} [NeZero M] {K : ℕ} (hK : 1 ≤ K)
    {L B σ : ℝ} (hL : 0 < L) (hB : 0 < B) (hσ : 0 < σ) (w : ℕ → Fin M) :
    min ((K : ℝ) / (18 * (M : ℝ) * L)) (2 * B * Real.sqrt (K : ℝ) / (3 * σ)) ≤
      ∑ k ∈ Finset.Icc 1 K, hatStepSize w K (smoothConvexStepRule K L B σ w) k := by
  let γmin := min (1 / (12 * (M : ℝ) * L)) (B / (σ * Real.sqrt (K : ℝ)))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrtK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hle := sum_hatStepSize_ge_two_thirds_of_small_delay (γmin := γmin) w hK
    (smoothConvexStepRule_nonneg K hL.le hB.le hσ.le w)
    (le_min (by positivity) (by positivity)) fun n hn ↦ by
      rw [smoothConvexStepRule_def]; dsimp only [γmin]
      refine le_min ?_ (le_min ?_ (min_le_right _ _))
      · refine (min_le_left _ _).trans ?_
        have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
        have hτ_le : (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hn
        rw [one_div_le_one_div (by positivity) (by positivity)]; nlinarith
      · refine (min_le_left _ _).trans ?_
        rw [one_div_le_one_div (by positivity) (by positivity)]; linarith [mul_pos hMpos hL]
  have hmin_prod : (2 * (K : ℝ) / 3) * γmin =
      min ((K : ℝ) / (18 * (M : ℝ) * L)) (2 * B * Real.sqrt (K : ℝ) / (3 * σ)) := by
    dsimp only [γmin]
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ) / 3)]
    congr 1
    · ring
    · calc 2 * (K : ℝ) / 3 * (B / (σ * Real.sqrt (K : ℝ)))
          = 2 * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) / 3 * (B / (σ * Real.sqrt (K : ℝ))) := by
              rw [Real.mul_self_sqrt hKpos.le]
        _ = 2 * B * Real.sqrt (K : ℝ) / (3 * σ) := by field_simp [hσ.ne', hsqrtK.ne']
  linarith

/-- Pathwise lower bound on the sum of future stepsizes `∑_{k=1}^K γ̂_k` in the smooth convex
setting (`M ≤ K`, `0 < L`, `0 < B`, `0 < σ`):
`min (K / (36 * M * L)) (B * √K / (3 * σ)) ≤ ∑_{k=1}^K γ̂_k`. -/
theorem smooth_convex_stepsize_lower_bound
    {M : ℕ} [NeZero M] {K : ℕ} (hMK : M ≤ K)
    {L B σ : ℝ} (hL : 0 < L) (hB : 0 < B) (hσ : 0 < σ) (w : ℕ → Fin M) :
    min ((K : ℝ) / (36 * (M : ℝ) * L)) (B * Real.sqrt (K : ℝ) / (3 * σ)) ≤
      ∑ k ∈ Finset.Icc 1 K, hatStepSize w K (smoothConvexStepRule K L B σ w) k := by
  have hK : 1 ≤ K := le_trans (Nat.succ_le_of_lt (NeZero.pos M)) hMK
  refine le_trans (min_le_min ?_ ?_) (smooth_convex_stepsize_lower_bound_sharp hK hL hB hσ w)
  · have : (0 : ℝ) ≤ (K : ℝ) / (36 * (M : ℝ) * L) := by positivity
    linarith [show (K : ℝ) / (18 * (M : ℝ) * L) = 2 * ((K : ℝ) / (36 * (M : ℝ) * L)) by ring]
  · have : (0 : ℝ) ≤ B * Real.sqrt (K : ℝ) / (3 * σ) := by positivity
    linarith [show 2 * B * Real.sqrt (K : ℝ) / (3 * σ) =
      2 * (B * Real.sqrt (K : ℝ) / (3 * σ)) by ring]

section SmoothConvexMain

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- In-flight inner-product drift bound for smooth convex Asynchronous SGD:
`𝔼 [2 ∑_{k=1}^K γ̂_k ⟪g_k, x_k - x̂_k⟫] ≤ B^2 / 16 + 𝔼 [∑_{k=1}^K γ̂_k (F(x_k) - F^*)]`. -/
theorem smooth_convex_zeta_bound
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L B : ℝ} {xStar : E} {K : ℕ}
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF) (hL : 0 < L)
    (hmin : IsMinOn F Set.univ xStar) (hK : 1 ≤ K)
    (hB_init : ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2)
    (hstep : S.stepRule = smoothConvexStepRule K L B S.σ) :
    Integrable (fun ω ↦
      2 * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) P ∧
    Integrable (fun ω ↦
      ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) P ∧
    ∫ ω, (2 * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) ∂P ≤
      B ^ 2 / 16 +
        ∫ ω, (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ_delay : ∀ w n, S.stepRule w n ≤ 1 / (4 * L * (truncDelay w K n : ℝ)) := fun w n ↦ by
    rw [hstep]; exact (smoothConvexStepRule_le K L B S.σ w n).1
  have hγ_M : ∀ w n, S.stepRule w n ≤ 1 / (4 * (M : ℝ) * L) := fun w n ↦ by
    rw [hstep]; exact (smoothConvexStepRule_le K L B S.σ w n).2.1
  have hstep1 : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) P ∧
      Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P ∧
      2 * ∫ ω, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P ≤
        ∫ ω, (∑ m ∈ Finset.univ.erase (S.worker ω k),
          ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ∂P := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have hc_m : Measurable (fun w ↦ hatStepSize w K (S.stepRule w) k) :=
      S.toHetero.stepRule_hat_measurable K k
    have hc_abs : ∀ w, |hatStepSize w K (S.stepRule w) k| ≤ S.stepBound := fun w ↦ by
      rw [hatStepSize_def, abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _
    obtain ⟨hg_int, _, heq1⟩ :=
      S.integral_inner_g_x_sub_xHat_eq hk1 hkK hc_m S.stepBound_nonneg hc_abs
    have hγHat_eq : ∀ ω, hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k = S.γHat K ω k :=
      fun ω ↦ by rw [S.γHat_def, hatStepSize_def]
    simp_rw [hγHat_eq] at hg_int heq1
    have hstep2_m : ∀ m : Fin M,
        Integrable (fun ω ↦ if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω)⟫ else 0) P ∧
        Integrable (fun ω ↦ if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradF (S.x (prevIter (S.worker ω) k m) ω)⟫ else 0) P ∧
        Integrable (fun ω ↦ if S.worker ω k ≠ m then
          (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 else 0) P ∧
        ∫ ω, (if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω)⟫ else 0) ∂P =
        ∫ ω, (if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradF (S.x (prevIter (S.worker ω) k m) ω)⟫ else 0) ∂P := by
      intro m
      have hterm_p : ∀ p ∈ Finset.range k,
          let cond : (ℕ → Fin M) → Prop := fun w ↦ w k ≠ m ∧ prevIter w k m = p
          Integrable (fun ω ↦ if cond (S.worker ω) then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradSample (S.x p ω, S.ξ p m ω), S.gradF (S.x k ω)⟫ else 0) P ∧
          Integrable (fun ω ↦ if cond (S.worker ω) then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradF (S.x p ω), S.gradF (S.x k ω)⟫ else 0) P ∧
          Integrable (fun ω ↦ if cond (S.worker ω) then
            (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                ‖S.gradF (S.x p ω)‖ ^ 2 else 0) P ∧
          ∫ ω, (if cond (S.worker ω) then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradSample (S.x p ω, S.ξ p m ω), S.gradF (S.x k ω)⟫ else 0) ∂P =
          ∫ ω, (if cond (S.worker ω) then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradF (S.x p ω), S.gradF (S.x k ω)⟫ else 0) ∂P := by
        intro p _ cond
        have hcond_m : MeasurableSet {w | cond w} :=
          (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
            (measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k m)
              measurable_const)
        have hdisj : ∀ w, cond w → (p, m) ∉ usedSlots w k ∧ (p, m) ∉ usedSlots w p := by
          rintro w ⟨hne, rfl⟩
          exact ⟨prevIter_notMem_usedSlots_of_ne w hne.symm, notMem_usedSlots_of_ge w le_rfl m⟩
        have hind := S.toHetero.indepFun_ite_gradFm_x_worker_xi hcond_m m m hdisj
        let cp : (ℕ → Fin M) → ℝ := fun w ↦
          if cond w then hatStepSize w K (S.stepRule w) k * S.stepRule w (nextIter w K k m) else 0
        have hcp_m : Measurable cp := Measurable.ite hcond_m
          (hc_m.mul (S.toHetero.stepRule_nextIter_measurable K k m)) measurable_const
        have hcp_abs : ∀ w, |cp w| ≤ S.stepBound ^ 2 := fun w ↦ by
          dsimp only [cp]; split_ifs
          · rw [hatStepSize_def,
              abs_of_nonneg (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _)), sq]
            exact mul_le_mul (S.stepRule_le _ _) (S.stepRule_le _ _)
              (S.stepRule_nonneg _ _) S.stepBound_nonneg
          · rw [abs_zero]; exact sq_nonneg _
        let Uk : Ω → E := fun ω ↦ if cond (S.worker ω) then S.gradF (S.x k ω) else S.x₀ ω
        let Xp : Ω → E := fun ω ↦ if cond (S.worker ω) then S.x p ω else S.x₀ ω
        have hcΩ : MeasurableSet {ω | cond (S.worker ω)} := S.worker_measurable hcond_m
        have hUk_sm : StronglyMeasurable Uk :=
          (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable k)).ite hcΩ
            S.x₀_stronglyMeasurable
        have hXp_sm : StronglyMeasurable Xp :=
          (S.x_stronglyMeasurable p).ite hcΩ S.x₀_stronglyMeasurable
        have hfk_L2 : MemLp (fun ω ↦ S.gradF (S.x k ω)) 2 P := S.toHetero.gradFm_x_memLp m k
        have hUk_L2 : MemLp Uk 2 P :=
          (hfk_L2.norm.add S.x₀_memLp.norm).of_le hUk_sm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              change ‖Uk ω‖ ≤ |‖S.gradF (S.x k ω)‖ + ‖S.x₀ ω‖|; dsimp only [Uk]; split_ifs
              · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
              · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
        have hXp_L2 : MemLp Xp 2 P :=
          ((S.x_memLp p).norm.add S.x₀_memLp.norm).of_le hXp_sm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              change ‖Xp ω‖ ≤ |‖S.x p ω‖ + ‖S.x₀ ω‖|; dsimp only [Xp]; split_ifs
              · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
              · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
        obtain ⟨hi1, hi2, _, heqp⟩ := S.toHetero.integral_inner_gradSample_sub_eq_zero hind
          hUk_sm hUk_L2 hXp_sm hXp_L2 hcp_m (sq_nonneg _) hcp_abs
        change Integrable (fun ω ↦ cp (S.worker ω) * ⟪S.gradSample (Xp ω, S.ξ p m ω), Uk ω⟫) P
          at hi1
        change Integrable (fun ω ↦ cp (S.worker ω) * ⟪S.gradF (Xp ω), Uk ω⟫) P at hi2
        change ∫ ω, cp (S.worker ω) * ⟪S.gradSample (Xp ω, S.ξ p m ω), Uk ω⟫ ∂P =
          ∫ ω, cp (S.worker ω) * ⟪S.gradF (Xp ω), Uk ω⟫ ∂P at heqp
        have heq_g : (fun ω ↦ cp (S.worker ω) * ⟪S.gradSample (Xp ω, S.ξ p m ω), Uk ω⟫) =
            fun ω ↦ if cond (S.worker ω) then
              S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
                ⟪S.gradSample (S.x p ω, S.ξ p m ω), S.gradF (S.x k ω)⟫ else 0 := by
          ext ω; dsimp only [cp, Uk, Xp]; rw [hγHat_eq ω]; split_ifs <;> simp
        have heq_f : (fun ω ↦ cp (S.worker ω) * ⟪S.gradF (Xp ω), Uk ω⟫) =
            fun ω ↦ if cond (S.worker ω) then
              S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
                ⟪S.gradF (S.x p ω), S.gradF (S.x k ω)⟫ else 0 := by
          ext ω; dsimp only [cp, Uk, Xp]; rw [hγHat_eq ω]; split_ifs <;> simp
        rw [heq_g] at hi1 heqp; rw [heq_f] at hi2 heqp
        have hsq_k_int : Integrable (fun ω ↦ ‖S.gradF (S.x k ω)‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm hfk_L2.aestronglyMeasurable).mp hfk_L2
        have hfp_L2 : MemLp (fun ω ↦ S.gradF (S.x p ω)) 2 P := S.toHetero.gradFm_x_memLp m p
        have hsq_p_int : Integrable (fun ω ↦ ‖S.gradF (S.x p ω)‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm hfp_L2.aestronglyMeasurable).mp hfp_L2
        have hi3 : Integrable (fun ω ↦ if cond (S.worker ω) then
            (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                ‖S.gradF (S.x p ω)‖ ^ 2 else 0) P := by
          refine ((hsq_k_int.add hsq_p_int).const_mul (S.stepBound ^ 2)).mono' ?_
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          · refine (Measurable.ite hcΩ ?_ measurable_const).aestronglyMeasurable
            have hm1 := ((continuous_pow 2).measurable.comp (S.γHat_measurable K k)).mul
              ((continuous_pow 2).measurable.comp
                (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable k)).norm.measurable)
            have hm2 := ((continuous_pow 2).measurable.comp
              ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable)).mul
              ((continuous_pow 2).measurable.comp
                (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p)).norm.measurable)
            exact hm1.add hm2
          · dsimp only [Pi.add_apply]; split_ifs
            · rw [Real.norm_of_nonneg (by positivity)]
              have h1 := pow_le_pow_left₀ (S.γHat_nonneg K ω k) (S.γHat_le K ω k) 2
              have h2 := pow_le_pow_left₀
                (S.stepRule_nonneg (S.worker ω) (nextIter (S.worker ω) K k m))
                (S.stepRule_le _ _) 2
              nlinarith [sq_nonneg ‖S.gradF (S.x k ω)‖, sq_nonneg ‖S.gradF (S.x p ω)‖]
            · rw [norm_zero]; positivity
        exact ⟨hi1, hi2, hi3, heqp⟩
      have hsplit_p : ∀ (f : ℕ → Ω → ℝ),
          (fun ω ↦ if S.worker ω k ≠ m then f (prevIter (S.worker ω) k m) ω else 0) =
          fun ω ↦ ∑ p ∈ Finset.range k,
            if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then f p ω else 0 := fun f ↦ by
        ext ω; rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
        · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
        · intro p _ hpne; simp [hpne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
      have hcomm1 : (fun ω ↦ if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω)⟫ else 0) =
          fun ω ↦ ∑ p ∈ Finset.range k, if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradSample (S.x p ω, S.ξ p m ω), S.gradF (S.x k ω)⟫ else 0 := by
        rw [← hsplit_p]; ext ω; rw [real_inner_comm]
      have hcomm2 : (fun ω ↦ if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradF (S.x (prevIter (S.worker ω) k m) ω)⟫ else 0) =
          fun ω ↦ ∑ p ∈ Finset.range k, if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
            S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
              ⟪S.gradF (S.x p ω), S.gradF (S.x k ω)⟫ else 0 := by
        rw [← hsplit_p]; ext ω; rw [real_inner_comm]
      have hs3 := hsplit_p fun p ω ↦ (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * ‖S.gradF (S.x p ω)‖ ^ 2
      rw [hcomm1, hcomm2, hs3]
      refine ⟨integrable_finset_sum_fun _ fun p hp ↦ (hterm_p p hp).1,
        integrable_finset_sum_fun _ fun p hp ↦ (hterm_p p hp).2.1,
        integrable_finset_sum_fun _ fun p hp ↦ (hterm_p p hp).2.2.1, ?_⟩
      rw [integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).1,
        integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).2.1]
      exact Finset.sum_congr rfl fun p hp ↦ (hterm_p p hp).2.2.2
    have hexpand_gf : ∀ ω, S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ =
        ∑ m : Fin M, if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω)⟫ else 0 := fun ω ↦ by
      have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
        (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
      rw [S.x_def k ω, S.xHat_def K k ω, hdiff, ← S.x_def k ω, inner_sum, Finset.mul_sum]
      simp_rw [← S.x_def, S.toHetero_oracle, inner_smul_right]
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    have hrhs_erase : (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
        fun ω ↦ ∑ m : Fin M, if S.worker ω k ≠ m then
          (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 else 0 := by
      ext ω; rw [← Finset.sum_filter]; congr 1; ext m; simp [ne_comm]
    have hsum_int3 := integrable_finset_sum_fun Finset.univ fun m _ ↦ (hstep2_m m).2.2.1
    refine ⟨hg_int, by rwa [hrhs_erase], ?_⟩
    rw [heq1, hrhs_erase]
    have heq2 : ∫ ω, S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ ∂P =
        ∫ ω, (∑ m : Fin M, if S.worker ω k ≠ m then
          S.γHat K ω k * S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradF (S.x (prevIter (S.worker ω) k m) ω)⟫ else 0) ∂P := by
      simp_rw [hexpand_gf]
      rw [integral_finset_sum_eq _ fun m _ ↦ (hstep2_m m).1,
        integral_finset_sum_eq _ fun m _ ↦ (hstep2_m m).2.1]
      exact Finset.sum_congr rfl fun m _ ↦ (hstep2_m m).2.2.2
    rw [heq2, ← integral_const_mul]
    refine integral_mono
      ((integrable_finset_sum_fun Finset.univ fun m _ ↦ (hstep2_m m).2.1).const_mul 2) hsum_int3
      fun ω ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs
    · set u := S.γHat K ω k • S.gradF (S.x k ω)
      set v := S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        S.gradF (S.x (prevIter (S.worker ω) k m) ω)
      have hu : ‖u‖ ^ 2 = (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 := by
        dsimp only [u]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hv : ‖v‖ ^ 2 = (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 := by
        dsimp only [v]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hinner : 2 * ⟪u, v⟫ = 2 * (S.γHat K ω k *
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) *
            ⟪S.gradF (S.x k ω), S.gradF (S.x (prevIter (S.worker ω) k m) ω)⟫) := by
        dsimp only [u, v]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      linarith [two_mul_inner_eq_norm_sq_add_sub u v, hu, hv, hinner, sq_nonneg ‖u - v‖]
    · simp
  have hF_term_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ S.γHat K ω k * (F (S.x k ω) - F xStar)) P := fun k _ ↦
    integrable_bdd_mul_nonneg (S.γHat_measurable K k) (fun ω ↦ S.γHat_nonneg K ω k)
      (fun ω ↦ S.γHat_le K ω k)
      (integrable_sub_of_hasLipschitzGrad hsmooth hmin (S.x_stronglyMeasurable k) (S.x_memLp k))
      (fun _ ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
  have hlhs_sum_int := integrable_finset_sum_fun _ fun k hk ↦ (hstep1 k hk).1
  have hrhs_F_int := integrable_finset_sum_fun _ hF_term_int
  have hquad_sum_int := integrable_finset_sum_fun _ fun k hk ↦ (hstep1 k hk).2.1
  have hx0_sq_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
      (S.x₀_memLp.sub (memLp_const xStar))
  refine ⟨hlhs_sum_int.const_mul 2, hrhs_F_int, ?_⟩
  have hpt_quad : ∀ ω,
      (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ≤
      ‖S.x₀ ω - xStar‖ ^ 2 / 16 +
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar) := fun ω ↦ by
    set w := S.worker ω
    have hsplit_sum : (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (w k),
        ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
          (S.stepRule w (nextIter w K k m)) ^ 2 * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2)) =
        (∑ k ∈ Finset.Icc 1 K, ∑ _m ∈ Finset.univ.erase (w k),
          (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2) +
        (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (w k),
          1 * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2 *
            (S.stepRule w (nextIter w K k m)) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hpart1 : (∑ k ∈ Finset.Icc 1 K, ∑ _m ∈ Finset.univ.erase (w k),
        (S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2) ≤
        (1 / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase (w k)).card : ℝ) ≤ (M : ℝ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        exact_mod_cast Nat.sub_le M 1
      have hγ_le_M : S.γHat K ω k ≤ 1 / (4 * (M : ℝ) * L) := by rw [S.γHat_def]; exact hγ_M w _
      have hγ_nn : 0 ≤ S.γHat K ω k := S.γHat_nonneg K ω k
      have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
      have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
      have h1 : ((Finset.univ.erase (w k)).card : ℝ) *
          ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2) ≤
          (M : ℝ) * ((S.γHat K ω k) ^ 2 * (2 * L * (F (S.x k ω) - F xStar))) :=
        (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsm (sq_nonneg _)) (Nat.cast_nonneg M))
      have h2 : (M : ℝ) * (S.γHat K ω k) ^ 2 * (2 * L) ≤ (1 / 2) * S.γHat K ω k := by
        have hmul := mul_le_mul_of_nonneg_left hγ_le_M
          (by positivity : 0 ≤ 2 * (M : ℝ) * L * S.γHat K ω k)
        have hrhs : 2 * (M : ℝ) * L * S.γHat K ω k * (1 / (4 * (M : ℝ) * L)) =
            (1 / 2) * S.γHat K ω k := by field_simp [hMpos.ne', hL.ne']; ring
        nlinarith [hmul, hrhs]
      nlinarith [h1, mul_le_mul_of_nonneg_right h2 hF_nn]
    have hlem10 := sum_worker_delay_product_eq w K (fun _ ↦ (1 : ℝ))
      (fun j ↦ ‖S.gradF (S.x j ω)‖ ^ 2) (fun n ↦ (S.stepRule w n) ^ 2)
    have hpart2_init : ‖S.gradF (S.x 0 ω)‖ ^ 2 *
        (∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
          ∑ _j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), (1 : ℝ)) ≤
        ‖S.x₀ ω - xStar‖ ^ 2 / 16 := by
      have hg0 : ‖S.gradF (S.x 0 ω)‖ ^ 2 ≤ L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 := by
        rw [S.x_zero]; have hlip := hsmooth.lipschitz (S.x₀ ω) xStar
        rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] at hlip
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hsum_m : (∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
          ∑ _j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), (1 : ℝ)) ≤ 1 / (16 * L ^ 2) := by
        calc _ ≤ ∑ _m : Fin M, (1 / (16 * (M : ℝ) * L ^ 2)) := Finset.sum_le_sum fun m _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]; set n := nextIter w K 1 m
              set c1 := ((Finset.Icc 1 (min (n - 1) K)).card : ℝ)
              have hcard_le : c1 ≤ (truncDelay w K n : ℝ) := by
                dsimp only [c1]; rw [Nat.card_Icc, truncDelay_nextIter_one w hK m]
                exact_mod_cast (show min (n - 1) K + 1 - 1 ≤ min n K by omega)
              have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) :=
                Nat.cast_pos.mpr (truncDelay_pos w K n)
              have hprod1 : S.stepRule w n * (truncDelay w K n : ℝ) ≤ 1 / (4 * L) := by
                have := mul_le_mul_of_nonneg_right (hγ_delay w n) hτ_pos.le
                have hr : 1 / (4 * L * (truncDelay w K n : ℝ)) * (truncDelay w K n : ℝ) =
                    1 / (4 * L) := by field_simp [hL.ne', hτ_pos.ne']
                linarith
              calc (S.stepRule w n) ^ 2 * c1
                  ≤ S.stepRule w n * (S.stepRule w n * (truncDelay w K n : ℝ)) := by
                    nlinarith [mul_le_mul_of_nonneg_left hcard_le (sq_nonneg (S.stepRule w n))]
                _ ≤ (1 / (4 * (M : ℝ) * L)) * (1 / (4 * L)) := mul_le_mul (hγ_M w n) hprod1
                    (mul_nonneg (S.stepRule_nonneg w n) hτ_pos.le) (by positivity)
                _ = 1 / (16 * (M : ℝ) * L ^ 2) := by ring
          _ = 1 / (16 * L ^ 2) := by simp; field_simp [hMpos.ne', hL.ne']
      have hprod :=
        mul_le_mul hg0 hsum_m (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hr : L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 * (1 / (16 * L ^ 2)) = ‖S.x₀ ω - xStar‖ ^ 2 / 16 := by
        field_simp [hL.ne']
      linarith
    have hpart2_tail : (∑ k ∈ Finset.Ico 1 K,
        ‖S.gradF (S.x k ω)‖ ^ 2 * (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
          ∑ _j ∈ Finset.Icc (k + 1) (min (nextIter w K (k + 1) (w k) - 1) K), (1 : ℝ)) ≤
        (1 / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar) := by
      have hle_Ico : (∑ k ∈ Finset.Ico 1 K,
          ‖S.gradF (S.x k ω)‖ ^ 2 * (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
            ∑ _j ∈ Finset.Icc (k + 1) (min (nextIter w K (k + 1) (w k) - 1) K), (1 : ℝ)) ≤
          ∑ k ∈ Finset.Ico 1 K, (1 / 2) * (S.γHat K ω k * (F (S.x k ω) - F xStar)) :=
        Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; set n := nextIter w K (k + 1) (w k)
          set ck := ((Finset.Icc (k + 1) (min (n - 1) K)).card : ℝ)
          have hcard_le : ck ≤ (truncDelay w K n : ℝ) := by
            dsimp only [ck]; rw [Nat.card_Icc, truncDelay_nextIter_succ w hk1 hklt.le]
            exact_mod_cast (show min (n - 1) K + 1 - (k + 1) ≤ max 1 (min n K - k) by omega)
          have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
          have hprod1 : (S.stepRule w n) ^ 2 * ck ≤ S.stepRule w n * (1 / (4 * L)) := by
            calc (S.stepRule w n) ^ 2 * ck
                ≤ S.stepRule w n * (S.stepRule w n * (truncDelay w K n : ℝ)) := by
                  nlinarith [mul_le_mul_of_nonneg_left hcard_le (sq_nonneg (S.stepRule w n))]
              _ ≤ S.stepRule w n * (1 / (4 * L)) := mul_le_mul_of_nonneg_left (by
                  have := mul_le_mul_of_nonneg_right (hγ_delay w n) hτ_pos.le
                  have hr : 1 / (4 * L * (truncDelay w K n : ℝ)) * (truncDelay w K n : ℝ) =
                      1 / (4 * L) := by field_simp [hL.ne', hτ_pos.ne']
                  linarith) (S.stepRule_nonneg w n)
          have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
          have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
          have hγ_eq : S.stepRule w n = S.γHat K ω k := by dsimp only [n, w]; rw [S.γHat_def]
          calc ‖S.gradF (S.x k ω)‖ ^ 2 * (S.stepRule w n) ^ 2 * ck
              = ‖S.gradF (S.x k ω)‖ ^ 2 * ((S.stepRule w n) ^ 2 * ck) := by ring
            _ ≤ (2 * L * (F (S.x k ω) - F xStar)) * (S.stepRule w n * (1 / (4 * L))) :=
                mul_le_mul hsm hprod1 (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_two hL.le) hF_nn)
            _ = (1 / 2) * (S.γHat K ω k * (F (S.x k ω) - F xStar)) := by
                rw [hγ_eq]; field_simp [hL.ne']; ring
      have hsub : Finset.Ico 1 K ⊆ Finset.Icc 1 K := fun k hk ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
      rw [Finset.mul_sum]
      exact hle_Ico.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (by norm_num)
          (mul_nonneg (S.γHat_nonneg K ω k) (sub_nonneg.mpr (hmin (Set.mem_univ _)))))
    linarith [hsplit_sum, hpart1, hlem10, hpart2_init, hpart2_tail]
  calc ∫ ω, (2 * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) ∂P
      = ∑ k ∈ Finset.Icc 1 K, 2 * ∫ ω, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P := by
        rw [integral_const_mul, integral_finset_sum_eq _ fun k hk ↦ (hstep1 k hk).1, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 K, ∫ ω, (∑ m ∈ Finset.univ.erase (S.worker ω k),
          ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ∂P :=
        Finset.sum_le_sum fun k hk ↦ (hstep1 k hk).2.2
    _ = ∫ ω, (∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
          ((S.γHat K ω k) ^ 2 * ‖S.gradF (S.x k ω)‖ ^ 2 +
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ∂P :=
        (integral_finset_sum_eq _ fun k hk ↦ (hstep1 k hk).2.1).symm
    _ ≤ ∫ ω, (‖S.x₀ ω - xStar‖ ^ 2 / 16 +
          ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P :=
        integral_mono hquad_sum_int ((hx0_sq_int.div_const 16).add hrhs_F_int) hpt_quad
    _ = (∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P) / 16 +
          ∫ ω, (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P := by
        rw [integral_add (hx0_sq_int.div_const 16) hrhs_F_int, integral_div]
    _ ≤ B ^ 2 / 16 + ∫ ω, (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P := by
        linarith [hB_init]

/-- Smooth convex convergence guarantee for delay-adaptive Asynchronous SGD:
`𝔼 [F(x̃_K) - F^*] ≤ 180 * (M * L * B ^ 2 / K + σ * B / √K)`. -/
theorem smooth_convex_suboptimality_le
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L B : ℝ} {xStar : E} {K : ℕ}
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hL : 0 < L) (hB : 0 < B) (hσ : 0 < S.σ)
    (hmin : IsMinOn F Set.univ xStar) (hMK : M ≤ K)
    (hB_init : ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2)
    (hstep : S.stepRule = smoothConvexStepRule K L B S.σ) :
    Integrable (fun ω ↦
      F (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) P ∧
    ∫ ω, (F (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) ∂P ≤
      180 * ((M : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) := by
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
  have hK : 1 ≤ K := le_trans hM1 hMK
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrtK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  set D := min ((K : ℝ) / (18 * (M : ℝ) * L)) (2 * B * Real.sqrt (K : ℝ) / (3 * S.σ))
  have hD_pos : 0 < D := lt_min (by positivity) (by positivity)
  have hsum_D : ∀ ω, D ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := fun ω ↦ by
    have hlow := smooth_convex_stepsize_lower_bound_sharp hK hL hB hσ (S.worker ω)
    have heq : ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k = ∑ k ∈ Finset.Icc 1 K,
        hatStepSize (S.worker ω) K (smoothConvexStepRule K L B S.σ (S.worker ω)) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [S.γHat_def, hatStepSize_def, hstep]
    rwa [heq]
  have havg_sm := convexWeightedAvg_stronglyMeasurable K (fun k _ ↦ S.γHat_measurable K k)
    (fun k _ ↦ S.x_stronglyMeasurable k)
  obtain ⟨_, hF_sum_int, hzeta_le⟩ := smooth_convex_zeta_bound S hsmooth hL hmin hK hB_init hstep
  have havg_int : Integrable
      (fun ω ↦ F (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) P := by
    refine (hF_sum_int.const_mul D⁻¹).mono'
      ((hsmooth.continuous.measurable.comp havg_sm.measurable).sub
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ _)))]
    exact sub_le_inv_mul_sum_of_convexOn hconv hmin (fun k _ ↦ S.γHat_nonneg K ω k) hD_pos
      (hsum_D ω)
  refine ⟨havg_int, ?_⟩
  have hγ_M : ∀ w n, S.stepRule w n ≤ (4 * (M : ℝ) * L)⁻¹ := fun w n ↦ by
    rw [hstep]; simpa [one_div] using (smoothConvexStepRule_le K L B S.σ w n).2.1
  have hγ_B : ∀ w n, S.stepRule w n ≤ B / (S.σ * Real.sqrt (K : ℝ)) := fun w n ↦ by
    rw [hstep]; exact (smoothConvexStepRule_le K L B S.σ w n).2.2
  have honce : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ S.γHat K ω k * (F (S.x k ω) - F xStar)) P ∧
      Integrable (fun ω ↦ (S.γHat K ω k) ^ 2) P ∧
      Integrable (fun ω ↦ S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) P ∧
      (3 / 2 : ℝ) * ∫ ω, S.γHat K ω k * (F (S.x k ω) - F xStar) ∂P ≤
        (∫ ω, ‖S.xHat K k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) +
        S.σ ^ 2 * ∫ ω, (S.γHat K ω k) ^ 2 ∂P +
        2 * ∫ ω, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P := fun k hk ↦ by
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    obtain ⟨_, _, hgrhs_int, hinf_int, hing_int, hstep_le⟩ :=
      S.integral_mul_norm_xHat_succ_sub_sq_le hk1 hkK xStar
        (c := fun _ ↦ (1 : ℝ)) (Bc := 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at hgrhs_int hinf_int hing_int hstep_le
    have hF_int : Integrable (fun ω ↦ S.γHat K ω k * (F (S.x k ω) - F xStar)) P :=
      integrable_bdd_mul_nonneg (S.γHat_measurable K k) (fun ω ↦ S.γHat_nonneg K ω k)
        (fun ω ↦ S.γHat_le K ω k)
        (integrable_sub_of_hasLipschitzGrad hsmooth hmin
          (S.x_stronglyMeasurable k) (S.x_memLp k))
        (fun _ ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
    have hγ2_int : Integrable (fun ω ↦ (S.γHat K ω k) ^ 2) P :=
      (integrable_bdd_mul_nonneg ((continuous_pow 2).measurable.comp (S.γHat_measurable K k))
        (fun _ ↦ sq_nonneg _)
        (fun ω ↦ pow_le_pow_left₀ (S.γHat_nonneg K ω k) (S.γHat_le K ω k) 2)
        (integrable_const 1) (fun _ ↦ zero_le_one)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_one _)
    have hdom_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * (S.γHat K ω k * (F (S.x k ω) - F xStar)) +
        S.σ ^ 2 * (S.γHat K ω k) ^ 2) P :=
      (hF_int.const_mul (1 / 2)).add (hγ2_int.const_mul (S.σ ^ 2))
    have hgrhs_le : ∫ ω, (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P ≤
        (1 / 2 : ℝ) * ∫ ω, S.γHat K ω k * (F (S.x k ω) - F xStar) ∂P +
          S.σ ^ 2 * ∫ ω, (S.γHat K ω k) ^ 2 ∂P := by
      have hmono := integral_mono hgrhs_int hdom_int fun ω ↦ by
        have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
        have hγ4L : S.γHat K ω k ≤ (4 * L)⁻¹ := by
          have h1 : S.γHat K ω k ≤ (4 * (M : ℝ) * L)⁻¹ := by rw [S.γHat_def]; exact hγ_M _ _
          have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          exact h1.trans (inv_anti₀ (by positivity) (by nlinarith))
        have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
        have h2L : 2 * L * (S.γHat K ω k) ^ 2 ≤ (1 / 2 : ℝ) * S.γHat K ω k := by
          have hγ_nn := S.γHat_nonneg K ω k
          have hm := mul_le_mul_of_nonneg_left hγ4L (by positivity : 0 ≤ 2 * L * S.γHat K ω k)
          have hr : 2 * L * S.γHat K ω k * (4 * L)⁻¹ = (1 / 2 : ℝ) * S.γHat K ω k := by
            field_simp [hL.ne']; ring
          nlinarith [hm, hr]
        nlinarith [mul_le_mul_of_nonneg_left hsm (sq_nonneg (S.γHat K ω k)),
          mul_le_mul_of_nonneg_right h2L hF_nn]
      rwa [integral_add (hF_int.const_mul (1 / 2)) (hγ2_int.const_mul (S.σ ^ 2)),
        integral_const_mul, integral_const_mul] at hmono
    have hconv_ge : ∫ ω, S.γHat K ω k * (F (S.x k ω) - F xStar) ∂P ≤
        ∫ ω, S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ ∂P :=
      integral_mono hF_int hinf_int fun ω ↦ mul_le_mul_of_nonneg_left (by
        have hsupp := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (S.x k ω)) xStar
        rw [show xStar - S.x k ω = -(S.x k ω - xStar) by abel, inner_neg_right] at hsupp
        linarith) (S.γHat_nonneg K ω k)
    exact ⟨hF_int, hγ2_int, hing_int, by linarith [hstep_le, hgrhs_le, hconv_ge]⟩
  have htel := sum_Icc_telescope (fun k ↦ ∫ ω, ‖S.xHat K k ω - xStar‖ ^ 2 ∂P) hK
  have hsum_step : (3 / 2 : ℝ) * ∫ ω, (∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P ≤
      ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P +
        S.σ ^ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (S.γHat K ω k) ^ 2 ∂P +
        ∫ ω, (2 * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) ∂P := by
    rw [integral_finset_sum_eq _ fun k hk ↦ (honce k hk).1]
    have hle := Finset.sum_le_sum fun k hk ↦ (honce k hk).2.2.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle; rw [htel] at hle
    have hzeta_eq : 2 * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P =
        ∫ ω, (2 * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫) ∂P := by
      rw [integral_const_mul, integral_finset_sum_eq _ fun k hk ↦ (honce k hk).2.2.1]
    linarith [hle, integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖S.xHat K (K + 1) ω - xStar‖,
      hzeta_eq]
  obtain ⟨_, _, hsum_γ1_int, hxHat1_le⟩ :=
    expect_norm_xHat_one_sub_sq_le S hconv hsmooth hL hmin hK hγ_M
  have hsq_bound : ∀ w n, (S.stepRule w n) ^ 2 ≤ B ^ 2 / (S.σ ^ 2 * (K : ℝ)) := fun w n ↦ by
    have h1 := pow_le_pow_left₀ (S.stepRule_nonneg w n) (hγ_B w n) 2
    rwa [div_pow, mul_pow, Real.sq_sqrt hKpos.le] at h1
  have hvar1 : S.σ ^ 2 * ∫ ω,
      (∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2) ∂P ≤ B ^ 2 := by
    have hpt : ∀ ω, ∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 ≤
        B ^ 2 / S.σ ^ 2 := fun ω ↦ by
      have hMK_real : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast hMK
      calc ∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2
          ≤ ∑ _m : Fin M, (B ^ 2 / (S.σ ^ 2 * (K : ℝ))) :=
              Finset.sum_le_sum fun m _ ↦ hsq_bound (S.worker ω) (nextIter (S.worker ω) K 1 m)
        _ ≤ (K : ℝ) * (B ^ 2 / (S.σ ^ 2 * (K : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hMK_real (by positivity)
        _ = B ^ 2 / S.σ ^ 2 := by field_simp [hσ.ne', hKpos.ne']
    have hmono := integral_mono hsum_γ1_int (integrable_const (B ^ 2 / S.σ ^ 2)) hpt
    rw [integral_const, probReal_univ, one_smul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg S.σ)
    have hr : S.σ ^ 2 * (B ^ 2 / S.σ ^ 2) = B ^ 2 := by field_simp [hσ.ne']
    linarith
  have hvarK : S.σ ^ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (S.γHat K ω k) ^ 2 ∂P ≤ B ^ 2 := by
    have hk_le : ∀ k ∈ Finset.Icc 1 K, ∫ ω, (S.γHat K ω k) ^ 2 ∂P ≤
        B ^ 2 / (S.σ ^ 2 * (K : ℝ)) := fun k hk ↦ by
      simpa [integral_const, probReal_univ] using integral_mono (honce k hk).2.1
        (integrable_const _) fun ω ↦ by rw [S.γHat_def]; exact hsq_bound _ _
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ∫ ω, (S.γHat K ω k) ^ 2 ∂P ≤ B ^ 2 / S.σ ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 K, ∫ ω, (S.γHat K ω k) ^ 2 ∂P
          ≤ (K : ℝ) * (B ^ 2 / (S.σ ^ 2 * (K : ℝ))) := by
              simpa [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
                using Finset.sum_le_sum hk_le
        _ = B ^ 2 / S.σ ^ 2 := by field_simp [hσ.ne', hKpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg S.σ)
    have hr : S.σ ^ 2 * (B ^ 2 / S.σ ^ 2) = B ^ 2 := by field_simp [hσ.ne']
    linarith
  have htot_F : ∫ ω, (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P ≤
      (49 / 8 : ℝ) * B ^ 2 := by linarith [hsum_step, hzeta_le, hxHat1_le, hB_init, hvar1, hvarK]
  have hjensen_exp : ∫ ω, (F (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) ∂P ≤
      D⁻¹ * ∫ ω, (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * (F (S.x k ω) - F xStar)) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono havg_int (hF_sum_int.const_mul D⁻¹) fun ω ↦
      sub_le_inv_mul_sum_of_convexOn hconv hmin (fun k _ ↦ S.γHat_nonneg K ω k) hD_pos (hsum_D ω)
  have hD_inv : D⁻¹ ≤ 18 * (M : ℝ) * L / (K : ℝ) + 3 * S.σ / (2 * B * Real.sqrt (K : ℝ)) := by
    dsimp only [D]
    rcases le_total ((K : ℝ) / (18 * (M : ℝ) * L)) (2 * B * Real.sqrt (K : ℝ) / (3 * S.σ)) with
      hle | hle
    · rw [min_eq_left hle, inv_div]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hle, inv_div]; exact le_add_of_nonneg_left (by positivity)
  calc ∫ ω, (F (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) ∂P
      ≤ D⁻¹ * ((49 / 8 : ℝ) * B ^ 2) :=
        hjensen_exp.trans (mul_le_mul_of_nonneg_left htot_F (inv_nonneg.mpr hD_pos.le))
    _ ≤ (18 * (M : ℝ) * L / (K : ℝ) + 3 * S.σ / (2 * B * Real.sqrt (K : ℝ))) *
          ((49 / 8 : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_right hD_inv (by positivity)
    _ = (441 / 4 : ℝ) * ((M : ℝ) * L * B ^ 2 / (K : ℝ)) +
          (147 / 16 : ℝ) * (S.σ * B / Real.sqrt (K : ℝ)) := by
        field_simp [hKpos.ne', hB.ne', hsqrtK.ne']; ring
    _ ≤ 180 * ((M : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) := by
        have ht1 : 0 ≤ (M : ℝ) * L * B ^ 2 / (K : ℝ) := by positivity
        have ht2 : 0 ≤ S.σ * B / Real.sqrt (K : ℝ) := by positivity
        linarith

end SmoothConvexMain

end Papers.arxiv_2206_07638
