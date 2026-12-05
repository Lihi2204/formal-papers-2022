module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam
   Johnson, "Controlled continuous $g$-frames and their duals in Hilbert spaces",
   arXiv:2210.13211, https://arxiv.org/abs/2210.13211. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13211.Characterizations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # Controlled Continuous Dual $g$-Frames in Hilbert Spaces

Formalizes Section 3 of Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson, *"Controlled
continuous $g$-frames and their duals in Hilbert spaces"* (`arXiv:2210.13211`), under standard
Lean axioms.

## Main declarations

- `controlledDualGFrameCLM`, `IsControlledContinuousDualGFrame`,
  `IsPControlledContinuousDualGFrame`: $(P, Q)$- and $P$-controlled continuous dual $g$-frames.
- `theorem_3_3_right_bounds`, `theorem_3_3_right_unconditional`, `theorem_3_3_repaired_bounds`,
  `theorem_3_3_repaired`: lower-bound $g$-frame criteria for $S_{P\Lambda\Gamma Q}$.
- `theorem_3_4_tfae_rclike`, `theorem_3_4_tfae_complex`, `theorem_3_4_frames`: operator, weak,
  and complex quadratic characterizations of controlled dual pairs.
- `isContinuousGBesselWithBound_of_weak_synthesis`, `theorem_3_5_self_iff`,
  `theorem_3_5_commute_iff`: synthesis-operator characterizations of controlled $g$-Bessel bounds.
- `IsContinuousOrthonormalBasis.dense_span_image`, `theorem_3_6_leftInverse_iff`,
  `theorem_3_6_basis_iff`, `theorem_3_6_count_basis_iff`, `theorem_3_6_count_iff`: left-inverse
  and Dirac-section characterizations of $(P, Q)$-controlled dual $g$-frames.
- `canonicalPControlledDual`, `paperCanonicalPControlledDual`, `theorem_3_7_of_operator`,
  `theorem_3_7_to_operator`, `theorem_3_7_iff`, `theorem_3_7_commute_iff`: $P$-dual
  parameterizations (with discrete corollaries `theorem_3_7_count_iff` and
  `theorem_3_7_count_commute_iff`).

## Source correspondence

- `main.tex` L329–346 (Definitions 3.1–3.2): `IsControlledContinuousDualGFrame`,
  `IsPControlledContinuousDualGFrame`, `controlledDualGFrameCLM`.
- `main.tex` L347–368 (Theorem 3.3 `\label{th3}`): `theorem_3_3_right_bounds`,
  `theorem_3_3_right_unconditional`, `theorem_3_3_repaired_bounds`, `theorem_3_3_repaired`.
- `main.tex` L369–407 (Theorem 3.4): `theorem_3_4_tfae_rclike`, `theorem_3_4_tfae_complex`,
  `theorem_3_4_frames`.
- `main.tex` L408–425 (Theorem 3.5): `isContinuousGBesselWithBound_of_weak_synthesis`,
  `isControlledContinuousGBesselWithBound_self_iff_norm_le`,
  `isControlledContinuousGBesselWithBound_commute_iff_norm_le`, `theorem_3_5_self_iff`,
  `theorem_3_5_commute_iff`.
- `main.tex` L426–462 (Theorem 3.6): `IsContinuousOrthonormalBasis.dense_span_image`,
  `theorem_3_6_leftInverse_iff`, `theorem_3_6_basis_iff`, `theorem_3_6_count_basis_iff`,
  `theorem_3_6_count_iff`.
- `main.tex` L463–498 (Theorem 3.7): `canonicalPControlledDual`, `paperCanonicalPControlledDual`,
  `theorem_3_7_of_operator`, `theorem_3_7_of_operator_commute`, `theorem_3_7_to_operator`,
  `theorem_3_7_iff`, `theorem_3_7_commute_iff`, `theorem_3_7_count_iff`,
  `theorem_3_7_count_commute_iff`.

## Formalization Notes

- Dense-range hypothesis in Theorem 3.3, complex polarization in Theorem 3.4(4), operator
  commutativity in Theorem 3.5 (`Q ≠ P`), unit-atom condition in Theorem 3.6, and canonical dual
  order $\Lambda_w P S_{P\Lambda P}^{-1}$ vs. $\Lambda_w S_{P\Lambda P}^{-1} P$ in Theorem 3.7:
  see `README.md#formalization-notes` and `Papers/arxiv_2210_13211/Errata.lean`. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2210_13211

section DiracPointwise
variable {Ω : Type*} {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
/-- Pointwise fiber section supported at `w` with value `y`. -/
def diracPointwise (w : Ω) (y : K w) (w' : Ω) : K w' :=
  @dite (K w') (w' = w) (Classical.propDecidable _) (fun h ↦ h ▸ y) (fun _ ↦ 0)
/-- Definitional equation for `diracPointwise`. -/
theorem diracPointwise_def (w : Ω) (y : K w) (w' : Ω) : diracPointwise w y w' =
    @dite (K w') (w' = w) (Classical.propDecidable _) (fun h ↦ h ▸ y) (fun _ ↦ 0) := rfl
/-- Evaluation of `diracPointwise w y` at `w`. -/
@[simp, grind =] theorem diracPointwise_self (w : Ω) (y : K w) :
    diracPointwise w y w = y := by classical simp [diracPointwise]
private lemma diracPointwise_ne {w w' : Ω} (h : w' ≠ w) (y : K w) :
    diracPointwise w y w' = 0 := by classical simp [diracPointwise, h]
private lemma indicator_diracPointwise {α : Type*} [Zero α] (w : Ω) (y : K w)
    (F : ∀ w', K w' → α) (h0 : ∀ w', F w' 0 = 0) :
    (fun w' ↦ F w' (diracPointwise w y w')) = ({w} : Set Ω).indicator fun _ ↦ F w y := by
  ext w'; rcases eq_or_ne w' w with rfl | h; · simp
  simp [h, diracPointwise_ne h, h0]
end DiracPointwise

section RCLikeCore
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] {e : ℕ → ∀ w : Ω, K w}
private lemma integral_norm_comp_sq_eq {μ : Measure Ω} {P : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}
    {f : H} (h : Integrable (fun w ↦ ⟪Λ w (P f), Λ w (P f)⟫_𝕜) μ) :
    (∫ w, ‖((Λ w).comp P) f‖ ^ 2 ∂μ) = RCLike.re (∫ w, ⟪Λ w (P f), Λ w (P f)⟫_𝕜 ∂μ) := by
  simpa only [comp_apply, inner_self_eq_norm_sq (𝕜 := 𝕜), RCLike.reCLM_apply] using
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm h
private lemma isContinuousGBesselWithBound_comp_of_self {μ : Measure Ω} {P : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (h : IsControlledContinuousGBesselWithBound μ P P Λ B) :
    IsContinuousGBesselWithBound μ (fun w ↦ (Λ w).comp P) B :=
  ⟨h.nonneg, fun f ↦ ⟨by
      simpa only [Function.comp_def, comp_apply, inner_self_eq_norm_sq (𝕜 := 𝕜),
        RCLike.reCLM_apply] using (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integrable_comp (h.integrable f),
    (integral_norm_comp_sq_eq (h.integrable f)).trans_le (h.integral_le f)⟩⟩
private lemma isControlledContinuousGFrameWithBounds_self_iff {μ : Measure Ω} {P : H →L[𝕜] H}
    (hP : IsUnit P) {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P P Λ A B ↔
      IsContinuousGFrameWithBounds μ (fun w ↦ (Λ w).comp P) A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb := isContinuousGBesselWithBound_comp_of_self h.isControlledContinuousGBesselWithBound
    exact ⟨h.lower_pos, h.le, fun f ↦ ⟨(hb.2 f).1,
      (h.lower_le f).trans_eq (integral_norm_comp_sq_eq (h.integrable f)).symm, (hb.2 f).2⟩⟩
  · have hb := isControlledContinuousGBesselWithBound_sq_of_bound hP h.upper_pos.le
      fun f ↦ ⟨h.integrable f, h.le_upper f⟩
    exact ⟨hb.isContinuousGBessel, h.lower_pos, h.le, fun f ↦ ⟨hb.integrable f, hb.im_eq_zero f,
      (h.lower_le f).trans_eq (integral_norm_comp_sq_eq (hb.integrable f)), hb.integral_le f⟩⟩
/-- Square-integrability of `diracPointwise w y` when `{w}` is measurable of finite measure. -/
theorem isSquareIntegrableFiberSection_dirac {μ : Measure Ω} {w : Ω}
    (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤) (y : K w) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (diracPointwise w y) :=
  ⟨fun n ↦ indicator_diracPointwise w y (fun w' z ↦ ⟪e n w', z⟫_𝕜) (by simp) ▸
      aestronglyMeasurable_const.indicator hw_meas,
    indicator_diracPointwise w y (fun _ z ↦ ‖z‖ ^ 2) (by simp) ▸
      (integrable_indicator_iff hw_meas).mpr (integrableOn_const hw_lt.ne)⟩
/-- Atomic Dirac fiber section `y δ_w` in `FiberDirectIntegralL2 he μ`. -/
def diracFiberSection (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω) (w : Ω)
    (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤) (y : K w) :
    FiberDirectIntegralL2 he μ := FiberDirectIntegralL2.mk he μ (diracPointwise w y)
  (isSquareIntegrableFiberSection_dirac hw_meas hw_lt y)
/-- Definitional equation for `diracFiberSection`. -/
theorem diracFiberSection_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω) (w : Ω)
    (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤) (y : K w) :
    diracFiberSection he μ w hw_meas hw_lt y = FiberDirectIntegralL2.mk he μ (diracPointwise w y)
      (isSquareIntegrableFiberSection_dirac hw_meas hw_lt y) := rfl
/-- Inner product of `diracFiberSection` against `[t]` evaluates `t` at `w`. -/
theorem inner_diracFiberSection_mk (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure Ω} (w : Ω)
    (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤) (y : K w) (t : ∀ w' : Ω, K w')
    (ht : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ t) :
    ⟪diracFiberSection he μ w hw_meas hw_lt y, FiberDirectIntegralL2.mk he μ t ht⟫_𝕜 =
      (μ.real {w} : 𝕜) * ⟪y, t w⟫_𝕜 := by
  rw [diracFiberSection_def, FiberDirectIntegralL2.inner_mk_mk,
    indicator_diracPointwise w y (fun w' z ↦ ⟪z, t w'⟫_𝕜) (by simp),
    integral_indicator hw_meas, setIntegral_const, RCLike.real_smul_eq_coe_mul]
/-- Bounded linear Dirac-section embedding `K w →L[𝕜] FiberDirectIntegralL2 he μ`. -/
def diracFiberSectionCLM (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω) (w : Ω)
    (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤) :
    K w →L[𝕜] FiberDirectIntegralL2 he μ :=
  LinearMap.mkContinuous
    { toFun := diracFiberSection he μ w hw_meas hw_lt
      map_add' := fun y₁ y₂ ↦ by
        simp only [diracFiberSection_def, FiberDirectIntegralL2.mk_add]
        refine FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun w' ↦ ?_)
        rcases eq_or_ne w' w with rfl | h <;> simp [diracPointwise_def, *]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply, diracFiberSection_def, FiberDirectIntegralL2.mk_smul]
        refine FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun w' ↦ ?_)
        rcases eq_or_ne w' w with rfl | h <;> simp [diracPointwise_def, *] }
    (Real.sqrt (μ.real {w})) fun y ↦ by
      have hsq : ‖diracFiberSection he μ w hw_meas hw_lt y‖ ^ 2 = μ.real {w} * ‖y‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]; nth_rw 2 [diracFiberSection_def]
        rw [inner_diracFiberSection_mk, diracPointwise_self, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hrt := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul measureReal_nonneg,
        Real.sqrt_sq (norm_nonneg y)] at hrt; exact hrt.le
/-- Pointwise evaluation of `diracFiberSectionCLM`. -/
@[simp, grind =] theorem diracFiberSectionCLM_apply (he : IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Ω) (w : Ω) (hw_meas : MeasurableSet ({w} : Set Ω)) (hw_lt : μ {w} < ⊤)
    (y : K w) :
    diracFiberSectionCLM he μ w hw_meas hw_lt y = diracFiberSection he μ w hw_meas hw_lt y := rfl
section EvalCountAPI
variable [MeasurableSingletonClass Ω] [∀ w, CompleteSpace (K w)] (he : IsMeasurableFiberSeq 𝕜 e)
private def evalUnitAtomCLM {μ : Measure Ω} (hμ : ∀ w : Ω, μ {w} = 1) (w : Ω) :
    FiberDirectIntegralL2 he μ →L[𝕜] K w := (diracFiberSectionCLM he μ w
  (MeasurableSet.singleton w) (by rw [hμ w]; exact ENNReal.one_lt_top)).adjoint
private lemma evalUnitAtomCLM_mk {μ : Measure Ω} (hμ : ∀ w : Ω, μ {w} = 1) (w : Ω)
    (s : ∀ w' : Ω, K w') (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    evalUnitAtomCLM he hμ w (FiberDirectIntegralL2.mk he μ s hs) = s w :=
  ext_inner_left 𝕜 fun y ↦ by
    rw [evalUnitAtomCLM, adjoint_inner_right, diracFiberSectionCLM_apply,
      inner_diracFiberSection_mk]; simp [Measure.real, hμ w]
private lemma isSquareIntegrable_and_mk_evalUnitAtomCLM {μ : Measure Ω} (hμ : ∀ w : Ω, μ {w} = 1)
    (z : FiberDirectIntegralL2 he μ) :
    ∃ hz : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun w ↦ evalUnitAtomCLM he hμ w z),
      FiberDirectIntegralL2.mk he μ (fun w ↦ evalUnitAtomCLM he hμ w z) hz = z :=
  Quotient.inductionOn z fun ⟨s, hs⟩ ↦ have hpt (w : Ω) := evalUnitAtomCLM_mk he hμ w s hs
    ⟨hs.congr (Eventually.of_forall fun w ↦ (hpt w).symm),
      FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall hpt)⟩
/-- Fiber-evaluation operator on counting measure (`adjoint` of `diracFiberSectionCLM`). -/
def evalCountCLM (w : Ω) : FiberDirectIntegralL2 he Measure.count →L[𝕜] K w :=
  (diracFiberSectionCLM he Measure.count w (MeasurableSet.singleton w) (by simp)).adjoint
/-- Definitional equation for `evalCountCLM`. -/
theorem evalCountCLM_def (w : Ω) : evalCountCLM he w =
    (diracFiberSectionCLM he Measure.count w (MeasurableSet.singleton w) (by simp)).adjoint := rfl
/-- Evaluating `evalCountCLM he w` on `[s]` returns `s w`. -/
@[simp, grind =] theorem evalCountCLM_mk (w : Ω) (s : ∀ w' : Ω, K w')
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e Measure.count s) :
    evalCountCLM he w (FiberDirectIntegralL2.mk he Measure.count s hs) = s w :=
  evalUnitAtomCLM_mk he (fun _ ↦ by simp) w s hs
end EvalCountAPI
/-- The `𝕜`-linear span of `basis w '' Ω_sub w` is dense in every complete fiber `K w`. -/
theorem IsContinuousOrthonormalBasis.dense_span_image [∀ w, CompleteSpace (K w)] {μ : Measure Ω}
    {Ω_sub : Ω → Set Ω} {basis : ∀ w : Ω, Ω → K w}
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) :
    Dense (Submodule.span 𝕜 (basis w '' Ω_sub w) : Set (K w)) := by
  let M : Submodule 𝕜 (K w) := Submodule.span 𝕜 (basis w '' Ω_sub w)
  have horth : Mᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun z hz ↦ by
    have h0 (v) (hv : v ∈ Ω_sub w) : ⟪basis w v, z⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal M z).mp hz (basis w v) (Submodule.subset_span ⟨v, hv, rfl⟩)
    have hsq : ‖z‖ ^ 2 = 0 := (hb.integral_norm_inner_sq w z).2.symm.trans <|
      setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by simp [h0 v hv]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [dense_iff_closure_eq]; exact congrArg SetLike.coe <|
    M.orthogonal_orthogonal_eq_closure.symm.trans (horth.symm ▸ Submodule.bot_orthogonal_eq_top)
section BesselSumHelpers
variable {μ : Measure Ω} {Ψ₁ Ψ₂ : ∀ w : Ω, H →L[𝕜] K w}
private lemma isContinuousGBesselWithBound_add (he : IsMeasurableFiberSeq 𝕜 e)
    (h₁_m : IsMeasurableGFamily e μ Ψ₁) (h₂_m : IsMeasurableGFamily e μ Ψ₂) {B₁ B₂ : ℝ}
    (h₁ : IsContinuousGBesselWithBound μ Ψ₁ B₁) (h₂ : IsContinuousGBesselWithBound μ Ψ₂ B₂) :
    IsContinuousGBesselWithBound μ (fun w ↦ Ψ₁ w + Ψ₂ w) (2 * (B₁ + B₂)) := by
  refine ⟨by linarith [h₁.nonneg, h₂.nonneg], fun f ↦ ?_⟩
  have hs := (h₁_m.isSquareIntegrableFiberSection_apply h₁.isContinuousGBessel f).add he
    (h₂_m.isSquareIntegrableFiberSection_apply h₂.isContinuousGBessel f)
  have hg₁ := (h₁.2 f).1.const_mul 2; have hg₂ := (h₂.2 f).1.const_mul 2
  have hmono : (∫ w, ‖(Ψ₁ w + Ψ₂ w) f‖ ^ 2 ∂μ) ≤
      ∫ w, (2 * ‖Ψ₁ w f‖ ^ 2 + 2 * ‖Ψ₂ w f‖ ^ 2) ∂μ := integral_mono hs.2 (hg₁.add hg₂) fun w ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Ψ₁ w f) (Ψ₂ w f)) 2
    change ‖Ψ₁ w f + Ψ₂ w f‖ ^ 2 ≤ 2 * ‖Ψ₁ w f‖ ^ 2 + 2 * ‖Ψ₂ w f‖ ^ 2
    nlinarith [sq_nonneg (‖Ψ₁ w f‖ - ‖Ψ₂ w f‖)]
  rw [integral_add hg₁ hg₂, integral_const_mul, integral_const_mul] at hmono
  exact ⟨hs.2, by linarith [(h₁.2 f).2, (h₂.2 f).2]⟩
private lemma isContinuousGBessel_sub (he : IsMeasurableFiberSeq 𝕜 e)
    (h₁_m : IsMeasurableGFamily e μ Ψ₁) (h₁_b : IsContinuousGBessel μ Ψ₁)
    (h₂_m : IsMeasurableGFamily e μ Ψ₂) (h₂_b : IsContinuousGBessel μ Ψ₂) :
    IsContinuousGBessel μ (fun w ↦ Ψ₁ w - Ψ₂ w) := by
  obtain ⟨B₁, hB₁⟩ := h₁_b; obtain ⟨B₂, hB₂⟩ := h₂_b
  simpa only [sub_eq_add_neg] using (isContinuousGBesselWithBound_add he h₁_m
    (fun g ↦ (h₂_m g).neg) hB₁ ⟨hB₂.nonneg, fun g ↦ by simpa using hB₂.2 g⟩).isContinuousGBessel
private lemma besselWithBound_of_analysis_eq (he : IsMeasurableFiberSeq 𝕜 e)
    (h₁_m : IsMeasurableGFamily e μ Ψ₁) (h₁_b : IsContinuousGBessel μ Ψ₁)
    {T : H →L[𝕜] FiberDirectIntegralL2 he μ} (hΨ_T : contGAnalysisCLM he μ Ψ₁ = T) :
    IsContinuousGBesselWithBound μ Ψ₁ (‖T‖ ^ 2) :=
  ⟨sq_nonneg ‖T‖, fun f ↦ ⟨h₁_b.integrable f, by
    rw [← norm_contGAnalysisCLM_apply_sq he h₁_m h₁_b f, hΨ_T, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2⟩⟩
end BesselSumHelpers

section CompleteOperators
variable [CompleteSpace H] [∀ w, CompleteSpace (K w)]
private lemma contGFrameCLM_comp_eq_controlledGFrameCLM_self (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P : H →L[𝕜] H} (hP : IsSelfAdjoint P) {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ_b : IsContinuousGBessel μ Λ) :
    contGFrameCLM he μ (fun w ↦ (Λ w).comp P) = controlledGFrameCLM he μ P P Λ := by
  have hsynth := contGSynthesisCLM_comp_adjoint he hΛ_m hΛ_b P
  rw [show (fun w ↦ (Λ w).comp P.adjoint) = fun w ↦ (Λ w).comp P by ext w f; rw [hP.adjoint_eq]]
    at hsynth
  rw [contGFrameCLM_def, hsynth, contGAnalysisCLM_comp_right he hΛ_m hΛ_b P, comp_assoc,
    ← comp_assoc (contGSynthesisCLM he μ Λ), ← contGFrameCLM_def, controlledGFrameCLM_def]
section ExplicitDefs
variable (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω) (P Q : H →L[𝕜] H)
  (Λ Γ : ∀ w : Ω, H →L[𝕜] K w)
/-- `(P, Q)`-controlled continuous dual $g$-frame operator `S_{PΛΓQ} := P ∘L S_{Λ, Γ} ∘L Q`. -/
def controlledDualGFrameCLM : H →L[𝕜] H := P.comp ((contGMixedFrameCLM he μ Λ Γ).comp Q)
/-- Definitional equation for `controlledDualGFrameCLM`. -/
theorem controlledDualGFrameCLM_def :
    controlledDualGFrameCLM he μ P Q Λ Γ = P.comp ((contGMixedFrameCLM he μ Λ Γ).comp Q) := rfl
/-- Pointwise evaluation `controlledDualGFrameCLM he μ P Q Λ Γ f = P (S_{Λ, Γ} (Q f))`. -/
@[simp, grind =] theorem controlledDualGFrameCLM_apply (f : H) :
    controlledDualGFrameCLM he μ P Q Λ Γ f = P (contGMixedFrameCLM he μ Λ Γ (Q f)) := rfl
/-- Diagonal specialization `S_{QΛΛP} = S_{PΛQ}`. -/
theorem controlledDualGFrameCLM_self :
    controlledDualGFrameCLM he μ Q P Λ Λ = controlledGFrameCLM he μ P Q Λ := by
  simp only [controlledDualGFrameCLM_def, contGMixedFrameCLM_self, controlledGFrameCLM_def]
/-- `(P, Q)`-controlled continuous dual $g$-frame predicate for `(Λ, Γ)`. -/
def IsControlledContinuousDualGFrame : Prop := IsControlledContinuousGBessel μ P P Λ ∧
  IsControlledContinuousGBessel μ Q Q Γ ∧ controlledDualGFrameCLM he μ P Q Λ Γ = 1
/-- Definitional equation for `IsControlledContinuousDualGFrame`. -/
theorem isControlledContinuousDualGFrame_def : IsControlledContinuousDualGFrame he μ P Q Λ Γ =
    (IsControlledContinuousGBessel μ P P Λ ∧ IsControlledContinuousGBessel μ Q Q Γ ∧
      controlledDualGFrameCLM he μ P Q Λ Γ = 1) := rfl
/-- `P`-controlled continuous dual $g$-frame predicate (`Q = 1`). -/
def IsPControlledContinuousDualGFrame : Prop := IsControlledContinuousDualGFrame he μ P 1 Λ Γ
/-- Definitional equation for `IsPControlledContinuousDualGFrame`. -/
theorem isPControlledContinuousDualGFrame_def : IsPControlledContinuousDualGFrame he μ P Λ Γ =
    IsControlledContinuousDualGFrame he μ P 1 Λ Γ := rfl
/-- General canonical `P`-controlled dual $g$-frame `w ↦ (Λ w).comp (P.comp S_{PΛP}^{-1})`. -/
def canonicalPControlledDual (w : Ω) : H →L[𝕜] K w :=
  (Λ w).comp (P.comp (Ring.inverse (controlledGFrameCLM he μ P P Λ)))
/-- Definitional equation for `canonicalPControlledDual`. -/
theorem canonicalPControlledDual_def (w : Ω) : canonicalPControlledDual he μ P Λ w =
    (Λ w).comp (P.comp (Ring.inverse (controlledGFrameCLM he μ P P Λ))) := rfl
/-- Pointwise evaluation of `canonicalPControlledDual`. -/
@[simp, grind =] theorem canonicalPControlledDual_apply (w : Ω) (f : H) :
    canonicalPControlledDual he μ P Λ w f =
      Λ w (P (Ring.inverse (controlledGFrameCLM he μ P P Λ) f)) := rfl
/-- Commuting paper formula `w ↦ (Λ w).comp (S_{PΛP}^{-1}.comp P)` (`Λ_w S_{PΛP}^{-1} P`). -/
def paperCanonicalPControlledDual (w : Ω) : H →L[𝕜] K w :=
  (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P)
/-- Definitional equation for `paperCanonicalPControlledDual`. -/
theorem paperCanonicalPControlledDual_def (w : Ω) : paperCanonicalPControlledDual he μ P Λ w =
    (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P) := rfl
/-- Pointwise evaluation of `paperCanonicalPControlledDual`. -/
@[simp, grind =] theorem paperCanonicalPControlledDual_apply (w : Ω) (f : H) :
    paperCanonicalPControlledDual he μ P Λ w f =
      Λ w (Ring.inverse (controlledGFrameCLM he μ P P Λ) (P f)) := rfl
end ExplicitDefs
/-- For self-adjoint `P, Q`, `(S_{PΛΓQ}).adjoint = S_{QΓΛP}`. -/
@[simp] theorem adjoint_controlledDualGFrameCLM (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure Ω}
    {P Q : H →L[𝕜] H} (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (Λ Γ : ∀ w : Ω, H →L[𝕜] K w) :
    (controlledDualGFrameCLM he μ P Q Λ Γ).adjoint = controlledDualGFrameCLM he μ Q P Γ Λ := by
  rw [controlledDualGFrameCLM_def, adjoint_comp, adjoint_comp, hP.adjoint_eq, hQ.adjoint_eq,
    adjoint_contGMixedFrameCLM, comp_assoc, controlledDualGFrameCLM_def]
section ImplicitDualAPI
variable {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure Ω} {P Q : H →L[𝕜] H}
  {Λ Γ : ∀ w : Ω, H →L[𝕜] K w}
/-- Characterization of `IsControlledContinuousDualGFrame`. -/
@[simp, grind =] theorem isControlledContinuousDualGFrame_iff :
    IsControlledContinuousDualGFrame he μ P Q Λ Γ ↔ IsControlledContinuousGBessel μ P P Λ ∧
      IsControlledContinuousGBessel μ Q Q Γ ∧ controlledDualGFrameCLM he μ P Q Λ Γ = 1 := Iff.rfl
namespace IsControlledContinuousDualGFrame
/-- Left `(P, P)`-controlled Bessel projection of `IsControlledContinuousDualGFrame`. -/
theorem bessel_left (h : IsControlledContinuousDualGFrame he μ P Q Λ Γ) :
    IsControlledContinuousGBessel μ P P Λ := h.1
/-- Right `(Q, Q)`-controlled Bessel projection of `IsControlledContinuousDualGFrame`. -/
theorem bessel_right (h : IsControlledContinuousDualGFrame he μ P Q Λ Γ) :
    IsControlledContinuousGBessel μ Q Q Γ := h.2.1
/-- Operator identity `S_{PΛΓQ} = 1` of `IsControlledContinuousDualGFrame`. -/
theorem dual_eq_one (h : IsControlledContinuousDualGFrame he μ P Q Λ Γ) :
    controlledDualGFrameCLM he μ P Q Λ Γ = 1 := h.2.2
/-- Symmetry of `(P, Q)`-controlled continuous dual $g$-frames for self-adjoint `P, Q`. -/
theorem symm (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (h : IsControlledContinuousDualGFrame he μ P Q Λ Γ) :
    IsControlledContinuousDualGFrame he μ Q P Γ Λ := ⟨h.2.1, h.1, by
  simpa only [adjoint_controlledDualGFrameCLM he hP hQ, adjoint_one] using congrArg adjoint h.2.2⟩
end IsControlledContinuousDualGFrame
/-- Characterization of `IsPControlledContinuousDualGFrame`. -/
@[simp, grind =] theorem isPControlledContinuousDualGFrame_iff :
    IsPControlledContinuousDualGFrame he μ P Λ Γ ↔ IsControlledContinuousGBessel μ P P Λ ∧
      IsControlledContinuousGBessel μ 1 1 Γ ∧ controlledDualGFrameCLM he μ P 1 Λ Γ = 1 := Iff.rfl
end ImplicitDualAPI
/-- Bochner integral representation `S_{PΛΓQ} f = ∫ w, P ((Λ w).adjoint (Γ w (Q f))) ∂μ`. -/
theorem controlledDualGFrameCLM_eq_integral [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure Ω} (P Q : H →L[𝕜] H) {Λ Γ : ∀ w : Ω, H →L[𝕜] K w}
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ_b : IsContinuousGBessel μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΓ_b : IsContinuousGBessel μ Γ) (f : H)
    (hint : Integrable (fun w ↦ (Λ w).adjoint (Γ w (Q f))) μ) :
    controlledDualGFrameCLM he μ P Q Λ Γ f = ∫ w, P ((Λ w).adjoint (Γ w (Q f))) ∂μ := by
  rw [controlledDualGFrameCLM_apply, contGMixedFrameCLM_eq_integral he hΛ_m hΛ_b hΓ_m hΓ_b _ hint]
  exact ((P.restrictScalars ℝ).integral_comp_comm hint).symm
private lemma bound_below_adjoint_of_denseRange {S : H →L[𝕜] H} {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖S f‖) (hdense : DenseRange S) (g : H) :
    c * ‖g‖ ≤ ‖S.adjoint g‖ := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) S := S.antilipschitz_of_bound fun f ↦ by
    rw [Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)]; exact (le_inv_mul_iff₀ hc).mpr (hbelow f)
  have hsurj : Function.Surjective S := Set.range_eq_univ.mp
    ((hanti.isClosed_range S.uniformContinuous).closure_eq ▸ hdense.closure_eq)
  by_cases hg0 : g = 0; · simp [hg0]
  obtain ⟨f, hf⟩ := hsurj g
  have hg_sq : ‖g‖ ^ 2 ≤ ‖f‖ * ‖S.adjoint g‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) g]; nth_rw 1 [← hf]; rw [← S.adjoint_inner_right]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm f (S.adjoint g))
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hg0)
  have h1 := mul_le_mul_of_nonneg_left hg_sq hc.le
  have h2 := mul_le_mul_of_nonneg_right (hf ▸ hbelow f) (norm_nonneg (S.adjoint g)); nlinarith
section NonAlgebraTheorems
variable (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure Ω} {P Q : H →L[𝕜] H}
  {Λ Γ : ∀ w : Ω, H →L[𝕜] K w}
/-- Left sesquilinear form formula for `controlledDualGFrameCLM`. -/
theorem inner_controlledDualGFrameCLM_left (hP : IsSelfAdjoint P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ_b : IsContinuousGBessel μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΓ_b : IsContinuousGBessel μ Γ) (f g : H) :
    ⟪controlledDualGFrameCLM he μ P Q Λ Γ f, g⟫_𝕜 = ∫ w, ⟪Γ w (Q f), Λ w (P g)⟫_𝕜 ∂μ := by
  rw [controlledDualGFrameCLM_apply, ← P.adjoint_inner_right, hP.adjoint_eq,
    inner_contGMixedFrameCLM_left he hΛ_m hΛ_b hΓ_m hΓ_b (Q f) (P g)]
/-- Right sesquilinear form formula for `controlledDualGFrameCLM`. -/
theorem inner_controlledDualGFrameCLM_right (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ_b : IsContinuousGBessel μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΓ_b : IsContinuousGBessel μ Γ) (f g : H) :
    ⟪f, controlledDualGFrameCLM he μ P Q Λ Γ g⟫_𝕜 = ∫ w, ⟪Λ w (P f), Γ w (Q g)⟫_𝕜 ∂μ := by
  rw [← (controlledDualGFrameCLM he μ P Q Λ Γ).adjoint_inner_left g f,
    adjoint_controlledDualGFrameCLM he hP hQ,
    inner_controlledDualGFrameCLM_left he hQ hΓ_m hΓ_b hΛ_m hΛ_b f g]
/-- When `Commute P S_Λ`, `canonicalPControlledDual` equals `paperCanonicalPControlledDual`. -/
theorem canonicalPControlledDual_eq_paper_of_commute (hPS : Commute P (contGFrameCLM he μ Λ)) :
    canonicalPControlledDual he μ P Λ = paperCanonicalPControlledDual he μ P Λ := by
  let S := controlledGFrameCLM he μ P P Λ
  have hP_S : Commute P S := (Commute.refl P).mul_right (hPS.mul_right (Commute.refl P))
  have hP_Sinv : P.comp (Ring.inverse S) = (Ring.inverse S).comp P := by
    by_cases hu : IsUnit S
    · change P * Ring.inverse S = Ring.inverse S * P
      rw [← one_mul (P * _), ← Ring.inverse_mul_cancel S hu, mul_assoc (Ring.inverse S) S,
        ← mul_assoc S P, hP_S.symm.eq, mul_assoc P S, Ring.mul_inverse_cancel S hu, mul_one]
    · simp [Ring.inverse_non_unit S hu]
  ext w f; exact DFunLike.congr_fun (congrArg (Λ w).comp hP_Sinv) f
/-- Lower-boundedness `c * ‖f‖ ≤ ‖S_{PΛΓQ} f‖` (`c > 0`) makes `Γ` a `(Q, Q)`-controlled
`(c ^ 2 / B_Λ, B_Γ)`-$g$-frame on any nontrivial Hilbert space. -/
theorem theorem_3_3_right_bounds [Nontrivial H] (hP : IsSelfAdjoint P) (hQ : IsUnit Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ) {B_Λ B_Γ c : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P P Λ B_Λ)
    (hΓ : IsControlledContinuousGBesselWithBound μ Q Q Γ B_Γ) (hc : 0 < c)
    (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖controlledDualGFrameCLM he μ P Q Λ Γ f‖) :
    IsControlledContinuousGFrameWithBounds μ Q Q Γ (c ^ 2 / B_Λ) B_Γ := by
  have hmain (f : H) : c ^ 2 * ‖f‖ ^ 2 ≤ B_Λ * ∫ w, ‖Γ w (Q f)‖ ^ 2 ∂μ := by
    let y : H := controlledDualGFrameCLM he μ P Q Λ Γ f
    have hy_sq : ‖y‖ ^ 2 ≤ ‖contGAnalysisCLM he μ Γ (Q f)‖ * ‖contGAnalysisCLM he μ Λ (P y)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) y, show ⟪y, y⟫_𝕜 =
          ⟪contGAnalysisCLM he μ Γ (Q f), contGAnalysisCLM he μ Λ (P y)⟫_𝕜 by
        change ⟪P (contGSynthesisCLM he μ Λ (contGAnalysisCLM he μ Γ (Q f))), y⟫_𝕜 = _
        rw [← P.adjoint_inner_right, hP.adjoint_eq, inner_contGSynthesisCLM_left he μ Λ _ (P y)]]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hΛ_py : ‖contGAnalysisCLM he μ Λ (P y)‖ ≤ Real.sqrt B_Λ * ‖y‖ := by
      have hrt := Real.sqrt_le_sqrt ((norm_contGAnalysisCLM_apply_sq he hΛ_m
        hΛ.isContinuousGBessel (P y)).trans_le ((isContinuousGBesselWithBound_comp_of_self hΛ).2
          y).2)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hΛ.nonneg,
        Real.sqrt_sq (norm_nonneg y)] at hrt
    have hy_bd : ‖y‖ ≤ Real.sqrt B_Λ * ‖contGAnalysisCLM he μ Γ (Q f)‖ := by
      by_cases hy0 : ‖y‖ = 0; · rw [hy0]; exact mul_nonneg (Real.sqrt_nonneg B_Λ) (norm_nonneg _)
      refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))
      have hmul := hy_sq.trans (mul_le_mul_of_nonneg_left hΛ_py (norm_nonneg _)); nlinarith
    exact (by ring : c ^ 2 * ‖f‖ ^ 2 = (c * ‖f‖) ^ 2).trans_le <|
      (pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg f)) ((hbelow f).trans hy_bd) 2).trans_eq <|
        by rw [mul_pow, Real.sq_sqrt hΛ.nonneg,
          norm_contGAnalysisCLM_apply_sq he hΓ_m hΓ.isContinuousGBessel (Q f)]
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hf₀_sq : 0 < ‖f₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf₀)
  have hBΛ_pos : 0 < B_Λ := by
    rcases lt_or_eq_of_le hΛ.nonneg with hlt | rfl; · exact hlt
    simpa using (mul_pos (sq_pos_of_pos hc) hf₀_sq).trans_le (hmain f₀)
  have hΓ_comp := isContinuousGBesselWithBound_comp_of_self hΓ
  have hlo (f : H) : (c ^ 2 / B_Λ) * ‖f‖ ^ 2 ≤ ∫ w, ‖((Γ w).comp Q) f‖ ^ 2 ∂μ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hBΛ_pos]; exact hmain f
  exact (isControlledContinuousGFrameWithBounds_self_iff hQ).mpr
    ⟨div_pos (sq_pos_of_pos hc) hBΛ_pos,
      le_of_mul_le_mul_right ((hlo f₀).trans (hΓ_comp.2 f₀).2) hf₀_sq,
      fun f ↦ ⟨(hΓ_comp.2 f).1, hlo f, (hΓ_comp.2 f).2⟩⟩

section AlgebraComplete
variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
/-- When `0 ≤ P` and `0 ≤ Q`, `S_{PΛΓQ} = T_{PΛP} ∘L T_{QΓQ}^*`. -/
theorem controlledDualGFrameCLM_eq_synthesis_comp_analysis (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ_b : IsContinuousGBessel μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΓ_b : IsContinuousGBessel μ Γ) :
    controlledDualGFrameCLM he μ P Q Λ Γ =
      (controlledGSynthesisCLM he μ P P Λ).comp (controlledGAnalysisCLM he μ Q Q Γ) := by
  rw [controlledGSynthesisCLM_eq_cfcSqrt_comp he P P hΛ_m hΛ_b, cfcSqrt_comp_self_eq hP,
    controlledGAnalysisCLM_def, cfcSqrt_comp_self_eq hQ,
    contGAnalysisCLM_comp_right he hΓ_m hΓ_b Q, comp_assoc,
    ← comp_assoc (contGSynthesisCLM he μ Λ), ← contGMixedFrameCLM_def,
    controlledDualGFrameCLM_def]
/-- Right-factor version: `S_{PΛΓQ}` bounded below (`c > 0`) makes `Γ` a `(Q, Q)`-frame. -/
theorem theorem_3_3_right_unconditional (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) {B_Λ B_Γ c : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P P Λ B_Λ)
    (hΓ : IsControlledContinuousGBesselWithBound μ Q Q Γ B_Γ) (hc : 0 < c)
    (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖controlledDualGFrameCLM he μ P Q Λ Γ f‖) :
    IsControlledContinuousGFrame μ Q Q Γ := by
  by_cases hH : Nontrivial H
  · exact ⟨_, _, theorem_3_3_right_bounds he hP.nonneg.isSelfAdjoint hQ.isUnit hΛ_m hΓ_m hΛ hΓ
      hc hbelow⟩
  · rw [not_nontrivial_iff_subsingleton] at hH; exact ⟨1, max 1 B_Γ, hΓ.isContinuousGBessel,
      zero_lt_one, le_max_left _ _, fun f ↦ by rw [Subsingleton.elim f 0]; simp⟩
private lemma dual_adj_below (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    {c : ℝ} (hc : 0 < c) (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖controlledDualGFrameCLM he μ P Q Λ Γ f‖)
    (hdense : DenseRange (controlledDualGFrameCLM he μ P Q Λ Γ)) (g : H) :
    c * ‖g‖ ≤ ‖controlledDualGFrameCLM he μ Q P Γ Λ g‖ := by
  simpa only [adjoint_controlledDualGFrameCLM he hP.nonneg.isSelfAdjoint
    hQ.nonneg.isSelfAdjoint] using bound_below_adjoint_of_denseRange hc hbelow hdense g
/-- Repaired two-sided explicit bounds under `DenseRange S_{PΛΓQ}`. -/
theorem theorem_3_3_repaired_bounds [Nontrivial H] (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) {B_Λ B_Γ c : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P P Λ B_Λ)
    (hΓ : IsControlledContinuousGBesselWithBound μ Q Q Γ B_Γ) (hc : 0 < c)
    (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖controlledDualGFrameCLM he μ P Q Λ Γ f‖)
    (hdense : DenseRange (controlledDualGFrameCLM he μ P Q Λ Γ)) :
    IsControlledContinuousGFrameWithBounds μ P P Λ (c ^ 2 / B_Γ) B_Λ ∧
      IsControlledContinuousGFrameWithBounds μ Q Q Γ (c ^ 2 / B_Λ) B_Γ :=
  ⟨theorem_3_3_right_bounds he hQ.nonneg.isSelfAdjoint hP.isUnit hΓ_m hΛ_m hΓ hΛ hc
      (dual_adj_below he hP hQ hc hbelow hdense),
    theorem_3_3_right_bounds he hP.nonneg.isSelfAdjoint hQ.isUnit hΛ_m hΓ_m hΛ hΓ hc hbelow⟩
/-- Repaired two-sided version under `DenseRange S_{PΛΓQ}`: both `Λ` and `Γ` are frames. -/
theorem theorem_3_3_repaired (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ) {B_Λ B_Γ c : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P P Λ B_Λ)
    (hΓ : IsControlledContinuousGBesselWithBound μ Q Q Γ B_Γ) (hc : 0 < c)
    (hbelow : ∀ f : H, c * ‖f‖ ≤ ‖controlledDualGFrameCLM he μ P Q Λ Γ f‖)
    (hdense : DenseRange (controlledDualGFrameCLM he μ P Q Λ Γ)) :
    IsControlledContinuousGFrame μ P P Λ ∧ IsControlledContinuousGFrame μ Q Q Γ :=
  ⟨theorem_3_3_right_unconditional he hQ hP hΓ_m hΛ_m hΓ hΛ hc
      (dual_adj_below he hP hQ hc hbelow hdense),
    theorem_3_3_right_unconditional he hP hQ hΛ_m hΓ_m hΛ hΓ hc hbelow⟩
/-- Three-way `RCLike` equivalence: `S_{PΛΓQ} = 1`, `S_{QΓΛP} = 1`, and weak reconstruction. -/
theorem theorem_3_4_tfae_rclike (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΛ : IsControlledContinuousGBessel μ P P Λ)
    (hΓ : IsControlledContinuousGBessel μ Q Q Γ) :
    [controlledDualGFrameCLM he μ P Q Λ Γ = 1, controlledDualGFrameCLM he μ Q P Γ Λ = 1,
      ∀ f g : H, ⟪g, f⟫_𝕜 = (∫ w, ⟪Γ w (Q g), Λ w (P f)⟫_𝕜 ∂μ) ∧
        ⟪g, f⟫_𝕜 = (∫ w, ⟪Λ w (P g), Γ w (Q f)⟫_𝕜 ∂μ)].TFAE := by
  have hPsa := hP.nonneg.isSelfAdjoint; have hQsa := hQ.nonneg.isSelfAdjoint
  have hΛb := hΛ.isContinuousGBessel; have hΓb := hΓ.isContinuousGBessel
  tfae_have 1 ↔ 2 := ⟨fun h ↦ by
      simpa [adjoint_controlledDualGFrameCLM he hPsa hQsa, adjoint_one] using congrArg adjoint h,
    fun h ↦ by
      simpa [adjoint_controlledDualGFrameCLM he hQsa hPsa, adjoint_one] using congrArg adjoint h⟩
  tfae_have 1 → 3 := fun h1 f g ↦ by
    have hL := inner_controlledDualGFrameCLM_left (Q := Q) he hPsa hΛ_m hΛb hΓ_m hΓb g f
    have hR := inner_controlledDualGFrameCLM_right he hPsa hQsa hΛ_m hΛb hΓ_m hΓb g f
    rw [h1, one_apply_eq_self] at hL hR; exact ⟨hL, hR⟩
  tfae_have 3 → 1 := fun h3 ↦ ContinuousLinearMap.ext fun g ↦ ext_inner_right 𝕜 fun f ↦ by
    rw [inner_controlledDualGFrameCLM_left he hPsa hΛ_m hΛb hΓ_m hΓb g f, one_apply_eq_self,
      (h3 f g).1]
  tfae_finish
/-- Both members of any `(P, Q)`-controlled continuous dual pair are controlled $g$-frames. -/
theorem theorem_3_4_frames (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ)
    (hdual : IsControlledContinuousDualGFrame he μ P Q Λ Γ) :
    IsControlledContinuousGFrame μ P P Λ ∧ IsControlledContinuousGFrame μ Q Q Γ :=
  let ⟨⟨_, hB_Λ⟩, ⟨_, hB_Γ⟩, h1⟩ := hdual
  theorem_3_3_repaired he hP hQ hΛ_m hΓ_m hB_Λ hB_Γ zero_lt_one (fun f ↦ by simp [h1])
    (Function.Surjective.denseRange fun y ↦ ⟨y, by simp [h1]⟩)
omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- Monotone-exhaustion criterion: if `T : FiberDirectIntegralL2 he μ →L[𝕜] H` with `‖T‖ ≤ √B`
(`0 ≤ B`) weakly represents `w ↦ (χ w).adjoint (s w)` on a σ-finite measure space, then `χ` is
a continuous `B`-$g$-Bessel family. -/
theorem isContinuousGBesselWithBound_of_weak_synthesis [SigmaFinite μ] {χ : ∀ w : Ω, H →L[𝕜] K w}
    (hχ_m : IsMeasurableGFamily e μ χ) {B : ℝ} (hB : 0 ≤ B)
    {T : FiberDirectIntegralL2 he μ →L[𝕜] H} (hT_norm : ‖T‖ ≤ Real.sqrt B)
    (hT : ∀ (s : ∀ w : Ω, K w) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (g : H),
      Integrable (fun w ↦ ⟪(χ w).adjoint (s w), g⟫_𝕜) μ ∧
        ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 = ∫ w, ⟪(χ w).adjoint (s w), g⟫_𝕜 ∂μ) :
    IsContinuousGBesselWithBound μ χ B := by
  refine ⟨hB, fun g ↦ ?_⟩
  let u : ∀ w : Ω, K w := fun w ↦ χ w g; have hu_meas := hχ_m g
  have hnorm_aem := (he.aestronglyMeasurable_norm hu_meas).aemeasurable
  let φ : Ω → ℝ := hnorm_aem.mk (fun w ↦ ‖u w‖)
  have hφ_ae : (fun w ↦ ‖u w‖) =ᵐ[μ] φ := hnorm_aem.ae_eq_mk
  let J : ℕ → Set Ω := fun n ↦ spanningSets μ n ∩ {w : Ω | φ w ≤ (n : ℝ)}
  have hJ_meas (n : ℕ) : MeasurableSet (J n) := (measurableSet_spanningSets μ n).inter
    (measurableSet_le hnorm_aem.measurable_mk measurable_const)
  have hJ_lt (n : ℕ) : μ (J n) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt
    (measure_spanningSets_lt_top μ n)
  have hJ_mono : Monotone J := fun m n hmn w hw ↦
    ⟨monotone_spanningSets μ hmn hw.1, show φ w ≤ (n : ℝ) from hw.2.trans (Nat.cast_le.mpr hmn)⟩
  have hstep (n : ℕ) : Integrable (fun w ↦ ‖u w‖ ^ 2) (μ.restrict (J n)) ∧
      ∫ w in J n, ‖u w‖ ^ 2 ∂μ ≤ B * ‖g‖ ^ 2 := by
    let sn : ∀ w : Ω, K w := InnerProductSpace.fiberTrunc (J n) u
    have hsn_ae_le : (fun w ↦ ‖sn w‖ ^ 2) ≤ᵐ[μ] (J n).indicator (fun _ ↦ (n : ℝ) ^ 2) := by
      filter_upwards [hφ_ae] with w hw; by_cases hwJ : w ∈ J n
      · simp only [sn, InnerProductSpace.fiberTrunc_of_mem hwJ, Set.indicator_of_mem hwJ]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw.trans_le hwJ.2) 2
      · simp [sn, hwJ]
    have hsn_norm_int : Integrable (fun w ↦ ‖sn w‖ ^ 2) μ :=
      ((integrable_indicator_iff (hJ_meas n)).mpr (integrableOn_const (hJ_lt n).ne)).mono'
        (he.aestronglyMeasurable_norm_sq (hu_meas.fiberTrunc (hJ_meas n)))
        (hsn_ae_le.mono fun _ hw ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hw)
    have hsn_sq : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ sn :=
      ⟨hu_meas.fiberTrunc (hJ_meas n), hsn_norm_int⟩
    have hsn_ind : ((J n).indicator fun w ↦ ‖u w‖ ^ 2) = fun w ↦ ‖sn w‖ ^ 2 := funext fun w ↦ by
      by_cases hwJ : w ∈ J n <;> simp [sn, hwJ]
    have hint_real : Integrable (fun w ↦ ‖u w‖ ^ 2) (μ.restrict (J n)) :=
      (integrable_indicator_iff (hJ_meas n)).mp (hsn_ind.symm ▸ hsn_norm_int)
    refine ⟨hint_real, ?_⟩
    have hnorm_sn_sq : ‖FiberDirectIntegralL2.mk he μ sn hsn_sq‖ ^ 2 =
        ∫ w in J n, ‖u w‖ ^ 2 ∂μ := by
      rw [FiberDirectIntegralL2.norm_sq_mk, ← hsn_ind, integral_indicator (hJ_meas n)]
    have hpt_inner : (fun w ↦ ⟪(χ w).adjoint (sn w), g⟫_𝕜) =
        (J n).indicator (fun w ↦ ((‖u w‖ ^ 2 : ℝ) : 𝕜)) := by
      ext w; rw [(χ w).adjoint_inner_left]; by_cases hwJ : w ∈ J n
      · simp [sn, hwJ, u, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      · simp [sn, hwJ]
    set I : ℝ := ∫ w in J n, ‖u w‖ ^ 2 ∂μ
    have hI_nn : 0 ≤ I := setIntegral_nonneg (hJ_meas n) fun _ _ ↦ sq_nonneg _
    have hre_eq : I = RCLike.re ⟪T (FiberDirectIntegralL2.mk he μ sn hsn_sq), g⟫_𝕜 := by
      rw [(hT sn hsn_sq g).2, hpt_inner, integral_indicator (hJ_meas n),
        show (∫ w in J n, ((‖u w‖ ^ 2 : ℝ) : 𝕜) ∂μ) = ((I : ℝ) : 𝕜) from
          (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm hint_real, RCLike.ofReal_re]
    have hnorm_sn : ‖FiberDirectIntegralL2.mk he μ sn hsn_sq‖ = Real.sqrt I := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sn_sq]
    have hcs : I ≤ Real.sqrt B * Real.sqrt I * ‖g‖ :=
      hre_eq.trans_le <| ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans <|
        (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg g)).trans <| by
          rw [hnorm_sn]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hT_norm (Real.sqrt_nonneg I)) (norm_nonneg g)
    by_cases hI0 : Real.sqrt I = 0
    · rw [Real.sqrt_eq_zero hI_nn] at hI0; rw [hI0]; exact mul_nonneg hB (sq_nonneg ‖g‖)
    · have hrt_le : Real.sqrt I ≤ Real.sqrt B * ‖g‖ := le_of_mul_le_mul_right
        (by nlinarith [Real.mul_self_sqrt hI_nn] :
          Real.sqrt I * Real.sqrt I ≤ (Real.sqrt B * ‖g‖) * Real.sqrt I)
        (lt_of_le_of_ne (Real.sqrt_nonneg I) (Ne.symm hI0))
      exact (Real.sq_sqrt hI_nn).symm.trans_le ((pow_le_pow_left₀ (Real.sqrt_nonneg I) hrt_le
        2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB]))
  let fn : ℕ → Ω → ℝ≥0∞ := fun n ↦ (J n).indicator fun w ↦ ENNReal.ofReal (‖u w‖ ^ 2)
  have hfn_meas (n : ℕ) : AEMeasurable (fn n) μ :=
    ((he.aestronglyMeasurable_norm_sq hu_meas).aemeasurable.ennreal_ofReal).indicator (hJ_meas n)
  have hl_sup : ∫⁻ w, ⨆ n, fn n w ∂μ ≤ ENNReal.ofReal (B * ‖g‖ ^ 2) := by
    rw [lintegral_iSup' hfn_meas (ae_of_all μ fun w m n hmn ↦ by
      by_cases hwm : w ∈ J m; · simp [fn, hwm, hJ_mono hmn hwm]
      simp [fn, hwm])]
    refine iSup_le fun n ↦ ?_
    rw [show fn n = (J n).indicator fun w ↦ ENNReal.ofReal (‖u w‖ ^ 2) from rfl,
      lintegral_indicator (hJ_meas n), ← ofReal_integral_eq_lintegral_ofReal (hstep n).1
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hstep n).2
  have hae_sup : (fun w ↦ ⨆ n, fn n w) =ᵐ[μ] fun w ↦ ENNReal.ofReal (‖u w‖ ^ 2) := by
    filter_upwards [hφ_ae] with w _
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (iUnion_spanningSets μ ▸ Set.mem_univ w)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (φ w)
    have hwN : w ∈ J (max n₁ n₂) := ⟨monotone_spanningSets μ (le_max_left _ _) hn₁,
      hn₂.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
    exact le_antisymm (iSup_le fun n ↦ by by_cases hwn : w ∈ J n <;> simp [fn, hwn])
      (le_iSup_of_le (max n₁ n₂) (by simp [fn, hwN]))
  have hl_le : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2) ∂μ ≤ ENNReal.ofReal (B * ‖g‖ ^ 2) :=
    (lintegral_congr_ae hae_sup.symm).trans_le hl_sup
  have hint_u : Integrable (fun w ↦ ‖u w‖ ^ 2) μ := ⟨he.aestronglyMeasurable_norm_sq hu_meas,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun _ ↦ sq_nonneg _)).mpr
      (hl_le.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hint_u, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg ‖g‖))).mp <|
    (ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all μ fun _ ↦ sq_nonneg _)).trans_le hl_le⟩
/-- Norm-bound characterization `‖T_{PΛP}‖ ≤ √B` when `Λ` is already continuous $g$-Bessel. -/
theorem isControlledContinuousGBesselWithBound_self_iff_norm_le (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hbess : IsContinuousGBessel μ Λ) {B : ℝ} (hB : 0 ≤ B) :
    IsControlledContinuousGBesselWithBound μ P P Λ B ↔
      ‖controlledGSynthesisCLM he μ P P Λ‖ ≤ Real.sqrt B := by
  have hsqrt_P : CFC.sqrt (P ∘L P) = P := cfcSqrt_comp_self_eq hP.nonneg
  rw [← adjoint_controlledGAnalysisCLM, LinearIsometryEquiv.norm_map]; constructor
  · intro h; refine opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
    have hrt := Real.sqrt_le_sqrt ((norm_controlledGAnalysisCLM_apply_sq he hΛ_m hbess f).trans_le
      (hsqrt_P.symm ▸ ((isContinuousGBesselWithBound_comp_of_self h).2 f).2))
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg f)] at hrt
  · intro hle; obtain ⟨B₀, hB₀⟩ := hbess
    refine isControlledContinuousGBesselWithBound_sq_of_bound hP.isUnit hB
      fun f ↦ ⟨((hB₀.comp_right P).2 f).1, ?_⟩
    rw [← hsqrt_P, ← norm_controlledGAnalysisCLM_apply_sq he hΛ_m ⟨B₀, hB₀⟩ f]
    exact (pow_le_pow_left₀ (norm_nonneg _) (((controlledGAnalysisCLM he μ P P Λ).le_opNorm
      f).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg f))) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hB])
/-- Norm-bound characterization `‖T_{PΛQ}‖ ≤ √B` under commutativity when `Λ` is $g$-Bessel. -/
theorem isControlledContinuousGBesselWithBound_commute_iff_norm_le
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hbess : IsContinuousGBessel μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) {B : ℝ}
    (hB : 0 ≤ B) :
    IsControlledContinuousGBesselWithBound μ P Q Λ B ↔
      ‖controlledGSynthesisCLM he μ P Q Λ‖ ≤ Real.sqrt B := by
  let A := controlledGAnalysisCLM he μ P Q Λ
  have hfac := controlledGFrameCLM_eq_synthesis_comp_analysis he hP.nonneg hQ.nonneg hPQ
    hΛ_m hbess hPS hQS
  have hform (f : H) : (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = ((‖A f‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← inner_self_controlledGFrameCLM he hQ.nonneg.isSelfAdjoint hΛ_m hbess f, hfac,
      comp_apply, ← adjoint_controlledGAnalysisCLM, A.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [← adjoint_controlledGAnalysisCLM, LinearIsometryEquiv.norm_map]; constructor
  · intro h; refine opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
    have hle_f := h.integral_le f; rw [hform f, RCLike.ofReal_re] at hle_f
    have hrt := Real.sqrt_le_sqrt hle_f
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg f)] at hrt
  · intro hle; refine ⟨hbess, hB, fun f ↦ ⟨he.integrable_inner
      (hΛ_m.isSquareIntegrableFiberSection_apply hbess (Q f))
      (hΛ_m.isSquareIntegrableFiberSection_apply hbess (P f)),
      by rw [hform f, RCLike.ofReal_im], ?_⟩⟩
    rw [hform f, RCLike.ofReal_re]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg f))) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hB])
private lemma exists_controlled_weak_synthesis_iff [SigmaFinite μ]
    (hΛ_m : IsMeasurableGFamily e μ Λ) {B : ℝ} (hB : 0 ≤ B) :
    (IsContinuousGBesselWithBound μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) B ∧
      ‖controlledGSynthesisCLM he μ P Q Λ‖ ≤ Real.sqrt B) ↔
      ∃ T : FiberDirectIntegralL2 he μ →L[𝕜] H, ‖T‖ ≤ Real.sqrt B ∧
        ∀ (s : ∀ w : Ω, K w) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (g : H),
          Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_𝕜) μ ∧
            ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 =
              ∫ w, ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_𝕜 ∂μ := by
  let χ : ∀ w : Ω, H →L[𝕜] K w := fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))
  have hadj (w : Ω) (y : K w) : (χ w).adjoint y = CFC.sqrt (P ∘L Q) ((Λ w).adjoint y) := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt, comp_apply]
  constructor
  · rintro ⟨hχ_B, hnorm⟩; refine ⟨controlledGSynthesisCLM he μ P Q Λ, hnorm, fun s hs g ↦ ?_⟩
    have heq_fn : (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_𝕜) =
        fun w ↦ ⟪s w, χ w g⟫_𝕜 := funext fun w ↦ by rw [← hadj w (s w), (χ w).adjoint_inner_left]
    rw [heq_fn, controlledGSynthesisCLM_def]
    exact ⟨he.integrable_inner hs ((hΛ_m.comp_right _).isSquareIntegrableFiberSection_apply
      hχ_B.isContinuousGBessel g), inner_contGSynthesisCLM_mk_left he (hΛ_m.comp_right _)
        hχ_B.isContinuousGBessel s hs g⟩
  · rintro ⟨T, hT_norm, hT⟩
    have hT' (s : ∀ w : Ω, K w) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (g : H) :
        Integrable (fun w ↦ ⟪(χ w).adjoint (s w), g⟫_𝕜) μ ∧
          ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 = ∫ w, ⟪(χ w).adjoint (s w), g⟫_𝕜 ∂μ := by
      simpa only [hadj] using hT s hs g
    have hχ_B := isContinuousGBesselWithBound_of_weak_synthesis he (hΛ_m.comp_right _) hB
      hT_norm hT'
    refine ⟨hχ_B, (?_ : T = controlledGSynthesisCLM he μ P Q Λ) ▸ hT_norm⟩
    refine ContinuousLinearMap.ext fun z ↦ Quotient.inductionOn z fun ⟨s, hs⟩ ↦
      ext_inner_right 𝕜 fun g ↦ ?_
    change ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 =
      ⟪controlledGSynthesisCLM he μ P Q Λ (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜
    rw [(hT s hs g).2, controlledGSynthesisCLM_def, inner_contGSynthesisCLM_mk_left he
      (hΛ_m.comp_right _) hχ_B.isContinuousGBessel s hs g]
    congr 1 with w; rw [← hadj w (s w), (χ w).adjoint_inner_left]
/-- Unconditional `Q = P` characterization of `(P, P)`-controlled continuous `B`-$g$-Bessel
families via existence of a bounded weak synthesis operator `T` with `‖T‖ ≤ √B`. -/
theorem theorem_3_5_self_iff [SigmaFinite μ] (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) {B : ℝ} (hB : 0 ≤ B) :
    IsControlledContinuousGBesselWithBound μ P P Λ B ↔
      ∃ T : FiberDirectIntegralL2 he μ →L[𝕜] H, ‖T‖ ≤ Real.sqrt B ∧
        ∀ (s : ∀ w : Ω, K w) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (g : H),
          Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L P) ((Λ w).adjoint (s w)), g⟫_𝕜) μ ∧
            ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 =
              ∫ w, ⟪CFC.sqrt (P ∘L P) ((Λ w).adjoint (s w)), g⟫_𝕜 ∂μ := by
  rw [← exists_controlled_weak_synthesis_iff he hΛ_m hB]
  have hsqrt_P : CFC.sqrt (P ∘L P) = P := cfcSqrt_comp_self_eq hP.nonneg
  refine ⟨fun h ↦ ⟨hsqrt_P.symm ▸ isContinuousGBesselWithBound_comp_of_self h,
    (isControlledContinuousGBesselWithBound_self_iff_norm_le he hP hΛ_m h.isContinuousGBessel
      hB).mp h⟩, fun ⟨hχ_B, _⟩ ↦ isControlledContinuousGBesselWithBound_sq_of_bound hP.isUnit hB
        fun f ↦ by simpa only [hsqrt_P, comp_apply] using hχ_B.2 f⟩
/-- Commuting `(P, Q)` characterization of `(P, Q)`-controlled continuous `B`-$g$-Bessel families
via existence of a bounded weak synthesis operator `T` with `‖T‖ ≤ √B`. -/
theorem theorem_3_5_commute_iff [SigmaFinite μ] (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) {B : ℝ}
    (hB : 0 ≤ B) :
    IsControlledContinuousGBesselWithBound μ P Q Λ B ↔
      ∃ T : FiberDirectIntegralL2 he μ →L[𝕜] H, ‖T‖ ≤ Real.sqrt B ∧
        ∀ (s : ∀ w : Ω, K w) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (g : H),
          Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_𝕜) μ ∧
            ⟪T (FiberDirectIntegralL2.mk he μ s hs), g⟫_𝕜 =
              ∫ w, ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_𝕜 ∂μ := by
  rw [← exists_controlled_weak_synthesis_iff he hΛ_m hB]; constructor
  · intro h; have hbess := h.isContinuousGBessel; have hle := h.integral_le
    refine ⟨⟨hB, fun f ↦ ⟨hbess.integrable (CFC.sqrt (P ∘L Q) f), ?_⟩⟩,
      (isControlledContinuousGBesselWithBound_commute_iff_norm_le he hP hQ hPQ hΛ_m hbess
        hPS hQS hB).mp h⟩
    have hle_f := hle f; rwa [(integral_controlled_eq_cfcSqrt_of_commute he hP.nonneg hQ.nonneg
      hPQ hΛ_m hbess hPS hQS f).1, RCLike.ofReal_re] at hle_f
  · rintro ⟨hχ_B, hnorm⟩
    have hPQsp : _root_.IsStrictlyPositive (P ∘L Q) := isStrictlyPositive_comp hP hQ hPQ
    have hbess : IsContinuousGBessel μ Λ := by
      rw [show Λ = fun w ↦ ((Λ w).comp (CFC.sqrt (P ∘L Q))).comp (invSqrt (P ∘L Q)) by
        ext w f; simp [cfcSqrt_apply_invSqrt hPQsp]]
      exact (hχ_B.comp_right (invSqrt (P ∘L Q))).isContinuousGBessel
    exact (isControlledContinuousGBesselWithBound_commute_iff_norm_le he hP hQ hPQ hΛ_m hbess
      hPS hQS hB).mpr hnorm
/-- General measure-space left-inverse characterization `T_{QΓQ} ∘L T_{PΛP}^* = 1`. -/
theorem theorem_3_6_leftInverse_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΛ : IsControlledContinuousGFrame μ P P Λ)
    (hΓ : IsControlledContinuousGFrame μ Q Q Γ) :
    IsControlledContinuousDualGFrame he μ P Q Λ Γ ↔
      (controlledGSynthesisCLM he μ Q Q Γ).comp (controlledGAnalysisCLM he μ P P Λ) = 1 := by
  rw [← controlledDualGFrameCLM_eq_synthesis_comp_analysis he hQ.nonneg hP.nonneg hΓ_m
    hΓ.isContinuousGBessel hΛ_m hΛ.isContinuousGBessel]
  exact ⟨fun h ↦ (h.symm hP.nonneg.isSelfAdjoint hQ.nonneg.isSelfAdjoint).2.2,
    fun h ↦ IsControlledContinuousDualGFrame.symm hQ.nonneg.isSelfAdjoint hP.nonneg.isSelfAdjoint
      ⟨hΓ.isControlledContinuousGBessel, hΛ.isControlledContinuousGBessel, h⟩⟩
/-- Action of `controlledGSynthesisCLM he μ Q Q Γ` on `diracFiberSection`. -/
theorem controlledGSynthesisCLM_diracFiberSection (hQ : 0 ≤ Q) (hΓ_m : IsMeasurableGFamily e μ Γ)
    (hΓ_b : IsContinuousGBessel μ Γ) (w : Ω) (hw_meas : MeasurableSet ({w} : Set Ω))
    (hw_lt : μ {w} < ⊤) (y : K w) :
    controlledGSynthesisCLM he μ Q Q Γ (diracFiberSection he μ w hw_meas hw_lt y) =
      (μ.real {w} : 𝕜) • Q ((Γ w).adjoint y) :=
  let ⟨_, hB⟩ := hΓ_b; ext_inner_right 𝕜 fun g ↦ by
    rw [controlledGSynthesisCLM_def, inner_contGSynthesisCLM_left,
      contGAnalysisCLM_apply he (hΓ_m.comp_right _) (hB.comp_right _).isContinuousGBessel g,
      inner_diracFiberSection_mk, comp_apply, cfcSqrt_comp_self_eq hQ, ← (Γ w).adjoint_inner_left,
      ← Q.adjoint_inner_left, (nonneg_iff_isPositive.mp hQ).isSelfAdjoint.adjoint_eq,
      inner_smul_left, RCLike.conj_ofReal]
private lemma dual_unit_atom_span_iff [MeasurableSingletonClass Ω] (hμ : ∀ w : Ω, μ {w} = 1)
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ)
    (hΛ : IsControlledContinuousGFrame μ P P Λ) (hΓ : IsControlledContinuousGFrame μ Q Q Γ)
    (e_basis : ∀ w : Ω, Set (K w))
    (hdense : ∀ w : Ω, Dense (Submodule.span 𝕜 (e_basis w) : Set (K w))) :
    IsControlledContinuousDualGFrame he μ P Q Λ Γ ↔ ∃ U : FiberDirectIntegralL2 he μ →L[𝕜] H,
      U.comp (controlledGAnalysisCLM he μ P P Λ) = 1 ∧
      ∀ (w : Ω), ∀ y ∈ e_basis w, Q ((Γ w).adjoint y) = U (diracFiberSection he μ w
        (MeasurableSet.singleton w) (by rw [hμ w]; exact ENNReal.one_lt_top) y) := by
  rw [theorem_3_6_leftInverse_iff he hP hQ hΛ_m hΓ_m hΛ hΓ]; constructor
  · intro hleft; refine ⟨controlledGSynthesisCLM he μ Q Q Γ, hleft, fun w y _ ↦ ?_⟩
    rw [controlledGSynthesisCLM_diracFiberSection he hQ.nonneg hΓ_m hΓ.isContinuousGBessel]
    simp [Measure.real, hμ w]
  · rintro ⟨U, hU_left, hU_dirac⟩
    suffices hU_eq : controlledGSynthesisCLM he μ Q Q Γ = U by rwa [hU_eq]
    let V := controlledGSynthesisCLM he μ Q Q Γ - U
    let δ (w : Ω) := diracFiberSectionCLM he μ w (MeasurableSet.singleton w)
      (by rw [hμ w]; exact ENNReal.one_lt_top)
    have hV_dirac (w : Ω) (y : K w) : V (δ w y) = 0 := by
      let Lw := V.comp (δ w)
      have hker : Submodule.span 𝕜 (e_basis w) ≤ LinearMap.ker Lw.toLinearMap :=
        Submodule.span_le.mpr fun y hy ↦ by
          change Lw y = 0; rw [comp_apply, diracFiberSectionCLM_apply, sub_apply,
            controlledGSynthesisCLM_diracFiberSection he hQ.nonneg hΓ_m hΓ.isContinuousGBessel,
            hU_dirac w y hy]; simp [Measure.real, hμ w]
      exact closure_minimal (fun z hz ↦ hker hz) (isClosed_singleton.preimage Lw.continuous)
        (by rw [(hdense w).closure_eq]; trivial)
    have hVadj : V.adjoint = 0 := ContinuousLinearMap.ext fun g ↦ by
      obtain ⟨_, hmk⟩ := isSquareIntegrable_and_mk_evalUnitAtomCLM he hμ (V.adjoint g)
      have heval0 : (fun w ↦ evalUnitAtomCLM he hμ w (V.adjoint g)) = 0 := funext fun w ↦
        ext_inner_left 𝕜 fun y ↦ by
          rw [evalUnitAtomCLM, adjoint_inner_right, V.adjoint_inner_right, hV_dirac w y,
            inner_zero_left, Pi.zero_apply, inner_zero_right]
      rw [← hmk]; simp only [heval0]; exact FiberDirectIntegralL2.mk_zero he μ
    exact sub_eq_zero.mp (by rw [← V.adjoint_adjoint, hVadj, map_zero] : V = 0)
/-- Unit-atom Dirac-section characterization of `(P, Q)`-controlled continuous dual $g$-frames
along a continuous orthonormal basis `{basis w v}_{v ∈ Ω_sub w}`. -/
theorem theorem_3_6_basis_iff [MeasurableSingletonClass Ω] (hμ : ∀ w : Ω, μ {w} = 1)
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ)
    (hΛ : IsControlledContinuousGFrame μ P P Λ) (hΓ : IsControlledContinuousGFrame μ Q Q Γ)
    {Ω_sub : Ω → Set Ω} {basis : ∀ w : Ω, Ω → K w}
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) :
    IsControlledContinuousDualGFrame he μ P Q Λ Γ ↔ ∃ U : FiberDirectIntegralL2 he μ →L[𝕜] H,
      U.comp (controlledGAnalysisCLM he μ P P Λ) = 1 ∧
      ∀ (w : Ω), ∀ v ∈ Ω_sub w, Q ((Γ w).adjoint (basis w v)) = U (diracFiberSection he μ w
        (MeasurableSet.singleton w) (by rw [hμ w]; exact ENNReal.one_lt_top) (basis w v)) := by
  rw [dual_unit_atom_span_iff he hμ hP hQ hΛ_m hΓ_m hΛ hΓ (fun w ↦ basis w '' Ω_sub w)
    hb.dense_span_image]
  exact ⟨fun ⟨U, h1, h2⟩ ↦ ⟨U, h1, fun w v hv ↦ h2 w _ ⟨v, hv, rfl⟩⟩,
    fun ⟨U, h1, h2⟩ ↦ ⟨U, h1, by rintro w _ ⟨v, hv, rfl⟩; exact h2 w v hv⟩⟩
/-- Counting-measure Dirac-section characterization along a continuous orthonormal basis. -/
theorem theorem_3_6_count_basis_iff [MeasurableSingletonClass Ω]
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hΛ_m : IsMeasurableGFamily e Measure.count Λ) (hΓ_m : IsMeasurableGFamily e Measure.count Γ)
    (hΛ : IsControlledContinuousGFrame Measure.count P P Λ)
    (hΓ : IsControlledContinuousGFrame Measure.count Q Q Γ) {Ω_sub : Ω → Set Ω}
    {basis : ∀ w : Ω, Ω → K w}
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) Measure.count Ω_sub basis) :
    IsControlledContinuousDualGFrame he Measure.count P Q Λ Γ ↔
      ∃ U : FiberDirectIntegralL2 he Measure.count →L[𝕜] H,
        U.comp (controlledGAnalysisCLM he Measure.count P P Λ) = 1 ∧
        ∀ (w : Ω), ∀ v ∈ Ω_sub w, Q ((Γ w).adjoint (basis w v)) = U (diracFiberSection he
          Measure.count w (MeasurableSet.singleton w) (by simp) (basis w v)) :=
  theorem_3_6_basis_iff he (fun _ ↦ by simp) hP hQ hΛ_m hΓ_m hΛ hΓ hb
/-- Counting-measure Dirac-section characterization of `(P, Q)`-controlled dual $g$-frames. -/
theorem theorem_3_6_count_iff [MeasurableSingletonClass Ω] (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hΛ_m : IsMeasurableGFamily e Measure.count Λ)
    (hΓ_m : IsMeasurableGFamily e Measure.count Γ)
    (hΛ : IsControlledContinuousGFrame Measure.count P P Λ)
    (hΓ : IsControlledContinuousGFrame Measure.count Q Q Γ) (e_basis : ∀ w : Ω, Set (K w))
    (hdense : ∀ w : Ω, Dense (Submodule.span 𝕜 (e_basis w) : Set (K w))) :
    IsControlledContinuousDualGFrame he Measure.count P Q Λ Γ ↔
      ∃ U : FiberDirectIntegralL2 he Measure.count →L[𝕜] H,
        U.comp (controlledGAnalysisCLM he Measure.count P P Λ) = 1 ∧
        ∀ (w : Ω), ∀ y ∈ e_basis w, Q ((Γ w).adjoint y) =
          U (diracFiberSection he Measure.count w (MeasurableSet.singleton w) (by simp) y) :=
  dual_unit_atom_span_iff he (fun _ ↦ by simp) hP hQ hΛ_m hΓ_m hΛ hΓ e_basis hdense
/-- `S_{PΛP}` is unconditionally strictly positive for any `(P, P)`-controlled $g$-frame `Λ`. -/
theorem isStrictlyPositive_controlledGFrameCLM_self (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΛ : IsControlledContinuousGFrame μ P P Λ) :
    _root_.IsStrictlyPositive (controlledGFrameCLM he μ P P Λ) := by
  obtain ⟨A, B, hAB⟩ := hΛ
  have hΛP := (isControlledContinuousGFrameWithBounds_self_iff hP.isUnit).mp hAB
  rw [isStrictlyPositive_iff_isPositive_and_isUnit,
    ← contGFrameCLM_comp_eq_controlledGFrameCLM_self he hP.nonneg.isSelfAdjoint hΛ_m
      hAB.isContinuousGBessel]
  exact ⟨isPositive_contGFrameCLM he μ _, (isContinuousGFrame_iff_isUnit_contGFrameCLM he
    (hΛ_m.comp_right P)).mp hΛP.isContinuousGFrame⟩
/-- `canonicalPControlledDual` is measurable, a `(B⁻¹, A⁻¹)`-$g$-frame, and a `P`-dual of `Λ`. -/
theorem isPControlledContinuousDualGFrame_canonicalPControlledDual
    (hP : _root_.IsStrictlyPositive P) (hΛ_m : IsMeasurableGFamily e μ Λ) {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P P Λ A B) :
    IsMeasurableGFamily e μ (canonicalPControlledDual he μ P Λ) ∧
      IsControlledContinuousGFrameWithBounds μ 1 1 (canonicalPControlledDual he μ P Λ) B⁻¹ A⁻¹ ∧
      IsPControlledContinuousDualGFrame he μ P Λ (canonicalPControlledDual he μ P Λ) := by
  let Φ := canonicalPControlledDual he μ P Λ; have hPsa := hP.nonneg.isSelfAdjoint
  have hΛP := (isControlledContinuousGFrameWithBounds_self_iff hP.isUnit).mp hΛ
  have hcanon_eq : Φ = canonicalDualContinuousGFrame he μ (fun w ↦ (Λ w).comp P) := by
    ext w f; simp [Φ, canonicalDualContinuousGFrame_apply,
      contGFrameCLM_comp_eq_controlledGFrameCLM_self he hPsa hΛ_m hΛ.isContinuousGBessel]
  have hbounds : IsControlledContinuousGFrameWithBounds μ 1 1 Φ B⁻¹ A⁻¹ :=
    isControlledContinuousGFrameWithBounds_one_iff.mpr
      (hcanon_eq ▸ hΛP.canonicalDualContinuousGFrame he (hΛ_m.comp_right P))
  have hdual_eq : controlledDualGFrameCLM he μ P 1 Λ Φ = 1 := by
    rw [show controlledDualGFrameCLM he μ P 1 Λ Φ = P.comp (contGMixedFrameCLM he μ Λ Φ) by
        ext f; simp, comp_contGMixedFrameCLM he hΛ_m hΛ.isContinuousGBessel P,
      show (fun w ↦ (Λ w).comp P.adjoint) = fun w ↦ (Λ w).comp P by ext w f; rw [hPsa.adjoint_eq],
      hcanon_eq]
    exact contGMixedFrameCLM_canonicalDual_right he (hΛ_m.comp_right P) hΛP.isContinuousGFrame
  exact ⟨hΛ_m.comp_right _, hbounds, ⟨⟨B, hΛ.isControlledContinuousGBesselWithBound⟩,
    ⟨A⁻¹, hbounds.isControlledContinuousGBesselWithBound⟩, hdual_eq⟩⟩
omit [∀ w, CompleteSpace (K w)] in
private lemma controlledGAnalysisCLM_one :
    controlledGAnalysisCLM he μ 1 1 Λ = contGAnalysisCLM he μ Λ := by
  rw [controlledGAnalysisCLM_def, cfcSqrt_comp_self_eq zero_le_one]; rfl
/-- Forward parameterization of `P`-controlled duals via `T_{PΛP} ∘L T = 0` and `T_Ψ^* = T`. -/
theorem theorem_3_7_of_operator (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P P Λ A B)
    {T : H →L[𝕜] FiberDirectIntegralL2 he μ}
    (hT_ker : (controlledGSynthesisCLM he μ P P Λ).comp T = 0) {Ψ : ∀ w : Ω, H →L[𝕜] K w}
    (hΨ_m : IsMeasurableGFamily e μ Ψ) (hΨ_b : IsContinuousGBessel μ Ψ)
    (hΨ_T : contGAnalysisCLM he μ Ψ = T) :
    IsMeasurableGFamily e μ (fun w ↦ Ψ w + canonicalPControlledDual he μ P Λ w) ∧
      IsControlledContinuousGBesselWithBound μ 1 1
        (fun w ↦ Ψ w + canonicalPControlledDual he μ P Λ w) (2 * (A⁻¹ + ‖T‖ ^ 2)) ∧
      IsPControlledContinuousDualGFrame he μ P Λ
        (fun w ↦ Ψ w + canonicalPControlledDual he μ P Λ w) := by
  let Φ := canonicalPControlledDual he μ P Λ
  obtain ⟨hΦ_m, hΦ_bd, hΦ_dual⟩ :=
    isPControlledContinuousDualGFrame_canonicalPControlledDual he hP hΛ_m hΛ
  have hΦ_b := (isControlledContinuousGFrameWithBounds_one_iff.mp
    hΦ_bd).isContinuousGBesselWithBound
  have hsum_ord := isContinuousGBesselWithBound_add he hΨ_m hΦ_m
    (besselWithBound_of_analysis_eq he hΨ_m hΨ_b hΨ_T) hΦ_b
  have hsum_ctrl : IsControlledContinuousGBesselWithBound μ 1 1 (fun w ↦ Ψ w + Φ w)
      (2 * (A⁻¹ + ‖T‖ ^ 2)) := by
    rw [show 2 * (A⁻¹ + ‖T‖ ^ 2) = 2 * (‖T‖ ^ 2 + A⁻¹) by ring]
    exact isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one hsum_ord.nonneg
      fun f ↦ by simpa [Φ] using hsum_ord.2 f
  have hadd_an : contGAnalysisCLM he μ (fun w ↦ Ψ w + Φ w) = T + contGAnalysisCLM he μ Φ :=
    ContinuousLinearMap.ext fun f ↦ by
      rw [← hΨ_T, add_apply, contGAnalysisCLM_apply he (hΨ_m.add hΦ_m)
          hsum_ord.isContinuousGBessel f, contGAnalysisCLM_apply he hΨ_m hΨ_b f,
        contGAnalysisCLM_apply he hΦ_m hΦ_b.isContinuousGBessel f, FiberDirectIntegralL2.mk_add]
      exact FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
  have hdual_eq : controlledDualGFrameCLM he μ P 1 Λ (fun w ↦ Ψ w + Φ w) = 1 := by
    rw [controlledDualGFrameCLM_eq_synthesis_comp_analysis he hP.nonneg zero_le_one hΛ_m
        hΛ.isContinuousGBessel (hΨ_m.add hΦ_m) hsum_ctrl.isContinuousGBessel,
      controlledGAnalysisCLM_one he, hadd_an, comp_add, hT_ker, zero_add,
      ← controlledGAnalysisCLM_one he, ← controlledDualGFrameCLM_eq_synthesis_comp_analysis he
        hP.nonneg zero_le_one hΛ_m hΛ.isContinuousGBessel hΦ_m hΦ_b.isContinuousGBessel,
      hΦ_dual.2.2]
  exact ⟨hΨ_m.add hΦ_m, hsum_ctrl, ⟨⟨B, hΛ.isControlledContinuousGBesselWithBound⟩,
    ⟨_, hsum_ctrl⟩, hdual_eq⟩⟩
/-- Commuting forward parameterization with bound `2 * (B₀ * ‖S_{PΛP}^{-1} ∘L P‖^2 + ‖T‖^2)`. -/
theorem theorem_3_7_of_operator_commute (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) {A B B₀ : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P P Λ A B)
    (hΛ_B₀ : IsContinuousGBesselWithBound μ Λ B₀) (hPS : Commute P (contGFrameCLM he μ Λ))
    {T : H →L[𝕜] FiberDirectIntegralL2 he μ}
    (hT_ker : (controlledGSynthesisCLM he μ P P Λ).comp T = 0) {Ψ : ∀ w : Ω, H →L[𝕜] K w}
    (hΨ_m : IsMeasurableGFamily e μ Ψ) (hΨ_b : IsContinuousGBessel μ Ψ)
    (hΨ_T : contGAnalysisCLM he μ Ψ = T) :
    IsControlledContinuousGBesselWithBound μ 1 1
        (fun w ↦ Ψ w + paperCanonicalPControlledDual he μ P Λ w)
        (2 * (B₀ * ‖(Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P‖ ^ 2 + ‖T‖ ^ 2)) ∧
      IsPControlledContinuousDualGFrame he μ P Λ
        (fun w ↦ Ψ w + paperCanonicalPControlledDual he μ P Λ w) := by
  have hdual := (theorem_3_7_of_operator he hP hΛ_m hΛ hT_ker hΨ_m hΨ_b hΨ_T).2.2
  rw [canonicalPControlledDual_eq_paper_of_commute he hPS] at hdual
  let R := (Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P
  have hsum_ord := isContinuousGBesselWithBound_add he hΨ_m (hΛ_m.comp_right R)
    (besselWithBound_of_analysis_eq he hΨ_m hΨ_b hΨ_T) (hΛ_B₀.comp_right R)
  refine ⟨?_, hdual⟩
  rw [show 2 * (B₀ * ‖R‖ ^ 2 + ‖T‖ ^ 2) = 2 * (‖T‖ ^ 2 + B₀ * ‖R‖ ^ 2) by ring]
  exact isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one hsum_ord.nonneg
    fun f ↦ by simpa [paperCanonicalPControlledDual_apply, R] using hsum_ord.2 f
/-- Converse parameterization of `P`-controlled duals (`‖T‖ ^ 2 ≤ B₁ + A⁻¹ + 2 * √(B₁ * A⁻¹)`). -/
theorem theorem_3_7_to_operator (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ) {A B B₁ : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P P Λ A B)
    (hΓ_dual : IsPControlledContinuousDualGFrame he μ P Λ Γ)
    (hΓ_B₁ : IsControlledContinuousGBesselWithBound μ 1 1 Γ B₁) :
    let T := contGAnalysisCLM he μ (fun w ↦ Γ w - canonicalPControlledDual he μ P Λ w)
    (controlledGSynthesisCLM he μ P P Λ).comp T = 0 ∧
      ‖T‖ ^ 2 ≤ B₁ + A⁻¹ + 2 * Real.sqrt (B₁ * A⁻¹) ∧ ∀ f : H, ∃ hf,
        T f = FiberDirectIntegralL2.mk he μ
          (fun w ↦ Γ w f - canonicalPControlledDual he μ P Λ w f) hf := by
  let Φ := canonicalPControlledDual he μ P Λ
  obtain ⟨hΦ_m, hΦ_bd, hΦ_dual⟩ :=
    isPControlledContinuousDualGFrame_canonicalPControlledDual he hP hΛ_m hΛ
  have hΦ_b := (isControlledContinuousGFrameWithBounds_one_iff.mp
    hΦ_bd).isContinuousGBesselWithBound
  have hΓ_ord : IsContinuousGBesselWithBound μ Γ B₁ :=
    ⟨hΓ_B₁.nonneg, fun f ↦ by simpa using (isContinuousGBesselWithBound_comp_of_self hΓ_B₁).2 f⟩
  have hdiff_b := isContinuousGBessel_sub he hΓ_m hΓ_ord.isContinuousGBessel hΦ_m
    hΦ_b.isContinuousGBessel
  let T := contGAnalysisCLM he μ (fun w ↦ Γ w - Φ w)
  have hT_sub : T = contGAnalysisCLM he μ Γ - contGAnalysisCLM he μ Φ :=
    ContinuousLinearMap.ext fun f ↦ by
      rw [sub_apply, contGAnalysisCLM_apply he (hΓ_m.sub hΦ_m) hdiff_b f,
        contGAnalysisCLM_apply he hΓ_m hΓ_ord.isContinuousGBessel f,
        contGAnalysisCLM_apply he hΦ_m hΦ_b.isContinuousGBessel f, FiberDirectIntegralL2.mk_sub]
      exact FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
  have hker : (controlledGSynthesisCLM he μ P P Λ).comp T = 0 := by
    rw [hT_sub, comp_sub, ← controlledGAnalysisCLM_one he, ← controlledGAnalysisCLM_one he,
      ← controlledDualGFrameCLM_eq_synthesis_comp_analysis he hP.nonneg zero_le_one hΛ_m
        hΛ.isContinuousGBessel hΓ_m hΓ_ord.isContinuousGBessel,
      ← controlledDualGFrameCLM_eq_synthesis_comp_analysis he hP.nonneg zero_le_one hΛ_m
        hΛ.isContinuousGBessel hΦ_m hΦ_b.isContinuousGBessel, hΓ_dual.2.2, hΦ_dual.2.2, sub_self]
  have hle : ‖T‖ ≤ Real.sqrt B₁ + Real.sqrt A⁻¹ := hT_sub ▸ (norm_sub_le _ _).trans
    (add_le_add (hΓ_ord.opNorm_contGAnalysisCLM_le he) (hΦ_b.opNorm_contGAnalysisCLM_le he))
  have hnorm_T : ‖T‖ ^ 2 ≤ B₁ + A⁻¹ + 2 * Real.sqrt (B₁ * A⁻¹) :=
    (pow_le_pow_left₀ (norm_nonneg T) hle 2).trans_eq <| by
      rw [add_sq, Real.sq_sqrt hΓ_B₁.nonneg, Real.sq_sqrt (inv_nonneg.mpr hΛ.lower_pos.le),
        mul_assoc, ← Real.sqrt_mul hΓ_B₁.nonneg]; ring
  exact ⟨hker, hnorm_T, fun f ↦ ⟨(hΓ_m.sub hΦ_m).isSquareIntegrableFiberSection_apply hdiff_b f,
    contGAnalysisCLM_apply he (hΓ_m.sub hΦ_m) hdiff_b f⟩⟩
/-- General measure-space biconditional parameterization of `P`-controlled continuous dual
$g$-frames via `T_{PΛP} ∘L T = 0`. -/
theorem theorem_3_7_iff (hP : _root_.IsStrictlyPositive P) (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΛ : IsControlledContinuousGFrame μ P P Λ) :
    IsPControlledContinuousDualGFrame he μ P Λ Γ ↔ ∃ T : H →L[𝕜] FiberDirectIntegralL2 he μ,
      (controlledGSynthesisCLM he μ P P Λ).comp T = 0 ∧ ∀ f : H, ∃ hf, T f =
        FiberDirectIntegralL2.mk he μ (fun w ↦ Γ w f - canonicalPControlledDual he μ P Λ w f)
          hf := by
  obtain ⟨A, B, hΛ_AB⟩ := hΛ; refine ⟨fun hdual ↦ ?_, fun ⟨T, hT_ker, hT_mk⟩ ↦ ?_⟩
  · obtain ⟨B₁, hΓ_B₁⟩ := hdual.2.1
    have hto := theorem_3_7_to_operator he hP hΛ_m hΓ_m hΛ_AB hdual hΓ_B₁
    exact ⟨_, hto.1, hto.2.2⟩
  · let Ψ : ∀ w : Ω, H →L[𝕜] K w := fun w ↦ Γ w - canonicalPControlledDual he μ P Λ w
    have hΨ_m : IsMeasurableGFamily e μ Ψ := hΓ_m.sub (hΛ_m.comp_right _)
    have hΨ_b : IsContinuousGBessel μ Ψ := ⟨‖T‖ ^ 2, sq_nonneg ‖T‖, fun f ↦ by
      obtain ⟨hf, hTf⟩ := hT_mk f; refine ⟨hf.2, (FiberDirectIntegralL2.norm_sq_mk he _
        hf).symm.trans_le ((hTf ▸ pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2).trans_eq
          (mul_pow ‖T‖ ‖f‖ 2))⟩⟩
    have hΨ_T : contGAnalysisCLM he μ Ψ = T := ContinuousLinearMap.ext fun f ↦ by
      obtain ⟨hf, hTf⟩ := hT_mk f; rw [contGAnalysisCLM_apply he hΨ_m hΨ_b f, hTf]
      exact FiberDirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    rw [show Γ = fun w ↦ Ψ w + canonicalPControlledDual he μ P Λ w by
      ext w f; exact (sub_add_cancel (Γ w f) _).symm]
    exact (theorem_3_7_of_operator he hP hΛ_m hΛ_AB hT_ker hΨ_m hΨ_b hΨ_T).2.2
/-- Commuting general measure-space biconditional using `paperCanonicalPControlledDual`. -/
theorem theorem_3_7_commute_iff (hP : _root_.IsStrictlyPositive P)
    (hΛ_m : IsMeasurableGFamily e μ Λ) (hΓ_m : IsMeasurableGFamily e μ Γ)
    (hΛ : IsControlledContinuousGFrame μ P P Λ) (hPS : Commute P (contGFrameCLM he μ Λ)) :
    IsPControlledContinuousDualGFrame he μ P Λ Γ ↔ ∃ T : H →L[𝕜] FiberDirectIntegralL2 he μ,
      (controlledGSynthesisCLM he μ P P Λ).comp T = 0 ∧ ∀ f : H, ∃ hf, T f =
        FiberDirectIntegralL2.mk he μ (fun w ↦ Γ w f - paperCanonicalPControlledDual he μ P Λ w f)
          hf := by
  rw [← canonicalPControlledDual_eq_paper_of_commute he hPS]; exact theorem_3_7_iff he hP hΛ_m
    hΓ_m hΛ
/-- Exact counting-measure biconditional parameterization of all `P`-controlled duals. -/
theorem theorem_3_7_count_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (hP : _root_.IsStrictlyPositive P) (hΛ : IsControlledContinuousGFrame Measure.count P P Λ) :
    IsPControlledContinuousDualGFrame he Measure.count P Λ Γ ↔
      ∃ T : H →L[𝕜] FiberDirectIntegralL2 he Measure.count,
        (controlledGSynthesisCLM he Measure.count P P Λ).comp T = 0 ∧ ∀ (w : Ω) (f : H), Γ w f =
          evalCountCLM he w (T f) + canonicalPControlledDual he Measure.count P Λ w f := by
  have hmeas_any (ξ : ∀ w : Ω, H →L[𝕜] K w) : IsMeasurableGFamily e Measure.count ξ := fun f n ↦
    (Measurable.of_discrete (f := fun w : Ω ↦ ⟪e n w, ξ w f⟫_𝕜)).aestronglyMeasurable
  rw [theorem_3_7_iff he hP (hmeas_any Λ) (hmeas_any Γ) hΛ]
  refine ⟨fun ⟨T, hT_ker, hT_mk⟩ ↦ ⟨T, hT_ker, fun w f ↦ ?_⟩,
    fun ⟨T, hT_ker, hΓ_eq⟩ ↦ ⟨T, hT_ker, fun f ↦ ?_⟩⟩
  · obtain ⟨hf, hTf⟩ := hT_mk f; rw [hTf, evalCountCLM_mk, sub_add_cancel]
  · obtain ⟨hz, hmk⟩ := isSquareIntegrable_and_mk_evalUnitAtomCLM he (fun _ ↦ by simp) (T f)
    have hpt : (fun w ↦ Γ w f - canonicalPControlledDual he Measure.count P Λ w f) =
        fun w ↦ evalCountCLM he w (T f) := funext fun w ↦ sub_eq_of_eq_add (hΓ_eq w f)
    exact ⟨hpt ▸ hz, hmk.symm.trans (FiberDirectIntegralL2.mk_eq_mk_iff.mpr
      (Eventually.of_forall fun w ↦ (congrFun hpt w).symm))⟩
/-- Commuting counting-measure biconditional using `paperCanonicalPControlledDual`. -/
theorem theorem_3_7_count_commute_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (hP : _root_.IsStrictlyPositive P) (hΛ : IsControlledContinuousGFrame Measure.count P P Λ)
    (hPS : Commute P (contGFrameCLM he Measure.count Λ)) :
    IsPControlledContinuousDualGFrame he Measure.count P Λ Γ ↔
      ∃ T : H →L[𝕜] FiberDirectIntegralL2 he Measure.count,
        (controlledGSynthesisCLM he Measure.count P P Λ).comp T = 0 ∧ ∀ (w : Ω) (f : H), Γ w f =
          evalCountCLM he w (T f) + paperCanonicalPControlledDual he Measure.count P Λ w f := by
  rw [← canonicalPControlledDual_eq_paper_of_commute he hPS]; exact theorem_3_7_count_iff he hP hΛ
end AlgebraComplete
end NonAlgebraTheorems
end CompleteOperators
end RCLikeCore

/-- Four-way equivalence over `ℂ` including quadratic norm reconstruction via polarization. -/
theorem theorem_3_4_tfae_complex {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
    [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)] {e : ℕ → ∀ w : Ω, K w}
    (he : IsMeasurableFiberSeq ℂ e) {μ : Measure Ω} {P Q : H →L[ℂ] H}
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    {Λ Γ : ∀ w : Ω, H →L[ℂ] K w} (hΛ_m : IsMeasurableGFamily e μ Λ)
    (hΓ_m : IsMeasurableGFamily e μ Γ) (hΛ : IsControlledContinuousGBessel μ P P Λ)
    (hΓ : IsControlledContinuousGBessel μ Q Q Γ) :
    [controlledDualGFrameCLM he μ P Q Λ Γ = 1, controlledDualGFrameCLM he μ Q P Γ Λ = 1,
      ∀ f g : H, ⟪g, f⟫_ℂ = (∫ w, ⟪Γ w (Q g), Λ w (P f)⟫_ℂ ∂μ) ∧
        ⟪g, f⟫_ℂ = (∫ w, ⟪Λ w (P g), Γ w (Q f)⟫_ℂ ∂μ),
      ∀ f : H, ((‖f‖ ^ 2 : ℝ) : ℂ) = (∫ w, ⟪Γ w (Q f), Λ w (P f)⟫_ℂ ∂μ) ∧
        ((‖f‖ ^ 2 : ℝ) : ℂ) = (∫ w, ⟪Λ w (P f), Γ w (Q f)⟫_ℂ ∂μ)].TFAE := by
  have htfae := theorem_3_4_tfae_rclike he hP hQ hΛ_m hΓ_m hΛ hΓ
  tfae_have 1 ↔ 2 := htfae.out 1 2; tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 3 → 4 := fun h3 f ↦ by
    simpa only [show ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) by
      rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow ‖f‖ 2).symm] using h3 f f
  tfae_have 4 → 1 := fun h4 ↦ by
    let D : H →L[ℂ] H := controlledDualGFrameCLM he μ P Q Λ Γ - 1
    have hD (x : H) : ⟪D x, x⟫_ℂ = 0 := by
      rw [sub_apply, inner_sub_left, one_apply_eq_self, inner_controlledDualGFrameCLM_left he
        hP.nonneg.isSelfAdjoint hΛ_m hΛ.isContinuousGBessel hΓ_m hΓ.isContinuousGBessel x x,
        ← (h4 x).1, inner_self_eq_norm_sq_to_K]; simp
    refine sub_eq_zero.mp (ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_)
    have h1 := hD (f + g); have h2 := hD (f - g)
    have h3 := hD (f + Complex.I • g); have h4' := hD (f - Complex.I • g)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, hD f, hD g, zero_add,
      add_zero, zero_sub, sub_zero, mul_zero] at h1 h2 h3 h4'
    have hlin : (4 : ℂ) * ⟪D f, g⟫_ℂ = 0 := by
      linear_combination h1 - h2 - Complex.I * (h3 - h4') +
        2 * (⟪D f, g⟫_ℂ - ⟪D g, f⟫_ℂ) * Complex.I_sq
    rw [zero_apply, inner_zero_left]; exact (mul_eq_zero.mp hlin).resolve_left (by norm_num)
  tfae_finish
end Papers.arxiv_2210_13211
