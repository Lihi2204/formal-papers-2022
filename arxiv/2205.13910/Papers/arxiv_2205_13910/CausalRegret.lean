module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.DualAveraging
public import Papers.arxiv_2205_13910.L1Geometry
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2205_13910.PoincareL1
import Papers.arxiv_2205_13910.Smoothing
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Causal Smoothing and Second-Moment Bounds for $\ell_1$-Randomized Dual Averaging

Formalization of step-size measurability, causal independence of the exploration directions
$\zeta_t$ from past iterates and noise, sphere symmetry of $\mathrm{sign}(\zeta)$, and expected
smoothing and second-moment bounds for `daGrad` under arbitrary causal measurable step-size rules
`ηRule` of `arXiv:2205.13910`.

## Main declarations

- `measurable_constStepRule`, `measurable_adaptiveStepRule`,
  `indepFun_current_of_iid_and_indep_noise`: step-size measurability and causal independence of
  $\zeta_t$ from past directions and the entire noise sequence.
- `integral_signVec_uniformL1SphereMeasure`: $\mathbb{E}[\mathrm{sign}(\zeta)] = 0$.
- `da_expected_regret_smoothing_le_canceling`, `da_expected_regret_smoothing_le_noisy`:
  reusable causal-rule expected smoothing inequalities under canceling and adversarial noise.
- `expected_daGrad_lpNorm_sq_le_canceling`, `integrable_daGrad_lpNorm_sq_noisy`,
  `expected_daGrad_lpNorm_sq_le_noisy`: causal-rule second-moment bounds (`var`).

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 6,
  Appendix  (common smoothing step of `\eqref{eq:meta_main}` and
  `\eqref{eq:meta_ad}`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology Pointwise

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Step-Size Measurability and Causal Independence -/

/-- Measurability of the constant step-size rule `constStepRule η`. -/
theorem measurable_constStepRule (η : ℝ) (t : ℕ) :
    Measurable (constStepRule (d := d) η t) := by
  rw [show constStepRule (d := d) η t = fun _ ↦ η from funext (constStepRule_apply η t)]
  exact measurable_const

/-- Measurability of the adaptive step-size rule `adaptiveStepRule pStar R`. -/
theorem measurable_adaptiveStepRule (pStar : ℝ≥0∞) [Fact (1 ≤ pStar)] (R : ℝ) (t : ℕ) :
    Measurable (adaptiveStepRule (d := d) pStar R t) := by
  rw [show adaptiveStepRule (d := d) pStar R t = fun gs ↦
      if ∑ k, Convex.lpNorm pStar (gs k) ^ 2 = 0 then 1
      else R / Real.sqrt ((11 / 4 : ℝ) * ∑ k, Convex.lpNorm pStar (gs k) ^ 2)
    from funext (adaptiveStepRule_def pStar R t)]
  have hS : Measurable (fun gs : Fin t → EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin t, Convex.lpNorm pStar (gs k) ^ 2) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_lpNorm pStar).pow_const 2).comp (measurable_pi_apply k)
  exact Measurable.ite (hS (measurableSet_singleton 0)) measurable_const
    (measurable_const.div (Real.continuous_sqrt.measurable.comp (hS.const_mul _)))

private theorem indepFun_current_past {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ζ : ℕ → Ω → E}
    (hζ_meas : ∀ t, Measurable (ζ t)) (hζ_indep : iIndepFun ζ P) (t : ℕ) :
    IndepFun (ζ t) (fun ω (k : Fin t) ↦ ζ k.val ω) P :=
  (hζ_indep.indepFun_finset {t} (Finset.range t)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) hζ_meas).comp
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
    (measurable_pi_iff.mpr fun (k : Fin t) ↦
      measurable_pi_apply (⟨k.val, Finset.mem_range.mpr k.isLt⟩ : Finset.range t))

/-- Under i.i.d. directions `(ζ_t)` independent of the full noise sequence `(ξ'_t, ξ''_t)`, the
current direction `ζ_t` is independent of `(ζ_{<t}, (ξ'_k, ξ''_k)_{k ∈ ℕ})`. -/
theorem indepFun_current_of_iid_and_indep_noise
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → E} (hζ_meas : ∀ t, Measurable (ζ t)) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P) (t : ℕ) :
    IndepFun (ζ t)
      (fun ω ↦ (fun k : Fin t ↦ ζ k.val ω, fun k : ℕ ↦ (ξ' k ω, ξ'' k ω))) P := by
  let X : Ω → E := ζ t
  let Y : Ω → Fin t → E := fun ω k ↦ ζ k.val ω
  let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (ξ' k ω, ξ'' k ω)
  have hX : Measurable X := hζ_meas t
  have hY : Measurable Y := Measurable.of_eval fun k ↦ hζ_meas k.val
  have hW : Measurable W := Measurable.of_eval fun k ↦ (hξ'_meas k).prodMk (hξ''_meas k)
  have hXY_W : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[P] W := hnoise_indep.comp
    ((measurable_pi_apply t).prodMk (Measurable.of_eval fun (k : Fin t) ↦
      measurable_pi_apply k.val)) measurable_id
  have _ : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have hmap : P.map (fun ω ↦ (X ω, (Y ω, W ω))) =
      (P.map (fun ω ↦ ((X ω, Y ω), W ω))).map MeasurableEquiv.prodAssoc := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hW)]; rfl
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hW).aemeasurable, hmap,
    (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hW.aemeasurable).mp hXY_W,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp
      (indepFun_current_past hζ_meas hζ_indep t), Measure.prodAssoc_prod,
    ← (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable).mp
      (hXY_W.comp measurable_snd measurable_id)]

section CausalHelpers
variable {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
  {ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ} {h : ℕ → ℝ}

private theorem daGradHistory_congr_lt {ζ₁ ζ₂ : ℕ → EuclideanSpace ℝ (Fin d)}
    {ξ'₁ ξ''₁ ξ'₂ ξ''₂ : ℕ → ℝ} {t : ℕ}
    (hζ : ∀ k < t, ζ₁ k = ζ₂ k) (hξ' : ∀ k < t, ξ'₁ k = ξ'₂ k) (hξ'' : ∀ k < t, ξ''₁ k = ξ''₂ k) :
    ∀ n ≤ t, daGradHistory Θ V f ηRule h ζ₁ ξ'₁ ξ''₁ n =
      daGradHistory Θ V f ηRule h ζ₂ ξ'₂ ξ''₂ n := by
  intro n hn; induction n with
  | zero => rw [daGradHistory_zero, daGradHistory_zero]
  | succ m ih =>
    have hm : m < t := hn
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [daGradHistory_apply_last, daGrad_eq, daIter_eq, daStepSize_def, daDual_def]
      rw [ih hm.le, hζ m hm, hξ' m hm, hξ'' m hm]
    · simp only [daGradHistory_apply_castSucc]; exact congrFun (ih hm.le) j

private theorem daIter_congr_lt {ζ₁ ζ₂ : ℕ → EuclideanSpace ℝ (Fin d)}
    {ξ'₁ ξ''₁ ξ'₂ ξ''₂ : ℕ → ℝ} {t : ℕ}
    (hζ : ∀ k < t, ζ₁ k = ζ₂ k) (hξ' : ∀ k < t, ξ'₁ k = ξ'₂ k) (hξ'' : ∀ k < t, ξ''₁ k = ξ''₂ k) :
    daIter Θ V f ηRule h ζ₁ ξ'₁ ξ''₁ t = daIter Θ V f ηRule h ζ₂ ξ'₂ ξ''₂ t := by
  simp only [daIter_eq, daStepSize_def, daDual_def, daGradHistory_congr_lt hζ hξ' hξ'' t le_rfl]

private theorem daGradHistory_canceling {ζ : ℕ → EuclideanSpace ℝ (Fin d)}
    {ξ' ξ'' : ℕ → ℝ} (hξ : ∀ k, ξ' k = ξ'' k) (n : ℕ) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' n =
      daGradHistory Θ V f ηRule h ζ (fun _ ↦ 0) (fun _ ↦ 0) n := by
  induction n with
  | zero => rw [daGradHistory_zero, daGradHistory_zero]
  | succ m ih =>
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [daGradHistory_apply_last, daGrad_eq, daIter_eq, daStepSize_def, daDual_def,
        l1TwoPointEst_def]; rw [ih, hξ m]; congr 2; ring
    · simp only [daGradHistory_apply_castSucc]; exact congrFun ih j

private theorem daIter_canceling {ζ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ' ξ'' : ℕ → ℝ}
    (hξ : ∀ k, ξ' k = ξ'' k) (t : ℕ) :
    daIter Θ V f ηRule h ζ ξ' ξ'' t = daIter Θ V f ηRule h ζ (fun _ ↦ 0) (fun _ ↦ 0) t := by
  simp only [daIter_eq, daStepSize_def, daDual_def, daGradHistory_canceling hξ t]

private theorem daGrad_canceling {ζ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ' ξ'' : ℕ → ℝ}
    (hξ : ∀ k, ξ' k = ξ'' k) (t : ℕ) :
    daGrad Θ V f ηRule h ζ ξ' ξ'' t = daGrad Θ V f ηRule h ζ (fun _ ↦ 0) (fun _ ↦ 0) t := by
  simp only [daGrad_eq, daIter_canceling hξ t, l1TwoPointEst_def, hξ t]; congr 2; ring

private noncomputable def causalSliceIter
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (h : ℕ → ℝ) (t : ℕ)
    (p : (Fin t → EuclideanSpace ℝ (Fin d)) × (ℕ → ℝ × ℝ)) : EuclideanSpace ℝ (Fin d) :=
  daIter Θ V f ηRule h (fun k ↦ if hk : k < t then p.1 ⟨k, hk⟩ else 0)
    (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) t

private theorem measurable_causalSliceIter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) (hf : ∀ t, Measurable (f t))
    (hη : ∀ t, Measurable (ηRule t)) (t : ℕ) :
    Measurable (causalSliceIter Θ V f ηRule h t) := by
  refine measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf hη h ?_
    (fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
    (fun k ↦ measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)) t
  intro k; by_cases hk : k < t <;> simp only [hk, ↓reduceDIte]
  · exact (measurable_pi_apply (⟨k, hk⟩ : Fin t)).comp measurable_fst
  · exact measurable_const

private theorem indepFun_current_daIter_noNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) (hf : ∀ t, Measurable (f t))
    (hη : ∀ t, Measurable (ηRule t)) (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ_meas : ∀ t, Measurable (ζ t)) (hζ_indep : iIndepFun ζ P) (t : ℕ) :
    IndepFun (ζ t)
      (fun ω ↦ daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t) P := by
  have hslice : Measurable (fun y : Fin t → EuclideanSpace ℝ (Fin d) ↦
      causalSliceIter Θ V f ηRule h t (y, fun _ ↦ (0, 0))) :=
    (measurable_causalSliceIter hΘ_ne hΘ_cp hV_lsc hV hf hη t).comp
      (measurable_id.prodMk measurable_const)
  refine ((indepFun_current_past hζ_meas hζ_indep t).comp measurable_id hslice).congr
    .rfl (Eventually.of_forall fun ω ↦ ?_)
  exact daIter_congr_lt (fun k hk ↦ by simp [hk]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem indepFun_current_daIter_noisy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) (hf : ∀ t, Measurable (f t))
    (hη : ∀ t, Measurable (ηRule t)) (h : ℕ → ℝ) {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ_meas : ∀ t, Measurable (ζ t)) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P) (t : ℕ) :
    IndepFun (ζ t)
      (fun ω ↦ (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
        ξ' t ω, ξ'' t ω)) P := by
  have hmap_meas : Measurable (fun q : (Fin t → EuclideanSpace ℝ (Fin d)) × (ℕ → ℝ × ℝ) ↦
      (causalSliceIter Θ V f ηRule h t q, ((q.2 t).1, (q.2 t).2))) :=
    (measurable_causalSliceIter hΘ_ne hΘ_cp hV_lsc hV hf hη t).prodMk
      ((measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)).prodMk
        (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))
  refine ((indepFun_current_of_iid_and_indep_noise hζ_meas hζ_indep hξ'_meas hξ''_meas
    hnoise_indep t).comp measurable_id hmap_meas).congr .rfl (Eventually.of_forall fun ω ↦ ?_)
  exact Prod.ext
    (daIter_congr_lt (fun k hk ↦ by simp [hk]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) rfl

end CausalHelpers

/-! ### Sphere Symmetry of `signVec` and Convex Smoothing Expectation Bounds -/

/-- The componentwise sign vector on the unit $\ell_1$-sphere has zero expectation:
$\mathbb{E}_{\zeta \sim \mathrm{Unif}(\partial B_1^d)}[\mathrm{sign}(\zeta)] = 0$. -/
theorem integral_signVec_uniformL1SphereMeasure (hd : 0 < d) :
    ∫ z, signVec z ∂uniformL1SphereMeasure d = 0 := by
  have hneg : ∫ z, signVec z ∂uniformL1SphereMeasure d =
      ∫ z, signVec (-z) ∂uniformL1SphereMeasure d := by
    conv_lhs => rw [← uniformL1SphereMeasure_map_neg hd]
    exact integral_map measurable_neg.aemeasurable measurable_signVec.aestronglyMeasurable
  have hae : ∫ z, signVec (-z) ∂uniformL1SphereMeasure d =
      -∫ z, signVec z ∂uniformL1SphereMeasure d := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [ae_coord_ne_zero_uniformL1SphereMeasure hd] with z hz
    exact signVec_neg_of_forall_ne_zero hz
  have h2 : (2 : ℝ) • ∫ z, signVec z ∂uniformL1SphereMeasure d = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg, hae]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem convexOn_sub_le_inner_of_hasGradientAt
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ConvexOn ℝ Θ F) {x y g : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Θ) (hy : y ∈ Θ) (hg : HasGradientAt F g x) : F x - F y ≤ ⟪g, x - y⟫ := by
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  have hf_seg : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ : HasDerivAt φ ⟪g, y - x⟫ 0 := by
    have hg0 : HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g)
        (x + (0 : ℝ) • (y - x)) := by simpa using hg.hasFDerivAt
    simpa [Function.comp_def, φ] using hg0.comp_hasDerivAt (0 : ℝ) hf_seg
  have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun (_ : ℝ) (ht : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht)).congr'
      (eventually_nhdsWithin_of_forall fun t (_ : 0 < t) ↦ ?_)
    simp [slope_def_field, sub_zero, div_eq_inv_mul]
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ t - φ 0) / t ≤ F y - F x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv : F ((1 - t) • x + t • y) ≤ (1 - t) * F x + t * F y :=
      hF.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    refine (div_le_iff₀ ht.1).mpr ?_
    dsimp only [φ]; rw [zero_smul, add_zero, hcomb]; linarith
  have hle : ⟪g, y - x⟫ ≤ F y - F x := le_of_tendsto htend hbound
  have hinner : ⟪g, y - x⟫ = -⟪g, x - y⟫ := by rw [← neg_sub, inner_neg_right]
  linarith

private theorem integrable_signVec_uniformL1SphereMeasure (hd : 0 < d) :
    Integrable (signVec (d := d)) (uniformL1SphereMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  exact Integrable.of_bound measurable_signVec.aestronglyMeasurable (Real.sqrt d)
    (Eventually.of_forall fun z ↦ by rw [norm_signVec])

private theorem measurable_l1TwoPointEst_comp {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (h : ℝ)
    {x ζ : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hζ : Measurable ζ)
    {ξ' ξ'' : Ω → ℝ} (hξ' : Measurable ξ') (hξ'' : Measurable ξ'') :
    Measurable (fun ω ↦ l1TwoPointEst f h (x ω) (ζ ω) (ξ' ω) (ξ'' ω)) := by
  simp_rw [l1TwoPointEst_def]
  exact ((((hf.comp (hx.add (hζ.const_smul h))).add hξ').sub
    ((hf.comp (hx.sub (hζ.const_smul h))).add hξ'')).const_mul ((d : ℝ) / (2 * h))).smul
    (measurable_signVec.comp hζ)

private theorem abs_twoPointDiff_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin d))
    {ζ : EuclideanSpace ℝ (Fin d)} (hζ : ζ ∈ l1Sphere d) :
    |f (x + h • ζ) - f (x - h • ζ)| ≤ 2 * L * h := by
  calc |f (x + h • ζ) - f (x - h • ζ)|
      ≤ L * Convex.lpNorm q ((x + h • ζ) - (x - h • ζ)) := ((isLpLipschitz_iff q L f).mp hf) _ _
    _ = 2 * L * h * Convex.lpNorm q ζ := by
      rw [show (x + h • ζ) - (x - h • ζ) = (2 * h) • ζ by module,
        Convex.lpNorm_smul Fact.out, abs_of_nonneg (mul_nonneg two_pos.le hh)]; ring
    _ ≤ 2 * L * h * Convex.lpNorm 1 ζ := mul_le_mul_of_nonneg_left
      (Convex.lpNorm_le_of_le le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) _) (by positivity)
    _ = 2 * L * h := by rw [mem_l1Sphere_iff.mp hζ, mul_one]

private theorem integrable_inner_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ⟪g ω, v⟫) μ := by
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hg

private theorem integral_inner_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪g ω, v⟫ ∂μ = ⟪∫ ω, g ω ∂μ, v⟫ := by
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).integral_comp_comm hg

private theorem indep_sphere_integral_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 0 < d)
    {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ : Measurable ζ)
    (hζ_law : HasLaw ζ (uniformL1SphereMeasure d) P) {v : Ω → α} (hv : Measurable v)
    (hind : IndepFun ζ v P) {Φ : EuclideanSpace ℝ (Fin d) × α → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (ζ ω, v ω)) P) :
    Integrable (fun a ↦ ∫ z, Φ (z, a) ∂uniformL1SphereMeasure d) (P.map v) ∧
      ∫ ω, Φ (ζ ω, v ω) ∂P = ∫ a, ∫ z, Φ (z, a) ∂uniformL1SphereMeasure d ∂(P.map v) := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  let _ : IsProbabilityMeasure (P.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hlaw : P.map (fun ω ↦ (ζ ω, v ω)) = (uniformL1SphereMeasure d).prod (P.map v) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hζ.aemeasurable hv.aemeasurable).mp hind
    rwa [hζ_law.map_eq] at h1
  have hΦ_int : Integrable Φ ((uniformL1SphereMeasure d).prod (P.map v)) := by
    rwa [← hlaw, integrable_map_measure hΦ.aestronglyMeasurable (hζ.prodMk hv).aemeasurable]
  refine ⟨hΦ_int.integral_prod_right, ?_⟩
  rw [← integral_map (hζ.prodMk hv).aemeasurable hΦ.aestronglyMeasurable, hlaw,
    MeasureTheory.integral_prod_symm _ hΦ_int]

private theorem integral_loss_le_integral_gradient (hd : 3 ≤ d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_conv : Convex ℝ Θ)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsLpLipschitz q L f)
    {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    (proj : α → EuclideanSpace ℝ (Fin d)) (hae_mem : ∀ᵐ a ∂μ, proj a ∈ Θ)
    (hloss_int : Integrable (fun a ↦ f (proj a) - f x) μ)
    (hgrad_int : Integrable (fun a ↦ ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫) μ) :
    ∫ a, (f (proj a) - f x) ∂μ ≤
      ∫ a, ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫ ∂μ + L * bSeq q d * h := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hf_sub : ConvexOn ℝ (Θ + h • l1OpenBall d) f :=
    hf_conv.subset (Set.subset_univ _) (hΘ_conv.add (convex_l1OpenBall.smul h))
  have hsm_conv : ConvexOn ℝ Θ (l1Smoothed f h) := convexOn_l1Smoothed hL hf_lip hΘ_conv hf_sub
  have hmono := integral_mono_ae hloss_int (hgrad_int.add (integrable_const _))
    (hae_mem.mono fun a ha ↦ by
      have h1 := le_l1Smoothed hL hf_lip hf_sub ha
      have h2 := convexOn_sub_le_inner_of_hasGradientAt hsm_conv ha hx
        (hasGradientAt_l1Smoothed hd_pos hh hL hf_lip (proj a)).differentiableAt.hasGradientAt
      have h3 : l1Smoothed f h x - f x ≤ bSeq q d * L * h :=
        le_trans (le_abs_self _) (abs_l1Smoothed_sub_le hd hh.le hL hf_lip x)
      change f (proj a) - f x ≤ ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫ + L * bSeq q d * h
      linarith [show bSeq q d * L * h = L * bSeq q d * h by ring])
  simp only [Pi.add_apply] at hmono
  rw [integral_add hgrad_int (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hmono
  exact hmono

private theorem integrable_daIter_loss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_cp : IsCompact Θ)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : IsLpLipschitz q L f)
    {xHist : Ω → EuclideanSpace ℝ (Fin d)} (hxHist_meas : Measurable xHist)
    (hxHist_mem : ∀ ω, xHist ω ∈ Θ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ f (xHist ω) - f x) P := by
  have hcont : Continuous (fun u ↦ f u - f x) := (hf_lip.continuous hL).sub continuous_const
  obtain ⟨M, hM⟩ := hΘ_cp.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound (hcont.measurable.comp hxHist_meas).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ hM (xHist ω) (hxHist_mem ω))

private theorem integrable_inner_daGrad_noNoise (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_cp : IsCompact Θ)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : IsLpLipschitz q L f)
    {h : ℝ} (hh : 0 < h) {xHist ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hxHist_meas : Measurable xHist) (hxHist_mem : ∀ ω, xHist ω ∈ Θ)
    (hζ_meas : Measurable ζ) (hζ_law : HasLaw ζ (uniformL1SphereMeasure d) P)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ⟪l1TwoPointEst f h (xHist ω) (ζ ω) 0 0, xHist ω - x⟫) P := by
  obtain ⟨D, hD⟩ := hΘ_cp.exists_bound_of_continuousOn
    (f := fun u : EuclideanSpace ℝ (Fin d) ↦ u - x) (continuous_sub_right x).continuousOn
  have hm : Measurable (fun ω ↦ ⟪l1TwoPointEst f h (xHist ω) (ζ ω) 0 0, xHist ω - x⟫) :=
    continuous_inner.measurable.comp
      ((measurable_l1TwoPointEst_comp (hf_lip.continuous hL).measurable h hxHist_meas hζ_meas
        measurable_const measurable_const).prodMk (hxHist_meas.sub_const x))
  have hae : ∀ᵐ ω ∂P, ζ ω ∈ l1Sphere d :=
    (ae_map_iff hζ_meas.aemeasurable measurableSet_l1Sphere).mp
      (hζ_law.map_eq ▸ ae_mem_l1Sphere_uniformL1SphereMeasure hd)
  refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) * Real.sqrt d * L * D) ?_
  filter_upwards [hae] with ω hω
  have hdiff := abs_twoPointDiff_le hL hf_lip hh.le (xHist ω) hω
  have hnorm_g : ‖l1TwoPointEst f h (xHist ω) (ζ ω) 0 0‖ ≤ (d : ℝ) * Real.sqrt d * L := by
    rw [l1TwoPointEst_def, norm_smul, Real.norm_eq_abs, norm_signVec, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) (mul_nonneg two_pos.le hh.le)),
      add_zero, add_zero]
    calc ((d : ℝ) / (2 * h)) * |f (xHist ω + h • ζ ω) - f (xHist ω - h • ζ ω)| * Real.sqrt d
        ≤ ((d : ℝ) / (2 * h)) * (2 * L * h) * Real.sqrt d := by gcongr
      _ = (d : ℝ) * Real.sqrt d * L := by field_simp [hh.ne']
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hnorm_g (hD (xHist ω) (hxHist_mem ω)) (norm_nonneg _) (by positivity))

private theorem smoothing_slice_step (hd : 3 ≤ d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsLpLipschitz q L f)
    {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] (proj : α → EuclideanSpace ℝ (Fin d)) (hproj : Measurable proj)
    {v : Ω → α} (hv_meas : Measurable v) (hv_mem : ∀ ω, proj (v ω) ∈ Θ)
    {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : Measurable ζ)
    (hζ_law : HasLaw ζ (uniformL1SphereMeasure d) P) (hind : IndepFun ζ v P)
    {Φ : EuclideanSpace ℝ (Fin d) × α → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_slice : ∀ a,
      ∫ z, Φ (z, a) ∂uniformL1SphereMeasure d =
        ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫)
    (hloss_int : Integrable (fun ω ↦ f (proj (v ω)) - f x) P)
    (hinner_int : Integrable (fun ω ↦ Φ (ζ ω, v ω)) P) :
    ∫ ω, (f (proj (v ω)) - f x) ∂P ≤ ∫ ω, Φ (ζ ω, v ω) ∂P + L * bSeq q d * h := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  let _ : IsProbabilityMeasure (P.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
  obtain ⟨hslice_int, hinner_eq⟩ :=
    indep_sphere_integral_eq hd_pos hζ_meas hζ_law hv_meas hind hΦ_meas hinner_int
  have hm_loss : Measurable (fun a ↦ f (proj a) - f x) :=
    ((hf_lip.continuous hL).measurable.sub measurable_const).comp hproj
  have hloss_eq : ∫ ω, (f (proj (v ω)) - f x) ∂P = ∫ a, (f (proj a) - f x) ∂(P.map v) :=
    (integral_map hv_meas.aemeasurable hm_loss.aestronglyMeasurable).symm
  have hloss_map : Integrable (fun a ↦ f (proj a) - f x) (P.map v) := by
    rwa [integrable_map_measure hm_loss.aestronglyMeasurable hv_meas.aemeasurable]
  have hgrad_map : Integrable (fun a ↦ ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫)
      (P.map v) := hslice_int.congr (Eventually.of_forall hΦ_slice)
  have hae_mem : ∀ᵐ a ∂(P.map v), proj a ∈ Θ :=
    (ae_map_iff hv_meas.aemeasurable (hΘ_cp.measurableSet.preimage hproj)).mpr
      (Eventually.of_forall hv_mem)
  have hmono := integral_loss_le_integral_gradient hd hΘ_conv hL hf_conv hf_lip hh hx proj
    hae_mem hloss_map hgrad_map
  have hinner_eq' : ∫ ω, Φ (ζ ω, v ω) ∂P =
      ∫ a, ⟪gradient (l1Smoothed f h) (proj a), proj a - x⟫ ∂(P.map v) :=
    hinner_eq.trans (integral_congr_ae (Eventually.of_forall hΦ_slice))
  linarith

/-- Reusable causal-`ηRule` smoothing inequality under canceling noise (`ξ'_t =ᵐ[P] ξ''_t`).
Notice this does NOT assume independence between `(ζ_t)` and the noise `(ξ'_t, ξ''_t)`. -/
theorem da_expected_regret_smoothing_le_canceling (hd : 3 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
        (f t (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) P ∧
      Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
          ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
            daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
              x⟫) P ∧
      ∫ ω, (∑ t ∈ Finset.range T,
          (f t (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
            f t x)) ∂P ≤
        ∫ ω, (∑ t ∈ Finset.range T,
            ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
              daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
                x⟫) ∂P +
          L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hΘ_ne : Θ.Nonempty := ⟨x, hx⟩
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦ ((hf_lip t).continuous hL).measurable
  have hae_all : ∀ᵐ ω ∂P, ∀ k, ξ' k ω = ξ'' k ω := ae_all_iff.mpr hξ_eq
  let x₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t
  have hstep : ∀ t,
      Integrable (fun ω ↦ f t (daIter Θ V f ηRule h
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x) P ∧
        Integrable (fun ω ↦ ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
          (fun k ↦ ξ'' k ω) t, daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
          (fun k ↦ ξ'' k ω) t - x⟫) P ∧
        ∫ ω, (f t (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
            f t x) ∂P ≤
          ∫ ω, ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
              daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
                x⟫ ∂P + L * bSeq q d * h t := fun t ↦ by
    have hx₀_meas : Measurable (x₀ t) := measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h
      hζ_meas (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) t
    have hx₀_mem : ∀ ω, x₀ t ω ∈ Θ := fun ω ↦ daIter_mem hΘ_ne hΘ_cp hV_lsc _ _ _ _ _ _ t
    have hloss₀ := integrable_daIter_loss (P := P) hΘ_cp hL (hf_lip t) hx₀_meas hx₀_mem x
    have hinner₀ := integrable_inner_daGrad_noNoise hd_pos hΘ_cp hL (hf_lip t) (hh t)
      hx₀_meas hx₀_mem (hζ_meas t) (hζ_law t) x
    have hae_loss : (fun ω ↦ f t (daIter Θ V f ηRule h
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x) =ᵐ[P]
        fun ω ↦ f t (x₀ t ω) - f t x := hae_all.mono fun ω hω ↦ by simp [x₀, daIter_canceling hω]
    have hae_inner : (fun ω ↦ ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
            (fun k ↦ ξ'' k ω) t, daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
            (fun k ↦ ξ'' k ω) t - x⟫) =ᵐ[P]
        fun ω ↦ ⟪l1TwoPointEst (f t) (h t) (x₀ t ω) (ζ t ω) 0 0, x₀ t ω - x⟫ :=
      hae_all.mono fun ω hω ↦ by simp [x₀, daGrad_canceling hω, daIter_canceling hω, daGrad_eq]
    refine ⟨hloss₀.congr hae_loss.symm, hinner₀.congr hae_inner.symm, ?_⟩
    rw [integral_congr_ae hae_loss, integral_congr_ae hae_inner]
    let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q₀ ↦
      ⟪l1TwoPointEst (f t) (h t) q₀.2 q₀.1 0 0, q₀.2 - x⟫
    have hΦ_meas : Measurable Φ := continuous_inner.measurable.comp
      ((measurable_l1TwoPointEst_comp (hf_meas t) (h t) measurable_snd measurable_fst
        measurable_const measurable_const).prodMk (measurable_snd.sub_const x))
    have hΦ_slice : ∀ u, ∫ z, Φ (z, u) ∂uniformL1SphereMeasure d =
        ⟪gradient (l1Smoothed (f t) (h t)) u, u - x⟫ := fun u ↦ by
      dsimp only [Φ]
      rw [integral_inner_right (integrable_l1TwoPointEst_sphere hd_pos hL (hf_lip t) (h t) u),
        gradient_l1Smoothed_eq hd_pos (hh t) hL (hf_lip t) u]
    exact smoothing_slice_step hd hΘ_cp hΘ_conv hL (hf_conv t) (hf_lip t) (hh t) hx id
      measurable_id hx₀_meas hx₀_mem (hζ_meas t) (hζ_law t)
      (indepFun_current_daIter_noNoise hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hζ_indep t)
      hΦ_meas hΦ_slice hloss₀ hinner₀
  refine ⟨integrable_finsetSum _ fun t _ ↦ (hstep t).1,
    integrable_finsetSum _ fun t _ ↦ (hstep t).2.1, ?_⟩
  rw [integral_finsetSum _ fun t _ ↦ (hstep t).1, integral_finsetSum _ fun t _ ↦ (hstep t).2.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ (hstep t).2.2

/-- Reusable causal-`ηRule` smoothing inequality under adversarial noise (`IndepFun ζ (ξ', ξ'')`
and finite second moments). -/
theorem da_expected_regret_smoothing_le_noisy (hd : 3 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
        (f t (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) P ∧
      Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
          ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
            daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
              x⟫) P ∧
      ∫ ω, (∑ t ∈ Finset.range T,
          (f t (daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
            f t x)) ∂P ≤
        ∫ ω, (∑ t ∈ Finset.range T,
            ⟪daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
              daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
                x⟫) ∂P +
          L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hΘ_ne : Θ.Nonempty := ⟨x, hx⟩
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦ ((hf_lip t).continuous hL).measurable
  let x_t : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t
  let g_t : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t
  have hstep : ∀ t,
      Integrable (fun ω ↦ f t (x_t t ω) - f t x) P ∧
        Integrable (fun ω ↦ ⟪g_t t ω, x_t t ω - x⟫) P ∧
        ∫ ω, (f t (x_t t ω) - f t x) ∂P ≤
          ∫ ω, ⟪g_t t ω, x_t t ω - x⟫ ∂P + L * bSeq q d * h t := fun t ↦ by
    have hx_meas : Measurable (x_t t) :=
      measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hξ'_meas hξ''_meas t
    have hx_mem : ∀ ω, x_t t ω ∈ Θ := fun ω ↦ daIter_mem hΘ_ne hΘ_cp hV_lsc _ _ _ _ _ _ t
    have hloss_int := integrable_daIter_loss (P := P) hΘ_cp hL (hf_lip t) hx_meas hx_mem x
    have hinner₀ := integrable_inner_daGrad_noNoise hd_pos hΘ_cp hL (hf_lip t) (hh t)
      hx_meas hx_mem (hζ_meas t) (hζ_law t) x
    have hnoise_int : Integrable (fun ω ↦
        ((d : ℝ) / (2 * h t)) * (ξ' t ω - ξ'' t ω) * ⟪signVec (ζ t ω), x_t t ω - x⟫) P := by
      obtain ⟨D, hD⟩ := hΘ_cp.exists_bound_of_continuousOn
        (f := fun u : EuclideanSpace ℝ (Fin d) ↦ u - x) (continuous_sub_right x).continuousOn
      have hm : Measurable (fun ω ↦
          ((d : ℝ) / (2 * h t)) * (ξ' t ω - ξ'' t ω) * ⟪signVec (ζ t ω), x_t t ω - x⟫) :=
        (measurable_const.mul ((hξ'_meas t).sub (hξ''_meas t))).mul
          (continuous_inner.measurable.comp
            ((measurable_signVec.comp (hζ_meas t)).prodMk (hx_meas.sub_const x)))
      refine ((((hξ'_mem t).sub (hξ''_mem t)).integrable one_le_two).norm.const_mul
          (((d : ℝ) / (2 * h t)) * Real.sqrt d * D)).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
      have hnn1 : 0 ≤ (d : ℝ) / (2 * h t) := div_nonneg (Nat.cast_nonneg d) (by linarith [hh t])
      have hcs : |⟪signVec (ζ t ω), x_t t ω - x⟫| ≤ Real.sqrt d * D :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [norm_signVec]; exact mul_le_mul_of_nonneg_left (hD _ (hx_mem ω)) (Real.sqrt_nonneg d))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn1]
      calc ((d : ℝ) / (2 * h t)) * |ξ' t ω - ξ'' t ω| * |⟪signVec (ζ t ω), x_t t ω - x⟫|
          ≤ ((d : ℝ) / (2 * h t)) * |ξ' t ω - ξ'' t ω| * (Real.sqrt d * D) := by gcongr
        _ = ((d : ℝ) / (2 * h t)) * Real.sqrt d * D * |ξ' t ω - ξ'' t ω| := by ring
    have hsplit : (fun ω ↦ ⟪g_t t ω, x_t t ω - x⟫) = fun ω ↦
        ⟪l1TwoPointEst (f t) (h t) (x_t t ω) (ζ t ω) 0 0, x_t t ω - x⟫ +
          ((d : ℝ) / (2 * h t)) * (ξ' t ω - ξ'' t ω) * ⟪signVec (ζ t ω), x_t t ω - x⟫ := by
      funext ω; dsimp only [g_t]
      rw [daGrad_eq, l1TwoPointEst_def, l1TwoPointEst_def, add_zero, add_zero, inner_smul_left,
        inner_smul_left, conj_trivial, conj_trivial]; ring
    have hinner_int : Integrable (fun ω ↦ ⟪g_t t ω, x_t t ω - x⟫) P :=
      hsplit ▸ hinner₀.add hnoise_int
    refine ⟨hloss_int, hinner_int, ?_⟩
    let Φ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) → ℝ := fun q₀ ↦
      ⟪l1TwoPointEst (f t) (h t) q₀.2.1 q₀.1 q₀.2.2.1 q₀.2.2.2, q₀.2.1 - x⟫
    have hΦ_meas : Measurable Φ := continuous_inner.measurable.comp
      ((measurable_l1TwoPointEst_comp (hf_meas t) (h t) (measurable_fst.comp measurable_snd)
        measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).sub_const x))
    have hΦ_eq : (fun ω ↦ Φ (ζ t ω, (x_t t ω, ξ' t ω, ξ'' t ω))) =
        fun ω ↦ ⟪g_t t ω, x_t t ω - x⟫ :=
      funext fun ω ↦ by dsimp only [Φ, g_t]; rw [daGrad_eq]
    have hΦ_slice : ∀ q₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ,
        ∫ z, Φ (z, q₀) ∂uniformL1SphereMeasure d =
          ⟪gradient (l1Smoothed (f t) (h t)) q₀.1, q₀.1 - x⟫ := fun q₀ ↦ by
      have hq_eq : (fun z ↦ Φ (z, q₀)) = fun z ↦
          ⟪l1TwoPointEst (f t) (h t) q₀.1 z 0 0, q₀.1 - x⟫ +
            ((d : ℝ) / (2 * h t)) * (q₀.2.1 - q₀.2.2) * ⟪signVec z, q₀.1 - x⟫ := by
        funext z; dsimp only [Φ]
        rw [l1TwoPointEst_def, l1TwoPointEst_def, add_zero, add_zero, inner_smul_left,
          inner_smul_left, conj_trivial, conj_trivial]; ring
      have h1 := integrable_inner_right
        (integrable_l1TwoPointEst_sphere hd_pos hL (hf_lip t) (h t) q₀.1) (q₀.1 - x)
      have h2 := (integrable_inner_right (integrable_signVec_uniformL1SphereMeasure hd_pos)
        (q₀.1 - x)).const_mul (((d : ℝ) / (2 * h t)) * (q₀.2.1 - q₀.2.2))
      rw [hq_eq, integral_add h1 h2, integral_inner_right
          (integrable_l1TwoPointEst_sphere hd_pos hL (hf_lip t) (h t) q₀.1),
        gradient_l1Smoothed_eq hd_pos (hh t) hL (hf_lip t) q₀.1, integral_const_mul,
        integral_inner_right (integrable_signVec_uniformL1SphereMeasure hd_pos),
        integral_signVec_uniformL1SphereMeasure hd_pos, inner_zero_left, mul_zero, add_zero]
    rw [← hΦ_eq]
    exact smoothing_slice_step hd hΘ_cp hΘ_conv hL (hf_conv t) (hf_lip t) (hh t) hx Prod.fst
      measurable_fst (hx_meas.prodMk ((hξ'_meas t).prodMk (hξ''_meas t))) hx_mem (hζ_meas t)
      (hζ_law t) (indepFun_current_daIter_noisy hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas
        hζ_indep hξ'_meas hξ''_meas hnoise_indep t) hΦ_meas hΦ_slice hloss_int
      (hΦ_eq ▸ hinner_int)
  refine ⟨integrable_finsetSum _ fun t _ ↦ (hstep t).1,
    integrable_finsetSum _ fun t _ ↦ (hstep t).2.1, ?_⟩
  rw [integral_finsetSum _ fun t _ ↦ (hstep t).1,
    integral_finsetSum _ fun t _ ↦ (hstep t).2.1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ (hstep t).2.2

/-! ### Causal Second-Moment Bounds on `daGrad` (Lemma 4) -/

private theorem lpNorm_l1TwoPointEst_sq_eq' {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    (hpq : p.HolderConjugate pStar) (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) :
    Convex.lpNorm pStar (l1TwoPointEst f h x ζ ξ' ξ'') ^ 2 =
      ((d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h ^ 2)) *
        ((f (x + h • ζ) - f (x - h • ζ)) + (ξ' - ξ'')) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [l1TwoPointEst_def, Convex.lpNorm_smul Fact.out, mul_pow, sq_abs, lpNorm_signVec_sq hpq hd,
    mul_pow, div_pow, mul_pow]
  have hpow : (d : ℝ) ^ 2 * (d : ℝ) ^ (2 - 2 * p⁻¹.toReal) = (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; congr 1; push_cast; ring
  rw [← hpow]; ring

private theorem integrable_daGrad_lpNorm_sq_noNoise (hd : 0 < d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) {L : ℝ} (hL : 0 ≤ L)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ_meas : ∀ t, Measurable (ζ t)) (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P)
    (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t) ^ 2) P := by
  have hm := ((measurable_lpNorm pStar).comp (measurable_daGrad hΘ_ne hΘ_cp hV_lsc hV
    (fun k ↦ ((hf_lip k).continuous hL).measurable) hη h hζ_meas
    (ξ' := fun _ _ ↦ (0 : ℝ)) (ξ'' := fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) t)).pow_const 2
  have hae : ∀ᵐ ω ∂P, ζ t ω ∈ l1Sphere d :=
    (ae_map_iff (hζ_meas t).aemeasurable measurableSet_l1Sphere).mp
      ((hζ_law t).map_eq ▸ ae_mem_l1Sphere_uniformL1SphereMeasure hd)
  let c : ℝ := (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h t ^ 2)
  refine Integrable.of_bound hm.aestronglyMeasurable (c * (2 * L * h t) ^ 2) ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), daGrad_eq, lpNorm_l1TwoPointEst_sq_eq' hpq hd,
    sub_zero, add_zero]
  set x₀ := daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t
  have hsq : (f t (x₀ + h t • ζ t ω) - f t (x₀ - h t • ζ t ω)) ^ 2 ≤ (2 * L * h t) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_twoPointDiff_le hL (hf_lip t) (hh t).le x₀ hω) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Causal second-moment bound for `daGrad` under canceling noise (`ξ'_t =ᵐ[P] ξ''_t`). -/
theorem expected_daGrad_lpNorm_sq_le_canceling (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm pStar
        (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P ∧
      ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
        12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ ((hf_lip k).continuous hL).measurable
  have hae_all : ∀ᵐ ω ∂P, ∀ k, ξ' k ω = ξ'' k ω := ae_all_iff.mpr hξ_eq
  let x₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t
  have hx₀_meas : Measurable x₀ := measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h
    hζ_meas (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) t
  have hint₀ := integrable_daGrad_lpNorm_sq_noNoise hd_pos hpq hΘ_ne hΘ_cp hV_lsc hV hL hf_lip
    ηRule hη h hh hζ_meas hζ_law t
  have hae_sq0 : (fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) =ᵐ[P]
      fun ω ↦ Convex.lpNorm pStar
        (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t) ^ 2 :=
    hae_all.mono fun ω hω ↦ by dsimp only; rw [daGrad_canceling hω t]
  refine ⟨hint₀.congr hae_sq0.symm, ?_⟩
  rw [integral_congr_ae hae_sq0]
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q₀ ↦
    Convex.lpNorm pStar (l1TwoPointEst (f t) (h t) q₀.2 q₀.1 0 0) ^ 2
  have hΨ_meas : Measurable Ψ := ((measurable_lpNorm pStar).comp
    (measurable_l1TwoPointEst_comp (hf_meas t) (h t) measurable_snd measurable_fst
      measurable_const measurable_const)).pow_const 2
  have hΨ_eq : (fun ω ↦ Ψ (ζ t ω, x₀ ω)) = fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun _ ↦ 0) (fun _ ↦ 0) t) ^ 2 :=
    funext fun ω ↦ by dsimp only [Ψ, x₀]; rw [daGrad_eq]
  obtain ⟨hslice_int, hcomp⟩ := indep_sphere_integral_eq hd_pos (hζ_meas t) (hζ_law t) hx₀_meas
    (indepFun_current_daIter_noNoise hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hζ_indep t)
    hΨ_meas (hΨ_eq ▸ hint₀)
  let _ : IsProbabilityMeasure (P.map x₀) :=
    (Measure.isProbabilityMeasure_map_iff hx₀_meas.aemeasurable).mpr inferInstance
  rw [← hΨ_eq, hcomp]
  simpa using integral_mono hslice_int (integrable_const _) fun u ↦
    integral_lpNorm_l1TwoPointEst_sq_le_noNoise hd hpq hL (hf_lip t) (hh t).ne' u

/-- Integrability of `‖daGrad ... t‖_{p^*}^2` under adversarial noise (`MemLp 2` noise). -/
theorem integrable_daGrad_lpNorm_sq_noisy (hd : 0 < d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P := by
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ ((hf_lip k).continuous hL).measurable
  let x_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t
  have hx_meas : Measurable x_t :=
    measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hξ'_meas hξ''_meas t
  let G : Ω → ℝ := fun ω ↦ f t (x_t ω + h t • ζ t ω) - f t (x_t ω - h t • ζ t ω)
  have hG_meas : Measurable G :=
    ((hf_meas t).comp (hx_meas.add ((hζ_meas t).const_smul (h t)))).sub
      ((hf_meas t).comp (hx_meas.sub ((hζ_meas t).const_smul (h t))))
  have hae : ∀ᵐ ω ∂P, ζ t ω ∈ l1Sphere d :=
    (ae_map_iff (hζ_meas t).aemeasurable measurableSet_l1Sphere).mp
      ((hζ_law t).map_eq ▸ ae_mem_l1Sphere_uniformL1SphereMeasure hd)
  have hG_lp : MemLp G 2 P := MemLp.of_bound hG_meas.aestronglyMeasurable (2 * L * h t) <| by
    filter_upwards [hae] with ω hω
    exact (abs_twoPointDiff_le hL (hf_lip t) (hh t).le (x_t ω) hω)
  let c : ℝ := (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h t ^ 2)
  have heq : (fun ω ↦ Convex.lpNorm pStar
        (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) =
      fun ω ↦ c * (G ω + (ξ' t ω - ξ'' t ω)) ^ 2 := funext fun ω ↦ by
    dsimp only [G, x_t]; rw [daGrad_eq]
    exact lpNorm_l1TwoPointEst_sq_eq' hpq hd (f t) (h t) (x_t ω) (ζ t ω) (ξ' t ω) (ξ'' t ω)
  rw [heq]; exact (hG_lp.add ((hξ'_mem t).sub (hξ''_mem t))).integrable_sq.const_mul c

/-- Causal second-moment bound for `daGrad` under adversarial noise (`IndepFun ζ (ξ', ξ'')`
and `∫ (ξ'_t)^2 ≤ σ^2`, `∫ (ξ''_t)^2 ≤ σ^2`). -/
theorem expected_daGrad_lpNorm_sq_le_noisy (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ) (hη : ∀ t, Measurable (ηRule t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm pStar
        (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P ∧
      ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
        12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
            (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h t ^ 2 := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ ((hf_lip k).continuous hL).measurable
  have hint := integrable_daGrad_lpNorm_sq_noisy hd_pos hpq hΘ_ne hΘ_cp hV_lsc hV hL hf_lip
    ηRule hη h hh hζ_meas hζ_law hξ'_meas hξ''_meas hξ'_mem hξ''_mem t
  refine ⟨hint, ?_⟩
  let x_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    daIter Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t
  have hx_meas : Measurable x_t :=
    measurable_daIter hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hξ'_meas hξ''_meas t
  let v : Ω → EuclideanSpace ℝ (Fin d) × ℝ × ℝ := fun ω ↦ (x_t ω, ξ' t ω, ξ'' t ω)
  have hv_meas : Measurable v := hx_meas.prodMk ((hξ'_meas t).prodMk (hξ''_meas t))
  let Ψ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) → ℝ := fun q₀ ↦
    Convex.lpNorm pStar (l1TwoPointEst (f t) (h t) q₀.2.1 q₀.1 q₀.2.2.1 q₀.2.2.2) ^ 2
  have hΨ_meas : Measurable Ψ := ((measurable_lpNorm pStar).comp
    (measurable_l1TwoPointEst_comp (hf_meas t) (h t) (measurable_fst.comp measurable_snd)
      measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).pow_const 2
  have hΨ_eq : (fun ω ↦ Ψ (ζ t ω, v ω)) = fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f ηRule h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 :=
    funext fun ω ↦ by dsimp only [Ψ, v, x_t]; rw [daGrad_eq]
  obtain ⟨hslice_int, hcomp⟩ := indep_sphere_integral_eq hd_pos (hζ_meas t) (hζ_law t) hv_meas
    (indepFun_current_daIter_noisy hΘ_ne hΘ_cp hV_lsc hV hf_meas hη h hζ_meas hζ_indep
      hξ'_meas hξ''_meas hnoise_indep t) hΨ_meas (hΨ_eq ▸ hint)
  let c : ℝ := (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) / (4 * h t ^ 2)
  have hc_nn : 0 ≤ c := div_nonneg (Real.rpow_nonneg hd_rpos.le _) (by positivity)
  have hslice_le : ∀ q₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ,
      ∫ z, Ψ (z, q₀) ∂uniformL1SphereMeasure d ≤ 12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
        c * (q₀.2.1 - q₀.2.2) ^ 2 := fun q₀ ↦ by
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f t (q₀.1 + h t • z) - f t (q₀.1 - h t • z)
    have hG_cont : Continuous G :=
      (((hf_lip t).continuous hL).comp (continuous_const.add (continuous_id.const_smul (h t)))).sub
        (((hf_lip t).continuous hL).comp (continuous_const.sub (continuous_id.const_smul (h t))))
    have hG_int : Integrable G (uniformL1SphereMeasure d) :=
      Integrable.of_bound hG_cont.aestronglyMeasurable (2 * L * h t) <| by
        filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd_pos] with z hz
        exact abs_twoPointDiff_le hL (hf_lip t) (hh t).le q₀.1 hz
    have hG_int0 : ∫ z, G z ∂uniformL1SphereMeasure d = 0 := by
      have hneg : ∫ z, G z ∂uniformL1SphereMeasure d = ∫ z, G (-z) ∂uniformL1SphereMeasure d := by
        conv_lhs => rw [← uniformL1SphereMeasure_map_neg hd_pos]
        exact integral_map measurable_neg.aemeasurable hG_cont.aestronglyMeasurable
      have hodd : ∀ z, G (-z) = -G z := fun z ↦ by
        dsimp [G]; rw [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub]
      simp_rw [hodd, integral_neg] at hneg; linarith
    have hΨ_slice_eq : (fun z ↦ Ψ (z, q₀)) = fun z ↦
        Convex.lpNorm pStar (l1TwoPointEst (f t) (h t) q₀.1 z 0 0) ^ 2 +
          (2 * c * (q₀.2.1 - q₀.2.2)) * G z + c * (q₀.2.1 - q₀.2.2) ^ 2 := funext fun z ↦ by
      dsimp only [Ψ, G, c]
      rw [lpNorm_l1TwoPointEst_sq_eq' hpq hd_pos, lpNorm_l1TwoPointEst_sq_eq' hpq hd_pos,
        sub_zero, add_zero]; ring
    have h0_int := integrable_lpNorm_l1TwoPointEst_sq_noNoise hd_pos hpq hL (hf_lip t) (h t) q₀.1
    have h0G : Integrable (fun z ↦
        Convex.lpNorm pStar (l1TwoPointEst (f t) (h t) q₀.1 z 0 0) ^ 2 +
          (2 * c * (q₀.2.1 - q₀.2.2)) * G z) (uniformL1SphereMeasure d) :=
      h0_int.add (hG_int.const_mul _)
    have hadd1 := integral_add h0G (integrable_const (c * (q₀.2.1 - q₀.2.2) ^ 2))
    have hadd2 := integral_add h0_int (hG_int.const_mul (2 * c * (q₀.2.1 - q₀.2.2)))
    rw [hΨ_slice_eq, hadd1, hadd2, integral_const_mul, hG_int0, mul_zero, add_zero,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    linarith [integral_lpNorm_l1TwoPointEst_sq_le_noNoise hd hpq hL (hf_lip t) (hh t).ne' q₀.1]
  let _ : IsProbabilityMeasure (P.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
  have hdiff_sq_int : Integrable (fun ω ↦ (ξ' t ω - ξ'' t ω) ^ 2) P :=
    ((hξ'_mem t).sub (hξ''_mem t)).integrable_sq
  have hm_diff : Measurable (fun q₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦
      c * (q₀.2.1 - q₀.2.2) ^ 2) := measurable_const.mul
    (((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd)).pow_const 2)
  have hdiff_map_int : Integrable (fun q₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦
      c * (q₀.2.1 - q₀.2.2) ^ 2) (P.map v) := by
    rw [integrable_map_measure hm_diff.aestronglyMeasurable hv_meas.aemeasurable]
    exact hdiff_sq_int.const_mul c
  have hΔ_sq_le : ∫ ω, (ξ' t ω - ξ'' t ω) ^ 2 ∂P ≤ 4 * σ ^ 2 := by
    have hi1 := (hξ'_mem t).integrable_sq.const_mul 2
    have hi2 := (hξ''_mem t).integrable_sq.const_mul 2
    calc ∫ ω, (ξ' t ω - ξ'' t ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * ξ' t ω ^ 2 + 2 * ξ'' t ω ^ 2) ∂P := integral_mono hdiff_sq_int (hi1.add hi2)
          fun ω ↦ by nlinarith [sq_nonneg (ξ' t ω + ξ'' t ω)]
      _ = 2 * ∫ ω, ξ' t ω ^ 2 ∂P + 2 * ∫ ω, ξ'' t ω ^ 2 ∂P := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ ≤ 4 * σ ^ 2 := by linarith [hσ' t, hσ'' t]
  have hbound_int : Integrable (fun q₀ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦
      12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
        (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
      c * (q₀.2.1 - q₀.2.2) ^ 2) (P.map v) := (integrable_const _).add hdiff_map_int
  have hmono := integral_mono hslice_int hbound_int hslice_le
  rw [integral_add (integrable_const _) hdiff_map_int, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_map hv_meas.aemeasurable hm_diff.aestronglyMeasurable,
    integral_const_mul] at hmono
  have hsecond : c * ∫ ω, (ξ' t ω - ξ'' t ω) ^ 2 ∂P ≤
      (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h t ^ 2 :=
    (mul_le_mul_of_nonneg_left hΔ_sq_le hc_nn).trans_eq (by dsimp [c]; field_simp [(hh t).ne'])
  rw [← hΨ_eq, hcomp]; linarith

end

end Papers.arxiv_2205_13910
