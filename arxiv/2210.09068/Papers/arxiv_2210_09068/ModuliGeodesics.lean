module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2210_09068.ImpurityModel
public import Papers.arxiv_2210_09068.ModuliMetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moduli Geodesics, Boundary Collapse & Creation, and Initial Data (Section 3 Part 2)

Formalization of geodesic boundary attainment, time-reversal creation dynamics, asymptotic
coordinate flattening, and initial field data from Section 3 (`moduli_space_with_boundary.tex`,
lines 211, 231–254, Eq. (20)–(21)) and Section 6 (line 331) of C. Adam, K. Oles,
T. Romanczukiewicz, and A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`):

1. **Finite geodesic arc length**: `IntegrableOn √(moduliMetric)` on `Iic a₀` vs non-integrability
   on `Ici a₀`, `moduliArcLength`, and global inverse `moduliArcLengthInv` on `(0, ∞)`.
2. **Time-reflection invariance and collapse/creation geodesics**: exact `C^1` CCM Lagrangian
   `moduliCCMLagrangian`, time-reflection invariance `t ↦ c - t` of `TauCeti.eulerLagrange1D`,
   finite-time collapse geodesic `moduliGeodesic` (`exists_finiteTime_collapse_geodesic`), and
   reverse creation geodesic `moduliCreationGeodesic` (`exists_finiteTime_creation_geodesic`)
   emerging from the boundary `a = -∞` at `t = 0` and expanding across `ℝ`.
3. **Asymptotic coordinate flattening `a = -b^{-2}` (Eq. (20), line 235)**: kinetic transformation
   to `(16 / 3) * (b')^2`, affine `flatAsympLagrangian` solutions, finite-time collapse
   (`v_b < 0`) and finite-time creation (`v_b > 0`).
4. **Collision and creation initial conditions (Eq. (21) & line 254)**: tangent-space velocity
   profile `initialVelProfile` for collision, and creation initial perturbation
   `creationInitialVel` (`∂_t φ(x, 0) = Φ_AKK(x; a) - 2π`, instantiated at `a = -40`), proving its
   energy density `(1 / 2) * (Φ_AKK(x; a) - 2π)^2` is strictly positive, even, strictly unimodal
   with unique global maximum at `x = 0`, integrable, and equal in total energy to
   `(1 / 2) * l2DistanceSq`.

All results are proved under standard Lean axioms (`0` `sorry`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09068

/-! ### Part 1: Finite Geodesic Distance & Inverse Arc-Length Coordinate (Line 211) -/

/-- Geodesic arc-length coordinate `S(a) = ∫_{-∞}^a √(moduliMetric u) du` measuring the distance
from the boundary `a = -∞` to `a ∈ ℝ`. -/
noncomputable def moduliArcLength (a : ℝ) : ℝ := ∫ u in Iic a, Real.sqrt (moduliMetric u)

theorem moduliArcLength_def :
    moduliArcLength = fun a ↦ ∫ u in Iic a, Real.sqrt (moduliMetric u) := by rfl

@[simp]
theorem moduliArcLength_apply (a : ℝ) :
    moduliArcLength a = ∫ u in Iic a, Real.sqrt (moduliMetric u) := by rfl

/-- Finite geodesic distance to the boundary `a = -∞`: `u ↦ √(moduliMetric u)` is integrable on
`Iic a₀` for every `a₀ : ℝ` (line 211). -/
theorem integrableOn_sqrt_moduliMetric_Iic (a₀ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.sqrt (moduliMetric u)) (Iic a₀) volume := by
  rcases eventually_atBot.mp (tendsto_neg_cube_mul_moduliMetric_atBot.eventually
    (eventually_le_nhds (by norm_num : (8 / 3 : ℝ) < 4))) with ⟨M, hM⟩
  let R : ℝ := max 1 (-M)
  have hint_neg : IntegrableOn (fun u : ℝ ↦ (-u) ^ (-3 / 2 : ℝ)) (Iic (-R)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by positivity : 0 < R))
    rwa [show (Neg.neg ⁻¹' Ioi R) = Iio (-R) by ext u; simp [lt_neg]] at hcomp
  have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (moduliMetric u)) := continuous_moduliMetric.sqrt
  have hint_tail : IntegrableOn (fun u : ℝ ↦ Real.sqrt (moduliMetric u)) (Iic (-R)) volume := by
    refine (hint_neg.const_mul 2).mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hu_le : u ≤ -R := hu
    have hu_neg : 0 < -u := by dsimp [R] at hu_le; linarith [le_max_left (1 : ℝ) (-M)]
    have hcube_le := hM u (hu_le.trans (by dsimp [R]; linarith [le_max_right (1 : ℝ) (-M)]))
    have hmod_le : moduliMetric u ≤ 4 * (-u) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_neg.le,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have h4 : Real.sqrt (4 * (-u) ^ (-3 : ℝ)) = 2 * (-u) ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hu_neg.le]; norm_num
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h4]; exact Real.sqrt_le_sqrt hmod_le
  exact (hint_tail.union hcont.continuousOn.integrableOn_Icc).mono_set fun u hu ↦
    (le_or_gt u (-R)).imp id (fun h ↦ ⟨h.le, hu⟩)

/-- Infinite geodesic distance to `+∞`: `u ↦ √(moduliMetric u)` is not integrable on `Ici a₀`
for any `a₀ : ℝ`. -/
theorem not_integrableOn_sqrt_moduliMetric_Ici (a₀ : ℝ) :
    ¬ IntegrableOn (fun u : ℝ ↦ Real.sqrt (moduliMetric u)) (Ici a₀) volume := by
  intro hint
  rcases eventually_atTop.mp (tendsto_moduliMetric_atTop.eventually
    (eventually_ge_nhds (by linarith [Real.two_le_pi] : (1 : ℝ) < 4 * Real.pi))) with ⟨M, hM⟩
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (max a₀ M)) volume := by
    refine (hint.mono_set (Ici_subset_Ici.mpr (le_max_left a₀ M))).mono'
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Real.norm_of_nonneg zero_le_one]
    simpa using Real.sqrt_le_sqrt (hM u ((le_max_right a₀ M).trans hu))
  rw [integrableOn_const_iff] at hint1
  rcases hint1 with h0 | hfin
  · norm_num at h0
  · rw [Real.volume_Ici] at hfin; exact hfin.ne rfl

/-- Fundamental theorem of calculus for `moduliArcLength`:
`HasDerivAt moduliArcLength (√(moduliMetric a)) a`. -/
theorem hasDerivAt_moduliArcLength (a : ℝ) :
    HasDerivAt moduliArcLength (Real.sqrt (moduliMetric a)) a := by
  have hcont : Continuous fun u : ℝ ↦ Real.sqrt (moduliMetric u) := continuous_moduliMetric.sqrt
  have hFTC : HasDerivAt (fun u : ℝ ↦
      moduliArcLength (a - 1) + ∫ t in (a - 1)..u, Real.sqrt (moduliMetric t))
      (Real.sqrt (moduliMetric a)) a := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (a - 1) a)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add
      (moduliArcLength (a - 1))
  refine hFTC.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_); dsimp only
  have hsub := intervalIntegral.integral_Iic_sub_Iic (integrableOn_sqrt_moduliMetric_Iic (a - 1))
    (integrableOn_sqrt_moduliMetric_Iic u)
  rw [moduliArcLength_apply, moduliArcLength_apply]; linarith

theorem deriv_moduliArcLength (a : ℝ) :
    deriv moduliArcLength a = Real.sqrt (moduliMetric a) := (hasDerivAt_moduliArcLength a).deriv

@[continuity, fun_prop]
theorem continuous_moduliArcLength : Continuous moduliArcLength :=
  continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_moduliArcLength a).continuousAt

theorem strictMono_moduliArcLength : StrictMono moduliArcLength :=
  strictMono_of_deriv_pos fun a ↦ by
    rw [deriv_moduliArcLength]; exact Real.sqrt_pos.mpr (moduliMetric_pos a)

theorem moduliArcLength_pos (a : ℝ) : 0 < moduliArcLength a := by
  have hsub : moduliArcLength a - moduliArcLength (a - 1) =
      ∫ u in (a - 1)..a, Real.sqrt (moduliMetric u) := by
    rw [moduliArcLength_apply, moduliArcLength_apply]
    exact intervalIntegral.integral_Iic_sub_Iic (integrableOn_sqrt_moduliMetric_Iic (a - 1))
      (integrableOn_sqrt_moduliMetric_Iic a)
  have hpos_int : 0 < ∫ u in (a - 1)..a, Real.sqrt (moduliMetric u) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      (continuous_moduliMetric.sqrt.intervalIntegrable (a - 1) a)
      (fun u ↦ Real.sqrt_pos.mpr (moduliMetric_pos u)) (by linarith)
  have hnn : 0 ≤ moduliArcLength (a - 1) := by
    rw [moduliArcLength_apply]
    exact setIntegral_nonneg measurableSet_Iic fun u _ ↦ Real.sqrt_nonneg _
  linarith

theorem tendsto_moduliArcLength_atBot : Tendsto moduliArcLength atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun a u ↦ (Iic a).indicator (fun r ↦ Real.sqrt (moduliMetric r)) u
  have hmeas : ∀ᶠ a in atBot, AEStronglyMeasurable (F a) (volume.restrict (Iic (0 : ℝ))) :=
    Eventually.of_forall fun a ↦
      (continuous_moduliMetric.sqrt.measurable.indicator measurableSet_Iic).aestronglyMeasurable
  have hbound : ∀ᶠ a in atBot, ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))),
      ‖F a u‖ ≤ Real.sqrt (moduliMetric u) :=
    Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _)]
      by_cases hu : u ∈ Iic a <;> [rw [indicator_of_mem hu];
        (rw [indicator_of_notMem hu]; exact Real.sqrt_nonneg _)]
  have hlim : ∀ᵐ u ∂(volume.restrict (Iic (0 : ℝ))), Tendsto (fun a ↦ F a u) atBot (𝓝 0) :=
    Eventually.of_forall fun u ↦ tendsto_const_nhds.congr' <|
      (eventually_lt_atBot u).mono fun a ha ↦ by
        dsimp [F]; rw [indicator_of_notMem (by simp [mem_Iic, ha.not_ge])]
  have hint := tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun u ↦ Real.sqrt (moduliMetric u)) hmeas hbound (integrableOn_sqrt_moduliMetric_Iic 0) hlim
  have hev : ∀ᶠ a in atBot, moduliArcLength a = ∫ u in Iic (0 : ℝ), F a u := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
    rw [moduliArcLength_apply, ← inter_eq_self_of_subset_right (Iic_subset_Iic.mpr ha),
      ← setIntegral_indicator measurableSet_Iic]
  refine Tendsto.congr' (EventuallyEq.symm hev) (by simpa using hint)

theorem tendsto_moduliArcLength_atTop : Tendsto moduliArcLength atTop atTop := by
  rcases eventually_atTop.mp (tendsto_moduliMetric_atTop.eventually
    (eventually_ge_nhds (by linarith [Real.two_le_pi] : (1 : ℝ) < 4 * Real.pi))) with ⟨R, hR⟩
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (moduliArcLength R)
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -R))))
  filter_upwards [eventually_ge_atTop R] with a ha
  have hsub : moduliArcLength a - moduliArcLength R =
      ∫ u in R..a, Real.sqrt (moduliMetric u) := by
    rw [moduliArcLength_apply, moduliArcLength_apply]
    exact intervalIntegral.integral_Iic_sub_Iic (integrableOn_sqrt_moduliMetric_Iic R)
      (integrableOn_sqrt_moduliMetric_Iic a)
  have hint_le : a - R ≤ ∫ u in R..a, Real.sqrt (moduliMetric u) := by
    rw [← show ∫ _ in R..a, (1 : ℝ) = a - R by simp]
    refine intervalIntegral.integral_mono_on ha intervalIntegrable_const
      (continuous_moduliMetric.sqrt.intervalIntegrable R a) fun u hu ↦ ?_
    simpa using Real.sqrt_le_sqrt (hR u hu.1)
  change moduliArcLength R + (a + -R) ≤ moduliArcLength a; linarith

theorem mem_range_moduliArcLength {s : ℝ} (hs : 0 < s) : s ∈ Set.range moduliArcLength := by
  rcases (tendsto_moduliArcLength_atBot.eventually (eventually_lt_nhds hs)).exists with ⟨a₁, ha₁⟩
  rcases (tendsto_atTop.mp tendsto_moduliArcLength_atTop s).exists with ⟨a₂, ha₂⟩
  have ha₁₂ : a₁ ≤ a₂ := by
    by_contra hlt; linarith [strictMono_moduliArcLength (not_le.mp hlt)]
  rcases intermediate_value_Icc ha₁₂ continuous_moduliArcLength.continuousOn
    ⟨ha₁.le, ha₂⟩ with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Global inverse of `moduliArcLength` on `(0, ∞)` (totalized outside `(0, ∞)`). -/
noncomputable def moduliArcLengthInv (s : ℝ) : ℝ := Function.invFun moduliArcLength s

theorem moduliArcLengthInv_def : moduliArcLengthInv = Function.invFun moduliArcLength := by rfl

theorem moduliArcLength_moduliArcLengthInv {s : ℝ} (hs : 0 < s) :
    moduliArcLength (moduliArcLengthInv s) = s := by
  rw [moduliArcLengthInv_def]; exact Function.invFun_eq (mem_range_moduliArcLength hs)

theorem moduliArcLengthInv_moduliArcLength (a : ℝ) :
    moduliArcLengthInv (moduliArcLength a) = a := by
  rw [moduliArcLengthInv_def]
  exact Function.leftInverse_invFun strictMono_moduliArcLength.injective a

theorem strictMonoOn_moduliArcLengthInv : StrictMonoOn moduliArcLengthInv (Ioi 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ by
    rw [← strictMono_moduliArcLength.lt_iff_lt, moduliArcLength_moduliArcLengthInv hs₁,
      moduliArcLength_moduliArcLengthInv hs₂]
    exact hlt

theorem continuousAt_moduliArcLengthInv {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ContinuousAt moduliArcLengthInv s₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let u₀ : ℝ := moduliArcLengthInv s₀
  have hu₀ : moduliArcLength u₀ = s₀ := moduliArcLength_moduliArcLengthInv hs₀
  have hlt1 : moduliArcLength (u₀ - ε) < s₀ := hu₀ ▸ strictMono_moduliArcLength (by linarith)
  have hlt2 : s₀ < moduliArcLength (u₀ + ε) := hu₀ ▸ strictMono_moduliArcLength (by linarith)
  let δ : ℝ := min (s₀ - moduliArcLength (u₀ - ε)) (moduliArcLength (u₀ + ε) - s₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hml : δ ≤ s₀ - moduliArcLength (u₀ - ε) := min_le_left _ _
  have hmr : δ ≤ moduliArcLength (u₀ + ε) - s₀ := min_le_right _ _
  have hs1 : moduliArcLength (u₀ - ε) < s := by linarith [(abs_lt.mp hs).1]
  have hs2 : s < moduliArcLength (u₀ + ε) := by linarith [(abs_lt.mp hs).2]
  have hs_pos : 0 < s := (moduliArcLength_pos (u₀ - ε)).trans hs1
  have hu1 : u₀ - ε < moduliArcLengthInv s := by
    rw [← strictMono_moduliArcLength.lt_iff_lt, moduliArcLength_moduliArcLengthInv hs_pos]
    exact hs1
  have hu2 : moduliArcLengthInv s < u₀ + ε := by
    rw [← strictMono_moduliArcLength.lt_iff_lt, moduliArcLength_moduliArcLengthInv hs_pos]
    exact hs2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem hasDerivAt_moduliArcLengthInv {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt moduliArcLengthInv (Real.sqrt (moduliMetric (moduliArcLengthInv s₀)))⁻¹ s₀ :=
  HasDerivAt.of_local_left_inverse (continuousAt_moduliArcLengthInv hs₀)
    (hasDerivAt_moduliArcLength (moduliArcLengthInv s₀))
    (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
    (eventually_of_mem (Ioi_mem_nhds hs₀) fun _ hs ↦ moduliArcLength_moduliArcLengthInv hs)

theorem tendsto_moduliArcLengthInv_nhdsGT_zero :
    Tendsto moduliArcLengthInv (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]; intro M
  filter_upwards [Ioo_mem_nhdsGT (moduliArcLength_pos M)] with s hs
  exact strictMono_moduliArcLength.le_iff_le.mp
    ((moduliArcLength_moduliArcLengthInv hs.1).symm ▸ hs.2.le)

/-! ### Part 2: CCM Lagrangian, Time-Reflection Symmetry & Collapse Geodesic -/

/-- Reduced 1D CCM Lagrangian `L(da, a, t) = (1 / 2) * moduliMetric a * da ^ 2` for the
`sG²` BPS-impurity moduli space. -/
noncomputable def moduliCCMLagrangian (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * moduliMetric p.2.1 * p.1 ^ 2

theorem moduliCCMLagrangian_def :
    moduliCCMLagrangian = fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * moduliMetric p.2.1 * p.1 ^ 2 := by
  rfl

@[simp]
theorem moduliCCMLagrangian_apply (da a t : ℝ) :
    moduliCCMLagrangian (da, a, t) = (1 / 2 : ℝ) * moduliMetric a * da ^ 2 := by rfl

private theorem lagrangianVelDeriv_moduliCCMLagrangian (v q t : ℝ) :
    TauCeti.lagrangianVelDeriv moduliCCMLagrangian v q t = moduliMetric q * v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hpow := (hasDerivAt_pow 2 v).const_mul ((1 / 2 : ℝ) * moduliMetric q)
  have hvel : HasDerivAt (fun w : ℝ ↦ moduliCCMLagrangian (w, q, t)) (moduliMetric q * v) v := by
    convert hpow using 1 <;> [funext w; skip] <;> [rw [moduliCCMLagrangian_apply]; ring]
  exact hvel.deriv

private theorem lagrangianPosDeriv_moduliCCMLagrangian (v q t : ℝ) :
    TauCeti.lagrangianPosDeriv moduliCCMLagrangian v q t =
      (1 / 2 : ℝ) * moduliMetricDeriv q * v ^ 2 := by
  rw [TauCeti.lagrangianPosDeriv_def]
  have hg := ((hasDerivAt_moduliMetric q).const_mul (1 / 2 : ℝ)).mul_const (v ^ 2)
  have hq : HasDerivAt (fun y ↦ moduliCCMLagrangian (v, y, t))
      ((1 / 2 : ℝ) * moduliMetricDeriv q * v ^ 2) q := by
    convert hg using 1; funext y; rw [moduliCCMLagrangian_apply]
  exact hq.deriv

/-- Time-reflection invariance of the 1D CCM geodesic Euler–Lagrange equation (lines 254, 331):
replacing `s ↦ a s` by `s ↦ a (c - s)` leaves `TauCeti.eulerLagrange1D moduliCCMLagrangian`
unchanged at corresponding times. -/
theorem eulerLagrange1D_moduliCCMLagrangian_timeReflect (a : ℝ → ℝ) (c t : ℝ) :
    TauCeti.eulerLagrange1D moduliCCMLagrangian (fun s ↦ a (c - s)) t =
      TauCeti.eulerLagrange1D moduliCCMLagrangian a (c - t) := by
  have hmom : TauCeti.lagrangianMomentum moduliCCMLagrangian (fun s ↦ a (c - s)) =
      fun s ↦ -TauCeti.lagrangianMomentum moduliCCMLagrangian a (c - s) := by
    funext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianMomentum_def,
      lagrangianVelDeriv_moduliCCMLagrangian, lagrangianVelDeriv_moduliCCMLagrangian,
      deriv_comp_const_sub a c s, mul_neg]
  have hdmom : deriv (TauCeti.lagrangianMomentum moduliCCMLagrangian (fun s ↦ a (c - s))) t =
      deriv (TauCeti.lagrangianMomentum moduliCCMLagrangian a) (c - t) := by
    rw [hmom, deriv.fun_neg, deriv_comp_const_sub (TauCeti.lagrangianMomentum moduliCCMLagrangian a)
      c t, neg_neg]
  have hpos : TauCeti.lagrangianPosDeriv moduliCCMLagrangian
      (deriv (fun s ↦ a (c - s)) t) (a (c - t)) t =
      TauCeti.lagrangianPosDeriv moduliCCMLagrangian (deriv a (c - t)) (a (c - t)) (c - t) := by
    rw [lagrangianPosDeriv_moduliCCMLagrangian, lagrangianPosDeriv_moduliCCMLagrangian,
      deriv_comp_const_sub a c t, neg_sq]
  rw [TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def, hdmom, hpos]

/-- Time-reflection invariance at `c = 0`: `s ↦ a (-s)` preserves
`TauCeti.eulerLagrange1D moduliCCMLagrangian`. -/
theorem eulerLagrange1D_moduliCCMLagrangian_neg (a : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D moduliCCMLagrangian (fun s ↦ a (-s)) t =
      TauCeti.eulerLagrange1D moduliCCMLagrangian a (-t) := by
  simpa only [zero_sub] using eulerLagrange1D_moduliCCMLagrangian_timeReflect a 0 t

/-- Kinetic energy invariance under time reflection `s ↦ a (c - s)`. -/
theorem moduliCCMLagrangian_timeReflect_energy (a : ℝ → ℝ) (c t : ℝ) :
    (1 / 2 : ℝ) * moduliMetric (a (c - t)) * deriv (fun s ↦ a (c - s)) t ^ 2 =
      (1 / 2 : ℝ) * moduliMetric (a (c - t)) * deriv a (c - t) ^ 2 := by
  rw [deriv_comp_const_sub a c t, neg_sq]

/-- Exact geodesic trajectory starting at `a₀` with initial speed `v₀` toward the boundary
`a = -∞`: `a(t) = S⁻¹(S(a₀) - √(g(a₀)) * v₀ * t)`. -/
noncomputable def moduliGeodesic (a₀ v₀ t : ℝ) : ℝ :=
  moduliArcLengthInv (moduliArcLength a₀ - Real.sqrt (moduliMetric a₀) * v₀ * t)

theorem moduliGeodesic_def :
    moduliGeodesic = fun a₀ v₀ t ↦
      moduliArcLengthInv (moduliArcLength a₀ - Real.sqrt (moduliMetric a₀) * v₀ * t) := by rfl

@[simp]
theorem moduliGeodesic_apply (a₀ v₀ t : ℝ) :
    moduliGeodesic a₀ v₀ t =
      moduliArcLengthInv (moduliArcLength a₀ - Real.sqrt (moduliMetric a₀) * v₀ * t) := by rfl

theorem moduliGeodesic_zero (a₀ v₀ : ℝ) : moduliGeodesic a₀ v₀ 0 = a₀ := by
  rw [moduliGeodesic_apply, mul_zero, sub_zero, moduliArcLengthInv_moduliArcLength]

/-- Derivative of `moduliGeodesic a₀ v₀` at any `t` strictly before the collapse time
`T = S(a₀) / (√(g(a₀)) * v₀)`. -/
theorem hasDerivAt_moduliGeodesic {a₀ v₀ t : ℝ} (hv₀ : 0 < v₀)
    (ht : t < moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)) :
    HasDerivAt (moduliGeodesic a₀ v₀)
      (-(Real.sqrt (moduliMetric a₀) * v₀) / Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ t)))
      t := by
  let c : ℝ := Real.sqrt (moduliMetric a₀) * v₀
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (moduliMetric_pos a₀)) hv₀
  have hs_pos : 0 < moduliArcLength a₀ - c * t := by
    have := (lt_div_iff₀ hc_pos).mp ht; linarith
  have hs_deriv : HasDerivAt (fun r : ℝ ↦ moduliArcLength a₀ - c * r) (-c) t := by
    convert (hasDerivAt_const t (moduliArcLength a₀)).fun_sub ((hasDerivAt_id' t).const_mul c)
      using 1
    ring
  convert (hasDerivAt_moduliArcLengthInv hs_pos).comp t hs_deriv using 1
  · funext r; dsimp [c]; rw [moduliGeodesic_apply]
  · rw [moduliGeodesic_apply, div_eq_mul_inv]; dsimp [c]; ring

/-- Initial velocity `HasDerivAt (moduliGeodesic a₀ v₀) (-v₀) 0` for `v₀ > 0`. -/
theorem hasDerivAt_moduliGeodesic_zero {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) :
    HasDerivAt (moduliGeodesic a₀ v₀) (-v₀) 0 := by
  have hT_pos : 0 < moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀) :=
    div_pos (moduliArcLength_pos a₀) (mul_pos (Real.sqrt_pos.mpr (moduliMetric_pos a₀)) hv₀)
  have h := hasDerivAt_moduliGeodesic hv₀ hT_pos
  rw [moduliGeodesic_zero] at h
  have hne : Real.sqrt (moduliMetric a₀) ≠ 0 := (Real.sqrt_pos.mpr (moduliMetric_pos a₀)).ne'
  convert h using 1
  rw [neg_div, mul_div_cancel_left₀ _ hne]

/-- `moduliGeodesic a₀ v₀` is `C^1` on `Ico 0 T` (in fact on `Iio T`). -/
theorem contDiffOn_moduliGeodesic {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) :
    ContDiffOn ℝ 1 (moduliGeodesic a₀ v₀)
      (Ico 0 (moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀))) := by
  let T : ℝ := moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)
  change ContDiffOn ℝ 1 (moduliGeodesic a₀ v₀) (Ico 0 T)
  refine ContDiffOn.mono ?_ Ico_subset_Iio_self
  change ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (moduliGeodesic a₀ v₀) (Iio T)
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (isOpen_Iio.uniqueDiffOn)]
  have hdiff_on : DifferentiableOn ℝ (moduliGeodesic a₀ v₀) (Iio T) :=
    fun t ht ↦ (hasDerivAt_moduliGeodesic hv₀ ht).differentiableAt.differentiableWithinAt
  have hcont_on : ContinuousOn (moduliGeodesic a₀ v₀) (Iio T) := hdiff_on.continuousOn
  have hderiv_eq : EqOn (iteratedDerivWithin 1 (moduliGeodesic a₀ v₀) (Iio T))
      (fun t ↦ -(Real.sqrt (moduliMetric a₀) * v₀) /
        Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ t))) (Iio T) := fun t ht ↦ by
    rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_Iio ht,
      (hasDerivAt_moduliGeodesic hv₀ ht).deriv]
  have hcont_rhs : ContinuousOn (fun t ↦ -(Real.sqrt (moduliMetric a₀) * v₀) /
      Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ t))) (Iio T) :=
    continuousOn_const.div (continuous_moduliMetric.sqrt.comp_continuousOn hcont_on)
      fun t _ ↦ (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · cases m with
    | zero => simpa [iteratedDerivWithin_zero] using hcont_on
    | succ k =>
      have hk : k = 0 := by have : ((k + 1 : ℕ) : ℕ∞) ≤ 1 := hm; norm_cast at this; omega
      subst hk; exact hcont_rhs.congr hderiv_eq
  · cases m with
    | zero => simpa [iteratedDerivWithin_zero] using hdiff_on
    | succ k => exfalso; have : ((k + 1 : ℕ) : ℕ∞) < 1 := hm; norm_cast at this

/-- Energy conservation along `moduliGeodesic a₀ v₀` for all `t < T`. -/
theorem moduliGeodesic_energy_eq {a₀ v₀ t : ℝ} (hv₀ : 0 < v₀)
    (ht : t < moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)) :
    (1 / 2 : ℝ) * moduliMetric (moduliGeodesic a₀ v₀ t) *
        deriv (moduliGeodesic a₀ v₀) t ^ 2 =
      (1 / 2 : ℝ) * moduliMetric a₀ * v₀ ^ 2 := by
  have hne : moduliMetric (moduliGeodesic a₀ v₀ t) ≠ 0 := moduliMetric_ne_zero _
  rw [(hasDerivAt_moduliGeodesic hv₀ ht).deriv, div_pow, neg_sq, mul_pow,
    Real.sq_sqrt (moduliMetric_nonneg a₀), Real.sq_sqrt (moduliMetric_nonneg _),
    mul_assoc, mul_comm (moduliMetric (moduliGeodesic a₀ v₀ t)), div_mul_cancel₀ _ hne]
  ring

/-- Exact CCM geodesic Euler–Lagrange momentum derivative along `moduliGeodesic a₀ v₀` (`t < T`):
`d/dt (g(a(t)) * a'(t)) = (1 / 2) * g'(a(t)) * (a'(t))^2`. -/
theorem moduliGeodesic_hasDerivAt_momentum {a₀ v₀ t : ℝ} (hv₀ : 0 < v₀)
    (ht : t < moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)) :
    HasDerivAt
      (fun s : ℝ ↦ moduliMetric (moduliGeodesic a₀ v₀ s) * deriv (moduliGeodesic a₀ v₀) s)
      ((1 / 2 : ℝ) * moduliMetricDeriv (moduliGeodesic a₀ v₀ t) *
        deriv (moduliGeodesic a₀ v₀) t ^ 2) t := by
  let T : ℝ := moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)
  let c : ℝ := Real.sqrt (moduliMetric a₀) * v₀
  have heq : ∀ s ∈ Iio T,
      moduliMetric (moduliGeodesic a₀ v₀ s) * deriv (moduliGeodesic a₀ v₀) s =
        -c * Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s)) := fun s hs ↦ by
    rw [(hasDerivAt_moduliGeodesic hv₀ hs).deriv]
    have hne : Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s)) ≠ 0 :=
      (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
    have hsq : moduliMetric (moduliGeodesic a₀ v₀ s) =
        Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s)) ^ 2 :=
      (Real.sq_sqrt (moduliMetric_nonneg _)).symm
    dsimp [c]
    calc moduliMetric (moduliGeodesic a₀ v₀ s) *
          (-(Real.sqrt (moduliMetric a₀) * v₀) /
            Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s)))
        = -(Real.sqrt (moduliMetric a₀) * v₀) *
            (moduliMetric (moduliGeodesic a₀ v₀ s) /
              Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s))) := by ring
      _ = -(Real.sqrt (moduliMetric a₀) * v₀) *
            Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ s)) := by
          conv_lhs => rhs; lhs; rw [hsq]
          rw [sq, mul_div_cancel_right₀ _ hne]
  have hcomp_g : HasDerivAt (fun s : ℝ ↦ moduliMetric (moduliGeodesic a₀ v₀ s))
      (moduliMetricDeriv (moduliGeodesic a₀ v₀ t) * deriv (moduliGeodesic a₀ v₀) t) t := by
    have hd := hasDerivAt_moduliGeodesic hv₀ ht
    rw [← hd.deriv] at hd
    exact (hasDerivAt_moduliMetric (moduliGeodesic a₀ v₀ t)).comp t hd
  have hcongr := ((hcomp_g.sqrt (moduliMetric_ne_zero _)).const_mul (-c)).congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds ht) heq)
  rw [(hasDerivAt_moduliGeodesic hv₀ ht).deriv] at hcongr ⊢
  have hne : Real.sqrt (moduliMetric (moduliGeodesic a₀ v₀ t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
  convert hcongr using 1; dsimp [c]; field_simp [hne]

/-- The curve `moduliGeodesic a₀ v₀` solves the 1D CCM Euler–Lagrange equation
`TauCeti.eulerLagrange1D moduliCCMLagrangian (moduliGeodesic a₀ v₀) t = 0` for all `t < T`. -/
theorem eulerLagrange1D_moduliGeodesic_eq_zero {a₀ v₀ t : ℝ} (hv₀ : 0 < v₀)
    (ht : t < moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀)) :
    TauCeti.eulerLagrange1D moduliCCMLagrangian (moduliGeodesic a₀ v₀) t = 0 := by
  have hmom : TauCeti.lagrangianMomentum moduliCCMLagrangian (moduliGeodesic a₀ v₀) =
      fun s ↦ moduliMetric (moduliGeodesic a₀ v₀ s) * deriv (moduliGeodesic a₀ v₀) s := by
    funext s
    rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_moduliCCMLagrangian]
  have hpos : TauCeti.lagrangianPosDeriv moduliCCMLagrangian
      (deriv (moduliGeodesic a₀ v₀) t) (moduliGeodesic a₀ v₀ t) t =
      (1 / 2 : ℝ) * moduliMetricDeriv (moduliGeodesic a₀ v₀ t) *
        deriv (moduliGeodesic a₀ v₀) t ^ 2 :=
    lagrangianPosDeriv_moduliCCMLagrangian _ _ _
  rw [TauCeti.eulerLagrange1D_def, hmom, (moduliGeodesic_hasDerivAt_momentum hv₀ ht).deriv, hpos,
    sub_self]

/-- Finite-time boundary attainment: `moduliGeodesic a₀ v₀ t → -∞` as `t → T⁻`. -/
theorem tendsto_moduliGeodesic_atBot {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) :
    Tendsto (moduliGeodesic a₀ v₀)
      (𝓝[<] (moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀))) atBot := by
  let c : ℝ := Real.sqrt (moduliMetric a₀) * v₀
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (moduliMetric_pos a₀)) hv₀
  let T : ℝ := moduliArcLength a₀ / c
  have hs_lim : Tendsto (fun t : ℝ ↦ moduliArcLength a₀ - c * t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun t : ℝ ↦ moduliArcLength a₀ - c * t) (𝓝 T)
          (𝓝 (moduliArcLength a₀ - c * T)) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
      rw [show moduliArcLength a₀ - c * T = 0 by dsimp [T]; field_simp [hc_pos.ne']; ring]
        at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hmul := (lt_div_iff₀ hc_pos).mp (ht : t < T)
      change 0 < moduliArcLength a₀ - c * t; linarith
  simpa only [Function.comp_def, moduliGeodesic_def] using
    tendsto_moduliArcLengthInv_nhdsGT_zero.comp hs_lim

/-- Finite-time `L²` collapse to the `2 * π` vacuum along `moduliGeodesic a₀ v₀`. -/
theorem tendsto_l2DistanceSq_phiAKK_moduliGeodesic_zero {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) :
    Tendsto (fun t : ℝ ↦
        l2DistanceSq (fun x ↦ phiAKK x (moduliGeodesic a₀ v₀ t)) (fun _ ↦ 2 * Real.pi))
      (𝓝[<] (moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀))) (𝓝 0) :=
  tendsto_l2DistanceSq_phiAKK_two_pi_atBot.comp (tendsto_moduliGeodesic_atBot hv₀)

/-- Exact finite-time geodesic collapse theorem (lines 211, 231–242): for any `a₀ : ℝ` and
initial speed `v₀ > 0` with kinetic energy `E = (1 / 2) * g(a₀) * v₀^2 > 0`, there exist a
finite collapse time `T = S(a₀) / √(2 E) > 0` and a `C^1` trajectory `a` on `[0, T)` satisfying
initial data `a 0 = a₀` and `a'(0) = -v₀`, exact energy conservation, the geodesic Euler–Lagrange
equation on `(0, T)`, `a(t) → -∞`, and `L²(phiAKK · (a t), 2π)^2 → 0` as `t → T⁻`. -/
theorem exists_finiteTime_collapse_geodesic (a₀ v₀ : ℝ) (hv₀ : 0 < v₀) :
    let E : ℝ := (1 / 2 : ℝ) * moduliMetric a₀ * v₀ ^ 2
    ∃ T > 0, ∃ a : ℝ → ℝ,
      T = moduliArcLength a₀ / Real.sqrt (2 * E) ∧
      ContDiffOn ℝ 1 a (Ico 0 T) ∧
      a 0 = a₀ ∧
      HasDerivAt a (-v₀) 0 ∧
      (∀ t ∈ Ico 0 T, (1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2 = E) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ moduliMetric (a s) * deriv a s)
          ((1 / 2 : ℝ) * moduliMetricDeriv (a t) * deriv a t ^ 2) t ∧
        TauCeti.eulerLagrange1D moduliCCMLagrangian a t = 0) ∧
      Tendsto a (𝓝[<] T) atBot ∧
      Tendsto (fun t ↦ l2DistanceSq (fun x ↦ phiAKK x (a t)) (fun _ ↦ 2 * Real.pi))
        (𝓝[<] T) (𝓝 0) := by
  intro E
  have h2E : Real.sqrt (2 * E) = Real.sqrt (moduliMetric a₀) * v₀ := by
    rw [show 2 * E = moduliMetric a₀ * v₀ ^ 2 by dsimp [E]; ring,
      Real.sqrt_mul (moduliMetric_nonneg a₀), Real.sqrt_sq hv₀.le]
  let T : ℝ := moduliArcLength a₀ / Real.sqrt (2 * E)
  have hT_eq : T = moduliArcLength a₀ / (Real.sqrt (moduliMetric a₀) * v₀) := by
    dsimp [T]; rw [h2E]
  have hT_pos : 0 < T := hT_eq ▸ div_pos (moduliArcLength_pos a₀)
    (mul_pos (Real.sqrt_pos.mpr (moduliMetric_pos a₀)) hv₀)
  refine ⟨T, hT_pos, moduliGeodesic a₀ v₀, rfl, hT_eq ▸ contDiffOn_moduliGeodesic hv₀,
    moduliGeodesic_zero a₀ v₀, hasDerivAt_moduliGeodesic_zero hv₀,
    fun t ht ↦ moduliGeodesic_energy_eq hv₀ (hT_eq ▸ ht.2),
    fun t ht ↦ ⟨moduliGeodesic_hasDerivAt_momentum hv₀ (hT_eq ▸ ht.2),
      eulerLagrange1D_moduliGeodesic_eq_zero hv₀ (hT_eq ▸ ht.2)⟩,
    hT_eq ▸ tendsto_moduliGeodesic_atBot hv₀,
    hT_eq ▸ tendsto_l2DistanceSq_phiAKK_moduliGeodesic_zero hv₀⟩

/-! ### Part 3: Reverse Creation Geodesic Emerging from the Boundary (Lines 254, 331) -/

/-- Exact reverse creation geodesic emerging from the boundary `a = -∞` at `t = 0` with
conserved kinetic energy `E > 0`: `a(t) = S⁻¹(√(2 E) * t)`. -/
noncomputable def moduliCreationGeodesic (E t : ℝ) : ℝ :=
  moduliArcLengthInv (Real.sqrt (2 * E) * t)

theorem moduliCreationGeodesic_def :
    moduliCreationGeodesic = fun E t ↦ moduliArcLengthInv (Real.sqrt (2 * E) * t) := by rfl

@[simp]
theorem moduliCreationGeodesic_apply (E t : ℝ) :
    moduliCreationGeodesic E t = moduliArcLengthInv (Real.sqrt (2 * E) * t) := by rfl

/-- Exact time-reflection identity linking `moduliCreationGeodesic` and `moduliGeodesic`:
for `E = (1 / 2) g(a₀) v₀^2` and `T = S(a₀) / √(2 E)`,
`moduliCreationGeodesic E t = moduliGeodesic a₀ v₀ (T - t)`. -/
theorem moduliCreationGeodesic_eq_moduliGeodesic_timeReflect {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) (t : ℝ) :
    let E : ℝ := (1 / 2 : ℝ) * moduliMetric a₀ * v₀ ^ 2
    let T : ℝ := moduliArcLength a₀ / Real.sqrt (2 * E)
    moduliCreationGeodesic E t = moduliGeodesic a₀ v₀ (T - t) := by
  intro E T
  have h2E : Real.sqrt (2 * E) = Real.sqrt (moduliMetric a₀) * v₀ := by
    rw [show 2 * E = moduliMetric a₀ * v₀ ^ 2 by dsimp [E]; ring,
      Real.sqrt_mul (moduliMetric_nonneg a₀), Real.sqrt_sq hv₀.le]
  have h2E_ne : Real.sqrt (2 * E) ≠ 0 := by
    rw [h2E]; exact (mul_pos (Real.sqrt_pos.mpr (moduliMetric_pos a₀)) hv₀).ne'
  rw [moduliCreationGeodesic_apply, moduliGeodesic_apply, ← h2E]
  congr 1; dsimp [T]; field_simp [h2E_ne]; ring

/-- Derivative of `moduliCreationGeodesic E` for any `E > 0` and `t > 0`. -/
theorem hasDerivAt_moduliCreationGeodesic {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    HasDerivAt (moduliCreationGeodesic E)
      (Real.sqrt (2 * E) / Real.sqrt (moduliMetric (moduliCreationGeodesic E t))) t := by
  have hc_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by positivity)
  have hs_pos : 0 < Real.sqrt (2 * E) * t := mul_pos hc_pos ht
  have hs_deriv : HasDerivAt (fun r : ℝ ↦ Real.sqrt (2 * E) * r) (Real.sqrt (2 * E)) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.sqrt (2 * E))
  convert (hasDerivAt_moduliArcLengthInv hs_pos).comp t hs_deriv using 1
  · funext r; rw [moduliCreationGeodesic_apply]; rfl
  · rw [moduliCreationGeodesic_apply, div_eq_mul_inv]; ring

/-- Strict positivity of the creation velocity `a'(t) > 0` for `t > 0`. -/
theorem deriv_moduliCreationGeodesic_pos {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    0 < deriv (moduliCreationGeodesic E) t := by
  rw [(hasDerivAt_moduliCreationGeodesic hE ht).deriv]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (moduliMetric_pos _))

/-- Strict monotonicity of `moduliCreationGeodesic E` on `(0, ∞)`. -/
theorem strictMonoOn_moduliCreationGeodesic {E : ℝ} (hE : 0 < E) :
    StrictMonoOn (moduliCreationGeodesic E) (Ioi 0) := fun _ ht₁ _ ht₂ hlt ↦ by
  have hc_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by positivity)
  rw [moduliCreationGeodesic_apply, moduliCreationGeodesic_apply]
  exact strictMonoOn_moduliArcLengthInv (mul_pos hc_pos ht₁) (mul_pos hc_pos ht₂)
    (mul_lt_mul_of_pos_left hlt hc_pos)

/-- `moduliCreationGeodesic E` is `C^1` on `(0, ∞)` for any `E > 0`. -/
theorem contDiffOn_moduliCreationGeodesic {E : ℝ} (hE : 0 < E) :
    ContDiffOn ℝ 1 (moduliCreationGeodesic E) (Ioi 0) := by
  change ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (moduliCreationGeodesic E) (Ioi 0)
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (isOpen_Ioi.uniqueDiffOn)]
  have hdiff_on : DifferentiableOn ℝ (moduliCreationGeodesic E) (Ioi 0) :=
    fun t ht ↦ (hasDerivAt_moduliCreationGeodesic hE ht).differentiableAt.differentiableWithinAt
  have hcont_on : ContinuousOn (moduliCreationGeodesic E) (Ioi 0) := hdiff_on.continuousOn
  have hderiv_eq : EqOn (iteratedDerivWithin 1 (moduliCreationGeodesic E) (Ioi 0))
      (fun t ↦ Real.sqrt (2 * E) / Real.sqrt (moduliMetric (moduliCreationGeodesic E t)))
      (Ioi 0) := fun t ht ↦ by
    rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_Ioi ht,
      (hasDerivAt_moduliCreationGeodesic hE ht).deriv]
  have hcont_rhs : ContinuousOn
      (fun t ↦ Real.sqrt (2 * E) / Real.sqrt (moduliMetric (moduliCreationGeodesic E t)))
      (Ioi 0) :=
    continuousOn_const.div (continuous_moduliMetric.sqrt.comp_continuousOn hcont_on)
      fun t _ ↦ (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · cases m with
    | zero => simpa [iteratedDerivWithin_zero] using hcont_on
    | succ k =>
      have hk : k = 0 := by have : ((k + 1 : ℕ) : ℕ∞) ≤ 1 := hm; norm_cast at this; omega
      subst hk; exact hcont_rhs.congr hderiv_eq
  · cases m with
    | zero => simpa [iteratedDerivWithin_zero] using hdiff_on
    | succ k => exfalso; have : ((k + 1 : ℕ) : ℕ∞) < 1 := hm; norm_cast at this

/-- Exact energy conservation along `moduliCreationGeodesic E` for all `t > 0`. -/
theorem moduliCreationGeodesic_energy_eq {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    (1 / 2 : ℝ) * moduliMetric (moduliCreationGeodesic E t) *
        deriv (moduliCreationGeodesic E) t ^ 2 = E := by
  have hne : moduliMetric (moduliCreationGeodesic E t) ≠ 0 := moduliMetric_ne_zero _
  rw [(hasDerivAt_moduliCreationGeodesic hE ht).deriv, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * E), Real.sq_sqrt (moduliMetric_nonneg _),
    mul_assoc, mul_comm (moduliMetric (moduliCreationGeodesic E t)), div_mul_cancel₀ _ hne]
  ring

/-- Exact CCM geodesic Euler–Lagrange momentum derivative along `moduliCreationGeodesic E`
(`t > 0`). -/
theorem moduliCreationGeodesic_hasDerivAt_momentum {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ moduliMetric (moduliCreationGeodesic E s) * deriv (moduliCreationGeodesic E) s)
      ((1 / 2 : ℝ) * moduliMetricDeriv (moduliCreationGeodesic E t) *
        deriv (moduliCreationGeodesic E) t ^ 2) t := by
  let c : ℝ := Real.sqrt (2 * E)
  have heq : ∀ s ∈ Ioi (0 : ℝ),
      moduliMetric (moduliCreationGeodesic E s) * deriv (moduliCreationGeodesic E) s =
        c * Real.sqrt (moduliMetric (moduliCreationGeodesic E s)) := fun s hs ↦ by
    rw [(hasDerivAt_moduliCreationGeodesic hE hs).deriv]
    have hne : Real.sqrt (moduliMetric (moduliCreationGeodesic E s)) ≠ 0 :=
      (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
    have hsq : moduliMetric (moduliCreationGeodesic E s) =
        Real.sqrt (moduliMetric (moduliCreationGeodesic E s)) ^ 2 :=
      (Real.sq_sqrt (moduliMetric_nonneg _)).symm
    dsimp [c]
    calc moduliMetric (moduliCreationGeodesic E s) *
          (Real.sqrt (2 * E) / Real.sqrt (moduliMetric (moduliCreationGeodesic E s)))
        = Real.sqrt (2 * E) *
            (moduliMetric (moduliCreationGeodesic E s) /
              Real.sqrt (moduliMetric (moduliCreationGeodesic E s))) := by ring
      _ = Real.sqrt (2 * E) * Real.sqrt (moduliMetric (moduliCreationGeodesic E s)) := by
          conv_lhs => rhs; lhs; rw [hsq]
          rw [sq, mul_div_cancel_right₀ _ hne]
  have hcomp_g : HasDerivAt (fun s : ℝ ↦ moduliMetric (moduliCreationGeodesic E s))
      (moduliMetricDeriv (moduliCreationGeodesic E t) * deriv (moduliCreationGeodesic E) t) t := by
    have hd := hasDerivAt_moduliCreationGeodesic hE ht
    rw [← hd.deriv] at hd
    exact (hasDerivAt_moduliMetric (moduliCreationGeodesic E t)).comp t hd
  have hcongr := ((hcomp_g.sqrt (moduliMetric_ne_zero _)).const_mul c).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) heq)
  rw [(hasDerivAt_moduliCreationGeodesic hE ht).deriv] at hcongr ⊢
  have hne : Real.sqrt (moduliMetric (moduliCreationGeodesic E t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (moduliMetric_pos _)).ne'
  convert hcongr using 1; dsimp [c]; field_simp [hne]

/-- `moduliCreationGeodesic E` solves the 1D CCM Euler–Lagrange equation
`TauCeti.eulerLagrange1D moduliCCMLagrangian (moduliCreationGeodesic E) t = 0` for all `t > 0`. -/
theorem eulerLagrange1D_moduliCreationGeodesic_eq_zero {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    TauCeti.eulerLagrange1D moduliCCMLagrangian (moduliCreationGeodesic E) t = 0 := by
  have hmom : TauCeti.lagrangianMomentum moduliCCMLagrangian (moduliCreationGeodesic E) =
      fun s ↦ moduliMetric (moduliCreationGeodesic E s) * deriv (moduliCreationGeodesic E) s := by
    funext s; rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_moduliCCMLagrangian]
  have hpos : TauCeti.lagrangianPosDeriv moduliCCMLagrangian
      (deriv (moduliCreationGeodesic E) t) (moduliCreationGeodesic E t) t =
      (1 / 2 : ℝ) * moduliMetricDeriv (moduliCreationGeodesic E t) *
        deriv (moduliCreationGeodesic E) t ^ 2 :=
    lagrangianPosDeriv_moduliCCMLagrangian _ _ _
  rw [TauCeti.eulerLagrange1D_def, hmom,
    (moduliCreationGeodesic_hasDerivAt_momentum hE ht).deriv, hpos, sub_self]

/-- Boundary emergence: `moduliCreationGeodesic E t → -∞` as `t → 0⁺`. -/
theorem tendsto_moduliCreationGeodesic_nhdsGT_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (moduliCreationGeodesic E) (𝓝[>] 0) atBot := by
  have hc_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by positivity)
  have hs_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * E) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    have hcont : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * E) * t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.const_mul (Real.sqrt (2 * E))).tendsto 0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ ht ↦ mul_pos hc_pos ht)
  simpa only [Function.comp_def, moduliCreationGeodesic_def] using
    tendsto_moduliArcLengthInv_nhdsGT_zero.comp hs_lim

/-- Boundary emergence in `L²`: `l2DistanceSq (phiAKK · (a t)) (2π) → 0` as `t → 0⁺`. -/
theorem tendsto_l2DistanceSq_phiAKK_moduliCreationGeodesic_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun t : ℝ ↦
        l2DistanceSq (fun x ↦ phiAKK x (moduliCreationGeodesic E t)) (fun _ ↦ 2 * Real.pi))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_l2DistanceSq_phiAKK_two_pi_atBot.comp (tendsto_moduliCreationGeodesic_nhdsGT_zero hE)

/-- Unbounded separation as `t → +∞`: `moduliCreationGeodesic E t → +∞`. -/
theorem tendsto_moduliCreationGeodesic_atTop {E : ℝ} (hE : 0 < E) :
    Tendsto (moduliCreationGeodesic E) atTop atTop := by
  rw [tendsto_atTop]; intro M
  have hc_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [eventually_gt_atTop (moduliArcLength M / Real.sqrt (2 * E))] with t ht
  have hs_lt : moduliArcLength M < Real.sqrt (2 * E) * t :=
    (div_lt_iff₀ hc_pos).mp ht |>.trans_eq (mul_comm _ _)
  have hle := (strictMonoOn_moduliArcLengthInv (moduliArcLength_pos M)
    ((moduliArcLength_pos M).trans hs_lt) hs_lt).le
  rwa [moduliArcLengthInv_moduliArcLength, ← moduliCreationGeodesic_apply] at hle

/-- Exact finite-time creation geodesic theorem (lines 254, 331): for any target modulus `a₀ : ℝ`
and target outward speed `v₀ > 0` with conserved energy `E = (1 / 2) * g(a₀) * v₀^2 > 0`, there
exist a finite arrival time `T = S(a₀) / √(2 E) > 0` and a `C^1` strictly increasing trajectory `a`
on `(0, ∞)` emerging from the boundary `a = -∞` at `t = 0` (`L²` distance to `2π` tending to `0`),
solving `TauCeti.eulerLagrange1D moduliCCMLagrangian` on `(0, ∞)` with conserved energy `E`,
passing through `(a₀, +v₀)` at `t = T`, expanding to `+∞` as `t → +∞`, and coinciding identically
with the time-reflected collapse geodesic `t ↦ moduliGeodesic a₀ v₀ (T - t)`. -/
theorem exists_finiteTime_creation_geodesic (a₀ v₀ : ℝ) (hv₀ : 0 < v₀) :
    let E : ℝ := (1 / 2 : ℝ) * moduliMetric a₀ * v₀ ^ 2
    ∃ T > 0, ∃ a : ℝ → ℝ,
      T = moduliArcLength a₀ / Real.sqrt (2 * E) ∧
      ContDiffOn ℝ 1 a (Ioi 0) ∧
      StrictMonoOn a (Ioi 0) ∧
      Tendsto a (𝓝[>] 0) atBot ∧
      Tendsto (fun t ↦ l2DistanceSq (fun x ↦ phiAKK x (a t)) (fun _ ↦ 2 * Real.pi))
        (𝓝[>] 0) (𝓝 0) ∧
      a T = a₀ ∧
      HasDerivAt a v₀ T ∧
      (∀ t ∈ Ioi 0, 0 < deriv a t ∧
        (1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2 = E) ∧
      (∀ t ∈ Ioi 0,
        HasDerivAt (fun s ↦ moduliMetric (a s) * deriv a s)
          ((1 / 2 : ℝ) * moduliMetricDeriv (a t) * deriv a t ^ 2) t ∧
        TauCeti.eulerLagrange1D moduliCCMLagrangian a t = 0) ∧
      Tendsto a atTop atTop ∧
      (∀ t : ℝ, a t = moduliGeodesic a₀ v₀ (T - t)) := by
  intro E
  have hE : 0 < E := by dsimp [E]; positivity [moduliMetric_pos a₀]
  have h2E : Real.sqrt (2 * E) = Real.sqrt (moduliMetric a₀) * v₀ := by
    rw [show 2 * E = moduliMetric a₀ * v₀ ^ 2 by dsimp [E]; ring,
      Real.sqrt_mul (moduliMetric_nonneg a₀), Real.sqrt_sq hv₀.le]
  let T : ℝ := moduliArcLength a₀ / Real.sqrt (2 * E)
  have hT_pos : 0 < T := div_pos (moduliArcLength_pos a₀) (Real.sqrt_pos.mpr (by positivity))
  have haT : moduliCreationGeodesic E T = a₀ := by
    rw [moduliCreationGeodesic_apply, show Real.sqrt (2 * E) * T = moduliArcLength a₀ by
      dsimp [T]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * E)).ne'],
      moduliArcLengthInv_moduliArcLength]
  have hdaT : HasDerivAt (moduliCreationGeodesic E) v₀ T := by
    have h := hasDerivAt_moduliCreationGeodesic hE hT_pos
    rw [haT, h2E] at h
    have hne : Real.sqrt (moduliMetric a₀) ≠ 0 := (Real.sqrt_pos.mpr (moduliMetric_pos a₀)).ne'
    convert h using 1
    rw [mul_div_cancel_left₀ _ hne]
  refine ⟨T, hT_pos, moduliCreationGeodesic E, rfl, contDiffOn_moduliCreationGeodesic hE,
    strictMonoOn_moduliCreationGeodesic hE, tendsto_moduliCreationGeodesic_nhdsGT_zero hE,
    tendsto_l2DistanceSq_phiAKK_moduliCreationGeodesic_zero hE, haT, hdaT,
    fun t ht ↦ ⟨deriv_moduliCreationGeodesic_pos hE ht, moduliCreationGeodesic_energy_eq hE ht⟩,
    fun t ht ↦ ⟨moduliCreationGeodesic_hasDerivAt_momentum hE ht,
      eulerLagrange1D_moduliCreationGeodesic_eq_zero hE ht⟩,
    tendsto_moduliCreationGeodesic_atTop hE,
    fun t ↦ moduliCreationGeodesic_eq_moduliGeodesic_timeReflect hv₀ t⟩

/-! ### Part 4: Asymptotic Coordinate Flattening `a = -b^{-2}` (Eq. (20) & Line 235) -/

/-- Flattening coordinate map `a(b) = -b^(-2)` near the boundary `a = -∞` (line 235). -/
noncomputable def flatteningCoord (b : ℝ) : ℝ := -(b ^ (-2 : ℤ))

theorem flatteningCoord_def : flatteningCoord = fun b : ℝ ↦ -(b ^ (-2 : ℤ)) := by rfl

@[simp]
theorem flatteningCoord_apply (b : ℝ) : flatteningCoord b = -(b ^ (-2 : ℤ)) := by rfl

/-- Derivative of `flatteningCoord`: `a'(b) = 2 * b^(-3)` for `b ≠ 0`. -/
theorem hasDerivAt_flatteningCoord {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt flatteningCoord (2 * b ^ (-3 : ℤ)) b := by
  rw [flatteningCoord_def]
  convert (hasDerivAt_zpow (-2 : ℤ) b (Or.inl hb)).fun_neg using 1; norm_num

/-- Repaired Eq. (20) kinetic energy transformation under `a = -b^(-2)` (`b ≠ 0`):
`(4 / 3) * (a')^2 / (-a)^3 = (16 / 3) * (b')^2`. -/
theorem repairedAsympKinetic_flatteningCoord {b : ℝ → ℝ} {t : ℝ}
    (hb_diff : DifferentiableAt ℝ b t) (hb_ne : b t ≠ 0) :
    (4 / 3 : ℝ) * deriv (fun s ↦ flatteningCoord (b s)) t ^ 2 / (-flatteningCoord (b t)) ^ 3 =
      (16 / 3 : ℝ) * deriv b t ^ 2 := by
  have ha := (hasDerivAt_flatteningCoord hb_ne).comp t hb_diff.hasDerivAt
  change HasDerivAt (fun s ↦ flatteningCoord (b s)) (2 * b t ^ (-3 : ℤ) * deriv b t) t at ha
  rw [ha.deriv, flatteningCoord_apply, neg_neg,
    show b t ^ (-2 : ℤ) = (b t ^ 2)⁻¹ from by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast],
    show b t ^ (-3 : ℤ) = (b t ^ 3)⁻¹ from by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  field_simp [hb_ne]; ring

/-- Flat asymptotic CCM Lagrangian `L_flat(db, b, t) = (16 / 3) * db ^ 2` obtained under
`a = -b^(-2)`. -/
noncomputable def flatAsympLagrangian (p : ℝ × ℝ × ℝ) : ℝ := (16 / 3 : ℝ) * p.1 ^ 2

theorem flatAsympLagrangian_def :
    flatAsympLagrangian = fun p : ℝ × ℝ × ℝ ↦ (16 / 3 : ℝ) * p.1 ^ 2 := by rfl

@[simp]
theorem flatAsympLagrangian_apply (db b t : ℝ) :
    flatAsympLagrangian (db, b, t) = (16 / 3 : ℝ) * db ^ 2 := by rfl

/-- Affine trajectories `b(t) = v_b * t + b₀` solve the flat asymptotic Euler–Lagrange equation
`TauCeti.eulerLagrange1D flatAsympLagrangian b t = 0`. -/
theorem eulerLagrange1D_flatAsympLagrangian_linear (v_b b₀ t : ℝ) :
    TauCeti.eulerLagrange1D flatAsympLagrangian (fun s ↦ v_b * s + b₀) t = 0 := by
  have hm : TauCeti.lagrangianMomentum flatAsympLagrangian (fun s ↦ v_b * s + b₀) =
      fun _ ↦ (32 / 3 : ℝ) * v_b := by
    funext s
    have hd_b : deriv (fun r : ℝ ↦ v_b * r + b₀) s = v_b := HasDerivAt.deriv (by
      simpa using ((hasDerivAt_id' s).const_mul v_b).fun_add (hasDerivAt_const s b₀))
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def, hd_b]
    have hpow : HasDerivAt (fun w : ℝ ↦ (16 / 3 : ℝ) * w ^ 2)
        ((16 / 3 : ℝ) * (2 * v_b)) v_b := by
      simpa using (hasDerivAt_pow 2 v_b).const_mul (16 / 3 : ℝ)
    have hvel : HasDerivAt (fun w : ℝ ↦ flatAsympLagrangian (w, v_b * s + b₀, s))
        ((32 / 3 : ℝ) * v_b) v_b := by
      convert hpow using 1
      · funext w; rw [flatAsympLagrangian_apply]
      · ring
    exact hvel.deriv
  have hpos : TauCeti.lagrangianPosDeriv flatAsympLagrangian
      (deriv (fun s ↦ v_b * s + b₀) t) (v_b * t + b₀) t = 0 := by
    rw [TauCeti.lagrangianPosDeriv_def]; simp [flatAsympLagrangian_apply]
  rw [TauCeti.eulerLagrange1D_def, hm, deriv_const', hpos, sub_zero]

/-- Finite-time boundary collapse for the flattened asymptotic solution
`a(t) = -(v_b * t + b₀)^(-2)` (`b₀ > 0`, `v_b < 0`): `a(t) → -∞` as `t → (-b₀ / v_b)⁻`, and the
exact CCM kinetic energy `(1 / 2) g(a(t)) (a'(t))^2` approaches `(16 / 3) * v_b^2`. -/
theorem flatteningCoord_linear_collapse {b₀ v_b : ℝ} (hb₀ : 0 < b₀) (hv : v_b < 0) :
    let T_b : ℝ := -b₀ / v_b
    let b : ℝ → ℝ := fun t ↦ v_b * t + b₀
    let a : ℝ → ℝ := fun t ↦ flatteningCoord (b t)
    0 < T_b ∧ a 0 = -(b₀ ^ (-2 : ℤ)) ∧
      (∀ t < T_b, 0 < b t ∧ (4 / 3 : ℝ) * deriv a t ^ 2 / (-a t) ^ 3 = (16 / 3 : ℝ) * v_b ^ 2) ∧
      Tendsto a (𝓝[<] T_b) atBot ∧
      Tendsto (fun t : ℝ ↦ ((1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2) /
        ((16 / 3 : ℝ) * v_b ^ 2)) (𝓝[<] T_b) (𝓝 1) := by
  intro T_b b a
  have hTb_pos : 0 < T_b := div_pos_of_neg_of_neg (neg_lt_zero.mpr hb₀) hv
  have ha0 : a 0 = -(b₀ ^ (-2 : ℤ)) := by dsimp [a, b]; simp [flatteningCoord_apply]
  have hbd : ∀ t < T_b, 0 < b t := fun t ht ↦ by
    have hmul := mul_lt_mul_of_neg_left ht hv
    have hvT : v_b * T_b = -b₀ := by dsimp [T_b]; field_simp [hv.ne]
    dsimp [b]; linarith
  have hb_deriv : ∀ t : ℝ, HasDerivAt b v_b t := fun t ↦ by
    simpa [b] using ((hasDerivAt_id' t).const_mul v_b).fun_add (hasDerivAt_const t b₀)
  have hkin : ∀ t < T_b, 0 < b t ∧
      (4 / 3 : ℝ) * deriv a t ^ 2 / (-a t) ^ 3 = (16 / 3 : ℝ) * v_b ^ 2 := fun t ht ↦
    ⟨hbd t ht, by simpa only [(hb_deriv t).deriv] using
      repairedAsympKinetic_flatteningCoord (hb_deriv t).differentiableAt (hbd t ht).ne'⟩
  have hb_lim : Tendsto b (𝓝[<] T_b) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have hcont : Tendsto b (𝓝 T_b) (𝓝 (v_b * T_b + b₀)) :=
        (continuous_const.mul continuous_id |>.add continuous_const).continuousAt.tendsto
      rw [show v_b * T_b + b₀ = 0 by dsimp [T_b]; field_simp [hv.ne]; ring] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hbd t ht)
  have ha_lim : Tendsto a (𝓝[<] T_b) atBot := by
    have hsq0 : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun _ hu ↦ pow_pos hu 2)
      have hpow : Continuous fun u : ℝ ↦ u ^ 2 := continuous_pow 2
      simpa using (hpow.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [show a = fun t ↦ -((b t ^ 2)⁻¹) from funext fun t ↦ by
      dsimp [a]; rw [flatteningCoord_apply,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
    exact tendsto_neg_atTop_atBot.comp ((tendsto_inv_nhdsGT_zero.comp hsq0).comp hb_lim)
  have hratio_lim : Tendsto (fun t : ℝ ↦
      ((1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2) / ((16 / 3 : ℝ) * v_b ^ 2))
      (𝓝[<] T_b) (𝓝 1) := by
    have hcomp := (tendsto_ccmKinetic_div_repaired_atBot (da := 1) one_ne_zero).comp ha_lim
    refine hcomp.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_))
    have hbt := hbd t ht
    have hpos_a : 0 < -a t := by
      dsimp [a]; rw [flatteningCoord_apply, neg_neg,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; positivity
    have hne_a : (-a t) ^ 3 ≠ 0 := pow_ne_zero 3 hpos_a.ne'
    have hda_sq : deriv a t ^ 2 = 4 * v_b ^ 2 * (-a t) ^ 3 := by
      have hv_sq := (hkin t ht).2; rw [div_eq_iff hne_a] at hv_sq; linarith
    dsimp only [Function.comp_apply]; rw [hda_sq]; field_simp [hv.ne, hne_a]; ring
  exact ⟨hTb_pos, ha0, hkin, ha_lim, hratio_lim⟩

/-- Finite-time boundary emergence for the flattened asymptotic solution
`a(t) = -(v_b * t + b₀)^(-2)` (`v_b > 0`): starting from `a = -∞` at `t₀ = -b₀ / v_b` (`t₀ = 0`
when `b₀ = 0`), `a'(t) > 0` for all `t > t₀`, `a(t) → -∞` as `t → t₀⁺`, and the exact CCM
kinetic energy approaches `(16 / 3) * v_b^2`. -/
theorem flatteningCoord_linear_creation (b₀ : ℝ) {v_b : ℝ} (hv : 0 < v_b) :
    let t₀ : ℝ := -b₀ / v_b
    let b : ℝ → ℝ := fun t ↦ v_b * t + b₀
    let a : ℝ → ℝ := fun t ↦ flatteningCoord (b t)
    (∀ t > t₀, 0 < b t ∧ 0 < deriv a t ∧
      (4 / 3 : ℝ) * deriv a t ^ 2 / (-a t) ^ 3 = (16 / 3 : ℝ) * v_b ^ 2) ∧
      Tendsto a (𝓝[>] t₀) atBot ∧
      Tendsto (fun t : ℝ ↦ ((1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2) /
        ((16 / 3 : ℝ) * v_b ^ 2)) (𝓝[>] t₀) (𝓝 1) := by
  intro t₀ b a
  have hbd : ∀ t > t₀, 0 < b t := fun t ht ↦ by
    have hmul := mul_lt_mul_of_pos_left ht hv
    have hvT : v_b * t₀ = -b₀ := by dsimp [t₀]; field_simp [hv.ne']
    dsimp [b]; linarith
  have hb_deriv : ∀ t : ℝ, HasDerivAt b v_b t := fun t ↦ by
    simpa [b] using ((hasDerivAt_id' t).const_mul v_b).fun_add (hasDerivAt_const t b₀)
  have ha_deriv : ∀ t > t₀, HasDerivAt a (2 * b t ^ (-3 : ℤ) * v_b) t := fun t ht ↦ by
    simpa only [Function.comp_def] using
      (hasDerivAt_flatteningCoord (hbd t ht).ne').comp t (hb_deriv t)
  have hkin : ∀ t > t₀, 0 < b t ∧ 0 < deriv a t ∧
      (4 / 3 : ℝ) * deriv a t ^ 2 / (-a t) ^ 3 = (16 / 3 : ℝ) * v_b ^ 2 := fun t ht ↦ by
    refine ⟨hbd t ht, ?_, ?_⟩
    · rw [(ha_deriv t ht).deriv]; exact mul_pos (mul_pos (by norm_num) (zpow_pos (hbd t ht) _)) hv
    · simpa only [(hb_deriv t).deriv] using
        repairedAsympKinetic_flatteningCoord (hb_deriv t).differentiableAt (hbd t ht).ne'
  have hb_lim : Tendsto b (𝓝[>] t₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have hcont : Tendsto b (𝓝 t₀) (𝓝 (v_b * t₀ + b₀)) :=
        (continuous_const.mul continuous_id |>.add continuous_const).continuousAt.tendsto
      rw [show v_b * t₀ + b₀ = 0 by dsimp [t₀]; field_simp [hv.ne']; ring] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hbd t ht)
  have ha_lim : Tendsto a (𝓝[>] t₀) atBot := by
    have hsq0 : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun _ hu ↦ pow_pos hu 2)
      have hpow : Continuous fun u : ℝ ↦ u ^ 2 := continuous_pow 2
      simpa using (hpow.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [show a = fun t ↦ -((b t ^ 2)⁻¹) from funext fun t ↦ by
      dsimp [a]; rw [flatteningCoord_apply,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
    exact tendsto_neg_atTop_atBot.comp ((tendsto_inv_nhdsGT_zero.comp hsq0).comp hb_lim)
  have hratio_lim : Tendsto (fun t : ℝ ↦
      ((1 / 2 : ℝ) * moduliMetric (a t) * deriv a t ^ 2) / ((16 / 3 : ℝ) * v_b ^ 2))
      (𝓝[>] t₀) (𝓝 1) := by
    have hcomp := (tendsto_ccmKinetic_div_repaired_atBot (da := 1) one_ne_zero).comp ha_lim
    refine hcomp.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_))
    have hbt := hbd t ht
    have hpos_a : 0 < -a t := by
      dsimp [a]; rw [flatteningCoord_apply, neg_neg,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; positivity
    have hne_a : (-a t) ^ 3 ≠ 0 := pow_ne_zero 3 hpos_a.ne'
    have hda_sq : deriv a t ^ 2 = 4 * v_b ^ 2 * (-a t) ^ 3 := by
      have hv_sq := (hkin t ht).2.2; rw [div_eq_iff hne_a] at hv_sq; linarith
    dsimp only [Function.comp_apply]; rw [hda_sq]; field_simp [hv.ne', hne_a]; ring
  exact ⟨hkin, ha_lim, hratio_lim⟩

/-! ### Part 5: Initial Conditions for Collision (Eq. (21)) and Creation (Line 254) -/

/-- Initial field velocity profile at `t = 0` for antikink-kink collision (Eq. (21)):
`∂_t φ(x, 0) = 2 * v / (1 + (log (cosh x) - a₀)^2)`. -/
noncomputable def initialVelProfile (a₀ v x : ℝ) : ℝ :=
  2 * v / (1 + (Real.log (Real.cosh x) - a₀) ^ 2)

theorem initialVelProfile_def :
    initialVelProfile = fun a₀ v x ↦ 2 * v / (1 + (Real.log (Real.cosh x) - a₀) ^ 2) := by rfl

@[simp]
theorem initialVelProfile_apply (a₀ v x : ℝ) :
    initialVelProfile a₀ v x = 2 * v / (1 + (Real.log (Real.cosh x) - a₀) ^ 2) := by rfl

/-- Tangent-space identification: `initialVelProfile a₀ v x = (-v) * ∂_a Φ_AKK(x; a₀)`. -/
theorem initialVelProfile_eq_neg_mul_deriv (a₀ v x : ℝ) :
    initialVelProfile a₀ v x = (-v) * deriv (fun b ↦ phiAKK x b) a₀ := by
  rw [initialVelProfile_apply, (hasDerivAt_phiAKK_a x a₀).deriv]; ring

/-- Chain-rule matching: any collective-coordinate curve `a(t)` with `a 0 = a₀` and `a'(0) = -v`
reproduces the exact initial conditions (Eq. (21)). -/
theorem hasDerivAt_phiAKK_comp_initial {a : ℝ → ℝ} {a₀ v : ℝ} (ha0 : a 0 = a₀)
    (hd : HasDerivAt a (-v) 0) (x : ℝ) :
    HasDerivAt (fun t ↦ phiAKK x (a t)) (initialVelProfile a₀ v x) 0 := by
  have hcomp := (hasDerivAt_phiAKK_a x (a 0)).comp 0 hd
  rw [ha0] at hcomp
  simpa [Function.comp_def, initialVelProfile_apply, mul_comm, div_eq_mul_inv] using
    hcomp.congr_deriv (by ring)

/-- Exact initial-data matching for the CCM geodesic `moduliGeodesic a₀ v₀` at `t = 0` (`v₀ > 0`).
-/
theorem hasDerivAt_phiAKK_comp_moduliGeodesic_zero {a₀ v₀ : ℝ} (hv₀ : 0 < v₀) (x : ℝ) :
    phiAKK x (moduliGeodesic a₀ v₀ 0) = phiAKK x a₀ ∧
      HasDerivAt (fun t ↦ phiAKK x (moduliGeodesic a₀ v₀ t)) (initialVelProfile a₀ v₀ x) 0 :=
  ⟨by rw [moduliGeodesic_zero], hasDerivAt_phiAKK_comp_initial (moduliGeodesic_zero a₀ v₀)
    (hasDerivAt_moduliGeodesic_zero hv₀) x⟩

/-- Integrability of `x ↦ (initialVelProfile a₀ v x)^2`. -/
theorem integrable_initialVelProfile_sq (a₀ v : ℝ) :
    Integrable (fun x : ℝ ↦ initialVelProfile a₀ v x ^ 2) := by
  have heq : (fun x : ℝ ↦ initialVelProfile a₀ v x ^ 2) =
      fun x ↦ v ^ 2 * moduliMetricIntegrand a₀ x := by
    funext x; rw [initialVelProfile_apply, moduliMetricIntegrand_apply, div_pow, mul_pow]; ring
  rw [heq]; exact (integrable_moduliMetricIntegrand a₀).const_mul (v ^ 2)

/-- The initial velocity profile belongs to `L²(ℝ)`. -/
theorem memLp_initialVelProfile (a₀ v : ℝ) :
    MemLp (initialVelProfile a₀ v) 2 volume := by
  have hcont : Continuous (initialVelProfile a₀ v) := by
    rw [initialVelProfile_def]
    have hlog : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) - a₀ :=
      (Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne').sub continuous_const
    exact continuous_const.div (continuous_const.add (hlog.pow 2)) fun x ↦ by positivity
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  exact integrable_initialVelProfile_sq a₀ v

/-- Exact kinetic energy matching for Eq. (21):
`(1 / 2) ∫ (φ_t0(x))^2 dx = (1 / 2) * moduliMetric a₀ * v^2`. -/
theorem kineticEnergy_initialVelProfile (a₀ v : ℝ) :
    (1 / 2 : ℝ) * ∫ x : ℝ, initialVelProfile a₀ v x ^ 2 =
      (1 / 2 : ℝ) * moduliMetric a₀ * v ^ 2 := by
  have heq : (fun x : ℝ ↦ initialVelProfile a₀ v x ^ 2) =
      fun x ↦ v ^ 2 * moduliMetricIntegrand a₀ x := by
    funext x; rw [initialVelProfile_apply, moduliMetricIntegrand_apply, div_pow, mul_pow]; ring
  rw [heq, integral_const_mul, ← moduliMetric_apply]; ring

/-- Creation initial velocity perturbation from the vacuum `φ(x, 0) = 2π` (line 254):
`∂_t φ(x, 0) = Φ_AKK(x; a) - 2π`. -/
noncomputable def creationInitialVel (a x : ℝ) : ℝ :=
  phiAKK x a - 2 * Real.pi

theorem creationInitialVel_def :
    creationInitialVel = fun a x ↦ phiAKK x a - 2 * Real.pi := by rfl

@[simp]
theorem creationInitialVel_apply (a x : ℝ) :
    creationInitialVel a x = phiAKK x a - 2 * Real.pi := by rfl

/-- Evenness of `creationInitialVel a`. -/
theorem creationInitialVel_neg (a x : ℝ) :
    creationInitialVel a (-x) = creationInitialVel a x := by
  rw [creationInitialVel_apply, creationInitialVel_apply, phiAKK_neg_left]

/-- Exact BPS-impurity energy density of the creation initial configuration
`(φ(x, 0) = 2π, ∂_t φ(x, 0) = Φ_AKK(x; a) - 2π)` (line 254). -/
theorem creationInitialVel_energyDensity (a x : ℝ) :
    impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a x) 0 (2 * Real.pi) x =
      (1 / 2 : ℝ) * (phiAKK x a - 2 * Real.pi) ^ 2 := by
  have hW : prepotentialSG2 (2 * Real.pi) = 0 := by
    rw [prepotentialSG2_apply, Real.cos_two_pi, sub_self]
  rw [impurityEnergyDensity_apply, creationInitialVel_apply, hW]; ring

/-- Strict positivity of the creation initial energy density everywhere on `ℝ`. -/
theorem creationInitialVel_energyDensity_pos (a x : ℝ) :
    0 < impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a x) 0
      (2 * Real.pi) x := by
  rw [creationInitialVel_energyDensity]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr (phiAKK_lt_two_pi x a).ne))

/-- Evenness of the creation initial energy density around `x = 0`. -/
theorem creationInitialVel_energyDensity_even (a x : ℝ) :
    impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a (-x)) 0 (2 * Real.pi)
        (-x) =
      impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a x) 0
        (2 * Real.pi) x := by
  simp only [creationInitialVel_energyDensity, phiAKK_neg_left]

/-- The creation initial energy density is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_creationInitialVel_energyDensity_Iic (a : ℝ) :
    StrictMonoOn (fun x ↦ impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel a x) 0 (2 * Real.pi) x) (Iic 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [creationInitialVel_energyDensity, creationInitialVel_energyDensity]
  have hanti : phiAKK y a < phiAKK x a := strictAntiOn_phiAKK_Iic a hx hy hxy
  have h1 : 0 < 2 * Real.pi - phiAKK x a := sub_pos.mpr (phiAKK_lt_two_pi x a)
  have h2 : 2 * Real.pi - phiAKK x a < 2 * Real.pi - phiAKK y a := by linarith
  have hsq1 : (phiAKK x a - 2 * Real.pi) ^ 2 = (2 * Real.pi - phiAKK x a) ^ 2 := by ring
  have hsq2 : (phiAKK y a - 2 * Real.pi) ^ 2 = (2 * Real.pi - phiAKK y a) ^ 2 := by ring
  rw [hsq1, hsq2]
  nlinarith

/-- The creation initial energy density is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_creationInitialVel_energyDensity_Ici (a : ℝ) :
    StrictAntiOn (fun x ↦ impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel a x) 0 (2 * Real.pi) x) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [← creationInitialVel_energyDensity_even a x, ← creationInitialVel_energyDensity_even a y]
  exact strictMonoOn_creationInitialVel_energyDensity_Iic a (neg_nonpos.mpr hy)
    (neg_nonpos.mpr hx) (neg_lt_neg hxy)

/-- Unique strict global maximum at the origin `x = 0`: the creation initial energy density forms
a localized lump centered at `x = 0` (line 254). -/
theorem creationInitialVel_energyDensity_lt_zero (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a x) 0 (2 * Real.pi) x <
      impurityEnergyDensity Real.tanh prepotentialSG2 (creationInitialVel a 0) 0
        (2 * Real.pi) 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact strictMonoOn_creationInitialVel_energyDensity_Iic a hlt.le (le_refl 0) hlt
  · exact strictAntiOn_creationInitialVel_energyDensity_Ici a (le_refl 0) hgt.le hgt

/-- Spatial decay of the creation initial energy density to `0` as `x → ±∞`. -/
theorem tendsto_creationInitialVel_energyDensity_atTop (a : ℝ) :
    Tendsto (fun x ↦ impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel a x) 0 (2 * Real.pi) x) atTop (𝓝 0) := by
  simp_rw [creationInitialVel_energyDensity]
  simpa using (((tendsto_phiAKK_atTop a).sub (tendsto_const_nhds (x := 2 * Real.pi))).pow
    2).const_mul (1 / 2 : ℝ)

theorem tendsto_creationInitialVel_energyDensity_atBot (a : ℝ) :
    Tendsto (fun x ↦ impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel a x) 0 (2 * Real.pi) x) atBot (𝓝 0) :=
  ((tendsto_creationInitialVel_energyDensity_atTop a).comp tendsto_neg_atBot_atTop).congr
    fun x ↦ creationInitialVel_energyDensity_even a x

/-- `L²(ℝ)` membership of the creation initial velocity `creationInitialVel a`. -/
theorem memLp_creationInitialVel (a : ℝ) : MemLp (creationInitialVel a) 2 volume := by
  simpa only [creationInitialVel_def] using memLp_phiAKK_sub_two_pi a

/-- Integrability of the creation initial energy density. -/
theorem integrable_creationInitialVel_energyDensity (a : ℝ) :
    Integrable (fun x ↦ impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel a x) 0 (2 * Real.pi) x) := by
  simp_rw [creationInitialVel_energyDensity]
  exact (integrable_phiAKK_sub_two_pi_sq a).const_mul (1 / 2 : ℝ)

/-- Exact total energy of the creation initial configuration equals
`(1 / 2) * l2DistanceSq (phiAKK · a) (2π)` and is strictly positive (line 254). -/
theorem creationInitialVel_totalEnergy (a : ℝ) :
    impurityEnergy Real.tanh prepotentialSG2 (creationInitialVel a)
        (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) =
      (1 / 2 : ℝ) * l2DistanceSq (fun x ↦ phiAKK x a) (fun _ ↦ 2 * Real.pi) ∧
    0 < impurityEnergy Real.tanh prepotentialSG2 (creationInitialVel a)
        (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) := by
  have heq : impurityEnergy Real.tanh prepotentialSG2 (creationInitialVel a)
      (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) =
      (1 / 2 : ℝ) * l2DistanceSq (fun x ↦ phiAKK x a) (fun _ ↦ 2 * Real.pi) := by
    rw [impurityEnergy_apply, l2DistanceSq_apply, ← integral_const_mul]
    congr 1; funext x; exact creationInitialVel_energyDensity a x
  exact ⟨heq, heq ▸ mul_pos (by norm_num) (l2DistanceSq_phiAKK_pos a)⟩

/-- Exact instantiation of the line-254 creation initial configuration at `a = -40`
(`φ(x, 0) = 2π`, `∂_t φ(x, 0) = Φ_AKK(x; -40) - 2π`). -/
theorem creationInitialVel_negForty_energy_lump :
    (∀ x : ℝ, impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel (-40) x) 0 (2 * Real.pi) x =
      (1 / 2 : ℝ) * (phiAKK x (-40) - 2 * Real.pi) ^ 2) ∧
    (∀ x : ℝ, 0 < impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel (-40) x) 0 (2 * Real.pi) x) ∧
    (∀ x : ℝ, impurityEnergyDensity Real.tanh prepotentialSG2
      (creationInitialVel (-40) (-x)) 0 (2 * Real.pi) (-x) =
      impurityEnergyDensity Real.tanh prepotentialSG2
        (creationInitialVel (-40) x) 0 (2 * Real.pi) x) ∧
    (∀ {x : ℝ}, x ≠ 0 →
      impurityEnergyDensity Real.tanh prepotentialSG2
        (creationInitialVel (-40) x) 0 (2 * Real.pi) x <
      impurityEnergyDensity Real.tanh prepotentialSG2
        (creationInitialVel (-40) 0) 0 (2 * Real.pi) 0) ∧
    MemLp (creationInitialVel (-40)) 2 volume ∧
    0 < impurityEnergy Real.tanh prepotentialSG2 (creationInitialVel (-40))
      (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) ∧
    impurityEnergy Real.tanh prepotentialSG2 (creationInitialVel (-40))
      (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) =
      (1 / 2 : ℝ) * l2DistanceSq (fun x ↦ phiAKK x (-40)) (fun _ ↦ 2 * Real.pi) :=
  ⟨creationInitialVel_energyDensity (-40), creationInitialVel_energyDensity_pos (-40),
    creationInitialVel_energyDensity_even (-40),
    fun hx ↦ creationInitialVel_energyDensity_lt_zero (-40) hx,
    memLp_creationInitialVel (-40), (creationInitialVel_totalEnergy (-40)).2,
    (creationInitialVel_totalEnergy (-40)).1⟩

end Papers.arxiv_2210_09068
