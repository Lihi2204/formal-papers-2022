module

public import Papers.arxiv_2205_12200.LinearSemigroup
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Boundary Observability and Exponential Decay of the Linear Kawahara Semigroup

This module formalizes the boundary observability and exponential stabilization theory for the
linear Kawahara contraction semigroup `S(t)` on `L²(I)` (`I = (0, 1)`, `|α| < 1`) under standard
Lean axioms.

## Main definitions and results

* `kawaharaEnergy`: linear `L²(I)` energy `E(t) = (1 / 2) ‖S(t) u₀‖²`.
* `weighted_energy_identity`: exact time-weighted dissipation identity on `(0, T)`.
* `proposition_A_1_weak_observability` & `proposition_A_1_weak_observability_of_domain`: weak
  observability inequality bounding `(1 / 2) ‖u₀‖²` by the space-time `L²` norm and left-endpoint
  second-derivative trace `u_{xx}(0, ·)`.
* `nullTraceSubmodule` & `nullTraceSubmodule_eq_bot`: compactness-uniqueness proof that the
  invisible subspace `N_T = ker(u₀ ↦ u_{xx}(0, ·)|_{(0, T)})` is trivial for every `T > 0`.
* `observability_inequality`: boundary observability inequality on `(0, T)` for every `T > 0`.
* `theorem_A_2_energy_decay`: exponential decay `E(t) ≤ C ‖u₀‖² e^{-μ t}` for `t ≥ 0`.
* `kawaharaDecayRate`, `kawaharaL2DecayConst`, `norm_kawaharaSemigroup_le_exp`, and
  `proposition_2_3_l2_decay`: exponential `L²(I)` decay `‖S(t) u₀‖ ≤ C e^{-ω t} ‖u₀‖`.

## Source correspondence

* Section 2.1, Proposition 2.3: `proposition_2_3_l2_decay`,
  `norm_kawaharaSemigroup_le_exp`.
* Appendix A, Proposition A.1: `weighted_energy_identity`,
  `proposition_A_1_weak_observability`, `proposition_A_1_weak_observability_of_domain`.
* Appendix A, Theorem A.2 and observability inequality (`\eqref{eq52}`):
  `nullTraceSubmodule_eq_bot`, `observability_inequality`, `theorem_A_2_energy_decay`.

## Formalization Notes

In the proof of Proposition A.1 (`main.tex`, display equations between `\eqref{eq46}` and Theorem
A.2), the intermediate time-weighted identity writes `+(1/2)(\alpha^2 - 1)` where integration by
parts of `u_t - A u = 0` against `(T - t) u` gives `-(1/2)(\alpha^2 - 1) = +(1/2)(1 - \alpha^2)`.
The statement of Proposition A.1 (`\eqref{eq46}`) itself has the positive coefficient
`(1 - \alpha^2) / 2` and holds as stated (`weighted_energy_identity` and
`proposition_A_1_weak_observability`).
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2205_12200

/-! ### 1. Linear energy and weak observability inequality -/

/-- Linear `L²(I)` energy `(1 / 2) ‖S(t) u₀‖²` along the Kawahara contraction semigroup. -/
def kawaharaEnergy (α : ℝ) (hα : |α| < 1) (u₀ : L2Space) (t : ℝ) : ℝ :=
  (1 / 2) * ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2

/-- Definitional expansion of `kawaharaEnergy`. -/
theorem kawaharaEnergy_def (α : ℝ) (hα : |α| < 1) (u₀ : L2Space) (t : ℝ) :
    kawaharaEnergy α hα u₀ t =
      (1 / 2) *
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2 := by
  rfl

/-- Evaluation of `kawaharaEnergy`. -/
@[simp]
theorem kawaharaEnergy_apply (α : ℝ) (hα : |α| < 1) (u₀ : L2Space) (t : ℝ) :
    kawaharaEnergy α hα u₀ t =
      (1 / 2) *
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2 := by
  rfl

/-- Initial value `E(0) = (1 / 2) ‖u₀‖²` of `kawaharaEnergy`. -/
theorem kawaharaEnergy_zero (α : ℝ) (hα : |α| < 1) (u₀ : L2Space) :
    kawaharaEnergy α hα u₀ 0 = (1 / 2) * ‖u₀‖ ^ 2 := by
  rw [kawaharaEnergy_apply,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_zero_apply]

/-- Exact time-weighted energy-dissipation identity on `(0, T)` for arbitrary `u₀ ∈ L²(I)` and
`T > 0`. -/
theorem weighted_energy_identity {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) (u₀ : L2Space) :
    (1 / 2) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) +
      (1 / 2) * (1 - α ^ 2) *
        (∫ t in Set.Ioo 0 T, (T - t) * (boundaryTraceZeroXX α hα T hT u₀ t) ^ 2) =
      (T / 2) * ‖u₀‖ ^ 2 := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ_lt : volume (Set.Ioo 0 T) < ⊤ := by simp
  let _ : Fact (volume (Set.Ioo 0 T) < ⊤) := ⟨hμ_lt⟩
  let g := boundaryTraceZeroXX α hα T hT u₀
  have hg_int : Integrable (fun t : ℝ ↦ (g t) ^ 2) μ := (Lp.memLp g).integrable_sq
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
  let D : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hD_meas : MeasurableSet D := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := D.indicator fun p ↦ (g p.2) ^ 2
  have hF_int : Integrable F (μ.prod μ) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ (g p.2) ^ 2) (μ.prod μ) := by
      simpa only [one_smul] using h1_int.smul_prod hg_int
    exact hprod.indicator hD_meas
  have hfub : (∫ s, (∫ t, F (s, t) ∂μ) ∂μ) = ∫ t, (∫ s, F (s, t) ∂μ) ∂μ :=
    (MeasureTheory.integral_prod F hF_int).symm.trans (MeasureTheory.integral_prod_symm F hF_int)
  have hleft : (∫ s, (∫ t, F (s, t) ∂μ) ∂μ) =
      ∫ s in Set.Ioo 0 T, (∫ t in Set.Ioo 0 s, (g t) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hind : (fun t ↦ F (s, t)) = (Set.Iio s).indicator (fun t ↦ (g t) ^ 2) := by
      ext t
      by_cases hts : t < s <;> simp [F, D, hts]
    rw [hind, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hset : Set.Iio s ∩ Set.Ioo 0 T = Set.Ioo 0 s := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩⟩
    rw [hset]
  have hright : (∫ t, (∫ s, F (s, t) ∂μ) ∂μ) =
      ∫ t in Set.Ioo 0 T, (T - t) * (g t) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hind : (fun s ↦ F (s, t)) = (Set.Ioi t).indicator (fun _ ↦ (g t) ^ 2) := by
      ext s
      by_cases hts : t < s <;> simp [F, D, hts]
    rw [hind, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hset : Set.Ioi t ∩ Set.Ioo 0 T = Set.Ioo t T := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ht.1.trans h.1, h.2⟩⟩
    rw [hset, setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr ht.2.le),
      smul_eq_mul]
  have hS_int : IntegrableOn (fun s : ℝ ↦ ‖S.realOperator s u₀‖ ^ 2) (Set.Ioo 0 T) volume :=
    ((((S.continuous_realOperator_apply u₀).norm.pow 2).continuousOn).integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖u₀‖ ^ 2) (Set.Ioo 0 T) volume :=
    integrableOn_const (hs := by simp)
  have hdiff_int :
      ∫ s in Set.Ioo 0 T, (‖S.realOperator s u₀‖ ^ 2 - ‖u₀‖ ^ 2) =
        (∫ s in Set.Ioo 0 T, ‖S.realOperator s u₀‖ ^ 2) - T * ‖u₀‖ ^ 2 := by
    rw [integral_sub hS_int hconst_int, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left hT.le, smul_eq_mul]
  have hpoint :
      ∫ s in Set.Ioo 0 T, (‖S.realOperator s u₀‖ ^ 2 - ‖u₀‖ ^ 2) =
        (α ^ 2 - 1) * ∫ s in Set.Ioo 0 T, (∫ t in Set.Ioo 0 s, (g t) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [energy_identity_l2 hα hs.1 u₀, ← boundaryTraceZeroXX_restrict hα hs.1 hs.2.le u₀]
  have hfub' :
      (∫ s in Set.Ioo 0 T, (∫ t in Set.Ioo 0 s, (g t) ^ 2)) =
        ∫ t in Set.Ioo 0 T, (T - t) * (g t) ^ 2 :=
    hleft.symm.trans (hfub.trans hright)
  rw [hfub'] at hpoint
  rw [hdiff_int] at hpoint
  linarith

/-- Weak boundary observability inequality on `(0, T)` for arbitrary `u₀ ∈ L²(I)` and `T > 0`. -/
theorem proposition_A_1_weak_observability {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Space) :
    (1 / 2) * ‖u₀‖ ^ 2 ≤
      (1 / (2 * T)) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) +
        ((1 - α ^ 2) / 2) * ‖boundaryTraceZeroXX α hα T hT u₀‖ ^ 2 := by
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  let g := boundaryTraceZeroXX α hα T hT u₀
  have hg_int : IntegrableOn (fun t : ℝ ↦ (g t) ^ 2) (Set.Ioo 0 T) volume :=
    (Lp.memLp g).integrable_sq
  have hgT_int : IntegrableOn (fun t : ℝ ↦ T * (g t) ^ 2) (Set.Ioo 0 T) volume :=
    hg_int.const_mul T
  have hTt_int : IntegrableOn (fun t : ℝ ↦ (T - t) * (g t) ^ 2) (Set.Ioo 0 T) volume := by
    refine hgT_int.mono' ?_ ?_
    · exact ((measurable_const.sub measurable_id).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2.le),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (sq_nonneg _)
  have hmono : ∫ t in Set.Ioo 0 T, (T - t) * (g t) ^ 2 ≤
      ∫ t in Set.Ioo 0 T, T * (g t) ^ 2 := by
    refine setIntegral_mono_on hTt_int hgT_int measurableSet_Ioo fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (sq_nonneg _)
  have hnorm_g : ∫ t in Set.Ioo 0 T, T * (g t) ^ 2 = T * ‖g‖ ^ 2 := by
    rw [integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq g]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [hnorm_g] at hmono
  have hweight := weighted_energy_identity hα hT u₀
  have hmul : (T / 2) * ‖u₀‖ ^ 2 ≤
      (1 / 2) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) +
        (1 / 2) * (1 - α ^ 2) * (T * ‖g‖ ^ 2) := by
    nlinarith
  have hT_ne : T ≠ 0 := hT.ne'
  rw [show (1 / (2 * T)) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) +
        ((1 - α ^ 2) / 2) * ‖g‖ ^ 2 =
      ((1 / 2) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) +
        (1 / 2) * (1 - α ^ 2) * (T * ‖g‖ ^ 2)) / T by field_simp [hT_ne]]
  rw [le_div_iff₀ hT]
  linarith

/-- Classical pointwise-trace form of the weak boundary observability inequality for
`w₀ ∈ H⁵_α(I)` on `(0, T)`. -/
theorem proposition_A_1_weak_observability_of_domain {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    (1 / 2) * ‖valueHkL 5 w₀‖ ^ 2 ≤
      (1 / (2 * T)) * (∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
          (valueHkL 5 w₀)‖ ^ 2) +
        ((1 - α ^ 2) / 2) * ∫ t in Set.Ioo 0 T,
          (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2 := by
  have hbase := proposition_A_1_weak_observability hα hT (valueHkL 5 w₀)
  have hnorm : ‖boundaryTraceZeroXX α hα T hT (valueHkL 5 w₀)‖ ^ 2 =
      ∫ t in Set.Ioo 0 T, (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (boundaryTraceZeroXX α hα T hT (valueHkL 5 w₀))]
    refine integral_congr_ae ?_
    filter_upwards [boundaryTraceZeroXX_of_domain hα hT hw₀] with t ht
    rw [Real.norm_eq_abs, sq_abs, ht]
  rwa [hnorm] at hbase

/-! ### 2. Precompactness of bounded semigroup trajectories in `L²(0, T; L²(I))` -/

private lemma linearPMap_eq_apply {P Q : L2Space →ₗ.[ℝ] L2Space} (hPQ : P = Q) (x : L2Space)
    (hxP : x ∈ P.domain) (hxQ : x ∈ Q.domain) :
    P ⟨x, hxP⟩ = Q ⟨x, hxQ⟩ := by
  cases hPQ
  rfl

private lemma isCompactOperator_valueHkL (k : ℕ) (hk : 1 ≤ k) :
    IsCompactOperator (valueHkL k) := by
  have h := TauCeti.Wkp.isCompactOperator_valueL_interval (p := 2) (by decide)
    zero_lt_one_real hk
  have hfun : (valueHkL k : HkSpace k → L2Space) =
      TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) k :=
    funext fun u ↦ (valueHkL_apply k u).trans (TauCeti.Wkp.valueL_apply k u).symm
  rwa [← hfun] at h

private def resL2 (α : ℝ) (hα : |α| < 1) : L2Space →L[ℝ] L2Space :=
  (valueHkL 5).comp (kawaharaResolventOne α hα)

private lemma injective_resL2 {α : ℝ} (hα : |α| < 1) :
    Function.Injective (resL2 α hα) := by
  intro f g hfg
  have hres : kawaharaResolventOne α hα f = kawaharaResolventOne α hα g :=
    valueHkL_injective 5 hfg
  rw [← kawaharaResolventOne_right_inv hα f, ← kawaharaResolventOne_right_inv hα g, hres]

private lemma isCompactOperator_resL2 {α : ℝ} (hα : |α| < 1) :
    IsCompactOperator (resL2 α hα) :=
  (isCompactOperator_valueHkL 5 (by decide)).comp_clm (kawaharaResolventOne α hα)

private lemma resL2_comm_semigroup {α : ℝ} (hα : |α| < 1) (t : ℝ) (f : L2Space) :
    resL2 α hα ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t f) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t (resL2 α hα f) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let w₀ := kawaharaResolventOne α hα f
  have hw₀ : w₀ ∈ hkAlphaSubmodule α 5 := kawaharaResolventOne_mem_hkAlphaSubmodule hα f
  have hsub : valueHkL 5 (classicalOrbit α hα w₀ t) -
      kawaharaDiffL (classicalOrbit α hα w₀ t) = S.realOperator t f := by
    rw [valueHkL_classicalOrbit hα hw₀ t, kawaharaDiffL_classicalOrbit hα hw₀ t, ← map_sub,
      kawaharaResolventOne_right_inv hα f]
  have hres_eq : kawaharaResolventOne α hα (S.realOperator t f) = classicalOrbit α hα w₀ t := by
    rw [← hsub, kawaharaResolventOne_left_inv hα (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)]
  change valueHkL 5 (kawaharaResolventOne α hα (S.realOperator t f)) =
    S.realOperator t (valueHkL 5 w₀)
  rw [hres_eq, valueHkL_classicalOrbit hα hw₀ t]

private lemma norm_resL2_semigroup_sub_le {α : ℝ} (hα : |α| < 1) (f : L2Space)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖resL2 α hα ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator s f) -
        resL2 α hα ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t f)‖ ≤
      ((‖resL2 α hα‖ + 1) * ‖f‖) * ‖s - t‖ := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let w₀ := kawaharaResolventOne α hα f
  have hw₀ : w₀ ∈ hkAlphaSubmodule α 5 := kawaharaResolventOne_mem_hkAlphaSubmodule hα f
  have hdomS : valueHkL 5 w₀ ∈ S.domain := by
    have hdomA : valueHkL 5 w₀ ∈ (kawaharaOp α).domain := valueHkL_mem_kawaharaOp_domain hw₀
    rwa [← kawaharaSemigroup_generator α hα, S.generator_domain] at hdomA
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ S.realOperator τ (valueHkL 5 w₀))
        (S.realOperator r (resL2 α hα f - f)) (Set.Ici 0) r := by
    intro r hr
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨valueHkL 5 w₀, hdomS⟩ hr
    rw [S.realOperator_generator_map ⟨valueHkL 5 w₀, hdomS⟩] at hd
    have hgw : S.generator ⟨valueHkL 5 w₀, by rw [S.generator_domain]; exact hdomS⟩ =
        resL2 α hα f - f := by
      rw [linearPMap_eq_apply (kawaharaSemigroup_generator α hα) _ _
        (valueHkL_mem_kawaharaOp_domain hw₀), kawaharaOp_apply_of_mem]
      have hrinv := kawaharaResolventOne_right_inv hα f
      change kawaharaDiffL w₀ = valueHkL 5 w₀ - f
      rw [← hrinv]
      abel
    rw [hgw] at hd
    exact hd
  have hbound : ∀ r ∈ Set.Ici (0 : ℝ),
      ‖S.realOperator r (resL2 α hα f - f)‖ ≤ (‖resL2 α hα‖ + 1) * ‖f‖ := by
    intro r hr
    calc ‖S.realOperator r (resL2 α hα f - f)‖
        ≤ ‖resL2 α hα f - f‖ := proposition_2_2_contraction hα hr _
      _ ≤ ‖resL2 α hα f‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ ‖resL2 α hα‖ * ‖f‖ + 1 * ‖f‖ := by
          rw [one_mul]
          exact add_le_add ((resL2 α hα).le_opNorm f) le_rfl
      _ = (‖resL2 α hα‖ + 1) * ‖f‖ := by ring
  rw [resL2_comm_semigroup hα s f, resL2_comm_semigroup hα t f]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici 0) ht hs

private lemma memLp_semigroup_Ioo {α : ℝ} (hα : |α| < 1) (T : ℝ) (u₀ : L2Space) :
    MemLp (fun t : ℝ ↦ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  have hlt : volume (Set.Ioo 0 T) < ⊤ := by simp
  let _ : Fact (volume (Set.Ioo 0 T) < ⊤) := ⟨hlt⟩
  have hcont :=
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.continuous_realOperator_apply u₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC t (Set.Ioo_subset_Icc_self ht))

private def orbitL2L2 (α : ℝ) (hα : |α| < 1) (T : ℝ) (hT : 0 < T) :
    L2Space →L[ℝ] Lp L2Space 2 (volume.restrict (Set.Ioo 0 T)) :=
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  LinearMap.mkContinuous
    { toFun := fun u₀ ↦ (memLp_semigroup_Ioo hα T u₀).toLp (fun t ↦ S.realOperator t u₀)
      map_add' := fun u v ↦ by
        apply Lp.ext_iff.mpr
        have hmu := memLp_semigroup_Ioo hα T u
        have hmv := memLp_semigroup_Ioo hα T v
        have hmuv := memLp_semigroup_Ioo hα T (u + v)
        filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (hmu.toLp _) (hmv.toLp _),
          hmu.coeFn_toLp, hmv.coeFn_toLp] with t h1 ha hu hv
        rw [h1, ha, Pi.add_apply, hu, hv, map_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext_iff.mpr
        have hmu := memLp_semigroup_Ioo hα T u
        have hmcu := memLp_semigroup_Ioo hα T (c • u)
        filter_upwards [hmcu.coeFn_toLp, Lp.coeFn_smul c (hmu.toLp _), hmu.coeFn_toLp]
          with t h1 hs hu
        rw [RingHom.id_apply, h1, hs, Pi.smul_apply, hu, map_smul] }
    (Real.sqrt T)
    (fun u₀ ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hmu := memLp_semigroup_Ioo hα T u₀
      change ‖hmu.toLp _‖ ^ 2 ≤ (Real.sqrt T * ‖u₀‖) ^ 2
      rw [mul_pow, Real.sq_sqrt hT.le, hmu.norm_toLp_sq]
      have hconst : IntegrableOn (fun _ : ℝ ↦ ‖u₀‖ ^ 2) (Set.Ioo 0 T) volume :=
        integrableOn_const (hs := by simp)
      have hle : ∫ t in Set.Ioo 0 T, ‖S.realOperator t u₀‖ ^ 2 ≤
          ∫ _ in Set.Ioo 0 T, ‖u₀‖ ^ 2 := by
        refine setIntegral_mono_on
          ((((S.continuous_realOperator_apply u₀).norm.pow
            2).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
          hconst measurableSet_Ioo fun t ht ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (proposition_2_2_contraction hα ht.1.le u₀) 2
      simpa [Real.volume_real_Ioo, hT.le] using hle)

private lemma norm_orbitL2L2_sq {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) (u₀ : L2Space) :
    ‖orbitL2L2 α hα T hT u₀‖ ^ 2 =
      ∫ t in Set.Ioo 0 T,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2 :=
  (memLp_semigroup_Ioo hα T u₀).norm_toLp_sq

private lemma exists_subseq_tendsto_orbitL2L2 {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {M : ℝ} (hM : 0 ≤ M) {u : ℕ → L2Space} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (w : Lp L2Space 2 (volume.restrict (Set.Ioo 0 T))) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Filter.Tendsto (fun k ↦ orbitL2L2 α hα T hT (u (φ k))) atTop (𝓝 w) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let R := resL2 α hα
  let K : ℝ≥0 := ⟨(‖R‖ + 1) * M, by positivity⟩
  let f : ℕ → C(Set.Icc (0 : ℝ) T, L2Space) := fun n ↦
    ⟨fun t ↦ R (S.realOperator (t : ℝ) (u n)),
      R.continuous.comp ((S.continuous_realOperator_apply (u n)).comp continuous_subtype_val)⟩
  have hlip : ∀ n, LipschitzWith K (f n) := fun n ↦ by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, ← Real.norm_eq_abs]
    calc ‖R (S.realOperator (s : ℝ) (u n)) - R (S.realOperator (t : ℝ) (u n))‖
        ≤ ((‖R‖ + 1) * ‖u n‖) * ‖(s : ℝ) - (t : ℝ)‖ :=
          norm_resL2_semigroup_sub_le hα (u n) s.2.1 t.2.1
      _ ≤ K * ‖(s : ℝ) - (t : ℝ)‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu n) (by positivity)) (norm_nonneg _)
  have hequi : Equicontinuous fun n ↦ ⇑(f n) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hK : (K : ℝ) = 0
    · refine ⟨1, zero_lt_one, fun t _ n ↦ ?_⟩
      have hd := (hlip n).dist_le_mul t₀ t
      rw [hK, zero_mul] at hd
      exact lt_of_le_of_lt hd hε
    · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
      refine ⟨ε / K, div_pos hε hKpos, fun t ht n ↦ ?_⟩
      have hd := (hlip n).dist_le_mul t₀ t
      rw [dist_comm t₀ t] at hd
      exact lt_of_le_of_lt hd (by rwa [lt_div_iff₀' hKpos] at ht)
  let Q : Set L2Space := closure (R '' Metric.closedBall 0 M)
  have hQ_comp : IsCompact Q :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := R.toLinearMap)
      (isCompactOperator_resL2 hα) M
  have hfQ : ∀ t : Set.Icc (0 : ℝ) T, ∃ Q', IsCompact Q' ∧ ∀ n, f n t ∈ Q' := fun t ↦ by
    refine ⟨Q, hQ_comp, fun n ↦ subset_closure ⟨S.realOperator (t : ℝ) (u n), ?_, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (proposition_2_2_contraction hα t.2.1 (u n)).trans (hu n)
  have hcomp_range : IsCompact (closure (Set.range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hfQ
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_range.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self n))
  have hcauchy_f : CauchySeq (f ∘ φ) := hφ_tend.cauchySeq
  have hcauchy_orb : CauchySeq (fun k ↦ orbitL2L2 α hα T hT (u (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
    let KT : ℝ := (1 / 3) * (1 / (1 - α ^ 2) + 4 * T)
    have hKT_pos : 0 < KT := by positivity
    let B1 : ℝ := 8 * (M + 1) ^ 2 * KT
    have hB1_pos : 0 < B1 := by positivity
    let ε : ℝ := Real.sqrt (η ^ 2 / (4 * B1))
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨C, hC_nonneg, hEhr⟩ :=
      (isCompactOperator_valueHkL 2 (by decide)).exists_norm_le_mul_norm_add_mul_norm
        (injective_resL2 hα) hε_pos
    let B2 : ℝ := 2 * (C + 1) ^ 2 * T
    have hB2_pos : 0 < B2 := by positivity
    let δ : ℝ := Real.sqrt (η ^ 2 / (4 * B2))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_f δ hδ_pos
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    let v : L2Space := u (φ k) - u (φ l)
    have hv_norm : ‖v‖ ≤ 2 * (M + 1) := by
      calc ‖u (φ k) - u (φ l)‖ ≤ ‖u (φ k)‖ + ‖u (φ l)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hu (φ k)) (hu (φ l))
        _ ≤ 2 * (M + 1) := by linarith
    have hsup : ‖f (φ k) - f (φ l)‖ < δ := by
      have hnk := hN k hk l hl
      rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hnk
      exact hnk
    have hR_le : ∀ t ∈ Set.Ioo 0 T, ‖R (S.realOperator t v)‖ ≤ δ := fun t ht ↦ by
      let tIcc : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht⟩
      have hpt : ‖(f (φ k) - f (φ l)) tIcc‖ ≤ ‖f (φ k) - f (φ l)‖ :=
        ContinuousMap.norm_coe_le_norm (f (φ k) - f (φ l)) tIcc
      have heval : (f (φ k) - f (φ l)) tIcc = R (S.realOperator t v) := by
        change R (S.realOperator t (u (φ k))) - R (S.realOperator t (u (φ l))) =
          R (S.realOperator t (u (φ k) - u (φ l)))
        rw [map_sub, map_sub]
      rw [heval] at hpt
      exact hpt.trans hsup.le
    let wH2 := orbitL2H2 α hα T hT v
    have hS_int : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t v‖ ^ 2) (Set.Ioo 0 T) volume :=
      ((((S.continuous_realOperator_apply v).norm.pow 2).continuousOn).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hwH2_int : IntegrableOn (fun t : ℝ ↦ ‖wH2 t‖ ^ 2) (Set.Ioo 0 T) volume :=
      (Lp.memLp wH2).integrable_norm_pow (by norm_num)
    have hrhs_int :
        IntegrableOn (fun t : ℝ ↦ 2 * ε ^ 2 * ‖wH2 t‖ ^ 2 + 2 * C ^ 2 * δ ^ 2)
          (Set.Ioo 0 T) volume :=
      (hwH2_int.const_mul (2 * ε ^ 2)).add (integrableOn_const (hs := by simp))
    have hae_le : (fun t : ℝ ↦ ‖S.realOperator t v‖ ^ 2) ≤ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t : ℝ ↦ 2 * ε ^ 2 * ‖wH2 t‖ ^ 2 + 2 * C ^ 2 * δ ^ 2 := by
      filter_upwards [valueHkL_orbitL2H2_ae hα hT v,
        ae_restrict_mem measurableSet_Ioo] with t hval ht
      have hehr_t : ‖S.realOperator t v‖ ≤ ε * ‖wH2 t‖ + C * ‖R (S.realOperator t v)‖ := by
        rw [← hval]
        exact hEhr (wH2 t)
      have hR_t : C * ‖R (S.realOperator t v)‖ ≤ C * δ :=
        mul_le_mul_of_nonneg_left (hR_le t ht) hC_nonneg
      have hsum : ‖S.realOperator t v‖ ≤ ε * ‖wH2 t‖ + C * δ := hehr_t.trans (by linarith)
      have hsq : ‖S.realOperator t v‖ ^ 2 ≤ (ε * ‖wH2 t‖ + C * δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 2
      nlinarith [sq_nonneg (ε * ‖wH2 t‖ - C * δ)]
    have hint_le : ∫ t in Set.Ioo 0 T, ‖S.realOperator t v‖ ^ 2 ≤
        2 * ε ^ 2 * ‖wH2‖ ^ 2 + 2 * C ^ 2 * T * δ ^ 2 := by
      have h1 := integral_mono_ae hS_int hrhs_int hae_le
      rw [integral_add (hwH2_int.const_mul _) (integrableOn_const (hs := by simp)),
        integral_const_mul, Lp.integral_norm_sq_eq_norm_sq wH2, setIntegral_const,
        Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul] at h1
      linarith
    have hwH2_bound : ‖wH2‖ ^ 2 ≤ 4 * (M + 1) ^ 2 * KT := by
      have hp := proposition_2_2_h2_integrability hα hT v
      have hp_sq : ‖wH2‖ ^ 2 ≤ (Real.sqrt KT * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp 2
      rw [mul_pow, Real.sq_sqrt hKT_pos.le] at hp_sq
      have hv_sq : ‖v‖ ^ 2 ≤ 4 * (M + 1) ^ 2 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        linarith
      nlinarith
    have hε_sq : ε ^ 2 = η ^ 2 / (4 * B1) := Real.sq_sqrt (by positivity)
    have hδ_sq : δ ^ 2 = η ^ 2 / (4 * B2) := Real.sq_sqrt (by positivity)
    have hterm1 : 2 * ε ^ 2 * ‖wH2‖ ^ 2 ≤ η ^ 2 / 4 := by
      calc 2 * ε ^ 2 * ‖wH2‖ ^ 2
          ≤ 2 * ε ^ 2 * (4 * (M + 1) ^ 2 * KT) := by
            exact mul_le_mul_of_nonneg_left hwH2_bound (by positivity)
        _ = ε ^ 2 * B1 := by dsimp [B1]; ring
        _ = η ^ 2 / 4 := by rw [hε_sq]; field_simp [hB1_pos.ne']
    have hC_le : C ^ 2 ≤ (C + 1) ^ 2 := by nlinarith
    have hterm2 : 2 * C ^ 2 * T * δ ^ 2 ≤ η ^ 2 / 4 := by
      calc 2 * C ^ 2 * T * δ ^ 2
          ≤ 2 * (C + 1) ^ 2 * T * δ ^ 2 := by
            have : 0 ≤ 2 * T * δ ^ 2 := by positivity
            nlinarith
        _ = δ ^ 2 * B2 := by dsimp [B2]; ring
        _ = η ^ 2 / 4 := by rw [hδ_sq]; field_simp [hB2_pos.ne']
    have horb_sq : ‖orbitL2L2 α hα T hT v‖ ^ 2 < η ^ 2 := by
      rw [norm_orbitL2L2_sq hα hT v]
      linarith [sq_pos_of_pos hη]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le horb_sq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_orb
  exact ⟨w, φ, hφ_mono, hw⟩

/-! ### 3. Unique continuation (`N_T = ⊥`) and boundary observability inequality -/

/-- Closed linear subspace `N_T = ker(boundaryTraceZeroXX α hα T hT)` of initial states in `L²(I)`
whose left-endpoint second-derivative trace vanishes on `(0, T)`. -/
def nullTraceSubmodule (α : ℝ) (hα : |α| < 1) (T : ℝ) (hT : 0 < T) : Submodule ℝ L2Space :=
  LinearMap.ker (boundaryTraceZeroXX α hα T hT).toLinearMap

/-- Membership in `nullTraceSubmodule` is equivalent to vanishing of `boundaryTraceZeroXX`. -/
@[simp]
theorem mem_nullTraceSubmodule_iff {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) (v : L2Space) :
    v ∈ nullTraceSubmodule α hα T hT ↔ boundaryTraceZeroXX α hα T hT v = 0 :=
  Iff.rfl

private lemma isClosed_nullTraceSubmodule {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) :
    IsClosed (nullTraceSubmodule α hα T hT : Set L2Space) :=
  (boundaryTraceZeroXX α hα T hT).isClosed_ker

private lemma mem_nullTraceSubmodule_iff_norm_eq {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (v : L2Space) :
    v ∈ nullTraceSubmodule α hα T hT ↔
      ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T v‖ = ‖v‖ := by
  have h1α : α ^ 2 - 1 ≠ 0 := by
    have : α ^ 2 < 1 := by nlinarith [abs_lt.mp hα]
    linarith
  have henergy := energy_identity_l2 hα hT v
  constructor
  · intro hv
    rw [mem_nullTraceSubmodule_iff] at hv
    rw [hv, norm_zero, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at henergy
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp henergy
  · intro hnorm
    rw [mem_nullTraceSubmodule_iff, ← norm_eq_zero]
    rw [hnorm, sub_self, eq_comm, mul_eq_zero] at henergy
    rcases henergy with hbad | hsq
    · exact absurd hbad h1α
    · exact sq_eq_zero_iff.mp hsq

private lemma nullTraceSubmodule_antitone {α : ℝ} (hα : |α| < 1) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    nullTraceSubmodule α hα s₂ (hs₁.trans_le hs₁₂) ≤ nullTraceSubmodule α hα s₁ hs₁ := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  intro v hv
  rw [mem_nullTraceSubmodule_iff_norm_eq] at hv ⊢
  have hadd : S.realOperator s₂ v = S.realOperator (s₂ - s₁) (S.realOperator s₁ v) := by
    rw [← S.realOperator_add_apply (s₂ - s₁) s₁ (sub_nonneg.mpr hs₁₂) hs₁.le v, sub_add_cancel]
  have h1 : ‖v‖ ≤ ‖S.realOperator s₁ v‖ := by
    rw [← hv, hadd]
    exact proposition_2_2_contraction hα (sub_nonneg.mpr hs₁₂) _
  exact le_antisymm (proposition_2_2_contraction hα hs₁.le v) h1

private lemma semigroup_mem_nullTraceSubmodule {α : ℝ} (hα : |α| < 1) {r s b : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hrsb : r + s ≤ b) {v : L2Space}
    (hv : v ∈ nullTraceSubmodule α hα b (by linarith)) :
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator r v ∈
      nullTraceSubmodule α hα s hs := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have hv_rs : v ∈ nullTraceSubmodule α hα (r + s) (by linarith) :=
    nullTraceSubmodule_antitone hα (by linarith) hrsb hv
  rw [mem_nullTraceSubmodule_iff_norm_eq] at hv_rs ⊢
  have hcomm : S.realOperator (r + s) v = S.realOperator s (S.realOperator r v) := by
    rw [add_comm, S.realOperator_add_apply s r hs.le hr v]
  have h1 : ‖v‖ ≤ ‖S.realOperator r v‖ := by
    rw [← hv_rs, hcomm]
    exact proposition_2_2_contraction hα hs.le _
  have h2 : ‖S.realOperator r v‖ = ‖v‖ :=
    le_antisymm (proposition_2_2_contraction hα hr v) h1
  rw [← hcomm, hv_rs, h2]

private lemma finiteDimensional_nullTraceSubmodule {α : ℝ} (hα : |α| < 1) {s : ℝ} (hs : 0 < s) :
    FiniteDimensional ℝ (nullTraceSubmodule α hα s hs) := by
  let N := nullTraceSubmodule α hα s hs
  have : CompleteSpace N := (isClosed_nullTraceSubmodule hα hs).completeSpace_coe
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one ?_
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hx_norm : ∀ n, ‖(x n : L2Space)‖ ≤ 1 := fun n ↦ by
    have hxn := hx n
    rw [Metric.mem_closedBall, dist_zero_right] at hxn
    exact hxn
  obtain ⟨_, φ, hφ_mono, hφ_tend⟩ :=
    exists_subseq_tendsto_orbitL2L2 hα hs zero_le_one hx_norm
  have hcauchy_orb : CauchySeq (fun k ↦ orbitL2L2 α hα s hs (x (φ k) : L2Space)) :=
    hφ_tend.cauchySeq
  have hcauchy_N : CauchySeq (x ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := Real.sqrt s * ε
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hcauchy_orb δ hδ_pos
    refine ⟨K, fun k hk l hl ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    let diff : N := x (φ k) - x (φ l)
    have htr : boundaryTraceZeroXX α hα s hs (diff : L2Space) = 0 := diff.2
    have hweak := proposition_A_1_weak_observability hα hs (diff : L2Space)
    rw [htr, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      ← norm_orbitL2L2_sq hα hs (diff : L2Space)] at hweak
    have horb_lt : ‖orbitL2L2 α hα s hs (diff : L2Space)‖ < δ := by
      have hk_lt := hK k hk l hl
      rw [dist_eq_norm, ← map_sub] at hk_lt
      exact hk_lt
    have horb_sq : ‖orbitL2L2 α hα s hs (diff : L2Space)‖ ^ 2 < s * ε ^ 2 := by
      have hsq := pow_lt_pow_left₀ horb_lt (norm_nonneg _) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hs.le] at hsq
    have hdiff_sq : ‖(diff : L2Space)‖ ^ 2 < ε ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hweak (by positivity : (0 : ℝ) ≤ 2 * s)
      have hrew1 : (2 * s) * ((1 / 2) * ‖(diff : L2Space)‖ ^ 2) = s * ‖(diff : L2Space)‖ ^ 2 := by
        ring
      have hrew2 : (2 * s) * ((1 / (2 * s)) * ‖orbitL2L2 α hα s hs (diff : L2Space)‖ ^ 2) =
          ‖orbitL2L2 α hα s hs (diff : L2Space)‖ ^ 2 := by
        field_simp [hs.ne']
      rw [hrew1, hrew2] at hm
      have hlt_s : s * ‖(diff : L2Space)‖ ^ 2 < s * ε ^ 2 := hm.trans_lt horb_sq
      exact lt_of_mul_lt_mul_left hlt_s hs.le
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdiff_sq
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_N
  exact ⟨y, Metric.isClosed_closedBall.mem_of_tendsto hy
    (Filter.Eventually.of_forall fun k ↦ hx (φ k)), φ, hφ_mono, hy⟩

private lemma exists_stationary_nullTraceSubmodule {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) :
    ∃ (a b : ℝ) (ha : 0 < a) (hab : a < b),
      b ≤ T ∧ nullTraceSubmodule α hα b (ha.trans hab) = nullTraceSubmodule α hα a ha := by
  have := finiteDimensional_nullTraceSubmodule hα (half_pos hT)
  let d : ℕ := Module.finrank ℝ (nullTraceSubmodule α hα (T / 2) (half_pos hT))
  let step : ℝ := T / (2 * (d + 1 : ℝ))
  have hstep : 0 < step := by positivity
  let s : ℕ → ℝ := fun i ↦ T / 2 + (i : ℝ) * step
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by dsimp [s]; positivity
  have hs_lt : ∀ i, s i < s (i + 1) := fun i ↦ by
    dsimp [s]; push_cast; linarith
  have hs_le_T : ∀ i ≤ d + 1, s i ≤ T := fun i hi ↦ by
    dsimp [s, step]
    have hiR : (i : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast hi
    have hpos : 0 < 2 * (d + 1 : ℝ) := by positivity
    have hmul : (i : ℝ) * (T / (2 * (d + 1 : ℝ))) ≤ T / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hpos two_pos]
      nlinarith
    linarith
  let rk : ℕ → ℕ := fun i ↦ Module.finrank ℝ (nullTraceSubmodule α hα (s i) (hs_pos i))
  have hrk_anti : ∀ i, rk (i + 1) ≤ rk i := fun i ↦ by
    have := finiteDimensional_nullTraceSubmodule hα (hs_pos i)
    exact Submodule.finrank_mono (nullTraceSubmodule_antitone hα (hs_pos i) (hs_lt i).le)
  by_contra hno
  push Not at hno
  have hstrict : ∀ i ≤ d, rk (i + 1) < rk i := fun i hi ↦ by
    have hle := hrk_anti i
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have := finiteDimensional_nullTraceSubmodule hα (hs_pos i)
    have hsub_eq : nullTraceSubmodule α hα (s (i + 1)) (hs_pos (i + 1)) =
        nullTraceSubmodule α hα (s i) (hs_pos i) :=
      Submodule.eq_of_le_of_finrank_eq
        (nullTraceSubmodule_antitone hα (hs_pos i) (hs_lt i).le) heq
    exact hno (s i) (s (i + 1)) (hs_pos i) (hs_lt i) (hs_le_T (i + 1) (Nat.succ_le_succ hi))
      hsub_eq
  have hbound : ∀ k ≤ d + 1, rk k + k ≤ d := by
    intro k hk
    induction k with
    | zero =>
        have hs0 : s 0 = T / 2 := by simp [s]
        have hrk0 : rk 0 = d := by
          have hsub : nullTraceSubmodule α hα (s 0) (hs_pos 0) =
              nullTraceSubmodule α hα (T / 2) (half_pos hT) := by
            ext v
            rw [mem_nullTraceSubmodule_iff_norm_eq, mem_nullTraceSubmodule_iff_norm_eq, hs0]
          dsimp [rk, d]
          rw [hsub]
        omega
    | succ k ih =>
        have ihk := ih (Nat.le_of_succ_le hk)
        have hsk := hstrict k (Nat.lt_succ_iff.mp hk)
        omega
  have habs := hbound (d + 1) le_rfl
  omega

private lemma nullTraceSubmodule_le_domain_and_invariant {α : ℝ} (hα : |α| < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (heq : nullTraceSubmodule α hα b (ha.trans hab) = nullTraceSubmodule α hα a ha) :
    (∀ v ∈ nullTraceSubmodule α hα b (ha.trans hab),
      v ∈ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.domain) ∧
      ∀ v ∈ nullTraceSubmodule α hα b (ha.trans hab),
        ∀ hdom : v ∈ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.domain,
          (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator
            ⟨v, by
              rw [(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator_domain]
              exact hdom⟩ ∈
            nullTraceSubmodule α hα b (ha.trans hab) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let hb : 0 < b := ha.trans hab
  let Nb := nullTraceSubmodule α hα b hb
  let Na := nullTraceSubmodule α hα a ha
  have : FiniteDimensional ℝ Nb := finiteDimensional_nullTraceSubmodule hα hb
  let M : Submodule ℝ L2Space := Nb ⊓ S.domain
  have : FiniteDimensional ℝ M :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have hM_closed : IsClosed (M : Set L2Space) := Submodule.isClosed_of_finiteDimensional M
  have hdom_all : ∀ v ∈ Nb, v ∈ S.domain := fun v hv ↦ by
    have hmem_Ioo : Set.Ioo (0 : ℝ) (b - a) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hab)
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ((1 / r) • ∫ u in Set.Ioc 0 r, S.realOperator u v) ∈ (M : Set L2Space) := by
      filter_upwards [hmem_Ioo] with r hr
      refine ⟨?_, Submodule.smul_mem _ _ (S.integral_orbit_mem_domain v r)⟩
      change ((1 / r) • ∫ u in Set.Ioc 0 r, S.realOperator u v) ∈ nullTraceSubmodule α hα b hb
      rw [heq]
      refine Submodule.smul_mem Na (1 / r) ?_
      rw [mem_nullTraceSubmodule_iff]
      have hint_v : IntegrableOn (fun u ↦ S.realOperator u v) (Set.Ioc 0 r) volume :=
        (S.continuous_realOperator_apply v).integrableOn_Ioc
      rw [← (boundaryTraceZeroXX α hα a ha).integral_comp_comm hint_v]
      have hzero : ∫ u in Set.Ioc 0 r, boundaryTraceZeroXX α hα a ha (S.realOperator u v) =
          ∫ _ in Set.Ioc 0 r, (0 : Lp ℝ 2 (volume.restrict (Set.Ioo 0 a))) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        exact mem_nullTraceSubmodule_iff hα ha _ |>.mp
          (semigroup_mem_nullTraceSubmodule hα hu.1.le ha (by linarith [hu.2, hr.2]) hv)
      rw [hzero, integral_zero]
    exact (hM_closed.mem_of_tendsto (S.tendsto_average_orbit_zero v) hev).2
  refine ⟨hdom_all, fun v hv hdom ↦ ?_⟩
  have hmem_Ioo : Set.Ioo (0 : ℝ) (b - a) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hab)
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((1 / r) • (S.realOperator r v - v)) ∈ (Nb : Set L2Space) := by
    filter_upwards [hmem_Ioo] with r hr
    refine Submodule.smul_mem Nb (1 / r) (Submodule.sub_mem Nb ?_ hv)
    change S.realOperator r v ∈ nullTraceSubmodule α hα b hb
    rw [heq]
    exact semigroup_mem_nullTraceSubmodule hα hr.1.le ha (by linarith [hr.2]) hv
  exact (isClosed_nullTraceSubmodule hα hb).mem_of_tendsto (S.generator_tendsto ⟨v, hdom⟩) hev

private lemma eq_zero_at_zero_of_ae_zero_Ioo {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hgae : g =ᵐ[volume.restrict (Set.Ioo 0 b)] 0) :
    g 0 = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt |g 0| (abs_pos.mpr hne)
  let r : ℝ := min b (δ / 2)
  have hr_pos : 0 < r := lt_min hb (half_pos hδ_pos)
  have hsub : Set.Ioo 0 r ⊆ Set.Ioo 0 b := Set.Ioo_subset_Ioo_right (min_le_left _ _)
  have hae_r : g =ᵐ[volume.restrict (Set.Ioo 0 r)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hgae
  have hvol_ne : (volume.restrict (Set.Ioo 0 r)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr_pos)).ne'
  have hne_empty : ({t : ℝ | g t = 0} ∩ Set.Ioo 0 r).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmeas0 : (volume.restrict (Set.Ioo 0 r)) {t : ℝ | g t = 0} = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo, hemp, measure_empty]
    have hcompl0 : (volume.restrict (Set.Ioo 0 r)) {t : ℝ | g t ≠ 0} = 0 := hae_r
    have huniv : (volume.restrict (Set.Ioo 0 r)) Set.univ = 0 := by
      have hu : (Set.univ : Set ℝ) = {t : ℝ | g t = 0} ∪ {t : ℝ | g t ≠ 0} :=
        Set.ext fun t ↦ ⟨fun _ ↦ em (g t = 0), fun _ ↦ trivial⟩
      rw [hu, measure_union_null hmeas0 hcompl0]
    exact hvol_ne huniv
  obtain ⟨t, ht0, ht_mem⟩ := hne_empty
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]
    exact ht_mem.2.trans_le ((min_le_right _ _).trans (by linarith))
  have hlt := hδ ht_dist
  rw [ht0, Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

private lemma eq_zero_of_mem_hkAlpha_of_deriv_one_zero {α : ℝ} {u : HkSpace 5}
    (hu : u ∈ hkAlphaSubmodule α 5)
    (hu1 : iteratedDerivLpL 1 5 (by decide) u = 0) :
    u = 0 := by
  obtain ⟨hu0, _, _, _, _⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  have h0_lt5 : 0 < 5 := by decide
  have hu0_rep : iteratedRepL 0 5 h0_lt5 u leftEnd = 0 :=
    (traceZeroL_apply 0 5 h0_lt5 u).symm.trans hu0
  have hu1' : iteratedDerivLpL 1 5 h0_lt5 u = 0 := hu1
  have hrep_zero : ∀ x : Set.Icc (0 : ℝ) 1, iteratedRepL 0 5 h0_lt5 u x = 0 := fun x ↦ by
    have hftc := integral_iteratedDerivLpL_eq_iteratedRepL_sub 0 5 h0_lt5 u leftEnd x
    rw [hu0_rep, sub_zero, coe_leftEnd, hu1',
      intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo] at hftc
    have hsub : Set.Ioo (0 : ℝ) (x : ℝ) ⊆ (unitIntervalOpen : Set ℝ) :=
      Set.Ioo_subset_Ioo_right x.2.2
    have hae0 : ((0 : L2Space) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 (x : ℝ))] 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)))
    have hint0 : ∫ s in Set.Ioo (0 : ℝ) (x : ℝ), ((0 : L2Space) : ℝ → ℝ) s = 0 :=
      (integral_congr_ae hae0).trans (by simp)
    exact hftc.symm.trans hint0
  apply valueHkL_injective 5
  rw [map_zero]
  apply Lp.ext_iff.mpr
  filter_upwards [iteratedDerivLpL_ae_eq_iteratedRepL 0 5 h0_lt5 u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))] with t ht hz
  have ht' : valueHkL 5 u t = iteratedRepL 0 5 h0_lt5 u (Set.projIcc 0 1 zero_le_one t) := by
    have h0 := iteratedDerivLpL_zero 5 u
    have hproj : iteratedDerivLpL 0 5 h0_lt5.le u = valueHkL 5 u := h0
    rwa [hproj] at ht
  rw [ht', hrep_zero, hz, Pi.zero_apply]

/-- Unique continuation for the linear Kawahara semigroup: for every `|α| < 1` and every `T > 0`,
`nullTraceSubmodule α hα T hT = ⊥`. -/
theorem nullTraceSubmodule_eq_bot {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) :
    nullTraceSubmodule α hα T hT = ⊥ := by
  by_contra hne
  obtain ⟨a, b, ha, hab, hbT, hab_eq⟩ := exists_stationary_nullTraceSubmodule hα hT
  let hb : 0 < b := ha.trans hab
  let Nb := nullTraceSubmodule α hα b hb
  have hNb_ne : Nb ≠ ⊥ := fun hbot ↦ by
    have hle : nullTraceSubmodule α hα T hT ≤ ⊥ :=
      (nullTraceSubmodule_antitone hα hb hbT).trans hbot.le
    exact hne (eq_bot_iff.mpr hle)
  obtain ⟨hdom_all, hinv⟩ := nullTraceSubmodule_le_domain_and_invariant hα ha hab hab_eq
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have : FiniteDimensional ℝ Nb := finiteDimensional_nullTraceSubmodule hα hb
  let L : Nb →ₗ[ℝ] Nb :=
    { toFun := fun x ↦
        ⟨S.generator ⟨x.1, by rw [S.generator_domain]; exact hdom_all x.1 x.2⟩,
          hinv x.1 x.2 (hdom_all x.1 x.2)⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        exact LinearPMap.map_add S.generator
          ⟨x.1, by rw [S.generator_domain]; exact hdom_all x.1 x.2⟩
          ⟨y.1, by rw [S.generator_domain]; exact hdom_all y.1 y.2⟩
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        exact LinearPMap.map_smul S.generator c
          ⟨x.1, by rw [S.generator_domain]; exact hdom_all x.1 x.2⟩ }
  let Lclm : Nb →L[ℝ] Nb := LinearMap.toContinuousLinearMap L
  let Lc : TauCeti.Complexification Nb →L[ℂ] TauCeti.Complexification Nb := Lclm.complexify
  have : FiniteDimensional ℝ (TauCeti.Complexification Nb) :=
    LinearEquiv.finiteDimensional (TauCeti.Complexification.equivProd Nb).toLinearEquiv.symm
  have : FiniteDimensional ℂ (TauCeti.Complexification Nb) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (TauCeti.Complexification Nb)
  obtain ⟨x0, hx0_mem, hx0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNb_ne
  have : Nontrivial (TauCeti.Complexification Nb) :=
    ⟨⟨⟨x0, hx0_mem⟩, 0⟩, 0, fun h ↦ hx0_ne (congrArg Subtype.val (congrArg (·.re) h))⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Lc.toLinearMap
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  rw [Module.End.mem_eigenspace_iff] at hz_mem
  have hz_eq : Lc z = c • z := hz_mem
  have hre_eq : L z.re = c.re • z.re - c.im • z.im := by
    have h1 := congrArg (·.re) hz_eq
    simpa [Lc, Lclm] using h1
  have him_eq : L z.im = c.im • z.re + c.re • z.im := by
    have h1 := congrArg (·.im) hz_eq
    simpa [Lc, Lclm] using h1
  have hdomA_of_Nb : ∀ w : Nb, (w : L2Space) ∈ (kawaharaOp α).domain := fun w ↦ by
    have hd : (w : L2Space) ∈ S.generator.domain := by
      rw [S.generator_domain]; exact hdom_all w.1 w.2
    rwa [kawaharaSemigroup_generator α hα] at hd
  obtain ⟨u, hu_mem, hu_val⟩ :=
    mem_kawaharaDomain_iff.mp (kawaharaOp_domain α ▸ hdomA_of_Nb z.re)
  obtain ⟨v, hv_mem, hv_val⟩ :=
    mem_kawaharaDomain_iff.mp (kawaharaOp_domain α ▸ hdomA_of_Nb z.im)
  have hu_diff : kawaharaDiffL u = c.re • valueHkL 5 u - c.im • valueHkL 5 v := by
    have hval := congrArg Subtype.val hre_eq
    dsimp [L] at hval
    rw [linearPMap_eq_apply (kawaharaSemigroup_generator α hα) _ _
      (hdomA_of_Nb z.re)] at hval
    have hdom_u : valueHkL 5 u ∈ (kawaharaOp α).domain := valueHkL_mem_kawaharaOp_domain hu_mem
    have hop : kawaharaOp α ⟨z.re.1, hdomA_of_Nb z.re⟩ = kawaharaDiffL u := by
      have hsub : (⟨z.re.1, hdomA_of_Nb z.re⟩ : (kawaharaOp α).domain) =
          ⟨valueHkL 5 u, hdom_u⟩ := Subtype.ext hu_val.symm
      rw [hsub, kawaharaOp_apply_of_mem]
    rw [hop, ← hu_val, ← hv_val] at hval
    exact hval
  have hv_diff : kawaharaDiffL v = c.im • valueHkL 5 u + c.re • valueHkL 5 v := by
    have hval := congrArg Subtype.val him_eq
    dsimp [L] at hval
    rw [linearPMap_eq_apply (kawaharaSemigroup_generator α hα) _ _
      (hdomA_of_Nb z.im)] at hval
    have hdom_v : valueHkL 5 v ∈ (kawaharaOp α).domain := valueHkL_mem_kawaharaOp_domain hv_mem
    have hop : kawaharaOp α ⟨z.im.1, hdomA_of_Nb z.im⟩ = kawaharaDiffL v := by
      have hsub : (⟨z.im.1, hdomA_of_Nb z.im⟩ : (kawaharaOp α).domain) =
          ⟨valueHkL 5 v, hdom_v⟩ := Subtype.ext hv_val.symm
      rw [hsub, kawaharaOp_apply_of_mem]
    rw [hop, ← hu_val, ← hv_val] at hval
    exact hval
  have htr_zero : ∀ w : HkSpace 5, w ∈ hkAlphaSubmodule α 5 →
      valueHkL 5 w ∈ Nb → traceZeroL 2 5 (by decide) w = 0 := fun w hw hwNb ↦ by
    have hbt0 : boundaryTraceZeroXX α hα b hb (valueHkL 5 w) = 0 := hwNb
    have hae0 : (fun t ↦ traceZeroL 2 5 (by decide) (classicalOrbit α hα w t)) =ᵐ[
        volume.restrict (Set.Ioo 0 b)] 0 :=
      (boundaryTraceZeroXX_of_domain hα hb hw).symm.trans
        (hbt0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 b)))
    have hcont : Continuous (fun t ↦ traceZeroL 2 5 (by decide) (classicalOrbit α hα w t)) :=
      (traceZeroL 2 5 (by decide)).continuous.comp (continuous_classicalOrbit hα w)
    have h0 := eq_zero_at_zero_of_ae_zero_Ioo hb hcont hae0
    have horb0 : classicalOrbit α hα w 0 = w := by
      apply valueHkL_injective 5
      rw [valueHkL_classicalOrbit hα hw 0, S.realOperator_zero_apply]
    rwa [horb0] at h0
  have hu_tr : traceZeroL 2 5 (by decide) u = 0 := htr_zero u hu_mem (hu_val ▸ z.re.2)
  have hv_tr : traceZeroL 2 5 (by decide) v = 0 := htr_zero v hv_mem (hv_val ▸ z.im.2)
  have hsum_pos : 0 < ‖valueHkL 5 u‖ ^ 2 + ‖valueHkL 5 v‖ ^ 2 := by
    by_contra hle
    have hu0 : valueHkL 5 u = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (valueHkL 5 u), sq_nonneg ‖valueHkL 5 v‖])
    have hv0 : valueHkL 5 v = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (valueHkL 5 v), sq_nonneg ‖valueHkL 5 u‖])
    have hz_re : z.re = 0 := Subtype.ext (hu_val.symm.trans hu0)
    have hz_im : z.im = 0 := Subtype.ext (hv_val.symm.trans hv0)
    apply hz_ne
    rw [← TauCeti.Complexification.re_add_I_smul_im z, hz_re, hz_im,
      TauCeti.Complexification.ofReal_zero, smul_zero, add_zero]
  have hinner_u : ⟪kawaharaDiffL u, valueHkL 5 u⟫_ℝ = 0 := by
    have h := kawaharaOp_inner_self hu_mem
    rw [kawaharaOp_apply_of_mem, hu_tr, zero_pow two_ne_zero, mul_zero] at h
    exact h
  have hinner_v : ⟪kawaharaDiffL v, valueHkL 5 v⟫_ℝ = 0 := by
    have h := kawaharaOp_inner_self hv_mem
    rw [kawaharaOp_apply_of_mem, hv_tr, zero_pow two_ne_zero, mul_zero] at h
    exact h
  have hcre_zero : c.re = 0 := by
    rw [hu_diff, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (valueHkL 5 u) (valueHkL 5 v)] at hinner_u
    rw [hv_diff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hinner_v
    have hsum : c.re * (‖valueHkL 5 u‖ ^ 2 + ‖valueHkL 5 v‖ ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hsum).resolve_right hsum_pos.ne'
  rw [hcre_zero, zero_smul, zero_sub, ← neg_smul] at hu_diff
  rw [hcre_zero, zero_smul, add_zero] at hv_diff
  have hmul_u := kawaharaOp_inner_mul_x hu_mem
  have hmul_v := kawaharaOp_inner_mul_x hv_mem
  rw [hu_tr, zero_pow two_ne_zero, mul_zero, add_zero] at hmul_u
  rw [hv_tr, zero_pow two_ne_zero, mul_zero, add_zero] at hmul_v
  let J : ℝ := ∫ x in (unitIntervalOpen : Set ℝ), x * (valueHkL 5 u x) * (valueHkL 5 v x)
  have hint_u : (∫ x in (unitIntervalOpen : Set ℝ), x * (valueHkL 5 u x) * (kawaharaDiffL u x)) =
      (-c.im) * J := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hsmul : (kawaharaDiffL u : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
        ((-c.im) • valueHkL 5 v : L2Space) := by rw [hu_diff]
    filter_upwards [hsmul, Lp.coeFn_smul (-c.im) (valueHkL 5 v)] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
    ring
  have hint_v : (∫ x in (unitIntervalOpen : Set ℝ), x * (valueHkL 5 v x) * (kawaharaDiffL v x)) =
      c.im * J := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hsmul : (kawaharaDiffL v : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
        (c.im • valueHkL 5 u : L2Space) := by rw [hv_diff]
    filter_upwards [hsmul, Lp.coeFn_smul c.im (valueHkL 5 u)] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint_u] at hmul_u
  rw [hint_v] at hmul_v
  let nu1 : ℝ := ‖iteratedDerivLpL 1 5 (by decide) u‖ ^ 2
  let nu2 : ℝ := ‖iteratedDerivLpL 2 5 (by decide) u‖ ^ 2
  let nv1 : ℝ := ‖iteratedDerivLpL 1 5 (by decide) v‖ ^ 2
  let nv2 : ℝ := ‖iteratedDerivLpL 2 5 (by decide) v‖ ^ 2
  have hnu1_nn : 0 ≤ nu1 := sq_nonneg _
  have hnu2_nn : 0 ≤ nu2 := sq_nonneg _
  have hnv1_nn : 0 ≤ nv1 := sq_nonneg _
  have hnv2_nn : 0 ≤ nv2 := sq_nonneg _
  have hlin_u : 2 * (-c.im * J) = -3 * nu1 - 5 * nu2 := hmul_u
  have hlin_v : 2 * (c.im * J) = -3 * nv1 - 5 * nv2 := hmul_v
  have hu1_zero : iteratedDerivLpL 1 5 (by decide) u = 0 := by
    have hnu1_zero : nu1 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnu1_zero)
  have hv1_zero : iteratedDerivLpL 1 5 (by decide) v = 0 := by
    have hnv1_zero : nv1 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnv1_zero)
  have hu_eq0 := eq_zero_of_mem_hkAlpha_of_deriv_one_zero hu_mem hu1_zero
  have hv_eq0 := eq_zero_of_mem_hkAlpha_of_deriv_one_zero hv_mem hv1_zero
  rw [hu_eq0, hv_eq0, map_zero, norm_zero] at hsum_pos
  norm_num at hsum_pos

/-- Boundary observability inequality for the linear Kawahara semigroup on `(0, T)` for every
`|α| < 1` and `T > 0`. -/
theorem observability_inequality {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ u₀ : L2Space,
        (1 / 2) * (∫ t in Set.Ioo 0 T,
          ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) ≤
          c₁ * ‖boundaryTraceZeroXX α hα T hT u₀‖ ^ 2 := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ u : L2Space,
      ((n : ℝ) + 1) * ‖boundaryTraceZeroXX α hα T hT u‖ ^ 2 <
        (1 / 2) * ‖orbitL2L2 α hα T hT u‖ ^ 2 := by
    intro n
    obtain ⟨u, hu⟩ := hno ((n : ℝ) + 1) (by positivity)
    refine ⟨u, ?_⟩
    rwa [← norm_orbitL2L2_sq hα hT u] at hu
  choose u hu using hex
  have horb_pos : ∀ n, 0 < ‖orbitL2L2 α hα T hT (u n)‖ := fun n ↦ by
    by_contra hle
    have hz : ‖orbitL2L2 α hα T hT (u n)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hlt := hu n
    rw [hz, zero_pow two_ne_zero, mul_zero] at hlt
    have hnonneg : 0 ≤ ((n : ℝ) + 1) * ‖boundaryTraceZeroXX α hα T hT (u n)‖ ^ 2 := by positivity
    linarith
  let v : ℕ → L2Space := fun n ↦ (‖orbitL2L2 α hα T hT (u n)‖)⁻¹ • u n
  have hv_orb : ∀ n, ‖orbitL2L2 α hα T hT (v n)‖ = 1 := fun n ↦ by
    dsimp [v]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (horb_pos n).ne']
  have hv_tr_sq : ∀ n, ‖boundaryTraceZeroXX α hα T hT (v n)‖ ^ 2 < 1 / (2 * ((n : ℝ) + 1)) :=
    fun n ↦ by
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have horb_ne : ‖orbitL2L2 α hα T hT (u n)‖ ≠ 0 := (horb_pos n).ne'
      dsimp [v]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
        inv_mul_eq_div, div_lt_div_iff₀ (sq_pos_of_pos (horb_pos n)) (by positivity)]
      linarith [hu n]
  let M : ℝ := Real.sqrt (1 / T + (1 - α ^ 2))
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hv_bound : ∀ n, ‖v n‖ ≤ M := fun n ↦ by
    have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
    have hweak := proposition_A_1_weak_observability hα hT (v n)
    rw [← norm_orbitL2L2_sq hα hT (v n), hv_orb n, one_pow, mul_one] at hweak
    have htr_le : ‖boundaryTraceZeroXX α hα T hT (v n)‖ ^ 2 ≤ 1 := by
      have hlt := hv_tr_sq n
      have hle1 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hlt.le.trans hle1
    have hsq : ‖v n‖ ^ 2 ≤ 1 / T + (1 - α ^ 2) := by
      have hmul : ((1 - α ^ 2) / 2) * ‖boundaryTraceZeroXX α hα T hT (v n)‖ ^ 2 ≤
          (1 - α ^ 2) / 2 := by nlinarith
      have h2 : (1 / 2 : ℝ) * ‖v n‖ ^ 2 ≤ 1 / (2 * T) + (1 - α ^ 2) / 2 :=
        hweak.trans (by linarith)
      have hTne : T ≠ 0 := hT.ne'
      have hrew : 1 / (2 * T) + (1 - α ^ 2) / 2 = (1 / 2) * (1 / T + (1 - α ^ 2)) := by
        field_simp [hTne]
      rw [hrew] at h2
      linarith
    refine le_of_pow_le_pow_left₀ two_ne_zero hM_nonneg ?_
    rwa [Real.sq_sqrt (by positivity)]
  obtain ⟨_, φ, hφ_mono, hφ_tend⟩ :=
    exists_subseq_tendsto_orbitL2L2 hα hT hM_nonneg hv_bound
  have hcauchy_orb : CauchySeq (fun k ↦ orbitL2L2 α hα T hT (v (φ k))) := hφ_tend.cauchySeq
  have htr_tend0 : Filter.Tendsto (fun n ↦ ‖boundaryTraceZeroXX α hα T hT (v n)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ (hv_tr_sq n).le) ?_
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop two_pos)
  have htr_sub_tend0 : Filter.Tendsto (fun k ↦ ‖boundaryTraceZeroXX α hα T hT (v (φ k))‖)
      atTop (𝓝 0) := by
    have hsq := htr_tend0.comp hφ_mono.tendsto_atTop
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr fun k ↦
      Real.sqrt_sq (norm_nonneg _)
  have hcauchy_v : CauchySeq (v ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
    let δ1 : ℝ := Real.sqrt (T * ε ^ 2 / 2)
    have hδ1_pos : 0 < δ1 := Real.sqrt_pos.mpr (by positivity)
    let δ2 : ℝ := Real.sqrt (ε ^ 2 / (8 * (1 - α ^ 2)))
    have hδ2_pos : 0 < δ2 := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨K1, hK1⟩ := Metric.cauchySeq_iff.mp hcauchy_orb δ1 hδ1_pos
    obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp htr_sub_tend0 δ2 hδ2_pos
    refine ⟨max K1 K2, fun k hk l hl ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm]
    let diff := v (φ k) - v (φ l)
    have hweak := proposition_A_1_weak_observability hα hT diff
    rw [← norm_orbitL2L2_sq hα hT diff] at hweak
    have horb_lt : ‖orbitL2L2 α hα T hT diff‖ < δ1 := by
      simpa only [dist_eq_norm, ← map_sub] using
        hK1 k ((le_max_left _ _).trans hk) l ((le_max_left _ _).trans hl)
    have horb_sq : ‖orbitL2L2 α hα T hT diff‖ ^ 2 < T * ε ^ 2 / 2 := by
      have hsq := pow_lt_pow_left₀ horb_lt (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have htk : ‖boundaryTraceZeroXX α hα T hT (v (φ k))‖ < δ2 := by
      simpa only [Real.dist_eq, sub_zero, abs_norm] using hK2 k ((le_max_right _ _).trans hk)
    have htl : ‖boundaryTraceZeroXX α hα T hT (v (φ l))‖ < δ2 := by
      simpa only [Real.dist_eq, sub_zero, abs_norm] using hK2 l ((le_max_right _ _).trans hl)
    have htr_diff : ‖boundaryTraceZeroXX α hα T hT diff‖ < 2 * δ2 := by
      calc ‖boundaryTraceZeroXX α hα T hT (v (φ k) - v (φ l))‖
          = ‖boundaryTraceZeroXX α hα T hT (v (φ k)) - boundaryTraceZeroXX α hα T hT (v (φ l))‖ :=
            congrArg norm (map_sub _ _ _)
        _ ≤ ‖boundaryTraceZeroXX α hα T hT (v (φ k))‖ +
              ‖boundaryTraceZeroXX α hα T hT (v (φ l))‖ := norm_sub_le _ _
        _ < δ2 + δ2 := add_lt_add htk htl
        _ = 2 * δ2 := by ring
    have htr_sq : ‖boundaryTraceZeroXX α hα T hT diff‖ ^ 2 < ε ^ 2 / (2 * (1 - α ^ 2)) := by
      have hsq := pow_lt_pow_left₀ htr_diff (norm_nonneg _) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hrew : (2 : ℝ) ^ 2 * (ε ^ 2 / (8 * (1 - α ^ 2))) = ε ^ 2 / (2 * (1 - α ^ 2)) := by
        field_simp [h1α.ne']; ring
      rwa [hrew] at hsq
    have h1 : (1 / (2 * T)) * ‖orbitL2L2 α hα T hT diff‖ ^ 2 < ε ^ 2 / 4 := by
      have hpos : 0 < 1 / (2 * T) := by positivity
      have hm := mul_lt_mul_of_pos_left horb_sq hpos
      have hrew : (1 / (2 * T)) * (T * ε ^ 2 / 2) = ε ^ 2 / 4 := by
        field_simp [hT.ne']; ring
      rwa [hrew] at hm
    have h2 : ((1 - α ^ 2) / 2) * ‖boundaryTraceZeroXX α hα T hT diff‖ ^ 2 < ε ^ 2 / 4 := by
      have hpos : 0 < (1 - α ^ 2) / 2 := by positivity
      have hm := mul_lt_mul_of_pos_left htr_sq hpos
      have hrew : ((1 - α ^ 2) / 2) * (ε ^ 2 / (2 * (1 - α ^ 2))) = ε ^ 2 / 4 := by
        field_simp [h1α.ne']; ring
      rwa [hrew] at hm
    have hdiff_sq : ‖diff‖ ^ 2 < ε ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdiff_sq
  obtain ⟨v₀, hv₀_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_v
  have hv₀_orb : ‖orbitL2L2 α hα T hT v₀‖ = 1 := by
    have ht1 : Filter.Tendsto (fun k ↦ ‖orbitL2L2 α hα T hT (v (φ k))‖) atTop
        (𝓝 ‖orbitL2L2 α hα T hT v₀‖) :=
      (continuous_norm.comp (orbitL2L2 α hα T hT).continuous).tendsto v₀ |>.comp hv₀_tend
    have ht2 : Filter.Tendsto (fun k ↦ ‖orbitL2L2 α hα T hT (v (φ k))‖) atTop (𝓝 1) := by
      simpa only [hv_orb] using tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hv₀_tr : ‖boundaryTraceZeroXX α hα T hT v₀‖ = 0 := by
    have ht1 : Filter.Tendsto (fun k ↦ ‖boundaryTraceZeroXX α hα T hT (v (φ k))‖) atTop
        (𝓝 ‖boundaryTraceZeroXX α hα T hT v₀‖) :=
      ((continuous_norm.comp (boundaryTraceZeroXX α hα T hT).continuous).tendsto v₀).comp
        hv₀_tend
    exact tendsto_nhds_unique ht1 htr_sub_tend0
  have hv₀_mem : v₀ ∈ nullTraceSubmodule α hα T hT :=
    (mem_nullTraceSubmodule_iff hα hT v₀).mpr (norm_eq_zero.mp hv₀_tr)
  rw [nullTraceSubmodule_eq_bot hα hT, Submodule.mem_bot] at hv₀_mem
  rw [hv₀_mem, map_zero, norm_zero] at hv₀_orb
  norm_num at hv₀_orb

/-! ### 4. Exponential energy decay and `L²(I)` semigroup decay -/

private def obsConstOne (α : ℝ) (hα : |α| < 1) : ℝ :=
  (observability_inequality hα zero_lt_one).choose

private lemma obsConstOne_pos {α : ℝ} (hα : |α| < 1) : 0 < obsConstOne α hα :=
  (observability_inequality hα zero_lt_one).choose_spec.1

private lemma obsConstOne_spec {α : ℝ} (hα : |α| < 1) (u₀ : L2Space) :
    (1 / 2) * (∫ t in Set.Ioo (0 : ℝ) 1,
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2) ≤
      obsConstOne α hα * ‖boundaryTraceZeroXX α hα 1 zero_lt_one u₀‖ ^ 2 :=
  (observability_inequality hα zero_lt_one).choose_spec.2 u₀

private def energyDampingRatioConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  2 * obsConstOne α hα / (1 - α ^ 2) + 1

private lemma energyDampingRatioConst_pos {α : ℝ} (hα : |α| < 1) :
    0 < energyDampingRatioConst α hα := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  have hc1 : 0 < obsConstOne α hα := obsConstOne_pos hα
  dsimp [energyDampingRatioConst]
  positivity

private def energyGamma (α : ℝ) (hα : |α| < 1) : ℝ :=
  energyDampingRatioConst α hα / (1 + energyDampingRatioConst α hα)

private lemma energyGamma_pos {α : ℝ} (hα : |α| < 1) : 0 < energyGamma α hα := by
  have hK := energyDampingRatioConst_pos hα
  dsimp [energyGamma]
  positivity

private lemma energyGamma_lt_one {α : ℝ} (hα : |α| < 1) : energyGamma α hα < 1 := by
  have hK := energyDampingRatioConst_pos hα
  dsimp [energyGamma]
  rw [div_lt_one (by positivity)]
  linarith

private lemma kawaharaEnergy_one_le {α : ℝ} (hα : |α| < 1) (u₀ : L2Space) :
    kawaharaEnergy α hα u₀ 1 ≤ energyGamma α hα * kawaharaEnergy α hα u₀ 0 := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  have hweak := proposition_A_1_weak_observability hα zero_lt_one u₀
  have hobs := obsConstOne_spec hα u₀
  have h0_le : kawaharaEnergy α hα u₀ 0 ≤
      (obsConstOne α hα + (1 - α ^ 2) / 2) *
        ‖boundaryTraceZeroXX α hα 1 zero_lt_one u₀‖ ^ 2 := by
    rw [kawaharaEnergy_zero]
    rw [mul_one] at hweak
    linarith
  have hdiss : kawaharaEnergy α hα u₀ 0 - kawaharaEnergy α hα u₀ 1 =
      ((1 - α ^ 2) / 2) * ‖boundaryTraceZeroXX α hα 1 zero_lt_one u₀‖ ^ 2 := by
    rw [kawaharaEnergy_zero, kawaharaEnergy_apply]
    have he := energy_identity_l2 hα zero_lt_one u₀
    linarith
  have hK_eq : obsConstOne α hα + (1 - α ^ 2) / 2 =
      energyDampingRatioConst α hα * ((1 - α ^ 2) / 2) := by
    dsimp [energyDampingRatioConst]
    field_simp [h1α.ne']
  have hE0_le : kawaharaEnergy α hα u₀ 0 ≤
      energyDampingRatioConst α hα * (kawaharaEnergy α hα u₀ 0 - kawaharaEnergy α hα u₀ 1) := by
    rw [hK_eq, mul_assoc, ← hdiss] at h0_le
    exact h0_le
  have hE1_le_E0 : kawaharaEnergy α hα u₀ 1 ≤ kawaharaEnergy α hα u₀ 0 := by
    rw [kawaharaEnergy_apply, kawaharaEnergy_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (proposition_2_2_contraction hα zero_le_one u₀) 2)
      (by positivity)
  have h1K : (1 + energyDampingRatioConst α hα) * kawaharaEnergy α hα u₀ 1 ≤
      energyDampingRatioConst α hα * kawaharaEnergy α hα u₀ 0 := by
    linarith
  have hpos : 0 < 1 + energyDampingRatioConst α hα := by
    linarith [energyDampingRatioConst_pos hα]
  dsimp [energyGamma]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

private lemma kawaharaEnergy_nat_le {α : ℝ} (hα : |α| < 1) (u₀ : L2Space) :
    ∀ n : ℕ, kawaharaEnergy α hα u₀ (n : ℝ) ≤
      (energyGamma α hα) ^ n * kawaharaEnergy α hα u₀ 0
  | 0 => by simp
  | n + 1 => by
      let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
      have hstep : kawaharaEnergy α hα u₀ ((n + 1 : ℕ) : ℝ) =
          kawaharaEnergy α hα (S.realOperator (n : ℝ) u₀) 1 := by
        rw [kawaharaEnergy_apply, kawaharaEnergy_apply, Nat.cast_add, Nat.cast_one, add_comm,
          S.realOperator_add_apply 1 (n : ℝ) zero_le_one (Nat.cast_nonneg n) u₀]
      have h1 := kawaharaEnergy_one_le hα (S.realOperator (n : ℝ) u₀)
      rw [kawaharaEnergy_zero, ← kawaharaEnergy_apply] at h1
      calc kawaharaEnergy α hα u₀ ((n + 1 : ℕ) : ℝ)
          ≤ energyGamma α hα * kawaharaEnergy α hα u₀ (n : ℝ) := hstep ▸ h1
        _ ≤ energyGamma α hα * ((energyGamma α hα) ^ n * kawaharaEnergy α hα u₀ 0) :=
            mul_le_mul_of_nonneg_left (kawaharaEnergy_nat_le hα u₀ n) (energyGamma_pos hα).le
        _ = (energyGamma α hα) ^ (n + 1) * kawaharaEnergy α hα u₀ 0 := by
            rw [pow_succ', mul_assoc]

private def energyDecayRate (α : ℝ) (hα : |α| < 1) : ℝ :=
  Real.log (1 + 1 / energyDampingRatioConst α hα)

private lemma energyDecayRate_pos {α : ℝ} (hα : |α| < 1) :
    0 < energyDecayRate α hα := by
  have hK := energyDampingRatioConst_pos hα
  exact Real.log_pos (by linarith [div_pos zero_lt_one hK])

private lemma exp_neg_energyDecayRate {α : ℝ} (hα : |α| < 1) :
    Real.exp (-energyDecayRate α hα) = energyGamma α hα := by
  have hK := energyDampingRatioConst_pos hα
  have harg : 0 < 1 + 1 / energyDampingRatioConst α hα := by positivity
  rw [Real.exp_neg, energyDecayRate, Real.exp_log harg, energyGamma]
  field_simp [hK.ne']
  ring

private lemma kawaharaEnergy_le_exp_bound {α : ℝ} (hα : |α| < 1) (u₀ : L2Space) {t : ℝ}
    (ht : 0 ≤ t) :
    kawaharaEnergy α hα u₀ t ≤
      (1 / (2 * energyGamma α hα)) * ‖u₀‖ ^ 2 *
        Real.exp (-energyDecayRate α hα * t) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let n : ℕ := ⌊t⌋₊
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmono : kawaharaEnergy α hα u₀ t ≤ kawaharaEnergy α hα u₀ (n : ℝ) := by
    rw [kawaharaEnergy_apply, kawaharaEnergy_apply]
    have hsplit :
        S.realOperator t u₀ = S.realOperator (t - (n : ℝ)) (S.realOperator (n : ℝ) u₀) := by
      rw [← S.realOperator_add_apply (t - (n : ℝ)) (n : ℝ) (sub_nonneg.mpr hn_le)
        (Nat.cast_nonneg n) u₀, sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (proposition_2_2_contraction hα (sub_nonneg.mpr hn_le) _) 2) (by positivity)
  have hpow_exp : (energyGamma α hα) ^ n = Real.exp (-energyDecayRate α hα * (n : ℝ)) := by
    rw [← exp_neg_energyDecayRate hα, ← Real.exp_nat_mul, mul_comm]
  have hexp_le : Real.exp (-energyDecayRate α hα * (n : ℝ)) ≤
      (1 / energyGamma α hα) * Real.exp (-energyDecayRate α hα * t) := by
    have hγ_inv : 1 / energyGamma α hα = Real.exp (energyDecayRate α hα) := by
      rw [← exp_neg_energyDecayRate hα, one_div, ← Real.exp_neg, neg_neg]
    rw [hγ_inv, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hμ := energyDecayRate_pos hα
    nlinarith
  have hnat := kawaharaEnergy_nat_le hα u₀ n
  rw [hpow_exp, kawaharaEnergy_zero] at hnat
  calc kawaharaEnergy α hα u₀ t
      ≤ Real.exp (-energyDecayRate α hα * (n : ℝ)) * ((1 / 2) * ‖u₀‖ ^ 2) :=
        hmono.trans hnat
    _ ≤ ((1 / energyGamma α hα) * Real.exp (-energyDecayRate α hα * t)) *
          ((1 / 2) * ‖u₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (1 / (2 * energyGamma α hα)) * ‖u₀‖ ^ 2 *
          Real.exp (-energyDecayRate α hα * t) := by ring

/-- Exponential decay of the linear Kawahara energy `E(t) = (1 / 2) ‖S(t) u₀‖²` for `|α| < 1`. -/
theorem theorem_A_2_energy_decay {α : ℝ} (hα : |α| < 1) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
      ∀ (u₀ : L2Space) (t : ℝ), 0 ≤ t →
        kawaharaEnergy α hα u₀ t ≤ C * ‖u₀‖ ^ 2 * Real.exp (-μ * t) :=
  ⟨1 / (2 * energyGamma α hα), energyDecayRate α hα,
    by have := energyGamma_pos hα; positivity,
    energyDecayRate_pos hα,
    fun u₀ _ ht ↦ kawaharaEnergy_le_exp_bound hα u₀ ht⟩

/-- Canonical exponential `L²(I)` decay rate `ω > 0` of the linear Kawahara semigroup for
`|α| < 1`. -/
def kawaharaDecayRate (α : ℝ) (hα : |α| < 1) : ℝ :=
  energyDecayRate α hα / 2

/-- Positivity of `kawaharaDecayRate`. -/
theorem kawaharaDecayRate_pos {α : ℝ} (hα : |α| < 1) : 0 < kawaharaDecayRate α hα :=
  half_pos (energyDecayRate_pos hα)

/-- Canonical `L²(I)` exponential decay prefactor `C > 0` of the linear Kawahara semigroup for
`|α| < 1`. -/
def kawaharaL2DecayConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  1 / Real.sqrt (energyGamma α hα)

/-- Positivity of `kawaharaL2DecayConst`. -/
theorem kawaharaL2DecayConst_pos {α : ℝ} (hα : |α| < 1) : 0 < kawaharaL2DecayConst α hα := by
  have hγ := energyGamma_pos hα
  dsimp [kawaharaL2DecayConst]
  positivity

/-- Uniform exponential `L²(I)` decay bound for the linear Kawahara semigroup with canonical
constants `kawaharaL2DecayConst` and `kawaharaDecayRate`. -/
theorem norm_kawaharaSemigroup_le_exp {α : ℝ} (hα : |α| < 1) (u₀ : L2Space) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ≤
      kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) * ‖u₀‖ := by
  have hγ := energyGamma_pos hα
  have hE := kawaharaEnergy_le_exp_bound hα u₀ ht
  rw [kawaharaEnergy_apply] at hE
  refine le_of_pow_le_pow_left₀ two_ne_zero (by
    have := kawaharaL2DecayConst_pos hα
    positivity) ?_
  have hsq : (kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) * ‖u₀‖) ^ 2 =
      (1 / energyGamma α hα) * ‖u₀‖ ^ 2 * Real.exp (-energyDecayRate α hα * t) := by
    rw [mul_pow, mul_pow, kawaharaL2DecayConst, div_pow, one_pow, Real.sq_sqrt hγ.le,
      ← Real.exp_nat_mul, kawaharaDecayRate]
    have hexp_eq : ((2 : ℕ) : ℝ) * (-(energyDecayRate α hα / 2) * t) =
        -energyDecayRate α hα * t := by push_cast; ring
    rw [hexp_eq]
    ring
  rw [hsq]
  have h2 : ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ^ 2 ≤
      2 * ((1 / (2 * energyGamma α hα)) * ‖u₀‖ ^ 2 *
        Real.exp (-energyDecayRate α hα * t)) := by linarith
  have hrew : 2 * ((1 / (2 * energyGamma α hα)) * ‖u₀‖ ^ 2 *
        Real.exp (-energyDecayRate α hα * t)) =
      (1 / energyGamma α hα) * ‖u₀‖ ^ 2 * Real.exp (-energyDecayRate α hα * t) := by
    field_simp [hγ.ne']
  rwa [hrew] at h2

/-- Exponential `L²(I)` decay of the linear Kawahara contraction semigroup for `|α| < 1`. -/
theorem proposition_2_3_l2_decay {α : ℝ} (hα : |α| < 1) :
    ∃ ω C : ℝ, 0 < ω ∧ 0 < C ∧
      ∀ (u₀ : L2Space) (t : ℝ), 0 ≤ t →
        ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀‖ ≤
          C * Real.exp (-ω * t) * ‖u₀‖ :=
  ⟨kawaharaDecayRate α hα, kawaharaL2DecayConst α hα,
    kawaharaDecayRate_pos hα, kawaharaL2DecayConst_pos hα,
    fun u₀ _ ht ↦ norm_kawaharaSemigroup_le_exp hα u₀ ht⟩

end Papers.arxiv_2205_12200
