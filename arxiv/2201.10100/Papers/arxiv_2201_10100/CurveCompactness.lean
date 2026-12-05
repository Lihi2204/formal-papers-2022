module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Papers.arxiv_2201_10100.Defs

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Repaired Constant-Speed Curve Compactness and Boundary-to-Domain Convergence

Sharp repaired compactness theorems for constant-speed curves in compact sets (Arzelà–Ascoli
$C^\alpha$ compactness and Helly derivative-BV compactness with $L^p$ velocity convergence and
weak-$*$ Stieltjes second-derivative vector-measure convergence), together with uniform boundary
parameterization to Hausdorff boundary convergence and indicator $L^p$ convergence
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `exists_subseq_constantSpeed_tendsto_holder`
- `exists_subseq_constantSpeed_bvDeriv_tendsto`,
  `exists_subseq_constantSpeed_bvDerivWithin_tendsto`
- `tendsto_hausdorffDist_frontier_of_uniform_param`,
  `tendsto_indicator_Lp_of_tendsto_hausdorffDist_frontier`

## Source correspondence

- Section 3 (repaired Lemma , lines 709–724; Remark
  , lines 726–744)

## Formalization Notes

- Lemma 3.1 (, lines 709–724) is repaired here by extracting a
  strictly increasing subsequence `φ` and bounding `eVariationOn (v n) (Set.Icc 0 1) ≤ V` (see
  `CurveCounterexamples` and `README.md#formalization-notes`, Item 1).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 3. General Subsequential $C^\alpha$ Compactness of Constant-Speed Curves -/

/-- **Subsequential $C^\alpha$ compactness of constant-speed curves in a compact set**: without any
derivative-variation hypothesis, any sequence of curves `γ n : ℝ → E` into a compact set
`K ⊆ E` having constant speed `l n ≤ L_max` on `Set.Icc 0 1` admits a subsequence `φ` and an
`L_max`-Lipschitz limit curve `γ₀` into `K` such that `γ (φ k) → γ₀` uniformly on `Set.Icc 0 1`
and in `eHolderNorm α` for every `α < 1`. -/
theorem exists_subseq_constantSpeed_tendsto_holder {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {γ : ℕ → ℝ → E} {l : ℕ → ℝ≥0} {L_max : ℝ≥0}
    (hmaps : ∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K)
    (hspeed : ∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) (l n))
    (hlen : ∀ n, l n ≤ L_max) :
    ∃ (φ : ℕ → ℕ) (γ₀ : ℝ → E), StrictMono φ ∧ Set.MapsTo γ₀ (Set.Icc 0 1) K ∧
      LipschitzOnWith L_max γ₀ (Set.Icc 0 1) ∧
      (∀ k, BddAbove ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1)) ∧
      Filter.Tendsto (fun k ↦ sSup ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1))
        Filter.atTop (𝓝 0) ∧
      ∀ α : ℝ≥0, α < 1 →
        Filter.Tendsto (fun k ↦ eHolderNorm α (fun t : Set.Icc (0 : ℝ) 1 ↦ γ (φ k) t - γ₀ t))
          Filter.atTop (𝓝 0) := by
  let I := Set.Icc (0 : ℝ) 1
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hlip : ∀ n, LipschitzOnWith L_max (γ n) I := fun n ↦
    (hspeed n).lipschitzOnWith.weaken (hlen n)
  let F : ℕ → I →ᵇ E := fun n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t : I ↦ γ n t.1, continuousOn_iff_continuous_domRestrict.mp (hlip n).continuousOn⟩
  let A : Set (I →ᵇ E) := Set.range F
  have hin_K : ∀ (f : I →ᵇ E) (t : I), f ∈ A → f t ∈ K := by
    rintro _ t ⟨n, rfl⟩; exact hmaps n t.2
  have hequi : Equicontinuous ((↑) : A → I → E) := fun x ↦
    Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ Metric.eventually_nhds_iff.mpr
      ⟨ε / ((L_max : ℝ) + 1), by positivity, fun y hy ⟨_, ⟨n, rfl⟩⟩ ↦ by
        calc
          dist (F n x) (F n y) ≤ (L_max : ℝ) * dist x y := (hlip n).dist_le_mul x.1 x.2 y.1 y.2
          _ = (L_max : ℝ) * dist y x := by rw [dist_comm]
          _ ≤ (L_max : ℝ) * (ε / ((L_max : ℝ) + 1)) := by gcongr
          _ < ((L_max : ℝ) + 1) * (ε / ((L_max : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  obtain ⟨F₀, -, φ, hφ, hF_lim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli K hK A hin_K hequi).isSeqCompact
      fun n ↦ subset_closure ⟨n, rfl⟩
  let cl : ℝ → I := fun t ↦
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γ₀ : ℝ → E := fun t ↦ F₀ (cl t)
  have hγ₀_eq : ∀ (t : ℝ) (ht : t ∈ I), γ₀ t = F₀ ⟨t, ht⟩ := fun t ht ↦
    congrArg F₀ (Subtype.ext (by simp [cl, min_eq_right ht.2, max_eq_right ht.1]))
  have hdist_zero : Tendsto (fun k ↦ dist (F (φ k)) F₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hF_lim
  have hpt : ∀ (t : ℝ) (ht : t ∈ I), Tendsto (fun k ↦ γ (φ k) t) atTop (𝓝 (γ₀ t)) := fun t ht ↦ by
    rw [hγ₀_eq t ht, tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_zero
      (fun _ ↦ dist_nonneg) fun k ↦
        BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := F₀) ⟨t, ht⟩
  have hγ₀_maps : Set.MapsTo γ₀ I K := fun t ht ↦
    hK.isClosed.mem_of_tendsto (hpt t ht) (Eventually.of_forall fun k ↦ hmaps (φ k) ht)
  have hγ₀_lip : LipschitzOnWith L_max γ₀ I := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    le_of_tendsto ((hpt x hx).dist (hpt y hy))
      (Eventually.of_forall fun k ↦ (hlip (φ k)).dist_le_mul x hx y hy)
  have hbdd : ∀ k, BddAbove ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' I) := fun k ↦
    (isCompact_Icc.image_of_continuousOn
      (((hlip (φ k)).continuousOn.sub hγ₀_lip.continuousOn).norm)).bddAbove
  have hsup_tend : Tendsto (fun k ↦ sSup ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' I)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_zero
      (fun k ↦ (norm_nonneg _).trans (le_csSup (hbdd k) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩))
      fun k ↦ csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hγ₀_eq t ht, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := F₀) ⟨t, ht⟩
  refine ⟨φ, γ₀, hφ, hγ₀_maps, hγ₀_lip, hbdd, hsup_tend, fun α hα ↦ ?_⟩
  let u : ℕ → I → E := fun k t ↦ γ (φ k) t.1 - γ₀ t.1
  have hu_lip : ∀ k, HolderWith (2 * L_max) 1 (u k) := fun k ↦ by
    rw [holderWith_one]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc
      dist (u k x) (u k y) = ‖(γ (φ k) x.1 - γ (φ k) y.1) - (γ₀ x.1 - γ₀ y.1)‖ := by
        dsimp [u]; rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖γ (φ k) x.1 - γ (φ k) y.1‖ + ‖γ₀ x.1 - γ₀ y.1‖ := norm_sub_le _ _
      _ ≤ (L_max : ℝ) * dist x y + (L_max : ℝ) * dist x y := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact add_le_add ((hlip (φ k)).dist_le_mul x.1 x.2 y.1 y.2)
          (hγ₀_lip.dist_le_mul x.1 x.2 y.1 y.2)
      _ = ↑(2 * L_max) * dist x y := by push_cast; ring
  have hu_zero : ∀ k, HolderWith (2 * nndist (F (φ k)) F₀) 0 (u k) := fun k x y ↦ by
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_nndist, ENNReal.coe_le_coe]
    rw [← NNReal.coe_le_coe]
    have hbd : ∀ z : I, ‖u k z‖ ≤ dist (F (φ k)) F₀ := fun z ↦ by
      dsimp [u]; rw [hγ₀_eq z.1 z.2, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := F₀) z
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hbd x) (hbd y)).trans_eq
      (by push_cast; ring))
  set β : ℝ≥0 := 1 - α
  have hβ_pos : 0 < (β : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hα)
  have hholder_le : ∀ k, eHolderNorm α (u k) ≤
      ↑((2 * L_max) ^ (α : ℝ) * (2 * nndist (F (φ k)) F₀) ^ (β : ℝ)) := fun k ↦ by
    have hint := (hu_lip k).interpolate (hu_zero k) (add_tsub_cancel_of_le hα.le)
    rw [show 1 * α + 0 * β = α by simp] at hint; exact hint.eHolderNorm_le
  have hnnd : Tendsto (fun k ↦ 2 * nndist (F (φ k)) F₀) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ nndist (F (φ k)) F₀) atTop (𝓝 0) := by
      rwa [← NNReal.tendsto_coe, NNReal.coe_zero]
    simpa using tendsto_const_nhds.mul h0
  have hrpow : Tendsto (fun k ↦ (2 * nndist (F (φ k)) F₀) ^ (β : ℝ)) atTop (𝓝 0) := by
    rw [← NNReal.zero_rpow hβ_pos.ne']
    exact ((NNReal.continuous_rpow_const hβ_pos.le).tendsto 0).comp hnnd
  have hlim_rhs : Tendsto
      (fun k ↦ (((2 * L_max) ^ (α : ℝ) * (2 * nndist (F (φ k)) F₀) ^ (β : ℝ) : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ (2 * L_max) ^ (α : ℝ) * (2 * nndist (F (φ k)) F₀) ^ (β : ℝ))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hrpow
    rw [← ENNReal.coe_zero]; exact (ENNReal.continuous_coe.tendsto 0).comp hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ bot_le) hholder_le

/-! ### 4. Repaired Curve Compactness under Uniform Derivative Bounded Variation -/

section RepairedCurveCompactness

private lemma norm_hasDerivAt_le_of_lipschitzOnWith {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {v : E} {L : ℝ≥0} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hlip : LipschitzOnWith L f (Set.Icc 0 1))
    (hd : HasDerivAt f v t) : ‖v‖ ≤ L := by
  refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht.2))] with h hh_pos hh_lt
  have hh0 : 0 < h := mem_Ioi.mp hh_pos
  have hth_mem : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [mem_Iio.mp hh_lt]⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le), ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (hlip.dist_le_mul _ hth_mem _ (Ioo_subset_Icc_self ht))
    (inv_nonneg.mpr hh0.le)).trans_eq ?_
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]; field_simp [hh0.ne']

private lemma norm_le_of_ae_hasDerivAt_of_eVariationOn_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f v : ℝ → E} {L V : ℝ≥0}
    (hlip : LipschitzOnWith L f (Set.Icc 0 1))
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), HasDerivAt f (v t) t)
    (hvar : eVariationOn v (Set.Icc 0 1) ≤ V) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖v s‖ ≤ (L : ℝ) + V := by
  have : Filter.NeBot (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [ae_neBot]; intro h0
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0; simp [Real.volume_Ioo] at h1
  obtain ⟨t₀, ht₀_mem, ht₀_deriv⟩ := ((ae_restrict_mem measurableSet_Ioo).and hderiv).exists
  have ht₀_norm : ‖v t₀‖ ≤ L := norm_hasDerivAt_le_of_lipschitzOnWith ht₀_mem hlip ht₀_deriv
  have hbv : BoundedVariationOn v (Set.Icc 0 1) := ne_top_of_le_ne_top ENNReal.coe_ne_top hvar
  have htoReal : (eVariationOn v (Set.Icc 0 1)).toReal ≤ V :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top hvar).trans_eq (ENNReal.coe_toReal V)
  intro s hs
  have hdist : ‖v s - v t₀‖ ≤ V := by
    rw [← dist_eq_norm]; exact (hbv.dist_le hs (Ioo_subset_Icc_self ht₀_mem)).trans htoReal
  calc
    ‖v s‖ = ‖(v s - v t₀) + v t₀‖ := by abel_nf
    _ ≤ ‖v s - v t₀‖ + ‖v t₀‖ := norm_add_le _ _
    _ ≤ (L : ℝ) + V := by linarith

private lemma eVariationOn_clamp_le {E : Type*} [PseudoEMetricSpace E] (v : ℝ → E) :
    eVariationOn (fun t ↦ v (max 0 (min 1 t))) Set.univ ≤ eVariationOn v (Set.Icc 0 1) :=
  eVariationOn.comp_le_of_monotoneOn v (fun t ↦ max 0 (min 1 t))
    (fun _ _ _ _ hxy ↦ max_le_max_left 0 (min_le_min_left 1 hxy))
    fun _ _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma boundedVariationOn_clamp_univ {E : Type*} [PseudoEMetricSpace E] {v : ℝ → E}
    {V : ℝ≥0} (hvar : eVariationOn v (Set.Icc 0 1) ≤ V) :
    BoundedVariationOn (fun t ↦ v (max 0 (min 1 t))) Set.univ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top ((eVariationOn_clamp_le v).trans hvar)

private lemma intervalIntegral_eq_sub_of_lipschitz_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ v : ℝ → E} {L V : ℝ≥0} (hlip : LipschitzOnWith L γ (Set.Icc 0 1))
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), HasDerivAt γ (v t) t)
    (hvar : eVariationOn v (Set.Icc 0 1) ≤ V) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, v t = γ x - γ 0 := by
  rcases hx.1.eq_or_lt with rfl | _
  · simp
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have hbv : BoundedVariationOn v (Set.Icc 0 1) := ne_top_of_le_ne_top ENNReal.coe_ne_top hvar
  have hint_v : IntervalIntegrable v volume 0 x :=
    hbv.intervalIntegrable (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  refine e.injective (funext fun i ↦ ?_)
  let Li : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  change Li (∫ t in (0 : ℝ)..x, v t) = Li (γ x - γ 0)
  rw [← Li.intervalIntegral_comp_comm hint_v, map_sub]
  have hlip_sub : LipschitzOnWith L γ (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]; exact hlip.mono (Icc_subset_Icc_right hx.2)
  have hcomp_ac : AbsolutelyContinuousOnInterval (Li ∘ γ) 0 x :=
    Li.lipschitzWith.comp_absolutelyContinuousOnInterval hlip_sub.absolutelyContinuousOnInterval
  change ∫ t in (0 : ℝ)..x, Li (v t) = (Li ∘ γ) x - (Li ∘ γ) 0
  rw [← hcomp_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hsingleton : ∀ᵐ t ∂volume, t ≠ x := by simp [ae_iff]
  rw [ae_restrict_iff' measurableSet_Ioo] at hderiv
  filter_upwards [hderiv, hsingleton] with t ht htx ht_uIoc
  rw [uIoc_of_le hx.1] at ht_uIoc
  exact ((Li.hasFDerivAt.comp_hasDerivAt t
    (ht ⟨ht_uIoc.1, (lt_of_le_of_ne ht_uIoc.2 htx).trans_le hx.2⟩)).deriv).symm

private lemma integral_secondDeriv_smul_eq_vectorMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ v : ℝ → E} {L V : ℝ≥0} (hlip : LipschitzOnWith L γ (Set.Icc 0 1))
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), HasDerivAt γ (v t) t)
    (hvar : eVariationOn v (Set.Icc 0 1) ≤ V)
    (hv : BoundedVariationOn (fun t ↦ v (max 0 (min 1 t))) Set.univ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : tsupport ψ ⊆ Set.Ioo 0 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ t = ∫ᵛ t, ψ t ∂•hv.vectorMeasure := by
  have hcψ : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
  have hdψ1 : ContDiff ℝ 1 (deriv ψ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hψ; exact hψ.2.2
  have hdψ_supp : tsupport (deriv ψ) ⊆ Set.Ioo 0 1 := tsupport_deriv_subset.trans hsupp
  have hdψ0 : deriv ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 ↦ (hdψ_supp h0).1.ne rfl
  have hdψ_one : deriv ψ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h1 ↦ (hdψ_supp h1).2.ne rfl
  have hibp_meas := hv.integral_deriv_smul_eq_neg_integral_vectorMeasure (hψ.of_le one_le_two) hcψ
  have hset_eq : (∫ t, deriv ψ t • v (max 0 (min 1 t))) =
      ∫ t in Set.Icc (0 : ℝ) 1, deriv ψ t • v t := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc 0 1)]
    · exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        rw [min_eq_right ht.2, max_eq_right ht.1]
    · intro t ht
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (Ioo_subset_Icc_self (hdψ_supp hm))]
  rw [hset_eq] at hibp_meas
  suffices hibp_ac : (∫ t in Set.Icc (0 : ℝ) 1, deriv ψ t • v t) =
      -∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ t from
    neg_inj.mp (hibp_ac.symm.trans hibp_meas)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have hbv : BoundedVariationOn v (Set.Icc 0 1) := ne_top_of_le_ne_top ENNReal.coe_ne_top hvar
  have hint_dv : IntervalIntegrable (fun t ↦ deriv ψ t • v t) volume 0 1 :=
    (hbv.intervalIntegrable (by rw [uIcc_of_le zero_le_one])).continuousOn_smul
      hdψ1.continuous.continuousOn
  have hint_d2γ : IntervalIntegrable (fun t ↦ deriv (deriv ψ) t • γ t) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (hdψ1.continuous_deriv le_rfl).continuousOn.smul hlip.continuousOn
  refine e.injective (funext fun i ↦ ?_)
  let Li : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  change Li (∫ t in (0 : ℝ)..1, deriv ψ t • v t) = Li (-∫ t in (0 : ℝ)..1, deriv (deriv ψ) t • γ t)
  rw [map_neg, ← Li.intervalIntegral_comp_comm hint_dv, ← Li.intervalIntegral_comp_comm hint_d2γ]
  have hlip_uIcc : LipschitzOnWith L γ (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hac_ibp := hdψ1.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
    (Li.lipschitzWith.comp_absolutelyContinuousOnInterval hlip_uIcc.absolutelyContinuousOnInterval)
  rw [hdψ_one, hdψ0, zero_mul, zero_mul, sub_self, zero_sub] at hac_ibp
  have hlhs : (∫ t in (0 : ℝ)..1, Li (deriv ψ t • v t)) =
      ∫ t in (0 : ℝ)..1, deriv ψ t * deriv (Li ∘ γ) t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsingleton : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Ioo] at hderiv
    filter_upwards [hderiv, hsingleton] with t ht ht1 ht_uIoc
    rw [uIoc_of_le zero_le_one] at ht_uIoc
    rw [map_smul, smul_eq_mul,
      (Li.hasFDerivAt.comp_hasDerivAt t (ht ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 ht1⟩)).deriv]
  have hrhs : (∫ t in (0 : ℝ)..1, Li (deriv (deriv ψ) t • γ t)) =
      ∫ t in (0 : ℝ)..1, deriv (deriv ψ) t * (Li ∘ γ) t :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [Function.comp_apply]
  rw [hlhs, hrhs, hac_ibp]

/-- **Repaired curve compactness under uniform derivative bounded variation**: for curves `γ n` into
compact `K ⊆ E` with constant speed `l n ≤ L_max` on `Set.Icc 0 1`, a.e. derivative `v n` on
`Set.Ioo 0 1`, and `eVariationOn (v n) (Set.Icc 0 1) ≤ V`, a subsequence `φ` converges to an
`L_max`-Lipschitz curve `γ₀` into `K` with velocity `v₀` (`eVariationOn v₀ (Icc 0 1) ≤ V`) in `C^0`
and `eHolderNorm α` (`α < 1`), with `deriv (γ (φ k)) → deriv γ₀` in `L^p(0, 1; E)` (`0 < p`), and
weak-* convergence of the Stieltjes derivative vector measures on `Set.Ioo 0 1` together with
second-derivative integration by parts against `C^2` test functions. -/
theorem exists_subseq_constantSpeed_bvDeriv_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {γ v : ℕ → ℝ → E} {l : ℕ → ℝ≥0} {L_max V : ℝ≥0}
    (hmaps : ∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K)
    (hspeed : ∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) (l n))
    (hlen : ∀ n, l n ≤ L_max)
    (hderiv : ∀ n, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), HasDerivAt (γ n) (v n t) t)
    (hvar : ∀ n, eVariationOn (v n) (Set.Icc 0 1) ≤ V) :
    ∃ (φ : ℕ → ℕ) (γ₀ v₀ : ℝ → E)
      (hv_sub : ∀ n, BoundedVariationOn (fun t ↦ v n (max 0 (min 1 t))) Set.univ)
      (hv₀ : BoundedVariationOn (fun t ↦ v₀ (max 0 (min 1 t))) Set.univ),
      StrictMono φ ∧ Set.MapsTo γ₀ (Set.Icc 0 1) K ∧ LipschitzOnWith L_max γ₀ (Set.Icc 0 1) ∧
      eVariationOn v₀ (Set.Icc 0 1) ≤ V ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), HasDerivAt γ₀ (v₀ t) t) ∧
      (∀ k, BddAbove ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1)) ∧
      Filter.Tendsto (fun k ↦ sSup ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1))
        Filter.atTop (𝓝 0) ∧
      (∀ α : ℝ≥0, α < 1 →
        Filter.Tendsto (fun k ↦ eHolderNorm α (fun t : Set.Icc (0 : ℝ) 1 ↦ γ (φ k) t - γ₀ t))
          Filter.atTop (𝓝 0)) ∧
      (∀ p : ℝ, 0 < p →
        (∀ k, IntegrableOn (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
          (Set.Ioo 0 1) MeasureTheory.volume) ∧
        Filter.Tendsto (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
          Filter.atTop (𝓝 0)) ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
        (∀ n, ((hv_sub n).vectorMeasure).Integrable ψ) ∧ (hv₀.vectorMeasure).Integrable ψ ∧
        Filter.Tendsto (fun k ↦ ∫ᵛ t, ψ t ∂•(hv_sub (φ k)).vectorMeasure)
          Filter.atTop (𝓝 (∫ᵛ t, ψ t ∂•hv₀.vectorMeasure))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
        (∀ n, ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ n t =
          ∫ᵛ t, ψ t ∂•(hv_sub n).vectorMeasure) ∧
        (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t =
          ∫ᵛ t, ψ t ∂•hv₀.vectorMeasure) ∧
        Filter.Tendsto (fun k ↦ ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ (φ k) t)
          Filter.atTop (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t))) := by
  have hlip : ∀ n, LipschitzOnWith L_max (γ n) (Set.Icc 0 1) := fun n ↦
    (hspeed n).lipschitzOnWith.weaken (hlen n)
  have hv_norm : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖v n s‖ ≤ (L_max : ℝ) + V := fun n ↦
    norm_le_of_ae_hasDerivAt_of_eVariationOn_le (hlip n) (hderiv n) (hvar n)
  obtain ⟨φ₁, γ₀, hφ₁, hγ₀_maps, hγ₀_lip, hbdd₁, hsup₁, hholder₁⟩ :=
    exists_subseq_constantSpeed_tendsto_holder hK hmaps hspeed hlen
  obtain ⟨φ₂, v₀, hφ₂, hv₀_bv, hv_tend, -, hv₀_var⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc
      (f := fun k ↦ v (φ₁ k)) (a := (0 : ℝ)) (b := 1) (M := (L_max : ℝ) + V) (V := V)
      (fun k ↦ hv_norm (φ₁ k) 0 (left_mem_Icc.mpr zero_le_one)) (fun k ↦ hvar (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let hv_sub : ∀ n, BoundedVariationOn (fun t ↦ v n (max 0 (min 1 t))) Set.univ :=
    fun n ↦ boundedVariationOn_clamp_univ (hvar n)
  let hv₀ : BoundedVariationOn (fun t ↦ v₀ (max 0 (min 1 t))) Set.univ :=
    boundedVariationOn_clamp_univ hv₀_var
  have hv₀_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖v₀ s‖ ≤ (L_max : ℝ) + V := fun s hs ↦
    le_of_tendsto (hv_tend s hs).norm (Eventually.of_forall fun k ↦ hv_norm (φ k) s hs)
  have hγ_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k ↦ γ (φ k) s) atTop (𝓝 (γ₀ s)) := fun s hs ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hsup₁.comp hφ₂.tendsto_atTop) (fun _ ↦ norm_nonneg _)
        fun k ↦ le_csSup (hbdd₁ (φ₂ k)) ⟨s, hs, rfl⟩
  have hγ₀_ftc : ∀ x ∈ Set.Icc (0 : ℝ) 1, γ₀ x - γ₀ 0 = ∫ t in (0 : ℝ)..x, v₀ t := fun x hx ↦ by
    have heq_k : ∀ k, γ (φ k) x - γ (φ k) 0 = ∫ t in (0 : ℝ)..x, v (φ k) t := fun k ↦
      (intervalIntegral_eq_sub_of_lipschitz_hasDerivAt (hlip (φ k)) (hderiv (φ k))
        (hvar (φ k)) hx).symm
    have hrhs : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..x, v (φ k) t) atTop
        (𝓝 (∫ t in (0 : ℝ)..x, v₀ t)) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (L_max : ℝ) + V)
        (fun k ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
      · refine ((hv_sub (φ k)).stronglyMeasurable.aestronglyMeasurable
          (μ := volume.restrict (Set.Ioc 0 x))).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [min_eq_right (ht.2.trans hx.2), max_eq_right ht.1.le]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hv_norm (φ k) t ⟨ht.1.le, ht.2.trans hx.2⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hv_tend t ⟨ht.1.le, ht.2.trans hx.2⟩
    exact tendsto_nhds_unique ((hγ_pt x hx).sub (hγ_pt 0 (left_mem_Icc.mpr zero_le_one)))
      (by simpa [heq_k] using hrhs)
  have hγ₀_deriv : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), HasDerivAt γ₀ (v₀ t) t := by
    have hcont_ae : ∀ᵐ t ∂volume, ContinuousAt (fun s ↦ v₀ (max 0 (min 1 s))) t := by
      rw [ae_iff]; exact hv₀.countable_not_continuousAt.measure_zero volume
    have hint_v₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable v₀ volume 0 t := fun t ht ↦
      hv₀_bv.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hcont_ae] with t ht hcont
    have heq_nhds : (fun s ↦ v₀ (max 0 (min 1 s))) =ᶠ[𝓝 t] v₀ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hsmaf : StronglyMeasurableAtFilter v₀ (𝓝 t) volume :=
      ⟨Set.Icc 0 1, Icc_mem_nhds ht.1 ht.2,
        hv₀.stronglyMeasurable.aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [min_eq_right hs.2, max_eq_right hs.1])⟩
    have hd_int : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, v₀ s) (v₀ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_v₀ t (Ioo_subset_Icc_self ht))
        hsmaf (hcont.congr heq_nhds)
    refine (hd_int.const_add (γ₀ 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    rw [← sub_eq_iff_eq_add', hγ₀_ftc u hu]
  have hlp : ∀ p : ℝ, 0 < p →
      (∀ k, IntegrableOn (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p) (Set.Ioo 0 1) volume) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
        atTop (𝓝 0) := fun p hp ↦ by
    let g : ℕ → ℝ → ℝ := fun k t ↦ ‖v (φ k) t - v₀ t‖ ^ p
    have hae_eq : ∀ k, (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p) =ᵐ[volume.restrict
        (Set.Ioo 0 1)] g k := fun k ↦ by
      filter_upwards [hderiv (φ k), hγ₀_deriv] with t hd1 hd0
      dsimp [g]; rw [hd1.deriv, hd0.deriv]
    have hm0 : AEStronglyMeasurable v₀ (volume.restrict (Set.Ioo 0 1)) := by
      refine hv₀.stronglyMeasurable.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    have hg_meas : ∀ k, AEStronglyMeasurable (g k) (volume.restrict (Set.Ioo 0 1)) := fun k ↦ by
      have hm1 : AEStronglyMeasurable (v (φ k)) (volume.restrict (Set.Ioo 0 1)) := by
        refine (hv_sub (φ k)).stronglyMeasurable.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      exact (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hm1.sub hm0).norm
    set M : ℝ := (2 * ((L_max : ℝ) + V)) ^ p
    have hg_bound : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), ‖g k t‖ ≤ M := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans ?_) hp.le
      linarith [hv_norm (φ k) t (Ioo_subset_Icc_self ht), hv₀_norm t (Ioo_subset_Icc_self ht)]
    have hM_int : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo 0 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hg_tend : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), Tendsto (fun k ↦ g k t) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [g, φ, Function.comp_apply]; rw [← Real.zero_rpow hp.ne']
      exact (tendsto_iff_norm_sub_tendsto_zero.mp
        (hv_tend t (Ioo_subset_Icc_self ht))).rpow_const (Or.inr hp.le)
    have hint_tend : Tendsto (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, g k t) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ M) hg_meas hM_int hg_bound
        hg_tend
    exact ⟨fun k ↦ Integrable.congr (hM_int.mono' (hg_meas k) (hg_bound k)) (hae_eq k).symm,
      hint_tend.congr' (Eventually.of_forall fun k ↦ integral_congr_ae (hae_eq k).symm)⟩
  have h3b : ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
      (∀ n, ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ n t =
        ∫ᵛ t, ψ t ∂•(hv_sub n).vectorMeasure) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t =
        ∫ᵛ t, ψ t ∂•hv₀.vectorMeasure) ∧
      Tendsto (fun k ↦ ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ (φ k) t)
        atTop (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t)) := fun ψ hψ hsupp ↦ by
    have hd2_cont : Continuous (deriv (deriv ψ)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hψ
      exact hψ.2.2.continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) 1) hd2_cont.continuousOn
    obtain ⟨M_K, _, hM_K⟩ := hK.isBounded.exists_pos_norm_le
    refine ⟨fun n ↦ integral_secondDeriv_smul_eq_vectorMeasure (hlip n) (hderiv n) (hvar n)
        (hv_sub n) hψ hsupp,
      integral_secondDeriv_smul_eq_vectorMeasure hγ₀_lip hγ₀_deriv hv₀_var hv₀ hψ hsupp,
      tendsto_integral_of_dominated_convergence (fun _ ↦ |C| * M_K)
        (fun k ↦ (hd2_cont.continuousOn.smul (hlip (φ k)).continuousOn).aestronglyMeasurable
          measurableSet_Icc)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun k ↦ ?_) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hC t ht).trans (le_abs_self C)) (hM_K _ (hmaps (φ k) ht))
        (norm_nonneg _) (abs_nonneg C)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hγ_pt t ht).const_smul (deriv (deriv ψ) t)
  have h3a : ∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
      (∀ n, ((hv_sub n).vectorMeasure).Integrable ψ) ∧ (hv₀.vectorMeasure).Integrable ψ ∧
      Tendsto (fun k ↦ ∫ᵛ t, ψ t ∂•(hv_sub (φ k)).vectorMeasure)
        atTop (𝓝 (∫ᵛ t, ψ t ∂•hv₀.vectorMeasure)) := fun ψ hψ_cont hsupp ↦ by
    have hcψ : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
    refine ⟨fun _ ↦ hψ_cont.integrable_of_hasCompactSupport hcψ,
      hψ_cont.integrable_of_hasCompactSupport hcψ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let Ω_open : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
    obtain ⟨δ, hδ_pos, hcthick⟩ := hcψ.isCompact.exists_cthickening_subset_open isOpen_Ioo hsupp
    set η : ℝ := ε / (3 * ((V : ℝ) + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨θ, hθ_supp, hθ_dist⟩ :=
      hψ_cont.exists_testFunction_dist_le (Ω := Ω_open) hcψ.isCompact Subset.rfl hδ_pos hcthick
        hη_pos
    obtain ⟨hid_n, hid_0, hθ_tend⟩ :=
      h3b θ (θ.contDiff.of_le (by simp)) (hθ_supp.trans hcthick)
    have hθ_meas_tend : Tendsto (fun k ↦ ∫ᵛ t, θ t ∂•(hv_sub (φ k)).vectorMeasure)
        atTop (𝓝 (∫ᵛ t, θ t ∂•hv₀.vectorMeasure)) := by simpa only [← hid_n, ← hid_0] using hθ_tend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hθ_meas_tend (ε / 3) (by positivity)
    have herr_bound : ∀ {w : ℝ → E} (hw : BoundedVariationOn w Set.univ),
        eVariationOn w Set.univ ≤ V →
        dist (∫ᵛ t, (θ : ℝ → ℝ) t ∂•hw.vectorMeasure) (∫ᵛ t, ψ t ∂•hw.vectorMeasure) ≤
          η * (V : ℝ) := fun hw hw_var ↦ by
      have hedist := VectorMeasure.edist_integral_le_lintegral_edist
        (μ := hw.vectorMeasure) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := E))
        (θ.contDiff.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport)
        (hψ_cont.integrable_of_hasCompactSupport hcψ)
      have hlint : ∫⁻ a, edist (θ a) (ψ a) ∂hw.vectorMeasure.variation ≤
          ENNReal.ofReal η * (V : ℝ≥0∞) :=
        (lintegral_mono fun a ↦
          edist_dist (θ a) (ψ a) ▸ ENNReal.ofReal_le_ofReal (hθ_dist a)).trans <|
          (lintegral_const _).trans_le (by
            gcongr; exact hw.variation_vectorMeasure_univ_le.trans hw_var)
      have hed_le : edist (∫ᵛ t, (θ : ℝ → ℝ) t ∂•hw.vectorMeasure)
          (∫ᵛ t, ψ t ∂•hw.vectorMeasure) ≤ ENNReal.ofReal (η * (V : ℝ)) := by
        refine (hedist.trans (mul_le_mul' (ContinuousLinearMap.opENorm_lsmul_le (E := E))
          hlint)).trans_eq ?_
        rw [one_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hη_pos.le]
      rw [edist_dist] at hed_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hη_pos.le V.coe_nonneg)).mp hed_le
    have hηV_lt : η * (V : ℝ) < ε / 3 := by
      dsimp [η]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨N, fun k hk ↦ ?_⟩
    have hd1 : dist (∫ᵛ t, ψ t ∂•(hv_sub (φ k)).vectorMeasure)
        (∫ᵛ t, (θ : ℝ → ℝ) t ∂•(hv_sub (φ k)).vectorMeasure) < ε / 3 := by
      rw [dist_comm]
      exact (herr_bound (hv_sub (φ k))
        ((eVariationOn_clamp_le (v (φ k))).trans (hvar (φ k)))).trans_lt hηV_lt
    have hd3 : dist (∫ᵛ t, (θ : ℝ → ℝ) t ∂•hv₀.vectorMeasure)
        (∫ᵛ t, ψ t ∂•hv₀.vectorMeasure) < ε / 3 :=
      (herr_bound hv₀ ((eVariationOn_clamp_le v₀).trans hv₀_var)).trans_lt hηV_lt
    exact (dist_triangle4 _ _ _ _).trans_lt
      ((add_lt_add (add_lt_add hd1 (hN k hk)) hd3).trans_eq (by ring))
  exact ⟨φ, γ₀, v₀, hv_sub, hv₀, hφ, hγ₀_maps, hγ₀_lip, hv₀_var, hγ₀_deriv,
    fun k ↦ hbdd₁ (φ₂ k), hsup₁.comp hφ₂.tendsto_atTop,
    fun α hα ↦ (hholder₁ α hα).comp hφ₂.tendsto_atTop, hlp, h3a, h3b⟩

/-- Specialization of `exists_subseq_constantSpeed_bvDeriv_tendsto` to
`v n = derivWithin (γ n) (Set.Icc 0 1)`, using Rademacher a.e. differentiability of the
constant-speed curves `γ n` on `Set.Ioo 0 1`. -/
theorem exists_subseq_constantSpeed_bvDerivWithin_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {γ : ℕ → ℝ → E} {l : ℕ → ℝ≥0} {L_max V : ℝ≥0}
    (hmaps : ∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K)
    (hspeed : ∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) (l n))
    (hlen : ∀ n, l n ≤ L_max)
    (hvar : ∀ n, eVariationOn (derivWithin (γ n) (Set.Icc 0 1)) (Set.Icc 0 1) ≤ V) :
    ∃ (φ : ℕ → ℕ) (γ₀ v₀ : ℝ → E)
      (hv_sub : ∀ n,
        BoundedVariationOn (fun t ↦ derivWithin (γ n) (Set.Icc 0 1) (max 0 (min 1 t))) Set.univ)
      (hv₀ : BoundedVariationOn (fun t ↦ v₀ (max 0 (min 1 t))) Set.univ),
      StrictMono φ ∧ Set.MapsTo γ₀ (Set.Icc 0 1) K ∧ LipschitzOnWith L_max γ₀ (Set.Icc 0 1) ∧
      eVariationOn v₀ (Set.Icc 0 1) ≤ V ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), HasDerivAt γ₀ (v₀ t) t) ∧
      (∀ k, BddAbove ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1)) ∧
      Filter.Tendsto (fun k ↦ sSup ((fun t ↦ ‖γ (φ k) t - γ₀ t‖) '' Set.Icc 0 1))
        Filter.atTop (𝓝 0) ∧
      (∀ α : ℝ≥0, α < 1 → Filter.Tendsto
        (fun k ↦ eHolderNorm α (fun t : Set.Icc (0 : ℝ) 1 ↦ γ (φ k) t - γ₀ t))
        Filter.atTop (𝓝 0)) ∧
      (∀ p : ℝ, 0 < p → (∀ k, IntegrableOn (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
          (Set.Ioo 0 1) MeasureTheory.volume) ∧
        Filter.Tendsto (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
          Filter.atTop (𝓝 0)) ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
        (∀ n, ((hv_sub n).vectorMeasure).Integrable ψ) ∧ (hv₀.vectorMeasure).Integrable ψ ∧
        Filter.Tendsto (fun k ↦ ∫ᵛ t, ψ t ∂•(hv_sub (φ k)).vectorMeasure)
          Filter.atTop (𝓝 (∫ᵛ t, ψ t ∂•hv₀.vectorMeasure))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
        (∀ n, ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ n t =
          ∫ᵛ t, ψ t ∂•(hv_sub n).vectorMeasure) ∧
        (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t = ∫ᵛ t, ψ t ∂•hv₀.vectorMeasure) ∧
        Filter.Tendsto (fun k ↦ ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ (φ k) t)
          Filter.atTop (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv ψ) t • γ₀ t))) := by
  refine exists_subseq_constantSpeed_bvDeriv_tendsto hK hmaps hspeed hlen (fun n ↦ ?_) hvar
  have hbv_γ : BoundedVariationOn (γ n) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have h := hspeed n (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [inter_self] at h; rw [BoundedVariationOn, h]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hbv_γ.ae_differentiableAt_of_mem_uIcc] with t ht hdiff
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact (hdiff (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)).hasDerivAt

end RepairedCurveCompactness

/-! ### 5. Boundary Hausdorff Convergence and Indicator $L^p$ Convergence -/

/-- If continuous curves `γ n` and `γ₀` on `Set.Icc 0 1` parameterize `frontier (Ωseq n)` and
`frontier Ω` and converge uniformly on `Set.Icc 0 1`, then
`Metric.hausdorffDist (frontier (Ωseq n)) (frontier Ω) → 0`. -/
theorem tendsto_hausdorffDist_frontier_of_uniform_param
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_cont : ∀ n, ContinuousOn (γ n) (Set.Icc 0 1)) (hγ₀_cont : ContinuousOn γ₀ (Set.Icc 0 1))
    (hγ_img : ∀ n, γ n '' Set.Icc 0 1 = frontier (Ωseq n))
    (hγ₀_img : γ₀ '' Set.Icc 0 1 = frontier Ω)
    (hunif : Filter.Tendsto (fun n ↦ sSup ((fun t ↦ ‖γ n t - γ₀ t‖) '' Set.Icc 0 1))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist (frontier (Ωseq n)) (frontier Ω))
      Filter.atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif
    (fun _ ↦ Metric.hausdorffDist_nonneg) fun n ↦ ?_
  have hbdd : BddAbove ((fun t ↦ ‖γ n t - γ₀ t‖) '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (((hγ_cont n).sub hγ₀_cont).norm)).bddAbove
  have hnn : 0 ≤ sSup ((fun t ↦ ‖γ n t - γ₀ t‖) '' Set.Icc 0 1) :=
    (norm_nonneg (γ n 0 - γ₀ 0)).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)
  rw [← hγ_img n, ← hγ₀_img]
  refine Metric.hausdorffDist_le_of_mem_dist hnn ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨γ₀ t, mem_image_of_mem γ₀ ht, by rw [dist_eq_norm]; exact le_csSup hbdd ⟨t, ht, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨γ n t, mem_image_of_mem (γ n) ht,
      by rw [dist_comm, dist_eq_norm]; exact le_csSup hbdd ⟨t, ht, rfl⟩⟩

/-- For admissible planar convex bodies `Ωseq n, Ω ∈ planarAdmissibleSet`, Hausdorff convergence
of the boundaries `Metric.hausdorffDist (frontier (Ωseq n)) (frontier Ω) → 0` implies
`symmDiffDist (Ωseq n) Ω → 0`, the exact identity
`∫ x, ‖(Ωseq n).indicator 1 x - Ω.indicator 1 x‖ ^ p = symmDiffDist (Ωseq n) Ω` for all `1 ≤ p`,
and `eLpNorm ((Ωseq n).indicator 1 - Ω.indicator 1) (ENNReal.ofReal p) volume → 0`. -/
theorem tendsto_indicator_Lp_of_tendsto_hausdorffDist_frontier
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩseq : ∀ n, Ωseq n ∈ planarAdmissibleSet) (hΩ : Ω ∈ planarAdmissibleSet)
    (htend : Filter.Tendsto (fun n ↦ Metric.hausdorffDist (frontier (Ωseq n)) (frontier Ω))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0) ∧
    ∀ p : ℝ, 1 ≤ p →
      (∀ n, Integrable
        (fun x ↦ ‖(Ωseq n).indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x‖ ^ p)
        MeasureTheory.volume) ∧
      (∀ n, ∫ x, ‖(Ωseq n).indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x‖ ^ p =
        symmDiffDist (Ωseq n) Ω) ∧
      Filter.Tendsto
        (fun n ↦ MeasureTheory.eLpNorm
          ((Ωseq n).indicator (fun _ ↦ (1 : ℝ)) - Ω.indicator (fun _ ↦ (1 : ℝ)))
          (ENNReal.ofReal p) MeasureTheory.volume)
        Filter.atTop (𝓝 0) := by
  have hbody_seq : ∀ n, IsConvexBody (Ωseq n) :=
    fun n ↦ isConvexBody_of_mem_planarAdmissibleSet (hΩseq n)
  have hbody_Ω : IsConvexBody Ω := isConvexBody_of_mem_planarAdmissibleSet hΩ
  have hhd_body : Tendsto (fun n ↦ Metric.hausdorffDist (Ωseq n) Ω) atTop (𝓝 0) :=
    htend.congr fun n ↦ (hbody_seq n).hausdorffDist_frontier_eq hbody_Ω
  have hsymm_tend : Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) atTop (𝓝 0) := by
    simpa only [← symmDiffDist_eq_volume_real] using
      (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hbody_Ω
        (Eventually.of_forall fun n ↦
          ⟨(hbody_seq n).convex, (hbody_seq n).isCompact, (hbody_seq n).nonempty⟩) hhd_body).2
  refine ⟨hsymm_tend, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpt_rpow : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖(Ωseq n).indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x‖ ^ p =
        (symmDiff (Ωseq n) Ω).indicator (fun _ ↦ (1 : ℝ)) x := fun n x ↦ by
    have hnorm : ‖(Ωseq n).indicator (fun _ ↦ (1 : ℝ)) x - Ω.indicator (fun _ ↦ (1 : ℝ)) x‖ =
        (symmDiff (Ωseq n) Ω).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hx1 : x ∈ Ωseq n <;> by_cases hx2 : x ∈ Ω <;>
        simp [hx1, hx2, mem_symmDiff]
    rw [hnorm]
    by_cases h : x ∈ symmDiff (Ωseq n) Ω <;> simp [h, Real.one_rpow, Real.zero_rpow hp_pos.ne']
  have hmeas_symm : ∀ n, MeasurableSet (symmDiff (Ωseq n) Ω) := fun n ↦
    (measurableSet_of_mem_planarAdmissibleSet (hΩseq n)).symmDiff
      (measurableSet_of_mem_planarAdmissibleSet hΩ)
  have hfin_symm : ∀ n, volume (symmDiff (Ωseq n) Ω) ≠ ⊤ := fun n ↦
    measure_symmDiff_ne_top (hbody_seq n).volume_ne_top hbody_Ω.volume_ne_top
  have help_eq : ∀ n, eLpNorm ((Ωseq n).indicator (fun _ ↦ (1 : ℝ)) -
      Ω.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal p) volume =
      (ENNReal.ofReal (symmDiffDist (Ωseq n) Ω)) ^ (1 / p) := fun n ↦ by
    rw [eLpNorm_indicator_sub_indicator _
      (measurableSet_of_mem_planarAdmissibleSet (hΩseq n)).nullMeasurableSet
      (measurableSet_of_mem_planarAdmissibleSet hΩ).nullMeasurableSet,
      eLpNorm_indicator_const (hmeas_symm n).nullMeasurableSet
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      eNorm_one, one_mul, ENNReal.toReal_ofReal hp_pos.le, symmDiffDist_eq_volume_real,
      Measure.real, ENNReal.ofReal_toReal (hfin_symm n)]
  refine ⟨fun n ↦ by
      simpa only [funext (hpt_rpow n)] using
        (integrableOn_const (hs := hfin_symm n)).integrable_indicator (hmeas_symm n),
    fun n ↦ by
      simp_rw [hpt_rpow n]
      rw [integral_indicator (hmeas_symm n), setIntegral_const, smul_eq_mul, mul_one,
        symmDiffDist_eq_volume_real], ?_⟩
  simp_rw [help_eq]; rw [← ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
  exact ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp
    (by simpa using ENNReal.tendsto_ofReal hsymm_tend)

end Papers.arxiv_2201_10100
