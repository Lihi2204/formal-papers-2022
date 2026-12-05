module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.NonlocalPerimeter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
public import Papers.arxiv_2212_01530.MovingPlanes
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Basic

/-!
# Reflection Symmetry, $r$-Cluster Propagation, and Ball Characterization

Provides the geometric symmetry-to-ball and compact-support local-symmetry propagation bridges
used in the proofs of Theorems 1.1, 1.2, 1.3, and 1.4 of `arXiv:2212.01530`:

1. Barycenter invariance of reflection hyperplanes (`barycenter`,
   `reflectHyperplane_param_eq_inner_barycenter`) and characterization of bounded $C^1$ open sets
   symmetric about the critical moving-plane hyperplane in every unit direction as an open ball
   (`exists_eq_ball_of_all_directions_critical_symmetric`).
2. Local-to-clopen symmetry propagation at the critical moving plane for interaction radius $r > 0$
   (`exists_symmetric_clopen_part_of_local_symm`, `IsRChainConnected`,
   `reflectHyperplane_eq_self_of_rChainConnected`).
3. Decomposition of a bounded $C^1$ (or $C^{1,\gamma}$) open set into $r$-separated
   $r$-chain-connected clusters (`exists_rCluster_decomposition`), compact-support curvature
   invariance (`nonlocalCurvature_eq_of_dist_sdiff_ge`), reduction to `IsSeparatedBallUnion`
   (`isSeparatedBallUnion_of_rCluster_balls`), and strict monotonicity in radius of ball curvature
   in dimension $n \ge 2$ (`nonlocalCurvature_ball_strictAnti_radius`,
   `isEqualRadiusSeparatedBallUnion_of_const_nonlocalCurvature`).

## Main declarations

- `barycenter`, `barycenter_def`, `reflectHyperplane_param_eq_inner_barycenter`,
  `exists_eq_ball_of_all_directions_critical_symmetric`
- `exists_symmetric_clopen_part_of_local_symm`, `IsRChainConnected`, `isRChainConnected_def`,
  `isRChainConnected_of_isPreconnected`, `reflectHyperplane_eq_self_of_rChainConnected`
- `IsC1BoundedOpen.frontier_subset_of_clopen_subset`,
  `IsC1BoundedOpen.isC1BoundedOpen_of_clopen_subset`, `isC1HolderBoundedOpen_of_clopen_subset`,
  `IsC1BoundedOpen.outwardNormal_of_clopen_subset`, `exists_rCluster_decomposition`,
  `nonlocalCurvature_eq_of_dist_sdiff_ge`, `isSeparatedBallUnion_of_rCluster_balls`
- `nonlocalCurvature_ball_strictAnti_radius`,
  `isEqualRadiusSeparatedBallUnion_of_const_nonlocalCurvature`

## Source correspondence

Formalizes the reflection-symmetry-to-ball conclusion of Section 2 (`thm:c2beta_bdd`), the
compact-support boundary-propagation and cluster-separation argument of Section 3
(`thm:c2beta_bdd_2`), and the ball-radius curvature comparison in Sections 3–5 of
`arXiv:2212.01530`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for paper-level statement errata.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Barycenter invariance and critical all-direction symmetry ⇒ ball -/

section BarycenterAndBall

variable {n : ℕ}

private lemma norm_smul_unit {c : ℝ} {u : EuclideanSpace ℝ (Fin n)} (hc : 0 ≤ c) (hu : ‖u‖ = 1) :
    ‖c • u‖ = c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hu, mul_one]

private lemma norm_inv_smul_self {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma inner_add_smul_of_orth {e v : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hv : inner ℝ v e = 0) (t : ℝ) : inner ℝ (v + t • e) e = t := by
  rw [inner_add_left, hv, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one]

/-- The Lebesgue barycenter (center of mass) of a set `Ω ⊆ ℝⁿ`. -/
def barycenter (Ω : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  (volume.real Ω)⁻¹ • ∫ x in Ω, x

theorem barycenter_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    barycenter Ω = (volume.real Ω)⁻¹ • ∫ x in Ω, x := by
  rw [barycenter]

/-- Any reflection hyperplane fixing a nonempty bounded open set passes through its barycenter. -/
theorem reflectHyperplane_param_eq_inner_barycenter {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {l : ℝ}
    (hsym : reflectHyperplane e l '' Ω = Ω) :
    l = inner ℝ (barycenter Ω) e := by
  set R := reflectHyperplane e l
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x) Ω volume :=
    (continuous_id.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  have hint_R : IntegrableOn R Ω volume :=
    ((isometry_reflectHyperplane he l).continuous.continuousOn.integrableOn_compact
      hΩb.isCompact_closure).mono_set subset_closure
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hemb : MeasurableEmbedding R := by
    have hfun : (hEq.toHomeomorph.toMeasurableEquiv :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    rw [← hfun]; exact hEq.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hint_eq : ∫ x in Ω, R x = ∫ x in Ω, x := by
    have h1 := (measurePreserving_reflectHyperplane he l).setIntegral_image_emb hemb
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y) Ω
    rw [hsym] at h1; exact h1.symm
  have hinner_id : inner ℝ (∫ x in Ω, x) e = ∫ x in Ω, inner ℝ x e := by
    simpa [real_inner_comm] using ((innerSL ℝ e).integral_comp_comm hint_id).symm
  have hinner_R : inner ℝ (∫ x in Ω, R x) e = ∫ x in Ω, inner ℝ (R x) e := by
    simpa [real_inner_comm] using ((innerSL ℝ e).integral_comp_comm hint_R).symm
  have hinner_sub : ∫ x in Ω, inner ℝ (R x) e =
      (2 * l) * volume.real Ω - ∫ x in Ω, inner ℝ x e := by
    have hint_in : IntegrableOn (fun x ↦ inner ℝ x e) Ω volume :=
      ((innerSL ℝ e).integrable_comp hint_id).congr (ae_of_all _ fun x ↦ real_inner_comm x e)
    rw [show (fun x ↦ inner ℝ (R x) e) = fun x ↦ 2 * l - inner ℝ x e from
      funext (inner_reflectHyperplane he l),
      integral_sub (integrableOn_const (hs := hΩb.measure_lt_top.ne)) hint_in,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hl_mul : l * volume.real Ω = inner ℝ (∫ x in Ω, x) e := by
    have : ∫ x in Ω, inner ℝ (R x) e = ∫ x in Ω, inner ℝ x e := by
      rw [← hinner_R, ← hinner_id, hint_eq]
    rw [hinner_id]; linarith
  rw [barycenter_def, real_inner_smul_left, ← hl_mul]
  field_simp [hvol_pos.ne']

/-- A bounded $C^1$ open set in `ℝⁿ` (`n ≥ 1`) that is reflection-symmetric about its critical
moving-plane hyperplane in every unit direction is a single open Euclidean ball. -/
theorem exists_eq_ball_of_all_directions_critical_symmetric
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 1 ≤ n) (hΩ : IsC1BoundedOpen n Ω)
    (hsym : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      reflectHyperplane e (criticalMovingParam Ω e) '' Ω = Ω) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨hΩo, hΩb, hΩne, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  set c := barycenter Ω
  have hcrit : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      criticalMovingParam Ω e = inner ℝ c e := fun e he ↦
    reflectHyperplane_param_eq_inner_barycenter hΩo hΩb hΩne he (hsym e he)
  have hrad_imp : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - c‖ = ‖y - c‖ → x ∈ Ω → y ∈ Ω := by
    intro x y hnorm hx
    by_cases hxy : x = y
    · exact hxy ▸ hx
    · set v := y - x
      have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set e := ‖v‖⁻¹ • v
      have he : ‖e‖ = 1 := norm_inv_smul_self hv
      set l := inner ℝ c e
      have hRx : reflectHyperplane e l x = y := by
        have hinner0 : inner ℝ (y + x - (2 : ℝ) • c) (y - x) = 0 := by
          rw [show y + x - (2 : ℝ) • c = (y - c) + (x - c) by module,
            show y - x = (y - c) - (x - c) by abel]
          generalize y - c = a at hnorm ⊢; generalize x - c = b at hnorm ⊢
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm b a,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]; ring
        have hinner_e : inner ℝ y e + inner ℝ x e - 2 * l = 0 := by
          simpa only [l, inner_sub_left, inner_add_left, real_inner_smul_left] using
            (show inner ℝ (y + x - (2 : ℝ) • c) e = 0 by
              simp only [e, real_inner_smul_right, v, hinner0, mul_zero])
        have hsub_e : inner ℝ y e - inner ℝ x e = ‖v‖ := by
          rw [← inner_sub_left]; simp only [e, v, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hvpos.ne']
        rw [reflectHyperplane_def, show 2 * (l - inner ℝ x e) = ‖v‖ by linarith]
        simp only [e, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul, v]; abel
      have hsym' : reflectHyperplane e l '' Ω = Ω := by
        dsimp only [l]; rw [← hcrit e he]; exact hsym e he
      rw [← hsym', ← hRx]; exact ⟨x, hx, rfl⟩
  set D : Set ℝ := (fun x ↦ ‖x - c‖) '' Ω
  have hDbdd : BddAbove D := by
    obtain ⟨M, hM⟩ := hΩb.subset_closedBall c
    exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hM hx⟩
  set R := sSup D
  have hRpos : 0 < R := by
    obtain ⟨x₀, hx₀⟩ := hΩne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hx₁ : x₀ + (δ / 2) • e₀ ∈ Ω := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul_unit (half_pos hδ).le he₀]; linarith)
    have hx₂ : x₀ - (δ / 2) • e₀ ∈ Ω := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        norm_smul_unit (half_pos hδ).le he₀]; linarith)
    by_cases h1 : x₀ + (δ / 2) • e₀ = c
    · have h2 : x₀ - (δ / 2) • e₀ ≠ c := fun h2 ↦ by
        have hsub : δ • e₀ = 0 := by
          have : (x₀ + (δ / 2) • e₀) - (x₀ - (δ / 2) • e₀) = 0 := by rw [h1, h2, sub_self]
          convert this using 1; module
        have h0 := congrArg norm hsub; rw [norm_smul_unit hδ.le he₀, norm_zero] at h0; linarith
      exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr h2)) (le_csSup hDbdd ⟨_, hx₂, rfl⟩)
    · exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) (le_csSup hDbdd ⟨_, hx₁, rfl⟩)
  refine ⟨c, R, hRpos, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    by_cases hxc : x = c
    · rwa [hxc, sub_self, norm_zero]
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
      have hxne : x - c ≠ 0 := sub_ne_zero.mpr hxc
      have hxpos : 0 < ‖x - c‖ := norm_pos_iff.mpr hxne
      set u := ‖x - c‖⁻¹ • (x - c)
      have hu : ‖u‖ = 1 := norm_inv_smul_self hxne
      have hx'Ω : x + (δ / 2) • u ∈ Ω := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul_unit (half_pos hδ).le hu]; linarith)
      have hx'sub : (x + (δ / 2) • u) - c = (‖x - c‖ + δ / 2) • u := by
        rw [add_smul, show ‖x - c‖ • u = x - c by
          simp only [u, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]]; abel
      have hx'norm : ‖(x + (δ / 2) • u) - c‖ = ‖x - c‖ + δ / 2 := by
        rw [hx'sub, norm_smul_unit (by linarith) hu]
      linarith [le_csSup hDbdd ⟨x + (δ / 2) • u, hx'Ω, rfl⟩]
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hyx₀⟩ := exists_lt_of_lt_csSup (hΩne.image _) hy
    set r₀ := ‖x₀ - c‖
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (norm_nonneg (y - c)) hyx₀
    set e := r₀⁻¹ • (x₀ - c)
    have he : ‖e‖ = 1 := norm_inv_smul_self (norm_pos_iff.mp hr₀)
    have hinner_diff : inner ℝ x₀ e - criticalMovingParam Ω e = r₀ := by
      rw [hcrit e he, ← inner_sub_left]
      simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq, r₀]; field_simp [hr₀.ne']
    set s := r₀ - ‖y - c‖
    have hzΩ : x₀ - s • e ∈ Ω := hΩ.segment_subset_of_mem_movingCap_critical he hx₀
      (by linarith) (by rw [hinner_diff]; linarith [norm_nonneg (y - c)])
    have hznorm : ‖(x₀ - s • e) - c‖ = ‖y - c‖ := by
      have h2 : (x₀ - s • e) - c = ‖y - c‖ • e := by
        have h1 : r₀ • e = x₀ - c := by simp only [e, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
        calc (x₀ - s • e) - c = (x₀ - c) - s • e := by abel
          _ = r₀ • e - s • e := by rw [← h1]
          _ = ‖y - c‖ • e := by rw [← sub_smul]; simp [s]
      rw [h2, norm_smul_unit (norm_nonneg (y - c)) he]
    exact hrad_imp (x₀ - s • e) y hznorm hzΩ

end BarycenterAndBall

/-! ### 2. Local symmetry propagation at the critical moving plane -/

section LocalSymmetryPropagation

variable {n : ℕ}

private lemma continuous_inner_right (e : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ inner ℝ w e) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ inner ℝ w e) = fun w ↦ innerSL ℝ e w :=
    funext fun w ↦ real_inner_comm e w
  rw [hfun]; exact (innerSL ℝ e).continuous

private lemma continuous_projTan (e : EuclideanSpace ℝ (Fin n)) : Continuous (projTan e) := by
  have hfun : projTan e = fun w ↦ w - (inner ℝ w e) • e := funext (projTan_def e)
  rw [hfun]; exact continuous_id.sub ((continuous_inner_right e).smul continuous_const)

private lemma mem_frontier_iff_of_inter_eq {S T U : Set (EuclideanSpace ℝ (Fin n))}
    (hSo : IsOpen S) (hTo : IsOpen T) (hUo : IsOpen U)
    (heq : S ∩ U = T ∩ U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    z ∈ frontier S ↔ z ∈ frontier T := by
  have hmem : z ∈ S ↔ z ∈ T :=
    ⟨fun h ↦ ((Set.ext_iff.mp heq z).mp ⟨h, hz⟩).1,
     fun h ↦ ((Set.ext_iff.mp heq z).mpr ⟨h, hz⟩).1⟩
  have hcl : z ∈ closure S ↔ z ∈ closure T := by
    constructor <;> intro h <;> rw [_root_.mem_closure_iff] at h ⊢ <;> intro W hW hzW
    · obtain ⟨y, ⟨hyW, hyU⟩, hyS⟩ := h (W ∩ U) (hW.inter hUo) ⟨hzW, hz⟩
      exact ⟨y, hyW, ((Set.ext_iff.mp heq y).mp ⟨hyS, hyU⟩).1⟩
    · obtain ⟨y, ⟨hyW, hyU⟩, hyT⟩ := h (W ∩ U) (hW.inter hUo) ⟨hzW, hz⟩
      exact ⟨y, hyW, ((Set.ext_iff.mp heq y).mpr ⟨hyT, hyU⟩).1⟩
  rw [frontier, frontier, hSo.interior_eq, hTo.interior_eq]
  exact and_congr hcl (not_congr hmem)

private lemma outwardNormal_eq_of_inter_eq {S T U : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsC1BoundedOpen n S) (hT : IsC1BoundedOpen n T) (hUo : IsOpen U)
    (heq : S ∩ U = T ∩ U) {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U)
    (hzfr : z ∈ frontier S) :
    outwardNormal S z = outwardNormal T z := by
  obtain ⟨hSo, _, _, hch⟩ := (isC1BoundedOpen_iff n S).mp hS
  obtain ⟨hTo, _, _, _⟩ := (isC1BoundedOpen_iff n T).mp hT
  obtain ⟨V, hVo, hzV, φ, hφcd, hφlt, hφeq, hφne⟩ := hch z hzfr
  have hfrT : z ∈ frontier T := (mem_frontier_iff_of_inter_eq hSo hTo hUo heq hzU).mp hzfr
  have hTlt : ∀ y ∈ V ∩ U, y ∈ T ↔ φ y < 0 := fun y ⟨hyV, hyU⟩ ↦
    ⟨fun h ↦ (hφlt y hyV).mp ((Set.ext_iff.mp heq y).mpr ⟨h, hyU⟩).1,
     fun h ↦ ((Set.ext_iff.mp heq y).mp ⟨(hφlt y hyV).mpr h, hyU⟩).1⟩
  have hTeq : ∀ y ∈ V ∩ U, y ∈ frontier T ↔ φ y = 0 := fun y ⟨hyV, hyU⟩ ↦
    (mem_frontier_iff_of_inter_eq hSo hTo hUo heq hyU).symm.trans (hφeq y hyV)
  rw [outwardNormal_eq_of_defining_fn hzfr hVo hzV hφcd hφlt hφeq hφne,
    outwardNormal_eq_of_defining_fn hfrT (hVo.inter hUo) ⟨hzV, hzU⟩
      (hφcd.mono inter_subset_left) hTlt hTeq hφne]

private lemma image_reflectHyperplane_frontier {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (l : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    frontier (reflectHyperplane e l '' S) = reflectHyperplane e l '' frontier S := by
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      reflectHyperplane e l := funext (reflectHyperplaneIsometryEquiv_apply he l)
  simpa [hfun] using (hEq.toHomeomorph.image_frontier S).symm

private lemma image_reflectHyperplane_ball {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (l : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    reflectHyperplane e l '' Metric.ball z r = Metric.ball (reflectHyperplane e l z) r := by
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      reflectHyperplane e l := funext (reflectHyperplaneIsometryEquiv_apply he l)
  simpa [hfun] using hEq.image_ball z r

private lemma projTan_reflectHyperplane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    projTan e (reflectHyperplane e l x) = projTan e x := by
  rw [projTan_def, projTan_def, inner_reflectHyperplane he l x, reflectHyperplane_def]; module

private lemma notMem_closure_sdiff_connectedComponent {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsC1BoundedOpen n S) {y p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ closure (connectedComponentIn S y)) :
    p ∉ closure (S \ connectedComponentIn S y) := by
  set C := connectedComponentIn S y
  have hfin := hS.finite_connectedComponents
  let s : Finset (Set (EuclideanSpace ℝ (Fin n))) := hfin.toFinset.erase C
  have hsub : S \ C ⊆ ⋃ D ∈ s, D := fun x ⟨hxS, hxC⟩ ↦
    Set.mem_iUnion₂.mpr ⟨connectedComponentIn S x,
      Finset.mem_erase.mpr ⟨fun heq ↦ hxC (heq ▸ mem_connectedComponentIn hxS),
        hfin.mem_toFinset.mpr ⟨x, hxS, rfl⟩⟩, mem_connectedComponentIn hxS⟩
  intro hp_cl
  have hcl : p ∈ closure (⋃ D ∈ s, D) := closure_mono hsub hp_cl
  rw [Finset.closure_biUnion] at hcl
  obtain ⟨D, hDs, hpD⟩ := Set.mem_iUnion₂.mp hcl
  obtain ⟨x, _, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_erase.mp hDs).2
  exact Set.disjoint_left.mp
    (hS.disjoint_closure_connectedComponent (Finset.mem_erase.mp hDs).1) hpD hp

private lemma exists_mem_frontier_segment {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ w ∈ frontier U, dist w y ≤ dist x y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • x + s • y
  have hγ : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  set A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∈ U}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
  have hAbdd : BddAbove A := ⟨1, fun _ hs ↦ hs.1.2⟩
  set s₀ := sSup A
  have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hAbdd h0A, csSup_le ⟨0, h0A⟩ fun _ hs ↦ hs.1.2⟩
  refine ⟨γ s₀, ⟨closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs.2)
    (image_closure_subset_closure_image hγ ⟨s₀, csSup_mem_closure ⟨0, h0A⟩ hAbdd, rfl⟩), ?_⟩, ?_⟩
  · rw [hUo.interior_eq]; intro hmem
    by_cases hs1 : s₀ = 1
    · exact hy (by simpa [γ, hs1] using hmem)
    · have hs_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 hs1
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage hγ) s₀ hmem
      set m := min (δ / 2) (1 - s₀) with hm_def
      have hm_pos : 0 < m := lt_min (half_pos hδ) (sub_pos.mpr hs_lt)
      have hs'A : s₀ + m ∈ A := ⟨⟨by linarith [hs₀.1], by linarith [min_le_right (δ / 2) (1 - s₀)]⟩,
        hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hm_pos]
                  linarith [min_le_left (δ / 2) (1 - s₀)])⟩
      linarith [le_csSup hAbdd hs'A]
  · have hsub : γ s₀ - y = (1 - s₀) • (x - y) := by simp only [γ]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₀.2),
      ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg (by linarith [hs₀.1])

private lemma segment_subset_of_closed_partition {e : EuclideanSpace ℝ (Fin n)}
    {Z W : Set (EuclideanSpace ℝ (Fin n))} (hZc : IsClosed Z) (hWc : IsClosed W)
    (hdisj : Disjoint Z W) {v : EuclideanSpace ℝ (Fin n)} {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hcov : ∀ s ∈ Set.Icc s₀ s₁, v + s • e ∈ Z ∪ W)
    (hend : v + s₀ • e ∈ Z ∨ v + s₁ • e ∈ Z) :
    ∀ s ∈ Set.Icc s₀ s₁, v + s • e ∈ Z := by
  intro s hs; by_contra hnotZ
  let I := (fun t : ℝ ↦ v + t • e) '' Set.Icc s₀ s₁
  have hIconn : IsPreconnected I := isPreconnected_Icc.image _
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hIcov : I ⊆ Wᶜ ∪ Zᶜ := fun x _ ↦ by
    by_cases hxW : x ∈ W
    · exact Or.inr fun hxZ ↦ Set.disjoint_left.mp hdisj hxZ hxW
    · exact Or.inl hxW
  have hne1 : (I ∩ Wᶜ).Nonempty := hend.elim
    (fun h0 ↦ ⟨v + s₀ • e, ⟨s₀, ⟨le_rfl, hle⟩, rfl⟩, Set.disjoint_left.mp hdisj h0⟩)
    (fun h1 ↦ ⟨v + s₁ • e, ⟨s₁, ⟨hle, le_rfl⟩, rfl⟩, Set.disjoint_left.mp hdisj h1⟩)
  obtain ⟨_, ⟨t, ht, rfl⟩, htW, htZ⟩ := hIconn Wᶜ Zᶜ hWc.isOpen_compl hZc.isOpen_compl hIcov hne1
    ⟨v + s • e, ⟨s, hs, rfl⟩, hnotZ⟩
  exact (hcov t ht).elim htZ htW

private def sliceSup (S : Set (EuclideanSpace ℝ (Fin n))) (e v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {t : ℝ | v + t • e ∈ S}

private def symmSliceSet (S : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n))
    (Z : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (inner ℝ (projTan e x) e = 0 ∧ ∃ t > criticalMovingParam S e, projTan e x + t • e ∈ S) ∧
    projTan e x + sliceSup S e (projTan e x) • e ∈ Z ∧
    2 * criticalMovingParam S e - sliceSup S e (projTan e x) < inner ℝ x e ∧
    inner ℝ x e < sliceSup S e (projTan e x)}

private lemma sliceSup_props {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {v : EuclideanSpace ℝ (Fin n)}
    (hv0 : inner ℝ v e = 0) {t₀ : ℝ} (ht₀ : v + t₀ • e ∈ S) :
    BddAbove {t : ℝ | v + t • e ∈ S} ∧ v + sliceSup S e v • e ∉ S ∧
      v + sliceSup S e v • e ∈ frontier S ∧
      ∀ {t}, 2 * criticalMovingParam S e - sliceSup S e v < t → t < sliceSup S e v →
        v + t • e ∈ S := by
  obtain ⟨hSo, hSb, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set slice := {t : ℝ | v + t • e ∈ S}; set b := sliceSup S e v
  have hcont : Continuous (fun t : ℝ ↦ v + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hbdd : BddAbove slice := ⟨initialTangentParam S e, fun t ht ↦ by
    have hle := inner_le_initialTangentParam hSb e ht
    rwa [inner_add_smul_of_orth he hv0] at hle⟩
  have hnotS : v + b • e ∉ S := fun hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hSo.preimage hcont) b hmem
    have hmem' : b + δ / 2 ∈ slice := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    exact absurd (le_csSup hbdd hmem') (not_le_of_gt (by linarith : b < b + δ / 2))
  have hfr : v + b • e ∈ frontier S :=
    ⟨closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht)
      (image_closure_subset_closure_image hcont ⟨b, csSup_mem_closure ⟨t₀, ht₀⟩ hbdd, rfl⟩),
     by rwa [hSo.interior_eq]⟩
  refine ⟨hbdd, hnotS, hfr, fun {t} hlo hhi ↦ ?_⟩
  obtain ⟨t₂, ht₂S, ht₂gt⟩ :=
    exists_lt_of_lt_csSup ⟨t₀, ht₀⟩
      (max_lt hhi (show 2 * criticalMovingParam S e - t < b by linarith))
  have hseg := hS.segment_subset_of_mem_movingCap_critical he ht₂S (s := t₂ - t)
    (by linarith [le_max_left t (2 * criticalMovingParam S e - t)])
    (by rw [inner_add_smul_of_orth he hv0]
        linarith [le_max_right t (2 * criticalMovingParam S e - t)])
  rwa [show (v + t₂ • e) - (t₂ - t) • e = v + t • e by module] at hseg

private lemma segment_subset_frontier_of_tendsto {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsC1BoundedOpen n S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {vk : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {b' s₀ : ℝ}
    (hvk0 : ∀ k, inner ℝ (vk k) e = 0)
    (hvk_pos : ∀ k, ∃ t > criticalMovingParam S e, vk k + t • e ∈ S)
    (hvk_lim : Tendsto vk atTop (𝓝 v)) (hb_lim : Tendsto (fun k ↦ sliceSup S e (vk k)) atTop (𝓝 b'))
    (hls₀ : criticalMovingParam S e ≤ s₀) (hnotS : v + s₀ • e ∉ S) :
    ∀ s ∈ Set.Icc s₀ b', v + s • e ∈ frontier S := by
  obtain ⟨hSo, _, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  have hv0 : inner ℝ v e = 0 := by
    have h0 : (fun w ↦ inner ℝ w e) ∘ vk = fun _ ↦ (0 : ℝ) := funext hvk0
    exact tendsto_nhds_unique ((continuous_inner_right e).continuousAt.tendsto.comp hvk_lim)
      (h0 ▸ tendsto_const_nhds)
  intro s hs
  have hs_notS : v + s • e ∉ S := by
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact hnotS
    · rw [show v + s • e = (v + s₀ • e) + (s - s₀) • e by module]
      exact hS.ray_disjoint_of_notMem_ge_critical he hnotS
        (by rwa [inner_add_smul_of_orth he hv0]) (sub_pos.mpr hlt)
  have hs_cl : v + s • e ∈ closure S := by
    rcases hs.2.eq_or_lt with hsb' | hlt
    · rw [hsb']
      refine isClosed_closure.mem_of_tendsto (hvk_lim.add (hb_lim.smul tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨_, _, ht₀⟩ := hvk_pos k
      exact frontier_subset_closure (sliceSup_props hS he (hvk0 k) ht₀).2.2.1
    · refine mem_closure_of_tendsto (hvk_lim.add tendsto_const_nhds) ?_
      filter_upwards [hb_lim.eventually (lt_mem_nhds hlt),
        (tendsto_const_nhds.sub hb_lim).eventually
          (gt_mem_nhds (by linarith [hs.1] : 2 * criticalMovingParam S e - b' < s))] with k hk1 hk2
      obtain ⟨_, _, ht₀⟩ := hvk_pos k
      exact (sliceSup_props hS he (hvk0 k) ht₀).2.2.2 hk2 hk1
  exact ⟨hs_cl, by rwa [hSo.interior_eq]⟩

private lemma sliceSup_le_of_tendsto {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsC1BoundedOpen n S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {vk : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {b' : ℝ}
    (hvk0 : ∀ k, inner ℝ (vk k) e = 0)
    (hvk_pos : ∀ k, ∃ t > criticalMovingParam S e, vk k + t • e ∈ S)
    (hv0 : inner ℝ v e = 0) (hv_pos : ∃ t > criticalMovingParam S e, v + t • e ∈ S)
    (hvk_lim : Tendsto vk atTop (𝓝 v))
    (hb_lim : Tendsto (fun k ↦ sliceSup S e (vk k)) atTop (𝓝 b')) :
    sliceSup S e v ≤ b' := by
  obtain ⟨hSo, _, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  obtain ⟨t₀, ht₀l, ht₀S⟩ := hv_pos
  have hpr := sliceSup_props hS he hv0 ht₀S
  have hbv : criticalMovingParam S e < sliceSup S e v := lt_of_lt_of_le ht₀l (le_csSup hpr.1 ht₀S)
  by_contra hlt; push Not at hlt
  set s := (max b' (criticalMovingParam S e) + sliceSup S e v) / 2 with hs_def
  have hmax : max b' (criticalMovingParam S e) < sliceSup S e v := max_lt hlt hbv
  have hvsS : v + s • e ∈ S := hpr.2.2.2
    (by linarith [hs_def, le_max_right b' (criticalMovingParam S e)]) (by linarith [hs_def])
  obtain ⟨k, hk1, hk2⟩ := (((hvk_lim.add tendsto_const_nhds).eventually (hSo.mem_nhds hvsS)).and
    (hb_lim.eventually (gt_mem_nhds
      (show b' < s by linarith [hs_def, le_max_left b' (criticalMovingParam S e)])))).exists
  obtain ⟨_, _, htk⟩ := hvk_pos k
  exact not_lt_of_ge (le_csSup (sliceSup_props hS he (hvk0 k) htk).1 hk1) hk2

private lemma tendsto_sliceSup_and_eq {S : Set (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {vk : ℕ → EuclideanSpace ℝ (Fin n)}
    {v q' : EuclideanSpace ℝ (Fin n)} (hvk0 : ∀ k, inner ℝ (vk k) e = 0)
    (hvk_lim : Tendsto vk atTop (𝓝 v))
    (hq_lim : Tendsto (fun k ↦ vk k + sliceSup S e (vk k) • e) atTop (𝓝 q')) :
    Tendsto (fun k ↦ sliceSup S e (vk k)) atTop (𝓝 (inner ℝ q' e)) ∧
      q' = v + (inner ℝ q' e) • e := by
  have hb_lim : Tendsto (fun k ↦ sliceSup S e (vk k)) atTop (𝓝 (inner ℝ q' e)) :=
    ((continuous_inner_right e).continuousAt.tendsto.comp hq_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]; exact inner_add_smul_of_orth he (hvk0 k) _
  exact ⟨hb_lim, tendsto_nhds_unique hq_lim (hvk_lim.add (hb_lim.smul tendsto_const_nhds))⟩

private lemma exists_mem_S_near_Z_gt {r : ℝ} (hr : 0 < r) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSo : IsOpen S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {l : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_cl : z₀ ∈ closure S)
    (hz₀_sym : S ∩ Metric.ball z₀ r = (reflectHyperplane e l '' S) ∩ Metric.ball z₀ r)
    (hge : l ≤ inner ℝ z₀ e) (k : ℕ) :
    ∃ x ∈ S, dist x z₀ < (k + 1 : ℝ)⁻¹ ∧ l < inner ℝ x e := by
  set R := reflectHyperplane e l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  rcases hge.lt_or_eq with hgt | heq
  · set ε := min ((k + 1 : ℝ)⁻¹) (inner ℝ z₀ e - l)
    have hε : 0 < ε := lt_min (by positivity) (sub_pos.mpr hgt)
    obtain ⟨x, hxB, hxS⟩ := _root_.mem_closure_iff.mp hz₀_cl _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    have hdx : dist x z₀ < ε := Metric.mem_ball.mp hxB
    have hinn : |inner ℝ (x - z₀) e| ≤ dist x z₀ := by
      simpa [he, dist_eq_norm] using abs_real_inner_le_norm (x - z₀) e
    rw [inner_sub_left] at hinn
    exact ⟨x, hxS, lt_of_lt_of_le hdx (min_le_left _ _), by
      linarith [neg_abs_le (inner ℝ x e - inner ℝ z₀ e),
        min_le_right ((k + 1 : ℝ)⁻¹) (inner ℝ z₀ e - l)]⟩
  · set ε := min r (k + 1 : ℝ)⁻¹
    have hε : 0 < ε := lt_min hr (by positivity)
    obtain ⟨y, hyB, hyS⟩ := _root_.mem_closure_iff.mp hz₀_cl _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    have hdy : dist y z₀ < ε := Metric.mem_ball.mp hyB
    rcases lt_trichotomy (inner ℝ y e) l with hlt | hyeq | hgt
    · have hyR : y ∈ R '' S := ((Set.ext_iff.mp hz₀_sym y).mp
        ⟨hyS, Metric.mem_ball.mpr (lt_of_lt_of_le hdy (min_le_left _ _))⟩).1
      have hRyS : R y ∈ S := by rcases hyR with ⟨w, hw, hwy⟩; rwa [← hwy, hinv w]
      have hRz₀ : R z₀ = z₀ := (reflectHyperplane_eq_self_iff he l z₀).mpr heq.symm
      have hdRy : dist (R y) z₀ = dist y z₀ := by
        conv_lhs => rw [← hRz₀]; exact (isometry_reflectHyperplane he l).dist_eq y z₀
      exact ⟨R y, hRyS, by rw [hdRy]; exact lt_of_lt_of_le hdy (min_le_right _ _), by
        rw [show R y = reflectHyperplane e l y from rfl, inner_reflectHyperplane he l y]; linarith⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hSo.inter Metric.isOpen_ball) y ⟨hyS, hyB⟩
      have hmem : y + (δ / 2) • e ∈ S ∩ Metric.ball z₀ ε := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul_unit (half_pos hδ).le he]; linarith)
      exact ⟨y + (δ / 2) • e, hmem.1,
        lt_of_lt_of_le (Metric.mem_ball.mp hmem.2) (min_le_right _ _), by
          rw [inner_add_left, hyeq, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
            one_pow, mul_one]; linarith⟩
    · exact ⟨y, hyS, lt_of_lt_of_le hdy (min_le_right _ _), hgt⟩

private lemma segment_subset_Z_of_closed_partition {S Z : Set (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)} (hZc : IsClosed Z) (hWc : IsClosed (frontier S \ Z))
    {v : EuclideanSpace ℝ (Fin n)} {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (hfr : ∀ s ∈ Set.Icc s₀ s₁, v + s • e ∈ frontier S)
    (hend : v + s₀ • e ∈ Z ∨ v + s₁ • e ∈ Z) :
    ∀ s ∈ Set.Icc s₀ s₁, v + s • e ∈ Z :=
  segment_subset_of_closed_partition hZc hWc
    (Set.disjoint_left.mpr fun _ hz hw ↦ hw.2 hz) hle (fun s hs ↦ by
      by_cases h : v + s • e ∈ Z
      · exact Or.inl h
      · exact Or.inr ⟨hfr s hs, h⟩) hend

private lemma symmSliceSet_isOpen {S Z : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hZc : IsClosed Z)
    (hWc : IsClosed (frontier S \ Z)) : IsOpen (symmSliceSet S e Z) := by
  obtain ⟨hSo, hSb, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set l := criticalMovingParam S e; set W := frontier S \ Z
  have hW_comp : IsCompact W :=
    hSb.isCompact_closure.of_isClosed_subset hWc (fun _ h ↦ frontier_subset_closure h.1)
  rw [← isClosed_compl_iff]; apply IsSeqClosed.isClosed
  intro xk x hxk hlim; by_contra hxSZ; rw [Set.notMem_compl_iff] at hxSZ
  obtain ⟨⟨hv0, t₀, ht₀l, ht₀S⟩, hvZ, hlo, hhi⟩ := hxSZ
  set v := projTan e x; set t := inner ℝ x e
  have hpr := sliceSup_props hS he hv0 ht₀S
  have hbv : l < sliceSup S e v := lt_of_lt_of_le ht₀l (le_csSup hpr.1 ht₀S)
  have hvk_lim := (continuous_projTan e).continuousAt.tendsto.comp hlim
  have htk_lim := (continuous_inner_right e).continuousAt.tendsto.comp hlim
  set tstar := (max (max t (2 * l - t)) l + sliceSup S e v) / 2 with hts_def
  have hmax_lt : max (max t (2 * l - t)) l < sliceSup S e v := max_lt (max_lt hhi (by linarith)) hbv
  have htstar_gt_l : l < tstar := by linarith [hts_def, le_max_right (max t (2 * l - t)) l]
  have hvtstar_S : v + tstar • e ∈ S :=
    hpr.2.2.2 (by linarith [hts_def]) (by linarith [hts_def])
  have hev : ∀ᶠ k in atTop, projTan e (xk k) + tstar • e ∈ S ∧
      inner ℝ (xk k) e < tstar ∧ 2 * l - tstar < inner ℝ (xk k) e :=
    ((hvk_lim.add tendsto_const_nhds).eventually (hSo.mem_nhds hvtstar_S)).and
      ((htk_lim.eventually (gt_mem_nhds (by
          linarith [hts_def, le_max_left (max t (2 * l - t)) l, le_max_left t (2 * l - t)]))).and
        (htk_lim.eventually (lt_mem_nhds (by
          linarith [hts_def, le_max_left (max t (2 * l - t)) l, le_max_right t (2 * l - t)]))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let vk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ projTan e (xk (k + N))
  have hvk_pos : ∀ k, ∃ s > l, vk k + s • e ∈ S := fun k ↦
    ⟨tstar, htstar_gt_l, (hN (k + N) (Nat.le_add_left N k)).1⟩
  have hqk_W : ∀ k, vk k + sliceSup S e (vk k) • e ∈ W := fun k ↦ by
    have hk := hN (k + N) (Nat.le_add_left N k)
    have hprk := sliceSup_props hS he (inner_projTan_self he _) hk.1
    refine ⟨hprk.2.2.1, fun hmemZ ↦ hxk (k + N) ?_⟩
    have hle_b : tstar ≤ sliceSup S e (vk k) := le_csSup hprk.1 hk.1
    exact ⟨⟨inner_projTan_self he _, hvk_pos k⟩, hmemZ, by linarith [hk.2.2], by linarith [hk.2.1]⟩
  obtain ⟨q', hq'W, φs, hφs_mono, hq_lim⟩ := hW_comp.tendsto_subseq hqk_W
  have hvkφ_lim : Tendsto (fun k ↦ vk (φs k)) atTop (𝓝 v) :=
    (hvk_lim.comp (tendsto_add_atTop_nat N)).comp hφs_mono.tendsto_atTop
  obtain ⟨hbφ_lim, hq'_eq⟩ :=
    tendsto_sliceSup_and_eq he (fun k ↦ inner_projTan_self he _) hvkφ_lim hq_lim
  have hbv_le : sliceSup S e v ≤ inner ℝ q' e := sliceSup_le_of_tendsto hS he
    (fun k ↦ inner_projTan_self he _) (fun k ↦ hvk_pos (φs k)) hv0 ⟨t₀, ht₀l, ht₀S⟩ hvkφ_lim hbφ_lim
  exact hq'W.2 (hq'_eq ▸ segment_subset_Z_of_closed_partition hZc hWc hbv_le
    (segment_subset_frontier_of_tendsto hS he (fun k ↦ inner_projTan_self he _)
      (fun k ↦ hvk_pos (φs k)) hvkφ_lim hbφ_lim hbv.le hpr.2.1)
    (Or.inl hvZ) _ ⟨hbv_le, le_rfl⟩)

private lemma symmSliceSet_subset {S Z : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) : symmSliceSet S e Z ⊆ S :=
  fun x ⟨⟨hv0, _, _, ht₀⟩, _, hlo, hhi⟩ ↦ by
    rw [show x = projTan e x + (inner ℝ x e) • e by simp [projTan_def]]
    exact (sliceSup_props hS he hv0 ht₀).2.2.2 hlo hhi

private lemma symmSliceSet_reflectHyperplane {S Z : Set (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    reflectHyperplane e (criticalMovingParam S e) '' symmSliceSet S e Z = symmSliceSet S e Z := by
  set l := criticalMovingParam S e; set R := reflectHyperplane e l
  have hiff : ∀ x, R x ∈ symmSliceSet S e Z ↔ x ∈ symmSliceSet S e Z := fun x ↦ by
    simp only [symmSliceSet, Set.mem_ofPred_eq, R, projTan_reflectHyperplane he l x,
      inner_reflectHyperplane he l x]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hiff y).mpr hy,
    fun hx ↦ ⟨R x, (hiff x).mpr hx, reflectHyperplane_involutive he l x⟩⟩

private lemma closure_symmSliceSet_subset {S Z : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsC1BoundedOpen n S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hZsub : Z ⊆ frontier S) (hZc : IsClosed Z) (hWc : IsClosed (frontier S \ Z))
    (hZ_symm : ∀ z ∈ Z, reflectHyperplane e (criticalMovingParam S e) z ∈ Z) :
    ∀ x ∈ closure (symmSliceSet S e Z), x ∈ symmSliceSet S e Z ∨ x ∈ Z := by
  obtain ⟨hSo, hSb, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set l := criticalMovingParam S e; set R := reflectHyperplane e l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hZ_comp : IsCompact Z :=
    hSb.isCompact_closure.of_isClosed_subset hZc (fun _ h ↦ frontier_subset_closure (hZsub h))
  have hSZ_symm : R '' symmSliceSet S e Z = symmSliceSet S e Z :=
    symmSliceSet_reflectHyperplane he
  have hcl_symm : R '' closure (symmSliceSet S e Z) = closure (symmSliceSet S e Z) := by
    let hEq := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    simpa [hfun, hSZ_symm] using hEq.toHomeomorph.image_closure (symmSliceSet S e Z)
  have hge_case : ∀ x ∈ closure (symmSliceSet S e Z), l ≤ inner ℝ x e →
      x ∈ symmSliceSet S e Z ∨ x ∈ Z := by
    intro x hx hge
    obtain ⟨xk, hxkSZ, hxk_lim⟩ := mem_closure_iff_seq_limit.mp hx
    set v := projTan e x; set t := inner ℝ x e
    let vk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ projTan e (xk k)
    obtain ⟨q', hq'Z, φs, hφs_mono, hq_lim⟩ := hZ_comp.tendsto_subseq (fun k ↦ (hxkSZ k).2.1)
    have hvkφ_lim : Tendsto (fun k ↦ vk (φs k)) atTop (𝓝 v) :=
      ((continuous_projTan e).continuousAt.tendsto.comp hxk_lim).comp hφs_mono.tendsto_atTop
    have htkφ_lim : Tendsto (fun k ↦ inner ℝ (xk (φs k)) e) atTop (𝓝 t) :=
      ((continuous_inner_right e).continuousAt.tendsto.comp hxk_lim).comp hφs_mono.tendsto_atTop
    obtain ⟨hbφ_lim, hq'_eq⟩ :=
      tendsto_sliceSup_and_eq he (fun k ↦ (hxkSZ (φs k)).1.1) hvkφ_lim hq_lim
    set b' := inner ℝ q' e
    have ht_le : t ≤ b' := le_of_tendsto_of_tendsto htkφ_lim hbφ_lim
      (Eventually.of_forall fun k ↦ (hxkSZ (φs k)).2.2.2.le)
    have hx_decomp : x = v + t • e := by simp [v, t, projTan_def]
    by_cases hxS : x ∈ S
    · left
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSo x hxS
      obtain ⟨t₀, ht₀l, ht₀S⟩ : ∃ s > l, v + s • e ∈ S := ⟨t + δ / 2, by linarith, by
        rw [show v + (t + δ / 2) • e = x + (δ / 2) • e by rw [hx_decomp]; module]
        exact hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul_unit (half_pos hδ).le he]; linarith)⟩
      have hpr := sliceSup_props hS he (inner_projTan_self he x) ht₀S
      have hbv_gt : l < sliceSup S e v := lt_of_lt_of_le ht₀l (le_csSup hpr.1 ht₀S)
      have hbv_le : sliceSup S e v ≤ b' := sliceSup_le_of_tendsto hS he (fun k ↦ (hxkSZ (φs k)).1.1)
        (fun k ↦ (hxkSZ (φs k)).1.2) (inner_projTan_self he x) ⟨t₀, ht₀l, ht₀S⟩ hvkφ_lim hbφ_lim
      have hZ_seg := segment_subset_Z_of_closed_partition hZc hWc hbv_le
        (segment_subset_frontier_of_tendsto hS he (fun k ↦ (hxkSZ (φs k)).1.1)
          (fun k ↦ (hxkSZ (φs k)).1.2) hvkφ_lim hbφ_lim hbv_gt.le hpr.2.1)
        (Or.inr (hq'_eq ▸ hq'Z))
      have ht_lt_bv : t < sliceSup S e v := by
        by_contra hnot; push Not at hnot
        exact (hZsub (hZ_seg t ⟨hnot, ht_le⟩)).2 (by rw [hSo.interior_eq, ← hx_decomp]; exact hxS)
      exact ⟨⟨inner_projTan_self he x, t₀, ht₀l, ht₀S⟩, hZ_seg (sliceSup S e v) ⟨le_rfl, hbv_le⟩,
        by linarith, ht_lt_bv⟩
    · right; rw [hx_decomp]
      exact segment_subset_Z_of_closed_partition hZc hWc ht_le
        (segment_subset_frontier_of_tendsto hS he (fun k ↦ (hxkSZ (φs k)).1.1)
          (fun k ↦ (hxkSZ (φs k)).1.2) hvkφ_lim hbφ_lim hge (hx_decomp ▸ hxS))
        (Or.inr (hq'_eq ▸ hq'Z)) t ⟨le_rfl, ht_le⟩
  intro x hx
  by_cases hge : l ≤ inner ℝ x e
  · exact hge_case x hx hge
  · push Not at hge
    have hRx_cl : R x ∈ closure (symmSliceSet S e Z) := by rw [← hcl_symm]; exact ⟨x, hx, rfl⟩
    rcases hge_case (R x) hRx_cl (by
      rw [show R x = reflectHyperplane e l x from rfl, inner_reflectHyperplane he l x]; linarith)
      with h1 | h2
    · left; rw [← hSZ_symm]; exact ⟨R x, h1, hinv x⟩
    · right; simpa [hinv x] using hZ_symm (R x) h2

private lemma subset_closure_symmSliceSet
    {S Z : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hZsub : Z ⊆ frontier S)
    (hZeq : ∀ z ∈ Z, ∃ ρ > 0, S ∩ Metric.ball z ρ =
      (reflectHyperplane e (criticalMovingParam S e) '' S) ∩ Metric.ball z ρ)
    (hZc : IsClosed Z) (hWc : IsClosed (frontier S \ Z))
    (hZ_symm : ∀ z ∈ Z, reflectHyperplane e (criticalMovingParam S e) z ∈ Z) :
    Z ⊆ closure (symmSliceSet S e Z) := by
  obtain ⟨hSo, hSb, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set l := criticalMovingParam S e; set R := reflectHyperplane e l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hSZ_symm : R '' symmSliceSet S e Z = symmSliceSet S e Z :=
    symmSliceSet_reflectHyperplane he
  have hge_case : ∀ z₀ ∈ Z, l ≤ inner ℝ z₀ e → z₀ ∈ closure (symmSliceSet S e Z) := by
    intro z₀ hz₀ hge
    obtain ⟨ρ, hρ, hzeq⟩ := hZeq z₀ hz₀
    choose xk hxkS hxk_dist hxk_gt using
      exists_mem_S_near_Z_gt hρ hSo he (hZsub hz₀).1 hzeq hge
    have hxk_lim : Tendsto xk atTop (𝓝 z₀) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ lt_trans (hxk_dist k) ?_⟩
      calc (k + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by gcongr
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    set v₀ := projTan e z₀; set t₀ := inner ℝ z₀ e
    let vk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ projTan e (xk k)
    have hvk_pos : ∀ k, ∃ t > l, vk k + t • e ∈ S := fun k ↦ ⟨inner ℝ (xk k) e, hxk_gt k, by
      rw [show vk k + (inner ℝ (xk k) e) • e = xk k by simp [vk, projTan_def]]; exact hxkS k⟩
    have hqk_fr : ∀ k, vk k + sliceSup S e (vk k) • e ∈ frontier S := fun k ↦ by
      obtain ⟨_, _, ht⟩ := hvk_pos k
      exact (sliceSup_props hS he (inner_projTan_self he _) ht).2.2.1
    have hfr_comp : IsCompact (frontier S) :=
      hSb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨q', _, φs, hφs_mono, hq_lim⟩ := hfr_comp.tendsto_subseq hqk_fr
    have hvkφ_lim : Tendsto (fun k ↦ vk (φs k)) atTop (𝓝 v₀) :=
      ((continuous_projTan e).continuousAt.tendsto.comp hxk_lim).comp hφs_mono.tendsto_atTop
    obtain ⟨hbφ_lim, hq'_eq⟩ :=
      tendsto_sliceSup_and_eq he (fun k ↦ inner_projTan_self he _) hvkφ_lim hq_lim
    have hxk_lt_b : ∀ k, inner ℝ (xk k) e < sliceSup S e (vk k) := fun k ↦ by
      have hmem : vk k + (inner ℝ (xk k) e) • e ∈ S := by
        rw [show vk k + (inner ℝ (xk k) e) • e = xk k by simp [vk, projTan_def]]; exact hxkS k
      have hprk := sliceSup_props hS he (inner_projTan_self he _) hmem
      exact lt_of_le_of_ne (le_csSup hprk.1 hmem) fun heq ↦ hprk.2.1 (by rwa [← heq])
    have ht₀_le : t₀ ≤ inner ℝ q' e := le_of_tendsto_of_tendsto
      (((continuous_inner_right e).continuousAt.tendsto.comp hxk_lim).comp hφs_mono.tendsto_atTop)
      hbφ_lim (Eventually.of_forall fun k ↦ (hxk_lt_b (φs k)).le)
    have hz₀_decomp : z₀ = v₀ + t₀ • e := by simp [v₀, t₀, projTan_def]
    have hq'Z : q' ∈ Z := hq'_eq ▸ segment_subset_Z_of_closed_partition hZc hWc ht₀_le
      (segment_subset_frontier_of_tendsto hS he (fun k ↦ inner_projTan_self he _)
        (fun k ↦ hvk_pos (φs k)) hvkφ_lim hbφ_lim hge
        (by rw [← hz₀_decomp]; intro h; exact (hZsub hz₀).2 (hSo.interior_eq.symm ▸ h)))
      (Or.inl (hz₀_decomp ▸ hz₀)) _ ⟨ht₀_le, le_rfl⟩
    refine mem_closure_of_tendsto (hxk_lim.comp hφs_mono.tendsto_atTop) ?_
    filter_upwards [hq_lim.eventually (hWc.isOpen_compl.mem_nhds
      (show q' ∈ (frontier S \ Z)ᶜ from fun hW ↦ hW.2 hq'Z))] with k hk
    have hkZ : vk (φs k) + sliceSup S e (vk (φs k)) • e ∈ Z := by
      by_contra hnotZ; exact hk ⟨hqk_fr (φs k), hnotZ⟩
    change xk (φs k) ∈ symmSliceSet S e Z
    exact ⟨⟨inner_projTan_self he _, hvk_pos (φs k)⟩, hkZ,
      by linarith [hxk_gt (φs k), hxk_lt_b (φs k)], hxk_lt_b (φs k)⟩
  intro z₀ hz₀
  by_cases hge : l ≤ inner ℝ z₀ e
  · exact hge_case z₀ hz₀ hge
  · push Not at hge
    let hEq := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    have hcl_symm : R '' closure (symmSliceSet S e Z) = closure (symmSliceSet S e Z) := by
      simpa [hfun, hSZ_symm] using hEq.toHomeomorph.image_closure (symmSliceSet S e Z)
    rw [← hcl_symm]
    exact ⟨R z₀, hge_case (R z₀) (hZ_symm z₀ hz₀) (by
      rw [show R z₀ = reflectHyperplane e l z₀ from rfl, inner_reflectHyperplane he l z₀]
      linarith), hinv z₀⟩

/-- If a nonempty clopen reflection-symmetric subset `Z ⊆ frontier S` of a preconnected bounded
$C^1$ open set `S` satisfies local agreement `S ∩ B_ρ(z) = (R '' S) ∩ B_ρ(z)` at each `z ∈ Z`, then
`S` is globally reflection-symmetric about its critical moving-plane hyperplane. -/
theorem reflectHyperplane_eq_self_of_clopen_local_symm
    {S Z : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    (hconn : IsPreconnected S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hZsub : Z ⊆ frontier S) (hZne : Z.Nonempty)
    (hZeq : ∀ z ∈ Z, ∃ ρ > 0, S ∩ Metric.ball z ρ =
      (reflectHyperplane e (criticalMovingParam S e) '' S) ∩ Metric.ball z ρ)
    (hZc : IsClosed Z) (hWc : IsClosed (frontier S \ Z))
    (hZ_symm : ∀ z ∈ Z, reflectHyperplane e (criticalMovingParam S e) z ∈ Z) :
    reflectHyperplane e (criticalMovingParam S e) '' S = S := by
  obtain ⟨hSo, _, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set S_Z := symmSliceSet S e Z
  have hSZ_sub : S_Z ⊆ S := symmSliceSet_subset hS he
  have hSZ_symm := symmSliceSet_reflectHyperplane (S := S) (Z := Z) he
  have hSZ_open : IsOpen S_Z := symmSliceSet_isOpen hS he hZc hWc
  have hcl_dichot := closure_symmSliceSet_subset hS he hZsub hZc hWc hZ_symm
  have hZ_sub_cl := subset_closure_symmSliceSet hS he hZsub hZeq hZc hWc hZ_symm
  have hSdiff_open : IsOpen (S \ S_Z) := by
    have heq : S \ S_Z = S ∩ (closure S_Z)ᶜ := by
      ext x; refine ⟨fun ⟨hxS, hxnSZ⟩ ↦ ⟨hxS, fun hxcl ↦ (hcl_dichot x hxcl).elim hxnSZ
        fun hxZ ↦ (hZsub hxZ).2 (hSo.interior_eq.symm ▸ hxS)⟩,
        fun ⟨hxS, hxncl⟩ ↦ ⟨hxS, fun hxSZ ↦ hxncl (subset_closure hxSZ)⟩⟩
    rw [heq]; exact hSo.inter isClosed_closure.isOpen_compl
  obtain ⟨z₀, hz₀⟩ := hZne
  obtain ⟨x₀, hx₀⟩ := closure_nonempty_iff.mp ⟨z₀, hZ_sub_cl hz₀⟩
  have hS_eq : S_Z = S := Set.Subset.antisymm hSZ_sub fun y hy ↦ by
    by_contra hy_nSZ
    obtain ⟨_, _, hp1, hp2⟩ := hconn S_Z (S \ S_Z) hSZ_open hSdiff_open
      (fun p hp ↦ (Classical.em (p ∈ S_Z)).imp_right fun hpSZ ↦ ⟨hp, hpSZ⟩)
      ⟨x₀, hSZ_sub hx₀, hx₀⟩ ⟨y, hy, ⟨hy, hy_nSZ⟩⟩
    exact hp2.2 hp1
  dsimp only [S_Z] at hS_eq; rwa [hS_eq] at hSZ_symm

/-- Local-to-clopen symmetry propagation at the critical moving-plane parameter: if `S` is a
bounded $C^1$ open set whose reflection `R '' S` coincides with `S` on an $r$-ball around at least
one boundary point, and local $r$-ball agreement holds at every interior touching point and every
orthogonal boundary tangency point, then `S` contains a nonempty `R`-symmetric clopen subset `S_Z`
at distance at least `r` from `S \ S_Z`. -/
theorem exists_symmetric_clopen_part_of_local_symm
    {r : ℝ} (hr : 0 < r) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hinit : ∃ z₀ ∈ frontier S,
      S ∩ Metric.ball z₀ r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z₀ r)
    (hint : ∀ z ∈ frontier S, inner ℝ z e < criticalMovingParam S e →
      reflectHyperplane e (criticalMovingParam S e) z ∈ frontier S →
      S ∩ Metric.ball z r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z r)
    (hbdry : ∀ z ∈ frontier S, inner ℝ z e = criticalMovingParam S e →
      inner ℝ (outwardNormal S z) e = 0 →
      S ∩ Metric.ball z r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z r) :
    ∃ S_Z : Set (EuclideanSpace ℝ (Fin n)),
      S_Z ⊆ S ∧ S_Z.Nonempty ∧ IsOpen S_Z ∧ IsOpen (S \ S_Z) ∧
      reflectHyperplane e (criticalMovingParam S e) '' S_Z = S_Z ∧
      ∀ x ∈ S_Z, ∀ y ∈ S \ S_Z, r ≤ dist x y := by
  obtain ⟨hSo, _, _, _⟩ := (isC1BoundedOpen_iff n S).mp hS
  set l := criticalMovingParam S e; set R := reflectHyperplane e l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hRinj : Function.Injective R := (reflectHyperplane_involutive he l).injective
  have hRS : IsC1BoundedOpen n (R '' S) := isC1BoundedOpen_reflectHyperplane hS he l
  have hRSo : IsOpen (R '' S) := ((isC1BoundedOpen_iff n (R '' S)).mp hRS).1
  have hRfr : frontier (R '' S) = R '' frontier S := image_reflectHyperplane_frontier he l S
  have hR_img_eq : ∀ z, S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r →
      S ∩ Metric.ball (R z) r = (R '' S) ∩ Metric.ball (R z) r := fun z heqz ↦ by
    have h1 := congrArg (R '' ·) heqz
    rw [Set.image_inter hRinj, Set.image_inter hRinj, image_reflectHyperplane_ball he l z r,
      show R '' (R '' S) = S from by
        ext x; exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hwx⟩ ↦ by rwa [← hwx, hinv w],
          fun hx ↦ ⟨R x, ⟨x, hx, rfl⟩, hinv x⟩⟩] at h1
    exact h1.symm
  set Z : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ frontier S | S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r}
  have hZ_loc : ∀ z ∈ frontier S, (∃ ρ > 0, S ∩ Metric.ball z ρ = (R '' S) ∩ Metric.ball z ρ) →
      z ∈ Z := by
    rintro z hz ⟨ρ, hρ, hloc⟩
    have hzRfr : z ∈ frontier (R '' S) :=
      (mem_frontier_iff_of_inter_eq hSo hRSo Metric.isOpen_ball hloc
        (Metric.mem_ball_self hρ)).mp hz
    have hRz_fr : R z ∈ frontier S := by
      rw [hRfr] at hzRfr; rcases hzRfr with ⟨w, hw, hwz⟩; rwa [← hwz, hinv w]
    refine ⟨hz, ?_⟩
    rcases lt_trichotomy (inner ℝ z e) l with hlt | heq | hgt
    · exact hint z hz hlt hRz_fr
    · have hRz_eq : R z = z := (reflectHyperplane_eq_self_iff he l z).mpr heq
      have hν_eq : outwardNormal S z = reflectLinear e (outwardNormal S z) := by
        calc outwardNormal S z = outwardNormal (R '' S) z :=
              outwardNormal_eq_of_inter_eq hS hRS Metric.isOpen_ball hloc
                (Metric.mem_ball_self hρ) hz
          _ = outwardNormal (R '' S) (R z) := by rw [hRz_eq]
          _ = reflectLinear e (outwardNormal S z) := outwardNormal_reflectHyperplane hS he l hz
      have hν_orth : inner ℝ (outwardNormal S z) e = 0 := by
        have h1 : (2 * inner ℝ (outwardNormal S z) e) • e = 0 := by
          have h2 := hν_eq.symm; rwa [reflectLinear_def, sub_eq_self] at h2
        exact (smul_eq_zero.mp h1).elim (fun h0 ↦ by linarith)
          (fun h0 ↦ absurd h0 (fun h ↦ by simp [h] at he))
      exact hbdry z hz heq hν_orth
    · have hRz_lt : inner ℝ (R z) e < l := by
        rw [show R z = reflectHyperplane e l z from rfl, inner_reflectHyperplane he l z]; linarith
      simpa [hinv z] using hR_img_eq (R z) (hint (R z) hRz_fr hRz_lt (by rwa [hinv z]))
  have hZ_symm : ∀ z ∈ Z, R z ∈ Z := fun z ⟨hzfr, hzeq⟩ ↦ by
    have hzRfr : z ∈ frontier (R '' S) :=
      (mem_frontier_iff_of_inter_eq hSo hRSo Metric.isOpen_ball hzeq
        (Metric.mem_ball_self hr)).mp hzfr
    have hRz_fr : R z ∈ frontier S := by
      rw [hRfr] at hzRfr; rcases hzRfr with ⟨w, hw, hwz⟩; rwa [← hwz, hinv w]
    exact ⟨hRz_fr, hR_img_eq z hzeq⟩
  have hZ_expand : ∀ z ∈ Z, ∀ w ∈ frontier S, dist z w < r → w ∈ Z := fun z hz w hw hdw ↦ by
    refine hZ_loc w hw ⟨r - dist z w, sub_pos.mpr hdw, ?_⟩
    have hsub : Metric.ball w (r - dist z w) ⊆ Metric.ball z r := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢; linarith [dist_triangle x w z, dist_comm z w]
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨((Set.ext_iff.mp hz.2 x).mp ⟨h1, hsub h2⟩).1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨((Set.ext_iff.mp hz.2 x).mpr ⟨h1, hsub h2⟩).1, h2⟩⟩
  have hZ_closed : IsClosed Z := closure_subset_iff_isClosed.mp fun w hw ↦ by
    have hwfr := isClosed_frontier.closure_subset
      (closure_mono (show Z ⊆ frontier S from fun _ h ↦ h.1) hw)
    obtain ⟨z, hzB, hzZ⟩ :=
      _root_.mem_closure_iff.mp hw _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact hZ_expand z hzZ w hwfr (by simpa [Metric.mem_ball, dist_comm] using hzB)
  have hW_closed : IsClosed (frontier S \ Z) := closure_subset_iff_isClosed.mp fun w hw ↦ by
    have hwfr := isClosed_frontier.closure_subset
      (closure_mono (show frontier S \ Z ⊆ frontier S from fun _ h ↦ h.1) hw)
    refine ⟨hwfr, fun hwZ ↦ ?_⟩
    obtain ⟨z, hzB, hzW⟩ :=
      _root_.mem_closure_iff.mp hw _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact hzW.2 (hZ_expand w hwZ z hzW.1 (by simpa [Metric.mem_ball, dist_comm] using hzB))
  set S_Z := symmSliceSet S e Z
  have hSZ_sub : S_Z ⊆ S := symmSliceSet_subset hS he
  have hSZ_symm : R '' S_Z = S_Z := symmSliceSet_reflectHyperplane he
  have hSZ_open : IsOpen S_Z := symmSliceSet_isOpen hS he hZ_closed hW_closed
  have hZsub : Z ⊆ frontier S := fun _ h ↦ h.1
  have hZeq : ∀ z ∈ Z, ∃ ρ > 0, S ∩ Metric.ball z ρ = (R '' S) ∩ Metric.ball z ρ :=
    fun _ h ↦ ⟨r, hr, h.2⟩
  have hcl_dichot := closure_symmSliceSet_subset hS he hZsub hZ_closed hW_closed hZ_symm
  have hZ_sub_cl := subset_closure_symmSliceSet hS he hZsub hZeq hZ_closed hW_closed hZ_symm
  have hSdiff_open : IsOpen (S \ S_Z) := by
    have heq : S \ S_Z = S ∩ (closure S_Z)ᶜ := by
      ext x; refine ⟨fun ⟨hxS, hxnSZ⟩ ↦ ⟨hxS, fun hxcl ↦ (hcl_dichot x hxcl).elim hxnSZ
        fun hxZ ↦ hxZ.1.2 (hSo.interior_eq.symm ▸ hxS)⟩,
        fun ⟨hxS, hxncl⟩ ↦ ⟨hxS, fun hxSZ ↦ hxncl (subset_closure hxSZ)⟩⟩
    rw [heq]; exact hSo.inter isClosed_closure.isOpen_compl
  have hSZ_ne : S_Z.Nonempty := by
    obtain ⟨z₀, hz₀, heq⟩ := hinit; exact closure_nonempty_iff.mp ⟨z₀, hZ_sub_cl ⟨hz₀, heq⟩⟩
  refine ⟨S_Z, hSZ_sub, hSZ_ne, hSZ_open, hSdiff_open, hSZ_symm, fun x hx y hy ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨w, hwfr, hdwy⟩ := exists_mem_frontier_segment hSZ_open hx hy.2
  have hwZ : w ∈ Z := (hcl_dichot w hwfr.1).resolve_left fun hwSZ ↦
    hwfr.2 (hSZ_open.interior_eq.symm ▸ hwSZ)
  have hw_nS : w ∉ S := fun hwS ↦ hwZ.1.2 (hSo.interior_eq.symm ▸ hwS)
  set C' := connectedComponentIn S y
  obtain ⟨z', hz'fr, hdwz'⟩ := exists_mem_frontier_segment hSo.connectedComponentIn
    (mem_connectedComponentIn hy.1) (fun h ↦ hw_nS (connectedComponentIn_subset S y h))
  have hz'Z : z' ∈ Z := hZ_expand w hwZ z' (hS.frontier_connectedComponent_subset hz'fr)
    (by rw [dist_comm]; linarith [dist_comm w y])
  obtain ⟨u, hu_other, huSZ⟩ := _root_.mem_closure_iff.mp (hZ_sub_cl hz'Z) _
    isClosed_closure.isOpen_compl (notMem_closure_sdiff_connectedComponent hS hz'fr.1)
  have huC' : u ∈ C' := by
    by_contra hu_nC'; exact hu_other (subset_closure ⟨hSZ_sub huSZ, hu_nC'⟩)
  obtain ⟨_, _, hp1, hp2⟩ := isPreconnected_connectedComponentIn S_Z (S \ S_Z) hSZ_open hSdiff_open
    (fun p hp ↦ by
      by_cases hpSZ : p ∈ S_Z
      · exact Or.inl hpSZ
      · exact Or.inr ⟨connectedComponentIn_subset S y hp, hpSZ⟩)
    ⟨u, huC', huSZ⟩ ⟨y, mem_connectedComponentIn hy.1, hy⟩
  exact hp2.2 hp1

/-- A set `S ⊆ ℝⁿ` is `r`-chain-connected if any two points in `S` are linked by a finite chain
of steps within connected components of `S` or across distances strictly less than `r`. -/
def IsRChainConnected (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    Relation.ReflTransGen
      (fun a b ↦ a ∈ S ∧ b ∈ S ∧
        (connectedComponentIn S a = connectedComponentIn S b ∨ dist a b < r)) x y

theorem isRChainConnected_def (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsRChainConnected r S =
      (∀ x ∈ S, ∀ y ∈ S,
        Relation.ReflTransGen
          (fun a b ↦ a ∈ S ∧ b ∈ S ∧
            (connectedComponentIn S a = connectedComponentIn S b ∨ dist a b < r)) x y) := by
  rw [IsRChainConnected]

/-- Every preconnected set is `r`-chain-connected for every `r`. -/
theorem isRChainConnected_of_isPreconnected (r : ℝ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected S) : IsRChainConnected r S := fun _ hx _ hy ↦
  Relation.ReflTransGen.single
    ⟨hx, hy, Or.inl (connectedComponentIn_eq (hconn.subset_connectedComponentIn hx subset_rfl hy))⟩

/-- On an `r`-chain-connected bounded $C^1$ open set, local $r$-ball reflection symmetry at the
critical moving plane propagates to global reflection symmetry `R '' S = S`. -/
theorem reflectHyperplane_eq_self_of_rChainConnected
    {r : ℝ} (hr : 0 < r) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsC1BoundedOpen n S)
    (hchain : IsRChainConnected r S) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hinit : ∃ z₀ ∈ frontier S,
      S ∩ Metric.ball z₀ r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z₀ r)
    (hint : ∀ z ∈ frontier S, inner ℝ z e < criticalMovingParam S e →
      reflectHyperplane e (criticalMovingParam S e) z ∈ frontier S →
      S ∩ Metric.ball z r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z r)
    (hbdry : ∀ z ∈ frontier S, inner ℝ z e = criticalMovingParam S e →
      inner ℝ (outwardNormal S z) e = 0 →
      S ∩ Metric.ball z r = (reflectHyperplane e (criticalMovingParam S e) '' S) ∩
        Metric.ball z r) :
    reflectHyperplane e (criticalMovingParam S e) '' S = S := by
  obtain ⟨S_Z, hSZ_sub, ⟨x₀, hx₀⟩, hSZ_open, hSdiff_open, hSZ_symm, hsep⟩ :=
    exists_symmetric_clopen_part_of_local_symm hr hS he hinit hint hbdry
  have hstep : ∀ a b, a ∈ S_Z →
      (a ∈ S ∧ b ∈ S ∧ (connectedComponentIn S a = connectedComponentIn S b ∨ dist a b < r)) →
      b ∈ S_Z := by
    intro a b ha ⟨_, hbS, hrel⟩
    rcases hrel with hcc | hdist
    · by_contra hb_nSZ
      obtain ⟨_, _, hp1, hp2⟩ := isPreconnected_connectedComponentIn S_Z (S \ S_Z)
        hSZ_open hSdiff_open (fun p hp ↦ by
          by_cases hpSZ : p ∈ S_Z
          · exact Or.inl hpSZ
          · exact Or.inr ⟨connectedComponentIn_subset S a hp, hpSZ⟩)
        ⟨a, mem_connectedComponentIn (hSZ_sub ha), ha⟩
        ⟨b, hcc ▸ mem_connectedComponentIn hbS, ⟨hbS, hb_nSZ⟩⟩
      exact hp2.2 hp1
    · by_contra hb_nSZ; exact not_lt_of_ge (hsep a ha b ⟨hbS, hb_nSZ⟩) hdist
  have hreach : ∀ y, Relation.ReflTransGen
      (fun a b ↦ a ∈ S ∧ b ∈ S ∧
        (connectedComponentIn S a = connectedComponentIn S b ∨ dist a b < r)) x₀ y →
      y ∈ S_Z := fun y hrel ↦ by
    induction hrel with
    | refl => exact hx₀
    | tail _ hbc ih => exact hstep _ _ ih hbc
  have hS_eq : S_Z = S :=
    Set.Subset.antisymm hSZ_sub fun y hy ↦ hreach y (hchain x₀ (hSZ_sub hx₀) y hy)
  simpa [hS_eq] using hSZ_symm

end LocalSymmetryPropagation

/-! ### 3. Clopen subsets, $r$-cluster decomposition, and separated ball unions -/

section RClusterDecomposition

variable {n : ℕ}

private lemma disjoint_closure_of_clopen_subset {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) (hUsub : U ⊆ Ω) (hUo : IsOpen U) (hVo : IsOpen (Ω \ U)) :
    Disjoint (closure U) (closure (Ω \ U)) := by
  have hfin := hΩ.finite_connectedComponents
  have hcc_sub : ∀ (A : Set (EuclideanSpace ℝ (Fin n))), A ⊆ Ω → IsOpen A → IsOpen (Ω \ A) →
      ∀ x ∈ A, connectedComponentIn Ω x ⊆ A := fun A hAsub hAo hAco x hxA y hy ↦ by
    by_contra hy_nA
    obtain ⟨_, _, hp1, hp2⟩ := isPreconnected_connectedComponentIn A (Ω \ A) hAo hAco
      (fun z hz ↦ by
        by_cases hzA : z ∈ A
        · exact Or.inl hzA
        · exact Or.inr ⟨connectedComponentIn_subset Ω x hz, hzA⟩)
      ⟨x, mem_connectedComponentIn (hAsub hxA), hxA⟩
      ⟨y, hy, ⟨connectedComponentIn_subset Ω x hy, hy_nA⟩⟩
    exact hp2.2 hp1
  classical
  have hbiU : ∀ (A : Set (EuclideanSpace ℝ (Fin n))), A ⊆ Ω → IsOpen A → IsOpen (Ω \ A) →
      A = ⋃ C ∈ hfin.toFinset.filter (fun C ↦ C ⊆ A), C := fun A hAsub hAo hAco ↦ by
    ext x
    refine ⟨fun hxA ↦ Set.mem_iUnion₂.mpr ⟨connectedComponentIn Ω x,
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨x, hAsub hxA, rfl⟩,
        hcc_sub A hAsub hAo hAco x hxA⟩, mem_connectedComponentIn (hAsub hxA)⟩, fun hx ↦ ?_⟩
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx; exact (Finset.mem_filter.mp hC).2 hxC
  have hV_cl : closure (Ω \ U) =
      ⋃ D ∈ hfin.toFinset.filter (fun C ↦ C ⊆ Ω \ U), closure D := by
    conv_lhs => rw [hbiU (Ω \ U) Set.sdiff_subset hVo (by rwa [sdiff_sdiff_eq_self hUsub])]
    exact Finset.closure_biUnion _ _
  have hU_cl : closure U = ⋃ C ∈ hfin.toFinset.filter (fun C ↦ C ⊆ U), closure C := by
    conv_lhs => rw [hbiU U hUsub hUo hVo]
    exact Finset.closure_biUnion _ _
  rw [hU_cl, hV_cl, Set.disjoint_left]
  intro p hpU hpV
  obtain ⟨C₁, hC₁, hpC⟩ := Set.mem_iUnion₂.mp hpU
  obtain ⟨C₂, hC₂, hpD⟩ := Set.mem_iUnion₂.mp hpV
  obtain ⟨x, hxΩ, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_filter.mp hC₁).1
  obtain ⟨y, _, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_filter.mp hC₂).1
  have hne : connectedComponentIn Ω x ≠ connectedComponentIn Ω y := fun heq ↦
    ((Finset.mem_filter.mp hC₂).2 (heq ▸ mem_connectedComponentIn hxΩ)).2
      ((Finset.mem_filter.mp hC₁).2 (mem_connectedComponentIn hxΩ))
  exact Set.disjoint_left.mp (hΩ.disjoint_closure_connectedComponent hne) hpC hpD

private lemma inter_compl_closure_sdiff_eq {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hUsub : U ⊆ Ω) :
    U ∩ (closure (Ω \ U))ᶜ = Ω ∩ (closure (Ω \ U))ᶜ := by
  ext y
  exact ⟨fun ⟨hyU, hyV⟩ ↦ ⟨hUsub hyU, hyV⟩, fun ⟨hyΩ, hyV⟩ ↦ ⟨by
    by_contra hy_nU; exact hyV (subset_closure ⟨hyΩ, hy_nU⟩), hyV⟩⟩

/-- The frontier of any clopen subset `U ⊆ Ω` of a bounded $C^1$ open set is contained in
`frontier Ω`. -/
theorem IsC1BoundedOpen.frontier_subset_of_clopen_subset {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) (hUsub : U ⊆ Ω) (hUo : IsOpen U) (hVo : IsOpen (Ω \ U)) :
    frontier U ⊆ frontier Ω := by
  obtain ⟨hΩo, _, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  intro p hp
  have hdisj := disjoint_closure_of_clopen_subset hΩ hUsub hUo hVo
  have hp_not_Ω : p ∉ Ω := fun h ↦
    Set.disjoint_left.mp hdisj hp.1 (subset_closure ⟨h, fun hU ↦ hp.2 (hUo.interior_eq.symm ▸ hU)⟩)
  exact ⟨closure_mono hUsub hp.1, by rwa [hΩo.interior_eq]⟩

/-- Any nonempty clopen subset of a bounded $C^1$ open set is itself a bounded $C^1$ open set. -/
theorem IsC1BoundedOpen.isC1BoundedOpen_of_clopen_subset {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) (hUsub : U ⊆ Ω) (hUne : U.Nonempty) (hUo : IsOpen U)
    (hVo : IsOpen (Ω \ U)) : IsC1BoundedOpen n U := by
  obtain ⟨hΩo, hΩb, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  have hdisj := disjoint_closure_of_clopen_subset hΩ hUsub hUo hVo
  rw [isC1BoundedOpen_iff]
  refine ⟨hUo, hΩb.subset hUsub, hUne, fun p hp ↦ ?_⟩
  obtain ⟨W, hWo, hpW, φ, hφcd, hφlt, hφeq, hφne⟩ :=
    hch p (hΩ.frontier_subset_of_clopen_subset hUsub hUo hVo hp)
  exact ⟨W ∩ (closure (Ω \ U))ᶜ, hWo.inter isClosed_closure.isOpen_compl,
    ⟨hpW, Set.disjoint_left.mp hdisj hp.1⟩, φ, hφcd.mono inter_subset_left,
    fun y ⟨hyW, hyV⟩ ↦ ⟨fun h ↦ (hφlt y hyW).mp (hUsub h), fun h ↦ by
      by_contra h'; exact hyV (subset_closure ⟨(hφlt y hyW).mpr h, h'⟩)⟩,
    fun y ⟨hyW, hyV⟩ ↦ (mem_frontier_iff_of_inter_eq hUo hΩo isClosed_closure.isOpen_compl
      (inter_compl_closure_sdiff_eq hUsub) hyV).trans (hφeq y hyW), hφne⟩

/-- Any nonempty clopen subset of a bounded $C^{1,\gamma}$ open set is itself a bounded
$C^{1,\gamma}$ open set. -/
theorem isC1HolderBoundedOpen_of_clopen_subset {γ : ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n γ Ω)
    (hUsub : U ⊆ Ω) (hUne : U.Nonempty) (hUo : IsOpen U) (hVo : IsOpen (Ω \ U)) :
    IsC1HolderBoundedOpen n γ U := by
  have hC1 : IsC1BoundedOpen n Ω := IsC1HolderBoundedOpen.isC1BoundedOpen hΩ
  obtain ⟨hΩo, hΩb, _, hch⟩ := (isC1HolderBoundedOpen_iff n γ Ω).mp hΩ
  have hdisj := disjoint_closure_of_clopen_subset hC1 hUsub hUo hVo
  rw [isC1HolderBoundedOpen_iff]
  refine ⟨hUo, hΩb.subset hUsub, hUne, fun p hp ↦ ?_⟩
  obtain ⟨W, hWo, hpW, φ, hφcd, hφlt, hφeq, hφne, M, hM, hhold⟩ :=
    hch p (hC1.frontier_subset_of_clopen_subset hUsub hUo hVo hp)
  exact ⟨W ∩ (closure (Ω \ U))ᶜ, hWo.inter isClosed_closure.isOpen_compl,
    ⟨hpW, Set.disjoint_left.mp hdisj hp.1⟩, φ, hφcd.mono inter_subset_left,
    fun y ⟨hyW, hyV⟩ ↦ ⟨fun h ↦ (hφlt y hyW).mp (hUsub h), fun h ↦ by
      by_contra h'; exact hyV (subset_closure ⟨(hφlt y hyW).mpr h, h'⟩)⟩,
    fun y ⟨hyW, hyV⟩ ↦ (mem_frontier_iff_of_inter_eq hUo hΩo isClosed_closure.isOpen_compl
      (inter_compl_closure_sdiff_eq hUsub) hyV).trans (hφeq y hyW), hφne,
    M, hM, fun y hy z hz ↦ hhold y hy.1 z hz.1⟩

/-- Along the frontier of a nonempty clopen subset `U ⊆ Ω`, the outward unit normal of `U` agrees
with that of `Ω`. -/
theorem IsC1BoundedOpen.outwardNormal_of_clopen_subset {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) (hUsub : U ⊆ Ω) (hUne : U.Nonempty) (hUo : IsOpen U)
    (hVo : IsOpen (Ω \ U)) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier U) :
    outwardNormal U p = outwardNormal Ω p :=
  outwardNormal_eq_of_inter_eq (hΩ.isC1BoundedOpen_of_clopen_subset hUsub hUne hUo hVo) hΩ
    isClosed_closure.isOpen_compl (inter_compl_closure_sdiff_eq hUsub)
    (Set.disjoint_left.mp (disjoint_closure_of_clopen_subset hΩ hUsub hUo hVo) hp.1) hp

/-- Decomposition of any bounded $C^1$ open set into finitely many nonempty $r$-chain-connected
$C^1$ clusters whose closures are pairwise separated by distance at least `r`. -/
theorem exists_rCluster_decomposition {r : ℝ} (_hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω) :
    ∃ (k : ℕ) (_ : 0 < k) (S : Fin k → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsC1BoundedOpen n (S i)) ∧
      (∀ i, IsRChainConnected r (S i)) ∧
      (∀ i, S i ⊆ Ω ∧ IsOpen (Ω \ S i) ∧ frontier (S i) ⊆ frontier Ω ∧
        ∀ x ∈ frontier (S i), outwardNormal (S i) x = outwardNormal Ω x) ∧
      (∀ γ, IsC1HolderBoundedOpen n γ Ω → ∀ i, IsC1HolderBoundedOpen n γ (S i)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ closure (S i), ∀ y ∈ closure (S j), r ≤ dist x y) ∧
      Ω = ⋃ i, S i := by
  obtain ⟨hΩo, _, hΩne, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  let step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop := fun a b ↦
    a ∈ Ω ∧ b ∈ Ω ∧ (connectedComponentIn Ω a = connectedComponentIn Ω b ∨ dist a b < r)
  let eqv := Relation.ReflTransGen step
  have heqv_symm : ∀ {a b}, eqv a b → eqv b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.head
          ⟨hbc.2.1, hbc.1, hbc.2.2.imp Eq.symm fun hd ↦ by rwa [dist_comm]⟩ ih
  let cl : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun x ↦ {y ∈ Ω | eqv x y}
  have hcl_eq : ∀ {x y}, x ∈ Ω → y ∈ cl x → cl y = cl x := fun _ ⟨_, hxy⟩ ↦ by
    ext z
    exact ⟨fun ⟨hz, hyz⟩ ↦ ⟨hz, hxy.trans hyz⟩, fun ⟨hz, hxz⟩ ↦ ⟨hz, (heqv_symm hxy).trans hxz⟩⟩
  have hcl_open : ∀ x ∈ Ω, IsOpen (cl x) := fun _ _ ↦ isOpen_iff_forall_mem_open.mpr fun y hy ↦
    ⟨connectedComponentIn Ω y, fun z hz ↦ ⟨connectedComponentIn_subset Ω y hz,
      hy.2.tail ⟨hy.1, connectedComponentIn_subset Ω y hz, Or.inl (connectedComponentIn_eq hz)⟩⟩,
      hΩo.connectedComponentIn, mem_connectedComponentIn hy.1⟩
  have hcl_compl_open : ∀ x ∈ Ω, IsOpen (Ω \ cl x) := fun _ _ ↦
    isOpen_iff_forall_mem_open.mpr fun y hy ↦
      ⟨connectedComponentIn Ω y, fun z hz ↦ ⟨connectedComponentIn_subset Ω y hz,
        fun ⟨_, hxz⟩ ↦ hy.2 ⟨hy.1, hxz.tail ⟨connectedComponentIn_subset Ω y hz, hy.1,
          Or.inl (connectedComponentIn_eq hz).symm⟩⟩⟩,
        hΩo.connectedComponentIn, mem_connectedComponentIn hy.1⟩
  set 𝒦 : Set (Set (EuclideanSpace ℝ (Fin n))) := {K | ∃ x ∈ Ω, K = cl x}
  have h𝒦_fin : 𝒦.Finite := by
    classical
    let rep : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
      fun C ↦ if h : C.Nonempty then h.choose else 0
    refine (hΩ.finite_connectedComponents.image fun C ↦ cl (rep C)).subset ?_
    rintro K ⟨x, hxΩ, rfl⟩
    have hCne : (connectedComponentIn Ω x).Nonempty := ⟨x, mem_connectedComponentIn hxΩ⟩
    have hrep_in : rep (connectedComponentIn Ω x) ∈ connectedComponentIn Ω x := by
      simp only [rep, hCne, ↓reduceDIte]; exact hCne.choose_spec
    have hrep_Ω := connectedComponentIn_subset Ω x hrep_in
    exact ⟨connectedComponentIn Ω x, ⟨x, hxΩ, rfl⟩, hcl_eq hxΩ ⟨hrep_Ω,
      Relation.ReflTransGen.single ⟨hxΩ, hrep_Ω, Or.inl (connectedComponentIn_eq hrep_in)⟩⟩⟩
  classical
  let s := h𝒦_fin.toFinset
  have hk_pos : 0 < s.card := Finset.card_pos.mpr (by
    obtain ⟨x, hx⟩ := hΩne; exact ⟨cl x, h𝒦_fin.mem_toFinset.mpr ⟨x, hx, rfl⟩⟩)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let S : Fin s.card → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (eFin i).1
  have hS_mem : ∀ i, ∃ x ∈ Ω, S i = cl x := fun i ↦ h𝒦_fin.mem_toFinset.mp (eFin i).2
  have hS_sub : ∀ i, S i ⊆ Ω := fun i ↦ by
    obtain ⟨_, _, hx⟩ := hS_mem i; rw [hx]; exact fun _ h ↦ h.1
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ by
    obtain ⟨x, hxΩ, hx⟩ := hS_mem i; exact ⟨x, hx ▸ ⟨hxΩ, Relation.ReflTransGen.refl⟩⟩
  have hS_open : ∀ i, IsOpen (S i) := fun i ↦ by
    obtain ⟨x, hxΩ, hx⟩ := hS_mem i; rw [hx]; exact hcl_open x hxΩ
  have hS_compl_open : ∀ i, IsOpen (Ω \ S i) := fun i ↦ by
    obtain ⟨x, hxΩ, hx⟩ := hS_mem i; rw [hx]; exact hcl_compl_open x hxΩ
  refine ⟨s.card, hk_pos, S,
    fun i ↦ hΩ.isC1BoundedOpen_of_clopen_subset (hS_sub i) (hS_ne i) (hS_open i) (hS_compl_open i),
    ?_, fun i ↦ ⟨hS_sub i, hS_compl_open i,
      hΩ.frontier_subset_of_clopen_subset (hS_sub i) (hS_open i) (hS_compl_open i),
      fun x hx ↦ hΩ.outwardNormal_of_clopen_subset (hS_sub i) (hS_ne i) (hS_open i)
        (hS_compl_open i) hx⟩,
    fun γ hΩγ i ↦ isC1HolderBoundedOpen_of_clopen_subset hΩγ (hS_sub i) (hS_ne i) (hS_open i)
      (hS_compl_open i), ?_, ?_⟩
  · intro i; obtain ⟨_, _, hSi⟩ := hS_mem i
    have hcc_eq : ∀ a ∈ S i, connectedComponentIn (S i) a = connectedComponentIn Ω a := fun a ha ↦
      Set.Subset.antisymm (connectedComponentIn_mono a (hS_sub i))
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hS_sub i ha)) fun z hz ↦ by
            rw [hSi] at ha ⊢
            exact ⟨connectedComponentIn_subset Ω a hz,
              ha.2.tail ⟨ha.1, connectedComponentIn_subset Ω a hz,
                Or.inl (connectedComponentIn_eq hz)⟩⟩)
    intro a ha b hb
    have lift : ∀ {u v}, u ∈ S i → eqv u v →
        Relation.ReflTransGen (fun p q ↦ p ∈ S i ∧ q ∈ S i ∧
          (connectedComponentIn (S i) p = connectedComponentIn (S i) q ∨ dist p q < r)) u v := by
      intro u v hu huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q hup hpq ih =>
        have hp : p ∈ S i := by rw [hSi] at hu ⊢; exact ⟨hpq.1, hu.2.trans hup⟩
        have hq : q ∈ S i := by rw [hSi] at hu ⊢; exact ⟨hpq.2.1, (hu.2.trans hup).tail hpq⟩
        exact ih.tail ⟨hp, hq, by rw [hcc_eq p hp, hcc_eq q hq]; exact hpq.2.2⟩
    exact lift ha (by rw [hSi] at ha hb; exact (heqv_symm ha.2).trans hb.2)
  · intro i j hij x hx y hy; by_contra hlt; push Not at hlt
    set ε := (r - dist x y) / 2 with hε_def
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    obtain ⟨a, haB, haSi⟩ := _root_.mem_closure_iff.mp hx _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    obtain ⟨b, hbB, hbSj⟩ := _root_.mem_closure_iff.mp hy _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    have hdab : dist a b < r := by
      linarith [hε_def, Metric.mem_ball.mp haB, Metric.mem_ball.mp hbB,
        dist_triangle a x y, dist_triangle a y b, dist_comm b y]
    obtain ⟨xi, hxiΩ, hSi⟩ := hS_mem i; obtain ⟨xj, hxjΩ, hSj⟩ := hS_mem j
    have ha_cl : a ∈ cl xi := hSi ▸ haSi; have hb_cl : b ∈ cl xj := hSj ▸ hbSj
    have hSeq : S i = S j := by
      rw [hSi, hSj, ← hcl_eq hxiΩ ha_cl, ← hcl_eq hxjΩ hb_cl,
        hcl_eq ha_cl.1 ⟨hb_cl.1, Relation.ReflTransGen.single ⟨ha_cl.1, hb_cl.1, Or.inr hdab⟩⟩]
    exact hij (eFin.injective (Subtype.ext hSeq))
  · ext x
    refine ⟨fun hxΩ ↦ Set.mem_iUnion.mpr ⟨eFin.symm ⟨cl x, h𝒦_fin.mem_toFinset.mpr ⟨x, hxΩ, rfl⟩⟩,
      ?_⟩, fun hx ↦ by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact hS_sub i hi⟩
    change x ∈ (eFin (eFin.symm ⟨cl x, h𝒦_fin.mem_toFinset.mpr ⟨x, hxΩ, rfl⟩⟩)).1
    rw [Equiv.apply_symm_apply]; exact ⟨hxΩ, Relation.ReflTransGen.refl⟩

/-- If `J` vanishes outside `Metric.ball 0 r` and `S ⊆ Ω` is separated from `Ω \ S` at `x` by
distance at least `r`, then `nonlocalCurvature J S x = nonlocalCurvature J Ω x`. -/
theorem nonlocalCurvature_eq_of_dist_sdiff_ge {r : ℝ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJsupp : ∀ z, r ≤ ‖z‖ → J z = 0)
    {S Ω : Set (EuclideanSpace ℝ (Fin n))} (hSsub : S ⊆ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hsep : ∀ y ∈ Ω \ S, r ≤ dist x y) :
    nonlocalCurvature J S x = nonlocalCurvature J Ω x := by
  rw [nonlocalCurvature_def, nonlocalCurvature_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  by_cases hyS : y ∈ S
  · rw [signedIndicator_of_mem hyS, signedIndicator_of_mem (hSsub hyS)]
  · by_cases hyΩ : y ∈ Ω
    · rw [hJsupp (x - y) (by simpa [dist_eq_norm] using hsep y ⟨hyΩ, hyS⟩), zero_mul, zero_mul]
    · rw [signedIndicator_of_notMem hyS, signedIndicator_of_notMem hyΩ]

/-- A finite nonempty union of open balls whose closures are pairwise at distance at least `r > 0`
satisfies `IsSeparatedBallUnion r`. -/
theorem isSeparatedBallUnion_of_rCluster_balls {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k)
    {c : Fin k → EuclideanSpace ℝ (Fin n)} {R : Fin k → ℝ} (hR : ∀ i, 0 < R i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ closure (Metric.ball (c i) (R i)),
      ∀ y ∈ closure (Metric.ball (c j) (R j)), r ≤ dist x y)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω = ⋃ i, Metric.ball (c i) (R i)) :
    IsSeparatedBallUnion r Ω := by
  rw [isSeparatedBallUnion_def]
  refine ⟨k, hk, c, R, hR, fun i j hij ↦ ?_, hΩ⟩
  have hcl_i := closure_ball (c i) (hR i).ne'
  have hcl_j := closure_ball (c j) (hR j).ne'
  have hne_c : c i ≠ c j := fun heq ↦ by
    have := hsep i j hij (c i) (hcl_i ▸ Metric.mem_closedBall_self (hR i).le)
      (c i) (by rw [heq, hcl_j]; exact Metric.mem_closedBall_self (hR j).le)
    rw [dist_self] at this; linarith
  set d := dist (c i) (c j); have hd_pos : 0 < d := dist_pos.mpr hne_c
  set u := d⁻¹ • (c j - c i)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hd_pos.ne']
  have hdu : c j - c i = d • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  have hx_mem : c i + R i • u ∈ closure (Metric.ball (c i) (R i)) := by
    rw [hcl_i, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul_unit (hR i).le hu]
  have hRR_le : R i + R j ≤ d := by
    by_contra hlt; push Not at hlt
    by_cases hRi : d ≤ R i
    · have := hsep i j hij (c j) (hcl_i ▸ Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hRi))
        (c j) (hcl_j ▸ Metric.mem_closedBall_self (hR j).le)
      rw [dist_self] at this; linarith
    · push Not at hRi
      have hx2 : c i + R i • u ∈ closure (Metric.ball (c j) (R j)) := by
        rw [hcl_j, Metric.mem_closedBall, dist_comm, dist_eq_norm,
          show c j - (c i + R i • u) = (d - R i) • u by
            calc c j - (c i + R i • u) = (c j - c i) - R i • u := by abel
              _ = (d - R i) • u := by rw [hdu, sub_smul],
          norm_smul_unit (sub_pos.mpr hRi).le hu]; linarith
      have := hsep i j hij _ hx_mem _ hx2; rw [dist_self] at this; linarith
  have hy_mem : c j - R j • u ∈ closure (Metric.ball (c j) (R j)) := by
    rw [hcl_j, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      norm_smul_unit (hR j).le hu]
  have hdxy : dist (c i + R i • u) (c j - R j • u) = d - R i - R j := by
    rw [dist_comm, dist_eq_norm, show (c j - R j • u) - (c i + R i • u) = (d - R i - R j) • u by
      calc (c j - R j • u) - (c i + R i • u) = (c j - c i) - R i • u - R j • u := by abel
        _ = (d - R i - R j) • u := by rw [hdu]; module, norm_smul_unit (by linarith) hu]
  linarith [hsep i j hij _ hx_mem _ hy_mem]

end RClusterDecomposition

/-! ### 4. Strict radius monotonicity of ball curvature in dimension $n \ge 2$ -/

section BallRadiusMonotonicity

variable {n : ℕ}

private lemma nonlocalCurvature_ball_translate {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (c p : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    nonlocalCurvature J (Metric.ball c R) p = nonlocalCurvature J (Metric.ball 0 R) (p - c) := by
  rw [nonlocalCurvature_def, nonlocalCurvature_def, ← integral_add_right_eq_self
    (fun z ↦ J ((p - c) - z) * signedIndicator (Metric.ball 0 R) z) (-c)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hmem : y + -c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ↔ y ∈ Metric.ball c R := by
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [show (p - c) - (y + -c) = p - y by abel]
  by_cases hy : y ∈ Metric.ball c R
  · rw [signedIndicator_of_mem hy, signedIndicator_of_mem (hmem.mpr hy)]
  · rw [signedIndicator_of_notMem hy, signedIndicator_of_notMem (mt hmem.mp hy)]

/-- In dimension `n ≥ 2`, the nonlocal mean curvature of a Euclidean ball is strictly decreasing in
the radius for any radial, integrable, nonnegative kernel strictly positive on `B_r \ {0}`. -/
theorem nonlocalCurvature_ball_strictAnti_radius (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJrad : ∀ x y, ‖x‖ = ‖y‖ → J x = J y)
    (hJint : Integrable J volume)
    (hJnn : ∀ z, 0 ≤ J z)
    (hJpos : ∀ z, 0 < ‖z‖ → ‖z‖ < r → 0 < J z)
    {c₁ c₂ p₁ p₂ : EuclideanSpace ℝ (Fin n)} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hp₁ : p₁ ∈ frontier (Metric.ball c₁ R₁))
    (hp₂ : p₂ ∈ frontier (Metric.ball c₂ R₂)) :
    nonlocalCurvature J (Metric.ball c₂ R₂) p₂ < nonlocalCurvature J (Metric.ball c₁ R₁) p₁ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : inner ℝ e₀ e₁ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h0 : i = ⟨0, by omega⟩
    · have h1 : i ≠ ⟨1, by omega⟩ := fun heq ↦ by
        have := congrArg Fin.val (h0.symm.trans heq); simp at this
      simp [e₁, h1]
    · simp [e₀, h0]
  set x₀ := R₂ • e₀
  set B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₂
  set B₁ := Metric.ball ((R₂ - R₁) • e₀) R₁
  have hcurv₂ : nonlocalCurvature J (Metric.ball c₂ R₂) p₂ = nonlocalCurvature J B₂ x₀ := by
    rw [nonlocalCurvature_ball_translate]
    obtain ⟨H₂, hH₂⟩ := nonlocalCurvature_ball_const hJrad (0 : EuclideanSpace ℝ (Fin n)) R₂
    have hp₂s : p₂ - c₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
      rw [frontier_ball c₂ hR₂.ne'] at hp₂; simpa [Metric.mem_sphere, dist_eq_norm] using hp₂
    rw [hH₂ _ hp₂s, hH₂ _ (by rw [Metric.mem_sphere, dist_zero_right, norm_smul_unit hR₂.le he₀])]
  have hcurv₁ : nonlocalCurvature J (Metric.ball c₁ R₁) p₁ = nonlocalCurvature J B₁ x₀ := by
    conv_lhs => rw [nonlocalCurvature_ball_translate]
    conv_rhs => rw [nonlocalCurvature_ball_translate]
    obtain ⟨H₁, hH₁⟩ := nonlocalCurvature_ball_const hJrad (0 : EuclideanSpace ℝ (Fin n)) R₁
    have hp₁s : p₁ - c₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
      rw [frontier_ball c₁ hR₁.ne'] at hp₁; simpa [Metric.mem_sphere, dist_eq_norm] using hp₁
    rw [hH₁ _ hp₁s, hH₁ _ (by rw [Metric.mem_sphere, dist_zero_right,
      show x₀ - (R₂ - R₁) • e₀ = R₁ • e₀ by simp only [x₀]; module, norm_smul_unit hR₁.le he₀])]
  rw [hcurv₂, hcurv₁]
  have hB₁_sub : B₁ ⊆ B₂ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy; rw [Metric.mem_ball, dist_zero_right]
    calc ‖y‖ = ‖(y - (R₂ - R₁) • e₀) + (R₂ - R₁) • e₀‖ := by abel_nf
      _ ≤ ‖y - (R₂ - R₁) • e₀‖ + ‖(R₂ - R₁) • e₀‖ := norm_add_le _ _
      _ = ‖y - (R₂ - R₁) • e₀‖ + (R₂ - R₁) := by rw [norm_smul_unit (sub_pos.mpr hR₁₂).le he₀]
      _ < R₂ := by linarith
  have hJshift : Integrable (fun y ↦ J (x₀ - y)) volume := by
    simpa [neg_sub] using (hJint.comp_neg).comp_sub_right x₀
  rw [nonlocalCurvature_eq_integral_sub_two_mul hJint measurableSet_ball x₀,
    nonlocalCurvature_eq_integral_sub_two_mul hJint measurableSet_ball x₀]
  have hsplit : ∫ y in B₂, J (x₀ - y) = (∫ y in B₂ \ B₁, J (x₀ - y)) + ∫ y in B₁, J (x₀ - y) := by
    rw [← setIntegral_union disjoint_sdiff_self_left measurableSet_ball
      hJshift.integrableOn hJshift.integrableOn, sdiff_union_of_subset hB₁_sub]
  suffices hpos : 0 < ∫ y in B₂ \ B₁, J (x₀ - y) by linarith
  set s := min (R₂ - R₁) r / 4 with hs_def
  have hs_pos : 0 < s := by positivity
  have hs_lt_diff : s < R₂ - R₁ := by linarith [hs_def, min_le_left (R₂ - R₁) r]
  have hs_lt_r : s < r / 2 := by linarith [hs_def, min_le_right (R₂ - R₁) r]
  set t := s ^ 2 / (R₁ + R₂)
  have ht_pos : 0 < t := by positivity
  have ht_lt_s : t < s := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  set w := (R₂ - t) • e₀ + s • e₁
  have hnorm_orth : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁, mul_one, mul_one,
      sq_abs, sq_abs]; ring
  have hts : t * (R₁ + R₂) = s ^ 2 := div_mul_cancel₀ _ (by linarith)
  have hwB₂ : w ∈ B₂ := by
    rw [Metric.mem_ball, dist_zero_right]; have := hnorm_orth (R₂ - t) s; nlinarith [norm_nonneg w]
  have hw_out : w ∉ closure B₁ := by
    rw [closure_ball _ hR₁.ne', Metric.mem_closedBall, dist_eq_norm, not_le]
    have hsq : ‖w - (R₂ - R₁) • e₀‖ ^ 2 = (R₁ - t) ^ 2 + s ^ 2 := by
      rw [show w - (R₂ - R₁) • e₀ = (R₁ - t) • e₀ + s • e₁ by simp only [w]; module]
      exact hnorm_orth (R₁ - t) s
    nlinarith [norm_nonneg (w - (R₂ - R₁) • e₀)]
  have hwx₀_sq : ‖x₀ - w‖ ^ 2 = t ^ 2 + (-s) ^ 2 := by
    rw [show x₀ - w = t • e₀ + (-s) • e₁ by simp only [x₀, w]; module]; exact hnorm_orth t (-s)
  have hwx₀_ne : w ≠ x₀ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hwx₀_sq; nlinarith
  have hwx₀_ball : w ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]; nlinarith [norm_nonneg (x₀ - w)]
  set U := B₂ ∩ (closure B₁)ᶜ ∩ Metric.ball x₀ r ∩ ({x₀}ᶜ)
  have hUo : IsOpen U :=
    ((Metric.isOpen_ball.inter isClosed_closure.isOpen_compl).inter Metric.isOpen_ball).inter
      isClosed_singleton.isOpen_compl
  have hUsub : U ⊆ B₂ \ B₁ := fun y hy ↦ ⟨hy.1.1.1, fun hyB₁ ↦ hy.1.1.2 (subset_closure hyB₁)⟩
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hJshift.integrableOn
    (ae_of_all _ fun y ↦ hJnn (x₀ - y)) (Eventually.of_forall hUsub))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ hJnn (x₀ - y)) hJshift.integrableOn]
  refine lt_of_lt_of_le (hUo.measure_pos volume ⟨w, ⟨⟨⟨hwB₂, hw_out⟩, hwx₀_ball⟩, hwx₀_ne⟩⟩)
    (measure_mono fun y hy ↦ ⟨ne_of_gt (hJpos (x₀ - y)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy.2)))
      (by have hb : y ∈ Metric.ball x₀ r := hy.1.2
          rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hb)), hy⟩)

/-- In dimension `n ≥ 2`, a separated ball union with constant nonlocal mean curvature for a radial
integrable nonnegative kernel supported in `B_r` and positive on `B_r \ {0}` has all balls of equal
radius. -/
theorem isEqualRadiusSeparatedBallUnion_of_const_nonlocalCurvature (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJrad : ∀ x y, ‖x‖ = ‖y‖ → J x = J y)
    (hJint : Integrable J volume)
    (hJnn : ∀ z, 0 ≤ J z)
    (hJpos : ∀ z, 0 < ‖z‖ → ‖z‖ < r → 0 < J z)
    (hJsupp : ∀ z, r ≤ ‖z‖ → J z = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hsep : IsSeparatedBallUnion r Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature J Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω := by
  rw [isSeparatedBallUnion_def] at hsep
  obtain ⟨k, hk, c, R, hR, hdist, rfl⟩ := hsep
  obtain ⟨H₀, hH₀⟩ := hconst
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpi_fr : ∀ j : Fin k, c j + R j • e₀ ∈ frontier (Metric.ball (c j) (R j)) := fun j ↦ by
    rw [frontier_ball (c j) (hR j).ne', Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
      norm_smul_unit (hR j).le he₀]
  have hval : ∀ i : Fin k,
      nonlocalCurvature J (Metric.ball (c i) (R i)) (c i + R i • e₀) = H₀ := by
    intro i; set pi := c i + R i • e₀
    have hpi_dist : dist pi (c i) = R i := by
      rw [dist_eq_norm, show pi - c i = R i • e₀ by simp [pi], norm_smul_unit (hR i).le he₀]
    have hpi_fr_Ω : pi ∈ frontier (⋃ j, Metric.ball (c j) (R j)) := by
      refine ⟨closure_mono (Set.subset_iUnion (fun j ↦ Metric.ball (c j) (R j)) i) (hpi_fr i).1,
        ?_⟩
      rw [(isOpen_iUnion fun _ ↦ Metric.isOpen_ball).interior_eq]
      intro hmem; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      by_cases hij : i = j
      · subst hij; rw [Metric.mem_ball, hpi_dist] at hj; exact lt_irrefl _ hj
      · have htri := dist_triangle (c i) pi (c j)
        rw [dist_comm (c i) pi, hpi_dist] at htri; rw [Metric.mem_ball] at hj
        linarith [hdist i j hij]
    have hsep_i : ∀ y ∈ (⋃ j, Metric.ball (c j) (R j)) \ Metric.ball (c i) (R i),
        r ≤ dist pi y := by
      rintro y ⟨hyU, hyni⟩; obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyU
      have h1 := dist_triangle (c i) pi y; have h2 := dist_triangle (c i) y (c j)
      rw [dist_comm (c i) pi, hpi_dist] at h1; rw [Metric.mem_ball] at hyj
      linarith [hdist i j (fun h ↦ hyni (h ▸ hyj))]
    rw [nonlocalCurvature_eq_of_dist_sdiff_ge hJsupp
      (Set.subset_iUnion (fun j ↦ Metric.ball (c j) (R j)) i) hsep_i]
    exact hH₀ pi hpi_fr_Ω
  let i₀ : Fin k := ⟨0, hk⟩
  have hR_eq : ∀ i : Fin k, R i = R i₀ := fun i ↦ by
    rcases lt_trichotomy (R i) (R i₀) with hlt | heq | hgt
    · linarith [nonlocalCurvature_ball_strictAnti_radius hn hr hJrad hJint hJnn hJpos
        (hR i) hlt (hpi_fr i) (hpi_fr i₀), hval i, hval i₀]
    · exact heq
    · linarith [nonlocalCurvature_ball_strictAnti_radius hn hr hJrad hJint hJnn hJpos
        (hR i₀) hgt (hpi_fr i₀) (hpi_fr i), hval i, hval i₀]
  rw [isEqualRadiusSeparatedBallUnion_def]
  refine ⟨k, hk, c, R i₀, hR i₀, fun i j hij ↦ ?_, by ext x; simp only [Set.mem_iUnion, hR_eq]⟩
  have := hdist i j hij; rw [hR_eq i, hR_eq j] at this; linarith

end BallRadiusMonotonicity

end Papers.arxiv_2212_01530
