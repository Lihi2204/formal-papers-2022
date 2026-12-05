module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.Defs

import Mathlib.Analysis.Convex.Measure
import Mathlib.Basic.Real.Basic

/-!
# Bieberbach Equal-Volume Theorem and Lattice-Point Counting (`arXiv:2204.01077`, §3.1)

Formalization of the equal-volume property (Bieberbach) for Brillouin zones of the standard
integer lattice $\mathbb{Z}^d$, the $d$-dimensional Gauss-circle lattice-point counting bounds
in open and closed Euclidean balls, and distance-extremum / non-degeneracy lemmas for bounded
perturbations of $\mathbb{Z}^d$.

## Main declarations

- `unitCubeAround`, `volume_unitCubeAround`, `aedisjoint_unitCubeAround`
- `voronoiCell_stdEuclideanLattice_eq_unitCube`, `volume_voronoiCell_stdEuclideanLattice`,
  `covolume_stdEuclideanLattice`
- `isAddFundamentalDomain_brillouinZone`, `volume_brillouinZone_intLattice`,
  `volume_brillouinDom_intLattice`
- `card_intLattice_inter_closedBall_le`, `card_intLattice_inter_closedBall_lt`,
  `le_card_intLattice_inter_ball`, `lt_card_intLattice_inter_ball`
- `zoneMinDist_le_dist`, `dist_le_zoneMaxDist`, `exists_norm_eq_zoneMinDist`,
  `exists_norm_eq_zoneMaxDist`, `zoneMinDist_lt_zoneMaxDist`

## Source correspondence

- `Brillouin_20240318.tex` (Section 3.1, lines 515–543,
  ).

## Formalization Notes

None (the Gauss-circle counting bounds in  hold non-strictly for `d = 1`
and strictly for `2 ≤ d`).
-/

public section

namespace Papers.arxiv_2204_01077

open MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace

section UnitCubesAndBieberbach

variable {d : ℕ}

/-- The closed axis-aligned unit cube $a + [-1/2, 1/2]^d$ centered at $a \in \mathbb{R}^d$. -/
def unitCubeAround (a : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i : Fin d, |z i - a i| ≤ 1 / 2}

/-- Definitional unfolding of `unitCubeAround`. -/
lemma unitCubeAround_def (a : EuclideanSpace ℝ (Fin d)) :
    unitCubeAround a = {z | ∀ i : Fin d, |z i - a i| ≤ 1 / 2} := by rfl

/-- Membership characterization for `unitCubeAround`. -/
@[simp, grind =]
theorem mem_unitCubeAround_iff {a z : EuclideanSpace ℝ (Fin d)} :
    z ∈ unitCubeAround a ↔ ∀ i : Fin d, |z i - a i| ≤ 1 / 2 := by rfl

/-- Translation identity `unitCubeAround a = a +ᵥ unitCubeAround 0`. -/
theorem unitCubeAround_eq_vadd (a : EuclideanSpace ℝ (Fin d)) :
    unitCubeAround a = a +ᵥ unitCubeAround (0 : EuclideanSpace ℝ (Fin d)) := by
  ext z
  simp only [mem_unitCubeAround_iff, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun hz ↦ ⟨z - a, fun i ↦ by simpa [sub_zero] using hz i, add_sub_cancel a z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩ i
  simpa [sub_zero] using hw i

/-- Every shifted unit cube `unitCubeAround a` is closed. -/
theorem isClosed_unitCubeAround (a : EuclideanSpace ℝ (Fin d)) :
    IsClosed (unitCubeAround a) := by
  have heq : unitCubeAround a =
      ⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | |z i - a i| ≤ 1 / 2} := by
    ext z; simp [mem_unitCubeAround_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs)

/-- Every shifted unit cube `unitCubeAround a` is measurable. -/
theorem measurableSet_unitCubeAround (a : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (unitCubeAround a) :=
  (isClosed_unitCubeAround a).measurableSet

/-- Any point in `unitCubeAround a` lies within distance `√d / 2` of `a`. -/
theorem dist_le_half_sqrt_of_mem_unitCubeAround {a z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ unitCubeAround a) : dist z a ≤ Real.sqrt d / 2 := by
  have hsq : dist z a ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖(z - a) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          obtain ⟨hlo, hhi⟩ := abs_le.1 (mem_unitCubeAround_iff.1 hz i)
          nlinarith
      _ = (d : ℝ) / 2 ^ 2 := by simp; ring
  nlinarith [dist_nonneg (x := z) (y := a), Real.sqrt_nonneg d]

/-- The shifted unit cubes centered at points of `ℤᵈ` cover `ℝᵈ`. -/
theorem exists_mem_intLattice_mem_unitCubeAround (z : EuclideanSpace ℝ (Fin d)) :
    ∃ a ∈ intLattice d, z ∈ unitCubeAround a := by
  let k : Fin d → ℤ := fun i ↦ ⌊z i + 1 / 2⌋
  refine ⟨intVec k, intVec_mem_intLattice k, mem_unitCubeAround_iff.2 fun i ↦ ?_⟩
  have h1 : z i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one (z i + 1 / 2)
  have h2 : (k i : ℝ) ≤ z i + 1 / 2 := Int.floor_le (z i + 1 / 2)
  rw [intVec_apply, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The Voronoi cell of `0` relative to the standard Euclidean lattice `ℤᵈ` is `[-1/2, 1/2]ᵈ`. -/
theorem voronoiCell_stdEuclideanLattice_eq_unitCube (d : ℕ) :
    ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ 1 / 2} := by
  ext x; rw [ZLattice.mem_voronoiCell_iff]
  refine ⟨fun hx i ↦ ?_, fun hx y hyL ↦ ?_⟩
  · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have he_mem : e ∈ ZLattice.stdEuclideanLattice d :=
      ZLattice.mem_stdEuclideanLattice_iff.2 fun j ↦ by
        by_cases hji : j = i <;> [exact ⟨1, by simp [e, hji]⟩; exact ⟨0, by simp [e, hji]⟩]
    have hsq₁ : ‖x‖ ^ 2 ≤ ‖x - e‖ ^ 2 := by
      nlinarith [hx e he_mem, norm_nonneg x, norm_nonneg (x - e)]
    have hsq₂ : ‖x‖ ^ 2 ≤ ‖x - -e‖ ^ 2 := by
      nlinarith [hx (-e) ((ZLattice.stdEuclideanLattice d).neg_mem he_mem),
        norm_nonneg x, norm_nonneg (x - -e)]
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_right] at hsq₁
    rw [sub_neg_eq_add, norm_add_sq_real, EuclideanSpace.inner_single_right] at hsq₂
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    rw [he_norm] at hsq₁ hsq₂
    simp only [one_mul, RCLike.conj_to_real] at hsq₁ hsq₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := ZLattice.mem_stdEuclideanLattice_iff.1 hyL i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hm]
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hx i)
      rcases lt_trichotomy m 0 with hm' | rfl | hm'
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith
      · simp
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-- `unitCubeAround 0` coincides with `ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d)`. -/
theorem unitCubeAround_zero_eq_voronoiCell (d : ℕ) :
    unitCubeAround (0 : EuclideanSpace ℝ (Fin d)) =
      ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d) := by
  rw [voronoiCell_stdEuclideanLattice_eq_unitCube]; ext x; simp [mem_unitCubeAround_iff]

/-- The Lebesgue volume of `unitCubeAround 0` is `1`. -/
theorem volume_unitCubeAround_zero (d : ℕ) :
    volume (unitCubeAround (0 : EuclideanSpace ℝ (Fin d))) = 1 := by
  let cubePi : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(1 / 2) : ℝ) (1 / 2)
  have hmeas : NullMeasurableSet cubePi volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' cubePi =
      unitCubeAround (0 : EuclideanSpace ℝ (Fin d)) := by
    ext x
    simp only [cubePi, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, mem_unitCubeAround_iff,
      PiLp.zero_apply, sub_zero, abs_le]
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas]
  have hpi : volume cubePi = ∏ _ : Fin d, volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    MeasureTheory.volume_pi_pi _
  rw [hpi, Real.volume_Icc]
  norm_num

/-- Every shifted unit cube `unitCubeAround a` has Lebesgue volume `1`. -/
theorem volume_unitCubeAround (a : EuclideanSpace ℝ (Fin d)) :
    volume (unitCubeAround a) = 1 := by
  rw [unitCubeAround_eq_vadd, measure_vadd, volume_unitCubeAround_zero]

/-- The real Lebesgue volume of the Voronoi cell of `0` relative to `ℤᵈ` equals `1`. -/
theorem volume_voronoiCell_stdEuclideanLattice (d : ℕ) :
    volume.real (ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d)) = 1 := by
  rw [← unitCubeAround_zero_eq_voronoiCell, measureReal_def, volume_unitCubeAround_zero,
    ENNReal.toReal_one]

/-- The covolume of `ZLattice.stdEuclideanLattice d` with respect to Lebesgue measure is `1`. -/
theorem covolume_stdEuclideanLattice (d : ℕ) :
    ZLattice.covolume (ZLattice.stdEuclideanLattice d) volume = 1 := by
  rw [← ZLattice.volume_voronoiCell_eq_covolume, volume_voronoiCell_stdEuclideanLattice]

/-- Unit cubes centered at distinct points of `ℤᵈ` are almost everywhere disjoint. -/
theorem aedisjoint_unitCubeAround {a b : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ intLattice d) (hb : b ∈ intLattice d) (hab : a ≠ b) :
    AEDisjoint volume (unitCubeAround a) (unitCubeAround b) := by
  have haL : a ∈ ZLattice.stdEuclideanLattice d := by simpa [intLattice_def] using ha
  have hbL : b ∈ ZLattice.stdEuclideanLattice d := by simpa [intLattice_def] using hb
  have hdom := (ZLattice.isAddFundamentalDomain_voronoiCell (ZLattice.stdEuclideanLattice d)
    volume).aedisjoint
  have hdisj := hdom (fun h ↦ hab (congrArg Subtype.val h) :
    (⟨a, haL⟩ : ZLattice.stdEuclideanLattice d) ≠ ⟨b, hbL⟩)
  change AEDisjoint volume
    (a +ᵥ ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d))
    (b +ᵥ ZLattice.voronoiCell (ZLattice.stdEuclideanLattice d)) at hdisj
  rwa [unitCubeAround_eq_vadd a, unitCubeAround_eq_vadd b, unitCubeAround_zero_eq_voronoiCell]

private lemma measure_bisector_eq_zero {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    volume {x : EuclideanSpace ℝ (Fin d) | dist x a = dist x b} = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    ((Metric.convex_bisectorHalfSpace a b).addHaar_frontier volume)
  have hx' : dist x a = dist x b := hx
  refine ⟨subset_closure (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 hx'.le), fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hnorm : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  let w := x + (ε / (2 * ‖b - a‖)) • (b - a)
  have hw_ball : w ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), show ε / (2 * ‖b - a‖) * ‖b - a‖ = ε / 2 by field_simp]
    exact half_lt_self hε
  have hw_inner := Metric.mem_bisectorHalfSpace_iff.1 (hball hw_ball)
  have h1 := Metric.mem_bisectorHalfSpace_iff.1
    (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 hx'.le)
  have h2 := Metric.mem_bisectorHalfSpace_iff.1
    (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 hx'.symm.le)
  rw [← neg_sub b a, inner_neg_right] at h2
  simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hw_inner
  linarith [show 0 < ε / (2 * ‖b - a‖) * ‖b - a‖ ^ 2 by positivity]

private lemma volume_intLattice_bisectors_eq_zero (d : ℕ) :
    volume (⋃ p : {p : (Fin d → ℤ) × (Fin d → ℤ) // p.1 ≠ p.2},
      {x : EuclideanSpace ℝ (Fin d) | dist x (intVec p.1.1) = dist x (intVec p.1.2)}) = 0 :=
  measure_iUnion_null fun p ↦ measure_bisector_eq_zero fun h ↦ p.2 (intVec_injective h)

private lemma exists_rank_mem_finset {α : Type*} (f : α → ℝ) (m : ℕ) :
    ∀ (F : Finset α), Set.InjOn f (F : Set α) → m < F.card →
      ∃ a₀ ∈ F, (F.filter fun a ↦ f a < f a₀).card = m := by
  classical
  induction m with
  | zero =>
    intro F _ hm
    obtain ⟨a₀, ha₀, hmin⟩ := F.exists_min_image f (Finset.card_pos.1 hm)
    exact ⟨a₀, ha₀, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun a ha ↦
      (hmin a (Finset.mem_filter.1 ha).1).not_gt (Finset.mem_filter.1 ha).2)⟩
  | succ m ih =>
    intro F hf hm
    obtain ⟨a_min, ha_min, hmin⟩ := F.exists_min_image f (Finset.card_pos.1 (by omega))
    obtain ⟨a₀, ha₀, hcard⟩ := ih (F.erase a_min)
      (hf.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem ha_min]; omega)
    have ha₀_F : a₀ ∈ F := Finset.mem_of_mem_erase ha₀
    have hlt_min : f a_min < f a₀ :=
      (hmin a₀ ha₀_F).lt_of_ne (fun heq ↦ (Finset.ne_of_mem_erase ha₀).symm (hf ha_min ha₀_F heq))
    have heq : F.filter (fun a ↦ f a < f a₀) =
        insert a_min ((F.erase a_min).filter fun a ↦ f a < f a₀) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne a a_min with rfl | hne <;> [simp [ha_min, hlt_min]; simp [hne]]
    have hnot : a_min ∉ (F.erase a_min).filter (fun a ↦ f a < f a₀) := fun h ↦
      (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
    exact ⟨a₀, ha₀_F, by rw [heq, Finset.card_insert_of_notMem hnot, hcard]⟩

/-- For $d \ge 1$ and $k \ge 1$, the $k$-th Brillouin zone $\mathrm{Zone}_k(0, \mathbb{Z}^d)$ is
an additive fundamental domain of $\mathbb{Z}^d$ with respect to Lebesgue measure. -/
theorem isAddFundamentalDomain_brillouinZone {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    IsAddFundamentalDomain (ZLattice.stdEuclideanLattice d)
      (brillouinZone k 0 (intLattice d)) volume := by
  classical
  have hnull := volume_intLattice_bisectors_eq_zero d
  have hdist_of_notMem : ∀ x,
      x ∉ (⋃ p : {p : (Fin d → ℤ) × (Fin d → ℤ) // p.1 ≠ p.2},
        {x : EuclideanSpace ℝ (Fin d) | dist x (intVec p.1.1) = dist x (intVec p.1.2)}) →
      ∀ a ∈ intLattice d, ∀ b ∈ intLattice d, a ≠ b → dist x a ≠ dist x b := by
    intro x hnot a ha b hb hab
    rw [Set.mem_iUnion] at hnot; push Not at hnot
    rw [← range_intVec] at ha hb
    obtain ⟨z₁, rfl⟩ := ha; obtain ⟨z₂, rfl⟩ := hb
    exact hnot ⟨(z₁, z₂), fun h ↦ hab (congrArg intVec h)⟩
  refine {
    nullMeasurableSet :=
      (isClosed_brillouinZone isLocallyFinitePointSet_intLattice).measurableSet.nullMeasurableSet
    ae_covers := ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) hnull)
    aedisjoint := fun g₁ g₂ hne ↦ ?_ }
  · by_contra hnot
    have hdist_ne := hdist_of_notMem x hnot
    let rayPt : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ intVec fun i : Fin d ↦ if i.1 = 0 then (j : ℤ) else 0
    have hInj_ray : Set.InjOn rayPt (Finset.range k : Set ℕ) := fun j₁ _ j₂ _ heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) heq
      simp only [rayPt, intVec_apply, ↓reduceIte] at h0
      exact Int.ofNat.inj (Int.cast_injective h0)
    let S₀ := (Finset.range k).image rayPt
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.1
      (by rw [Finset.card_image_of_injOn hInj_ray, Finset.card_range]; omega)
    let R : ℝ := S₀.sup' hS₀_ne fun a ↦ dist x a
    have hfin := isLocallyFinitePointSet_intLattice x R
    let F := hfin.toFinset
    have hS₀_sub_F : S₀ ⊆ F := fun a ha ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall, dist_comm]
      rcases Finset.mem_image.1 ha with ⟨j, _, rfl⟩
      exact ⟨intVec_mem_intLattice _, Finset.le_sup' (fun b ↦ dist x b) ha⟩
    have hF_card : k - 1 < F.card := by
      have h1 := Finset.card_le_card hS₀_sub_F
      rw [Finset.card_image_of_injOn hInj_ray, Finset.card_range] at h1; omega
    have hInj : Set.InjOn (dist x) (F : Set (EuclideanSpace ℝ (Fin d))) := fun a ha b hb heq ↦
      by_contra fun hab ↦ hdist_ne a (hfin.mem_toFinset.1 ha).1 b
        (hfin.mem_toFinset.1 hb).1 hab heq
    obtain ⟨a₀, ha₀F, hcard⟩ := exists_rank_mem_finset (dist x) (k - 1) F hInj hF_card
    have ha₀_mem : a₀ ∈ intLattice d := (hfin.mem_toFinset.1 ha₀F).1
    have ha₀_R : dist x a₀ ≤ R := by
      have := (hfin.mem_toFinset.1 ha₀F).2; rwa [Metric.mem_closedBall, dist_comm] at this
    have ha₀_L : a₀ ∈ ZLattice.stdEuclideanLattice d := by simpa [intLattice_def] using ha₀_mem
    have hx_zone : x ∈ brillouinZone k a₀ (intLattice d) := by
      let S := F.filter fun a ↦ dist x a < dist x a₀
      refine ⟨fun T hT ↦ (Finset.card_le_card fun a haT ↦ Finset.mem_filter.2 ⟨hfin.mem_toFinset.2
        ⟨(hT haT).1.1, Metric.mem_closedBall.2 (dist_comm x a ▸ ((hT haT).2.le.trans ha₀_R))⟩,
        (hT haT).2⟩).trans hcard.le, ⟨S, fun a ha ↦ ?_, hcard.ge⟩⟩
      have ha' := Finset.mem_filter.1 ha
      exact ⟨⟨(hfin.mem_toFinset.1 ha'.1).1, fun h ↦ ha'.2.ne (by rw [h])⟩, ha'.2.le⟩
    apply hx; refine ⟨-⟨a₀, ha₀_L⟩, ?_⟩
    have hv := brillouinZone_vadd k (-a₀) a₀ (intLattice d)
    have hlat : (-a₀) +ᵥ intLattice d = intLattice d :=
      vadd_intLattice ((ZLattice.stdEuclideanLattice d).neg_mem ha₀_L)
    rw [vadd_eq_add, neg_add_cancel, hlat] at hv
    change (-a₀) +ᵥ x ∈ brillouinZone k 0 (intLattice d)
    rw [hv]; exact Set.vadd_mem_vadd_set hx_zone
  · rw [Function.onFun, AEDisjoint]
    refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) hnull
    have hg₁_mem : (g₁ : EuclideanSpace ℝ (Fin d)) ∈ intLattice d := by simp [intLattice_def]
    have hg₂_mem : (g₂ : EuclideanSpace ℝ (Fin d)) ∈ intLattice d := by simp [intLattice_def]
    change x ∈ (g₁ : EuclideanSpace ℝ (Fin d)) +ᵥ brillouinZone k 0 (intLattice d) at hx₁
    change x ∈ (g₂ : EuclideanSpace ℝ (Fin d)) +ᵥ brillouinZone k 0 (intLattice d) at hx₂
    rw [← brillouinZone_vadd_intLattice k hg₁_mem] at hx₁
    rw [← brillouinZone_vadd_intLattice k hg₂_mem] at hx₂
    by_contra hnot
    have hdist_ne := hdist_of_notMem x hnot
    have hd_ne : dist x (g₁ : EuclideanSpace ℝ (Fin d)) ≠
        dist x (g₂ : EuclideanSpace ℝ (Fin d)) :=
      hdist_ne _ hg₁_mem _ hg₂_mem fun h ↦ hne (Subtype.ext h)
    have hnc_eq : ∀ a₀ ∈ intLattice d, x ∈ brillouinZone k a₀ (intLattice d) →
        ({a ∈ intLattice d \ {a₀} | dist x a < dist x a₀}).ncard = k - 1 := fun a₀ ha₀ hx₀ ↦ by
      have hnc := (mem_brillouinZone_iff_ncard isLocallyFinitePointSet_intLattice).1 hx₀
      have hle_eq : {b ∈ intLattice d \ {a₀} | dist x b ≤ dist x a₀} =
          {a ∈ intLattice d \ {a₀} | dist x a < dist x a₀} := by
        ext b
        exact ⟨fun ⟨⟨hbL, hb0⟩, hle⟩ ↦ ⟨⟨hbL, hb0⟩, hle.lt_of_ne (hdist_ne b hbL a₀ ha₀ hb0)⟩,
          fun ⟨hb, hlt⟩ ↦ ⟨hb, hlt.le⟩⟩
      rw [hle_eq] at hnc; exact le_antisymm hnc.1 hnc.2
    have hfin_lt : ∀ a₀, ({a ∈ intLattice d \ {a₀} | dist x a < dist x a₀}).Finite := fun a₀ ↦
      (isLocallyFinitePointSet_intLattice x (dist x a₀)).subset
        fun b ⟨⟨hbL, _⟩, hlt⟩ ↦ ⟨hbL, Metric.mem_closedBall.2 (dist_comm x b ▸ hlt.le)⟩
    have hcontra : ∀ a₁ a₂ : EuclideanSpace ℝ (Fin d), a₁ ∈ intLattice d → a₂ ∈ intLattice d →
        x ∈ brillouinZone k a₁ (intLattice d) → x ∈ brillouinZone k a₂ (intLattice d) →
        dist x a₁ < dist x a₂ → False := fun a₁ a₂ ha₁ ha₂ hx₁' hx₂' hlt ↦ by
      have hsub : insert a₁ {a ∈ intLattice d \ {a₁} | dist x a < dist x a₁} ⊆
          {a ∈ intLattice d \ {a₂} | dist x a < dist x a₂} := fun b hb ↦ by
        rcases Set.mem_insert_iff.1 hb with rfl | hb'
        · exact ⟨⟨ha₁, fun h ↦ hlt.ne (by rw [h])⟩, hlt⟩
        · exact ⟨⟨hb'.1.1, fun h ↦ (hb'.2.trans hlt).ne (by rw [h])⟩, hb'.2.trans hlt⟩
      have hnot₁ : a₁ ∉ {a ∈ intLattice d \ {a₁} | dist x a < dist x a₁} := fun h ↦ h.1.2 rfl
      have hle := Set.ncard_le_ncard hsub (hfin_lt a₂)
      rw [Set.ncard_insert_of_notMem hnot₁ (hfin_lt a₁),
        hnc_eq a₁ ha₁ hx₁', hnc_eq a₂ ha₂ hx₂'] at hle
      omega
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · exact hcontra _ _ hg₁_mem hg₂_mem hx₁ hx₂ hlt
    · exact hcontra _ _ hg₂_mem hg₁_mem hx₂ hx₁ hgt

/-- **Bieberbach equal-volume theorem**: for $d \ge 1$ and $k \ge 1$, the $k$-th Brillouin zone
of $0$ relative to $\mathbb{Z}^d$ has Lebesgue volume $1$. -/
theorem volume_brillouinZone_intLattice {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    volume (brillouinZone k 0 (intLattice d)) = 1 := by
  have hreal : volume.real (brillouinZone k 0 (intLattice d)) = 1 := by
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain (ZLattice.stdEuclideanLattice d) volume
      (isAddFundamentalDomain_brillouinZone hd hk), covolume_stdEuclideanLattice]
  rw [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_one_iff _).1 hreal

/-- For $d \ge 1$ and $k \in \mathbb{N}$, the cumulative Brillouin domain
$\mathrm{dom}_k(0, \mathbb{Z}^d)$ has Lebesgue volume $k$. -/
theorem volume_brillouinDom_intLattice {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    volume (brillouinDom k 0 (intLattice d)) = (k : ENNReal) := by
  rw [brillouinDom_eq_biUnion_brillouinZone isLocallyFinitePointSet_intLattice]
  have hnull : volume (⋃ z : {z : Fin d → ℤ // z ≠ 0},
      {x : EuclideanSpace ℝ (Fin d) | dist x (intVec z.1) = dist x 0}) = 0 :=
    measure_iUnion_null fun z ↦ measure_bisector_eq_zero fun h ↦
      z.2 (intVec_injective (by simpa using h))
  have hdisj : Set.Pairwise (Finset.Icc 1 k : Set ℕ)
      (Function.onFun (AEDisjoint volume) fun j ↦ brillouinZone j 0 (intLattice d)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) hnull
    have hj₁_le := (Finset.mem_Icc.1 hj₁).1; have hj₂_le := (Finset.mem_Icc.1 hj₂).1
    have hnc₁ := (mem_brillouinZone_iff_ncard isLocallyFinitePointSet_intLattice).1 hx₁
    have hnc₂ := (mem_brillouinZone_iff_ncard isLocallyFinitePointSet_intLattice).1 hx₂
    by_contra hnot; rw [Set.mem_iUnion] at hnot; push Not at hnot
    have hlt_eq_le : {a ∈ intLattice d \ {0} | dist x a < dist x 0} =
        {b ∈ intLattice d \ {0} | dist x b ≤ dist x 0} := by
      ext b; refine ⟨fun ⟨hb, hlt⟩ ↦ ⟨hb, hlt.le⟩, fun ⟨⟨hbL, hb0⟩, hle⟩ ↦ ⟨⟨hbL, hb0⟩, ?_⟩⟩
      refine hle.lt_of_ne ?_; rw [← range_intVec] at hbL; obtain ⟨z, rfl⟩ := hbL
      exact hnot ⟨z, fun h ↦ hb0 (by simp [h])⟩
    rw [← hlt_eq_le] at hnc₁ hnc₂; omega
  rw [measure_biUnion_finset₀ hdisj fun j _ ↦
    (isClosed_brillouinZone isLocallyFinitePointSet_intLattice).measurableSet.nullMeasurableSet]
  trans ∑ j ∈ Finset.Icc 1 k, (1 : ℝ≥0∞)
  · exact Finset.sum_congr rfl fun j hj ↦
      volume_brillouinZone_intLattice hd (Finset.mem_Icc.1 hj).1
  · simp

end UnitCubesAndBieberbach

section LatticeCounting

variable {d : ℕ}

private lemma coord_abs_sub_le_dist {x y : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma card_intLattice_inter_eq_volume_biUnion (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_fin : S.Finite) (hS_lat : S ⊆ intLattice d) :
    (S.ncard : ENNReal) = volume (⋃ a ∈ S, unitCubeAround a) := by
  have hS_coe : (⋃ a ∈ S, unitCubeAround a) =
      ⋃ a ∈ hS_fin.toFinset, unitCubeAround a := by ext x; simp
  rw [hS_coe]
  have hdisj : Set.Pairwise (hS_fin.toFinset : Set (EuclideanSpace ℝ (Fin d)))
      (Function.onFun (AEDisjoint volume) unitCubeAround) := fun a ha b hb hab ↦
    aedisjoint_unitCubeAround (hS_lat (hS_fin.mem_toFinset.1 ha))
      (hS_lat (hS_fin.mem_toFinset.1 hb)) hab
  rw [measure_biUnion_finset₀ hdisj fun a _ ↦
    (measurableSet_unitCubeAround a).nullMeasurableSet]
  have hsum : ∑ a ∈ hS_fin.toFinset, volume (unitCubeAround a) =
      ∑ _a ∈ hS_fin.toFinset, (1 : ℝ≥0∞) :=
    Finset.sum_congr rfl fun a _ ↦ volume_unitCubeAround a
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card S hS_fin]

/-- If `A ⊆ B` are measurable sets of finite volume in `ℝᵈ` (`d ≥ 1`) and `B \ A` contains a
nonempty open ball, then `(volume A).toReal < (volume B).toReal`. -/
theorem measure_toReal_lt_of_ball_subset_sdiff (hd : 1 ≤ d)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) (hA_meas : MeasurableSet A)
    (hB_meas : MeasurableSet B) (hA_top : volume A ≠ ⊤) (hB_top : volume B ≠ ⊤)
    {y : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball y ε ⊆ B \ A) :
    (volume A).toReal < (volume B).toReal := by
  have hball_vol : volume (Metric.ball y ε) = ENNReal.ofReal (unitBallVolume d * ε ^ d) :=
    volume_ball_eq_unitBallVolume hd y hε.le
  have hsum : volume A + volume (Metric.ball y ε) ≤ volume B :=
    (add_le_add (le_refl (volume A)) (measure_mono hball)).trans_eq <| by
      rw [← measure_union₀ (hB_meas.diff hA_meas).nullMeasurableSet
          disjoint_sdiff_self_right.aedisjoint, Set.union_sdiff_cancel hAB]
  have hsum_real := ENNReal.toReal_mono hB_top hsum
  rw [ENNReal.toReal_add hA_top (hball_vol ▸ ENNReal.ofReal_ne_top), hball_vol,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hε.le d))]
    at hsum_real
  linarith [mul_pos (unitBallVolume_pos d) (pow_pos hε d)]

private lemma iUnion_unitCubeAround_subset_closedBall {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hS : ∀ a ∈ S, a ∈ Metric.closedBall x ρ) :
    (⋃ a ∈ S, unitCubeAround a) ⊆ Metric.closedBall x (ρ + Real.sqrt d / 2) := by
  rintro z hz; rw [Set.mem_iUnion₂] at hz; obtain ⟨a, ha, hza⟩ := hz
  have h1 := dist_le_half_sqrt_of_mem_unitCubeAround hza
  have h2 := Metric.mem_closedBall.1 (hS a ha)
  exact Metric.mem_closedBall.2 ((dist_triangle z a x).trans (by linarith))

private lemma ball_subset_iUnion_unitCubeAround {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) : Metric.ball x (ρ - Real.sqrt d / 2) ⊆
      ⋃ a ∈ intLattice d ∩ Metric.ball x ρ, unitCubeAround a := by
  intro z hz; rw [Metric.mem_ball] at hz
  obtain ⟨a, haL, hza⟩ := exists_mem_intLattice_mem_unitCubeAround z
  have h1 := dist_le_half_sqrt_of_mem_unitCubeAround hza
  have h2 := dist_triangle x z a; rw [dist_comm x z] at h2
  exact Set.mem_iUnion₂.2 ⟨a, ⟨haL, Metric.mem_ball.2 (by rw [dist_comm]; linarith)⟩, hza⟩

/-- Upper lattice-point counting bound: for $d \ge 1$ and $\rho \ge 0$,
$\#(\mathbb{Z}^d \cap \overline{B}(x, \rho)) \le \nu_d (\rho + \sqrt{d}/2)^d$. -/
theorem card_intLattice_inter_closedBall_le {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((intLattice d ∩ Metric.closedBall x ρ).ncard : ℝ) ≤
      unitBallVolume d * (ρ + Real.sqrt d / 2) ^ d := by
  let S := intLattice d ∩ Metric.closedBall x ρ
  have hS_fin : S.Finite := isLocallyFinitePointSet_intLattice x ρ
  have hU_sub : (⋃ a ∈ S, unitCubeAround a) ⊆ Metric.closedBall x (ρ + Real.sqrt d / 2) :=
    iUnion_unitCubeAround_subset_closedBall fun _ ha ↦ ha.2
  have hvol_le : (S.ncard : ENNReal) ≤
      ENNReal.ofReal (unitBallVolume d * (ρ + Real.sqrt d / 2) ^ d) := by
    rw [card_intLattice_inter_eq_volume_biUnion S hS_fin Set.inter_subset_left,
      ← volume_closedBall_eq_unitBallVolume hd x (by positivity)]
    exact measure_mono hU_sub
  have hpos : 0 ≤ unitBallVolume d * (ρ + Real.sqrt d / 2) ^ d :=
    mul_nonneg (unitBallVolume_pos d).le (pow_nonneg (by positivity) d)
  simpa [S] using (ENNReal.toReal_le_of_le_ofReal hpos hvol_le)

/-- Strict upper lattice-point counting bound: for $d \ge 2$ and
$\rho \ge 0$, $\#(\mathbb{Z}^d \cap \overline{B}(x, \rho)) < \nu_d (\rho + \sqrt{d}/2)^d$. -/
theorem card_intLattice_inter_closedBall_lt {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((intLattice d ∩ Metric.closedBall x ρ).ncard : ℝ) <
      unitBallVolume d * (ρ + Real.sqrt d / 2) ^ d := by
  let S := intLattice d ∩ Metric.closedBall x ρ
  have hS_fin : S.Finite := isLocallyFinitePointSet_intLattice x ρ
  let U := ⋃ a ∈ S, unitCubeAround a
  have hU_sub : U ⊆ Metric.closedBall x (ρ + Real.sqrt d / 2) :=
    iUnion_unitCubeAround_subset_closedBall fun _ ha ↦ ha.2
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hsqrt_gt : 1 < Real.sqrt d :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < d))
  let r₁ := ρ + 1 / 2; let r₂ := ρ + Real.sqrt d / 2; let ε := (r₂ - r₁) / 2
  let p : EuclideanSpace ℝ (Fin d) := x + ((r₁ + r₂) / 2) • e₀
  have hε : 0 < ε := by dsimp [ε, r₁, r₂]; linarith
  have hr_pos : 0 ≤ (r₁ + r₂) / 2 := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg d]
  have hball_sub : Metric.ball p ε ⊆ Metric.closedBall x r₂ \ U := by
    intro y hy; rw [Metric.mem_ball] at hy
    refine ⟨Metric.mem_closedBall.2 ?_, fun hyU ↦ ?_⟩
    · have hpx : dist p x = (r₁ + r₂) / 2 := by
        dsimp [p]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr_pos, he₀_norm, mul_one]
      have h1 := dist_triangle y p x; dsimp [ε] at hy; linarith
    · rw [Set.mem_iUnion₂] at hyU; obtain ⟨a, ha, hya⟩ := hyU
      have ha_coord := (coord_abs_sub_le_dist i₀).trans (Metric.mem_closedBall.1 ha.2)
      have hya0 := mem_unitCubeAround_iff.1 hya i₀
      have hyx0 : |y i₀ - x i₀| ≤ r₁ := by
        dsimp [r₁]; linarith [abs_sub_le (y i₀) (a i₀) (x i₀)]
      have hyp0 : |y i₀ - p i₀| < ε := (coord_abs_sub_le_dist i₀).trans_lt hy
      have hp0 : p i₀ - x i₀ = (r₁ + r₂) / 2 := by simp [p, e₀, i₀]
      have hlo := (abs_lt.1 hyp0).1; dsimp [ε] at hlo
      linarith [(abs_le.1 hyx0).2]
  have hU_meas : MeasurableSet U := by
    have : U = ⋃ a ∈ hS_fin.toFinset, unitCubeAround a := by ext z; simp [U]
    rw [this]; exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_unitCubeAround a
  have hr₂_nonneg : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have hcb_vol : volume (Metric.closedBall x r₂) = ENNReal.ofReal (unitBallVolume d * r₂ ^ d) :=
    volume_closedBall_eq_unitBallVolume (by omega) x hr₂_nonneg
  have hU_vol : volume U = (S.ncard : ENNReal) :=
    (card_intLattice_inter_eq_volume_biUnion S hS_fin Set.inter_subset_left).symm
  have hlt := measure_toReal_lt_of_ball_subset_sdiff (by omega) hU_sub hU_meas
    Metric.isClosed_closedBall.measurableSet (hU_vol ▸ ENNReal.natCast_ne_top _)
    (hcb_vol ▸ ENNReal.ofReal_ne_top) hε hball_sub
  rw [hU_vol, hcb_vol, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hr₂_nonneg d))] at hlt
  exact hlt

/-- Lower lattice-point counting bound: for $d \ge 1$ and
$\rho \ge \sqrt{d}/2$, $\nu_d (\rho - \sqrt{d}/2)^d \le \#(\mathbb{Z}^d \cap B(x, \rho))$. -/
theorem le_card_intLattice_inter_ball {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : Real.sqrt d / 2 ≤ ρ) :
    unitBallVolume d * (ρ - Real.sqrt d / 2) ^ d ≤
      ((intLattice d ∩ Metric.ball x ρ).ncard : ℝ) := by
  let S := intLattice d ∩ Metric.ball x ρ
  have hS_fin : S.Finite := (isLocallyFinitePointSet_intLattice x ρ).subset
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  have hvol_le : ENNReal.ofReal (unitBallVolume d * (ρ - Real.sqrt d / 2) ^ d) ≤
      (S.ncard : ENNReal) := by
    rw [card_intLattice_inter_eq_volume_biUnion S hS_fin Set.inter_subset_left,
      ← volume_ball_eq_unitBallVolume hd x (sub_nonneg.2 hρ)]
    exact measure_mono (ball_subset_iUnion_unitCubeAround x ρ)
  have hpos := mul_nonneg (unitBallVolume_pos d).le (pow_nonneg (sub_nonneg.2 hρ) d)
  simpa [S, ENNReal.toReal_ofReal hpos] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hvol_le

/-- Strict lower lattice-point counting bound: for $d \ge 2$ and
$\rho > \sqrt{d}/2$, $\nu_d (\rho - \sqrt{d}/2)^d < \#(\mathbb{Z}^d \cap B(x, \rho))$. -/
theorem lt_card_intLattice_inter_ball {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : Real.sqrt d / 2 < ρ) :
    unitBallVolume d * (ρ - Real.sqrt d / 2) ^ d <
      ((intLattice d ∩ Metric.ball x ρ).ncard : ℝ) := by
  let S := intLattice d ∩ Metric.ball x ρ
  have hS_fin : S.Finite := (isLocallyFinitePointSet_intLattice x ρ).subset
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  let U := ⋃ a ∈ S, unitCubeAround a
  let r : ℝ := ρ - Real.sqrt d / 2
  have hr : 0 < r := sub_pos.2 hρ
  have hball_sub : Metric.ball x r ⊆ U := ball_subset_iUnion_unitCubeAround x ρ
  have hU_closed : IsClosed U := by
    have : U = ⋃ a ∈ hS_fin.toFinset, unitCubeAround a := by ext z; simp [U]
    rw [this]; exact isClosed_biUnion_finset fun a _ ↦ isClosed_unitCubeAround a
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let p : EuclideanSpace ℝ (Fin d) := x + r • EuclideanSpace.single i₀ 1
  have hp_cl : p ∈ closure (Metric.ball x r) := by
    rw [closure_ball x hr.ne', Metric.mem_closedBall, dist_eq_norm]
    simp [p, norm_smul, Real.norm_of_nonneg hr.le, PiLp.norm_single]
  have hpU : p ∈ U := hU_closed.closure_subset_iff.2 hball_sub hp_cl
  rw [Set.mem_iUnion₂] at hpU; obtain ⟨a₀, ha₀S, hpa₀⟩ := hpU
  have hle_a₀ : x i₀ + r ≤ a₀ i₀ + 1 / 2 := by
    have hp0 : p i₀ = x i₀ + r := by simp [p, i₀]
    linarith [(abs_le.1 (mem_unitCubeAround_iff.1 hpa₀ i₀)).2]
  obtain ⟨y, ε, hε, hy_sub⟩ : ∃ (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      0 < ε ∧ Metric.ball y ε ⊆ unitCubeAround a₀ \ Metric.ball x r := by
    rcases hle_a₀.eq_or_lt with heq | hlt
    · let s : ℝ := if x i₁ ≤ a₀ i₁ then 1 else -1
      let δ : ℝ := min (r / 4) (min (1 / 16 : ℝ) (1 / (128 * (r + 1))))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
      have hδ_r : δ ≤ r / 4 := min_le_left _ _
      have hδ_16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_inv : δ ≤ 1 / (128 * (r + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
        if i = i₀ then a₀ i₀ + 1 / 2 - δ else if i = i₁ then a₀ i₁ + s * (3 / 8) else a₀ i
      refine ⟨y, δ / 2, half_pos hδ_pos, fun z hz ↦ ?_⟩
      have hcoord : ∀ i : Fin d, |z i - y i| < δ / 2 :=
        fun i ↦ (coord_abs_sub_le_dist i).trans_lt (Metric.mem_ball.1 hz)
      refine ⟨mem_unitCubeAround_iff.2 fun i ↦ ?_, fun hz_ball ↦ ?_⟩
      · have hi := hcoord i
        by_cases h0 : i = i₀
        · have hy0 : y i = a₀ i + 1 / 2 - δ := by rw [h0]; simp [y]
          rw [hy0] at hi; obtain ⟨_, _⟩ := abs_lt.1 hi; exact abs_le.2 ⟨by linarith, by linarith⟩
        · by_cases h1 : i = i₁
          · have hy1 : y i = a₀ i + s * (3 / 8) := by rw [h1]; simp [y, hi₀₁.symm]
            have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
            have hy_diff : |y i - a₀ i| = 3 / 8 := by
              rw [hy1, add_sub_cancel_left, abs_mul, hs_abs, one_mul, abs_of_pos (by norm_num)]
            exact (abs_sub_le (z i) (y i) (a₀ i)).trans (by linarith)
          · have hyi : y i = a₀ i := by simp [y, h0, h1]
            rw [hyi] at hi; linarith
      · rw [Metric.mem_ball, dist_eq_norm] at hz_ball
        have h0_lt := (abs_lt.1 (hcoord i₀)).1
        have hy0 : y i₀ = a₀ i₀ + 1 / 2 - δ := by simp [y]
        have hz0_gt : r - 3 * δ / 2 < z i₀ - x i₀ := by linarith
        have hz0_pos : 0 < r - 3 * δ / 2 := by linarith
        have hr_prod : r * δ ≤ 1 / 128 := by
          calc r * δ ≤ r * (1 / (128 * (r + 1))) := mul_le_mul_of_nonneg_left hδ_inv hr.le
            _ ≤ (r + 1) * (1 / (128 * (r + 1))) := by gcongr; linarith
            _ = 1 / 128 := by field_simp
        have hsq0 : r ^ 2 - 1 / 32 < (z i₀ - x i₀) ^ 2 := by
          have h1 : (r - 3 * δ / 2) ^ 2 < (z i₀ - x i₀) ^ 2 := by nlinarith
          nlinarith [sq_nonneg δ]
        have h1_lt := abs_lt.1 (hcoord i₁)
        have hy1 : y i₁ = a₀ i₁ + s * (3 / 8) := by simp [y, hi₀₁.symm]
        have hsq1 : 1 / 16 < (z i₁ - x i₁) ^ 2 := by
          by_cases hx1 : x i₁ ≤ a₀ i₁
          · rw [hy1, show s = 1 by simp [s, hx1], one_mul] at h1_lt; nlinarith
          · rw [hy1, show s = -1 by simp [s, hx1]] at h1_lt; nlinarith
        have hsum : r ^ 2 + 1 / 32 < ‖z - x‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have hpair : (z i₀ - x i₀) ^ 2 + (z i₁ - x i₁) ^ 2 ≤ ∑ i : Fin d, ‖(z - x) i‖ ^ 2 :=
            calc (z i₀ - x i₀) ^ 2 + (z i₁ - x i₁) ^ 2
                = ∑ i ∈ ({i₀, i₁} : Finset (Fin d)), ‖(z - x) i‖ ^ 2 := by
                  rw [Finset.sum_pair hi₀₁]; simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              _ ≤ ∑ i : Fin d, ‖(z - x) i‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                    sq_nonneg _
          linarith
        nlinarith [norm_nonneg (z - x)]
    · let δ := (a₀ i₀ + 1 / 2 - (x i₀ + r)) / 2; let m := min δ (1 / 4)
      have hm : 0 < m := lt_min (by dsimp [δ]; linarith) (by norm_num)
      have hm_le : m ≤ 1 / 4 := min_le_right _ _; have hm_le_δ : m ≤ δ := min_le_left _ _
      let y : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i : Fin d ↦ if i = i₀ then a₀ i₀ + 1 / 2 - m else a₀ i
      refine ⟨y, m / 2, half_pos hm, fun z hz ↦ ?_⟩
      have hcoord : ∀ i : Fin d, |z i - y i| < m / 2 :=
        fun i ↦ (coord_abs_sub_le_dist i).trans_lt (Metric.mem_ball.1 hz)
      refine ⟨mem_unitCubeAround_iff.2 fun i ↦ ?_, fun hz_ball ↦ ?_⟩
      · have hi := hcoord i
        by_cases h0 : i = i₀
        · have hy0 : y i = a₀ i + 1 / 2 - m := by rw [h0]; simp [y]
          rw [hy0] at hi; obtain ⟨_, _⟩ := abs_lt.1 hi; exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hyi : y i = a₀ i := by simp [y, h0]
          rw [hyi] at hi; linarith
      · rw [Metric.mem_ball] at hz_ball
        have h0_lt := (abs_lt.1 (hcoord i₀)).1
        have hy0 : y i₀ = a₀ i₀ + 1 / 2 - m := by simp [y]
        have hz0 : r < z i₀ - x i₀ := by dsimp [δ] at hm_le_δ; linarith
        linarith [(le_abs_self _).trans (coord_abs_sub_le_dist (x := z) (y := x) i₀)]
  have hy_sub_U : Metric.ball y ε ⊆ U \ Metric.ball x r :=
    fun z hz ↦ ⟨Set.mem_iUnion₂.2 ⟨a₀, ha₀S, (hy_sub hz).1⟩, (hy_sub hz).2⟩
  have hxb_vol : volume (Metric.ball x r) = ENNReal.ofReal (unitBallVolume d * r ^ d) :=
    volume_ball_eq_unitBallVolume (by omega) x hr.le
  have hU_vol : volume U = (S.ncard : ENNReal) :=
    (card_intLattice_inter_eq_volume_biUnion S hS_fin Set.inter_subset_left).symm
  have hlt := measure_toReal_lt_of_ball_subset_sdiff (by omega) hball_sub measurableSet_ball
    hU_closed.measurableSet (hxb_vol ▸ ENNReal.ofReal_ne_top)
    (hU_vol ▸ ENNReal.natCast_ne_top _) hε hy_sub_U
  rw [hU_vol, hxb_vol, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hr.le d))] at hlt
  exact hlt

end LatticeCounting

section DistanceExtrema

variable {d : ℕ}

/-- The canonical lattice embedding `intVec` is a perturbation of `ℤᵈ`. -/
theorem isPerturbation_intVec (d : ℕ) : IsPerturbation (intVec (d := d)) :=
  ⟨intVec_injective, intVec_zero⟩

/-- The canonical lattice embedding `intVec` has perturbation strength `0`. -/
theorem hasPerturbationStrength_intVec (d : ℕ) : HasPerturbationStrength (intVec (d := d)) 0 :=
  ⟨isPerturbation_intVec d, le_rfl, fun _ _ i ↦ by simp⟩

/-- The canonical lattice embedding `intVec` is a bounded perturbation of `ℤᵈ`. -/
theorem isBoundedPerturbation_intVec (d : ℕ) : IsBoundedPerturbation (intVec (d := d)) :=
  (hasPerturbationStrength_intVec d).isBoundedPerturbation

/-- The perturbation magnitude of `intVec` vanishes. -/
@[simp]
theorem perturbationMagnitude_intVec (d : ℕ) : perturbationMagnitude (intVec (d := d)) = 0 := by
  rw [perturbationMagnitude_def]
  have hrange : (Set.range fun a : Fin d → ℤ ↦ dist (intVec a) (intVec a)) = {0} := by
    ext r; simp
  rw [hrange, csSup_singleton]

/-- Minimum zone distance is always nonnegative. -/
theorem zoneMinDist_nonneg {k : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ zoneMinDist k a₀ A := by
  rw [zoneMinDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ dist_nonneg

/-- Any point of `brillouinZone k a₀ A` has distance at least `zoneMinDist k a₀ A` from `a₀`. -/
theorem zoneMinDist_le_dist {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ brillouinZone k a₀ A) : zoneMinDist k a₀ A ≤ dist x a₀ := by
  rw [zoneMinDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ dist_nonneg⟩ ⟨x, hx, rfl⟩

/-- For a bounded perturbation `ψ`, any point of `brillouinZone k 0 (Set.range ψ)` has distance
at most `zoneMaxDist k 0 (Set.range ψ)` from `0`. -/
theorem dist_le_zoneMaxDist {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brillouinZone k 0 (Set.range ψ)) :
    dist x 0 ≤ zoneMaxDist k 0 (Set.range ψ) := by
  rw [zoneMaxDist_def]
  have hcomp := hψ.isCompact_brillouinZone hd hk
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ dist y 0) :=
    continuous_id.dist continuous_const
  exact le_csSup (hcomp.image hcont).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of `zoneMinDist k 0 (Set.range ψ)` on a bounded perturbation. -/
theorem exists_norm_eq_zoneMinDist {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    ∃ x ∈ brillouinZone k 0 (Set.range ψ), ‖x‖ = zoneMinDist k 0 (Set.range ψ) := by
  obtain ⟨x, hx, hmin⟩ := (hψ.isCompact_brillouinZone hd hk).exists_isMinOn
    (hψ.nonempty_brillouinZone hd hk) continuous_norm.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (by simpa [dist_zero_right] using zoneMinDist_le_dist hx)⟩
  rw [zoneMinDist_def]
  refine le_csInf ⟨dist x 0, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [dist_zero_right] using hmin hy

/-- Attainment of `zoneMaxDist k 0 (Set.range ψ)` on a bounded perturbation. -/
theorem exists_norm_eq_zoneMaxDist {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    ∃ x ∈ brillouinZone k 0 (Set.range ψ), ‖x‖ = zoneMaxDist k 0 (Set.range ψ) := by
  obtain ⟨x, hx, hmax⟩ := (hψ.isCompact_brillouinZone hd hk).exists_isMaxOn
    (hψ.nonempty_brillouinZone hd hk) continuous_norm.continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · simpa [dist_zero_right] using dist_le_zoneMaxDist hd hk hψ hx
  · rw [zoneMaxDist_def]
    refine csSup_le ⟨dist x 0, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa [dist_zero_right] using hmax hy

/-- Strict separation `r_k(0) < R_k(0)` for any bounded perturbation when `d ≥ 1` and `k ≥ 1`. -/
theorem zoneMinDist_lt_zoneMaxDist {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    zoneMinDist k 0 (Set.range ψ) < zoneMaxDist k 0 (Set.range ψ) := by
  obtain ⟨x₀, hx₀⟩ := hψ.nonempty_brillouinZone hd hk
  have hlf := hψ.isLocallyFinitePointSet
  rw [brillouinZone_eq_sUnion_brillouinChambers hk hlf] at hx₀
  obtain ⟨C, hC, _⟩ := Set.mem_sUnion.1 hx₀
  have hC' := hC
  rw [mem_brillouinChambers_iff, isBrillouinChamber_iff] at hC
  obtain ⟨S, -, -, ⟨y, hy⟩, rfl⟩ := hC
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openChamberOfCloserSet (a₀ := (0 : EuclideanSpace ℝ (Fin d))) hlf S.finite_toSet) y hy
  have hsub : Metric.ball y ε ⊆ brillouinZone k 0 (Set.range ψ) :=
    hball.trans (subset_closure.trans (IsBrillouinChamber.subset_brillouinZone hlf hC'))
  let u : EuclideanSpace ℝ (Fin d) :=
    if hy0 : y = 0 then EuclideanSpace.single ⟨0, hd⟩ 1 else ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with hy0
    · simp [PiLp.norm_single]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  have hy_eq : y = ‖y‖ • u := by
    dsimp [u]; split_ifs with hy0
    · simp [hy0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul]
  let y₁ : EuclideanSpace ℝ (Fin d) := y + (ε / 2) • u
  have hy₁_ball : y₁ ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu_norm, mul_one]; linarith
  have hy₁_dist : dist y₁ 0 = ‖y‖ + ε / 2 := by
    have heq : y₁ = (‖y‖ + ε / 2) • u := by dsimp [y₁]; conv_lhs => rw [hy_eq, ← add_smul]
    rw [heq, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
  have hy_dist : dist y 0 = ‖y‖ := dist_zero_right y
  linarith [zoneMinDist_le_dist (hsub (Metric.mem_ball_self hε)),
    dist_le_zoneMaxDist hd hk hψ (hsub hy₁_ball)]

end DistanceExtrema

end Papers.arxiv_2204_01077

end
