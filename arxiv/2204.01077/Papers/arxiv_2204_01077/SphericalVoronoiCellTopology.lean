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

public import Papers.arxiv_2204_01077.SphericalVoronoiCells

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Topology of Spherical Order-$k$ Voronoi Cells and Frontiers (`arXiv:2204.01077`, §2.4)

Establishes the planar radial-projection homeomorphism from an open hemisphere of $\mathbb{S}^2$
onto $\mathbb{R}^2$, identifies each nonempty spherical order-$k$ Voronoi cell with a compact
convex polygon in $\mathbb{R}^2$, proves `sphericalVoronoiFrontier A Q ≃ₜ S¹` (hence
path-connectedness and connectedness of the cell boundary, plus non-degeneracy off any single
bisector hyperplane), and proves path-connectedness of `sphericalVoronoiOpenCell A Q \ {p₀}`.

## Main declarations

- `sphericalVoronoiFrontier`, `isClosed_sphericalVoronoiFrontier`,
  `isCompact_sphericalVoronoiFrontier`
- `isPathConnected_sphericalVoronoiFrontier`, `isConnected_sphericalVoronoiFrontier`
- `isPathConnected_sphericalVoronoiOpenCell`, `isConnected_sphericalVoronoiOpenCell`
- `isPathConnected_sphericalVoronoiOpenCell_sdiff_singleton`,
  `isConnected_sphericalVoronoiOpenCell_sdiff_singleton`
- `exists_mem_sphericalVoronoiFrontier_inner_ne`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 406–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Spherical Voronoi Cell Boundaries -/

section FrontierDef

/-- Boundary `cell \ openCell` of a spherical Voronoi cell on `S²`. -/
noncomputable def sphericalVoronoiFrontier (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  sphericalVoronoiCell A Q \ sphericalVoronoiOpenCell A Q

theorem sphericalVoronoiFrontier_def (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiFrontier A Q = sphericalVoronoiCell A Q \ sphericalVoronoiOpenCell A Q := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiFrontier_iff {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiFrontier A Q ↔
      p ∈ sphericalVoronoiCell A Q ∧ p ∉ sphericalVoronoiOpenCell A Q :=
  Iff.rfl

theorem sphericalVoronoiFrontier_subset_cell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiFrontier A Q ⊆ sphericalVoronoiCell A Q :=
  Set.sdiff_subset

theorem mem_sphericalVoronoiFrontier_iff_exists_eq {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiFrontier A Q ↔
      p ∈ sphericalVoronoiCell A Q ∧
        ∃ q ∈ Q, ∃ b ∈ A \ Q, inner ℝ p (siteLiftVec q) = inner ℝ p (siteLiftVec b) := by
  rw [mem_sphericalVoronoiFrontier_iff]
  constructor
  · rintro ⟨hp_cell, hp_not⟩
    refine ⟨hp_cell, ?_⟩
    rw [mem_sphericalVoronoiOpenCell_iff, not_and_or] at hp_not
    have hsp := (mem_sphericalVoronoiCell_iff.1 hp_cell).1
    rcases hp_not with hnot | hnot
    · exact False.elim (hnot hsp)
    · push Not at hnot
      obtain ⟨q, hq, b, hb, hle⟩ := hnot
      exact ⟨q, hq, b, hb, le_antisymm ((mem_sphericalVoronoiCell_iff.1 hp_cell).2 q hq b hb) hle⟩
  · rintro ⟨hp_cell, q, hq, b, hb, heq⟩
    refine ⟨hp_cell, fun hp_open ↦ ?_⟩
    have hlt := (mem_sphericalVoronoiOpenCell_iff.1 hp_open).2 q hq b hb
    linarith

theorem isClosed_sphericalVoronoiFrontier (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (sphericalVoronoiFrontier A Q) := by
  have heq : sphericalVoronoiFrontier A Q = sphericalVoronoiCell A Q ∩
      ⋃ q ∈ Q, ⋃ b ∈ A \ Q, {p : EuclideanSpace ℝ (Fin 3) |
        inner ℝ p (siteLiftVec b) ≤ inner ℝ p (siteLiftVec q)} := by
    ext p
    simp only [mem_sphericalVoronoiFrontier_iff_exists_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hp, q, hq, b, hb, hqb⟩
      exact ⟨hp, q, hq, b, hb, hqb.ge⟩
    · rintro ⟨hp, q, hq, b, hb, hqb⟩
      exact ⟨hp, q, hq, b, hb, le_antisymm ((mem_sphericalVoronoiCell_iff.1 hp).2 q hq b hb) hqb⟩
  rw [heq]
  refine (isClosed_sphericalVoronoiCell A Q).inter ?_
  refine Q.finite_toSet.isClosed_biUnion fun q _ ↦ (A \ Q).finite_toSet.isClosed_biUnion
    fun b _ ↦ isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_sphericalVoronoiFrontier (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCompact (sphericalVoronoiFrontier A Q) :=
  (isCompact_sphericalVoronoiCell A Q).of_isClosed_subset
    (isClosed_sphericalVoronoiFrontier A Q) (sphericalVoronoiFrontier_subset_cell A Q)

end FrontierDef

/-! ### Radial Hemisphere Homeomorphism and Convex Polygons -/

section HemisphereProjection

private def hemiSet (n : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < inner ℝ n p}

private noncomputable def hemiOrthBasis {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    OrthonormalBasis (Fin 2) ℝ (ℝ ∙ n)ᗮ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hn0 : n ≠ 0 := by
    intro h0
    have hnorm : ‖n‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hn
    simp [h0] at hnorm
  OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn0

private lemma inner_self_eq_one_of_mem_sphere {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    inner ℝ n n = 1 := by
  have hnorm : ‖n‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hn
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow]

private lemma norm_add_orth_sq {n w : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hw : inner ℝ n w = 0) :
    ‖n + w‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
  have hnorm : ‖n‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hn
  rw [norm_add_sq_real, hnorm, one_pow, hw, mul_zero, add_zero]

private lemma norm_add_orth_pos {n w : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hw : inner ℝ n w = 0) :
    0 < ‖n + w‖ := by
  have hsq := norm_add_orth_sq hn hw
  have hpos : 0 < ‖n + w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
  nlinarith [norm_nonneg (n + w)]

private noncomputable def hemiPlaneHomeomorph {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ↥(hemiSet n) ≃ₜ EuclideanSpace ℝ (Fin 2) := by
  let b := hemiOrthBasis hn
  have hto_orth : ∀ p : ↥(hemiSet n),
      (inner ℝ n p.1)⁻¹ • p.1 - n ∈ (ℝ ∙ n)ᗮ := fun p ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, inv_mul_cancel₀ p.2.2.ne',
      inner_self_eq_one_of_mem_sphere hn, sub_self]
  let toFun : ↥(hemiSet n) → EuclideanSpace ℝ (Fin 2) := fun p ↦
    b.repr ⟨(inner ℝ n p.1)⁻¹ • p.1 - n, hto_orth p⟩
  let invVal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    let z := n + (b.repr.symm x).1
    (‖z‖)⁻¹ • z
  have hinv_mem : ∀ x : EuclideanSpace ℝ (Fin 2), invVal x ∈ hemiSet n := fun x ↦ by
    let w := (b.repr.symm x).1
    have hw : inner ℝ n w = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm x).2
    have hz_pos : 0 < ‖n + w‖ := norm_add_orth_pos hn hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
    · dsimp [invVal]
      rw [real_inner_smul_right, inner_add_right, inner_self_eq_one_of_mem_sphere hn, hw,
        add_zero, mul_one, inv_pos]
      exact hz_pos
  let invFun : EuclideanSpace ℝ (Fin 2) → ↥(hemiSet n) := fun x ↦ ⟨invVal x, hinv_mem x⟩
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    ext1
    dsimp [invFun, toFun, invVal]
    rw [b.repr.symm_apply_apply]
    have hpos : 0 < inner ℝ n p.1 := p.2.2
    have hp_norm : ‖p.1‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using p.2.1
    have hz_eq : n + ((inner ℝ n p.1)⁻¹ • p.1 - n) = (inner ℝ n p.1)⁻¹ • p.1 := by abel
    rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hp_norm, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    dsimp [invFun, toFun, invVal]
    let w := (b.repr.symm x).1
    have hw : inner ℝ n w = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm x).2
    have hz_pos : 0 < ‖n + w‖ := norm_add_orth_pos hn hw
    have hinner : inner ℝ n ((‖n + w‖)⁻¹ • (n + w)) = (‖n + w‖)⁻¹ := by
      rw [real_inner_smul_right, inner_add_right, inner_self_eq_one_of_mem_sphere hn, hw,
        add_zero, mul_one]
    have hsub : (inner ℝ n ((‖n + w‖)⁻¹ • (n + w)))⁻¹ • ((‖n + w‖)⁻¹ • (n + w)) - n = w := by
      rw [hinner, inv_inv, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul, add_sub_cancel_left]
    apply b.repr.symm.injective
    ext1
    rw [b.repr.symm_apply_apply]
    exact hsub
  have hcont_to : Continuous toFun := by
    refine b.repr.continuous.comp (Continuous.subtype_mk ?_ hto_orth)
    have hinv_cont : Continuous fun p : ↥(hemiSet n) ↦ (inner ℝ n p.1)⁻¹ :=
      (Continuous.inner continuous_const continuous_subtype_val).inv₀ fun p ↦ p.2.2.ne'
    exact (hinv_cont.smul continuous_subtype_val).sub continuous_const
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ hinv_mem
    have hz_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ n + (b.repr.symm x).1 :=
      continuous_const.add (continuous_subtype_val.comp b.repr.symm.continuous)
    refine Continuous.smul (Continuous.inv₀ hz_cont.norm ?_) hz_cont
    intro x
    exact (norm_add_orth_pos hn
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm x).2)).ne'
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

private lemma plane_detour_joinedIn {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {y₀ x z : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ U) (hx : x ∈ U \ {y₀}) (hz : z ∈ U \ {y₀}) :
    JoinedIn (U \ {y₀}) x z := by
  by_cases hxz : x = z
  · subst hxz; exact JoinedIn.refl hx
  have hseg_joined : ∀ a b : EuclideanSpace ℝ (Fin 2), a ∈ U \ {y₀} → b ∈ U \ {y₀} →
      y₀ ∉ segment ℝ a b → JoinedIn (U \ {y₀}) a b := by
    intro a b ha hb hy_not
    let γ : Path a b :=
      { toFun := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t ↦ ⟨?_, fun hmem ↦ hy_not ?_⟩⟩
    · exact hU_conv.segment_subset ha.1 hb.1 ⟨1 - (t : ℝ), (t : ℝ),
        sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩
    · rw [← hmem]
      exact ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩
  by_cases hy_seg : y₀ ∈ segment ℝ x z
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy_seg
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀
    let d := z - x
    have hd_ne : d ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d 1, d 0]
    have hv_sq : ‖v‖ ^ 2 = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hv_ne : v ≠ 0 := by
      intro h0
      have : ‖d‖ ^ 2 = 0 := by rw [← hv_sq, h0, norm_zero, sq, mul_zero]
      exact hd_ne (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    have hvd : inner ℝ v d = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    let c := r / (2 * ‖v‖)
    have hc_pos : 0 < c := by positivity
    let w := y₀ + c • v
    have hw_dist : dist w y₀ = r / 2 := by
      rw [dist_eq_norm, show w - y₀ = c • v by dsimp [w]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc_pos]
      dsimp [c]; field_simp
    have hw_mem : w ∈ U \ {y₀} := by
      refine ⟨hr_ball (Metric.mem_ball.2 (by linarith)), fun heq ↦ ?_⟩
      have h0 : c • v = 0 := by
        have := congrArg (fun p ↦ p - y₀) heq
        simpa [w] using this
      rcases smul_eq_zero.1 h0 with h | h
      · exact hc_pos.ne' h
      · exact hv_ne h
    have hxy_orth : inner ℝ v (x - y₀) = 0 := by
      have h1 : x - y₀ = (-b) • d := by
        have hba : a = 1 - b := by linarith
        rw [← hcomb, hba]
        dsimp [d]; module
      rw [h1, real_inner_smul_right, hvd, mul_zero]
    have hzy_orth : inner ℝ v (z - y₀) = 0 := by
      have h1 : z - y₀ = a • d := by
        have hab' : b = 1 - a := by linarith
        rw [← hcomb, hab']
        dsimp [d]; module
      rw [h1, real_inner_smul_right, hvd, mul_zero]
    have hnot_seg : ∀ a : EuclideanSpace ℝ (Fin 2), a ≠ y₀ → inner ℝ v (a - y₀) = 0 →
        y₀ ∉ segment ℝ a w := fun a ha0 ha_orth ⟨s, t, hs, ht, hst, hpt⟩ ↦ by
      have hsub : s • (a - y₀) + t • (w - y₀) = 0 := by
        calc s • (a - y₀) + t • (w - y₀) = (s • a + t • w) - (s + t) • y₀ := by module
          _ = y₀ - (1 : ℝ) • y₀ := by rw [hpt, hst]
          _ = 0 := by rw [one_smul, sub_self]
      have hin := congrArg (inner ℝ v) hsub
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_orth, mul_zero,
        zero_add, inner_zero_right, show w - y₀ = c • v by dsimp [w]; abel,
        real_inner_smul_right] at hin
      have hvv : 0 < inner ℝ v v := real_inner_self_pos.2 hv_ne
      have ht0 : t = 0 := (mul_eq_zero.1 hin).resolve_right (mul_pos hc_pos hvv).ne'
      rw [ht0, zero_smul, add_zero, show s = 1 by linarith, one_smul] at hpt
      exact ha0 hpt
    exact (hseg_joined x w hx hw_mem (hnot_seg x hx.2 hxy_orth)).trans
      (hseg_joined w z hw_mem hz (fun h ↦ hnot_seg z hz.2 hzy_orth (segment_symm ℝ z w ▸ h)))
  · exact hseg_joined x z hx hz hy_seg

private lemma frontier_homeo_sphere_of_compact_polytope {ι : Type*}
    (P : Finset ι) (hP : P.Nonempty) (L : ι → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ι → ℝ)
    (K_cpt : IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ P, L i x ≤ c i})
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ∀ i ∈ P, L i x₀ < c i) :
    let K := {x : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ P, L i x ≤ c i}
    let U := {x : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ P, L i x < c i}
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(K \ U)) ∧
      ∀ i₀ ∈ P, ∃ y ∈ K \ U, L i₀ y < c i₀ := by
  intro K U
  let α : ι → ℝ := fun i ↦ c i - L i x₀
  have hα : ∀ i ∈ P, 0 < α i := fun i hi ↦ sub_pos.2 (hx₀ i hi)
  let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ P.sup' hP fun i ↦ L i u / α i
  have hm_cont : Continuous m := by
    refine Continuous.finset_sup'_apply hP fun i hi ↦ ?_
    exact (L i).continuous.div_const (α i)
  obtain ⟨R, hR⟩ := K_cpt.isBounded.subset_closedBall 0
  have hm_pos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < m u := by
    intro u hu
    rw [Finset.lt_sup'_iff hP]
    by_contra! hle
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let t := max R 0 + ‖x₀‖ + 1
    have ht_pos : 0 ≤ t := by positivity
    have hx_mem : x₀ + t • u ∈ K := by
      intro i hi
      have hLi : L i u ≤ 0 := by
        have h1 := hle i hi
        rwa [div_le_iff₀ (hα i hi), zero_mul] at h1
      rw [map_add, map_smul, smul_eq_mul]
      have : t * L i u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos hLi
      linarith [hx₀ i hi]
    have hnorm_le : ‖x₀ + t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_mem
    have htri : ‖t • u‖ ≤ ‖x₀ + t • u‖ + ‖-x₀‖ := by
      simpa using norm_add_le (x₀ + t • u) (-x₀)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos, hu_norm, mul_one] at htri
    linarith [le_max_left R 0]
  let φ_val : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    x₀ + (m u)⁻¹ • u
  have hφ_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ_val u.1 ∈ K \ U := by
    intro u
    have hmu := hm_pos u.1 u.2
    refine ⟨fun i hi ↦ ?_, fun hU ↦ ?_⟩
    · have hle : L i u.1 / α i ≤ m u.1 := Finset.le_sup' (fun j ↦ L j u.1 / α j) hi
      have hmul : (m u.1)⁻¹ * L i u.1 ≤ α i := by
        rw [div_le_iff₀ (hα i hi)] at hle
        rw [inv_mul_le_iff₀ hmu]
        linarith
      dsimp [φ_val]
      rw [map_add, map_smul, smul_eq_mul]
      dsimp [α] at hmul
      linarith
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hP fun i ↦ L i u.1 / α i
      have hm_eq : m u.1 = L i₀ u.1 / α i₀ := hi₀_eq
      have hLi_pos : 0 < L i₀ u.1 := by
        have h1 : 0 < L i₀ u.1 / α i₀ := hm_eq ▸ hmu
        exact (div_pos_iff_of_pos_right (hα i₀ hi₀)).1 h1
      have hmul : (m u.1)⁻¹ * L i₀ u.1 = α i₀ := by
        rw [hm_eq, inv_div]
        field_simp [hLi_pos.ne']
      have hlt := hU i₀ hi₀
      dsimp [φ_val] at hlt
      rw [map_add, map_smul, smul_eq_mul] at hlt
      dsimp [α] at hmul
      linarith
  let toFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ↥(K \ U) := fun u ↦
    ⟨φ_val u.1, hφ_mem u⟩
  have hinv_sphere : ∀ y : ↥(K \ U),
      (‖y.1 - x₀‖)⁻¹ • (y.1 - x₀) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y
    have hy_ne : y.1 ≠ x₀ := fun h ↦ y.2.2 (h ▸ hx₀)
    have hpos : 0 < ‖y.1 - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  let invFun : ↥(K \ U) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun y ↦
    ⟨(‖y.1 - x₀‖)⁻¹ • (y.1 - x₀), hinv_sphere y⟩
  have hleft : Function.LeftInverse invFun toFun := fun u ↦ by
    ext1
    have hmu := hm_pos u.1 u.2
    have hu_norm : ‖u.1‖ = 1 := by simp
    have hdiff : φ_val u.1 - x₀ = (m u.1)⁻¹ • u.1 := by dsimp [φ_val]; abel
    have hnorm : ‖φ_val u.1 - x₀‖ = (m u.1)⁻¹ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hmu, hu_norm, mul_one]
    dsimp [invFun, toFun]
    rw [hnorm, hdiff, inv_inv, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    ext1
    have hy_ne : y.1 ≠ x₀ := fun h ↦ y.2.2 (h ▸ hx₀)
    let t := ‖y.1 - x₀‖
    have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
    let u := t⁻¹ • (y.1 - x₀)
    have hm_le : m u ≤ t⁻¹ := by
      refine Finset.sup'_le hP _ fun i hi ↦ ?_
      rw [div_le_iff₀ (hα i hi)]
      have hK := y.2.1 i hi
      have hy_eq : y.1 = x₀ + t • u := by
        dsimp [u, t]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
      rw [hy_eq, map_add, map_smul, smul_eq_mul] at hK
      have hmul : L i u ≤ t⁻¹ * α i := by
        rw [le_inv_mul_iff₀ ht_pos]
        dsimp [α]; linarith
      linarith
    have hm_ge : t⁻¹ ≤ m u := by
      have hnot := y.2.2
      simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨i₀, hi₀, hi₀_ge⟩ := hnot
      have hy_eq : y.1 = x₀ + t • u := by
        dsimp [u, t]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
      rw [hy_eq, map_add, map_smul, smul_eq_mul] at hi₀_ge
      have hmul : t⁻¹ * α i₀ ≤ L i₀ u := by
        rw [inv_mul_le_iff₀ ht_pos]
        dsimp [α]; linarith
      refine le_trans ?_ (Finset.le_sup' (fun j ↦ L j u / α j) hi₀)
      rw [le_div_iff₀ (hα i₀ hi₀)]
      exact hmul
    have hm_eq : m u = t⁻¹ := le_antisymm hm_le hm_ge
    dsimp [toFun, invFun, φ_val]
    change x₀ + (m u)⁻¹ • u = y.1
    rw [hm_eq, inv_inv]
    dsimp [u, t]
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk ?_ hφ_mem
    exact continuous_const.add (((hm_cont.comp continuous_subtype_val).inv₀
      fun u ↦ (hm_pos u.1 u.2).ne').smul continuous_subtype_val)
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let he : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(K \ U) :=
    hcont_to.homeoOfEquivCompactToT2 (f := ⟨toFun, invFun, hleft, hright⟩)
  refine ⟨⟨he⟩, fun i₀ hi₀ ↦ ?_⟩
  by_cases hL0 : L i₀ = 0
  · refine ⟨(he ⟨WithLp.toLp 2 ![1, 0], by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp⟩).1, (he _).2, ?_⟩
    rw [hL0, zero_apply]
    have := hx₀ i₀ hi₀
    rw [hL0, zero_apply] at this
    exact this
  · obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), L i₀ w ≠ 0 := by
      by_contra! hall
      exact hL0 (ContinuousLinearMap.ext hall)
    let w' := if L i₀ w < 0 then w else -w
    have hw'_neg : L i₀ w' < 0 := by
      dsimp [w']; split_ifs with h
      · exact h
      · rw [map_neg]
        rcases lt_or_gt_of_ne hw with hlt | hgt
        · exact False.elim (h hlt)
        · linarith
    have hw'_ne : w' ≠ 0 := fun h0 ↦ by simp [h0] at hw'_neg
    have hw'_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw'_ne
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨(‖w'‖)⁻¹ • w', by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hw'_pos, inv_mul_cancel₀ hw'_pos.ne']⟩
    refine ⟨(toFun u).1, (toFun u).2, ?_⟩
    dsimp [toFun, φ_val]
    rw [map_add, map_smul, smul_eq_mul]
    have hLu : L i₀ u.1 < 0 := by
      change L i₀ ((‖w'‖)⁻¹ • w') < 0
      rw [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hw'_pos) hw'_neg
    have hmu := hm_pos u.1 u.2
    have hmul_neg : (m u.1)⁻¹ * L i₀ u.1 < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.2 hmu) hLu
    linarith [hx₀ i₀ hi₀]

end HemisphereProjection

/-! ### Public Cell Topology Theorems -/

section CellTopologyTheorems

private lemma plane_open_convex_sdiff_pathConnected {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (y₀ : EuclideanSpace ℝ (Fin 2))
    (hy₀ : y₀ ∈ U) : IsPathConnected (U \ {y₀}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀
  let w := y₀ + (r / 2) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
  have hw_ne : w ≠ y₀ := fun heq ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 - y₀ 0) heq
    simp only [w, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_one, add_sub_cancel_left, sub_self] at h0
    linarith
  have hw_ball : w ∈ Metric.ball y₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, show w - y₀ = (r / 2) • WithLp.toLp 2 ![1, 0] by
      dsimp [w]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hn1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp
    rw [hn1, mul_one]; linarith
  exact ⟨w, ⟨hball hw_ball, hw_ne⟩, fun z hz ↦
    plane_detour_joinedIn hU_open hU_conv hy₀ ⟨hball hw_ball, hw_ne⟩ hz⟩

private noncomputable def hemiLinear {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (qb : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (innerSL ℝ (siteLiftVec qb.1 - siteLiftVec qb.2)).comp
    ((ℝ ∙ n)ᗮ.subtypeL.comp (hemiOrthBasis hn).repr.symm.toContinuousLinearMap)

private noncomputable def hemiConst (n : EuclideanSpace ℝ (Fin 3))
    (qb : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ n (siteLiftVec qb.2 - siteLiftVec qb.1)

private lemma hemiLinear_apply {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (qb : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    hemiLinear hn qb x =
      inner ℝ ((hemiOrthBasis hn).repr.symm x).1 (siteLiftVec qb.1 - siteLiftVec qb.2) := by
  dsimp [hemiLinear]
  change inner ℝ (siteLiftVec qb.1 - siteLiftVec qb.2) ((hemiOrthBasis hn).repr.symm x).1 = _
  exact real_inner_comm _ _

private lemma hemi_score_diff {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : EuclideanSpace ℝ (Fin 2)) (q b' : EuclideanSpace ℝ (Fin 2)) :
    ∃ r > 0, r * (inner ℝ ((hemiPlaneHomeomorph hn).symm x).1 (siteLiftVec q) -
      inner ℝ ((hemiPlaneHomeomorph hn).symm x).1 (siteLiftVec b')) =
        hemiLinear hn (q, b') x - hemiConst n (q, b') := by
  let w := ((hemiOrthBasis hn).repr.symm x).1
  have hw : inner ℝ n w = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((hemiOrthBasis hn).repr.symm x).2
  have hz_pos : 0 < ‖n + w‖ := norm_add_orth_pos hn hw
  refine ⟨‖n + w‖, hz_pos, ?_⟩
  have he_eq : ((hemiPlaneHomeomorph hn).symm x).1 = (‖n + w‖)⁻¹ • (n + w) := rfl
  rw [he_eq, real_inner_smul_left, real_inner_smul_left, ← mul_sub,
    mul_inv_cancel_left₀ hz_pos.ne', inner_add_left, inner_add_left, hemiLinear_apply]
  dsimp [hemiConst]; rw [inner_sub_right, inner_sub_right]; ring

private lemma hemi_open_polytope_sdiff_isPathConnected {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (P : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (hS_hemi : S ⊆ hemiSet n)
    (hiff : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((hemiPlaneHomeomorph hn).symm x).1 ∈ S ↔
        ∀ qb ∈ P, hemiLinear hn qb x < hemiConst n qb)
    (hne : S.Nonempty) (p₀ : EuclideanSpace ℝ (Fin 3)) : IsPathConnected (S \ {p₀}) := by
  let e := hemiPlaneHomeomorph hn
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ qb ∈ P, hemiLinear hn qb x < hemiConst n qb}
  have himg_W : (fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm '' W = S := by
    ext p
    simp only [Set.mem_image, Function.comp_apply]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hiff x).2 hx, fun hp ↦ ?_⟩
    exact ⟨e ⟨p, hS_hemi hp⟩, (hiff (e ⟨p, hS_hemi hp⟩)).1 (by simpa [e] using hp), by simp [e]⟩
  have hW_open : IsOpen W := by
    have heq : W = ⋂ qb ∈ P,
        {x : EuclideanSpace ℝ (Fin 2) | hemiLinear hn qb x < hemiConst n qb} := by
      ext x; simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isOpen_biInter_finset fun q _ ↦ isOpen_lt (hemiLinear hn q).continuous continuous_const
  have hW_conv : Convex ℝ W := fun x hx y hy a b ha hb hab qb hqb ↦ by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy qb hqb
    · have ha_m : a * hemiLinear hn qb x < a * hemiConst n qb :=
        mul_lt_mul_of_pos_left (hx qb hqb) ha_pos
      have hb_m : b * hemiLinear hn qb y ≤ b * hemiConst n qb :=
        mul_le_mul_of_nonneg_left (hy qb hqb).le hb
      linarith [show a * hemiConst n qb + b * hemiConst n qb = hemiConst n qb by
        rw [← add_mul, hab, one_mul]]
  have hcont_map : Continuous ((fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm) :=
    continuous_subtype_val.comp e.symm.continuous
  obtain ⟨p₁, hp₁⟩ := hne
  let x₁ := e ⟨p₁, hS_hemi hp₁⟩
  have hx₁ : x₁ ∈ W := (hiff x₁).1 (by simpa [x₁, e] using hp₁)
  by_cases hp₀ : p₀ ∈ S
  · let y₀ := e ⟨p₀, hS_hemi hp₀⟩
    have hy₀ : y₀ ∈ W := (hiff y₀).1 (by simpa [y₀, e] using hp₀)
    have hW_diff_path := plane_open_convex_sdiff_pathConnected hW_open hW_conv y₀ hy₀
    have hinj : Function.Injective ((fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm) :=
      Subtype.val_injective.comp e.symm.injective
    have himg_diff : (fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm '' (W \ {y₀}) = S \ {p₀} := by
      rw [Set.image_sdiff hinj, himg_W, Set.image_singleton]
      congr 2; change (e.symm (e ⟨p₀, hS_hemi hp₀⟩)).1 = p₀; simp [e]
    exact himg_diff ▸ hW_diff_path.image hcont_map
  · rw [Set.sdiff_singleton_eq_self hp₀]
    exact himg_W ▸ (hW_conv.isPathConnected ⟨x₁, hx₁⟩).image hcont_map

private lemma hemi_cell_iff {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (A Q : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ((hemiPlaneHomeomorph hn).symm x).1 ∈ sphericalVoronoiCell A Q ↔
      ∀ qb ∈ Q ×ˢ (A \ Q), hemiLinear hn qb x ≤ hemiConst n qb := by
  rw [mem_sphericalVoronoiCell_iff, and_iff_right ((hemiPlaneHomeomorph hn).symm x).2.1]
  refine ⟨fun h ⟨q, b'⟩ hqb ↦ ?_, fun h q hq b' hb' ↦ ?_⟩
  · obtain ⟨hq, hb'⟩ := Finset.mem_product.1 hqb
    obtain ⟨r, hr, hmul⟩ := hemi_score_diff hn x q b'
    have h1 := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.2 (h q hq b' hb'))
    linarith
  · obtain ⟨r, hr, hmul⟩ := hemi_score_diff hn x q b'
    have h1 := sub_nonpos.2 (h (q, b') (Finset.mem_product.2 ⟨hq, hb'⟩))
    nlinarith

private lemma hemi_openCell_iff {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (A Q : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ((hemiPlaneHomeomorph hn).symm x).1 ∈ sphericalVoronoiOpenCell A Q ↔
      ∀ qb ∈ Q ×ˢ (A \ Q), hemiLinear hn qb x < hemiConst n qb := by
  rw [mem_sphericalVoronoiOpenCell_iff, and_iff_right ((hemiPlaneHomeomorph hn).symm x).2.1]
  refine ⟨fun h ⟨q, b'⟩ hqb ↦ ?_, fun h q hq b' hb' ↦ ?_⟩
  · obtain ⟨hq, hb'⟩ := Finset.mem_product.1 hqb
    obtain ⟨r, hr, hmul⟩ := hemi_score_diff hn x q b'
    have h1 := mul_neg_of_pos_of_neg hr (sub_neg.2 (h q hq b' hb'))
    linarith
  · obtain ⟨r, hr, hmul⟩ := hemi_score_diff hn x q b'
    have h1 := sub_neg.2 (h (q, b') (Finset.mem_product.2 ⟨hq, hb'⟩))
    nlinarith

private lemma cell_hemisphere_bridge {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    IsPathConnected (sphericalVoronoiFrontier A Q) ∧
      IsPathConnected (sphericalVoronoiOpenCell A Q) ∧
      (∀ p₀ : EuclideanSpace ℝ (Fin 3),
        IsPathConnected (sphericalVoronoiOpenCell A Q \ {p₀})) ∧
      (∀ q ∈ Q, ∀ b ∈ A \ Q,
        ∃ p ∈ sphericalVoronoiFrontier A Q,
          inner ℝ p (siteLiftVec q) ≠ inner ℝ p (siteLiftVec b)) := by
  obtain ⟨n, δ, hn_sp, hδ, hcell_hemi⟩ :=
    exists_supporting_normal_sphericalVoronoiCell hA hgp hQ hAQ hne
  have hsub_hemi : sphericalVoronoiCell A Q ⊆ hemiSet n := fun p hp ↦
    ⟨(mem_sphericalVoronoiCell_iff.1 hp).1, hδ.trans (hcell_hemi p hp)⟩
  have hopen_hemi : sphericalVoronoiOpenCell A Q ⊆ hemiSet n :=
    (sphericalVoronoiOpenCell_subset_cell A Q).trans hsub_hemi
  let b := hemiOrthBasis hn_sp
  let e := hemiPlaneHomeomorph hn_sp
  let L := hemiLinear hn_sp
  let c := hemiConst n
  let P := Q ×ˢ (A \ Q)
  have hP : P.Nonempty := hQ.product hAQ
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ qb ∈ P, L qb x ≤ c qb}
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ qb ∈ P, L qb x < c qb}
  have he_symm_mem_K := hemi_cell_iff hn_sp A Q
  have he_symm_mem_U := hemi_openCell_iff hn_sp A Q
  have himg_of : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (EuclideanSpace ℝ (Fin 2))),
      S ⊆ hemiSet n → (∀ x, (e.symm x).1 ∈ S ↔ x ∈ W) →
      (fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm '' W = S := fun S W hS hiff ↦ by
    ext p; simp only [Set.mem_image, Function.comp_apply]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hiff x).2 hx, fun hp ↦ ?_⟩
    let p' : ↥(hemiSet n) := ⟨p, hS hp⟩
    exact ⟨e p', (hiff (e p')).1 (by simpa [e, p'] using hp), by simp [e, p']⟩
  have himg_K := himg_of _ K hsub_hemi he_symm_mem_K
  have himg_U := himg_of _ U hopen_hemi he_symm_mem_U
  have himg_fr : (fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm '' (K \ U) =
      sphericalVoronoiFrontier A Q := by
    rw [Set.image_sdiff (Subtype.val_injective.comp e.symm.injective), himg_K, himg_U,
      sphericalVoronoiFrontier_def]
  have hK_cpt : IsCompact K := by
    have hpre : K = e '' (Subtype.val ⁻¹' sphericalVoronoiCell A Q) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun hx ↦ ⟨e.symm x, (he_symm_mem_K x).2 hx, by simp⟩, fun ⟨p, hp, hpe⟩ ↦ ?_⟩
      subst hpe; exact (he_symm_mem_K _).1 (by simpa [e] using hp)
    rw [hpre]
    refine IsCompact.image ?_ e.continuous
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      Set.inter_eq_self_of_subset_right hsub_hemi]
    exact isCompact_sphericalVoronoiCell A Q
  obtain ⟨p₀, hp₀⟩ := (nonempty_sphericalVoronoiOpenCell_iff hgp hQA hQ hAQ).2 hne
  have hx₀ : e ⟨p₀, hopen_hemi hp₀⟩ ∈ U := (he_symm_mem_U _).1 (by simpa [e] using hp₀)
  obtain ⟨⟨hKU_homeo⟩, hhyper⟩ := frontier_homeo_sphere_of_compact_polytope P hP L c hK_cpt hx₀
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hKU_path : IsPathConnected (K \ U) := by
    have h1 := (isPathConnected_univ : IsPathConnected
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).image
      hKU_homeo.continuous
    rw [Set.image_univ_of_surjective hKU_homeo.surjective] at h1
    have h2 := h1.image continuous_subtype_val
    rwa [Set.image_univ, Subtype.range_coe] at h2
  have hcont_map : Continuous ((fun p : ↥(hemiSet n) ↦ p.1) ∘ e.symm) :=
    continuous_subtype_val.comp e.symm.continuous
  have hopen_sdiff := hemi_open_polytope_sdiff_isPathConnected hn_sp P
    (sphericalVoronoiOpenCell A Q) hopen_hemi he_symm_mem_U ⟨p₀, hp₀⟩
  have hopen_path : IsPathConnected (sphericalVoronoiOpenCell A Q) := by
    simpa [Set.sdiff_singleton_eq_self (show (0 : EuclideanSpace ℝ (Fin 3)) ∉
      sphericalVoronoiOpenCell A Q from fun h ↦ by
        have hsp := (mem_sphericalVoronoiOpenCell_iff.1 h).1
        simp at hsp)] using hopen_sdiff (0 : EuclideanSpace ℝ (Fin 3))
  refine ⟨himg_fr ▸ hKU_path.image hcont_map, hopen_path, hopen_sdiff, fun q hq b' hb' ↦ ?_⟩
  obtain ⟨y, hy_KU, _⟩ := hhyper (q, b') (Finset.mem_product.2 ⟨hq, hb'⟩)
  refine ⟨(e.symm y).1, himg_fr ▸ ⟨y, hy_KU, rfl⟩, fun heq ↦ ?_⟩
  let w := (b.repr.symm y).1
  have hw : inner ℝ n w = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm y).2
  have hz_pos : 0 < ‖n + w‖ := norm_add_orth_pos hn_sp hw
  have h1 : inner ℝ ((‖n + w‖)⁻¹ • (n + w)) (siteLiftVec q - siteLiftVec b') = 0 := by
    rw [inner_sub_right, sub_eq_zero]; exact heq
  rw [real_inner_smul_left, mul_eq_zero] at h1
  have h2 : inner ℝ (n + w) (siteLiftVec q - siteLiftVec b') = 0 :=
    h1.resolve_left (inv_pos.2 hz_pos).ne'
  rw [inner_add_left, ← hemiLinear_apply hn_sp (q, b') y] at h2
  have hc_eq : c (q, b') = -inner ℝ n (siteLiftVec q - siteLiftVec b') := by
    dsimp [c, hemiConst]; rw [← neg_sub, inner_neg_right]
  linarith

theorem isPathConnected_sphericalVoronoiFrontier
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    IsPathConnected (sphericalVoronoiFrontier A Q) :=
  (cell_hemisphere_bridge hA hgp hQA hQ hAQ hne).1

theorem isConnected_sphericalVoronoiFrontier
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    IsConnected (sphericalVoronoiFrontier A Q) :=
  (isPathConnected_sphericalVoronoiFrontier hA hgp hQA hQ hAQ hne).isConnected

theorem isPathConnected_sphericalVoronoiOpenCell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    IsPathConnected (sphericalVoronoiOpenCell A Q) :=
  (cell_hemisphere_bridge hA hgp hQA hQ hAQ hne).2.1

theorem isConnected_sphericalVoronoiOpenCell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    IsConnected (sphericalVoronoiOpenCell A Q) :=
  (isPathConnected_sphericalVoronoiOpenCell hA hgp hQA hQ hAQ hne).isConnected

theorem isPathConnected_sphericalVoronoiOpenCell_sdiff_singleton
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    IsPathConnected (sphericalVoronoiOpenCell A Q \ {p₀}) :=
  (cell_hemisphere_bridge hA hgp hQA hQ hAQ hne).2.2.1 p₀

theorem isConnected_sphericalVoronoiOpenCell_sdiff_singleton
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    IsConnected (sphericalVoronoiOpenCell A Q \ {p₀}) :=
  (isPathConnected_sphericalVoronoiOpenCell_sdiff_singleton hA hgp hQA hQ hAQ hne p₀).isConnected

theorem isConnected_sphericalVoronoiOpenCell_inter_sdiff_singleton
    {A Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ₂ : Q₂.Nonempty) (hAQ₂ : (A \ Q₂).Nonempty)
    (hne : (sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂).Nonempty)
    (p₀ : EuclideanSpace ℝ (Fin 3)) :
    IsConnected ((sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂) \ {p₀}) := by
  obtain ⟨p₁, hp₁_1, hp₁_2⟩ := hne
  have hcell2 : (sphericalVoronoiCell A Q₂).Nonempty :=
    ⟨p₁, sphericalVoronoiOpenCell_subset_cell A Q₂ hp₁_2⟩
  obtain ⟨n, δ, hn_sp, hδ, hcell_hemi⟩ :=
    exists_supporting_normal_sphericalVoronoiCell hA hgp hQ₂ hAQ₂ hcell2
  have hinter_hemi : sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂ ⊆
      hemiSet n := fun p hp ↦ ⟨(mem_sphericalVoronoiOpenCell_iff.1 hp.2).1,
    hδ.trans (hcell_hemi p (sphericalVoronoiOpenCell_subset_cell A Q₂ hp.2))⟩
  let P12 := Q₁ ×ˢ (A \ Q₁) ∪ Q₂ ×ˢ (A \ Q₂)
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((hemiPlaneHomeomorph hn_sp).symm x).1 ∈
          sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂ ↔
        ∀ qb ∈ P12, hemiLinear hn_sp qb x < hemiConst n qb := by
    intro x
    rw [Set.mem_inter_iff, hemi_openCell_iff hn_sp A Q₁ x, hemi_openCell_iff hn_sp A Q₂ x]
    simp only [P12, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ qb hqb ↦ hqb.elim (h1 qb) (h2 qb),
      fun h ↦ ⟨fun qb hqb ↦ h qb (Or.inl hqb), fun qb hqb ↦ h qb (Or.inr hqb)⟩⟩
  exact (hemi_open_polytope_sdiff_isPathConnected hn_sp P12
    (sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂)
    hinter_hemi hiff ⟨p₁, hp₁_1, hp₁_2⟩ p₀).isConnected

theorem exists_mem_sphericalVoronoiFrontier_inner_ne
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Q)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ A \ Q) :
    ∃ p ∈ sphericalVoronoiFrontier A Q,
      inner ℝ p (siteLiftVec q) ≠ inner ℝ p (siteLiftVec b) :=
  (cell_hemisphere_bridge hA hgp hQA hQ hAQ hne).2.2.2 q hq b hb

end CellTopologyTheorems

end Papers.arxiv_2204_01077

end
