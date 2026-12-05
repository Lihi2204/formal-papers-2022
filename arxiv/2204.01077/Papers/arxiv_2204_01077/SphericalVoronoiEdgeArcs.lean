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

public import Papers.arxiv_2204_01077.SphericalVoronoiEdges

/-!
# Great-Circle Edge Parametrization (`arXiv:2204.01077`, §2.4)

Proves injective great-circle arc parametrization `exists_edgeArc_param` for every edge of the
spherical order-$k$ Voronoi skeleton between two distinct vertices.

## Main declarations

- `exists_edgeArc_param`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Great-Circle Edge Parametrization and Endpoint Uniqueness -/

section EdgeParametrization

private lemma expand_in_orthonormal_pair {u₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₁ 1, u₁ 0]
    x = inner ℝ u₁ x • u₁ + inner ℝ u₂ x • u₂ := by
  intro u₂
  have hsq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hu₁
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa using h
  ext i
  have h0 : inner ℝ u₁ x = u₁ 0 * x 0 + u₁ 1 * x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]; ring
  have hu₂0 : u₂ 0 = -u₁ 1 := rfl
  have hu₂1 : u₂ 1 = u₁ 0 := rfl
  have h1 : inner ℝ u₂ x = -u₁ 1 * x 0 + u₁ 0 * x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, hu₂0, hu₂1]; ring
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₂0]
    rw [h0, h1]
    linear_combination -x 0 * hsq
  · rw [show i = 1 from Fin.ext hi]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₂1]
    rw [h0, h1]
    linear_combination -x 1 * hsq

private lemma exists_orthonormal_frame_closedEdge {k : ℕ}
    {A S P : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A)
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hP_eq : P = {a, b}) :
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      0 < δ ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      inner ℝ e₁ (siteLiftVec b - siteLiftVec a) = 0 ∧
      inner ℝ e₂ (siteLiftVec b - siteLiftVec a) = 0 ∧
      (∀ p ∈ closedEdgeSet A S P, δ < inner ℝ e₁ p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 3),
        inner ℝ p (siteLiftVec b - siteLiftVec a) = 0 →
        p = inner ℝ e₁ p • e₁ + inner ℝ e₂ p • e₂) := by
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he with ⟨hS, hP, p₀, hp₀⟩
  dsimp only at hS hP hp₀
  have hS_sub : S ⊆ A := (Finset.mem_powersetCard.1 hS).1
  have hP_sub : P ⊆ A \ S := (Finset.mem_powersetCard.1 hP).1
  let Q := insert a S
  have haP : a ∈ P := hP_eq ▸ Finset.mem_insert_self a {b}
  have hbP : b ∈ P := hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haS : a ∉ S := (Finset.mem_sdiff.1 (hP_sub haP)).2
  have hbS : b ∉ S := (Finset.mem_sdiff.1 (hP_sub hbP)).2
  have hbA : b ∈ A := (Finset.mem_sdiff.1 (hP_sub hbP)).1
  have hQ_ne : Q.Nonempty := ⟨a, Finset.mem_insert_self a S⟩
  have hAQ_ne : (A \ Q).Nonempty := ⟨b, Finset.mem_sdiff.2 ⟨hbA, by simp [Q, hab.symm, hbS]⟩⟩
  have hsub_cell : closedEdgeSet A S P ⊆ sphericalVoronoiCell A Q := by
    intro p hp
    rcases mem_closedEdgeSet_iff.1 hp with ⟨hp_sp, c, hs, hx, hy⟩
    refine mem_sphericalVoronoiCell_iff.2 ⟨hp_sp, fun q hq d hd ↦ ?_⟩
    have hqc : inner ℝ p (siteLiftVec q) ≤ c := by
      rcases Finset.mem_insert.1 hq with hqa | hqS
      · rw [hqa]; exact (hx a haP).le
      · exact hs q hqS
    have hdc : c ≤ inner ℝ p (siteLiftVec d) := by
      rw [Finset.mem_sdiff] at hd
      by_cases hdP : d ∈ P
      · exact (hx d hdP).ge
      · have hdS : d ∉ S := fun h ↦ hd.2 (Finset.mem_insert_of_mem h)
        exact hy d (Finset.mem_sdiff.2 ⟨hd.1, by simp [hdS, hdP]⟩)
    exact hqc.trans hdc
  have hp₀_cell : p₀ ∈ sphericalVoronoiCell A Q :=
    hsub_cell (openEdgeSet_subset_closedEdgeSet A S P hp₀)
  obtain ⟨n, δ₀, hn_sp, hδ₀, hsupp⟩ :=
    exists_supporting_normal_sphericalVoronoiCell hA hgp hQ_ne hAQ_ne ⟨p₀, hp₀_cell⟩
  let v := siteLiftVec b - siteLiftVec a
  have hv_ne : v ≠ 0 := sub_ne_zero.2 (siteLiftVec_injective.ne hab.symm)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let bOrth : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 2 hv_ne
  let n_proj : (ℝ ∙ v)ᗮ := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto n
  have hproj_inner : ∀ p : EuclideanSpace ℝ (Fin 3), inner ℝ p v = 0 →
      inner ℝ n_proj.1 p = inner ℝ n p := fun p hpv ↦ by
    have hp_orth : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 hpv
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨p, hp_orth⟩ n
  have hp₀_v : inner ℝ p₀ v = 0 := by
    rcases (mem_openEdgeSet_iff.1 hp₀).2 with ⟨c, _, hx, _⟩
    dsimp [v]; rw [inner_sub_right, hx b hbP, hx a haP, sub_self]
  have hn_proj_pos : δ₀ < inner ℝ n_proj.1 p₀ := by
    rw [hproj_inner p₀ hp₀_v]; exact hsupp p₀ hp₀_cell
  have hn_proj_ne : n_proj.1 ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hn_proj_pos; linarith
  have hnp_pos : 0 < ‖n_proj.1‖ := norm_pos_iff.2 hn_proj_ne
  let e₁ : EuclideanSpace ℝ (Fin 3) := (‖n_proj.1‖)⁻¹ • n_proj.1
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnp_pos, inv_mul_cancel₀ hnp_pos.ne']
  have he₁_orth : e₁ ∈ (ℝ ∙ v)ᗮ := (ℝ ∙ v)ᗮ.smul_mem _ n_proj.2
  let u₁ : EuclideanSpace ℝ (Fin 2) := bOrth.repr ⟨e₁, he₁_orth⟩
  have hu₁_norm : ‖u₁‖ = 1 := by
    simpa [u₁, LinearIsometryEquiv.norm_map] using he₁_norm
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₁ 1, u₁ 0]
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hu₁_norm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa [u₂, add_comm] using h
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hu₂0 : u₂ 0 = -u₁ 1 := rfl
    have hu₂1 : u₂ 1 = u₁ 0 := rfl
    simp only [star_trivial, hu₂0, hu₂1]
    ring
  let e₂ : EuclideanSpace ℝ (Fin 3) := (bOrth.repr.symm u₂).1
  have he₂_norm : ‖e₂‖ = 1 := by
    change ‖(bOrth.repr.symm u₂ : (ℝ ∙ v)ᗮ)‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact hu₂_norm
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    have h1 : inner ℝ e₁ e₂ = inner ℝ (⟨e₁, he₁_orth⟩ : (ℝ ∙ v)ᗮ) (bOrth.repr.symm u₂) := rfl
    rw [h1, ← bOrth.repr.inner_map_map, bOrth.repr.apply_symm_apply]
    exact hu₁₂
  refine ⟨e₁, e₂, δ₀ / ‖n_proj.1‖, div_pos hδ₀ hnp_pos, he₁_norm, he₂_norm, he₁₂,
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 he₁_orth,
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (bOrth.repr.symm u₂).2,
    fun p hp ↦ ?_, fun p hpv ↦ ?_⟩
  · have hpv : inner ℝ p v = 0 := by
      rcases (mem_closedEdgeSet_iff.1 hp).2 with ⟨c, _, hx, _⟩
      dsimp [v]; rw [inner_sub_right, hx b hbP, hx a haP, sub_self]
    have hlt := hsupp p (hsub_cell hp)
    rw [← hproj_inner p hpv] at hlt
    simp only [e₁, real_inner_smul_left, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hlt hnp_pos
  · have hp_orth : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 hpv
    have hexp := expand_in_orthonormal_pair hu₁_norm (bOrth.repr ⟨p, hp_orth⟩)
    dsimp only at hexp
    have hs1 : inner ℝ u₁ (bOrth.repr ⟨p, hp_orth⟩) = inner ℝ e₁ p := by
      dsimp [u₁]; rw [bOrth.repr.inner_map_map]; rfl
    have hs2 : inner ℝ u₂ (bOrth.repr ⟨p, hp_orth⟩) = inner ℝ e₂ p := by
      calc inner ℝ u₂ (bOrth.repr ⟨p, hp_orth⟩)
          = inner ℝ (bOrth.repr (bOrth.repr.symm u₂)) (bOrth.repr ⟨p, hp_orth⟩) := by
            rw [bOrth.repr.apply_symm_apply]
        _ = inner ℝ (bOrth.repr.symm u₂) ⟨p, hp_orth⟩ := bOrth.repr.inner_map_map _ _
        _ = inner ℝ e₂ p := rfl
    rw [hs1, hs2] at hexp
    have hsym := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (bOrth.repr.symm z).1) hexp
    simpa [u₁, e₂] using hsym

theorem exists_edgeArc_param {k : ℕ} {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A) :
    ∃ (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) (γ : Path v₁ v₂),
      v₁ ≠ v₂ ∧
      v₁ ∈ sphericalVoronoiVertices k A ∧
      v₂ ∈ sphericalVoronoiVertices k A ∧
      Function.Injective γ ∧
      Set.range γ = closedEdgeSet A S P ∧
      γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P ∧
      (∀ p ∈ closedEdgeSet A S P, ∀ q ∈ closedEdgeSet A S P, q ≠ -p) := by
  classical
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he with ⟨hS, hP, p₀, hp₀⟩
  dsimp only at hS hP hp₀
  obtain ⟨a, b, hab, hP_eq⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hP).2
  have haP : a ∈ P := hP_eq ▸ Finset.mem_insert_self a {b}
  have hbP : b ∈ P := hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  obtain ⟨e₁, e₂, δ, hδ, he₁, he₂, he₁₂, he₁v, he₂v, hsupp, hexpand⟩ :=
    exists_orthonormal_frame_closedEdge hA hgp he hab hP_eq
  let arcPt : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (Real.sqrt (1 + t ^ 2))⁻¹ • (e₁ + t • e₂)
  have harc_norm_sq : ∀ t : ℝ, ‖e₁ + t • e₂‖ ^ 2 = 1 + t ^ 2 := fun t ↦ by
    rw [norm_add_sq_real, he₁, one_pow, norm_smul, Real.norm_eq_abs, he₂, mul_one, sq_abs,
      real_inner_smul_right, he₁₂, mul_zero, mul_zero, add_zero]
  have harc_mem_sp : ∀ t : ℝ, arcPt t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro t
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hnorm : ‖e₁ + t • e₂‖ = Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), harc_norm_sq t]
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, hnorm, inv_mul_cancel₀ hpos.ne']
  have harc_e₁ : ∀ t : ℝ, inner ℝ e₁ (arcPt t) = (Real.sqrt (1 + t ^ 2))⁻¹ := fun t ↦ by
    dsimp [arcPt]
    rw [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, he₁, one_pow,
      real_inner_smul_right, he₁₂, mul_zero, add_zero, mul_one]
  have harc_e₂ : ∀ t : ℝ, inner ℝ e₂ (arcPt t) = t * (Real.sqrt (1 + t ^ 2))⁻¹ := fun t ↦ by
    dsimp [arcPt]
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁₂
    rw [real_inner_smul_right, inner_add_right, he₂₁, zero_add,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₂, one_pow, mul_one, mul_comm]
  have harc_inj : Function.Injective arcPt := by
    intro t₁ t₂ heq
    have h1 : inner ℝ e₁ (arcPt t₁) = inner ℝ e₁ (arcPt t₂) := congrArg (inner ℝ e₁) heq
    have h2 : inner ℝ e₂ (arcPt t₁) = inner ℝ e₂ (arcPt t₂) := congrArg (inner ℝ e₂) heq
    rw [harc_e₁, harc_e₁] at h1
    rw [harc_e₂, harc_e₂, h1] at h2
    have hpos : 0 < (Real.sqrt (1 + t₂ ^ 2))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    exact mul_right_cancel₀ hpos.ne' h2
  have harc_v : ∀ t : ℝ, inner ℝ (arcPt t) (siteLiftVec b) =
      inner ℝ (arcPt t) (siteLiftVec a) := fun t ↦ by
    rw [← sub_eq_zero, ← inner_sub_right]
    dsimp [arcPt]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, he₁v, he₂v, mul_zero,
      add_zero, mul_zero]
  have hp_eq_arc : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      inner ℝ p (siteLiftVec b) = inner ℝ p (siteLiftVec a) →
      0 < inner ℝ e₁ p →
      p = arcPt (inner ℝ e₂ p / inner ℝ e₁ p) := by
    intro p hp_sp hpab hpos
    have hpv : inner ℝ p (siteLiftVec b - siteLiftVec a) = 0 := by
      rw [inner_sub_right, sub_eq_zero]; exact hpab
    let t := inner ℝ e₂ p / inner ℝ e₁ p
    have ht : inner ℝ e₁ p * t = inner ℝ e₂ p := by
      dsimp [t]; exact mul_div_cancel₀ _ hpos.ne'
    have h1 : p = inner ℝ e₁ p • (e₁ + t • e₂) := by
      have h2 := hexpand p hpv
      conv_lhs => rw [h2]
      rw [smul_add, smul_smul, ht]
    have hnorm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_sp
    have hnorm2 : 1 = inner ℝ e₁ p * Real.sqrt (1 + t ^ 2) := by
      have h := congrArg norm h1
      rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        ← Real.sqrt_sq (norm_nonneg _), harc_norm_sq t] at h
      exact h
    have hinv : inner ℝ e₁ p = (Real.sqrt (1 + t ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left hnorm2.symm
    have hres : p = arcPt t := by rw [h1, hinv]
    exact hres
  let uDir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    if x ∈ S then siteLiftVec x - siteLiftVec a else siteLiftVec a - siteLiftVec x
  let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ e₁ (uDir x)
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ e₂ (uDir x)
  have hinner_u : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (arcPt t) (uDir x) = (Real.sqrt (1 + t ^ 2))⁻¹ * (α x + t * β x) := by
    intro t x
    dsimp [arcPt, α, β]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have harc_closed : ∀ t : ℝ,
      arcPt t ∈ closedEdgeSet A S P ↔ ∀ x ∈ A \ P, α x + t * β x ≤ 0 := by
    intro t
    rw [mem_closedEdgeSet_iff, and_iff_right (harc_mem_sp t)]
    have hpos : 0 < (Real.sqrt (1 + t ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    constructor
    · rintro ⟨c, hs, hx, hy⟩ x hxAP
      have hxA := (Finset.mem_sdiff.1 hxAP).1
      have hxP := (Finset.mem_sdiff.1 hxAP).2
      have hca : inner ℝ (arcPt t) (siteLiftVec a) = c := hx a haP
      have hle : inner ℝ (arcPt t) (uDir x) ≤ 0 := by
        dsimp [uDir]; split_ifs with hxS
        · rw [inner_sub_right, hca]; linarith [hs x hxS]
        · rw [inner_sub_right, hca]
          linarith [hy x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩)]
      rw [hinner_u, mul_nonpos_iff, or_iff_left (not_and.2 fun h _ ↦ h.not_gt hpos)] at hle
      exact hle.2
    · intro h
      refine ⟨inner ℝ (arcPt t) (siteLiftVec a), fun s hs ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hsA := (Finset.mem_powersetCard.1 hS).1 hs
        have hsP : s ∉ P := fun h1 ↦
          (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hP).1 h1)).2 hs
        have h1 := mul_nonpos_of_nonneg_of_nonpos hpos.le (h s (Finset.mem_sdiff.2 ⟨hsA, hsP⟩))
        rw [← hinner_u] at h1
        dsimp [uDir] at h1; rw [ite_eq_left hs, inner_sub_right] at h1
        linarith
      · rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact harc_v t
      · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
        have h1 := mul_nonpos_of_nonneg_of_nonpos hpos.le
          (h y (Finset.mem_sdiff.2 ⟨hy.1, hy.2.2⟩))
        rw [← hinner_u] at h1
        dsimp [uDir] at h1; rw [ite_eq_right hy.2.1, inner_sub_right] at h1
        linarith
  have harc_open : ∀ t : ℝ,
      arcPt t ∈ openEdgeSet A S P ↔ ∀ x ∈ A \ P, α x + t * β x < 0 := by
    intro t
    rw [mem_openEdgeSet_iff, and_iff_right (harc_mem_sp t)]
    have hpos : 0 < (Real.sqrt (1 + t ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    constructor
    · rintro ⟨c, hs, hx, hy⟩ x hxAP
      have hxA := (Finset.mem_sdiff.1 hxAP).1
      have hxP := (Finset.mem_sdiff.1 hxAP).2
      have hca : inner ℝ (arcPt t) (siteLiftVec a) = c := hx a haP
      have hlt : inner ℝ (arcPt t) (uDir x) < 0 := by
        dsimp [uDir]; split_ifs with hxS
        · rw [inner_sub_right, hca]; exact sub_neg.2 (hs x hxS)
        · rw [inner_sub_right, hca]
          exact sub_neg.2 (hy x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩))
      rw [hinner_u] at hlt
      exact (mul_neg_iff.1 hlt).elim (fun h ↦ h.2) (fun h ↦ False.elim (hpos.not_gt h.1))
    · intro h
      refine ⟨inner ℝ (arcPt t) (siteLiftVec a), fun s hs ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hsA := (Finset.mem_powersetCard.1 hS).1 hs
        have hsP : s ∉ P := fun h1 ↦
          (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hP).1 h1)).2 hs
        have h1 := mul_neg_of_pos_of_neg hpos (h s (Finset.mem_sdiff.2 ⟨hsA, hsP⟩))
        rw [← hinner_u] at h1
        dsimp [uDir] at h1; rw [ite_eq_left hs, inner_sub_right] at h1
        linarith
      · rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact harc_v t
      · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
        have h1 := mul_neg_of_pos_of_neg hpos (h y (Finset.mem_sdiff.2 ⟨hy.1, hy.2.2⟩))
        rw [← hinner_u] at h1
        dsimp [uDir] at h1; rw [ite_eq_right hy.2.1, inner_sub_right] at h1
        linarith
  have hp₀_supp := hsupp p₀ (openEdgeSet_subset_closedEdgeSet A S P hp₀)
  have hp₀_ab : inner ℝ p₀ (siteLiftVec b) = inner ℝ p₀ (siteLiftVec a) := by
    rcases (mem_openEdgeSet_iff.1 hp₀).2 with ⟨c, _, hx, _⟩; rw [hx b hbP, hx a haP]
  have hp₀_arc := hp_eq_arc p₀ (mem_openEdgeSet_iff.1 hp₀).1 hp₀_ab (hδ.trans hp₀_supp)
  let t₀ := inner ℝ e₂ p₀ / inner ℝ e₁ p₀
  have ht₀_open : ∀ x ∈ A \ P, α x + t₀ * β x < 0 :=
    (harc_open t₀).1 (hp₀_arc ▸ hp₀)
  have harc_bd : ∀ t : ℝ, arcPt t ∈ closedEdgeSet A S P → |t| < δ⁻¹ := by
    intro t ht
    have h1 := hsupp (arcPt t) ht
    rw [harc_e₁] at h1
    have hsqrt_lt : Real.sqrt (1 + t ^ 2) < δ⁻¹ :=
      (lt_inv_comm₀ hδ (Real.sqrt_pos.2 (by positivity))).1 h1
    have hsq : 1 + t ^ 2 < (δ⁻¹) ^ 2 := by
      rw [← Real.sqrt_sq (inv_pos.2 hδ).le, Real.sqrt_lt_sqrt_iff (by positivity)] at hsqrt_lt
      exact hsqrt_lt
    have htsq : |t| ^ 2 < (δ⁻¹) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg t, inv_pos.2 hδ]
  let Ineg := (A \ P).filter fun x ↦ β x < 0
  let Ipos := (A \ P).filter fun x ↦ 0 < β x
  have hIneg : Ineg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    let t := min t₀ (-δ⁻¹ - 1)
    have ht_mem : arcPt t ∈ closedEdgeSet A S P := (harc_closed t).2 fun x hx ↦ by
      have hge : 0 ≤ β x := not_lt.1 (hemp hx)
      have hle : t * β x ≤ t₀ * β x := mul_le_mul_of_nonneg_right (min_le_left _ _) hge
      linarith [ht₀_open x hx]
    have hbd := harc_bd t ht_mem
    have h1 : t ≤ -δ⁻¹ - 1 := min_le_right _ _
    have h2 : δ⁻¹ + 1 ≤ -t := by linarith
    linarith [neg_le_abs t]
  have hIpos : Ipos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    let t := max t₀ (δ⁻¹ + 1)
    have ht_mem : arcPt t ∈ closedEdgeSet A S P := (harc_closed t).2 fun x hx ↦ by
      have hle : β x ≤ 0 := not_lt.1 (hemp hx)
      have hmul : t * β x ≤ t₀ * β x := mul_le_mul_of_nonpos_right (le_max_left _ _) hle
      linarith [ht₀_open x hx]
    have hbd := harc_bd t ht_mem
    have h1 : δ⁻¹ + 1 ≤ t := le_max_right _ _
    linarith [le_abs_self t]
  let tmin := Ineg.sup' hIneg fun x ↦ -α x / β x
  let tmax := Ipos.inf' hIpos fun x ↦ -α x / β x
  have htmin_lt : tmin < t₀ := by
    rw [Finset.sup'_lt_iff hIneg]
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    rw [div_lt_iff_of_neg hx'.2]
    linarith [ht₀_open x hx'.1]
  have htmax_gt : t₀ < tmax := by
    rw [Finset.lt_inf'_iff hIpos]
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    rw [lt_div_iff₀ hx'.2]
    linarith [ht₀_open x hx'.1]
  have htmin_lt_tmax : tmin < tmax := htmin_lt.trans htmax_gt
  have harc_Icc : ∀ t : ℝ, arcPt t ∈ closedEdgeSet A S P ↔ t ∈ Set.Icc tmin tmax := by
    intro t
    rw [harc_closed]
    constructor
    · intro h
      refine ⟨Finset.sup'_le hIneg _ fun x hx ↦ ?_, Finset.le_inf' hIpos _ fun x hx ↦ ?_⟩
      · have hx' := Finset.mem_filter.1 hx
        rw [div_le_iff_of_neg hx'.2]
        linarith [h x hx'.1]
      · have hx' := Finset.mem_filter.1 hx
        rw [le_div_iff₀ hx'.2]
        linarith [h x hx'.1]
    · rintro ⟨h1, h2⟩ x hx
      rcases lt_trichotomy (β x) 0 with hneg | h0 | hpos
      · have hle : -α x / β x ≤ t :=
          (Finset.le_sup' (fun y ↦ -α y / β y) (Finset.mem_filter.2 ⟨hx, hneg⟩)).trans h1
        rw [div_le_iff_of_neg hneg] at hle
        linarith
      · have := ht₀_open x hx
        rw [h0, mul_zero] at this ⊢
        linarith
      · have hle : t ≤ -α x / β x :=
          h2.trans (Finset.inf'_le (fun y ↦ -α y / β y) (Finset.mem_filter.2 ⟨hx, hpos⟩))
        rw [le_div_iff₀ hpos] at hle
        linarith
  have harc_Ioo : ∀ t : ℝ, arcPt t ∈ openEdgeSet A S P ↔ t ∈ Set.Ioo tmin tmax := by
    intro t
    rw [harc_open]
    constructor
    · intro h
      refine ⟨(Finset.sup'_lt_iff hIneg).2 fun x hx ↦ ?_,
          (Finset.lt_inf'_iff hIpos).2 fun x hx ↦ ?_⟩
      · have hx' := Finset.mem_filter.1 hx
        rw [div_lt_iff_of_neg hx'.2]
        linarith [h x hx'.1]
      · have hx' := Finset.mem_filter.1 hx
        rw [lt_div_iff₀ hx'.2]
        linarith [h x hx'.1]
    · rintro ⟨h1, h2⟩ x hx
      rcases lt_trichotomy (β x) 0 with hneg | h0 | hpos
      · have hlt : -α x / β x < t :=
          (Finset.le_sup' (fun y ↦ -α y / β y) (Finset.mem_filter.2 ⟨hx, hneg⟩)).trans_lt h1
        rw [div_lt_iff_of_neg hneg] at hlt
        linarith
      · have := ht₀_open x hx
        rw [h0, mul_zero] at this ⊢
        linarith
      · have hlt : t < -α x / β x :=
          h2.trans_le (Finset.inf'_le (fun y ↦ -α y / β y) (Finset.mem_filter.2 ⟨hx, hpos⟩))
        rw [lt_div_iff₀ hpos] at hlt
        linarith
  have hend_vertex : ∀ (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      t ∈ Set.Icc tmin tmax → x₀ ∈ A \ P → α x₀ + t * β x₀ = 0 →
      arcPt t ∈ sphericalVoronoiVertices k A := by
    intro t x₀ ht hx₀ hzero
    have hpt_closed := (harc_Icc t).2 ht
    have hpos_sq : 0 < (Real.sqrt (1 + t ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    let c := inner ℝ (arcPt t) (siteLiftVec a)
    have hx₀_eq : inner ℝ (arcPt t) (siteLiftVec x₀) = c := by
      have h1 := hinner_u t x₀
      rw [hzero, mul_zero] at h1
      dsimp [uDir] at h1
      split_ifs at h1 <;> rw [inner_sub_right] at h1 <;> linarith
    have hx₀A := (Finset.mem_sdiff.1 hx₀).1
    have hx₀P := (Finset.mem_sdiff.1 hx₀).2
    let T := insert x₀ P
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem hx₀P, (Finset.mem_powersetCard.1 hP).2]
    have hTA : T ⊆ A := Finset.insert_subset_iff.2 ⟨hx₀A,
      (Finset.mem_powersetCard.1 hP).1.trans Finset.sdiff_subset⟩
    have hcT : ∀ z ∈ T, inner ℝ (arcPt t) (siteLiftVec z) = c := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzP
      · exact hx₀_eq
      · rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · rfl
        · exact harc_v t
    have hneT : ∀ y ∈ A \ T, inner ℝ (arcPt t) (siteLiftVec y) ≠ c := by
      intro y hy heq
      have hyA := (Finset.mem_sdiff.1 hy).1
      have hyT := (Finset.mem_sdiff.1 hy).2
      have h4 : (insert y T).card = 4 := by
        rw [Finset.card_insert_of_notMem hyT, hT_card]
      exact no_four_equal_score_of_generalPosition hgp
        (Finset.insert_subset_iff.2 ⟨hyA, hTA⟩) h4.ge (harc_mem_sp t) fun z hz ↦ by
          rcases Finset.mem_insert.1 hz with rfl | hzT
          · exact heq
          · exact hcT z hzT
    have hlt_all := (harc_closed t).1 hpt_closed
    by_cases hx₀S : x₀ ∈ S
    · have hk2 : 2 ≤ k := by
        have hpos : 0 < S.card := Finset.card_pos.2 ⟨x₀, hx₀S⟩
        rw [(Finset.mem_powersetCard.1 hS).2] at hpos
        omega
      have hfilt : A.filter (fun y ↦ inner ℝ (arcPt t) (siteLiftVec y) < c) = S.erase x₀ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hyA, hlt⟩
          have hy_ne : y ≠ x₀ := by rintro rfl; linarith
          refine ⟨hy_ne, ?_⟩
          by_contra hyS
          by_cases hyP : y ∈ P
          · linarith [hcT y (Finset.mem_insert_of_mem hyP)]
          · have h1 := hlt_all y (Finset.mem_sdiff.2 ⟨hyA, hyP⟩)
            have h2 := mul_nonpos_of_nonneg_of_nonpos hpos_sq.le h1
            rw [← hinner_u] at h2
            dsimp [uDir] at h2; rw [ite_eq_right hyS, inner_sub_right] at h2
            linarith
        · rintro ⟨hy_ne, hyS⟩
          have hyA := (Finset.mem_powersetCard.1 hS).1 hyS
          have hyT : y ∉ T := by
            simp only [T, Finset.mem_insert, not_or]
            exact ⟨hy_ne, fun hyP ↦
              (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hP).1 hyP)).2 hyS⟩
          have hne_y := hneT y (Finset.mem_sdiff.2 ⟨hyA, hyT⟩)
          have hyP : y ∉ P := fun h ↦ hyT (Finset.mem_insert_of_mem h)
          have h1 := hlt_all y (Finset.mem_sdiff.2 ⟨hyA, hyP⟩)
          have h2 := mul_nonpos_of_nonneg_of_nonpos hpos_sq.le h1
          rw [← hinner_u] at h2
          dsimp [uDir] at h2; rw [ite_eq_left hyS, inner_sub_right] at h2
          exact ⟨hyA, lt_of_le_of_ne (by linarith) hne_y⟩
      rw [mem_sphericalVoronoiVertices_iff]
      left
      refine ⟨hk2, mem_sphericalVoronoiVertexSet_iff.2 ⟨harc_mem_sp t, T,
        Finset.mem_powersetCard.2 ⟨hTA, hT_card⟩, c, hcT, ?_, hneT⟩⟩
      rw [hfilt, Finset.card_erase_of_mem hx₀S, (Finset.mem_powersetCard.1 hS).2]
      omega
    · have hfilt : A.filter (fun y ↦ inner ℝ (arcPt t) (siteLiftVec y) < c) = S := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hyA, hlt⟩
          by_contra hyS
          by_cases hyP : y ∈ P
          · linarith [hcT y (Finset.mem_insert_of_mem hyP)]
          · have h1 := hlt_all y (Finset.mem_sdiff.2 ⟨hyA, hyP⟩)
            have h2 := mul_nonpos_of_nonneg_of_nonpos hpos_sq.le h1
            rw [← hinner_u] at h2
            dsimp [uDir] at h2; rw [ite_eq_right hyS, inner_sub_right] at h2
            linarith
        · intro hyS
          have hyA := (Finset.mem_powersetCard.1 hS).1 hyS
          have hy_ne : y ≠ x₀ := fun h ↦ hx₀S (h ▸ hyS)
          have hyT : y ∉ T := by
            simp only [T, Finset.mem_insert, not_or]
            exact ⟨hy_ne, fun hyP ↦
              (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hP).1 hyP)).2 hyS⟩
          have hne_y := hneT y (Finset.mem_sdiff.2 ⟨hyA, hyT⟩)
          have hyP : y ∉ P := fun h ↦ hyT (Finset.mem_insert_of_mem h)
          have h1 := hlt_all y (Finset.mem_sdiff.2 ⟨hyA, hyP⟩)
          have h2 := mul_nonpos_of_nonneg_of_nonpos hpos_sq.le h1
          rw [← hinner_u] at h2
          dsimp [uDir] at h2; rw [ite_eq_left hyS, inner_sub_right] at h2
          exact ⟨hyA, lt_of_le_of_ne (by linarith) hne_y⟩
      rw [mem_sphericalVoronoiVertices_iff]
      right
      refine mem_sphericalVoronoiVertexSet_iff.2 ⟨harc_mem_sp t, T,
        Finset.mem_powersetCard.2 ⟨hTA, hT_card⟩, c, hcT, ?_, hneT⟩
      rw [hfilt, (Finset.mem_powersetCard.1 hS).2]
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := Finset.exists_mem_eq_sup' hIneg fun x ↦ -α x / β x
  have hx₁' := Finset.mem_filter.1 hx₁_mem
  have hv₁ : arcPt tmin ∈ sphericalVoronoiVertices k A := by
    refine hend_vertex tmin x₁ ⟨le_rfl, htmin_lt_tmax.le⟩ hx₁'.1 ?_
    have htm : tmin = -α x₁ / β x₁ := hx₁_eq
    rw [htm, div_mul_cancel₀ _ hx₁'.2.ne, add_neg_cancel]
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := Finset.exists_mem_eq_inf' hIpos fun x ↦ -α x / β x
  have hx₂' := Finset.mem_filter.1 hx₂_mem
  have hv₂ : arcPt tmax ∈ sphericalVoronoiVertices k A := by
    refine hend_vertex tmax x₂ ⟨htmin_lt_tmax.le, le_rfl⟩ hx₂'.1 ?_
    have htm : tmax = -α x₂ / β x₂ := hx₂_eq
    rw [htm, div_mul_cancel₀ _ hx₂'.2.ne', add_neg_cancel]
  let φ : unitInterval → ℝ := fun τ ↦ (1 - (τ : ℝ)) * tmin + (τ : ℝ) * tmax
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_inj : Function.Injective φ := fun τ₁ τ₂ h ↦ by
    dsimp [φ] at h
    have : ((τ₁ : ℝ) - (τ₂ : ℝ)) * (tmax - tmin) = 0 := by linarith
    exact Subtype.ext
      (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 htmin_lt_tmax.ne')))
  have harc_cont : Continuous arcPt := by
    have hinv : Continuous fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹ :=
      (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun t ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    exact hinv.smul (continuous_const.add (continuous_id.smul continuous_const))
  let γ : Path (arcPt tmin) (arcPt tmax) :=
    { toFun := fun τ ↦ arcPt (φ τ)
      continuous_toFun := harc_cont.comp hφ_cont
      source' := by simp [φ]
      target' := by simp [φ] }
  refine ⟨arcPt tmin, arcPt tmax, γ, harc_inj.ne htmin_lt_tmax.ne, hv₁, hv₂,
    harc_inj.comp hφ_inj, ?_, ?_, fun p hp q hq heq ↦ ?_⟩
  · ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨τ, rfl⟩
      refine (harc_Icc (φ τ)).2 ⟨?_, ?_⟩
      · have : (φ τ) - tmin = (τ : ℝ) * (tmax - tmin) := by dsimp [φ]; ring
        have h0 : 0 ≤ (τ : ℝ) * (tmax - tmin) :=
          mul_nonneg τ.2.1 (sub_nonneg.2 htmin_lt_tmax.le)
        linarith
      · have : tmax - φ τ = (1 - (τ : ℝ)) * (tmax - tmin) := by dsimp [φ]; ring
        have h0 : 0 ≤ (1 - (τ : ℝ)) * (tmax - tmin) :=
          mul_nonneg (sub_nonneg.2 τ.2.2) (sub_nonneg.2 htmin_lt_tmax.le)
        linarith
    · intro hp
      have hp_supp := hsupp p hp
      have hp_ab : inner ℝ p (siteLiftVec b) = inner ℝ p (siteLiftVec a) := by
        rcases (mem_closedEdgeSet_iff.1 hp).2 with ⟨c, _, hx, _⟩; rw [hx b hbP, hx a haP]
      have hp_arc := hp_eq_arc p (mem_closedEdgeSet_iff.1 hp).1 hp_ab (hδ.trans hp_supp)
      let t := inner ℝ e₂ p / inner ℝ e₁ p
      have ht_icc : t ∈ Set.Icc tmin tmax := (harc_Icc t).1 (hp_arc ▸ hp)
      let τ_val := (t - tmin) / (tmax - tmin)
      have hdenom : 0 < tmax - tmin := sub_pos.2 htmin_lt_tmax
      have hτ_mem : τ_val ∈ unitInterval :=
        ⟨div_nonneg (sub_nonneg.2 ht_icc.1) hdenom.le,
         (div_le_one hdenom).2 (by linarith [ht_icc.2])⟩
      refine ⟨⟨τ_val, hτ_mem⟩, ?_⟩
      change arcPt (φ ⟨τ_val, hτ_mem⟩) = p
      have hφ_eq : φ ⟨τ_val, hτ_mem⟩ = t := by
        dsimp [φ, τ_val]; field_simp [hdenom.ne']; ring
      rw [hφ_eq, ← hp_arc]
  · ext p
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine (harc_Ioo (φ τ)).2 ⟨?_, ?_⟩
      · have : φ τ - tmin = (τ : ℝ) * (tmax - tmin) := by dsimp [φ]; ring
        have h0 : 0 < (τ : ℝ) * (tmax - tmin) :=
          mul_pos (Subtype.mk_lt_mk.1 hτ.1) (sub_pos.2 htmin_lt_tmax)
        linarith
      · have : tmax - φ τ = (1 - (τ : ℝ)) * (tmax - tmin) := by dsimp [φ]; ring
        have h0 : 0 < (1 - (τ : ℝ)) * (tmax - tmin) :=
          mul_pos (sub_pos.2 (Subtype.mk_lt_mk.1 hτ.2)) (sub_pos.2 htmin_lt_tmax)
        linarith
    · intro hp
      have hp_supp := hsupp p (openEdgeSet_subset_closedEdgeSet A S P hp)
      have hp_ab : inner ℝ p (siteLiftVec b) = inner ℝ p (siteLiftVec a) := by
        rcases (mem_openEdgeSet_iff.1 hp).2 with ⟨c, _, hx, _⟩; rw [hx b hbP, hx a haP]
      have hp_arc := hp_eq_arc p (mem_openEdgeSet_iff.1 hp).1 hp_ab (hδ.trans hp_supp)
      let t := inner ℝ e₂ p / inner ℝ e₁ p
      have ht_ioo : t ∈ Set.Ioo tmin tmax := (harc_Ioo t).1 (hp_arc ▸ hp)
      let τ_val := (t - tmin) / (tmax - tmin)
      have hdenom : 0 < tmax - tmin := sub_pos.2 htmin_lt_tmax
      have hτ0 : 0 < τ_val := div_pos (sub_pos.2 ht_ioo.1) hdenom
      have hτ1 : τ_val < 1 := (div_lt_one hdenom).2 (by linarith [ht_ioo.2])
      have hτ_mem : τ_val ∈ unitInterval := ⟨hτ0.le, hτ1.le⟩
      refine ⟨⟨τ_val, hτ_mem⟩, ⟨Subtype.mk_lt_mk.2 hτ0, Subtype.mk_lt_mk.2 hτ1⟩, ?_⟩
      change arcPt (φ ⟨τ_val, hτ_mem⟩) = p
      have hφ_eq : φ ⟨τ_val, hτ_mem⟩ = t := by
        dsimp [φ, τ_val]; field_simp [hdenom.ne']; ring
      rw [hφ_eq, ← hp_arc]
  · have h1 := hsupp p hp
    have h2 := hsupp q hq
    rw [heq, inner_neg_right] at h2
    linarith

end EdgeParametrization

end Papers.arxiv_2204_01077

end
