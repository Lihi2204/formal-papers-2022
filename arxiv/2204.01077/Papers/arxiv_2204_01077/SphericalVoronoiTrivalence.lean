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

public import Papers.arxiv_2204_01077.SphericalVoronoiSkeleton

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Trivalence of the Spherical Order-$k$ Voronoi 1-Skeleton (`arXiv:2204.01077`, §2.4)

Constructs the three incident edge pairs at every vertex of `sphericalVoronoiGraph k A`, proves
every vertex has degree `3` (`sphericalVoronoiGraph_degree_eq_three`), and deduces the
handshaking identity `2 * e_k = 3 * v_k` (`two_mul_edges_eq_three_mul_vertices`).

## Main declarations

- `exists_edge_of_vertex_triple`, `sphericalVoronoiGraph_degree_eq_three`,
  `two_mul_edges_eq_three_mul_vertices`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Incident Edges and Trivalence -/

section Trivalence

/-- Given a triple-equidistant spherical Voronoi vertex `p` with tying set `T`, each `t ∈ T`
produces an incident edge pair `(S_t, T.erase t)` containing `p` in its closed edge trace. -/
theorem exists_edge_of_vertex_triple {k : ℕ}
    {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp_sp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hT : T ∈ A.powersetCard 3) {c : ℝ}
    (hcT : ∀ t ∈ T, inner ℝ p (siteLiftVec t) = c)
    (hneT : ∀ y ∈ A \ T, inner ℝ p (siteLiftVec y) ≠ c)
    (isOld : Bool)
    (hcard_S₀ : let S₀ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c
      S₀.card = if isOld then k - 2 else k - 1)
    (hk_old : isOld = true → 2 ≤ k)
    {t : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ T) :
    let S₀ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c
    let S_t := if isOld then insert t S₀ else S₀
    (S_t, T.erase t) ∈ sphericalVoronoiEdgePairs k A ∧
      p ∈ closedEdgeSet A S_t (T.erase t) := by
  classical
  intro S₀ S_t
  have hTA : T ⊆ A := (Finset.mem_powersetCard.1 hT).1
  have hT_card : T.card = 3 := (Finset.mem_powersetCard.1 hT).2
  have htA : t ∈ A := hTA ht
  have ht_not_S₀ : t ∉ S₀ := fun h ↦ by
    have := (Finset.mem_filter.1 h).2; linarith [hcT t ht]
  have hS₀_sub : S₀ ⊆ A := Finset.filter_subset _ _
  have hS_t_pow : S_t ∈ A.powersetCard (k - 1) := by
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · dsimp [S_t]; split_ifs
      · exact Finset.insert_subset_iff.2 ⟨htA, hS₀_sub⟩
      · exact hS₀_sub
    · dsimp [S_t]; split_ifs with h
      · rw [Finset.card_insert_of_notMem ht_not_S₀, hcard_S₀, ite_eq_left h]
        have := hk_old h; omega
      · rw [hcard_S₀, ite_eq_right h]
  have hP_pow : T.erase t ∈ (A \ S_t).powersetCard 2 := by
    refine Finset.mem_powersetCard.2 ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem ht, hT_card]⟩
    have hxT := Finset.erase_subset t T hx
    have hx_ne : x ≠ t := (Finset.mem_erase.1 hx).1
    refine Finset.mem_sdiff.2 ⟨hTA hxT, fun hxS ↦ ?_⟩
    have hxS₀ : x ∈ S₀ := by
      dsimp [S_t] at hxS; split_ifs at hxS
      · exact (Finset.mem_insert.1 hxS).resolve_left hx_ne
      · exact hxS
    linarith [(Finset.mem_filter.1 hxS₀).2, hcT x hxT]
  have hp_cl : p ∈ closedEdgeSet A S_t (T.erase t) := by
    refine mem_closedEdgeSet_iff.2 ⟨hp_sp, c, fun s hs ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · dsimp [S_t] at hs; split_ifs at hs
      · rcases Finset.mem_insert.1 hs with hst | hs₀
        · rw [hst]; exact (hcT t ht).le
        · exact (Finset.mem_filter.1 hs₀).2.le
      · exact (Finset.mem_filter.1 hs).2.le
    · exact hcT x (Finset.erase_subset t T hx)
    · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
      by_cases hyT : y ∈ T
      · exact (hcT y hyT).ge
      · have hy_not : ¬ inner ℝ p (siteLiftVec y) < c := fun hlt ↦ hy.2.1 <| by
          have hyS₀ : y ∈ S₀ := Finset.mem_filter.2 ⟨hy.1, hlt⟩
          dsimp [S_t]; split_ifs
          · exact Finset.mem_insert_of_mem hyS₀
          · exact hyS₀
        exact not_lt.1 hy_not
  refine ⟨mem_sphericalVoronoiEdgePairs_iff.2 ⟨hS_t_pow, hP_pow, ?_⟩, hp_cl⟩
  dsimp only
  obtain ⟨a, b, hab, hP_eq⟩ :=
    Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hP_pow).2
  have ha_er : a ∈ T.erase t := hP_eq ▸ Finset.mem_insert_self a {b}
  have hb_er : b ∈ T.erase t := hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hat : a ≠ t := (Finset.mem_erase.1 ha_er).1
  have hbt : b ≠ t := (Finset.mem_erase.1 hb_er).1
  have haT : a ∈ T := Finset.erase_subset t T ha_er
  have hbT : b ∈ T := Finset.erase_subset t T hb_er
  let u := siteLiftVec b - siteLiftVec a
  let z := siteLiftVec t - siteLiftVec a
  have hli := linearIndependent_siteLiftVec_sub hab hbt hat
  have hu_ne : u ≠ 0 := sub_ne_zero.2 (siteLiftVec_injective.ne hab.symm)
  have huu : 0 < inner ℝ u u := real_inner_self_pos.2 hu_ne
  let w₀ := z - (inner ℝ u z / inner ℝ u u) • u
  have hw₀u : inner ℝ w₀ u = 0 := by
    dsimp [w₀]; rw [inner_sub_left, real_inner_smul_left, real_inner_comm z u,
      div_mul_cancel₀ _ huu.ne', sub_self]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hcoeff := (Fintype.linearIndependent_iff.1 hli)
      ![-(inner ℝ u z / inner ℝ u u), 1] (by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (-(inner ℝ u z / inner ℝ u u)) • u + (1 : ℝ) • z = w₀ := by
          dsimp [w₀]; module
        exact h1.trans h0) 1
    simp at hcoeff
  have hw₀z : 0 < inner ℝ w₀ z := by
    have h1 : inner ℝ w₀ w₀ = inner ℝ w₀ z := by
      nth_rw 2 [show w₀ = z - (inner ℝ u z / inner ℝ u u) • u from rfl]
      rw [inner_sub_right, real_inner_smul_right, hw₀u, mul_zero, sub_zero]
    rw [← h1]
    exact real_inner_self_pos.2 hw₀_ne
  let w := if isOld then -w₀ else w₀
  have hwu : inner ℝ w u = 0 := by
    dsimp [w]; split_ifs
    · rw [inner_neg_left, hw₀u, neg_zero]
    · exact hw₀u
  have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_sp
  let G₁ := S₀
  let G₂ := A \ (S₀ ∪ T)
  let ε₁ : ℝ := 1 / (2 * (‖w‖ + 1))
  let ε₂ : ℝ := if h : G₁.Nonempty then G₁.inf' h fun y ↦
    (c - inner ℝ p (siteLiftVec y)) / (|inner ℝ w (siteLiftVec y - siteLiftVec a)| + 1) else 1
  let ε₃ : ℝ := if h : G₂.Nonempty then G₂.inf' h fun y ↦
    (inner ℝ p (siteLiftVec y) - c) / (|inner ℝ w (siteLiftVec y - siteLiftVec a)| + 1) else 1
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by
    dsimp [ε₂]; split_ifs with h
    · refine (Finset.lt_inf'_iff h).2 fun y hy ↦ div_pos ?_ (by positivity)
      linarith [(Finset.mem_filter.1 hy).2]
    · exact one_pos
  have hε₃ : 0 < ε₃ := by
    dsimp [ε₃]; split_ifs with h
    · refine (Finset.lt_inf'_iff h).2 fun y hy ↦ div_pos ?_ (by positivity)
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
      have hne_y := hneT y (Finset.mem_sdiff.2 ⟨hy.1, hy.2.2⟩)
      have hnot_lt : ¬ inner ℝ p (siteLiftVec y) < c := fun hlt ↦
        hy.2.1 (Finset.mem_filter.2 ⟨hy.1, hlt⟩)
      exact sub_pos.2 (lt_of_le_of_ne (not_lt.1 hnot_lt) hne_y.symm)
    · exact one_pos
  let ε := min ε₁ (min ε₂ ε₃) / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₁ (lt_min hε₂ hε₃))
  have hε_lt₁ : ε < ε₁ := (half_lt_self (lt_min hε₁ (lt_min hε₂ hε₃))).trans_le (min_le_left _ _)
  have hε_lt₂ : ε < ε₂ := (half_lt_self (lt_min hε₁ (lt_min hε₂ hε₃))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt₃ : ε < ε₃ := (half_lt_self (lt_min hε₁ (lt_min hε₂ hε₃))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let q := p + ε • w
  have hq_norm_pos : 0 < ‖q‖ := by
    have htri : ‖p‖ ≤ ‖q‖ + ‖-(ε • w)‖ := by simpa [q] using norm_add_le q (-(ε • w))
    have hmul : ε * ‖w‖ < 1 / 2 := by
      have h1 : ε * ‖w‖ < ε₁ * (‖w‖ + 1) := by nlinarith [norm_nonneg w]
      have h2 : ε₁ * (‖w‖ + 1) = 1 / 2 := by dsimp [ε₁]; field_simp
      linarith
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le, hp_norm] at htri
    linarith
  let r := ‖q‖⁻¹ • q
  have hr_sp : r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hq_norm_pos, inv_mul_cancel₀ hq_norm_pos.ne']
  have hr_ab : inner ℝ r (siteLiftVec b) = inner ℝ r (siteLiftVec a) := by
    rw [← sub_eq_zero, ← inner_sub_right]
    dsimp [r, q]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have hpu : inner ℝ p u = 0 := by
      dsimp [u]; rw [inner_sub_right, hcT b hbT, hcT a haT, sub_self]
    change ‖q‖⁻¹ * (inner ℝ p u + ε * inner ℝ w u) = 0
    rw [hpu, hwu, mul_zero, add_zero, mul_zero]
  have hS₀_lt : ∀ y ∈ S₀, inner ℝ r (siteLiftVec y) < inner ℝ r (siteLiftVec a) := by
    intro y hy
    simp only [r, real_inner_smul_left]
    rw [mul_lt_mul_iff_right₀ (inv_pos.2 hq_norm_pos), ← sub_neg]
    dsimp [q]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hle : ε < (c - inner ℝ p (siteLiftVec y)) /
        (|inner ℝ w (siteLiftVec y - siteLiftVec a)| + 1) := by
      refine hε_lt₂.trans_le ?_
      dsimp [ε₂]; rw [dite_eq_left ⟨y, hy⟩]; exact Finset.inf'_le _ hy
    rw [lt_div_iff₀ (by positivity)] at hle
    have habs : inner ℝ w (siteLiftVec y) - inner ℝ w (siteLiftVec a) ≤
        |inner ℝ w (siteLiftVec y - siteLiftVec a)| := by
      rw [← inner_sub_right]; exact le_abs_self _
    have hmul : ε * (inner ℝ w (siteLiftVec y) - inner ℝ w (siteLiftVec a)) ≤
        ε * |inner ℝ w (siteLiftVec y - siteLiftVec a)| :=
      mul_le_mul_of_nonneg_left habs hε_pos.le
    rw [hcT a haT]
    linarith
  have hG₂_gt : ∀ y ∈ G₂, inner ℝ r (siteLiftVec a) < inner ℝ r (siteLiftVec y) := by
    intro y hy
    simp only [r, real_inner_smul_left]
    rw [mul_lt_mul_iff_right₀ (inv_pos.2 hq_norm_pos), ← sub_neg]
    dsimp [q]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hle : ε < (inner ℝ p (siteLiftVec y) - c) /
        (|inner ℝ w (siteLiftVec y - siteLiftVec a)| + 1) := by
      refine hε_lt₃.trans_le ?_
      dsimp [ε₃]; rw [dite_eq_left ⟨y, hy⟩]; exact Finset.inf'_le _ hy
    rw [lt_div_iff₀ (by positivity)] at hle
    have habs : -(inner ℝ w (siteLiftVec y) - inner ℝ w (siteLiftVec a)) ≤
        |inner ℝ w (siteLiftVec y - siteLiftVec a)| := by
      rw [← inner_sub_right]; exact neg_le_abs _
    have hmul : -(ε * (inner ℝ w (siteLiftVec y) - inner ℝ w (siteLiftVec a))) ≤
        ε * |inner ℝ w (siteLiftVec y - siteLiftVec a)| := by
      have := mul_le_mul_of_nonneg_left habs hε_pos.le; linarith
    rw [hcT a haT]
    linarith
  have hpz : inner ℝ p z = 0 := by
    dsimp [z]; rw [inner_sub_right, hcT t ht, hcT a haT, sub_self]
  refine ⟨r, mem_openEdgeSet_iff.2 ⟨hr_sp, inner ℝ r (siteLiftVec a), fun s hs ↦ ?_,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · dsimp [S_t] at hs; split_ifs at hs with hold
    · rcases Finset.mem_insert.1 hs with rfl | hs₀
      · rw [← sub_neg, ← inner_sub_right]
        dsimp [r, q]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
        change ‖q‖⁻¹ * (inner ℝ p z + ε * inner ℝ w z) < 0
        rw [hpz, zero_add]
        have hwz : inner ℝ w z < 0 := by
          dsimp [w]; rw [ite_eq_left hold, inner_neg_left]; linarith
        exact mul_neg_of_pos_of_neg (inv_pos.2 hq_norm_pos) (mul_neg_of_pos_of_neg hε_pos hwz)
      · exact hS₀_lt s hs₀
    · exact hS₀_lt s hs
  · rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hr_ab
  · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
    by_cases hyT : y ∈ T
    · have hy_eq : y = t := by
        by_contra hne_t
        exact hy.2.2 (Finset.mem_erase.2 ⟨hne_t, hyT⟩)
      have hyt_not : t ∉ S_t := hy_eq ▸ hy.2.1
      have hold : isOld = false := by
        cases h : isOld
        · rfl
        · exfalso; exact hyt_not
            (by dsimp [S_t]; rw [ite_eq_left h]; exact Finset.mem_insert_self t S₀)
      rw [hy_eq, ← sub_pos, ← inner_sub_right]
      dsimp [r, q]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
      change 0 < ‖q‖⁻¹ * (inner ℝ p z + ε * inner ℝ w z)
      rw [hpz, zero_add]
      have hwz : 0 < inner ℝ w z := by
        dsimp [w]; rw [hold]; exact hw₀z
      exact mul_pos (inv_pos.2 hq_norm_pos) (mul_pos hε_pos hwz)
    · have hyS₀ : y ∉ S₀ := fun h ↦ hy.2.1 (by
        dsimp [S_t]; split_ifs
        · exact Finset.mem_insert_of_mem h
        · exact h)
      exact hG₂_gt y (Finset.mem_sdiff.2
        ⟨hy.1, fun hmem ↦ (Finset.mem_union.1 hmem).elim hyS₀ hyT⟩)

private lemma incident_edge_mem_triple {k : ℕ}
    {A T : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)}
    (hT : T ∈ A.powersetCard 3) {c : ℝ}
    (hcT : ∀ t ∈ T, inner ℝ p (siteLiftVec t) = c)
    (hneT : ∀ y ∈ A \ T, inner ℝ p (siteLiftVec y) ≠ c)
    (isOld : Bool)
    (hcard_S₀ : let S₀ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c
      S₀.card = if isOld then k - 2 else k - 1)
    (hk_old : isOld = true → 2 ≤ k)
    {S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A) (hp : p ∈ closedEdgeSet A S P) :
    let S₀ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c
    ∃ t ∈ T, (S, P) = (if isOld then insert t S₀ else S₀, T.erase t) := by
  classical
  intro S₀
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he with ⟨hS, hP, -⟩
  rcases mem_closedEdgeSet_iff.1 hp with ⟨_, ce, hs_le, hx_eq, hy_ge⟩
  have hS_sub : S ⊆ A := (Finset.mem_powersetCard.1 hS).1
  have hS_card : S.card = k - 1 := (Finset.mem_powersetCard.1 hS).2
  have hP_sub : P ⊆ A \ S := (Finset.mem_powersetCard.1 hP).1
  have hP_card : P.card = 2 := (Finset.mem_powersetCard.1 hP).2
  have hT_sub : T ⊆ A := (Finset.mem_powersetCard.1 hT).1
  have hT_card : T.card = 3 := (Finset.mem_powersetCard.1 hT).2
  have hce_eq : ce = c := by
    rcases lt_trichotomy ce c with hlt | rfl | hgt
    · have hsub : S ∪ P ⊆ S₀ := by
        intro x hx
        have hxA : x ∈ A := by
          rcases Finset.mem_union.1 hx with h | h
          · exact hS_sub h
          · exact Finset.sdiff_subset (hP_sub h)
        refine Finset.mem_filter.2 ⟨hxA, ?_⟩
        rcases Finset.mem_union.1 hx with h | h
        · exact (hs_le x h).trans_lt hlt
        · rw [hx_eq x h]; exact hlt
      have hdisj : Disjoint S P := Finset.disjoint_sdiff.mono_right hP_sub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hS_card, hP_card, hcard_S₀] at hle
      split_ifs at hle <;> omega
    · rfl
    · have hsub : S₀ ∪ T ⊆ S := by
        intro x hx
        have hxA : x ∈ A := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (Finset.mem_filter.1 h).1
          · exact hT_sub h
        have hlt_x : inner ℝ p (siteLiftVec x) < ce := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (Finset.mem_filter.1 h).2.trans hgt
          · rw [hcT x h]; exact hgt
        by_contra hxS
        by_cases hxP : x ∈ P
        · linarith [hx_eq x hxP]
        · linarith [hy_ge x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩)]
      have hdisj : Disjoint S₀ T := Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
        linarith [(Finset.mem_filter.1 hx₁).2, hcT x hx₂]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hT_card, hS_card, hcard_S₀] at hle
      split_ifs at hle with h
      · have := hk_old h; omega
      · omega
  subst hce_eq
  have hP_sub_T : P ⊆ T := fun x hx ↦ by
    by_contra hxT
    exact hneT x (Finset.mem_sdiff.2 ⟨Finset.sdiff_subset (hP_sub hx), hxT⟩) (hx_eq x hx)
  have hdiff_card : (T \ P).card = 1 := by
    rw [Finset.card_sdiff_of_subset hP_sub_T, hT_card, hP_card]
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.1 hdiff_card
  have htT : t ∈ T := (Finset.mem_sdiff.1 (ht_eq ▸ Finset.mem_singleton_self t)).1
  have htP : t ∉ P := (Finset.mem_sdiff.1 (ht_eq ▸ Finset.mem_singleton_self t)).2
  have hP_eq : P = T.erase t := by
    ext x
    simp only [Finset.mem_erase]
    constructor
    · intro hx; exact ⟨fun h ↦ htP (h ▸ hx), hP_sub_T hx⟩
    · rintro ⟨hx_ne, hxT⟩
      by_contra hxP
      have hx_mem : x ∈ ({t} : Finset _) := ht_eq ▸ Finset.mem_sdiff.2 ⟨hxT, hxP⟩
      exact hx_ne (Finset.mem_singleton.1 hx_mem)
  have hS₀_sub_S : S₀ ⊆ S := fun x hx ↦ by
    have hxA := (Finset.mem_filter.1 hx).1
    have hlt := (Finset.mem_filter.1 hx).2
    by_contra hxS
    by_cases hxP : x ∈ P
    · linarith [hx_eq x hxP]
    · linarith [hy_ge x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩)]
  have hS_sub_ins : S ⊆ insert t S₀ := fun x hx ↦ by
    have hxA := hS_sub hx
    have hx_le := hs_le x hx
    have hxP : x ∉ P := fun h ↦ (Finset.mem_sdiff.1 (hP_sub h)).2 hx
    rcases hx_le.lt_or_eq with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hxA, hlt⟩)
    · have hxT : x ∈ T := by
        by_contra hxT
        exact hneT x (Finset.mem_sdiff.2 ⟨hxA, hxT⟩) heq
      have hx_diff : x ∈ ({t} : Finset _) := ht_eq ▸ Finset.mem_sdiff.2 ⟨hxT, hxP⟩
      exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hx_diff))
  refine ⟨t, htT, Prod.ext ?_ hP_eq⟩
  dsimp only
  split_ifs with h
  · have ht_not_S₀ : t ∉ S₀ := fun hm ↦ by linarith [(Finset.mem_filter.1 hm).2, hcT t htT]
    have hcard_ins : (insert t S₀).card ≤ S.card := by
      rw [Finset.card_insert_of_notMem ht_not_S₀, hcard_S₀, ite_eq_left h, hS_card]
      have := hk_old h; omega
    exact Finset.eq_of_subset_of_card_le hS_sub_ins hcard_ins
  · refine (Finset.eq_of_subset_of_card_le hS₀_sub_S ?_).symm
    rw [hcard_S₀, ite_eq_right h, hS_card]

/-- Every vertex of `sphericalVoronoiGraph k A` has degree `3` under general position. -/
theorem sphericalVoronoiGraph_degree_eq_three {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    [DecidableRel (sphericalVoronoiGraph k A).Adj]
    (v : ↥(sphericalVoronoiVertices k A)) :
    (sphericalVoronoiGraph k A).degree v = 3 := by
  classical
  have hv_mem := v.2
  rw [mem_sphericalVoronoiVertices_iff] at hv_mem
  let isOld : Bool := decide (2 ≤ k ∧ v.1 ∈ sphericalVoronoiVertexSet (k - 2) A)
  have hk_old : isOld = true → 2 ≤ k := fun h ↦ (decide_eq_true_iff.1 h).1
  have hv_vert : v.1 ∈ sphericalVoronoiVertexSet (if isOld then k - 2 else k - 1) A := by
    by_cases h : 2 ≤ k ∧ v.1 ∈ sphericalVoronoiVertexSet (k - 2) A
    · have : isOld = true := decide_eq_true h
      rw [this, ite_eq_left rfl]; exact h.2
    · have : isOld = false := decide_eq_false h
      rw [this, ite_eq_right Bool.false_ne_true]
      exact hv_mem.resolve_left h
  rcases mem_sphericalVoronoiVertexSet_iff.1 hv_vert with
    ⟨hp_sp, T, hT, c, hcT, hcard_S₀, hneT⟩
  let S₀ := A.filter fun b ↦ inner ℝ v.1 (siteLiftVec b) < c
  have hcard' : S₀.card = if isOld then k - 2 else k - 1 := by
    dsimp [S₀]; rw [hcard_S₀]
  let S_of : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ if isOld then insert t S₀ else S₀
  have hother : ∀ t ∈ T, ∃ w : ↥(sphericalVoronoiVertices k A),
      (sphericalVoronoiGraph k A).Adj v w ∧
        v.1 ∈ closedEdgeSet A (S_of t) (T.erase t) ∧
        w.1 ∈ closedEdgeSet A (S_of t) (T.erase t) := by
    intro t ht
    obtain ⟨he, hv_cl⟩ := exists_edge_of_vertex_triple hp_sp hT hcT hneT isOld
      hcard' hk_old ht
    obtain ⟨v₁, v₂, γ, hv₁₂, hv₁, hv₂, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp he
    have hv_end := endpoints_mem_of_closedEdgeSet he hγ hrange hioo hv_cl
    rcases hv_end with h1 | h2
    · refine ⟨⟨v₂, hv₂⟩, sphericalVoronoiGraph_adj_iff.2
        ⟨fun heq ↦ hv₁₂ (h1.symm.trans (congrArg Subtype.val heq)),
          S_of t, T.erase t, he, hv_cl, hrange ▸ γ.target_mem_range⟩,
        hv_cl, hrange ▸ γ.target_mem_range⟩
    · refine ⟨⟨v₁, hv₁⟩, sphericalVoronoiGraph_adj_iff.2
        ⟨fun heq ↦ hv₁₂ ((congrArg Subtype.val heq).symm.trans h2),
          S_of t, T.erase t, he, hv_cl, hrange ▸ γ.source_mem_range⟩,
        hv_cl, hrange ▸ γ.source_mem_range⟩
  let nbr : EuclideanSpace ℝ (Fin 2) → ↥(sphericalVoronoiVertices k A) := fun t ↦
    if ht : t ∈ T then Classical.choose (hother t ht) else v
  have hnbr_img : T.image nbr = (sphericalVoronoiGraph k A).neighborFinset v := by
    ext w
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp [nbr]; rw [dite_eq_left ht]
      exact (Classical.choose_spec (hother t ht)).1
    · intro hadj
      rw [sphericalVoronoiGraph_adj_iff] at hadj
      obtain ⟨hvw_ne, S, P, he, hv_cl, hw_cl⟩ := hadj
      obtain ⟨t, ht, hsp⟩ := incident_edge_mem_triple hT hcT hneT isOld
        hcard' hk_old he hv_cl
      refine ⟨t, ht, ?_⟩
      dsimp [nbr]; rw [dite_eq_left ht]
      have hspec := Classical.choose_spec (hother t ht)
      set w' := Classical.choose (hother t ht)
      have he_t := (exists_edge_of_vertex_triple hp_sp hT hcT hneT isOld
        hcard' hk_old ht).1
      obtain ⟨v₁, v₂, γ, hv₁₂, _, _, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp he_t
      have hv_end := endpoints_mem_of_closedEdgeSet he_t hγ hrange hioo hspec.2.1
      have hw'_end := endpoints_mem_of_closedEdgeSet he_t hγ hrange hioo hspec.2.2
      have hw_cl' : w.1 ∈ closedEdgeSet A (S_of t) (T.erase t) := by
        dsimp [S_of]
        rw [← (Prod.mk.inj hsp).1, ← (Prod.mk.inj hsp).2]
        exact hw_cl
      have hw_end := endpoints_mem_of_closedEdgeSet he_t hγ hrange hioo hw_cl'
      rcases hv_end with hv1 | hv2 <;> rcases hw'_end with hw1' | hw2' <;>
        rcases hw_end with hw1 | hw2
      · exact False.elim (hspec.1.ne (Subtype.ext (hv1.trans hw1'.symm)))
      · exact False.elim (hspec.1.ne (Subtype.ext (hv1.trans hw1'.symm)))
      · exact False.elim (hvw_ne (Subtype.ext (hv1.trans hw1.symm)))
      · exact Subtype.ext (hw2'.trans hw2.symm)
      · exact Subtype.ext (hw1'.trans hw1.symm)
      · exact False.elim (hvw_ne (Subtype.ext (hv2.trans hw2.symm)))
      · exact False.elim (hspec.1.ne (Subtype.ext (hv2.trans hw2'.symm)))
      · exact False.elim (hspec.1.ne (Subtype.ext (hv2.trans hw2'.symm)))
  have hnbr_inj : Set.InjOn nbr (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hspec₁ := Classical.choose_spec (hother t₁ (Finset.mem_coe.1 ht₁))
    have hspec₂ := Classical.choose_spec (hother t₂ (Finset.mem_coe.1 ht₂))
    have hheq : Classical.choose (hother t₁ (Finset.mem_coe.1 ht₁)) =
        Classical.choose (hother t₂ (Finset.mem_coe.1 ht₂)) := by
      dsimp only [nbr] at heq
      rwa [dite_eq_left (Finset.mem_coe.1 ht₁), dite_eq_left (Finset.mem_coe.1 ht₂)] at heq
    have he₁ := (exists_edge_of_vertex_triple hp_sp hT hcT hneT isOld
      hcard' hk_old (Finset.mem_coe.1 ht₁)).1
    have he₂ := (exists_edge_of_vertex_triple hp_sp hT hcT hneT isOld
      hcard' hk_old (Finset.mem_coe.1 ht₂)).1
    have hsp_eq := eq_of_two_mem_closedEdgeSet hA hgp he₁ he₂
      hspec₁.2.1 hspec₁.2.2 hspec₂.2.1 (hheq ▸ hspec₂.2.2)
      (Subtype.val_injective.ne hspec₁.1.ne)
    have her_eq : T.erase t₁ = T.erase t₂ := congrArg Prod.snd hsp_eq
    by_contra hne
    have hm : t₁ ∈ T.erase t₂ := Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 ht₁⟩
    rw [← her_eq] at hm
    exact (Finset.mem_erase.1 hm).1 rfl
  rw [← (sphericalVoronoiGraph k A).card_neighborFinset_eq_degree, ← hnbr_img,
    Finset.card_image_of_injOn hnbr_inj, (Finset.mem_powersetCard.1 hT).2]

/-- Double-counting edge-vertex incidence for the 3-regular 1-skeleton:
`2 * e_k = 3 * v_k`. -/
theorem two_mul_edges_eq_three_mul_vertices {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    2 * (sphericalVoronoiEdgePairs k A).card = 3 * (sphericalVoronoiVertices k A).card := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (sphericalVoronoiGraph k A)
  have hdeg : ∀ v : ↥(sphericalVoronoiVertices k A),
      (sphericalVoronoiGraph k A).degree v = 3 :=
    fun v ↦ sphericalVoronoiGraph_degree_eq_three hA hgp v
  simp_rw [hdeg] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    ← Set.ncard_coe_finset ((sphericalVoronoiGraph k A).edgeFinset), SimpleGraph.coe_edgeFinset,
    ncard_edgeSet_sphericalVoronoiGraph hA hgp] at hsum
  omega

end Trivalence

end Papers.arxiv_2204_01077

end
