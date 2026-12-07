module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14721.PolyhedralScaling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Thin Nearly-Flat Tetrahedron Realization and Unfolding Overlap (`Section 4`, Case 3)

Constructs an explicit thin, nearly-flat tetrahedral realization `thinTetRealization` for any
$4$-vertex combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D` (`Nat.card M.Vert = 4`)
adapted to any $\texttt{Z}$-path starting at corner dart `d₀ : D`, and proves that it satisfies
all four $\texttt{Z}$-cut unfolding overlap conditions of Section 3 (`arXiv:2212.14721v2`, Section 4
Case 3, lines 458–460 and Figure 11) under standard Lean axioms:

1. **`zPathVertEquiv`**: uses `zPath_verts_nodup M d₀` and `Nat.card M.Vert = 4` to build the
   explicit bijection `M.Vert ≃ Fin 4` mapping `zVert1 M d₀ ↦ 0`, `zVert2 M d₀ ↦ 1`,
   `zVert3 M d₀ ↦ 2`, `zVert4 M d₀ ↦ 3`.
2. **`thinTetRealization`**: transports the regular tetrahedron `PolyhedralRealization M` along an
   explicit dual pair of invertible linear maps via `PolyhedralRealization.mapLinear` to place the
   four vertices at $(-1/2, 1/2000, 1/10000)$, $(1/2, 1/2000, -1/10000)$, $(-1, -1/2000, 0)$, and
   $(1, -1/2000, 0)$.
3. **Overlap Conditions & Existence (`exists_overlapping_realization_of_card_four`)**: verifies
   `cornerAngle (zCornerDart M d₀) ≤ π / 3`, `‖v a₁ - v a₂‖ ≤ ‖v a₃ - v a₂‖`, and
   `0 < vertexCurvature aᵢ < π / 9` for $i \in \{1, 2\}$, yielding `HasFaceOverlap R ι` along any
   $\texttt{Z}$-cut tree unfolding.

## Main declarations

* `Papers.arxiv_2212_14721.zPathVertEquiv`
* `Papers.arxiv_2212_14721.thinTetRealization`
* `Papers.arxiv_2212_14721.thinTetRealization_cornerAngle_le`
* `Papers.arxiv_2212_14721.thinTetRealization_edge_dist_le`
* `Papers.arxiv_2212_14721.thinTetRealization_vertexCurvature_zVert1_lt`
* `Papers.arxiv_2212_14721.thinTetRealization_vertexCurvature_zVert2_lt`
* `Papers.arxiv_2212_14721.exists_overlapping_realization_of_card_four`
* `Papers.arxiv_2212_14721.thinTetRealization_hasFaceOverlap`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 4 Case 3
(lines 458–460) and Figure 11 (`\figlab{TetraOverlap}`, `Figures/TetraOverlap_ab`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm

section TetrahedronOverlap

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Combinatorics of 4-Vertex Maps and Regular Tetrahedron Realization -/

private theorem card_fiber_sum {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    (g : D → α) :
    ∑ a : α, (Finset.univ.filter fun d : D ↦ g d = a).card = Fintype.card D := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext d; simp
  · intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    rintro d ⟨_, rfl⟩ ⟨_, hEq⟩; exact hne hEq

private theorem card_filter_vertOf {D : Type} [Fintype D] (M : PolyhedralMap D)
    [DecidableEq M.Vert] (x : M.Vert) :
    (Finset.univ.filter fun d : D ↦ M.vertOf d = x).card = M.degree x := by
  rw [M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp

private theorem card_filter_faceOf {D : Type} [Fintype D] (M : PolyhedralMap D)
    [DecidableEq M.Face] (y : M.Face) :
    (Finset.univ.filter fun d : D ↦ M.faceOf d = y).card = M.faceSize y := by
  rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp

private theorem degree_eq_three_of_card_four {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (x : M.Vert) : M.degree x = 3 := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have hV4 : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
  have hge := M.three_le_degree x
  let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = x
  let f : D → M.Vert := fun d ↦ M.vertOf (M.inv d)
  have hinj : Set.InjOn f S := fun d₁ hd₁ d₂ hd₂ hEq ↦
    M.no_parallel d₁ d₂
      (M.vertOf_eq_iff.mp
        ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm))
      (M.vertOf_eq_iff.mp hEq)
  have hsub : S.image f ⊆ Finset.univ.erase x := fun u hu ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rw [← (Finset.mem_filter.mp hd).2]
    exact M.vertOf_inv_ne d
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, card_filter_vertOf M x,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV4] at hle
  omega

private theorem exists_vert_not_incident_face {D : Type} [Fintype D] (M : PolyhedralMap D)
    (y : M.Face) : ∃ x : M.Vert, ¬ M.Incident x y := by
  classical
  obtain ⟨d, hdy⟩ := Quotient.exists_rep y
  let y' : M.Face := M.faceOf (M.inv d)
  have hyy' : y ≠ y' := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp (hdy.trans h))
  let S : Finset D := Finset.univ.filter fun e : D ↦ M.faceOf e = y'
  have hS3 : 3 ≤ S.card := by
    have := M.three_le_faceSize y'
    rwa [← card_filter_faceOf M y'] at this
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hf1 : M.faceOf e₁ = y' := (Finset.mem_filter.mp he₁).2
  have hf2 : M.faceOf e₂ = y' := (Finset.mem_filter.mp he₂).2
  have hf3 : M.faceOf e₃ = y' := (Finset.mem_filter.mp he₃).2
  by_contra hall
  push Not at hall
  rcases M.common_verts_subsingleton_or_pair hyy' (hall (M.vertOf e₁)) ⟨e₁, rfl, hf1⟩
      (hall (M.vertOf e₂)) ⟨e₂, rfl, hf2⟩ (hall (M.vertOf e₃)) ⟨e₃, rfl, hf3⟩ with
      h | h | h
  · exact h12 (M.same_vert_same_face_eq h (hf1.trans hf2.symm))
  · exact h13 (M.same_vert_same_face_eq h (hf1.trans hf3.symm))
  · exact h23 (M.same_vert_same_face_eq h (hf2.trans hf3.symm))

/-- Explicit vertex bijection `M.Vert ≃ Fin 4` sending the four $\texttt{Z}$-path vertices
`zVert1 M d₀`, `zVert2 M d₀`, `zVert3 M d₀`, and `zVert4 M d₀` to `0`, `1`, `2`, and `3`. -/
noncomputable def zPathVertEquiv {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) : M.Vert ≃ Fin 4 := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have hV4 : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
  let a : Fin 4 → M.Vert := ![zVert1 M d₀, zVert2 M d₀, zVert3 M d₀, zVert4 M d₀]
  let L : List M.Vert := [zVert1 M d₀, zVert2 M d₀, zVert3 M d₀, zVert4 M d₀]
  have hL : L.Nodup := zPath_verts_nodup M d₀
  have ha_get : ∀ i : Fin 4, a i = L.get ⟨i.1, by simp [L]⟩ := fun i ↦ by
    fin_cases i <;> rfl
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    have hEq := (List.nodup_iff_injective_get.mp hL) (by simpa [ha_get] using hij)
    exact Fin.ext (Fin.mk.inj hEq)
  have ha_bij : Function.Bijective a :=
    (Fintype.bijective_iff_injective_and_card a).mpr ⟨ha_inj, by simp [hV4]⟩
  exact (Equiv.ofBijective a ha_bij).symm

@[simp]
theorem zPathVertEquiv_zVert1 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    zPathVertEquiv M h4 d₀ (zVert1 M d₀) = 0 :=
  Equiv.ofBijective_symm_apply_apply _ _ (0 : Fin 4)

@[simp]
theorem zPathVertEquiv_zVert2 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    zPathVertEquiv M h4 d₀ (zVert2 M d₀) = 1 :=
  Equiv.ofBijective_symm_apply_apply _ _ (1 : Fin 4)

@[simp]
theorem zPathVertEquiv_zVert3 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    zPathVertEquiv M h4 d₀ (zVert3 M d₀) = 2 :=
  Equiv.ofBijective_symm_apply_apply _ _ (2 : Fin 4)

@[simp]
theorem zPathVertEquiv_zVert4 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    zPathVertEquiv M h4 d₀ (zVert4 M d₀) = 3 :=
  Equiv.ofBijective_symm_apply_apply _ _ (3 : Fin 4)

private def tetVert (i : Fin 4) : E3 :=
  match i with
  | ⟨0, _⟩ => mkE3 1 1 1
  | ⟨1, _⟩ => mkE3 1 (-1) (-1)
  | ⟨2, _⟩ => mkE3 (-1) 1 (-1)
  | ⟨3, _⟩ => mkE3 (-1) (-1) 1

private theorem inner_tetVert_neg (i j : Fin 4) :
    ⟪tetVert i, -tetVert j⟫ = if i = j then -3 else 1 := by
  rw [inner_neg_right]
  fin_cases i <;> fin_cases j <;> simp [tetVert] <;> norm_num

private theorem convexHull_tetVert :
    convexHull ℝ (Set.range tetVert) = {p : E3 | ∀ j : Fin 4, ⟪p, -tetVert j⟫ ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩ j
      rw [inner_tetVert_neg]; split_ifs <;> norm_num
    · intro p hp q hq a b ha hb hab j
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [hp j, hq j]
  · intro p hp
    have h0 : -(p.ofLp 0 + p.ofLp 1 + p.ofLp 2) ≤ 1 := by
      have h := hp 0; rw [inner_neg_right, inner_eq_three] at h
      simpa [tetVert] using h
    have h1 : -(p.ofLp 0 - p.ofLp 1 - p.ofLp 2) ≤ 1 := by
      have h := hp 1; rw [inner_neg_right, inner_eq_three] at h
      simp only [tetVert, mkE3_zero, mkE3_one, mkE3_two] at h; linarith
    have h2 : -(-p.ofLp 0 + p.ofLp 1 - p.ofLp 2) ≤ 1 := by
      have h := hp 2; rw [inner_neg_right, inner_eq_three] at h
      simp only [tetVert, mkE3_zero, mkE3_one, mkE3_two] at h; linarith
    have h3 : -(-p.ofLp 0 - p.ofLp 1 + p.ofLp 2) ≤ 1 := by
      have h := hp 3; rw [inner_neg_right, inner_eq_three] at h
      simp only [tetVert, mkE3_zero, mkE3_one, mkE3_two] at h; linarith
    let w : Fin 4 → ℝ := ![
      (1 + p.ofLp 0 + p.ofLp 1 + p.ofLp 2) / 4,
      (1 + p.ofLp 0 - p.ofLp 1 - p.ofLp 2) / 4,
      (1 - p.ofLp 0 + p.ofLp 1 - p.ofLp 2) / 4,
      (1 - p.ofLp 0 - p.ofLp 1 + p.ofLp 2) / 4]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> linarith
    have hw1 : ∑ i : Fin 4, w i = 1 := by
      simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcomb : (Finset.univ : Finset (Fin 4)).centerMass w tetVert = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k; fin_cases k <;> simp [Fin.sum_univ_four, w, tetVert] <;> ring
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw0 (by rw [hw1]; exact zero_lt_one)
      (fun i _ ↦ ⟨i, rfl⟩)

private theorem convexHull_neg_tetVert :
    convexHull ℝ (Set.range (fun j : Fin 4 ↦ -tetVert j)) =
      {q : E3 | ∀ i : Fin 4, ⟪tetVert i, q⟫ ≤ 1} := by
  let negMap : E3 →ₗ[ℝ] E3 := -LinearMap.id
  have hrange : Set.range (fun j : Fin 4 ↦ -tetVert j) = negMap '' Set.range tetVert := by
    ext q
    simp only [Set.mem_range, Set.mem_image, negMap, LinearMap.neg_apply, LinearMap.id_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨tetVert j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hq⟩ ↦ ⟨j, hq⟩⟩
  rw [hrange, ← negMap.image_convexHull, convexHull_tetVert]
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq, negMap, LinearMap.neg_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩ i; simpa [real_inner_comm] using hp i
  · intro hq; refine ⟨-q, fun j ↦ ?_, neg_neg q⟩; rw [inner_neg_neg, real_inner_comm]; exact hq j

private theorem exists_regularTetRealization {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    ∃ R : PolyhedralRealization M,
      ∀ x : M.Vert, R.v x = tetVert (zPathVertEquiv M h4 d₀ x) := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  have hV4 : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
  have hdeg3 : ∀ x : M.Vert, M.degree x = 3 := degree_eq_three_of_card_four M h4
  have hface_card_le : ∀ y : M.Face,
      (Finset.univ.filter fun x : M.Vert ↦ M.Incident x y).card = M.faceSize y := fun y ↦ by
    let S : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = y
    have himg : S.image M.vertOf = Finset.univ.filter fun x : M.Vert ↦ M.Incident x y := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨d, hdy, hdx⟩ ↦ ⟨d, hdx, hdy⟩, fun ⟨d, hdx, hdy⟩ ↦ ⟨d, hdy, hdx⟩⟩
    have hinj : Set.InjOn M.vertOf S := fun d₁ hd₁ d₂ hd₂ hEq ↦
      M.same_vert_same_face_eq hEq
        ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm)
    rw [← himg, Finset.card_image_of_injOn hinj, card_filter_faceOf M y]
  have hf3 : ∀ y : M.Face, M.faceSize y = 3 := fun y ↦ by
    have hge := M.three_le_faceSize y
    obtain ⟨x₀, hx₀⟩ := exists_vert_not_incident_face M y
    have hsub : (Finset.univ.filter fun x : M.Vert ↦ M.Incident x y) ⊆
        Finset.univ.erase x₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hx₀ (hEq ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [hface_card_le y, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hV4]
      at hle
    omega
  have hF4 : Fintype.card M.Face = 4 := by
    have hVsum := card_fiber_sum M.vertOf
    have hFsum := card_fiber_sum M.faceOf
    simp only [card_filter_vertOf M, hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      at hVsum
    simp only [card_filter_faceOf M, hf3, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      at hFsum
    omega
  let opp : M.Face → M.Vert := fun y ↦ (exists_vert_not_incident_face M y).choose
  have hopp_not : ∀ y : M.Face, ¬ M.Incident (opp y) y :=
    fun y ↦ (exists_vert_not_incident_face M y).choose_spec
  have hinc_iff : ∀ (x : M.Vert) (y : M.Face), M.Incident x y ↔ x ≠ opp y := fun x y ↦ by
    constructor
    · intro hI hEq; exact hopp_not y (hEq ▸ hI)
    · intro hne
      let A := Finset.univ.filter fun z : M.Vert ↦ M.Incident z y
      have hsub : A ⊆ Finset.univ.erase (opp y) := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ hopp_not y (hEq ▸ (Finset.mem_filter.mp hz).2),
          Finset.mem_univ _⟩
      have hcardEq : A.card = (Finset.univ.erase (opp y)).card := by
        rw [hface_card_le y, hf3 y, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hV4]
      have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardEq.symm)
      have hxA : x ∈ A := hEq ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp hxA).2
  have hopp_inj : Function.Injective opp := by
    intro y₁ y₂ hEq
    by_contra hne
    have hcard3 : (Finset.univ.erase (opp y₁)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV4]
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (Finset.univ.erase (opp y₁)).card)
    have hu1 : M.Incident u y₁ := (hinc_iff u y₁).mpr (Finset.mem_erase.mp hu).1
    have hu2 : M.Incident u y₂ := (hinc_iff u y₂).mpr (hEq ▸ (Finset.mem_erase.mp hu).1)
    have hv1 : M.Incident v y₁ := (hinc_iff v y₁).mpr (Finset.mem_erase.mp hv).1
    have hv2 : M.Incident v y₂ := (hinc_iff v y₂).mpr (hEq ▸ (Finset.mem_erase.mp hv).1)
    have hw1 : M.Incident w y₁ := (hinc_iff w y₁).mpr (Finset.mem_erase.mp hw).1
    have hw2 : M.Incident w y₂ := (hinc_iff w y₂).mpr (hEq ▸ (Finset.mem_erase.mp hw).1)
    rcases M.common_verts_subsingleton_or_pair hne hu1 hu2 hv1 hv2 hw1 hw2 with h | h | h
    · exact huv h
    · exact huw h
    · exact hvw h
  have hopp_bij : Function.Bijective opp :=
    (Fintype.bijective_iff_injective_and_card opp).mpr ⟨hopp_inj, by omega⟩
  let eV : M.Vert ≃ Fin 4 := zPathVertEquiv M h4 d₀
  refine ⟨{
    v := fun x ↦ tetVert (eV x)
    f := fun y ↦ -tetVert (eV (opp y))
    incident_inner := fun x y hI ↦ by
      have hne : eV x ≠ eV (opp y) := fun h ↦ ((hinc_iff x y).mp hI) (eV.injective h)
      rw [inner_tetVert_neg]; simp [hne]
    not_incident_inner := fun x y hnI ↦ by
      have hx : x = opp y := by by_contra h; exact hnI ((hinc_iff x y).mpr h)
      rw [hx, inner_tetVert_neg]; simp; norm_num
    polytope_eq := by
      have hrangeV : Set.range (fun x : M.Vert ↦ tetVert (eV x)) = Set.range tetVert := by
        ext p; simp only [Set.mem_range]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨eV x, hx⟩, fun ⟨i, hi⟩ ↦ ⟨eV.symm i, by simpa using hi⟩⟩
      rw [hrangeV, convexHull_tetVert]
      ext p; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hp y ↦ hp (eV (opp y)), fun hp j ↦ ?_⟩
      obtain ⟨y, hy⟩ := hopp_bij.2 (eV.symm j)
      simpa [hy] using hp y
    dual_polytope_eq := by
      have hrangeF :
          Set.range (fun y : M.Face ↦ -tetVert (eV (opp y))) =
            Set.range (fun j : Fin 4 ↦ -tetVert j) := by
        ext q; simp only [Set.mem_range]
        refine ⟨fun ⟨y, hy⟩ ↦ ⟨eV (opp y), hy⟩, fun ⟨j, hj⟩ ↦ ?_⟩
        obtain ⟨y, hy⟩ := hopp_bij.2 (eV.symm j)
        exact ⟨y, by simpa [hy] using hj⟩
      rw [hrangeF, convexHull_neg_tetVert]
      ext q; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hq x ↦ hq (eV x), fun hq i ↦ by simpa using hq (eV.symm i)⟩ },
    fun _ ↦ rfl⟩

/-! ### 2. Explicit Invertible Linear Deformation to the Thin Nearly-Flat Tetrahedron -/

private noncomputable def thinTetL : E3 →ₗ[ℝ] E3 where
  toFun p :=
    mkE3 (-3 / 4 * p.ofLp 1 + 1 / 4 * p.ofLp 2) (p.ofLp 0 / 2000)
      ((p.ofLp 1 + p.ofLp 2) / 20000)
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def thinTetLInv : E3 →ₗ[ℝ] E3 where
  toFun q :=
    mkE3 (2000 * q.ofLp 1) (5000 * q.ofLp 2 - q.ofLp 0) (15000 * q.ofLp 2 + q.ofLp 0)
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def thinTetLDual : E3 →ₗ[ℝ] E3 where
  toFun q :=
    mkE3 (-q.ofLp 1 + q.ofLp 2) (2000 * q.ofLp 0) (5000 * q.ofLp 1 + 15000 * q.ofLp 2)
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def thinTetLDualInv : E3 →ₗ[ℝ] E3 where
  toFun q :=
    mkE3 (q.ofLp 1 / 2000) (-3 / 4 * q.ofLp 0 + q.ofLp 2 / 20000)
      (1 / 4 * q.ofLp 0 + q.ofLp 2 / 20000)
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem thinTetL_right_inv (p : E3) : thinTetL (thinTetLInv p) = p := by
  ext i; fin_cases i <;> simp [thinTetL, thinTetLInv] <;> ring

private theorem thinTetLDual_right_inv (q : E3) : thinTetLDual (thinTetLDualInv q) = q := by
  ext i; fin_cases i <;> simp [thinTetLDual, thinTetLDualInv] <;> ring

private theorem inner_thinTetL_thinTetLDual (p q : E3) :
    ⟪thinTetL p, thinTetLDual q⟫ = ⟪p, q⟫ := by
  rw [inner_eq_three, inner_eq_three]
  simp only [thinTetL, thinTetLDual, LinearMap.coe_mk, AddHom.coe_mk,
    mkE3_zero, mkE3_one, mkE3_two]
  ring

private theorem exists_thinTetRealization {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    ∃ R : PolyhedralRealization M,
      ∀ x : M.Vert, R.v x = thinTetL (tetVert (zPathVertEquiv M h4 d₀ x)) := by
  obtain ⟨R₀, hR₀⟩ := exists_regularTetRealization M h4 d₀
  exact ⟨R₀.mapLinear thinTetL thinTetLInv thinTetLDual thinTetLDualInv
    thinTetL_right_inv thinTetLDual_right_inv inner_thinTetL_thinTetLDual,
    fun x ↦ by rw [PolyhedralRealization.mapLinear_v, hR₀ x]⟩

/-- Explicit thin, nearly-flat tetrahedral realization (`Section 4` Case 3, Figure 11) of any
$4$-vertex combinatorial polyhedral map `M` adapted to the $\texttt{Z}$-path starting at `d₀`. -/
@[no_expose]
noncomputable def thinTetRealization {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) : PolyhedralRealization M :=
  (exists_thinTetRealization M h4 d₀).choose

private theorem thinTetRealization_v {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) (x : M.Vert) :
    (thinTetRealization M h4 d₀).v x = thinTetL (tetVert (zPathVertEquiv M h4 d₀ x)) :=
  (exists_thinTetRealization M h4 d₀).choose_spec x

@[simp]
theorem thinTetRealization_v_zVert1 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).v (zVert1 M d₀) = mkE3 (-1 / 2) (1 / 2000) (1 / 10000) := by
  rw [thinTetRealization_v, zPathVertEquiv_zVert1]
  ext i; fin_cases i <;> simp [thinTetL, tetVert] <;> norm_num

@[simp]
theorem thinTetRealization_v_zVert2 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).v (zVert2 M d₀) = mkE3 (1 / 2) (1 / 2000) (-1 / 10000) := by
  rw [thinTetRealization_v, zPathVertEquiv_zVert2]
  ext i; fin_cases i <;> simp [thinTetL, tetVert] <;> norm_num

@[simp]
theorem thinTetRealization_v_zVert3 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).v (zVert3 M d₀) = mkE3 (-1) (-1 / 2000) 0 := by
  rw [thinTetRealization_v, zPathVertEquiv_zVert3]
  ext i; fin_cases i <;> simp [thinTetL, tetVert]; norm_num

@[simp]
theorem thinTetRealization_v_zVert4 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).v (zVert4 M d₀) = mkE3 1 (-1 / 2000) 0 := by
  rw [thinTetRealization_v, zPathVertEquiv_zVert4]
  ext i; fin_cases i <;> simp [thinTetL, tetVert]; norm_num

/-! ### 3. Verification of Section 3 Overlap Conditions and Main Existence Theorem -/

private theorem pi_sub_pi_div_18_lt_angle_of_inner_neg {u v : E3}
    (hpos : 0 < ⟪u, -v⟫)
    (hsq : (99 / 100 : ℝ) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) < ⟪u, -v⟫ ^ 2) :
    Real.pi - Real.pi / 18 < InnerProductGeometry.angle u v := by
  have hu : u ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  have hv : v ≠ 0 := fun h0 ↦ by rw [h0, neg_zero, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  have hnorm_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hmul : (99 / 100 : ℝ) * (‖u‖ * ‖v‖) < ⟪u, -v⟫ := by
    have hsq' : ((99 / 100 : ℝ) * (‖u‖ * ‖v‖)) ^ 2 < ⟪u, -v⟫ ^ 2 := by linarith
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hnorm_pos]
  set θ := InnerProductGeometry.angle u (-v)
  have hcos_θ : 99 / 100 < Real.cos θ := by
    rw [InnerProductGeometry.cos_angle, norm_neg, lt_div_iff₀ hnorm_pos]
    exact hmul
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_bound : Real.cos (Real.pi / 18) < 1 / √((Real.pi / 18) ^ 2 + 1) :=
    Real.cos_lt_one_div_sqrt_sq_add_one (by linarith) (by linarith) (by positivity)
  set s := √((Real.pi / 18) ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (Real.pi / 18) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_lb : (37 / 36 : ℝ) < s ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hdiv_lt : 1 / s < 99 / 100 := by
    rw [div_lt_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 100)]
    have hsq_num : (100 : ℝ) ^ 2 < (99 * s) ^ 2 := by nlinarith
    nlinarith
  have hcos_lt : Real.cos (Real.pi / 18) < Real.cos θ :=
    lt_trans (lt_trans hcos_bound hdiv_lt) hcos_θ
  have hθ_lt : θ < Real.pi / 18 := by
    by_contra hle
    push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩
      ⟨InnerProductGeometry.angle_nonneg u (-v), InnerProductGeometry.angle_le_pi u (-v)⟩ hle
    linarith
  have hang_eq : θ = Real.pi - InnerProductGeometry.angle u v :=
    InnerProductGeometry.angle_neg_right u v
  linarith

private theorem rot_pow_degree_eq {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    (M.rot ^ M.degree (M.vertOf d)) d = d := by
  have hlen : (permCycleList M.rot d).length = M.degree (M.vertOf d) := by
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  rw [← hlen, permCycleList_pow_length]

private theorem sum_cycle_fin3_gt {f : Fin 3 → Fin 3 → ℝ} (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf_symm : ∀ i j, f i j = f j i) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {T : ℝ} (h1 : T < f a b) (h2 : T < f b c) :
    2 * T < f 0 1 + f 1 2 + f 2 0 := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac |
      linarith [hf_nn 0 1, hf_nn 1 2, hf_nn 2 0, hf_symm 0 1, hf_symm 1 2, hf_symm 2 0]

private theorem vertexCurvature_lt_curvatureThreshold_of_two_large_angles {D : Type} [Fintype D]
    (M : PolyhedralMap D) (h4 : Nat.card M.Vert = 4) (R : PolyhedralRealization M)
    {x u₀ u₁ u₂ : M.Vert}
    (hu₀x : u₀ ≠ x) (hu₁x : u₁ ≠ x) (hu₂x : u₂ ≠ x)
    (h01 : u₀ ≠ u₁) (h12 : u₁ ≠ u₂) (h02 : u₀ ≠ u₂)
    (hA : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle (R.v u₀ - R.v x) (R.v u₁ - R.v x))
    (hB : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle (R.v u₁ - R.v x) (R.v u₂ - R.v x)) :
    R.vertexCurvature x < curvatureThreshold := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have hV4 : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨dx, hdx⟩ := Quotient.exists_rep x
  have hvx : M.vertOf dx = x := hdx
  have hdeg : M.degree x = 3 := degree_eq_three_of_card_four M h4 x
  have hcurv := R.vertexCurvature_eq_sub_sum_range hvx
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, Perm.one_apply] at hcurv
  let w : Fin 3 → M.Vert := fun i ↦ prevCornerVert M ((M.rot ^ i.1) dx)
  have hw_ne : ∀ i : Fin 3, w i ≠ x := fun i ↦ by
    dsimp only [w]
    have hvi : M.vertOf ((M.rot ^ i.1) dx) = x :=
      (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨i.1, by simp⟩)).trans hdx
    rw [← hvi]
    exact prevCornerVert_ne_vertOf M _
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    dsimp only [w] at hij
    have hvi : M.vertOf ((M.rot ^ i.1) dx) = x :=
      (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨i.1, by simp⟩)).trans hdx
    have hvj : M.vertOf ((M.rot ^ j.1) dx) = x :=
      (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j.1, by simp⟩)).trans hdx
    have hpar := M.no_parallel ((M.rot ^ i.1) dx) ((M.rot ^ j.1) dx)
      (M.vertOf_eq_iff.mp (hvi.trans hvj.symm)) (M.vertOf_eq_iff.mp hij)
    have hinj := injOn_rot_pow_range_degree M dx
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by rw [hvx, hdeg]; exact i.2)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by rw [hvx, hdeg]; exact j.2)))
      hpar
    exact Fin.ext hinj
  have hsub_erase : Finset.univ.image w ⊆ Finset.univ.erase x := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_erase.mpr ⟨hw_ne i, Finset.mem_univ _⟩
  have himg_eq : Finset.univ.image w = Finset.univ.erase x := by
    refine Finset.eq_of_subset_of_card_le hsub_erase ?_
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_fin, Finset.card_univ, hV4]
  have hw_surj : ∀ u : M.Vert, u ≠ x → ∃ i : Fin 3, w i = u := fun u hux ↦ by
    have hu_mem : u ∈ Finset.univ.image w :=
      himg_eq ▸ Finset.mem_erase.mpr ⟨hux, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu_mem
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hw_surj u₀ hu₀x
  obtain ⟨i₁, hi₁⟩ := hw_surj u₁ hu₁x
  obtain ⟨i₂, hi₂⟩ := hw_surj u₂ hu₂x
  have hi01 : i₀ ≠ i₁ := fun h ↦ h01 (hi₀.symm.trans (h ▸ hi₁))
  have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (hi₁.symm.trans (h ▸ hi₂))
  have hi02 : i₀ ≠ i₂ := fun h ↦ h02 (hi₀.symm.trans (h ▸ hi₂))
  have hc0 : R.cornerAngle dx =
      InnerProductGeometry.angle (R.v (w 0) - R.v x) (R.v (w 1) - R.v x) := by
    rw [PolyhedralRealization.cornerAngle_def, PolyhedralRealization.prevCornerVec_def,
      PolyhedralRealization.nextCornerVec_def, hvx]
    simp [w, prevCornerVert_rot]
  have hc1 : R.cornerAngle (M.rot dx) =
      InnerProductGeometry.angle (R.v (w 1) - R.v x) (R.v (w 2) - R.v x) := by
    rw [PolyhedralRealization.cornerAngle_def, PolyhedralRealization.prevCornerVec_def,
      PolyhedralRealization.nextCornerVec_def, M.vertOf_rot, hvx]
    have hn : nextCornerVert M (M.rot dx) = w 2 := by
      simp only [w, Fin.val_two, ← prevCornerVert_rot, pow_two, Perm.mul_apply]
    have hp : prevCornerVert M (M.rot dx) = w 1 := by simp [w]
    rw [hp, hn]
  have hc2 : R.cornerAngle ((M.rot ^ 2) dx) =
      InnerProductGeometry.angle (R.v (w 2) - R.v x) (R.v (w 0) - R.v x) := by
    have hv2 : M.vertOf ((M.rot ^ 2) dx) = x :=
      (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨2, by simp⟩)).trans hdx
    rw [PolyhedralRealization.cornerAngle_def, PolyhedralRealization.prevCornerVec_def,
      PolyhedralRealization.nextCornerVec_def, hv2]
    have hp : prevCornerVert M ((M.rot ^ 2) dx) = w 2 := rfl
    have hn : nextCornerVert M ((M.rot ^ 2) dx) = w 0 := by
      rw [← prevCornerVert_rot, ← Perm.mul_apply, ← pow_succ', show (2 : ℕ) + 1 = 3 by rfl]
      have hpow3 : (M.rot ^ 3) dx = dx := by
        have h := rot_pow_degree_eq M dx; rwa [hvx, hdeg] at h
      rw [hpow3]; simp [w]
    rw [hp, hn]
  rw [← hi₀, ← hi₁] at hA
  rw [← hi₁, ← hi₂] at hB
  let θ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    InnerProductGeometry.angle (R.v (w i) - R.v x) (R.v (w j) - R.v x)
  have hsum_gt : 2 * (Real.pi - Real.pi / 18) <
      R.cornerAngle dx + R.cornerAngle (M.rot dx) + R.cornerAngle ((M.rot ^ 2) dx) := by
    rw [hc0, hc1, hc2]
    exact @sum_cycle_fin3_gt θ
      (fun i j ↦ InnerProductGeometry.angle_nonneg _ _)
      (fun i j ↦ InnerProductGeometry.angle_comm _ _) i₀ i₁ i₂ hi01 hi12 hi02 _ hA hB
  rw [curvatureThreshold_def]
  linarith

/-- At the corner `zCornerDart M d₀` (vertex `a₂`), the thin tetrahedron `thinTetRealization` has
interior face angle strictly below (hence at most) `π / 3`. -/
theorem thinTetRealization_cornerAngle_le {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3 := by
  let R := thinTetRealization M h4 d₀
  let u := R.prevCornerVec (zCornerDart M d₀)
  let v := R.nextCornerVec (zCornerDart M d₀)
  have hu_eq : u = mkE3 (-3 / 2) (-1 / 1000) (1 / 10000) := by
    dsimp only [u, R]
    rw [PolyhedralRealization.prevCornerVec_def, prevCornerVert_zCornerDart,
      vertOf_zCornerDart, thinTetRealization_v_zVert3, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hv_eq : v = mkE3 (-1) 0 (1 / 5000) := by
    dsimp only [v, R]
    rw [PolyhedralRealization.nextCornerVec_def, nextCornerVert_zCornerDart,
      vertOf_zCornerDart, thinTetRealization_v_zVert1, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hinner : ⟪u, v⟫ = 3 / 2 + 1 / 50000000 := by
    rw [hu_eq, hv_eq, inner_mkE3]; norm_num
  have hinner_pos : 0 < ⟪u, v⟫ := by linarith [hinner]
  have hu_sq : ‖u‖ ^ 2 = 9 / 4 + 1 / 1000000 + 1 / 100000000 := by
    rw [hu_eq, norm_sq_mkE3]; norm_num
  have hv_sq : ‖v‖ ^ 2 = 1 + 1 / 25000000 := by
    rw [hv_eq, norm_sq_mkE3]; norm_num
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_sq; norm_num at hu_sq
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_sq; norm_num at hv_sq
  have hnorm_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hv_ne)
  have hsq_lt : (‖u‖ * ‖v‖) ^ 2 < (2 * ⟪u, v⟫) ^ 2 := by
    rw [mul_pow, hu_sq, hv_sq, hinner]; norm_num
  have hmul_lt : ‖u‖ * ‖v‖ < 2 * ⟪u, v⟫ := by nlinarith [hnorm_pos, hinner_pos]
  have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (R.cornerAngle (zCornerDart M d₀)) := by
    rw [Real.cos_pi_div_three, PolyhedralRealization.cornerAngle_def,
      InnerProductGeometry.cos_angle, lt_div_iff₀ hnorm_pos]
    linarith
  by_contra hgt
  push Not at hgt
  have hpi : 0 < Real.pi := Real.pi_pos
  have := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩
    ⟨R.cornerAngle_nonneg (zCornerDart M d₀), R.cornerAngle_le_pi (zCornerDart M d₀)⟩ hgt.le
  linarith

/-- In `thinTetRealization`, the edge `a₁ a₂` is strictly shorter than (hence at most) `a₃ a₂`. -/
theorem thinTetRealization_edge_dist_le {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    ‖(thinTetRealization M h4 d₀).v (zVert1 M d₀) -
        (thinTetRealization M h4 d₀).v (zVert2 M d₀)‖ ≤
      ‖(thinTetRealization M h4 d₀).v (zVert3 M d₀) -
        (thinTetRealization M h4 d₀).v (zVert2 M d₀)‖ := by
  have h12 :
      (thinTetRealization M h4 d₀).v (zVert1 M d₀) -
        (thinTetRealization M h4 d₀).v (zVert2 M d₀) = mkE3 (-1) 0 (1 / 5000) := by
    rw [thinTetRealization_v_zVert1, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have h32 :
      (thinTetRealization M h4 d₀).v (zVert3 M d₀) -
        (thinTetRealization M h4 d₀).v (zVert2 M d₀) = mkE3 (-3 / 2) (-1 / 1000) (1 / 10000) := by
    rw [thinTetRealization_v_zVert3, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h12, h32, norm_sq_mkE3, norm_sq_mkE3]
  norm_num

/-- In `thinTetRealization`, the vertex curvature at `a₁ = zVert1 M d₀` is strictly below
`curvatureThreshold = π / 9`. -/
theorem thinTetRealization_vertexCurvature_zVert1_lt {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).vertexCurvature (zVert1 M d₀) < curvatureThreshold := by
  let R := thinTetRealization M h4 d₀
  have hu2 : R.v (zVert2 M d₀) - R.v (zVert1 M d₀) = mkE3 1 0 (-1 / 5000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert2, thinTetRealization_v_zVert1, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hu3 : R.v (zVert3 M d₀) - R.v (zVert1 M d₀) = mkE3 (-1 / 2) (-1 / 1000) (-1 / 10000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert3, thinTetRealization_v_zVert1, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hu4 : R.v (zVert4 M d₀) - R.v (zVert1 M d₀) = mkE3 (3 / 2) (-1 / 1000) (-1 / 10000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert4, thinTetRealization_v_zVert1, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have h23 : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle
        (R.v (zVert2 M d₀) - R.v (zVert1 M d₀)) (R.v (zVert3 M d₀) - R.v (zVert1 M d₀)) := by
    rw [hu2, hu3]
    exact pi_sub_pi_div_18_lt_angle_of_inner_neg
      (by rw [mkE3_neg, inner_mkE3]; norm_num)
      (by rw [mkE3_neg, inner_mkE3, norm_sq_mkE3, norm_sq_mkE3]; norm_num)
  have h34 : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle
        (R.v (zVert3 M d₀) - R.v (zVert1 M d₀)) (R.v (zVert4 M d₀) - R.v (zVert1 M d₀)) := by
    rw [hu3, hu4]
    exact pi_sub_pi_div_18_lt_angle_of_inner_neg
      (by rw [mkE3_neg, inner_mkE3]; norm_num)
      (by rw [mkE3_neg, inner_mkE3, norm_sq_mkE3, norm_sq_mkE3]; norm_num)
  exact vertexCurvature_lt_curvatureThreshold_of_two_large_angles M h4 R
    (zVert1_ne_zVert2 M d₀).symm (zVert1_ne_zVert3 M d₀).symm (zVert1_ne_zVert4 M d₀).symm
    (zVert2_ne_zVert3 M d₀) (zVert3_ne_zVert4 M d₀) (zVert2_ne_zVert4 M d₀) h23 h34

/-- In `thinTetRealization`, the vertex curvature at `a₂ = zVert2 M d₀` is strictly below
`curvatureThreshold = π / 9`. -/
theorem thinTetRealization_vertexCurvature_zVert2_lt {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) :
    (thinTetRealization M h4 d₀).vertexCurvature (zVert2 M d₀) < curvatureThreshold := by
  let R := thinTetRealization M h4 d₀
  have hw1 : R.v (zVert1 M d₀) - R.v (zVert2 M d₀) = mkE3 (-1) 0 (1 / 5000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert1, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hw4 : R.v (zVert4 M d₀) - R.v (zVert2 M d₀) = mkE3 (1 / 2) (-1 / 1000) (1 / 10000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert4, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hw3 : R.v (zVert3 M d₀) - R.v (zVert2 M d₀) = mkE3 (-3 / 2) (-1 / 1000) (1 / 10000) := by
    dsimp only [R]; rw [thinTetRealization_v_zVert3, thinTetRealization_v_zVert2, mkE3_sub]
    ext i; fin_cases i <;> simp <;> norm_num
  have h14 : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle
        (R.v (zVert1 M d₀) - R.v (zVert2 M d₀)) (R.v (zVert4 M d₀) - R.v (zVert2 M d₀)) := by
    rw [hw1, hw4]
    exact pi_sub_pi_div_18_lt_angle_of_inner_neg
      (by rw [mkE3_neg, inner_mkE3]; norm_num)
      (by rw [mkE3_neg, inner_mkE3, norm_sq_mkE3, norm_sq_mkE3]; norm_num)
  have h43 : Real.pi - Real.pi / 18 <
      InnerProductGeometry.angle
        (R.v (zVert4 M d₀) - R.v (zVert2 M d₀)) (R.v (zVert3 M d₀) - R.v (zVert2 M d₀)) := by
    rw [hw4, hw3]
    exact pi_sub_pi_div_18_lt_angle_of_inner_neg
      (by rw [mkE3_neg, inner_mkE3]; norm_num)
      (by rw [mkE3_neg, inner_mkE3, norm_sq_mkE3, norm_sq_mkE3]; norm_num)
  exact vertexCurvature_lt_curvatureThreshold_of_two_large_angles M h4 R
    (zVert1_ne_zVert2 M d₀) (zVert2_ne_zVert4 M d₀).symm (zVert2_ne_zVert3 M d₀).symm
    (zVert1_ne_zVert4 M d₀) (zVert3_ne_zVert4 M d₀).symm (zVert1_ne_zVert3 M d₀) h14 h43

/-- **Section 4 Case 3 Main Theorem (`Tetrahedron Overlap`)**: every $4$-vertex combinatorial
polyhedral map `M` admits a thin, nearly-flat metric realization `R : PolyhedralRealization M` and a
corner dart `d₀ : D` satisfying all four $\texttt{Z}$-cut unfolding overlap hypotheses of
`IsZCutTree.hasFaceOverlap_of_isPlanarUnfolding`. -/
theorem exists_overlapping_realization_of_card_four {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) :
    ∃ (R : PolyhedralRealization M) (d₀ : D),
      R.cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3 ∧
      ‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤ ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖ ∧
      0 < R.vertexCurvature (zVert1 M d₀) ∧
      R.vertexCurvature (zVert1 M d₀) < curvatureThreshold ∧
      0 < R.vertexCurvature (zVert2 M d₀) ∧
      R.vertexCurvature (zVert2 M d₀) < curvatureThreshold := by
  obtain ⟨d₀⟩ := M.nonempty_dart
  let R := thinTetRealization M h4 d₀
  exact ⟨R, d₀,
    thinTetRealization_cornerAngle_le M h4 d₀,
    thinTetRealization_edge_dist_le M h4 d₀,
    R.vertexCurvature_pos (zVert1 M d₀),
    thinTetRealization_vertexCurvature_zVert1_lt M h4 d₀,
    R.vertexCurvature_pos (zVert2 M d₀),
    thinTetRealization_vertexCurvature_zVert2_lt M h4 d₀⟩

/-- For any $4$-vertex polyhedral map `M`, any corner dart `d₀ : D`, any $\texttt{Z}$-cut tree `T`
(`IsZCutTree M d₀ T`), and any isometric planar unfolding `ι` of `thinTetRealization M h4 d₀` along
`T`, `ι` exhibits strict planar face overlap (`HasFaceOverlap (thinTetRealization M h4 d₀) ι`). -/
theorem thinTetRealization_hasFaceOverlap {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) (d₀ : D) {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsZCutTree M d₀ T) (hι : IsPlanarUnfolding (thinTetRealization M h4 d₀) T ι) :
    HasFaceOverlap (thinTetRealization M h4 d₀) ι :=
  hT.hasFaceOverlap_of_isPlanarUnfolding hι
    (thinTetRealization_cornerAngle_le M h4 d₀)
    (thinTetRealization_edge_dist_le M h4 d₀)
    ((thinTetRealization M h4 d₀).vertexCurvature_pos (zVert1 M d₀))
    (thinTetRealization_vertexCurvature_zVert1_lt M h4 d₀)
    ((thinTetRealization M h4 d₀).vertexCurvature_pos (zVert2 M d₀))
    (thinTetRealization_vertexCurvature_zVert2_lt M h4 d₀)

end TetrahedronOverlap

end Papers.arxiv_2212_14721
