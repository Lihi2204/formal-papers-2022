module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.Auxiliary

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Completely Well-Centered Simplices and Admissibility

This module formalizes Section 7 (`Proof of Proposition T_c and of Theorem well_c`,
`main.tex:552-767`), together with Theorem `well_c` (`main.tex:409-415`) and Proposition `T_c`
(`main.tex:279-281`) from Borodachov (`arXiv:2212.11070`), using standard Lean axioms.

## Main declarations

- General sub-simplex API: `subSimplex`, `subSimplexSet`, `subCircumcenter`, `subCircumradius`,
  `subHalfVertex`, `subHalfSet`, `subProj`, `subOpenFaceU`, `subWellCenteredCell`,
  `IsCompletelyWellCenteredSub`, together with reindexing-invariance lemmas.
- `lemma_T_J`: Lemma `T_J` (`main.tex:558-604`), lower bound `R_I ≤ ‖c_I - w_j‖` when `T_J`
  contains its circumcenter.
- `cor_dot_p`: Corollary `dot_p` (`main.tex:606-630`), inner product inequality
  `⟪c_M - c_L, w_j - w_i⟫ ≤ 0`.
- `lemma_conv_phi`: Lemma `conv_phi` (`main.tex:646-656`), convexity of fibers of `φ_L`.
- `lemma_phi_J`: Lemma `phi_J` (`main.tex:662-675`), action of `φ_L` on face half-simplices.
- `lemma_subset`: Lemma `subset` (`main.tex:687-701`), inclusion of `V_I^L` in `φ_L⁻¹(G_I^L)`
  and `φ_L⁻¹(G_I^L) ∩ T_L`.
- `thm_set`: Theorem `set` (`main.tex:703-747`), exact characterization
  `V_I^L = φ_L⁻¹(G_I^L) ∩ T_L` for completely well-centered sub-simplices.
- `thm_well_c`: Theorem `well_c` (`main.tex:409-415`), specialization of Theorem `set` to a
  non-degenerate completely well-centered simplex `T : SimplexD d`.
- `prop_T_c`: Proposition `T_c` (`main.tex:279-281`, proof `main.tex:755-767`), every
  non-degenerate completely well-centered simplex is an admissible domain for itself.
-/

public section

namespace Papers.arxiv_2212_11070

noncomputable section

open scoped RealInnerProductSpace

variable {d : ℕ} {ι : Type*}

/-! ### General sub-simplex setup and reindexing-invariance API -/

/-- Restriction of affine independence from a vertex index set `L` to any subset `M ⊆ L`. -/
lemma affineIndependent_sub {w : ι → E d} {L M : Finset ι}
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (hML : M ⊆ L) :
    AffineIndependent ℝ (fun i : M ↦ w i) := by
  let e : M ↪ L :=
    ⟨fun a : M ↦ ⟨a.1, hML a.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : L ↦ x.1) h)⟩
  have heq : (fun i : M ↦ w i) = (fun i : L ↦ w i) ∘ e := rfl
  rw [heq]
  exact AffineIndependent.comp_embedding e hwL

private def subSimplexEquiv {M : Finset ι} (hM : M.Nonempty) :
    Fin (M.card - 1 + 1) ≃ M :=
  (finCongr (Nat.sub_add_cancel hM.card_pos)).trans M.equivFin.symm

/-- The simplex `T_M` in `ℝ^d` spanned by the affinely independent vertices `{w_i : i ∈ M}`. -/
def subSimplex (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    Affine.Simplex ℝ (E d) (M.card - 1) :=
  ⟨fun k ↦ w (subSimplexEquiv hM k).1, by
    simpa [Function.comp_def] using
      AffineIndependent.comp_embedding (subSimplexEquiv hM).toEmbedding hwM⟩

/-- Definitional unfolding of `subSimplex`. -/
lemma subSimplex_def (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    subSimplex w M hM hwM =
      ⟨fun k ↦ w ((finCongr (Nat.sub_add_cancel hM.card_pos)).trans M.equivFin.symm k).1, by
        simpa [Function.comp_def] using
          AffineIndependent.comp_embedding
            ((finCongr (Nat.sub_add_cancel hM.card_pos)).trans M.equivFin.symm).toEmbedding
            hwM⟩ := by
  rfl

/-- The range of vertices of `subSimplex w M hM hwM` is `w '' M`. -/
lemma range_subSimplex_points (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    Set.range (subSimplex w M hM hwM).points = w '' (M : Set ι) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(subSimplexEquiv hM k).1, (subSimplexEquiv hM k).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(subSimplexEquiv hM).symm ⟨i, hi⟩, by simp [subSimplex]⟩

/-- The closed sub-simplex `T_M` as the convex hull of `{w_i : i ∈ M}`. -/
def subSimplexSet (w : ι → E d) (M : Finset ι) : Set (E d) :=
  convexHull ℝ (w '' (M : Set ι))

/-- Definitional unfolding of `subSimplexSet`. -/
lemma subSimplexSet_def (w : ι → E d) (M : Finset ι) :
    subSimplexSet w M = convexHull ℝ (w '' (M : Set ι)) := by rfl

private lemma simplex_closedInterior_eq_convexHull {n : ℕ} (s : Affine.Simplex ℝ (E d) n) :
    s.closedInterior = convexHull ℝ (Set.range s.points) := by
  ext x
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨c, hc1, hc01, rfl⟩
    exact ⟨Finset.univ, c, fun i _ ↦ (hc01 i).1, hc1, rfl⟩
  · rintro ⟨t, c, hc0, hc1, rfl⟩
    classical
    let c' : Fin (n + 1) → ℝ := fun i ↦ if i ∈ t then c i else 0
    have hc'1 : ∑ i : Fin (n + 1), c' i = 1 := by simpa [c', Finset.sum_ite_mem] using hc1
    have hc'0 : ∀ i : Fin (n + 1), 0 ≤ c' i := fun i ↦ by
      by_cases hi : i ∈ t
      · simp only [c', ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
        exact hc0 i hi
      · simp only [c', ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), le_rfl]
    refine ⟨c', hc'1, fun i ↦ ⟨hc'0 i, ?_⟩, ?_⟩
    · rw [← hc'1]; exact Finset.single_le_sum (fun j _ ↦ hc'0 j) (Finset.mem_univ i)
    · rw [Finset.univ.affineCombination_eq_linear_combination _ _ hc'1,
        t.affineCombination_eq_linear_combination _ _ hc1]
      simp [c', Finset.sum_ite_mem]

/-- `subSimplexSet w M` coincides with `(subSimplex w M hM hwM).closedInterior`. -/
theorem subSimplexSet_eq_closedInterior (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    subSimplexSet w M = (subSimplex w M hM hwM).closedInterior := by
  rw [simplex_closedInterior_eq_convexHull, range_subSimplex_points, subSimplexSet_def]

/-- `subSimplexSet w M` is convex. -/
lemma convex_subSimplexSet (w : ι → E d) (M : Finset ι) :
    Convex ℝ (subSimplexSet w M) :=
  convex_convexHull ℝ _

/-- Monotonicity of `subSimplexSet` in the index set. -/
lemma subSimplexSet_mono (w : ι → E d) {M L : Finset ι} (hML : M ⊆ L) :
    subSimplexSet w M ⊆ subSimplexSet w L :=
  convexHull_mono (Set.image_mono (Finset.coe_subset.2 hML))

/-- Every vertex `w i` (`i ∈ M`) lies in `subSimplexSet w M`. -/
lemma vertex_mem_subSimplexSet (w : ι → E d) {M : Finset ι} {i : ι} (hi : i ∈ M) :
    w i ∈ subSimplexSet w M :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

private lemma mem_subSimplexSet_iff_exists_sum (w : ι → E d) (M : Finset ι) (x : E d) :
    x ∈ subSimplexSet w M ↔
      ∃ c : ι → ℝ, (∀ i ∈ M, 0 ≤ c i) ∧ ∑ i ∈ M, c i = 1 ∧ ∑ i ∈ M, c i • w i = x := by
  constructor
  · intro hx
    rw [subSimplexSet_def, convexHull_eq] at hx
    rcases hx with ⟨ι', t, c, z, hc0, hc1, hz, rfl⟩
    classical
    choose idx hidx_mem hidx_eq using fun a (ha : a ∈ t) ↦ hz a ha
    let g : ι → ℝ := fun i ↦ ∑ a ∈ t.attach.filter (fun a ↦ idx a.1 a.2 = i), c a.1
    have hmap : ∀ a ∈ t.attach, idx a.1 a.2 ∈ M := fun a _ ↦ hidx_mem a.1 a.2
    refine ⟨g, fun _ _ ↦ Finset.sum_nonneg fun a _ ↦ hc0 a.1 a.2, ?_, ?_⟩
    · calc ∑ i ∈ M, g i
          = ∑ a ∈ t.attach, c a.1 :=
              Finset.sum_fiberwise_of_maps_to (s := t.attach) (t := M) hmap (fun a ↦ c a.1)
        _ = ∑ a ∈ t, c a := Finset.sum_attach t c
        _ = 1 := hc1
    · calc ∑ i ∈ M, g i • w i
          = ∑ i ∈ M, ∑ a ∈ t.attach.filter (fun a ↦ idx a.1 a.2 = i), c a.1 • w i :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul ..
        _ = ∑ i ∈ M, ∑ a ∈ t.attach.filter (fun a ↦ idx a.1 a.2 = i), c a.1 • z a.1 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ by
                rw [← (Finset.mem_filter.1 ha).2, hidx_eq a.1 a.2]
        _ = ∑ a ∈ t.attach, c a.1 • z a.1 :=
              Finset.sum_fiberwise_of_maps_to (s := t.attach) (t := M) hmap
                (fun a ↦ c a.1 • z a.1)
        _ = t.centerMass c z := by
              rw [Finset.sum_attach t (fun a ↦ c a • z a),
                Finset.centerMass_eq_of_sum_1 t z hc1]
  · rintro ⟨c, hc0, hc1, rfl⟩
    exact (convex_subSimplexSet w M).sum_mem hc0 hc1 fun i hi ↦ vertex_mem_subSimplexSet w hi

/-- The circumcenter `c_M` of `subSimplex w M hM hwM`. -/
def subCircumcenter (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) : E d :=
  (subSimplex w M hM hwM).circumcenter

/-- Definitional unfolding of `subCircumcenter`. -/
lemma subCircumcenter_def (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    subCircumcenter w M hM hwM = (subSimplex w M hM hwM).circumcenter := by rfl

/-- The circumradius `R_M` of `subSimplex w M hM hwM`. -/
def subCircumradius (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) : ℝ :=
  (subSimplex w M hM hwM).circumradius

/-- Definitional unfolding of `subCircumradius`. -/
lemma subCircumradius_def (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    subCircumradius w M hM hwM = (subSimplex w M hM hwM).circumradius := by rfl

private lemma subCircumcenter_congr {w : ι → E d} {M₁ M₂ : Finset ι} (h : M₁ = M₂)
    (h1 : M₁.Nonempty) (h2 : M₂.Nonempty)
    (hw1 : AffineIndependent ℝ (fun i : M₁ ↦ w i))
    (hw2 : AffineIndependent ℝ (fun i : M₂ ↦ w i)) :
    subCircumcenter w M₁ h1 hw1 = subCircumcenter w M₂ h2 hw2 := by
  subst h; rfl

private lemma subCircumradius_congr {w : ι → E d} {M₁ M₂ : Finset ι} (h : M₁ = M₂)
    (h1 : M₁.Nonempty) (h2 : M₂.Nonempty)
    (hw1 : AffineIndependent ℝ (fun i : M₁ ↦ w i))
    (hw2 : AffineIndependent ℝ (fun i : M₂ ↦ w i)) :
    subCircumradius w M₁ h1 hw1 = subCircumradius w M₂ h2 hw2 := by
  subst h; rfl

/-- `subCircumcenter` lies in the affine span of `{w_i : i ∈ M}`. -/
theorem subCircumcenter_mem_affineSpan (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) :
    subCircumcenter w M hM hwM ∈ affineSpan ℝ (w '' (M : Set ι)) := by
  rw [← range_subSimplex_points w M hM hwM, subCircumcenter_def]
  exact (subSimplex w M hM hwM).circumcenter_mem_affineSpan

/-- Every vertex `w i` (`i ∈ M`) lies at distance `subCircumradius` from `subCircumcenter`. -/
theorem dist_subCircumcenter_eq (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) {i : ι} (hi : i ∈ M) :
    dist (w i) (subCircumcenter w M hM hwM) = subCircumradius w M hM hwM := by
  have hpt : (subSimplex w M hM hwM).points ((subSimplexEquiv hM).symm ⟨i, hi⟩) = w i := by
    simp [subSimplex]
  rw [← hpt, subCircumcenter_def, subCircumradius_def]
  exact (subSimplex w M hM hwM).dist_circumcenter_eq_circumradius _

private lemma norm_subCircumcenter_sub (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) {i : ι} (hi : i ∈ M) :
    ‖subCircumcenter w M hM hwM - w i‖ = subCircumradius w M hM hwM := by
  rw [norm_sub_rev, ← dist_eq_norm]
  exact dist_subCircumcenter_eq w M hM hwM hi

/-- Uniqueness of `subCircumcenter`: any point in `affineSpan ℝ (w '' M)` equidistant from all
`w i` (`i ∈ M`) equals `subCircumcenter`. -/
theorem subCircumcenter_eq_of_equidistant (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) {p : E d}
    (hp : p ∈ affineSpan ℝ (w '' (M : Set ι))) {r : ℝ}
    (hr : ∀ i ∈ M, dist (w i) p = r) :
    p = subCircumcenter w M hM hwM := by
  rw [subCircumcenter_def]
  refine (subSimplex w M hM hwM).eq_circumcenter_of_dist_eq ?_ fun k ↦
    hr (subSimplexEquiv hM k).1 (subSimplexEquiv hM k).2
  rw [range_subSimplex_points]; exact hp

private lemma subCircumcenter_singleton (w : ι → E d) (u : ι)
    (hwu : AffineIndependent ℝ (fun i : ({u} : Finset ι) ↦ w i)) :
    subCircumcenter w {u} (Finset.singleton_nonempty u) hwu = w u :=
  (subCircumcenter_eq_of_equidistant w {u} (Finset.singleton_nonempty u) hwu
    (mem_affineSpan ℝ ⟨u, Finset.mem_singleton_self u, rfl⟩) (r := 0) fun i hi ↦ by
      rw [Finset.mem_singleton.1 hi, dist_self]).symm

private lemma range_faceSimplex_points (T : SimplexD d) {M : Finset (Fin (d + 1))}
    (hM : M.Nonempty) :
    Set.range (faceSimplex T hM).points = T.points '' (M : Set (Fin (d + 1))) := by
  ext x
  have hcard : M.card = M.card - 1 + 1 := (Nat.sub_add_cancel hM.card_pos).symm
  rw [faceSimplex_def]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨M.orderEmbOfFin hcard k, M.orderEmbOfFin_mem hcard k, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have him : i ∈ Set.range (M.orderEmbOfFin hcard) := by
      simpa [Finset.range_orderEmbOfFin M hcard] using hi
    rcases him with ⟨k, hk⟩
    exact ⟨k, by simp [Affine.Simplex.face_points, hk]⟩

/-- Reindexing invariance: for `w = T.points`, `subCircumcenter` coincides with
`faceCircumcenter`, and `subSimplexSet` coincides with `(faceSimplex T hM).closedInterior`. -/
theorem subCircumcenter_face_eq (T : SimplexD d) {M : Finset (Fin (d + 1))} (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ T.points i)) :
    subCircumcenter T.points M hM hwM = faceCircumcenter T hM ∧
      subSimplexSet T.points M = (faceSimplex T hM).closedInterior := by
  have hspan : faceCircumcenter T hM ∈ affineSpan ℝ (T.points '' (M : Set (Fin (d + 1)))) := by
    rw [← range_faceSimplex_points T hM, faceCircumcenter_def]
    exact (faceSimplex T hM).circumcenter_mem_affineSpan
  have hdist : ∀ i ∈ M, dist (T.points i) (faceCircumcenter T hM) = faceCircumradius T hM := by
    intro i hi
    have hmem : T.points i ∈ Set.range (faceSimplex T hM).points := by
      rw [range_faceSimplex_points T hM]; exact ⟨i, hi, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk, faceCircumcenter_def, faceCircumradius_def]
    exact (faceSimplex T hM).dist_circumcenter_eq_circumradius k
  refine ⟨(subCircumcenter_eq_of_equidistant T.points M hM hwM hspan hdist).symm, ?_⟩
  rw [simplex_closedInterior_eq_convexHull, range_faceSimplex_points T hM, subSimplexSet_def]

/-- The midpoint `u_i^M = (1 / 2) • (c_M + w_i)`. -/
def subHalfVertex (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) (i : ι) : E d :=
  (1 / 2 : ℝ) • (subCircumcenter w M hM hwM + w i)

/-- Definitional unfolding of `subHalfVertex`. -/
lemma subHalfVertex_def (w : ι → E d) (M : Finset ι) (hM : M.Nonempty)
    (hwM : AffineIndependent ℝ (fun i : M ↦ w i)) (i : ι) :
    subHalfVertex w M hM hwM i = (1 / 2 : ℝ) • (subCircumcenter w M hM hwM + w i) := by rfl

/-- The half-simplex `U_L = convexHull ℝ {u_i^L : i ∈ L}`. -/
def subHalfSet (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) : Set (E d) :=
  convexHull ℝ ((fun i ↦ subHalfVertex w L hL hwL i) '' (L : Set ι))

/-- Definitional unfolding of `subHalfSet`. -/
lemma subHalfSet_def (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) :
    subHalfSet w L hL hwL =
      convexHull ℝ ((fun i ↦ subHalfVertex w L hL hwL i) '' (L : Set ι)) := by rfl

private lemma nonempty_subHalfSet (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) :
    (subHalfSet w L hL hwL).Nonempty := by
  have ⟨i, hi⟩ := hL
  exact ⟨subHalfVertex w L hL hwL i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

private lemma convex_subHalfSet (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) :
    Convex ℝ (subHalfSet w L hL hwL) :=
  convex_convexHull ℝ _

private lemma isClosed_subHalfSet (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) :
    IsClosed (subHalfSet w L hL hwL) :=
  ((L.finite_toSet.image _).isCompact_convexHull ℝ).isClosed

private lemma subHalfSet_subset_subSimplexSet {w : ι → E d} {L : Finset ι} (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hcL : subCircumcenter w L hL hwL ∈ subSimplexSet w L) :
    subHalfSet w L hL hwL ⊆ subSimplexSet w L := by
  rw [subHalfSet_def]
  refine convexHull_min (fun _ h ↦ ?_) (convex_subSimplexSet w L)
  rcases h with ⟨i, hi, rfl⟩
  dsimp only
  rw [subHalfVertex_def, smul_add]
  exact (convex_subSimplexSet w L) hcL (vertex_mem_subSimplexSet w hi)
    (by norm_num) (by norm_num) (by norm_num)

/-- The metric projection `φ_L` onto `subHalfSet w L hL hwL`. -/
def subProj (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (x : E d) : E d :=
  convexProjection (subHalfSet w L hL hwL) x

/-- Definitional unfolding of `subProj`. -/
lemma subProj_def (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (x : E d) :
    subProj w L hL hwL x = convexProjection (subHalfSet w L hL hwL) x := by rfl

/-- `subProj w L hL hwL x ∈ subHalfSet w L hL hwL`. -/
lemma subProj_mem (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (x : E d) :
    subProj w L hL hwL x ∈ subHalfSet w L hL hwL :=
  convexProjection_mem (nonempty_subHalfSet w L hL hwL) (isClosed_subHalfSet w L hL hwL)
    (convex_subHalfSet w L hL hwL) x

/-- Variational inequality for `subProj`. -/
lemma subProj_inner_le_zero (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (x : E d) {z : E d}
    (hz : z ∈ subHalfSet w L hL hwL) :
    ⟪x - subProj w L hL hwL x, z - subProj w L hL hwL x⟫ ≤ 0 :=
  convexProjection_inner_le_zero (nonempty_subHalfSet w L hL hwL) (isClosed_subHalfSet w L hL hwL)
    (convex_subHalfSet w L hL hwL) x hz

/-- Variational characterization of `subProj`. -/
lemma subProj_eq_iff (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (x y : E d) :
    subProj w L hL hwL x = y ↔
      y ∈ subHalfSet w L hL hwL ∧ ∀ z ∈ subHalfSet w L hL hwL, ⟪x - y, z - y⟫ ≤ 0 :=
  convexProjection_eq_iff_inner_le_zero (nonempty_subHalfSet w L hL hwL)
    (isClosed_subHalfSet w L hL hwL) (convex_subHalfSet w L hL hwL) x y

/-- `subProj` fixes every point of `subHalfSet`. -/
lemma subProj_eq_self_of_mem (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) {x : E d} (hx : x ∈ subHalfSet w L hL hwL) :
    subProj w L hL hwL x = x :=
  (subProj_eq_iff w L hL hwL x x).2 ⟨hx, fun _ _ ↦ by simp⟩

/-- The relative open face `G_I^L` of `U_L` (`main.tex:679`). -/
def subOpenFaceU [DecidableEq ι] (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (I : Finset ι) : Set (E d) :=
  {x | ∃ β : ι → ℝ, (∑ i ∈ L, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
    (∀ i ∈ L \ I, β i = 0) ∧ x = ∑ i ∈ L, β i • subHalfVertex w L hL hwL i}

/-- Definitional unfolding of `subOpenFaceU`. -/
lemma subOpenFaceU_def [DecidableEq ι] (w : ι → E d) (L : Finset ι) (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (I : Finset ι) :
    subOpenFaceU w L hL hwL I =
      {x | ∃ β : ι → ℝ, (∑ i ∈ L, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
        (∀ i ∈ L \ I, β i = 0) ∧ x = ∑ i ∈ L, β i • subHalfVertex w L hL hwL i} := by rfl

/-- The cell `V_I^L` (`main.tex:683`). -/
def subWellCenteredCell [DecidableEq ι] (w : ι → E d) (L : Finset ι)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (I : Finset ι) : Set (E d) :=
  {x | ∃ (β : ι → ℝ) (α : Finset ι → ℝ),
    (∑ i ∈ I, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
    (∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), α M = 1) ∧
    (∀ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), 0 ≤ α M) ∧
    x = ∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M),
      α M • ∑ i ∈ I, β i •
        (if hM : M.Nonempty ∧ M ⊆ L then
          subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i
        else 0)}

/-- Definitional unfolding of `subWellCenteredCell`. -/
lemma subWellCenteredCell_def [DecidableEq ι] (w : ι → E d) (L : Finset ι)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (I : Finset ι) :
    subWellCenteredCell w L hwL I =
      {x | ∃ (β : ι → ℝ) (α : Finset ι → ℝ),
        (∑ i ∈ I, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
        (∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), α M = 1) ∧
        (∀ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), 0 ≤ α M) ∧
        x = ∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M),
          α M • ∑ i ∈ I, β i •
            (if hM : M.Nonempty ∧ M ⊆ L then
              subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i
            else 0)} := by rfl

/-- A sub-simplex `T_L` is completely well-centered if every nonempty face `T_M` (`M ⊆ L`)
contains its circumcenter. -/
def IsCompletelyWellCenteredSub (w : ι → E d) (L : Finset ι)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) : Prop :=
  ∀ (M : Finset ι) (hM : M.Nonempty) (hML : M ⊆ L),
    subCircumcenter w M hM (affineIndependent_sub hwL hML) ∈ subSimplexSet w M

/-- Definitional unfolding of `IsCompletelyWellCenteredSub`. -/
lemma isCompletelyWellCenteredSub_def (w : ι → E d) (L : Finset ι)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) :
    IsCompletelyWellCenteredSub w L hwL =
      ∀ (M : Finset ι) (hM : M.Nonempty) (hML : M ⊆ L),
        subCircumcenter w M hM (affineIndependent_sub hwL hML) ∈ subSimplexSet w M := by rfl

/-! ### Lemma `T_J` (`main.tex:558-604`) and Corollary `dot_p` (`main.tex:606-630`) -/

/-- Lemma `T_J` (`main.tex:558-604`): if a sub-simplex `T_J` (`2 ≤ #J`) contains its circumcenter,
then for any `j ∈ J` and `I = J \ {j}`, `R_I ≤ ‖c_I - w_j‖`. -/
theorem lemma_T_J [DecidableEq ι] {w : ι → E d} {J : Finset ι} (hJ2 : 2 ≤ J.card)
    (hwJ : AffineIndependent ℝ (fun i : J ↦ w i)) {j : ι} (hj : j ∈ J)
    (hcJ : subCircumcenter w J (Finset.card_pos.1 (by omega)) hwJ ∈ subSimplexSet w J) :
    subCircumradius w (J.erase j)
        (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega))
        (affineIndependent_sub hwJ (Finset.erase_subset j J)) ≤
      ‖subCircumcenter w (J.erase j)
        (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega))
        (affineIndependent_sub hwJ (Finset.erase_subset j J)) - w j‖ := by
  set I : Finset ι := J.erase j
  have hJ : J.Nonempty := Finset.card_pos.1 (by omega)
  have hI : I.Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega)
  have hIJ : I ⊆ J := Finset.erase_subset j J
  have hwI : AffineIndependent ℝ (fun i : I ↦ w i) := affineIndependent_sub hwJ hIJ
  set cI : E d := subCircumcenter w I hI hwI
  set RI : ℝ := subCircumradius w I hI hwI
  set cJ : E d := subCircumcenter w J hJ hwJ
  by_contra hlt
  push Not at hlt
  have ⟨m, hmI⟩ := hI
  have hmJ : m ∈ J := hIJ hmI
  set HI : Submodule ℝ (E d) := vectorSpan ℝ (w '' (I : Set ι))
  set HJ : Submodule ℝ (E d) := vectorSpan ℝ (w '' (J : Set ι))
  have hHI_le : HI ≤ HJ := vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.2 hIJ))
  set v : E d := w j - w m
  have hv_mem : v ∈ HJ := vsub_mem_vectorSpan ℝ ⟨j, hj, rfl⟩ ⟨m, hmJ, rfl⟩
  set p : E d := HI.starProjection v
  have hp_mem : p ∈ HI := Submodule.starProjection_apply_mem HI v
  set n : E d := p - v
  have hn_HJ : n ∈ HJ := HJ.sub_mem (hHI_le hp_mem) hv_mem
  have hn_orth : n ∈ HIᗮ := by
    simpa [n, neg_sub] using HIᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal (K := HI) v)
  have hn_ne : n ≠ 0 := by
    intro h0
    have hvp : v = p := (sub_eq_zero.1 h0).symm
    have hwj_span : w j ∈ affineSpan ℝ (w '' (I : Set ι)) := by
      have hm_span : w m ∈ affineSpan ℝ (w '' (I : Set ι)) := mem_affineSpan ℝ ⟨m, hmI, rfl⟩
      have hv_dir : w j -ᵥ w m ∈ (affineSpan ℝ (w '' (I : Set ι))).direction := by
        rw [direction_affineSpan]
        change v ∈ HI
        rw [hvp]
        exact hp_mem
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir hm_span
    apply AffineIndependent.notMem_affineSpan_sdiff hwJ ⟨j, hj⟩ Set.univ
    refine affineSpan_mono ℝ ?_ hwj_span
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hIJ hi⟩, ⟨Set.mem_univ _, fun heq ↦
      (Finset.mem_erase.1 hi).1 (congrArg Subtype.val heq)⟩, rfl⟩
  have hn_pos : 0 < ‖n‖ ^ 2 := by positivity
  have hinner_HI : ∀ u ∈ HI, ⟪n, u⟫ = 0 := fun u hu ↦ by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal HI n).1 hn_orth u hu
  have hinner_wm : ∀ i ∈ I, ⟪n, w i - w m⟫ = 0 := fun i hi ↦
    hinner_HI _ (vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨m, hmI, rfl⟩)
  have hinner_wj : ⟪n, w j - w m⟫ = -‖n‖ ^ 2 := by
    have hv_eq : w j - w m = p - n := by simp [n, v]
    rw [hv_eq, inner_sub_right, hinner_HI p hp_mem, zero_sub, real_inner_self_eq_norm_sq]
  have hcI_span : cI ∈ affineSpan ℝ (w '' (I : Set ι)) :=
    subCircumcenter_mem_affineSpan w I hI hwI
  have hinner_cI_wm : ⟪n, cI - w m⟫ = 0 := by
    apply hinner_HI
    change cI -ᵥ w m ∈ vectorSpan ℝ (w '' (I : Set ι))
    rw [← direction_affineSpan (k := ℝ)]
    exact AffineSubspace.vsub_mem_direction hcI_span (mem_affineSpan ℝ ⟨m, hmI, rfl⟩)
  have hinner_cI_wi : ∀ i ∈ I, ⟪n, cI - w i⟫ = 0 := fun i hi ↦ by
    have hdecomp : cI - w i = (cI - w m) - (w i - w m) := by abel
    rw [hdecomp, inner_sub_right, hinner_cI_wm, hinner_wm i hi, sub_zero]
  have hinner_cI_wj : ⟪n, cI - w j⟫ = ‖n‖ ^ 2 := by
    have hdecomp : cI - w j = (cI - w m) - (w j - w m) := by abel
    rw [hdecomp, inner_sub_right, hinner_cI_wm, hinner_wj]; ring
  set t1 : ℝ := (RI ^ 2 - ‖cI - w j‖ ^ 2) / (2 * ‖n‖ ^ 2)
  have ht1_pos : 0 < t1 := by
    have hRI0 : 0 ≤ RI := (subSimplex w I hI hwI).circumradius_nonneg
    exact div_pos (sub_pos.2 (by nlinarith [norm_nonneg (cI - w j)])) (by linarith)
  set x1 : E d := cI + t1 • n
  have hx1_span : x1 ∈ affineSpan ℝ (w '' (J : Set ι)) := by
    have hcI_J : cI ∈ affineSpan ℝ (w '' (J : Set ι)) :=
      affineSpan_mono ℝ (Set.image_mono (Finset.coe_subset.2 hIJ)) hcI_span
    have hdir : t1 • n ∈ (affineSpan ℝ (w '' (J : Set ι))).direction := by
      rw [direction_affineSpan]; exact HJ.smul_mem t1 hn_HJ
    simpa [x1, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hcI_J
  have hx1_dist : ∀ i ∈ J, dist (w i) x1 = Real.sqrt (RI ^ 2 + t1 ^ 2 * ‖n‖ ^ 2) := by
    intro i hi
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖x1 - w i‖ ^ 2 = RI ^ 2 + t1 ^ 2 * ‖n‖ ^ 2 := by
      have hdecomp : x1 - w i = (cI - w i) + t1 • n := by simp only [x1]; abel
      rw [hdecomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht1_pos,
        inner_smul_right, real_inner_comm n (cI - w i)]
      by_cases hij : i = j
      · subst hij
        rw [hinner_cI_wj]
        have hcancel : 2 * (t1 * ‖n‖ ^ 2) = RI ^ 2 - ‖cI - w i‖ ^ 2 := by
          dsimp only [t1]; field_simp [hn_pos.ne']
        nlinarith
      · have hiI : i ∈ I := Finset.mem_erase.2 ⟨hij, hi⟩
        rw [hinner_cI_wi i hiI, norm_subCircumcenter_sub w I hI hwI hiI]
        ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hx1_eq_cJ : x1 = cJ := subCircumcenter_eq_of_equidistant w J hJ hwJ hx1_span hx1_dist
  rcases (mem_subSimplexSet_iff_exists_sum w J cJ).1 hcJ with ⟨β, hβ0, hβ1, hβsum⟩
  have hinner_le : ⟪n, cJ - w m⟫ ≤ 0 := by
    have hdiff : cJ - w m = ∑ i ∈ J, β i • (w i - w m) := by
      calc cJ - w m
          = (∑ i ∈ J, β i • w i) - (∑ i ∈ J, β i) • w m := by rw [hβsum, hβ1, one_smul]
        _ = ∑ i ∈ J, β i • (w i - w m) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ (smul_sub ..).symm
    rw [hdiff, inner_sum]
    have hterm : ∀ i ∈ J, ⟪n, β i • (w i - w m)⟫ =
        if i = j then β j * ⟪n, w j - w m⟫ else 0 := fun i hi ↦ by
      rw [inner_smul_right]
      split_ifs with hij
      · subst hij; rfl
      · rw [hinner_wm i (Finset.mem_erase.2 ⟨hij, hi⟩), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' J j,
      ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), hinner_wj]
    nlinarith [hβ0 j hj]
  have hinner_pos : 0 < ⟪n, cJ - w m⟫ := by
    rw [← hx1_eq_cJ]
    have hdecomp : x1 - w m = (cI - w m) + t1 • n := by simp only [x1]; abel
    rw [hdecomp, inner_add_right, hinner_cI_wm, zero_add, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos ht1_pos hn_pos
  linarith

/-- Corollary `dot_p` (`main.tex:606-630`): if every face `T_J` of `T_L` with `M ⊆ J` and
`#J = #M + 1` contains its circumcenter, then `⟪c_M - c_L, w_j - w_i⟫ ≤ 0` for all `i ∈ M` and
`j ∈ L`. -/
theorem cor_dot_p {w : ι → E d} {L M : Finset ι} (hM : M.Nonempty) (hML : M ⊂ L)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hfaces : ∀ (J : Finset ι) (hMJ : M ⊆ J) (hJL : J ⊆ L), J.card = M.card + 1 →
      subCircumcenter w J (hM.mono hMJ) (affineIndependent_sub hwL hJL) ∈ subSimplexSet w J)
    {i j : ι} (hi : i ∈ M) (hj : j ∈ L) :
    ⟪subCircumcenter w M hM (affineIndependent_sub hwL hML.subset) -
        subCircumcenter w L (hM.mono hML.subset) hwL,
      w j - w i⟫ ≤ 0 := by
  classical
  have hL : L.Nonempty := hM.mono hML.subset
  have hwM : AffineIndependent ℝ (fun k : M ↦ w k) := affineIndependent_sub hwL hML.subset
  set cM : E d := subCircumcenter w M hM hwM
  set cL : E d := subCircumcenter w L hL hwL
  have hsq_le : ‖cM - w i‖ ^ 2 ≤ ‖cM - w j‖ ^ 2 := by
    by_cases hjM : j ∈ M
    · rw [norm_subCircumcenter_sub w M hM hwM hi, norm_subCircumcenter_sub w M hM hwM hjM]
    · set J1 : Finset ι := insert j M
      have hJ1L : J1 ⊆ L := Finset.insert_subset_iff.2 ⟨hj, hML.subset⟩
      have hcard : J1.card = M.card + 1 := Finset.card_insert_of_notMem hjM
      have hJ1_2 : 2 ≤ J1.card := by have := hM.card_pos; omega
      have hTJ := lemma_T_J hJ1_2 (affineIndependent_sub hwL hJ1L) (Finset.mem_insert_self j M)
        (hfaces J1 (Finset.subset_insert j M) hJ1L hcard)
      have hRI : subCircumradius w M hM hwM ≤ ‖cM - w j‖ := by
        dsimp only [cM]
        rw [← subCircumradius_congr (Finset.erase_insert hjM) _ hM _ hwM,
          ← subCircumcenter_congr (Finset.erase_insert hjM) _ hM _ hwM]
        exact hTJ
      have hRM0 : 0 ≤ subCircumradius w M hM hwM := (subSimplex w M hM hwM).circumradius_nonneg
      rw [norm_subCircumcenter_sub w M hM hwM hi]
      nlinarith [norm_nonneg (cM - w j)]
  have hL_eq : ‖cL - w i‖ = ‖cL - w j‖ := by
    rw [norm_subCircumcenter_sub w L hL hwL (hML.subset hi),
      norm_subCircumcenter_sub w L hL hwL hj]
  have h1 : ‖cM - w i‖ ^ 2 = ‖cM - cL‖ ^ 2 + 2 * ⟪cM - cL, cL - w i⟫ + ‖cL - w i‖ ^ 2 := by
    rw [show cM - w i = (cM - cL) + (cL - w i) by abel, norm_add_sq_real]
  have h2 : ‖cM - w j‖ ^ 2 = ‖cM - cL‖ ^ 2 + 2 * ⟪cM - cL, cL - w j⟫ + ‖cL - w j‖ ^ 2 := by
    rw [show cM - w j = (cM - cL) + (cL - w j) by abel, norm_add_sq_real]
  have hdiff : w j - w i = (cL - w i) - (cL - w j) := by abel
  rw [hdiff, inner_sub_right]
  rw [h1, h2, hL_eq] at hsq_le
  linarith

/-! ### Lemma `conv_phi` (`main.tex:646-656`) and Lemma `phi_J` (`main.tex:662-675`) -/

/-- Fibers of `subProj` in `ℝ^d` are convex. -/
theorem convex_subProj_fiber {w : ι → E d} {L : Finset ι} (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (a : E d) :
    Convex ℝ {x : E d | subProj w L hL hwL x = a} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [subProj_eq_iff] at hx hy ⊢
  refine ⟨hx.1, fun z hz ↦ ?_⟩
  have hdecomp : s • x + t • y - a = s • (x - a) + t • (y - a) := by
    calc s • x + t • y - a
        = s • x + t • y - (s + t) • a := by rw [hst, one_smul]
      _ = s • (x - a) + t • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  linarith [mul_nonpos_of_nonneg_of_nonpos hs (hx.2 z hz),
    mul_nonpos_of_nonneg_of_nonpos ht (hy.2 z hz)]

/-- Lemma `conv_phi` (`main.tex:646-656`): for any point `a` (in particular any `a ∈ U_L`), the
fiber `{x ∈ Q_L | φ_L(x) = a}` is convex. -/
theorem lemma_conv_phi {w : ι → E d} {L : Finset ι} (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) (a : E d) :
    Convex ℝ {x ∈ (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) | subProj w L hL hwL x = a} :=
  (affineSpan ℝ (w '' (L : Set ι))).convex.inter (convex_subProj_fiber hL hwL a)

/-- Lemma `phi_J` (`main.tex:662-675`): if `M ⊂ L` is nonempty (which automatically implies
`2 ≤ #L`) and every simplex `T_J` with `M ⊂ J ⊆ L` contains its circumcenter, then `φ_L` maps
`∑_{i ∈ M} β_i u_i^M` to `∑_{i ∈ M} β_i u_i^L`. -/
theorem lemma_phi_J {w : ι → E d} {L M : Finset ι}
    (hM : M.Nonempty) (hML : M ⊂ L) (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hfaces : ∀ (J : Finset ι) (hMJ : M ⊂ J) (hJL : J ⊆ L),
      subCircumcenter w J (hM.mono hMJ.subset) (affineIndependent_sub hwL hJL) ∈
        subSimplexSet w J)
    {β : ι → ℝ} (hβ0 : ∀ i ∈ M, 0 ≤ β i) (hβ1 : ∑ i ∈ M, β i = 1) :
    subProj w L (hM.mono hML.subset) hwL
        (∑ i ∈ M, β i • subHalfVertex w M hM (affineIndependent_sub hwL hML.subset) i) =
      ∑ i ∈ M, β i • subHalfVertex w L (hM.mono hML.subset) hwL i := by
  have hL : L.Nonempty := hM.mono hML.subset
  have hwM : AffineIndependent ℝ (fun i : M ↦ w i) := affineIndependent_sub hwL hML.subset
  set z : E d := ∑ i ∈ M, β i • subHalfVertex w M hM hwM i
  set y : E d := ∑ i ∈ M, β i • subHalfVertex w L hL hwL i
  rw [subProj_eq_iff]
  refine ⟨(convex_subHalfSet w L hL hwL).sum_mem hβ0 hβ1 fun i hi ↦
    subset_convexHull ℝ _ ⟨i, hML.subset hi, rfl⟩, ?_⟩
  have hzy : z - y = (1 / 2 : ℝ) • (subCircumcenter w M hM hwM - subCircumcenter w L hL hwL) := by
    calc z - y
        = ∑ i ∈ M, β i • ((1 / 2 : ℝ) •
            (subCircumcenter w M hM hwM - subCircumcenter w L hL hwL)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← smul_sub]
            congr 1
            simp only [subHalfVertex_def, smul_add, smul_sub]; abel
      _ = (1 / 2 : ℝ) • (subCircumcenter w M hM hwM - subCircumcenter w L hL hwL) := by
            rw [← Finset.sum_smul, hβ1, one_smul]
  have hverts : ∀ l ∈ L, ⟪z - y, subHalfVertex w L hL hwL l - y⟫ ≤ 0 := fun l hl ↦ by
    have huy : subHalfVertex w L hL hwL l - y =
        ∑ i ∈ M, β i • ((1 / 2 : ℝ) • (w l - w i)) := by
      calc subHalfVertex w L hL hwL l - y
          = (∑ i ∈ M, β i) • subHalfVertex w L hL hwL l - y := by rw [hβ1, one_smul]
        _ = ∑ i ∈ M, β i • ((1 / 2 : ℝ) • (w l - w i)) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← smul_sub]
              congr 1
              simp only [subHalfVertex_def, smul_add, smul_sub]; abel
    rw [hzy, huy, inner_sum]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hdot := cor_dot_p hM hML hwL (fun J hMJ hJL hcard ↦
      hfaces J (Finset.ssubset_iff_subset_ne.2 ⟨hMJ, fun heq ↦ by subst heq; omega⟩) hJL) hi hl
    nlinarith [hβ0 i hi]
  have hconv : Convex ℝ {u : E d | ⟪z - y, u - y⟫ ≤ 0} := by
    intro u₁ hu₁ u₂ hu₂ s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
    have hdecomp : s • u₁ + t • u₂ - y = s • (u₁ - y) + t • (u₂ - y) := by
      calc s • u₁ + t • u₂ - y
          = s • u₁ + t • u₂ - (s + t) • y := by rw [hst, one_smul]
        _ = s • (u₁ - y) + t • (u₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hu₁, mul_nonpos_of_nonneg_of_nonpos ht hu₂]
  have hsub : subHalfSet w L hL hwL ⊆ {u : E d | ⟪z - y, u - y⟫ ≤ 0} :=
    convexHull_min (by rintro _ ⟨l, hl, rfl⟩; exact hverts l hl) hconv
  exact fun u hu ↦ hsub hu

/-! ### Lemma `subset` (`main.tex:687-701`) and Theorem `set` (`main.tex:703-747`) -/

/-- Shared projection step: for `I ⊆ M ⊆ L`, if every face `T_J` (`M ⊂ J ⊆ L`) contains its
circumcenter, then `φ_L(∑_{i ∈ I} β_i u_i^M) = ∑_{i ∈ I} β_i u_i^L`. -/
private lemma subProj_sum_face {w : ι → E d} {L M I : Finset ι}
    (hI : I.Nonempty) (hIM : I ⊆ M) (hML : M ⊆ L)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hfaces : ∀ (J : Finset ι) (hMJ : M ⊂ J) (hJL : J ⊆ L),
      subCircumcenter w J (hI.mono (hIM.trans hMJ.subset)) (affineIndependent_sub hwL hJL) ∈
        subSimplexSet w J)
    {β : ι → ℝ} (hβ0 : ∀ i ∈ I, 0 ≤ β i) (hβ1 : ∑ i ∈ I, β i = 1) :
    subProj w L (hI.mono (hIM.trans hML)) hwL
        (∑ i ∈ I, β i • subHalfVertex w M (hI.mono hIM) (affineIndependent_sub hwL hML) i) =
      ∑ i ∈ I, β i • subHalfVertex w L (hI.mono (hIM.trans hML)) hwL i := by
  classical
  have hL : L.Nonempty := hI.mono (hIM.trans hML)
  have hM : M.Nonempty := hI.mono hIM
  by_cases hMeqL : M = L
  · subst hMeqL
    exact subProj_eq_self_of_mem w M hL hwL
      ((convex_subHalfSet w M hL hwL).sum_mem hβ0 hβ1 fun i hi ↦
        subset_convexHull ℝ _ ⟨i, hIM hi, rfl⟩)
  · have hMssL : M ⊂ L := Finset.ssubset_iff_subset_ne.2 ⟨hML, hMeqL⟩
    let β' : ι → ℝ := fun i ↦ if i ∈ I then β i else 0
    have hβ'0 : ∀ i ∈ M, 0 ≤ β' i := fun i _ ↦ by
      by_cases hi : i ∈ I
      · simp only [β', ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
        exact hβ0 i hi
      · simp only [β', ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), le_rfl]
    have hβ'1 : ∑ i ∈ M, β' i = 1 := by
      simpa [β', Finset.sum_ite_mem, Finset.inter_eq_right.2 hIM] using hβ1
    have hphi := lemma_phi_J hM hMssL hwL hfaces hβ'0 hβ'1
    have hsumL : ∑ i ∈ M, β' i • subHalfVertex w M hM (affineIndependent_sub hwL hML) i =
        ∑ i ∈ I, β i • subHalfVertex w M hM (affineIndependent_sub hwL hML) i := by
      simp [β', ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hIM]
    have hsumR : ∑ i ∈ M, β' i • subHalfVertex w L hL hwL i =
        ∑ i ∈ I, β i • subHalfVertex w L hL hwL i := by
      simp [β', ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hIM]
    rw [← hsumL, ← hsumR]; exact hphi

/-- Lemma `subset` (`main.tex:687-701`): for a nonempty proper subset `I ⊂ L` (which automatically
implies `2 ≤ #L`), if every `T_M` (`I ⊂ M ⊆ L`) contains its circumcenter, then
`V_I^L ⊆ Q_L ∩ φ_L⁻¹(G_I^L)`; if in addition `T_I` contains its circumcenter, then
`V_I^L ⊆ φ_L⁻¹(G_I^L) ∩ T_L`. -/
theorem lemma_subset [DecidableEq ι] {w : ι → E d} {L I : Finset ι}
    (hI : I.Nonempty) (hIL : I ⊂ L) (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hfaces : ∀ (M : Finset ι) (hIM : I ⊂ M) (hML : M ⊆ L),
      subCircumcenter w M (hI.mono hIM.subset) (affineIndependent_sub hwL hML) ∈
        subSimplexSet w M) :
    subWellCenteredCell w L hwL I ⊆
        (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) ∩
          subProj w L (hI.mono hIL.subset) hwL ⁻¹'
            subOpenFaceU w L (hI.mono hIL.subset) hwL I ∧
      (subCircumcenter w I hI (affineIndependent_sub hwL hIL.subset) ∈ subSimplexSet w I →
        subWellCenteredCell w L hwL I ⊆
          subProj w L (hI.mono hIL.subset) hwL ⁻¹'
            subOpenFaceU w L (hI.mono hIL.subset) hwL I ∩ subSimplexSet w L) := by
  have hL : L.Nonempty := hI.mono hIL.subset
  have hpart1 : subWellCenteredCell w L hwL I ⊆
      (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) ∩
        subProj w L hL hwL ⁻¹' subOpenFaceU w L hL hwL I := by
    intro x hx
    rw [subWellCenteredCell_def] at hx
    rcases hx with ⟨β, α, hβ1, hβpos, hα1, hα0, rfl⟩
    have hQL : ∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), α M • ∑ i ∈ I, β i •
        (if hM : M.Nonempty ∧ M ⊆ L then
          subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i
        else 0) ∈ (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) := by
      have hconvQ : Convex ℝ (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) :=
        (affineSpan ℝ (w '' (L : Set ι))).convex
      refine hconvQ.sum_mem hα0 hα1 fun M hMF ↦ ?_
      have hML : M ⊆ L := Finset.mem_powerset.1 (Finset.mem_filter.1 hMF).1
      have hIM : I ⊆ M := (Finset.mem_filter.1 hMF).2
      have hM : M.Nonempty := hI.mono hIM
      refine hconvQ.sum_mem (fun i hi ↦ (hβpos i hi).le) hβ1 fun i hi ↦ ?_
      rw [dite_eq_left ⟨hM, hML⟩, subHalfVertex_def, smul_add]
      have hcM_span : subCircumcenter w M hM (affineIndependent_sub hwL hML) ∈
          (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) :=
        affineSpan_mono ℝ (Set.image_mono (Finset.coe_subset.2 hML))
          (subCircumcenter_mem_affineSpan w M hM (affineIndependent_sub hwL hML))
      have hwi_span : w i ∈ (affineSpan ℝ (w '' (L : Set ι)) : Set (E d)) :=
        mem_affineSpan ℝ ⟨i, hIL.subset hi, rfl⟩
      exact hconvQ hcM_span hwi_span (by norm_num) (by norm_num) (by norm_num)
    set y : E d := ∑ i ∈ I, β i • subHalfVertex w L hL hwL i
    have hy_mem : y ∈ subOpenFaceU w L hL hwL I := by
      rw [subOpenFaceU_def]
      refine ⟨fun i ↦ if i ∈ I then β i else 0, ?_, fun i hi ↦ by simp [hi, hβpos i hi],
        fun i hi ↦ by simp [(Finset.mem_sdiff.1 hi).2], ?_⟩
      · simpa [Finset.sum_ite_mem, Finset.inter_eq_right.2 hIL.subset] using hβ1
      · simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hIL.subset, y]
    have hproj_x : subProj w L hL hwL
        (∑ M ∈ L.powerset.filter (fun M ↦ I ⊆ M), α M • ∑ i ∈ I, β i •
          (if hM : M.Nonempty ∧ M ⊆ L then
            subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i
          else 0)) = y := by
      refine (convex_subProj_fiber hL hwL y).sum_mem hα0 hα1 fun M hMF ↦ ?_
      have hML : M ⊆ L := Finset.mem_powerset.1 (Finset.mem_filter.1 hMF).1
      have hIM : I ⊆ M := (Finset.mem_filter.1 hMF).2
      have hM : M.Nonempty := hI.mono hIM
      have hdite : ∑ i ∈ I, β i • (if h : M.Nonempty ∧ M ⊆ L then
          subHalfVertex w M h.1 (affineIndependent_sub hwL h.2) i else 0) =
          ∑ i ∈ I, β i • subHalfVertex w M hM (affineIndependent_sub hwL hML) i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨hM, hML⟩]
      rw [hdite]
      exact subProj_sum_face hI hIM hML hwL
        (fun J hMJ hJL ↦ hfaces J (lt_of_le_of_lt hIM hMJ) hJL)
        (fun i hi ↦ (hβpos i hi).le) hβ1
    refine ⟨hQL, ?_⟩
    change subProj w L hL hwL _ ∈ subOpenFaceU w L hL hwL I
    rw [hproj_x]
    exact hy_mem
  refine ⟨hpart1, fun hcI x hx ↦ ⟨(hpart1 hx).2, ?_⟩⟩
  rw [subWellCenteredCell_def] at hx
  rcases hx with ⟨β, α, hβ1, hβpos, hα1, hα0, rfl⟩
  refine (convex_subSimplexSet w L).sum_mem hα0 hα1 fun M hMF ↦ ?_
  have hML : M ⊆ L := Finset.mem_powerset.1 (Finset.mem_filter.1 hMF).1
  have hIM : I ⊆ M := (Finset.mem_filter.1 hMF).2
  have hM : M.Nonempty := hI.mono hIM
  refine (convex_subSimplexSet w L).sum_mem (fun i hi ↦ (hβpos i hi).le) hβ1 fun i hi ↦ ?_
  rw [dite_eq_left ⟨hM, hML⟩, subHalfVertex_def, smul_add]
  have hcM : subCircumcenter w M hM (affineIndependent_sub hwL hML) ∈ subSimplexSet w M := by
    by_cases hMI : M = I
    · subst hMI; exact hcI
    · exact hfaces M (Finset.ssubset_iff_subset_ne.2 ⟨hIM, Ne.symm hMI⟩) hML
  exact (convex_subSimplexSet w L) (subSimplexSet_mono w hML hcM)
    (vertex_mem_subSimplexSet w (hIL.subset hi)) (by norm_num) (by norm_num) (by norm_num)

private lemma subOpenFaceU_eq_of_mem [DecidableEq ι] {w : ι → E d} {L I₁ I₂ : Finset ι}
    (hL : L.Nonempty) (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hI₁ : I₁ ⊆ L) (hI₂ : I₂ ⊆ L) {y : E d}
    (hy₁ : y ∈ subOpenFaceU w L hL hwL I₁) (hy₂ : y ∈ subOpenFaceU w L hL hwL I₂) :
    I₁ = I₂ := by
  rw [subOpenFaceU_def] at hy₁ hy₂
  rcases hy₁ with ⟨β₁, hβ₁1, hβ₁pos, hβ₁0, hy₁eq⟩
  rcases hy₂ with ⟨β₂, hβ₂1, hβ₂pos, hβ₂0, hy₂eq⟩
  have hind : AffineIndependent ℝ (fun i : L ↦ subHalfVertex w L hL hwL i) := by
    have hfun : (fun i : L ↦ subHalfVertex w L hL hwL i) =
        (halfMap (subCircumcenter w L hL hwL)) ∘ (fun i : L ↦ w i) := by
      ext i; rw [Function.comp_apply, halfMap_apply, subHalfVertex_def]
    rw [hfun]
    exact hwL.map' (halfMap (subCircumcenter w L hL hwL))
      (halfMap_injective (subCircumcenter w L hL hwL))
  have hs₁ : ∑ i : L, β₁ i.1 = 1 := by rw [Finset.sum_coe_sort L β₁]; exact hβ₁1
  have hs₂ : ∑ i : L, β₂ i.1 = 1 := by rw [Finset.sum_coe_sort L β₂]; exact hβ₂1
  have hcomb : Finset.univ.affineCombination ℝ (fun i : L ↦ subHalfVertex w L hL hwL i)
        (fun i : L ↦ β₁ i.1) =
      Finset.univ.affineCombination ℝ (fun i : L ↦ subHalfVertex w L hL hwL i)
        (fun i : L ↦ β₂ i.1) := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hs₁,
      Finset.univ.affineCombination_eq_linear_combination _ _ hs₂,
      Finset.sum_coe_sort L (fun i ↦ β₁ i • subHalfVertex w L hL hwL i),
      Finset.sum_coe_sort L (fun i ↦ β₂ i • subHalfVertex w L hL hwL i), ← hy₁eq, ← hy₂eq]
  have hfun_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 hind
    (fun i : L ↦ β₁ i.1) (fun i : L ↦ β₂ i.1) hs₁ hs₂ hcomb
  ext i
  constructor
  · intro hi; by_contra hi2
    have h1 := hβ₁pos i hi
    have h2 := hβ₂0 i (Finset.mem_sdiff.2 ⟨hI₁ hi, hi2⟩)
    have h3 : β₁ i = β₂ i := congrFun hfun_eq ⟨i, hI₁ hi⟩
    linarith
  · intro hi; by_contra hi1
    have h1 := hβ₂pos i hi
    have h2 := hβ₁0 i (Finset.mem_sdiff.2 ⟨hI₂ hi, hi1⟩)
    have h3 : β₁ i = β₂ i := congrFun hfun_eq ⟨i, hI₂ hi⟩
    linarith

private lemma exists_subOpenFaceU_mem [DecidableEq ι] {w : ι → E d} {J : Finset ι}
    (hJ : J.Nonempty) (hwJ : AffineIndependent ℝ (fun i : J ↦ w i)) {y : E d}
    (hy : y ∈ subHalfSet w J hJ hwJ) :
    ∃ I₀ : Finset ι, I₀.Nonempty ∧ I₀ ⊆ J ∧ y ∈ subOpenFaceU w J hJ hwJ I₀ := by
  rcases (mem_subSimplexSet_iff_exists_sum (fun i ↦ subHalfVertex w J hJ hwJ i) J y).1 hy with
    ⟨c, hc0, hc1, hcsum⟩
  set I₀ : Finset ι := J.filter (fun i ↦ 0 < c i)
  have hmem : y ∈ subOpenFaceU w J hJ hwJ I₀ := by
    rw [subOpenFaceU_def]
    refine ⟨c, hc1, fun i hi ↦ (Finset.mem_filter.1 hi).2, fun i hi ↦ ?_, hcsum.symm⟩
    have hiJ : i ∈ J := (Finset.mem_sdiff.1 hi).1
    exact le_antisymm (not_lt.1 fun hp ↦ (Finset.mem_sdiff.1 hi).2
      (Finset.mem_filter.2 ⟨hiJ, hp⟩)) (hc0 i hiJ)
  have hI₀ne : I₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum0 : ∑ i ∈ J, c i = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm (not_lt.1 fun hp ↦ by
        have : i ∈ I₀ := Finset.mem_filter.2 ⟨hi, hp⟩
        simp [hempty] at this) (hc0 i hi)
    linarith
  exact ⟨I₀, hI₀ne, Finset.filter_subset _ J, hmem⟩

private lemma eq_subProj_of_mem_subOpenFaceU_self [DecidableEq ι] {w : ι → E d} {L : Finset ι}
    (hL : L.Nonempty) (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hcL : subCircumcenter w L hL hwL ∈ subSimplexSet w L) {x : E d}
    (hx : x ∈ subSimplexSet w L)
    (hφ : subProj w L hL hwL x ∈ subOpenFaceU w L hL hwL L) :
    subProj w L hL hwL x = x := by
  set y : E d := subProj w L hL hwL x
  rw [subOpenFaceU_def] at hφ
  rcases hφ with ⟨β, hβ1, hβpos, _, hy_eq⟩
  rcases (mem_subSimplexSet_iff_exists_sum w L x).1 hx with ⟨γ, _, hγ1, hγsum⟩
  rcases (mem_subSimplexSet_iff_exists_sum w L (subCircumcenter w L hL hwL)).1 hcL with
    ⟨η, _, hη1, hηsum⟩
  let lam : ι → ℝ := fun i ↦ 2 * γ i - η i
  have hlam1 : ∑ i ∈ L, lam i = 1 := by
    simp only [lam, Finset.sum_sub_distrib, ← Finset.mul_sum, hγ1, hη1]; ring
  have hhalf : ∀ (f : ι → ℝ) (p : E d), ∑ i ∈ L, f i = 1 → ∑ i ∈ L, f i • w i = p →
      ∑ i ∈ L, f i • subHalfVertex w L hL hwL i =
        (1 / 2 : ℝ) • (subCircumcenter w L hL hwL + p) := fun f p hf1 hfp ↦ by
    simp only [subHalfVertex_def, smul_add, Finset.sum_add_distrib]
    have ha : ∑ i ∈ L, f i • (1 / 2 : ℝ) • subCircumcenter w L hL hwL =
        (1 / 2 : ℝ) • subCircumcenter w L hL hwL := by
      simp only [smul_comm (f _) (1 / 2 : ℝ), ← Finset.smul_sum, ← Finset.sum_smul, hf1, one_smul]
    have hb : ∑ i ∈ L, f i • (1 / 2 : ℝ) • w i = (1 / 2 : ℝ) • p := by
      simp only [smul_comm (f _) (1 / 2 : ℝ), ← Finset.smul_sum, hfp]
    rw [ha, hb]
  have hlam_sum : ∑ i ∈ L, lam i • subHalfVertex w L hL hwL i = x := by
    calc ∑ i ∈ L, lam i • subHalfVertex w L hL hwL i
        = (2 : ℝ) • (∑ i ∈ L, γ i • subHalfVertex w L hL hwL i) -
            ∑ i ∈ L, η i • subHalfVertex w L hL hwL i := by
            simp only [lam, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • (subCircumcenter w L hL hwL + x)) -
            (1 / 2 : ℝ) • (subCircumcenter w L hL hwL + subCircumcenter w L hL hwL) := by
            rw [hhalf γ x hγ1 hγsum, hhalf η _ hη1 hηsum]
      _ = x := by
            rw [smul_smul, ← two_smul ℝ (subCircumcenter w L hL hwL), smul_smul]
            norm_num
  obtain ⟨k, hkL, hkmin⟩ := Finset.exists_min_image L (fun i ↦ β i / (|lam i - β i| + 1)) hL
  set ε : ℝ := β k / (|lam k - β k| + 1)
  have hε_pos : 0 < ε := div_pos (hβpos k hkL) (by positivity)
  set z : E d := y + ε • (x - y)
  have hz_mem : z ∈ subHalfSet w L hL hwL := by
    have hz_eq : z = ∑ i ∈ L, (β i + ε * (lam i - β i)) • subHalfVertex w L hL hwL i := by
      calc z = (∑ i ∈ L, β i • subHalfVertex w L hL hwL i) +
            ε • ((∑ i ∈ L, lam i • subHalfVertex w L hL hwL i) -
              ∑ i ∈ L, β i • subHalfVertex w L hL hwL i) := by rw [← hy_eq, hlam_sum]
        _ = ∑ i ∈ L, (β i + ε * (lam i - β i)) • subHalfVertex w L hL hwL i := by
            rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, smul_smul, ← add_smul]
    rw [hz_eq]
    refine (convex_subHalfSet w L hL hwL).sum_mem (fun i hi ↦ ?_) ?_
      (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    · have hmul : ε * (|lam i - β i| + 1) ≤ β i := (le_div_iff₀ (by positivity)).1 (hkmin i hi)
      nlinarith [neg_le_abs (lam i - β i)]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hβ1, hlam1]
      ring
  have hinner : ⟪x - y, z - y⟫ ≤ 0 := subProj_inner_le_zero w L hL hwL x hz_mem
  rw [show z - y = ε • (x - y) by simp [z], inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner
  have hsq0 : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

private lemma thm_set_self [DecidableEq ι] {w : ι → E d} {L : Finset ι} (hL : L.Nonempty)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hcL : subCircumcenter w L hL hwL ∈ subSimplexSet w L) :
    subWellCenteredCell w L hwL L =
      subProj w L hL hwL ⁻¹' subOpenFaceU w L hL hwL L ∩ subSimplexSet w L := by
  have hfilt : L.powerset.filter (fun M ↦ L ⊆ M) = {L} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
      fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
  have hV_eq_G : subWellCenteredCell w L hwL L = subOpenFaceU w L hL hwL L := by
    ext x
    rw [subWellCenteredCell_def, subOpenFaceU_def, hfilt]
    constructor
    · rintro ⟨β, α, hβ1, hβpos, hα1, _, hx⟩
      simp only [Finset.sum_singleton] at hα1 hx
      rw [hα1, one_smul] at hx
      refine ⟨β, hβ1, hβpos, fun i hi ↦ absurd (Finset.mem_sdiff.1 hi).1
        (Finset.mem_sdiff.1 hi).2, ?_⟩
      rw [hx]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨hL, Finset.Subset.rfl⟩]
    · rintro ⟨β, hβ1, hβpos, _, hx⟩
      refine ⟨β, fun _ ↦ 1, hβ1, hβpos, by simp, by simp, ?_⟩
      simp only [Finset.sum_singleton, one_smul, hx]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨hL, Finset.Subset.rfl⟩]
  rw [hV_eq_G]
  ext x
  constructor
  · intro hx
    have hxU : x ∈ subHalfSet w L hL hwL := by
      rw [subOpenFaceU_def] at hx
      rcases hx with ⟨β, hβ1, hβpos, _, rfl⟩
      exact (convex_subHalfSet w L hL hwL).sum_mem (fun i hi ↦ (hβpos i hi).le) hβ1
        fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    exact ⟨by simpa [subProj_eq_self_of_mem w L hL hwL hxU] using hx,
      subHalfSet_subset_subSimplexSet hL hwL hcL hxU⟩
  · rintro ⟨hφ, hxT⟩
    have heq := eq_subProj_of_mem_subOpenFaceU_self hL hwL hcL hxT hφ
    simpa [Set.mem_preimage, heq] using hφ

private lemma thm_set_aux [DecidableEq ι] {w : ι → E d} :
    ∀ n : ℕ, ∀ {L : Finset ι}, L.card = n → (hL2 : 2 ≤ L.card) →
      (hwL : AffineIndependent ℝ (fun i : L ↦ w i)) →
      IsCompletelyWellCenteredSub w L hwL →
      ∀ {I : Finset ι}, I.Nonempty → I ⊆ L →
        subWellCenteredCell w L hwL I =
          subProj w L (Finset.card_pos.1 (by omega)) hwL ⁻¹'
            subOpenFaceU w L (Finset.card_pos.1 (by omega)) hwL I ∩ subSimplexSet w L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hL2 hwL hcwc I hI hIL
    have hL : L.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hIeqL : I = L
    · subst hIeqL; exact thm_set_self hL hwL (hcwc I hL Finset.Subset.rfl)
    · have hIssL : I ⊂ L := Finset.ssubset_iff_subset_ne.2 ⟨hIL, hIeqL⟩
      apply Set.Subset.antisymm
      · exact (lemma_subset hI hIssL hwL (fun M _ hML ↦ hcwc M _ hML)).2 (hcwc I hI hIL)
      · intro x ⟨hφI, hxT⟩
        simp only [Set.mem_preimage] at hφI
        by_cases hxG : x ∈ subOpenFaceU w L hL hwL I
        · rw [subOpenFaceU_def] at hxG
          rcases hxG with ⟨β, hβ1, hβpos, hβ0, hx_eq⟩
          rw [subWellCenteredCell_def]
          have hβ1_I : ∑ i ∈ I, β i = 1 := by
            rw [← Finset.sum_sdiff hIL] at hβ1
            linarith [Finset.sum_eq_zero fun i hi ↦ hβ0 i hi]
          have hLmem : L ∈ L.powerset.filter (fun M ↦ I ⊆ M) :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hIL⟩
          refine ⟨β, fun M ↦ if M = L then 1 else 0, hβ1_I, hβpos, by simp [hLmem],
            fun M _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hLmem, ↓reduceIte]
          rw [hx_eq, ← Finset.sum_sdiff hIL,
            Finset.sum_eq_zero fun i hi ↦ by rw [hβ0 i hi, zero_smul], zero_add]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨hL, Finset.Subset.rfl⟩]
        · set y : E d := subProj w L hL hwL x
          have hxy : x ≠ y := fun h ↦ hxG (h ▸ hφI)
          have hyT : y ∈ subSimplexSet w L :=
            subHalfSet_subset_subSimplexSet hL hwL (hcwc L hL Finset.Subset.rfl)
              (subProj_mem w L hL hwL x)
          rcases (mem_subSimplexSet_iff_exists_sum w L x).1 hxT with ⟨γ, hγ0, hγ1, hγsum⟩
          rcases (mem_subSimplexSet_iff_exists_sum w L y).1 hyT with ⟨δ, hδ0, hδ1, hδsum⟩
          set S : Finset ι := L.filter (fun i ↦ γ i < δ i)
          have hSne : S.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hle : ∀ i ∈ L, δ i ≤ γ i := fun i hi ↦ not_lt.1 fun hlt ↦ by
              have : i ∈ S := Finset.mem_filter.2 ⟨hi, hlt⟩; simp [hempty] at this
            have heq : ∀ i ∈ L, γ i = δ i := fun i hi ↦ by
              by_contra hne
              linarith [Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) (Ne.symm hne)⟩]
            apply hxy
            rw [← hγsum, ← hδsum]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]
          obtain ⟨l, hlS, hlmin⟩ := Finset.exists_min_image S (fun i ↦ δ i / (δ i - γ i)) hSne
          set t0 : ℝ := δ l / (δ l - γ l)
          have hlL : l ∈ L := (Finset.mem_filter.1 hlS).1
          have hldiff : 0 < δ l - γ l := sub_pos.2 (Finset.mem_filter.1 hlS).2
          have ht0_ge1 : 1 ≤ t0 := (le_div_iff₀ hldiff).2 (by linarith [hγ0 l hlL])
          have ht0_pos : 0 < t0 := by linarith
          let coord : ι → ℝ := fun i ↦ δ i + t0 * (γ i - δ i)
          have hcoord0 : ∀ i ∈ L, 0 ≤ coord i := fun i hi ↦ by
            by_cases hiS : i ∈ S
            · have hdiff : 0 < δ i - γ i := sub_pos.2 (Finset.mem_filter.1 hiS).2
              have hmul : t0 * (δ i - γ i) ≤ δ i := (le_div_iff₀ hdiff).1 (hlmin i hiS)
              dsimp only [coord]; linarith
            · have hge : δ i ≤ γ i := not_lt.1 fun hlt ↦ hiS (Finset.mem_filter.2 ⟨hi, hlt⟩)
              dsimp only [coord]; nlinarith [hδ0 i hi]
          have hcoord_l : coord l = 0 := by
            dsimp only [coord, t0]; field_simp [hldiff.ne']; ring
          have hcoord1 : ∑ i ∈ L, coord i = 1 := by
            simp only [coord, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              hγ1, hδ1]; ring
          set J : Finset ι := L.filter (fun i ↦ 0 < coord i)
          have hJL : J ⊆ L := Finset.filter_subset _ L
          have hlJ : l ∉ J := fun hl' ↦ by linarith [(Finset.mem_filter.1 hl').2, hcoord_l]
          have hJssL : J ⊂ L := Finset.ssubset_iff_subset_ne.2 ⟨hJL, fun heq ↦ hlJ (heq ▸ hlL)⟩
          have hcoord1_J : ∑ i ∈ J, coord i = 1 := by
            rw [← hcoord1, ← Finset.sum_sdiff hJL]
            have h0 : ∑ i ∈ L \ J, coord i = 0 := Finset.sum_eq_zero fun i hi ↦ by
              have hiL := (Finset.mem_sdiff.1 hi).1
              exact le_antisymm (not_lt.1 fun hp ↦ (Finset.mem_sdiff.1 hi).2
                (Finset.mem_filter.2 ⟨hiL, hp⟩)) (hcoord0 i hiL)
            linarith
          have hJne : J.Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            simp [hempty] at hcoord1_J
          set z0 : E d := y + t0 • (x - y)
          have hz0_sum : z0 = ∑ i ∈ J, coord i • w i := by
            have hfull : z0 = ∑ i ∈ L, coord i • w i := by
              calc z0 = (∑ i ∈ L, δ i • w i) +
                    t0 • ((∑ i ∈ L, γ i • w i) - ∑ i ∈ L, δ i • w i) := by rw [hγsum, hδsum]
                _ = ∑ i ∈ L, coord i • w i := by
                    rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, smul_smul, ← add_smul]
            rw [hfull, ← Finset.sum_sdiff hJL]
            have h0 : ∑ i ∈ L \ J, coord i • w i = 0 := Finset.sum_eq_zero fun i hi ↦ by
              have hiL := (Finset.mem_sdiff.1 hi).1
              rw [le_antisymm (not_lt.1 fun hp ↦ (Finset.mem_sdiff.1 hi).2
                (Finset.mem_filter.2 ⟨hiL, hp⟩)) (hcoord0 i hiL), zero_smul]
            rw [h0, zero_add]
          have hz0_TJ : z0 ∈ subSimplexSet w J := by
            rw [hz0_sum]
            exact (convex_subSimplexSet w J).sum_mem (fun i hi ↦ (Finset.mem_filter.1 hi).2.le)
              hcoord1_J (fun i hi ↦ vertex_mem_subSimplexSet w hi)
          have hrep : ∃ (I₀ : Finset ι) (β : ι → ℝ) (α : Finset ι → ℝ),
              I₀.Nonempty ∧ I₀ ⊆ J ∧
              (∑ i ∈ I₀, β i = 1) ∧ (∀ i ∈ I₀, 0 < β i) ∧
              (∑ M ∈ J.powerset.filter (fun M ↦ I₀ ⊆ M), α M = 1) ∧
              (∀ M ∈ J.powerset.filter (fun M ↦ I₀ ⊆ M), 0 ≤ α M) ∧
              (z0 = ∑ M ∈ J.powerset.filter (fun M ↦ I₀ ⊆ M), α M • ∑ i ∈ I₀, β i •
                (if hM : M.Nonempty ∧ M ⊆ L then
                  subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i
                else 0)) ∧
              (subProj w L hL hwL z0 = ∑ i ∈ I₀, β i • subHalfVertex w L hL hwL i) := by
            by_cases hJ2 : 2 ≤ J.card
            · have hwJ := affineIndependent_sub hwL hJL
              obtain ⟨I₀, hI₀ne, hI₀J, hφJ⟩ :=
                exists_subOpenFaceU_mem hJne hwJ (subProj_mem w J hJne hwJ z0)
              have hIH := ih J.card (hn ▸ Finset.card_lt_card hJssL) rfl hJ2 hwJ
                (fun M hM hMJ ↦ hcwc M hM (hMJ.trans hJL)) hI₀ne hI₀J
              have hz0_V : z0 ∈ subWellCenteredCell w J hwJ I₀ := hIH.symm ▸ ⟨hφJ, hz0_TJ⟩
              rw [subWellCenteredCell_def] at hz0_V
              rcases hz0_V with ⟨β, α, hβ1, hβpos, hα1, hα0, hz0_eq⟩
              have hz0_eq' : z0 = ∑ M ∈ J.powerset.filter (fun M ↦ I₀ ⊆ M),
                  α M • ∑ i ∈ I₀, β i •
                    (if hM : M.Nonempty ∧ M ⊆ L then
                      subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i else 0) := by
                rw [hz0_eq]
                refine Finset.sum_congr rfl fun M hMF ↦ ?_
                have hMJ := Finset.mem_powerset.1 (Finset.mem_filter.1 hMF).1
                have hMne := hI₀ne.mono (Finset.mem_filter.1 hMF).2
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [dite_eq_left ⟨hMne, hMJ⟩, dite_eq_left ⟨hMne, hMJ.trans hJL⟩]
              have hproj_z0 : subProj w L hL hwL z0 =
                  ∑ i ∈ I₀, β i • subHalfVertex w L hL hwL i := by
                rw [hz0_eq']
                refine (convex_subProj_fiber hL hwL _).sum_mem hα0 hα1 fun M hMF ↦ ?_
                have hMJ := Finset.mem_powerset.1 (Finset.mem_filter.1 hMF).1
                have hI₀M := (Finset.mem_filter.1 hMF).2
                have hMne := hI₀ne.mono hI₀M
                have hdite : ∑ i ∈ I₀, β i • (if h : M.Nonempty ∧ M ⊆ L then
                    subHalfVertex w M h.1 (affineIndependent_sub hwL h.2) i else 0) =
                    ∑ i ∈ I₀, β i •
                      subHalfVertex w M hMne (affineIndependent_sub hwL (hMJ.trans hJL)) i :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left ⟨hMne, hMJ.trans hJL⟩]
                rw [hdite]
                exact subProj_sum_face hI₀ne hI₀M (hMJ.trans hJL) hwL
                  (fun K _ hKL ↦ hcwc K _ hKL) (fun i hi ↦ (hβpos i hi).le) hβ1
              exact ⟨I₀, β, α, hI₀ne, hI₀J, hβ1, hβpos, hα1, hα0, hz0_eq', hproj_z0⟩
            · have hJ1 : J.card = 1 := by have := hJne.card_pos; omega
              obtain ⟨u, hJu⟩ := Finset.card_eq_one.1 hJ1
              have huJL : ({u} : Finset ι) ⊆ L := hJu ▸ hJL
              have huJssL : ({u} : Finset ι) ⊂ L := hJu ▸ hJssL
              have hcu : coord u = 1 := by simpa [hJu] using hcoord1_J
              have hz0_u : z0 = w u := by simpa [hJu, hcu] using hz0_sum
              have hfilt_u : J.powerset.filter (fun M ↦ {u} ⊆ M) = {{u}} := by
                rw [hJu]
                ext M; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
                  fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
              have hu_half : subHalfVertex w {u} (Finset.singleton_nonempty u)
                  (affineIndependent_sub hwL huJL) u = w u := by
                rw [subHalfVertex_def, subCircumcenter_singleton, ← two_smul ℝ (w u), smul_smul]
                norm_num
              have hproj_u : subProj w L hL hwL z0 = subHalfVertex w L hL hwL u := by
                have hphi := lemma_phi_J (Finset.singleton_nonempty u) huJssL hwL
                  (fun K _ hKL ↦ hcwc K _ hKL) (β := fun _ ↦ 1) (by simp) (by simp)
                simpa [hz0_u, hu_half] using hphi
              refine ⟨{u}, fun _ ↦ 1, fun _ ↦ 1, Finset.singleton_nonempty u,
                hJu ▸ Finset.Subset.rfl, by simp, by simp, by rw [hfilt_u]; simp,
                fun _ _ ↦ by norm_num, ?_, ?_⟩
              · rw [hfilt_u, Finset.sum_singleton, one_smul, Finset.sum_singleton, one_smul,
                  dite_eq_left ⟨Finset.singleton_nonempty u, huJL⟩, hu_half, hz0_u]
              · simpa using hproj_u
          rcases hrep with ⟨I₀, β, α, _, hI₀J, hβ1, hβpos, hα1, hα0, hz0_eq, hproj_z0⟩
          have hproj_z0_eq_y : subProj w L hL hwL z0 = y := by
            rw [subProj_eq_iff]
            refine ⟨subProj_mem w L hL hwL x, fun u hu ↦ ?_⟩
            rw [show z0 - y = t0 • (x - y) by simp [z0], inner_smul_left]
            simp only [conj_trivial]
            exact mul_nonpos_of_nonneg_of_nonpos ht0_pos.le
              (subProj_inner_le_zero w L hL hwL x hu)
          have hI₀L : I₀ ⊆ L := hI₀J.trans hJL
          have hy_I₀ : y ∈ subOpenFaceU w L hL hwL I₀ := by
            rw [← hproj_z0_eq_y, hproj_z0, subOpenFaceU_def]
            refine ⟨fun i ↦ if i ∈ I₀ then β i else 0, ?_, fun i hi ↦ by simp [hi, hβpos i hi],
              fun i hi ↦ by simp [(Finset.mem_sdiff.1 hi).2], ?_⟩
            · simpa [Finset.sum_ite_mem, Finset.inter_eq_right.2 hI₀L] using hβ1
            · simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hI₀L]
          have hI₀_eq_I : I₀ = I := subOpenFaceU_eq_of_mem hL hwL hI₀L hIL hy_I₀ hφI
          subst hI₀_eq_I
          have hy_eq : y = ∑ i ∈ I₀, β i • subHalfVertex w L hL hwL i :=
            hproj_z0_eq_y.symm.trans hproj_z0
          have hx_comb : x = (1 / t0) • z0 + (1 - 1 / t0) • y := by
            have h1 : (1 / t0) • z0 = (1 / t0) • y + (x - y) := by
              simp only [z0, smul_add, smul_smul, one_div_mul_cancel ht0_pos.ne', one_smul]
            rw [h1, sub_smul, one_smul]; abel
          set FL : Finset (Finset ι) := L.powerset.filter (fun M ↦ I₀ ⊆ M)
          set FJ : Finset (Finset ι) := J.powerset.filter (fun M ↦ I₀ ⊆ M)
          have hFJ_sub : FJ ⊆ FL := fun M hM ↦ by
            rw [Finset.mem_filter, Finset.mem_powerset] at hM ⊢
            exact ⟨hM.1.trans hJL, hM.2⟩
          have hL_in_FL : L ∈ FL :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hIL⟩
          have hL_not_FJ : L ∉ FJ := fun hm ↦
            hJssL.ne (Finset.Subset.antisymm hJL
              (Finset.mem_powerset.1 (Finset.mem_filter.1 hm).1))
          have hFJ_sub' : FJ ⊆ FL.erase L := Finset.subset_erase.2 ⟨hFJ_sub, hL_not_FJ⟩
          let α' : Finset ι → ℝ :=
            fun M ↦ if M = L then 1 - 1 / t0 else if M ∈ FJ then α M / t0 else 0
          rw [subWellCenteredCell_def]
          refine ⟨β, α', hβ1, hβpos, ?_, ?_, ?_⟩
          · rw [← Finset.add_sum_erase FL α' hL_in_FL, ← Finset.sum_sdiff hFJ_sub']
            have h1 : ∑ M ∈ (FL.erase L) \ FJ, α' M = 0 := Finset.sum_eq_zero fun M hM ↦ by
              simp [α', (Finset.mem_erase.1 (Finset.mem_sdiff.1 hM).1).1,
                (Finset.mem_sdiff.1 hM).2]
            have h2 : ∑ M ∈ FJ, α' M = ∑ M ∈ FJ, α M / t0 := Finset.sum_congr rfl fun M hM ↦ by
              simp [α', show M ≠ L from fun h ↦ hL_not_FJ (h ▸ hM), hM]
            rw [h1, zero_add, h2, ← Finset.sum_div, hα1]
            simp [α']
          · intro M _
            dsimp only [α']
            split_ifs with h1 h2
            · exact sub_nonneg.2 ((div_le_one ht0_pos).2 ht0_ge1)
            · exact div_nonneg (hα0 M h2) ht0_pos.le
            · exact le_rfl
          · set f : Finset ι → E d := fun M ↦ ∑ i ∈ I₀, β i •
              (if hM : M.Nonempty ∧ M ⊆ L then
                subHalfVertex w M hM.1 (affineIndependent_sub hwL hM.2) i else 0)
            rw [← Finset.add_sum_erase FL (fun M ↦ α' M • f M) hL_in_FL,
              ← Finset.sum_sdiff hFJ_sub']
            have hLterm : α' L • f L = (1 - 1 / t0) • y := by
              have hfL : f L = y := by
                rw [hy_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [dite_eq_left ⟨hL, Finset.Subset.rfl⟩]
              simp [α', hfL]
            have h1 : ∑ M ∈ (FL.erase L) \ FJ, α' M • f M = 0 := Finset.sum_eq_zero fun M hM ↦ by
              simp [α', (Finset.mem_erase.1 (Finset.mem_sdiff.1 hM).1).1,
                (Finset.mem_sdiff.1 hM).2]
            have h2 : ∑ M ∈ FJ, α' M • f M = (1 / t0) • z0 := by
              rw [hz0_eq, Finset.smul_sum]
              refine Finset.sum_congr rfl fun M hM ↦ ?_
              have hneL : M ≠ L := fun h ↦ hL_not_FJ (h ▸ hM)
              simp only [α', ite_eq_right_iff.mpr (fun h ↦ (hneL h).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h hM).elim), f, smul_smul, div_eq_inv_mul, mul_one]
            rw [hLterm, h1, zero_add, h2, hx_comb, add_comm]

/-- Theorem `set` (`main.tex:703-747`): if `2 ≤ #L` and `T_L` is completely well-centered, then
for every nonempty `I ⊆ L`, `V_I^L = φ_L⁻¹(G_I^L) ∩ T_L`. -/
theorem thm_set [DecidableEq ι] {w : ι → E d} {L : Finset ι} (hL2 : 2 ≤ L.card)
    (hwL : AffineIndependent ℝ (fun i : L ↦ w i))
    (hcwc : IsCompletelyWellCenteredSub w L hwL) {I : Finset ι} (hI : I.Nonempty) (hIL : I ⊆ L) :
    subWellCenteredCell w L hwL I =
      subProj w L (Finset.card_pos.1 (by omega)) hwL ⁻¹'
        subOpenFaceU w L (Finset.card_pos.1 (by omega)) hwL I ∩ subSimplexSet w L :=
  thm_set_aux L.card rfl hL2 hwL hcwc hI hIL

/-! ### Theorem `well_c` (`main.tex:409-415`) and Proposition `T_c` (`main.tex:279-281`) -/

private lemma affineIndependent_univ (T : SimplexD d) :
    AffineIndependent ℝ (fun i : (Finset.univ : Finset (Fin (d + 1))) ↦ T.points i) := by
  let e : (Finset.univ : Finset (Fin (d + 1))) ↪ Fin (d + 1) :=
    ⟨fun i ↦ i.1, fun _ _ h ↦ Subtype.ext h⟩
  have heq : (fun i : (Finset.univ : Finset (Fin (d + 1))) ↦ T.points i) = T.points ∘ e := rfl
  rw [heq]
  exact AffineIndependent.comp_embedding e T.independent

private lemma subCircumcenter_univ_eq (T : SimplexD d) :
    subCircumcenter T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) =
      T.circumcenter :=
  (subCircumcenter_eq_of_equidistant T.points Finset.univ Finset.univ_nonempty
    (affineIndependent_univ T)
    (by rw [Finset.coe_univ, Set.image_univ]; exact T.circumcenter_mem_affineSpan)
    (r := T.circumradius) fun i _ ↦ T.dist_circumcenter_eq_circumradius i).symm

private lemma subHalfVertex_univ_eq (T : SimplexD d) (i : Fin (d + 1)) :
    subHalfVertex T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) i =
      (halfSimplex T).points i := by
  rw [subHalfVertex_def, subCircumcenter_univ_eq, halfSimplex_points]

private lemma subSimplexSet_univ_eq (T : SimplexD d) :
    subSimplexSet T.points Finset.univ = simplexSet T := by
  rw [subSimplexSet_def, Finset.coe_univ, Set.image_univ, simplexSet_eq_convexHull]

private lemma subHalfSet_univ_eq (T : SimplexD d) :
    subHalfSet T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) =
      halfSimplexSet T := by
  rw [subHalfSet_def, Finset.coe_univ, Set.image_univ, halfSimplexSet_eq_convexHull]
  congr 1; ext x; simp [subHalfVertex_univ_eq]

private lemma subProj_univ_eq (T : SimplexD d) :
    subProj T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) = projU T := by
  ext x; rw [subProj_def, projU_def, subHalfSet_univ_eq]

private lemma subOpenFaceU_univ_eq (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    subOpenFaceU T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) I =
      openFaceU T I := by
  ext x
  rw [subOpenFaceU_def, mem_openFaceU_iff]
  constructor
  · rintro ⟨β, hβ1, hβpos, hβ0, rfl⟩
    have hx : ∑ i : Fin (d + 1), β i • subHalfVertex T.points Finset.univ Finset.univ_nonempty
        (affineIndependent_univ T) i = ∑ i : Fin (d + 1), β i • (halfSimplex T).points i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [subHalfVertex_univ_eq]
    rw [hx]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [halfBaryCoord_def, baryCoord_sum_smul (halfSimplex T) hβ1 i]; exact hβpos i hi
    · rw [halfBaryCoord_def, baryCoord_sum_smul (halfSimplex T) hβ1 i]
      exact hβ0 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
  · rintro ⟨hpos, h0⟩
    refine ⟨fun i ↦ halfBaryCoord T i x, sum_halfBaryCoord T x, hpos,
      fun i hi ↦ h0 i (Finset.mem_sdiff.1 hi).2, ?_⟩
    have hsum : ∑ i : Fin (d + 1), halfBaryCoord T i x •
        subHalfVertex T.points Finset.univ Finset.univ_nonempty (affineIndependent_univ T) i =
        ∑ i : Fin (d + 1), halfBaryCoord T i x • (halfSimplex T).points i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [subHalfVertex_univ_eq]
    rw [hsum, sum_halfBaryCoord_smul]

private lemma subWellCenteredCell_univ_eq (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    subWellCenteredCell T.points Finset.univ (affineIndependent_univ T) I =
      wellCenteredCell T I := by
  ext x
  rw [subWellCenteredCell_def, wellCenteredCell_def, Finset.powerset_univ]
  have hterm : ∀ (β : Fin (d + 1) → ℝ) (M : Finset (Fin (d + 1))) (i : Fin (d + 1)),
      β i • (if hM : M.Nonempty ∧ M ⊆ Finset.univ then
        subHalfVertex T.points M hM.1
          (affineIndependent_sub (affineIndependent_univ T) hM.2) i else 0) =
      β i • (if hM : M.Nonempty then faceHalfVertex T hM i else 0) := fun β M i ↦ by
    by_cases hM : M.Nonempty
    · rw [dite_eq_left ⟨hM, Finset.subset_univ M⟩, dite_eq_left hM, subHalfVertex_def,
        faceHalfVertex_def, (subCircumcenter_face_eq T hM _).1]
    · rw [dite_eq_right (fun h ↦ hM h.1), dite_eq_right hM]
  constructor
  · rintro ⟨β, α, hβ1, hβpos, hα1, hα0, hx⟩
    refine ⟨β, α, hβ1, hβpos, hα1,
      fun M hIM ↦ hα0 M (Finset.mem_filter.2 ⟨Finset.mem_univ M, hIM⟩), ?_⟩
    rw [hx]; exact Finset.sum_congr rfl fun M _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm β M i
  · rintro ⟨β, α, hβ1, hβpos, hα1, hα0, hx⟩
    refine ⟨β, α, hβ1, hβpos, hα1, fun M hMF ↦ hα0 M (Finset.mem_filter.1 hMF).2, ?_⟩
    rw [hx]; exact Finset.sum_congr rfl fun M _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hterm β M i).symm

private lemma isCompletelyWellCenteredSub_of (T : SimplexD d) (hT : IsCompletelyWellCentered T) :
    IsCompletelyWellCenteredSub T.points Finset.univ (affineIndependent_univ T) := by
  rw [isCompletelyWellCentered_def] at hT
  intro M hM hML
  have hface :=
    subCircumcenter_face_eq T hM (affineIndependent_sub (affineIndependent_univ T) hML)
  rw [hface.1, hface.2]
  exact hT M hM

/-- Theorem `well_c` (`main.tex:409-415`): for a non-degenerate completely well-centered simplex
`T` in `ℝ^d` and every nonempty `I ⊆ Σ`, `φ⁻¹(G_I) ∩ T = V_I^Σ`. -/
theorem thm_well_c (T : SimplexD d) (hT : IsCompletelyWellCentered T)
    {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    projU T ⁻¹' openFaceU T I ∩ simplexSet T = wellCenteredCell T I := by
  cases d with
  | zero =>
    have hIeq : I = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      rcases hI with ⟨j, hj⟩
      rwa [(Fin.eq_zero i).trans (Fin.eq_zero j).symm]
    subst hIeq
    have hset := thm_set_self Finset.univ_nonempty (affineIndependent_univ T)
      (isCompletelyWellCenteredSub_of T hT Finset.univ Finset.univ_nonempty Finset.Subset.rfl)
    rw [subWellCenteredCell_univ_eq, subProj_univ_eq, subOpenFaceU_univ_eq,
      subSimplexSet_univ_eq] at hset
    exact hset.symm
  | succ d' =>
    have hcard : 2 ≤ (Finset.univ : Finset (Fin (d' + 2))).card := by simp
    have hset := thm_set (w := T.points) (L := Finset.univ) hcard (affineIndependent_univ T)
      (isCompletelyWellCenteredSub_of T hT) hI (Finset.subset_univ I)
    rw [subWellCenteredCell_univ_eq, subProj_univ_eq, subOpenFaceU_univ_eq,
      subSimplexSet_univ_eq] at hset
    exact hset.symm

/-- Proposition `T_c` (`main.tex:279-281`, proof `main.tex:755-767`): any non-degenerate
completely well-centered simplex `T` in `ℝ^d` is an admissible domain for itself. -/
theorem prop_T_c (T : SimplexD d) (hT : IsCompletelyWellCentered T) :
    IsAdmissibleDomain T (simplexSet T) := by
  rw [isAdmissibleDomain_def]
  refine ⟨convex_simplexSet T, Set.Subset.rfl, fun x hx I hφ l hl ↦ ?_⟩
  have hI : I.Nonempty := ⟨l, hl⟩
  have hxV : x ∈ wellCenteredCell T I := (thm_well_c T hT hI).symm ▸ ⟨hφ, hx⟩
  rw [wellCenteredCell_def] at hxV
  rcases hxV with ⟨β, α, hβ1, hβpos, hα1, hα0, hx_eq⟩
  set F : Finset (Finset (Fin (d + 1))) := Finset.univ.filter (fun M ↦ I ⊆ M)
  have hφ_eq : projU T x = ∑ i ∈ I, β i • (halfSimplex T).points i := by
    rw [← subProj_univ_eq T, hx_eq]
    refine (convex_subProj_fiber Finset.univ_nonempty (affineIndependent_univ T) _).sum_mem
      (fun M hMF ↦ hα0 M (Finset.mem_filter.1 hMF).2) hα1 fun M hMF ↦ ?_
    have hIM : I ⊆ M := (Finset.mem_filter.1 hMF).2
    have hM : M.Nonempty := hI.mono hIM
    have hsumL : ∑ i ∈ I, β i • (if h : M.Nonempty then faceHalfVertex T h i else 0) =
        ∑ i ∈ I, β i • subHalfVertex T.points M hM
          (affineIndependent_sub (affineIndependent_univ T) (Finset.subset_univ M)) i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [dite_eq_left hM, subHalfVertex_def, faceHalfVertex_def,
          (subCircumcenter_face_eq T hM _).1]
    have hsumR : ∑ i ∈ I, β i • subHalfVertex T.points Finset.univ Finset.univ_nonempty
        (affineIndependent_univ T) i = ∑ i ∈ I, β i • (halfSimplex T).points i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [subHalfVertex_univ_eq]
    rw [hsumL, ← hsumR]
    exact subProj_sum_face hI hIM (Finset.subset_univ M) (affineIndependent_univ T)
      (fun J _ hJL ↦ isCompletelyWellCenteredSub_of T hT J _ hJL)
      (fun i hi ↦ (hβpos i hi).le) hβ1
  have hkey : x - projU T x + (halfSimplex T).points l =
      ∑ M ∈ F, α M • (if hM : M.Nonempty then faceHalfVertex T hM l else 0) := by
    rw [hφ_eq, hx_eq]
    have h1 : (halfSimplex T).points l - ∑ i ∈ I, β i • (halfSimplex T).points i =
        ∑ M ∈ F, α M • ∑ i ∈ I, β i • ((halfSimplex T).points l - (halfSimplex T).points i) := by
      have hinner : ∑ i ∈ I, β i • ((halfSimplex T).points l - (halfSimplex T).points i) =
          (halfSimplex T).points l - ∑ i ∈ I, β i • (halfSimplex T).points i := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ1, one_smul]
      rw [hinner, ← Finset.sum_smul, hα1, one_smul]
    calc (∑ M ∈ F, α M • ∑ i ∈ I, β i • (if hM : M.Nonempty then faceHalfVertex T hM i else 0)) -
          (∑ i ∈ I, β i • (halfSimplex T).points i) + (halfSimplex T).points l
        = (∑ M ∈ F, α M • ∑ i ∈ I, β i • (if hM : M.Nonempty then faceHalfVertex T hM i else 0)) +
          ((halfSimplex T).points l - ∑ i ∈ I, β i • (halfSimplex T).points i) := by abel
      _ = ∑ M ∈ F, α M • ∑ i ∈ I, β i •
            ((if hM : M.Nonempty then faceHalfVertex T hM i else 0) +
              ((halfSimplex T).points l - (halfSimplex T).points i)) := by
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            rw [← smul_add, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (smul_add ..).symm
      _ = ∑ M ∈ F, α M • (if hM : M.Nonempty then faceHalfVertex T hM l else 0) := by
            refine Finset.sum_congr rfl fun M hMF ↦ ?_
            have hM : M.Nonempty := hI.mono (Finset.mem_filter.1 hMF).2
            congr 1
            have hpt : ∀ i ∈ I, (if h : M.Nonempty then faceHalfVertex T h i else 0) +
                ((halfSimplex T).points l - (halfSimplex T).points i) =
                faceHalfVertex T hM l := fun i _ ↦ by
              rw [dite_eq_left hM, faceHalfVertex_def, faceHalfVertex_def, halfSimplex_points,
                halfSimplex_points, smul_add, smul_add, smul_add, smul_add]
              abel
            calc ∑ i ∈ I, β i • ((if h : M.Nonempty then faceHalfVertex T h i else 0) +
                  ((halfSimplex T).points l - (halfSimplex T).points i))
                = ∑ i ∈ I, β i • faceHalfVertex T hM l :=
                  Finset.sum_congr rfl fun i hi ↦ by rw [hpt i hi]
              _ = if h : M.Nonempty then faceHalfVertex T h l else 0 := by
                  rw [← Finset.sum_smul, hβ1, one_smul, dite_eq_left hM]
  rw [hkey]
  refine (convex_simplexSet T).sum_mem (fun M hMF ↦ hα0 M (Finset.mem_filter.1 hMF).2) hα1
    fun M hMF ↦ ?_
  have hM : M.Nonempty := hI.mono (Finset.mem_filter.1 hMF).2
  rw [dite_eq_left hM, faceHalfVertex_def, smul_add]
  have hcM_T : faceCircumcenter T hM ∈ simplexSet T := by
    rw [isCompletelyWellCentered_def] at hT
    have hmem := hT M hM
    rw [← (subCircumcenter_face_eq T hM
      (affineIndependent_sub (affineIndependent_univ T) (Finset.subset_univ M))).2] at hmem
    rw [← subSimplexSet_univ_eq T]
    exact subSimplexSet_mono T.points (Finset.subset_univ M) hmem
  exact (convex_simplexSet T) hcM_T (vertex_mem_simplexSet T l)
    (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_2212_11070
