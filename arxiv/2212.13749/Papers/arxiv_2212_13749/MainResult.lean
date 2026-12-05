module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, "On a matching
   arrangement of a graph and LP-orientations of a matching polyhedron", arXiv:2212.13749,
   https://arxiv.org/abs/2212.13749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13749.Defs

/-!
# Matching Arrangements and LP-Orientations of Matching Polyhedra (Intrinsic Form)

This module formalizes the intrinsic `G.edgeSet → ℝ` statements and proofs of A. I. Bolotnikov,
*"On a matching arrangement of a graph and LP-orientations of a matching polyhedron"*
(`arXiv:2212.13749v1`), under standard Lean axioms. The enumerated `Fin n → ℝ` versions (for an
edge enumeration `N : G.edgeSet ≃ Fin n`) and concrete witnesses on `K₂` and `K₃` are proved in
`Papers.«arxiv-2212.13749».Enumerated`.

## Main Results

* `matchingArrangement_central`: the matching arrangement `MA(G)` is central.
* `edmonds_vertex_theorem`: Theorem 1 (`main.tex:71-72`) — the vertices of `G.matchingPolytope`
  are precisely the matching indicator vectors.
* `lpOrientationRegionMap_isRegion`: Main Theorem, Part 1 (`main.tex:88`) — for every
  LP-orientation `O` of `P(G)`, `F(O)` is a region of `MA(G)`.
* `lpOrientationToRegion_bijective`, `lpOrientationRegionEquiv`: Main Theorem, Part 2
  (`main.tex:89`) — `F : L(P(G)) → RG(MA(G))` is a bijection.
* `natCard_lpOrientation_eq_regionCount`,
  `natCard_lpOrientation_eq_neg_one_pow_mul_charPoly_eval_neg_one`: characteristic polynomial
  formula (`main.tex:40`) counting LP-orientations of `P(G)` via Zaslavsky's theorem.
-/

namespace Papers.arxiv_2212_13749

open HyperplaneArrangement Convex SimpleGraph

public section

/-! ### Private Auxiliary Lemmas -/

/-- For a linear hyperplane `H = mkOfDual hf 0`, two points outside `H` lie on the same side of
`H.toDualPair` if and only if `f` has the same strict sign on both points. -/
private lemma dualPair_same_side_iff_of_mkOfDual_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) {a b : V}
    (ha : a ∉ AffineHyperplane.mkOfDual hf 0) (hb : b ∉ AffineHyperplane.mkOfDual hf 0) :
    ((AffineHyperplane.mkOfDual hf 0).toDualPair.2 <
        (AffineHyperplane.mkOfDual hf 0).toDualPair.1 a ↔
      (AffineHyperplane.mkOfDual hf 0).toDualPair.2 <
        (AffineHyperplane.mkOfDual hf 0).toDualPair.1 b) ↔
      (0 < f a ↔ 0 < f b) := by
  have hfa : f a ≠ 0 := by simpa [AffineHyperplane.mem_mkOfDual_iff] using ha
  have hfb : f b ≠ 0 := by simpa [AffineHyperplane.mem_mkOfDual_iff] using hb
  set H := AffineHyperplane.mkOfDual hf 0 with hH_def
  have hmk : AffineHyperplane.mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2 =
      AffineHyperplane.mkOfDual hf 0 := by
    rw [← hH_def]; exact H.mkOfDual_toDualPair
  obtain ⟨u, hfu, hcu⟩ :=
    (AffineHyperplane.mkOfDual_eq_mkOfDual_iff H.toDualPair_fst_ne_zero hf _ _).mp hmk
  have hc0 : H.toDualPair.2 = 0 := by simpa using hcu
  have ha_eval : H.toDualPair.1 a = (u : ℝ) * f a := by
    rw [hfu]; simp [smul_eq_mul]
  have hb_eval : H.toDualPair.1 b = (u : ℝ) * f b := by
    rw [hfu]; simp [smul_eq_mul]
  rw [hc0, ha_eval, hb_eval]
  rcases lt_or_gt_of_ne u.ne_zero with hu_neg | hu_pos
  · have h1 : (0 < (u : ℝ) * f a) ↔ f a < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have h2 : (0 < (u : ℝ) * f b) ↔ f b < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [h1, h2]
    rcases lt_or_gt_of_ne hfa with ha' | ha' <;> rcases lt_or_gt_of_ne hfb with hb' | hb' <;>
      simp [ha', hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · have h1 : (0 < (u : ℝ) * f a) ↔ 0 < f a := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have h2 : (0 < (u : ℝ) * f b) ↔ 0 < f b := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [h1, h2]

/-- Uniform-sign formula for `f_α(1_{M₁}) - f_α(1_{M₂})` along a simple path or simple even cycle
`r` with `symmDiff M₁ M₂ = Finset.univ.image r`: the sign `±1` depends only on `M₁, M₂, r`, not
on the weight vector `α`. -/
private lemma linearFunctionalOfVec_matchingIndicator_sub_uniform {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r)
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : M₁ ∈ G.matchingFinsets) (hM₂ : M₂ ∈ G.matchingFinsets)
    (hsymm : symmDiff M₁ M₂ = Finset.univ.image r) :
    (∀ α : G.edgeSet → ℝ,
      linearFunctionalOfVec α (G.matchingIndicator M₁) -
        linearFunctionalOfVec α (G.matchingIndicator M₂) = alternatingFunctional G hr α) ∨
    (∀ α : G.edgeSet → ℝ,
      linearFunctionalOfVec α (G.matchingIndicator M₁) -
        linearFunctionalOfVec α (G.matchingIndicator M₂) = -alternatingFunctional G hr α) := by
  classical
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
  let rE : Fin k → G.edgeSet := fun i ↦ ⟨r i, hmem i⟩
  have hrE_inj : Function.Injective rE := fun i j h ↦ hinj (congrArg Subtype.val h)
  have hdiff : ∀ α : G.edgeSet → ℝ,
      linearFunctionalOfVec α (G.matchingIndicator M₁) -
        linearFunctionalOfVec α (G.matchingIndicator M₂) =
        ∑ i : Fin k, α (rE i) *
          (G.matchingIndicator M₁ (rE i) - G.matchingIndicator M₂ (rE i)) := by
    intro α
    rw [linearFunctionalOfVec_apply, linearFunctionalOfVec_apply, ← Finset.sum_sub_distrib]
    have hmul :
        ∑ e : G.edgeSet, (α e * G.matchingIndicator M₁ e - α e * G.matchingIndicator M₂ e) =
          ∑ e : G.edgeSet, α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← Finset.sum_image (f := fun e : G.edgeSet ↦
        α e * (G.matchingIndicator M₁ e - G.matchingIndicator M₂ e))
      (fun _ _ _ _ h ↦ hrE_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hnot : e.1 ∉ symmDiff M₁ M₂ := by
      rw [hsymm, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact he (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)
    rw [Finset.mem_symmDiff] at hnot
    simp only [matchingIndicator_apply]
    by_cases h1 : e.1 ∈ M₁ <;> by_cases h2 : e.1 ∈ M₂ <;> simp_all
  rcases alternating_sdiff_of_symmDiff_eq_image hr hM₁ hM₂ hsymm with hpos | hneg
  · left
    intro α
    rw [hdiff α, alternatingFunctional_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hpos i
    simp only [matchingIndicator_apply, rE]
    rcases Nat.even_or_odd i.1 with he | ho
    · have ha := Finset.mem_sdiff.mp (h1.mpr he)
      rw [he.neg_one_pow]; simp [ha.1, ha.2]
    · have hb := Finset.mem_sdiff.mp (h2.mpr ho)
      rw [ho.neg_one_pow]; simp [hb.1, hb.2]
  · right
    intro α
    rw [hdiff α, alternatingFunctional_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hneg i
    simp only [matchingIndicator_apply, rE]
    rcases Nat.even_or_odd i.1 with he | ho
    · have hb := Finset.mem_sdiff.mp (h2.mpr he)
      rw [he.neg_one_pow]; simp [hb.1, hb.2]
    · have ha := Finset.mem_sdiff.mp (h1.mpr ho)
      rw [ho.neg_one_pow]; simp [ha.1, ha.2]

/-- Exact positive sign for the even-index vs. odd-index matchings of a simple edge path or simple
even edge cycle `r`: `f_α(1_{evenM}) - f_α(1_{oddM}) = alternatingFunctional G hr α`. -/
private lemma linearFunctionalOfVec_evenM_sub_oddM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) (α : G.edgeSet → ℝ) :
    linearFunctionalOfVec α
        (G.matchingIndicator ((Finset.univ.filter fun i : Fin k ↦ Even i.1).image r)) -
      linearFunctionalOfVec α
        (G.matchingIndicator ((Finset.univ.filter fun i : Fin k ↦ Odd i.1).image r)) =
      alternatingFunctional G hr α := by
  classical
  set evenM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Even i.1).image r
  set oddM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Odd i.1).image r
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
  obtain ⟨_, _, _, hsymm⟩ := even_odd_matchings_of_path_or_cycle hr
  let rE : Fin k → G.edgeSet := fun i ↦ ⟨r i, hmem i⟩
  have hrE_inj : Function.Injective rE := fun i j h ↦ hinj (congrArg Subtype.val h)
  rw [linearFunctionalOfVec_apply, linearFunctionalOfVec_apply, ← Finset.sum_sub_distrib,
    alternatingFunctional_apply]
  have hmul :
      ∑ e : G.edgeSet, (α e * G.matchingIndicator evenM e - α e * G.matchingIndicator oddM e) =
        ∑ e : G.edgeSet, α e * (G.matchingIndicator evenM e - G.matchingIndicator oddM e) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  have hsub :
      ∑ e : G.edgeSet, α e * (G.matchingIndicator evenM e - G.matchingIndicator oddM e) =
        ∑ e ∈ Finset.univ.image rE,
          α e * (G.matchingIndicator evenM e - G.matchingIndicator oddM e) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hnot : e.1 ∉ symmDiff evenM oddM := by
      rw [hsymm, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact he (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)
    rw [Finset.mem_symmDiff] at hnot
    simp only [matchingIndicator_apply]
    by_cases h1 : e.1 ∈ evenM <;> by_cases h2 : e.1 ∈ oddM <;> simp_all
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hrE_inj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heven_iff : r i ∈ evenM ↔ Even i.1 := by
    simp only [evenM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ hinj hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  have hodd_iff : r i ∈ oddM ↔ Odd i.1 := by
    simp only [oddM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ hinj hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  simp only [matchingIndicator_apply, rE, heven_iff, hodd_iff]
  rcases Nat.even_or_odd i.1 with he | ho
  · rw [he.neg_one_pow]; simp [he, Nat.not_odd_iff_even.mpr he]
  · rw [ho.neg_one_pow]; simp [ho, Nat.not_even_iff_odd.mpr ho]

/-- Membership in the open sign chamber determined by a point `α`. -/
private lemma mem_openSignChamber_of_point_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (A : Finset (AffineHyperplane ℝ V)) (α β : V) :
    β ∈ openSignChamber A (fun H : ↥A ↦ decide (H.1.toDualPair.2 < H.1.toDualPair.1 α)) ↔
      β ∈ setAffineComplement A ∧
      ∀ H ∈ A, (H.toDualPair.2 < H.toDualPair.1 α ↔ H.toDualPair.2 < H.toDualPair.1 β) := by
  rw [mem_openSignChamber_iff]
  have hnot_mem : ∀ H ∈ A, ∀ x : V, x ∉ H ↔ H.toDualPair.1 x ≠ H.toDualPair.2 := by
    intro H _ x
    have h := H.affineHyperplaneSet_toDualPair
    have hmem : x ∈ H ↔ H.toDualPair.1 x = H.toDualPair.2 := by
      rw [← SetLike.mem_coe, ← h, mem_affineHyperplaneSet_iff]
    exact not_congr hmem
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [mem_setAffineComplement_iff]
      intro H hH
      rw [hnot_mem H hH β]
      have hH' := h ⟨H, hH⟩
      by_cases hlt : H.toDualPair.2 < H.toDualPair.1 α
      · simp only [decide_eq_true_eq.mpr hlt, ↓reduceIte] at hH'
        exact ne_of_gt hH'
      · simp only [decide_eq_false_iff_not.mpr hlt, Bool.false_eq_true, ↓reduceIte] at hH'
        exact ne_of_lt hH'
    · intro H hH
      have hH' := h ⟨H, hH⟩
      by_cases hlt : H.toDualPair.2 < H.toDualPair.1 α
      · simp only [decide_eq_true_eq.mpr hlt, ↓reduceIte] at hH'
        exact iff_of_true hlt hH'
      · simp only [decide_eq_false_iff_not.mpr hlt, Bool.false_eq_true, ↓reduceIte] at hH'
        exact iff_of_false hlt (not_lt.mpr hH'.le)
  · rintro ⟨hβ, hsame⟩ ⟨H, hH⟩
    have hβ_ne : H.toDualPair.1 β ≠ H.toDualPair.2 :=
      (hnot_mem H hH β).mp ((mem_setAffineComplement_iff.mp hβ) H hH)
    by_cases hlt : H.toDualPair.2 < H.toDualPair.1 α
    · simp only [decide_eq_true_eq.mpr hlt, ↓reduceIte]
      exact (hsame H hH).mp hlt
    · simp only [decide_eq_false_iff_not.mpr hlt, Bool.false_eq_true, ↓reduceIte]
      have hnotβ : ¬ H.toDualPair.2 < H.toDualPair.1 β := fun h ↦ hlt ((hsame H hH).mpr h)
      exact lt_of_le_of_ne (not_lt.mp hnotβ) hβ_ne

/-! ### Centrality and Edmonds' Vertex Theorem (Theorem 1) -/

section CentralAndEdmonds

variable {V : Type*}

/-- The intrinsic matching arrangement `MA(G)` is central: the origin `0` lies on every hyperplane
(Definitions 2 and 5 of `main.tex:47, 58-60`). -/
theorem matchingArrangement_central [Finite V] (G : SimpleGraph V) :
    IsCentralArrangement (matchingArrangement G) := by
  rw [isCentralArrangement_iff]
  refine ⟨0, fun H hH ↦ ?_⟩
  obtain ⟨_, _, hr, rfl⟩ := (mem_matchingArrangement_iff G).mp hH
  exact zero_mem_alternatingHyperplane G hr

/-- Theorem 1 (`main.tex:71-72`, Edmonds 1965), intrinsic form: the extreme points (vertices) of
the matching polyhedron `G.matchingPolytope` are precisely the matching indicator vectors. -/
theorem edmonds_vertex_theorem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.matchingPolytope.extremePoints ℝ = G.matchingIndicatorSet :=
  G.extremePoints_matchingPolytope

end CentralAndEdmonds

/-! ### Main Theorem (Theorem 2, `main.tex:80-104`) — Intrinsic Form -/

section MainTheoremIntrinsic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A weight vector `α : G.edgeSet → ℝ` lies in the complement of the matching arrangement `MA(G)`
if and only if `f_α` is admissible for `G.matchingPolytope` (`main.tex:99, 101, 103`). -/
theorem mem_setAffineComplement_matchingArrangement_iff {α : G.edgeSet → ℝ} :
    α ∈ setAffineComplement (matchingArrangement G) ↔
      IsAdmissibleLinearFunctional G.matchingPolytope (linearFunctionalOfVec α) := by
  rw [mem_setAffineComplement_iff, isAdmissibleLinearFunctional_iff]
  constructor
  · intro hcomp u v hadj heq
    obtain ⟨M₁, hM₁, M₂, hM₂, hu, hv, hcomp_diff⟩ :=
      (G.isAdjacentVertex_matchingPolytope_iff_exists).mp hadj
    subst hu; subst hv
    obtain ⟨k, r, hr, hrange⟩ := isMatchingDiffComponent_iff.mp hcomp_diff
    have hsymm : symmDiff M₁ M₂ = Finset.univ.image r := by
      ext e
      rw [← Finset.mem_coe, ← hrange, Set.mem_range, Finset.mem_image]
      simp
    have hnot : α ∉ alternatingHyperplane G hr :=
      hcomp _ ((mem_matchingArrangement_iff G).mpr ⟨k, r, hr, rfl⟩)
    rw [mem_alternatingHyperplane_iff] at hnot
    have hsub0 :
        linearFunctionalOfVec α (G.matchingIndicator M₁) -
          linearFunctionalOfVec α (G.matchingIndicator M₂) = 0 := sub_eq_zero.mpr heq
    rcases linearFunctionalOfVec_matchingIndicator_sub_uniform hr hM₁ hM₂ hsymm with hpos | hneg
    · exact hnot (by linarith [hpos α])
    · exact hnot (by linarith [hneg α])
  · intro hadm H hH hmem
    obtain ⟨k, r, hr, rfl⟩ := (mem_matchingArrangement_iff G).mp hH
    rw [mem_alternatingHyperplane_iff] at hmem
    let evenM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Even i.1).image r
    let oddM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Odd i.1).image r
    obtain ⟨hevenM, hoddM, _, hsymm⟩ := even_odd_matchings_of_path_or_cycle hr
    have hcomp_diff : G.IsMatchingDiffComponent (symmDiff evenM oddM) := by
      rw [isMatchingDiffComponent_iff]
      refine ⟨k, r, hr, ?_⟩
      ext e
      rw [Set.mem_range, Finset.mem_coe, hsymm, Finset.mem_image]
      simp
    have hadj : Convex.IsAdjacentVertex G.matchingPolytope
        (G.matchingIndicator evenM) (G.matchingIndicator oddM) :=
      (G.isAdjacentVertex_matchingPolytope_iff hevenM hoddM).mpr hcomp_diff
    have hdiff := linearFunctionalOfVec_evenM_sub_oddM hr α
    exact hadm hadj (sub_eq_zero.mp (hdiff.trans hmem))

/-- Two weight vectors `α, β` in the complement of `MA(G)` lie on the same side of every
hyperplane of `MA(G)` if and only if `f_α` and `f_β` induce the same LP-orientation of
`G.matchingPolytope` (`main.tex:96-101`). -/
theorem same_side_matchingArrangement_iff_inducedOrientation_eq {α β : G.edgeSet → ℝ}
    (hα : α ∈ setAffineComplement (matchingArrangement G))
    (hβ : β ∈ setAffineComplement (matchingArrangement G)) :
    (∀ H ∈ matchingArrangement G,
      H.toDualPair.2 < H.toDualPair.1 α ↔ H.toDualPair.2 < H.toDualPair.1 β) ↔
      inducedOrientation G.matchingPolytope (linearFunctionalOfVec α) =
        inducedOrientation G.matchingPolytope (linearFunctionalOfVec β) := by
  have hside_iff :
      (∀ H ∈ matchingArrangement G,
        H.toDualPair.2 < H.toDualPair.1 α ↔ H.toDualPair.2 < H.toDualPair.1 β) ↔
      ∀ (k : ℕ) (r : Fin k → Sym2 V) (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r),
        (0 < alternatingFunctional G hr α ↔ 0 < alternatingFunctional G hr β) := by
    constructor
    · intro h k r hr
      have hH : alternatingHyperplane G hr ∈ matchingArrangement G :=
        (mem_matchingArrangement_iff G).mpr ⟨k, r, hr, rfl⟩
      have hnotα : α ∉ AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0 := by
        rw [← alternatingHyperplane_def]; exact mem_setAffineComplement_iff.mp hα _ hH
      have hnotβ : β ∉ AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0 := by
        rw [← alternatingHyperplane_def]; exact mem_setAffineComplement_iff.mp hβ _ hH
      have hside := h _ hH
      rw [alternatingHyperplane_def] at hside
      exact (dualPair_same_side_iff_of_mkOfDual_zero
        (alternatingFunctional_ne_zero G hr) hnotα hnotβ).mp hside
    · intro h H hH
      obtain ⟨k, r, hr, rfl⟩ := (mem_matchingArrangement_iff G).mp hH
      have hnotα : α ∉ AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0 := by
        rw [← alternatingHyperplane_def]; exact mem_setAffineComplement_iff.mp hα _ hH
      have hnotβ : β ∉ AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0 := by
        rw [← alternatingHyperplane_def]; exact mem_setAffineComplement_iff.mp hβ _ hH
      rw [alternatingHyperplane_def]
      exact (dualPair_same_side_iff_of_mkOfDual_zero
        (alternatingFunctional_ne_zero G hr) hnotα hnotβ).mpr (h k r hr)
  rw [hside_iff]
  constructor
  · intro hsame
    funext u v
    apply propext
    simp only [inducedOrientation_apply]
    constructor <;> rintro ⟨hadj, hlt⟩ <;> refine ⟨hadj, ?_⟩
    · obtain ⟨M₁, hM₁, M₂, hM₂, hu, hv, hcomp_diff⟩ :=
        (G.isAdjacentVertex_matchingPolytope_iff_exists).mp hadj
      obtain ⟨k, r, hr, hrange⟩ := isMatchingDiffComponent_iff.mp hcomp_diff
      have hsymm : symmDiff M₁ M₂ = Finset.univ.image r := by
        ext e; rw [← Finset.mem_coe, ← hrange, Set.mem_range, Finset.mem_image]; simp
      have hH : alternatingHyperplane G hr ∈ matchingArrangement G :=
        (mem_matchingArrangement_iff G).mpr ⟨k, r, hr, rfl⟩
      have hfb_ne : alternatingFunctional G hr β ≠ 0 := by
        simpa [mem_alternatingHyperplane_iff] using mem_setAffineComplement_iff.mp hβ _ hH
      have hsign := hsame k r hr
      rw [← hu, ← hv] at hlt ⊢
      rcases linearFunctionalOfVec_matchingIndicator_sub_uniform hr hM₁ hM₂ hsymm with
        hpos | hneg
      · have ha_neg : alternatingFunctional G hr α < 0 := by linarith [hpos α]
        have hb_not_pos : ¬ 0 < alternatingFunctional G hr β := fun h ↦
          not_lt.mpr ha_neg.le (hsign.mpr h)
        have hb_neg : alternatingFunctional G hr β < 0 :=
          lt_of_le_of_ne (not_lt.mp hb_not_pos) hfb_ne
        linarith [hpos β]
      · have ha_pos : 0 < alternatingFunctional G hr α := by linarith [hneg α]
        have hb_pos : 0 < alternatingFunctional G hr β := hsign.mp ha_pos
        linarith [hneg β]
    · obtain ⟨M₁, hM₁, M₂, hM₂, hu, hv, hcomp_diff⟩ :=
        (G.isAdjacentVertex_matchingPolytope_iff_exists).mp hadj
      obtain ⟨k, r, hr, hrange⟩ := isMatchingDiffComponent_iff.mp hcomp_diff
      have hsymm : symmDiff M₁ M₂ = Finset.univ.image r := by
        ext e; rw [← Finset.mem_coe, ← hrange, Set.mem_range, Finset.mem_image]; simp
      have hH : alternatingHyperplane G hr ∈ matchingArrangement G :=
        (mem_matchingArrangement_iff G).mpr ⟨k, r, hr, rfl⟩
      have hfa_ne : alternatingFunctional G hr α ≠ 0 := by
        simpa [mem_alternatingHyperplane_iff] using mem_setAffineComplement_iff.mp hα _ hH
      have hsign := hsame k r hr
      rw [← hu, ← hv] at hlt ⊢
      rcases linearFunctionalOfVec_matchingIndicator_sub_uniform hr hM₁ hM₂ hsymm with
        hpos | hneg
      · have hb_neg : alternatingFunctional G hr β < 0 := by linarith [hpos β]
        have ha_not_pos : ¬ 0 < alternatingFunctional G hr α := fun h ↦
          not_lt.mpr hb_neg.le (hsign.mp h)
        have ha_neg : alternatingFunctional G hr α < 0 :=
          lt_of_le_of_ne (not_lt.mp ha_not_pos) hfa_ne
        linarith [hpos α]
      · have hb_pos : 0 < alternatingFunctional G hr β := by linarith [hneg β]
        have ha_pos : 0 < alternatingFunctional G hr α := hsign.mpr hb_pos
        linarith [hneg α]
  · intro heq k r hr
    let evenM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Even i.1).image r
    let oddM : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin k ↦ Odd i.1).image r
    obtain ⟨hevenM, hoddM, _, hsymm⟩ := even_odd_matchings_of_path_or_cycle hr
    have hcomp_diff : G.IsMatchingDiffComponent (symmDiff evenM oddM) := by
      rw [isMatchingDiffComponent_iff]
      refine ⟨k, r, hr, ?_⟩
      ext e; rw [Set.mem_range, Finset.mem_coe, hsymm, Finset.mem_image]; simp
    have hadj : Convex.IsAdjacentVertex G.matchingPolytope
        (G.matchingIndicator oddM) (G.matchingIndicator evenM) :=
      ((G.isAdjacentVertex_matchingPolytope_iff hevenM hoddM).mpr hcomp_diff).symm
    let u : G.matchingPolytope.extremePoints ℝ := ⟨G.matchingIndicator oddM, hadj.left_mem⟩
    let v : G.matchingPolytope.extremePoints ℝ := ⟨G.matchingIndicator evenM, hadj.right_mem⟩
    have huv :
        inducedOrientation G.matchingPolytope (linearFunctionalOfVec α) u v ↔
          inducedOrientation G.matchingPolytope (linearFunctionalOfVec β) u v := by
      rw [heq]
    simp only [inducedOrientation_apply, u, v, hadj, true_and] at huv
    have hα_diff : linearFunctionalOfVec α (G.matchingIndicator evenM) -
        linearFunctionalOfVec α (G.matchingIndicator oddM) = alternatingFunctional G hr α :=
      linearFunctionalOfVec_evenM_sub_oddM hr α
    have hβ_diff : linearFunctionalOfVec β (G.matchingIndicator evenM) -
        linearFunctionalOfVec β (G.matchingIndicator oddM) = alternatingFunctional G hr β :=
      linearFunctionalOfVec_evenM_sub_oddM hr β
    constructor
    · intro h
      have h1 : linearFunctionalOfVec α (G.matchingIndicator oddM) <
          linearFunctionalOfVec α (G.matchingIndicator evenM) := by linarith
      have h2 := huv.mp h1
      linarith
    · intro h
      have h1 : linearFunctionalOfVec β (G.matchingIndicator oddM) <
          linearFunctionalOfVec β (G.matchingIndicator evenM) := by linarith
      have h2 := huv.mpr h1
      linarith

/-- Every LP-orientation `O` of `G.matchingPolytope` has nonempty preimage `F(O)`. -/
theorem lpOrientationRegionMap_nonempty (O : LPOrientation G.matchingPolytope) :
    (lpOrientationRegionMap G O).Nonempty := by
  classical
  obtain ⟨φ, hadm, hO⟩ := isLPOrientation_iff.mp O.2
  refine ⟨fun e ↦ φ (Pi.single e 1), ?_⟩
  rw [mem_lpOrientationRegionMap_iff, linearFunctionalOfVec_basis_eq]
  exact ⟨hadm, hO⟩

/-- Main Theorem, Part 1 (`main.tex:88`), intrinsic form: for every LP-orientation `O` of
`G.matchingPolytope`, `F(O)` is a region of the matching arrangement `MA(G)`. -/
theorem lpOrientationRegionMap_isRegion (O : LPOrientation G.matchingPolytope) :
    IsRegion (matchingArrangement G) (lpOrientationRegionMap G O) := by
  obtain ⟨α₀, hα₀⟩ := lpOrientationRegionMap_nonempty G O
  have hα₀' := (mem_lpOrientationRegionMap_iff G).mp hα₀
  have hα₀_comp : α₀ ∈ setAffineComplement (matchingArrangement G) :=
    (mem_setAffineComplement_matchingArrangement_iff G).mpr hα₀'.1
  rw [isRegion_iff_exists_openSignChamber]
  refine ⟨fun H ↦ decide (H.1.toDualPair.2 < H.1.toDualPair.1 α₀), ⟨α₀, hα₀⟩, ?_⟩
  ext β
  rw [mem_openSignChamber_of_point_iff (matchingArrangement G) α₀ β,
    mem_lpOrientationRegionMap_iff]
  constructor
  · intro ⟨hβ_adm, hβ_O⟩
    have hβ_comp : β ∈ setAffineComplement (matchingArrangement G) :=
      (mem_setAffineComplement_matchingArrangement_iff G).mpr hβ_adm
    refine ⟨hβ_comp, (same_side_matchingArrangement_iff_inducedOrientation_eq G
      hα₀_comp hβ_comp).mpr ?_⟩
    rw [hα₀'.2, hβ_O]
  · rintro ⟨hβ_comp, hsame⟩
    refine ⟨(mem_setAffineComplement_matchingArrangement_iff G).mp hβ_comp, ?_⟩
    rw [← hα₀'.2]
    exact ((same_side_matchingArrangement_iff_inducedOrientation_eq G
      hα₀_comp hβ_comp).mp hsame).symm

/-- The map `F : L(P(G)) → RG(MA(G))` viewing each `F(O)` as a `Region` of `MA(G)`
(`main.tex:88-89`). -/
noncomputable def lpOrientationToRegion (O : LPOrientation G.matchingPolytope) :
    Region (matchingArrangement G) :=
  ⟨lpOrientationRegionMap G O, lpOrientationRegionMap_isRegion G O⟩

/-- Underlying set of `lpOrientationToRegion`. -/
@[simp]
theorem coe_lpOrientationToRegion (O : LPOrientation G.matchingPolytope) :
    (lpOrientationToRegion G O : Set (G.edgeSet → ℝ)) = lpOrientationRegionMap G O := by
  rfl

/-- Main Theorem, Part 2 (`main.tex:89`), intrinsic form: `F : L(P(G)) → RG(MA(G))` is a
bijection. -/
theorem lpOrientationToRegion_bijective :
    Function.Bijective (lpOrientationToRegion G) := by
  constructor
  · intro O₁ O₂ heq
    obtain ⟨α, hα⟩ := lpOrientationRegionMap_nonempty G O₁
    have hset : lpOrientationRegionMap G O₁ = lpOrientationRegionMap G O₂ := by
      simpa only [coe_lpOrientationToRegion] using congrArg SetLike.coe heq
    have hα₁ := (mem_lpOrientationRegionMap_iff G).mp hα
    have hα₂ := (mem_lpOrientationRegionMap_iff G).mp (hset ▸ hα)
    exact Subtype.ext (hα₁.2.symm.trans hα₂.2)
  · intro R
    obtain ⟨β, hβR⟩ := R.nonempty
    have hβ_comp : β ∈ setAffineComplement (matchingArrangement G) :=
      R.subset_setAffineComplement hβR
    have hβ_adm : IsAdmissibleLinearFunctional G.matchingPolytope (linearFunctionalOfVec β) :=
      (mem_setAffineComplement_matchingArrangement_iff G).mp hβ_comp
    let O : LPOrientation G.matchingPolytope :=
      ⟨inducedOrientation G.matchingPolytope (linearFunctionalOfVec β),
        isLPOrientation_iff.mpr ⟨linearFunctionalOfVec β, hβ_adm, rfl⟩⟩
    refine ⟨O, ?_⟩
    have hβO : β ∈ lpOrientationToRegion G O := by
      rw [← SetLike.mem_coe, coe_lpOrientationToRegion, mem_lpOrientationRegionMap_iff]
      exact ⟨hβ_adm, rfl⟩
    rw [eq_regionOfPoint_of_mem hβO, eq_regionOfPoint_of_mem hβR]

/-- Explicit equivalence `L(P(G)) ≃ RG(MA(G))` induced by `F` (Main Theorem, `main.tex:80-91`). -/
noncomputable def lpOrientationRegionEquiv :
    LPOrientation G.matchingPolytope ≃ Region (matchingArrangement G) :=
  Equiv.ofBijective (lpOrientationToRegion G) (lpOrientationToRegion_bijective G)

/-- Cardinality of `L(P(G))` equals the region count of `MA(G)` (`main.tex:40`). -/
theorem natCard_lpOrientation_eq_regionCount :
    Nat.card (LPOrientation G.matchingPolytope) = regionCount (matchingArrangement G) := by
  rw [regionCount_def]
  exact Nat.card_congr (lpOrientationRegionEquiv G)

/-- Characteristic polynomial formula for the number of LP-orientations of `P(G)` via Zaslavsky's
theorem (`main.tex:40`): `|L(P(G))| = (-1)^|E| * χ_{MA(G)}(-1)`. -/
theorem natCard_lpOrientation_eq_neg_one_pow_mul_charPoly_eval_neg_one :
    (Nat.card (LPOrientation G.matchingPolytope) : ℤ) =
      (-1) ^ Fintype.card G.edgeSet * (charPolySet (matchingArrangement G)).eval (-1) := by
  rw [natCard_lpOrientation_eq_regionCount G,
    regionCount_cast_eq_neg_one_pow_mul_eval_neg_one (matchingArrangement G),
    Module.finrank_pi ℝ]

end MainTheoremIntrinsic

end

end Papers.arxiv_2212_13749
