module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.SubgroupTransport

import PaperLib.GroupTheory.Coxeter.IntersectingWalls

/-!
# Reflection-Subgroup Wall Transport and Dominance Separation

This module establishes the reflection-subgroup wall transport and negative-Gram wall separation
needed in Section 3 (`sec:well defined`) of Damian Osajda and Piotr Przytycki,
*"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `exists_chamber_in_reflectionSubgroup`: projecting an element `g₀ : W` onto a chamber `z : W₀` of
  a reflection subgroup `W₀ ≤ W` matching `g₀`'s left inversions in `W₀`.
* `wallSeparatesFromWall_reflectionSubgroup_iff`: wall separation `WallSeparatesFromWall` between
  reflections of `W₀` agrees with wall separation in `W` relative to `z`.
* `wallSeparatesFromWall_of_geometricForm_le_neg_one`: if `α ≠ β` are positive geometric roots
  with `M.geometricForm α.1 β.1 ≤ -1` and `s_α ∈ cs.leftInversions g`, then `s_α` separates `g`
  from `cs.wallEdges s_β`.
-/

@[expose] public section

namespace Papers.arxiv_2206_07804

section ReflectionSeparation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma reindex_length_eq {B B' G : Type*} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (e : B ≃ B') (x : G) :
    (cs.reindex e).length x = cs.length x := by
  apply le_antisymm
  · obtain ⟨ω, hω, hx⟩ := cs.exists_isReduced x
    subst hx
    have hprod : (cs.reindex e).wordProd (ω.map e) = cs.wordProd ω := by
      clear hω
      induction ω with
      | nil => simp
      | cons a l ih => simp [CoxeterSystem.wordProd_cons, ih]
    rw [hω.eq, ← List.length_map e, ← hprod]
    exact (cs.reindex e).length_wordProd_le (ω.map e)
  · obtain ⟨ω, hω, hx⟩ := (cs.reindex e).exists_isReduced x
    subst hx
    have hprod : cs.wordProd (ω.map e.symm) = (cs.reindex e).wordProd ω := by
      clear hω
      induction ω with
      | nil => simp
      | cons a l ih => simp [CoxeterSystem.wordProd_cons, ih]
    rw [hω.eq, ← List.length_map e.symm, ← hprod]
    exact cs.length_wordProd_le (ω.map e.symm)

/-- Projecting an element `g₀ : W` onto a chamber `z : W₀` of a reflection subgroup `W₀ ≤ W`
matching `g₀`'s left inversions in `W₀`. -/
lemma exists_chamber_in_reflectionSubgroup {W₀ : Subgroup W}
    (hW₀ : cs.IsReflectionSubgroup W₀) {n : ℕ} (e : Fin n ≃ cs.canonicalGenerators W₀)
    (g₀ : W) :
    let cs₀ := (cs.reflectionSubgroupSystem hW₀).reindex e.symm
    ∃ z : W₀, ∀ t : W₀, t ∈ cs₀.leftInversions z ↔ t.1 ∈ cs.leftInversions g₀ := by
  intro cs₀
  have hlen_eq : ∀ x : W₀,
      ((cs.reflectionSubgroupSystem hW₀).reindex e.symm).length x =
        (cs.reflectionSubgroupSystem hW₀).length x :=
    fun x ↦ reindex_length_eq (cs.reflectionSubgroupSystem hW₀) e.symm x
  have hsub_iff : ∀ (z : W₀) (t : W₀),
      t ∈ cs₀.leftInversions z ↔ t.1 ∈ cs.leftInversions z.1 := by
    intro z t
    have hmem : t.1 ∈ cs.subLeftInversions W₀ z.1 ↔ t.1 ∈ cs.leftInversions z.1 := by
      simp [cs.mem_subLeftInversions, t.2]
    rw [← hmem, cs.subLeftInversions_eq_image_reflectionSubgroupSystem hW₀ z,
      Subtype.val_injective.mem_set_image]
    simp only [cs₀, CoxeterSystem.mem_leftInversions]
    exact ⟨fun ⟨⟨w, i, hi⟩, hlt⟩ ↦ ⟨⟨w, e i, by simpa using hi⟩, by rwa [← hlen_eq, ← hlen_eq]⟩,
           fun ⟨⟨w, i, hi⟩, hlt⟩ ↦ ⟨⟨w, e.symm i, by simpa using hi⟩, by rwa [hlen_eq, hlen_eq]⟩⟩
  induction hn : cs.length g₀ using Nat.strong_induction_on generalizing g₀ with
  | _ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
    · rw [cs.length_eq_zero_iff.mp hn]
      exact ⟨1, fun t ↦ by simp⟩
    · have hg1 : g₀ ≠ 1 := fun h ↦ by rw [h, cs.length_one] at hn; omega
      obtain ⟨k, hk⟩ := cs.exists_rightDescent_of_ne_one hg1
      set y := g₀ * cs.simple k
      have hleny : cs.length y + 1 = cs.length g₀ := cs.isRightDescent_iff.mp hk
      obtain ⟨y₀, hy₀⟩ := ih (cs.length y) (by omega) y rfl
      set r_step := y * cs.simple k * y⁻¹
      have hr_refl : cs.IsReflection r_step := ⟨y, k, rfl⟩
      have hr_inv : r_step⁻¹ = r_step := by simp [r_step, mul_assoc]
      have hr_sq : r_step * r_step = 1 := by simp [r_step, mul_assoc]
      have hg₀_eq : g₀ = r_step * y := by
        simp [r_step, y, mul_assoc, cs.simple_mul_simple_self]
      have hdiff : ∀ t : W, t ∈ cs.leftInversions g₀ ↔
          (t ∈ cs.leftInversions y ↔ t ≠ r_step) := by
        intro t
        have hrw : cs.RightWeakLE y g₀ := by
          rw [cs.rightWeakLE_iff, show y⁻¹ * g₀ = cs.simple k by simp [y, mul_assoc],
            cs.length_simple]
          exact hleny
        have hstep_in : r_step ∈ cs.leftInversions g₀ := by
          rw [cs.mem_leftInversions]
          refine ⟨hr_refl, ?_⟩
          have : r_step * g₀ = y := by simp [r_step, y, mul_assoc]
          rw [this]; omega
        have hstep_not : r_step ∉ cs.leftInversions y := by
          rw [cs.mem_leftInversions]
          rintro ⟨_, hlt⟩
          have : r_step * y = g₀ := hg₀_eq.symm
          rw [this] at hlt; omega
        constructor
        · intro ht
          by_cases heq : t = r_step
          · subst heq; exact ⟨fun h ↦ absurd h hstep_not, fun h ↦ absurd rfl h⟩
          · refine ⟨fun _ ↦ heq, fun _ ↦ ?_⟩
            by_contra hny
            have hsep_t : cs.WallSeparatesVertices t y g₀ :=
              ⟨cs.isReflection_of_mem_leftInversions ht, by simp [hny, ht]⟩
            have hadj : cs.cayleyGraph.Adj y g₀ :=
              cs.cayleyGraph_adj.mpr ⟨k, by simp [y, mul_assoc, cs.simple_mul_simple_self]⟩
            have he_t := (cs.wallSeparatesVertices_of_adj_iff hadj).mp hsep_t
            have he_r : s(y, g₀) ∈ cs.wallEdges r_step :=
              cs.pair_mem_wallEdges_iff.mpr ⟨hr_refl, k,
                by simp [y, mul_assoc, cs.simple_mul_simple_self], rfl⟩
            exact heq (cs.eq_of_mem_wallEdges he_t he_r)
        · rintro ⟨_, h2⟩
          by_cases heq : t = r_step
          · subst heq; exact hstep_in
          · exact (cs.rightWeakLE_iff_leftInversions_subset.mp hrw) (h2 heq)
      by_cases hrW₀ : r_step ∈ W₀
      · let t_step : W₀ := ⟨r_step, hrW₀⟩
        refine ⟨t_step * y₀, fun t ↦ ?_⟩
        rw [hsub_iff (t_step * y₀) t, Subgroup.coe_mul]
        have h1 : t.1 ∈ cs.leftInversions (t_step.1 * y₀.1) ↔
            cs.WallSeparatesVertices t.1 1 (t_step.1 * y₀.1) :=
          cs.wallSeparatesVertices_one_iff.symm
        rw [h1]
        have hxor : cs.WallSeparatesVertices t.1 1 (t_step.1 * y₀.1) ↔
            (cs.WallSeparatesVertices t.1 1 t_step.1 ↔
              ¬ cs.WallSeparatesVertices t.1 t_step.1 (t_step.1 * y₀.1)) := by
          simp only [cs.wallSeparatesVertices_iff, cs.leftInversions_one,
            Set.mem_empty_iff_false, false_iff, not_not]
          by_cases htr : cs.IsReflection t.1
          · simp only [htr, true_and]; tauto
          · simp [htr]
        have hconj_sep : cs.WallSeparatesVertices t.1 t_step.1 (t_step.1 * y₀.1) ↔
            cs.WallSeparatesVertices (t_step.1 * t.1 * t_step.1⁻¹) 1 y₀.1 := by
          have h := cs.wallSeparatesVertices_mul_left_iff t_step.1
            (t_step.1 * t.1 * t_step.1⁻¹) 1 y₀.1
          have hinv : t_step.1 * (t_step.1 * t.1 * t_step.1⁻¹) * t_step.1⁻¹ = t.1 := by
            simp only [t_step, mul_assoc, hr_inv]
            rw [← mul_assoc r_step r_step, hr_sq, one_mul, mul_one]
          simpa [hinv, mul_one] using h
        have hcoe : (t_step * t * t_step⁻¹).1 = t_step.1 * t.1 * t_step.1⁻¹ := by simp
        rw [hxor, hconj_sep, cs.wallSeparatesVertices_one_iff, cs.wallSeparatesVertices_one_iff,
          ← hcoe, ← hsub_iff y₀ (t_step * t * t_step⁻¹), hy₀ (t_step * t * t_step⁻¹)]
        have hconj_step : cs.WallSeparatesVertices t.1 1 (t_step.1 * y) ↔
            (cs.WallSeparatesVertices t.1 1 t_step.1 ↔
              ¬ cs.WallSeparatesVertices (t_step.1 * t.1 * t_step.1⁻¹) 1 y) := by
          have hxor2 : cs.WallSeparatesVertices t.1 1 (t_step.1 * y) ↔
              (cs.WallSeparatesVertices t.1 1 t_step.1 ↔
                ¬ cs.WallSeparatesVertices t.1 t_step.1 (t_step.1 * y)) := by
            simp only [cs.wallSeparatesVertices_iff, cs.leftInversions_one,
              Set.mem_empty_iff_false, false_iff, not_not]
            by_cases htr : cs.IsReflection t.1
            · simp only [htr, true_and]; tauto
            · simp [htr]
          have hconj2 : cs.WallSeparatesVertices t.1 t_step.1 (t_step.1 * y) ↔
              cs.WallSeparatesVertices (t_step.1 * t.1 * t_step.1⁻¹) 1 y := by
            have h := cs.wallSeparatesVertices_mul_left_iff t_step.1
              (t_step.1 * t.1 * t_step.1⁻¹) 1 y
            have hinv : t_step.1 * (t_step.1 * t.1 * t_step.1⁻¹) * t_step.1⁻¹ = t.1 := by
              simp only [t_step, mul_assoc, hr_inv]
              rw [← mul_assoc r_step r_step, hr_sq, one_mul, mul_one]
            simpa [hinv, mul_one] using h
          rwa [hconj2] at hxor2
        have hgoal : t.1 ∈ cs.leftInversions g₀ ↔
            (t.1 ∈ cs.leftInversions t_step.1 ↔
              (t_step * t * t_step⁻¹).1 ∉ cs.leftInversions y) := by
          rw [hg₀_eq, ← cs.wallSeparatesVertices_one_iff, hconj_step,
            cs.wallSeparatesVertices_one_iff, cs.wallSeparatesVertices_one_iff]
          dsimp only [t_step]
          rfl
        exact hgoal.symm
      · refine ⟨y₀, fun t ↦ ?_⟩
        rw [hy₀ t, hdiff t.1]
        have hne : t.1 ≠ r_step := fun h ↦ hrW₀ (h ▸ t.2)
        tauto

/-- Wall separation `WallSeparatesFromWall` between reflections `q, r : W₀` in a reflection
subgroup `W₀ ≤ W` agrees with wall separation in `W` relative to any chamber `z : W₀` matching
`g₀`'s left inversions in `W₀`. -/
lemma wallSeparatesFromWall_reflectionSubgroup_iff {W₀ : Subgroup W}
    (hW₀ : cs.IsReflectionSubgroup W₀) {n : ℕ} (e : Fin n ≃ cs.canonicalGenerators W₀)
    {g₀ : W} {z : W₀} :
    let cs₀ := (cs.reflectionSubgroupSystem hW₀).reindex e.symm
    (∀ t : W₀, t ∈ cs₀.leftInversions z ↔ t.1 ∈ cs.leftInversions g₀) →
    ∀ {q r : W₀}, cs₀.IsReflection q → cs₀.IsReflection r →
      (cs.WallSeparatesFromWall q.1 g₀ r.1 ↔ cs₀.WallSeparatesFromWall q z r) := by
  intro cs₀ hz q r hq hr
  have hlen_eq : ∀ x : W₀,
      ((cs.reflectionSubgroupSystem hW₀).reindex e.symm).length x =
        (cs.reflectionSubgroupSystem hW₀).length x :=
    fun x ↦ reindex_length_eq (cs.reflectionSubgroupSystem hW₀) e.symm x
  have hsub_iff : ∀ (w t : W₀), t ∈ cs₀.leftInversions w ↔ t.1 ∈ cs.leftInversions w.1 := by
    intro w t
    have hmem : t.1 ∈ cs.subLeftInversions W₀ w.1 ↔ t.1 ∈ cs.leftInversions w.1 := by
      simp [cs.mem_subLeftInversions, t.2]
    rw [← hmem, cs.subLeftInversions_eq_image_reflectionSubgroupSystem hW₀ w,
      Subtype.val_injective.mem_set_image]
    simp only [cs₀, CoxeterSystem.mem_leftInversions]
    exact ⟨fun ⟨⟨u, i, hi⟩, hlt⟩ ↦ ⟨⟨u, e i, by simpa using hi⟩, by rwa [← hlen_eq, ← hlen_eq]⟩,
           fun ⟨⟨u, i, hi⟩, hlt⟩ ↦ ⟨⟨u, e.symm i, by simpa using hi⟩, by rwa [hlen_eq, hlen_eq]⟩⟩
  have h_one : ∀ {q₁ r₁ : W₀}, cs₀.IsReflection q₁ → cs₀.IsReflection r₁ →
      (cs.WallSeparatesFromWall q₁.1 1 r₁.1 ↔ cs₀.WallSeparatesFromWall q₁ 1 r₁) := by
    intro q₁ r₁ hq₁ hr₁
    have hq₁_W : cs.IsReflection q₁.1 := by
      obtain ⟨w, i, hi⟩ := hq₁
      exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ q₁).mp
        ⟨w, e i, by simpa [cs₀] using hi⟩
    have hr₁_W : cs.IsReflection r₁.1 := by
      obtain ⟨w, i, hi⟩ := hr₁
      exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ r₁).mp
        ⟨w, e i, by simpa [cs₀] using hi⟩
    have hqq : q₁.1 ∈ cs.leftInversions q₁.1 :=
      cs.mem_leftInversions.mpr
        ⟨hq₁_W, by simp [hq₁_W.mul_self, cs.length_one, hq₁_W.odd_length.pos]⟩
    constructor
    · intro hsep
      have hne : q₁ ≠ r₁ := fun h ↦ cs.wallSeparatesFromWall_ne hsep (congrArg Subtype.val h)
      refine ⟨hq₁, hr₁, fun edge hedge u hu ↦ ?_⟩
      rw [cs₀.wallSeparatesVertices_one_iff]
      induction edge using Sym2.ind with
      | _ a b =>
        obtain ⟨_, i, rfl, _⟩ := cs₀.pair_mem_wallEdges_iff.mp hedge
        have hab_sep := cs₀.wallSeparatesVertices_of_mem_wallEdges hedge
        have hnot_q_sep : ¬ cs₀.WallSeparatesVertices q₁ a (a * cs₀.simple i) := fun hqs ↦ by
          have hadj : cs₀.cayleyGraph.Adj a (a * cs₀.simple i) := cs₀.cayleyGraph_adj.mpr ⟨i, rfl⟩
          have hqe := (cs₀.wallSeparatesVertices_of_adj_iff hadj).mp hqs
          exact hne (cs₀.eq_of_mem_wallEdges hqe hedge)
        have h_imp : ∀ w : W₀, r₁ ∈ cs₀.leftInversions w → q₁ ∈ cs₀.leftInversions w := by
          intro w hrw
          rw [hsub_iff] at hrw ⊢
          let α := cs.reflectionOfPosRoot.symm ⟨r₁.1, hr₁_W⟩
          let β := cs.reflectionOfPosRoot.symm ⟨q₁.1, hq₁_W⟩
          have hα : (cs.reflectionOfPosRoot α).1 = r₁.1 := by simp [α]
          have hβ : (cs.reflectionOfPosRoot β).1 = q₁.1 := by simp [β]
          have hdom : cs.StrictDominates β.1 α.1 := by
            rw [← cs.wallSeparatesFromWall_one_iff_strictDominates, hα, hβ]
            exact hsep
          rw [← hβ, cs.mem_leftInversions_reflectionOfPosRoot_iff]
          rw [← hα, cs.mem_leftInversions_reflectionOfPosRoot_iff] at hrw
          exact (cs.dominates_iff_forall_mem_rootInversions β.2 α.2).mp hdom.1 w.1 hrw
        simp only [cs₀.wallSeparatesVertices_iff, hr₁, hq₁, true_and] at hab_sep hnot_q_sep
        have hqa : q₁ ∈ cs₀.leftInversions a := by
          by_cases hra : r₁ ∈ cs₀.leftInversions a
          · exact h_imp a hra
          · have hrb : r₁ ∈ cs₀.leftInversions (a * cs₀.simple i) := by
              by_contra hrb
              exact hra (hab_sep.mpr hrb)
            have hqb := h_imp (a * cs₀.simple i) hrb
            tauto
        have hqb : q₁ ∈ cs₀.leftInversions (a * cs₀.simple i) := by tauto
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    · intro hsep
      have hne : q₁.1 ≠ r₁.1 := fun h ↦ cs₀.wallSeparatesFromWall_ne hsep (Subtype.ext h)
      let α₀ := cs₀.reflectionOfPosRoot.symm ⟨r₁, hr₁⟩
      let β₀ := cs₀.reflectionOfPosRoot.symm ⟨q₁, hq₁⟩
      have hα₀ : (cs₀.reflectionOfPosRoot α₀).1 = r₁ := by simp [α₀]
      have hβ₀ : (cs₀.reflectionOfPosRoot β₀).1 = q₁ := by simp [β₀]
      have hdom₀ : cs₀.StrictDominates β₀.1 α₀.1 := by
        rw [← cs₀.wallSeparatesFromWall_one_iff_strictDominates, hα₀, hβ₀]
        exact hsep
      have hne₀ : β₀ ≠ α₀ := fun h ↦ hne (by
        have h1 : (cs₀.reflectionOfPosRoot β₀).1 = (cs₀.reflectionOfPosRoot α₀).1 :=
          congrArg (fun x ↦ (cs₀.reflectionOfPosRoot x).1) h
        rw [hβ₀, hα₀] at h1
        exact congrArg Subtype.val h1)
      have hnot_int₀ : ¬ cs₀.WallsIntersect q₁ r₁ := by
        rw [← hβ₀, ← hα₀, cs₀.wallsIntersect_iff_abs_geometricForm_lt_one β₀ α₀ hne₀]
        have hle1 := (cs₀.dominates_or_dominates_iff_one_le_geometricForm
          (cs₀.mem_posGeometricRoots.mp β₀.2).1
          (cs₀.mem_posGeometricRoots.mp α₀.2).1).mp (Or.inl hdom₀.1)
        set hform :=
          (CoxeterMatrix.reindex e.symm (cs.reflectionSubgroupMatrix W₀)).geometricForm
            β₀.1 α₀.1
        linarith [le_abs_self hform]
      have hinf₀ : ¬ (Subgroup.closure ({q₁, r₁} : Set W₀) : Set W₀).Finite := fun hfin ↦
        hnot_int₀ ((cs₀.wallsIntersect_iff_finite_closure hq₁ hr₁
          (fun h ↦ hne (congrArg Subtype.val h))).mpr hfin)
      have hinf_W : ¬ (Subgroup.closure ({q₁.1, r₁.1} : Set W) : Set W).Finite := by
        intro hfin
        apply hinf₀
        let f : Subgroup.closure ({q₁, r₁} : Set W₀) → Subgroup.closure ({q₁.1, r₁.1} : Set W) :=
          fun x ↦ ⟨x.1.1, Subgroup.closure_induction
            (p := fun y _ ↦ y.1 ∈ Subgroup.closure ({q₁.1, r₁.1} : Set W))
            (fun y hy ↦ by rcases hy with rfl | rfl <;> exact Subgroup.subset_closure (by simp))
            (Subgroup.one_mem _)
            (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
            (fun a _ ha ↦ Subgroup.inv_mem _ ha) x.2⟩
        have hinj : Function.Injective f := fun a b hab ↦
          Subtype.ext (Subtype.ext
            (congrArg (fun z : Subgroup.closure ({q₁.1, r₁.1} : Set W) ↦ z.1) hab))
        have hrange_fin : (Set.range (fun x ↦ (f x).1)).Finite :=
          hfin.subset (Set.range_subset_iff.mpr fun x ↦ (f x).2)
        have huniv_fin : (Set.univ : Set (Subgroup.closure ({q₁, r₁} : Set W₀))).Finite :=
          Set.Finite.of_finite_image (by simpa using hrange_fin)
            (fun a _ b _ hab ↦ hinj (Subtype.ext hab))
        exact Set.finite_univ_iff.mp huniv_fin
      have hnot_int_W : ¬ cs.WallsIntersect q₁.1 r₁.1 := fun hint ↦
        hinf_W ((cs.wallsIntersect_iff_finite_closure hq₁_W hr₁_W hne).mp hint)
      obtain ⟨e₀, he₀⟩ := cs₀.nonempty_wallEdges hr₁
      have hq_side : ∃ e₁ ∈ cs.wallEdges r₁.1, ∃ u₁ ∈ e₁, q₁.1 ∈ cs.leftInversions u₁ := by
        induction e₀ using Sym2.ind with
        | _ a b =>
          have ha_q0 : q₁ ∈ cs₀.leftInversions a := cs₀.wallSeparatesVertices_one_iff.mp
            (hsep.2.2 s(a, b) he₀ a (Sym2.mem_mk_left a b))
          have hb_q0 : q₁ ∈ cs₀.leftInversions b := cs₀.wallSeparatesVertices_one_iff.mp
            (hsep.2.2 s(a, b) he₀ b (Sym2.mem_mk_right a b))
          have ha_hs : a.1 ∈ cs.wallHalfSpace q₁.1 q₁.1 := by
            refine ⟨hq₁_W, ?_⟩
            simp [hqq, (hsub_iff a q₁).mp ha_q0]
          have hb_hs : b.1 ∈ cs.wallHalfSpace q₁.1 q₁.1 := by
            refine ⟨hq₁_W, ?_⟩
            simp [hqq, (hsub_iff b q₁).mp hb_q0]
          have hr_sep0 := cs₀.wallSeparatesVertices_of_mem_wallEdges he₀
          have hr_sep_W : cs.WallSeparatesVertices r₁.1 a.1 b.1 := by
            simp only [cs.wallSeparatesVertices_iff, hr₁_W, true_and, ← hsub_iff]
            exact hr_sep0.2
          obtain ⟨p, hp⟩ := (cs.reachable_cayleyGraph a.1 b.1).exists_walk_length_eq_dist
          have hex_edge : ∀ {x y : W} (w : cs.cayleyGraph.Walk x y),
              w.length = cs.cayleyGraph.dist x y → cs.WallSeparatesVertices r₁.1 x y →
              ∃ e₁ ∈ cs.wallEdges r₁.1, ∃ u₁ ∈ e₁,
                cs.cayleyGraph.dist x u₁ + cs.cayleyGraph.dist u₁ y = cs.cayleyGraph.dist x y := by
            intro x y w
            induction w with
            | nil => intro _ hsep_nil; simp at hsep_nil
            | @cons x m y hadj rest ih =>
              intro hlen hsep_xy
              by_cases hsep_xm : cs.WallSeparatesVertices r₁.1 x m
              · refine ⟨s(x, m), (cs.wallSeparatesVertices_of_adj_iff hadj).mp hsep_xm, x,
                  Sym2.mem_mk_left x m, ?_⟩
                simp
              · have hsep_my : cs.WallSeparatesVertices r₁.1 m y := by
                  simp only [cs.wallSeparatesVertices_iff, hr₁_W, true_and] at hsep_xy hsep_xm ⊢
                  tauto
                have hxm1 : cs.cayleyGraph.dist x m = 1 :=
                  (cs.cayleyGraph_dist_eq_length x m).trans (by
                    obtain ⟨i, rfl⟩ := cs.cayleyGraph_adj.mp hadj
                    simp [cs.length_simple])
                have hle_xy0 : cs.cayleyGraph.dist x y ≤
                    cs.cayleyGraph.dist x m + cs.cayleyGraph.dist m y := by
                  rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length,
                    cs.cayleyGraph_dist_eq_length, show x⁻¹ * y = (x⁻¹ * m) * (m⁻¹ * y) by group]
                  exact cs.length_mul_le _ _
                have hmy_le : cs.cayleyGraph.dist m y ≤ rest.length := SimpleGraph.dist_le rest
                simp only [SimpleGraph.Walk.length_cons] at hlen
                have hrest_eq : rest.length = cs.cayleyGraph.dist m y := by omega
                obtain ⟨e₁, he₁, u₁, hu₁, hdist⟩ := ih hrest_eq hsep_my
                refine ⟨e₁, he₁, u₁, hu₁, ?_⟩
                have hle_tri : cs.cayleyGraph.dist x u₁ ≤
                    cs.cayleyGraph.dist x m + cs.cayleyGraph.dist m u₁ := by
                  rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length,
                    cs.cayleyGraph_dist_eq_length, show x⁻¹ * u₁ = (x⁻¹ * m) * (m⁻¹ * u₁) by group]
                  exact cs.length_mul_le _ _
                have hle_xy : cs.cayleyGraph.dist x y ≤
                    cs.cayleyGraph.dist x u₁ + cs.cayleyGraph.dist u₁ y := by
                  rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length,
                    cs.cayleyGraph_dist_eq_length, show x⁻¹ * y = (x⁻¹ * u₁) * (u₁⁻¹ * y) by group]
                  exact cs.length_mul_le _ _
                omega
          obtain ⟨e₁, he₁, u₁, hu₁, hdist⟩ := hex_edge p hp hr_sep_W
          have hu₁_hs := cs.mem_wallHalfSpace_of_dist_add_dist_eq hdist ha_hs hb_hs
          exact ⟨e₁, he₁, u₁, hu₁, hu₁_hs.2.mpr hqq⟩
      obtain ⟨e₁, he₁, u₁, hu₁, hqu₁⟩ := hq_side
      have hall_hs : ∀ edge ∈ cs.wallEdges r₁.1, ∀ v ∈ edge, v ∈ cs.wallHalfSpace q₁.1 q₁.1 := by
        by_contra hno
        push Not at hno
        obtain ⟨e₂, he₂, v₂, hv₂, hv₂_not⟩ := hno
        apply hnot_int_W
        rw [cs.wallsIntersect_symm, cs.wallsIntersect_iff]
        refine ⟨hr₁_W, hq₁_W, hne.symm, ⟨e₂, he₂, fun v hv ↦ ?_⟩, ⟨e₁, he₁, fun v hv ↦ ?_⟩⟩
        · induction e₂ using Sym2.ind with
          | _ x y =>
            have hnot_sep : ¬ cs.WallSeparatesVertices q₁.1 x y := fun hqs ↦ by
              obtain ⟨_, i, rfl, _⟩ := cs.pair_mem_wallEdges_iff.mp he₂
              have hadj : cs.cayleyGraph.Adj x (x * cs.simple i) := cs.cayleyGraph_adj.mpr ⟨i, rfl⟩
              exact hne
                (cs.eq_of_mem_wallEdges ((cs.wallSeparatesVertices_of_adj_iff hadj).mp hqs) he₂)
            simp only [cs.mem_wallHalfSpace, hq₁_W, true_and, hqq, iff_true] at hv₂_not ⊢
            simp only [cs.wallSeparatesVertices_iff, hq₁_W, true_and] at hnot_sep
            rcases Sym2.mem_iff.mp hv₂ with hv₂_eq | hv₂_eq <;>
              rcases Sym2.mem_iff.mp hv with hv_eq | hv_eq <;>
              rw [hv₂_eq] at hv₂_not <;> rw [hv_eq] <;> tauto
        · induction e₁ using Sym2.ind with
          | _ x y =>
            have hnot_sep : ¬ cs.WallSeparatesVertices q₁.1 x y := fun hqs ↦ by
              obtain ⟨_, i, rfl, _⟩ := cs.pair_mem_wallEdges_iff.mp he₁
              have hadj : cs.cayleyGraph.Adj x (x * cs.simple i) := cs.cayleyGraph_adj.mpr ⟨i, rfl⟩
              exact hne
                (cs.eq_of_mem_wallEdges ((cs.wallSeparatesVertices_of_adj_iff hadj).mp hqs) he₁)
            simp only [cs.wallSeparatesVertices_iff, hq₁_W, true_and] at hnot_sep
            rcases Sym2.mem_iff.mp hu₁ with hu₁_eq | hu₁_eq <;>
              rcases Sym2.mem_iff.mp hv with hv_eq | hv_eq <;>
              rw [hu₁_eq] at hqu₁ <;> rw [hv_eq] <;> tauto
      refine ⟨hq₁_W, hr₁_W, fun edge hedge v hv ↦ ?_⟩
      rw [cs.wallSeparatesVertices_one_iff]
      exact (hall_hs edge hedge v hv).2.mpr hqq
  have hq_agree : q.1 ∈ cs.leftInversions g₀ ↔ q.1 ∈ cs.leftInversions z.1 := by
    rw [← hz q, hsub_iff z q]
  have hgz : cs.WallSeparatesFromWall q.1 g₀ r.1 ↔ cs.WallSeparatesFromWall q.1 z.1 r.1 := by
    simp only [cs.wallSeparatesFromWall_iff, cs.wallSeparatesVertices_iff, hq_agree]
  rw [hgz, cs.wallSeparatesFromWall_iff_inv_conj (g := z.1),
    cs₀.wallSeparatesFromWall_iff_inv_conj (g := z)]
  simpa [inv_inv] using h_one (hq.conj z⁻¹) (hr.conj z⁻¹)

/-- If `α ≠ β` are positive geometric roots with `M.geometricForm α.1 β.1 ≤ -1` and
`s_α ∈ cs.leftInversions g`, then `s_α` separates `g` from `cs.wallEdges s_β`. -/
lemma wallSeparatesFromWall_of_geometricForm_le_neg_one {g : W}
    {α β : cs.posGeometricRoots} (hne : α ≠ β)
    (hle : M.geometricForm α.1 β.1 ≤ -1)
    (hin : (cs.reflectionOfPosRoot α).1 ∈ cs.leftInversions g) :
    cs.WallSeparatesFromWall (cs.reflectionOfPosRoot α).1 g (cs.reflectionOfPosRoot β).1 := by
  set u := (cs.reflectionOfPosRoot α).1
  set w := (cs.reflectionOfPosRoot β).1
  have hu : cs.IsReflection u := (cs.reflectionOfPosRoot α).2
  have hw : cs.IsReflection w := (cs.reflectionOfPosRoot β).2
  have huw : u ≠ w := fun h ↦ hne (cs.reflectionOfPosRoot.injective (Subtype.ext h))
  have hdom : cs.Dominates (-α.1) β.1 :=
    (cs.dominates_iff_one_le_geometricForm_of_neg_pos
      (cs.neg_mem_negGeometricRoots_iff.mpr α.2) β.2).mpr
      (by rw [map_neg, LinearMap.neg_apply]; linarith)
  have hnot_both : ∀ x : W, w ∈ cs.leftInversions x → u ∉ cs.leftInversions x := by
    intro x hwx hux
    rw [cs.mem_leftInversions_reflectionOfPosRoot_iff] at hwx hux
    have hxβ := (cs.mem_rootInversions.mp hwx).2
    have hxα := (cs.mem_rootInversions.mp hux).2
    have hx_neg := hdom.2.2 x⁻¹ hxβ
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at hx_neg
    exact ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
      (cs.mem_negGeometricRoots.mp hxα).1).mp hx_neg) hxα
  refine ⟨hu, hw, fun edge hedge v hv ↦ ?_⟩
  rw [cs.wallSeparatesVertices_iff]
  refine ⟨hu, iff_of_true hin fun hvu ↦ ?_⟩
  induction edge using Sym2.ind with
  | _ a b =>
    have hw_sep := cs.wallSeparatesVertices_of_mem_wallEdges hedge
    have hu_not_sep : ¬ cs.WallSeparatesVertices u a b := fun hus ↦ by
      obtain ⟨_, i, rfl, _⟩ := cs.pair_mem_wallEdges_iff.mp hedge
      have hadj : cs.cayleyGraph.Adj a (a * cs.simple i) := cs.cayleyGraph_adj.mpr ⟨i, rfl⟩
      exact huw (cs.eq_of_mem_wallEdges ((cs.wallSeparatesVertices_of_adj_iff hadj).mp hus) hedge)
    simp only [cs.wallSeparatesVertices_iff, hw, hu, true_and] at hw_sep hu_not_sep
    rcases Sym2.mem_iff.mp hv with hv_eq | hv_eq
    · rw [hv_eq] at hvu
      have hua : u ∈ cs.leftInversions a := hvu
      have hub : u ∈ cs.leftInversions b := by tauto
      by_cases hwa : w ∈ cs.leftInversions a
      · exact hnot_both a hwa hua
      · exact hnot_both b (not_not.mp (hw_sep.not.mp hwa)) hub
    · rw [hv_eq] at hvu
      have hub : u ∈ cs.leftInversions b := hvu
      have hua : u ∈ cs.leftInversions a := by tauto
      by_cases hwa : w ∈ cs.leftInversions a
      · exact hnot_both a hwa hua
      · exact hnot_both b (not_not.mp (hw_sep.not.mp hwa)) hub

end ReflectionSeparation

end Papers.arxiv_2206_07804
