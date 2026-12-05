module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11177.SaturatedCoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Fine Dissociation and Purity of Iterable Critical Models (Section 6, Part I)

Formalizes fine dissociation and the vanishing of critical extra weight in Section 6 and Appendix
`apx:iter` (`iter.tex:24–191`) of Antoine Amarilli, *"Uniform Reliability for Unbounded
Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`), proved solely under standard Lean axioms:

## Main definitions

* `CriticalModel.fineDissoc`: fine dissociation of a critical model (**Definition 6.2**,
  `iter.tex:26–47`).

## Main results

* `CriticalModel.not_query_fineDissoc`: the fine dissociation of any critical model violates `Q`
  (**Claim 6.3**, `iter.tex:53–128`).
* `exists_nonIterable_of_criticalExtraWeight_pos`: if `Q.criticalExtraWeight > 0`, then `Q` admits
  a non-iterable critical model (**Claim 6.4**, `iter.tex:138–191`).
* `criticalExtraWeight_eq_zero_of_forall_iterable`: if all critical models of `Q` are iterable,
  then `Q.criticalExtraWeight = 0`.
-/

public section

namespace Papers.arxiv_2209_11177

section FineDissoc

variable {σ : Type} [DecidableEq σ]

/-! ### Definition 6.2 & Claim 6.3: Fine dissociation (`iter.tex:26–128`) -/

/-- **Definition 6.2** (`\label{def:finedissoc}`, `iter.tex:26–47`): the **fine dissociation** of a
critical model `M = (I, (u, v), F_L, F_R)`, obtained by creating fresh `u', v'`, copying
`leftIncidentFacts I u v \ {F_L}` with `u ↦ u'` and `rightIncidentFacts I u v \ {F_R}` with
`v ↦ v'`, copying `(u, v)` onto `(u, v')` and `(u', v)`, and removing `coveringFacts I u v`. -/
@[expose]
def CriticalModel.fineDissoc {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  let u' := M.uPrime
  let v' := M.vPrime
  (M.I \ coveringFacts M.I M.u M.v) ∪
  instantiateEdgeType M.edgeSig M.u v' ∪
  instantiateEdgeType M.edgeSig u' M.v ∪
  ((leftIncidentFacts M.I M.u M.v).erase M.FL).image (Fact.map (replaceConst M.u u')) ∪
  ((rightIncidentFacts M.I M.u M.v).erase M.FR).image (Fact.map (replaceConst M.v v'))

theorem CriticalModel.uv_lt_uPrime {Q : Query σ} (M : CriticalModel Q) :
    M.u < M.uPrime ∧ M.v < M.uPrime ∧ M.uPrime < M.vPrime :=
  ⟨lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom,
   lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom,
   by rw [M.vPrime_eq_uPrime_add_one]; omega⟩

theorem CriticalModel.dom_lt_uPrime {Q : Query σ} (M : CriticalModel Q) {x : ℕ}
    (hx : x ∈ dom M.I) : x < M.uPrime :=
  (lt_freshBase_of_mem_dom hx)

omit [DecidableEq σ] in
theorem map_replaceConst_uses {F : Fact σ} {a a' z : ℕ} (ha' : ¬ F.Uses a') :
    (F.map (replaceConst a a')).Uses z ↔
      (z = a' ∧ F.Uses a) ∨ (z ≠ a ∧ z ≠ a' ∧ F.Uses z) := by
  simp only [Fact.uses_iff, Fact.map_fst, Fact.map_snd, replaceConst_ite] at ha' ⊢
  by_cases h1 : F.fst = a <;> by_cases h2 : F.snd = a <;>
    by_cases hz1 : z = a <;> by_cases hz2 : z = a' <;> simp [h1, h2, hz1, hz2] at ha' ⊢ <;> omega

omit [DecidableEq σ] in
private theorem map_replaceConst_injOn {a a' : ℕ} {S : DBInstance σ}
    (hno : ∀ F ∈ S, ¬ F.Uses a') :
    ∀ F₁ ∈ S, ∀ F₂ ∈ S, F₁.map (replaceConst a a') = F₂.map (replaceConst a a') → F₁ = F₂ := by
  intro F₁ h₁ F₂ h₂ heq
  have hn1 := hno F₁ h₁
  have hn2 := hno F₂ h₂
  have hinj (x y : ℕ) (hx : x ≠ a') (hy : y ≠ a')
      (h : replaceConst a a' x = replaceConst a a' y) : x = y := by
    simp only [replaceConst_ite] at h
    split_ifs at h with hxa hya
    · exact hxa.trans hya.symm
    · exact absurd h.symm hy
    · exact absurd h hx
    · exact h
  cases F₁ with | mk r₁ x₁ y₁ =>
  cases F₂ with | mk r₂ x₂ y₂ =>
  simp only [Fact.map_mk, Fact.mk.injEq] at heq
  simp only [Fact.uses_mk, not_or] at hn1 hn2
  exact Fact.ext heq.1 (hinj x₁ x₂ (Ne.symm hn1.1) (Ne.symm hn2.1) heq.2.1)
    (hinj y₁ y₂ (Ne.symm hn1.2) (Ne.symm hn2.2) heq.2.2)

theorem CriticalModel.not_uses_prime {Q : Query σ} (M : CriticalModel Q) {F : Fact σ}
    (hF : F ∈ M.I) : ¬ F.Uses M.uPrime ∧ ¬ F.Uses M.vPrime :=
  ⟨fun h ↦ (lt_irrefl M.uPrime) (M.dom_lt_uPrime (mem_dom.mpr ⟨F, hF, h⟩)),
   fun h ↦ absurd (M.dom_lt_uPrime (mem_dom.mpr ⟨F, hF, h⟩)) (not_lt.mpr M.uv_lt_uPrime.2.2.le)⟩

theorem CriticalModel.fineDissoc_coveringFacts {Q : Query σ} (M : CriticalModel Q) :
    coveringFacts M.fineDissoc M.u M.vPrime = instantiateEdgeType M.edgeSig M.u M.vPrime ∧
    coveringFacts M.fineDissoc M.uPrime M.v = instantiateEdgeType M.edgeSig M.uPrime M.v ∧
    ¬ IsEdge M.fineDissoc M.u M.v ∧
    ¬ IsEdge M.fineDissoc M.u M.uPrime ∧
    ¬ IsEdge M.fineDissoc M.v M.vPrime ∧
    ¬ IsEdge M.fineDissoc M.uPrime M.vPrime ∧
    (∀ x, x ≠ M.u → x ≠ M.v → x ≠ M.uPrime → x ≠ M.vPrime →
      coveringFacts M.fineDissoc M.u x = coveringFacts (M.I.erase M.FR) M.u x ∧
      coveringFacts M.fineDissoc x M.v = coveringFacts (M.I.erase M.FL) x M.v ∧
      coveringFacts M.fineDissoc x M.vPrime =
        (coveringFacts (M.I.erase M.FR) x M.v).image (Fact.map (replaceConst M.v M.vPrime)) ∧
      coveringFacts M.fineDissoc M.uPrime x =
        (coveringFacts (M.I.erase M.FL) M.u x).image (Fact.map (replaceConst M.u M.uPrime))) := by
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have huv := M.uv_ne
  have memL {F} (hF : F ∈ ((leftIncidentFacts M.I M.u M.v).erase M.FL).image
      (Fact.map (replaceConst M.u M.uPrime))) :
      ∃ G ∈ (leftIncidentFacts M.I M.u M.v).erase M.FL,
        F = G.map (replaceConst M.u M.uPrime) ∧ F.Uses M.uPrime ∧
        ¬ F.Uses M.u ∧ ¬ F.Uses M.v ∧ ¬ F.Uses M.vPrime := by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hne, hGL⟩ := Finset.mem_erase.mp hG
    obtain ⟨hGI, hGu, hGv⟩ := mem_leftIncidentFacts.mp hGL
    obtain ⟨hnu', hnv'⟩ := M.not_uses_prime hGI
    refine ⟨G, hG, rfl, ?_, ?_, ?_, ?_⟩ <;> rw [map_replaceConst_uses hnu']
    · exact Or.inl ⟨rfl, hGu⟩
    · have : M.u ≠ M.uPrime := hu.ne; tauto
    · have : M.v ≠ M.uPrime := hv.ne; tauto
    · have : M.vPrime ≠ M.uPrime := huv'.ne'; tauto
  have memR {F} (hF : F ∈ ((rightIncidentFacts M.I M.u M.v).erase M.FR).image
      (Fact.map (replaceConst M.v M.vPrime))) :
      ∃ G ∈ (rightIncidentFacts M.I M.u M.v).erase M.FR,
        F = G.map (replaceConst M.v M.vPrime) ∧ F.Uses M.vPrime ∧
        ¬ F.Uses M.u ∧ ¬ F.Uses M.v ∧ ¬ F.Uses M.uPrime := by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hne, hGR⟩ := Finset.mem_erase.mp hG
    obtain ⟨hGI, hGv, hGu⟩ := mem_rightIncidentFacts.mp hGR
    obtain ⟨hnu', hnv'⟩ := M.not_uses_prime hGI
    refine ⟨G, hG, rfl, ?_, ?_, ?_, ?_⟩ <;> rw [map_replaceConst_uses hnv']
    · exact Or.inl ⟨rfl, hGv⟩
    · have : M.u ≠ M.vPrime := (hu.trans huv').ne; tauto
    · have : M.v ≠ M.vPrime := (hv.trans huv').ne; tauto
    · have : M.uPrime ≠ M.vPrime := huv'.ne; tauto
  have noPair {a b : ℕ} (hab : a ≠ b)
      (h : ∀ F ∈ M.fineDissoc, ¬ (F.Uses a ∧ F.Uses b)) : ¬ IsEdge M.fineDissoc a b := by
    rintro ⟨_, F, hF⟩
    obtain ⟨hFi, ha, hb⟩ := (mem_coveringFacts_iff_uses hab).mp hF
    exact h F hFi ⟨ha, hb⟩
  have h1 : coveringFacts M.fineDissoc M.u M.vPrime =
      instantiateEdgeType M.edgeSig M.u M.vPrime := by
    ext F
    rw [mem_coveringFacts_iff_uses (by omega)]
    constructor
    · rintro ⟨hFi, hFu, hFv'⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · exact absurd hFv' (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).2
      · exact h1
      · have := (mem_instantiateEdgeType_uses h2 M.vPrime).mp hFv'; omega
      · exact absurd hFv' (memL h3).choose_spec.2.2.2.2.2
      · exact absurd hFu (memR h4).choose_spec.2.2.2.1
    · intro hF
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hF))),
        (mem_instantiateEdgeType_uses hF M.u).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hF M.vPrime).mpr (Or.inr rfl)⟩
  have h2 : coveringFacts M.fineDissoc M.uPrime M.v =
      instantiateEdgeType M.edgeSig M.uPrime M.v := by
    ext F
    rw [mem_coveringFacts_iff_uses (by omega)]
    constructor
    · rintro ⟨hFi, hFu', hFv⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · exact absurd hFu' (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1
      · have := (mem_instantiateEdgeType_uses h1 M.uPrime).mp hFu'; omega
      · exact h2
      · exact absurd hFv (memL h3).choose_spec.2.2.2.2.1
      · exact absurd hFu' (memR h4).choose_spec.2.2.2.2.2
    · intro hF
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hF)),
        (mem_instantiateEdgeType_uses hF M.uPrime).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hF M.v).mpr (Or.inr rfl)⟩
  refine ⟨h1, h2, noPair huv ?_, noPair hu.ne ?_, noPair (hv.trans huv').ne ?_, noPair huv'.ne ?_,
    fun x hxu hxv hxu' hxv' ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro F hFi ⟨ha, hb⟩
    simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
    rcases hFi with (((h0 | h1) | h2) | h3) | h4
    · obtain ⟨hFI, hnc⟩ := Finset.mem_sdiff.mp h0
      exact hnc ((mem_coveringFacts_iff_uses huv).mpr ⟨hFI, ha, hb⟩)
    · have := (mem_instantiateEdgeType_uses h1 M.v).mp hb; omega
    · have := (mem_instantiateEdgeType_uses h2 M.u).mp ha; omega
    · exact (memL h3).choose_spec.2.2.2.1 ha
    · exact (memR h4).choose_spec.2.2.2.1 ha
  · rintro F hFi ⟨ha, hb⟩
    simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
    rcases hFi with (((h0 | h1) | h2) | h3) | h4
    · exact (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1 hb
    · have := (mem_instantiateEdgeType_uses h1 M.uPrime).mp hb; omega
    · have := (mem_instantiateEdgeType_uses h2 M.u).mp ha; omega
    · exact (memL h3).choose_spec.2.2.2.1 ha
    · exact (memR h4).choose_spec.2.2.2.1 ha
  · rintro F hFi ⟨ha, hb⟩
    simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
    rcases hFi with (((h0 | h1) | h2) | h3) | h4
    · exact (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).2 hb
    · have := (mem_instantiateEdgeType_uses h1 M.v).mp ha; omega
    · have := (mem_instantiateEdgeType_uses h2 M.vPrime).mp hb; omega
    · exact (memL h3).choose_spec.2.2.2.2.1 ha
    · exact (memR h4).choose_spec.2.2.2.2.1 ha
  · rintro F hFi ⟨ha, hb⟩
    simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
    rcases hFi with (((h0 | h1) | h2) | h3) | h4
    · exact (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1 ha
    · have := (mem_instantiateEdgeType_uses h1 M.uPrime).mp ha; omega
    · have := (mem_instantiateEdgeType_uses h2 M.vPrime).mp hb; omega
    · exact (memL h3).choose_spec.2.2.2.2.2 hb
    · exact (memR h4).choose_spec.2.2.2.2.2 ha
  · ext F
    rw [mem_coveringFacts_iff_uses hxu.symm, mem_coveringFacts_iff_uses hxu.symm]
    constructor
    · rintro ⟨hFi, hFu, hFx⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · have hFI := (Finset.mem_sdiff.mp h0).1
        refine ⟨Finset.mem_erase.mpr ⟨fun r ↦ ?_, hFI⟩, hFu, hFx⟩
        exact (mem_rightIncidentFacts.mp (r ▸ M.FR_mem)).2.2 hFu
      · rcases (mem_instantiateEdgeType_uses h1 x).mp hFx with rfl | rfl
        · exact absurd rfl hxu
        · exact absurd rfl hxv'
      · have := (mem_instantiateEdgeType_uses h2 M.u).mp hFu; omega
      · exact absurd hFu (memL h3).choose_spec.2.2.2.1
      · exact absurd hFu (memR h4).choose_spec.2.2.2.1
    · rintro ⟨hFe, hFu, hFx⟩
      have hFI := (Finset.mem_erase.mp hFe).2
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFI, fun hc ↦ ?_⟩)))), hFu, hFx⟩
      rcases (coveringFacts_uses_iff hc x).mp hFx with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
  · ext F
    rw [mem_coveringFacts_iff_uses hxv, mem_coveringFacts_iff_uses hxv]
    constructor
    · rintro ⟨hFi, hFx, hFv⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · have hFI := (Finset.mem_sdiff.mp h0).1
        refine ⟨Finset.mem_erase.mpr ⟨fun r ↦ ?_, hFI⟩, hFx, hFv⟩
        exact (mem_leftIncidentFacts.mp (r ▸ M.FL_mem)).2.2 hFv
      · have := (mem_instantiateEdgeType_uses h1 M.v).mp hFv; omega
      · rcases (mem_instantiateEdgeType_uses h2 x).mp hFx with rfl | rfl
        · exact absurd rfl hxu'
        · exact absurd rfl hxv
      · exact absurd hFv (memL h3).choose_spec.2.2.2.2.1
      · exact absurd hFv (memR h4).choose_spec.2.2.2.2.1
    · rintro ⟨hFe, hFx, hFv⟩
      have hFI := (Finset.mem_erase.mp hFe).2
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFI, fun hc ↦ ?_⟩)))), hFx, hFv⟩
      rcases (coveringFacts_uses_iff hc x).mp hFx with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
  · ext F
    rw [mem_coveringFacts_iff_uses hxv', Finset.mem_image]
    constructor
    · rintro ⟨hFi, hFx, hFv'⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · exact absurd hFv' (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).2
      · rcases (mem_instantiateEdgeType_uses h1 x).mp hFx with rfl | rfl
        · exact absurd rfl hxu
        · exact absurd rfl hxv'
      · have := (mem_instantiateEdgeType_uses h2 M.vPrime).mp hFv'; omega
      · exact absurd hFv' (memL h3).choose_spec.2.2.2.2.2
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp h4
        obtain ⟨hGne, hGR⟩ := Finset.mem_erase.mp hG
        obtain ⟨hGI, hGv, _⟩ := mem_rightIncidentFacts.mp hGR
        have hGx : G.Uses x := by
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).2).mp hFx with
            ⟨rfl, _⟩ | ⟨_, _, hx⟩
          · exact absurd rfl hxv'
          · exact hx
        exact ⟨G, (mem_coveringFacts_iff_uses hxv).mpr
          ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hGx, hGv⟩, rfl⟩
    · rintro ⟨G, hGc, rfl⟩
      obtain ⟨hGe, hGx, hGv⟩ := (mem_coveringFacts_iff_uses hxv).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      have hnv' := (M.not_uses_prime hGI).2
      have hGu : ¬ G.Uses M.u := fun hu' ↦ by
        rcases (coveringFacts_uses_iff
          ((mem_coveringFacts_iff_uses hxv).mpr ⟨hGI, hGx, hGv⟩) M.u).mp hu' with heq | heq
        · exact hxu heq.symm
        · exact huv heq
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hGne, mem_rightIncidentFacts.mpr ⟨hGI, hGv, hGu⟩⟩)),
        (map_replaceConst_uses hnv').mpr (Or.inr ⟨hxv, hxv', hGx⟩),
        (map_replaceConst_uses hnv').mpr (Or.inl ⟨rfl, hGv⟩)⟩
  · ext F
    rw [mem_coveringFacts_iff_uses hxu'.symm, Finset.mem_image]
    constructor
    · rintro ⟨hFi, hFu', hFx⟩
      simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | h1) | h2) | h3) | h4
      · exact absurd hFu' (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1
      · have := (mem_instantiateEdgeType_uses h1 M.uPrime).mp hFu'; omega
      · rcases (mem_instantiateEdgeType_uses h2 x).mp hFx with rfl | rfl
        · exact absurd rfl hxu'
        · exact absurd rfl hxv
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp h3
        obtain ⟨hGne, hGL⟩ := Finset.mem_erase.mp hG
        obtain ⟨hGI, hGu, _⟩ := mem_leftIncidentFacts.mp hGL
        have hGx : G.Uses x := by
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).1).mp hFx with
            ⟨rfl, _⟩ | ⟨_, _, hx⟩
          · exact absurd rfl hxu'
          · exact hx
        exact ⟨G, (mem_coveringFacts_iff_uses hxu.symm).mpr
          ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hGu, hGx⟩, rfl⟩
      · exact absurd hFu' (memR h4).choose_spec.2.2.2.2.2
    · rintro ⟨G, hGc, rfl⟩
      obtain ⟨hGe, hGu, hGx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      have hnu' := (M.not_uses_prime hGI).1
      have hGv : ¬ G.Uses M.v := fun hv' ↦ by
        rcases (coveringFacts_uses_iff
          ((mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hGI, hGu, hGx⟩) M.v).mp hv' with heq | heq
        · exact huv.symm heq
        · exact hxv heq.symm
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hGne, mem_leftIncidentFacts.mpr ⟨hGI, hGu, hGv⟩⟩))),
        (map_replaceConst_uses hnu').mpr (Or.inl ⟨rfl, hGu⟩),
        (map_replaceConst_uses hnu').mpr (Or.inr ⟨hxu, hxu', hGx⟩)⟩

theorem edgeType_image_replace_right {J : DBInstance σ} {x v v' : ℕ}
    (hxv : x ≠ v) (hxv' : x ≠ v') (_hvv' : v ≠ v') :
    ∀ lbl, lbl ∈ edgeType ((coveringFacts J x v).image (Fact.map (replaceConst v v'))) x v' ↔
      lbl ∈ edgeType J x v := by
  intro ⟨R, b⟩
  rw [mem_edgeType, and_iff_right hxv', mem_edgeType, and_iff_right hxv]
  cases b <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Finset.mem_image,
    mem_coveringFacts, Fact.ext_iff, Fact.map_rel, Fact.map_fst, Fact.map_snd]
  · constructor
    · rintro ⟨⟨r, c, d⟩, ⟨_, hGJ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, h1, h2⟩
      · simp only [replaceConst_self] at h2; exact absurd h2 hxv'.symm
      · exact hGJ
    · intro hGJ
      exact ⟨⟨R, v, x⟩, ⟨hxv, hGJ, Or.inr ⟨rfl, rfl⟩⟩, rfl,
        by simp, by simp [replaceConst_of_ne hxv]⟩
  · constructor
    · rintro ⟨⟨r, c, d⟩, ⟨_, hGJ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, h1, h2⟩
      · exact hGJ
      · simp only [replaceConst_self] at h1; exact absurd h1 hxv'.symm
    · intro hGJ
      exact ⟨⟨R, x, v⟩, ⟨hxv, hGJ, Or.inl ⟨rfl, rfl⟩⟩, rfl,
        by simp [replaceConst_of_ne hxv], by simp⟩

theorem edgeType_image_replace_left {J : DBInstance σ} {u u' x : ℕ}
    (hux : u ≠ x) (hu'x : u' ≠ x) (_huu' : u ≠ u') :
    ∀ lbl, lbl ∈ edgeType ((coveringFacts J u x).image (Fact.map (replaceConst u u'))) u' x ↔
      lbl ∈ edgeType J u x := by
  intro ⟨R, b⟩
  rw [mem_edgeType, and_iff_right hu'x, mem_edgeType, and_iff_right hux]
  cases b <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Finset.mem_image,
    mem_coveringFacts, Fact.ext_iff, Fact.map_rel, Fact.map_fst, Fact.map_snd]
  · constructor
    · rintro ⟨⟨r, c, d⟩, ⟨_, hGJ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, h1, h2⟩
      · simp only [replaceConst_self] at h1; exact absurd h1 hu'x
      · exact hGJ
    · intro hGJ
      exact ⟨⟨R, x, u⟩, ⟨hux, hGJ, Or.inr ⟨rfl, rfl⟩⟩, rfl,
        by simp [replaceConst_of_ne hux.symm], by simp⟩
  · constructor
    · rintro ⟨⟨r, c, d⟩, ⟨_, hGJ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, h1, h2⟩
      · exact hGJ
      · simp only [replaceConst_self] at h2; exact absurd h2 hu'x
    · intro hGJ
      exact ⟨⟨R, u, x⟩, ⟨hux, hGJ, Or.inl ⟨rfl, rfl⟩⟩, rfl,
        by simp, by simp [replaceConst_of_ne hux.symm]⟩

private theorem mem_edgeType_iff_covering {I : DBInstance σ} {a b : ℕ} (h : a ≠ b)
    (lbl : σ × Bool) : lbl ∈ edgeType I a b ↔ mkEdgeFact lbl a b ∈ coveringFacts I a b := by
  rw [mem_edgeType, and_iff_right h, mem_coveringFacts, and_iff_right h]
  rcases lbl with ⟨R, _ | _⟩ <;> simp

theorem edgeType_eq_of_coveringFacts_eq {I₁ I₂ : DBInstance σ} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hcov : ∀ lbl : σ × Bool,
      mkEdgeFact lbl a₁ b₁ ∈ coveringFacts I₁ a₁ b₁ ↔
      mkEdgeFact lbl a₂ b₂ ∈ coveringFacts I₂ a₂ b₂) :
    edgeType I₁ a₁ b₁ = edgeType I₂ a₂ b₂ := by
  ext ⟨R, b⟩
  specialize hcov (R, b)
  rw [mem_edgeType, and_iff_right h1, mem_edgeType, and_iff_right h2]
  cases b <;> simp only [mkEdgeFact_true, mkEdgeFact_false,
    mem_coveringFacts] at hcov ⊢ <;> tauto

theorem edgeType_of_coveringFacts_eq_instantiate {I : DBInstance σ} {τ : Finset (σ × Bool)}
    {a b : ℕ}
    (h : a ≠ b) (hc : coveringFacts I a b = instantiateEdgeType τ a b) :
    edgeType I a b = τ := by
  refine (edgeType_eq_of_coveringFacts_eq h h fun ⟨R, d⟩ ↦ ?_).trans
    (edgeType_instantiateEdgeType (τ := τ) h)
  rw [hc]; cases d <;> simp [mem_coveringFacts, h]

private theorem CriticalModel.erase_FR_subcritical {Q : Query σ} (M : CriticalModel Q) :
    let J := M.I.erase M.FR
    edgeType J M.u M.v = M.edgeSig ∧
    (extraWeight J M.u M.v < Q.criticalExtraWeight ∨
      (extraWeight J M.u M.v = Q.criticalExtraWeight ∧
        LexLt (lexWeight J M.u M.v) Q.criticalLexWeight)) := by
  intro J
  have hFR_inc := mem_rightIncidentFacts.mp M.FR_mem
  have hcov_sub : coveringFacts M.I M.u M.v ⊆ J := fun F hF ↦
    Finset.mem_erase.mpr ⟨fun r ↦ hFR_inc.2.2
      ((mem_coveringFacts_iff_uses M.uv_ne).mp (r ▸ hF)).2.1, coveringFacts_subset _ _ _ hF⟩
  have htype : edgeType J M.u M.v = M.edgeSig := by
    ext ⟨R, b⟩
    rw [mem_edgeType, and_iff_right M.uv_ne, M.edgeSig_eq_edgeType,
      mem_edgeType, and_iff_right M.uv_ne]
    cases b <;> simp only [mkEdgeFact_true, mkEdgeFact_false]
    · exact ⟨fun h ↦ (Finset.mem_erase.mp h).2,
        fun h ↦ hcov_sub (mem_coveringFacts.mpr ⟨M.uv_ne, h, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨fun h ↦ (Finset.mem_erase.mp h).2,
        fun h ↦ hcov_sub (mem_coveringFacts.mpr ⟨M.uv_ne, h, Or.inl ⟨rfl, rfl⟩⟩)⟩
  obtain ⟨_, hstep2⟩ := subinstance_weight_step M.tight.1.1 M.clean (Finset.erase_subset M.FR M.I)
  obtain ⟨_, hstep_ex, hstep3⟩ := hstep2 hcov_sub
  refine ⟨htype, ?_⟩
  by_cases hex : extraFacts M.I M.u M.v ⊆ J
  · obtain ⟨hξJ, hstep_cp, _⟩ := hstep3 hex
    have hncp : ¬ copyFacts M.I M.u M.v ⊆ J := fun hcp ↦ by
      have hinc_eq := (hstep3 hex).2.2 hcp |>.2.1
      have hmem : M.FR ∈ incidentFacts J M.u M.v :=
        hinc_eq.symm ▸ Finset.mem_union_right _ M.FR_mem
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact (Finset.notMem_erase M.FR M.I) (mem_leftIncidentFacts.mp hL).1
      · exact (Finset.notMem_erase M.FR M.I) (mem_rightIncidentFacts.mp hR).1
    exact Or.inr ⟨hξJ.trans M.extraWeight_eq, M.lexWeight_eq ▸ hstep_cp hncp⟩
  · exact Or.inl (M.extraWeight_eq ▸ hstep_ex hex)

private theorem CriticalModel.erase_FL_subcritical {Q : Query σ} (M : CriticalModel Q) :
    let J := M.I.erase M.FL
    edgeType J M.u M.v = M.edgeSig ∧
    (extraWeight J M.u M.v < Q.criticalExtraWeight ∨
      (extraWeight J M.u M.v = Q.criticalExtraWeight ∧
        LexLt (lexWeight J M.u M.v) Q.criticalLexWeight)) := by
  intro J
  have hFL_inc := mem_leftIncidentFacts.mp M.FL_mem
  have hcov_sub : coveringFacts M.I M.u M.v ⊆ J := fun F hF ↦
    Finset.mem_erase.mpr ⟨fun r ↦ hFL_inc.2.2
      ((mem_coveringFacts_iff_uses M.uv_ne).mp (r ▸ hF)).2.2, coveringFacts_subset _ _ _ hF⟩
  have htype : edgeType J M.u M.v = M.edgeSig := by
    ext ⟨R, b⟩
    rw [mem_edgeType, and_iff_right M.uv_ne, M.edgeSig_eq_edgeType,
      mem_edgeType, and_iff_right M.uv_ne]
    cases b <;> simp only [mkEdgeFact_true, mkEdgeFact_false]
    · exact ⟨fun h ↦ (Finset.mem_erase.mp h).2,
        fun h ↦ hcov_sub (mem_coveringFacts.mpr ⟨M.uv_ne, h, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨fun h ↦ (Finset.mem_erase.mp h).2,
        fun h ↦ hcov_sub (mem_coveringFacts.mpr ⟨M.uv_ne, h, Or.inl ⟨rfl, rfl⟩⟩)⟩
  obtain ⟨_, hstep2⟩ := subinstance_weight_step M.tight.1.1 M.clean (Finset.erase_subset M.FL M.I)
  obtain ⟨_, hstep_ex, hstep3⟩ := hstep2 hcov_sub
  refine ⟨htype, ?_⟩
  by_cases hex : extraFacts M.I M.u M.v ⊆ J
  · obtain ⟨hξJ, hstep_cp, _⟩ := hstep3 hex
    have hncp : ¬ copyFacts M.I M.u M.v ⊆ J := fun hcp ↦ by
      have hinc_eq := (hstep3 hex).2.2 hcp |>.2.1
      have hmem : M.FL ∈ incidentFacts J M.u M.v :=
        hinc_eq.symm ▸ Finset.mem_union_left _ M.FL_mem
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact (Finset.notMem_erase M.FL M.I) (mem_leftIncidentFacts.mp hL).1
      · exact (Finset.notMem_erase M.FL M.I) (mem_rightIncidentFacts.mp hR).1
    exact Or.inr ⟨hξJ.trans M.extraWeight_eq, M.lexWeight_eq ▸ hstep_cp hncp⟩
  · exact Or.inl (M.extraWeight_eq ▸ hstep_ex hex)

private theorem CriticalModel.fineDissoc_uv'_weights {Q : Query σ} (M : CriticalModel Q) :
    edgeType M.fineDissoc M.u M.vPrime = M.edgeSig ∧
    extraWeight M.fineDissoc M.u M.vPrime ≤ extraWeight (M.I.erase M.FR) M.u M.v ∧
    leftCopyElems M.fineDissoc M.u M.vPrime ⊆ leftCopyElems (M.I.erase M.FR) M.u M.v ∧
    rightCopyElems M.fineDissoc M.u M.vPrime ⊆ rightCopyElems (M.I.erase M.FR) M.u M.v := by
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have huv := M.uv_ne
  have hne : M.u ≠ M.vPrime := (hu.trans huv').ne
  obtain ⟨hc1, _, hnuv, hnuu', hnvv', hnu'v', hrest⟩ := M.fineDissoc_coveringFacts
  set J := M.I.erase M.FR
  have hJ_sig := M.erase_FR_subcritical.1
  have ht1 : edgeType M.fineDissoc M.u M.vPrime = M.edgeSig :=
    edgeType_of_coveringFacts_eq_instantiate hne hc1
  have htx_R {x : ℕ} (hxu : x ≠ M.u) (hxv : x ≠ M.v) (hxu' : x ≠ M.uPrime)
      (hxv' : x ≠ M.vPrime) : edgeType M.fineDissoc x M.vPrime = edgeType J x M.v := by
    have hc := (hrest x hxu hxv hxu' hxv').2.2.1
    ext lbl
    have h0 : lbl ∈ edgeType M.fineDissoc x M.vPrime ↔
        lbl ∈ edgeType ((coveringFacts J x M.v).image (Fact.map (replaceConst M.v M.vPrime)))
          x M.vPrime := by
      rw [mem_edgeType_iff_covering hxv', hc, mem_edgeType, and_iff_right hxv']
    exact h0.trans (edgeType_image_replace_right hxv hxv' (hv.trans huv').ne lbl)
  have htx_L {x : ℕ} (hxu : x ≠ M.u) (hxv : x ≠ M.v) (hxu' : x ≠ M.uPrime)
      (hxv' : x ≠ M.vPrime) : edgeType M.fineDissoc M.u x = edgeType J M.u x := by
    have hc := (hrest x hxu hxv hxu' hxv').1
    exact edgeType_eq_of_coveringFacts_eq hxu.symm hxu.symm fun lbl ↦ by rw [hc]
  have hLE : leftExtraFacts M.fineDissoc M.u M.vPrime ⊆ leftExtraFacts J M.u M.v := by
    intro F hF
    rw [mem_leftExtraFacts_iff hne] at hF
    rw [mem_leftExtraFacts_iff huv]
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨x, hxu, hxv', hcov, hnss, htri⟩
    · have hFJ : F ∈ J := by
        simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
        rcases hFi with (((h0 | ha) | hb) | hc) | hd
        · have hFI := (Finset.mem_sdiff.mp h0).1
          exact Finset.mem_erase.mpr ⟨fun r ↦ (mem_rightIncidentFacts.mp (r ▸ M.FR_mem)).2.2
            (Or.inl h1.symm), hFI⟩
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
          have hGI := (mem_leftIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).1).mp (Or.inl h1.symm) with
            ⟨_, _⟩ | ⟨h0, _, _⟩
          · omega
          · omega
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hGI, _, hGu⟩ := mem_rightIncidentFacts.mp (Finset.mem_erase.mp hG).2
          have := (map_replaceConst_uses (M.not_uses_prime hGI).2).mp (Or.inl h1.symm)
          have : M.u ≠ M.vPrime := hne; tauto
      exact Or.inl ⟨hFJ, h1, h2⟩
    · have hxv : x ≠ M.v := fun r ↦ hnuv ⟨huv, F, r ▸ hcov⟩
      have hxu' : x ≠ M.uPrime := fun r ↦ hnuu' ⟨hu.ne, F, r ▸ hcov⟩
      have hcovJ : F ∈ coveringFacts J M.u x := (hrest x hxu hxv hxu' hxv').1 ▸ hcov
      have hteq := htx_L hxu hxv hxu' hxv'
      rw [ht1, hteq] at hnss htri
      refine Or.inr ⟨x, hxu, hxv, hcovJ, by rwa [hJ_sig], ?_⟩
      rw [hJ_sig]
      rcases htri with ⟨_, hv'x⟩ | hne'
      · obtain ⟨G, hG⟩ := (isEdge_comm.mp hv'x).2
        rw [(hrest x hxu hxv hxu' hxv').2.2.1] at hG
        obtain ⟨G₀, hG₀, _⟩ := Finset.mem_image.mp hG
        exact Or.inl ⟨⟨hxu.symm, F, hcovJ⟩, isEdge_comm.mp ⟨hxv, G₀, hG₀⟩⟩
      · exact Or.inr hne'
  have hRE : rightExtraFacts M.fineDissoc M.u M.vPrime ⊆
      (rightExtraFacts J M.u M.v).image (Fact.map (replaceConst M.v M.vPrime)) := by
    intro F hF
    rw [mem_rightExtraFacts_iff hne] at hF
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨w, hwv', hwu, hcov, hnss, htri⟩
    · simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | ha) | hb) | hc) | hd
      · exact absurd (Or.inl h1.symm) (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).2
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
        have hGI := (mem_leftIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
        rcases (map_replaceConst_uses (M.not_uses_prime hGI).1).mp (Or.inl h1.symm) with ⟨_,
          _⟩ | ⟨_, _, hx⟩
        · omega
        · exact absurd hx (M.not_uses_prime hGI).2
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hGne, hGR⟩ := Finset.mem_erase.mp hG
        have hGI := (mem_rightIncidentFacts.mp hGR).1
        have hnv' := (M.not_uses_prime hGI).2
        simp only [Fact.map_fst, Fact.map_snd, replaceConst_ite] at h1 h2
        have hg1 : G.fst = M.v := by
          split_ifs at h1 with h
          · exact h
          · exact absurd (Or.inl h1.symm) hnv'
        have hg2 : G.snd = M.v := by
          split_ifs at h2 with h
          · exact h
          · exact absurd (Or.inr h2.symm) hnv'
        exact Finset.mem_image_of_mem _ ((mem_rightExtraFacts_iff huv).mpr
          (Or.inl ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hg1, hg2⟩))
    · have hwv : w ≠ M.v := fun r ↦ hnvv' ⟨(hv.trans huv').ne, F, by subst r; exact hcov⟩
      have hwu' : w ≠ M.uPrime := fun r ↦ hnu'v' ⟨huv'.ne, F, r ▸ hcov⟩
      rw [(hrest w hwu hwv hwu' hwv').2.2.1] at hcov
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hcov
      have hteq := htx_R hwu hwv hwu' hwv'
      rw [ht1, hteq] at hnss htri
      refine Finset.mem_image_of_mem _ ((mem_rightExtraFacts_iff huv).mpr
        (Or.inr ⟨w, hwv, hwu, hGc, by rwa [hJ_sig], ?_⟩))
      rw [hJ_sig]
      rcases htri with ⟨huw, _⟩ | hne'
      · obtain ⟨H, hH⟩ := huw.2
        rw [(hrest w hwu hwv hwu' hwv').1] at hH
        exact Or.inl ⟨⟨hwu.symm, H, hH⟩, isEdge_comm.mp ⟨hwv, G, hGc⟩⟩
      · exact Or.inr hne'
  have hdisjJ : Disjoint (leftExtraFacts J M.u M.v) (rightExtraFacts J M.u M.v) :=
    Finset.disjoint_left.mpr fun F hL hR ↦
      (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
        (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.1
  have hex_le : extraWeight M.fineDissoc M.u M.vPrime ≤ extraWeight J M.u M.v :=
    calc extraWeight M.fineDissoc M.u M.vPrime
        ≤ (leftExtraFacts M.fineDissoc M.u M.vPrime).card +
            (rightExtraFacts M.fineDissoc M.u M.vPrime).card := Finset.card_union_le _ _
      _ ≤ (leftExtraFacts J M.u M.v).card +
            ((rightExtraFacts J M.u M.v).image (Fact.map (replaceConst M.v M.vPrime))).card :=
          Nat.add_le_add (Finset.card_le_card hLE) (Finset.card_le_card hRE)
      _ ≤ (leftExtraFacts J M.u M.v).card + (rightExtraFacts J M.u M.v).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = extraWeight J M.u M.v := (Finset.card_union_of_disjoint hdisjJ).symm
  refine ⟨ht1, hex_le, fun t ht ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨_, htv', ⟨hut, htype_t⟩, hnt⟩ := Finset.mem_filter.mp ht
    have htu := hut.1.symm
    have htv : t ≠ M.v := fun r ↦ hnuv (r ▸ hut)
    have htu' : t ≠ M.uPrime := fun r ↦ hnuu' (r ▸ hut)
    have hutJ : IsEdge J M.u t := ⟨hut.1, (hrest t htu htv htu' htv').1 ▸ hut.2⟩
    refine Finset.mem_filter.mpr ⟨hutJ.snd_mem_dom, htv,
      ⟨hutJ, by rw [← htx_L htu htv htu' htv', htype_t, ht1, hJ_sig]⟩, fun ⟨_, hvt⟩ ↦ hnt ⟨hut, ?_⟩⟩
    obtain ⟨G, hG⟩ := (isEdge_comm.mp hvt).2
    refine isEdge_comm.mp ⟨htv', G.map (replaceConst M.v M.vPrime), ?_⟩
    rw [(hrest t htu htv htu' htv').2.2.1]
    exact Finset.mem_image_of_mem _ hG
  · obtain ⟨_, hwu, ⟨hwv'e, htype_w⟩, hnt⟩ := Finset.mem_filter.mp hw
    have hwv' := hwv'e.1
    have hwv : w ≠ M.v := fun r ↦ hnvv' (r ▸ hwv'e)
    have hwu' : w ≠ M.uPrime := fun r ↦ hnu'v' (r ▸ hwv'e)
    obtain ⟨F, hF⟩ := hwv'e.2
    rw [(hrest w hwu hwv hwu' hwv').2.2.1] at hF
    obtain ⟨G, hG, _⟩ := Finset.mem_image.mp hF
    have hwvJ : IsEdge J w M.v := ⟨hwv, G, hG⟩
    refine Finset.mem_filter.mpr ⟨hwvJ.fst_mem_dom, hwu,
      ⟨hwvJ, by rw [← htx_R hwu hwv hwu' hwv', htype_w, ht1, hJ_sig]⟩, fun ⟨huw, _⟩ ↦ hnt ⟨?_,
        isEdge_comm.mp hwv'e⟩⟩
    exact ⟨huw.1, (hrest w hwu hwv hwu' hwv').1.symm ▸ huw.2⟩

private theorem CriticalModel.fineDissoc_u'v_weights {Q : Query σ} (M : CriticalModel Q) :
    edgeType M.fineDissoc M.uPrime M.v = M.edgeSig ∧
    extraWeight M.fineDissoc M.uPrime M.v ≤ extraWeight (M.I.erase M.FL) M.u M.v ∧
    leftCopyElems M.fineDissoc M.uPrime M.v ⊆ leftCopyElems (M.I.erase M.FL) M.u M.v ∧
    rightCopyElems M.fineDissoc M.uPrime M.v ⊆ rightCopyElems (M.I.erase M.FL) M.u M.v := by
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have huv := M.uv_ne
  have hne : M.uPrime ≠ M.v := hv.ne'
  obtain ⟨_, hc2, hnuv, hnuu', hnvv', hnu'v', hrest⟩ := M.fineDissoc_coveringFacts
  set J := M.I.erase M.FL
  have hJ_sig := M.erase_FL_subcritical.1
  have ht2 : edgeType M.fineDissoc M.uPrime M.v = M.edgeSig :=
    edgeType_of_coveringFacts_eq_instantiate hne hc2
  have htx_L {x : ℕ} (hxu : x ≠ M.u) (hxv : x ≠ M.v) (hxu' : x ≠ M.uPrime)
      (hxv' : x ≠ M.vPrime) : edgeType M.fineDissoc M.uPrime x = edgeType J M.u x := by
    have hc := (hrest x hxu hxv hxu' hxv').2.2.2
    ext lbl
    have h0 : lbl ∈ edgeType M.fineDissoc M.uPrime x ↔
        lbl ∈ edgeType ((coveringFacts J M.u x).image (Fact.map (replaceConst M.u M.uPrime)))
          M.uPrime x := by
      rw [mem_edgeType_iff_covering hxu'.symm, hc, mem_edgeType, and_iff_right hxu'.symm]
    exact h0.trans (edgeType_image_replace_left hxu.symm hxu'.symm hu.ne lbl)
  have htx_R {x : ℕ} (hxu : x ≠ M.u) (hxv : x ≠ M.v) (hxu' : x ≠ M.uPrime)
      (hxv' : x ≠ M.vPrime) : edgeType M.fineDissoc x M.v = edgeType J x M.v := by
    have hc := (hrest x hxu hxv hxu' hxv').2.1
    exact edgeType_eq_of_coveringFacts_eq hxv hxv fun lbl ↦ by rw [hc]
  have hLE : leftExtraFacts M.fineDissoc M.uPrime M.v ⊆
      (leftExtraFacts J M.u M.v).image (Fact.map (replaceConst M.u M.uPrime)) := by
    intro F hF
    rw [mem_leftExtraFacts_iff hne] at hF
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨x, hxu', hxv, hcov, hnss, htri⟩
    · simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
      rcases hFi with (((h0 | ha) | hb) | hc) | hd
      · exact absurd (Or.inl h1.symm) (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hGne, hGL⟩ := Finset.mem_erase.mp hG
        have hGI := (mem_leftIncidentFacts.mp hGL).1
        have hnu' := (M.not_uses_prime hGI).1
        simp only [Fact.map_fst, Fact.map_snd, replaceConst_ite] at h1 h2
        have hg1 : G.fst = M.u := by
          split_ifs at h1 with h
          · exact h
          · exact absurd (Or.inl h1.symm) hnu'
        have hg2 : G.snd = M.u := by
          split_ifs at h2 with h
          · exact h
          · exact absurd (Or.inr h2.symm) hnu'
        exact Finset.mem_image_of_mem _ ((mem_leftExtraFacts_iff huv).mpr
          (Or.inl ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hg1, hg2⟩))
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
        have hGI := (mem_rightIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
        rcases (map_replaceConst_uses (M.not_uses_prime hGI).2).mp (Or.inl h1.symm) with ⟨_,
          _⟩ | ⟨_, _, hx⟩
        · omega
        · exact absurd hx (M.not_uses_prime hGI).1
    · have hxu : x ≠ M.u := fun r ↦ hnuu' (isEdge_comm.mp ⟨hu.ne', F, by subst r; exact hcov⟩)
      have hxv' : x ≠ M.vPrime := fun r ↦ hnu'v' ⟨huv'.ne, F, by subst r; exact hcov⟩
      rw [(hrest x hxu hxv hxu' hxv').2.2.2] at hcov
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hcov
      have hteq := htx_L hxu hxv hxu' hxv'
      rw [ht2, hteq] at hnss htri
      refine Finset.mem_image_of_mem _ ((mem_leftExtraFacts_iff huv).mpr
        (Or.inr ⟨x, hxu, hxv, hGc, by rwa [hJ_sig], ?_⟩))
      rw [hJ_sig]
      rcases htri with ⟨_, hvx⟩ | hne'
      · obtain ⟨H, hH⟩ := (isEdge_comm.mp hvx).2
        rw [(hrest x hxu hxv hxu' hxv').2.1] at hH
        exact Or.inl ⟨⟨hxu.symm, G, hGc⟩, isEdge_comm.mp ⟨hxv, H, hH⟩⟩
      · exact Or.inr hne'
  have hRE : rightExtraFacts M.fineDissoc M.uPrime M.v ⊆ rightExtraFacts J M.u M.v := by
    intro F hF
    rw [mem_rightExtraFacts_iff hne] at hF
    rw [mem_rightExtraFacts_iff huv]
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨w, hwv, hwu', hcov, hnss, htri⟩
    · have hFJ : F ∈ J := by
        simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
        rcases hFi with (((h0 | ha) | hb) | hc) | hd
        · have hFI := (Finset.mem_sdiff.mp h0).1
          exact Finset.mem_erase.mpr ⟨fun r ↦ (mem_leftIncidentFacts.mp (r ▸ M.FL_mem)).2.2
            (Or.inl h1.symm), hFI⟩
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hGI, _, hGv⟩ := mem_leftIncidentFacts.mp (Finset.mem_erase.mp hG).2
          have := (map_replaceConst_uses (M.not_uses_prime hGI).1).mp (Or.inl h1.symm)
          have : M.v ≠ M.uPrime := hv.ne; tauto
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
          have hGI := (mem_rightIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).2).mp (Or.inl h1.symm) with
            ⟨_, _⟩ | ⟨h0, _, _⟩
          · omega
          · omega
      exact Or.inl ⟨hFJ, h1, h2⟩
    · have hwu : w ≠ M.u := fun r ↦ hnuv ⟨huv, F, r ▸ hcov⟩
      have hwv' : w ≠ M.vPrime :=
        fun r ↦ hnvv' (isEdge_comm.mp ⟨(hv.trans huv').ne', F, by subst r; exact hcov⟩)
      have hcovJ : F ∈ coveringFacts J w M.v := (hrest w hwu hwv hwu' hwv').2.1 ▸ hcov
      have hteq := htx_R hwu hwv hwu' hwv'
      rw [ht2, hteq] at hnss htri
      refine Or.inr ⟨w, hwv, hwu, hcovJ, by rwa [hJ_sig], ?_⟩
      rw [hJ_sig]
      rcases htri with ⟨hu'w, _⟩ | hne'
      · obtain ⟨H, hH⟩ := hu'w.2
        rw [(hrest w hwu hwv hwu' hwv').2.2.2] at hH
        obtain ⟨H₀, hH₀, _⟩ := Finset.mem_image.mp hH
        exact Or.inl ⟨⟨hwu.symm, H₀, hH₀⟩, isEdge_comm.mp ⟨hwv, F, hcovJ⟩⟩
      · exact Or.inr hne'
  have hdisjJ : Disjoint (leftExtraFacts J M.u M.v) (rightExtraFacts J M.u M.v) :=
    Finset.disjoint_left.mpr fun F hL hR ↦
      (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
        (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.1
  have hex_le : extraWeight M.fineDissoc M.uPrime M.v ≤ extraWeight J M.u M.v :=
    calc extraWeight M.fineDissoc M.uPrime M.v
        ≤ (leftExtraFacts M.fineDissoc M.uPrime M.v).card +
            (rightExtraFacts M.fineDissoc M.uPrime M.v).card := Finset.card_union_le _ _
      _ ≤ ((leftExtraFacts J M.u M.v).image (Fact.map (replaceConst M.u M.uPrime))).card +
            (rightExtraFacts J M.u M.v).card :=
          Nat.add_le_add (Finset.card_le_card hLE) (Finset.card_le_card hRE)
      _ ≤ (leftExtraFacts J M.u M.v).card + (rightExtraFacts J M.u M.v).card :=
          Nat.add_le_add_right Finset.card_image_le _
      _ = extraWeight J M.u M.v := (Finset.card_union_of_disjoint hdisjJ).symm
  refine ⟨ht2, hex_le, fun t ht ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨_, htv, ⟨hu't, htype_t⟩, hnt⟩ := Finset.mem_filter.mp ht
    have htu' := hu't.1.symm
    have htu : t ≠ M.u := fun r ↦ hnuu' (isEdge_comm.mp (r ▸ hu't))
    have htv' : t ≠ M.vPrime := fun r ↦ hnu'v' (r ▸ hu't)
    obtain ⟨F, hF⟩ := hu't.2
    rw [(hrest t htu htv htu' htv').2.2.2] at hF
    obtain ⟨G, hG, _⟩ := Finset.mem_image.mp hF
    have hutJ : IsEdge J M.u t := ⟨htu.symm, G, hG⟩
    refine Finset.mem_filter.mpr ⟨hutJ.snd_mem_dom, htv,
      ⟨hutJ, by rw [← htx_L htu htv htu' htv', htype_t, ht2, hJ_sig]⟩, fun ⟨_, hvt⟩ ↦ hnt ⟨hu't,
        ?_⟩⟩
    refine isEdge_comm.mp ⟨htv, ?_⟩
    rw [(hrest t htu htv htu' htv').2.1]
    exact (isEdge_comm.mp hvt).2
  · obtain ⟨_, hwu', ⟨hwv, htype_w⟩, hnt⟩ := Finset.mem_filter.mp hw
    have hwu : w ≠ M.u := fun r ↦ hnuv (r ▸ hwv)
    have hwv' : w ≠ M.vPrime := fun r ↦ hnvv' (isEdge_comm.mp (r ▸ hwv))
    have hwvJ : IsEdge J w M.v := ⟨hwv.1, (hrest w hwu hwv.1 hwu' hwv').2.1 ▸ hwv.2⟩
    refine Finset.mem_filter.mpr ⟨hwvJ.fst_mem_dom, hwu,
      ⟨hwvJ, by rw [← htx_R hwu hwv.1 hwu' hwv', htype_w, ht2, hJ_sig]⟩,
      fun ⟨huw, _⟩ ↦ hnt ⟨?_, isEdge_comm.mp hwv⟩⟩
    obtain ⟨G, hG⟩ := huw.2
    refine ⟨hwu'.symm, G.map (replaceConst M.u M.uPrime), ?_⟩
    rw [(hrest w hwu hwv.1 hwu' hwv').2.2.2]
    exact Finset.mem_image_of_mem _ hG

private theorem lexLt_of_subset_pair {A₁ A₂ B₁ B₂ : Finset ℕ} {Λ : ℕ × ℕ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hlt : LexLt (A₂.card, B₂.card) Λ) :
    LexLt (A₁.card, B₁.card) Λ := by
  have hcA := Finset.card_le_card hA
  have hcB := Finset.card_le_card hB
  rcases hlt with h1 | ⟨h1, h2⟩
  · exact Or.inl (hcA.trans_lt h1)
  · rcases lt_or_eq_of_le (hcA.trans h1.le) with hlt' | heq
    · exact Or.inl hlt'
    · exact Or.inr ⟨heq, hcB.trans_lt h2⟩

/-- **Claim 6.3** (`\label{clm:finedissoc}`, `iter.tex:77–128`): the fine dissociation of any
critical model `M` of a homomorphism-closed query `Q` does not satisfy `Q`. -/
theorem CriticalModel.not_query_fineDissoc {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) : ¬ Q M.fineDissoc := by
  intro hQfd
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have huv := M.uv_ne
  obtain ⟨ht1, hex1, hLC1, hRC1⟩ := M.fineDissoc_uv'_weights
  obtain ⟨ht2, hex2, hLC2, hRC2⟩ := M.fineDissoc_u'v_weights
  set base := max (freshBase M.fineDissoc) (M.vPrime + 1)
  let rem : Finset (ℕ × ℕ) := {(M.u, M.vPrime), (M.uPrime, M.v)}
  have hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [rem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · rw [Finset.mem_singleton.mp hp']
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [rem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hC : ∀ p ∈ rem, edgeType M.fineDissoc p.1 p.2 ⊆ M.edgeSig := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ht1.subset
    · rw [Finset.mem_singleton.mp hp']; exact ht2.subset
  obtain ⟨inst, d, _, hQi⟩ := DanglingExt.exists_seq hQ hQfd rem base (le_max_left _ _) hwf
    fun sub inst d hsr hdb p hp ↦ by
      obtain ⟨hpr, hpns⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hne, ha, hb, hrev⟩ := hwf p hpr
      have hn2 : (p.2, p.1) ∉ sub := fun hr ↦ hrev (hsr hr)
      have hnoR : ∀ q ∈ d.R, q.2 ≠ p.1 := fun q hq heq ↦ by
        have hqr := hsr (d.R_sub hq).1
        simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hqr
        rcases hpr with rfl | rfl <;> rcases hqr with rfl | rfl <;> dsimp at heq <;> omega
      have hnoL : ∀ q ∈ d.L, q.1 ≠ p.2 := fun q hq heq ↦ by
        have hqr := hsr (d.L_sub hq).1
        simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hqr
        rcases hpr with rfl | rfl <;> rcases hqr with rfl | rfl <;> dsimp at heq <;> omega
      have hnoLa : ∀ q ∈ d.L, q.1 ≠ p.1 := fun q hq heq ↦ by
        have hqsub := (d.L_sub hq).1
        have hqr := hsr hqsub
        simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hqr
        rcases hpr with rfl | rfl <;> rcases hqr with rfl | rfl <;>
          first | exact hpns hqsub | (dsimp at heq; omega)
      have hnoRb : ∀ q ∈ d.R, q.2 ≠ p.2 := fun q hq heq ↦ by
        have hqsub := (d.R_sub hq).1
        have hqr := hsr hqsub
        simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hqr
        rcases hpr with rfl | rfl <;> rcases hqr with rfl | rfl <;>
          first | exact hpns hqsub | (dsimp at heq; omega)
      have htp : edgeType M.fineDissoc p.1 p.2 = M.edgeSig := by
        rcases Finset.mem_insert.mp hpr with rfl | hp'
        · exact ht1
        · rw [Finset.mem_singleton.mp hp']; exact ht2
      obtain ⟨hti, _, _, hex_d, hLC_d, hRC_d⟩ := d.extra_and_lex_le
        (fun q hq ↦ hC q (hsr hq)) hne (hdb.symm ▸ ha) (hdb.symm ▸ hb) hpns hn2 htp
        M.edgeSig_nonempty hnoR hnoL
      have hw_eq : edgeWeight inst p.1 p.2 = Q.criticalWeight := by
        rw [edgeWeight_eq_card_edgeType, hti, M.card_edgeSig]
      have hLC_sub : leftCopyElems inst p.1 p.2 ⊆ leftCopyElems M.fineDissoc p.1 p.2 := by
        intro t ht
        rcases hLC_d t ht with ⟨_, htb, _, _, htat, htri⟩ | ⟨q, hq, hqa, _, _⟩
        · have hat : IsEdge M.fineDissoc p.1 t :=
            edgeType_nonempty_iff.mp (htat.symm ▸ M.edgeSig_nonempty)
          refine Finset.mem_filter.mpr ⟨hat.snd_mem_dom, htb, ⟨hat, htat.trans htp.symm⟩,
            fun ⟨_, hbt⟩ ↦ ?_⟩
          have hpt := hat.1
          have hr' : (p.2, t) ∈ rem ∨ (t, p.2) ∈ rem :=
            (htri hbt).imp (fun h ↦ hsr h) (fun h ↦ hsr h)
          simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hr'
          rcases hpr with rfl | rfl <;> rcases hr' with (h0 | h0) | (h0 | h0) <;>
            simp only [Prod.mk.injEq] at h0 hpt <;> omega
        · exact absurd hqa (hnoLa q hq)
      have hRC_sub : rightCopyElems inst p.1 p.2 ⊆ rightCopyElems M.fineDissoc p.1 p.2 := by
        intro w hw
        rcases hRC_d w hw with ⟨_, hwa, _, _, htwb, htri⟩ | ⟨q, hq, hqb, _, _⟩
        · have hwb : IsEdge M.fineDissoc w p.2 :=
            edgeType_nonempty_iff.mp (htwb.symm ▸ M.edgeSig_nonempty)
          refine Finset.mem_filter.mpr ⟨hwb.fst_mem_dom, hwa, ⟨hwb, htwb.trans htp.symm⟩,
            fun ⟨haw, _⟩ ↦ ?_⟩
          have hwp := hwb.1
          have hr' : (p.1, w) ∈ rem ∨ (w, p.1) ∈ rem :=
            (htri haw).imp (fun h ↦ hsr h) (fun h ↦ hsr h)
          simp only [rem, Finset.mem_insert, Finset.mem_singleton] at hpr hr'
          rcases hpr with rfl | rfl <;> rcases hr' with (h0 | h0) | (h0 | h0) <;>
            simp only [Prod.mk.injEq] at h0 hwp <;> omega
        · exact absurd hqb (hnoRb q hq)
      rcases Finset.mem_insert.mp hpr with rfl | hp'
      · have hex_tot := hex_d.trans hex1
        rcases M.erase_FR_subcritical.2 with hlt | ⟨heq, hlex⟩
        · exact Or.inr (Or.inl ⟨hw_eq, hex_tot.trans_lt hlt⟩)
        · rcases lt_or_eq_of_le (hex_tot.trans heq.le) with hlt' | heq'
          · exact Or.inr (Or.inl ⟨hw_eq, hlt'⟩)
          · exact Or.inr (Or.inr ⟨hw_eq, heq',
              lexLt_of_subset_pair (hLC_sub.trans hLC1) (hRC_sub.trans hRC1) hlex⟩)
      · rw [Finset.mem_singleton.mp hp'] at hw_eq hex_d hLC_sub hRC_sub ⊢
        have hex_tot := hex_d.trans hex2
        rcases M.erase_FL_subcritical.2 with hlt | ⟨heq, hlex⟩
        · exact Or.inr (Or.inl ⟨hw_eq, hex_tot.trans_lt hlt⟩)
        · rcases lt_or_eq_of_le (hex_tot.trans heq.le) with hlt' | heq'
          · exact Or.inr (Or.inl ⟨hw_eq, hlt'⟩)
          · exact Or.inr (Or.inr ⟨hw_eq, heq',
              lexLt_of_subset_pair (hLC_sub.trans hLC2) (hRC_sub.trans hRC2) hlex⟩)
  refine M.tight.2.2 (hQ hQi ?_)
  let h (x : ℕ) : ℕ := if x = M.uPrime then M.u else if x = M.vPrime then M.v else x
  have hfix : ∀ x ∈ dom M.I, h x = x := fun x hx ↦ by
    have := M.dom_lt_uPrime hx
    have h1 : x ≠ M.uPrime := by omega
    have h2 : x ≠ M.vPrime := by omega
    simp [h, h1, h2]
  set mI := freshBase M.I + M.u + M.v
  have hdL : M.edgeSig ⊆ edgeType (dissoc M.I M.u M.v) M.u (mI + 1) := fun ⟨R, b⟩ hlbl ↦
    mem_edgeType.mpr ⟨by dsimp [mI]; omega, Finset.mem_union_left _ (Finset.mem_union_right _
      (by cases b <;> exact Finset.mem_image_of_mem _ hlbl))⟩
  have hdR : M.edgeSig ⊆ edgeType (dissoc M.I M.u M.v) mI M.v := fun ⟨R, b⟩ hlbl ↦
    mem_edgeType.mpr ⟨by have :=
      lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom; dsimp [mI]; omega, Finset.mem_union_right _
      (by cases b <;> exact Finset.mem_image_of_mem _ hlbl)⟩
  obtain ⟨hc1, hc2, _⟩ := M.fineDissoc_coveringFacts
  refine d.hasHom h (fun F hF ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hFi, hnc⟩ := Finset.mem_sdiff.mp hF
    simp only [CriticalModel.fineDissoc, Finset.mem_union] at hFi
    rcases hFi with (((h0 | h1) | h2) | h3) | h4
    · have hFI := (Finset.mem_sdiff.mp h0).1
      rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
    · exfalso; refine hnc (Finset.mem_biUnion.mpr ⟨(M.u, M.vPrime), by simp [rem], ?_⟩)
      rwa [hc1]
    · exfalso; refine hnc (Finset.mem_biUnion.mpr ⟨(M.uPrime, M.v), by simp [rem], ?_⟩)
      rwa [hc2]
    · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp h3
      obtain ⟨hGI, _, hGv⟩ := mem_leftIncidentFacts.mp (Finset.mem_erase.mp hG).2
      have hmap : (G.map (replaceConst M.u M.uPrime)).map h = G := by
        have hcomp (z : ℕ) (hz : z ∈ dom M.I) : h (replaceConst M.u M.uPrime z) = z := by
          by_cases hzu : z = M.u
          · subst hzu; simp [h]
          · rw [replaceConst_of_ne hzu]; exact hfix z hz
        cases G with | mk r x y =>
        simp only [Fact.map_mk]
        exact Fact.ext rfl (hcomp x (fst_mem_dom hGI)) (hcomp y (snd_mem_dom hGI))
      rw [hmap]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hGI,
        fun hc ↦ hGv ((mem_coveringFacts_iff_uses huv).mp hc).2.2⟩))
    · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp h4
      obtain ⟨hGI, _, hGu⟩ := mem_rightIncidentFacts.mp (Finset.mem_erase.mp hG).2
      have hmap : (G.map (replaceConst M.v M.vPrime)).map h = G := by
        have hcomp (z : ℕ) (hz : z ∈ dom M.I) : h (replaceConst M.v M.vPrime z) = z := by
          by_cases hzv : z = M.v
          · subst hzv; simp [h, huv'.ne']
          · rw [replaceConst_of_ne hzv]; exact hfix z hz
        cases G with | mk r x y =>
        simp only [Fact.map_mk]
        exact Fact.ext rfl (hcomp x (fst_mem_dom hGI)) (hcomp y (snd_mem_dom hGI))
      rw [hmap]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hGI,
        fun hc ↦ hGu ((mem_coveringFacts_iff_uses huv).mp hc).2.1⟩))
  · have hpr := (d.L_sub hp).1
    have hp1 : h p.1 = M.u := by
      rcases Finset.mem_insert.mp hpr with rfl | hp'
      · exact hfix M.u M.tight.1.1.fst_mem_dom
      · rw [Finset.mem_singleton.mp hp']; simp [h]
    exact ⟨mI + 1, by rw [hp1]; exact (hC p hpr).trans hdL⟩
  · have hpr := (d.R_sub hp).1
    have hp2 : h p.2 = M.v := by
      rcases Finset.mem_insert.mp hpr with rfl | hp'
      · simp [h, huv'.ne']
      · rw [Finset.mem_singleton.mp hp']; exact hfix M.v M.tight.1.1.snd_mem_dom
    exact ⟨mI, by rw [hp2]; exact (hC p hpr).trans hdR⟩
  · exact ⟨M.u, mI + 1, (hC p (d.D_sub hp).1).trans hdL⟩

/-! ### Claim 6.4: Non-iterable model when `Ξ > 0`, and `Ξ = 0` corollary (`iter.tex:138–191`) -/

theorem CriticalModel.iteration_eq_fineDissoc_union {Q : Query σ} (M : CriticalModel Q) :
    M.iteration = M.fineDissoc ∪ instantiateEdgeType M.edgeSig M.uPrime M.vPrime := by
  ext F
  simp only [CriticalModel.mem_iteration, CriticalModel.fineDissoc, Finset.mem_union]
  tauto

/-- **Claim 6.4** (`\label{clm:pure}`, `iter.tex:138–191`): if `Q` is homomorphism-closed, has a
critical model, and has critical extra weight `Ξ > 0`, then `Q` has a non-iterable critical
model. -/
theorem exists_nonIterable_of_criticalExtraWeight_pos {Q : Query σ} (hQ : Q.IsHomClosed)
    (M₀ : CriticalModel Q) (hpos : 0 < Q.criticalExtraWeight) :
    ∃ M : CriticalModel Q, M.IsNonIterable := by
  have hex_ne : (extraFacts M₀.I M₀.u M₀.v).Nonempty :=
    Finset.card_pos.mp (by have := M₀.extraWeight_eq; change 0 < extraWeight M₀.I M₀.u M₀.v; omega)
  obtain ⟨F₀, hF₀⟩ := hex_ne
  obtain ⟨FL', FR', hFL', hFR', hex_choice⟩ :
      ∃ FL' FR', FL' ∈ leftIncidentFacts M₀.I M₀.u M₀.v ∧
        FR' ∈ rightIncidentFacts M₀.I M₀.u M₀.v ∧
        (FL' ∈ leftExtraFacts M₀.I M₀.u M₀.v ∨ FR' ∈ rightExtraFacts M₀.I M₀.u M₀.v) := by
    rcases Finset.mem_union.mp hF₀ with hL | hR
    · exact ⟨F₀, M₀.FR, (Finset.mem_sdiff.mp hL).1, M₀.FR_mem, Or.inl hL⟩
    · exact ⟨M₀.FL, F₀, M₀.FL_mem, (Finset.mem_sdiff.mp hR).1, Or.inr hR⟩
  let M : CriticalModel Q :=
    { M₀ with FL := FL', FR := FR', FL_mem := hFL', FR_mem := hFR' }
  refine ⟨M, fun hQit ↦ M.not_query_fineDissoc hQ ?_⟩
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have huv := M.uv_ne
  obtain ⟨hc1, hc2, _, hnuu', hnvv', hnu'v', hrest⟩ := M.fineDissoc_coveringFacts
  have hcov_it : coveringFacts M.iteration M.uPrime M.vPrime =
      instantiateEdgeType M.edgeSig M.uPrime M.vPrime := by
    ext F
    rw [mem_coveringFacts_iff_uses huv'.ne, M.iteration_eq_fineDissoc_union, Finset.mem_union]
    constructor
    · rintro ⟨hfd | hnew, ha, hb⟩
      · exact absurd ⟨huv'.ne, F, (mem_coveringFacts_iff_uses huv'.ne).mpr ⟨hfd, ha, hb⟩⟩ hnu'v'
      · exact hnew
    · intro hnew
      exact ⟨Or.inr hnew, (mem_instantiateEdgeType_uses hnew M.uPrime).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hnew M.vPrime).mpr (Or.inr rfl)⟩
  have htype_it : edgeType M.iteration M.uPrime M.vPrime = M.edgeSig :=
    edgeType_of_coveringFacts_eq_instantiate huv'.ne hcov_it
  have hw_it : edgeWeight M.iteration M.uPrime M.vPrime = Q.criticalWeight := by
    rw [edgeWeight_eq_card_edgeType, htype_it, M.card_edgeSig]
  have hcov_other {a b : ℕ} (hab : a ≠ b)
      (hnp : ¬ (a = M.uPrime ∧ b = M.vPrime) ∧ ¬ (a = M.vPrime ∧ b = M.uPrime)) :
      coveringFacts M.iteration a b = coveringFacts M.fineDissoc a b := by
    ext F
    simp only [mem_coveringFacts_iff_uses hab, M.iteration_eq_fineDissoc_union, Finset.mem_union]
    refine ⟨?_, fun ⟨hfd, ha, hb⟩ ↦ ⟨Or.inl hfd, ha, hb⟩⟩
    rintro ⟨hfd | hnew, ha, hb⟩
    · exact ⟨hfd, ha, hb⟩
    · have h1 := (mem_instantiateEdgeType_uses hnew a).mp ha
      have h2 := (mem_instantiateEdgeType_uses hnew b).mp hb
      omega
  have hLE : leftExtraFacts M.iteration M.uPrime M.vPrime ⊆
      ((leftExtraFacts M.I M.u M.v).erase M.FL).image (Fact.map (replaceConst M.u M.uPrime)) := by
    intro F hF
    rw [mem_leftExtraFacts_iff huv'.ne] at hF
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨x, hxu', hxv', hcov, hnss, htri⟩
    · rw [M.iteration_eq_fineDissoc_union] at hFi
      rcases Finset.mem_union.mp hFi with hfd | hnew
      · simp only [CriticalModel.fineDissoc, Finset.mem_union] at hfd
        rcases hfd with (((h0 | ha) | hb) | hc) | hd
        · exact absurd (Or.inl h1.symm) (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).1
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hGne, hGL⟩ := Finset.mem_erase.mp hG
          have hGI := (mem_leftIncidentFacts.mp hGL).1
          have hnu' := (M.not_uses_prime hGI).1
          simp only [Fact.map_fst, Fact.map_snd, replaceConst_ite] at h1 h2
          have hg1 : G.fst = M.u := by
            split_ifs at h1 with h
            · exact h
            · exact absurd (Or.inl h1.symm) hnu'
          have hg2 : G.snd = M.u := by
            split_ifs at h2 with h
            · exact h
            · exact absurd (Or.inr h2.symm) hnu'
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
            ⟨hGne, (mem_leftExtraFacts_iff huv).mpr (Or.inl ⟨hGI, hg1, hg2⟩)⟩)
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
          have hGI := (mem_rightIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).2).mp (Or.inl h1.symm) with
            ⟨_, _⟩ | ⟨_, _, hx⟩
          · omega
          · exact absurd hx (M.not_uses_prime hGI).1
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hnew <;> dsimp at h1 h2 <;> omega
    · rw [hcov_other hxu'.symm ⟨fun h ↦ hxv' h.2, fun h ↦ huv'.ne h.1⟩] at hcov
      have hxu : x ≠ M.u := fun r ↦ hnuu' (isEdge_comm.mp ⟨hu.ne', F, by subst r; exact hcov⟩)
      have hxv : x ≠ M.v := by
        rintro rfl
        have ht_u'v : edgeType M.iteration M.uPrime M.v = M.edgeSig :=
          edgeType_of_coveringFacts_eq_instantiate hv.ne'
            ((hcov_other hv.ne' ⟨by omega, by omega⟩).trans hc2)
        rw [htype_it, ht_u'v] at htri
        rcases htri with ⟨_, hv'v⟩ | hne'
        · obtain ⟨G, hG⟩ := (isEdge_comm.mp hv'v).2
          rw [hcov_other (hv.trans huv').ne ⟨by omega, by omega⟩] at hG
          exact hnvv' ⟨(hv.trans huv').ne, G, hG⟩
        · exact hne' rfl
      have hcf := (hrest x hxu hxv hxu' hxv').2.2.2
      rw [hcf] at hcov
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hcov
      obtain ⟨hGe, hGu, hGx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      have hcovI : G ∈ coveringFacts M.I M.u x :=
        (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hGI, hGu, hGx⟩
      have htx : edgeType M.iteration M.uPrime x = edgeType (M.I.erase M.FL) M.u x := by
        have hcv := (hcov_other hxu'.symm ⟨by omega, by omega⟩).trans hcf
        ext lbl
        refine (?_ : lbl ∈ edgeType M.iteration M.uPrime x ↔
            lbl ∈ edgeType ((coveringFacts (M.I.erase M.FL) M.u x).image
              (Fact.map (replaceConst M.u M.uPrime))) M.uPrime x).trans
          (edgeType_image_replace_left hxu.symm hxu'.symm hu.ne lbl)
        rw [mem_edgeType_iff_covering hxu'.symm, hcv, mem_edgeType, and_iff_right hxu'.symm]
      have hsubI : edgeType M.iteration M.uPrime x ⊆ edgeType M.I M.u x :=
        htx ▸ edgeType_mono (Finset.erase_subset M.FL M.I) M.u x
      rw [htype_it] at hnss htri
      have hnssI : ¬ (edgeType M.I M.u x ⊂ M.edgeSig) := fun hss ↦
        hnss (Finset.ssubset_of_subset_of_ssubset hsubI hss)
      refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨hGne, (mem_leftExtraFacts_iff huv).mpr (Or.inr ⟨x, hxu, hxv, hcovI, hnssI, ?_⟩)⟩)
      by_cases heqI : edgeType M.I M.u x = M.edgeSig
      · have heqIt : edgeType M.iteration M.uPrime x = M.edgeSig :=
          (heqI ▸ hsubI).eq_of_not_ssubset hnss
        rcases htri with ⟨_, hv'x⟩ | hne'
        · obtain ⟨H, hH⟩ := (isEdge_comm.mp hv'x).2
          rw [hcov_other hxv' ⟨by omega, by omega⟩, (hrest x hxu hxv hxu' hxv').2.2.1] at hH
          obtain ⟨H₀, hH₀, _⟩ := Finset.mem_image.mp hH
          exact Or.inl ⟨⟨hxu.symm, G, hcovI⟩,
            isEdge_comm.mp (IsEdge.mono (Finset.erase_subset M.FR M.I) ⟨hxv, H₀, hH₀⟩)⟩
        · exact absurd heqIt hne'
      · exact Or.inr heqI
  have hRE : rightExtraFacts M.iteration M.uPrime M.vPrime ⊆
      ((rightExtraFacts M.I M.u M.v).erase M.FR).image (Fact.map (replaceConst M.v M.vPrime)) := by
    intro F hF
    rw [mem_rightExtraFacts_iff huv'.ne] at hF
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨w, hwv', hwu', hcov, hnss, htri⟩
    · rw [M.iteration_eq_fineDissoc_union] at hFi
      rcases Finset.mem_union.mp hFi with hfd | hnew
      · simp only [CriticalModel.fineDissoc, Finset.mem_union] at hfd
        rcases hfd with (((h0 | ha) | hb) | hc) | hd
        · exact absurd (Or.inl h1.symm) (M.not_uses_prime (Finset.mem_sdiff.mp h0).1).2
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp ha <;> dsimp at h1 h2 <;> omega
        · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hb <;> dsimp at h1 h2 <;> omega
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hc
          have hGI := (mem_leftIncidentFacts.mp (Finset.mem_erase.mp hG).2).1
          rcases (map_replaceConst_uses (M.not_uses_prime hGI).1).mp (Or.inl h1.symm) with
            ⟨_, _⟩ | ⟨_, _, hx⟩
          · omega
          · exact absurd hx (M.not_uses_prime hGI).2
        · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hGne, hGR⟩ := Finset.mem_erase.mp hG
          have hGI := (mem_rightIncidentFacts.mp hGR).1
          have hnv' := (M.not_uses_prime hGI).2
          simp only [Fact.map_fst, Fact.map_snd, replaceConst_ite] at h1 h2
          have hg1 : G.fst = M.v := by
            split_ifs at h1 with h
            · exact h
            · exact absurd (Or.inl h1.symm) hnv'
          have hg2 : G.snd = M.v := by
            split_ifs at h2 with h
            · exact h
            · exact absurd (Or.inr h2.symm) hnv'
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
            ⟨hGne, (mem_rightExtraFacts_iff huv).mpr (Or.inl ⟨hGI, hg1, hg2⟩)⟩)
      · obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hnew <;> dsimp at h1 h2 <;> omega
    · rw [hcov_other hwv' ⟨fun h ↦ hwu' h.1, fun h ↦ huv'.ne' h.2⟩] at hcov
      have hwv : w ≠ M.v := fun r ↦ hnvv' ⟨(hv.trans huv').ne, F, by subst r; exact hcov⟩
      have hwu : w ≠ M.u := by
        rintro rfl
        have ht_uv' : edgeType M.iteration M.u M.vPrime = M.edgeSig :=
          edgeType_of_coveringFacts_eq_instantiate (hu.trans huv').ne
            ((hcov_other (hu.trans huv').ne ⟨by omega, by omega⟩).trans hc1)
        rw [htype_it, ht_uv'] at htri
        rcases htri with ⟨hu'u, _⟩ | hne'
        · obtain ⟨G, hG⟩ := (isEdge_comm.mp hu'u).2
          rw [hcov_other hu.ne ⟨by omega, by omega⟩] at hG
          exact hnuu' ⟨hu.ne, G, hG⟩
        · exact hne' rfl
      have hcf := (hrest w hwu hwv hwu' hwv').2.2.1
      rw [hcf] at hcov
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hcov
      obtain ⟨hGe, hGw, hGv⟩ := (mem_coveringFacts_iff_uses hwv).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      have hcovI : G ∈ coveringFacts M.I w M.v :=
        (mem_coveringFacts_iff_uses hwv).mpr ⟨hGI, hGw, hGv⟩
      have htw : edgeType M.iteration w M.vPrime = edgeType (M.I.erase M.FR) w M.v := by
        have hcv := (hcov_other hwv' ⟨by omega, by omega⟩).trans hcf
        ext lbl
        refine (?_ : lbl ∈ edgeType M.iteration w M.vPrime ↔
            lbl ∈ edgeType ((coveringFacts (M.I.erase M.FR) w M.v).image
              (Fact.map (replaceConst M.v M.vPrime))) w M.vPrime).trans
          (edgeType_image_replace_right hwv hwv' (hv.trans huv').ne lbl)
        rw [mem_edgeType_iff_covering hwv', hcv, mem_edgeType, and_iff_right hwv']
      have hsubI : edgeType M.iteration w M.vPrime ⊆ edgeType M.I w M.v :=
        htw ▸ edgeType_mono (Finset.erase_subset M.FR M.I) w M.v
      rw [htype_it] at hnss htri
      have hnssI : ¬ (edgeType M.I w M.v ⊂ M.edgeSig) := fun hss ↦
        hnss (Finset.ssubset_of_subset_of_ssubset hsubI hss)
      refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨hGne, (mem_rightExtraFacts_iff huv).mpr (Or.inr ⟨w, hwv, hwu, hcovI, hnssI, ?_⟩)⟩)
      by_cases heqI : edgeType M.I w M.v = M.edgeSig
      · have heqIt : edgeType M.iteration w M.vPrime = M.edgeSig :=
          (heqI ▸ hsubI).eq_of_not_ssubset hnss
        rcases htri with ⟨hu'w, _⟩ | hne'
        · obtain ⟨H, hH⟩ := hu'w.2
          rw [hcov_other hwu'.symm ⟨by omega, by omega⟩, (hrest w hwu hwv hwu' hwv').2.2.2] at hH
          obtain ⟨H₀, hH₀, _⟩ := Finset.mem_image.mp hH
          exact Or.inl ⟨IsEdge.mono (Finset.erase_subset M.FL M.I) ⟨hwu.symm, H₀, hH₀⟩,
            isEdge_comm.mp ⟨hwv, G, hcovI⟩⟩
        · exact absurd heqIt hne'
      · exact Or.inr heqI
  have hdisj : Disjoint (leftExtraFacts M.I M.u M.v) (rightExtraFacts M.I M.u M.v) :=
    Finset.disjoint_left.mpr fun F hL hR ↦
      (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
        (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.1
  have hex_lt : extraWeight M.iteration M.uPrime M.vPrime < Q.criticalExtraWeight := by
    have hsum : (leftExtraFacts M.I M.u M.v).card + (rightExtraFacts M.I M.u M.v).card =
        Q.criticalExtraWeight :=
      (Finset.card_union_of_disjoint hdisj).symm.trans M.extraWeight_eq
    have hle : extraWeight M.iteration M.uPrime M.vPrime ≤
        ((leftExtraFacts M.I M.u M.v).erase M.FL).card +
        ((rightExtraFacts M.I M.u M.v).erase M.FR).card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_le_card hLE).trans Finset.card_image_le)
          ((Finset.card_le_card hRE).trans Finset.card_image_le))
    have h1 := Finset.card_erase_le (s := leftExtraFacts M.I M.u M.v) (a := M.FL)
    have h2 := Finset.card_erase_le (s := rightExtraFacts M.I M.u M.v) (a := M.FR)
    rcases hex_choice with hL | hR
    · have : M.FL ∈ leftExtraFacts M.I M.u M.v := hL
      have := Finset.card_erase_lt_of_mem this; omega
    · have : M.FR ∈ rightExtraFacts M.I M.u M.v := hR
      have := Finset.card_erase_lt_of_mem this; omega
  have hQd : Q (extDissoc M.iteration M.uPrime M.vPrime) :=
    Q.extDissoc_of_extraWeight_lt hQ hQit hw_it hex_lt
  refine hQ hQd ?_
  set m := freshBase M.iteration + M.uPrime + M.vPrime
  have hm_dom : ∀ z ∈ dom M.iteration, z < m := fun z hz ↦ by
    have := (lt_freshBase_of_mem_dom hz); dsimp [m]; omega
  let h (x : ℕ) : ℕ := if x = m then M.u else if x = m + 1 then M.v else x
  have hfix : ∀ z ∈ dom M.iteration, h z = z := fun z hz ↦ by
    have := hm_dom z hz; simp [h, show z ≠ m by omega, show z ≠ m + 1 by omega]
  have hfd_dom : ∀ z ∈ dom M.fineDissoc, h z = z := fun z hz ↦
    hfix z (dom_mono (by rw [M.iteration_eq_fineDissoc_union]; exact Finset.subset_union_left) hz)
  have hu'_fix : h M.uPrime = M.uPrime := by
    obtain ⟨⟨R₀, b₀⟩, hlbl⟩ := M.edgeSig_nonempty
    have hF : mkEdgeFact (R₀, b₀) M.uPrime M.v ∈ M.fineDissoc :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hlbl)))
    exact hfd_dom _ (mem_dom.mpr ⟨_, hF, by simp [mkEdgeFact_uses_iff]⟩)
  have hv'_fix : h M.vPrime = M.vPrime := by
    obtain ⟨⟨R₀, b₀⟩, hlbl⟩ := M.edgeSig_nonempty
    have hF : mkEdgeFact (R₀, b₀) M.u M.vPrime ∈ M.fineDissoc :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlbl))))
    exact hfd_dom _ (mem_dom.mpr ⟨_, hF, by simp [mkEdgeFact_uses_iff]⟩)
  have hsub_u'v : M.edgeSig ⊆ edgeType M.fineDissoc M.uPrime M.v := fun ⟨R, b⟩ hlbl ↦
    mem_edgeType.mpr ⟨hv.ne', Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (by cases b <;> exact Finset.mem_image_of_mem _ hlbl)))⟩
  have hsub_uv' : M.edgeSig ⊆ edgeType M.fineDissoc M.u M.vPrime := fun ⟨R, b⟩ hlbl ↦
    mem_edgeType.mpr ⟨(hu.trans huv').ne, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (by cases b <;> exact Finset.mem_image_of_mem _ hlbl))))⟩
  have hcore : ∀ F ∈ M.iteration \ coveringFacts M.iteration M.uPrime M.vPrime,
      F.map h ∈ M.fineDissoc := fun F hF ↦ by
    obtain ⟨hFi, hnc⟩ := Finset.mem_sdiff.mp hF
    rw [Fact.map_congr (h := id) (hfix _ (fst_mem_dom hFi)) (hfix _ (snd_mem_dom hFi)), Fact.map_id]
    rw [hcov_it] at hnc
    rw [M.iteration_eq_fineDissoc_union] at hFi
    exact (Finset.mem_union.mp hFi).resolve_right hnc
  have hedge : IsEdge M.iteration M.uPrime M.vPrime :=
    edgeType_nonempty_iff.mp (htype_it.symm ▸ M.edgeSig_nonempty)
  have hcpL : ∀ F ∈ copyEdge M.iteration M.uPrime M.vPrime M.uPrime (m + 1),
      F.map h ∈ M.fineDissoc := fun F hF ↦ by
    rw [copyEdge_eq_instantiateEdgeType, htype_it] at hF
    refine map_mem_of_edgeType_subset ?_ hF
    simpa [hu'_fix, h] using hsub_u'v
  have hcpR : ∀ F ∈ copyEdge M.iteration M.uPrime M.vPrime m M.vPrime,
      F.map h ∈ M.fineDissoc := fun F hF ↦ by
    rw [copyEdge_eq_instantiateEdgeType, htype_it] at hF
    refine map_mem_of_edgeType_subset ?_ hF
    simpa [hv'_fix, h] using hsub_uv'
  have hnl : IsNonLeafEdge M.iteration M.uPrime M.vPrime := by
    obtain ⟨⟨R₀, b₀⟩, hlbl⟩ := M.edgeSig_nonempty
    refine ⟨hedge, ⟨mkEdgeFact (R₀, b₀) M.uPrime M.v, mem_leftIncidentFacts.mpr ⟨?_, ?_, ?_⟩⟩,
      ⟨mkEdgeFact (R₀, b₀) M.u M.vPrime, mem_rightIncidentFacts.mpr ⟨?_, ?_, ?_⟩⟩⟩
    · rw [M.iteration_eq_fineDissoc_union]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlbl))))
    · simp [mkEdgeFact_uses_iff]
    · simp [mkEdgeFact_uses_iff]; omega
    · rw [M.iteration_eq_fineDissoc_union]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlbl)))))
    · simp [mkEdgeFact_uses_iff]
    · simp [mkEdgeFact_uses_iff]; omega
  rw [extDissoc_eq_dissoc hnl]
  refine ⟨h, fun F hF ↦ ?_⟩
  rw [mem_dissoc] at hF
  rcases hF with h0 | h1 | h2
  · exact hcore F (Finset.mem_sdiff.mpr h0)
  · exact hcpL F h1
  · exact hcpR F h2

/-- Contrapositive of **Claim 6.4** (`iter.tex:135–141, 494`): if all critical models of `Q` are
iterable, then `Q.criticalExtraWeight = 0`. -/
theorem criticalExtraWeight_eq_zero_of_forall_iterable {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) (hall : ∀ M' : CriticalModel Q, M'.IsIterable) :
    Q.criticalExtraWeight = 0 := by
  by_contra hne
  obtain ⟨M', hM'⟩ := exists_nonIterable_of_criticalExtraWeight_pos hQ M (Nat.pos_of_ne_zero hne)
  exact hM' (hall M')


end FineDissoc

end Papers.arxiv_2209_11177
