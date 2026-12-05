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
import Mathlib.Data.Finset.Card

/-!
# Soundness on Bad Subinstances of Saturated Codings (Section 5, Part II: Proposition 5.10)

Formalizes **Proposition 5.10** (`CriticalModel.not_query_of_isBadSat`,
`noniter.tex:618–926`) of Antoine Amarilli, *"Uniform Reliability for Unbounded
Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`), proving under standard Lean axioms
that for every non-iterable critical model `M` of a homomorphism-closed query `Q`, every `q > 0`,
and every bad subinstance `J ⊆ I_{G, q}`, we have `¬ Q J`.
-/

public section

namespace Papers.arxiv_2209_11177

section SaturatedBad

variable {σ : Type} [DecidableEq σ]

/-- **Proposition 5.10** (`\label{prp:bad2}`, `noniter.tex:618–926`): if `M` is non-iterable and
`Q` is homomorphism-closed, then for every `q > 0` and every bad subinstance `J ⊆ I_{G, q}`,
`¬ Q J`. -/
theorem CriticalModel.not_query_of_isBadSat {Q : Query σ} (hQ : Q.IsHomClosed)
    {M : CriticalModel Q} (hnonit : M.IsNonIterable) {G : BipartiteGraph} {q : ℕ} (hq : 0 < q)
    {J : DBInstance σ} (hJ : J ⊆ M.saturatedCoding G q) (hbad : M.IsBadSat G J) :
    ¬ Q J := by
  -- Step 0: Collapse `q > 0` saturated copies to `q = 1` (`noniter.tex:640–650`)
  let collapse (z : ℕ) : ℕ :=
    if z % 5 = 3 then satTC 1 ((z / 5) / q) 0
    else if z % 5 = 4 then satWC 1 ((z / 5) / q) 0
    else z
  have hc0 (x : ℕ) : collapse (satBase x) = satBase x := by simp [collapse]
  have hcU (i : ℕ) : collapse (satU i) = satU i := by simp [collapse]
  have hcV (j : ℕ) : collapse (satV j) = satV j := by simp [collapse]
  have hcT (a p : ℕ) (hp : p < q) : collapse (satTC q a p) = satTC 1 a 0 := by
    have h2 : (a * q + p) / q = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hp, add_zero]
    simp [collapse, h2]
  have hcW (b p : ℕ) (hp : p < q) : collapse (satWC q b p) = satWC 1 b 0 := by
    have h2 : (b * q + p) / q = b := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hp, add_zero]
    simp [collapse, h2]
  set J₀ : DBInstance σ := J.image (Fact.map collapse)
  have hJ₀_sub : J₀ ⊆ M.saturatedCoding G 1 := by
    intro F' hF'
    obtain ⟨F, hFJ, rfl⟩ := Finset.mem_image.mp hF'
    have hFC := hJ hFJ
    simp only [mem_saturatedCoding] at hFC
    rcases hFC with hB | hS | hA
    · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hB
      have hm : (K.map satBase).map collapse = K.map satBase :=
        Fact.ext rfl (hc0 K.fst) (hc0 K.snd)
      rw [hm]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hB)
    · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
      have hp' := Finset.mem_range.mp hp
      refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨0, by simp, ?_⟩))
      simp only [mem_satCopy] at hFp
      rcases hFp with h1 | h2 | h3
      · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
        have he (x : ℕ) : collapse (M.satEmbed q 0 0 p x) = M.satEmbed 1 0 0 0 x := by
          rcases M.satEmbed_cases q 0 0 p x with
            ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨_, _, hT, e⟩ | ⟨_, _, hW, e⟩ | ⟨hu, hv, hT, hW, e⟩
          · rw [e, hcU, M.satEmbed_u]
          · rw [e, hcV, M.satEmbed_v]
          · rw [e, hcT _ p hp', M.satEmbed_of_mem_satT _ _ _ _ hT]
          · rw [e, hcW _ p hp', M.satEmbed_of_mem_satW _ _ _ _ hW]
          · rw [e, hc0, M.satEmbed_of_notMem _ _ _ _ hu hv hT hW]
        have hKmap : K.map (M.satEmbed 1 0 0 0) = (K.map (M.satEmbed q 0 0 p)).map collapse :=
          Fact.ext rfl (he K.fst).symm (he K.snd).symm
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨K, hK, hKmap⟩))
      · obtain ⟨⟨i, a⟩, hia, hFi⟩ := Finset.mem_biUnion.mp h2
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(i, a), hia, ?_⟩))
        have hm : F.map collapse ∈
            instantiateEdgeType M.edgeSig (collapse (satU i)) (collapse (satTC q a p)) := by
          rw [← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hFi
        rwa [hcU, hcT a p hp'] at hm
      · obtain ⟨⟨j, b⟩, hjb, hFj⟩ := Finset.mem_biUnion.mp h3
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(j, b), hjb, ?_⟩)
        have hm : F.map collapse ∈
            instantiateEdgeType M.edgeSig (collapse (satWC q b p)) (collapse (satV j)) := by
          rw [← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hFj
        rwa [hcW b p hp', hcV] at hm
    · have hfix : F.map collapse = F := by
        have hok : F.fst % 5 ≠ 3 ∧ F.fst % 5 ≠ 4 ∧ F.snd % 5 ≠ 3 ∧ F.snd % 5 ≠ 4 := by
          have hA' := hA
          simp only [mem_satActiveFacts] at hA'
          rcases hA' with hL | hR | hE
          · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
            rcases mod5_satLeft hi with ⟨a, b | b⟩ | ⟨b, a⟩ <;> simp [a, b]
          · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
            rcases mod5_satRight hj with ⟨a, b | b⟩ | ⟨b, a⟩ <;> simp [a, b]
          · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
            rcases mod5_satEdge he with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
        exact Fact.ext rfl (by simp [collapse, hok.1, hok.2.1])
          (by simp [collapse, hok.2.2.1, hok.2.2.2])
      rw [hfix]; exact Finset.mem_union_right _ hA
  have hJ₀_bad : M.IsBadSat G J₀ := by
    rintro ⟨e, he, hL, hR, hE⟩
    have hact_back : ∀ {F}, F ∈ M.satActiveFacts G → F ∈ J₀ → F ∈ J := fun {F} hFA hFJ₀ ↦ by
      obtain ⟨K, hKJ, heq⟩ := Finset.mem_image.mp hFJ₀
      have hKnot34 : K.fst % 5 ≠ 3 ∧ K.fst % 5 ≠ 4 ∧ K.snd % 5 ≠ 3 ∧ K.snd % 5 ≠ 4 := by
        have hFnot : F.fst % 5 ≠ 3 ∧ F.fst % 5 ≠ 4 ∧ F.snd % 5 ≠ 3 ∧ F.snd % 5 ≠ 4 := by
          simp only [mem_satActiveFacts] at hFA
          rcases hFA with h1 | h2 | h3
          · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h1
            rcases mod5_satLeft h with ⟨a, b | b⟩ | ⟨b, a⟩ <;> simp [a, b]
          · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h2
            rcases mod5_satRight h with ⟨a, b | b⟩ | ⟨b, a⟩ <;> simp [a, b]
          · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h3
            rcases mod5_satEdge h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
        have hmod_pres (z : ℕ) : collapse z % 5 = z % 5 := by
          simp only [collapse]
          split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · rfl
        rw [← heq] at hFnot; simpa [hmod_pres] using hFnot
      have hKeq : K.map collapse = K := Fact.ext rfl
        (by simp [collapse, hKnot34.1, hKnot34.2.1])
        (by simp [collapse, hKnot34.2.2.1, hKnot34.2.2.2])
      rwa [← heq, hKeq]
    obtain ⟨hi, hj⟩ := G.valid he
    exact hbad ⟨e, he,
      fun F hF ↦ hact_back (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨e.1, hi, hF⟩))) (hL hF),
      fun F hF ↦ hact_back (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e.2, hj, hF⟩))) (hR hF),
      fun F hF ↦ hact_back (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, he, hF⟩)) (hE hF)⟩
  intro hQJ
  have hQJ₀ : Q J₀ := hQ hQJ (hasHom_image J collapse)
  -- Classify left/right vertices of `G` as complete, extra-incomplete, or `FL`/`FR`-incomplete
  let exLeftOf (i : ℕ) : DBInstance σ :=
    (leftExtraFacts M.I M.u M.v).image (Fact.map fun x ↦ if x = M.u then satU i else satBase x)
  let exRightOf (j : ℕ) : DBInstance σ :=
    (rightExtraFacts M.I M.u M.v).image (Fact.map fun x ↦ if x = M.v then satV j else satBase x)
  let isExtraIncL (i : ℕ) : Prop := ¬ exLeftOf i ⊆ J₀
  let isExtraIncR (j : ℕ) : Prop := ¬ exRightOf j ⊆ J₀
  let isFLInc (i : ℕ) : Prop := ¬ M.IsLeftComplete J₀ i ∧ exLeftOf i ⊆ J₀
  let isFRInc (j : ℕ) : Prop := ¬ M.IsRightComplete J₀ j ∧ exRightOf j ⊆ J₀
  classical
  -- Optional copy element `x_L` (if `FL ∈ leftCopyFacts`) and `x_R` (if `FR ∈ rightCopyFacts`)
  let hasXL : Prop := ∃ x ∈ leftCopyElems M.I M.u M.v, M.FL ∈ coveringFacts M.I M.u x
  let hasXR : Prop := ∃ x ∈ rightCopyElems M.I M.u M.v, M.FR ∈ coveringFacts M.I x M.v
  have hFLInc_spec : ∀ {i}, isFLInc i →
      ∃ x ∈ leftCopyElems M.I M.u M.v, M.FL ∈ coveringFacts M.I M.u x ∧
        edgeType J₀ (satU i) (satBase x) ⊂ M.edgeSig ∧
        ∀ y ∈ leftCopyElems M.I M.u M.v, M.FL.Uses y → y = x := by
    intro i ⟨hnL, hexL⟩
    obtain ⟨F', hF'L, hF'nJ⟩ := Finset.not_subset.mp hnL
    obtain ⟨F, hFraw, rfl⟩ := Finset.mem_image.mp hF'L
    obtain ⟨hFLI, hFntw⟩ := Finset.mem_filter.mp hFraw
    have hFnex : F ∉ leftExtraFacts M.I M.u M.v :=
      fun h ↦ hF'nJ (hexL (Finset.mem_image_of_mem _ h))
    have hFng : F ∉ leftGarbageFacts M.I M.u M.v := by
      have : leftGarbageFacts M.I M.u M.v = ∅ := (Finset.union_eq_empty.mp M.clean).1
      simp [this]
    have hFcp : F ∈ leftCopyFacts M.I M.u M.v := by
      by_contra hnc; exact hFnex (Finset.mem_sdiff.mpr ⟨hFLI, Finset.notMem_union.mpr ⟨hFng, hnc⟩⟩)
    obtain ⟨x, hx, hFcov⟩ := Finset.mem_biUnion.mp hFcp
    have hx_nT : x ∉ M.satT := fun hT ↦ by
      have hFx := ((mem_coveringFacts_iff_uses (Finset.mem_filter.mp hx).2.2.1.1.1).mp hFcov).2.2
      simp only [usesSatTW_eq_false_iff] at hFntw
      rcases hFx with rfl | rfl <;> [exact hFntw.1 hT; exact hFntw.2.2.1 hT]
    have hFL_uses_x : M.FL.Uses x := by
      by_contra hnu; exact hx_nT (Finset.mem_filter.mpr ⟨hx, hnu⟩)
    have hxu : M.u ≠ x := (Finset.mem_filter.mp hx).2.2.1.1.1
    have hFL_cov : M.FL ∈ coveringFacts M.I M.u x :=
      (mem_coveringFacts_iff_uses hxu).mpr
        ⟨(mem_leftIncidentFacts.mp M.FL_mem).1, (mem_leftIncidentFacts.mp M.FL_mem).2.1, hFL_uses_x⟩
    have huniq : ∀ y ∈ leftCopyElems M.I M.u M.v, M.FL.Uses y → y = x := fun y hy hFLy ↦ by
      rcases (coveringFacts_uses_iff hFL_cov y).mp hFLy with rfl | rfl
      · exact absurd rfl (Finset.mem_filter.mp hy).2.2.1.1.1
      · rfl
    have htype_sub : edgeType J₀ (satU i) (satBase x) ⊆ M.edgeSig := by
      intro ⟨R, dir⟩ hlbl
      have hmem := hJ₀_sub (mem_edgeType.mp hlbl).2
      have hact : mkEdgeFact (R, dir) (satU i) (satBase x) ∈ M.satLeftVertexFacts i := by
        simp only [mem_saturatedCoding, mem_satActiveFacts] at hmem
        rcases hmem with hB | hS | (hL | hR | hE)
        · have := mod5_satBase _ hB; cases dir <;> simp at this
        · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
          have := mod5_satCopy (Finset.mem_range.mp hp) hFp
          cases dir <;> simp at this
        · obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hL
          have hi_eq : i' = i := by
            rcases mod5_satLeft hi' with ⟨a, _⟩ | ⟨a, _⟩ <;>
              cases dir <;> simp at a <;> exact a.symm
          rwa [hi_eq] at hi'
        · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hR
          rcases mod5_satRight hj' with ⟨a, _⟩ | ⟨a, _⟩ <;> cases dir <;> simp at a
        · obtain ⟨e', _, he'⟩ := Finset.mem_biUnion.mp hE
          rcases mod5_satEdge he' with ⟨a, b⟩ | ⟨a, b⟩ <;> cases dir <;> simp at a b
      obtain ⟨K, hK, heq⟩ := Finset.mem_image.mp hact
      have hKI : K = mkEdgeFact (R, dir) M.u x := by
        have h1 {y} (h : (if y = M.u then satU i else satBase y) = satU i) : y = M.u := by
          split_ifs at h with hy
          · exact hy
          · exact (satBase_ne_satU _ _ h).elim
        have h2 {y} (h : (if y = M.u then satU i else satBase y) = satBase x) : y = x := by
          split_ifs at h
          · exact (satU_ne_satBase _ _ h).elim
          · exact satBase_inj.mp h
        cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff, Fact.map_rel,
          Fact.map_fst, Fact.map_snd] at heq
        · exact Fact.ext heq.1 (h2 heq.2.1) (h1 heq.2.2)
        · exact Fact.ext heq.1 (h1 heq.2.1) (h2 heq.2.2)
      have htx : edgeType M.I M.u x = M.edgeSig := (Finset.mem_filter.mp hx).2.2.1.2
      rw [← htx]
      exact mem_edgeType.mpr ⟨hxu, hKI ▸ (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK).1).1⟩
    have htype_ne : edgeType J₀ (satU i) (satBase x) ≠ M.edgeSig := fun heq ↦ hF'nJ <| by
      have htx : edgeType M.I M.u x = M.edgeSig := (Finset.mem_filter.mp hx).2.2.1.2
      rw [← instantiateEdgeType_edgeType, htx] at hFcov
      obtain ⟨⟨R, dir⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFcov
      have hlbl' : (R, dir) ∈ edgeType J₀ (satU i) (satBase x) := heq.symm ▸ hlbl
      have hmem := (mem_edgeType.mp hlbl').2
      cases dir <;> simpa [hxu.symm] using hmem
    exact ⟨x, hx, hFL_cov, Finset.ssubset_iff_subset_ne.mpr ⟨htype_sub, htype_ne⟩, huniq⟩
  have hFRInc_spec : ∀ {j}, isFRInc j →
      ∃ x ∈ rightCopyElems M.I M.u M.v, M.FR ∈ coveringFacts M.I x M.v ∧
        edgeType J₀ (satBase x) (satV j) ⊂ M.edgeSig ∧
        ∀ y ∈ rightCopyElems M.I M.u M.v, M.FR.Uses y → y = x := by
    intro j ⟨hnR, hexR⟩
    obtain ⟨F', hF'R, hF'nJ⟩ := Finset.not_subset.mp hnR
    obtain ⟨F, hFraw, rfl⟩ := Finset.mem_image.mp hF'R
    obtain ⟨hFRI, hFntw⟩ := Finset.mem_filter.mp hFraw
    have hFnex : F ∉ rightExtraFacts M.I M.u M.v :=
      fun h ↦ hF'nJ (hexR (Finset.mem_image_of_mem _ h))
    have hFng : F ∉ rightGarbageFacts M.I M.u M.v := by
      have : rightGarbageFacts M.I M.u M.v = ∅ := (Finset.union_eq_empty.mp M.clean).2
      simp [this]
    have hFcp : F ∈ rightCopyFacts M.I M.u M.v := by
      by_contra hnc; exact hFnex (Finset.mem_sdiff.mpr ⟨hFRI, Finset.notMem_union.mpr ⟨hFng, hnc⟩⟩)
    obtain ⟨x, hx, hFcov⟩ := Finset.mem_biUnion.mp hFcp
    have hx_nW : x ∉ M.satW := fun hW ↦ by
      have hFx := ((mem_coveringFacts_iff_uses (Finset.mem_filter.mp hx).2.2.1.1.1).mp hFcov).2.1
      simp only [usesSatTW_eq_false_iff] at hFntw
      rcases hFx with rfl | rfl <;> [exact hFntw.2.1 hW; exact hFntw.2.2.2 hW]
    have hFR_uses_x : M.FR.Uses x := by
      by_contra hnu; exact hx_nW (Finset.mem_filter.mpr ⟨hx, hnu⟩)
    have hxv : x ≠ M.v := (Finset.mem_filter.mp hx).2.2.1.1.1
    have hFR_cov : M.FR ∈ coveringFacts M.I x M.v :=
      (mem_coveringFacts_iff_uses hxv).mpr
        ⟨(mem_rightIncidentFacts.mp M.FR_mem).1, hFR_uses_x,
          (mem_rightIncidentFacts.mp M.FR_mem).2.1⟩
    have huniq : ∀ y ∈ rightCopyElems M.I M.u M.v, M.FR.Uses y → y = x := fun y hy hFRy ↦ by
      rcases (coveringFacts_uses_iff hFR_cov y).mp hFRy with rfl | rfl
      · rfl
      · exact absurd rfl (Finset.mem_filter.mp hy).2.2.1.1.1
    have htype_sub : edgeType J₀ (satBase x) (satV j) ⊆ M.edgeSig := by
      intro ⟨R, dir⟩ hlbl
      have hmem := hJ₀_sub (mem_edgeType.mp hlbl).2
      have hact : mkEdgeFact (R, dir) (satBase x) (satV j) ∈ M.satRightVertexFacts j := by
        simp only [mem_saturatedCoding, mem_satActiveFacts] at hmem
        rcases hmem with hB | hS | (hL | hR | hE)
        · have := mod5_satBase _ hB; cases dir <;> simp at this
        · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
          have := mod5_satCopy (Finset.mem_range.mp hp) hFp
          cases dir <;> simp at this
        · obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hL
          rcases mod5_satLeft hi' with ⟨a, _⟩ | ⟨a, _⟩ <;> cases dir <;> simp at a
        · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hR
          have hj_eq : j' = j := by
            rcases mod5_satRight hj' with ⟨a, _⟩ | ⟨a, _⟩ <;>
              cases dir <;> simp at a <;> exact a.symm
          rwa [hj_eq] at hj'
        · obtain ⟨e', _, he'⟩ := Finset.mem_biUnion.mp hE
          rcases mod5_satEdge he' with ⟨a, b⟩ | ⟨a, b⟩ <;> cases dir <;> simp at a b
      obtain ⟨K, hK, heq⟩ := Finset.mem_image.mp hact
      have hKI : K = mkEdgeFact (R, dir) x M.v := by
        have h1 {y} (h : (if y = M.v then satV j else satBase y) = satV j) : y = M.v := by
          split_ifs at h with hy
          · exact hy
          · exact (satBase_ne_satV _ _ h).elim
        have h2 {y} (h : (if y = M.v then satV j else satBase y) = satBase x) : y = x := by
          split_ifs at h
          · exact (satV_ne_satBase _ _ h).elim
          · exact satBase_inj.mp h
        cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff, Fact.map_rel,
          Fact.map_fst, Fact.map_snd] at heq
        · exact Fact.ext heq.1 (h1 heq.2.1) (h2 heq.2.2)
        · exact Fact.ext heq.1 (h2 heq.2.1) (h1 heq.2.2)
      have htx : edgeType M.I x M.v = M.edgeSig := (Finset.mem_filter.mp hx).2.2.1.2
      rw [← htx]
      exact mem_edgeType.mpr ⟨hxv, hKI ▸ (mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK).1).1⟩
    have htype_ne : edgeType J₀ (satBase x) (satV j) ≠ M.edgeSig := fun heq ↦ hF'nJ <| by
      have htx : edgeType M.I x M.v = M.edgeSig := (Finset.mem_filter.mp hx).2.2.1.2
      rw [← instantiateEdgeType_edgeType, htx] at hFcov
      obtain ⟨⟨R, dir⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFcov
      have hlbl' : (R, dir) ∈ edgeType J₀ (satBase x) (satV j) := heq.symm ▸ hlbl
      have hmem := (mem_edgeType.mp hlbl').2
      cases dir <;> simpa [hxv] using hmem
    exact ⟨x, hx, hFR_cov, Finset.ssubset_iff_subset_ne.mpr ⟨htype_sub, htype_ne⟩, huniq⟩
  -- Helper: `edgeType` of `(satU i, satV j)` in `M.saturatedCoding G 1` is `M.edgeSig` for
  -- `(i,j)∈E`
  have hcode_edgeType : ∀ e ∈ G.E,
      edgeType (M.saturatedCoding G 1) (satU e.1) (satV e.2) = M.edgeSig := fun e he ↦ by
    ext ⟨R, dir⟩
    rw [mem_edgeType, and_iff_right (satU_ne_satV e.1 e.2)]
    constructor
    · intro hmem
      have _hm := hmem
      simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
      rcases _hm with hB | hS | (hL | hR | hE)
      · have := mod5_satBase _ hB; cases dir <;> simp at this
      · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
        have := mod5_satCopy (Finset.mem_range.mp hp) hFp
        cases dir <;> simp at this
      · obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hL
        rcases mod5_satLeft hi' with ⟨a, b | b⟩ | ⟨b, a⟩ <;> cases dir <;> simp at a b
      · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hR
        rcases mod5_satRight hj' with ⟨a, b | b⟩ | ⟨b, a⟩ <;> cases dir <;> simp at a b
      · obtain ⟨e', _, he'⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨⟨R', dir'⟩, hlbl, heq⟩ := Finset.mem_image.mp he'
        cases dir <;> cases dir'
        · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
        · exact (satU_ne_satV _ _ (Fact.mk.inj heq).2.1).elim
        · exact (satV_ne_satU _ _ (Fact.mk.inj heq).2.1).elim
        · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
    · intro hlbl
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, he,
          Finset.mem_image.mpr ⟨(R, dir), hlbl, by cases dir <;> rfl⟩⟩))
  -- Helper: for any complete edge `e = (i, j) ∈ G.E` in `J₀`, `extraFacts J₀ (satU i) (satV j)`
  -- is contained in `(exLeftOf i ∩ J₀) ∪ (exRightOf j ∩ J₀)`!
  have hextra_J₀_sub : ∀ e ∈ G.E, edgeType J₀ (satU e.1) (satV e.2) = M.edgeSig →
      extraFacts J₀ (satU e.1) (satV e.2) ⊆ (exLeftOf e.1 ∩ J₀) ∪ (exRightOf e.2 ∩ J₀) := by
    intro e he hte
    obtain ⟨hLE, hRE⟩ := extraFacts_mono_of_edgeType_eq
      (satU_ne_satV e.1 e.2) hJ₀_sub (hte.trans (hcode_edgeType e he).symm)
    have hLcode : leftExtraFacts (M.saturatedCoding G 1) (satU e.1) (satV e.2) ⊆ exLeftOf e.1 := by
      intro F hF
      obtain ⟨hLI, hngc⟩ := Finset.mem_sdiff.mp hF
      obtain ⟨hFC, hFu, _⟩ := mem_leftIncidentFacts.mp hLI
      have _hm := hFC
      simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
      rcases _hm with hB | hS | (hL | hR | hE)
      · have := mod5_satBase _ hB; rcases hFu with h | h <;> simp [← h] at this
      · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
        have hp0 : p = 0 := by simpa using hp
        subst hp0
        have _hm := hFp
        simp only [mem_satCopy] at _hm
        rcases _hm with h1 | h2 | h3
        · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
          have hnm (x : ℕ) (hxu : x ≠ M.u) : M.satEmbed 1 0 0 0 x ≠ satU e.1 := by
            rcases M.satEmbed_cases 1 0 0 0 x with
              ⟨rfl, _⟩ | ⟨_, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
            · exact (hxu rfl).elim
            · simp [e']
            · simp [e']
            · simp [e']
            · simp [e']
          obtain ⟨_, hnu, _⟩ := Finset.mem_filter.mp hK
          rcases hFu with h | h
          · exact absurd h.symm (hnm K.fst fun r ↦ hnu (Or.inl r.symm))
          · exact absurd h.symm (hnm K.snd fun r ↦ hnu (Or.inr r.symm))
        · -- Edge `(satU e.1, satTC 1 a 0)` is a left copy element of `(satU e.1, satV e.2)`!
          obtain ⟨⟨i', a⟩, hia, hFi⟩ := Finset.mem_biUnion.mp h2
          have hi' : i' = e.1 := by
            rcases (mem_instantiateEdgeType_uses hFi (satU e.1)).mp hFu with h | h
            · exact satU_inj.mp h.symm
            · exact (satU_ne_satTC _ _ _ _ h).elim
          subst hi'
          have hne_ut : satU e.1 ≠ satTC 1 a 0 := satU_ne_satTC e.1 1 a 0
          have htype_ut : edgeType (M.saturatedCoding G 1) (satU e.1) (satTC 1 a 0) =
            M.edgeSig := by
            ext ⟨R, dir⟩
            rw [mem_edgeType, and_iff_right hne_ut]
            refine ⟨fun hm ↦ ?_, fun hlbl ↦ Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(e.1, a), hia,
                  Finset.mem_image.mpr ⟨(R, dir), hlbl, by cases dir <;> rfl⟩⟩))⟩))⟩
            have _hm := hm
            simp only [mem_saturatedCoding] at _hm
            rcases _hm with hB | hS' | hA
            · have := mod5_satBase _ hB; cases dir <;> simp at this
            · obtain ⟨p', hp', hFp'⟩ := Finset.mem_biUnion.mp hS'
              have hp0' : p' = 0 := by simpa using hp'
              subst hp0'
              have _hm := hFp'
              simp only [mem_satCopy] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨K, hK, heq⟩ := Finset.mem_image.mp k1
                obtain ⟨_, hnu, _⟩ := Finset.mem_filter.mp hK
                have hnm (x) (hx : x ≠ M.u) : M.satEmbed 1 0 0 0 x ≠ satU e.1 := by
                  rcases M.satEmbed_cases 1 0 0 0 x with
                    ⟨rfl, _⟩ | ⟨_, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
                  · exact (hx rfl).elim
                  · simp [e']
                  · simp [e']
                  · simp [e']
                  · simp [e']
                cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff,
                  Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
                · exact absurd heq.2.2 (hnm K.snd fun r ↦ hnu (Or.inr r.symm))
                · exact absurd heq.2.1 (hnm K.fst fun r ↦ hnu (Or.inl r.symm))
              · obtain ⟨⟨i₂, a₂⟩, _, hk⟩ := Finset.mem_biUnion.mp k2
                obtain ⟨⟨R', dir'⟩, hlbl, heq⟩ := Finset.mem_image.mp hk
                cases dir <;> cases dir'
                · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
                · exact (satU_ne_satTC _ _ _ _ (Fact.mk.inj heq).2.1).elim
                · exact (satTC_ne_satU _ _ _ _ (Fact.mk.inj heq).2.1).elim
                · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
              · obtain ⟨⟨j₂, b₂⟩, _, hk⟩ := Finset.mem_biUnion.mp k3
                obtain ⟨⟨R', dir'⟩, _, heq⟩ := Finset.mem_image.mp hk
                cases dir <;> cases dir' <;> simp at heq
            · have _hm := hA
              simp only [mem_satActiveFacts] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k1
                rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k2
                rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k3
                rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> cases dir <;> simp at c d
          have hno_vt : ¬ IsEdge (M.saturatedCoding G 1) (satV e.2) (satTC 1 a 0) := by
            rintro ⟨hne', K, hK⟩
            obtain ⟨hKC, hKv, hKt⟩ := (mem_coveringFacts_iff_uses hne').mp hK
            have h23 : (K.fst % 5 = 2 ∧ K.snd % 5 = 3) ∨ (K.fst % 5 = 3 ∧ K.snd % 5 = 2) := by
              rcases hKv with h1 | h1 <;> rcases hKt with h2 | h2
              · exact (satV_ne_satTC _ _ _ _ (h1.trans h2.symm)).elim
              · simp [← h1, ← h2]
              · simp [← h1, ← h2]
              · exact (satV_ne_satTC _ _ _ _ (h1.trans h2.symm)).elim
            have _hm := hKC
            simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
            rcases _hm with kB | kS | (kL | kR | kE)
            · have := mod5_satBase _ kB; omega
            · obtain ⟨p', hp', kFp⟩ := Finset.mem_biUnion.mp kS
              have _hm := kFp
              simp only [mem_satCopy] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp k1
                obtain ⟨_, _, hnv, _⟩ := Finset.mem_filter.mp hK₀
                have hn2 (x) (hx : x ≠ M.v) : M.satEmbed 1 0 0 p' x % 5 ≠ 2 := by
                  rcases M.satEmbed_cases 1 0 0 p' x with
                    ⟨_, e'⟩ | ⟨rfl, _⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
                  · simp [e']
                  · exact (hx rfl).elim
                  · simp [e']
                  · simp [e']
                  · simp [e']
                have := hn2 K₀.fst (fun r ↦ hnv (Or.inl r.symm))
                have := hn2 K₀.snd (fun r ↦ hnv (Or.inr r.symm))
                simp only [Fact.map_fst, Fact.map_snd] at h23; omega
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k2
                obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hk <;> simp at h23
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k3
                obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hk <;> simp at h23
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kL
              rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h23
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kR
              rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h23
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
              rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [c, d] at h23
          have hcovF : F ∈ coveringFacts (M.saturatedCoding G 1) (satU e.1) (satTC 1 a 0) :=
            (mem_coveringFacts_iff_uses hne_ut).mpr ⟨hFC, hFu,
              (mem_instantiateEdgeType_uses hFi _).mpr (Or.inr rfl)⟩
          have ht_cp : satTC 1 a 0 ∈ leftCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
            Finset.mem_filter.mpr ⟨IsEdge.snd_mem_dom ⟨hne_ut, F, hcovF⟩,
              satTC_ne_satV 1 a 0 e.2,
              ⟨⟨hne_ut, F, hcovF⟩, htype_ut.trans (hcode_edgeType e he).symm⟩,
              fun ⟨_, hvt⟩ ↦ hno_vt hvt⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨satTC 1 a 0, ht_cp, hcovF⟩)) hngc
        · obtain ⟨⟨j', b⟩, _, hFj⟩ := Finset.mem_biUnion.mp h3
          rcases (mem_instantiateEdgeType_uses hFj (satU e.1)).mp hFu with h | h <;> simp at h
      · -- Non-saturated left vertex fact of `e.1`!
        obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hL
        have : i' = e.1 := by
          rcases mod5_satLeft hi' with ⟨a, b | b⟩ | ⟨b, a⟩ <;>
            rcases hFu with h | h <;> simp [← h] at a b <;> omega
        subst this
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hi'
        obtain ⟨hKLI, _⟩ := Finset.mem_filter.mp hK
        by_cases hKex : K ∈ leftExtraFacts M.I M.u M.v
        · exact Finset.mem_image_of_mem _ hKex
        · have hKng : K ∉ leftGarbageFacts M.I M.u M.v := by
            have : leftGarbageFacts M.I M.u M.v = ∅ := (Finset.union_eq_empty.mp M.clean).1
            simp [this]
          have hKcp : K ∈ leftCopyFacts M.I M.u M.v := by
            by_contra hnc
            exact hKex (Finset.mem_sdiff.mpr ⟨hKLI, Finset.notMem_union.mpr ⟨hKng, hnc⟩⟩)
          obtain ⟨x, hx, hKcov⟩ := Finset.mem_biUnion.mp hKcp
          obtain ⟨_, hxv, ⟨hux, htx0⟩, hntri⟩ := Finset.mem_filter.mp hx
          have htx : edgeType M.I M.u x = M.edgeSig := htx0
          have hne_ux : satU e.1 ≠ satBase x := satU_ne_satBase e.1 x
          have htype_ux : edgeType (M.saturatedCoding G 1) (satU e.1) (satBase x) = M.edgeSig := by
            ext ⟨R, dir⟩
            rw [mem_edgeType, and_iff_right hne_ux]
            constructor
            · intro hm
              have _hm := hm
              simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
              rcases _hm with kB | kS | (kL | kR | kE)
              · have := mod5_satBase _ kB; cases dir <;> simp at this
              · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
                have := mod5_satCopy (Finset.mem_range.mp hp) kFp
                cases dir <;> simp at this
              · obtain ⟨i₂, _, hi₂⟩ := Finset.mem_biUnion.mp kL
                obtain ⟨K₀, hK₀, heq⟩ := Finset.mem_image.mp hi₂
                have hKI : K₀ = mkEdgeFact (R, dir) M.u x := by
                  have k1 {y} (h : (if y = M.u then satU i₂ else satBase y) = satU e.1) :
                      y = M.u := by
                    split_ifs at h with hy
                    · exact hy
                    · exact (satBase_ne_satU _ _ h).elim
                  have k2 {y} (h : (if y = M.u then satU i₂ else satBase y) = satBase x) :
                      y = x := by
                    split_ifs at h
                    · exact (satU_ne_satBase _ _ h).elim
                    · exact satBase_inj.mp h
                  cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff,
                    Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
                  · exact Fact.ext heq.1 (k2 heq.2.1) (k1 heq.2.2)
                  · exact Fact.ext heq.1 (k1 heq.2.1) (k2 heq.2.2)
                rw [← htx]
                exact mem_edgeType.mpr ⟨hux.1,
                  hKI ▸ (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK₀).1).1⟩
              · obtain ⟨_, _, hj₂⟩ := Finset.mem_biUnion.mp kR
                rcases mod5_satRight hj₂ with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨_, _, he₂⟩ := Finset.mem_biUnion.mp kE
                rcases mod5_satEdge he₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> cases dir <;> simp at c d
            · intro hlbl
              have hlbl' := hlbl; rw [← htx] at hlbl'; have hKI := (mem_edgeType.mp hlbl').2
              have hx_nT : x ∉ M.satT := fun hT ↦ by
                have hKx := ((mem_coveringFacts_iff_uses hux.1).mp hKcov).2.2
                have hs := (Finset.mem_filter.mp hK).2
                simp only [usesSatTW_eq_false_iff] at hs
                rcases hKx with rfl | rfl <;> [exact hs.1 hT; exact hs.2.2.1 hT]
              have hx_nW : x ∉ M.satW := fun hW ↦
                Finset.disjoint_left.mp (disjoint_leftCopyElems_rightCopyElems M.I M.u M.v)
                  hx (Finset.mem_filter.mp hW).1
              have hraw : mkEdgeFact (R, dir) M.u x ∈ M.rawNonSatLeft := by
                refine Finset.mem_filter.mpr ⟨mem_leftIncidentFacts.mpr ⟨hKI,
                  by simp [mkEdgeFact_uses_iff],
                  by simp [mkEdgeFact_uses_iff, M.uv_ne.symm, hxv.symm]⟩, ?_⟩
                rw [usesSatTW_eq_false_iff]
                cases dir <;> simp [M.u_notMem_satTW, hx_nT, hx_nW]
              refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨e.1, (G.valid he).1, ?_⟩)))
              refine Finset.mem_image.mpr ⟨mkEdgeFact (R, dir) M.u x, hraw, ?_⟩
              cases dir <;> simp [hux.1.symm]
          have hno_vx : ¬ IsEdge (M.saturatedCoding G 1) (satV e.2) (satBase x) := by
            rintro ⟨hne', K₀, hK₀⟩
            obtain ⟨hKC, hKv, hKx⟩ := (mem_coveringFacts_iff_uses hne').mp hK₀
            have hactR : K₀ ∈ M.satRightVertexFacts e.2 := by
              have _hm := hKC
              simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
              rcases _hm with kB | kS | (kL | kR | kE)
              · have := mod5_satBase _ kB; rcases hKv with h | h <;> simp [← h] at this
              · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
                have := mod5_satCopy (Finset.mem_range.mp hp) kFp
                rcases hKv with h1 | h1 <;> rcases hKx with h2 | h2
                · exact (satV_ne_satBase _ _ (h1.trans h2.symm)).elim
                · simp [← h1, ← h2] at this
                · simp [← h1, ← h2] at this
                · exact (satV_ne_satBase _ _ (h1.trans h2.symm)).elim
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kL
                rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
                  rcases hKv with h | h <;> simp [← h] at c d
              · obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp kR
                have : j₂ = e.2 := by
                  rcases mod5_satRight hj₂ with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
                    rcases hKv with h | h <;> simp [← h] at c d <;> omega
                rwa [this] at hj₂
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
                rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;>
                  rcases hKx with h | h <;> simp [← h] at c d
            obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp hactR
            have hK₁x : K₁.Uses x := by
              have hinv {y} (h : (if y = M.v then satV e.2 else satBase y) = satBase x) :
                  y = x := by
                split_ifs at h
                · exact (satV_ne_satBase _ _ h).elim
                · exact satBase_inj.mp h
              rcases hKx with h | h <;> simp only [Fact.map_fst, Fact.map_snd] at h
              · exact Or.inl (hinv h.symm).symm
              · exact Or.inr (hinv h.symm).symm
            exact hntri ⟨hux, hxv.symm, K₁, (mem_coveringFacts_iff_uses hxv.symm).mpr
              ⟨(mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK₁).1).1,
               (mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK₁).1).2.1, hK₁x⟩⟩
          have hmap_cov : K.map (fun y ↦ if y = M.u then satU e.1 else satBase y) ∈
              coveringFacts (M.saturatedCoding G 1) (satU e.1) (satBase x) := by
            obtain ⟨_, _, hKx⟩ := (mem_coveringFacts_iff_uses hux.1).mp hKcov
            refine (mem_coveringFacts_iff_uses hne_ux).mpr ⟨hFC, hFu, ?_⟩
            rcases hKx with h | h
            · exact Or.inl (by simp [← h, hux.1.symm])
            · exact Or.inr (by simp [← h, hux.1.symm])
          have hx_cp : satBase x ∈ leftCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
            Finset.mem_filter.mpr ⟨IsEdge.snd_mem_dom ⟨hne_ux, _, hmap_cov⟩,
              satBase_ne_satV x e.2,
              ⟨⟨hne_ux, _, hmap_cov⟩, htype_ux.trans (hcode_edgeType e he).symm⟩,
              fun ⟨_, hvx⟩ ↦ hno_vx hvx⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨satBase x, hx_cp,
            hmap_cov⟩)) hngc
      · obtain ⟨_, _, hj'⟩ := Finset.mem_biUnion.mp hR
        rcases mod5_satRight hj' with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
          rcases hFu with h | h <;> simp [← h] at c d
      · -- Edge `(satU e.1, satV j')` (`j' ≠ e.2`) is a left copy element of `(satU e.1, satV e.2)`!
        obtain ⟨⟨i', j'⟩, he', hFe'⟩ := Finset.mem_biUnion.mp hE
        have hi' : i' = e.1 := by
          rcases mod5_satEdge hFe' with ⟨c, d⟩ | ⟨c, d⟩ <;>
            rcases hFu with h | h <;> simp [← h] at c d <;> omega
        subst hi'
        have hj'_ne : satV j' ≠ satV e.2 := fun hj' ↦
          (mem_leftIncidentFacts.mp hLI).2.2
            (hj' ▸ (mem_instantiateEdgeType_uses hFe' _).mpr (Or.inr rfl))
        have hne_uv' : satU e.1 ≠ satV j' := satU_ne_satV e.1 j'
        have hcovF : F ∈ coveringFacts (M.saturatedCoding G 1) (satU e.1) (satV j') :=
          (mem_coveringFacts_iff_uses hne_uv').mpr ⟨hFC, hFu,
            (mem_instantiateEdgeType_uses hFe' _).mpr (Or.inr rfl)⟩
        have hno_vv' : ¬ IsEdge (M.saturatedCoding G 1) (satV e.2) (satV j') := by
          rintro ⟨hne', K, hK⟩
          obtain ⟨hKC, h1, h2⟩ := (mem_coveringFacts_iff_uses hne').mp hK
          have h22 : K.fst % 5 = 2 ∧ K.snd % 5 = 2 := by
            rcases h1 with a | a <;> rcases h2 with b | b
            · exact absurd (a.trans b.symm) hne'
            · simp [← a, ← b]
            · simp [← a, ← b]
            · exact absurd (a.trans b.symm) hne'
          have _hm := hKC
          simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
          rcases _hm with kB | kS | (kL | kR | kE)
          · have := mod5_satBase _ kB; omega
          · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
            have := mod5_satCopy (Finset.mem_range.mp hp) kFp; simp [h22] at this
          · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kL
            rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h22
          · obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp kR
            have k1 : K.fst = satV j₂ ∧ K.snd = satV j₂ := by
              rcases mod5_satRight hj₂ with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h22 ⊢
            rcases h1 with a | a <;> rcases h2 with b | b <;>
              exact hne' (by simp [a, b, k1.1, k1.2])
          · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
            rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [c, d] at h22
        have hj'_cp : satV j' ∈ leftCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
          Finset.mem_filter.mpr ⟨IsEdge.snd_mem_dom ⟨hne_uv', F, hcovF⟩, hj'_ne,
            ⟨⟨hne_uv', F, hcovF⟩, (hcode_edgeType (e.1, j') he').trans (hcode_edgeType e he).symm⟩,
            fun ⟨_, hvv'⟩ ↦ hno_vv' hvv'⟩
        exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨satV j', hj'_cp,
          hcovF⟩)) hngc
    have hRcode : rightExtraFacts (M.saturatedCoding G 1) (satU e.1)
      (satV e.2) ⊆ exRightOf e.2 := by
      intro F hF
      obtain ⟨hRI, hngc⟩ := Finset.mem_sdiff.mp hF
      obtain ⟨hFC, hFv, _⟩ := mem_rightIncidentFacts.mp hRI
      have _hm := hFC
      simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
      rcases _hm with hB | hS | (hL | hR | hE)
      · have := mod5_satBase _ hB; rcases hFv with h | h <;> simp [← h] at this
      · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
        have hp0' : p = 0 := by simpa using hp
        subst hp0'
        have _hm := hFp
        simp only [mem_satCopy] at _hm
        rcases _hm with h1 | h2 | h3
        · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hnv, _⟩ := Finset.mem_filter.mp hK
          have hnm (x) (hx : x ≠ M.v) : M.satEmbed 1 0 0 0 x ≠ satV e.2 := by
            rcases M.satEmbed_cases 1 0 0 0 x with
              ⟨_, e'⟩ | ⟨rfl, _⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
            · simp [e']
            · exact (hx rfl).elim
            · simp [e']
            · simp [e']
            · simp [e']
          rcases hFv with h | h
          · exact absurd h.symm (hnm K.fst fun r ↦ hnv (Or.inl r.symm))
          · exact absurd h.symm (hnm K.snd fun r ↦ hnv (Or.inr r.symm))
        · obtain ⟨_, _, hFi⟩ := Finset.mem_biUnion.mp h2
          rcases (mem_instantiateEdgeType_uses hFi (satV e.2)).mp hFv with h | h <;> simp at h
        · obtain ⟨⟨j', b⟩, hjb, hFj⟩ := Finset.mem_biUnion.mp h3
          have hj' : j' = e.2 := by
            rcases (mem_instantiateEdgeType_uses hFj (satV e.2)).mp hFv with h | h
            · exact (satV_ne_satWC _ _ _ _ h).elim
            · exact satV_inj.mp h.symm
          subst hj'
          have hne_wv : satWC 1 b 0 ≠ satV e.2 := satWC_ne_satV 1 b 0 e.2
          have htype_wv : edgeType (M.saturatedCoding G 1) (satWC 1 b 0) (satV e.2) =
            M.edgeSig := by
            ext ⟨R, dir⟩
            rw [mem_edgeType, and_iff_right hne_wv]
            refine ⟨fun hm ↦ ?_, fun hlbl ↦ Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨(e.2, b), hjb,
                  Finset.mem_image.mpr ⟨(R, dir), hlbl, by cases dir <;> rfl⟩⟩)⟩))⟩
            have _hm := hm
            simp only [mem_saturatedCoding] at _hm
            rcases _hm with kB | kS | kA
            · have := mod5_satBase _ kB; cases dir <;> simp at this
            · obtain ⟨p', hp', kFp⟩ := Finset.mem_biUnion.mp kS
              have hp0' : p' = 0 := by simpa using hp'
              subst hp0'
              have _hm := kFp
              simp only [mem_satCopy] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨K, hK, heq⟩ := Finset.mem_image.mp k1
                obtain ⟨_, _, hnv, _⟩ := Finset.mem_filter.mp hK
                have hnm (x) (hx : x ≠ M.v) : M.satEmbed 1 0 0 0 x ≠ satV e.2 := by
                  rcases M.satEmbed_cases 1 0 0 0 x with
                    ⟨_, e'⟩ | ⟨rfl, _⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
                  · simp [e']
                  · exact (hx rfl).elim
                  · simp [e']
                  · simp [e']
                  · simp [e']
                cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff,
                  Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
                · exact absurd heq.2.1 (hnm K.fst fun r ↦ hnv (Or.inl r.symm))
                · exact absurd heq.2.2 (hnm K.snd fun r ↦ hnv (Or.inr r.symm))
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k2
                obtain ⟨⟨_, _ | _⟩, _, heq⟩ := Finset.mem_image.mp hk <;> cases dir <;> simp at heq
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k3
                obtain ⟨⟨R', dir'⟩, hlbl, heq⟩ := Finset.mem_image.mp hk
                cases dir <;> cases dir'
                · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
                · exact (satWC_ne_satV _ _ _ _ (Fact.mk.inj heq).2.1).elim
                · exact (satV_ne_satWC _ _ _ _ (Fact.mk.inj heq).2.1).elim
                · have hR : R' = R := (Fact.mk.inj heq).1; rwa [← hR]
            · have _hm := kA
              simp only [mem_satActiveFacts] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k1
                rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k2
                rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k3
                rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> cases dir <;> simp at c d
          have hno_uw : ¬ IsEdge (M.saturatedCoding G 1) (satU e.1) (satWC 1 b 0) := by
            rintro ⟨hne', K, hK⟩
            obtain ⟨hKC, hKu, hKw⟩ := (mem_coveringFacts_iff_uses hne').mp hK
            have h14 : (K.fst % 5 = 1 ∧ K.snd % 5 = 4) ∨ (K.fst % 5 = 4 ∧ K.snd % 5 = 1) := by
              rcases hKu with h1 | h1 <;> rcases hKw with h2 | h2
              · exact (satU_ne_satWC _ _ _ _ (h1.trans h2.symm)).elim
              · simp [← h1, ← h2]
              · simp [← h1, ← h2]
              · exact (satU_ne_satWC _ _ _ _ (h1.trans h2.symm)).elim
            have _hm := hKC
            simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
            rcases _hm with kB | kS | (kL | kR | kE)
            · have := mod5_satBase _ kB; omega
            · obtain ⟨p', _, kFp⟩ := Finset.mem_biUnion.mp kS
              have _hm := kFp
              simp only [mem_satCopy] at _hm
              rcases _hm with k1 | k2 | k3
              · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp k1
                obtain ⟨_, hnu, _⟩ := Finset.mem_filter.mp hK₀
                have hn1 (x) (hx : x ≠ M.u) : M.satEmbed 1 0 0 p' x % 5 ≠ 1 := by
                  rcases M.satEmbed_cases 1 0 0 p' x with
                    ⟨rfl, _⟩ | ⟨_, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
                  · exact (hx rfl).elim
                  · simp [e']
                  · simp [e']
                  · simp [e']
                  · simp [e']
                have := hn1 K₀.fst (fun r ↦ hnu (Or.inl r.symm))
                have := hn1 K₀.snd (fun r ↦ hnu (Or.inr r.symm))
                simp only [Fact.map_fst, Fact.map_snd] at h14; omega
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k2
                obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hk <;> simp at h14
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp k3
                obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hk <;> simp at h14
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kL
              rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h14
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kR
              rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h14
            · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
              rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [c, d] at h14
          have hcovF : F ∈ coveringFacts (M.saturatedCoding G 1) (satWC 1 b 0) (satV e.2) :=
            (mem_coveringFacts_iff_uses hne_wv).mpr ⟨hFC,
              (mem_instantiateEdgeType_uses hFj _).mpr (Or.inl rfl), hFv⟩
          have hw_cp : satWC 1 b 0 ∈ rightCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
            Finset.mem_filter.mpr ⟨IsEdge.fst_mem_dom ⟨hne_wv, F, hcovF⟩,
              satWC_ne_satU 1 b 0 e.1,
              ⟨⟨hne_wv, F, hcovF⟩, htype_wv.trans (hcode_edgeType e he).symm⟩,
              fun ⟨huw, _⟩ ↦ hno_uw huw⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨satWC 1 b 0, hw_cp,
            hcovF⟩)) hngc
      · obtain ⟨_, _, hi'⟩ := Finset.mem_biUnion.mp hL
        rcases mod5_satLeft hi' with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
          rcases hFv with h | h <;> simp [← h] at c d
      · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hR
        have : j' = e.2 := by
          rcases mod5_satRight hj' with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
            rcases hFv with h | h <;> simp [← h] at c d <;> omega
        subst this
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hj'
        obtain ⟨hKRI, _⟩ := Finset.mem_filter.mp hK
        by_cases hKex : K ∈ rightExtraFacts M.I M.u M.v
        · exact Finset.mem_image_of_mem _ hKex
        · have hKng : K ∉ rightGarbageFacts M.I M.u M.v := by
            have : rightGarbageFacts M.I M.u M.v = ∅ := (Finset.union_eq_empty.mp M.clean).2
            simp [this]
          have hKcp : K ∈ rightCopyFacts M.I M.u M.v := by
            by_contra hnc
            exact hKex (Finset.mem_sdiff.mpr ⟨hKRI, Finset.notMem_union.mpr ⟨hKng, hnc⟩⟩)
          obtain ⟨x, hx, hKcov⟩ := Finset.mem_biUnion.mp hKcp
          obtain ⟨_, hxu, ⟨hxv, htx0⟩, hntri⟩ := Finset.mem_filter.mp hx
          have htx : edgeType M.I x M.v = M.edgeSig := htx0
          have hne_xv : satBase x ≠ satV e.2 := satBase_ne_satV x e.2
          have htype_xv : edgeType (M.saturatedCoding G 1) (satBase x) (satV e.2) = M.edgeSig := by
            ext ⟨R, dir⟩
            rw [mem_edgeType, and_iff_right hne_xv]
            constructor
            · intro hm
              have _hm := hm
              simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
              rcases _hm with kB | kS | (kL | kR | kE)
              · have := mod5_satBase _ kB; cases dir <;> simp at this
              · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
                have := mod5_satCopy (Finset.mem_range.mp hp) kFp
                cases dir <;> simp at this
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kL
                rcases mod5_satLeft hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> cases dir <;> simp at c d
              · obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp kR
                obtain ⟨K₀, hK₀, heq⟩ := Finset.mem_image.mp hj₂
                have hKI : K₀ = mkEdgeFact (R, dir) x M.v := by
                  have k1 {y} (h : (if y = M.v then satV j₂ else satBase y) = satV e.2) :
                      y = M.v := by
                    split_ifs at h with hy
                    · exact hy
                    · exact (satBase_ne_satV _ _ h).elim
                  have k2 {y} (h : (if y = M.v then satV j₂ else satBase y) = satBase x) :
                      y = x := by
                    split_ifs at h
                    · exact (satV_ne_satBase _ _ h).elim
                    · exact satBase_inj.mp h
                  cases dir <;> simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.ext_iff,
                    Fact.map_rel, Fact.map_fst, Fact.map_snd] at heq
                  · exact Fact.ext heq.1 (k1 heq.2.1) (k2 heq.2.2)
                  · exact Fact.ext heq.1 (k2 heq.2.1) (k1 heq.2.2)
                rw [← htx]
                exact mem_edgeType.mpr ⟨hxv.1,
                  hKI ▸ (mem_rightIncidentFacts.mp (Finset.mem_filter.mp hK₀).1).1⟩
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
                rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> cases dir <;> simp at c d
            · intro hlbl
              have hlbl' := hlbl; rw [← htx] at hlbl'; have hKI := (mem_edgeType.mp hlbl').2
              have hx_nW : x ∉ M.satW := fun hW ↦ by
                have hKx := ((mem_coveringFacts_iff_uses hxv.1).mp hKcov).2.1
                have hs := (Finset.mem_filter.mp hK).2
                simp only [usesSatTW_eq_false_iff] at hs
                rcases hKx with rfl | rfl <;> [exact hs.2.1 hW; exact hs.2.2.2 hW]
              have hx_nT : x ∉ M.satT := fun hT ↦
                Finset.disjoint_left.mp (disjoint_leftCopyElems_rightCopyElems M.I M.u M.v)
                  (Finset.mem_filter.mp hT).1 hx
              have hraw : mkEdgeFact (R, dir) x M.v ∈ M.rawNonSatRight := by
                refine Finset.mem_filter.mpr ⟨mem_rightIncidentFacts.mpr ⟨hKI,
                  by simp [mkEdgeFact_uses_iff],
                  by simp [mkEdgeFact_uses_iff, M.uv_ne, hxu.symm]⟩, ?_⟩
                rw [usesSatTW_eq_false_iff]
                cases dir <;> simp [M.u_notMem_satTW, hx_nT, hx_nW]
              refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨e.2, (G.valid he).2, ?_⟩)))
              refine Finset.mem_image.mpr ⟨mkEdgeFact (R, dir) x M.v, hraw, ?_⟩
              cases dir <;> simp [hxv.1]
          have hno_ux : ¬ IsEdge (M.saturatedCoding G 1) (satU e.1) (satBase x) := by
            rintro ⟨hne', K₀, hK₀⟩
            obtain ⟨hKC, hKu, hKx⟩ := (mem_coveringFacts_iff_uses hne').mp hK₀
            have hactL : K₀ ∈ M.satLeftVertexFacts e.1 := by
              have _hm := hKC
              simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
              rcases _hm with kB | kS | (kL | kR | kE)
              · have := mod5_satBase _ kB; rcases hKu with h | h <;> simp [← h] at this
              · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
                have := mod5_satCopy (Finset.mem_range.mp hp) kFp
                rcases hKu with h1 | h1 <;> rcases hKx with h2 | h2
                · exact (satU_ne_satBase _ _ (h1.trans h2.symm)).elim
                · simp [← h1, ← h2] at this
                · simp [← h1, ← h2] at this
                · exact (satU_ne_satBase _ _ (h1.trans h2.symm)).elim
              · obtain ⟨i₂, _, hi₂⟩ := Finset.mem_biUnion.mp kL
                have : i₂ = e.1 := by
                  rcases mod5_satLeft hi₂ with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
                    rcases hKu with h | h <;> simp [← h] at c d <;> omega
                rwa [this] at hi₂
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kR
                rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;>
                  rcases hKu with h | h <;> simp [← h] at c d
              · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
                rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;>
                  rcases hKx with h | h <;> simp [← h] at c d
            obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp hactL
            have hK₁x : K₁.Uses x := by
              have hinv {y} (h : (if y = M.u then satU e.1 else satBase y) = satBase x) :
                  y = x := by
                split_ifs at h
                · exact (satU_ne_satBase _ _ h).elim
                · exact satBase_inj.mp h
              rcases hKx with h | h <;> simp only [Fact.map_fst, Fact.map_snd] at h
              · exact Or.inl (hinv h.symm).symm
              · exact Or.inr (hinv h.symm).symm
            exact hntri ⟨⟨hxu.symm, K₁, (mem_coveringFacts_iff_uses hxu.symm).mpr
              ⟨(mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK₁).1).1,
               (mem_leftIncidentFacts.mp (Finset.mem_filter.mp hK₁).1).2.1, hK₁x⟩⟩,
              isEdge_comm.mp hxv⟩
          have hmap_cov : K.map (fun y ↦ if y = M.v then satV e.2 else satBase y) ∈
              coveringFacts (M.saturatedCoding G 1) (satBase x) (satV e.2) := by
            obtain ⟨_, hKx, _⟩ := (mem_coveringFacts_iff_uses hxv.1).mp hKcov
            refine (mem_coveringFacts_iff_uses hne_xv).mpr ⟨hFC, ?_, hFv⟩
            rcases hKx with h | h
            · exact Or.inl (by simp [← h, hxv.1])
            · exact Or.inr (by simp [← h, hxv.1])
          have hx_cp : satBase x ∈ rightCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
            Finset.mem_filter.mpr ⟨IsEdge.fst_mem_dom ⟨hne_xv, _, hmap_cov⟩,
              satBase_ne_satU x e.1,
              ⟨⟨hne_xv, _, hmap_cov⟩, htype_xv.trans (hcode_edgeType e he).symm⟩,
              fun ⟨hux', _⟩ ↦ hno_ux hux'⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨satBase x, hx_cp,
            hmap_cov⟩)) hngc
      · obtain ⟨⟨i', j'⟩, he', hFe'⟩ := Finset.mem_biUnion.mp hE
        have hj' : j' = e.2 := by
          rcases mod5_satEdge hFe' with ⟨c, d⟩ | ⟨c, d⟩ <;>
            rcases hFv with h | h <;> simp [← h] at c d <;> omega
        subst hj'
        have hi'_ne : satU i' ≠ satU e.1 := fun hi' ↦
          (mem_rightIncidentFacts.mp hRI).2.2
            (hi' ▸ (mem_instantiateEdgeType_uses hFe' _).mpr (Or.inl rfl))
        have hne_u'v : satU i' ≠ satV e.2 := satU_ne_satV i' e.2
        have hcovF : F ∈ coveringFacts (M.saturatedCoding G 1) (satU i') (satV e.2) :=
          (mem_coveringFacts_iff_uses hne_u'v).mpr ⟨hFC,
            (mem_instantiateEdgeType_uses hFe' _).mpr (Or.inl rfl), hFv⟩
        have hno_uu' : ¬ IsEdge (M.saturatedCoding G 1) (satU e.1) (satU i') := by
          rintro ⟨hne', K, hK⟩
          obtain ⟨hKC, h1, h2⟩ := (mem_coveringFacts_iff_uses hne').mp hK
          have h11 : K.fst % 5 = 1 ∧ K.snd % 5 = 1 := by
            rcases h1 with a | a <;> rcases h2 with b | b
            · exact absurd (a.trans b.symm) hne'
            · simp [← a, ← b]
            · simp [← a, ← b]
            · exact absurd (a.trans b.symm) hne'
          have _hm := hKC
          simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
          rcases _hm with kB | kS | (kL | kR | kE)
          · have := mod5_satBase _ kB; omega
          · obtain ⟨p, hp, kFp⟩ := Finset.mem_biUnion.mp kS
            have := mod5_satCopy (Finset.mem_range.mp hp) kFp; simp [h11] at this
          · obtain ⟨i₂, _, hi₂⟩ := Finset.mem_biUnion.mp kL
            have k1 : K.fst = satU i₂ ∧ K.snd = satU i₂ := by
              rcases mod5_satLeft hi₂ with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h11 ⊢
            rcases h1 with a | a <;> rcases h2 with b | b <;>
              exact hne' (by simp [a, b, k1.1, k1.2])
          · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kR
            rcases mod5_satRight hk with ⟨c, d | d⟩ | ⟨d, c⟩ <;> simp [c, d] at h11
          · obtain ⟨_, _, hk⟩ := Finset.mem_biUnion.mp kE
            rcases mod5_satEdge hk with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [c, d] at h11
        have hi'_cp : satU i' ∈ rightCopyElems (M.saturatedCoding G 1) (satU e.1) (satV e.2) :=
          Finset.mem_filter.mpr ⟨IsEdge.fst_mem_dom ⟨hne_u'v, F, hcovF⟩, hi'_ne,
            ⟨⟨hne_u'v, F, hcovF⟩, (hcode_edgeType (i', e.2) he').trans (hcode_edgeType e he).symm⟩,
            fun ⟨huu', _⟩ ↦ hno_uu' huu'⟩
        exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨satU i', hi'_cp,
          hcovF⟩)) hngc
    intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨hLcode (hLE hL), (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hRcode (hRE hR), (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).1⟩)
  -- Execute Steps 1–4 simultaneously via `DanglingExt.exists_seq_weight_or_extra`!
  let rem1 : Finset (ℕ × ℕ) :=
    (G.E.filter fun e ↦ ¬ M.IsEdgeCompleteSat J₀ e).image fun e ↦ (satU e.1, satV e.2)
  let rem2 : Finset (ℕ × ℕ) :=
    (G.E.filter fun e ↦ M.IsEdgeCompleteSat J₀ e ∧ (isExtraIncL e.1 ∨ isExtraIncR e.2)).image
      fun e ↦ (satU e.1, satV e.2)
  let rem3 : Finset (ℕ × ℕ) :=
    (G.U.filter isFLInc).biUnion fun i ↦
      if h : isFLInc i then {(satU i, satBase (hFLInc_spec h).choose)} else ∅
  let rem4 : Finset (ℕ × ℕ) :=
    (G.V.filter isFRInc).biUnion fun j ↦
      if h : isFRInc j then {(satBase (hFRInc_spec h).choose, satV j)} else ∅
  let rem : Finset (ℕ × ℕ) := rem1 ∪ rem2 ∪ rem3 ∪ rem4
  let base : ℕ := freshBase (M.saturatedCoding G 1) +
    (G.U.sup satU) + (G.V.sup satV) + (dom M.I).sup satBase + 10
  have hbase : freshBase J₀ ≤ base :=
    (freshBase_mono hJ₀_sub).trans (by dsimp only [base]; omega)
  have hL_end : ∀ p ∈ rem, p.1 % 5 = 1 ∨
      (∃ x ∈ rightCopyElems M.I M.u M.v, p.1 = satBase x) := by
    intro p hp
    have hp0 := hp
    simp only [rem, rem1, rem2, rem3, rem4, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter] at hp
    rcases hp with ((⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨i, ⟨_, hi⟩, hp⟩) | ⟨j, ⟨_, hj⟩, hp⟩
    · exact Or.inl (satU_mod_five e.1)
    · exact Or.inl (satU_mod_five e.1)
    · simp only [dite_eq_left hi,
      Finset.mem_singleton] at hp; subst hp; exact Or.inl (satU_mod_five i)
    · simp only [dite_eq_left hj, Finset.mem_singleton] at hp; subst hp
      exact Or.inr ⟨_, (hFRInc_spec hj).choose_spec.1, rfl⟩
  have hR_end : ∀ p ∈ rem, p.2 % 5 = 2 ∨
      (∃ x ∈ leftCopyElems M.I M.u M.v, p.2 = satBase x) := by
    intro p hp
    have hp0 := hp
    simp only [rem, rem1, rem2, rem3, rem4, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter] at hp
    rcases hp with ((⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨i, ⟨_, hi⟩, hp⟩) | ⟨j, ⟨_, hj⟩, hp⟩
    · exact Or.inl (satV_mod_five e.2)
    · exact Or.inl (satV_mod_five e.2)
    · simp only [dite_eq_left hi, Finset.mem_singleton] at hp; subst hp
      exact Or.inr ⟨_, (hFLInc_spec hi).choose_spec.1, rfl⟩
    · simp only [dite_eq_left hj,
      Finset.mem_singleton] at hp; subst hp; exact Or.inl (satV_mod_five j)
  have hLR_ne : ∀ p ∈ rem, ∀ q ∈ rem, p.1 ≠ q.2 := by
    intro p hp q hq heq
    rcases hL_end p hp with h1 | ⟨xR, hxR, h1⟩ <;> rcases hR_end q hq with h2 | ⟨xL, hxL, h2⟩
    · omega
    · rw [heq, h2] at h1; simp at h1
    · rw [← heq, h1] at h2; simp at h2
    · rw [h1, h2] at heq
      have hxx : xR = xL := satBase_inj.mp heq
      exact Finset.disjoint_left.mp (disjoint_leftCopyElems_rightCopyElems M.I M.u M.v)
        hxL (hxx ▸ hxR)
  have hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem := by
    intro p hp
    refine ⟨hLR_ne p hp p hp, ?_, ?_, fun hr ↦ hLR_ne _ hr p hp rfl⟩
    · simp only [rem, rem1, rem2, rem3, rem4, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_filter] at hp
      rcases hp with ((⟨e, ⟨he, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩) | ⟨i, ⟨hi, hfl⟩, hp⟩) |
          ⟨j, ⟨_, hfr⟩, hp⟩
      · have := Finset.le_sup (f := satU) (G.valid he).1; dsimp [base]; omega
      · have := Finset.le_sup (f := satU) (G.valid he).1; dsimp [base]; omega
      · simp only [dite_eq_left hfl, Finset.mem_singleton] at hp; subst hp
        have := Finset.le_sup (f := satU) hi; dsimp [base]; omega
      · simp only [dite_eq_left hfr, Finset.mem_singleton] at hp; subst hp
        have hd := (Finset.mem_filter.mp (hFRInc_spec hfr).choose_spec.1).1
        have := Finset.le_sup (f := satBase) hd; dsimp [base]; omega
    · simp only [rem, rem1, rem2, rem3, rem4, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_filter] at hp
      rcases hp with ((⟨e, ⟨he, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩) | ⟨i, ⟨_, hfl⟩, hp⟩) |
          ⟨j, ⟨hj, hfr⟩, hp⟩
      · have := Finset.le_sup (f := satV) (G.valid he).2; dsimp [base]; omega
      · have := Finset.le_sup (f := satV) (G.valid he).2; dsimp [base]; omega
      · simp only [dite_eq_left hfl, Finset.mem_singleton] at hp; subst hp
        have hd := (Finset.mem_filter.mp (hFLInc_spec hfl).choose_spec.1).1
        have := Finset.le_sup (f := satBase) hd; dsimp [base]; omega
      · simp only [dite_eq_left hfr, Finset.mem_singleton] at hp; subst hp
        have := Finset.le_sup (f := satV) hj; dsimp [base]; omega
  have hsub_all : ∀ p ∈ rem, edgeType J₀ p.1 p.2 ⊂ M.edgeSig ∨
      (edgeType J₀ p.1 p.2 = M.edgeSig ∧ extraWeight J₀ p.1 p.2 < Q.criticalExtraWeight ∧
        (∀ q ∈ rem, q.2 ≠ p.1) ∧ (∀ q ∈ rem, q.1 ≠ p.2)) := by
    intro p hp
    have hp0 := hp
    simp only [rem, rem1, rem2, rem3, rem4, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter] at hp
    rcases hp with ((⟨e, ⟨he, hinc⟩, rfl⟩ | ⟨e, ⟨he, hcomp, hexinc⟩, rfl⟩) |
        ⟨i, ⟨_, hfl⟩, hp⟩) | ⟨j, ⟨_, hfr⟩, hp⟩
    · refine Or.inl (Finset.ssubset_iff_subset_ne.mpr
        ⟨hcode_edgeType e he ▸ edgeType_mono hJ₀_sub _ _, fun heq ↦ hinc fun F hF ↦ ?_⟩)
      obtain ⟨⟨R, dir⟩, hlbl, rfl⟩ := Finset.mem_image.mp hF
      have hm := (mem_edgeType.mp (heq.symm ▸ hlbl)).2
      cases dir <;> simpa using hm
    · have hte : edgeType J₀ (satU e.1) (satV e.2) = M.edgeSig :=
        Finset.Subset.antisymm (hcode_edgeType e he ▸ edgeType_mono hJ₀_sub _ _) fun ⟨R, dir⟩ hl ↦
          mem_edgeType.mpr ⟨satU_ne_satV e.1 e.2,
            hcomp (by cases dir <;> exact Finset.mem_image_of_mem _ hl)⟩
      refine Or.inr ⟨hte, ?_, fun q hq ↦ (hLR_ne _ hp0 q hq).symm,
        fun q hq ↦ hLR_ne q hq _ hp0⟩
      have hsub := hextra_J₀_sub e he hte
      have hcL : (exLeftOf e.1).card ≤ (leftExtraFacts M.I M.u M.v).card := Finset.card_image_le
      have hcR : (exRightOf e.2).card ≤ (rightExtraFacts M.I M.u M.v).card := Finset.card_image_le
      have hsum : (leftExtraFacts M.I M.u M.v).card + (rightExtraFacts M.I M.u M.v).card =
          Q.criticalExtraWeight := by
        rw [← Finset.card_union_of_disjoint (disjoint_leftExtraFacts_rightExtraFacts M.I M.u M.v),
          ← M.extraWeight_eq]; rfl
      calc extraWeight J₀ (satU e.1) (satV e.2)
          ≤ ((exLeftOf e.1 ∩ J₀) ∪ (exRightOf e.2 ∩ J₀)).card := Finset.card_le_card hsub
        _ ≤ (exLeftOf e.1 ∩ J₀).card + (exRightOf e.2 ∩ J₀).card := Finset.card_union_le _ _
        _ < (exLeftOf e.1).card + (exRightOf e.2).card := by
            rcases hexinc with h1 | h2
            · refine Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
                  fun h ↦ h1 (h ▸ Finset.inter_subset_right)⟩))
                (Finset.card_le_card Finset.inter_subset_left)
            · refine Nat.add_lt_add_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
                (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
                  fun h ↦ h2 (h ▸ Finset.inter_subset_right)⟩))
        _ ≤ Q.criticalExtraWeight := by omega
    · simp only [dite_eq_left hfl, Finset.mem_singleton] at hp; subst hp
      exact Or.inl (hFLInc_spec hfl).choose_spec.2.2.1
    · simp only [dite_eq_left hfr, Finset.mem_singleton] at hp; subst hp
      exact Or.inl (hFRInc_spec hfr).choose_spec.2.2.1
  have hC_all : ∀ p ∈ rem, edgeType J₀ p.1 p.2 ⊆ M.edgeSig := fun p hp ↦ by
    rcases hsub_all p hp with h | h <;> [exact h.subset; exact h.1.subset]
  obtain ⟨J₄, d, _, hQJ₄⟩ := DanglingExt.exists_seq_weight_or_extra hQ hQJ₀
    M.card_edgeSig M.edgeSig_nonempty rem base hbase hwf hC_all hsub_all
  -- Build the homomorphism `h : J₄ → M.iteration` (`noniter.tex:854–925`)!
  let h (z : ℕ) : ℕ :=
    if z % 5 = 0 then z / 5
    else if z % 5 = 1 then if isFLInc (z / 5) then M.uPrime else M.u
    else if z % 5 = 2 then if isFRInc (z / 5) then M.vPrime else M.v
    else z / 5
  have hh0 (x : ℕ) : h (satBase x) = x := by simp [h]
  have hhU (i : ℕ) : h (satU i) = if isFLInc i then M.uPrime else M.u := by simp [h]
  have hhV (j : ℕ) : h (satV j) = if isFRInc j then M.vPrime else M.v := by simp [h]
  have hhT (a : ℕ) : h (satTC 1 a 0) = a := by simp [h]
  have hhW (b : ℕ) : h (satWC 1 b 0) = b := by simp [h]
  have hiter_sub : M.I \ coveringFacts M.I M.u M.v ⊆ M.iteration := fun F hF ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hF))))
  have hiter_cpL (F : Fact σ) (hF : F ∈ (leftIncidentFacts M.I M.u M.v).erase M.FL) :
      F.map (replaceConst M.u M.uPrime) ∈ M.iteration :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF))
  have hiter_cpR (F : Fact σ) (hF : F ∈ (rightIncidentFacts M.I M.u M.v).erase M.FR) :
      F.map (replaceConst M.v M.vPrime) ∈ M.iteration :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF)
  obtain ⟨he_uv', he_u'v', he_u'v⟩ := M.edgeSig_subset_iteration
  have hhom : HasHom J₄ M.iteration := by
    refine d.hasHom h (fun F hF ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ ⟨M.u, M.vPrime, (hC_all p (d.D_sub hp).1).trans he_uv'⟩)
    · -- Core facts remaining in `J₀` after removing `rem`
      obtain ⟨hFJ₀, hnot_rem⟩ := Finset.mem_sdiff.mp hF
      have _hm := (hJ₀_sub hFJ₀)
      simp only [mem_saturatedCoding, mem_satActiveFacts] at _hm
      rcases _hm with hB | hS | (hL | hR | hE)
      · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hKI, hnu, hnv, _⟩ := Finset.mem_filter.mp hK
        have hm : (K.map satBase).map h = K := Fact.ext rfl (hh0 K.fst) (hh0 K.snd)
        rw [hm]
        exact hiter_sub (Finset.mem_sdiff.mpr ⟨hKI,
          fun hc ↦ hnu ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.1⟩)
      · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hS
        have hp0' : p = 0 := by simpa using hp
        subst hp0'
        have _hm := hFp
        simp only [mem_satCopy] at _hm
        rcases _hm with h1 | h2 | h3
        · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hKI, hnu, hnv, _⟩ := Finset.mem_filter.mp hK
          have he (x : ℕ) (hxu : x ≠ M.u) (hxv : x ≠ M.v) : h (M.satEmbed 1 0 0 0 x) = x := by
            rcases M.satEmbed_cases 1 0 0 0 x with
              ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, _, _, e'⟩
            · exact (hxu rfl).elim
            · exact (hxv rfl).elim
            · rw [e', hhT]
            · rw [e', hhW]
            · rw [e', hh0]
          rw [show (K.map (M.satEmbed 1 0 0 0)).map h = K from Fact.ext rfl
            (he K.fst (fun r ↦ hnu (Or.inl r.symm)) (fun r ↦ hnv (Or.inl r.symm)))
            (he K.snd (fun r ↦ hnu (Or.inr r.symm)) (fun r ↦ hnv (Or.inr r.symm)))]
          exact hiter_sub (Finset.mem_sdiff.mpr ⟨hKI,
            fun hc ↦ hnu ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.1⟩)
        · -- Saturated left fact `(satU i, satTC 1 a 0)` (`a ∈ satT`, so `¬ M.FL.Uses a`)
          obtain ⟨⟨i, a⟩, hia, hFi⟩ := Finset.mem_biUnion.mp h2
          have ha := (Finset.mem_product.mp hia).2
          obtain ⟨ha_cp, hFLa⟩ := Finset.mem_filter.mp ha
          obtain ⟨_, hav, ⟨hua, hta⟩, _⟩ := Finset.mem_filter.mp ha_cp
          obtain ⟨⟨R, dir⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFi
          have hKI := (mem_edgeType.mp ((show M.edgeSig =
            edgeType M.I M.u a from hta.symm) ▸ hlbl)).2
          let K := mkEdgeFact (R, dir) M.u a
          have hKLI : K ∈ (leftIncidentFacts M.I M.u M.v).erase M.FL := Finset.mem_erase.mpr
            ⟨fun hr ↦ hFLa (hr ▸ by simp [K, mkEdgeFact_uses_iff]),
             mem_leftIncidentFacts.mpr ⟨hKI, by simp [K, mkEdgeFact_uses_iff],
               by simp [K, mkEdgeFact_uses_iff, M.uv_ne.symm, hav.symm]⟩⟩
          by_cases hfl : isFLInc i
          · have hm := hiter_cpL K hKLI
            cases dir <;> simpa [K, hhU, hhT, hfl, replaceConst_of_ne hua.1.symm] using hm
          · have hm : K ∈ M.iteration := hiter_sub (Finset.mem_sdiff.mpr ⟨hKI, fun hc ↦
              hav (((coveringFacts_uses_iff hc a).mp
                (by simp [K, mkEdgeFact_uses_iff])).resolve_left hua.1.symm)⟩)
            cases dir <;> simpa [K, hhU, hhT, hfl] using hm
        · -- Saturated right fact `(satWC 1 b 0, satV j)` (`b ∈ satW`, so `¬ M.FR.Uses b`)
          obtain ⟨⟨j, b⟩, hjb, hFj⟩ := Finset.mem_biUnion.mp h3
          have hb := (Finset.mem_product.mp hjb).2
          obtain ⟨hb_cp, hFRb⟩ := Finset.mem_filter.mp hb
          obtain ⟨_, hbu, ⟨hbv, htb⟩, _⟩ := Finset.mem_filter.mp hb_cp
          obtain ⟨⟨R, dir⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFj
          have hKI := (mem_edgeType.mp ((show M.edgeSig =
            edgeType M.I b M.v from htb.symm) ▸ hlbl)).2
          let K := mkEdgeFact (R, dir) b M.v
          have hKRI : K ∈ (rightIncidentFacts M.I M.u M.v).erase M.FR := Finset.mem_erase.mpr
            ⟨fun hr ↦ hFRb (hr ▸ by simp [K, mkEdgeFact_uses_iff]),
             mem_rightIncidentFacts.mpr ⟨hKI, by simp [K, mkEdgeFact_uses_iff],
               by simp [K, mkEdgeFact_uses_iff, M.uv_ne, hbu.symm]⟩⟩
          by_cases hfr : isFRInc j
          · have hm := hiter_cpR K hKRI
            cases dir <;> simpa [K, hhV, hhW, hfr, replaceConst_of_ne hbv.1] using hm
          · have hm : K ∈ M.iteration := hiter_sub (Finset.mem_sdiff.mpr ⟨hKI, fun hc ↦
              hbu (((coveringFacts_uses_iff hc b).mp
                (by simp [K, mkEdgeFact_uses_iff])).resolve_right hbv.1)⟩)
            cases dir <;> simpa [K, hhV, hhW, hfr] using hm
      · -- Non-saturated left-incident fact of `i ∈ G.U`
        obtain ⟨i, hi, hFi⟩ := Finset.mem_biUnion.mp hL
        obtain ⟨K, hKraw, rfl⟩ := Finset.mem_image.mp hFi
        have hKLI := (Finset.mem_filter.mp hKraw).1
        obtain ⟨hKI, _, hKnv⟩ := mem_leftIncidentFacts.mp hKLI
        by_cases hfl : isFLInc i
        · have hKneFL : K ≠ M.FL := by
            rintro rfl
            let x := (hFLInc_spec hfl).choose
            have hx_mem : x ∈ leftCopyElems M.I M.u M.v := (hFLInc_spec hfl).choose_spec.1
            have hFLcov : M.FL ∈ coveringFacts M.I M.u x := (hFLInc_spec hfl).choose_spec.2.1
            have hux_ne : M.u ≠ x := (Finset.mem_filter.mp hx_mem).2.2.1.1.1
            have hpr : (satU i, satBase x) ∈ rem := Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_filter.mpr ⟨hi, hfl⟩, by simp [x, dite_eq_left hfl]⟩))
            have hxu := ((mem_coveringFacts_iff_uses hux_ne).mp hFLcov).2
            refine hnot_rem (Finset.mem_biUnion.mpr ⟨(satU i, satBase x), hpr,
              (mem_coveringFacts_iff_uses (satU_ne_satBase i x)).mpr ⟨hFJ₀, ?_, ?_⟩⟩)
            · rw [Fact.uses_iff]; rcases hxu.1 with a | a <;> simp [← a]
            · rw [Fact.uses_iff]; rcases hxu.2 with a | a <;> simp [← a, hux_ne.symm]
          have hcongr (y : ℕ) :
              h (if y = M.u then satU i else satBase y) = replaceConst M.u M.uPrime y := by
            by_cases hy : y = M.u <;> simp [hy, hhU, hfl, hh0, replaceConst_ite]
          rw [show (K.map fun y ↦ if y = M.u then satU i else satBase y).map h =
              K.map (replaceConst M.u M.uPrime) from Fact.ext rfl (hcongr K.fst) (hcongr K.snd)]
          exact hiter_cpL K (Finset.mem_erase.mpr ⟨hKneFL, hKLI⟩)
        · have hcongr (y : ℕ) : h (if y = M.u then satU i else satBase y) = y := by
            by_cases hy : y = M.u <;> simp [hy, hhU, hfl, hh0]
          rw [show (K.map fun y ↦ if y = M.u then satU i else satBase y).map h = K from
            Fact.ext rfl (hcongr K.fst) (hcongr K.snd)]
          exact hiter_sub (Finset.mem_sdiff.mpr ⟨hKI,
            fun hc ↦ hKnv ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.2⟩)
      · -- Non-saturated right-incident fact of `j ∈ G.V`
        obtain ⟨j, hj, hFj⟩ := Finset.mem_biUnion.mp hR
        obtain ⟨K, hKraw, rfl⟩ := Finset.mem_image.mp hFj
        have hKRI := (Finset.mem_filter.mp hKraw).1
        obtain ⟨hKI, _, hKnu⟩ := mem_rightIncidentFacts.mp hKRI
        by_cases hfr : isFRInc j
        · have hKneFR : K ≠ M.FR := by
            rintro rfl
            let x := (hFRInc_spec hfr).choose
            have hx_mem : x ∈ rightCopyElems M.I M.u M.v := (hFRInc_spec hfr).choose_spec.1
            have hFRcov : M.FR ∈ coveringFacts M.I x M.v := (hFRInc_spec hfr).choose_spec.2.1
            have hxv : x ≠ M.v := (Finset.mem_filter.mp hx_mem).2.2.1.1.1
            have hpr : (satBase x, satV j) ∈ rem := Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hfr⟩,
                by simp [x, dite_eq_left hfr]⟩)
            have huses := ((mem_coveringFacts_iff_uses hxv).mp hFRcov).2
            refine hnot_rem (Finset.mem_biUnion.mpr ⟨(satBase x, satV j), hpr,
              (mem_coveringFacts_iff_uses (satBase_ne_satV x j)).mpr ⟨hFJ₀, ?_, ?_⟩⟩)
            · rw [Fact.uses_iff]; rcases huses.1 with a | a <;> simp [← a, hxv]
            · rw [Fact.uses_iff]; rcases huses.2 with a | a <;> simp [← a]
          have hcongr (y : ℕ) :
              h (if y = M.v then satV j else satBase y) = replaceConst M.v M.vPrime y := by
            by_cases hy : y = M.v <;> simp [hy, hhV, hfr, hh0, replaceConst_ite]
          rw [show (K.map fun y ↦ if y = M.v then satV j else satBase y).map h =
              K.map (replaceConst M.v M.vPrime) from Fact.ext rfl (hcongr K.fst) (hcongr K.snd)]
          exact hiter_cpR K (Finset.mem_erase.mpr ⟨hKneFR, hKRI⟩)
        · have hcongr (y : ℕ) : h (if y = M.v then satV j else satBase y) = y := by
            by_cases hy : y = M.v <;> simp [hy, hhV, hfr, hh0]
          rw [show (K.map fun y ↦ if y = M.v then satV j else satBase y).map h = K from
            Fact.ext rfl (hcongr K.fst) (hcongr K.snd)]
          exact hiter_sub (Finset.mem_sdiff.mpr ⟨hKI,
            fun hc ↦ hKnu ((mem_coveringFacts_iff_uses M.uv_ne).mp hc).2.1⟩)
      · -- Surviving bipartite edge copy `(satU e.1, satV e.2)` (`noniter.tex:912–923`)
        obtain ⟨e, he, hFe⟩ := Finset.mem_biUnion.mp hE
        have he_nrem : (satU e.1, satV e.2) ∉ rem := fun hpr ↦ hnot_rem <|
          Finset.mem_biUnion.mpr ⟨(satU e.1, satV e.2), hpr,
            (mem_coveringFacts_iff_uses (satU_ne_satV e.1 e.2)).mpr
              ⟨hFJ₀, (mem_instantiateEdgeType_uses hFe _).mpr (Or.inl rfl),
               (mem_instantiateEdgeType_uses hFe _).mpr (Or.inr rfl)⟩⟩
        have hcomp : M.IsEdgeCompleteSat J₀ e := by
          by_contra hnc
          exact he_nrem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, hnc⟩)))))
        have hno_ex : ¬ (isExtraIncL e.1 ∨ isExtraIncR e.2) := fun hex ↦
          he_nrem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, hcomp, hex⟩)))))
        push Not at hno_ex
        have hex1 : exLeftOf e.1 ⊆ J₀ := of_not_not hno_ex.1
        have hex2 : exRightOf e.2 ⊆ J₀ := of_not_not hno_ex.2
        have hnot_both : isFLInc e.1 ∨ isFRInc e.2 := by
          by_cases c1 : M.IsLeftComplete J₀ e.1
          · by_cases c2 : M.IsRightComplete J₀ e.2
            · exact absurd ⟨e, he, c1, c2, hcomp⟩ hJ₀_bad
            · exact Or.inr ⟨c2, hex2⟩
          · exact Or.inl ⟨c1, hex1⟩
        refine map_mem_of_edgeType_subset ?_ hFe
        rw [hhU, hhV]
        by_cases f1 : isFLInc e.1 <;> by_cases f2 : isFRInc e.2 <;> simp only [f1, f2, ↓reduceIte]
        · exact he_u'v'
        · exact he_u'v
        · exact he_uv'
        · simp [f1, f2] at hnot_both
    · -- `L`-dangling edges anchored at `satU i` or `satBase x_R` (`noniter.tex:876–894`)
      have hpr := (d.L_sub hp).1
      have hsub := hC_all p hpr
      rcases hL_end p hpr with hm1 | ⟨xR, hxR, hpx⟩
      · have hval : h p.1 = M.uPrime ∨ h p.1 = M.u := by
          simp only [h, hm1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hval with hu' | hu
        · exact ⟨M.v, by rw [hu']; exact hsub.trans he_u'v⟩
        · exact ⟨M.vPrime, by rw [hu]; exact hsub.trans he_uv'⟩
      · refine ⟨M.v, ?_⟩
        rw [hpx, hh0, ← hpx]
        obtain ⟨_, hxu, ⟨hxv, htx⟩, _⟩ := Finset.mem_filter.mp hxR
        have htx' : edgeType M.I xR M.v = M.edgeSig := htx
        refine (htx'.symm ▸ hsub).trans (fun lbl hlbl ↦ mem_edgeType.mpr ⟨hxv.1, hiter_sub
          (Finset.mem_sdiff.mpr ⟨(mem_edgeType.mp hlbl).2, fun hc ↦ hxu ?_⟩)⟩)
        exact ((coveringFacts_uses_iff hc xR).mp (by simp [mkEdgeFact_uses_iff])).resolve_right
          hxv.1
    · -- `R`-dangling edges anchored at `satV j` or `satBase x_L` (`noniter.tex:876–894`)
      have hpr := (d.R_sub hp).1
      have hsub := hC_all p hpr
      rcases hR_end p hpr with hm2 | ⟨xL, hxL, hpx⟩
      · have hval : h p.2 = M.vPrime ∨ h p.2 = M.v := by
          simp only [h, hm2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hval with hv' | hv
        · exact ⟨M.u, by rw [hv']; exact hsub.trans he_uv'⟩
        · exact ⟨M.uPrime, by rw [hv]; exact hsub.trans he_u'v⟩
      · refine ⟨M.u, ?_⟩
        rw [hpx, hh0, ← hpx]
        obtain ⟨_, hxv, ⟨hux, htx⟩, _⟩ := Finset.mem_filter.mp hxL
        have htx' : edgeType M.I M.u xL = M.edgeSig := htx
        refine (htx'.symm ▸ hsub).trans (fun lbl hlbl ↦ mem_edgeType.mpr ⟨hux.1, hiter_sub
          (Finset.mem_sdiff.mpr ⟨(mem_edgeType.mp hlbl).2, fun hc ↦ hxv ?_⟩)⟩)
        exact ((coveringFacts_uses_iff hc xL).mp (by simp [mkEdgeFact_uses_iff])).resolve_left
          hux.1.symm
  exact hnonit (hQ hQJ₄ hhom)

/-! ### Proposition 5.3: `#P`-hardness of `UR(Q)` for non-iterable critical models -/

end SaturatedBad

end Papers.arxiv_2209_11177
