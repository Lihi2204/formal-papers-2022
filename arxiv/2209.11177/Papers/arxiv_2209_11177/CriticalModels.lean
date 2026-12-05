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

public import Papers.arxiv_2209_11177.CriticalWeights
import Mathlib.Data.Finset.Card

/-!
# Sequential Extended Dissociation, Clean Tight Edges, and Critical Models

Continues Section 4 and Appendix `apx:minimal` of Antoine Amarilli,
*"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`):

* Sequential extended-dissociation stepping, homomorphism construction, and weight-preservation
  bounds (`DanglingExt.step`, `DanglingExt.hasHom`, `DanglingExt.extra_and_lex_le`,
  `DanglingExt.exists_seq_weight_or_extra`, `DanglingExt.dropEndpoints`).
* Garbage-cleaning construction (`Query.clean_tightEdge_preserving_weights`) and **Claim 4.8**
  (`Query.exists_clean_tightEdge`, `minimal.tex:129–133, 237–278`).
* Subinstance weight-drop lemma (**Lemma 4.18**, `subinstance_weight_step`, `minimal.tex:550–569`),
  **Definition 4.16** (`CriticalModel`, `minimal.tex:521–529`), and **Proposition 4.17**
  (`Query.exists_criticalModel`, `minimal.tex:531–534, 654–741`).
-/

public section

namespace Papers.arxiv_2209_11177

section Weights

variable {σ : Type} [DecidableEq σ]

/-- Single extended-dissociation step extending `d : DanglingExt J₀ rem inst` to
`insert (a, b) rem` while keeping `d.base` unchanged. -/
def DanglingExt.step {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {a b : ℕ}
    (hab : a ≠ b) (ha : a < d.base) (hb : b < d.base)
    (hn1 : (a, b) ∉ rem) (hn2 : (b, a) ∉ rem) :
    DanglingExt J₀ (insert (a, b) rem) (extDissocAt inst a b (max (freshBase inst) d.base)) := by
  set M := max (freshBase inst) d.base
  have hM_base : d.base ≤ M := le_max_right _ _
  have hM_fb : freshBase inst ≤ M := le_max_left _ _
  have hcov_ab : coveringFacts inst a b = coveringFacts J₀ a b := by
    rw [d.coveringFacts_core ha hb hab, ite_eq_right (by tauto)]
  have hcopy_ab : ∀ x y, copyEdge inst a b x y = copyEdge J₀ a b x y := fun x y ↦ by
    simp only [copyEdge_eq_instantiateEdgeType, d.edgeType_core ha hb hab,
      ite_eq_right (show ¬ ((a, b) ∈ rem ∨ (b, a) ∈ rem) by tauto)]
  have hedge_iff : IsEdge inst a b ↔ IsEdge J₀ a b := by simp only [isEdge_iff, hcov_ab]
  have hsdiff : inst \ coveringFacts inst a b =
      removedCore J₀ (insert (a, b) rem) ∪
        d.L.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) ∪
        d.R.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) ∪
        d.D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.dFst p) (d.dSnd p)) := by
    have hdisj_dang : ∀ F, F ∈ coveringFacts J₀ a b →
        F ∉ d.L.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) ∧
        F ∉ d.R.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) ∧
        F ∉ d.D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.dFst p) (d.dSnd p)) := by
      intro F hFc
      obtain ⟨_, hFa, hFb⟩ := (mem_coveringFacts_iff_uses hab).mp hFc
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨p, hp, hF⟩ := Finset.mem_biUnion.mp h
        have := d.leaves_ge.1 hp
        have := (mem_instantiateEdgeType_uses hF a).mp hFa
        have := (mem_instantiateEdgeType_uses hF b).mp hFb; omega
      · obtain ⟨p, hp, hF⟩ := Finset.mem_biUnion.mp h
        have := d.leaves_ge.2.1 hp
        have := (mem_instantiateEdgeType_uses hF a).mp hFa
        have := (mem_instantiateEdgeType_uses hF b).mp hFb; omega
      · obtain ⟨p, hp, hF⟩ := Finset.mem_biUnion.mp h
        have := d.leaves_ge.2.2 hp
        have := (mem_instantiateEdgeType_uses hF a).mp hFa; omega
    ext F
    simp only [Finset.mem_sdiff, Finset.mem_union, hcov_ab, removedCore_insert]
    constructor
    · rintro ⟨hFi, hnc⟩
      rw [d.inst_eq] at hFi
      simp only [Finset.mem_union] at hFi
      tauto
    · intro hrhs
      refine ⟨?_, ?_⟩
      · rw [d.inst_eq]
        simp only [Finset.mem_union]
        tauto
      · intro hFc
        obtain ⟨h1, h2, h3⟩ := hdisj_dang F hFc
        tauto
  have hdom_lt_M : ∀ z ∈ dom inst, z < M := fun z hz ↦
    (lt_freshBase_of_mem_dom hz).trans_le hM_fb
  have hleaf_lt : (∀ p ∈ d.L, d.vLeaf p < M) ∧ (∀ p ∈ d.R, d.uLeaf p < M) ∧
      (∀ p ∈ d.D, d.dFst p < M ∧ d.dSnd p < M) := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨⟨R, dir⟩, hlbl⟩ := edgeType_nonempty_iff.mpr (d.L_sub hp).2
      let G : Fact σ := if dir then ⟨R, p.1, d.vLeaf p⟩ else ⟨R, d.vLeaf p, p.1⟩
      have hG : G ∈ inst := by
        rw [d.inst_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hlbl⟩)))
      exact hdom_lt_M _ (mem_dom.mpr ⟨G, hG, by cases dir <;> simp [G, Fact.uses_mk]⟩)
    · obtain ⟨⟨R, dir⟩, hlbl⟩ := edgeType_nonempty_iff.mpr (d.R_sub hp).2
      let G : Fact σ := if dir then ⟨R, d.uLeaf p, p.2⟩ else ⟨R, p.2, d.uLeaf p⟩
      have hG : G ∈ inst := by
        rw [d.inst_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hlbl⟩))
      exact hdom_lt_M _ (mem_dom.mpr ⟨G, hG, by cases dir <;> simp [G, Fact.uses_mk]⟩)
    · obtain ⟨⟨R, dir⟩, hlbl⟩ := edgeType_nonempty_iff.mpr (d.D_sub hp).2
      let G : Fact σ := if dir then ⟨R, d.dFst p, d.dSnd p⟩ else ⟨R, d.dSnd p, d.dFst p⟩
      have hG : G ∈ inst := by
        rw [d.inst_eq]
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hlbl⟩)
      exact hdom_lt_M _ (mem_dom.mpr ⟨G, hG, by cases dir <;> simp [G, Fact.uses_mk]⟩)
    · obtain ⟨⟨R, dir⟩, hlbl⟩ := edgeType_nonempty_iff.mpr (d.D_sub hp).2
      let G : Fact σ := if dir then ⟨R, d.dFst p, d.dSnd p⟩ else ⟨R, d.dSnd p, d.dFst p⟩
      have hG : G ∈ inst := by
        rw [d.inst_eq]
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hlbl⟩)
      exact hdom_lt_M _ (mem_dom.mpr ⟨G, hG, by cases dir <;> simp [G, Fact.uses_mk]⟩)
  let addL : Bool := decide (IsEdge inst a b ∧ (leftIncidentFacts inst a b).Nonempty)
  let addR : Bool := decide (IsEdge inst a b ∧ (rightIncidentFacts inst a b).Nonempty)
  let addD : Bool := decide (IsEdge inst a b ∧ ¬ (leftIncidentFacts inst a b).Nonempty ∧
    ¬ (rightIncidentFacts inst a b).Nonempty)
  let L' := if addL then insert (a, b) d.L else d.L
  let R' := if addR then insert (a, b) d.R else d.R
  let D' := if addD then insert (a, b) d.D else d.D
  have memL {x} (hx : x ∈ L') (hn : x ≠ (a, b)) : x ∈ d.L := by
    dsimp only [L'] at hx; split_ifs at hx
    · exact Finset.mem_of_mem_insert_of_ne hx hn
    · exact hx
  have memR {x} (hx : x ∈ R') (hn : x ≠ (a, b)) : x ∈ d.R := by
    dsimp only [R'] at hx; split_ifs at hx
    · exact Finset.mem_of_mem_insert_of_ne hx hn
    · exact hx
  have memD {x} (hx : x ∈ D') (hn : x ≠ (a, b)) : x ∈ d.D := by
    dsimp only [D'] at hx; split_ifs at hx
    · exact Finset.mem_of_mem_insert_of_ne hx hn
    · exact hx
  refine
    { L := L'
      R := R'
      D := D'
      vLeaf := fun p ↦ if p = (a, b) then M + 1 else d.vLeaf p
      uLeaf := fun p ↦ if p = (a, b) then M else d.uLeaf p
      dFst := fun p ↦ if p = (a, b) then M else d.dFst p
      dSnd := fun p ↦ if p = (a, b) then M + 1 else d.dSnd p
      base := d.base
      dom_lt_base := d.dom_lt_base
      rem_wf := fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · refine ⟨hab, ha, hb, ?_⟩
          rw [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ hab (Prod.mk.inj h).1.symm, hn2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := d.rem_wf hp'
          refine ⟨h1, h2, h3, ?_⟩
          rw [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ hn2 (by
            rcases p with ⟨x, y⟩
            simp only [Prod.mk.injEq] at h
            exact h.1 ▸ h.2 ▸ hp'), h4⟩
      L_sub := fun p hp ↦ by
        by_cases h0 : p = (a, b)
        · subst h0; dsimp [L'] at hp
          split_ifs at hp with h
          · simp only [addL, decide_eq_true_eq] at h
            exact ⟨Finset.mem_insert_self _ _, hedge_iff.mp h.1⟩
          · exact absurd (d.L_sub hp).1 hn1
        · have hp' := memL hp h0
          exact ⟨Finset.mem_insert_of_mem (d.L_sub hp').1, (d.L_sub hp').2⟩
      R_sub := fun p hp ↦ by
        by_cases h0 : p = (a, b)
        · subst h0; dsimp [R'] at hp
          split_ifs at hp with h
          · simp only [addR, decide_eq_true_eq] at h
            exact ⟨Finset.mem_insert_self _ _, hedge_iff.mp h.1⟩
          · exact absurd (d.R_sub hp).1 hn1
        · have hp' := memR hp h0
          exact ⟨Finset.mem_insert_of_mem (d.R_sub hp').1, (d.R_sub hp').2⟩
      D_sub := fun p hp ↦ by
        by_cases h0 : p = (a, b)
        · subst h0; dsimp [D'] at hp
          split_ifs at hp with h
          · simp only [addD, decide_eq_true_eq] at h
            exact ⟨Finset.mem_insert_self _ _, hedge_iff.mp h.1⟩
          · exact absurd (d.D_sub hp).1 hn1
        · have hp' := memD hp h0
          exact ⟨Finset.mem_insert_of_mem (d.D_sub hp').1, (d.D_sub hp').2⟩
      leaves_ge := ⟨fun p hp ↦ by
          by_cases h0 : p = (a, b)
          · simp only [h0, ↓reduceIte]; omega
          · simp only [h0, ↓reduceIte]; exact d.leaves_ge.1 (memL hp h0),
        fun p hp ↦ by
          by_cases h0 : p = (a, b)
          · simp only [h0, ↓reduceIte]; exact hM_base
          · simp only [h0, ↓reduceIte]; exact d.leaves_ge.2.1 (memR hp h0),
        fun p hp ↦ by
          by_cases h0 : p = (a, b)
          · simp only [h0, ↓reduceIte]; exact ⟨hM_base, by omega, by omega⟩
          · simp only [h0, ↓reduceIte]; exact d.leaves_ge.2.2 (memD hp h0)⟩
      vLeaf_inj := fun p hp q hq heq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exact hp0.trans hq0.symm
        · have := hleaf_lt.1 q (memL hq hq0); simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · have := hleaf_lt.1 p (memL hp hp0); simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · simp only [hp0, hq0, ↓reduceIte] at heq
          exact d.vLeaf_inj (memL hp hp0) (memL hq hq0) heq
      uLeaf_inj := fun p hp q hq heq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exact hp0.trans hq0.symm
        · have := hleaf_lt.2.1 q (memR hq hq0); simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · have := hleaf_lt.2.1 p (memR hp hp0); simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · simp only [hp0, hq0, ↓reduceIte] at heq
          exact d.uLeaf_inj (memR hp hp0) (memR hq hq0) heq
      dFst_inj := fun p hp q hq heq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exact hp0.trans hq0.symm
        · have := (hleaf_lt.2.2 q (memD hq hq0)).1; simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · have := (hleaf_lt.2.2 p (memD hp hp0)).1; simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · simp only [hp0, hq0, ↓reduceIte] at heq
          exact d.dFst_inj (memD hp hp0) (memD hq hq0) heq
      dSnd_inj := fun p hp q hq heq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exact hp0.trans hq0.symm
        · have := (hleaf_lt.2.2 q (memD hq hq0)).2; simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · have := (hleaf_lt.2.2 p (memD hp hp0)).2; simp only [hp0, hq0, ↓reduceIte] at heq; omega
        · simp only [hp0, hq0, ↓reduceIte] at heq
          exact d.dSnd_inj (memD hp hp0) (memD hq hq0) heq
      disj_LR := fun p hp q hq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · simp [hp0, hq0]
        · have := hleaf_lt.2.1 q (memR hq hq0); simp only [hp0, hq0, ↓reduceIte]; omega
        · have := hleaf_lt.1 p (memL hp hp0); simp only [hp0, hq0, ↓reduceIte]; omega
        · simp only [hp0, hq0, ↓reduceIte]; exact d.disj_LR (memL hp hp0) (memR hq hq0)
      disj_LD := fun p hp q hq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exfalso; subst hp0; subst hq0
          dsimp [L', D', addL, addD] at hp hq
          by_cases h1 : IsEdge inst a b ∧ (leftIncidentFacts inst a b).Nonempty
          · have h2 : ¬ (IsEdge inst a b ∧ ¬ (leftIncidentFacts inst a b).Nonempty ∧
                ¬ (rightIncidentFacts inst a b).Nonempty) := by tauto
            simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hq
            exact hn1 (d.D_sub hq).1
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hp
            exact hn1 (d.L_sub hp).1
        · have ⟨l1, l2⟩ := hleaf_lt.2.2 q (memD hq hq0)
          simp only [hp0, hq0, ↓reduceIte]; omega
        · have l1 := hleaf_lt.1 p (memL hp hp0)
          simp only [hp0, hq0, ↓reduceIte]; omega
        · simp only [hp0, hq0, ↓reduceIte]; exact d.disj_LD (memL hp hp0) (memD hq hq0)
      disj_RD := fun p hp q hq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · exfalso; subst hp0; subst hq0
          dsimp [R', D', addR, addD] at hp hq
          by_cases h1 : IsEdge inst a b ∧ (rightIncidentFacts inst a b).Nonempty
          · have h2 : ¬ (IsEdge inst a b ∧ ¬ (leftIncidentFacts inst a b).Nonempty ∧
                ¬ (rightIncidentFacts inst a b).Nonempty) := by tauto
            simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hq
            exact hn1 (d.D_sub hq).1
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hp
            exact hn1 (d.R_sub hp).1
        · have ⟨l1, l2⟩ := hleaf_lt.2.2 q (memD hq hq0)
          simp only [hp0, hq0, ↓reduceIte]; omega
        · have l1 := hleaf_lt.2.1 p (memR hp hp0)
          simp only [hp0, hq0, ↓reduceIte]; omega
        · simp only [hp0, hq0, ↓reduceIte]; exact d.disj_RD (memR hp hp0) (memD hq hq0)
      disj_DD := fun p hp q hq ↦ by
        by_cases hp0 : p = (a, b) <;> by_cases hq0 : q = (a, b)
        · simp [hp0, hq0]
        · have := (hleaf_lt.2.2 q (memD hq hq0)).2; simp only [hp0, hq0, ↓reduceIte]; omega
        · have := (hleaf_lt.2.2 p (memD hp hp0)).1; simp only [hp0, hq0, ↓reduceIte]; omega
        · simp only [hp0, hq0, ↓reduceIte]; exact d.disj_DD (memD hp hp0) (memD hq hq0)
      inst_eq := ?_ }
  have hbiL : (insert (a, b) d.L).biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (if p = (a, b) then M + 1 else d.vLeaf p)) =
      copyEdge J₀ a b a (M + 1) ∪
        d.L.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) := by
    rw [Finset.biUnion_insert]; simp only [↓reduceIte]
    refine congrArg _ (Finset.biUnion_congr rfl fun p hp ↦ ?_)
    have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.L_sub hp).1)
    simp only [hne, ↓reduceIte]
  have hbiL0 : d.L.biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (if p = (a, b) then M + 1 else d.vLeaf p)) =
      d.L.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) :=
    Finset.biUnion_congr rfl fun p hp ↦ by
      have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.L_sub hp).1)
      simp only [hne, ↓reduceIte]
  have hbiR : (insert (a, b) d.R).biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 (if p = (a, b) then M else d.uLeaf p) p.2) =
      copyEdge J₀ a b M b ∪
        d.R.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) := by
    rw [Finset.biUnion_insert]; simp only [↓reduceIte]
    refine congrArg _ (Finset.biUnion_congr rfl fun p hp ↦ ?_)
    have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.R_sub hp).1)
    simp only [hne, ↓reduceIte]
  have hbiR0 : d.R.biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 (if p = (a, b) then M else d.uLeaf p) p.2) =
      d.R.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) :=
    Finset.biUnion_congr rfl fun p hp ↦ by
      have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.R_sub hp).1)
      simp only [hne, ↓reduceIte]
  have hbiD : (insert (a, b) d.D).biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 (if p = (a, b) then M else d.dFst p)
        (if p = (a, b) then M + 1 else d.dSnd p)) =
      copyEdge J₀ a b M (M + 1) ∪
        d.D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.dFst p) (d.dSnd p)) := by
    rw [Finset.biUnion_insert]; simp only [↓reduceIte]
    refine congrArg _ (Finset.biUnion_congr rfl fun p hp ↦ ?_)
    have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.D_sub hp).1)
    simp only [hne, ↓reduceIte]
  have hbiD0 : d.D.biUnion
      (fun p ↦ copyEdge J₀ p.1 p.2 (if p = (a, b) then M else d.dFst p)
        (if p = (a, b) then M + 1 else d.dSnd p)) =
      d.D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.dFst p) (d.dSnd p)) :=
    Finset.biUnion_congr rfl fun p hp ↦ by
      have hne : p ≠ (a, b) := fun h ↦ hn1 (h ▸ (d.D_sub hp).1)
      simp only [hne, ↓reduceIte]
  by_cases he : IsEdge inst a b
  · rw [extDissocAt_of_isEdge he]
    by_cases hL : (leftIncidentFacts inst a b).Nonempty <;>
      by_cases hR : (rightIncidentFacts inst a b).Nonempty <;>
      simp only [he, hL, hR, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        dissocWith_eq_union, L', R', D', addL, addR, addD, and_self, and_false, false_and,
        decide_true, decide_false, Bool.false_eq_true, hbiL, hbiL0, hbiR, hbiR0, hbiD, hbiD0,
        hcopy_ab, hsdiff] <;>
      ac_rfl
  · rw [extDissocAt_of_not_isEdge he]
    have hcov0 : coveringFacts J₀ a b = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ he (hedge_iff.mpr ⟨hab, hn⟩)
    simp only [he, L', R', D', addL, addR, addD, false_and,
      decide_false, Bool.false_eq_true, ↓reduceIte, hbiL0, hbiR0, hbiD0]
    rw [← hsdiff, hcov_ab, hcov0, Finset.sdiff_empty]

/-- Universal homomorphism builder out of any `DanglingExt J₀ rem inst`: given a homomorphism `h`
from `removedCore J₀ rem` to `T` and compatible images for every attached/detached leaf edge, `inst`
maps homomorphically to `T`. -/
theorem DanglingExt.hasHom {J₀ inst T : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) (h : ℕ → ℕ)
    (hcore : IsHom (removedCore J₀ rem) T h)
    (hL : ∀ p ∈ d.L, ∃ y, edgeType J₀ p.1 p.2 ⊆ edgeType T (h p.1) y)
    (hR : ∀ p ∈ d.R, ∃ x, edgeType J₀ p.1 p.2 ⊆ edgeType T x (h p.2))
    (hD : ∀ p ∈ d.D, ∃ x y, edgeType J₀ p.1 p.2 ⊆ edgeType T x y) :
    HasHom inst T := by
  classical
  let g (z : ℕ) : ℕ :=
    if h1 : ∃ p ∈ d.L, d.vLeaf p = z then (hL h1.choose h1.choose_spec.1).choose
    else if h2 : ∃ p ∈ d.R, d.uLeaf p = z then (hR h2.choose h2.choose_spec.1).choose
    else if h3 : ∃ p ∈ d.D, d.dFst p = z then (hD h3.choose h3.choose_spec.1).choose
    else if h4 : ∃ p ∈ d.D, d.dSnd p = z then
      (hD h4.choose h4.choose_spec.1).choose_spec.choose
    else h z
  have chooseL_eq : ∀ {q p : ℕ × ℕ} (hq : q ∈ d.L) (hp : p ∈ d.L), q = p →
      (hL q hq).choose = (hL p hp).choose := by rintro _ _ _ _ rfl; rfl
  have chooseR_eq : ∀ {q p : ℕ × ℕ} (hq : q ∈ d.R) (hp : p ∈ d.R), q = p →
      (hR q hq).choose = (hR p hp).choose := by rintro _ _ _ _ rfl; rfl
  have chooseD1_eq : ∀ {q p : ℕ × ℕ} (hq : q ∈ d.D) (hp : p ∈ d.D), q = p →
      (hD q hq).choose = (hD p hp).choose := by rintro _ _ _ _ rfl; rfl
  have chooseD2_eq : ∀ {q p : ℕ × ℕ} (hq : q ∈ d.D) (hp : p ∈ d.D), q = p →
      (hD q hq).choose_spec.choose = (hD p hp).choose_spec.choose := by rintro _ _ _ _ rfl; rfl
  have hg_core : ∀ x < d.base, g x = h x := fun x _ ↦ by
    have n1 : ¬ ∃ p ∈ d.L, d.vLeaf p = x := fun ⟨p, hp, _⟩ ↦ by have := d.leaves_ge.1 hp; omega
    have n2 : ¬ ∃ p ∈ d.R, d.uLeaf p = x := fun ⟨p, hp, _⟩ ↦ by have := d.leaves_ge.2.1 hp; omega
    have n3 : ¬ ∃ p ∈ d.D, d.dFst p = x :=
      fun ⟨p, hp, _⟩ ↦ by have := (d.leaves_ge.2.2 hp).1; omega
    have n4 : ¬ ∃ p ∈ d.D, d.dSnd p = x :=
      fun ⟨p, hp, _⟩ ↦ by have := (d.leaves_ge.2.2 hp).2.1; omega
    simp only [g, n1, n2, n3, n4, ↓reduceDIte]
  have hg_L : ∀ (p : ℕ × ℕ) (hp : p ∈ d.L), g (d.vLeaf p) = (hL p hp).choose := fun p hp ↦ by
    have h1 : ∃ q ∈ d.L, d.vLeaf q = d.vLeaf p := ⟨p, hp, rfl⟩
    simp only [g, h1, ↓reduceDIte]
    exact chooseL_eq h1.choose_spec.1 hp (d.vLeaf_inj h1.choose_spec.1 hp h1.choose_spec.2)
  have hg_R : ∀ (p : ℕ × ℕ) (hp : p ∈ d.R), g (d.uLeaf p) = (hR p hp).choose := fun p hp ↦ by
    have n1 : ¬ ∃ q ∈ d.L, d.vLeaf q = d.uLeaf p := fun ⟨q, hq, he⟩ ↦ d.disj_LR hq hp he
    have h2 : ∃ q ∈ d.R, d.uLeaf q = d.uLeaf p := ⟨p, hp, rfl⟩
    simp only [g, n1, h2, ↓reduceDIte]
    exact chooseR_eq h2.choose_spec.1 hp (d.uLeaf_inj h2.choose_spec.1 hp h2.choose_spec.2)
  have hg_D1 : ∀ (p : ℕ × ℕ) (hp : p ∈ d.D), g (d.dFst p) = (hD p hp).choose := fun p hp ↦ by
    have n1 : ¬ ∃ q ∈ d.L, d.vLeaf q = d.dFst p := fun ⟨q, hq, he⟩ ↦ (d.disj_LD hq hp).1 he
    have n2 : ¬ ∃ q ∈ d.R, d.uLeaf q = d.dFst p := fun ⟨q, hq, he⟩ ↦ (d.disj_RD hq hp).1 he
    have h3 : ∃ q ∈ d.D, d.dFst q = d.dFst p := ⟨p, hp, rfl⟩
    simp only [g, n1, n2, h3, ↓reduceDIte]
    exact chooseD1_eq h3.choose_spec.1 hp (d.dFst_inj h3.choose_spec.1 hp h3.choose_spec.2)
  have hg_D2 : ∀ (p : ℕ × ℕ) (hp : p ∈ d.D),
      g (d.dSnd p) = (hD p hp).choose_spec.choose := fun p hp ↦ by
    have n1 : ¬ ∃ q ∈ d.L, d.vLeaf q = d.dSnd p := fun ⟨q, hq, he⟩ ↦ (d.disj_LD hq hp).2 he
    have n2 : ¬ ∃ q ∈ d.R, d.uLeaf q = d.dSnd p := fun ⟨q, hq, he⟩ ↦ (d.disj_RD hq hp).2 he
    have n3 : ¬ ∃ q ∈ d.D, d.dFst q = d.dSnd p := fun ⟨q, hq, he⟩ ↦ d.disj_DD hq hp he
    have h4 : ∃ q ∈ d.D, d.dSnd q = d.dSnd p := ⟨p, hp, rfl⟩
    simp only [g, n1, n2, n3, h4, ↓reduceDIte]
    exact chooseD2_eq h4.choose_spec.1 hp (d.dSnd_inj h4.choose_spec.1 hp h4.choose_spec.2)
  refine ⟨g, fun F hF ↦ ?_⟩
  rw [d.inst_eq] at hF
  simp only [Finset.mem_union, Finset.mem_biUnion] at hF
  rcases hF with ((hc | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩
  · have hFJ := (Finset.mem_sdiff.mp hc).1
    rw [Fact.map_congr (h := h) (hg_core _ (d.dom_lt_base (fst_mem_dom hFJ)))
      (hg_core _ (d.dom_lt_base (snd_mem_dom hFJ)))]
    exact hcore hc
  · refine map_mem_of_edgeType_subset ?_ hFp
    rw [hg_core _ (d.rem_wf (d.L_sub hp).1).2.1, hg_L p hp]
    exact (hL p hp).choose_spec
  · refine map_mem_of_edgeType_subset ?_ hFp
    rw [hg_R p hp, hg_core _ (d.rem_wf (d.R_sub hp).1).2.2.1]
    exact (hR p hp).choose_spec
  · refine map_mem_of_edgeType_subset ?_ hFp
    rw [hg_D1 p hp, hg_D2 p hp]
    exact (hD p hp).choose_spec.choose_spec

/-- Bound on `extraFacts` and copy elements for an unremoved core pair `(a, b)` in a `DanglingExt`
whose dangling edges all have type `⊆ C = edgeType J₀ a b`, assuming `a` has no `R`-dangling edges
and `b` has no `L`-dangling edges. -/
theorem DanglingExt.extra_and_lex_le {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {C : Finset (σ × Bool)}
    (hC : ∀ p ∈ rem, edgeType J₀ p.1 p.2 ⊆ C)
    {a b : ℕ} (hab : a ≠ b) (ha : a < d.base) (hb : b < d.base)
    (hn1 : (a, b) ∉ rem) (hn2 : (b, a) ∉ rem)
    (htype_ab : edgeType J₀ a b = C) (hCne : C.Nonempty)
    (hnoRa : ∀ p ∈ d.R, p.2 ≠ a) (hnoLb : ∀ p ∈ d.L, p.1 ≠ b) :
    edgeType inst a b = C ∧
    leftExtraFacts inst a b ⊆ leftExtraFacts J₀ a b ∧
    rightExtraFacts inst a b ⊆ rightExtraFacts J₀ a b ∧
    extraWeight inst a b ≤ extraWeight J₀ a b ∧
    (∀ t, t ∈ leftCopyElems inst a b →
      (t < d.base ∧ t ≠ b ∧ (a, t) ∉ rem ∧ (t, a) ∉ rem ∧ edgeType J₀ a t = C ∧
        (IsEdge J₀ b t → (b, t) ∈ rem ∨ (t, b) ∈ rem)) ∨
      (∃ p ∈ d.L, p.1 = a ∧ d.vLeaf p = t ∧ edgeType J₀ p.1 p.2 = C)) ∧
    (∀ w, w ∈ rightCopyElems inst a b →
      (w < d.base ∧ w ≠ a ∧ (w, b) ∉ rem ∧ (b, w) ∉ rem ∧ edgeType J₀ w b = C ∧
        (IsEdge J₀ a w → (a, w) ∈ rem ∨ (w, a) ∈ rem)) ∨
      (∃ p ∈ d.R, p.2 = b ∧ d.uLeaf p = w ∧ edgeType J₀ p.1 p.2 = C)) := by
  have htab : edgeType inst a b = C := by
    rw [d.edgeType_core ha hb hab, ite_eq_right (by tauto), htype_ab]
  have hunary_core {F : Fact σ} (hFi : F ∈ inst) (heq : F.fst = F.snd) : F ∈ J₀ := by
    rw [d.inst_eq] at hFi
    simp only [Finset.mem_union, Finset.mem_biUnion] at hFi
    rcases hFi with ((hc | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩
    · exact (Finset.mem_sdiff.mp hc).1
    · have := d.leaves_ge.1 hp; have := (d.rem_wf (d.L_sub hp).1).2.1
      obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFp <;> dsimp at heq <;> omega
    · have := d.leaves_ge.2.1 hp; have := (d.rem_wf (d.R_sub hp).1).2.2.1
      obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFp <;> dsimp at heq <;> omega
    · have := (d.leaves_ge.2.2 hp).2.2
      obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFp <;> dsimp at heq <;> omega
  have hLE : leftExtraFacts inst a b ⊆ leftExtraFacts J₀ a b := by
    intro F hF
    rw [mem_leftExtraFacts_iff hab] at hF ⊢
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨x, hxa, hxb, hcov, hnss, htri_or⟩
    · exact Or.inl ⟨hunary_core hFi (h1.trans h2.symm), h1, h2⟩
    · have hedge_ax : IsEdge inst a x := ⟨hxa.symm, F, hcov⟩
      have hx_lt : x < d.base := by
        by_contra hge
        have hx_ge := Nat.le_of_not_lt hge
        rcases (d.edge_core_fresh_iff ha hx_ge).mp hedge_ax with
          ⟨p, hp, hpa, hpx⟩ | ⟨p, hp, hpa, _⟩
        · subst hpa; subst hpx
          have hsub : edgeType inst p.1 (d.vLeaf p) ⊆ C :=
            (d.coveringFacts_leaf_left hp).2 ▸ hC p (d.L_sub hp).1
          rw [htab] at hnss htri_or
          rcases htri_or with ⟨_, hbx⟩ | hne
          · rcases (d.edge_core_fresh_iff hb hx_ge).mp hbx with
              ⟨q, hq, hqb, _⟩ | ⟨q, hq, _, heq⟩
            · exact hnoLb q hq hqb
            · exact d.disj_LR hp hq heq.symm
          · exact hnss (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        · exact hnoRa p hp hpa
      have hcov_eq := d.coveringFacts_core ha hx_lt hxa.symm
      have hnrem : ¬ ((a, x) ∈ rem ∨ (x, a) ∈ rem) := fun hr ↦ by
        rw [hcov_eq, ite_eq_left hr] at hcov; simp at hcov
      rw [hcov_eq, ite_eq_right hnrem] at hcov
      have htx : edgeType inst a x = edgeType J₀ a x := by
        rw [d.edgeType_core ha hx_lt hxa.symm, ite_eq_right hnrem]
      rw [htab, htx] at hnss htri_or
      refine Or.inr ⟨x, hxa, hxb, hcov, by rwa [htype_ab], ?_⟩
      rw [htype_ab]
      rcases htri_or with ⟨_, hbx⟩ | hne
      · obtain ⟨G, hG⟩ := hbx.2
        rw [d.coveringFacts_core hb hx_lt hbx.1] at hG
        split_ifs at hG <;> [simp at hG; exact Or.inl ⟨⟨hxa.symm, F, hcov⟩, hbx.1, G, hG⟩]
      · exact Or.inr hne
  have hRE : rightExtraFacts inst a b ⊆ rightExtraFacts J₀ a b := by
    intro F hF
    rw [mem_rightExtraFacts_iff hab] at hF ⊢
    rcases hF with ⟨hFi, h1, h2⟩ | ⟨w, hwb, hwa, hcov, hnss, htri_or⟩
    · exact Or.inl ⟨hunary_core hFi (h1.trans h2.symm), h1, h2⟩
    · have hedge_wb : IsEdge inst w b := ⟨hwb, F, hcov⟩
      have hw_lt : w < d.base := by
        by_contra hge
        have hw_ge := Nat.le_of_not_lt hge
        rcases (d.edge_core_fresh_iff hb hw_ge).mp (isEdge_comm.mp hedge_wb) with
          ⟨p, hp, hpb, _⟩ | ⟨p, hp, hpb, hpw⟩
        · exact hnoLb p hp hpb
        · subst hpb; subst hpw
          have hsub : edgeType inst (d.uLeaf p) p.2 ⊆ C :=
            (d.coveringFacts_leaf_right hp).2 ▸ hC p (d.R_sub hp).1
          rw [htab] at hnss htri_or
          rcases htri_or with ⟨haw, _⟩ | hne
          · rcases (d.edge_core_fresh_iff ha hw_ge).mp haw with
              ⟨q, hq, _, heq⟩ | ⟨q, hq, hqa, _⟩
            · exact d.disj_LR hq hp heq
            · exact hnoRa q hq hqa
          · exact hnss (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hcov_eq := d.coveringFacts_core hw_lt hb hwb
      have hnrem : ¬ ((w, b) ∈ rem ∨ (b, w) ∈ rem) := fun hr ↦ by
        rw [hcov_eq, ite_eq_left hr] at hcov; simp at hcov
      rw [hcov_eq, ite_eq_right hnrem] at hcov
      have htw : edgeType inst w b = edgeType J₀ w b := by
        rw [d.edgeType_core hw_lt hb hwb, ite_eq_right hnrem]
      rw [htab, htw] at hnss htri_or
      refine Or.inr ⟨w, hwb, hwa, hcov, by rwa [htype_ab], ?_⟩
      rw [htype_ab]
      rcases htri_or with ⟨haw, _⟩ | hne
      · obtain ⟨G, hG⟩ := haw.2
        rw [d.coveringFacts_core ha hw_lt haw.1] at hG
        split_ifs at hG
        · simp at hG
        · exact Or.inl ⟨⟨haw.1, G, hG⟩, hwb.symm, F, by rwa [coveringFacts_comm]⟩
      · exact Or.inr hne
  refine ⟨htab, hLE, hRE, Finset.card_le_card (Finset.union_subset_union hLE hRE),
    fun t ht ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨_, htb, ⟨hat, htype_at⟩, hnt⟩ := Finset.mem_filter.mp ht
    rw [htab] at htype_at
    by_cases ht_lt : t < d.base
    · have hteq := d.edgeType_core ha ht_lt hat.1
      have hnrem : ¬ ((a, t) ∈ rem ∨ (t, a) ∈ rem) := fun hr ↦ by
        rw [hteq, ite_eq_left hr] at htype_at; exact hCne.ne_empty htype_at.symm
      rw [hteq, ite_eq_right hnrem] at htype_at
      push Not at hnrem
      refine Or.inl ⟨ht_lt, htb, hnrem.1, hnrem.2, htype_at, fun hbt ↦ ?_⟩
      by_contra hnr_bt
      obtain ⟨G, hG⟩ := hbt.2
      have hbt' : IsEdge inst b t := ⟨hbt.1, G, by
        rw [d.coveringFacts_core hb ht_lt hbt.1, ite_eq_right hnr_bt]; exact hG⟩
      exact hnt ⟨hat, hbt'⟩
    · rcases (d.edge_core_fresh_iff ha (Nat.le_of_not_lt ht_lt)).mp hat with
        ⟨p, hp, hpa, hpt⟩ | ⟨p, hp, hpa, _⟩
      · refine Or.inr ⟨p, hp, hpa, hpt, ?_⟩
        rw [← (d.coveringFacts_leaf_left hp).2, hpa, hpt, htype_at]
      · exact absurd hpa (hnoRa p hp)
  · obtain ⟨_, hwa, ⟨hwb, htype_wb⟩, hnt⟩ := Finset.mem_filter.mp hw
    rw [htab] at htype_wb
    by_cases hw_lt : w < d.base
    · have hweq := d.edgeType_core hw_lt hb hwb.1
      have hnrem : ¬ ((w, b) ∈ rem ∨ (b, w) ∈ rem) := fun hr ↦ by
        rw [hweq, ite_eq_left hr] at htype_wb; exact hCne.ne_empty htype_wb.symm
      rw [hweq, ite_eq_right hnrem] at htype_wb
      push Not at hnrem
      refine Or.inl ⟨hw_lt, hwa, hnrem.1, hnrem.2, htype_wb, fun haw ↦ ?_⟩
      by_contra hnr_aw
      obtain ⟨G, hG⟩ := haw.2
      have haw' : IsEdge inst a w := ⟨haw.1, G, by
        rw [d.coveringFacts_core ha hw_lt haw.1, ite_eq_right hnr_aw]; exact hG⟩
      exact hnt ⟨haw', isEdge_comm.mp hwb⟩
    · rcases (d.edge_core_fresh_iff hb (Nat.le_of_not_lt hw_lt)).mp (isEdge_comm.mp hwb) with
        ⟨p, hp, hpb, _⟩ | ⟨p, hp, hpb, hpw⟩
      · exact absurd hpb (hnoLb p hp)
      · refine Or.inr ⟨p, hp, hpb, hpw, ?_⟩
        rw [← (d.coveringFacts_leaf_right hp).2, hpb, hpw, htype_wb]

/-- Sequential extended dissociation over any finite set `rem` of subcritical pairs: preserves any
homomorphism-closed query `Q` and produces a `DanglingExt J₀ rem inst` certificate with
`d.base = base`. -/
theorem DanglingExt.exists_seq {Q : Query σ} (hQ : Q.IsHomClosed)
    {J₀ : DBInstance σ} (hQJ : Q J₀) (rem : Finset (ℕ × ℕ)) (base : ℕ)
    (hbase : freshBase J₀ ≤ base)
    (hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem)
    (hstep : ∀ (sub : Finset (ℕ × ℕ)) (inst : DBInstance σ) (d : DanglingExt J₀ sub inst),
      sub ⊆ rem → d.base = base → ∀ p ∈ rem \ sub,
        edgeWeight inst p.1 p.2 < Q.criticalWeight ∨
        (edgeWeight inst p.1 p.2 = Q.criticalWeight ∧
          extraWeight inst p.1 p.2 < Q.criticalExtraWeight) ∨
        (edgeWeight inst p.1 p.2 = Q.criticalWeight ∧
          extraWeight inst p.1 p.2 = Q.criticalExtraWeight ∧
          LexLt (lexWeight inst p.1 p.2) Q.criticalLexWeight)) :
    ∃ (inst : DBInstance σ) (d : DanglingExt J₀ rem inst), d.base = base ∧ Q inst := by
  have haux : ∀ (S : Finset (ℕ × ℕ)), S ⊆ rem →
      ∃ (inst : DBInstance σ) (d : DanglingExt J₀ S inst), d.base = base ∧ Q inst := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨J₀, DanglingExt.empty J₀ base hbase, rfl, hQJ⟩
    | @insert p S hp ih =>
      intro hSrem
      have hsub : S ⊆ rem := (Finset.subset_insert p S).trans hSrem
      have hp_rem : p ∈ rem := hSrem (Finset.mem_insert_self p S)
      obtain ⟨inst, d, hdb, hQi⟩ := ih hsub
      obtain ⟨hne, h1, h2, hrev⟩ := hwf p hp_rem
      have hcrit := hstep S inst d hsub hdb p (Finset.mem_sdiff.mpr ⟨hp_rem, hp⟩)
      have hQd : Q (extDissoc inst p.1 p.2) := Q.extDissoc_of_subcritical hQ hQi hcrit
      let M := max (freshBase inst) d.base
      have hQd' : Q (extDissocAt inst p.1 p.2 M) :=
        hQ hQd (hasHom_extDissoc_extDissocAt inst p.1 p.2 M)
      refine ⟨extDissocAt inst p.1 p.2 M,
        d.step hne (hdb.symm ▸ h1) (hdb.symm ▸ h2) hp (fun hr ↦ hrev (hsub hr)),
        hdb, hQd'⟩
  exact haux rem Finset.Subset.rfl

/-- Specialization of `DanglingExt.exists_seq` when every pair in `rem` has strictly subcritical
weight (`< Θ`) in `J₀` or non-increasing extra weight (`< Ξ`). -/
theorem DanglingExt.exists_seq_weight_or_extra {Q : Query σ} (hQ : Q.IsHomClosed)
    {J₀ : DBInstance σ} (hQJ : Q J₀) {C : Finset (σ × Bool)}
    (hCcard : C.card = Q.criticalWeight) (hCne : C.Nonempty)
    (rem : Finset (ℕ × ℕ)) (base : ℕ) (hbase : freshBase J₀ ≤ base)
    (hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem)
    (hC : ∀ p ∈ rem, edgeType J₀ p.1 p.2 ⊆ C)
    (hsub : ∀ p ∈ rem, edgeType J₀ p.1 p.2 ⊂ C ∨
      (edgeType J₀ p.1 p.2 = C ∧ extraWeight J₀ p.1 p.2 < Q.criticalExtraWeight ∧
        (∀ q ∈ rem, q.2 ≠ p.1) ∧ (∀ q ∈ rem, q.1 ≠ p.2))) :
    ∃ (inst : DBInstance σ) (d : DanglingExt J₀ rem inst), d.base = base ∧ Q inst := by
  refine DanglingExt.exists_seq hQ hQJ rem base hbase hwf fun sub inst d hsr hdb p hp ↦ ?_
  obtain ⟨hp_rem, hp_nsub⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hne, ha, hb, hrev⟩ := hwf p hp_rem
  have hn2 : (p.2, p.1) ∉ sub := fun hr ↦ hrev (hsr hr)
  have htype : edgeType inst p.1 p.2 = edgeType J₀ p.1 p.2 := by
    rw [d.edgeType_core (hdb.symm ▸ ha) (hdb.symm ▸ hb) hne, ite_eq_right (by tauto)]
  rcases hsub p hp_rem with hss | ⟨heqC, hexlt, hnoR, hnoL⟩
  · refine Or.inl ?_
    rw [edgeWeight_eq_card_edgeType, htype, ← hCcard]
    exact Finset.card_lt_card hss
  · refine Or.inr (Or.inl ⟨by rw [edgeWeight_eq_card_edgeType, htype, heqC, hCcard], ?_⟩)
    have hbd := d.extra_and_lex_le (fun q hq ↦ hC q (hsr hq)) hne
      (hdb.symm ▸ ha) (hdb.symm ▸ hb) hp_nsub hn2 heqC hCne
      (fun q hq ↦ hnoR q (hsr (d.R_sub hq).1))
      (fun q hq ↦ hnoL q (hsr (d.L_sub hq).1))
    exact hbd.2.2.2.1.trans_lt hexlt

/-! ### Cleaning lemma, Claim 4.8, Lemma 4.18, and Proposition 4.17 -/

/-- Drop all dangling edges directly attached to `u` (via `L`) or `v` (via `R`) from a
`DanglingExt`, reproducing step `I₁ ↦ I₂` of Figure 3 (`minimal.tex:261–266`). -/
@[expose]
def DanglingExt.dropEndpoints {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) (u v : ℕ) : DanglingExt J₀ rem
      (removedCore J₀ rem ∪
        (d.L.filter fun p ↦ p.1 ≠ u).biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) ∪
        (d.R.filter fun p ↦ p.2 ≠ v).biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) ∪
        d.D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (d.dFst p) (d.dSnd p))) where
  L := d.L.filter fun p ↦ p.1 ≠ u
  R := d.R.filter fun p ↦ p.2 ≠ v
  D := d.D
  vLeaf := d.vLeaf
  uLeaf := d.uLeaf
  dFst := d.dFst
  dSnd := d.dSnd
  base := d.base
  dom_lt_base := d.dom_lt_base
  rem_wf := d.rem_wf
  L_sub _ hp := d.L_sub (Finset.mem_filter.mp hp).1
  R_sub _ hp := d.R_sub (Finset.mem_filter.mp hp).1
  D_sub := d.D_sub
  leaves_ge := ⟨fun _ hp ↦ d.leaves_ge.1 (Finset.mem_filter.mp hp).1,
    fun _ hp ↦ d.leaves_ge.2.1 (Finset.mem_filter.mp hp).1, d.leaves_ge.2.2⟩
  vLeaf_inj := d.vLeaf_inj.mono (Finset.filter_subset _ _)
  uLeaf_inj := d.uLeaf_inj.mono (Finset.filter_subset _ _)
  dFst_inj := d.dFst_inj
  dSnd_inj := d.dSnd_inj
  disj_LR _ hp _ hq := d.disj_LR (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
  disj_LD _ hp _ hq := d.disj_LD (Finset.mem_filter.mp hp).1 hq
  disj_RD _ hp _ hq := d.disj_RD (Finset.mem_filter.mp hp).1 hq
  disj_DD := d.disj_DD
  inst_eq := rfl

/-- Core cleaning construction used for both Claim 4.8 and Proposition 4.17: dissociates all
garbage edges incident to a tight edge `(u, v)` of critical weight `Θ` and folds their dangling
copies into `(u, v)`, yielding a clean tight edge of weight `Θ`, non-increased extra weight, and
(when extra weight equals `Ξ`) unchanged extra and lexicographic weights
(`minimal.tex:237–278, 666–678`). -/
theorem Query.clean_tightEdge_preserving_weights {Q : Query σ} (hQ : Q.IsHomClosed)
    {I : DBInstance σ} {u v : ℕ} (ht : Q.IsTightEdge I u v)
    (hw : edgeWeight I u v = Q.criticalWeight) :
    ∃ I₂ : DBInstance σ,
      Q.IsTightEdge I₂ u v ∧
      IsCleanEdge I₂ u v ∧
      edgeType I₂ u v = edgeType I u v ∧
      edgeWeight I₂ u v = Q.criticalWeight ∧
      leftExtraFacts I₂ u v ⊆ leftExtraFacts I u v ∧
      rightExtraFacts I₂ u v ⊆ rightExtraFacts I u v ∧
      (extraWeight I₂ u v = extraWeight I u v →
        leftCopyElems I₂ u v ⊆ leftCopyElems I u v ∧
        rightCopyElems I₂ u v ⊆ rightCopyElems I u v) := by
  set C := edgeType I u v
  have huv : u ≠ v := ht.1.1.1
  have hCcard : C.card = Q.criticalWeight := by rw [← edgeWeight_eq_card_edgeType, hw]
  have hCne : C.Nonempty := edgeType_nonempty_iff.mpr ht.1.1
  set base := freshBase I
  have hu_lt : u < base := lt_freshBase_of_mem_dom ht.1.1.fst_mem_dom
  have hv_lt : v < base := lt_freshBase_of_mem_dom ht.1.1.snd_mem_dom
  let remL : Finset (ℕ × ℕ) := (leftGarbageElems I u v).image fun t ↦ (u, t)
  let remR : Finset (ℕ × ℕ) := (rightGarbageElems I u v).image fun w ↦ (w, v)
  let rem : Finset (ℕ × ℕ) := remL ∪ remR
  have hrem_spec : ∀ p ∈ rem,
      (p.1 = u ∧ p.2 ∈ leftGarbageElems I u v) ∨ (p.2 = v ∧ p.1 ∈ rightGarbageElems I u v) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hL | hR
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hL; exact Or.inl ⟨rfl, ht⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hR; exact Or.inr ⟨rfl, hw⟩
  have hrem_ss : ∀ p ∈ rem, IsEdge I p.1 p.2 ∧ edgeType I p.1 p.2 ⊂ C := by
    intro p hp
    rcases hrem_spec p hp with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases p with ⟨_, t⟩; dsimp at h1 h2; subst h1
      exact (Finset.mem_filter.mp h2).2
    · rcases p with ⟨w, _⟩; dsimp at h1 h2; subst h2
      exact (Finset.mem_filter.mp h1).2
  have huv_nrem : (u, v) ∉ rem := fun h ↦ (hrem_ss _ h).2.ne rfl
  have hvu_nrem : (v, u) ∉ rem := fun h ↦ by
    have hlt := Finset.card_lt_card (hrem_ss _ h).2
    simp only [card_edgeType, coveringFacts_comm I v u, C] at hlt
    omega
  have hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem := by
    intro p hp
    obtain ⟨he, hss⟩ := hrem_ss p hp
    refine ⟨he.1, lt_freshBase_of_mem_dom he.fst_mem_dom,
      lt_freshBase_of_mem_dom he.snd_mem_dom, fun hrev ↦ ?_⟩
    rcases p with ⟨px, py⟩
    rcases hrem_spec (px, py) hp with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
      rcases hrem_spec (py, px) hrev with ⟨k1, k2⟩ | ⟨k2, k1⟩ <;> dsimp at *
    · exact he.1 (h1.trans k1.symm)
    · exact huv (h1.symm.trans k2)
    · exact huv (k1.symm.trans h2)
    · exact he.1 (k2.trans h2.symm)
  obtain ⟨I₁, d₁, hdb, hQI₁⟩ := DanglingExt.exists_seq_weight_or_extra hQ ht.2.1 hCcard hCne
    rem base le_rfl hwf (fun p hp ↦ (hrem_ss p hp).2.subset) (fun p hp ↦ Or.inl (hrem_ss p hp).2)
  let I₂ := removedCore I rem ∪
    (d₁.L.filter fun p ↦ p.1 ≠ u).biUnion (fun p ↦ copyEdge I p.1 p.2 p.1 (d₁.vLeaf p)) ∪
    (d₁.R.filter fun p ↦ p.2 ≠ v).biUnion (fun p ↦ copyEdge I p.1 p.2 (d₁.uLeaf p) p.2) ∪
    d₁.D.biUnion (fun p ↦ copyEdge I p.1 p.2 (d₁.dFst p) (d₁.dSnd p))
  let d₂ : DanglingExt I rem I₂ := d₁.dropEndpoints u v
  have hd₂b : d₂.base = base := hdb
  have htype₂ : edgeType I₂ u v = C := by
    rw [d₂.edgeType_core (hd₂b.symm ▸ hu_lt) (hd₂b.symm ▸ hv_lt) huv,
      ite_eq_right (not_or.mpr ⟨huv_nrem, hvu_nrem⟩)]
  have hhom₁₂ : HasHom I₁ I₂ := by
    refine d₁.hasHom id (fun F hF ↦ by
        rw [Fact.map_id]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hF)))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · by_cases hpu : p.1 = u
      · refine ⟨v, ?_⟩; dsimp only [id]; rw [hpu, htype₂]
        simpa only [← hpu] using (hrem_ss p (d₁.L_sub hp).1).2.subset
      · have hp₂ : p ∈ d₂.L := Finset.mem_filter.mpr ⟨hp, hpu⟩
        exact ⟨d₂.vLeaf p, (d₂.coveringFacts_leaf_left hp₂).2.symm.subset⟩
    · by_cases hpv : p.2 = v
      · refine ⟨u, ?_⟩; dsimp only [id]; rw [hpv, htype₂]
        simpa only [← hpv] using (hrem_ss p (d₁.R_sub hp).1).2.subset
      · have hp₂ : p ∈ d₂.R := Finset.mem_filter.mpr ⟨hp, hpv⟩
        exact ⟨d₂.uLeaf p, (d₂.coveringFacts_leaf_right hp₂).2.symm.subset⟩
    · exact ⟨u, v, by rw [htype₂]; exact (hrem_ss p (d₁.D_sub hp).1).2.subset⟩
  have hQI₂ : Q I₂ := hQ hQI₁ hhom₁₂
  have hnoLu : ∀ p ∈ d₂.L, p.1 ≠ u := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hnoLv : ∀ p ∈ d₂.L, p.1 ≠ v := fun p hp h ↦ by
    rcases hrem_spec p (d₂.L_sub hp).1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact huv (h1.symm.trans h)
    · exact (d₂.rem_wf (d₂.L_sub hp).1).1 (h.trans h2.symm)
  have hnoRu : ∀ p ∈ d₂.R, p.2 ≠ u := fun p hp h ↦ by
    rcases hrem_spec p (d₂.R_sub hp).1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (d₂.rem_wf (d₂.R_sub hp).1).1 (h1.trans h.symm)
    · exact huv (h.symm.trans h2)
  have hnoRv : ∀ p ∈ d₂.R, p.2 ≠ v := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hclean : IsCleanEdge I₂ u v := by
    rw [isCleanEdge_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · obtain ⟨_, hut, hss⟩ := Finset.mem_filter.mp ht
      rw [htype₂] at hss
      by_cases ht_lt : t < d₂.base
      · have hteq := d₂.edgeType_core (hd₂b.symm ▸ hu_lt) ht_lt hut.1
        by_cases hr : (u, t) ∈ rem ∨ (t, u) ∈ rem
        · have hne := edgeType_nonempty_iff.mpr hut
          simp only [hteq, hr, ↓reduceIte] at hne
          exact hne.ne_empty rfl
        · simp only [hteq, hr, ↓reduceIte] at hss
          have heI : IsEdge I u t := edgeType_nonempty_iff.mp (by
            have hne := edgeType_nonempty_iff.mpr hut
            simpa only [hteq, hr, ↓reduceIte] using hne)
          have hmem : t ∈ leftGarbageElems I u v :=
            Finset.mem_filter.mpr ⟨heI.snd_mem_dom, heI, hss⟩
          exact hr (Or.inl (Finset.mem_union_left _
            (Finset.mem_image_of_mem (fun x ↦ (u, x)) hmem)))
      · rcases (d₂.edge_core_fresh_iff (hd₂b.symm ▸ hu_lt) (Nat.le_of_not_lt ht_lt)).mp hut with
          ⟨p, hp, hpu, _⟩ | ⟨p, hp, hpu, _⟩
        · exact hnoLu p hp hpu
        · exact hnoRu p hp hpu
    · obtain ⟨_, hwv, hss⟩ := Finset.mem_filter.mp hw
      rw [htype₂] at hss
      by_cases hw_lt : w < d₂.base
      · have hweq := d₂.edgeType_core hw_lt (hd₂b.symm ▸ hv_lt) hwv.1
        by_cases hr : (w, v) ∈ rem ∨ (v, w) ∈ rem
        · have hne := edgeType_nonempty_iff.mpr hwv
          simp only [hweq, hr, ↓reduceIte] at hne
          exact hne.ne_empty rfl
        · simp only [hweq, hr, ↓reduceIte] at hss
          have heI : IsEdge I w v := edgeType_nonempty_iff.mp (by
            have hne := edgeType_nonempty_iff.mpr hwv
            simpa only [hweq, hr, ↓reduceIte] using hne)
          have hmem : w ∈ rightGarbageElems I u v :=
            Finset.mem_filter.mpr ⟨heI.fst_mem_dom, heI, hss⟩
          exact hr (Or.inl (Finset.mem_union_right _
            (Finset.mem_image_of_mem (fun x ↦ (x, v)) hmem)))
      · rcases (d₂.edge_core_fresh_iff (hd₂b.symm ▸ hv_lt) (Nat.le_of_not_lt hw_lt)).mp
            (isEdge_comm.mp hwv) with ⟨p, hp, hpv, _⟩ | ⟨p, hp, hpv, _⟩
        · exact hnoLv p hp hpv
        · exact hnoRv p hp hpv
  -- Tightness of `(u, v)` in `I₂` via `HasHom (extDissocAt I₂ u v M) (dissoc I u v)`
  have htight₂ : Q.IsTightEdge I₂ u v := by
    let M := max (freshBase I₂) d₂.base
    let d₃ := d₂.step huv (hd₂b.symm ▸ hu_lt) (hd₂b.symm ▸ hv_lt) huv_nrem hvu_nrem
    set mI := freshBase I + u + v
    have hhom_diss : HasHom (extDissocAt I₂ u v M) (dissoc I u v) := by
      have htype_uv' : C ⊆ edgeType (dissoc I u v) u (mI + 1) := by
        intro lbl hlbl
        refine mem_edgeType.mpr ⟨by omega, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        rcases lbl with ⟨R, _ | _⟩ <;> exact Finset.mem_image_of_mem _ hlbl
      have htype_u'v : C ⊆ edgeType (dissoc I u v) mI v := by
        intro lbl hlbl
        refine mem_edgeType.mpr ⟨by omega, Finset.mem_union_right _ ?_⟩
        rcases lbl with ⟨R, _ | _⟩ <;> exact Finset.mem_image_of_mem _ hlbl
      have htype_rem : ∀ p ∈ rem, edgeType I p.1 p.2 ⊆ edgeType (dissoc I u v) p.1 p.2 := by
        intro p hp lbl hlbl
        obtain ⟨hne, hFI⟩ := mem_edgeType.mp hlbl
        refine mem_edgeType.mpr ⟨hne, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hFI, fun hc ↦ ?_⟩))⟩
        obtain ⟨_, _, hdir⟩ := mem_coveringFacts.mp hc
        rcases lbl with ⟨R, _ | _⟩ <;> simp only [mkEdgeFact_false, mkEdgeFact_true] at hdir
        · rcases hdir with ⟨a, b⟩ | ⟨a, b⟩
          · exact hvu_nrem (by rw [← a, ← b]; exact hp)
          · exact huv_nrem (by rw [← b, ← a]; exact hp)
        · rcases hdir with ⟨a, b⟩ | ⟨a, b⟩
          · exact huv_nrem (by rw [← a, ← b]; exact hp)
          · exact hvu_nrem (by rw [← b, ← a]; exact hp)
      refine d₃.hasHom id
        (fun F hF ↦ by
          obtain ⟨hFI, hnb⟩ := Finset.mem_sdiff.mp hF
          rw [Fact.map_id]
          refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hFI, fun hc ↦ hnb ?_⟩))
          exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_insert_self _ _, hc⟩)
        (fun p hp ↦ by
          rcases Finset.mem_insert.mp (d₃.L_sub hp).1 with rfl | hp'
          · exact ⟨mI + 1, htype_uv'⟩
          · exact ⟨p.2, htype_rem p hp'⟩)
        (fun p hp ↦ by
          rcases Finset.mem_insert.mp (d₃.R_sub hp).1 with rfl | hp'
          · exact ⟨mI, htype_u'v⟩
          · exact ⟨p.1, htype_rem p hp'⟩)
        (fun p hp ↦ by
          rcases Finset.mem_insert.mp (d₃.D_sub hp).1 with rfl | hp'
          · exact ⟨u, mI + 1, htype_uv'⟩
          · exact ⟨p.1, p.2, htype_rem p hp'⟩)
    have hnot_ext : ¬ Q (extDissoc I₂ u v) := fun hQe ↦
      ht.2.2 (hQ (hQ hQe (hasHom_extDissoc_extDissocAt I₂ u v M)) hhom_diss)
    have hnl₂ : IsNonLeafEdge I₂ u v := by
      by_contra hnot_nl
      exact hnot_ext ((extDissoc_iff_of_not_isNonLeafEdge hQ hnot_nl).mpr hQI₂)
    exact ⟨hnl₂, hQI₂, fun hQd ↦ hnot_ext ((extDissoc_eq_dissoc hnl₂).symm ▸ hQd)⟩
  have hbd := d₂.extra_and_lex_le (fun p hp ↦ (hrem_ss p hp).2.subset) huv
    (hd₂b.symm ▸ hu_lt) (hd₂b.symm ▸ hv_lt) huv_nrem hvu_nrem rfl hCne hnoRu hnoLv
  refine ⟨I₂, htight₂, hclean, htype₂, by rw [edgeWeight_eq_card_edgeType, htype₂, hCcard],
    hbd.2.1, hbd.2.2.1, fun hew_eq ↦ ?_⟩
  have hex_eq : extraFacts I₂ u v = extraFacts I u v :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset_union hbd.2.1 hbd.2.2.1) hew_eq.ge
  refine ⟨fun t ht ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hbd.2.2.2.2.1 t ht with ⟨_, htv, _, _, htype_ut, htri_imp⟩ | ⟨p, hp, hpu, _⟩
    · have hutI : IsEdge I u t := edgeType_nonempty_iff.mp (htype_ut.symm ▸ hCne)
      refine Finset.mem_filter.mpr ⟨hutI.snd_mem_dom, htv, ⟨hutI, htype_ut⟩, fun ⟨_, hvtI⟩ ↦ ?_⟩
      obtain ⟨F, hF⟩ := hutI.2
      have hF_exI : F ∈ extraFacts I u v := Finset.mem_union_left _ <|
        (mem_leftExtraFacts_iff huv).mpr <| Or.inr
          ⟨t, hutI.1.symm, htv, hF, by simp [htype_ut, C], Or.inl ⟨hutI, hvtI⟩⟩
      rw [← hex_eq] at hF_exI
      rcases Finset.mem_union.mp hF_exI with hFL | hFR
      · have hFcov₂ : F ∈ coveringFacts I₂ u t := by
          obtain ⟨_, _, hut₂, _⟩ := Finset.mem_filter.mp ht
          have ht_lt : t < d₂.base := hd₂b.symm ▸ lt_freshBase_of_mem_dom hutI.snd_mem_dom
          have hceq := d₂.coveringFacts_core (hd₂b.symm ▸ hu_lt) ht_lt hutI.1
          rw [hceq]
          split_ifs with hr
          · have hc := hut₂.1.2
            simp only [hceq, hr, ↓reduceIte] at hc
            exact (hc.ne_empty rfl).elim
          · exact hF
        exact (Finset.mem_sdiff.mp hFL).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, hFcov₂⟩))
      · exact (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hFR).1).2.2
          ((mem_coveringFacts_iff_uses hutI.1).mp hF).2.1
    · exact absurd hpu (hnoLu p hp)
  · rcases hbd.2.2.2.2.2 w hw with ⟨_, hwu, _, _, htype_wv, _⟩ | ⟨p, hp, hpv, _⟩
    · have hwvI : IsEdge I w v := edgeType_nonempty_iff.mp (htype_wv.symm ▸ hCne)
      refine Finset.mem_filter.mpr ⟨hwvI.fst_mem_dom, hwu, ⟨hwvI, htype_wv⟩, fun ⟨huwI, _⟩ ↦ ?_⟩
      obtain ⟨F, hF⟩ := hwvI.2
      have hF_exI : F ∈ extraFacts I u v := Finset.mem_union_right _ <|
        (mem_rightExtraFacts_iff huv).mpr <| Or.inr
          ⟨w, hwvI.1, hwu, hF, by simp [htype_wv, C], Or.inl ⟨huwI, isEdge_comm.mp hwvI⟩⟩
      rw [← hex_eq] at hF_exI
      rcases Finset.mem_union.mp hF_exI with hFL | hFR
      · exact (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hFL).1).2.2
          ((mem_coveringFacts_iff_uses hwvI.1).mp hF).2.2
      · have hFcov₂ : F ∈ coveringFacts I₂ w v := by
          obtain ⟨_, _, hwv₂, _⟩ := Finset.mem_filter.mp hw
          have hw_lt : w < d₂.base := hd₂b.symm ▸ lt_freshBase_of_mem_dom hwvI.fst_mem_dom
          have hceq := d₂.coveringFacts_core hw_lt (hd₂b.symm ▸ hv_lt) hwvI.1
          rw [hceq]
          split_ifs with hr
          · have hc := hwv₂.1.2
            simp only [hceq, hr, ↓reduceIte] at hc
            exact (hc.ne_empty rfl).elim
          · exact hF
        exact (Finset.mem_sdiff.mp hFR).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hFcov₂⟩))
    · exact absurd hpv (hnoRv p hp)

/-- **Claim 4.8** (`\label{clm:clean}`, `minimal.tex:129–133`): if a homomorphism-closed query `Q`
has a model with a tight edge,
  then it has a model with a clean tight edge of critical weight `Θ`. -/
theorem Query.exists_clean_tightEdge {Q : Query σ} (hQ : Q.IsHomClosed) (h : Q.HasTightEdge) :
    ∃ I u v, Q.IsTightEdge I u v ∧ IsCleanEdge I u v ∧ edgeWeight I u v = Q.criticalWeight := by
  obtain ⟨I, u, v, ht, hw⟩ := Q.exists_tightEdge_criticalWeight h
  obtain ⟨I₂, ht₂, hc₂, _, hw₂, _⟩ := Q.clean_tightEdge_preserving_weights hQ ht hw
  exact ⟨I₂, u, v, ht₂, hc₂, hw₂⟩

/-- **Lemma 4.18** (`\label{lem:fctremove}`, `minimal.tex:550–569`): for any clean edge `e = (u, v)`
in `I` and subinstance `J ⊆ I`:
1. if `J` drops a covering fact of `e`, `edgeWeight J u v < edgeWeight I u v`;
2. else `edgeWeight J u v = edgeWeight I u v`, and if `J` drops an extra fact,
   `extraWeight J u v < extraWeight I u v`;
3. else `extraWeight J u v = extraWeight I u v`, and if `J` drops a copy fact,
   `LexLt (lexWeight J u v) (lexWeight I u v)`;
4. else `lexWeight J u v = lexWeight I u v`, `incidentFacts J u v = incidentFacts I u v`, and `e`
   remains clean in `J`. -/
theorem subinstance_weight_step {I J : DBInstance σ} {u v : ℕ}
    (he : IsEdge I u v) (hclean : IsCleanEdge I u v) (hJI : J ⊆ I) :
    (¬ coveringFacts I u v ⊆ J → edgeWeight J u v < edgeWeight I u v) ∧
    (coveringFacts I u v ⊆ J →
      edgeWeight J u v = edgeWeight I u v ∧
      (¬ extraFacts I u v ⊆ J → extraWeight J u v < extraWeight I u v) ∧
      (extraFacts I u v ⊆ J →
        extraWeight J u v = extraWeight I u v ∧
        (¬ copyFacts I u v ⊆ J → LexLt (lexWeight J u v) (lexWeight I u v)) ∧
        (copyFacts I u v ⊆ J →
          lexWeight J u v = lexWeight I u v ∧
          incidentFacts J u v = incidentFacts I u v ∧
          IsCleanEdge J u v))) := by
  have hcov_sub : coveringFacts J u v ⊆ coveringFacts I u v := fun F hF ↦ by
    obtain ⟨hne, hFJ, hdir⟩ := mem_coveringFacts.mp hF
    exact mem_coveringFacts.mpr ⟨hne, hJI hFJ, hdir⟩
  refine ⟨fun hnot ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcov_sub, fun heq ↦
      hnot (heq ▸ coveringFacts_subset J u v)⟩), fun hcov_in ↦ ?_⟩
  have hcov_eq : coveringFacts J u v = coveringFacts I u v :=
    Finset.Subset.antisymm hcov_sub fun F hF ↦ by
      obtain ⟨hne, _, hdir⟩ := mem_coveringFacts.mp hF
      exact mem_coveringFacts.mpr ⟨hne, hcov_in hF, hdir⟩
  have htype_eq : edgeType J u v = edgeType I u v := edgeType_congr_coveringFacts hcov_eq
  have hw_eq : edgeWeight J u v = edgeWeight I u v := edgeWeight_congr_coveringFacts hcov_eq
  obtain ⟨hLE, hRE⟩ := extraFacts_mono_of_edgeType_eq he.1 hJI htype_eq
  have hEX : extraFacts J u v ⊆ extraFacts I u v := Finset.union_subset_union hLE hRE
  refine ⟨hw_eq, fun hnot ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hEX, fun heq ↦
      hnot fun F hF ↦ ?_⟩), fun hex_in ↦ ?_⟩
  · rcases Finset.mem_union.mp (heq ▸ hF) with hL | hR
    · exact (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).1
    · exact (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).1
  have mk_cov : ∀ {a b : ℕ} (hab : a ≠ b) (lbl : σ × Bool),
      mkEdgeFact lbl a b ∈ I → mkEdgeFact lbl a b ∈ coveringFacts I a b := fun hab lbl hI ↦
    (mem_coveringFacts_iff_uses hab).mpr ⟨hI,
      (mkEdgeFact_uses_iff lbl _ _ _).mpr (Or.inl rfl),
      (mkEdgeFact_uses_iff lbl _ _ _).mpr (Or.inr rfl)⟩
  have hex_sub : extraFacts I u v ⊆ extraFacts J u v := by
    intro F hF
    have hFJ : F ∈ J := hex_in hF
    rcases Finset.mem_union.mp hF with hL | hR
    · refine Finset.mem_union_left _ ?_
      rw [mem_leftExtraFacts_iff he.1] at hL ⊢
      rcases hL with ⟨_, h1, h2⟩ | ⟨x, hxu, hxv, hcovI, hnssI, htri | hne⟩
      · exact Or.inl ⟨hFJ, h1, h2⟩
      · have hcovJ : F ∈ coveringFacts J u x := by
          obtain ⟨_, hFu, hFx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hcovI
          exact (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hFJ, hFu, hFx⟩
        have hux_sub : coveringFacts I u x ⊆ J := fun G hG ↦ hex_in <| Finset.mem_union_left _ <|
          (mem_leftExtraFacts_iff he.1).mpr (Or.inr ⟨x, hxu, hxv, hG, hnssI, Or.inl htri⟩)
        have hux_eq : edgeType J u x = edgeType I u x :=
          Finset.Subset.antisymm (edgeType_mono hJI u x) fun lbl hlbl ↦
            mem_edgeType.mpr ⟨hxu.symm, hux_sub (mk_cov hxu.symm lbl (mem_edgeType.mp hlbl).2)⟩
        obtain ⟨G, hG⟩ := (isEdge_comm.mp htri.2).2
        have hG_ex : G ∈ rightExtraFacts I u v := by
          refine (mem_rightExtraFacts_iff he.1).mpr (Or.inr ⟨x, hxv, hxu, hG, fun hss ↦ ?_,
            Or.inl htri⟩)
          have hmem : x ∈ rightGarbageElems I u v :=
            Finset.mem_filter.mpr ⟨htri.2.snd_mem_dom, isEdge_comm.mp htri.2, hss⟩
          simp [(isCleanEdge_iff.mp hclean).2] at hmem
        have hvxJ : IsEdge J v x := isEdge_comm.mp ⟨hxv, G, (mem_coveringFacts_iff_uses hxv).mpr
          ⟨hex_in (Finset.mem_union_right _ hG_ex),
           ((mem_coveringFacts_iff_uses hxv).mp hG).2.1,
           ((mem_coveringFacts_iff_uses hxv).mp hG).2.2⟩⟩
        exact Or.inr ⟨x, hxu, hxv, hcovJ, by rwa [htype_eq, hux_eq],
          Or.inl ⟨⟨hxu.symm, F, hcovJ⟩, hvxJ⟩⟩
      · have hcovJ : F ∈ coveringFacts J u x := by
          obtain ⟨_, hFu, hFx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hcovI
          exact (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hFJ, hFu, hFx⟩
        have hux_sub : coveringFacts I u x ⊆ J := fun G hG ↦ hex_in <| Finset.mem_union_left _ <|
          (mem_leftExtraFacts_iff he.1).mpr (Or.inr ⟨x, hxu, hxv, hG, hnssI, Or.inr hne⟩)
        have hux_eq : edgeType J u x = edgeType I u x :=
          Finset.Subset.antisymm (edgeType_mono hJI u x) fun lbl hlbl ↦
            mem_edgeType.mpr ⟨hxu.symm, hux_sub (mk_cov hxu.symm lbl (mem_edgeType.mp hlbl).2)⟩
        exact Or.inr ⟨x, hxu, hxv, hcovJ, by rwa [htype_eq, hux_eq],
          Or.inr (by rwa [htype_eq, hux_eq])⟩
    · refine Finset.mem_union_right _ ?_
      rw [mem_rightExtraFacts_iff he.1] at hR ⊢
      rcases hR with ⟨_, h1, h2⟩ | ⟨w, hwv, hwu, hcovI, hnssI, htri | hne⟩
      · exact Or.inl ⟨hFJ, h1, h2⟩
      · have hcovJ : F ∈ coveringFacts J w v := by
          obtain ⟨_, hFw, hFv⟩ := (mem_coveringFacts_iff_uses hwv).mp hcovI
          exact (mem_coveringFacts_iff_uses hwv).mpr ⟨hFJ, hFw, hFv⟩
        have hwv_sub : coveringFacts I w v ⊆ J := fun G hG ↦ hex_in <| Finset.mem_union_right _ <|
          (mem_rightExtraFacts_iff he.1).mpr (Or.inr ⟨w, hwv, hwu, hG, hnssI, Or.inl htri⟩)
        have hwv_eq : edgeType J w v = edgeType I w v :=
          Finset.Subset.antisymm (edgeType_mono hJI w v) fun lbl hlbl ↦
            mem_edgeType.mpr ⟨hwv, hwv_sub (mk_cov hwv lbl (mem_edgeType.mp hlbl).2)⟩
        obtain ⟨G, hG⟩ := htri.1.2
        have hG_ex : G ∈ leftExtraFacts I u v := by
          refine (mem_leftExtraFacts_iff he.1).mpr (Or.inr ⟨w, hwu, hwv, hG, fun hss ↦ ?_,
            Or.inl htri⟩)
          have hmem : w ∈ leftGarbageElems I u v :=
            Finset.mem_filter.mpr ⟨htri.1.snd_mem_dom, htri.1, hss⟩
          simp [(isCleanEdge_iff.mp hclean).1] at hmem
        have huwJ : IsEdge J u w := ⟨hwu.symm, G, (mem_coveringFacts_iff_uses hwu.symm).mpr
          ⟨hex_in (Finset.mem_union_left _ hG_ex),
           ((mem_coveringFacts_iff_uses hwu.symm).mp hG).2.1,
           ((mem_coveringFacts_iff_uses hwu.symm).mp hG).2.2⟩⟩
        exact Or.inr ⟨w, hwv, hwu, hcovJ, by rwa [htype_eq, hwv_eq],
          Or.inl ⟨huwJ, isEdge_comm.mp ⟨hwv, F, hcovJ⟩⟩⟩
      · have hcovJ : F ∈ coveringFacts J w v := by
          obtain ⟨_, hFw, hFv⟩ := (mem_coveringFacts_iff_uses hwv).mp hcovI
          exact (mem_coveringFacts_iff_uses hwv).mpr ⟨hFJ, hFw, hFv⟩
        have hwv_sub : coveringFacts I w v ⊆ J := fun G hG ↦ hex_in <| Finset.mem_union_right _ <|
          (mem_rightExtraFacts_iff he.1).mpr (Or.inr ⟨w, hwv, hwu, hG, hnssI, Or.inr hne⟩)
        have hwv_eq : edgeType J w v = edgeType I w v :=
          Finset.Subset.antisymm (edgeType_mono hJI w v) fun lbl hlbl ↦
            mem_edgeType.mpr ⟨hwv, hwv_sub (mk_cov hwv lbl (mem_edgeType.mp hlbl).2)⟩
        exact Or.inr ⟨w, hwv, hwu, hcovJ, by rwa [htype_eq, hwv_eq],
          Or.inr (by rwa [htype_eq, hwv_eq])⟩
  have hex_eq : extraFacts J u v = extraFacts I u v := Finset.Subset.antisymm hEX hex_sub
  have hLC_sub : leftCopyElems J u v ⊆ leftCopyElems I u v := by
    intro t ht
    obtain ⟨htJ, htv, ⟨hutJ, htJ_eq⟩, _⟩ := Finset.mem_filter.mp ht
    have hutI : IsEdge I u t := hutJ.mono hJI
    have htI_eq : edgeType I u t = edgeType I u v := by
      by_contra hne
      obtain ⟨F, hF⟩ := hutJ.2
      have hcovI : F ∈ coveringFacts I u t := (mem_coveringFacts_iff_uses hutJ.1).mpr
        ⟨hJI ((mem_coveringFacts_iff_uses hutJ.1).mp hF).1,
         ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.1,
         ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.2⟩
      have hnss : ¬ (edgeType I u t ⊂ edgeType I u v) := fun hss ↦
        hss.not_subset (htype_eq ▸ htJ_eq ▸ edgeType_mono hJI u t)
      have hF_ex : F ∈ extraFacts J u v := hex_eq.symm ▸ Finset.mem_union_left _
        ((mem_leftExtraFacts_iff he.1).mpr (Or.inr ⟨t, hutJ.1.symm, htv, hcovI, hnss, Or.inr hne⟩))
      rcases Finset.mem_union.mp hF_ex with hL | hR
      · exact (Finset.mem_sdiff.mp hL).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht, hF⟩))
      · exact (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.2
          ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.1
    refine Finset.mem_filter.mpr ⟨dom_mono hJI htJ, htv, ⟨hutI, htI_eq⟩, fun htriI ↦ ?_⟩
    obtain ⟨F, hF⟩ := hutJ.2
    have hcovI : F ∈ coveringFacts I u t := (mem_coveringFacts_iff_uses hutJ.1).mpr
      ⟨hJI ((mem_coveringFacts_iff_uses hutJ.1).mp hF).1,
       ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.1,
       ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.2⟩
    have hF_ex : F ∈ extraFacts J u v := hex_eq.symm ▸ Finset.mem_union_left _
      ((mem_leftExtraFacts_iff he.1).mpr
        (Or.inr ⟨t, hutJ.1.symm, htv, hcovI, by simp [htI_eq], Or.inl htriI⟩))
    rcases Finset.mem_union.mp hF_ex with hL | hR
    · exact (Finset.mem_sdiff.mp hL).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, ht, hF⟩))
    · exact (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.2
        ((mem_coveringFacts_iff_uses hutJ.1).mp hF).2.1
  have hRC_sub : rightCopyElems J u v ⊆ rightCopyElems I u v := by
    intro w hw
    obtain ⟨hwJ, hwu, ⟨hwvJ, hwJ_eq⟩, _⟩ := Finset.mem_filter.mp hw
    have hwvI : IsEdge I w v := hwvJ.mono hJI
    have hwI_eq : edgeType I w v = edgeType I u v := by
      by_contra hne
      obtain ⟨F, hF⟩ := hwvJ.2
      have hcovI : F ∈ coveringFacts I w v := (mem_coveringFacts_iff_uses hwvJ.1).mpr
        ⟨hJI ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).1,
         ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.1,
         ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.2⟩
      have hnss : ¬ (edgeType I w v ⊂ edgeType I u v) := fun hss ↦
        hss.not_subset (htype_eq ▸ hwJ_eq ▸ edgeType_mono hJI w v)
      have hF_ex : F ∈ extraFacts J u v := hex_eq.symm ▸ Finset.mem_union_right _
        ((mem_rightExtraFacts_iff he.1).mpr (Or.inr ⟨w, hwvJ.1, hwu, hcovI, hnss, Or.inr hne⟩))
      rcases Finset.mem_union.mp hF_ex with hL | hR
      · exact (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
          ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.2
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, hw, hF⟩))
    refine Finset.mem_filter.mpr ⟨dom_mono hJI hwJ, hwu, ⟨hwvI, hwI_eq⟩, fun htriI ↦ ?_⟩
    obtain ⟨F, hF⟩ := hwvJ.2
    have hcovI : F ∈ coveringFacts I w v := (mem_coveringFacts_iff_uses hwvJ.1).mpr
      ⟨hJI ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).1,
       ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.1,
       ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.2⟩
    have hF_ex : F ∈ extraFacts J u v := hex_eq.symm ▸ Finset.mem_union_right _
      ((mem_rightExtraFacts_iff he.1).mpr
        (Or.inr ⟨w, hwvJ.1, hwu, hcovI, by simp [hwI_eq], Or.inl htriI⟩))
    rcases Finset.mem_union.mp hF_ex with hL | hR
    · exact (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
        ((mem_coveringFacts_iff_uses hwvJ.1).mp hF).2.2
    · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨w, hw, hF⟩))
  refine ⟨congrArg Finset.card hex_eq, fun hnot ↦ ?_, fun hcp_in ↦ ?_⟩
  · refine LexLt.of_le_le_ne (Finset.card_le_card hLC_sub) (Finset.card_le_card hRC_sub) fun heq ↦
      hnot fun F hF ↦ ?_
    have hLC_eq := Finset.eq_of_subset_of_card_le hLC_sub (congrArg Prod.fst heq).ge
    have hRC_eq := Finset.eq_of_subset_of_card_le hRC_sub (congrArg Prod.snd heq).ge
    rcases Finset.mem_union.mp hF with hL | hR
    · obtain ⟨t, ht, hcovI⟩ := Finset.mem_biUnion.mp hL
      rw [← hLC_eq] at ht
      have htype_eq_t : edgeType J u t = edgeType I u t := by
        rw [(Finset.mem_filter.mp ht).2.2.1.2, htype_eq,
          (Finset.mem_filter.mp (hLC_sub ht)).2.2.1.2]
      have hcov_eq_t : coveringFacts J u t = coveringFacts I u t := by
        rw [← instantiateEdgeType_edgeType, ← instantiateEdgeType_edgeType, htype_eq_t]
      rw [← hcov_eq_t] at hcovI
      exact coveringFacts_subset J u t hcovI
    · obtain ⟨w, hw, hcovI⟩ := Finset.mem_biUnion.mp hR
      rw [← hRC_eq] at hw
      have htype_eq_w : edgeType J w v = edgeType I w v := by
        rw [(Finset.mem_filter.mp hw).2.2.1.2, htype_eq,
          (Finset.mem_filter.mp (hRC_sub hw)).2.2.1.2]
      have hcov_eq_w : coveringFacts J w v = coveringFacts I w v := by
        rw [← instantiateEdgeType_edgeType, ← instantiateEdgeType_edgeType, htype_eq_w]
      rw [← hcov_eq_w] at hcovI
      exact coveringFacts_subset J w v hcovI
  · have hinc_eq : incidentFacts J u v = incidentFacts I u v := by
      refine Finset.Subset.antisymm
        (Finset.union_subset_union
          (fun F hF ↦ mem_leftIncidentFacts.mpr ⟨hJI (mem_leftIncidentFacts.mp hF).1,
            (mem_leftIncidentFacts.mp hF).2⟩)
          (fun F hF ↦ mem_rightIncidentFacts.mpr ⟨hJI (mem_rightIncidentFacts.mp hF).1,
            (mem_rightIncidentFacts.mp hF).2⟩))
        fun F hF ↦ ?_
      have hFJ : F ∈ J := by
        rcases Finset.mem_union.mp hF with hL | hR
        · by_cases hcp : F ∈ leftCopyFacts I u v
          · exact hcp_in (Finset.mem_union_left _ hcp)
          · have hng : F ∉ leftGarbageFacts I u v := by
              have : leftGarbageFacts I u v = ∅ := (Finset.union_eq_empty.mp hclean).1
              simp [this]
            exact hex_in (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hL, Finset.notMem_union.mpr ⟨hng, hcp⟩⟩))
        · by_cases hcp : F ∈ rightCopyFacts I u v
          · exact hcp_in (Finset.mem_union_right _ hcp)
          · have hng : F ∉ rightGarbageFacts I u v := by
              have : rightGarbageFacts I u v = ∅ := (Finset.union_eq_empty.mp hclean).2
              simp [this]
            exact hex_in (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hR, Finset.notMem_union.mpr ⟨hng, hcp⟩⟩))
      rcases Finset.mem_union.mp hF with hL | hR
      · exact Finset.mem_union_left _
          (mem_leftIncidentFacts.mpr ⟨hFJ, (mem_leftIncidentFacts.mp hL).2⟩)
      · exact Finset.mem_union_right _
          (mem_rightIncidentFacts.mpr ⟨hFJ, (mem_rightIncidentFacts.mp hR).2⟩)
    have hcov_ut : ∀ {t}, t ≠ v → coveringFacts J u t = coveringFacts I u t := fun {t} htv ↦ by
      by_cases hut : u = t
      · simp [hut]
      · ext F
        simp only [mem_coveringFacts_iff_uses hut]
        refine ⟨fun ⟨hFJ, h1, h2⟩ ↦ ⟨hJI hFJ, h1, h2⟩, fun ⟨hFI, h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
        have hFL : F ∈ incidentFacts I u v := Finset.mem_union_left _
          (mem_leftIncidentFacts.mpr ⟨hFI, h1, fun hv ↦ by
            rcases (coveringFacts_uses_iff ((mem_coveringFacts_iff_uses hut).mpr ⟨hFI, h1,
              h2⟩) v).mp hv
              with rfl | rfl <;> [exact he.1 rfl; exact htv rfl]⟩)
        rw [← hinc_eq] at hFL
        rcases Finset.mem_union.mp hFL with hL | hR
        · exact (mem_leftIncidentFacts.mp hL).1
        · exact (mem_rightIncidentFacts.mp hR).1
    have hcov_wv : ∀ {w}, w ≠ u → coveringFacts J w v = coveringFacts I w v := fun {w} hwu ↦ by
      by_cases hwv : w = v
      · simp [hwv]
      · ext F
        simp only [mem_coveringFacts_iff_uses hwv]
        refine ⟨fun ⟨hFJ, h1, h2⟩ ↦ ⟨hJI hFJ, h1, h2⟩, fun ⟨hFI, h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
        have hFR : F ∈ incidentFacts I u v := Finset.mem_union_right _
          (mem_rightIncidentFacts.mpr ⟨hFI, h2, fun hu ↦ by
            rcases (coveringFacts_uses_iff ((mem_coveringFacts_iff_uses hwv).mpr ⟨hFI, h1,
              h2⟩) u).mp hu
              with rfl | rfl <;> [exact hwu rfl; exact he.1 rfl]⟩)
        rw [← hinc_eq] at hFR
        rcases Finset.mem_union.mp hFR with hL | hR
        · exact (mem_leftIncidentFacts.mp hL).1
        · exact (mem_rightIncidentFacts.mp hR).1
    have hLC_eq : leftCopyElems J u v = leftCopyElems I u v :=
      Finset.Subset.antisymm hLC_sub fun t ht ↦ by
        obtain ⟨_, htv, ⟨hutI, htI⟩, hntI⟩ := Finset.mem_filter.mp ht
        have hutJ : IsEdge J u t := ⟨hutI.1, (hcov_ut htv).symm ▸ hutI.2⟩
        have hteq : edgeType J u t = edgeType I u t := edgeType_congr_coveringFacts (hcov_ut htv)
        exact Finset.mem_filter.mpr ⟨hutJ.snd_mem_dom, htv,
          ⟨hutJ, by rw [hteq, htype_eq, htI]⟩,
          fun ⟨_, hvt⟩ ↦ hntI ⟨hutI, hvt.mono hJI⟩⟩
    have hRC_eq : rightCopyElems J u v = rightCopyElems I u v :=
      Finset.Subset.antisymm hRC_sub fun w hw ↦ by
        obtain ⟨_, hwu, ⟨hwvI, hwI⟩, hntI⟩ := Finset.mem_filter.mp hw
        have hwvJ : IsEdge J w v := ⟨hwvI.1, (hcov_wv hwu).symm ▸ hwvI.2⟩
        have hweq : edgeType J w v = edgeType I w v := edgeType_congr_coveringFacts (hcov_wv hwu)
        exact Finset.mem_filter.mpr ⟨hwvJ.fst_mem_dom, hwu,
          ⟨hwvJ, by rw [hweq, htype_eq, hwI]⟩,
          fun ⟨huw, _⟩ ↦ hntI ⟨huw.mono hJI, isEdge_comm.mp hwvI⟩⟩
    have hcleanJ : IsCleanEdge J u v := by
      rw [isCleanEdge_iff]
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
      · obtain ⟨_, hutJ, hss⟩ := Finset.mem_filter.mp ht
        have htv : t ≠ v := fun r ↦ hss.ne (by subst r; rfl)
        have hmem : t ∈ leftGarbageElems I u v := Finset.mem_filter.mpr
          ⟨(hutJ.mono hJI).snd_mem_dom, hutJ.mono hJI, by
            rwa [← edgeType_congr_coveringFacts (hcov_ut htv), ← htype_eq]⟩
        simp [(isCleanEdge_iff.mp hclean).1] at hmem
      · obtain ⟨_, hwvJ, hss⟩ := Finset.mem_filter.mp hw
        have hwu : w ≠ u := fun r ↦ hss.ne (by subst r; rfl)
        have hmem : w ∈ rightGarbageElems I u v := Finset.mem_filter.mpr
          ⟨(hwvJ.mono hJI).fst_mem_dom, hwvJ.mono hJI, by
            rwa [← edgeType_congr_coveringFacts (hcov_wv hwu), ← htype_eq]⟩
        simp [(isCleanEdge_iff.mp hclean).2] at hmem
    exact ⟨lexWeight_congr hLC_eq hRC_eq, hinc_eq, hcleanJ⟩

/-- **Definition 4.16** (`minimal.tex:521–527`): a **critical model** `(I, (u, v), F_L, F_R)` of a
query `Q` is a subinstance-minimal model `I` of `Q` equipped with a clean tight edge `e = (u, v)`
achieving critical weight `Θ`, critical extra weight `Ξ`, and critical lexicographic weight `Λ`,
together with a chosen left-incident fact `F_L` and right-incident fact `F_R` of `e`. -/
structure CriticalModel (Q : Query σ) where
  /-- Underlying subinstance-minimal model `I`. -/
  I : DBInstance σ
  /-- Left endpoint `u` of the critical edge `e = (u, v)`. -/
  u : ℕ
  /-- Right endpoint `v` of the critical edge `e = (u, v)`. -/
  v : ℕ
  /-- Chosen left-incident fact `F_L ∈ leftIncidentFacts I u v`. -/
  FL : Fact σ
  /-- Chosen right-incident fact `F_R ∈ rightIncidentFacts I u v`. -/
  FR : Fact σ
  /-- `I` is subinstance-minimal for `Q`. -/
  minimal : Q.IsSubinstanceMinimal I
  /-- `(u, v)` is tight for `Q` in `I`. -/
  tight : Q.IsTightEdge I u v
  /-- `(u, v)` is clean in `I`. -/
  clean : IsCleanEdge I u v
  /-- `(u, v)` has weight `Θ = Q.criticalWeight`. -/
  weight_eq : edgeWeight I u v = Q.criticalWeight
  /-- `(u, v)` has extra weight `Ξ = Q.criticalExtraWeight`. -/
  extraWeight_eq : extraWeight I u v = Q.criticalExtraWeight
  /-- `(u, v)` has lexicographic weight `Λ = Q.criticalLexWeight`. -/
  lexWeight_eq : lexWeight I u v = Q.criticalLexWeight
  /-- `F_L` is a left-incident fact of `(u, v)` in `I`. -/
  FL_mem : FL ∈ leftIncidentFacts I u v
  /-- `F_R` is a right-incident fact of `(u, v)` in `I`. -/
  FR_mem : FR ∈ rightIncidentFacts I u v

theorem CriticalModel.uv_ne {Q : Query σ} (M : CriticalModel Q) : M.u ≠ M.v :=
  M.tight.1.1.1

/-- Directional edge type `C` of the critical edge `(M.u, M.v)`. -/
@[expose] def CriticalModel.edgeSig {Q : Query σ} (M : CriticalModel Q) : Finset (σ × Bool) :=
  edgeType M.I M.u M.v

/-- `M.edgeSig` equals `edgeType M.I M.u M.v`. -/
theorem CriticalModel.edgeSig_eq_edgeType {Q : Query σ} (M : CriticalModel Q) :
    M.edgeSig = edgeType M.I M.u M.v :=
  rfl

/-- Instantiating `M.edgeSig` on `(M.u, M.v)` recovers `coveringFacts M.I M.u M.v`. -/
@[simp]
theorem CriticalModel.instantiateEdgeType_edgeSig_self {Q : Query σ} (M : CriticalModel Q) :
    instantiateEdgeType M.edgeSig M.u M.v = coveringFacts M.I M.u M.v :=
  instantiateEdgeType_edgeType M.I M.u M.v

theorem CriticalModel.card_edgeSig {Q : Query σ} (M : CriticalModel Q) :
    M.edgeSig.card = Q.criticalWeight := by
  rw [edgeSig, ← edgeWeight_eq_card_edgeType, M.weight_eq]

theorem CriticalModel.edgeSig_nonempty {Q : Query σ} (M : CriticalModel Q) :
    M.edgeSig.Nonempty :=
  edgeType_nonempty_iff.mpr M.tight.1.1

theorem CriticalModel.weight_pos {Q : Query σ} (M : CriticalModel Q) :
    0 < Q.criticalWeight :=
  M.weight_eq ▸ edgeWeight_pos M.tight.1.1

/-- Extended dissociation monotonicity on subinstances: if `J ⊆ I` and `(u, v)` is an edge of `I`,
then `extDissoc J u v` has a homomorphism to `dissoc I u v` (`minimal.tex:687–695`). -/
theorem hasHom_extDissoc_dissoc_of_subset {J I : DBInstance σ} (hJI : J ⊆ I)
    {u v : ℕ} (he : IsEdge I u v) : HasHom (extDissoc J u v) (dissoc I u v) := by
  let d₀ := DanglingExt.empty J (freshBase I) (freshBase_mono hJI)
  let M := max (freshBase J) (freshBase I)
  have hu : u < freshBase I := lt_freshBase_of_mem_dom he.fst_mem_dom
  have hv : v < freshBase I := lt_freshBase_of_mem_dom he.snd_mem_dom
  let d₁ := d₀.step he.1 hu hv (by simp) (by simp)
  set mI := freshBase I + u + v
  have hsub := edgeType_mono hJI u v
  have hL : edgeType J u v ⊆ edgeType (dissoc I u v) u (mI + 1) := fun lbl hlbl ↦
    mem_edgeType.mpr ⟨by omega, Finset.mem_union_left _ (Finset.mem_union_right _
      (by rcases lbl with ⟨R, _ | _⟩ <;> exact Finset.mem_image_of_mem _ (hsub hlbl)))⟩
  have hR : edgeType J u v ⊆ edgeType (dissoc I u v) mI v := fun lbl hlbl ↦
    mem_edgeType.mpr ⟨by omega, Finset.mem_union_right _
      (by rcases lbl with ⟨R, _ | _⟩ <;> exact Finset.mem_image_of_mem _ (hsub hlbl))⟩
  refine (hasHom_extDissoc_extDissocAt J u v M).trans ?_
  refine d₁.hasHom id
    (fun F hF ↦ by
      obtain ⟨hFJ, hnc⟩ := Finset.mem_sdiff.mp hF
      rw [Fact.map_id]
      refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hJI hFJ, fun hcI ↦ hnc ?_⟩))
      simp only [Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty]
      exact (mem_coveringFacts_iff_uses he.1).mpr
        ⟨hFJ, ((mem_coveringFacts_iff_uses he.1).mp hcI).2⟩)
    (fun p hp ↦ by
      have : p = (u, v) := Finset.mem_singleton.mp (d₁.L_sub hp).1
      subst this; exact ⟨mI + 1, hL⟩)
    (fun p hp ↦ by
      have : p = (u, v) := Finset.mem_singleton.mp (d₁.R_sub hp).1
      subst this; exact ⟨mI, hR⟩)
    (fun p hp ↦ by
      have : p = (u, v) := Finset.mem_singleton.mp (d₁.D_sub hp).1
      subst this; exact ⟨u, mI + 1, hL⟩)

/-- **Proposition 4.17** (`\label{prp:critical}`, `minimal.tex:531–534, 654–741`): every
homomorphism-closed query `Q` that has a model with a tight edge has a critical model. -/
theorem Query.exists_criticalModel {Q : Query σ} (hQ : Q.IsHomClosed) (h : Q.HasTightEdge) :
    Nonempty (CriticalModel Q) := by
  obtain ⟨I, u, v, ht, hw, hξ, hlx⟩ := Q.exists_tightEdge_criticalLexWeight h
  obtain ⟨I₂, ht₂, hc₂, _, hw₂, hLE, hRE, hcp_imp⟩ :=
    Q.clean_tightEdge_preserving_weights hQ ht hw
  have hξ₂ : extraWeight I₂ u v = Q.criticalExtraWeight :=
    le_antisymm
      ((Finset.card_le_card (Finset.union_subset_union hLE hRE)).trans (le_of_eq hξ))
      (Q.criticalExtraWeight_le ht₂ hw₂)
  obtain ⟨hLC, hRC⟩ := hcp_imp (hξ₂.trans hξ.symm)
  have hlx₂ : lexWeight I₂ u v = Q.criticalLexWeight := by
    by_contra hne
    exact Q.not_lexLt_criticalLexWeight ht₂ hw₂ hξ₂
      (LexLt.of_le_le_ne
        ((Finset.card_le_card hLC).trans (congrArg Prod.fst hlx).le)
        ((Finset.card_le_card hRC).trans (congrArg Prod.snd hlx).le) hne)
  obtain ⟨J, hJI₂, hJmin⟩ := Q.exists_subinstanceMinimal ht₂.2.1
  have hnot_extJ : ¬ Q (extDissoc J u v) := fun hQe ↦
    ht₂.2.2 (hQ hQe (hasHom_extDissoc_dissoc_of_subset hJI₂ ht₂.1.1))
  have hnlJ : IsNonLeafEdge J u v := by
    by_contra hnnl
    exact hnot_extJ ((extDissoc_iff_of_not_isNonLeafEdge hQ hnnl).mpr hJmin.1)
  have htJ : Q.IsTightEdge J u v :=
    ⟨hnlJ, hJmin.1, fun hQd ↦ hnot_extJ ((extDissoc_eq_dissoc hnlJ).symm ▸ hQd)⟩
  obtain ⟨hstep1, hstep2⟩ := subinstance_weight_step ht₂.1.1 hc₂ hJI₂
  have hcov_in : coveringFacts I₂ u v ⊆ J := by
    by_contra hnc
    exact htJ.2.2 (Q.dissoc_of_edgeWeight_lt hJmin.1 hnlJ (hw₂ ▸ hstep1 hnc))
  obtain ⟨hwJ, hstep_ex, hstep3⟩ := hstep2 hcov_in
  have hwJ' : edgeWeight J u v = Q.criticalWeight := hwJ.trans hw₂
  have hex_in : extraFacts I₂ u v ⊆ J := by
    by_contra hne
    exact htJ.2.2 (Q.dissoc_of_extraWeight_lt hJmin.1 hnlJ hwJ' (hξ₂ ▸ hstep_ex hne))
  obtain ⟨hξJ, hstep_cp, hstep4⟩ := hstep3 hex_in
  have hξJ' : extraWeight J u v = Q.criticalExtraWeight := hξJ.trans hξ₂
  have hcp_in : copyFacts I₂ u v ⊆ J := by
    by_contra hnc
    exact htJ.2.2 (Q.dissoc_of_lexWeight_lt hJmin.1 hnlJ hwJ' hξJ' (hlx₂ ▸ hstep_cp hnc))
  obtain ⟨hlxJ, _, hcleanJ⟩ := hstep4 hcp_in
  obtain ⟨FL, hFL⟩ := hnlJ.2.1
  obtain ⟨FR, hFR⟩ := hnlJ.2.2
  exact ⟨⟨J, u, v, FL, FR, hJmin, htJ, hcleanJ, hwJ', hξJ', hlxJ.trans hlx₂, hFL, hFR⟩⟩

end Weights

end Papers.arxiv_2209_11177
