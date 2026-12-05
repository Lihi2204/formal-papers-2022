module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.VertexCoverW3
public import Papers.arxiv_2208_12543.ElimForestFinder
public import Papers.arxiv_2208_12543.ModulatorFPT
import Mathlib.Data.List.GetD

/-!
# Precoloring Extension: Extension Checker, Odometer, and Leaf Peeling (Appendix C.2)

Core combinatorial constructions and semantic equivalences for the algorithmic side of Section C.2
of Bodlaender, Groenland, and Pilipczuk (`arXiv:2208.12543`):

* `precolValidB`, `extendSubtree`, `extendForest`, `odomInc`, `odomVal`: fixed-depth elimination
  forest extension checker and mixed-radix odometer for bounded-palette FPT solving.
* `peelUnprecolored` and `precolPeelToListCol`: leaf-peeling reduction from `PrecoloringExtension`
  (when `|𝒞| > d + |W|`) to `ListColoring` with modulator to treedepth `d - 1`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Part 2: Fixed-depth elimination forest extension checker & mixed-radix odometer -/

/-- Decidable check that `I.precoloring` is internally consistent with palette `C` and graph `G`. -/
@[expose] def precolValidB (I : PrecoloringInstance) (C : List ℕ) : Bool :=
  I.precoloring.all fun p =>
    !decide (p.1 ∈ I.graph.vertices) ||
      (decide (p.2 ∈ C) &&
        I.precoloring.all fun q =>
          !decide (q.1 ∈ I.graph.vertices) ||
            ((!(p.1 == q.1) || (p.2 == q.2)) && (!isAdjB I.graph p.1 q.1 || (p.2 != q.2))))

theorem precolValidB_eq_true_iff (I : PrecoloringInstance) (C : List ℕ) :
    precolValidB I C = true ↔
      (∀ p ∈ I.precoloring, p.1 ∈ I.graph.vertices → p.2 ∈ C) ∧
      (∀ p ∈ I.precoloring, ∀ q ∈ I.precoloring,
        p.1 ∈ I.graph.vertices → q.1 ∈ I.graph.vertices → p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ I.precoloring, ∀ q ∈ I.precoloring,
        p.1 ∈ I.graph.vertices → q.1 ∈ I.graph.vertices →
          I.graph.toSimpleGraph.Adj p.1 q.1 → p.2 ≠ q.2) := by
  unfold precolValidB
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, isAdjB_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun p hp hpV => ((h p hp).resolve_left (by simp [hpV])).1,
      fun p hp q hq hpV hqV heq => ?_, fun p hp q hq hpV hqV hadj => ?_⟩
    · have h2 := (((h p hp).resolve_left (by simp [hpV])).2 q hq).resolve_left (by simp [hqV])
      exact h2.1.resolve_left (by simp [heq])
    · have h2 := (((h p hp).resolve_left (by simp [hpV])).2 q hq).resolve_left (by simp [hqV])
      exact h2.2.resolve_left (by simp [hadj])
  · rintro ⟨hC, hfun, hadj⟩ p hp
    by_cases hpV : p.1 ∈ I.graph.vertices
    · refine Or.inr ⟨hC p hp hpV, fun q hq => ?_⟩
      by_cases hqV : q.1 ∈ I.graph.vertices
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases heq : p.1 = q.1
          · exact Or.inr (hfun p hp q hq hpV hqV heq)
          · exact Or.inl heq
        · by_cases ha : I.graph.toSimpleGraph.Adj p.1 q.1
          · exact Or.inr (hadj p hp q hq hpV hqV ha)
          · exact Or.inl ha
      · exact Or.inl hqV
    · exact Or.inl hpV

/-- Fixed-depth recursive checker: does `fixed` (colors already assigned to the modulator `W` and
strict ancestors of `u`) extend to the subtree of `u` in `(rem, P)`? -/
@[expose] def extendSubtree (I : PrecoloringInstance) (rem : List ℕ) (P : List (ℕ × ℕ))
    (C : List ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | depth + 1, u, fixed =>
    let preU := (I.precoloring.filter fun p => p.1 == u).map Prod.snd
    let avail := if preU.isEmpty then C else preU
    avail.any fun c =>
      decide (c ∈ C) &&
      (fixed.all fun p => !isAdjB I.graph u p.1 || (c != p.2)) &&
      ((rem.filter fun v => v != u && (ElimForestData.mk P 0).parentOf v == u).all fun v =>
        extendSubtree I rem P C depth v ((u, c) :: fixed))

theorem extendSubtree_zero (I : PrecoloringInstance) (rem : List ℕ) (P : List (ℕ × ℕ))
    (C : List ℕ) (u : ℕ) (fixed : List (ℕ × ℕ)) :
    extendSubtree I rem P C 0 u fixed = false := rfl

theorem extendSubtree_succ (I : PrecoloringInstance) (rem : List ℕ) (P : List (ℕ × ℕ))
    (C : List ℕ) (depth u : ℕ) (fixed : List (ℕ × ℕ)) :
    extendSubtree I rem P C (depth + 1) u fixed = (
      let preU := (I.precoloring.filter fun p => p.1 == u).map Prod.snd
      let avail := if preU.isEmpty then C else preU
      avail.any fun c =>
        decide (c ∈ C) &&
        (fixed.all fun p => !isAdjB I.graph u p.1 || (c != p.2)) &&
        ((rem.filter fun v => v != u && (ElimForestData.mk P 0).parentOf v == u).all fun v =>
          extendSubtree I rem P C depth v ((u, c) :: fixed))
    ) := rfl

/-- Checks that `assignW` is a proper coloring of `W` compatible with `I.precoloring` and extends
to every root of `(rem, P)` within depth `d`. -/
@[expose] def extendForest (d : ℕ) (I : PrecoloringInstance) (rem : List ℕ) (P : List (ℕ × ℕ))
    (C : List ℕ) (assignW : List (ℕ × ℕ)) : Bool :=
  (assignW.all fun p =>
    decide (p.2 ∈ C) &&
    (I.precoloring.all fun q => !(q.1 == p.1) || (p.2 == q.2)) &&
    (assignW.all fun q => !isAdjB I.graph p.1 q.1 || (p.2 != q.2))) &&
  ((rem.filter fun r => (ElimForestData.mk P 0).parentOf r == r).all fun r =>
    extendSubtree I rem P C d r assignW)

private theorem elimForest_no_cycle {d : ℕ} {G : Cslib.Complexity.Graph} {rem : List ℕ}
    {P : List (ℕ × ℕ)} (hvalid : ValidElimTable d G rem P) {x : ℕ} (hx : x ∈ rem)
    {k : ℕ} (hk : 0 < k) (hcyc : (ElimForestData.mk P d).parentOf^[k] x = x) :
    (ElimForestData.mk P d).parentOf x = x := by
  set F := ElimForestData.mk P d
  obtain ⟨r, _, hfix⟩ := hvalid.2.2.2.1 x hx
  have hper : ∀ t, F.parentOf^[t * k] x = x := fun t => by
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, iht, hcyc]
  have hfix_ge : ∀ t ≥ r, F.parentOf^[t] x = F.parentOf^[r] x := fun t ht => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ihs (Nat.le_add_right r s)]
      exact hfix
  have h1 : F.parentOf^[r] x = x := by
    have := hfix_ge ((r + 1) * k) (by nlinarith)
    rw [hper (r + 1)] at this; exact this.symm
  rw [← h1]; exact hfix

private theorem extendSubtree_sound {d : ℕ} {I : PrecoloringInstance} {rem : List ℕ}
    {P : List (ℕ × ℕ)} {C : List ℕ}
    (hvalid : ValidElimTable d I.graph rem P)
    (hpre : precolValidB I C = true)
    (hremV : ∀ v ∈ rem, v ∈ I.graph.vertices) :
    ∀ (depth : ℕ) (u : ℕ) (fixed : List (ℕ × ℕ)),
      u ∈ rem →
      (∀ v ∈ rem, (ElimForestData.mk P d).IsAncestor u v →
        ∃ m < depth, (ElimForestData.mk P d).parentOf^[m] v = u) →
      (extendSubtree I rem P C depth u fixed = true ↔
        ∃ f : ℕ → ℕ,
          (∀ v ∈ rem, (ElimForestData.mk P d).IsAncestor u v → f v ∈ C) ∧
          (∀ p ∈ I.precoloring, p.1 ∈ rem → (ElimForestData.mk P d).IsAncestor u p.1 →
            f p.1 = p.2) ∧
          (∀ v ∈ rem, (ElimForestData.mk P d).IsAncestor u v →
            ∀ q ∈ fixed, I.graph.toSimpleGraph.Adj v q.1 → f v ≠ q.2) ∧
          (∀ v₁ ∈ rem, ∀ v₂ ∈ rem,
            (ElimForestData.mk P d).IsAncestor u v₁ → (ElimForestData.mk P d).IsAncestor u v₂ →
            I.graph.toSimpleGraph.Adj v₁ v₂ → f v₁ ≠ f v₂)) := by
  intro depth
  induction depth with
  | zero =>
    intro u fixed hu hdep
    obtain ⟨m, hm, _⟩ := hdep u hu ⟨0, rfl⟩
    omega
  | succ depth ih =>
    intro u fixed hu hdep
    set F := ElimForestData.mk P d
    have hpre_spec := (precolValidB_eq_true_iff I C).1 hpre
    have hchild_anc : ∀ v ∈ rem, v ≠ u → F.parentOf v = u →
        ∀ w ∈ rem, F.IsAncestor v w → F.IsAncestor u w := fun v _ _ hp w _ ⟨m, hm⟩ =>
      ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hp]⟩
    -- Uniqueness of child on root-to-descendant path:
    have hchild_decomp : ∀ w ∈ rem, F.IsAncestor u w →
        w = u ∨ ∃ v ∈ rem, v ≠ u ∧ F.parentOf v = u ∧ F.IsAncestor v w := by
      intro w hw ⟨m, hm⟩
      induction m generalizing w with
      | zero => exact Or.inl hm
      | succ m ihm =>
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hpw : F.parentOf w = u
          · exact Or.inr ⟨w, hw, hwu, hpw, ⟨0, rfl⟩⟩
          · have hpw_mem : F.parentOf w ∈ rem := hvalid.2.2.1 w hw
            have hstep : F.parentOf^[m] (F.parentOf w) = u := by
              rwa [← Function.iterate_succ_apply]
            rcases ihm (F.parentOf w) hpw_mem hstep with heq | ⟨v, hv, hvu, hpv, ⟨k, hk⟩⟩
            · exact absurd heq hpw
            · exact Or.inr ⟨v, hv, hvu, hpv, ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩⟩
    have hnot_anc : ∀ v ∈ rem, v ≠ u → F.parentOf v = u → ¬ F.IsAncestor v u := by
      intro v hv hvu hpv ⟨k, hk⟩
      have hcyc : F.parentOf^[k + 1] v = v := by rw [Function.iterate_succ_apply, hpv, hk]
      have hfix := elimForest_no_cycle hvalid hv (Nat.succ_pos k) hcyc
      exact hvu (hfix.symm.trans hpv)
    have hchild_disj : ∀ v₁ v₂ w, v₁ ∈ rem → v₂ ∈ rem → w ∈ rem →
        v₁ ≠ u → F.parentOf v₁ = u → v₂ ≠ u → F.parentOf v₂ = u →
        F.IsAncestor v₁ w → F.IsAncestor v₂ w → v₁ = v₂ := by
      intro v₁ v₂ w hv₁ hv₂ _ hv₁u hp₁ hv₂u hp₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
      by_cases hle : m₁ ≤ m₂
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hle
        rw [hd', Nat.add_comm, Function.iterate_add_apply, hm₁] at hm₂
        cases d' with
        | zero => exact hm₂
        | succ d'' =>
          rw [Function.iterate_succ_apply, hp₁] at hm₂
          exact absurd ⟨d'', hm₂⟩ (hnot_anc v₂ hv₂ hv₂u hp₂)
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
        rw [hd', Nat.add_comm, Function.iterate_add_apply, hm₂] at hm₁
        cases d' with
        | zero => exact hm₁.symm
        | succ d'' =>
          rw [Function.iterate_succ_apply, hp₂] at hm₁
          exact absurd ⟨d'', hm₁⟩ (hnot_anc v₁ hv₁ hv₁u hp₁)
    have hchild_dep : ∀ v ∈ rem, v ≠ u → F.parentOf v = u →
        ∀ w ∈ rem, F.IsAncestor v w → ∃ m < depth, F.parentOf^[m] w = v := by
      intro v hv hvu hpv w hw hvw
      have huw : F.IsAncestor u w := hchild_anc v hv hvu hpv w hw hvw
      obtain ⟨m, hm, hmw⟩ := hdep w hw huw
      obtain ⟨k, hk⟩ := hvw
      by_cases hlt : k < m
      · exact ⟨k, by omega, hk⟩
      · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
        rw [hs, Nat.add_comm m s, Function.iterate_add_apply, hmw] at hk
        exact absurd ⟨s, hk⟩ (hnot_anc v hv hvu hpv)
    simp only [extendSubtree, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      isAdjB_eq_true_iff, bne_iff_ne, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨c, hc_avail, ⟨hcC, hfix_ok⟩, hch_ok⟩
      have hpre_u : ∀ p ∈ I.precoloring, p.1 = u → c = p.2 := by
        intro p hp hp1
        have hne : ((I.precoloring.filter fun q => q.1 == u).map Prod.snd).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]; intro h0
          have hmem : p.2 ∈ (I.precoloring.filter fun q => q.1 == u).map Prod.snd :=
            List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, beq_iff_eq.2 hp1⟩, rfl⟩
          rw [h0] at hmem; simp at hmem
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
          beq_iff_eq] at hc_avail
        obtain ⟨q, ⟨hq, hq1⟩, rfl⟩ := hc_avail
        exact hpre_spec.2.1 q hq p hp (hq1.symm ▸ hremV u hu) (hp1.symm ▸ hremV u hu)
          (hq1.trans hp1.symm)
      have hch_f : ∀ v ∈ rem, v ≠ u → F.parentOf v = u →
          ∃ f : ℕ → ℕ,
            (∀ w ∈ rem, F.IsAncestor v w → f w ∈ C) ∧
            (∀ p ∈ I.precoloring, p.1 ∈ rem → F.IsAncestor v p.1 → f p.1 = p.2) ∧
            (∀ w ∈ rem, F.IsAncestor v w →
              ∀ q ∈ ((u, c) :: fixed), I.graph.toSimpleGraph.Adj w q.1 → f w ≠ q.2) ∧
            (∀ w₁ ∈ rem, ∀ w₂ ∈ rem, F.IsAncestor v w₁ → F.IsAncestor v w₂ →
              I.graph.toSimpleGraph.Adj w₁ w₂ → f w₁ ≠ f w₂) := by
        intro v hv hvu hpv
        have hsub := hch_ok v ⟨hv, hvu, hpv⟩
        exact (ih v ((u, c) :: fixed) hv (hchild_dep v hv hvu hpv)).1 hsub
      classical
      let f : ℕ → ℕ := fun w =>
        if w = u then c
        else if h : ∃ v ∈ rem, v ≠ u ∧ F.parentOf v = u ∧ F.IsAncestor v w then
          (hch_f h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1).choose w
        else c
      have hf_u : f u = c := by simp [f]
      have hf_sub : ∀ v (hv : v ∈ rem) (hvu : v ≠ u) (hpv : F.parentOf v = u),
          ∀ w ∈ rem, F.IsAncestor v w → f w = (hch_f v hv hvu hpv).choose w := by
        intro v hv hvu hpv w hw hvw
        have hwu : w ≠ u := fun h => hnot_anc v hv hvu hpv (h ▸ hvw)
        have hex : ∃ v' ∈ rem, v' ≠ u ∧ F.parentOf v' = u ∧ F.IsAncestor v' w :=
          ⟨v, hv, hvu, hpv, hvw⟩
        simp only [f, hwu, ↓reduceIte, hex, ↓reduceDIte]
        have hveq : hex.choose = v :=
          hchild_disj hex.choose v w hex.choose_spec.1 hv hw hex.choose_spec.2.1
            hex.choose_spec.2.2.1 hvu hpv hex.choose_spec.2.2.2 hvw
        generalize_proofs _ _ _ _
        subst hveq; rfl
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro w hw huw
        rcases hchild_decomp w hw huw with rfl | ⟨v, hv, hvu, hpv, hvw⟩
        · rw [hf_u]; exact hcC
        · rw [hf_sub v hv hvu hpv w hw hvw]
          exact (hch_f v hv hvu hpv).choose_spec.1 w hw hvw
      · intro p hp hp_rem hup
        rcases hchild_decomp p.1 hp_rem hup with heq | ⟨v, hv, hvu, hpv, hvp⟩
        · rw [heq, hf_u]; exact hpre_u p hp heq
        · rw [hf_sub v hv hvu hpv p.1 hp_rem hvp]
          exact (hch_f v hv hvu hpv).choose_spec.2.1 p hp hp_rem hvp
      · intro w hw huw q hq hadj
        rcases hchild_decomp w hw huw with rfl | ⟨v, hv, hvu, hpv, hvw⟩
        · rw [hf_u]; exact (hfix_ok q hq).resolve_left (not_not.2 hadj)
        · rw [hf_sub v hv hvu hpv w hw hvw]
          exact (hch_f v hv hvu hpv).choose_spec.2.2.1 w hw hvw q (List.mem_cons_of_mem _ hq) hadj
      · intro w₁ hw₁ w₂ hw₂ huw₁ huw₂ hadj
        rcases hchild_decomp w₁ hw₁ huw₁ with hw₁u | ⟨v₁, hv₁, hv₁u, hp₁, hv₁w₁⟩
        · rcases hchild_decomp w₂ hw₂ huw₂ with hw₂u | ⟨v₂, hv₂, hv₂u, hp₂, hv₂w₂⟩
          · exact absurd (hw₁u.trans hw₂u.symm) hadj.ne
          · rw [hw₁u, hf_u, hf_sub v₂ hv₂ hv₂u hp₂ w₂ hw₂ hv₂w₂]
            exact ((hch_f v₂ hv₂ hv₂u hp₂).choose_spec.2.2.1 w₂ hw₂ hv₂w₂ (u, c)
              List.mem_cons_self (hw₁u ▸ hadj).symm).symm
        · rcases hchild_decomp w₂ hw₂ huw₂ with hw₂u | ⟨v₂, hv₂, hv₂u, hp₂, hv₂w₂⟩
          · rw [hw₂u, hf_u, hf_sub v₁ hv₁ hv₁u hp₁ w₁ hw₁ hv₁w₁]
            exact (hch_f v₁ hv₁ hv₁u hp₁).choose_spec.2.2.1 w₁ hw₁ hv₁w₁ (u, c)
              List.mem_cons_self (hw₂u ▸ hadj)
          · have hv_eq : v₁ = v₂ := by
              rcases hvalid.2.2.2.2 w₁ hw₁ w₂ hw₂ hadj with h12 | h21
              · exact hchild_disj v₁ v₂ w₂ hv₁ hv₂ hw₂ hv₁u hp₁ hv₂u hp₂
                  (by obtain ⟨a, ha⟩ := hv₁w₁; obtain ⟨b, hb⟩ := h12
                      exact ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩) hv₂w₂
              · exact hchild_disj v₁ v₂ w₁ hv₁ hv₂ hw₁ hv₁u hp₁ hv₂u hp₂ hv₁w₁
                  (by obtain ⟨a, ha⟩ := hv₂w₂; obtain ⟨b, hb⟩ := h21
                      exact ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩)
            subst hv_eq
            rw [hf_sub v₁ hv₁ hv₁u hp₁ w₁ hw₁ hv₁w₁, hf_sub v₁ hv₁ hv₁u hp₁ w₂ hw₂ hv₂w₂]
            exact (hch_f v₁ hv₁ hv₁u hp₁).choose_spec.2.2.2 w₁ hw₁ w₂ hw₂ hv₁w₁ hv₂w₂ hadj
    · rintro ⟨f, hfC, hfPre, hfFix, hfProp⟩
      refine ⟨f u, ?_, ⟨hfC u hu ⟨0, rfl⟩, fun q hq => ?_⟩, fun v ⟨hv, hvu, hpv⟩ => ?_⟩
      · by_cases hemp : ((I.precoloring.filter fun p => p.1 == u).map Prod.snd).isEmpty = true
        · simp only [hemp]; exact hfC u hu ⟨0, rfl⟩
        · simp only [hemp]
          have hne : ((I.precoloring.filter fun p => p.1 == u).map Prod.snd) ≠ [] := by
            intro h0; rw [h0] at hemp; exact hemp rfl
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc₀
          obtain ⟨hp_mem, hp1⟩ := List.mem_filter.1 hp
          rw [beq_iff_eq] at hp1
          have hfeq : f u = p.2 := by
            have := hfPre p hp_mem (hp1.symm ▸ hu) (hp1.symm ▸ ⟨0, rfl⟩)
            rwa [hp1] at this
          rw [hfeq]
          exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp_mem, beq_iff_eq.2 hp1⟩, rfl⟩
      · by_cases hadj : I.graph.toSimpleGraph.Adj u q.1
        · exact Or.inr (hfFix u hu ⟨0, rfl⟩ q hq hadj)
        · exact Or.inl hadj
      · refine (ih v ((u, f u) :: fixed) hv (hchild_dep v hv hvu hpv)).2 ⟨f, ?_, ?_, ?_, ?_⟩
        · exact fun w hw hvw => hfC w hw (hchild_anc v hv hvu hpv w hw hvw)
        · exact fun p hp hpr hvp => hfPre p hp hpr (hchild_anc v hv hvu hpv p.1 hpr hvp)
        · intro w hw hvw q hq hadj
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact hfProp w hw u hu (hchild_anc v hv hvu hpv w hw hvw) ⟨0, rfl⟩ hadj
          · exact hfFix w hw (hchild_anc v hv hvu hpv w hw hvw) q hq' hadj
        · exact fun w₁ hw₁ w₂ hw₂ h1 h2 =>
            hfProp w₁ hw₁ w₂ hw₂ (hchild_anc v hv hvu hpv w₁ hw₁ h1)
              (hchild_anc v hv hvu hpv w₂ hw₂ h2)

theorem extendForest_eq_true_iff {d : ℕ} {I : PrecoloringInstance} {W rem : List ℕ}
    {P : List (ℕ × ℕ)} {C : List ℕ} {assignW : List (ℕ × ℕ)}
    (hvalid : ValidElimTable d I.graph rem P)
    (hpre : precolValidB I C = true)
    (hW_nodup : W.Nodup)
    (hW_V : ∀ w ∈ W, w ∈ I.graph.vertices)
    (hrem_iff : ∀ v, v ∈ rem ↔ v ∈ I.graph.vertices ∧ v ∉ W)
    (hassignW : assignW.map Prod.fst = W) :
    extendForest d I rem P C assignW = true ↔
      ∃ f : ℕ → ℕ,
        (∀ p ∈ assignW, f p.1 = p.2) ∧
        (∀ u ∈ I.graph.vertices, f u ∈ C) ∧
        (∀ p ∈ I.precoloring, p.1 ∈ I.graph.vertices → f p.1 = p.2) ∧
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → f u ≠ f v) := by
  classical
  set F := ElimForestData.mk P d
  have hremV : ∀ v ∈ rem, v ∈ I.graph.vertices := fun v hv => ((hrem_iff v).1 hv).1
  have hiter_mem : ∀ v ∈ rem, ∀ t, F.parentOf^[t] v ∈ rem := fun v hv t => by
    induction t with
    | zero => exact hv
    | succ k ihk => rw [Function.iterate_succ_apply']; exact hvalid.2.2.1 _ ihk
  have hroot_of : ∀ v ∈ rem, ∃ r ∈ rem, F.parentOf r = r ∧ F.IsAncestor r v := fun v hv => by
    obtain ⟨m, _, hfix⟩ := hvalid.2.2.2.1 v hv
    exact ⟨F.parentOf^[m] v, hiter_mem v hv m, hfix, ⟨m, rfl⟩⟩
  have hroot_uniq : ∀ r₁ r₂ v, r₁ ∈ rem → r₂ ∈ rem → v ∈ rem →
      F.parentOf r₁ = r₁ → F.parentOf r₂ = r₂ → F.IsAncestor r₁ v → F.IsAncestor r₂ v →
      r₁ = r₂ := by
    intro r₁ r₂ v _ _ _ hr₁ hr₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    have hfix : ∀ r, F.parentOf r = r → ∀ k, F.parentOf^[k] r = r := fun r hr k => by
      induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk, hr]
    by_cases hle : m₁ ≤ m₂
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Nat.add_comm, Function.iterate_add_apply, hm₁, hfix r₁ hr₁ k] at hm₂
      exact hm₂
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
      rw [Nat.add_comm, Function.iterate_add_apply, hm₂, hfix r₂ hr₂ k] at hm₁
      exact hm₁.symm
  have hroot_dep : ∀ r ∈ rem, F.parentOf r = r →
      ∀ v ∈ rem, F.IsAncestor r v → ∃ m < d, F.parentOf^[m] v = r := by
    intro r hr hfixr v hv hrv
    obtain ⟨m, hm, hfixm⟩ := hvalid.2.2.2.1 v hv
    have heq := hroot_uniq (F.parentOf^[m] v) r v (hiter_mem v hv m) hr hv hfixm hfixr ⟨m, rfl⟩ hrv
    exact ⟨m, hm, heq⟩
  have hW_uniq : ∀ p ∈ assignW, ∀ q ∈ assignW, p.1 = q.1 → p.2 = q.2 := by
    have hnd : (assignW.map Prod.fst).Nodup := hassignW ▸ hW_nodup
    intro p hp q hq h1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hij : i = j := by
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨i, by simpa using hi⟩)
        (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h1)
      exact Fin.mk.inj this
    subst hij; rfl
  simp only [extendForest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq, bne_iff_ne, isAdjB_eq_true_iff,
    List.mem_filter]
  constructor
  · rintro ⟨hWok, hRoots⟩
    have hr_f : ∀ r ∈ rem, F.parentOf r = r →
        ∃ f : ℕ → ℕ,
          (∀ v ∈ rem, F.IsAncestor r v → f v ∈ C) ∧
          (∀ p ∈ I.precoloring, p.1 ∈ rem → F.IsAncestor r p.1 → f p.1 = p.2) ∧
          (∀ v ∈ rem, F.IsAncestor r v →
            ∀ q ∈ assignW, I.graph.toSimpleGraph.Adj v q.1 → f v ≠ q.2) ∧
          (∀ v₁ ∈ rem, ∀ v₂ ∈ rem, F.IsAncestor r v₁ → F.IsAncestor r v₂ →
            I.graph.toSimpleGraph.Adj v₁ v₂ → f v₁ ≠ f v₂) := fun r hr hfix =>
      (extendSubtree_sound hvalid hpre hremV d r assignW hr (hroot_dep r hr hfix)).1
        (hRoots r ⟨hr, hfix⟩)
    let f : ℕ → ℕ := fun u =>
      if h : ∃ p ∈ assignW, p.1 = u then h.choose.2
      else if h2 : ∃ r ∈ rem, F.parentOf r = r ∧ F.IsAncestor r u then
        (hr_f h2.choose h2.choose_spec.1 h2.choose_spec.2.1).choose u
      else 0
    have hf_W : ∀ p ∈ assignW, f p.1 = p.2 := fun p hp => by
      have hex : ∃ q ∈ assignW, q.1 = p.1 := ⟨p, hp, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      exact hW_uniq hex.choose hex.choose_spec.1 p hp hex.choose_spec.2
    have hf_rem : ∀ r (hr : r ∈ rem) (hfix : F.parentOf r = r),
        ∀ v ∈ rem, F.IsAncestor r v → f v = (hr_f r hr hfix).choose v := by
      intro r hr hfix v hv hrv
      have hnotW : ¬ ∃ p ∈ assignW, p.1 = v := by
        rintro ⟨p, hp, rfl⟩
        have hpW : p.1 ∈ W := hassignW ▸ List.mem_map.2 ⟨p, hp, rfl⟩
        exact ((hrem_iff p.1).1 hv).2 hpW
      have hex : ∃ r' ∈ rem, F.parentOf r' = r' ∧ F.IsAncestor r' v := ⟨r, hr, hfix, hrv⟩
      simp only [f, hnotW, ↓reduceDIte, hex]
      have hreq : hex.choose = r :=
        hroot_uniq hex.choose r v hex.choose_spec.1 hr hv hex.choose_spec.2.1 hfix
          hex.choose_spec.2.2 hrv
      generalize_proofs _ _
      subst hreq; rfl
    refine ⟨f, hf_W, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huW : u ∈ W
      · rw [← hassignW, List.mem_map] at huW
        obtain ⟨p, hp, rfl⟩ := huW
        rw [hf_W p hp]; exact (hWok p hp).1.1
      · have hurem : u ∈ rem := (hrem_iff u).2 ⟨hu, huW⟩
        obtain ⟨r, hr, hfix, hru⟩ := hroot_of u hurem
        rw [hf_rem r hr hfix u hurem hru]
        exact (hr_f r hr hfix).choose_spec.1 u hurem hru
    · intro p hp hpV
      by_cases hpW : p.1 ∈ W
      · rw [← hassignW, List.mem_map] at hpW
        obtain ⟨q, hq, hq1⟩ := hpW
        rw [← hq1, hf_W q hq]
        exact ((hWok q hq).1.2 p hp).resolve_left (by simp [hq1])
      · have hprem : p.1 ∈ rem := (hrem_iff p.1).2 ⟨hpV, hpW⟩
        obtain ⟨r, hr, hfix, hrp⟩ := hroot_of p.1 hprem
        rw [hf_rem r hr hfix p.1 hprem hrp]
        exact (hr_f r hr hfix).choose_spec.2.1 p hp hprem hrp
    · intro u hu v hv huv
      by_cases huW : u ∈ W
      · rw [← hassignW, List.mem_map] at huW
        obtain ⟨p, hp, rfl⟩ := huW
        by_cases hvW : v ∈ W
        · rw [← hassignW, List.mem_map] at hvW
          obtain ⟨q, hq, rfl⟩ := hvW
          rw [hf_W p hp, hf_W q hq]
          exact ((hWok p hp).2 q hq).resolve_left (not_not.2 huv)
        · have hvrem : v ∈ rem := (hrem_iff v).2 ⟨hv, hvW⟩
          obtain ⟨r, hr, hfix, hrv⟩ := hroot_of v hvrem
          rw [hf_W p hp, hf_rem r hr hfix v hvrem hrv]
          exact ((hr_f r hr hfix).choose_spec.2.2.1 v hvrem hrv p hp huv.symm).symm
      · have hurem : u ∈ rem := (hrem_iff u).2 ⟨hu, huW⟩
        obtain ⟨r₁, hr₁, hfix₁, hru⟩ := hroot_of u hurem
        by_cases hvW : v ∈ W
        · rw [← hassignW, List.mem_map] at hvW
          obtain ⟨q, hq, rfl⟩ := hvW
          rw [hf_W q hq, hf_rem r₁ hr₁ hfix₁ u hurem hru]
          exact (hr_f r₁ hr₁ hfix₁).choose_spec.2.2.1 u hurem hru q hq huv
        · have hvrem : v ∈ rem := (hrem_iff v).2 ⟨hv, hvW⟩
          obtain ⟨r₂, hr₂, hfix₂, hrv⟩ := hroot_of v hvrem
          have hreq : r₁ = r₂ := by
            rcases hvalid.2.2.2.2 u hurem v hvrem huv with h12 | h21
            · exact hroot_uniq r₁ r₂ v hr₁ hr₂ hvrem hfix₁ hfix₂
                (by obtain ⟨a, ha⟩ := hru; obtain ⟨b, hb⟩ := h12
                    exact ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩) hrv
            · exact hroot_uniq r₁ r₂ u hr₁ hr₂ hurem hfix₁ hfix₂ hru
                (by obtain ⟨a, ha⟩ := hrv; obtain ⟨b, hb⟩ := h21
                    exact ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩)
          subst hreq
          rw [hf_rem r₁ hr₁ hfix₁ u hurem hru, hf_rem r₁ hr₁ hfix₁ v hvrem hrv]
          exact (hr_f r₁ hr₁ hfix₁).choose_spec.2.2.2 u hurem v hvrem hru hrv huv
  · rintro ⟨f, hfW, hfC, hfPre, hfProp⟩
    have hpV : ∀ p ∈ assignW, p.1 ∈ I.graph.vertices := fun p hp =>
      hW_V p.1 (hassignW ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
    refine ⟨fun p hp => ⟨⟨hfW p hp ▸ hfC p.1 (hpV p hp), fun q hq => ?_⟩, fun q hq => ?_⟩,
      fun r ⟨hr, hfix⟩ => ?_⟩
    · by_cases heq : q.1 = p.1
      · exact Or.inr (by rw [← hfW p hp, ← heq]; exact hfPre q hq (heq.symm ▸ hpV p hp))
      · exact Or.inl heq
    · by_cases hadj : I.graph.toSimpleGraph.Adj p.1 q.1
      · exact Or.inr (by
          rw [← hfW p hp, ← hfW q hq]; exact hfProp p.1 (hpV p hp) q.1 (hpV q hq) hadj)
      · exact Or.inl hadj
    · refine (extendSubtree_sound hvalid hpre hremV d r assignW hr (hroot_dep r hr hfix)).2
        ⟨f, fun v hv _ => hfC v (hremV v hv), fun p hp hpr _ => hfPre p hp (hremV p.1 hpr),
          fun v hv _ q hq hadj => by
            rw [← hfW q hq]; exact hfProp v (hremV v hv) q.1 (hpV q hq) hadj,
          fun v₁ hv₁ v₂ hv₂ _ _ => hfProp v₁ (hremV v₁ hv₁) v₂ (hremV v₂ hv₂)⟩

/-! ### Mixed-radix odometer for bounded-list enumeration -/

/-- Mixed-radix increment on digit list `xs` with bases `bs`. -/
@[expose] def odomInc : List ℕ → List ℕ → Option (List ℕ)
  | [], [] => none
  | b :: bs, x :: xs =>
    if x + 1 < b then some ((x + 1) :: xs)
    else (odomInc bs xs).map (0 :: ·)
  | _, _ => none

theorem odomInc_nil : odomInc [] [] = none := rfl
theorem odomInc_nil_cons (x : ℕ) (xs : List ℕ) : odomInc [] (x :: xs) = none := rfl
theorem odomInc_cons_nil (b : ℕ) (bs : List ℕ) : odomInc (b :: bs) [] = none := rfl
theorem odomInc_cons (b : ℕ) (bs : List ℕ) (x : ℕ) (xs : List ℕ) :
    odomInc (b :: bs) (x :: xs) =
      (if x + 1 < b then some ((x + 1) :: xs) else (odomInc bs xs).map (0 :: ·)) := rfl

/-- Mixed-radix integer value of digit list `xs` under bases `bs`. -/
@[expose] def odomVal : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | b :: bs, x :: xs => x + b * odomVal bs xs

/-- Coordinatewise validity of `xs` with respect to positive bases `bs`. -/
@[expose] def OdomValid : List ℕ → List ℕ → Prop
  | [], [] => True
  | b :: bs, x :: xs => x < b ∧ OdomValid bs xs
  | _, _ => False

theorem odomValid_replicate_zero : ∀ bs : List ℕ, (∀ b ∈ bs, 0 < b) →
    OdomValid bs (List.replicate bs.length 0)
  | [], _ => trivial
  | b :: bs, h => ⟨h b List.mem_cons_self,
      odomValid_replicate_zero bs fun b' hb' => h b' (List.mem_cons_of_mem _ hb')⟩

theorem odomVal_replicate_zero : ∀ bs : List ℕ, odomVal bs (List.replicate bs.length 0) = 0
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, List.replicate_succ, odomVal, odomVal_replicate_zero bs,
      Nat.mul_zero, Nat.add_zero]

theorem odomVal_lt_prod : ∀ {bs xs : List ℕ}, OdomValid bs xs → odomVal bs xs < bs.prod
  | [], [], _ => by simp [odomVal]
  | b :: bs, x :: xs, ⟨hx, hxs⟩ => by
    have ih := odomVal_lt_prod hxs
    simp only [odomVal, List.prod_cons]
    have h1 : x + b * odomVal bs xs < b + b * odomVal bs xs := Nat.add_lt_add_right hx _
    have h2 : b + b * odomVal bs xs = b * (odomVal bs xs + 1) := by ring
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_left b ih)

theorem odomInc_some {bs xs xs' : List ℕ} (hv : OdomValid bs xs) (h : odomInc bs xs = some xs') :
    OdomValid bs xs' ∧ odomVal bs xs' = odomVal bs xs + 1 := by
  induction bs generalizing xs xs' with
  | nil => cases xs <;> simp [odomInc] at h
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim hv
    | cons x xs =>
      simp only [odomInc] at h
      split_ifs at h with hlt
      · injection h with hxs'; subst hxs'
        exact ⟨⟨hlt, hv.2⟩, by simp [odomVal]; omega⟩
      · cases hrec : odomInc bs xs with
        | none => rw [hrec] at h; simp at h
        | some ys =>
          rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hyv, hyval⟩ := ih hv.2 hrec
          have hxb : x + 1 = b := by have := hv.1; omega
          refine ⟨⟨by omega, hyv⟩, ?_⟩
          simp only [odomVal, hyval]
          have : b * (odomVal bs xs + 1) = b + b * odomVal bs xs := by ring
          omega

theorem odomInc_none {bs xs : List ℕ} (hv : OdomValid bs xs) (h : odomInc bs xs = none) :
    odomVal bs xs + 1 = bs.prod := by
  induction bs generalizing xs with
  | nil => cases xs with | nil => simp [odomVal] | cons _ _ => exact False.elim hv
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim hv
    | cons x xs =>
      simp only [odomInc] at h
      by_cases hlt : x + 1 < b
      · simp only [hlt, ↓reduceIte] at h; simp at h
      · simp only [hlt, ↓reduceIte] at h
        cases hrec : odomInc bs xs with
        | some ys => rw [hrec] at h; simp at h
        | none =>
          have hy := ih hv.2 hrec
          have hxb : x + 1 = b := by have := hv.1; omega
          simp only [odomVal, List.prod_cons]
          have hmul : b * (odomVal bs xs + 1) = b * bs.prod := congrArg (b * ·) hy
          nlinarith

theorem odomVal_inj {bs xs ys : List ℕ} (hx : OdomValid bs xs) (hy : OdomValid bs ys)
    (heq : odomVal bs xs = odomVal bs ys) : xs = ys := by
  induction bs generalizing xs ys with
  | nil => cases xs <;> cases ys <;> first | rfl | exact False.elim hx | exact False.elim hy
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim hx
    | cons x xs =>
      cases ys with
      | nil => exact False.elim hy
      | cons y ys =>
        simp only [odomVal] at heq
        have hmod : x = y := by
          have h1 := congrArg (· % b) heq
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h1
          exact h1
        subst hmod
        have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le x) hx.1
        have htail : odomVal bs xs = odomVal bs ys :=
          Nat.eq_of_mul_eq_mul_left hbpos (by omega)
        exact congrArg (x :: ·) (ih hx.2 hy.2 htail)

theorem odom_reaches_all {bs : List ℕ} (hb : ∀ b ∈ bs, 0 < b) :
    ∀ k < bs.prod, ∃ xs, OdomValid bs xs ∧ odomVal bs xs = k := by
  induction bs with
  | nil =>
    intro k hk
    simp only [List.prod_nil, Nat.lt_one_iff] at hk
    exact ⟨[], trivial, by simp [odomVal, hk]⟩
  | cons b bs ih =>
    intro k hk
    simp only [List.prod_cons] at hk
    have hbpos : 0 < b := hb b List.mem_cons_self
    have hq : k / b < bs.prod := (Nat.div_lt_iff_lt_mul hbpos).2 (by rwa [Nat.mul_comm])
    obtain ⟨xs, hxs, hval⟩ := ih (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')) (k / b) hq
    refine ⟨(k % b) :: xs, ⟨Nat.mod_lt k hbpos, hxs⟩, ?_⟩
    simp only [odomVal, hval]
    have := Nat.mod_add_div k b
    omega

/-! ### Part 3: Leaf-peeling reduction `precolPeelToListCol` (`|𝒞| > d + |W|`) -/

/-- One round of peeling unprecolored leaves from `rem` with respect to parent table `P`. -/
@[expose] def peelUnprecoloredStep (I : PrecoloringInstance) (P : List (ℕ × ℕ)) (rem : List ℕ) :
    List ℕ :=
  rem.filter fun v =>
    I.precoloring.any (fun p => p.1 == v) ||
      rem.any (fun w => w != v && (ElimForestData.mk P 0).parentOf w == v)

theorem peelUnprecoloredStep_eq (I : PrecoloringInstance) (P : List (ℕ × ℕ)) (rem : List ℕ) :
    peelUnprecoloredStep I P rem = (
  rem.filter fun v =>
    I.precoloring.any (fun p => p.1 == v) ||
      rem.any (fun w => w != v && (ElimForestData.mk P 0).parentOf w == v)
    ) := rfl

/-- `d` rounds of peeling unprecolored leaves from `rem`. -/
@[expose] def peelUnprecolored (d : ℕ) (I : PrecoloringInstance) (P : List (ℕ × ℕ))
    (rem : List ℕ) : List ℕ :=
  (peelUnprecoloredStep I P)^[d] rem

theorem peelUnprecolored_eq (d : ℕ) (I : PrecoloringInstance) (P : List (ℕ × ℕ)) (rem : List ℕ) :
    peelUnprecolored d I P rem = ((peelUnprecoloredStep I P)^[d] rem) := rfl

/-- Trivial YES `ListColoringInstance` (empty graph, modulator size `0`). -/
@[expose] def trivialYesLC : ListColoringInstance := ⟨⟨[], []⟩, []⟩

/-- Trivial NO `ListColoringInstance` (single vertex with empty color list, modulator size `0`). -/
@[expose] def trivialNoLC : ListColoringInstance := ⟨⟨[0], []⟩, []⟩

theorem trivialYesLC_mem : trivialYesLC ∈ ListColoring :=
  ⟨fun _ => 0, fun _ h => by simp [trivialYesLC] at h, fun _ h => by simp [trivialYesLC] at h⟩

theorem trivialNoLC_not_mem : trivialNoLC ∉ ListColoring := by
  rintro ⟨f, hlist, _⟩
  exact List.not_mem_nil (hlist 0 (by simp [trivialNoLC]))

theorem trivialYesLC_mod_zero (d : ℕ) : graphModToTreedepth d trivialYesLC.graph = 0 := by
  rw [graphModToTreedepth_eq]
  apply Nat.eq_zero_of_le_zero
  refine (modToTreedepthNum_le_iff d).2 ⟨∅, by simp, ?_⟩
  refine ⟨⟨id, 0, fun ⟨⟨_, h⟩, _⟩ => False.elim (List.not_mem_nil h)⟩, Nat.zero_le d,
    fun {u} => False.elim (List.not_mem_nil u.1.2)⟩

theorem trivialNoLC_mod_zero {d : ℕ} (hd : 1 ≤ d) :
    graphModToTreedepth d trivialNoLC.graph = 0 := by
  rw [graphModToTreedepth_eq]
  apply Nat.eq_zero_of_le_zero
  refine (modToTreedepthNum_le_iff d).2 ⟨∅, by simp, ?_⟩
  refine ⟨⟨id, 1, fun x => ⟨0, Nat.zero_lt_one, rfl⟩⟩, hd, fun {u v} huv => ?_⟩
  have h1 : u.1.1 = 0 := by have := u.1.2; simpa [trivialNoLC] using this
  have h2 : v.1.1 = 0 := by have := v.1.2; simpa [trivialNoLC] using this
  exact absurd (Subtype.ext (Subtype.ext (h1.trans h2.symm))) huv.ne

/-- Leaf-peeling reduction from `PrecoloringExtension` (in the large-palette regime `|𝒞| > d + |W|`)
to `ListColoring` on a graph with modulator to treedepth `d - 1`. -/
@[expose] def precolPeelToListCol (d : ℕ) (I : PrecoloringInstance) (W rem : List ℕ)
    (P : List (ℕ × ℕ)) (C : List ℕ) : ListColoringInstance :=
  if !precolValidB I C then trivialNoLC
  else
    let rem' := peelUnprecolored d I P rem
    let keepV := (W ++ rem').filter fun v => !I.precoloring.any fun p => p.1 == v
    let keepE := I.graph.edges.filter fun e =>
      decide (e.1 ∈ keepV) && decide (e.2 ∈ keepV)
    let keepL := keepV.flatMap fun v =>
      (C.filter fun c =>
        !I.precoloring.any fun p =>
          decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)).map fun c =>
        (v, c)
    ⟨⟨keepV, keepE⟩, keepL⟩

theorem precolPeelToListCol_eq (d : ℕ) (I : PrecoloringInstance) (W rem : List ℕ)
    (P : List (ℕ × ℕ)) (C : List ℕ) :
    precolPeelToListCol d I W rem P C = (
  if !precolValidB I C then trivialNoLC
  else
    let rem' := peelUnprecolored d I P rem
    let keepV := (W ++ rem').filter fun v => !I.precoloring.any fun p => p.1 == v
    let keepE := I.graph.edges.filter fun e =>
      decide (e.1 ∈ keepV) && decide (e.2 ∈ keepV)
    let keepL := keepV.flatMap fun v =>
      (C.filter fun c =>
        !I.precoloring.any fun p =>
          decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)).map fun c =>
        (v, c)
    ⟨⟨keepV, keepE⟩, keepL⟩
    ) := rfl

private theorem peelStep_sublist (I : PrecoloringInstance) (P : List (ℕ × ℕ)) (rem : List ℕ) :
    (peelUnprecoloredStep I P rem).Sublist rem :=
  List.filter_sublist

private theorem peelStep_color_extend {d : ℕ} {I : PrecoloringInstance} {W rem : List ℕ}
    {P : List (ℕ × ℕ)} {C : List ℕ}
    (hvalid : ValidElimTable d I.graph rem P)
    (hC_nodup : C.Nodup)
    (hC_gt : d + W.length < C.length)
    (_hW_V : ∀ w ∈ W, w ∈ I.graph.vertices)
    (hrem_sub : ∀ v ∈ rem, v ∈ I.graph.vertices ∧ v ∉ W)
    {S : List ℕ} (hS_sub : ∀ v ∈ S, v ∈ rem)
    (hS_up : ∀ v ∈ S, (ElimForestData.mk P d).parentOf v ∈ S) :
    let S' := peelUnprecoloredStep I P S
    (∀ v ∈ S', (ElimForestData.mk P d).parentOf v ∈ S') ∧
    (∀ f : ℕ → ℕ,
      (∀ u ∈ W ++ S', f u ∈ C) →
      (∀ p ∈ I.precoloring, p.1 ∈ W ++ S' → f p.1 = p.2) →
      (∀ u ∈ W ++ S', ∀ v ∈ W ++ S', I.graph.toSimpleGraph.Adj u v → f u ≠ f v) →
      ∃ f' : ℕ → ℕ,
        (∀ u ∈ W ++ S, f' u ∈ C) ∧
        (∀ p ∈ I.precoloring, p.1 ∈ W ++ S → f' p.1 = p.2) ∧
        (∀ u ∈ W ++ S, ∀ v ∈ W ++ S, I.graph.toSimpleGraph.Adj u v → f' u ≠ f' v)) := by
  classical
  set F := ElimForestData.mk P d
  set S' := peelUnprecoloredStep I P S
  have hS'_sub : ∀ v ∈ S', v ∈ S := fun v hv => (peelStep_sublist I P S).subset hv
  have hS'_up : ∀ v ∈ S', F.parentOf v ∈ S' := by
    intro v hv
    have hvS : v ∈ S := hS'_sub v hv
    have hpS : F.parentOf v ∈ S := hS_up v hvS
    by_cases hvp : F.parentOf v = v
    · rwa [hvp]
    · simp only [S', peelUnprecoloredStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨hpS, Or.inr ⟨v, hvS, Ne.symm hvp, rfl⟩⟩
  refine ⟨hS'_up, fun f hfC hfPre hfProp => ?_⟩
  -- Every `v ∈ S \ S'` is unprecolored with no strict descendant in `S`, so every neighbor of `v`
  -- in `W ∪ S` lies in `W` or is a strict ancestor of `v` in `P` (hence in `S'`, and there are
  -- `< d` strict ancestors + `≤ |W|` vertices in `W`, total `< d + |W| < |C|`).
  have hno_child : ∀ v ∈ S, v ∉ S' → ∀ w ∈ S, w ≠ v → F.parentOf w ≠ v := by
    intro v hv hnot w hw hne hpw
    apply hnot
    simp only [S', peelUnprecoloredStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hv, Or.inr ⟨w, hw, hne, hpw⟩⟩
  have hno_pre : ∀ v ∈ S, v ∉ S' → ∀ p ∈ I.precoloring, p.1 ≠ v := by
    intro v hv hnot p hp heq
    apply hnot
    simp only [S', peelUnprecoloredStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq]
    exact ⟨hv, Or.inl ⟨p, hp, heq⟩⟩
  have hno_desc : ∀ v ∈ S, v ∉ S' → ∀ w ∈ S, F.IsAncestor v w → w = v := by
    intro v hv hnot w hw ⟨m, hm⟩
    induction m generalizing w with
    | zero => exact hm
    | succ m ihm =>
      by_cases hwu : w = v
      · exact hwu
      · by_cases hpw : F.parentOf w = v
        · exact absurd hpw (hno_child v hv hnot w hw hwu)
        · have hstep : F.parentOf^[m] (F.parentOf w) = v := by
            rwa [← Function.iterate_succ_apply]
          exact absurd (ihm (F.parentOf w) (hS_up w hw) hstep) hpw
  have hanc_in_S' : ∀ v ∈ S, v ∉ S' → ∀ w ∈ S, I.graph.toSimpleGraph.Adj v w →
      w ∈ S' ∧ ∃ m, 1 ≤ m ∧ m < d ∧ F.parentOf^[m] v = w := by
    intro v hv hnot w hw hadj
    have hne : v ≠ w := hadj.ne
    have hanc : F.IsAncestor w v := by
      rcases hvalid.2.2.2.2 v (hS_sub v hv) w (hS_sub w hw) hadj with hvw | hwv
      · exact absurd (hno_desc v hv hnot w hw hvw) hne.symm
      · exact hwv
    obtain ⟨m, hm⟩ := hanc
    obtain ⟨r, hr, hfix⟩ := hvalid.2.2.2.1 v (hS_sub v hv)
    have hfix_ge : ∀ t ≥ r, F.parentOf^[t] v = F.parentOf^[r] v := fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ihk (Nat.le_add_right r k)]
        exact hfix
    let m' := min m r
    have hm'_eq : F.parentOf^[m'] v = w := by
      by_cases hmr : m ≤ r
      · simp [m', Nat.min_eq_left hmr, hm]
      · simp only [m', Nat.min_eq_right (Nat.le_of_not_le hmr)]
        rw [← hfix_ge m (by omega), hm]
    have hm'_pos : 1 ≤ m' := by
      by_contra h0; have hm0 : m' = 0 := by omega
      rw [hm0] at hm'_eq; exact hne hm'_eq
    have hw_S' : w ∈ S' := by
      have hch_ex : ∀ k (x : ℕ), x ∈ S → x ≠ w → F.parentOf^[k] x = w →
          ∃ c ∈ S, c ≠ w ∧ F.parentOf c = w := by
        intro k
        induction k with
        | zero => intro x _ hxw hk; exact absurd hk hxw
        | succ k ihk =>
          intro x hxS hxw hk
          by_cases hpx : F.parentOf x = w
          · exact ⟨x, hxS, hxw, hpx⟩
          · exact ihk (F.parentOf x) (hS_up x hxS) hpx
              (by rwa [Function.iterate_succ_apply] at hk)
      obtain ⟨c, hcS, hcw, hpc⟩ := hch_ex m' v hv hne hm'_eq
      simp only [S', peelUnprecoloredStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨hw, Or.inr ⟨c, hcS, hcw, hpc⟩⟩
    exact ⟨hw_S', m', hm'_pos, by omega, hm'_eq⟩
  -- For each `v ∈ S \ S'`, there exists `c ∈ C` distinct from `f u` for all `u ∈ W` and all
  -- strict ancestors `F.parentOf^[m] v` (`1 ≤ m < d`).
  have hfree : ∀ v ∈ S, v ∉ S' → ∃ c ∈ C,
      (∀ w ∈ W, c ≠ f w) ∧ (∀ m, 1 ≤ m → m < d → c ≠ f (F.parentOf^[m] v)) := by
    intro v _ _
    let forb : Finset ℕ :=
      (W.map f).toFinset ∪ ((List.range d).map fun m => f (F.parentOf^[m] v)).toFinset
    have hcard : forb.card ≤ W.length + d := by
      calc forb.card ≤ (W.map f).toFinset.card +
              ((List.range d).map fun m => f (F.parentOf^[m] v)).toFinset.card :=
            Finset.card_union_le _ _
        _ ≤ (W.map f).length + ((List.range d).map fun m => f (F.parentOf^[m] v)).length :=
            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
        _ = W.length + d := by simp
    have hCcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC_nodup
    have hlt : forb.card < C.toFinset.card := by omega
    obtain ⟨c, hcC, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, List.mem_toFinset.1 hcC, fun w hw heq => hcNot ?_, fun m _ hmd heq => hcNot ?_⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, heq.symm⟩))
    · exact Finset.mem_union_right _
        (List.mem_toFinset.2 (List.mem_map.2 ⟨m, List.mem_range.2 hmd, heq.symm⟩))
  let f' : ℕ → ℕ := fun u =>
    if h : u ∈ S ∧ u ∉ S' then (hfree u h.1 h.2).choose else f u
  have hf'_in : ∀ u ∈ W ++ S', f' u = f u := fun u hu => by
    have hnot : ¬ (u ∈ S ∧ u ∉ S') := by
      rintro ⟨huS, huNot⟩
      rcases List.mem_append.1 hu with huW | huS'
      · exact (hrem_sub u (hS_sub u huS)).2 huW
      · exact huNot huS'
    simp [f', hnot]
  refine ⟨f', ?_, ?_, ?_⟩
  · intro u hu
    by_cases h : u ∈ S ∧ u ∉ S'
    · simp only [f', h]; exact (hfree u h.1 h.2).choose_spec.1
    · have hu' : u ∈ W ++ S' := by
        rcases List.mem_append.1 hu with hW | hS
        · exact List.mem_append_left _ hW
        · exact List.mem_append_right _ (by by_contra hnot; exact h ⟨hS, hnot⟩)
      rw [hf'_in u hu']; exact hfC u hu'
  · intro p hp hpWS
    have hnot : ¬ (p.1 ∈ S ∧ p.1 ∉ S') := fun ⟨h1, h2⟩ => hno_pre p.1 h1 h2 p hp rfl
    have hp' : p.1 ∈ W ++ S' := by
      rcases List.mem_append.1 hpWS with hW | hS
      · exact List.mem_append_left _ hW
      · exact List.mem_append_right _ (by by_contra h2; exact hnot ⟨hS, h2⟩)
    rw [hf'_in p.1 hp']; exact hfPre p hp hp'
  · intro u hu v hv hadj
    by_cases hu' : u ∈ S ∧ u ∉ S'
    · by_cases hv' : v ∈ S ∧ v ∉ S'
      · -- Two peeled leaves in `S \ S'` cannot be adjacent!
        have := (hanc_in_S' u hu'.1 hu'.2 v hv'.1 hadj).1
        exact absurd this hv'.2
      · have hvWS' : v ∈ W ++ S' := by
          rcases List.mem_append.1 hv with hW | hS
          · exact List.mem_append_left _ hW
          · exact List.mem_append_right _ (by by_contra h2; exact hv' ⟨hS, h2⟩)
        rw [hf'_in v hvWS']
        simp only [f', hu']
        rcases List.mem_append.1 hv with hvW | hvS
        · exact (hfree u hu'.1 hu'.2).choose_spec.2.1 v hvW
        · obtain ⟨_, m, hm1, hmd, rfl⟩ := hanc_in_S' u hu'.1 hu'.2 v hvS hadj
          exact (hfree u hu'.1 hu'.2).choose_spec.2.2 m hm1 hmd
    · have huWS' : u ∈ W ++ S' := by
        rcases List.mem_append.1 hu with hW | hS
        · exact List.mem_append_left _ hW
        · exact List.mem_append_right _ (by by_contra h2; exact hu' ⟨hS, h2⟩)
      by_cases hv' : v ∈ S ∧ v ∉ S'
      · rw [hf'_in u huWS']
        simp only [f', hv']
        rcases List.mem_append.1 hu with huW | huS
        · exact ((hfree v hv'.1 hv'.2).choose_spec.2.1 u huW).symm
        · obtain ⟨_, m, hm1, hmd, rfl⟩ := hanc_in_S' v hv'.1 hv'.2 u huS hadj.symm
          exact ((hfree v hv'.1 hv'.2).choose_spec.2.2 m hm1 hmd).symm
      · have hvWS' : v ∈ W ++ S' := by
          rcases List.mem_append.1 hv with hW | hS
          · exact List.mem_append_left _ hW
          · exact List.mem_append_right _ (by by_contra h2; exact hv' ⟨hS, h2⟩)
        rw [hf'_in u huWS', hf'_in v hvWS']
        exact hfProp u huWS' v hvWS' hadj

theorem precolPeelToListCol_mem_iff {d : ℕ} {I : PrecoloringInstance} {W rem : List ℕ}
    {P : List (ℕ × ℕ)} {C : List ℕ}
    (hvalid : ValidElimTable d I.graph rem P)
    (hC_nodup : C.Nodup)
    (hC_eq : ∀ c, c ∈ C ↔ c ∈ I.colors)
    (hC_gt : d + W.length < C.length)
    (hW_V : ∀ w ∈ W, w ∈ I.graph.vertices)
    (hrem_iff : ∀ v, v ∈ rem ↔ v ∈ I.graph.vertices ∧ v ∉ W) :
    precolPeelToListCol d I W rem P C ∈ ListColoring ↔ I ∈ PrecoloringExtension := by
  classical
  unfold precolPeelToListCol
  by_cases hpre : precolValidB I C = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpre_spec := (precolValidB_eq_true_iff I C).1 hpre
    set rem' := peelUnprecolored d I P rem
    set keepV := (W ++ rem').filter fun v => !I.precoloring.any fun p => p.1 == v
    -- Show `rem' ⊆ rem` and lift `f` on `W ++ rem'` to `W ++ rem = V(G)` by `d`-step induction.
    have hpeel_iter : ∀ k : ℕ,
        let Sk := (peelUnprecoloredStep I P)^[k] rem
        (∀ v ∈ Sk, v ∈ rem) ∧
        (∀ v ∈ Sk, (ElimForestData.mk P d).parentOf v ∈ Sk) ∧
        (∀ f : ℕ → ℕ,
          (∀ u ∈ W ++ Sk, f u ∈ C) →
          (∀ p ∈ I.precoloring, p.1 ∈ W ++ Sk → f p.1 = p.2) →
          (∀ u ∈ W ++ Sk, ∀ v ∈ W ++ Sk, I.graph.toSimpleGraph.Adj u v → f u ≠ f v) →
          ∃ f' : ℕ → ℕ,
            (∀ u ∈ W ++ rem, f' u ∈ C) ∧
            (∀ p ∈ I.precoloring, p.1 ∈ W ++ rem → f' p.1 = p.2) ∧
            (∀ u ∈ W ++ rem, ∀ v ∈ W ++ rem, I.graph.toSimpleGraph.Adj u v → f' u ≠ f' v)) := by
      intro k
      induction k with
      | zero =>
        exact ⟨fun _ h => h, hvalid.2.2.1, fun f h1 h2 h3 => ⟨f, h1, h2, h3⟩⟩
      | succ k ih =>
        obtain ⟨hsub, hup, hlift⟩ := ih
        rw [Function.iterate_succ_apply']
        obtain ⟨hup', hstep⟩ := peelStep_color_extend hvalid hC_nodup hC_gt hW_V
          (fun v hv => (hrem_iff v).1 hv) hsub hup
        exact ⟨fun v hv => hsub v ((peelStep_sublist I P _).subset hv), hup',
          fun f h1 h2 h3 => let ⟨f₁, hf₁1, hf₁2, hf₁3⟩ := hstep f h1 h2 h3; hlift f₁ hf₁1 hf₁2 hf₁3⟩
    have hWS_iff : ∀ u, u ∈ W ++ rem ↔ u ∈ I.graph.vertices := fun u => by
      simp only [List.mem_append, hrem_iff]
      exact ⟨fun h => h.elim (hW_V u) And.left, fun hu => by by_cases h : u ∈ W <;> tauto⟩
    have hrem'_sub : ∀ v ∈ rem', v ∈ rem := (hpeel_iter d).1
    have hkeepV_V : ∀ u ∈ keepV, u ∈ I.graph.vertices := fun u hu => by
      have h1 := (List.mem_filter.1 hu).1
      rcases List.mem_append.1 h1 with hW | hr'
      · exact hW_V u hW
      · exact ((hrem_iff u).1 (hrem'_sub u hr')).1
    constructor
    · rintro ⟨g, hgL, hgP⟩
      -- Extend `g` on `keepV` with `I.precoloring` on `(W ++ rem') \ keepV`, then lift.
      let f : ℕ → ℕ := fun u =>
        if h : ∃ p ∈ I.precoloring, p.1 = u then h.choose.2 else g u
      have hf_pre : ∀ p ∈ I.precoloring, p.1 ∈ I.graph.vertices → f p.1 = p.2 := fun p hp hpV => by
        have hex : ∃ q ∈ I.precoloring, q.1 = p.1 := ⟨p, hp, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        exact hpre_spec.2.1 hex.choose hex.choose_spec.1 p hp
          (hex.choose_spec.2.symm ▸ hpV) hpV hex.choose_spec.2
      have hf_keep : ∀ u ∈ keepV, f u = g u := fun u hu => by
        have hno : ¬ ∃ p ∈ I.precoloring, p.1 = u := by
          have h2 := (List.mem_filter.1 hu).2
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
            beq_iff_eq] at h2
          exact h2
        simp only [f, hno, ↓reduceDIte]
      have hWS'_subV : ∀ u ∈ W ++ rem', u ∈ I.graph.vertices := fun u hu =>
        (hWS_iff u).1 (by
          rcases List.mem_append.1 hu with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (hrem'_sub u h))
      have hf_C : ∀ u ∈ W ++ rem', f u ∈ C := fun u hu => by
        by_cases hex : ∃ p ∈ I.precoloring, p.1 = u
        · obtain ⟨p, hp, rfl⟩ := hex
          rw [hf_pre p hp (hWS'_subV p.1 hu)]; exact hpre_spec.1 p hp (hWS'_subV p.1 hu)
        · have huK : u ∈ keepV := by
            simp only [keepV, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              List.any_eq_true, beq_iff_eq]
            exact ⟨hu, hex⟩
          rw [hf_keep u huK]
          have hmem := hgL u huK
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
          obtain ⟨_, _, c, ⟨hcC, _⟩, _, heq⟩ := hmem
          exact heq ▸ hcC
      have hf_prop : ∀ u ∈ W ++ rem', ∀ v ∈ W ++ rem',
          I.graph.toSimpleGraph.Adj u v → f u ≠ f v := by
        intro u hu v hv hadj
        by_cases huP : ∃ p ∈ I.precoloring, p.1 = u
        · obtain ⟨p, hp, rfl⟩ := huP
          rw [hf_pre p hp (hWS'_subV p.1 hu)]
          by_cases hvP : ∃ q ∈ I.precoloring, q.1 = v
          · obtain ⟨q, hq, rfl⟩ := hvP
            rw [hf_pre q hq (hWS'_subV q.1 hv)]
            exact hpre_spec.2.2 p hp q hq (hWS'_subV p.1 hu) (hWS'_subV q.1 hv) hadj
          · have hvK : v ∈ keepV := by
              simp only [keepV, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                List.any_eq_true, beq_iff_eq]
              exact ⟨hv, hvP⟩
            rw [hf_keep v hvK]
            have hmem := hgL v hvK
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
              Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              isAdjB_eq_true_iff, beq_iff_eq, Prod.mk.injEq] at hmem
            obtain ⟨_, _, c, ⟨_, hnot⟩, h1, h2⟩ := hmem
            intro heq; apply hnot
            exact ⟨p, hp, ⟨hWS'_subV p.1 hu, h1 ▸ hadj.symm⟩, heq.trans h2.symm⟩
        · have huK : u ∈ keepV := by
            simp only [keepV, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              List.any_eq_true, beq_iff_eq]
            exact ⟨hu, huP⟩
          rw [hf_keep u huK]
          by_cases hvP : ∃ q ∈ I.precoloring, q.1 = v
          · obtain ⟨q, hq, rfl⟩ := hvP
            rw [hf_pre q hq (hWS'_subV q.1 hv)]
            have hmem := hgL u huK
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
              Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              isAdjB_eq_true_iff, beq_iff_eq, Prod.mk.injEq] at hmem
            obtain ⟨_, _, c, ⟨_, hnot⟩, h1, h2⟩ := hmem
            intro heq; apply hnot
            exact ⟨q, hq, ⟨hWS'_subV q.1 hv, h1 ▸ hadj⟩, heq.symm.trans h2.symm⟩
          · have hvK : v ∈ keepV := by
              simp only [keepV, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                List.any_eq_true, beq_iff_eq]
              exact ⟨hv, hvP⟩
            rw [hf_keep v hvK]
            refine hgP u huK v hvK ?_
            rw [Graph.toSimpleGraph_adj] at hadj ⊢
            refine ⟨hadj.1, ?_⟩
            rcases hadj.2 with h | h
            · exact Or.inl (List.mem_filter.2 ⟨h, by simp [huK, hvK]⟩)
            · exact Or.inr (List.mem_filter.2 ⟨h, by simp [huK, hvK]⟩)
      obtain ⟨f', hf'C, hf'Pre, hf'Prop⟩ := (hpeel_iter d).2.2 f hf_C
        (fun p hp hpWS' => hf_pre p hp (hWS'_subV p.1 hpWS')) hf_prop
      exact ⟨f', fun u hu => (hC_eq _).1 (hf'C u ((hWS_iff u).2 hu)),
        fun p hp hpV => hf'Pre p hp ((hWS_iff p.1).2 hpV),
        fun u hu v hv => hf'Prop u ((hWS_iff u).2 hu) v ((hWS_iff v).2 hv)⟩
    · rintro ⟨f, hfC, hfPre, hfProp⟩
      refine ⟨f, ?_, ?_⟩
      · intro u huK
        have huV := hkeepV_V u huK
        refine List.mem_flatMap.2 ⟨u, huK, List.mem_map.2 ⟨f u, ?_, rfl⟩⟩
        simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, isAdjB_eq_true_iff, beq_iff_eq]
        refine ⟨(hC_eq _).2 (hfC u huV), ?_⟩
        rintro ⟨p, hp, ⟨hpV, hadj⟩, heq⟩
        exact hfProp u huV p.1 hpV hadj (by rw [hfPre p hp hpV, heq])
      · intro u huK v hvK hadj
        rw [Graph.toSimpleGraph_adj] at hadj
        have hadj' : I.graph.toSimpleGraph.Adj u v := by
          rw [Graph.toSimpleGraph_adj]
          exact ⟨hadj.1, hadj.2.imp (fun h => (List.mem_filter.1 h).1)
            (fun h => (List.mem_filter.1 h).1)⟩
        exact hfProp u (hkeepV_V u huK) v (hkeepV_V v hvK) hadj'
  · have hfalse : precolValidB I C = false := Bool.eq_false_iff.2 hpre
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    refine ⟨fun h => absurd h trivialNoLC_not_mem, fun ⟨f, hfC, hfPre, hfProp⟩ => ?_⟩
    exfalso; apply hpre
    refine (precolValidB_eq_true_iff I C).2 ⟨?_, ?_, ?_⟩
    · intro p hp hpV; rw [← hfPre p hp hpV]; exact (hC_eq _).2 (hfC p.1 hpV)
    · intro p hp q hq hpV hqV heq; rw [← hfPre p hp hpV, ← hfPre q hq hqV, heq]
    · intro p hp q hq hpV hqV hadj; rw [← hfPre p hp hpV, ← hfPre q hq hqV]
      exact hfProp p.1 hpV q.1 hqV hadj

/-- **Depth drop lemma**: after `d` rounds of peeling unprecolored leaves and deleting all
precolored vertices, the remaining vertices of `rem` lie in the top `d - 1` levels of `P`, so the
modulator size of `precolPeelToListCol d I W rem P C` to treedepth `d - 1` is at most `W.length`. -/
theorem precolPeelToListCol_mod_le {d : ℕ} (hd : 2 ≤ d) {I : PrecoloringInstance}
    {W rem : List ℕ} {P : List (ℕ × ℕ)} {C : List ℕ}
    (hvalid : ValidElimTable d I.graph rem P)
    (_hrem_iff : ∀ v, v ∈ rem ↔ v ∈ I.graph.vertices ∧ v ∉ W) :
    graphModToTreedepth (d - 1) (precolPeelToListCol d I W rem P C).graph ≤ W.length := by
  classical
  unfold precolPeelToListCol
  by_cases hpre : precolValidB I C = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set F := ElimForestData.mk P d
    set rem' := peelUnprecolored d I P rem
    set keepV := (W ++ rem').filter fun v => !I.precoloring.any fun p => p.1 == v
    set G' : Cslib.Complexity.Graph :=
      ⟨keepV, I.graph.edges.filter fun e => decide (e.1 ∈ keepV) && decide (e.2 ∈ keepV)⟩
    have hrem'_sub1 : ∀ v ∈ rem', v ∈ peelUnprecoloredStep I P rem := by
      have hsub1 : ∀ k : ℕ, ((peelUnprecoloredStep I P)^[k + 1] rem).Sublist
          (peelUnprecoloredStep I P rem) := fun k => by
        induction k with
        | zero => exact List.Sublist.refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (peelStep_sublist ..).trans ih
      intro v hv
      have hd1 : d = (d - 1) + 1 := by omega
      have hv' : v ∈ (peelUnprecoloredStep I P)^[(d - 1) + 1] rem := hd1 ▸ hv
      exact (hsub1 (d - 1)).subset hv'
    have hrem'_sub : ∀ v ∈ rem', v ∈ rem := fun v hv =>
      (peelStep_sublist I P rem).subset (hrem'_sub1 v hv)
    have htop : ∀ v ∈ rem', (¬ I.precoloring.any fun p => p.1 == v) →
        ∃ m < d - 1, F.parentOf (F.parentOf^[m] v) = F.parentOf^[m] v := by
      intro v hv hnotPre
      have hv1 := hrem'_sub1 v hv
      simp only [peelUnprecoloredStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv1
      have hch : ∃ w ∈ rem, w ≠ v ∧ F.parentOf w = v := by
        rcases hv1.2 with hbad | hok
        · exfalso; apply hnotPre
          simpa [List.any_eq_true, beq_iff_eq] using hbad
        · exact hok
      obtain ⟨w, hw, hwv, hpw⟩ := hch
      obtain ⟨m, hm, hfix⟩ := hvalid.2.2.2.1 w hw
      cases m with
      | zero => exact absurd (hpw.symm.trans hfix).symm hwv
      | succ m' =>
        rw [Function.iterate_succ_apply, hpw] at hfix
        exact ⟨m', by omega, hfix⟩
    -- Top `d - 1` levels `Top := {v ∈ rem | ∃ m < d - 1, F.parentOf^[m+1] v = F.parentOf^[m] v}`
    -- form a depth-`≤ d - 1` elimination forest, and `G' - W'` embeds into `G[Top]`!
    let W' : Set {v : ℕ // v ∈ G'.vertices} := {v | v.1 ∈ W}
    have hW'card : W'.ncard ≤ W.length := by
      have hsub : Subtype.val '' W' ⊆ (W.toFinset : Set ℕ) := by
        rintro _ ⟨v, hv, rfl⟩; exact List.mem_toFinset.2 hv
      calc W'.ncard = (Subtype.val '' W').ncard :=
            (Set.ncard_image_of_injective W' Subtype.val_injective).symm
        _ ≤ (W.toFinset : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = W.toFinset.card := Set.ncard_coe_finset _
        _ ≤ W.length := List.toFinset_card_le _
    rw [graphModToTreedepth_eq]
    refine (modToTreedepthNum_le_iff (d - 1)).2 ⟨W', hW'card, ?_⟩
    let Top : Set {v : ℕ // v ∈ rem} :=
      {v | ∃ m < d - 1, F.parentOf (F.parentOf^[m] v.1) = F.parentOf^[m] v.1}
    have hTop_closed : ∀ v : Top, (⟨F.parentOf v.1.1, hvalid.2.2.1 v.1.1 v.1.2⟩ :
        {x // x ∈ rem}) ∈ Top := by
      rintro ⟨⟨v, hv⟩, m, hm, hfix⟩
      cases m with
      | zero =>
        simp only [Function.iterate_zero_apply] at hfix
        exact ⟨0, by omega, by simp only [Function.iterate_zero_apply, hfix]⟩
      | succ m' =>
        rw [Function.iterate_succ_apply] at hfix
        exact ⟨m', by omega, hfix⟩
    have hTop_iter : ∀ k (y : Top),
        ((fun z : Top => (⟨⟨F.parentOf z.1.1, hvalid.2.2.1 z.1.1 z.1.2⟩,
          hTop_closed z⟩ : Top))^[k] y).1.1 = F.parentOf^[k] y.1.1 := fun k y => by
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change F.parentOf (((fun z : Top => (⟨⟨F.parentOf z.1.1, hvalid.2.2.1 z.1.1 z.1.2⟩,
          hTop_closed z⟩ : Top))^[k] y).1.1) = F.parentOf (F.parentOf^[k] y.1.1)
        exact congrArg F.parentOf ihk
    have hTop_td : HasTreedepthLe (I.graph.toSimpleGraph.induce {v | v ∈ rem} |>.induce Top)
        (d - 1) := by
      refine ⟨{
        parent := fun x => ⟨⟨F.parentOf x.1.1, hvalid.2.2.1 x.1.1 x.1.2⟩, hTop_closed x⟩
        depthBound := d - 1
        reachesRoot := fun x => by
          obtain ⟨m, hm, hfix⟩ := x.2
          refine ⟨m, hm, Subtype.ext (Subtype.ext ?_)⟩
          change F.parentOf (((fun z : Top => (⟨⟨F.parentOf z.1.1, hvalid.2.2.1 z.1.1 z.1.2⟩,
            hTop_closed z⟩ : Top))^[m] x).1.1) = _
          rw [hTop_iter m x]; exact hfix
      }, le_rfl, fun {u v} huv => ?_⟩
      rcases hvalid.2.2.2.2 u.1.1 u.1.2 v.1.1 v.1.2 huv with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨m, Subtype.ext (Subtype.ext (by rw [hTop_iter m v]; exact hm))⟩
      · exact Or.inr ⟨m, Subtype.ext (Subtype.ext (by rw [hTop_iter m u]; exact hm))⟩
    -- Every vertex of `G'.induced.induce W'ᶜ` maps injectively into `Top` preserving adjacency!
    let V' := {v : {x : ℕ // x ∈ G'.vertices} // v ∉ W'}
    have hV'_top : ∀ x : V', x.1.1 ∈ rem ∧
        ∃ m < d - 1, F.parentOf (F.parentOf^[m] x.1.1) = F.parentOf^[m] x.1.1 := by
      intro x
      have hxK : x.1.1 ∈ keepV := x.1.2
      obtain ⟨hxWS', hxNotPre⟩ := List.mem_filter.1 hxK
      have hxRem' : x.1.1 ∈ rem' := by
        rcases List.mem_append.1 hxWS' with hxW | hxR
        · exact absurd hxW x.2
        · exact hxR
      have hnp : ¬ I.precoloring.any fun p => p.1 == x.1.1 := by
        simpa [Bool.not_eq_true', Bool.eq_false_iff] using hxNotPre
      exact ⟨hrem'_sub x.1.1 hxRem', htop x.1.1 hxRem' hnp⟩
    let emb : V' → Top := fun x => ⟨⟨x.1.1, (hV'_top x).1⟩, (hV'_top x).2⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Top => z.1.1) h))
    -- Induce `hTop_td` onto `Set.range emb`, then pull back along `V' ≃ Set.range emb`.
    obtain ⟨RFt, hRFtd, hRFtelim⟩ := hTop_td.induce (Set.range emb)
    let e : V' ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    have hiter : ∀ k (z : V'), (fun w => e.symm (RFt.parent (e w)))^[k] z =
        e.symm (RFt.parent^[k] (e z)) := fun k z => by
      induction k with
      | zero => simp
      | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
          Equiv.apply_symm_apply]
    refine ⟨{
      parent := fun x => e.symm (RFt.parent (e x))
      depthBound := RFt.depthBound
      reachesRoot := fun x => by
        obtain ⟨m, hm, hfix⟩ := RFt.reachesRoot (e x)
        refine ⟨m, hm, ?_⟩
        change e.symm (RFt.parent (e ((fun w => e.symm (RFt.parent (e w)))^[m] x))) =
          (fun w => e.symm (RFt.parent (e w)))^[m] x
        rw [hiter m x, Equiv.apply_symm_apply, hfix]
    }, hRFtd, fun {x y} hxy => ?_⟩
    have hadjI : I.graph.toSimpleGraph.Adj x.1.1 y.1.1 := by
      have h1 : G'.toSimpleGraph.Adj x.1.1 y.1.1 := hxy
      rw [Graph.toSimpleGraph_adj] at h1 ⊢
      exact ⟨h1.1, h1.2.imp (fun h => (List.mem_filter.1 h).1) (fun h => (List.mem_filter.1 h).1)⟩
    rcases hRFtelim (u := e x) (v := e y) hadjI with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, by change (fun w => e.symm (RFt.parent (e w)))^[m] y = x
                          rw [hiter m y, hm, Equiv.symm_apply_apply]⟩
    · exact Or.inr ⟨m, by change (fun w => e.symm (RFt.parent (e w)))^[m] x = y
                          rw [hiter m x, hm, Equiv.symm_apply_apply]⟩
  · have hfalse : precolValidB I C = false := Bool.eq_false_iff.2 hpre
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    rw [trivialNoLC_mod_zero (by omega)]
    exact Nat.zero_le _

end

end Papers.arxiv_2208_12543
