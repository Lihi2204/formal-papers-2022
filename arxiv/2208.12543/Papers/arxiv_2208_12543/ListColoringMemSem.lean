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
public import Papers.arxiv_2208_12543.NormalizedSAT
public import Papers.arxiv_2208_12543.DowneyFellows
public import Papers.arxiv_2208_12543.ListColoringMemCore
public import Papers.arxiv_2208_12543.ModulatorMem
import Papers.arxiv_2208_12543.ModulatorFPT
import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Even-Level `W[2d]`-Membership for List Coloring (Appendix B)

This module completes the semantic equivalence and polynomial-time computability of
`listColToNormEven` and proves the Appendix B membership results of `arXiv:2208.12543`:

* `lem_listcol_vc_membership` (`lem:listcol_vc_membership`): `ListColoring` parameterized by
  vertex cover belongs to `W[2]`.
* `cor_listcol_even_membership_treedepth` and `cor_listcol_even_membership_depthForest`
  (`cor:listcol_even_membership`): for `d ≥ 2`, `ListColoring` parameterized by modulator to
  treedepth `d` (or depth-`d` forest) belongs to `W[2d]`.
* `thm_listcol_even` (`thm:listcol_even`): unified statement for all `d ≥ 1`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

section SemListColMem

private lemma evalNorm_append_true' {t : ℕ} (f g : List (NormFormula t)) (α : ℕ → Bool) :
    evalNorm (t := t + 1) true (f ++ g) α =
      (evalNorm (t := t + 1) true f α && evalNorm (t := t + 1) true g α) := by
  simp [evalNorm_succ]

private lemma parentOf_fixed_iter' {F : ElimForestData} {u : ℕ} (hfix : F.parentOf u = u) :
    ∀ k : ℕ, (F.parentOf)^[k] u = u
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', parentOf_fixed_iter' hfix k, hfix]

private lemma validElimTable_parent_eq' {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u p : ℕ} (hmem : (u, p) ∈ P) :
    (ElimForestData.mk P d).parentOf u = p := by
  have hnd := hval.1
  dsimp only [ElimForestData.parentOf_eq]
  cases hf : P.find? (fun q => q.1 == u) with
  | none =>
    exfalso
    have h := List.find?_eq_none.1 hf (u, p) hmem
    simp at h
  | some q =>
    have hq_mem : q ∈ P := List.mem_of_find?_eq_some hf
    have hq_fst : q.1 = u := beq_iff_eq.1 (List.find?_some (p := fun q : ℕ × ℕ => q.1 == u) hf)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq_mem
    have hij : i = j := by
      have h1 : (P.map Prod.fst)[i]'(by simpa using hi) =
          (P.map Prod.fst)[j]'(by simpa using hj) := by
        simp [hi_eq, hj_eq, hq_fst]
      exact (List.Nodup.getElem_inj_iff hnd).1 h1
    subst hij
    rw [hj_eq.symm.trans hi_eq]

private lemma validElimTable_iter_mem' {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u : ℕ} (hu : u ∈ S) :
    ∀ k : ℕ, ((ElimForestData.mk P d).parentOf)^[k] u ∈ S
  | 0 => hu
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hval.2.2.1 _ (validElimTable_iter_mem' hval hu k)

/-- Pigeonhole on slots: if `slots.Nodup`, every active variable belongs to a slot in `slots`,
every slot has at least one `true` variable, and total `true` count equals `slots.length`, then
every slot has a unique `true` variable. -/
private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

private lemma unique_true_per_slot {α : Type*}
    (slots : List α) (hnd : slots.Nodup) (slotOf : ℕ → α) (M : ℕ)
    (hmem : ∀ m < M, slotOf m ∈ slots) (val : ℕ → Bool)
    (hwt : (List.range M).countP val = slots.length)
    (hf1 : ∀ sl ∈ slots, ∃ m < M, slotOf m = sl ∧ val m = true) :
    ∀ sl ∈ slots, ∃ m < M, slotOf m = sl ∧ val m = true ∧
      ∀ m' < M, slotOf m' = sl → val m' = true → m' = m := by
  classical
  let T : Finset (Fin M) := Finset.univ.filter fun m => val m.1 = true
  have hTcard : T.card = slots.length := by
    have h1 : (List.range M).countP val =
        ((List.finRange M).filter fun m => val m.1).length := by
      rw [List.countP_eq_length_filter]
      have : (List.range M).filter val =
          ((List.finRange M).filter fun m => val m.1).map Fin.val := by
        rw [← map_val_finRange, List.filter_map]; rfl
      rw [this, List.length_map]
    rw [← hwt, h1]
    have h2 : T = ((List.finRange M).filter fun m => val m.1).toFinset := by
      ext m; simp [T]
    rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
  let f : Fin M → α := fun m => slotOf m.1
  have himg_eq : T.image f = slots.toFinset := by
    ext sl
    simp only [Finset.mem_image, List.mem_toFinset, T, Finset.mem_filter, Finset.mem_univ,
      true_and, f]
    constructor
    · rintro ⟨m, _, rfl⟩; exact hmem m.1 m.2
    · intro hsl
      obtain ⟨m, hm, hsm, hvm⟩ := hf1 sl hsl
      exact ⟨⟨m, hm⟩, hvm, hsm⟩
  have hcard_eq : (T.image f).card = T.card := by
    rw [himg_eq, List.toFinset_card_of_nodup hnd, hTcard]
  have hinj : Set.InjOn f T := (Finset.card_image_iff (s := T) (f := f)).1 hcard_eq
  intro sl hsl
  obtain ⟨m, hm, hsm, hvm⟩ := hf1 sl hsl
  refine ⟨m, hm, hsm, hvm, fun m' hm' hsm' hvm' => ?_⟩
  have hmem1 : (⟨m, hm⟩ : Fin M) ∈ T := by simp [T, hvm]
  have hmem2 : (⟨m', hm'⟩ : Fin M) ∈ T := by simp [T, hvm']
  have heq : (⟨m', hm'⟩ : Fin M) = ⟨m, hm⟩ := hinj hmem2 hmem1 (hsm'.trans hsm.symm)
  exact congrArg Fin.val heq

/-- Extract the modulator coloring and verify `F^5` and interval properties from `lcF1 ∧ lcF2`
at weight `slots.length`. -/
private lemma lcBase_to_col (I : ListColoringInstance) (W : List ℕ) (tbl : List (ℕ × ℕ))
    (α : ℕ → Bool)
    (hwt : (List.range (lcVars I W (lcGroups I.graph W tbl)).length).countP α =
      (lcSlots W.length (lcGroups I.graph W tbl)).length)
    (hf1 : evalNorm true
      (lcF1 (lcSlots W.length (lcGroups I.graph W tbl))
        (lcVars I W (lcGroups I.graph W tbl))) α = true)
    (hf2 : evalNorm true
      (lcF2 I.graph W (lcGroups I.graph W tbl)
        (lcVars I W (lcGroups I.graph W tbl))) α = true) :
    ∃ colW : ℕ → ℕ, (∀ i < W.length, (W.getD i 0, colW i) ∈ I.lists) ∧
      (∀ i < W.length, ∀ j < W.length,
        I.graph.toSimpleGraph.Adj (W.getD i 0) (W.getD j 0) → colW i ≠ colW j) ∧
      (∀ i < W.length, ∀ m < (lcVars I W (lcGroups I.graph W tbl)).length,
        ((lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))).1 = (0, i) →
        α m = true →
        ((lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))).2.2 = colW i) ∧
      (∀ v c, evalNorm true (lcF5 I.graph W (lcVars I W (lcGroups I.graph W tbl)) v c) α = true ↔
        ∀ i < W.length, I.graph.toSimpleGraph.Adj v (W.getD i 0) → c ≠ colW i) ∧
      (∀ g < (lcGroups I.graph W tbl).length, let S := (lcGroups I.graph W tbl).getD g []
        ∀ c : ℕ, (∃ m < (lcVars I W (lcGroups I.graph W tbl)).length,
            let e := (lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))
            e.1.1 = 2 ∧ e.1.2 / W.length = g ∧ α m = true ∧
            if e.1.2 % W.length + 1 < S.length then e.2.1 < c ∧ c < e.2.2
            else c < e.2.1 ∨ e.2.2 < c) ↔
          ∀ i ∈ S, c ≠ colW i) := by
  set k := W.length
  set gs := lcGroups I.graph W tbl
  set slots := lcSlots k gs
  set vars := lcVars I W gs
  have hslot_mem : ∀ m < vars.length, (vars.getD m ((0, 0), (0, 0))).1 ∈ slots := by
    intro m hm
    rw [List.getD_eq_getElem _ _ hm]
    exact mem_lcVars_mem_lcSlots I W tbl (List.getElem_mem hm)
  have hf1_ex : ∀ sl ∈ slots, ∃ m < vars.length,
      (vars.getD m ((0, 0), (0, 0))).1 = sl ∧ α m = true := by
    intro sl hsl
    have hcl : evalNorm (t := 1) false
        (((List.range vars.length).filter fun m =>
          (vars.getD m ((0, 0), (0, 0))).1 == sl).map fun m => (m, true)) α = true :=
      (List.all_eq_true.1 hf1) _ (List.mem_map.2 ⟨sl, hsl, rfl⟩)
    simp only [evalNorm_succ, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map,
      List.mem_filter, List.mem_range, beq_iff_eq] at hcl
    obtain ⟨_, ⟨m, ⟨hm, hsm⟩, rfl⟩, hα⟩ := hcl
    exact ⟨m, hm, hsm, hα⟩
  have huniq := unique_true_per_slot slots (nodup_lcSlots I.graph W tbl)
    (fun m => (vars.getD m ((0, 0), (0, 0))).1) vars.length hslot_mem α hwt hf1_ex
  have hf2_no : ∀ m₁ < vars.length, ∀ m₂ < vars.length, α m₁ = true → α m₂ = true →
      lcConflictB I.graph W gs (vars.getD m₁ ((0, 0), (0, 0)))
        (vars.getD m₂ ((0, 0), (0, 0))) = false := by
    rw [evalNorm_succ, lcF2_eq] at hf2
    simp only [↓reduceIte, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range] at hf2
    intro m₁ hm₁ m₂ hm₂ hα₁ hα₂
    by_contra hne
    have hconf : lcConflictB I.graph W gs (vars.getD m₁ ((0, 0), (0, 0)))
        (vars.getD m₂ ((0, 0), (0, 0))) = true := by
      cases h : lcConflictB I.graph W gs (vars.getD m₁ ((0, 0), (0, 0)))
          (vars.getD m₂ ((0, 0), (0, 0))) with
      | true => rfl
      | false => exact (hne h).elim
    have hcl := hf2 [(m₁, false), (m₂, false)] ⟨m₁, hm₁, m₂, ⟨hm₂, hconf⟩, rfl⟩
    simp [evalNorm_succ, evalNorm_zero, hα₁, hα₂] at hcl
  have hslot0_mem : ∀ i < k, (0, i) ∈ slots := fun i hi => by
    simp only [slots, lcSlots_eq, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
  have hslot1_mem : ∀ g < gs.length, ∀ t < (gs.getD g []).length, (1, g * k + t) ∈ slots :=
    fun g hg t ht => by
      simp only [slots, lcSlots_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨g, hg, t, ht, rfl⟩)
  have hslot2_mem : ∀ g < gs.length, ∀ t < (gs.getD g []).length, (2, g * k + t) ∈ slots :=
    fun g hg t ht => by
      simp only [slots, lcSlots_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨g, hg, t, ht, rfl⟩
  classical
  let m0 : ∀ i, i < k → ℕ := fun i hi => Classical.choose (huniq (0, i) (hslot0_mem i hi))
  have hm0_spec : ∀ i (hi : i < k), m0 i hi < vars.length ∧
      (vars.getD (m0 i hi) ((0, 0), (0, 0))).1 = (0, i) ∧
      α (m0 i hi) = true ∧
      ∀ m' < vars.length, (vars.getD m' ((0, 0), (0, 0))).1 = (0, i) → α m' = true →
        m' = m0 i hi := fun i hi => Classical.choose_spec (huniq (0, i) (hslot0_mem i hi))
  let colW : ℕ → ℕ := fun i =>
    if hi : i < k then (vars.getD (m0 i hi) ((0, 0), (0, 0))).2.2 else 0
  have hvars0_mem : ∀ m < vars.length, (vars.getD m ((0, 0), (0, 0))).1.1 = 0 →
      (vars.getD m ((0, 0), (0, 0))).1.2 < k ∧
      (W.getD (vars.getD m ((0, 0), (0, 0))).1.2 0,
        (vars.getD m ((0, 0), (0, 0))).2.2) ∈ I.lists := by
    intro m hm htag
    have hmem : vars[m] ∈ lcVars I W gs := List.getElem_mem hm
    rw [List.getD_eq_getElem _ _ hm] at htag ⊢
    simp only [lcVars_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range] at hmem
    rcases hmem with (⟨i, hi, c, ⟨⟨u, c'⟩, ⟨hl, hu⟩, rfl⟩, heq⟩ |
        ⟨_, _, _, _, _, _, _, _, heq⟩) | ⟨_, _, _, _, _, _, _, _, heq⟩
    · rw [← heq]
      have hu' : u = W.getD i 0 := beq_iff_eq.1 hu
      exact ⟨hi, hu' ▸ hl⟩
    · rw [← heq] at htag; simp at htag
    · rw [← heq] at htag; simp at htag
  have hvars1_mem : ∀ m < vars.length, (vars.getD m ((0, 0), (0, 0))).1.1 = 1 →
      let e := vars.getD m ((0, 0), (0, 0))
      let g := e.1.2 / k
      let t := e.1.2 % k
      g < gs.length ∧ t < (gs.getD g []).length ∧ e.2.1 < (gs.getD g []).length := by
    intro m hm htag
    have hmem : vars[m] ∈ lcVars I W gs := List.getElem_mem hm
    rw [List.getD_eq_getElem _ _ hm] at htag ⊢
    simp only [lcVars_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range] at hmem
    rcases hmem with (⟨_, _, _, _, heq⟩ | ⟨g, hg, t, ht, q, hq, c, _, heq⟩) |
        ⟨_, _, _, _, _, _, _, _, heq⟩
    · rw [← heq] at htag; simp at htag
    · rw [← heq]
      have ht_k : t < k := lt_of_lt_of_le ht
        (by rw [List.getD_eq_getElem _ _ hg]; exact (length_mem_lcGroups_le I.graph W tbl
          (List.getElem_mem hg)).2)
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
      have hmod : (g * k + t) % k = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
      simp only [hdiv, hmod, k]
      exact ⟨hg, ht, hq⟩
    · rw [← heq] at htag; simp at htag
  have hvars2_mem : ∀ m < vars.length, (vars.getD m ((0, 0), (0, 0))).1.1 = 2 →
      let e := vars.getD m ((0, 0), (0, 0))
      let g := e.1.2 / k
      let t := e.1.2 % k
      g < gs.length ∧ t < (gs.getD g []).length := by
    intro m hm htag
    have hmem : vars[m] ∈ lcVars I W gs := List.getElem_mem hm
    rw [List.getD_eq_getElem _ _ hm] at htag ⊢
    simp only [lcVars_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range] at hmem
    rcases hmem with (⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩) |
        ⟨g, hg, t, ht, a, _, b, _, heq⟩
    · rw [← heq] at htag; simp at htag
    · rw [← heq] at htag; simp at htag
    · rw [← heq]
      have ht_k : t < k := lt_of_lt_of_le ht
        (by rw [List.getD_eq_getElem _ _ hg]; exact (length_mem_lcGroups_le I.graph W tbl
          (List.getElem_mem hg)).2)
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
      have hmod : (g * k + t) % k = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
      simp only [hdiv, hmod, k]
      exact ⟨hg, ht⟩
  refine ⟨colW, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `(W.getD i 0, colW i) ∈ I.lists`
    intro i hi
    have hs := hm0_spec i hi
    have hv := (hvars0_mem (m0 i hi) hs.1 (congrArg Prod.fst hs.2.1)).2
    have hi_eq : (vars.getD (m0 i hi) ((0, 0), (0, 0))).1.2 = i := congrArg Prod.snd hs.2.1
    simp only [colW, hi, ↓reduceDIte]
    rwa [hi_eq] at hv
  · -- (2) Proper coloring on `W`
    intro i hi j hj hadj heq
    have hsi := hm0_spec i hi
    have hsj := hm0_spec j hj
    have hno := hf2_no (m0 i hi) hsi.1 (m0 j hj) hsj.1 hsi.2.2.1 hsj.2.2.1
    simp only [colW, hi, hj, ↓reduceDIte] at heq
    simp only [lcConflictB_eq, hsi.2.1, hsj.2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Bool.eq_false_iff, ne_eq] at hno
    exact hno (Bool.and_eq_true_iff.2 ⟨(isAdjB_eq_true_iff _ _ _).2 hadj, beq_iff_eq.2 heq⟩)
  · -- (3) Unique color recovery for slot `(0, i)`
    intro i hi m hm hslot hα
    have hmeq : m = m0 i hi := (hm0_spec i hi).2.2.2 m hm hslot hα
    simp only [colW, hi, ↓reduceDIte, hmeq]
  · -- (4) `evalNorm_lcF5_iff` equivalence
    intro v c
    rw [evalNorm_lcF5_iff]
    constructor
    · intro hall i hi hadj heq
      have hsi := hm0_spec i hi
      simp only [colW, hi, ↓reduceDIte] at heq
      have hfalse := hall (m0 i hi) hsi.1 (congrArg Prod.fst hsi.2.1)
        (by rw [congrArg Prod.snd hsi.2.1]; exact hadj) heq.symm
      exact Bool.noConfusion (hsi.2.2.1.symm.trans hfalse)
    · intro hne m hm
      dsimp only
      intro htag hadj hcol
      have hlt : (vars.getD m ((0, 0), (0, 0))).1.2 < k := (hvars0_mem m hm htag).1
      set i := (vars.getD m ((0, 0), (0, 0))).1.2
      cases hαm : α m with
      | false => rfl
      | true =>
        exfalso
        have hpair : (vars.getD m ((0, 0), (0, 0))).1 = (0, i) := Prod.ext htag rfl
        have hmeq : m = m0 i hlt := (hm0_spec i hlt).2.2.2 m hm hpair hαm
        have hce : c = colW i := by
          simp only [colW, hlt, ↓reduceDIte, ← hmeq]
          exact hcol.symm
        exact hne i hlt hadj hce
  · -- (5) Interval characterization for every group `g < gs.length`
    intro g hg
    dsimp only
    intro c
    set S := gs.getD g []
    have hS_len := length_mem_lcGroups_le I.graph W tbl (S := S)
      (by simp only [S]; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg)
    have hr_pos : 1 ≤ S.length := hS_len.1
    have hr_le : S.length ≤ k := hS_len.2
    have hk_pos : 0 < k := by omega
    have hS_lt : ∀ i ∈ S, i < k := by
      intro i hi
      have hS_mem : S ∈ lcGroups I.graph W tbl := by
        simp only [S]; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
      simp only [lcGroups_eq, List.mem_dedup, List.mem_filter, List.mem_map] at hS_mem
      obtain ⟨⟨u, _, hSu⟩, _⟩ := hS_mem
      rw [← hSu] at hi
      simp only [lcNbhdIdx_eq, List.mem_filter, List.mem_range] at hi
      exact hi.1
    let m1 : ∀ t, t < S.length → ℕ :=
      fun t ht => Classical.choose (huniq (1, g * k + t) (hslot1_mem g hg t ht))
    have hm1_spec : ∀ t (ht : t < S.length), m1 t ht < vars.length ∧
        (vars.getD (m1 t ht) ((0, 0), (0, 0))).1 = (1, g * k + t) ∧
        α (m1 t ht) = true := fun t ht => by
      have h := Classical.choose_spec (huniq (1, g * k + t) (hslot1_mem g hg t ht))
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    let q_seq : ℕ → ℕ := fun t =>
      if ht : t < S.length then (vars.getD (m1 t ht) ((0, 0), (0, 0))).2.1 else 0
    let c_seq : ℕ → ℕ := fun t =>
      if ht : t < S.length then (vars.getD (m1 t ht) ((0, 0), (0, 0))).2.2 else 0
    have hq_lt : ∀ t < S.length, q_seq t < S.length := fun t ht => by
      simp only [q_seq, ht, ↓reduceDIte]
      have hs := hm1_spec t ht
      have hv := hvars1_mem (m1 t ht) hs.1 (congrArg Prod.fst hs.2.1)
      have hslot_eq : (vars.getD (m1 t ht) ((0, 0), (0, 0))).1.2 = g * k + t :=
        congrArg Prod.snd hs.2.1
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      dsimp only at hv
      rw [hslot_eq, hdiv] at hv
      exact hv.2.2
    have hc_eq_colW : ∀ t < S.length, c_seq t = colW (S.getD (q_seq t) 0) := by
      intro t ht
      have hqt : q_seq t < S.length := hq_lt t ht
      have hi_mem : S.getD (q_seq t) 0 ∈ S := by
        rw [List.getD_eq_getElem _ _ hqt]; exact List.getElem_mem hqt
      set i := S.getD (q_seq t) 0
      have hi : i < k := hS_lt i hi_mem
      have hs0 := hm0_spec i hi
      have hs1 := hm1_spec t ht
      have hno := hf2_no (m0 i hi) hs0.1 (m1 t ht) hs1.1 hs0.2.2.1 hs1.2.2
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hq_eq : (vars.getD (m1 t ht) ((0, 0), (0, 0))).2.1 = q_seq t := by simp [q_seq, ht]
      dsimp only [lcConflictB_eq] at hno
      rw [hs0.2.1, hs1.2.1] at hno
      dsimp only at hno
      change (if (0 == 0 && 1 == 0) = true then _
        else if (0 == 0 && 1 == 1) = true then
          ((gs.getD ((g * k + t) / k) []).getD
            (vars.getD (m1 t ht) ((0, 0), (0, 0))).2.1 0 == i) &&
          ((vars.getD (m0 i hi) ((0, 0), (0, 0))).2.2 !=
            (vars.getD (m1 t ht) ((0, 0), (0, 0))).2.2)
        else _) = false at hno
      rw [hdiv, hq_eq] at hno
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff, ne_eq] at hno
      simp only [c_seq, colW, ht, hi, ↓reduceDIte]
      by_contra hne
      exact hno (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, bne_iff_ne.2 (Ne.symm hne)⟩)
    have h11 : ∀ t₁ t₂, t₁ < t₂ → t₂ < S.length →
        q_seq t₁ ≠ q_seq t₂ ∧ c_seq t₁ ≤ c_seq t₂ := by
      intro t₁ t₂ hlt ht₂
      have ht₁ : t₁ < S.length := lt_trans hlt ht₂
      have hs1 := hm1_spec t₁ ht₁
      have hs2 := hm1_spec t₂ ht₂
      have hno := hf2_no (m1 t₁ ht₁) hs1.1 (m1 t₂ ht₂) hs2.1 hs1.2.2 hs2.2.2
      have hdiv1 : (g * k + t₁) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : (g * k + t₂) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod1 : (g * k + t₁) % k = t₁ := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (g * k + t₂) % k = t₂ := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [lcConflictB_eq] at hno
      rw [hs1.2.1, hs2.2.1] at hno
      dsimp only at hno
      change (if (1 == 0 && 1 == 0) = true then _
        else if (1 == 0 && 1 == 1) = true then _
        else if (1 == 1 && 1 == 1) = true then
          ((g * k + t₁) / k == (g * k + t₂) / k) &&
          decide ((g * k + t₁) % k < (g * k + t₂) % k) &&
          (((vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.1 ==
              (vars.getD (m1 t₂ ht₂) ((0, 0), (0, 0))).2.1) ||
            decide ((vars.getD (m1 t₂ ht₂) ((0, 0), (0, 0))).2.2 <
              (vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.2))
        else _) = false at hno
      rw [hdiv1, hdiv2, hmod1, hmod2] at hno
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true hlt, Bool.eq_false_iff, ne_eq] at hno
      simp only [q_seq, c_seq, ht₁, ht₂, ↓reduceDIte]
      constructor
      · intro heq
        exact hno (Bool.or_eq_true_iff.2 (Or.inl (beq_iff_eq.2 heq)))
      · apply Nat.le_of_not_lt
        intro hlt'
        exact hno (Bool.or_eq_true_iff.2 (Or.inr (decide_eq_true hlt')))
    have hq_surj : ∀ q < S.length, ∃ t < S.length, q_seq t = q := by
      let fq : Fin S.length → Fin S.length := fun t => ⟨q_seq t.1, hq_lt t.1 t.2⟩
      have hinj : Function.Injective fq := by
        intro a b hab
        have hval : q_seq a.1 = q_seq b.1 := congrArg Fin.val hab
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (h11 a.1 b.1 h b.2).1 hval
        · exact (h11 b.1 a.1 h a.2).1 hval.symm
      intro q hq
      obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨q, hq⟩
      exact ⟨t.1, t.2, congrArg Fin.val ht⟩
    have h12 : ∀ m < vars.length, let e := vars.getD m ((0, 0), (0, 0))
        e.1.1 = 2 → e.1.2 / k = g → α m = true →
        let t := e.1.2 % k
        t < S.length ∧
        if t + 1 < S.length then e.2.1 = c_seq t ∧ e.2.2 = c_seq (t + 1)
        else e.2.1 = c_seq 0 ∧ e.2.2 = c_seq (S.length - 1) := by
      intro m hm
      dsimp only
      intro htag hdiv hα
      have hv := hvars2_mem m hm htag
      dsimp only at hv
      rw [hdiv] at hv
      set t := (vars.getD m ((0, 0), (0, 0))).1.2 % k
      have ht : t < S.length := hv.2
      refine ⟨ht, ?_⟩
      split_ifs with hlt
      · have hcheck : ∀ (t₁ : ℕ) (ht₁ : t₁ < S.length),
            (t₁ = t → (vars.getD m ((0, 0), (0, 0))).2.1 = c_seq t₁) ∧
            (t₁ = t + 1 → (vars.getD m ((0, 0), (0, 0))).2.2 = c_seq t₁) := by
          intro t₁ ht₁
          have hs1 := hm1_spec t₁ ht₁
          have hno := hf2_no (m1 t₁ ht₁) hs1.1 m hm hs1.2.2 hα
          have hdiv1 : (g * k + t₁) / k = g := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod1 : (g * k + t₁) % k = t₁ := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          dsimp only [lcConflictB_eq] at hno
          rw [hs1.2.1, htag, hdiv1, hdiv, hmod1] at hno
          change (if (1 == 0 && 2 == 0) = true then _
            else if (1 == 0 && 2 == 1) = true then _
            else if (1 == 1 && 2 == 1) = true then _
            else if (1 == 1 && 2 == 2) = true then
              (g == g) && if t + 1 < S.length then
                ((t₁ == t) && ((vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.2 !=
                  (vars.getD m ((0, 0), (0, 0))).2.1)) ||
                ((t₁ == t + 1) && ((vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.2 !=
                  (vars.getD m ((0, 0), (0, 0))).2.2))
              else _
            else false) = false at hno
          simp only [Nat.reduceBEq, beq_self_eq_true, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, hlt, Bool.eq_false_iff, ne_eq] at hno
          simp only [c_seq, ht₁, ↓reduceDIte]
          constructor
          · intro h1; by_contra hne
            exact hno (Bool.or_eq_true_iff.2 (Or.inl (Bool.and_eq_true_iff.2
              ⟨beq_iff_eq.2 h1, bne_iff_ne.2 (Ne.symm hne)⟩)))
          · intro h2; by_contra hne
            exact hno (Bool.or_eq_true_iff.2 (Or.inr (Bool.and_eq_true_iff.2
              ⟨beq_iff_eq.2 h2, bne_iff_ne.2 (Ne.symm hne)⟩)))
        exact ⟨(hcheck t ht).1 rfl, (hcheck (t + 1) hlt).2 rfl⟩
      · have hcheck : ∀ (t₁ : ℕ) (ht₁ : t₁ < S.length),
            (t₁ = 0 → (vars.getD m ((0, 0), (0, 0))).2.1 = c_seq t₁) ∧
            (t₁ + 1 = S.length → (vars.getD m ((0, 0), (0, 0))).2.2 = c_seq t₁) := by
          intro t₁ ht₁
          have hs1 := hm1_spec t₁ ht₁
          have hno := hf2_no (m1 t₁ ht₁) hs1.1 m hm hs1.2.2 hα
          have hdiv1 : (g * k + t₁) / k = g := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod1 : (g * k + t₁) % k = t₁ := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          dsimp only [lcConflictB_eq] at hno
          rw [hs1.2.1, htag, hdiv1, hdiv, hmod1] at hno
          change (if (1 == 0 && 2 == 0) = true then _
            else if (1 == 0 && 2 == 1) = true then _
            else if (1 == 1 && 2 == 1) = true then _
            else if (1 == 1 && 2 == 2) = true then
              (g == g) && if t + 1 < S.length then _
              else
                ((t₁ == 0) && ((vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.2 !=
                  (vars.getD m ((0, 0), (0, 0))).2.1)) ||
                ((t₁ + 1 == S.length) && ((vars.getD (m1 t₁ ht₁) ((0, 0), (0, 0))).2.2 !=
                  (vars.getD m ((0, 0), (0, 0))).2.2))
            else false) = false at hno
          simp only [Nat.reduceBEq, beq_self_eq_true, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, hlt, Bool.eq_false_iff, ne_eq] at hno
          simp only [c_seq, ht₁, ↓reduceDIte]
          constructor
          · intro h1; by_contra hne
            exact hno (Bool.or_eq_true_iff.2 (Or.inl (Bool.and_eq_true_iff.2
              ⟨beq_iff_eq.2 h1, bne_iff_ne.2 (Ne.symm hne)⟩)))
          · intro h2; by_contra hne
            exact hno (Bool.or_eq_true_iff.2 (Or.inr (Bool.and_eq_true_iff.2
              ⟨beq_iff_eq.2 h2, bne_iff_ne.2 (Ne.symm hne)⟩)))
        exact ⟨(hcheck 0 (by omega)).1 rfl, (hcheck (S.length - 1) (by omega)).2 (by omega)⟩
    have hc_iff_S : (∀ t < S.length, c ≠ c_seq t) ↔ ∀ i ∈ S, c ≠ colW i := by
      constructor
      · intro hne i hi
        obtain ⟨q, hq, hget⟩ := List.getElem_of_mem hi
        obtain ⟨t, ht, hqt⟩ := hq_surj q hq
        have hcol := hc_eq_colW t ht
        rw [hqt, List.getD_eq_getElem _ _ hq, hget] at hcol
        rw [← hcol]; exact hne t ht
      · intro hne t ht
        rw [hc_eq_colW t ht]
        have hqt := hq_lt t ht
        exact hne _ (by rw [List.getD_eq_getElem _ _ hqt]; exact List.getElem_mem hqt)
    rw [← hc_iff_S, sorted_intervals_iff hr_pos c_seq (fun t₁ t₂ h1 h2 => (h11 t₁ t₂ h1 h2).2) c]
    constructor
    · rintro ⟨m, hm, htag, hdiv, hα, hiv⟩
      obtain ⟨ht, hend⟩ := h12 m hm htag hdiv hα
      refine ⟨(vars.getD m ((0, 0), (0, 0))).1.2 % k, ht, ?_⟩
      split_ifs at hend hiv ⊢
      · rwa [← hend.1, ← hend.2]
      · rwa [← hend.1, ← hend.2]
    · rintro ⟨t, ht, hiv⟩
      obtain ⟨m, hm, hslot, hα, _⟩ := huniq (2, g * k + t) (hslot2_mem g hg t ht)
      have htag : (vars.getD m ((0, 0), (0, 0))).1.1 = 2 := congrArg Prod.fst hslot
      have hdiv : (vars.getD m ((0, 0), (0, 0))).1.2 / k = g := by
        rw [congrArg Prod.snd hslot, Nat.mul_comm, Nat.mul_add_div hk_pos,
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (vars.getD m ((0, 0), (0, 0))).1.2 % k = t := by
        rw [congrArg Prod.snd hslot, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨_, hend⟩ := h12 m hm htag hdiv hα
      refine ⟨m, hm, htag, hdiv, hα, ?_⟩
      rw [hmod] at hend ⊢
      split_ifs at hend hiv ⊢
      · rwa [hend.1, hend.2]
      · rwa [hend.1, hend.2]

/-- Construct the weight-`slots.length` truth assignment `α` satisfying `lcF1`, `lcF2`, `lcF5`,
and the interval property from a proper list coloring `η` of `I`. -/
private lemma col_to_lcBase (I : ListColoringInstance) (W : List ℕ) (tbl : List (ℕ × ℕ))
    (hW_sub : ∀ v ∈ W, v ∈ I.graph.vertices)
    (η : ℕ → ℕ) (hη : I.IsListColoring η) :
    ∃ α : ℕ → Bool, (∀ m, (lcVars I W (lcGroups I.graph W tbl)).length ≤ m → α m = false) ∧
      (List.range (lcVars I W (lcGroups I.graph W tbl)).length).countP α =
        (lcSlots W.length (lcGroups I.graph W tbl)).length ∧
      evalNorm true (lcF1 (lcSlots W.length (lcGroups I.graph W tbl))
        (lcVars I W (lcGroups I.graph W tbl))) α = true ∧
      evalNorm true (lcF2 I.graph W (lcGroups I.graph W tbl)
        (lcVars I W (lcGroups I.graph W tbl))) α = true ∧
      (∀ v c, evalNorm true (lcF5 I.graph W (lcVars I W (lcGroups I.graph W tbl)) v c) α = true ↔
        ∀ i < W.length, I.graph.toSimpleGraph.Adj v (W.getD i 0) → c ≠ η (W.getD i 0)) ∧
      (∀ g < (lcGroups I.graph W tbl).length, let S := (lcGroups I.graph W tbl).getD g []
        ∀ c : ℕ, (∃ m < (lcVars I W (lcGroups I.graph W tbl)).length,
            let e := (lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))
            e.1.1 = 2 ∧ e.1.2 / W.length = g ∧ α m = true ∧
            if e.1.2 % W.length + 1 < S.length then e.2.1 < c ∧ c < e.2.2
            else c < e.2.1 ∨ e.2.2 < c) ↔
          ∀ i ∈ S, c ≠ η (W.getD i 0)) := by
  set k := W.length
  set gs := lcGroups I.graph W tbl
  set slots := lcSlots k gs
  set vars := lcVars I W gs
  have hcol_in_lists : ∀ i < k, (W.getD i 0, η (W.getD i 0)) ∈ I.lists := fun i hi => by
    have hmem : W.getD i 0 ∈ W := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact hη.1 _ (hW_sub _ hmem)
  have hcol_in_lcColors : ∀ i < k, η (W.getD i 0) ∈ lcColors I := fun i hi => by
    simp only [lcColors_eq, List.mem_dedup, List.mem_map]
    exact ⟨(W.getD i 0, η (W.getD i 0)), hcol_in_lists i hi, rfl⟩
  have hS_lt : ∀ g < gs.length, ∀ i ∈ gs.getD g [], i < k := by
    intro g hg i hi
    have hS_mem : gs.getD g [] ∈ lcGroups I.graph W tbl := by
      rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
    simp only [lcGroups_eq, List.mem_dedup, List.mem_filter, List.mem_map] at hS_mem
    obtain ⟨⟨u, _, hSu⟩, _⟩ := hS_mem
    rw [← hSu] at hi
    simp only [lcNbhdIdx_eq, List.mem_filter, List.mem_range] at hi
    exact hi.1
  have hperm_ex : ∀ g : ℕ, ∃ π : ℕ → ℕ, (∀ t < (gs.getD g []).length, π t < (gs.getD g []).length) ∧
      (∀ t₁ < (gs.getD g []).length, ∀ t₂ < (gs.getD g []).length, π t₁ = π t₂ → t₁ = t₂) ∧
      (∀ q < (gs.getD g []).length, ∃ t < (gs.getD g []).length, π t = q) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < (gs.getD g []).length →
        η (W.getD ((gs.getD g []).getD (π t₁) 0) 0) ≤
        η (W.getD ((gs.getD g []).getD (π t₂) 0) 0)) := fun g =>
    exists_sorted_perm (gs.getD g []).length (fun q => η (W.getD ((gs.getD g []).getD q 0) 0))
  classical
  choose π hπ_lt hπ_inj hπ_surj hπ_mono using hperm_ex
  let cSeq : ℕ → ℕ → ℕ := fun g t => η (W.getD ((gs.getD g []).getD (π g t) 0) 0)
  let valFor : ℕ × ℕ → ℕ × ℕ := fun sl =>
    if sl.1 = 0 then (0, η (W.getD sl.2 0))
    else if sl.1 = 1 then
      let g := sl.2 / k; let t := sl.2 % k
      (π g t, cSeq g t)
    else
      let g := sl.2 / k; let t := sl.2 % k
      let r := (gs.getD g []).length
      if t + 1 < r then (cSeq g t, cSeq g (t + 1)) else (cSeq g 0, cSeq g (r - 1))
  have hdes_mem : ∀ sl ∈ slots, (sl, valFor sl) ∈ vars := by
    intro sl hsl
    simp only [slots, lcSlots_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hsl
    simp only [vars, lcVars_eq, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range]
    rcases hsl with (⟨i, hi, rfl⟩ | ⟨g, hg, t, ht, rfl⟩) | ⟨g, hg, t, ht, rfl⟩
    · refine Or.inl (Or.inl ⟨i, hi, η (W.getD i 0), ⟨(W.getD i 0, η (W.getD i 0)),
        ⟨hcol_in_lists i hi, beq_self_eq_true _⟩, rfl⟩, ?_⟩)
      simp [valFor]
    · have ht_k : t < k := lt_of_lt_of_le ht
        (by rw [List.getD_eq_getElem _ _ hg]; exact (length_mem_lcGroups_le I.graph W tbl
          (List.getElem_mem hg)).2)
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
      have hmod : (g * k + t) % k = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
      have hpt : π g t < (gs.getD g []).length := hπ_lt g t ht
      have hi_lt : (gs.getD g []).getD (π g t) 0 < k :=
        hS_lt g hg _ (by rw [List.getD_eq_getElem _ _ hpt]; exact List.getElem_mem hpt)
      refine Or.inl (Or.inr ⟨g, hg, t, ht, π g t, hpt, cSeq g t, hcol_in_lcColors _ hi_lt, ?_⟩)
      change ((1, g * k + t), (π g t, cSeq g t)) = ((1, g * k + t), valFor (1, g * k + t))
      simp [valFor, hdiv, hmod]
    · have hlen_g := length_mem_lcGroups_le I.graph W tbl (S := gs.getD g [])
        (by rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg)
      have ht_k : t < k := lt_of_lt_of_le ht hlen_g.2
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
      have hdiv : (g * k + t) / k = g := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
      have hmod : (g * k + t) % k = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
      have hc_mem : ∀ u < (gs.getD g []).length, cSeq g u ∈ lcColors I := fun u hu => by
        have hpu := hπ_lt g u hu
        exact hcol_in_lcColors _ (hS_lt g hg _
          (by rw [List.getD_eq_getElem _ _ hpu]; exact List.getElem_mem hpu))
      have hr : 1 ≤ (gs.getD g []).length := hlen_g.1
      by_cases hlt : t + 1 < (gs.getD g []).length
      · refine Or.inr ⟨g, hg, t, ht, cSeq g t, hc_mem t ht, cSeq g (t + 1),
          ⟨hc_mem (t + 1) hlt, decide_eq_true (hπ_mono g t (t + 1) (Nat.lt_succ_self t) hlt)⟩, ?_⟩
        change ((2, g * k + t), (cSeq g t, cSeq g (t + 1))) =
          ((2, g * k + t), valFor (2, g * k + t))
        simp only [valFor, hdiv, hmod, hlt, Nat.reduceEqDiff, ↓reduceIte]
      · have hle0 : cSeq g 0 ≤ cSeq g ((gs.getD g []).length - 1) := by
          rcases Nat.eq_zero_or_pos ((gs.getD g []).length - 1) with h0 | hpos
          · rw [h0]
          · exact hπ_mono g 0 ((gs.getD g []).length - 1) hpos (by omega)
        refine Or.inr ⟨g, hg, t, ht, cSeq g 0, hc_mem 0 (by omega),
          cSeq g ((gs.getD g []).length - 1),
          ⟨hc_mem ((gs.getD g []).length - 1) (by omega), decide_eq_true hle0⟩, ?_⟩
        change ((2, g * k + t), (cSeq g 0, cSeq g ((gs.getD g []).length - 1))) =
          ((2, g * k + t), valFor (2, g * k + t))
        simp only [valFor, hdiv, hmod, hlt, Nat.reduceEqDiff, ↓reduceIte]
  let idxOfSlot : ℕ × ℕ → ℕ := fun sl => vars.idxOf (sl, valFor sl)
  have hidx_lt : ∀ sl ∈ slots, idxOfSlot sl < vars.length := fun sl hsl =>
    List.idxOf_lt_length_iff.2 (hdes_mem sl hsl)
  have hidx_get : ∀ sl ∈ slots,
      vars.getD (idxOfSlot sl) ((0, 0), (0, 0)) = (sl, valFor sl) := fun sl hsl => by
    rw [List.getD_eq_getElem _ _ (hidx_lt sl hsl)]
    exact List.getElem_idxOf (hidx_lt sl hsl)
  let α : ℕ → Bool := fun m => decide (∃ sl ∈ slots, idxOfSlot sl = m)
  have hα_iff : ∀ m, α m = true ↔ ∃ sl ∈ slots, idxOfSlot sl = m := fun m => by simp [α]
  have hα_ge : ∀ m, vars.length ≤ m → α m = false := fun m hm => by
    cases h : α m with
    | false => rfl
    | true =>
      obtain ⟨sl, hsl, rfl⟩ := (hα_iff m).1 h
      exact (Nat.not_lt_of_ge hm (hidx_lt sl hsl)).elim
  have hwt : (List.range vars.length).countP α = slots.length := by
    let T : Finset (Fin vars.length) := Finset.univ.filter fun m => α m.1 = true
    have hcount : (List.range vars.length).countP α = T.card := by
      rw [List.countP_eq_length_filter]
      have h1 : (List.range vars.length).filter α =
          ((List.finRange vars.length).filter fun m => α m.1).map Fin.val := by
        rw [← map_val_finRange, List.filter_map]; rfl
      rw [h1, List.length_map]
      have h2 : T = ((List.finRange vars.length).filter fun m => α m.1).toFinset := by
        ext m; simp [T]
      rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange vars.length).filter _)]
    rw [hcount, ← List.toFinset_card_of_nodup (nodup_lcSlots I.graph W tbl)]
    refine Finset.card_bij (fun (m : Fin vars.length) _ => (vars.getD m.1 ((0, 0), (0, 0))).1)
      ?_ ?_ ?_
    · intro m _
      rw [List.mem_toFinset, List.getD_eq_getElem _ _ m.2]
      exact mem_lcVars_mem_lcSlots I W tbl (List.getElem_mem m.2)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hα_iff] at hm₁ hm₂
      obtain ⟨sl₁, hsl₁, h1⟩ := hm₁
      obtain ⟨sl₂, hsl₂, h2⟩ := hm₂
      rw [← h1, hidx_get sl₁ hsl₁, ← h2, hidx_get sl₂ hsl₂] at heq
      apply Fin.ext
      exact h1.symm.trans ((congrArg idxOfSlot heq).trans h2)
    · intro sl hsl
      rw [List.mem_toFinset] at hsl
      refine ⟨⟨idxOfSlot sl, hidx_lt sl hsl⟩, ?_, by rw [hidx_get sl hsl]⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hα_iff]
      exact ⟨sl, hsl, rfl⟩
  have hf1 : evalNorm true (lcF1 slots vars) α = true := by
    rw [evalNorm_succ, lcF1_eq]
    simp only [↓reduceIte, List.all_eq_true]
    intro cl hcl
    rw [evalNorm_succ]
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hcl
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    refine ⟨(idxOfSlot sl, true), List.mem_map.2 ⟨idxOfSlot sl,
      List.mem_filter.2 ⟨List.mem_range.2 (hidx_lt sl hsl),
        beq_iff_eq.2 (by rw [hidx_get sl hsl])⟩, rfl⟩, ?_⟩
    change α (idxOfSlot sl) = true
    exact (hα_iff _).2 ⟨sl, hsl, rfl⟩
  have hf2 : evalNorm true (lcF2 I.graph W gs vars) α = true := by
    rw [evalNorm_succ, lcF2_eq]
    simp only [↓reduceIte, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range]
    intro cl hcl
    rw [evalNorm_succ]
    rcases hcl with ⟨m₁, hm₁, m₂, ⟨hm₂, hconf⟩, rfl⟩
    simp only [evalNorm_zero, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
      Bool.or_false]
    by_contra hboth
    have hα₁ : α m₁ = true := by cases h : α m₁ <;> simp [h] at hboth ⊢
    have hα₂ : α m₂ = true := by cases h : α m₂ <;> simp [h] at hboth ⊢
    obtain ⟨sl₁, hsl₁, h1eq⟩ := (hα_iff m₁).1 hα₁
    obtain ⟨sl₂, hsl₂, h2eq⟩ := (hα_iff m₂).1 hα₂
    rw [← h1eq, hidx_get sl₁ hsl₁, ← h2eq, hidx_get sl₂ hsl₂] at hconf
    have hsl_bounds : ∀ sl ∈ slots, (sl.1 = 0 ∧ sl.2 < k) ∨
        (sl.1 = 1 ∧ sl.2 / k < gs.length ∧ sl.2 % k < (gs.getD (sl.2 / k) []).length) ∨
        (sl.1 = 2 ∧ sl.2 / k < gs.length ∧ sl.2 % k < (gs.getD (sl.2 / k) []).length) := by
      intro sl hsl
      simp only [slots, lcSlots_eq, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at hsl
      rcases hsl with (⟨i, hi, rfl⟩ | ⟨g, hg, t, ht, rfl⟩) | ⟨g, hg, t, ht, rfl⟩
      · exact Or.inl ⟨rfl, hi⟩
      · have ht_k : t < k := lt_of_lt_of_le ht
          (by rw [List.getD_eq_getElem _ _ hg]; exact (length_mem_lcGroups_le I.graph W tbl
            (List.getElem_mem hg)).2)
        have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
        have hdiv : (g * k + t) / k = g := by
          rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
        have hmod : (g * k + t) % k = t := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
        exact Or.inr (Or.inl ⟨rfl, by rw [hdiv]; exact hg, by rw [hdiv, hmod]; exact ht⟩)
      · have ht_k : t < k := lt_of_lt_of_le ht
          (by rw [List.getD_eq_getElem _ _ hg]; exact (length_mem_lcGroups_le I.graph W tbl
            (List.getElem_mem hg)).2)
        have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ht_k
        have hdiv : (g * k + t) / k = g := by
          rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt ht_k, Nat.add_zero]
        have hmod : (g * k + t) % k = t := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_k]
        exact Or.inr (Or.inr ⟨rfl, by rw [hdiv]; exact hg, by rw [hdiv, hmod]; exact ht⟩)
    rcases hsl_bounds sl₁ hsl₁ with ⟨h1, hi1⟩ | ⟨h1, hg1, ht1⟩ | ⟨h1, _, _⟩
    · rcases hsl_bounds sl₂ hsl₂ with ⟨h2, hi2⟩ | ⟨h2, hg2, ht2⟩ | ⟨h2, _, _⟩
      · -- (0, 0): adjacent vertices in `W` have distinct colors under `η`
        simp only [lcConflictB_eq, h1, h2, valFor, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          Bool.and_eq_true, isAdjB_eq_true_iff, beq_iff_eq] at hconf
        have hm1 : W.getD sl₁.2 0 ∈ I.graph.vertices :=
          hW_sub _ (by rw [List.getD_eq_getElem _ _ hi1]; exact List.getElem_mem hi1)
        have hm2 : W.getD sl₂.2 0 ∈ I.graph.vertices :=
          hW_sub _ (by rw [List.getD_eq_getElem _ _ hi2]; exact List.getElem_mem hi2)
        exact hη.2 _ hm1 _ hm2 hconf.1 hconf.2
      · -- (0, 1): color consistency
        simp only [lcConflictB_eq, h1, h2, valFor, Nat.reduceBEq, Nat.reduceEqDiff,
          beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hconf
        exact hconf.2 (by
          dsimp only [cSeq]
          exact congrArg (fun x => η (W.getD x 0)) hconf.1.symm)
      · simp [lcConflictB_eq, h1, h2] at hconf
    · rcases hsl_bounds sl₂ hsl₂ with ⟨h2, _⟩ | ⟨h2, hg2, ht2⟩ | ⟨h2, hg2, ht2⟩
      · simp [lcConflictB_eq, h1, h2] at hconf
      · -- (1, 1): injectivity of `π` and monotonicity of `cSeq`
        simp only [lcConflictB_eq, h1, h2, valFor, Nat.reduceBEq, Nat.reduceEqDiff,
          beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hconf
        rcases hconf with ⟨⟨heqg, hlt⟩, hbad⟩
        change sl₁.2 / k = sl₂.2 / k at heqg
        change sl₁.2 % k < sl₂.2 % k at hlt
        rw [heqg] at ht1 hbad
        rcases hbad with hpeq | hclt
        · exact (Nat.ne_of_lt hlt) (hπ_inj _ _ ht1 _ ht2 hpeq)
        · have hle := hπ_mono _ _ _ hlt ht2
          exact (Nat.not_lt_of_ge hle) hclt
      · -- (1, 2): interval endpoints match `cSeq`
        simp only [lcConflictB_eq, h1, h2, valFor, Nat.reduceBEq, Nat.reduceEqDiff,
          beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq] at hconf
        rcases hconf with ⟨heqg, hbad⟩
        change sl₁.2 / k = sl₂.2 / k at heqg
        rw [heqg] at ht1 hbad
        by_cases hlt : sl₂.2 % k + 1 < (gs.getD (sl₂.2 / k) []).length
        · have hlt' : sl₂.2 % W.length + 1 < (gs.getD (sl₂.2 / k) []).length := hlt
          simp only [hlt, hlt', ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne] at hbad
          rcases hbad with ⟨hmod, hne⟩ | ⟨hmod, hne⟩
          · change sl₁.2 % k = sl₂.2 % k at hmod; rw [hmod] at hne; exact hne rfl
          · change sl₁.2 % k = sl₂.2 % k + 1 at hmod; rw [hmod] at hne; exact hne rfl
        · have hlt' : ¬sl₂.2 % W.length + 1 < (gs.getD (sl₂.2 / k) []).length := hlt
          simp only [hlt, hlt', ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne] at hbad
          rcases hbad with ⟨hmod, hne⟩ | ⟨hlast, hne⟩
          · change sl₁.2 % k = 0 at hmod; rw [hmod] at hne; exact hne rfl
          · have : sl₁.2 % k = (gs.getD (sl₂.2 / k) []).length - 1 := by
              change sl₁.2 % k + 1 = (gs.getD (sl₂.2 / k) []).length at hlast; omega
            rw [this] at hne; exact hne rfl
    · simp [lcConflictB_eq, h1] at hconf
  -- Recover `hW_f5` and `hW_iv` via `lcBase_to_col` since `colW i = η (W.getD i 0)`!
  obtain ⟨colW, _, _, hcolW_eq, hW_f5, hW_iv⟩ := lcBase_to_col I W tbl α hwt hf1 hf2
  have hcol_eq : ∀ i < k, colW i = η (W.getD i 0) := fun i hi => by
    have hsl : (0, i) ∈ slots := by
      simp only [slots, lcSlots_eq, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    have h1 := hcolW_eq i hi (idxOfSlot (0, i)) (hidx_lt _ hsl) (by rw [hidx_get _ hsl])
      ((hα_iff _).2 ⟨(0, i), hsl, rfl⟩)
    rw [hidx_get _ hsl] at h1
    simpa [valFor] using h1.symm
  refine ⟨α, hα_ge, hwt, hf1, hf2, ?_, ?_⟩
  · intro v c
    rw [hW_f5 v c]
    exact ⟨fun h i hi hadj => hcol_eq i hi ▸ h i hi hadj,
      fun h i hi hadj => (hcol_eq i hi).symm ▸ h i hi hadj⟩
  · intro g hg
    dsimp only
    intro c
    rw [hW_iv g hg c]
    exact ⟨fun h i hi => hcol_eq i (hS_lt g hg i hi) ▸ h i hi,
      fun h i hi => (hcol_eq i (hS_lt g hg i hi)).symm ▸ h i hi⟩

private lemma bitAssign_countP_eq_weight {n : ℕ} (x : Cslib.BitString n) :
    (List.range n).countP (bitAssign x) = Cslib.BitString.weight x := by
  unfold Cslib.BitString.weight
  rw [List.countP_eq_length_filter]
  have h1 : (List.range n).filter (bitAssign x) =
      ((List.finRange n).filter fun m => x m).map Fin.val := by
    rw [← map_val_finRange, List.filter_map]
    congr 1
    apply List.filter_congr
    intro m _
    simp [bitAssign_eq, m.2]
  rw [h1, List.length_map]
  have h2 : (Finset.univ.filter fun m : Fin n => x m = true) =
      ((List.finRange n).filter fun m => x m).toFinset := by
    ext m; simp
  rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- Semantic equivalence for `listColToNormEven`: `I` is list-colorable iff the constructed
`2*(m+1)`-normalized formula has a satisfying assignment of the target weight. -/
public theorem listColToNormEven_mem_iff (m : ℕ) (I : ListColoringInstance) :
    listColToNormEven m I ∈ WeightedNormSAT (2 * (m + 1)) ↔ I ∈ ListColoring := by
  have hspec := approxModTreedepth_spec (m + 1) I.graph
  set W := (approxModTreedepth (m + 1) I.graph).1
  set tbl := (approxModTreedepth (m + 1) I.graph).2
  set rem := approxModRem (m + 1) I.graph
  obtain ⟨hW_nd, hW_sub, hrem_iff, _, hvalid⟩ := hspec
  have hv_split : ∀ v ∈ I.graph.vertices, v ∈ W ∨ v ∈ rem := fun v hv => by
    by_cases hvW : v ∈ W
    · exact Or.inl hvW
    · exact Or.inr ((hrem_iff v).2 ⟨hv, hvW⟩)
  have hW_rem_disj : ∀ v, v ∈ W → v ∉ rem := fun v hvW hvR => ((hrem_iff v).1 hvR).2 hvW
  have hrem_sub : ∀ v ∈ rem, v ∈ I.graph.vertices := fun v hvR => ((hrem_iff v).1 hvR).1
  cases m with
  | zero =>
    set gs := lcGroups I.graph W tbl
    set slots := lcSlots W.length gs
    set vars := lcVars I W gs
    -- `rem` is an independent set since `ValidElimTable 1` forces depth `< 1`
    have hrem_indep : ∀ u ∈ rem, ∀ v ∈ rem, ¬I.graph.toSimpleGraph.Adj u v := by
      intro u hu v hv hadj
      have hfix : ∀ x ∈ rem, (ElimForestData.mk tbl 1).parentOf x = x := fun x hx => by
        obtain ⟨r, hr, hrf⟩ := hvalid.2.2.2.1 x hx
        have hr0 : r = 0 := by omega
        subst hr0; exact hrf
      rcases hvalid.2.2.2.2 u hu v hv hadj with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [parentOf_fixed_iter' (hfix v hv) t] at ht; exact hadj.ne ht.symm
      · rw [parentOf_fixed_iter' (hfix u hu) t] at ht; exact hadj.ne ht
    have hmem_sat : listColToNormEven 0 I ∈ WeightedNormSAT (2 * (0 + 1)) ↔
        ∃ x : Cslib.BitString vars.length, Cslib.BitString.weight x = slots.length ∧
          evalNorm (t := 2) true
            (lcF1 slots vars ++ lcF2 I.graph W gs vars ++
              (tbl.map Prod.fst).flatMap (lcF3Clauses I W gs vars [])) (bitAssign x) = true :=
      Iff.rfl
    rw [hmem_sat]
    have hbody_iff : ∀ α : ℕ → Bool, evalNorm (t := 2) true
          (lcF1 slots vars ++ lcF2 I.graph W gs vars ++
            (tbl.map Prod.fst).flatMap (lcF3Clauses I W gs vars [])) α = true ↔
        evalNorm true (lcF1 slots vars) α = true ∧
        evalNorm true (lcF2 I.graph W gs vars) α = true ∧
        ∀ u ∈ rem, evalNorm true (lcF3Clauses I W gs vars [] u) α = true := by
      intro α
      rw [evalNorm_append_true' (t := 1), evalNorm_append_true' (t := 1),
        Bool.and_eq_true, Bool.and_eq_true, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      simp only [evalNorm_succ, ↓reduceIte, List.all_eq_true, List.mem_flatMap]
      constructor
      · intro hall u hu cl hcl
        exact hall cl ⟨u, (hvalid.2.1 u).2 hu, hcl⟩
      · rintro hall cl ⟨u, huP, hcl⟩
        exact hall u ((hvalid.2.1 u).1 huP) cl hcl
    constructor
    · rintro ⟨x, hwt_x, hbody⟩
      have hwt : (List.range vars.length).countP (bitAssign x) = slots.length :=
        (bitAssign_countP_eq_weight x).trans hwt_x
      obtain ⟨hf1, hf2, hf3⟩ := (hbody_iff (bitAssign x)).1 hbody
      obtain ⟨colW, hcolW_list, hcolW_adj, _, _, hW_iv⟩ :=
        lcBase_to_col I W tbl (bitAssign x) hwt hf1 hf2
      have hrem_col : ∀ u, u ∈ rem → ∃ c, (u, c) ∈ I.lists ∧
          ∀ i < W.length, I.graph.toSimpleGraph.Adj u (W.getD i 0) → c ≠ colW i := fun u hu => by
        obtain ⟨c, hl, _, hW⟩ :=
          (evalNorm_lcF3Clauses_iff I W tbl [] ((hvalid.2.1 u).2 hu) (bitAssign x) colW hW_iv).1
            (hf3 u hu)
        exact ⟨c, hl, hW⟩
      classical
      let η : ℕ → ℕ := fun v =>
        if v ∈ W then colW (W.idxOf v)
        else if hv : v ∈ rem then Classical.choose (hrem_col v hv)
        else 0
      have hηW : ∀ v ∈ W, η v = colW (W.idxOf v) := fun v hv => by simp [η, hv]
      have hηW_idx : ∀ i < W.length, η (W.getD i 0) = colW i := fun i hi => by
        have hmem : W.getD i 0 ∈ W := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        rw [hηW _ hmem, List.getD_eq_getElem _ _ hi, List.Nodup.idxOf_getElem hW_nd i hi]
      refine ⟨η, ?_, ?_⟩
      · intro v hv
        rcases hv_split v hv with hvW | hvR
        · have hidx := List.idxOf_lt_length_iff.2 hvW
          rw [hηW v hvW]
          have hget : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_idxOf hidx
          have h := hcolW_list (W.idxOf v) hidx
          rwa [hget] at h
        · have hnotW : v ∉ W := fun h => hW_rem_disj v h hvR
          simp only [η, hnotW, ↓reduceIte, hvR, ↓reduceDIte]
          exact (Classical.choose_spec (hrem_col v hvR)).1
      · intro u hu v hv hadj
        rcases hv_split u hu with huW | huR <;> rcases hv_split v hv with hvW | hvR
        · have hiu := List.idxOf_lt_length_iff.2 huW
          have hiv := List.idxOf_lt_length_iff.2 hvW
          have hgu : W.getD (W.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_idxOf hiu
          have hgv : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hiv]; exact List.getElem_idxOf hiv
          rw [hηW u huW, hηW v hvW]
          exact hcolW_adj _ hiu _ hiv (by rwa [hgu, hgv])
        · have hiu := List.idxOf_lt_length_iff.2 huW
          have hgu : W.getD (W.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_idxOf hiu
          have hnotW : v ∉ W := fun h => hW_rem_disj v h hvR
          rw [hηW u huW]
          simp only [η, hnotW, ↓reduceIte, hvR, ↓reduceDIte]
          exact ((Classical.choose_spec (hrem_col v hvR)).2 (W.idxOf u) hiu
            (by rw [hgu]; exact hadj.symm)).symm
        · have hiv := List.idxOf_lt_length_iff.2 hvW
          have hgv : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hiv]; exact List.getElem_idxOf hiv
          have hnotW : u ∉ W := fun h => hW_rem_disj u h huR
          rw [hηW v hvW]
          simp only [η, hnotW, ↓reduceIte, huR, ↓reduceDIte]
          exact (Classical.choose_spec (hrem_col u huR)).2 (W.idxOf v) hiv
            (by rw [hgv]; exact hadj)
        · exact (hrem_indep u huR v hvR hadj).elim
    · rintro ⟨η, hη⟩
      obtain ⟨α, hα_ge, hwt, hf1, hf2, _, hW_iv⟩ := col_to_lcBase I W tbl hW_sub η hη
      let x : Cslib.BitString vars.length := fun i => α i.1
      have hba : bitAssign x = α := by
        funext m
        by_cases hm : m < vars.length
        · simp [bitAssign_eq, hm, x]
        · simp [bitAssign_eq, hm, hα_ge m (Nat.le_of_not_lt hm)]
      refine ⟨x, (bitAssign_countP_eq_weight x).symm.trans (hba.symm ▸ hwt), ?_⟩
      rw [hba]
      refine (hbody_iff α).2 ⟨hf1, hf2, fun u hu => ?_⟩
      rw [evalNorm_lcF3Clauses_iff I W tbl [] ((hvalid.2.1 u).2 hu) α
        (fun i => η (W.getD i 0)) hW_iv]
      refine ⟨η u, hη.1 u (hrem_sub u hu), fun _ hp => by simp at hp, fun i hi hadj => ?_⟩
      have hW_mem : W.getD i 0 ∈ I.graph.vertices :=
        hW_sub _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      exact hη.2 u (hrem_sub u hu) _ hW_mem hadj
  | succ m =>
    set gs := lcGroups I.graph W tbl
    set slots := lcSlots W.length gs
    set vars := lcVars I W gs
    set F := ElimForestData.mk tbl (m + 2)
    have hroot_iff : ∀ rt, rt ∈ (tbl.filter fun p => p.2 == p.1).map Prod.fst ↔
        rt ∈ rem ∧ F.parentOf rt = rt := by
      intro rt
      simp only [List.mem_map, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hmem, hba⟩, hrt⟩
        have hba' : b = a := hba
        have hrt' : a = rt := hrt
        rw [hba', hrt'] at hmem
        exact ⟨(hvalid.2.1 rt).1 (List.mem_map.2 ⟨(rt, rt), hmem, rfl⟩),
          validElimTable_parent_eq' hvalid hmem⟩
      · rintro ⟨hrt, hfix⟩
        obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.1 ((hvalid.2.1 rt).2 hrt)
        have hb : b = a := (validElimTable_parent_eq' hvalid hmem).symm.trans hfix
        exact ⟨(a, b), ⟨hmem, hb⟩, rfl⟩
    let rootOf : ℕ → ℕ := fun u => (F.parentOf)^[lcStepsToRoot hvalid u] u
    have hrootOf_spec : ∀ u ∈ rem, rootOf u ∈ rem ∧ F.parentOf (rootOf u) = rootOf u ∧
        lcStepsToRoot hvalid (rootOf u) = 0 := by
      intro u hu
      have hrmem : rootOf u ∈ rem := validElimTable_iter_mem' hvalid hu _
      have hrfix : F.parentOf (rootOf u) = rootOf u := lcStepsToRoot_fixed hvalid hu
      exact ⟨hrmem, hrfix, lcStepsToRoot_eq_zero hvalid hrmem hrfix⟩
    have hroot_unique : ∀ {u rt : ℕ}, u ∈ rem → F.parentOf rt = rt →
        (∃ t, (F.parentOf)^[t] u = rt) → rt = rootOf u := by
      intro u rt hu hrtfix ⟨t, ht⟩
      have hru := hrootOf_spec u hu
      rcases le_or_gt t (lcStepsToRoot hvalid u) with hle | hgt
      · have h1 : (F.parentOf)^[lcStepsToRoot hvalid u - t] rt = rootOf u := by
          rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        rw [parentOf_fixed_iter' hrtfix] at h1
        exact h1
      · have h1 : (F.parentOf)^[t - lcStepsToRoot hvalid u] (rootOf u) = rt := by
          change (F.parentOf)^[t - lcStepsToRoot hvalid u]
            ((F.parentOf)^[lcStepsToRoot hvalid u] u) = rt
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ht]
        rw [parentOf_fixed_iter' hru.2.1] at h1
        exact h1.symm
    have hroots_adj : ∀ {u v : ℕ}, u ∈ rem → v ∈ rem →
        I.graph.toSimpleGraph.Adj u v → rootOf u = rootOf v := by
      intro u v hu hv hadj
      have hru := hrootOf_spec u hu
      have hrv := hrootOf_spec v hv
      rcases hvalid.2.2.2.2 u hu v hv hadj with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hroot_unique hv hru.2.1 ⟨lcStepsToRoot hvalid u + s, by
          rw [Function.iterate_add_apply, hs]⟩
      · exact (hroot_unique hu hrv.2.1 ⟨lcStepsToRoot hvalid v + s, by
          rw [Function.iterate_add_apply, hs]⟩).symm
    have hmem_sat : listColToNormEven (m + 1) I ∈ WeightedNormSAT (2 * (m + 1 + 1)) ↔
        ∃ x : Cslib.BitString vars.length, Cslib.BitString.weight x = slots.length ∧
          evalNorm (t := 2 * (m + 1) + 2) true
            (padFrom2 (m + 1) (lcF1 slots vars ++ lcF2 I.graph W gs vars) ++
              ((tbl.filter fun p => p.2 == p.1).map Prod.fst).map fun root =>
                ((I.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
                  lcF6 m I W gs vars tbl root c []) (bitAssign x) = true :=
      Iff.rfl
    rw [hmem_sat]
    have hbody_iff : ∀ α : ℕ → Bool, evalNorm (t := 2 * (m + 1) + 2) true
          (padFrom2 (m + 1) (lcF1 slots vars ++ lcF2 I.graph W gs vars) ++
            ((tbl.filter fun p => p.2 == p.1).map Prod.fst).map fun root =>
              ((I.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
                lcF6 m I W gs vars tbl root c []) α = true ↔
        evalNorm true (lcF1 slots vars) α = true ∧
        evalNorm true (lcF2 I.graph W gs vars) α = true ∧
        ∀ rt ∈ rem, F.parentOf rt = rt →
          ∃ c, (rt, c) ∈ I.lists ∧ evalNorm true (lcF6 m I W gs vars tbl rt c []) α = true := by
      intro α
      rw [evalNorm_append_true' (t := 2 * (m + 1) + 1), evalNorm_padFrom2,
        evalNorm_append_true' (t := 1), Bool.and_eq_true, Bool.and_eq_true, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      change ((((tbl.filter fun p => p.2 == p.1).map Prod.fst).map fun root =>
          ((I.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
            lcF6 m I W gs vars tbl root c []).all fun dis =>
          dis.any fun sub => evalNorm true sub α) = true ↔ _
      rw [List.all_eq_true]
      constructor
      · intro hall rt hrt hfix
        have hdis := hall _ (List.mem_map.2 ⟨rt, (hroot_iff rt).2 ⟨hrt, hfix⟩, rfl⟩)
        simp only [List.any_eq_true, List.mem_map, List.mem_filter, beq_iff_eq] at hdis
        obtain ⟨_, ⟨c, ⟨⟨a, b⟩, ⟨hlist, rfl⟩, rfl⟩, rfl⟩, hev⟩ := hdis
        exact ⟨b, hlist, hev⟩
      · intro hall dis hdis
        obtain ⟨rt, hrt_mem, rfl⟩ := List.mem_map.1 hdis
        obtain ⟨hrt, hfix⟩ := (hroot_iff rt).1 hrt_mem
        obtain ⟨c, hlist, hev⟩ := hall rt hrt hfix
        simp only [List.any_eq_true, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨lcF6 m I W gs vars tbl rt c [], ⟨c, ⟨(rt, c), ⟨hlist, rfl⟩, rfl⟩, rfl⟩, hev⟩
    constructor
    · rintro ⟨x, hwt_x, hbody⟩
      have hwt : (List.range vars.length).countP (bitAssign x) = slots.length :=
        (bitAssign_countP_eq_weight x).trans hwt_x
      obtain ⟨hf1, hf2, hroots⟩ := (hbody_iff (bitAssign x)).1 hbody
      obtain ⟨colW, hcolW_list, hcolW_adj, _, hW_f5, hW_iv⟩ :=
        lcBase_to_col I W tbl (bitAssign x) hwt hf1 hf2
      have hrt_sol : ∀ rt, rt ∈ rem → F.parentOf rt = rt →
          ∃ η_rt : ℕ → ℕ, (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = rt) → (u, η_rt u) ∈ I.lists) ∧
            (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = rt) →
              ∀ i < W.length, I.graph.toSimpleGraph.Adj u (W.getD i 0) → η_rt u ≠ colW i) ∧
            (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = rt) →
              ∀ w ∈ rem, (∃ t, (F.parentOf)^[t] w = rt) →
                I.graph.toSimpleGraph.Adj u w → η_rt u ≠ η_rt w) := by
        intro rt hrt hfix
        obtain ⟨c, hlist, hev⟩ := hroots rt hrt hfix
        have hrz : lcStepsToRoot hvalid rt = 0 := lcStepsToRoot_eq_zero hvalid hrt hfix
        obtain ⟨η_rt, hηv, _, hηdom, hηW, hηedge, _⟩ :=
          (evalNorm_lcF6_iff m I W rem tbl hvalid (bitAssign x) colW hW_f5 hW_iv m rt c [] hrt
            (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h)).1 hev
        refine ⟨η_rt, fun u hu hreach => ?_, hηW, hηedge⟩
        by_cases hurt : u = rt
        · subst hurt; rwa [hηv]
        · exact hηdom u hu hreach hurt
      classical
      let η : ℕ → ℕ := fun v =>
        if v ∈ W then colW (W.idxOf v)
        else if hv : v ∈ rem then
          let hru := hrootOf_spec v hv
          Classical.choose (hrt_sol (rootOf v) hru.1 hru.2.1) v
        else 0
      have hηW : ∀ v ∈ W, η v = colW (W.idxOf v) := fun v hv => by simp [η, hv]
      refine ⟨η, ?_, ?_⟩
      · intro v hv
        rcases hv_split v hv with hvW | hvR
        · have hidx := List.idxOf_lt_length_iff.2 hvW
          rw [hηW v hvW]
          have hget : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_idxOf hidx
          have h := hcolW_list (W.idxOf v) hidx
          rwa [hget] at h
        · have hnotW : v ∉ W := fun h => hW_rem_disj v h hvR
          have hru := hrootOf_spec v hvR
          simp only [η, hnotW, ↓reduceIte, hvR, ↓reduceDIte]
          exact (Classical.choose_spec (hrt_sol (rootOf v) hru.1 hru.2.1)).1 v hvR
            ⟨lcStepsToRoot hvalid v, rfl⟩
      · intro u hu v hv hadj
        rcases hv_split u hu with huW | huR <;> rcases hv_split v hv with hvW | hvR
        · have hiu := List.idxOf_lt_length_iff.2 huW
          have hiv := List.idxOf_lt_length_iff.2 hvW
          have hgu : W.getD (W.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_idxOf hiu
          have hgv : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hiv]; exact List.getElem_idxOf hiv
          rw [hηW u huW, hηW v hvW]
          exact hcolW_adj _ hiu _ hiv (by rwa [hgu, hgv])
        · have hiu := List.idxOf_lt_length_iff.2 huW
          have hgu : W.getD (W.idxOf u) 0 = u := by
            rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_idxOf hiu
          have hnotW : v ∉ W := fun h => hW_rem_disj v h hvR
          have hrv := hrootOf_spec v hvR
          rw [hηW u huW]
          simp only [η, hnotW, ↓reduceIte, hvR, ↓reduceDIte]
          exact ((Classical.choose_spec (hrt_sol (rootOf v) hrv.1 hrv.2.1)).2.1 v hvR
            ⟨lcStepsToRoot hvalid v, rfl⟩ (W.idxOf u) hiu
            (by rw [hgu]; exact hadj.symm)).symm
        · have hiv := List.idxOf_lt_length_iff.2 hvW
          have hgv : W.getD (W.idxOf v) 0 = v := by
            rw [List.getD_eq_getElem _ _ hiv]; exact List.getElem_idxOf hiv
          have hnotW : u ∉ W := fun h => hW_rem_disj u h huR
          have hru := hrootOf_spec u huR
          rw [hηW v hvW]
          simp only [η, hnotW, ↓reduceIte, huR, ↓reduceDIte]
          exact (Classical.choose_spec (hrt_sol (rootOf u) hru.1 hru.2.1)).2.1 u huR
            ⟨lcStepsToRoot hvalid u, rfl⟩ (W.idxOf v) hiv (by rw [hgv]; exact hadj)
        · have hnotWu : u ∉ W := fun h => hW_rem_disj u h huR
          have hnotWv : v ∉ W := fun h => hW_rem_disj v h hvR
          have hreq : rootOf u = rootOf v := hroots_adj huR hvR hadj
          have hru := hrootOf_spec u huR
          have hrv := hrootOf_spec v hvR
          simp only [η, hnotWu, hnotWv, ↓reduceIte, huR, hvR, ↓reduceDIte]
          have hcongr : ∀ (a b : ℕ) (ha : a ∈ rem) (hb : b ∈ rem)
              (hfa : F.parentOf a = a) (hfb : F.parentOf b = b), a = b →
              Classical.choose (hrt_sol a ha hfa) v = Classical.choose (hrt_sol b hb hfb) v := by
            rintro a _ ha hb hfa hfb rfl; rfl
          rw [← hcongr (rootOf u) (rootOf v) hru.1 hrv.1 hru.2.1 hrv.2.1 hreq]
          exact (Classical.choose_spec (hrt_sol (rootOf u) hru.1 hru.2.1)).2.2 u huR
            ⟨lcStepsToRoot hvalid u, rfl⟩ v hvR ⟨lcStepsToRoot hvalid v, hreq.symm⟩ hadj
    · rintro ⟨η, hη⟩
      obtain ⟨α, hα_ge, hwt, hf1, hf2, hW_f5, hW_iv⟩ := col_to_lcBase I W tbl hW_sub η hη
      let x : Cslib.BitString vars.length := fun i => α i.1
      have hba : bitAssign x = α := by
        funext m
        by_cases hm : m < vars.length
        · simp [bitAssign_eq, hm, x]
        · simp [bitAssign_eq, hm, hα_ge m (Nat.le_of_not_lt hm)]
      refine ⟨x, (bitAssign_countP_eq_weight x).symm.trans (hba.symm ▸ hwt), ?_⟩
      rw [hba]
      refine (hbody_iff α).2 ⟨hf1, hf2, fun rt hrt hfix => ?_⟩
      have hrz : lcStepsToRoot hvalid rt = 0 := lcStepsToRoot_eq_zero hvalid hrt hfix
      refine ⟨η rt, hη.1 rt (hrem_sub rt hrt), ?_⟩
      rw [evalNorm_lcF6_iff m I W rem tbl hvalid α (fun i => η (W.getD i 0)) hW_f5 hW_iv
        m rt (η rt) [] hrt (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h)]
      refine ⟨η, rfl, fun _ h => by simp at h, fun u hu _ _ => hη.1 u (hrem_sub u hu),
        fun u hu _ i hi hadj => ?_, fun u hu _ w hw _ hadj =>
          hη.2 u (hrem_sub u hu) w (hrem_sub w hw) hadj, fun _ _ _ _ _ h => by simp at h⟩
      have hW_mem : W.getD i 0 ∈ I.graph.vertices :=
        hW_sub _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      exact hη.2 u (hrem_sub u hu) _ hW_mem hadj

end SemListColMem

end Papers.arxiv_2208_12543
