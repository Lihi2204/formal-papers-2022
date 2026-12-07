module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02599.CompleteBipartiteDecomp
public import Papers.arxiv_2202_02599.Defs

/-!
# Dominating Paths on Bipartite Permutation Graphs

This module formalizes the `Dom-Path-BPG` construction and the dominating path theorem on bipartite
permutation graphs from Gómez and Gutiérrez, *Path eccentricity of graphs*
(`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Dominating path construction and theorem**: `CompleteBipartiteDecomp.blockPath`,
  `CompleteBipartiteDecomp.prefixLoopWalk`, `CompleteBipartiteDecomp.algDomPathBPG`,
  `CompleteBipartiteDecomp.thm_dompath_decomp`, `thm_dompath`,
  `pathEccent_le_one_of_isBipartitePermutationGraph`.

## Source correspondence

- `convex.tex` lines 268–347: `algDomPathBPG`,
  `thm_dompath_decomp`, `thm_dompath`, `pathEccent_le_one_of_isBipartitePermutationGraph`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 4. Dominating Path Construction and Main Theorem -/

section DomPathBPG

variable {V : Type*}

private theorem mem_support_append_iff {G : SimpleGraph V} {u v w : V}
    (P : G.Walk u v) (Q : G.Walk v w) (z : V) :
    z ∈ (P.append Q).support ↔ z ∈ P.support ∨ z ∈ Q.support := by
  induction P with
  | nil =>
    simp only [Walk.nil_append, Walk.support_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ h' ▸ Q.start_mem_support) id⟩
  | cons _ _ ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons, ih, or_assoc]

private theorem isPath_append_of_inter_end {G : SimpleGraph V} {w : V}
    {u v : V} {P : G.Walk u v} {Q : G.Walk v w} (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z ∈ P.support, z ∈ Q.support → z = v) :
    (P.append Q).IsPath := by
  induction P with
  | nil => simpa using hQ
  | @cons a b c hadj P' ih =>
    rw [Walk.cons_isPath_iff] at hP
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih hP.1 hQ (fun z hzP' hzQ ↦ hinter z (List.mem_cons_of_mem a hzP') hzQ), fun ha ↦ ?_⟩
    rcases (mem_support_append_iff P' Q a).mp ha with haP' | haQ
    · exact hP.2 haP'
    · have hav : a = c := hinter a List.mem_cons_self haQ
      exact hP.2 (hav ▸ P'.end_mem_support)

namespace CompleteBipartiteDecomp

variable {G : SimpleGraph V} {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}

/-- Shortest simple path inside complete bipartite block `K i` from `u ∈ K i` to `w ∈ K i`. -/
noncomputable def blockPath (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    (u w : V) (hu : u ∈ d.K i) (hw : w ∈ d.K i) : G.Walk u w := by
  classical
  if huw : u = w then
    exact Walk.nil.copy rfl huw
  else if huX : u ∈ X then
    if hwX : w ∈ X then
      exact Walk.cons
        ((d.prop_a_completeBipartite hS i).2.2 u ⟨hu, huX⟩ (d.lY i) (d.lY_mem_K i))
        (Walk.cons
          (((d.prop_a_completeBipartite hS i).2.2 w ⟨hw, hwX⟩ (d.lY i) (d.lY_mem_K i)).symm)
          Walk.nil)
    else
      exact Walk.cons ((d.prop_a_completeBipartite hS i).2.2 u ⟨hu, huX⟩ w
        ⟨hw, (hS.cover ▸ Set.mem_univ w).resolve_left hwX⟩) Walk.nil
  else
    have huY : u ∈ Y := (hS.cover ▸ Set.mem_univ u).resolve_left huX
    if hwX : w ∈ X then
      exact Walk.cons (((d.prop_a_completeBipartite hS i).2.2 w ⟨hw, hwX⟩ u ⟨hu, huY⟩).symm)
        Walk.nil
    else
      exact Walk.cons
        (((d.prop_a_completeBipartite hS i).2.2 (d.lX i) (d.lX_mem_K i) u ⟨hu, huY⟩).symm)
        (Walk.cons ((d.prop_a_completeBipartite hS i).2.2 (d.lX i) (d.lX_mem_K i) w
          ⟨hw, (hS.cover ▸ Set.mem_univ w).resolve_left hwX⟩) Walk.nil)

/-- Every `blockPath` is a simple path whose support lies inside `d.K i`. -/
theorem blockPath_isPath_and_subset (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    (u w : V) (hu : u ∈ d.K i) (hw : w ∈ d.K i) :
    (d.blockPath hS i u w hu hw).IsPath ∧
      ∀ z ∈ (d.blockPath hS i u w hu hw).support, z ∈ d.K i := by
  classical
  unfold blockPath
  by_cases huw : u = w
  · subst huw; simp only [↓reduceDIte, Walk.copy_rfl_rfl]
    refine ⟨Walk.IsPath.nil, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
  · simp only [huw, ↓reduceDIte]
    by_cases huX : u ∈ X
    · simp only [huX, ↓reduceDIte]
      by_cases hwX : w ∈ X
      · simp only [hwX, ↓reduceDIte]
        have hulY : u ≠ d.lY i := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint huX (h ▸ (d.lY_mem_K i).2)
        have hlYw : d.lY i ≠ w := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint hwX (h.symm ▸ (d.lY_mem_K i).2)
        refine ⟨Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hlYw]))
          (by simp [hulY, huw]), fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu
        · exact (d.lY_mem_K i).1
        · exact hw
      · simp only [hwX, ↓reduceDIte]
        refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huw]), fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> assumption
    · simp only [huX, ↓reduceDIte]
      have huY : u ∈ Y := (hS.cover ▸ Set.mem_univ u).resolve_left huX
      by_cases hwX : w ∈ X
      · simp only [hwX, ↓reduceDIte]
        refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [huw]), fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> assumption
      · simp only [hwX, ↓reduceDIte]
        have hwY : w ∈ Y := (hS.cover ▸ Set.mem_univ w).resolve_left hwX
        have hulX : u ≠ d.lX i := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint (h ▸ (d.lX_mem_K i).2) huY
        have hlXw : d.lX i ≠ w := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint (h.symm ▸ (d.lX_mem_K i).2) hwY
        refine ⟨Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hlXw]))
          (by simp [hulX, huw]), fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu
        · exact (d.lX_mem_K i).1
        · exact hw

/-- When `u ∈ {lX i, lY i}` and `w ∈ {rX i, rY i}`, `blockPath` dominates every vertex of `K i`. -/
theorem blockPath_dominates_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    {u w : V} (hu : u ∈ d.K i) (hw : w ∈ d.K i)
    (hu_lr : u = d.lX i ∨ u = d.lY i) (hw_rr : w = d.rX i ∨ w = d.rY i) :
    ∀ z ∈ d.K i, z ∈ (d.blockPath hS i u w hu hw).support ∨
      ∃ q ∈ (d.blockPath hS i u w hu hw).support, G.Adj z q := by
  classical
  by_cases huw : u = w
  · subst huw
    have hmem_u : u ∈ (d.blockPath hS i u u hu hw).support := Walk.start_mem_support _
    rcases hu_lr with hu_eq | hu_eq <;> rcases hw_rr with hw_eq | hw_eq
    · have hlreq : d.lXIdx i = d.rXIdx i :=
        xOrd.injective (Subtype.ext (by rw [← d.lX_def i, ← d.rX_def i, ← hu_eq, ← hw_eq]))
      intro z hzK; rcases hS.exists_ord z with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · have ⟨h1, h2⟩ := (d.mem_K_xOrd_iff hS i j).mp hzK
        have hzu : (xOrd j).1 = u := by
          rw [le_antisymm (hlreq ▸ h2) h1, hu_eq, d.lX_def i]
        exact Or.inl (hzu ▸ hmem_u)
      · exact Or.inr ⟨u, hmem_u,
          ((d.prop_a_completeBipartite hS i).2.2 u
            ⟨hu, hu_eq ▸ (d.lX_mem_K i).2⟩ _ ⟨hzK, (yOrd b).2⟩).symm⟩
    · exact absurd (by rw [← d.lX_def i, ← d.rY_def i, ← hu_eq, ← hw_eq]) (hS.xOrd_ne_yOrd _ _)
    · exact absurd (by rw [← d.rX_def i, ← d.lY_def i, ← hw_eq, ← hu_eq]) (hS.xOrd_ne_yOrd _ _)
    · have hlreq : d.lYIdx i = d.rYIdx i :=
        yOrd.injective (Subtype.ext (by rw [← d.lY_def i, ← d.rY_def i, ← hu_eq, ← hw_eq]))
      intro z hzK; rcases hS.exists_ord z with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inr ⟨u, hmem_u,
          (d.prop_a_completeBipartite hS i).2.2 _ ⟨hzK, (xOrd j).2⟩ u
            ⟨hu, hu_eq ▸ (d.lY_mem_K i).2⟩⟩
      · have ⟨h1, h2⟩ := (d.mem_K_yOrd_iff hS i b).mp hzK
        have hzu : (yOrd b).1 = u := by
          rw [le_antisymm (hlreq ▸ h2) h1, hu_eq, d.lY_def i]
        exact Or.inl (hzu ▸ hmem_u)
  · have hboth : (∃ x ∈ (d.blockPath hS i u w hu hw).support, x ∈ d.K i ∩ X) ∧
        (∃ y ∈ (d.blockPath hS i u w hu hw).support, y ∈ d.K i ∩ Y) := by
      unfold blockPath; simp only [huw, ↓reduceDIte]
      by_cases huX : u ∈ X <;> by_cases hwX : w ∈ X <;> simp only [huX, hwX, ↓reduceDIte]
      · exact ⟨⟨u, by simp, hu, huX⟩, ⟨d.lY i, by simp, d.lY_mem_K i⟩⟩
      · exact ⟨⟨u, by simp, hu, huX⟩,
          ⟨w, by simp, hw, (hS.cover ▸ Set.mem_univ w).resolve_left hwX⟩⟩
      · exact ⟨⟨w, by simp, hw, hwX⟩,
          ⟨u, by simp, hu, (hS.cover ▸ Set.mem_univ u).resolve_left huX⟩⟩
      · exact ⟨⟨d.lX i, by simp, d.lX_mem_K i⟩,
          ⟨u, by simp, hu, (hS.cover ▸ Set.mem_univ u).resolve_left huX⟩⟩
    obtain ⟨⟨x, hxP, hxK⟩, ⟨y, hyP, hyK⟩⟩ := hboth
    intro z hzK; rcases hS.cover ▸ Set.mem_univ z with hzX | hzY
    · exact Or.inr ⟨y, hyP, (d.prop_a_completeBipartite hS i).2.2 z ⟨hzK, hzX⟩ y hyK⟩
    · exact Or.inr ⟨x, hxP, ((d.prop_a_completeBipartite hS i).2.2 x hxK z ⟨hzK, hzY⟩).symm⟩

/-- If `u ∈ d.K i ∩ Y` with `u ≠ d.rY i` and `w ∈ {rX i, rY i}`, then `blockPath` visits at least
one vertex in `d.K i ∩ X`. -/
theorem blockPath_exists_mem_X_of_mem_Y_ne_rY (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    {u w : V} (hu : u ∈ d.K i) (huY : u ∈ Y) (hne : u ≠ d.rY i)
    (hw : w ∈ d.K i) (hw_rr : w = d.rX i ∨ w = d.rY i) :
    ∃ x ∈ (d.blockPath hS i u w hu hw).support, x ∈ d.K i ∩ X := by
  classical
  have huX : u ∉ X := Set.disjoint_right.mp hS.bipartite.disjoint huY
  have huw : u ≠ w := by
    rcases hw_rr with rfl | rfl
    · exact fun h ↦ huX (h ▸ (d.rX_mem_K i).2)
    · exact hne
  unfold blockPath; simp only [huw, huX, ↓reduceDIte]
  by_cases hwX : w ∈ X <;> simp only [hwX, ↓reduceDIte]
  · exact ⟨w, by simp, hw, hwX⟩
  · exact ⟨d.lX i, by simp, d.lX_mem_K i⟩

/-- Entry vertex of block `i` in the iterative loop starting from `v₀ ∈ K 0`. -/
@[expose] noncomputable def loopEntry (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (v₀ : V) :
    Fin d.len → V
  | ⟨0, _⟩ => v₀
  | ⟨t + 1, ht⟩ => by
    classical
    exact if d.HasXYEdge ⟨t, Nat.lt_of_succ_lt ht⟩ ht then d.lY ⟨t + 1, ht⟩ else d.lX ⟨t + 1, ht⟩

@[simp] theorem loopEntry_zero (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (v₀ : V)
    (h : 0 < d.len) : d.loopEntry v₀ ⟨0, h⟩ = v₀ := by rfl

/-- Exit vertex of non-final block `i` (`i.1 + 1 < d.len`) in the iterative loop. -/
noncomputable def loopExit (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len)
    (hi : i.1 + 1 < d.len) : V := by
  classical
  exact if d.HasXYEdge i hi then d.rX i else d.rY i

theorem loopEntry_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) {v₀ : V}
    (hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩) (i : Fin d.len) : d.loopEntry v₀ i ∈ d.K i := by
  classical
  rcases i with ⟨_ | t, ht⟩
  · exact hv₀
  · dsimp [loopEntry]; split_ifs
    · exact (d.lY_mem_K _).1
    · exact (d.lX_mem_K _).1

theorem loopEntry_succ_eq_lX_or_lY (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (v₀ : V)
    {t : ℕ} (ht : t + 1 < d.len) :
    d.loopEntry v₀ ⟨t + 1, ht⟩ = d.lX ⟨t + 1, ht⟩ ∨
      d.loopEntry v₀ ⟨t + 1, ht⟩ = d.lY ⟨t + 1, ht⟩ := by
  classical
  dsimp [loopEntry]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem loopExit_eq_rX_or_rY (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len)
    (hi : i.1 + 1 < d.len) :
    d.loopExit i hi = d.rX i ∨ d.loopExit i hi = d.rY i := by
  classical
  dsimp [loopExit]; split_ifs <;> simp

theorem loopExit_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len)
    (hi : i.1 + 1 < d.len) : d.loopExit i hi ∈ d.K i := by
  rcases d.loopExit_eq_rX_or_rY i hi with heq | heq <;> rw [heq]
  · exact (d.rX_mem_K i).1
  · exact (d.rY_mem_K i).1

theorem adj_loopExit_loopEntry_succ (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (v₀ : V) {t : ℕ} (ht : t + 1 < d.len) :
    G.Adj (d.loopExit ⟨t, Nat.lt_of_succ_lt ht⟩ ht) (d.loopEntry v₀ ⟨t + 1, ht⟩) := by
  classical
  dsimp [loopExit, loopEntry]; split_ifs with hxy
  · exact d.prop_e_xy hS ht hxy
  · exact d.prop_e_yx hS ht
      ((d.hasXYEdge_or_hasYXEdge hS ⟨t, Nat.lt_of_succ_lt ht⟩ ht).resolve_left hxy)

/-- Reusable prefix walk `P_0 · ... · P_{s - 1} · edge` from `v₀ ∈ K 0` to `loopEntry v₀ ⟨s, hs⟩`
traversing the first `s` blocks (`0 ≤ s < d.len`). -/
noncomputable def prefixLoopWalk (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (v₀ : V) (hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩) :
    (s : ℕ) → (hs : s < d.len) → G.Walk v₀ (d.loopEntry v₀ ⟨s, hs⟩)
  | 0, _ => Walk.nil
  | s + 1, hs =>
    let hs0 : s < d.len := Nat.lt_of_succ_lt hs
    ((d.prefixLoopWalk hS v₀ hv₀ s hs0).append
      (d.blockPath hS ⟨s, hs0⟩ (d.loopEntry v₀ ⟨s, hs0⟩) (d.loopExit ⟨s, hs0⟩ hs)
        (d.loopEntry_mem_K hv₀ ⟨s, hs0⟩) (d.loopExit_mem_K ⟨s, hs0⟩ hs))).append
      (Walk.cons (d.adj_loopExit_loopEntry_succ hS v₀ hs) Walk.nil)

theorem prefixLoopWalk_isPath_and_support (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (v₀ : V) (hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩)
    (s : ℕ) (hs : s < d.len) :
    (d.prefixLoopWalk hS v₀ hv₀ s hs).IsPath ∧
      (∀ z ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support,
        z = d.loopEntry v₀ ⟨s, hs⟩ ∨ ∃ t : Fin d.len, t.1 < s ∧ z ∈ d.K t) ∧
      (∀ (t : ℕ) (ht : t < s),
        ∀ z ∈ (d.blockPath hS ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩
          (d.loopEntry v₀ ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩)
          (d.loopExit ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩
            (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) hs))
          (d.loopEntry_mem_K hv₀ _) (d.loopExit_mem_K _ _)).support,
        z ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support) := by
  induction s with
  | zero =>
    refine ⟨Walk.IsPath.nil, fun z hz ↦ ?_, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    change z ∈ (Walk.nil : G.Walk v₀ v₀).support at hz
    simp only [Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz
  | succ s ih =>
    let hs0 : s < d.len := Nat.lt_of_succ_lt hs
    obtain ⟨hWpath, hWsupp, hWsub⟩ := ih hs0
    let i_s : Fin d.len := ⟨s, hs0⟩; let i_s1 : Fin d.len := ⟨s + 1, hs⟩
    let P_s := d.blockPath hS i_s (d.loopEntry v₀ i_s) (d.loopExit i_s hs)
      (d.loopEntry_mem_K hv₀ i_s) (d.loopExit_mem_K i_s hs)
    obtain ⟨hPpath, hPsub⟩ := d.blockPath_isPath_and_subset hS i_s _ _
      (d.loopEntry_mem_K hv₀ i_s) (d.loopExit_mem_K i_s hs)
    let W_prev := d.prefixLoopWalk hS v₀ hv₀ s hs0
    have hWP_path : (W_prev.append P_s).IsPath :=
      isPath_append_of_inter_end hWpath hPpath fun z hzW hzP ↦
        (hWsupp z hzW).elim id fun ⟨t, hts, hzKt⟩ ↦ absurd (Or.inl (hPsub z hzP))
          (Set.disjoint_left.mp (d.pairwise_disjoint_block hS
            (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hts))) (Or.inl hzKt))
    have hadj_step := d.adj_loopExit_loopEntry_succ hS v₀ hs
    have hE_path : (Walk.cons hadj_step Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_step])
    have hfull_path : (d.prefixLoopWalk hS v₀ hv₀ (s + 1) hs).IsPath := by
      refine isPath_append_of_inter_end hWP_path hE_path fun z hzWP hzE ↦ ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzE
      rcases hzE with rfl | rfl
      · rfl
      · exfalso
        have hentry_K := d.loopEntry_mem_K hv₀ i_s1
        rcases (mem_support_append_iff W_prev P_s _).mp hzWP with hW | hP
        · rcases hWsupp _ hW with heq | ⟨t, hts, hKt⟩
          · exact Set.disjoint_left.mp (d.pairwise_disjoint_block hS
              (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))))
              (Or.inl (heq ▸ d.loopEntry_mem_K hv₀ i_s)) (Or.inl hentry_K)
          · exact Set.disjoint_left.mp (d.pairwise_disjoint_block hS
              (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_lt hts))))
              (Or.inl hKt) (Or.inl hentry_K)
        · exact Set.disjoint_left.mp (d.pairwise_disjoint_block hS
            (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))))
            (Or.inl (hPsub _ hP)) (Or.inl hentry_K)
    refine ⟨hfull_path, fun z hz ↦ ?_, fun t ht z hz ↦ ?_⟩
    · change z ∈ ((W_prev.append P_s).append (Walk.cons hadj_step Walk.nil)).support at hz
      rw [mem_support_append_iff, mem_support_append_iff] at hz
      rcases hz with (hzW | hzP) | hzE
      · exact (hWsupp z hzW).elim
          (fun heq ↦ Or.inr ⟨i_s, Nat.lt_succ_self s, heq ▸ d.loopEntry_mem_K hv₀ i_s⟩)
          (fun ⟨t, hts, hzKt⟩ ↦ Or.inr ⟨t, Nat.lt_succ_of_lt hts, hzKt⟩)
      · exact Or.inr ⟨i_s, Nat.lt_succ_self s, hPsub z hzP⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzE
        exact hzE.elim (fun heq ↦ Or.inr ⟨i_s, Nat.lt_succ_self s, heq ▸ d.loopExit_mem_K i_s hs⟩)
          Or.inl
    · change z ∈ ((W_prev.append P_s).append (Walk.cons hadj_step Walk.nil)).support
      rw [mem_support_append_iff, mem_support_append_iff]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact Or.inl (Or.inl (hWsub t hlt z hz))
      · exact Or.inl (Or.inr hz)

/-- The prefix loop walk dominates `J t` for every `t < s` and `K t` for every `1 ≤ t < s`. -/
theorem prefixLoopWalk_dominates_J_and_mid_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (v₀ : V) (hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩) (s : ℕ) (hs : s < d.len) :
    (∀ (t : ℕ) (ht : t < s) (z : V), z ∈ d.J ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩ →
      ∃ q ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support, G.Adj z q) ∧
    (∀ (t : ℕ) (_ht0 : 0 < t) (ht : t < s) (z : V), z ∈ d.K ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩ →
      z ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support ∨
        ∃ q ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support, G.Adj z q) := by
  classical
  obtain ⟨_, _, hsub⟩ := d.prefixLoopWalk_isPath_and_support hS v₀ hv₀ s hs
  refine ⟨fun t ht z hzJ ↦ ?_, fun t ht0 ht z hzK ↦ ?_⟩
  · let i_t : Fin d.len := ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩
    have ht1 : i_t.1 + 1 < d.len := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) hs
    let P_t := d.blockPath hS i_t (d.loopEntry v₀ i_t) (d.loopExit i_t ht1)
      (d.loopEntry_mem_K hv₀ i_t) (d.loopExit_mem_K i_t ht1)
    have hexit_in : d.loopExit i_t ht1 ∈ (d.prefixLoopWalk hS v₀ hv₀ s hs).support :=
      hsub t ht _ P_t.end_mem_support
    by_cases hxy : d.HasXYEdge i_t ht1
    · have hexit_eq : d.loopExit i_t ht1 = d.rX i_t := by
        unfold loopExit; simp only [hxy, ↓reduceIte]
      have hJY := d.J_subset_Y_of_hasXYEdge hS ht1 hxy
      exact ⟨d.rX i_t, hexit_eq ▸ hexit_in,
        (d.adj_rX_of_mem_J_inter_Y hS hconn i_t ⟨hzJ, hJY hzJ⟩).symm⟩
    · have hexit_eq : d.loopExit i_t ht1 = d.rY i_t := by
        unfold loopExit; simp only [hxy, ↓reduceIte]
      have hyx := (d.hasXYEdge_or_hasYXEdge hS i_t ht1).resolve_left hxy
      have hJX := d.J_subset_X_of_hasYXEdge hS ht1 hyx
      exact ⟨d.rY i_t, hexit_eq ▸ hexit_in,
        d.adj_rY_of_mem_J_inter_X hS hconn i_t ⟨hzJ, hJX hzJ⟩⟩
  · let i_t : Fin d.len := ⟨t, Nat.lt_of_lt_of_le ht hs.le⟩
    have ht1 : i_t.1 + 1 < d.len := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) hs
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0)
    have ht_lt : t' + 1 < d.len := by omega
    have ht_eq : i_t = ⟨t' + 1, ht_lt⟩ := Fin.ext ht'
    have hlr : d.loopEntry v₀ i_t = d.lX i_t ∨ d.loopEntry v₀ i_t = d.lY i_t := by
      rw [ht_eq]; exact d.loopEntry_succ_eq_lX_or_lY v₀ _
    rcases d.blockPath_dominates_K hS i_t (d.loopEntry_mem_K hv₀ i_t) (d.loopExit_mem_K i_t ht1)
      hlr (d.loopExit_eq_rX_or_rY i_t ht1) z hzK with hzP | ⟨q, hqP, hzq⟩
    · exact Or.inl (hsub t ht z hzP)
    · exact Or.inr ⟨q, hsub t ht q hqP, hzq⟩

/-- Terminal exit vertex of `Dom-Path-BPG` in the final block `lastIdx`. -/
noncomputable def finalExitBPG (d : CompleteBipartiteDecomp G X Y xOrd yOrd) : V := by
  classical
  exact if d.J d.lastIdx ⊆ Y then d.rX d.lastIdx else d.rY d.lastIdx

theorem finalExitBPG_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) :
    d.finalExitBPG ∈ d.K d.lastIdx ∧
      (d.finalExitBPG = d.rX d.lastIdx ∨ d.finalExitBPG = d.rY d.lastIdx) := by
  classical
  dsimp [finalExitBPG]; split_ifs
  · exact ⟨(d.rX_mem_K _).1, Or.inl rfl⟩
  · exact ⟨(d.rY_mem_K _).1, Or.inr rfl⟩

/-- **`Dom-Path-BPG` construction**: explicit simple dominating path constructed from the complete
bipartite decomposition `d`. -/
noncomputable def algDomPathBPG (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) :
    G.Walk (d.lX ⟨0, d.len_pos⟩) d.finalExitBPG :=
  let v₀ := d.lX ⟨0, d.len_pos⟩
  let hv₀ := (d.lX_mem_K ⟨0, d.len_pos⟩).1
  (d.prefixLoopWalk hS v₀ hv₀ (d.len - 1) (Nat.sub_lt d.len_pos Nat.one_pos)).append
    ((d.blockPath hS d.lastIdx (d.loopEntry v₀ d.lastIdx) d.finalExitBPG
      (d.loopEntry_mem_K hv₀ d.lastIdx) d.finalExitBPG_mem_K.1).copy
      (by rw [d.lastIdx_def]) rfl)

/-- Correctness of `Dom-Path-BPG` on any complete bipartite decomposition: `algDomPathBPG` is a
`1`-dominating path of `G`. -/
theorem thm_dompath_decomp [Finite V] (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected) :
    IsDominatingPath G 1 (d.algDomPathBPG hS) := by
  classical
  let v₀ := d.lX ⟨0, d.len_pos⟩
  let hv₀ := (d.lX_mem_K ⟨0, d.len_pos⟩).1
  let hs : d.len - 1 < d.len := Nat.sub_lt d.len_pos Nat.one_pos
  let W_pre := d.prefixLoopWalk hS v₀ hv₀ (d.len - 1) hs
  let P_last0 := d.blockPath hS d.lastIdx (d.loopEntry v₀ d.lastIdx) d.finalExitBPG
    (d.loopEntry_mem_K hv₀ d.lastIdx) d.finalExitBPG_mem_K.1
  let P_last : G.Walk (d.loopEntry v₀ ⟨d.len - 1, hs⟩) d.finalExitBPG :=
    P_last0.copy (by rw [d.lastIdx_def]) rfl
  obtain ⟨hWpath, hWsupp, hWsub⟩ := d.prefixLoopWalk_isPath_and_support hS v₀ hv₀ (d.len - 1) hs
  obtain ⟨hPlast0_path, hPlast0_sub⟩ := d.blockPath_isPath_and_subset hS d.lastIdx _ _
    (d.loopEntry_mem_K hv₀ d.lastIdx) d.finalExitBPG_mem_K.1
  have hPlast_path : P_last.IsPath := by simpa [P_last] using hPlast0_path
  have hPlast_sub : ∀ z ∈ P_last.support, z ∈ d.K d.lastIdx := fun z hz ↦ by
    apply hPlast0_sub; simpa [P_last] using hz
  have hpath : (d.algDomPathBPG hS).IsPath :=
    isPath_append_of_inter_end hWpath hPlast_path fun z hzW hzP ↦
      (hWsupp z hzW).elim id fun ⟨t, hts, hzKt⟩ ↦ absurd (Or.inl (d.lastIdx_def ▸ hPlast_sub z hzP))
        (Set.disjoint_left.mp (d.pairwise_disjoint_block hS
          (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hts))) (Or.inl hzKt))
  refine ⟨hpath, ?_⟩
  rw [walkEccent_le_one_iff_isDominatingSet hconn, isDominatingSet_iff]
  intro w hw_not_mem
  obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp (d.iUnion_K_union_J hS ▸ Set.mem_univ w)
  obtain ⟨hdomJ, hdomK_mid⟩ := d.prefixLoopWalk_dominates_J_and_mid_K hS hconn v₀ hv₀ (d.len - 1) hs
  have hmem_W : ∀ q ∈ W_pre.support, q ∈ walkVertSet (d.algDomPathBPG hS) := fun q hq ↦
    mem_walkVertSet.mpr ((mem_support_append_iff W_pre P_last q).mpr (Or.inl hq))
  have hmem_Plast : ∀ q ∈ P_last.support, q ∈ walkVertSet (d.algDomPathBPG hS) := fun q hq ↦
    mem_walkVertSet.mpr ((mem_support_append_iff W_pre P_last q).mpr (Or.inr hq))
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hlt | heq
  · rcases hwi with hwK | hwJ
    · by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, d.len_pos⟩ := Fin.ext hi0
        have hlt0 : 0 < d.len - 1 := hi0 ▸ hlt
        rw [hi_eq] at hwK
        rcases d.blockPath_dominates_K hS ⟨0, d.len_pos⟩ hv₀
          (d.loopExit_mem_K ⟨0, d.len_pos⟩ (by omega)) (Or.inl rfl)
          (d.loopExit_eq_rX_or_rY ⟨0, d.len_pos⟩ (by omega)) w hwK with hwP0 | ⟨q, hqP0, hwq⟩
        · exact absurd (hmem_W w (hWsub 0 hlt0 w hwP0)) hw_not_mem
        · exact ⟨q, hmem_W q (hWsub 0 hlt0 q hqP0), hwq⟩
      · rcases hdomK_mid i.1 (Nat.pos_of_ne_zero hi0) hlt w hwK with hwW | ⟨q, hqW, hwq⟩
        · exact absurd (hmem_W w hwW) hw_not_mem
        · exact ⟨q, hmem_W q hqW, hwq⟩
    · obtain ⟨q, hqW, hwq⟩ := hdomJ i.1 hlt w hwJ
      exact ⟨q, hmem_W q hqW, hwq⟩
  · have hi_last : i = d.lastIdx := Fin.ext heq
    rw [hi_last] at hwi
    rcases hwi with hwK | hwJ
    · have hlr_last : d.loopEntry v₀ d.lastIdx = d.lX d.lastIdx ∨
          d.loopEntry v₀ d.lastIdx = d.lY d.lastIdx := by
        rcases hlast_val : d.lastIdx with ⟨_ | t, ht⟩
        · exact Or.inl rfl
        · exact d.loopEntry_succ_eq_lX_or_lY v₀ ht
      rcases d.blockPath_dominates_K hS d.lastIdx (d.loopEntry_mem_K hv₀ d.lastIdx)
        d.finalExitBPG_mem_K.1 hlr_last d.finalExitBPG_mem_K.2 w hwK with hwP | ⟨q, hqP, hwq⟩
      · exact absurd (hmem_Plast w hwP) hw_not_mem
      · exact ⟨q, hmem_Plast q hqP, hwq⟩
    · have hexit_in : d.finalExitBPG ∈ walkVertSet (d.algDomPathBPG hS) :=
        hmem_Plast _ P_last.end_mem_support
      by_cases hJY : d.J d.lastIdx ⊆ Y
      · have hexit_eq : d.finalExitBPG = d.rX d.lastIdx := by
          unfold finalExitBPG; simp only [hJY, ↓reduceIte]
        exact ⟨d.rX d.lastIdx, hexit_eq ▸ hexit_in,
          (d.adj_rX_of_mem_J_inter_Y hS hconn d.lastIdx ⟨hwJ, hJY hwJ⟩).symm⟩
      · have hexit_eq : d.finalExitBPG = d.rY d.lastIdx := by
          unfold finalExitBPG; simp only [hJY, ↓reduceIte]
        have hJX := (d.prop_b_J_subset hS hconn d.lastIdx).resolve_right hJY
        exact ⟨d.rY d.lastIdx, hexit_eq ▸ hexit_in,
          d.adj_rY_of_mem_J_inter_X hS hconn d.lastIdx ⟨hwJ, hJX hwJ⟩⟩

end CompleteBipartiteDecomp

/-- **Dominating path theorem for bipartite permutation graphs**: every finite connected bipartite
permutation graph admits a `1`-dominating path. -/
theorem thm_dompath [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsBipartitePermutationGraph G) :
    ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P := by
  by_cases hcard : 2 ≤ Nat.card V
  · obtain ⟨X, Y, n, m, xOrd, yOrd, hXne, hYne, hS⟩ :=
      hG.exists_strongBipartiteOrdering hconn hcard
    have hn : 0 < n := by obtain ⟨x, hx⟩ := hXne; exact (xOrd.symm ⟨x, hx⟩).pos
    have hm : 0 < m := by obtain ⟨y, hy⟩ := hYne; exact (yOrd.symm ⟨y, hy⟩).pos
    let d := completeBipartiteDecomp hS hconn hn hm
    exact ⟨_, _, d.algDomPathBPG hS, d.thm_dompath_decomp hS hconn⟩
  · have := hconn.nonempty
    let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hcard
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨u₀⟩ := ‹Nonempty V›
    let P0 : G.Walk u₀ u₀ := Walk.nil
    refine ⟨u₀, u₀, P0, Walk.IsPath.nil, ?_⟩
    rw [walkEccent_le_iff]; intro w; rw [Subsingleton.elim w u₀]
    exact (distToSet_eq_zero_of_mem (G := G) (mem_walkVertSet.mpr P0.start_mem_support)).le.trans
      (Nat.zero_le 1)

/-- Every finite connected bipartite permutation graph has path eccentricity at most `1`. -/
theorem pathEccent_le_one_of_isBipartitePermutationGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsBipartitePermutationGraph G) :
    pathEccent G ≤ 1 := by
  have := hconn.nonempty
  exact (exists_isDominatingPath_iff_pathEccent_le 1).mp (thm_dompath hconn hG)

end DomPathBPG

end Papers.arxiv_2202_02599
