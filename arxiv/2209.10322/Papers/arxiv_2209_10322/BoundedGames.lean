module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.StrategySemantics
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Bounded-Depth Alternating Games and Finite-Memory Strategy Witnesses

Bridges `StrategySemantics` to the complexity theorems of Section 5 and Section 6 in Brihaye,
Pinchinat, and Terefenko (`arXiv:2209.10322`):

* `WinningGame`: bounded-depth alternating reachability game directly modeling Algorithm 1
  (`Algo:emptymulti`), proved equivalent to `Strat_G(τ) ≠ ∅` at budget `|Pos| × numLeaves(τ) - 1`
  (`strategySemantics_nonempty_iff_winningGame`).
* `FiniteMemoryStrategy`: Moore finite-memory strategies (generalizing positional strategies),
  with exact bounded-length co-certificate characterization
  (`exists_witness_finiteMemory_iff_forall_bounded`) at length `|Pos| × |Mem| × numLeaves(τ) + 1`,
  used to prove `SM ∈ coNP` in Theorem `thm:SM`.
-/

public section

namespace Papers.arxiv_2209_10322

universe u u' v₁ v₂ w

/-! ### Bounded-depth alternating game characterization of SNE (Algorithm 1) -/

section BoundedGame

variable {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}

/-- Bounded-step alternating reachability game matching Algorithm `Algo:emptymulti`:
at budget `k + 1`, Attacker may either stop (checking `h ∈ Paths_G(τ)`) or choose an action
`a₁ ∈ Act₁` such that every Defender reply `a₂ ∈ Act₂` leads to a winning position with budget `k`.
At budget `0`, Attacker wins iff `h ∈ Paths_G(τ)`. -/
@[expose]
def WinningGame (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar) :
    ℕ → List Pos → Prop
  | 0, h => h ∈ arenaPathSemantics G τ
  | k + 1, h =>
      h ∈ arenaPathSemantics G τ ∨
        ∃ a₁ : Act₁, ∀ a₂ : Act₂,
          ∃ hne : h ≠ [], WinningGame G τ k (h ++ [G.trans (h.getLast hne) a₁ a₂])

/-- Zero-step `WinningGame` reduces to path-semantics membership. -/
theorem winningGame_zero (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (h : List Pos) : WinningGame G τ 0 h ↔ h ∈ arenaPathSemantics G τ := Iff.rfl

/-- Successor-step `WinningGame` characterization. -/
theorem winningGame_succ (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (k : ℕ) (h : List Pos) :
    WinningGame G τ (k + 1) h ↔
      h ∈ arenaPathSemantics G τ ∨
        ∃ a₁ : Act₁, ∀ a₂ : Act₂,
          ∃ hne : h ≠ [], WinningGame G τ k (h ++ [G.trans (h.getLast hne) a₁ a₂]) := Iff.rfl

/-- Increasing the step budget by `1` preserves `WinningGame`. -/
theorem WinningGame.succ {G : GameArena Pos Act₁ Act₂ PropVar} {τ : AttackTree PropVar}
    {k : ℕ} {h : List Pos} (hw : WinningGame G τ k h) :
    WinningGame G τ (k + 1) h := by
  induction k generalizing h with
  | zero => exact Or.inl hw
  | succ k ih =>
    rcases hw with hsem | ⟨a₁, ha₁⟩
    · exact Or.inl hsem
    · exact Or.inr ⟨a₁, fun a₂ => by
        obtain ⟨hne, hnext⟩ := ha₁ a₂
        exact ⟨hne, ih hnext⟩⟩

/-- Monotonicity of `WinningGame` in the step budget `k`. -/
theorem WinningGame.mono {G : GameArena Pos Act₁ Act₂ PropVar} {τ : AttackTree PropVar}
    {k m : ℕ} (hkm : k ≤ m) {h : List Pos} (hw : WinningGame G τ k h) :
    WinningGame G τ m h := by
  induction hkm with
  | refl => exact hw
  | step _ ih => exact ih.succ

/-- Every witness `T ∈ Strat_G(τ)` yields a winning position `[T.root]` in `WinningGame` at
budget `T.depth - 1`. -/
theorem winningGame_of_mem_strategySemantics [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    {T : STree Pos} (hT : T ∈ strategySemantics G τ) :
    WinningGame G τ (T.depth - 1) [T.root] := by
  obtain ⟨⟨μ, v, hpref⟩, hfin, hleaves⟩ := hT
  have haux : ∀ (k : ℕ) (h : List Pos) (hh : h ∈ T.words), T.depth - h.length ≤ k →
      WinningGame G τ k h := by
    intro k
    induction k with
    | zero =>
      intro h hh hle
      have hleaf : h ∈ T.leaves := by
        refine ⟨hh, fun w hw hpr => ?_⟩
        have h1 := STree.length_le_depth hfin hw
        have h2 := hpr.length_le
        exact (List.IsPrefix.eq_of_length hpr (by omega)).symm
      exact hleaves hleaf
    | succ k ih =>
      intro h hh hle
      by_cases hleaf : h ∈ T.leaves
      · exact Or.inl (hleaves hleaf)
      · right
        have hstrat := hpref.2.1 hh
        have hhist := ((mem_stratSTree₁_iff G μ v).mp hstrat).1.1
        refine ⟨μ ⟨h, hhist⟩, fun a₂ => ⟨STree.ne_nil_of_mem_words hh, ?_⟩⟩
        have hchild := (mem_children_stratSTree₁_iff G μ v hstrat).mpr ⟨a₂, rfl⟩
        rw [← hpref.2.2 h hh hleaf] at hchild
        have hu : h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
            (μ ⟨h, hhist⟩) a₂] ∈ T.words := hchild.2.1
        have hle' : T.depth - (h ++ [G.trans (h.getLast (STree.ne_nil_of_mem_words hh))
            (μ ⟨h, hhist⟩) a₂]).length ≤ k := by
          have := STree.length_le_depth hfin hu
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        exact ih _ hu hle'
  exact haux (T.depth - 1) [T.root] T.root_mem_words (by simp)

/-- If two one-letter extensions `h ++ [u₁]` and `h ++ [u₂]` are both prefixes of the same word
`w`, then `u₁ = u₂`. -/
private theorem eq_of_prefix_append_singleton_left {α : Type u} {h w : List α} {u₁ u₂ : α}
    (h1 : h ++ [u₁] <+: w) (h2 : h ++ [u₂] <+: w) : u₁ = u₂ := by
  obtain ⟨r₁, hr₁⟩ := h1
  obtain ⟨r₂, hr₂⟩ := h2
  have heq : h ++ u₁ :: r₁ = h ++ u₂ :: r₂ := by
    have : (h ++ [u₁]) ++ r₁ = (h ++ [u₂]) ++ r₂ := hr₁.trans hr₂.symm
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  have hcons := List.append_cancel_left heq
  exact (List.cons.inj hcons).1

/-- Any winning position `[v]` of `WinningGame G τ k` on a finite arena yields a finite witness
`T ∈ Strat_G(τ)` rooted at `v`. -/
theorem exists_mem_strategySemantics_of_winningGame [Finite Pos] [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    {k : ℕ} {v : Pos} (hw : WinningGame G τ k [v]) :
    ∃ T ∈ strategySemantics G τ, T.root = v := by
  classical
  obtain ⟨a₁₀⟩ := ‹Nonempty Act₁›
  obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
  have hbuild : ∀ (m : ℕ) (h : List Pos), G.IsHistory h → WinningGame G τ m h →
      ∃ (act : List Pos → Act₁) (S : Set (List Pos)),
        S.Finite ∧ h ∈ S ∧
        (∀ w ∈ S, h <+: w) ∧
        (∀ w ∈ S, ∀ w', h <+: w' → w' <+: w → w' ∈ S) ∧
        (∀ w ∈ S, (∀ a, (w ++ [a]) ∉ S) → w ∈ arenaPathSemantics G τ) ∧
        (∀ w ∈ S, (∃ a, (w ++ [a]) ∈ S) →
          ∀ x, (∃ a, x = w ++ [a] ∧ x ∈ S) ↔
            ∃ a₂ : Act₂, ∃ hne : w ≠ [], x = w ++ [G.trans (w.getLast hne) (act w) a₂]) := by
    intro m
    induction m with
    | zero =>
      intro h _ hw0
      refine ⟨fun _ => a₁₀, {h}, Set.finite_singleton h, rfl,
        fun w hw' => hw' ▸ List.prefix_rfl,
        fun w hw' w' h1 h2 => ?_,
        fun w hw' _ => hw' ▸ hw0,
        fun w hw' ⟨a, ha⟩ => ?_⟩
      · subst hw'
        have hle1 := h1.length_le
        have hle2 := h2.length_le
        exact List.IsPrefix.eq_of_length h2 (by omega)
      · exfalso
        have heq : w = h := hw'
        have heq' : w ++ [a] = h := ha
        have := congrArg List.length (heq'.trans heq.symm)
        simp at this
    | succ m ih =>
      intro h hh hwm
      rcases hwm with hsem | ⟨a₁, ha₁⟩
      · refine ⟨fun _ => a₁₀, {h}, Set.finite_singleton h, rfl,
          fun w hw' => hw' ▸ List.prefix_rfl,
          fun w hw' w' h1 h2 => ?_,
          fun w hw' _ => hw' ▸ hsem,
          fun w hw' ⟨a, ha⟩ => ?_⟩
        · subst hw'
          have hle1 := h1.length_le
          have hle2 := h2.length_le
          exact List.IsPrefix.eq_of_length h2 (by omega)
        · exfalso
          have heq : w = h := hw'
          have heq' : w ++ [a] = h := ha
          have := congrArg List.length (heq'.trans heq.symm)
          simp at this
      · let nextPos (a₂ : Act₂) : Pos := G.trans (h.getLast hh.ne_nil) a₁ a₂
        let Succs : Set Pos := Set.range nextPos
        have hsub : ∀ u : Pos, u ∈ Succs →
            ∃ (act : List Pos → Act₁) (S : Set (List Pos)),
              S.Finite ∧ (h ++ [u]) ∈ S ∧
              (∀ w ∈ S, (h ++ [u]) <+: w) ∧
              (∀ w ∈ S, ∀ w', (h ++ [u]) <+: w' → w' <+: w → w' ∈ S) ∧
              (∀ w ∈ S, (∀ a, (w ++ [a]) ∉ S) → w ∈ arenaPathSemantics G τ) ∧
              (∀ w ∈ S, (∃ a, (w ++ [a]) ∈ S) →
                ∀ x, (∃ a, x = w ++ [a] ∧ x ∈ S) ↔
                  ∃ a₂ : Act₂, ∃ hne : w ≠ [],
                    x = w ++ [G.trans (w.getLast hne) (act w) a₂]) := by
          intro u ⟨a₂, hu⟩
          subst hu
          have hhist_u : G.IsHistory (h ++ [nextPos a₂]) :=
            (G.isHistory_iff_isStepChain).mpr (hh.isStepChain.append_singleton ⟨a₁, a₂, rfl⟩)
          obtain ⟨_, hwin_u⟩ := ha₁ a₂
          exact ih (h ++ [nextPos a₂]) hhist_u hwin_u
        let subAct (u : Pos) : List Pos → Act₁ :=
          if hu : u ∈ Succs then (hsub u hu).choose else fun _ => a₁₀
        let subS (u : Pos) : Set (List Pos) :=
          if hu : u ∈ Succs then (hsub u hu).choose_spec.choose else ∅
        have hsub_spec : ∀ u (hu : u ∈ Succs),
            (subS u).Finite ∧ (h ++ [u]) ∈ subS u ∧
            (∀ w ∈ subS u, (h ++ [u]) <+: w) ∧
            (∀ w ∈ subS u, ∀ w', (h ++ [u]) <+: w' → w' <+: w → w' ∈ subS u) ∧
            (∀ w ∈ subS u, (∀ a, (w ++ [a]) ∉ subS u) → w ∈ arenaPathSemantics G τ) ∧
            (∀ w ∈ subS u, (∃ a, (w ++ [a]) ∈ subS u) →
              ∀ x, (∃ a, x = w ++ [a] ∧ x ∈ subS u) ↔
                ∃ a₂ : Act₂, ∃ hne : w ≠ [],
                  x = w ++ [G.trans (w.getLast hne) (subAct u w) a₂]) := by
          intro u hu
          have hspec := (hsub u hu).choose_spec.choose_spec
          simpa only [subAct, subS, hu, ↓reduceDIte] using hspec
        have hsub_empty : ∀ u, u ∉ Succs → subS u = ∅ := fun u hu => by
          simp only [subS, hu, ↓reduceDIte]
        let S : Set (List Pos) := {h} ∪ ⋃ u : Pos, subS u
        let act : List Pos → Act₁ := fun w =>
          if w = h then a₁
          else if hex : ∃ u : Pos, u ∈ Succs ∧ (h ++ [u]) <+: w then subAct hex.choose w
          else a₁₀
        have hS_fin : S.Finite := by
          refine (Set.finite_singleton h).union (Set.finite_iUnion fun u => ?_)
          by_cases hu : u ∈ Succs
          · exact (hsub_spec u hu).1
          · rw [hsub_empty u hu]
            exact Set.finite_empty
        have hS_mem_iff : ∀ w, w ∈ S ↔ w = h ∨ ∃ u ∈ Succs, w ∈ subS u := by
          intro w
          simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
          constructor
          · rintro (rfl | ⟨u, hu⟩)
            · exact Or.inl rfl
            · by_cases hs : u ∈ Succs
              · exact Or.inr ⟨u, hs, hu⟩
              · rw [hsub_empty u hs] at hu
                exact False.elim hu
          · rintro (rfl | ⟨u, _, hu⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨u, hu⟩
        have hnot_h_in_sub : ∀ u, h ∉ subS u := by
          intro u hu
          by_cases hs : u ∈ Succs
          · have hpr := (hsub_spec u hs).2.2.1 h hu
            have := hpr.length_le
            simp at this
          · rw [hsub_empty u hs] at hu
            exact hu
        have hsub_mem_S_iff : ∀ u (hu : u ∈ Succs) (w : List Pos),
            (h ++ [u]) <+: w → (w ∈ S ↔ w ∈ subS u) := by
          intro u hu w hpr
          rw [hS_mem_iff]
          constructor
          · rintro (rfl | ⟨u', hu', hw'⟩)
            · have := hpr.length_le
              simp at this
            · have hpr' := (hsub_spec u' hu').2.2.1 w hw'
              have heq : u = u' := eq_of_prefix_append_singleton_left hpr hpr'
              subst heq
              exact hw'
          · intro hw'
            exact Or.inr ⟨u, hu, hw'⟩
        have hact_sub : ∀ u (hu : u ∈ Succs) (w : List Pos),
            (h ++ [u]) <+: w → act w = subAct u w := by
          intro u hu w hpr
          have hne : w ≠ h := by
            intro heq
            subst heq
            have := hpr.length_le
            simp at this
          have hex : ∃ u' : Pos, u' ∈ Succs ∧ (h ++ [u']) <+: w := ⟨u, hu, hpr⟩
          simp only [act, hne, ↓reduceIte, hex, ↓reduceDIte]
          have heq : hex.choose = u := eq_of_prefix_append_singleton_left hex.choose_spec.2 hpr
          rw [heq]
        refine ⟨act, S, hS_fin, Or.inl rfl, ?_, ?_, ?_, ?_⟩
        · intro w hw'
          rcases (hS_mem_iff w).mp hw' with rfl | ⟨u, hu, hwu⟩
          · exact List.prefix_rfl
          · exact (List.prefix_append h [u]).trans ((hsub_spec u hu).2.2.1 w hwu)
        · intro w hw' w' h1 h2
          rcases (hS_mem_iff w).mp hw' with rfl | ⟨u, hu, hwu⟩
          · have hle1 := h1.length_le
            have hle2 := h2.length_le
            exact Or.inl (List.IsPrefix.eq_of_length h2 (by omega))
          · by_cases heq : w' = h
            · exact Or.inl heq
            · obtain ⟨r, hr⟩ := h1
              cases r with
              | nil => exact (heq (by simpa using hr.symm)).elim
              | cons a rs =>
                have ha_pref : h ++ [a] <+: w' := by
                  rw [← hr]
                  have : h ++ a :: rs = (h ++ [a]) ++ rs := by simp
                  rw [this]
                  exact List.prefix_append _ _
                have hu_pref : h ++ [u] <+: w := (hsub_spec u hu).2.2.1 w hwu
                have heq_au : a = u := eq_of_prefix_append_singleton_left (ha_pref.trans h2) hu_pref
                subst heq_au
                exact (hS_mem_iff w').mpr
                  (Or.inr ⟨a, hu, (hsub_spec a hu).2.2.2.1 w hwu w' ha_pref h2⟩)
        · intro w hw' hno
          rcases (hS_mem_iff w).mp hw' with rfl | ⟨u, hu, hwu⟩
          · exfalso
            have hmem_ch : w ++ [nextPos a₂₀] ∈ S :=
              (hS_mem_iff _).mpr (Or.inr ⟨nextPos a₂₀, ⟨a₂₀, rfl⟩,
                (hsub_spec (nextPos a₂₀) ⟨a₂₀, rfl⟩).2.1⟩)
            exact hno (nextPos a₂₀) hmem_ch
          · apply (hsub_spec u hu).2.2.2.2.1 w hwu
            intro a ha
            exact hno a ((hS_mem_iff _).mpr (Or.inr ⟨u, hu, ha⟩))
        · intro w hw' ⟨a, ha⟩ x
          rcases (hS_mem_iff w).mp hw' with rfl | ⟨u, hu, hwu⟩
          · have hact_h : act w = a₁ := by simp [act]
            rw [hact_h]
            constructor
            · rintro ⟨b, rfl, hbS⟩
              rcases (hS_mem_iff _).mp hbS with heq | ⟨u', ⟨a₂, rfl⟩, hbu'⟩
              · exfalso
                have := congrArg List.length heq
                simp at this
              · have hpr := (hsub_spec (nextPos a₂) ⟨a₂, rfl⟩).2.2.1 _ hbu'
                have hb_eq : b = nextPos a₂ :=
                  eq_of_prefix_append_singleton_left List.prefix_rfl hpr
                exact ⟨a₂, hh.ne_nil, by simp [hb_eq, nextPos]⟩
            · rintro ⟨a₂, _, rfl⟩
              refine ⟨nextPos a₂, rfl, ?_⟩
              exact (hS_mem_iff _).mpr (Or.inr ⟨nextPos a₂, ⟨a₂, rfl⟩,
                (hsub_spec (nextPos a₂) ⟨a₂, rfl⟩).2.1⟩)
          · have hpr_u : h ++ [u] <+: w := (hsub_spec u hu).2.2.1 w hwu
            have ha_sub : w ++ [a] ∈ subS u :=
              (hsub_mem_S_iff u hu (w ++ [a]) (hpr_u.trans (List.prefix_append _ _))).mp ha
            rw [hact_sub u hu w hpr_u]
            have hch := (hsub_spec u hu).2.2.2.2.2 w hwu ⟨a, ha_sub⟩ x
            rw [← hch]
            refine exists_congr fun b => and_congr_right fun hx => ?_
            subst hx
            exact hsub_mem_S_iff u hu (w ++ [b]) (hpr_u.trans (List.prefix_append _ _))
  have hv_hist : G.IsHistory [v] := (G.isHistory_iff_isStepChain).mpr (IsStepChain.singleton v)
  obtain ⟨act, S, hS_fin, hv_in, hS_pref, hS_mid, hS_leaf, hS_ch⟩ := hbuild k [v] hv_hist hw
  let μ : G.Strategy₁ := fun h => act h.1
  let T : STree Pos :=
    { root := v
      suffixes := {r | (v :: r) ∈ S}
      nil_mem := hv_in
      prefix_closed := by
        intro r hr r' hpr
        exact hS_mid (v :: r) hr (v :: r') ⟨r', rfl⟩ (List.cons_prefix_cons.mpr ⟨rfl, hpr⟩) }
  have hT_words : T.words = S := by
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hwS
      obtain ⟨r, hr⟩ := hS_pref w hwS
      have hw_eq : w = v :: r := hr.symm
      rw [hw_eq] at hwS ⊢
      exact ⟨r, hwS, rfl⟩
  have hT_strat : T.words ⊆ (stratSTree₁ G μ v).words := by
    intro w hwT
    have hwS : w ∈ S := hT_words ▸ hwT
    induction w using List.reverseRecOn with
    | nil =>
      have := hS_pref [] hwS
      have := this.length_le
      simp at this
    | append_singleton u a ih =>
      cases u with
      | nil =>
        have ha : a = v := by
          obtain ⟨r, hr⟩ := hS_pref [a] hwS
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact hr.1.symm
        rw [ha]
        simpa [stratSTree₁_root] using (stratSTree₁ G μ v).root_mem_words
      | cons b bs =>
        have hbu_pref : [v] <+: b :: bs := by
          obtain ⟨r, hr⟩ := hS_pref ((b :: bs) ++ [a]) hwS
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact ⟨bs, by simp [hr.1]⟩
        have huS : (b :: bs) ∈ S := hS_mid _ hwS (b :: bs) hbu_pref (List.prefix_append _ _)
        have hu_strat := ih (hT_words.symm ▸ huS) huS
        have hstep := (hS_ch (b :: bs) huS ⟨a, hwS⟩ ((b :: bs) ++ [a])).mp ⟨a, rfl, hwS⟩
        obtain ⟨a₂, _, heq⟩ := hstep
        have hchild := (mem_children_stratSTree₁_iff G μ v hu_strat).mpr ⟨a₂, heq⟩
        exact hchild.2.1
  have hT_pref : T.IsPrefix (stratSTree₁ G μ v) := by
    refine ⟨(stratSTree₁_root G μ v).symm, hT_strat, fun w hwT hnotleaf => ?_⟩
    have hwS : w ∈ S := hT_words ▸ hwT
    have hch_ne : T.children w ≠ ∅ := fun hemp =>
      hnotleaf (STree.mem_leaves_iff_children_empty.mpr ⟨hwT, hemp⟩)
    obtain ⟨u, -, huT, a, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hch_ne
    have haS : w ++ [a] ∈ S := hT_words ▸ huT
    ext x
    rw [mem_children_stratSTree₁_iff G μ v (hT_strat hwT)]
    have hiff := hS_ch w hwS ⟨a, haS⟩ x
    constructor
    · rintro ⟨-, hxT, b, rfl⟩
      obtain ⟨a₂, _, heq⟩ := hiff.mp ⟨b, rfl, hT_words ▸ hxT⟩
      exact ⟨a₂, heq⟩
    · rintro ⟨a₂, rfl⟩
      obtain ⟨b, hb_eq, hbS⟩ := hiff.mpr ⟨a₂, STree.ne_nil_of_mem_words hwT, rfl⟩
      exact ⟨hwT, hT_words.symm ▸ hbS, b, hb_eq⟩
  have hT_leaves : T.leaves ⊆ arenaPathSemantics G τ := by
    intro w hl
    have hwS : w ∈ S := hT_words ▸ hl.1
    apply hS_leaf w hwS
    intro a haS
    have haT : w ++ [a] ∈ T.words := hT_words.symm ▸ haS
    have heq := hl.2 (w ++ [a]) haT (List.prefix_append _ _)
    have := congrArg List.length heq
    simp at this
  exact ⟨T, ⟨⟨μ, v, hT_pref⟩, show T.words.Finite from hT_words.symm ▸ hS_fin, hT_leaves⟩, rfl⟩

/-- **Exact bounded-depth game characterization of SNE** (basis for Algorithm `Algo:emptymulti`):
on a finite game arena `G` and attack tree `τ`, `Strat_G(τ)` is non-empty if and only if there
exists an initial position `v ∈ Pos` from which Attacker wins `WinningGame` within
`|Pos| × numLeaves(τ) - 1` steps. -/
theorem strategySemantics_nonempty_iff_winningGame [Fintype Pos] [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar) :
    (strategySemantics G τ).Nonempty ↔
      ∃ v : Pos, WinningGame G τ (Fintype.card Pos * τ.numLeaves - 1) [v] := by
  constructor
  · intro hne
    obtain ⟨T, hT, hdepth⟩ := exists_mem_strategySemantics_depth_le G τ hne
    have hwg := winningGame_of_mem_strategySemantics G τ hT
    exact ⟨T.root, hwg.mono (Nat.sub_le_sub_right hdepth 1)⟩
  · rintro ⟨v, hw⟩
    obtain ⟨T, hT, -⟩ := exists_mem_strategySemantics_of_winningGame G τ hw
    exact ⟨T, hT⟩

end BoundedGame

/-! ### Finite-memory strategies and bounded co-certificates (for Theorem `thm:SM`) -/

section FiniteMemory

variable {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}

/-- A **finite-memory (Moore) strategy** for Attacker in a game arena `G`, with memory state
space `Mem`. Positional (memoryless) strategies correspond to `Mem = PUnit`. -/
@[ext]
structure FiniteMemoryStrategy (G : GameArena Pos Act₁ Act₂ PropVar) (Mem : Type u') where
  /-- Initial memory state `q₀ ∈ Mem`. -/
  init : Mem
  /-- Memory transition function `δ_M : Mem → Pos → Mem`. -/
  upd : Mem → Pos → Mem
  /-- Action selection function `α : Mem → Pos → Act₁`. -/
  act : Mem → Pos → Act₁

namespace FiniteMemoryStrategy

variable {Mem : Type u'}

/-- Memory state reached by `fm` after reading a sequence of positions from state `q`. -/
@[expose]
def memAfter {G : GameArena Pos Act₁ Act₂ PropVar} (fm : FiniteMemoryStrategy G Mem) :
    Mem → List Pos → Mem
  | q, [] => q
  | q, v :: vs => memAfter fm (fm.upd q v) vs

/-- Base case of `memAfter` on the empty list. -/
theorem memAfter_nil {G : GameArena Pos Act₁ Act₂ PropVar}
    (fm : FiniteMemoryStrategy G Mem) (q : Mem) : fm.memAfter q [] = q := rfl

/-- Step equation of `memAfter` on a non-empty list. -/
theorem memAfter_cons {G : GameArena Pos Act₁ Act₂ PropVar}
    (fm : FiniteMemoryStrategy G Mem) (q : Mem) (v : Pos) (vs : List Pos) :
    fm.memAfter q (v :: vs) = fm.memAfter (fm.upd q v) vs := rfl

/-- Append equation for `memAfter` on a single additional position. -/
theorem memAfter_append_singleton {G : GameArena Pos Act₁ Act₂ PropVar}
    (fm : FiniteMemoryStrategy G Mem) (q : Mem) (h : List Pos) (v : Pos) :
    fm.memAfter q (h ++ [v]) = fm.upd (fm.memAfter q h) v := by
  induction h generalizing q with
  | nil => rfl
  | cons a as ih => exact ih (fm.upd q a)

/-- The Attacker strategy `G.Strategy₁` induced by a finite-memory strategy `fm`. -/
@[expose]
def toStrategy {G : GameArena Pos Act₁ Act₂ PropVar} (fm : FiniteMemoryStrategy G Mem) :
    G.Strategy₁ :=
  fun h => fm.act (fm.memAfter fm.init h.1) (h.1.getLast h.2.ne_nil)

/-- Evaluation of `fm.toStrategy` on a history `h`. -/
theorem toStrategy_apply {G : GameArena Pos Act₁ Act₂ PropVar}
    (fm : FiniteMemoryStrategy G Mem) (h : G.History) :
    fm.toStrategy h = fm.act (fm.memAfter fm.init h.1) (h.1.getLast h.2.ne_nil) := rfl

/-- Any positional (memoryless) Attacker strategy `σ : Pos → Act₁` viewed as a 1-state
finite-memory strategy. -/
@[expose]
def ofPositional {G : GameArena Pos Act₁ Act₂ PropVar} (σ : Pos → Act₁) :
    FiniteMemoryStrategy G PUnit where
  init := PUnit.unit
  upd := fun _ _ => PUnit.unit
  act := fun _ v => σ v

end FiniteMemoryStrategy

/-- Helper: a strict prefix of `h ++ [a]` is a prefix of `h`. -/
private theorem prefix_of_prefix_append_ne {α : Type u} {w h : List α} {a : α}
    (hp : w <+: h ++ [a]) (hne : w ≠ h ++ [a]) : w <+: h := by
  have hle : w.length ≤ h.length := by
    have h1 := hp.length_le
    have h2 : w.length ≠ (h ++ [a]).length := fun heq => hne (List.IsPrefix.eq_of_length hp heq)
    simp only [List.length_append, List.length_singleton] at h1 h2
    omega
  obtain ⟨r, hr⟩ := hp
  have htake := congrArg (List.take h.length) hr
  rw [List.take_left, List.take_append, List.take_of_length_le hle] at htake
  exact ⟨r.take (h.length - w.length), htake⟩

/-- **Exact bounded-length characterization for finite-memory strategy membership** (basis for
`SM ∈ coNP` in Theorem `thm:SM`): on a finite arena `G`, a finite-memory strategy `fm` from
initial position `v₀` admits a witness `T ∈ Strat_G(τ)` (i.e., a finite prefix `T` of
`T^{fm}_{v₀}` in `Strat_G(τ)`) if and only if every `fm`-consistent history starting at `v₀` of
length `|Pos| × |Mem| × numLeaves(τ) + 1` has a prefix in `Paths_G(τ)`. -/
theorem exists_witness_finiteMemory_iff_forall_bounded [Fintype Pos] {Mem : Type u'} [Fintype Mem]
    [Nonempty Act₁] [Nonempty Act₂]
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar)
    (fm : FiniteMemoryStrategy G Mem) (v₀ : Pos) :
    (∃ T ∈ strategySemantics G τ, T.IsPrefix (stratSTree₁ G fm.toStrategy v₀)) ↔
      ∀ h : List Pos,
        G.IsConsistentHistory₁ fm.toStrategy h →
        h.head? = some v₀ →
        h.length = Fintype.card Pos * Fintype.card Mem * τ.numLeaves + 1 →
        ∃ h', h' <+: h ∧ h' ∈ arenaPathSemantics G τ := by
  classical
  set L := Fintype.card Pos * Fintype.card Mem * τ.numLeaves + 1
  constructor
  · rintro ⟨T, ⟨_, hfin, hleaves⟩, hpref⟩ h hcons hhead hlen
    by_contra hno
    push Not at hno
    have hpath : G.toTransitionSystem.IsPath h := hcons.1.isStepChain
    -- Track `(v_t, q_t, m_t)` along the `L` non-empty prefixes of `h`.
    let mAt : Fin L → List Bool := fun t =>
      (runMem G.toTransitionSystem τ (h.take (t.val + 1))).2.2
    let qAt : Fin L → Mem := fun t => fm.memAfter fm.init (h.take (t.val + 1))
    have hmAt_len : ∀ t, (mAt t).length = τ.numLeaves := fun t =>
      (runMem_length_and_ever G.toTransitionSystem τ _).1
    have hev_false : ∀ t : Fin L, everMem τ (mAt t) = false := by
      intro t
      cases hval : everMem τ (mAt t)
      · rfl
      · exfalso
        have htk_path : G.toTransitionSystem.IsPath (h.take (t.val + 1)) :=
          IsStepChain.of_prefix hpath (List.take_prefix _ _) (by simp [hpath.ne_nil])
        have hev_true : (runMem G.toTransitionSystem τ (h.take (t.val + 1))).2.1 = true :=
          (runMem_length_and_ever G.toTransitionSystem τ _).2.trans hval
        obtain ⟨h', hpr', hmem'⟩ :=
          (runMem_iff_pathSemantics G.toTransitionSystem τ _ htk_path).2.mp hev_true
        exact hno h' (hpr'.trans (List.take_prefix _ _)) hmem'
    have hmono : ∀ (i j : Fin L), i.val ≤ j.val → MemLe (mAt i) (mAt j) := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
      induction d generalizing j with
      | zero =>
        have : i = j := Fin.ext (by omega)
        subst this
        exact MemLe.refl _
      | succ d ih =>
        have hj' : i.val + d < L := by omega
        have hstep_le : MemLe (mAt ⟨i.val + d, hj'⟩) (mAt j) := by
          have hlt_step : i.val + d + 1 < h.length := by omega
          have heq : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
          rw [heq]
          have htk : h.take (i.val + d + 2) = h.take (i.val + d + 1) ++ [h[i.val + d + 1]] :=
            List.take_succ_eq_append_getElem hlt_step
          have hm' : mAt ⟨i.val + d + 1, by omega⟩ =
              (stepMem G.toTransitionSystem τ true
                (mAt ⟨i.val + d, hj'⟩) h[i.val + d + 1]).2.2 := by
            simp only [mAt, htk, runMem_append_singleton]
          rw [hm']
          exact memLe_stepMem G.toTransitionSystem τ true _ _ (hmAt_len _)
        exact (ih ⟨i.val + d, hj'⟩ (Nat.le_add_right i.val d) rfl).trans hstep_le
    have hchain_eq : ∀ (i j : Fin L), (mAt i).count true = (mAt j).count true → mAt i = mAt j := by
      intro i j hcnt
      by_contra hne_m
      rcases le_total i.val j.val with hij | hji
      · exact absurd hcnt (ne_of_lt (count_true_lt_of_memLe_ne (hmono i j hij) hne_m))
      · exact absurd hcnt.symm
          (ne_of_lt (count_true_lt_of_memLe_ne (hmono j i hji) (Ne.symm hne_m)))
    -- Pigeonhole on `Fin L → Pos × Mem × Fin τ.numLeaves`.
    let key : Fin L → Pos × Mem × Fin τ.numLeaves := fun t =>
      (h[t.val]'(by omega), qAt t,
        ⟨(mAt t).count true, count_true_lt_numLeaves_of_everMem_false τ (hmAt_len t) (hev_false t)⟩)
    have hcard_lt : Fintype.card (Pos × Mem × Fin τ.numLeaves) < Fintype.card (Fin L) := by
      simp only [Fintype.card_prod, Fintype.card_fin, L, Nat.mul_assoc]
      omega
    obtain ⟨i₀, j₀, hne_ij, hkey_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard_lt
    -- Orient so `i < j`.
    have hpair : ∃ i j : Fin L, i.val < j.val ∧
        h[i.val]'(by omega) = h[j.val]'(by omega) ∧ qAt i = qAt j ∧ mAt i = mAt j := by
      have hpos : h[i₀.val]'(by omega) = h[j₀.val]'(by omega) := congrArg Prod.fst hkey_eq
      have hq : qAt i₀ = qAt j₀ := congrArg (fun p => p.2.1) hkey_eq
      have hm : mAt i₀ = mAt j₀ :=
        hchain_eq i₀ j₀ (congrArg (fun p => p.2.2.val) hkey_eq)
      rcases lt_or_gt_of_ne (fun he => hne_ij (Fin.ext he)) with hlt | hgt
      · exact ⟨i₀, j₀, hlt, hpos, hq, hm⟩
      · exact ⟨j₀, i₀, hgt, hpos.symm, hq.symm, hm.symm⟩
    obtain ⟨i, j, hij, hpos_ij, hq_ij, hm_ij⟩ := hpair
    -- Construct the periodic infinite play `ρ` repeating `h[i+1 .. j]` forever.
    let p := j.val - i.val
    have hp_pos : 0 < p := by omega
    let idx (k : ℕ) : ℕ :=
      if k ≤ i.val then k else i.val + 1 + (k - (i.val + 1)) % p
    have hidx_lt : ∀ k, idx k < L := by
      intro k
      simp only [idx]
      split_ifs with hk
      · omega
      · have hmod := Nat.mod_lt (k - (i.val + 1)) hp_pos
        omega
    have hidx_step : ∀ k,
        (idx k < j.val ∧ idx (k + 1) = idx k + 1) ∨
        (idx k = j.val ∧ idx (k + 1) = i.val + 1) := by
      intro k
      by_cases hk : k ≤ i.val
      · left
        have h1 : idx k = k := by simp [idx, hk]
        have h2 : idx (k + 1) = k + 1 := by
          by_cases hk1 : k + 1 ≤ i.val
          · simp [idx, hk1]
          · have hki : k = i.val := by omega
            simp [idx, hki]
        omega
      · have h1 : idx k = i.val + 1 + (k - (i.val + 1)) % p := by simp [idx, hk]
        have h2 : idx (k + 1) = i.val + 1 + (k + 1 - (i.val + 1)) % p := by
          have hk1 : ¬k + 1 ≤ i.val := by omega
          simp [idx, hk1]
        have hsub : k + 1 - (i.val + 1) = (k - (i.val + 1)) + 1 := by omega
        have hmod := Nat.mod_lt (k - (i.val + 1)) hp_pos
        by_cases hwrap : (k - (i.val + 1)) % p + 1 < p
        · left
          have hmod1 : ((k - (i.val + 1)) + 1) % p = (k - (i.val + 1)) % p + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
            exact Nat.mod_eq_of_lt hwrap
          rw [h1, h2, hsub, hmod1]
          omega
        · right
          have hlast : (k - (i.val + 1)) % p + 1 = p := by omega
          have hmod1 : ((k - (i.val + 1)) + 1) % p = 0 := by
            by_cases hp1 : p = 1
            · simp [hp1, Nat.mod_one]
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega), hlast, Nat.mod_self]
          rw [h1, h2, hsub, hmod1]
          omega
    let ρ : ℕ → Pos := fun k => h[idx k]'(by have := hidx_lt k; omega)
    -- Step invariant along `ρ`: consistency, FM memory state, and leaf-bit memory match `idx k`.
    have hinv : ∀ k : ℕ,
        G.IsConsistentHistory₁ fm.toStrategy (GameArena.playPrefix ρ k) ∧
        fm.memAfter fm.init (GameArena.playPrefix ρ k) = qAt ⟨idx k, hidx_lt k⟩ ∧
        (runMem G.toTransitionSystem τ (GameArena.playPrefix ρ k)).2.2 =
          mAt ⟨idx k, hidx_lt k⟩ := by
      intro k
      induction k with
      | zero =>
        have hidx0 : idx 0 = 0 := by simp [idx]
        have htk1 : h.take 1 = [ρ 0] := by
          rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append]
          simp [ρ, hidx0]
        have hpre0 : GameArena.playPrefix ρ 0 = h.take 1 := by
          rw [GameArena.playPrefix_zero, htk1]
        have hcons0 : G.IsConsistentHistory₁ fm.toStrategy (h.take 1) :=
          ⟨hcons.1.of_prefix (List.take_prefix 1 h) (by simp [hcons.1.ne_nil]),
            fun t ht => by simp [List.length_take] at ht⟩
        rw [hpre0]
        refine ⟨hcons0, ?_, ?_⟩
        · simp [qAt, hidx0]
        · simp [mAt, hidx0]
      | succ k ih =>
        obtain ⟨hck, hqk, hmk⟩ := ih
        have hpre_succ : GameArena.playPrefix ρ (k + 1) =
            GameArena.playPrefix ρ k ++ [ρ (k + 1)] := GameArena.playPrefix_succ ρ k
        -- Helper to advance one step from any `r < L - 1` along `h` when `(last, q, m)` match `r`.
        have hadv : ∀ (r : Fin L) (hr : r.val + 1 < L),
            (GameArena.playPrefix ρ k).getLast (GameArena.playPrefix_ne_nil ρ k) =
              h[r.val]'(by omega) →
            fm.memAfter fm.init (GameArena.playPrefix ρ k) = qAt r →
            (runMem G.toTransitionSystem τ (GameArena.playPrefix ρ k)).2.2 = mAt r →
            ρ (k + 1) = h[r.val + 1]'(by omega) →
            G.IsConsistentHistory₁ fm.toStrategy (GameArena.playPrefix ρ (k + 1)) ∧
            fm.memAfter fm.init (GameArena.playPrefix ρ (k + 1)) = qAt ⟨r.val + 1, hr⟩ ∧
            (runMem G.toTransitionSystem τ (GameArena.playPrefix ρ (k + 1))).2.2 =
              mAt ⟨r.val + 1, hr⟩ := by
          intro r hr hlast_r hq_r hm_r hnext_r
          obtain ⟨a₂, ha₂⟩ := hcons.2 r.val (by omega)
          have hlast_tk : (h.take (r.val + 1)).getLast (by simp [hcons.1.ne_nil]) =
              h[r.val]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_take, List.length_take,
              Nat.min_eq_left (show r.val + 1 ≤ h.length by omega), Nat.add_sub_cancel]
          have hact_eq : fm.toStrategy ⟨GameArena.playPrefix ρ k, hck.1⟩ =
              fm.toStrategy ⟨h.take (r.val + 1), hcons.1.of_prefix (List.take_prefix _ _)
                (by simp [hcons.1.ne_nil])⟩ := by
            simp only [FiniteMemoryStrategy.toStrategy, hlast_r, hq_r, qAt, hlast_tk]
          have htrans : G.trans
              ((GameArena.playPrefix ρ k).getLast (GameArena.playPrefix_ne_nil ρ k))
              (fm.toStrategy ⟨GameArena.playPrefix ρ k, hck.1⟩) a₂ = ρ (k + 1) := by
            rw [hlast_r, hact_eq, hnext_r]
            exact ha₂
          have hck1 : G.IsConsistentHistory₁ fm.toStrategy (GameArena.playPrefix ρ (k + 1)) := by
            rw [hpre_succ, ← htrans]
            exact hck.append_trans a₂
          have htk_succ : h.take (r.val + 1 + 1) =
              h.take (r.val + 1) ++ [h[r.val + 1]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          refine ⟨hck1, ?_, ?_⟩
          · rw [hpre_succ, FiniteMemoryStrategy.memAfter_append_singleton, hq_r, hnext_r]
            simp only [qAt, htk_succ, FiniteMemoryStrategy.memAfter_append_singleton]
          · rw [hpre_succ, runMem_append_singleton, hm_r, hnext_r]
            simp only [mAt, htk_succ, runMem_append_singleton]
        rcases hidx_step k with ⟨hidx_lt_j, hnext_eq⟩ | ⟨hidx_eq_j, hnext_eq⟩
        · have hr_lt : idx k + 1 < L := by omega
          have hstep := hadv ⟨idx k, hidx_lt k⟩ hr_lt
            (by rw [GameArena.getLast_playPrefix]) hqk hmk
            (by simp [ρ, hnext_eq])
          simpa only [hnext_eq] using hstep
        · have hr_lt : i.val + 1 < L := by omega
          have hlast_i : (GameArena.playPrefix ρ k).getLast (GameArena.playPrefix_ne_nil ρ k) =
              h[i.val]'(by omega) := by
            rw [GameArena.getLast_playPrefix]
            simp only [ρ, hidx_eq_j]
            exact hpos_ij.symm
          have hq_i : fm.memAfter fm.init (GameArena.playPrefix ρ k) = qAt i := by
            rw [hqk]
            have : (⟨idx k, hidx_lt k⟩ : Fin L) = j := Fin.ext hidx_eq_j
            rw [this, hq_ij]
          have hm_i : (runMem G.toTransitionSystem τ (GameArena.playPrefix ρ k)).2.2 = mAt i := by
            rw [hmk]
            have : (⟨idx k, hidx_lt k⟩ : Fin L) = j := Fin.ext hidx_eq_j
            rw [this, hm_ij]
          have hstep := hadv i hr_lt hlast_i hq_i hm_i (by simp [ρ, hnext_eq])
          simpa only [hnext_eq] using hstep
    -- Hence `ρ ∈ G.outcomes₁ fm.toStrategy ∩ G.playsFrom v₀`.
    have hρ_play : G.IsPlay ρ := by
      intro k
      have hch := (hinv (k + 1)).1.1.isStepChain
      have hstep := (IsStepChain.iff_forall_getElem.mp hch).2 k (by simp)
      simpa only [GameArena.toTransitionSystem_trans, GameArena.getElem_playPrefix] using hstep
    have hρ_mem : ρ ∈ G.outcomes₁ fm.toStrategy ∩ G.playsFrom v₀ := by
      refine ⟨⟨hρ_play, fun k => (hinv k).1⟩, hρ_play, ?_⟩
      have hidx0 : idx 0 = 0 := by simp [idx]
      have h0 : ρ 0 = h[0]'(by omega) := by simp [ρ, hidx0]
      rw [h0]
      cases h with
      | nil => simp at hhead
      | cons a as => simpa using hhead
    obtain ⟨k, hk⟩ := exists_playPrefix_mem_leaves_of_isPrefix G fm.toStrategy v₀ hfin hpref hρ_mem
    have hsem : GameArena.playPrefix ρ k ∈ arenaPathSemantics G τ := hleaves hk
    have hpath_k := pathSemantics_subset_paths G.toTransitionSystem τ hsem
    have hev_k : everMem τ (runMem G.toTransitionSystem τ (GameArena.playPrefix ρ k)).2.2 = true :=
      (runMem_length_and_ever G.toTransitionSystem τ _).2.symm.trans
        ((runMem_iff_pathSemantics G.toTransitionSystem τ _ hpath_k).2.mpr
          ⟨_, List.prefix_rfl, hsem⟩)
    rw [(hinv k).2.2, hev_false ⟨idx k, hidx_lt k⟩] at hev_k
    exact Bool.noConfusion hev_k
  · intro hall
    -- Cut `stratSTree₁ G fm.toStrategy v₀` at the first prefix in `arenaPathSemantics G τ`.
    let T : STree Pos :=
      { root := v₀
        suffixes := {u | (v₀ :: u) ∈ (stratSTree₁ G fm.toStrategy v₀).words ∧
          ∀ w', w' <+: v₀ :: u → w' ≠ v₀ :: u → w' ∉ arenaPathSemantics G τ}
        nil_mem := by
          refine ⟨by simpa [stratSTree₁_root] using (stratSTree₁ G fm.toStrategy v₀).root_mem_words,
            fun w' hpr hne_eq hmem => ?_⟩
          have hw'ne : w' ≠ [] := (pathSemantics_subset_paths G.toTransitionSystem τ hmem).ne_nil
          obtain ⟨r, hr⟩ := hpr
          cases w' with
          | nil => exact (hw'ne rfl).elim
          | cons x xs =>
            cases xs with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
              exact hne_eq (by rw [hr.1])
            | cons _ _ => simp at hr
        prefix_closed := by
          intro u ⟨hu, hcut⟩ u' hpref
          have hvpref : (v₀ :: u') <+: (v₀ :: u) := List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
          refine ⟨STree.mem_words_of_prefix hu hvpref (List.cons_ne_nil _ _),
            fun w' hw' hne_u' => ?_⟩
          have hne_u : w' ≠ v₀ :: u := by
            intro heq
            have h1 := hw'.length_le
            have h2 := hvpref.length_le
            exact hne_u' (List.IsPrefix.eq_of_length hw' (by rw [heq] at h1 ⊢; omega))
          exact hcut w' (hw'.trans hvpref) hne_u }
    have hT_words : ∀ w, w ∈ T.words ↔
        w ∈ (stratSTree₁ G fm.toStrategy v₀).words ∧
          ∀ w', w' <+: w → w' ≠ w → w' ∉ arenaPathSemantics G τ := by
      intro w
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · rintro ⟨hw, hcut⟩
        obtain ⟨_, u, rfl⟩ := (mem_stratSTree₁_iff G fm.toStrategy v₀).mp hw
        exact ⟨u, ⟨hw, hcut⟩, rfl⟩
    -- Every word in `T.words` has length `≤ L`.
    have hlen_le : ∀ w ∈ T.words, w.length ≤ L := by
      intro w hw
      by_contra hgt
      have hLlt : L < w.length := by omega
      have hstrat := ((hT_words w).mp hw).1
      obtain ⟨hcons, rest, hw_eq⟩ := (mem_stratSTree₁_iff G fm.toStrategy v₀).mp hstrat
      let h := w.take L
      have hh_len : h.length = L := by simp [h]; omega
      have hh_ne : h ≠ [] := by intro he; rw [he] at hh_len; simp [L] at hh_len
      have hh_cons : G.IsConsistentHistory₁ fm.toStrategy h := by
        refine ⟨hcons.1.of_prefix (List.take_prefix L w) hh_ne, fun t ht => ?_⟩
        rw [hh_len] at ht
        obtain ⟨a₂, ha₂⟩ := hcons.2 t (by omega)
        have htk : h.take (t + 1) = w.take (t + 1) := by
          have hmin : min (t + 1) L = t + 1 := Nat.min_eq_left (by omega)
          simp only [h, List.take_take, hmin]
        have hg1 : h[t]'(by omega) = w[t]'(by omega) := List.getElem_take
        have hg2 : h[t + 1]'(by omega) = w[t + 1]'(by omega) := List.getElem_take
        refine ⟨a₂, ?_⟩
        simpa only [htk, hg1, hg2] using ha₂
      have hh_head : h.head? = some v₀ := by
        have hL_succ : L = Fintype.card Pos * Fintype.card Mem * τ.numLeaves + 1 := rfl
        simp only [h, hw_eq, hL_succ, List.take_succ_cons, List.head?_cons]
      obtain ⟨h', hpr', hmem'⟩ := hall h hh_cons hh_head hh_len
      have hne_w : h' ≠ w := by
        intro heq
        have := hpr'.length_le
        rw [heq, hh_len] at this
        omega
      exact ((hT_words w).mp hw).2 h' (hpr'.trans (List.take_prefix L w)) hne_w hmem'
    have hT_fin : T.IsFinite := by
      by_contra hinf
      obtain ⟨ρ, hρ⟩ := STree.konig_exists_branch hinf
      have := hlen_le (GameArena.playPrefix ρ L) (hρ L)
      rw [GameArena.length_playPrefix] at this
      omega
    have hT_pref : T.IsPrefix (stratSTree₁ G fm.toStrategy v₀) := by
      refine ⟨(stratSTree₁_root G fm.toStrategy v₀).symm, fun w hw => ((hT_words w).mp hw).1,
        fun w hw hnotleaf => ?_⟩
      have hnotsem : w ∉ arenaPathSemantics G τ := by
        have hch_ne : T.children w ≠ ∅ := fun hemp =>
          hnotleaf (STree.mem_leaves_iff_children_empty.mpr ⟨hw, hemp⟩)
        obtain ⟨_, -, hu, a, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hch_ne
        exact ((hT_words (w ++ [a])).mp hu).2 w (List.prefix_append _ _)
          (by intro heq; have := congrArg List.length heq; simp at this)
      ext u
      constructor
      · rintro ⟨_, hu, a, rfl⟩
        exact ⟨((hT_words w).mp hw).1, ((hT_words _).mp hu).1, a, rfl⟩
      · rintro ⟨_, hu, a, rfl⟩
        refine ⟨hw, (hT_words _).mpr ⟨hu, fun w' hw' hne_eq => ?_⟩, a, rfl⟩
        have hw'_pref : w' <+: w := prefix_of_prefix_append_ne hw' hne_eq
        by_cases heq : w' = w
        · subst heq; exact hnotsem
        · exact ((hT_words w).mp hw).2 w' hw'_pref heq
    have hT_leaves : T.leaves ⊆ arenaPathSemantics G τ := by
      intro w hl
      by_contra hnotsem
      obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
      have hw := hl.1
      have hne := STree.ne_nil_of_mem_words hw
      have hstrat := ((hT_words w).mp hw).1
      set u := G.trans (w.getLast hne)
        (fm.toStrategy ⟨w, ((mem_stratSTree₁_iff G fm.toStrategy v₀).mp hstrat).1.1⟩) a₂₀
      have hu_strat : (w ++ [u]) ∈ (stratSTree₁ G fm.toStrategy v₀).words :=
        ((mem_children_stratSTree₁_iff G fm.toStrategy v₀ hstrat).mpr ⟨a₂₀, rfl⟩).2.1
      have hu_T : (w ++ [u]) ∈ T.words := by
        rw [hT_words]
        refine ⟨hu_strat, fun w' hw' hne_eq => ?_⟩
        have hw'_pref : w' <+: w := prefix_of_prefix_append_ne hw' hne_eq
        by_cases heq : w' = w
        · subst heq; exact hnotsem
        · exact ((hT_words w).mp hw).2 w' hw'_pref heq
      have heq := hl.2 (w ++ [u]) hu_T (List.prefix_append _ _)
      have := congrArg List.length heq
      simp at this
    exact ⟨T, ⟨⟨fm.toStrategy, v₀, hT_pref⟩, hT_fin, hT_leaves⟩, hT_pref⟩

end FiniteMemory

end Papers.arxiv_2209_10322
