module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.ParikhCFG

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Papers.arxiv_2212_01301.Lem0

/-!
# Context-Free Languages and Nondeterministic Pushdown Automata (`CFL = NPDA`)

This module proves the classical equivalence `cflFamily = npdaFamily` (via top-down predictive
simulation and the suffix triple-state CFG construction) and deduces that `cflFamily` and
`npdaFamily` are semilinear full trios (used in Corollary `main.tex:461` and Proposition `thm2`
at `main.tex:1110`).

## Main results

- `Papers.arxiv_2212_01301.cflFamily_eq_npdaFamily`: `cflFamily = npdaFamily`.
- `Papers.arxiv_2212_01301.isFullTrio_npdaFamily`,
  `Papers.arxiv_2212_01301.isFullTrio_cflFamily`.
- `Papers.arxiv_2212_01301.isSemilinearFamily_npdaFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata


section CFLNPDA

private lemma npdaConfig_ext {Q Γ : Type} {c₁ c₂ : NPCMConfig Q Γ 0}
    (hs : c₁.state = c₂.state) (hk : c₁.stack = c₂.stack) : c₁ = c₂ := by
  cases c₁; cases c₂; dsimp only at hs hk; subst hs; subst hk
  congr <;> exact funext fun i => i.elim0

private def liftSymAux {α : Type} (g : ContextFreeGrammar α) :
    (s : List (Symbol α g.NT)) → (∀ A, Symbol.nonterminal A ∈ s → A ∈ usedNT g) →
    List (Symbol α { A : g.NT // A ∈ usedNT g } ⊕ Unit)
  | [], _ => []
  | Symbol.terminal a :: s, hs =>
      Sum.inl (Symbol.terminal a) :: liftSymAux g s (fun A hA => hs A (List.mem_cons_of_mem _ hA))
  | Symbol.nonterminal A :: s, hs =>
      Sum.inl (Symbol.nonterminal ⟨A, hs A List.mem_cons_self⟩) ::
        liftSymAux g s (fun B hB => hs B (List.mem_cons_of_mem _ hB))

private def npdaStepsN {Q α Γ : Type} (M : NPDA Q α Γ) :
    ℕ → NPCMConfig Q Γ 0 → List α → NPCMConfig Q Γ 0 → Prop
  | 0, c₁, w, c₂ => w = [] ∧ c₁ = c₂
  | k + 1, c₁, w, c₂ => ∃ inp cₘ w', w = inp.toList ++ w' ∧ M.Step c₁ inp cₘ ∧
      npdaStepsN M k cₘ w' c₂

/-- Every context-free language is accepted by an `NPDA` (top-down predictive simulation). -/
theorem cflFamily_le_npdaFamily : cflFamily ≤ npdaFamily := by
  classical
  rintro α _ L hL
  rcases mem_cflFamily_iff.mp hL with ⟨g, rfl⟩
  let _ : Fintype α := Fintype.ofFinite α
  let NT := { A : g.NT // A ∈ usedNT g }
  let Γ := Symbol α NT ⊕ Unit
  have hlift_unlift : ∀ s hs, (liftSymAux g s hs).map
      (fun | Sum.inl (Symbol.terminal a) => Symbol.terminal a
           | Sum.inl (Symbol.nonterminal A) => Symbol.nonterminal A.1
           | Sum.inr () => Symbol.nonterminal g.initial) = s := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons sym s ih =>
      intro hs
      cases sym with
      | terminal a => simp [liftSymAux, ih]
      | nonterminal A => simp [liftSymAux, ih]
  let initRule : NPCMRule (Fin 3) α Γ 0 :=
    ⟨0, none, Sum.inr (), Fin.elim0, 1,
      [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩), Sum.inr ()], Fin.elim0⟩
  let accRule : NPCMRule (Fin 3) α Γ 0 :=
    ⟨1, none, Sum.inr (), Fin.elim0, 2, [], Fin.elim0⟩
  let termRules : List (NPCMRule (Fin 3) α Γ 0) :=
    (Finset.univ : Finset α).toList.map fun a =>
      ⟨1, some a, Sum.inl (Symbol.terminal a), Fin.elim0, 1, [], Fin.elim0⟩
  let prodRules : List (NPCMRule (Fin 3) α Γ 0) :=
    g.rules.attach.toList.map fun ⟨r, hr⟩ =>
      ⟨1, none, Sum.inl (Symbol.nonterminal ⟨r.input, rule_input_mem_usedNT hr⟩), Fin.elim0, 1,
        liftSymAux g r.output (fun A hA => rule_output_nt_mem_usedNT hr hA), Fin.elim0⟩
  let M : NPDA (Fin 3) α Γ :=
    { revBound := 0
      initStack := Sum.inr ()
      start := 0
      accept := {2}
      rules := initRule :: accRule :: (termRules ++ prodRules) }
  refine mem_npdaFamily_iff.mpr ⟨Fin 3, Γ, inferInstance, inferInstance, M, ?_⟩
  let mkCfg : Fin 3 → List Γ → NPCMConfig (Fin 3) Γ 0 := fun q stk =>
    ⟨q, stk, 0, fun _ => .init, 0⟩
  have hmk_init : M.initConfig = mkCfg 0 [Sum.inr ()] :=
    npdaConfig_ext rfl rfl
  have hstep_of_rule : ∀ {r : NPCMRule (Fin 3) α Γ 0} (hr : r ∈ M.rules) (rest : List Γ),
      M.Step (mkCfg r.src (r.top :: rest)) r.input (mkCfg r.dst (r.push ++ rest)) := by
    intro r hr rest
    refine ⟨r, hr, rest, rfl, rfl, rfl, funext fun i => i.elim0, rfl, rfl, fun i => i.elim0⟩
  -- Forward direction: `PForest` derives `w` ⇒ `M` pops lifted sentential form while reading `w`.
  have hfwd_forest : ∀ {s : List (Symbol α g.NT)}
      (hs : ∀ B, Symbol.nonterminal B ∈ s → B ∈ usedNT g) (f : PForest g s) (rest : List Γ),
      M.Steps (mkCfg 1 (liftSymAux g s hs ++ rest)) f.yield (mkCfg 1 rest) := by
    intro s hs f
    induction f with
    | nil => intro rest; exact .refl _
    | consTerm a f' ih =>
      intro rest
      simp only [liftSymAux, List.cons_append, PForest.yield_consTerm]
      have hr : (⟨1, some a, Sum.inl (Symbol.terminal a), Fin.elim0, 1, [], Fin.elim0⟩ :
          NPCMRule (Fin 3) α Γ 0) ∈ M.rules := by
        simp only [M, List.mem_cons, List.mem_append, termRules, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        right; right; left; exact ⟨a, rfl⟩
      have h1 := hstep_of_rule hr
        (liftSymAux g _ (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ rest)
      simpa using NPCM.Steps.step h1 (ih (fun B hB => hs B (List.mem_cons_of_mem _ hB)) rest)
    | @consNode A rhs s' hr ch f' ihc ihf =>
      intro rest
      simp only [liftSymAux, List.cons_append, PForest.yield_consNode]
      have hrmem : (⟨1, none, Sum.inl (Symbol.nonterminal ⟨A, hs A List.mem_cons_self⟩), Fin.elim0,
          1, liftSymAux g rhs (fun B hB => rule_output_nt_mem_usedNT hr hB), Fin.elim0⟩ :
          NPCMRule (Fin 3) α Γ 0) ∈ M.rules := by
        simp only [M, List.mem_cons, List.mem_append, prodRules, List.mem_map,
          Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
        right; right; right; exact ⟨⟨A, rhs⟩, hr, rfl⟩
      have h1 := hstep_of_rule hrmem
        (liftSymAux g s' (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ rest)
      have h2 := ihc (fun B hB => rule_output_nt_mem_usedNT hr hB)
        (liftSymAux g s' (fun B hB => hs B (List.mem_cons_of_mem _ hB)) ++ rest)
      have h3 := ihf (fun B hB => hs B (List.mem_cons_of_mem _ hB)) rest
      simpa using (NPCM.Steps.step h1 h2).trans h3
  have hfwd_tree : ∀ {A : g.NT} (hA : A ∈ usedNT g) (t : PTree g A) (rest : List Γ),
      M.Steps (mkCfg 1 (Sum.inl (Symbol.nonterminal ⟨A, hA⟩) :: rest)) t.yield (mkCfg 1 rest) := by
    intro A hA t rest
    cases t with
    | @node rhs hr ch =>
      have h := hfwd_forest (s := [Symbol.nonterminal A])
        (fun B hB => by
          simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hB
          exact hB ▸ hA) (.consNode hr ch .nil) rest
      simpa [liftSymAux] using h
  -- Backward direction: map any stack `s ++ [Sum.inr ()]` back to a sentential form.
  let toSym : Γ → Option (Symbol α g.NT)
    | Sum.inl (Symbol.terminal a) => some (Symbol.terminal a)
    | Sum.inl (Symbol.nonterminal A) => some (Symbol.nonterminal A.1)
    | Sum.inr () => none
  have htoSym_lift : ∀ s hs, (liftSymAux g s hs).filterMap toSym = s := by
    intro s; induction s with
    | nil => intro _; rfl
    | cons sym s ih =>
      intro hs; cases sym <;> simp [liftSymAux, toSym, ih]
  have hback : ∀ {c₁ c₂ : NPCMConfig (Fin 3) Γ 0} {w : List α},
      M.Steps c₁ w c₂ → c₂.state = 2 →
      (c₁.state = 1 → ∀ s : List Γ, c₁.stack = s ++ [Sum.inr ()] → (∀ x ∈ s, x ≠ Sum.inr ()) →
        g.Derives (s.filterMap toSym) (w.map Symbol.terminal)) ∧
      (c₁.state = 2 → w = []) := by
    intro c₁ c₂ w h
    induction h with
    | refl c =>
      intro hc2
      exact ⟨fun h1 => (by rw [h1] at hc2; cases hc2), fun _ => rfl⟩
    | @step c₁ cₘ c₂ inp w' h1 _ ih =>
      intro hc2
      obtain ⟨ih1, ih2⟩ := ih hc2
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      simp only [M, List.mem_cons, List.mem_append, termRules, prodRules, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, Finset.mem_attach, true_and, Subtype.exists] at hr
      refine ⟨fun hc1 s hs hclean => ?_, fun hc1 => ?_⟩
      · rcases hr with rfl | rfl | ⟨a, rfl⟩ | ⟨rule, hrmem, rfl⟩
        · rw [hc1] at hsrc; cases hsrc
        · -- `accRule`: `r.top = Sum.inr ()`, so `s = []` and `cₘ.state = 2`.
          have hs0 : s = [] := by
            cases s with
            | nil => rfl
            | cons x xs =>
              rw [hs, List.cons_append] at hstk
              injection hstk with hx _
              dsimp only [accRule] at hx
              exact absurd hx (hclean x List.mem_cons_self)
          subst hs0; subst hinp
          have hw' := ih2 hdst
          simp only [hw', accRule, Option.toList_none, List.append_nil, List.map_nil,
            List.filterMap_nil]
          exact ContextFreeGrammar.Derives.refl _
        · -- `termRules`: `r.top = Sum.inl (.terminal a)`, `r.input = some a`, `r.push = []`.
          cases s with
          | nil => rw [hs, List.nil_append] at hstk; injection hstk with h; cases h
          | cons x xs =>
            rw [hs, List.cons_append] at hstk
            injection hstk with hx hrest; subst hx; subst hinp
            have hclean' : ∀ y ∈ xs, y ≠ Sum.inr () := fun y hy =>
              hclean y (List.mem_cons_of_mem _ hy)
            have hder := ih1 hdst xs
              (by dsimp only at hpush; rw [hpush, List.nil_append, ← hrest]) hclean'
            simpa [toSym] using hder.append_left [Symbol.terminal a]
        · -- `prodRules`: `r.top = Sum.inl (.nonterminal rule.input)`, `r.input = none`.
          cases s with
          | nil => rw [hs, List.nil_append] at hstk; injection hstk with h; cases h
          | cons x xs =>
            rw [hs, List.cons_append] at hstk
            injection hstk with hx hrest; subst hx; subst hinp
            let ls := liftSymAux g rule.output (fun A hA => rule_output_nt_mem_usedNT hrmem hA)
            have hclean_ls : ∀ y ∈ ls, y ≠ Sum.inr () := by
              have : ∀ (u : List (Symbol α g.NT)) (hu),
                  ∀ y ∈ liftSymAux g u hu, y ≠ Sum.inr () := by
                intro u; induction u with
                | nil => intro _ _ hy; simp [liftSymAux] at hy
                | cons sym u ihu =>
                  intro hu y hy
                  cases sym <;> simp only [liftSymAux, List.mem_cons] at hy <;>
                  rcases hy with rfl | hy <;> [simp; exact ihu _ y hy; simp; exact ihu _ y hy]
              exact this rule.output _
            have hclean' : ∀ y ∈ ls ++ xs, y ≠ Sum.inr () := fun y hy =>
              (List.mem_append.mp hy).elim (hclean_ls y)
                (fun hy => hclean y (List.mem_cons_of_mem _ hy))
            have hder := ih1 hdst (ls ++ xs) (by rw [hpush, ← hrest, List.append_assoc]) hclean'
            rw [List.filterMap_append, htoSym_lift] at hder
            have hstep_g : g.Produces (Symbol.nonterminal rule.input :: xs.filterMap toSym)
                (rule.output ++ xs.filterMap toSym) :=
              ⟨rule, hrmem, ContextFreeRule.Rewrites.head _⟩
            simpa [toSym] using hstep_g.trans_derives hder
      · rcases hr with rfl | rfl | ⟨a, rfl⟩ | ⟨rule, hrmem, rfl⟩ <;>
          (rw [hc1] at hsrc; cases hsrc)
  ext w
  rw [NPCM.mem_language_iff, mem_cfg_language_iff_ptree]
  constructor
  · rintro ⟨t, rfl⟩
    have hinit_st : M.Step M.initConfig none
        (mkCfg 1 [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩), Sum.inr ()]) := by
      rw [hmk_init]
      exact hstep_of_rule (r := initRule) (by simp [M]) []
    have hmid := hfwd_tree (initial_mem_usedNT g) t [Sum.inr ()]
    have hacc_st : M.Step (mkCfg 1 [Sum.inr ()]) none (mkCfg 2 []) :=
      hstep_of_rule (r := accRule) (by simp [M]) []
    refine ⟨mkCfg 2 [], ?_, rfl⟩
    have h1 := NPCM.Steps.step hinit_st hmid
    have h2 := h1.trans (NPCM.Steps.step hacc_st (.refl _))
    simpa using h2
  · rintro ⟨c, hst, hacc⟩
    have hc2 : c.state = 2 := hacc
    rw [hmk_init] at hst
    cases hst with
    | refl => cases hc2
    | @step _ cₘ _ inp w' h1 h2 =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      simp only [M, List.mem_cons, List.mem_append, termRules, prodRules, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, Finset.mem_attach, true_and, Subtype.exists] at hr
      rcases hr with rfl | rfl | ⟨a, rfl⟩ | ⟨rule, hrmem, rfl⟩
      · injection hstk with _ hrest; subst hrest; subst hinp
        have hder := (hback h2 hc2).1 hdst
          [Sum.inl (Symbol.nonterminal ⟨g.initial, initial_mem_usedNT g⟩)]
          (by simpa using hpush) (by simp)
        simp only [List.filterMap_cons, toSym, List.filterMap_nil] at hder ⊢
        exact mem_cfg_language_iff_ptree.mp hder
      · cases hsrc
      · cases hsrc
      · cases hsrc

/-- Every `NPDA` language is context-free (`npdaFamily ≤ cflFamily`, via the suffix triple-state
construction). -/
theorem npdaFamily_le_cflFamily : npdaFamily ≤ cflFamily := by
  classical
  rintro α _ L hL
  rcases mem_npdaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype α := Fintype.ofFinite α
  -- Step 1: Convert `M` (final-state acceptance) to `Me` (empty-stack acceptance at `drain`).
  let Q' := Option (Option Q) -- `none` = start₀, `some none` = drain, `some (some q)` = sim q
  let Γ' := Option Γ -- `none` = bottom sentinel, `some γ` = M-stack symbol
  let start₀ : Q' := none
  let drain : Q' := some none
  let sim : Q → Q' := fun q => some (some q)
  let initRuleE : NPCMRule Q' α Γ' 0 :=
    ⟨start₀, none, none, Fin.elim0, sim M.start, [some M.initStack, none], Fin.elim0⟩
  let simRulesE : List (NPCMRule Q' α Γ' 0) :=
    M.rules.map fun r =>
      ⟨sim r.src, r.input, some r.top, Fin.elim0, sim r.dst, r.push.map some, Fin.elim0⟩
  let enterDrainE : List (NPCMRule Q' α Γ' 0) :=
    ((Finset.univ : Finset Q).filter (· ∈ M.accept)).toList.flatMap fun q =>
      (Finset.univ : Finset Γ').toList.map fun x =>
        ⟨sim q, none, x, Fin.elim0, drain, [], Fin.elim0⟩
  let loopDrainE : List (NPCMRule Q' α Γ' 0) :=
    (Finset.univ : Finset Γ').toList.map fun x =>
      ⟨drain, none, x, Fin.elim0, drain, [], Fin.elim0⟩
  let Me : NPDA Q' α Γ' :=
    { revBound := 0
      initStack := none
      start := start₀
      accept := {drain}
      rules := initRuleE :: (simRulesE ++ enterDrainE ++ loopDrainE) }
  let mkE : Q' → List Γ' → NPCMConfig Q' Γ' 0 := fun q s => ⟨q, s, 0, fun _ => .init, 0⟩
  have hMe_equiv : ∀ w : List α,
      w ∈ M.language ↔ Me.Steps (mkE start₀ [none]) w (mkE drain []) := by
    have hdrain : ∀ stk : List Γ', Me.Steps (mkE drain stk) [] (mkE drain []) := by
      intro stk
      induction stk with
      | nil => exact .refl _
      | cons x xs ih =>
        have hr : (⟨drain, none, x, Fin.elim0, drain, [], Fin.elim0⟩ : NPCMRule Q' α Γ' 0) ∈
            Me.rules := by
          simp only [Me, List.mem_cons, List.mem_append, loopDrainE, List.mem_map,
            Finset.mem_toList, Finset.mem_univ, true_and]
          right; right; exact ⟨x, rfl⟩
        exact NPCM.Steps.step
          ⟨_, hr, xs, rfl, rfl, rfl, funext fun i => i.elim0, rfl, rfl, fun i => i.elim0⟩ ih
    have hsim_fwd : ∀ {c₁ c₂ : NPCMConfig Q Γ 0} {w : List α},
        M.Steps c₁ w c₂ →
        Me.Steps (mkE (sim c₁.state) (c₁.stack.map some ++ [none])) w
          (mkE (sim c₂.state) (c₂.stack.map some ++ [none])) := by
      intro c₁ c₂ w h
      induction h with
      | refl _ => exact .refl _
      | @step c₁ cₘ c₂ inp w' h1 _ ih =>
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
        have hrE : (⟨sim r.src, r.input, some r.top, Fin.elim0, sim r.dst, r.push.map some,
            Fin.elim0⟩ : NPCMRule Q' α Γ' 0) ∈ Me.rules := by
          simp only [Me, List.mem_cons, List.mem_append, simRulesE, List.mem_map]
          right; left; left; exact ⟨r, hr, rfl⟩
        have hstepE : Me.Step (mkE (sim c₁.state) (c₁.stack.map some ++ [none])) inp
            (mkE (sim cₘ.state) (cₘ.stack.map some ++ [none])) :=
          ⟨_, hrE, rest.map some ++ [none], by simp [mkE, hsrc], hinp, by simp [mkE, hstk],
            funext fun i => i.elim0, by simp [mkE, hdst], by simp [mkE, hpush, List.append_assoc],
            fun i => i.elim0⟩
        exact .step hstepE ih
    have hsim_back : ∀ {c₁ c₂ : NPCMConfig Q' Γ' 0} {w : List α},
        Me.Steps c₁ w c₂ → c₂.state = drain →
        (∀ q s, c₁.state = sim q → c₁.stack = s.map some ++ [none] →
          ∃ cF : NPCMConfig Q Γ 0,
            M.Steps ⟨q, s, 0, fun _ => .init, 0⟩ w cF ∧ cF.state ∈ M.accept) ∧
        (c₁.state = drain → w = []) := by
      intro c₁ c₂ w h
      induction h with
      | refl c =>
        intro hc2
        exact ⟨fun q _ hq _ => (by rw [hq] at hc2; dsimp only [sim, drain] at hc2; cases hc2),
          fun _ => rfl⟩
      | @step c₁ cₘ c₂ inp w' h1 _ ih =>
        intro hc2
        obtain ⟨ih_sim, ih_dr⟩ := ih hc2
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
        simp only [Me, List.mem_cons, List.mem_append, simRulesE, enterDrainE, loopDrainE,
          List.mem_map, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and] at hr
        refine ⟨fun q s hq hstk_s => ?_, fun hdr => ?_⟩
        · rcases hr with rfl | ((⟨r₀, hr₀, rfl⟩ | ⟨q₀, hq₀_acc, x₀, rfl⟩) | ⟨x₀, rfl⟩)
          · rw [hq] at hsrc; cases hsrc
          · have hqeq : r₀.src = q := by
              rw [hq] at hsrc; exact Option.some.inj (Option.some.inj hsrc)
            cases s with
            | nil => rw [hstk_s] at hstk; injection hstk with h; cases h
            | cons y ys =>
              rw [hstk_s] at hstk
              injection hstk with hy hrest
              have htop : y = r₀.top := Option.some.inj hy
              obtain ⟨cF, hMrest, hFacc⟩ :=
                ih_sim r₀.dst (r₀.push ++ ys) hdst
                  (by dsimp only at hpush; rw [hpush, ← hrest]; simp [List.append_assoc])
              have hstepM : M.Step ⟨q, y :: ys, 0, fun _ => .init, 0⟩ inp
                  ⟨r₀.dst, r₀.push ++ ys, 0, fun _ => .init, 0⟩ :=
                ⟨r₀, hr₀, ys, hqeq, hinp, by simp [htop], funext fun i => i.elim0, rfl, rfl,
                  fun i => i.elim0⟩
              exact ⟨cF, .step hstepM hMrest, hFacc⟩
          · have hqeq : q₀ = q := by
              rw [hq] at hsrc; exact Option.some.inj (Option.some.inj hsrc)
            subst hqeq; subst hinp
            have hw' := ih_dr hdst
            subst hw'
            exact ⟨⟨q₀, s, 0, fun _ => .init, 0⟩, .refl _, hq₀_acc⟩
          · rw [hq] at hsrc; cases hsrc
        · rcases hr with rfl | ((⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, rfl⟩)
          · rw [hdr] at hsrc; simp [drain, initRuleE, start₀] at hsrc
          · rw [hdr] at hsrc; dsimp only [drain, sim] at hsrc; cases hsrc
          · rw [hdr] at hsrc; dsimp only [drain, sim] at hsrc; cases hsrc
          · subst hinp; simpa using ih_dr hdst
    intro w
    rw [NPCM.mem_language_iff]
    constructor
    · rintro ⟨cF, hM, hacc⟩
      have h0 : Me.Step (mkE start₀ [none]) none (mkE (sim M.start) [some M.initStack, none]) :=
        ⟨initRuleE, by simp [Me], [], rfl, rfl, rfl, funext fun i => i.elim0, rfl, rfl,
          fun i => i.elim0⟩
      have h1 := hsim_fwd hM
      have h1' : Me.Steps (mkE (sim M.start) [some M.initStack, none]) w
          (mkE (sim cF.state) (cF.stack.map some ++ [none])) := by
        simpa using h1
      have hne : cF.stack.map some ++ [none] ≠ [] := by simp
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxxs⟩
      have hrE : (⟨sim cF.state, none, x, Fin.elim0, drain, [], Fin.elim0⟩ :
          NPCMRule Q' α Γ' 0) ∈ Me.rules := by
        simp only [Me, List.mem_cons, List.mem_append, enterDrainE, List.mem_flatMap,
          List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        right; left; right; exact ⟨cF.state, hacc, x, rfl⟩
      have h2 : Me.Step (mkE (sim cF.state) (cF.stack.map some ++ [none])) none (mkE drain xs) :=
        ⟨_, hrE, xs, rfl, rfl, hxxs, funext fun i => i.elim0, rfl, rfl, fun i => i.elim0⟩
      have h3 := hdrain xs
      simpa using NPCM.Steps.step h0 (h1'.trans (NPCM.Steps.step h2 h3))
    · intro hMe
      generalize hc1 : mkE start₀ [none] = c₁ at hMe
      generalize hc2 : mkE drain [] = c₂ at hMe
      cases hMe with
      | refl =>
        rw [← hc1] at hc2
        have hst := congrArg NPCMConfig.state hc2
        simp [mkE, start₀, drain] at hst
      | @step _ cₘ _ inp w' h1 h2 =>
        rw [← hc1] at h1; rw [← hc2] at h2
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
        simp only [Me, List.mem_cons, List.mem_append, simRulesE, enterDrainE, loopDrainE,
          List.mem_map, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and] at hr
        rcases hr with rfl | ((⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, rfl⟩)
        · injection hstk with _ hrest; subst hrest; subst hinp
          obtain ⟨cF, hM, hacc⟩ := (hsim_back h2 rfl).1 M.start [M.initStack] hdst
            (by simpa using hpush)
          refine ⟨cF, ?_, hacc⟩
          have hinit : M.initConfig = ⟨M.start, [M.initStack], 0, fun _ => .init, 0⟩ :=
            npdaConfig_ext rfl rfl
          simpa [hinit, initRuleE] using hM
        · simp [mkE, start₀, sim] at hsrc
        · simp [mkE, start₀, sim] at hsrc
        · simp [mkE, start₀, drain] at hsrc
  -- Step 2: Suffix triple-state CFG for `Me`.
  let suffFinset : Finset (List Γ') :=
    insert [] <| Me.rules.toFinset.biUnion fun r =>
      (Finset.range (r.push.length + 1)).image fun k => r.push.drop k
  let Suff := { u : List Γ' // u ∈ suffFinset }
  have hnil_suff : ([] : List Γ') ∈ suffFinset := Finset.mem_insert_self _ _
  have hpush_suff : ∀ r ∈ Me.rules, r.push ∈ suffFinset := by
    intro r hr
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, ?_⟩)
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have htail_suff : ∀ {x : Γ'} {u : List Γ'}, x :: u ∈ suffFinset → u ∈ suffFinset := by
    intro x u hxu
    rcases Finset.mem_insert.mp hxu with hnil | hbi
    · cases hnil
    · rcases Finset.mem_biUnion.mp hbi with ⟨r, hr, himg⟩
      rcases Finset.mem_image.mp himg with ⟨k, hk, hdrop⟩
      have hlt : k < r.push.length := by
        by_contra hge
        have : r.push.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hdrop; cases hdrop
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩)
      refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 := List.cons_getElem_drop_succ (h := hlt)
      rw [hdrop] at h1
      exact (List.cons.inj h1).2
  let NT := (Q' × Γ' × Q') ⊕ (Q' × Suff × Q')
  let rules1 : Finset (ContextFreeRule α NT) :=
    (Me.rules.toFinset ×ˢ (Finset.univ : Finset Q')).attach.image fun ⟨⟨r, q⟩, hmem⟩ =>
      ⟨Sum.inl (r.src, r.top, q),
        r.input.toList.map Symbol.terminal ++
          [Symbol.nonterminal (Sum.inr (r.dst, ⟨r.push, hpush_suff r
            (List.mem_toFinset.mp (Finset.mem_product.mp hmem).1)⟩, q))]⟩
  let rules2 : Finset (ContextFreeRule α NT) :=
    (Finset.univ : Finset Q').image fun q =>
      ⟨Sum.inr (q, ⟨[], hnil_suff⟩, q), []⟩
  let rules3 : Finset (ContextFreeRule α NT) :=
    ((Finset.univ : Finset Q') ×ˢ (Finset.univ : Finset Q') ×ˢ
      (Finset.univ : Finset Q') ×ˢ (Finset.univ : Finset Suff)).biUnion
      fun ⟨p, q₁, q₂, ⟨u, hu⟩⟩ =>
        match u, hu with
        | [], _ => ∅
        | x :: u', hxu =>
            {⟨Sum.inr (p, ⟨x :: u', hxu⟩, q₂),
              [Symbol.nonterminal (Sum.inl (p, x, q₁)),
               Symbol.nonterminal (Sum.inr (q₁, ⟨u', htail_suff hxu⟩, q₂))]⟩}
  let g : ContextFreeGrammar α :=
    { NT := NT
      initial := Sum.inl (start₀, none, drain)
      rules := rules1 ∪ rules2 ∪ rules3 }
  -- Stack-suffix invariance for `Me` (0 counters!).
  have hMe_pop_append : ∀ {p q : Q'} {u v : List Γ'} {w : List α},
      Me.Steps (mkE p u) w (mkE q []) → Me.Steps (mkE p (u ++ v)) w (mkE q v) := by
    intro p q u v w h
    generalize h1 : mkE p u = c₁ at h
    generalize h2 : mkE q [] = c₂ at h
    induction h generalizing p u with
    | refl _ =>
      have heq := h1.trans h2.symm
      have hpq : p = q := congrArg NPCMConfig.state heq
      have hu : u = [] := congrArg NPCMConfig.stack heq
      subst hpq; subst hu; exact .refl _
    | @step c₁ cₘ c₂ inp w' hs _ ih =>
      rcases hs with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      have hcm_eq : cₘ = mkE r.dst (r.push ++ rest) :=
        npdaConfig_ext hdst hpush
      have hstep' : Me.Step (mkE p (u ++ v)) inp (mkE r.dst ((r.push ++ rest) ++ v)) :=
        ⟨r, hr, rest ++ v, by rw [← h1] at hsrc; exact hsrc, hinp,
          by rw [← h1] at hstk; dsimp only [mkE] at hstk ⊢; rw [hstk, List.cons_append],
          funext fun i => i.elim0, rfl, by simp [mkE, List.append_assoc], fun i => i.elim0⟩
      exact .step hstep' (ih hcm_eq.symm h2)
  -- Soundness of CFG: every `PTree` corresponds to an empty-stack run of `Me`.
  let cfgProp : NT → List α → Prop
    | Sum.inl (p, x, q), w => Me.Steps (mkE p [x]) w (mkE q [])
    | Sum.inr (p, u, q), w => Me.Steps (mkE p u.1) w (mkE q [])
  have hcfg_sound : ∀ (n : ℕ) {nt : NT} (t : PTree g nt), t.size ≤ n → cfgProp nt t.yield := by
    intro n
    induction n with
    | zero => intro nt t ht; have := t.size_pos; omega
    | succ n ih =>
      intro nt t ht
      cases t with
      | @node rhs hr ch =>
        simp only [PTree.size_node] at ht
        have hhr : (⟨nt, rhs⟩ : ContextFreeRule α NT) ∈ rules1 ∪ rules2 ∪ rules3 := hr
        change cfgProp nt ch.yield
        clear hr
        simp only [Finset.mem_union] at hhr
        rcases hhr with (hr1 | hr2) | hr3
        · -- `rules1`
          rcases Finset.mem_image.mp hr1 with ⟨⟨⟨r, q⟩, hmem⟩, _, hreq⟩
          have hrM : r ∈ Me.rules := List.mem_toFinset.mp (Finset.mem_product.mp hmem).1
          cases hreq
          dsimp only [cfgProp]
          have h1rule : ∀ (o : Option α)
              (ch' : PForest g (o.toList.map Symbol.terminal ++
                [Symbol.nonterminal (Sum.inr (r.dst, ⟨r.push, hpush_suff r hrM⟩, q))])),
              1 + ch'.size ≤ n + 1 → r.input = o →
              Me.Steps (mkE r.src [r.top]) ch'.yield (mkE q []) := by
            intro o
            cases o with
            | none =>
              intro ch' ht' hri
              match ch', ht' with
              | .consNode hr' ch' .nil, ht' =>
                change 1 + (PForest.consNode hr' ch' PForest.nil).size ≤ n + 1 at ht'
                simp only [PForest.size_consNode, PForest.size_nil] at ht'
                have hrun : Me.Steps (mkE r.dst r.push) (PTree.node hr' ch').yield (mkE q []) :=
                  ih (.node hr' ch') (by simp; omega)
                have hst : Me.Step (mkE r.src [r.top]) none (mkE r.dst r.push) :=
                  ⟨r, hrM, [], rfl, hri, rfl, funext fun i => i.elim0, rfl, by simp [mkE],
                    fun i => i.elim0⟩
                simpa using NPCM.Steps.step hst hrun
            | some a =>
              intro ch' ht' hri
              match ch', ht' with
              | .consTerm _ (.consNode hr' ch' .nil), ht' =>
                change 1 + (PForest.consTerm a (PForest.consNode hr' ch' PForest.nil)).size ≤ n + 1
                  at ht'
                simp only [PForest.size_consTerm, PForest.size_consNode, PForest.size_nil] at ht'
                have hrun : Me.Steps (mkE r.dst r.push) (PTree.node hr' ch').yield (mkE q []) :=
                  ih (.node hr' ch') (by simp; omega)
                have hst : Me.Step (mkE r.src [r.top]) (some a) (mkE r.dst r.push) :=
                  ⟨r, hrM, [], rfl, hri, rfl, funext fun i => i.elim0, rfl, by simp [mkE],
                    fun i => i.elim0⟩
                simpa using NPCM.Steps.step hst hrun
          exact h1rule r.input ch ht rfl
        · -- `rules2`
          rcases Finset.mem_image.mp hr2 with ⟨q, _, hreq⟩
          cases hreq
          dsimp only [cfgProp]
          match ch with
          | .nil => exact .refl _
        · -- `rules3`
          rcases Finset.mem_biUnion.mp hr3 with ⟨⟨p, q₁, q₂, ⟨u, hu⟩⟩, _, hru⟩
          cases u with
          | nil => simp at hru
          | cons x u' =>
            simp only [Finset.mem_singleton] at hru
            cases hru
            dsimp only [cfgProp]
            match ch, ht with
            | .consNode hr1' ch1' (.consNode hr2' ch2' .nil), ht =>
              simp only [PForest.size_consNode, PForest.size_nil] at ht
              have h1 : Me.Steps (mkE p [x]) (PTree.node hr1' ch1').yield (mkE q₁ []) :=
                ih (.node hr1' ch1') (by simp; omega)
              have h2 : Me.Steps (mkE q₁ u') (PTree.node hr2' ch2').yield (mkE q₂ []) :=
                ih (.node hr2' ch2') (by simp; omega)
              have h1' := hMe_pop_append (v := u') h1
              simpa using h1'.trans h2
  -- Completeness of CFG: every empty-stack run of `Me` on `u ∈ Suff` is derived by `g`.
  have hcfg_comp : ∀ {c₁ c₂ : NPCMConfig Q' Γ' 0} {w : List α},
      Me.Steps c₁ w c₂ → c₂.stack = [] →
      (∀ (p q : Q') (x : Γ'), c₁ = mkE p [x] → c₂.state = q →
        g.Derives [Symbol.nonterminal (Sum.inl (p, x, q))] (w.map Symbol.terminal)) ∧
      (∀ (p q : Q') (u : Suff), c₁ = mkE p u.1 → c₂.state = q →
        g.Derives [Symbol.nonterminal (Sum.inr (p, u, q))] (w.map Symbol.terminal)) := by
    have htoN : ∀ {c₁ c₂ w}, Me.Steps c₁ w c₂ → ∃ k, npdaStepsN Me k c₁ w c₂ := by
      intro c₁ c₂ w h
      induction h with
      | refl _ => exact ⟨0, rfl, rfl⟩
      | @step c₁ cₘ c₂ inp w' hs _ ih =>
        obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, inp, cₘ, w', rfl, hs, hk⟩
    have hsplitN : ∀ (k : ℕ) {p q : Q'} {x : Γ'} {u : List Γ'} {w : List α},
        npdaStepsN Me k (mkE p (x :: u)) w (mkE q []) →
        ∃ (k₁ k₂ : ℕ) (q₁ : Q') (w₁ w₂ : List α),
          k₁ + k₂ = k ∧ w = w₁ ++ w₂ ∧
          npdaStepsN Me k₁ (mkE p [x]) w₁ (mkE q₁ []) ∧
          npdaStepsN Me k₂ (mkE q₁ u) w₂ (mkE q []) := by
      have hgen : ∀ (k : ℕ) {p q : Q'} {pre u : List Γ'} {w : List α},
          pre ≠ [] → npdaStepsN Me k (mkE p (pre ++ u)) w (mkE q []) →
          ∃ (k₁ k₂ : ℕ) (q₁ : Q') (w₁ w₂ : List α),
            k₁ + k₂ = k ∧ w = w₁ ++ w₂ ∧
            npdaStepsN Me k₁ (mkE p pre) w₁ (mkE q₁ []) ∧
            npdaStepsN Me k₂ (mkE q₁ u) w₂ (mkE q []) := by
        intro k
        induction k with
        | zero =>
          rintro p q pre u w hne ⟨_, heq⟩
          have hstk := congrArg NPCMConfig.stack heq
          exact absurd (List.append_eq_nil_iff.mp hstk).1 hne
        | succ k ih =>
          rintro p q pre u w hne ⟨inp, cₘ, w', rfl, hs, hrest⟩
          rcases hs with ⟨r, hr, rest, hsrc, hinp, hstk1, _, hdst, hpush, _⟩
          rcases List.exists_cons_of_ne_nil hne with ⟨y, ys, rfl⟩
          simp only [mkE, List.cons_append] at hstk1
          injection hstk1 with hy hrest_eq
          have hstep1 : Me.Step (mkE p (y :: ys)) inp (mkE r.dst (r.push ++ ys)) :=
            ⟨r, hr, ys, hsrc, hinp, by simp [mkE, hy], funext fun i => i.elim0, rfl, rfl,
              fun i => i.elim0⟩
          have hcm_eq : cₘ = mkE r.dst ((r.push ++ ys) ++ u) :=
            npdaConfig_ext hdst (by rw [hpush, ← hrest_eq, List.append_assoc])
          rw [hcm_eq] at hrest
          by_cases hemp : r.push ++ ys = []
          · rw [hemp, List.nil_append] at hrest
            rw [hemp] at hstep1
            exact ⟨1, k, r.dst, inp.toList, w', by omega, rfl,
              ⟨inp, mkE r.dst [], [], by simp, hstep1, rfl, rfl⟩, hrest⟩
          · obtain ⟨k₁, k₂, q₁, w₁, w₂, hk, rfl, h1', h2'⟩ := ih hemp hrest
            exact ⟨k₁ + 1, k₂, q₁, inp.toList ++ w₁, w₂, by omega, by simp [List.append_assoc],
              ⟨inp, mkE r.dst (r.push ++ ys), w₁, rfl, hstep1, h1'⟩, h2'⟩
      intro k p q x u w h; exact hgen k (by simp) h
    have hcompN : ∀ (k : ℕ),
        (∀ (p q : Q') (x : Γ') (w : List α), npdaStepsN Me k (mkE p [x]) w (mkE q []) →
          g.Derives [Symbol.nonterminal (Sum.inl (p, x, q))] (w.map Symbol.terminal)) ∧
        (∀ (p q : Q') (u : Suff) (w : List α), npdaStepsN Me k (mkE p u.1) w (mkE q []) →
          g.Derives [Symbol.nonterminal (Sum.inr (p, u, q))] (w.map Symbol.terminal)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hsing : ∀ (p q : Q') (x : Γ') (w : List α),
            npdaStepsN Me k (mkE p [x]) w (mkE q []) →
            g.Derives [Symbol.nonterminal (Sum.inl (p, x, q))] (w.map Symbol.terminal) := by
          intro p q x w h
          cases k with
          | zero => rcases h with ⟨_, heq⟩; have :=
            congrArg NPCMConfig.stack heq; simp [mkE] at this
          | succ k' =>
            rcases h with ⟨inp, cₘ, w', rfl, hs, hrest⟩
            rcases hs with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
            simp only [mkE] at hsrc hstk
            injection hstk with htop hrest0; subst hrest0; subst hinp; subst hsrc; subst htop
            have hcm_eq : cₘ = mkE r.dst r.push :=
              npdaConfig_ext hdst (by simpa using hpush)
            rw [hcm_eq] at hrest
            have hder_rest := (ih k' (Nat.lt_succ_self k')).2 r.dst q
              ⟨r.push, hpush_suff r hr⟩ w' hrest
            have hr1 : ⟨Sum.inl (r.src, r.top, q),
                r.input.toList.map Symbol.terminal ++
                  [Symbol.nonterminal (Sum.inr (r.dst, ⟨r.push, hpush_suff r hr⟩, q))]⟩ ∈
                g.rules := by
              simp only [g, Finset.mem_union]; left; left
              refine Finset.mem_image.mpr ⟨⟨⟨r, q⟩, Finset.mem_product.mpr
                ⟨List.mem_toFinset.mpr hr, Finset.mem_univ q⟩⟩, Finset.mem_attach _ _, rfl⟩
            have hprod : g.Produces [Symbol.nonterminal (Sum.inl (r.src, r.top, q))]
                (r.input.toList.map Symbol.terminal ++
                  [Symbol.nonterminal (Sum.inr (r.dst, ⟨r.push, hpush_suff r hr⟩, q))]) :=
              ⟨_, hr1, ContextFreeRule.Rewrites.input_output⟩
            simpa [List.map_append] using
              hprod.trans_derives (hder_rest.append_left (r.input.toList.map Symbol.terminal))
        refine ⟨hsing, fun p q ⟨u, hu⟩ w h => ?_⟩
        cases u with
        | nil =>
          cases k with
          | zero =>
            rcases h with ⟨rfl, heq⟩
            have hpq : p = q := congrArg NPCMConfig.state heq; subst hpq
            have hr2 : ⟨Sum.inr (p, ⟨[], hu⟩, p), []⟩ ∈ g.rules := by
              simp only [g, Finset.mem_union]; left; right
              exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
            exact Relation.ReflTransGen.single ⟨_, hr2, ContextFreeRule.Rewrites.input_output⟩
          | succ k' =>
            rcases h with ⟨_, _, _, _, ⟨_, _, _, _, _, hstk, _, _, _, _⟩, _⟩
            simp [mkE] at hstk
        | cons x u' =>
          obtain ⟨k₁, k₂, q₁, w₁, w₂, hk, rfl, h1, h2⟩ := hsplitN k h
          have hk1_pos : 1 ≤ k₁ := by
            cases k₁ with
            | zero => rcases h1 with ⟨_, heq⟩; have :=
              congrArg NPCMConfig.stack heq; simp [mkE] at this
            | succ _ => omega
          have hder1 : g.Derives [Symbol.nonterminal (Sum.inl (p, x, q₁))]
              (w₁.map Symbol.terminal) := by
            by_cases hk2 : k₂ = 0
            · have hk1 : k₁ = k := by omega
              subst hk1; exact hsing p q₁ x w₁ h1
            · exact (ih k₁ (by omega)).1 p q₁ x w₁ h1
          have hder2 : g.Derives [Symbol.nonterminal (Sum.inr (q₁, ⟨u', htail_suff hu⟩, q))]
              (w₂.map Symbol.terminal) :=
            (ih k₂ (by omega)).2 q₁ q ⟨u', htail_suff hu⟩ w₂ h2
          have hr3 : ⟨Sum.inr (p, ⟨x :: u', hu⟩, q),
              [Symbol.nonterminal (Sum.inl (p, x, q₁)),
               Symbol.nonterminal (Sum.inr (q₁, ⟨u', htail_suff hu⟩, q))]⟩ ∈ g.rules := by
            simp only [g, Finset.mem_union]; right
            refine Finset.mem_biUnion.mpr
              ⟨⟨p, q₁, q, ⟨x :: u', hu⟩⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _,
                Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, ?_⟩
            simp
          have hprod : g.Produces [Symbol.nonterminal (Sum.inr (p, ⟨x :: u', hu⟩, q))]
              ([Symbol.nonterminal (Sum.inl (p, x, q₁))] ++
                [Symbol.nonterminal (Sum.inr (q₁, ⟨u', htail_suff hu⟩, q))]) :=
            ⟨_, hr3, ContextFreeRule.Rewrites.input_output⟩
          simpa [List.map_append] using
            hprod.trans_derives ((hder1.append_right _).trans (hder2.append_left _))
    intro c₁ c₂ w h hnil
    obtain ⟨k, hk⟩ := htoN h
    have hc2 : c₂ = mkE c₂.state [] := npdaConfig_ext rfl hnil
    rw [hc2] at hk
    refine ⟨fun p q x h1 h2 => ?_, fun p q u h1 h2 => ?_⟩
    · rw [h1, h2] at hk; exact (hcompN k).1 p q x w hk
    · rw [h1, h2] at hk; exact (hcompN k).2 p q u w hk
  refine mem_cflFamily_iff.mpr ⟨g, ?_⟩
  ext w
  rw [hMe_equiv w, mem_cfg_language_iff_ptree]
  constructor
  · rintro ⟨t, rfl⟩; exact hcfg_sound t.size t le_rfl
  · intro hMe
    exact mem_cfg_language_iff_ptree.mp ((hcfg_comp hMe rfl).1 start₀ drain none rfl rfl)

/-- Classical equivalence `CFL = NPDA` (used in Corollary `main.tex:461` and Proposition `thm2`
at `main.tex:1110`). -/
theorem cflFamily_eq_npdaFamily : cflFamily = npdaFamily :=
  le_antisymm cflFamily_le_npdaFamily npdaFamily_le_cflFamily

/-- `NPDA` is closed under weak-coding preimage. -/
private theorem npda_preimage_weakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {g : Language.Hom β α} (hL : L ∈ npdaFamily.mem α) (hg : IsWeakCoding g) :
    L.preimage g ∈ npdaFamily.mem β := by
  classical
  rcases mem_npdaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype β := Fintype.ofFinite β
  let Γ' := Option Γ
  let Q' := Option Q
  let initR : NPCMRule Q' β Γ' 0 :=
    ⟨none, none, none, Fin.elim0, some M.start, [some M.initStack, none], Fin.elim0⟩
  let liftEps' : List (NPCMRule Q' β Γ' 0) :=
    M.rules.filterMap fun r => match r.input with
      | none => some ⟨some r.src, none, some r.top, Fin.elim0, some r.dst, r.push.map some,
        Fin.elim0⟩
      | some _ => none
  let liftCons' : List (NPCMRule Q' β Γ' 0) :=
    M.rules.flatMap fun r => match r.input with
      | none => []
      | some a => (Finset.univ.filter fun b : β => g [b] = [a]).toList.map fun b =>
          ⟨some r.src, some b, some r.top, Fin.elim0, some r.dst, r.push.map some, Fin.elim0⟩
  let skipErased' : List (NPCMRule Q' β Γ' 0) :=
    (Finset.univ : Finset Q).toList.flatMap fun q =>
      (Finset.univ : Finset Γ').toList.flatMap fun x =>
        (Finset.univ.filter fun b : β => g [b] = []).toList.map fun b =>
          ⟨some q, some b, x, Fin.elim0, some q, [x], Fin.elim0⟩
  let M2 : NPDA Q' β Γ' :=
    { revBound := 0
      initStack := none
      start := none
      accept := some '' M.accept
      rules := initR :: (liftEps' ++ liftCons' ++ skipErased') }
  refine mem_npdaFamily_iff.mpr ⟨Q', Γ', inferInstance, inferInstance, M2, ?_⟩
  let mk2 : Q' → List Γ' → NPCMConfig Q' Γ' 0 := fun q s => ⟨q, s, 0, fun _ => .init, 0⟩
  have hsound : ∀ {c₁ c₂ : NPCMConfig Q' Γ' 0} {w : List β},
      M2.Steps c₁ w c₂ →
      ∀ q s, c₁.state = some q → c₁.stack = s.map some ++ [none] →
      ∃ q' s', c₂.state = some q' ∧ c₂.stack = s'.map some ++ [none] ∧
        M.Steps ⟨q, s, 0, fun _ => .init, 0⟩ (g w) ⟨q', s', 0, fun _ => .init, 0⟩ := by
    intro c₁ c₂ w h
    induction h with
    | refl c =>
      intro q s hq hs
      exact ⟨q, s, hq, hs, by rw [Language.Hom.map_nil]; exact .refl _⟩
    | @step c₁ cₘ c₂ inp w' h1 _ ih =>
      intro q s hq hs
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      simp only [M2, List.mem_cons, List.mem_append, liftEps', liftCons', skipErased',
        List.mem_filterMap, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ((⟨r₀, hr₀, hr1⟩ | ⟨r₀, hr₀, hr1⟩) | ⟨q₀, x₀, b₀, hb0, rfl⟩)
      · rw [hq] at hsrc; cases hsrc
      · cases hri : r₀.input with
        | some a => simp [hri] at hr1
        | none =>
          simp only [hri, Option.some.injEq] at hr1; subst hr1
          dsimp only at hsrc hpush
          have hqeq : r₀.src = q := Option.some.inj (hsrc.trans hq)
          cases s with
          | nil => rw [hs] at hstk; injection hstk with h; cases h
          | cons y ys =>
            rw [hs] at hstk; injection hstk with hy hrest
            have htop : y = r₀.top := Option.some.inj hy
            obtain ⟨q', s', hq', hs', hM⟩ :=
              ih r₀.dst (r₀.push ++ ys) hdst
                (by rw [hpush, ← hrest]; simp [List.append_assoc])
            subst hinp
            have hstM : M.Step ⟨q, y :: ys, 0, fun _ => .init, 0⟩ none
                ⟨r₀.dst, r₀.push ++ ys, 0, fun _ => .init, 0⟩ :=
              ⟨r₀, hr₀, ys, hqeq, hri, by simp [htop], funext fun i => i.elim0, rfl, rfl,
                fun i => i.elim0⟩
            exact ⟨q', s', hq', hs', by simpa using NPCM.Steps.step hstM hM⟩
      · cases hri : r₀.input with
        | none => simp [hri] at hr1
        | some a =>
          simp only [hri, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and] at hr1
          rcases hr1 with ⟨b, hgb, rfl⟩
          dsimp only at hsrc hpush
          have hqeq : r₀.src = q := Option.some.inj (hsrc.trans hq)
          cases s with
          | nil => rw [hs] at hstk; injection hstk with h; cases h
          | cons y ys =>
            rw [hs] at hstk; injection hstk with hy hrest
            have htop : y = r₀.top := Option.some.inj hy
            obtain ⟨q', s', hq', hs', hM⟩ :=
              ih r₀.dst (r₀.push ++ ys) hdst
                (by rw [hpush, ← hrest]; simp [List.append_assoc])
            subst hinp
            have hstM : M.Step ⟨q, y :: ys, 0, fun _ => .init, 0⟩ (some a)
                ⟨r₀.dst, r₀.push ++ ys, 0, fun _ => .init, 0⟩ :=
              ⟨r₀, hr₀, ys, hqeq, hri, by simp [htop], funext fun i => i.elim0, rfl, rfl,
                fun i => i.elim0⟩
            refine ⟨q', s', hq', hs', ?_⟩
            have hgw : g (b :: w') = a :: g w' := by
              rw [Language.Hom.map_cons, hgb]; rfl
            simpa [hgw] using NPCM.Steps.step hstM hM
      · dsimp only at hsrc hstk hpush
        have hqeq : q₀ = q := Option.some.inj (hsrc.trans hq)
        subst hqeq; subst hinp
        obtain ⟨q', s', hq', hs', hM⟩ :=
          ih q₀ s hdst (by rw [hpush, List.singleton_append, ← hstk]; exact hs)
        have hgw : g (b₀ :: w') = g w' := by rw [Language.Hom.map_cons, hb0]; rfl
        exact ⟨q', s', hq', hs', by simpa [hgw] using hM⟩
  have hcomp : ∀ {c₁ c₂ : NPCMConfig Q Γ 0} {w : List β},
      M.Steps c₁ (g w) c₂ →
      M2.Steps (mk2 (some c₁.state) (c₁.stack.map some ++ [none])) w
        (mk2 (some c₂.state) (c₂.stack.map some ++ [none])) := by
    intro c₁ c₂ w hM
    have hskip : ∀ (q : Q) (s : List Γ) (u : List β), g u = [] →
        M2.Steps (mk2 (some q) (s.map some ++ [none])) u (mk2 (some q) (s.map some ++ [none])) := by
      intro q s u
      induction u with
      | nil => intro _; exact .refl _
      | cons b u ih =>
        intro hgu
        rw [Language.Hom.map_cons] at hgu
        obtain ⟨hb, hu⟩ := List.append_eq_nil_iff.mp hgu
        rcases List.exists_cons_of_ne_nil (by simp : s.map some ++ [none] ≠ []) with ⟨x, xs, hxxs⟩
        have hr : (⟨some q, some b, x, Fin.elim0, some q, [x], Fin.elim0⟩ :
            NPCMRule Q' β Γ' 0) ∈ M2.rules := by
          simp only [M2, List.mem_cons, List.mem_append, skipErased', List.mem_flatMap,
            List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
          right; right; exact ⟨q, x, b, hb, rfl⟩
        have hst : M2.Step (mk2 (some q) (s.map some ++ [none])) (some b)
            (mk2 (some q) (s.map some ++ [none])) :=
          ⟨_, hr, xs, rfl, rfl, hxxs, funext fun i => i.elim0, rfl, by simpa [mk2] using hxxs,
            fun i => i.elim0⟩
        simpa using NPCM.Steps.step hst (ih hu)
    have hsplit_a : ∀ (w : List β) (a : α) (u : List α), g w = a :: u →
        ∃ (w₀ w₁ : List β) (b : β), w = w₀ ++ [b] ++ w₁ ∧ g w₀ = [] ∧ g [b] = [a] ∧ g w₁ = u := by
      intro w
      induction w with
      | nil => intro _ _ h; simp at h
      | cons b w ih =>
        intro a u h
        rw [Language.Hom.map_cons] at h
        have hlen := isWeakCoding_iff.mp hg b
        rcases hgb : g [b] with _ | ⟨c, _ | ⟨_, _⟩⟩
        · rw [hgb, List.nil_append] at h
          obtain ⟨w₀, w₁, b', rfl, hw0, hb', hw1⟩ := ih a u h
          refine ⟨b :: w₀, w₁, b', by simp, ?_, hb', hw1⟩
          rw [Language.Hom.map_cons, hgb, hw0]; rfl
        · rw [hgb, List.singleton_append] at h
          injection h with hca hu; subst hca
          exact ⟨[], w, b, rfl, Language.Hom.map_nil g, hgb, hu⟩
        · simp [hgb] at hlen
    generalize hgw : g w = gw at hM
    induction hM generalizing w with
    | refl c => exact hskip c.state c.stack w hgw
    | @step c₁ cₘ c₂ inp gw' hs _ ih =>
      rcases hs with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      cases inp with
      | none =>
        have hr2 : (⟨some r.src, none, some r.top, Fin.elim0, some r.dst, r.push.map some,
            Fin.elim0⟩ : NPCMRule Q' β Γ' 0) ∈ M2.rules := by
          simp only [M2, List.mem_cons, List.mem_append, liftEps', List.mem_filterMap]
          right; left; left; exact ⟨r, hr, by simp [hinp]⟩
        have hst : M2.Step (mk2 (some c₁.state) (c₁.stack.map some ++ [none])) none
            (mk2 (some cₘ.state) (cₘ.stack.map some ++ [none])) :=
          ⟨_, hr2, rest.map some ++ [none], by simp [mk2, hsrc], rfl, by simp [mk2, hstk],
            funext fun i => i.elim0, by simp [mk2, hdst], by simp [mk2, hpush, List.append_assoc],
            fun i => i.elim0⟩
        simpa using NPCM.Steps.step hst (ih (by simpa using hgw))
      | some a =>
        simp only [Option.toList_some, List.singleton_append] at hgw
        obtain ⟨w₀, w₁, b, rfl, hw0, hgb, hw1⟩ := hsplit_a w a gw' hgw
        have h1 := hskip c₁.state c₁.stack w₀ hw0
        have hr2 : (⟨some r.src, some b, some r.top, Fin.elim0, some r.dst, r.push.map some,
            Fin.elim0⟩ : NPCMRule Q' β Γ' 0) ∈ M2.rules := by
          simp only [M2, List.mem_cons, List.mem_append, liftCons', List.mem_flatMap]
          right; left; right
          refine ⟨r, hr, ?_⟩
          simp only [hinp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨b, hgb, rfl⟩
        have hst : M2.Step (mk2 (some c₁.state) (c₁.stack.map some ++ [none])) (some b)
            (mk2 (some cₘ.state) (cₘ.stack.map some ++ [none])) :=
          ⟨_, hr2, rest.map some ++ [none], by simp [mk2, hsrc], rfl, by simp [mk2, hstk],
            funext fun i => i.elim0, by simp [mk2, hdst], by simp [mk2, hpush, List.append_assoc],
            fun i => i.elim0⟩
        have h3 := ih hw1
        simpa [List.append_assoc] using h1.trans (NPCM.Steps.step hst h3)
  ext w
  rw [Language.mem_preimage, NPCM.mem_language_iff, NPCM.mem_language_iff]
  constructor
  · rintro ⟨cF, hM, hacc⟩
    have h0 : M2.Step M2.initConfig none (mk2 (some M.start) [some M.initStack, none]) :=
      ⟨initR, by simp [M2], [], rfl, rfl, rfl, funext fun i => i.elim0, rfl, rfl, fun i => i.elim0⟩
    have h1 := hcomp hM
    have h1' : M2.Steps (mk2 (some M.start) [some M.initStack, none]) w
        (mk2 (some cF.state) (cF.stack.map some ++ [none])) := by
      simpa using h1
    exact ⟨mk2 (some cF.state) (cF.stack.map some ++ [none]),
      by simpa using NPCM.Steps.step h0 h1', ⟨cF.state, hacc, rfl⟩⟩
  · rintro ⟨cF, hM2, ⟨qF, hqF, hstF⟩⟩
    cases hM2 with
    | refl => simp [M2] at hstF
    | @step _ cₘ _ inp w' h1 h2 =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      simp only [M2, List.mem_cons, List.mem_append, liftEps', liftCons', skipErased',
        List.mem_filterMap, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ((⟨r₀, _, hr1⟩ | ⟨r₀, _, hr1⟩) | ⟨_, _, _, _, rfl⟩)
      · injection hstk with _ hrest; subst hrest; subst hinp
        obtain ⟨q', s', hq', _, hM⟩ := hsound h2 M.start [M.initStack] hdst (by simpa using hpush)
        have hqq : q' = qF := Option.some.inj (hq'.symm.trans hstF.symm)
        subst hqq
        have hinit : M.initConfig = ⟨M.start, [M.initStack], 0, fun _ => .init, 0⟩ :=
          npdaConfig_ext rfl rfl
        exact ⟨⟨q', s', 0, fun _ => .init, 0⟩, by simpa [hinit, initR] using hM, hqF⟩
      · cases hri : r₀.input with
        | some a => simp [hri] at hr1
        | none =>
          simp only [hri, Option.some.injEq] at hr1; subst hr1; simp [M2] at hsrc
      · cases hri : r₀.input with
        | none => simp [hri] at hr1
        | some a =>
          simp only [hri, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
            true_and] at hr1
          rcases hr1 with ⟨_, _, rfl⟩; simp [M2] at hsrc
      · simp [M2] at hsrc

/-- `NPDA` is a full trio (via `isFullTrio_of_weakCoding_interReg`). -/
theorem isFullTrio_npdaFamily : IsFullTrio npdaFamily := by
  refine isFullTrio_of_weakCoding_interReg ?_ ?_ ?_
  · intro α β _ _ L g hL hg
    rcases mem_npdaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
    let gOpt : α → Option β := fun a => (g [a]).head?
    have hg_eq : g = Language.Hom.lift (fun a => (gOpt a).toList) := by
      apply DFunLike.ext; intro w
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [Language.Hom.map_cons, Language.Hom.map_cons, ih]
        congr 1
        have hlen := isWeakCoding_iff.mp hg a
        rcases hga : g [a] with _ | ⟨b, _ | ⟨_, _⟩⟩
        · simp [gOpt, hga]
        · simp [gOpt, hga]
        · simp [hga] at hlen
    obtain ⟨M', hM'⟩ := npcm_image_weakCoding M gOpt
    rw [hg_eq]
    exact mem_npdaFamily_iff.mpr ⟨Q, Γ, hQ, hΓ, M', hM'.symm⟩
  · exact fun hL hg => npda_preimage_weakCoding hL hg
  · exact fun hL hR => npda_interReg hL hR

/-- `CFL` is a full trio (immediate from `cflFamily = npdaFamily`). -/
theorem isFullTrio_cflFamily : IsFullTrio cflFamily :=
  cflFamily_eq_npdaFamily.symm ▸ isFullTrio_npdaFamily

/-- `NPDA` is a semilinear family (immediate from `cflFamily = npdaFamily` and Parikh's theorem). -/
theorem isSemilinearFamily_npdaFamily : IsSemilinearFamily npdaFamily :=
  cflFamily_eq_npdaFamily ▸ isSemilinearFamily_cflFamily

end CFLNPDA

end Papers.arxiv_2212_01301

