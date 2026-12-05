module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Core Definitions for Causal Teams and Generalized Causal Teams

Defines causal signatures, assignments, structural equation systems (`CausalEqns`) with
associated directed causal graphs (`Digraph.IsAcyclic`), equivalence up to dummy arguments (`~`),
recursive interventions via well-founded recursion, causal teams, and generalized causal teams.

## Main declarations

- `Papers.arxiv_2201_08750.CausalSignature`, `Papers.arxiv_2201_08750.Assignment`,
  `Papers.arxiv_2201_08750.CausalEqns`, `Papers.arxiv_2201_08750.CausalEqns.causalDigraph`,
  `Papers.arxiv_2201_08750.CausalEqns.IsRecursive`,
  `Papers.arxiv_2201_08750.CausalEqns.Compatible`,
  `Papers.arxiv_2201_08750.CausalEqns.conVars`, `Papers.arxiv_2201_08750.CausalEqns.simFun`,
  `Papers.arxiv_2201_08750.CausalEqns.Similar`, `Papers.arxiv_2201_08750.CausalEqns.conFree`
- `Papers.arxiv_2201_08750.RecCausalState`, `Papers.arxiv_2201_08750.CausalTeam`,
  `Papers.arxiv_2201_08750.GenCausalTeam`, `Papers.arxiv_2201_08750.CausalTeam.toGen`,
  `Papers.arxiv_2201_08750.GenCausalTeam.toCausal`,
  `Papers.arxiv_2201_08750.GenCausalTeam.slice`,
  `Papers.arxiv_2201_08750.GenCausalTeam.IsUniform`
- `Papers.arxiv_2201_08750.IsConsistentAnt`, `Papers.arxiv_2201_08750.interveneAssign`,
  `Papers.arxiv_2201_08750.interveneEqns`, `Papers.arxiv_2201_08750.interveneCausalTeam`,
  `Papers.arxiv_2201_08750.interveneGenCausalTeam`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section : `CausalSignature`.
  - Section , Definitions  & :
    `Assignment`, `CausalEqns`, `CausalTeam`, `CausalTeam.Subteam`, `interveneAssign`,
    `interveneCausalTeam`.
  - Section , Definition : `RecCausalState`, `GenCausalTeam`,
    `GenCausalTeam.teamComp`, `interveneGenCausalTeam`.
  - Section , Definition : `CausalEqns.conVars`,
    `CausalEqns.simFun`, `CausalEqns.Similar`, `GenCausalTeam.slice`, `GenCausalTeam.IsUniform`.

## Formalization Notes

None in the underlying signature, equation-system, or causal-team definitions.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2201_08750

universe u v

/-! ### Causal Signatures and Assignments -/

/-- A finite causal signature `σ = (Dom, Ran)`, consisting of a finite nonempty domain of variables
`Dom` and a finite nonempty range `Ran v` for each variable `v : Dom`. -/
structure CausalSignature where
  /-- Finite nonempty set of variables. -/
  Dom : Type u
  /-- Finite nonempty set of values for each variable. -/
  Ran : Dom → Type v
  /-- Finiteness witness on variables. -/
  fintypeDom : Fintype Dom
  /-- Nonemptiness witness on variables. -/
  nonemptyDom : Nonempty Dom
  /-- Finiteness witness on each variable's range. -/
  fintypeRan : ∀ w : Dom, Fintype (Ran w)
  /-- Nonemptiness witness on each variable's range. -/
  nonemptyRan : ∀ w : Dom, Nonempty (Ran w)

attribute [instance] CausalSignature.fintypeDom CausalSignature.nonemptyDom
  CausalSignature.fintypeRan CausalSignature.nonemptyRan

/-- A valuation assigning to every variable `w : sig.Dom` a value in `sig.Ran w`. -/
abbrev Assignment (sig : CausalSignature.{u, v}) : Type (max u v) :=
  ∀ w : sig.Dom, sig.Ran w

section Eqns
variable {sig : CausalSignature.{u, v}}

/-! ### Structural Equation Systems and Acyclicity -/

/-- A system of structural functions `F` over `sig`, assigning to each endogenous variable
`w ∈ F.endo` a parent set `F.pa w ⊆ Dom \ {w}` and a function `F.fn w : Assignment sig → sig.Ran w`
depending only on `F.pa w`. Off `F.endo`, `pa` and `fn` are normalized to `∅` and
`Classical.arbitrary` so equality captures the mathematical equation system faithfully. -/
@[ext]
structure CausalEqns (sig : CausalSignature.{u, v}) where
  /-- Set of endogenous variables. -/
  endo : Set sig.Dom
  /-- Parent set for each variable (normalized to `∅` off `endo`). -/
  pa : sig.Dom → Set sig.Dom
  /-- No variable is a parent of itself. -/
  self_not_mem_pa : ∀ w, w ∉ pa w
  /-- Exogenous variables have empty normalized parent sets. -/
  pa_exo : ∀ w, w ∉ endo → pa w = ∅
  /-- Structural function associated with each variable. -/
  fn : ∀ w : sig.Dom, Assignment sig → sig.Ran w
  /-- `fn w s` depends only on coordinates in `pa w`. -/
  fn_dep : ∀ w (s t : Assignment sig), (∀ p ∈ pa w, s p = t p) → fn w s = fn w t
  /-- Exogenous variables take a canonical normalized dummy function. -/
  fn_exo : ∀ w, w ∉ endo → ∀ s, fn w s = Classical.arbitrary (sig.Ran w)

namespace CausalEqns

noncomputable instance instFinite (sig : CausalSignature.{u, v}) : Finite (CausalEqns sig) := by
  classical
  refine Finite.of_injective
    (fun F : CausalEqns sig ↦ (F.endo, F.pa, F.fn)) ?_
  intro F G h
  obtain ⟨h1, h23⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  cases F; cases G
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

noncomputable instance instFintype (sig : CausalSignature.{u, v}) : Fintype (CausalEqns sig) :=
  Fintype.ofFinite (CausalEqns sig)

/-- The directed causal graph `G_F` on `sig.Dom` with an arc `p → w` iff `p ∈ F.pa w`. -/
def causalDigraph (F : CausalEqns sig) : Digraph sig.Dom where
  Adj p w := p ∈ F.pa w

lemma causalDigraph_def (F : CausalEqns sig) :
    F.causalDigraph = ⟨fun p w ↦ p ∈ F.pa w⟩ := rfl

@[simp, grind =] theorem causalDigraph_adj (F : CausalEqns sig) (p w : sig.Dom) :
    F.causalDigraph.Adj p w ↔ p ∈ F.pa w := .rfl

/-- `F` is recursive if its directed causal graph `F.causalDigraph` is acyclic. -/
def IsRecursive (F : CausalEqns sig) : Prop :=
  F.causalDigraph.IsAcyclic

lemma isRecursive_def (F : CausalEqns sig) : F.IsRecursive = F.causalDigraph.IsAcyclic := rfl

@[simp, grind =] theorem isRecursive_iff (F : CausalEqns sig) :
    F.IsRecursive ↔ F.causalDigraph.IsAcyclic := .rfl

/-- An assignment `s` is compatible with `F` if `s w = F.fn w s` for every `w ∈ F.endo`. -/
def Compatible (F : CausalEqns sig) (s : Assignment sig) : Prop :=
  ∀ w ∈ F.endo, s w = F.fn w s

lemma compatible_def (F : CausalEqns sig) (s : Assignment sig) :
    F.Compatible s = ∀ w ∈ F.endo, s w = F.fn w s := rfl

@[simp, grind =] theorem compatible_iff (F : CausalEqns sig) (s : Assignment sig) :
    F.Compatible s ↔ ∀ w ∈ F.endo, s w = F.fn w s := .rfl

/-- Set of endogenous variables whose structural equation is constant (`Con(F)`). -/
def conVars (F : CausalEqns sig) : Set sig.Dom :=
  {w ∈ F.endo | ∃ c : sig.Ran w, ∀ s : Assignment sig, F.fn w s = c}

@[simp, grind =] theorem mem_conVars_iff (F : CausalEqns sig) (w : sig.Dom) :
    w ∈ F.conVars ↔ w ∈ F.endo ∧ ∃ c : sig.Ran w, ∀ s : Assignment sig, F.fn w s = c := .rfl

/-- Two structural functions at `w` are equivalent up to dummy arguments (`F_w ~ G_w`). -/
def simFun (F G : CausalEqns sig) (w : sig.Dom) : Prop :=
  ∀ s : Assignment sig, F.fn w s = G.fn w s

@[simp, grind =] theorem simFun_iff (F G : CausalEqns sig) (w : sig.Dom) :
    simFun F G w ↔ ∀ s : Assignment sig, F.fn w s = G.fn w s := .rfl

/-- Equivalence up to dummy arguments agrees with comparing extensions across dummy slices. -/
theorem simFun_iff_dummy (F G : CausalEqns sig) (w : sig.Dom) :
    simFun F G w ↔
      ∀ (s_xy s_xz : Assignment sig),
        (∀ p ∈ F.pa w ∩ G.pa w, s_xy p = s_xz p) → F.fn w s_xy = G.fn w s_xz := by
  classical
  constructor
  · intro h s_xy s_xz hagree
    let m : Assignment sig := fun p ↦ if p ∈ F.pa w then s_xy p else s_xz p
    have hm1 : ∀ p ∈ F.pa w, s_xy p = m p := fun p hp ↦ by simp [m, hp]
    have hm2 : ∀ p ∈ G.pa w, m p = s_xz p := fun p hp ↦ by
      by_cases hfp : p ∈ F.pa w
      · simp [m, hfp, hagree p ⟨hfp, hp⟩]
      · simp [m, hfp]
    rw [F.fn_dep w s_xy m hm1, h m, G.fn_dep w m s_xz hm2]
  · intro h s
    exact h s s fun _ _ ↦ rfl

/-- Equivalence of two structural equation systems up to dummy arguments and constant/exogenous
distinctions (`F ~ G`). -/
def Similar (F G : CausalEqns sig) : Prop :=
  F.endo \ F.conVars = G.endo \ G.conVars ∧ ∀ w ∈ F.endo \ F.conVars, simFun F G w

lemma similar_def (F G : CausalEqns sig) :
    F.Similar G =
      (F.endo \ F.conVars = G.endo \ G.conVars ∧ ∀ w ∈ F.endo \ F.conVars, simFun F G w) := rfl

@[simp, grind =] theorem similar_iff (F G : CausalEqns sig) :
    F.Similar G ↔
      F.endo \ F.conVars = G.endo \ G.conVars ∧ ∀ w ∈ F.endo \ F.conVars, simFun F G w := .rfl

theorem Similar.refl (F : CausalEqns sig) : F.Similar F :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

theorem Similar.symm {F G : CausalEqns sig} (h : F.Similar G) : G.Similar F :=
  ⟨h.1.symm, fun w hw s ↦ (h.2 w (h.1 ▸ hw) s).symm⟩

theorem Similar.trans {F G H : CausalEqns sig} (h1 : F.Similar G) (h2 : G.Similar H) :
    F.Similar H :=
  ⟨h1.1.trans h2.1, fun w hw s ↦ (h1.2 w hw s).trans (h2.2 w (h1.1 ▸ hw) s)⟩

/-- Restriction `F \ X` removing variables in `X` from the endogenous set of `F`. -/
noncomputable def restrictEndo (F : CausalEqns sig) (X : Set sig.Dom) : CausalEqns sig where
  endo := F.endo \ X
  pa w := by
    classical
    exact if w ∈ F.endo \ X then F.pa w else ∅
  self_not_mem_pa w := by
    classical
    split_ifs <;> simp [F.self_not_mem_pa]
  pa_exo w hw := by
    classical
    simp [hw]
  fn w s := by
    classical
    exact if w ∈ F.endo \ X then F.fn w s else Classical.arbitrary (sig.Ran w)
  fn_dep w s t hst := by
    classical
    split_ifs at hst ⊢ with hw
    · exact F.fn_dep w s t hst
    · rfl
  fn_exo w hw s := by
    classical
    simp [hw]

@[simp] theorem restrictEndo_endo (F : CausalEqns sig) (X : Set sig.Dom) :
    (F.restrictEndo X).endo = F.endo \ X := rfl

@[simp] theorem restrictEndo_pa_of_mem {F : CausalEqns sig} {X : Set sig.Dom} {w : sig.Dom}
    (hw : w ∈ F.endo \ X) : (F.restrictEndo X).pa w = F.pa w := by
  simp only [restrictEndo, ite_eq_left_iff]
  intro h
  exact absurd hw h

@[simp] theorem restrictEndo_fn_of_mem {F : CausalEqns sig} {X : Set sig.Dom} {w : sig.Dom}
    (hw : w ∈ F.endo \ X) (s : Assignment sig) : (F.restrictEndo X).fn w s = F.fn w s := by
  simp only [restrictEndo, ite_eq_left_iff]
  intro h
  exact absurd hw h

theorem IsRecursive.restrictEndo {F : CausalEqns sig} (hrec : F.IsRecursive)
    (X : Set sig.Dom) : (F.restrictEndo X).IsRecursive := by
  refine hrec.anti fun p w hadj ↦ ?_
  rw [causalDigraph_adj] at hadj ⊢
  classical
  by_cases hw : w ∈ F.endo \ X
  · simpa [restrictEndo_pa_of_mem hw] using hadj
  · rw [(F.restrictEndo X).pa_exo w hw] at hadj
    exact hadj.elim

@[simp] theorem restrictEndo_conVars (F : CausalEqns sig) (X : Set sig.Dom) :
    (F.restrictEndo X).conVars = F.conVars \ X := by
  ext w
  simp only [mem_conVars_iff, Set.mem_sdiff, restrictEndo_endo]
  constructor
  · rintro ⟨⟨hw_en, hw_nx⟩, c, hc⟩
    exact ⟨⟨hw_en, c, fun s ↦ (restrictEndo_fn_of_mem ⟨hw_en, hw_nx⟩ s) ▸ hc s⟩, hw_nx⟩
  · rintro ⟨⟨hw_en, c, hc⟩, hw_nx⟩
    exact ⟨⟨hw_en, hw_nx⟩, c, fun s ↦ (restrictEndo_fn_of_mem ⟨hw_en, hw_nx⟩ s).symm ▸ hc s⟩

theorem restrictEndo_restrictEndo (F : CausalEqns sig) (X Y : Set sig.Dom) :
    (F.restrictEndo X).restrictEndo Y = F.restrictEndo (X ∪ Y) := by
  ext1
  · simp [Set.sdiff_sdiff]
  · funext w
    classical
    by_cases hw : w ∈ F.endo \ (X ∪ Y)
    · have hwX : w ∈ F.endo \ X := ⟨hw.1, fun hx ↦ hw.2 (Or.inl hx)⟩
      have hwXY : w ∈ (F.restrictEndo X).endo \ Y := ⟨hwX, fun hy ↦ hw.2 (Or.inr hy)⟩
      rw [restrictEndo_pa_of_mem hwXY, restrictEndo_pa_of_mem hwX, restrictEndo_pa_of_mem hw]
    · have hw1 : w ∉ ((F.restrictEndo X).restrictEndo Y).endo := by
        simpa [Set.sdiff_sdiff] using hw
      have hw2 : w ∉ (F.restrictEndo (X ∪ Y)).endo := hw
      rw [CausalEqns.pa_exo _ w hw1, CausalEqns.pa_exo _ w hw2]
  · funext w s
    classical
    by_cases hw : w ∈ F.endo \ (X ∪ Y)
    · have hwX : w ∈ F.endo \ X := ⟨hw.1, fun hx ↦ hw.2 (Or.inl hx)⟩
      have hwXY : w ∈ (F.restrictEndo X).endo \ Y := ⟨hwX, fun hy ↦ hw.2 (Or.inr hy)⟩
      rw [restrictEndo_fn_of_mem hwXY, restrictEndo_fn_of_mem hwX, restrictEndo_fn_of_mem hw]
    · have hw1 : w ∉ ((F.restrictEndo X).restrictEndo Y).endo := by
        simpa [Set.sdiff_sdiff] using hw
      have hw2 : w ∉ (F.restrictEndo (X ∪ Y)).endo := hw
      rw [CausalEqns.fn_exo _ w hw1 s, CausalEqns.fn_exo _ w hw2 s]

/-- The canonical `Con`-free representative `F₀` of `F`, keeping only non-constant endogenous
variables (`F.endo \ F.conVars`). -/
noncomputable def conFree (F : CausalEqns sig) : CausalEqns sig :=
  F.restrictEndo F.conVars

lemma conFree_def (F : CausalEqns sig) : F.conFree = F.restrictEndo F.conVars := rfl

@[simp] theorem conFree_endo (F : CausalEqns sig) :
    F.conFree.endo = F.endo \ F.conVars := rfl

@[simp] theorem conFree_pa_of_mem {F : CausalEqns sig} {w : sig.Dom}
    (hw : w ∈ F.endo \ F.conVars) : F.conFree.pa w = F.pa w :=
  restrictEndo_pa_of_mem hw

@[simp] theorem conFree_fn_of_mem {F : CausalEqns sig} {w : sig.Dom}
    (hw : w ∈ F.endo \ F.conVars) (s : Assignment sig) : F.conFree.fn w s = F.fn w s :=
  restrictEndo_fn_of_mem hw s

@[simp] theorem conFree_conVars (F : CausalEqns sig) : F.conFree.conVars = ∅ := by
  rw [conFree_def, restrictEndo_conVars, Set.sdiff_self]

theorem conFree_similar (F : CausalEqns sig) : F.conFree.Similar F := by
  refine ⟨?_, fun w hw s ↦ ?_⟩
  · ext w
    simp only [Set.mem_sdiff, conFree_endo, mem_conVars_iff, not_and, not_exists, not_forall]
    constructor
    · rintro ⟨⟨hw_en, hw_nc⟩, _⟩
      exact ⟨hw_en, fun _ ↦ hw_nc hw_en⟩
    · rintro ⟨hw_en, hw_nc⟩
      have hnc : ¬ ∃ c : sig.Ran w, ∀ s, F.fn w s = c := fun ⟨c, hc⟩ ↦
        let ⟨s, hs⟩ := hw_nc hw_en c
        hs (hc s)
      have hmem : w ∈ F.endo \ F.conVars := ⟨hw_en, by simp [hnc]⟩
      refine ⟨⟨hw_en, fun _ ↦ hw_nc hw_en⟩, fun _ c ↦ ?_⟩
      obtain ⟨s, hs⟩ := hw_nc hw_en c
      exact ⟨s, fun hfeq ↦ hs (by rwa [conFree, restrictEndo_fn_of_mem hmem] at hfeq)⟩
  · have hw' : w ∈ F.endo \ F.conVars := (Set.mem_sdiff w).mp hw |>.1
    exact restrictEndo_fn_of_mem hw' s

theorem IsRecursive.conFree {F : CausalEqns sig} (hrec : F.IsRecursive) :
    F.conFree.IsRecursive :=
  hrec.restrictEndo F.conVars

theorem conFree_compatible_of_similar {F G : CausalEqns sig} {s : Assignment sig}
    (hsim : F.Similar G) (hcomp : G.Compatible s) : F.conFree.Compatible s := by
  intro w hw
  have hmem : w ∈ F.endo \ F.conVars := hw
  have hmemG : w ∈ G.endo \ G.conVars := hsim.1 ▸ hmem
  rw [conFree, restrictEndo_fn_of_mem hmem, hsim.2 w hmem s]
  exact hcomp w hmemG.1

end CausalEqns

/-! ### Recursive Causal States, Causal Teams, and Generalized Causal Teams -/

/-- A recursive deterministic causal model `(s, F) ∈ SEM` over `sig`: an assignment `s` paired
with a recursive structural equation system `F` compatible with `s`. -/
@[ext]
structure RecCausalState (sig : CausalSignature.{u, v}) where
  /-- Assignment of variable values. -/
  assign : Assignment sig
  /-- Recursive structural equation system. -/
  eqns : CausalEqns sig
  /-- Recursiveness witness on `eqns`. -/
  isRec : eqns.IsRecursive
  /-- Compatibility witness for `assign` with `eqns`. -/
  compat : eqns.Compatible assign

namespace RecCausalState

noncomputable instance instFinite (sig : CausalSignature.{u, v}) :
    Finite (RecCausalState sig) := by
  refine Finite.of_injective (fun st : RecCausalState sig ↦ (st.assign, st.eqns)) ?_
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  cases a; cases b
  simp only at h1 h2
  subst h1; subst h2; rfl

noncomputable instance instFintype (sig : CausalSignature.{u, v}) :
    Fintype (RecCausalState sig) :=
  Fintype.ofFinite (RecCausalState sig)

end RecCausalState

/-- A recursive causal team `T` over `sig`, identifying all empty causal teams `(∅, F)` into a
single canonical `.empty` constructor and requiring nonemptiness and compatibility on
`.ofNonempty`. -/
inductive CausalTeam (sig : CausalSignature.{u, v}) : Type (max u v) where
  /-- The empty causal team `∅`. -/
  | empty : CausalTeam sig
  /-- A nonempty recursive causal team `(T^-, F)`. -/
  | ofNonempty
      (team : Set (Assignment sig))
      (hne : team.Nonempty)
      (eqns : CausalEqns sig)
      (isRec : eqns.IsRecursive)
      (compat : ∀ s ∈ team, eqns.Compatible s) : CausalTeam sig

/-- A recursive generalized causal team `T ⊆ SEM` over `sig`. -/
abbrev GenCausalTeam (sig : CausalSignature.{u, v}) : Type (max u v) :=
  Set (RecCausalState sig)

namespace CausalTeam

noncomputable instance instFinite (sig : CausalSignature.{u, v}) : Finite (CausalTeam sig) := by
  let f : CausalTeam sig → Option (Set (Assignment sig) × CausalEqns sig)
    | .empty => none
    | .ofNonempty t _ eq _ _ => some (t, eq)
  refine Finite.of_injective f ?_
  intro a b hab
  cases a with
  | empty =>
    cases b with
    | empty => rfl
    | ofNonempty => simp [f] at hab
  | ofNonempty ta hna eqa hra hca =>
    cases b with
    | empty => simp [f] at hab
    | ofNonempty tb hnb eqb hrb hcb =>
      simp only [Option.some.injEq, Prod.mk.injEq, f] at hab
      obtain ⟨h1, h2⟩ := hab
      subst h1; subst h2; rfl

noncomputable instance instFintype (sig : CausalSignature.{u, v}) : Fintype (CausalTeam sig) :=
  Fintype.ofFinite (CausalTeam sig)

/-- Singleton causal team `({s}, F)`. -/
def singleton (s : Assignment sig) (F : CausalEqns sig) (hrec : F.IsRecursive)
    (hcomp : F.Compatible s) : CausalTeam sig :=
  .ofNonempty {s} (Set.singleton_nonempty s) F hrec fun _ h ↦ h ▸ hcomp

/-- The team component `T^-` of a causal team `T`. -/
def teamComp : CausalTeam sig → Set (Assignment sig)
  | .empty => ∅
  | .ofNonempty t _ _ _ _ => t

@[simp] theorem teamComp_empty : (.empty : CausalTeam sig).teamComp = ∅ := rfl

@[simp] theorem teamComp_ofNonempty (t : Set (Assignment sig)) (hne : t.Nonempty)
    (eqns : CausalEqns sig) (hrec : eqns.IsRecursive) (hcomp : ∀ s ∈ t, eqns.Compatible s) :
    (CausalTeam.ofNonempty t hne eqns hrec hcomp).teamComp = t := rfl

@[simp] theorem teamComp_singleton (s : Assignment sig) (F : CausalEqns sig)
    (hrec : F.IsRecursive) (hcomp : F.Compatible s) :
    (singleton s F hrec hcomp).teamComp = {s} := rfl

@[simp] theorem teamComp_eq_empty_iff {T : CausalTeam sig} : T.teamComp = ∅ ↔ T = .empty := by
  cases T with
  | empty => simp
  | ofNonempty t hne _ _ _ => simp [hne.ne_empty]

@[simp] theorem nonempty_teamComp_iff {T : CausalTeam sig} :
    T.teamComp.Nonempty ↔ T ≠ .empty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, teamComp_eq_empty_iff]

/-- Construct a causal team from a (possibly empty) compatible set of assignments. -/
noncomputable def mk (t : Set (Assignment sig)) (eqns : CausalEqns sig)
    (hrec : eqns.IsRecursive) (hcomp : ∀ s ∈ t, eqns.Compatible s) : CausalTeam sig :=
  by
    classical
    exact if hne : t.Nonempty then .ofNonempty t hne eqns hrec hcomp else .empty

@[simp] theorem teamComp_mk (t : Set (Assignment sig)) (eqns : CausalEqns sig)
    (hrec : eqns.IsRecursive) (hcomp : ∀ s ∈ t, eqns.Compatible s) :
    (CausalTeam.mk t eqns hrec hcomp).teamComp = t := by
  classical
  by_cases hne : t.Nonempty
  · simp [mk, hne]
  · simp [mk, Set.not_nonempty_iff_eq_empty.mp hne]

@[simp] theorem mk_empty (eqns : CausalEqns sig) (hrec : eqns.IsRecursive)
    (hcomp : ∀ s ∈ (∅ : Set (Assignment sig)), eqns.Compatible s) :
    CausalTeam.mk ∅ eqns hrec hcomp = .empty := by
  classical
  simp [mk]

/-- Causal subteam relation `S ⊆ T`: `∅` is a subteam of any `T`, and `(S^-, G) ⊆ (T^-, F)` iff
`S^- ⊆ T^-` and `G = F`. -/
def Subteam (S T : CausalTeam sig) : Prop :=
  match S, T with
  | .empty, _ => True
  | .ofNonempty _ _ _ _ _, .empty => False
  | .ofNonempty s _ G _ _, .ofNonempty t _ F _ _ => s ⊆ t ∧ G = F

lemma subteam_def (S T : CausalTeam sig) :
    S.Subteam T = match S, T with
      | .empty, _ => True
      | .ofNonempty _ _ _ _ _, .empty => False
      | .ofNonempty s _ G _ _, .ofNonempty t _ F _ _ => s ⊆ t ∧ G = F := rfl

@[simp] theorem empty_subteam (T : CausalTeam sig) : (.empty : CausalTeam sig).Subteam T := by
  cases T <;> trivial

@[simp] theorem subteam_empty_iff {S : CausalTeam sig} : S.Subteam .empty ↔ S = .empty := by
  cases S <;> simp [subteam_def]

@[simp] theorem ofNonempty_subteam_ofNonempty_iff {s t : Set (Assignment sig)}
    {hs : s.Nonempty} {ht : t.Nonempty} {G F : CausalEqns sig}
    {hGr : G.IsRecursive} {hFr : F.IsRecursive}
    {hGc : ∀ a ∈ s, G.Compatible a} {hFc : ∀ a ∈ t, F.Compatible a} :
    (ofNonempty s hs G hGr hGc).Subteam (ofNonempty t ht F hFr hFc) ↔ s ⊆ t ∧ G = F := .rfl

theorem Subteam.refl (T : CausalTeam sig) : T.Subteam T := by
  cases T with
  | empty => trivial
  | ofNonempty => exact ⟨Set.Subset.rfl, rfl⟩

theorem Subteam.trans {R S T : CausalTeam sig} (hRS : R.Subteam S) (hST : S.Subteam T) :
    R.Subteam T := by
  cases R with
  | empty => trivial
  | ofNonempty =>
    cases S with
    | empty => exact hRS.elim
    | ofNonempty =>
      cases T with
      | empty => exact hST.elim
      | ofNonempty => exact ⟨hRS.1.trans hST.1, hRS.2.trans hST.2⟩

theorem Subteam.teamComp_subset {S T : CausalTeam sig} (h : S.Subteam T) :
    S.teamComp ⊆ T.teamComp := by
  cases S with
  | empty => simp
  | ofNonempty =>
    cases T with
    | empty => exact h.elim
    | ofNonempty => exact h.1

/-- The canonical generalized causal team `T^g = {(s, F) | s ∈ T^-}` associated with `T`. -/
def toGen : CausalTeam sig → GenCausalTeam sig
  | .empty => ∅
  | .ofNonempty t _ F _ _ => {st : RecCausalState sig | st.assign ∈ t ∧ st.eqns = F}

@[simp] theorem toGen_empty : (.empty : CausalTeam sig).toGen = ∅ := rfl

@[simp] theorem toGen_singleton (s : Assignment sig) (F : CausalEqns sig)
    (hrec : F.IsRecursive) (hcomp : F.Compatible s) :
    (singleton s F hrec hcomp).toGen = {⟨s, F, hrec, hcomp⟩} := by
  ext st
  simp only [singleton, toGen, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl, heq⟩; exact RecCausalState.ext rfl heq
  · intro h; subst h; exact ⟨rfl, rfl⟩

theorem mem_toGen_ofNonempty {t : Set (Assignment sig)} {hne : t.Nonempty}
    {F : CausalEqns sig} {hrec : F.IsRecursive} {hcomp : ∀ s ∈ t, F.Compatible s}
    {st : RecCausalState sig} :
    st ∈ (ofNonempty t hne F hrec hcomp).toGen ↔ st.assign ∈ t ∧ st.eqns = F := .rfl

@[simp] theorem toGen_mk (t : Set (Assignment sig)) (eqns : CausalEqns sig)
    (hrec : eqns.IsRecursive) (hcomp : ∀ s ∈ t, eqns.Compatible s) :
    (CausalTeam.mk t eqns hrec hcomp).toGen =
      {st : RecCausalState sig | st.assign ∈ t ∧ st.eqns = eqns} := by
  classical
  by_cases hne : t.Nonempty
  · rw [mk, dite_eq_left hne]; rfl
  · have ht : t = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst ht
    simp only [mk_empty, toGen_empty]
    ext st; simp

theorem assign_mem_teamComp_of_mem_toGen {T : CausalTeam sig} {st : RecCausalState sig}
    (h : st ∈ T.toGen) : st.assign ∈ T.teamComp := by
  cases T with
  | empty => simp at h
  | ofNonempty t hne F hrec hcomp => exact h.1

theorem mem_toGen_of_mem_teamComp {T : CausalTeam sig} {s : Assignment sig}
    (hs : s ∈ T.teamComp) :
    ∃ (F : CausalEqns sig) (hrec : F.IsRecursive) (hcomp : F.Compatible s),
      ⟨s, F, hrec, hcomp⟩ ∈ T.toGen := by
  cases T with
  | empty => simp at hs
  | ofNonempty t hne F hrec hcomp => exact ⟨F, hrec, hcomp s hs, hs, rfl⟩

end CausalTeam

namespace GenCausalTeam

/-- The team component `T^- = {s | ∃ F, (s, F) ∈ T}` of a generalized causal team `T`. -/
def teamComp (T : GenCausalTeam sig) : Set (Assignment sig) :=
  RecCausalState.assign '' T

@[simp, grind =] theorem mem_teamComp_iff {T : GenCausalTeam sig} {s : Assignment sig} :
    s ∈ teamComp T ↔ ∃ st ∈ T, st.assign = s := .rfl

@[simp] theorem teamComp_empty : teamComp (∅ : GenCausalTeam sig) = ∅ :=
  Set.image_empty _

@[simp] theorem teamComp_singleton (st : RecCausalState sig) :
    teamComp ({st} : GenCausalTeam sig) = {st.assign} :=
  Set.image_singleton

@[simp] theorem teamComp_union (S T : GenCausalTeam sig) :
    teamComp (S ∪ T) = teamComp S ∪ teamComp T :=
  Set.image_union _ _ _

@[simp] theorem teamComp_toGen (T : CausalTeam sig) : teamComp T.toGen = T.teamComp := by
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    ext s
    simp only [mem_teamComp_iff, CausalTeam.mem_toGen_ofNonempty, CausalTeam.teamComp_ofNonempty]
    exact ⟨fun ⟨st, ⟨hs, _⟩, ha⟩ ↦ ha ▸ hs,
      fun hs ↦ ⟨⟨s, F, hrec, hcomp s hs⟩, ⟨hs, rfl⟩, rfl⟩⟩

theorem teamComp_eq_empty_iff {T : GenCausalTeam sig} : teamComp T = ∅ ↔ T = ∅ :=
  Set.image_eq_empty

/-- The `F`-equivalence slice `T^F = {(s, G) ∈ T | G ~ F}`. -/
def slice (T : GenCausalTeam sig) (F : CausalEqns sig) : GenCausalTeam sig :=
  {st ∈ T | st.eqns.Similar F}

@[simp] theorem mem_slice_iff {T : GenCausalTeam sig} {F : CausalEqns sig}
    {st : RecCausalState sig} :
    st ∈ slice T F ↔ st ∈ T ∧ st.eqns.Similar F := .rfl

@[simp] theorem slice_empty (F : CausalEqns sig) : slice (∅ : GenCausalTeam sig) F = ∅ := by
  ext st; simp only [mem_slice_iff, Set.mem_empty_iff_false, false_and]

@[simp] theorem slice_union (S T : GenCausalTeam sig) (F : CausalEqns sig) :
    slice (S ∪ T) F = slice S F ∪ slice T F := by
  ext st; simp only [Set.mem_union, mem_slice_iff, or_and_right]

/-- A generalized causal team `T` is uniform if `F ~ G` for all `(s, F), (t, G) ∈ T`. -/
def IsUniform (T : GenCausalTeam sig) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a.eqns.Similar b.eqns

lemma isUniform_def (T : GenCausalTeam sig) :
    IsUniform T = ∀ a ∈ T, ∀ b ∈ T, a.eqns.Similar b.eqns := rfl

@[simp] theorem isUniform_empty : IsUniform (∅ : GenCausalTeam sig) := by
  intro a ha; simp at ha

@[simp] theorem isUniform_singleton (st : RecCausalState sig) :
    IsUniform ({st} : GenCausalTeam sig) := by
  intro a ha b hb
  simp only [Set.mem_singleton_iff] at ha hb
  subst ha; subst hb
  exact CausalEqns.Similar.refl _

theorem isUniform_toGen (T : CausalTeam sig) : IsUniform T.toGen := by
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    intro a ha b hb
    rw [CausalTeam.mem_toGen_ofNonempty] at ha hb
    rw [ha.2, hb.2]
    exact CausalEqns.Similar.refl F

theorem isUniform_slice (T : GenCausalTeam sig) (F : CausalEqns sig) :
    IsUniform (slice T F) := by
  intro a ha b hb
  rw [mem_slice_iff] at ha hb
  exact ha.2.trans hb.2.symm

theorem isUniform_iff_exists_slice_eq (T : GenCausalTeam sig) :
    IsUniform T ↔ ∃ F : CausalEqns sig, slice T F = T := by
  constructor
  · intro h
    by_cases hne : T.Nonempty
    · obtain ⟨a, ha⟩ := hne
      refine ⟨a.eqns, ?_⟩
      ext b
      simp only [mem_slice_iff, and_iff_left_iff_imp]
      intro hb
      exact h b hb a ha
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨⟨∅, fun _ ↦ ∅, fun _ h ↦ h, fun _ _ ↦ rfl,
        fun w _ ↦ Classical.arbitrary (sig.Ran w), fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ?_⟩
      simp
  · rintro ⟨F, hF⟩
    rw [← hF]
    exact isUniform_slice T F

/-- Conversion `T^c` of a generalized causal team `T` with constant function component `F`
into a causal team. -/
noncomputable def toCausal (T : GenCausalTeam sig) : CausalTeam sig :=
  @dite _ (T.Nonempty ∧ ∃ F : CausalEqns sig, ∀ st ∈ T, st.eqns = F)
    (Classical.propDecidable _)
    (fun hne ↦
      let st₀ := hne.1.some
      .ofNonempty (teamComp T) (by
        obtain ⟨a, ha⟩ := hne.1
        exact ⟨a.assign, mem_teamComp_iff.mpr ⟨a, ha, rfl⟩⟩)
        st₀.eqns st₀.isRec (fun s hs ↦ by
          obtain ⟨a, ha, rfl⟩ := mem_teamComp_iff.mp hs
          obtain ⟨F, hF⟩ := hne.2
          have h1 : a.eqns = F := hF a ha
          have h2 : st₀.eqns = F := hF st₀ hne.1.some_mem
          have heq : st₀.eqns = a.eqns := h2.trans h1.symm
          intro w hw
          rw [heq]
          exact a.compat w (heq ▸ hw)))
    (fun _ ↦ .empty)

theorem toCausal_of_const {T : GenCausalTeam sig} {F : CausalEqns sig}
    (hconst : ∀ st ∈ T, st.eqns = F) :
    (toCausal T).toGen = T := by
  by_cases hne : T.Nonempty
  · have hcond : T.Nonempty ∧ ∃ G : CausalEqns sig, ∀ st ∈ T, st.eqns = G := ⟨hne, F, hconst⟩
    rw [toCausal, dite_eq_left hcond]
    have hst₀ : hne.some.eqns = F := hconst _ hne.some_mem
    ext a
    rw [CausalTeam.mem_toGen_ofNonempty]
    simp only [mem_teamComp_iff]
    constructor
    · rintro ⟨⟨b, hb, hba⟩, hae⟩
      have hb_eq : b.eqns = F := hconst b hb
      have heq : a = b := by
        ext1
        · exact hba.symm
        · exact hae.trans (hst₀.trans hb_eq.symm)
      exact heq ▸ hb
    · intro ha
      exact ⟨⟨a, ha, rfl⟩, (hconst a ha).trans hst₀.symm⟩
  · have hE : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hE
    simp [toCausal]

theorem toCausal_toGen (T : CausalTeam sig) : toCausal T.toGen = T := by
  cases T with
  | empty => simp [toCausal]
  | ofNonempty t hne F hrec hcomp =>
    have hTne : (CausalTeam.ofNonempty t hne F hrec hcomp).toGen.Nonempty := by
      have ⟨s, hs⟩ := hne
      exact ⟨⟨s, F, hrec, hcomp s hs⟩, (CausalTeam.mem_toGen_ofNonempty).mpr ⟨hs, rfl⟩⟩
    have hconst : ∀ st ∈ (CausalTeam.ofNonempty t hne F hrec hcomp).toGen, st.eqns = F :=
      fun _ hst ↦ hst.2
    have hcond : (CausalTeam.ofNonempty t hne F hrec hcomp).toGen.Nonempty ∧
        ∃ G : CausalEqns sig, ∀ st ∈ (CausalTeam.ofNonempty t hne F hrec hcomp).toGen,
          st.eqns = G := ⟨hTne, F, hconst⟩
    rw [toCausal, dite_eq_left hcond]
    dsimp only
    congr 1
    · rw [teamComp_toGen, CausalTeam.teamComp_ofNonempty]
    · exact hconst _ hTne.some_mem

theorem toGen_subteam_iff {S T : CausalTeam sig} : S.toGen ⊆ T.toGen ↔ S.Subteam T := by
  cases S with
  | empty => simp
  | ofNonempty s hs G hGr hGc =>
    cases T with
    | empty =>
      simp only [CausalTeam.toGen_empty, Set.subset_empty_iff, CausalTeam.subteam_empty_iff]
      constructor
      · intro h
        have ⟨a, ha⟩ := hs
        have hmem : (⟨a, G, hGr, hGc a ha⟩ : RecCausalState sig) ∈
            (CausalTeam.ofNonempty s hs G hGr hGc).toGen :=
          CausalTeam.mem_toGen_ofNonempty.mpr ⟨ha, rfl⟩
        rw [h] at hmem
        simp at hmem
      · intro h; cases h
    | ofNonempty t ht F hFr hFc =>
      rw [CausalTeam.ofNonempty_subteam_ofNonempty_iff]
      constructor
      · intro hsub
        have ⟨a₀, ha₀⟩ := hs
        have hmem₀ : (⟨a₀, G, hGr, hGc a₀ ha₀⟩ : RecCausalState sig) ∈
            (CausalTeam.ofNonempty t ht F hFr hFc).toGen :=
          hsub (CausalTeam.mem_toGen_ofNonempty.mpr ⟨ha₀, rfl⟩)
        have hGF : G = F := (CausalTeam.mem_toGen_ofNonempty.mp hmem₀).2
        refine ⟨fun a ha ↦ ?_, hGF⟩
        have hmem : (⟨a, G, hGr, hGc a ha⟩ : RecCausalState sig) ∈
            (CausalTeam.ofNonempty t ht F hFr hFc).toGen :=
          hsub (CausalTeam.mem_toGen_ofNonempty.mpr ⟨ha, rfl⟩)
        exact (CausalTeam.mem_toGen_ofNonempty.mp hmem).1
      · rintro ⟨hsub, rfl⟩ st hst
        rw [CausalTeam.mem_toGen_ofNonempty] at hst ⊢
        exact ⟨hsub hst.1, hst.2⟩

theorem singleton_subteam_iff {s : Assignment sig} {F : CausalEqns sig}
    {hrec : F.IsRecursive} {hcomp : F.Compatible s} {T : CausalTeam sig} :
    (CausalTeam.singleton s F hrec hcomp).Subteam T ↔
      (⟨s, F, hrec, hcomp⟩ : RecCausalState sig) ∈ T.toGen := by
  rw [← toGen_subteam_iff, CausalTeam.toGen_singleton, Set.singleton_subset_iff]

end GenCausalTeam

end Eqns

/-! ### Interventions -/

section Interventions
variable {sig : CausalSignature.{u, v}}

/-- Consistency of an equality list `X_1 = x_1 ∧ ... ∧ X_n = x_n`: no variable occurs with two
distinct values. -/
def IsConsistentAnt (ant : List (Σ w : sig.Dom, sig.Ran w)) : Prop :=
  ∀ p ∈ ant, ∀ q ∈ ant, (hpq : p.1 = q.1) → hpq ▸ p.2 = q.2

lemma isConsistentAnt_def (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    IsConsistentAnt ant =
      ∀ p ∈ ant, ∀ q ∈ ant, (hpq : p.1 = q.1) → hpq ▸ p.2 = q.2 := rfl

@[simp] theorem isConsistentAnt_nil :
    IsConsistentAnt ([] : List (Σ w : sig.Dom, sig.Ran w)) := by
  intro _ h; cases h

@[simp] theorem isConsistentAnt_singleton (p : Σ w : sig.Dom, sig.Ran w) :
    IsConsistentAnt [p] := by
  intro a ha b hb hab
  simp only [List.mem_singleton] at ha hb
  subst ha; subst hb; rfl

/-- Partial assignment map induced by an intervention antecedent list `ant`. -/
noncomputable def antToMap (ant : List (Σ w : sig.Dom, sig.Ran w)) (w : sig.Dom) :
    Option (sig.Ran w) :=
  by
    classical
    exact (ant.find? fun p ↦ decide (p.1 = w)).map fun p ↦
      if h : p.1 = w then h ▸ p.2 else Classical.arbitrary (sig.Ran w)

@[simp] theorem antToMap_nil (w : sig.Dom) :
    antToMap ([] : List (Σ w : sig.Dom, sig.Ran w)) w = none := by
  simp [antToMap]

theorem antToMap_eq_some_iff {ant : List (Σ w : sig.Dom, sig.Ran w)}
    (hcons : IsConsistentAnt ant) (w : sig.Dom) (x : sig.Ran w) :
    antToMap ant w = some x ↔ ⟨w, x⟩ ∈ ant := by
  classical
  constructor
  · intro h
    simp only [antToMap, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, hpx⟩ := h
    have hmem := List.mem_of_find?_eq_some hp
    have hpw : p.1 = w :=
      let f : (Σ w : sig.Dom, sig.Ran w) → Bool := fun q ↦ decide (q.1 = w)
      of_decide_eq_true (List.find?_some (p := f) hp)
    simp only [hpw, ↓reduceDIte] at hpx
    rcases p with ⟨pw, px⟩
    dsimp at hpw hpx
    subst hpw; subst hpx
    exact hmem
  · intro hmem
    have hsome : (ant.find? fun p ↦ decide (p.1 = w)).isSome := by
      rw [List.find?_isSome]
      exact ⟨⟨w, x⟩, hmem, decide_eq_true rfl⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    have hmemp := List.mem_of_find?_eq_some hp
    have hpw : p.1 = w :=
      let f : (Σ w : sig.Dom, sig.Ran w) → Bool := fun q ↦ decide (q.1 = w)
      of_decide_eq_true (List.find?_some (p := f) hp)
    have hval := hcons p hmemp ⟨w, x⟩ hmem hpw
    simp only [antToMap, hp, Option.map_some, hpw, ↓reduceDIte]
    exact congrArg some hval

theorem antToMap_eq_none_iff (ant : List (Σ w : sig.Dom, sig.Ran w)) (w : sig.Dom) :
    antToMap ant w = none ↔ ∀ p ∈ ant, p.1 ≠ w := by
  classical
  simp only [antToMap, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]

/-- Set of variables occurring in an intervention antecedent `ant`. -/
def antVars (ant : List (Σ w : sig.Dom, sig.Ran w)) : Set sig.Dom :=
  {w | ∃ x : sig.Ran w, ⟨w, x⟩ ∈ ant}

@[simp] theorem mem_antVars_iff {ant : List (Σ w : sig.Dom, sig.Ran w)} {w : sig.Dom} :
    w ∈ antVars ant ↔ ∃ x : sig.Ran w, ⟨w, x⟩ ∈ ant := .rfl

@[simp] theorem antVars_nil :
    antVars ([] : List (Σ w : sig.Dom, sig.Ran w)) = ∅ := by
  ext w; simp

@[simp] theorem antVars_append (xs ys : List (Σ w : sig.Dom, sig.Ran w)) :
    antVars (xs ++ ys) = antVars xs ∪ antVars ys := by
  ext w; simp [exists_or]

theorem antToMap_eq_none_iff_not_mem_antVars (ant : List (Σ w : sig.Dom, sig.Ran w))
    (w : sig.Dom) : antToMap ant w = none ↔ w ∉ antVars ant := by
  rw [antToMap_eq_none_iff, mem_antVars_iff]
  push Not
  exact ⟨fun h x hx ↦ h ⟨w, x⟩ hx rfl, fun h ⟨v, x⟩ hx hvw ↦ h (hvw ▸ x) (by subst hvw; exact hx)⟩

/-- Variable-difference of antecedents `ant₁ \ ant₂`. -/
noncomputable def antDiff (xs ys : List (Σ w : sig.Dom, sig.Ran w)) :
    List (Σ w : sig.Dom, sig.Ran w) :=
  by
    classical
    exact xs.filter fun p ↦ decide (p.1 ∉ ys.map Sigma.fst)

@[simp] theorem mem_antDiff_iff {xs ys : List (Σ w : sig.Dom, sig.Ran w)}
    {p : Σ w : sig.Dom, sig.Ran w} :
    p ∈ antDiff xs ys ↔ p ∈ xs ∧ p.1 ∉ ys.map Sigma.fst := by
  classical
  simp [antDiff]

/-- Well-foundedness of `TransGen F.causalDigraph.Adj` for a recursive `F`. -/
theorem wellFounded_transGen_of_isRecursive {F : CausalEqns sig} (hrec : F.IsRecursive) :
    WellFounded (TransGen F.causalDigraph.Adj) := by
  have : IsTrans sig.Dom (TransGen F.causalDigraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen F.causalDigraph.Adj) := ⟨hrec⟩
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen F.causalDigraph.Adj)

/-- Recursive evaluation of an intervention `intMap` on a single assignment `s` wrt recursive `F`.
-/
noncomputable def interveneAssign (F : CausalEqns sig) (hrec : F.IsRecursive)
    (intMap : ∀ w : sig.Dom, Option (sig.Ran w)) (s : Assignment sig) : Assignment sig :=
  by
    classical
    exact (wellFounded_transGen_of_isRecursive hrec).fix fun w rec ↦
      match intMap w with
      | some x => x
      | none =>
        if w ∈ F.endo then
          F.fn w fun p ↦ if hp : p ∈ F.pa w then rec p (TransGen.single hp) else s p
        else s w

/-- Unfolding recursion equation for `interveneAssign`. -/
theorem interveneAssign_eq (F : CausalEqns sig) (hrec : F.IsRecursive)
    (intMap : ∀ w : sig.Dom, Option (sig.Ran w)) (s : Assignment sig) (w : sig.Dom) :
    interveneAssign F hrec intMap s w =
      match intMap w with
      | some x => x
      | none =>
        by
          classical
          exact if w ∈ F.endo then F.fn w (interveneAssign F hrec intMap s) else s w := by
  classical
  conv_lhs =>
    rw [interveneAssign, WellFounded.fix_eq (wellFounded_transGen_of_isRecursive hrec)]
  cases h : intMap w with
  | some x => rfl
  | none =>
    simp only
    by_cases hw : w ∈ F.endo
    · simp only [hw, ↓reduceIte]
      apply F.fn_dep
      intro p hp
      simp [hp, interveneAssign]
    · simp [hw]

/-- Equation system obtained by intervening on `ant`. -/
noncomputable def interveneEqns (F : CausalEqns sig) (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    CausalEqns sig :=
  F.restrictEndo (antVars ant)

lemma interveneEqns_def (F : CausalEqns sig) (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    interveneEqns F ant = F.restrictEndo (antVars ant) := rfl

@[simp] theorem interveneEqns_endo (F : CausalEqns sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    (interveneEqns F ant).endo = F.endo \ antVars ant := rfl

@[simp] theorem interveneEqns_pa_of_mem {F : CausalEqns sig}
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {w : sig.Dom} (hw : w ∈ F.endo \ antVars ant) :
    (interveneEqns F ant).pa w = F.pa w :=
  CausalEqns.restrictEndo_pa_of_mem hw

@[simp] theorem interveneEqns_fn_of_mem {F : CausalEqns sig}
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {w : sig.Dom} (hw : w ∈ F.endo \ antVars ant)
    (s : Assignment sig) :
    (interveneEqns F ant).fn w s = F.fn w s :=
  CausalEqns.restrictEndo_fn_of_mem hw s

@[simp] theorem interveneEqns_conVars (F : CausalEqns sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    (interveneEqns F ant).conVars = F.conVars \ antVars ant :=
  CausalEqns.restrictEndo_conVars F (antVars ant)

@[simp] theorem interveneEqns_nil (F : CausalEqns sig) :
    interveneEqns F [] = F.restrictEndo ∅ := by
  simp [interveneEqns_def]

theorem isRecursive_interveneEqns {F : CausalEqns sig} (hrec : F.IsRecursive)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) : (interveneEqns F ant).IsRecursive :=
  hrec.restrictEndo (antVars ant)

theorem interveneAssign_compatible (F : CausalEqns sig) (hrec : F.IsRecursive)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (s : Assignment sig) :
    (interveneEqns F ant).Compatible (interveneAssign F hrec (antToMap ant) s) := by
  classical
  intro w hw
  have hnone : antToMap ant w = none :=
    (antToMap_eq_none_iff_not_mem_antVars ant w).mpr hw.2
  rw [interveneAssign_eq, hnone]
  simp only [hw.1, ↓reduceIte]
  exact (CausalEqns.restrictEndo_fn_of_mem hw _).symm

theorem interveneAssign_eq_self_of_compatible {F : CausalEqns sig} (hrec : F.IsRecursive)
    {ant : List (Σ w : sig.Dom, sig.Ran w)} (hcons : IsConsistentAnt ant)
    {s : Assignment sig} (hcomp : F.Compatible s)
    (hs : ∀ p ∈ ant, s p.1 = p.2) :
    interveneAssign F hrec (antToMap ant) s = s := by
  classical
  funext w
  refine (wellFounded_transGen_of_isRecursive hrec).induction (C := fun w ↦
    interveneAssign F hrec (antToMap ant) s w = s w) w fun w ih ↦ ?_
  rw [interveneAssign_eq]
  cases hmap : antToMap ant w with
  | some x =>
    have hmem : ⟨w, x⟩ ∈ ant := (antToMap_eq_some_iff hcons w x).mp hmap
    exact (hs ⟨w, x⟩ hmem).symm
  | none =>
    by_cases hw : w ∈ F.endo
    · simp only [hw, ↓reduceIte]
      have hpa : ∀ p ∈ F.pa w, interveneAssign F hrec (antToMap ant) s p = s p :=
        fun p hp ↦ ih p (TransGen.single hp)
      rw [F.fn_dep w _ s hpa, ← hcomp w hw]
    · simp [hw]

/-- Apply intervention `do(ant)` to a recursive causal state. -/
noncomputable def interveneState (ant : List (Σ w : sig.Dom, sig.Ran w))
    (st : RecCausalState sig) : RecCausalState sig where
  assign := interveneAssign st.eqns st.isRec (antToMap ant) st.assign
  eqns := interveneEqns st.eqns ant
  isRec := isRecursive_interveneEqns st.isRec ant
  compat := interveneAssign_compatible st.eqns st.isRec ant st.assign

@[simp] theorem interveneState_assign (ant : List (Σ w : sig.Dom, sig.Ran w))
    (st : RecCausalState sig) :
    (interveneState ant st).assign =
      interveneAssign st.eqns st.isRec (antToMap ant) st.assign := rfl

@[simp] theorem interveneState_eqns (ant : List (Σ w : sig.Dom, sig.Ran w))
    (st : RecCausalState sig) :
    (interveneState ant st).eqns = interveneEqns st.eqns ant := rfl

/-- Apply intervention `do(ant)` to a causal team `T`. -/
noncomputable def interveneCausalTeam (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    CausalTeam sig → CausalTeam sig
  | .empty => .empty
  | .ofNonempty t hne F hrec _ =>
    .ofNonempty (interveneAssign F hrec (antToMap ant) '' t) (hne.image _)
      (interveneEqns F ant) (isRecursive_interveneEqns hrec ant) (by
        intro s hs
        obtain ⟨s₀, -, rfl⟩ := hs
        exact interveneAssign_compatible F hrec ant s₀)

@[simp] theorem interveneCausalTeam_empty (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    interveneCausalTeam ant (.empty : CausalTeam sig) = .empty := rfl

@[simp] theorem teamComp_interveneCausalTeam (ant : List (Σ w : sig.Dom, sig.Ran w))
    (T : CausalTeam sig) :
    (interveneCausalTeam ant T).teamComp =
      match T with
      | .empty => ∅
      | .ofNonempty t _ F hrec _ => interveneAssign F hrec (antToMap ant) '' t := by
  cases T <;> rfl

/-- Apply intervention `do(ant)` to a generalized causal team `T`. -/
noncomputable def interveneGenCausalTeam (ant : List (Σ w : sig.Dom, sig.Ran w))
    (T : GenCausalTeam sig) : GenCausalTeam sig :=
  interveneState ant '' T

@[simp] theorem mem_interveneGenCausalTeam_iff {ant : List (Σ w : sig.Dom, sig.Ran w)}
    {T : GenCausalTeam sig} {st : RecCausalState sig} :
    st ∈ interveneGenCausalTeam ant T ↔ ∃ st₀ ∈ T, interveneState ant st₀ = st := .rfl

@[simp] theorem interveneGenCausalTeam_empty (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    interveneGenCausalTeam ant (∅ : GenCausalTeam sig) = ∅ :=
  Set.image_empty _

@[simp] theorem interveneGenCausalTeam_union (ant : List (Σ w : sig.Dom, sig.Ran w))
    (S T : GenCausalTeam sig) :
    interveneGenCausalTeam ant (S ∪ T) =
      interveneGenCausalTeam ant S ∪ interveneGenCausalTeam ant T :=
  Set.image_union _ _ _

theorem interveneGenCausalTeam_mono (ant : List (Σ w : sig.Dom, sig.Ran w))
    {S T : GenCausalTeam sig} (h : S ⊆ T) :
    interveneGenCausalTeam ant S ⊆ interveneGenCausalTeam ant T :=
  Set.image_mono h

theorem toGen_interveneCausalTeam (ant : List (Σ w : sig.Dom, sig.Ran w)) (T : CausalTeam sig) :
    (interveneCausalTeam ant T).toGen = interveneGenCausalTeam ant T.toGen := by
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    ext a
    simp only [interveneCausalTeam, CausalTeam.mem_toGen_ofNonempty,
      mem_interveneGenCausalTeam_iff]
    constructor
    · rintro ⟨⟨s₀, hs₀, hassign⟩, heq⟩
      refine ⟨⟨s₀, F, hrec, hcomp s₀ hs₀⟩, ⟨hs₀, rfl⟩, ?_⟩
      exact RecCausalState.ext hassign heq.symm
    · rintro ⟨st₀, hst₀, rfl⟩
      rcases st₀ with ⟨s₀, F₀, hrec₀, hcomp₀⟩
      obtain ⟨hs₀, rfl⟩ := hst₀
      exact ⟨⟨s₀, hs₀, rfl⟩, rfl⟩

theorem interveneCausalTeam_mono (ant : List (Σ w : sig.Dom, sig.Ran w))
    {S T : CausalTeam sig} (h : S.Subteam T) :
    (interveneCausalTeam ant S).Subteam (interveneCausalTeam ant T) := by
  rw [← GenCausalTeam.toGen_subteam_iff, toGen_interveneCausalTeam, toGen_interveneCausalTeam]
  exact interveneGenCausalTeam_mono ant (GenCausalTeam.toGen_subteam_iff.mpr h)

end Interventions

end Papers.arxiv_2201_08750
