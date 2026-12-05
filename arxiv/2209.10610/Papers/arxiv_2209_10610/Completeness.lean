module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10610.LeftHandedKAT

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Relational Completeness of Kozen-Tiuryn Logic $\mathsf{S}$ (Theorem 1)

This module proves **Theorem 1** (`thm:KT-completeness`, `main.tex:183-185`) unconditionally under
standard Lean axioms:

$$\Gamma \vdash_{\mathsf{S}} f \iff \text{Valid}(\Gamma, f).$$

The completeness direction combines:
1. Guarded-string DFAs (`GDFA`), closed under Boolean difference (`GDFA.diff`) and coalesced
   product (`GDFA.coalesce`), with Kleene state elimination (`exists_prog_of_gdfa`) compiling every
   finite `GDFA` back to an `SProg`.
2. Sequent normalization reducing any sequent `Γ ⊢ f` to an alternating normalized sequent
   `r₀ ⇒ 0, p₁, r₁ ⇒ 0, ..., p_n, r_n ⇒ 0 ⊢ 0`.
3. Backward regular guarded-string languages `seqLang` and linear trace models (`traceModel w`)
   showing that validity implies `seqLang = ∅`.
4. Left-handed KAT completeness (`left_handed_kat_completeness`) lifting `seqLang = ∅` back to
   a derivation in $\mathsf{S}$.

## Main definitions

- `Papers.arxiv_2209_10610.GDFA`, `GDFA.diff`, `GDFA.coalesce`
- `Papers.arxiv_2209_10610.normEnv`, `seqLang`, `traceModel`

## Main results

- `Papers.arxiv_2209_10610.exists_prog_of_gdfa`: every finite guarded DFA compiles to an `SProg`.
- `Papers.arxiv_2209_10610.kozen_tiuryn_completeness` (Theorem 1, `thm:KT-completeness`,
  `main.tex:183-185`): `Provable Γ f ↔ Valid.{u} Γ f`.
-/

public section

namespace Papers.arxiv_2209_10610

universe u

/-! ### Guarded DFAs, closure operations, and Kleene state elimination -/

/-- A deterministic finite automaton on guarded strings over `kB` test variables and `kP` program
variables. -/
structure GDFA (kB kP : ℕ) (Q : Type) : Type where
  /-- Initial state. -/
  init : Q
  /-- Deterministic transition on `(atom, program_var)`. -/
  step : Q → At kB → Fin kP → Q
  /-- Final acceptance predicate on `(state, final_atom)`. -/
  accept : Q → At kB → Bool

namespace GDFA

/-- Run a `GDFA` from state `q` along a guarded string `w`. -/
def run {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) : Q → GString kB kP → Q
  | q, ⟨_, []⟩ => q
  | q, ⟨α, (a, β) :: rest⟩ => D.run (D.step q α a) ⟨β, rest⟩

/-- `run` on an empty step list returns the starting state. -/
@[simp] theorem run_nil {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) (q : Q) (α : At kB) :
    D.run q ⟨α, []⟩ = q := by
  simp [run]

/-- `run` on a non-empty step list steps once and recurses. -/
@[simp] theorem run_cons {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) (q : Q) (α : At kB)
    (a : Fin kP) (β : At kB) (rest : List (Fin kP × At kB)) :
    D.run q ⟨α, (a, β) :: rest⟩ = D.run (D.step q α a) ⟨β, rest⟩ := by
  simp [run]

/-- Compositionality of `GDFA.run` under coalesced concatenation. -/
theorem run_concat {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) (q : Q)
    {w₁ w₂ : GString kB kP} (h : w₁.last = w₂.head) :
    D.run q (w₁.concat w₂) = D.run (D.run q w₁) w₂ := by
  rcases w₁ with ⟨α, s₁⟩
  induction s₁ generalizing α q with
  | nil =>
    simp only [GString.last_nil] at h
    have heq : GString.concat ⟨α, []⟩ w₂ = w₂ := GString.ext h (List.nil_append _)
    rw [heq, run_nil]
  | cons p ps ih =>
    rcases p with ⟨a, β⟩
    simp only [GString.last_cons] at h
    have hcat : GString.concat ⟨α, (a, β) :: ps⟩ w₂ = ⟨α, (a, β) :: (ps ++ w₂.steps)⟩ := rfl
    rw [hcat, run_cons, run_cons]
    exact ih (D.step q α a) β h

/-- Language accepted by `D` starting from state `q`. -/
def langFrom {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) (q : Q) : GSLang kB kP :=
  { w | D.accept (D.run q w) w.last = true }

/-- Language accepted by `D` from its initial state. -/
def lang {kB kP : ℕ} {Q : Type} (D : GDFA kB kP Q) : GSLang kB kP :=
  D.langFrom D.init

/-- Product DFA recognizing `D₁.lang \ D₂.lang`. -/
def diff {kB kP : ℕ} {Q₁ Q₂ : Type} (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂) :
    GDFA kB kP (Q₁ × Q₂) where
  init := (D₁.init, D₂.init)
  step := fun p α a ↦ (D₁.step p.1 α a, D₂.step p.2 α a)
  accept := fun p α ↦ D₁.accept p.1 α && !(D₂.accept p.2 α)

private theorem run_diff {kB kP : ℕ} {Q₁ Q₂ : Type} (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂)
    (q₁ : Q₁) (q₂ : Q₂) (w : GString kB kP) :
    (D₁.diff D₂).run (q₁, q₂) w = (D₁.run q₁ w, D₂.run q₂ w) := by
  rcases w with ⟨α, steps⟩
  induction steps generalizing α q₁ q₂ with
  | nil => simp
  | cons s rest ih =>
    rcases s with ⟨a, β⟩
    simp only [run_cons]
    exact ih (D₁.step q₁ α a) (D₂.step q₂ α a) β

/-- Language of `D₁.diff D₂` is the set difference `D₁.lang \ D₂.lang`. -/
theorem diff_lang {kB kP : ℕ} {Q₁ Q₂ : Type} (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂) :
    (D₁.diff D₂).lang = D₁.lang \ D₂.lang := by
  ext w
  simp only [lang, langFrom, Set.mem_sdiff, Set.mem_ofPred_eq]
  change (D₁.diff D₂).accept ((D₁.diff D₂).run (D₁.init, D₂.init) w) w.last = true ↔ _
  rw [run_diff]
  simp only [diff, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simp [h2]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Bool.eq_false_iff.mpr h2⟩⟩

/-- Subset-construction DFA recognizing the coalesced product `D₁.lang ⋄ D₂.lang`. -/
def coalesce {kB kP : ℕ} {Q₁ Q₂ : Type} [DecidableEq Q₂]
    (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂) : GDFA kB kP (Q₁ × Finset Q₂) where
  init := (D₁.init, ∅)
  step := fun p α a ↦
    let active := if D₁.accept p.1 α then insert D₂.init p.2 else p.2
    (D₁.step p.1 α a, active.image (fun q₂ ↦ D₂.step q₂ α a))
  accept := fun p α ↦
    let active := if D₁.accept p.1 α then insert D₂.init p.2 else p.2
    decide (∃ q₂ ∈ active, D₂.accept q₂ α = true)

private theorem coalesce_langFrom {kB kP : ℕ} {Q₁ Q₂ : Type} [DecidableEq Q₂]
    (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂) (q₁ : Q₁) (S₂ : Finset Q₂) (w : GString kB kP) :
    w ∈ (D₁.coalesce D₂).langFrom (q₁, S₂) ↔
      (∃ q₂ ∈ S₂, w ∈ D₂.langFrom q₂) ∨ w ∈ gsCoalesce (D₁.langFrom q₁) D₂.lang := by
  rcases w with ⟨α, steps⟩
  induction steps generalizing α q₁ S₂ with
  | nil =>
    simp only [langFrom, Set.mem_ofPred_eq, run_nil, GString.last_nil, coalesce, decide_eq_true_eq]
    constructor
    · rintro ⟨q₂, hq₂, hacc⟩
      split_ifs at hq₂ with h1
      · rcases Finset.mem_insert.mp hq₂ with rfl | hmem
        · exact Or.inr ⟨⟨α, []⟩, by simpa [langFrom] using h1,
            ⟨α, []⟩, by simpa [lang, langFrom] using hacc, rfl, rfl⟩
        · exact Or.inl ⟨q₂, hmem, hacc⟩
      · exact Or.inl ⟨q₂, hq₂, hacc⟩
    · rintro (⟨q₂, hmem, hacc⟩ | ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩)
      · refine ⟨q₂, ?_, hacc⟩
        split_ifs
        · exact Finset.mem_insert_of_mem hmem
        · exact hmem
      · have hs : w₁.steps ++ w₂.steps = [] := congrArg GString.steps hcat.symm
        rcases List.append_eq_nil_iff.mp hs with ⟨hs₁, hs₂⟩
        have hh₁ : w₁.head = α := congrArg GString.head hcat.symm
        have hw₁eq : w₁ = ⟨α, []⟩ := GString.ext hh₁ hs₁
        subst hw₁eq
        simp only [GString.last_nil] at h12
        have hw₂eq : w₂ = ⟨α, []⟩ := GString.ext h12.symm hs₂
        subst hw₂eq
        simp only [lang, langFrom, Set.mem_ofPred_eq, run_nil, GString.last_nil] at hw₁ hw₂
        refine ⟨D₂.init, ?_, hw₂⟩
        simp [hw₁]
  | cons step rest ih =>
    rcases step with ⟨a, β⟩
    have hlhs : GString.mk α ((a, β) :: rest) ∈ (D₁.coalesce D₂).langFrom (q₁, S₂) ↔
        GString.mk β rest ∈ (D₁.coalesce D₂).langFrom ((D₁.coalesce D₂).step (q₁, S₂) α a) := by
      simp only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons]
    rw [hlhs, ih]
    simp only [coalesce, Finset.mem_image]
    constructor
    · rintro (⟨q₂', ⟨q₂, hq₂, rfl⟩, hmem⟩ | ⟨w₁', hw₁', w₂, hw₂, h12, hcat⟩)
      · split_ifs at hq₂ with h1
        · rcases Finset.mem_insert.mp hq₂ with rfl | hmemS
          · refine Or.inr ⟨⟨α, []⟩, by simpa [langFrom] using h1, ⟨α, (a, β) :: rest⟩, ?_,
              rfl, rfl⟩
            simpa only [lang, langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hmem
          · exact Or.inl ⟨q₂, hmemS, by
              simpa only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hmem⟩
        · exact Or.inl ⟨q₂, hq₂, by
            simpa only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hmem⟩
      · have hh₁ : w₁'.head = β := congrArg GString.head hcat.symm
        have hw₁'eq : GString.mk β w₁'.steps = w₁' := GString.ext hh₁.symm rfl
        have hw₁ : GString.mk α ((a, β) :: w₁'.steps) ∈ D₁.langFrom q₁ := by
          simp only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons]
          rw [hw₁'eq]
          exact hw₁'
        refine Or.inr ⟨⟨α, (a, β) :: w₁'.steps⟩, hw₁, w₂, hw₂, ?_, ?_⟩
        · rw [GString.last_cons, hw₁'eq]
          exact h12
        · have hs : rest = w₁'.steps ++ w₂.steps := congrArg GString.steps hcat
          exact GString.ext rfl (congrArg ((a, β) :: ·) hs)
    · rintro (⟨q₂, hmemS, hmem⟩ | ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩)
      · left
        refine ⟨D₂.step q₂ α a, ⟨q₂, ?_, rfl⟩, by
          simpa only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hmem⟩
        split_ifs
        · exact Finset.mem_insert_of_mem hmemS
        · exact hmemS
      · rcases w₁ with ⟨α₁, s₁⟩
        have hh₁ : α₁ = α := congrArg GString.head hcat.symm
        subst α₁
        cases s₁ with
        | nil =>
          simp only [GString.last_nil] at h12
          have hs : w₂.steps = (a, β) :: rest := by
            have h := congrArg GString.steps hcat.symm
            simpa using h
          have hw₂eq : w₂ = ⟨α, (a, β) :: rest⟩ := GString.ext h12.symm hs
          subst hw₂eq
          simp only [langFrom, Set.mem_ofPred_eq, run_nil, GString.last_nil] at hw₁
          left
          refine ⟨D₂.step D₂.init α a, ⟨D₂.init, by simp [hw₁], rfl⟩, ?_⟩
          simpa only [lang, langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hw₂
        | cons st s₁' =>
          have hs : st :: (s₁' ++ w₂.steps) = (a, β) :: rest := by
            have h := congrArg GString.steps hcat.symm
            simpa using h
          simp only [List.cons.injEq] at hs
          rcases hs with ⟨rfl, hrest⟩
          right
          refine ⟨⟨β, s₁'⟩, ?_, w₂, hw₂, ?_, GString.ext rfl hrest.symm⟩
          · simpa only [langFrom, Set.mem_ofPred_eq, run_cons, GString.last_cons] using hw₁
          · simpa only [GString.last_cons] using h12

/-- Language of `D₁.coalesce D₂` is the coalesced product `D₁.lang ⋄ D₂.lang`. -/
theorem coalesce_lang {kB kP : ℕ} {Q₁ Q₂ : Type} [DecidableEq Q₂]
    (D₁ : GDFA kB kP Q₁) (D₂ : GDFA kB kP Q₂) :
    (D₁.coalesce D₂).lang = gsCoalesce D₁.lang D₂.lang := by
  ext w
  change w ∈ (D₁.coalesce D₂).langFrom (D₁.init, ∅) ↔ _
  rw [coalesce_langFrom]
  simp only [Finset.notMem_empty, false_and, exists_false, false_or]
  rfl

/-- Transport a `GDFA` along an equivalence of state types. -/
def mapEquiv {kB kP : ℕ} {Q Q' : Type} (D : GDFA kB kP Q) (e : Q ≃ Q') : GDFA kB kP Q' where
  init := e D.init
  step := fun q α a ↦ e (D.step (e.symm q) α a)
  accept := fun q α ↦ D.accept (e.symm q) α

private theorem run_mapEquiv {kB kP : ℕ} {Q Q' : Type} (D : GDFA kB kP Q) (e : Q ≃ Q')
    (q : Q) (w : GString kB kP) :
    (D.mapEquiv e).run (e q) w = e (D.run q w) := by
  rcases w with ⟨α, steps⟩
  induction steps generalizing α q with
  | nil => simp
  | cons s rest ih =>
    rcases s with ⟨a, β⟩
    simp only [run_cons, mapEquiv, Equiv.symm_apply_apply]
    exact ih (D.step q α a) β

/-- Transporting a `GDFA` along an equivalence preserves its language. -/
theorem mapEquiv_lang {kB kP : ℕ} {Q Q' : Type} (D : GDFA kB kP Q) (e : Q ≃ Q') :
    (D.mapEquiv e).lang = D.lang := by
  ext w
  change (D.mapEquiv e).accept ((D.mapEquiv e).run (e D.init) w) w.last = true ↔
    D.accept (D.run D.init w) w.last = true
  rw [run_mapEquiv]
  simp [mapEquiv]

end GDFA

/-- Antimirov `GDFA` for a program `p : SProg`. -/
def antimirovDFA (kB kP : ℕ) (p : SProg) : GDFA kB kP (AntimirovState p) where
  init := antimirovInit p
  step := antimirovStep kB kP p
  accept S α := decide (∃ r ∈ S, eps kB r.1 α = true)

private theorem antimirovDFA_run (kB kP : ℕ) (p : SProg) (S : AntimirovState p)
    (w : GString kB kP) :
    (antimirovDFA kB kP p).run S w = antimirovRun kB kP p S w := by
  rcases w with ⟨α, steps⟩
  induction steps generalizing α S with
  | nil => simp
  | cons s rest ih =>
    rcases s with ⟨a, β⟩
    simp only [GDFA.run_cons, antimirovRun_cons, antimirovDFA]
    exact ih (antimirovStep kB kP p S α a) β

/-- The Antimirov `GDFA` for `p` recognizes exactly `gsProg kB kP p`. -/
theorem antimirovDFA_lang (kB kP : ℕ) (p : SProg) :
    (antimirovDFA kB kP p).lang = gsProg kB kP p := by
  ext w
  change (antimirovDFA kB kP p).accept ((antimirovDFA kB kP p).run (antimirovInit p) w) w.last =
      true ↔ w ∈ gsProg kB kP p
  rw [antimirovDFA_run]
  simp only [antimirovDFA, decide_eq_true_eq, ← exists_mem_gsProg_iff_antimirovRun]
  constructor
  · rintro ⟨r, hr, hmem⟩
    rw [mem_antimirovInit_iff] at hr
    subst hr
    exact hmem
  · intro hw
    exact ⟨⟨p, Finset.mem_insert_self p (pdSupport p)⟩, Finset.mem_singleton_self _, hw⟩

/-! ### Compiling a finite `GDFA` back to `SProg` via Kleene state elimination -/

/-- Finite choice over a list of programs. -/
def sprogListSum : List SProg → SProg
  | [] => .ofTest .zero
  | p :: ps => .choice p (sprogListSum ps)

private theorem sprogListSum_varsLt {kB kP : ℕ} {l : List SProg}
    (hl : ∀ p ∈ l, p.VarsLt kB kP) : (sprogListSum l).VarsLt kB kP := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨hl p (List.mem_cons_self ..), ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)⟩

private theorem mem_gsProg_sprogListSum {kB kP : ℕ} (l : List SProg) (w : GString kB kP) :
    w ∈ gsProg kB kP (sprogListSum l) ↔ ∃ p ∈ l, w ∈ gsProg kB kP p := by
  induction l with
  | nil =>
    simp only [sprogListSum, gsProg_zero, Set.mem_empty_iff_false, List.not_mem_nil, false_and,
      exists_false]
  | cons p ps ih =>
    simp only [sprogListSum, gsProg_choice, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- One-step edge program from state `i` to state `j` in a `GDFA` on `Fin n`. -/
private noncomputable def edgeProg {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (i j : Fin n) : SProg :=
  sprogListSum <|
    ((Finset.univ : Finset (At kB × Fin kP)).filter fun p ↦ D.step i p.1 p.2 = j).toList.map
      fun p ↦ SProg.seq (atomProg p.1) (.var p.2.val)

private theorem edgeProg_varsLt {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (i j : Fin n) :
    (edgeProg D i j).VarsLt kB kP := by
  apply sprogListSum_varsLt
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨α, a⟩, _, rfl⟩
  exact ⟨atomProg_varsLt le_rfl α, a.isLt⟩

private theorem mem_gsProg_edgeProg {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (i j : Fin n)
    (w : GString kB kP) :
    w ∈ gsProg kB kP (edgeProg D i j) ↔
      ∃ (a : Fin kP) (β : At kB), w.steps = [(a, β)] ∧ D.step i w.head a = j := by
  rw [edgeProg, mem_gsProg_sprogListSum]
  constructor
  · rintro ⟨p, hp, hw⟩
    rcases List.mem_map.mp hp with ⟨⟨α, a⟩, hmem, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter] at hmem
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
    rw [mem_gsProg_atomProg] at hw₁
    subst hw₁
    simp only [GString.last_nil] at h12
    simp only [gsProg_var, a.isLt, ↓reduceDIte] at hw₂
    rcases hw₂ with ⟨β, hs₂⟩
    refine ⟨a, β, ?_, hmem.2⟩
    simpa only [GString.steps_concat, List.nil_append] using hs₂
  · rintro ⟨a, β, hsteps, hstep⟩
    refine ⟨SProg.seq (atomProg w.head) (.var a.val), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(w.head, a), ?_, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hstep⟩
    · refine ⟨⟨w.head, []⟩, (mem_gsProg_atomProg w.head _).mpr rfl, w, ?_, rfl, ?_⟩
      · simp only [gsProg_var, a.isLt, ↓reduceDIte]
        exact ⟨β, hsteps⟩
      · exact GString.ext rfl (List.nil_append _).symm

/-- Predicate asserting that all strictly intermediate states along a run have `.val < k`. -/
private def IntermediateLt {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (k : ℕ) :
    Fin n → At kB → List (Fin kP × At kB) → Prop
  | _, _, [] => True
  | _, _, [_] => True
  | q, α, (a, β) :: (a', γ) :: rest =>
      (D.step q α a).val < k ∧ IntermediateLt D k (D.step q α a) β ((a', γ) :: rest)

private theorem intermediateLt_mono {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (q : Fin n) (α : At kB) (steps : List (Fin kP × At kB))
    (h : IntermediateLt D k₁ q α steps) : IntermediateLt D k₂ q α steps := by
  induction steps generalizing q α with
  | nil => trivial
  | cons s rest ih =>
    cases rest with
    | nil => trivial
    | cons s' rest' =>
      rcases s with ⟨a, β⟩
      exact ⟨Nat.lt_of_lt_of_le h.1 hk, ih (D.step q α a) β h.2⟩

private theorem intermediateLt_all {kB kP n : ℕ} (D : GDFA kB kP (Fin n))
    (q : Fin n) (α : At kB) (steps : List (Fin kP × At kB)) :
    IntermediateLt D n q α steps := by
  induction steps generalizing q α with
  | nil => trivial
  | cons s rest ih =>
    cases rest with
    | nil => trivial
    | cons s' rest' =>
      rcases s with ⟨a, β⟩
      exact ⟨(D.step q α a).isLt, ih (D.step q α a) β⟩

private theorem intermediateLt_concat {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) {k : ℕ}
    (q : Fin n) {w₁ w₂ : GString kB kP} (h12 : w₁.last = w₂.head)
    (h1 : IntermediateLt D k q w₁.head w₁.steps)
    (h2 : IntermediateLt D k (D.run q w₁) w₂.head w₂.steps)
    (hmid : w₁.steps ≠ [] → w₂.steps ≠ [] → (D.run q w₁).val < k) :
    IntermediateLt D k q (w₁.concat w₂).head (w₁.concat w₂).steps := by
  rcases w₁ with ⟨α, s₁⟩
  induction s₁ generalizing q α with
  | nil =>
    simp only [GString.last_nil] at h12
    simp only [GString.head_concat, GString.steps_concat, List.nil_append, h12]
    simpa only [GDFA.run_nil] using h2
  | cons s rest ih =>
    rcases s with ⟨a, β⟩
    simp only [GString.last_cons] at h12
    simp only [GDFA.run_cons] at h2 hmid
    cases rest with
    | nil =>
      cases hw2 : w₂.steps with
      | nil =>
        simp only [GString.head_concat, GString.steps_concat, List.cons_append, List.nil_append,
          hw2, IntermediateLt]
      | cons s' rest' =>
        simp only [GString.head_concat, GString.steps_concat, List.cons_append, List.nil_append,
          hw2, IntermediateLt]
        simp only [GDFA.run_nil] at h2 hmid
        simp only [GString.last_nil] at h12
        refine ⟨hmid (List.cons_ne_nil _ _) (hw2 ▸ List.cons_ne_nil _ _), ?_⟩
        rw [h12, ← hw2]
        exact h2
    | cons s' rest' =>
      simp only [GString.head_concat, GString.steps_concat, List.cons_append, IntermediateLt]
      refine ⟨h1.1, ih (D.step q α a) β h12 h1.2 h2 (fun _ hne2 ↦ hmid (List.cons_ne_nil _ _) hne2)⟩

/-- Kleene state-elimination program `pathProg D k i j`: all guarded strings driving `D` from `i`
to `j` using only strictly intermediate states `< k`. -/
private noncomputable def pathProg {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) :
    ℕ → Fin n → Fin n → SProg
  | 0, i, j => if i = j then .choice (.ofTest .one) (edgeProg D i j) else edgeProg D i j
  | k + 1, i, j =>
    if hk : k < n then
      let v : Fin n := ⟨k, hk⟩
      .choice (pathProg D k i j)
        (.seq (pathProg D k i v) (.seq (pathProg D k v v).star (pathProg D k v j)))
    else pathProg D k i j

private theorem pathProg_varsLt {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (k : ℕ) (i j : Fin n) :
    (pathProg D k i j).VarsLt kB kP := by
  induction k generalizing i j with
  | zero =>
    simp only [pathProg]
    split_ifs
    · exact ⟨STest.varsLt_one kB, edgeProg_varsLt D i j⟩
    · exact edgeProg_varsLt D i j
  | succ k ih =>
    simp only [pathProg]
    split_ifs with hk
    · exact ⟨ih i j, ih i ⟨k, hk⟩, SProg.varsLt_star (ih ⟨k, hk⟩ ⟨k, hk⟩), ih ⟨k, hk⟩ j⟩
    · exact ih i j

private theorem mem_gsProg_pathProg {kB kP n : ℕ} (D : GDFA kB kP (Fin n)) (k : ℕ) (hk : k ≤ n)
    (i j : Fin n) (w : GString kB kP) :
    w ∈ gsProg kB kP (pathProg D k i j) ↔ D.run i w = j ∧ IntermediateLt D k i w.head w.steps := by
  induction k generalizing i j w with
  | zero =>
    rcases w with ⟨α, steps⟩
    simp only [pathProg]
    cases steps with
    | nil =>
      simp only [GDFA.run_nil, IntermediateLt, and_true]
      split_ifs with hij
      · subst hij
        simp only [gsProg_choice, Set.mem_union, gsProg_one, mem_gsOne, true_or]
      · simp only [mem_gsProg_edgeProg, List.nil_eq, List.cons_ne_nil, false_and, exists_false,
          hij]
    | cons s rest =>
      rcases s with ⟨a, β⟩
      cases rest with
      | nil =>
        simp only [GDFA.run_cons, GDFA.run_nil, IntermediateLt, and_true]
        split_ifs
        · simp only [gsProg_choice, Set.mem_union, gsProg_one, mem_gsOne, List.cons_ne_nil,
            false_or, mem_gsProg_edgeProg]
          constructor
          · rintro ⟨a', β', heq, hstep⟩
            simp only [List.cons.injEq, Prod.mk.injEq, and_true] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hstep
          · intro hstep
            exact ⟨a, β, rfl, hstep⟩
        · rw [mem_gsProg_edgeProg]
          constructor
          · rintro ⟨a', β', heq, hstep⟩
            simp only [List.cons.injEq, Prod.mk.injEq, and_true] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hstep
          · intro hstep
            exact ⟨a, β, rfl, hstep⟩
      | cons s' rest' =>
        have hfalse : ¬ IntermediateLt D 0 i α ((a, β) :: s' :: rest') := by
          intro h
          exact Nat.not_lt_zero _ h.1
        simp only [hfalse, and_false, iff_false]
        split_ifs
        · simp only [gsProg_choice, Set.mem_union, gsProg_one, mem_gsOne, List.cons_ne_nil,
            false_or, mem_gsProg_edgeProg]
          rintro ⟨_, _, heq, _⟩
          simp at heq
        · rw [mem_gsProg_edgeProg]
          rintro ⟨_, _, heq, _⟩
          simp at heq
  | succ k ih =>
    have hklt : k < n := hk
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    let v : Fin n := ⟨k, hklt⟩
    simp only [pathProg, hklt, ↓reduceDIte, gsProg_choice, gsProg_seq, Set.mem_union, gsProg_star]
    constructor
    · rintro (hleft | ⟨w₁, hw₁, w₂₃, ⟨w₂, hw₂, w₃, hw₃, h23, rfl⟩, h12, rfl⟩)
      · rcases (ih hkle i j w).mp hleft with ⟨hrun, hint⟩
        exact ⟨hrun, intermediateLt_mono D (Nat.le_succ k) i w.head w.steps hint⟩
      · rcases (ih hkle i v w₁).mp hw₁ with ⟨hrun1, hint1⟩
        rcases (ih hkle v j w₃).mp hw₃ with ⟨hrun3, hint3⟩
        have hstar : D.run v w₂ = v ∧ IntermediateLt D (k + 1) v w₂.head w₂.steps := by
          rcases Set.mem_iUnion.mp hw₂ with ⟨m, hm⟩
          clear hw₂ h23 h12
          induction m generalizing w₂ with
          | zero =>
            change w₂.steps = [] at hm
            rcases w₂ with ⟨α₂, s₂⟩
            simp only at hm
            subst hm
            exact ⟨by simp, trivial⟩
          | succ m ihm =>
            rcases hm with ⟨u₁, hu₁, u₂, hu₂, hu12, rfl⟩
            rcases (ih hkle v v u₁).mp hu₁ with ⟨hu1run, hu1int⟩
            rcases ihm u₂ hu₂ with ⟨hu2run, hu2int⟩
            refine ⟨by rw [GDFA.run_concat D v hu12, hu1run, hu2run], ?_⟩
            apply intermediateLt_concat D v hu12
              (intermediateLt_mono D (Nat.le_succ k) v u₁.head u₁.steps hu1int)
              (hu1run.symm ▸ hu2int)
            intro _ _
            rw [hu1run]
            exact Nat.lt_succ_self k
        have h12' : w₁.last = (w₂.concat w₃).head := h12
        have hrun23 : D.run v (w₂.concat w₃) = j := by
          rw [GDFA.run_concat D v h23, hstar.1, hrun3]
        have hint23 : IntermediateLt D (k + 1) v (w₂.concat w₃).head (w₂.concat w₃).steps := by
          apply intermediateLt_concat D v h23 hstar.2
            (hstar.1.symm ▸ intermediateLt_mono D (Nat.le_succ k) v w₃.head w₃.steps hint3)
          intro _ _
          rw [hstar.1]
          exact Nat.lt_succ_self k
        refine ⟨by rw [GDFA.run_concat D i h12', hrun1, hrun23], ?_⟩
        apply intermediateLt_concat D i h12'
          (intermediateLt_mono D (Nat.le_succ k) i w₁.head w₁.steps hint1)
          (hrun1.symm ▸ hint23)
        intro _ _
        rw [hrun1]
        exact Nat.lt_succ_self k
    · -- Converse: strong induction on w.steps.length, splitting at the first visit to v.
      suffices hstrong : ∀ N : ℕ, ∀ (i' : Fin n) (w' : GString kB kP), w'.steps.length = N →
          D.run i' w' = j → IntermediateLt D (k + 1) i' w'.head w'.steps →
          w' ∈ gsProg kB kP (pathProg D k i' j) ∨
            w' ∈ gsCoalesce (gsProg kB kP (pathProg D k i' v))
              (gsCoalesce (gsStar (gsProg kB kP (pathProg D k v v)))
                (gsProg kB kP (pathProg D k v j))) from
        fun ⟨hrun, hint⟩ ↦ hstrong w.steps.length i w rfl hrun hint
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ihN =>
        intro i' w' hlen hrun hint
        by_cases hlt : IntermediateLt D k i' w'.head w'.steps
        · exact Or.inl ((ih hkle i' j w').mpr ⟨hrun, hlt⟩)
        · -- Extract first strictly intermediate visit to v.
          have hsplit : ∀ (q : Fin n) (α : At kB) (steps : List (Fin kP × At kB)),
              IntermediateLt D (k + 1) q α steps → ¬ IntermediateLt D k q α steps →
              ∃ (w₁ w₂ : GString kB kP),
                w₁.steps ≠ [] ∧ w₂.steps ≠ [] ∧
                w₁.last = w₂.head ∧ w₁.concat w₂ = ⟨α, steps⟩ ∧
                D.run q w₁ = v ∧ IntermediateLt D k q w₁.head w₁.steps ∧
                IntermediateLt D (k + 1) v w₂.head w₂.steps := by
            intro q α steps
            induction steps generalizing q α with
            | nil => intro _ hnot; exact (hnot trivial).elim
            | cons s rest ihs =>
              cases rest with
              | nil => intro _ hnot; exact (hnot trivial).elim
              | cons s' rest' =>
                rcases s with ⟨a, β⟩
                intro hkp1 hnotk
                have hq'lt : (D.step q α a).val < k + 1 := hkp1.1
                by_cases hq'k : (D.step q α a).val < k
                · have hnotrest : ¬ IntermediateLt D k (D.step q α a) β (s' :: rest') :=
                    fun hr ↦ hnotk ⟨hq'k, hr⟩
                  rcases ihs (D.step q α a) β hkp1.2 hnotrest with
                    ⟨u₁, u₂, hu1ne, hu2ne, hu12, hcat, hurun, hu1int, hu2int⟩
                  have hu1head : u₁.head = β := congrArg GString.head hcat
                  have hu1steps : u₁.steps ++ u₂.steps = s' :: rest' := congrArg GString.steps hcat
                  refine ⟨⟨α, (a, β) :: u₁.steps⟩, u₂, List.cons_ne_nil _ _, hu2ne, ?_, ?_, ?_, ?_,
                    hu2int⟩
                  · rw [GString.last_cons, show GString.mk β u₁.steps = u₁ from
                      GString.ext hu1head.symm rfl]
                    exact hu12
                  · exact GString.ext rfl (congrArg ((a, β) :: ·) hu1steps)
                  · rw [GDFA.run_cons, show GString.mk β u₁.steps = u₁ from
                      GString.ext hu1head.symm rfl]
                    exact hurun
                  · cases hu1s : u₁.steps with
                    | nil => exact (hu1ne hu1s).elim
                    | cons st' st'' =>
                      refine ⟨hq'k, ?_⟩
                      rw [← hu1head, ← hu1s]
                      exact hu1int
                · have hq'eq : D.step q α a = v := Fin.ext (by dsimp [v]; omega)
                  refine ⟨⟨α, [(a, β)]⟩, ⟨β, s' :: rest'⟩, List.cons_ne_nil _ _,
                    List.cons_ne_nil _ _, rfl, rfl, ?_, trivial, hq'eq ▸ hkp1.2⟩
                  simp [hq'eq]
          rcases hsplit i' w'.head w'.steps hint hlt with
            ⟨w₁, w₂, hw1ne, _, h12, hcat, hrun1, hint1, hint2⟩
          have hcat' : w₁.concat w₂ = w' := hcat.trans (by cases w'; rfl)
          have hw1mem : w₁ ∈ gsProg kB kP (pathProg D k i' v) :=
            (ih hkle i' v w₁).mpr ⟨hrun1, hint1⟩
          have hrun2 : D.run v w₂ = j := by
            have hrun' := hrun
            rw [← hcat', GDFA.run_concat D i' h12, hrun1] at hrun'
            exact hrun'
          have hlen2 : w₂.steps.length < N := by
            have hsum : w₁.steps.length + w₂.steps.length = N := by
              rw [← hlen, ← hcat', GString.steps_concat, List.length_append]
            have hpos : 0 < w₁.steps.length := List.length_pos_of_ne_nil hw1ne
            omega
          rcases ihN w₂.steps.length hlen2 v w₂ rfl hrun2 hint2 with hw2k | hw2comp
          · right
            refine ⟨w₁, hw1mem, w₂, ⟨⟨w₂.head, []⟩, Set.mem_iUnion.mpr ⟨0, rfl⟩, w₂, hw2k, rfl,
              GString.ext rfl (List.nil_append _).symm⟩, h12, hcat'.symm⟩
          · right
            rcases hw2comp with ⟨u₁, hu₁, u₂₃, ⟨u₂, hu₂, u₃, hu₃, hu23, rfl⟩, hu12, rfl⟩
            rw [GString.head_concat] at hu12
            have hu12star : u₁.concat u₂ ∈ gsStar (gsProg kB kP (pathProg D k v v)) := by
              rcases Set.mem_iUnion.mp hu₂ with ⟨m, hm⟩
              exact Set.mem_iUnion.mpr ⟨m + 1, ⟨u₁, hu₁, u₂, hm, hu12, rfl⟩⟩
            refine ⟨w₁, hw1mem, (u₁.concat u₂).concat u₃,
              ⟨u₁.concat u₂, hu12star, u₃, hu₃, by rw [GString.last_concat hu12]; exact hu23, rfl⟩,
              h12, ?_⟩
            rw [GString.concat_assoc, hcat']

/-- Every finite `GDFA` compiles to a bounded `SProg` with identical guarded-string language. -/
theorem exists_prog_of_gdfa {kB kP : ℕ} {Q : Type} [Finite Q] (D : GDFA kB kP Q) :
    ∃ p : SProg, p.VarsLt kB kP ∧ gsProg kB kP p = D.lang := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let n : ℕ := Fintype.card Q
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let D' : GDFA kB kP (Fin n) := D.mapEquiv e
  let pairs : List (Fin n × At kB) :=
    ((Finset.univ : Finset (Fin n × At kB)).filter fun x ↦ D'.accept x.1 x.2 = true).toList
  let p : SProg :=
    sprogListSum <| pairs.map fun x ↦ SProg.seq (pathProg D' n D'.init x.1) (atomProg x.2)
  refine ⟨p, ?_, ?_⟩
  · apply sprogListSum_varsLt
    intro q hq
    rcases List.mem_map.mp hq with ⟨⟨j, α⟩, _, rfl⟩
    exact ⟨pathProg_varsLt D' n D'.init j, atomProg_varsLt le_rfl α⟩
  · rw [← D.mapEquiv_lang e]
    ext w
    rw [mem_gsProg_sprogListSum]
    constructor
    · rintro ⟨q, hq, hw⟩
      rcases List.mem_map.mp hq with ⟨⟨j, α⟩, hmem, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter] at hmem
      rcases hw with ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
      rw [mem_gsProg_atomProg] at hw₂
      subst hw₂
      rw [mem_gsProg_pathProg D' n le_rfl D'.init j w₁] at hw₁
      have heq : w₁.concat ⟨α, []⟩ = w₁ := GString.ext rfl (List.append_nil _)
      rw [heq]
      change D'.accept (D'.run D'.init w₁) w₁.last = true
      rw [hw₁.1, h12]
      exact hmem.2
    · intro hw
      let j : Fin n := D'.run D'.init w
      let α : At kB := w.last
      refine ⟨SProg.seq (pathProg D' n D'.init j) (atomProg α), ?_, ?_⟩
      · refine List.mem_map.mpr ⟨(j, α), ?_, rfl⟩
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hw⟩
      · refine ⟨w, ?_, ⟨α, []⟩, (mem_gsProg_atomProg α _).mpr rfl, rfl,
          GString.ext rfl (List.append_nil _).symm⟩
        rw [mem_gsProg_pathProg D' n le_rfl D'.init j w]
        exact ⟨rfl, intermediateLt_all D' D'.init w.head w.steps⟩

/-! ### Variable-bound extraction and universal program -/

/-- Upper bound on all test variable indices in a test. -/
private def STest.boundB : STest → ℕ
  | .var n => n + 1
  | .zero => 0
  | .imp b c => max b.boundB c.boundB

/-- Upper bound on all test variable indices in a program. -/
private def SProg.boundB : SProg → ℕ
  | .var _ => 0
  | .ofTest b => b.boundB
  | .choice p q => max p.boundB q.boundB
  | .seq p q => max p.boundB q.boundB
  | .plus p => p.boundB

/-- Upper bound on all program variable indices in a program. -/
private def SProg.boundP : SProg → ℕ
  | .var n => n + 1
  | .ofTest _ => 0
  | .choice p q => max p.boundP q.boundP
  | .seq p q => max p.boundP q.boundP
  | .plus p => p.boundP

private theorem STest.varsLt_of_boundB {b : STest} {kB : ℕ} (h : b.boundB ≤ kB) :
    b.VarsLt kB := by
  induction b with
  | var n => exact h
  | zero => trivial
  | imp b c ihb ihc =>
    exact ⟨ihb (le_trans (le_max_left _ _) h), ihc (le_trans (le_max_right _ _) h)⟩

private theorem SProg.varsLt_of_bounds {p : SProg} {kB kP : ℕ}
    (hB : p.boundB ≤ kB) (hP : p.boundP ≤ kP) : p.VarsLt kB kP := by
  induction p with
  | var n => exact hP
  | ofTest b => exact STest.varsLt_of_boundB hB
  | choice p q ihp ihq =>
    exact ⟨ihp (le_trans (le_max_left _ _) hB) (le_trans (le_max_left _ _) hP),
           ihq (le_trans (le_max_right _ _) hB) (le_trans (le_max_right _ _) hP)⟩
  | seq p q ihp ihq =>
    exact ⟨ihp (le_trans (le_max_left _ _) hB) (le_trans (le_max_left _ _) hP),
           ihq (le_trans (le_max_right _ _) hB) (le_trans (le_max_right _ _) hP)⟩
  | plus p ihp => exact ihp hB hP

/-- Single-step universal program `0 ⊕ p_0 ⊕ ... ⊕ p_{m-1}`. -/
def univStep : ℕ → SProg
  | 0 => .ofTest .zero
  | m + 1 => .choice (univStep m) (.var m)

/-- Universal program `U = (0 ⊕ p_0 ⊕ ... ⊕ p_{kP-1})∗` accepting all guarded strings over `kP`. -/
def univProg (kP : ℕ) : SProg :=
  (univStep kP).star

private theorem univStep_varsLt (kB : ℕ) {m kP : ℕ} (hm : m ≤ kP) :
    (univStep m).VarsLt kB kP := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih (Nat.le_of_succ_le hm), hm⟩

private theorem univProg_varsLt (kB kP : ℕ) : (univProg kP).VarsLt kB kP :=
  SProg.varsLt_star (univStep_varsLt kB le_rfl)

private theorem mem_gsProg_univStep {kB kP : ℕ} (α β : At kB) (a : Fin kP) :
    GString.mk α [(a, β)] ∈ gsProg kB kP (univStep kP) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ kP) (ha : a.val < m),
      GString.mk α [(a, β)] ∈ gsProg kB kP (univStep m) := by
    intro m
    induction m with
    | zero => intro _ ha; exact (Nat.not_lt_zero _ ha).elim
    | succ m ih =>
      intro hm ha
      simp only [univStep, gsProg_choice, gsProg_var, Set.mem_union]
      by_cases heq : a.val = m
      · right
        have hmlt : m < kP := hm
        simp only [hmlt, ↓reduceDIte]
        refine ⟨β, ?_⟩
        simp [Fin.ext_iff, heq]
      · exact Or.inl (ih (Nat.le_of_succ_le hm) (by omega))
  exact hgen kP le_rfl a.isLt

/-- The universal program `univProg kP` accepts every guarded string in `GString kB kP`. -/
theorem mem_gsProg_univProg {kB kP : ℕ} (w : GString kB kP) :
    w ∈ gsProg kB kP (univProg kP) := by
  rw [univProg, gsProg_star]
  rcases w with ⟨α, steps⟩
  refine Set.mem_iUnion.mpr ⟨steps.length, ?_⟩
  induction steps generalizing α with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨a, β⟩
    exact ⟨⟨α, [(a, β)]⟩, mem_gsProg_univStep α β a, ⟨β, rest⟩, ih β, rfl, rfl⟩

/-! ### Sequent normalization -/

/-- Alternating normalized environment `r₀ ⇒ 0, p₁, r₁ ⇒ 0, ..., p_n, r_n ⇒ 0`. -/
def normEnv : SProg → List (SProg × SProg) → SEnv
  | r₀, [] => [(SForm.imp r₀ .zero).toItem]
  | r₀, (p, r) :: rest => (SForm.imp r₀ .zero).toItem :: p.toItem :: normEnv r rest

private theorem evalItem_imp_zero_zero {W : Type u} (M : KozenTiurynModel W) :
    evalItem M (SForm.imp (.ofTest .zero) .zero).toItem = SetRel.id := by
  ext ⟨s, t⟩
  simp only [evalItem_ofForm, evalForm_imp, evalForm_zero, evalProg_ofTest, evalTest_zero,
    mem_relImp, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, SetRel.mem_id]

private theorem evalForm_merge_negProg {W : Type u} (M : KozenTiurynModel W) (r₁ r₂ : SProg) :
    evalForm M (SForm.imp (.choice r₁ r₂) .zero) =
      SetRel.comp (evalForm M (SForm.imp r₁ .zero))
        (evalForm M (SForm.imp r₂ .zero)) := by
  ext ⟨s, t⟩
  simp only [evalForm_imp, evalForm_zero, evalProg_choice, mem_relImp, Set.mem_union,
    Set.mem_empty_iff_false, SetRel.mem_comp]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨s, ⟨rfl, fun v hv ↦ h v (Or.inl hv)⟩, ⟨rfl, fun v hv ↦ h v (Or.inr hv)⟩⟩
  · rintro ⟨u, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
    exact ⟨rfl, fun v hv ↦ hv.elim (h1 v) (h2 v)⟩

private theorem prov_iff_cons_one (Δ Γ : SEnv) (g : SForm) :
    Provable (Δ ++ (SForm.imp (.ofTest .zero) .zero).toItem :: Γ) g ↔ Provable (Δ ++ Γ) g := by
  constructor
  · intro h
    have h1 : Provable Δ (.imp (.ofTest .zero) .zero) := prov_one Δ
    exact Provable.cut Δ Γ (.imp (.ofTest .zero) .zero) g h1
      (by simpa only [List.append_assoc, List.singleton_append] using h)
  · intro h
    simpa only [List.append_assoc, List.singleton_append] using
      Provable.wf Δ Γ (.imp (.ofTest .zero) .zero) g h

private theorem prov_iff_merge_head (Δ Γ : SEnv) (f : SForm) (r₀ : SProg) (g : SForm) :
    Provable (Δ ++ (SForm.imp (.choice f.toNegProg r₀) .zero).toItem :: Γ) g ↔
      Provable (Δ ++ f.toItem :: (SForm.imp r₀ .zero).toItem :: Γ) g := by
  let fM : SForm := .imp (.choice f.toNegProg r₀) .zero
  let fR : SForm := .imp r₀ .zero
  constructor
  · intro h
    have hneg : Provable (Δ ++ [f.toItem, fR.toItem]) fM := by
      have hm : Provable [f.toItem, fR.toItem] fM :=
        prov_replace_form [] [fR.toItem] (prov_form_to_negProg f)
          (prov_merge_negProg f.toNegProg r₀)
      exact prov_weaken_left Δ hm
    have hw : Provable ((Δ ++ [f.toItem, fR.toItem]) ++ [fM.toItem] ++ Γ) g := by
      have h1 := Provable.wf Δ (fM.toItem :: Γ) fR g h
      have h2 := Provable.wf Δ (fR.toItem :: fM.toItem :: Γ) f g
        (by simpa only [List.append_assoc, List.singleton_append] using h1)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      Provable.cut (Δ ++ [f.toItem, fR.toItem]) Γ fM g hneg hw
  · intro h
    have hleft1 : Provable (Δ ++ [fM.toItem]) f :=
      prov_weaken_left Δ (prov_cut_form (prov_unmerge_negProg_left f.toNegProg r₀)
        (prov_negProg_to_form f))
    have hleft2 : Provable (Δ ++ [fM.toItem, f.toItem]) fR := by
      have h1 : Provable [fM.toItem] fR := prov_unmerge_negProg_right f.toNegProg r₀
      have h2 : Provable ([fM.toItem] ++ [f.toItem] ++ []) fR :=
        Provable.wf [fM.toItem] [] f fR (by simpa only [List.append_nil] using h1)
      simpa only [List.append_nil, List.cons_append, List.nil_append] using prov_weaken_left Δ h2
    have hw : Provable ((Δ ++ [fM.toItem, f.toItem]) ++ [fR.toItem] ++ Γ) g := by
      have h1 := Provable.wf Δ (f.toItem :: fR.toItem :: Γ) fM g h
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
    have hcut1 := Provable.cut (Δ ++ [fM.toItem, f.toItem]) Γ fR g hleft2 hw
    have hcut2 := Provable.cut (Δ ++ [fM.toItem]) Γ f g hleft1
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcut1)
    simpa only [List.append_assoc, List.singleton_append] using hcut2

private theorem normalize_env (Γ : SEnv) :
    ∃ (r₀ : SProg) (segs : List (SProg × SProg)),
      (∀ Δ g, Provable (Δ ++ normEnv r₀ segs) g ↔ Provable (Δ ++ Γ) g) ∧
      (∀ (W : Type u) (M : KozenTiurynModel W), evalEnv M (normEnv r₀ segs) = evalEnv M Γ) := by
  induction Γ with
  | nil =>
    refine ⟨.ofTest .zero, [], fun Δ g ↦ prov_iff_cons_one Δ [] g, fun W M ↦ ?_⟩
    simp only [normEnv, evalEnv_singleton, evalItem_imp_zero_zero, evalEnv_nil]
  | cons x xs ih =>
    rcases ih with ⟨r₀, segs, hprov, heval⟩
    rcases x.eq_prog_or_form with ⟨p, rfl⟩ | ⟨f, rfl⟩
    · refine ⟨.ofTest .zero, (p, r₀) :: segs, fun Δ g ↦ ?_, fun W M ↦ ?_⟩
      · rw [normEnv, prov_iff_cons_one]
        have h1 : Δ ++ p.toItem :: normEnv r₀ segs = (Δ ++ [p.toItem]) ++ normEnv r₀ segs := by
          simp [List.append_assoc]
        have h2 : Δ ++ p.toItem :: xs = (Δ ++ [p.toItem]) ++ xs := by
          simp [List.append_assoc]
        rw [h1, h2, hprov]
      · simp only [normEnv, evalEnv_cons, evalItem_imp_zero_zero, SetRel.id_comp, heval]
    · refine ⟨.choice f.toNegProg r₀, segs, fun Δ g ↦ ?_, fun W M ↦ ?_⟩
      · have hnorm : ∀ r, normEnv r segs = (SForm.imp r .zero).toItem :: (normEnv r segs).tail := by
          intro r; cases segs <;> rfl
        have htail : (normEnv (.choice f.toNegProg r₀) segs).tail = (normEnv r₀ segs).tail := by
          cases segs <;> rfl
        rw [hnorm (.choice f.toNegProg r₀), htail, prov_iff_merge_head]
        have h1 : Δ ++ f.toItem :: (SForm.imp r₀ .zero).toItem :: (normEnv r₀ segs).tail =
            (Δ ++ [f.toItem]) ++ normEnv r₀ segs := by
          rw [← hnorm r₀]
          simp [List.append_assoc]
        have h2 : Δ ++ f.toItem :: xs = (Δ ++ [f.toItem]) ++ xs := by
          simp [List.append_assoc]
        rw [h1, h2, hprov]
      · have heq : evalEnv M (normEnv (.choice f.toNegProg r₀) segs) =
            SetRel.comp (evalItem M f.toItem) (evalEnv M (normEnv r₀ segs)) := by
          cases segs with
          | nil =>
            simp only [normEnv, evalEnv_singleton, evalItem_ofForm, evalForm_merge_negProg,
              evalForm_negProg]
          | cons hd tl =>
            simp only [normEnv, evalEnv_cons, evalItem_ofForm, evalForm_merge_negProg,
              evalForm_negProg, SetRel.comp_assoc]
        rw [heq, heval]
        rfl

private theorem normalize_sequent (Γ : SEnv) (f : SForm) :
    ∃ (r₀ : SProg) (segs : List (SProg × SProg)),
      (Provable (normEnv r₀ segs) .zero ↔ Provable Γ f) ∧
      (Valid.{u} (normEnv r₀ segs) .zero ↔ Valid.{u} Γ f) := by
  obtain ⟨r₀, segs, hprov, heval⟩ := normalize_env.{u} (Γ ++ [f.toNegProg.toItem])
  refine ⟨r₀, segs, ?_, ?_⟩
  · have h0 := hprov [] .zero
    simp only [List.nil_append] at h0
    rw [h0]
    constructor
    · intro h
      exact prov_cut_form (Provable.rImp Γ f.toNegProg .zero h) (prov_negProg_to_form f)
    · intro h
      exact prov_eImp (prov_cut_form h (prov_form_to_negProg f))
  · constructor
    · intro hvalid W hne M s t hΓ
      rw [← evalForm_negProg M f, evalForm_imp, evalForm_zero, mem_relImp]
      refine ⟨rfl, fun v hv ↦ ?_⟩
      apply hvalid W M s v
      rw [heval W M, evalEnv_append, evalEnv_singleton, evalItem_ofProg]
      exact ⟨t, hΓ, hv⟩
    · intro hvalid W hne M s t hnorm
      rw [heval W M, evalEnv_append, evalEnv_singleton, evalItem_ofProg] at hnorm
      rcases hnorm with ⟨u, hΓ, hneg⟩
      have hf : (u, u) ∈ evalForm M f := hvalid W M s u hΓ
      rw [← evalForm_negProg M f, evalForm_imp, evalForm_zero, mem_relImp] at hf
      exact hf.2 t hneg

/-! ### Backward regular guarded-string languages and linear trace models -/

/-- Backward guarded-string language `S_0` associated to a normalized environment. -/
def seqLang (kB kP : ℕ) : SProg → List (SProg × SProg) → GSLang kB kP
  | r₀, [] => gsOne \ gsProg kB kP (.seq r₀ (univProg kP))
  | r₀, (p, r) :: rest =>
      gsCoalesce (gsProg kB kP p) (seqLang kB kP r rest) \ gsProg kB kP (.seq r₀ (univProg kP))

private theorem exists_gdfa_seqLang (kB kP : ℕ) (r₀ : SProg) (segs : List (SProg × SProg)) :
    ∃ (Q : Type) (_ : Finite Q) (D : GDFA kB kP Q), D.lang = seqLang kB kP r₀ segs := by
  classical
  induction segs generalizing r₀ with
  | nil =>
    refine ⟨_, inferInstance,
      (antimirovDFA kB kP (.ofTest .one)).diff (antimirovDFA kB kP (.seq r₀ (univProg kP))), ?_⟩
    rw [GDFA.diff_lang, antimirovDFA_lang, antimirovDFA_lang, seqLang, gsProg_one]
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    rcases ih r with ⟨Q, hfin, D, hlang⟩
    let : DecidableEq Q := Classical.decEq Q
    let : Fintype Q := Fintype.ofFinite Q
    refine ⟨_, inferInstance,
      ((antimirovDFA kB kP p).coalesce D).diff (antimirovDFA kB kP (.seq r₀ (univProg kP))), ?_⟩
    rw [GDFA.diff_lang, GDFA.coalesce_lang, antimirovDFA_lang, antimirovDFA_lang, hlang, seqLang]

private theorem exists_prog_seqLang (kB kP : ℕ) (r₀ : SProg) (segs : List (SProg × SProg)) :
    ∃ q : SProg, q.VarsLt kB kP ∧ gsProg kB kP q = seqLang kB kP r₀ segs := by
  rcases exists_gdfa_seqLang kB kP r₀ segs with ⟨Q, hfin, D, hlang⟩
  obtain ⟨q, hq, hqlang⟩ := exists_prog_of_gdfa D
  exact ⟨q, hq, hqlang.trans hlang⟩

/-- Atom at position `i : Fin (w.steps.length + 1)` along a guarded string `w`. -/
def GString.atomAt {kB kP : ℕ} (w : GString kB kP) (i : Fin (w.steps.length + 1)) : At kB :=
  match h : i.val with
  | 0 => w.head
  | m + 1 => (w.steps[m]'(by omega)).2

private theorem atomAt_succ {kB kP : ℕ} (w : GString kB kP)
    (j : Fin (w.steps.length + 1)) (m : ℕ) (hm : j.val = m + 1) :
    w.atomAt j = (w.steps[m]'(by omega)).2 := by
  unfold GString.atomAt
  split
  · omega
  · congr 2
    omega

/-- Substring of `w` from position `i` to position `j` (`i.val ≤ j.val`). -/
def GString.slice {kB kP : ℕ} (w : GString kB kP) (i j : Fin (w.steps.length + 1)) :
    GString kB kP :=
  ⟨w.atomAt i, (w.steps.drop i.val).take (j.val - i.val)⟩

private theorem slice_last {kB kP : ℕ} (w : GString kB kP) (i j : Fin (w.steps.length + 1))
    (hij : i.val ≤ j.val) : (w.slice i j).last = w.atomAt j := by
  by_cases heq : i.val = j.val
  · have hij' : i = j := Fin.ext heq
    subst hij'
    simp [GString.slice]
  · have hlt : i.val < j.val := Nat.lt_of_le_of_ne hij heq
    have hlen : ((w.steps.drop i.val).take (j.val - i.val)).length = j.val - i.val := by
      simp only [List.length_take, List.length_drop]
      omega
    have hne : (w.steps.drop i.val).take (j.val - i.val) ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    rw [GString.slice, GString.last_of_ne_nil _ hne, List.getLast_eq_getElem]
    simp only [List.getElem_take, List.getElem_drop]
    rw [atomAt_succ w j (j.val - 1) (by omega)]
    congr 2
    omega

private theorem slice_concat {kB kP : ℕ} (w : GString kB kP) (i m j : Fin (w.steps.length + 1))
    (him : i.val ≤ m.val) (hmj : m.val ≤ j.val) :
    (w.slice i m).concat (w.slice m j) = w.slice i j := by
  refine GString.ext rfl ?_
  simp only [GString.steps_concat, GString.slice]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · intro idx h1 h2
    simp only [List.length_take, List.length_drop] at h2
    have hlen1 : ((w.steps.drop i.val).take (m.val - i.val)).length = m.val - i.val := by
      simp only [List.length_take, List.length_drop]; omega
    by_cases hlt : idx < m.val - i.val
    · rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_take, List.getElem_drop, hlen1]
      congr 1
      omega

private theorem slice_full {kB kP : ℕ} (w : GString kB kP) :
    w.slice ⟨0, Nat.zero_lt_succ _⟩ ⟨w.steps.length, Nat.lt_succ_self _⟩ = w := by
  apply GString.ext
  · simp [GString.slice, GString.atomAt]
  · simp [GString.slice]

private theorem slice_split {kB kP : ℕ} (w : GString kB kP) (i j : Fin (w.steps.length + 1))
    (hij : i.val ≤ j.val) {w₁ w₂ : GString kB kP} (h12 : w₁.last = w₂.head)
    (hcat : w₁.concat w₂ = w.slice i j) :
    ∃ (m : Fin (w.steps.length + 1)), i.val ≤ m.val ∧ m.val ≤ j.val ∧
      w₁ = w.slice i m ∧ w₂ = w.slice m j := by
  have hsteps : w₁.steps ++ w₂.steps = (w.steps.drop i.val).take (j.val - i.val) :=
    congrArg GString.steps hcat
  have hlen : w₁.steps.length + w₂.steps.length = j.val - i.val := by
    have := congrArg List.length hsteps
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega
  let m : Fin (w.steps.length + 1) := ⟨i.val + w₁.steps.length, by omega⟩
  have him : i.val ≤ m.val := Nat.le_add_right _ _
  have hmj : m.val ≤ j.val := by dsimp [m]; omega
  have hw₁ : w₁ = w.slice i m := by
    have hhead : w₁.head = (w.slice i m).head := by
      simpa only [GString.head_concat, GString.slice] using congrArg GString.head hcat
    refine GString.ext hhead ?_
    have htake := congrArg (List.take w₁.steps.length) hsteps
    rw [List.take_left, List.take_take] at htake
    simpa only [GString.slice, m, Nat.add_sub_cancel_left, Nat.min_eq_left (by omega :
      w₁.steps.length ≤ j.val - i.val)] using htake
  have hw₂ : w₂ = w.slice m j := by
    apply GString.ext
    · rw [← h12, hw₁, slice_last w i m him]
      rfl
    · have hdrop := congrArg (List.drop w₁.steps.length) hsteps
      rw [List.drop_left, List.drop_take, List.drop_drop] at hdrop
      simpa only [GString.slice, m, show j.val - i.val - w₁.steps.length =
        j.val - (i.val + w₁.steps.length) by omega, Nat.add_comm] using hdrop
  exact ⟨m, him, hmj, hw₁, hw₂⟩

/-- Linear trace model on `ULift.{u} (Fin (w.steps.length + 1))` induced by a guarded string `w`. -/
def traceModel {kB kP : ℕ} (w : GString kB kP) :
    KozenTiurynModel (ULift.{u} (Fin (w.steps.length + 1))) where
  testVal n := { p | p.1 = p.2 ∧ ∃ h : n < kB, w.atomAt p.1.down ⟨n, h⟩ = true }
  progVal n :=
    { p | ∃ h : p.1.down.val < w.steps.length,
        p.2.down.val = p.1.down.val + 1 ∧ (w.steps[p.1.down.val]'h).1.val = n }
  testVal_subset_id _ := fun _ hp ↦ hp.1

private theorem evalTest_traceModel {kB kP : ℕ} (w : GString kB kP)
    {b : STest} (hb : b.VarsLt kB) (i j : Fin (w.steps.length + 1)) :
    (ULift.up.{u} i, ULift.up.{u} j) ∈ evalTest (traceModel.{u} w) b ↔
      i = j ∧ evalAt b (w.atomAt i) = true := by
  induction b generalizing i j with
  | var n =>
    have hn : n < kB := hb
    simp only [evalTest_var, traceModel, Set.mem_ofPred_eq, ULift.up.injEq, evalAt_var, hn,
      ↓reduceDIte, exists_true_left]
  | zero =>
    simp only [evalTest_zero, Set.mem_empty_iff_false, evalAt_zero, Bool.false_eq_true, and_false]
  | imp b c ihb ihc =>
    simp only [mem_evalTest_imp, ULift.up.injEq, ihb hb.1 i i, ihc hb.2 i i,
      true_and, evalAt_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]

private theorem evalProg_traceModel {kB kP : ℕ} (w : GString kB kP)
    {p : SProg} (hp : p.VarsLt kB kP) (i j : Fin (w.steps.length + 1)) :
    (ULift.up.{u} i, ULift.up.{u} j) ∈ evalProg (traceModel.{u} w) p ↔
      ∃ (_ : i.val ≤ j.val), w.slice i j ∈ gsProg kB kP p := by
  induction p generalizing i j with
  | var n =>
    have hn : n < kP := hp
    simp only [evalProg_var, traceModel, Set.mem_ofPred_eq, gsProg_var, hn, ↓reduceDIte, mem_gsVar]
    constructor
    · rintro ⟨hlt, hj, hval⟩
      refine ⟨by omega, w.atomAt j, ?_⟩
      simp only [GString.slice]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_singleton]; omega
      · intro idx h1 h2
        have hidx : idx = 0 := Nat.lt_one_iff.mp h2
        subst hidx
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
        apply Prod.ext
        · exact Fin.ext hval
        · exact (atomAt_succ w j i.val hj).symm
    · rintro ⟨hij, β, hsteps⟩
      simp only [GString.slice] at hsteps
      have hlen : ((w.steps.drop i.val).take (j.val - i.val)).length = 1 := by
        rw [hsteps]; rfl
      simp only [List.length_take, List.length_drop] at hlen
      have hj : j.val = i.val + 1 := by omega
      have hlt : i.val < w.steps.length := by omega
      have hget := congrArg (fun l ↦ l[0]?) hsteps
      have h0 : 0 < ((w.steps.drop i.val).take (j.val - i.val)).length := by
        simp only [List.length_take, List.length_drop]; omega
      rw [List.getElem?_eq_getElem h0] at hget
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem?_cons_zero,
        Option.some.injEq] at hget
      exact ⟨hlt, hj, congrArg (fun x ↦ x.1.val) hget⟩
  | ofTest b =>
    simp only [evalProg_ofTest, evalTest_traceModel w hp, gsProg_ofTest, mem_gsTest, GString.slice]
    constructor
    · rintro ⟨rfl, hev⟩
      exact ⟨le_rfl, by simp, hev⟩
    · rintro ⟨hij, hnil, hev⟩
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_drop, List.length_nil] at hlen
      exact ⟨Fin.ext (by omega), hev⟩
  | choice p₁ p₂ ih1 ih2 =>
    simp only [evalProg_choice, Set.mem_union, ih1 hp.1, ih2 hp.2, gsProg_choice]
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, h2⟩)
      · exact ⟨h, Or.inl h1⟩
      · exact ⟨h, Or.inr h2⟩
    · rintro ⟨h, h1 | h2⟩
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  | seq p₁ p₂ ih1 ih2 =>
    simp only [evalProg_seq, SetRel.mem_comp, gsProg_seq]
    constructor
    · rintro ⟨⟨m⟩, h1, h2⟩
      rcases (ih1 hp.1 i m).mp h1 with ⟨him, hw1⟩
      rcases (ih2 hp.2 m j).mp h2 with ⟨hmj, hw2⟩
      exact ⟨le_trans him hmj, w.slice i m, hw1, w.slice m j, hw2,
        slice_last w i m him, (slice_concat w i m j him hmj).symm⟩
    · rintro ⟨hij, w₁, hw₁, w₂, hw₂, h12, hcat⟩
      rcases slice_split w i j hij h12 hcat.symm with ⟨m, him, hmj, rfl, rfl⟩
      exact ⟨ULift.up m, (ih1 hp.1 i m).mpr ⟨him, hw₁⟩, (ih2 hp.2 m j).mpr ⟨hmj, hw₂⟩⟩
  | plus p ih =>
    simp only [evalProg_plus, mem_relPlus, gsProg_plus]
    constructor
    · intro htr
      have hgen : ∀ x y : ULift.{u} (Fin (w.steps.length + 1)),
          Relation.TransGen (fun a b ↦ (a, b) ∈ evalProg (traceModel.{u} w) p) x y →
          ∃ (_ : x.down.val ≤ y.down.val), w.slice x.down y.down ∈ gsPlus (gsProg kB kP p) := by
        intro x y h
        induction h with
        | single hstep =>
          rcases (ih hp x.down _).mp hstep with ⟨hle, hmem⟩
          exact ⟨hle, subset_gsPlus _ hmem⟩
        | @tail b c _ hstep ih' =>
          rcases ih' with ⟨h1, hmem1⟩
          rcases (ih hp b.down c.down).mp hstep with ⟨h2, hmem2⟩
          refine ⟨le_trans h1 h2, gsPlus_coalesce_subset _ ⟨w.slice x.down b.down, hmem1,
            w.slice b.down c.down, subset_gsPlus _ hmem2, slice_last w x.down b.down h1,
            (slice_concat w x.down b.down c.down h1 h2).symm⟩⟩
      exact hgen (ULift.up i) (ULift.up j) htr
    · rintro ⟨hij, hplus⟩
      rcases Set.mem_iUnion.mp hplus with ⟨n, hn⟩
      clear hplus
      induction n generalizing i with
      | zero =>
        rw [gsPow_one] at hn
        exact Relation.TransGen.single ((ih hp i j).mpr ⟨hij, hn⟩)
      | succ n ihn =>
        rcases hn with ⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩
        rcases slice_split w i j hij h12 hcat.symm with ⟨m, him, hmj, rfl, rfl⟩
        exact Relation.TransGen.head ((ih hp i m).mpr ⟨him, hw₁⟩) (ihn m hmj hw₂)

/-- Predicate stating that all programs in a normalized environment satisfy `VarsLt kB kP`. -/
private def NormVarsLt (kB kP : ℕ) (r₀ : SProg) (segs : List (SProg × SProg)) : Prop :=
  r₀.VarsLt kB kP ∧ ∀ pr ∈ segs, pr.1.VarsLt kB kP ∧ pr.2.VarsLt kB kP

private theorem mem_evalEnv_traceModel_of_mem_seqLang {kB kP : ℕ} (w : GString kB kP)
    {r₀ : SProg} {segs : List (SProg × SProg)} (hvars : NormVarsLt kB kP r₀ segs)
    (i : Fin (w.steps.length + 1))
    (hw : w.slice i ⟨w.steps.length, Nat.lt_succ_self _⟩ ∈ seqLang kB kP r₀ segs) :
    (ULift.up.{u} i, ULift.up.{u} ⟨w.steps.length, Nat.lt_succ_self _⟩) ∈
      evalEnv (traceModel.{u} w) (normEnv r₀ segs) := by
  let finEnd : Fin (w.steps.length + 1) := ⟨w.steps.length, Nat.lt_succ_self _⟩
  have hnotr : ∀ (j : Fin (w.steps.length + 1)) {r : SProg}, r.VarsLt kB kP →
      w.slice j finEnd ∉ gsProg kB kP (.seq r (univProg kP)) →
      (ULift.up.{u} j, ULift.up.{u} j) ∈
        evalItem (traceModel.{u} w) (SForm.imp r .zero).toItem := by
    intro j r hr hnot
    rw [evalItem_ofForm, evalForm_imp, evalForm_zero, mem_relImp]
    refine ⟨rfl, fun ⟨m⟩ hm ↦ ?_⟩
    rcases (evalProg_traceModel.{u} w hr j m).mp hm with ⟨hjm, hslice⟩
    apply hnot
    exact ⟨w.slice j m, hslice, w.slice m finEnd, mem_gsProg_univProg _, slice_last w j m hjm,
      (slice_concat w j m finEnd hjm (Nat.le_of_lt_succ m.isLt)).symm⟩
  induction segs generalizing r₀ i with
  | nil =>
    rcases hw with ⟨hone, hnot⟩
    have hlen := congrArg List.length hone
    simp only [GString.slice, List.length_take, List.length_drop, List.length_nil] at hlen
    have hi : i = finEnd := Fin.ext (by dsimp [finEnd]; omega)
    subst hi
    simpa only [normEnv, evalEnv_singleton] using hnotr finEnd hvars.1 hnot
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    rcases hw with ⟨⟨w₁, hw₁, w₂, hw₂, h12, hcat⟩, hnot⟩
    have hpr := hvars.2 (p, r) (List.mem_cons_self ..)
    have htl : NormVarsLt kB kP r tl :=
      ⟨hpr.2, fun x hx ↦ hvars.2 x (List.mem_cons_of_mem _ hx)⟩
    rcases slice_split w i finEnd (Nat.le_of_lt_succ i.isLt) h12 hcat.symm with
      ⟨m, him, _, rfl, rfl⟩
    simp only [normEnv, evalEnv_cons, SetRel.mem_comp]
    refine ⟨ULift.up i, hnotr i hvars.1 hnot, ULift.up m, ?_, ih htl m hw₂⟩
    rw [evalItem_ofProg]
    exact (evalProg_traceModel.{u} w hpr.1 i m).mpr ⟨him, hw₁⟩

private theorem seqLang_eq_empty_of_valid {kB kP : ℕ} {r₀ : SProg} {segs : List (SProg × SProg)}
    (hvars : NormVarsLt kB kP r₀ segs) (hval : Valid.{u} (normEnv r₀ segs) .zero) :
    seqLang kB kP r₀ segs = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hmem := mem_evalEnv_traceModel_of_mem_seqLang.{u} w hvars ⟨0, Nat.zero_lt_succ _⟩
    (by rwa [slice_full])
  have : Nonempty (ULift.{u} (Fin (w.steps.length + 1))) := ⟨ULift.up ⟨0, Nat.zero_lt_succ _⟩⟩
  exact hval (ULift.{u} (Fin (w.steps.length + 1))) (traceModel.{u} w) _ _ hmem

/-! ### Lifting `seqLang = ∅` to a proof in $\mathsf{S}$ -/

private theorem prov_step_choice {kP : ℕ} (Δ : SEnv) (r₀ q : SProg)
    (hq : Provable (Δ ++ [q.toItem]) .zero) :
    Provable (Δ ++ [(SForm.imp r₀ .zero).toItem] ++
      [(SProg.choice q (.seq r₀ (univProg kP))).toItem]) .zero := by
  have h1 : Provable ((Δ ++ [(SForm.imp r₀ .zero).toItem]) ++ [q.toItem] ++ []) .zero := by
    have hw := Provable.wf Δ [q.toItem] (.imp r₀ .zero) .zero hq
    simpa only [List.append_assoc, List.append_nil] using hw
  have h2 : Provable ((Δ ++ [(SForm.imp r₀ .zero).toItem]) ++
      [(SProg.seq r₀ (univProg kP)).toItem] ++ []) .zero := by
    have hi0 : Provable (Δ ++ [r₀.toItem, SForm.zero.toItem] ++ [(univProg kP).toItem]) .zero := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, SForm.toItem_zero] using
        Provable.i0 (Δ ++ [r₀.toItem]) [(univProg kP).toItem] .zero
    have himp := Provable.iImp Δ [(univProg kP).toItem] r₀ .zero .zero hi0
    have hseq := Provable.iSeq (Δ ++ [(SForm.imp r₀ .zero).toItem]) [] r₀ (univProg kP) .zero
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        using himp)
    exact hseq
  simpa only [List.append_nil] using
    Provable.iChoice (Δ ++ [(SForm.imp r₀ .zero).toItem]) [] q (.seq r₀ (univProg kP)) .zero h1 h2

private theorem prov_of_prog_seqLang {kB kP : ℕ} {r₀ : SProg} {segs : List (SProg × SProg)}
    (hvars : NormVarsLt kB kP r₀ segs) (Δ : SEnv) (q : SProg) (hqv : q.VarsLt kB kP)
    (hqlang : gsProg kB kP q = seqLang kB kP r₀ segs)
    (hprov : Provable (Δ ++ [q.toItem]) .zero) :
    Provable (Δ ++ normEnv r₀ segs) .zero := by
  induction segs generalizing Δ r₀ q with
  | nil =>
    have hsub : gsProg kB kP (.ofTest .one) ⊆ gsProg kB kP (.choice q (.seq r₀ (univProg kP))) := by
      intro w hw
      have hone : w ∈ gsOne := hw.1
      rw [gsProg_choice, Set.mem_union, hqlang, seqLang]
      by_cases hr : w ∈ gsProg kB kP (.seq r₀ (univProg kP))
      · exact Or.inr hr
      · exact Or.inl ⟨hone, hr⟩
    have hle : ProgLe (.ofTest .one) (.choice q (.seq r₀ (univProg kP))) :=
      left_handed_kat_completeness (STest.varsLt_one kB)
        ⟨hqv, hvars.1, univProg_varsLt kB kP⟩ hsub
    have h1 : Provable ((Δ ++ [(SForm.imp r₀ .zero).toItem]) ++
        [(SProg.ofTest .one).toItem]) .zero :=
      hle (Δ ++ [(SForm.imp r₀ .zero).toItem]) .zero
        (prov_step_choice (kP := kP) Δ r₀ q hprov)
    have hcut := Provable.cut (Δ ++ [(SForm.imp r₀ .zero).toItem]) [] STest.one.toForm .zero
      (prov_one _)
      (by simpa only [List.append_nil, SForm.toItem_toForm, SProg.toItem_ofTest] using h1)
    simpa only [List.append_nil, normEnv] using hcut
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    have hpr := hvars.2 (p, r) (List.mem_cons_self ..)
    have htl : NormVarsLt kB kP r tl :=
      ⟨hpr.2, fun x hx ↦ hvars.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨q', hq'v, hq'lang⟩ := exists_prog_seqLang kB kP r tl
    have hsub : gsProg kB kP (.seq p q') ⊆ gsProg kB kP (.choice q (.seq r₀ (univProg kP))) := by
      intro w hw
      rw [gsProg_seq, hq'lang] at hw
      rw [gsProg_choice, Set.mem_union, hqlang, seqLang]
      by_cases hr : w ∈ gsProg kB kP (.seq r₀ (univProg kP))
      · exact Or.inr hr
      · exact Or.inl ⟨hw, hr⟩
    have hle : ProgLe (.seq p q') (.choice q (.seq r₀ (univProg kP))) :=
      left_handed_kat_completeness ⟨hpr.1, hq'v⟩ ⟨hqv, hvars.1, univProg_varsLt kB kP⟩ hsub
    have hseq := hle (Δ ++ [(SForm.imp r₀ .zero).toItem]) .zero
      (prov_step_choice (kP := kP) Δ r₀ q hprov)
    have he := Provable.eSeq (Δ ++ [(SForm.imp r₀ .zero).toItem]) [] p q' .zero
      (by simpa only [List.append_nil] using hseq)
    have hnext : Provable ((Δ ++ [(SForm.imp r₀ .zero).toItem, p.toItem]) ++ [q'.toItem]) .zero :=
      by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using he
    have hind := ih htl (Δ ++ [(SForm.imp r₀ .zero).toItem, p.toItem]) q' hq'v hq'lang hnext
    simpa only [normEnv, List.append_assoc, List.cons_append, List.nil_append] using hind

/-- **Theorem 1 (Kozen-Tiuryn Relational Completeness)** (`thm:KT-completeness`,
`main.tex:183-185`): a sequent `Γ ⊢ f` is provable in $\mathsf{S}$ if and only if it is valid
in all Kozen-Tiuryn binary relational models. -/
theorem kozen_tiuryn_completeness (Γ : SEnv) (f : SForm) :
    Provable Γ f ↔ Valid.{u} Γ f := by
  refine ⟨soundness.{u}, fun hval ↦ ?_⟩
  obtain ⟨r₀, segs, hprov_iff, hval_iff⟩ := normalize_sequent.{u} Γ f
  rw [← hprov_iff]
  have hvalNorm : Valid.{u} (normEnv r₀ segs) .zero := hval_iff.mpr hval
  let kB : ℕ := segs.foldl (fun acc pr ↦ max acc (max pr.1.boundB pr.2.boundB)) r₀.boundB
  let kP : ℕ := segs.foldl (fun acc pr ↦ max acc (max pr.1.boundP pr.2.boundP)) r₀.boundP
  have hfold : ∀ (l : List (SProg × SProg)) (acc : ℕ) (fn : SProg × SProg → ℕ),
      acc ≤ l.foldl (fun a pr ↦ max a (fn pr)) acc ∧
      ∀ pr ∈ l, fn pr ≤ l.foldl (fun a pr ↦ max a (fn pr)) acc := by
    intro l
    induction l with
    | nil => intro acc _; exact ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons hd tl ih =>
      intro acc fn
      rcases ih (max acc (fn hd)) fn with ⟨h1, h2⟩
      refine ⟨le_trans (le_max_left _ _) h1, fun pr hpr ↦ ?_⟩
      rcases List.mem_cons.mp hpr with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 pr hmem
  have hB := hfold segs r₀.boundB (fun pr ↦ max pr.1.boundB pr.2.boundB)
  have hP := hfold segs r₀.boundP (fun pr ↦ max pr.1.boundP pr.2.boundP)
  have hvars : NormVarsLt kB kP r₀ segs := by
    refine ⟨SProg.varsLt_of_bounds hB.1 hP.1, fun pr hpr ↦ ?_⟩
    exact ⟨SProg.varsLt_of_bounds (le_trans (le_max_left _ _) (hB.2 pr hpr))
            (le_trans (le_max_left _ _) (hP.2 pr hpr)),
           SProg.varsLt_of_bounds (le_trans (le_max_right _ _) (hB.2 pr hpr))
            (le_trans (le_max_right _ _) (hP.2 pr hpr))⟩
  have hempty : seqLang kB kP r₀ segs = ∅ := seqLang_eq_empty_of_valid.{u} hvars hvalNorm
  have h0lang : gsProg kB kP (.ofTest .zero) = seqLang kB kP r₀ segs := by
    rw [hempty, gsProg_zero]
  have h0prov : Provable ([] ++ [(SProg.ofTest .zero).toItem]) .zero := by
    simpa only [List.nil_append, List.append_nil, SProg.toItem_ofTest, STest.toItem_zero] using
      Provable.i0 [] [] .zero
  simpa only [List.nil_append] using
    prov_of_prog_seqLang hvars [] (.ofTest .zero) trivial h0lang h0prov

end Papers.arxiv_2209_10610
