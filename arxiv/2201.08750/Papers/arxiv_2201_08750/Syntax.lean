module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.Defs

/-!
# Formal Languages `CO`, `COv`, `COd` and Context/Template Infrastructure

Defines the syntax of the three causal-observational formal languages `CO`, `COv`, and `COd`,
canonical embeddings between them, `cf`-free predicates, finite conjunction/disjunction
combinators, finite-domain intervention antecedents (`antOfFinset`, `allAntsForVars`), and positive
one-hole contexts (`CODCtx`) and multi-hole templates (`CODTemplate`) for `COd`.

## Main declarations

- `Papers.arxiv_2201_08750.FormulaCO`, `Papers.arxiv_2201_08750.FormulaCOV`,
  `Papers.arxiv_2201_08750.FormulaCOD`
- `Papers.arxiv_2201_08750.FormulaCO.toCOV`, `Papers.arxiv_2201_08750.FormulaCO.toCOD`,
  `Papers.arxiv_2201_08750.FormulaCOD.toCOV`
- `Papers.arxiv_2201_08750.FormulaCO.IsCfFree`, `Papers.arxiv_2201_08750.FormulaCOV.IsCfFree`,
  `Papers.arxiv_2201_08750.FormulaCOD.IsCfFree`
- `Papers.arxiv_2201_08750.FormulaCO.neq`, `Papers.arxiv_2201_08750.FormulaCO.bot`,
  `Papers.arxiv_2201_08750.FormulaCO.top`, `Papers.arxiv_2201_08750.FormulaCO.selImp`,
  `Papers.arxiv_2201_08750.FormulaCO.eqSeq`, `Papers.arxiv_2201_08750.FormulaCO.bigAnd`,
  `Papers.arxiv_2201_08750.FormulaCO.bigOr`
- `Papers.arxiv_2201_08750.FormulaCOV.bigAnd`, `Papers.arxiv_2201_08750.FormulaCOV.bigOr`,
  `Papers.arxiv_2201_08750.FormulaCOV.bigVvee`
- `Papers.arxiv_2201_08750.FormulaCOD.conAtom`, `Papers.arxiv_2201_08750.FormulaCOD.bigAnd`,
  `Papers.arxiv_2201_08750.FormulaCOD.bigOr`
- `Papers.arxiv_2201_08750.antOfFinset`, `Papers.arxiv_2201_08750.allAntsForVars`,
  `Papers.arxiv_2201_08750.CODCtx`, `Papers.arxiv_2201_08750.CODTemplate`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section : `FormulaCO`, `FormulaCOV`, `FormulaCOD`, `FormulaCO.neq`,
    `FormulaCO.bot`, `FormulaCO.selImp`.
  - Section , Equations `\eqref{dep_atm_dfnable_vvee}` &
    `\eqref{con_atm_dfnable_vvee}`: `FormulaCOD.conAtom`, `FormulaCOD.toCOV`.
  - Section : `CODCtx`, `CODTemplate`.

## Formalization Notes

None in syntax or context/template definitions.
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

section Syntax
variable {sig : CausalSignature.{u, v}}

/-! ### Finite-Domain Intervention Antecedent Helpers -/

/-- Intervention antecedent list fixing each variable `w ∈ X` to `s w`. -/
noncomputable def antOfFinset (X : Finset sig.Dom) (s : Assignment sig) :
    List (Σ w : sig.Dom, sig.Ran w) :=
  X.toList.map fun w ↦ ⟨w, s w⟩

@[simp] theorem mem_antOfFinset_iff {X : Finset sig.Dom} {s : Assignment sig}
    {p : Σ w : sig.Dom, sig.Ran w} :
    p ∈ antOfFinset X s ↔ ∃ w ∈ X, p = ⟨w, s w⟩ := by
  simp [antOfFinset, eq_comm]

theorem isConsistentAnt_antOfFinset (X : Finset sig.Dom) (s : Assignment sig) :
    IsConsistentAnt (antOfFinset X s) := by
  rintro p hp q hq hpq
  obtain ⟨w₁, -, rfl⟩ := mem_antOfFinset_iff.mp hp
  obtain ⟨w₂, -, rfl⟩ := mem_antOfFinset_iff.mp hq
  dsimp at hpq
  subst hpq
  rfl

@[simp] theorem antVars_antOfFinset (X : Finset sig.Dom) (s : Assignment sig) :
    antVars (antOfFinset X s) = (X : Set sig.Dom) := by
  ext w
  simp only [mem_antVars_iff, mem_antOfFinset_iff, Finset.mem_coe]
  constructor
  · rintro ⟨x, v, hv, h⟩
    cases h
    exact hv
  · intro hw
    exact ⟨s w, w, hw, rfl⟩

theorem antToMap_antOfFinset_of_mem {X : Finset sig.Dom} {s : Assignment sig} {w : sig.Dom}
    (hw : w ∈ X) : antToMap (antOfFinset X s) w = some (s w) :=
  (antToMap_eq_some_iff (isConsistentAnt_antOfFinset X s) w (s w)).mpr
    (mem_antOfFinset_iff.mpr ⟨w, hw, rfl⟩)

theorem antToMap_antOfFinset_of_notMem {X : Finset sig.Dom} {s : Assignment sig} {w : sig.Dom}
    (hw : w ∉ X) : antToMap (antOfFinset X s) w = none := by
  rw [antToMap_eq_none_iff_not_mem_antVars, antVars_antOfFinset]
  exact hw

@[simp] theorem antOfFinset_empty (s : Assignment sig) : antOfFinset ∅ s = [] := by
  simp [antOfFinset]

/-- All equality lists assigning values to each variable in `xs` in order. -/
noncomputable def allAntsForVars : List sig.Dom → List (List (Σ w : sig.Dom, sig.Ran w))
  | [] => [[]]
  | w :: ws =>
    (Finset.univ : Finset (sig.Ran w)).toList.flatMap fun val ↦
      (allAntsForVars ws).map (⟨w, val⟩ :: ·)

@[simp] theorem allAntsForVars_nil :
    allAntsForVars ([] : List sig.Dom) = [[]] := rfl

@[simp] theorem allAntsForVars_cons (w : sig.Dom) (ws : List sig.Dom) :
    allAntsForVars (w :: ws) =
      (Finset.univ : Finset (sig.Ran w)).toList.flatMap fun val ↦
        (allAntsForVars ws).map (⟨w, val⟩ :: ·) := rfl

theorem allAntsForVars_ne_nil (ws : List sig.Dom) : allAntsForVars ws ≠ [] := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [allAntsForVars_cons, ne_eq, List.flatMap_eq_nil_iff, not_forall,
      Finset.mem_toList, Finset.mem_univ, forall_true_left, List.map_eq_nil_iff]
    exact ⟨Classical.arbitrary (sig.Ran w), ih⟩

theorem exists_mem_allAntsForVars_agree (ws : List sig.Dom) (s : Assignment sig) :
    ∃ vals ∈ allAntsForVars ws, ∀ p ∈ vals, s p.1 = p.2 := by
  induction ws with
  | nil => exact ⟨[], by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons w ws ih =>
    obtain ⟨vals, hmem, hagree⟩ := ih
    refine ⟨⟨w, s w⟩ :: vals, ?_, ?_⟩
    · simp only [allAntsForVars_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        List.mem_map, true_and]
      exact ⟨s w, vals, hmem, rfl⟩
    · rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hagree p hp'

theorem mem_allAntsForVars_agree_of_vars_eq {ws : List sig.Dom}
    {vals : List (Σ w : sig.Dom, sig.Ran w)} (hmem : vals ∈ allAntsForVars ws)
    {s t : Assignment sig} (hs : ∀ p ∈ vals, s p.1 = p.2) (hst : ∀ w ∈ ws, s w = t w) :
    ∀ p ∈ vals, t p.1 = p.2 := by
  induction ws generalizing vals with
  | nil =>
    simp only [allAntsForVars_nil, List.mem_singleton] at hmem
    subst hmem
    intro _ h; cases h
  | cons w ws ih =>
    simp only [allAntsForVars_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at hmem
    obtain ⟨val, vals', hvals', rfl⟩ := hmem
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [← hst w List.mem_cons_self]
      exact hs ⟨w, val⟩ List.mem_cons_self
    · exact ih hvals' (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))
        (fun u hu ↦ hst u (List.mem_cons_of_mem _ hu)) p hp'

theorem vars_agree_of_mem_allAntsForVars {ws : List sig.Dom}
    {vals : List (Σ w : sig.Dom, sig.Ran w)} (hmem : vals ∈ allAntsForVars ws)
    {s t : Assignment sig} (hs : ∀ p ∈ vals, s p.1 = p.2) (ht : ∀ p ∈ vals, t p.1 = p.2) :
    ∀ w ∈ ws, s w = t w := by
  induction ws generalizing vals with
  | nil => intro _ h; cases h
  | cons w ws ih =>
    simp only [allAntsForVars_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at hmem
    obtain ⟨val, vals', hvals', rfl⟩ := hmem
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact (hs ⟨u, val⟩ List.mem_cons_self).trans (ht ⟨u, val⟩ List.mem_cons_self).symm
    · exact ih hvals' (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) u hu'

/-! ### Formal Languages: `CO`, `COv`, and `COd` -/

/-- Formulas of the basic causal-observational language `CO[σ]`. -/
inductive FormulaCO (sig : CausalSignature.{u, v}) : Type (max u v) where
  /-- Atomic equality `X = x`. -/
  | eq (w : sig.Dom) (x : sig.Ran w) : FormulaCO sig
  /-- Negation `¬ α`. -/
  | neg (α : FormulaCO sig) : FormulaCO sig
  /-- Conjunction `α ∧ β`. -/
  | and (α β : FormulaCO sig) : FormulaCO sig
  /-- Tensor disjunction `α ∨ β`. -/
  | or (α β : FormulaCO sig) : FormulaCO sig
  /-- Interventionist counterfactual `X = x □→ α`. -/
  | cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) : FormulaCO sig

/-- Formulas of the causal-observational language `COv[σ]` extended with global disjunction `⋎`. -/
inductive FormulaCOV (sig : CausalSignature.{u, v}) : Type (max u v) where
  /-- Atomic equality `X = x`. -/
  | eq (w : sig.Dom) (x : sig.Ran w) : FormulaCOV sig
  /-- Negation `¬ α` restricted to `CO` subformulas `α`. -/
  | neg (α : FormulaCO sig) : FormulaCOV sig
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FormulaCOV sig) : FormulaCOV sig
  /-- Tensor disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FormulaCOV sig) : FormulaCOV sig
  /-- Global (inquisitive) disjunction `φ ⋎ ψ`. -/
  | vvee (φ ψ : FormulaCOV sig) : FormulaCOV sig
  /-- Interventionist counterfactual `X = x □→ φ`. -/
  | cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOV sig) : FormulaCOV sig

/-- Formulas of the causal-observational language `COd[σ]` extended with dependence atoms `=(X; Y)`.
-/
inductive FormulaCOD (sig : CausalSignature.{u, v}) : Type (max u v) where
  /-- Atomic equality `X = x`. -/
  | eq (w : sig.Dom) (x : sig.Ran w) : FormulaCOD sig
  /-- Dependence atom `=(X; Y)` (`con` atom when `X = []`). -/
  | dep (xs : List sig.Dom) (y : sig.Dom) : FormulaCOD sig
  /-- Negation `¬ α` restricted to `CO` subformulas `α`. -/
  | neg (α : FormulaCO sig) : FormulaCOD sig
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FormulaCOD sig) : FormulaCOD sig
  /-- Tensor disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FormulaCOD sig) : FormulaCOD sig
  /-- Interventionist counterfactual `X = x □→ φ`. -/
  | cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOD sig) : FormulaCOD sig

namespace FormulaCO

/-- Embed `FormulaCO` into `FormulaCOV`. -/
def toCOV : FormulaCO sig → FormulaCOV sig
  | .eq w x => .eq w x
  | .neg α => .neg α
  | .and α β => .and α.toCOV β.toCOV
  | .or α β => .or α.toCOV β.toCOV
  | .cf ant α => .cf ant α.toCOV

/-- Embed `FormulaCO` into `FormulaCOD`. -/
def toCOD : FormulaCO sig → FormulaCOD sig
  | .eq w x => .eq w x
  | .neg α => .neg α
  | .and α β => .and α.toCOD β.toCOD
  | .or α β => .or α.toCOD β.toCOD
  | .cf ant α => .cf ant α.toCOD

@[simp] lemma toCOV_eq (w : sig.Dom) (x : sig.Ran w) :
    (eq w x).toCOV = FormulaCOV.eq w x := rfl
@[simp] lemma toCOV_neg (α : FormulaCO sig) : (neg α).toCOV = FormulaCOV.neg α := rfl
@[simp] lemma toCOV_and (α β : FormulaCO sig) :
    (and α β).toCOV = FormulaCOV.and α.toCOV β.toCOV := rfl
@[simp] lemma toCOV_or (α β : FormulaCO sig) :
    (or α β).toCOV = FormulaCOV.or α.toCOV β.toCOV := rfl
@[simp] lemma toCOV_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) :
    (cf ant α).toCOV = FormulaCOV.cf ant α.toCOV := rfl

@[simp] lemma toCOD_eq (w : sig.Dom) (x : sig.Ran w) :
    (eq w x).toCOD = FormulaCOD.eq w x := rfl
@[simp] lemma toCOD_neg (α : FormulaCO sig) : (neg α).toCOD = FormulaCOD.neg α := rfl
@[simp] lemma toCOD_and (α β : FormulaCO sig) :
    (and α β).toCOD = FormulaCOD.and α.toCOD β.toCOD := rfl
@[simp] lemma toCOD_or (α β : FormulaCO sig) :
    (or α β).toCOD = FormulaCOD.or α.toCOD β.toCOD := rfl
@[simp] lemma toCOD_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) :
    (cf ant α).toCOD = FormulaCOD.cf ant α.toCOD := rfl

theorem toCOV_injective : Function.Injective (toCOV (sig := sig)) := by
  intro a b h
  induction a generalizing b with
  | eq => cases b <;> cases h; rfl
  | neg => cases b <;> cases h; rfl
  | and _ _ ih1 ih2 =>
    cases b with
    | and =>
      simp only [toCOV_and, FormulaCOV.and.injEq] at h
      exact congrArg₂ and (ih1 h.1) (ih2 h.2)
    | _ => simp [toCOV] at h
  | or _ _ ih1 ih2 =>
    cases b with
    | or =>
      simp only [toCOV_or, FormulaCOV.or.injEq] at h
      exact congrArg₂ or (ih1 h.1) (ih2 h.2)
    | _ => simp [toCOV] at h
  | cf _ _ ih =>
    cases b with
    | cf =>
      simp only [toCOV_cf, FormulaCOV.cf.injEq] at h
      obtain ⟨rfl, hα⟩ := h
      exact congrArg (cf _) (ih hα)
    | _ => simp [toCOV] at h

theorem toCOD_injective : Function.Injective (toCOD (sig := sig)) := by
  intro a b h
  induction a generalizing b with
  | eq => cases b <;> cases h; rfl
  | neg => cases b <;> cases h; rfl
  | and _ _ ih1 ih2 =>
    cases b with
    | and =>
      simp only [toCOD_and, FormulaCOD.and.injEq] at h
      exact congrArg₂ and (ih1 h.1) (ih2 h.2)
    | _ => simp [toCOD] at h
  | or _ _ ih1 ih2 =>
    cases b with
    | or =>
      simp only [toCOD_or, FormulaCOD.or.injEq] at h
      exact congrArg₂ or (ih1 h.1) (ih2 h.2)
    | _ => simp [toCOD] at h
  | cf _ _ ih =>
    cases b with
    | cf =>
      simp only [toCOD_cf, FormulaCOD.cf.injEq] at h
      obtain ⟨rfl, hα⟩ := h
      exact congrArg (cf _) (ih hα)
    | _ => simp [toCOD] at h

@[simp] lemma toCOV_inj {α β : FormulaCO sig} : α.toCOV = β.toCOV ↔ α = β :=
  toCOV_injective.eq_iff

@[simp] lemma toCOD_inj {α β : FormulaCO sig} : α.toCOD = β.toCOD ↔ α = β :=
  toCOD_injective.eq_iff

/-- Predicate expressing that a `CO` formula has no occurrences of counterfactual `□→`. -/
def IsCfFree : FormulaCO sig → Prop
  | .eq _ _ => True
  | .neg α => α.IsCfFree
  | .and α β => α.IsCfFree ∧ β.IsCfFree
  | .or α β => α.IsCfFree ∧ β.IsCfFree
  | .cf _ _ => False

@[simp] lemma isCfFree_eq (w : sig.Dom) (x : sig.Ran w) : (eq w x).IsCfFree := trivial
@[simp] lemma isCfFree_neg (α : FormulaCO sig) : (neg α).IsCfFree ↔ α.IsCfFree := .rfl
@[simp] lemma isCfFree_and (α β : FormulaCO sig) :
    (and α β).IsCfFree ↔ α.IsCfFree ∧ β.IsCfFree := .rfl
@[simp] lemma isCfFree_or (α β : FormulaCO sig) :
    (or α β).IsCfFree ↔ α.IsCfFree ∧ β.IsCfFree := .rfl
@[simp] lemma isCfFree_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) :
    (cf ant α).IsCfFree ↔ False := .rfl

/-- Syntactic inequality `w ≠ x := ¬(w = x)`. -/
def neq (w : sig.Dom) (x : sig.Ran w) : FormulaCO sig := .neg (.eq w x)

@[simp] lemma neq_def (w : sig.Dom) (x : sig.Ran w) : neq w x = .neg (.eq w x) := rfl

/-- Canonical falsum `⊥ := w₀ = x₀ ∧ ¬(w₀ = x₀)` over a nonempty signature. -/
noncomputable def bot (sig : CausalSignature.{u, v}) : FormulaCO sig :=
  let w₀ := Classical.arbitrary sig.Dom
  let x₀ := Classical.arbitrary (sig.Ran w₀)
  .and (.eq w₀ x₀) (.neg (.eq w₀ x₀))

/-- Canonical verum `⊤ := ¬⊥`. -/
noncomputable def top (sig : CausalSignature.{u, v}) : FormulaCO sig :=
  .neg (bot sig)

lemma bot_def (sig : CausalSignature.{u, v}) :
    bot sig = .and (.eq (Classical.arbitrary sig.Dom)
      (Classical.arbitrary (sig.Ran (Classical.arbitrary sig.Dom))))
      (.neg (.eq (Classical.arbitrary sig.Dom)
        (Classical.arbitrary (sig.Ran (Classical.arbitrary sig.Dom))))) := rfl

lemma top_def (sig : CausalSignature.{u, v}) : top sig = .neg (bot sig) := rfl

@[simp] theorem isCfFree_bot : (bot sig).IsCfFree := by simp [bot_def]
@[simp] theorem isCfFree_top : (top sig).IsCfFree := by simp [top_def]

/-- Selective implication `α ⊃ β := ¬α ∨ β`. -/
def selImp (α β : FormulaCO sig) : FormulaCO sig := .or (.neg α) β

@[simp] lemma selImp_def (α β : FormulaCO sig) : selImp α β = .or (.neg α) β := rfl

/-- Conjunction of an equality list `X = x`. Returns `top` for the empty list. -/
noncomputable def eqSeq (sig : CausalSignature.{u, v}) :
    List (Σ w : sig.Dom, sig.Ran w) → FormulaCO sig
  | [] => top sig
  | [p] => .eq p.1 p.2
  | p :: q :: ps => .and (.eq p.1 p.2) (eqSeq sig (q :: ps))

@[simp] lemma eqSeq_nil : eqSeq sig [] = top sig := rfl
@[simp] lemma eqSeq_singleton (p : Σ w : sig.Dom, sig.Ran w) :
    eqSeq sig [p] = .eq p.1 p.2 := rfl
@[simp] lemma eqSeq_cons_cons (p q : Σ w : sig.Dom, sig.Ran w)
    (ps : List (Σ w : sig.Dom, sig.Ran w)) :
    eqSeq sig (p :: q :: ps) = .and (.eq p.1 p.2) (eqSeq sig (q :: ps)) := rfl

@[simp] theorem isCfFree_eqSeq (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    (eqSeq sig ant).IsCfFree := by
  match ant with
  | [] | [p] => simp
  | p :: q :: ps => simpa using isCfFree_eqSeq (q :: ps)

/-- Finite conjunction over a list of `CO` formulas (`top` on empty list). -/
noncomputable def bigAnd (sig : CausalSignature.{u, v}) : List (FormulaCO sig) → FormulaCO sig
  | [] => top sig
  | [α] => α
  | α :: β :: rest => .and α (bigAnd sig (β :: rest))

/-- Finite tensor disjunction over a list of `CO` formulas (`bot` on empty list). -/
noncomputable def bigOr (sig : CausalSignature.{u, v}) : List (FormulaCO sig) → FormulaCO sig
  | [] => bot sig
  | [α] => α
  | α :: β :: rest => .or α (bigOr sig (β :: rest))

@[simp] lemma bigAnd_nil : bigAnd sig [] = top sig := rfl
@[simp] lemma bigAnd_singleton (α : FormulaCO sig) : bigAnd sig [α] = α := rfl
@[simp] lemma bigAnd_cons_cons (α β : FormulaCO sig) (rest : List (FormulaCO sig)) :
    bigAnd sig (α :: β :: rest) = .and α (bigAnd sig (β :: rest)) := rfl

@[simp] lemma bigOr_nil : bigOr sig [] = bot sig := rfl
@[simp] lemma bigOr_singleton (α : FormulaCO sig) : bigOr sig [α] = α := rfl
@[simp] lemma bigOr_cons_cons (α β : FormulaCO sig) (rest : List (FormulaCO sig)) :
    bigOr sig (α :: β :: rest) = .or α (bigOr sig (β :: rest)) := rfl

@[simp] theorem isCfFree_bigAnd (l : List (FormulaCO sig)) :
    (bigAnd sig l).IsCfFree ↔ ∀ α ∈ l, α.IsCfFree := by
  match l with
  | [] | [α] => simp
  | α :: β :: rest =>
    have ih := isCfFree_bigAnd (β :: rest)
    simp only [bigAnd_cons_cons, isCfFree_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp] theorem isCfFree_bigOr (l : List (FormulaCO sig)) :
    (bigOr sig l).IsCfFree ↔ ∀ α ∈ l, α.IsCfFree := by
  match l with
  | [] | [α] => simp
  | α :: β :: rest =>
    have ih := isCfFree_bigOr (β :: rest)
    simp only [bigOr_cons_cons, isCfFree_or, ih, List.mem_cons, forall_eq_or_imp]

/-- Characteristic conjunction `⋀_{V ∈ Dom} V = s(V)` of an assignment `s`. -/
noncomputable def eqAssign (s : Assignment sig) : FormulaCO sig :=
  bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map fun w ↦ .eq w (s w))

lemma eqAssign_def (s : Assignment sig) :
    eqAssign s = bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map fun w ↦ .eq w (s w)) :=
  rfl

@[simp] theorem isCfFree_eqAssign (s : Assignment sig) : (eqAssign s).IsCfFree := by
  simp [eqAssign]

end FormulaCO

namespace FormulaCOV

/-- Predicate expressing that a `COv` formula has no occurrences of counterfactual `□→`. -/
def IsCfFree : FormulaCOV sig → Prop
  | .eq _ _ => True
  | .neg α => α.IsCfFree
  | .and φ ψ | .or φ ψ | .vvee φ ψ => φ.IsCfFree ∧ ψ.IsCfFree
  | .cf _ _ => False

@[simp] lemma isCfFree_eq (w : sig.Dom) (x : sig.Ran w) : (eq w x).IsCfFree := trivial
@[simp] lemma isCfFree_neg (α : FormulaCO sig) : (neg α).IsCfFree ↔ α.IsCfFree := .rfl
@[simp] lemma isCfFree_and (φ ψ : FormulaCOV sig) :
    (and φ ψ).IsCfFree ↔ φ.IsCfFree ∧ ψ.IsCfFree := .rfl
@[simp] lemma isCfFree_or (φ ψ : FormulaCOV sig) :
    (or φ ψ).IsCfFree ↔ φ.IsCfFree ∧ ψ.IsCfFree := .rfl
@[simp] lemma isCfFree_vvee (φ ψ : FormulaCOV sig) :
    (vvee φ ψ).IsCfFree ↔ φ.IsCfFree ∧ ψ.IsCfFree := .rfl
@[simp] lemma isCfFree_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOV sig) :
    (cf ant φ).IsCfFree ↔ False := .rfl

@[simp] theorem isCfFree_toCOV (α : FormulaCO sig) : α.toCOV.IsCfFree ↔ α.IsCfFree := by
  induction α <;> simp [*]

/-- Selective implication `α ⊃ φ := ¬α ∨ φ`. -/
def selImp (α : FormulaCO sig) (φ : FormulaCOV sig) : FormulaCOV sig := .or (.neg α) φ

@[simp] lemma selImp_def (α : FormulaCO sig) (φ : FormulaCOV sig) :
    selImp α φ = .or (.neg α) φ := rfl

/-- Finite conjunction over a list of `COv` formulas (`top` on empty list). -/
noncomputable def bigAnd (sig : CausalSignature.{u, v}) : List (FormulaCOV sig) → FormulaCOV sig
  | [] => (FormulaCO.top sig).toCOV
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (bigAnd sig (ψ :: rest))

/-- Finite tensor disjunction over a list of `COv` formulas (`bot` on empty list). -/
noncomputable def bigOr (sig : CausalSignature.{u, v}) : List (FormulaCOV sig) → FormulaCOV sig
  | [] => (FormulaCO.bot sig).toCOV
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (bigOr sig (ψ :: rest))

/-- Finite global disjunction over a list of `COv` formulas (`bot` on empty list). -/
noncomputable def bigVvee (sig : CausalSignature.{u, v}) : List (FormulaCOV sig) → FormulaCOV sig
  | [] => (FormulaCO.bot sig).toCOV
  | [φ] => φ
  | φ :: ψ :: rest => .vvee φ (bigVvee sig (ψ :: rest))

@[simp] lemma bigAnd_nil : bigAnd sig [] = (FormulaCO.top sig).toCOV := rfl
@[simp] lemma bigAnd_singleton (φ : FormulaCOV sig) : bigAnd sig [φ] = φ := rfl
@[simp] lemma bigAnd_cons_cons (φ ψ : FormulaCOV sig) (rest : List (FormulaCOV sig)) :
    bigAnd sig (φ :: ψ :: rest) = .and φ (bigAnd sig (ψ :: rest)) := rfl

@[simp] lemma bigOr_nil : bigOr sig [] = (FormulaCO.bot sig).toCOV := rfl
@[simp] lemma bigOr_singleton (φ : FormulaCOV sig) : bigOr sig [φ] = φ := rfl
@[simp] lemma bigOr_cons_cons (φ ψ : FormulaCOV sig) (rest : List (FormulaCOV sig)) :
    bigOr sig (φ :: ψ :: rest) = .or φ (bigOr sig (ψ :: rest)) := rfl

@[simp] lemma bigVvee_nil : bigVvee sig [] = (FormulaCO.bot sig).toCOV := rfl
@[simp] lemma bigVvee_singleton (φ : FormulaCOV sig) : bigVvee sig [φ] = φ := rfl
@[simp] lemma bigVvee_cons_cons (φ ψ : FormulaCOV sig) (rest : List (FormulaCOV sig)) :
    bigVvee sig (φ :: ψ :: rest) = .vvee φ (bigVvee sig (ψ :: rest)) := rfl

end FormulaCOV

namespace FormulaCOD

/-- Predicate expressing that a `COd` formula has no occurrences of counterfactual `□→`. -/
def IsCfFree : FormulaCOD sig → Prop
  | .eq _ _ | .dep _ _ => True
  | .neg α => α.IsCfFree
  | .and φ ψ | .or φ ψ => φ.IsCfFree ∧ ψ.IsCfFree
  | .cf _ _ => False

@[simp] lemma isCfFree_eq (w : sig.Dom) (x : sig.Ran w) : (eq w x).IsCfFree := trivial
@[simp] lemma isCfFree_dep (xs : List sig.Dom) (y : sig.Dom) : (dep xs y).IsCfFree := trivial
@[simp] lemma isCfFree_neg (α : FormulaCO sig) : (neg α).IsCfFree ↔ α.IsCfFree := .rfl
@[simp] lemma isCfFree_and (φ ψ : FormulaCOD sig) :
    (and φ ψ).IsCfFree ↔ φ.IsCfFree ∧ ψ.IsCfFree := .rfl
@[simp] lemma isCfFree_or (φ ψ : FormulaCOD sig) :
    (or φ ψ).IsCfFree ↔ φ.IsCfFree ∧ ψ.IsCfFree := .rfl
@[simp] lemma isCfFree_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOD sig) :
    (cf ant φ).IsCfFree ↔ False := .rfl

@[simp] theorem isCfFree_toCOD (α : FormulaCO sig) : α.toCOD.IsCfFree ↔ α.IsCfFree := by
  induction α <;> simp [*]

/-- Constancy atom `=(Y)`. -/
def conAtom (y : sig.Dom) : FormulaCOD sig := .dep [] y

@[simp] lemma conAtom_def (y : sig.Dom) : conAtom y = .dep [] y := rfl

/-- Selective implication `α ⊃ φ := ¬α ∨ φ`. -/
def selImp (α : FormulaCO sig) (φ : FormulaCOD sig) : FormulaCOD sig := .or (.neg α) φ

@[simp] lemma selImp_def (α : FormulaCO sig) (φ : FormulaCOD sig) :
    selImp α φ = .or (.neg α) φ := rfl

/-- Finite conjunction over a list of `COd` formulas (`top` on empty list). -/
noncomputable def bigAnd (sig : CausalSignature.{u, v}) : List (FormulaCOD sig) → FormulaCOD sig
  | [] => (FormulaCO.top sig).toCOD
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (bigAnd sig (ψ :: rest))

/-- Finite tensor disjunction over a list of `COd` formulas (`bot` on empty list). -/
noncomputable def bigOr (sig : CausalSignature.{u, v}) : List (FormulaCOD sig) → FormulaCOD sig
  | [] => (FormulaCO.bot sig).toCOD
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (bigOr sig (ψ :: rest))

@[simp] lemma bigAnd_nil : bigAnd sig [] = (FormulaCO.top sig).toCOD := rfl
@[simp] lemma bigAnd_singleton (φ : FormulaCOD sig) : bigAnd sig [φ] = φ := rfl
@[simp] lemma bigAnd_cons_cons (φ ψ : FormulaCOD sig) (rest : List (FormulaCOD sig)) :
    bigAnd sig (φ :: ψ :: rest) = .and φ (bigAnd sig (ψ :: rest)) := rfl

@[simp] lemma bigOr_nil : bigOr sig [] = (FormulaCO.bot sig).toCOD := rfl
@[simp] lemma bigOr_singleton (φ : FormulaCOD sig) : bigOr sig [φ] = φ := rfl
@[simp] lemma bigOr_cons_cons (φ ψ : FormulaCOD sig) (rest : List (FormulaCOD sig)) :
    bigOr sig (φ :: ψ :: rest) = .or φ (bigOr sig (ψ :: rest)) := rfl

/-- Embed `FormulaCOD` into `FormulaCOV` by translating dependence atoms via finite disjunctions. -/
noncomputable def toCOV : FormulaCOD sig → FormulaCOV sig
  | .eq w x => .eq w x
  | .dep xs y =>
    let conY : FormulaCOV sig :=
      FormulaCOV.bigVvee sig
        ((Finset.univ : Finset (sig.Ran y)).toList.map fun val ↦ .eq y val)
    FormulaCOV.bigOr sig
      ((allAntsForVars xs).map fun vals ↦ .and (FormulaCO.eqSeq sig vals).toCOV conY)
  | .neg α => .neg α
  | .and φ ψ => .and φ.toCOV ψ.toCOV
  | .or φ ψ => .or φ.toCOV ψ.toCOV
  | .cf ant φ => .cf ant φ.toCOV

@[simp] lemma toCOV_eq (w : sig.Dom) (x : sig.Ran w) :
    (eq w x).toCOV = FormulaCOV.eq w x := rfl
@[simp] lemma toCOV_dep (xs : List sig.Dom) (y : sig.Dom) :
    (dep xs y).toCOV =
      FormulaCOV.bigOr sig ((allAntsForVars xs).map fun vals ↦
        .and (FormulaCO.eqSeq sig vals).toCOV
          (FormulaCOV.bigVvee sig
            ((Finset.univ : Finset (sig.Ran y)).toList.map fun val ↦ .eq y val))) := rfl
@[simp] lemma toCOV_neg (α : FormulaCO sig) : (neg α).toCOV = FormulaCOV.neg α := rfl
@[simp] lemma toCOV_and (φ ψ : FormulaCOD sig) :
    (and φ ψ).toCOV = FormulaCOV.and φ.toCOV ψ.toCOV := rfl
@[simp] lemma toCOV_or (φ ψ : FormulaCOD sig) :
    (or φ ψ).toCOV = FormulaCOV.or φ.toCOV ψ.toCOV := rfl
@[simp] lemma toCOV_cf (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOD sig) :
    (cf ant φ).toCOV = FormulaCOV.cf ant φ.toCOV := rfl

theorem toCOV_toCOD (α : FormulaCO sig) : α.toCOD.toCOV = α.toCOV := by
  induction α <;> simp [*]

end FormulaCOD

@[simp] theorem toCOV_bigAnd (l : List (FormulaCO sig)) :
    (FormulaCO.bigAnd sig l).toCOV = FormulaCOV.bigAnd sig (l.map FormulaCO.toCOV) := by
  match l with
  | [] | [α] => rfl
  | α :: β :: rest => simpa using toCOV_bigAnd (β :: rest)

@[simp] theorem toCOV_bigOr (l : List (FormulaCO sig)) :
    (FormulaCO.bigOr sig l).toCOV = FormulaCOV.bigOr sig (l.map FormulaCO.toCOV) := by
  match l with
  | [] | [α] => rfl
  | α :: β :: rest => simpa using toCOV_bigOr (β :: rest)

@[simp] theorem toCOD_bigAnd (l : List (FormulaCO sig)) :
    (FormulaCO.bigAnd sig l).toCOD = FormulaCOD.bigAnd sig (l.map FormulaCO.toCOD) := by
  match l with
  | [] | [α] => rfl
  | α :: β :: rest => simpa using toCOD_bigAnd (β :: rest)

@[simp] theorem toCOD_bigOr (l : List (FormulaCO sig)) :
    (FormulaCO.bigOr sig l).toCOD = FormulaCOD.bigOr sig (l.map FormulaCO.toCOD) := by
  match l with
  | [] | [α] => rfl
  | α :: β :: rest => simpa using toCOD_bigOr (β :: rest)

/-! ### Positive Contexts and Templates for `COd` -/

/-- One-hole positive subformula context in `FormulaCOD`, excluding occurrences under negation or
in counterfactual antecedents. -/
inductive CODCtx (sig : CausalSignature.{u, v}) : Type (max u v) where
  /-- The hole `□`. -/
  | hole : CODCtx sig
  /-- Left child of `∧`. -/
  | andLeft (C : CODCtx sig) (right : FormulaCOD sig) : CODCtx sig
  /-- Right child of `∧`. -/
  | andRight (left : FormulaCOD sig) (C : CODCtx sig) : CODCtx sig
  /-- Left child of `∨`. -/
  | orLeft (C : CODCtx sig) (right : FormulaCOD sig) : CODCtx sig
  /-- Right child of `∨`. -/
  | orRight (left : FormulaCOD sig) (C : CODCtx sig) : CODCtx sig
  /-- Consequent of `□→`. -/
  | cfConseq (ant : List (Σ w : sig.Dom, sig.Ran w)) (C : CODCtx sig) : CODCtx sig

namespace CODCtx

/-- Plug a formula `θ` into the hole of a positive context `C`. -/
def plug : CODCtx sig → FormulaCOD sig → FormulaCOD sig
  | .hole, θ => θ
  | .andLeft C right, θ => .and (C.plug θ) right
  | .andRight left C, θ => .and left (C.plug θ)
  | .orLeft C right, θ => .or (C.plug θ) right
  | .orRight left C, θ => .or left (C.plug θ)
  | .cfConseq ant C, θ => .cf ant (C.plug θ)

@[simp] lemma plug_hole (θ : FormulaCOD sig) : (hole : CODCtx sig).plug θ = θ := rfl
@[simp] lemma plug_andLeft (C : CODCtx sig) (r θ : FormulaCOD sig) :
    (andLeft C r).plug θ = .and (C.plug θ) r := rfl
@[simp] lemma plug_andRight (l : FormulaCOD sig) (C : CODCtx sig) (θ : FormulaCOD sig) :
    (andRight l C).plug θ = .and l (C.plug θ) := rfl
@[simp] lemma plug_orLeft (C : CODCtx sig) (r θ : FormulaCOD sig) :
    (orLeft C r).plug θ = .or (C.plug θ) r := rfl
@[simp] lemma plug_orRight (l : FormulaCOD sig) (C : CODCtx sig) (θ : FormulaCOD sig) :
    (orRight l C).plug θ = .or l (C.plug θ) := rfl
@[simp] lemma plug_cfConseq (ant : List (Σ w : sig.Dom, sig.Ran w)) (C : CODCtx sig)
    (θ : FormulaCOD sig) : (cfConseq ant C).plug θ = .cf ant (C.plug θ) := rfl

/-- Compose two positive contexts by plugging `C₂` into `C₁`'s hole. -/
def comp : CODCtx sig → CODCtx sig → CODCtx sig
  | .hole, C₂ => C₂
  | .andLeft C₁ right, C₂ => .andLeft (C₁.comp C₂) right
  | .andRight left C₁, C₂ => .andRight left (C₁.comp C₂)
  | .orLeft C₁ right, C₂ => .orLeft (C₁.comp C₂) right
  | .orRight left C₁, C₂ => .orRight left (C₁.comp C₂)
  | .cfConseq ant C₁, C₂ => .cfConseq ant (C₁.comp C₂)

@[simp] theorem plug_comp (C₁ C₂ : CODCtx sig) (θ : FormulaCOD sig) :
    (C₁.comp C₂).plug θ = C₁.plug (C₂.plug θ) := by
  induction C₁ with
  | hole => rfl
  | andLeft _ _ ih => simp [comp, ih]
  | andRight _ _ ih => simp [comp, ih]
  | orLeft _ _ ih => simp [comp, ih]
  | orRight _ _ ih => simp [comp, ih]
  | cfConseq _ _ ih => simp [comp, ih]

end CODCtx

/-- Multi-hole template indexing a sequence of constancy-atom occurrences `=(X_1), ..., =(X_n)`
in a `FormulaCOD` formula. -/
inductive CODTemplate (sig : CausalSignature.{u, v}) : List sig.Dom → Type (max u v) where
  /-- A marked occurrence of the constancy atom `=(w)`. -/
  | hole (w : sig.Dom) : CODTemplate sig [w]
  /-- Atomic equality `w = x`. -/
  | eq (w : sig.Dom) (x : sig.Ran w) : CODTemplate sig []
  /-- Unmarked dependence atom `=(xs; y)`. -/
  | dep (xs : List sig.Dom) (y : sig.Dom) : CODTemplate sig []
  /-- Negated `CO` formula `¬ α`. -/
  | neg (α : FormulaCO sig) : CODTemplate sig []
  /-- Conjunction combining hole sequences `xs ++ ys`. -/
  | and {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs) (T₂ : CODTemplate sig ys) :
      CODTemplate sig (xs ++ ys)
  /-- Tensor disjunction combining hole sequences `xs ++ ys`. -/
  | or {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs) (T₂ : CODTemplate sig ys) :
      CODTemplate sig (xs ++ ys)
  /-- Counterfactual preserving hole sequence `xs`. -/
  | cf {xs : List sig.Dom} (ant : List (Σ w : sig.Dom, sig.Ran w)) (T : CODTemplate sig xs) :
      CODTemplate sig xs

namespace CODTemplate

/-- Original `FormulaCOD` obtained by filling every marked hole `w` with `=(w)`. -/
def erase : {xs : List sig.Dom} → CODTemplate sig xs → FormulaCOD sig
  | _, .hole w => FormulaCOD.conAtom w
  | _, .eq w x => .eq w x
  | _, .dep xs y => .dep xs y
  | _, .neg α => .neg α
  | _, .and T₁ T₂ => .and T₁.erase T₂.erase
  | _, .or T₁ T₂ => .or T₁.erase T₂.erase
  | _, .cf ant T => .cf ant T.erase

@[simp] lemma erase_hole (w : sig.Dom) : (hole w : CODTemplate sig [w]).erase = .dep [] w := rfl
@[simp] lemma erase_eq (w : sig.Dom) (x : sig.Ran w) :
    (eq w x : CODTemplate sig []).erase = .eq w x := rfl
@[simp] lemma erase_dep (xs : List sig.Dom) (y : sig.Dom) :
    (dep xs y : CODTemplate sig []).erase = .dep xs y := rfl
@[simp] lemma erase_neg (α : FormulaCO sig) :
    (neg α : CODTemplate sig []).erase = .neg α := rfl
@[simp] lemma erase_and {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs)
    (T₂ : CODTemplate sig ys) : (and T₁ T₂).erase = .and T₁.erase T₂.erase := rfl
@[simp] lemma erase_or {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs)
    (T₂ : CODTemplate sig ys) : (or T₁ T₂).erase = .or T₁.erase T₂.erase := rfl
@[simp] lemma erase_cf {xs : List sig.Dom} (ant : List (Σ w : sig.Dom, sig.Ran w))
    (T : CODTemplate sig xs) : (cf ant T).erase = .cf ant T.erase := rfl

/-- Restrict an instantiating map to the left template hole sequence. -/
def splitLeft {xs ys : List sig.Dom}
    (f : ∀ i : Fin (xs ++ ys).length, sig.Ran ((xs ++ ys)[i])) :
    ∀ i : Fin xs.length, sig.Ran (xs[i]) := fun i ↦
  (List.getElem_append_left i.isLt) ▸ f ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by simp)⟩

/-- Restrict an instantiating map to the right template hole sequence. -/
def splitRight {xs ys : List sig.Dom}
    (f : ∀ i : Fin (xs ++ ys).length, sig.Ran ((xs ++ ys)[i])) :
    ∀ j : Fin ys.length, sig.Ran (ys[j]) := fun j ↦
  have hge : xs.length ≤ xs.length + j.1 := Nat.le_add_right _ _
  have heq : (xs ++ ys)[xs.length + j.1]'(by simp [j.isLt]) = ys[j.1] := by
    rw [List.getElem_append_right hge]; simp
  heq ▸ f ⟨xs.length + j.1, by simp [j.isLt]⟩

/-- Combine instantiating maps on `xs` and `ys` into an instantiating map on `xs ++ ys`. -/
def joinMap {xs ys : List sig.Dom}
    (f₁ : ∀ i : Fin xs.length, sig.Ran (xs[i]))
    (f₂ : ∀ j : Fin ys.length, sig.Ran (ys[j])) :
    ∀ k : Fin (xs ++ ys).length, sig.Ran ((xs ++ ys)[k]) := fun k ↦
  if hk : k.1 < xs.length then
    (List.getElem_append_left hk).symm ▸ f₁ ⟨k.1, hk⟩
  else
    have hge : xs.length ≤ k.1 := Nat.le_of_not_lt hk
    have hlt : k.1 - xs.length < ys.length := by
      have hk' := k.isLt
      simp only [List.length_append] at hk'
      omega
    have heq : ys[k.1 - xs.length]'hlt = (xs ++ ys)[k.1]'k.isLt := by
      rw [List.getElem_append_right hge]
    heq ▸ f₂ ⟨k.1 - xs.length, hlt⟩

@[simp] theorem splitLeft_joinMap {xs ys : List sig.Dom}
    (f₁ : ∀ i : Fin xs.length, sig.Ran (xs[i]))
    (f₂ : ∀ j : Fin ys.length, sig.Ran (ys[j])) :
    splitLeft (joinMap f₁ f₂) = f₁ := by
  funext i
  simp only [splitLeft, joinMap, dite_eq_left i.isLt]
  exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))

@[simp] theorem splitRight_joinMap {xs ys : List sig.Dom}
    (f₁ : ∀ i : Fin xs.length, sig.Ran (xs[i]))
    (f₂ : ∀ j : Fin ys.length, sig.Ran (ys[j])) :
    splitRight (joinMap f₁ f₂) = f₂ := by
  funext j
  have hnot : ¬ (xs.length + j.1 < xs.length) := by omega
  simp only [splitRight, joinMap, hnot, ↓reduceDIte]
  have hsub : xs.length + j.1 - xs.length = j.1 := by omega
  grind

/-- Instantiation `φ_f` obtained by substituting `X_i = f(i)` at each hole `i`. -/
def instantiate : {xs : List sig.Dom} → CODTemplate sig xs →
    (∀ i : Fin xs.length, sig.Ran (xs[i])) → FormulaCOD sig
  | _, .hole w, f => .eq w (f ⟨0, by simp⟩)
  | _, .eq w x, _ => .eq w x
  | _, .dep xs y, _ => .dep xs y
  | _, .neg α, _ => .neg α
  | _, .and T₁ T₂, f => .and (T₁.instantiate (splitLeft f)) (T₂.instantiate (splitRight f))
  | _, .or T₁ T₂, f => .or (T₁.instantiate (splitLeft f)) (T₂.instantiate (splitRight f))
  | _, .cf ant T, f => .cf ant (T.instantiate f)

@[simp] lemma instantiate_hole (w : sig.Dom)
    (f : ∀ i : Fin ([w] : List sig.Dom).length, sig.Ran (([w] : List sig.Dom)[i])) :
    (hole w).instantiate f = .eq w (f ⟨0, by simp⟩) := rfl
@[simp] lemma instantiate_eq (w : sig.Dom) (x : sig.Ran w)
    (f : ∀ i : Fin ([] : List sig.Dom).length, sig.Ran (([] : List sig.Dom)[i])) :
    (eq w x).instantiate f = .eq w x := rfl
@[simp] lemma instantiate_dep (xs : List sig.Dom) (y : sig.Dom)
    (f : ∀ i : Fin ([] : List sig.Dom).length, sig.Ran (([] : List sig.Dom)[i])) :
    (dep xs y).instantiate f = .dep xs y := rfl
@[simp] lemma instantiate_neg (α : FormulaCO sig)
    (f : ∀ i : Fin ([] : List sig.Dom).length, sig.Ran (([] : List sig.Dom)[i])) :
    (neg α).instantiate f = .neg α := rfl
@[simp] lemma instantiate_and {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs)
    (T₂ : CODTemplate sig ys) (f : ∀ i : Fin (xs ++ ys).length, sig.Ran ((xs ++ ys)[i])) :
    (and T₁ T₂).instantiate f =
      .and (T₁.instantiate (splitLeft f)) (T₂.instantiate (splitRight f)) := rfl
@[simp] lemma instantiate_or {xs ys : List sig.Dom} (T₁ : CODTemplate sig xs)
    (T₂ : CODTemplate sig ys) (f : ∀ i : Fin (xs ++ ys).length, sig.Ran ((xs ++ ys)[i])) :
    (or T₁ T₂).instantiate f =
      .or (T₁.instantiate (splitLeft f)) (T₂.instantiate (splitRight f)) := rfl
@[simp] lemma instantiate_cf {xs : List sig.Dom} (ant : List (Σ w : sig.Dom, sig.Ran w))
    (T : CODTemplate sig xs) (f : ∀ i : Fin xs.length, sig.Ran (xs[i])) :
    (cf ant T).instantiate f = .cf ant (T.instantiate f) := rfl

end CODTemplate

end Syntax

end Papers.arxiv_2201_08750
