module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2209_10313.Classifier

/-!
# Determinization of Flat Classifiers

This module formalizes Section 6 (`Determinization`, Definitions `Def_eps_clos`, `Def_border`,
`Def_set_class`, `Def_determinization`, and Theorem `Theorem_determinization`) from
Hans de Nivelle and Dina Muktubayeva, *Generating Tokenizers with Flat Automata*
(`arXiv:2209.10313`, GandALF 2022).

In `Def_determinization` step 5, newly constructed border functions store relative state offsets
`H(S'') - i` (consistent with `Def_classifier` and `Ex_reachability_while_for`; see
`Papers/arxiv_2209_10313/README.md` `## Formalization Notes`).

## Main definitions

* `Classifier.epsClosure`: `ε`-closure `CLOS_C(S)` of a set of states (`Def_eps_clos`).
* `Classifier.borders`: union of border-function domains `BORD_C(S)` (`Def_border`).
* `Classifier.setClass`: preferred classification `CLASS_C(S)` of a state set (`Def_set_class`).
* `Classifier.stepSet`, `Classifier.nextSet`, `Classifier.reachSet`: single-symbol transition set,
  `ε`-closed successor set, and exact reachable state set `R_w`.
* `Classifier.determinize`: the constructive subset-construction determinization procedure
  producing `C_det` (`Def_determinization`).

## Main results

* `Classifier.subset_epsClosure`, `Classifier.epsClosure_closed`, `Classifier.epsClosure_minimal`:
  characterization of `CLOS_C(S)` as the least `ε`-closed superset of `S`.
* `Classifier.eval_botBorder_eq_of_dom_eq_borders`: border stability of all `φ_s^≤` across
  `BORD_C(S)`.
* `Classifier.mem_reachSet_iff_reaches`: `i ∈ R_w ↔ C.Reaches i w`.
* `Classifier.isDeterministic_determinize`: `C_det` is deterministic.
* `Classifier.classify_determinize`, `Classifier.determinize_correct`: correctness of
  determinization for every well-formed classifier (`Theorem_determinization`).
* `Classifier.not_classify_determinize_of_not_wellFormed`: sharpness counterexample demonstrating
  that `WellFormed` cannot be omitted (nor replaced by the literal `t_i ≠ t_i` print slip).
-/

public section

namespace Papers.arxiv_2209_10313

universe u v

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

namespace Classifier

section ClosureBordersClass

/-- Single `ε`-step between states of a classifier `C`. -/
def EpsStep (C : Classifier α T) (i k : Fin C.size) : Prop :=
  ∃ j ∈ C.states[i.val].eps, (k.val : ℤ) = (i.val : ℤ) + j

/-- Reflexive-transitive closure of `ε`-steps between states of `C`. -/
def EpsSteps (C : Classifier α T) : Fin C.size → Fin C.size → Prop :=
  Relation.ReflTransGen C.EpsStep

/-- The `ε`-closure `CLOS_C(S)` of a state set `S` (`Def_eps_clos`). -/
noncomputable def epsClosure (C : Classifier α T) (S : Finset (Fin C.size)) :
    Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun k ↦ ∃ i ∈ S, C.EpsSteps i k

/-- Membership characterization of `C.epsClosure S`. -/
theorem mem_epsClosure_iff (C : Classifier α T) (S : Finset (Fin C.size)) (k : Fin C.size) :
    k ∈ C.epsClosure S ↔ ∃ i ∈ S, C.EpsSteps i k := by
  classical
  simp [epsClosure]

/-- `S ⊆ CLOS_C(S)` (`Def_eps_clos`). -/
theorem subset_epsClosure (C : Classifier α T) (S : Finset (Fin C.size)) :
    S ⊆ C.epsClosure S := by
  intro i hi
  exact (mem_epsClosure_iff C S i).2 ⟨i, hi, Relation.ReflTransGen.refl⟩

/-- `CLOS_C(S)` is closed under `ε`-transitions (`Def_eps_clos`). -/
theorem epsClosure_closed (C : Classifier α T) (S : Finset (Fin C.size))
    {i k : Fin C.size} (hi : i ∈ C.epsClosure S) {j : ℤ} (hj : j ∈ C.states[i.val].eps)
    (hk : (k.val : ℤ) = (i.val : ℤ) + j) : k ∈ C.epsClosure S := by
  obtain ⟨s, hs, hsteps⟩ := (mem_epsClosure_iff C S i).1 hi
  exact (mem_epsClosure_iff C S k).2 ⟨s, hs, Relation.ReflTransGen.tail hsteps ⟨j, hj, hk⟩⟩

/-- `CLOS_C(S)` is the smallest `ε`-closed superset of `S` (`Def_eps_clos`). -/
theorem epsClosure_minimal (C : Classifier α T) {S S' : Finset (Fin C.size)}
    (hsub : S ⊆ S')
    (hclosed : ∀ i ∈ S', ∀ j ∈ C.states[i.val].eps, ∀ k : Fin C.size,
      (k.val : ℤ) = (i.val : ℤ) + j → k ∈ S') :
    C.epsClosure S ⊆ S' := by
  intro k hk
  obtain ⟨i, hi, hsteps⟩ := (mem_epsClosure_iff C S k).1 hk
  have himem : i ∈ S' := hsub hi
  clear hk hi
  induction hsteps with
  | refl => exact himem
  | tail _ hstep ih =>
    obtain ⟨j, hj, heq⟩ := hstep
    exact hclosed _ ih j hj _ heq

/-- `CLOS_C(S)` is non-empty whenever `S` is non-empty. -/
theorem epsClosure_nonempty {C : Classifier α T} {S : Finset (Fin C.size)} (hS : S.Nonempty) :
    (C.epsClosure S).Nonempty :=
  hS.mono (C.subset_epsClosure S)

/-- `CLOS_C(∅) = ∅`. -/
@[simp]
theorem epsClosure_empty (C : Classifier α T) : C.epsClosure ∅ = ∅ := by
  ext k
  simp [mem_epsClosure_iff]

/-- Zero-word runs `(i, w) ⊢* (k, w)` correspond precisely to `EpsSteps i k`. -/
theorem steps_same_word_iff_epsSteps (C : Classifier α T) (i k : Fin C.size) (w : List α) :
    C.Steps (i.val, w) (k.val, w) ↔ C.EpsSteps i k := by
  constructor
  · intro h
    have hgen : ∀ {c₁ c₂ : ℕ × List α}, Relation.ReflTransGen C.Step c₁ c₂ → c₁.2 = c₂.2 →
        ∀ (h1 : c₁.1 < C.size) (h2 : c₂.1 < C.size), C.EpsSteps ⟨c₁.1, h1⟩ ⟨c₂.1, h2⟩ := by
      intro c₁ c₂ hr
      induction hr with
      | refl =>
        intro _ _ _
        exact Relation.ReflTransGen.refl
      | @tail c₂ c₃ hprev hstep ih =>
        intro heq h1 h3
        have hlen1 : c₁.2.length ≤ c₂.2.length := Steps.length_le (steps_iff_reflTransGen.2 hprev)
        have hlen2 : c₂.2.length ≤ c₃.2.length := hstep.length_le
        cases hstep with
        | eps s hs u j hj t ht =>
          dsimp only at heq hlen1 hlen2
          exact Relation.ReflTransGen.tail (ih heq h1 hs) ⟨j, hj, ht⟩
        | char s hs u σ j hj t ht =>
          dsimp only at heq hlen1 hlen2
          rw [heq] at hlen1
          simp only [List.length_append, List.length_singleton] at hlen1
          omega
    exact hgen (steps_iff_reflTransGen.1 h) rfl i.isLt k.isLt
  · intro h
    induction h with
    | refl => exact Steps.refl
    | @tail b c _ hstep ih =>
      obtain ⟨j, hj, heq⟩ := hstep
      exact Steps.tail ih (Step.eps b.val b.isLt w j hj c.val heq)

/-- Membership in `CLOS_C(S)` via `C.Steps` on the empty word. -/
theorem mem_epsClosure_iff_steps (C : Classifier α T) (S : Finset (Fin C.size)) (k : Fin C.size) :
    k ∈ C.epsClosure S ↔ ∃ i ∈ S, C.Steps (i.val, []) (k.val, []) := by
  rw [mem_epsClosure_iff]
  simp only [steps_same_word_iff_epsSteps]

/-- The set of border symbols `BORD_C(S) = ⋃_{i ∈ S} dom(φ_i)` (`Def_border`). -/
def borders (C : Classifier α T) (S : Finset (Fin C.size)) : Finset α :=
  S.biUnion fun i ↦ C.states[i.val].trans.dom

/-- If `S` is non-empty, `botChar α ∈ BORD_C(S)`. -/
theorem botChar_mem_borders (C : Classifier α T) {S : Finset (Fin C.size)} (hS : S.Nonempty) :
    botChar α ∈ C.borders S := by
  obtain ⟨i, hi⟩ := hS
  exact Finset.mem_biUnion.2 ⟨i, hi, C.states[i.val].trans.bot_mem⟩

/-- Key border-stability lemma: for any non-empty `S`, any border function `φ` with
`φ.dom = BORD_C(S)`, and any symbol `σ`, every state `i ∈ S` evaluates identically at
`φ.botBorder σ` and at `σ`. -/
theorem eval_botBorder_eq_of_dom_eq_borders {D : Type*} (C : Classifier α T)
    {S : Finset (Fin C.size)} {φ : BorderFunc α D} (hdom : φ.dom = C.borders S)
    {i : Fin C.size} (hi : i ∈ S) (σ : α) :
    C.states[i.val].trans.eval (φ.botBorder σ) = C.states[i.val].trans.eval σ := by
  set b := φ.botBorder σ
  have hb_le : b ≤ σ := φ.botBorder_le σ
  have hbi_mem : C.states[i.val].trans.botBorder σ ∈ φ.dom := by
    rw [hdom]
    exact Finset.mem_biUnion.2 ⟨i, hi, C.states[i.val].trans.botBorder_mem_dom σ⟩
  have hbi_le : C.states[i.val].trans.botBorder σ ≤ b :=
    φ.le_botBorder hbi_mem (C.states[i.val].trans.botBorder_le σ)
  exact C.states[i.val].trans.eval_eq_of_between hbi_le hb_le

private noncomputable def nonErrStates (C : Classifier α T) (S : Finset (Fin C.size)) :
    Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  S.filter fun i ↦ C.token i ≠ C.errorToken

/-- The preferred classification `CLASS_C(S)` of a set of states `S` (`Def_set_class`). -/
noncomputable def setClass (C : Classifier α T) (S : Finset (Fin C.size)) : T :=
  if h : (C.nonErrStates S).Nonempty then
    C.token ((C.nonErrStates S).max' h)
  else
    C.errorToken

/-- `CLASS_C(S) = t_1` if and only if every state in `S` has token class `t_1`. -/
theorem setClass_eq_errorToken_iff (C : Classifier α T) (S : Finset (Fin C.size)) :
    C.setClass S = C.errorToken ↔ ∀ i ∈ S, C.token i = C.errorToken := by
  unfold setClass
  split_ifs with hne
  · constructor
    · intro heq
      have hm := Finset.max'_mem (C.nonErrStates S) hne
      simp only [nonErrStates, Finset.mem_filter] at hm
      exact absurd heq hm.2
    · intro hall
      obtain ⟨i, hi⟩ := hne
      simp only [nonErrStates, Finset.mem_filter] at hi
      exact absurd (hall i hi.1) hi.2
  · constructor
    · intro _ i hi
      by_contra hne_tok
      apply hne
      refine ⟨i, ?_⟩
      simp only [nonErrStates, Finset.mem_filter]
      exact ⟨hi, hne_tok⟩
    · intro _
      rfl

/-- When `S` contains a non-error state, `CLASS_C(S)` is the token of the maximal non-error state
in `S`. -/
theorem setClass_eq_max_token (C : Classifier α T) (S : Finset (Fin C.size))
    (h : ∃ i ∈ S, C.token i ≠ C.errorToken) :
    ∃ i ∈ S, C.token i ≠ C.errorToken ∧
      (∀ j ∈ S, C.token j ≠ C.errorToken → j ≤ i) ∧
      C.setClass S = C.token i := by
  have hne : (C.nonErrStates S).Nonempty := by
    obtain ⟨i, hi, htok⟩ := h
    exact ⟨i, by simp only [nonErrStates, Finset.mem_filter]; exact ⟨hi, htok⟩⟩
  have hdef : C.setClass S = C.token ((C.nonErrStates S).max' hne) := by
    unfold setClass
    simp only [hne, ↓reduceDIte]
  set imax := (C.nonErrStates S).max' hne
  have hm := Finset.max'_mem (C.nonErrStates S) hne
  simp only [nonErrStates, Finset.mem_filter] at hm
  refine ⟨imax, hm.1, hm.2, ?_, hdef⟩
  intro j hj htok
  refine Finset.le_max' (C.nonErrStates S) j ?_
  simp only [nonErrStates, Finset.mem_filter]
  exact ⟨hj, htok⟩

/-- For a well-formed classifier, `CLASS_C(CLOS_C({1})) = t_1`. -/
theorem setClass_epsClosure_start_of_wellFormed {C : Classifier α T} (hwf : C.WellFormed) :
    C.setClass (C.epsClosure {C.start}) = C.errorToken := by
  rw [setClass_eq_errorToken_iff]
  intro i hi
  rw [mem_epsClosure_iff_steps] at hi
  obtain ⟨s, hs, hsteps⟩ := hi
  have hs0 : s = C.start := Finset.mem_singleton.1 hs
  subst hs0
  rw [start_val] at hsteps
  exact (wellFormed_iff.1 hwf) i (reaches_iff.2 hsteps)

/-- Single-symbol transition image `S' = { s + φ_s^≤(σ) | s ∈ S, φ_s^≤(σ) ≠ # }`
(`Def_determinization`, step 5). -/
noncomputable def stepSet (C : Classifier α T) (S : Finset (Fin C.size)) (σ : α) :
    Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun k ↦ ∃ i ∈ S, C.stepDet i σ = some k

theorem mem_stepSet_iff (C : Classifier α T) (S : Finset (Fin C.size)) (σ : α) (k : Fin C.size) :
    k ∈ C.stepSet S σ ↔ ∃ i ∈ S, C.stepDet i σ = some k := by
  classical
  simp [stepSet]

@[simp]
theorem stepSet_empty (C : Classifier α T) (σ : α) : C.stepSet ∅ σ = ∅ := by
  ext k
  simp [mem_stepSet_iff]

/-- One-symbol closed successor set `CLOS_C(stepSet C S σ)`. -/
noncomputable def nextSet (C : Classifier α T) (S : Finset (Fin C.size)) (σ : α) :
    Finset (Fin C.size) :=
  C.epsClosure (C.stepSet S σ)

theorem nextSet_nonempty_iff (C : Classifier α T) (S : Finset (Fin C.size)) (σ : α) :
    (C.nextSet S σ).Nonempty ↔ (C.stepSet S σ).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi, _⟩ := (mem_epsClosure_iff C _ k).1 hk
    exact ⟨i, hi⟩
  · exact C.epsClosure_nonempty

/-- Border stability lifts to `stepSet` and `nextSet`. -/
theorem stepSet_botBorder_eq {D : Type*} (C : Classifier α T)
    {S : Finset (Fin C.size)} {φ : BorderFunc α D} (hdom : φ.dom = C.borders S) (σ : α) :
    C.stepSet S (φ.botBorder σ) = C.stepSet S σ := by
  ext k
  simp only [mem_stepSet_iff]
  constructor <;> rintro ⟨i, hi, hstep⟩
  · refine ⟨i, hi, ?_⟩
    obtain ⟨j, hj, hk⟩ := (stepDet_eq_some_iff C i k _).1 hstep
    rw [eval_botBorder_eq_of_dom_eq_borders C hdom hi σ] at hj
    exact (stepDet_eq_some_iff C i k σ).2 ⟨j, hj, hk⟩
  · refine ⟨i, hi, ?_⟩
    obtain ⟨j, hj, hk⟩ := (stepDet_eq_some_iff C i k _).1 hstep
    rw [← eval_botBorder_eq_of_dom_eq_borders C hdom hi σ] at hj
    exact (stepDet_eq_some_iff C i k _).2 ⟨j, hj, hk⟩

theorem nextSet_botBorder_eq {D : Type*} (C : Classifier α T)
    {S : Finset (Fin C.size)} {φ : BorderFunc α D} (hdom : φ.dom = C.borders S) (σ : α) :
    C.nextSet S (φ.botBorder σ) = C.nextSet S σ := by
  simp only [nextSet, stepSet_botBorder_eq C hdom σ]

/-- Helper computing the state set reached from initial closed set `S` after reading `w`. -/
noncomputable def reachSetFrom (C : Classifier α T) :
    Finset (Fin C.size) → List α → Finset (Fin C.size)
  | S, [] => S
  | S, σ :: w => C.reachSetFrom (C.nextSet S σ) w

theorem reachSetFrom_append (C : Classifier α T) (S : Finset (Fin C.size)) (w₁ w₂ : List α) :
    C.reachSetFrom S (w₁ ++ w₂) = C.reachSetFrom (C.reachSetFrom S w₁) w₂ := by
  induction w₁ generalizing S with
  | nil => rfl
  | cons σ w₁ ih => exact ih (C.nextSet S σ)

/-- The exact set `R_w` of states reachable in `C` while reading `w` (proof of
`Theorem_determinization`). -/
noncomputable def reachSet (C : Classifier α T) (w : List α) : Finset (Fin C.size) :=
  C.reachSetFrom (C.epsClosure {C.start}) w

@[simp]
theorem reachSet_nil (C : Classifier α T) : C.reachSet [] = C.epsClosure {C.start} := by
  rfl

theorem reachSet_concat (C : Classifier α T) (w : List α) (σ : α) :
    C.reachSet (w ++ [σ]) = C.nextSet (C.reachSet w) σ := by
  simp [reachSet, reachSetFrom_append, reachSetFrom]

/-- Characterization of `R_w`: `i ∈ R_w ↔ C.Reaches i w`. -/
theorem mem_reachSet_iff_reaches (C : Classifier α T) (w : List α) (i : Fin C.size) :
    i ∈ C.reachSet w ↔ C.Reaches i w := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    rw [reachSet_nil, mem_epsClosure_iff_steps, reaches_iff]
    constructor
    · rintro ⟨s, hs, hsteps⟩
      have hs0 : s = C.start := Finset.mem_singleton.1 hs
      subst hs0
      rwa [start_val] at hsteps
    · intro h
      exact ⟨C.start, Finset.mem_singleton_self _, by rwa [start_val]⟩
  | append_singleton w σ ih =>
    rw [reachSet_concat, nextSet, mem_epsClosure_iff, reaches_iff]
    constructor
    · rintro ⟨k, hk, heps⟩
      obtain ⟨s, hs, hstep⟩ := (mem_stepSet_iff C _ σ k).1 hk
      have hrs : C.Steps (0, []) (s.val, w) := reaches_iff.1 ((ih s).1 hs)
      obtain ⟨j, hj, hkj⟩ := (stepDet_eq_some_iff C s k σ).1 hstep
      have hchar : C.Step (s.val, w) (k.val, w ++ [σ]) :=
        Step.char s.val s.isLt w σ j hj k.val hkj
      have heps' : C.Steps (k.val, w ++ [σ]) (i.val, w ++ [σ]) :=
        (steps_same_word_iff_epsSteps C k i (w ++ [σ])).2 heps
      exact Steps.trans (Steps.tail hrs hchar) heps'
    · intro h
      have hsplit : ∀ {c₁ c₂ : ℕ × List α}, Relation.ReflTransGen C.Step c₁ c₂ →
          c₁.2 = [] → c₂.2 = w ++ [σ] → c₁.1 < C.size →
          ∃ s k : Fin C.size, C.Steps c₁ (s.val, w) ∧ C.stepDet s σ = some k ∧
            C.Steps (k.val, w ++ [σ]) c₂ := by
        intro c₁ c₂ hr
        induction hr with
        | refl =>
          intro h1 h2 _
          rw [h1] at h2
          simp at h2
        | @tail c₂ c₃ hprev hstep ih' =>
          intro h1 h3 hc₁
          cases hstep with
          | eps s hs u j hj t ht =>
            dsimp only at h3
            obtain ⟨s₀, k₀, hA, hdet, hB⟩ := ih' h1 h3 hc₁
            exact ⟨s₀, k₀, hA, hdet, Steps.tail hB (Step.eps s hs u j hj t ht)⟩
          | char s hs u σ' j hj t ht =>
            dsimp only at h3
            have hpair := List.append_inj' h3 (by simp)
            obtain ⟨hu, hσeq⟩ := hpair
            have hσ' : σ' = σ := by simpa using hσeq
            subst hu
            rw [hσ'] at hj ⊢
            have ht_lt : t < C.size := by
              have hv := C.trans_eval_valid hs σ hj
              omega
            refine ⟨⟨s, hs⟩, ⟨t, ht_lt⟩, steps_iff_reflTransGen.2 hprev,
              (stepDet_eq_some_iff C ⟨s, hs⟩ ⟨t, ht_lt⟩ σ).2 ⟨j, hj, ht⟩, Steps.refl⟩
      obtain ⟨s, k, hsw, hdet, hki⟩ := hsplit (steps_iff_reflTransGen.1 h) rfl rfl C.size_pos
      refine ⟨k, (mem_stepSet_iff C _ σ k).2 ⟨s, (ih s).2 (reaches_iff.2 hsw), hdet⟩, ?_⟩
      exact (steps_same_word_iff_epsSteps C k i (w ++ [σ])).1 hki

end ClosureBordersClass

section DeterminizationAlgorithm

/-- Internal state of the subset-construction worklist (`Def_determinization`), storing the list
`discovered` of distinct non-empty state subsets `[S_0, …, S_{m-1}]` (the inverse of `H`) and the
already constructed deterministic states `built`. -/
private structure DetWorklist (C : Classifier α T) where
  discovered : List (Finset (Fin C.size))
  nodup : discovered.Nodup
  nonempty_sets : ∀ S ∈ discovered, S.Nonempty
  built : List (ClassifierState α T)
  built_le : built.length ≤ discovered.length

/-- Append a newly discovered non-empty subset `S` to `discovered` if it is not already present. -/
private def registerSubset (C : Classifier α T)
    (disc : List (Finset (Fin C.size))) (S : Finset (Fin C.size)) :
    List (Finset (Fin C.size)) :=
  if S ∈ disc then disc else disc ++ [S]

private theorem prefix_registerSubset (C : Classifier α T)
    (disc : List (Finset (Fin C.size))) (S : Finset (Fin C.size)) :
    disc <+: registerSubset C disc S := by
  unfold registerSubset
  split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append disc [S]

private theorem mem_registerSubset_self (C : Classifier α T)
    (disc : List (Finset (Fin C.size))) (S : Finset (Fin C.size)) :
    S ∈ registerSubset C disc S := by
  unfold registerSubset
  split_ifs with h
  · exact h
  · simp

private theorem nodup_registerSubset (C : Classifier α T)
    {disc : List (Finset (Fin C.size))} (hnodup : disc.Nodup) (S : Finset (Fin C.size)) :
    (registerSubset C disc S).Nodup := by
  unfold registerSubset
  split_ifs with h
  · exact hnodup
  · rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton S, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact h hx

private theorem nonempty_registerSubset (C : Classifier α T)
    {disc : List (Finset (Fin C.size))} (hne : ∀ X ∈ disc, X.Nonempty)
    {S : Finset (Fin C.size)} (hS : S.Nonempty) :
    ∀ X ∈ registerSubset C disc S, X.Nonempty := by
  intro X hX
  unfold registerSubset at hX
  split_ifs at hX with h
  · exact hne X hX
  · simp only [List.mem_append, List.mem_singleton] at hX
    rcases hX with hX' | rfl
    · exact hne X hX'
    · exact hS

/-- Register all non-empty successor subsets along a list of border symbols `bs`. -/
private noncomputable def discoverBorders (C : Classifier α T)
    (S : Finset (Fin C.size)) :
    List α → List (Finset (Fin C.size)) → List (Finset (Fin C.size))
  | [], disc => disc
  | σ :: bs, disc =>
    let S' := C.stepSet S σ
    let disc' := if S'.Nonempty then registerSubset C disc (C.epsClosure S') else disc
    discoverBorders C S bs disc'

private theorem prefix_discoverBorders (C : Classifier α T) (S : Finset (Fin C.size))
    (bs : List α) (disc : List (Finset (Fin C.size))) :
    disc <+: discoverBorders C S bs disc := by
  induction bs generalizing disc with
  | nil => exact List.prefix_rfl
  | cons σ bs ih =>
    dsimp only [discoverBorders]
    split_ifs
    · exact (prefix_registerSubset C disc _).trans (ih _)
    · exact ih disc

private theorem nodup_discoverBorders (C : Classifier α T) (S : Finset (Fin C.size))
    (bs : List α) {disc : List (Finset (Fin C.size))} (hnodup : disc.Nodup) :
    (discoverBorders C S bs disc).Nodup := by
  induction bs generalizing disc with
  | nil => exact hnodup
  | cons σ bs ih =>
    dsimp only [discoverBorders]
    split_ifs
    · exact ih (nodup_registerSubset C hnodup _)
    · exact ih hnodup

private theorem nonempty_discoverBorders (C : Classifier α T) (S : Finset (Fin C.size))
    (bs : List α) {disc : List (Finset (Fin C.size))} (hne : ∀ X ∈ disc, X.Nonempty) :
    ∀ X ∈ discoverBorders C S bs disc, X.Nonempty := by
  induction bs generalizing disc with
  | nil => exact hne
  | cons σ bs ih =>
    dsimp only [discoverBorders]
    split_ifs with hne'
    · exact ih (nonempty_registerSubset C hne (C.epsClosure_nonempty hne'))
    · exact ih hne

private theorem mem_discoverBorders (C : Classifier α T) (S : Finset (Fin C.size))
    (bs : List α) (disc : List (Finset (Fin C.size))) {σ : α} (hσ : σ ∈ bs)
    (hne : (C.stepSet S σ).Nonempty) :
    C.nextSet S σ ∈ discoverBorders C S bs disc := by
  induction bs generalizing disc with
  | nil => simp at hσ
  | cons τ bs ih =>
    simp only [List.mem_cons] at hσ
    dsimp only [discoverBorders]
    rcases hσ with rfl | hmem
    · simp only [hne, ↓reduceIte]
      exact (prefix_discoverBorders C S bs _).subset (mem_registerSubset_self C disc _)
    · exact ih _ hmem

private theorem epsClosed_discoverBorders (C : Classifier α T) (S : Finset (Fin C.size))
    (bs : List α) (disc : List (Finset (Fin C.size)))
    (hcl : ∀ X ∈ disc, ∀ i ∈ X, ∀ d ∈ C.states[i.val].eps,
      ∀ k : Fin C.size, (k.val : ℤ) = (i.val : ℤ) + d → k ∈ X) :
    ∀ X ∈ discoverBorders C S bs disc, ∀ i ∈ X, ∀ d ∈ C.states[i.val].eps,
      ∀ k : Fin C.size, (k.val : ℤ) = (i.val : ℤ) + d → k ∈ X := by
  induction bs generalizing disc with
  | nil => exact hcl
  | cons σ bs ih =>
    dsimp only [discoverBorders]
    split_ifs with hne'
    · refine ih _ ?_
      intro X hX
      unfold registerSubset at hX
      split_ifs at hX
      · exact hcl X hX
      · simp only [List.mem_append, List.mem_singleton] at hX
        rcases hX with hX' | rfl
        · exact hcl X hX'
        · intro i hi d hd k hk
          exact epsClosure_closed C _ hi hd hk
    · exact ih disc hcl

/-- Helper: preserving `idxOf` under list prefix extension. -/
private theorem idxOf_eq_of_prefix {β : Type*} [BEq β] [LawfulBEq β]
    {l₁ l₂ : List β} (hp : l₁ <+: l₂) {x : β} (hx : x ∈ l₁) :
    l₂.idxOf x = l₁.idxOf x := by
  obtain ⟨r, rfl⟩ := hp
  induction l₁ with
  | nil => simp at hx
  | cons a l₁ ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : (a == x)
    · simp [hxa]
    · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
      have hx' : x ∈ l₁ := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · simp at hxa
        · exact hx'
      exact congrArg Nat.succ (ih hx')

/-- Invariant maintained across every iteration of `Def_determinization`. -/
private def DetInv (C : Classifier α T) (st : DetWorklist C) : Prop :=
  (∃ h0 : 0 < st.discovered.length, st.discovered[0] = C.epsClosure {C.start}) ∧
  ∀ (k : ℕ) (hk : k < st.built.length),
    let S := st.discovered[k]'(Nat.lt_of_lt_of_le hk st.built_le)
    st.built[k].eps = ∅ ∧
    st.built[k].token = C.setClass S ∧
    st.built[k].trans.dom = C.borders S ∧
    ∀ σ ∈ C.borders S,
      if (C.stepSet S σ).Nonempty then
        C.nextSet S σ ∈ st.discovered ∧
        st.built[k].trans.toFun σ =
          some (some ((st.discovered.idxOf (C.nextSet S σ) : ℤ) - (k : ℤ)))
      else
        st.built[k].trans.toFun σ = some none

/-- One iteration of the determinization loop (`Def_determinization`, steps 4–5). -/
private noncomputable def detStep (C : Classifier α T) (st : DetWorklist C)
    (hlt : st.built.length < st.discovered.length) : DetWorklist C :=
  let i := st.built.length
  let S := st.discovered[i]
  let hS : S.Nonempty := st.nonempty_sets S (List.getElem_mem hlt)
  let bords := C.borders S
  let disc' := discoverBorders C S (bords.sort (· ≤ ·)) st.discovered
  let φ : BorderFunc α (Option ℤ) :=
    BorderFunc.ofFinset bords (C.botChar_mem_borders hS) fun σ ↦
      if (C.stepSet S σ).Nonempty then
        some ((disc'.idxOf (C.nextSet S σ) : ℤ) - (i : ℤ))
      else
        none
  let newState : ClassifierState α T :=
    { eps := ∅, trans := φ, token := C.setClass S }
  { discovered := disc'
    nodup := nodup_discoverBorders C S _ st.nodup
    nonempty_sets := nonempty_discoverBorders C S _ st.nonempty_sets
    built := st.built ++ [newState]
    built_le := by
      have hp : st.discovered.length ≤ disc'.length :=
        (prefix_discoverBorders C S (bords.sort (· ≤ ·)) st.discovered).length_le
      simp only [List.length_append, List.length_singleton]
      omega }

private theorem detInv_detStep (C : Classifier α T) (st : DetWorklist C)
    (hlt : st.built.length < st.discovered.length) (hinv : DetInv C st) :
    DetInv C (detStep C st hlt) := by
  obtain ⟨⟨h0, hstart⟩, hbuilt⟩ := hinv
  set S_cur := st.discovered[st.built.length]
  set disc' := discoverBorders C S_cur ((C.borders S_cur).sort (· ≤ ·)) st.discovered
  have hp : st.discovered <+: disc' := prefix_discoverBorders C S_cur _ st.discovered
  have hlen_le : st.discovered.length ≤ disc'.length := hp.length_le
  refine ⟨⟨by change 0 < disc'.length; omega, ?_⟩, ?_⟩
  · change disc'[0]'(by omega) = C.epsClosure {C.start}
    exact (hp.getElem h0).symm.trans hstart
  · intro k hk
    have hk_len : k < st.built.length + 1 := by
      have hk' : k < (st.built ++ [_]).length := hk
      simpa using hk'
    by_cases hlt_k : k < st.built.length
    · have hk_disc : k < st.discovered.length := Nat.lt_of_lt_of_le hlt_k st.built_le
      have hS_eq : disc'[k]'(by omega) = st.discovered[k] := (hp.getElem hk_disc).symm
      obtain ⟨heps, htok, hdom, htr⟩ := hbuilt k hlt_k
      have hbuilt_k : (detStep C st hlt).built[k] = st.built[k] :=
        List.getElem_append_left hlt_k
      have hdisc_k :
          (detStep C st hlt).discovered[k]'(Nat.lt_of_lt_of_le hk (detStep C st hlt).built_le) =
            st.discovered[k] := hS_eq
      dsimp only
      rw [hbuilt_k, hdisc_k]
      refine ⟨heps, htok, hdom, ?_⟩
      intro σ hσ
      have htrσ := htr σ hσ
      split_ifs at htrσ ⊢ with hne
      · obtain ⟨hmem, hfun⟩ := htrσ
        refine ⟨hp.subset hmem, ?_⟩
        change st.built[k].trans.toFun σ =
          some (some ((disc'.idxOf (C.nextSet st.discovered[k] σ) : ℤ) - (k : ℤ)))
        rw [idxOf_eq_of_prefix hp hmem]
        exact hfun
      · exact htrσ
    · have hk_eq : k = st.built.length := by omega
      subst hk_eq
      have hdisc_k : (detStep C st hlt).discovered[st.built.length]'(Nat.lt_of_lt_of_le hk
          (detStep C st hlt).built_le) = S_cur := (hp.getElem hlt).symm
      dsimp only
      rw [hdisc_k]
      refine ⟨by simp [detStep], by simp [detStep, S_cur], by simp [detStep, S_cur], ?_⟩
      intro σ hσ
      simp only [detStep, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        BorderFunc.toFun_ofFinset]
      split_ifs with hne
      · exact ⟨mem_discoverBorders C S_cur _ st.discovered ((Finset.mem_sort (· ≤ ·)).2 hσ) hne,
          rfl⟩
      · rfl

private theorem length_le_card_powerset (C : Classifier α T)
    {l : List (Finset (Fin C.size))} (hnodup : l.Nodup) :
    l.length ≤ Fintype.card (Finset (Fin C.size)) := by
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  rw [← h1]
  exact Finset.card_le_univ l.toFinset

private theorem detStep_measure_lt (C : Classifier α T) (st : DetWorklist C)
    (h : st.built.length < st.discovered.length) :
    Fintype.card (Finset (Fin C.size)) - (detStep C st h).built.length <
      Fintype.card (Finset (Fin C.size)) - st.built.length := by
  have hle : st.discovered.length ≤ Fintype.card (Finset (Fin C.size)) :=
    length_le_card_powerset C st.nodup
  have hinc : (detStep C st h).built.length = st.built.length + 1 := by simp [detStep]
  omega

/-- Run the determinization loop until `‖C_det‖ = ‖H‖` (`Def_determinization`, step 3). -/
private noncomputable def detLoop (C : Classifier α T) (st : DetWorklist C) : DetWorklist C :=
  if h : st.built.length < st.discovered.length then
    detLoop C (detStep C st h)
  else
    st
termination_by Fintype.card (Finset (Fin C.size)) - st.built.length
decreasing_by exact detStep_measure_lt C st h

private theorem detLoop_done (C : Classifier α T) (st : DetWorklist C) :
    (detLoop C st).built.length = (detLoop C st).discovered.length := by
  unfold detLoop
  split_ifs with h
  · exact detLoop_done C (detStep C st h)
  · exact le_antisymm st.built_le (Nat.le_of_not_lt h)
termination_by Fintype.card (Finset (Fin C.size)) - st.built.length
decreasing_by exact detStep_measure_lt C st h

private theorem detLoop_inv (C : Classifier α T) (st : DetWorklist C) (hinv : DetInv C st) :
    DetInv C (detLoop C st) := by
  unfold detLoop
  split_ifs with h
  · exact detLoop_inv C (detStep C st h) (detInv_detStep C st h hinv)
  · exact hinv
termination_by Fintype.card (Finset (Fin C.size)) - st.built.length
decreasing_by exact detStep_measure_lt C st h

private theorem detLoop_epsClosed (C : Classifier α T) (st : DetWorklist C)
    (hcl : ∀ X ∈ st.discovered, ∀ i ∈ X, ∀ d ∈ C.states[i.val].eps,
      ∀ k : Fin C.size, (k.val : ℤ) = (i.val : ℤ) + d → k ∈ X) :
    ∀ X ∈ (detLoop C st).discovered, ∀ i ∈ X, ∀ d ∈ C.states[i.val].eps,
      ∀ k : Fin C.size, (k.val : ℤ) = (i.val : ℤ) + d → k ∈ X := by
  unfold detLoop
  split_ifs with h
  · exact detLoop_epsClosed C (detStep C st h)
      (epsClosed_discoverBorders C _ _ st.discovered hcl)
  · exact hcl
termination_by Fintype.card (Finset (Fin C.size)) - st.built.length
decreasing_by exact detStep_measure_lt C st h

/-- Initial worklist with `S_1 = CLOS_C({1})` and `C_det = ()`
(`Def_determinization`, steps 1–2). -/
private noncomputable def detInit (C : Classifier α T) : DetWorklist C where
  discovered := [C.epsClosure {C.start}]
  nodup := List.nodup_singleton _
  nonempty_sets S hS := by
    simp only [List.mem_singleton] at hS
    subst hS
    exact C.epsClosure_nonempty (Finset.singleton_nonempty C.start)
  built := []
  built_le := by simp

private theorem detInv_init (C : Classifier α T) : DetInv C (detInit C) :=
  ⟨⟨by simp [detInit], rfl⟩, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

/-- Final worklist state produced by `Def_determinization`. -/
private noncomputable def detFinal (C : Classifier α T) : DetWorklist C :=
  detLoop C (detInit C)

/-- The determinized classifier `C_det` constructed from `C` by the subset-construction procedure
of `Def_determinization` (storing relative offsets `H(S'') - i`). -/
noncomputable def determinize (C : Classifier α T) : Classifier α T :=
  let fin := detFinal C
  have hdone : fin.built.length = fin.discovered.length := detLoop_done C (detInit C)
  have hinv : DetInv C fin := detLoop_inv C (detInit C) (detInv_init C)
  { states := fin.built
    nonempty := by
      intro hnil
      have h0 := hinv.1.1
      have := congrArg List.length hnil
      simp only [List.length_nil] at this
      omega
    eps_valid := fun i hi j hj ↦ by
      have heps := (hinv.2 i hi).1
      rw [heps] at hj
      exact absurd hj (Finset.notMem_empty j)
    trans_valid := fun i hi σ hσ j hfun ↦ by
      obtain ⟨_, _, hdom, htr⟩ := hinv.2 i hi
      have hσ' : σ ∈ C.borders (fin.discovered[i]'(by omega)) := hdom ▸ hσ
      have htrσ := htr σ hσ'
      split_ifs at htrσ with hne
      · obtain ⟨hmem, heq⟩ := htrσ
        rw [heq] at hfun
        have hj_eq : j = (fin.discovered.idxOf (C.nextSet (fin.discovered[i]'(by omega)) σ) : ℤ) -
            (i : ℤ) := Option.some_injective _ (Option.some_injective _ hfun.symm)
        have hidx : fin.discovered.idxOf (C.nextSet (fin.discovered[i]'(by omega)) σ) <
            fin.discovered.length := List.idxOf_lt_length_iff.2 hmem
        omega
      · rw [htrσ] at hfun
        simp at hfun }

/-- `C.determinize` is deterministic (`Def_determinization`). -/
theorem isDeterministic_determinize (C : Classifier α T) :
    C.determinize.IsDeterministic := by
  rw [isDeterministic_iff]
  intro i hi
  have hinv : DetInv C (detFinal C) := detLoop_inv C (detInit C) (detInv_init C)
  exact (hinv.2 i hi).1

private theorem token_determinize_eq (C : Classifier α T) (j : Fin C.determinize.size) :
    C.determinize.token j = ((detFinal C).built[j.val]'(j.isLt)).token := by
  rw [token_eq]
  rfl

private theorem idxOf_head_eq_zero {β : Type*} [BEq β] [LawfulBEq β]
    {l : List β} (h0 : 0 < l.length) : l.idxOf l[0] = 0 := by
  cases l with
  | nil => simp at h0
  | cons a l => simp

/-- Core invariant connecting runs of `C` (`R_w`) and deterministic runs of `C_det`
(Steps (1) and (2) in the proof of `Theorem_determinization`). -/
private theorem determinize_runDet_spec (C : Classifier α T) (w : List α) :
    if (C.reachSet w).Nonempty then
      ∃ _hmem : C.reachSet w ∈ (detFinal C).discovered,
        ∃ hlt : (detFinal C).discovered.idxOf (C.reachSet w) < C.determinize.size,
          C.determinize.runDet C.determinize.start w =
            some ⟨(detFinal C).discovered.idxOf (C.reachSet w), hlt⟩ ∧
          C.determinize.token ⟨(detFinal C).discovered.idxOf (C.reachSet w), hlt⟩ =
            C.setClass (C.reachSet w)
    else
      C.determinize.runDet C.determinize.start w = none := by
  have hdone : (detFinal C).built.length = (detFinal C).discovered.length :=
    detLoop_done C (detInit C)
  have hinv : DetInv C (detFinal C) := detLoop_inv C (detInit C) (detInv_init C)
  induction w using List.reverseRecOn with
  | nil =>
    have hne : (C.reachSet []).Nonempty :=
      C.epsClosure_nonempty (Finset.singleton_nonempty C.start)
    simp only [hne, ↓reduceIte]
    obtain ⟨h0, hstart⟩ := hinv.1
    have hmem : C.reachSet [] ∈ (detFinal C).discovered := by
      rw [reachSet_nil, ← hstart]
      exact List.getElem_mem h0
    have hidx0 : (detFinal C).discovered.idxOf (C.reachSet []) = 0 := by
      rw [reachSet_nil, ← hstart]
      exact idxOf_head_eq_zero h0
    have hlt : (detFinal C).discovered.idxOf (C.reachSet []) < C.determinize.size := by
      rw [hidx0]; exact C.determinize.size_pos
    refine ⟨hmem, hlt, ?_, ?_⟩
    · rw [runDet_nil]
      congr 1
      ext
      dsimp only
      rw [start_val, hidx0]
    · rw [token_determinize_eq]
      have htok := (hinv.2 0 (by omega)).2.1
      simp only [hidx0]
      rw [htok, hstart, reachSet_nil]
  | append_singleton w σ ih =>
    rw [runDet_concat, reachSet_concat]
    by_cases hne_w : (C.reachSet w).Nonempty
    · simp only [hne_w, ↓reduceIte] at ih
      obtain ⟨hmem_w, hlt_w, hrun_w, _⟩ := ih
      set idx_w : Fin C.determinize.size := ⟨(detFinal C).discovered.idxOf (C.reachSet w), hlt_w⟩
      rw [hrun_w, Option.bind_some]
      have hget_w : (detFinal C).discovered[idx_w.val]'(by
          have := idx_w.isLt; change idx_w.val < (detFinal C).built.length at this; omega) =
          C.reachSet w := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem_w)
      obtain ⟨_, _, hdom_w, htr_w⟩ := hinv.2 idx_w.val idx_w.isLt
      rw [hget_w] at hdom_w htr_w
      set φ := C.determinize.states[idx_w.val].trans
      have hφ_eq : φ = (detFinal C).built[idx_w.val].trans := rfl
      set b := φ.botBorder σ
      have hb_mem : b ∈ C.borders (C.reachSet w) := hdom_w ▸ φ.botBorder_mem_dom σ
      have hstep_eq : C.stepSet (C.reachSet w) b = C.stepSet (C.reachSet w) σ :=
        stepSet_botBorder_eq C hdom_w σ
      have hnext_eq : C.nextSet (C.reachSet w) b = C.nextSet (C.reachSet w) σ :=
        nextSet_botBorder_eq C hdom_w σ
      have htr_b := htr_w b hb_mem
      have heval_b : φ.toFun b = some (φ.eval σ) := φ.toFun_botBorder σ
      by_cases hne_next : (C.nextSet (C.reachSet w) σ).Nonempty
      · simp only [hne_next, ↓reduceIte]
        have hne_step : (C.stepSet (C.reachSet w) b).Nonempty := by
          rw [hstep_eq]
          exact (nextSet_nonempty_iff C (C.reachSet w) σ).1 hne_next
        simp only [hne_step, ↓reduceIte] at htr_b
        obtain ⟨hmem_next_b, hfun_b⟩ := htr_b
        have hmem_next : C.nextSet (C.reachSet w) σ ∈ (detFinal C).discovered :=
          hnext_eq ▸ hmem_next_b
        have hidx_lt : (detFinal C).discovered.idxOf (C.nextSet (C.reachSet w) σ) <
            C.determinize.size := by
          have hlt := List.idxOf_lt_length_iff.2 hmem_next
          change (detFinal C).discovered.idxOf (C.nextSet (C.reachSet w) σ) <
            (detFinal C).built.length
          omega
        refine ⟨hmem_next, hidx_lt, ?_, ?_⟩
        · rw [stepDet_eq_some_iff]
          refine ⟨((detFinal C).discovered.idxOf (C.nextSet (C.reachSet w) σ) : ℤ) -
              (idx_w.val : ℤ), ?_, by dsimp only; omega⟩
          have heq_opt : some (φ.eval σ) =
              some (some (((detFinal C).discovered.idxOf (C.nextSet (C.reachSet w) σ) : ℤ) -
                (idx_w.val : ℤ))) := by
            rw [← heval_b, hφ_eq, hfun_b, hnext_eq]
          exact Option.some_injective _ heq_opt
        · set idx_n := (detFinal C).discovered.idxOf (C.nextSet (C.reachSet w) σ)
          have htok_n := (hinv.2 idx_n hidx_lt).2.1
          have hget_n : (detFinal C).discovered[idx_n]'(by
              change idx_n < (detFinal C).built.length at hidx_lt; omega) =
              C.nextSet (C.reachSet w) σ :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem_next)
          rw [token_determinize_eq]
          exact htok_n.trans (congrArg C.setClass hget_n)
      · simp only [hne_next, ↓reduceIte]
        have hnot_step : ¬ (C.stepSet (C.reachSet w) b).Nonempty := by
          rw [hstep_eq]
          intro h
          exact hne_next ((nextSet_nonempty_iff C (C.reachSet w) σ).2 h)
        simp only [hnot_step, ↓reduceIte] at htr_b
        rw [stepDet_eq_none_iff]
        have heq_opt : some (φ.eval σ) = some none := by
          rw [← heval_b, hφ_eq, htr_b]
        exact Option.some_injective _ heq_opt
    · simp only [hne_w, ↓reduceIte] at ih
      have hempty : C.reachSet w = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne_w
      have hnext_empty : C.nextSet (C.reachSet w) σ = ∅ := by
        simp [nextSet, hempty]
      have hnot_next : ¬ (C.nextSet (C.reachSet w) σ).Nonempty := by simp [hnext_empty]
      simp [hnot_next, ih]

/-- For a well-formed classifier `C`, `C_det` has the same error token class as `C`. -/
theorem errorToken_determinize_of_wellFormed {C : Classifier α T} (hwf : C.WellFormed) :
    C.determinize.errorToken = C.errorToken := by
  have hspec := determinize_runDet_spec C []
  have hne : (C.reachSet []).Nonempty :=
    C.epsClosure_nonempty (Finset.singleton_nonempty C.start)
  simp only [hne, ↓reduceIte] at hspec
  obtain ⟨_, _, hrun, htok⟩ := hspec
  rw [runDet_nil] at hrun
  have hstart_eq := Option.some_injective _ hrun
  rw [errorToken_eq, hstart_eq, htok, reachSet_nil]
  exact setClass_epsClosure_start_of_wellFormed hwf

/-- Correctness of determinization (`Theorem_determinization`, functional form): for every
well-formed classifier `C` and every word `w`, `C_det` classifies `w` identically to `C`. -/
theorem classify_determinize {C : Classifier α T} (hwf : C.WellFormed) (w : List α) :
    C.determinize.classify w = C.classify w := by
  have herr : C.determinize.errorToken = C.errorToken :=
    errorToken_determinize_of_wellFormed hwf
  have hdet : C.determinize.IsDeterministic := isDeterministic_determinize C
  have hprefix_nonErr : ∀ u : List α,
      (∃ j : Fin C.determinize.size,
        C.determinize.Reaches j u ∧ C.determinize.token j ≠ C.determinize.errorToken) ↔
      (∃ i : Fin C.size, C.Reaches i u ∧ C.token i ≠ C.errorToken) := by
    intro u
    have hspec := determinize_runDet_spec C u
    by_cases hne : (C.reachSet u).Nonempty
    · simp only [hne, ↓reduceIte] at hspec
      obtain ⟨_, _, hrun, htok⟩ := hspec
      constructor
      · rintro ⟨j, hj, hjne⟩
        rw [reaches_iff_runDet_of_isDeterministic hdet, hrun] at hj
        have hjeq := Option.some_injective _ hj
        subst hjeq
        rw [htok, herr] at hjne
        have hnotall : ¬ ∀ i ∈ C.reachSet u, C.token i = C.errorToken := by
          intro hall
          exact hjne ((setClass_eq_errorToken_iff C _).2 hall)
        push Not at hnotall
        obtain ⟨i, hi, htoki⟩ := hnotall
        exact ⟨i, (mem_reachSet_iff_reaches C u i).1 hi, htoki⟩
      · rintro ⟨i, hi, htoki⟩
        refine ⟨_, (reaches_iff_runDet_of_isDeterministic hdet _ u).2 hrun, ?_⟩
        rw [htok, herr]
        intro heq
        exact htoki ((setClass_eq_errorToken_iff C _).1 heq i
          ((mem_reachSet_iff_reaches C u i).2 hi))
    · simp only [hne, ↓reduceIte] at hspec
      constructor
      · rintro ⟨j, hj, _⟩
        rw [reaches_iff_runDet_of_isDeterministic hdet, hspec] at hj
        simp at hj
      · rintro ⟨i, hi, _⟩
        exact absurd ⟨i, (mem_reachSet_iff_reaches C u i).2 hi⟩ hne
  rw [← classifies_iff_classify_eq, classifies_iff]
  have hC := classifies_iff.1 (C.classify_spec w)
  rcases hC with ⟨hnone, hw', ht'⟩ | ⟨hp, hmax, i, hri, hnei, himax, ht'⟩
  · left
    refine ⟨?_, hw', by rw [herr]; exact ht'⟩
    intro u hu j hj
    by_contra hjne
    obtain ⟨i, hri, hnei⟩ := (hprefix_nonErr u).1 ⟨j, hj, hjne⟩
    exact hnei (hnone u hu i hri)
  · right
    have hne : (C.reachSet (C.classify w).1).Nonempty :=
      ⟨i, (mem_reachSet_iff_reaches C _ i).2 hri⟩
    have hspec := determinize_runDet_spec C (C.classify w).1
    simp only [hne, ↓reduceIte] at hspec
    obtain ⟨_, _, hrun, htok⟩ := hspec
    refine ⟨hp, ?_, ?_⟩
    · intro u hu hex
      exact hmax u hu ((hprefix_nonErr u).1 hex)
    · refine ⟨_, (reaches_iff_runDet_of_isDeterministic hdet _ _).2 hrun, ?_, ?_, ?_⟩
      · rw [htok, herr]
        intro heq
        exact hnei ((setClass_eq_errorToken_iff C _).1 heq i
          ((mem_reachSet_iff_reaches C _ i).2 hri))
      · intro j hj _
        rw [reaches_iff_runDet_of_isDeterministic hdet, hrun] at hj
        exact le_of_eq (Option.some_injective _ hj).symm
      · rw [htok, ht']
        obtain ⟨i', hi', hnei', himax', hsc⟩ :=
          setClass_eq_max_token C (C.reachSet (C.classify w).1)
            ⟨i, (mem_reachSet_iff_reaches C _ i).2 hri, hnei⟩
        have hri' : C.Reaches i' (C.classify w).1 := (mem_reachSet_iff_reaches C _ i').1 hi'
        have hieq : i = i' := le_antisymm
          (himax' i ((mem_reachSet_iff_reaches C _ i).2 hri) hnei)
          (himax i' hri' hnei')
        rw [hsc, hieq]

/-- Correctness of determinization (`Theorem_determinization`, exact statement from `main.tex`):
if `C` is well-formed, `C` classifies `w` as `(w', t')`, and `C_det` classifies `w` as `(w'', t'')`,
then `w' = w''` and `t' = t''`. -/
theorem determinize_correct {C : Classifier α T} (hwf : C.WellFormed)
    (w w' w'' : List α) (t' t'' : T)
    (h₁ : C.Classifies w w' t') (h₂ : C.determinize.Classifies w w'' t'') :
    w' = w'' ∧ t' = t'' := by
  rw [classifies_iff_classify_eq] at h₁ h₂
  rw [classify_determinize hwf w, h₁] at h₂
  exact Prod.mk.inj h₂

end DeterminizationAlgorithm

section SharpnessWitness

/-- A 3-state non-well-formed classifier over alphabet `Bool` into token set `Bool` (`false` =
error, `true` = token): state 0 (`false`) has an `ε`-transition to state 1 (`true`), which
transitions on any symbol to state 2 (`true`). -/
private noncomputable def illFormedClassifier : Classifier Bool Bool where
  states :=
    [ { eps := {1}, trans := BorderFunc.const none, token := false },
      { eps := ∅, trans := BorderFunc.const (some 1), token := true },
      { eps := ∅, trans := BorderFunc.const none, token := true } ]
  nonempty := List.cons_ne_nil _ _
  eps_valid i hi j hj := by
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero, Finset.mem_singleton] at hj
      subst hj; simp
    | 1 => simp at hj
    | 2 => simp at hj
    | i + 3 =>
      simp only [List.length_cons, List.length_nil] at hi
      omega
  trans_valid i hi σ hσ j hfun := by
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    match i with
    | 0 => simp at hev
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, BorderFunc.eval_const,
        Option.some.injEq] at hev
      subst hev
      simp
    | 2 => simp at hev
    | i + 3 =>
      simp only [List.length_cons, List.length_nil] at hi
      omega

private theorem size_illFormedClassifier : illFormedClassifier.size = 3 := by
  rfl

/-- Sharpness counterexample for `Theorem_determinization` (also witnessing that the literal
`t_i ≠ t_i` print slip in Definition 5.4 would make `Theorem_determinization` false): there exists
a classifier `C` (failing `C.WellFormed`) and a word `w` such that `C_det` does not classify `w`
the same way as `C`. -/
theorem not_classify_determinize_of_not_wellFormed :
    ∃ (C : Classifier Bool Bool) (w : List Bool),
      ¬ C.WellFormed ∧ C.determinize.classify w ≠ C.classify w := by
  refine ⟨illFormedClassifier, [false], ?_, ?_⟩
  · intro hwf
    have hstep : illFormedClassifier.Step (0, []) (1, []) :=
      Step.eps 0 (by rw [size_illFormedClassifier]; omega) [] 1
        (by simp [illFormedClassifier]) 1 (by omega)
    have htok := (wellFormed_iff.1 hwf) ⟨1, by rw [size_illFormedClassifier]; omega⟩
      (reaches_iff.2 (Steps.single hstep))
    rw [token_eq, errorToken_eq, token_eq] at htok
    simp [illFormedClassifier, start_val] at htok
  · have hC : illFormedClassifier.classify [false] = ([false], true) := by
      rw [← classifies_iff_classify_eq, classifies_iff]
      right
      have hstep01 : illFormedClassifier.Step (0, []) (1, []) :=
        Step.eps 0 (by rw [size_illFormedClassifier]; omega) [] 1
          (by simp [illFormedClassifier]) 1 (by omega)
      have hstep12 : illFormedClassifier.Step (1, []) (2, [false]) :=
        Step.char 1 (by rw [size_illFormedClassifier]; omega) [] false 1
          (by simp [illFormedClassifier]) 2 (by omega)
      have hreach2 :
          illFormedClassifier.Reaches ⟨2, by rw [size_illFormedClassifier]; omega⟩ [false] :=
        reaches_iff.2 (Steps.head hstep01 (Steps.single hstep12))
      refine ⟨List.prefix_rfl, fun u hu _ ↦ hu, ⟨2, by rw [size_illFormedClassifier]; omega⟩,
        hreach2, ?_, ?_, ?_⟩
      · rw [token_eq, errorToken_eq, token_eq]
        simp [illFormedClassifier, start_val]
      · intro j _ _
        have hj : j.val < 3 := j.isLt
        exact Fin.mk_le_mk.2 (by omega)
      · rw [token_eq]; rfl
    have hdet_err : illFormedClassifier.determinize.errorToken = true := by
      have hspec := determinize_runDet_spec illFormedClassifier []
      have hne : (illFormedClassifier.reachSet []).Nonempty :=
        illFormedClassifier.epsClosure_nonempty (Finset.singleton_nonempty _)
      simp only [hne, ↓reduceIte] at hspec
      obtain ⟨_, _, hrun, htok⟩ := hspec
      rw [runDet_nil] at hrun
      have hstart_eq := Option.some_injective _ hrun
      rw [errorToken_eq, hstart_eq, htok]
      have hstep01 : illFormedClassifier.Step (0, []) (1, []) :=
        Step.eps 0 (by rw [size_illFormedClassifier]; omega) [] 1
          (by simp [illFormedClassifier]) 1 (by omega)
      have h1mem : (⟨1, by rw [size_illFormedClassifier]; omega⟩ : Fin illFormedClassifier.size) ∈
          illFormedClassifier.reachSet [] :=
        (mem_reachSet_iff_reaches illFormedClassifier [] _).2 (reaches_iff.2 (Steps.single hstep01))
      have hne_tok : illFormedClassifier.token ⟨1, by rw [size_illFormedClassifier]; omega⟩ ≠
          illFormedClassifier.errorToken := by
        rw [token_eq, errorToken_eq, token_eq]
        simp [illFormedClassifier, start_val]
      obtain ⟨i, _, htok_ne, _, hsc⟩ :=
        setClass_eq_max_token illFormedClassifier _ ⟨_, h1mem, hne_tok⟩
      rw [hsc]
      cases hti : illFormedClassifier.token i
      · exfalso
        apply htok_ne
        rw [hti, errorToken_eq, token_eq]
        simp [illFormedClassifier, start_val]
      · rfl
    have hdet_all : ∀ j : Fin illFormedClassifier.determinize.size,
        illFormedClassifier.determinize.token j = true := by
      intro j
      have hinv : DetInv illFormedClassifier (detFinal illFormedClassifier) :=
        detLoop_inv illFormedClassifier (detInit illFormedClassifier)
          (detInv_init illFormedClassifier)
      have hdone : (detFinal illFormedClassifier).built.length =
          (detFinal illFormedClassifier).discovered.length :=
        detLoop_done illFormedClassifier (detInit illFormedClassifier)
      have htok := (hinv.2 j.val j.isLt).2.1
      rw [token_determinize_eq]
      refine htok.trans ?_
      set S := (detFinal illFormedClassifier).discovered[j.val]'(by
        have := j.isLt
        change j.val < (detFinal illFormedClassifier).built.length at this
        omega)
      have hSne : S.Nonempty :=
        (detFinal illFormedClassifier).nonempty_sets S (List.getElem_mem _)
      by_cases h1 :
          (⟨1, by rw [size_illFormedClassifier]; omega⟩ : Fin illFormedClassifier.size) ∈ S
      · obtain ⟨i, _, hne_i, _, hsc⟩ := setClass_eq_max_token illFormedClassifier S
          ⟨_, h1, by rw [token_eq, errorToken_eq, token_eq]; simp [illFormedClassifier, start_val]⟩
        rw [hsc]
        cases hti : illFormedClassifier.token i
        · exfalso
          apply hne_i
          rw [hti, errorToken_eq, token_eq]
          simp [illFormedClassifier, start_val]
        · rfl
      · by_cases h2 :
            (⟨2, by rw [size_illFormedClassifier]; omega⟩ : Fin illFormedClassifier.size) ∈ S
        · obtain ⟨i, _, hne_i, _, hsc⟩ := setClass_eq_max_token illFormedClassifier S
            ⟨_, h2,
              by rw [token_eq, errorToken_eq, token_eq]; simp [illFormedClassifier, start_val]⟩
          rw [hsc]
          cases hti : illFormedClassifier.token i
          · exfalso
            apply hne_i
            rw [hti, errorToken_eq, token_eq]
            simp [illFormedClassifier, start_val]
          · rfl
        · exfalso
          obtain ⟨s, hs⟩ := hSne
          have hs0 : s = ⟨0, by rw [size_illFormedClassifier]; omega⟩ := by
            have hslt : s.val < 3 := s.isLt
            have hne1 : s.val ≠ 1 := fun h ↦ h1 (by
              have heq : s = ⟨1, by rw [size_illFormedClassifier]; omega⟩ := Fin.ext h
              rwa [← heq])
            have hne2 : s.val ≠ 2 := fun h ↦ h2 (by
              have heq : s = ⟨2, by rw [size_illFormedClassifier]; omega⟩ := Fin.ext h
              rwa [← heq])
            apply Fin.ext
            dsimp only
            omega
          have hclosed := detLoop_epsClosed illFormedClassifier (detInit illFormedClassifier)
            (fun X hX i hi d hd k hk ↦ by
              simp only [detInit, List.mem_singleton] at hX
              subst hX
              exact epsClosure_closed illFormedClassifier _ hi hd hk)
          have h1in := hclosed S (List.getElem_mem _) s hs 1
            (by rw [hs0]; simp [illFormedClassifier])
            ⟨1, by rw [size_illFormedClassifier]; omega⟩ (by rw [hs0]; simp)
          exact h1 h1in
    have hdet_cls : illFormedClassifier.determinize.classify [false] = ([], true) := by
      rw [← classifies_iff_classify_eq, classifies_iff]
      left
      exact ⟨fun _ _ j _ ↦ by rw [hdet_all j, hdet_err], rfl, hdet_err.symm⟩
    rw [hC, hdet_cls]
    simp

end SharpnessWitness

end Classifier

end Papers.arxiv_2209_10313
