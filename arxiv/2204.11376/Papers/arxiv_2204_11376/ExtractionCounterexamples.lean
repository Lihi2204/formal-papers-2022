module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Papers.arxiv_2204_11376.ConcurrentProgram

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Faithfulness Counterexamples for Section 6.2 Program Extraction

Machine-checked counterexamples showing that both explicit hypotheses in Section 6.2 of
Paul Attie and William Cocke, *Model Repair via Symmetry* (`arXiv:2204.11376`), are genuinely
necessary for Theorem `thm:correctRepair` (`correctRepair_bisimulation`) and Lemma
`lem:correctRepair` (`correctRepair_models`):

1. `Papers.arxiv_2204_11376.noninjective_locLabel_counterexample`: without injective per-process
   local state labeling (`Function.Injective locLabel`, implicitly assumed at `main.tex:1153,1214`),
   `extractedGuard_unique_state`, `G`-bisimulation, and `M' ⊨ f` all fail.
2. `Papers.arxiv_2204_11376.partialClosure_counterexample`: stopping whole-set `G`-closure
   `P_part = ⋃_{π ∈ S} π(AC)` (`1 ∈ S ⊆ H`, `main.tex:1229`) once every local state of every
   process acquires an outgoing action yields an `AllReachable` total global state transition
   graph `M_part` for which `G`-bisimulation and `M_part ⊨ f` still fail, requiring the full
   `G`-closure (`main.tex:1231`).
-/

public section

namespace Papers.arxiv_2204_11376

section ExtractionCounterexamples

private abbrev CxState := GlobalState (Fin 2) (Fin 2) Empty Unit

private def cxMk (a b : Fin 2) : CxState where
  localState j := if j = 0 then a else b
  sharedVal x := x.elim

@[simp] private theorem cxMk_zero (a b : Fin 2) : (cxMk a b).localState 0 = a := rfl
@[simp] private theorem cxMk_one (a b : Fin 2) : (cxMk a b).localState 1 = b := rfl

private theorem cxState_eq_cxMk (w : CxState) :
    w = cxMk (w.localState 0) (w.localState 1) := by
  apply GlobalState.ext
  · funext j; fin_cases j <;> rfl
  · funext x; exact x.elim

private theorem cxMk_inj {a₁ b₁ a₂ b₂ : Fin 2} (h : cxMk a₁ b₁ = cxMk a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun x ↦ x.localState 0) h, congrArg (fun x ↦ x.localState 1) h⟩

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem cxMk_single0 (a b c : Fin 2) :
    IsSingleProcessStep 0 (cxMk a c) (cxMk b c) := by
  rw [isSingleProcessStep_iff]
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · rfl

private theorem cxMk_single1 (a b c : Fin 2) :
    IsSingleProcessStep 1 (cxMk a b) (cxMk a c) := by
  rw [isSingleProcessStep_iff]
  intro j hj
  fin_cases j
  · rfl
  · exact absurd rfl hj

private def cxNonInjLabel : Fin 4 → Set (Fin 2)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => {0}
  | ⟨3, _⟩ => {1}

private abbrev CxNonInjState := GlobalState (Fin 2) (Fin 4) Empty Unit

private def cxNonInjMk (a b : Fin 4) : CxNonInjState where
  localState j := if j = 0 then a else b
  sharedVal x := x.elim

@[simp] private theorem cxNonInjMk_zero (a b : Fin 4) :
    (cxNonInjMk a b).localState 0 = a := rfl
@[simp] private theorem cxNonInjMk_one (a b : Fin 4) :
    (cxNonInjMk a b).localState 1 = b := rfl

private theorem cxNonInjState_eq_mk (w : CxNonInjState) :
    w = cxNonInjMk (w.localState 0) (w.localState 1) := by
  apply GlobalState.ext
  · funext j; fin_cases j <;> rfl
  · funext x; exact x.elim

private theorem cxNonInjMk_inj {a₁ b₁ a₂ b₂ : Fin 4}
    (h : cxNonInjMk a₁ b₁ = cxNonInjMk a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun x ↦ x.localState 0) h, congrArg (fun x ↦ x.localState 1) h⟩

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private theorem cxNonInjMk_single0 (a b c : Fin 4) :
    IsSingleProcessStep 0 (cxNonInjMk a c) (cxNonInjMk b c) := by
  rw [isSingleProcessStep_iff]
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · rfl

private theorem cxNonInjMk_single1 (a b c : Fin 4) :
    IsSingleProcessStep 1 (cxNonInjMk a b) (cxNonInjMk a c) := by
  rw [isSingleProcessStep_iff]
  intro j hj
  fin_cases j
  · rfl
  · exact absurd rfl hj

private def cxNonInjM : KripkeStructure CxNonInjState (Fin 2 × Fin 2) where
  states := Set.univ
  finite := by
    have : Finite CxNonInjState := Finite.of_equiv ((Fin 2 → Fin 4) × (Empty → Unit))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun s ↦ (s.localState, s.sharedVal)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Set.toFinite _
  nonempty := ⟨cxNonInjMk 0 2, trivial⟩
  init := {cxNonInjMk 0 2}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨cxNonInjMk 0 2, rfl⟩
  edges := { p | ∃ i : Fin 2, IsSingleProcessStep i p.1 p.2 }
  rel_left _ _ _ := trivial
  rel_right _ _ _ := trivial
  label := GlobalState.globalLabel cxNonInjLabel
  label_outside _ h := False.elim (h trivial)
  total s _ := ⟨s, trivial, 0, isSingleProcessStep_iff.2 fun _ _ ↦ rfl⟩

private theorem cxNonInj_isPermSymmetry :
    IsPermSymmetry cxNonInjM (⊥ : Subgroup (Equiv.Perm (Fin 2))) where
  states_iff _ _ _ := Iff.rfl
  init_iff π hπ s := by
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    simp [one_smul]
  rel_iff π hπ s t := by
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    simp [one_smul]

private def cxNonInjRepMap :
    RepMap cxNonInjM (permSubgroup cxNonInj_isPermSymmetry) where
  toFun s := s
  map_mem _ hs := hs
  respects_orbits := by
    rintro s s' _ _ ⟨g, hg, rfl⟩
    rcases (mem_permSubgroup_iff cxNonInj_isPermSymmetry g).1 hg with ⟨⟨π, hπ⟩, rfl⟩
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    rw [permStateMapping_apply_of_mem cxNonInj_isPermSymmetry ⟨1, Subgroup.one_mem _⟩ trivial,
      one_smul]
  separates_orbits s s' _ _ hno hEq := by
    apply hno
    exact ⟨1, (permSubgroup cxNonInj_isPermSymmetry).one_mem, by simpa using hEq⟩
  idempotent _ _ := rfl

private def cxNonInjN' :
    Substructure (cxNonInjM.quotient (permSubgroup cxNonInj_isPermSymmetry) cxNonInjRepMap) where
  states :=
    {cxNonInjMk 0 2, cxNonInjMk 0 3, cxNonInjMk 1 3, cxNonInjMk 1 2}
  states_subset _ _ := by
    rw [KripkeStructure.quotient_states]
    exact ⟨_, trivial, rfl⟩
  edges := { p |
    (p.1 = cxNonInjMk 0 2 ∧ p.2 = cxNonInjMk 0 3) ∨
    (p.1 = cxNonInjMk 0 3 ∧ p.2 = cxNonInjMk 0 2) ∨
    (p.1 = cxNonInjMk 0 3 ∧ p.2 = cxNonInjMk 1 3) ∨
    (p.1 = cxNonInjMk 1 3 ∧ p.2 = cxNonInjMk 0 3) ∨
    (p.1 = cxNonInjMk 0 2 ∧ p.2 = cxNonInjMk 1 2) ∨
    (p.1 = cxNonInjMk 1 2 ∧ p.2 = cxNonInjMk 0 2) }
  rel_subset := by
    rintro s t h
    rw [KripkeStructure.quotient_rel_iff]
    refine ⟨s, t, ?_, rfl, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, cxNonInjMk_single1 0 2 3⟩
    · exact ⟨1, cxNonInjMk_single1 0 3 2⟩
    · exact ⟨0, cxNonInjMk_single0 0 1 3⟩
    · exact ⟨0, cxNonInjMk_single0 1 0 3⟩
    · exact ⟨0, cxNonInjMk_single0 0 1 2⟩
    · exact ⟨0, cxNonInjMk_single0 1 0 2⟩
  rel_left := by
    rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp
  rel_right := by
    rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp
  total := by
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨cxNonInjMk 0 3, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨cxNonInjMk 0 2, Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨cxNonInjMk 0 3, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨cxNonInjMk 0 2, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  nonempty_init _ := by
    refine ⟨cxNonInjMk 0 2, ?_, Or.inl rfl⟩
    rw [KripkeStructure.quotient_init]
    exact ⟨cxNonInjMk 0 2, rfl, rfl⟩

private theorem cxNonInj_extract_fires {i : Fin 2} {s t u v : CxNonInjState}
    (hi : u.localState i = s.localState i)
    (hother : ∀ j : Fin 2, j ≠ i →
      cxNonInjLabel (u.localState j) = cxNonInjLabel (s.localState j))
    (hv : v = ⟨Function.update u.localState i (t.localState i), t.sharedVal⟩) :
    (extractedAction cxNonInjLabel i s t).Fires cxNonInjLabel i u v := by
  rw [ProcessAction.fires_iff, extractedAction_src, extractedAction_guard,
    extractedAction_assign, extractedAction_dst, extractedGuard_eval_iff]
  refine ⟨hi, ⟨hother, funext fun x ↦ x.elim⟩, ?_, funext fun x ↦ x.elim⟩
  rw [hv]

private theorem cxNonInj_step_mem_lifts {s t : CxNonInjState} {i : Fin 2}
    (hstep : IsSingleProcessStep i s t) (hrel : cxNonInjN'.rel s t)
    {u v : CxNonInjState} (hi : u.localState i = s.localState i)
    (hother : ∀ j : Fin 2, j ≠ i →
      cxNonInjLabel (u.localState j) = cxNonInjLabel (s.localState j))
    (hv : v = ⟨Function.update u.localState i (t.localState i), t.sharedVal⟩) :
    (extractProgram cxNonInjLabel (⊥ : Subgroup (Equiv.Perm (Fin 2)))
      (allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN')).Step
      cxNonInjLabel u v := by
  rw [ConcurrentProgram.step_iff]
  refine ⟨i, extractedAction cxNonInjLabel i s t, ?_, cxNonInj_extract_fires hi hother hv⟩
  rw [mem_extractProgram_actions_iff]
  refine ⟨1, Subgroup.one_mem _, s, i, t, ?_, rfl, (ProcessAction.mapPerm_one _).symm⟩
  rw [mem_allLifts_iff]
  exact ⟨⟨i, hstep⟩, hstep, hrel⟩

private theorem cxNonInj_step_mem_states {u v : CxNonInjState}
    (h : (extractProgram cxNonInjLabel (⊥ : Subgroup (Equiv.Perm (Fin 2)))
      (allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN')).Step cxNonInjLabel u v) :
    u ∈ cxNonInjN'.states ∧ v ∈ cxNonInjN'.states := by
  rw [ConcurrentProgram.step_iff] at h
  rcases h with ⟨j, act, hact, hfire⟩
  rw [mem_extractProgram_actions_iff] at hact
  rcases hact with ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩
  rw [mem_allLifts_iff] at hmem
  rcases hmem with ⟨_, hsingle, hrel⟩
  rw [Subgroup.mem_bot] at hπ
  subst hπ
  rw [Equiv.Perm.one_apply, ProcessAction.mapPerm_one, ProcessAction.fires_iff,
    extractedAction_src, extractedAction_guard, extractedAction_dst] at hfire
  rcases hfire with ⟨hsrc, hguard, hloc, _⟩
  rw [extractedGuard_eval_iff] at hguard
  have hu01 : ∀ k : Fin 2, u.localState k = s.localState k ∨
      ((u.localState k = 0 ∨ u.localState k = 1) ∧
       (s.localState k = 0 ∨ s.localState k = 1)) := by
    intro k
    by_cases hki : k = i
    · left; subst hki; exact hsrc
    · have hlbl := hguard.1 k hki
      rcases fin4_cases (u.localState k) with ha | ha | ha | ha <;>
        rcases fin4_cases (s.localState k) with hb | hb | hb | hb
      · exact Or.inl (ha.trans hb.symm)
      · exact Or.inr ⟨Or.inl ha, Or.inr hb⟩
      · have h0 := congrArg ((0 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h0
      · have h1 := congrArg ((1 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h1
      · exact Or.inr ⟨Or.inr ha, Or.inl hb⟩
      · exact Or.inl (ha.trans hb.symm)
      · have h0 := congrArg ((0 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h0
      · have h1 := congrArg ((1 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h1
      · have h0 := congrArg ((0 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h0
      · have h0 := congrArg ((0 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h0
      · exact Or.inl (ha.trans hb.symm)
      · have h0 := congrArg ((0 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h0
      · have h1 := congrArg ((1 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h1
      · have h1 := congrArg ((1 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h1
      · have h1 := congrArg ((1 : Fin 2) ∈ ·) hlbl
        simp [ha, hb, cxNonInjLabel] at h1
      · exact Or.inl (ha.trans hb.symm)
  have hmem_N' : ∀ w : CxNonInjState,
      (w.localState 0 = 0 ∨ w.localState 0 = 1) →
      (w.localState 1 = 2 ∨ w.localState 1 = 3) →
      w ∈ cxNonInjN'.states := by
    intro w hw0 hw1
    rw [cxNonInjState_eq_mk w]
    rcases hw0 with h0 | h0 <;> rcases hw1 with h1 | h1 <;>
      rw [h0, h1] <;> simp [cxNonInjN']
  rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases i
    · exact absurd (isSingleProcessStep_iff.1 hsingle 1 (by decide)) (by decide)
    · have h1 : u.localState 1 = 2 := hsrc
      have h0' := hu01 0
      simp only [cxNonInjMk_zero] at h0'
      have hu0 : u.localState 0 = 0 ∨ u.localState 0 = 1 := by
        rcases h0' with h0 | ⟨h0, _⟩
        · exact Or.inl h0
        · exact h0
      have hv0 : v.localState 0 = 0 ∨ v.localState 0 = 1 := by
        rw [hloc]; simpa using hu0
      have hv1 : v.localState 1 = 3 := by rw [hloc]; rfl
      exact ⟨hmem_N' u hu0 (Or.inl h1), hmem_N' v hv0 (Or.inr hv1)⟩
  · fin_cases i
    · exact absurd (isSingleProcessStep_iff.1 hsingle 1 (by decide)) (by decide)
    · have h1 : u.localState 1 = 3 := hsrc
      have h0' := hu01 0
      simp only [cxNonInjMk_zero] at h0'
      have hu0 : u.localState 0 = 0 ∨ u.localState 0 = 1 := by
        rcases h0' with h0 | ⟨h0, _⟩
        · exact Or.inl h0
        · exact h0
      have hv0 : v.localState 0 = 0 ∨ v.localState 0 = 1 := by
        rw [hloc]; simpa using hu0
      have hv1 : v.localState 1 = 2 := by rw [hloc]; rfl
      exact ⟨hmem_N' u hu0 (Or.inr h1), hmem_N' v hv0 (Or.inl hv1)⟩
  · fin_cases i
    · have h0 : u.localState 0 = 0 := hsrc
      have h1' := hu01 1
      simp only [cxNonInjMk_one] at h1'
      rcases h1' with h1 | ⟨_, h1 | h1⟩
      · have hv0 : v.localState 0 = 1 := by rw [hloc]; rfl
        have hv1 : v.localState 1 = 3 := by rw [hloc]; simpa using h1
        exact ⟨hmem_N' u (Or.inl h0) (Or.inr h1), hmem_N' v (Or.inr hv0) (Or.inr hv1)⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    · exact absurd (isSingleProcessStep_iff.1 hsingle 0 (by decide)) (by decide)
  · fin_cases i
    · have h0 : u.localState 0 = 1 := hsrc
      have h1' := hu01 1
      simp only [cxNonInjMk_one] at h1'
      rcases h1' with h1 | ⟨_, h1 | h1⟩
      · have hv0 : v.localState 0 = 0 := by rw [hloc]; rfl
        have hv1 : v.localState 1 = 3 := by rw [hloc]; simpa using h1
        exact ⟨hmem_N' u (Or.inr h0) (Or.inr h1), hmem_N' v (Or.inl hv0) (Or.inr hv1)⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    · exact absurd (isSingleProcessStep_iff.1 hsingle 0 (by decide)) (by decide)
  · fin_cases i
    · have h0 : u.localState 0 = 0 := hsrc
      have h1' := hu01 1
      simp only [cxNonInjMk_one] at h1'
      rcases h1' with h1 | ⟨_, h1 | h1⟩
      · have hv0 : v.localState 0 = 1 := by rw [hloc]; rfl
        have hv1 : v.localState 1 = 2 := by rw [hloc]; simpa using h1
        exact ⟨hmem_N' u (Or.inl h0) (Or.inl h1), hmem_N' v (Or.inr hv0) (Or.inl hv1)⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    · exact absurd (isSingleProcessStep_iff.1 hsingle 0 (by decide)) (by decide)
  · fin_cases i
    · have h0 : u.localState 0 = 1 := hsrc
      have h1' := hu01 1
      simp only [cxNonInjMk_one] at h1'
      rcases h1' with h1 | ⟨_, h1 | h1⟩
      · have hv0 : v.localState 0 = 0 := by rw [hloc]; rfl
        have hv1 : v.localState 1 = 2 := by rw [hloc]; simpa using h1
        exact ⟨hmem_N' u (Or.inr h0) (Or.inl h1), hmem_N' v (Or.inl hv0) (Or.inl hv1)⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    · exact absurd (isSingleProcessStep_iff.1 hsingle 0 (by decide)) (by decide)

private noncomputable def cxNonInjM' : KripkeStructure CxNonInjState (Fin 2 × Fin 2) where
  states := { s | s ∈ cxNonInjM.states ∧ cxNonInjRepMap s ∈ cxNonInjN'.states }
  finite := cxNonInjM.finite.subset (fun _ hs ↦ hs.1)
  nonempty := ⟨cxNonInjMk 0 2, trivial, Or.inl rfl⟩
  init := cxNonInjM.init ∩ { s | s ∈ cxNonInjM.states ∧ cxNonInjRepMap s ∈ cxNonInjN'.states }
  init_subset := Set.inter_subset_right
  init_nonempty := ⟨cxNonInjMk 0 2, rfl, trivial, Or.inl rfl⟩
  edges := { p | (extractProgram cxNonInjLabel (⊥ : Subgroup (Equiv.Perm (Fin 2)))
    (allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN')).Step cxNonInjLabel p.1 p.2 }
  rel_left _ _ h := ⟨trivial, (cxNonInj_step_mem_states h).1⟩
  rel_right _ _ h := ⟨trivial, (cxNonInj_step_mem_states h).2⟩
  label s := by
    classical
    exact if s ∈ cxNonInjN'.states then cxNonInjM.label s else ∅
  label_outside s hs := by
    classical
    have hs' : s ∉ cxNonInjN'.states := fun h ↦ hs ⟨trivial, h⟩
    simp [hs']
  total s hs := by
    have hsN' : s ∈ cxNonInjN'.states := hs.2
    obtain ⟨t, htN', hrel⟩ := cxNonInjN'.total hsN'
    have htM' :
        t ∈ { s | s ∈ cxNonInjM.states ∧ cxNonInjRepMap s ∈ cxNonInjN'.states } :=
      ⟨trivial, htN'⟩
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨cxNonInjMk 0 3, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single1 0 2 3) (Or.inl ⟨rfl, rfl⟩) rfl (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
    · refine ⟨cxNonInjMk 0 2, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single1 0 3 2) (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
    · refine ⟨cxNonInjMk 1 3, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single0 0 1 3) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) rfl
        (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
    · refine ⟨cxNonInjMk 0 3, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single0 1 0 3) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) rfl
        (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
    · refine ⟨cxNonInjMk 1 2, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single0 0 1 2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) rfl
        (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
    · refine ⟨cxNonInjMk 0 2, htM', cxNonInj_step_mem_lifts
        (cxNonInjMk_single0 1 0 2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) rfl
        (fun _ _ ↦ rfl) ?_⟩
      apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim

private def cxNonInjSpec : CTLFormula (Fin 2 × Fin 2) :=
  .AX (.or (.atom (1, 1)) (.AX (.atom (1, 0))))

/-- **Section 6.2 non-injective labeling counterexample (`main.tex:1214`)**: without
`Function.Injective locLabel`, `extractedGuard_unique_state`, `correctRepair_bisimulation`, and
`correctRepair_models` all fail even when `M`, `N'`, and the extracted program's transition graph
`M'` are all total and `AllReachable` Kripke structures. -/
theorem noninjective_locLabel_counterexample :
    ∃ (M : KripkeStructure (GlobalState (Fin 2) (Fin 4) Empty Unit) (Fin 2 × Fin 2))
      (H : Subgroup (Equiv.Perm (Fin 2))) (hH : IsPermSymmetry M H)
      (ϑ : RepMap M (permSubgroup hH))
      (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
      (L : Set (GlobalState (Fin 2) (Fin 4) Empty Unit × Fin 2 ×
        GlobalState (Fin 2) (Fin 4) Empty Unit))
      (locLabel : Fin 4 → Set (Fin 2)) (f : CTLFormula (Fin 2 × Fin 2)),
      M.label = GlobalState.globalLabel locLabel ∧
      M.AllReachable ∧
      (N'.toKripkeStructure hN').AllReachable ∧
      ValidLiftSelection hH ϑ N' L ∧
      ¬ Function.Injective locLabel ∧
      (∃ (i : Fin 2) (s u : GlobalState (Fin 2) (Fin 4) Empty Unit),
        u ≠ s ∧ u.localState i = s.localState i ∧
        (extractedGuard locLabel i s).eval locLabel u) ∧
      IsGInvariant M (permSubgroup hH) f ∧
      (N'.toKripkeStructure hN').Models f ∧
      ∃ M' : KripkeStructure (GlobalState (Fin 2) (Fin 4) Empty Unit) (Fin 2 × Fin 2),
        M'.IsSubstructure M ∧
        M'.states = { s | s ∈ M.states ∧ ϑ s ∈ N'.states } ∧
        M'.init = M.init ∩ M'.states ∧
        M'.rel = (extractProgram locLabel H L).Step locLabel ∧
        M'.AllReachable ∧
        ¬ IsGBisimulationBetween M (N'.toKripkeStructure hN') M' (permSubgroup hH)
          (fun s t ↦ s ∈ (N'.toKripkeStructure hN').states ∧ t ∈ M'.states ∧
            ∃ g ∈ permSubgroup hH, t = g s) ∧
        ¬ M'.Models f := by
  have hN'ne : cxNonInjN'.states.Nonempty := ⟨cxNonInjMk 0 2, Or.inl rfl⟩
  have hSingle : ∀ ⦃s t⦄, cxNonInjM.rel s t → ∃ i : Fin 2, IsSingleProcessStep i s t :=
    fun _ _ h ↦ h
  have hL : ValidLiftSelection cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN'
      (allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN') :=
    allLifts_valid cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN' hSingle
  have hMReach : cxNonInjM.AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro t _
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxNonInjMk 0 2, rfl, (cxNonInjM.reachableFrom_iff).2 ⟨trivial, ?_⟩⟩
    have h1 : cxNonInjM.rel (cxNonInjMk 0 2) (cxNonInjMk (t.localState 0) 2) :=
      ⟨0, cxNonInjMk_single0 0 (t.localState 0) 2⟩
    have h2 : cxNonInjM.rel (cxNonInjMk (t.localState 0) 2) t := by
      refine ⟨1, ?_⟩
      rw [cxNonInjState_eq_mk t]
      exact cxNonInjMk_single1 (t.localState 0) 2 (t.localState 1)
    exact (Relation.ReflTransGen.single h1).tail h2
  have hN'init02 : cxNonInjMk 0 2 ∈ (cxNonInjN'.toKripkeStructure hN'ne).init := by
    rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff]
    refine ⟨?_, Or.inl rfl⟩
    rw [KripkeStructure.quotient_init]
    exact ⟨cxNonInjMk 0 2, rfl, rfl⟩
  have hN'Reach : (cxNonInjN'.toKripkeStructure hN'ne).AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro t ht
    rw [Substructure.toKripkeStructure_states] at ht
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxNonInjMk 0 2, hN'init02, (KripkeStructure.reachableFrom_iff _).2 ⟨?_, ?_⟩⟩
    · rw [Substructure.toKripkeStructure_states]; exact Or.inl rfl
    · have h02_03 : (cxNonInjN'.toKripkeStructure hN'ne).rel
          (cxNonInjMk 0 2) (cxNonInjMk 0 3) := by
        rw [Substructure.toKripkeStructure_rel]; exact Or.inl ⟨rfl, rfl⟩
      have h03_13 : (cxNonInjN'.toKripkeStructure hN'ne).rel
          (cxNonInjMk 0 3) (cxNonInjMk 1 3) := by
        rw [Substructure.toKripkeStructure_rel]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h02_12 : (cxNonInjN'.toKripkeStructure hN'ne).rel
          (cxNonInjMk 0 2) (cxNonInjMk 1 2) := by
        rw [Substructure.toKripkeStructure_rel]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      rcases ht with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h02_03
      · exact (Relation.ReflTransGen.single h02_03).tail h03_13
      · exact Relation.ReflTransGen.single h02_12
  have hM'Sub : cxNonInjM'.IsSubstructure cxNonInjM :=
    { states_subset := fun _ hs ↦ hs.1
      init_eq := rfl
      rel_subset := fun u v h ↦ by
        change (extractProgram cxNonInjLabel (⊥ : Subgroup (Equiv.Perm (Fin 2)))
          (allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN')).Step
          cxNonInjLabel u v at h
        rw [ConcurrentProgram.step_iff] at h
        rcases h with ⟨j, act, hact, hfire⟩
        rw [mem_extractProgram_actions_iff] at hact
        rcases hact with ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩
        rw [mem_allLifts_iff] at hmem
        rcases hmem with ⟨_, hsingle, _⟩
        rw [Subgroup.mem_bot] at hπ
        subst hπ
        rw [Equiv.Perm.one_apply, ProcessAction.mapPerm_one, ProcessAction.fires_iff,
          extractedAction_src, extractedAction_dst] at hfire
        refine ⟨i, isSingleProcessStep_iff.2 fun k hk ↦ ?_⟩
        rw [hfire.2.2.1, Function.update_of_ne hk]
      label_eq := fun s hs ↦ by
        classical
        dsimp only [cxNonInjM']
        exact ite_eq_left_iff.2 (fun h ↦ absurd hs.2 h) }
  have hstep02_03 : cxNonInjM'.rel (cxNonInjMk 0 2) (cxNonInjMk 0 3) := by
    refine cxNonInj_step_mem_lifts (cxNonInjMk_single1 0 2 3)
      (Or.inl ⟨rfl, rfl⟩) rfl (fun _ _ ↦ rfl) ?_
    apply GlobalState.ext
    · funext j; fin_cases j <;> rfl
    · funext x; exact x.elim
  have hstep03_13 : cxNonInjM'.rel (cxNonInjMk 0 3) (cxNonInjMk 1 3) := by
    refine cxNonInj_step_mem_lifts (cxNonInjMk_single0 0 1 3)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) rfl (fun _ _ ↦ rfl) ?_
    apply GlobalState.ext
    · funext j; fin_cases j <;> rfl
    · funext x; exact x.elim
  have hstep02_12 : cxNonInjM'.rel (cxNonInjMk 0 2) (cxNonInjMk 1 2) := by
    refine cxNonInj_step_mem_lifts (cxNonInjMk_single0 0 1 2)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) rfl (fun _ _ ↦ rfl) ?_
    apply GlobalState.ext
    · funext j; fin_cases j <;> rfl
    · funext x; exact x.elim
  have hstep12_13 : cxNonInjM'.rel (cxNonInjMk 1 2) (cxNonInjMk 1 3) := by
    refine cxNonInj_step_mem_lifts (cxNonInjMk_single1 0 2 3)
      (Or.inl ⟨rfl, rfl⟩) rfl ?_ ?_
    · intro j hj; fin_cases j
      · rfl
      · exact absurd rfl hj
    · apply GlobalState.ext
      · funext j; fin_cases j <;> rfl
      · funext x; exact x.elim
  have hM'Reach : cxNonInjM'.AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro t ht
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxNonInjMk 0 2, ⟨rfl, trivial, Or.inl rfl⟩,
      (cxNonInjM'.reachableFrom_iff).2 ⟨⟨trivial, Or.inl rfl⟩, ?_⟩⟩
    rcases ht.2 with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hstep02_03
    · exact (Relation.ReflTransGen.single hstep02_03).tail hstep03_13
    · exact Relation.ReflTransGen.single hstep02_12
  refine ⟨cxNonInjM, ⊥, cxNonInj_isPermSymmetry, cxNonInjRepMap, cxNonInjN', hN'ne,
    allLifts cxNonInj_isPermSymmetry cxNonInjRepMap cxNonInjN', cxNonInjLabel, cxNonInjSpec,
    rfl, hMReach, hN'Reach, hL, ?_, ?_, ?_, ?_, cxNonInjM', hM'Sub, rfl, rfl, rfl, hM'Reach,
    ?_, ?_⟩
  · intro hinj
    have h01 : (0 : Fin 4) = 1 := hinj rfl
    exact absurd h01 (by decide)
  · refine ⟨1, cxNonInjMk 0 2, cxNonInjMk 1 2, ?_, rfl, ?_⟩
    · intro heq
      exact absurd (cxNonInjMk_inj heq).1 (by decide)
    · rw [extractedGuard_eval_iff]
      refine ⟨fun j hj ↦ ?_, funext fun x ↦ x.elim⟩
      fin_cases j
      · rfl
      · exact absurd rfl hj
  · rw [isGInvariant_iff]
    intro P hP s hs g hg
    rcases (mem_permSubgroup_iff cxNonInj_isPermSymmetry g).1 hg with ⟨⟨π, hπ⟩, rfl⟩
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    rw [permStateMapping_apply_of_mem cxNonInj_isPermSymmetry ⟨1, Subgroup.one_mem _⟩ hs,
      one_smul]
  · rw [KripkeStructure.models_iff]
    intro s₀ hs₀
    rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff] at hs₀
    have hs₀_eq : s₀ = cxNonInjMk 0 2 := by
      rcases hs₀ with ⟨hs₀init, _⟩
      rw [KripkeStructure.quotient_init] at hs₀init
      rcases hs₀init with ⟨t, ht, hteq⟩
      have ht' : t = cxNonInjMk 0 2 := ht
      subst ht'
      exact hteq.symm
    subst hs₀_eq
    have hlbl : ∀ w ∈ cxNonInjN'.states,
        (cxNonInjN'.toKripkeStructure hN'ne).label w = cxNonInjM.label w := by
      intro w hw
      rw [Substructure.toKripkeStructure_label_of_mem hN'ne hw,
        cxNonInjM.quotient_label_of_mem (permSubgroup cxNonInj_isPermSymmetry)
          cxNonInjRepMap (cxNonInjN'.states_subset hw)]
    rw [cxNonInjSpec, KripkeStructure.satisfies_AX_iff]
    intro t ht
    rw [Substructure.toKripkeStructure_rel] at ht
    rw [KripkeStructure.satisfies_or_iff]
    rcases ht with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · left
      rw [KripkeStructure.satisfies_atom_iff, hlbl _ (Or.inr (Or.inl rfl))]
      simp [cxNonInjM, GlobalState.mem_globalLabel_iff, cxNonInjLabel]
    · exact absurd (cxNonInjMk_inj h).2 (by decide)
    · exact absurd (cxNonInjMk_inj h).2 (by decide)
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
    · right
      rw [KripkeStructure.satisfies_AX_iff]
      intro w hw
      rw [Substructure.toKripkeStructure_rel] at hw
      rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd (cxNonInjMk_inj h).1 (by decide)
      · exact absurd (cxNonInjMk_inj h).2 (by decide)
      · exact absurd (cxNonInjMk_inj h).1 (by decide)
      · exact absurd (cxNonInjMk_inj h).2 (by decide)
      · exact absurd (cxNonInjMk_inj h).1 (by decide)
      · rw [KripkeStructure.satisfies_atom_iff, hlbl _ (Or.inl rfl)]
        simp [cxNonInjM, GlobalState.mem_globalLabel_iff, cxNonInjLabel]
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
  · intro hbisim
    have hR : cxNonInjMk 1 2 ∈ (cxNonInjN'.toKripkeStructure hN'ne).states ∧
        cxNonInjMk 1 2 ∈ cxNonInjM'.states ∧
        ∃ g ∈ permSubgroup cxNonInj_isPermSymmetry, cxNonInjMk 1 2 = g (cxNonInjMk 1 2) := by
      rw [Substructure.toKripkeStructure_states]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨trivial, Or.inr (Or.inr (Or.inr rfl))⟩,
        1, (permSubgroup cxNonInj_isPermSymmetry).one_mem, rfl⟩
    obtain ⟨s', hs'rel, _, _, g, hg, hs'eq⟩ := hbisim.transfer_right hR hstep12_13
    rcases (mem_permSubgroup_iff cxNonInj_isPermSymmetry g).1 hg with ⟨⟨π, hπ⟩, rfl⟩
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    rw [permStateMapping_apply_of_mem cxNonInj_isPermSymmetry ⟨1, Subgroup.one_mem _⟩ trivial,
      one_smul] at hs'eq
    subst hs'eq
    rw [Substructure.toKripkeStructure_rel] at hs'rel
    rcases hs'rel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
    · exact absurd (cxNonInjMk_inj h).2 (by decide)
    · exact absurd (cxNonInjMk_inj h).1 (by decide)
    · exact absurd (cxNonInjMk_inj h).2 (by decide)
  · rw [KripkeStructure.models_iff]
    intro hmod
    have hAX := hmod (cxNonInjMk 0 2) ⟨rfl, trivial, Or.inl rfl⟩
    rw [cxNonInjSpec, KripkeStructure.satisfies_AX_iff] at hAX
    have h12 := hAX (cxNonInjMk 1 2) hstep02_12
    rw [KripkeStructure.satisfies_or_iff, KripkeStructure.satisfies_atom_iff,
      KripkeStructure.satisfies_AX_iff] at h12
    classical
    have h12_mem : cxNonInjMk 1 2 ∈ cxNonInjN'.states := Or.inr (Or.inr (Or.inr rfl))
    have h13_mem : cxNonInjMk 1 3 ∈ cxNonInjN'.states := Or.inr (Or.inr (Or.inl rfl))
    rcases h12 with h12_atom | h12_AX
    · simp only [cxNonInjM', h12_mem, ↓reduceIte, cxNonInjM, GlobalState.mem_globalLabel_iff,
        cxNonInjLabel, cxNonInjMk_one] at h12_atom
      exact absurd h12_atom (by decide)
    · have h13_atom := h12_AX (cxNonInjMk 1 3) hstep12_13
      rw [KripkeStructure.satisfies_atom_iff] at h13_atom
      simp only [cxNonInjM', h13_mem, ↓reduceIte, cxNonInjM, GlobalState.mem_globalLabel_iff,
        cxNonInjLabel, cxNonInjMk_one] at h13_atom
      exact absurd h13_atom (by decide)

private def cxPartLabel (q : Fin 2) : Set (Fin 2) := {q}

private theorem cxPartLabel_injective : Function.Injective cxPartLabel :=
  Set.singleton_injective

private def cxPartM : KripkeStructure CxState (Fin 2 × Fin 2) where
  states := Set.univ
  finite := by
    have : Finite CxState := Finite.of_equiv ((Fin 2 → Fin 2) × (Empty → Unit))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun s ↦ (s.localState, s.sharedVal)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Set.toFinite _
  nonempty := ⟨cxMk 0 0, trivial⟩
  init := {cxMk 0 0}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨cxMk 0 0, rfl⟩
  edges := { p | ∃ i : Fin 2, IsSingleProcessStep i p.1 p.2 }
  rel_left _ _ _ := trivial
  rel_right _ _ _ := trivial
  label := GlobalState.globalLabel cxPartLabel
  label_outside _ h := False.elim (h trivial)
  total s _ := ⟨s, trivial, 0, isSingleProcessStep_iff.2 fun _ _ ↦ rfl⟩

private theorem cxPart_isPermSymmetry :
    IsPermSymmetry cxPartM (⊤ : Subgroup (Equiv.Perm (Fin 2))) where
  states_iff _ _ _ := Iff.rfl
  init_iff π _ s := by
    simp only [cxPartM, Set.mem_singleton_iff]
    constructor <;> intro hs <;> apply GlobalState.ext
    · funext j
      have h0 : (π • s).localState 0 = 0 := by
        simpa [cxMk] using congrArg (fun x ↦ x.localState 0) hs
      have h1 : (π • s).localState 1 = 0 := by
        simpa [cxMk] using congrArg (fun x ↦ x.localState 1) hs
      simp only [GlobalState.perm_smul_localState] at h0 h1
      rcases fin2_cases j with rfl | rfl
      · rcases fin2_cases (π⁻¹ 0) with hi | hi
        · rw [hi] at h0; exact h0
        · have hpi1 : π⁻¹ 1 = 0 := by
            rcases fin2_cases (π⁻¹ 1) with h1' | h1'
            · exact h1'
            · exact absurd ((π⁻¹).injective (hi.trans h1'.symm)) (by decide)
          rw [hpi1] at h1; exact h1
      · rcases fin2_cases (π⁻¹ 1) with hi | hi
        · have hpi0 : π⁻¹ 0 = 1 := by
            rcases fin2_cases (π⁻¹ 0) with h0' | h0'
            · exact absurd ((π⁻¹).injective (hi.trans h0'.symm)) (by decide)
            · exact h0'
          rw [hpi0] at h0; exact h0
        · rw [hi] at h1; exact h1
    · funext x; exact x.elim
    · funext j
      simp only [GlobalState.perm_smul_localState, hs, cxMk]
      rcases fin2_cases (π⁻¹ j) with h | h <;> simp [h]
    · funext x; exact x.elim
  rel_iff π _ s t := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨π⁻¹ i, ?_⟩
      simpa using hi.mapPerm π⁻¹
    · rintro ⟨i, hi⟩
      exact ⟨π i, hi.mapPerm π⟩

private def cxPartRepMap : RepMap cxPartM (permSubgroup cxPart_isPermSymmetry) where
  toFun s :=
    if s.localState 0 ≤ s.localState 1 then s
    else cxMk (s.localState 1) (s.localState 0)
  map_mem _ _ := trivial
  respects_orbits := by
    rintro s s' _ _ ⟨g, hg, rfl⟩
    rcases (mem_permSubgroup_iff cxPart_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
    rw [permStateMapping_apply_of_mem cxPart_isPermSymmetry ⟨π, trivial⟩ trivial]
    by_cases hp : π 0 = 0 ∧ π 1 = 1
    · have hid : π = 1 := by
        ext j; fin_cases j <;> simp [hp.1, hp.2]
      subst hid; simp [one_smul]
    · have hswap : π 0 = 1 ∧ π 1 = 0 := by
        rcases fin2_cases (π 0) with h0 | h0 <;> rcases fin2_cases (π 1) with h1 | h1
        · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
        · exact absurd ⟨h0, h1⟩ hp
        · exact ⟨h0, h1⟩
        · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
      have hinv0 : π⁻¹ 0 = 1 := π.injective (by simp [hswap.2])
      have hinv1 : π⁻¹ 1 = 0 := π.injective (by simp [hswap.1])
      have hsub0 : (π • s).localState 0 = s.localState 1 := by
        rw [GlobalState.perm_smul_localState, hinv0]
      have hsub1 : (π • s).localState 1 = s.localState 0 := by
        rw [GlobalState.perm_smul_localState, hinv1]
      dsimp only
      rw [hsub0, hsub1]
      split_ifs with hle1 hle2 <;> apply GlobalState.ext
      · have hEq : s.localState 0 = s.localState 1 := le_antisymm hle1 hle2
        funext j; rcases fin2_cases j with rfl | rfl
        · rw [hsub0, hEq]
        · rw [hsub1, hEq]
      · funext x; exact x.elim
      · funext j; rcases fin2_cases j with rfl | rfl <;> rfl
      · funext x; exact x.elim
      · funext j; rcases fin2_cases j with rfl | rfl
        · exact hsub0.symm
        · exact hsub1.symm
      · funext x; exact x.elim
      · exact False.elim (by omega)
      · funext x; exact x.elim
  separates_orbits := by
    intro s s' _ _ hno hEq
    apply hno
    have horb : ∀ u : CxState,
        ∃ g ∈ permSubgroup cxPart_isPermSymmetry,
          g u = if u.localState 0 ≤ u.localState 1 then u
                else cxMk (u.localState 1) (u.localState 0) := by
      intro u
      by_cases hle : u.localState 0 ≤ u.localState 1
      · simp only [hle, ↓reduceIte]; exact ⟨1, (permSubgroup _).one_mem, rfl⟩
      · simp only [hle, ↓reduceIte]
        refine ⟨permStateMapping cxPart_isPermSymmetry ⟨Equiv.swap 0 1, trivial⟩,
          permStateMapping_mem_permSubgroup _ _, ?_⟩
        rw [permStateMapping_apply_of_mem cxPart_isPermSymmetry ⟨Equiv.swap 0 1, trivial⟩ trivial]
        apply GlobalState.ext
        · funext j; fin_cases j <;> simp [cxMk]
        · funext x; exact x.elim
    obtain ⟨g₁, hg₁, hgu₁⟩ := horb s
    obtain ⟨g₂, hg₂, hgu₂⟩ := horb s'
    refine ⟨g₂⁻¹ * g₁, (permSubgroup _).mul_mem ((permSubgroup _).inv_mem hg₂) hg₁, ?_⟩
    rw [StateMapping.mul_apply, hgu₁, hEq, ← hgu₂, StateMapping.inv_apply_apply]
  idempotent s _ := by
    by_cases hle : s.localState 0 ≤ s.localState 1
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hle h)]
      exact ite_eq_left_iff.2 (fun h ↦ absurd hle h)
    · have hle' : s.localState 1 ≤ s.localState 0 := by omega
      have hite : (if s.localState 0 ≤ s.localState 1 then s
          else cxMk (s.localState 1) (s.localState 0)) =
          cxMk (s.localState 1) (s.localState 0) :=
        ite_eq_right_iff.2 (fun h ↦ absurd h hle)
      rw [hite]
      exact ite_eq_left_iff.2 (fun h ↦ absurd hle' (by simpa [cxMk_zero, cxMk_one] using h))

private theorem cxPartRepMap_apply (s : CxState) :
    cxPartRepMap s =
      if s.localState 0 ≤ s.localState 1 then s
      else cxMk (s.localState 1) (s.localState 0) :=
  rfl

private theorem cxPartRepMap_cxMk {a b : Fin 2} (h : a ≤ b) :
    cxPartRepMap (cxMk a b) = cxMk a b := by
  rw [cxPartRepMap_apply]
  simp only [cxMk_zero, cxMk_one]
  exact ite_eq_left_iff.2 (fun h' ↦ absurd h h')

private theorem cxPartRepMap_cxMk_gt {a b : Fin 2} (h : b < a) :
    cxPartRepMap (cxMk a b) = cxMk b a := by
  rw [cxPartRepMap_apply]
  simp only [cxMk_zero, cxMk_one]
  exact ite_eq_right_iff.2 (fun h' ↦ absurd h (not_lt_of_ge h'))

private def cxPartN' :
    Substructure (cxPartM.quotient (permSubgroup cxPart_isPermSymmetry) cxPartRepMap) where
  states := {cxMk 0 0, cxMk 0 1, cxMk 1 1}
  states_subset := by
    rintro q (rfl | rfl | rfl) <;> rw [KripkeStructure.quotient_states]
    · exact ⟨cxMk 0 0, trivial, cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)⟩
    · exact ⟨cxMk 0 1, trivial, cxPartRepMap_cxMk (a := 0) (b := 1) (by decide)⟩
    · exact ⟨cxMk 1 1, trivial, cxPartRepMap_cxMk (a := 1) (b := 1) (by decide)⟩
  edges := { p |
    (p.1 = cxMk 0 0 ∧ p.2 = cxMk 0 1) ∨
    (p.1 = cxMk 0 1 ∧ p.2 = cxMk 1 1) ∨
    (p.1 = cxMk 1 1 ∧ p.2 = cxMk 0 1) ∨
    (p.1 = cxMk 0 1 ∧ p.2 = cxMk 0 0) }
  rel_subset := by
    rintro s t h
    rw [KripkeStructure.quotient_rel_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨cxMk 0 0, cxMk 0 1, ⟨1, cxMk_single1 0 0 1⟩,
        cxPartRepMap_cxMk (a := 0) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 1) (by decide)⟩
    · refine ⟨cxMk 0 1, cxMk 1 1, ⟨0, cxMk_single0 0 1 1⟩,
        cxPartRepMap_cxMk (a := 0) (b := 1) (by decide),
        cxPartRepMap_cxMk (a := 1) (b := 1) (by decide)⟩
    · refine ⟨cxMk 1 1, cxMk 1 0, ⟨1, cxMk_single1 1 1 0⟩,
        cxPartRepMap_cxMk (a := 1) (b := 1) (by decide),
        cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide)⟩
    · refine ⟨cxMk 1 0, cxMk 0 0, ⟨0, cxMk_single0 1 0 0⟩,
        cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)⟩
  rel_left := by
    rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rel_right := by
    rintro s t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  total := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨cxMk 0 1, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨cxMk 1 1, Or.inr (Or.inr rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨cxMk 0 1, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  nonempty_init _ := by
    refine ⟨cxMk 0 0, ?_, Or.inl rfl⟩
    rw [KripkeStructure.quotient_init]
    exact ⟨cxMk 0 0, rfl, cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)⟩

private theorem cxPartRepMap_mem_N' (s : CxState) :
    cxPartRepMap s ∈ cxPartN'.states := by
  have hmk := cxState_eq_cxMk s
  rcases fin2_cases (s.localState 0) with ha | ha <;>
    rcases fin2_cases (s.localState 1) with hb | hb <;>
    rw [hmk, ha, hb]
  · simp [cxPartRepMap_cxMk (a := 0) (b := 0) (by decide), cxPartN']
  · simp [cxPartRepMap_cxMk (a := 0) (b := 1) (by decide), cxPartN']
  · simp [cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide), cxPartN']
  · simp [cxPartRepMap_cxMk (a := 1) (b := 1) (by decide), cxPartN']

private def cxPartL : Set (CxState × Fin 2 × CxState) :=
  {(cxMk 0 0, 1, cxMk 0 1),
   (cxMk 0 1, 0, cxMk 1 1),
   (cxMk 1 1, 1, cxMk 1 0),
   (cxMk 1 0, 0, cxMk 0 0)}

private theorem cxPartL_valid :
    ValidLiftSelection cxPart_isPermSymmetry cxPartRepMap cxPartN' cxPartL where
  mem_rel s i t h := by
    rcases h with h | h | h | h <;> cases h <;>
      first
      | exact ⟨1, cxMk_single1 0 0 1⟩
      | exact ⟨0, cxMk_single0 0 1 1⟩
      | exact ⟨1, cxMk_single1 1 1 0⟩
      | exact ⟨0, cxMk_single0 1 0 0⟩
  single_step s i t h := by
    rcases h with h | h | h | h <;> cases h <;>
      first
      | exact cxMk_single1 0 0 1
      | exact cxMk_single0 0 1 1
      | exact cxMk_single1 1 1 0
      | exact cxMk_single0 1 0 0
  proj_mem s i t h := by
    rcases h with h | h | h | h <;> cases h
    · rw [cxPartRepMap_cxMk (a := 0) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 1) (by decide)]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [cxPartRepMap_cxMk (a := 0) (b := 1) (by decide),
        cxPartRepMap_cxMk (a := 1) (b := 1) (by decide)]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [cxPartRepMap_cxMk (a := 1) (b := 1) (by decide),
        cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide)]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  surj q₁ q₂ hq := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨cxMk 0 0, 1, cxMk 0 1, Or.inl rfl,
        cxPartRepMap_cxMk (a := 0) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 1) (by decide)⟩
    · exact ⟨cxMk 0 1, 0, cxMk 1 1, Or.inr (Or.inl rfl),
        cxPartRepMap_cxMk (a := 0) (b := 1) (by decide),
        cxPartRepMap_cxMk (a := 1) (b := 1) (by decide)⟩
    · exact ⟨cxMk 1 1, 1, cxMk 1 0, Or.inr (Or.inr (Or.inl rfl)),
        cxPartRepMap_cxMk (a := 1) (b := 1) (by decide),
        cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide)⟩
    · exact ⟨cxMk 1 0, 0, cxMk 0 0, Or.inr (Or.inr (Or.inr rfl)),
        cxPartRepMap_cxMk_gt (a := 1) (b := 0) (by decide),
        cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)⟩

private noncomputable def cxPartProg :
    ConcurrentProgram (Fin 2) (Fin 2) (Fin 2) Empty Unit :=
  extractProgram cxPartLabel (⊥ : Subgroup (Equiv.Perm (Fin 2))) cxPartL

private theorem cxPartProg_step_iff (u v : CxState) :
    cxPartProg.Step cxPartLabel u v ↔
      (u = cxMk 0 0 ∧ v = cxMk 0 1) ∨
      (u = cxMk 0 1 ∧ v = cxMk 1 1) ∨
      (u = cxMk 1 1 ∧ v = cxMk 1 0) ∨
      (u = cxMk 1 0 ∧ v = cxMk 0 0) := by
  rw [ConcurrentProgram.step_iff]
  constructor
  · rintro ⟨j, act, hact, hfire⟩
    rw [cxPartProg, mem_extractProgram_actions_iff] at hact
    rcases hact with ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩
    rw [Subgroup.mem_bot] at hπ
    subst hπ
    rw [Equiv.Perm.one_apply, ProcessAction.mapPerm_one] at hfire
    have hsingle : IsSingleProcessStep i s t := cxPartL_valid.single_step hmem
    rw [extractedAction_fires_iff cxPartLabel_injective hsingle] at hfire
    rcases hfire with ⟨rfl, rfl⟩
    rcases hmem with h | h | h | h <;> cases h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨1, extractedAction cxPartLabel 1 (cxMk 0 0) (cxMk 0 1), ?_, ?_⟩
      · rw [cxPartProg, mem_extractProgram_actions_iff]
        exact ⟨1, Subgroup.one_mem _, cxMk 0 0, 1, cxMk 0 1, Or.inl rfl, rfl,
          (ProcessAction.mapPerm_one _).symm⟩
      · exact (extractedAction_fires_iff cxPartLabel_injective
          (cxMk_single1 0 0 1) _ _).2 ⟨rfl, rfl⟩
    · refine ⟨0, extractedAction cxPartLabel 0 (cxMk 0 1) (cxMk 1 1), ?_, ?_⟩
      · rw [cxPartProg, mem_extractProgram_actions_iff]
        exact ⟨1, Subgroup.one_mem _, cxMk 0 1, 0, cxMk 1 1, Or.inr (Or.inl rfl), rfl,
          (ProcessAction.mapPerm_one _).symm⟩
      · exact (extractedAction_fires_iff cxPartLabel_injective
          (cxMk_single0 0 1 1) _ _).2 ⟨rfl, rfl⟩
    · refine ⟨1, extractedAction cxPartLabel 1 (cxMk 1 1) (cxMk 1 0), ?_, ?_⟩
      · rw [cxPartProg, mem_extractProgram_actions_iff]
        exact ⟨1, Subgroup.one_mem _, cxMk 1 1, 1, cxMk 1 0, Or.inr (Or.inr (Or.inl rfl)),
          rfl, (ProcessAction.mapPerm_one _).symm⟩
      · exact (extractedAction_fires_iff cxPartLabel_injective
          (cxMk_single1 1 1 0) _ _).2 ⟨rfl, rfl⟩
    · refine ⟨0, extractedAction cxPartLabel 0 (cxMk 1 0) (cxMk 0 0), ?_, ?_⟩
      · rw [cxPartProg, mem_extractProgram_actions_iff]
        exact ⟨1, Subgroup.one_mem _, cxMk 1 0, 0, cxMk 0 0, Or.inr (Or.inr (Or.inr rfl)),
          rfl, (ProcessAction.mapPerm_one _).symm⟩
      · exact (extractedAction_fires_iff cxPartLabel_injective
          (cxMk_single0 1 0 0) _ _).2 ⟨rfl, rfl⟩

private noncomputable def cxPartM' : KripkeStructure CxState (Fin 2 × Fin 2) where
  states := { s | s ∈ cxPartM.states ∧ cxPartRepMap s ∈ cxPartN'.states }
  finite := cxPartM.finite.subset (fun _ hs ↦ hs.1)
  nonempty := ⟨cxMk 0 0, trivial, cxPartRepMap_mem_N' _⟩
  init := cxPartM.init ∩ { s | s ∈ cxPartM.states ∧ cxPartRepMap s ∈ cxPartN'.states }
  init_subset := Set.inter_subset_right
  init_nonempty := ⟨cxMk 0 0, rfl, trivial, cxPartRepMap_mem_N' _⟩
  edges := { p | cxPartProg.Step cxPartLabel p.1 p.2 }
  rel_left u _ _ := ⟨trivial, cxPartRepMap_mem_N' u⟩
  rel_right _ v _ := ⟨trivial, cxPartRepMap_mem_N' v⟩
  label s := by
    classical
    exact if s ∈ { s | s ∈ cxPartM.states ∧ cxPartRepMap s ∈ cxPartN'.states }
      then cxPartM.label s else ∅
  label_outside s hs := by
    classical
    simp [hs]
  total s _ := by
    have hcases : s = cxMk 0 0 ∨ s = cxMk 0 1 ∨ s = cxMk 1 1 ∨ s = cxMk 1 0 := by
      have hmk := cxState_eq_cxMk s
      rcases fin2_cases (s.localState 0) with ha | ha <;>
        rcases fin2_cases (s.localState 1) with hb | hb
      · exact Or.inl (by rw [hmk, ha, hb])
      · exact Or.inr (Or.inl (by rw [hmk, ha, hb]))
      · exact Or.inr (Or.inr (Or.inr (by rw [hmk, ha, hb])))
      · exact Or.inr (Or.inr (Or.inl (by rw [hmk, ha, hb])))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨cxMk 0 1, ⟨trivial, cxPartRepMap_mem_N' _⟩,
        (cxPartProg_step_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨cxMk 1 1, ⟨trivial, cxPartRepMap_mem_N' _⟩,
        (cxPartProg_step_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨cxMk 1 0, ⟨trivial, cxPartRepMap_mem_N' _⟩,
        (cxPartProg_step_iff _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨cxMk 0 0, ⟨trivial, cxPartRepMap_mem_N' _⟩,
        (cxPartProg_step_iff _ _).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

private def cxPartSpec : CTLFormula (Fin 2 × Fin 2) :=
  .AX (.EX (.and (.atom (0, 0)) (.atom (1, 0))))

/-- **Section 6.2 partial `G`-closure counterexample (`main.tex:1229` vs `main.tex:1231`)**:
stopping the whole-set `G`-closure `P_part = ⋃_{π ∈ S} π(AC)` (`1 ∈ S ⊆ H`) once every local
state of every process acquires an outgoing action can yield an `AllReachable` total global state
transition graph `M_part` for which `thm:correctRepair` (`IsGBisimulationBetween`) and
`lem:correctRepair` (`M_part ⊨ f`) both fail. -/
theorem partialClosure_counterexample :
    ∃ (M : KripkeStructure (GlobalState (Fin 2) (Fin 2) Empty Unit) (Fin 2 × Fin 2))
      (H : Subgroup (Equiv.Perm (Fin 2))) (hH : IsPermSymmetry M H)
      (ϑ : RepMap M (permSubgroup hH))
      (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
      (L : Set (GlobalState (Fin 2) (Fin 2) Empty Unit × Fin 2 ×
        GlobalState (Fin 2) (Fin 2) Empty Unit))
      (locLabel : Fin 2 → Set (Fin 2)) (f : CTLFormula (Fin 2 × Fin 2))
      (S : Set (Equiv.Perm (Fin 2)))
      (P_part : ConcurrentProgram (Fin 2) (Fin 2) (Fin 2) Empty Unit),
      M.label = GlobalState.globalLabel locLabel ∧
      M.AllReachable ∧
      (N'.toKripkeStructure hN').AllReachable ∧
      Function.Injective locLabel ∧
      ValidLiftSelection hH ϑ N' L ∧
      (1 : Equiv.Perm (Fin 2)) ∈ S ∧
      S ⊆ (H : Set (Equiv.Perm (Fin 2))) ∧
      (∀ j act, act ∈ P_part.actions j ↔
        ∃ π ∈ S, ∃ s i t, (s, i, t) ∈ L ∧ π i = j ∧
          act = (extractedAction locLabel i s t).mapPerm π) ∧
      (∀ j q, ∃ act ∈ P_part.actions j, act.src = q) ∧
      IsGInvariant M (permSubgroup hH) f ∧
      (N'.toKripkeStructure hN').Models f ∧
      ∃ M_part : KripkeStructure (GlobalState (Fin 2) (Fin 2) Empty Unit) (Fin 2 × Fin 2),
        M_part.IsSubstructure M ∧
        M_part.states = { s | s ∈ M.states ∧ ϑ s ∈ N'.states } ∧
        M_part.init = M.init ∩ M_part.states ∧
        M_part.rel = P_part.Step locLabel ∧
        M_part.AllReachable ∧
        ¬ IsGBisimulationBetween M (N'.toKripkeStructure hN') M_part (permSubgroup hH)
          (fun s t ↦ s ∈ (N'.toKripkeStructure hN').states ∧ t ∈ M_part.states ∧
            ∃ g ∈ permSubgroup hH, t = g s) ∧
        ¬ M_part.Models f := by
  have hN'ne : cxPartN'.states.Nonempty := ⟨cxMk 0 0, Or.inl rfl⟩
  have hMReach : cxPartM.AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro t _
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxMk 0 0, rfl, (cxPartM.reachableFrom_iff).2 ⟨trivial, ?_⟩⟩
    have h1 : cxPartM.rel (cxMk 0 0) (cxMk (t.localState 0) 0) :=
      ⟨0, cxMk_single0 0 (t.localState 0) 0⟩
    have h2 : cxPartM.rel (cxMk (t.localState 0) 0) t := by
      refine ⟨1, ?_⟩
      rw [cxState_eq_cxMk t]
      exact cxMk_single1 (t.localState 0) 0 (t.localState 1)
    exact (Relation.ReflTransGen.single h1).tail h2
  have hN'Reach : (cxPartN'.toKripkeStructure hN'ne).AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro q hq
    rw [Substructure.toKripkeStructure_states] at hq
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxMk 0 0, ?_, (KripkeStructure.reachableFrom_iff _).2 ⟨?_, ?_⟩⟩
    · rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff]
      refine ⟨?_, Or.inl rfl⟩
      rw [KripkeStructure.quotient_init]
      exact ⟨cxMk 0 0, rfl, cxPartRepMap_cxMk (a := 0) (b := 0) (by decide)⟩
    · rw [Substructure.toKripkeStructure_states]; exact Or.inl rfl
    · rcases hq with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single
          (by rw [Substructure.toKripkeStructure_rel]; exact Or.inl ⟨rfl, rfl⟩)
      · exact (Relation.ReflTransGen.single
          (by rw [Substructure.toKripkeStructure_rel]; exact Or.inl ⟨rfl, rfl⟩)).tail
          (by rw [Substructure.toKripkeStructure_rel]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hM'Sub : cxPartM'.IsSubstructure cxPartM :=
    { states_subset := fun _ hs ↦ hs.1
      init_eq := rfl
      rel_subset := fun u v h ↦ by
        change cxPartProg.Step cxPartLabel u v at h
        rw [cxPartProg_step_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, cxMk_single1 0 0 1⟩
        · exact ⟨0, cxMk_single0 0 1 1⟩
        · exact ⟨1, cxMk_single1 1 1 0⟩
        · exact ⟨0, cxMk_single0 1 0 0⟩
      label_eq := fun s hs ↦ by
        classical
        dsimp only [cxPartM']
        exact ite_eq_left_iff.2 (fun h ↦ absurd hs h) }
  have hM'step01 : cxPartM'.rel (cxMk 0 0) (cxMk 0 1) :=
    (cxPartProg_step_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)
  have hM'step11 : cxPartM'.rel (cxMk 0 1) (cxMk 1 1) :=
    (cxPartProg_step_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hM'step10 : cxPartM'.rel (cxMk 1 1) (cxMk 1 0) :=
    (cxPartProg_step_iff _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hM'Reach : cxPartM'.AllReachable := by
    rw [KripkeStructure.allReachable_iff]
    intro t _
    rw [KripkeStructure.reachable_iff]
    refine ⟨cxMk 0 0, ⟨rfl, trivial, cxPartRepMap_mem_N' _⟩,
      (cxPartM'.reachableFrom_iff).2 ⟨⟨trivial, cxPartRepMap_mem_N' _⟩, ?_⟩⟩
    have hcases : t = cxMk 0 0 ∨ t = cxMk 0 1 ∨ t = cxMk 1 1 ∨ t = cxMk 1 0 := by
      have hmk := cxState_eq_cxMk t
      rcases fin2_cases (t.localState 0) with ha | ha <;>
        rcases fin2_cases (t.localState 1) with hb | hb
      · exact Or.inl (by rw [hmk, ha, hb])
      · exact Or.inr (Or.inl (by rw [hmk, ha, hb]))
      · exact Or.inr (Or.inr (Or.inr (by rw [hmk, ha, hb])))
      · exact Or.inr (Or.inr (Or.inl (by rw [hmk, ha, hb])))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hM'step01
    · exact (Relation.ReflTransGen.single hM'step01).tail hM'step11
    · exact ((Relation.ReflTransGen.single hM'step01).tail hM'step11).tail hM'step10
  refine ⟨cxPartM, ⊤, cxPart_isPermSymmetry, cxPartRepMap, cxPartN', hN'ne,
    cxPartL, cxPartLabel, cxPartSpec, {(1 : Equiv.Perm (Fin 2))}, cxPartProg, rfl, hMReach,
    hN'Reach, cxPartLabel_injective, cxPartL_valid, rfl, Set.subset_univ _, ?_, ?_, ?_, ?_,
    cxPartM', hM'Sub, rfl, rfl, rfl, hM'Reach, ?_, ?_⟩
  · intro j act
    rw [cxPartProg, mem_extractProgram_actions_iff]
    simp only [Subgroup.mem_bot, Set.mem_singleton_iff]
  · intro j q
    fin_cases j <;> fin_cases q
    · refine ⟨extractedAction cxPartLabel 0 (cxMk 0 1) (cxMk 1 1), ?_, by simp [cxMk]⟩
      rw [cxPartProg, mem_extractProgram_actions_iff]
      exact ⟨1, Subgroup.one_mem _, cxMk 0 1, 0, cxMk 1 1, Or.inr (Or.inl rfl), rfl,
        (ProcessAction.mapPerm_one _).symm⟩
    · refine ⟨extractedAction cxPartLabel 0 (cxMk 1 0) (cxMk 0 0), ?_, by simp [cxMk]⟩
      rw [cxPartProg, mem_extractProgram_actions_iff]
      exact ⟨1, Subgroup.one_mem _, cxMk 1 0, 0, cxMk 0 0, Or.inr (Or.inr (Or.inr rfl)), rfl,
        (ProcessAction.mapPerm_one _).symm⟩
    · refine ⟨extractedAction cxPartLabel 1 (cxMk 0 0) (cxMk 0 1), ?_, by simp [cxMk]⟩
      rw [cxPartProg, mem_extractProgram_actions_iff]
      exact ⟨1, Subgroup.one_mem _, cxMk 0 0, 1, cxMk 0 1, Or.inl rfl, rfl,
        (ProcessAction.mapPerm_one _).symm⟩
    · refine ⟨extractedAction cxPartLabel 1 (cxMk 1 1) (cxMk 1 0), ?_, by simp [cxMk]⟩
      rw [cxPartProg, mem_extractProgram_actions_iff]
      exact ⟨1, Subgroup.one_mem _, cxMk 1 1, 1, cxMk 1 0, Or.inr (Or.inr (Or.inl rfl)), rfl,
        (ProcessAction.mapPerm_one _).symm⟩
  · rw [isGInvariant_iff]
    intro P hP s _ g hg
    rcases (mem_permSubgroup_iff cxPart_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
    rw [permStateMapping_apply_of_mem cxPart_isPermSymmetry ⟨π, trivial⟩ trivial]
    rw [cxPartSpec, CTLFormula.maxPropSubformulae_AX, CTLFormula.maxPropSubformulae_EX,
      CTLFormula.maxPropSubformulae_of_isPropositional
        (CTLFormula.isPropositional_and_iff.2
          ⟨CTLFormula.isPropositional_atom _, CTLFormula.isPropositional_atom _⟩),
      List.mem_singleton] at hP
    subst hP
    simp only [KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_atom_iff,
      cxPartM, GlobalState.mem_globalLabel_iff, cxPartLabel, Set.mem_singleton_iff,
      GlobalState.perm_smul_localState]
    by_cases h0 : π⁻¹ 0 = 0
    · have h1 : π⁻¹ 1 = 1 := by
        rcases fin2_cases (π⁻¹ 1) with h1' | h1'
        · exact absurd (π⁻¹.injective (h0.trans h1'.symm)) (by decide)
        · exact h1'
      simp [h0, h1]
    · have h0' : π⁻¹ 0 = 1 := by rcases fin2_cases (π⁻¹ 0) with h | h <;> simp_all
      have h1 : π⁻¹ 1 = 0 := by
        rcases fin2_cases (π⁻¹ 1) with h1' | h1'
        · exact h1'
        · exact absurd (π⁻¹.injective (h0'.trans h1'.symm)) (by decide)
      simp [h0', h1, and_comm]
  · rw [KripkeStructure.models_iff]
    intro q₀ hq₀
    rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff] at hq₀
    have hq₀eq : q₀ = cxMk 0 0 := by
      rcases hq₀ with ⟨hq₀init, _⟩
      rw [KripkeStructure.quotient_init] at hq₀init
      rcases hq₀init with ⟨s, hs, hseq⟩
      have hs' : s = cxMk 0 0 := hs
      subst hs'
      exact hseq.symm.trans (cxPartRepMap_cxMk (a := 0) (b := 0) (by decide))
    subst hq₀eq
    rw [cxPartSpec, KripkeStructure.satisfies_AX_iff]
    intro t ht
    rw [Substructure.toKripkeStructure_rel] at ht
    have ht_eq : t = cxMk 0 1 := by
      rcases ht with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd (cxMk_inj h).2 (by decide)
      · exact absurd (cxMk_inj h).1 (by decide)
      · exact absurd (cxMk_inj h).2 (by decide)
    subst ht_eq
    rw [KripkeStructure.satisfies_EX_iff]
    refine ⟨cxMk 0 0, ?_, ?_⟩
    · rw [Substructure.toKripkeStructure_rel]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rw [KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_atom_iff,
        KripkeStructure.satisfies_atom_iff,
        Substructure.toKripkeStructure_label_of_mem hN'ne (Or.inl rfl),
        cxPartM.quotient_label_of_mem (permSubgroup cxPart_isPermSymmetry) cxPartRepMap
          (cxPartN'.states_subset (Or.inl rfl))]
      simp only [cxPartM, GlobalState.mem_globalLabel_iff, cxPartLabel, Set.mem_singleton_iff,
        cxMk_zero, cxMk_one, and_self]
  · intro hbisim
    have hR : cxMk 0 1 ∈ (cxPartN'.toKripkeStructure hN'ne).states ∧
        cxMk 0 1 ∈ cxPartM'.states ∧
        ∃ g ∈ permSubgroup cxPart_isPermSymmetry, cxMk 0 1 = g (cxMk 0 1) := by
      rw [Substructure.toKripkeStructure_states]
      exact ⟨Or.inr (Or.inl rfl), ⟨trivial, cxPartRepMap_mem_N' _⟩,
        1, (permSubgroup cxPart_isPermSymmetry).one_mem, rfl⟩
    have hstep10 : (cxPartN'.toKripkeStructure hN'ne).rel (cxMk 0 1) (cxMk 0 0) := by
      rw [Substructure.toKripkeStructure_rel]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    obtain ⟨t', ht'rel, _, _, g, hg, ht'eq⟩ := hbisim.transfer_left hR hstep10
    change cxPartProg.Step cxPartLabel (cxMk 0 1) t' at ht'rel
    rw [cxPartProg_step_iff] at ht'rel
    have ht'_eq : t' = cxMk 1 1 := by
      rcases ht'rel with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd (cxMk_inj h).2 (by decide)
      · rfl
      · exact absurd (cxMk_inj h).1 (by decide)
      · exact absurd (cxMk_inj h).1 (by decide)
    subst ht'_eq
    rcases (mem_permSubgroup_iff cxPart_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
    rw [permStateMapping_apply_of_mem cxPart_isPermSymmetry ⟨π, trivial⟩ trivial] at ht'eq
    have h0 : (1 : Fin 2) = (cxMk 0 0).localState (π⁻¹ 0) :=
      congrArg (fun x ↦ x.localState 0) ht'eq
    rcases fin2_cases (π⁻¹ 0) with hp0 | hp0 <;> rw [hp0] at h0 <;> exact absurd h0 (by decide)
  · rw [KripkeStructure.models_iff]
    intro hmod
    have h00_init : cxMk 0 0 ∈ cxPartM'.init :=
      ⟨rfl, trivial, cxPartRepMap_mem_N' _⟩
    have hAX := hmod (cxMk 0 0) h00_init
    rw [cxPartSpec, KripkeStructure.satisfies_AX_iff] at hAX
    have hEX := hAX (cxMk 0 1) hM'step01
    rw [KripkeStructure.satisfies_EX_iff] at hEX
    rcases hEX with ⟨w, hwrel, hwsat⟩
    change cxPartProg.Step cxPartLabel (cxMk 0 1) w at hwrel
    rw [cxPartProg_step_iff] at hwrel
    have hw_eq : w = cxMk 1 1 := by
      rcases hwrel with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd (cxMk_inj h).2 (by decide)
      · rfl
      · exact absurd (cxMk_inj h).1 (by decide)
      · exact absurd (cxMk_inj h).1 (by decide)
    subst hw_eq
    rw [KripkeStructure.satisfies_and_iff, KripkeStructure.satisfies_atom_iff] at hwsat
    have h11_mem : cxMk 1 1 ∈ { s | s ∈ cxPartM.states ∧ cxPartRepMap s ∈ cxPartN'.states } :=
      ⟨trivial, cxPartRepMap_mem_N' _⟩
    have hlbl11 : cxPartM'.label (cxMk 1 1) = cxPartM.label (cxMk 1 1) := by
      classical
      dsimp only [cxPartM']
      exact ite_eq_left_iff.2 (fun h ↦ absurd h11_mem h)
    rw [hlbl11] at hwsat
    have hbad : (0, (0 : Fin 2)) ∈ cxPartM.label (cxMk 1 1) := hwsat.1
    simp only [cxPartM, GlobalState.mem_globalLabel_iff, cxPartLabel, Set.mem_singleton_iff,
      cxMk_zero] at hbad
    exact absurd hbad (by decide)

end ExtractionCounterexamples

end Papers.arxiv_2204_11376
