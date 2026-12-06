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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2204_11376.ConcurrentProgram

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Mutual Exclusion Case Studies (Section 7)

Formalization of the two mutual exclusion case studies and end-to-end non-vacuity witnesses in
Paul Attie and William Cocke, *Model Repair via Symmetry* (`arXiv:2204.11376`):

1. **Two-Process Mutual Exclusion** (`ex2mutex`, Section `sec:mutex2`): complete end-to-end
   witness instantiating `quotient_models_iff`, `isRepair_lift_iff`, `correctRepair_bisimulation`,
   and `correctRepair_models` for `AG ¬(C₁ ∧ C₂)`.
2. **`N`-Process Mutual Exclusion** (Section `sec:mutex3`): arbitrary `N ≥ 2` hypercube model
   with `2^N` states, full permutation symmetry `S_N`, quotient of exact size `N + 1`, repaired
   quotient, lifted repair, extracted concurrent program, and guard characterization `⋀_{j ≠ i} Nⱼ`.

## Main results

- `Papers.arxiv_2204_11376.Mutex2Example.mutex2_not_models_spec` and
  `Papers.arxiv_2204_11376.Mutex2Example.mutex2_end_to_end_repair`: Section `sec:mutex2`.
- `Papers.arxiv_2204_11376.MutexNExample.mutexN_states_ncard`,
  `Papers.arxiv_2204_11376.MutexNExample.mutexN_quotient_states_ncard`,
  `Papers.arxiv_2204_11376.MutexNExample.mutexN_not_models_spec`, and
  `Papers.arxiv_2204_11376.MutexNExample.mutexN_end_to_end_repair`: Section `sec:mutex3`.
-/

public section

namespace Papers.arxiv_2204_11376

/-! ### 1. Two-Process Mutual Exclusion (`ex2mutex`, Section `sec:mutex2`) -/

/-- Local states `{N, T, C}` of a process in 2-process mutual exclusion (`ex2mutex`). -/
inductive Mutex2Loc : Type
  | N | T | C
  deriving DecidableEq

namespace Mutex2Example

instance instFintypeMutex2Loc : Fintype Mutex2Loc where
  elems := {.N, .T, .C}
  complete x := by cases x <;> simp

/-- Global state space of the 2-process mutual exclusion model. -/
abbrev M2State := GlobalState (Fin 2) Mutex2Loc Empty Unit

/-- Single-process transition step `N → T → C → N` of 2-process mutual exclusion. -/
def locStep : Mutex2Loc → Mutex2Loc → Prop
  | .N, .T | .T, .C | .C, .N => True
  | _, _ => False

/-- Interleaving transition relation of 2-process mutual exclusion. -/
def mutex2Rel (s t : M2State) : Prop :=
  ∃ i : Fin 2, locStep (s.localState i) (t.localState i) ∧ IsSingleProcessStep i s t

/-- Singleton per-process local labeling for 2-process mutual exclusion. -/
def mutex2LocLabel (q : Mutex2Loc) : Set Mutex2Loc := {q}

theorem mutex2LocLabel_injective : Function.Injective mutex2LocLabel :=
  Set.singleton_injective

/-- The 9-state Kripke structure `M` for 2-process mutual exclusion (`ex2mutex`, `sec:mutex2`). -/
def mutex2Kripke : KripkeStructure M2State (Fin 2 × Mutex2Loc) where
  states := Set.univ
  finite := by
    have : Finite M2State := Finite.of_equiv ((Fin 2 → Mutex2Loc) × (Empty → Unit))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun s ↦ (s.localState, s.sharedVal)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Set.toFinite _
  nonempty := ⟨⟨fun _ ↦ .N, fun x ↦ x.elim⟩, trivial⟩
  init := {⟨fun _ ↦ .N, fun x ↦ x.elim⟩}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨⟨fun _ ↦ .N, fun x ↦ x.elim⟩, rfl⟩
  edges := { p | mutex2Rel p.1 p.2 }
  rel_left := fun _ _ _ ↦ trivial
  rel_right := fun _ _ _ ↦ trivial
  label := GlobalState.globalLabel mutex2LocLabel
  label_outside := fun _ h ↦ False.elim (h trivial)
  total := fun s _ ↦ by
    let nextLoc : Mutex2Loc → Mutex2Loc
      | .N => .T | .T => .C | .C => .N
    refine ⟨⟨Function.update s.localState 0 (nextLoc (s.localState 0)), s.sharedVal⟩, trivial,
      0, ?_, (isSingleProcessStep_iff).2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩
    cases s.localState 0 <;> simp [locStep, nextLoc]

/-- The full permutation group `S₂` is a process-permutation symmetry of `mutex2Kripke`. -/
theorem mutex2_isPermSymmetry :
    IsPermSymmetry mutex2Kripke (⊤ : Subgroup (Equiv.Perm (Fin 2))) where
  states_iff _ _ _ := Iff.rfl
  init_iff π _ s := by
    simp only [mutex2Kripke, Set.mem_singleton_iff]
    constructor
    · intro h
      apply GlobalState.ext
      · funext j
        have hj := congrFun (congrArg GlobalState.localState h) (π j)
        simpa [GlobalState.perm_smul_localState] using hj
      · funext x
        exact x.elim
    · rintro rfl
      apply GlobalState.ext
      · funext j
        rfl
      · funext x
        exact x.elim
  rel_iff π _ s t := by
    constructor
    · rintro ⟨i, hstep, hsingle⟩
      refine ⟨π⁻¹ i, ?_, ?_⟩
      · simpa [GlobalState.perm_smul_localState] using hstep
      · have h1 := hsingle.mapPerm π⁻¹
        simpa [inv_smul_smul] using h1
    · rintro ⟨i, hstep, hsingle⟩
      refine ⟨π i, ?_, hsingle.mapPerm π⟩
      have hinv : π⁻¹ (π i) = i := Equiv.symm_apply_apply π i
      simpa [GlobalState.perm_smul_localState, hinv] using hstep

/-- Symmetry subgroup `G ≅ S₂` acting on `mutex2Kripke`. -/
noncomputable abbrev mutex2Group : Subgroup (StateMapping mutex2Kripke) :=
  permSubgroup mutex2_isPermSymmetry

/-- Mutual exclusion specification `AG ¬(C₁ ∧ C₂)` (Section 7.1, L1297). -/
def mutex2Spec : CTLFormula (Fin 2 × Mutex2Loc) :=
  .AG (.neg (.and (.atom (0, .C)) (.atom (1, .C))))

private theorem perm_fin2_cases (π : Equiv.Perm (Fin 2)) :
    (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases hfin2 (π 0) with h0 | h0 <;> rcases hfin2 (π 1) with h1 | h1
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (π.injective (h0.trans h1.symm)))
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (π.injective (h0.trans h1.symm)))

theorem mutex2Spec_isGInvariant : IsGInvariant mutex2Kripke mutex2Group mutex2Spec := by
  rw [isGInvariant_iff]
  intro P hP s _ g hg
  rcases (mem_permSubgroup_iff mutex2_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
  have hgs : permStateMapping mutex2_isPermSymmetry ⟨π, trivial⟩ s = π • s :=
    permStateMapping_apply_of_mem mutex2_isPermSymmetry ⟨π, trivial⟩ trivial
  rw [hgs]
  have hprop :
      (CTLFormula.neg
        (.and (.atom ((0 : Fin 2), Mutex2Loc.C))
          (.atom ((1 : Fin 2), Mutex2Loc.C)))).IsPropositional :=
    CTLFormula.isPropositional_neg_iff.2
      (CTLFormula.isPropositional_and_iff.2
        ⟨CTLFormula.isPropositional_atom _, CTLFormula.isPropositional_atom _⟩)
  rw [mutex2Spec, CTLFormula.maxPropSubformulae_AG,
    CTLFormula.maxPropSubformulae_of_isPropositional hprop] at hP
  simp only [List.mem_append, List.mem_singleton] at hP
  rcases hP with rfl | rfl
  · simp
  · simp only [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
      KripkeStructure.satisfies_atom_iff, mutex2Kripke, GlobalState.mem_globalLabel_iff,
      mutex2LocLabel, Set.mem_singleton_iff, GlobalState.perm_smul_localState]
    rcases perm_fin2_cases π⁻¹ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, and_comm]

/-- Original 2-mutex model violates `AG ¬(C₁ ∧ C₂)` (Section 7.1, L1297). -/
theorem mutex2_not_models_spec : ¬ mutex2Kripke.Models mutex2Spec := by
  rw [KripkeStructure.models_iff]
  intro hmod
  let s0 : M2State := ⟨fun _ ↦ .N, fun x ↦ x.elim⟩
  let s1 : M2State := ⟨fun i ↦ if i = 0 then .T else .N, fun x ↦ x.elim⟩
  let s2 : M2State := ⟨fun _ ↦ .T, fun x ↦ x.elim⟩
  let s3 : M2State := ⟨fun i ↦ if i = 0 then .C else .T, fun x ↦ x.elim⟩
  let s4 : M2State := ⟨fun _ ↦ .C, fun x ↦ x.elim⟩
  have hAG := (mutex2Kripke.satisfies_AG_iff_reachableFrom (s := s0) trivial _).1 (hmod s0 rfl)
  have h01 : mutex2Kripke.rel s0 s1 :=
    ⟨0, trivial, isSingleProcessStep_iff.2 fun j hj ↦ by simp [s0, s1, hj]⟩
  have h12 : mutex2Kripke.rel s1 s2 :=
    ⟨1, trivial, isSingleProcessStep_iff.2 fun j hj ↦ by fin_cases j <;> simp [s1, s2] at hj ⊢⟩
  have h23 : mutex2Kripke.rel s2 s3 :=
    ⟨0, trivial, isSingleProcessStep_iff.2 fun j hj ↦ by simp [s2, s3, hj]⟩
  have h34 : mutex2Kripke.rel s3 s4 :=
    ⟨1, trivial, isSingleProcessStep_iff.2 fun j hj ↦ by fin_cases j <;> simp [s3, s4] at hj ⊢⟩
  have hreach : mutex2Kripke.ReachableFrom s0 s4 :=
    (mutex2Kripke.reachableFrom_iff).2
      ⟨trivial, (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34⟩
  have hbad := hAG s4 hreach
  simp only [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
    KripkeStructure.satisfies_atom_iff, mutex2Kripke, GlobalState.mem_globalLabel_iff,
    mutex2LocLabel, Set.mem_singleton_iff] at hbad
  exact hbad ⟨rfl, rfl⟩

/-- Repaired 2-mutex substructure (removing `(C, C)`, safe mutual exclusion states). -/
noncomputable def mutex2SafeSub : GClosedSubstructure mutex2Kripke mutex2Group :=
  GClosedSubstructure.mkOfIsGClosed
    { states := { s | ¬ (s.localState 0 = .C ∧ s.localState 1 = .C) }
      states_subset := Set.subset_univ _
      edges := { p | mutex2Rel p.1 p.2 ∧
        ¬ (p.1.localState 0 = .C ∧ p.1.localState 1 = .C) ∧
        ¬ (p.2.localState 0 = .C ∧ p.2.localState 1 = .C) }
      rel_subset := fun _ _ h ↦ h.1
      rel_left := fun _ _ h ↦ h.2.1
      rel_right := fun _ _ h ↦ h.2.2
      total := fun s hs ↦ by
        have hs' : ¬ (s.localState 0 = .C ∧ s.localState 1 = .C) := hs
        cases h0 : s.localState 0 with
        | C =>
            refine ⟨⟨Function.update s.localState 0 .N, s.sharedVal⟩,
              (fun ⟨hc0, _⟩ ↦ by simp at hc0),
              ⟨0, by simp [h0, locStep],
                isSingleProcessStep_iff.2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩,
              (fun ⟨_, h1⟩ ↦ hs' ⟨h0, h1⟩),
              (fun ⟨hc0, _⟩ ↦ by simp at hc0)⟩
        | T =>
            cases h1 : s.localState 1 with
            | C =>
                refine ⟨⟨Function.update s.localState 1 .N, s.sharedVal⟩,
                  (fun ⟨_, hc1⟩ ↦ by simp at hc1),
                  ⟨1, by simp [h1, locStep],
                    isSingleProcessStep_iff.2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩,
                  (fun ⟨hc0, _⟩ ↦ by simp [h0] at hc0),
                  (fun ⟨_, hc1⟩ ↦ by simp at hc1)⟩
            | N | T =>
                refine ⟨⟨Function.update s.localState 0 .C, s.sharedVal⟩,
                  (fun ⟨_, hc1⟩ ↦ by simp [h1] at hc1),
                  ⟨0, by simp [h0, locStep],
                    isSingleProcessStep_iff.2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩,
                  (fun ⟨hc0, _⟩ ↦ by simp [h0] at hc0),
                  (fun ⟨_, hc1⟩ ↦ by simp [h1] at hc1)⟩
        | N =>
            refine ⟨⟨Function.update s.localState 0 .T, s.sharedVal⟩,
              (fun ⟨hc0, _⟩ ↦ by simp at hc0),
              ⟨0, by simp [h0, locStep],
                isSingleProcessStep_iff.2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩,
              (fun ⟨hc0, _⟩ ↦ by simp [h0] at hc0),
              (fun ⟨hc0, _⟩ ↦ by simp at hc0)⟩
      nonempty_init := fun _ ↦ ⟨⟨fun _ ↦ .N, fun x ↦ x.elim⟩, rfl, fun ⟨h, _⟩ ↦ by cases h⟩ }
    { states_closed := fun g hg s hs ↦ by
        rcases (mem_permSubgroup_iff mutex2_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
        rw [permStateMapping_apply_of_mem mutex2_isPermSymmetry ⟨π, trivial⟩ trivial]
        intro ⟨h0, h1⟩
        rcases perm_fin2_cases π⁻¹ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hs ⟨by simpa [ha] using h0, by simpa [hb] using h1⟩
        · exact hs ⟨by simpa [hb] using h1, by simpa [ha] using h0⟩
      rel_closed := fun g hg s t ⟨hrel, hs, ht⟩ ↦ by
        rcases (mem_permSubgroup_iff mutex2_isPermSymmetry g).1 hg with ⟨⟨π, _⟩, rfl⟩
        rw [permStateMapping_apply_of_mem mutex2_isPermSymmetry ⟨π, trivial⟩ trivial,
          permStateMapping_apply_of_mem mutex2_isPermSymmetry ⟨π, trivial⟩ trivial]
        have hpres : ∀ u : M2State, ¬ (u.localState 0 = .C ∧ u.localState 1 = .C) →
            ¬ ((π • u).localState 0 = .C ∧ (π • u).localState 1 = .C) := by
          intro u hu ⟨h0, h1⟩
          rcases perm_fin2_cases π⁻¹ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hu ⟨by simpa [ha] using h0, by simpa [hb] using h1⟩
          · exact hu ⟨by simpa [hb] using h1, by simpa [ha] using h0⟩
        exact ⟨(mutex2_isPermSymmetry.rel_iff π trivial s t).2 hrel, hpres s hs, hpres t ht⟩ }

private theorem mutex2SafeSub_states :
    mutex2SafeSub.1.states = { s | ¬ (s.localState 0 = .C ∧ s.localState 1 = .C) } := by
  rw [mutex2SafeSub, GClosedSubstructure.mkOfIsGClosed_val]

/-- End-to-end 2-mutex repair & program extraction witness (Section 7.1, `sec:mutex2`):
for any representative map `ϑ`, the quotient fails `mutex2Spec`, the repaired quotient
`Q = mutex2SafeSub / (G, ϑ)` satisfies `mutex2Spec`, its `G`-maximal lift satisfies `mutex2Spec`,
and the extracted concurrent program `P'` satisfies `mutex2Spec`. -/
theorem mutex2_end_to_end_repair (ϑ : RepMap mutex2Kripke mutex2Group) :
    ¬ (mutex2Kripke.quotient mutex2Group ϑ).Models mutex2Spec ∧
      IsRepair (mutex2Kripke.quotient mutex2Group ϑ) mutex2Spec
        (quotientMap mutex2Group ϑ mutex2SafeSub) ∧
      IsRepair mutex2Kripke mutex2Spec
        (liftSubstructure mutex2Group ϑ (quotientMap mutex2Group ϑ mutex2SafeSub)).1 ∧
      ∃ hQ : (quotientMap mutex2Group ϑ mutex2SafeSub).states.Nonempty,
        (extractedKripke mutex2LocLabel_injective mutex2_isPermSymmetry ϑ
          (quotientMap mutex2Group ϑ mutex2SafeSub) hQ
          (allLifts_valid mutex2_isPermSymmetry ϑ _
            (fun _ _ hrel ↦ by rcases hrel with ⟨i, _, hi⟩; exact ⟨i, hi⟩))).Models
          mutex2Spec := by
  have hQnot : ¬ (mutex2Kripke.quotient mutex2Group ϑ).Models mutex2Spec := by
    rw [← quotient_models_iff mutex2Spec_isGInvariant]
    exact mutex2_not_models_spec
  have hSafeNe : mutex2SafeSub.1.states.Nonempty := by
    rw [mutex2SafeSub_states]
    exact ⟨⟨fun _ ↦ .N, fun x ↦ x.elim⟩, fun ⟨h, _⟩ ↦ by cases h⟩
  have hSafeRepair : IsRepair mutex2Kripke mutex2Spec mutex2SafeSub.1 := by
    rw [isRepair_iff]
    refine ⟨hSafeNe, ?_⟩
    rw [KripkeStructure.models_iff]
    intro s₀ _
    rw [mutex2Spec, KripkeStructure.satisfies_AG_iff]
    intro π hπ _ k
    have hmem : π k ∈ mutex2SafeSub.1.states := by
      simpa [Substructure.toKripkeStructure_states] using hπ.mem_states k
    rw [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
      KripkeStructure.satisfies_atom_iff, KripkeStructure.satisfies_atom_iff,
      mutex2SafeSub.1.toKripkeStructure_label_of_mem hSafeNe hmem]
    simp only [mutex2Kripke, GlobalState.mem_globalLabel_iff, mutex2LocLabel,
      Set.mem_singleton_iff]
    rw [mutex2SafeSub_states] at hmem
    intro ⟨hc0, hc1⟩
    exact hmem ⟨hc0.symm, hc1.symm⟩
  have hQRepair : IsRepair (mutex2Kripke.quotient mutex2Group ϑ) mutex2Spec
      (quotientMap mutex2Group ϑ mutex2SafeSub) :=
    (isRepair_quotient_iff mutex2Group ϑ mutex2Spec_isGInvariant mutex2SafeSub).1 hSafeRepair
  have hLiftRepair : IsRepair mutex2Kripke mutex2Spec
      (liftSubstructure mutex2Group ϑ (quotientMap mutex2Group ϑ mutex2SafeSub)).1 :=
    (isRepair_lift_iff mutex2Group ϑ mutex2Spec_isGInvariant _).1 hQRepair
  rw [isRepair_iff] at hQRepair
  rcases hQRepair with ⟨hQne, hQmod⟩
  refine ⟨hQnot, isRepair_iff.2 ⟨hQne, hQmod⟩, hLiftRepair, hQne, ?_⟩
  exact correctRepair_models mutex2LocLabel_injective mutex2_isPermSymmetry ϑ
    (quotientMap mutex2Group ϑ mutex2SafeSub) hQne
    (allLifts_valid mutex2_isPermSymmetry ϑ _
      (fun _ _ hrel ↦ by rcases hrel with ⟨i, _, hi⟩; exact ⟨i, hi⟩))
    mutex2Spec_isGInvariant hQmod

end Mutex2Example

/-! ### 2. `N`-Process Mutual Exclusion (Section `sec:mutex3`, L1324–1378) -/

/-- Two-state local space `{N, C}` for `N`-process mutual exclusion (Section `sec:mutex3`). -/
inductive MutexNLoc : Type
  | N | C
  deriving DecidableEq

namespace MutexNExample

instance instFintypeMutexNLoc : Fintype MutexNLoc where
  elems := {.N, .C}
  complete x := by cases x <;> simp

/-- Global state space of the `N`-process mutual exclusion model. -/
abbrev MNState (N : ℕ) := GlobalState (Fin N) MutexNLoc Empty Unit

/-- Number of processes currently in the critical section `C`. -/
def critCount {N : ℕ} (s : MNState N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ s.localState i = .C).card

theorem critCount_le {N : ℕ} (s : MNState N) : critCount s ≤ N := by
  simpa [critCount] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin N ↦ s.localState i = .C)

theorem critCount_smul {N : ℕ} (π : Equiv.Perm (Fin N)) (s : MNState N) :
    critCount (π • s) = critCount s := by
  unfold critCount
  refine Finset.card_bij (fun i _ ↦ π⁻¹ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      GlobalState.perm_smul_localState] at hi ⊢
    exact hi
  · intro _ _ _ _ h
    exact π⁻¹.injective h
  · intro j hj
    refine ⟨π j, ?_, Equiv.symm_apply_apply π j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      GlobalState.perm_smul_localState] at hj ⊢
    change s.localState (π.symm (π j)) = .C
    rw [π.symm_apply_apply]
    exact hj

/-- Canonical orbit representative with exactly `k` processes (indices `< k`) in `C`. -/
def canonState (N k : ℕ) : MNState N where
  localState i := if i.val < k then .C else .N
  sharedVal x := x.elim

theorem critCount_canonState {N k : ℕ} (hk : k ≤ N) : critCount (canonState N k) = k := by
  unfold critCount
  have hset : (Finset.univ.filter fun i : Fin N ↦ (canonState N k).localState i = .C) =
      Finset.univ.filter fun i : Fin N ↦ i.val < k := by
    ext i
    simp [canonState]
  rw [hset]
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.2 hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

/-- Two `N`-process states lie in the same `S_N`-orbit iff they have the same number of
processes in `C`. -/
theorem exists_perm_smul_eq_iff {N : ℕ} (s t : MNState N) :
    (∃ π : Equiv.Perm (Fin N), π • s = t) ↔ critCount s = critCount t := by
  constructor
  · rintro ⟨π, rfl⟩
    exact (critCount_smul π s).symm
  · intro hcard
    let A := Finset.univ.filter fun i : Fin N ↦ s.localState i = .C
    let B := Finset.univ.filter fun i : Fin N ↦ t.localState i = .C
    have hAB : A.card = B.card := hcard
    have hAcBc : Aᶜ.card = Bᶜ.card := by
      simp [Finset.card_compl, hAB]
    have hcardC : Fintype.card { i : Fin N // i ∈ A } = Fintype.card { i : Fin N // i ∈ B } := by
      rw [Fintype.card_coe, Fintype.card_coe, hAB]
    have hcardN : Fintype.card { i : Fin N // i ∈ Aᶜ } = Fintype.card { i : Fin N // i ∈ Bᶜ } := by
      rw [Fintype.card_coe, Fintype.card_coe, hAcBc]
    let eC : { i : Fin N // i ∈ A } ≃ { i : Fin N // i ∈ B } := Fintype.equivOfCardEq hcardC
    let eN : { i : Fin N // i ∈ Aᶜ } ≃ { i : Fin N // i ∈ Bᶜ } := Fintype.equivOfCardEq hcardN
    let eSumA : Fin N ≃ { i : Fin N // i ∈ A } ⊕ { i : Fin N // i ∈ Aᶜ } :=
      (Equiv.sumCompl (· ∈ A)).symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight fun i ↦ by simp))
    let eSumB : Fin N ≃ { i : Fin N // i ∈ B } ⊕ { i : Fin N // i ∈ Bᶜ } :=
      (Equiv.sumCompl (· ∈ B)).symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight fun i ↦ by simp))
    have heSumA_inl : ∀ (x : Fin N) (hx : x ∈ A), eSumA x = Sum.inl ⟨x, hx⟩ := fun x hx ↦ by
      change (Equiv.sumCongr (Equiv.refl _) _) ((Equiv.sumCompl (· ∈ A)).symm x) = _
      rw [Equiv.sumCompl_symm_apply_of_pos hx]
      rfl
    have heSumB_inl : ∀ (x : Fin N) (hx : x ∈ B), eSumB x = Sum.inl ⟨x, hx⟩ := fun x hx ↦ by
      change (Equiv.sumCongr (Equiv.refl _) _) ((Equiv.sumCompl (· ∈ B)).symm x) = _
      rw [Equiv.sumCompl_symm_apply_of_pos hx]
      rfl
    let π : Equiv.Perm (Fin N) := (eSumA.trans (Equiv.sumCongr eC eN)).trans eSumB.symm
    refine ⟨π, ?_⟩
    apply GlobalState.ext
    · funext j
      rw [GlobalState.perm_smul_localState]
      have hmem : π⁻¹ j ∈ A ↔ j ∈ B := by
        constructor
        · intro h
          have h1 : π (π⁻¹ j) = eSumB.symm (Sum.inl (eC ⟨π⁻¹ j, h⟩)) := by
            change eSumB.symm ((Equiv.sumCongr eC eN) (eSumA (π⁻¹ j))) = _
            rw [heSumA_inl (π⁻¹ j) h]
            rfl
          have h2 : eSumB.symm (Sum.inl (eC ⟨π⁻¹ j, h⟩)) = (eC ⟨π⁻¹ j, h⟩).1 := by
            rw [Equiv.symm_apply_eq]
            exact (heSumB_inl _ (eC ⟨π⁻¹ j, h⟩).2).symm
          have hj : j = (eC ⟨π⁻¹ j, h⟩).1 := (π.apply_symm_apply j).symm.trans (h1.trans h2)
          rw [hj]
          exact (eC ⟨π⁻¹ j, h⟩).2
        · intro h
          have h1 : π⁻¹ j = eSumA.symm (Sum.inl (eC.symm ⟨j, h⟩)) := by
            change eSumA.symm ((Equiv.sumCongr eC eN).symm (eSumB j)) = _
            rw [heSumB_inl j h]
            rfl
          have h2 : eSumA.symm (Sum.inl (eC.symm ⟨j, h⟩)) = (eC.symm ⟨j, h⟩).1 := by
            rw [Equiv.symm_apply_eq]
            exact (heSumA_inl _ (eC.symm ⟨j, h⟩).2).symm
          rw [h1, h2]
          exact (eC.symm ⟨j, h⟩).2
      cases hs : s.localState (π⁻¹ j) <;> cases ht : t.localState j
      · rfl
      · have hB : j ∈ B := by simp [B, ht]
        have hA : π⁻¹ j ∈ A := hmem.2 hB
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [hs] at hA
        cases hA
      · have hA : π⁻¹ j ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs
        have hB : j ∈ B := hmem.1 hA
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hB
        rw [ht] at hB
        cases hB
      · rfl
    · funext x
      exact x.elim

/-- Singleton per-process local labeling for `N`-process mutual exclusion. -/
def mutexNLocLabel (q : MutexNLoc) : Set MutexNLoc := {q}

theorem mutexNLocLabel_injective : Function.Injective mutexNLocLabel :=
  Set.singleton_injective

/-- Hypercube transitions of `N`-process mutual exclusion: one process flips `N ↔ C`. -/
def mutexNRel {N : ℕ} (s t : MNState N) : Prop :=
  ∃ i : Fin N, s.localState i ≠ t.localState i ∧ IsSingleProcessStep i s t

/-- The `2^N`-state hypercube Kripke structure for `N`-process mutual exclusion (Section 7.2). -/
def mutexNKripke (N : ℕ) (hN : 1 ≤ N) : KripkeStructure (MNState N) (Fin N × MutexNLoc) where
  states := Set.univ
  finite := by
    have : Finite (MNState N) := Finite.of_equiv ((Fin N → MutexNLoc) × (Empty → Unit))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun s ↦ (s.localState, s.sharedVal)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Set.toFinite _
  nonempty := ⟨canonState N 0, trivial⟩
  init := {canonState N 0}
  init_subset := Set.subset_univ _
  init_nonempty := ⟨canonState N 0, rfl⟩
  edges := { p | mutexNRel p.1 p.2 }
  rel_left := fun _ _ _ ↦ trivial
  rel_right := fun _ _ _ ↦ trivial
  label := GlobalState.globalLabel mutexNLocLabel
  label_outside := fun _ h ↦ False.elim (h trivial)
  total := fun s _ ↦ by
    let i0 : Fin N := ⟨0, hN⟩
    let flip : MutexNLoc → MutexNLoc
      | .N => .C | .C => .N
    refine ⟨⟨Function.update s.localState i0 (flip (s.localState i0)), s.sharedVal⟩, trivial,
      i0, ?_, isSingleProcessStep_iff.2 fun j hj ↦ by simp [Function.update_of_ne hj]⟩
    cases s.localState i0 <;> simp [flip]

/-- Section 7.2 (L1333): the original `N`-process hypercube has `2^N` states. -/
theorem mutexN_states_ncard (N : ℕ) (hN : 1 ≤ N) :
    (mutexNKripke N hN).states.ncard = 2 ^ N := by
  have e : MNState N ≃ (Fin N → MutexNLoc) :=
    { toFun := fun s ↦ s.localState
      invFun := fun f ↦ ⟨f, fun x ↦ x.elim⟩
      left_inv := fun s ↦ by
        apply GlobalState.ext
        · rfl
        · funext x
          exact x.elim
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card (MNState N) = 2 ^ N := by
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    have h2 : Fintype.card MutexNLoc = 2 := rfl
    rw [h2]
  change (Set.univ : Set (MNState N)).ncard = 2 ^ N
  rw [Set.ncard_univ, hcard]

/-- The full symmetric group `S_N` acts as process-permutation symmetries of `mutexNKripke`. -/
theorem mutexN_isPermSymmetry (N : ℕ) (hN : 1 ≤ N) :
    IsPermSymmetry (mutexNKripke N hN) (⊤ : Subgroup (Equiv.Perm (Fin N))) where
  states_iff _ _ _ := Iff.rfl
  init_iff π _ s := by
    simp only [mutexNKripke, Set.mem_singleton_iff]
    constructor
    · intro h
      apply GlobalState.ext
      · funext j
        have hj := congrFun (congrArg GlobalState.localState h) (π j)
        simpa [GlobalState.perm_smul_localState, canonState] using hj
      · funext x
        exact x.elim
    · rintro rfl
      apply GlobalState.ext
      · funext j
        simp [canonState]
      · funext x
        exact x.elim
  rel_iff π _ s t := by
    constructor
    · rintro ⟨i, hne, hsingle⟩
      refine ⟨π⁻¹ i, ?_, ?_⟩
      · simpa [GlobalState.perm_smul_localState] using hne
      · simpa [inv_smul_smul] using hsingle.mapPerm π⁻¹
    · rintro ⟨i, hne, hsingle⟩
      refine ⟨π i, ?_, hsingle.mapPerm π⟩
      have hinv : π⁻¹ (π i) = i := Equiv.symm_apply_apply π i
      simpa [GlobalState.perm_smul_localState, hinv] using hne

/-- Symmetry subgroup `G ≅ S_N` acting on `mutexNKripke N hN`. -/
noncomputable abbrev mutexNGroup (N : ℕ) (hN : 1 ≤ N) :
    Subgroup (StateMapping (mutexNKripke N hN)) :=
  permSubgroup (mutexN_isPermSymmetry N hN)

/-- Representative map for `N`-process mutual exclusion sending `s` to
`canonState N (critCount s)`. -/
def mutexNRepMap (N : ℕ) (hN : 1 ≤ N) : RepMap (mutexNKripke N hN) (mutexNGroup N hN) where
  toFun s := canonState N (critCount s)
  map_mem _ _ := trivial
  respects_orbits := by
    rintro s s' _ _ ⟨g, hg, rfl⟩
    rcases (mem_permSubgroup_iff (mutexN_isPermSymmetry N hN) g).1 hg with ⟨⟨π, _⟩, rfl⟩
    rw [permStateMapping_apply_of_mem (mutexN_isPermSymmetry N hN) ⟨π, trivial⟩ trivial,
      critCount_smul]
  separates_orbits := by
    intro s s' _ _ hno heq
    have hcard : critCount s = critCount s' := by
      have h1 := congrArg critCount heq
      rw [critCount_canonState (critCount_le s), critCount_canonState (critCount_le s')] at h1
      exact h1
    obtain ⟨π, hπ⟩ := (exists_perm_smul_eq_iff s s').2 hcard
    apply hno
    refine ⟨permStateMapping (mutexN_isPermSymmetry N hN) ⟨π, trivial⟩,
      permStateMapping_mem_permSubgroup _ _, ?_⟩
    rw [permStateMapping_apply_of_mem (mutexN_isPermSymmetry N hN) ⟨π, trivial⟩ trivial]
    exact hπ
  idempotent s _ := by
    simp only [critCount_canonState (critCount_le s)]

/-- Section 7.2 (L1333): the quotient of the `2^N`-state hypercube by `S_N` has exactly
`N + 1` states (`canonState N k` for `0 ≤ k ≤ N`). -/
theorem mutexN_quotient_states_ncard (N : ℕ) (hN : 1 ≤ N) :
    ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN)).states.ncard =
      N + 1 := by
  have himg :
      ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN)).states =
        (fun k : Fin (N + 1) ↦ canonState N k.val) '' Set.univ := by
    rw [KripkeStructure.quotient_states]
    ext q
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨s, _, rfl⟩
      exact ⟨⟨critCount s, Nat.lt_succ_of_le (critCount_le s)⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨canonState N k.val, trivial, ?_⟩
      change canonState N (critCount (canonState N k.val)) = canonState N k.val
      rw [critCount_canonState (Nat.le_of_lt_succ k.isLt)]
  have hinj : Function.Injective (fun k : Fin (N + 1) ↦ canonState N k.val) := by
    intro k₁ k₂ heq
    have h1 := congrArg critCount heq
    rw [critCount_canonState (Nat.le_of_lt_succ k₁.isLt),
      critCount_canonState (Nat.le_of_lt_succ k₂.isLt)] at h1
    exact Fin.ext h1
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Finite conjunction of CTL formulae. -/
def ctlConjList {AP : Type*} : List (CTLFormula AP) → CTLFormula AP
  | [] => .tt
  | φ :: φs => .and φ (ctlConjList φs)

private theorem ctlConjList_isPropositional {AP : Type*} {φs : List (CTLFormula AP)}
    (h : ∀ φ ∈ φs, φ.IsPropositional) : (ctlConjList φs).IsPropositional := by
  induction φs with
  | nil => exact CTLFormula.isPropositional_tt
  | cons φ φs ih =>
      exact CTLFormula.isPropositional_and_iff.2
        ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

private theorem satisfies_ctlConjList_iff {U AP : Type*} (M : KripkeStructure U AP) (s : U)
    (φs : List (CTLFormula AP)) :
    M.Satisfies s (ctlConjList φs) ↔ ∀ φ ∈ φs, M.Satisfies s φ := by
  induction φs with
  | nil => simp [ctlConjList]
  | cons φ φs ih =>
      simp only [ctlConjList, KripkeStructure.satisfies_and_iff, List.mem_cons,
        forall_eq_or_imp, ih]

/-- Mutual exclusion propositional invariant `⋀_{i ≠ j} ¬(Cᵢ ∧ Cⱼ)` over `N` processes. -/
noncomputable def mutexNProp (N : ℕ) : CTLFormula (Fin N × MutexNLoc) :=
  ctlConjList
    ((Finset.univ : Finset (Fin N × Fin N)).toList.filterMap fun p ↦
      if p.1 = p.2 then none else some (.neg (.and (.atom (p.1, .C)) (.atom (p.2, .C)))))

/-- `S_N`-invariant mutual exclusion CTL specification `AG (⋀_{i ≠ j} ¬(Cᵢ ∧ Cⱼ))`
(Section `sec:mutex3`, L1332). -/
noncomputable def mutexNSpec (N : ℕ) : CTLFormula (Fin N × MutexNLoc) :=
  .AG (mutexNProp N)

theorem mutexNProp_isPropositional (N : ℕ) : (mutexNProp N).IsPropositional := by
  refine ctlConjList_isPropositional fun φ hφ ↦ ?_
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨⟨i, j⟩, _, hsome⟩
  by_cases hij : i = j
  · simp [hij] at hsome
  · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    exact CTLFormula.isPropositional_neg_iff.2
      (CTLFormula.isPropositional_and_iff.2
        ⟨CTLFormula.isPropositional_atom _, CTLFormula.isPropositional_atom _⟩)

theorem satisfies_mutexNProp_iff (N : ℕ) (hN : 1 ≤ N) (s : MNState N) :
    (mutexNKripke N hN).Satisfies s (mutexNProp N) ↔ critCount s ≤ 1 := by
  rw [mutexNProp, satisfies_ctlConjList_iff]
  constructor
  · intro h
    rw [critCount, Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    have hmem :
        CTLFormula.neg (.and (.atom (i, MutexNLoc.C)) (.atom (j, MutexNLoc.C))) ∈
          (Finset.univ : Finset (Fin N × Fin N)).toList.filterMap
            (fun p : Fin N × Fin N ↦
              if p.1 = p.2 then none
              else some (CTLFormula.neg
                (.and (.atom (p.1, MutexNLoc.C)) (.atom (p.2, MutexNLoc.C))))) := by
      rw [List.mem_filterMap]
      exact ⟨(i, j), by simp, by simp [hij]⟩
    have hnot := h _ hmem
    simp only [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
      KripkeStructure.satisfies_atom_iff, mutexNKripke, GlobalState.mem_globalLabel_iff,
      mutexNLocLabel, Set.mem_singleton_iff] at hnot
    exact hnot ⟨hi.symm, hj.symm⟩
  · intro hle φ hφ
    rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨i, j⟩, _, hsome⟩
    by_cases hij : i = j
    · simp [hij] at hsome
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      simp only [KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
        KripkeStructure.satisfies_atom_iff, mutexNKripke, GlobalState.mem_globalLabel_iff,
        mutexNLocLabel, Set.mem_singleton_iff]
      intro ⟨hi, hj⟩
      rw [critCount, Finset.card_le_one] at hle
      exact hij (hle i (by simp [hi.symm]) j (by simp [hj.symm]))

theorem mutexNSpec_isGInvariant (N : ℕ) (hN : 1 ≤ N) :
    IsGInvariant (mutexNKripke N hN) (mutexNGroup N hN) (mutexNSpec N) := by
  rw [isGInvariant_iff]
  intro P hP s _ g hg
  rcases (mem_permSubgroup_iff (mutexN_isPermSymmetry N hN) g).1 hg with ⟨⟨π, _⟩, rfl⟩
  rw [permStateMapping_apply_of_mem (mutexN_isPermSymmetry N hN) ⟨π, trivial⟩ trivial]
  rw [mutexNSpec, CTLFormula.maxPropSubformulae_AG,
    CTLFormula.maxPropSubformulae_of_isPropositional (mutexNProp_isPropositional N)] at hP
  simp only [List.mem_append, List.mem_singleton] at hP
  rcases hP with rfl | rfl
  · simp
  · rw [satisfies_mutexNProp_iff, satisfies_mutexNProp_iff, critCount_smul]

/-- For `N ≥ 2`, the naive `N`-process hypercube violates mutual exclusion. -/
theorem mutexN_not_models_spec (N : ℕ) (hN : 2 ≤ N) :
    ¬ (mutexNKripke N (by omega)).Models (mutexNSpec N) := by
  rw [KripkeStructure.models_iff]
  intro hmod
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let s0 := canonState N 0
  let s1 := canonState N 1
  let s2 := canonState N 2
  have hstep1 : (mutexNKripke N (by omega)).rel s0 s1 :=
    ⟨i0, by simp [s0, s1, canonState, i0], isSingleProcessStep_iff.2 fun j hj ↦ by
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [s0, s1, canonState]; omega⟩
  have hstep2 : (mutexNKripke N (by omega)).rel s1 s2 :=
    ⟨i1, by simp [s1, s2, canonState, i1], isSingleProcessStep_iff.2 fun j hj ↦ by
      have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
      have hiff : (j.val ≤ 1) ↔ (j.val = 0) := by omega
      simp [s1, s2, canonState, hiff]⟩
  have hreach : (mutexNKripke N (by omega)).ReachableFrom s0 s2 :=
    ((mutexNKripke N (by omega)).reachableFrom_iff).2
      ⟨trivial, (Relation.ReflTransGen.single hstep1).tail hstep2⟩
  have hAG := ((mutexNKripke N (by omega)).satisfies_AG_iff_reachableFrom (s := s0) trivial _).1
    (hmod s0 rfl)
  have hle := (satisfies_mutexNProp_iff N (by omega) s2).1 (hAG s2 hreach)
  rw [critCount_canonState hN] at hle
  omega

/-- The 2-state repaired quotient `{canonState N 0, canonState N 1}` of `N`-process mutual
exclusion (Section `sec:mutex3`, L1335–1337). -/
def mutexNRepairedQuotient (N : ℕ) (hN : 1 ≤ N) :
    Substructure ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN)) where
  states := {canonState N 0, canonState N 1}
  states_subset := by
    rintro q (rfl | rfl)
    · rw [KripkeStructure.quotient_states]
      refine ⟨canonState N 0, trivial, ?_⟩
      change canonState N (critCount (canonState N 0)) = canonState N 0
      rw [critCount_canonState (Nat.zero_le N)]
    · rw [KripkeStructure.quotient_states]
      refine ⟨canonState N 1, trivial, ?_⟩
      change canonState N (critCount (canonState N 1)) = canonState N 1
      rw [critCount_canonState hN]
  edges := { p | (p.1 = canonState N 0 ∧ p.2 = canonState N 1) ∨
    (p.1 = canonState N 1 ∧ p.2 = canonState N 0) }
  rel_subset := by
    let i0 : Fin N := ⟨0, hN⟩
    rintro q₁ q₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [KripkeStructure.quotient_rel_iff]
      refine ⟨canonState N 0, canonState N 1,
        ⟨i0, by simp [canonState, i0], isSingleProcessStep_iff.2 fun j hj ↦ by
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [canonState]; omega⟩, ?_, ?_⟩
      · change canonState N (critCount (canonState N 0)) = canonState N 0
        rw [critCount_canonState (Nat.zero_le N)]
      · change canonState N (critCount (canonState N 1)) = canonState N 1
        rw [critCount_canonState hN]
    · rw [KripkeStructure.quotient_rel_iff]
      refine ⟨canonState N 1, canonState N 0,
        ⟨i0, by simp [canonState, i0], isSingleProcessStep_iff.2 fun j hj ↦ by
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [canonState]; omega⟩, ?_, ?_⟩
      · change canonState N (critCount (canonState N 1)) = canonState N 1
        rw [critCount_canonState hN]
      · change canonState N (critCount (canonState N 0)) = canonState N 0
        rw [critCount_canonState (Nat.zero_le N)]
  rel_left := by rintro q₁ q₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rel_right := by rintro q₁ q₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  total := by
    rintro q (rfl | rfl)
    · exact ⟨canonState N 1, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨canonState N 0, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
  nonempty_init := fun _ ↦ by
    refine ⟨canonState N 0, ?_, Or.inl rfl⟩
    rw [KripkeStructure.quotient_init]
    refine ⟨canonState N 0, rfl, ?_⟩
    change canonState N (critCount (canonState N 0)) = canonState N 0
    rw [critCount_canonState (Nat.zero_le N)]

theorem mutexNRepairedQuotient_nonempty (N : ℕ) (hN : 1 ≤ N) :
    (mutexNRepairedQuotient N hN).states.Nonempty :=
  ⟨canonState N 0, Or.inl rfl⟩

/-- **Section `sec:mutex3` end-to-end verification**: for any `N ≥ 1`, the 2-state repaired
quotient satisfies `mutexNSpec N`, its `G`-maximal lift satisfies `mutexNSpec N`, the extracted
concurrent program `P'` satisfies `mutexNSpec N`, and an entry transition `s →ᵢ t` from `N` to `C`
occurs in the lifted repair iff every other process is in `N` (`⋀_{j ≠ i} Nⱼ`, L1337). -/
theorem mutexN_end_to_end_repair (N : ℕ) (hN : 1 ≤ N) :
    IsRepair ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN))
        (mutexNSpec N) (mutexNRepairedQuotient N hN) ∧
      IsRepair (mutexNKripke N hN) (mutexNSpec N)
        (liftSubstructure (mutexNGroup N hN) (mutexNRepMap N hN)
          (mutexNRepairedQuotient N hN)).1 ∧
      (extractedKripke mutexNLocLabel_injective (mutexN_isPermSymmetry N hN)
        (mutexNRepMap N hN) (mutexNRepairedQuotient N hN) (mutexNRepairedQuotient_nonempty N hN)
        (allLifts_valid (mutexN_isPermSymmetry N hN) (mutexNRepMap N hN) _
          (fun _ _ hrel ↦ by rcases hrel with ⟨i, _, hi⟩; exact ⟨i, hi⟩))).Models
        (mutexNSpec N) ∧
      ∀ (s t : MNState N) (i : Fin N),
        s.localState i = .N → t.localState i = .C → IsSingleProcessStep i s t →
          ((liftSubstructure (mutexNGroup N hN) (mutexNRepMap N hN)
            (mutexNRepairedQuotient N hN)).1.rel s t ↔
            ∀ j : Fin N, j ≠ i → s.localState j = .N) := by
  have hQne : (mutexNRepairedQuotient N hN).states.Nonempty :=
    mutexNRepairedQuotient_nonempty N hN
  have hQmod : ((mutexNRepairedQuotient N hN).toKripkeStructure hQne).Models (mutexNSpec N) := by
    rw [KripkeStructure.models_iff]
    intro q₀ _
    rw [mutexNSpec, KripkeStructure.satisfies_AG_iff]
    intro π hπ _ k
    have hmem : π k ∈ (mutexNRepairedQuotient N hN).states := by
      simpa [Substructure.toKripkeStructure_states] using hπ.mem_states k
    have hlbl : ((mutexNRepairedQuotient N hN).toKripkeStructure hQne).label (π k) =
        (mutexNKripke N hN).label (π k) := by
      rw [(mutexNRepairedQuotient N hN).toKripkeStructure_label_of_mem hQne hmem,
        (mutexNKripke N hN).quotient_label_of_mem (mutexNGroup N hN) (mutexNRepMap N hN)
          ((mutexNRepairedQuotient N hN).states_subset hmem)]
    rw [KripkeStructure.satisfies_propositional_of_label_eq hlbl (mutexNProp_isPropositional N),
      satisfies_mutexNProp_iff]
    rcases hmem with h0 | h1
    · rw [h0, critCount_canonState (Nat.zero_le N)]
      exact Nat.zero_le 1
    · rw [h1, critCount_canonState hN]
  have hQRep :
      IsRepair ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN))
        (mutexNSpec N) (mutexNRepairedQuotient N hN) :=
    isRepair_iff.2 ⟨hQne, hQmod⟩
  have hLift : IsRepair (mutexNKripke N hN) (mutexNSpec N)
      (liftSubstructure (mutexNGroup N hN) (mutexNRepMap N hN)
        (mutexNRepairedQuotient N hN)).1 :=
    (isRepair_lift_iff (mutexNGroup N hN) (mutexNRepMap N hN) (mutexNSpec_isGInvariant N hN)
      (mutexNRepairedQuotient N hN)).1 hQRep
  have hExt := correctRepair_models mutexNLocLabel_injective (mutexN_isPermSymmetry N hN)
    (mutexNRepMap N hN) (mutexNRepairedQuotient N hN) hQne
    (allLifts_valid (mutexN_isPermSymmetry N hN) (mutexNRepMap N hN) _
      (fun _ _ hrel ↦ by rcases hrel with ⟨i, _, hi⟩; exact ⟨i, hi⟩))
    (mutexNSpec_isGInvariant N hN) hQmod
  refine ⟨hQRep, hLift, hExt, ?_⟩
  intro s t i hsi hti hsingle
  rw [liftSubstructure_rel_iff]
  have hrelM : (mutexNKripke N hN).rel s t := ⟨i, by rw [hsi, hti]; decide, hsingle⟩
  have hcrit_succ : critCount t = critCount s + 1 := by
    unfold critCount
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ t.localState j = .C) =
        insert i (Finset.univ.filter fun j : Fin N ↦ s.localState j = .C) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hsi, hti]
      · simp [hji, isSingleProcessStep_iff.1 hsingle j hji]
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hsi])]
  have h0_iff : critCount s = 0 ↔ ∀ j : Fin N, j ≠ i → s.localState j = .N := by
    rw [critCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j _
      have hne : s.localState j ≠ .C := h (Finset.mem_univ j)
      cases hj : s.localState j with
      | N => rfl
      | C => exact False.elim (hne hj)
    · intro h j _
      by_cases hji : j = i
      · subst hji; simp [hsi]
      · simp [h j hji]
  constructor
  · rintro ⟨_, hq⟩
    have hq' : (canonState N (critCount s) = canonState N 0 ∧
        canonState N (critCount t) = canonState N 1) ∨
        (canonState N (critCount s) = canonState N 1 ∧
        canonState N (critCount t) = canonState N 0) := hq
    rcases hq' with ⟨hs0, _⟩ | ⟨_, ht0⟩
    · have hc0 : critCount s = 0 := by
        have h1 := congrArg critCount hs0
        rw [critCount_canonState (critCount_le s), critCount_canonState (Nat.zero_le N)] at h1
        exact h1
      exact h0_iff.1 hc0
    · have hc0 : critCount t = 0 := by
        have h1 := congrArg critCount ht0
        rw [critCount_canonState (critCount_le t), critCount_canonState (Nat.zero_le N)] at h1
        exact h1
      omega
  · intro hall
    have hc0 : critCount s = 0 := h0_iff.2 hall
    refine ⟨hrelM, Or.inl ⟨?_, ?_⟩⟩
    · change canonState N (critCount s) = canonState N 0
      rw [hc0]
    · change canonState N (critCount t) = canonState N 1
      rw [hcrit_succ, hc0]

/-- The literal mutual exclusion CTL specification `⋀_{i ≠ j} AG ¬(Cᵢ ∧ Cⱼ)` from
Section `sec:mutex3` (L1332). Note that for `N ≥ 3`, its individual maximal propositional
subformulae `¬(Cᵢ ∧ Cⱼ)` are not `S_N`-invariant under Definition 5.17 (`IsGInvariant`),
though it is CTL-equivalent on every Kripke structure to the `S_N`-invariant formula
`mutexNSpec N = AG (⋀_{i ≠ j} ¬(Cᵢ ∧ Cⱼ))`. -/
noncomputable def mutexNSpecLiteral (N : ℕ) : CTLFormula (Fin N × MutexNLoc) :=
  ctlConjList
    ((Finset.univ : Finset (Fin N × Fin N)).toList.filterMap fun p ↦
      if p.1 = p.2 then none
      else some (.AG (.neg (.and (.atom (p.1, .C)) (.atom (p.2, .C))))))

theorem satisfies_mutexNSpecLiteral_iff_mutexNSpec {U : Type*} {N : ℕ}
    (M : KripkeStructure U (Fin N × MutexNLoc)) (s : U) :
    M.Satisfies s (mutexNSpecLiteral N) ↔ M.Satisfies s (mutexNSpec N) := by
  rw [mutexNSpecLiteral, satisfies_ctlConjList_iff, mutexNSpec, KripkeStructure.satisfies_AG_iff]
  constructor
  · intro h π hπ hstart k
    rw [mutexNProp, satisfies_ctlConjList_iff]
    intro φ hφ
    rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨i, j⟩, _, hsome⟩
    by_cases hij : i = j
    · simp [hij] at hsome
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      have hmem : CTLFormula.AG (.neg (.and (.atom (i, MutexNLoc.C)) (.atom (j, MutexNLoc.C)))) ∈
          (Finset.univ : Finset (Fin N × Fin N)).toList.filterMap fun p ↦
            if p.1 = p.2 then none
            else some (.AG (.neg (.and (.atom (p.1, .C)) (.atom (p.2, .C))))) := by
        rw [List.mem_filterMap]
        exact ⟨(i, j), by simp, by simp [hij]⟩
      have hAG := (M.satisfies_AG_iff s _).1 (h _ hmem)
      exact hAG π hπ hstart k
  · intro h φ hφ
    rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨i, j⟩, _, hsome⟩
    by_cases hij : i = j
    · simp [hij] at hsome
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      rw [KripkeStructure.satisfies_AG_iff]
      intro π hπ hstart k
      have hprop := h π hπ hstart k
      rw [mutexNProp, satisfies_ctlConjList_iff] at hprop
      have hmem : CTLFormula.neg (.and (.atom (i, MutexNLoc.C)) (.atom (j, MutexNLoc.C))) ∈
          (Finset.univ : Finset (Fin N × Fin N)).toList.filterMap fun p ↦
            if p.1 = p.2 then none
            else some (.neg (.and (.atom (p.1, .C)) (.atom (p.2, .C)))) := by
        rw [List.mem_filterMap]
        exact ⟨(i, j), by simp, by simp [hij]⟩
      exact hprop _ hmem

theorem models_mutexNSpecLiteral_iff_mutexNSpec {U : Type*} {N : ℕ}
    (M : KripkeStructure U (Fin N × MutexNLoc)) :
    M.Models (mutexNSpecLiteral N) ↔ M.Models (mutexNSpec N) := by
  simp only [M.models_iff, satisfies_mutexNSpecLiteral_iff_mutexNSpec M]

private theorem mem_maxPropSubformulae_ctlConjList {AP : Type*}
    {φs : List (CTLFormula AP)} (hnp : ∀ φ ∈ φs, ¬ φ.IsPropositional)
    {φ : CTLFormula AP} (hφ : φ ∈ φs) {P : CTLFormula AP}
    (hP : P ∈ φ.maxPropSubformulae) : P ∈ (ctlConjList φs).maxPropSubformulae := by
  induction φs with
  | nil => cases hφ
  | cons ψ ψs ih =>
      have hψ : ¬ ψ.IsPropositional := hnp ψ List.mem_cons_self
      have hand : ¬ (CTLFormula.and ψ (ctlConjList ψs)).IsPropositional := by
        rw [CTLFormula.isPropositional_and_iff]
        exact fun ⟨h, _⟩ ↦ hψ h
      rw [ctlConjList, CTLFormula.maxPropSubformulae_and_of_not_isPropositional hand]
      rcases List.mem_cons.1 hφ with rfl | hmem
      · exact List.mem_append_left _ hP
      · exact List.mem_append_right _
          (ih (fun χ hχ ↦ hnp χ (List.mem_cons_of_mem ψ hχ)) hmem)

/-- For `N ≥ 3`, the literal conjunction `⋀_{i ≠ j} AG ¬(Cᵢ ∧ Cⱼ)` (`mutexNSpecLiteral N`)
is **not** `S_N`-invariant under Definition 5.17 (`IsGInvariant`), because permuting indices swaps
individual maximal propositional subformulae `¬(C₀ ∧ C₁)` to `¬(C₀ ∧ C₂)`. -/
theorem not_isGInvariant_mutexNSpecLiteral (N : ℕ) (hN : 3 ≤ N) :
    ¬ IsGInvariant (mutexNKripke N (by omega)) (mutexNGroup N (by omega))
      (mutexNSpecLiteral N) := by
  intro hinv
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let P : CTLFormula (Fin N × MutexNLoc) := .neg (.and (.atom (i0, .C)) (.atom (i1, .C)))
  let φ01 : CTLFormula (Fin N × MutexNLoc) := .AG P
  let φs : List (CTLFormula (Fin N × MutexNLoc)) :=
    (Finset.univ : Finset (Fin N × Fin N)).toList.filterMap fun p ↦
      if p.1 = p.2 then none
      else some (CTLFormula.AG (.neg (.and (.atom (p.1, .C)) (.atom (p.2, .C)))))
  have hnp : ∀ φ ∈ φs, ¬ φ.IsPropositional := by
    intro φ hφ
    rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨i, j⟩, _, hsome⟩
    by_cases hij : i = j
    · simp [hij] at hsome
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      exact CTLFormula.not_isPropositional_AR _ _
  have hφ01 : φ01 ∈ φs := by
    rw [List.mem_filterMap]
    exact ⟨(i0, i1), by simp, by simp [h01, φ01, P]⟩
  have hP_isProp : P.IsPropositional :=
    CTLFormula.isPropositional_neg_iff.2
      (CTLFormula.isPropositional_and_iff.2
        ⟨CTLFormula.isPropositional_atom _, CTLFormula.isPropositional_atom _⟩)
  have hP_max : P ∈ φ01.maxPropSubformulae := by
    rw [show φ01 = .AG P from rfl, CTLFormula.maxPropSubformulae_AG,
      CTLFormula.maxPropSubformulae_of_isPropositional hP_isProp]
    exact List.mem_append_right _ List.mem_cons_self
  have hP_mem : P ∈ (mutexNSpecLiteral N).maxPropSubformulae :=
    mem_maxPropSubformulae_ctlConjList hnp hφ01 hP_max
  let π : Equiv.Perm (Fin N) := Equiv.swap i1 i2
  let g := permStateMapping (mutexN_isPermSymmetry N (by omega)) ⟨π, trivial⟩
  have hiff := isGInvariant_iff.1 hinv P hP_mem (canonState N 2) trivial g
    (permStateMapping_mem_permSubgroup _ _)
  rw [permStateMapping_apply_of_mem (mutexN_isPermSymmetry N (by omega)) ⟨π, trivial⟩ trivial]
    at hiff
  have hnot_s : ¬ (mutexNKripke N (by omega)).Satisfies (canonState N 2) P := by
    simp only [P, KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
      KripkeStructure.satisfies_atom_iff, mutexNKripke, GlobalState.mem_globalLabel_iff,
      mutexNLocLabel, Set.mem_singleton_iff, not_not]
    exact ⟨by simp [canonState, i0], by simp [canonState, i1]⟩
  have hsat_gs : (mutexNKripke N (by omega)).Satisfies (π • canonState N 2) P := by
    simp only [P, KripkeStructure.satisfies_neg_iff, KripkeStructure.satisfies_and_iff,
      KripkeStructure.satisfies_atom_iff, mutexNKripke, GlobalState.mem_globalLabel_iff,
      mutexNLocLabel, Set.mem_singleton_iff, GlobalState.perm_smul_localState]
    intro ⟨_, h1⟩
    have hinv1 : π⁻¹ i1 = i2 := by
      simp [π, Equiv.swap_apply_left]
    rw [hinv1] at h1
    simp [canonState, i2] at h1
  exact hnot_s (hiff.2 hsat_gs)

/-- For `N ≥ 2`, the naive `N`-process hypercube violates the literal mutual exclusion
specification `⋀_{i ≠ j} AG ¬(Cᵢ ∧ Cⱼ)`. -/
theorem mutexN_not_models_specLiteral (N : ℕ) (hN : 2 ≤ N) :
    ¬ (mutexNKripke N (by omega)).Models (mutexNSpecLiteral N) := by
  rw [models_mutexNSpecLiteral_iff_mutexNSpec]
  exact mutexN_not_models_spec N hN

/-- **Section `sec:mutex3` end-to-end verification (`⋀_{i ≠ j} AG ¬(Cᵢ ∧ Cⱼ)`)**:
for any `N ≥ 1`, the repaired quotient, its `G`-maximal lift, and the extracted concurrent program
`P'` all satisfy `mutexNSpecLiteral N` (`main.tex:1332`). -/
theorem mutexN_end_to_end_repair_literal (N : ℕ) (hN : 1 ≤ N) :
    IsRepair ((mutexNKripke N hN).quotient (mutexNGroup N hN) (mutexNRepMap N hN))
        (mutexNSpecLiteral N) (mutexNRepairedQuotient N hN) ∧
      IsRepair (mutexNKripke N hN) (mutexNSpecLiteral N)
        (liftSubstructure (mutexNGroup N hN) (mutexNRepMap N hN)
          (mutexNRepairedQuotient N hN)).1 ∧
      (extractedKripke mutexNLocLabel_injective (mutexN_isPermSymmetry N hN)
        (mutexNRepMap N hN) (mutexNRepairedQuotient N hN) (mutexNRepairedQuotient_nonempty N hN)
        (allLifts_valid (mutexN_isPermSymmetry N hN) (mutexNRepMap N hN) _
          (fun _ _ hrel ↦ by rcases hrel with ⟨i, _, hi⟩; exact ⟨i, hi⟩))).Models
        (mutexNSpecLiteral N) := by
  rcases mutexN_end_to_end_repair N hN with ⟨hQRep, hLRep, hExt, _⟩
  obtain ⟨hQne, hQmod⟩ := isRepair_iff.1 hQRep
  obtain ⟨hLne, hLmod⟩ := isRepair_iff.1 hLRep
  refine ⟨isRepair_iff.2 ⟨hQne, (models_mutexNSpecLiteral_iff_mutexNSpec _).2 hQmod⟩,
    isRepair_iff.2 ⟨hLne, (models_mutexNSpecLiteral_iff_mutexNSpec _).2 hLmod⟩,
    (models_mutexNSpecLiteral_iff_mutexNSpec _).2 hExt⟩

end MutexNExample

end Papers.arxiv_2204_11376
