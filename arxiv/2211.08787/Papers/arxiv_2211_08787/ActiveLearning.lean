module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.ActiveLearningCore
public import Papers.arxiv_2211_08787.ActiveLearningTable
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
public import Papers.arxiv_2211_08787.WeakMinimization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Active Learning Algorithm for WDBAs and Theorem `t2` (`main.tex:767-787`)

Formalizes the main active learning loop and **Theorem `t2`** of Section 5 of Löding & Stachon
(`arXiv:2211.08787`), together with a joint non-vacuity witness:

* `noMarkedSet`, `learningPotential`: exact potential function bounding main-loop iterations by
  $n(n + 2)$.
* `LearningResult`, `learnWDBA`: the active learning algorithm interacting with a `MATTeacher`.
* **Theorem `t2` (`main.tex:774-787`)**: `learnWDBA_spec`, proving termination, $D$-minimality,
  informative $D$-congruence, and explicit polynomial bounds in $(n, |\Sigma|, m)$ on rounds,
  equivalence queries, conflicts, table size, experiment lengths, and membership queries.
* `exists_matTeacher_of_dpa_dontCare` and `learnWDBA_nonvacuous_witness`: existence of genuine
  teachers for every finite Büchi target and DPA don't-care set, instantiated on a concrete 3-state
  WDBA under $D = \Sigma^* 1^\omega$.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u

section MainAlgorithm

variable {Alph : Type u} {U D : ωLanguage Alph}

/-- Set of states in `T.tableDA hC` whose MSCC contains a "no"-marked state. -/
noncomputable def noMarkedSet (T : ObsTable Alph U D) (hC : T.IsClosed) :
    Finset (Fin T.S.length) := by
  classical
  exact Finset.univ.filter fun q =>
    ∃ r : Fin T.S.length, StronglyConnected (T.tableDA hC) q r ∧ T.MarkedNo hC r

/-- Membership characterization for `noMarkedSet`. -/
theorem mem_noMarkedSet_iff {T : ObsTable Alph U D} {hC : T.IsClosed} {q : Fin T.S.length} :
    q ∈ noMarkedSet T hC ↔
      ∃ r : Fin T.S.length, StronglyConnected (T.tableDA hC) q r ∧ T.MarkedNo hC r := by
  classical
  simp [noMarkedSet]

/-- When `T₁ = addSuffixesToE hD T ce hce_notD` stays closed after adding a counterexample `ce`
for `T.hypothesisWDBA hC`, either marking fails on `T₁` or `noMarkedSet` strictly grows
(`main.tex:784`). -/
private theorem counterexample_progress_of_closed [DecidableEq Alph]
    (hD : HasTrivialRightCongruence D) (T : ObsTable Alph U D) (hC : T.IsClosed)
    (ce : UPWord Alph) (hce_notD : ce.toWord ∉ D)
    (hce_diff : ce.toWord ∈ language (T.hypothesisWDBA hC) ↔ ce.toWord ∉ U)
    (hC₁ : (addSuffixesToE hD T ce hce_notD).IsClosed) :
    let T₁ := addSuffixesToE hD T ce hce_notD
    T₁.MarkingFails hC₁ ∨ (noMarkedSet T hC).card < (noMarkedSet T₁ hC₁).card := by
  classical
  intro T₁
  have hS : T₁.S = T.S := addSuffixesToE_S hD T ce hce_notD
  let eS : Fin T.S.length ≃ Fin T₁.S.length := finCongr (congrArg List.length hS.symm)
  have hS_get : ∀ i : Fin T.S.length, T₁.S[(eS i).1]'(eS i).2 = T.S[i.1]'i.2 := by
    intro i; simp [eS, hS]
  have htr : ∀ (i : Fin T.S.length) (a : Alph),
      eS ((T.tableDA hC).tr i a) = (T₁.tableDA hC₁).tr (eS i) a := by
    intro i a
    apply eS.symm.injective
    rw [Equiv.symm_apply_apply]
    apply T.tableDA_tr_eq_of_rowEq hC
    rw [ObsTable.rowEq_iff]
    intro e he
    have hspec := (ObsTable.rowEq_iff.1 (T₁.tableDA_tr_spec hC₁ (eS i) a)) e
      (mem_E_addSuffixesToE_of_mem hD T ce hce_notD he)
    have h1 : T₁.S[(eS i).1]'(eS i).2 = T.S[i.1]'i.2 := hS_get i
    have h2 : T₁.S[((T₁.tableDA hC₁).tr (eS i) a).1]'((T₁.tableDA hC₁).tr (eS i) a).2 =
        T.S[(eS.symm ((T₁.tableDA hC₁).tr (eS i) a)).1]'
          (eS.symm ((T₁.tableDA hC₁).tr (eS i) a)).2 := by
      have := hS_get (eS.symm ((T₁.tableDA hC₁).tr (eS i) a))
      simpa using this
    rwa [h1, h2] at hspec
  let iso : DAIso (T.tableDA hC) (T₁.tableDA hC₁) :=
    { toEquiv := eS
      map_start := by
        rw [T.tableDA_start hC, T₁.tableDA_start hC₁]; exact Fin.ext rfl
      map_tr := htr }
  have hsc_map : ∀ {p q : Fin T.S.length},
      StronglyConnected (T.tableDA hC) p q →
      StronglyConnected (T₁.tableDA hC₁) (eS p) (eS q) := by
    intro p q hpq
    rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff] at hpq ⊢
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hpq
    exact ⟨⟨w₁, by rw [← iso.map_mtr, hw₁]⟩, ⟨w₂, by rw [← iso.map_mtr, hw₂]⟩⟩
  have hinf_map : ∀ (γ : ωSequence Alph) (q : Fin T.S.length),
      q ∈ ((T.tableDA hC).run γ).infOcc → eS q ∈ ((T₁.tableDA hC₁).run γ).infOcc := by
    intro γ q hq
    rw [iso.toHom.infOcc_run_eq γ]
    exact ⟨q, hq, rfl⟩
  have hno_mono : ∀ r : Fin T.S.length, T.MarkedNo hC r → T₁.MarkedNo hC₁ (eS r) := by
    intro r hr
    rw [ObsTable.markedNo_iff] at hr ⊢
    obtain ⟨s, hs, e, he, hnotU, hinf⟩ := hr
    exact ⟨s, hS.symm ▸ hs, e, mem_E_addSuffixesToE_of_mem hD T ce hce_notD he, hnotU,
      hinf_map _ r hinf⟩
  have hsub : (noMarkedSet T hC).map eS.toEmbedding ⊆ noMarkedSet T₁ hC₁ := by
    intro q' hq'
    rw [Finset.mem_map] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    rw [mem_noMarkedSet_iff] at hq ⊢
    obtain ⟨r, hsc, hno⟩ := hq
    exact ⟨eS r, hsc_map hsc, hno_mono r hno⟩
  by_cases hU : ce.toWord ∈ U
  · left
    have hnotacc : ce.toWord ∉ language (T.hypothesisWDBA hC) := fun h => hce_diff.1 h hU
    obtain ⟨q₀, hq₀_inf⟩ := infOcc_nonempty_of_finite ((T.tableDA hC).run ce.toWord)
    have hnotF : q₀ ∉ (T.hypothesisWDBA hC).accept := fun hacc =>
      hnotacc ((buchi_mem_language_iff_infOcc _ _).2 ⟨q₀, by
        rw [T.hypothesisWDBA_toDA hC]; exact hq₀_inf, hacc⟩)
    rw [T.mem_hypothesisWDBA_accept_iff hC q₀] at hnotF
    push Not at hnotF
    obtain ⟨r, hsc, hno_r⟩ := hnotF
    rw [ObsTable.markingFails_iff]
    refine ⟨eS q₀, eS r, hsc_map hsc, ?_, hno_mono r hno_r⟩
    rw [ObsTable.markedYes_iff]
    refine ⟨[], T₁.nil_mem_S, ce, self_mem_E_addSuffixesToE hD T ce hce_notD, ?_, ?_⟩
    · simpa using hU
    · exact hinf_map _ q₀ (by simpa using hq₀_inf)
  · right
    have hacc : ce.toWord ∈ language (T.hypothesisWDBA hC) := hce_diff.2 hU
    obtain ⟨q₁, hq₁_inf, hq₁_acc⟩ := (buchi_mem_language_iff_infOcc _ _).1 hacc
    rw [T.hypothesisWDBA_toDA hC] at hq₁_inf
    rw [T.mem_hypothesisWDBA_accept_iff hC q₁] at hq₁_acc
    have hq₁_notmem : eS q₁ ∉ (noMarkedSet T hC).map eS.toEmbedding := by
      rw [Finset.mem_map]
      rintro ⟨q, hq, heq⟩
      have hqq₁ : q = q₁ := eS.injective heq
      subst hqq₁
      rw [mem_noMarkedSet_iff] at hq
      obtain ⟨r, hsc, hno⟩ := hq
      exact hq₁_acc r hsc hno
    have hq₁_mem : eS q₁ ∈ noMarkedSet T₁ hC₁ := by
      rw [mem_noMarkedSet_iff]
      refine ⟨eS q₁, stronglyConnected_refl _ (eS q₁), ?_⟩
      rw [ObsTable.markedNo_iff]
      refine ⟨[], T₁.nil_mem_S, ce, self_mem_E_addSuffixesToE hD T ce hce_notD, ?_, ?_⟩
      · simpa using hU
      · exact hinf_map _ q₁ (by simpa using hq₁_inf)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨hsub, fun heq => hq₁_notmem (heq ▸ hq₁_mem)⟩)
    simpa [Finset.card_map] using hlt

/-- Potential function bounding the remaining rounds of the active learning loop:
`(n - |S|) * (n + 2) + (if MarkingFails then 0 else (|S| - |noMarkedSet|) + 1)`. -/
noncomputable def learningPotential (n : ℕ) (T : ObsTable Alph U D) (hC : T.IsClosed) : ℕ := by
  classical
  exact (n - T.S.length) * (n + 2) +
    if T.MarkingFails hC then 0 else (T.S.length - (noMarkedSet T hC).card) + 1

private theorem learningPotential_le (n : ℕ) (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hTle : T.S.length ≤ n) :
    learningPotential n T hC ≤ n * (n + 2) := by
  classical
  dsimp only [learningPotential]
  have h1 : 1 ≤ T.S.length := T.length_S_pos
  have h2 : (if T.MarkingFails hC then 0 else (T.S.length - (noMarkedSet T hC).card) + 1) ≤
      n + 1 := by
    split_ifs <;> omega
  have h3 : n - T.S.length ≤ n - 1 := by omega
  have h4 : (n - T.S.length) * (n + 2) ≤ (n - 1) * (n + 2) := Nat.mul_le_mul_right _ h3
  have h5 : (n - 1) * (n + 2) + (n + 1) ≤ n * (n + 2) := by
    have : n = (n - 1) + 1 := by omega
    nlinarith
  omega

/-- Output bundle of the active learning algorithm `learnWDBA` (`main.tex:767-787`), containing the
learned WDBA together with exact execution counters. -/
structure LearningResult (Alph : Type u) where
  /-- Number of states $|S|$ of the learned WDBA. -/
  numStates : ℕ
  /-- The learned weak deterministic Büchi automaton $\mathcal{H}$. -/
  automaton : DA.Buchi (Fin numStates) Alph
  /-- Number of main-loop rounds executed. -/
  rounds : ℕ
  /-- Number of equivalence queries asked. -/
  eqQueries : ℕ
  /-- Number of marking conflicts resolved. -/
  conflicts : ℕ
  /-- Total membership queries spent in conflict resolution. -/
  conflictMQs : ℕ
  /-- Total membership queries spent in closing the observation table. -/
  closeMQs : ℕ
  /-- Maximum representation length $|u| + |v|$ among all counterexamples received. -/
  maxCElen : ℕ
  /-- Final number of columns $|E|$ in the observation table. -/
  finalCols : ℕ
  /-- Maximum representation length $|u| + |v|$ among all columns in $E$. -/
  maxColLen : ℕ

private def maxLenList (E : List (UPWord Alph)) : ℕ :=
  E.foldl (fun acc e => max acc e.len) 0

private theorem maxLenList_le_iff {E : List (UPWord Alph)} {B : ℕ} :
    maxLenList E ≤ B ↔ ∀ e ∈ E, e.len ≤ B := by
  have haux : ∀ (l : List (UPWord Alph)) (acc : ℕ),
      l.foldl (fun a x => max a x.len) acc ≤ B ↔ acc ≤ B ∧ ∀ x ∈ l, x.len ≤ B := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  rw [maxLenList, haux E 0]
  simp

private structure LoopState where
  rounds : ℕ
  eqQueries : ℕ
  conflicts : ℕ
  conflictMQs : ℕ
  closeMQs : ℕ
  maxCElen : ℕ

private noncomputable def learnWDBALoop [DecidableEq Alph] (hD : HasTrivialRightCongruence D)
    (teacher : MATTeacher Alph U D) (alph : List Alph) (n : ℕ) :
    ℕ → (T : ObsTable Alph U D) → T.IsClosed → LoopState → LearningResult Alph
  | 0, T, hC, st =>
    { numStates := T.S.length
      automaton := T.hypothesisWDBA hC
      rounds := st.rounds
      eqQueries := st.eqQueries
      conflicts := st.conflicts
      conflictMQs := st.conflictMQs
      closeMQs := st.closeMQs
      maxCElen := st.maxCElen
      finalCols := T.E.length
      maxColLen := maxLenList T.E }
  | fuel + 1, T, hC, st => by
    classical
    exact
      if hfail : T.MarkingFails hC then
        let cw := Classical.choice (exists_conflict_of_markingFails T hC hfail)
        match resolveConflict teacher T hC cw n with
        | none =>
          { numStates := T.S.length
            automaton := T.hypothesisWDBA hC
            rounds := st.rounds
            eqQueries := st.eqQueries
            conflicts := st.conflicts
            conflictMQs := st.conflictMQs
            closeMQs := st.closeMQs
            maxCElen := st.maxCElen
            finalCols := T.E.length
            maxColLen := maxLenList T.E }
        | some (eDist, q) =>
          if hnotD : eDist.toWord ∉ D then
            let T₁ := addSuffixesToE hD T eDist hnotD
            let cl := closeTable teacher hD alph (n - T₁.S.length) T₁ 0 0
            if hC' : cl.1.IsClosed then
              learnWDBALoop hD teacher alph n fuel cl.1 hC'
                { rounds := st.rounds + 1
                  eqQueries := st.eqQueries
                  conflicts := st.conflicts + 1
                  conflictMQs := st.conflictMQs + q
                  closeMQs := st.closeMQs + cl.2.2
                  maxCElen := st.maxCElen }
            else
              { numStates := T.S.length
                automaton := T.hypothesisWDBA hC
                rounds := st.rounds
                eqQueries := st.eqQueries
                conflicts := st.conflicts
                conflictMQs := st.conflictMQs
                closeMQs := st.closeMQs
                maxCElen := st.maxCElen
                finalCols := T.E.length
                maxColLen := maxLenList T.E }
          else
            { numStates := T.S.length
              automaton := T.hypothesisWDBA hC
              rounds := st.rounds
              eqQueries := st.eqQueries
              conflicts := st.conflicts
              conflictMQs := st.conflictMQs
              closeMQs := st.closeMQs
              maxCElen := st.maxCElen
              finalCols := T.E.length
              maxColLen := maxLenList T.E }
      else
        match teacher.equiv T.S.length (T.hypothesisWDBA hC) (T.isWeak_hypothesisWDBA hC) with
        | none =>
          { numStates := T.S.length
            automaton := T.hypothesisWDBA hC
            rounds := st.rounds
            eqQueries := st.eqQueries + 1
            conflicts := st.conflicts
            conflictMQs := st.conflictMQs
            closeMQs := st.closeMQs
            maxCElen := st.maxCElen
            finalCols := T.E.length
            maxColLen := maxLenList T.E }
        | some ce =>
          if hnotD : ce.toWord ∉ D then
            let T₁ := addSuffixesToE hD T ce hnotD
            let cl := closeTable teacher hD alph (n - T₁.S.length) T₁ 0 0
            if hC' : cl.1.IsClosed then
              learnWDBALoop hD teacher alph n fuel cl.1 hC'
                { rounds := st.rounds + 1
                  eqQueries := st.eqQueries + 1
                  conflicts := st.conflicts
                  conflictMQs := st.conflictMQs
                  closeMQs := st.closeMQs + cl.2.2
                  maxCElen := max st.maxCElen ce.len }
            else
              { numStates := T.S.length
                automaton := T.hypothesisWDBA hC
                rounds := st.rounds
                eqQueries := st.eqQueries
                conflicts := st.conflicts
                conflictMQs := st.conflictMQs
                closeMQs := st.closeMQs
                maxCElen := st.maxCElen
                finalCols := T.E.length
                maxColLen := maxLenList T.E }
          else
            { numStates := T.S.length
              automaton := T.hypothesisWDBA hC
              rounds := st.rounds
              eqQueries := st.eqQueries
              conflicts := st.conflicts
              conflictMQs := st.conflictMQs
              closeMQs := st.closeMQs
              maxCElen := st.maxCElen
              finalCols := T.E.length
              maxColLen := maxLenList T.E }

/-- Active learning algorithm for WDBAs in the presence of don't-care words (`main.tex:767-772`). -/
noncomputable def learnWDBA [Fintype Alph] [DecidableEq Alph]
    (hD : HasTrivialRightCongruence D) (teacher : MATTeacher Alph U D) :
    LearningResult Alph :=
  let n := dCongruenceIndex U D hD
  let alph := (Finset.univ : Finset Alph).toList
  learnWDBALoop hD teacher alph n (n * (n + 2) + 1)
    (initTable Alph U D) (initTable_isClosed Alph U D) ⟨0, 0, 0, 0, 0, 0⟩

private theorem learnWDBALoop_invariant [DecidableEq Alph]
    (hD : HasTrivialRightCongruence D) (teacher : MATTeacher Alph U D)
    {alph : List Alph} (halph : ∀ a : Alph, a ∈ alph)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U) :
    let n := dCongruenceIndex U D hD
    let expBound : ℕ → ℕ := fun M => (2 * n + 3) * ((n + 1) * n * max 1 M) + max 1 M
    ∀ (fuel : ℕ) (T : ObsTable Alph U D) (hC : T.IsClosed) (st : LoopState),
      learningPotential n T hC < fuel →
      st.rounds + learningPotential n T hC ≤ n * (n + 2) →
      st.eqQueries ≤ st.rounds →
      st.conflicts + (n - T.S.length) ≤ n - 1 →
      st.conflictMQs ≤ st.conflicts * (2 * n * n + 4 * n) →
      maxPeriod T.E ≤ max 1 st.maxCElen →
      maxLenList T.E ≤ expBound st.maxCElen →
      T.E.length ≤ st.rounds * expBound st.maxCElen →
      st.closeMQs ≤ (st.rounds + (T.S.length - 1)) * (2 * n * n * alph.length * T.E.length) →
      let res := learnWDBALoop hD teacher alph n fuel T hC st
      IsWeak res.automaton ∧
      DEquiv D (language res.automaton) U ∧
      res.numStates = n ∧
      res.rounds ≤ n * (n + 2) ∧
      res.eqQueries ≤ n * (n + 2) + 1 ∧
      res.conflicts ≤ n ∧
      res.conflictMQs ≤ n * (2 * n * n + 4 * n) ∧
      res.maxColLen ≤ expBound res.maxCElen ∧
      res.finalCols ≤ n * (n + 2) * expBound res.maxCElen ∧
      res.closeMQs ≤ (n * (n + 2) + n) * (2 * n * n * alph.length * res.finalCols) := by
  classical
  intro n expBound
  have hfin : Finite (Quotient (dCongruence U D hD).eq) := by
    rw [← hU₀]
    exact (finite_dCongruence_and_index_le_card hD (dbaToMuller A₀)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)).1
  have hexp_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → expBound M₁ ≤ expBound M₂ := by
    intro M₁ M₂ h
    dsimp only [expBound]
    have hm : max 1 M₁ ≤ max 1 M₂ := max_le_max_left 1 h
    have h1 : (n + 1) * n * max 1 M₁ ≤ (n + 1) * n * max 1 M₂ := Nat.mul_le_mul_left _ hm
    have h2 : (2 * n + 3) * ((n + 1) * n * max 1 M₁) ≤
        (2 * n + 3) * ((n + 1) * n * max 1 M₂) := Nat.mul_le_mul_left _ h1
    omega
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt; omega
  | succ fuel ih =>
    intro T hC st hlt hrounds heq hconf hcmq hper hmaxL hElen hclmq
    have hTle : T.S.length ≤ n := T.length_S_le_dCongruenceIndex hD hfin
    have hnpos : 1 ≤ n := le_trans T.length_S_pos hTle
    by_cases hfail : T.MarkingFails hC
    · let cw := Classical.choice (exists_conflict_of_markingFails T hC hfail)
      obtain ⟨eDist, q, hres, hq_le, hD', hperDist, hlenDist, rIdx, v, e₀, heDist_eq, hdist⟩ :=
        resolveConflict_spec teacher hD T hC hW₀ hU₀ cw
      let T₁ := addSuffixesToE hD T eDist hD'
      let cl := closeTable teacher hD alph (n - T₁.S.length) T₁ 0 0
      obtain ⟨hC', hE', hsub', hle', _, _, _, hmqs'⟩ :=
        closeTable_spec teacher hD halph hfin (n - T₁.S.length) T₁ 0 0 le_rfl
      have hloop_eq : learnWDBALoop hD teacher alph n (fuel + 1) T hC st =
          learnWDBALoop hD teacher alph n fuel cl.1 hC'
            { rounds := st.rounds + 1
              eqQueries := st.eqQueries
              conflicts := st.conflicts + 1
              conflictMQs := st.conflictMQs + q
              closeMQs := st.closeMQs + cl.2.2
              maxCElen := st.maxCElen } := by
        simp only [learnWDBALoop, hfail, ↓reduceDIte]
        change (match resolveConflict teacher T hC cw n with
          | none => _
          | some (eDist, q) => _) = _
        rw [hres]
        simp only [hD', not_false_eq_true, ↓reduceDIte]
        simp only [show (closeTable teacher hD alph (n - (addSuffixesToE hD T eDist hD').S.length)
            (addSuffixesToE hD T eDist hD') 0 0).1.IsClosed from hC', ↓reduceDIte]
        rfl
      dsimp only
      rw [hloop_eq]
      have hSsub : ∀ s ∈ T.S, s ∈ cl.1.S := hsub'
      have hEsub : ∀ e ∈ T.E, e ∈ cl.1.E := fun e he => by
        rw [hE']; exact mem_E_addSuffixesToE_of_mem hD T eDist hD' he
      have he_in : e₀.prepend v ∈ cl.1.E := by
        rw [hE', ← heDist_eq]; exact self_mem_E_addSuffixesToE hD T eDist hD'
      have hS_inc : T.S.length < cl.1.S.length :=
        distinguishing_increases_states (hC' := hC') hSsub hEsub hdist he_in
      have hcl_le : cl.1.S.length ≤ n := cl.1.length_S_le_dCongruenceIndex hD hfin
      have hpot_drop : learningPotential n cl.1 hC' < learningPotential n T hC := by
        dsimp only [learningPotential]
        simp only [hfail, ↓reduceIte, Nat.add_zero]
        have hrem : (if cl.1.MarkingFails hC' then 0 else
            (cl.1.S.length - (noMarkedSet cl.1 hC').card) + 1) ≤ n + 1 := by
          split_ifs <;> omega
        have hsub_lt : n - cl.1.S.length + 1 ≤ n - T.S.length := by omega
        have hmul : (n - cl.1.S.length + 1) * (n + 2) ≤ (n - T.S.length) * (n + 2) :=
          Nat.mul_le_mul_right _ hsub_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hlenDist' : eDist.len ≤ expBound st.maxCElen := by
        dsimp only [expBound]
        have hlenDist0 : eDist.len ≤
            (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) + maxPeriod T.E := hlenDist
        have h1 : (n + 1) * n * maxPeriod T.E ≤ (n + 1) * n * max 1 st.maxCElen :=
          Nat.mul_le_mul_left _ hper
        have h2 : (2 * n + 3) * ((n + 1) * n * maxPeriod T.E) ≤
            (2 * n + 3) * ((n + 1) * n * max 1 st.maxCElen) := Nat.mul_le_mul_left _ h1
        omega
      have hE'_len : cl.1.E.length ≤ T.E.length + eDist.len := by
        rw [hE']; exact length_E_addSuffixesToE_le hD T eDist hD'
      have hE_mono : T.E.length ≤ cl.1.E.length := by
        have hsubE : T.E.toFinset ⊆ cl.1.E.toFinset := fun x hx =>
          List.mem_toFinset.2 (hEsub x (List.mem_toFinset.1 hx))
        have hc := Finset.card_le_card hsubE
        rwa [List.toFinset_card_of_nodup T.E_nodup, List.toFinset_card_of_nodup cl.1.E_nodup] at hc
      apply ih cl.1 hC'
        { rounds := st.rounds + 1
          eqQueries := st.eqQueries
          conflicts := st.conflicts + 1
          conflictMQs := st.conflictMQs + q
          closeMQs := st.closeMQs + cl.2.2
          maxCElen := st.maxCElen }
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        have hq_le' : q ≤ 2 * n * n + 4 * n := hq_le
        rw [Nat.add_mul, Nat.one_mul]; omega
      · rw [hE']
        exact (maxPeriod_addSuffixesToE_le hD T eDist hD').trans
          (max_le hper (hperDist.trans hper))
      · rw [maxLenList_le_iff, hE']
        intro x hx
        exact (len_le_of_mem_E_addSuffixesToE hD T eDist hD'
          (maxLenList_le_iff.1 hmaxL) hx).trans (max_le le_rfl hlenDist')
      · dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only
        have h1 : st.closeMQs ≤
            (st.rounds + (T.S.length - 1)) * (2 * n * n * alph.length * cl.1.E.length) :=
          hclmq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_mono))
        have h2 : cl.2.2 ≤ (cl.1.S.length - T.S.length + 1) *
            (2 * n * n * alph.length * cl.1.E.length) := by
          have hT₁S : T₁.S.length = T.S.length :=
            congrArg List.length (addSuffixesToE_S hD T eDist hD')
          change cl.2.2 ≤ 0 + (cl.1.S.length - T₁.S.length + 1) *
            (2 * n * n * alph.length * T₁.E.length) at hmqs'
          rw [Nat.zero_add, ← hE', hT₁S] at hmqs'
          exact hmqs'
        have h3 : (st.rounds + (T.S.length - 1)) + (cl.1.S.length - T.S.length + 1) =
            st.rounds + 1 + (cl.1.S.length - 1) := by
          have := T.length_S_pos; omega
        calc st.closeMQs + cl.2.2
            ≤ (st.rounds + (T.S.length - 1)) * (2 * n * n * alph.length * cl.1.E.length) +
                (cl.1.S.length - T.S.length + 1) * (2 * n * n * alph.length * cl.1.E.length) :=
              Nat.add_le_add h1 h2
          _ = ((st.rounds + (T.S.length - 1)) + (cl.1.S.length - T.S.length + 1)) *
                (2 * n * n * alph.length * cl.1.E.length) := (Nat.add_mul _ _ _).symm
          _ = (st.rounds + 1 + (cl.1.S.length - 1)) *
                (2 * n * n * alph.length * cl.1.E.length) := by rw [h3]
    · cases heqQ : teacher.equiv T.S.length (T.hypothesisWDBA hC) (T.isWeak_hypothesisWDBA hC) with
      | none =>
        have hloop_eq : learnWDBALoop hD teacher alph n (fuel + 1) T hC st =
            { numStates := T.S.length
              automaton := T.hypothesisWDBA hC
              rounds := st.rounds
              eqQueries := st.eqQueries + 1
              conflicts := st.conflicts
              conflictMQs := st.conflictMQs
              closeMQs := st.closeMQs
              maxCElen := st.maxCElen
              finalCols := T.E.length
              maxColLen := maxLenList T.E } := by
          simp only [learnWDBALoop, hfail, ↓reduceDIte, heqQ]
        rw [hloop_eq]
        dsimp only
        have hdeq : DEquiv D (language (T.hypothesisWDBA hC)) U :=
          teacher.equiv_none _ _ _ heqQ
        have hcard_ge : n ≤ T.S.length := by
          have h := (finite_dCongruence_and_index_le_card hD (dbaToMuller (T.hypothesisWDBA hC))
            (by rw [language_dbaToMuller]; exact hdeq)).2
          simpa [Fintype.card_fin] using h
        have hcard_eq : T.S.length = n := le_antisymm hTle hcard_ge
        have hst_rounds : st.rounds ≤ n * (n + 2) := by omega
        have hst_conf : st.conflicts ≤ n := by omega
        refine ⟨T.isWeak_hypothesisWDBA hC, hdeq, hcard_eq, hst_rounds, by omega, hst_conf,
          hcmq.trans (Nat.mul_le_mul_right _ hst_conf), hmaxL,
          hElen.trans (Nat.mul_le_mul_right _ hst_rounds), ?_⟩
        exact hclmq.trans (Nat.mul_le_mul_right _ (by omega))
      | some ce =>
        obtain ⟨hce_notD, hce_diff⟩ := teacher.equiv_some _ _ _ ce heqQ
        let T₁ := addSuffixesToE hD T ce hce_notD
        let cl := closeTable teacher hD alph (n - T₁.S.length) T₁ 0 0
        obtain ⟨hC', hE', hsub', hle', hcl_eq, hcl_lt, _, hmqs'⟩ :=
          closeTable_spec teacher hD halph hfin (n - T₁.S.length) T₁ 0 0 le_rfl
        have hloop_eq : learnWDBALoop hD teacher alph n (fuel + 1) T hC st =
            learnWDBALoop hD teacher alph n fuel cl.1 hC'
              { rounds := st.rounds + 1
                eqQueries := st.eqQueries + 1
                conflicts := st.conflicts
                conflictMQs := st.conflictMQs
                closeMQs := st.closeMQs + cl.2.2
                maxCElen := max st.maxCElen ce.len } := by
          simp only [learnWDBALoop, hfail, ↓reduceDIte, heqQ, hce_notD, not_false_eq_true]
          simp only [show (closeTable teacher hD alph
              (n - (addSuffixesToE hD T ce hce_notD).S.length)
              (addSuffixesToE hD T ce hce_notD) 0 0).1.IsClosed from hC', ↓reduceDIte]
          rfl
        dsimp only
        rw [hloop_eq]
        have hcl_le : cl.1.S.length ≤ n := cl.1.length_S_le_dCongruenceIndex hD hfin
        have hpot_drop : learningPotential n cl.1 hC' < learningPotential n T hC := by
          by_cases hC₁ : T₁.IsClosed
          · have hcleq : cl.1 = T₁ := hcl_eq hC₁
            have hpot_congr : ∀ {A B : ObsTable Alph U D} (h : A = B) (hA : A.IsClosed)
                (hB : B.IsClosed), learningPotential n A hA = learningPotential n B hB :=
              fun h _ _ => by subst h; rfl
            rw [hpot_congr hcleq hC' hC₁]
            dsimp only [learningPotential]
            simp only [hfail, ↓reduceIte]
            have hT₁S : T₁.S.length = T.S.length :=
              congrArg List.length (addSuffixesToE_S hD T ce hce_notD)
            have hprog : T₁.MarkingFails hC₁ ∨
                (noMarkedSet T hC).card < (noMarkedSet T₁ hC₁).card :=
              counterexample_progress_of_closed hD T hC ce hce_notD hce_diff hC₁
            rcases hprog with hfail₁ | hcard_lt
            · simp only [hfail₁, ↓reduceIte, hT₁S]; omega
            · by_cases hfail₁ : T₁.MarkingFails hC₁
              · simp only [hfail₁, ↓reduceIte, hT₁S]; omega
              · simp only [hfail₁, ↓reduceIte, hT₁S]
                have hcard_le : (noMarkedSet T₁ hC₁).card ≤ T.S.length := by
                  have := Finset.card_le_univ (noMarkedSet T₁ hC₁)
                  simpa [hT₁S, Fintype.card_fin] using this
                omega
          · have hS_inc : T.S.length < cl.1.S.length := hcl_lt hC₁
            dsimp only [learningPotential]
            have hrem : (if cl.1.MarkingFails hC' then 0 else
                (cl.1.S.length - (noMarkedSet cl.1 hC').card) + 1) ≤ n + 1 := by
              split_ifs <;> omega
            have hsub_lt : n - cl.1.S.length + 1 ≤ n - T.S.length := by omega
            have hmul : (n - cl.1.S.length + 1) * (n + 2) ≤ (n - T.S.length) * (n + 2) :=
              Nat.mul_le_mul_right _ hsub_lt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
        let M' := max st.maxCElen ce.len
        have hce_le_exp : ce.len ≤ expBound M' := by
          dsimp only [expBound, M']
          have h1 : ce.len ≤ max 1 (max st.maxCElen ce.len) :=
            (le_max_right st.maxCElen ce.len).trans (le_max_right 1 _)
          omega
        have hE'_len : cl.1.E.length ≤ T.E.length + ce.len := by
          rw [hE']; exact length_E_addSuffixesToE_le hD T ce hce_notD
        have hE_mono : T.E.length ≤ cl.1.E.length := by
          have hsubE : T.E.toFinset ⊆ cl.1.E.toFinset := by
            intro x hx
            rw [List.mem_toFinset] at hx ⊢
            rw [hE']
            exact mem_E_addSuffixesToE_of_mem hD T ce hce_notD hx
          have hc := Finset.card_le_card hsubE
          rwa [List.toFinset_card_of_nodup T.E_nodup,
            List.toFinset_card_of_nodup cl.1.E_nodup] at hc
        have hle_cl : T.S.length ≤ cl.1.S.length := hle'
        apply ih cl.1 hC'
          { rounds := st.rounds + 1
            eqQueries := st.eqQueries + 1
            conflicts := st.conflicts
            conflictMQs := st.conflictMQs
            closeMQs := st.closeMQs + cl.2.2
            maxCElen := M' }
        · omega
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
        · exact hcmq
        · rw [hE']
          have hce_per : ce.periodLen ≤ ce.len := ce.periodLen_le_len
          exact (maxPeriod_addSuffixesToE_le hD T ce hce_notD).trans
            (max_le (hper.trans (max_le_max_left 1 (le_max_left _ _)))
              (hce_per.trans ((le_max_right st.maxCElen ce.len).trans (le_max_right 1 _))))
        · rw [maxLenList_le_iff, hE']
          intro x hx
          exact (len_le_of_mem_E_addSuffixesToE hD T ce hce_notD
            (maxLenList_le_iff.1 hmaxL) hx).trans
            (max_le (hexp_mono (le_max_left _ _)) hce_le_exp)
        · dsimp only
          have h1 : T.E.length ≤ st.rounds * expBound M' :=
            hElen.trans (Nat.mul_le_mul_left _ (hexp_mono (le_max_left _ _)))
          rw [Nat.add_mul, Nat.one_mul]; omega
        · dsimp only
          have h1 : st.closeMQs ≤
              (st.rounds + (T.S.length - 1)) * (2 * n * n * alph.length * cl.1.E.length) :=
            hclmq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_mono))
          have h2 : cl.2.2 ≤ (cl.1.S.length - T.S.length + 1) *
              (2 * n * n * alph.length * cl.1.E.length) := by
            have hT₁S : T₁.S.length = T.S.length :=
              congrArg List.length (addSuffixesToE_S hD T ce hce_notD)
            change cl.2.2 ≤ 0 + (cl.1.S.length - T₁.S.length + 1) *
              (2 * n * n * alph.length * T₁.E.length) at hmqs'
            rw [Nat.zero_add, ← hE', hT₁S] at hmqs'
            exact hmqs'
          have h3 : (st.rounds + (T.S.length - 1)) + (cl.1.S.length - T.S.length + 1) =
              st.rounds + 1 + (cl.1.S.length - 1) := by
            have := T.length_S_pos; omega
          calc st.closeMQs + cl.2.2
              ≤ (st.rounds + (T.S.length - 1)) * (2 * n * n * alph.length * cl.1.E.length) +
                  (cl.1.S.length - T.S.length + 1) * (2 * n * n * alph.length * cl.1.E.length) :=
                Nat.add_le_add h1 h2
            _ = ((st.rounds + (T.S.length - 1)) + (cl.1.S.length - T.S.length + 1)) *
                  (2 * n * n * alph.length * cl.1.E.length) := (Nat.add_mul _ _ _).symm
            _ = (st.rounds + 1 + (cl.1.S.length - 1)) *
                  (2 * n * n * alph.length * cl.1.E.length) := by rw [h3]

/-- **Theorem `t2` (`main.tex:774-787`)**:
Let $n = \mathrm{ind}(\sim_{U, D})$ for a WDBA-recognizable language $U$ and don't-care set $D$
with trivial right-congruence. Given a minimally adequate teacher for $(U, D)$, `learnWDBA`
learns a $D$-minimal WDBA $\mathcal{H}$ with $L(\mathcal{H}) \equiv_D U$ and informative
$D$-congruence in time, queries, and table size polynomial in $n$, $|\Sigma|$, and the length
$m$ of a longest counterexample. -/
theorem learnWDBA_spec [Fintype Alph] [DecidableEq Alph]
    (hD : HasTrivialRightCongruence D)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U)
    (teacher : MATTeacher Alph U D) :
    let res := learnWDBA hD teacher
    let n := dCongruenceIndex U D hD
    let m := max 1 res.maxCElen
    let k := Fintype.card Alph
    let expBound := (2 * n + 3) * ((n + 1) * n * m) + m
    IsWeak res.automaton ∧
    DEquiv D (language res.automaton) U ∧
    IsDMinimalWDBA D res.automaton ∧
    HasInformativeDCongruence D hD res.automaton.toDA (language res.automaton) ∧
    res.numStates = n ∧
    res.rounds ≤ n * (n + 2) ∧
    res.eqQueries ≤ n * (n + 2) + 1 ∧
    res.conflicts ≤ n ∧
    res.conflictMQs ≤ n * (2 * n * n + 4 * n) ∧
    res.maxColLen ≤ expBound ∧
    res.finalCols ≤ n * (n + 2) * expBound ∧
    res.closeMQs ≤ (n * (n + 2) + n) * (2 * n * n * k * res.finalCols) := by
  intro res n m k expBound
  have hfin : Finite (Quotient (dCongruence U D hD).eq) := by
    rw [← hU₀]
    exact (finite_dCongruence_and_index_le_card hD (dbaToMuller A₀)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)).1
  have halph : ∀ a : Alph, a ∈ (Finset.univ : Finset Alph).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  have hT0le : (initTable Alph U D).S.length ≤ n :=
    (initTable Alph U D).length_S_le_dCongruenceIndex hD hfin
  have hpot0 : learningPotential n (initTable Alph U D) (initTable_isClosed Alph U D) ≤
      n * (n + 2) :=
    learningPotential_le n (initTable Alph U D) (initTable_isClosed Alph U D) hT0le
  have hlen_alph : (Finset.univ : Finset Alph).toList.length = k := by
    rw [Finset.length_toList]; rfl
  obtain ⟨hW, hdeq, hnum, hrounds, heq, hconf, hcmq, hmaxL, hcols, hclmq⟩ :=
    learnWDBALoop_invariant hD teacher halph hW₀ hU₀
      (n * (n + 2) + 1) (initTable Alph U D) (initTable_isClosed Alph U D) ⟨0, 0, 0, 0, 0, 0⟩
      (Nat.lt_succ_of_le hpot0) (by simpa using hpot0) le_rfl (by simp)
      (by simp) (by rw [maxPeriod_initTable]; exact le_max_left 1 0) (by simp [maxLenList])
      (by simp) (by simp)
  have hmin : IsDMinimalWDBA D res.automaton := by
    rw [isDMinimalWDBA_iff]
    refine ⟨hW, fun m' hm' B _ hdeqB => ?_⟩
    have hge : n ≤ m' := by
      have h := (finite_dCongruence_and_index_le_card hD (dbaToMuller B)
        (by rw [language_dbaToMuller]; exact hdeqB.symm.trans hdeq)).2
      simpa [Fintype.card_fin] using h
    have hnum' : res.numStates = n := hnum
    rw [Fintype.card_fin, hnum'] at hm'
    omega
  have hinf : HasInformativeDCongruence D hD res.automaton.toDA (language res.automaton) :=
    (isDMinimalWDBA_iff_informativeDCongruence res.automaton hW D hD).1 hmin
  rw [hlen_alph] at hclmq
  exact ⟨hW, hdeq, hmin, hinf, hnum, hrounds, heq, hconf, hcmq, hmaxL, hcols, hclmq⟩

end MainAlgorithm

/-! ### Non-Vacuity: Teacher Realization and Concrete 3-State Witness -/

section NonVacuity

/-- For any finite Büchi automaton `A₀` and any finite DPA `A_D`, there exists a genuine
`MATTeacher` for `(language A₀, language A_D)` (using `exists_upWord_infOcc_eq` on the finite
triple product to synthesize ultimately periodic counterexamples outside `D`). -/
theorem exists_matTeacher_of_dpa_dontCare {Alph : Type u}
    {m₀ mD : ℕ} (A₀ : DA.Buchi (Fin m₀) Alph) (A_D : DPA (Fin mD) Alph) :
    Nonempty (MATTeacher Alph (language A₀) (language A_D)) := by
  classical
  have hup_ce : ∀ (m : ℕ) (H : DA.Buchi (Fin m) Alph),
      ¬ DEquiv (language A_D) (language H) (language A₀) →
      ∃ e : UPWord Alph,
        e.toWord ∉ language A_D ∧ (e.toWord ∈ language H ↔ e.toWord ∉ language A₀) := by
    intro m H hnot
    rw [dEquiv_iff] at hnot
    push Not at hnot
    obtain ⟨γ, hγnotD, hdiff⟩ := hnot
    let P := (H.toDA.prod A₀.toDA).prod A_D.toDA
    let S := (P.run γ).infOcc
    have hS : IsNontrivialSCC P S := infOcc_isNontrivialSCC P γ
    obtain ⟨q₀, hq₀⟩ := infOcc_nonempty_of_finite (P.run γ)
    have hreach : ∃ q ∈ S, ReachableFrom P P.start q :=
      ⟨q₀, hq₀, reachableFrom_of_mem_infOcc P γ hq₀⟩
    obtain ⟨u, v, hv, hinfP⟩ := exists_upWord_infOcc_eq P hS hreach
    let e : UPWord Alph := ⟨u, v, hv⟩
    have hinf_eq : (P.run e.toWord).infOcc = (P.run γ).infOcc := hinfP
    have hinf_HA : ((H.toDA.prod A₀.toDA).run e.toWord).infOcc =
        ((H.toDA.prod A₀.toDA).run γ).infOcc := by
      rw [← da_prod_infOcc_fst (H.toDA.prod A₀.toDA) A_D.toDA,
        ← da_prod_infOcc_fst (H.toDA.prod A₀.toDA) A_D.toDA, hinf_eq]
    have hinf_H : (H.toDA.run e.toWord).infOcc = (H.toDA.run γ).infOcc := by
      rw [← da_prod_infOcc_fst H.toDA A₀.toDA, ← da_prod_infOcc_fst H.toDA A₀.toDA, hinf_HA]
    have hinf_A₀ : (A₀.toDA.run e.toWord).infOcc = (A₀.toDA.run γ).infOcc := by
      rw [← da_prod_infOcc_snd H.toDA A₀.toDA, ← da_prod_infOcc_snd H.toDA A₀.toDA, hinf_HA]
    have hinf_D : (A_D.toDA.run e.toWord).infOcc = (A_D.toDA.run γ).infOcc := by
      rw [← da_prod_infOcc_snd (H.toDA.prod A₀.toDA) A_D.toDA,
        ← da_prod_infOcc_snd (H.toDA.prod A₀.toDA) A_D.toDA, hinf_eq]
    have he_D : e.toWord ∈ language A_D ↔ γ ∈ language A_D := by
      rw [DPA.mem_language_iff, DPA.mem_language_iff, hinf_D]
    have he_H : e.toWord ∈ language H ↔ γ ∈ language H := by
      rw [buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc, hinf_H]
    have he_A₀ : e.toWord ∈ language A₀ ↔ γ ∈ language A₀ := by
      rw [buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc, hinf_A₀]
    refine ⟨e, fun h => hγnotD (he_D.1 h), ?_⟩
    rw [he_H, he_A₀]
    tauto
  refine ⟨{
    member := fun e =>
      if e.toWord ∈ language A_D then .dontCare
      else if e.toWord ∈ language A₀ then .yes
      else .no
    member_yes := fun e => by
      by_cases hD : e.toWord ∈ language A_D <;> by_cases hU : e.toWord ∈ language A₀ <;>
        simp [hD, hU]
    member_no := fun e => by
      by_cases hD : e.toWord ∈ language A_D <;> by_cases hU : e.toWord ∈ language A₀ <;>
        simp [hD, hU]
    member_dontCare := fun e => by
      by_cases hD : e.toWord ∈ language A_D <;> by_cases hU : e.toWord ∈ language A₀ <;>
        simp [hD, hU]
    equiv := fun m H _ =>
      if h : DEquiv (language A_D) (language H) (language A₀) then none
      else some (hup_ce m H h).choose
    equiv_none := fun m H _ h => by
      split_ifs at h with hdeq
      exact hdeq
    equiv_some := fun m H _ e h => by
      split_ifs at h with hdeq
      rcases Option.some.inj h with rfl
      exact (hup_ce m H hdeq).choose_spec
  }⟩

/-- Concrete 3-state WDBA over `Fin 2` accepting `{ α | α 0 = 0 }`. -/
@[expose]
def witnessFirstZeroWDBA : DA.Buchi (Fin 3) (Fin 2) where
  start := 0
  tr
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨1, _⟩, _ => 1
    | ⟨2, _⟩, _ => 2
  accept := {1}

/-- Concrete 2-state DPA over `Fin 2` recognizing $D = \Sigma^* 1^\omega$ (trivial right-congruence,
matching the don't-care set of the Appendix example `main.tex:814`). -/
@[expose]
def witnessEventuallyOneDPA : DPA (Fin 2) (Fin 2) where
  start := 0
  tr _ a := a
  prio
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0

/-- Joint non-vacuity witness for **Theorem `t2`**: on the concrete 3-state WDBA
`witnessFirstZeroWDBA` and don't-care set $D = \Sigma^* 1^\omega$ (`witnessEventuallyOneDPA`),
`D` has trivial right-congruence, `dCongruenceIndex = 3`, a `MATTeacher` exists, and `learnWDBA`
learns a 3-state $D$-minimal WDBA satisfying all conclusions of `learnWDBA_spec`. -/
theorem learnWDBA_nonvacuous_witness :
    ∃ (hD : HasTrivialRightCongruence (language witnessEventuallyOneDPA))
      (teacher : MATTeacher (Fin 2) (language witnessFirstZeroWDBA)
        (language witnessEventuallyOneDPA)),
      let res := learnWDBA hD teacher
      res.numStates = 3 ∧
      IsWeak res.automaton ∧
      DEquiv (language witnessEventuallyOneDPA) (language res.automaton)
        (language witnessFirstZeroWDBA) ∧
      IsDMinimalWDBA (language witnessEventuallyOneDPA) res.automaton := by
  have hlangD : ∀ α : ωSequence (Fin 2),
      α ∈ language witnessEventuallyOneDPA ↔ ∃ N, ∀ k ≥ N, α k = 1 := by
    intro α
    rw [DPA.mem_language_iff]
    have hrun : ∀ k, witnessEventuallyOneDPA.toDA.run α (k + 1) = α k := by
      intro k; rw [DA.run_succ]; rfl
    constructor
    · rintro ⟨m, hm_even, ⟨q, hq_inf, hqm⟩, hmax⟩
      have hnot0 : (0 : Fin 2) ∉ (witnessEventuallyOneDPA.toDA.run α).infOcc := by
        intro h0inf
        have h1le : 1 ≤ m := hmax 0 h0inf
        have hmle1 : m ≤ 1 := by
          rw [← hqm]; fin_cases q <;> decide
        have hm1 : m = 1 := by omega
        subst hm1
        exact Nat.not_even_one hm_even
      rw [mem_infOcc_iff] at hnot0
      push Not at hnot0
      obtain ⟨N, hN⟩ := hnot0
      refine ⟨N, fun k hk => ?_⟩
      have hne := hN (k + 1) (by omega)
      rw [hrun] at hne
      match hα : α k with
      | ⟨0, _⟩ => exact (hne hα).elim
      | ⟨1, _⟩ => rfl
    · rintro ⟨N, hN⟩
      refine ⟨0, ⟨0, rfl⟩, ⟨1, ?_, rfl⟩, fun q hq => ?_⟩
      · rw [mem_infOcc_iff]
        intro M
        refine ⟨max N M + 1, by omega, ?_⟩
        rw [hrun, hN _ (le_max_left N M)]
      · fin_cases q
        · exfalso
          rw [mem_infOcc_iff] at hq
          obtain ⟨k, hk, hrun0⟩ := hq (N + 1)
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1, hrun] at hrun0
          have h1 := hN (k - 1) (by omega)
          rw [h1] at hrun0
          exact absurd hrun0 (by decide)
        · exact le_rfl
  have hD : HasTrivialRightCongruence (language witnessEventuallyOneDPA) := by
    rw [hasTrivialRightCongruence_iff_prefix_invariant]
    intro w α
    rw [hlangD, hlangD]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      have h := hN (w.length + k) (by omega)
      simpa [ωSequence.get_append_right] using h
    · rintro ⟨N, hN⟩
      refine ⟨w.length + N, fun k hk => ?_⟩
      have hk_eq : k = w.length + (k - w.length) := by omega
      rw [hk_eq, ωSequence.get_append_right]
      exact hN _ (by omega)
  have hrunA₀ : ∀ (α : ωSequence (Fin 2)) (k : ℕ),
      witnessFirstZeroWDBA.toDA.run α (k + 1) = if α 0 = 0 then 1 else 2 := by
    intro α k
    induction k with
    | zero =>
      rw [DA.run_succ]
      change witnessFirstZeroWDBA.tr 0 (α 0) = _
      match h : α 0 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    | succ k ih =>
      rw [DA.run_succ, ih]
      split_ifs <;> rfl
  have hlangA₀ : ∀ α : ωSequence (Fin 2), α ∈ language witnessFirstZeroWDBA ↔ α 0 = 0 := by
    intro α
    rw [buchi_mem_language_iff_infOcc]
    constructor
    · rintro ⟨q, hq_inf, hq_acc⟩
      have hq1 : q = 1 := hq_acc
      subst hq1
      rw [mem_infOcc_iff] at hq_inf
      obtain ⟨k, hk, hrun1⟩ := hq_inf 1
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, hrunA₀] at hrun1
      by_contra hne
      simp only [hne, ↓reduceIte] at hrun1
      exact absurd hrun1 (by decide)
    · intro h0
      refine ⟨1, ?_, rfl⟩
      rw [mem_infOcc_iff]
      intro N
      refine ⟨N + 1, by omega, ?_⟩
      rw [hrunA₀]; simp only [h0, ↓reduceIte]
  have hW₀ : IsWeak witnessFirstZeroWDBA := by
    rw [isWeak_iff]
    have hsink1 : ∀ w, witnessFirstZeroWDBA.toDA.mtr ⟨1, by decide⟩ w = ⟨1, by decide⟩ :=
      fun w => by
        induction w with
        | nil => rfl
        | cons a w ih => exact ih
    have hsink2 : ∀ w, witnessFirstZeroWDBA.toDA.mtr ⟨2, by decide⟩ w = ⟨2, by decide⟩ :=
      fun w => by
        induction w with
        | nil => rfl
        | cons a w ih => exact ih
    intro p q hpq
    rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff] at hpq
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hpq
    fin_cases p <;> fin_cases q <;> dsimp only at hw₁ hw₂
    · exact Iff.rfl
    · exfalso; rw [hsink1] at hw₂; exact absurd hw₂ (by decide)
    · exfalso; rw [hsink2] at hw₂; exact absurd hw₂ (by decide)
    · exfalso; rw [hsink1] at hw₁; exact absurd hw₁ (by decide)
    · exact Iff.rfl
    · exfalso; rw [hsink1] at hw₁; exact absurd hw₁ (by decide)
    · exfalso; rw [hsink2] at hw₁; exact absurd hw₁ (by decide)
    · exfalso; rw [hsink2] at hw₁; exact absurd hw₁ (by decide)
    · exact Iff.rfl
  have hfin_idx := finite_dCongruence_and_index_le_card hD (dbaToMuller witnessFirstZeroWDBA)
    (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)
  have hfin : Finite (Quotient (dCongruence (language witnessFirstZeroWDBA)
      (language witnessEventuallyOneDPA) hD).eq) := hfin_idx.1
  let _ := Fintype.ofFinite (Quotient (dCongruence (language witnessFirstZeroWDBA)
      (language witnessEventuallyOneDPA) hD).eq)
  have hle3 : dCongruenceIndex (language witnessFirstZeroWDBA)
      (language witnessEventuallyOneDPA) hD ≤ 3 := by
    simpa [Fintype.card_fin] using hfin_idx.2
  have hge3 : 3 ≤ dCongruenceIndex (language witnessFirstZeroWDBA)
      (language witnessEventuallyOneDPA) hD := by
    let α₀ : ωSequence (Fin 2) := omegaRepeat [0] (by simp)
    have hα₀_notD : α₀ ∉ language witnessEventuallyOneDPA := by
      rw [hlangD]; push Not; intro N
      exact ⟨N, le_rfl, by simp [α₀]⟩
    let α₁ : ωSequence (Fin 2) := [1] ++ω α₀
    have hα₁_notD : α₁ ∉ language witnessEventuallyOneDPA := by
      rw [(hasTrivialRightCongruence_iff_prefix_invariant _).1 hD]; exact hα₀_notD
    let f : Fin 3 → Quotient (dCongruence (language witnessFirstZeroWDBA)
        (language witnessEventuallyOneDPA) hD).eq
      | ⟨0, _⟩ => ⟦[]⟧
      | ⟨1, _⟩ => ⟦[0]⟧
      | ⟨2, _⟩ => ⟦[1]⟧
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₁ hα₁_notD).2
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([0] : List (Fin 2)) ++ω α₁) 0 = 0 := rfl
        have h1 : (([] : List (Fin 2)) ++ω α₁) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₀ hα₀_notD).1
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([] : List (Fin 2)) ++ω α₀) 0 = 0 := rfl
        have h1 : (([1] : List (Fin 2)) ++ω α₀) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₁ hα₁_notD).1
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([0] : List (Fin 2)) ++ω α₁) 0 = 0 := rfl
        have h1 : (([] : List (Fin 2)) ++ω α₁) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · rfl
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₀ hα₀_notD).1
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([0] : List (Fin 2)) ++ω α₀) 0 = 0 := rfl
        have h1 : (([1] : List (Fin 2)) ++ω α₀) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₀ hα₀_notD).2
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([] : List (Fin 2)) ++ω α₀) 0 = 0 := rfl
        have h1 : (([1] : List (Fin 2)) ++ω α₀) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · exfalso
        have hrel := Quotient.exact hij
        have h := (hrel α₀ hα₀_notD).2
        rw [hlangA₀, hlangA₀] at h
        have h0 : (([0] : List (Fin 2)) ++ω α₀) 0 = 0 := rfl
        have h1 : (([1] : List (Fin 2)) ++ω α₀) 0 = 1 := rfl
        rw [h1] at h
        exact absurd (h h0) (by decide)
      · rfl
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hcard
    rw [dCongruenceIndex_eq, Nat.card_eq_fintype_card]
    exact hcard
  have hidx3 : dCongruenceIndex (language witnessFirstZeroWDBA)
      (language witnessEventuallyOneDPA) hD = 3 := le_antisymm hle3 hge3
  obtain ⟨teacher⟩ := exists_matTeacher_of_dpa_dontCare witnessFirstZeroWDBA witnessEventuallyOneDPA
  refine ⟨hD, teacher, ?_⟩
  obtain ⟨hW, hdeq, hmin, _, hnum, _⟩ := learnWDBA_spec hD hW₀ rfl teacher
  exact ⟨hnum.trans hidx3, hW, hdeq, hmin⟩

end NonVacuity

end Papers.arxiv_2211_08787
