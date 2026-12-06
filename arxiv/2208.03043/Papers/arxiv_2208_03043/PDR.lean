module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.Generalization
public import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Over-Approximated Reachability Sequences (OARS), PDR Soundness, and Completeness

Formalization of Section 3 (`sec:pdr`, `main.tex:669-963`) of Nicolas Amat, Silvano Dal Zilio, and
Thomas Hujsa, *"Property Directed Reachability for Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.OARS`: Over Approximated Reachability Sequence `(F₀, …, Fₖ)`
  satisfying monotonicity, initial containment, safety, and consecution (`main.tex:723-734`).
- `Papers.arxiv_2208_03043.CNFOARS`: clause-set OARS `(F₀, CL(F₁), …, CL(Fₖ))` enforcing
  `CL(F_{i+1}) ⊆ CL(F_i)` (`main.tex:735-740`).
- `Papers.arxiv_2208_03043.ReachesFeared`: proof-obligation invariant for dangerous predicates.
- `Papers.arxiv_2208_03043.PDRState`, `Papers.arxiv_2208_03043.PDRStep`: abstract operational
  semantics of `prove`, `strengthen`, `inductivelyGeneralize`, `pushGeneralization`,
  `generateClause`, and `propagateClauses` (`main.tex:757-932`).
- `Papers.arxiv_2208_03043.backwardPre`, `Papers.arxiv_2208_03043.backwardIter`: backward
  predecessor operator and its upward-closed iteration for monotonic feared predicates.

## Main results

- `Papers.arxiv_2208_03043.OARS.overApprox`: every marking reachable in at most `i` steps
  satisfies frame `Fᵢ`.
- `Papers.arxiv_2208_03043.OARS.certificate_of_eq_frames`,
  `Papers.arxiv_2208_03043.CNFOARS.certificate_of_clauses_eq`: frame convergence yields a
  Certificate of Invariance (`main.tex:751-753`, `775-776`).
- `Papers.arxiv_2208_03043.OARS.strengthenFrame`, `Papers.arxiv_2208_03043.OARS.extendFrame`,
  `Papers.arxiv_2208_03043.OARS.propagateClause`,
  `Papers.arxiv_2208_03043.CNFOARS.propagateClause`: OARS invariant preservation for clause
  strengthening, frame extension, and clause propagation, plus
  `propagateClauses_literal_overwrite_counterexample` documenting the line 838 typo
  `CL(F_{i+1}) ← CL(F_i) ∪ {cl}`.
- `Papers.arxiv_2208_03043.pdr_sound_proved`, `Papers.arxiv_2208_03043.pdr_sound_refuted`:
  end-to-end soundness of the abstract PDR algorithm.
- `Papers.arxiv_2208_03043.coverability_qfLIA_certificate_iff`: completeness (existence of a
  QF-LIA CNF certificate of invariance) for monotonic feared predicates via Dickson's lemma
  (`Pi.wellQuasiOrderedLE`, `main.tex:956-960`).
- `Papers.arxiv_2208_03043.bounded_qfLIA_certificate_iff`,
  `Papers.arxiv_2208_03043.finite_frame_chain_stabilizes`: completeness and frame stabilization
  for bounded / finite-state nets (`main.tex:960-961`).
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

variable {P : Type u} {T : Type v}

/-! ### Over-Approximated Reachability Sequences (OARS) (`main.tex:723-755`) -/

/-- An **Over Approximated Reachability Sequence (OARS)** `(F₀, …, Fₖ)` of linear predicates for a
Petri net `N`, initial predicate `𝕀`, and feared predicate `𝔽` (`main.tex:723-734`). -/
@[ext]
structure OARS [Fintype P] [Fintype T]
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P) (k : ℕ) where
  /-- Frame predicates `F₀, …, Fₖ`. -/
  frames : Fin (k + 1) → LIAFormula P
  /-- (1) Monotonicity: `Fᵢ ∧ ¬F_{i+1}` is `unsat` for `0 ≤ i < k`. -/
  mono : ∀ i : Fin k, ((frames i.castSucc).and (frames i.succ).not).Unsat
  /-- (2) Initial states: `𝕀 ∧ ¬F₀` is `unsat`. -/
  init_le : (initPred.and (frames 0).not).Unsat
  /-- (3) Safety: `Fᵢ ∧ 𝔽` is `unsat` for `0 ≤ i ≤ k`. -/
  safe : ∀ i : Fin (k + 1), ((frames i).and fearedPred).Unsat
  /-- (4) Consecution: `Fᵢ(p) ∧ T(p, p') ∧ ¬F_{i+1}(p')` is `unsat` for `0 ≤ i < k`. -/
  consec : ∀ i : Fin k,
    (((frames i.castSucc).onLeft.and (transFormula N).toLIA).and
      (frames i.succ).onRight.not).Unsat

namespace OARS

variable [Fintype P] [Fintype T] {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {k : ℕ}

/-- Monotonicity step at markings: `m ⊨ Fᵢ` implies `m ⊨ F_{i+1}`. -/
theorem mono_models (oars : OARS N initPred fearedPred k) (i : Fin k) {m : Marking P}
    (hm : (oars.frames i.castSucc).models m) : (oars.frames i.succ).models m := by
  by_contra hnot
  have hunsat := (BoundedLIAFormula.unsat_iff _).mp (oars.mono i) m
  rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hunsat
  exact hunsat ⟨hm, hnot⟩

/-- Transitive monotonicity along OARS frames: `i ≤ j` and `m ⊨ Fᵢ` imply `m ⊨ Fⱼ`. -/
theorem mono_le (oars : OARS N initPred fearedPred k) {i j : Fin (k + 1)} (hij : i ≤ j)
    {m : Marking P} (hm : (oars.frames i).models m) : (oars.frames j).models m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    exact heq ▸ hm
  | succ d ih =>
    have hjlt : i.val + d < k := by omega
    let prev : Fin k := ⟨i.val + d, hjlt⟩
    have hprev : (oars.frames prev.castSucc).models m :=
      ih (j := prev.castSucc) (Nat.le_add_right i.val d) rfl
    have hj_eq : prev.succ = j := Fin.ext (by simp [prev]; omega)
    exact hj_eq ▸ oars.mono_models prev hprev

/-- Initial containment at markings: `m ⊨ 𝕀` implies `m ⊨ F₀`. -/
theorem init_models (oars : OARS N initPred fearedPred k) {m : Marking P}
    (hm : initPred.models m) : (oars.frames 0).models m := by
  by_contra hnot
  have hunsat := (BoundedLIAFormula.unsat_iff _).mp oars.init_le m
  rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hunsat
  exact hunsat ⟨hm, hnot⟩

/-- Safety at markings: `m ⊨ Fᵢ` implies `¬(m ⊨ 𝔽)`. -/
theorem safe_models (oars : OARS N initPred fearedPred k) (i : Fin (k + 1)) {m : Marking P}
    (hm : (oars.frames i).models m) : ¬fearedPred.models m := by
  intro hF
  have hunsat := (BoundedLIAFormula.unsat_iff _).mp (oars.safe i) m
  rw [BoundedLIAFormula.models_and] at hunsat
  exact hunsat ⟨hm, hF⟩

/-- Consecution at a transition step: `m ⊨ Fᵢ` and `m -[t]-> m'` imply `m' ⊨ F_{i+1}`. -/
theorem consec_fires (oars : OARS N initPred fearedPred k) (i : Fin k)
    {m m' : Marking P} {t : T} (hm : (oars.frames i.castSucc).models m)
    (htr : N.Fires m t m') : (oars.frames i.succ).models m' := by
  by_contra hnot
  have hunsat := (BoundedLIAFormula.unsat_pair_iff _).mp (oars.consec i) m m'
  simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
    BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
    BoundedLIAFormula.models_toLIA, models_transFormula] at hunsat
  exact hunsat ⟨⟨hm, Or.inr ⟨t, (N.toLTS_tr m t m').mpr htr⟩⟩, hnot⟩

/-- **OARS Over-Approximation Theorem**: every marking reachable from `𝕀` in at most `i` firing
steps satisfies frame `Fᵢ`. -/
theorem overApprox (oars : OARS N initPred fearedPred k) {m₀ m : Marking P} {σ : List T}
    (hm₀ : initPred.models m₀) (hseq : N.FiresSeq m₀ σ m)
    (i : Fin (k + 1)) (hlen : σ.length ≤ i.val) :
    (oars.frames i).models m := by
  have haux : ∀ (n : ℕ) (hn : n ≤ k) {m' : Marking P} {τ : List T},
      N.FiresSeq m₀ τ m' → τ.length = n → (oars.frames ⟨n, Nat.lt_succ_of_le hn⟩).models m' := by
    intro n
    induction n with
    | zero =>
      intro hn m' τ hτ hlen0
      cases τ with
      | nil =>
        have heq : m₀ = m' := Cslib.LTS.MTr.nil_eq N.toLTS hτ
        exact heq ▸ oars.init_models hm₀
      | cons _ _ => simp at hlen0
    | succ n ih =>
      intro hn m' τ hτ hlenS
      rcases List.eq_nil_or_concat τ with rfl | ⟨τ', t, rfl⟩
      · simp at hlenS
      · rw [List.concat_eq_append] at hτ hlenS
        rw [List.length_append, List.length_singleton] at hlenS
        have hlen' : τ'.length = n := by omega
        obtain ⟨m₁, hτ', hlast⟩ := Cslib.LTS.MTr.split hτ
        have htr : N.Fires m₁ t m' :=
          (N.toLTS_tr m₁ t m').mp (Cslib.LTS.MTr.single_invert N.toLTS m₁ t m' hlast)
        have hm₁ : (oars.frames ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩).models m₁ :=
          ih (Nat.le_of_succ_le hn) hτ' hlen'
        exact oars.consec_fires ⟨n, hn⟩ hm₁ htr
  have hlen_le : σ.length ≤ k := le_trans hlen (Nat.le_of_lt_succ i.isLt)
  have hm_len : (oars.frames ⟨σ.length, Nat.lt_succ_of_le hlen_le⟩).models m :=
    haux σ.length hlen_le hseq rfl
  exact oars.mono_le (show (⟨σ.length, _⟩ : Fin (k + 1)) ≤ i from hlen) hm_len

/-- No feared marking is reachable from `𝕀` in at most `k` steps when an OARS of depth `k`
exists. -/
theorem no_feared_within_steps (oars : OARS N initPred fearedPred k) {m₀ m : Marking P}
    {σ : List T} (hm₀ : initPred.models m₀) (hseq : N.FiresSeq m₀ σ m) (hlen : σ.length ≤ k) :
    ¬fearedPred.models m :=
  oars.safe_models (Fin.last k) (oars.overApprox hm₀ hseq (Fin.last k) hlen)

/-- **OARS Convergence Soundness** (`main.tex:751-753`): if `⟦F_{i+1}⟧ ⊆ ⟦Fᵢ⟧` for some `i < k`,
then `Fᵢ` is a Certificate of Invariance for `ℙ = ¬𝔽` on `(N, m₀)` for every `m₀ ⊨ 𝕀`. -/
theorem certificate_of_frames_subset (oars : OARS N initPred fearedPred k) (i : Fin k)
    (hsub : (oars.frames i.succ).sem ⊆ (oars.frames i.castSucc).sem)
    {m₀ : Marking P} (hm₀ : initPred.models m₀) :
    IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not (oars.frames i.castSucc) where
  init := oars.mono_le (Fin.zero_le i.castSucc) (oars.init_models hm₀)
  inductive_unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    have hcon := (BoundedLIAFormula.unsat_pair_iff _).mp (oars.consec i) m m'
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight] at h hcon
    refine hcon ⟨h.1, fun hm'succ ↦ h.2 ?_⟩
    exact (BoundedLIAFormula.mem_sem_iff _ _).mp
      (hsub ((BoundedLIAFormula.mem_sem_iff _ _).mpr hm'succ))
  entails_unsat := by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not, Classical.not_not] at h
    exact oars.safe_models i.castSucc h.1 h.2

/-- **OARS Fixed-Point Soundness** (`main.tex:751-753`, `775-776`): if `Fᵢ` and `F_{i+1}` have the
same models (in particular if `Fᵢ = F_{i+1}`), then `Fᵢ` is a Certificate of Invariance and
`ℙ = ¬𝔽` is an invariant on `(N, m₀)` for every `m₀ ⊨ 𝕀`. -/
theorem certificate_of_eq_frames (oars : OARS N initPred fearedPred k) (i : Fin k)
    (heq : (oars.frames i.castSucc).sem = (oars.frames i.succ).sem)
    {m₀ : Marking P} (hm₀ : initPred.models m₀) :
    IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not (oars.frames i.castSucc) ∧
      IsInvariant ⟨N, m₀⟩ fearedPred.not := by
  have hcert := oars.certificate_of_frames_subset i (le_of_eq heq.symm) hm₀
  exact ⟨hcert, certificate_of_invariance ⟨N, m₀⟩ fearedPred.not _ hcert⟩

/-- **Initial Check — Counterexample Case** (`fun:prove`, `main.tex:765`): if
`𝕀(p) ∧ T(p, p') ∧ 𝔽(p')` is satisfiable, then `𝔽` is reachable from `𝕀` in at most one step. -/
theorem initCheck_sat_counterexample
    (hsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Sat) :
    ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' := by
  rcases (BoundedLIAFormula.sat_pair_iff _).mp hsat with ⟨m₀, m', hm⟩
  simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
    BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at hm
  rcases hm with ⟨⟨hinit, rfl | ⟨t, htr⟩⟩, hfeared⟩
  · exact ⟨m₀, m₀, hinit, Cslib.LTS.CanReach.refl N.toLTS m₀, hfeared⟩
  · exact ⟨m₀, m', hinit, N.reachable_of_fires ((N.toLTS_tr m₀ t m').mp htr), hfeared⟩

/-- **Initial Check — OARS Initialization** (`fun:prove`, `main.tex:765-769`): if
`𝕀(p) ∧ T(p, p') ∧ 𝔽(p')` is `unsat`, then `(F₀ = 𝕀, F₁ = ¬𝔽)` is a valid OARS of depth `1`. -/
def initOARS
    (hunsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Unsat) :
    OARS N initPred fearedPred 1 where
  frames := fun i : Fin 2 ↦ if i.val = 0 then initPred else fearedPred.not
  mono := fun i ↦ by
    have hi : i.val = 0 := by omega
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [Fin.val_castSucc, Fin.val_succ, hi, Nat.zero_add, ↓reduceIte, Nat.one_ne_zero,
      BoundedLIAFormula.models_and, BoundedLIAFormula.models_not, Classical.not_not] at h
    have h0 := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m m
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at h0
    exact h0 ⟨⟨h.1, Or.inl trivial⟩, h.2⟩
  init_le := by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [Fin.val_zero, ↓reduceIte, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_not] at h
    exact h.2 h.1
  safe := fun i ↦ by
    fin_cases i
    · rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [↓reduceIte, BoundedLIAFormula.models_and] at h
      have h0 := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m m
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
        BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at h0
      exact h0 ⟨⟨h.1, Or.inl trivial⟩, h.2⟩
    · rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [Nat.one_ne_zero, ↓reduceIte, BoundedLIAFormula.models_and,
        BoundedLIAFormula.models_not] at h
      exact h.1 h.2
  consec := fun i ↦ by
    have hi : i.val = 0 := by omega
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    have h0 := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m m'
    simp only [Fin.val_castSucc, Fin.val_succ, hi, Nat.zero_add, ↓reduceIte, Nat.one_ne_zero,
      BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      Classical.not_not] at h h0
    exact h0 h

/-- **Clause Strengthening Soundness** (`proc:generate_clause`, `main.tex:843-854`):
given a clause `cl` satisfied by `F₀` (`F₀ ∧ ¬cl` unsat) and inductive relative to `Fᵢ`
(`Fᵢ(p) ∧ cl(p) ∧ T(p, p') ∧ ¬cl(p')` unsat), conjoining `cl` to frames `F₁, …, F_{min(i+1, k)}`
preserves all four OARS invariants. -/
def strengthenFrame (oars : OARS N initPred fearedPred k) (i : Fin (k + 1)) (cl : LIAFormula P)
    (hinitCl : ((oars.frames 0).and cl.not).Unsat)
    (hrelInd :
      ((((oars.frames i).and cl).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat) :
    OARS N initPred fearedPred k where
  frames := fun j ↦ if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then (oars.frames j).and cl else oars.frames j
  mono := fun j ↦ by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    rcases h with ⟨hm1, hm2⟩
    have hcl0 : ∀ {m' : Marking P}, (oars.frames 0).models m' → cl.models m' := by
      intro m' hm'
      by_contra hnot
      have hu := (BoundedLIAFormula.unsat_iff _).mp hinitCl m'
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hu
      exact hu ⟨hm', hnot⟩
    split_ifs at hm1 hm2 with h1 h2 h2
    · rw [BoundedLIAFormula.models_and] at hm1 hm2
      exact hm2 ⟨oars.mono_models j hm1.1, hm1.2⟩
    · rw [BoundedLIAFormula.models_and] at hm1
      exact hm2 (oars.mono_models j hm1.1)
    · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      have hj0 : j.val = 0 := by omega
      have hcast0 : j.castSucc = 0 := Fin.ext hj0
      rw [BoundedLIAFormula.models_and] at hm2
      exact hm2 ⟨oars.mono_models j hm1, hcl0 (hcast0 ▸ hm1)⟩
    · exact hm2 (oars.mono_models j hm1)
  init_le := by
    simpa using oars.init_le
  safe := fun j ↦ by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and] at h
    rcases h with ⟨hm, hF⟩
    split_ifs at hm with hj
    · rw [BoundedLIAFormula.models_and] at hm
      exact oars.safe_models j hm.1 hF
    · exact oars.safe_models j hm hF
  consec := fun j ↦ by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula] at h
    rcases h with ⟨⟨hm, htr⟩, hm'not⟩
    have hcl0 : ∀ {x : Marking P}, (oars.frames 0).models x → cl.models x := by
      intro x hx
      by_contra hnot
      have hu := (BoundedLIAFormula.unsat_iff _).mp hinitCl x
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hu
      exact hu ⟨hx, hnot⟩
    have hstep_old : ∀ {x y : Marking P}, (oars.frames j.castSucc).models x →
        (x = y ∨ N.toLTS.UnlabelledTr x y) → (oars.frames j.succ).models y := by
      intro x y hx hxy
      rcases hxy with rfl | ⟨t, ht⟩
      · exact oars.mono_models j hx
      · exact oars.consec_fires j hx ((N.toLTS_tr x t y).mp ht)
    have hstep_cl : ∀ {x y : Marking P}, (oars.frames i).models x → cl.models x →
        (x = y ∨ N.toLTS.UnlabelledTr x y) → cl.models y := by
      intro x y hxi hclx hxy
      by_contra hnot
      have hu := (BoundedLIAFormula.unsat_pair_iff _).mp hrelInd x y
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula] at hu
      exact hu ⟨⟨⟨hxi, hclx⟩, hxy⟩, hnot⟩
    split_ifs at hm hm'not with h1 h2 h2
    · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      rw [BoundedLIAFormula.models_and] at hm hm'not
      have hji : j.castSucc ≤ i := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
      have hmi : (oars.frames i).models m := oars.mono_le hji hm.1
      exact hm'not ⟨hstep_old hm.1 htr, hstep_cl hmi hm.2 htr⟩
    · rw [BoundedLIAFormula.models_and] at hm
      exact hm'not (hstep_old hm.1 htr)
    · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      have hj0 : j.val = 0 := by omega
      have hcast0 : j.castSucc = 0 := Fin.ext hj0
      have hm0 : (oars.frames 0).models m := hcast0 ▸ hm
      have hmi : (oars.frames i).models m := oars.mono_le (Fin.zero_le i) hm0
      rw [BoundedLIAFormula.models_and] at hm'not
      exact hm'not ⟨hstep_old hm htr, hstep_cl hmi (hcl0 hm0) htr⟩
    · exact hm'not (hstep_old hm htr)

/-- **Frame Extension Soundness** (`fun:prove` / `fun:strengthen`, `main.tex:771-773`):
once `strengthen(k)` finishes so that `Fₖ(p) ∧ T(p, p') ∧ 𝔽(p')` is `unsat`, appending frame
`F_{k+1} = ¬𝔽` yields a valid OARS of depth `k + 1`. -/
def extendFrame (oars : OARS N initPred fearedPred k)
    (hstrong :
      (((oars.frames (Fin.last k)).onLeft.and (transFormula N).toLIA).and
        fearedPred.onRight).Unsat) :
    OARS N initPred fearedPred (k + 1) where
  frames := Fin.snoc oars.frames fearedPred.not
  mono := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [BoundedLIAFormula.unsat_iff]
      intro m h
      have h1 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
      rw [h1, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] at h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        Classical.not_not] at h
      exact oars.safe_models (Fin.last k) h.1 h.2
    · have hcs : j.castSucc.castSucc = j.castSucc.castSucc := rfl
      have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact oars.mono j
  init_le := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact oars.init_le
  safe := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
      exact h.1 h.2
    · rw [Fin.snoc_castSucc]
      exact oars.safe j
  consec := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      have hs := (BoundedLIAFormula.unsat_pair_iff _).mp hstrong m m'
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        Classical.not_not] at h hs
      exact hs h
    · have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact oars.consec j

/-- **Clause Propagation Soundness** (`proc:propagate_clauses`, `main.tex:831-841`, repaired update
`CL(F_{i+1}) ← CL(F_{i+1}) ∪ {cl}`): propagating a clause `cl` implied by `Fᵢ` and consecutive
from `Fᵢ` into `F_{i+1}` preserves all four OARS invariants. -/
def propagateClause (oars : OARS N initPred fearedPred k) (i : Fin k) (cl : LIAFormula P)
    (hmem : ((oars.frames i.castSucc).and cl.not).Unsat)
    (hconsecCl :
      (((oars.frames i.castSucc).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat) :
    OARS N initPred fearedPred k where
  frames := fun j ↦ if j = i.succ then (oars.frames j).and cl else oars.frames j
  mono := fun j ↦ by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    rcases h with ⟨hm1, hm2⟩
    have hcl_i : ∀ {x : Marking P}, (oars.frames i.castSucc).models x → cl.models x := by
      intro x hx
      by_contra hnot
      have hu := (BoundedLIAFormula.unsat_iff _).mp hmem x
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hu
      exact hu ⟨hx, hnot⟩
    split_ifs at hm1 hm2 with h1 h2 h2
    · have hval : j.castSucc.val = j.succ.val := congrArg Fin.val (h1.trans h2.symm)
      simp only [Fin.val_castSucc, Fin.val_succ] at hval
      omega
    · rw [BoundedLIAFormula.models_and] at hm1
      exact hm2 (oars.mono_models j hm1.1)
    · have hji : j = i := Fin.succ_injective k h2
      subst hji
      rw [BoundedLIAFormula.models_and] at hm2
      exact hm2 ⟨oars.mono_models j hm1, hcl_i hm1⟩
    · exact hm2 (oars.mono_models j hm1)
  init_le := by
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using oars.init_le
  safe := fun j ↦ by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and] at h
    rcases h with ⟨hm, hF⟩
    split_ifs at hm with hj
    · rw [BoundedLIAFormula.models_and] at hm
      exact oars.safe_models j hm.1 hF
    · exact oars.safe_models j hm hF
  consec := fun j ↦ by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula] at h
    rcases h with ⟨⟨hm, htr⟩, hm'not⟩
    have hstep_old : ∀ {x y : Marking P}, (oars.frames j.castSucc).models x →
        (x = y ∨ N.toLTS.UnlabelledTr x y) → (oars.frames j.succ).models y := by
      intro x y hx hxy
      rcases hxy with rfl | ⟨t, ht⟩
      · exact oars.mono_models j hx
      · exact oars.consec_fires j hx ((N.toLTS_tr x t y).mp ht)
    split_ifs at hm hm'not with h1 h2 h2
    · have hval : j.castSucc.val = j.succ.val := congrArg Fin.val (h1.trans h2.symm)
      simp only [Fin.val_castSucc, Fin.val_succ] at hval
      omega
    · rw [BoundedLIAFormula.models_and] at hm
      exact hm'not (hstep_old hm.1 htr)
    · have hji : j = i := Fin.succ_injective k h2
      subst hji
      rw [BoundedLIAFormula.models_and] at hm'not
      refine hm'not ⟨hstep_old hm htr, ?_⟩
      by_contra hnot
      have hu := (BoundedLIAFormula.unsat_pair_iff _).mp hconsecCl m m'
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula] at hu
      exact hu ⟨⟨hm, htr⟩, hnot⟩
    · exact hm'not (hstep_old hm htr)

end OARS

/-! ### CNF Clause-Set OARS (`CL(F_i)`) and Propagation Counterexample (`main.tex:735-740`) -/

/-- A CNF clause-set OARS `(F₀, CL(F₁), …, CL(Fₖ))` representing positive-level frames as clause
lists satisfying `CL(F_{i+1}) ⊆ CL(F_i)` (`main.tex:735-740`, `769`, `775`). -/
@[ext]
structure CNFOARS [Fintype P] [Fintype T]
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P) (k : ℕ) where
  /-- Clause lists `CL(F₁), …, CL(Fₖ)` for levels `1 ≤ i ≤ k`. -/
  clauses : Fin k → List (LIAFormula P)
  /-- Syntactic clause inclusion `CL(F_{i+1}) ⊆ CL(F_i)` ensuring monotonicity automatically
  (`main.tex:738-740`). -/
  clauses_anti : ∀ i : Fin (k - 1),
    ∀ cl ∈ clauses ⟨i.val + 1, by omega⟩, cl ∈ clauses ⟨i.val, by omega⟩
  /-- Initial frame safety: `𝕀 ∧ 𝔽` is `unsat`. -/
  init_safe : (initPred.and fearedPred).Unsat
  /-- Initial containment in `F₁`: `𝕀 ∧ ¬F₁` is `unsat` (when `k > 0`). -/
  init_le_one : ∀ hk : 0 < k,
    (initPred.and (BoundedLIAFormula.conjList (clauses ⟨0, hk⟩)).not).Unsat
  /-- Initial consecution from `F₀ = 𝕀` to `F₁` (when `k > 0`). -/
  init_consec : ∀ hk : 0 < k,
    ((initPred.onLeft.and (transFormula N).toLIA).and
      (BoundedLIAFormula.conjList (clauses ⟨0, hk⟩)).onRight.not).Unsat
  /-- Safety of every positive frame `Fᵢ`: `Fᵢ ∧ 𝔽` is `unsat`. -/
  safe : ∀ i : Fin k, ((BoundedLIAFormula.conjList (clauses i)).and fearedPred).Unsat
  /-- Consecution between consecutive positive frames `Fᵢ` and `F_{i+1}`. -/
  consec : ∀ i : Fin (k - 1),
    (((BoundedLIAFormula.conjList (clauses ⟨i.val, by omega⟩)).onLeft.and
      (transFormula N).toLIA).and
      (BoundedLIAFormula.conjList (clauses ⟨i.val + 1, by omega⟩)).onRight.not).Unsat

namespace CNFOARS

variable [Fintype P] [Fintype T] {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {k : ℕ}

/-- Frame predicate `Fᵢ = ⋀_{cl ∈ CL(Fᵢ)} cl` for `1 ≤ i ≤ k` (`main.tex:737`). -/
def posFrame (C : CNFOARS N initPred fearedPred k) (i : Fin k) : LIAFormula P :=
  BoundedLIAFormula.conjList (C.clauses i)

/-- Unfolding lemma for `CNFOARS.posFrame`. -/
theorem posFrame_def (C : CNFOARS N initPred fearedPred k) (i : Fin k) :
    C.posFrame i = BoundedLIAFormula.conjList (C.clauses i) := by rfl

/-- Every `CNFOARS` induces an `OARS` (`main.tex:738-740`): syntactic inclusion
`CL(F_{i+1}) ⊆ CL(F_i)` automatically implies semantic monotonicity `Fᵢ ∧ ¬F_{i+1}` unsat. -/
def toOARS (C : CNFOARS N initPred fearedPred k) : OARS N initPred fearedPred k where
  frames := Fin.cons initPred (fun i ↦ C.posFrame i)
  mono := fun i ↦ by
    have hk : 0 < k := Nat.pos_of_ne_zero (by have := i.isLt; omega)
    by_cases hi0 : i.val = 0
    · have hcs : i.castSucc = (0 : Fin (k + 1)) := Fin.ext (by simp [hi0])
      have hsc : i.succ = Fin.succ ⟨0, hk⟩ := Fin.ext (by simp [hi0])
      rw [hcs, hsc, Fin.cons_zero, Fin.cons_succ]
      exact C.init_le_one hk
    · have hcs : i.castSucc = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hsc : i.succ = Fin.succ ⟨i.val, i.isLt⟩ := Fin.ext (by simp)
      rw [hcs, hsc, Fin.cons_succ, Fin.cons_succ, BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not, posFrame,
        BoundedLIAFormula.models_conjList] at h
      refine h.2 fun cl hcl ↦ h.1 cl ?_
      have hsub := C.clauses_anti ⟨i.val - 1, by omega⟩ cl
      have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, i.isLt⟩ := Fin.ext (by simp; omega)
      exact hsub (heq1 ▸ hcl)
  init_le := by
    rw [Fin.cons_zero, BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    exact h.2 h.1
  safe := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero]
      exact C.init_safe
    · rw [Fin.cons_succ]
      exact C.safe j
  consec := fun i ↦ by
    have hk : 0 < k := Nat.pos_of_ne_zero (by have := i.isLt; omega)
    by_cases hi0 : i.val = 0
    · have hcs : i.castSucc = (0 : Fin (k + 1)) := Fin.ext (by simp [hi0])
      have hsc : i.succ = Fin.succ ⟨0, hk⟩ := Fin.ext (by simp [hi0])
      rw [hcs, hsc, Fin.cons_zero, Fin.cons_succ]
      exact C.init_consec hk
    · have hcs : i.castSucc = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hsc : i.succ = Fin.succ ⟨i.val, i.isLt⟩ := Fin.ext (by simp)
      rw [hcs, hsc, Fin.cons_succ, Fin.cons_succ]
      have hcon := C.consec ⟨i.val - 1, by omega⟩
      have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, i.isLt⟩ := Fin.ext (by simp; omega)
      simpa [posFrame, heq1] using hcon

/-- **CNF Termination Soundness** (`fun:prove`, `main.tex:775-776`): if `CL(Fᵢ) = CL(F_{i+1})` for
some `1 ≤ i < k`, then `Fᵢ` is a Certificate of Invariance and `ℙ = ¬𝔽` is an invariant on
`(N, m₀)` for every `m₀ ⊨ 𝕀`. -/
theorem certificate_of_clauses_eq (C : CNFOARS N initPred fearedPred k)
    (i : Fin (k - 1))
    (heq : C.clauses ⟨i.val, by omega⟩ = C.clauses ⟨i.val + 1, by omega⟩)
    {m₀ : Marking P} (hm₀ : initPred.models m₀) :
    IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not (C.posFrame ⟨i.val, by omega⟩) ∧
      IsInvariant ⟨N, m₀⟩ fearedPred.not := by
  let idx : Fin k := ⟨i.val + 1, by omega⟩
  have h1 : idx.castSucc = (⟨i.val, by omega⟩ : Fin k).succ := Fin.ext rfl
  have h2 : idx.succ = (⟨i.val + 1, by omega⟩ : Fin k).succ := Fin.ext rfl
  have hsem : (C.toOARS.frames idx.castSucc).sem = (C.toOARS.frames idx.succ).sem := by
    simp only [toOARS, h1, h2, Fin.cons_succ, posFrame, heq]
  have hcert := C.toOARS.certificate_of_eq_frames idx hsem hm₀
  have hf : C.toOARS.frames idx.castSucc = C.posFrame ⟨i.val, by omega⟩ := by
    simp only [toOARS, h1, Fin.cons_succ]
  rw [hf] at hcert
  exact hcert

/-- **Repaired Clause Propagation on CNF Frames** (`proc:propagate_clauses`, `main.tex:831-841`):
adding a consecutive clause `cl ∈ CL(Fᵢ)` to `CL(F_{i+1})` (i.e. `CL(F_{i+1}) ← CL(F_{i+1}) ∪ {cl}`)
preserves `CL(F_{j+1}) ⊆ CL(F_j)` and all OARS invariants. -/
def propagateClause (C : CNFOARS N initPred fearedPred k) (i : Fin (k - 1)) (cl : LIAFormula P)
    (hmem : cl ∈ C.clauses ⟨i.val, by omega⟩)
    (hconsecCl :
      (((C.posFrame ⟨i.val, by omega⟩).onLeft.and (transFormula N).toLIA).and
        cl.onRight.not).Unsat) :
    CNFOARS N initPred fearedPred k where
  clauses := fun j ↦ if j.val = i.val + 1 then cl :: C.clauses j else C.clauses j
  clauses_anti := fun j c hc ↦ by
    by_cases hj1 : j.val + 1 = i.val + 1
    · have hj_eq : j.val = i.val := by omega
      have hj_ne : j.val ≠ i.val + 1 := by omega
      simp only [hj1, ↓reduceIte, hj_ne, List.mem_cons] at hc ⊢
      rcases hc with rfl | hc
      · have hfin : (⟨j.val, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ := Fin.ext hj_eq
        exact hfin ▸ hmem
      · exact C.clauses_anti j c (by simpa [hj1] using hc)
    · simp only [hj1, ↓reduceIte] at hc
      split_ifs with hj0
      · exact List.mem_cons_of_mem cl (C.clauses_anti j c hc)
      · exact C.clauses_anti j c hc
  init_safe := C.init_safe
  init_le_one := fun hk ↦ by
    have h0ne : (0 : ℕ) ≠ i.val + 1 := by omega
    simpa [h0ne] using C.init_le_one hk
  init_consec := fun hk ↦ by
    have h0ne : (0 : ℕ) ≠ i.val + 1 := by omega
    simpa [h0ne] using C.init_consec hk
  safe := fun j ↦ by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and] at h
    rcases h with ⟨hm, hF⟩
    split_ifs at hm with hj
    · simp only [BoundedLIAFormula.models_conjList, List.mem_cons, forall_eq_or_imp] at hm
      have hold := (BoundedLIAFormula.unsat_iff _).mp (C.safe j) m
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_conjList] at hold
      exact hold ⟨hm.2, hF⟩
    · have hold := (BoundedLIAFormula.unsat_iff _).mp (C.safe j) m
      rw [BoundedLIAFormula.models_and] at hold
      exact hold ⟨hm, hF⟩
  consec := fun j ↦ by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight] at h
    rcases h with ⟨⟨hm, htr⟩, hm'not⟩
    have hold := (BoundedLIAFormula.unsat_pair_iff _).mp (C.consec j) m m'
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight] at hold
    by_cases hj1 : j.val + 1 = i.val + 1
    · have hj_eq : j.val = i.val := by omega
      have hj_ne : j.val ≠ i.val + 1 := by omega
      simp only [hj1, ↓reduceIte, hj_ne] at hm hm'not
      simp only [BoundedLIAFormula.models_conjList, List.mem_cons, forall_eq_or_imp] at hm'not
      refine hm'not ⟨?_, ?_⟩
      · by_contra hnotcl
        have hc := (BoundedLIAFormula.unsat_pair_iff _).mp hconsecCl m m'
        simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
          BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight, posFrame] at hc
        have hfin : (⟨j.val, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ := Fin.ext hj_eq
        exact hc ⟨⟨hfin ▸ hm, htr⟩, hnotcl⟩
      · by_contra hnotold
        rw [← BoundedLIAFormula.models_conjList] at hnotold
        have hfin : (⟨i.val + 1, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := Fin.ext hj1.symm
        exact hold ⟨⟨hm, htr⟩, hfin ▸ hnotold⟩
    · simp only [hj1, ↓reduceIte] at hm'not
      split_ifs at hm with hj0
      · simp only [BoundedLIAFormula.models_conjList, List.mem_cons, forall_eq_or_imp] at hm
        have hm_old : (BoundedLIAFormula.conjList (C.clauses ⟨j.val, by omega⟩)).models m :=
          (BoundedLIAFormula.models_conjList _ _).mpr hm.2
        exact hold ⟨⟨hm_old, htr⟩, hm'not⟩
      · exact hold ⟨⟨hm, htr⟩, hm'not⟩

end CNFOARS

/-- Counterexample showing that the literal line 838 update `CL(F_{i+1}) ← CL(F_i) ∪ {cl}` in
Procedure `propagateClauses` (`proc:propagate_clauses`, `main.tex:838`) can violate OARS
consecution by copying a non-consecutive clause from `CL(F_i)` into `CL(F_{i+1})`. -/
theorem propagateClauses_literal_overwrite_counterexample :
    ∃ (N : PetriNet Unit Unit) (initPred fearedPred : LIAFormula Unit)
      (C : CNFOARS N initPred fearedPred 2) (cl : LIAFormula Unit),
      cl ∈ C.clauses ⟨0, by omega⟩ ∧
      (((C.posFrame ⟨0, by omega⟩).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat ∧
      ¬(((C.posFrame ⟨0, by omega⟩).onLeft.and (transFormula N).toLIA).and
        (BoundedLIAFormula.conjList (cl :: C.clauses ⟨0, by omega⟩)).onRight.not).Unsat := by
  let N : PetriNet Unit Unit := { pre := fun _ _ ↦ 0, post := fun _ _ ↦ 1 }
  let initPred : LIAFormula Unit := (QFLIAFormula.atom .eq (.var ()) (.const 0)).toLIA
  let fearedPred : LIAFormula Unit := (QFLIAFormula.atom .ge (.var ()) (.const 10)).toLIA
  let clBad : LIAFormula Unit := (QFLIAFormula.atom .le (.var ()) (.const 1)).toLIA
  let clGood : LIAFormula Unit := (QFLIAFormula.atom .le (.var ()) (.const 5)).toLIA
  let C : CNFOARS N initPred fearedPred 2 := {
    clauses := fun i : Fin 2 ↦ if i.val = 0 then [clBad, clGood] else [clGood]
    clauses_anti := fun i c hc ↦ by
      have hi : i.val = 0 := by omega
      simp only [hi, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc ⊢
      exact Or.inr hc
    init_safe := by
      rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, initPred, fearedPred,
        BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom, LinearExpr.eval_var,
        LinearExpr.eval_const, RelOp.eval_eq, RelOp.eval_ge] at h
      omega
    init_le_one := fun _ ↦ by
      rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [↓reduceIte, BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        initPred, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom, LinearExpr.eval_var,
        LinearExpr.eval_const, RelOp.eval_eq, BoundedLIAFormula.models_conjList] at h
      refine h.2 fun c hc ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp only [clBad, clGood, BoundedLIAFormula.models_toLIA,
        QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] <;>
        omega
    init_consec := fun _ ↦ by
      rw [BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      simp only [↓reduceIte, BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula,
        BoundedLIAFormula.models_conjList] at h
      rcases h with ⟨⟨hm, rfl | ⟨t, htr⟩⟩, hnot⟩
      · simp only [initPred, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at hm
        refine hnot fun c hc ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [clBad, clGood, BoundedLIAFormula.models_toLIA,
          QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] <;>
          omega
      · have hf := (N.fires_iff m t m').mp ((N.toLTS_tr m t m').mp htr)
        have hstep := hf.2 ()
        simp only [N, Nat.sub_zero] at hstep
        simp only [initPred, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at hm
        refine hnot fun c hc ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [clBad, clGood, BoundedLIAFormula.models_toLIA,
          QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] <;>
          omega
    safe := fun i ↦ by
      fin_cases i
      · rw [BoundedLIAFormula.unsat_iff]
        intro m h
        simp only [↓reduceIte, BoundedLIAFormula.models_and,
          BoundedLIAFormula.models_conjList] at h
        have hgood := h.1 clGood (by simp)
        simp only [fearedPred, clGood, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_ge, RelOp.eval_le] at h hgood
        omega
      · rw [BoundedLIAFormula.unsat_iff]
        intro m h
        simp only [Nat.one_ne_zero, ↓reduceIte,
          BoundedLIAFormula.models_and, BoundedLIAFormula.models_conjList] at h
        have hgood := h.1 clGood (by simp)
        simp only [fearedPred, clGood, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_ge, RelOp.eval_le] at h hgood
        omega
    consec := fun i ↦ by
      have hi : i.val = 0 := by omega
      rw [BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      simp only [hi, Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, BoundedLIAFormula.models_and,
        BoundedLIAFormula.models_not, BoundedLIAFormula.models_onLeft,
        BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula,
        BoundedLIAFormula.models_conjList] at h
      rcases h with ⟨⟨hm, rfl | ⟨t, htr⟩⟩, hnot⟩
      · refine hnot fun c hc ↦ ?_
        simp only [List.mem_singleton] at hc
        subst hc
        exact hm clGood (by simp)
      · have hf := (N.fires_iff m t m').mp ((N.toLTS_tr m t m').mp htr)
        have hstep := hf.2 ()
        simp only [N, Nat.sub_zero] at hstep
        have hmBad := hm clBad (by simp)
        simp only [clBad, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] at hmBad
        refine hnot fun c hc ↦ ?_
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [clGood, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
          LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le]
        omega
  }
  refine ⟨N, initPred, fearedPred, C, clGood, by simp [C], ?_, ?_⟩
  · rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula, CNFOARS.posFrame, C, ↓reduceIte,
      BoundedLIAFormula.models_conjList] at h
    rcases h with ⟨⟨hm, rfl | ⟨t, htr⟩⟩, hnot⟩
    · exact hnot (hm clGood (by simp))
    · have hf := (N.fires_iff m t m').mp ((N.toLTS_tr m t m').mp htr)
      have hstep := hf.2 ()
      simp only [N, Nat.sub_zero] at hstep
      have hmBad := hm clBad (by simp)
      simp only [clBad, clGood, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] at hmBad hnot
      omega
  · rw [BoundedLIAFormula.unsat_pair_iff]
    push Not
    refine ⟨fun _ ↦ 1, fun _ ↦ 2, ?_⟩
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula, CNFOARS.posFrame, C, ↓reduceIte,
      BoundedLIAFormula.models_conjList]
    refine ⟨⟨?_, Or.inr ⟨(), (N.toLTS_tr _ () _).mpr
      ((N.fires_iff _ () _).mpr ⟨(N.isEnabled_iff () _).mpr fun _ ↦ Nat.zero_le _,
        fun _ ↦ rfl⟩)⟩⟩, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [clBad, clGood]
    · intro h
      have hbad := h clBad (by simp)
      simp only [clBad, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_le] at hbad
      omega

/-! ### Proof-Obligation Soundness and Abstract PDR Soundness (`main.tex:757-932`) -/

/-- Proof-obligation invariant: every model of `s` can reach some feared marking in `𝔽`. -/
def ReachesFeared (N : PetriNet P T) (fearedPred s : LIAFormula P) : Prop :=
  ∀ m : Marking P, s.models m → ∃ m', N.Reachable m m' ∧ fearedPred.models m'

/-- Semantic characterization of `ReachesFeared`. -/
theorem reachesFeared_iff (N : PetriNet P T) (fearedPred s : LIAFormula P) :
    ReachesFeared N fearedPred s ↔
      ∀ m : Marking P, s.models m → ∃ m', N.Reachable m m' ∧ fearedPred.models m' := by rfl

/-- `𝔽` trivially reaches `𝔽` in zero steps. -/
theorem reachesFeared_self (N : PetriNet P T) (fearedPred : LIAFormula P) :
    ReachesFeared N fearedPred fearedPred :=
  fun m hm ↦ ⟨m, Cslib.LTS.CanReach.refl N.toLTS m, hm⟩

/-- Any valid generalization of `(m, σ, s)` inherits the `ReachesFeared` invariant
(`fun:strengthen`, `proc:push_generalization`, `main.tex:816`, `911-912`). -/
theorem reachesFeared_of_isGeneralization {N : PetriNet P T} {fearedPred s G : LIAFormula P}
    {m : Marking P} {σ : List T}
    (hs : ReachesFeared N fearedPred s) (hgen : IsGeneralization N m σ s G) :
    ReachesFeared N fearedPred G := by
  intro m₁ hm₁
  rcases ((isGeneralization_iff N m σ s G).mp hgen).2 m₁ hm₁ with ⟨m₂, hreach₁, hsm₂⟩
  rcases hs m₂ hsm₂ with ⟨m₃, hreach₂, hfm₃⟩
  exact ⟨m₃, N.reachable_trans hreach₁ hreach₂, hfm₃⟩

/-- Counterexample soundness (`fun:inductively_generalize`, `main.tex:868-872`, `888`):
if a proof obligation `s` satisfies `ReachesFeared N 𝔽 s` and `𝕀(p) ∧ T(p, p') ∧ s(p')` is
satisfiable, then `𝔽` is reachable from `𝕀`. -/
theorem counterexample_of_reachesFeared_init [Fintype P] [Fintype T]
    {N : PetriNet P T} {initPred fearedPred s : LIAFormula P}
    (hs : ReachesFeared N fearedPred s)
    (hsat : ((initPred.onLeft.and (transFormula N).toLIA).and s.onRight).Sat) :
    ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' := by
  rcases (BoundedLIAFormula.sat_pair_iff _).mp hsat with ⟨m₀, m₁, hm⟩
  simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
    BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at hm
  rcases hm with ⟨⟨hinit, rfl | ⟨t, htr⟩⟩, hsm₁⟩
  · rcases hs m₀ hsm₁ with ⟨m', hreach, hfeared⟩
    exact ⟨m₀, m', hinit, hreach, hfeared⟩
  · rcases hs m₁ hsm₁ with ⟨m', hreach, hfeared⟩
    exact ⟨m₀, m', hinit,
      N.reachable_trans (N.reachable_of_fires ((N.toLTS_tr m₀ t m₁).mp htr)) hreach, hfeared⟩

/-- Pure-data state of the abstract PDR procedure (`main.tex:757-920`). -/
inductive PDRState (P : Type u) : Type u
  /-- Initial state before the base check `𝕀(p) ∧ T(p, p') ∧ 𝔽(p')`. -/
  | start
  /-- Active state holding depth `k`, frames `F₀, …, Fₖ`, and proof obligations `obs`. -/
  | running (k : ℕ) (frames : Fin (k + 1) → LIAFormula P) (obs : List (LIAFormula P))
  /-- Terminated with an invariant certificate `R` (`prove` returns `⊤`). -/
  | proved (R : LIAFormula P)
  /-- Terminated with a counterexample (`prove` returns `⊥`). -/
  | refuted

/-- Single operational transition of the abstract PDR algorithm (`fun:prove`, `fun:strengthen`,
`proc:propagate_clauses`, `proc:generate_clause`, `fun:inductively_generalize`,
`proc:push_generalization`, `main.tex:757-920`). -/
inductive PDRStep [Fintype P] [Fintype T]
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P) :
    PDRState P → PDRState P → Prop
  /-- Line 1 of `prove` (`main.tex:765`): base counterexample found. -/
  | initRefute
      (hsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Sat) :
      PDRStep N initPred fearedPred .start .refuted
  /-- Line 2 of `prove` (`main.tex:769`): base check unsat, initialize `F₀ = 𝕀, F₁ = ¬𝔽`. -/
  | initStart
      (hunsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Unsat) :
      PDRStep N initPred fearedPred .start
        (.running 1 (fun i : Fin 2 ↦ if i.val = 0 then initPred else fearedPred.not) [])
  /-- Witness generalization in `strengthen` / `pushGeneralization` using any sound generalization
  (in particular Lemma 2 (G1), (G2), or (G3)). -/
  | addObligation {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      {target G : LIAFormula P} {m : Marking P} {σ : List T}
      (htarget : target = fearedPred ∨ target ∈ obs)
      (hgen : IsGeneralization N m σ target G) :
      PDRStep N initPred fearedPred (.running k frames obs) (.running k frames (G :: obs))
  /-- Clause strengthening (`proc:generate_clause`, `main.tex:843-854`). -/
  | strengthen {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      (i : Fin (k + 1)) (cl : LIAFormula P)
      (hinitCl : ((frames 0).and cl.not).Unsat)
      (hrelInd :
        ((((frames i).and cl).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat) :
      PDRStep N initPred fearedPred (.running k frames obs)
        (.running k
          (fun j ↦ if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then (frames j).and cl else frames j) obs)
  /-- Opening frame `F_{k+1} = ¬𝔽` after `strengthen(k)` succeeds (`main.tex:771-773`). -/
  | extend {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      (hstrong :
        (((frames (Fin.last k)).onLeft.and (transFormula N).toLIA).and
          fearedPred.onRight).Unsat) :
      PDRStep N initPred fearedPred (.running k frames obs)
        (.running (k + 1) (Fin.snoc frames fearedPred.not) obs)
  /-- Clause propagation (`proc:propagate_clauses`, repaired update, `main.tex:831-841`). -/
  | propagate {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      (i : Fin k) (cl : LIAFormula P)
      (hmem : ((frames i.castSucc).and cl.not).Unsat)
      (hconsecCl :
        (((frames i.castSucc).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat) :
      PDRStep N initPred fearedPred (.running k frames obs)
        (.running k (fun j ↦ if j = i.succ then (frames j).and cl else frames j) obs)
  /-- Frame convergence in `prove` (`main.tex:751-753`, `775-776`): return certificate `Fᵢ`. -/
  | concludeProved {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      (i : Fin k) (hsub : (frames i.succ).sem ⊆ (frames i.castSucc).sem) :
      PDRStep N initPred fearedPred (.running k frames obs) (.proved (frames i.castSucc))
  /-- Counterexample detection in `inductivelyGeneralize` (`main.tex:868-872`, `888`). -/
  | concludeRefuted {k : ℕ} {frames : Fin (k + 1) → LIAFormula P} {obs : List (LIAFormula P)}
      {s : LIAFormula P} (hs : s ∈ obs)
      (hsat : (((frames 0).onLeft.and (transFormula N).toLIA).and s.onRight).Sat) :
      PDRStep N initPred fearedPred (.running k frames obs) .refuted

/-- Inductive soundness invariant maintained across every execution of `PDRStep`. -/
private def PDRValid [Fintype P] [Fintype T]
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P) : PDRState P → Prop
  | .start => True
  | .running k frames obs =>
      (∃ oars : OARS N initPred fearedPred k, oars.frames = frames ∧ frames 0 = initPred) ∧
      ∀ s ∈ obs, ReachesFeared N fearedPred s
  | .proved R =>
      ∀ m₀ : Marking P, initPred.models m₀ →
        IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not R
  | .refuted =>
      ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m'

private theorem pdrValid_step [Fintype P] [Fintype T]
    {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {st₁ st₂ : PDRState P}
    (hvalid : PDRValid N initPred fearedPred st₁)
    (hstep : PDRStep N initPred fearedPred st₁ st₂) :
    PDRValid N initPred fearedPred st₂ := by
  cases hstep with
  | initRefute hsat =>
    exact OARS.initCheck_sat_counterexample hsat
  | initStart hunsat =>
    exact ⟨⟨OARS.initOARS hunsat, rfl, rfl⟩, fun _ h ↦ by simp at h⟩
  | addObligation htarget hgen =>
    rcases hvalid with ⟨hoars, hobs⟩
    refine ⟨hoars, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hmem
    · rcases htarget with heq | ht
      · rw [heq] at hgen
        exact reachesFeared_of_isGeneralization (reachesFeared_self N fearedPred) hgen
      · exact reachesFeared_of_isGeneralization (hobs _ ht) hgen
    · exact hobs s hmem
  | strengthen i cl hinitCl hrelInd =>
    rcases hvalid with ⟨⟨oars, rfl, h0⟩, hobs⟩
    refine ⟨⟨oars.strengthenFrame i cl hinitCl hrelInd, rfl, ?_⟩, hobs⟩
    simpa [OARS.strengthenFrame] using h0
  | @extend k _ _ hstrong =>
    rcases hvalid with ⟨⟨oars, rfl, h0⟩, hobs⟩
    refine ⟨⟨oars.extendFrame hstrong, rfl, ?_⟩, hobs⟩
    have hz : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [hz, Fin.snoc_castSucc (α := fun _ ↦ LIAFormula P)]
    exact h0
  | @propagate k _ _ i cl hmem hconsecCl =>
    rcases hvalid with ⟨⟨oars, rfl, h0⟩, hobs⟩
    refine ⟨⟨oars.propagateClause i cl hmem hconsecCl, rfl, ?_⟩, hobs⟩
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [OARS.propagateClause, hne] using h0
  | concludeProved i hsub =>
    rcases hvalid with ⟨⟨oars, rfl, _⟩, _⟩
    intro m₀ hm₀
    exact oars.certificate_of_frames_subset i hsub hm₀
  | concludeRefuted hs hsat =>
    rcases hvalid with ⟨⟨_, _, h0⟩, hobs⟩
    rw [h0] at hsat
    exact counterexample_of_reachesFeared_init (hobs _ hs) hsat

private theorem pdrValid_of_run [Fintype P] [Fintype T]
    {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {st : PDRState P}
    (hrun : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start st) :
    PDRValid N initPred fearedPred st := by
  induction hrun with
  | refl => trivial
  | tail _ hstep ih => exact pdrValid_step ih hstep

/-- **End-to-End Soundness of PDR (Invariant Case)** (`main.tex:751-755`, `763`):
if the abstract PDR procedure terminates in `.proved R`, then `R` is a Certificate of Invariance
for `ℙ = ¬𝔽` on `(N, m₀)` and `ℙ` is an invariant on `(N, m₀)` for every `m₀ ⊨ 𝕀`. -/
theorem pdr_sound_proved [Fintype P] [Fintype T]
    {N : PetriNet P T} {initPred fearedPred R : LIAFormula P}
    (hrun : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start (.proved R))
    {m₀ : Marking P} (hm₀ : initPred.models m₀) :
    IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not R ∧ IsInvariant ⟨N, m₀⟩ fearedPred.not := by
  have hcert := pdrValid_of_run hrun m₀ hm₀
  exact ⟨hcert, certificate_of_invariance ⟨N, m₀⟩ fearedPred.not R hcert⟩

/-- **End-to-End Soundness of PDR (Counterexample Case)** (`main.tex:753-755`, `763`, `868-872`):
if the abstract PDR procedure terminates in `.refuted`, then there exists a reachable feared marking
from `𝕀`. -/
theorem pdr_sound_refuted [Fintype P] [Fintype T]
    {N : PetriNet P T} {initPred fearedPred : LIAFormula P}
    (hrun : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) :
    ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' :=
  pdrValid_of_run hrun

/-! ### Coverability Completeness via Dickson's Lemma and Finite-State Completeness
(`main.tex:956-962`) -/

/-- **Finite-Basis Property of Upward-Closed Marking Sets (Dickson's Lemma)**:
every upward-closed set `U ⊆ ℕ^P` over a finite set of places `P` has a finite basis `B` such that
`U = ⋃_{b ∈ B} { m | b ≤ m }`, proved from Mathlib's `Pi.wellQuasiOrderedLE`. -/
theorem exists_finite_basis_of_isUpperSet [Finite P] {U : Set (Marking P)} (hU : IsUpperSet U) :
    ∃ B : Finset (Marking P),
      (∀ b ∈ B, b ∈ U) ∧ ∀ m : Marking P, m ∈ U ↔ ∃ b ∈ B, b ≤ m := by
  classical
  let M : Set (Marking P) := { m ∈ U | ∀ m' ∈ U, m' ≤ m → m' = m }
  have hanti : IsAntichain (· ≤ ·) M := by
    intro a ha b hb hab hle
    exact hab (hb.2 a ha.1 hle)
  have hMfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  refine ⟨hMfin.toFinset, fun b hb ↦ (hMfin.mem_toFinset.mp hb).1, fun m ↦ ⟨fun hmU ↦ ?_, ?_⟩⟩
  · let S : Set (Marking P) := { x ∈ U | x ≤ m }
    have hSne : S.Nonempty := ⟨m, hmU, le_rfl⟩
    let b := WellFounded.min (wellFounded_lt (α := Marking P)) S hSne
    have hbS : b ∈ S := WellFounded.min_mem (wellFounded_lt (α := Marking P)) S hSne
    have hbM : b ∈ M := by
      refine ⟨hbS.1, fun m' hm'U hm'le ↦ ?_⟩
      by_contra hne
      have hlt : m' < b := lt_of_le_of_ne hm'le hne
      have hm'S : m' ∈ S := ⟨hm'U, le_trans hm'le hbS.2⟩
      exact WellFounded.not_lt_min (wellFounded_lt (α := Marking P)) S hm'S hlt
    exact ⟨b, hMfin.mem_toFinset.mpr hbM, hbS.2⟩
  · rintro ⟨b, hb, hle⟩
    exact hU hle (hMfin.mem_toFinset.mp hb).1

/-- One-step backward predecessor set `Pre_N(U) = { m | ∃ t m', m -[t]-> m' ∧ m' ∈ U }`. -/
def backwardPre (N : PetriNet P T) (U : Set (Marking P)) : Set (Marking P) :=
  { m | ∃ t m', N.Fires m t m' ∧ m' ∈ U }

/-- Membership characterization of `backwardPre`. -/
theorem mem_backwardPre_iff (N : PetriNet P T) (U : Set (Marking P)) (m : Marking P) :
    m ∈ backwardPre N U ↔ ∃ t m', N.Fires m t m' ∧ m' ∈ U := by rfl

/-- By monotonicity (H1), `Pre_N(U)` is upward-closed whenever `U` is upward-closed. -/
theorem isUpperSet_backwardPre (N : PetriNet P T) {U : Set (Marking P)} (hU : IsUpperSet U) :
    IsUpperSet (backwardPre N U) := by
  intro m₁ m₂ hle hm₁
  rcases hm₁ with ⟨t, m₁', hfires, hm₁'U⟩
  let d : Marking P := fun p ↦ m₂ p - m₁ p
  have hm₂_eq : m₂ = m₁ + d := by
    ext p
    have hp : m₁ p ≤ m₂ p := hle p
    simp only [Pi.add_apply, d]
    omega
  refine ⟨t, m₁' + d, hm₂_eq ▸ PetriNet.fires_add d hfires,
    hU (fun p ↦ Nat.le_add_right (m₁' p) (d p)) hm₁'U⟩

/-- Cumulative `n`-step backward reachability set `Uₙ` from `U`. -/
def backwardIter (N : PetriNet P T) (U : Set (Marking P)) : ℕ → Set (Marking P)
  | 0 => U
  | n + 1 => backwardIter N U n ∪ backwardPre N (backwardIter N U n)

/-- Base case of `backwardIter`. -/
@[simp]
theorem backwardIter_zero (N : PetriNet P T) (U : Set (Marking P)) :
    backwardIter N U 0 = U := by rfl

/-- Recursive step of `backwardIter`. -/
@[simp]
theorem backwardIter_succ (N : PetriNet P T) (U : Set (Marking P)) (n : ℕ) :
    backwardIter N U (n + 1) = backwardIter N U n ∪ backwardPre N (backwardIter N U n) := by rfl

theorem backwardIter_mono (N : PetriNet P T) (U : Set (Marking P)) {j k : ℕ} (hjk : j ≤ k) :
    backwardIter N U j ⊆ backwardIter N U k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    intro m hm
    change m ∈ backwardIter N U (j + d) ∪ backwardPre N (backwardIter N U (j + d))
    exact Or.inl (ih hm)

theorem isUpperSet_backwardIter (N : PetriNet P T) {U : Set (Marking P)} (hU : IsUpperSet U)
    (n : ℕ) : IsUpperSet (backwardIter N U n) := by
  induction n with
  | zero => exact hU
  | succ n ih => exact ih.union (isUpperSet_backwardPre N ih)

/-- **Stabilization of Backward Coverability (Dickson's Lemma)**:
for any upward-closed `U ⊆ ℕ^P` over finite `P`, the ascending chain `backwardIter N U n`
stabilizes at a finite index `K`. -/
theorem backwardIter_stabilizes [Finite P] (N : PetriNet P T) {U : Set (Marking P)}
    (hU : IsUpperSet U) :
    ∃ K : ℕ, backwardIter N U (K + 1) = backwardIter N U K := by
  classical
  by_contra hno
  push Not at hno
  have hstrict : ∀ k, ∃ m, m ∈ backwardIter N U (k + 1) ∧ m ∉ backwardIter N U k := by
    intro k
    by_contra hsub
    push Not at hsub
    exact hno k (Set.Subset.antisymm hsub (fun _ hm ↦ Or.inl hm))
  choose f hf_in hf_out using hstrict
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Marking P)) f
  have hfi_j : f i ∈ backwardIter N U j :=
    backwardIter_mono N U (Nat.succ_le_of_lt hij) (hf_in i)
  have hfj_j : f j ∈ backwardIter N U j := isUpperSet_backwardIter N hU j hle hfi_j
  exact hf_out j hfj_j

/-- Characterization of the stabilized backward iteration: `m ∈ backwardIter N U K` iff `m` can
reach `U`. -/
theorem mem_backwardIter_stabilized_iff {N : PetriNet P T} {U : Set (Marking P)} {K : ℕ}
    (hstab : backwardIter N U (K + 1) = backwardIter N U K) (m : Marking P) :
    m ∈ backwardIter N U K ↔ ∃ m' ∈ U, N.Reachable m m' := by
  constructor
  · have haux : ∀ n m, m ∈ backwardIter N U n → ∃ m' ∈ U, N.Reachable m m' := by
      intro n
      induction n with
      | zero =>
        intro m hm
        exact ⟨m, hm, Cslib.LTS.CanReach.refl N.toLTS m⟩
      | succ n ih =>
        intro m hm
        rcases hm with hm | ⟨t, m₁, hfires, hm₁⟩
        · exact ih m hm
        · rcases ih m₁ hm₁ with ⟨m', hm'U, hreach⟩
          exact ⟨m', hm'U, N.reachable_trans (N.reachable_of_fires hfires) hreach⟩
    exact haux K m
  · rintro ⟨m', hm'U, σ, hσ⟩
    induction hσ with
    | refl =>
      exact backwardIter_mono N U (Nat.zero_le K) hm'U
    | @stepL m₁ t m₂ τ m₃ htr _ ih =>
      have hm₂ : m₂ ∈ backwardIter N U K := ih hm'U
      have hm₁ : m₁ ∈ backwardIter N U (K + 1) :=
        Or.inr ⟨t, m₂, (N.toLTS_tr m₁ t m₂).mp htr, hm₂⟩
      rwa [hstab] at hm₁

/-- **Completeness for Monotonic Feared Predicates (Coverability)** (`main.tex:956-960`):
when `𝔽` is monotonic, `ℙ = ¬𝔽` is an invariant on `(N, m₀)` **if and only if** there exists a
finite set of markings `B` such that the QF-LIA CNF formula `⋀_{b ∈ B} ¬GEQ_b` is a Certificate
of Invariance for `ℙ` on `(N, m₀)`. -/
theorem coverability_qfLIA_certificate_iff [Fintype P] [Fintype T]
    (M : MarkedPetriNet P T) {F : LIAFormula P} (hmono : IsMonotonic F) :
    IsInvariant M F.not ↔
      ∃ B : Finset (Marking P),
        IsCertificateOfInvariance M F.not
          (QFLIAFormula.conjList (B.toList.map fun b ↦ (geqFormula b).not)).toLIA := by
  constructor
  · intro hinv
    have hupper : IsUpperSet F.sem := (isMonotonic_iff_isUpperSet F).mp hmono
    obtain ⟨K, hstab⟩ := backwardIter_stabilizes M.net hupper
    let Ustar : Set (Marking P) := backwardIter M.net F.sem K
    have hUstar_up : IsUpperSet Ustar := isUpperSet_backwardIter M.net hupper K
    obtain ⟨B, hBU, hBchar⟩ := exists_finite_basis_of_isUpperSet hUstar_up
    let R : LIAFormula P :=
      (QFLIAFormula.conjList (B.toList.map fun b ↦ (geqFormula b).not)).toLIA
    have hRmod : ∀ m, R.models m ↔ m ∉ Ustar := by
      intro m
      simp only [R, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_conjList]
      rw [hBchar m]
      constructor
      · rintro h ⟨b, hb, hle⟩
        have hmem : (geqFormula b).not ∈ B.toList.map fun b ↦ (geqFormula b).not :=
          List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩
        have hnb := h _ hmem
        simp only [QFLIAFormula.models_not, models_geqFormula] at hnb
        exact hnb hle
      · intro hnot φ hφ
        rcases List.mem_map.mp hφ with ⟨b, hb, rfl⟩
        simp only [QFLIAFormula.models_not, models_geqFormula]
        intro hle
        exact hnot ⟨b, Finset.mem_toList.mp hb, hle⟩
    refine ⟨B, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hRmod]
      intro hmem
      rcases (mem_backwardIter_stabilized_iff hstab M.init).mp hmem with ⟨m', hm'F, hreach⟩
      have hnotF := (isInvariant_iff M F.not).mp hinv m' ((M.mem_reachableSet_iff m').mpr hreach)
      rw [BoundedLIAFormula.models_not] at hnotF
      exact hnotF ((BoundedLIAFormula.mem_sem_iff F m').mp hm'F)
    · rw [← isInductive_iff_unsat, isInductive_iff_step]
      intro m t m' hfires hmR
      rw [hRmod] at hmR ⊢
      intro hm'U
      have hmU : m ∈ backwardIter M.net F.sem (K + 1) := Or.inr ⟨t, m', hfires, hm'U⟩
      rw [hstab] at hmU
      exact hmR hmU
    · rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        Classical.not_not] at h
      have hm_not : m ∉ Ustar := (hRmod m).mp h.1
      have hm_in : m ∈ Ustar :=
        backwardIter_mono M.net F.sem (Nat.zero_le K)
          ((BoundedLIAFormula.mem_sem_iff F m).mpr h.2)
      exact hm_not hm_in
  · rintro ⟨B, hcert⟩
    exact certificate_of_invariance M F.not _ hcert

/-- Every bounded marked Petri net over finitely many places has a finite reachable state space
(`main.tex:380-383`, `960-961`). -/
theorem bounded_reachableSet_finite [Finite P] {M : MarkedPetriNet P T}
    (hbdd : M.IsBounded) : M.reachableSet.Finite := by
  rcases M.isBounded_iff.mp hbdd with ⟨k, hk⟩
  have hsub : M.reachableSet ⊆ Set.pi Set.univ (fun _ : P ↦ Set.Iic k) := by
    intro m hm p _
    exact hk m hm p
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic k).subset hsub

/-- **Completeness for Bounded Nets (Finite State Space)** (`main.tex:960-961`):
if `(N, m₀)` is bounded, then any linear predicate `F` is an invariant on `(N, m₀)` **if and only
if** it admits a QF-LIA Certificate of Invariance. -/
theorem bounded_qfLIA_certificate_iff [Fintype P] [Fintype T]
    {M : MarkedPetriNet P T} (hbdd : M.IsBounded) (F : LIAFormula P) :
    IsInvariant M F ↔ ∃ R : QFLIAFormula P, IsCertificateOfInvariance M F R.toLIA := by
  constructor
  · intro hinv
    have hfin : M.reachableSet.Finite := bounded_reachableSet_finite hbdd
    let R : QFLIAFormula P :=
      QFLIAFormula.disjList (hfin.toFinset.toList.map eqMarkingFormula)
    have hRmod : ∀ m, R.toLIA.models m ↔ m ∈ M.reachableSet := by
      intro m
      rw [BoundedLIAFormula.models_toLIA]
      unfold R
      rw [QFLIAFormula.models_disjList]
      constructor
      · rintro ⟨φ, hφ, hmod⟩
        rcases List.mem_map.mp hφ with ⟨m', hm', rfl⟩
        have heq : m = m' := (models_eqMarkingFormula m' m).mp hmod
        exact heq ▸ hfin.mem_toFinset.mp (Finset.mem_toList.mp hm')
      · intro hm
        refine ⟨eqMarkingFormula m,
          List.mem_map.mpr ⟨m, Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hm), rfl⟩,
          (models_eqMarkingFormula m m).mpr rfl⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · exact (hRmod M.init).mpr M.init_mem_reachableSet
    · rw [← isInductive_iff_unsat, isInductive_iff_step]
      intro m t m' hfires hmR
      rw [hRmod] at hmR ⊢
      exact (M.mem_reachableSet_iff m').mpr
        (M.net.reachable_trans ((M.mem_reachableSet_iff m).mp hmR)
          (M.net.reachable_of_fires hfires))
    · rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
      exact h.2 ((isInvariant_iff M F).mp hinv m ((hRmod m).mp h.1))
  · rintro ⟨R, hcert⟩
    exact certificate_of_invariance M F R.toLIA hcert

/-- **Finite-State Frame Chain Stabilization** (`main.tex:960-961`):
any monotone sequence of `|S| + 2` subsets of a finite set `S` contains two equal consecutive
elements `Aᵢ = A_{i+1}`. -/
theorem finite_frame_chain_stabilizes {α : Type u} (S : Finset α)
    (A : Fin (S.card + 2) → Set α)
    (hsub : ∀ i, A i ⊆ (S : Set α))
    (hmono : ∀ i : Fin (S.card + 1), A i.castSucc ⊆ A i.succ) :
    ∃ i : Fin (S.card + 1), A i.castSucc = A i.succ := by
  classical
  have hfin : ∀ i, (A i).Finite := fun i ↦ S.finite_toSet.subset (hsub i)
  let c : Fin (S.card + 2) → ℕ := fun i ↦ (hfin i).toFinset.card
  by_contra hno
  push Not at hno
  have hstrict : ∀ i : Fin (S.card + 1), c i.castSucc < c i.succ := by
    intro i
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ hno i ?_⟩
    · exact (hfin i.succ).mem_toFinset.mpr (hmono i ((hfin i.castSucc).mem_toFinset.mp hx))
    · ext x
      rw [← (hfin i.castSucc).mem_toFinset, ← (hfin i.succ).mem_toFinset, heq]
  have hge : ∀ n (hn : n < S.card + 2), n ≤ c ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt := hstrict ⟨n, by omega⟩
      have hprev := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
  have htop : S.card + 1 ≤ c (Fin.last (S.card + 1)) := hge (S.card + 1) (by omega)
  have hle : c (Fin.last (S.card + 1)) ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    exact hsub (Fin.last (S.card + 1)) ((hfin _).mem_toFinset.mp hx)
  omega

end Papers.arxiv_2208_03043
