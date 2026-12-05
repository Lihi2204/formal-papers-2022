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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Graph-Coloring Automaton Construction for NP-Hardness (`main.tex:581-650`)

Formalizes the abstract graph-coloring reduction from Section 4 of Löding & Stachon
(`arXiv:2211.08787`): given a finite simple graph $G = (V, E)$ with at least one edge, constructs
the IRC automata $\mathcal{A}_G$ (as DCA, DPA, and complemented DBA) and the don't-care DPA
$\mathcal{D}_G$ over $\Sigma = V \cup \{x_v \mid v \in V\}$, proving:

* Exact language characterization $L(\mathcal{D}_G) = D'_G \cup D''_G$ and trivial
  right-congruence of $L(\mathcal{D}_G)$ (`hasTrivialRightCongruence_graphDontCareDPA`).
* **Lemma (`main.tex:618-623`)**: $\mathcal{A}_G$ (and its dual DBA) has informative
  right-congruence (`graphDPA_hasIRC`, `graphDCA_hasIRC`, `graphDBA_hasIRC`).
* **Lemma `lem:colorG2` (`main.tex:625-645`)**: $G$ is $k$-colorable iff every (equivalently some)
  $D$-minimal DPA/DCA/DBA for $\mathcal{A}_G$ has at most $k + 1$ states
  (`colorable_iff_dMinimalDPA_card_le`, `colorable_iff_dMinimalDCA_card_le`,
  `colorable_iff_dMinimalDBA_card_le`).
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u w

section ExistenceOfMinimal

variable {Symbol : Type*}

private theorem exists_minimal_card_le_iff {Fam : ℕ → Type*}
    (lang : ∀ {n}, Fam n → ωLanguage Symbol) (D L : ωLanguage Symbol) (k : ℕ) :
    (∃ (m : ℕ) (B : Fam m), m ≤ k ∧ DEquiv D L (lang B) ∧
      ∀ (n : ℕ), n < m → ∀ C : Fam n, ¬ DEquiv D (lang B) (lang C)) ↔
      ∃ (m : ℕ) (B : Fam m), m ≤ k ∧ DEquiv D L (lang B) := by
  classical
  constructor
  · rintro ⟨m, B, hm, hdeq, _⟩; exact ⟨m, B, hm, hdeq⟩
  · rintro ⟨m₀, B₀, hm₀, hdeq₀⟩
    have hex : ∃ n : ℕ, ∃ B : Fam n, DEquiv D L (lang B) := ⟨m₀, B₀, hdeq₀⟩
    let m := Nat.find hex
    obtain ⟨B, hB⟩ := Nat.find_spec hex
    exact ⟨m, B, (Nat.find_min' hex ⟨B₀, hdeq₀⟩).trans hm₀, hB,
      fun n hn C hBC => Nat.find_min hex hn ⟨C, hB.trans hBC⟩⟩

/-- For any `DPA`, there exists a `D`-minimal `DPA` of size `≤ k` iff there exists any
`D`-equivalent `DPA` of size `≤ k`. -/
theorem exists_dMinimalDPA_card_le_iff {State : Type*}
    (D : ωLanguage Symbol) (A : DPA State Symbol) (k : ℕ) :
    (∃ (m : ℕ) (B : DPA (Fin m) Symbol),
      m ≤ k ∧ DEquiv D (language A) (language B) ∧ IsDMinimalDPA D B) ↔
      ∃ (m : ℕ) (B : DPA (Fin m) Symbol),
        m ≤ k ∧ DEquiv D (language A) (language B) := by
  have h := exists_minimal_card_le_iff (Fam := fun n => DPA (Fin n) Symbol)
    (fun B => language B) D (language A) k
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, fun n hn C => ?_⟩
    exact (isDMinimalDPA_iff.1 hmin) n (by simpa using hn) C
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, isDMinimalDPA_iff.2 fun n hn C => ?_⟩
    exact hmin n (by simpa using hn) C

/-- For any `DCA`, there exists a `D`-minimal `DCA` of size `≤ k` iff there exists any
`D`-equivalent `DCA` of size `≤ k`. -/
theorem exists_dMinimalDCA_card_le_iff {State : Type*}
    (D : ωLanguage Symbol) (A : DCA State Symbol) (k : ℕ) :
    (∃ (m : ℕ) (B : DCA (Fin m) Symbol),
      m ≤ k ∧ DEquiv D (language A) (language B) ∧ IsDMinimalDCA D B) ↔
      ∃ (m : ℕ) (B : DCA (Fin m) Symbol),
        m ≤ k ∧ DEquiv D (language A) (language B) := by
  have h := exists_minimal_card_le_iff (Fam := fun n => DCA (Fin n) Symbol)
    (fun B => language B) D (language A) k
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, fun n hn C => ?_⟩
    exact (isDMinimalDCA_iff.1 hmin) n (by simpa using hn) C
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, isDMinimalDCA_iff.2 fun n hn C => ?_⟩
    exact hmin n (by simpa using hn) C

/-- For any `DA.Buchi`, there exists a `D`-minimal `DA.Buchi` of size `≤ k` iff there exists
any `D`-equivalent `DA.Buchi` of size `≤ k`. -/
theorem exists_dMinimalDBA_card_le_iff {State : Type*}
    (D : ωLanguage Symbol) (A : DA.Buchi State Symbol) (k : ℕ) :
    (∃ (m : ℕ) (B : DA.Buchi (Fin m) Symbol),
      m ≤ k ∧ DEquiv D (language A) (language B) ∧ IsDMinimalDBA D B) ↔
      ∃ (m : ℕ) (B : DA.Buchi (Fin m) Symbol),
        m ≤ k ∧ DEquiv D (language A) (language B) := by
  have h := exists_minimal_card_le_iff (Fam := fun n => DA.Buchi (Fin n) Symbol)
    (fun B => language B) D (language A) k
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, fun n hn C => ?_⟩
    exact (isDMinimalDBA_iff.1 hmin) n (by simpa using hn) C
  · rintro ⟨m, B, hm, hdeq, hmin⟩
    refine ⟨m, B, hm, hdeq, isDMinimalDBA_iff.2 fun n hn C => ?_⟩
    exact hmin n (by simpa using hn) C

end ExistenceOfMinimal

section GraphConstruction

/-- Transition system of $\mathcal{A}_G$ (`main.tex:581-585`) on state set `Option V` (`none` =
$q_G$, `some v` = $v$) and alphabet `V ⊕ V` (`Sum.inl v` = $v$, `Sum.inr v` = $x_v$). -/
@[expose]
def graphDA (V : Type u) [DecidableEq V] : DA (Option V) (V ⊕ V) where
  start := none
  tr
    | none, Sum.inl u => some u
    | none, Sum.inr _ => none
    | some u, Sum.inl v => if u = v then some u else none
    | some u, Sum.inr v => if u = v then some u else none

/-- Initial state of `graphDA V`. -/
@[simp]
theorem graphDA_start (V : Type u) [DecidableEq V] : (graphDA V).start = none :=
  rfl

/-- Transitions of `graphDA V` from `none` on `Sum.inl u`. -/
@[simp]
theorem graphDA_tr_none_inl (V : Type u) [DecidableEq V] (u : V) :
    (graphDA V).tr none (Sum.inl u) = some u :=
  rfl

/-- Transitions of `graphDA V` from `none` on `Sum.inr u`. -/
@[simp]
theorem graphDA_tr_none_inr (V : Type u) [DecidableEq V] (u : V) :
    (graphDA V).tr none (Sum.inr u) = none :=
  rfl

/-- Transitions of `graphDA V` from `some u` on `Sum.inl v`. -/
@[simp]
theorem graphDA_tr_some_inl (V : Type u) [DecidableEq V] (u v : V) :
    (graphDA V).tr (some u) (Sum.inl v) = if u = v then some u else none :=
  rfl

/-- Transitions of `graphDA V` from `some u` on `Sum.inr v`. -/
@[simp]
theorem graphDA_tr_some_inr (V : Type u) [DecidableEq V] (u v : V) :
    (graphDA V).tr (some u) (Sum.inr v) = if u = v then some u else none :=
  rfl

/-- Co-Büchi automaton $\mathcal{A}_G$ (`main.tex:581-586, 649`): accepting states are
`{ some v | v : V }`. -/
@[expose]
def graphDCA (V : Type u) [DecidableEq V] : DCA (Option V) (V ⊕ V) where
  toDA := graphDA V
  accept := { q | q ≠ none }

/-- Underlying `DA` of `graphDCA V`. -/
@[simp]
theorem graphDCA_toDA (V : Type u) [DecidableEq V] : (graphDCA V).toDA = graphDA V :=
  rfl

/-- Accepting set of `graphDCA V`. -/
@[simp]
theorem graphDCA_accept (V : Type u) [DecidableEq V] :
    (graphDCA V).accept = { q : Option V | q ≠ none } :=
  rfl

/-- Parity automaton $\mathcal{A}_G$ (`main.tex:581-586`): $c_G(q_G) = 1$, $c_G(v) = 0$. -/
@[expose]
def graphDPA (V : Type u) [DecidableEq V] : DPA (Option V) (V ⊕ V) where
  toDA := graphDA V
  prio
    | none => 1
    | some _ => 0

/-- Underlying `DA` of `graphDPA V`. -/
@[simp]
theorem graphDPA_toDA (V : Type u) [DecidableEq V] : (graphDPA V).toDA = graphDA V :=
  rfl

/-- Priority of `none` in `graphDPA V`. -/
@[simp]
theorem graphDPA_prio_none (V : Type u) [DecidableEq V] : (graphDPA V).prio none = 1 :=
  rfl

/-- Priority of `some v` in `graphDPA V`. -/
@[simp]
theorem graphDPA_prio_some (V : Type u) [DecidableEq V] (v : V) :
    (graphDPA V).prio (some v) = 0 :=
  rfl

/-- Dual Büchi automaton $\overline{\mathcal{A}_G}$ (`main.tex:649`): accepting state is
`{ none }`, recognizing $(L(\mathcal{A}_G))^c$. -/
@[expose]
def graphDBA (V : Type u) [DecidableEq V] : DA.Buchi (Option V) (V ⊕ V) :=
  dcaComplDBA (graphDCA V)

/-- Underlying `DA` of `graphDBA V`. -/
@[simp]
theorem graphDBA_toDA (V : Type u) [DecidableEq V] : (graphDBA V).toDA = graphDA V :=
  rfl

/-- Accepting set of `graphDBA V`. -/
@[simp]
theorem graphDBA_accept (V : Type u) [DecidableEq V] :
    (graphDBA V).accept = { q : Option V | q ≠ none }ᶜ :=
  rfl

variable {V : Type u} [DecidableEq V]

/-- `graphDPA V` and `graphDCA V` recognize the exact same language. -/
theorem language_graphDPA_eq_graphDCA [Finite V] :
    language (graphDPA V) = language (graphDCA V) := by
  have heq : graphDPA V = dcaToDPA (graphDCA V) := by
    apply DPA.ext
    · rfl
    · rfl
    · funext q
      rw [dcaToDPA_prio, graphDCA_accept]
      cases q <;> simp
  rw [heq, language_dcaToDPA]

/-- `graphDBA V` recognizes the complement of `language (graphDCA V)`. -/
theorem language_graphDBA [Finite V] :
    language (graphDBA V) = (language (graphDCA V))ᶜ :=
  language_dcaComplDBA (graphDCA V)

/-- Don't-care parity automaton $\mathcal{D}_G$ (`main.tex:593-602`) on state set
`Option (V × Fin 3)` (`none` = $q_x$ with priority $4$; `some (v, i)` with priority `i + 1`). -/
@[expose]
def graphDontCareDPA (G : SimpleGraph V) [DecidableRel G.Adj] :
    DPA (Option (V × Fin 3)) (V ⊕ V) where
  start := none
  tr
    | _, Sum.inr _ => none
    | none, Sum.inl v => some (v, 1)
    | some (u, _), Sum.inl v =>
      if u = v then some (v, 0)
      else if G.Adj u v then some (v, 2)
      else some (v, 1)
  prio
    | none => 4
    | some (_, i) => i.1 + 1

/-- Initial state of `graphDontCareDPA G`. -/
@[simp]
theorem graphDontCareDPA_start (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphDontCareDPA G).start = none :=
  rfl

/-- Transition of `graphDontCareDPA G` on `Sum.inr v`. -/
@[simp]
theorem graphDontCareDPA_tr_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : Option (V × Fin 3)) (v : V) :
    (graphDontCareDPA G).tr q (Sum.inr v) = none :=
  rfl

/-- Transition of `graphDontCareDPA G` from `none` on `Sum.inl v`. -/
@[simp]
theorem graphDontCareDPA_tr_none_inl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphDontCareDPA G).tr none (Sum.inl v) = some (v, 1) :=
  rfl

/-- Transition of `graphDontCareDPA G` from `some (u, i)` on `Sum.inl v`. -/
@[simp]
theorem graphDontCareDPA_tr_some_inl (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (i : Fin 3) (v : V) :
    (graphDontCareDPA G).tr (some (u, i)) (Sum.inl v) =
      if u = v then some (v, 0) else if G.Adj u v then some (v, 2) else some (v, 1) :=
  rfl

/-- Priority of `none` in `graphDontCareDPA G`. -/
@[simp]
theorem graphDontCareDPA_prio_none (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphDontCareDPA G).prio none = 4 :=
  rfl

/-- Priority of `some (v, i)` in `graphDontCareDPA G`. -/
@[simp]
theorem graphDontCareDPA_prio_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (i : Fin 3) :
    (graphDontCareDPA G).prio (some (v, i)) = i.1 + 1 :=
  rfl

/-- Component $D'$ of the don't-care language (`main.tex:589`). -/
def graphDontCareD' (G : SimpleGraph V) : ωLanguage (V ⊕ V) :=
  { γ : ωSequence (V ⊕ V) | ∃ (w : List (V ⊕ V)) (α : ωSequence V),
      γ = w ++ω α.map Sum.inl ∧
      (∀ i : ℕ, ∃ j > i, α i ≠ α j) ∧
      (∀ i : ℕ, α i ≠ α (i + 1) → ¬ G.Adj (α i) (α (i + 1))) }

/-- Component $D''$ of the don't-care language (`main.tex:590`). -/
def graphDontCareD'' (V : Type u) : ωLanguage (V ⊕ V) :=
  { γ : ωSequence (V ⊕ V) | ∃ v : V, ∃ᶠ i in atTop, γ i = Sum.inr v }

private theorem graphDontCareDPA_step_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (q₁ q₂ : Option (V × Fin 3)) (a b : V ⊕ V) :
    (graphDontCareDPA G).tr ((graphDontCareDPA G).tr q₁ a) b =
      (graphDontCareDPA G).tr ((graphDontCareDPA G).tr q₂ a) b := by
  cases a with
  | inr v => rfl
  | inl u =>
    have h1 : ∀ q, ∃ i : Fin 3, (graphDontCareDPA G).tr q (Sum.inl u) = some (u, i) := by
      intro q
      cases q with
      | none => exact ⟨1, rfl⟩
      | some p =>
        rcases p with ⟨u₀, i₀⟩
        dsimp only [graphDontCareDPA]
        split_ifs
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
    obtain ⟨i₁, hi₁⟩ := h1 q₁
    obtain ⟨i₂, hi₂⟩ := h1 q₂
    rw [hi₁, hi₂]
    cases b <;> rfl

private theorem graphDontCareDPA_mtr_eq_of_len_ge_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (q₁ q₂ : Option (V × Fin 3)) (w : List (V ⊕ V)) (hw : 2 ≤ w.length) :
    (graphDontCareDPA G).toDA.mtr q₁ w = (graphDontCareDPA G).toDA.mtr q₂ w := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hw
  · simp at hw
  · change (graphDontCareDPA G).toDA.mtr
        ((graphDontCareDPA G).tr ((graphDontCareDPA G).tr q₁ a) b) rest =
      (graphDontCareDPA G).toDA.mtr
        ((graphDontCareDPA G).tr ((graphDontCareDPA G).tr q₂ a) b) rest
    rw [graphDontCareDPA_step_eq G q₁ q₂ a b]

private theorem graphDontCareDPA_run_append_shift (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : List (V ⊕ V)) (α : ωSequence (V ⊕ V)) (n : ℕ) (hn : 2 ≤ n) :
    (graphDontCareDPA G).run (u ++ω α) (u.length + n) = (graphDontCareDPA G).run α n := by
  rw [da_run_append_add, ← DA.mtr_extract_eq_run]
  exact graphDontCareDPA_mtr_eq_of_len_ge_two G _ _ _ (by simp [hn])

/-- `language (graphDontCareDPA G)` has trivial right-congruence (`main.tex:593-602`). -/
theorem hasTrivialRightCongruence_graphDontCareDPA (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasTrivialRightCongruence (language (graphDontCareDPA G)) := by
  rw [hasTrivialRightCongruence_iff_prefix_invariant]
  intro u α
  have hdrop : ((graphDontCareDPA G).run (u ++ω α)).drop (u.length + 2) =
      ((graphDontCareDPA G).run α).drop 2 := by
    apply ωSequence.ext
    intro k
    simp only [ωSequence.get_drop, Nat.add_assoc]
    exact graphDontCareDPA_run_append_shift G u α (2 + k) (by omega)
  have hinf : ((graphDontCareDPA G).run (u ++ω α)).infOcc =
      ((graphDontCareDPA G).run α).infOcc := by
    rw [← infOcc_drop ((graphDontCareDPA G).run (u ++ω α)) (u.length + 2),
      ← infOcc_drop ((graphDontCareDPA G).run α) 2, hdrop]
  rw [DPA.mem_language_iff, DPA.mem_language_iff, hinf]

/-- Exact characterization $L(\mathcal{D}_G) = D'_G \cup D''_G$ (`main.tex:587-602`). -/
theorem language_graphDontCareDPA [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    language (graphDontCareDPA G) = graphDontCareD' G ⊔ graphDontCareD'' V := by
  apply SetLike.ext
  intro γ
  change γ ∈ language (graphDontCareDPA G) ↔ γ ∈ graphDontCareD' G ∨ γ ∈ graphDontCareD'' V
  have hprio_le4 : ∀ q : Option (V × Fin 3), (graphDontCareDPA G).prio q ≤ 4 := by
    intro q; cases q with
    | none => simp [graphDontCareDPA]
    | some p => dsimp only [graphDontCareDPA]; omega
  by_cases hD2 : γ ∈ graphDontCareD'' V
  · refine ⟨fun _ => Or.inr hD2, fun _ => ?_⟩
    obtain ⟨v, hfreq⟩ := hD2
    rw [DPA.mem_language_iff]
    refine ⟨4, ⟨2, rfl⟩, ⟨none, ?_, rfl⟩, fun q _ => hprio_le4 q⟩
    rw [mem_infOcc_iff]
    rw [Filter.frequently_atTop] at hfreq
    intro N
    obtain ⟨i, hi, hγi⟩ := hfreq N
    refine ⟨i + 1, by omega, ?_⟩
    rw [DA.run_succ, hγi]
    rfl
  · constructor
    · intro hacc
      refine Or.inl ?_
      have hfin_inr : ∀ v : V, ∀ᶠ i in atTop, γ i ≠ Sum.inr v := by
        intro v
        by_contra h
        rw [Filter.not_eventually] at h
        exact hD2 ⟨v, h.mono fun _ hk => Classical.not_not.1 hk⟩
      have hfin_all : ∀ᶠ i in atTop, ∀ v : V, γ i ≠ Sum.inr v :=
        Filter.eventually_all.2 hfin_inr
      rw [Filter.eventually_atTop] at hfin_all
      obtain ⟨N, hN⟩ := hfin_all
      have hinl : ∀ k : ℕ, ∃ v : V, γ (N + k) = Sum.inl v := by
        intro k
        cases hγ : γ (N + k) with
        | inl v => exact ⟨v, rfl⟩
        | inr v => exact (hN (N + k) (by omega) v hγ).elim
      let α : ωSequence V := fun k => (hinl k).choose
      have hα : ∀ k : ℕ, γ (N + k) = Sum.inl (α k) := fun k => (hinl k).choose_spec
      have hrun_step : ∀ k : ℕ,
          (graphDontCareDPA G).run γ (N + k + 2) =
            if α k = α (k + 1) then some (α (k + 1), 0)
            else if G.Adj (α k) (α (k + 1)) then some (α (k + 1), 2)
            else some (α (k + 1), 1) := by
        intro k
        have h1 : ∃ i : Fin 3, (graphDontCareDPA G).run γ (N + k + 1) = some (α k, i) := by
          rw [DA.run_succ, hα k]
          cases (graphDontCareDPA G).run γ (N + k) with
          | none => exact ⟨1, rfl⟩
          | some p =>
            rcases p with ⟨u, j⟩
            dsimp only [graphDontCareDPA]
            split_ifs
            · exact ⟨0, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨1, rfl⟩
        obtain ⟨i, hi⟩ := h1
        rw [DA.run_succ, hi, show N + k + 1 = N + (k + 1) by omega, hα (k + 1)]
        rfl
      have hnone_not : none ∉ ((graphDontCareDPA G).run γ).infOcc := by
        intro hmem
        rw [mem_infOcc_iff] at hmem
        obtain ⟨t, ht, htn⟩ := hmem (N + 2)
        have hstep := hrun_step (t - (N + 2))
        rw [show N + (t - (N + 2)) + 2 = t by omega, htn] at hstep
        split_ifs at hstep
      have hprio_le3 : ∀ q ∈ ((graphDontCareDPA G).run γ).infOcc,
          (graphDontCareDPA G).prio q ≤ 3 := by
        intro q hq
        cases q with
        | none => exact (hnone_not hq).elim
        | some p => dsimp only [graphDontCareDPA]; omega
      obtain ⟨m, hme, ⟨q₀, hq₀, hq₀m⟩, hle⟩ := (DPA.mem_language_iff (graphDontCareDPA G) γ).1 hacc
      have hm_le3 : m ≤ 3 := hq₀m ▸ hprio_le3 q₀ hq₀
      have hm_ge1 : 1 ≤ m := by
        rw [← hq₀m]; cases q₀ with
        | none => exact (hnone_not hq₀).elim
        | some p => dsimp only [graphDontCareDPA]; omega
      have hm2 : m = 2 := by
        rcases hme with ⟨t, ht⟩; omega
      subst hm2
      have hno_adj_freq : ∀ᶠ k in atTop, ¬ G.Adj (α k) (α (k + 1)) := by
        by_contra h
        rw [Filter.not_eventually] at h
        have hfreq : ∃ᶠ k in atTop, (graphDontCareDPA G).run γ (N + k + 2) ∈
            { q : Option (V × Fin 3) | (graphDontCareDPA G).prio q = 3 } := by
          refine h.mono fun k hk => ?_
          have hadj : G.Adj (α k) (α (k + 1)) := Classical.not_not.1 hk
          have hne : α k ≠ α (k + 1) := G.ne_of_adj hadj
          rw [Set.mem_ofPred_eq, hrun_step k]
          simp [hne, hadj, graphDontCareDPA]
        have hfreq' : ∃ᶠ t in atTop, (graphDontCareDPA G).run γ t ∈
            { q : Option (V × Fin 3) | (graphDontCareDPA G).prio q = 3 } := by
          rw [Filter.frequently_atTop] at hfreq ⊢
          intro M
          obtain ⟨k, hk, hkp⟩ := hfreq M
          exact ⟨N + k + 2, by omega, hkp⟩
        rw [ωSequence.frequently_in_finite_type] at hfreq'
        obtain ⟨q, hqp, hqinf⟩ := hfreq'
        have := hle q hqinf
        rw [Set.mem_ofPred_eq] at hqp
        omega
      rw [Filter.eventually_atTop] at hno_adj_freq
      obtain ⟨M, hM⟩ := hno_adj_freq
      have hchange_freq : ∃ᶠ k in atTop, α k ≠ α (k + 1) := by
        rw [Filter.frequently_atTop]
        intro K
        rw [mem_infOcc_iff] at hq₀
        obtain ⟨t, ht, htq⟩ := hq₀ (N + K + 2)
        refine ⟨t - (N + 2), by omega, ?_⟩
        intro heq
        have hstep := hrun_step (t - (N + 2))
        rw [show N + (t - (N + 2)) + 2 = t by omega, htq] at hstep
        simp only [heq, ↓reduceIte] at hstep
        have hp : (graphDontCareDPA G).prio q₀ = 1 := by rw [hstep]; rfl
        omega
      refine ⟨γ.extract 0 (N + M), fun k => α (M + k), ?_, ?_, ?_⟩
      · ext t
        by_cases ht : t < N + M
        · have hlen : (γ.extract 0 (N + M)).length = N + M := by simp
          rw [ωSequence.get_append_left t (γ.extract 0 (N + M)) _ (by omega)]
          simp [ωSequence.extract]
        · have hlen : (γ.extract 0 (N + M)).length = N + M := by simp
          have hsub : t = (γ.extract 0 (N + M)).length + (t - (N + M)) := by omega
          conv_lhs => rw [show t = N + (M + (t - (N + M))) by omega, hα]
          conv_rhs => rw [hsub, ωSequence.get_append_right]
          rfl
      · intro i
        rw [Filter.frequently_atTop] at hchange_freq
        obtain ⟨k, hk, hkne⟩ := hchange_freq (M + i)
        by_cases h1 : α (M + i) = α k
        · refine ⟨k - M + 1, by omega, ?_⟩
          change α (M + i) ≠ α (M + (k - M + 1))
          rw [show M + (k - M + 1) = k + 1 by omega]; rwa [h1]
        · have hne_idx : M + i ≠ k := fun h => h1 (congrArg α h)
          refine ⟨k - M, by omega, ?_⟩
          change α (M + i) ≠ α (M + (k - M))
          rwa [show M + (k - M) = k by omega]
      · intro i _
        exact hM (M + i) (by omega)
    · rintro (hD1 | hD2')
      · obtain ⟨w, α, hγ, hne_inf, hno_adj⟩ := hD1
        have hno_adj' : ∀ i : ℕ, ¬ G.Adj (α i) (α (i + 1)) := fun i => by
          by_cases h : α i = α (i + 1)
          · rw [h]; exact G.loopless.irrefl _
          · exact hno_adj i h
        have hrun_step : ∀ k : ℕ,
            (graphDontCareDPA G).run γ (w.length + k + 2) =
              if α k = α (k + 1) then some (α (k + 1), 0)
              else some (α (k + 1), 1) := by
          intro k
          have hγk : ∀ j, γ (w.length + j) = Sum.inl (α j) := fun j => by
            rw [hγ, ωSequence.get_append_right]; rfl
          have h1 : ∃ i : Fin 3, (graphDontCareDPA G).run γ (w.length + k + 1) = some (α k, i) := by
            rw [DA.run_succ, hγk k]
            cases (graphDontCareDPA G).run γ (w.length + k) with
            | none => exact ⟨1, rfl⟩
            | some p =>
              rcases p with ⟨u, j⟩
              dsimp only [graphDontCareDPA]
              split_ifs
              · exact ⟨0, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨1, rfl⟩
          obtain ⟨i, hi⟩ := h1
          rw [DA.run_succ, hi, show w.length + k + 1 = w.length + (k + 1) by omega, hγk (k + 1)]
          dsimp only [graphDontCareDPA]
          split_ifs with h1 h2
          · rfl
          · exact (hno_adj' k h2).elim
          · rfl
        have hfreq_ne : ∃ᶠ k in atTop, α k ≠ α (k + 1) := by
          rw [Filter.frequently_atTop]
          intro N
          by_contra h
          push Not at h
          have hconst : ∀ j ≥ N, α j = α N := by
            intro j hj
            induction j, hj using Nat.le_induction with
            | base => rfl
            | succ m hm ih => rw [← h m hm, ih]
          obtain ⟨j, hj, hne⟩ := hne_inf N
          exact hne (hconst j (by omega)).symm
        have hfreq_p2 : ∃ᶠ t in atTop, (graphDontCareDPA G).run γ t ∈
            { q : Option (V × Fin 3) | (graphDontCareDPA G).prio q = 2 } := by
          rw [Filter.frequently_atTop] at hfreq_ne ⊢
          intro N
          obtain ⟨k, hk, hkne⟩ := hfreq_ne N
          refine ⟨w.length + k + 2, by omega, ?_⟩
          rw [Set.mem_ofPred_eq, hrun_step k]
          simp [hkne, graphDontCareDPA]
        rw [ωSequence.frequently_in_finite_type] at hfreq_p2
        obtain ⟨q₂, hq₂p, hq₂inf⟩ := hfreq_p2
        rw [DPA.mem_language_iff]
        refine ⟨2, even_two, ⟨q₂, hq₂inf, hq₂p⟩, fun q hq => ?_⟩
        rw [mem_infOcc_iff] at hq
        obtain ⟨t, ht, htq⟩ := hq (w.length + 2)
        have hstep := hrun_step (t - (w.length + 2))
        rw [show w.length + (t - (w.length + 2)) + 2 = t by omega, htq] at hstep
        rw [hstep]
        split_ifs <;> simp [graphDontCareDPA]
      · exact (hD2 hD2').elim

/-! ### Lemma (`main.tex:618-623`): $\mathcal{A}_G$ Has Informative Right-Congruence -/

private theorem graphDCA_run_const_inr (q : Option V) (u : V) (n : ℕ) :
    (graphDA V).mtr q (List.replicate (n + 1) (Sum.inr u)) =
      if q = some u then some u else none := by
  induction n generalizing q with
  | zero =>
    change (graphDA V).tr q (Sum.inr u) = _
    cases q with
    | none => simp [graphDA]
    | some v =>
      by_cases h : v = u
      · subst h; simp [graphDA]
      · simp [graphDA, h]
  | succ n ih =>
    rw [List.replicate_succ]
    change (graphDA V).mtr ((graphDA V).tr q (Sum.inr u))
        (List.replicate (n + 1) (Sum.inr u)) = _
    rw [ih]
    cases q with
    | none => simp [graphDA]
    | some v =>
      by_cases h : v = u
      · subst h; simp [graphDA]
      · simp [graphDA, h]

private theorem graphDCA_mem_append_const_inr (w : List (V ⊕ V)) (u : V) :
    w ++ω ωSequence.const (Sum.inr u) ∈ language (graphDCA V) ↔
      (graphDA V).mtr (graphDA V).start w = some u := by
  rw [DCA.mem_language_iff]
  have hrun : ∀ n : ℕ, (graphDCA V).run (w ++ω ωSequence.const (Sum.inr u)) (w.length + (n + 1)) =
      if (graphDA V).mtr (graphDA V).start w = some u then some u else none := by
    intro n
    rw [da_run_append_add]
    have hext : (ωSequence.const (Sum.inr u : V ⊕ V)).extract 0 (n + 1) =
        List.replicate (n + 1) (Sum.inr u) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [ωSequence.extract, ωSequence.const]
    rw [hext]
    exact graphDCA_run_const_inr ((graphDA V).mtr (graphDA V).start w) u n
  have hinf : ((graphDCA V).run (w ++ω ωSequence.const (Sum.inr u))).infOcc =
      { if (graphDA V).mtr (graphDA V).start w = some u then some u else none } := by
    ext q
    simp only [mem_infOcc_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨k, hk, hkq⟩ := h (w.length + 1)
      have h1 := hrun (k - (w.length + 1))
      rw [show w.length + (k - (w.length + 1) + 1) = k by omega, hkq] at h1
      exact h1
    · rintro rfl N
      exact ⟨w.length + (N + 1), by omega, hrun N⟩
  rw [hinf, Set.singleton_subset_iff]
  dsimp only [graphDCA]
  split_ifs with h
  · exact iff_of_true (by simp) h
  · exact iff_of_false (by simp) h

/-- **Lemma (`main.tex:618-623`)**: $\mathcal{A}_G$ (as a DCA) has informative right-congruence. -/
theorem graphDCA_hasIRC :
    HasIRC (graphDCA V).toDA (language (graphDCA V)) := by
  rw [hasIRC_iff, hasInformativeDCongruence_iff]
  constructor
  · rw [allReachable_iff]
    intro q
    rw [reachableFrom_iff]
    cases q with
    | none => exact ⟨[], rfl⟩
    | some v => exact ⟨[Sum.inl v], rfl⟩
  · intro u v
    constructor
    · intro heq α _
      have hinf : ((graphDCA V).run (u ++ω α)).infOcc = ((graphDCA V).run (v ++ω α)).infOcc := by
        rw [← infOcc_drop ((graphDCA V).run (u ++ω α)) u.length,
          ← infOcc_drop ((graphDCA V).run (v ++ω α)) v.length]
        congr 1
        ext k
        simp only [ωSequence.get_drop, da_run_append_add, heq]
      rw [DCA.mem_language_iff, DCA.mem_language_iff, hinf]
    · intro hrel
      by_contra hne
      cases hu : (graphDA V).mtr (graphDA V).start u with
      | none =>
        cases hv : (graphDA V).mtr (graphDA V).start v with
        | none => exact hne (hu.trans hv.symm)
        | some b =>
          have h1 := hrel (ωSequence.const (Sum.inr b)) (Set.notMem_empty _)
          rw [graphDCA_mem_append_const_inr, graphDCA_mem_append_const_inr, hu, hv] at h1
          cases h1.2 rfl
      | some a =>
        have h1 := hrel (ωSequence.const (Sum.inr a)) (Set.notMem_empty _)
        rw [graphDCA_mem_append_const_inr, graphDCA_mem_append_const_inr, hu] at h1
        exact hne (hu.trans (h1.1 rfl).symm)

/-- **Lemma (`main.tex:618-623`)**: $\mathcal{A}_G$ (as a DPA) has informative right-congruence. -/
theorem graphDPA_hasIRC [Finite V] :
    HasIRC (graphDPA V).toDA (language (graphDPA V)) := by
  rw [language_graphDPA_eq_graphDCA]
  exact graphDCA_hasIRC

/-- **Lemma (`main.tex:618-623`, `649`)**: the complemented DBA $\overline{\mathcal{A}_G}$ has
informative right-congruence. -/
theorem graphDBA_hasIRC [Finite V] :
    HasIRC (graphDBA V).toDA (language (graphDBA V)) := by
  have h := graphDCA_hasIRC (V := V)
  rw [hasIRC_iff, hasInformativeDCongruence_iff] at h ⊢
  refine ⟨h.1, fun u v => (h.2 u v).trans ?_⟩
  constructor <;> intro hr α hα
  · rw [language_graphDBA, Cslib.ωLanguage.mem_compl, Cslib.ωLanguage.mem_compl]
    exact not_congr (hr α hα)
  · have := hr α hα
    rw [language_graphDBA, Cslib.ωLanguage.mem_compl, Cslib.ωLanguage.mem_compl,
      not_iff_not] at this
    exact this

/-! ### Lemma `lem:colorG2` (`main.tex:625-645`): $k$-Colorability vs. Size $k + 1$ -/

/-- Coloring DCA $\mathcal{A}_{\mathrm{col}}$ (`main.tex:630-639`) on `Option (Fin k)` (`none` =
$q_0$, `some c` = $q_{c+1}$). -/
@[expose]
def coloringDCA {G : SimpleGraph V} {k : ℕ} (col : G.Coloring (Fin k)) :
    DCA (Option (Fin k)) (V ⊕ V) where
  start := none
  tr
    | none, Sum.inl v => some (col v)
    | none, Sum.inr _ => none
    | some c, Sum.inl v => if col v = c then some c else none
    | some c, Sum.inr v => if col v = c then some c else none
  accept := { q | q ≠ none }

/-- Forward direction of Lemma `lem:colorG2`: any $k$-coloring yields a $D_G$-equivalent DCA on
`Option (Fin k)` (with $k + 1$ states). -/
theorem coloringDCA_dEquiv [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (col : G.Coloring (Fin k)) :
    DEquiv (language (graphDontCareDPA G))
      (language (graphDCA V)) (language (coloringDCA col)) := by
  rw [dEquiv_iff]
  intro γ hγD
  rw [language_graphDontCareDPA] at hγD
  have hnotD1 : γ ∉ graphDontCareD' G := fun h => hγD (Or.inl h)
  have hnotD2 : γ ∉ graphDontCareD'' V := fun h => hγD (Or.inr h)
  have hfin_inr : ∀ v : V, ∀ᶠ i in atTop, γ i ≠ Sum.inr v := fun v => by
    by_contra h
    rw [Filter.not_eventually] at h
    exact hnotD2 ⟨v, h.mono fun _ hk => Classical.not_not.1 hk⟩
  have hfin_all := Filter.eventually_all.2 hfin_inr
  rw [Filter.eventually_atTop] at hfin_all
  obtain ⟨N, hN⟩ := hfin_all
  have hinl : ∀ j : ℕ, ∃ v : V, γ (N + j) = Sum.inl v := fun j => by
    cases hγ : γ (N + j) with
    | inl v => exact ⟨v, rfl⟩
    | inr v => exact (hN (N + j) (by omega) v hγ).elim
  let α : ωSequence V := fun j => (hinl j).choose
  have hα : ∀ j : ℕ, γ (N + j) = Sum.inl (α j) := fun j => (hinl j).choose_spec
  by_cases hconst : ∃ M : ℕ, ∀ j ≥ M, α j = α M
  · obtain ⟨M, hM⟩ := hconst
    have hrunA : ∀ t : ℕ,
        (graphDCA V).run γ (N + M + 2 + t) = some (α M) := by
      intro t
      induction t with
      | zero =>
        have hstep1 : (graphDCA V).run γ (N + M + 1) = some (α M) ∨
            (graphDCA V).run γ (N + M + 1) = none := by
          rw [DA.run_succ, hα M]
          cases (graphDCA V).run γ (N + M) with
          | none => exact Or.inl rfl
          | some u =>
            dsimp only [graphDCA, graphDA]; split_ifs with h
            · exact Or.inl (by rw [h])
            · exact Or.inr rfl
        have hγ1 : γ (N + M + 1) = Sum.inl (α (M + 1)) := by
          rw [show N + M + 1 = N + (M + 1) by omega, hα (M + 1)]
        rw [show N + M + 2 + 0 = (N + M + 1) + 1 by omega, DA.run_succ, hγ1, hM (M + 1) (by omega)]
        rcases hstep1 with h1 | h1
        · rw [h1]; simp [graphDCA, graphDA]
        · rw [h1]; simp [graphDCA, graphDA]
      | succ t ih =>
        rw [show N + M + 2 + (t + 1) = (N + M + 2 + t) + 1 by omega, DA.run_succ, ih,
          show N + M + 2 + t = N + (M + 2 + t) by omega, hα (M + 2 + t),
          hM (M + 2 + t) (by omega)]
        simp [graphDCA, graphDA]
    have hrunC : ∀ t : ℕ,
        (coloringDCA col).run γ (N + M + 2 + t) = some (col (α M)) := by
      intro t
      induction t with
      | zero =>
        have hstep1 : (coloringDCA col).run γ (N + M + 1) = some (col (α M)) ∨
            (coloringDCA col).run γ (N + M + 1) = none := by
          rw [DA.run_succ, hα M]
          cases (coloringDCA col).run γ (N + M) with
          | none => exact Or.inl rfl
          | some c =>
            dsimp only [coloringDCA]; split_ifs with h
            · exact Or.inl (by rw [h])
            · exact Or.inr rfl
        have hγ1 : γ (N + M + 1) = Sum.inl (α (M + 1)) := by
          rw [show N + M + 1 = N + (M + 1) by omega, hα (M + 1)]
        rw [show N + M + 2 + 0 = (N + M + 1) + 1 by omega, DA.run_succ, hγ1, hM (M + 1) (by omega)]
        rcases hstep1 with h1 | h1
        · rw [h1]; simp [coloringDCA]
        · rw [h1]; simp [coloringDCA]
      | succ t ih =>
        rw [show N + M + 2 + (t + 1) = (N + M + 2 + t) + 1 by omega, DA.run_succ, ih,
          show N + M + 2 + t = N + (M + 2 + t) by omega, hα (M + 2 + t),
          hM (M + 2 + t) (by omega)]
        simp [coloringDCA]
    have haccA : γ ∈ language (graphDCA V) := by
      rw [DCA.mem_language_iff]
      intro q hq
      rw [mem_infOcc_iff] at hq
      obtain ⟨k, hk, hkq⟩ := hq (N + M + 2)
      have := hrunA (k - (N + M + 2))
      rw [show N + M + 2 + (k - (N + M + 2)) = k by omega, hkq] at this
      rw [this]; exact Option.some_ne_none _
    have haccC : γ ∈ language (coloringDCA col) := by
      rw [DCA.mem_language_iff]
      intro q hq
      rw [mem_infOcc_iff] at hq
      obtain ⟨k, hk, hkq⟩ := hq (N + M + 2)
      have := hrunC (k - (N + M + 2))
      rw [show N + M + 2 + (k - (N + M + 2)) = k by omega, hkq] at this
      rw [this]; exact Option.some_ne_none _
    exact iff_of_true haccA haccC
  · have hfreq_adj : ∃ᶠ j in atTop, G.Adj (α j) (α (j + 1)) := by
      by_contra h
      rw [Filter.not_frequently, Filter.eventually_atTop] at h
      obtain ⟨M, hM⟩ := h
      apply hnotD1
      refine ⟨γ.extract 0 (N + M), fun k => α (M + k), ?_, ?_, fun i _ => hM (M + i) (by omega)⟩
      · ext t
        by_cases ht : t < N + M
        · have hlen : (γ.extract 0 (N + M)).length = N + M := by simp
          rw [ωSequence.get_append_left t (γ.extract 0 (N + M)) _ (by omega)]
          simp [ωSequence.extract]
        · have hlen : (γ.extract 0 (N + M)).length = N + M := by simp
          have hsub : t = (γ.extract 0 (N + M)).length + (t - (N + M)) := by omega
          conv_lhs => rw [show t = N + (M + (t - (N + M))) by omega, hα]
          conv_rhs => rw [hsub, ωSequence.get_append_right]
          rfl
      · intro i
        by_contra hno
        push Not at hno
        exact hconst ⟨M + i, fun j hj => by
          by_cases heq : j = M + i
          · rw [heq]
          · have hji : α (M + i) = α (M + (j - M)) := hno (j - M) (by omega)
            rw [show M + (j - M) = j by omega] at hji
            exact hji.symm⟩
    have hrejA : γ ∉ language (graphDCA V) := by
      rw [DCA.mem_language_iff]
      intro hsub
      have hnone : none ∈ ((graphDCA V).run γ).infOcc := by
        rw [mem_infOcc_iff]
        intro K
        rw [Filter.frequently_atTop] at hfreq_adj
        obtain ⟨j, hj, hadj⟩ := hfreq_adj K
        have hne : α j ≠ α (j + 1) := G.ne_of_adj hadj
        cases hq : (graphDCA V).run γ (N + j) with
        | none =>
          refine ⟨N + j + 2, by omega, ?_⟩
          rw [show N + j + 2 = (N + j + 1) + 1 by omega, DA.run_succ,
            show N + j + 1 = N + (j + 1) by omega, hα (j + 1),
            show N + (j + 1) = (N + j) + 1 by omega, DA.run_succ, hq, hα j]
          simp [graphDCA, graphDA, hne]
        | some u =>
          by_cases hu : u = α j
          · subst hu
            refine ⟨N + j + 2, by omega, ?_⟩
            rw [show N + j + 2 = (N + j + 1) + 1 by omega, DA.run_succ,
              show N + j + 1 = N + (j + 1) by omega, hα (j + 1),
              show N + (j + 1) = (N + j) + 1 by omega, DA.run_succ, hq, hα j]
            simp [graphDCA, graphDA, hne]
          · refine ⟨N + j + 1, by omega, ?_⟩
            rw [DA.run_succ, hq, hα j]
            simp [graphDCA, graphDA, hu]
      exact hsub hnone rfl
    have hrejC : γ ∉ language (coloringDCA col) := by
      rw [DCA.mem_language_iff]
      intro hsub
      have hnone : none ∈ ((coloringDCA col).run γ).infOcc := by
        rw [mem_infOcc_iff]
        intro K
        rw [Filter.frequently_atTop] at hfreq_adj
        obtain ⟨j, hj, hadj⟩ := hfreq_adj K
        have hne : col (α j) ≠ col (α (j + 1)) := col.valid hadj
        cases hq : (coloringDCA col).run γ (N + j) with
        | none =>
          refine ⟨N + j + 2, by omega, ?_⟩
          rw [show N + j + 2 = (N + j + 1) + 1 by omega, DA.run_succ,
            show N + j + 1 = N + (j + 1) by omega, hα (j + 1),
            show N + (j + 1) = (N + j) + 1 by omega, DA.run_succ, hq, hα j]
          simp [coloringDCA, hne.symm]
        | some c =>
          by_cases hc : col (α j) = c
          · subst hc
            refine ⟨N + j + 2, by omega, ?_⟩
            rw [show N + j + 2 = (N + j + 1) + 1 by omega, DA.run_succ,
              show N + j + 1 = N + (j + 1) by omega, hα (j + 1),
              show N + (j + 1) = (N + j) + 1 by omega, DA.run_succ, hq, hα j]
            simp [coloringDCA, hne.symm]
          · refine ⟨N + j + 1, by omega, ?_⟩
            rw [DA.run_succ, hq, hα j]
            simp [coloringDCA, hc]
      exact hsub hnone rfl
    exact iff_of_false hrejA hrejC

private theorem const_inl_notMem_dontCare [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ωSequence.const (Sum.inl v) ∉ language (graphDontCareDPA G) := by
  rw [language_graphDontCareDPA]
  rintro (⟨w, α, hγ, hne, _⟩ | ⟨u, hfreq⟩)
  · have hα_eq : ∀ i, α i = v := fun i => by
      have h1 : ωSequence.const (Sum.inl v : V ⊕ V) (w.length + i) =
          (w ++ω α.map Sum.inl) (w.length + i) :=
        congrArg (fun s : ωSequence (V ⊕ V) => s (w.length + i)) hγ
      rw [ωSequence.get_append_right] at h1
      exact Sum.inl.inj h1.symm
    obtain ⟨j, _, hjne⟩ := hne 0
    exact hjne ((hα_eq 0).trans (hα_eq j).symm)
  · rw [Filter.frequently_atTop] at hfreq
    obtain ⟨i, _, hi⟩ := hfreq 0
    cases hi

private theorem const_inl_mem_graphDPA [Finite V] (v : V) :
    ωSequence.const (Sum.inl v) ∈ language (graphDPA V) := by
  rw [language_graphDPA_eq_graphDCA, DCA.mem_language_iff]
  have hrun : ∀ n : ℕ, (graphDCA V).run (ωSequence.const (Sum.inl v)) (n + 1) = some v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [DA.run_succ, ih]
      simp [graphDCA, graphDA, ωSequence.const]
  intro q hq
  rw [mem_infOcc_iff] at hq
  obtain ⟨k, hk, hkq⟩ := hq 1
  have := hrun (k - 1)
  rw [show k - 1 + 1 = k by omega, hkq] at this
  rw [this]; exact Option.some_ne_none _

private theorem periodic_adj_notMem_dontCare_and_graphDPA [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let cyc : List (V ⊕ V) := List.replicate a (Sum.inl u) ++ List.replicate b (Sum.inl v)
    let hcyc : cyc ≠ [] := by simp [cyc]; omega
    let γ := upWord (List.replicate r (Sum.inl u)) cyc hcyc
    γ ∉ language (graphDontCareDPA G) ∧ γ ∉ language (graphDPA V) := by
  intro cyc hcyc γ
  have hcyc_len : cyc.length = a + b := by simp [cyc]
  have hγ_u : ∀ k : ℕ, γ (r + k * (a + b) + (a - 1)) = Sum.inl u := by
    intro k
    have hidx : r + k * (a + b) + (a - 1) =
        (List.replicate r (Sum.inl u : V ⊕ V)).length + (k * cyc.length + (a - 1)) := by
      simp only [List.length_replicate, hcyc_len]; omega
    dsimp only [γ]
    rw [hidx, upWord_get_add, omegaRepeat_apply]
    have hmod : (k * cyc.length + (a - 1)) % cyc.length = a - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, cyc, List.getElem_append_left (show a - 1 < (List.replicate a _).length by
      simp; omega), List.getElem_replicate]
  have hγ_v : ∀ k : ℕ, γ (r + k * (a + b) + a) = Sum.inl v := by
    intro k
    have hidx : r + k * (a + b) + a =
        (List.replicate r (Sum.inl u : V ⊕ V)).length + (k * cyc.length + a) := by
      simp only [List.length_replicate, hcyc_len]; omega
    dsimp only [γ]
    rw [hidx, upWord_get_add, omegaRepeat_apply]
    have hmod : (k * cyc.length + a) % cyc.length = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, cyc, List.getElem_append_right (show (List.replicate a _).length ≤ a by simp),
      List.getElem_replicate]
  have hγ_inl : ∀ t : ℕ, ∃ x : V, γ t = Sum.inl x := by
    intro t
    by_cases ht : t < r
    · dsimp only [γ]
      rw [upWord_get_lt _ _ _ (by simp [ht])]
      exact ⟨u, by simp⟩
    · have hsub : t = (List.replicate r (Sum.inl u : V ⊕ V)).length + (t - r) := by simp; omega
      dsimp only [γ]
      rw [hsub, upWord_get_add, omegaRepeat_apply]
      by_cases hm : (t - r) % cyc.length < a
      · refine ⟨u, ?_⟩
        dsimp only [cyc]
        rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hcyc_len ▸ hm),
          List.getElem_replicate]
      · refine ⟨v, ?_⟩
        dsimp only [cyc] at hm ⊢
        rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
          List.getElem_replicate]
  constructor
  · rw [language_graphDontCareDPA]
    rintro (⟨w, α, hγ, _, hno_adj⟩ | ⟨x, hfreq⟩)
    · obtain ⟨k, hk⟩ : ∃ k, w.length ≤ r + k * (a + b) + (a - 1) :=
        ⟨w.length, by nlinarith⟩
      let i := r + k * (a + b) + (a - 1) - w.length
      have hi1 : w.length + i = r + k * (a + b) + (a - 1) := by omega
      have hi2 : w.length + (i + 1) = r + k * (a + b) + a := by omega
      have hαi : α i = u := by
        have h1 : γ (w.length + i) = (w ++ω α.map Sum.inl) (w.length + i) :=
          congrArg (fun s : ωSequence (V ⊕ V) => s (w.length + i)) hγ
        rw [ωSequence.get_append_right, hi1, hγ_u k] at h1
        exact Sum.inl.inj h1.symm
      have hαi1 : α (i + 1) = v := by
        have h1 : γ (w.length + (i + 1)) = (w ++ω α.map Sum.inl) (w.length + (i + 1)) :=
          congrArg (fun s : ωSequence (V ⊕ V) => s (w.length + (i + 1))) hγ
        rw [ωSequence.get_append_right, hi2, hγ_v k] at h1
        exact Sum.inl.inj h1.symm
      exact hno_adj i (by rw [hαi, hαi1]; exact G.ne_of_adj huv) (by rw [hαi, hαi1]; exact huv)
    · rw [Filter.frequently_atTop] at hfreq
      obtain ⟨t, _, ht⟩ := hfreq 0
      obtain ⟨y, hy⟩ := hγ_inl t
      rw [hy] at ht; cases ht
  · rw [language_graphDPA_eq_graphDCA, DCA.mem_language_iff]
    intro hsub
    have hnone : none ∈ ((graphDCA V).run γ).infOcc := by
      rw [mem_infOcc_iff]
      intro N
      obtain ⟨k, hk⟩ : ∃ k, N ≤ r + k * (a + b) + (a - 1) := ⟨N, by nlinarith⟩
      let t := r + k * (a + b) + (a - 1)
      have ht1 : t + 1 = r + k * (a + b) + a := by omega
      have hne : u ≠ v := G.ne_of_adj huv
      cases hq : (graphDCA V).run γ t with
      | none =>
        refine ⟨t + 2, by omega, ?_⟩
        rw [DA.run_succ, ht1, hγ_v k, ← ht1, DA.run_succ, hq, hγ_u k]
        simp [graphDCA, graphDA, hne]
      | some w =>
        by_cases hw : w = u
        · subst hw
          refine ⟨t + 2, by omega, ?_⟩
          rw [DA.run_succ, ht1, hγ_v k, ← ht1, DA.run_succ, hq, hγ_u k]
          simp [graphDCA, graphDA, hne]
        · refine ⟨t + 1, by omega, ?_⟩
          rw [DA.run_succ, hq, hγ_u k]
          simp [graphDCA, graphDA, hw]
    exact hsub hnone rfl

private theorem const_run_loop_exact {State Alph : Type*} [Finite State]
    (T : DA State Alph) (a_sym : Alph) {q : State}
    (hq : q ∈ (T.run (ωSequence.const a_sym)).infOcc) :
    ∃ r a : ℕ, 0 < a ∧
      T.mtr T.start (List.replicate r a_sym) = q ∧
      T.mtr q (List.replicate a a_sym) = q ∧
      (T.run (ωSequence.const a_sym)).infOcc =
        { s | ∃ t < a, T.mtr q (List.replicate t a_sym) = s } := by
  have hev := eventually_mem_infOcc (T.run (ωSequence.const a_sym))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [mem_infOcc_iff] at hq
  obtain ⟨r, hrN, hrq⟩ := hq N
  obtain ⟨r', hr'gt, hr'q⟩ := hq (r + 1)
  have hext : ∀ n, (ωSequence.const a_sym).extract 0 n = List.replicate n a_sym := fun n => by
    apply List.ext_getElem (by simp)
    intro i hi _; simp [ωSequence.extract, ωSequence.const]
  have hrun_eq : ∀ n, T.run (ωSequence.const a_sym) n = T.mtr T.start (List.replicate n a_sym) :=
    fun n => by rw [← DA.mtr_extract_eq_run, hext]
  have hr_mtr : T.mtr T.start (List.replicate r a_sym) = q := by rw [← hrun_eq, hrq]
  let a := r' - r
  have ha : 0 < a := by omega
  have hloop : T.mtr q (List.replicate a a_sym) = q := by
    have h1 : T.mtr (T.mtr T.start (List.replicate r a_sym)) (List.replicate a a_sym) = q := by
      rw [← FLTS.mtr_append_eq, ← List.replicate_add, show r + a = r' by omega, ← hrun_eq, hr'q]
    rwa [hr_mtr] at h1
  have hper : ∀ k t, T.run (ωSequence.const a_sym) (r + (k * a + t)) =
      T.mtr q (List.replicate t a_sym) := by
    intro k t
    rw [hrun_eq, List.replicate_add, FLTS.mtr_append_eq, hr_mtr, List.replicate_add,
      FLTS.mtr_append_eq]
    have hka : T.mtr q (List.replicate (k * a) a_sym) = q := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, List.replicate_add, FLTS.mtr_append_eq, ih, hloop]
    rw [hka]
  refine ⟨r, a, ha, hr_mtr, hloop, ?_⟩
  ext s
  constructor
  · intro hs
    rw [mem_infOcc_iff] at hs
    obtain ⟨n, hnr, hns⟩ := hs r
    have hdiv : r + ((n - r) / a * a + (n - r) % a) = n := by
      have hdm := Nat.div_add_mod (n - r) a
      rw [Nat.mul_comm] at hdm
      omega
    refine ⟨(n - r) % a, Nat.mod_lt _ ha, ?_⟩
    rw [← hper ((n - r) / a) ((n - r) % a), hdiv, hns]
  · rintro ⟨t, ht, rfl⟩
    rw [mem_infOcc_iff]
    intro K
    refine ⟨r + (K * a + t), by nlinarith, hper K t⟩

/-- Backward direction of Lemma `lem:colorG2` (`main.tex:640-645`): if `G` has an edge and there
exists a $D_G$-equivalent DPA with at most $k + 1$ states, then `G` is $k$-colorable. -/
theorem colorable_of_dEquiv_dpa [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) {m k : ℕ} (hm : m ≤ k + 1)
    {B : DPA (Fin m) (V ⊕ V)}
    (hdeq : DEquiv (language (graphDontCareDPA G)) (language (graphDPA V)) (language B)) :
    G.Colorable k := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨u₀, v₀, huv₀⟩ := hE
  have hodd_ex : ∃ q₀ : Fin m, Odd (B.prio q₀) := by
    have h0 := periodic_adj_notMem_dontCare_and_graphDPA G huv₀ 0 1 1
      Nat.zero_lt_one Nat.zero_lt_one
    have hrejB : upWord (List.replicate 0 (Sum.inl u₀))
        (List.replicate 1 (Sum.inl u₀) ++ List.replicate 1 (Sum.inl v₀))
        (by simp) ∉ language B := by
      rw [← (dEquiv_iff.1 hdeq) _ h0.1]
      exact h0.2
    obtain ⟨p, hpodd, ⟨q₀, _, hqp⟩, _⟩ := (DPA.notMem_language_iff B _).1 hrejB
    exact ⟨q₀, hqp.symm ▸ hpodd⟩
  obtain ⟨q_odd, hq_odd⟩ := hodd_ex
  let E_B : Finset (Fin m) := Finset.univ.filter fun q => Even (B.prio q)
  have hq_not_in : q_odd ∉ E_B := by
    simp only [E_B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.not_even_iff_odd.2 hq_odd
  have hcard_E : E_B.card ≤ k := by
    have hss : E_B ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.subset_univ _, fun heq => hq_not_in (heq ▸ Finset.mem_univ q_odd)⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have heven_ex : ∀ v : V, ∃ q : Fin m, q ∈ (B.run (ωSequence.const (Sum.inl v))).infOcc ∧
      q ∈ E_B := by
    intro v
    have haccB : ωSequence.const (Sum.inl v) ∈ language B :=
      (dEquiv_iff.1 hdeq _ (const_inl_notMem_dontCare G v)).1 (const_inl_mem_graphDPA v)
    obtain ⟨p, hpe, ⟨q, hqinf, hqp⟩, _⟩ := (DPA.mem_language_iff B _).1 haccB
    exact ⟨q, hqinf, Finset.mem_filter.2 ⟨Finset.mem_univ q, hqp.symm ▸ hpe⟩⟩
  let eqvE : { q : Fin m // q ∈ E_B } ≃ Fin E_B.card :=
    (Fintype.equivFin { q : Fin m // q ∈ E_B }).trans (finCongr (Fintype.card_coe E_B))
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => Fin.castLE hcard_E (eqvE ⟨(heven_ex v).choose, (heven_ex v).choose_spec.2⟩))
    fun {u v} huv heq => ?_⟩
  have hqeq : (heven_ex u).choose = (heven_ex v).choose := by
    have h1 : eqvE ⟨(heven_ex u).choose, (heven_ex u).choose_spec.2⟩ =
        eqvE ⟨(heven_ex v).choose, (heven_ex v).choose_spec.2⟩ :=
      Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val heq)
    exact congrArg Subtype.val (eqvE.injective h1)
  set q := (heven_ex u).choose
  have hqu : q ∈ (B.run (ωSequence.const (Sum.inl u))).infOcc := (heven_ex u).choose_spec.1
  have hqv : q ∈ (B.run (ωSequence.const (Sum.inl v))).infOcc := hqeq ▸ (heven_ex v).choose_spec.1
  obtain ⟨r, a, ha, hr_mtr, ha_loop, hinf_u⟩ := const_run_loop_exact B.toDA (Sum.inl u) hqu
  obtain ⟨_, b, hb, _, hb_loop, hinf_v⟩ := const_run_loop_exact B.toDA (Sum.inl v) hqv
  let cyc : List (V ⊕ V) := List.replicate a (Sum.inl u) ++ List.replicate b (Sum.inl v)
  have hcyc : cyc ≠ [] := by simp [cyc]; omega
  let γ := upWord (List.replicate r (Sum.inl u)) cyc hcyc
  have hloop_cyc : B.toDA.mtr q cyc = q := by
    rw [FLTS.mtr_append_eq, ha_loop, hb_loop]
  have hinf_γ : (B.run γ).infOcc =
      (B.run (ωSequence.const (Sum.inl u))).infOcc ∪
        (B.run (ωSequence.const (Sum.inl v))).infOcc := by
    have hloop_inf := infOcc_run_upWord_of_loop (T := B.toDA)
      (u := List.replicate r (Sum.inl u)) (v := cyc) hcyc hr_mtr hloop_cyc
    rw [hloop_inf, hinf_u, hinf_v]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hlen : cyc.length = a + b := by simp [cyc]
      by_cases hta : t < a
      · left
        refine ⟨t, hta, ?_⟩
        rw [show cyc.take t = List.replicate t (Sum.inl u) by
          simp [cyc, List.take_append_of_le_length (show t ≤ (List.replicate a _).length by
            simp; omega), Nat.min_eq_left (Nat.le_of_lt hta)]]
      · right
        refine ⟨t - a, by omega, ?_⟩
        have htake : cyc.take t = List.replicate a (Sum.inl u) ++
            List.replicate (t - a) (Sum.inl v) := by
          simp [cyc, List.take_append, List.take_replicate, Nat.min_eq_right (show a ≤ t by omega),
            Nat.min_eq_left (show t - a ≤ b by omega)]
        rw [htake, FLTS.mtr_append_eq, ha_loop]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨t, by simp [cyc]; omega, ?_⟩
        rw [show cyc.take t = List.replicate t (Sum.inl u) by
          simp [cyc, List.take_append_of_le_length (show t ≤ (List.replicate a _).length by
            simp; omega), Nat.min_eq_left (Nat.le_of_lt ht)]]
      · refine ⟨a + t, by simp [cyc]; omega, ?_⟩
        have htake : cyc.take (a + t) = List.replicate a (Sum.inl u) ++
            List.replicate t (Sum.inl v) := by
          simp [cyc, List.take_append, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt ht)]
        rw [htake, FLTS.mtr_append_eq, ha_loop]
  have hacc_u : ωSequence.const (Sum.inl u) ∈ language B :=
    (dEquiv_iff.1 hdeq _ (const_inl_notMem_dontCare G u)).1 (const_inl_mem_graphDPA u)
  have hacc_v : ωSequence.const (Sum.inl v) ∈ language B :=
    (dEquiv_iff.1 hdeq _ (const_inl_notMem_dontCare G v)).1 (const_inl_mem_graphDPA v)
  obtain ⟨mu, hmu_e, ⟨qu, hqu_i, hqu_p⟩, hmu_le⟩ := (DPA.mem_language_iff B _).1 hacc_u
  obtain ⟨mv, hmv_e, ⟨qv, hqv_i, hqv_p⟩, hmv_le⟩ := (DPA.mem_language_iff B _).1 hacc_v
  have hacc_γ : γ ∈ language B := by
    rw [DPA.mem_language_iff, hinf_γ]
    by_cases hle : mu ≤ mv
    · exact ⟨mv, hmv_e, ⟨qv, Or.inr hqv_i, hqv_p⟩, fun s hs =>
        hs.elim (fun h => (hmu_le s h).trans hle) (fun h => hmv_le s h)⟩
    · exact ⟨mu, hmu_e, ⟨qu, Or.inl hqu_i, hqu_p⟩, fun s hs =>
        hs.elim (fun h => hmu_le s h) (fun h => (hmv_le s h).trans (Nat.le_of_not_le hle))⟩
  have hnot := periodic_adj_notMem_dontCare_and_graphDPA G huv r a b ha hb
  exact hnot.2 ((dEquiv_iff.1 hdeq _ hnot.1).2 hacc_γ)

/-- **Lemma `lem:colorG2` (`main.tex:625-645`, DPA version)**: for a finite simple graph $G$ with
at least one edge, $G$ is $k$-colorable iff every $D_G$-minimal DPA for $L(\mathcal{A}_G)$ has
at most $k + 1$ states. -/
theorem colorable_iff_dMinimalDPA_card_le [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) (k : ℕ) :
    G.Colorable k ↔
      ∀ {State : Type w} [Fintype State] (B : DPA State (V ⊕ V)),
        DEquiv (language (graphDontCareDPA G)) (language (graphDPA V)) (language B) →
        IsDMinimalDPA (language (graphDontCareDPA G)) B →
        Fintype.card State ≤ k + 1 := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨col⟩ State _ B hAB hmin
    have hC : DEquiv (language (graphDontCareDPA G)) (language B)
        (language (dcaToDPA (coloringDCA col))) := by
      rw [language_dcaToDPA]
      exact hAB.symm.trans ((language_graphDPA_eq_graphDCA (V := V)) ▸ coloringDCA_dEquiv col)
    have hle := hmin.card_le hC
    simpa [Fintype.card_option, Fintype.card_fin] using hle
  · intro hall
    have h0 : ∃ (m : ℕ) (B : DPA (Fin m) (V ⊕ V)),
        m ≤ Fintype.card (Option V) ∧
        DEquiv (language (graphDontCareDPA G)) (language (graphDPA V)) (language B) :=
      ⟨Fintype.card (Option V), dpaEquivMap (graphDPA V) (Fintype.equivFin _), le_rfl,
        by rw [language_dpaEquivMap]; exact DEquiv.refl _ _⟩
    obtain ⟨m, B, _, hdeq, hmin⟩ :=
      (exists_dMinimalDPA_card_le_iff (language (graphDontCareDPA G)) (graphDPA V) _).2 h0
    let Bu : DPA (ULift.{w} (Fin m)) (V ⊕ V) := dpaEquivMap B Equiv.ulift.symm
    have hdeq_u : DEquiv (language (graphDontCareDPA G)) (language (graphDPA V)) (language Bu) := by
      rwa [language_dpaEquivMap]
    have hmin_u : IsDMinimalDPA (language (graphDontCareDPA G)) Bu := by
      rw [isDMinimalDPA_iff] at hmin ⊢
      intro n hn C hC
      rw [Fintype.card_ulift] at hn
      rw [language_dpaEquivMap] at hC
      exact hmin n hn C hC
    have hm : m ≤ k + 1 := by
      simpa [Fintype.card_ulift, Fintype.card_fin] using hall Bu hdeq_u hmin_u
    exact colorable_of_dEquiv_dpa hE hm hdeq

/-- **Lemma `lem:colorG2` (`main.tex:625-645`, existential DPA form)**: $G$ is $k$-colorable iff
there exists a $D_G$-minimal DPA for $L(\mathcal{A}_G)$ with at most $k + 1$ states. -/
theorem colorable_iff_exists_dMinimalDPA_card_le [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : ∃ u v, G.Adj u v) (k : ℕ) :
    G.Colorable k ↔
      ∃ (m : ℕ) (B : DPA (Fin m) (V ⊕ V)),
        m ≤ k + 1 ∧
        DEquiv (language (graphDontCareDPA G)) (language (graphDPA V)) (language B) ∧
        IsDMinimalDPA (language (graphDontCareDPA G)) B := by
  rw [exists_dMinimalDPA_card_le_iff]
  constructor
  · rintro ⟨col⟩
    refine ⟨k + 1, dpaEquivMap (dcaToDPA (coloringDCA col))
      ((Fintype.equivFin (Option (Fin k))).trans (finCongr (by simp))), le_rfl, ?_⟩
    rw [language_dpaEquivMap, language_dcaToDPA, language_graphDPA_eq_graphDCA]
    exact coloringDCA_dEquiv col
  · rintro ⟨m, B, hm, hdeq⟩
    exact colorable_of_dEquiv_dpa hE hm hdeq

/-- **Lemma `lem:colorG2` (`main.tex:625-649`, DCA form)**: $G$ is $k$-colorable iff there exists
a $D_G$-minimal DCA for $L(\mathcal{A}_G)$ with at most $k + 1$ states. -/
theorem colorable_iff_exists_dMinimalDCA_card_le [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : ∃ u v, G.Adj u v) (k : ℕ) :
    G.Colorable k ↔
      ∃ (m : ℕ) (B : DCA (Fin m) (V ⊕ V)),
        m ≤ k + 1 ∧
        DEquiv (language (graphDontCareDPA G)) (language (graphDCA V)) (language B) ∧
        IsDMinimalDCA (language (graphDontCareDPA G)) B := by
  rw [exists_dMinimalDCA_card_le_iff]
  constructor
  · rintro ⟨col⟩
    refine ⟨k + 1, dcaEquivMap (coloringDCA col)
      ((Fintype.equivFin (Option (Fin k))).trans (finCongr (by simp))), le_rfl, ?_⟩
    rw [language_dcaEquivMap]
    exact coloringDCA_dEquiv col
  · rintro ⟨m, B, hm, hdeq⟩
    refine colorable_of_dEquiv_dpa hE hm (B := dcaToDPA B) ?_
    rw [language_graphDPA_eq_graphDCA, language_dcaToDPA]
    exact hdeq

/-- **Lemma `lem:colorG2` (`main.tex:625-649`, DBA form)**: $G$ is $k$-colorable iff there exists
a $D_G$-minimal DBA for $L(\overline{\mathcal{A}_G})$ with at most $k + 1$ states. -/
theorem colorable_iff_exists_dMinimalDBA_card_le [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : ∃ u v, G.Adj u v) (k : ℕ) :
    G.Colorable k ↔
      ∃ (m : ℕ) (B : DA.Buchi (Fin m) (V ⊕ V)),
        m ≤ k + 1 ∧
        DEquiv (language (graphDontCareDPA G)) (language (graphDBA V)) (language B) ∧
        IsDMinimalDBA (language (graphDontCareDPA G)) B := by
  rw [exists_dMinimalDBA_card_le_iff]
  constructor
  · rintro ⟨col⟩
    let B₀ := dcaComplDBA (coloringDCA col)
    refine ⟨k + 1, buchiEquivMap B₀
      ((Fintype.equivFin (Option (Fin k))).trans (finCongr (by simp))), le_rfl, ?_⟩
    rw [language_buchiEquivMap, language_graphDBA]
    have hB0 : language B₀ = (language (coloringDCA col))ᶜ := language_dcaComplDBA (coloringDCA col)
    rw [hB0, dEquiv_iff]
    intro γ hγD
    rw [Cslib.ωLanguage.mem_compl, Cslib.ωLanguage.mem_compl]
    exact not_congr (dEquiv_iff.1 (coloringDCA_dEquiv col) γ hγD)
  · rintro ⟨m, B, hm, hdeq⟩
    let B' := dbaComplDCA B
    refine colorable_of_dEquiv_dpa hE hm (B := dcaToDPA B') ?_
    rw [language_graphDPA_eq_graphDCA, language_dcaToDPA, language_dbaComplDCA, dEquiv_iff]
    intro γ hγD
    have h1 := dEquiv_iff.1 hdeq γ hγD
    rw [language_graphDBA, Cslib.ωLanguage.mem_compl] at h1
    rw [Cslib.ωLanguage.mem_compl]
    tauto

end GraphConstruction

end Papers.arxiv_2211_08787
