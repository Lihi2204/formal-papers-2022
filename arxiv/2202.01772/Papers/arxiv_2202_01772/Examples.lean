module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Collin, "How to find all connections
   in the Pantelides algorithm for delay differential-algebraic equations", arXiv:2202.01772,
   https://arxiv.org/abs/2202.01772. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01772.ConnectionAlgorithm

/-!
# Worked DDAE Examples and Benchmark Scenarios

Formalizes the concrete delay differential-algebraic equation (DDAE) examples and structural
shifting-graph scenarios from Sections 2, 3, 5, and 6 of Daniel Collin, *How to find all
connections in the Pantelides algorithm for delay differential-algebraic equations*
(`arXiv:2202.01772`), also demonstrating joint non-vacuity of all main definitions and theorems on
genuine DDAE instances.

## Main declarations

- **Example 2.1 / 3.4 / 5.1**:
  - `example1Occurs`, `example1Matching`, `example1_isHighestShiftMatching`, `example1_exposed`:
    3-equation DDAE $\dot x_1 = f_1$, $\dot x_1 = x_2 + f_2$,
    $0 = x_1 + x_2 + \Delta_{-\tau} x_3 + f_3$ with matching
    $\mathcal{M} = \{\{F_1,[x_1]\}, \{F_2,[x_2]\}\}$ and exposed equation $F_3$.
  - `example1_connections`, `example1_explicit_implicit`: Proves that `findAllConnections`
    produces precisely the 2 connections $\mathcal{C}_1$ (explicit in `ddaeGraph`) and
    $\mathcal{C}_2$ (implicit in `ddaeGraph`).
- **Example 5.2**:
  - `example2Occurs`, `example2Matching`, `example2_isHighestShiftMatching`, `example2_exposed`:
    4-equation DDAE $\dot x_1 = x_2 + x_3$, $\dot x_2 = x_3 + \Delta_{-\tau} x_2$,
    $\dot x_3 = x_2 + \Delta_{-\tau} x_3$, $0 = x_1 + x_2 + x_3 + \Delta_{-\tau} x_4$ with matching
    $\mathcal{M} = \{\{F_1,[x_1]\}, \{F_2,[x_2]\}, \{F_3,[x_3]\}\}$ and exposed equation $F_4$.
  - `example2Conns`, `example2_connections`, `example2_all_implicit`: Proves that
    `findAllConnections` produces precisely the 8 connections from Section 5 (all implicit).
- **Section 6 Scenarios**:
  - `scenario1Graph`, `scenario2Graph`, `scenario3Graph`, `scenarioMatching`,
    `scenarioMatching_isMatching`, `scenarioMatching_exposed`: Parametric $n \times (n - 1)$
    shifting-graph families from Section 6.
  - `scenario2_connection_count`: Proves the general formula $N = (n - 1)!$ for Scenario 2
    for every $n \ge 1$ (Table 2: $24, 120, 720, 5040, 40320, 362880$ for $n = 5, \dots, 10$).

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772v1`):
- Example 2.1, Example 3.4, Example 5.1: `example1Occurs`, `example1_connections`,
  `example1_explicit_implicit`.
- Example 5.2: `example2Occurs`, `example2_isHighestShiftMatching`, `example2_connections`,
  `example2_all_implicit`.
- Section 6 (Tables 1–3): `scenario1Graph`, `scenario2Graph`, `scenario3Graph`,
  `scenario2_connection_count`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_01772

section HelperLemmas

private theorem isAltStep_of_adj {V_E V_V : Type*} {G : BipartiteGraph V_E V_V}
    {M : Set (V_E × V_V)} {fi : V_E} {vk : V_V} {fl : V_E}
    (hadj : G.Adj fi vk) (hnot : (fi, vk) ∉ M) (hmem : (fl, vk) ∈ M) :
    IsAltStep G M fi vk fl := by
  exact (isAltStep_iff G M fi vk fl).mpr ⟨⟨hadj, hnot⟩, hmem⟩

end HelperLemmas

section Example1

/-- Variable-occurrence predicate for the 3-equation DDAE in Example 2.1 / 3.4 / 5.1:
- $F_1$ (`0`): $\dot x_1 = f_1$ (`(0, 0, 0, 1)`),
- $F_2$ (`1`): $\dot x_1 = x_2 + f_2$ (`(1, 0, 0, 1)`, `(1, 1, 0, 0)`),
- $F_3$ (`2`): $0 = x_1 + x_2 + \Delta_{-\tau} x_3 + f_3$ (`(2, 0, 0, 0)`, `(2, 1, 0, 0)`,
  `(2, 2, -1, 0)`). -/
@[nolint defsWithUnderscore]
def example1Occurs (f : Fin 3) (k : Fin 3) (p : ℤ) (q : ℕ) : Prop :=
  (f = 0 ∧ k = 0 ∧ p = 0 ∧ q = 1) ∨
  (f = 1 ∧ ((k = 0 ∧ p = 0 ∧ q = 1) ∨ (k = 1 ∧ p = 0 ∧ q = 0))) ∨
  (f = 2 ∧
    ((k = 0 ∧ p = 0 ∧ q = 0) ∨
      (k = 1 ∧ p = 0 ∧ q = 0) ∨
      (k = 2 ∧ p = -1 ∧ q = 0)))

/-- Matching $\mathcal{M} = \{\{F_1, [x_1]\}, \{F_2, [x_2]\}\}$ in Example 2.1. -/
@[nolint defsWithUnderscore]
def example1Matching : Set (Fin 3 × (Fin 3 × ℤ)) :=
  {(0, (0, 0)), (1, (1, 0))}

/-- Highest-shift matching verification for `example1Matching` in `shiftingGraph example1Occurs`. -/
theorem example1_isHighestShiftMatching :
    IsHighestShiftMatching example1Occurs example1Matching := by
  rw [isHighestShiftMatching_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨f, v⟩ hfv
    simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hfv
    rcases hfv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (shiftingGraph_adj ..).mpr ⟨by decide, 1, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact (shiftingGraph_adj ..).mpr ⟨by decide, 0, Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩
  · intro f v₁ v₂ h1 h2
    simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · intro f₁ f₂ v h1 h2
    simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  · intro f k p hfv
    simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hfv
    rcases hfv with ⟨rfl, hkp⟩ | ⟨rfl, hkp⟩
    · obtain ⟨rfl, rfl⟩ := hkp
      refine ⟨by decide, fun l hl q hocc ↦ ?_⟩
      rcases hocc with ⟨_, _, hp, _⟩ | ⟨_, ⟨_, hp, _⟩ | ⟨_, hp, _⟩⟩ |
        ⟨_, ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hk, _, _⟩⟩ <;> omega
    · obtain ⟨rfl, rfl⟩ := hkp
      refine ⟨by decide, fun l hl q hocc ↦ ?_⟩
      rcases hocc with ⟨_, hk, _, _⟩ | ⟨_, ⟨_, hp, _⟩ | ⟨_, hp, _⟩⟩ |
        ⟨_, ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hk, _, _⟩⟩ <;> omega

/-- Equation $F_3$ (`2 : Fin 3`) is exposed with respect to `example1Matching`. -/
theorem example1_exposed : IsExposed example1Matching 2 := by
  rw [isExposed_iff]
  intro v hv
  simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hv
  rcases hv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- First connection $\mathcal{C}_1 = \{(F_3, [x_2], F_2), (F_2, [x_1], F_1)\}$ in Example 2.1. -/
@[nolint defsWithUnderscore]
def example1Conn1 : Finset (Fin 3 × (Fin 3 × ℤ) × Fin 3) :=
  {(2, (1, 0), 1), (1, (0, 0), 0)}

/-- Second connection $\mathcal{C}_2 = \{(F_3, [x_1], F_1), (F_3, [x_2], F_2)\}$ in Example 2.1. -/
@[nolint defsWithUnderscore]
def example1Conn2 : Finset (Fin 3 × (Fin 3 × ℤ) × Fin 3) :=
  {(2, (0, 0), 0), (2, (1, 0), 1)}

/-- **Example 2.1 / 5.1**: `example1Conn1` and `example1Conn2` are the exact
two connections for $F_3$ with respect to `example1Matching`, and Algorithm 3
(`findAllConnections`) enumerates both with length `2`. -/
theorem example1_connections :
    IsConnection (shiftingGraph example1Occurs) example1Matching 2
      (example1Conn1 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) ∧
    IsConnection (shiftingGraph example1Occurs) example1Matching 2
      (example1Conn2 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) ∧
    (∀ C : Finset (Fin 3 × (Fin 3 × ℤ) × Fin 3),
      C ∈ findAllConnections example1_isHighestShiftMatching.isMatching 2 ↔
        C = example1Conn1 ∨ C = example1Conn2) ∧
    (findAllConnections example1_isHighestShiftMatching.isMatching 2).length = 2 := by
  have hM := example1_isHighestShiftMatching.isMatching
  have hexp := example1_exposed
  have hstep_21 : IsAltStep (shiftingGraph example1Occurs) example1Matching 2 (1, 0) 1 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)⟩)
      (by simp [example1Matching]) (by simp [example1Matching])
  have hstep_10 : IsAltStep (shiftingGraph example1Occurs) example1Matching 1 (0, 0) 0 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr ⟨by decide, 1, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩)
      (by simp [example1Matching]) (by simp [example1Matching])
  have hstep_20 : IsAltStep (shiftingGraph example1Occurs) example1Matching 2 (0, 0) 0 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr ⟨by decide, 0, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩)
      (by simp [example1Matching]) (by simp [example1Matching])
  have h1_reach : (1 : Fin 3) ∈ reachableEquations (shiftingGraph example1Occurs)
      example1Matching 2 := (mem_reachableEquations_iff ..).mpr (existsAltPath_single hexp hstep_21)
  have h0_reach : (0 : Fin 3) ∈ reachableEquations (shiftingGraph example1Occurs)
      example1Matching 2 := mem_reachableEquations_of_step hM hexp (Or.inl h1_reach) hstep_10
  have hC1 : IsConnection (shiftingGraph example1Occurs) example1Matching 2
      (example1Conn1 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) := by
    rw [isConnection_iff_transGen hM hexp]
    refine ⟨?_, ?_, ?_⟩
    · intro fi fl vk hx
      simp only [example1Conn1, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨hstep_21, Or.inr rfl⟩
      · exact ⟨hstep_10, Or.inl h1_reach⟩
    · intro fl hfl
      fin_cases fl
      · refine ⟨(1, (0, 0)), by simp [example1Conn1], ?_⟩
        intro p hp
        simp only [example1Conn1, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, h⟩ | ⟨hp1, hp2, _⟩
        · exact absurd h (by decide)
        · exact Prod.ext hp1 hp2
      · refine ⟨(2, (1, 0)), by simp [example1Conn1], ?_⟩
        intro p hp
        simp only [example1Conn1, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨hp1, hp2, _⟩ | ⟨_, _, h⟩
        · exact Prod.ext hp1 hp2
        · exact absurd h (by decide)
      · exact (notMem_reachableEquations_self hexp hfl).elim
    · intro fl hfl
      fin_cases fl
      · have h21 : Relation.TransGen
            (fun a b ↦ ∃ v, (a, v, b) ∈ (example1Conn1 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)))
            2 1 := Relation.TransGen.single ⟨(1, 0), by simp [example1Conn1]⟩
        exact h21.tail ⟨(0, 0), by simp [example1Conn1]⟩
      · exact Relation.TransGen.single ⟨(1, 0), by simp [example1Conn1]⟩
      · exact (notMem_reachableEquations_self hexp hfl).elim
  have hC2 : IsConnection (shiftingGraph example1Occurs) example1Matching 2
      (example1Conn2 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) := by
    rw [isConnection_iff_transGen hM hexp]
    refine ⟨?_, ?_, ?_⟩
    · intro fi fl vk hx
      simp only [example1Conn2, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨hstep_20, Or.inr rfl⟩
      · exact ⟨hstep_21, Or.inr rfl⟩
    · intro fl hfl
      fin_cases fl
      · refine ⟨(2, (0, 0)), by simp [example1Conn2], ?_⟩
        intro p hp
        simp only [example1Conn2, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨hp1, hp2, _⟩ | ⟨_, _, h⟩
        · exact Prod.ext hp1 hp2
        · exact absurd h (by decide)
      · refine ⟨(2, (1, 0)), by simp [example1Conn2], ?_⟩
        intro p hp
        simp only [example1Conn2, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, h⟩ | ⟨hp1, hp2, _⟩
        · exact absurd h (by decide)
        · exact Prod.ext hp1 hp2
      · exact (notMem_reachableEquations_self hexp hfl).elim
    · intro fl hfl
      fin_cases fl
      · exact Relation.TransGen.single ⟨(0, 0), by simp [example1Conn2]⟩
      · exact Relation.TransGen.single ⟨(1, 0), by simp [example1Conn2]⟩
      · exact (notMem_reachableEquations_self hexp hfl).elim
  have hclassify : ∀ C : Finset (Fin 3 × (Fin 3 × ℤ) × Fin 3),
      IsConnection (shiftingGraph example1Occurs) example1Matching 2
        (C : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) ↔
        C = example1Conn1 ∨ C = example1Conn2 := by
    intro C
    refine ⟨fun hC ↦ ?_, fun h_or ↦ h_or.elim (fun h ↦ h ▸ hC1) (fun h ↦ h ▸ hC2)⟩
    have hC_conn := (isConnection_iff ..).mp hC
    obtain ⟨⟨f0, v0⟩, h0C, h0_uniq⟩ := hC_conn.2.1 0 h0_reach
    obtain ⟨⟨f1, v1⟩, h1C, h1_uniq⟩ := hC_conn.2.1 1 h1_reach
    have h0_step := (isAltStep_iff ..).mp (hC_conn.1 h0C).1
    have h1_step := (isAltStep_iff ..).mp (hC_conn.1 h1C).1
    have hv0 : v0 = (0, 0) := by
      have hm := h0_step.2
      simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide)
    have hv1 : v1 = (1, 0) := by
      have hm := h1_step.2
      simp only [example1Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · rfl
    subst hv0; subst hv1
    have hf1_eq : f1 = 2 := by
      fin_cases f1
      · obtain ⟨_, q, hocc⟩ := (shiftingGraph_adj ..).mp h1_step.1.1
        simp [example1Occurs] at hocc
      · exfalso
        exact h1_step.1.2 (by simp [example1Matching])
      · rfl
    subst hf1_eq
    have hsub_C : ∀ x ∈ C, x = (f0, (0, 0), 0) ∨ x = (2, (1, 0), 1) := by
      intro ⟨fi, vk, fl⟩ hx
      have hfl_reach : fl ∈ reachableEquations (shiftingGraph example1Occurs) example1Matching 2 :=
        mem_reachableEquations_of_step hM hexp (hC_conn.1 hx).2 (hC_conn.1 hx).1
      fin_cases fl
      · have heq := h0_uniq (fi, vk) hx
        simp only [Prod.mk.injEq] at heq
        exact Or.inl (Prod.ext heq.1 (Prod.ext heq.2 rfl))
      · have heq := h1_uniq (fi, vk) hx
        simp only [Prod.mk.injEq] at heq
        exact Or.inr (Prod.ext heq.1 (Prod.ext heq.2 rfl))
      · exact (notMem_reachableEquations_self hexp hfl_reach).elim
    fin_cases f0
    · exfalso
      exact h0_step.1.2 (by simp [example1Matching])
    · left
      ext x
      simp only [example1Conn1, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ (hsub_C x hx).symm,
        fun hx ↦ hx.elim (fun h ↦ h ▸ h1C) (fun h ↦ h ▸ h0C)⟩
    · right
      ext x
      simp only [example1Conn2, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hsub_C x, fun hx ↦ hx.elim (fun h ↦ h ▸ h0C) (fun h ↦ h ▸ h1C)⟩
  have hiff : ∀ C : Finset (Fin 3 × (Fin 3 × ℤ) × Fin 3),
      C ∈ findAllConnections hM 2 ↔ C = example1Conn1 ∨ C = example1Conn2 :=
    fun C ↦ (findAllConnections_spec hM hexp C).trans (hclassify C)
  have hne12 : example1Conn1 ≠ example1Conn2 := by
    intro heq
    have hmem : ((1 : Fin 3), ((0 : Fin 3), (0 : ℤ)), (0 : Fin 3)) ∈ example1Conn2 :=
      heq ▸ (by simp [example1Conn1])
    simp [example1Conn2] at hmem
  have hnodup_two : [example1Conn1, example1Conn2].Nodup :=
    List.nodup_cons.mpr ⟨by simp [hne12], List.nodup_singleton _⟩
  have hperm : (findAllConnections hM 2).Perm [example1Conn1, example1Conn2] :=
    (List.perm_ext_iff_of_nodup (findAllConnections_nodup hM hexp) hnodup_two).mpr
      (fun C ↦ by simpa using hiff C)
  exact ⟨hC1, hC2, hiff, hperm.length_eq⟩

/-- **Example 2.1**: In DDAE Eq. (2.1), connection $\mathcal{C}_1$
is explicit in `ddaeGraph example1Occurs`, whereas $\mathcal{C}_2$ is implicit (requiring
differentiation of $F_3$). -/
theorem example1_explicit_implicit :
    IsExplicitConnection example1Occurs (example1Conn1 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) ∧
    IsImplicitConnection example1Occurs (example1Conn2 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) := by
  rw [isExplicitConnection_iff, isImplicitConnection_iff, isExplicitConnection_iff]
  constructor
  · intro fi fl k p hmem
    simp only [Finset.mem_coe, example1Conn1, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    · refine ⟨0, ?_, ?_⟩
      · simp [ddaeGraph_adj, example1Occurs]
      · simp [ddaeGraph_adj, example1Occurs]
    · refine ⟨1, ?_, ?_⟩
      · simp [ddaeGraph_adj, example1Occurs]
      · simp [ddaeGraph_adj, example1Occurs]
  · intro hexpl
    have hmem : ((2 : Fin 3), ((0 : Fin 3), (0 : ℤ)), (0 : Fin 3)) ∈
        (example1Conn2 : Set (Fin 3 × (Fin 3 × ℤ) × Fin 3)) := by
      simp [example1Conn2]
    obtain ⟨q, hq3, hq1⟩ := hexpl hmem
    simp only [ddaeGraph_adj, example1Occurs] at hq3 hq1
    omega

end Example1

section Example2

/-- Variable-occurrence predicate for the 4-equation DDAE in Example 5.2 (Eq. 5.3):
- $F_1$ (`0`): $\dot x_1 = x_2 + x_3$ (`(0, 0, 0, 1)`, `(0, 1, 0, 0)`, `(0, 2, 0, 0)`),
- $F_2$ (`1`): $\dot x_2 = x_3 + \Delta_{-\tau} x_2$
  (`(1, 1, 0, 1)`, `(1, 2, 0, 0)`, `(1, 1, -1, 0)`),
- $F_3$ (`2`): $\dot x_3 = x_2 + \Delta_{-\tau} x_3$
  (`(2, 2, 0, 1)`, `(2, 1, 0, 0)`, `(2, 2, -1, 0)`),
- $F_4$ (`3`): $0 = x_1 + x_2 + x_3 + \Delta_{-\tau} x_4$
  (`(3, 0, 0, 0)`, `(3, 1, 0, 0)`, `(3, 2, 0, 0)`, `(3, 3, -1, 0)`). -/
@[nolint defsWithUnderscore]
def example2Occurs (f : Fin 4) (k : Fin 4) (p : ℤ) (q : ℕ) : Prop :=
  (f = 0 ∧ ((k = 0 ∧ p = 0 ∧ q = 1) ∨ (k = 1 ∧ p = 0 ∧ q = 0) ∨ (k = 2 ∧ p = 0 ∧ q = 0))) ∨
  (f = 1 ∧ ((k = 1 ∧ p = 0 ∧ q = 1) ∨ (k = 2 ∧ p = 0 ∧ q = 0) ∨ (k = 1 ∧ p = -1 ∧ q = 0))) ∨
  (f = 2 ∧ ((k = 2 ∧ p = 0 ∧ q = 1) ∨ (k = 1 ∧ p = 0 ∧ q = 0) ∨ (k = 2 ∧ p = -1 ∧ q = 0))) ∨
  (f = 3 ∧ ((k = 0 ∧ p = 0 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ q = 0) ∨
    (k = 2 ∧ p = 0 ∧ q = 0) ∨ (k = 3 ∧ p = -1 ∧ q = 0)))

/-- Matching $\mathcal{M} = \{\{F_1, [x_1]\}, \{F_2, [x_2]\}, \{F_3, [x_3]\}\}$ in Example 5.2. -/
@[nolint defsWithUnderscore]
def example2Matching : Set (Fin 4 × (Fin 4 × ℤ)) :=
  {(0, (0, 0)), (1, (1, 0)), (2, (2, 0))}

/-- Highest-shift matching verification for `example2Matching` in `shiftingGraph example2Occurs`. -/
theorem example2_isHighestShiftMatching :
    IsHighestShiftMatching example2Occurs example2Matching := by
  rw [isHighestShiftMatching_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨f, kp⟩ hmem
    simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (shiftingGraph_adj ..).mpr ⟨by decide, 1, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
    · exact (shiftingGraph_adj ..).mpr
        ⟨by decide, 1, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩
    · exact (shiftingGraph_adj ..).mpr
        ⟨by decide, 1, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩))⟩
  · intro f kp₁ kp₂ h₁ h₂
    simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | exact absurd h (by decide)
  · intro f₁ f₂ kp h₁ h₂
    simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      first | rfl | exact absurd h (by decide)
  · intro i k p hmem
    simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      refine ⟨le_refl 0, fun i' p' q' hocc ↦ ?_⟩ <;>
      rcases hocc with
        ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩ | ⟨_, h | h | h | h⟩ <;>
      rcases h with ⟨_, hp', _⟩ <;>
      subst hp' <;>
      norm_num

/-- Equation $F_4$ (`3 : Fin 4`) is exposed with respect to `example2Matching`. -/
theorem example2_exposed : IsExposed example2Matching 3 := by
  rw [isExposed_iff]
  intro v hv
  simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hv
  rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- The 8 connections for $F_4$ with respect to `example2Matching` in Example 5.2, indexed by
`(f₁, f₂)` giving `{(F₄, [x₁], F₁), (f₁, [x₂], F₂), (f₂, [x₃], F₃)}`. -/
@[nolint defsWithUnderscore]
def example2Conn (f₁ f₂ : Fin 4) : Finset (Fin 4 × (Fin 4 × ℤ) × Fin 4) :=
  {(3, (0, 0), 0), (f₁, (1, 0), 1), (f₂, (2, 0), 2)}

/-- The explicit list of the 8 connections from Example 5.2 in `Paper_Daniel_Collin.tex`. -/
@[nolint defsWithUnderscore]
def example2Conns : List (Finset (Fin 4 × (Fin 4 × ℤ) × Fin 4)) :=
  [ example2Conn 0 1, example2Conn 0 0, example2Conn 0 3,
    example2Conn 2 0, example2Conn 3 0,
    example2Conn 3 1, example2Conn 3 3, example2Conn 2 3 ]

/-- **Example 5.2**: `example2Conns` consists of the exact 8 connections for $F_4$ with respect
to `example2Matching`, and Algorithm 3 (`findAllConnections`) enumerates all 8 without
duplicates. -/
theorem example2_connections :
    (∀ C ∈ example2Conns,
      IsConnection (shiftingGraph example2Occurs) example2Matching 3
        (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) ∧
    (∀ C : Finset (Fin 4 × (Fin 4 × ℤ) × Fin 4),
      C ∈ findAllConnections example2_isHighestShiftMatching.isMatching 3 ↔
        C ∈ example2Conns) ∧
    (findAllConnections example2_isHighestShiftMatching.isMatching 3).length = 8 := by
  have hM := example2_isHighestShiftMatching.isMatching
  have hexp := example2_exposed
  have hstep_30 : IsAltStep (shiftingGraph example2Occurs) example2Matching 3 (0, 0) 0 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩))⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_31 : IsAltStep (shiftingGraph example2Occurs) example2Matching 3 (1, 0) 1 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩))⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_32 : IsAltStep (shiftingGraph example2Occurs) example2Matching 3 (2, 0) 2 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩))⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_01 : IsAltStep (shiftingGraph example2Occurs) example2Matching 0 (1, 0) 1 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr ⟨by decide, 0, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_02 : IsAltStep (shiftingGraph example2Occurs) example2Matching 0 (2, 0) 2 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr ⟨by decide, 0, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_12 : IsAltStep (shiftingGraph example2Occurs) example2Matching 1 (2, 0) 2 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have hstep_21 : IsAltStep (shiftingGraph example2Occurs) example2Matching 2 (1, 0) 1 :=
    isAltStep_of_adj
      ((shiftingGraph_adj ..).mpr
        ⟨by decide, 0, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩))⟩)
      (by simp [example2Matching]) (by simp [example2Matching])
  have h0_reach : (0 : Fin 4) ∈ reachableEquations (shiftingGraph example2Occurs)
      example2Matching 3 := (mem_reachableEquations_iff ..).mpr (existsAltPath_single hexp hstep_30)
  have h1_reach : (1 : Fin 4) ∈ reachableEquations (shiftingGraph example2Occurs)
      example2Matching 3 := (mem_reachableEquations_iff ..).mpr (existsAltPath_single hexp hstep_31)
  have h2_reach : (2 : Fin 4) ∈ reachableEquations (shiftingGraph example2Occurs)
      example2Matching 3 := (mem_reachableEquations_iff ..).mpr (existsAltPath_single hexp hstep_32)
  have hpair_conn : ∀ f₁ f₂ : Fin 4,
      (f₁ = 0 ∨ f₁ = 2 ∨ f₁ = 3) → (f₂ = 0 ∨ f₂ = 1 ∨ f₂ = 3) → ¬ (f₁ = 2 ∧ f₂ = 1) →
      IsConnection (shiftingGraph example2Occurs) example2Matching 3
        (example2Conn f₁ f₂ : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4)) := by
    intro f₁ f₂ hf₁ hf₂ hne
    rw [isConnection_iff_transGen hM hexp]
    refine ⟨?_, ?_, ?_⟩
    · intro fi fl vk hx
      simp only [example2Conn, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨hstep_30, Or.inr rfl⟩
      · rcases hf₁ with rfl | rfl | rfl
        · exact ⟨hstep_01, Or.inl h0_reach⟩
        · exact ⟨hstep_21, Or.inl h2_reach⟩
        · exact ⟨hstep_31, Or.inr rfl⟩
      · rcases hf₂ with rfl | rfl | rfl
        · exact ⟨hstep_02, Or.inl h0_reach⟩
        · exact ⟨hstep_12, Or.inl h1_reach⟩
        · exact ⟨hstep_32, Or.inr rfl⟩
    · intro fl hfl
      fin_cases fl
      · refine ⟨(3, (0, 0)), by simp [example2Conn], ?_⟩
        intro p hp
        simp only [example2Conn, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨hp1, hp2, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Prod.ext hp1 hp2
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · refine ⟨(f₁, (1, 0)), by simp [example2Conn], ?_⟩
        intro p hp
        simp only [example2Conn, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, h⟩ | ⟨hp1, hp2, _⟩ | ⟨_, _, h⟩
        · exact absurd h (by decide)
        · exact Prod.ext hp1 hp2
        · exact absurd h (by decide)
      · refine ⟨(f₂, (2, 0)), by simp [example2Conn], ?_⟩
        intro p hp
        simp only [example2Conn, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hp1, hp2, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Prod.ext hp1 hp2
      · exact (notMem_reachableEquations_self hexp hfl).elim
    · intro fl hfl
      have hs0 : Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
          (example2Conn f₁ f₂ : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 0 :=
        Relation.TransGen.single ⟨(0, 0), by simp [example2Conn]⟩
      have hs1 : Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
          (example2Conn f₁ f₂ : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 1 := by
        rcases hf₁ with rfl | rfl | rfl
        · exact hs0.tail ⟨(1, 0), by simp [example2Conn]⟩
        · rcases hf₂ with rfl | rfl | rfl
          · have h02 : Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
                (example2Conn 2 0 : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 2 :=
              hs0.tail ⟨(2, 0), by simp [example2Conn]⟩
            exact h02.tail ⟨(1, 0), by simp [example2Conn]⟩
          · exact (hne ⟨rfl, rfl⟩).elim
          · have h32 : Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
                (example2Conn 2 3 : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 2 :=
              Relation.TransGen.single ⟨(2, 0), by simp [example2Conn]⟩
            exact h32.tail ⟨(1, 0), by simp [example2Conn]⟩
        · exact Relation.TransGen.single ⟨(1, 0), by simp [example2Conn]⟩
      have hs2 : Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
          (example2Conn f₁ f₂ : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 2 := by
        rcases hf₂ with rfl | rfl | rfl
        · exact hs0.tail ⟨(2, 0), by simp [example2Conn]⟩
        · exact hs1.tail ⟨(2, 0), by simp [example2Conn]⟩
        · exact Relation.TransGen.single ⟨(2, 0), by simp [example2Conn]⟩
      fin_cases fl
      · exact hs0
      · exact hs1
      · exact hs2
      · exact (notMem_reachableEquations_self hexp hfl).elim
  have hvalid : ∀ C ∈ example2Conns,
      IsConnection (shiftingGraph example2Occurs) example2Matching 3
        (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4)) := by
    intro C hC
    simp only [example2Conns, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_conn _ _ (by simp) (by simp) (by decide)
  have hclassify : ∀ C : Finset (Fin 4 × (Fin 4 × ℤ) × Fin 4),
      IsConnection (shiftingGraph example2Occurs) example2Matching 3
        (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4)) ↔ C ∈ example2Conns := by
    intro C
    refine ⟨fun hC ↦ ?_, hvalid C⟩
    have hC_conn := (isConnection_iff ..).mp hC
    obtain ⟨⟨f0, v0⟩, h0C, h0_uniq⟩ := hC_conn.2.1 0 h0_reach
    obtain ⟨⟨f1, v1⟩, h1C, h1_uniq⟩ := hC_conn.2.1 1 h1_reach
    obtain ⟨⟨f2, v2⟩, h2C, h2_uniq⟩ := hC_conn.2.1 2 h2_reach
    have h0_step := (isAltStep_iff ..).mp (hC_conn.1 h0C).1
    have h1_step := (isAltStep_iff ..).mp (hC_conn.1 h1C).1
    have h2_step := (isAltStep_iff ..).mp (hC_conn.1 h2C).1
    have hv0 : v0 = (0, 0) := by
      have hm := h0_step.2
      simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | exact absurd h (by decide)
    have hv1 : v1 = (1, 0) := by
      have hm := h1_step.2
      simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | exact absurd h (by decide)
    have hv2 : v2 = (2, 0) := by
      have hm := h2_step.2
      simp only [example2Matching, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | exact absurd h (by decide)
    subst hv0; subst hv1; subst hv2
    have hf0 : f0 = 3 := by
      fin_cases f0
      · exact (h0_step.1.2 (by simp [example2Matching])).elim
      · obtain ⟨_, q, hocc⟩ := (shiftingGraph_adj ..).mp h0_step.1.1
        simp [example2Occurs] at hocc
      · obtain ⟨_, q, hocc⟩ := (shiftingGraph_adj ..).mp h0_step.1.1
        simp [example2Occurs] at hocc
      · rfl
    subst hf0
    have hf1_ne : f1 ≠ 1 := fun h ↦ by
      subst h
      exact h1_step.1.2 (by simp [example2Matching])
    have hf2_ne : f2 ≠ 2 := fun h ↦ by
      subst h
      exact h2_step.1.2 (by simp [example2Matching])
    have hC_eq : C = example2Conn f1 f2 := by
      ext ⟨fi, vk, fl⟩
      simp only [example2Conn, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hfl_reach : fl ∈ reachableEquations (shiftingGraph example2Occurs)
            example2Matching 3 :=
          mem_reachableEquations_of_step hM hexp (hC_conn.1 hx).2 (hC_conn.1 hx).1
        fin_cases fl
        · have heq := h0_uniq (fi, vk) hx
          simp only [Prod.mk.injEq] at heq
          exact Or.inl (Prod.ext heq.1 (Prod.ext heq.2 rfl))
        · have heq := h1_uniq (fi, vk) hx
          simp only [Prod.mk.injEq] at heq
          exact Or.inr (Or.inl (Prod.ext heq.1 (Prod.ext heq.2 rfl)))
        · have heq := h2_uniq (fi, vk) hx
          simp only [Prod.mk.injEq] at heq
          exact Or.inr (Or.inr (Prod.ext heq.1 (Prod.ext heq.2 rfl)))
        · exact (notMem_reachableEquations_self hexp hfl_reach).elim
      · rintro (h | h | h)
        · rw [h]; exact h0C
        · rw [h]; exact h1C
        · rw [h]; exact h2C
    have htr := ((isConnection_iff_transGen hM hexp C).mp hC).2.2
    rw [hC_eq] at htr
    have hnot21 : ¬ (f1 = 2 ∧ f2 = 1) := by
      rintro ⟨rfl, rfl⟩
      have h1tr := htr 1 h1_reach
      have honly0 : ∀ y : Fin 4,
          Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈
            (example2Conn 2 1 : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) 3 y → y = 0 := by
        intro y hy
        induction hy with
        | @single b hb =>
          obtain ⟨v, hv⟩ := hb
          simp only [Finset.mem_coe, example2Conn, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at hv
          rcases hv with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rfl
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        | @tail b c _ hbc ih =>
          subst ih
          obtain ⟨v, hv⟩ := hbc
          simp only [Finset.mem_coe, example2Conn, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at hv
          rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      exact absurd (honly0 1 h1tr) (by decide)
    rw [hC_eq]
    fin_cases f1 <;> fin_cases f2 <;>
      first
      | exact (hf1_ne rfl).elim
      | exact (hf2_ne rfl).elim
      | exact (hnot21 ⟨rfl, rfl⟩).elim
      | simp [example2Conns]
  have hiff : ∀ C : Finset (Fin 4 × (Fin 4 × ℤ) × Fin 4),
      C ∈ findAllConnections hM 3 ↔ C ∈ example2Conns :=
    fun C ↦ (findAllConnections_spec hM hexp C).trans (hclassify C)
  have hnodup_list : example2Conns.Nodup := by decide
  have hperm : (findAllConnections hM 3).Perm example2Conns :=
    (List.perm_ext_iff_of_nodup (findAllConnections_nodup hM hexp) hnodup_list).mpr hiff
  exact ⟨hvalid, hiff, hperm.length_eq.trans (by decide)⟩

/-- **Example 5.2**: Every one of the 8 connections in `example2Conns` is implicit in
`ddaeGraph example2Occurs`, because $(F_4, [x_1], F_1)$ matches $x_1$ ($q=0$) in $F_4$ with
$\dot x_1$ ($q=1$) in $F_1$. -/
theorem example2_all_implicit :
    ∀ C ∈ example2Conns,
      IsImplicitConnection example2Occurs (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4)) := by
  rw [show (∀ C ∈ example2Conns,
      IsImplicitConnection example2Occurs (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4))) =
    ∀ C ∈ example2Conns, ¬ IsExplicitConnection example2Occurs (C : Set _) from by
      simp [isImplicitConnection_iff]]
  intro C hC hexpl
  rw [isExplicitConnection_iff] at hexpl
  have hmem : ((3 : Fin 4), ((0 : Fin 4), (0 : ℤ)), (0 : Fin 4)) ∈
      (C : Set (Fin 4 × (Fin 4 × ℤ) × Fin 4)) := by
    simp only [example2Conns, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [example2Conn]
  obtain ⟨q, hq4, hq1⟩ := hexpl hmem
  simp only [ddaeGraph_adj, example2Occurs] at hq4 hq1
  omega

end Example2

section ScenarioBenchmarks

/-- Shifting-graph family for **Scenario 1** of Section 6 with `m + 1`
equations (`n = m + 1`) and `m` highest-shift variables: each $F_i$ ($i < m$) is adjacent to
$v_j$ ($j < m$) iff $|i - j| \le 1$, and $F_m$ is adjacent to every $v_j$. -/
@[nolint defsWithUnderscore]
def scenario1Graph (m : ℕ) : BipartiteGraph (Fin (m + 1)) (Fin m) :=
  BipartiteGraph.ofAdj fun i j ↦
    i = Fin.last m ∨ (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1)

/-- Shifting-graph family for **Scenario 2** of Section 6 with `m + 1`
equations (`n = m + 1`) and `m` highest-shift variables: each $F_i$ ($i < m$) is adjacent to
$v_j$ iff $i \le j$, and $F_m$ is adjacent to every $v_j$. -/
@[expose, nolint defsWithUnderscore]
def scenario2Graph (m : ℕ) : BipartiteGraph (Fin (m + 1)) (Fin m) :=
  BipartiteGraph.ofAdj fun i j ↦
    i = Fin.last m ∨ i.1 ≤ j.1

/-- Complete bipartite shifting-graph family for **Scenario 3** of
Section 6 with `m + 1` equations (`n = m + 1`) and `m` highest-shift variables. -/
@[nolint defsWithUnderscore]
def scenario3Graph (m : ℕ) : BipartiteGraph (Fin (m + 1)) (Fin m) :=
  BipartiteGraph.ofAdj fun _ _ ↦ True

/-- Matching $\mathcal{M} = \{\{F_1, v_1\}, \dots, \{F_{n-1}, v_{n-1}\}\}$ from Section 6
(`i.castSucc` matched to `i` for each `i : Fin m`). -/
@[nolint defsWithUnderscore]
def scenarioMatching (m : ℕ) : Set (Fin (m + 1) × Fin m) :=
  { p | p.1 = p.2.castSucc }

/-- `scenarioMatching m` is a valid matching in every graph where `i.castSucc` is adjacent to `i`
(in particular `scenario1Graph m`, `scenario2Graph m`, and `scenario3Graph m`). -/
theorem scenarioMatching_isMatching {m : ℕ} {G : BipartiteGraph (Fin (m + 1)) (Fin m)}
    (hadj : ∀ i : Fin m, G.Adj i.castSucc i) :
    G.IsMatching (scenarioMatching m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨f, v⟩ hfv
    simp only [scenarioMatching, Set.mem_ofPred_eq] at hfv
    subst hfv
    exact hadj v
  · intro f v₁ v₂ h1 h2
    simp only [scenarioMatching, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Fin.castSucc_inj.mp h2
  · intro f₁ f₂ v h1 h2
    simp only [scenarioMatching, Set.mem_ofPred_eq] at h1 h2
    exact h1.trans h2.symm

/-- Equation $F_n = \mathrm{Fin.last}\ m$ is exposed with respect to `scenarioMatching m`. -/
theorem scenarioMatching_exposed (m : ℕ) : IsExposed (scenarioMatching m) (Fin.last m) := by
  rw [isExposed_iff]
  intro v hv
  simp only [scenarioMatching, Set.mem_ofPred_eq] at hv
  exact Fin.castSucc_ne_last v hv.symm

/-- **Section 6, Table 2**: For Scenario 2 with $n = m + 1$ equations,
the number of connections for $F_n$ equals $m! = (n - 1)!$ (giving $24, 120, 720, 5040, 40320,
362880$ for $n = 5, 6, 7, 8, 9, 10$). -/
theorem scenario2_connection_count (m : ℕ) :
    let hM : (scenario2Graph m).IsMatching (scenarioMatching m) :=
      scenarioMatching_isMatching fun _ ↦ Or.inr (Nat.le_refl _)
    (findAllConnections hM (Fin.last m)).length = m.factorial := by
  classical
  intro hM
  have hexp := scenarioMatching_exposed m
  rw [length_findAllConnections]
  dsimp only
  let _ : Fintype (Fin (m + 1)) := Fintype.ofFinite _
  have hreach_all : ∀ k : Fin m,
      k.castSucc ∈ reachableEquations (scenario2Graph m) (scenarioMatching m) (Fin.last m) := by
    intro k
    exact (mem_reachableEquations_iff ..).mpr
      (existsAltPath_single hexp
        (isAltStep_of_adj (Or.inl rfl)
          (fun h ↦ Fin.castSucc_ne_last k h.symm) (by simp [scenarioMatching])))
  let mkV (i : Fin (m + 1)) :
      ConnectionVertex (scenario2Graph m) (scenarioMatching m) (Fin.last m) :=
    ⟨i, Fin.lastCases (Or.inr rfl) (fun k ↦ Or.inl (hreach_all k)) i⟩
  have hmkV_last :
      mkV (Fin.last m) = connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m) :=
    Subtype.ext (connectionRoot_val ..).symm
  have hadj_iff : ∀ (u w : ConnectionVertex (scenario2Graph m) (scenarioMatching m) (Fin.last m)),
      (connectionDigraph (scenario2Graph m) (scenarioMatching m) (Fin.last m)).Adj u w ↔
        ∃ k : Fin m, w.1 = k.castSucc ∧ (u.1 = Fin.last m ∨ u.1.1 < k.1) := by
    intro u w
    rw [connectionDigraph_adj]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨⟨hadj, hmu⟩, hmw⟩ := (isAltStep_iff ..).mp hk
      simp only [scenarioMatching, Set.mem_ofPred_eq] at hmw hmu
      refine ⟨k, hmw, ?_⟩
      rcases hadj with hu_last | hu_le
      · exact Or.inl hu_last
      · refine Or.inr (Nat.lt_of_le_of_ne hu_le fun heq ↦ hmu ?_)
        ext
        exact heq
    · rintro ⟨k, hw_eq, hu_cond⟩
      refine ⟨k, (isAltStep_iff ..).mpr ⟨⟨?_, ?_⟩, hw_eq⟩⟩
      · rcases hu_cond with hu_last | hu_lt
        · exact Or.inl hu_last
        · exact Or.inr (Nat.le_of_lt hu_lt)
      · simp only [scenarioMatching, Set.mem_ofPred_eq]
        intro h_eq
        rcases hu_cond with hu_last | hu_lt
        · exact Fin.castSucc_ne_last k (h_eq.symm.trans hu_last)
        · rw [h_eq] at hu_lt
          exact Nat.lt_irrefl _ hu_lt
  let parentChoices := ∀ k : Fin m, { i : Fin (m + 1) // i = Fin.last m ∨ i.1 < k.1 }
  let choiceToArcs (c : parentChoices) :
      Finset (ConnectionVertex (scenario2Graph m) (scenarioMatching m) (Fin.last m) ×
        ConnectionVertex (scenario2Graph m) (scenarioMatching m) (Fin.last m)) :=
    Finset.univ.image fun k : Fin m ↦ (mkV (c k).1, mkV k.castSucc)
  have hchoice_arb : ∀ c : parentChoices,
      IsSpanningArborescence
        (connectionDigraph (scenario2Graph m) (scenarioMatching m) (Fin.last m))
        (connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m))
        (choiceToArcs c) := by
    intro c
    rw [isSpanningArborescence_iff_inDegree_and_reachable]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact (hadj_iff _ _).mpr ⟨k, rfl, (c k).2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he her
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      have hlast : k.castSucc = Fin.last m :=
        (congrArg Subtype.val her).trans (connectionRoot_val ..)
      exact Fin.castSucc_ne_last k hlast
    · intro w hwr
      have hw_ne : w.1 ≠ Fin.last m :=
        fun h ↦ hwr (Subtype.ext (h.trans (connectionRoot_val ..).symm))
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hw_ne
      rw [Finset.card_eq_one]
      refine ⟨(mkV (c k).1, mkV k.castSucc), ?_⟩
      ext e
      simp only [choiceToArcs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k', rfl⟩, he2⟩
        have hk'_eq : k' = k := Fin.castSucc_inj.mp ((congrArg Subtype.val he2).trans hk.symm)
        subst hk'_eq
        rfl
      · rintro rfl
        exact ⟨⟨k, rfl⟩, Subtype.ext hk⟩
    · intro w
      have haux : ∀ (n : ℕ), n ≤ m →
          ∀ (u : ConnectionVertex (scenario2Graph m) (scenarioMatching m) (Fin.last m)),
          u.1 = Fin.last m ∨ u.1.1 < n →
          Relation.ReflTransGen (fun a b ↦ (a, b) ∈ choiceToArcs c)
            (connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m)) u := by
        intro n
        induction n with
        | zero =>
          intro _ u hu
          rcases hu with hu_last | hu_lt
          · have hur : u = connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m) :=
              Subtype.ext (hu_last.trans (connectionRoot_val ..).symm)
            subst hur
            exact Relation.ReflTransGen.refl
          · omega
        | succ n ih =>
          intro hnm u hu
          rcases hu with hu_last | hu_lt
          · have hur : u = connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m) :=
              Subtype.ext (hu_last.trans (connectionRoot_val ..).symm)
            subst hur
            exact Relation.ReflTransGen.refl
          · have hu_ne : u.1 ≠ Fin.last m := fun h ↦ by
              rw [h, Fin.val_last] at hu_lt
              omega
            obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hu_ne
            have hu_eq : u = mkV k.castSucc := Subtype.ext hk.symm
            rw [hu_eq]
            have hparent_cond : (mkV (c k).1).1 = Fin.last m ∨ (mkV (c k).1).1.1 < n := by
              rcases (c k).2 with hp_last | hp_lt
              · exact Or.inl hp_last
              · refine Or.inr ?_
                have hval_u : u.1.1 = k.1 := by rw [← hk, Fin.val_castSucc]
                rw [hval_u] at hu_lt
                exact Nat.lt_of_lt_of_le hp_lt (Nat.le_of_lt_succ hu_lt)
            refine (ih (Nat.le_of_succ_le hnm) _ hparent_cond).tail ?_
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      refine haux m (Nat.le_refl m) w ?_
      have hcases : w.1 = Fin.last m ∨ ∃ k : Fin m, w.1 = k.castSucc :=
        Fin.lastCases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) w.1
      rcases hcases with hlast | ⟨k, hk⟩
      · exact Or.inl hlast
      · exact Or.inr (hk ▸ k.2)
  have hchoice_inj : Function.Injective choiceToArcs := by
    intro c₁ c₂ heq
    funext k
    have hmem : (mkV (c₁ k).1, mkV k.castSucc) ∈ choiceToArcs c₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨k', _, hk'_eq⟩
    have hk_eq : k' = k := Fin.castSucc_inj.mp (congrArg (fun p ↦ p.2.1) hk'_eq)
    subst hk_eq
    exact Subtype.ext (congrArg (fun p ↦ p.1.1) hk'_eq.symm)
  have hchoice_surj : ∀ B,
      IsSpanningArborescence
        (connectionDigraph (scenario2Graph m) (scenarioMatching m) (Fin.last m))
        (connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m)) B →
      ∃ c : parentChoices, choiceToArcs c = B := by
    intro B hB
    have hB_props := (isSpanningArborescence_iff_inDegree_and_reachable _ _ B).mp hB
    have hex_arc : ∀ k : Fin m, ∃ u, (u, mkV k.castSucc) ∈ B := by
      intro k
      have hne : mkV k.castSucc ≠
          connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m) := fun h ↦
        Fin.castSucc_ne_last k ((congrArg Subtype.val h).trans (connectionRoot_val ..))
      have h1 := hB_props.2.2.1 _ hne
      have hpos : 0 < (B.filter fun e ↦ e.2 = mkV k.castSucc).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨heB, he2⟩ := Finset.mem_filter.mp he
      exact ⟨e.1, he2 ▸ heB⟩
    choose u_fn hu_mem using hex_arc
    have hu_cond : ∀ k : Fin m, (u_fn k).1 = Fin.last m ∨ (u_fn k).1.1 < k.1 := by
      intro k
      obtain ⟨k', hk', hcond⟩ := (hadj_iff _ _).mp (hB_props.1 _ (hu_mem k))
      have hkk' : k = k' := Fin.castSucc_inj.mp hk'
      subst hkk'
      exact hcond
    refine ⟨fun k ↦ ⟨(u_fn k).1, hu_cond k⟩, ?_⟩
    ext ⟨a, b⟩
    constructor
    · intro hab
      rcases Finset.mem_image.mp hab with ⟨k, _, heq⟩
      rw [← heq]
      exact hu_mem k
    · intro habB
      obtain ⟨k, hb_eq, _⟩ := (hadj_iff a b).mp (hB_props.1 (a, b) habB)
      have hb_vert : b = mkV k.castSucc := Subtype.ext hb_eq
      have hbr : b ≠ connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m) := fun h ↦
        Fin.castSucc_ne_last k
          (hb_eq.symm.trans ((congrArg Subtype.val h).trans (connectionRoot_val ..)))
      have h1 := hB_props.2.2.1 b hbr
      rw [Finset.card_eq_one] at h1
      obtain ⟨e₀, he₀⟩ := h1
      have h_ab : (a, b) = e₀ := Finset.mem_singleton.mp
        (he₀ ▸ Finset.mem_filter.mpr ⟨habB, rfl⟩)
      have h_uk : (u_fn k, mkV k.castSucc) = e₀ := Finset.mem_singleton.mp
        (he₀ ▸ Finset.mem_filter.mpr ⟨hu_mem k, hb_vert.symm⟩)
      have ha_eq : a = u_fn k := congrArg Prod.fst (h_ab.trans h_uk.symm)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext ?_ hb_vert.symm⟩
      exact Subtype.ext (congrArg Subtype.val ha_eq.symm)
  have hbij : (enumSpanningTrees
      (connectionDigraph (scenario2Graph m) (scenarioMatching m) (Fin.last m))
      (connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m))).toFinset =
      Finset.univ.image choiceToArcs := by
    ext B
    simp only [List.mem_toFinset, enumSpanningTrees_spec, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨hchoice_surj B, fun ⟨c, hc⟩ ↦ hc ▸ hchoice_arb c⟩
  have hlen_eq : (enumSpanningTrees
      (connectionDigraph (scenario2Graph m) (scenarioMatching m) (Fin.last m))
      (connectionRoot (scenario2Graph m) (scenarioMatching m) (Fin.last m))).length =
      Fintype.card parentChoices := by
    rw [← List.toFinset_card_of_nodup (enumSpanningTrees_nodup _ _), hbij,
      Finset.card_image_of_injective _ hchoice_inj, Finset.card_univ]
  rw [hlen_eq, Fintype.card_pi]
  have hfiber_card : ∀ k : Fin m,
      Fintype.card { i : Fin (m + 1) // i = Fin.last m ∨ i.1 < k.1 } = k.1 + 1 := by
    intro k
    let e : { i : Fin (m + 1) // i = Fin.last m ∨ i.1 < k.1 } ≃ Fin (k.1 + 1) :=
      { toFun := fun ⟨i, hi⟩ ↦
          if hlast : i = Fin.last m then ⟨0, Nat.zero_lt_succ _⟩
          else ⟨i.1 + 1, Nat.succ_lt_succ (hi.resolve_left hlast)⟩
        invFun := fun j ↦
          if hj : j.1 = 0 then ⟨Fin.last m, Or.inl rfl⟩
          else
            have hj_lt : j.1 < k.1 + 1 := j.2
            have hk_lt : k.1 < m := k.2
            ⟨⟨j.1 - 1, by omega⟩, Or.inr (by dsimp only; omega)⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          by_cases hlast : i = Fin.last m
          · subst hlast; simp
          · simp only [hlast, dite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
        right_inv := fun j ↦ by
          by_cases hj : j.1 = 0
          · ext; simp [hj]
          · have hj_lt : j.1 < k.1 + 1 := j.2
            have hk_lt : k.1 < m := k.2
            have hne : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
              intro heq
              have hval : j.1 - 1 = m := congrArg Fin.val heq
              omega
            simp only [hj, dite_false, hne]
            ext; dsimp only; omega }
    exact (Fintype.card_congr e).trans (Fintype.card_fin (k.1 + 1))
  simp only [hfiber_card]
  have hprod : ∀ n : ℕ, (∏ i : Fin n, (i.1 + 1)) = n.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp [Fin.prod_univ_castSucc, Nat.factorial_succ, ih, Nat.mul_comm]
  exact hprod m

end ScenarioBenchmarks

end Papers.arxiv_2202_01772
