module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.CycleSchedules

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cycle and Path Combinatorial Fault-Tolerance up to 3 Errors and 4-Error Failures

This module formalizes the combinatorial fault-tolerance results for the unextended graph
purification circuit `graphCircuit` on cycles `cycleGraph k` and paths `pathGraph k` from Section
3.3 of `arXiv:2209.05391`:

- Combinatorial fault-tolerance up to `3` preparation errors on `cycleGraph k` (`k ≥ 6`) and
  `pathGraph k` (`all k : ℕ`).
- The explicit `4`-error failure pattern (`fig:path-graph`, edges `{0,1}, {1,2}, {3,4}, {4,5}`)
  producing `≥ 5` output errors (`6` on `C_6`, `5` on `C_k` for `k ≥ 7` and `P_k` for `k ≥ 6`),
  refuting full combinatorial fault-tolerance for both `cycleGraph k` and `pathGraph k` (`k ≥ 6`).

## Main declarations

- `Papers.«arxiv-2209.05391».cycleGraph_tolerant_upTo_three`: 3-error tolerance on `C_k` (`k ≥ 6`).
- `Papers.«arxiv-2209.05391».pathGraph_tolerant_upTo_three`: 3-error tolerance on `P_k` (`k : ℕ`).
- `Papers.«arxiv-2209.05391».cycleGraph_four_error_pattern`,
  `Papers.«arxiv-2209.05391».not_isCombinatoriallyFaultTolerant_cycleGraph`: 4-error failure and
  non-fault-tolerance on `C_k` (`k ≥ 6`).
- `Papers.«arxiv-2209.05391».pathGraph_four_error_pattern`,
  `Papers.«arxiv-2209.05391».not_isCombinatoriallyFaultTolerant_pathGraph`: 4-error failure and
  non-fault-tolerance on `P_k` (`k ≥ 6`).

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 3.3 (`sec:graphs`, lines 554–581, `fig:path-graph`): combinatorial fault-tolerance up
    to 3 preparation errors and the unique minimal 4-error non-fault-tolerant pattern on paths
    and long cycles.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Cycle & path fault-tolerance up to 3 errors and the 4-error non-FT pattern -/

section CycleAndPathFaultTolerance

open scoped Fin.CommRing

/-- On any cycle `cycleGraph k` (`k ≥ 6`), `graphCircuit (cycleGraph k)` is combinatorially
fault-tolerant up to `3` preparation errors. -/
theorem cycleGraph_tolerant_upTo_three (k : ℕ) (hk : 6 ≤ k) :
    IsCombinatoriallyFaultTolerantUpTo (edgeOutputs (SimpleGraph.cycleGraph k)) 3
      (circuitPerm (graphCircuit (SimpleGraph.cycleGraph k))) := by
  have : NeZero k := ⟨by omega⟩
  rw [isCombinatoriallyFaultTolerantUpTo_def]
  intro x hx
  set V_err : Finset (Fin k) := Finset.univ.filter fun v ↦ x (Sum.inl v) ≠ 0
  set E : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ x (Sum.inr (cycleEdge k (by omega) i)) ≠ 0
  set y := circuitPerm (graphCircuit (SimpleGraph.cycleGraph k)) x
  set F : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ y (Sum.inr (cycleEdge k (by omega) i)) ≠ 0
  have hnorm : hammingNorm x = V_err.card + E.card := hammingNorm_cycle_eq k (by omega) x
  have hout : outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k)) y = F.card :=
    outputErrorWeight_cycle_eq k (by omega) y
  rw [hnorm] at hx
  rw [hnorm, hout]
  suffices hdiff : (F \ E).card ≤ V_err.card + (E \ F).card by
    have h1 := Finset.card_sdiff_add_card_inter F E
    have h2 := Finset.card_sdiff_add_card_inter E F
    rw [Finset.inter_comm] at h2
    omega
  have hdet_v : ∀ v : Fin k,
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) =
        x (Sum.inl v) + x (Sum.inr (cycleEdge k (by omega) (v - 1))) +
          x (Sum.inr (cycleEdge k (by omega) v)) :=
    cycleDetect_eval_vertex k (by omega) x
  have hy_i : ∀ i : Fin k,
      y (Sum.inr (cycleEdge k (by omega) i)) =
        x (Sum.inr (cycleEdge k (by omega) i)) +
          circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl i) *
            circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i + 1)) :=
    fun i ↦ circuitPerm_graphCircuit_apply_inr_of_mk _ x _ (cycleEdge_val k (by omega) i).symm
  have hv_mem : ∀ v : Fin k, v ∈ V_err ↔ x (Sum.inl v) = 1 := fun v ↦ by
    simp [V_err, zmod2_ne_zero_iff_eq_one]
  have he_mem : ∀ i : Fin k, i ∈ E ↔ x (Sum.inr (cycleEdge k (by omega) i)) = 1 := fun i ↦ by
    simp [E, zmod2_ne_zero_iff_eq_one]
  have hf_mem : ∀ i : Fin k, i ∈ F ↔ y (Sum.inr (cycleEdge k (by omega) i)) = 1 := fun i ↦ by
    simp [F, zmod2_ne_zero_iff_eq_one]
  have hv_nmem : ∀ v : Fin k, v ∉ V_err ↔ x (Sum.inl v) = 0 := fun v ↦ by simp [V_err]
  have he_nmem : ∀ i : Fin k, i ∉ E ↔ x (Sum.inr (cycleEdge k (by omega) i)) = 0 := fun i ↦ by
    simp [E]
  have hfe_det : ∀ i : Fin k, i ∈ F \ E →
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl i) = 1 ∧
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i + 1)) = 1 := by
    intro i hi
    rcases Finset.mem_sdiff.1 hi with ⟨hiF, hiE⟩
    have hy1 := (hf_mem i).1 hiF
    have hx0 := (he_nmem i).1 hiE
    rw [hy_i i, hx0, zero_add, zmod2_mul_eq_one_iff] at hy1
    exact hy1
  by_cases hbad : ∃ i₀ ∈ F \ E, i₀ + 1 ∈ E ∧ i₀ + 1 ∈ F ∧ i₀ + 1 ∉ V_err ∧
      i₀ + 2 ∈ E ∧ i₀ + 2 ∈ F ∧ i₀ + 2 ∉ V_err
  · rcases hbad with ⟨i₀, hi₀FE, h1E, _, h1V, h2E, _, h2V⟩
    have hmk : ∀ (m : ℕ) (hm : m < 6), (⟨m, by omega⟩ : Fin k) = (m : Fin k) := fun m hm ↦
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : m < k)])
    have hshift : ∀ (a b : ℕ), a < b → b < 6 → i₀ + (a : Fin k) ≠ i₀ + (b : Fin k) :=
      fun a b hab hb ↦ by
        rw [← hmk a (by omega), ← hmk b hb]
        exact fin_add_nat_ne hab (by omega) i₀
    have h12_ne : i₀ + 1 ≠ i₀ + 2 := by simpa using hshift 1 2 (by omega) (by omega)
    obtain ⟨_, hi₀E⟩ := Finset.mem_sdiff.1 hi₀FE
    obtain ⟨hdet0, _⟩ := hfe_det i₀ hi₀FE
    have h0_or : i₀ ∈ V_err ∨ i₀ - 1 ∈ E := by
      rw [hdet_v i₀] at hdet0
      rcases zmod2_add_three_eq_one hdet0 with h | h | h
      · exact Or.inl ((hv_mem i₀).2 h)
      · exact Or.inr ((he_mem (i₀ - 1)).2 h)
      · exact False.elim (by rw [(he_nmem i₀).1 hi₀E] at h; revert h; decide)
    have hdet_only : ∀ {v : Fin k} (_ : v ∉ V_err),
        circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) = 1 →
        (v - 1 ∈ E ∧ v ∉ E) ∨ (v - 1 ∉ E ∧ v ∈ E) := by
      intro v hvV hv1
      rw [hdet_v v, (hv_nmem _).1 hvV, zero_add] at hv1
      by_cases ha : v - 1 ∈ E <;> by_cases hb : v ∈ E
      · exfalso
        rw [(he_mem _).1 ha, (he_mem _).1 hb] at hv1; revert hv1; decide
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exfalso
        rw [(he_nmem _).1 ha, (he_nmem _).1 hb] at hv1; revert hv1; decide
    have hno_2 :
        circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i₀ + 2)) ≠ 1 := by
      intro hv1
      rcases hdet_only h2V hv1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h h2E
      · exact h (by rw [show i₀ + 2 - 1 = i₀ + 1 by ring]; exact h1E)
    have h_m1_1 : i₀ - 1 ≠ i₀ + 1 := fun h ↦ hshift 0 2 (by omega) (by omega) (by
      linear_combination h)
    have h_m1_2 : i₀ - 1 ≠ i₀ + 2 := fun h ↦ hshift 0 3 (by omega) (by omega) (by
      linear_combination h)
    have h_m2_sub : i₀ - 2 ≠ i₀ - 1 ∧ i₀ - 2 ≠ i₀ + 1 ∧ i₀ - 2 ≠ i₀ + 2 :=
      ⟨fun h ↦ hshift 0 1 (by omega) (by omega) (by linear_combination h),
       fun h ↦ hshift 0 3 (by omega) (by omega) (by linear_combination h),
       fun h ↦ hshift 0 4 (by omega) (by omega) (by linear_combination h)⟩
    have h_4_ne : i₀ + 4 ≠ i₀ - 1 ∧ i₀ + 4 ≠ i₀ ∧ i₀ + 4 ≠ i₀ + 1 ∧ i₀ + 4 ≠ i₀ + 3 :=
      ⟨fun h ↦ hshift 0 5 (by omega) (by omega) (by linear_combination -h),
       fun h ↦ hshift 0 4 (by omega) (by omega) (by linear_combination -h),
       fun h ↦ hshift 1 4 (by omega) (by omega) (by linear_combination -h),
       fun h ↦ hshift 3 4 (by omega) (by omega) (by linear_combination -h)⟩
    by_cases hm1E : i₀ - 1 ∈ E
    · have hE_eq : E = {i₀ - 1, i₀ + 1, i₀ + 2} := by
        have hsub : ({i₀ - 1, i₀ + 1, i₀ + 2} : Finset (Fin k)) ⊆ E := by
          simp [Finset.insert_subset_iff, hm1E, h1E, h2E]
        have hcard3 : ({i₀ - 1, i₀ + 1, i₀ + 2} : Finset (Fin k)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h_m1_1, h_m1_2]), Finset.card_pair h12_ne]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hV_empty : V_err = ∅ := by
        have hE3 : E.card = 3 := by
          rw [hE_eq, Finset.card_insert_of_notMem (by simp [h_m1_1, h_m1_2]),
            Finset.card_pair h12_ne]
        exact Finset.card_eq_zero.1 (by omega)
      have hm1EF : i₀ - 1 ∈ E \ F := by
        refine Finset.mem_sdiff.2 ⟨hm1E, fun hm1F ↦ ?_⟩
        have hm1_v : i₀ - 1 ∉ V_err := by simp [hV_empty]
        have hm2_E : i₀ - 2 ∉ E := by
          rw [hE_eq]; simp [h_m2_sub.1, h_m2_sub.2.1, h_m2_sub.2.2]
        have hdetm1 : circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x
            (Sum.inl (i₀ - 1)) = 1 := by
          rw [hdet_v (i₀ - 1), (hv_nmem _).1 hm1_v, show i₀ - 1 - 1 = i₀ - 2 by ring,
            (he_nmem _).1 hm2_E, (he_mem _).1 hm1E]
          decide
        have hy_m1 := (hf_mem _).1 hm1F
        rw [hy_i (i₀ - 1), (he_mem _).1 hm1E, show (i₀ - 1 + 1 : Fin k) = i₀ by ring, hdetm1,
          hdet0] at hy_m1
        revert hy_m1; decide
      have hFE_sub : F \ E ⊆ {i₀} := by
        intro j hj
        obtain ⟨hdet_j, hdet_j1⟩ := hfe_det j hj
        have hdet_eq : ∀ v : Fin k,
            circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) = 1 →
            v = i₀ - 1 ∨ v = i₀ ∨ v = i₀ + 1 ∨ v = i₀ + 3 := by
          intro v hv1
          rcases hdet_only (by simp [hV_empty]) hv1 with ⟨ha, _⟩ | ⟨_, hb⟩
          · rw [hE_eq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with h | h | h
            · right; left; linear_combination h
            · exfalso; exact hno_2 ((show v = i₀ + 2 by linear_combination h) ▸ hv1)
            · right; right; right; linear_combination h
          · rw [hE_eq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with h | h | h
            · left; exact h
            · right; right; left; exact h
            · exfalso; exact hno_2 (h ▸ hv1)
        have hjF := (Finset.mem_sdiff.1 hj).2
        have hjnotE : j ≠ i₀ - 1 ∧ j ≠ i₀ + 1 ∧ j ≠ i₀ + 2 := by
          rw [hE_eq] at hjF
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjF
          exact hjF
        rcases hdet_eq j hdet_j with rfl | rfl | rfl | rfl
        · exact False.elim (hjnotE.1 rfl)
        · exact Finset.mem_singleton_self _
        · exact False.elim (hjnotE.2.1 rfl)
        · exfalso
          rcases hdet_eq (i₀ + 3 + 1) hdet_j1 with h | h | h | h
          · exact h_4_ne.1 (by linear_combination h)
          · exact h_4_ne.2.1 (by linear_combination h)
          · exact h_4_ne.2.2.1 (by linear_combination h)
          · exact h_4_ne.2.2.2 (by linear_combination h)
      have hcard_le : (F \ E).card ≤ 1 := le_trans (Finset.card_le_card hFE_sub) (by simp)
      have hEF_ge : 1 ≤ (E \ F).card := Finset.card_pos.2 ⟨i₀ - 1, hm1EF⟩
      omega
    · have hi₀V : i₀ ∈ V_err := h0_or.resolve_right hm1E
      have hV_ge1 : 1 ≤ V_err.card := Finset.card_pos.2 ⟨i₀, hi₀V⟩
      have hE_eq : E = {i₀ + 1, i₀ + 2} := by
        have hsub : ({i₀ + 1, i₀ + 2} : Finset (Fin k)) ⊆ E := by
          simp [Finset.insert_subset_iff, h1E, h2E]
        have hcard2 : ({i₀ + 1, i₀ + 2} : Finset (Fin k)).card = 2 := Finset.card_pair h12_ne
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hV_eq : V_err = {i₀} := by
        have hsub : ({i₀} : Finset (Fin k)) ⊆ V_err := Finset.singleton_subset_iff.2 hi₀V
        have hE2 : E.card = 2 := by rw [hE_eq, Finset.card_pair h12_ne]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm
      have hFE_sub : F \ E ⊆ {i₀} := by
        intro j hj
        obtain ⟨hdet_j, hdet_j1⟩ := hfe_det j hj
        have hdet_eq : ∀ v : Fin k,
            circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) = 1 →
            v = i₀ ∨ v = i₀ + 1 ∨ v = i₀ + 3 := by
          intro v hv1
          by_cases hv0 : v = i₀
          · exact Or.inl hv0
          · rcases hdet_only (by rw [hV_eq]; simp [hv0]) hv1 with ⟨ha, _⟩ | ⟨_, hb⟩
            · rw [hE_eq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with h | h
              · exfalso; exact hno_2 ((show v = i₀ + 2 by linear_combination h) ▸ hv1)
              · right; right; linear_combination h
            · rw [hE_eq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with h | h
              · right; left; exact h
              · exfalso; exact hno_2 (h ▸ hv1)
        have hjF := (Finset.mem_sdiff.1 hj).2
        have hjnotE : j ≠ i₀ + 1 ∧ j ≠ i₀ + 2 := by
          rw [hE_eq] at hjF
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjF
          exact hjF
        rcases hdet_eq j hdet_j with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hjnotE.1 rfl)
        · exfalso
          rcases hdet_eq (i₀ + 3 + 1) hdet_j1 with h | h | h
          · exact h_4_ne.2.1 (by linear_combination h)
          · exact h_4_ne.2.2.1 (by linear_combination h)
          · exact h_4_ne.2.2.2 (by linear_combination h)
      have hcard_le : (F \ E).card ≤ 1 := le_trans (Finset.card_le_card hFE_sub) (by simp)
      omega
  · push Not at hbad
    classical
    let ψ : Fin k → Fin k ⊕ Fin k := fun i ↦
      if i + 1 ∈ V_err then Sum.inl (i + 1)
      else if i + 1 ∈ F then
        if i + 2 ∈ V_err then Sum.inl (i + 2) else Sum.inr (i + 2)
      else Sum.inr (i + 1)
    have h1E_of : ∀ i ∈ F \ E, i + 1 ∉ V_err → i + 1 ∈ E := by
      intro i hi h1V
      have hdet1 := (hfe_det i hi).2
      rw [hdet_v (i + 1), (hv_nmem _).1 h1V, show i + 1 - 1 = i by ring,
        (he_nmem i).1 (Finset.mem_sdiff.1 hi).2, zero_add, zero_add] at hdet1
      exact (he_mem _).2 hdet1
    have hψ_mem : ∀ i ∈ F \ E, ψ i ∈ (V_err.disjSum (E \ F)) := by
      intro i hi
      obtain ⟨_, hdet1⟩ := hfe_det i hi
      dsimp only [ψ]
      by_cases h1V : i + 1 ∈ V_err
      · simp [h1V]
      · have h1E : i + 1 ∈ E := h1E_of i hi h1V
        by_cases h1F : i + 1 ∈ F
        · have hdet2 : circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x
              (Sum.inl (i + 2)) = 0 := by
            have hy1 := (hf_mem (i + 1)).1 h1F
            rw [hy_i (i + 1), (he_mem _).1 h1E, hdet1, one_mul,
              show i + 1 + 1 = i + 2 by ring] at hy1
            by_contra hnz
            have h1 : circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x
                (Sum.inl (i + 2)) = 1 := zmod2_ne_zero_iff_eq_one.1 hnz
            rw [h1] at hy1; revert hy1; decide
          have h2VE : i + 2 ∈ V_err ∨ i + 2 ∈ E := by
            have hdet2' :
                x (Sum.inr (cycleEdge k (by omega) (i + 1))) + x (Sum.inl (i + 2)) +
                  x (Sum.inr (cycleEdge k (by omega) (i + 2))) = 0 := by
              rw [hdet_v (i + 2), show i + 2 - 1 = i + 1 by ring] at hdet2
              rw [← hdet2]; ring
            rcases zmod2_add_three_eq_zero hdet2' ((he_mem _).1 h1E) with h | h
            · exact Or.inl ((hv_mem _).2 h)
            · exact Or.inr ((he_mem _).2 h)
          by_cases h2V : i + 2 ∈ V_err
          · simp [h1V, h1F, h2V]
          · have h2E : i + 2 ∈ E := h2VE.resolve_left h2V
            have h2F : i + 2 ∉ F := fun h2F ↦ h2V (hbad i hi h1E h1F h1V h2E h2F)
            simp [h1V, h1F, h2V, h2E, h2F]
        · simp [h1V, h1F, h1E]
    have hψ_inj : Set.InjOn ψ ↑(F \ E) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hi₁_mem : i₁ ∈ F \ E := hi₁
      have hi₂_mem : i₂ ∈ F \ E := hi₂
      dsimp only [ψ] at heq
      by_cases h1V₁ : i₁ + 1 ∈ V_err <;> by_cases h1V₂ : i₂ + 1 ∈ V_err
      · simp only [h1V₁, h1V₂, ↓reduceIte, Sum.inl.injEq] at heq
        exact add_right_cancel heq
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₂ : i₂ + 1 ∈ F
        · by_cases h2V₂ : i₂ + 2 ∈ V_err
          · simp only [h1F₂, h2V₂, ↓reduceIte, Sum.inl.injEq] at heq
            exact False.elim ((Finset.mem_sdiff.1 hi₁_mem).2
              ((show i₁ = i₂ + 1 by linear_combination heq) ▸ h1E_of i₂ hi₂_mem h1V₂))
          · simp only [h1F₂, h2V₂, ↓reduceIte] at heq; exact False.elim (Sum.inl_ne_inr heq)
        · simp only [h1F₂, ↓reduceIte] at heq; exact False.elim (Sum.inl_ne_inr heq)
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₁ : i₁ + 1 ∈ F
        · by_cases h2V₁ : i₁ + 2 ∈ V_err
          · simp only [h1F₁, h2V₁, ↓reduceIte, Sum.inl.injEq] at heq
            exact False.elim ((Finset.mem_sdiff.1 hi₂_mem).2
              ((show i₂ = i₁ + 1 by linear_combination -heq) ▸ h1E_of i₁ hi₁_mem h1V₁))
          · simp only [h1F₁, h2V₁, ↓reduceIte] at heq; exact False.elim (Sum.inr_ne_inl heq)
        · simp only [h1F₁, ↓reduceIte] at heq; exact False.elim (Sum.inr_ne_inl heq)
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₁ : i₁ + 1 ∈ F <;> by_cases h1F₂ : i₂ + 1 ∈ F
        · by_cases h2V₁ : i₁ + 2 ∈ V_err <;> by_cases h2V₂ : i₂ + 2 ∈ V_err
          · simp only [h1F₁, h1F₂, h2V₁, h2V₂, ↓reduceIte, Sum.inl.injEq] at heq
            exact add_right_cancel heq
          · simp only [h1F₁, h1F₂, h2V₁, h2V₂, ↓reduceIte] at heq
            exact False.elim (Sum.inl_ne_inr heq)
          · simp only [h1F₁, h1F₂, h2V₁, h2V₂, ↓reduceIte] at heq
            exact False.elim (Sum.inr_ne_inl heq)
          · simp only [h1F₁, h1F₂, h2V₁, h2V₂, ↓reduceIte, Sum.inr.injEq] at heq
            exact add_right_cancel heq
        · by_cases h2V₁ : i₁ + 2 ∈ V_err
          · simp only [h1F₁, h1F₂, h2V₁, ↓reduceIte] at heq; exact False.elim (Sum.inl_ne_inr heq)
          · simp only [h1F₁, h1F₂, h2V₁, ↓reduceIte, Sum.inr.injEq] at heq
            exact False.elim ((Finset.mem_sdiff.1 hi₂_mem).2
              ((show i₂ = i₁ + 1 by linear_combination -heq) ▸ h1E_of i₁ hi₁_mem h1V₁))
        · by_cases h2V₂ : i₂ + 2 ∈ V_err
          · simp only [h1F₁, h1F₂, h2V₂, ↓reduceIte] at heq; exact False.elim (Sum.inr_ne_inl heq)
          · simp only [h1F₁, h1F₂, h2V₂, ↓reduceIte, Sum.inr.injEq] at heq
            exact False.elim ((Finset.mem_sdiff.1 hi₁_mem).2
              ((show i₁ = i₂ + 1 by linear_combination heq) ▸ h1E_of i₂ hi₂_mem h1V₂))
        · simp only [h1F₁, h1F₂, ↓reduceIte, Sum.inr.injEq] at heq
          exact add_right_cancel heq
    simpa [Finset.card_disjSum] using Finset.card_le_card_of_injOn ψ hψ_mem hψ_inj

private lemma sym2_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with | _ a b =>
  induction y using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [hf h1, hf h2]
  · simp [hf h1, hf h2, Sym2.eq_swap]

/-- For any `k : ℕ`, `graphCircuit (pathGraph k)` is combinatorially fault-tolerant up to `3`
preparation errors. -/
theorem pathGraph_tolerant_upTo_three (k : ℕ) :
    IsCombinatoriallyFaultTolerantUpTo (edgeOutputs (SimpleGraph.pathGraph k)) 3
      (circuitPerm (graphCircuit (SimpleGraph.pathGraph k))) := by
  rw [isCombinatoriallyFaultTolerantUpTo_def]
  intro x hx
  let K := k + 6
  let liftV : Fin k ↪ Fin K := ⟨Fin.castAdd 6, Fin.castAdd_injective k 6⟩
  let liftE : (SimpleGraph.pathGraph k).edgeSet ↪ (SimpleGraph.cycleGraph K).edgeSet :=
    ⟨fun e ↦ ⟨e.1.map liftV, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      apply SimpleGraph.pathGraph_le_cycleGraph
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      rw [SimpleGraph.pathGraph_adj]
      rcases he with h | h <;> [left; right] <;> simp [liftV, h]⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (sym2_map_inj liftV.injective (congrArg Subtype.val h))⟩
  let liftQ : (Fin k ⊕ (SimpleGraph.pathGraph k).edgeSet) ↪
      (Fin K ⊕ (SimpleGraph.cycleGraph K).edgeSet) :=
    Function.Embedding.sumMap liftV liftE
  classical
  let xC : (Fin K ⊕ (SimpleGraph.cycleGraph K).edgeSet) → ZMod 2 := fun q ↦
    match q with
    | .inl v => if h : v.1 < k then x (Sum.inl ⟨v.1, h⟩) else 0
    | .inr e =>
      if h : e ∈ Finset.univ.image liftE then
        x (Sum.inr (Classical.choose (Finset.mem_image.1 h)))
      else 0
  have hxC_liftQ : ∀ q, xC (liftQ q) = x q := fun q ↦ by
    cases q with
    | inl v => simp [xC, liftQ, liftV]
    | inr e =>
      have him : liftE e ∈ Finset.univ.image liftE :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp only [xC, liftQ, Function.Embedding.coe_sumMap, Sum.map_inr, him, ↓reduceDIte]
      exact congrArg (fun u ↦ x (Sum.inr u))
        (liftE.injective (Classical.choose_spec (Finset.mem_image.1 him)).2)
  have hxC_off : ∀ q, q ∉ Set.range liftQ → xC q = 0 := fun q hq ↦ by
    cases q with
    | inl v =>
      have hv : ¬ v.1 < k := fun h ↦ hq ⟨Sum.inl ⟨v.1, h⟩, by simp [liftQ, liftV]⟩
      simp [xC, hv]
    | inr e =>
      have he : e ∉ Finset.univ.image liftE := fun him ↦ by
        rcases Finset.mem_image.1 him with ⟨e₀, _, rfl⟩
        exact hq ⟨Sum.inr e₀, rfl⟩
      dsimp only [xC]; exact dite_eq_right_iff.mpr (fun h ↦ False.elim (he h))
  have hnormC : hammingNorm xC = hammingNorm x := by
    simp only [hammingNorm]
    symm
    refine Finset.card_bij (fun q _ ↦ liftQ q)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rwa [hxC_liftQ])
      (fun _ _ _ _ h ↦ liftQ.injective h) ?_
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases hr : q ∈ Set.range liftQ
    · rcases hr with ⟨q₀, rfl⟩
      exact ⟨q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [← hxC_liftQ]⟩, rfl⟩
    · exact False.elim (hq (hxC_off q hr))
  have hdetC : ∀ v : Fin k,
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph K)) xC (Sum.inl (liftV v)) =
        circuitPerm (graphDetectGates (SimpleGraph.pathGraph k)) x (Sum.inl v) := by
    intro v
    rw [circuitPerm_graphDetectGates_apply_inl, circuitPerm_graphDetectGates_apply_inl,
      show xC (Sum.inl (liftV v)) = x (Sum.inl v) from hxC_liftQ (Sum.inl v)]
    congr 1
    have hsub : (incEdges (SimpleGraph.pathGraph k) v).map liftE ⊆
        incEdges (SimpleGraph.cycleGraph K) (liftV v) := fun eC heC ↦ by
      rw [Finset.mem_map] at heC
      rcases heC with ⟨eP, heP, rfl⟩
      rw [mem_incEdges_iff] at heP ⊢
      rcases eP with ⟨eP, _⟩
      induction eP using Sym2.ind with | _ a b =>
      change liftV v ∈ Sym2.map liftV s(a, b)
      rw [Sym2.map_mk, Sym2.mem_iff]
      rw [Sym2.mem_iff] at heP
      rcases heP with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [← Finset.sum_sdiff hsub]
    have hzero : (∑ eC ∈ incEdges (SimpleGraph.cycleGraph K) (liftV v) \
        (incEdges (SimpleGraph.pathGraph k) v).map liftE, xC (Sum.inr eC)) = 0 := by
      refine Finset.sum_eq_zero fun eC heC ↦ ?_
      rw [Finset.mem_sdiff, mem_incEdges_iff, Finset.mem_map] at heC
      by_cases hr : Sum.inr eC ∈ Set.range liftQ
      · rcases hr with ⟨q₀, hq₀⟩
        cases q₀ with
        | inl _ => exact False.elim (Sum.inl_ne_inr hq₀)
        | inr eP =>
          exfalso
          have heq : liftE eP = eC := Sum.inr.inj hq₀
          apply heC.2
          refine ⟨eP, ?_, heq⟩
          rw [mem_incEdges_iff]
          rcases eP with ⟨eP, _⟩
          induction eP using Sym2.ind with | _ a b =>
          have hmem := heC.1
          rw [← heq] at hmem
          change liftV v ∈ Sym2.map liftV s(a, b) at hmem
          rw [Sym2.map_mk, Sym2.mem_iff] at hmem
          rw [Sym2.mem_iff]
          rcases hmem with h | h
          · left; exact liftV.injective h
          · right; exact liftV.injective h
      · exact hxC_off (Sum.inr eC) hr
    rw [hzero, zero_add, Finset.sum_map]
    exact Finset.sum_congr rfl fun eP _ ↦ hxC_liftQ (Sum.inr eP)
  have houtC : ∀ eP : (SimpleGraph.pathGraph k).edgeSet,
      circuitPerm (graphCircuit (SimpleGraph.cycleGraph K)) xC (Sum.inr (liftE eP)) =
        circuitPerm (graphCircuit (SimpleGraph.pathGraph k)) x (Sum.inr eP) := by
    intro eP
    rcases eP with ⟨eP_sym, heP_mem⟩
    induction eP_sym using Sym2.ind with | _ a b =>
    have h1 := circuitPerm_graphCircuit_apply_inr_of_mk (SimpleGraph.cycleGraph K) xC
      (liftE ⟨s(a, b), heP_mem⟩) rfl
    have h2 := circuitPerm_graphCircuit_apply_inr_of_mk (SimpleGraph.pathGraph k) x
      ⟨s(a, b), heP_mem⟩ rfl
    rw [h1, h2,
      show xC (Sum.inr (liftE ⟨s(a, b), heP_mem⟩)) = x (Sum.inr ⟨s(a, b), heP_mem⟩) from
        hxC_liftQ (Sum.inr ⟨s(a, b), heP_mem⟩),
      hdetC a, hdetC b]
  have hle_out :
      outputErrorWeight (edgeOutputs (SimpleGraph.pathGraph k))
          (circuitPerm (graphCircuit (SimpleGraph.pathGraph k)) x) ≤
        outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph K))
          (circuitPerm (graphCircuit (SimpleGraph.cycleGraph K)) xC) := by
    simp only [outputErrorWeight_def]
    refine Finset.card_le_card_of_injOn liftQ (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ liftQ.injective h)
    rw [Finset.mem_coe, Finset.mem_filter, mem_edgeOutputs_iff] at hq
    rcases hq with ⟨⟨eP, rfl⟩, hnz⟩
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simp [liftQ], ?_⟩)
    simpa [liftQ, houtC eP] using hnz
  have hcyc := (isCombinatoriallyFaultTolerantUpTo_def _ _ _).1
    (cycleGraph_tolerant_upTo_three K (by omega)) xC (by omega)
  omega

/-- Explicit `4`-error pattern from Figure `fig:path-graph` (`edges {0,1}, {1,2}, {3,4}, {4,5}`)
producing `≥ 5` output errors (`6` on `C_6`, `5` on `C_k` for `k ≥ 7`) in
`graphCircuit (cycleGraph k)`. -/
theorem cycleGraph_four_error_pattern (k : ℕ) (hk : 6 ≤ k) :
    ∃ x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2,
      hammingNorm x = 4 ∧
      5 ≤ outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k))
        (circuitPerm (graphCircuit (SimpleGraph.cycleGraph k)) x) := by
  have : NeZero k := ⟨by omega⟩
  let x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2
    | .inl _ => 0
    | .inr e =>
      let i := (cycleEdgeEquiv k (by omega)).symm e
      if i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 then 1 else 0
  have hx_edge : ∀ i : Fin k,
      x (Sum.inr (cycleEdge k (by omega) i)) =
        if i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 then 1 else 0 := fun i ↦ by
    change (if ((cycleEdgeEquiv k (by omega)).symm (cycleEdge k (by omega) i)).1 = 0 ∨ _
      then (1 : ZMod 2) else 0) = _
    rw [cycleEdgeEquiv_symm_cycleEdge]
  have hdet_v : ∀ v : Fin k,
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) =
        x (Sum.inr (cycleEdge k (by omega) (v - 1))) + x (Sum.inr (cycleEdge k (by omega) v)) :=
    fun v ↦ by
      rw [cycleDetect_eval_vertex k (by omega) x v]
      simp [x]
  have hy_i : ∀ i : Fin k,
      circuitPerm (graphCircuit (SimpleGraph.cycleGraph k)) x
          (Sum.inr (cycleEdge k (by omega) i)) =
        x (Sum.inr (cycleEdge k (by omega) i)) +
          circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl i) *
            circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i + 1)) :=
    fun i ↦ circuitPerm_graphCircuit_apply_inr_of_mk _ x _ (cycleEdge_val k (by omega) i).symm
  let idx : Fin 5 → Fin k := fun j ↦ ⟨j.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)
  have hf_add : ∀ (a : ℕ) (ha : a + 1 < k),
      (⟨a, by omega⟩ + 1 : Fin k) = ⟨a + 1, ha⟩ := fun a ha ↦ Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt ha])
  have hf_sub : ∀ (a : ℕ) (ha : a + 1 < k),
      (⟨a + 1, ha⟩ - 1 : Fin k) = ⟨a, by omega⟩ := fun a ha ↦
    sub_eq_of_eq_add (hf_add a ha).symm
  have hdet_vals :
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl ⟨1, by omega⟩) = 0 ∧
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl ⟨2, by omega⟩) = 1 ∧
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl ⟨3, by omega⟩) = 1 ∧
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x
        (Sum.inl ⟨4, by omega⟩) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [hdet_v, hf_sub _ (by omega), hx_edge, hx_edge]; dsimp; decide
  have hy_vals : ∀ j : Fin 5,
      circuitPerm (graphCircuit (SimpleGraph.cycleGraph k)) x
        (Sum.inr (cycleEdge k (by omega) (idx j))) = 1 := by
    intro j
    rcases hdet_vals with ⟨hd1, hd2, hd3, hd4⟩
    fin_cases j
    · rw [hy_i, hf_add 0 (by omega), hd1, hx_edge]; simp [idx]
    · rw [hy_i, hf_add 1 (by omega), hd1, hx_edge]; simp [idx]
    · rw [hy_i, hf_add 2 (by omega), hd2, hd3, hx_edge]; simp [idx]
    · rw [hy_i, hf_add 3 (by omega), hd4, hx_edge]; simp [idx]
    · rw [hy_i, hf_add 4 (by omega), hd4, hx_edge]; simp [idx]
  refine ⟨x, ?_, ?_⟩
  · rw [hammingNorm_cycle_eq k (by omega) x]
    have hv0 : (Finset.univ.filter fun v : Fin k ↦ x (Sum.inl v) ≠ 0) = ∅ := by
      ext v; simp [x]
    have he4 : (Finset.univ.filter fun i : Fin k ↦
        x (Sum.inr (cycleEdge k (by omega) i)) ≠ 0) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_edge, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro h; by_contra hn; simp only [not_or] at hn
        rw [ite_eq_right_iff.mpr (fun ha ↦ False.elim (by tauto))] at h; exact h rfl
      · rintro (h | h | h | h) <;> simp [h]
    rw [hv0, Finset.card_empty, zero_add, he4,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  · rw [outputErrorWeight_cycle_eq k (by omega) _]
    have hsub : Finset.univ.image idx ⊆
        Finset.univ.filter fun i : Fin k ↦
          circuitPerm (graphCircuit (SimpleGraph.cycleGraph k)) x
            (Sum.inr (cycleEdge k (by omega) i)) ≠ 0 := by
      intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨j, _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hy_vals j]; decide⟩
    calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
      _ = (Finset.univ.image idx).card := (Finset.card_image_of_injective _ hidx_inj).symm
      _ ≤ _ := Finset.card_le_card hsub

/-- On `cycleGraph k` (`k ≥ 6`), `graphCircuit (cycleGraph k)` is not combinatorially
fault-tolerant up to `4` preparation errors. -/
theorem not_isCombinatoriallyFaultTolerantUpTo_four_cycleGraph (k : ℕ) (hk : 6 ≤ k) :
    ¬ IsCombinatoriallyFaultTolerantUpTo (edgeOutputs (SimpleGraph.cycleGraph k)) 4
      (circuitPerm (graphCircuit (SimpleGraph.cycleGraph k))) := by
  obtain ⟨x, hx4, hx5⟩ := cycleGraph_four_error_pattern k hk
  intro h
  have hle := (isCombinatoriallyFaultTolerantUpTo_def _ _ _).1 h x (le_of_eq hx4)
  omega

/-- On `cycleGraph k` (`k ≥ 6`), `graphCircuit (cycleGraph k)` is not combinatorially
fault-tolerant. -/
theorem not_isCombinatoriallyFaultTolerant_cycleGraph (k : ℕ) (hk : 6 ≤ k) :
    ¬ IsCombinatoriallyFaultTolerant (edgeOutputs (SimpleGraph.cycleGraph k))
      (circuitPerm (graphCircuit (SimpleGraph.cycleGraph k))) :=
  fun h ↦ not_isCombinatoriallyFaultTolerantUpTo_four_cycleGraph k hk (h.upTo 4)

/-- Explicit `4`-error pattern from Figure `fig:path-graph` (`edges {0,1}, {1,2}, {3,4}, {4,5}`)
producing `5` output errors on `pathGraph k` for every `k ≥ 6`. -/
theorem pathGraph_four_error_pattern (k : ℕ) (hk : 6 ≤ k) :
    ∃ x : (Fin k ⊕ (SimpleGraph.pathGraph k).edgeSet) → ZMod 2,
      hammingNorm x = 4 ∧
      outputErrorWeight (edgeOutputs (SimpleGraph.pathGraph k))
        (circuitPerm (graphCircuit (SimpleGraph.pathGraph k)) x) = 5 := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨r, rfl⟩
  let n := r + 5
  let eqv := Equiv.ofBijective (@pathFinEdge n) (pathFinEdge_bijective n)
  let x : (Fin (n + 1) ⊕ (SimpleGraph.pathGraph (n + 1)).edgeSet) → ZMod 2
    | .inl _ => 0
    | .inr e =>
      let i := eqv.symm e
      if i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 then 1 else 0
  have hx_edge : ∀ i : Fin n,
      x (Sum.inr (pathFinEdge i)) = if i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 then 1 else 0 :=
    fun i ↦ by
      have hpi : eqv.symm (pathFinEdge i) = i := by
        change eqv.symm (eqv i) = i
        exact eqv.symm_apply_apply i
      dsimp only [x]
      rw [hpi]
  have hpe_inj : Function.Injective (@pathFinEdge n) := (pathFinEdge_bijective n).1
  have hinc_path : ∀ v : Fin (n + 1),
      (∑ e ∈ incEdges (SimpleGraph.pathGraph (n + 1)) v, x (Sum.inr e)) =
        (if 0 < v.1 then
          (if v.1 - 1 = 0 ∨ v.1 - 1 = 1 ∨ v.1 - 1 = 3 ∨ v.1 - 1 = 4 then 1 else 0) else 0) +
        (if v.1 < n then
          (if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 3 ∨ v.1 = 4 then 1 else 0) else 0) := by
    intro v
    have hsplit : incEdges (SimpleGraph.pathGraph (n + 1)) v =
        (if h : 0 < v.1 then {pathFinEdge ⟨v.1 - 1, by omega⟩} else ∅) ∪
        (if h : v.1 < n then {pathFinEdge ⟨v.1, h⟩} else ∅) := by
      ext e
      obtain ⟨i, rfl⟩ := (pathFinEdge_bijective n).2 e
      simp only [mem_incEdges_iff, pathFinEdge_val, Sym2.mem_iff, Finset.mem_union]
      split_ifs with h1 h2 <;> simp [Fin.ext_iff, hpe_inj.eq_iff] <;> omega
    have hdisj : Disjoint
        (if h : 0 < v.1 then ({pathFinEdge ⟨v.1 - 1, by omega⟩} : Finset _) else ∅)
        (if h : v.1 < n then {pathFinEdge ⟨v.1, h⟩} else ∅) := by
      split_ifs with h1 h2
      · simp only [Finset.disjoint_singleton]
        intro heq; have := Fin.ext_iff.1 (hpe_inj heq); dsimp at this; omega
      all_goals simp
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · by_cases h1 : 0 < v.1
      · simp only [h1, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, hx_edge]
      · simp only [h1, ↓reduceDIte, ↓reduceIte, Finset.sum_empty]
    · by_cases h2 : v.1 < n
      · simp only [h2, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, hx_edge]
      · simp only [h2, ↓reduceDIte, ↓reduceIte, Finset.sum_empty]
  have hdet_v : ∀ v : Fin (n + 1),
      circuitPerm (graphDetectGates (SimpleGraph.pathGraph (n + 1))) x (Sum.inl v) =
        if v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 5 then 1 else 0 := by
    intro v
    rw [circuitPerm_graphDetectGates_apply_inl, show x (Sum.inl v) = 0 from rfl, zero_add,
      hinc_path]
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 ∨ 6 ≤ v.1)
      with hv | hv | hv | hv | hv | hv | hv
    · have hlt : 0 < n := by omega
      rw [hv]; simp [hlt]
    · have hlt : 1 < n := by omega
      rw [hv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]; decide
    · have hlt : 2 < n := by omega
      rw [hv]; simp [hlt]
    · have hlt : 3 < n := by omega
      rw [hv]; simp [hlt]
    · have hlt : 4 < n := by omega
      rw [hv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]; decide
    · rw [hv]
      by_cases h5 : 5 < n <;> simp [h5]
    · have h0 : 0 < v.1 := by omega
      have hp1 : ¬ (v.1 - 1 = 0 ∨ v.1 - 1 = 1 ∨ v.1 - 1 = 3 ∨ v.1 - 1 = 4) := by omega
      have hp2 : ¬ (v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 3 ∨ v.1 = 4) := by omega
      have hp3 : ¬ (v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 5) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp1 h)), zero_add,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp3 h))]
      by_cases hlt : v.1 < n
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hp2 h))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
  have hy_i : ∀ i : Fin n,
      circuitPerm (graphCircuit (SimpleGraph.pathGraph (n + 1))) x (Sum.inr (pathFinEdge i)) ≠ 0 ↔
        i.1 < 5 := by
    intro i
    rw [circuitPerm_graphCircuit_apply_inr_of_mk _ x _ (pathFinEdge_val i).symm,
      hdet_v, hdet_v, hx_edge]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ 6 ≤ i.1)
      with hi | hi | hi | hi | hi | hi | hi
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · have hp1 : ¬ (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4) := by omega
      have hp2 : i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 := by omega
      have hp3 : ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = 2 ∨ i.1 + 1 = 3 ∨ i.1 + 1 = 5) := by omega
      have hlt5 : ¬ i.1 < 5 := by omega
      dsimp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp3 h))]
      simp [hlt5]
    · have hp1 : ¬ (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4) := by omega
      have hp2 : ¬ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5) := by omega
      have hp3 : ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = 2 ∨ i.1 + 1 = 3 ∨ i.1 + 1 = 5) := by omega
      have hlt5 : ¬ i.1 < 5 := by omega
      dsimp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp2 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp3 h))]
      simp [hlt5]
  refine ⟨x, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun
        q : Fin (n + 1) ⊕ (SimpleGraph.pathGraph (n + 1)).edgeSet ↦ x q ≠ 0) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)).map
          ⟨fun i ↦ Sum.inr (pathFinEdge i), fun a b h ↦ hpe_inj (Sum.inr.inj h)⟩ := by
      ext q
      cases q with
      | inl v => simp [x]
      | inr e =>
        obtain ⟨i, rfl⟩ := (pathFinEdge_bijective n).2 e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hx_edge, ne_eq]
        constructor
        · intro h
          have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 := by
            by_contra hn
            exact h (ite_eq_right_iff.mpr (fun ha ↦ False.elim (hn ha)))
          rcases hi with h0 | h1 | h3 | h4
          · exact ⟨⟨0, by omega⟩, by simp,
              congrArg Sum.inr (congrArg pathFinEdge (Fin.ext h0.symm))⟩
          · exact ⟨⟨1, by omega⟩, by simp,
              congrArg Sum.inr (congrArg pathFinEdge (Fin.ext h1.symm))⟩
          · exact ⟨⟨3, by omega⟩, by simp,
              congrArg Sum.inr (congrArg pathFinEdge (Fin.ext h3.symm))⟩
          · exact ⟨⟨4, by omega⟩, by simp,
              congrArg Sum.inr (congrArg pathFinEdge (Fin.ext h4.symm))⟩
        · rintro ⟨a, ha, ha_eq⟩
          have hai : a = i := hpe_inj (Sum.inr.inj ha_eq)
          subst hai
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha
          rcases ha with h | h | h | h <;> simp [h]
    rw [hammingNorm, hfilt, Finset.card_map,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  · rw [outputErrorWeight_def]
    have hfilt : (edgeOutputs (SimpleGraph.pathGraph (n + 1))).filter (fun q ↦
        circuitPerm (graphCircuit (SimpleGraph.pathGraph (n + 1))) x q ≠ 0) =
        (Finset.univ : Finset (Fin 5)).map
          ⟨fun j : Fin 5 ↦ Sum.inr (pathFinEdge ⟨j.1, by omega⟩),
            fun a b h ↦ Fin.ext (by
              have := congrArg Fin.val (hpe_inj (Sum.inr.inj h))
              dsimp at this
              exact this)⟩ := by
      ext q
      rw [Finset.mem_filter, mem_edgeOutputs_iff]
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e, rfl⟩, hnz⟩
        obtain ⟨i, rfl⟩ := (pathFinEdge_bijective n).2 e
        have hi5 := (hy_i i).1 hnz
        exact ⟨⟨i.1, hi5⟩, congrArg Sum.inr (congrArg pathFinEdge (Fin.ext rfl))⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨pathFinEdge ⟨j.1, by omega⟩, rfl⟩, (hy_i ⟨j.1, by omega⟩).2 j.2⟩
    rw [hfilt, Finset.card_map, Finset.card_fin]

/-- On `pathGraph k` (`k ≥ 6`), `graphCircuit (pathGraph k)` is not combinatorially
fault-tolerant up to `4` preparation errors. -/
theorem not_isCombinatoriallyFaultTolerantUpTo_four_pathGraph (k : ℕ) (hk : 6 ≤ k) :
    ¬ IsCombinatoriallyFaultTolerantUpTo (edgeOutputs (SimpleGraph.pathGraph k)) 4
      (circuitPerm (graphCircuit (SimpleGraph.pathGraph k))) := by
  obtain ⟨x, hx4, hx5⟩ := pathGraph_four_error_pattern k hk
  intro h
  have hle := (isCombinatoriallyFaultTolerantUpTo_def _ _ _).1 h x (le_of_eq hx4)
  omega

/-- On `pathGraph k` (`k ≥ 6`), `graphCircuit (pathGraph k)` is not combinatorially
fault-tolerant. -/
theorem not_isCombinatoriallyFaultTolerant_pathGraph (k : ℕ) (hk : 6 ≤ k) :
    ¬ IsCombinatoriallyFaultTolerant (edgeOutputs (SimpleGraph.pathGraph k))
      (circuitPerm (graphCircuit (SimpleGraph.pathGraph k))) :=
  fun h ↦ not_isCombinatoriallyFaultTolerantUpTo_four_pathGraph k hk (h.upTo 4)

end CycleAndPathFaultTolerance

end Papers.arxiv_2209_05391
