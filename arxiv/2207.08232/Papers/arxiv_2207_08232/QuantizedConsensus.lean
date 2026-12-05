module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.Defs

/-!
# Multidimensional Deterministic Exact Quantized Average Consensus

This module formalizes the invariant theory, lexicographic event-trigger order, Setup 1
leading-mass analysis, source-discrepancy counterexamples, and absorbing full-mass convergence
criteria for the multidimensional deterministic exact quantized average consensus algorithm
(Section V-A, Algorithm 1) of Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and
Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with Quantized Communucation and
Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08232.exactWeightedAverage_ones_eq_exactAverage`,
  `Papers.arxiv_2207_08232.exactAverage_const`,
  `Papers.arxiv_2207_08232.achievesExactWeightedQuantizedConsensus_ones_iff`,
  `Papers.arxiv_2207_08232.weightedConvergesWithinSteps_ones_iff`,
  `Papers.arxiv_2207_08232.achievesExactQuantizedAverageConsensus_of_convergesWithinSteps`, and
`Papers.arxiv_2207_08232.achievesExactWeightedQuantizedConsensus_of_weightedConvergesWithinSteps`:
  reductions between weighted and unit-weight quantized consensus and step-bounded convergence.
- `Papers.arxiv_2207_08232.vecLexLe_refl`, `Papers.arxiv_2207_08232.vecLexLe_trans`,
  `Papers.arxiv_2207_08232.vecLexLe_antisymm`, `Papers.arxiv_2207_08232.vecLexLe_total`,
  `Papers.arxiv_2207_08232.eventTriggerPass_of_z_lt`,
  `Papers.arxiv_2207_08232.eventTriggerPass_z_le`,
  `Papers.arxiv_2207_08232.eventTriggerPass_refl`,
  `Papers.arxiv_2207_08232.eventTriggerPass_trans`,
  `Papers.arxiv_2207_08232.eventTriggerPass_antisymm`,
  `Papers.arxiv_2207_08232.eventTriggerPass_total`: linear-order properties of `vecLexLe` and
  `eventTriggerPass` (Conditions C1–C5).
- `Papers.arxiv_2207_08232.alg1TotalZ`, `Papers.arxiv_2207_08232.alg1TotalY`,
  `Papers.arxiv_2207_08232.alg1Step_totalZ_eq`, `Papers.arxiv_2207_08232.alg1Step_totalY_eq`,
  `Papers.arxiv_2207_08232.alg1WeightedRun_totalZ_eq`,
  `Papers.arxiv_2207_08232.alg1WeightedRun_totalY_eq`,
  `Papers.arxiv_2207_08232.alg1Run_totalZ_eq`, `Papers.arxiv_2207_08232.alg1Run_totalY_eq`:
  exact network-wide conservation of mass count `z` and mass vector `y`.
- `Papers.arxiv_2207_08232.alg1Step_state_mono`,
  `Papers.arxiv_2207_08232.alg1WeightedRun_state_mono`,
  `Papers.arxiv_2207_08232.alg1Run_state_mono`, `Papers.arxiv_2207_08232.alg1Run_zState_pos`,
  `Papers.arxiv_2207_08232.HasConsistentMassSupport`,
  `Papers.arxiv_2207_08232.alg1WeightedRun_state_stable_of_eq_total`,
  `Papers.arxiv_2207_08232.alg1Run_state_stable_of_eq_total`,
  `Papers.arxiv_2207_08232.convergesWithinSteps_of_full_mass_at`,
  `Papers.arxiv_2207_08232.weightedConvergesWithinSteps_of_full_mass_at`,
  `Papers.arxiv_2207_08232.convergesWithinSteps_const`: lexicographic state monotonicity,
  denominator positivity, support consistency, and absorbing full-mass exact consensus.
- `Papers.arxiv_2207_08232.HasComponentwiseLeadingMass`,
  `Papers.arxiv_2207_08232.HasLexLeadingMass`,
  `Papers.arxiv_2207_08232.hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton`,
  `Papers.arxiv_2207_08232.exists_hasLexLeadingMass`,
  `Papers.arxiv_2207_08232.leadingMass_eventTriggerPass`,
  `Papers.arxiv_2207_08232.not_hasComponentwiseLeadingMass_counterexample`,
  `Papers.arxiv_2207_08232.literal_c2_c5_pass_bug_counterexample`,
  `Papers.arxiv_2207_08232.exists_nontrivial_alg1_convergence_within_nm_sq`: Setup 1 leading-mass
  relations, Section V-A discrepancy counterexamples, and concrete multidimensional convergence on
  `Digraph.cycleFinThree`.

## Source correspondence

- `Paper.tex`:
  - Section V-A: event-trigger order, mass conservation, state monotonicity,
    denominator positivity, and absorbing full-mass consensus.
  - Definition 1:
    `exactWeightedAverage_ones_eq_exactAverage`, `exactAverage_const`,
    `achievesExactWeightedQuantizedConsensus_ones_iff`, `weightedConvergesWithinSteps_ones_iff`,
    `achievesExactQuantizedAverageConsensus_of_convergesWithinSteps`,
    `achievesExactWeightedQuantizedConsensus_of_weightedConvergesWithinSteps`.
  - Setup 1:
    `HasComponentwiseLeadingMass`, `HasLexLeadingMass`,
    `hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton`,
    `exists_hasLexLeadingMass`, `leadingMass_eventTriggerPass`,
    `leadingMass_eventTriggerPass_of_merge`.
  - Section V-A finite-time convergence:
    `convergesWithinSteps_of_full_mass_at`, `weightedConvergesWithinSteps_of_full_mass_at`,
    `convergesWithinSteps_const`, `exists_nontrivial_alg1_convergence_within_nm_sq`.

## Formalization Notes

1. **Setup 1 componentwise vs. lexicographic leading-mass comparison**:
   In `arXiv:2207.08232v1`, Setup 1 requires a
   `z`-maximizing node `v_j` whose mass vector satisfies
   `y_{j(\mathrm{dim}_j)}[\mu_1] \ge y_{j'(\mathrm{dim}_j)}[\mu_1]` simultaneously across all
   coordinates `\mathrm{dim}_j \in \{1, \dots, d\}`. While equivalent to the lexicographic
   comparison when `d \le 1` (`hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton`),
   for `d \ge 2` componentwise order on `\mathbb{Z}^d` is only partial whereas Conditions C3–C5
   compare vectors lexicographically. On `Digraph.cycleFinThree` (`n = 3 > 2`, `d = 2`) with
   initial states `(1, 0)`, `(0, 1)`, `(0, 0)`, no node satisfies
   after initial reception (`not_hasComponentwiseLeadingMass_counterexample`), whereas
   `HasLexLeadingMass` holds on every finite nonempty network (`exists_hasLexLeadingMass`) and
   guarantees event-trigger firing (`leadingMass_eventTriggerPass`).
2. **Algorithm 1 C2/C5 `dim_j = 0` vs. `pass_j = 0` pseudocode update**:
   In Algorithm 1 (Iteration Steps 2–4, lines 780–787 of `Paper.tex`), Step 2 sets `pass_j = 1`,
   while branches C2 and C5 set `dim_j = 0, break` without setting `pass_j = 0`. Taken literally,
   `pass_j` stays `1` in Step 4 when `z_j[\mu+1] = 0 < z_j^s[\mu]`, overwriting `z_j^s[\mu+1] = 0`
   (`literal_c2_c5_pass_bug_counterexample`). Requiring `0 < z_j[\mu+1]` and `eventTriggerPass` in
   `alg1Fires` repairs C2/C5 and preserves `1 \le z_j^s[\mu]` (`alg1Run_zState_pos`).
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function

/-! ### Exact Average and Consensus Equivalences -/

section ExactAverage
variable {V : Type*} {d : ℕ}

/-- With unit initial weights `z₀ l = 1` for all `l : V`, `exactWeightedAverage` reduces to
`exactAverage`. -/
@[simp] theorem exactWeightedAverage_ones_eq_exactAverage [Fintype V] (y₀ : V → Fin d → ℤ) :
    exactWeightedAverage y₀ (fun _ ↦ 1) = exactAverage y₀ := by ext a; simp

/-- On a nonempty finite vertex set, the exact average of a constant initial state `fun _ ↦ c` is
`fun a ↦ (c a : ℝ)`. -/
@[simp] theorem exactAverage_const [Fintype V] [Nonempty V] (c : Fin d → ℤ) :
    exactAverage (fun _ : V ↦ c) = fun a ↦ (c a : ℝ) := by
  ext a
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mul_div_cancel_left₀ _ hcard]

/-- For unit weights `z₀ = fun _ ↦ 1` on a nonempty vertex set,
`AchievesExactWeightedQuantizedConsensus` reduces to `AchievesExactQuantizedAverageConsensus` once
denominators remain positive. -/
theorem achievesExactWeightedQuantizedConsensus_ones_iff [Fintype V] [Nonempty V]
    (zTrajectory : ℕ → V → ℤ) (hz : ∀ μ j, 0 < zTrajectory μ j)
    (qTrajectory : ℕ → V → Fin d → ℝ) (y₀ : V → Fin d → ℤ) :
    AchievesExactWeightedQuantizedConsensus zTrajectory qTrajectory y₀ (fun _ ↦ 1) ↔
      AchievesExactQuantizedAverageConsensus qTrajectory y₀ := by
  simp [Fintype.card_pos, hz]

/-- Finite-time convergence of `alg1Run` within `bound` steps implies exact quantized average
consensus (`AchievesExactQuantizedAverageConsensus`). -/
theorem achievesExactQuantizedAverageConsensus_of_convergesWithinSteps [Fintype V] [DecidableEq V]
    {G : Digraph V} {rr : V → ℕ → V} {y₀ : V → Fin d → ℤ} {bound : ℕ}
    (h : ConvergesWithinSteps G rr y₀ bound) :
    AchievesExactQuantizedAverageConsensus (fun μ j ↦ (alg1Run G rr y₀ μ).qState j) y₀ := by
  rw [convergesWithinSteps_iff] at h; rw [achievesExactQuantizedAverageConsensus_iff]
  rcases h with ⟨S_t, _, hS⟩; exact ⟨S_t, hS⟩

/-- Finite-time convergence of `alg1WeightedRun` within `bound` steps implies exact weighted
quantized consensus (`AchievesExactWeightedQuantizedConsensus`). -/
theorem achievesExactWeightedQuantizedConsensus_of_weightedConvergesWithinSteps [Fintype V]
    [DecidableEq V] {G : Digraph V} {rr : V → ℕ → V} {y₀ : V → Fin d → ℤ} {z₀ : V → ℤ}
    {bound : ℕ} (h : WeightedConvergesWithinSteps G rr y₀ z₀ bound) :
    AchievesExactWeightedQuantizedConsensus
      (fun μ j ↦ (alg1WeightedRun G rr y₀ z₀ μ).zState j)
      (fun μ j ↦ (alg1WeightedRun G rr y₀ z₀ μ).qState j) y₀ z₀ := by
  rw [weightedConvergesWithinSteps_iff] at h; rw [achievesExactWeightedQuantizedConsensus_iff]
  rcases h with ⟨hpos, S_t, _, hS⟩; exact ⟨hpos, S_t, hS⟩

end ExactAverage

/-! ### Lexicographic and Event-Trigger Order Properties -/

section EventTriggerOrder
variable {d : ℕ}

/-- Reflexivity of `vecLexLe`. -/
theorem vecLexLe_refl (u : Fin d → ℤ) : vecLexLe u u := by rw [vecLexLe_iff]

/-- Transitivity of `vecLexLe`. -/
theorem vecLexLe_trans {u v w : Fin d → ℤ} (huv : vecLexLe u v) (hvw : vecLexLe v w) :
    vecLexLe u w := by rw [vecLexLe_iff] at huv hvw ⊢; exact le_trans huv hvw

/-- Antisymmetry of `vecLexLe`. -/
theorem vecLexLe_antisymm {u v : Fin d → ℤ} (huv : vecLexLe u v) (hvu : vecLexLe v u) :
    u = v := by rw [vecLexLe_iff] at huv hvu; exact toLex.injective (le_antisymm huv hvu)

/-- Totality of `vecLexLe`. -/
theorem vecLexLe_total (u v : Fin d → ℤ) : vecLexLe u v ∨ vecLexLe v u := by
  simp only [vecLexLe_iff]; exact le_total (toLex u) (toLex v)

/-- Condition C1: a strict increase in the mass count `zStored < zNew` triggers `eventTriggerPass`.
-/
theorem eventTriggerPass_of_z_lt {zNew zStored : ℤ} (yNew yStored : Fin d → ℤ)
    (h : zStored < zNew) : eventTriggerPass zNew yNew zStored yStored := by
  rw [eventTriggerPass_iff]; exact .inl h

/-- Whenever `eventTriggerPass zNew yNew zStored yStored` holds, the mass count does not decrease
(`zStored ≤ zNew`). -/
theorem eventTriggerPass_z_le {zNew zStored : ℤ} {yNew yStored : Fin d → ℤ}
    (h : eventTriggerPass zNew yNew zStored yStored) : zStored ≤ zNew := by
  rw [eventTriggerPass_iff] at h; rcases h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.symm.le]

/-- Reflexivity of `eventTriggerPass` (all-coordinate equality in Condition C4). -/
theorem eventTriggerPass_refl (z : ℤ) (y : Fin d → ℤ) : eventTriggerPass z y z y := by
  rw [eventTriggerPass_iff]; exact .inr ⟨rfl, le_rfl⟩

/-- Transitivity of `eventTriggerPass`. -/
theorem eventTriggerPass_trans {z₁ z₂ z₃ : ℤ} {y₁ y₂ y₃ : Fin d → ℤ}
    (h₁₂ : eventTriggerPass z₁ y₁ z₂ y₂) (h₂₃ : eventTriggerPass z₂ y₂ z₃ y₃) :
    eventTriggerPass z₁ y₁ z₃ y₃ := by
  rw [eventTriggerPass_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with hlt₁₂ | ⟨rfl, hle₁₂⟩ <;> rcases h₂₃ with hlt₂₃ | ⟨rfl, hle₂₃⟩
  exacts [.inl (lt_trans hlt₂₃ hlt₁₂), .inl hlt₁₂, .inl hlt₂₃, .inr ⟨rfl, le_trans hle₂₃ hle₁₂⟩]

/-- Antisymmetry of `eventTriggerPass`. -/
theorem eventTriggerPass_antisymm {z₁ z₂ : ℤ} {y₁ y₂ : Fin d → ℤ}
    (h₁₂ : eventTriggerPass z₁ y₁ z₂ y₂) (h₂₁ : eventTriggerPass z₂ y₂ z₁ y₁) :
    z₁ = z₂ ∧ y₁ = y₂ := by
  rw [eventTriggerPass_iff] at h₁₂ h₂₁
  rcases h₁₂ with hlt₁₂ | ⟨rfl, hle₁₂⟩ <;> rcases h₂₁ with hlt₂₁ | ⟨heq, hle₂₁⟩
  exacts [absurd (lt_trans hlt₁₂ hlt₂₁) (lt_irrefl _), absurd (heq ▸ hlt₁₂) (lt_irrefl _),
    absurd hlt₂₁ (lt_irrefl _), ⟨rfl, toLex.injective (le_antisymm hle₂₁ hle₁₂)⟩]

/-- Totality of `eventTriggerPass`: any two mass pairs `(z₁, y₁)` and `(z₂, y₂)` are comparable. -/
theorem eventTriggerPass_total (z₁ : ℤ) (y₁ : Fin d → ℤ) (z₂ : ℤ) (y₂ : Fin d → ℤ) :
    eventTriggerPass z₁ y₁ z₂ y₂ ∨ eventTriggerPass z₂ y₂ z₁ y₁ := by
  simp only [eventTriggerPass_iff]
  rcases lt_trichotomy z₂ z₁ with hlt | rfl | hgt
  · exact .inl (.inl hlt)
  · rcases le_total (toLex y₂) (toLex y₁) with hle | hle
    exacts [.inl (.inr ⟨rfl, hle⟩), .inr (.inr ⟨rfl, hle⟩)]
  · exact .inr (.inl hgt)

end EventTriggerOrder

/-! ### Mass Conservation, State Monotonicity, and Absorbing Consensus -/

section Invariants
variable {V : Type*} {d : ℕ}

/-- Total active mass count `∑ j : V, alg1PostReceiveZ G st j` circulating across all node buffers
and in-neighborhood channels in state `st`. -/
noncomputable def alg1TotalZ [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) : ℤ :=
  ∑ j : V, alg1PostReceiveZ G st j

lemma alg1TotalZ_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) :
    alg1TotalZ G st = ∑ j : V, alg1PostReceiveZ G st j := by rfl

/-- Total active mass vector `∑ j : V, alg1PostReceiveY G st j` circulating across all node buffers
and in-neighborhood channels in state `st`. -/
noncomputable def alg1TotalY [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) :
    Fin d → ℤ :=
  ∑ j : V, alg1PostReceiveY G st j

lemma alg1TotalY_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) :
    alg1TotalY G st = ∑ j : V, alg1PostReceiveY G st j := by rfl

private lemma sum_inNeighborSet_ite_eq [Fintype V] [DecidableEq V] {M : Type*}
    [AddCommMonoid M] (G : Digraph V) (target : V → V) (htarget : ∀ i, G.Adj i (target i))
    (P : V → Prop) [DecidablePred P] (val : V → M) :
    (by
      classical
      exact ∑ j : V, ∑ i ∈ (G.inNeighborSet j).toFinset,
        (if P i ∧ target i = j then val i else 0)) =
      ∑ i : V, if P i then val i else 0 := by
  classical
  have hswap :
      (∑ j : V, ∑ i ∈ (G.inNeighborSet j).toFinset,
          (if P i ∧ target i = j then val i else 0)) =
        ∑ i : V, ∑ j : V, if G.Adj i j then (if P i ∧ target i = j then val i else 0) else 0 := by
    rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hset : (G.inNeighborSet j).toFinset = Finset.univ.filter (fun i ↦ G.Adj i j) := by
      ext i; simp [Digraph.mem_inNeighborSet_iff]
    rw [hset, Finset.sum_filter]
  rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      (∑ j : V, if G.Adj i j then (if P i ∧ target i = j then val i else 0) else 0) =
        ∑ j : V, if j = target i then (if P i then val i else 0) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = target i
    · subst hj; simp [htarget i]
    · simp [hj, Ne.symm hj]
  rw [hinner, Finset.sum_ite_eq' Finset.univ (target i)]; simp

/-- At initialization `alg1WeightedInit`, total network mass count equals
`∑ j : V, if 0 < z₀ j then z₀ j else 0` whenever `rr j 0` is an out-neighbor of `j`. -/
theorem alg1WeightedInit_totalZ_eq_raw [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    alg1TotalZ G (alg1WeightedInit rr y₀ z₀) = ∑ j : V, if 0 < z₀ j then z₀ j else 0 := by
  classical
  rw [alg1TotalZ_def]
  simp only [alg1PostReceiveZ_def, alg1WeightedInit_zBuf, alg1WeightedInit_zMsg, zero_add]
  exact sum_inNeighborSet_ite_eq G (fun i ↦ rr i 0) (fun i ↦ hrr i 0) (fun i ↦ 0 < z₀ i) z₀

/-- At initialization `alg1WeightedInit` with nonnegative weights `0 ≤ z₀ j`, total network mass
count equals `∑ j : V, z₀ j`. -/
theorem alg1WeightedInit_totalZ_eq [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀ : ∀ j, 0 ≤ z₀ j) : alg1TotalZ G (alg1WeightedInit rr y₀ z₀) = ∑ j : V, z₀ j := by
  rw [alg1WeightedInit_totalZ_eq_raw G rr hrr y₀ z₀]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hpos; exacts [rfl, (le_antisymm (not_lt.mp hpos) (hz₀ j)).symm]

/-- At initialization `alg1WeightedInit`, total network mass vector equals
`∑ j : V, if 0 < z₀ j then y₀ j else 0` whenever `rr j 0` is an out-neighbor of `j`. -/
theorem alg1WeightedInit_totalY_eq [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    alg1TotalY G (alg1WeightedInit rr y₀ z₀) = ∑ j : V, if 0 < z₀ j then y₀ j else 0 := by
  classical
  rw [alg1TotalY_def]
  simp only [alg1PostReceiveY_def, alg1WeightedInit_yBuf, alg1WeightedInit_yMsg, zero_add]
  exact sum_inNeighborSet_ite_eq G (fun i ↦ rr i 0) (fun i ↦ hrr i 0) (fun i ↦ 0 < z₀ i) y₀

/-- One synchronous step of Algorithm 1 preserves `alg1TotalZ` whenever `rr j tr` is always an
out-neighbor of `j`. -/
theorem alg1Step_totalZ_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (st : QuantizedConsensusState V d) :
    alg1TotalZ G (alg1Step G rr st) = alg1TotalZ G st := by
  classical
  rw [alg1TotalZ_def]
  have hexpand :
      (∑ j : V, alg1PostReceiveZ G (alg1Step G rr st) j) =
        ∑ j : V, ((if alg1Fires G st j then 0 else alg1PostReceiveZ G st j) +
          ∑ i ∈ (G.inNeighborSet j).toFinset,
            if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveZ G st i else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alg1PostReceiveZ_def, alg1Step_zBuf]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ alg1Step_zMsg G rr st j i)
  rw [hexpand, Finset.sum_add_distrib,
    sum_inNeighborSet_ite_eq G (fun i ↦ rr i (st.tr i)) (fun i ↦ hrr i (st.tr i))
      (alg1Fires G st) (alg1PostReceiveZ G st),
    ← Finset.sum_add_distrib, alg1TotalZ_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

/-- One synchronous step of Algorithm 1 preserves `alg1TotalY` whenever `rr j tr` is always an
out-neighbor of `j`. -/
theorem alg1Step_totalY_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (st : QuantizedConsensusState V d) :
    alg1TotalY G (alg1Step G rr st) = alg1TotalY G st := by
  classical
  rw [alg1TotalY_def]
  have hexpand :
      (∑ j : V, alg1PostReceiveY G (alg1Step G rr st) j) =
        ∑ j : V, ((if alg1Fires G st j then 0 else alg1PostReceiveY G st j) +
          ∑ i ∈ (G.inNeighborSet j).toFinset,
            if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveY G st i else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alg1PostReceiveY_def, alg1Step_yBuf]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ alg1Step_yMsg G rr st j i)
  rw [hexpand, Finset.sum_add_distrib,
    sum_inNeighborSet_ite_eq G (fun i ↦ rr i (st.tr i)) (fun i ↦ hrr i (st.tr i))
      (alg1Fires G st) (alg1PostReceiveY G st),
    ← Finset.sum_add_distrib, alg1TotalY_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

/-- At every step `μ : ℕ` of `alg1WeightedRun`, the total circulating mass count equals
`∑ j : V, z₀ j` whenever `∀ j, 0 ≤ z₀ j` and `∀ j tr, G.Adj j (rr j tr)`. -/
theorem alg1WeightedRun_totalZ_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀ : ∀ j, 0 ≤ z₀ j) (μ : ℕ) :
    alg1TotalZ G (alg1WeightedRun G rr y₀ z₀ μ) = ∑ j : V, z₀ j := by
  induction μ with
  | zero => rw [alg1WeightedRun_zero]; exact alg1WeightedInit_totalZ_eq G rr hrr y₀ z₀ hz₀
  | succ μ ih => rw [alg1WeightedRun_succ, alg1Step_totalZ_eq G rr hrr, ih]

/-- At every step `μ : ℕ` of `alg1WeightedRun`, the total circulating mass vector equals
`∑ j : V, if 0 < z₀ j then y₀ j else 0` whenever `∀ j tr, G.Adj j (rr j tr)`. -/
theorem alg1WeightedRun_totalY_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (μ : ℕ) :
    alg1TotalY G (alg1WeightedRun G rr y₀ z₀ μ) = ∑ j : V, if 0 < z₀ j then y₀ j else 0 := by
  induction μ with
  | zero => rw [alg1WeightedRun_zero]; exact alg1WeightedInit_totalY_eq G rr hrr y₀ z₀
  | succ μ ih => rw [alg1WeightedRun_succ, alg1Step_totalY_eq G rr hrr, ih]

/-- At every step `μ : ℕ` of `alg1Run`, the total circulating mass count equals `Fintype.card V`
whenever `∀ j tr, G.Adj j (rr j tr)`. -/
theorem alg1Run_totalZ_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (μ : ℕ) :
    alg1TotalZ G (alg1Run G rr y₀ μ) = Fintype.card V := by
  rw [alg1Run_def, alg1WeightedRun_totalZ_eq G rr hrr y₀ (fun _ ↦ 1) (fun _ ↦ zero_le_one) μ]; simp

/-- At every step `μ : ℕ` of `alg1Run`, the total circulating mass vector equals `∑ j : V, y₀ j`
whenever `∀ j tr, G.Adj j (rr j tr)`. -/
theorem alg1Run_totalY_eq [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (μ : ℕ) :
    alg1TotalY G (alg1Run G rr y₀ μ) = ∑ j : V, y₀ j := by
  rw [alg1Run_def, alg1WeightedRun_totalY_eq G rr hrr y₀ (fun _ ↦ 1) μ]; simp

/-- At every node `j : V`, one step of Algorithm 1 advances or preserves `(zState j, yState j)` in
the `eventTriggerPass` order. -/
theorem alg1Step_state_mono [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    eventTriggerPass ((alg1Step G rr st).zState j) ((alg1Step G rr st).yState j)
      (st.zState j) (st.yState j) := by
  classical
  simp only [alg1Step_zState, alg1Step_yState]; split_ifs with h
  exacts [((alg1Fires_iff G st j).mp h).2, eventTriggerPass_refl _ _]

/-- Multi-step lexicographic state monotonicity for `alg1WeightedRun`: for all `μ₁ ≤ μ₂`, the stored
state at `μ₂` dominates the stored state at `μ₁` under `eventTriggerPass`. -/
theorem alg1WeightedRun_state_mono [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (j : V) {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂) :
    eventTriggerPass ((alg1WeightedRun G rr y₀ z₀ μ₂).zState j)
      ((alg1WeightedRun G rr y₀ z₀ μ₂).yState j)
      ((alg1WeightedRun G rr y₀ z₀ μ₁).zState j)
      ((alg1WeightedRun G rr y₀ z₀ μ₁).yState j) := by
  induction hμ with
  | refl => exact eventTriggerPass_refl _ _
  | @step m _ ih =>
    rw [alg1WeightedRun_succ]; exact eventTriggerPass_trans (alg1Step_state_mono G rr _ j) ih

/-- Multi-step lexicographic state monotonicity for `alg1Run`: for all `μ₁ ≤ μ₂`, the stored state
at `μ₂` dominates the stored state at `μ₁` under `eventTriggerPass`. -/
theorem alg1Run_state_mono [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (j : V) {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂) :
    eventTriggerPass ((alg1Run G rr y₀ μ₂).zState j) ((alg1Run G rr y₀ μ₂).yState j)
      ((alg1Run G rr y₀ μ₁).zState j) ((alg1Run G rr y₀ μ₁).yState j) := by
  rw [alg1Run_def, alg1Run_def]; exact alg1WeightedRun_state_mono G rr y₀ (fun _ ↦ 1) j hμ

/-- Denominator lower bound for `alg1WeightedRun`: every node `j : V` with `0 < z₀ j` satisfies
`z₀ j ≤ (alg1WeightedRun G rr y₀ z₀ μ).zState j` at every step `μ : ℕ`. -/
theorem alg1WeightedRun_zState_ge [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (j : V) (hj : 0 < z₀ j) (μ : ℕ) :
    z₀ j ≤ (alg1WeightedRun G rr y₀ z₀ μ).zState j := by
  have hmono := eventTriggerPass_z_le (alg1WeightedRun_state_mono G rr y₀ z₀ j (Nat.zero_le μ))
  simpa [hj] using hmono

/-- Denominator positivity for `alg1Run`: at every node `j : V` and step `μ : ℕ`,
`1 ≤ (alg1Run G rr y₀ μ).zState j` (preventing division by zero in `qState`). -/
theorem alg1Run_zState_pos [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (j : V) (μ : ℕ) : 1 ≤ (alg1Run G rr y₀ μ).zState j := by
  rw [alg1Run_def]; exact alg1WeightedRun_zState_ge G rr y₀ (fun _ ↦ 1) j zero_lt_one μ

/-- For unit weights `z₀ = fun _ ↦ 1` on a nonempty vertex set, `WeightedConvergesWithinSteps`
is equivalent to `ConvergesWithinSteps`. -/
theorem weightedConvergesWithinSteps_ones_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (bound : ℕ) :
    WeightedConvergesWithinSteps G rr y₀ (fun _ ↦ 1) bound ↔
      ConvergesWithinSteps G rr y₀ bound := by
  have hz : ∀ μ j, 0 < (alg1Run G rr y₀ μ).zState j := fun μ j ↦
    lt_of_lt_of_le zero_lt_one (alg1Run_zState_pos G rr y₀ j μ)
  simp [Fintype.card_pos, ← alg1Run_def, hz]

/-- If total weight `∑ i : V, z₀ i` is strictly positive and node `j` holds
`st.zState j = ∑ i : V, z₀ i` and `st.yState j = ∑ i : V, y₀ i`, then `0 < st.zState j` and
`st.qState j = exactWeightedAverage y₀ z₀`. -/
theorem qState_eq_exactWeightedAverage_of_state_eq_total [Fintype V]
    (st : QuantizedConsensusState V d) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (j : V)
    (hz_pos : 0 < ∑ i : V, z₀ i) (hz : st.zState j = ∑ i : V, z₀ i)
    (hy : st.yState j = ∑ i : V, y₀ i) :
    0 < st.zState j ∧ st.qState j = exactWeightedAverage y₀ z₀ := by
  refine ⟨hz ▸ hz_pos, ?_⟩
  ext a; have hya : st.yState j a = ∑ i : V, y₀ i a := by rw [hy, Finset.sum_apply]
  simp [hz, hya]

/-- If node `j` holds `st.zState j = Fintype.card V` and `st.yState j = ∑ i : V, y₀ i`, then
`st.qState j = exactAverage y₀`. -/
theorem qState_eq_exactAverage_of_state_eq_total [Fintype V]
    (st : QuantizedConsensusState V d) (y₀ : V → Fin d → ℤ) (j : V)
    (hz : st.zState j = Fintype.card V) (hy : st.yState j = ∑ i : V, y₀ i) :
    st.qState j = exactAverage y₀ := by
  ext a; have hya : st.yState j a = ∑ i : V, y₀ i a := by rw [hy, Finset.sum_apply]
  simp [hz, hya]

/-- Support consistency invariant on network buffers and in-transit channels: mass counts are
nonnegative and any buffer or channel with zero mass count carries the zero mass vector. -/
def HasConsistentMassSupport (st : QuantizedConsensusState V d) : Prop :=
  (∀ j, 0 ≤ st.zBuf j) ∧ (∀ j, st.zBuf j = 0 → st.yBuf j = 0) ∧
    (∀ j i, 0 ≤ st.zMsg j i) ∧ (∀ j i, st.zMsg j i = 0 → st.yMsg j i = 0)

lemma hasConsistentMassSupport_def (st : QuantizedConsensusState V d) :
    HasConsistentMassSupport st =
      ((∀ j, 0 ≤ st.zBuf j) ∧ (∀ j, st.zBuf j = 0 → st.yBuf j = 0) ∧
        (∀ j i, 0 ≤ st.zMsg j i) ∧ (∀ j i, st.zMsg j i = 0 → st.yMsg j i = 0)) := by rfl

@[simp, grind =] theorem hasConsistentMassSupport_iff (st : QuantizedConsensusState V d) :
    HasConsistentMassSupport st ↔
      (∀ j, 0 ≤ st.zBuf j) ∧ (∀ j, st.zBuf j = 0 → st.yBuf j = 0) ∧
        (∀ j i, 0 ≤ st.zMsg j i) ∧ (∀ j i, st.zMsg j i = 0 → st.yMsg j i = 0) := by rfl

/-- Weighted initialization `alg1WeightedInit` satisfies `HasConsistentMassSupport` whenever
`∀ j, 0 ≤ z₀ j`. -/
theorem hasConsistentMassSupport_alg1WeightedInit [DecidableEq V] (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (hz₀ : ∀ j, 0 ≤ z₀ j) :
    HasConsistentMassSupport (alg1WeightedInit rr y₀ z₀) := by
  rw [hasConsistentMassSupport_iff]
  refine ⟨fun j ↦ by simp, fun j _ ↦ by simp, fun j i ↦ ?_, fun j i h ↦ ?_⟩
  · simp only [alg1WeightedInit_zMsg]; split_ifs with hcond; exacts [hz₀ i, le_rfl]
  · simp only [alg1WeightedInit_zMsg, alg1WeightedInit_yMsg] at h ⊢
    split_ifs at h ⊢ with hcond; exacts [absurd h (ne_of_gt hcond.1), rfl]

/-- Under `HasConsistentMassSupport`, post-reception mass counts `alg1PostReceiveZ G st j` are
nonnegative at every node `j : V`. -/
theorem HasConsistentMassSupport.alg1PostReceiveZ_nonneg [Fintype V] {G : Digraph V}
    {st : QuantizedConsensusState V d} (hst : HasConsistentMassSupport st) (j : V) :
    0 ≤ alg1PostReceiveZ G st j := by
  classical rw [alg1PostReceiveZ_def]
  exact add_nonneg (hst.1 j) (Finset.sum_nonneg fun i _ ↦ hst.2.2.1 j i)

/-- Under `HasConsistentMassSupport`, any node `j` with `alg1PostReceiveZ G st j = 0` also has
`alg1PostReceiveY G st j = 0`. -/
theorem HasConsistentMassSupport.alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero [Fintype V]
    {G : Digraph V} {st : QuantizedConsensusState V d} (hst : HasConsistentMassSupport st) {j : V}
    (hz : alg1PostReceiveZ G st j = 0) : alg1PostReceiveY G st j = 0 := by
  classical
  rw [alg1PostReceiveZ_def] at hz
  have hbuf_nonneg : 0 ≤ st.zBuf j := hst.1 j
  have hsum_nonneg : 0 ≤ ∑ i ∈ (G.inNeighborSet j).toFinset, st.zMsg j i :=
    Finset.sum_nonneg fun i _ ↦ hst.2.2.1 j i
  have hbuf_zero : st.zBuf j = 0 := by omega
  have hsum_zero : ∑ i ∈ (G.inNeighborSet j).toFinset, st.zMsg j i = 0 := by omega
  have hmsg_zero : ∀ i ∈ (G.inNeighborSet j).toFinset, st.zMsg j i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hst.2.2.1 j i).mp hsum_zero
  rw [alg1PostReceiveY_def, hst.2.1 j hbuf_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi ↦ hst.2.2.2 j i (hmsg_zero i hi)

/-- One step `alg1Step` preserves `HasConsistentMassSupport`. -/
theorem HasConsistentMassSupport.alg1Step_preserved [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} {st : QuantizedConsensusState V d} (hst : HasConsistentMassSupport st) :
    HasConsistentMassSupport (alg1Step G rr st) := by
  classical
  rw [hasConsistentMassSupport_iff]
  refine ⟨fun j ↦ ?_, fun j h ↦ ?_, fun j i ↦ ?_, fun j i h ↦ ?_⟩
  · simp only [alg1Step_zBuf]; split_ifs; exacts [le_rfl, hst.alg1PostReceiveZ_nonneg j]
  · simp only [alg1Step_zBuf, alg1Step_yBuf] at h ⊢; split_ifs at h ⊢
    exacts [rfl, hst.alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero h]
  · simp only [alg1Step_zMsg]; split_ifs; exacts [hst.alg1PostReceiveZ_nonneg i, le_rfl]
  · simp only [alg1Step_zMsg, alg1Step_yMsg] at h ⊢; split_ifs at h ⊢ with hcond
    exacts [absurd h (ne_of_gt ((alg1Fires_iff G st i).mp hcond.1).1), rfl]

/-- Every step `μ : ℕ` of `alg1WeightedRun` satisfies `HasConsistentMassSupport` whenever
`∀ j, 0 ≤ z₀ j`. -/
theorem hasConsistentMassSupport_alg1WeightedRun [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (hz₀ : ∀ j, 0 ≤ z₀ j) (μ : ℕ) :
    HasConsistentMassSupport (alg1WeightedRun G rr y₀ z₀ μ) := by
  induction μ with
  | zero => rw [alg1WeightedRun_zero]; exact hasConsistentMassSupport_alg1WeightedInit rr y₀ z₀ hz₀
  | succ μ ih => rw [alg1WeightedRun_succ]; exact ih.alg1Step_preserved

/-- Under `HasConsistentMassSupport`, if node `j` already holds `(alg1TotalZ G st, alg1TotalY G st)`
in `(st.zState j, st.yState j)`, then `alg1Step G rr st` leaves `(zState j, yState j)` unchanged. -/
theorem HasConsistentMassSupport.alg1Step_state_eq_of_eq_total [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) {st : QuantizedConsensusState V d}
    (hst : HasConsistentMassSupport st) (j : V) (hz : st.zState j = alg1TotalZ G st)
    (hy : st.yState j = alg1TotalY G st) :
    (alg1Step G rr st).zState j = st.zState j ∧ (alg1Step G rr st).yState j = st.yState j := by
  classical
  simp only [alg1Step_zState, alg1Step_yState]; split_ifs with hcond
  · have hge : alg1TotalZ G st ≤ alg1PostReceiveZ G st j :=
      hz ▸ eventTriggerPass_z_le ((alg1Fires_iff G st j).mp hcond).2
    have hsumZ : alg1PostReceiveZ G st j +
        ∑ k ∈ Finset.univ.erase j, alg1PostReceiveZ G st k = alg1TotalZ G st := by
      rw [alg1TotalZ_def, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, alg1PostReceiveZ G st k :=
      Finset.sum_nonneg fun k _ ↦ hst.alg1PostReceiveZ_nonneg k
    have hz_eq : alg1PostReceiveZ G st j = alg1TotalZ G st := by omega
    have herase_zero : ∑ k ∈ Finset.univ.erase j, alg1PostReceiveZ G st k = 0 := by omega
    have hk_zero : ∀ k ∈ Finset.univ.erase j, alg1PostReceiveZ G st k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hst.alg1PostReceiveZ_nonneg k).mp herase_zero
    have hsumY : alg1TotalY G st =
        alg1PostReceiveY G st j + ∑ k ∈ Finset.univ.erase j, alg1PostReceiveY G st k := by
      rw [alg1TotalY_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have heraseY_zero : ∑ k ∈ Finset.univ.erase j, alg1PostReceiveY G st k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hst.alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero (hk_zero k hk)
    have hy_eq : alg1PostReceiveY G st j = alg1TotalY G st := by rw [hsumY, heraseY_zero, add_zero]
    exact ⟨hz_eq.trans hz.symm, hy_eq.trans hy.symm⟩
  · exact ⟨rfl, rfl⟩

/-- Absorbing stability of full-mass state in `alg1WeightedRun`: once node `j` holds the full
network mass at step `S_t`, its stored state remains equal to the full network mass for all
`μ ≥ S_t`. -/
theorem alg1WeightedRun_state_stable_of_eq_total [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀ : ∀ j, 0 ≤ z₀ j) (j : V) {S_t : ℕ}
    (hz : (alg1WeightedRun G rr y₀ z₀ S_t).zState j = ∑ i : V, z₀ i)
    (hy : (alg1WeightedRun G rr y₀ z₀ S_t).yState j = ∑ i : V, if 0 < z₀ i then y₀ i else 0)
    {μ : ℕ} (hμ : S_t ≤ μ) :
    (alg1WeightedRun G rr y₀ z₀ μ).zState j = ∑ i : V, z₀ i ∧
      (alg1WeightedRun G rr y₀ z₀ μ).yState j = ∑ i : V, if 0 < z₀ i then y₀ i else 0 := by
  induction hμ with
  | refl => exact ⟨hz, hy⟩
  | @step m _ ih =>
    rw [alg1WeightedRun_succ]
    have hsupp := hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀ m
    have hz_tot : (alg1WeightedRun G rr y₀ z₀ m).zState j =
        alg1TotalZ G (alg1WeightedRun G rr y₀ z₀ m) := by
      rw [ih.1, alg1WeightedRun_totalZ_eq G rr hrr y₀ z₀ hz₀ m]
    have hy_tot : (alg1WeightedRun G rr y₀ z₀ m).yState j =
        alg1TotalY G (alg1WeightedRun G rr y₀ z₀ m) := by
      rw [ih.2, alg1WeightedRun_totalY_eq G rr hrr y₀ z₀ m]
    obtain ⟨hz_step, hy_step⟩ := hsupp.alg1Step_state_eq_of_eq_total G rr j hz_tot hy_tot
    exact ⟨hz_step.trans ih.1, hy_step.trans ih.2⟩

/-- Absorbing stability of full-mass state in `alg1Run`: once node `j` holds `(Fintype.card V,
∑ i, y₀ i)` at step `S_t`, its stored state remains `(Fintype.card V, ∑ i, y₀ i)` for all
`μ ≥ S_t`. -/
theorem alg1Run_state_stable_of_eq_total [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (j : V) {S_t : ℕ}
    (hz : (alg1Run G rr y₀ S_t).zState j = Fintype.card V)
    (hy : (alg1Run G rr y₀ S_t).yState j = ∑ i : V, y₀ i) {μ : ℕ} (hμ : S_t ≤ μ) :
    (alg1Run G rr y₀ μ).zState j = Fintype.card V ∧
      (alg1Run G rr y₀ μ).yState j = ∑ i : V, y₀ i := by
  have hz' : (alg1WeightedRun G rr y₀ (fun _ ↦ 1) S_t).zState j = ∑ _ : V, (1 : ℤ) := by
    simpa [alg1Run_def] using hz
  have hy' : (alg1WeightedRun G rr y₀ (fun _ ↦ 1) S_t).yState j =
      ∑ i : V, if 0 < (1 : ℤ) then y₀ i else 0 := by simpa [alg1Run_def] using hy
  obtain ⟨h1, h2⟩ := alg1WeightedRun_state_stable_of_eq_total G rr hrr y₀ (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) j hz' hy' hμ
  exact ⟨by simpa [alg1Run_def] using h1, by simpa [alg1Run_def] using h2⟩

/-- Full-mass attainment at step `S_t ≤ bound` implies `ConvergesWithinSteps G rr y₀ bound`. -/
theorem convergesWithinSteps_of_full_mass_at [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) {S_t bound : ℕ}
    (hS : S_t ≤ bound) (hz : ∀ j : V, (alg1Run G rr y₀ S_t).zState j = Fintype.card V)
    (hy : ∀ j : V, (alg1Run G rr y₀ S_t).yState j = ∑ i : V, y₀ i) :
    ConvergesWithinSteps G rr y₀ bound := by
  rw [convergesWithinSteps_iff]; refine ⟨S_t, hS, fun μ hμ j ↦ ?_⟩
  obtain ⟨hzμ, hyμ⟩ := alg1Run_state_stable_of_eq_total G rr hrr y₀ j (hz j) (hy j) hμ
  exact qState_eq_exactAverage_of_state_eq_total (alg1Run G rr y₀ μ) y₀ j hzμ hyμ

/-- Weighted full-mass attainment with positive total weight `0 < ∑ i : V, z₀ i` at step
`S_t ≤ bound` implies `WeightedConvergesWithinSteps G rr y₀ z₀ bound`. -/
theorem weightedConvergesWithinSteps_of_full_mass_at [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr))
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (hz₀_nn : ∀ j, 0 ≤ z₀ j)
    (hz₀_pos : 0 < ∑ i : V, z₀ i) (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0)
    {S_t bound : ℕ} (hS : S_t ≤ bound)
    (hz : ∀ j : V, (alg1WeightedRun G rr y₀ z₀ S_t).zState j = ∑ i : V, z₀ i)
    (hy : ∀ j : V, (alg1WeightedRun G rr y₀ z₀ S_t).yState j = ∑ i : V, y₀ i) :
    WeightedConvergesWithinSteps G rr y₀ z₀ bound := by
  have hy_ite : ∑ i : V, y₀ i = ∑ i : V, if 0 < z₀ i then y₀ i else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hpos; exacts [rfl, hy₀_zero j (le_antisymm (not_lt.mp hpos) (hz₀_nn j))]
  rw [weightedConvergesWithinSteps_iff]; refine ⟨hz₀_pos, S_t, hS, fun μ hμ j ↦ ?_⟩
  obtain ⟨hzμ, hyμ⟩ := alg1WeightedRun_state_stable_of_eq_total G rr hrr y₀ z₀ hz₀_nn j
    (hz j) (hy_ite ▸ hy j) hμ
  exact qState_eq_exactWeightedAverage_of_state_eq_total _ y₀ z₀ j hz₀_pos hzμ (hy_ite ▸ hyμ)

private def IsScaledConstState (c : Fin d → ℤ) (st : QuantizedConsensusState V d) : Prop :=
  (∀ j a, st.yBuf j a = st.zBuf j * c a) ∧
    (∀ j a, st.yState j a = st.zState j * c a) ∧ (∀ j i a, st.yMsg j i a = st.zMsg j i * c a)

private lemma isScaledConstState_alg1Init [DecidableEq V] (rr : V → ℕ → V) (c : Fin d → ℤ) :
    IsScaledConstState c (alg1Init rr (fun _ : V ↦ c)) := by
  refine ⟨fun j a ↦ by simp, fun j a ↦ by simp, fun j i a ↦ ?_⟩
  simp only [alg1Init_yMsg, alg1Init_zMsg]; split_ifs <;> simp

private lemma IsScaledConstState.alg1PostReceiveY_eq [Fintype V] {G : Digraph V} {c : Fin d → ℤ}
    {st : QuantizedConsensusState V d} (hst : IsScaledConstState c st) (j : V) (a : Fin d) :
    alg1PostReceiveY G st j a = alg1PostReceiveZ G st j * c a := by
  classical rw [alg1PostReceiveY_apply, alg1PostReceiveZ_def, hst.1 j a, add_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hst.2.2 j i a)

private lemma IsScaledConstState.alg1Step_preserved [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} {c : Fin d → ℤ} {st : QuantizedConsensusState V d}
    (hst : IsScaledConstState c st) : IsScaledConstState c (alg1Step G rr st) := by
  classical refine ⟨fun j a ↦ ?_, fun j a ↦ ?_, fun j i a ↦ ?_⟩
  · simp only [alg1Step_yBuf, alg1Step_zBuf]; split_ifs <;> simp [hst.alg1PostReceiveY_eq j a]
  · simp only [alg1Step_yState, alg1Step_zState]; split_ifs
    exacts [hst.alg1PostReceiveY_eq j a, hst.2.1 j a]
  · simp only [alg1Step_yMsg, alg1Step_zMsg]; split_ifs <;> simp [hst.alg1PostReceiveY_eq i a]

private lemma isScaledConstState_alg1Run [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (c : Fin d → ℤ) (μ : ℕ) :
    IsScaledConstState c (alg1Run G rr (fun _ : V ↦ c) μ) := by
  induction μ with
  | zero => rw [alg1Run_zero]; exact isScaledConstState_alg1Init rr c
  | succ μ ih => rw [alg1Run_succ]; exact ih.alg1Step_preserved

/-- For any constant initial state `fun _ ↦ c` on a nonempty finite vertex set `V`, every node holds
`qState j = exactAverage (fun _ ↦ c)` at every step `μ ≥ 0`, converging within
`Fintype.card V * G.arcCount ^ 2` steps. -/
theorem convergesWithinSteps_const [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    (rr : V → ℕ → V) (c : Fin d → ℤ) :
    ConvergesWithinSteps G rr (fun _ ↦ c) (Fintype.card V * G.arcCount ^ 2) := by
  rw [convergesWithinSteps_iff]; refine ⟨0, Nat.zero_le _, fun μ _ j ↦ ?_⟩
  ext a
  have hscaled := (isScaledConstState_alg1Run G rr c μ).2.1 j a
  have hz_pos : 1 ≤ (alg1Run G rr (fun _ ↦ c) μ).zState j := alg1Run_zState_pos G rr (fun _ ↦ c) j μ
  have hz_ne : ((alg1Run G rr (fun _ ↦ c) μ).zState j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rw [QuantizedConsensusState.qState_apply, hscaled, exactAverage_const]; push_cast
  exact mul_div_cancel_left₀ (c a : ℝ) hz_ne

end Invariants

/-! ### Setup 1 Leading Mass and Section V-A Discrepancy Counterexamples -/

section Setup1AndErrata
variable {V : Type*} {d : ℕ}

/-- Componentwise leading-mass property from Setup 1: there exists a node `j : V` maximizing `z j`
over `V` and dominating `y j' a ≤ y j a` in every coordinate `a : Fin d` among all `z`-maximizing
nodes `j'`. -/
def HasComponentwiseLeadingMass (z : V → ℤ) (y : V → Fin d → ℤ) : Prop :=
  ∃ j : V, (∀ i : V, z i ≤ z j) ∧ ∀ j' : V, (∀ i : V, z i ≤ z j') → ∀ a : Fin d, y j' a ≤ y j a

lemma hasComponentwiseLeadingMass_def (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasComponentwiseLeadingMass z y =
      (∃ j : V, (∀ i : V, z i ≤ z j) ∧
        ∀ j' : V, (∀ i : V, z i ≤ z j') → ∀ a : Fin d, y j' a ≤ y j a) := by rfl

@[simp, grind =] theorem hasComponentwiseLeadingMass_iff (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasComponentwiseLeadingMass z y ↔
      ∃ j : V, (∀ i : V, z i ≤ z j) ∧
        ∀ j' : V, (∀ i : V, z i ≤ z j') → ∀ a : Fin d, y j' a ≤ y j a := by rfl

/-- Repaired Setup 1 lexicographic leading-mass property aligned with Conditions C1–C5: there exists
a node `j : V` whose mass pair `(z j, y j)` dominates `(z i, y i)` under `eventTriggerPass` for
every `i : V`. -/
def HasLexLeadingMass (z : V → ℤ) (y : V → Fin d → ℤ) : Prop :=
  ∃ j : V, ∀ i : V, eventTriggerPass (z j) (y j) (z i) (y i)

lemma hasLexLeadingMass_def (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasLexLeadingMass z y = (∃ j : V, ∀ i : V, eventTriggerPass (z j) (y j) (z i) (y i)) := by rfl

@[simp, grind =] theorem hasLexLeadingMass_iff (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasLexLeadingMass z y ↔ ∃ j : V, ∀ i : V, eventTriggerPass (z j) (y j) (z i) (y i) := by rfl

/-- Every componentwise leading mass is a lexicographic leading mass. -/
theorem HasComponentwiseLeadingMass.hasLexLeadingMass {z : V → ℤ} {y : V → Fin d → ℤ}
    (h : HasComponentwiseLeadingMass z y) : HasLexLeadingMass z y := by
  rcases h with ⟨j, hzj, hyj⟩; refine ⟨j, fun i ↦ ?_⟩; rw [eventTriggerPass_iff]
  rcases lt_or_eq_of_le (hzj i) with hlt | heq
  exacts [.inl hlt, .inr ⟨heq.symm, Pi.toLex_monotone (hyj i fun k ↦ heq ▸ hzj k)⟩]

/-- When `Fin d` is subsingleton (`d ≤ 1`, in particular scalar consensus `d = 1`), componentwise
and lexicographic leading-mass existence coincide. -/
theorem hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton
    [Subsingleton (Fin d)] (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasComponentwiseLeadingMass z y ↔ HasLexLeadingMass z y := by
  refine ⟨fun h ↦ h.hasLexLeadingMass, ?_⟩; rintro ⟨j, hj⟩
  refine ⟨j, fun i ↦ eventTriggerPass_z_le (hj i), fun j' hzj' a ↦ ?_⟩
  rcases (eventTriggerPass_iff _ _ _ _).mp (hj j') with hlt | ⟨_, hlex⟩
  · exact absurd (hzj' j) (not_le_of_gt hlt)
  · rcases (toLex_le_toLex_iff _ _).mp hlex with ⟨i, _, hlt⟩ | heq
    exacts [(Subsingleton.elim i a ▸ hlt).le, heq ▸ le_rfl]

/-- On any finite nonempty vertex set `V` and in any dimension `d : ℕ`, a lexicographic leading mass
exists for every configuration `(z, y)`. -/
theorem exists_hasLexLeadingMass [Finite V] [Nonempty V] (z : V → ℤ) (y : V → Fin d → ℤ) :
    HasLexLeadingMass z y := by
  cases nonempty_fintype V
  have hfin : ∀ s : Finset V, s.Nonempty →
      ∃ j ∈ s, ∀ i ∈ s, eventTriggerPass (z j) (y j) (z i) (y i) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact ⟨a, Finset.mem_singleton_self a, fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]; exact eventTriggerPass_refl _ _⟩
    | cons a s _ _ ih =>
      rcases ih with ⟨j, hjs, hj⟩
      rcases eventTriggerPass_total (z a) (y a) (z j) (y j) with haj | hja
      · refine ⟨a, Finset.mem_cons_self a s, fun i hi ↦ ?_⟩
        rcases Finset.mem_cons.mp hi with rfl | his
        exacts [eventTriggerPass_refl _ _, eventTriggerPass_trans haj (hj i his)]
      · refine ⟨j, Finset.mem_cons_of_mem hjs, fun i hi ↦ ?_⟩
        rcases Finset.mem_cons.mp hi with rfl | his; exacts [hja, hj i his]
  rcases hfin Finset.univ Finset.univ_nonempty with ⟨j, _, hj⟩
  exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩

/-- Any node `j : V` whose post-reception mass dominates all nodes' stored records under
`eventTriggerPass` satisfies `eventTriggerPass` at `j`. -/
theorem leadingMass_eventTriggerPass [Fintype V] (G : Digraph V)
    (st : QuantizedConsensusState V d) (j : V)
    (hdom : ∀ i : V, eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
      (st.zState i) (st.yState i)) :
    eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
      (st.zState j) (st.yState j) := by exact hdom j

/-- Merging a mass of count `zLead ≥ st.zState j` with any positive mass `0 < z'` strictly exceeds
`st.zState j` and triggers Condition C1 (`eventTriggerPass`). -/
theorem leadingMass_eventTriggerPass_of_merge (st : QuantizedConsensusState V d) (j : V)
    {zLead z' : ℤ} (yMerged : Fin d → ℤ) (hlead : st.zState j ≤ zLead) (hz' : 0 < z') :
    st.zState j < zLead + z' ∧
      eventTriggerPass (zLead + z') yMerged (st.zState j) (st.yState j) := by
  have hlt : st.zState j < zLead + z' := by omega
  exact ⟨hlt, eventTriggerPass_of_z_lt yMerged (st.yState j) hlt⟩

/-- Unique out-neighbor `j + 1` of node `j : Fin 3` in the directed 3-cycle `Digraph.cycleFinThree`.
-/
def cycleFinThreeNext (j : Fin 3) : Fin 3 := j + 1

lemma cycleFinThreeNext_def : cycleFinThreeNext = fun j : Fin 3 ↦ j + 1 := by rfl

@[simp, grind =] theorem cycleFinThreeNext_apply (j : Fin 3) : cycleFinThreeNext j = j + 1 := by rfl

/-- Round-robin target map `fun j _ ↦ cycleFinThreeNext j` on `Digraph.cycleFinThree`. -/
abbrev cycleFinThreeTarget : Fin 3 → ℕ → Fin 3 := fun j _ ↦ cycleFinThreeNext j

/-- Every target `cycleFinThreeTarget j tr` is an out-neighbor of `j` in `Digraph.cycleFinThree`. -/
theorem cycleFinThreeTarget_adj (j : Fin 3) (tr : ℕ) :
    Digraph.cycleFinThree.Adj j (cycleFinThreeTarget j tr) := by
  fin_cases j <;> simp [Digraph.cycleFinThree_adj]

private lemma cycleFinThree_isLoopless : Digraph.cycleFinThree.IsLoopless := by
  rw [Digraph.isLoopless_def]; intro v; fin_cases v <;> simp [Digraph.cycleFinThree_adj]

private lemma cycleFinThree_arcCount : Digraph.cycleFinThree.arcCount = 3 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfilter :
      ({p : Fin 3 × Fin 3 | Digraph.cycleFinThree.Adj p.1 p.2} : Finset (Fin 3 × Fin 3)) =
        {(0, 1), (1, 2), (2, 0)} := by
    ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [Digraph.cycleFinThree_adj]
  rw [hfilter]; decide

private lemma inNeighborSet_cycleFinThree_toFinset (j : Fin 3)
    [Fintype (Digraph.cycleFinThree.inNeighborSet j)] :
    (Digraph.cycleFinThree.inNeighborSet j).toFinset = {j + 2} := by
  ext i; simp only [Set.mem_toFinset, Digraph.mem_inNeighborSet_iff, Finset.mem_singleton,
    Digraph.cycleFinThree_adj]
  fin_cases j <;> fin_cases i <;> decide

@[simp] theorem alg1PostReceiveZ_cycleFinThree (st : QuantizedConsensusState (Fin 3) d)
    (j : Fin 3) : alg1PostReceiveZ Digraph.cycleFinThree st j = st.zBuf j + st.zMsg j (j + 2) := by
  classical rw [alg1PostReceiveZ_def, inNeighborSet_cycleFinThree_toFinset, Finset.sum_singleton]

@[simp] theorem alg1PostReceiveY_cycleFinThree (st : QuantizedConsensusState (Fin 3) d)
    (j : Fin 3) : alg1PostReceiveY Digraph.cycleFinThree st j = st.yBuf j + st.yMsg j (j + 2) := by
  classical rw [alg1PostReceiveY_def, inNeighborSet_cycleFinThree_toFinset, Finset.sum_singleton]

/-- Explicit one-step transition of Algorithm 1 on `Digraph.cycleFinThree`. -/
def cycleFinThreeStep (st : QuantizedConsensusState (Fin 3) d) :
    QuantizedConsensusState (Fin 3) d :=
  let zNew : Fin 3 → ℤ := fun j ↦ st.zBuf j + st.zMsg j (j + 2)
  let yNew : Fin 3 → Fin d → ℤ := fun j ↦ st.yBuf j + st.yMsg j (j + 2)
  let pass : Fin 3 → Prop := fun j ↦
    0 < zNew j ∧ eventTriggerPass (zNew j) (yNew j) (st.zState j) (st.yState j)
  { yBuf := fun j ↦ if pass j then 0 else yNew j, zBuf := fun j ↦ if pass j then 0 else zNew j
    yState := fun j ↦ if pass j then yNew j else st.yState j
    zState := fun j ↦ if pass j then zNew j else st.zState j
    tr := fun j ↦ if pass j then st.tr j + 1 else st.tr j
    yMsg := fun j i ↦ if pass i ∧ i + 1 = j then yNew i else 0
    zMsg := fun j i ↦ if pass i ∧ i + 1 = j then zNew i else 0 }

lemma cycleFinThreeStep_def (st : QuantizedConsensusState (Fin 3) d) :
    cycleFinThreeStep st =
      let zNew : Fin 3 → ℤ := fun j ↦ st.zBuf j + st.zMsg j (j + 2)
      let yNew : Fin 3 → Fin d → ℤ := fun j ↦ st.yBuf j + st.yMsg j (j + 2)
      let pass : Fin 3 → Prop := fun j ↦
        0 < zNew j ∧ eventTriggerPass (zNew j) (yNew j) (st.zState j) (st.yState j)
      { yBuf := fun j ↦ if pass j then 0 else yNew j, zBuf := fun j ↦ if pass j then 0 else zNew j
        yState := fun j ↦ if pass j then yNew j else st.yState j
        zState := fun j ↦ if pass j then zNew j else st.zState j
        tr := fun j ↦ if pass j then st.tr j + 1 else st.tr j
        yMsg := fun j i ↦ if pass i ∧ i + 1 = j then yNew i else 0
        zMsg := fun j i ↦ if pass i ∧ i + 1 = j then zNew i else 0 } := by rfl

@[simp] theorem cycleFinThreeStep_yBuf (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3) :
    (cycleFinThreeStep st).yBuf j =
      if 0 < st.zBuf j + st.zMsg j (j + 2) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
            (st.zState j) (st.yState j)
      then 0 else st.yBuf j + st.yMsg j (j + 2) := by rfl

@[simp] theorem cycleFinThreeStep_zBuf (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3) :
    (cycleFinThreeStep st).zBuf j =
      if 0 < st.zBuf j + st.zMsg j (j + 2) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
            (st.zState j) (st.yState j)
      then 0 else st.zBuf j + st.zMsg j (j + 2) := by rfl

@[simp] theorem cycleFinThreeStep_yState (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3) :
    (cycleFinThreeStep st).yState j =
      if 0 < st.zBuf j + st.zMsg j (j + 2) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
            (st.zState j) (st.yState j)
      then st.yBuf j + st.yMsg j (j + 2) else st.yState j := by rfl

@[simp] theorem cycleFinThreeStep_zState (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3) :
    (cycleFinThreeStep st).zState j =
      if 0 < st.zBuf j + st.zMsg j (j + 2) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
            (st.zState j) (st.yState j)
      then st.zBuf j + st.zMsg j (j + 2) else st.zState j := by rfl

@[simp] theorem cycleFinThreeStep_tr (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3) :
    (cycleFinThreeStep st).tr j =
      if 0 < st.zBuf j + st.zMsg j (j + 2) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
            (st.zState j) (st.yState j)
      then st.tr j + 1 else st.tr j := by rfl

@[simp] theorem cycleFinThreeStep_yMsg (st : QuantizedConsensusState (Fin 3) d) (j i : Fin 3) :
    (cycleFinThreeStep st).yMsg j i =
      if (0 < st.zBuf i + st.zMsg i (i + 2) ∧
          eventTriggerPass (st.zBuf i + st.zMsg i (i + 2)) (st.yBuf i + st.yMsg i (i + 2))
            (st.zState i) (st.yState i)) ∧ i + 1 = j
      then st.yBuf i + st.yMsg i (i + 2) else 0 := by rfl

@[simp] theorem cycleFinThreeStep_zMsg (st : QuantizedConsensusState (Fin 3) d) (j i : Fin 3) :
    (cycleFinThreeStep st).zMsg j i =
      if (0 < st.zBuf i + st.zMsg i (i + 2) ∧
          eventTriggerPass (st.zBuf i + st.zMsg i (i + 2)) (st.yBuf i + st.yMsg i (i + 2))
            (st.zState i) (st.yState i)) ∧ i + 1 = j
      then st.zBuf i + st.zMsg i (i + 2) else 0 := by rfl

/-- `alg1Step Digraph.cycleFinThree cycleFinThreeTarget` agrees with `cycleFinThreeStep`. -/
theorem alg1Step_cycleFinThree_eq (st : QuantizedConsensusState (Fin 3) d) :
    alg1Step Digraph.cycleFinThree cycleFinThreeTarget st = cycleFinThreeStep st := by ext <;> simp

/-- `alg1WeightedRun` on `Digraph.cycleFinThree` with `cycleFinThreeTarget` iterates
`cycleFinThreeStep`. -/
theorem alg1WeightedRun_cycleFinThree_eq (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ) (μ : ℕ) :
    alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ =
      cycleFinThreeStep^[μ] (alg1WeightedInit cycleFinThreeTarget y₀ z₀) := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [alg1WeightedRun_succ, ih, alg1Step_cycleFinThree_eq,
      Function.iterate_succ_apply' cycleFinThreeStep μ]

/-- `alg1Run` on `Digraph.cycleFinThree` with `cycleFinThreeTarget` iterates `cycleFinThreeStep`. -/
theorem alg1Run_cycleFinThree_eq (y₀ : Fin 3 → Fin d → ℤ) (μ : ℕ) :
    alg1Run Digraph.cycleFinThree cycleFinThreeTarget y₀ μ =
      cycleFinThreeStep^[μ] (alg1Init cycleFinThreeTarget y₀) := by
  rw [alg1Run_def, alg1Init_def]; exact alg1WeightedRun_cycleFinThree_eq y₀ (fun _ ↦ 1) μ

private def c3InitComp (y₀ : Fin 3 → Fin d → ℤ) : QuantizedConsensusState (Fin 3) d where
  yBuf := fun _ _ ↦ 0
  zBuf := fun _ ↦ 0
  yState := y₀
  zState := fun _ ↦ 1
  tr := fun _ ↦ 1
  yMsg := fun j i ↦ if i + 1 = j then y₀ i else 0
  zMsg := fun j i ↦ if i + 1 = j then 1 else 0

private lemma alg1Init_eq_c3InitComp (y₀ : Fin 3 → Fin d → ℤ) :
    alg1Init cycleFinThreeTarget y₀ = c3InitComp y₀ := by ext <;> simp [c3InitComp]

private def c3StepComp (st : QuantizedConsensusState (Fin 3) d) :
    QuantizedConsensusState (Fin 3) d :=
  let zNew : Fin 3 → ℤ := fun j ↦ st.zBuf j + st.zMsg j (j + 2)
  let yNew : Fin 3 → Fin d → ℤ := fun j ↦ st.yBuf j + st.yMsg j (j + 2)
  let pass : Fin 3 → Prop := fun j ↦
    0 < zNew j ∧ (st.zState j < zNew j ∨ (zNew j = st.zState j ∧
      ((∃ k : Fin d, (∀ l : Fin d, l < k → st.yState j l = yNew j l) ∧
        st.yState j k < yNew j k) ∨ st.yState j = yNew j)))
  { yBuf := fun j ↦ if pass j then 0 else yNew j, zBuf := fun j ↦ if pass j then 0 else zNew j
    yState := fun j ↦ if pass j then yNew j else st.yState j
    zState := fun j ↦ if pass j then zNew j else st.zState j
    tr := fun j ↦ if pass j then st.tr j + 1 else st.tr j
    yMsg := fun j i ↦ if pass i ∧ i + 1 = j then yNew i else 0
    zMsg := fun j i ↦ if pass i ∧ i + 1 = j then zNew i else 0 }

private lemma cycleFinThreeStep_eq_c3StepComp (st : QuantizedConsensusState (Fin 3) d) :
    cycleFinThreeStep st = c3StepComp st := by
  ext <;> simp only [cycleFinThreeStep_yBuf, cycleFinThreeStep_zBuf, cycleFinThreeStep_yState,
    cycleFinThreeStep_zState, cycleFinThreeStep_tr, cycleFinThreeStep_yMsg, cycleFinThreeStep_zMsg,
    c3StepComp, eventTriggerPass_iff, toLex_le_toLex_iff]

private lemma alg1Run_eq_c3Comp (y₀ : Fin 3 → Fin d → ℤ) (μ : ℕ) :
    alg1Run Digraph.cycleFinThree cycleFinThreeTarget y₀ μ = c3StepComp^[μ] (c3InitComp y₀) := by
  rw [alg1Run_cycleFinThree_eq, alg1Init_eq_c3InitComp]
  induction μ with
  | zero => rfl
  | succ μ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      cycleFinThreeStep_eq_c3StepComp]

/-- Two-dimensional quantized initial state on `Fin 3` (`y₀(0) = (1, 0)`, `y₀(1) = (0, 1)`,
`y₀(2) = (0, 0)`) serving as a counterexample to literal componentwise Setup 1 and as a concrete
multidimensional convergence witness on
`Digraph.cycleFinThree`. -/
def cycleFinThreeInitialY : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![0, 0]]

lemma cycleFinThreeInitialY_def : cycleFinThreeInitialY = ![![1, 0], ![0, 1], ![0, 0]] := by rfl

/-- Counterexample to literal componentwise Setup 1: on
`Digraph.cycleFinThree` (`n = 3 > 2`) in dimension `d = 2`, the post-reception masses at `μ = 0`
from `cycleFinThreeInitialY` do not admit a componentwise leading mass. -/
theorem not_hasComponentwiseLeadingMass_counterexample :
    Digraph.cycleFinThree.IsStronglyConnected ∧ Digraph.cycleFinThree.IsLoopless ∧
      2 < Fintype.card (Fin 3) ∧
      (∀ j tr, Digraph.cycleFinThree.Adj j (cycleFinThreeTarget j tr)) ∧
      ¬ HasComponentwiseLeadingMass
          (alg1PostReceiveZ Digraph.cycleFinThree
            (alg1Init cycleFinThreeTarget cycleFinThreeInitialY))
          (alg1PostReceiveY Digraph.cycleFinThree
            (alg1Init cycleFinThreeTarget cycleFinThreeInitialY)) := by
  refine ⟨Digraph.isStronglyConnected_cycleFinThree, cycleFinThree_isLoopless, by decide,
    cycleFinThreeTarget_adj, ?_⟩
  rintro ⟨j, _, hyj⟩
  have hz1 : ∀ i : Fin 3,
      alg1PostReceiveZ Digraph.cycleFinThree
          (alg1Init cycleFinThreeTarget cycleFinThreeInitialY) i ≤
        alg1PostReceiveZ Digraph.cycleFinThree
          (alg1Init cycleFinThreeTarget cycleFinThreeInitialY) 1 := fun i ↦ by fin_cases i <;> simp
  have hz2 : ∀ i : Fin 3,
      alg1PostReceiveZ Digraph.cycleFinThree
          (alg1Init cycleFinThreeTarget cycleFinThreeInitialY) i ≤
        alg1PostReceiveZ Digraph.cycleFinThree
          (alg1Init cycleFinThreeTarget cycleFinThreeInitialY) 2 := fun i ↦ by fin_cases i <;> simp
  have h10 := hyj 1 hz1 0
  have h21 := hyj 2 hz2 1
  rw [alg1Init_eq_c3InitComp] at h10 h21
  simp only [alg1PostReceiveY_cycleFinThree] at h10 h21
  revert h10 h21; fin_cases j <;> decide

/-- Next denominator update `if passInit = 1 then zNew else zStored` modeling Step 4 of Algorithm 1
as a function of the post-loop flag `passInit`. -/
def literalC2C5NextZState (passInit : ℕ) (zNew zStored : ℤ) : ℤ :=
  if passInit = 1 then zNew else zStored

lemma literalC2C5NextZState_def :
    literalC2C5NextZState =
      fun (passInit : ℕ) (zNew zStored : ℤ) ↦ if passInit = 1 then zNew else zStored := by rfl

@[simp] theorem literalC2C5NextZState_apply (passInit : ℕ) (zNew zStored : ℤ) :
    literalC2C5NextZState passInit zNew zStored = if passInit = 1 then zNew else zStored := by rfl

/-- Counterexample to literal C2/C5 `dim_j = 0` leaving `pass_j = 1`: at step `μ = 1` on
`Digraph.cycleFinThree` from `cycleFinThreeInitialY`, node `1` receives zero mass (`0 < 1 = zState`,
triggering C2), so keeping `pass_j = 1` overwrites `zState` with `0` whereas `alg1Run` preserves
`zState 1 = 1`. -/
theorem literal_c2_c5_pass_bug_counterexample :
    let st₁ := alg1Run Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY 1
    let st₂ := alg1Run Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY 2
    alg1PostReceiveZ Digraph.cycleFinThree st₁ 1 = 0 ∧ st₁.zState 1 = 1 ∧
      alg1PostReceiveZ Digraph.cycleFinThree st₁ 1 < st₁.zState 1 ∧
      literalC2C5NextZState 1 (alg1PostReceiveZ Digraph.cycleFinThree st₁ 1) (st₁.zState 1) = 0 ∧
      st₂.zState 1 = 1 := by
  dsimp only
  rw [alg1Run_eq_c3Comp cycleFinThreeInitialY 1, alg1Run_eq_c3Comp cycleFinThreeInitialY 2,
    alg1PostReceiveZ_cycleFinThree, literalC2C5NextZState_apply]
  decide

private lemma cycleFinThree_full_mass_at_seven (j : Fin 3) :
    (alg1Run Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY 7).zState j =
        Fintype.card (Fin 3) ∧
      (alg1Run Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY 7).yState j =
        ∑ i : Fin 3, cycleFinThreeInitialY i := by
  rw [alg1Run_eq_c3Comp]; revert j; decide

/-- Concrete multidimensional finite-time convergence witness on `Digraph.cycleFinThree`
(`n = 3 > 2`, `m = 3`, `d = 2`): from non-constant `cycleFinThreeInitialY`, `alg1Run` merges all
three masses and reaches exact quantized average consensus `(1/3, 1/3)` at step `S_t = 7 ≤ 27`. -/
theorem exists_nontrivial_alg1_convergence_within_nm_sq :
    Digraph.cycleFinThree.IsStronglyConnected ∧ Digraph.cycleFinThree.IsLoopless ∧
      2 < Fintype.card (Fin 3) ∧ Digraph.cycleFinThree.arcCount = 3 ∧
      (∀ j tr, Digraph.cycleFinThree.Adj j (cycleFinThreeTarget j tr)) ∧
      cycleFinThreeInitialY 0 ≠ cycleFinThreeInitialY 1 ∧
      ConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY
        (Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2) ∧
      AchievesExactQuantizedAverageConsensus
        (fun μ j ↦
          (alg1Run Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY μ).qState j)
        cycleFinThreeInitialY := by
  have hconv :
      ConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget cycleFinThreeInitialY
        (Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2) := by
    refine convergesWithinSteps_of_full_mass_at Digraph.cycleFinThree cycleFinThreeTarget
      cycleFinThreeTarget_adj cycleFinThreeInitialY (S_t := 7) ?_
      (fun j ↦ (cycleFinThree_full_mass_at_seven j).1)
      (fun j ↦ (cycleFinThree_full_mass_at_seven j).2)
    rw [cycleFinThree_arcCount]; decide
  exact ⟨Digraph.isStronglyConnected_cycleFinThree, cycleFinThree_isLoopless, by decide,
    cycleFinThree_arcCount, cycleFinThreeTarget_adj, by decide, hconv,
    achievesExactQuantizedAverageConsensus_of_convergesWithinSteps hconv⟩

end Setup1AndErrata

end Papers.arxiv_2207_08232
