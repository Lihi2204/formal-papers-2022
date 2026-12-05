module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerie King, Alex Thomo, Quinton Yong,
   "Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time", arXiv:2211.04627,
   https://arxiv.org/abs/2211.04627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04627.DegeneracyAlgorithm

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension to Full `$k$`-Core Decomposition (Section 8) and Theorem 1 (`t:main`)

This module formalizes Section 8 (`main.tex:588-615`) and the main headline result Theorem 1
(`t:main`, `main.tex:132-135`):
- **Modified Algorithm 1 (`approxKCorePMF`, Section 8.1)**: runs all `maxIters n ε c` while-loop
  iterations, assigning label `l_i` to newly surviving vertices `H_i \ P_i` and keeping already
  labelled vertices `P` pinned in `H`, followed by `P`-pinned exact peeling on the remaining
  unlabelled vertices `V' = univ \ P` with the cap-at-`l'` rule (`main.tex:594`).
- **Lemma 13 (`pinned_peeling_approx_core_numbers`, Section 8.2, `main.tex:599-607`)**: pinned
  peeling with the cap-at-`l'` rule assigns `(1 + ε)`-approximate core numbers to every unlabelled
  vertex `v ∈ V'`.
- **Formalization Note counterexample (`deleted_labelled_peeling_counterexample`)**: proves on an
  explicit 6-vertex graph (`K_5` plus a degree-2 vertex attached to two clique vertices) that
  deleting edges to already-labelled vertices `S_lab` instead of keeping `S_lab` pinned causes the
  peeling step to assign core number `0` to a vertex of true core number `2`, violating Lemma 13.
- **Section 8.3 Running Time (`approxKCorePMF_correct_and_nlogn`)**: jointly with probability at
  least `1 - 2 / n^c`, every vertex receives a `(1 + ε)`-approximate core number and total work is
  `O(n log n)`.
- **Theorem 1 (`theorem_main_kcore_decomposition`, `main.tex:132-135`)**: the hybrid algorithm
  `kCoreDecompMinPMF` achieves `(1 + ε)`-approximate core numbers for all vertices with probability
  at least `1 - 2 / n^c` in `O(n + min{m, n log n})` time (`O(min{m, n log n})` when `n ≤ m`).
- **Non-vacuity witness (`main_theorems_nonvacuous_witness`)**: instantiates the main theorems on
  the concrete non-degenerate graph `K_4` (`n = 4`, `m = 6`, `δ = 3`, `ε = 1`, `c = 1`).

## Main definitions

- `Papers.arxiv_2211_04627.KCoreRun`, `Papers.arxiv_2211_04627.approxKCorePMF`: Section 8
  modified Algorithm 1 for `$k$`-core decomposition.
- `Papers.arxiv_2211_04627.KCoreOutput`, `Papers.arxiv_2211_04627.kCoreDecompMinPMF`:
  hybrid `O(min{m, n log n})` `$k$`-core decomposition algorithm.
- `Papers.arxiv_2211_04627.kCoreRuntimeConst`: explicit constant for the `O(n log n)` /
  `O(min{m, n log n})` running-time bounds.

## Main results

- `Papers.arxiv_2211_04627.pinned_peeling_approx_core_numbers`: Section 8.2 Lemma 13.
- `Papers.arxiv_2211_04627.deleted_labelled_peeling_counterexample`: counterexample for naive
  deletion of edges to `S_lab`.
- `Papers.arxiv_2211_04627.approxKCorePMF_correct_and_nlogn`: Section 8 correctness and
  `O(n log n)` runtime.
- `Papers.arxiv_2211_04627.theorem_main_kcore_decomposition` and
  `Papers.arxiv_2211_04627.theorem_main_kcore_decomposition_of_le_edges`: Theorem 1 (`t:main`).
- `Papers.arxiv_2211_04627.main_theorems_nonvacuous_witness`: joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph Cslib.Probability.PMF

section Lemma13AndCounterexample

/-- **Section 8.2 Lemma 13 (`main.tex:599-607`)**: suppose every already-labelled vertex `u ∈ P`
has true core number at least `l' / (1 + (3/2) * ε₁)` and every unlabelled vertex `v ∉ P` has true
core number strictly less than `l' * (1 + ε₁)`. Then running `P`-pinned peeling on `v ∉ P` and
capping any output strictly exceeding `l' / (1 + (3/2) * ε₁)` at `l'` assigns a
`(1 + ε)`-approximate core number to every `v ∉ P`. -/
theorem pinned_peeling_approx_core_numbers {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {P : Finset (Fin n)} {l' ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hP : ∀ u ∈ P, l' / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G u : ℝ))
    (hV' : ∀ v : Fin n, v ∉ P → (coreNumber G v : ℝ) < l' * (1 + eps1 ε))
    {v : Fin n} (hv : v ∉ P) :
    let k := pinnedCoreNumber G P v
    let label : ℝ := if l' / (1 + (3 / 2 : ℝ) * eps1 ε) < (k : ℝ) then l' else (k : ℝ)
    (coreNumber G v : ℝ) / (1 + ε) ≤ label ∧ label ≤ (1 + ε) * (coreNumber G v : ℝ) := by
  intro k label
  have h1e : 0 < 1 + ε := by linarith
  have h1e1 : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  have h32pos : 0 < 1 + (3 / 2 : ℝ) * eps1 ε := by linarith [eps1_pos hε0]
  obtain ⟨hsq_le, h32_le⟩ := approx_factors_le hε0 hε1
  by_cases hgt : l' / (1 + (3 / 2 : ℝ) * eps1 ε) < (k : ℝ)
  · simp only [label, hgt, ↓reduceIte]
    have hlo : l' / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G v : ℝ) :=
      le_coreNumber_of_lt_pinnedCoreNumber G hP hgt
    have hhi : (coreNumber G v : ℝ) < l' * (1 + eps1 ε) := hV' v hv
    have hl'_pos : 0 < l' := by
      by_contra hle
      push Not at hle
      have h0 : l' * (1 + eps1 ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h1e1.le
      have hc0 : (0 : ℝ) ≤ (coreNumber G v : ℝ) := Nat.cast_nonneg _
      linarith
    constructor
    · rw [div_le_iff₀ h1e]
      have hle_e : 1 + eps1 ε ≤ 1 + ε := by rw [eps1_eq_div_three]; linarith
      nlinarith
    · have hl'_le : l' ≤ (coreNumber G v : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) :=
        (div_le_iff₀ h32pos).mp hlo
      have hmul : (coreNumber G v : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) ≤
          (coreNumber G v : ℝ) * (1 + ε) :=
        mul_le_mul_of_nonneg_left h32_le (Nat.cast_nonneg _)
      linarith
  · simp only [label, hgt, ↓reduceIte]
    push Not at hgt
    have heq : k = coreNumber G v := pinnedCoreNumber_eq_of_le G hP hgt
    rw [heq]
    constructor
    · rw [div_le_iff₀ h1e]
      nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]
    · nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]

/-- Six-vertex counterexample graph: a 5-clique on `{0, 1, 2, 3, 4}` plus vertex `5` adjacent to
`{0, 1}`. -/
def k5PlusEarGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
    (u.val = 5 ∧ v.val < 2) ∨ (v.val = 5 ∧ u.val < 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `k5PlusEarGraph`. -/
instance instDecidableRelK5PlusEar : DecidableRel k5PlusEarGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
    (u.val = 5 ∧ v.val < 2) ∨ (v.val = 5 ∧ u.val < 2))))

/-- **Formalization Note counterexample for Section 8.1–8.2 (`main.tex:591-607`)**:
on `k5PlusEarGraph` (`K_5` on `{0, 1, 2, 3, 4}` plus vertex `5` adjacent to `{0, 1}`), the true
core numbers are `4` on `S_lab = {0, 1, 2, 3, 4}` and `2` on vertex `5`. Thus `S_lab` satisfies
all preconditions of Lemma 13 with `l' = 4` for every `ε ∈ (0, 1]`. Yet deleting `S_lab` (running
peeling on the induced subgraph `G[V']` on `V' = {5}` without preserving edges into `S_lab`)
assigns core number `0` to vertex `5`, violating `(1 + ε)`-approximation for every `ε > 0`;
conversely, pinned peeling (`pinnedCoreNumber`) recovers the exact core number `2`. -/
theorem deleted_labelled_peeling_counterexample {ε : ℝ} (hε0 : 0 < ε) :
    let S_lab : Finset (Fin 6) := Finset.univ.filter fun u : Fin 6 ↦ u.val < 5
    let V' : Finset (Fin 6) := Finset.univ \ S_lab
    (∀ u ∈ S_lab, coreNumber k5PlusEarGraph u = 4) ∧
    coreNumber k5PlusEarGraph 5 = 2 ∧
    (∀ u ∈ S_lab, (4 : ℝ) / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber k5PlusEarGraph u : ℝ)) ∧
    ((coreNumber k5PlusEarGraph 5 : ℝ) < (4 : ℝ) * (1 + eps1 ε)) ∧
    pinnedCoreNumber k5PlusEarGraph S_lab 5 = 2 ∧
    (∀ v : (V' : Set (Fin 6)),
      coreNumber (k5PlusEarGraph.induce (V' : Set (Fin 6))) v = 0 ∧
      ¬ ((coreNumber k5PlusEarGraph v.1 : ℝ) / (1 + ε) ≤
          (coreNumber (k5PlusEarGraph.induce (V' : Set (Fin 6))) v : ℝ))) := by
  intro S_lab V'
  have hc5_le : coreNumber k5PlusEarGraph 5 ≤ 2 := by
    have hdeg5 : k5PlusEarGraph.degree 5 = 2 := by decide
    exact (coreNumber_le_degree k5PlusEarGraph 5).trans hdeg5.le
  have hS_core_ge : ∀ u ∈ S_lab, 4 ≤ coreNumber k5PlusEarGraph u := fun u hu ↦ by
    refine le_coreNumber_of_forall_inducedDeg (S := S_lab) ?_ hu
    intro w hw
    have h4 : ∀ x : Fin 6, x ∈ S_lab → 4 ≤ inducedDeg k5PlusEarGraph S_lab x := by
      simp_rw [inducedDeg_eq_card_filter]; decide
    exact h4 w hw
  have hS_core_le : ∀ u ∈ S_lab, coreNumber k5PlusEarGraph u ≤ 4 := fun u hu ↦ by
    by_contra hgt
    have hu5 : u ∈ kCoreVerts k5PlusEarGraph 5 := (le_coreNumber_iff _).mp (by omega)
    have hnot5 : (5 : Fin 6) ∉ kCoreVerts k5PlusEarGraph 5 := fun hmem ↦ by
      have := (le_coreNumber_iff _).mpr hmem
      omega
    have hsub : kCoreVerts k5PlusEarGraph 5 ⊆ S_lab := fun w hw ↦ by
      have hw5 : w ≠ 5 := fun heq ↦ hnot5 (heq ▸ hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hind : inducedDeg k5PlusEarGraph (kCoreVerts k5PlusEarGraph 5) u ≤
        inducedDeg k5PlusEarGraph S_lab u := inducedDeg_mono hsub u
    have h4 : ∀ x : Fin 6, x ∈ S_lab → inducedDeg k5PlusEarGraph S_lab x ≤ 4 := by
      simp_rw [inducedDeg_eq_card_filter]; decide
    have hge := le_inducedDeg_kCoreVerts k5PlusEarGraph 5 hu5
    have hle := h4 u hu
    omega
  have hS_core : ∀ u ∈ S_lab, coreNumber k5PlusEarGraph u = 4 := fun u hu ↦
    le_antisymm (hS_core_le u hu) (hS_core_ge u hu)
  have hc5_ge : 2 ≤ coreNumber k5PlusEarGraph 5 := by
    refine le_coreNumber_of_forall_inducedDeg (S := Finset.univ) ?_ (Finset.mem_univ 5)
    intro w _
    have hall : ∀ x : Fin 6, 2 ≤ inducedDeg k5PlusEarGraph Finset.univ x := by
      simp_rw [inducedDeg_eq_card_filter]; decide
    exact hall w
  have hc5 : coreNumber k5PlusEarGraph 5 = 2 := le_antisymm hc5_le hc5_ge
  have h1e : 0 < 1 + ε := by linarith
  have h32pos : 0 < 1 + (3 / 2 : ℝ) * eps1 ε := by linarith [eps1_pos hε0]
  have hP_cond : ∀ u ∈ S_lab,
      (4 : ℝ) / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber k5PlusEarGraph u : ℝ) := fun u hu ↦ by
    rw [hS_core u hu, Nat.cast_ofNat, div_le_iff₀ h32pos]
    nlinarith [eps1_pos hε0]
  have h5_lt : (coreNumber k5PlusEarGraph 5 : ℝ) < (4 : ℝ) * (1 + eps1 ε) := by
    rw [hc5, Nat.cast_ofNat]
    nlinarith [eps1_pos hε0]
  have hpin5 : pinnedCoreNumber k5PlusEarGraph S_lab 5 = 2 := by
    refine le_antisymm ?_ (hc5 ▸ coreNumber_le_pinnedCoreNumber k5PlusEarGraph S_lab 5)
    by_contra hgt
    have hmem : (5 : Fin 6) ∈ pinnedKCoreVerts k5PlusEarGraph S_lab 3 :=
      (le_pinnedCoreNumber_iff k5PlusEarGraph S_lab (by decide)).mp (by omega)
    have h5notS : (5 : Fin 6) ∉ S_lab := by decide
    have hdeg := le_inducedDeg_pinnedKCoreVerts k5PlusEarGraph S_lab 3 hmem h5notS
    have hdeg5 : k5PlusEarGraph.degree 5 = 2 := by decide
    have hle := inducedDeg_le_degree k5PlusEarGraph (pinnedKCoreVerts k5PlusEarGraph S_lab 3) 5
    omega
  refine ⟨hS_core, hc5, hP_cond, h5_lt, hpin5, fun v ↦ ?_⟩
  have hv5 : v.1 = 5 := by
    have hvmem : v.1 ∈ V' := v.2
    have honly : ∀ x : Fin 6, x ∈ V' → x = 5 := by decide
    exact honly v.1 hvmem
  have hcore0 : coreNumber (k5PlusEarGraph.induce (V' : Set (Fin 6))) v = 0 := by
    have hle := coreNumber_le_degree (k5PlusEarGraph.induce (V' : Set (Fin 6))) v
    have hdeg0 : (k5PlusEarGraph.induce (V' : Set (Fin 6))).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw5 : w.1 = 5 := by
        have honly : ∀ x : Fin 6, x ∈ V' → x = 5 := by decide
        exact honly w.1 w.2
      exact hw.ne (Subtype.ext (hv5.trans hw5.symm))
    omega
  refine ⟨hcore0, ?_⟩
  rw [hv5, hc5, hcore0, Nat.cast_zero, Nat.cast_ofNat, not_le]
  exact div_pos (by norm_num) h1e

end Lemma13AndCounterexample

section Section8Algorithm

/-- Execution trace and output of the Section 8 modified Algorithm 1 (`main.tex:591-594`). -/
structure KCoreRun (n : ℕ) where
  /-- Approximate core number assigned to every vertex `v : Fin n`. -/
  labels : Fin n → ℝ
  /-- Total work: initial `n` degree queries + while-loop queue work + Line 32 pinned peeling
  work (`n + ∑ v ∈ univ \ whileLabelled, deg(v)`). -/
  totalWork : ℕ
  /-- Set of vertices labelled during the while-loop before `p ≥ 1`. -/
  whileLabelled : Finset (Fin n)
  /-- Last label `l'` assigned during the while-loop (`none` if no vertex was labelled there). -/
  lastWhileLabel : Option ℝ
  /-- Recorded `(iteration index, pinned set P_i, peeling trajectory seq_i)` for all executed
  while-loop iterations. -/
  iterRecords : List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n)))

/-- Final label assignment at Line 32 of Section 8 modified Algorithm 1 (`main.tex:594`): keeps
already-labelled vertices `v ∈ P` at `labels v`, runs `P`-pinned exact peeling on `v ∉ P`, and caps
any unlabelled core estimate strictly exceeding `l' / (1 + (3/2) * ε₁)` at `l'`. -/
noncomputable def kCoreFinalLabels {n : ℕ} (A : IncidenceListGraph n) (ε : ℝ)
    (P : Finset (Fin n)) (labels : Fin n → ℝ) (lastLbl : Option ℝ) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ P then
    labels v
  else
    let k := incidencePinnedCoreNumber A P v
    match lastLbl with
    | some l' =>
      if l' / (1 + (3 / 2 : ℝ) * eps1 ε) < (k : ℝ) then l' else (k : ℝ)
    | none => (k : ℝ)

/-- Recursive while-loop of Section 8 modified Algorithm 1 (`main.tex:591-594`): keeps already
labelled vertices `P` pinned in `H` across iterations and runs `P`-pinned peeling on `univ \ P`
when `p ≥ 1`. -/
noncomputable def approxKCoreLoop {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    (i rem : ℕ) → i + rem = maxIters n ε c →
      Finset (Fin n) → (Fin n → ℝ) → Option ℝ → ℕ →
      List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n))) → PMF (KCoreRun n)
  | _, 0, _, P, labels, lastLbl, workAcc, recs =>
    PMF.pure
      { labels := kCoreFinalLabels A ε P labels lastLbl
        totalWork := workAcc + (n + ∑ v ∈ Finset.univ \ P, A.degQuery v)
        whileLabelled := P
        lastWhileLabel := lastLbl
        iterRecords := recs }
  | i, rem + 1, hsum, P, labels, lastLbl, workAcc, recs =>
    let hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
    (iterSamplePMF A (thresholdAt n ε i) P (probAt n ε c i) hl).bind fun samples ↦
      let st := runQueueIter A (thresholdAt n ε i) P (probAt n ε c i) samples
      let newly := st.H \ P
      let P' := st.H
      let labels' : Fin n → ℝ := fun v ↦ if v ∈ newly then thresholdAt n ε i else labels v
      let lastLbl' : Option ℝ := if newly.Nonempty then some (thresholdAt n ε i) else lastLbl
      let seq := sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) samples
      approxKCoreLoop A ε c hn hε0 hε1 hc (i + 1) rem (by omega)
        P' labels' lastLbl' (workAcc + st.work) ((i, P, seq) :: recs)

/-- **Section 8 modified Algorithm 1 (`main.tex:591-594`)**: computes `(1 + ε)`-approximate core
numbers for all vertices in `O(n log n)` time with probability at least `1 - 2 / n^c`. -/
noncomputable def approxKCorePMF {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) : PMF (KCoreRun n) :=
  approxKCoreLoop A ε c hn hε0 hε1 hc 0 (maxIters n ε c) (Nat.zero_add _)
    ∅ (fun _ ↦ 0) none n []

/-- Good event for `approxKCorePMF`: every executed while-loop iteration `(i, P_i, seq_i)`
satisfies Conditions (1)–(2) with pinned set `P_i`. -/
def KCoreRun.Good {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ)
    (r : KCoreRun n) : Prop :=
  ∀ entry ∈ r.iterRecords,
    SatisfiesPeelingConditions G entry.2.1
      (thresholdAt n ε entry.1 * (1 + eps1 ε))
      (thresholdAt n ε entry.1 / (1 + (3 / 2 : ℝ) * eps1 ε)) entry.2.2

/-- Inductive prefix invariant tracking label bounds, unlabelled core upper bounds, and cumulative
sampling/queue work across iterations of `approxKCoreLoop`. -/
private structure KCorePrefixInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (ε c : ℝ) (i : ℕ)
    (P : Finset (Fin n)) (labels : Fin n → ℝ) (lastLbl : Option ℝ) (workAcc : ℕ)
    (recs : List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n)))) : Prop where
  hrecs_good : ∀ entry ∈ recs,
    SatisfiesPeelingConditions G entry.2.1
      (thresholdAt n ε entry.1 * (1 + eps1 ε))
      (thresholdAt n ε entry.1 / (1 + (3 / 2 : ℝ) * eps1 ε)) entry.2.2
  hlabelled_bounds : ∀ u ∈ P,
    (∃ j < i, labels u = thresholdAt n ε j) ∧
    labels u / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G u : ℝ) ∧
    (coreNumber G u : ℝ) < labels u * (1 + eps1 ε) ^ 2
  hunlabelled_upper : ∀ v : Fin n, v ∉ P →
    (coreNumber G v : ℝ) < thresholdAt n ε i * (1 + eps1 ε) ^ 2
  hlast_none : lastLbl = none → P = ∅
  hlast_some : ∀ l', lastLbl = some l' →
    (∀ u ∈ P, l' / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G u : ℝ)) ∧
    (∀ v : Fin n, v ∉ P → (coreNumber G v : ℝ) < l' * (1 + eps1 ε))
  hwork_bound : (workAcc : ℝ) ≤ (n : ℝ) +
    3 * (i : ℝ) * (n : ℝ) +
    2 * ∑ v : Fin n,
      (if v ∈ P then
        lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v)
      else
        ∑ k ∈ Finset.range i, probAt n ε c k) * (G.degree v : ℝ)

/-- Deterministic postcondition implied by `KCorePrefixInv` upon completing all `maxIters n ε c`
iterations. -/
private structure KCoreFinalGood {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε c : ℝ) (r : KCoreRun n) : Prop where
  happrox : ∀ v : Fin n,
    (coreNumber G v : ℝ) / (1 + ε) ≤ r.labels v ∧
    r.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)
  hwork : (r.totalWork : ℝ) ≤
    (4 + 3 / Real.log (1 + eps1 ε) +
      (4 * (1 + eps1 ε) ^ 3 / eps1 ε + 2 * (1 + eps1 ε) ^ 2) * lpLogConst ε c) *
      (n : ℝ) * Real.log (n : ℝ)

private lemma kCorePrefixInv_init {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : IncidenceListGraph n) {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) :
    KCorePrefixInv G A ε c 0 ∅ (fun _ ↦ 0) none n [] where
  hrecs_good := fun _ h ↦ absurd h List.not_mem_nil
  hlabelled_bounds := fun _ hu ↦ absurd hu (Finset.notMem_empty _)
  hunlabelled_upper := fun v _ ↦ by
    have hlt : (coreNumber G v : ℝ) < (n : ℝ) := by
      have := coreNumber_lt_card G v
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hcalc : thresholdAt n ε 0 * (1 + eps1 ε) ^ 2 = (n : ℝ) * (1 + eps1 ε) := by
      rw [thresholdAt_zero]; field_simp
    rw [hcalc]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith [eps1_pos hε0]
  hlast_none := fun _ ↦ rfl
  hlast_some := fun _ h ↦ by cases h
  hwork_bound := by simp

private lemma kCorePrefixInv_step {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    {i : ℕ} {P : Finset (Fin n)} {labels : Fin n → ℝ} {lastLbl : Option ℝ} {workAcc : ℕ}
    {recs : List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n)))}
    (hinv : KCorePrefixInv G A ε c i P labels lastLbl workAcc recs)
    (samples : IterSamples A (thresholdAt n ε i) P (probAt n ε c i))
    (hcond : SatisfiesPeelingConditions G P
      (thresholdAt n ε i * (1 + eps1 ε))
      (thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε))
      (sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) samples)) :
    let st := runQueueIter A (thresholdAt n ε i) P (probAt n ε c i) samples
    let newly := st.H \ P
    let P' := st.H
    let labels' : Fin n → ℝ := fun v ↦ if v ∈ newly then thresholdAt n ε i else labels v
    let lastLbl' : Option ℝ := if newly.Nonempty then some (thresholdAt n ε i) else lastLbl
    let seq := sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) samples
    KCorePrefixInv G A ε c (i + 1) P' labels' lastLbl' (workAcc + st.work)
      ((i, P, seq) :: recs) := by
  intro st newly P' labels' lastLbl' seq
  have hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have h1pos : 0 < 1 + eps1 ε := by linarith
  have h32pos : 0 < 1 + (3 / 2 : ℝ) * eps1 ε := by linarith [eps1_pos hε0]
  have hst_H : st.H = seq n :=
    (runQueueIter_H_eq_sampledPeelFinal hl samples).trans
      (sampledPeelFinal_eq_seq_card A (thresholdAt n ε i) P (probAt n ε c i) samples)
  have hP_sub : P ⊆ P' := by
    dsimp only [P']
    rw [hst_H]
    exact subset_sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) samples n
  have hP_d2 : ∀ u ∈ P, thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G u : ℝ) := by
    intro u hu
    obtain ⟨⟨j, hj, hlu⟩, hlo, _⟩ := hinv.hlabelled_bounds u hu
    have hthr_le : thresholdAt n ε i ≤ thresholdAt n ε j := thresholdAt_anti hε0 (by omega)
    have hdiv_le : thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε) ≤
        labels u / (1 + (3 / 2 : ℝ) * eps1 ε) := by
      rw [hlu]
      exact div_le_div_of_nonneg_right hthr_le h32pos.le
    exact hdiv_le.trans hlo
  have hH_d2 : ∀ u ∈ P', thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G u : ℝ) :=
    fun u hu ↦ by
      dsimp only [P'] at hu
      rw [hst_H] at hu
      exact hconditions_final_H hcond hP_d2 u hu
  have hL_d1 : ∀ v : Fin n, v ∉ P' →
      (coreNumber G v : ℝ) < thresholdAt n ε i * (1 + eps1 ε) := fun v hv ↦ by
    dsimp only [P'] at hv
    rw [hst_H] at hv
    exact hconditions_final_L hcond v hv
  refine
    { hrecs_good := fun entry hentry ↦ by
        rcases List.mem_cons.mp hentry with rfl | hmem
        · exact hcond
        · exact hinv.hrecs_good entry hmem
      hlabelled_bounds := fun u huP' ↦ by
        by_cases huP : u ∈ P
        · have hu_not_new : u ∉ newly := fun h ↦ (Finset.mem_sdiff.mp h).2 huP
          simp only [labels', hu_not_new, ↓reduceIte]
          obtain ⟨⟨j, hj, hlu⟩, hlo, hhi⟩ := hinv.hlabelled_bounds u huP
          exact ⟨⟨j, by omega, hlu⟩, hlo, hhi⟩
        · have hu_new : u ∈ newly := Finset.mem_sdiff.mpr ⟨huP', huP⟩
          simp only [labels', hu_new, ↓reduceIte]
          exact ⟨⟨i, Nat.lt_succ_self i, rfl⟩, hH_d2 u huP', hinv.hunlabelled_upper u huP⟩
      hunlabelled_upper := fun v hvP' ↦ by
        have hlt := hL_d1 v hvP'
        have hthr : thresholdAt n ε (i + 1) * (1 + eps1 ε) ^ 2 =
            thresholdAt n ε i * (1 + eps1 ε) := by
          rw [thresholdAt_succ]; field_simp
        rwa [hthr]
      hlast_none := fun hnone ↦ by
        by_cases hne : newly.Nonempty
        · simp only [lastLbl', hne, ↓reduceIte] at hnone
          cases hnone
        · simp only [lastLbl', hne, ↓reduceIte] at hnone
          have hP_empty : P = ∅ := hinv.hlast_none hnone
          have hnew_empty : newly = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          ext v
          simp only [Finset.notMem_empty, iff_false]
          intro hvP'
          have hvP : v ∈ P := by
            by_contra hvnot
            exact Finset.notMem_empty v (hnew_empty ▸ Finset.mem_sdiff.mpr ⟨hvP', hvnot⟩)
          rw [hP_empty] at hvP
          exact Finset.notMem_empty v hvP
      hlast_some := fun l' hsome ↦ by
        by_cases hne : newly.Nonempty
        · simp only [lastLbl', hne, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          exact ⟨hH_d2, hL_d1⟩
        · simp only [lastLbl', hne, ↓reduceIte] at hsome
          have hnew_empty : newly = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hP'_eq : P' = P := by
            refine Finset.Subset.antisymm (fun v hvP' ↦ ?_) hP_sub
            by_contra hvnot
            exact Finset.notMem_empty v (hnew_empty ▸ Finset.mem_sdiff.mpr ⟨hvP', hvnot⟩)
          rw [hP'_eq]
          exact hinv.hlast_some l' hsome
      hwork_bound := ?_ }
  -- Bound the work increment `st.work`.
  have hst_work : (st.work : ℝ) ≤
      2 * (∑ v ∈ activeVerts A (thresholdAt n ε i) P,
        (sampleCount A (thresholdAt n ε i) P (probAt n ε c i) v : ℝ)) +
      (#(activeVerts A (thresholdAt n ε i) P) : ℝ) := by
    have hnat := runQueueIter_work_le hl samples
    rw [iterSampleTotal_eq] at hnat
    exact_mod_cast hnat
  have hp_nn : 0 ≤ probAt n ε c i := (probAt_pos hn hε0 hε1 hc i).le
  have hsc_sum : ∑ v ∈ activeVerts A (thresholdAt n ε i) P,
      (sampleCount A (thresholdAt n ε i) P (probAt n ε c i) v : ℝ) ≤
      ∑ v : Fin n, (if v ∈ P then (0 : ℝ) else probAt n ε c i) * (G.degree v : ℝ) + (n : ℝ) := by
    calc ∑ v ∈ activeVerts A (thresholdAt n ε i) P,
          (sampleCount A (thresholdAt n ε i) P (probAt n ε c i) v : ℝ)
        ≤ ∑ v ∈ activeVerts A (thresholdAt n ε i) P,
            (probAt n ε c i * (G.degree v : ℝ) + 1) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [sampleCount_of_mem_activeVerts hv, hA.degQuery_eq_degree v]
          exact (Nat.ceil_lt_add_one (mul_nonneg hp_nn (Nat.cast_nonneg _))).le
      _ = (∑ v ∈ activeVerts A (thresholdAt n ε i) P, probAt n ε c i * (G.degree v : ℝ)) +
            (#(activeVerts A (thresholdAt n ε i) P) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (∑ v : Fin n, (if v ∈ P then (0 : ℝ) else probAt n ε c i) * (G.degree v : ℝ)) +
            (n : ℝ) := by
          refine add_le_add ?_ ?_
          · calc ∑ v ∈ activeVerts A (thresholdAt n ε i) P, probAt n ε c i * (G.degree v : ℝ)
                = ∑ v ∈ activeVerts A (thresholdAt n ε i) P,
                    (if v ∈ P then (0 : ℝ) else probAt n ε c i) * (G.degree v : ℝ) := by
                  refine Finset.sum_congr rfl fun v hv ↦ ?_
                  simp [(mem_activeVerts_iff.mp hv).2]
              _ ≤ ∑ v : Fin n, (if v ∈ P then (0 : ℝ) else probAt n ε c i) * (G.degree v : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun v ↦ by
                    split_ifs <;> positivity
          · have hcard : #(activeVerts A (thresholdAt n ε i) P) ≤ n :=
              (Finset.card_le_univ _).trans (by simp)
            exact_mod_cast hcard
  have hcardA : (#(activeVerts A (thresholdAt n ε i) P) : ℝ) ≤ (n : ℝ) := by
    have hcard : #(activeVerts A (thresholdAt n ε i) P) ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hcard
  have hprob_step :
      (∑ v : Fin n,
        (if v ∈ P then lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v)
          else ∑ k ∈ Finset.range i, probAt n ε c k) * (G.degree v : ℝ)) +
      (∑ v : Fin n, (if v ∈ P then (0 : ℝ) else probAt n ε c i) * (G.degree v : ℝ)) ≤
      ∑ v : Fin n,
        (if v ∈ P' then lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels' v)
          else ∑ k ∈ Finset.range (i + 1), probAt n ε c k) * (G.degree v : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases hvP : v ∈ P
    · have hvP' : v ∈ P' := hP_sub hvP
      have hv_not_new : v ∉ newly := fun h ↦ (Finset.mem_sdiff.mp h).2 hvP
      simp [hvP, hvP', labels', hv_not_new]
    · by_cases hvP' : v ∈ P'
      · have hv_new : v ∈ newly := Finset.mem_sdiff.mpr ⟨hvP', hvP⟩
        simp only [hvP, ↓reduceIte, hvP', labels', hv_new]
        rw [← Finset.sum_range_succ]
        have hsum := sum_probAt_range_le hn hε0 hε1 hc (i + 1) (Nat.succ_pos i)
        simpa only [Nat.add_sub_cancel] using hsum
      · simp only [hvP, ↓reduceIte, hvP']
        rw [Finset.sum_range_succ]
  have hprev := hinv.hwork_bound
  push_cast
  linarith

private lemma kCoreFinalGood_of_prefixInv {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    {P : Finset (Fin n)} {labels : Fin n → ℝ} {lastLbl : Option ℝ} {workAcc : ℕ}
    {recs : List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n)))}
    (hinv : KCorePrefixInv G A ε c (maxIters n ε c) P labels lastLbl workAcc recs) :
    KCoreFinalGood G ε c
      { labels := kCoreFinalLabels A ε P labels lastLbl
        totalWork := workAcc + (n + ∑ v ∈ Finset.univ \ P, A.degQuery v)
        whileLabelled := P
        lastWhileLabel := lastLbl
        iterRecords := recs } := by
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have h1pos : 0 < 1 + eps1 ε := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hlog1_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlp_le : lpProduct n ε c ≤ lpLogConst ε c * Real.log (n : ℝ) :=
    lpProduct_le_mul_log hn hε0 hε1
  have hlp_nn : 0 ≤ lpProduct n ε c := by
    rw [← thresholdAt_mul_probAt (by omega) hε0 0]
    exact mul_nonneg (thresholdAt_pos (by omega) hε0 0).le (probAt_pos hn hε0 hε1 hc 0).le
  obtain ⟨hsq_le, h32_le⟩ := approx_factors_le hε0 hε1
  refine ⟨?_, ?_⟩
  · -- Part 1: `(1 + ε)`-approximation for every vertex `v : Fin n`.
    intro v
    dsimp only [kCoreFinalLabels]
    by_cases hvP : v ∈ P
    · simp only [hvP, ↓reduceIte]
      obtain ⟨_, hlo, hhi⟩ := hinv.hlabelled_bounds v hvP
      constructor
      · have hdiv1 : (coreNumber G v : ℝ) / (1 + ε) ≤
            (coreNumber G v : ℝ) / (1 + eps1 ε) ^ 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos h1pos) hsq_le
        have hdiv2 : (coreNumber G v : ℝ) / (1 + eps1 ε) ^ 2 ≤ labels v :=
          (div_le_iff₀ (sq_pos_of_pos h1pos)).mpr hhi.le
        exact hdiv1.trans hdiv2
      · have h32pos : 0 < 1 + (3 / 2 : ℝ) * eps1 ε := by linarith
        have h1 : labels v ≤ (coreNumber G v : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) :=
          (div_le_iff₀ h32pos).mp hlo
        have h2 : (coreNumber G v : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) ≤
            (coreNumber G v : ℝ) * (1 + ε) :=
          mul_le_mul_of_nonneg_left h32_le (Nat.cast_nonneg _)
        linarith
    · simp only [hvP, ↓reduceIte, incidencePinnedCoreNumber_eq hA P v]
      cases hlast : lastLbl with
      | none =>
        have hP_empty : P = ∅ := hinv.hlast_none hlast
        simp only [hP_empty, pinnedCoreNumber_empty]
        constructor
        · rw [div_le_iff₀ h1e]
          nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]
        · nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]
      | some l' =>
        obtain ⟨hP_l', hV'_l'⟩ := hinv.hlast_some l' hlast
        exact pinned_peeling_approx_core_numbers hε0 hε1 hP_l' hV'_l' hvP
  · -- Part 2: `O(n log n)` total work via `sum_degree_div_weight_le` + `sum_degree_coreNumber_le`.
    dsimp only
    -- Sub-bound 1: while-loop reciprocal-weight sum.
    have hsum_deg_w : ∑ v : Fin n,
        (if v ∈ P then
          lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v)
        else
          ∑ k ∈ Finset.range (maxIters n ε c), probAt n ε c k) * (G.degree v : ℝ) ≤
        2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
      let w : Fin n → ℝ := fun v ↦
        if v ∈ P then labels v
        else match maxIters n ε c with
          | 0 => thresholdAt n ε 0
          | m' + 1 => thresholdAt n ε m'
      have hw_pos : ∀ v : Fin n, 0 < w v := fun v ↦ by
        dsimp only [w]
        by_cases hvP : v ∈ P
        · simp only [hvP, ↓reduceIte]
          obtain ⟨⟨j, _, hlu⟩, _, _⟩ := hinv.hlabelled_bounds v hvP
          rw [hlu]
          exact thresholdAt_pos (by omega) hε0 j
        · simp only [hvP, ↓reduceIte]
          cases maxIters n ε c with
          | zero => exact thresholdAt_pos (by omega) hε0 0
          | succ m' => exact thresholdAt_pos (by omega) hε0 m'
      have hw_core : ∀ v : Fin n, (coreNumber G v : ℝ) ≤ (1 + eps1 ε) ^ 2 * w v := fun v ↦ by
        dsimp only [w]
        by_cases hvP : v ∈ P
        · simp only [hvP, ↓reduceIte]
          linarith [(hinv.hlabelled_bounds v hvP).2.2]
        · simp only [hvP, ↓reduceIte]
          have hu := hinv.hunlabelled_upper v hvP
          cases hJ : maxIters n ε c with
          | zero =>
            rw [hJ] at hu
            linarith
          | succ m' =>
            rw [hJ] at hu
            have hthr : thresholdAt n ε (m' + 1) ≤ thresholdAt n ε m' := by
              rw [thresholdAt_succ]
              exact div_le_self (thresholdAt_pos (by omega) hε0 m').le h1gt.le
            have hsq_nn : 0 ≤ (1 + eps1 ε) ^ 2 := sq_nonneg _
            nlinarith
      have hterm_le : ∀ v : Fin n,
          (if v ∈ P then
            lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v)
          else
            ∑ k ∈ Finset.range (maxIters n ε c), probAt n ε c k) * (G.degree v : ℝ) ≤
          (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) * ((G.degree v : ℝ) / w v) := fun v ↦ by
        by_cases hvP : v ∈ P
        · simp only [hvP, ↓reduceIte, w]
          have heq : lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v) * (G.degree v : ℝ) =
              lpProduct n ε c * (1 + eps1 ε) / eps1 ε * ((G.degree v : ℝ) / labels v) := by
            field_simp
          exact le_of_eq heq
        · simp only [hvP, ↓reduceIte, w]
          cases hJ : maxIters n ε c with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, zero_mul]
            have hthr_pos : 0 < thresholdAt n ε 0 := thresholdAt_pos (by omega) hε0 0
            positivity
          | succ m' =>
            have hprob := sum_probAt_range_le hn hε0 hε1 hc (m' + 1) (Nat.succ_pos m')
            simp only [Nat.add_sub_cancel] at hprob
            have hmul := mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg (α := ℝ) (G.degree v))
            have heq : lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε m') *
                (G.degree v : ℝ) =
                lpProduct n ε c * (1 + eps1 ε) / eps1 ε *
                  ((G.degree v : ℝ) / thresholdAt n ε m') := by
              field_simp
            linarith
      have hrecip := sum_degree_div_weight_le G (w := w) (α := (1 + eps1 ε) ^ 2)
        (by positivity) hw_pos hw_core
      simp only [Fintype.card_fin] at hrecip
      calc ∑ v : Fin n,
            (if v ∈ P then lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * labels v)
              else ∑ k ∈ Finset.range (maxIters n ε c), probAt n ε c k) * (G.degree v : ℝ)
          ≤ ∑ v : Fin n,
              (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) * ((G.degree v : ℝ) / w v) :=
            Finset.sum_le_sum fun v _ ↦ hterm_le v
        _ = (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
              ∑ v : Fin n, (G.degree v : ℝ) / w v := by rw [← Finset.mul_sum]
        _ ≤ (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) * (2 * (1 + eps1 ε) ^ 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hrecip (by positivity)
        _ = (2 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) * lpProduct n ε c := by ring
        _ ≤ (2 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) * (lpLogConst ε c * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlp_le (by positivity)
        _ = 2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
            ring
    -- Sub-bound 2: Line 32 pinned-peeling degree sum on `univ \ P`.
    have hpeel_deg : (∑ v ∈ Finset.univ \ P, (A.degQuery v : ℝ)) ≤
        2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
      simp_rw [hA.degQuery_eq_degree]
      let K : ℕ := Nat.floor (lpProduct n ε c * (1 + eps1 ε) ^ 2)
      have hsub_K : Finset.univ \ P ⊆ Finset.univ.filter fun v : Fin n ↦ coreNumber G v ≤ K := by
        intro v hv
        have hvP : v ∉ P := (Finset.mem_sdiff.mp hv).2
        have hlt := hinv.hunlabelled_upper v hvP
        have hpJ : 1 ≤ probAt n ε c (maxIters n ε c) := one_le_probAt_maxIters hn hε0 hε1 hc
        have hthr_le : thresholdAt n ε (maxIters n ε c) ≤ lpProduct n ε c := by
          rw [← thresholdAt_mul_probAt (by omega) hε0 (maxIters n ε c)]
          exact le_mul_of_one_le_right (thresholdAt_pos (by omega) hε0 _).le hpJ
        have hcore_le : (coreNumber G v : ℝ) ≤ lpProduct n ε c * (1 + eps1 ε) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hthr_le (sq_nonneg (1 + eps1 ε))
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.le_floor hcore_le⟩
      have hnat_le : ∑ v ∈ Finset.univ \ P, G.degree v ≤ 2 * K * n := by
        calc ∑ v ∈ Finset.univ \ P, G.degree v
            ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ coreNumber G v ≤ K), G.degree v :=
              Finset.sum_le_sum_of_subset hsub_K
          _ ≤ 2 * K * #(Finset.univ.filter fun v : Fin n ↦ coreNumber G v ≤ K) :=
              sum_degree_coreNumber_le G K
          _ ≤ 2 * K * n := by
              refine Nat.mul_le_mul_left _ ?_
              exact (Finset.card_le_univ _).trans (by simp)
      have hreal_le : (∑ v ∈ Finset.univ \ P, (G.degree v : ℝ)) ≤ 2 * (K : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat_le
      have hK_le : (K : ℝ) ≤ lpProduct n ε c * (1 + eps1 ε) ^ 2 := Nat.floor_le (by positivity)
      calc (∑ v ∈ Finset.univ \ P, (G.degree v : ℝ))
          ≤ 2 * (K : ℝ) * (n : ℝ) := hreal_le
        _ ≤ 2 * (lpProduct n ε c * (1 + eps1 ε) ^ 2) * (n : ℝ) := by nlinarith
        _ ≤ 2 * (lpLogConst ε c * Real.log (n : ℝ) * (1 + eps1 ε) ^ 2) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hlp_le (sq_nonneg (1 + eps1 ε))
            nlinarith
        _ = 2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by ring
    -- Combine while-loop work bound + Line 32 work.
    have hJ_le : (maxIters n ε c : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 + eps1 ε) := by
      rw [← logbBase_eq_log_div]
      exact (maxIters_lt_logbBase hn hε0 hε1 hc).le
    have h3Jn : 3 * (maxIters n ε c : ℝ) * (n : ℝ) ≤
        3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) := by
      calc 3 * (maxIters n ε c : ℝ) * (n : ℝ)
          ≤ 3 * (Real.log (n : ℝ) / Real.log (1 + eps1 ε)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le (by norm_num))
              (Nat.cast_nonneg _)
        _ = 3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) := by ring
    have h2n_le : 2 * (n : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have hwk := hinv.hwork_bound
    have hcast : ((workAcc + (n + ∑ v ∈ Finset.univ \ P, A.degQuery v) : ℕ) : ℝ) =
        (workAcc : ℝ) + (n : ℝ) + (∑ v ∈ Finset.univ \ P, (A.degQuery v : ℝ)) := by
      push_cast; ring
    rw [hcast]
    calc (workAcc : ℝ) + (n : ℝ) + (∑ v ∈ Finset.univ \ P, (A.degQuery v : ℝ))
        ≤ 2 * (n : ℝ) + 3 * (maxIters n ε c : ℝ) * (n : ℝ) +
            2 * (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ)) +
            2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by linarith
      _ ≤ 4 * (n : ℝ) * Real.log (n : ℝ) +
            3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) +
            2 * (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ)) +
            2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by linarith
      _ = (4 + 3 / Real.log (1 + eps1 ε) +
            (4 * (1 + eps1 ε) ^ 3 / eps1 ε + 2 * (1 + eps1 ε) ^ 2) * lpLogConst ε c) *
            (n : ℝ) * Real.log (n : ℝ) := by ring

private lemma prob_approxKCoreLoop_not_finalGood {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    ∀ (rem i : ℕ) (hsum : i + rem = maxIters n ε c)
      (P : Finset (Fin n)) (labels : Fin n → ℝ) (lastLbl : Option ℝ) (workAcc : ℕ)
      (recs : List (ℕ × Finset (Fin n) × (ℕ → Finset (Fin n)))),
      KCorePrefixInv G A ε c i P labels lastLbl workAcc recs →
      ((approxKCoreLoop A ε c hn hε0 hε1 hc i rem hsum P labels lastLbl workAcc recs
          ).toOuterMeasure {r | ¬ KCoreFinalGood G ε c r}).toReal ≤
        (rem : ℝ) * (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))
  | 0, i, hsum, P, labels, lastLbl, workAcc, recs, hinv => by
    rw [approxKCoreLoop, PMF.toOuterMeasure_pure_apply]
    have hi : i = maxIters n ε c := by omega
    subst hi
    have hgood := kCoreFinalGood_of_prefixInv hA hn hε0 hε1 hc hinv
    simp [hgood]
  | rem + 1, i, hsum, P, labels, lastLbl, workAcc, recs, hinv => by
    rw [approxKCoreLoop]
    set hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
    set err : ℝ := 2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))
    have herr_nn : 0 ≤ err := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogb : 0 < logbBase n ε := lt_trans zero_lt_one (one_lt_logbBase hn hε0 hε1)
      dsimp only [err]; positivity
    let pre : Set (IterSamples A (thresholdAt n ε i) P (probAt n ε c i)) :=
      {s | SatisfiesPeelingConditions G P
        (thresholdAt n ε i * (1 + eps1 ε))
        (thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε))
        (sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) s)}
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (iterSamplePMF A (thresholdAt n ε i) P (probAt n ε c i) hl)
      (fun samples ↦
        let st := runQueueIter A (thresholdAt n ε i) P (probAt n ε c i) samples
        let newly := st.H \ P
        let P' := st.H
        let labels' : Fin n → ℝ := fun v ↦ if v ∈ newly then thresholdAt n ε i else labels v
        let lastLbl' : Option ℝ := if newly.Nonempty then some (thresholdAt n ε i) else lastLbl
        let seq := sampledPeelSeq A (thresholdAt n ε i) P (probAt n ε c i) samples
        approxKCoreLoop A ε c hn hε0 hε1 hc (i + 1) rem (by omega)
          P' labels' lastLbl' (workAcc + st.work) ((i, P, seq) :: recs))
      pre {r | ¬ KCoreFinalGood G ε c r} (mul_nonneg (Nat.cast_nonneg rem) herr_nn)
      (fun samples _ hpre ↦
        prob_approxKCoreLoop_not_finalGood hA hn hε0 hε1 hc rem (i + 1) (by omega) _ _ _ _ _
          (kCorePrefixInv_step hA hn hε0 hε1 hc hinv samples hpre))
    have hstep_err :
        ((iterSamplePMF A (thresholdAt n ε i) P (probAt n ε c i) hl).toOuterMeasure preᶜ).toReal ≤
          err := by
      have hp_nn : 0 ≤ probAt n ε c i := (probAt_pos hn hε0 hε1 hc i).le
      have h1 := prob_not_satisfiesPeelingConditions_le (P := P) hA hl hp_nn
        (eps1_pos hε0) (eps1_le_one hε1)
      rw [thresholdAt_mul_probAt (by omega) hε0 i, exp_lpProduct_eq hn hε0 hε1] at h1
      exact h1
    calc (((iterSamplePMF A (thresholdAt n ε i) P (probAt n ε c i) hl).bind _).toOuterMeasure
            {r | ¬ KCoreFinalGood G ε c r}).toReal
        ≤ ((iterSamplePMF A (thresholdAt n ε i) P (probAt n ε c i) hl).toOuterMeasure
            preᶜ).toReal + (rem : ℝ) * err := hbind
      _ ≤ err + (rem : ℝ) * err := add_le_add hstep_err le_rfl
      _ = ((rem + 1 : ℕ) : ℝ) * err := by push_cast; ring

/-- Explicit constant `C(ε, c)` for the `O(n log n)` and `O(min{m, n log n})` `$k$`-core
decomposition bounds (Section 8 and Theorem 1 `t:main`). -/
noncomputable def kCoreRuntimeConst (ε c : ℝ) : ℝ :=
  max 2 (alg1RuntimeConst ε c)

/-- Positivity of `kCoreRuntimeConst`. -/
theorem kCoreRuntimeConst_pos (ε c : ℝ) : 0 < kCoreRuntimeConst ε c :=
  lt_of_lt_of_le (by norm_num) (le_max_left 2 _)

/-- **Section 8 full `$k$`-core decomposition correctness and `O(n log n)` runtime
(`main.tex:588-615`)**: with probability at least `1 - 2 / n^c`, `approxKCorePMF` outputs
`(1 + ε)`-approximate core numbers for all vertices in `≤ alg1RuntimeConst ε c * n * log n`
total work. -/
theorem approxKCorePMF_correct_and_nlogn {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxKCorePMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | (∀ v : Fin n,
              (coreNumber G v : ℝ) / (1 + ε) ≤ r.labels v ∧
              r.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
            (r.totalWork : ℝ) ≤ alg1RuntimeConst ε c * (n : ℝ) * Real.log (n : ℝ)}).toReal := by
  have hbad := prob_approxKCoreLoop_not_finalGood hA hn hε0 hε1 hc (maxIters n ε c) 0
    (Nat.zero_add _) ∅ (fun _ ↦ 0) none n [] (kCorePrefixInv_init A hn hε0)
  have hunion : (maxIters n ε c : ℝ) *
      (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))) ≤ 2 / (n : ℝ) ^ c := by
    have hu := union_bound_iters_mul_n_le hn hε0 hε1 hc
    calc (maxIters n ε c : ℝ) * (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))
        = 2 * ((maxIters n ε c : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))) := by
          ring
      _ ≤ 2 * (1 / (n : ℝ) ^ c) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = 2 / (n : ℝ) ^ c := by ring
  have hbad_le : ((approxKCorePMF A ε c hn hε0 hε1 hc).toOuterMeasure
      {r | ¬ KCoreFinalGood G ε c r}).toReal ≤ 2 / (n : ℝ) ^ c := hbad.trans hunion
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (approxKCorePMF A ε c hn hε0 hε1 hc) {r | KCoreFinalGood G ε c r}
  have hset_compl : ({r : KCoreRun n | KCoreFinalGood G ε c r})ᶜ =
      {r | ¬ KCoreFinalGood G ε c r} := rfl
  rw [hset_compl] at hadd
  have hfg : 1 - 2 / (n : ℝ) ^ c ≤
      ((approxKCorePMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | KCoreFinalGood G ε c r}).toReal := by linarith
  refine hfg.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr ↦ ?_))
  exact ⟨hr.happrox, by rw [alg1RuntimeConst_eq]; exact hr.hwork⟩

end Section8Algorithm

section MainTheorem

/-- Output of the hybrid `$k$`-core decomposition algorithm of Theorem 1 (`t:main`). -/
structure KCoreOutput (n : ℕ) where
  /-- Approximate core number label for every vertex `v : Fin n`. -/
  labels : Fin n → ℝ
  /-- Total work in the incident-list model. -/
  totalWork : ℕ

/-- **Hybrid `O(min{m, n log n})` `$k$`-core decomposition algorithm (Theorem 1 `t:main`,
`main.tex:132-135`)**: queries all `n` vertex degrees to compute `2 * m = ∑ v, deg(v)`. When
`m ≤ n * log n`, executes exact linear-time peeling (`n + 2 * m` work); otherwise executes
`approxKCorePMF` (`O(n log n)` work). -/
noncomputable def kCoreDecompMinPMF {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) : PMF (KCoreOutput n) := by
  classical
  let twiceM : ℕ := ∑ v : Fin n, A.degQuery v
  exact if ((twiceM / 2 : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) then
    PMF.pure
      { labels := fun v ↦ (incidenceCoreNumber A v : ℝ)
        totalWork := n + twiceM }
  else
    (approxKCorePMF A ε c hn hε0 hε1 hc).map fun r ↦
      { labels := r.labels, totalWork := r.totalWork }

/-- **Theorem 1 (`t:main`, `main.tex:132-135`)**: in the incident-list model, for any graph `G`
on `n ≥ 2` vertices and `m = #G.edgeFinset` edges, `ε ∈ (0, 1]`, and `c ≥ 0`, with probability at
least `1 - 2 / n^c`, `kCoreDecompMinPMF` outputs `(1 + ε)`-approximate core numbers for all
vertices in total work `≤ kCoreRuntimeConst ε c * (n + min m (n * log n))`. -/
theorem theorem_main_kcore_decomposition {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((kCoreDecompMinPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {out | (∀ v : Fin n,
              (coreNumber G v : ℝ) / (1 + ε) ≤ out.labels v ∧
              out.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
            (out.totalWork : ℝ) ≤ kCoreRuntimeConst ε c *
              ((n : ℝ) + min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)))}).toReal := by
  have h1e : 0 < 1 + ε := by linarith
  have hC2 : 2 ≤ kCoreRuntimeConst ε c := le_max_left 2 _
  have hCalg : alg1RuntimeConst ε c ≤ kCoreRuntimeConst ε c := le_max_right 2 _
  have htwice : ∑ v : Fin n, A.degQuery v = 2 * #G.edgeFinset := hA.sum_degQuery_eq_twice_edges
  have hhalf : (∑ v : Fin n, A.degQuery v) / 2 = #G.edgeFinset := by
    rw [htwice]; omega
  unfold kCoreDecompMinPMF
  dsimp only
  rw [hhalf]
  split_ifs with hsparse
  · rw [PMF.toOuterMeasure_pure_apply]
    have hgood : (∀ v : Fin n,
          (coreNumber G v : ℝ) / (1 + ε) ≤ (incidenceCoreNumber A v : ℝ) ∧
          (incidenceCoreNumber A v : ℝ) ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
        ((n + ∑ v : Fin n, A.degQuery v : ℕ) : ℝ) ≤ kCoreRuntimeConst ε c *
          ((n : ℝ) + min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ))) := by
      refine ⟨fun v ↦ ?_, ?_⟩
      · rw [incidenceCoreNumber_eq hA v]
        constructor
        · rw [div_le_iff₀ h1e]
          nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]
        · nlinarith [Nat.cast_nonneg (α := ℝ) (coreNumber G v)]
      · rw [htwice, min_eq_left hsparse]
        push_cast
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hm_nn : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
        nlinarith
    let out0 : KCoreOutput n :=
      { labels := fun v ↦ (incidenceCoreNumber A v : ℝ)
        totalWork := n + ∑ v : Fin n, A.degQuery v }
    let E : Set (KCoreOutput n) :=
      {out | (∀ v : Fin n,
          (coreNumber G v : ℝ) / (1 + ε) ≤ out.labels v ∧
          out.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
        (out.totalWork : ℝ) ≤ kCoreRuntimeConst ε c *
          ((n : ℝ) + min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)))}
    have hmem : out0 ∈ E := hgood
    change (E.indicator (1 : KCoreOutput n → ENNReal) out0).toReal ≥ 1 - 2 / (n : ℝ) ^ c
    rw [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
    have hpos : (0 : ℝ) ≤ 2 / (n : ℝ) ^ c := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    linarith
  · push Not at hsparse
    have hmap : ((approxKCorePMF A ε c hn hε0 hε1 hc).map
        (fun r ↦ ({ labels := r.labels, totalWork := r.totalWork } : KCoreOutput n))).toOuterMeasure
        {out | (∀ v : Fin n,
              (coreNumber G v : ℝ) / (1 + ε) ≤ out.labels v ∧
              out.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
            (out.totalWork : ℝ) ≤ kCoreRuntimeConst ε c *
              ((n : ℝ) + min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)))} =
        (approxKCorePMF A ε c hn hε0 hε1 hc).toOuterMeasure
          {r | (∀ v : Fin n,
                (coreNumber G v : ℝ) / (1 + ε) ≤ r.labels v ∧
                r.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
              (r.totalWork : ℝ) ≤ kCoreRuntimeConst ε c *
                ((n : ℝ) + min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)))} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap]
    refine (approxKCorePMF_correct_and_nlogn hA hn hε0 hε1 hc).trans ?_
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
    intro r ⟨happrox, hwork⟩
    refine ⟨happrox, ?_⟩
    rw [min_eq_right hsparse.le]
    have hlogn_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have := half_le_log_of_two_le hn
      positivity
    have hC_nn : 0 ≤ kCoreRuntimeConst ε c := (kCoreRuntimeConst_pos ε c).le
    have h1 : (r.totalWork : ℝ) ≤ kCoreRuntimeConst ε c * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hCalg hlogn_nn
      linarith
    have h2 : kCoreRuntimeConst ε c * ((n : ℝ) * Real.log (n : ℝ)) ≤
        kCoreRuntimeConst ε c * ((n : ℝ) + (n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hC_nn
    exact h1.trans h2

/-- **Theorem 1 (`t:main`, `main.tex:132-135`) on graphs with `n ≤ m`**: when the number of edges
satisfies `n ≤ #G.edgeFinset`, the running time simplifies directly to
`O(min{m, n log n})`. -/
theorem theorem_main_kcore_decomposition_of_le_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hm : n ≤ #G.edgeFinset) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((kCoreDecompMinPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {out | (∀ v : Fin n,
              (coreNumber G v : ℝ) / (1 + ε) ≤ out.labels v ∧
              out.labels v ≤ (1 + ε) * (coreNumber G v : ℝ)) ∧
            (out.totalWork : ℝ) ≤ (3 * kCoreRuntimeConst ε c) *
              min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ))}).toReal := by
  refine (theorem_main_kcore_decomposition hA hn hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro out ⟨happrox, hwork⟩
  refine ⟨happrox, hwork.trans ?_⟩
  have hC_nn : 0 ≤ kCoreRuntimeConst ε c := (kCoreRuntimeConst_pos ε c).le
  have hn_le_m : (n : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm
  have hn_le_log : (n : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
    have := half_le_log_of_two_le hn
    nlinarith
  have hn_le_min : (n : ℝ) ≤ 2 * min (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)) := by
    rcases le_total (#G.edgeFinset : ℝ) ((n : ℝ) * Real.log (n : ℝ)) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; exact hn_le_log
  nlinarith

/-- **Joint non-vacuity witness**: instantiates the main degeneracy and `$k$`-core decomposition
theorems (`approxDegeneracyPMF_correct_and_nlogn`, `approxDegeneracyPMF_samplingWork_totalsamples`,
and `theorem_main_kcore_decomposition_of_le_edges`) on the concrete non-degenerate complete graph
`K_4` (`n = 4`, `m = 6`, `δ = 3`) with `ε = 1` and `c = 1`, yielding positive success probability
at least `1 / 2`. -/
theorem main_theorems_nonvacuous_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let A := IncidenceListGraph.ofSimpleGraph G
    A.Represents G ∧ G.degeneracy = 3 ∧ #G.edgeFinset = 6 ∧
    (1 / 2 : ℝ) ≤
      ((approxDegeneracyPMF A 1 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
        ).toOuterMeasure
        {r | ((G.degeneracy : ℝ) / 2 ≤ r.estimate ∧ r.estimate ≤ 2 * (G.degeneracy : ℝ)) ∧
            (r.totalWork : ℝ) ≤ alg1RuntimeConst 1 1 * 4 * Real.log 4}).toReal ∧
    (1 / 2 : ℝ) ≤
      ((kCoreDecompMinPMF A 1 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
        ).toOuterMeasure
        {out | (∀ v : Fin 4,
              (coreNumber G v : ℝ) / 2 ≤ out.labels v ∧
              out.labels v ≤ 2 * (coreNumber G v : ℝ)) ∧
            (out.totalWork : ℝ) ≤ (3 * kCoreRuntimeConst 1 1) *
              min (#G.edgeFinset : ℝ) (4 * Real.log 4)}).toReal := by
  intro G A
  have hA : A.Represents G := IncidenceListGraph.represents_ofSimpleGraph G
  have hdeg : G.degeneracy = 3 := by
    rw [degeneracy_eq_sup_coreNumber]
    have hall : ∀ v : Fin 4, coreNumber G v = 3 := fun v ↦ by
      refine le_antisymm ?_ ?_
      · have hd : ∀ x : Fin 4, G.degree x = 3 := by decide
        exact (coreNumber_le_degree G v).trans (hd v).le
      · refine le_coreNumber_of_forall_inducedDeg (S := Finset.univ) ?_ (Finset.mem_univ v)
        intro w _
        have hd : ∀ x : Fin 4, inducedDeg G Finset.univ x = 3 := by
          simp_rw [inducedDeg_eq_card_filter]; decide
        exact (hd w).ge
    refine le_antisymm (Finset.sup_le fun v _ ↦ (hall v).le) ?_
    exact (hall 0).ge.trans (Finset.le_sup (f := coreNumber G) (Finset.mem_univ 0))
  have hedges : #G.edgeFinset = 6 := by decide
  have hprob_eq : (1 : ℝ) - 2 / (4 : ℝ) ^ (1 : ℝ) = 1 / 2 := by norm_num
  have h1 := approxDegeneracyPMF_correct_and_nlogn hA (ε := 1) (c := 1)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
  have h2 := theorem_main_kcore_decomposition_of_le_edges hA (ε := 1) (c := 1)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by omega)
  norm_num at h1 h2
  exact ⟨hA, hdeg, hedges, h1, h2⟩

end MainTheorem

end Papers.arxiv_2211_04627
