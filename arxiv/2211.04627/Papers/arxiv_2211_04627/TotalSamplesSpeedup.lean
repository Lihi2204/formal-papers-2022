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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma `lem:totalsamples`, Disjoint-Cliques Speedup (`main.tex:416`), and Line 32 Counterexample

This module formalizes Section 5.2 ("Comparing Running Time to the Algorithm from [colton2]",
`main.tex:393-416`):
- **Lemma `lem:totalsamples` (`main.tex:398-414`)**:
  - `approxDegeneracyPMF_samplingWork_totalsamples`: unconditionally for every graph with
    `1 ≤ G.degeneracy`, Algorithm 1's initial queries and while-loop sampling/queue work satisfy
    `samplingWork ≤ totalSamplesConst ε c * (n + (D_s / δ) * log n)` with probability at least
    `1 - 2 / n^c`.
  - `approxDegeneracyPMF_totalWork_totalsamples`: whenever `lpProduct n ε c * (1 + ε₁)^2 ≤ δ`
    (so Line 31 returns on the good event without falling through to Line 32), Algorithm 1's full
    `totalWork` satisfies the same `O(n + (D_s / δ) * log n)` bound.
- **Disjoint-cliques speedup calculation (`main.tex:416`)**:
  `disjointCliquesGraph_degeneracy_and_highDegSum` evaluates `δ = s - 1`, `N_s`, and
  `D_s = s * (s - 1)` (giving `D_s / δ = s`) on one `K_s` plus `q` disjoint copies of `K_r`.
- **Formalization Note counterexample (`lem_totalsamples_fallback_counterexample`)**:
  proves that without the sampling-phase restriction or the condition ensuring Line 31 returns,
  when `δ < lpProduct / (1 + (3/2) * ε₁)` triggers Line 32 fallback peeling, Algorithm 1's full
  `totalWork` can exceed `C * (n + (D_s / δ) * log n)` for every constant `C > 0` with probability
  at least `1 - 2 / n^c`.

## Main definitions

- `Papers.arxiv_2211_04627.highDegVerts`, `Papers.arxiv_2211_04627.highDegSum`:
  `N_s = {v | deg(v) > δ / (1 + ε₁)^2}` and `D_s = ∑ v ∈ N_s, deg(v)`.
- `Papers.arxiv_2211_04627.totalSamplesConst`: explicit constant for Lemma `lem:totalsamples`.
- `Papers.arxiv_2211_04627.disjointCliquesGraph`: union of one `K_s` and `q` copies of `K_r`.

## Main results

- `Papers.arxiv_2211_04627.approxDegeneracyPMF_samplingWork_totalsamples`: unconditional
  sampling-phase bound of Lemma `lem:totalsamples`.
- `Papers.arxiv_2211_04627.approxDegeneracyPMF_totalWork_totalsamples`: full total-work bound
  when Line 31 returns.
- `Papers.arxiv_2211_04627.disjointCliquesGraph_degeneracy_and_highDegSum`: `main.tex:416`.
- `Papers.arxiv_2211_04627.lem_totalsamples_fallback_counterexample`: counterexample when
  Line 32 fallback executes.
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph Cslib.Probability.PMF

section LemmaTotalSamples

/-- High-degree vertex set `N_s = {v | deg(v) > δ / (1 + ε₁)^2}` from Lemma `lem:totalsamples`
(`main.tex:400`). -/
noncomputable def highDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < (G.degree v : ℝ)

/-- Total degree `D_s = ∑ v ∈ N_s, deg(v)` from Lemma `lem:totalsamples` (`main.tex:400`). -/
noncomputable def highDegSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  ∑ v ∈ highDegVerts G ε, G.degree v

/-- Membership characterization for `highDegVerts`. -/
theorem mem_highDegVerts_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {ε : ℝ}
    {v : Fin n} :
    v ∈ highDegVerts G ε ↔ (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < (G.degree v : ℝ) := by
  classical
  simp [highDegVerts]

/-- Explicit constant `C_s(ε, c)` for Lemma `lem:totalsamples` (`main.tex:398-414`). -/
noncomputable def totalSamplesConst (ε c : ℝ) : ℝ :=
  max 1 (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
    3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε))

/-- Deterministic sampling-phase bound of Lemma `lem:totalsamples` (`main.tex:398-414`):
for every graph with `1 ≤ G.degeneracy`, on any valid good run, the initial degree queries plus
all while-loop sampling and queue-peeling work satisfy
`samplingWork ≤ totalSamplesConst ε c * (n + (D_s / δ) * log n)`. -/
theorem approxDegeneracy_samplingWork_totalsamples {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hδ : 1 ≤ G.degeneracy)
    {r : DegeneracyRun n} (hval : r.Valid A ε c) (hgood : r.Good G ε) :
    (r.samplingWork : ℝ) ≤ totalSamplesConst ε c *
      ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have h1pos : 0 < 1 + eps1 ε := by linarith
  have hlog1_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  have hδ_pos : (0 : ℝ) < (G.degeneracy : ℝ) := by exact_mod_cast hδ
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (half_le_log_of_two_le hn)
  have hlp_le : lpProduct n ε c ≤ lpLogConst ε c * Real.log (n : ℝ) :=
    lpProduct_le_mul_log hn hε0 hε1
  have hC1 : 1 ≤ totalSamplesConst ε c := le_max_left _ _
  have hC2 : 2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
      3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε) ≤ totalSamplesConst ε c := le_max_right _ _
  have hbound : ∀ (m : ℕ), m ≤ maxIters n ε c →
      (0 < m → (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < thresholdAt n ε (m - 1)) →
      (∑ k ∈ Finset.range m,
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) ≤
        (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
          3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε)) *
          ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by
    intro m hm hlt_last
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hlp_nn : 0 ≤ lpLogConst ε c := (lpLogConst_pos hε0 hc).le
      positivity
    | succ m' =>
      have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
      have hlast : (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < thresholdAt n ε m' := by
        simpa only [Nat.add_sub_cancel] using hlt_last hm_pos
      have hthr_ge : ∀ k ∈ Finset.range (m' + 1),
          thresholdAt n ε m' ≤ thresholdAt n ε k := fun k hk ↦
        thresholdAt_anti hε0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hsub_Ns : ∀ k ∈ Finset.range (m' + 1),
          activeVerts A (thresholdAt n ε k) ∅ ⊆ highDegVerts G ε := fun k hk v hv ↦ by
        rw [mem_highDegVerts_iff, ← hA.degQuery_eq_degree v]
        exact lt_of_lt_of_le (lt_of_lt_of_le hlast (hthr_ge k hk)) (mem_activeVerts_iff.mp hv).1
      have hcard_active : ∀ k ∈ Finset.range (m' + 1),
          (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) ≤
            (1 + eps1 ε) ^ 2 * (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) := fun k hk ↦ by
        have hsum_ge : ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
            ((G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2) ≤
            ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ (mem_highDegVerts_iff.mp (hsub_Ns k hk hv)).le
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        have hsum_le : ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅, (G.degree v : ℝ) ≤
            (highDegSum G ε : ℝ) := by
          rw [highDegSum, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_Ns k hk)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
        have hcomb := hsum_ge.trans hsum_le
        rw [le_div_iff₀ hδ_pos]
        have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (1 + eps1 ε))
        have heq : (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) *
            ((G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2) * (1 + eps1 ε) ^ 2 =
            (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) * (G.degeneracy : ℝ) := by
          field_simp
        linarith
      have hper : ∀ k ∈ Finset.range (m' + 1),
          ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ) ≤
            2 * probAt n ε c k * (highDegSum G ε : ℝ) +
              3 * ((1 + eps1 ε) ^ 2 * (highDegSum G ε : ℝ) / (G.degeneracy : ℝ)) := by
        intro k hk
        rw [iterSampleTotal_eq]
        push_cast
        have hp_nn : 0 ≤ probAt n ε c k := (probAt_pos hn hε0 hε1 hc k).le
        have hsc : ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
            (sampleCount A (thresholdAt n ε k) ∅ (probAt n ε c k) v : ℝ) ≤
            probAt n ε c k * (highDegSum G ε : ℝ) +
              (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) := by
          calc ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
                (sampleCount A (thresholdAt n ε k) ∅ (probAt n ε c k) v : ℝ)
              ≤ ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
                  (probAt n ε c k * (G.degree v : ℝ) + 1) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                rw [sampleCount_of_mem_activeVerts hv, hA.degQuery_eq_degree v]
                exact (Nat.ceil_lt_add_one (mul_nonneg hp_nn (Nat.cast_nonneg _))).le
            _ = probAt n ε c k *
                  (∑ v ∈ activeVerts A (thresholdAt n ε k) ∅, (G.degree v : ℝ)) +
                  (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                  mul_one]
            _ ≤ probAt n ε c k * (highDegSum G ε : ℝ) +
                  (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) := by
                refine add_le_add (mul_le_mul_of_nonneg_left ?_ hp_nn) le_rfl
                rw [highDegSum, Nat.cast_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_Ns k hk)
                  (fun _ _ _ ↦ Nat.cast_nonneg _)
        have hcA := hcard_active k hk
        linarith
      have hprob_sum := sum_probAt_range_le hn hε0 hε1 hc (m' + 1) hm_pos
      simp only [Nat.add_sub_cancel] at hprob_sum
      have hthr_pos : 0 < thresholdAt n ε m' := thresholdAt_pos (by omega) hε0 m'
      have hinv_thr : 1 / thresholdAt n ε m' ≤ (1 + eps1 ε) ^ 2 / (G.degeneracy : ℝ) := by
        rw [div_le_div_iff₀ hthr_pos hδ_pos]
        have := (div_lt_iff₀ (sq_pos_of_pos h1pos)).mp hlast
        linarith
      have hprob_le : ∑ k ∈ Finset.range (m' + 1), probAt n ε c k ≤
          (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * Real.log (n : ℝ) / (G.degeneracy : ℝ) := by
        have hlp_nn : 0 ≤ lpProduct n ε c := by
          rw [← thresholdAt_mul_probAt (by omega) hε0 0]
          exact mul_nonneg (thresholdAt_pos (by omega) hε0 0).le (probAt_pos hn hε0 hε1 hc 0).le
        calc ∑ k ∈ Finset.range (m' + 1), probAt n ε c k
            ≤ lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε m') := hprob_sum
          _ = (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) * (1 / thresholdAt n ε m') := by
              field_simp
          _ ≤ (lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
                ((1 + eps1 ε) ^ 2 / (G.degeneracy : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_thr (by positivity)
          _ ≤ ((lpLogConst ε c * Real.log (n : ℝ)) * (1 + eps1 ε) / eps1 ε) *
                ((1 + eps1 ε) ^ 2 / (G.degeneracy : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlp_le h1pos.le) he1.le
          _ = (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * Real.log (n : ℝ) /
                (G.degeneracy : ℝ) := by ring
      have hm_le : ((m' + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 + eps1 ε) := by
        rw [← logbBase_eq_log_div]
        exact (Nat.cast_le.mpr hm).trans (maxIters_lt_logbBase hn hε0 hε1 hc).le
      have hcast_eq : (∑ k ∈ Finset.range (m' + 1),
          ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range (m' + 1),
            (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) := by
        push_cast; rfl
      rw [← hcast_eq]
      calc ∑ k ∈ Finset.range (m' + 1),
            ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.range (m' + 1),
              (2 * probAt n ε c k * (highDegSum G ε : ℝ) +
                3 * ((1 + eps1 ε) ^ 2 * (highDegSum G ε : ℝ) / (G.degeneracy : ℝ))) :=
            Finset.sum_le_sum hper
        _ = 2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) * (highDegSum G ε : ℝ) +
              ((m' + 1 : ℕ) : ℝ) *
                (3 * ((1 + eps1 ε) ^ 2 * (highDegSum G ε : ℝ) / (G.degeneracy : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 2 * ((1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * Real.log (n : ℝ) /
                (G.degeneracy : ℝ)) * (highDegSum G ε : ℝ) +
              (Real.log (n : ℝ) / Real.log (1 + eps1 ε)) *
                (3 * ((1 + eps1 ε) ^ 2 * (highDegSum G ε : ℝ) / (G.degeneracy : ℝ))) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprob_le (by norm_num))
                (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right hm_le (by positivity))
        _ = (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
              3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε)) *
              ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by ring
  rcases hval.hcase with ⟨i, hi, hret, hest, _, _, hsamp, _, _⟩ | ⟨_, _, _, _, hsamp, hprev⟩
  · have hlt : (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < thresholdAt n ε i := by
      have h := (approxDegeneracy_lemma_delta hn hε0 hval hgood hret).2.2.1
      rwa [hest] at h
    have hb := hbound (i + 1) (by omega) (fun _ ↦ by simpa only [Nat.add_sub_cancel] using hlt)
    have hsamp' : (r.samplingWork : ℝ) ≤ (n : ℝ) +
        (∑ k ∈ Finset.range (i + 1),
          (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) := by
      exact_mod_cast hsamp
    have hDnn : 0 ≤ (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ) := by positivity
    calc (r.samplingWork : ℝ)
        ≤ (n : ℝ) + (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
            3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε)) *
            ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by linarith
      _ ≤ totalSamplesConst ε c * (n : ℝ) +
            totalSamplesConst ε c *
              ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hC2 hDnn)
          nlinarith
      _ = totalSamplesConst ε c *
            ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by ring
  · have hlt : 0 < maxIters n ε c →
        (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < thresholdAt n ε (maxIters n ε c - 1) := by
      intro hJ
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨v₀, hv₀⟩ := exists_coreNumber_eq_degeneracy G
      obtain ⟨seq_k, hmem_k, hseq_k⟩ := hprev (maxIters n ε c - 1) (by omega)
      have hlt_v := hconditions_final_L (hgood.of_mem hmem_k) v₀
        (by rw [hseq_k]; exact Finset.notMem_empty v₀)
      rw [hv₀] at hlt_v
      rw [div_lt_iff₀ (sq_pos_of_pos h1pos)]
      have hthr_nn : 0 ≤ thresholdAt n ε (maxIters n ε c - 1) :=
        (thresholdAt_pos (by omega) hε0 _).le
      nlinarith
    have hb := hbound (maxIters n ε c) le_rfl hlt
    have hsamp' : (r.samplingWork : ℝ) ≤ (n : ℝ) +
        (∑ k ∈ Finset.range (maxIters n ε c),
          (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) := by
      exact_mod_cast hsamp
    have hDnn : 0 ≤ (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ) := by positivity
    calc (r.samplingWork : ℝ)
        ≤ (n : ℝ) + (2 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c +
            3 * (1 + eps1 ε) ^ 2 / Real.log (1 + eps1 ε)) *
            ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by linarith
      _ ≤ totalSamplesConst ε c * (n : ℝ) +
            totalSamplesConst ε c *
              ((highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hC2 hDnn)
          nlinarith
      _ = totalSamplesConst ε c *
            ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) := by ring

/-- **Lemma `lem:totalsamples` (`main.tex:398-414`), sampling phase**: unconditionally for all
graphs with `1 ≤ G.degeneracy`, with probability at least `1 - 2 / n^c`, Algorithm 1's initial
queries and while-loop sampling/queue work are at most
`totalSamplesConst ε c * (n + (D_s / δ) * log n)`. -/
theorem approxDegeneracyPMF_samplingWork_totalsamples {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hδ : 1 ≤ G.degeneracy) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | (r.samplingWork : ℝ) ≤ totalSamplesConst ε c *
          ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ))}).toReal := by
  refine (prob_approxDegeneracyPMF_good hA hn hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro r ⟨hval, hgood⟩
  exact approxDegeneracy_samplingWork_totalsamples hA hn hε0 hε1 hc hδ hval hgood

/-- **Lemma `lem:totalsamples` (`main.tex:398-414`), full total work when Line 31 returns**:
whenever `lpProduct n ε c * (1 + ε₁)^2 ≤ G.degeneracy` (ensuring Line 31 returns on the good event
without triggering Line 32 exact peeling), with probability at least `1 - 2 / n^c`, Algorithm 1's
full `totalWork` satisfies `totalWork ≤ totalSamplesConst ε c * (n + (D_s / δ) * log n)`. -/
theorem approxDegeneracyPMF_totalWork_totalsamples {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    (hδ_large : lpProduct n ε c * (1 + eps1 ε) ^ 2 ≤ (G.degeneracy : ℝ)) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | (r.totalWork : ℝ) ≤ totalSamplesConst ε c *
          ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ))}).toReal := by
  have hδ : 1 ≤ G.degeneracy := by
    have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
    have hlp_ge := eighteen_mul_log_le_lpProduct hn hε0 hε1 hc
    have hsq : (1 : ℝ) ≤ (1 + eps1 ε) ^ 2 := by nlinarith [eps1_pos hε0]
    have h1 : (1 : ℝ) ≤ (G.degeneracy : ℝ) := by nlinarith
    exact_mod_cast h1
  refine (prob_approxDegeneracyPMF_good hA hn hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro r ⟨hval, hgood⟩
  have htot_eq : r.totalWork = r.samplingWork := by
    rcases hval.hcase with ⟨_, _, _, _, _, htot, _⟩ | ⟨hnone, _⟩
    · exact htot
    · exfalso
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨v₀, hv₀⟩ := exists_coreNumber_eq_degeneracy G
      have hlt := coreNumber_lt_of_returnedIter_none hn hε0 hε1 hc hval hgood hnone v₀
      rw [hv₀] at hlt
      linarith
  change (r.totalWork : ℝ) ≤ _
  rw [htot_eq]
  exact approxDegeneracy_samplingWork_totalsamples hA hn hε0 hε1 hc hδ hval hgood

end LemmaTotalSamples

section DisjointCliquesAndCounterexample

/-- Block index for `disjointCliquesGraph s r q`: block `0` has `s` vertices and blocks
`1, ..., q` each have `r` vertices. -/
def cliqueBlock (s r : ℕ) (v : ℕ) : ℕ :=
  if v < s then 0 else 1 + (v - s) / r

/-- **Disjoint-cliques graph family (`main.tex:416`)**: one clique `K_s` and `q` disjoint cliques
`K_r` on `s + q * r` vertices. -/
def disjointCliquesGraph (s r q : ℕ) : SimpleGraph (Fin (s + q * r)) where
  Adj u v := u ≠ v ∧ cliqueBlock s r u.val = cliqueBlock s r v.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `disjointCliquesGraph`. -/
instance instDecidableRelDisjointCliques (s r q : ℕ) :
    DecidableRel (disjointCliquesGraph s r q).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ cliqueBlock s r u.val = cliqueBlock s r v.val))

private lemma card_cliqueBlock_zero (s r q : ℕ) :
    #(Finset.univ.filter fun v : Fin (s + q * r) ↦ cliqueBlock s r v.val = 0) = s := by
  have hiff : ∀ v : Fin (s + q * r), cliqueBlock s r v.val = 0 ↔ v.val < s := fun v ↦ by
    unfold cliqueBlock
    split_ifs with h <;> simp [h]
  have hcard : #(Finset.univ.filter fun v : Fin (s + q * r) ↦ cliqueBlock s r v.val = 0) =
      #(Finset.univ : Finset (Fin s)) :=
    Finset.card_bij
      (fun v hv ↦ (⟨v.val, (hiff v).mp (Finset.mem_filter.mp hv).2⟩ : Fin s))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun x _ ↦ ⟨⟨x.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr x.isLt⟩, rfl⟩)
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

private lemma card_cliqueBlock_succ (s r q : ℕ) (hr : 0 < r) (j : ℕ) (hj : j < q) :
    #(Finset.univ.filter fun v : Fin (s + q * r) ↦ cliqueBlock s r v.val = j + 1) = r := by
  have hiff : ∀ v : Fin (s + q * r),
      cliqueBlock s r v.val = j + 1 ↔ s + j * r ≤ v.val ∧ v.val < s + (j + 1) * r := fun v ↦ by
    unfold cliqueBlock
    split_ifs with h
    · constructor
      · intro h0; cases h0
      · intro ⟨hle, _⟩
        have : s ≤ s + j * r := Nat.le_add_right s (j * r)
        omega
    · constructor
      · intro heq
        have hdiv : (v.val - s) / r = j := by omega
        have h1 : j * r ≤ v.val - s := by
          rw [← hdiv, mul_comm]; exact Nat.mul_div_le (v.val - s) r
        have h2 : v.val - s < (j + 1) * r := by
          have hlt := Nat.lt_div_mul_add hr (a := v.val - s)
          rw [hdiv] at hlt
          rw [add_mul, one_mul]
          omega
        omega
      · intro ⟨h1, h2⟩
        have hlo : j ≤ (v.val - s) / r :=
          (Nat.le_div_iff_mul_le hr).mpr (by omega)
        have hhi : (v.val - s) / r < j + 1 := by
          refine (Nat.div_lt_iff_lt_mul hr).mpr ?_
          rw [add_mul, one_mul] at h2 ⊢
          omega
        omega
  have hcard : #(Finset.univ.filter fun v : Fin (s + q * r) ↦ cliqueBlock s r v.val = j + 1) =
      #(Finset.univ : Finset (Fin r)) :=
    Finset.card_bij
      (fun v hv ↦ (⟨v.val - (s + j * r), by
        have h := (hiff v).mp (Finset.mem_filter.mp hv).2
        rw [add_mul, one_mul] at h
        omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u hu v hv heq ↦ by
        have hu' := (hiff u).mp (Finset.mem_filter.mp hu).2
        have hv' := (hiff v).mp (Finset.mem_filter.mp hv).2
        have hval : u.val - (s + j * r) = v.val - (s + j * r) := by
          simpa using congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun x _ ↦ by
        have hbound : s + j * r + x.val < s + q * r := by
          have hmul : (j + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
          rw [add_mul, one_mul] at hmul
          omega
        refine ⟨⟨s + j * r + x.val, hbound⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩,
          Fin.ext (by dsimp only; omega)⟩
        dsimp only
        rw [add_mul, one_mul]
        omega)
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

private lemma degree_disjointCliquesGraph (s r q : ℕ) (hr : 0 < r) (v : Fin (s + q * r)) :
    (disjointCliquesGraph s r q).degree v = if v.val < s then s - 1 else r - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let B : Finset (Fin (s + q * r)) :=
    Finset.univ.filter fun u ↦ cliqueBlock s r u.val = cliqueBlock s r v.val
  have hneigh : (disjointCliquesGraph s r q).neighborFinset v = B.erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (v ≠ u ∧ cliqueBlock s r v.val = cliqueBlock s r u.val) ↔
      (u ≠ v ∧ cliqueBlock s r u.val = cliqueBlock s r v.val)
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [hneigh, Finset.card_erase_of_mem hvB]
  by_cases hvs : v.val < s
  · have hblk : cliqueBlock s r v.val = 0 := by simp [cliqueBlock, hvs]
    have hcard : #B = s := by simpa only [B, hblk] using card_cliqueBlock_zero s r q
    simp [hvs, hcard]
  · have hj_lt : (v.val - s) / r < q := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    have hblk : cliqueBlock s r v.val = (v.val - s) / r + 1 := by
      simp [cliqueBlock, hvs, add_comm]
    have hcard : #B = r := by
      simpa only [B, hblk] using card_cliqueBlock_succ s r q hr ((v.val - s) / r) hj_lt
    simp [hvs, hcard]

private lemma coreNumber_disjointCliquesGraph (s r q : ℕ) (hr : 0 < r) (v : Fin (s + q * r)) :
    coreNumber (disjointCliquesGraph s r q) v = if v.val < s then s - 1 else r - 1 := by
  refine le_antisymm ?_ ?_
  · exact (coreNumber_le_degree _ v).trans (le_of_eq (degree_disjointCliquesGraph s r q hr v))
  · let B : Finset (Fin (s + q * r)) :=
      Finset.univ.filter fun u ↦ cliqueBlock s r u.val = cliqueBlock s r v.val
    have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hdeg_in_B : ∀ u ∈ B,
        inducedDeg (disjointCliquesGraph s r q) B u = (disjointCliquesGraph s r q).degree u := by
      intro u hu
      have hub : cliqueBlock s r u.val = cliqueBlock s r v.val := (Finset.mem_filter.mp hu).2
      rw [inducedDeg_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_univ, true_and]
      change (cliqueBlock s r w.val = cliqueBlock s r v.val ∧
          u ≠ w ∧ cliqueBlock s r u.val = cliqueBlock s r w.val) ↔
        (u ≠ w ∧ cliqueBlock s r u.val = cliqueBlock s r w.val)
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hne, hblk⟩ ↦ ⟨hblk.symm.trans hub, hne, hblk⟩⟩
    refine le_coreNumber_of_forall_inducedDeg (S := B) ?_ hvB
    intro u hu
    rw [hdeg_in_B u hu, degree_disjointCliquesGraph s r q hr u]
    have hub : cliqueBlock s r u.val = cliqueBlock s r v.val := (Finset.mem_filter.mp hu).2
    by_cases hvs : v.val < s
    · have hus : u.val < s := by
        by_contra hnot
        have h0 : cliqueBlock s r u.val = 0 := hub.trans (by simp [cliqueBlock, hvs])
        have h1 : cliqueBlock s r u.val = 1 + (u.val - s) / r := by simp [cliqueBlock, hnot]
        rw [h0] at h1
        exact Nat.zero_ne_add_one ((u.val - s) / r) (by rw [add_comm]; exact h1)
      simp [hvs, hus]
    · have hus : ¬ u.val < s := by
        intro hu_lt
        have hu0 : cliqueBlock s r u.val = 0 := by simp [cliqueBlock, hu_lt]
        have hv1 : cliqueBlock s r v.val = 1 + (v.val - s) / r := by simp [cliqueBlock, hvs]
        rw [hu0, hv1] at hub
        exact Nat.zero_ne_add_one ((v.val - s) / r) (by rw [add_comm]; exact hub)
      simp [hvs, hus]

/-- **Disjoint-cliques calculation (`main.tex:416`)**: for `G = disjointCliquesGraph s r q` with
`1 ≤ r ≤ s` and `(r - 1) ≤ (s - 1) / (1 + ε₁)^2`, the degeneracy is `s - 1`, `N_s` consists of
the `s` vertices of the large clique, and `D_s = s * (s - 1)` (so `D_s / δ = s`). -/
theorem disjointCliquesGraph_degeneracy_and_highDegSum {s r q : ℕ} {ε : ℝ}
    (hs : 2 ≤ s) (hr : 1 ≤ r) (hrs : r ≤ s) (hε0 : 0 < ε)
    (hsep : ((r - 1 : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) / (1 + eps1 ε) ^ 2) :
    (disjointCliquesGraph s r q).degeneracy = s - 1 ∧
      highDegSum (disjointCliquesGraph s r q) ε = s * (s - 1) ∧
      ∑ v : Fin (s + q * r), (disjointCliquesGraph s r q).degree v =
        s * (s - 1) + q * r * (r - 1) := by
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hdeg_val : (disjointCliquesGraph s r q).degeneracy = s - 1 := by
    rw [degeneracy_eq_sup_coreNumber]
    refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) ?_
    · rw [coreNumber_disjointCliquesGraph s r q hr v]
      split_ifs <;> omega
    · let v₀ : Fin (s + q * r) := ⟨0, by omega⟩
      have h0 : coreNumber (disjointCliquesGraph s r q) v₀ = s - 1 := by
        rw [coreNumber_disjointCliquesGraph s r q hr v₀]
        simp [v₀, (by omega : 0 < s)]
      exact h0 ▸ Finset.le_sup (f := coreNumber (disjointCliquesGraph s r q)) (Finset.mem_univ v₀)
  have hNs : highDegVerts (disjointCliquesGraph s r q) ε =
      Finset.univ.filter fun v : Fin (s + q * r) ↦ v.val < s := by
    ext v
    rw [mem_highDegVerts_iff, Finset.mem_filter, hdeg_val,
      degree_disjointCliquesGraph s r q hr v]
    simp only [Finset.mem_univ, true_and]
    by_cases hvs : v.val < s
    · simp only [hvs, ↓reduceIte, iff_true]
      have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
        have : 1 ≤ s - 1 := by omega
        exact_mod_cast this
      have hsq_gt : (1 : ℝ) < (1 + eps1 ε) ^ 2 := by nlinarith
      exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    · simp only [hvs, ↓reduceIte, iff_false, not_lt]
      exact hsep
  have hcard_big : #(Finset.univ.filter fun v : Fin (s + q * r) ↦ v.val < s) = s := by
    have heq : (Finset.univ.filter fun v : Fin (s + q * r) ↦ v.val < s) =
        Finset.univ.filter fun v : Fin (s + q * r) ↦ cliqueBlock s r v.val = 0 := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, cliqueBlock]
      split_ifs with h <;> simp [h]
    rw [heq]
    exact card_cliqueBlock_zero s r q
  have hDs : highDegSum (disjointCliquesGraph s r q) ε = s * (s - 1) := by
    rw [highDegSum, hNs]
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ v.val < s),
        (disjointCliquesGraph s r q).degree v =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ v.val < s), (s - 1) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvs : v.val < s := (Finset.mem_filter.mp hv).2
      rw [degree_disjointCliquesGraph s r q hr v]
      simp only [hvs, ↓reduceIte]
    rw [hcongr, Finset.sum_const, hcard_big, smul_eq_mul]
  have hsum_deg : ∑ v : Fin (s + q * r), (disjointCliquesGraph s r q).degree v =
      s * (s - 1) + q * r * (r - 1) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun v : Fin (s + q * r) ↦ v.val < s)
      (f := fun v ↦ (disjointCliquesGraph s r q).degree v)
    rw [← hsplit]
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ v.val < s),
        (disjointCliquesGraph s r q).degree v = s * (s - 1) := by
      rw [← hNs]; exact hDs
    have hcard_small : #(Finset.univ.filter fun v : Fin (s + q * r) ↦ ¬ v.val < s) = q * r := by
      have hadd : #(Finset.univ.filter fun v : Fin (s + q * r) ↦ v.val < s) +
          #(Finset.univ.filter fun v : Fin (s + q * r) ↦ ¬ v.val < s) =
          #(Finset.univ : Finset (Fin (s + q * r))) := by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (s + q * r))))
            (p := fun v ↦ v.val < s) (f := fun _ ↦ (1 : ℕ))
      rw [hcard_big, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ ¬ v.val < s),
        (disjointCliquesGraph s r q).degree v = q * r * (r - 1) := by
      have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ ¬ v.val < s),
          (disjointCliquesGraph s r q).degree v =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin (s + q * r) ↦ ¬ v.val < s), (r - 1) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvs : ¬ v.val < s := (Finset.mem_filter.mp hv).2
        rw [degree_disjointCliquesGraph s r q hr v]
        simp only [hvs, ↓reduceIte]
      rw [hcongr, Finset.sum_const, hcard_small, smul_eq_mul]
    rw [h1, h2]
  exact ⟨hdeg_val, hDs, hsum_deg⟩

private theorem fallback_counterexample_of_params {ε c C : ℝ} {r q : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hC : 0 < C)
    (hr8 : 8 ≤ r) (hrC : 4 * C + 1 ≤ (r : ℝ) - 1)
    (hq_ge : Real.exp (2 * (r : ℝ)) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 2 * Real.exp (2 * (r : ℝ))) :
    let n := 2 * r + q * r
    ∃ (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (A : IncidenceListGraph n),
      A.Represents G ∧ 1 ≤ G.degeneracy ∧
      1 - 2 / (n : ℝ) ^ c ≤
        ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
          {tr | C * ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) <
            (tr.totalWork : ℝ)}).toReal := by
  intro n
  have hexp_ge : (1 + (r : ℝ)) ^ 2 ≤ Real.exp (2 * (r : ℝ)) := by
    have h1 : 1 + (r : ℝ) ≤ Real.exp (r : ℝ) := by linarith [Real.add_one_le_exp (r : ℝ)]
    have h2 : (1 + (r : ℝ)) ^ 2 ≤ (Real.exp (r : ℝ)) ^ 2 := by
      have : (0 : ℝ) ≤ 1 + (r : ℝ) := by positivity
      nlinarith
    have h3 : (Real.exp (r : ℝ)) ^ 2 = Real.exp (2 * (r : ℝ)) := by
      rw [sq, ← Real.exp_add, two_mul]
    linarith
  have hr_real : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
  have hn_eq : (n : ℝ) = 2 * (r : ℝ) + (q : ℝ) * (r : ℝ) := by
    dsimp only [n]; push_cast; ring
  have hn_ge_qr : (q : ℝ) * (r : ℝ) ≤ (n : ℝ) := by linarith
  have hn_ge_q : (q : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn2 : 2 ≤ n := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  let G := disjointCliquesGraph (2 * r) r q
  let A := IncidenceListGraph.ofSimpleGraph G
  have hA : A.Represents G := IncidenceListGraph.represents_ofSimpleGraph G
  have hsep : ((r - 1 : ℕ) : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) / (1 + eps1 ε) ^ 2 := by
    have he1_le : eps1 ε ≤ 1 / 3 := eps1_le_third hε1
    have h1pos : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
    rw [le_div_iff₀ (sq_pos_of_pos h1pos)]
    have hsq : (1 + eps1 ε) ^ 2 ≤ 2 := by nlinarith
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hs1 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hr1, hs1]
    nlinarith
  obtain ⟨hdegG, hDsG, hsumG⟩ :=
    disjointCliquesGraph_degeneracy_and_highDegSum (s := 2 * r) (r := r) (q := q)
      (by omega) (by omega) (by omega) hε0 hsep
  have hδ1 : 1 ≤ G.degeneracy := by rw [hdegG]; omega
  refine ⟨hn2, G, inferInstance, A, hA, hδ1, ?_⟩
  refine (prob_approxDegeneracyPMF_good hA hn2 hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro tr ⟨hval, hgood⟩
  have hlogn_ge : 2 * (r : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (2 * (r : ℝ)) ≤ (n : ℝ) := hq_ge.trans hn_ge_q
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogn_le : Real.log (n : ℝ) ≤ 4 * (r : ℝ) := by
    have h4r_le_exp : 4 * (r : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by nlinarith
    have hn_le : (n : ℝ) ≤ Real.exp (4 * (r : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by nlinarith
      have h2 : (n : ℝ) ≤ 4 * (r : ℝ) * Real.exp (2 * (r : ℝ)) := by nlinarith
      have h3 : 4 * (r : ℝ) * Real.exp (2 * (r : ℝ)) ≤
          Real.exp (2 * (r : ℝ)) * Real.exp (2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right h4r_le_exp (Real.exp_pos _).le
      have h4 : Real.exp (2 * (r : ℝ)) * Real.exp (2 * (r : ℝ)) = Real.exp (4 * (r : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)) hn_le
    rwa [Real.log_exp] at h2
  have hnone : tr.returnedIter = none := by
    cases hret : tr.returnedIter with
    | none => rfl
    | some i =>
      exfalso
      rcases hval.hcase with ⟨i', hi', hret', hest, _⟩ | ⟨hno, _⟩
      · have hii : i' = i := Option.some.inj (hret'.symm.trans hret)
        cases hii
        have hhi := (approxDegeneracy_lemma_delta hn2 hε0 hval hgood hret).2.2.2
        rw [hest] at hhi
        have hp_lt : probAt n ε c i < 1 := (lt_maxIters_iff hn2 hε0 hε1 hc).mp hi'
        have hlp_lt_l : lpProduct n ε c < thresholdAt n ε i := by
          rw [← thresholdAt_mul_probAt (by omega) hε0 i]
          exact mul_lt_of_lt_one_right (thresholdAt_pos (by omega) hε0 i) hp_lt
        have hlp_ge : 18 * Real.log (n : ℝ) ≤ lpProduct n ε c :=
          eighteen_mul_log_le_lpProduct hn2 hε0 hε1 hc
        have hdeg_le : (G.degeneracy : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) ≤ 3 * (r : ℝ) := by
          rw [hdegG]
          have hs1 : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith
          have h32 : 1 + (3 / 2 : ℝ) * eps1 ε ≤ 3 / 2 := by linarith [eps1_le_third hε1]
          nlinarith
        linarith
      · rw [hret] at hno; cases hno
  have hwork_ge : (∑ v : Fin n, (G.degree v : ℝ)) ≤ (tr.totalWork : ℝ) := by
    rcases hval.hcase with ⟨_, _, hsome, _⟩ | ⟨_, _, _, htot, _⟩
    · rw [hnone] at hsome; cases hsome
    · have hsum_eq : ∑ v : Fin n, A.degQuery v = ∑ v : Fin n, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ hA.degQuery_eq_degree v
      rw [hsum_eq] at htot
      have hnat : ∑ v : Fin n, G.degree v ≤ tr.totalWork := by omega
      exact_mod_cast hnat
  have hDs_div : (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) = 2 * (r : ℝ) := by
    rw [hDsG, hdegG]
    have hs1_pos : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * r - 1 := by omega
      exact_mod_cast this
    push_cast
    rw [mul_div_cancel_right₀ _ hs1_pos.ne']
  have hrhs_le : (n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ) ≤
      2 * (n : ℝ) := by
    rw [hDs_div]
    have h8r2 : 8 * (r : ℝ) ^ 2 ≤ (n : ℝ) := by nlinarith
    nlinarith
  have hlhs_ge : (n : ℝ) / 2 * ((r : ℝ) - 1) ≤ (tr.totalWork : ℝ) := by
    have hdeg_ge : (q : ℝ) * (r : ℝ) * ((r : ℝ) - 1) ≤ (∑ v : Fin n, (G.degree v : ℝ)) := by
      have hcast : (∑ v : Fin n, (G.degree v : ℝ)) =
          (2 * r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) + (q : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsumG
      have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hs_nn : (0 : ℝ) ≤ (2 * r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) := by positivity
      rw [hcast, hr_sub]
      linarith
    have hqr_ge : (n : ℝ) / 2 ≤ (q : ℝ) * (r : ℝ) := by
      have h2 : 2 * (r : ℝ) ≤ (q : ℝ) * (r : ℝ) := by nlinarith
      linarith
    have hmul : (n : ℝ) / 2 * ((r : ℝ) - 1) ≤ (q : ℝ) * (r : ℝ) * ((r : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hqr_ge (by linarith)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  change C * ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) <
    (tr.totalWork : ℝ)
  nlinarith

/-- **Formalization Note counterexample for Lemma `lem:totalsamples` (`main.tex:398-414`)**:
without restricting to the sampling phase or assuming Line 31 returns before `p ≥ 1`, Line 32 exact
peeling executes on the entire graph when `δ < lpProduct / (1 + (3/2) * ε₁)`. For every
`ε ∈ (0, 1]`, `c ≥ 0`, and constant `C > 0`, there exists a graph `G` on `n ≥ 2` vertices with
`1 ≤ G.degeneracy` and canonical incidence-list representation `A` such that with probability at
least `1 - 2 / n^c`, Algorithm 1's full `totalWork` strictly exceeds
`C * (n + (D_s / δ) * log n)`. -/
theorem lem_totalsamples_fallback_counterexample {ε c C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) (hC : 0 < C) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (A : IncidenceListGraph n),
      A.Represents G ∧ 1 ≤ G.degeneracy ∧
      1 - 2 / (n : ℝ) ^ c ≤
        ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
          {r | C * ((n : ℝ) + (highDegSum G ε : ℝ) / (G.degeneracy : ℝ) * Real.log (n : ℝ)) <
            (r.totalWork : ℝ)}).toReal := by
  let r : ℕ := max 8 (Nat.ceil (4 * C) + 2)
  let q : ℕ := Nat.ceil (Real.exp (2 * (r : ℝ)))
  have hr8 : 8 ≤ r := le_max_left _ _
  have hrC : 4 * C + 1 ≤ (r : ℝ) - 1 := by
    have h1 : Nat.ceil (4 * C) + 2 ≤ r := le_max_right _ _
    have h2 : 4 * C ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil (4 * C)
    have h3 : ((Nat.ceil (4 * C) + 2 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr h1
    push_cast at h3
    linarith
  have hq_ge : Real.exp (2 * (r : ℝ)) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le : (q : ℝ) ≤ 2 * Real.exp (2 * (r : ℝ)) := by
    have hlt : (q : ℝ) ≤ Real.exp (2 * (r : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos (2 * (r : ℝ))).le).le
    have hexp1 : (1 : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
      have hr0 : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
      linarith [Real.add_one_le_exp (2 * (r : ℝ))]
    linarith
  obtain ⟨hn, G, hdec, A, hA, hδ, hprob⟩ :=
    fallback_counterexample_of_params hε0 hε1 hc hC hr8 hrC hq_ge hq_le
  exact ⟨2 * r + q * r, hn, G, hdec, A, hA, hδ, hprob⟩

end DisjointCliquesAndCounterexample

end Papers.arxiv_2211_04627
