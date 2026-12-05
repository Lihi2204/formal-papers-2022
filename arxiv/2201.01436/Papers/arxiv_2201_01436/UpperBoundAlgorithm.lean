module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01436.CorePeelingComputable
public import Papers.arxiv_2201_01436.CorePeelingCorrect
public import Papers.arxiv_2201_01436.SublinearLowerBound

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonadaptive Metric $1$-Median Upper Bounds (Theorems 6 and 7) and Non-Optimality Corollary

Complete `sorry`-free formalization under standard Lean axioms (zero megatheorems) of Theorem 6
(, Chang 2017), Theorem 7, and the final
non-optimality corollary of Subsection 3.1 (`median_lower_bound_few_queries.tex:1716-1734`) in
Ching-Lueh Chang, *Deterministic metric $1$-median selection with very few queries*
(`arXiv:2201.01436`).

## Main definitions

* `Papers.arxiv_2201_01436.expanderMedianAlg`: uniform computable deterministic nonadaptive
  `MetricQueryAlg` witnessing Theorem 6 for any $\varepsilon > 0$.
* `Papers.arxiv_2201_01436.subsampledMedianAlg`: uniform computable deterministic nonadaptive
  `MetricQueryAlg` witnessing Theorem 7 for any computable $f : \mathbb{N}^+ \to \mathbb{N}^+$.

## Main results

* `Papers.arxiv_2201_01436.square_query_algorithm`: Theorem 6.
* `Papers.arxiv_2201_01436.sublinear_query_upper_bound`: Theorem 7.
* `Papers.arxiv_2201_01436.no_sublinear_query_asymptotically_best_approx`: no deterministic
  $o(n)$-query algorithm achieves an asymptotically best approximation ratio.
* `Papers.arxiv_2201_01436.sublinear_query_upper_bound_witness`: concrete non-vacuity witness for
  Theorem 7 instantiated at $f = \mathrm{id}$ on $\mathbb{N}^+$.
-/

public section

namespace Papers.arxiv_2201_01436

open Finset
open Cslib.Algorithms.Lean (TimeM)

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 := by nlinarith
  norm_num at hmul
  linarith

/-- Convert a raw index `idx : ℕ` into `Fin n` (with fallback `⟨0, n.pos⟩`). -/
def toFinOrZero (n : ℕ+) (idx : ℕ) : Fin n :=
  if h : idx < (n : ℕ) then ⟨idx, h⟩ else ⟨0, n.pos⟩

/-- Nonadaptive step-counted metric `1`-median decision tree on `Fin n` parameterized by walk
length `t : ℕ` and small-input cutoff `cut : ℕ` (`cut ≥ 16`). -/
noncomputable def expanderMedianTree (t cut : ℕ) (n : ℕ+) :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) :=
  if (n : ℕ) < cut then
    OracleAlg.ofNonadaptiveTimed (allPairsList n) fun ws ↦
      toFinOrZero n <$> exactMedianTimed n ws
  else
    let m := Nat.sqrt (n : ℕ)
    if hm : 1 ≤ m then
      let _ : NeZero m := ⟨by omega⟩
      let hsq : m * m ≤ (n : ℕ) := Nat.sqrt_le (n : ℕ)
      let emb : Fin (m * m) → Fin n := fun u ↦ ⟨u.val, u.isLt.trans_le hsq⟩
      let sub : OracleAlg (Fin (m * m) × Fin (m * m)) ℝ (Fin (m * m)) :=
        OracleAlg.ofNonadaptiveTimed (expanderQueryList m t) fun ws ↦
          (fun idx ↦ if h : idx < m * m then ⟨idx, h⟩ else ⟨0, Nat.mul_pos hm hm⟩) <$>
            expanderSelectTimed m t (0 : ℝ) ws
      sub.mapDomain (Prod.map emb emb) emb
    else
      .pure ⟨0, n.pos⟩

/-- Uniform computable deterministic nonadaptive `MetricQueryAlg` for Theorem 6. -/
noncomputable def expanderMedianAlg (ε : ℝ) : MetricQueryAlg where
  tree := expanderMedianTree (expanderPower ε) (expanderCutoff ε)
  computableStepper := by
    open _root_.Computable in
    set t := expanderPower ε
    set cut := expanderCutoff ε
    let D := 16 ^ t
    have hn : _root_.Computable fun p : ℕ+ × List ℚ ↦ (p.1 : ℕ) := computable_pnat_val.comp fst
    have hh : _root_.Computable fun p : ℕ+ × List ℚ ↦ p.2 := snd
    have hhlen := Primrec.list_length.to_comp.comp hh
    have hnbr := (Primrec.fst.comp (primrec_shearPowRotNat t)).to_comp
    have hsmall : _root_.Computable fun p : ℕ+ × List ℚ ↦
        let n := (p.1 : ℕ)
        let idx := p.2.length
        bif decide (idx < n * n) then Sum.inr (idx / n, idx % n)
        else
          let out := (exactMedianTimed n (p.2.take (n * n))).ret
          Sum.inl (bif decide (out < n) then out else 0) := by
      have hnn := Primrec.nat_mul.to_comp.comp hn hn
      have hq : _root_.Computable fun p : ℕ+ × List ℚ ↦
          (Sum.inr (p.2.length / (p.1 : ℕ), p.2.length % (p.1 : ℕ)) : ℕ ⊕ (ℕ × ℕ)) :=
        Primrec.sumInr.to_comp.comp
          ((Primrec.nat_div.to_comp.comp hhlen hn).pair (Primrec.nat_mod.to_comp.comp hhlen hn))
      have hout := computable_exactMedianTimed_rat.comp
        (hn.pair (primrec_list_take.to_comp.comp hnn hh))
      have ha : _root_.Computable fun p : ℕ+ × List ℚ ↦
          (Sum.inl (bif decide ((exactMedianTimed (p.1 : ℕ)
            (p.2.take ((p.1 : ℕ) * (p.1 : ℕ)))).ret < (p.1 : ℕ)) then
            (exactMedianTimed (p.1 : ℕ) (p.2.take ((p.1 : ℕ) * (p.1 : ℕ)))).ret else 0) :
            ℕ ⊕ (ℕ × ℕ)) :=
        Primrec.sumInl.to_comp.comp
          (cond (Primrec.nat_lt.decide.to_comp.comp hout hn) hout (const (0 : ℕ)))
      exact cond (Primrec.nat_lt.decide.to_comp.comp hhlen hnn) hq ha
    have hlarge : _root_.Computable fun p : ℕ+ × List ℚ ↦
        let m := Nat.sqrt (p.1 : ℕ)
        let M := m * m * D
        let idx := p.2.length
        bif decide (idx < M) then
          let u := idx / D
          let j := idx % D
          Sum.inr (u, shearPowNeighborNat m t u j)
        else
          let out := (expanderSelectTimed m t 0 (p.2.take M)).ret
          Sum.inl (bif decide (out < m * m) then out else 0) := by
      have hm := Primrec.nat_sqrt.to_comp.comp hn
      have hN := Primrec.nat_mul.to_comp.comp hm hm
      have hM := Primrec.nat_mul.to_comp.comp hN (const D)
      have hu := Primrec.nat_div.to_comp.comp hhlen (const D)
      have hj := Primrec.nat_mod.to_comp.comp hhlen (const D)
      have hq : _root_.Computable fun p : ℕ+ × List ℚ ↦
          (Sum.inr (p.2.length / D,
            shearPowNeighborNat (Nat.sqrt (p.1 : ℕ)) t (p.2.length / D) (p.2.length % D)) :
            ℕ ⊕ (ℕ × ℕ)) :=
        Primrec.sumInr.to_comp.comp (hu.pair (hnbr.comp (hm.pair (hu.pair hj))))
      have hout := (computable_expanderSelectTimed_rat t).comp
        (hm.pair (primrec_list_take.to_comp.comp hM hh))
      have ha : _root_.Computable fun p : ℕ+ × List ℚ ↦
          (Sum.inl (bif decide ((expanderSelectTimed (Nat.sqrt (p.1 : ℕ)) t 0
            (p.2.take (Nat.sqrt (p.1 : ℕ) * Nat.sqrt (p.1 : ℕ) * D))).ret <
            Nat.sqrt (p.1 : ℕ) * Nat.sqrt (p.1 : ℕ)) then
            (expanderSelectTimed (Nat.sqrt (p.1 : ℕ)) t 0
              (p.2.take (Nat.sqrt (p.1 : ℕ) * Nat.sqrt (p.1 : ℕ) * D))).ret else 0) :
            ℕ ⊕ (ℕ × ℕ)) :=
        Primrec.sumInl.to_comp.comp
          (cond (Primrec.nat_lt.decide.to_comp.comp hout hN) hout (const (0 : ℕ)))
      exact cond (Primrec.nat_lt.decide.to_comp.comp hhlen hM) hq ha
    refine (cond (Primrec.nat_lt.decide.to_comp.comp hn (const cut)) hsmall hlarge).of_eq
      fun ⟨n, hist⟩ ↦ ?_
    rw [ratHistoryStepper_apply]
    dsimp only [expanderMedianTree]
    by_cases hlt : (n : ℕ) < cut
    · simp only [hlt, decide_true, Bool.cond_true, ↓reduceIte,
        OracleAlg.stepAtRatHistory_ofNonadaptiveTimed, length_allPairsList]
      by_cases hq : hist.length < (n : ℕ) * n
      · have hg := getElem_allPairsList (n := n) (idx := hist.length) (by simpa using hq)
        simp [hq, hg]
      · simp only [hq, decide_false, Bool.cond_false, ↓reduceDIte, TimeM.ret_map,
          ret_exactMedianTimed_ratCast, toFinOrZero]
        by_cases ho : (exactMedianTimed n (hist.take (n * n))).ret < n <;> simp [ho]
    · have h16 : 16 ≤ (n : ℕ) := (sixteen_le_expanderCutoff ε).trans (not_lt.mp hlt)
      have hm1 : 1 ≤ Nat.sqrt (n : ℕ) := Nat.le_sqrt.mpr (by omega)
      let _ : NeZero (Nat.sqrt (n : ℕ)) := ⟨by omega⟩
      simp only [hlt, decide_false, Bool.cond_false, ↓reduceIte, hm1, ↓reduceDIte,
        OracleAlg.stepAtRatHistory_embedFin (Nat.sqrt_le (n : ℕ)),
        OracleAlg.stepAtRatHistory_ofNonadaptiveTimed, length_expanderQueryList]
      by_cases hq : hist.length < Nat.sqrt (n : ℕ) * Nat.sqrt (n : ℕ) * 16 ^ t
      · have hg := getElem_expanderQueryList (m := Nat.sqrt (n : ℕ)) (t := t) (idx := hist.length)
          (by simpa using hq)
        have hqD : hist.length < Nat.sqrt (n : ℕ) * Nat.sqrt (n : ℕ) * D := hq
        simp only [hqD, decide_true, Bool.cond_true, ↓reduceDIte, hg,
          val_neighbor_finShearExpander, D]
      · have hqD : ¬hist.length < Nat.sqrt (n : ℕ) * Nat.sqrt (n : ℕ) * D := hq
        simp only [hqD, decide_false, Bool.cond_false, ↓reduceDIte, TimeM.ret_map,
          ret_expanderSelectTimed_ratCast, D]
        by_cases ho : (expanderSelectTimed (Nat.sqrt (n : ℕ)) t 0
            (hist.take (Nat.sqrt (n : ℕ) * Nat.sqrt (n : ℕ) * 16 ^ t))).ret <
            Nat.sqrt (n : ℕ) * Nat.sqrt (n : ℕ) <;>
          simp [ho]

private lemma nat_clog2_le_log (x : ℕ) (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hc_pos : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by decide) hgt
    have hgt_pow : 2 ^ (Nat.clog 2 x - 1) < x :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hr : (2 : ℝ) ^ (Nat.clog 2 x - 1) ≤ (x : ℝ) := by exact_mod_cast hgt_pow.le
    have hlog := Real.log_le_log (by positivity) hr
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [le_iff_lt_or_eq]; left
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
      nlinarith [Real.exp_pos (1 / 2)]
    have hc_sub : ((Nat.clog 2 x - 1 : ℕ) : ℝ) = (Nat.clog 2 x : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hc_sub] at hlog
    nlinarith

/-- **Theorem 6** (, `median_lower_bound_few_queries.tex:755-764`,
Chang 2017): there exist absolute positive constants `C_q, c_q, C_t, C_a > 0` such that for every
`ε > 0`, `expanderMedianAlg ε` is a deterministic, uniformly computable, nonadaptive algorithm for
metric $1$-median using at most `exp(C_q + c_q / ε) * n` distance queries, at most
`C_t * exp(C_q + c_q / ε) * n * log n` `Cslib.Algorithms.Lean.TimeM`-accounted execution steps
(for all `n ≥ 2`, hence `O(exp(O(1 / ε)) * n * log n)` time), and achieving approximation ratio
`O(ε * log n)` (`max 1 (C_a * ε * log n)` on all `n ≥ 1`, and `C_a * ε * log n` for all
`n ≥ expanderCutoff ε`). -/
theorem square_query_algorithm :
    ∃ (C_q c_q C_t C_a : ℝ),
      0 < C_q ∧ 0 < c_q ∧ 0 < C_t ∧ 0 < C_a ∧
      ∀ {ε : ℝ}, 0 < ε →
        let A : MetricQueryAlg := expanderMedianAlg ε
        (∀ n : ℕ+, (A.tree n).IsNonadaptive) ∧
        (∀ (n : ℕ+) (ms : MetricSpace (Fin n)),
          ((A.tree n).metricQueries ms : ℝ) ≤ Real.exp (C_q + c_q / ε) * (n : ℝ)) ∧
        (∀ (n : ℕ+), 2 ≤ (n : ℕ) → ∀ ms : MetricSpace (Fin n),
          ((A.tree n).metricSteps ms : ℝ) ≤
            C_t * Real.exp (C_q + c_q / ε) * (n : ℝ) * Real.log (n : ℝ)) ∧
        IsApproxAlgFamily A.tree (fun n : ℕ+ ↦ max 1 (C_a * ε * Real.log (n : ℝ))) ∧
        IsEventuallyApproxAlgFamily A.tree (fun n : ℕ+ ↦ C_a * ε * Real.log (n : ℝ)) ∧
        (∃ h : ℕ+ → ℝ, IsApproxAlgFamily A.tree h ∧
          Asymptotics.IsBigO Filter.atTop h (fun n : ℕ+ ↦ ε * Real.log (n : ℝ))) := by
  refine ⟨230000, 29000, 32, 2640, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨ht1, -, -, -, -, -, hdeg_bd, hcut_bd⟩ := spectralExpansion_finShearExpander_le hε
  set t := expanderPower ε
  set cut := expanderCutoff ε
  set D := 16 ^ t
  set E := Real.exp (230000 + 29000 / ε)
  have hD_pos : 1 ≤ D := Nat.one_le_pow t 16 (by decide)
  have hD_le_E : (D : ℝ) ≤ E := by
    have : (D : ℝ) * 1 ≤ (D : ℝ) * (4 * (t : ℝ) + 8) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
    linarith
  have hnonadapt : ∀ n : ℕ+, ((expanderMedianAlg ε).tree n).IsNonadaptive := by
    intro n
    change (expanderMedianTree t cut n).IsNonadaptive
    dsimp only [expanderMedianTree]
    split_ifs
    · exact OracleAlg.isNonadaptive_ofNonadaptiveTimed _ _
    · exact (OracleAlg.isNonadaptive_ofNonadaptiveTimed _ _).mapDomain _ _
    · rw [OracleAlg.isNonadaptive_iff_queryList_eq]; simp
  have hqueries : ∀ (n : ℕ+) (ms : MetricSpace (Fin n)),
      (((expanderMedianAlg ε).tree n).metricQueries ms : ℝ) ≤ E * (n : ℝ) := by
    intro n ms
    change ((expanderMedianTree t cut n).queries (distOracle (Fin n) ms) : ℝ) ≤ E * (n : ℝ)
    dsimp only [expanderMedianTree]
    split_ifs with hlt hm
    · simp only [OracleAlg.queries_ofNonadaptiveTimed, length_allPairsList, Nat.cast_mul]
      have hn_le : (n : ℝ) ≤ E := (Nat.cast_le.mpr hlt.le).trans hcut_bd
      exact mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg _)
    · let _ : NeZero (Nat.sqrt (n : ℕ)) := ⟨by omega⟩
      simp only [OracleAlg.queries_mapDomain, OracleAlg.queries_ofNonadaptiveTimed,
        length_expanderQueryList]
      have hsq : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.sqrt_le (n : ℕ)
      rw [Nat.cast_mul]
      calc ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) * ((16 ^ t : ℕ) : ℝ)
          ≤ (n : ℝ) * E := mul_le_mul hsq hD_le_E (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = E * (n : ℝ) := mul_comm _ _
    · simp only [OracleAlg.queries_pure, Nat.cast_zero]; positivity
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2)]) |>.le
  have hsteps : ∀ (n : ℕ+), 2 ≤ (n : ℕ) → ∀ ms : MetricSpace (Fin n),
      (((expanderMedianAlg ε).tree n).metricSteps ms : ℝ) ≤
        32 * E * (n : ℝ) * Real.log (n : ℝ) := by
    intro n hn2 ms
    have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog2_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    change ((expanderMedianTree t cut n).steps (distOracle (Fin n) ms) : ℝ) ≤
      32 * E * (n : ℝ) * Real.log (n : ℝ)
    dsimp only [expanderMedianTree]
    split_ifs with hlt hm
    · simp only [OracleAlg.steps_ofNonadaptiveTimed, length_allPairsList, TimeM.time_map,
        time_exactMedianTimed]
      have hst_nat : (n : ℕ) * n + (n + n * (n + 1)) ≤ 4 * (n * n) := by nlinarith [n.pos]
      have hn_le : (n : ℝ) ≤ E := (Nat.cast_le.mpr hlt.le).trans hcut_bd
      calc (((n : ℕ) * n + (n + n * (n + 1)) : ℕ) : ℝ)
          ≤ 4 * (n : ℝ) * (n : ℝ) := by
            calc (((n : ℕ) * n + (n + n * (n + 1)) : ℕ) : ℝ)
                ≤ ((4 * ((n : ℕ) * n) : ℕ) : ℝ) := Nat.cast_le.mpr hst_nat
              _ = 4 * (n : ℝ) * (n : ℝ) := by push_cast; ring
        _ ≤ 4 * E * (n : ℝ) := by
            have : (n : ℝ) * (n : ℝ) ≤ E * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg _)
            linarith
        _ ≤ 32 * E * (n : ℝ) * Real.log (n : ℝ) := by
            have hEn : 0 ≤ E * (n : ℝ) := by positivity
            nlinarith
    · set m := Nat.sqrt (n : ℕ)
      let _ : NeZero m := ⟨by omega⟩
      set N := m * m
      set M := N * D
      have hN_le : N ≤ (n : ℕ) := Nat.sqrt_le (n : ℕ)
      have hN1 : 1 ≤ N := Nat.mul_le_mul hm hm
      simp only [OracleAlg.steps_mapDomain, OracleAlg.steps_ofNonadaptiveTimed,
        length_expanderQueryList, TimeM.time_map]
      set wsL := List.map (distOracle (Fin n) ms ∘ Prod.map
        (fun u : Fin (m * m) ↦ (⟨u.val, u.isLt.trans_le (Nat.sqrt_le n)⟩ : Fin n))
        (fun u : Fin (m * m) ↦ (⟨u.val, u.isLt.trans_le (Nat.sqrt_le n)⟩ : Fin n)))
        (expanderQueryList m t)
      have hsel := time_expanderSelectTimed_le m t hm (0 : ℝ) wsL
        (by rw [List.length_map, length_expanderQueryList])
      have hclog_M : Nat.clog 2 M ≤ Nat.clog 2 N + 4 * t := by
        have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
        have hD_pow : D = 2 ^ (4 * t) := by
          dsimp only [D]
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_mul]
        refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
        rw [Nat.pow_add, ← hD_pow]
        exact Nat.mul_le_mul_right D hN_pow
      have hclog_r : (Nat.clog 2 M : ℝ) + 2 ≤ 2 * Real.log (n : ℝ) + 4 * (t : ℝ) + 3 := by
        have hcN := nat_clog2_le_log N hN1
        have hlogN : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hN_le)
        have hcm : (Nat.clog 2 M : ℝ) ≤ (Nat.clog 2 N : ℝ) + 4 * (t : ℝ) := by
          exact_mod_cast hclog_M
        linarith
      have hfactor : 2 * Real.log (n : ℝ) + 4 * (t : ℝ) + 3 ≤
          2 * (4 * (t : ℝ) + 8) * Real.log (n : ℝ) := by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      have htot_nat :
          M + (expanderSelectTimed m t (0 : ℝ) wsL).time ≤ 8 * M * (Nat.clog 2 M + 2) := by
        dsimp only [M, N, D] at hsel ⊢; nlinarith
      have hM_eq : (M : ℝ) = (N : ℝ) * (D : ℝ) := by simp [M]
      have hN_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN_le
      calc ((M + (expanderSelectTimed m t (0 : ℝ) wsL).time : ℕ) : ℝ)
          ≤ 8 * (M : ℝ) * ((Nat.clog 2 M : ℝ) + 2) := by exact_mod_cast htot_nat
        _ ≤ 8 * ((n : ℝ) * (D : ℝ)) * (2 * (4 * (t : ℝ) + 8) * Real.log (n : ℝ)) := by
            rw [hM_eq]
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hN_r (Nat.cast_nonneg _)) (by norm_num))
              (hclog_r.trans hfactor) (by positivity) (by positivity)
        _ = 16 * ((D : ℝ) * (4 * (t : ℝ) + 8)) * (n : ℝ) * Real.log (n : ℝ) := by ring
        _ ≤ 32 * E * (n : ℝ) * Real.log (n : ℝ) := by
            have hnlog : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
            nlinarith
    · simp only [OracleAlg.steps_pure, Nat.cast_zero]; positivity
  have happrox_cut : ∀ (n : ℕ+), cut ≤ (n : ℕ) → ∀ ms : MetricSpace (Fin n),
      @IsApproxOneMedian (Fin n) ms _ (2640 * ε * Real.log (n : ℝ))
        (((expanderMedianAlg ε).tree n).evalMetric ms) := by
    intro n hncut ms
    let _ : MetricSpace (Fin n) := ms
    have h16 : 16 ≤ (n : ℕ) := (sixteen_le_expanderCutoff ε).trans hncut
    have hexp_le : Real.exp (1 / ε) ≤ (n : ℝ) := by
      have : ⌈Real.exp (1 / ε)⌉₊ + 1 ≤ (n : ℕ) :=
        (ceil_exp_add_one_le_expanderCutoff ε).trans hncut
      have hr : (⌈Real.exp (1 / ε)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈_⌉₊ ≤ (n : ℕ))
      exact (Nat.le_ceil _).trans hr
    have hεlog : 1 ≤ ε * Real.log (n : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, div_le_iff₀ hε] at hlog
      linarith [mul_comm (Real.log (n : ℝ)) ε]
    set m := Nat.sqrt (n : ℕ)
    have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hm1 : 1 ≤ m := by omega
    let _ : NeZero m := ⟨by omega⟩
    have hsq : m * m ≤ (n : ℕ) := Nat.sqrt_le (n : ℕ)
    let emb : Fin (m * m) ↪ Fin n :=
      ⟨fun u ↦ ⟨u.val, u.isLt.trans_le hsq⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let subMs : MetricSpace (Fin (m * m)) := MetricSpace.induced emb emb.injective ms
    obtain ⟨hp, hsub_app⟩ := expanderSelectTimed_isApproxOneMedian hε hm4 subMs
    have hpull : distOracle (Fin n) ms ∘ Prod.map emb emb = distOracle (Fin (m * m)) subMs := rfl
    have heval : ((expanderMedianAlg ε).tree n).evalMetric ms = emb ⟨_, hp⟩ := by
      change (expanderMedianTree t cut n).run (distOracle (Fin n) ms) = emb ⟨_, hp⟩
      have hnlt : ¬(n : ℕ) < cut := not_lt.mpr hncut
      have hm1' : 1 ≤ Nat.sqrt (n : ℕ) := hm1
      simp only [expanderMedianTree, hnlt, ↓reduceIte, hm1', ↓reduceDIte, OracleAlg.run_mapDomain,
        OracleAlg.run_ofNonadaptiveTimed, TimeM.ret_map]
      have hmap : List.map (distOracle (Fin n) ms ∘ Prod.map
          (fun u : Fin (m * m) ↦ (⟨u.val, u.isLt.trans_le hsq⟩ : Fin n))
          (fun u : Fin (m * m) ↦ (⟨u.val, u.isLt.trans_le hsq⟩ : Fin n)))
          (expanderQueryList m t) =
          List.map (distOracle (Fin (m * m)) subMs) (expanderQueryList m (expanderPower ε)) :=
        congrArg (fun f ↦ List.map f (expanderQueryList m t)) hpull
      change emb (if h : _ < m * m then ⟨_, h⟩ else ⟨0, _⟩) = emb _
      split_ifs with hlt_p
      · rfl
      · exact absurd (hmap ▸ hp) hlt_p
    rw [heval]
    have hglob := isApproxOneMedian_of_embedding emb hsub_app
    simp only [Fintype.card_fin] at hglob
    refine hglob.mono ?_
    have hn_le_2m : (n : ℝ) ≤ 2 * ((m * m : ℕ) : ℝ) := by
      have hlt_succ : (n : ℕ) < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n : ℕ)
      have hnat : (n : ℕ) ≤ 2 * (m * m) := by nlinarith
      exact_mod_cast hnat
    set k₀ := ⌊ε * Real.log ((m * m : ℕ) : ℝ)⌋₊ + 1
    have hk₀_le : (k₀ : ℝ) ≤ 2 * ε * Real.log (n : ℝ) := by
      have hlog_le : Real.log ((m * m : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hsq)
      have hnn : 0 ≤ ε * Real.log ((m * m : ℕ) : ℝ) :=
        mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ m * m)))
      have hfl : (⌊ε * Real.log ((m * m : ℕ) : ℝ)⌋₊ : ℝ) ≤ ε * Real.log ((m * m : ℕ) : ℝ) :=
        Nat.floor_le hnn
      have hmul : ε * Real.log ((m * m : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le hε.le
      dsimp only [k₀]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hm_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hm_pos]
    have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
    nlinarith
  have happrox_all : IsApproxAlgFamily (expanderMedianAlg ε).tree
      (fun n : ℕ+ ↦ max 1 (2640 * ε * Real.log (n : ℝ))) := by
    intro n ms
    by_cases hlt : (n : ℕ) < cut
    · let _ : MetricSpace (Fin n) := ms
      obtain ⟨ho, hexact⟩ := exactMedianTimed_isOneMedian n.pos ms
      have heval : ((expanderMedianAlg ε).tree n).evalMetric ms = ⟨_, ho⟩ := by
        change (expanderMedianTree t cut n).run (distOracle (Fin n) ms) = ⟨_, ho⟩
        simp [expanderMedianTree, hlt, toFinOrZero, ho]
      rw [heval]
      exact hexact.isApproxOneMedian_one.mono (le_max_left _ _)
    · exact (happrox_cut n (not_lt.mp hlt) ms).mono (le_max_right _ _)
  have hev : IsEventuallyApproxAlgFamily (expanderMedianAlg ε).tree
      (fun n : ℕ+ ↦ 2640 * ε * Real.log (n : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨⟨max 1 cut, by omega⟩,
      fun n hn ↦ happrox_cut n ((le_max_right 1 cut).trans hn)⟩
  have hbigO : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ+ ↦ max 1 (2640 * ε * Real.log (n : ℝ)))
      (fun n : ℕ+ ↦ ε * Real.log (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 2640 ?_
    refine (Filter.eventually_atTop.mpr ⟨⟨max 1 cut, by omega⟩,
      fun n hn ↦ (le_max_right 1 cut).trans hn⟩).mono fun n hncut ↦ ?_
    have hexp_le : Real.exp (1 / ε) ≤ (n : ℝ) := by
      have : ⌈Real.exp (1 / ε)⌉₊ + 1 ≤ (n : ℕ) :=
        (ceil_exp_add_one_le_expanderCutoff ε).trans hncut
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈_⌉₊ ≤ (n : ℕ)))
    have hεlog : 1 ≤ ε * Real.log (n : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, div_le_iff₀ hε] at hlog
      linarith [mul_comm (Real.log (n : ℝ)) ε]
    have hmax : max 1 (2640 * ε * Real.log (n : ℝ)) = 2640 * ε * Real.log (n : ℝ) :=
      max_eq_right (by linarith)
    rw [hmax, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  exact ⟨hnonadapt, hqueries, hsteps, happrox_all, hev,
    ⟨_, happrox_all, hbigO⟩⟩

/-- Subsample size `s(f, n) = max 1 (n / ⌊√(f n)⌋)` (`1 ≤ s ≤ n`) used in Theorem 7. -/
def subsampleSize (f : ℕ+ → ℕ+) (n : ℕ+) : ℕ+ :=
  ⟨max 1 ((n : ℕ) / Nat.sqrt (f n : ℕ)), by omega⟩

theorem subsampleSize_le (f : ℕ+ → ℕ+) (n : ℕ+) :
    (subsampleSize f n : ℕ) ≤ (n : ℕ) :=
  max_le n.pos (Nat.div_le_self _ _)

/-- Uniform computable deterministic nonadaptive `MetricQueryAlg` for Theorem 7: runs
`expanderMedianAlg 1` on the prefix `S = Fin (subsampleSize f n) ⊆ Fin n`. -/
noncomputable def subsampledMedianAlg (f : ℕ+ → ℕ+) (hf : _root_.Computable f) :
    MetricQueryAlg where
  tree n :=
    let s := subsampleSize f n
    let hs := subsampleSize_le f n
    let emb : Fin s → Fin n := fun i ↦ ⟨i.val, i.isLt.trans_le hs⟩
    ((expanderMedianAlg 1).tree s).mapDomain (Prod.map emb emb) emb
  computableStepper := by
    have hs : _root_.Computable fun n : ℕ+ ↦ subsampleSize f n := by
      have hdiv := Primrec.nat_div.to_comp.comp computable_pnat_val
        (Primrec.nat_sqrt.to_comp.comp (computable_pnat_val.comp hf))
      have hmax := Primrec.nat_max.to_comp.comp (_root_.Computable.const 1) hdiv
      refine (computable_nat_succPNat.comp (Primrec.pred.to_comp.comp hmax)).of_eq fun n ↦ ?_
      apply PNat.eq
      change (max 1 ((n : ℕ) / Nat.sqrt (f n : ℕ)) - 1) + 1 =
        max 1 ((n : ℕ) / Nat.sqrt (f n : ℕ))
      omega
    refine ((expanderMedianAlg 1).computableStepper.comp
      ((hs.comp _root_.Computable.fst).pair _root_.Computable.snd)).of_eq fun ⟨n, hist⟩ ↦ ?_
    exact (OracleAlg.stepAtRatHistory_embedFin (subsampleSize_le f n) _ hist).symm

/-- **Theorem 7** (, `median_lower_bound_few_queries.tex:768-788`): for every
computable function `f : ℕ+ → ℕ+` satisfying `f(n) = ω(1)` (`Tendsto f atTop atTop`), metric
$1$-median admits a deterministic, uniformly computable, nonadaptive algorithm `A : MetricQueryAlg`
with `o(n)` query complexity and `o(f(n) * log n)` approximation ratio. -/
theorem sublinear_query_upper_bound {f : ℕ+ → ℕ+} (hf_comp : _root_.Computable f)
    (hf_inf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ (A : MetricQueryAlg) (h : ℕ+ → ℝ),
      (∀ n : ℕ+, (A.tree n).IsNonadaptive) ∧
      IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      IsApproxAlgFamily A.tree h ∧
      Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ ↦ (f n : ℝ) * Real.log (n : ℝ)) := by
  rcases square_query_algorithm with ⟨C_q, c_q, _, C_a, hCq, hcq, _, hCa, hsp⟩
  rcases hsp (ε := 1) one_pos with ⟨hnon1, hq1, _, happ1, _, _⟩
  let A := subsampledMedianAlg f hf_comp
  set E : ℝ := Real.exp (C_q + c_q / 1)
  let β (n : ℕ+) : ℝ :=
    let s := subsampleSize f n
    if (s : ℕ) = 1 then 1 else max 1 (C_a * 1 * Real.log (s : ℝ))
  let h (n : ℕ+) : ℝ := 5 * β n * (n : ℝ) / ((subsampleSize f n : ℕ) : ℝ)
  have hA_non : ∀ n : ℕ+, (A.tree n).IsNonadaptive :=
    fun n ↦ (hnon1 (subsampleSize f n)).mapDomain _ _
  have hA_qo : IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ)) := by
    let q (n : ℕ+) : ℕ := ⌊E * ((subsampleSize f n : ℕ) : ℝ)⌋₊
    refine ⟨q, fun n ms ↦ ?_, ?_⟩
    · let s := subsampleSize f n
      let hs := subsampleSize_le f n
      let emb : Fin s ↪ Fin n :=
        ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hs⟩, fun _ _ he ↦ Fin.ext (Fin.mk.inj he)⟩
      let subMs : MetricSpace (Fin s) := MetricSpace.induced emb emb.injective ms
      have hle := hq1 s subMs
      have heq_q : (A.tree n).metricQueries ms =
        ((expanderMedianAlg 1).tree s).metricQueries subMs :=
        OracleAlg.queries_mapDomain _ _ _ _
      rw [heq_q]
      exact Nat.le_floor hle
    · rw [Asymptotics.isLittleO_iff]
      intro δ hδ
      obtain ⟨B, hB⟩ := exists_nat_gt (2 * E / δ)
      have hf_big : ∀ᶠ n : ℕ+ in Filter.atTop, (⟨(B + 1) ^ 2, by positivity⟩ : ℕ+) ≤ f n :=
        hf_inf.eventually (Filter.eventually_ge_atTop _)
      have hn_big : ∀ᶠ n : ℕ+ in Filter.atTop, (B + 1) ≤ (n : ℕ) :=
        Filter.eventually_atTop.mpr ⟨⟨B + 1, by omega⟩, fun _ h ↦ h⟩
      refine (hf_big.and hn_big).mono fun n ⟨hfn, hnn⟩ ↦ ?_
      simp only [Real.norm_natCast]
      have hsq_ge : B + 1 ≤ Nat.sqrt (f n : ℕ) :=
        Nat.le_sqrt.mpr (by have : (B + 1) ^ 2 ≤ (f n : ℕ) := hfn; nlinarith)
      have hdiv_le : (((n : ℕ) / Nat.sqrt (f n : ℕ) : ℕ) : ℝ) ≤ (n : ℝ) / (B + 1 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : ((n : ℕ) / Nat.sqrt (f n : ℕ)) * (B + 1) ≤ (n : ℕ) :=
          (Nat.mul_le_mul_left _ hsq_ge).trans (Nat.div_mul_le_self _ _)
        exact_mod_cast hnat
      have h1_le : (1 : ℝ) ≤ (n : ℝ) / (B + 1 : ℝ) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hnn)
      have hs_le : ((subsampleSize f n : ℕ) : ℝ) ≤ (n : ℝ) / (B + 1 : ℝ) := by
        have hcoe : (subsampleSize f n : ℕ) = max 1 ((n : ℕ) / Nat.sqrt (f n : ℕ)) := rfl
        rw [hcoe, Nat.cast_max, Nat.cast_one]
        exact max_le h1_le hdiv_le
      have hq_le : (q n : ℝ) ≤ E * (n : ℝ) / (B + 1 : ℝ) := by
        calc (q n : ℝ) ≤ E * ((subsampleSize f n : ℕ) : ℝ) := Nat.floor_le (by positivity)
          _ ≤ E * ((n : ℝ) / (B + 1 : ℝ)) := mul_le_mul_of_nonneg_left hs_le (Real.exp_pos _).le
          _ = E * (n : ℝ) / (B + 1 : ℝ) := (mul_div_assoc _ _ _).symm
      have hEB : E / (B + 1 : ℝ) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * E < (B : ℝ) * δ := (div_lt_iff₀ hδ).mp hB
        have : 0 < E := Real.exp_pos _
        linarith
      calc (q n : ℝ) ≤ (E / (B + 1 : ℝ)) * (n : ℝ) := by rwa [div_mul_eq_mul_div]
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hEB (Nat.cast_nonneg _)
  have hA_app : IsApproxAlgFamily A.tree h := by
    intro n ms
    let _ : MetricSpace (Fin n) := ms
    let s := subsampleSize f n
    let hs := subsampleSize_le f n
    let emb : Fin s ↪ Fin n :=
      ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hs⟩, fun _ _ he ↦ Fin.ext (Fin.mk.inj he)⟩
    let subMs : MetricSpace (Fin s) := MetricSpace.induced emb emb.injective ms
    have hsub : @IsApproxOneMedian (Fin s) subMs _ (β n)
        (((expanderMedianAlg 1).tree s).evalMetric subMs) := by
      dsimp only [β]
      split_ifs with hs1
      · let _ : MetricSpace (Fin s) := subMs
        have hs1' : (s : ℕ) = 1 := hs1
        refine isApproxOneMedian_iff.mpr ⟨le_rfl, fun q ↦ ?_⟩
        have heq : ((expanderMedianAlg 1).tree s).evalMetric subMs = q :=
          Fin.ext (by omega)
        simp [heq]
      · exact happ1 s subMs
    have heval : (A.tree n).evalMetric ms = emb (((expanderMedianAlg 1).tree s).evalMetric subMs) :=
      OracleAlg.run_mapDomain _ _ _ _
    rw [heval]
    have hglob := isApproxOneMedian_of_embedding emb hsub
    simpa only [Fintype.card_fin, h] using hglob
  have hh_o : Asymptotics.IsLittleO Filter.atTop h
      (fun n : ℕ+ ↦ (f n : ℝ) * Real.log (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    let Cmax : ℝ := 10 * max 1 C_a
    have hCmax : 0 < Cmax := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Cmax / δ)
    have hf_big : ∀ᶠ n : ℕ+ in Filter.atTop,
        (⟨max 16 ((K + 4) ^ 2), by positivity⟩ : ℕ+) ≤ f n :=
      hf_inf.eventually (Filter.eventually_ge_atTop _)
    have hn_big : ∀ᶠ n : ℕ+ in Filter.atTop, 3 ≤ (n : ℕ) :=
      Filter.eventually_atTop.mpr ⟨⟨3, by decide⟩, fun _ h ↦ h⟩
    refine (hf_big.and hn_big).mono fun n ⟨hfn, hn3⟩ ↦ ?_
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : Real.exp 1 ≤ 3 := by linarith [exp_one_lt_three]
      exact he.trans (by exact_mod_cast hn3)
    set s := subsampleSize f n
    set sq := Nat.sqrt (f n : ℕ)
    have hsq_ge : K + 4 ≤ sq := Nat.le_sqrt.mpr (by
      have : (K + 4) ^ 2 ≤ (f n : ℕ) := (le_max_right 16 _).trans hfn
      nlinarith)
    have hsq_r_pos : (0 : ℝ) < (sq : ℝ) := by positivity
    have hsq_sq : (sq : ℝ) ^ 2 ≤ (f n : ℝ) := by exact_mod_cast Nat.sqrt_le' (f n : ℕ)
    have hf_pos : (0 : ℝ) < (f n : ℝ) := by positivity
    have hh_nn : 0 ≤ h n := by
      have hβ1 : 1 ≤ β n := by
        dsimp only [β]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
      dsimp only [h]; positivity
    rw [Real.norm_of_nonneg hh_nn, Real.norm_of_nonneg (by positivity)]
    by_cases hcase : (n : ℕ) < 2 * sq
    · have hs1 : (s : ℕ) = 1 := by
        have hdiv : (n : ℕ) / sq ≤ 1 := by
          have : (n : ℕ) / sq < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          omega
        change max 1 ((n : ℕ) / sq) = 1
        omega
      have hβ_eq : β n = 1 := by simp [β, s, hs1]
      have hh_le : h n ≤ 10 * (sq : ℝ) := by
        have hnr : (n : ℝ) ≤ 2 * (sq : ℝ) := by exact_mod_cast hcase.le
        simp only [h, hβ_eq, show ((subsampleSize f n : ℕ) : ℝ) = 1 by simp [s, hs1],
          mul_one, div_one]
        linarith
      have h10_le : 10 * (sq : ℝ) ≤ Cmax * (sq : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [Cmax]; nlinarith [le_max_left (1 : ℝ) C_a])
          hsq_r_pos.le
      have hC_δ : Cmax * (sq : ℝ) ≤ δ * (f n : ℝ) := by
        have hCK : Cmax < δ * (K : ℝ) := by
          have : 2 * Cmax < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
          linarith
        have hCsq : Cmax ≤ δ * (sq : ℝ) := by
          have : (K : ℝ) ≤ (sq : ℝ) := by exact_mod_cast (by omega : K ≤ sq)
          nlinarith
        calc Cmax * (sq : ℝ) ≤ δ * (sq : ℝ) ^ 2 := by nlinarith
          _ ≤ δ * (f n : ℝ) := mul_le_mul_of_nonneg_left hsq_sq hδ.le
      calc h n ≤ δ * (f n : ℝ) * 1 := by linarith
        _ ≤ δ * ((f n : ℝ) * Real.log (n : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hlogn_ge1 (by positivity)
    · push Not at hcase
      have hratio : (n : ℝ) / ((s : ℕ) : ℝ) ≤ 2 * (sq : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hs_ge : (n : ℕ) / sq ≤ (s : ℕ) := le_max_right 1 _
        have hmod : (n : ℕ) = sq * ((n : ℕ) / sq) + (n : ℕ) % sq := (Nat.div_add_mod _ _).symm
        have hrem : (n : ℕ) % sq < sq := Nat.mod_lt _ (by omega)
        have hdiv1 : 2 ≤ (n : ℕ) / sq := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hnat : (n : ℕ) ≤ 2 * sq * (s : ℕ) := by nlinarith
        have hr : (n : ℝ) ≤ ((2 * sq * (s : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hr; linarith
      have hβ_le : β n ≤ max 1 C_a * Real.log (n : ℝ) := by
        have hlogs : Real.log ((s : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast subsampleSize_le f n)
        have hm1 : 1 ≤ max 1 C_a * Real.log (n : ℝ) := by
          nlinarith [le_max_left (1 : ℝ) C_a]
        have hm2 : C_a * 1 * Real.log ((s : ℕ) : ℝ) ≤ max 1 C_a * Real.log (n : ℝ) := by
          have : C_a * Real.log ((s : ℕ) : ℝ) ≤ C_a * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogs hCa.le
          nlinarith [le_max_right (1 : ℝ) C_a]
        dsimp only [β]
        split_ifs
        · exact hm1
        · exact max_le hm1 hm2
      have hC_δ : Cmax * (sq : ℝ) ≤ δ * (f n : ℝ) := by
        have h2C : 2 * Cmax < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
        have hKr : (K : ℝ) ≤ (sq : ℝ) := by exact_mod_cast (by omega : K ≤ sq)
        have hCsq : Cmax ≤ δ * (sq : ℝ) := by nlinarith
        calc Cmax * (sq : ℝ) ≤ δ * (sq : ℝ) ^ 2 := by nlinarith
          _ ≤ δ * (f n : ℝ) := mul_le_mul_of_nonneg_left hsq_sq hδ.le
      calc h n = 5 * β n * ((n : ℝ) / ((s : ℕ) : ℝ)) := mul_div_assoc _ _ _
        _ ≤ 5 * (max 1 C_a * Real.log (n : ℝ)) * (2 * (sq : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) hratio
              (by positivity) (by positivity)
        _ = (Cmax * (sq : ℝ)) * Real.log (n : ℝ) := by dsimp only [Cmax]; ring
        _ ≤ (δ * (f n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hC_δ (by linarith)
        _ = δ * ((f n : ℝ) * Real.log (n : ℝ)) := mul_assoc _ _ _
  exact ⟨A, h, hA_non, hA_qo, hA_app, hh_o⟩

/-- **Corollary 24** (`median_lower_bound_few_queries.tex:1716-1734`): metric $1$-median has no
deterministic $o(n)$-query algorithm with an asymptotically best approximation ratio — for every
deterministic $o(n)$-query algorithm `A : MetricQueryAlg`, there exist a deterministic nonadaptive
$o(n)$-query algorithm `B : MetricQueryAlg` and its valid approximation ratio `h_B : ℕ+ → ℝ` such
that `A` is not `O(h_B)`-approximate (and for every valid approximation ratio `h_A` of `A`,
`h_B = o(h_A)`). -/
theorem no_sublinear_query_asymptotically_best_approx (A : MetricQueryAlg)
    (hqo : IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ))) :
    ∃ (B : MetricQueryAlg) (h_B : ℕ+ → ℝ),
      (∀ n : ℕ+, (B.tree n).IsNonadaptive) ∧
      IsLittleOQuery B.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      IsApproxAlgFamily B.tree h_B ∧
      (∀ c : ℝ, 0 < c → ¬IsApproxAlgFamily A.tree (fun n ↦ c * h_B n)) ∧
      (∀ h_A : ℕ+ → ℝ, IsApproxAlgFamily A.tree h_A →
        Asymptotics.IsLittleO Filter.atTop h_B h_A) := by
  obtain ⟨fA, δ, hfA_comp, hfA_inf, hδ, hev_fail, hno_o⟩ := sublinear_query_lower_bound A hqo
  let g : ℕ+ → ℕ+ := fun n ↦ ⟨max 1 (Nat.sqrt (fA n : ℕ)), by omega⟩
  have hg_comp : _root_.Computable g := by
    have hmax := Primrec.nat_max.to_comp.comp (_root_.Computable.const 1)
      (Primrec.nat_sqrt.to_comp.comp (computable_pnat_val.comp hfA_comp))
    refine (computable_nat_succPNat.comp (Primrec.pred.to_comp.comp hmax)).of_eq fun n ↦ ?_
    apply PNat.eq
    change (max 1 (Nat.sqrt (fA n : ℕ)) - 1) + 1 = max 1 (Nat.sqrt (fA n : ℕ))
    omega
  have hg_inf : Filter.Tendsto g Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp hfA_inf) ⟨(B : ℕ) ^ 2, by positivity⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hsq : (B : ℕ) ≤ Nat.sqrt (fA n : ℕ) :=
      Nat.le_sqrt.mpr (by have : (B : ℕ) ^ 2 ≤ (fA n : ℕ) := hn₀ n hn; nlinarith)
    exact hsq.trans (le_max_right 1 _)
  obtain ⟨B, hB, hB_non, hB_qo, hB_app, hB_o⟩ := sublinear_query_upper_bound hg_comp hg_inf
  have hg_o_fA : Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ+ ↦ (g n : ℝ) * Real.log (n : ℝ))
      (fun n : ℕ+ ↦ (fA n : ℝ) * Real.log (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
    have hf_big : ∀ᶠ n : ℕ+ in Filter.atTop,
        (⟨(M + 2) ^ 2, by positivity⟩ : ℕ+) ≤ fA n :=
      hfA_inf.eventually (Filter.eventually_ge_atTop _)
    have hn2 : ∀ᶠ n : ℕ+ in Filter.atTop, 2 ≤ (n : ℕ) :=
      Filter.eventually_atTop.mpr ⟨⟨2, by decide⟩, fun _ h ↦ h⟩
    refine (hf_big.and hn2).mono fun n ⟨hfn, hn_ge2⟩ ↦ ?_
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn_ge2)
    have hsq_ge : M + 2 ≤ Nat.sqrt (fA n : ℕ) :=
      Nat.le_sqrt.mpr (by have : (M + 2) ^ 2 ≤ (fA n : ℕ) := hfn; nlinarith)
    have hg_eq : (g n : ℕ) = Nat.sqrt (fA n : ℕ) := max_eq_right (by omega)
    have hsq_le : (g n : ℝ) ^ 2 ≤ (fA n : ℝ) := by
      rw [show (g n : ℝ) = (Nat.sqrt (fA n : ℕ) : ℝ) by exact_mod_cast hg_eq]
      exact_mod_cast Nat.sqrt_le' (fA n : ℕ)
    have hηM : 1 < η * (M : ℝ) := by rwa [div_lt_iff₀ hη, mul_comm] at hM
    have hgr : (M : ℝ) + 2 ≤ (g n : ℝ) := by
      rw [show (g n : ℝ) = (Nat.sqrt (fA n : ℕ) : ℝ) by exact_mod_cast hg_eq]
      exact_mod_cast hsq_ge
    have hg_le : (g n : ℝ) ≤ η * (fA n : ℝ) := by
      have : 1 ≤ η * (g n : ℝ) := by nlinarith
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg_le hlog_pos.le
  have hB_o_fA : Asymptotics.IsLittleO Filter.atTop hB
      (fun n : ℕ+ ↦ (fA n : ℝ) * Real.log (n : ℝ)) :=
    hB_o.trans hg_o_fA
  refine ⟨B, hB, hB_non, hB_qo, hB_app, ?_, ?_⟩
  · intro c _
    exact hno_o (fun n ↦ c * hB n) (hB_o_fA.const_mul_left c)
  · intro hA hhA
    have hA_lb : ∀ᶠ n : ℕ+ in Filter.atTop,
        δ * ((fA n : ℝ) * Real.log (n : ℝ)) ≤ hA n := by
      refine hev_fail.mono fun n ⟨ms, hnot⟩ ↦ ?_
      by_contra hlt
      exact hnot ((hhA n ms).mono (by linarith))
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    have hsmall := hB_o_fA.bound (mul_pos hη hδ)
    have hn2 : ∀ᶠ n : ℕ+ in Filter.atTop, 2 ≤ (n : ℕ) :=
      Filter.eventually_atTop.mpr ⟨⟨2, by decide⟩, fun _ h ↦ h⟩
    refine ((hsmall.and hA_lb).and hn2).mono fun n ⟨⟨hb, hlb⟩, hn_ge2⟩ ↦ ?_
    have hB_nn : 0 ≤ hB n := by
      let ms0 : MetricSpace (Fin n) :=
        MetricSpace.induced (fun i : Fin n ↦ (i.val : ℝ))
          (fun _ _ h ↦ Fin.ext (Nat.cast_inj.mp h)) inferInstance
      let _ : MetricSpace (Fin n) := ms0
      exact zero_le_one.trans (isApproxOneMedian_iff.mp (hB_app n ms0)).1
    have hflog_nn : 0 ≤ (fA n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (n : ℕ))))
    have hA_nn : 0 ≤ hA n := (mul_nonneg hδ.le hflog_nn).trans hlb
    rw [Real.norm_of_nonneg hB_nn, Real.norm_of_nonneg hflog_nn] at hb
    rw [Real.norm_of_nonneg hB_nn, Real.norm_of_nonneg hA_nn]
    calc hB n ≤ η * (δ * ((fA n : ℝ) * Real.log (n : ℝ))) := by linarith
      _ ≤ η * hA n := mul_le_mul_of_nonneg_left hlb hη.le

/-- Joint non-vacuity witness for **Theorem 7** (`sublinear_query_upper_bound`) instantiated on the
computable unbounded function `id : ℕ+ → ℕ+`, producing a genuine deterministic nonadaptive
`o(n)`-query, `o(n * log n)`-approximate algorithm `A : MetricQueryAlg` evaluated on a non-trivial
4-point line metric. -/
theorem sublinear_query_upper_bound_witness :
    ∃ (A : MetricQueryAlg) (h : ℕ+ → ℝ) (ms : MetricSpace (Fin 4)),
      (∀ n : ℕ+, (A.tree n).IsNonadaptive) ∧
      IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      IsApproxAlgFamily A.tree h ∧
      Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      @IsApproxOneMedian (Fin 4) ms _ (h 4) ((A.tree 4).evalMetric ms) := by
  obtain ⟨A, h, hnon, hqo, happ, ho⟩ :=
    sublinear_query_upper_bound (f := id) _root_.Computable.id Filter.tendsto_id
  let ms : MetricSpace (Fin 4) :=
    MetricSpace.induced (fun i : Fin 4 ↦ (i.val : ℝ))
      (fun _ _ he ↦ Fin.ext (Nat.cast_inj.mp he)) inferInstance
  exact ⟨A, h, ms, hnon, hqo, happ, ho, happ 4 ms⟩

end Papers.arxiv_2201_01436
