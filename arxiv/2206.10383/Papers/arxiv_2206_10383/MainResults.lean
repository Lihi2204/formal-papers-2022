module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.DataStructure
public import Papers.arxiv_2206_10383.Preprocessing
public import Papers.arxiv_2206_10383.SinglePassDisproof
public import Papers.arxiv_2206_10383.IncrementGadget
public import Papers.arxiv_2206_10383.SpaceNQ
public import Papers.arxiv_2206_10383.PredecessorLowerBound

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorems & Non-Vacuity Witnesses (`arXiv:2206.10383`)

This module packages all headline theorems of Philip Bille, Inge Li Gørtz, and Tord Stordalen,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`, `main.tex`) under standard Lean
axioms, together with unconditional non-degenerate joint-hypothesis non-vacuity witnesses for every
headline theorem and custom structure.

## Main results
* `theorem_1_a`: Theorem 1(a) (`main.tex:127`) — $O(d)$ space, $O(\log\log n)$ queries for both
  `lmco` and `co`, and sharp repaired single-pass preprocessing in $O(d_{\mathrm{cand}} + q)
  \subseteq O(\sqrt{nq})$ working space and expected $O(n)$ time.
* `theorem_1_b_space`, `theorem_1_b_query_lmco`, `theorem_1_b_query_co`: Theorem 1(b)
  (`main.tex:129,137-140`) — $\Omega(d)$ words space lower bound and $\Omega(\log\log n)$
  cell-probe query-time lower bound for any $d\log^{O(1)} d$ space data structure.
* `theorem_1_c_upper`, `theorem_1_c_lower`: Theorem 1(c) (`main.tex:131`) — $d = O(\sqrt{nq})$
  upper bound and $\Omega(\sqrt{nq})$ bits space lower bound.
* `theorem_2_lmco`, `theorem_2_co`: Theorem 2 (`main.tex:138-139`) — static predecessor reductions
  to `lmco` and `co`.
* `singlePass_workingSpace_disproof_det`, `singlePass_workingSpace_disproof_lasVegas`:
  Unconditional disproofs of the single-pass $O(d + q)$ working-space sub-claim
  (`main.tex:127,436-443`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.CellProbe

/-! ### Section 1: Packaged Headline Theorems -/

/-- **Theorem 1(a)** (`thm:overall_results`, `main.tex:127`, sharp repaired working space):
For any finite alphabet `α : Type` with `[DecidableEq α]`, string `S` of length `n`, and query
set `Q` with `2 ≤ |Q|`, single-pass preprocessing computes `runningLm` in `O(q)` MTF state and
`O(d_cand + q) ⊆ O(√(nq))` peak working space (`d_cand² ≤ 5 n q`, strictly repairing the refuted
`O(d + q)` single-pass working-space sub-claim) and yields an `O(d)`-word `CoOccurrenceDS`
answering all `lmco` and `co` queries (`w ≤ n`) in `O(log log n)` worst-case probes. -/
theorem theorem_1_a {α : Type} [DecidableEq α] (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    (∀ j ≤ S.length, mtfLm Q (mtfRun Q S j) = runningLm S Q j) ∧
    (∀ j ≤ S.length, (mtfRun Q S j).order.length ≤ Q.card) ∧
    (candLengths S Q).card ^ 2 ≤ 5 * S.length * Q.card ∧
    (∃ ds : CoOccurrenceDS S.length,
      ds.spaceWords ≤ 100 * paramD S Q + 24 ∧
      (∀ w, (ds.queryLmcoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w, (ds.queryCoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w ≤ S.length, (ds.queryLmcoWithProbes w).1 = lmco S Q w) ∧
      (∀ w ≤ S.length, (ds.queryCoWithProbes w).1 = co S Q w)) :=
  singlePass_preprocessing_sharp S hQ

/-- **Theorem 1(b), space lower bound** (`thm:overall_results`, `main.tex:129,348-359`):
Any static `B`-bit data structure supporting either `lmco` or `co` queries on length-`2u²(m-1)`
strings with `q = 2` and `d ≤ 8(m-1)` satisfies `(u - 1) ^ (m - 1) ≤ 2 ^ B` (`Ω(d)` words). -/
theorem theorem_1_b_space {u m B : ℕ} (hm : 2 ≤ m) (hmu : m ≤ u)
    (enc : List IncAlpha → Fin (2 ^ B))
    (dec : Fin (2 ^ B) → ℕ → ℕ)
    (hcorrect :
      (∀ S : List IncAlpha, S.length = 2 * u * u * (m - 1) →
        paramD S incQ ≤ 8 * (m - 1) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S incQ w) ∨
      (∀ S : List IncAlpha, S.length = 2 * u * u * (m - 1) →
        paramD S incQ ≤ 8 * (m - 1) →
        ∀ w ≤ S.length, dec (enc S) w = co S incQ w)) :
    (u - 1) ^ (m - 1) ≤ 2 ^ B :=
  space_lower_bound_d hm hmu enc dec hcorrect

/-- **Theorem 1(b), query-time lower bound (`lmco`)** (`thm:overall_results`,
`main.tex:129,137-140`): any `d · (log d)^{O(1)}`-cell, `O(log n)`-bit-word static cell-probe
data structure supporting `lmco` queries requires `Ω(log log n)` probes. -/
theorem theorem_1_b_query_lmco (C_s K C_w : ℕ) :
    ∃ m_min : ℕ, ∀ {m S w t : ℕ},
      m_min ≤ m →
      0 < S → 1 ≤ w →
      let u := 2 ^ (4 * Nat.log 2 m + 1) + 1
      let n := 2 * u * u
      S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K →
      w ≤ C_w * (Nat.log 2 n + 1) →
      (ds : StaticCellProbeDS { str : List IncAlpha // str.length = n ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w t) →
      (∀ str, ∀ q ≤ n, ds.answer str q = lmco str.1 incQ q) →
      Nat.log 3 (Nat.log 2 m) / 4 < t ∧ Nat.log 3 (Nat.log 2 n) / 5 < t :=
  query_time_lower_bound_lmco C_s K C_w

/-- **Theorem 1(b), query-time lower bound (`co`)** (`thm:overall_results`,
`main.tex:129,137-140`): any `d · (log d)^{O(1)}`-cell, `O(log n)`-bit-word static cell-probe
data structure supporting `co` queries requires `Ω(log log n)` probes. -/
theorem theorem_1_b_query_co (C_s K C_w : ℕ) :
    ∃ m_min : ℕ, ∀ {m S w t : ℕ},
      m_min ≤ m →
      1 ≤ w →
      let u := 2 ^ (4 * Nat.log 2 m + 1) + 1
      let n := 2 * u * u
      n + 1 < 2 ^ w →
      S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K →
      w ≤ C_w * (Nat.log 2 n + 1) →
      (ds : StaticCellProbeDS { str : List IncAlpha // str.length = n ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w t) →
      (∀ str, ∀ q ≤ n, ds.answer str q = co str.1 incQ q) →
      Nat.log 3 (Nat.log 2 m) / 4 < 2 * t + 1 ∧ Nat.log 3 (Nat.log 2 n) / 10 < t :=
  query_time_lower_bound_co C_s K C_w

/-- **Theorem 1(c), upper bound** (`thm:overall_results`, `main.tex:131,255-266`):
`d² ≤ 5 n q`, hence `d = O(√(nq))`. -/
theorem theorem_1_c_upper {α : Type*} (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    paramD S Q ^ 2 ≤ 5 * S.length * Q.card :=
  paramD_sq_le S hQ

/-- **Theorem 1(c), lower bound** (`thm:overall_results`, `main.tex:131,361-422`):
Any static `B`-bit data structure supporting either `lmco` or `co` queries on strings of length
`N = (α + 2) * (6 * k * α)` with `|Q| = k` (`2 ≤ k`, `4 ≤ α`) needs `k * α / 4 ≤ B` bits
(`Ω(√(N * k))` bits). -/
theorem theorem_1_c_lower {k α B : ℕ} (hk : 2 ≤ k) (hα : 4 ≤ α)
    (enc : List (Option (Fin k)) → Fin (2 ^ B))
    (dec : Fin (2 ^ B) → ℕ → ℕ)
    (hcorrect :
      (∀ S : List (Option (Fin k)), S.length = (α + 2) * (6 * k * α) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S (nqQ k) w) ∨
      (∀ S : List (Option (Fin k)), S.length = (α + 2) * (6 * k * α) →
        ∀ w ≤ S.length, dec (enc S) w = co S (nqQ k) w)) :
    (nqUniverse k α).card ≤ B ∧ k * α / 4 ≤ B :=
  space_lower_bound_sqrt_nq hk hα enc dec hcorrect

/-- **Theorem 2 (`lmco` version)** (`thm:time_space_tradeoff`, `main.tex:138-139,447-459`):
Cell-probe reduction from static predecessor on `X ⊆ [2, u]` (`|X| ≤ m`) to `lmco` on length-`2u²`
strings with `q = 2` and `d ≤ 8m`. -/
theorem theorem_2_lmco {u m S w t : ℕ}
    (ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
      paramD str incQ ≤ 8 * m } ℕ ℕ S w t)
    (hcorrect : ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = lmco str.1 incQ q) :
    ∃ pds : StaticCellProbeDS
        { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ) S w t,
      ∀ X, ∀ x ≤ u,
        pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) :=
  predecessor_reduction_lmco ds hcorrect

/-- **Theorem 2 (`co` version)** (`thm:time_space_tradeoff`, `main.tex:138-139,299-304,447-459`):
Cell-probe reduction from static predecessor on `X ⊆ [2, u]` (`|X| ≤ m`) to `co` on length-`2u²`
strings with `q = 2` and `d ≤ 8m`. -/
theorem theorem_2_co {u m S w t : ℕ}
    (hw : 2 * u * u + 1 < 2 ^ w)
    (ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
      paramD str incQ ≤ 8 * m } ℕ ℕ S w t)
    (hcorrect : ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = co str.1 incQ q) :
    ∃ pds : StaticCellProbeDS
        { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ)
        (S + 1) w (2 * t + 1),
      ∀ X, ∀ x ≤ u,
        pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) :=
  predecessor_reduction_co hw ds hcorrect

/-- **Single-pass working-space disproof (deterministic)** (`main.tex:127,436-443`):
No deterministic single-pass preprocessing algorithm computing `lmco` or `co` can stay within
`O((d + q) log n)` working bits on all inputs, even at `d = 5, q = 2`. -/
theorem singlePass_workingSpace_disproof_det (C : ℕ) :
    ∃ n : ℕ, ∃ S_wit : List SpAlpha,
      S_wit.length = n ∧ paramD S_wit spQ = 5 ∧ spQ.card = 2 ∧
      ∀ A : DetSinglePassAlgo SpAlpha,
        ((∀ S : List SpAlpha, S.length = n →
            ∀ w ≤ S.length, A.finish (A.stateAfter S) w = lmco S spQ w) ∨
         (∀ S : List SpAlpha, S.length = n →
            ∀ w ≤ S.length, A.finish (A.stateAfter S) w = co S spQ w)) →
        ∃ S : List SpAlpha, S.length = n ∧ paramD S spQ = 5 ∧
          C * (paramD S spQ + spQ.card) * Nat.clog 2 (n + 2) < A.peakBits S :=
  refute_singlePass_O_d_plus_q_space C

/-- **Single-pass working-space disproof (Las Vegas zero-error randomized)**
(`main.tex:127,436-443`): any zero-error randomized single-pass preprocessing algorithm requires
`Ω(√n)` expected working bits on `d = 5, q = 2` strings of length `8 * M * (M - 2)`. -/
theorem singlePass_workingSpace_disproof_lasVegas {Ω : Type*} [Fintype Ω]
    {M : ℕ} (hM : 5 ≤ M)
    (μ : PMF Ω) (algo : Ω → DetSinglePassAlgo SpAlpha)
    (hzeroErr : ∀ ω ∈ μ.support,
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, (algo ω).finish ((algo ω).stateAfter S) w = lmco S spQ w) ∨
      (∀ S : List SpAlpha, S.length = 8 * M * (M - 2) →
        ∀ w ≤ S.length, (algo ω).finish ((algo ω).stateAfter S) w = co S spQ w))
    (E : ℝ)
    (hexp : ∀ S : List SpAlpha, S.length = 8 * M * (M - 2) → paramD S spQ = 5 →
      ∑ ω : Ω, (μ ω).toReal * ((algo ω).peakBits S : ℝ) ≤ E) :
    ((M - 4 : ℕ) : ℝ) ≤ 2 * E :=
  lasVegas_singlePass_space_lower_bound hM μ algo hzeroErr hexp

/-! ### Section 2: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness for `theorem_1_a` and `CoOccurrenceDS`: on the concrete string
`S = [0, 1, 2, 0, 1, 2, 1, 0]` (`n = 8`, `Q = {0, 1, 2}`, `q = 3`), `paramD > 0` and there exists
a concrete `CoOccurrenceDS 8` answering `lmco(3)` and `co(3)` accurately. -/
theorem nonvacuous_theorem_1_a_witness :
    let S : List (Fin 3) := [0, 1, 2, 0, 1, 2, 1, 0]
    let Q : Finset (Fin 3) := Finset.univ
    S.length = 8 ∧ Q.card = 3 ∧ 0 < paramD S Q ∧
    ∃ ds : CoOccurrenceDS S.length,
      ds.spaceWords ≤ 100 * paramD S Q + 24 ∧
      (ds.queryLmcoWithProbes 3).1 = lmco S Q 3 ∧
      (ds.queryCoWithProbes 3).1 = co S Q 3 ∧
      0 < (ds.queryCoWithProbes 3).1 := by
  let S : List (Fin 3) := [0, 1, 2, 0, 1, 2, 1, 0]
  let Q : Finset (Fin 3) := Finset.univ
  have hQ : 2 ≤ Q.card := by decide
  obtain ⟨_, _, _, ds, hspace, _, _, hlm, hco⟩ := theorem_1_a S hQ
  have hco3 : 0 < co S Q 3 := by
    rw [co_eq_card_bool]
    refine Finset.card_pos.mpr ⟨(1, 3), mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · simp [S]
    · rw [intervalLen_of_le (by omega)]
      rfl
    · rw [isCoOccurrenceBool_eq_true_iff, isCoOccurrence_iff]
      refine ⟨by omega, by omega, by simp [S], fun c _ => ?_⟩
      fin_cases c
      · exact ⟨1, by omega, by omega, by simp [S]⟩
      · exact ⟨2, by omega, by omega, by simp [S]⟩
      · exact ⟨3, by omega, by omega, by simp [S]⟩
  have hd_pos : 0 < paramD S Q := by
    by_contra h0
    have hd0 : paramD S Q = 0 := by omega
    have hZ0 : nonzeroSet S Q = ∅ :=
      Finset.card_eq_zero.mp (by rwa [paramD_eq_card] at hd0)
    have hco3_eq := co_eq_sum_lmco_sub S hQ (by decide : 3 ≤ S.length)
    have hlm0 : ∀ w ≤ 3, lmco S Q w = 0 := by
      intro w hw
      have hpv : predVal S Q w = none := by
        rw [predVal_eq_none_iff]; intro z hz; rw [hZ0] at hz; simp at hz
      exact lmco_eq_zero_of_predVal_none S hQ (by change w ≤ 8; omega) hpv
    have hsum0 : ∑ i ∈ Finset.Icc 2 3, lmco S Q i = 0 :=
      Finset.sum_eq_zero fun i hi => hlm0 i (mem_Icc.mp hi).2
    rw [hsum0] at hco3_eq
    omega
  refine ⟨rfl, by decide, hd_pos, ds, hspace, hlm 3 (by decide), hco 3 (by decide), ?_⟩
  rw [hco 3 (by decide)]
  exact hco3

/-- Non-degenerate witness for `StaticCellProbeDS` and `theorem_2_lmco` / `theorem_2_co`:
on `u = 10, m = 3`, a concrete static cell-probe data structure (`S = 201` cells of `w = 10`-bit
words, `t = 1` probe) solves `lmco` (and `co`) exactly for all length-`200` strings with
`d ≤ 24`, so the hypotheses of `theorem_2_lmco` and `theorem_2_co` are jointly satisfiable. -/
theorem nonvacuous_theorem_2_witness :
    let u := 10
    let m := 3
    let S := 2 * u * u + 1
    let w := 10
    2 * u * u + 1 < 2 ^ w ∧
    (∃ ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w 1,
      ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = lmco str.1 incQ q) ∧
    (∃ ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w 1,
      ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = co str.1 incQ q) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hlm_lt : ∀ (str : { str : List IncAlpha // str.length = 200 ∧
        paramD str incQ ≤ 24 }) (i : Fin 201), lmco str.1 incQ i.val < 2 ^ 10 := by
      intro str i
      have hle : lmco str.1 incQ i.val ≤ str.1.length := by
        rw [lmco_eq_card_bool]
        have hsub : ((Finset.Icc 1 str.1.length ×ˢ Finset.Icc 1 str.1.length).filter
            fun p => intervalLen p.1 p.2 = i.val ∧
              isCoOccurrenceBool str.1 incQ p.1 p.2 = true ∧
              isCoOccurrenceBool str.1 incQ (p.1 + 1) p.2 = false) ⊆
            (Finset.Icc 1 str.1.length).image (fun r => (r + 1 - i.val, r)) := by
          intro p hp
          rcases mem_filter.mp hp with ⟨_, hw, hcoB, _⟩
          have hco := (isCoOccurrenceBool_eq_true_iff _ _ _ _).mp hcoB
          have h1 := hco.one_le_left
          have h2 := hco.left_le_right
          have h3 := hco.right_le_length
          rw [intervalLen_of_le h2] at hw
          exact mem_image.mpr ⟨p.2, mem_Icc.mpr ⟨by omega, h3⟩, Prod.ext (by omega) rfl⟩
        calc ((Finset.Icc 1 str.1.length ×ˢ Finset.Icc 1 str.1.length).filter _).card
            ≤ ((Finset.Icc 1 str.1.length).image (fun r => (r + 1 - i.val, r))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 str.1.length).card := Finset.card_image_le
          _ = str.1.length := by rw [Nat.card_Icc]; omega
      rw [str.2.1] at hle; omega
    let ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * 10 * 10 ∧
        paramD str incQ ≤ 8 * 3 } ℕ ℕ (2 * 10 * 10 + 1) 10 1 := {
      table := fun str i => ⟨lmco str.1 incQ i.val, hlm_lt str i⟩
      query := fun q =>
        if hq : q < 201 then (fun v : Fin (2 ^ 10) => v.val) <$> ProbeTree.read ⟨q, hq⟩
        else pure 0
      depth_le := fun q => by
        split_ifs
        · rw [ProbeTree.depth_map, ProbeTree.depth_read]
        · simp [ProbeTree.depth_pure]
    }
    refine ⟨ds, fun str q hq => ?_⟩
    have hq' : q < 201 := by omega
    rw [StaticCellProbeDS.answer_eq]
    simp only [ds, hq', ↓reduceDIte, ProbeTree.eval, ProbeTree.run_map, ProbeTree.run_read]
  · have hco_lt : ∀ (str : { str : List IncAlpha // str.length = 200 ∧
        paramD str incQ ≤ 24 }) (i : Fin 201), co str.1 incQ i.val < 2 ^ 10 := by
      intro str i
      have hle : co str.1 incQ i.val ≤ str.1.length := by
        rw [co_eq_card_bool]
        have hsub : ((Finset.Icc 1 str.1.length ×ˢ Finset.Icc 1 str.1.length).filter
            fun p => intervalLen p.1 p.2 = i.val ∧
              isCoOccurrenceBool str.1 incQ p.1 p.2 = true) ⊆
            (Finset.Icc 1 str.1.length).image (fun r => (r + 1 - i.val, r)) := by
          intro p hp
          rcases mem_filter.mp hp with ⟨_, hw, hcoB⟩
          have hco := (isCoOccurrenceBool_eq_true_iff _ _ _ _).mp hcoB
          have h1 := hco.one_le_left
          have h2 := hco.left_le_right
          have h3 := hco.right_le_length
          rw [intervalLen_of_le h2] at hw
          exact mem_image.mpr ⟨p.2, mem_Icc.mpr ⟨by omega, h3⟩, Prod.ext (by omega) rfl⟩
        calc ((Finset.Icc 1 str.1.length ×ˢ Finset.Icc 1 str.1.length).filter _).card
            ≤ ((Finset.Icc 1 str.1.length).image (fun r => (r + 1 - i.val, r))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 str.1.length).card := Finset.card_image_le
          _ = str.1.length := by rw [Nat.card_Icc]; omega
      rw [str.2.1] at hle; omega
    let ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * 10 * 10 ∧
        paramD str incQ ≤ 8 * 3 } ℕ ℕ (2 * 10 * 10 + 1) 10 1 := {
      table := fun str i => ⟨co str.1 incQ i.val, hco_lt str i⟩
      query := fun q =>
        if hq : q < 201 then (fun v : Fin (2 ^ 10) => v.val) <$> ProbeTree.read ⟨q, hq⟩
        else pure 0
      depth_le := fun q => by
        split_ifs
        · rw [ProbeTree.depth_map, ProbeTree.depth_read]
        · simp [ProbeTree.depth_pure]
    }
    refine ⟨ds, fun str q hq => ?_⟩
    have hq' : q < 201 := by omega
    rw [StaticCellProbeDS.answer_eq]
    simp only [ds, hq', ↓reduceDIte, ProbeTree.eval, ProbeTree.run_map, ProbeTree.run_read]

private def encodeSpChar : SpAlpha → List Bool
  | .A => [false, false]
  | .B => [false, true]
  | .pad => [true, false]

private def decodeSpRev : List Bool → List SpAlpha
  | false :: false :: rest => .A :: decodeSpRev rest
  | false :: true :: rest => .B :: decodeSpRev rest
  | true :: false :: rest => .pad :: decodeSpRev rest
  | _ => []

/-- Non-degenerate witness for `DetSinglePassAlgo`: there exists an explicit single-pass algorithm
over `SpAlpha` (encoding each character in 2 bits) that computes `lmco S spQ w` exactly for all
strings `S` and window lengths `w`, showing `det_singlePass_space_lower_bound`,
`singlePass_workingSpace_disproof_det`, and `singlePass_workingSpace_disproof_lasVegas` are
non-vacuous. -/
theorem nonvacuous_singlePassAlgo_witness :
    ∃ A : DetSinglePassAlgo SpAlpha,
      ∀ S : List SpAlpha, ∀ w, A.finish (A.stateAfter S) w = lmco S spQ w := by
  have hdec_step : ∀ (c : SpAlpha) (st : List Bool),
      decodeSpRev (encodeSpChar c ++ st) = c :: decodeSpRev st := by
    intro c st; cases c <;> rfl
  let A : DetSinglePassAlgo SpAlpha := {
    init := []
    step := fun st c => encodeSpChar c ++ st
    finish := fun st w => lmco (decodeSpRev st).reverse spQ w
  }
  refine ⟨A, fun S w => ?_⟩
  have hfold : ∀ (L : List SpAlpha) (st : List Bool),
      decodeSpRev (L.foldl A.step st) = L.reverse ++ decodeSpRev st := by
    intro L
    induction L with
    | nil => intro st; simp
    | cons c t ih =>
      intro st
      simp only [List.foldl_cons, A, ih, hdec_step, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  rw [DetSinglePassAlgo.stateAfter_eq]
  have hdec : decodeSpRev (S.foldl A.step []) = S.reverse := by
    simpa [decodeSpRev] using hfold S []
  change lmco (decodeSpRev (S.foldl A.step [])).reverse spQ w = lmco S spQ w
  rw [hdec, List.reverse_reverse]

private theorem exists_lookup_encoder {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 4) (N : ℕ) (f : List α → ℕ → ℕ) :
    ∃ (B : ℕ) (enc : List α → Fin (2 ^ B)) (dec : Fin (2 ^ B) → ℕ → ℕ),
      ∀ S : List α, S.length = N → ∀ w, dec (enc S) w = f S w := by
  classical
  have hcard_eq : Fintype.card (Fin N → α) = (Fintype.card α) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin]
  let eVec : (Fin N → α) ≃ Fin ((Fintype.card α) ^ N) :=
    (Fintype.equivFin (Fin N → α)).trans (finCongr hcard_eq)
  have hle : (Fintype.card α) ^ N ≤ 2 ^ (2 * N) := by
    rw [show 2 ^ (2 * N) = (2 ^ 2) ^ N from by rw [pow_mul]]
    exact Nat.pow_le_pow_left (by omega) N
  let enc : List α → Fin (2 ^ (2 * N)) := fun S =>
    if h : S.length = N then
      ⟨(eVec fun i => S[i.val]'(by omega)).val, lt_of_lt_of_le (eVec _).isLt hle⟩
    else ⟨0, by positivity⟩
  let dec : Fin (2 ^ (2 * N)) → ℕ → ℕ := fun code w =>
    if h : code.val < (Fintype.card α) ^ N then
      f (List.ofFn (eVec.symm ⟨code.val, h⟩)) w
    else 0
  refine ⟨2 * N, enc, dec, fun S hS w => ?_⟩
  have hlt : (eVec fun i => S[i.val]'(by omega)).val < (Fintype.card α) ^ N := (eVec _).isLt
  have hcode : (enc S).val = (eVec fun i => S[i.val]'(by omega)).val := by
    simp only [enc, hS, ↓reduceDIte]
  have hdec : dec (enc S) w = f (List.ofFn (fun i : Fin N => S[i.val]'(by omega))) w := by
    dsimp only [dec]
    rw [dite_eq_left (hcode ▸ hlt)]
    have hfin : (⟨(enc S).val, hcode ▸ hlt⟩ : Fin ((Fintype.card α) ^ N)) =
        eVec (fun i => S[i.val]'(by omega)) := Fin.ext hcode
    rw [hfin, Equiv.symm_apply_apply]
  rw [hdec]
  have hlist : List.ofFn (fun i : Fin N => S[i.val]'(by omega)) = S := by
    apply List.ext_getElem (by rw [List.length_ofFn, hS])
    intro i hi _
    rw [List.getElem_ofFn]
  rw [hlist]

/-- Non-degenerate witness for `theorem_1_b_space` (`m = 3, u = 4`) and `theorem_1_c_lower`
(`k = 2, α = 4`): concrete lookup-table encoders/decoders satisfy the correctness hypotheses of
both space lower bounds on non-trivial parameter regimes. -/
theorem nonvacuous_spaceLowerBounds_witness :
    (∃ (B : ℕ) (enc : List IncAlpha → Fin (2 ^ B)) (dec : Fin (2 ^ B) → ℕ → ℕ),
      ∀ S : List IncAlpha, S.length = 2 * 4 * 4 * (3 - 1) →
        paramD S incQ ≤ 8 * (3 - 1) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S incQ w) ∧
    (∃ (B : ℕ) (enc : List (Option (Fin 2)) → Fin (2 ^ B)) (dec : Fin (2 ^ B) → ℕ → ℕ),
      ∀ S : List (Option (Fin 2)), S.length = (4 + 2) * (6 * 2 * 4) →
        ∀ w ≤ S.length, dec (enc S) w = lmco S (nqQ 2) w) := by
  constructor
  · let eInc : IncAlpha ≃ Fin 3 :=
      { toFun := fun | .A => 0 | .B => 1 | .pad => 2
        invFun := fun i => if i.val = 0 then .A else if i.val = 1 then .B else .pad
        left_inv := fun c => by cases c <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    let _inst : Fintype IncAlpha := Fintype.ofEquiv (Fin 3) eInc.symm
    have hcard : Fintype.card IncAlpha ≤ 4 := by
      rw [Fintype.card_congr eInc, Fintype.card_fin]; omega
    obtain ⟨B, enc, dec, h⟩ :=
      exists_lookup_encoder hcard (2 * 4 * 4 * (3 - 1)) (fun S w => lmco S incQ w)
    exact ⟨B, enc, dec, fun S hS _ w _ => h S hS w⟩
  · have hcard : Fintype.card (Option (Fin 2)) ≤ 4 := by decide
    obtain ⟨B, enc, dec, h⟩ :=
      exists_lookup_encoder hcard ((4 + 2) * (6 * 2 * 4)) (fun S w => lmco S (nqQ 2) w)
    exact ⟨B, enc, dec, fun S hS w _ => h S hS w⟩

end Papers.arxiv_2206_10383
