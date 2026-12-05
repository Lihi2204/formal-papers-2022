module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Defs

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finding a Hidden Edge: Single-Edge and Known-Center Star Recovery

Formalization of Section 4.1 (Proposition 1 and `ℒ(S)`) and Appendix B.1 (known-center star
recovery `ℒ^v(S)` in `⌈2 log₂ n⌉` queries) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `IsEdgeSeparating`: separating family property for Proposition 1.
* `singleEdgeAlg`, `singleEdgeQueryCount`: deterministic `O(log n)` non-adaptive IS algorithm
  solving `SolvesSingleEdge` (Proposition 1).
* `singleEdgeAlgOn`: induced-subgraph operator `ℒ(S)` (Section 4.1, Definition).
* `knownCenterStarAlg`: deterministic `⌈2 log₂ n⌉`-query algorithm for stars with known center
  (Appendix B.1).
* `singleEdgeKnownCenterOn`: verified known-center star operator `Q(S) + ℒ^v(S)` with zero false
  positives on arbitrary graphs.

## Main results

* `prop_single_edge`: Proposition 1 (`main.tex:421-424`), deterministic `O(log n)` algorithm
  distinguishing `m = 0`, `m = 1` (returning the unique edge), and `m > 1`.
* `lemma_known_center_star`: Appendix B.1 (`main.tex:786-789`), exact `⌈2 log₂ n⌉` deterministic
  queries for stars with known center.
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section Proposition1

/-- A family `F` of `t` vertex subsets separates edges from third vertices if for every distinct
triple `(a, b, c)`, some `F i` contains both `a` and `b` while excluding `c`. -/
@[expose] def IsEdgeSeparating (V : Type*) {t : ℕ} (F : Fin t → Finset V) : Prop :=
  ∀ a b c : V, a ≠ b → c ≠ a → c ≠ b → ∃ i : Fin t, a ∈ F i ∧ b ∈ F i ∧ c ∉ F i

/-- Probabilistic existence of an edge-separating family of size `⌈24 ln n⌉` for `n ≥ 3`
(Section 4.1, proof of Proposition 1). -/
theorem exists_isEdgeSeparating (V : Type*) [Fintype V] (hn : 3 ≤ Fintype.card V) :
    ∃ F : Fin (Nat.ceil (24 * Real.log (Fintype.card V))) → Finset V, IsEdgeSeparating V F := by
  classical
  set n : ℕ := Fintype.card V
  set t : ℕ := Nat.ceil (24 * Real.log (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht_ge : 24 * Real.log (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.cast_zero] at ht_ge
    linarith
  let p : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hp : p ≤ 1 := by change (1 / 2 : ℝ) ≤ 1; norm_num
  let μ0 : PMF (Finset V) := subsetPMF p hp Finset.univ
  let μ : PMF (Fin t → Finset V) := Cslib.Probability.PMF.iid μ0 t
  let Triples : Finset (V × V × V) :=
    Finset.univ.filter fun x => x.1 ≠ x.2.1 ∧ x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1
  let Bad : V × V × V → Set (Fin t → Finset V) := fun x =>
    {F | ∀ i : Fin t, ¬ (x.1 ∈ F i ∧ x.2.1 ∈ F i ∧ x.2.2 ∉ F i)}
  have hsingle : ∀ x ∈ Triples,
      (μ0.toOuterMeasure {S | ¬ (x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∉ S)}).toReal = 7 / 8 := by
    intro ⟨a, b, c⟩ hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hab, hca, hcb⟩
    let GoodS : Set (Finset V) := {S | ({a, b} : Finset V) ⊆ S ∧ Disjoint ({c} : Finset V) S}
    have hEq : {S : Finset V | ¬ (a ∈ S ∧ b ∈ S ∧ c ∉ S)} = GoodSᶜ := by
      ext S
      simp only [GoodS, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.disjoint_singleton_left, and_assoc]
    rw [hEq]
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ0 GoodS
    have hdisj : Disjoint ({a, b} : Finset V) {c} := by
      simp [Finset.disjoint_singleton_right, hca, hcb]
    have hGood : (μ0.toOuterMeasure GoodS).toReal = 1 / 8 := by
      rw [subsetPMF_include_exclude p hp (Finset.subset_univ _) (Finset.subset_univ _) hdisj]
      rw [Finset.card_pair hab, Finset.card_singleton]
      change ((1 / 2 : ℝ) ^ 2) * (1 - 1 / 2 : ℝ) ^ 1 = 1 / 8
      norm_num
    linarith
  have hbad_prob : ∀ x ∈ Triples, (μ.toOuterMeasure (Bad x)).toReal = (7 / 8 : ℝ) ^ t := by
    intro x hx
    have h1 := Cslib.Probability.PMF.toOuterMeasure_iid_forall μ0
      {S : Finset V | ¬ (x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∉ S)} t
    change (μ.toOuterMeasure {F | ∀ i, F i ∈ {S | ¬ (x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∉ S)}}).toReal = _
    rw [h1, ENNReal.toReal_pow, hsingle x hx]
  have hpow_lt : (7 / 8 : ℝ) ^ t < ((n : ℝ) ^ 3)⁻¹ := by
    have hstep : (7 / 8 : ℝ) < Real.exp (-1 / 8) := by
      have h := Real.add_one_lt_exp (show (-1 / 8 : ℝ) ≠ 0 by norm_num)
      linarith
    have hpow1 : (7 / 8 : ℝ) ^ t < (Real.exp (-1 / 8)) ^ t :=
      pow_lt_pow_left₀ hstep (by norm_num) (Nat.ne_of_gt ht_pos)
    have hexp_eq : (Real.exp (-1 / 8)) ^ t = Real.exp (-((t : ℝ) / 8)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hpow2 : Real.exp (-((t : ℝ) / 8)) ≤ Real.exp (-3 * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hexp_n : Real.exp (-3 * Real.log (n : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 * Real.log (n : ℝ)) = -((3 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    linarith
  have hcard_le : (Triples.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hle : Triples.card ≤ Fintype.card (V × V × V) := Finset.card_le_univ _
    have hprod : Fintype.card (V × V × V) = n ^ 3 := by
      simp [n, Fintype.card_prod, pow_three]
    rw [hprod] at hle
    exact_mod_cast hle
  have hunion : (μ.toOuterMeasure (⋃ x ∈ Triples, Bad x)).toReal < 1 := by
    calc (μ.toOuterMeasure (⋃ x ∈ Triples, Bad x)).toReal
        ≤ ∑ x ∈ Triples, (μ.toOuterMeasure (Bad x)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Triples Bad
      _ = (Triples.card : ℝ) * (7 / 8 : ℝ) ^ t := by
          rw [Finset.sum_congr rfl hbad_prob, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ t := by
          gcongr
      _ < (n : ℝ) ^ 3 * ((n : ℝ) ^ 3)⁻¹ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hcompl_pos : 0 < (μ.toOuterMeasure (⋃ x ∈ Triples, Bad x)ᶜ).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ (⋃ x ∈ Triples, Bad x)
    linarith
  obtain ⟨F, hF_mem, _⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ _).mp hcompl_pos
  refine ⟨F, fun a b c hab hca hcb => ?_⟩
  by_contra hnone
  apply hF_mem
  have hmemT : (a, b, c) ∈ Triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hca, hcb⟩
  have hbadF : F ∈ Bad (a, b, c) := fun i hi => hnone ⟨i, hi⟩
  exact Set.mem_biUnion hmemT hbadF

/-- Build the deterministic single-edge recovery algorithm from an edge-separating family `F`,
adding the full-set query `Q(V)` to detect `m = 0` (Section 4.1, Proposition 1). -/
noncomputable def singleEdgeAlgOfSep (V : Type*) [Fintype V] {t : ℕ}
    (F : Fin t → Finset V) : DetNonAdaptiveAlg V (SingleEdgeMsg V) where
  numQueries := t + 1
  queries := Fin.cons Finset.univ F
  decode ans := by
    classical
    if ans 0 = false then exact .none
    else
      let cand : Finset V :=
        Finset.univ.filter fun v : V => ∀ i : Fin t, ans i.succ = true → v ∈ F i
      if h2 : cand.card = 2 then
        let pair := Finset.card_eq_two.mp h2
        exact .edge s(pair.choose, pair.choose_spec.choose)
      else exact .moreThanOne

lemma solvesSingleEdge_of_isEdgeSeparating (V : Type*) [Fintype V] {t : ℕ}
    {F : Fin t → Finset V} (hsep : IsEdgeSeparating V F) (G : SimpleGraph V) :
    SolvesSingleEdge G ((singleEdgeAlgOfSep V F).eval G) := by
  classical
  have hans0 : (singleEdgeAlgOfSep V F).answers G (0 : Fin (t + 1)) = isQuery G Finset.univ := rfl
  have hansS : ∀ i : Fin t,
      (singleEdgeAlgOfSep V F).answers G i.succ = isQuery G (F i) := fun _ => rfl
  let cand : Finset V :=
    Finset.univ.filter fun v : V =>
      ∀ i : Fin t, (singleEdgeAlgOfSep V F).answers G i.succ = true → v ∈ F i
  have hmem_cand : ∀ v : V, v ∈ cand ↔ ∀ i : Fin t, isQuery G (F i) = true → v ∈ F i := by
    intro v
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hansS]
  have heval_eq : (singleEdgeAlgOfSep V F).eval G =
      if isQuery G Finset.univ = false then SingleEdgeMsg.none
      else if h2 : cand.card = 2 then
        SingleEdgeMsg.edge s((Finset.card_eq_two.mp h2).choose,
          (Finset.card_eq_two.mp h2).choose_spec.choose)
      else SingleEdgeMsg.moreThanOne := by
    rw [DetNonAdaptiveAlg.eval_eq_decode]
    change (if (singleEdgeAlgOfSep V F).answers G (0 : Fin (t + 1)) = false then SingleEdgeMsg.none
      else if h2 : cand.card = 2 then
        SingleEdgeMsg.edge s((Finset.card_eq_two.mp h2).choose,
          (Finset.card_eq_two.mp h2).choose_spec.choose)
      else SingleEdgeMsg.moreThanOne) = _
    rw [hans0]
  rw [heval_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hf : isQuery G Finset.univ = false := by
      rw [Bool.eq_false_iff, ne_eq, isQuery_univ_eq_true_iff, h0]
      exact Set.not_nonempty_empty
    simp [hf]
  · intro e he
    have ht : isQuery G Finset.univ = true := by
      rw [isQuery_univ_eq_true_iff, he]; exact Set.singleton_nonempty e
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        have hm : s(a, b) ∈ G.edgeSet := by rw [he]; exact Set.mem_singleton _
        exact G.ne_of_adj hm
      have hcand_eq : cand = {a, b} := by
        ext c
        rw [hmem_cand, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hc
          by_contra hne
          push Not at hne
          obtain ⟨i, hai, hbi, hci⟩ := hsep a b c hab hne.1 hne.2
          have hq : isQuery G (F i) = true := by
            rw [isQuery_eq_true_iff]
            have hadj : G.Adj a b := by
              change s(a, b) ∈ G.edgeSet; rw [he]; exact Set.mem_singleton _
            exact ⟨a, hai, b, hbi, hadj⟩
          exact hci (hc i hq)
        · rintro (hc | hc) i hi
          · rw [hc]
            rw [isQuery_eq_true_iff_exists_edge] at hi
            rcases hi with ⟨e', he', hsub⟩
            rw [he, Set.mem_singleton_iff] at he'
            subst he'
            exact hsub a (Sym2.mem_mk_left a b)
          · rw [hc]
            rw [isQuery_eq_true_iff_exists_edge] at hi
            rcases hi with ⟨e', he', hsub⟩
            rw [he, Set.mem_singleton_iff] at he'
            subst he'
            exact hsub b (Sym2.mem_mk_right a b)
      have hcard2 : cand.card = 2 := by rw [hcand_eq, Finset.card_pair hab]
      simp only [ht, Bool.true_eq_false, ↓reduceIte, hcard2, ↓reduceDIte]
      congr 1
      set u := (Finset.card_eq_two.mp hcard2).choose
      set v := (Finset.card_eq_two.mp hcard2).choose_spec.choose
      rcases (Finset.card_eq_two.mp hcard2).choose_spec.choose_spec with ⟨huv_ne, huv_eq⟩
      have hpair : ({u, v} : Finset V) = {a, b} := huv_eq.symm.trans hcand_eq
      have hu : u = a ∨ u = b := by
        have : u ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
        simpa using this
      have hv : v = a ∨ v = b := by
        have : v ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
        simpa using this
      rcases hu with hua | hub <;> rcases hv with hva | hvb
      · exact (huv_ne (hua.trans hva.symm)).elim
      · change s(u, v) = s(a, b); rw [hua, hvb]
      · change s(u, v) = s(a, b); rw [hub, hva, Sym2.eq_swap]
      · exact (huv_ne (hub.trans hvb.symm)).elim
  · intro hnt
    have ht : isQuery G Finset.univ = true := by
      rw [isQuery_univ_eq_true_iff]; exact hnt.nonempty
    have hnot2 : cand.card ≠ 2 := by
      intro hcard2
      rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, hcand_eq⟩
      rcases hnt with ⟨e₁, he₁, e₂, he₂, hne12⟩
      have hbad : ∃ e ∈ G.edgeSet, e ≠ s(u, v) := by
        by_cases h1 : e₁ = s(u, v)
        · exact ⟨e₂, he₂, fun h2 => hne12 (h1.trans h2.symm)⟩
        · exact ⟨e₁, he₁, h1⟩
      rcases hbad with ⟨e, he, hne⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj he
        have hnot_both : u ∉ ({a, b} : Finset V) ∨ v ∉ ({a, b} : Finset V) := by
          by_contra hboth
          push Not at hboth
          simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
          apply hne
          rcases hboth.1 with rfl | rfl <;> rcases hboth.2 with rfl | rfl
          · exact (huv rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv rfl).elim
        rcases hnot_both with hu_out | hv_out
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_out
          obtain ⟨i, hai, hbi, hui⟩ := hsep a b u hab hu_out.1 hu_out.2
          have hq : isQuery G (F i) = true :=
            (isQuery_eq_true_iff G (F i)).mpr ⟨a, hai, b, hbi, he⟩
          have hu_mem : u ∈ cand := by rw [hcand_eq]; simp
          exact hui ((hmem_cand u).mp hu_mem i hq)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_out
          obtain ⟨i, hai, hbi, hvi⟩ := hsep a b v hab hv_out.1 hv_out.2
          have hq : isQuery G (F i) = true :=
            (isQuery_eq_true_iff G (F i)).mpr ⟨a, hai, b, hbi, he⟩
          have hv_mem : v ∈ cand := by rw [hcand_eq]; simp
          exact hvi ((hmem_cand v).mp hv_mem i hq)
    simp [ht, hnot2]

/-- Query count helper for Proposition 1 (`0` for `n ≤ 1`, `1` for `n = 2`,
`⌈24 ln n⌉ + 1` for `n ≥ 3`). -/
@[expose] noncomputable def singleEdgeQueryCount (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 1 else Nat.ceil (24 * Real.log (n : ℝ)) + 1

/-- Monotonicity of `singleEdgeQueryCount`. -/
lemma singleEdgeQueryCount_mono {a b : ℕ} (hab : a ≤ b) :
    singleEdgeQueryCount a ≤ singleEdgeQueryCount b := by
  unfold singleEdgeQueryCount
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · omega
  · omega
  · omega
  · exact le_rfl
  · omega
  · omega
  · omega
  · apply Nat.add_le_add_right
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)

/-- Uniform upper bound `singleEdgeQueryCount n ≤ 19 · log₂ n` for all `n ≥ 2`. -/
lemma singleEdgeQueryCount_le_19_logb {n : ℕ} (hn : 2 ≤ n) :
    (singleEdgeQueryCount n : ℝ) ≤ 19 * Real.logb 2 (n : ℝ) := by
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  unfold singleEdgeQueryCount
  split_ifs with h1 h2
  · omega
  · simp only [Nat.cast_one]; linarith
  · have hceil : (Nat.ceil (24 * Real.log (n : ℝ)) : ℝ) < 24 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
    have hlog_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlogn_le : Real.log (n : ℝ) ≤ 0.7 * Real.logb 2 (n : ℝ) := by
      rw [hlog_eq]; nlinarith
    push_cast
    linarith

/-- Deterministic single-edge recovery algorithm `ℒ(V)` for any finite vertex type `V`
(Proposition 1, `main.tex:421-424`). -/
noncomputable def singleEdgeAlg (V : Type*) [Fintype V] :
    DetNonAdaptiveAlg V (SingleEdgeMsg V) := by
  classical
  if h1 : Fintype.card V ≤ 1 then
    exact ⟨0, Fin.elim0, fun _ => .none⟩
  else if h2 : Fintype.card V = 2 then
    have hcard : (Finset.univ : Finset V).card = 2 := by simpa using h2
    let pair := Finset.card_eq_two.mp hcard
    exact ⟨1, fun _ => Finset.univ, fun ans =>
      if ans 0 = true then .edge s(pair.choose, pair.choose_spec.choose) else .none⟩
  else
    have h3 : 3 ≤ Fintype.card V := by omega
    let F := (exists_isEdgeSeparating V h3).choose
    exact singleEdgeAlgOfSep V F

lemma singleEdgeAlg_numQueries (V : Type*) [Fintype V] :
    (singleEdgeAlg V).numQueries = singleEdgeQueryCount (Fintype.card V) := by
  classical
  unfold singleEdgeAlg singleEdgeQueryCount
  split_ifs with h1 h2
  · rfl
  · rfl
  · rfl

/-- **Proposition 1** (`main.tex:421-424`):
For every finite vertex set `V` of size `n`, there exists a deterministic non-adaptive IS algorithm
making `O(log n)` queries (at most `⌈24 ln n⌉ + 1` for `n ≥ 3`, `1` for `n = 2`, `0` for `n ≤ 1`)
that identifies whether `G` has `0` edges (`none`), `1` edge (returning the unique edge), or
`> 1` edges (`moreThanOne`). -/
theorem prop_single_edge (V : Type*) [Fintype V] :
    (singleEdgeAlg V).numQueries = singleEdgeQueryCount (Fintype.card V) ∧
    ∀ G : SimpleGraph V, SolvesSingleEdge G ((singleEdgeAlg V).eval G) := by
  classical
  refine ⟨singleEdgeAlg_numQueries V, fun G => ?_⟩
  unfold singleEdgeAlg
  split_ifs with h1 h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    have hempty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro hadj
        exact hadj.ne (Subsingleton.elim u v)
    refine ⟨fun _ => rfl, fun e he => ?_, fun hnt => ?_⟩
    · rw [hempty] at he; exact (Set.singleton_ne_empty e he.symm).elim
    · rw [hempty] at hnt; exact (Set.not_nontrivial_empty hnt).elim
  · have hcard : (Finset.univ : Finset V).card = 2 := by simpa using h2
    set u := (Finset.card_eq_two.mp hcard).choose
    set v := (Finset.card_eq_two.mp hcard).choose_spec.choose
    have huv : u ≠ v := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.1
    have huniv : (Finset.univ : Finset V) = {u, v} :=
      (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.2
    have hsub_edge : G.edgeSet ⊆ {s(u, v)} := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a = u ∨ a = v := by
          have : a ∈ ({u, v} : Finset V) := by rw [← huniv]; exact Finset.mem_univ a
          simpa using this
        have hb : b = u ∨ b = v := by
          have : b ∈ ({u, v} : Finset V) := by rw [← huniv]; exact Finset.mem_univ b
          simpa using this
        have hab : a ≠ b := G.ne_of_adj he
        simp only [Set.mem_singleton_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hf : isQuery G Finset.univ = false := by
        rw [Bool.eq_false_iff, ne_eq, isQuery_univ_eq_true_iff, h0]
        exact Set.not_nonempty_empty
      rw [DetNonAdaptiveAlg.eval_mk]
      simp [hf]
    · intro e he
      have ht : isQuery G Finset.univ = true := by
        rw [isQuery_univ_eq_true_iff, he]; exact Set.singleton_nonempty e
      have he_eq : e = s(u, v) := by
        have hm : e ∈ G.edgeSet := by rw [he]; exact Set.mem_singleton _
        exact Set.mem_singleton_iff.mp (hsub_edge hm)
      subst he_eq
      rw [DetNonAdaptiveAlg.eval_mk]
      simp only [ht, ↓reduceIte]
      rfl
    · intro hnt
      have hss : G.edgeSet.Subsingleton := Set.subsingleton_singleton.anti hsub_edge
      exact (Set.not_nontrivial_iff.mpr hss hnt).elim
  · have h3 : 3 ≤ Fintype.card V := by omega
    exact solvesSingleEdge_of_isEdgeSeparating V (exists_isEdgeSeparating V h3).choose_spec G

/-- Induced-subgraph single-edge recovery operator `ℒ(S)` (Section 4.1, Definition): lifts
`singleEdgeAlg` on the subtype `S` to queries on `V` (all subsets of `S`). -/
noncomputable def singleEdgeAlgOn {V : Type*} (S : Finset V) :
    DetNonAdaptiveAlg V (SingleEdgeMsg V) :=
  let base := singleEdgeAlg {v : V // v ∈ S}
  { numQueries := base.numQueries
    queries := fun i => (base.queries i).map ⟨Subtype.val, Subtype.val_injective⟩
    decode := fun ans =>
      match base.decode ans with
      | .none => .none
      | .edge e => .edge (e.map Subtype.val)
      | .moreThanOne => .moreThanOne }

lemma singleEdgeAlgOn_numQueries {V : Type*} (S : Finset V) :
    (singleEdgeAlgOn S).numQueries = singleEdgeQueryCount S.card := by
  change (singleEdgeAlg {v : V // v ∈ S}).numQueries = _
  rw [singleEdgeAlg_numQueries, Fintype.card_coe]

lemma singleEdgeAlgOn_queries_subset {V : Type*} (S : Finset V)
    (i : Fin (singleEdgeAlgOn S).numQueries) :
    (singleEdgeAlgOn S).queries i ⊆ S := by
  intro v hv
  simp only [singleEdgeAlgOn, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
  rcases hv with ⟨x, _, rfl⟩
  exact x.2

lemma singleEdgeAlgOn_eval {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SolvesSingleEdge (G.induce (S : Set V)) ((singleEdgeAlg {v : V // v ∈ S}).eval
      (G.induce (S : Set V))) ∧
    ((singleEdgeAlgOn S).eval G =
      match (singleEdgeAlg {v : V // v ∈ S}).eval (G.induce (S : Set V)) with
      | .none => .none
      | .edge e => .edge (e.map Subtype.val)
      | .moreThanOne => .moreThanOne) := by
  refine ⟨(prop_single_edge {v : V // v ∈ S}).2 (G.induce (S : Set V)), ?_⟩
  unfold singleEdgeAlgOn
  rw [DetNonAdaptiveAlg.eval_mk, DetNonAdaptiveAlg.eval_eq_decode]
  have hans : (fun i => isQuery G (((singleEdgeAlg {v : V // v ∈ S}).queries i).map
      ⟨Subtype.val, Subtype.val_injective⟩)) =
      (singleEdgeAlg {v : V // v ∈ S}).answers (G.induce (S : Set V)) := by
    funext i
    rw [DetNonAdaptiveAlg.answers_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [isQuery_eq_true_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      SimpleGraph.induce_adj]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hadj⟩
      exact ⟨u, hu, v, hv, hadj⟩
    · rintro ⟨u, hu, v, hv, hadj⟩
      exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, hadj⟩
  rw [hans]
  rfl

lemma singleEdgeAlgOn_eq_edge_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    (singleEdgeAlgOn S).eval G = .edge e ↔
      {e' ∈ G.edgeSet | ∀ v ∈ e', v ∈ S} = {e} := by
  have ⟨hsol, heval⟩ := singleEdgeAlgOn_eval G S
  rw [heval]
  set out := (singleEdgeAlg {v : V // v ∈ S}).eval (G.induce (S : Set V))
  constructor
  · intro h
    cases hout : out with
    | none => rw [hout] at h; cases h
    | moreThanOne => rw [hout] at h; cases h
    | edge e₀ =>
      rw [hout] at h
      injection h with hmap
      have hind : (G.induce (S : Set V)).edgeSet = {e₀} :=
        (solvesSingleEdge_eq_edge_iff _ hsol e₀).mp hout
      ext e'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      induction e' using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨hadj, hsub⟩
          have ha : a ∈ S := hsub a (Sym2.mem_mk_left a b)
          have hb : b ∈ S := hsub b (Sym2.mem_mk_right a b)
          have hm : s((⟨a, ha⟩ : {v // v ∈ S}), ⟨b, hb⟩) ∈ (G.induce (S : Set V)).edgeSet := hadj
          rw [hind, Set.mem_singleton_iff] at hm
          rw [← hmap, ← hm]
          rfl
        · intro heq
          subst hmap
          induction e₀ using Sym2.ind with
          | _ x y =>
            have hm : s(x, y) ∈ (G.induce (S : Set V)).edgeSet := by
              rw [hind]; exact Set.mem_singleton _
            have hxy_adj : G.Adj x.1 y.1 := hm
            have hpair : s(a, b) = s(x.1, y.1) := heq
            rw [hpair]
            refine ⟨hxy_adj, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact x.2
            · exact y.2
  · intro hset
    have hm : e ∈ {e' ∈ G.edgeSet | ∀ v ∈ e', v ∈ S} := by rw [hset]; exact Set.mem_singleton _
    induction e using Sym2.ind with
    | _ a b =>
      rcases hm with ⟨hadj, hsub⟩
      have ha : a ∈ S := hsub a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := hsub b (Sym2.mem_mk_right a b)
      let e₀ : Sym2 {v // v ∈ S} := s(⟨a, ha⟩, ⟨b, hb⟩)
      have hind : (G.induce (S : Set V)).edgeSet = {e₀} := by
        ext e'
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [Set.mem_singleton_iff, e₀]
          constructor
          · intro hxy
            have hm' : s(x.1, y.1) ∈ {e' ∈ G.edgeSet | ∀ v ∈ e', v ∈ S} := by
              refine ⟨hxy, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact x.2
              · exact y.2
            rw [hset, Set.mem_singleton_iff, Sym2.eq_iff] at hm'
            rw [Sym2.eq_iff]
            rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · intro hEq
            rw [hEq]
            exact hadj
      have hout : out = .edge e₀ := hsol.2.1 e₀ hind
      rw [hout]
      rfl

lemma singleEdgeAlgOn_sound {V : Type*} (G : SimpleGraph V) (S : Finset V) (e : Sym2 V)
    (h : (singleEdgeAlgOn S).eval G = .edge e) : e ∈ G.edgeSet := by
  have hset := (singleEdgeAlgOn_eq_edge_iff G S e).mp h
  have hm : e ∈ {e' ∈ G.edgeSet | ∀ v ∈ e', v ∈ S} := by rw [hset]; exact Set.mem_singleton _
  exact hm.1

end Proposition1

section KnownCenterStar

private lemma sq_le_two_pow_sub_two : ∀ n : ℕ, 8 ≤ n → n ^ 2 ≤ 2 ^ (n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ]
    have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
      _ ≤ 2 * 2 ^ (k - 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k - 2) * 2 := mul_comm _ _

private lemma sub_one_le_choose_middle_ceil_two_log (n : ℕ) (hn : 2 ≤ n) :
    n - 1 ≤ (Nat.ceil (2 * Real.logb 2 (n : ℝ))).choose
      ((Nat.ceil (2 * Real.logb 2 (n : ℝ))) / 2) := by
  set t : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ))
  have h2t : n ^ 2 ≤ 2 ^ t := by
    have hle : 2 * Real.logb 2 (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have hpow : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) ≤ (2 : ℝ) ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    have hlhs : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by positivity : (0 : ℝ) < n)]
      norm_cast
    have hrhs : (2 : ℝ) ^ (t : ℝ) = ((2 ^ t : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_cast
    rw [hlhs, hrhs] at hpow
    exact_mod_cast hpow
  have hchoose_sum : 2 ^ t ≤ (t + 1) * t.choose (t / 2) := by
    calc 2 ^ t = ∑ m ∈ Finset.range (t + 1), t.choose m := (Nat.sum_range_choose t).symm
      _ ≤ ∑ _m ∈ Finset.range (t + 1), t.choose (t / 2) :=
          Finset.sum_le_sum fun m _ => Nat.choose_le_middle m t
      _ = (t + 1) * t.choose (t / 2) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  by_cases hn8 : 8 ≤ n
  · have ht_le : t ≤ n - 2 := by
      refine Nat.ceil_le.mpr ?_
      have hsq := sq_le_two_pow_sub_two n hn8
      have hreal : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n - 2 : ℕ) := by exact_mod_cast hsq
      have hlog : Real.logb 2 ((n : ℝ) ^ 2) ≤ Real.logb 2 ((2 : ℝ) ^ (n - 2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      simpa using hlog
    have hmul : (t + 1) * (n - 1) ≤ (t + 1) * t.choose (t / 2) := by
      calc (t + 1) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ ≤ 2 ^ t := h2t
        _ ≤ (t + 1) * t.choose (t / 2) := hchoose_sum
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos t)
  · have ht_ge : 2 ≤ t := by
      by_contra hlt
      have ht1 : t ≤ 1 := by omega
      have : 2 ^ t ≤ 2 := by
        calc 2 ^ t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) ht1
          _ = 2 := by norm_num
      have : 4 ≤ n ^ 2 := by nlinarith
      omega
    have ht_ge4_of_ge3 : 3 ≤ n → 4 ≤ t := by
      intro h3
      by_contra hlt
      have ht3 : t ≤ 3 := by omega
      have : 2 ^ t ≤ 8 := by
        calc 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ht3
          _ = 8 := by norm_num
      have : 9 ≤ n ^ 2 := by nlinarith
      omega
    have hmono : ∀ a b : ℕ, a ≤ b → a.choose (a / 2) ≤ b.choose (b / 2) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih =>
        refine ih.trans ?_
        calc m.choose (m / 2) ≤ (m + 1).choose (m / 2) := Nat.choose_le_succ m (m / 2)
          _ ≤ (m + 1).choose ((m + 1) / 2) := Nat.choose_le_middle (m / 2) (m + 1)
    have hcases : n = 2 ∨ (3 ≤ n ∧ n ≤ 7) := by omega
    rcases hcases with rfl | ⟨h3, h7⟩
    · calc 2 - 1 = 1 := rfl
        _ ≤ (2 : ℕ).choose (2 / 2) := by decide
        _ ≤ t.choose (t / 2) := hmono 2 t ht_ge
    · calc n - 1 ≤ 6 := by omega
        _ = (4 : ℕ).choose (4 / 2) := by decide
        _ ≤ t.choose (t / 2) := hmono 4 t (ht_ge4_of_ge3 h3)

private noncomputable def knownCenterStarAlgOfEmb {V : Type*} [Fintype V] {t : ℕ}
    (v : V)
    (emb : {u : V // u ≠ v} ↪ {c : Finset (Fin t) // c ∈ Finset.univ.powersetCard (t / 2)}) :
    DetNonAdaptiveAlg V (SingleEdgeMsg V) := by
  classical
  exact
    { numQueries := t
      queries := fun j =>
        insert v (Finset.univ.filter fun u : V => ∃ hu : u ≠ v, j ∈ (emb ⟨u, hu⟩).1)
      decode := fun ans =>
        let pos : Finset (Fin t) := Finset.univ.filter fun j => ans j = true
        if pos = ∅ then .none
        else if h : ∃ u : {u : V // u ≠ v}, (emb u).1 = pos then
          .edge s(v, h.choose.1)
        else .moreThanOne }

private lemma solvesSingleEdge_knownCenterStarAlgOfEmb {V : Type*} [Fintype V] {t : ℕ}
    (ht_ge2 : 2 ≤ t) (v : V)
    (emb : {u : V // u ≠ v} ↪ {c : Finset (Fin t) // c ∈ Finset.univ.powersetCard (t / 2)})
    {G : SimpleGraph V} (hstar : IsStarWithCenter v G) :
    SolvesSingleEdge G ((knownCenterStarAlgOfEmb v emb).eval G) := by
  classical
  rcases hstar with ⟨L, hvL, hG⟩
  have hcard_code : ∀ u : {u : V // u ≠ v}, (emb u).1.card = t / 2 := fun u =>
    (Finset.mem_powersetCard.mp (emb u).2).2
  have hcode_ne_empty : ∀ u : {u : V // u ≠ v}, (emb u).1 ≠ ∅ := by
    intro u h0
    have hc := hcard_code u
    rw [h0, Finset.card_empty] at hc
    omega
  have hans : ∀ j : Fin t,
      (knownCenterStarAlgOfEmb v emb).answers G j = true ↔
        ∃ u ∈ L, ∃ hu : u ≠ v, j ∈ (emb ⟨u, hu⟩).1 := by
    intro j
    change isQuery G (insert v (Finset.univ.filter fun u : V =>
      ∃ hu : u ≠ v, j ∈ (emb ⟨u, hu⟩).1)) = true ↔ _
    rw [isQuery_eq_true_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rw [hG] at hab
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases hab with ⟨rfl, hbL⟩ | ⟨rfl, haL⟩
      · rcases hb with rfl | ⟨hbv, hmem⟩
        · exact (hvL hbL).elim
        · exact ⟨b, hbL, hbv, hmem⟩
      · rcases ha with rfl | ⟨hav, hmem⟩
        · exact (hvL haL).elim
        · exact ⟨a, haL, hav, hmem⟩
    · rintro ⟨u, huL, huv, hmem⟩
      refine ⟨v, Finset.mem_insert_self _ _, u, ?_, (hG v u).mpr (Or.inl ⟨rfl, huL⟩)⟩
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hmem⟩)
  let pos : Finset (Fin t) :=
    Finset.univ.filter fun j => (knownCenterStarAlgOfEmb v emb).answers G j = true
  have hpos_mem : ∀ j : Fin t, j ∈ pos ↔ ∃ u ∈ L, ∃ hu : u ≠ v, j ∈ (emb ⟨u, hu⟩).1 := by
    intro j
    simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, hans]
  have heval_eq : (knownCenterStarAlgOfEmb v emb).eval G =
      if pos = ∅ then SingleEdgeMsg.none
      else if h : ∃ u : {u : V // u ≠ v}, (emb u).1 = pos then
        SingleEdgeMsg.edge s(v, h.choose.1)
      else SingleEdgeMsg.moreThanOne := by
    change (knownCenterStarAlgOfEmb v emb).decode ((knownCenterStarAlgOfEmb v emb).answers G) = _
    have hdec : ∀ ans : Fin t → Bool,
        (knownCenterStarAlgOfEmb v emb).decode ans =
          if (Finset.univ.filter fun j => ans j = true) = ∅ then SingleEdgeMsg.none
          else if h : ∃ u : {u : V // u ≠ v},
              (emb u).1 = Finset.univ.filter fun j => ans j = true then
            SingleEdgeMsg.edge s(v, h.choose.1)
          else SingleEdgeMsg.moreThanOne := by
      intro ans
      unfold knownCenterStarAlgOfEmb
      rfl
    convert hdec ((knownCenterStarAlgOfEmb v emb).answers G)
  rw [heval_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hL0 : L = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨u, hu⟩
      have hadj : G.Adj v u := (hG v u).mpr (Or.inl ⟨rfl, hu⟩)
      have hm : s(v, u) ∈ G.edgeSet := hadj
      rw [h0] at hm
      exact hm
    have hpos0 : pos = ∅ := by ext j; simp [hpos_mem, hL0]
    simp [hpos0]
  · intro e he
    have hm : e ∈ G.edgeSet := by rw [he]; exact Set.mem_singleton _
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hm
      rw [hG] at hab
      have ⟨u, huL, huv, he_eq⟩ : ∃ u ∈ L, u ≠ v ∧ s(a, b) = s(v, u) := by
        rcases hab with ⟨rfl, hbL⟩ | ⟨rfl, haL⟩
        · exact ⟨b, hbL, fun h => hvL (h ▸ hbL), rfl⟩
        · exact ⟨a, haL, fun h => hvL (h ▸ haL), Sym2.eq_swap⟩
      have hL_eq : L = {u} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hwL
          have hadj : s(v, w) ∈ G.edgeSet := (hG v w).mpr (Or.inl ⟨rfl, hwL⟩)
          rw [he, Set.mem_singleton_iff, he_eq, Sym2.eq_iff] at hadj
          rcases hadj with ⟨_, rfl⟩ | ⟨_, hwv⟩
          · rfl
          · exact (hvL (hwv ▸ hwL)).elim
        · rintro rfl; exact huL
      have hpos_eq : pos = (emb ⟨u, huv⟩).1 := by
        ext j
        rw [hpos_mem, hL_eq]
        constructor
        · rintro ⟨w, hw, hwv, hj⟩
          rw [Finset.mem_singleton] at hw
          subst hw
          exact hj
        · intro hj
          exact ⟨u, Finset.mem_singleton_self u, huv, hj⟩
      have hpos_ne : pos ≠ ∅ := by rw [hpos_eq]; exact hcode_ne_empty ⟨u, huv⟩
      have hex : ∃ w : {w : V // w ≠ v}, (emb w).1 = pos := ⟨⟨u, huv⟩, hpos_eq.symm⟩
      simp only [hpos_ne, ↓reduceIte, hex, ↓reduceDIte, he_eq]
      congr 1
      have heq_sub : emb hex.choose = emb ⟨u, huv⟩ := Subtype.ext (hex.choose_spec.trans hpos_eq)
      have hchoose_eq : hex.choose = ⟨u, huv⟩ := emb.injective heq_sub
      rw [hchoose_eq]
  · intro hnt
    rcases hnt with ⟨e₁, he₁, e₂, he₂, hne12⟩
    have get_leaf : ∀ e ∈ G.edgeSet, ∃ u ∈ L, ∃ hu : u ≠ v, e = s(v, u) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases (hG a b).mp he with ⟨rfl, hbL⟩ | ⟨rfl, haL⟩
        · exact ⟨b, hbL, fun h => hvL (h ▸ hbL), rfl⟩
        · exact ⟨a, haL, fun h => hvL (h ▸ haL), Sym2.eq_swap⟩
    obtain ⟨u₁, hu₁L, hu₁v, rfl⟩ := get_leaf e₁ he₁
    obtain ⟨u₂, hu₂L, hu₂v, rfl⟩ := get_leaf e₂ he₂
    have hu12 : u₁ ≠ u₂ := fun h => hne12 (by rw [h])
    have hsub1 : (emb ⟨u₁, hu₁v⟩).1 ⊆ pos := fun j hj => (hpos_mem j).mpr ⟨u₁, hu₁L, hu₁v, hj⟩
    have hsub2 : (emb ⟨u₂, hu₂v⟩).1 ⊆ pos := fun j hj => (hpos_mem j).mpr ⟨u₂, hu₂L, hu₂v, hj⟩
    have hpos_ne : pos ≠ ∅ :=
      fun h0 => hcode_ne_empty ⟨u₁, hu₁v⟩ (Finset.subset_empty.mp (h0 ▸ hsub1))
    have hcard_gt : t / 2 < pos.card := by
      have hne_code : (emb ⟨u₁, hu₁v⟩).1 ≠ (emb ⟨u₂, hu₂v⟩).1 := by
        intro hEq
        have := emb.injective (Subtype.ext hEq)
        exact hu12 (congrArg Subtype.val this)
      have hnot_sub : ¬ (emb ⟨u₂, hu₂v⟩).1 ⊆ (emb ⟨u₁, hu₁v⟩).1 := by
        intro hsub
        have hEq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard_code ⟨u₁, hu₁v⟩, hcard_code ⟨u₂, hu₂v⟩])
        exact hne_code hEq.symm
      obtain ⟨j₀, hj₀2, hj₀1⟩ := Finset.not_subset.mp hnot_sub
      have hssub : (emb ⟨u₁, hu₁v⟩).1 ⊂ pos := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun hEq => hj₀1 ?_⟩
        rw [hEq]
        exact hsub2 hj₀2
      calc t / 2 = (emb ⟨u₁, hu₁v⟩).1.card := (hcard_code _).symm
        _ < pos.card := Finset.card_lt_card hssub
    have hno_ex : ¬ ∃ w : {w : V // w ≠ v}, (emb w).1 = pos := by
      rintro ⟨w, hw⟩
      have := hcard_code w
      rw [hw] at this
      omega
    simp [hpos_ne, hno_ex]

/-- Deterministic non-adaptive IS algorithm for a Star graph with known center `v`, using
exactly `⌈2 log₂ n⌉` queries via a Sperner constant-weight code (Appendix B.1,
`main.tex:786-794`). -/
noncomputable def knownCenterStarAlg (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    (v : V) : DetNonAdaptiveAlg V (SingleEdgeMsg V) := by
  classical
  let t : ℕ := Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ))
  let Codes : Finset (Finset (Fin t)) := Finset.univ.powersetCard (t / 2)
  have hcard_le : (Finset.univ.erase v).card ≤ Codes.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact sub_one_le_choose_middle_ceil_two_log (Fintype.card V) hn
  have hcard_ty :
      Fintype.card {u : V // u ≠ v} ≤ Fintype.card {c : Finset (Fin t) // c ∈ Codes} := by
    rw [Fintype.card_coe]
    have h1 : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
        fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1]
    exact hcard_le
  let emb : {u : V // u ≠ v} ↪ {c : Finset (Fin t) // c ∈ Codes} :=
    (Function.Embedding.nonempty_of_card_le hcard_ty).some
  exact knownCenterStarAlgOfEmb v emb

/-- **Appendix B.1, Lemma 2** (`main.tex:786-789`):
For every finite vertex set `V` of size `n ≥ 2` and known center `v ∈ V`, there exists a
deterministic non-adaptive IS algorithm using exactly `⌈2 log₂ n⌉` queries that solves
`SolvesSingleEdge` for every Star graph centered at `v`. -/
theorem lemma_known_center_star (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) (v : V) :
    (knownCenterStarAlg V hn v).numQueries = Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ)) ∧
    ∀ G : SimpleGraph V, IsStarWithCenter v G →
      SolvesSingleEdge G ((knownCenterStarAlg V hn v).eval G) := by
  classical
  have ht_ge2 : 2 ≤ Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ)) := by
    have hle : 2 * Real.logb 2 (Fintype.card V : ℝ) ≤
        (Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ)) : ℝ) := Nat.le_ceil _
    have hlog : (1 : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have : (2 : ℝ) ≤ (Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ)) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨rfl, fun G hstar => ?_⟩
  unfold knownCenterStarAlg
  exact solvesSingleEdge_knownCenterStarAlgOfEmb ht_ge2 v _ hstar

/-- Verified known-center star operator `Q(S) + ℒ^v(S)` for `v ∉ S` (Section 4.1 & 4.2):
queries `S` first (1 query) to certify `S` has no internal edges, then runs `knownCenterStarAlg`
on `insert v S` (`⌈2 log₂ (|S| + 1)⌉` queries). Never produces false positives on ANY graph. -/
noncomputable def singleEdgeKnownCenterOn {V : Type*} [DecidableEq V] (v : V) (S : Finset V)
    (hvS : v ∉ S) : DetNonAdaptiveAlg V (SingleEdgeMsg V) :=
  if hS : S.card = 0 then
    ⟨0, Fin.elim0, fun _ => .none⟩
  else
    let T : Finset V := insert v S
    have hcardT : 2 ≤ Fintype.card {x : V // x ∈ T} := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hvS]; omega
    let vsub : {x : V // x ∈ T} := ⟨v, Finset.mem_insert_self v S⟩
    let base := knownCenterStarAlg {x : V // x ∈ T} hcardT vsub
    { numQueries := base.numQueries + 1
      queries := Fin.cons S (fun i => (base.queries i).map ⟨Subtype.val, Subtype.val_injective⟩)
      decode := fun ans =>
        if ans 0 = true then .moreThanOne
        else
          match base.decode (fun i => ans i.succ) with
          | .none => .none
          | .edge e => .edge (e.map Subtype.val)
          | .moreThanOne => .moreThanOne }

lemma singleEdgeKnownCenterOn_numQueries {V : Type*} [DecidableEq V] (v : V) (S : Finset V)
    (hvS : v ∉ S) :
    (singleEdgeKnownCenterOn v S hvS).numQueries =
      if S.card = 0 then 0 else Nat.ceil (2 * Real.logb 2 ((S.card + 1 : ℕ) : ℝ)) + 1 := by
  unfold singleEdgeKnownCenterOn
  split_ifs with hS
  · rfl
  · dsimp only
    rw [(lemma_known_center_star _ _ _).1, Fintype.card_coe, Finset.card_insert_of_notMem hvS]

lemma singleEdgeKnownCenterOn_eq_edge_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (S : Finset V) (hvS : v ∉ S) (e : Sym2 V) :
    (singleEdgeKnownCenterOn v S hvS).eval G = .edge e ↔
      {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert v S} = {e} ∧
        ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  unfold singleEdgeKnownCenterOn
  split_ifs with hS
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    rw [DetNonAdaptiveAlg.eval_mk]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hset
    have hm : e ∈ {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert v (∅ : Finset V)} := by
      rw [hset]; exact Set.mem_singleton _
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a = v := by simpa using hm.2 a (Sym2.mem_mk_left a b)
      have hb : b = v := by simpa using hm.2 b (Sym2.mem_mk_right a b)
      exact (G.ne_of_adj hm.1 (ha.trans hb.symm)).elim
  · dsimp only
    let T : Finset V := insert v S
    have hcardT : 2 ≤ Fintype.card {x : V // x ∈ T} := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hvS]; omega
    let vsub : {x : V // x ∈ T} := ⟨v, Finset.mem_insert_self v S⟩
    let base := knownCenterStarAlg {x : V // x ∈ T} hcardT vsub
    have hbase_ans : ∀ i : Fin base.numQueries,
        isQuery G ((base.queries i).map ⟨Subtype.val, Subtype.val_injective⟩) =
        isQuery (G.induce (T : Set V)) (base.queries i) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp only [isQuery_eq_true_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
        SimpleGraph.induce_adj]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩; exact ⟨a, ha, b, hb, hab⟩
      · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩
    change (if isQuery G S = true then SingleEdgeMsg.moreThanOne else
      match base.decode (fun i => isQuery G ((base.queries i).map
        ⟨Subtype.val, Subtype.val_injective⟩)) with
      | .none => SingleEdgeMsg.none
      | .edge e₀ => SingleEdgeMsg.edge (e₀.map Subtype.val)
      | .moreThanOne => SingleEdgeMsg.moreThanOne) = SingleEdgeMsg.edge e ↔ _
    have hrewrite : (fun i => isQuery G ((base.queries i).map
        ⟨Subtype.val, Subtype.val_injective⟩)) = base.answers (G.induce (T : Set V)) :=
      funext hbase_ans
    rw [hrewrite]
    split_ifs with hqS
    · simp only [false_iff, not_and]
      intro _ hall
      rcases (isQuery_eq_true_iff G S).mp hqS with ⟨x, hx, y, hy, hxy⟩
      exact hall x hx y hy hxy
    · have hnoS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
        (isQuery_eq_false_iff G S).mp (Bool.eq_false_iff.mpr hqS)
      have hstar : IsStarWithCenter vsub (G.induce (T : Set V)) := by
        let Lsub : Finset {x : V // x ∈ T} :=
          Finset.univ.filter fun x => G.Adj v x.1
        refine ⟨Lsub, ?_, ?_⟩
        · simp [Lsub, vsub]
        · intro x y
          simp only [SimpleGraph.induce_adj, Lsub, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hxy
            have hxT : x.1 = v ∨ x.1 ∈ S := Finset.mem_insert.mp x.2
            have hyT : y.1 = v ∨ y.1 ∈ S := Finset.mem_insert.mp y.2
            rcases hxT with hxv | hxS
            · exact Or.inl ⟨Subtype.ext hxv, hxv ▸ hxy⟩
            · rcases hyT with hyv | hyS
              · exact Or.inr ⟨Subtype.ext hyv, hyv ▸ hxy.symm⟩
              · exact (hnoS x.1 hxS y.1 hyS hxy).elim
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
            · exact h
            · exact h.symm
      have hsol := (lemma_known_center_star {x : V // x ∈ T} hcardT vsub).2
        (G.induce (T : Set V)) hstar
      set out := base.eval (G.induce (T : Set V))
      have hout_def : base.decode (base.answers (G.induce (T : Set V))) = out := rfl
      rw [hout_def]
      constructor
      · intro h
        refine ⟨?_, hnoS⟩
        cases hout : out with
        | none => rw [hout] at h; cases h
        | moreThanOne => rw [hout] at h; cases h
        | edge e₀ =>
          rw [hout] at h
          injection h with hmap
          have hind : (G.induce (T : Set V)).edgeSet = {e₀} :=
            (solvesSingleEdge_eq_edge_iff _ hsol e₀).mp hout
          ext e'
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          induction e' using Sym2.ind with
          | _ a b =>
            constructor
            · rintro ⟨hadj, hsub⟩
              have ha : a ∈ T := hsub a (Sym2.mem_mk_left a b)
              have hb : b ∈ T := hsub b (Sym2.mem_mk_right a b)
              have hm : s((⟨a, ha⟩ : {x // x ∈ T}), ⟨b, hb⟩) ∈ (G.induce (T : Set V)).edgeSet :=
                hadj
              rw [hind, Set.mem_singleton_iff] at hm
              rw [← hmap, ← hm]; rfl
            · intro hEq
              subst hmap
              induction e₀ using Sym2.ind with
              | _ x y =>
                have hm : s(x, y) ∈ (G.induce (T : Set V)).edgeSet := by
                  rw [hind]; exact Set.mem_singleton _
                have hpair : s(a, b) = s(x.1, y.1) := hEq
                rw [hpair]
                refine ⟨hm, fun w hw => ?_⟩
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact x.2
                · exact y.2
      · rintro ⟨hset, _⟩
        have hm : e ∈ {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ T} := by rw [hset]; exact Set.mem_singleton _
        induction e using Sym2.ind with
        | _ a b =>
          rcases hm with ⟨hadj, hsub⟩
          have ha : a ∈ T := hsub a (Sym2.mem_mk_left a b)
          have hb : b ∈ T := hsub b (Sym2.mem_mk_right a b)
          let e₀ : Sym2 {x // x ∈ T} := s(⟨a, ha⟩, ⟨b, hb⟩)
          have hind : (G.induce (T : Set V)).edgeSet = {e₀} := by
            ext e'
            induction e' using Sym2.ind with
            | _ x y =>
              simp only [Set.mem_singleton_iff, e₀]
              constructor
              · intro hxy
                have hm' : s(x.1, y.1) ∈ {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ T} := by
                  refine ⟨hxy, fun w hw => ?_⟩
                  rcases Sym2.mem_iff.mp hw with rfl | rfl
                  · exact x.2
                  · exact y.2
                rw [hset, Set.mem_singleton_iff, Sym2.eq_iff] at hm'
                rw [Sym2.eq_iff]
                rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
              · intro hEq; rw [hEq]; exact hadj
          have hout : out = .edge e₀ := hsol.2.1 e₀ hind
          rw [hout]; rfl

lemma singleEdgeKnownCenterOn_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (S : Finset V) (hvS : v ∉ S) (e : Sym2 V)
    (h : (singleEdgeKnownCenterOn v S hvS).eval G = .edge e) : e ∈ G.edgeSet := by
  have ⟨hset, _⟩ := (singleEdgeKnownCenterOn_eq_edge_iff G v S hvS e).mp h
  have hm : e ∈ {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert v S} := by
    rw [hset]; exact Set.mem_singleton _
  exact hm.1

end KnownCenterStar

end Papers.arxiv_2207_02344
