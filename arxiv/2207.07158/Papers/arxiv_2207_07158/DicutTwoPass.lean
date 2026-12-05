module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import PaperLib.Combinatorics.Digraph.ObliviousDicut
public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.DicutAlgorithms
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Pass Adversarial Algorithm and Bounded-Degree Estimator for `Max-DICUT`

This module formalizes Section 2.2 and the bounded-degree estimator
analysis of Section 2.3 (`\label{sec:bounded-deg-alg}`, Algorithm 4 and Lemma 2.6) of Saxena,
Singer, Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **`O(log n)`-space two-pass adversarial-order algorithm**:
  `TwoPassState`, `twoPassDicutDet`, `twoPassDicutAlg`, Theorem 2.2, and
  Theorem 1.2 (`\label{thm:intro-2-pass}`, `0.483`-approximation).
- **Bounded-degree subgraph estimator (Algorithm 4 & Lemma 2.6)**: `HasMaxDegree`,
  `boundedDegEstimate`, and `boundedDegEstimate_correctness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open PaperLib
open scoped BigOperators ENNReal NNReal

/-! ### Section 2.2: `O(log n)`-Space Two-Pass Adversarial Algorithm -/

section TwoPassAlgorithm

/-- State type of the genuine two-pass adversarial-order streaming algorithm
(`\label{sec:2pass-alg}`, `files/02-dicut-alg.tex:133–139`): Pass 1 (`passIdx = false`) executes
Waterman's Algorithm R to sample a uniform `k`-element reservoir of edges (and buffers the first
`m₀` edges for short streams); Pass 2 (`passIdx = true`) counts the exact global `(outDeg, inDeg)`
of both endpoints of each of the `k` sampled reservoir edges. -/
structure TwoPassState (n k m₀ M : ℕ) where
  /-- `false` during Pass 1, `true` during Pass 2. -/
  passIdx : Bool
  /-- Stream position counter in the active pass (`≤ M`). -/
  pos : Fin (M + 1)
  /-- Total edge count recorded at the end of Pass 1 (`≤ M`). -/
  totalLen : Fin (M + 1)
  /-- First `min m m₀` edges for exact evaluation when `m < m₀`. -/
  buf : { l : List (Fin n × Fin n) // l.length ≤ m₀ }
  /-- Waterman Algorithm R reservoir holding `k` sampled edges (`none` before initial fill). -/
  res : Fin k → Option (Fin n × Fin n)
  /-- Exact global `(outDeg, inDeg)` counters accumulated during Pass 2 for each reservoir edge. -/
  degs : Fin k → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))

/-- Coin tape for Waterman's Algorithm R over streams of length at most `M`: at `0`-based step `t`,
draws a uniform random index in `Fin (t + 1)`. -/
abbrev ReservoirCoins (M : ℕ) : Type := ∀ t : Fin M, Fin (t.val + 1)

/-- Deterministic two-pass `Cslib.Streaming.MultiPass` algorithm for a fixed reservoir coin tape
`coins : ReservoirCoins M` (`files/02-dicut-alg.tex:137–139`). -/
def twoPassDicutDet (ε : ℝ) (n M : ℕ) (coins : ReservoirCoins M) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let km := randOrderParams Dicut.fjBuckets ε'
    Cslib.Streaming.MultiPass (TwoPassState n km.1 km.2 M) (Fin n × Fin n) ℝ :=
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  let km := randOrderParams Dicut.fjBuckets ε'
  let k := km.1
  let m₀ := km.2
  let ht := Dicut.fjThresholds_isBiasThresholds
  { init :=
      { passIdx := false
        pos := 0
        totalLen := 0
        buf := ⟨[], Nat.zero_le _⟩
        res := fun _ ↦ none
        degs := fun _ ↦ ((0, 0), (0, 0)) }
    update := fun st e ↦
      if st.passIdx = false then
        let buf' : { l : List (Fin n × Fin n) // l.length ≤ m₀ } :=
          if h : st.buf.1.length < m₀ then ⟨st.buf.1 ++ [e], by simp; omega⟩ else st.buf
        let res' : Fin k → Option (Fin n × Fin n) :=
          if hlt : st.pos.val < k then
            Function.update st.res ⟨st.pos.val, hlt⟩ (some e)
          else if hM : st.pos.val < M then
            let j := coins ⟨st.pos.val, hM⟩
            if hj : j.val < k then Function.update st.res ⟨j.val, hj⟩ (some e) else st.res
          else st.res
        { st with pos := capInc M st.pos, buf := buf', res := res' }
      else
        let degs' := fun s : Fin k ↦
          let prev := st.degs s
          match st.res s with
          | none => prev
          | some es =>
              ((if e.1 = es.1 then capInc M prev.1.1 else prev.1.1,
                if e.2 = es.1 then capInc M prev.1.2 else prev.1.2),
               (if e.1 = es.2 then capInc M prev.2.1 else prev.2.1,
                if e.2 = es.2 then capInc M prev.2.2 else prev.2.2))
        { st with pos := capInc M st.pos, degs := degs' }
    endPass := fun st ↦
      if st.passIdx = false then
        { st with passIdx := true, totalLen := st.pos, pos := 0 }
      else st
    output := fun st ↦
      let m := st.totalLen.val
      if m < m₀ then
        dicutSnapshotOutput ε m
          (fun i j ↦ (Dicut.densityMatrix st.buf.1 Dicut.fjThresholds ht i j : ℝ))
      else
        let biasOf (d : Fin (M + 1) × Fin (M + 1)) : ℝ :=
          ((d.1.val : ℝ) - (d.2.val : ℝ)) / ((d.1.val : ℝ) + (d.2.val : ℝ))
        let subCount (i j : Fin Dicut.fjBuckets) : ℕ :=
          (Finset.univ.filter fun s : Fin k ↦
            decide (Dicut.biasBucket Dicut.fjThresholds ht (biasOf (st.degs s).1) = i ∧
              Dicut.biasBucket Dicut.fjThresholds ht (biasOf (st.degs s).2) = j) = true).card
        dicutSnapshotOutput ε m (fun i j ↦ ((m : ℝ) / (k : ℝ)) * (subCount i j : ℝ)) }

/-- Randomized two-pass `Cslib.Streaming.MultiPass.Randomized` algorithm for `Max-DICUT` under
adversarial edge order (`files/02-dicut-alg.tex:137–139`). -/
def twoPassDicutAlg (ε : ℝ) (n M : ℕ) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let km := randOrderParams Dicut.fjBuckets ε'
    Cslib.Streaming.MultiPass.Randomized (TwoPassState n km.1 km.2 M) (Fin n × Fin n) ℝ :=
  (Cslib.Probability.PMF.uniformOfFintype (ReservoirCoins M)).map (twoPassDicutDet ε n M)

/-- Deterministic Algorithm R embedding traced by a coin tape `coins : ReservoirCoins M` after `m`
items (`k ≤ m ≤ M`). -/
private def reservoirTrace (k : ℕ) {M : ℕ} (coins : ReservoirCoins M) :
    ∀ (m : ℕ), k ≤ m → m ≤ M → (Fin k ↪ Fin m)
  | 0, hkm, _ =>
    ⟨fun i ↦ Fin.cast (Nat.le_zero.mp hkm) i,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  | m + 1, hkm, hmM =>
    if h : k = m + 1 then
      ⟨fun i ↦ Fin.cast h i, fun _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq)⟩
    else
      ProbabilityTheory.reservoirUpdate
        (reservoirTrace k coins m (Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)) (by omega))
        (coins ⟨m, hmM⟩)

private lemma reservoirTrace_law (k : ℕ) {M : ℕ} :
    ∀ (m : ℕ) (hkm : k ≤ m) (hmM : m ≤ M),
      (Cslib.Probability.PMF.uniformOfFintype (ReservoirCoins M)).map (fun c ↦ reservoirTrace k c
        m hkm hmM) =
        ProbabilityTheory.reservoirEmbPMF k m hkm := by
  intro m
  induction m with
  | zero =>
    intro hkm hmM
    have hk0 : k = 0 := Nat.le_zero.mp hkm
    subst hk0
    simp only [ProbabilityTheory.reservoirEmbPMF_self]
    have hconst : (fun c : ReservoirCoins M ↦ reservoirTrace 0 c 0 le_rfl hmM) =
        Function.const _ (Function.Embedding.refl (Fin 0)) := by
      funext c; ext i; exact Fin.elim0 i
    rw [hconst, PMF.map_const]
  | succ m ih =>
    intro hkm hmM
    by_cases hk : k = m + 1
    · subst hk
      rw [ProbabilityTheory.reservoirEmbPMF_self]
      have hconst : (fun c : ReservoirCoins M ↦ reservoirTrace (m + 1) c (m + 1) le_rfl hmM) =
          Function.const _ (Function.Embedding.refl (Fin (m + 1))) := by
        funext c; ext i; simp [reservoirTrace]
      rw [hconst, PMF.map_const]
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm hk)
      have hmM' : m ≤ M := Nat.le_of_succ_le hmM
      rw [ProbabilityTheory.reservoirEmbPMF_succ hkm', ← ih hkm' hmM', PMF.bind_map]
      -- Split `ReservoirCoins M` into `coins ⟨m, hmM⟩` and all other coordinates!
      let t₀ : Fin M := ⟨m, hmM⟩
      have hindep : ∀ (d : ℕ) (hkd : k ≤ d) (hdM : d ≤ M) (c₁ c₂ : ReservoirCoins M),
          (∀ t : Fin M, t.val < d → c₁ t = c₂ t) →
          reservoirTrace k c₁ d hkd hdM = reservoirTrace k c₂ d hkd hdM := by
        intro d; induction d with
        | zero =>
          intro hkd _ _ _ _
          ext i; have : k = 0 := Nat.le_zero.mp hkd; subst this; exact Fin.elim0 i
        | succ r ihr =>
          intro hkd hdM c₁ c₂ hEq
          by_cases hkr : k = r + 1
          · simp [reservoirTrace, hkr]
          · have hkr' : k ≤ r := Nat.le_of_lt_succ (lt_of_le_of_ne hkd hkr)
            simp only [reservoirTrace, hkr, ↓reduceDIte]
            rw [ihr hkr' (Nat.le_of_succ_le hdM) c₁ c₂ (fun t ht ↦ hEq t (Nat.lt_succ_of_lt ht)),
              hEq ⟨r, hdM⟩ (Nat.lt_succ_self r)]
      classical
      ext r'
      rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      let eSplit : (Fin (m + 1) × (∀ t : {t : Fin M // t ≠ t₀}, Fin (t.1.val + 1))) ≃
          ReservoirCoins M :=
        { toFun := fun ⟨j, rest⟩ t ↦
            if h : t = t₀ then Fin.cast (by rw [h]) j else rest ⟨t, h⟩
          invFun := fun c ↦ (c t₀, fun t ↦ c t.1)
          left_inv := fun ⟨j, rest⟩ ↦ by
            ext
            · simp
            · rename_i t; simp [t.2]
          right_inv := fun c ↦ funext fun t ↦ by
            by_cases h : t = t₀
            · subst h; simp
            · simp [h] }
      have hcard_eq : (Fintype.card (ReservoirCoins M) : ℝ≥0∞)⁻¹ =
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (∀ t : {t : Fin M // t ≠ t₀}, Fin (t.1.val + 1)) : ℝ≥0∞)⁻¹ := by
        rw [← Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
            (Or.inl (ENNReal.natCast_ne_top _))]
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl),
        ← Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      let cBase : ReservoirCoins M := eSplit (0, rest)
      have htr : ∀ j : Fin (m + 1),
          reservoirTrace k (eSplit (j, rest)) m hkm' hmM' =
            reservoirTrace k cBase m hkm' hmM' := fun j ↦
        hindep m hkm' hmM' _ _ fun t ht ↦ by
          have hne : t ≠ t₀ := fun h ↦ by rw [h] at ht; exact lt_irrefl m ht
          simp [eSplit, cBase, hne]
      have hstep_j : ∀ j : Fin (m + 1),
          reservoirTrace k (eSplit (j, rest)) (m + 1) hkm hmM =
            ProbabilityTheory.reservoirUpdate (reservoirTrace k cBase m hkm' hmM') j := fun j ↦ by
        simp only [reservoirTrace, hk, ↓reduceDIte, htr j]
        congr 1
        change eSplit (j, rest) t₀ = j
        simp [eSplit]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, hcard_eq, hstep_j]
      have hrhs_const : ∀ j₀ : Fin (m + 1),
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (∀ t : {t : Fin M // t ≠ t₀}, Fin (t.1.val + 1)) : ℝ≥0∞)⁻¹ *
            (ProbabilityTheory.reservoirStep (reservoirTrace k (eSplit (j₀, rest)) m hkm' hmM'))
              r' =
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (∀ t : {t : Fin M // t ≠ t₀}, Fin (t.1.val + 1)) : ℝ≥0∞)⁻¹ *
            ∑ j : Fin (m + 1),
              if r' = ProbabilityTheory.reservoirUpdate (reservoirTrace k cBase m hkm' hmM') j then
                ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
              else 0 := fun j₀ ↦ by
        rw [htr j₀, ProbabilityTheory.reservoirStep_eq_map, PMF.map_apply, tsum_fintype]
        simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [Function.comp_apply, hrhs_const]
      conv_rhs => rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm1_ne : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hm1_top : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [← mul_assoc ((m + 1 : ℕ) : ℝ≥0∞), ← mul_assoc ((m + 1 : ℕ) : ℝ≥0∞),
        ENNReal.mul_inv_cancel hm1_ne hm1_top, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [mul_comm]

private lemma twoPassDicutDet_run (ε : ℝ) (n M : ℕ) (coins : ReservoirCoins M)
    (E : List (Fin n × Fin n)) (hEM : E.length ≤ M) (hε : 0 < ε) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let km := randOrderParams Dicut.fjBuckets ε'
    let ht := Dicut.fjThresholds_isBiasThresholds
    (twoPassDicutDet ε n M coins).run 2 E =
      if hlt : E.length < km.2 then
        dicutSnapshotOutput ε E.length
          (fun i j ↦ (Dicut.densityMatrix E Dicut.fjThresholds ht i j : ℝ))
      else
        have hkm : km.1 ≤ E.length :=
          ((randOrderEstimate_correctness.{0} Dicut.fjThresholds ht
            (div_pos hε (by norm_num [Dicut.fjBuckets_eq]))).2.1).trans (not_lt.mp hlt)
        let r : Fin km.1 ↪ Fin E.length := reservoirTrace km.1 coins E.length hkm hEM
        let T : Finset (Fin E.length) := Finset.univ.map r
        let N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ := fun i j ↦
          ((E.length : ℝ) / (km.1 : ℝ)) *
            ((T.filter fun idx ↦
              decide (Dicut.biasBucket Dicut.fjThresholds ht (Dicut.bias E E[idx].1) = i ∧
                Dicut.biasBucket Dicut.fjThresholds ht (Dicut.bias E E[idx].2) = j) = true).card :
              ℝ)
        dicutSnapshotOutput ε E.length N := by
  intro ε' km ht
  have hε' : 0 < ε' := div_pos hε (by norm_num [Dicut.fjBuckets_eq])
  have hkm_le : km.1 ≤ km.2 := (randOrderEstimate_correctness.{0} Dicut.fjThresholds ht hε').2.1
  let A := twoPassDicutDet ε n M coins
  -- Pass 1 invariant.
  have hpass1 : ∀ l : List (Fin n × Fin n), ∀ hlM : l.length ≤ M,
      let st := A.stateFrom A.init l
      st.passIdx = false ∧
      st.pos.val = l.length ∧
      st.buf.1 = l.take km.2 ∧
      st.degs = (fun _ ↦ ((0, 0), (0, 0))) ∧
      (∀ (s : Fin km.1) (hs : s.val < l.length), l.length ≤ km.1 →
        st.res s = some (l[s.val]'hs)) ∧
      (∀ hkl : km.1 ≤ l.length, ∀ s : Fin km.1,
        st.res s = some l[(reservoirTrace km.1 coins l.length hkl hlM s).val]) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨rfl, rfl, by simp [Cslib.Streaming.Algorithm.stateFrom, A, twoPassDicutDet], rfl,
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
        fun hkl s ↦ absurd s.isLt (by simp at hkl; omega)⟩
    | append_singleton l e ih =>
      intro hlM
      have hl_lt : l.length < M := by simp at hlM; omega
      obtain ⟨hp1, hpos, hbuf, hdegs, hres_lt, hres_ge⟩ := ih hl_lt.le
      have hst : A.stateFrom A.init (l ++ [e]) = A.update (A.stateFrom A.init l) e := by
        simp [Cslib.Streaming.Algorithm.stateFrom_append,
          Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
      dsimp only; rw [hst]
      generalize A.stateFrom A.init l = st0 at hp1 hpos hbuf hdegs hres_lt hres_ge ⊢
      have hupd1 : A.update st0 e =
          let buf' : { q : List (Fin n × Fin n) // q.length ≤ km.2 } :=
            if h : st0.buf.1.length < km.2 then ⟨st0.buf.1 ++ [e], by simp; omega⟩ else st0.buf
          let res' : Fin km.1 → Option (Fin n × Fin n) :=
            if hk : st0.pos.val < km.1 then Function.update st0.res ⟨st0.pos.val, hk⟩ (some e)
            else if hm : st0.pos.val < M then
              let j := coins ⟨st0.pos.val, hm⟩
              if hj : j.val < km.1 then Function.update st0.res ⟨j.val, hj⟩ (some e) else st0.res
            else st0.res
          { st0 with pos := capInc M st0.pos, buf := buf', res := res' } := by
        change (if st0.passIdx = false then _ else _) = _; rw [ite_eq_left hp1]
      rw [hupd1]
      refine ⟨hp1, (capInc_val (hpos ▸ hl_lt)).trans (by simp [hpos]), ?_, hdegs, ?_, ?_⟩
      · dsimp only; split_ifs with hlt
        · have hl_m0 : l.length < km.2 := by rw [hbuf] at hlt; simp at hlt; omega
          change st0.buf.1 ++ [e] = _
          rw [hbuf, List.take_of_length_le hl_m0.le,
            List.take_of_length_le (show (l ++ [e]).length ≤ km.2 by simp; omega)]
        · have hl_ge : km.2 ≤ l.length := by rw [hbuf] at hlt; simp at hlt; omega
          rw [hbuf, List.take_append_of_le_length hl_ge]
      · intro s hs hle
        have hlt_k : st0.pos.val < km.1 := by rw [hpos]; simp at hle; omega
        dsimp only; rw [dite_eq_left hlt_k]
        by_cases hse : s.val = l.length
        · have hsf : s = ⟨st0.pos.val, hlt_k⟩ := Fin.ext (hse.trans hpos.symm)
          have hval : Function.update st0.res ⟨st0.pos.val, hlt_k⟩ (some e) s = some e := by
            rw [hsf, Function.update_self]
          rw [hval]; simp [hse]
        · have hs_lt : s.val < l.length := by simp at hs; omega
          have hne : s ≠ ⟨st0.pos.val, hlt_k⟩ := fun h ↦ hse ((congrArg Fin.val h).trans hpos)
          rw [Function.update_of_ne hne, hres_lt s hs_lt (by simp at hle; omega),
            List.getElem_append_left hs_lt]
      · intro hkl s
        have hlen_succ : (l ++ [e]).length = l.length + 1 := by simp
        by_cases heq : km.1 = l.length + 1
        · have hlt_k : st0.pos.val < km.1 := by rw [hpos]; omega
          dsimp only; rw [dite_eq_left hlt_k]
          have htr_val : (reservoirTrace km.1 coins (l ++ [e]).length hkl hlM s).val = s.val := by
            revert hkl hlM; rw [hlen_succ]; intro hkl hlM
            simp only [reservoirTrace, heq, ↓reduceDIte]; rfl
          by_cases hse : s.val = l.length
          · have hsf : s = ⟨st0.pos.val, hlt_k⟩ := Fin.ext (hse.trans hpos.symm)
            have hval : Function.update st0.res ⟨st0.pos.val, hlt_k⟩ (some e) s = some e := by
              rw [hsf, Function.update_self]
            rw [hval]; simp [htr_val, hse]
          · have hs_lt : s.val < l.length := by have := s.isLt; omega
            have hne : s ≠ ⟨st0.pos.val, hlt_k⟩ := fun h ↦ hse ((congrArg Fin.val h).trans hpos)
            rw [Function.update_of_ne hne, hres_lt s hs_lt (by omega)]
            simp [htr_val, List.getElem_append_left hs_lt]
        · have hkl' : km.1 ≤ l.length := by simp at hkl; omega
          have hnot_lt : ¬ st0.pos.val < km.1 := by rw [hpos]; omega
          have hpos_M : st0.pos.val < M := hpos ▸ hl_lt
          have hprev := hres_ge hkl' s
          have hj_val : (coins ⟨st0.pos.val, hpos_M⟩).val = (coins ⟨l.length, hl_lt⟩).val := by
            have hfe : (⟨st0.pos.val, hpos_M⟩ : Fin M) = ⟨l.length, hl_lt⟩ := Fin.ext hpos
            rw [hfe]
          have htr_step : (reservoirTrace km.1 coins (l ++ [e]).length hkl hlM s).val =
              (ProbabilityTheory.reservoirUpdate
                (reservoirTrace km.1 coins l.length hkl' hl_lt.le)
                (coins ⟨l.length, hl_lt⟩) s).val := by
            revert hkl hlM; rw [hlen_succ]; intro hkl hlM; simp [reservoirTrace, heq]
          dsimp only; rw [dite_eq_right hnot_lt, dite_eq_left hpos_M]
          set j := coins ⟨st0.pos.val, hpos_M⟩
          by_cases hj : j.val < km.1
          · have hj' : (coins ⟨l.length, hl_lt⟩).val < km.1 := hj_val ▸ hj
            rw [dite_eq_left hj]
            by_cases hsj : s = ⟨j.val, hj⟩
            · have hsj' : s = ⟨(coins ⟨l.length, hl_lt⟩).val, hj'⟩ :=
                Fin.ext ((congrArg Fin.val hsj).trans hj_val)
              rw [hsj, Function.update_self]
              have htv : (reservoirTrace km.1 coins (l ++ [e]).length hkl hlM ⟨j.val, hj⟩).val =
                  l.length := by
                rw [← hsj, htr_step, ProbabilityTheory.reservoirUpdate_of_lt _ hj', hsj']
                simp
              simp [htv]
            · have hsj' : s ≠ ⟨(coins ⟨l.length, hl_lt⟩).val, hj'⟩ := fun h ↦
                hsj (Fin.ext ((congrArg Fin.val h).trans hj_val.symm))
              have htv : (reservoirTrace km.1 coins (l ++ [e]).length hkl hlM s).val =
                  (reservoirTrace km.1 coins l.length hkl' hl_lt.le s).val := by
                rw [htr_step, ProbabilityTheory.reservoirUpdate_of_lt _ hj']
                simp [hsj']
              rw [Function.update_of_ne hsj, hprev]
              simp [htv, List.getElem_append_left]
          · have hj' : km.1 ≤ (coins ⟨l.length, hl_lt⟩).val := not_lt.mp (hj_val ▸ hj)
            have htv : (reservoirTrace km.1 coins (l ++ [e]).length hkl hlM s).val =
                (reservoirTrace km.1 coins l.length hkl' hl_lt.le s).val := by
              rw [htr_step, ProbabilityTheory.reservoirUpdate_of_ge _ hj']; rfl
            rw [dite_eq_right hj, hprev]
            simp [htv, List.getElem_append_left]
  obtain ⟨hp1, hpos1, hbuf1, hdegs1, _, hres1⟩ := hpass1 E hEM
  let st1 := A.endPass (A.stateFrom A.init E)
  have hst1_eq : st1 =
      { (A.stateFrom A.init E) with
        passIdx := true, totalLen := (A.stateFrom A.init E).pos, pos := 0 } := by
    change (if (A.stateFrom A.init E).passIdx = false then _ else _) = _; rw [ite_eq_left hp1]
  have hst1_pass : st1.passIdx = true := by rw [hst1_eq]
  have hst1_tot : st1.totalLen.val = E.length := by rw [hst1_eq]; exact hpos1
  have hst1_buf : st1.buf.1 = E.take km.2 := by rw [hst1_eq]; exact hbuf1
  have hst1_res : st1.res = (A.stateFrom A.init E).res := by rw [hst1_eq]
  have hst1_degs : st1.degs = fun _ ↦ ((0, 0), (0, 0)) := by rw [hst1_eq]; exact hdegs1
  -- Pass 2 invariant.
  have hpass2 : ∀ l : List (Fin n × Fin n), l.length ≤ M →
      let st := A.stateFrom st1 l
      st.passIdx = true ∧ st.totalLen = st1.totalLen ∧ st.buf = st1.buf ∧ st.res = st1.res ∧
      ∀ (s : Fin km.1) (es : Fin n × Fin n), st1.res s = some es →
        (st.degs s).1.1.val = Dicut.outDeg l es.1 ∧
        (st.degs s).1.2.val = Dicut.inDeg l es.1 ∧
        (st.degs s).2.1.val = Dicut.outDeg l es.2 ∧
        (st.degs s).2.2.val = Dicut.inDeg l es.2 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨hst1_pass, rfl, rfl, rfl, fun s es _ ↦ by
        simp [Cslib.Streaming.Algorithm.stateFrom, hst1_degs,
          Dicut.outDeg_eq_length_filter, Dicut.inDeg_eq_length_filter]⟩
    | append_singleton l e ih =>
      intro hlM
      have hl_lt : l.length < M := by simp at hlM; omega
      obtain ⟨hp2, htot2, hbuf2, hres2, hdeg2⟩ := ih hl_lt.le
      have hst : A.stateFrom st1 (l ++ [e]) = A.update (A.stateFrom st1 l) e := by
        simp [Cslib.Streaming.Algorithm.stateFrom_append,
          Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
      dsimp only; rw [hst]
      generalize A.stateFrom st1 l = st0 at hp2 htot2 hbuf2 hres2 hdeg2 ⊢
      have hupd2 : A.update st0 e =
          { st0 with pos := capInc M st0.pos, degs := fun s ↦
              let prev := st0.degs s
              match st0.res s with
              | none => prev
              | some es =>
                ((if e.1 = es.1 then capInc M prev.1.1 else prev.1.1,
                  if e.2 = es.1 then capInc M prev.1.2 else prev.1.2),
                 (if e.1 = es.2 then capInc M prev.2.1 else prev.2.1,
                  if e.2 = es.2 then capInc M prev.2.2 else prev.2.2)) } := by
        change (if st0.passIdx = false then _ else _) = _; rw [ite_eq_right (by simp [hp2])]
      rw [hupd2]
      refine ⟨hp2, htot2, hbuf2, hres2, fun s es hes ↦ ?_⟩
      obtain ⟨ho1, hi1, ho2, hi2⟩ := hdeg2 s es hes
      have hout_app : ∀ v : Fin n, Dicut.outDeg (l ++ [e]) v =
          Dicut.outDeg l v + if e.1 = v then 1 else 0 := fun v ↦ by
        by_cases hv : e.1 = v <;> simp [Dicut.outDeg_eq_length_filter, hv]
      have hin_app : ∀ v : Fin n, Dicut.inDeg (l ++ [e]) v =
          Dicut.inDeg l v + if e.2 = v then 1 else 0 := fun v ↦ by
        by_cases hv : e.2 = v <;> simp [Dicut.inDeg_eq_length_filter, hv]
      have ho1_lt : (st0.degs s).1.1.val < M :=
        lt_of_le_of_lt ((ho1.trans (Dicut.outDeg_eq_length_filter _ _)) ▸
          List.length_filter_le _ _) hl_lt
      have hi1_lt : (st0.degs s).1.2.val < M :=
        lt_of_le_of_lt ((hi1.trans (Dicut.inDeg_eq_length_filter _ _)) ▸
          List.length_filter_le _ _) hl_lt
      have ho2_lt : (st0.degs s).2.1.val < M :=
        lt_of_le_of_lt ((ho2.trans (Dicut.outDeg_eq_length_filter _ _)) ▸
          List.length_filter_le _ _) hl_lt
      have hi2_lt : (st0.degs s).2.2.val < M :=
        lt_of_le_of_lt ((hi2.trans (Dicut.inDeg_eq_length_filter _ _)) ▸
          List.length_filter_le _ _) hl_lt
      simp only [hres2, hes, hout_app, hin_app]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs
        · exact (capInc_val ho1_lt).trans (congrArg (· + 1) ho1)
        · exact ho1
      · split_ifs
        · exact (capInc_val hi1_lt).trans (congrArg (· + 1) hi1)
        · exact hi1
      · split_ifs
        · exact (capInc_val ho2_lt).trans (congrArg (· + 1) ho2)
        · exact ho2
      · split_ifs
        · exact (capInc_val hi2_lt).trans (congrArg (· + 1) hi2)
        · exact hi2
  obtain ⟨hp2, htot2, hbuf2, _, hdeg2⟩ := hpass2 E hEM
  have hend2 : A.endPass (A.stateFrom st1 E) = A.stateFrom st1 E := by
    change (if (A.stateFrom st1 E).passIdx = false then _ else _) = _
    rw [ite_eq_right (by simp [hp2])]
  have hrun_eq : A.run 2 E = A.output (A.stateFrom st1 E) := by
    simp only [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.passes_succ,
      Cslib.Streaming.MultiPass.passes_zero, Cslib.Streaming.MultiPass.pass]
    exact congrArg A.output hend2
  have htot_val : (A.stateFrom st1 E).totalLen.val = E.length := by rw [htot2, hst1_tot]
  have hbuf_val : (A.stateFrom st1 E).buf.1 = E.take km.2 := by rw [hbuf2, hst1_buf]
  change A.run 2 E = _
  rw [hrun_eq]
  generalize A.stateFrom st1 E = stF at htot_val hbuf_val hdeg2 ⊢
  change (if stF.totalLen.val < km.2 then _ else _) = _
  rw [htot_val, hbuf_val]
  split_ifs with hlt
  · rw [List.take_of_length_le hlt.le]
  · have hkm : km.1 ≤ E.length := hkm_le.trans (not_lt.mp hlt)
    let r := reservoirTrace km.1 coins E.length hkm hEM
    dsimp only; congr 1; funext i j; congr 2
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hres_s : st1.res s = some E[(r s).val] := (congrFun hst1_res s).trans (hres1 hkm s)
    obtain ⟨ho1, hi1, ho2, hi2⟩ := hdeg2 s E[(r s).val] hres_s
    simp [ho1, hi1, ho2, hi2, Dicut.bias_eq_div, r]

/-- **Theorem 2.2 (Two-pass adversarial-ordering algorithm)** (`\label{thm:2pass-alg}`,
`files/02-dicut-alg.tex:10–12, 137–139`): for every `ε > 0` and `c > 0`, there exists a constant
`C > 0` such that for every `n ≥ 2`, there is a genuine two-pass randomized streaming algorithm
using at most `C * log n` bits of space (`Cslib.Streaming.MultiPass.Randomized.SpaceLE 2 M b`) that
on any loopless directed graph `E` on `Fin n` with `|E| ≤ n^c` in *any* adversarial edge order
outputs an `(α_FJ - ε)`-approximation to `val_𝒢` with probability at least `2 / 3`. -/
theorem two_pass_dicut_theorem {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (σ : Type) (ALG : Cslib.Streaming.MultiPass.Randomized σ (Fin n × Fin n) ℝ) (b : ℕ),
        (b : ℝ) ≤ C * Real.log (n : ℝ) ∧
        ALG.SpaceLE 2 ⌊(n : ℝ) ^ c⌋₊ b ∧
        ∀ E : List (Fin n × Fin n), IsLoopless E → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            ((ALG.toOuterMeasure { A | IsDicutApprox (Dicut.fjAlpha -
              ε) E (A.run 2 E) })).toReal := by
  classical
  by_cases hε_big : Dicut.fjAlpha ≤ ε
  · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    let A₀ : Cslib.Streaming.MultiPass Unit (Fin n × Fin n) ℝ :=
      { init := (), update := fun _ _ ↦ (), output := fun _ ↦ 0, endPass := id }
    refine ⟨Unit, PMF.pure A₀, 0, ?_, ?_, fun E _ _ ↦ ?_⟩
    · simp only [CharP.cast_eq_zero, one_mul]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    · intro A hA
      rw [Set.mem_singleton_iff.mp ((PMF.support_pure A₀).subset hA)]
      exact ⟨fun _ ↦ Fin.elim0, fun u _ v _ _ ↦ Subsingleton.elim u v⟩
    · have hok : IsDicutApprox (Dicut.fjAlpha - ε) E (A₀.run 2 E) :=
        ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hok, ↓reduceIte,
        ENNReal.toReal_one]
      norm_num
  push Not at hε_big
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  have hε' : 0 < ε' := div_pos hε (by norm_num [Dicut.fjBuckets_eq])
  let km := randOrderParams Dicut.fjBuckets ε'
  let ht := Dicut.fjThresholds_isBiasThresholds
  let K : ℕ := 1 + (4 * km.1 + 2) * (⌈c⌉₊ + 1) + 3 * (km.1 + km.2)
  refine ⟨(2 * K + 1 : ℝ) / Real.log 2, div_pos (by positivity) (Real.log_pos one_lt_two),
    fun n hn ↦ ?_⟩
  let M : ℕ := ⌊(n : ℝ) ^ c⌋₊
  let b : ℕ := K * Nat.clog 2 n
  let instFBL : Fintype { l : List (Fin n × Fin n) // l.length ≤ km.2 } :=
    Fintype.ofInjective
      (fun (l : { l : List (Fin n × Fin n) // l.length ≤ km.2 }) (i : Fin km.2) ↦ l.1[i.val]?)
      (fun l₁ l₂ hEq ↦ Subtype.ext <| List.ext_getElem? fun i ↦
        if hi : i < km.2 then congrFun hEq ⟨i, hi⟩
        else by
          have := l₁.2; have := l₂.2
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
  let eSt : TwoPassState n km.1 km.2 M ≃
      Bool × Fin (M + 1) × Fin (M + 1) × { l : List (Fin n × Fin n) // l.length ≤ km.2 } ×
        (Fin km.1 → Option (Fin n × Fin n)) ×
        (Fin km.1 → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))) :=
    { toFun := fun s ↦ (s.passIdx, s.pos, s.totalLen, s.buf, s.res, s.degs)
      invFun := fun ⟨p, po, tl, bf, rs, dg⟩ ↦ ⟨p, po, tl, bf, rs, dg⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl }
  let instFTS : Fintype (TwoPassState n km.1 km.2 M) := Fintype.ofEquiv _ eSt.symm
  have hcard_state : Fintype.card (TwoPassState n km.1 km.2 M) ≤ 2 ^ b := by
    have hlog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two (by omega)
    have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog Nat.one_lt_two n
    have hM1 : M + 1 ≤ 2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n) := by
      have hM_le : M ≤ n ^ ⌈c⌉₊ := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
        have hMr : (M : ℝ) ≤ ((n ^ ⌈c⌉₊ : ℕ) : ℝ) := (Nat.floor_le hnn).trans (by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.le_ceil c))
        exact_mod_cast hMr
      calc M + 1 ≤ n ^ ⌈c⌉₊ + n ^ ⌈c⌉₊ :=
            Nat.add_le_add hM_le (Nat.one_le_pow _ _ (by omega))
        _ = 2 * n ^ ⌈c⌉₊ := (two_mul _).symm
        _ ≤ 2 ^ Nat.clog 2 n * (2 ^ Nat.clog 2 n) ^ ⌈c⌉₊ :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_left hn_pow _)
        _ = 2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hn21 : n ^ 2 + 1 ≤ 2 ^ (3 * Nat.clog 2 n) := by
      calc n ^ 2 + 1 ≤ 2 * n ^ 2 := by rw [two_mul]; exact Nat.add_le_add_left (by nlinarith) _
        _ ≤ 2 ^ Nat.clog 2 n * (2 ^ Nat.clog 2 n) ^ 2 :=
            Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_left hn_pow 2)
        _ = 2 ^ (3 * Nat.clog 2 n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hbuf : Fintype.card { l : List (Fin n × Fin n) // l.length ≤ km.2 } ≤
        (n ^ 2 + 1) ^ km.2 := by
      calc Fintype.card { l : List (Fin n × Fin n) // l.length ≤ km.2 }
          ≤ Fintype.card (Fin km.2 → Option (Fin n × Fin n)) :=
            Fintype.card_le_of_injective (fun l i ↦ l.1[i.val]?) fun l₁ l₂ hEq ↦ Subtype.ext <|
              List.ext_getElem? fun i ↦
                if hi : i < km.2 then congrFun hEq ⟨i, hi⟩
                else by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        _ = (n ^ 2 + 1) ^ km.2 := by simp [sq]
    rw [Fintype.card_congr eSt]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    calc 2 * ((M + 1) * ((M + 1) * (Fintype.card { l : List (Fin n × Fin n) // l.length ≤ km.2 } *
            ((n * n + 1) ^ km.1 * ((M + 1) * (M + 1) * ((M + 1) * (M + 1))) ^ km.1))))
        ≤ 2 * ((M + 1) * ((M + 1) * ((n * n + 1) ^ km.2 *
            ((n * n + 1) ^ km.1 * ((M + 1) ^ 4) ^ km.1)))) := by
          have hbuf' : Fintype.card { l : List (Fin n × Fin n) // l.length ≤ km.2 } ≤
              (n * n + 1) ^ km.2 := by simpa only [sq] using hbuf
          have hm4 : (M + 1) * (M + 1) * ((M + 1) * (M + 1)) ≤ (M + 1) ^ 4 :=
            le_of_eq (by ring)
          gcongr
      _ = 2 * (M + 1) ^ (4 * km.1 + 2) * (n ^ 2 + 1) ^ (km.1 + km.2) := by
          simp only [sq, pow_add, pow_mul]; ring
      _ ≤ 2 ^ Nat.clog 2 n * (2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n)) ^ (4 * km.1 + 2) *
            (2 ^ (3 * Nat.clog 2 n)) ^ (km.1 + km.2) := by
          gcongr
          · exact Nat.le_self_pow (by omega) 2
      _ = 2 ^ b := by simp only [b, K, ← pow_mul, ← pow_add]; congr 1; ring
  have hspace : (twoPassDicutAlg ε n M).SpaceLE 2 M b := by
    intro A _
    obtain ⟨enc, henc⟩ := Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset
      (S := A.reachable 2 M) (T := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      (by simpa using hcard_state)
    exact ⟨enc, henc⟩
  have hb_bound : (b : ℝ) ≤ ((2 * K + 1 : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two (by omega)
    have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge ((Nat.clog_le_iff_le_pow Nat.one_lt_two).not.mp (by omega))
    have hlog_lt := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_sub hc_pos, Nat.cast_one] at hlog_lt
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hcl : (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2]; linarith
    push_cast [b]
    calc (K : ℝ) * (Nat.clog 2 n : ℝ)
        ≤ (2 * (K : ℝ) + 1) * (Real.log (n : ℝ) / Real.log 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hcl (Nat.cast_nonneg K),
            div_nonneg (lt_of_lt_of_le hlog2 hlogn).le hlog2.le]
      _ = ((2 * (K : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by ring
  refine ⟨TwoPassState n km.1 km.2 M, twoPassDicutAlg ε n M, b, hb_bound, hspace,
    fun E hE hEM ↦ ?_⟩
  have hlenM : E.length ≤ M := Nat.le_floor hEM
  let setEst (T : Finset (Fin E.length)) : ℝ :=
    dicutSnapshotOutput ε E.length fun i j ↦
      ((E.length : ℝ) / (km.1 : ℝ)) *
        ((T.filter fun idx ↦
          decide (Dicut.biasBucket Dicut.fjThresholds ht (Dicut.bias E E[idx].1) = i ∧
            Dicut.biasBucket Dicut.fjThresholds ht (Dicut.bias E E[idx].2) = j) = true).card : ℝ)
  rw [twoPassDicutAlg, PMF.toOuterMeasure_map_apply]
  by_cases hlt : E.length < km.2
  · have huniv : (twoPassDicutDet ε n M ⁻¹'
        { A | IsDicutApprox (Dicut.fjAlpha - ε) E (A.run 2 E) }) = Set.univ := by
      ext coins
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [twoPassDicutDet_run ε n M coins E hlenM hε, dite_eq_left hlt]
      have hnn : 0 ≤ ε' * (E.length : ℝ) := mul_nonneg hε'.le (Nat.cast_nonneg E.length)
      exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ _ fun i j ↦
        ⟨by linarith, by linarith⟩
    rw [huniv, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]; norm_num
  · -- Exact distributional equality with random-order prefix sampling via Waterman's theorem!
    have hge_m0 : km.2 ≤ E.length := not_lt.mp hlt
    have hkm : km.1 ≤ E.length :=
      (randOrderEstimate_correctness.{0} Dicut.fjThresholds ht hε').2.1.trans hge_m0
    have hlaw_T : (Cslib.Probability.PMF.uniformOfFintype (ReservoirCoins M)).map
        (fun coins ↦ Finset.univ.map (reservoirTrace km.1 coins E.length hkm hlenM)) =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))).map
          (fun π ↦ Finset.univ.image (fun s : Fin km.1 ↦ π (Fin.castLE hkm s))) := by
      have hcomp : (fun coins ↦ Finset.univ.map (reservoirTrace km.1 coins E.length hkm hlenM)) =
          (fun r : Fin km.1 ↪ Fin E.length ↦ Finset.univ.map r) ∘
            (fun coins ↦ reservoirTrace km.1 coins E.length hkm hlenM) := rfl
      rw [hcomp, ← PMF.map_comp, reservoirTrace_law km.1 E.length hkm hlenM,
        ProbabilityTheory.reservoir_eq_uniform_perm_prefix hkm]
      rfl
    let goodT : Set (Finset (Fin E.length)) :=
      { T | IsDicutApprox (Dicut.fjAlpha - ε) E (setEst T) }
    have hpre : (twoPassDicutDet ε n M ⁻¹'
        { A | IsDicutApprox (Dicut.fjAlpha - ε) E (A.run 2 E) }) =
        (fun coins ↦ Finset.univ.map (reservoirTrace km.1 coins E.length hkm hlenM)) ⁻¹' goodT := by
      ext coins
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, goodT, setEst]
      rw [twoPassDicutDet_run ε n M coins E hlenM hε, dite_eq_right hlt]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hlaw_T, PMF.toOuterMeasure_map_apply]
    have hperm_est : ∀ π : Equiv.Perm (Fin E.length),
        setEst (Finset.univ.image fun s : Fin km.1 ↦ π (Fin.castLE hkm s)) =
          dicutSnapshotOutput ε E.length
            (fun i j ↦ randOrderEstimate (permuteList E π) Dicut.fjThresholds ht km.1 i j) :=
      fun π ↦ by
        have hperm := permuteList_perm E π
        dsimp [setEst]; congr 1; funext i j
        rw [randOrderEstimate_eq_mul_subDensityMatrix, length_permuteList]; congr 2
        have hinj : Function.Injective (fun s : Fin km.1 ↦ π (Fin.castLE hkm s)) :=
          π.injective.comp (Fin.castLE_injective hkm)
        have htake : (permuteList E π).take km.1 =
            List.ofFn (fun s : Fin km.1 ↦ E[π (Fin.castLE hkm s)]) :=
          List.ext_getElem (by simp [hkm]) fun r _ _ ↦ by simp
        have hofFn : ∀ (r : ℕ) (g : Fin r → Fin n × Fin n) (p : Fin n × Fin n → Bool),
            ((List.ofFn g).filter p).length =
              (Finset.univ.filter fun s : Fin r ↦ p (g s) = true).card := by
          intro r; induction r with
          | zero => simp
          | succ r ih =>
            intro g p; rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ']
            cases p (g 0) <;> simp [ih, add_comm]
        rw [subDensityMatrix_eq_length_filter, htake, hofFn, Finset.card_filter,
          Finset.card_filter, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [bias_of_perm hperm]
    have hcorr := (randOrderEstimate_correctness Dicut.fjThresholds ht hε').2.2 E hge_m0
    let Dπ := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))
    have hrhs : (Dπ.toOuterMeasure
        ((fun π : Equiv.Perm (Fin E.length) ↦
          Finset.univ.image fun s : Fin km.1 ↦ π (Fin.castLE hkm s)) ⁻¹' goodT)).toReal =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin E.length) ↦
          Finset.univ.image (fun s : Fin km.1 ↦ π (Fin.castLE hkm s)) ∈ goodT),
          (Dπ π).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum fun π _ ↦ by
          rw [Set.indicator_apply]; split_ifs
          · exact Dπ.apply_ne_top π
          · exact ENNReal.zero_ne_top,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Set.indicator_apply]
      change (if Finset.univ.image (fun s : Fin km.1 ↦ π (Fin.castLE hkm s)) ∈ goodT then
        Dπ π else 0).toReal = _
      split_ifs <;> simp
    rw [hrhs]
    refine hcorr.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [goodT, Set.mem_ofPred_eq, hperm_est]
    exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ _ (Finset.mem_filter.mp hπ).2

/-- **Theorem 1.2 (Introduction — two-pass `0.483`-approximation)** (`\label{thm:intro-2-pass}`,
`main.tex:123–125`): for every `c > 0`, there exists an `O(log n)`-space two-pass streaming
algorithm outputting a `0.483`-approximation to `Max-DICUT` on `n`-vertex loopless directed graphs
(`|E| ≤ n^c`) under adversarial edge order with probability at least `2 / 3`. -/
theorem intro_two_pass_dicut {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (σ : Type) (ALG : Cslib.Streaming.MultiPass.Randomized σ (Fin n × Fin n) ℝ) (b : ℕ),
        (b : ℝ) ≤ C * Real.log (n : ℝ) ∧
        ALG.SpaceLE 2 ⌊(n : ℝ) ^ c⌋₊ b ∧
        ∀ E : List (Fin n × Fin n), IsLoopless E → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            ((ALG.toOuterMeasure { A | IsDicutApprox (483 / 1000 : ℝ) E (A.run 2 E) })).toReal := by
  have hε : 0 < Dicut.fjAlpha - (483 / 1000 : ℝ) := sub_pos.mpr Dicut.fjAlpha_mem_Ioo.1
  have hα : Dicut.fjAlpha - (Dicut.fjAlpha - (483 / 1000 : ℝ)) = 483 / 1000 := by ring
  simpa only [hα] using two_pass_dicut_theorem (ε := Dicut.fjAlpha - 483 / 1000) hε hc

end TwoPassAlgorithm

/-! ### Section 2.3: `O(D^{3/2} √n log² n)`-Space Bounded-Degree Algorithm -/

section BoundedDegreeAlgorithm

/-- Maximum total degree condition `∀ v, totalDeg E v ≤ D` (`files/02-dicut-alg.tex:15, 204`). -/
@[expose] def HasMaxDegree {V : Type*} [DecidableEq V] (E : List (V × V)) (D : ℕ) : Prop :=
  ∀ v : V, Dicut.totalDeg E v ≤ D

/-- Constant `C₁(ℓ, ε') = max 2 ⌈4 √5 ℓ / ε'⌉` for Lemma 2.6. -/
def boundedDegConst (ℓ : ℕ) (ε' : ℝ) : ℝ :=
  max 2 ((10 * ((ℓ : ℝ) + 1)) / ε')

/-- Hash threshold `s = ⌊C₁ √(D m̂)⌋` for Algorithm 4 (`\label{alg:bounded-deg-alg}`,
`files/02-dicut-alg.tex:177, 204`). -/
@[expose] def boundedDegThreshold (C₁ : ℝ) (D mHat : ℕ) : ℕ :=
  ⌊C₁ * Real.sqrt ((D * mHat : ℕ) : ℝ)⌋₊

/-- Tracked-vertex capacity `⌊5 s min(n, 4 m̂) / m̂⌋` for Algorithm 4
(`files/02-dicut-alg.tex:190`). -/
def boundedDegVertexCap (n s mHat : ℕ) : ℕ :=
  (5 * s * min n (4 * mHat)) / mHat

/-- Quotient formula for `boundedDegVertexCap n s mHat`. -/
lemma boundedDegVertexCap_eq_div (n s mHat : ℕ) :
    boundedDegVertexCap n s mHat = (5 * s * min n (4 * mHat)) / mHat := by rfl

/-- Output of **Algorithm 4 (`Bounded-Degree-Estimate-M_{𝒢, t}`)** (`\label{alg:bounded-deg-alg}`,
`files/02-dicut-alg.tex:170–199`) on edge stream `E`, hash function `π : Fin n → Fin (2 ^ b)`, and
threshold `s`: returns `none` (`Fail`) if the number `n̂` of sampled non-isolated vertices exceeds
`5 s min(n, 4 m̂) / m̂` or `m ∉ [m̂, 2 m̂)`, and otherwise returns
`some (fun i j ↦ (m̂ / s)² * M_{ℋ ⊆ 𝒢, t}(i, j))` where `ℋ` is the induced subgraph on
`{v | π v < s}`. -/
def boundedDegEstimate {n ℓ : ℕ} (E : List (Fin n × Fin n)) (t : Fin ℓ → ℝ)
    (ht : Dicut.IsBiasThresholds t) (b s : ℕ) (π : Fin n → Fin (2 ^ b)) :
    Option (Fin ℓ → Fin ℓ → ℝ) :=
  let mHat := 2 ^ b
  let m := E.length
  let nHat := (Finset.univ.filter fun v : Fin n ↦
    0 < Dicut.totalDeg E v ∧ (π v).val < s).card
  if boundedDegVertexCap n s mHat < nHat ∨ m < mHat ∨ 2 * mHat ≤ m then
    none
  else
    let H := E.filter fun e ↦ decide ((π e.1).val < s ∧ (π e.2).val < s)
    let p : ℝ := (s : ℝ) / (mHat : ℝ)
    some fun i j ↦ (subDensityMatrix E H t ht i j : ℝ) / (p ^ 2)

/-- Conditional characterization of `boundedDegEstimate E t ht b s π`. -/
lemma boundedDegEstimate_eq_ite {n ℓ : ℕ} (E : List (Fin n × Fin n)) (t : Fin ℓ → ℝ)
    (ht : Dicut.IsBiasThresholds t) (b s : ℕ) (π : Fin n → Fin (2 ^ b)) :
    boundedDegEstimate E t ht b s π =
      if boundedDegVertexCap n s (2 ^ b) <
          (Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg E v ∧ (π v).val < s).card ∨
        E.length < 2 ^ b ∨ 2 * 2 ^ b ≤ E.length then
        none
      else
        some fun i j ↦
          (subDensityMatrix E (E.filter fun e ↦ decide ((π e.1).val < s ∧ (π e.2).val < s))
            t ht i j : ℝ) / (((s : ℝ) / ((2 ^ b : ℕ) : ℝ)) ^ 2) := by rfl

/-- Handshaking identity `∑ v, totalDeg E v = 2 * |E|` for finite directed multigraphs. -/
lemma sum_totalDeg_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V]
    (E : List (V × V)) :
    ∑ v : V, Dicut.totalDeg E v = 2 * E.length := by
  induction E with
  | nil => simp
  | cons e tl ih =>
    have hstep : ∀ v : V, Dicut.totalDeg (e :: tl) v =
        Dicut.totalDeg tl v + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := fun v ↦ by
      simp only [Dicut.totalDeg_eq_add, Dicut.outDeg_cons, Dicut.inDeg_cons]; omega
    simp_rw [hstep, Finset.sum_add_distrib]
    simp [ih]; omega

private lemma length_filter_eq_card_fin {α : Type*} (L : List α) (q : α → Bool) :
    (L.filter q).length = (Finset.univ.filter fun r : Fin L.length ↦ q L[r.val] = true).card := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hc : (Finset.univ.filter fun r : Fin (tl.length + 1) ↦ q (a :: tl)[r.val] = true).card =
        (if q a = true then 1 else 0) +
        (Finset.univ.filter fun r : Fin tl.length ↦ q tl[r.val] = true).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; rfl
    change (List.filter q (a :: tl)).length =
      (Finset.univ.filter fun r : Fin (tl.length + 1) ↦ q (a :: tl)[r.val] = true).card
    rw [List.filter_cons, hc, ← ih]
    cases q a <;> simp [add_comm]

private lemma finite_chebyshev {ι : Type*} [Fintype ι] [Nonempty ι] (Y : ι → ℝ)
    {μ V a : ℝ} (hμ : (∑ ω : ι, Y ω) / (Fintype.card ι : ℝ) = μ)
    (hV : (∑ ω : ι, (Y ω - μ) ^ 2) / (Fintype.card ι : ℝ) ≤ V) (ha : 0 < a) :
    ((Finset.univ.filter fun ω : ι ↦ a ≤ |Y ω - μ|).card : ℝ) / (Fintype.card ι : ℝ) ≤
      V / a ^ 2 := by
  classical
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let bad := Finset.univ.filter fun ω : ι ↦ a ≤ |Y ω - μ|
  have hmarkov : a ^ 2 * (bad.card : ℝ) ≤ ∑ ω : ι, (Y ω - μ) ^ 2 := by
    calc a ^ 2 * (bad.card : ℝ)
        = ∑ _ω ∈ bad, a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ bad, (Y ω - μ) ^ 2 := Finset.sum_le_sum fun ω hω ↦ by
          rw [← sq_abs (Y ω - μ)]
          exact pow_le_pow_left₀ ha.le (Finset.mem_filter.mp hω).2 2
      _ ≤ ∑ ω : ι, (Y ω - μ) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [div_le_div_iff₀ hN (sq_pos_of_pos ha)]
  have hV' := (div_le_iff₀ hN).mp hV
  have _ := hμ
  linarith [mul_comm (bad.card : ℝ) (a ^ 2)]

private lemma boundedDeg_share_card_le {n D : ℕ} (E : List (Fin n × Fin n))
    (hdeg : HasMaxDegree E D) (Eij : Finset (Fin E.length)) (r : Fin E.length) :
    (Eij.filter fun r' ↦
      ¬ (E[r.val].1 ≠ E[r'.val].1 ∧ E[r.val].1 ≠ E[r'.val].2 ∧
        E[r.val].2 ≠ E[r'.val].1 ∧ E[r.val].2 ≠ E[r'.val].2)).card ≤ 2 * D := by
  have hinc : ∀ v : Fin n,
      (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].1 = v).card +
      (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].2 = v).card =
        Dicut.totalDeg E v := fun v ↦ by
    rw [Dicut.totalDeg_eq_add, Dicut.outDeg_eq_length_filter, Dicut.inDeg_eq_length_filter,
      length_filter_eq_card_fin, length_filter_eq_card_fin]
    simp only [decide_eq_true_eq]
  have hsub : (Eij.filter fun r' ↦
      ¬ (E[r.val].1 ≠ E[r'.val].1 ∧ E[r.val].1 ≠ E[r'.val].2 ∧
        E[r.val].2 ≠ E[r'.val].1 ∧ E[r.val].2 ≠ E[r'.val].2)) ⊆
      ((Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].1 = E[r.val].1) ∪
       (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].2 = E[r.val].1)) ∪
      ((Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].1 = E[r.val].2) ∪
       (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].2 = E[r.val].2)) := by
    intro r' hr'
    rw [Finset.mem_filter] at hr'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnot := hr'.2
    push Not at hnot
    by_cases h1 : E[r.val].1 = E[r'.val].1
    · exact Or.inl (Or.inl h1.symm)
    · by_cases h2 : E[r.val].1 = E[r'.val].2
      · exact Or.inl (Or.inr h2.symm)
      · by_cases h3 : E[r.val].2 = E[r'.val].1
        · exact Or.inr (Or.inl h3.symm)
        · exact Or.inr (Or.inr (hnot h1 h2 h3).symm)
  calc (Eij.filter _).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].1 = E[r.val].1).card +
         (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].2 = E[r.val].1).card) +
        ((Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].1 = E[r.val].2).card +
         (Finset.univ.filter fun r' : Fin E.length ↦ E[r'.val].2 = E[r.val].2).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
    _ = Dicut.totalDeg E E[r.val].1 + Dicut.totalDeg E E[r.val].2 := by rw [hinc, hinc]
    _ ≤ D + D := Nat.add_le_add (hdeg _) (hdeg _)
    _ = 2 * D := (two_mul D).symm

private lemma boundedDeg_X_var_le {n D b s : ℕ} {p : ℝ} (hp_pos : 0 < p) {ι : Type*} [Fintype ι]
    [Nonempty ι] (H : ι → Fin n → Fin (2 ^ b)) (E : List (Fin n × Fin n)) (hE : IsLoopless E)
    (hdeg : HasMaxDegree E D) (Eij : Finset (Fin E.length))
    (hpair : ∀ {u v : Fin n}, u ≠ v →
      (∑ ω : ι, (if (H ω u).val < s ∧ (H ω v).val < s then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 2)
    (hquad : ∀ {u₁ v₁ u₂ v₂ : Fin n},
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → u₂ ≠ v₂ →
      (∑ ω : ι, (if ((H ω u₁).val < s ∧ (H ω v₁).val < s) ∧
          ((H ω u₂).val < s ∧ (H ω v₂).val < s) then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 4)
    (hX_mean : (∑ ω : ι,
        (((Eij.filter fun r ↦
            (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s).card : ℕ) : ℝ)) /
      (Fintype.card ι : ℝ) = p ^ 2 * (Eij.card : ℝ)) :
    (∑ ω : ι,
        ((((Eij.filter fun r ↦
            (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s).card : ℕ) : ℝ) -
          p ^ 2 * (Eij.card : ℝ)) ^ 2) / (Fintype.card ι : ℝ) ≤
      2 * (D : ℝ) * (Eij.card : ℝ) * p ^ 2 := by
  classical
  have hNι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let T : ℕ := Eij.card
  let Xfn (ω : ι) : ℝ :=
    ((Eij.filter fun r ↦ (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s).card : ℝ)
  have hsq : ∀ ω : ι, Xfn ω ^ 2 =
      ∑ r ∈ Eij, ∑ r' ∈ Eij,
        if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
          ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s) then (1 : ℝ) else 0 :=
    fun ω ↦ by
      simp only [Xfn, Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases h1 : (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s <;>
        by_cases h2 : (H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s <;>
        simp [h1, h2]
  have hexp : ∀ ω : ι, (Xfn ω - p ^ 2 * (T : ℝ)) ^ 2 =
      Xfn ω ^ 2 - 2 * (p ^ 2 * (T : ℝ)) * Xfn ω + (p ^ 2 * (T : ℝ)) ^ 2 := fun _ ↦ by ring
  have h1 : (∑ ω : ι, (Xfn ω - p ^ 2 * (T : ℝ)) ^ 2) / (Fintype.card ι : ℝ) =
      (∑ ω : ι, Xfn ω ^ 2) / (Fintype.card ι : ℝ) - (p ^ 2 * (T : ℝ)) ^ 2 := by
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      add_div, sub_div, mul_div_assoc, hX_mean, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hNι_pos.ne']
    ring
  have h2 : (∑ ω : ι, Xfn ω ^ 2) / (Fintype.card ι : ℝ) =
      ∑ r ∈ Eij, ∑ r' ∈ Eij,
        (∑ ω : ι, if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
          ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s) then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ) := by
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
  have h3 : (∑ _r ∈ Eij, ∑ _r' ∈ Eij, p ^ 4) = (p ^ 2 * (T : ℝ)) ^ 2 := by
    simp only [Finset.sum_const, show Eij.card = T from rfl, nsmul_eq_mul]; ring
  rw [show (∑ ω : ι, (Xfn ω - p ^ 2 * (T : ℝ)) ^ 2) / (Fintype.card ι : ℝ) =
      ∑ r ∈ Eij, ∑ r' ∈ Eij,
        ((∑ ω : ι, if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
            ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s) then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ) - p ^ 4) by
    rw [h1, h2, ← h3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm]
  have hrow : ∀ r ∈ Eij,
      (∑ r' ∈ Eij,
        ((∑ ω : ι, if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
            ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s) then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ) - p ^ 4)) ≤ 2 * (D : ℝ) * p ^ 2 := fun r _ ↦ by
    let disj (r' : Fin E.length) : Prop :=
      E[r.val].1 ≠ E[r'.val].1 ∧ E[r.val].1 ≠ E[r'.val].2 ∧
        E[r.val].2 ≠ E[r'.val].1 ∧ E[r.val].2 ≠ E[r'.val].2
    rw [← Finset.sum_filter_add_sum_filter_not Eij disj]
    have hdisj0 : ∑ r' ∈ Eij.filter disj,
        ((∑ ω : ι, if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
            ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s) then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ) - p ^ 4) = 0 :=
      Finset.sum_eq_zero fun r' hr' ↦ by
        obtain ⟨d1, d2, d3, d4⟩ := (Finset.mem_filter.mp hr').2
        rw [hquad (hE _ (List.getElem_mem r.isLt)) d1 d2 d3 d4
          (hE _ (List.getElem_mem r'.isLt)), sub_self]
    rw [hdisj0, zero_add]
    calc ∑ r' ∈ Eij.filter (fun r' ↦ ¬ disj r'), _
        ≤ ∑ _r' ∈ Eij.filter (fun r' ↦ ¬ disj r'), p ^ 2 :=
          Finset.sum_le_sum fun r' _ ↦ by
            have hle_p2 : (∑ ω : ι,
                  if ((H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s) ∧
                    ((H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s)
                  then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) ≤ p ^ 2 := by
              rw [← hpair (hE E[r.val] (List.getElem_mem r.isLt))]
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ ?_) hNι_pos.le
              by_cases h1 : (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s <;>
                by_cases h2 : (H ω E[r'.val].1).val < s ∧ (H ω E[r'.val].2).val < s <;>
                simp [h1, h2]
            linarith [pow_nonneg hp_pos.le 4]
      _ = ((Eij.filter fun r' ↦ ¬ disj r').card : ℝ) * p ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * p ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast boundedDeg_share_card_le E hdeg Eij r) (sq_nonneg p)
  calc ∑ r ∈ Eij, _ ≤ ∑ _r ∈ Eij, 2 * (D : ℝ) * p ^ 2 := Finset.sum_le_sum hrow
    _ = 2 * (D : ℝ) * (T : ℝ) * p ^ 2 := by
        rw [Finset.sum_const, show Eij.card = T from rfl, nsmul_eq_mul]; ring

private lemma boundedDeg_badEntry_prob_le {ℓ n D b s : ℕ} {t : Fin ℓ → ℝ}
    (ht : Dicut.IsBiasThresholds t) {ε' C₁ p : ℝ} (hε' : 0 < ε') (hC₁_pos : 0 < C₁)
    (hp_pos : 0 < p) {ι : Type*} [Fintype ι] [Nonempty ι] (H : ι → Fin n → Fin (2 ^ b))
    (E : List (Fin n × Fin n)) (hE : IsLoopless E) (hdeg : HasMaxDegree E D)
    (hm_pos : 0 < E.length) (hD_pos : 0 < D) (hm_lo : 2 ^ b ≤ E.length)
    (hp_eq : p = (s : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hs_lo : (1 / 2 : ℝ) * C₁ * Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) ≤ (s : ℝ))
    (hpair : ∀ {u v : Fin n}, u ≠ v →
      (∑ ω : ι, (if (H ω u).val < s ∧ (H ω v).val < s then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 2)
    (hquad : ∀ {u₁ v₁ u₂ v₂ : Fin n},
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → u₂ ≠ v₂ →
      (∑ ω : ι, (if ((H ω u₁).val < s ∧ (H ω v₁).val < s) ∧
          ((H ω u₂).val < s ∧ (H ω v₂).val < s) then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 4)
    (i j : Fin ℓ) :
    ((Finset.univ.filter fun ω : ι ↦
        let Hsub := E.filter fun e ↦ decide ((H ω e.1).val < s ∧ (H ω e.2).val < s)
        ε' * p ^ 2 * (E.length : ℝ) <
          |(subDensityMatrix E Hsub t ht i j : ℝ) -
            p ^ 2 * (Dicut.densityMatrix E t ht i j : ℝ)|).card : ℝ) /
      (Fintype.card ι : ℝ) ≤ 8 / (ε' ^ 2 * C₁ ^ 2) := by
  classical
  have hNι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let mHat : ℕ := 2 ^ b
  let m : ℕ := E.length
  let Eij : Finset (Fin E.length) := Finset.univ.filter fun r : Fin E.length ↦
    Dicut.biasBucket t ht (Dicut.bias E E[r.val].1) = i ∧
    Dicut.biasBucket t ht (Dicut.bias E E[r.val].2) = j
  let T : ℕ := Eij.card
  have hT_dm : T = Dicut.densityMatrix E t ht i j := by
    rw [Dicut.densityMatrix_eq_length_filter, length_filter_eq_card_fin]
    simp only [decide_eq_true_eq, T, Eij]
  let Xfn (ω : ι) : ℝ :=
    ((Eij.filter fun r ↦ (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s).card : ℝ)
  have hX_eq : ∀ ω : ι,
      (subDensityMatrix E (E.filter fun e ↦ decide ((H ω e.1).val < s ∧ (H ω e.2).val < s))
        t ht i j : ℝ) = Xfn ω := fun ω ↦ by
    congr 1
    rw [subDensityMatrix_eq_length_filter, List.filter_filter, length_filter_eq_card_fin]
    exact congrArg Finset.card (by ext r; simp [Eij, and_comm])
  have hX_mean : (∑ ω : ι, Xfn ω) / (Fintype.card ι : ℝ) = p ^ 2 * (T : ℝ) := by
    simp only [Xfn, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ r ∈ Eij,
        (∑ ω : ι,
          ((if (H ω E[r.val].1).val < s ∧ (H ω E[r.val].2).val < s then 1 else 0 : ℕ) : ℝ)) /
          (Fintype.card ι : ℝ) = p ^ 2 := fun r _ ↦ by
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact hpair (hE E[r.val] (List.getElem_mem r.isLt))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hX_var : (∑ ω : ι, (Xfn ω - p ^ 2 * (T : ℝ)) ^ 2) / (Fintype.card ι : ℝ) ≤
      2 * (D : ℝ) * (T : ℝ) * p ^ 2 :=
    boundedDeg_X_var_le hp_pos H E hE hdeg Eij hpair hquad hX_mean
  let bad := Finset.univ.filter fun ω : ι ↦
    let Hsub := E.filter fun e ↦ decide ((H ω e.1).val < s ∧ (H ω e.2).val < s)
    ε' * p ^ 2 * (m : ℝ) <
      |(subDensityMatrix E Hsub t ht i j : ℝ) - p ^ 2 * (Dicut.densityMatrix E t ht i j : ℝ)|
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have ha_pos : 0 < ε' * p ^ 2 * (m : ℝ) := by positivity
  have hsub : bad ⊆ Finset.univ.filter
      (fun ω : ι ↦ ε' * p ^ 2 * (m : ℝ) ≤ |Xfn ω - p ^ 2 * (T : ℝ)|) := fun ω hω ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hω).2
    rw [← hX_eq ω, hT_dm]; exact h.le
  have hmHr : (0 : ℝ) < mHat := Nat.cast_pos.mpr (pow_pos (zero_lt_two' ℕ) b)
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hp2_lo : (1 / 4 : ℝ) * C₁ ^ 2 * ((D : ℝ) / (mHat : ℝ)) ≤ p ^ 2 := by
    rw [hp_eq, show ((2 ^ b : ℕ) : ℝ) = (mHat : ℝ) from rfl, div_pow, le_div_iff₀ (by positivity)]
    have hsq := mul_le_mul hs_lo hs_lo (by positivity) (by positivity)
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul,
      show ((2 ^ b : ℕ) : ℝ) = (mHat : ℝ) from rfl] at hsq
    calc (1 / 4 : ℝ) * C₁ ^ 2 * ((D : ℝ) / (mHat : ℝ)) * (mHat : ℝ) ^ 2
        = ((1 / 2 : ℝ) * C₁) ^ 2 * ((D : ℝ) * (mHat : ℝ)) := by field_simp [hmHr.ne']; ring
      _ ≤ (s : ℝ) ^ 2 := hsq
  have hTm : (T : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [m])
  have hmHat_m : (mHat : ℝ) ≤ m := by exact_mod_cast hm_lo
  calc (bad.card : ℝ) / (Fintype.card ι : ℝ)
      ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hNι_pos.le
    _ ≤ (2 * (D : ℝ) * (T : ℝ) * p ^ 2) / (ε' * p ^ 2 * (m : ℝ)) ^ 2 :=
        finite_chebyshev Xfn hX_mean hX_var ha_pos
    _ = (2 * (D : ℝ) * (T : ℝ)) / (ε' ^ 2 * p ^ 2 * (m : ℝ) ^ 2) := by
        field_simp [hp_pos.ne', hε'.ne', hm_r.ne']
    _ ≤ (2 * (D : ℝ) * (T : ℝ)) /
          (ε' ^ 2 * ((1 / 4 : ℝ) * C₁ ^ 2 * ((D : ℝ) / (mHat : ℝ))) * (m : ℝ) ^ 2) := by
        by_cases hT0 : T = 0
        · simp only [hT0, CharP.cast_eq_zero, mul_zero, zero_div, le_refl]
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_lo (sq_nonneg ε'))
              (sq_nonneg _))
    _ = (8 * (T : ℝ) * (mHat : ℝ)) / (ε' ^ 2 * C₁ ^ 2 * (m : ℝ) ^ 2) := by
        field_simp [hDr.ne', hmHr.ne', hε'.ne', hC₁_pos.ne', hm_r.ne']; ring
    _ ≤ (8 * (m : ℝ) ^ 2) / (ε' ^ 2 * C₁ ^ 2 * (m : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) T]) (by positivity)
    _ = 8 / (ε' ^ 2 * C₁ ^ 2) := by
        field_simp [hm_r.ne', hε'.ne', hC₁_pos.ne']

/-- **Lemma 2.6** (`\label{lemma:bounded-deg-alg-correctness}`, `files/02-dicut-alg.tex:203–226`):
for every admissible bias threshold vector `t : Fin ℓ → ℝ` and `ε' > 0`, letting
`C₁ = boundedDegConst ℓ ε' > 0`, for any `4`-wise independent hash family
`H : ι → Fin n → Fin (2 ^ b)`, loopless directed graph `E` on `Fin n` with max degree `≤ D`,
`m = |E| ≥ 2 C₁² D`, and `2 ^ b ≤ m < 2 * 2 ^ b`, with probability at least `2 / 3` over a uniform
seed `ω : ι`, Algorithm 4 does not output `Fail` and returns `N` within `± ε' m` of `M_{𝒢, t}` in
every entry. -/
theorem boundedDegEstimate_correctness {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t)
    {ε' : ℝ} (hε' : 0 < ε') :
    let C₁ : ℝ := boundedDegConst ℓ ε'
    0 < C₁ ∧
      ∀ {n D b : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
        (H : ι → Fin n → Fin (2 ^ b)),
        Cslib.Probability.IsKWiseIndependentHash 4 H →
        ∀ E : List (Fin n × Fin n),
          IsLoopless E → HasMaxDegree E D →
          2 * C₁ ^ 2 * (D : ℝ) ≤ (E.length : ℝ) →
          2 ^ b ≤ E.length → E.length < 2 * 2 ^ b →
          (2 / 3 : ℝ) ≤
            ((Finset.univ.filter fun ω : ι ↦
              ∃ N : Fin ℓ → Fin ℓ → ℝ,
                boundedDegEstimate E t ht b (boundedDegThreshold C₁ D (2 ^ b)) (H ω) = some N ∧
                ∀ i j : Fin ℓ,
                  (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (E.length : ℝ) ≤ N i j ∧
                  N i j ≤ (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (E.length : ℝ)).card : ℝ) /
              (Fintype.card ι : ℝ) := by
  classical
  intro C₁
  have hC₁_ge2 : 2 ≤ C₁ := le_max_left 2 _
  have hC₁_eps : (10 * ((ℓ : ℝ) + 1)) / ε' ≤ C₁ := le_max_right 2 _
  refine ⟨by linarith, ?_⟩
  intro n D b ι _ _ Hfam hH4 E hE hdeg hm_ge hm_lo hm_hi
  have hm_pos : 0 < E.length := lt_of_lt_of_le (pow_pos (zero_lt_two' ℕ) b) hm_lo
  have hD_pos : 0 < D := by
    by_contra hD0
    have h0 : D = 0 := by omega
    have hsum := sum_totalDeg_eq_two_mul_length E
    have hz : ∑ v : Fin n, Dicut.totalDeg E v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero ((hdeg v).trans_eq h0)
    omega
  have hmHat_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have hmHat_gt : C₁ ^ 2 * (D : ℝ) < ((2 ^ b : ℕ) : ℝ) := by
    have hhi : (E.length : ℝ) < 2 * ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hm_hi
    linarith
  let s : ℕ := boundedDegThreshold C₁ D (2 ^ b)
  have hraw_ge2 : 2 ≤ C₁ * Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) := by
    have hDm : (1 : ℝ) ≤ ((D * 2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hD_pos (pow_pos (zero_lt_two' ℕ) b)
    have hsq : 1 ≤ Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDm
    nlinarith
  have hraw_lt : C₁ * Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) < ((2 ^ b : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ C₁), ← Real.sqrt_mul (sq_nonneg C₁),
      ← Real.sqrt_sq hmHat_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [Nat.cast_mul]
    nlinarith [mul_lt_mul_of_pos_right hmHat_gt hmHat_pos]
  have hs_le : s ≤ 2 ^ b := by
    have h : (s : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := (Nat.floor_le (by positivity)).trans hraw_lt.le
    exact_mod_cast h
  have hs_lo : (1 / 2 : ℝ) * C₁ * Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) ≤ (s : ℝ) := by
    have hgt : C₁ * Real.sqrt ((D * 2 ^ b : ℕ) : ℝ) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hs_pos : 0 < s := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast h1
  let Aset : Finset (Fin (2 ^ b)) := Finset.univ.filter fun y : Fin (2 ^ b) ↦ y.val < s
  have hA_card : Aset.card = s := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr
      { toFun := fun y : {y : Fin (2 ^ b) // y.val < s} ↦ (⟨y.1.val, y.2⟩ : Fin s)
        invFun := fun i : Fin s ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hs_le⟩, i.isLt⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }).trans (Fintype.card_fin s)
  let p : ℝ := (s : ℝ) / ((2 ^ b : ℕ) : ℝ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hs_pos) hmHat_pos
  have hNι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmarg : ∀ u : Fin n,
      (∑ ω : ι, (if (Hfam ω u).val < s then (1 : ℝ) else 0)) / (Fintype.card ι : ℝ) = p :=
    fun u ↦ by
      have h := BinaryGaloisHash.marginal_mem_prob hH4 (by omega) u Aset
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, hA_card, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat] at h
      simp only [Finset.sum_boole, p, Nat.cast_pow, Nat.cast_ofNat]; exact h
  have hpair : ∀ {u v : Fin n}, u ≠ v →
      (∑ ω : ι, (if (Hfam ω u).val < s ∧ (Hfam ω v).val < s then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 2 := fun {u v} huv ↦ by
    have h := BinaryGaloisHash.pair_mem_prob hH4 (by omega) huv Aset Aset
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, hA_card, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at h
    simp only [Finset.sum_boole, sq, p, Nat.cast_pow, Nat.cast_ofNat]; exact h
  have hquad : ∀ {u₁ v₁ u₂ v₂ : Fin n},
      u₁ ≠ v₁ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → u₂ ≠ v₂ →
      (∑ ω : ι, (if ((Hfam ω u₁).val < s ∧ (Hfam ω v₁).val < s) ∧
          ((Hfam ω u₂).val < s ∧ (Hfam ω v₂).val < s) then (1 : ℝ) else 0)) /
        (Fintype.card ι : ℝ) = p ^ 4 := fun {u₁ v₁ u₂ v₂} h12 h13 h14 h23 h24 h34 ↦ by
    have h := BinaryGaloisHash.quad_mem_prob hH4 le_rfl h12 h13 h14 h23 h24 h34 Aset Aset Aset Aset
    have hcond : ∀ ω : ι,
        (((Hfam ω u₁).val < s ∧ (Hfam ω v₁).val < s) ∧
          ((Hfam ω u₂).val < s ∧ (Hfam ω v₂).val < s)) ↔
        (Hfam ω u₁ ∈ Aset ∧ Hfam ω v₁ ∈ Aset ∧ Hfam ω u₂ ∈ Aset ∧ Hfam ω v₂ ∈ Aset) := fun ω ↦ by
      simp [Aset, and_assoc]
    simp_rw [hcond, Finset.sum_boole]
    rw [h, hA_card, Fintype.card_fin]; dsimp only [p]; push_cast; ring
  let mHat : ℕ := 2 ^ b
  let m : ℕ := E.length
  let H := Hfam
  have hmHat_eq : ((2 ^ b : ℕ) : ℝ) = (mHat : ℝ) := rfl
  -- Step 1: Bound the vertex-cap failure event `boundedDegVertexCap n s mHat < nHat` by `1 / 10`.
  let Svert : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg E v
  have hS_le : Svert.card ≤ min n (4 * mHat) := by
    refine le_min ((Finset.card_filter_le _ _).trans_eq (by simp)) ?_
    have h2m : Svert.card ≤ 2 * m := by
      calc Svert.card = ∑ _v ∈ Svert, 1 := by simp
        _ ≤ ∑ v ∈ Svert, Dicut.totalDeg E v :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin n, Dicut.totalDeg E v :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * m := sum_totalDeg_eq_two_mul_length E
    omega
  have hS_ge : (2 * (m : ℝ)) / (D : ℝ) ≤ (Svert.card : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hD_pos)]
    have hnat : 2 * m ≤ Svert.card * D := by
      rw [← sum_totalDeg_eq_two_mul_length E]
      calc ∑ v : Fin n, Dicut.totalDeg E v
          = ∑ v ∈ Svert, Dicut.totalDeg E v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
            simp only [Svert, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
              Nat.le_zero] at hv
            exact hv
        _ ≤ ∑ _v ∈ Svert, D := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = Svert.card * D := by simp
    exact_mod_cast hnat
  have hpS_ge1 : 1 ≤ p * (Svert.card : ℝ) := by
    have hmHr : (0 : ℝ) < mHat := hmHat_eq ▸ hmHat_pos
    have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    have hp_lo : (1 / 2 : ℝ) * C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) ≤ p := by
      change _ ≤ (s : ℝ) / (mHat : ℝ)
      rw [le_div_iff₀ hmHr]
      have hmul_sq : Real.sqrt ((D : ℝ) / (mHat : ℝ)) * (mHat : ℝ) =
          Real.sqrt ((D * mHat : ℕ) : ℝ) := by
        calc Real.sqrt ((D : ℝ) / (mHat : ℝ)) * (mHat : ℝ)
            = Real.sqrt ((D : ℝ) / (mHat : ℝ)) * Real.sqrt ((mHat : ℝ) ^ 2) := by
              rw [Real.sqrt_sq hmHr.le]
          _ = Real.sqrt (((D : ℝ) / (mHat : ℝ)) * (mHat : ℝ) ^ 2) :=
              (Real.sqrt_mul (div_nonneg hD_real.le hmHr.le) _).symm
          _ = Real.sqrt ((D * mHat : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; congr 1; field_simp [hmHr.ne']
      calc (1 / 2 : ℝ) * C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) * (mHat : ℝ)
          = (1 / 2 : ℝ) * C₁ * Real.sqrt ((D * mHat : ℕ) : ℝ) := by
            rw [mul_assoc ((1 / 2 : ℝ) * C₁), hmul_sq]
        _ ≤ (s : ℝ) := hs_lo
    have hprod := mul_le_mul hp_lo hS_ge (by positivity) (by positivity)
    have hrad : (1 : ℝ) ≤ C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) * ((m : ℝ) / (D : ℝ)) := by
      let qv := C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) * ((m : ℝ) / (D : ℝ))
      have hqv_nn : 0 ≤ qv :=
        mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
      have hm_ge_mHat : (mHat : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
      have hsq_lhs : 1 ≤ qv ^ 2 := by
        have hqv2 : qv ^ 2 = (C₁ ^ 2 * (m : ℝ) ^ 2) / ((mHat : ℝ) * (D : ℝ)) := by
          dsimp only [qv]
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hD_real.le hmHr.le)]
          field_simp [hmHr.ne', hD_real.ne']
        rw [hqv2, one_le_div (by positivity)]
        have hm_ge' : 2 * C₁ ^ 2 * (D : ℝ) ≤ (m : ℝ) := hm_ge
        calc (mHat : ℝ) * (D : ℝ)
            ≤ (m : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hm_ge_mHat hD_real.le
          _ ≤ (1 / 2 : ℝ) * (2 * C₁ ^ 2 * (D : ℝ) * (m : ℝ)) := by
              have hC1sq : 4 ≤ C₁ ^ 2 := by nlinarith
              nlinarith [mul_pos (Nat.cast_pos.mpr hm_pos : (0 : ℝ) < m) hD_real]
          _ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
              (by simpa only [sq] using mul_le_mul_of_nonneg_right hm_ge' (Nat.cast_nonneg m))
              (by norm_num)
          _ ≤ C₁ ^ 2 * (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      change (1 : ℝ) ≤ qv
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm, ← Real.sqrt_sq hqv_nn]
      exact Real.sqrt_le_sqrt hsq_lhs
    have heq_p : (1 / 2 : ℝ) * C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) *
        (2 * (m : ℝ) / (D : ℝ)) =
        C₁ * Real.sqrt ((D : ℝ) / (mHat : ℝ)) * ((m : ℝ) / (D : ℝ)) := by ring
    rw [heq_p] at hprod
    exact hrad.trans hprod
  let Yfn (ω : ι) : ℝ :=
    ((Svert.filter fun v ↦ (H ω v).val < s).card : ℝ)
  have hY_mean : (∑ ω : ι, Yfn ω) / (Fintype.card ι : ℝ) = p * (Svert.card : ℝ) := by
    simp only [Yfn, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    dsimp only [H]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hmarg]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hY_var : (∑ ω : ι, (Yfn ω - p * (Svert.card : ℝ)) ^ 2) / (Fintype.card ι : ℝ) ≤
      p * (Svert.card : ℝ) := by
    have hexp2 : (∑ ω : ι, Yfn ω ^ 2) / (Fintype.card ι : ℝ) =
        p * (Svert.card : ℝ) + ((Svert.card : ℝ) ^ 2 - (Svert.card : ℝ)) * p ^ 2 := by
      have hsq_expand : ∀ ω : ι, Yfn ω ^ 2 =
          ∑ u ∈ Svert, ∑ v ∈ Svert,
            if (H ω u).val < s ∧ (H ω v).val < s then (1 : ℝ) else 0 := fun ω ↦ by
        simp only [Yfn, Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hu : (H ω u).val < s <;> by_cases hv : (H ω v).val < s <;> simp [hu, hv]
      simp_rw [hsq_expand]
      rw [Finset.sum_comm, Finset.sum_div]
      have hinner : ∀ u ∈ Svert,
          (∑ ω : ι, ∑ v ∈ Svert,
            if (H ω u).val < s ∧ (H ω v).val < s then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) =
          p + ((Svert.card : ℝ) - 1) * p ^ 2 := fun u hu ↦ by
        rw [Finset.sum_comm, Finset.sum_div, ← Finset.add_sum_erase _ _ hu]
        have hdiag : (∑ ω : ι, if (H ω u).val < s ∧ (H ω u).val < s then (1 : ℝ) else 0) /
            (Fintype.card ι : ℝ) = p := by simpa using hmarg u
        have hoff : ∀ v ∈ Svert.erase u,
            (∑ ω : ι, if (H ω u).val < s ∧ (H ω v).val < s then (1 : ℝ) else 0) /
              (Fintype.card ι : ℝ) = p ^ 2 := fun v hv ↦
          hpair (Finset.ne_of_mem_erase hv).symm
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
    have hvar_id : (∑ ω : ι, (Yfn ω - p * (Svert.card : ℝ)) ^ 2) / (Fintype.card ι : ℝ) =
        (∑ ω : ι, Yfn ω ^ 2) / (Fintype.card ι : ℝ) - (p * (Svert.card : ℝ)) ^ 2 := by
      have hexp : ∀ ω : ι, (Yfn ω - p * (Svert.card : ℝ)) ^ 2 =
          Yfn ω ^ 2 - 2 * (p * (Svert.card : ℝ)) * Yfn ω + (p * (Svert.card : ℝ)) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
        mul_div_assoc, hY_mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hNι_pos.ne']
      ring
    rw [hvar_id, hexp2]
    have hnn : 0 ≤ p ^ 2 * (Svert.card : ℝ) := mul_nonneg (sq_nonneg p) (Nat.cast_nonneg _)
    linarith
  let failVert := Finset.univ.filter fun ω : ι ↦
    boundedDegVertexCap n s mHat <
      (Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg E v ∧ (H ω v).val < s).card
  have hfailVert_le : (failVert.card : ℝ) / (Fintype.card ι : ℝ) ≤ 1 / 10 := by
    have ha_pos : 0 < Real.sqrt (10 * (p * (Svert.card : ℝ))) :=
      Real.sqrt_pos.mpr (by linarith)
    have hsub : failVert ⊆ Finset.univ.filter
        (fun ω : ι ↦ Real.sqrt (10 * (p * (Svert.card : ℝ))) ≤ |Yfn ω - p * (Svert.card : ℝ)|) := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hgt_nat : boundedDegVertexCap n s mHat + 1 ≤
          (Svert.filter fun v ↦ (H ω v).val < s).card := by
        have h := (Finset.mem_filter.mp hω).2
        have hfeq : (Finset.univ.filter fun v : Fin n ↦
            0 < Dicut.totalDeg E v ∧ (H ω v).val < s) =
            Svert.filter (fun v ↦ (H ω v).val < s) := by ext v; simp [Svert]
        rw [hfeq] at h; omega
      have hcap_gt : 5 * p * (Svert.card : ℝ) < (boundedDegVertexCap n s mHat + 1 : ℕ) := by
        have hdiv : (5 * (s : ℝ) * (min n (4 * mHat) : ℝ)) / (mHat : ℝ) <
            (boundedDegVertexCap n s mHat : ℝ) + 1 := by
          dsimp [boundedDegVertexCap]
          have hmH : (0 : ℝ) < mHat := by positivity
          rw [div_lt_iff₀ hmH]
          have hmod := Nat.div_add_mod (5 * s * min n (4 * mHat)) mHat
          have hlt_m := Nat.mod_lt (5 * s * min n (4 * mHat)) (pow_pos (zero_lt_two' ℕ) b)
          have hr : (mHat : ℝ) * ((5 * s * min n (4 * mHat) / mHat : ℕ) : ℝ) +
              ((5 * s * min n (4 * mHat) % mHat : ℕ) : ℝ) =
              5 * (s : ℝ) * (min n (4 * mHat) : ℝ) := by exact_mod_cast hmod
          have hlt_r : ((5 * s * min n (4 * mHat) % mHat : ℕ) : ℝ) < mHat := by
            exact_mod_cast hlt_m
          linarith
        have h5 : 5 * p * (Svert.card : ℝ) ≤
            (5 * (s : ℝ) * (min n (4 * mHat) : ℝ)) / (mHat : ℝ) := by
          have hSr : (Svert.card : ℝ) ≤ (min n (4 * mHat) : ℝ) := by exact_mod_cast hS_le
          calc 5 * p * (Svert.card : ℝ)
              = (5 * (s : ℝ) * (Svert.card : ℝ)) / (mHat : ℝ) := by dsimp only [p]; ring
            _ ≤ (5 * (s : ℝ) * (min n (4 * mHat) : ℝ)) / (mHat : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hSr (by positivity)) (by positivity)
        push_cast; linarith
      have hgt_r : ((boundedDegVertexCap n s mHat + 1 : ℕ) : ℝ) ≤ Yfn ω := by
        dsimp only [Yfn]; exact_mod_cast hgt_nat
      have hY_gt : 5 * p * (Svert.card : ℝ) < Yfn ω := hcap_gt.trans_le hgt_r
      have hsq_le : Real.sqrt (10 * (p * (Svert.card : ℝ))) ≤ 4 * (p * (Svert.card : ℝ)) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * (p * (Svert.card : ℝ)))]
        exact Real.sqrt_le_sqrt (by nlinarith)
      exact hsq_le.trans ((by linarith : 4 * (p * (Svert.card : ℝ)) ≤
        Yfn ω - p * (Svert.card : ℝ)).trans (le_abs_self _))
    calc (failVert.card : ℝ) / (Fintype.card ι : ℝ)
        ≤ ((Finset.univ.filter _).card : ℝ) / (Fintype.card ι : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hNι_pos.le
      _ ≤ (p * (Svert.card : ℝ)) / Real.sqrt (10 * (p * (Svert.card : ℝ))) ^ 2 :=
          finite_chebyshev Yfn hY_mean hY_var ha_pos
      _ = 1 / 10 := by
          rw [Real.sq_sqrt (by linarith), div_eq_div_iff (by linarith) (by norm_num)]
          linarith
  -- Step 2: For each `(i, j) : Fin ℓ × Fin ℓ`, bound entry estimation error by Chebyshev + 4-wise.
  let badEntry (i j : Fin ℓ) : Finset ι :=
    Finset.univ.filter fun ω : ι ↦
      let Hsub := E.filter fun e ↦ decide ((H ω e.1).val < s ∧ (H ω e.2).val < s)
      ε' * p ^ 2 * (m : ℝ) <
        |(subDensityMatrix E Hsub t ht i j : ℝ) - p ^ 2 * (Dicut.densityMatrix E t ht i j : ℝ)|
  have hbadEntry_le : ∀ i j : Fin ℓ,
      ((badEntry i j).card : ℝ) / (Fintype.card ι : ℝ) ≤
        8 / (ε' ^ 2 * C₁ ^ 2) :=
    boundedDeg_badEntry_prob_le ht hε' (by linarith) hp_pos Hfam E hE hdeg hm_pos hD_pos hm_lo
      rfl hs_lo hpair hquad
  -- Step 3: Union bound over `failVert` (`≤ 1/10`) and all `ℓ²` pairs `badEntry i j` (`≤ 8/100`).
  let goodΩ := Finset.univ.filter fun ω : ι ↦
    ∃ N : Fin ℓ → Fin ℓ → ℝ,
      boundedDegEstimate E t ht b s (H ω) = some N ∧
      ∀ i j : Fin ℓ,
        (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤ N i j ∧
        N i j ≤ (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (m : ℝ)
  have hcomp_sub : Finset.univ \ goodΩ ⊆
      failVert ∪ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).biUnion (fun q ↦ badEntry q.1 q.2) := by
    intro ω hω
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, goodΩ, Finset.mem_filter,
      Finset.mem_union, Finset.mem_biUnion] at hω ⊢
    by_cases hfv : ω ∈ failVert
    · exact Or.inl hfv
    · right
      have hnofail : ¬ (boundedDegVertexCap n s mHat <
          (Finset.univ.filter fun v : Fin n ↦ 0 < Dicut.totalDeg E v ∧ (H ω v).val < s).card ∨
          m < mHat ∨ 2 * mHat ≤ m) := by
        simp only [failVert, Finset.mem_filter, Finset.mem_univ, true_and] at hfv
        omega
      have hest : ∃ N, boundedDegEstimate E t ht b s (H ω) = some N := by
        dsimp [boundedDegEstimate]; rw [ite_eq_right hnofail]; exact ⟨_, rfl⟩
      obtain ⟨N, hN_eq⟩ := hest
      have hnot_all : ¬ ∀ i j : Fin ℓ,
          (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤ N i j ∧
          N i j ≤ (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (m : ℝ) := fun hall ↦
        hω ⟨N, hN_eq, hall⟩
      push Not at hnot_all
      obtain ⟨i, j, hij⟩ := hnot_all
      have hN_val : N i j =
          (subDensityMatrix E (E.filter fun e ↦ decide ((H ω e.1).val < s ∧ (H ω e.2).val < s))
            t ht i j : ℝ) / p ^ 2 := by
        dsimp [boundedDegEstimate] at hN_eq
        rw [ite_eq_right hnofail, Option.some.injEq] at hN_eq
        exact congrFun (congrFun hN_eq.symm i) j
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only
      rw [lt_abs]
      by_cases hlo : (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤ N i j
      · have hhi := hij hlo
        rw [hN_val, lt_div_iff₀ (sq_pos_of_pos hp_pos)] at hhi
        left; linarith
      · push Not at hlo
        rw [hN_val, div_lt_iff₀ (sq_pos_of_pos hp_pos)] at hlo
        right; linarith
  have hbad_prob : ((Finset.univ \ goodΩ).card : ℝ) / (Fintype.card ι : ℝ) ≤ 1 / 5 := by
    have hcard_u : ((Finset.univ \ goodΩ).card : ℝ) ≤
        (failVert.card : ℝ) + ∑ q : Fin ℓ × Fin ℓ, ((badEntry q.1 q.2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcomp_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_e : ((ℓ : ℝ) ^ 2) * (8 / (ε' ^ 2 * C₁ ^ 2)) ≤ 1 / 10 := by
      have h1 : 10 * ((ℓ : ℝ) + 1) ≤ ε' * C₁ := by
        linarith [(div_le_iff₀ hε').mp hC₁_eps]
      have heC : 100 * ((ℓ : ℝ) + 1) ^ 2 ≤ ε' ^ 2 * C₁ ^ 2 := by
        calc 100 * ((ℓ : ℝ) + 1) ^ 2
            = (10 * ((ℓ : ℝ) + 1)) * (10 * ((ℓ : ℝ) + 1)) := by ring
          _ ≤ (ε' * C₁) * (ε' * C₁) :=
              mul_le_mul h1 h1 (by positivity) (mul_nonneg hε'.le (by linarith))
          _ = ε' ^ 2 * C₁ ^ 2 := by ring
      have h80 : 80 * (ℓ : ℝ) ^ 2 ≤ 100 * ((ℓ : ℝ) + 1) ^ 2 := by
        have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
        have h2 : 0 ≤ 20 * (ℓ : ℝ) ^ 2 + 200 * (ℓ : ℝ) + 100 := by positivity
        linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc ((Finset.univ \ goodΩ).card : ℝ) / (Fintype.card ι : ℝ)
        ≤ (failVert.card : ℝ) / (Fintype.card ι : ℝ) +
            ∑ q : Fin ℓ × Fin ℓ, ((badEntry q.1 q.2).card : ℝ) / (Fintype.card ι : ℝ) := by
          rw [← Finset.sum_div, ← add_div]
          exact div_le_div_of_nonneg_right hcard_u hNι_pos.le
      _ ≤ 1 / 10 + ∑ _q : Fin ℓ × Fin ℓ, 8 / (ε' ^ 2 * C₁ ^ 2) :=
          add_le_add hfailVert_le (Finset.sum_le_sum fun q _ ↦ hbadEntry_le q.1 q.2)
      _ = 1 / 10 + ((ℓ : ℝ) ^ 2) * (8 / (ε' ^ 2 * C₁ ^ 2)) := by simp [sq]
      _ ≤ 1 / 5 := (add_le_add_right hsum_e (1 / 10)).trans
          (by norm_num : (1 / 10 : ℝ) + 1 / 10 ≤ 1 / 5)
  have htot : (goodΩ.card : ℝ) / (Fintype.card ι : ℝ) +
      ((Finset.univ \ goodΩ).card : ℝ) / (Fintype.card ι : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hNι_pos.ne']
    exact_mod_cast Finset.card_add_card_compl goodΩ
  have hsub1 : (goodΩ.card : ℝ) / (Fintype.card ι : ℝ) =
      1 - ((Finset.univ \ goodΩ).card : ℝ) / (Fintype.card ι : ℝ) := eq_sub_of_add_eq htot
  rw [hsub1]
  exact (by norm_num : (2 / 3 : ℝ) ≤ 1 - 1 / 5).trans (sub_le_sub_left hbad_prob 1)

end BoundedDegreeAlgorithm

end Papers.arxiv_2207_07158
