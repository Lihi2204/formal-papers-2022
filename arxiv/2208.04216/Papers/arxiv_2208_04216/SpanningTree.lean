module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.SpanningTreeStep
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of Algorithm 5 (`learn-spanning-tree`) and Theorem `thm:DAG-complexity`

This module proves the probabilistic convergence of **Algorithm 5 (`alg:spanning-tree`,
`main.tex:1022-1059`)** and **Theorem `thm:DAG-complexity`** (`main.tex:799-805, 1268-1284`) of
Afshar and Goodrich (`arXiv:2208.04216`).

## Main definitions

- `activeSize`: cardinality of the active component containing a vertex `x` (`0` once resolved).

## Main results

- `learnSpanningTreeWithN_spec`: for any target failure exponent `α ≥ 1` and ambient vertex-count
  scale `N ≥ |V|`, `learnSpanningTreeWithN d c α N r` learns a spanning arborescence of any
  degree-`d` rooted DAG `G` with at most `c` root-to-vertex paths with probability at least
  `1 - 1 / N^α`, using deterministically `O(|V| log N)` path queries in `O(log N)` parallel rounds.
- `learnSpanningTree_spec`: native-scale specialization (`N = |V|`) of Algorithm 5.
- `thm_DAG_complexity`: **Theorem `thm:DAG-complexity`** (`main.tex:799-805, 1268-1284`).
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

section Convergence

variable {V : Type}

/-- Active component size containing vertex `x` (`0` if `x` is already resolved). -/
def activeSize [DecidableEq V] (x : V) (st : SpanState V) : ℕ :=
  match st.1.find? fun comp => decide (x ∈ comp.1) with
  | some comp => comp.1.card
  | none => 0

/-- Lower bound on `PMF.bind` outer measure over a good first-stage event `A`. -/
private theorem toOuterMeasure_bind_ge_mul {α β : Type*} (μ : PMF α) (k : α → PMF β)
    (A : Set α) (E : Set β) {p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (hk : ∀ a ∈ A, p₂ ≤ ((k a).toOuterMeasure E).toReal) :
    (μ.toOuterMeasure A).toReal * p₂ ≤ ((μ.bind k).toOuterMeasure E).toReal := by
  classical
  have henn : μ.toOuterMeasure A * ENNReal.ofReal p₂ ≤ (μ.bind k).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    have hbind_eq : ∑' b : β, Set.indicator E (⇑(μ.bind k)) b =
        ∑' a : α, μ a * (k a).toOuterMeasure E := by
      simp_rw [Set.indicator_apply, PMF.bind_apply]
      have hite : ∀ b : β, (if b ∈ E then ∑' a : α, μ a * k a b else 0) =
          ∑' a : α, μ a * Set.indicator E (⇑(k a)) b := by
        intro b
        by_cases hb : b ∈ E
        · simp [hb]
        · simp [hb]
      simp_rw [hite]
      rw [tsum_comm]
      refine tsum_congr fun a => ?_
      rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    rw [hbind_eq]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ A
    · simp only [Set.indicator_of_mem ha]
      gcongr
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top (k a) E)]
      exact ENNReal.ofReal_le_ofReal (hk a ha)
    · simp [Set.indicator_of_notMem ha]
  have hreal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₂] at hreal
  exact hreal

/-- Intersecting an event with `μ.support` does not change `μ.toOuterMeasure`. -/
private theorem toOuterMeasure_inter_support {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure (E ∩ μ.support) = μ.toOuterMeasure E := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases he : a ∈ E
    · rw [Set.indicator_of_mem (s := E ∩ μ.support) ⟨he, ha⟩, Set.indicator_of_mem he]
    · rw [Set.indicator_of_notMem (s := E ∩ μ.support) (fun h => he h.1),
        Set.indicator_of_notMem he]
  · have hzero : μ a = 0 := by
      simpa [PMF.mem_support_iff] using ha
    rw [Set.indicator_apply, Set.indicator_apply, hzero]
    split_ifs <;> rfl

/-- If `μ.support ⊆ E`, then `(μ.toOuterMeasure E).toReal = 1`. -/
private theorem toOuterMeasure_eq_one_of_support_subset {α : Type*} (μ : PMF α) {E : Set α}
    (hsub : μ.support ⊆ E) :
    (μ.toOuterMeasure E).toReal = 1 := by
  classical
  have hcompl0 : μ.toOuterMeasure Eᶜ = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ μ.support
    · rw [Set.indicator_of_notMem (s := Eᶜ) (fun hc => hc (hsub ha))]
    · have hzero : μ a = 0 := by
        simpa [PMF.mem_support_iff] using ha
      rw [Set.indicator_apply, hzero]
      split_ifs <;> rfl
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E
  rw [hcompl0, ENNReal.toReal_zero, add_zero] at hadd
  exact hadd

/-- Congruence of `PMF.bind` on `μ.support`. -/
private theorem pmf_bind_congr_support {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) :
    μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have hzero : μ a = 0 := by
      simpa [PMF.mem_support_iff] using ha
    simp [hzero]

/-- Single-component progress probability: for any valid component `(U, rU)` with `|U| > g`
(`g ≥ spanBaseThreshold c d`, `d ≥ 2`), `stepCompDet` splits `(U, rU)` into two components of
size `≤ |U| * (d + 1) / (d + 2)` with probability at least `1 / (4 d)`. -/
private theorem stepCompDet_split_prob_ge [Fintype V] [DecidableEq V] {G : Digraph V}
    {d c g : ℕ} (hd : 2 ≤ d) (hg : spanBaseThreshold c d ≤ g)
    {comp : Finset V × V} (hgt : g < comp.1.card)
    (hcomp : ∃ hrU : comp.2 ∈ comp.1,
      IsPathFaithful G comp.1 ∧
      IsRootedDAG (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ ∧
      MaxDegreeLe (inducedDigraph G comp.1) d ∧
      HasBoundedPathsFromRoot (inducedDigraph G comp.1) ⟨comp.2, hrU⟩ c) :
    (1 : ℝ) / (4 * (d : ℝ)) ≤
      ((syncStepTapePMF V d).toOuterMeasure {ω : SyncStepTape V d |
        let res := ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
        ∀ c' ∈ res.1, (c'.1.card : ℝ) ≤
          ((d : ℝ) + 1) / ((d : ℝ) + 2) * (comp.1.card : ℝ)}).toReal := by
  classical
  obtain ⟨hrU, hpf, hroot, hdeg, hbd⟩ := hcomp
  set hUne : comp.1.Nonempty := ⟨comp.2, hrU⟩
  have : Nonempty comp.1 := ⟨⟨comp.2, hrU⟩⟩
  set U : {S : Finset V // S.Nonempty} := ⟨comp.1, hUne⟩
  set GU := inducedDigraph G comp.1
  have hcard_eq : Fintype.card comp.1 = comp.1.card := Fintype.card_coe comp.1
  have hsep_th : sepThreshold c d ≤ Fintype.card comp.1 := by
    have := spanBaseThreshold_ge_sep c d
    omega
  have hpar_th : rootEpsThreshold (max 1 (c : ℝ)) (1 / 4) < Fintype.card comp.1 := by
    have := spanBaseThreshold_ge_rootEps c d
    omega
  have h64 : 64 ≤ Fintype.card comp.1 := by
    have := spanBaseThreshold_ge_64 c d
    omega
  have hn2 : 2 ≤ Fintype.card comp.1 := by omega
  have hnot_small : ¬comp.1.card ≤ g := not_le.mpr hgt
  let evComp : Set (CompStepTape V d U) := {ct |
    let m := spanM comp.1.card
    let K := spanK d comp.1.card
    let Y := ancestors GU ct.1
    ∃ hYne : Y.Nonempty,
      let sepTape : SepTape comp.1 m K := (ct.2.1.1 ⟨Y, hYne⟩, ct.2.1.2.1, ct.2.1.2.2)
      ∃ w : comp.1,
        ParQueryAlg.eval (pairPathOracle GU)
          (learnSeparatorDet d c m K ⟨comp.2, hrU⟩ ct.1 Y sepTape) = some w ∧
        IsNearSeparator GU d w ∧
        GU.Adj (ParQueryAlg.eval (pairPathOracle GU) (learnParentDet w m 5 ct.2.2)) w}
  let evSync : Set (SyncStepTape V d) := {ω : SyncStepTape V d |
    let res := ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
    ∀ c' ∈ res.1, (c'.1.card : ℝ) ≤
      ((d : ℝ) + 1) / ((d : ℝ) + 2) * (comp.1.card : ℝ)}
  have hsub : (fun ω : SyncStepTape V d => ω U) ⁻¹' evComp ⊆ evSync := by
    intro ω hω
    obtain ⟨hYne, w, hsep_w, hnear_w, hadj_w⟩ := hω
    set V₁ := comp.1.filter fun z => pathQuery G w.1 z = true
    have hV1_card : V₁.card = pathCount GU w Finset.univ := by
      rw [pathCount_eq_card_filter]
      refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).1⟩) (fun z hz => ?_)
        (fun _ _ _ _ hEq => congrArg Subtype.val hEq) (fun z hz => ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hpf w ⟨z, (Finset.mem_filter.mp hz).1⟩]
        exact (Finset.mem_filter.mp hz).2
      · refine ⟨z.1, Finset.mem_filter.mpr ⟨z.2, ?_⟩, Subtype.ext rfl⟩
        rw [← hpf w z]
        exact (Finset.mem_filter.mp hz).2
    have hnear_int :
        comp.1.card ≤ V₁.card * (d + 2) ∧ V₁.card * (d + 2) ≤ comp.1.card * (d + 1) := by
      obtain ⟨hlo, hhi⟩ := hnear_w
      rw [← hV1_card, hcard_eq] at hlo hhi
      have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hd2] at hlo
      rw [le_div_iff₀ hd2] at hhi
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hne_uw : ParQueryAlg.eval (pairPathOracle GU) (learnParentDet w (spanM comp.1.card) 5
        (ω U).2.2) ≠ w := by
      intro hEq
      have hself : GU.Adj w w := by
        simpa [hEq] using hadj_w
      exact hroot.isDAG.not_adj_self w hself
    have hres_eq := eval_stepCompDet_split (d := d) (c := c) (g := g)
      hnot_small hrU hpf hYne hsep_w hnear_int hne_uw
    intro c' hc'
    rw [hres_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    rcases hc' with rfl | rfl
    · have hR : (V₁.card : ℝ) * ((d : ℝ) + 2) ≤ (comp.1.card : ℝ) * ((d : ℝ) + 1) := by
        exact_mod_cast hnear_int.2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2]; linarith
    · have hsub1 : V₁ ⊆ comp.1 := Finset.filter_subset _ _
      have hV2_card : (comp.1 \ V₁).card = comp.1.card - V₁.card :=
        Finset.card_sdiff_of_subset hsub1
      have hV2_mul : (comp.1 \ V₁).card * (d + 2) ≤ comp.1.card * (d + 1) := by
        rw [hV2_card, Nat.sub_mul]
        have : comp.1.card * (d + 2) = comp.1.card * (d + 1) + comp.1.card := by ring
        omega
      have hR : ((comp.1 \ V₁).card : ℝ) * ((d : ℝ) + 2) ≤
          (comp.1.card : ℝ) * ((d : ℝ) + 1) := by
        exact_mod_cast hV2_mul
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2]; linarith
  have hmono : ((compStepTapePMF V d U).toOuterMeasure evComp).toReal ≤
      ((syncStepTapePMF V d).toOuterMeasure evSync).toReal := by
    have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (syncStepTapePMF V d).toOuterMeasure) hsub)
    rw [← PMF.toOuterMeasure_map_apply, syncStepTapePMF_map_eval] at h1
    exact h1
  refine le_trans ?_ hmono
  let goodV : Set comp.1 := {v | ∃ e ∈ ancestors GU v, IsRepairedEvenSeparator GU d e}
  have hprobV : (1 : ℝ) / (2 * (d : ℝ)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype comp.1).toOuterMeasure goodV).toReal := by
    have h1 := lemma_exist_separator_repaired hroot hdeg hd hn2
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < Fintype.card comp.1 := Nat.cast_pos.mpr (by omega)
    have h2 : (1 : ℝ) / (2 * (d : ℝ)) ≤
        ((Fintype.card comp.1 : ℝ) - 1) / ((d : ℝ) * (Fintype.card comp.1 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h64R : (64 : ℝ) ≤ (Fintype.card comp.1 : ℝ) := by exact_mod_cast h64
      nlinarith
    exact h2.trans h1
  have hstepV : ∀ v ∈ goodV,
      ((63 : ℝ) / 64) * ((63 : ℝ) / 64) ≤
        (((univSepTapePMF comp.1 (spanM comp.1.card) (spanK d comp.1.card)).bind fun st =>
          (shrinkTapePMF comp.1 (spanM comp.1.card) 5).map fun pt => (v, st, pt)).toOuterMeasure
            evComp).toReal := by
    intro v ⟨e, heY, heSep⟩
    have hYne : (ancestors GU v).Nonempty := ⟨v, mem_ancestors.mpr .refl⟩
    let proj : UnivSepTape comp.1 (spanM comp.1.card) (spanK d comp.1.card) →
        SepTape comp.1 (spanM comp.1.card) (spanK d comp.1.card) :=
      fun st => (st.1 ⟨ancestors GU v, hYne⟩, st.2.1, st.2.2)
    let goodSep : Set (UnivSepTape comp.1 (spanM comp.1.card) (spanK d comp.1.card)) :=
      {st | ∃ w : comp.1,
        ParQueryAlg.eval (pairPathOracle GU)
          (learnSeparatorDet d c (spanM comp.1.card) (spanK d comp.1.card)
            ⟨comp.2, hrU⟩ v (ancestors GU v) (proj st)) = some w ∧
        IsNearSeparator GU d w}
    have hprobSep : (63 : ℝ) / 64 ≤
        ((univSepTapePMF comp.1 (spanM comp.1.card) (spanK d comp.1.card)).toOuterMeasure
          goodSep).toReal := by
      have hspec := (learnSeparator_spec hroot (by omega) hsep_th
        (hroot.hasBoundedRootPaths_of_fromRoot hbd v) heY heSep).1
      rw [learnSeparatorAlg_eq, hcard_eq, ← spanM_eq, ← spanK_eq, PMF.toOuterMeasure_map_apply,
        ← map_eval_stepTape_eq_sepTapePMF hYne (spanM comp.1.card) (spanK d comp.1.card),
        PMF.toOuterMeasure_map_apply] at hspec
      have h64R : (64 : ℝ) ≤ (comp.1.card : ℝ) := by exact_mod_cast (hcard_eq ▸ h64)
      have hinv : 1 / (comp.1.card : ℝ) ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) h64R
      have hspec' : 1 - 1 / (comp.1.card : ℝ) ≤
          ((univSepTapePMF comp.1 (spanM comp.1.card) (spanK d comp.1.card)).toOuterMeasure
            goodSep).toReal := by
        simpa [univSepTapePMF_eq, goodSep, proj] using hspec
      linarith
    have hstepSep : ∀ st ∈ goodSep,
        (63 : ℝ) / 64 ≤
          (((shrinkTapePMF comp.1 (spanM comp.1.card) 5).map fun pt => (v, st, pt)).toOuterMeasure
            evComp).toReal := by
      intro st ⟨w, hsep_w, hnear_w⟩
      have hw_not_root : ¬IsRoot GU w := by
        intro hwr
        have hEq := (hroot.root_unique w).mp hwr
        have hD : pathCount GU w Finset.univ = Fintype.card comp.1 := by
          rw [hEq, pathCount_univ, hroot.descendants_root, Finset.card_univ]
        have hhi := hnear_w.2
        rw [hD, le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)] at hhi
        have hn_pos : (0 : ℝ) < Fintype.card comp.1 := Nat.cast_pos.mpr (by omega)
        linarith
      have hCpos : (0 : ℝ) < max 1 (c : ℝ) := by positivity
      have hc_bound :
          (c : ℝ) ≤ max 1 (c : ℝ) * (Fintype.card comp.1 : ℝ) ^ (1 / 2 - (1 / 4 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (Fintype.card comp.1 : ℝ) ^ (1 / 2 - (1 / 4 : ℝ)) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Fintype.card comp.1)) (by norm_num)
        exact le_trans (le_max_right 1 (c : ℝ)) (le_mul_of_one_le_right (by positivity) h1)
      have hth := rootEpsThreshold_spec hCpos (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1 / 2) hpar_th hc_bound
      have hT5 : ⌈(1 : ℝ) / (1 / 4 : ℝ)⌉₊ + 1 = 5 := by
        rw [show (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
      rw [hT5] at hth
      have hpspec := (learnParentAlg_spec hroot.isDAG hw_not_root hn2 hth.2.1 (Nat.le_ceil _)
        (hroot.hasBoundedRootPaths_of_fromRoot hbd w) hth.2.2.2).1
      rw [learnParentAlg_eq, hcard_eq, ← spanM_eq, PMF.toOuterMeasure_map_apply] at hpspec
      rw [PMF.toOuterMeasure_map_apply]
      have hsub_pt : (learnParentDet w (spanM comp.1.card) 5) ⁻¹'
            {alg | GU.Adj (ParQueryAlg.eval (pairPathOracle GU) alg) w} ⊆
          (fun pt => (v, st, pt)) ⁻¹' evComp := by
        intro pt hpt
        exact ⟨hYne, w, hsep_w, hnear_w, hpt⟩
      have hmono_pt := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono
          (μ := (shrinkTapePMF comp.1 (spanM comp.1.card) 5).toOuterMeasure) hsub_pt)
      have h64R : (64 : ℝ) ≤ (comp.1.card : ℝ) := by exact_mod_cast (hcard_eq ▸ h64)
      have hinv : (5 : ℝ) / ((comp.1.card : ℝ) ^ 2) ≤ 1 / 64 := by
        have h1 := hth.2.2.1
        rw [hcard_eq] at h1
        have h2 : 1 / (comp.1.card : ℝ) ≤ 1 / 64 :=
          one_div_le_one_div_of_le (by norm_num) h64R
        linarith
      linarith
    have hb := toOuterMeasure_bind_ge_mul
      (univSepTapePMF comp.1 (spanM comp.1.card) (spanK d comp.1.card))
      (fun st => (shrinkTapePMF comp.1 (spanM comp.1.card) 5).map fun pt => (v, st, pt))
      goodSep evComp (by norm_num : (0 : ℝ) ≤ 63 / 64) hstepSep
    exact (mul_le_mul_of_nonneg_right hprobSep (by norm_num)).trans hb
  rw [compStepTapePMF_eq]
  have hbV := toOuterMeasure_bind_ge_mul (Cslib.Probability.PMF.uniformOfFintype comp.1)
    (fun v => (univSepTapePMF comp.1 (spanM comp.1.card) (spanK d comp.1.card)).bind fun st =>
      (shrinkTapePMF comp.1 (spanM comp.1.card) 5).map fun pt => (v, st, pt))
    goodV evComp (by norm_num : (0 : ℝ) ≤ (63 / 64) * (63 / 64)) hstepV
  have hfinal : (1 : ℝ) / (4 * (d : ℝ)) ≤
      (1 / (2 * (d : ℝ))) * ((63 / 64) * (63 / 64)) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have : (1 : ℝ) / (4 * (d : ℝ)) = (1 / (2 * (d : ℝ))) * (1 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact hfinal.trans ((mul_le_mul_of_nonneg_right hprobV (by norm_num)).trans hbV)

/-- One-step adaptive `PMF` transition tracking vertex `x`'s active component shrinkage. -/
private noncomputable def spanStepProcess [Fintype V] [DecidableEq V] (G : Digraph V)
    (d c g : ℕ) (x : V) (_t : ℕ) (st : SpanState V) : PMF (SpanState V × Bool) :=
  (syncStepTapePMF V d).map fun ω =>
    let st' := ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)
    let ok : Bool :=
      decide ((activeSize x st' : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ))
    (st', ok)

/-- The state marginal of `iterProcess (spanStepProcess G d c g x) T st` matches `iterSyncDet`. -/
private theorem iterProcess_spanStep_map_fst [Fintype V] [DecidableEq V] (G : Digraph V)
    (d c g : ℕ) (x : V) :
    ∀ (T : ℕ) (st : SpanState V),
      (iterProcess (spanStepProcess G d c g x) T st).map Prod.fst =
        (syncIterTapePMF V d T).map fun ω =>
          ParQueryAlg.eval (pairPathOracle G) (iterSyncDet d c g T ω st) := by
  intro T
  induction T with
  | zero =>
    intro st
    let u : SyncIterTape V d 0 := PUnit.unit
    have hsync0 : syncIterTapePMF V d 0 = PMF.pure u := syncIterTapePMF_zero V d
    rw [iterProcess_zero, hsync0, PMF.pure_map, PMF.pure_map, eval_iterSyncDet_zero]
  | succ T ih =>
    intro st
    let mk : SyncStepTape V d → SyncIterTape V d T → SyncIterTape V d (T + 1) :=
      fun ω₀ ωs => (ω₀, ωs)
    have hsyncS : syncIterTapePMF V d (T + 1) =
        (syncStepTapePMF V d).bind fun ω₀ =>
          (syncIterTapePMF V d T).map (mk ω₀) :=
      syncIterTapePMF_succ V d T
    rw [iterProcess_succ, hsyncS]
    simp only [spanStepProcess, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
    refine congrArg ((syncStepTapePMF V d).bind) (funext fun ω₀ => ?_)
    have hstep : (fun ωs : SyncIterTape V d T =>
        ParQueryAlg.eval (pairPathOracle G)
          (iterSyncDet d c g (T + 1) (mk ω₀ ωs) st)) =
        fun ωs : SyncIterTape V d T =>
          ParQueryAlg.eval (pairPathOracle G)
            (iterSyncDet d c g T ωs
              (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω₀ st))) :=
      funext fun ωs => eval_iterSyncDet_succ G d c g T ω₀ ωs st
    rw [hstep]
    exact ih (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω₀ st))

private theorem mem_of_find_comp_eq_some [DecidableEq V] {x : V} {L : List (Finset V × V)}
    {c : Finset V × V} (h : L.find? (fun comp => decide (x ∈ comp.1)) = some c) :
    x ∈ c.1 :=
  of_decide_eq_true (List.find?_some (p := fun comp : Finset V × V => decide (x ∈ comp.1)) h)

/-- Monotonicity of `activeSize x` along valid steps. -/
private theorem activeSize_step_le [Fintype V] [DecidableEq V] {G : Digraph V} {r : V}
    {d c g : ℕ} {ω : SyncStepTape V d}
    (hω : ω ∈ (syncStepTapePMF V d).support) {st : SpanState V}
    (hval : ValidSpanState G r d c st) (x : V) :
    activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) ≤
      activeSize x st := by
  classical
  set st' := ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)
  unfold activeSize
  cases hfind' : st'.1.find? (fun comp => decide (x ∈ comp.1)) with
  | none => exact Nat.zero_le _
  | some c' =>
    have hc'_mem : c' ∈ st'.1 := List.mem_of_find?_eq_some hfind'
    have hxc' : x ∈ c'.1 := mem_of_find_comp_eq_some hfind'
    simp only [st', eval_stepAllDet, List.mem_flatMap, List.mem_map] at hc'_mem
    obtain ⟨_, ⟨comp, hcomp, rfl⟩, hc'_in⟩ := hc'_mem
    have hsub : c'.1 ⊆ comp.1 :=
      (stepCompDet_sound hω (hval.comp_valid comp hcomp)).2.1 c' hc'_in |>.1
    have hxU : x ∈ comp.1 := hsub hxc'
    cases hfind : st.1.find? (fun comp => decide (x ∈ comp.1)) with
    | none =>
      exact absurd (decide_eq_true hxU) (List.find?_eq_none.mp hfind comp hcomp)
    | some comp₀ =>
      have hcomp₀_mem : comp₀ ∈ st.1 := List.mem_of_find?_eq_some hfind
      have hxU₀ : x ∈ comp₀.1 := mem_of_find_comp_eq_some hfind
      have hEq : comp₀ = comp := by
        by_contra hne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcomp₀_mem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp
        have hdisj : Disjoint st.1[i].1 st.1[j].1 := by
          rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
          · exact List.pairwise_iff_getElem.mp hval.comp_disj i j hi hj hlt
          · exact absurd rfl hne
          · exact (List.pairwise_iff_getElem.mp hval.comp_disj j i hj hi hgt).symm
        exact Finset.disjoint_left.mp hdisj hxU₀ hxU
      subst hEq
      exact Finset.card_le_card hsub

/-- Support invariant for `iterProcess (spanStepProcess G d c g x)`: every state-count pair
`(st', cnt)` in the support satisfies `ValidSpanState` and geometric contraction
`activeSize x st' ≤ ((d + 1) / (d + 2)) ^ cnt * activeSize x st`. -/
private theorem iterProcess_spanStep_support [Fintype V] [DecidableEq V] {G : Digraph V} {r : V}
    {d c g : ℕ} (hG : IsRootedDAG G r) (x : V) :
    ∀ (T : ℕ) (st : SpanState V), ValidSpanState G r d c st →
      ∀ p ∈ (iterProcess (spanStepProcess G d c g x) T st).support,
        ValidSpanState G r d c p.1 ∧
        (activeSize x p.1 : ℝ) ≤
          (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ p.2 * (activeSize x st : ℝ) := by
  intro T
  induction T with
  | zero =>
    intro st hval p hp
    rw [iterProcess_zero, PMF.mem_support_pure_iff] at hp
    subst hp
    simpa using hval
  | succ T ih =>
    intro st hval p hp
    rw [iterProcess_succ, PMF.mem_support_bind_iff] at hp
    obtain ⟨⟨st₁, b⟩, hstep, hrec⟩ := hp
    rw [spanStepProcess, PMF.mem_support_map_iff] at hstep
    obtain ⟨ω, hω, hEq1⟩ := hstep
    rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
    rw [PMF.mem_support_map_iff] at hrec
    obtain ⟨⟨st₂, cnt⟩, hrec_supp, hEq2⟩ := hrec
    subst hEq2
    have hval1 : ValidSpanState G r d c
        (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) :=
      validSpanState_stepAllDet (g := g) hG hω hval
    obtain ⟨hval2, hgeo2⟩ := ih _ hval1 ⟨st₂, cnt⟩ hrec_supp
    refine ⟨hval2, ?_⟩
    have hq_nn : (0 : ℝ) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) := by positivity
    by_cases hok :
        (activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ) ≤
          ((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ)
    · simp only [decide_eq_true hok, ↓reduceIte, pow_succ]
      calc (activeSize x st₂ : ℝ)
          ≤ (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ cnt *
              (activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ) :=
            hgeo2
        _ ≤ (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ cnt *
              (((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ)) :=
            mul_le_mul_of_nonneg_left hok (pow_nonneg hq_nn cnt)
        _ = (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ cnt * (((d : ℝ) + 1) / ((d : ℝ) + 2)) *
              (activeSize x st : ℝ) := by ring
    · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hmono :
          (activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ) ≤
            (activeSize x st : ℝ) := by
        exact_mod_cast activeSize_step_le hω hval x
      exact hgeo2.trans (mul_le_mul_of_nonneg_left hmono (pow_nonneg hq_nn cnt))

/-- Every valid state has single-step shrinkage probability at least `1 / (4 d)` for any fixed
vertex `x`. -/
private theorem spanStepProcess_prob_ge [Fintype V] [DecidableEq V] {G : Digraph V} {r : V}
    {d c g : ℕ} (hd : 2 ≤ d) (hg : spanBaseThreshold c d ≤ g) (x : V)
    (t : ℕ) (st : SpanState V) (hval : ValidSpanState G r d c st) :
    (1 : ℝ) / (4 * (d : ℝ)) ≤
      ((spanStepProcess G d c g x t st).toOuterMeasure
        {p : SpanState V × Bool | p.2 = true}).toReal := by
  classical
  rw [spanStepProcess, PMF.toOuterMeasure_map_apply]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h14d_le1 : (1 : ℝ) / (4 * (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  cases hfind : st.1.find? (fun comp => decide (x ∈ comp.1)) with
  | none =>
    have hsup : (syncStepTapePMF V d).support ⊆
        (fun ω => (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st),
          decide ((activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ) ≤
            ((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ)))) ⁻¹' {p | p.2 = true} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq]
      have h0 : activeSize x st = 0 := by simp [activeSize, hfind]
      have hle := activeSize_step_le (g := g) hω hval x
      rw [h0] at hle ⊢
      have h0' :
          activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) = 0 := by
        omega
      simp [h0']
    rw [toOuterMeasure_eq_one_of_support_subset (syncStepTapePMF V d) hsup]
    exact h14d_le1
  | some comp =>
    have hcomp_mem : comp ∈ st.1 := List.mem_of_find?_eq_some hfind
    have hxU : x ∈ comp.1 := mem_of_find_comp_eq_some hfind
    have hasize : activeSize x st = comp.1.card := by simp [activeSize, hfind]
    by_cases hsmall : comp.1.card ≤ g
    · have hsup : (syncStepTapePMF V d).support ⊆
          (fun ω => (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st),
            decide ((activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ)
              ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ)))) ⁻¹' {p | p.2 = true} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq]
        have hzero :
            activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) = 0 := by
          unfold activeSize
          cases hf' : (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)).1.find?
              (fun c' => decide (x ∈ c'.1)) with
          | none => rfl
          | some c' =>
            exfalso
            have hc'_m := List.mem_of_find?_eq_some hf'
            have hxc' : x ∈ c'.1 := mem_of_find_comp_eq_some hf'
            simp only [eval_stepAllDet, List.mem_flatMap, List.mem_map] at hc'_m
            obtain ⟨_, ⟨comp', hcomp', rfl⟩, hc'_in⟩ := hc'_m
            have hxU' : x ∈ comp'.1 :=
              (stepCompDet_sound hω (hval.comp_valid comp' hcomp')).2.1 c' hc'_in |>.1 hxc'
            have hEq : comp' = comp := by
              by_contra hne
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcomp'
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp_mem
              have hdisj : Disjoint st.1[i].1 st.1[j].1 := by
                rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
                · exact List.pairwise_iff_getElem.mp hval.comp_disj i j hi hj hlt
                · exact absurd rfl hne
                · exact (List.pairwise_iff_getElem.mp hval.comp_disj j i hj hi hgt).symm
              exact Finset.disjoint_left.mp hdisj hxU' hxU
            subst hEq
            rw [eval_stepCompDet_of_le G ω comp' hsmall] at hc'_in
            simp at hc'_in
        rw [hzero]; simp only [CharP.cast_eq_zero]; positivity
      rw [toOuterMeasure_eq_one_of_support_subset (syncStepTapePMF V d) hsup]
      exact h14d_le1
    · have hgt : g < comp.1.card := Nat.lt_of_not_ge hsmall
      have hsplit := stepCompDet_split_prob_ge hd hg hgt (hval.comp_valid comp hcomp_mem)
      let Esplit : Set (SyncStepTape V d) := {ω |
        let res := ParQueryAlg.eval (pairPathOracle G) (stepCompDet d c g ω comp)
        ∀ c' ∈ res.1, (c'.1.card : ℝ) ≤
          ((d : ℝ) + 1) / ((d : ℝ) + 2) * (comp.1.card : ℝ)}
      have hsub : Esplit ∩ (syncStepTapePMF V d).support ⊆
          (fun ω => (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st),
            decide ((activeSize x (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)) : ℝ)
              ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) * (activeSize x st : ℝ)))) ⁻¹' {p | p.2 = true} := by
        rintro ω ⟨hsp, hω⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq, hasize]
        unfold activeSize
        cases hf' : (ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω st)).1.find?
            (fun c' => decide (x ∈ c'.1)) with
        | none => simp only [CharP.cast_eq_zero]; positivity
        | some c' =>
          have hc'_m := List.mem_of_find?_eq_some hf'
          have hxc' : x ∈ c'.1 := mem_of_find_comp_eq_some hf'
          simp only [eval_stepAllDet, List.mem_flatMap, List.mem_map] at hc'_m
          obtain ⟨_, ⟨comp', hcomp', rfl⟩, hc'_in⟩ := hc'_m
          have hxU' : x ∈ comp'.1 :=
            (stepCompDet_sound hω (hval.comp_valid comp' hcomp')).2.1 c' hc'_in |>.1 hxc'
          have hEq : comp' = comp := by
            by_contra hne
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcomp'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp_mem
            have hdisj : Disjoint st.1[i].1 st.1[j].1 := by
              rcases Nat.lt_trichotomy i j with hlt | rfl | hgt'
              · exact List.pairwise_iff_getElem.mp hval.comp_disj i j hi hj hlt
              · exact absurd rfl hne
              · exact (List.pairwise_iff_getElem.mp hval.comp_disj j i hj hi hgt').symm
            exact Finset.disjoint_left.mp hdisj hxU' hxU
          subst hEq
          exact hsp c' hc'_in
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (syncStepTapePMF V d).toOuterMeasure) hsub)
      rw [toOuterMeasure_inter_support] at hmono
      exact hsplit.trans hmono

/-- When `|V| ≤ g` and `m ≥ 1`, `iterSyncDet` resolves all components in step 1 and keeps
active components empty thereafter. -/
private theorem iterSyncDet_nil_of_card_le [Fintype V] [DecidableEq V] (G : Digraph V)
    (d c g : ℕ) (r : V) (hcard : Fintype.card V ≤ g) :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (ω : SyncIterTape V d m),
      (ParQueryAlg.eval (pairPathOracle G)
        (iterSyncDet d c g m ω ([(Finset.univ, r)], []))).1 = [] := by
  have hstay : ∀ (k : ℕ) (ω' : SyncIterTape V d k) (es : List (V × V)),
      (ParQueryAlg.eval (pairPathOracle G) (iterSyncDet d c g k ω' ([], es))).1 = [] := by
    intro k
    induction k with
    | zero => intro _ _; rw [eval_iterSyncDet_zero]
    | succ k ihk =>
      rintro ⟨ω₀, ωs⟩ es
      rw [eval_iterSyncDet_succ, eval_stepAllDet]
      simp only [List.map_nil, List.flatMap_nil]
      exact ihk ωs _
  intro m hm ω
  cases m with
  | zero => omega
  | succ m' =>
    rcases ω with ⟨ω₀, ωs⟩
    rw [eval_iterSyncDet_succ]
    have hg1 : (Finset.univ : Finset V).card ≤ g := by rw [Finset.card_univ]; exact hcard
    have hstep1 : (ParQueryAlg.eval (pairPathOracle G)
        (stepAllDet d c g ω₀ ([(Finset.univ, r)], []))).1 = [] := by
      rw [eval_stepAllDet]
      simp only [List.map_cons, List.map_nil,
        eval_stepCompDet_of_le (d := d) (c := c) (g := g) G ω₀ (Finset.univ, r) hg1,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ParQueryAlg.eval (pairPathOracle G) (stepAllDet d c g ω₀ ([(Finset.univ, r)], [])) =
      ([], (ParQueryAlg.eval (pairPathOracle G)
        (stepAllDet d c g ω₀ ([(Finset.univ, r)], []))).2) from Prod.ext hstep1 rfl]
    exact hstay m' ωs _

/-- **Explicit specification of Algorithm 5 (`alg:spanning-tree`) at ambient scale `N ≥ |V|`**:
for any constants `d ≥ 2`, `c`, target failure exponent `α`, and ambient vertex-count bound
`N ≥ |V|`, on every finite rooted DAG `G = (V, E)` with root `r`, `MaxDegreeLe G d`, and
`HasBoundedPathsFromRoot G r c`:
1. `learnSpanningTreeWithN d c α N r` returns a spanning arborescence `T ≤ G` rooted at `r` with
   probability at least `1 - 1 / N^α`.
2. Deterministically on every tape in its support, it uses at most
   `max g (2 c + 196) * spanNumSteps d α N * |V|` (`O(|V| log N)`) path queries in at most
   `18 * spanNumSteps d α N` (`O(log N)`) parallel rounds. -/
theorem learnSpanningTreeWithN_spec [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V}
    {r : V} {d c α N : ℕ} (hd : 2 ≤ d) (hN : Fintype.card V ≤ N)
    (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d)
    (hbd : HasBoundedPathsFromRoot G r c) :
    let g := spanBaseThreshold c d
    let T := spanNumSteps d α N
    let alg := learnSpanningTreeWithN d c α N r
    (1 - 1 / ((N : ℝ) ^ α) ≤
      (alg.toOuterMeasure {a |
        let E := ParQueryAlg.eval (pairPathOracle G) a
        E ≤ G ∧ IsArborescence E r}).toReal) ∧
    (∀ a ∈ alg.support,
      ParQueryAlg.numQueries (pairPathOracle G) a ≤
        max g (2 * c + 196) * T * Fintype.card V ∧
      ParQueryAlg.numRounds (pairPathOracle G) a ≤ 18 * T) := by
  classical
  intro g T alg
  set n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hinit : ValidSpanState G r d c ([(Finset.univ, r)], []) := validSpanState_init hG hdeg hbd
  have hdet_bounds : ∀ (k : ℕ) (ω : SyncIterTape V d k) (st : SpanState V),
      ω ∈ (syncIterTapePMF V d k).support → ValidSpanState G r d c st →
      ParQueryAlg.numQueries (pairPathOracle G) (iterSyncDet d c g k ω st) ≤
        max g (2 * c + 196) * k * n ∧
      ParQueryAlg.numRounds (pairPathOracle G) (iterSyncDet d c g k ω st) ≤ 18 * k ∧
      ValidSpanState G r d c (ParQueryAlg.eval (pairPathOracle G) (iterSyncDet d c g k ω st)) := by
    intro k
    induction k with
    | zero =>
      intro _ st _ hval
      simp [numQueries_iterSyncDet_zero, numRounds_iterSyncDet_zero, eval_iterSyncDet_zero, hval]
    | succ k ih =>
      rintro ⟨ω₀, ωs⟩ st hω hval
      obtain ⟨hω₀, hωs⟩ := mem_support_syncIterTapePMF_succ hω
      have hval1 := validSpanState_stepAllDet (g := g) hG hω₀ hval
      obtain ⟨hq_rec, hr_rec, hval_rec⟩ := ih ωs _ hωs hval1
      have hq1 := numQueries_stepAllDet_le (pairPathOracle G) (le_refl g) ω₀ st hval.comp_disj
      have hr1 := numRounds_stepAllDet_le (pairPathOracle G) d c g ω₀ st
      rw [numQueries_iterSyncDet_succ, numRounds_iterSyncDet_succ, eval_iterSyncDet_succ]
      refine ⟨?_, by omega, hval_rec⟩
      calc _ ≤ max g (2 * c + 196) * n + max g (2 * c + 196) * k * n := Nat.add_le_add hq1 hq_rec
        _ = max g (2 * c + 196) * (k + 1) * n := by ring
  refine ⟨?_, ?_⟩
  · let goodAlg : Set (ParQueryAlg (V × V) (Digraph V)) :=
      {a | let E := ParQueryAlg.eval (pairPathOracle G) a; E ≤ G ∧ IsArborescence E r}
    by_cases hn1 : n = 1
    · have hT1 : 1 ≤ T := by
        rw [show T = spanNumSteps d α N from rfl, spanNumSteps_eq]
        exact le_max_left _ _
      have hcard_le : Fintype.card V ≤ g := by
        have := spanBaseThreshold_ge_64 c d
        omega
      have hsup_good : (syncIterTapePMF V d T).support ⊆
          (learnSpanningTreeDet d c g T r) ⁻¹' goodAlg := by
        intro ω hω
        have hvalF := (hdet_bounds T ω ([(Finset.univ, r)], []) hω hinit).2.2
        have hnil := iterSyncDet_nil_of_card_le G d c g r hcard_le T hT1 ω
        simpa [goodAlg, eval_learnSpanningTreeDet] using hvalF.isArborescence_of_nil hG hnil
      have hprob1 : (alg.toOuterMeasure goodAlg).toReal = 1 := by
        rw [show alg = learnSpanningTreeWithN d c α N r from rfl,
          learnSpanningTreeWithN_eq, PMF.toOuterMeasure_map_apply]
        exact toOuterMeasure_eq_one_of_support_subset (syncIterTapePMF V d T) hsup_good
      rw [hprob1]
      have : (0 : ℝ) ≤ 1 / ((N : ℝ) ^ α) := by positivity
      linarith
    · have hn2 : 2 ≤ n := by omega
      have hN2 : 2 ≤ N := le_trans hn2 hN
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hn_le_NR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := half_le_log_of_two_le hN2
      let badX : V → Set (SyncIterTape V d T) := fun x =>
        {ω | 0 < activeSize x (ParQueryAlg.eval (pairPathOracle G)
          (iterSyncDet d c g T ω ([(Finset.univ, r)], [])))}
      have hbad_sub : ((learnSpanningTreeDet d c g T r) ⁻¹' goodAlgᶜ) ∩
          (syncIterTapePMF V d T).support ⊆ ⋃ x ∈ (Finset.univ : Finset V), badX x := by
        rintro ω ⟨hfail, hω⟩
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_univ, not_exists, badX, Set.mem_ofPred_eq,
          not_lt, Nat.le_zero] at hnot
        have hvalF := (hdet_bounds T ω ([(Finset.univ, r)], []) hω hinit).2.2
        have hnil : (ParQueryAlg.eval (pairPathOracle G)
            (iterSyncDet d c g T ω ([(Finset.univ, r)], []))).1 = [] := by
          cases hact : (ParQueryAlg.eval (pairPathOracle G)
              (iterSyncDet d c g T ω ([(Finset.univ, r)], []))).1 with
          | nil => rfl
          | cons comp rest =>
            exfalso
            have hcomp_m : comp ∈ (ParQueryAlg.eval (pairPathOracle G)
                (iterSyncDet d c g T ω ([(Finset.univ, r)], []))).1 :=
              hact ▸ List.mem_cons_self
            obtain ⟨hrU, -⟩ := hvalF.comp_valid comp hcomp_m
            have h0 := hnot comp.2 trivial
            unfold activeSize at h0
            cases hf : (ParQueryAlg.eval (pairPathOracle G)
                (iterSyncDet d c g T ω ([(Finset.univ, r)], []))).1.find?
                (fun c' => decide (comp.2 ∈ c'.1)) with
            | none => exact List.find?_eq_none.mp hf comp hcomp_m (decide_eq_true hrU)
            | some c' =>
              rw [hf] at h0
              dsimp only at h0
              have hmem_c' : comp.2 ∈ c'.1 := mem_of_find_comp_eq_some hf
              have hpos_c' : 0 < c'.1.card := Finset.card_pos.mpr ⟨comp.2, hmem_c'⟩
              omega
        exact hfail
          (by simpa [goodAlg, eval_learnSpanningTreeDet] using hvalF.isArborescence_of_nil hG hnil)
      have hbadX_le : ∀ x : V, ((syncIterTapePMF V d T).toOuterMeasure (badX x)).toReal ≤
          1 / ((N : ℝ) ^ (α + 1)) := by
        intro x
        let k := ⌈((d : ℝ) + 2) * Real.log (N : ℝ)⌉₊
        let stepMod : ℕ → SpanState V → PMF (SpanState V × Bool) := fun t st =>
          if ValidSpanState G r d c st then spanStepProcess G d c g x t st
          else PMF.pure (st, true)
        have hiter_eq : ∀ (m : ℕ) (st : SpanState V), ValidSpanState G r d c st →
            iterProcess stepMod m st = iterProcess (spanStepProcess G d c g x) m st := by
          intro m
          induction m with
          | zero => intro _ _; rw [iterProcess_zero, iterProcess_zero]
          | succ m ihm =>
            intro st hval
            rw [iterProcess_succ, iterProcess_succ]
            have hsm : stepMod m st = spanStepProcess G d c g x m st := by
              simp [stepMod, hval]
            rw [hsm]
            refine pmf_bind_congr_support _ _ _ fun ⟨st₁, b⟩ hmem => ?_
            rw [spanStepProcess, PMF.mem_support_map_iff] at hmem
            obtain ⟨ω, hω, hEq⟩ := hmem
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            dsimp only
            rw [ihm _ (validSpanState_stepAllDet (g := g) hG hω hval)]
        have hstep_ge : ∀ (t : ℕ) (st : SpanState V),
            (1 : ℝ) / (4 * (d : ℝ)) ≤
              ((stepMod t st).toOuterMeasure {p : SpanState V × Bool | p.2 = true}).toReal := by
          intro t st
          dsimp only [stepMod]
          split_ifs with hv
          · exact spanStepProcess_prob_ge hd (le_refl g) x t st hv
          · rw [PMF.toOuterMeasure_pure_apply,
              ite_eq_left (show (st, true) ∈ {p : SpanState V × Bool | p.2 = true} from rfl)]
            simp only [ENNReal.toReal_one]
            rw [div_le_one (by positivity)]
            have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
        have h14d_le1 : (1 : ℝ) / (4 * (d : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have htail := adaptive_bernoulli_tail_le stepMod h14d_le1 hstep_ge T k
          ([(Finset.univ, r)], [])
        rw [hiter_eq T _ hinit] at htail
        have hcontr_lt1 : (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ (k + 1) * (N : ℝ) < 1 := by
          have hq : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤ Real.exp (-(1 / ((d : ℝ) + 2))) := by
            have h1 := Real.add_one_le_exp (-(1 / ((d : ℝ) + 2)))
            have h2 : -(1 / ((d : ℝ) + 2)) + 1 = ((d : ℝ) + 1) / ((d : ℝ) + 2) := by
              field_simp; ring
            linarith
          have hpow : (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ (k + 1) ≤
              Real.exp (-((k + 1 : ℕ) : ℝ) / ((d : ℝ) + 2)) := by
            calc _ ≤ (Real.exp (-(1 / ((d : ℝ) + 2)))) ^ (k + 1) :=
                  pow_le_pow_left₀ (by positivity) hq (k + 1)
              _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(1 / ((d : ℝ) + 2)))) :=
                  (Real.exp_nat_mul _ _).symm
              _ = Real.exp (-((k + 1 : ℕ) : ℝ) / ((d : ℝ) + 2)) := by congr 1; ring
          have hk_gt : ((d : ℝ) + 2) * Real.log (N : ℝ) < ((k + 1 : ℕ) : ℝ) := by
            have := Nat.le_ceil (((d : ℝ) + 2) * Real.log (N : ℝ))
            push_cast; linarith
          have hexp_lt : Real.exp (-((k + 1 : ℕ) : ℝ) / ((d : ℝ) + 2)) < (N : ℝ)⁻¹ := by
            rw [← Real.exp_log hN_posR, ← Real.exp_neg]
            refine Real.exp_lt_exp.mpr ?_
            have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
            rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hd2]
            linarith
          have hlt := lt_of_le_of_lt hpow hexp_lt
          calc (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ (k + 1) * (N : ℝ)
              < (N : ℝ)⁻¹ * (N : ℝ) := mul_lt_mul_of_pos_right hlt hN_posR
            _ = 1 := inv_mul_cancel₀ hN_posR.ne'
        have hbad_le_tail : ((syncIterTapePMF V d T).toOuterMeasure (badX x)).toReal ≤
            ((iterProcess (spanStepProcess G d c g x) T ([(Finset.univ, r)], [])).toOuterMeasure
              {p : SpanState V × ℕ | p.2 ≤ k}).toReal := by
          have h1 : (syncIterTapePMF V d T).toOuterMeasure (badX x) =
              ((iterProcess (spanStepProcess G d c g x) T ([(Finset.univ, r)], [])).map
                Prod.fst).toOuterMeasure {st' | 0 < activeSize x st'} := by
            rw [iterProcess_spanStep_map_fst, PMF.toOuterMeasure_map_apply]
            rfl
          rw [h1, PMF.toOuterMeasure_map_apply]
          set μ := iterProcess (spanStepProcess G d c g x) T ([(Finset.univ, r)], [])
          have hsub_p : (Prod.fst ⁻¹' {st' | 0 < activeSize x st'}) ∩ μ.support ⊆
              {p : SpanState V × ℕ | p.2 ≤ k} := by
            rintro ⟨st', cnt⟩ ⟨hpos, hmem⟩
            simp only [Set.mem_ofPred_eq]
            by_contra hgt
            have hge : k + 1 ≤ cnt := Nat.lt_of_not_ge hgt
            have hgeo := (iterProcess_spanStep_support hG x T _ hinit ⟨st', cnt⟩ hmem).2
            have has0 : (activeSize x ([(Finset.univ, r)], []) : ℝ) = (n : ℝ) := by
              simp [activeSize, n]
            rw [has0] at hgeo
            have hq1 : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hpow_le : (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ cnt ≤
                (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ (k + 1) :=
              pow_le_pow_of_le_one (by positivity) hq1 hge
            have hlt1 : (activeSize x st' : ℝ) < 1 :=
              lt_of_le_of_lt
                (hgeo.trans (mul_le_mul hpow_le hn_le_NR hn_posR.le (by positivity)))
                hcontr_lt1
            have hge1 : (1 : ℝ) ≤ (activeSize x st' : ℝ) := by exact_mod_cast hpos
            linarith
          rw [← toOuterMeasure_inter_support μ]
          exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub_p)
        have hexp_bound : (2 : ℝ) ^ k * Real.exp (-((1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2)) ≤
            1 / ((N : ℝ) ^ (α + 1)) := by
          have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
            calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2le k
              _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
              _ = Real.exp (k : ℝ) := by ring_nf
          have hk_le : (k : ℝ) ≤ (((d : ℝ) + 2) + 2) * Real.log (N : ℝ) := by
            have hk_lt : (k : ℝ) < ((d : ℝ) + 2) * Real.log (N : ℝ) + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            linarith
          have hT_ge :
              8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) * Real.log (N : ℝ) ≤ (T : ℝ) := by
            rw [show T = spanNumSteps d α N from rfl, spanNumSteps_eq]
            exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
          have hrate : (((d : ℝ) + 2) + (α : ℝ) + 3) * Real.log (N : ℝ) ≤
              (1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2 := by
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
            have h1 : (1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2 = (T : ℝ) / (8 * (d : ℝ)) := by ring
            rw [h1, le_div_iff₀ (by positivity)]
            linarith
          calc (2 : ℝ) ^ k * Real.exp (-((1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2))
              ≤ Real.exp (k : ℝ) * Real.exp (-((1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right h2k (Real.exp_pos _).le
            _ = Real.exp ((k : ℝ) - (1 : ℝ) / (4 * (d : ℝ)) * (T : ℝ) / 2) := by
                rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-(((α + 1 : ℕ) : ℝ) * Real.log (N : ℝ))) := by
                refine Real.exp_le_exp.mpr ?_
                push_cast
                linarith
            _ = 1 / ((N : ℝ) ^ (α + 1)) := by
                rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div]
        exact hbad_le_tail.trans (htail.trans hexp_bound)
      have hcompl_le : (alg.toOuterMeasure goodAlgᶜ).toReal ≤ 1 / ((N : ℝ) ^ α) := by
        rw [show alg = learnSpanningTreeWithN d c α N r from rfl,
          learnSpanningTreeWithN_eq, PMF.toOuterMeasure_map_apply]
        set μ := syncIterTapePMF V d T
        rw [← toOuterMeasure_inter_support μ]
        have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hbad_sub)
        have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ badX
        have h3 : ∑ x ∈ (Finset.univ : Finset V), (μ.toOuterMeasure (badX x)).toReal ≤
            ∑ _x ∈ (Finset.univ : Finset V), (1 / ((N : ℝ) ^ (α + 1))) :=
          Finset.sum_le_sum fun x _ => hbadX_le x
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
        have h4 : (n : ℝ) * (1 / ((N : ℝ) ^ (α + 1))) ≤ 1 / ((N : ℝ) ^ α) := by
          calc (n : ℝ) * (1 / ((N : ℝ) ^ (α + 1)))
              ≤ (N : ℝ) * (1 / ((N : ℝ) ^ (α + 1))) :=
                mul_le_mul_of_nonneg_right hn_le_NR (by positivity)
            _ = 1 / ((N : ℝ) ^ α) := by rw [pow_succ]; field_simp
        exact h1.trans (h2.trans (h3.trans h4))
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl alg goodAlg
      linarith
  · intro a ha
    rw [show alg = learnSpanningTreeWithN d c α N r from rfl,
      learnSpanningTreeWithN_eq, PMF.mem_support_map_iff] at ha
    obtain ⟨ω, hω, rfl⟩ := ha
    obtain ⟨hq, hr, -⟩ := hdet_bounds T ω ([(Finset.univ, r)], []) hω hinit
    rw [numQueries_learnSpanningTreeDet, numRounds_learnSpanningTreeDet]
    exact ⟨hq, hr⟩

/-- **Explicit specification of Algorithm 5 (`alg:spanning-tree`) at native scale `N = |V|`**:
for any constants `d ≥ 2`, `c`, and target failure exponent `α`, on every finite rooted DAG
`G = (V, E)` with root `r`, `MaxDegreeLe G d`, and `HasBoundedPathsFromRoot G r c`:
1. `learnSpanningTreeAlg d c α r` returns a spanning arborescence `T ≤ G` rooted at `r` with
   probability at least `1 - 1 / |V|^α`.
2. Deterministically on every tape in its support, it uses at most
   `max g (2 c + 196) * spanNumSteps d α |V| * |V|` (`O(|V| log |V|)`) path queries in at most
   `18 * spanNumSteps d α |V|` (`O(log |V|)`) parallel rounds. -/
theorem learnSpanningTree_spec [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r : V}
    {d c α : ℕ} (hd : 2 ≤ d) (hG : IsRootedDAG G r) (hdeg : MaxDegreeLe G d)
    (hbd : HasBoundedPathsFromRoot G r c) :
    let g := spanBaseThreshold c d
    let T := spanNumSteps d α (Fintype.card V)
    let alg := learnSpanningTreeAlg d c α r
    (1 - 1 / ((Fintype.card V : ℝ) ^ α) ≤
      (alg.toOuterMeasure {a |
        let E := ParQueryAlg.eval (pairPathOracle G) a
        E ≤ G ∧ IsArborescence E r}).toReal) ∧
    (∀ a ∈ alg.support,
      ParQueryAlg.numQueries (pairPathOracle G) a ≤
        max g (2 * c + 196) * T * Fintype.card V ∧
      ParQueryAlg.numRounds (pairPathOracle G) a ≤ 18 * T) := by
  dsimp only
  rw [learnSpanningTreeAlg_eq]
  exact learnSpanningTreeWithN_spec (α := α) hd (le_refl _) hG hdeg hbd

/-- **Theorem `thm:DAG-complexity` (`main.tex:799-805, 1268-1284`)**:
for any constant maximum degree `d ≥ 2`, constant root-to-vertex path bound `c`, and target
high-probability exponent `α`, there exist explicit constants `Q_const, R_const` such that
Algorithm 5 (`learnSpanningTreeAlg`) learns a spanning arborescence `T ≤ G` of every finite
degree-`d` rooted DAG `G = (V, E)` with at most `c` directed paths from `r` to every vertex with
probability at least `1 - 1 / |V|^α`, using deterministically at most
`Q_const * |V| * max 1 ⌈log |V|⌉₊` (`O(n log n)`) path queries in at most
`R_const * max 1 ⌈log |V|⌉₊` (`O(log n)`) parallel rounds. -/
theorem thm_DAG_complexity (d c α : ℕ) (hd : 2 ≤ d) :
    ∃ (Q_const R_const : ℕ),
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r : V},
        IsRootedDAG G r →
        MaxDegreeLe G d →
        HasBoundedPathsFromRoot G r c →
        (1 - 1 / ((Fintype.card V : ℝ) ^ α) ≤
          ((learnSpanningTreeAlg d c α r).toOuterMeasure
            {a | let E := ParQueryAlg.eval (pairPathOracle G) a
                 E ≤ G ∧ IsArborescence E r}).toReal) ∧
        (∀ a ∈ (learnSpanningTreeAlg d c α r).support,
          ParQueryAlg.numQueries (pairPathOracle G) a ≤
            Q_const * Fintype.card V * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ ∧
          ParQueryAlg.numRounds (pairPathOracle G) a ≤
            R_const * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊) := by
  let g := spanBaseThreshold c d
  let Kstep := 8 * d * (d + α + 5) + 1
  refine ⟨max g (2 * c + 196) * Kstep, 18 * Kstep, ?_⟩
  intro V _ _ _ G r hG hdeg hbd
  obtain ⟨hprob, hsupp⟩ := learnSpanningTree_spec (α := α) hd hG hdeg hbd
  refine ⟨hprob, fun a ha => ?_⟩
  obtain ⟨hq, hr⟩ := hsupp a ha
  have hT_le : spanNumSteps d α (Fintype.card V) ≤
      Kstep * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ := by
    rw [spanNumSteps_eq]
    refine max_le ?_ ?_
    · exact Nat.le_mul_of_pos_left _ (by omega) |> le_trans (le_max_left 1 _)
    · have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
      set M : ℕ := max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊
      have hceil_R : (⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) *
          Real.log (Fintype.card V : ℝ)⌉₊ : ℝ) ≤ ((Kstep * M : ℕ) : ℝ) := by
        have hlt : (⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) *
            Real.log (Fintype.card V : ℝ)⌉₊ : ℝ) <
            8 * (d : ℝ) * (((d : ℝ) + 2) + (α : ℝ) + 3) *
              Real.log (Fintype.card V : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hlog_le : Real.log (Fintype.card V : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h1_le : (1 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_max_left 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊
        rw [Nat.cast_mul]
        have hK : (Kstep : ℝ) = 8 * (d : ℝ) * ((d : ℝ) + (α : ℝ) + 5) + 1 := by
          push_cast [Kstep]; ring
        rw [hK]
        have hmul := mul_le_mul_of_nonneg_left hlog_le
          (show (0 : ℝ) ≤ 8 * (d : ℝ) * ((d : ℝ) + (α : ℝ) + 5) by positivity)
        linarith
      exact_mod_cast hceil_R
  refine ⟨?_, ?_⟩
  · calc ParQueryAlg.numQueries (pairPathOracle G) a
        ≤ max g (2 * c + 196) * spanNumSteps d α (Fintype.card V) * Fintype.card V := hq
      _ ≤ max g (2 * c + 196) * (Kstep * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊) *
            Fintype.card V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT_le)
      _ = max g (2 * c + 196) * Kstep * Fintype.card V *
            max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ := by ring
  · calc ParQueryAlg.numRounds (pairPathOracle G) a
        ≤ 18 * spanNumSteps d α (Fintype.card V) := hr
      _ ≤ 18 * (Kstep * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊) := Nat.mul_le_mul_left _ hT_le
      _ = 18 * Kstep * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ := by ring

end Convergence

end Papers.arxiv_2208_04216
