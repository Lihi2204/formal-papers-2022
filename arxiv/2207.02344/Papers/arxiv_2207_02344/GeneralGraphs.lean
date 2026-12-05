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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.GeneralUpper

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Randomized Lower Bound & Theorem 1 (Section 4.3)

Formalization of Section 4.3 (`main.tex:499-518`) and Theorem 1 (`main.tex:170-172`) of
Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `starLowerBoundDist`: Yao hard distribution `𝒟` over Star graphs (Section 4.3).

## Main results

* `det_star_lower_bound_quantitative`: explicit distributional success-probability upper bound
  against `starLowerBoundDist`.
* `lemma_rand_general_lower`, `lemma_rand_general_lower_univ`: Lemma `\label{thm:LRgeneral}`
  (`main.tex:502-517`), `Ω(n / log₂² n)` randomized lower bound holding on Star graphs.
* `theorem_general`: Theorem 1 (`\label{thm:General}`, `main.tex:170-172`).
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section GeneralRandomizedLower

/-- Yao hard distribution `𝒟` over Star graphs on `V` (`main.tex:508`): choose center `v ∈ V`
uniformly at random, and independently include each leaf `u ∈ V \ {v}` with probability
`1 / ln n`. -/
noncomputable def starLowerBoundDist (V : Type*) [Fintype V] (hn : 3 ≤ Fintype.card V) :
    PMF (SimpleGraph V) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hln_gt1 : (1 : ℝ) < Real.log (Fintype.card V : ℝ) := by
    have h3 : Real.exp 1 < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Fintype.card V : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3
  let p : ℝ≥0 := ⟨1 / Real.log (Fintype.card V : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    change 1 / Real.log (Fintype.card V : ℝ) ≤ 1
    rw [div_le_one (by linarith)]
    exact hln_gt1.le
  exact (Cslib.Probability.PMF.uniformOfFintype V).bind fun v =>
    (subsetPMF p hp (Finset.univ.erase v)).map fun S => starGraph v S

lemma starLowerBoundDist_support (V : Type*) [Fintype V] (hn : 3 ≤ Fintype.card V) :
    ∀ G ∈ (starLowerBoundDist V hn).support, IsStarGraph G := by
  intro G hG
  unfold starLowerBoundDist at hG
  rw [PMF.mem_support_bind_iff] at hG
  rcases hG with ⟨v, _, hG⟩
  rw [PMF.mem_support_map_iff] at hG
  rcases hG with ⟨S, _, rfl⟩
  exact isStarGraph_starGraph v S

/-- Quantitative distributional upper bound on the success probability of any deterministic
non-adaptive algorithm `alg` against `starLowerBoundDist` (`main.tex:510-516`). -/
theorem det_star_lower_bound_quantitative {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) :
    1 - ((starLowerBoundDist V hn).toOuterMeasure {G | ¬ FindsEdge G (alg.eval G)}).toReal ≤
      Real.exp (-(((Fintype.card V : ℝ) - 1) / Real.log (Fintype.card V : ℝ))) +
      (alg.numQueries : ℝ) * (10 * (Real.log (Fintype.card V : ℝ)) ^ 2 + 1) / (Fintype.card V : ℝ) +
      (alg.numQueries : ℝ) / ((Fintype.card V : ℝ) ^ 10) +
      1 / Real.log (Fintype.card V : ℝ) := by
  classical
  set n := Fintype.card V
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hln_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (n : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  let p : ℝ≥0 := ⟨1 / Real.log (n : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    change 1 / Real.log (n : ℝ) ≤ 1
    rw [div_le_one hln_pos]; exact hln_gt1.le
  let T : ℕ := Nat.ceil (10 * (Real.log (n : ℝ)) ^ 2)
  have hT_ge : 10 * (Real.log (n : ℝ)) ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsucc_eq :
      1 - ((starLowerBoundDist V hn).toOuterMeasure {G | ¬ FindsEdge G (alg.eval G)}).toReal =
      ((starLowerBoundDist V hn).toOuterMeasure {G | FindsEdge G (alg.eval G)}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (starLowerBoundDist V hn)
      {G | FindsEdge G (alg.eval G)}
    change ((starLowerBoundDist V hn).toOuterMeasure {G | FindsEdge G (alg.eval G)}).toReal +
      ((starLowerBoundDist V hn).toOuterMeasure {G | ¬ FindsEdge G (alg.eval G)}).toReal = 1 at hadd
    linarith
  rw [hsucc_eq]
  have hbind : ((starLowerBoundDist V hn).toOuterMeasure {G | FindsEdge G (alg.eval G)}).toReal =
      ∑ v : V, ((n : ℝ)⁻¹) *
        ((subsetPMF p hp (Finset.univ.erase v)).toOuterMeasure
          {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}).toReal := by
    unfold starLowerBoundDist
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rfl
  rw [hbind]
  let smallHit (v : V) : Prop :=
    ∃ i : Fin alg.numQueries, (alg.queries i).card ≤ T ∧ v ∈ alg.queries i
  have hper_v : ∀ v : V,
      ((subsetPMF p hp (Finset.univ.erase v)).toOuterMeasure
        {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}).toReal ≤
      (if smallHit v then (1 : ℝ) else 0) +
      Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) +
      (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) +
      1 / Real.log (n : ℝ) := by
    intro v
    by_cases hsm : smallHit v
    · simp only [hsm, ↓reduceIte]
      have hle1 : ((subsetPMF p hp (Finset.univ.erase v)).toOuterMeasure
          {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top
          (Cslib.Probability.PMF.toOuterMeasure_le_one (subsetPMF p hp (Finset.univ.erase v))
            {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))})
        simpa using this
      have h1 : (0 : ℝ) ≤ Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) := (Real.exp_pos _).le
      have h2 : (0 : ℝ) ≤ (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) := by positivity
      have h3 : (0 : ℝ) ≤ 1 / Real.log (n : ℝ) := by positivity
      linarith
    · simp only [hsm, ↓reduceIte, zero_add]
      let μv := subsetPMF p hp (Finset.univ.erase v)
      let canonAns : Fin alg.numQueries → Bool :=
        fun i => decide (T < (alg.queries i).card ∧ v ∈ alg.queries i)
      let outv : Option (Sym2 V) := alg.decode canonAns
      let E_empty : Set (Finset V) := {S | S = ∅}
      let E_largeMiss (i : Fin alg.numQueries) : Set (Finset V) :=
        {S | T < (alg.queries i).card ∧ v ∈ alg.queries i ∧
          Disjoint ((alg.queries i).erase v) S}
      let E_guess : Set (Finset V) :=
        {S | ∃ e ∈ (starGraph v S).edgeSet, outv = some e}
      have hcov : ∀ S ∈ μv.support,
          FindsEdge (starGraph v S) (alg.eval (starGraph v S)) →
          S ∈ E_empty ∪ (⋃ i : Fin alg.numQueries, E_largeMiss i) ∪ E_guess := by
        intro S hS_supp hfe
        have hS_sub : S ⊆ Finset.univ.erase v := by
          by_contra hnot
          exact hS_supp (subsetPMF_apply_of_not_subset p hp _ S hnot)
        have hvS : v ∉ S := fun hv => (Finset.mem_erase.mp (hS_sub hv)).1 rfl
        by_cases hS0 : S = ∅
        · exact Or.inl (Or.inl hS0)
        · by_cases hlm : ∃ i : Fin alg.numQueries, S ∈ E_largeMiss i
          · rcases hlm with ⟨i, hi⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩))
          · right
            have hans : alg.answers (starGraph v S) = canonAns := by
              funext i
              apply Bool.eq_iff_iff.mpr
              simp only [DetNonAdaptiveAlg.answers_apply, canonAns, decide_eq_true_eq,
                isQuery_eq_true_iff]
              constructor
              · rintro ⟨a, ha, b, hb, hab⟩
                rcases hab.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · refine ⟨?_, ha⟩
                  by_contra hle; push Not at hle
                  exact hsm ⟨i, hle, ha⟩
                · refine ⟨?_, hb⟩
                  by_contra hle; push Not at hle
                  exact hsm ⟨i, hle, hb⟩
              · rintro ⟨hT, hvQ⟩
                have hnotm : S ∉ E_largeMiss i := fun hm => hlm ⟨i, hm⟩
                simp only [E_largeMiss, Set.mem_ofPred_eq, hT, hvQ, true_and] at hnotm
                rw [Finset.not_disjoint_iff] at hnotm
                rcases hnotm with ⟨u, huQ, huS⟩
                exact ⟨v, hvQ, u, Finset.mem_of_mem_erase huQ,
                  (Finset.ne_of_mem_erase huQ).symm, Or.inl ⟨rfl, huS⟩⟩
            have heval : alg.eval (starGraph v S) = outv := by
              rw [DetNonAdaptiveAlg.eval_eq_decode, hans]
            rw [heval] at hfe
            rcases Finset.nonempty_iff_ne_empty.mpr hS0 with ⟨u, huS⟩
            have huv : v ≠ u := fun h => hvS (h ▸ huS)
            have hG_ne : (starGraph v S).edgeSet.Nonempty :=
              ⟨s(v, u), huv, Or.inl ⟨rfl, huS⟩⟩
            exact (findsEdge_iff_of_nonempty hG_ne outv).mp hfe
      have hunion_enn :
          μv.toOuterMeasure {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))} ≤
          μv.toOuterMeasure E_empty +
          μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i) +
          μv.toOuterMeasure E_guess := by
        calc μv.toOuterMeasure {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}
            ≤ μv.toOuterMeasure (E_empty ∪ (⋃ i : Fin alg.numQueries, E_largeMiss i) ∪ E_guess) :=
              toOuterMeasure_mono_on_support μv hcov
          _ ≤ μv.toOuterMeasure (E_empty ∪ (⋃ i : Fin alg.numQueries, E_largeMiss i)) +
              μv.toOuterMeasure E_guess := MeasureTheory.measure_union_le _ _
          _ ≤ μv.toOuterMeasure E_empty +
              μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i) +
              μv.toOuterMeasure E_guess := by
              gcongr; exact MeasureTheory.measure_union_le _ _
      have hunion_real :
          (μv.toOuterMeasure {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}).toReal ≤
          (μv.toOuterMeasure E_empty).toReal +
          (μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i)).toReal +
          (μv.toOuterMeasure E_guess).toReal := by
        have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top μv E_empty
        have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top μv
          (⋃ i : Fin alg.numQueries, E_largeMiss i)
        have hne3 := Cslib.Probability.PMF.toOuterMeasure_ne_top μv E_guess
        have h12 : μv.toOuterMeasure E_empty +
            μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩
        have h123 : μv.toOuterMeasure E_empty +
            μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i) +
            μv.toOuterMeasure E_guess ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h12, hne3⟩
        have hmono := ENNReal.toReal_mono h123 hunion_enn
        rwa [ENNReal.toReal_add h12 hne3, ENNReal.toReal_add hne1 hne2] at hmono
      have hbound_empty : (μv.toOuterMeasure E_empty).toReal ≤
          Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) := by
        have hsub : E_empty ⊆ {S | (∅ : Finset V) ⊆ S ∧ Disjoint (Finset.univ.erase v) S} := by
          intro S hS; rw [Set.mem_ofPred_eq] at hS ⊢; subst hS; simp
        have hIE := subsetPMF_include_exclude p hp (A := Finset.univ.erase v)
          (I := ∅) (O := Finset.univ.erase v) (Finset.empty_subset _) Finset.Subset.rfl
          (Finset.disjoint_empty_left _)
        have hcard_er : (Finset.univ.erase v).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        calc (μv.toOuterMeasure E_empty).toReal
            ≤ (μv.toOuterMeasure {S | (∅ : Finset V) ⊆ S ∧
                Disjoint (Finset.univ.erase v) S}).toReal :=
              ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                (μv.toOuterMeasure.mono hsub)
          _ = (p : ℝ) ^ (∅ : Finset V).card * (1 - (p : ℝ)) ^ (Finset.univ.erase v).card := hIE
          _ = (1 - (p : ℝ)) ^ (n - 1) := by rw [Finset.card_empty, pow_zero, one_mul, hcard_er]
          _ ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * (p : ℝ)) := one_sub_pow_le_exp hp (n - 1)
          _ = Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) := by
              congr 1
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              change -((n : ℝ) - 1) * (1 / Real.log (n : ℝ)) = _
              ring
      have hbound_large :
          (μv.toOuterMeasure (⋃ i : Fin alg.numQueries, E_largeMiss i)).toReal ≤
          (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) := by
        have hbi : (⋃ i : Fin alg.numQueries, E_largeMiss i) =
            ⋃ i ∈ (Finset.univ : Finset (Fin alg.numQueries)), E_largeMiss i := by
          ext S; simp
        rw [hbi]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μv Finset.univ
          E_largeMiss).trans ?_
        calc ∑ i ∈ (Finset.univ : Finset (Fin alg.numQueries)),
              (μv.toOuterMeasure (E_largeMiss i)).toReal
            ≤ ∑ _i ∈ (Finset.univ : Finset (Fin alg.numQueries)), (1 / ((n : ℝ) ^ 10)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hcond : T < (alg.queries i).card ∧ v ∈ alg.queries i
              · let Oi : Finset V := (alg.queries i).erase v
                have hOi_sub : Oi ⊆ Finset.univ.erase v := by
                  intro x hx
                  exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩
                have hOi_card : T ≤ Oi.card := by
                  rw [Finset.card_erase_of_mem hcond.2]; omega
                have hsub : E_largeMiss i ⊆ {S | (∅ : Finset V) ⊆ S ∧ Disjoint Oi S} := by
                  intro S hS; exact ⟨Finset.empty_subset _, hS.2.2⟩
                have hIE := subsetPMF_include_exclude p hp (Finset.empty_subset _) hOi_sub
                  (Finset.disjoint_empty_left _)
                calc (μv.toOuterMeasure (E_largeMiss i)).toReal
                    ≤ (μv.toOuterMeasure {S | (∅ : Finset V) ⊆ S ∧ Disjoint Oi S}).toReal :=
                      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                        (μv.toOuterMeasure.mono hsub)
                  _ = (1 - (p : ℝ)) ^ Oi.card := by
                      rw [hIE, Finset.card_empty, pow_zero, one_mul]
                  _ ≤ (1 - (p : ℝ)) ^ T :=
                      pow_le_pow_of_le_one (by linarith [show (p : ℝ) ≤ 1 from hp])
                        (by linarith [p.coe_nonneg]) hOi_card
                  _ ≤ Real.exp (-(T : ℝ) * (p : ℝ)) := one_sub_pow_le_exp hp T
                  _ ≤ Real.exp (-(10 * Real.log (n : ℝ))) := by
                      apply Real.exp_le_exp.mpr
                      have hmul : 10 * Real.log (n : ℝ) ≤ (T : ℝ) * (1 / Real.log (n : ℝ)) := by
                        rw [mul_one_div, le_div_iff₀ hln_pos]
                        nlinarith
                      change -(T : ℝ) * (1 / Real.log (n : ℝ)) ≤ _
                      linarith
                  _ = 1 / ((n : ℝ) ^ 10) := by
                      rw [Real.exp_neg,
                        show (10 : ℝ) * Real.log (n : ℝ) = ((10 : ℕ) : ℝ) * Real.log (n : ℝ) by
                          norm_num,
                        Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
              · have hempty : E_largeMiss i = ∅ := by
                  ext S; simp only [E_largeMiss, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                    iff_false]
                  intro ⟨h1, h2, _⟩; exact hcond ⟨h1, h2⟩
                rw [hempty, show μv.toOuterMeasure ∅ = 0 from μv.toOuterMeasure.empty,
                  ENNReal.toReal_zero]
                positivity
          _ = (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hbound_guess : (μv.toOuterMeasure E_guess).toReal ≤ 1 / Real.log (n : ℝ) := by
        cases hout : outv with
        | none =>
          have h0 : E_guess = ∅ := by ext S; simp [E_guess, hout]
          rw [h0, show μv.toOuterMeasure ∅ = 0 from μv.toOuterMeasure.empty, ENNReal.toReal_zero]
          positivity
        | some e =>
          induction e using Sym2.ind with
          | _ a b =>
            by_cases hav : a = v
            · subst hav
              by_cases hbv : b = a
              · subst hbv
                have h0 : E_guess = ∅ := by
                  ext S; simp only [E_guess, hout, Option.some.injEq, Set.mem_ofPred_eq,
                    Set.mem_empty_iff_false, iff_false]
                  rintro ⟨e', he', rfl⟩; exact (starGraph b S).loopless.irrefl b he'
                rw [h0, show μv.toOuterMeasure ∅ = 0 from μv.toOuterMeasure.empty,
                  ENNReal.toReal_zero]
                positivity
              · have hsub : E_guess ⊆ {S | ({b} : Finset V) ⊆ S ∧ Disjoint (∅ : Finset V) S} := by
                  intro S ⟨e', he', hEq⟩
                  rw [hout, Option.some.injEq] at hEq
                  rw [← hEq] at he'
                  have hadj : (starGraph a S).Adj a b := he'
                  refine ⟨Finset.singleton_subset_iff.mpr ?_, Finset.disjoint_empty_left _⟩
                  rcases hadj.2 with ⟨_, hbS⟩ | ⟨hba, _⟩
                  · exact hbS
                  · exact (hbv hba).elim
                have hIE := subsetPMF_include_exclude p hp
                  (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩))
                  (Finset.empty_subset _) (Finset.disjoint_empty_right _)
                calc (μv.toOuterMeasure E_guess).toReal
                    ≤ (μv.toOuterMeasure
                        {S | ({b} : Finset V) ⊆ S ∧ Disjoint (∅ : Finset V) S}).toReal :=
                      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                        (μv.toOuterMeasure.mono hsub)
                  _ = (p : ℝ) := by rw [hIE, Finset.card_singleton, pow_one, Finset.card_empty,
                      pow_zero, mul_one]
                  _ = 1 / Real.log (n : ℝ) := rfl
            · by_cases hbv : b = v
              · subst hbv
                have hsub : E_guess ⊆ {S | ({a} : Finset V) ⊆ S ∧ Disjoint (∅ : Finset V) S} := by
                  intro S ⟨e', he', hEq⟩
                  rw [hout, Option.some.injEq] at hEq
                  rw [← hEq] at he'
                  have hadj : (starGraph b S).Adj a b := he'
                  refine ⟨Finset.singleton_subset_iff.mpr ?_, Finset.disjoint_empty_left _⟩
                  rcases hadj.2 with ⟨hab, _⟩ | ⟨_, haS⟩
                  · exact (hav hab).elim
                  · exact haS
                have hIE := subsetPMF_include_exclude p hp
                  (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hav, Finset.mem_univ _⟩))
                  (Finset.empty_subset _) (Finset.disjoint_empty_right _)
                calc (μv.toOuterMeasure E_guess).toReal
                    ≤ (μv.toOuterMeasure
                        {S | ({a} : Finset V) ⊆ S ∧ Disjoint (∅ : Finset V) S}).toReal :=
                      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                        (μv.toOuterMeasure.mono hsub)
                  _ = (p : ℝ) := by rw [hIE, Finset.card_singleton, pow_one, Finset.card_empty,
                      pow_zero, mul_one]
                  _ = 1 / Real.log (n : ℝ) := rfl
              · have h0 : E_guess = ∅ := by
                  ext S; simp only [E_guess, hout, Option.some.injEq, Set.mem_ofPred_eq,
                    Set.mem_empty_iff_false, iff_false]
                  rintro ⟨e', he', hEq⟩
                  rw [← hEq] at he'
                  have hadj : (starGraph v S).Adj a b := he'
                  rcases hadj.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact hav h1
                  · exact hbv h2
                rw [h0, show μv.toOuterMeasure ∅ = 0 from μv.toOuterMeasure.empty,
                  ENNReal.toReal_zero]
                positivity
      linarith
  have hsmall_count : ((Finset.univ.filter fun v : V => smallHit v).card : ℝ) ≤
      (alg.numQueries : ℝ) * (T : ℝ) := by
    have hsub : Finset.univ.filter (fun v : V => smallHit v) ⊆
        (Finset.univ.filter fun i : Fin alg.numQueries => (alg.queries i).card ≤ T).biUnion
          alg.queries := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨i, hi_card, hv_mem⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_card⟩, hv_mem⟩
    have hcard : (Finset.univ.filter fun v : V => smallHit v).card ≤ alg.numQueries * T := by
      calc (Finset.univ.filter fun v : V => smallHit v).card
          ≤ ((Finset.univ.filter fun i : Fin alg.numQueries => (alg.queries i).card ≤ T).biUnion
              alg.queries).card := Finset.card_le_card hsub
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin alg.numQueries => (alg.queries i).card ≤ T),
              (alg.queries i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin alg.numQueries => (alg.queries i).card ≤ T), T :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ _i : Fin alg.numQueries, T :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = alg.numQueries * T := by simp
    exact_mod_cast hcard
  have hsum_step :
      ∑ v : V, ((n : ℝ)⁻¹) *
        ((subsetPMF p hp (Finset.univ.erase v)).toOuterMeasure
          {S | FindsEdge (starGraph v S) (alg.eval (starGraph v S))}).toReal ≤
      ∑ v : V, ((n : ℝ)⁻¹) *
        ((if smallHit v then (1 : ℝ) else 0) +
          Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) +
          (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) +
          1 / Real.log (n : ℝ)) := by
    refine Finset.sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_left (hper_v v) (by positivity)
  have hsum_eval :
      ∑ v : V, ((n : ℝ)⁻¹) *
        ((if smallHit v then (1 : ℝ) else 0) +
          Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) +
          (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) +
          1 / Real.log (n : ℝ)) =
      ((Finset.univ.filter fun v : V => smallHit v).card : ℝ) / (n : ℝ) +
      Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) +
      (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) +
      1 / Real.log (n : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole]
    have hcard_eq : (Fintype.card V : ℝ) = (n : ℝ) := rfl
    rw [hcard_eq]
    field_simp [hn_pos.ne']
  rw [hsum_eval] at hsum_step
  have hterm_small : ((Finset.univ.filter fun v : V => smallHit v).card : ℝ) / (n : ℝ) ≤
      (alg.numQueries : ℝ) * (10 * (Real.log (n : ℝ)) ^ 2 + 1) / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    calc ((Finset.univ.filter fun v : V => smallHit v).card : ℝ)
        ≤ (alg.numQueries : ℝ) * (T : ℝ) := hsmall_count
      _ ≤ (alg.numQueries : ℝ) * (10 * (Real.log (n : ℝ)) ^ 2 + 1) := by gcongr
  linarith

/-- **Lemma `\label{thm:LRgeneral}`** (`main.tex:502-517`):
Any randomized non-adaptive IS algorithm succeeding with constant probability `1 - ε > 0`
(i.e. failure probability `≤ ε < 1`) requires `Ω(n / log₂² n)` queries, even when the hidden graph
is promised to be a Star graph. -/
theorem lemma_rand_general_lower {ε : ℝ} (hε : ε < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
        RandQueryBound μ q → RandFindsEdge μ {G | IsStarGraph G} ε →
        c * (Fintype.card V : ℝ) / (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ) := by
  let δ : ℝ := 1 - ε
  have hδ : 0 < δ := by linarith
  refine ⟨δ / 14, by positivity, max 300 (Nat.ceil (Real.exp (4 / δ))), ?_⟩
  intro V _ hn μ q hq hsolve
  set n := Fintype.card V
  have hn300 : 300 ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨alg, halg_q, halg_err⟩ := exists_det_of_randFindsEdge hsolve hq
    (starLowerBoundDist V hn3) (starLowerBoundDist_support V hn3)
  have hquant := det_star_lower_bound_quantitative hn3 alg
  have hln_ge : 4 / δ ≤ Real.log (n : ℝ) := by
    have hce : Real.exp (4 / δ) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (4 / δ)) ≤ n := le_trans (le_max_right _ _) hn
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc 4 / δ = Real.log (Real.exp (4 / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hce
  have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hln_ge
  have hinv_ln : 1 / Real.log (n : ℝ) ≤ δ / 4 := by
    rw [div_le_div_iff₀ hln_pos (by norm_num)]
    have := (div_le_iff₀ hδ).mp hln_ge
    linarith
  have hln_sq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) - 1 := by
    have hr_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    have hlog4 : Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.log_rpow hn_pos]; ring
    have hlog_le : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      linarith [Real.log_le_sub_one_of_pos hr_pos]
    have h1 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
      calc (Real.log (n : ℝ)) ^ 2
          ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
        _ = 16 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 16 * Real.sqrt (n : ℝ) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            norm_num
    have h2 : 16 * Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by
      have hnR : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn300
      have hsq_ineq : (16 * Real.sqrt (n : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    exact hsq.trans h2
  have hexp_le : Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) ≤ δ / 4 := by
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h300 : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn300
      linarith
    have hy_pos : 0 < ((n : ℝ) - 1) / Real.log (n : ℝ) := by positivity
    have h1 : Real.exp (-(((n : ℝ) - 1) / Real.log (n : ℝ))) ≤
        1 / (((n : ℝ) - 1) / Real.log (n : ℝ)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hy_pos
        (by linarith [Real.add_one_le_exp (((n : ℝ) - 1) / Real.log (n : ℝ))])
    have h2 : 1 / (((n : ℝ) - 1) / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
      rw [one_div_div, div_le_div_iff₀ hnm1_pos hln_pos]
      nlinarith
    exact h1.trans (h2.trans hinv_ln)
  set L := Real.logb 2 (n : ℝ)
  have hL_ge1 : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 2 ≤ n by omega))
  have hlog_eq : Real.log (n : ℝ) = L * Real.log 2 := by
    change Real.log (n : ℝ) = (Real.log (n : ℝ) / Real.log 2) * Real.log 2
    exact (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
  have h10 : 10 * (Real.log (n : ℝ)) ^ 2 + 1 ≤ 6 * L ^ 2 := by
    rw [hlog_eq]
    have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_sq : (Real.log 2) ^ 2 < 0.5 := by nlinarith
    have hmul : 10 * (L * Real.log 2) ^ 2 = (10 * (Real.log 2) ^ 2) * L ^ 2 := by ring
    have h5 : (10 * (Real.log 2) ^ 2) * L ^ 2 ≤ 5 * L ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hn10 : (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) ≤ (alg.numQueries : ℝ) * L ^ 2 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ 10 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by norm_num)
    have h1 : (alg.numQueries : ℝ) / ((n : ℝ) ^ 10) ≤ (alg.numQueries : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hpow
    have h2 : (alg.numQueries : ℝ) / (n : ℝ) ≤ (alg.numQueries : ℝ) * L ^ 2 / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      calc (alg.numQueries : ℝ) = (alg.numQueries : ℝ) * 1 := (mul_one _).symm
        _ ≤ (alg.numQueries : ℝ) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL2_ge1 (Nat.cast_nonneg _)
    exact h1.trans h2
  have hcomb : δ / 2 ≤ (alg.numQueries : ℝ) * (7 * L ^ 2) / (n : ℝ) := by
    have hq_term : (alg.numQueries : ℝ) * (10 * (Real.log (n : ℝ)) ^ 2 + 1) / (n : ℝ) ≤
        (alg.numQueries : ℝ) * (6 * L ^ 2) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      gcongr
    have hadd_q : (alg.numQueries : ℝ) * (6 * L ^ 2) / (n : ℝ) +
        (alg.numQueries : ℝ) * L ^ 2 / (n : ℝ) =
        (alg.numQueries : ℝ) * (7 * L ^ 2) / (n : ℝ) := by ring
    linarith
  have halg_lb : (δ / 14) * (n : ℝ) / L ^ 2 ≤ (alg.numQueries : ℝ) := by
    have hL2_pos : 0 < L ^ 2 := by positivity
    rw [div_le_iff₀ hL2_pos]
    have hmul := (le_div_iff₀ hn_pos).mp hcomb
    linarith
  exact halg_lb.trans (by exact_mod_cast halg_q)

/-- Corollary of Lemma `\label{thm:LRgeneral}` for the family of all graphs (`Set.univ`). -/
theorem lemma_rand_general_lower_univ {ε : ℝ} (hε : ε < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
        RandQueryBound μ q → RandFindsEdge μ Set.univ ε →
        c * (Fintype.card V : ℝ) / (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ) := by
  obtain ⟨c, hc, N, hN⟩ := lemma_rand_general_lower hε
  refine ⟨c, hc, N, fun V _ hn μ q hq hsolve => hN V hn μ q hq ?_⟩
  intro G _
  exact hsolve G trivial

end GeneralRandomizedLower

section MainTheorem1

/-- **Theorem 1** (`\label{thm:General}`, `main.tex:170-172`):
1. (Upper bound, `Õ(n)` with polynomially small failure probability): for every finite vertex set
   `V` of size `n ≥ 2` and every `c ≥ 1 / ln n`, there exists a randomized non-adaptive IS
   algorithm using at most `c · 500 · n · (log₂ n)³` queries, with zero false positives and failure
   probability at most `n^(-c)` on every hidden graph.
2. (Lower bound, `Ω̃(n)`): for every constant error bound `ε < 1`, any randomized non-adaptive IS
   algorithm failing with probability at most `ε` on all graphs requires `Ω(n / log₂² n)` queries.
-/
theorem theorem_general :
    (∀ (V : Type*) [Fintype V] (_hn : 2 ≤ Fintype.card V) (c : ℝ),
      1 / Real.log (Fintype.card V : ℝ) ≤ c →
      ∃ μ : RandNonAdaptiveAlg V (Option (Sym2 V)),
        (∀ alg ∈ μ.support, (alg.numQueries : ℝ) ≤
          c * 500 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3) ∧
        ZeroFalsePositive μ ∧
        RandFindsEdge μ Set.univ ((Fintype.card V : ℝ) ^ (-c))) ∧
    (∀ ε : ℝ, ε < 1 →
      ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
        ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          RandQueryBound μ q → RandFindsEdge μ Set.univ ε →
          c * (Fintype.card V : ℝ) / (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ)) := by
  refine ⟨fun V _ hn c hc => ⟨randGeneralAlg V hn c, lemma_rand_general_upper V hn hc⟩,
    fun _ hε => lemma_rand_general_lower_univ hε⟩

end MainTheorem1

end Papers.arxiv_2207_02344
