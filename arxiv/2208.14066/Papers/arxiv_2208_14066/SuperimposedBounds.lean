module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2208_14066.BinomialBounds

import TauCeti.Probability.Independence.InfinitePi

/-!
# Probabilistic Existence Bounds for Runlength-Constrained Superimposed Codes

This module formalizes the symmetric Lovász Local Lemma (Lemma 2.6), single-event covering
probability upper bounds (Equations (6) and (7)), the union-bound existence theorem (Remark 2.8,
Equation (9)) and comparison with Agarwal et al. (Equation (10)), and the Lovász Local Lemma
existence theorem (Theorem 2.7 and Equation (11)) from Section II of Della Fiore, Dalai, and
Vaccaro, *Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
(`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos`,
  `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos_of_one_le`,
  `Papers.arxiv_2208_14066.not_lovasz_local_lemma_unshifted_zero`: symmetric Lovász Local Lemma
  under `e * (d + 1) * p ≤ 1` (all `d`) and under `e * d * p ≤ 1` (`1 ≤ d`, symmetric dependency
  graph), plus a 1-event counterexample at `d = 0, p = 1` to `e * d * p ≤ 1`.
- `Papers.arxiv_2208_14066.coveredRunlengthFinset`, `Papers.arxiv_2208_14066.IsColCoveredBy`,
  `Papers.arxiv_2208_14066.card_coveredRunlengthFinset_div_le_choose_div`,
  `Papers.arxiv_2208_14066.card_coveredRunlengthFinset_div_le_pow`: column-cover bad events and
  single-event probability upper bounds (Equations (6) and (7)).
- `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_union_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_union_bound_le`,
  `Papers.arxiv_2208_14066.superimposed_ratio_le_olgica_ratio`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_olgica_bound`:
  union-bound existence theorems (Remark 2.8, Equation (9)) and comparison with Agarwal et al.
  (Equation (10)).
- `Papers.arxiv_2208_14066.not_indep_colCoveredEvent_of_mem_support`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_lll_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_two_of_standBound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_one_of_standBound`,
  `Papers.arxiv_2208_14066.exp_mul_choose_sub_choose_le_mul_choose`,
  `Papers.arxiv_2208_14066.exp_mul_choose_sub_choose_sub_le_mul_choose`,
  `Papers.arxiv_2208_14066.counterexample_superimposed_k_one`,
  `Papers.arxiv_2208_14066.counterexample_superimposed_neg_denom`: Lovász Local Lemma
  existence theorem (Theorem 2.7), counterexamples (`n = 5, k = 3` non-independence, `k = 1`,
  and nonpositive denominator), and Equation (11).

## Source correspondence

- Section II, Lemma 2.6 (`\label{lem:LLL}`, lines 154–160):
  `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos`,
  `Papers.arxiv_2208_14066.lovasz_local_lemma_symmetric_pos_of_one_le`,
  `Papers.arxiv_2208_14066.not_lovasz_local_lemma_unshifted_zero`.
- Section II, Theorem 2.7 (`\label{th:LLExistence}`, Equations (4), (6), (7), lines 164–200):
  `Papers.arxiv_2208_14066.card_coveredRunlengthFinset_div_le_choose_div`,
  `Papers.arxiv_2208_14066.card_coveredRunlengthFinset_div_le_pow`,
  `Papers.arxiv_2208_14066.not_indep_colCoveredEvent_of_mem_support`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_lll_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_two_of_standBound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_one_of_standBound`,
  `Papers.arxiv_2208_14066.counterexample_superimposed_k_one`,
  `Papers.arxiv_2208_14066.counterexample_superimposed_neg_denom`.
- Section II, Remark 2.8 (`\label{rem:UnionBound}`, Equation (9), lines 202–207) and Equations
  (10)–(11) (lines 209–225):
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_union_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_union_bound_le`,
  `Papers.arxiv_2208_14066.superimposed_ratio_le_olgica_ratio`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_olgica_bound`,
  `Papers.arxiv_2208_14066.exp_mul_choose_sub_choose_le_mul_choose`,
  `Papers.arxiv_2208_14066.exp_mul_choose_sub_choose_sub_le_mul_choose`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Symmetric Lovász Local Lemma (Lemma 2.6) -/

/-- **Symmetric Lovász Local Lemma (Lemma 2.6, Alon–Spencer form)**: if `D` is an event dependency
digraph for `(A i)` under a probability measure `P`, every event `i ∈ J` has `P.real (A i) ≤ p` and
at most `d` dependent other events in `J`, and `e * (d + 1) * p ≤ 1`, then
`0 < P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem lovasz_local_lemma_symmetric_pos {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * ((d : ℝ) + 1) * p ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) :=
  symmetric_lovasz_local_lemma_exp_pos hD hp hdeg (by linarith)

private lemma measureReal_biInter_compl_insert_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [DecidableEq ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (a : ι) (S : Finset ι) :
    P.real (⋂ j ∈ insert a S, (A j)ᶜ) =
      P.real (⋂ j ∈ S, (A j)ᶜ) - P.real (A a ∩ ⋂ j ∈ S, (A j)ᶜ) := by
  let E : Set Ω := ⋂ j ∈ S, (A j)ᶜ
  have hE : MeasurableSet E := MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hA j).compl
  have h1 : (⋂ j ∈ insert a S, (A j)ᶜ) = E \ (A a ∩ E) := by
    ext ω; simp only [E, Set.mem_iInter, Finset.mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_inter_iff]; grind
  rw [h1, measureReal_sdiff Set.inter_subset_right ((hA a).inter hE)]

private lemma measureReal_biInter_compl_ge_pow {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [DecidableEq ι] {A : ι → Set Ω} {α : ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hα1 : α ≤ 1) (S₂ : Finset ι) :
    ∀ S₁ : Finset ι,
      (∀ b ∈ S₁, ∀ T ⊆ S₁, b ∉ T →
        P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ α * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ)) →
      (1 - α) ^ S₁.card * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤ P.real (⋂ j ∈ S₁ ∪ S₂, (A j)ᶜ) := by
  intro S₁
  induction S₁ using Finset.induction with
  | empty => simp
  | insert b T hb ih =>
    intro hStep
    rw [Finset.insert_union b T S₂, measureReal_biInter_compl_insert_eq hA b (T ∪ S₂),
      Finset.card_insert_of_notMem hb, pow_succ']
    have hb_le := hStep b (Finset.mem_insert_self b T) T (Finset.subset_insert b T) hb
    have hT_le := ih fun c hc U hU hcU ↦
      hStep c (Finset.mem_insert_of_mem hc) U (hU.trans (Finset.subset_insert b T)) hcU
    linarith [mul_le_mul_of_nonneg_left hT_le (sub_nonneg.mpr hα1)]

/-- **Symmetric Lovász Local Lemma (verbatim Lemma 2.6 for `1 ≤ d` on symmetric dependency
graphs)**: if `D` is a symmetric event dependency digraph for `(A i)` under a probability measure
`P`, `1 ≤ d`, every event `i ∈ J` has `P.real (A i) ≤ p` and at most `d` dependent other events in
`J`, and `e * d * p ≤ 1`, then `0 < P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem lovasz_local_lemma_symmetric_pos_of_one_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) (hsym : ∀ i j, D.Adj i j → D.Adj j i)
    {J : Finset ι} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * (d : ℝ) * p ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) := by
  classical
  rcases le_or_gt p 0 with hp0 | hp_pos
  · exact lovasz_local_lemma_symmetric_pos hD hp hdeg
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp0) zero_le_one)
  let α : ℝ := if d = 1 then p else 1 / (d : ℝ)
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; norm_num at h; linarith
  have hα_nonneg : 0 ≤ α := by dsimp [α]; split_ifs <;> positivity
  have hα_lt_one : α < 1 := by
    dsimp [α]; split_ifs with hd1
    · subst hd1; simp only [Nat.cast_one, mul_one] at hcrit; nlinarith
    · rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d)
  have h_one_sub_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  have hp_pair : p ≤ α * (1 - α) ^ (d - 1) ∧ p < (1 - α) ^ d := by
    dsimp [α]; split_ifs with hd1
    · subst hd1; simp only [Nat.cast_one, mul_one, pow_one, Nat.sub_self, pow_zero] at hcrit ⊢
      exact ⟨le_rfl, by nlinarith⟩
    · have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have h1 : 1 + 1 / ((d : ℝ) - 1) < Real.exp (1 / ((d : ℝ) - 1)) := by
        simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt (div_pos one_pos hd1_pos))
      have hpow_lt : (1 + 1 / ((d : ℝ) - 1)) ^ (d - 1) < Real.exp 1 := by
        have hlt := pow_lt_pow_left₀ h1 (by positivity) (by omega : d - 1 ≠ 0)
        rw [← Real.exp_nat_mul, Nat.cast_sub hd, Nat.cast_one,
          mul_one_div_cancel hd1_pos.ne'] at hlt
        exact hlt
      have hrew : 1 - 1 / (d : ℝ) = (1 + 1 / ((d : ℝ) - 1))⁻¹ := by
        field_simp [(by positivity : (d : ℝ) ≠ 0), hd1_pos.ne']; ring
      have hinv_lt : (Real.exp 1)⁻¹ < (1 - 1 / (d : ℝ)) ^ (d - 1) := by
        rw [hrew, inv_pow]; exact inv_strictAnti₀ (pow_pos (by positivity) (d - 1)) hpow_lt
      have hp_le : p ≤ 1 / (d : ℝ) * (Real.exp 1)⁻¹ := by
        calc p ≤ 1 / (Real.exp 1 * (d : ℝ)) := (le_div_iff₀' (by positivity)).mpr hcrit
          _ = 1 / (d : ℝ) * (Real.exp 1)⁻¹ := by ring
      have hstrict : p < 1 / (d : ℝ) * (1 - 1 / (d : ℝ)) ^ (d - 1) :=
        lt_of_le_of_lt hp_le (mul_lt_mul_of_pos_left hinv_lt (by positivity))
      have hα_le : 1 / (d : ℝ) ≤ 1 - 1 / (d : ℝ) := by
        linarith [(div_le_one (by positivity : (0 : ℝ) < d)).mpr hd_r,
          show 2 / (d : ℝ) = 1 / (d : ℝ) + 1 / (d : ℝ) by ring]
      have hpow_eq : (1 - 1 / (d : ℝ)) ^ d =
          (1 - 1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      exact ⟨hstrict.le, hpow_eq ▸ lt_of_lt_of_le hstrict
        (mul_le_mul_of_nonneg_right hα_le (pow_nonneg (by linarith) (d - 1)))⟩
  have hupper_aux : ∀ (S₀ : Finset ι) (i : ι), i ∈ J → i ∉ S₀ →
      P.real (A i ∩ ⋂ j ∈ S₀, (A j)ᶜ) ≤
        p * P.real (⋂ j ∈ (S₀ \ D.outNeighborFinsetIn S₀ i), (A j)ᶜ) := by
    intro S₀ i hiJ hiS₀
    have hnonadj : ∀ j ∈ S₀ \ D.outNeighborFinsetIn S₀ i, j ≠ i ∧ ¬ D.Adj i j := by
      intro j hj
      have hjS₀ := (Finset.mem_sdiff.mp hj).1
      have hjne : j ≠ i := fun hEq ↦ hiS₀ (hEq ▸ hjS₀)
      exact ⟨hjne, fun hadj ↦ (Finset.mem_sdiff.mp hj).2
        (Digraph.mem_outNeighborFinsetIn.mpr ⟨hjS₀, hjne, hadj⟩)⟩
    have hmono : P.real (A i ∩ ⋂ j ∈ S₀, (A j)ᶜ) ≤
        P.real (A i ∩ ⋂ j ∈ (S₀ \ D.outNeighborFinsetIn S₀ i), (A j)ᶜ) :=
      measureReal_mono (Set.inter_subset_inter_right _
        (Set.biInter_subset_biInter_left Finset.sdiff_subset))
    rw [hD.measureReal_inter_biInter_compl i _ hnonadj] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (hp i hiJ) measureReal_nonneg)
  have hmain : ∀ n : ℕ, ∀ S ⊆ J, S.card = n →
      0 < P.real (⋂ j ∈ S, (A j)ᶜ) ∧
      ∀ i ∈ J, i ∉ S → (D.outNeighborFinsetIn S i).card ≤ d - 1 →
        P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ α * P.real (⋂ j ∈ S, (A j)ᶜ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSJ hcard
      have hstep_from_ih : ∀ (S₀ : Finset ι) (i : ι), S₀ ⊆ J → i ∈ J → i ∉ S₀ →
          (∀ T ⊆ S₀, ∀ b ∈ D.outNeighborFinsetIn S₀ i, b ∉ T → T.card < n) →
          (1 - α) ^ (D.outNeighborFinsetIn S₀ i).card *
              P.real (⋂ j ∈ (S₀ \ D.outNeighborFinsetIn S₀ i), (A j)ᶜ) ≤
            P.real (⋂ j ∈ S₀, (A j)ᶜ) := by
        intro S₀ i hS₀J hiJ hiS₀ hlt_card
        let S₁ := D.outNeighborFinsetIn S₀ i
        let S₂ := S₀ \ S₁
        have hS₁_sub : S₁ ⊆ S₀ := D.outNeighborFinsetIn_subset S₀ i
        conv_rhs => rw [← Finset.union_sdiff_of_subset hS₁_sub]
        refine measureReal_biInter_compl_ge_pow hD.measurableSet hα_lt_one.le S₂ S₁
          fun b hb T hT hbT ↦ ?_
        have hbJ : b ∈ J := hS₀J (hS₁_sub hb)
        have hTS₂_sub : T ∪ S₂ ⊆ S₀ :=
          Finset.union_subset (hT.trans hS₁_sub) Finset.sdiff_subset
        have hb_not_TS₂ : b ∉ T ∪ S₂ :=
          Finset.notMem_union.mpr ⟨hbT, fun hb2 ↦ (Finset.mem_sdiff.mp hb2).2 hb⟩
        have hdeg_b : (D.outNeighborFinsetIn (T ∪ S₂) b).card ≤ d - 1 := by
          have hb_in := Digraph.mem_outNeighborFinsetIn.mp hb
          have hi_mem : i ∈ D.outNeighborFinsetIn J b :=
            Digraph.mem_outNeighborFinsetIn.mpr ⟨hiJ, hb_in.2.1.symm, hsym i b hb_in.2.2⟩
          have hsub_erase :
              D.outNeighborFinsetIn (T ∪ S₂) b ⊆ (D.outNeighborFinsetIn J b).erase i := by
            intro x hx
            have hx_in := Digraph.mem_outNeighborFinsetIn.mp hx
            exact Finset.mem_erase.mpr ⟨fun hxi ↦ hiS₀ (hTS₂_sub (hxi ▸ hx_in.1)),
              Digraph.mem_outNeighborFinsetIn.mpr ⟨hS₀J (hTS₂_sub hx_in.1), hx_in.2⟩⟩
          exact (Finset.card_le_card hsub_erase).trans
            (by rw [Finset.card_erase_of_mem hi_mem]; exact Nat.sub_le_sub_right (hdeg b hbJ) 1)
        exact (ih (T ∪ S₂).card (hlt_card (T ∪ S₂) hTS₂_sub b hb hb_not_TS₂)
          (T ∪ S₂) (hTS₂_sub.trans hS₀J) rfl).2 b hbJ hb_not_TS₂ hdeg_b
      refine ⟨?_, ?_⟩
      · rcases S.eq_empty_or_nonempty with rfl | ⟨i, hiS⟩
        · simp
        · let S₀ := S.erase i
          have hS₀J : S₀ ⊆ J := (Finset.erase_subset i S).trans hSJ
          have hiJ : i ∈ J := hSJ hiS
          have hiS₀ : i ∉ S₀ := Finset.notMem_erase i S
          have hS₀_card : S₀.card < n := hcard ▸ Finset.card_erase_lt_of_mem hiS
          let S₂ := S₀ \ D.outNeighborFinsetIn S₀ i
          have hS₂_pos : 0 < P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
            (ih S₂.card (lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hS₀_card)
              S₂ (Finset.sdiff_subset.trans hS₀J) rfl).1
          have hS₁_le : (D.outNeighborFinsetIn S₀ i).card ≤ d :=
            (Finset.card_le_card (D.outNeighborFinsetIn_mono_right hS₀J i)).trans (hdeg i hiJ)
          have hlower : (1 - α) ^ d * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤ P.real (⋂ j ∈ S₀, (A j)ᶜ) :=
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one h_one_sub_pos.le (by linarith) hS₁_le) measureReal_nonneg).trans
              (hstep_from_ih S₀ i hS₀J hiJ hiS₀
                fun T hT _ _ _ ↦ lt_of_le_of_lt (Finset.card_le_card hT) hS₀_card)
          have hlt_real : P.real (A i ∩ ⋂ j ∈ S₀, (A j)ᶜ) < P.real (⋂ j ∈ S₀, (A j)ᶜ) :=
            lt_of_le_of_lt (hupper_aux S₀ i hiJ hiS₀)
              (lt_of_lt_of_le (mul_lt_mul_of_pos_right hp_pair.2 hS₂_pos) hlower)
          rw [← Finset.insert_erase hiS, measureReal_biInter_compl_insert_eq hD.measurableSet i S₀]
          linarith
      · intro i hiJ hiS hdeg_i
        let S₂ := S \ D.outNeighborFinsetIn S i
        have hlower :
            (1 - α) ^ (d - 1) * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤ P.real (⋂ j ∈ S, (A j)ᶜ) :=
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one h_one_sub_pos.le (by linarith) hdeg_i) measureReal_nonneg).trans
            (hstep_from_ih S i hSJ hiJ hiS fun T hT b hb hbT ↦ hcard ▸ Finset.card_lt_card
              ((Finset.ssubset_iff_of_subset hT).mpr
                ⟨b, (D.outNeighborFinsetIn_subset S i) hb, hbT⟩))
        calc
          P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
            hupper_aux S i hiJ hiS
          _ ≤ (α * (1 - α) ^ (d - 1)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
            mul_le_mul_of_nonneg_right hp_pair.1 measureReal_nonneg
          _ = α * ((1 - α) ^ (d - 1) * P.real (⋂ j ∈ S₂, (A j)ᶜ)) := by ring
          _ ≤ α * P.real (⋂ j ∈ S, (A j)ᶜ) := mul_le_mul_of_nonneg_left hlower hα_nonneg
  exact (hmain J.card J Finset.Subset.rfl rfl).1

/-- **Counterexample to the unshifted condition `e * d * p ≤ 1` at `d = 0`**: on the 1-point
probability space `(Unit, Measure.dirac ())` with a single event `A 0 = Set.univ`, the edgeless
digraph `⊥` is an event dependency digraph with out-degree `d = 0`, `P.real (A 0) ≤ p = 1`, and
`e * d * p = 0 ≤ 1`, yet `P.real (⋂ i ∈ Finset.univ, (A i)ᶜ) = 0`. -/
theorem not_lovasz_local_lemma_unshifted_zero :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (D : Digraph (Fin 1)) (A : Fin 1 → Set Unit) (J : Finset (Fin 1)) (p : ℝ) (d : ℕ),
      IsEventDependencyDigraph D A P ∧
      (∀ i ∈ J, P.real (A i) ≤ p) ∧
      (∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d) ∧
      Real.exp 1 * (d : ℝ) * p ≤ 1 ∧
      P.real (⋂ i ∈ J, (A i)ᶜ) = 0 := by
  let P : Measure Unit := Measure.dirac ()
  let D : Digraph (Fin 1) := ⊥
  let A : Fin 1 → Set Unit := fun _ ↦ Set.univ
  refine ⟨P, inferInstance, D, A, Finset.univ, 1, 0, ?_, by simp [P, A], by simp [D], by simp, ?_⟩
  · rw [isEventDependencyDigraph_iff]
    refine ⟨fun _ ↦ MeasurableSet.univ, fun i ↦ ?_⟩
    have hempty : {j : Fin 1 | j ≠ i ∧ ¬ D.Adj i j} = ∅ := by
      ext j; fin_cases i; fin_cases j; simp
    rw [hempty, Set.image_empty, MeasurableSpace.generateFrom_empty]
    exact indep_bot_right _
  · have hcompl : (⋂ i ∈ (Finset.univ : Finset (Fin 1)), (A i)ᶜ) = ∅ := by ext x; simp [A]
    rw [hcompl, measureReal_empty]

/-! ### Column-cover bad events and single-event counting bounds (Equations (6)–(7)) -/

/-- The finite set of all `(d, w)`-runlength binary vectors of length `t` whose support is contained
in a given subset `U ⊆ Fin t`. -/
def coveredRunlengthFinset (t d w : ℕ) (U : Finset (Fin t)) : Finset (Fin t → Bool) :=
  (runlengthWeightFinset t d w).filter (fun v ↦ supportFinset v ⊆ U)

theorem coveredRunlengthFinset_def (t d w : ℕ) (U : Finset (Fin t)) :
    coveredRunlengthFinset t d w U =
      (runlengthWeightFinset t d w).filter (fun v ↦ supportFinset v ⊆ U) :=
  rfl

@[simp, grind =]
theorem mem_coveredRunlengthFinset {t d w : ℕ} {U : Finset (Fin t)} {v : Fin t → Bool} :
    v ∈ coveredRunlengthFinset t d w U ↔
      v ∈ runlengthWeightFinset t d w ∧ supportFinset v ⊆ U := by
  simp [coveredRunlengthFinset]

/-- The number of `(d, w)`-runlength binary vectors of length `t` whose support is contained in
`U ⊆ Fin t` is at most `U.card.choose w`. -/
theorem card_coveredRunlengthFinset_le (t d w : ℕ) (U : Finset (Fin t)) :
    (coveredRunlengthFinset t d w U).card ≤ U.card.choose w := by
  rw [← Finset.card_powersetCard w U]
  refine Finset.card_le_card_of_injOn supportFinset (fun v hv ↦ ?_)
    (fun _ _ _ _ hEq ↦ supportFinset_inj hEq)
  rcases mem_coveredRunlengthFinset.mp hv with ⟨hv_run, hv_sub⟩
  exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
    ⟨hv_sub, (mem_runlengthWeightFinset.mp hv_run).1⟩)

/-- In a binary matrix `M : Matrix (Fin t) (Fin n) Bool`, column `i` is covered by a set of columns
`B` (`E_{i, B}` in the proof of Theorem 2.7) if `supportFinset (colVec M i)` is contained in
`⋃ j ∈ B, supportFinset (colVec M j)`. -/
def IsColCoveredBy {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (i : Fin n) (B : Finset (Fin n)) : Prop :=
  supportFinset (colVec M i) ⊆ B.biUnion (fun j ↦ supportFinset (colVec M j))

theorem isColCoveredBy_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (i : Fin n) (B : Finset (Fin n)) :
    IsColCoveredBy M i B =
      (supportFinset (colVec M i) ⊆ B.biUnion (fun j ↦ supportFinset (colVec M j))) :=
  rfl

@[simp, grind =]
theorem isColCoveredBy_iff {t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    {i : Fin n} {B : Finset (Fin n)} :
    IsColCoveredBy M i B ↔
      supportFinset (colVec M i) ⊆ B.biUnion (fun j ↦ supportFinset (colVec M j)) :=
  Iff.rfl

instance instDecidableIsColCoveredBy {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (i : Fin n) (B : Finset (Fin n)) :
    Decidable (IsColCoveredBy M i B) :=
  inferInstanceAs
    (Decidable (supportFinset (colVec M i) ⊆ B.biUnion (fun j ↦ supportFinset (colVec M j))))

/-- Column `i ∈ S` is isolated within `S` if and only if it is not covered by `S.erase i`. -/
theorem isColIsolatedIn_iff_not_isColCoveredBy_erase {t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} {S : Finset (Fin n)} {i : Fin n} :
    IsColIsolatedIn M S i ↔ ¬ IsColCoveredBy M i (S.erase i) := by
  rw [isColIsolatedIn_iff, isColCoveredBy_iff, Finset.subset_iff]
  push Not
  refine exists_congr fun r ↦ ?_
  simp only [mem_supportFinset, colVec_apply, Finset.mem_biUnion, Finset.mem_erase]
  refine and_congr_right fun _ ↦
    ⟨fun h ⟨j, ⟨hjne, hjS⟩, hjr⟩ ↦ Bool.noConfusion ((h j hjS hjne).symm.trans hjr),
      fun h j hjS hjne ↦ Bool.eq_false_iff.mpr fun hjr ↦ h ⟨j, ⟨hjne, hjS⟩, hjr⟩⟩

/-- A `t × n` binary matrix `M` is a `(k, n, d, w)`-superimposed code if and only if every column
belongs to `runlengthWeightFinset t d w` and for every `k`-subset `S` of columns and every `i ∈ S`,
column `i` is not covered by `S.erase i`. -/
theorem isWeightedRunlengthSuperimposedCode_iff_forall_subset_card {k d w t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsWeightedRunlengthSuperimposedCode k d w M ↔
      (∀ j : Fin n, colVec M j ∈ runlengthWeightFinset t d w) ∧
        ∀ S : Finset (Fin n), S.card = k → ∀ i ∈ S, ¬ IsColCoveredBy M i (S.erase i) := by
  rw [isWeightedRunlengthSuperimposedCode_iff, isRunlengthSuperimposedCode_iff]
  simp only [mem_runlengthWeightFinset, isColIsolatedIn_iff_not_isColCoveredBy_erase]
  exact ⟨fun ⟨⟨hrun, hiso⟩, hw⟩ ↦ ⟨fun j ↦ ⟨hw j, hrun j⟩, hiso⟩,
    fun ⟨hcol, hiso⟩ ↦ ⟨⟨fun j ↦ (hcol j).2, hiso⟩, fun j ↦ (hcol j).1⟩⟩

/-- For `1 ≤ k`, a `t × n` binary matrix `M` is a `(k, n, d, w)`-superimposed code if and only if
every column belongs to `runlengthWeightFinset t d w` and no column `i` is covered by any set `B`
of `k - 1` other columns (`i ∉ B`, `B.card = k - 1`). -/
theorem isWeightedRunlengthSuperimposedCode_iff_forall_not_isColCoveredBy {k d w t n : ℕ}
    (hk : 1 ≤ k) {M : Matrix (Fin t) (Fin n) Bool} :
    IsWeightedRunlengthSuperimposedCode k d w M ↔
      (∀ j : Fin n, colVec M j ∈ runlengthWeightFinset t d w) ∧
        ∀ (i : Fin n) (B : Finset (Fin n)), i ∉ B → B.card = k - 1 → ¬ IsColCoveredBy M i B := by
  rw [isWeightedRunlengthSuperimposedCode_iff_forall_subset_card]
  refine and_congr_right' ⟨fun h i B hiB hB ↦ ?_, fun h S hS i hiS ↦ ?_⟩
  · have hcard : (insert i B).card = k := by
      rw [Finset.card_insert_of_notMem hiB, hB, Nat.sub_add_cancel hk]
    simpa [Finset.erase_insert hiB] using h (insert i B) hcard i (Finset.mem_insert_self i B)
  · exact h i (S.erase i) (Finset.notMem_erase i S) (by rw [Finset.card_erase_of_mem hiS, hS])

/-- If each column `j ∈ B` has Hamming weight `w` and `B.card = k - 1`, then the union of their
supports has cardinality at most `w * (k - 1)`. -/
theorem card_biUnion_supportFinset_le {t n w k : ℕ} {c : Fin n → Fin t → Bool}
    {B : Finset (Fin n)} (hB : B.card = k - 1)
    (hw : ∀ j ∈ B, hammingWeight (c j) = w) :
    (B.biUnion (fun j ↦ supportFinset (c j))).card ≤ w * (k - 1) := by
  calc
    (B.biUnion (fun j ↦ supportFinset (c j))).card
        ≤ ∑ j ∈ B, (supportFinset (c j)).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ B, w := Finset.sum_congr rfl fun j hj ↦ by rw [← hammingWeight_def, hw j hj]
    _ = w * (k - 1) := by rw [Finset.sum_const, hB, smul_eq_mul, mul_comm]

/-- **Equation (6) (`\label{eq:upperbound}`, `main.tex` line 183)**: for any subset of rows
`U ⊆ Fin t` with `U.card ≤ w * (k - 1)`, the fraction of `(d, w)`-runlength columns covered by `U`
is at most `((w * (k - 1)).choose w : ℝ) / ((t - (w - 1) * d).choose w : ℝ)`. -/
theorem card_coveredRunlengthFinset_div_le_choose_div {t d w k : ℕ}
    {U : Finset (Fin t)} (hU : U.card ≤ w * (k - 1)) :
    ((coveredRunlengthFinset t d w U).card : ℝ) / ((runlengthWeightFinset t d w).card : ℝ) ≤
      ((w * (k - 1)).choose w : ℝ) / ((t - (w - 1) * d).choose w : ℝ) := by
  rw [card_runlengthWeightFinset]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_coveredRunlengthFinset_le t d w U).trans (Nat.choose_le_choose w hU)))
    (Nat.cast_nonneg _)

/-- **Equation (7) (`\label{eq:upperboundSimp}`, `main.tex` line 187)**: when `1 ≤ w`, `2 ≤ k`,
`w * (k - 1) ≤ t - (w - 1) * d`, and `U.card ≤ w * (k - 1)`, the fraction of `(d, w)`-runlength
columns covered by `U` is at most
`(((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
  ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w`. -/
theorem card_coveredRunlengthFinset_div_le_pow {t d w k : ℕ}
    (hw : 1 ≤ w) (hk : 2 ≤ k) (hwt : w * (k - 1) ≤ t - (w - 1) * d)
    {U : Finset (Fin t)} (hU : U.card ≤ w * (k - 1)) :
    ((coveredRunlengthFinset t d w U).card : ℝ) / ((runlengthWeightFinset t d w).card : ℝ) ≤
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w := by
  have hca : w ≤ w * (k - 1) := by simpa using Nat.mul_le_mul_left w (by omega : 1 ≤ k - 1)
  have hstep1 := card_coveredRunlengthFinset_div_le_choose_div (d := d) (w := w) (k := k) hU
  have hstep2 := choose_div_choose_le_pow (a := w * (k - 1)) (b := t - (w - 1) * d) (c := w)
    hca hwt
  have hcast_a : ((w * (k - 1) : ℕ) : ℝ) = (w : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_b : ((t - (w - 1) * d : ℕ) : ℝ) = (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) := by
    rw [Nat.cast_sub (by omega : (w - 1) * d ≤ t), Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one]
  rw [hcast_a, hcast_b] at hstep2
  exact hstep1.trans hstep2

/-! ### Column-tuple ensemble, Remark 2.8 (Union Bound), and Comparison with Agarwal et al. -/

/-- The `t × n` binary matrix whose `j`-th column is `(ω j).1`, for a tuple of runlength-constrained
columns `ω : Fin n → ↥(runlengthWeightFinset t d w)`. -/
def matrixOfColTuple {t d w n : ℕ}
    (ω : Fin n → ↥(runlengthWeightFinset t d w)) : Matrix (Fin t) (Fin n) Bool :=
  fun r j ↦ (ω j).1 r

theorem matrixOfColTuple_def {t d w n : ℕ} (ω : Fin n → ↥(runlengthWeightFinset t d w)) :
    matrixOfColTuple ω = fun r j ↦ (ω j).1 r := rfl

@[simp, grind =]
theorem matrixOfColTuple_apply {t d w n : ℕ}
    (ω : Fin n → ↥(runlengthWeightFinset t d w)) (r : Fin t) (j : Fin n) :
    matrixOfColTuple ω r j = (ω j).1 r := rfl

@[simp]
theorem colVec_matrixOfColTuple {t d w n : ℕ}
    (ω : Fin n → ↥(runlengthWeightFinset t d w)) (j : Fin n) :
    colVec (matrixOfColTuple ω) j = (ω j).1 := rfl

theorem colVec_matrixOfColTuple_mem {t d w n : ℕ}
    (ω : Fin n → ↥(runlengthWeightFinset t d w)) (j : Fin n) :
    colVec (matrixOfColTuple ω) j ∈ runlengthWeightFinset t d w := (ω j).2

/-- The finite set of column tuples `ω : Fin n → ↥(runlengthWeightFinset t d w)` for which column
`i` is covered by the columns in `B`. -/
def badColTupleFinset (t d w n : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    Finset (Fin n → ↥(runlengthWeightFinset t d w)) :=
  Finset.univ.filter (fun ω ↦ IsColCoveredBy (matrixOfColTuple ω) i B)

theorem badColTupleFinset_def (t d w n : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    badColTupleFinset t d w n i B =
      Finset.univ.filter (fun ω ↦ IsColCoveredBy (matrixOfColTuple ω) i B) := rfl

@[simp, grind =]
theorem mem_badColTupleFinset {t d w n : ℕ} {i : Fin n} {B : Finset (Fin n)}
    {ω : Fin n → ↥(runlengthWeightFinset t d w)} :
    ω ∈ badColTupleFinset t d w n i B ↔ IsColCoveredBy (matrixOfColTuple ω) i B := by
  simp [badColTupleFinset]

/-- For any column `i : Fin n` and any set `B` of `k - 1` other columns (`i ∉ B`, `B.card = k - 1`),
the number of column tuples in `Fin n → ↥(runlengthWeightFinset t d w)` where column `i` is covered
by `B` is at most `(runlengthWeightFinset t d w).card ^ (n - 1) * (w * (k - 1)).choose w`. -/
theorem card_badColTupleFinset_le {t d w n k : ℕ} {i : Fin n} {B : Finset (Fin n)}
    (hiB : i ∉ B) (hB : B.card = k - 1) :
    (badColTupleFinset t d w n i B).card ≤
      (runlengthWeightFinset t d w).card ^ (n - 1) * (w * (k - 1)).choose w := by
  let α := ↥(runlengthWeightFinset t d w)
  let β := {j : Fin n // j ≠ i} → α
  let U : β → Finset (Fin t) := fun ω' ↦
    B.attach.biUnion (fun j ↦ supportFinset (ω' ⟨j.1, fun hEq ↦ hiB (hEq ▸ j.2)⟩).1)
  have hU_card : ∀ ω' : β, (U ω').card ≤ w * (k - 1) := fun ω' ↦ by
    calc
      (U ω').card ≤ ∑ j ∈ B.attach,
          (supportFinset (ω' ⟨j.1, fun hEq ↦ hiB (hEq ▸ j.2)⟩).1).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ B.attach, w := Finset.sum_congr rfl fun j _ ↦ by
          rw [← hammingWeight_def]
          exact (mem_runlengthWeightFinset.mp (ω' ⟨j.1, fun hEq ↦ hiB (hEq ▸ j.2)⟩).2).1
      _ = w * (k - 1) := by rw [Finset.sum_const, Finset.card_attach, hB, smul_eq_mul, mul_comm]
  let fiber : β → Finset α := fun ω' ↦
    Finset.univ.filter (fun v : α ↦ supportFinset v.1 ⊆ U ω')
  have hfiber_card : ∀ ω' : β, (fiber ω').card ≤ (w * (k - 1)).choose w := fun ω' ↦ by
    have hle : (fiber ω').card ≤ (coveredRunlengthFinset t d w (U ω')).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun v hv ↦ Finset.mem_coe.mpr (mem_coveredRunlengthFinset.mpr
          ⟨v.2, (Finset.mem_filter.mp hv).2⟩))
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    exact hle.trans ((card_coveredRunlengthFinset_le t d w (U ω')).trans
      (Nat.choose_le_choose w (hU_card ω')))
  have hsplit_le :
      (badColTupleFinset t d w n i B).card ≤ (Finset.univ.sigma fiber).card := by
    refine Finset.card_le_card_of_injOn (fun ω : Fin n → α ↦ (⟨fun j ↦ ω j.1, ω i⟩ : Σ _ : β, α))
      (fun ω hω ↦ ?_) (fun ω₁ _ ω₂ _ hEq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      refine (isColCoveredBy_iff.mp (mem_badColTupleFinset.mp hω)).trans fun r hr ↦ ?_
      rcases Finset.mem_biUnion.mp hr with ⟨j, hjB, hrj⟩
      exact Finset.mem_biUnion.mpr ⟨⟨j, hjB⟩, Finset.mem_attach B ⟨j, hjB⟩, hrj⟩
    · funext j
      by_cases hji : j = i
      · exact hji ▸ eq_of_heq (Sigma.mk.inj hEq).2
      · exact congrFun (Sigma.mk.inj hEq).1 ⟨j, hji⟩
  have hcard_beta : Fintype.card β = (runlengthWeightFinset t d w).card ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  calc
    (badColTupleFinset t d w n i B).card ≤ (Finset.univ.sigma fiber).card := hsplit_le
    _ = ∑ ω' : β, (fiber ω').card := Finset.card_sigma Finset.univ fiber
    _ ≤ ∑ _ω' : β, (w * (k - 1)).choose w := Finset.sum_le_sum (fun ω' _ ↦ hfiber_card ω')
    _ = (runlengthWeightFinset t d w).card ^ (n - 1) * (w * (k - 1)).choose w := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_beta]

private lemma wt_lt_of_pow_lt_one {k d w t : ℕ}
    (hk : 2 ≤ k) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hpow_lt_one :
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1) :
    w * (k - 1) < t - (w - 1) * d ∧ (w - 1) * d + w ≤ t := by
  have hden_pos : 0 < (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 := by linarith
  have hratio_lt_one :
      ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2) < 1 := by
    by_contra hge; linarith [one_le_pow₀ (not_lt.mp hge) (n := w)]
  have hwt_real : (w : ℝ) * ((k : ℝ) - 1) < (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) := by
    linarith [(div_lt_one hden_pos).mp hratio_lt_one]
  have hcast : ((w * (k - 1) + (w - 1) * d : ℕ) : ℝ) < (t : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hw, Nat.cast_one]; linarith
  have hnat : w * (k - 1) + (w - 1) * d < t := Nat.cast_lt.mp hcast
  have hca : w ≤ w * (k - 1) := by simpa using Nat.mul_le_mul_left w (by omega : 1 ≤ k - 1)
  exact ⟨by omega, by omega⟩

theorem wt_le_and_choose_ratio_le_of_pow_lt_one {k d w t : ℕ}
    (hk : 2 ≤ k) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hpow_lt_one :
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1) :
    (w - 1) * d + w ≤ t ∧
    ((w * (k - 1)).choose w : ℝ) / ((runlengthWeightFinset t d w).card : ℝ) ≤
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w := by
  obtain ⟨hwt_lt, ht⟩ := wt_lt_of_pow_lt_one hk hw ht_denom hpow_lt_one
  have hca : w ≤ w * (k - 1) := by simpa using Nat.mul_le_mul_left w (by omega : 1 ≤ k - 1)
  have hstep := choose_div_choose_le_pow (a := w * (k - 1)) (b := t - (w - 1) * d) (c := w)
    hca hwt_lt.le
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : (w - 1) * d ≤ t),
    Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one] at hstep
  rw [card_runlengthWeightFinset]
  exact ⟨ht, hstep⟩

private lemma exists_code_of_union_ratio_lt_one {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t)
    (h1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
      (((w * (k - 1)).choose w : ℝ) / ((runlengthWeightFinset t d w).card : ℝ)) < 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  let α := ↥(runlengthWeightFinset t d w)
  let N := (runlengthWeightFinset t d w).card
  have hN_pos : 0 < N := card_runlengthWeightFinset_pos hw ht
  let pairs : Finset (Σ i : Fin n, Finset (Fin n)) :=
    Finset.univ.sigma (fun i : Fin n ↦ (Finset.univ.erase i).powersetCard (k - 1))
  let allBad : Finset (Fin n → α) :=
    pairs.biUnion (fun p ↦ badColTupleFinset t d w n p.1 p.2)
  have hallBad_le :
      allBad.card ≤ n * (n - 1).choose (k - 1) * (N ^ (n - 1) * (w * (k - 1)).choose w) := by
    calc
      allBad.card ≤ ∑ p ∈ pairs, (badColTupleFinset t d w n p.1 p.2).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (N ^ (n - 1) * (w * (k - 1)).choose w) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp2 := (Finset.mem_sigma.mp hp).2
          rw [Finset.mem_powersetCard, Finset.subset_erase] at hp2
          exact card_badColTupleFinset_le hp2.1.2 hp2.2
      _ = n * (n - 1).choose (k - 1) * (N ^ (n - 1) * (w * (k - 1)).choose w) := by
        rw [Finset.sum_const, smul_eq_mul]; simp [pairs]
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin n → α)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hpow_split : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hlt_real :
        ((n * (n - 1).choose (k - 1) * (N ^ (n - 1) * (w * (k - 1)).choose w) : ℕ) : ℝ) <
          ((N ^ n : ℕ) : ℝ) := by
      push_cast
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hN_r_pos n)
      rw [one_mul, hpow_split] at h2
      have hcancel :
          (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
            (((w * (k - 1)).choose w : ℝ) / (N : ℝ)) * ((N : ℝ) ^ (n - 1) * (N : ℝ)) =
          (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
            ((N : ℝ) ^ (n - 1) * ((w * (k - 1)).choose w : ℝ)) := by field_simp [hN_r_pos.ne']
      linarith
    exact lt_of_le_of_lt hallBad_le (Nat.cast_lt.mp hlt_real)
  obtain ⟨ω, _, hω_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨matrixOfColTuple ω, ?_⟩
  rw [isWeightedRunlengthSuperimposedCode_iff_forall_not_isColCoveredBy (by omega : 1 ≤ k)]
  refine ⟨colVec_matrixOfColTuple_mem ω, fun i B hiB hB hcov ↦ hω_not_bad ?_⟩
  exact Finset.mem_biUnion.mpr ⟨⟨i, B⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ B, hiB⟩, hB⟩⟩,
    mem_badColTupleFinset.mpr hcov⟩

private lemma pow_ratio_pos {k d w t : ℕ} (hk : 2 ≤ k) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ)) :
    0 < (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w := by
  have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact pow_pos (div_pos (by nlinarith) (by linarith)) w

/-- **Remark 2.8 (`\label{rem:UnionBound}`, Equation (9) `\label{eq:UnionBound}`, `main.tex`
lines 202–207)**: if `2 ≤ k ≤ n`, `1 ≤ w`,
`((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ)`, and
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
  (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
    ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1`,
then there exists a `(k, n, d, w)`-superimposed code `M : Matrix (Fin t) (Fin n) Bool` of length
`t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_union_bound {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  have hcount_ge_one : 1 ≤ (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul (by omega : 1 ≤ n) (Nat.choose_pos (by omega : k - 1 ≤ n - 1))
  have hpow_lt_one :
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1 := by
    linarith [mul_le_mul_of_nonneg_right hcount_ge_one (pow_ratio_pos hk hw ht_denom).le]
  obtain ⟨ht, hchoose_ratio⟩ :=
    wt_le_and_choose_ratio_le_of_pow_lt_one hk hw ht_denom hpow_lt_one
  exact exists_code_of_union_ratio_lt_one hk hkn hw ht
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hchoose_ratio (by positivity)) hunion)

/-- **Non-strict union-bound existence for `2 ≤ w`**: when `2 ≤ k ≤ n`, `2 ≤ w`,
`((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ)`, and
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
  (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
    ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1`,
the strict binomial inequality `choose_div_choose_lt_pow` yields strict inequality `< 1` for the
exact union bound and hence a `(k, n, d, w)`-superimposed code of length `t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_union_bound_le {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 2 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  have hw1 : 1 ≤ w := by omega
  have hcount_gt_one : (1 : ℝ) < (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    have hnat : 2 ≤ n * (n - 1).choose (k - 1) := by
      simpa using Nat.mul_le_mul (by omega : 2 ≤ n) (Nat.choose_pos (by omega : k - 1 ≤ n - 1))
    linarith [show (2 : ℝ) ≤ (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) by exact_mod_cast hnat]
  have hpow_lt_one :
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1 := by
    linarith [mul_lt_mul_of_pos_right hcount_gt_one (pow_ratio_pos hk hw1 ht_denom)]
  obtain ⟨hwt_lt, ht⟩ := wt_lt_of_pow_lt_one hk hw1 ht_denom hpow_lt_one
  have hca : w ≤ w * (k - 1) := by simpa using Nat.mul_le_mul_left w (by omega : 1 ≤ k - 1)
  have hstep := choose_div_choose_lt_pow (a := w * (k - 1)) (b := t - (w - 1) * d) (c := w)
    hw hca hwt_lt
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : (w - 1) * d ≤ t),
    Nat.cast_mul, Nat.cast_sub hw1, Nat.cast_one, ← card_runlengthWeightFinset t d w] at hstep
  exact exists_code_of_union_ratio_lt_one hk hkn hw1 ht
    (lt_of_lt_of_le (mul_lt_mul_of_pos_left hstep (by linarith)) hunion)

/-- **Comparison with Agarwal et al. (`main.tex` line 216)**: for all positive integers
`w, k, d, t` with `1 ≤ w`, `1 ≤ k`, `1 ≤ d`, and `(2 * d + 1) * (w - 1) < t`,
`((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
  ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2) ≤
    ((w : ℝ) * ((k : ℝ) - 1)) / ((t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1))`. -/
theorem superimposed_ratio_le_olgica_ratio {w k d t : ℕ}
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : (2 * d + 1) * (w - 1) < t) :
    ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2) ≤
      ((w : ℝ) * ((k : ℝ) - 1)) / ((t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1)) := by
  have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have ht_r : (2 * (d : ℝ) + 1) * ((w : ℝ) - 1) < (t : ℝ) := by
    have hcast : (((2 * d + 1) * (w - 1) : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr ht
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw] at hcast; simpa using hcast
  have hden2_pos : 0 < (t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1) := sub_pos.mpr ht_r
  have hden_le :
      (t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1) ≤
        (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 := by nlinarith
  exact (div_le_div_of_nonneg_right (by linarith) (lt_of_lt_of_le hden2_pos hden_le).le).trans
    (div_le_div_of_nonneg_left (by positivity) hden2_pos hden_le)

/-- **Existence bound of Agarwal et al. (Equation (10) `\label{eq:OlgicaBound}`, `main.tex`
lines 209–218)**: if `1 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w`, `(2 * d + 1) * (w - 1) < t`, and
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
  (((w : ℝ) * ((k : ℝ) - 1)) / ((t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1))) ^ w < 1`,
then there exists a `(k, n, d, w)`-superimposed code `M : Matrix (Fin t) (Fin n) Bool` of length
`t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_olgica_bound {k n d w t : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ht : (2 * d + 1) * (w - 1) < t)
    (holgica :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (((w : ℝ) * ((k : ℝ) - 1)) /
          ((t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1))) ^ w < 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmul : (d + 1) * (w - 1) ≤ (2 * d + 1) * (w - 1) := Nat.mul_le_mul_right _ (by omega)
    have ht_len : (w - 1) * d + w ≤ t := by
      have : (d + 1) * (w - 1) = (w - 1) * d + (w - 1) := by ring
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (card_runlengthWeightFinset_pos hw ht_len)
    obtain ⟨hwt, hrun⟩ := mem_runlengthWeightFinset.mp hv
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [← hammingWeight_def, hwt]; omega : 0 < _)
    refine ⟨Matrix.of fun i _ ↦ v i, ⟨⟨fun _ ↦ hrun, fun S hS c _ ↦ ?_⟩, fun _ ↦ hwt⟩⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    exact ⟨i₀, by simpa using mem_supportFinset.mp hi₀, fun c' hc' hne ↦ absurd (by simp_all) hne⟩
  · have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have ht_r : (2 * (d : ℝ) + 1) * ((w : ℝ) - 1) < (t : ℝ) := by
      have hc : (((2 * d + 1) * (w - 1) : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr ht
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw] at hc; simpa using hc
    have ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) := by nlinarith
    have hpow := pow_le_pow_left₀ (div_nonneg (by nlinarith) (by linarith))
      (superimposed_ratio_le_olgica_ratio hw (k := k) (by omega) hd ht) w
    exact exists_isWeightedRunlengthSuperimposedCode_of_union_bound (by omega) hkn hw ht_denom
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) holgica)

/-! ### Uniform product measure on column tuples and Theorem 2.7 (Lovász Local Lemma) -/

/-- The uniform measure on the finite set `↥(runlengthWeightFinset t d w)` of `(d, w)`-runlength
column vectors of length `t`. -/
noncomputable def colUniformMeasure (t d w : ℕ) : Measure ↥(runlengthWeightFinset t d w) :=
  Measure.uniformOfFinset Finset.univ

theorem colUniformMeasure_def (t d w : ℕ) :
    colUniformMeasure t d w =
      Measure.uniformOfFinset (Finset.univ : Finset ↥(runlengthWeightFinset t d w)) := rfl

private instance instDiscreteMeasurableSpaceRunlengthSubtype (t d w : ℕ) :
    DiscreteMeasurableSpace ↥(runlengthWeightFinset t d w) :=
  ⟨fun s ↦ Set.Countable.measurableSet (Set.to_countable s)⟩

private instance instDiscreteMeasurableSpaceColTuple (t d w n : ℕ) :
    DiscreteMeasurableSpace (Fin n → ↥(runlengthWeightFinset t d w)) :=
  ⟨fun s ↦ Set.Countable.measurableSet (Set.to_countable s)⟩

theorem isProbabilityMeasure_colUniformMeasure {t d w : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) : IsProbabilityMeasure (colUniformMeasure t d w) := by
  refine ⟨?_⟩
  rw [colUniformMeasure_def, Measure.uniformOfFinset_apply]
  have hpos : 0 < (Finset.univ : Finset ↥(runlengthWeightFinset t d w)).card := by
    rw [Finset.card_univ, Fintype.card_coe]; exact card_runlengthWeightFinset_pos hw ht
  simpa using ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- The product probability measure on `n`-tuples of `(d, w)`-runlength columns
`Fin n → ↥(runlengthWeightFinset t d w)`, picking each column independently and uniformly from
`runlengthWeightFinset t d w`. -/
noncomputable def colTupleMeasure (t d w n : ℕ) :
    Measure (Fin n → ↥(runlengthWeightFinset t d w)) :=
  Measure.infinitePi (fun _ : Fin n ↦ colUniformMeasure t d w)

theorem colTupleMeasure_def (t d w n : ℕ) :
    colTupleMeasure t d w n = Measure.infinitePi (fun _ : Fin n ↦ colUniformMeasure t d w) := rfl

theorem isProbabilityMeasure_colTupleMeasure {t d w n : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) :
    IsProbabilityMeasure (colTupleMeasure t d w n) := by
  have := isProbabilityMeasure_colUniformMeasure hw ht; rw [colTupleMeasure_def]; infer_instance

theorem colTupleMeasure_real_singleton {t d w n : ℕ} (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t)
    (ω : Fin n → ↥(runlengthWeightFinset t d w)) :
    (colTupleMeasure t d w n).real {ω} = (((runlengthWeightFinset t d w).card : ℝ) ^ n)⁻¹ := by
  have := isProbabilityMeasure_colUniformMeasure hw ht
  rw [measureReal_def, colTupleMeasure_def, Measure.infinitePi_singleton_of_fintype,
    ENNReal.toReal_prod]
  simp only [colUniformMeasure_def, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Fintype.card_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.prod_const, Fintype.card_fin, inv_pow]

theorem colTupleMeasure_real_coe_finset {t d w n : ℕ} (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t)
    (F : Finset (Fin n → ↥(runlengthWeightFinset t d w))) :
    (colTupleMeasure t d w n).real (F : Set (Fin n → ↥(runlengthWeightFinset t d w))) =
      (F.card : ℝ) / ((runlengthWeightFinset t d w).card : ℝ) ^ n := by
  have := isProbabilityMeasure_colTupleMeasure (n := n) hw ht
  have hU : (F : Set (Fin n → ↥(runlengthWeightFinset t d w))) =
      ⋃ ω ∈ F, ({ω} : Set (Fin n → ↥(runlengthWeightFinset t d w))) := by ext ω; simp
  rw [hU, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun ω _ ↦ measurableSet_singleton ω)]
  simp_rw [colTupleMeasure_real_singleton hw ht]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma card_badColTupleFinset_eq_sum_five {t d w : ℕ}
    (P : (Fin 5 → ↥(runlengthWeightFinset t d w)) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : ↥(runlengthWeightFinset t d w), ∑ b : ↥(runlengthWeightFinset t d w),
      ∑ c : ↥(runlengthWeightFinset t d w), ∑ d_col : ↥(runlengthWeightFinset t d w),
      ∑ e : ↥(runlengthWeightFinset t d w),
        if P (fun i ↦ if i = 0 then a else if i = 1 then b else if i = 2 then c
          else if i = 3 then d_col else e) then 1 else 0 := by
  let α := ↥(runlengthWeightFinset t d w)
  let mk5 : α × α × α × α × α → (Fin 5 → α) := fun q i ↦
    if i = 0 then q.1 else if i = 1 then q.2.1 else if i = 2 then q.2.2.1
    else if i = 3 then q.2.2.2.1 else q.2.2.2.2
  rw [Finset.card_eq_sum_ones, ← Fintype.sum_ite_mem,
    (Equiv.sum_comp
      { toFun := mk5, invFun := fun ω ↦ (ω 0, ω 1, ω 2, ω 3, ω 4),
        left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl,
        right_inv := fun ω ↦ by funext i; fin_cases i <;> rfl }
      (fun ω ↦ if ω ∈ Finset.univ.filter P then 1 else 0)).symm]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk5]; rfl

/-- **Counterexample to non-disjoint support independence in the proof of Theorem 2.7 (`main.tex`
line 189)**: for `n = 5, k = 3, d = 1, w = 1, t = 3`, let `i = 0`, `A = {1, 2}`, and `C = {3, 4}`.
Both `(j, C) = (1, {3, 4})` and `(j, C) = (2, {3, 4})` satisfy `C ⊆ [1, n] \ (A ∪ {i})` and
`j ∉ C`, yet under the uniform column-tuple measure `colTupleMeasure 3 1 1 5`, the event
`E_{0, {1, 2}}` (`P.real = 135 / 243 = 5 / 9`) and the intersection
`E_{1, {3, 4}} ∩ E_{2, {3, 4}}` (`P.real = 81 / 243 = 1 / 3`) have joint probability
`39 / 243 = 13 / 81 ≠ (5 / 9) * (1 / 3) = 15 / 81`, so they are not independent. -/
theorem not_indep_colCoveredEvent_of_mem_support :
    let P := colTupleMeasure 3 1 1 5
    let E0 : Set (Fin 5 → ↥(runlengthWeightFinset 3 1 1)) :=
      (badColTupleFinset 3 1 1 5 0 {1, 2} : Set _)
    let E1 : Set (Fin 5 → ↥(runlengthWeightFinset 3 1 1)) :=
      (badColTupleFinset 3 1 1 5 1 {3, 4} : Set _)
    let E2 : Set (Fin 5 → ↥(runlengthWeightFinset 3 1 1)) :=
      (badColTupleFinset 3 1 1 5 2 {3, 4} : Set _)
    ({3, 4} : Finset (Fin 5)) ⊆ Finset.univ \ ({1, 2} ∪ {0}) ∧
    (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) ∧
    (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) ∧
    P.real E0 = 5 / 9 ∧ P.real (E1 ∩ E2) = 1 / 3 ∧ P.real (E0 ∩ (E1 ∩ E2)) = 13 / 81 ∧
    ¬ IndepSet E0 (E1 ∩ E2) P := by
  intro P E0 E1 E2
  have hw : 1 ≤ 1 := le_rfl
  have ht : (1 - 1) * 1 + 1 ≤ 3 := by decide
  have hN : (runlengthWeightFinset 3 1 1).card = 3 := by decide
  have hcov : ∀ a b c : ↥(runlengthWeightFinset 3 1 1),
      supportFinset a.1 ⊆ supportFinset b.1 ∪ supportFinset c.1 ↔ (a = b ∨ a = c) := by decide
  let F0 := badColTupleFinset 3 1 1 5 0 {1, 2}
  let F1 := badColTupleFinset 3 1 1 5 1 {3, 4}
  let F2 := badColTupleFinset 3 1 1 5 2 {3, 4}
  have hcard0 : F0.card = 135 := by
    have hEq : F0 = Finset.univ.filter (fun ω ↦ ω 0 = ω 1 ∨ ω 0 = ω 2) := by
      ext ω; simp [F0, mem_badColTupleFinset, hcov]
    rw [hEq, card_badColTupleFinset_eq_sum_five]; decide
  have hcard12 : (F1 ∩ F2).card = 81 := by
    have hEq : F1 ∩ F2 = Finset.univ.filter
        (fun ω ↦ (ω 1 = ω 3 ∨ ω 1 = ω 4) ∧ (ω 2 = ω 3 ∨ ω 2 = ω 4)) := by
      ext ω; simp [F1, F2, mem_badColTupleFinset, hcov]
    rw [hEq, card_badColTupleFinset_eq_sum_five]; decide
  have hcard012 : (F0 ∩ (F1 ∩ F2)).card = 39 := by
    have hEq : F0 ∩ (F1 ∩ F2) = Finset.univ.filter (fun ω ↦
        (ω 0 = ω 1 ∨ ω 0 = ω 2) ∧ ((ω 1 = ω 3 ∨ ω 1 = ω 4) ∧ (ω 2 = ω 3 ∨ ω 2 = ω 4))) := by
      ext ω; simp [F0, F1, F2, mem_badColTupleFinset, hcov]
    rw [hEq, card_badColTupleFinset_eq_sum_five]; decide
  have hP0 : P.real E0 = 5 / 9 := by
    change (colTupleMeasure 3 1 1 5).real (F0 : Set _) = 5 / 9
    rw [colTupleMeasure_real_coe_finset hw ht, hcard0, hN]; norm_num
  have hP12 : P.real (E1 ∩ E2) = 1 / 3 := by
    change (colTupleMeasure 3 1 1 5).real ((F1 : Set _) ∩ (F2 : Set _)) = 1 / 3
    rw [← Finset.coe_inter, colTupleMeasure_real_coe_finset hw ht, hcard12, hN]; norm_num
  have hP012 : P.real (E0 ∩ (E1 ∩ E2)) = 13 / 81 := by
    change (colTupleMeasure 3 1 1 5).real ((F0 : Set _) ∩ ((F1 : Set _) ∩ (F2 : Set _))) = 13 / 81
    rw [← Finset.coe_inter, ← Finset.coe_inter, colTupleMeasure_real_coe_finset hw ht,
      hcard012, hN]; norm_num
  refine ⟨by decide, by decide, by decide, hP0, hP12, hP012, fun hind ↦ ?_⟩
  have hreal : P.real (E0 ∩ (E1 ∩ E2)) = P.real E0 * P.real (E1 ∩ E2) := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [hP012, hP0, hP12] at hreal; norm_num at hreal

/-- The finite set of column tuples `ω : Fin n → ↥(runlengthWeightFinset t d w)` for which some
column `i ∈ S` is covered by `S.erase i`. -/
def subsetBadColTupleFinset (t d w n : ℕ) (S : Finset (Fin n)) :
    Finset (Fin n → ↥(runlengthWeightFinset t d w)) :=
  S.biUnion (fun i ↦ badColTupleFinset t d w n i (S.erase i))

theorem subsetBadColTupleFinset_def (t d w n : ℕ) (S : Finset (Fin n)) :
    subsetBadColTupleFinset t d w n S =
      S.biUnion (fun i ↦ badColTupleFinset t d w n i (S.erase i)) := rfl

@[simp, grind =]
theorem mem_subsetBadColTupleFinset {t d w n : ℕ} {S : Finset (Fin n)}
    {ω : Fin n → ↥(runlengthWeightFinset t d w)} :
    ω ∈ subsetBadColTupleFinset t d w n S ↔
      ∃ i ∈ S, IsColCoveredBy (matrixOfColTuple ω) i (S.erase i) := by
  simp [subsetBadColTupleFinset]

/-- The bad event `{ω | ∃ i ∈ S, IsColCoveredBy (matrixOfColTuple ω) i (S.erase i)}` on a subset
`S` of columns. -/
def subsetBadColTupleEvent (t d w n : ℕ) (S : Finset (Fin n)) :
    Set (Fin n → ↥(runlengthWeightFinset t d w)) :=
  (subsetBadColTupleFinset t d w n S : Set (Fin n → ↥(runlengthWeightFinset t d w)))

theorem subsetBadColTupleEvent_def (t d w n : ℕ) (S : Finset (Fin n)) :
    subsetBadColTupleEvent t d w n S =
      (subsetBadColTupleFinset t d w n S : Set (Fin n → ↥(runlengthWeightFinset t d w))) := rfl

@[simp, grind =]
theorem mem_subsetBadColTupleEvent {t d w n : ℕ} {S : Finset (Fin n)}
    {ω : Fin n → ↥(runlengthWeightFinset t d w)} :
    ω ∈ subsetBadColTupleEvent t d w n S ↔
      ∃ i ∈ S, IsColCoveredBy (matrixOfColTuple ω) i (S.erase i) := by
  simp [subsetBadColTupleEvent]

private lemma measurableSet_blockSigma_subsetBadColTupleEvent
    (t d w n : ℕ) (S : Finset (Fin n)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun j (ω : Fin n → ↥(runlengthWeightFinset t d w)) ↦ ω j) (S : Set (Fin n))]
      (subsetBadColTupleEvent t d w n S) := by
  let α := ↥(runlengthWeightFinset t d w)
  let Z : Fin n → (Fin n → α) → α := fun j ω ↦ ω j
  let proj : (Fin n → α) → (S → α) := fun ω j ↦ ω j.1
  have hproj_meas : Measurable[TauCeti.Probability.blockSigma Z (S : Set (Fin n))] proj :=
    @Measurable.of_eval (Fin n → α) S (fun _ ↦ α)
      (TauCeti.Probability.blockSigma Z (S : Set (Fin n))) (fun _ ↦ inferInstance) proj
      fun j ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Finset.mem_coe.mpr j.2)
  let localBad : Set (S → α) := {η | ∃ i : S, supportFinset (η i).1 ⊆
    (Finset.univ.filter (fun j : S ↦ j.1 ≠ i.1)).biUnion (fun j ↦ supportFinset (η j).1)}
  have hpre : subsetBadColTupleEvent t d w n S = proj ⁻¹' localBad := by
    ext ω
    simp only [mem_subsetBadColTupleEvent, isColCoveredBy_iff, colVec_matrixOfColTuple,
      Set.mem_preimage, localBad, Set.mem_ofPred_eq, Subtype.exists, proj]
    refine ⟨fun ⟨i, hiS, hsub⟩ ↦ ⟨i, hiS, fun r hr ↦ ?_⟩,
      fun ⟨i, hiS, hsub⟩ ↦ ⟨i, hiS, fun r hr ↦ ?_⟩⟩
    · rcases Finset.mem_biUnion.mp (hsub hr) with ⟨j, hj, hrj⟩
      rcases Finset.mem_erase.mp hj with ⟨hjne, hjS⟩
      exact Finset.mem_biUnion.mpr
        ⟨⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩, hrj⟩
    · rcases Finset.mem_biUnion.mp (hsub hr) with ⟨⟨j, hjS⟩, hj, hrj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, hjS⟩, hrj⟩
  rw [hpre]; exact hproj_meas (Set.Countable.measurableSet (Set.to_countable localBad))

private lemma isEventDependencyDigraph_subsetBadColTupleEvent (t d w n : ℕ)
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) :
    IsEventDependencyDigraph (Hypergraph.finsetInterDigraph (Fin n))
      (subsetBadColTupleEvent t d w n) (colTupleMeasure t d w n) := by
  have := isProbabilityMeasure_colUniformMeasure hw ht
  refine isEventDependencyDigraph_of_blockSigma
    (Ξ := fun j (ω : Fin n → ↥(runlengthWeightFinset t d w)) ↦ ω j)
    (fun j ↦ measurable_pi_apply j)
    (by rw [colTupleMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun S : Finset (Fin n) ↦ (S : Set (Fin n)))
    (measurableSet_blockSigma_subsetBadColTupleEvent t d w n)
    (fun S T _ hnd ↦ Hypergraph.finsetInterDigraph_adj.mpr (Finset.disjoint_coe.not.mp hnd))

private lemma card_outNeighborFinsetIn_powersetCard_le {n k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    ((Hypergraph.finsetInterDigraph (Fin n)).outNeighborFinsetIn
      ((Finset.univ : Finset (Fin n)).powersetCard k) S).card ≤
      n.choose k - (n - k).choose k - 1 := by
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  let N := (Hypergraph.finsetInterDigraph (Fin n)).outNeighborFinsetIn
    ((Finset.univ : Finset (Fin n)).powersetCard k) S
  have hsub : insert S N ∪ (Finset.univ \ S).powersetCard k ⊆
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hN
      · exact hS
      · exact (Digraph.mem_outNeighborFinsetIn.mp hN).1
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_powersetCard.mp h2).2⟩
  have hdisj : Disjoint (insert S N) ((Finset.univ \ S).powersetCard k) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have hT_disj : Disjoint S T := Finset.disjoint_right.mpr fun x hxT hxS ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT2).1 hxT)).2 hxS
    rcases Finset.mem_insert.mp hT1 with rfl | hN
    · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact Finset.disjoint_left.mp hT_disj hxS hxS
    · exact (Hypergraph.finsetInterDigraph_adj.mp (Digraph.mem_outNeighborFinsetIn.mp hN).2.2)
        hT_disj
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem (Digraph.notMem_outNeighborFinsetIn_self _ _ S),
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hS_card] at h1
  omega

theorem choose_sub_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - k).choose k < n.choose k := by
  have h1 : (n - k).choose k ≤ (n - 1).choose k := Nat.choose_le_choose k (by omega)
  have hpascal : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),
      ← Nat.sub_add_cancel hk, Nat.choose_succ_succ', Nat.sub_add_cancel hk]
  have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  omega

private lemma exists_code_of_subsetBad_prob_le {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) {p : ℝ}
    (hp_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (colTupleMeasure t d w n).real (subsetBadColTupleEvent t d w n S) ≤ p)
    (hcrit : Real.exp 1 * p * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  have : IsProbabilityMeasure (colTupleMeasure t d w n) :=
    isProbabilityMeasure_colTupleMeasure hw ht
  have hchoose_gt := choose_sub_lt_choose (by omega) hkn
  let J := (Finset.univ : Finset (Fin n)).powersetCard k
  let d_lll : ℕ := n.choose k - (n - k).choose k - 1
  have hd_lll_cast : (d_lll : ℝ) + 1 = (n.choose k : ℝ) - ((n - k).choose k : ℝ) := by
    have h2 : ((d_lll + 1 : ℕ) : ℝ) = ((n.choose k - (n - k).choose k : ℕ) : ℝ) :=
      congrArg Nat.cast (by dsimp [d_lll]; omega)
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hchoose_gt.le] at h2
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    (isEventDependencyDigraph_subsetBadColTupleEvent t d w n hw ht) hp_bound
    (fun S hS ↦ card_outNeighborFinsetIn_powersetCard_le (by omega) hS)
    (by rwa [hd_lll_cast] : Real.exp 1 * p * ((d_lll : ℝ) + 1) ≤ 1)
  refine ⟨matrixOfColTuple ω, ?_⟩
  rw [isWeightedRunlengthSuperimposedCode_iff_forall_subset_card]
  exact ⟨colVec_matrixOfColTuple_mem ω, fun S hS i hiS hcov ↦
    hω S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)
      (mem_subsetBadColTupleEvent.mpr ⟨i, hiS, hcov⟩)⟩

/-- **Theorem 2.7 (`\label{th:LLExistence}`, `main.tex` lines 164–200)**: if `2 ≤ k ≤ n`, `1 ≤ w`,
`((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ)`, and
`Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
  (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
    ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1`,
then there exists a `(k, n, d, w)`-superimposed code `M : Matrix (Fin t) (Fin n) Bool` of length
`t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_lll_bound {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hlll :
      Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hchoose_gt := choose_sub_lt_choose (by omega) hkn
  have hdiff_ge_one : 1 ≤ (n.choose k : ℝ) - ((n - k).choose k : ℝ) := by
    have hcast : ((1 : ℕ) : ℝ) ≤ ((n.choose k - (n - k).choose k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_sub hchoose_gt.le, Nat.cast_one] at hcast
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcoeff_gt_one :
      1 < Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
    have h1 : (4 : ℝ) ≤ Real.exp 1 * (k : ℝ) := by nlinarith
    nlinarith
  have hpow_lt_one :
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1 := by
    linarith [mul_lt_mul_of_pos_right hcoeff_gt_one (pow_ratio_pos hk hw ht_denom)]
  obtain ⟨ht, hchoose_ratio⟩ :=
    wt_le_and_choose_ratio_le_of_pow_lt_one hk hw ht_denom hpow_lt_one
  let N := (runlengthWeightFinset t d w).card
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (card_runlengthWeightFinset_pos hw ht)
  let p₀ : ℝ :=
    (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w
  refine exists_code_of_subsetBad_prob_le hk hkn hw ht (p := (k : ℝ) * p₀)
    (fun S hS ↦ ?_) (by linarith)
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [subsetBadColTupleEvent_def, colTupleMeasure_real_coe_finset hw ht]
  have hcard_le :
      (subsetBadColTupleFinset t d w n S).card ≤ k * (N ^ (n - 1) * (w * (k - 1)).choose w) := by
    calc (subsetBadColTupleFinset t d w n S).card
        ≤ ∑ i ∈ S, (badColTupleFinset t d w n i (S.erase i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, (N ^ (n - 1) * (w * (k - 1)).choose w) :=
          Finset.sum_le_sum fun i hiS ↦ card_badColTupleFinset_le (Finset.notMem_erase i S)
            (by rw [Finset.card_erase_of_mem hiS, hS_card])
      _ = k * (N ^ (n - 1) * (w * (k - 1)).choose w) := by
          rw [Finset.sum_const, hS_card, smul_eq_mul]
  have hcard_r : ((subsetBadColTupleFinset t d w n S).card : ℝ) ≤
      (k : ℝ) * ((N : ℝ) ^ (n - 1) * ((w * (k - 1)).choose w : ℝ)) := by exact_mod_cast hcard_le
  have hpow_split : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc ((subsetBadColTupleFinset t d w n S).card : ℝ) / (N : ℝ) ^ n
      ≤ ((k : ℝ) * ((N : ℝ) ^ (n - 1) * ((w * (k - 1)).choose w : ℝ))) /
          ((N : ℝ) ^ (n - 1) * (N : ℝ)) := by
        rw [← hpow_split]; exact div_le_div_of_nonneg_right hcard_r (by positivity)
    _ = (k : ℝ) * (((w * (k - 1)).choose w : ℝ) / (N : ℝ)) := by field_simp [hN_r_pos.ne']
    _ ≤ (k : ℝ) * p₀ := mul_le_mul_of_nonneg_left hchoose_ratio (by positivity)

/-- **Unamended Equation (4) at `k = 2`**: for `k = 2 ≤ n`, `1 ≤ w`, and
`((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ)`, if
`Real.exp 1 * 2 * ((n.choose 2 : ℝ) - ((n - 1).choose 2 : ℝ)) *
  (((w : ℝ) - ((w : ℝ) - 1) / 2) /
    ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1`,
then there exists a `(2, n, d, w)`-superimposed code `M : Matrix (Fin t) (Fin n) Bool` of length
`t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_two_of_standBound {n d w t : ℕ}
    (hkn : 2 ≤ n) (hw : 1 ≤ w)
    (ht_denom : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hstand :
      Real.exp 1 * 2 * ((n.choose 2 : ℝ) - ((n - 1).choose 2 : ℝ)) *
        (((w : ℝ) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode 2 d w M := by
  have hchoose1 : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.choose_succ_succ' (n - 1) 1
  have hchoose2 : (n - 1).choose 2 = (n - 2) + (n - 2).choose 2 := by
    simpa [show n - 2 + 1 = n - 1 by omega] using Nat.choose_succ_succ' (n - 2) 1
  have hdiff_le :
      (n.choose 2 : ℝ) - ((n - 2).choose 2 : ℝ) ≤
        2 * ((n.choose 2 : ℝ) - ((n - 1).choose 2 : ℝ)) := by
    have hcast : ((n.choose 2 - (n - 2).choose 2 : ℕ) : ℝ) ≤
        ((2 * (n.choose 2 - (n - 1).choose 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (Nat.choose_le_choose 2 (by omega)), Nat.cast_mul,
      Nat.cast_sub (Nat.choose_le_choose 2 (by omega))] at hcast
    simpa using hcast
  have hdiff_ge_one : 1 ≤ (n.choose 2 : ℝ) - ((n - 1).choose 2 : ℝ) := by
    have hcast : ((1 : ℕ) : ℝ) ≤ ((n.choose 2 - (n - 1).choose 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_sub (Nat.choose_le_choose 2 (by omega)), Nat.cast_one] at hcast
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcoeff_gt_one :
      1 < Real.exp 1 * 2 * ((n.choose 2 : ℝ) - ((n - 1).choose 2 : ℝ)) := by nlinarith
  have hp₀_pos : 0 < (((w : ℝ) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w := by
    simpa [show (w : ℝ) * ((2 : ℝ) - 1) = (w : ℝ) by ring] using
      pow_ratio_pos (k := 2) le_rfl hw ht_denom
  have hpow_lt_one :
      (((w : ℝ) * ((2 : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w < 1 := by
    rw [show (w : ℝ) * ((2 : ℝ) - 1) = (w : ℝ) by ring]
    linarith [mul_lt_mul_of_pos_right hcoeff_gt_one hp₀_pos]
  obtain ⟨ht, hchoose_ratio⟩ :=
    wt_le_and_choose_ratio_le_of_pow_lt_one (k := 2) le_rfl hw ht_denom hpow_lt_one
  let N := (runlengthWeightFinset t d w).card
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (card_runlengthWeightFinset_pos hw ht)
  let p₀ : ℝ := (((w : ℝ) - ((w : ℝ) - 1) / 2) /
    ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w
  have hchoose_ratio' : (w.choose w : ℝ) / (N : ℝ) ≤ p₀ := by
    simpa [N, p₀, show (w : ℝ) * ((2 : ℝ) - 1) = (w : ℝ) by ring] using hchoose_ratio
  have hcrit : Real.exp 1 * p₀ * ((n.choose 2 : ℝ) - ((n - 2).choose 2 : ℝ)) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (Real.exp_pos 1).le hp₀_pos.le)]
  refine exists_code_of_subsetBad_prob_le le_rfl hkn hw ht (p := p₀) (fun S hS ↦ ?_) hcrit
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨i, j, hij, rfl⟩
  have hErase_i : ({i, j} : Finset (Fin n)).erase i = {j} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hij)
  have hErase_j : ({i, j} : Finset (Fin n)).erase j = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hij.symm)]
  have hBad_eq :
      subsetBadColTupleFinset t d w n {i, j} = badColTupleFinset t d w n i {j} := by
    ext ω
    simp only [mem_subsetBadColTupleFinset, Finset.mem_insert, Finset.mem_singleton,
      mem_badColTupleFinset]
    refine ⟨?_, fun h ↦ ⟨i, Or.inl rfl, hErase_i.symm ▸ h⟩⟩
    rintro ⟨c, rfl | rfl, hc⟩
    · rwa [hErase_i] at hc
    · rw [hErase_j, isColCoveredBy_iff, Finset.singleton_biUnion] at hc
      rw [isColCoveredBy_iff, Finset.singleton_biUnion]
      have hcard_i : (supportFinset (colVec (matrixOfColTuple ω) i)).card = w :=
        (mem_runlengthWeightFinset.mp (colVec_matrixOfColTuple_mem ω i)).1
      have hcard_c : (supportFinset (colVec (matrixOfColTuple ω) c)).card = w :=
        (mem_runlengthWeightFinset.mp (colVec_matrixOfColTuple_mem ω c)).1
      exact (Finset.eq_of_subset_of_card_le hc (by rw [hcard_i, hcard_c])).symm.subset
  rw [subsetBadColTupleEvent_def, colTupleMeasure_real_coe_finset hw ht, hBad_eq]
  have hcard_le : (badColTupleFinset t d w n i {j}).card ≤ N ^ (n - 1) * w.choose w := by
    simpa using card_badColTupleFinset_le (k := 2)
      (Finset.notMem_singleton.mpr hij) (Finset.card_singleton j)
  have hcard_r : ((badColTupleFinset t d w n i {j}).card : ℝ) ≤
      (N : ℝ) ^ (n - 1) * (w.choose w : ℝ) := by exact_mod_cast hcard_le
  have hpow_split : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc ((badColTupleFinset t d w n i {j}).card : ℝ) / (N : ℝ) ^ n
      ≤ ((N : ℝ) ^ (n - 1) * (w.choose w : ℝ)) / ((N : ℝ) ^ (n - 1) * (N : ℝ)) := by
        rw [← hpow_split]; exact div_le_div_of_nonneg_right hcard_r (by positivity)
    _ = (w.choose w : ℝ) / (N : ℝ) := by field_simp [hN_r_pos.ne']
    _ ≤ p₀ := hchoose_ratio'

/-- **Unamended Equation (4) at `w = 1`**: for `1 ≤ k ≤ n` and `0 < t`, if
`Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) *
  (((k : ℝ) - 1) / (t : ℝ)) ≤ 1`,
then there exists a `(k, n, d, 1)`-superimposed code of length `t` (the constant-row-`0` matrix
when `k = 1`, and `diagBoolMatrix t n` with `n ≤ t` when `2 ≤ k`). -/
theorem exists_isWeightedRunlengthSuperimposedCode_one_of_standBound {k n d t : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (ht : 0 < t)
    (hstand :
      Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) *
        (((k : ℝ) - 1) / (t : ℝ)) ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d 1 M := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hwt : hammingWeight (fun i : Fin t ↦ decide (i.1 = 0)) = 1 := by
      have : supportFinset (fun i : Fin t ↦ decide (i.1 = 0)) = {⟨0, ht⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hammingWeight_def, this, Finset.card_singleton]
    refine ⟨Matrix.of fun i _ ↦ decide (i.1 = 0),
      ⟨⟨fun _ ↦ isRunlengthVector_of_hammingWeight_le_one d hwt.le, fun S hS c _ ↦ ?_⟩,
        fun _ ↦ hwt⟩⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    exact ⟨⟨0, ht⟩, by simp, fun c' hc' hne ↦ absurd (by simp_all) hne⟩
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hpascal := Nat.choose_succ_succ' (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at hpascal
    have hle_choose : (n - k + 1).choose k ≤ (n - 1).choose k := Nat.choose_le_choose k (by omega)
    have hdiff_ge : (n - 1).choose (k - 1) ≤ n.choose k - (n - k + 1).choose k := by omega
    have hmul_id : (k - 1) * (n - 1).choose (k - 1) = (n - 1) * (n - 2).choose (k - 2) := by
      have h := mul_choose_sub_one_eq_mul_choose (n - 1) (k - 1) (by omega : 1 ≤ k - 1)
      rw [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] at h
      exact_mod_cast h.symm
    have hprod_ge : n - 1 ≤ (n.choose k - (n - k + 1).choose k) * (k - 1) := by
      have h1 : n - 1 ≤ (k - 1) * (n - 1).choose (k - 1) := by
        rw [hmul_id]; simpa using Nat.mul_le_mul_left (n - 1) (Nat.choose_pos (by omega))
      exact h1.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ hdiff_ge))
    have hdiff_mul_ge :
        ((n : ℝ) - 1) ≤ ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) * ((k : ℝ) - 1) := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤
          (((n.choose k - (n - k + 1).choose k) * (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hprod_ge
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_mul,
        Nat.cast_sub (hle_choose.trans (by omega)), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one] at hcast
    have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hmul := mul_le_mul (by nlinarith : (4 : ℝ) ≤ Real.exp 1 * (k : ℝ))
      hdiff_mul_ge (by linarith) (by positivity)
    have h2 : Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) *
        ((k : ℝ) - 1) / (t : ℝ) ≤ 1 := by simpa [mul_div_assoc'] using hstand
    exact ⟨diagBoolMatrix t n, isWeightedRunlengthSuperimposedCode_diagBoolMatrix
      (Nat.cast_le.mp ((by linarith : (n : ℝ) ≤ _).trans ((div_le_one ht_pos).mp h2)))⟩

private lemma exp_mul_choose_sub_le_of_ratio {n k m : ℕ} (hk : 1 ≤ k)
    (h : (1 - 1 / Real.exp 1) * (n.choose k : ℝ) ≤ ((n - m).choose k : ℝ)) :
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - m).choose k : ℝ)) ≤
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
  rw [mul_choose_sub_one_eq_mul_choose n k hk]
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : (n.choose k : ℝ) - ((n - m).choose k : ℝ) ≤ (1 / Real.exp 1) * (n.choose k : ℝ))
    (by positivity : 0 ≤ Real.exp 1 * (k : ℝ))
  have hcancel : Real.exp 1 * (k : ℝ) * ((1 / Real.exp 1) * (n.choose k : ℝ)) =
      (k : ℝ) * (n.choose k : ℝ) := by field_simp [(Real.exp_pos 1).ne']
  linarith

private lemma exp_neg_add_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x + x ^ 2) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hpoly : 1 ≤ (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) := by
    have hrew : (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) - 1 =
        x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := by ring
    have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hcub : x ^ 3 ≤ 1 / 8 := by nlinarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / 2) (by linarith : 0 ≤ 1 - x - x ^ 2 - x ^ 3)]
  have hmul := mul_le_mul_of_nonneg_left
    (hpoly.trans (mul_le_mul_of_nonneg_right hsum (by linarith))) (Real.exp_pos (-x - x ^ 2)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
  simpa [show -x - x ^ 2 + (x + x ^ 2) = 0 by ring] using hmul

private lemma one_sub_inv_exp_le_exp_neg_45 :
    1 - 1 / Real.exp 1 ≤ Real.exp (-(45 / 100 : ℝ)) := by
  have hexp_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hexp45_lt : Real.exp (45 / 100 : ℝ) < 158 / 100 := by
    by_contra hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 158 / 100) (not_lt.mp hge) 20
    have h1 : Real.exp (45 / 100 : ℝ) ^ 20 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h2 := pow_lt_pow_left₀ (by linarith : Real.exp 1 < 272 / 100) (Real.exp_pos 1).le
      (by norm_num : 9 ≠ 0)
    linarith [show (272 / 100 : ℝ) ^ 9 < (158 / 100 : ℝ) ^ 20 by norm_num]
  rw [Real.exp_neg, ← one_div]
  have h1 : (10000 / 27183 : ℝ) < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith
  have h2 : (100 / 158 : ℝ) < 1 / Real.exp (45 / 100 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]; linarith
  linarith

private lemma choose_sub_ge_of_exp_bound {n k m : ℕ} (hm : 1 ≤ m) (hkm : k + m ≤ n)
    (hx_le : (k : ℝ) / ((n : ℝ) - ((m : ℝ) - 1)) ≤ 1 / 2)
    (hquad : (m : ℝ) * ((k : ℝ) / ((n : ℝ) - ((m : ℝ) - 1)) +
      ((k : ℝ) / ((n : ℝ) - ((m : ℝ) - 1))) ^ 2) ≤ 45 / 100) :
    (1 - 1 / Real.exp 1) * (n.choose k : ℝ) ≤ ((n - m).choose k : ℝ) := by
  let D : ℝ := (n : ℝ) - ((m : ℝ) - 1)
  have hD_pos : 0 < D := by
    have : ((m - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    rw [Nat.cast_sub hm, Nat.cast_one] at this; dsimp [D]; linarith
  let x : ℝ := (k : ℝ) / D
  have hx0 : 0 ≤ x := by positivity
  have hstep : ∀ r ≤ m, Real.exp (-(r : ℝ) * (x + x ^ 2)) * (n.choose k : ℝ) ≤
      ((n - r).choose k : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hstep_nat : (n - r).choose k * (n - r - k) = (n - (r + 1)).choose k * (n - r) := by
        have h1 := (Nat.choose_symm (by omega : k ≤ n - r)).symm
        have h2 := (Nat.choose_symm (by omega : k ≤ n - (r + 1))).symm
        have h3 := Nat.add_one_mul_choose_eq (n - (r + 1)) (n - (r + 1) - k)
        rw [show n - (r + 1) + 1 = n - r by omega,
          show n - (r + 1) - k + 1 = n - r - k by omega] at h3
        rw [h1, h2, ← h3, mul_comm]
      have hstep_r : ((n - r).choose k : ℝ) * (((n : ℝ) - (r : ℝ)) - (k : ℝ)) =
          ((n - (r + 1)).choose k : ℝ) * ((n : ℝ) - (r : ℝ)) := by
        have hc : ((n - r).choose k : ℝ) * ((n - r - k : ℕ) : ℝ) =
            ((n - (r + 1)).choose k : ℝ) * ((n - r : ℕ) : ℝ) := by exact_mod_cast hstep_nat
        rwa [Nat.cast_sub (by omega : k ≤ n - r), Nat.cast_sub (by omega : r ≤ n)] at hc
      have hden_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
        have : (r : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_sub hm, Nat.cast_one] at this
      have hfac : Real.exp (-x - x ^ 2) ≤ 1 - (k : ℝ) / ((n : ℝ) - (r : ℝ)) := by
        have hdiv : (k : ℝ) / ((n : ℝ) - (r : ℝ)) ≤ x :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hD_pos (by dsimp [D]; linarith)
        exact (exp_neg_add_sq_le_one_sub hx0 hx_le).trans (by linarith)
      have hrec : ((n - (r + 1)).choose k : ℝ) =
          (1 - (k : ℝ) / ((n : ℝ) - (r : ℝ))) * ((n - r).choose k : ℝ) := by
        field_simp [hden_pos.ne']; linarith
      rw [hrec, Nat.cast_succ,
        show -((r : ℝ) + 1) * (x + x ^ 2) = (-x - x ^ 2) + (-(r : ℝ) * (x + x ^ 2)) by ring,
        Real.exp_add, mul_assoc]
      exact mul_le_mul hfac (ih (by omega)) (by positivity)
        (by linarith [Real.exp_pos (-x - x ^ 2)])
  have h1 : 1 - 1 / Real.exp 1 ≤ Real.exp (-(m : ℝ) * (x + x ^ 2)) :=
    one_sub_inv_exp_le_exp_neg_45.trans (Real.exp_le_exp.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans (hstep m le_rfl)

/-- **Equation (11) (`\label{eq:BoundUgoK}`, `main.tex` lines 220–224)**: for all integers `1 ≤ k`
with `k ≤ 0.667 * √n`, the Lovász Local Lemma factor is at most the union-bound factor:
`e * k * (C(n, k) - C(n - k + 1, k)) ≤ n * C(n - 1, k - 1)`. -/
theorem exp_mul_choose_sub_choose_le_mul_choose {n k : ℕ}
    (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ (667 / 1000 : ℝ) * Real.sqrt (n : ℝ)) :
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) ≤
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
  have hsq : (k : ℝ) ^ 2 ≤ (667 / 1000 : ℝ) ^ 2 * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hn_ge : (1000000 / 444889 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hn1 : 1 ≤ n := by exact_mod_cast (by push_cast at hn_ge; linarith : (1 : ℝ) ≤ (n : ℝ))
    rw [Nat.sub_add_cancel hn1]; simp
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have h2k : 2 * k ≤ n := by exact_mod_cast (by nlinarith : (2 : ℝ) * k ≤ n)
  rw [show n - k + 1 = n - (k - 1) by omega]
  refine exp_mul_choose_sub_le_of_ratio hk (choose_sub_ge_of_exp_bound (by omega) (by omega) ?_ ?_)
  · rw [Nat.cast_sub hk, Nat.cast_one, div_le_iff₀ (by nlinarith)]; nlinarith
  · rw [Nat.cast_sub hk, Nat.cast_one]
    let D : ℝ := (n : ℝ) - ((k : ℝ) - 1 - 1)
    have hD_pos : 0 < D := by dsimp [D]; nlinarith
    have hrew : ((k : ℝ) - 1) * ((k : ℝ) / D + ((k : ℝ) / D) ^ 2) =
        ((k : ℝ) - 1) * (k : ℝ) * (D + (k : ℝ)) / D ^ 2 := by field_simp [hD_pos.ne']
    rw [hrew, div_le_iff₀ (sq_pos_of_pos hD_pos)]
    let u : ℝ := (n : ℝ) - (1000000 / 444889 : ℝ) * (k : ℝ) ^ 2
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hdiff : (45 / 100 : ℝ) * D ^ 2 - ((k : ℝ) - 1) * (k : ℝ) * (D + (k : ℝ)) =
        (45 / 100 * (1000000 / 444889) ^ 2 - 1000000 / 444889) * (k : ℝ) ^ 4 +
        (10 / 100 * (1000000 / 444889)) * (k : ℝ) ^ 3 +
        (180 / 100 * (1000000 / 444889) - 155 / 100) * (k : ℝ) ^ 2 +
        (20 / 100) * (k : ℝ) + 180 / 100 +
        u * ((90 / 100 * (1000000 / 444889) - 1) * (k : ℝ) ^ 2 + 10 / 100 * (k : ℝ) + 180 / 100) +
        45 / 100 * u ^ 2 := by
      dsimp [D]; rw [show (n : ℝ) = (1000000 / 444889 : ℝ) * (k : ℝ) ^ 2 + u by dsimp [u]; ring]
      ring
    linarith [show 0 ≤ (45 / 100 : ℝ) * D ^ 2 - ((k : ℝ) - 1) * (k : ℝ) * (D + (k : ℝ)) by
      rw [hdiff]; positivity]

/-- Disjoint-support version of Equation (11): for all integers `1 ≤ k` with `k ≤ 0.6 * √n`,
`e * k * (C(n, k) - C(n - k, k)) ≤ n * C(n - 1, k - 1)`. -/
theorem exp_mul_choose_sub_choose_sub_le_mul_choose {n k : ℕ}
    (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ (6 / 10 : ℝ) * Real.sqrt (n : ℝ)) :
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) ≤
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
  have hsq : (k : ℝ) ^ 2 ≤ (6 / 10 : ℝ) ^ 2 * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hn_ge : (25 / 9 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h25 : 25 ≤ 9 * n := by exact_mod_cast (by linarith : (25 : ℝ) ≤ 9 * n)
    have hexp_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have h1e_lt : 1 - 1 / Real.exp 1 < 17183 / 27183 := by
      have h : (10000 / 27183 : ℝ) < 1 / Real.exp 1 := by
        rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith
      linarith
    refine exp_mul_choose_sub_le_of_ratio le_rfl ?_
    simp only [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    nlinarith
  rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
  · have h100 : 100 ≤ 9 * n := by exact_mod_cast (by linarith : (100 : ℝ) ≤ 9 * n)
    have hn_r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 12 ≤ n)
    refine exp_mul_choose_sub_le_of_ratio (by omega)
      (choose_sub_ge_of_exp_bound (by omega) (by omega) ?_ ?_)
    · rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, div_le_iff₀ (by linarith)]; linarith
    · let D : ℝ := (n : ℝ) - ((2 : ℝ) - 1)
      have hD : 11 ≤ D := by dsimp [D]; linarith
      have hrew : (2 : ℝ) * ((2 : ℝ) / D + ((2 : ℝ) / D) ^ 2) = 4 * (D + 2) / D ^ 2 := by
        field_simp [(by linarith : D ≠ 0)]; ring
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hrew, div_le_iff₀ (by nlinarith)]; nlinarith
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have h2k : 2 * k ≤ n := by exact_mod_cast (by nlinarith : (2 : ℝ) * k ≤ n)
  refine exp_mul_choose_sub_le_of_ratio hk (choose_sub_ge_of_exp_bound hk (by omega) ?_ ?_)
  · rw [div_le_iff₀ (by nlinarith)]; nlinarith
  · let D : ℝ := (n : ℝ) - ((k : ℝ) - 1)
    have hD_pos : 0 < D := by dsimp [D]; nlinarith
    have hrew : (k : ℝ) * ((k : ℝ) / D + ((k : ℝ) / D) ^ 2) =
        (k : ℝ) ^ 2 * (D + (k : ℝ)) / D ^ 2 := by field_simp [hD_pos.ne']
    rw [hrew, div_le_iff₀ (sq_pos_of_pos hD_pos)]
    let u : ℝ := (n : ℝ) - (25 / 9 : ℝ) * (k : ℝ) ^ 2; let s : ℝ := (k : ℝ) - 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hdiff : (45 / 100 : ℝ) * D ^ 2 - (k : ℝ) ^ 2 * (D + (k : ℝ)) =
        (25 / 36) * s ^ 4 + (35 / 6) * s ^ 3 + (339 / 20) * s ^ 2 + (183 / 10) * s + 81 / 20 +
        u * ((15 / 10) * (s + 3) ^ 2 - (9 / 10) * (s + 3) + 9 / 10) + 45 / 100 * u ^ 2 := by
      dsimp [D]
      rw [show (n : ℝ) = (25 / 9 : ℝ) * (k : ℝ) ^ 2 + u by dsimp [u]; ring,
        show (k : ℝ) = s + 3 by dsimp [s]; ring]; ring
    have hucoeff : 0 ≤ (15 / 10 : ℝ) * (s + 3) ^ 2 - (9 / 10) * (s + 3) + 9 / 10 := by nlinarith
    linarith [show 0 ≤ (45 / 100 : ℝ) * D ^ 2 - (k : ℝ) ^ 2 * (D + (k : ℝ)) by
      rw [hdiff]; positivity]

/-- Counterexample to extending Theorem 2.7, Eq. (4), or Remark 2.8 to `k = 1`
(`k = 1, n = 2, d = 1, w = 3, t = 4`): all three LHS bounds hold, yet no code exists. -/
theorem counterexample_superimposed_k_one :
    let k : ℕ := 1; let n : ℕ := 2; let d : ℕ := 1; let w : ℕ := 3; let t : ℕ := 4
    let p : ℝ := (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w
    1 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ w ∧ ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) * p ≤ 1 ∧
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) * p ≤ 1 ∧
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * p < 1 ∧
    ¬ ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  intro k n d w t p; have hexp := Real.exp_pos 1
  refine ⟨by decide, by decide, by decide, by decide, by norm_num,
    by norm_num [k, n, d, w, t, p]; linarith, by norm_num [k, n, d, w, t, p],
    by norm_num [k, n, d, w, t, p], fun ⟨M, hM⟩ ↦ ?_⟩
  have h0 : Fin n := ⟨0, by decide⟩
  have hlen := length_ge_of_isRunlengthVector (hM.1.1 h0) (by rw [hM.2 h0]; decide)
  rw [hM.2 h0] at hlen; omega

/-- Counterexample when `(t : ℝ) ≤ (w - 1) * d + (w - 1) / 2` (`k = 2, n = 2, d = 1, w = 3,
t = 1`): all four LHS bounds hold by negative denominator, yet no code exists. -/
theorem counterexample_superimposed_neg_denom :
    let k : ℕ := 2; let n : ℕ := 2; let d : ℕ := 1; let w : ℕ := 3; let t : ℕ := 1
    let p : ℝ := (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w
    2 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ w ∧ 1 ≤ t ∧
    (t : ℝ) ≤ ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 ∧
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) * p ≤ 1 ∧
    Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k + 1).choose k : ℝ)) * p ≤ 1 ∧
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * p < 1 ∧
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
      (((w : ℝ) * ((k : ℝ) - 1)) / ((t : ℝ) - (2 * (d : ℝ) + 1) * ((w : ℝ) - 1))) ^ w < 1 ∧
    ¬ ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  intro k n d w t p; have hexp := Real.exp_pos 1
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num,
    by norm_num [k, n, d, w, t, p]; linarith, by norm_num [k, n, d, w, t, p]; linarith,
    by norm_num [k, n, d, w, t, p], by norm_num [k, n, d, w, t], fun ⟨M, hM⟩ ↦ ?_⟩
  have hle := hammingWeight_le (colVec M ⟨0, by decide⟩); rw [hM.2 ⟨0, by decide⟩] at hle; omega

end Papers.arxiv_2208_14066

end
