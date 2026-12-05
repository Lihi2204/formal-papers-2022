module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2208_06858.Defs
public import Papers.arxiv_2208_06858.RandomSubgraphDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-!
# The Blocker-Partition Conjecture and Implication for Random-Subgraph Independence

This module formalizes Section 5 (`Conjecture \ref{bold}`, `main.tex:901–907`) of
Alon–Friedgut–Kalai–Kindler:
- `BoldConjecture`, asserting that near-maximum maximal independent sets of graphs with
  independence ratio `α > 0` admit a subexponential partition into parts each admitting a
  linear family of pairwise disjoint `B`-element blockers;
- the exponential moment identity and Chernoff upper bound `sum_exp_neg_two_missed_eq` and
  `sum_exp_neg_two_missed_le` for pairwise disjoint `B`-blockers missed by a uniform random
  vertex subset;
- the fixed rational-ratio gap `exists_gap_of_boldConjecture_rat` and rational padding
  reduction to arbitrary graphs with `p / q ≤ barAlpha G`;
- the implication
  `boldConjecture_imp_alphaStarConjecture : BoldConjecture → AlphaStarConjecture`,

all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset

section Statement

/-- Conjecture `\ref{bold}` (`main.tex:902–907`): for every `α > 0`, there exist `B ≥ 1` and
`τ, δ, ε > 0` with `δ < τ * 4⁻¹ ^ B` such that for sufficiently large `n` and any `n`-vertex
graph `G` with `α(G) = α * n`, the family `ℐ` of maximal independent sets of size at least
`(α - ε) * n` can be covered by at most `2 ^ (δ * n)` parts, each admitting `τ * n` pairwise
disjoint `B`-element blockers. -/
def BoldConjecture : Prop :=
  ∀ α : ℝ, 0 < α → ∃ B : ℕ, 0 < B ∧ ∃ τ δ ε : ℝ, 0 < τ ∧ 0 < δ ∧
    δ < τ * (4 : ℝ)⁻¹ ^ B ∧ 0 < ε ∧ ∃ n₀ : ℕ,
    ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
      n₀ ≤ n → (G.indepNum : ℝ) = α * n →
      let ℐ : Finset (Finset (Fin n)) :=
        (Set.toFinite {I : Finset (Fin n) | I ∈ G.indepSets ∧
          Maximal (fun S : Set (Fin n) ↦ G.IsIndepSet S) (I : Set (Fin n)) ∧
            (α - ε) * n ≤ (I.card : ℝ)}).toFinset
      ∃ ℱ : Finset (Finset (Finset (Fin n))),
        (ℱ.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
        (∀ I ∈ ℐ, ∃ P ∈ ℱ, I ∈ P) ∧
        ∀ P ∈ ℱ, ∃ ℬ : Finset (Finset (Fin n)),
          τ * n ≤ (ℬ.card : ℝ) ∧
          (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (∀ A ∈ ℬ, A.card = B) ∧
          ∀ A ∈ ℬ, ∀ I ∈ P, ¬ Disjoint A I

/-- Definitional expansion of `BoldConjecture`. -/
theorem boldConjecture_def :
    BoldConjecture =
      (∀ α : ℝ, 0 < α → ∃ B : ℕ, 0 < B ∧ ∃ τ δ ε : ℝ, 0 < τ ∧ 0 < δ ∧
        δ < τ * (4 : ℝ)⁻¹ ^ B ∧ 0 < ε ∧ ∃ n₀ : ℕ,
        ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
          n₀ ≤ n → (G.indepNum : ℝ) = α * n →
          let ℐ : Finset (Finset (Fin n)) :=
            (Set.toFinite {I : Finset (Fin n) | I ∈ G.indepSets ∧
              Maximal (fun S : Set (Fin n) ↦ G.IsIndepSet S) (I : Set (Fin n)) ∧
                (α - ε) * n ≤ (I.card : ℝ)}).toFinset
          ∃ ℱ : Finset (Finset (Finset (Fin n))),
            (ℱ.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
            (∀ I ∈ ℐ, ∃ P ∈ ℱ, I ∈ P) ∧
            ∀ P ∈ ℱ, ∃ ℬ : Finset (Finset (Fin n)),
              τ * n ≤ (ℬ.card : ℝ) ∧
              (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
              (∀ A ∈ ℬ, A.card = B) ∧
              ∀ A ∈ ℬ, ∀ I ∈ P, ¬ Disjoint A I) := by
  rfl

/-- Characterization of `BoldConjecture`. -/
theorem boldConjecture_iff :
    BoldConjecture ↔
      ∀ α : ℝ, 0 < α → ∃ B : ℕ, 0 < B ∧ ∃ τ δ ε : ℝ, 0 < τ ∧ 0 < δ ∧
        δ < τ * (4 : ℝ)⁻¹ ^ B ∧ 0 < ε ∧ ∃ n₀ : ℕ,
        ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
          n₀ ≤ n → (G.indepNum : ℝ) = α * n →
          let ℐ : Finset (Finset (Fin n)) :=
            (Set.toFinite {I : Finset (Fin n) | I ∈ G.indepSets ∧
              Maximal (fun S : Set (Fin n) ↦ G.IsIndepSet S) (I : Set (Fin n)) ∧
                (α - ε) * n ≤ (I.card : ℝ)}).toFinset
          ∃ ℱ : Finset (Finset (Finset (Fin n))),
            (ℱ.card : ℝ) ≤ (2 : ℝ) ^ (δ * n) ∧
            (∀ I ∈ ℐ, ∃ P ∈ ℱ, I ∈ P) ∧
            ∀ P ∈ ℱ, ∃ ℬ : Finset (Finset (Fin n)),
              τ * n ≤ (ℬ.card : ℝ) ∧
              (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
              (∀ A ∈ ℬ, A.card = B) ∧
              ∀ A ∈ ℬ, ∀ I ∈ P, ¬ Disjoint A I := by
  exact Iff.rfl

end Statement

section ChernoffAndGap

/-- Exact moment generating identity for the number of pairwise disjoint `B`-element sets
missed by a uniform random subset `W ⊆ Fin n`. -/
theorem sum_exp_neg_two_missed_eq {n B : ℕ} (ℬ : Finset (Finset (Fin n)))
    (hdisj : (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcard : ∀ A ∈ ℬ, A.card = B) :
    ∑ W : Finset (Fin n), Real.exp (-2 * ((ℬ.filter fun A ↦ Disjoint A W).card : ℝ)) =
      2 ^ n * (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) ^ ℬ.card := by
  revert hdisj hcard
  induction ℬ using Finset.induction_on with
  | empty =>
    intro _ _
    simp [Fintype.card_finset, Fintype.card_fin]
  | @insert A ℬ' hA ih =>
    intro hdisj hcard
    have hdisj' : (ℬ' : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert A ℬ')
    have hcard' : ∀ X ∈ ℬ', X.card = B := fun X hX ↦
      hcard X (Finset.mem_insert_of_mem hX)
    have hAB : A.card = B := hcard A (Finset.mem_insert_self A ℬ')
    have hdisjA : ∀ X ∈ ℬ', Disjoint A X := fun X hX ↦
      hdisj (Finset.mem_insert_self A ℬ') (Finset.mem_insert_of_mem hX)
        (fun heq ↦ hA (heq ▸ hX))
    let e : Finset (Fin n) ≃
        {U : Finset (Fin n) // U ⊆ A} × {V : Finset (Fin n) // Disjoint V A} :=
      { toFun := fun W ↦ (⟨W ∩ A, Finset.inter_subset_right⟩,
          ⟨W \ A, disjoint_sdiff_self_left⟩)
        invFun := fun p ↦ p.1.1 ∪ p.2.1
        left_inv := fun W ↦ by
          ext x
          by_cases hx : x ∈ A <;> simp
        right_inv := fun p ↦ by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxA⟩
              · exact hxU
              · exact False.elim (Finset.disjoint_left.mp p.2.2 hxV hxA)
            · intro hxU
              exact ⟨Or.inl hxU, p.1.2 hxU⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxA⟩
              · exact False.elim (hxA (p.1.2 hxU))
              · exact hxV
            · intro hxV
              exact ⟨Or.inr hxV, fun hxA ↦ Finset.disjoint_left.mp p.2.2 hxV hxA⟩ }
    have hfilt_eq : ∀ (U : {U : Finset (Fin n) // U ⊆ A})
        (V : {V : Finset (Fin n) // Disjoint V A}),
        ℬ'.filter (fun X ↦ Disjoint X (U.1 ∪ V.1)) =
          ℬ'.filter (fun X ↦ Disjoint X V.1) := by
      intro U V
      ext X
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hX
      rw [Finset.disjoint_union_right]
      exact and_iff_right ((hdisjA X hX).symm.mono_right U.2)
    have hdisj_union_iff : ∀ (U : {U : Finset (Fin n) // U ⊆ A})
        (V : {V : Finset (Fin n) // Disjoint V A}),
        Disjoint A (U.1 ∪ V.1) ↔ U.1 = ∅ := by
      intro U V
      rw [Finset.disjoint_union_right, and_iff_left V.2.symm, Finset.disjoint_left]
      constructor
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hxU
        exact h (U.2 hxU) hxU
      · intro hU _ _ hxU
        rw [hU] at hxU
        exact Finset.notMem_empty _ hxU
    let T : ℝ := ∑ V : {V : Finset (Fin n) // Disjoint V A},
      Real.exp (-2 * ((ℬ'.filter fun X ↦ Disjoint X V.1).card : ℝ))
    let eU : {U : Finset (Fin n) // U ⊆ A} ≃ A.powerset :=
      { toFun := fun U ↦ ⟨U.1, Finset.mem_powerset.mpr U.2⟩
        invFun := fun U ↦ ⟨U.1, Finset.mem_powerset.mp U.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardU : Fintype.card {U : Finset (Fin n) // U ⊆ A} = 2 ^ B := by
      rw [Fintype.card_congr eU, Fintype.card_coe, Finset.card_powerset, hAB]
    have hS_prev :
        ∑ W : Finset (Fin n), Real.exp (-2 * ((ℬ'.filter fun X ↦ Disjoint X W).card : ℝ)) =
          (2 : ℝ) ^ B * T := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm :
          (∑ U : {U : Finset (Fin n) // U ⊆ A},
            ∑ V : {V : Finset (Fin n) // Disjoint V A},
              Real.exp (-2 * ((ℬ'.filter fun X ↦ Disjoint X (e.symm (U, V))).card : ℝ))) =
            ∑ _U : {U : Finset (Fin n) // U ⊆ A}, T := by
        refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
        change Real.exp (-2 * ((ℬ'.filter fun X ↦ Disjoint X (U.1 ∪ V.1)).card : ℝ)) = _
        rw [hfilt_eq U V]
      rw [hterm, Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul]
      push_cast
      rfl
    have hS_next :
        ∑ W : Finset (Fin n),
          Real.exp (-2 * (((insert A ℬ').filter fun X ↦ Disjoint X W).card : ℝ)) =
          ((2 : ℝ) ^ B + Real.exp (-2) - 1) * T := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm :
          (∑ U : {U : Finset (Fin n) // U ⊆ A},
            ∑ V : {V : Finset (Fin n) // Disjoint V A},
              Real.exp
                (-2 * (((insert A ℬ').filter fun X ↦ Disjoint X (e.symm (U, V))).card : ℝ))) =
            ∑ U : {U : Finset (Fin n) // U ⊆ A},
              (if U.1 = ∅ then Real.exp (-2) else 1) * T := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ ↦ ?_
        change Real.exp
            (-2 * (((insert A ℬ').filter fun X ↦ Disjoint X (U.1 ∪ V.1)).card : ℝ)) =
          (if U.1 = ∅ then Real.exp (-2) else 1) *
            Real.exp (-2 * ((ℬ'.filter fun X ↦ Disjoint X V.1).card : ℝ))
        by_cases hU : U.1 = ∅
        · have hda : Disjoint A (U.1 ∪ V.1) := (hdisj_union_iff U V).mpr hU
          have hnot : A ∉ ℬ'.filter fun X ↦ Disjoint X V.1 := fun hmem ↦
            hA (Finset.mem_filter.mp hmem).1
          rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hda h, hfilt_eq U V,
            ite_eq_left_iff.mpr fun h ↦ absurd hU h, Finset.card_insert_of_notMem hnot,
            Nat.cast_add, Nat.cast_one]
          have hexp :
              (-2 : ℝ) * (((ℬ'.filter fun X ↦ Disjoint X V.1).card : ℝ) + 1) =
                (-2) + (-2) * ((ℬ'.filter fun X ↦ Disjoint X V.1).card : ℝ) := by ring
          rw [hexp, Real.exp_add]
        · have hda : ¬ Disjoint A (U.1 ∪ V.1) := fun h ↦ hU ((hdisj_union_iff U V).mp h)
          rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hda, hfilt_eq U V,
            ite_eq_right_iff.mpr fun h ↦ absurd h hU, one_mul]
      rw [hterm, ← Finset.sum_mul]
      have hU_sum :
          (∑ U : {U : Finset (Fin n) // U ⊆ A},
            (if U.1 = ∅ then Real.exp (-2) else 1)) =
            (2 : ℝ) ^ B + Real.exp (-2) - 1 := by
        have hsplit : ∀ U : {U : Finset (Fin n) // U ⊆ A},
            (if U.1 = ∅ then Real.exp (-2) else 1) =
              1 + (if U.1 = ∅ then Real.exp (-2) - 1 else 0) := by
          intro U
          by_cases hU : U.1 = ∅ <;> simp [hU]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardU,
          nsmul_eq_mul, mul_one]
        have hzero :
            (∑ U : {U : Finset (Fin n) // U ⊆ A},
              (if U.1 = ∅ then Real.exp (-2) - 1 else 0)) = Real.exp (-2) - 1 := by
          rw [Finset.sum_eq_single ⟨∅, Finset.empty_subset A⟩]
          · simp
          · intro U _ hne
            have hU : U.1 ≠ ∅ := fun h ↦ hne (Subtype.ext h)
            simp [hU]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hzero]
        push_cast
        ring
      rw [hU_sum]
    have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
    have hfac :
        (2 : ℝ) ^ B + Real.exp (-2) - 1 =
          (2 : ℝ) ^ B * (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) := by
      rw [inv_pow]
      field_simp [h2B]
      ring
    rw [hS_next, hfac, Finset.card_insert_of_notMem hA]
    calc
      (2 : ℝ) ^ B * (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) * T
        = (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) * ((2 : ℝ) ^ B * T) := by ring
      _ = (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) *
            (2 ^ n * (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) ^ ℬ'.card) := by
          rw [← hS_prev, ih hdisj' hcard']
      _ = 2 ^ n * ((1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) ^ ℬ'.card *
            (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2))) := by ring
      _ = 2 ^ n * (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) ^ (ℬ'.card + 1) := by
          rw [pow_succ]

/-- Chernoff exponential upper bound for pairwise disjoint `B`-element blockers missed by a
uniform random subset `W ⊆ Fin n`. -/
theorem sum_exp_neg_two_missed_le {n B : ℕ} (ℬ : Finset (Finset (Fin n)))
    (hdisj : (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcard : ∀ A ∈ ℬ, A.card = B) :
    ∑ W : Finset (Fin n), Real.exp (-2 * ((ℬ.filter fun A ↦ Disjoint A W).card : ℝ)) ≤
      2 ^ n * Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B * ℬ.card) := by
  rw [sum_exp_neg_two_missed_eq ℬ hdisj hcard]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hr_nonneg : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2) := by
    have hpow_le : (2 : ℝ)⁻¹ ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hprod_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ B * Real.exp (-2) := by positivity
    linarith
  have hr_le : 1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2) ≤
      Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B) := by
    have hadd := Real.add_one_le_exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B)
    linarith
  calc
    (1 - (2 : ℝ)⁻¹ ^ B + (2 : ℝ)⁻¹ ^ B * Real.exp (-2)) ^ ℬ.card
      ≤ (Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B)) ^ ℬ.card :=
        pow_le_pow_left₀ hr_nonneg hr_le ℬ.card
    _ = Real.exp ((ℬ.card : ℝ) * (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B)) :=
        (Real.exp_nat_mul _ _).symm
    _ = Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B * ℬ.card) := by ring_nf

private theorem exp_neg_two_lt_one_sixth : Real.exp (-2) < 1 / 6 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
  have hval : (∑ i ∈ Finset.range 4, (2 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 19 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp2 : (6 : ℝ) < Real.exp 2 := by linarith
  rw [Real.exp_neg]
  simpa [one_div] using inv_strictAnti₀ (by norm_num) hexp2

private theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
  have hval : (∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ)) =
      12013 / 6000 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp : (2 : ℝ) < Real.exp (7 / 10) := by linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private theorem exists_maximal_isIndepSet_superset {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∃ I' : Finset (Fin n),
      I ⊆ I' ∧ G.IsIndepSet (I' : Set (Fin n)) ∧
        Maximal (fun S : Set (Fin n) ↦ G.IsIndepSet S) (I' : Set (Fin n)) := by
  classical
  let cands : Finset (Finset (Fin n)) := G.indepSets.filter fun J ↦ I ⊆ J
  have hI_mem : I ∈ cands := Finset.mem_filter.mpr ⟨SimpleGraph.mem_indepSets_iff.mpr hI,
    Finset.Subset.rfl⟩
  obtain ⟨I', hI'_mem, hI'_max⟩ := Finset.exists_max_image cands Finset.card ⟨I, hI_mem⟩
  rw [Finset.mem_filter, SimpleGraph.mem_indepSets_iff] at hI'_mem
  refine ⟨I', hI'_mem.2, hI'_mem.1, hI'_mem.1, fun S hS hsub ↦ ?_⟩
  let J : Finset (Fin n) := Finset.univ.filter (· ∈ S)
  have hJS : (J : Set (Fin n)) = S := by
    ext x
    simp [J]
  have hJ_ind : G.IsIndepSet (J : Set (Fin n)) := hJS ▸ hS
  have hIJ : I ⊆ J := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hsub (hI'_mem.2 hx)⟩
  have hJ_mem : J ∈ cands :=
    Finset.mem_filter.mpr ⟨SimpleGraph.mem_indepSets_iff.mpr hJ_ind, hIJ⟩
  have hI'J : I' ⊆ J := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hx⟩
  have hEq : I' = J := Finset.eq_of_subset_of_card_le hI'J (hI'_max J hJ_mem)
  rw [← hJS, ← hEq]

/-- Fixed-ratio gap theorem under `BoldConjecture`: for any positive integers `p, q`, there
exist `c > 0` and `n₁` such that every `n`-vertex graph with `n ≥ n₁` and
`α(G) = (p / q) * n` satisfies `α**(G) ≤ p / q - c`. -/
theorem exists_gap_of_boldConjecture_rat (hBold : BoldConjecture) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₁ : ℕ,
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
        n₁ ≤ n → (G.indepNum : ℝ) = ((p : ℝ) / q) * n →
        alphaStarStar G ≤ (p : ℝ) / q - c := by
  classical
  rw [boldConjecture_iff] at hBold
  let α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := by positivity
  obtain ⟨B, hB, τ, δ, ε, hτ, hδ, hδ_lt, hε, n₀, hspec⟩ := hBold α hα_pos
  let η : ℝ := 1 / 16
  let ε' : ℝ := min ε (η * τ * (2 : ℝ)⁻¹ ^ B)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have h16 : (1 - Real.exp (-2)) - 2 * η > 7 / 10 := by
    have hexp := exp_neg_two_lt_one_sixth
    dsimp [η]
    linarith
  have hpow42 : (4 : ℝ)⁻¹ ^ B ≤ (2 : ℝ)⁻¹ ^ B :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) B
  have hrate1 : Real.log 2 * δ < (7 / 10) * (τ * (4 : ℝ)⁻¹ ^ B) :=
    mul_lt_mul' log_two_lt_seven_tenths.le hδ_lt hδ.le (by norm_num)
  have hrate2 : (7 / 10 : ℝ) * (τ * (4 : ℝ)⁻¹ ^ B) ≤ (7 / 10) * (τ * (2 : ℝ)⁻¹ ^ B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow42 hτ.le) (by norm_num)
  have hrate3 : (7 / 10 : ℝ) * (τ * (2 : ℝ)⁻¹ ^ B) <
      ((1 - Real.exp (-2)) - 2 * η) * (τ * (2 : ℝ)⁻¹ ^ B) :=
    mul_lt_mul_of_pos_right h16 (by positivity)
  let κ : ℝ := ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B - Real.log 2 * δ
  have hκ_pos : 0 < κ := by
    have hrate13 : Real.log 2 * δ < ((1 - Real.exp (-2)) - 2 * η) * (τ * (2 : ℝ)⁻¹ ^ B) :=
      lt_trans (hrate1.trans_le hrate2) hrate3
    dsimp [κ]
    linarith [show ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B =
      ((1 - Real.exp (-2)) - 2 * η) * (τ * (2 : ℝ)⁻¹ ^ B) by ring]
  let n₁ : ℕ := max n₀ (Nat.ceil (Real.log 2 / κ))
  refine ⟨ε' / 2, by positivity, n₁, ?_⟩
  intro n _ G hn G_indep
  have hG_indep : (G.indepNum : ℝ) = α * n := G_indep
  have hn₀ : n₀ ≤ n := (le_max_left n₀ _).trans hn
  have hn_ceil : Nat.ceil (Real.log 2 / κ) ≤ n := (le_max_right n₀ _).trans hn
  have hκn : Real.log 2 ≤ κ * n := by
    have h1 : Real.log 2 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
    exact ((div_le_iff₀ hκ_pos).mp h1).trans_eq (mul_comm _ _)
  obtain ⟨ℱ, hℱ_card, hℱ_cov, hℱ_blk⟩ := hspec n G hn₀ G_indep
  let ℐ : Finset (Finset (Fin n)) :=
    (Set.toFinite {I : Finset (Fin n) | I ∈ G.indepSets ∧
      Maximal (fun S : Set (Fin n) ↦ G.IsIndepSet S) (I : Set (Fin n)) ∧
        (α - ε) * n ≤ (I.card : ℝ)}).toFinset
  let bad : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun W ↦ (α - ε') * n ≤ (inducedIndepNum G W : ℝ)
  have hℬ_choice : ∀ P, P ∈ ℱ → ∃ ℬ : Finset (Finset (Fin n)),
      τ * n ≤ (ℬ.card : ℝ) ∧
      (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ A ∈ ℬ, A.card = B) ∧
      ∀ A ∈ ℬ, ∀ I ∈ P, ¬ Disjoint A I := hℱ_blk
  choose ℬ_of hℬ_spec using hℬ_choice
  let badPart (P : {P : Finset (Finset (Fin n)) // P ∈ ℱ}) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun W ↦
      (((ℬ_of P.1 P.2).filter fun A ↦ Disjoint A W).card : ℝ) ≤ η * τ * (2 : ℝ)⁻¹ ^ B * n
  have hbad_sub : bad ⊆ ℱ.attach.biUnion badPart := by
    intro W hW
    rw [Finset.mem_filter] at hW
    obtain ⟨I, hI_ind, hIW, hI_card⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum G W
    have hI_cardR : (I.card : ℝ) = (inducedIndepNum G W : ℝ) := by exact_mod_cast hI_card
    obtain ⟨I', hII', hI'_ind, hI'_max⟩ := exists_maximal_isIndepSet_superset G hI_ind
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hI'_ℐ : I' ∈ ℐ := by
      refine (Set.Finite.mem_toFinset _).mpr
        ⟨SimpleGraph.mem_indepSets_iff.mpr hI'_ind, hI'_max, ?_⟩
      have hcard_le : (I.card : ℝ) ≤ (I'.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hII'
      have hn_nonneg : (0 : ℝ) ≤ n := by positivity
      have h1 : (α - ε) * n ≤ (α - ε') * n := by nlinarith
      linarith [hW.2, hI_cardR]
    obtain ⟨P, hP_mem, hI'P⟩ := hℱ_cov I' hI'_ℐ
    refine Finset.mem_biUnion.mpr ⟨⟨P, hP_mem⟩, Finset.mem_attach ℱ ⟨P, hP_mem⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ W, ?_⟩
    have hblk := (hℬ_spec P hP_mem).2.2.2
    have hdisjP := (hℬ_spec P hP_mem).2.1
    let ℬw := (ℬ_of P hP_mem).filter fun A ↦ Disjoint A W
    have hsub_sdiff : ℬw.biUnion (fun A ↦ A ∩ (I' \ W)) ⊆ I' \ W := by
      intro x hx
      obtain ⟨A, _, hxA⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxA).2
    have hpw : (ℬw : Set (Finset (Fin n))).PairwiseDisjoint (fun A ↦ A ∩ (I' \ W)) := by
      intro A₁ hA₁ A₂ hA₂ hne
      have hd := hdisjP (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 hne
      exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_bw : ℬw.card ≤ (I' \ W).card := by
      have h1 : ℬw.card = ∑ _A ∈ ℬw, 1 := by simp
      have h2 : ∑ _A ∈ ℬw, 1 ≤ ∑ A ∈ ℬw, (A ∩ (I' \ W)).card := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hAmem := (Finset.mem_filter.mp hA).1
        have hAdisj := (Finset.mem_filter.mp hA).2
        have hnd := hblk A hAmem I' hI'P
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxA, hxI'⟩ := hnd
        have hxW : x ∉ W := fun hxW ↦ Finset.disjoint_left.mp hAdisj hxA hxW
        exact Finset.card_pos.mpr
          ⟨x, Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hxI', hxW⟩⟩⟩
      rw [h1]
      exact h2.trans ((Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsub_sdiff))
    have hcard_diff : ((I' \ W).card : ℝ) ≤ ε' * n := by
      have hpart : (I' \ W).card + (I' ∩ W).card = I'.card :=
        Finset.card_sdiff_add_card_inter I' W
      have hsub_inter : I ⊆ I' ∩ W := Finset.subset_inter hII' hIW
      have hle_inter : I.card ≤ (I' ∩ W).card := Finset.card_le_card hsub_inter
      have hle_ind : I'.card ≤ G.indepNum := hI'_ind.card_le_indepNum
      have h1 : ((I' \ W).card : ℝ) + (I.card : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast
          (Nat.add_le_add_left hle_inter (I' \ W).card).trans (hpart.trans_le hle_ind)
      linarith [hW.2, hI_cardR, hG_indep]
    have hε'_eta : ε' ≤ η * τ * (2 : ℝ)⁻¹ ^ B := min_le_right _ _
    have hbw_real : (ℬw.card : ℝ) ≤ ((I' \ W).card : ℝ) := by exact_mod_cast hcard_bw
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    exact hbw_real.trans (hcard_diff.trans (mul_le_mul_of_nonneg_right hε'_eta hn_nonneg))
  have hpart_bound : ∀ P : {P : Finset (Finset (Fin n)) // P ∈ ℱ},
      ((badPart P).card : ℝ) ≤
        2 ^ n * Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n) := by
    intro P
    let ℬ := ℬ_of P.1 P.2
    have hℬ_len : τ * n ≤ (ℬ.card : ℝ) := (hℬ_spec P.1 P.2).1
    have hℬ_disj : (ℬ : Set (Finset (Fin n))).PairwiseDisjoint id := (hℬ_spec P.1 P.2).2.1
    have hℬ_card : ∀ A ∈ ℬ, A.card = B := (hℬ_spec P.1 P.2).2.2.1
    let exp_lo : ℝ := Real.exp (-2 * (η * τ * (2 : ℝ)⁻¹ ^ B * n))
    have hsum_lo : ((badPart P).card : ℝ) * exp_lo ≤
        ∑ W ∈ badPart P, Real.exp (-2 * ((ℬ.filter fun A ↦ Disjoint A W).card : ℝ)) := by
      have hconst : ((badPart P).card : ℝ) * exp_lo = ∑ _W ∈ badPart P, exp_lo := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun W hW ↦ ?_
      have hW_mem := (Finset.mem_filter.mp hW).2
      dsimp [exp_lo]
      rw [Real.exp_le_exp]
      linarith
    have hsum_sub :
        (∑ W ∈ badPart P, Real.exp (-2 * ((ℬ.filter fun A ↦ Disjoint A W).card : ℝ))) ≤
          ∑ W : Finset (Fin n), Real.exp (-2 * ((ℬ.filter fun A ↦ Disjoint A W).card : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun W ↦ (Real.exp_pos _).le
    have hchernoff := sum_exp_neg_two_missed_le ℬ hℬ_disj hℬ_card
    have hexp_mon :
        Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B * ℬ.card) ≤
          Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B * (τ * n)) := by
      rw [Real.exp_le_exp]
      have h1m : 0 ≤ 1 - Real.exp (-2) := by linarith [exp_neg_two_lt_one_sixth]
      have hpos : 0 ≤ (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B := by positivity
      nlinarith
    have hmul_ub :
        ((badPart P).card : ℝ) * exp_lo ≤
          2 ^ n * Real.exp (- (1 - Real.exp (-2)) * (2 : ℝ)⁻¹ ^ B * (τ * n)) :=
      hsum_lo.trans (hsum_sub.trans (hchernoff.trans (mul_le_mul_of_nonneg_left hexp_mon
        (by positivity))))
    have hexp_pos : 0 < exp_lo := Real.exp_pos _
    have hdiv := (le_div_iff₀ hexp_pos).mpr hmul_ub
    refine hdiv.trans_eq ?_
    dsimp [exp_lo]
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  have hbad_le_half : (bad.card : ℝ) ≤ (2 : ℝ) ^ n / 2 := by
    have hcard_le : bad.card ≤ ∑ P ∈ ℱ.attach, (badPart P).card :=
      (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have hsum_le : (bad.card : ℝ) ≤
        (ℱ.card : ℝ) * (2 ^ n *
          Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) := by
      have h1 : (bad.card : ℝ) ≤ ∑ P ∈ ℱ.attach, ((badPart P).card : ℝ) := by
        exact_mod_cast hcard_le
      have h2 : ∑ P ∈ ℱ.attach, ((badPart P).card : ℝ) ≤
          ∑ _P ∈ ℱ.attach, (2 ^ n *
            Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) :=
        Finset.sum_le_sum fun P _ ↦ hpart_bound P
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at h2
      exact h1.trans h2
    have hcomb :
        (ℱ.card : ℝ) * (2 ^ n *
          Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) ≤
          2 ^ n * ((2 : ℝ) ^ (δ * n) *
            Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) := by
      have hnonneg : 0 ≤ 2 ^ n *
          Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n) := by positivity
      calc
        (ℱ.card : ℝ) * (2 ^ n *
            Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n))
          ≤ (2 : ℝ) ^ (δ * n) * (2 ^ n *
              Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) :=
            mul_le_mul_of_nonneg_right hℱ_card hnonneg
        _ = 2 ^ n * ((2 : ℝ) ^ (δ * n) *
              Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n)) := by ring
    have hexp_comb :
        (2 : ℝ) ^ (δ * n) *
            Real.exp (- ((1 - Real.exp (-2)) - 2 * η) * τ * (2 : ℝ)⁻¹ ^ B * n) =
          Real.exp (- (κ * n)) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 1
      dsimp [κ]
      ring
    have hexp_half : Real.exp (- (κ * n)) ≤ 1 / 2 := by
      calc
        Real.exp (- (κ * n)) ≤ Real.exp (- Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
        _ = 1 / 2 := by rw [Real.exp_log (by norm_num), one_div]
    calc
      (bad.card : ℝ)
        ≤ 2 ^ n * Real.exp (- (κ * n)) := (hsum_le.trans hcomb).trans_eq (by rw [hexp_comb])
      _ ≤ 2 ^ n * (1 / 2) := mul_le_mul_of_nonneg_left hexp_half (by positivity)
      _ = (2 : ℝ) ^ n / 2 := by ring
  let good : Finset (Finset (Fin n)) := Finset.univ \ bad
  have hdisj_bg : Disjoint bad good := disjoint_sdiff_self_right
  have hunion_bg : bad ∪ good = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard_bg : bad.card + good.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj_bg, hunion_bg, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hgood_ge : (2 : ℝ) ^ n / 2 ≤ (good.card : ℝ) := by
    have hbgR : (bad.card : ℝ) + (good.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard_bg
    linarith
  have hsum_split :
      (∑ W : Finset (Fin n), (inducedIndepNum G W : ℝ)) =
        (∑ W ∈ bad, (inducedIndepNum G W : ℝ)) + (∑ W ∈ good, (inducedIndepNum G W : ℝ)) := by
    rw [← Finset.sum_union hdisj_bg, hunion_bg]
  have hsum_bad :
      (∑ W ∈ bad, (inducedIndepNum G W : ℝ)) ≤ (bad.card : ℝ) * (α * n) := by
    calc
      ∑ W ∈ bad, (inducedIndepNum G W : ℝ)
        ≤ ∑ _W ∈ bad, (α * n) := Finset.sum_le_sum fun W _ ↦ by
          rw [← G_indep]
          exact_mod_cast inducedIndepNum_le_indepNum G W
      _ = (bad.card : ℝ) * (α * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_good :
      (∑ W ∈ good, (inducedIndepNum G W : ℝ)) ≤ (good.card : ℝ) * ((α - ε') * n) := by
    calc
      ∑ W ∈ good, (inducedIndepNum G W : ℝ)
        ≤ ∑ _W ∈ good, ((α - ε') * n) := Finset.sum_le_sum fun W hW ↦ by
          have hnot : W ∉ bad := (Finset.mem_sdiff.mp hW).2
          rw [Finset.mem_filter, not_and, not_le] at hnot
          exact (hnot (Finset.mem_univ W)).le
      _ = (good.card : ℝ) * ((α - ε') * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have htot :
      ∑ W : Finset (Fin n), (inducedIndepNum G W : ℝ) ≤
        (2 : ℝ) ^ n * (n : ℝ) * (α - ε' / 2) := by
    have hbgR : (bad.card : ℝ) + (good.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard_bg
    have hε'n : 0 ≤ ε' * n := by positivity
    calc
      ∑ W : Finset (Fin n), (inducedIndepNum G W : ℝ)
        ≤ (bad.card : ℝ) * (α * n) + (good.card : ℝ) * ((α - ε') * n) := by linarith
      _ = ((bad.card : ℝ) + (good.card : ℝ)) * (α * n) - (good.card : ℝ) * (ε' * n) := by ring
      _ = (2 : ℝ) ^ n * (α * n) - (good.card : ℝ) * (ε' * n) := by rw [hbgR]
      _ ≤ (2 : ℝ) ^ n * (α * n) - ((2 : ℝ) ^ n / 2) * (ε' * n) := by
          linarith [mul_le_mul_of_nonneg_right hgood_ge hε'n]
      _ = (2 : ℝ) ^ n * (n : ℝ) * (α - ε' / 2) := by ring
  rw [alphaStarStar_def, ← Finset.sum_div, div_div, Fintype.card_fin]
  have hden : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hden]
  exact htot.trans_eq (by ring)

end ChernoffAndGap

section ReductionAndMain

private theorem alphaStarStar_top_fin {s : ℕ} (hs : 1 ≤ s) :
    alphaStarStar (⊤ : SimpleGraph (Fin s)) = (1 - (2 : ℝ)⁻¹ ^ s) / s := by
  rw [alphaStarStar_def, Fintype.card_fin, ← Finset.sum_div]
  have hterm : ∀ W : Finset (Fin s),
      (inducedIndepNum (⊤ : SimpleGraph (Fin s)) W : ℝ) = if W = ∅ then 0 else 1 := by
    intro W
    rw [inducedIndepNum_top]
    by_cases hW : W.Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.nonempty_iff_ne_empty.mp hW),
        Nat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.not_nonempty_iff_eq_empty.mp hW) h,
        Nat.cast_zero]
  have hsum : (∑ W : Finset (Fin s), (inducedIndepNum (⊤ : SimpleGraph (Fin s)) W : ℝ)) =
      (2 : ℝ) ^ s - 1 := by
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun W : Finset (Fin s) ↦ ¬W = ∅) =
        Finset.univ.erase (∅ : Finset (Fin s)) := by
      ext W
      simp [Finset.mem_erase]
    have hcard : (Finset.univ.erase (∅ : Finset (Fin s))).card = 2 ^ s - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    have h1le : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [hfilt, hcard, Nat.cast_sub h1le]
    push_cast
    rfl
  rw [hsum, div_div]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hs0, h2s]

/-- Rational padding reduction: under `BoldConjecture`, every nonempty graph `G` with
`p / q ≤ barAlpha G` satisfies the same gap `c` obtained at fixed ratio `p / q`. -/
theorem le_barAlpha_sub_alphaStarStar_of_boldConjecture_rat (hBold : BoldConjecture)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)),
        (p : ℝ) / q ≤ barAlpha G → c ≤ barAlpha G - alphaStarStar G := by
  obtain ⟨c, hc, n₁, hgap⟩ := exists_gap_of_boldConjecture_rat hBold p q hp hq
  refine ⟨c, hc, fun n _ G hbar ↦ ?_⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpn_le : p * n ≤ q * G.indepNum := by
    have h1 : ((p * n : ℕ) : ℝ) ≤ ((q * G.indepNum : ℕ) : ℝ) := by
      rw [barAlpha_def, Fintype.card_fin] at hbar
      have hnR : (0 : ℝ) < (n : ℝ) := by positivity
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hmul := (div_le_div_iff₀ hqR hnR).mp hbar
      push_cast
      linarith
    exact_mod_cast h1
  let r : ℕ := q * G.indepNum - p * n
  have hpnr : p * n + r = q * G.indepNum := Nat.add_sub_cancel' hpn_le
  have hM_bound : ∀ γ : ℝ, 0 < γ → c ≤ barAlpha G - alphaStarStar G + γ := by
    intro γ hγ
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max ((n₁ + 2 : ℕ) : ℝ) ((r : ℝ) / γ))
    have hM_n1 : n₁ + 2 ≤ M := by
      have h1 : ((n₁ + 2 : ℕ) : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM_gt
      exact Nat.le_of_lt (by exact_mod_cast h1)
    have hM2 : 2 ≤ M := by omega
    have hrγ : (r : ℝ) / M < γ := by
      have h1 : (r : ℝ) / γ < M := lt_of_le_of_lt (le_max_right _ _) hM_gt
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      rw [div_lt_iff₀ hM_pos]
      rw [div_lt_iff₀ hγ] at h1
      linarith
    let s : ℕ := q * M
    have hs1 : 1 ≤ s := Nat.mul_pos hq (by omega)
    have hsM : M ≤ s := Nat.le_mul_of_pos_left M hq
    have hq_le_ps : q ≤ p * s := by
      have : 1 ≤ p * M := Nat.mul_pos hp (by omega)
      calc
        q = 1 * q := (one_mul q).symm
        _ ≤ (p * M) * q := Nat.mul_le_mul_right q this
        _ = p * s := by dsimp [s]; ring
    let k : ℕ := p * s - q
    have hkq : k + q = p * s := Nat.sub_add_cancel hq_le_ps
    have hk_ge_pred : M - 1 ≤ k := by
      have hk_eq : k = (p * M - 1) * q := by
        dsimp [k, s]
        rw [← mul_assoc, mul_comm p q, mul_assoc, Nat.sub_mul, one_mul, mul_comm q (p * M)]
      have h1 : M - 1 ≤ p * M - 1 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left M hp) 1
      calc
        M - 1 ≤ p * M - 1 := h1
        _ ≤ (p * M - 1) * q := Nat.le_mul_of_pos_right _ hq
        _ = k := hk_eq.symm
    have hk1 : 1 ≤ k := by omega
    have hn1_le_kn : n₁ ≤ k * n := by
      have h1 : n₁ ≤ M - 1 := by omega
      exact h1.trans (hk_ge_pred.trans (Nat.le_mul_of_pos_right k hn_pos))
    let H₁ := SimpleGraph.disjointUnion fun _ : Fin k ↦ G
    let H₂ := SimpleGraph.disjointUnion fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin s))
    let H := H₁ ⊕g H₂
    let N : ℕ := k * n + r * s
    have hN1 : 1 ≤ N := le_trans (Nat.mul_pos hk1 hn_pos) (Nat.le_add_right _ _)
    have hN_ne : NeZero N := ⟨Nat.ne_of_gt hN1⟩
    have hn1_le_N : n₁ ≤ N := hn1_le_kn.trans (Nat.le_add_right _ _)
    have hcard_V : Fintype.card ((Σ _ : Fin k, Fin n) ⊕ (Σ _ : Fin r, Fin s)) = N := by
      simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, N]
    let eV : Fin N ≃ (Σ _ : Fin k, Fin n) ⊕ (Σ _ : Fin r, Fin s) :=
      (Fintype.equivFinOfCardEq hcard_V).symm
    let H' : SimpleGraph (Fin N) := H.comap eV
    let iso : H' ≃g H := SimpleGraph.Iso.comap eV H
    have hH_indep_nat : H.indepNum = k * G.indepNum + r := by
      have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
      simp [H, H₁, H₂, SimpleGraph.indepNum_sum_eq_add, SimpleGraph.indepNum_disjointUnion]
    have hqH_eq_pN : q * H.indepNum = p * N := by
      calc
        q * H.indepNum = k * (q * G.indepNum) + q * r := by rw [hH_indep_nat]; ring
        _ = k * (p * n + r) + q * r := by rw [hpnr]
        _ = p * (k * n) + (k + q) * r := by ring
        _ = p * (k * n) + (p * s) * r := by rw [hkq]
        _ = p * N := by dsimp [N]; ring
    have hH'_indep : (H'.indepNum : ℝ) = ((p : ℝ) / q) * N := by
      rw [SimpleGraph.indepNum_eq_of_iso iso]
      have h1 : (q : ℝ) * (H.indepNum : ℝ) = (p : ℝ) * (N : ℝ) := by exact_mod_cast hqH_eq_pN
      have hqR : (q : ℝ) ≠ 0 := by positivity
      field_simp [hqR]
      linarith
    have hH'_gap := hgap N H' hn1_le_N hH'_indep
    have hbar_H : barAlpha H = (p : ℝ) / q := by
      rw [barAlpha_def, hcard_V]
      have h1 : (q : ℝ) * (H.indepNum : ℝ) = (p : ℝ) * (N : ℝ) := by exact_mod_cast hqH_eq_pN
      have hNR : (N : ℝ) ≠ 0 := by positivity
      have hqR : (q : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hNR hqR]
      linarith
    have hH_gap : c ≤ barAlpha H - alphaStarStar H := by
      have hstar_iso : alphaStarStar H' = alphaStarStar H := alphaStarStar_eq_of_iso iso
      rw [hstar_iso] at hH'_gap
      rw [hbar_H]
      linarith
    have hNH_bar : (N : ℝ) * barAlpha H = (k * n : ℝ) * barAlpha G + (r : ℝ) := by
      rw [barAlpha_def, hcard_V, hH_indep_nat, barAlpha_def, Fintype.card_fin]
      have hNR : (N : ℝ) ≠ 0 := by positivity
      have hnR : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hNR, hnR]
    have hNH_star : (N : ℝ) * alphaStarStar H =
        (k * n : ℝ) * alphaStarStar G + (r : ℝ) * (1 - (2 : ℝ)⁻¹ ^ s) := by
      have hsum := alphaStarStar_sum H₁ H₂
      have hV₁ : Fintype.card (Σ _ : Fin k, Fin n) = k * n := by
        simp [Fintype.card_sigma, Fintype.card_fin]
      have hV₂ : Fintype.card (Σ _ : Fin r, Fin s) = r * s := by
        simp [Fintype.card_sigma, Fintype.card_fin]
      have hstar₁ : alphaStarStar H₁ = alphaStarStar G :=
        alphaStarStar_disjointUnion_const G hk1
      have hstar₂ : ((r * s : ℕ) : ℝ) * alphaStarStar H₂ = (r : ℝ) * (1 - (2 : ℝ)⁻¹ ^ s) := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          rw [alphaStarStar_disjointUnion_const (⊤ : SimpleGraph (Fin s)) hr1,
            alphaStarStar_top_fin hs1]
          have hsR : (s : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hsR]
      rw [hV₁, hV₂] at hsum
      have hN_sum : ((k * n + r * s : ℕ) : ℝ) = (N : ℝ) := rfl
      rw [hN_sum] at hsum
      rw [hsum, hstar₁, hstar₂]
      push_cast
      rfl
    have hdiff_id : (N : ℝ) * (barAlpha H - alphaStarStar H) =
        (k * n : ℝ) * (barAlpha G - alphaStarStar G) + (r : ℝ) * (2 : ℝ)⁻¹ ^ s := by
      have h1 : (N : ℝ) * (barAlpha H - alphaStarStar H) =
          (N : ℝ) * barAlpha H - (N : ℝ) * alphaStarStar H := by ring
      rw [h1, hNH_bar, hNH_star]
      ring
    have hkn_le_N : (k * n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_right (k * n) (r * s)
    have hkn_c : (k * n : ℝ) * c ≤
        (k * n : ℝ) * (barAlpha G - alphaStarStar G) + (r : ℝ) * (2 : ℝ)⁻¹ ^ s :=
      (mul_le_mul_of_nonneg_right hkn_le_N hc.le).trans
        ((mul_le_mul_of_nonneg_left hH_gap (by positivity)).trans_eq hdiff_id)
    have hkn_pos : (0 : ℝ) < (k * n : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hn_pos
    have h1 : c ≤ (barAlpha G - alphaStarStar G) + (r : ℝ) * (2 : ℝ)⁻¹ ^ s / (k * n : ℝ) := by
      rw [← le_div_iff₀' hkn_pos] at hkn_c
      refine hkn_c.trans_eq ?_
      rw [add_div, mul_div_cancel_left₀ _ hkn_pos.ne']
    have hkn_ge1 : (1 : ℝ) ≤ (k * n : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hn_pos
    have hpow_le : (2 : ℝ)⁻¹ ^ s ≤ (M : ℝ)⁻¹ := by
      have hs_lt_pow : (M : ℝ) ≤ (2 ^ s : ℝ) := by
        exact_mod_cast hsM.trans (Nat.lt_two_pow_self (n := s)).le
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [inv_pow]
      exact (inv_le_inv₀ (by positivity) hM_pos).mpr hs_lt_pow
    have herr_le : (r : ℝ) * (2 : ℝ)⁻¹ ^ s / (k * n : ℝ) ≤ (r : ℝ) / (M : ℝ) := by
      have h2 : (r : ℝ) * (2 : ℝ)⁻¹ ^ s / (k * n : ℝ) ≤ (r : ℝ) * (2 : ℝ)⁻¹ ^ s :=
        div_le_self (by positivity) hkn_ge1
      have h3 : (r : ℝ) * (2 : ℝ)⁻¹ ^ s ≤ (r : ℝ) * (M : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact h2.trans (h3.trans_eq (div_eq_mul_inv _ _).symm)
    linarith
  exact le_of_forall_pos_le_add hM_bound

/-- Main implication (`main.tex:901`): Alon–Friedgut–Kalai–Kindler's blocker-partition
conjecture `BoldConjecture` implies `AlphaStarConjecture`. -/
theorem boldConjecture_imp_alphaStarConjecture : BoldConjecture → AlphaStarConjecture := by
  rw [alphaStarConjecture_iff]
  intro hBold α h0 hhalf
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (1 / α)
  have h1α_pos : 0 < 1 / α := by positivity
  have hq_pos_R : (0 : ℝ) < q := h1α_pos.trans hq_gt
  have hq : 0 < q := by exact_mod_cast hq_pos_R
  have h1q_le_α : (1 : ℝ) / q ≤ α := by
    have h1 : 1 < (q : ℝ) * α := (div_lt_iff₀ h0).mp hq_gt
    exact ((div_lt_iff₀ hq_pos_R).mpr (by linarith)).le
  obtain ⟨c, hc, hgap⟩ := le_barAlpha_sub_alphaStarStar_of_boldConjecture_rat hBold 1 q
    Nat.one_pos hq
  refine lt_of_lt_of_le hc ?_
  rw [epsStarStar_def]
  have hne : {x : ℝ | ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
      α ≤ barAlpha G ∧ x = barAlpha G - alphaStarStar G}.Nonempty :=
    ⟨_, 1, inferInstance, (⊥ : SimpleGraph (Fin 1)), by simpa using (by linarith : α ≤ 1), rfl⟩
  refine le_csInf hne ?_
  rintro x ⟨n, _, G, hbar, rfl⟩
  exact hgap n G (by simpa using h1q_le_α.trans hbar)

end ReductionAndMain

end Papers.arxiv_2208_06858
