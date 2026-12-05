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
public import Papers.arxiv_2207_02344.GeneralGraphs
public import Papers.arxiv_2207_02344.MatchingLowerBound
public import Papers.arxiv_2207_02344.Singleton
public import Papers.arxiv_2207_02344.SpecialFamiliesDet

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Randomized Special Families & Theorem 2 (Section 5)

Randomized non-adaptive upper bounds for Clique (`main.tex:590-604`) and Matching
(`main.tex:643-661`) graphs, compiling counterexamples to literal typos/missing bounds in
`main.tex`, combined Lemma `\label{lem:Lmatching}`, and **Theorem 2** (`\label{thm:special}`,
`main.tex:181-188`) of Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `randCliqueAlg`: randomized non-adaptive algorithm for Clique graphs using
  `≤ c · 500 · (log₂ n)³` queries with zero false positives and failure probability `≤ n^(-c)`.
* `randMatchingAlg`: randomized non-adaptive algorithm for Matching graphs using
  `≤ c · 500 · (log₂ n)³` queries with zero false positives and failure probability `≤ n^(-c)`.

## Main results

* `lemma_rand_clique_upper`: Section 5.3 randomized Clique upper bound (`main.tex:596-604`).
* `counterexample_rand_clique_small_c`: refutation of unconstrained `∀ c > 0` without
  `c ≥ 1 / ln n` in `main.tex:596-598`.
* `lemma_rand_matching_upper`: repaired Section 5.4 randomized Matching upper bound
  (`≤ c · 500 · (log₂ n)³`, `main.tex:649-659`).
* `lemma_rand_matching_upper_const`: constant-error `O(log₂² n)` corollary at `c = 1 / ln n`
  (`main.tex:660`).
* `counterexample_rand_matching_literal`: asymptotic refutation of the literal `c α log² n`
  bound in `main.tex:651-653` via `lemma_rand_matching_lower`.
* `lemma_matching_lower`: combined Lemma `\label{lem:Lmatching}` (`main.tex:629-641`).
* `theorem_special`: **Theorem 2** (`\label{thm:special}`, `main.tex:181-188`).
-/

public section

namespace Papers.arxiv_2207_02344

open scoped ENNReal NNReal

section MeasureHelpers

/-- Finite disjoint union additivity of `PMF.toOuterMeasure` on a finite sample space. -/
private lemma toOuterMeasure_biUnion_finset_eq_sum_of_disjoint {α ι : Type*} [Finite α]
    (μ : PMF α) (s : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal = ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  have := Fintype.ofFinite α
  induction s using Finset.induction_on with
  | empty =>
    simp [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]
  | insert a s ha ih =>
    have hdisj_sub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) :=
      fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun hEq => ha (hEq ▸ hi))
    have hunion_eq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    have hadd_enn : μ.toOuterMeasure (f a ∪ ⋃ i ∈ s, f i) =
        μ.toOuterMeasure (f a) + μ.toOuterMeasure (⋃ i ∈ s, f i) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxa : x ∈ f a
      · have hxnot : x ∉ ⋃ i ∈ s, f i := Set.disjoint_left.mp hdisj_a hxa
        simp [hxa, hxnot]
      · by_cases hxs : x ∈ ⋃ i ∈ s, f i <;> simp [hxa, hxs]
    rw [hunion_eq, hadd_enn, ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), Finset.sum_insert ha, ih hdisj_sub]

/-- Exact probability under `𝓤_p(A)` that `I ⊆ U` and no 2-element set `P ∈ B` (pairwise disjoint
and disjoint from `I`) is contained in `U`: equals `p^|I| · (1 - p²)^|B|`. -/
private lemma subsetPMF_disjoint_pairs_exact {V : Type*} [Finite V]
    (p : ℝ≥0) (hp : p ≤ 1) (A : Finset V) (B : Finset (Finset V))
    (hB_sub : ∀ P ∈ B, P ⊆ A ∧ P.card = 2)
    (hB_disj : ∀ P₁ ∈ B, ∀ P₂ ∈ B, P₁ ≠ P₂ → Disjoint P₁ P₂) :
    ∀ I : Finset V, I ⊆ A → (∀ P ∈ B, Disjoint I P) →
      ((subsetPMF p hp A).toOuterMeasure {U | I ⊆ U ∧ ∀ P ∈ B, ¬ P ⊆ U}).toReal =
        (p : ℝ) ^ I.card * (1 - (p : ℝ) ^ 2) ^ B.card := by
  classical
  have := Fintype.ofFinite V
  induction B using Finset.induction_on with
  | empty =>
    intro I hIA _
    have heq : {U : Finset V | I ⊆ U ∧ ∀ P ∈ (∅ : Finset (Finset V)), ¬ P ⊆ U} =
        {U | I ⊆ U ∧ Disjoint (∅ : Finset V) U} := by
      ext U; simp
    rw [heq, subsetPMF_include_exclude p hp hIA (Finset.empty_subset A)
      (Finset.disjoint_empty_right I)]
    simp
  | insert P B hPB ih =>
    intro I hIA hdisjI
    have hP_sub : P ⊆ A := (hB_sub P (Finset.mem_insert_self P B)).1
    have hP_card : P.card = 2 := (hB_sub P (Finset.mem_insert_self P B)).2
    have hB_sub' : ∀ Q ∈ B, Q ⊆ A ∧ Q.card = 2 :=
      fun Q hQ => hB_sub Q (Finset.mem_insert_of_mem hQ)
    have hB_disj' : ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂ :=
      fun Q₁ hQ₁ Q₂ hQ₂ hne =>
        hB_disj Q₁ (Finset.mem_insert_of_mem hQ₁) Q₂ (Finset.mem_insert_of_mem hQ₂) hne
    have hIP_disj : Disjoint I P := hdisjI P (Finset.mem_insert_self P B)
    have hI_B : ∀ Q ∈ B, Disjoint I Q := fun Q hQ => hdisjI Q (Finset.mem_insert_of_mem hQ)
    have hIP_B : ∀ Q ∈ B, Disjoint (I ∪ P) Q := by
      intro Q hQ
      exact Finset.disjoint_union_left.mpr
        ⟨hI_B Q hQ, hB_disj P (Finset.mem_insert_self P B) Q (Finset.mem_insert_of_mem hQ)
          (fun hEq => hPB (hEq ▸ hQ))⟩
    set μ := subsetPMF p hp A
    let Eall : Set (Finset V) := {U | I ⊆ U ∧ ∀ Q ∈ B, ¬ Q ⊆ U}
    let EnoP : Set (Finset V) := {U | I ⊆ U ∧ ∀ Q ∈ insert P B, ¬ Q ⊆ U}
    let EyesP : Set (Finset V) := {U | I ∪ P ⊆ U ∧ ∀ Q ∈ B, ¬ Q ⊆ U}
    have hpart : μ.toOuterMeasure Eall = μ.toOuterMeasure EnoP + μ.toOuterMeasure EyesP := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : U ∈ Eall
      · by_cases hPU : P ⊆ U
        · have h1 : U ∉ EnoP := fun h => h.2 P (Finset.mem_insert_self P B) hPU
          have h2 : U ∈ EyesP := ⟨Finset.union_subset hU.1 hPU, hU.2⟩
          simp [hU, h1, h2]
        · have h1 : U ∈ EnoP := ⟨hU.1, fun Q hQ => by
            rcases Finset.mem_insert.mp hQ with rfl | hQB
            · exact hPU
            · exact hU.2 Q hQB⟩
          have h2 : U ∉ EyesP := fun h => hPU (Finset.subset_union_right.trans h.1)
          simp [hU, h1, h2]
      · have h1 : U ∉ EnoP := fun h => hU ⟨h.1, fun Q hQ => h.2 Q (Finset.mem_insert_of_mem hQ)⟩
        have h2 : U ∉ EyesP := fun h => hU ⟨Finset.subset_union_left.trans h.1, h.2⟩
        simp [hU, h1, h2]
    have haddR : (μ.toOuterMeasure Eall).toReal =
        (μ.toOuterMeasure EnoP).toReal + (μ.toOuterMeasure EyesP).toReal := by
      rw [hpart, ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    have h1 := ih hB_sub' hB_disj' I hIA hI_B
    have h2 := ih hB_sub' hB_disj' (I ∪ P) (Finset.union_subset hIA hP_sub) hIP_B
    rw [Finset.card_union_of_disjoint hIP_disj, hP_card, pow_add] at h2
    rw [Finset.card_insert_of_notMem hPB, pow_succ]
    change (μ.toOuterMeasure EnoP).toReal = _
    linarith

/-- Uniform query product bound `⌈log₂ n⌉ · singleEdgeQueryCount n ≤ 28 · (log₂ n)²`
for every `n ≥ 2`. -/
private lemma clog_mul_singleEdgeQueryCount_le_28_sq {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) * (singleEdgeQueryCount n : ℝ) ≤ 28 * (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hseq19 : (singleEdgeQueryCount n : ℝ) ≤ 19 * Real.logb 2 (n : ℝ) :=
    singleEdgeQueryCount_le_19_logb hn
  have hlog_pow_ge : ∀ (a b : ℕ), 2 ^ a ≤ n ^ b → 0 < b →
      (a : ℝ) / (b : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    intro a b hpow hb
    have h1 : ((2 : ℝ) ^ a) ≤ (n : ℝ) ^ b := by exact_mod_cast hpow
    have h2 : Real.logb 2 ((2 : ℝ) ^ a) ≤ Real.logb 2 ((n : ℝ) ^ b) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Real.logb_pow] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hclog_bound : (Nat.clog 2 n : ℝ) * 19 ≤ 28 * Real.logb 2 (n : ℝ) := by
    by_cases hn8 : n < 8
    · interval_cases n
      · have hclog : Nat.clog 2 2 ≤ 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 2 : ℝ) ≤ 1 := by exact_mod_cast hclog
        linarith
      · have hL : (3 : ℝ) / 2 ≤ Real.logb 2 (3 : ℝ) := hlog_pow_ge 3 2 (by norm_num) (by norm_num)
        have hclog : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 3 : ℝ) ≤ 2 := by exact_mod_cast hclog
        push_cast; linarith
      · have hL : (2 : ℝ) ≤ Real.logb 2 (4 : ℝ) := by
          have := hlog_pow_ge 2 1 (by norm_num) (by norm_num); simpa using this
        have hclog : Nat.clog 2 4 ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 4 : ℝ) ≤ 2 := by exact_mod_cast hclog
        push_cast; linarith
      · have hL : (9 : ℝ) / 4 ≤ Real.logb 2 (5 : ℝ) := hlog_pow_ge 9 4 (by norm_num) (by norm_num)
        have hclog : Nat.clog 2 5 ≤ 3 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 5 : ℝ) ≤ 3 := by exact_mod_cast hclog
        push_cast; linarith
      · have hL : (5 : ℝ) / 2 ≤ Real.logb 2 (6 : ℝ) := hlog_pow_ge 5 2 (by norm_num) (by norm_num)
        have hclog : Nat.clog 2 6 ≤ 3 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 6 : ℝ) ≤ 3 := by exact_mod_cast hclog
        push_cast; linarith
      · have hL : (5 : ℝ) / 2 ≤ Real.logb 2 (7 : ℝ) := hlog_pow_ge 5 2 (by norm_num) (by norm_num)
        have hclog : Nat.clog 2 7 ≤ 3 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
        have hclogR : (Nat.clog 2 7 : ℝ) ≤ 3 := by exact_mod_cast hclog
        push_cast; linarith
    · have hL3 : (3 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have := hlog_pow_ge 3 1 (by rw [pow_one]; omega) (by norm_num)
        simpa using this
      have hclog_le : (Nat.clog 2 n : ℝ) ≤ (4 : ℝ) / 3 * Real.logb 2 (n : ℝ) := by
        rw [nat_clog_two_eq_ceil_logb (by omega)]
        have hlt : (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) < Real.logb 2 (n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        linarith
      linarith
  calc (Nat.clog 2 n : ℝ) * (singleEdgeQueryCount n : ℝ)
      ≤ (Nat.clog 2 n : ℝ) * (19 * Real.logb 2 (n : ℝ)) := by gcongr
    _ = ((Nat.clog 2 n : ℝ) * 19) * Real.logb 2 (n : ℝ) := by ring
    _ ≤ (28 * Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) := by gcongr
    _ = 28 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring

end MeasureHelpers

section CliqueRandomized

/-- Single random trial for Clique graphs at scale estimate `d ≥ 1` (`main.tex:591`):
samples `S ~ 𝓤_{1/d}(V)` and runs `singleEdgeAlgOn S`. -/
private noncomputable def cliqueSampleAlg (V : Type*) [Fintype V] (d : ℕ) (hd : 1 ≤ d) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let p : ℝ≥0 := ⟨(1 : ℝ) / (d : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    change (1 : ℝ) / (d : ℝ) ≤ 1
    exact div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
  exact (subsetPMF p hp (Finset.univ : Finset V)).map fun S =>
    singleEdgeToFinder (singleEdgeAlgOn S)

private lemma cliqueSampleAlg_support {V : Type*} [Fintype V] (d : ℕ) (hd : 1 ≤ d) :
    RandQueryBound (cliqueSampleAlg V d hd) (singleEdgeQueryCount (Fintype.card V)) ∧
    ZeroFalsePositive (cliqueSampleAlg V d hd) := by
  classical
  refine ⟨?_, ?_⟩
  · intro alg halg
    unfold cliqueSampleAlg at halg
    rw [PMF.mem_support_map_iff] at halg
    rcases halg with ⟨S, _, rfl⟩
    rw [singleEdgeToFinder_numQueries, singleEdgeAlgOn_numQueries]
    exact singleEdgeQueryCount_mono (by simpa using Finset.card_le_univ S)
  · intro alg halg G e he
    unfold cliqueSampleAlg at halg
    rw [PMF.mem_support_map_iff] at halg
    rcases halg with ⟨S, _, rfl⟩
    exact singleEdgeAlgOn_sound G S e ((singleEdgeToFinder_eval_eq_some_iff _ G e).mp he)

/-- Lower bound `≥ 1/24` on the probability that a random sample `S ~ 𝓤_{1/d}(V)` isolates a
single edge of a `k`-clique when `2 ≤ k ≤ d < 2k` (`main.tex:602`). -/
private lemma cliqueSampleAlg_succ_ge {V : Type*} [Fintype V] {K : Finset V}
    (hk : 2 ≤ K.card) {d : ℕ} (hd_lo : K.card ≤ d) (hd_hi : d < 2 * K.card) :
    (1 : ℝ) / 24 ≤ ((cliqueSampleAlg V d (by omega)).toOuterMeasure
      {alg | FindsEdge (cliqueGraph K) (alg.eval (cliqueGraph K))}).toReal := by
  classical
  set k := K.card
  set p : ℝ≥0 := ⟨(1 : ℝ) / (d : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    rw [← NNReal.coe_le_coe]; change (1 : ℝ) / (d : ℝ) ≤ 1
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ d by omega)) (by positivity)
  set μ := subsetPMF p hp (Finset.univ : Finset V)
  let Ev : Finset V → Set (Finset V) := fun P => {S | P ⊆ S ∧ Disjoint (K \ P) S}
  let Pairs : Finset (Finset V) := K.powersetCard 2
  have hdisj : ∀ P₁ ∈ Pairs, ∀ P₂ ∈ Pairs, P₁ ≠ P₂ → Disjoint (Ev P₁) (Ev P₂) := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Set.disjoint_left]
    intro S hS₁ hS₂
    have hP₁K : P₁ ⊆ K := (Finset.mem_powersetCard.mp hP₁).1
    have hP₂K : P₂ ⊆ K := (Finset.mem_powersetCard.mp hP₂).1
    apply hne
    ext x
    constructor
    · intro hx1
      by_contra hx2
      exact Finset.disjoint_left.mp hS₂.2 (Finset.mem_sdiff.mpr ⟨hP₁K hx1, hx2⟩) (hS₁.1 hx1)
    · intro hx2
      by_contra hx1
      exact Finset.disjoint_left.mp hS₁.2 (Finset.mem_sdiff.mpr ⟨hP₂K hx2, hx1⟩) (hS₂.1 hx2)
  have hsucc_sub : (⋃ P ∈ Pairs, Ev P) ⊆
      {S | FindsEdge (cliqueGraph K)
        ((singleEdgeToFinder (singleEdgeAlgOn S)).eval (cliqueGraph K))} := by
    intro S hS
    rcases Set.mem_iUnion₂.mp hS with ⟨P, hP, hPS, hdisjKP⟩
    rcases Finset.mem_powersetCard.mp hP with ⟨hPK, hPcard⟩
    rcases Finset.card_eq_two.mp hPcard with ⟨x, y, hxy, rfl⟩
    have hxK : x ∈ K := hPK (Finset.mem_insert_self x {y})
    have hyK : y ∈ K := hPK (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have huniq : {e' ∈ (cliqueGraph K).edgeSet | ∀ w ∈ e', w ∈ S} = {s(x, y)} := by
      ext e'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      induction e' using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨⟨haK, hbK, hab⟩, hsub⟩
          have haP : a ∈ ({x, y} : Finset V) := by
            by_contra hnot
            exact Finset.disjoint_left.mp hdisjKP (Finset.mem_sdiff.mpr ⟨haK, hnot⟩)
              (hsub a (Sym2.mem_mk_left a b))
          have hbP : b ∈ ({x, y} : Finset V) := by
            by_contra hnot
            exact Finset.disjoint_left.mp hdisjKP (Finset.mem_sdiff.mpr ⟨hbK, hnot⟩)
              (hsub b (Sym2.mem_mk_right a b))
          simp only [Finset.mem_insert, Finset.mem_singleton] at haP hbP
          rcases haP with rfl | rfl <;> rcases hbP with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
        · intro hEq
          rw [hEq]
          refine ⟨⟨hxK, hyK, hxy⟩, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with hw' | hw'
          · rw [hw']; exact hPS (Finset.mem_insert_self x {y})
          · rw [hw']; exact hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hse := (singleEdgeAlgOn_eq_edge_iff (cliqueGraph K) S s(x, y)).mpr huniq
    have hfe := (singleEdgeToFinder_eval_eq_some_iff _ (cliqueGraph K) s(x, y)).mpr hse
    rw [Set.mem_ofPred_eq, hfe, findsEdge_some_iff]
    exact ⟨hxK, hyK, hxy⟩
  have hterm : ∀ P ∈ Pairs, (μ.toOuterMeasure (Ev P)).toReal =
      ((1 : ℝ) / (d : ℝ)) ^ 2 * (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) := by
    intro P hP
    rcases Finset.mem_powersetCard.mp hP with ⟨hPK, hPcard⟩
    have hIE := subsetPMF_include_exclude p hp (Finset.subset_univ P) (Finset.subset_univ (K \ P))
      Finset.disjoint_sdiff
    change (μ.toOuterMeasure (Ev P)).toReal = _
    rw [show Ev P = {U | P ⊆ U ∧ Disjoint (K \ P) U} from rfl, hIE, hPcard,
      Finset.card_sdiff_of_subset hPK, hPcard]
    rfl
  have hsum_eq : (μ.toOuterMeasure (⋃ P ∈ Pairs, Ev P)).toReal =
      (k.choose 2 : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ 2 * (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) := by
    rw [toOuterMeasure_biUnion_finset_eq_sum_of_disjoint μ Pairs Ev hdisj,
      Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard 2 K, mul_assoc]
  have hprob_ge : (1 : ℝ) / 24 ≤
      (k.choose 2 : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ 2 * (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have h1sub_nn : 0 ≤ 1 - (1 : ℝ) / (d : ℝ) := by
      have : (1 : ℝ) / (d : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ d by omega)) hd_pos.le
      linarith
    have h1sub_le1 : 1 - (1 : ℝ) / (d : ℝ) ≤ 1 := by
      linarith [show (0 : ℝ) < 1 / (d : ℝ) by positivity]
    by_cases hk2 : k = 2
    · -- `k = 2`, so `2 ≤ d ≤ 3`
      have hd_ge2 : 2 ≤ d := by omega
      have hd_le3 : d ≤ 3 := by omega
      interval_cases d
      · rw [hk2]; norm_num [Nat.choose_two_right]
      · rw [hk2]; norm_num [Nat.choose_two_right]
    · have hk3 : 3 ≤ k := by omega
      have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hnat : 2 * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
        have hR : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          have : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
          linarith
        linarith
      have hbase_exp : Real.exp (-1) ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (d - 1) :=
        one_sub_inv_pow_pred_ge_exp_neg_one (by omega)
      have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3k : (2 : ℝ) * (k : ℝ) ≤ 3 * ((k : ℝ) - 1) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      by_cases hmid : 2 * d ≤ 3 * k
      · have hmidR : (2 : ℝ) * (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hmid
        have hfrac : (4 : ℝ) / 27 ≤ (k.choose 2 : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [hchoose, div_pow, one_pow, mul_div_assoc', mul_one, div_div,
            le_div_iff₀ (by positivity)]
          nlinarith
        have hpow_ge : (1 : ℝ) / 3 ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) := by
          have h1 : Real.exp (-1) ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) :=
            hbase_exp.trans (pow_le_pow_of_le_one h1sub_nn h1sub_le1 (by omega))
          have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos 1) (by linarith)
          exact h2.trans h1
        have := mul_le_mul hfrac hpow_ge (by positivity) (by positivity)
        linarith
      · have hhiR : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hd_hi.le
        have hfrac : (1 : ℝ) / 12 ≤ (k.choose 2 : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [hchoose, div_pow, one_pow, mul_div_assoc', mul_one, div_div,
            le_div_iff₀ (by positivity)]
          nlinarith
        have hpow_ge : (1 : ℝ) / 2 ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2) := by
          have h3_le : 3 * (k - 2) ≤ 2 * (d - 1) := by omega
          have hcube : ((1 : ℝ) / 2) ^ 3 ≤ ((1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2)) ^ 3 := by
            calc ((1 : ℝ) / 2) ^ 3
                = 1 / 8 := by norm_num
              _ ≤ (Real.exp (-1)) ^ 2 := by
                  rw [Real.exp_neg, inv_pow, one_div]
                  exact inv_anti₀ (by positivity) (by nlinarith [Real.exp_pos 1])
              _ ≤ ((1 - (1 : ℝ) / (d : ℝ)) ^ (d - 1)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hbase_exp 2
              _ = (1 - (1 : ℝ) / (d : ℝ)) ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
              _ ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (3 * (k - 2)) :=
                  pow_le_pow_of_le_one h1sub_nn h1sub_le1 h3_le
              _ = ((1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2)) ^ 3 := by rw [← pow_mul, mul_comm]
          by_contra hlt
          push Not at hlt
          have hlt3 : ((1 - (1 : ℝ) / (d : ℝ)) ^ (k - 2)) ^ 3 < ((1 : ℝ) / 2) ^ 3 :=
            pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
          linarith
        have := mul_le_mul hfrac hpow_ge (by positivity) (by positivity)
        linarith
  have hmap : ((cliqueSampleAlg V d (by omega)).toOuterMeasure
      {alg | FindsEdge (cliqueGraph K) (alg.eval (cliqueGraph K))}).toReal =
      (μ.toOuterMeasure {S | FindsEdge (cliqueGraph K)
        ((singleEdgeToFinder (singleEdgeAlgOn S)).eval (cliqueGraph K))}).toReal := by
    unfold cliqueSampleAlg
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  calc (1 : ℝ) / 24
      ≤ (μ.toOuterMeasure (⋃ P ∈ Pairs, Ev P)).toReal := by rw [hsum_eq]; exact hprob_ge
    _ ≤ (μ.toOuterMeasure {S | FindsEdge (cliqueGraph K)
          ((singleEdgeToFinder (singleEdgeAlgOn S)).eval (cliqueGraph K))}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono hsucc_sub)

/-- Randomized non-adaptive algorithm for Clique graphs (`main.tex:590-595`):
for each dyadic scale `d = 2^(i+1)` (`i < ⌈log₂ n⌉`), runs `⌈24 c ln n⌉` independent
`cliqueSampleAlg` trials in parallel. -/
noncomputable def randCliqueAlg (V : Type*) [Fintype V] (c : ℝ) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  let levels := Nat.clog 2 (Fintype.card V)
  let t := Nat.ceil (c * 24 * Real.log (Fintype.card V : ℝ))
  combineRandAlgs fun i : Fin levels =>
    repeatRandAlg (cliqueSampleAlg V (2 ^ (i.1 + 1)) (Nat.one_le_two_pow)) t

/-- **Section 5.3, Randomized Clique Upper Bound** (`main.tex:596-604`):
For `|V| ≥ 2` and `c ≥ 1 / ln |V|`, `randCliqueAlg V c` makes at most `c · 500 · (log₂ |V|)³`
queries, has zero false positives, and finds an edge in every Clique graph with failure
probability at most `|V|^(-c)`. -/
theorem lemma_rand_clique_upper (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 1 / Real.log (Fintype.card V : ℝ) ≤ c) :
    ∃ q : ℕ,
      (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
      RandQueryBound (randCliqueAlg V c) q ∧
      ZeroFalsePositive (randCliqueAlg V c) ∧
      RandFindsEdge (randCliqueAlg V c) {G | IsCliqueGraph G}
        ((Fintype.card V : ℝ) ^ (-c)) := by
  classical
  set n := Fintype.card V
  set levels := Nat.clog 2 n
  set t := Nat.ceil (c * 24 * Real.log (n : ℝ))
  let q : ℕ := levels * (t * singleEdgeQueryCount n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc_log : 1 ≤ c * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hlog_pos).mp hc
    linarith
  have hc_pos : 0 < c := by nlinarith
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · -- Query bound `q ≤ c * 500 * (log₂ n)^3`
    have ht_le : (t : ℝ) ≤ 25 * c * Real.log (n : ℝ) := by
      have hlt : (t : ℝ) < c * 24 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hln_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hlog2_le : Real.log 2 ≤ 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
    have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    have ht_logb : (t : ℝ) ≤ 17.5 * c * Real.logb 2 (n : ℝ) := by
      rw [hln_eq] at ht_le
      have hmul : (25 * c * Real.logb 2 (n : ℝ)) * Real.log 2 ≤
          (25 * c * Real.logb 2 (n : ℝ)) * 0.7 :=
        mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      linarith
    have h28 := clog_mul_singleEdgeQueryCount_le_28_sq hn
    have hqR : (q : ℝ) = (t : ℝ) * ((levels : ℝ) * (singleEdgeQueryCount n : ℝ)) := by
      dsimp only [q]; push_cast; ring
    rw [hqR]
    have h1 : (t : ℝ) * ((levels : ℝ) * (singleEdgeQueryCount n : ℝ)) ≤
        (17.5 * c * Real.logb 2 (n : ℝ)) * (28 * (Real.logb 2 (n : ℝ)) ^ 2) :=
      mul_le_mul ht_logb h28 (by positivity) (by positivity)
    nlinarith [pow_nonneg hL_nn 3]
  · -- `RandQueryBound`
    have hq_sum : ∑ _i : Fin levels, t * singleEdgeQueryCount n = q := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hq_sum]
    exact combineRandAlgs_queryBound _ _ fun i =>
      repeatRandAlg_queryBound _ (cliqueSampleAlg_support _ _).1 t
  · -- `ZeroFalsePositive`
    exact combineRandAlgs_zeroFalsePositive _ fun i =>
      repeatRandAlg_zeroFalsePositive _ (cliqueSampleAlg_support _ _).2 t
  · -- `RandFindsEdge`
    rw [randFindsEdge_iff]
    intro G hCl
    rcases hCl with ⟨K, hG_adj⟩
    have hG_eq : G = cliqueGraph K := by
      ext x y; exact hG_adj x y
    subst hG_eq
    by_cases hk2 : K.card ≤ 1
    · -- Empty graph: zero-false-positive algorithm always outputs `none` = `FindsEdge`!
      have hempty : (cliqueGraph K).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        induction e using Sym2.ind with
        | _ a b => rintro ⟨ha, hb, hab⟩; exact hab (Finset.card_le_one.mp hk2 a ha b hb)
      have hzfp := combineRandAlgs_zeroFalsePositive
        (fun i : Fin levels =>
          repeatRandAlg (cliqueSampleAlg V (2 ^ (i.1 + 1)) Nat.one_le_two_pow) t)
        (fun i => repeatRandAlg_zeroFalsePositive _ (cliqueSampleAlg_support _ _).2 t)
      have h0 : ((randCliqueAlg V c).toOuterMeasure
          {alg | ¬ FindsEdge (cliqueGraph K) (alg.eval (cliqueGraph K))}) = 0 := by
        refine le_antisymm ?_ bot_le
        calc (randCliqueAlg V c).toOuterMeasure _
            ≤ (randCliqueAlg V c).toOuterMeasure ∅ := by
              refine toOuterMeasure_mono_on_support _ fun alg halg hnot => ?_
              exfalso; apply hnot
              refine ⟨fun e he => hzfp alg halg (cliqueGraph K) e he, ?_⟩
              intro hne; rw [hempty] at hne; exact (hne.ne_empty rfl).elim
          _ = 0 := (randCliqueAlg V c).toOuterMeasure.empty
      rw [h0, ENNReal.toReal_zero]
      exact Real.rpow_nonneg hn_pos.le _
    · -- Nonempty clique `2 ≤ K.card ≤ n`: pick dyadic scale `i = Nat.clog 2 K.card - 1`
      have hk_ge2 : 2 ≤ K.card := by omega
      have hclog_k_pos : 1 ≤ Nat.clog 2 K.card := by
        have : 0 < Nat.clog 2 K.card := Nat.clog_pos (by norm_num) (by omega)
        omega
      have hclog_k_le : Nat.clog 2 K.card ≤ levels :=
        Nat.clog_mono_right 2 (by simpa [n] using Finset.card_le_univ K)
      let i₀ : Fin levels := ⟨Nat.clog 2 K.card - 1, by omega⟩
      have hd_eq : 2 ^ (i₀.1 + 1) = 2 ^ Nat.clog 2 K.card := by
        congr 1; dsimp only [i₀]; omega
      have hd_lo : K.card ≤ 2 ^ (i₀.1 + 1) := by
        rw [hd_eq]; exact Nat.le_pow_clog (by norm_num) K.card
      have hd_hi : 2 ^ (i₀.1 + 1) < 2 * K.card := by
        have hlt : 2 ^ (Nat.clog 2 K.card - 1) < K.card :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        rw [hd_eq, show Nat.clog 2 K.card = (Nat.clog 2 K.card - 1) + 1 by omega, pow_succ,
          mul_comm]
        omega
      have hsucc_1 := cliqueSampleAlg_succ_ge hk_ge2 hd_lo hd_hi
      have ht_ge : c * Real.log (n : ℝ) / ((1 : ℝ) / 24) ≤ (t : ℝ) := by
        have h1 : c * 24 * Real.log (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
        linarith
      have hfail_t :
          ((repeatRandAlg (cliqueSampleAlg V (2 ^ (i₀.1 + 1)) Nat.one_le_two_pow) t).toOuterMeasure
          {alg | ¬ FindsEdge (cliqueGraph K) (alg.eval (cliqueGraph K))}).toReal ≤
          (n : ℝ) ^ (-c) :=
        repeatRandAlg_fail_le_rpow (cliqueSampleAlg_support _ _).2 hn
          (p := (1 : ℝ) / 24) (by norm_num) (by norm_num) hsucc_1 ht_ge
      exact (combineRandAlgs_fail_le _
        (fun i => repeatRandAlg_zeroFalsePositive _ (cliqueSampleAlg_support _ _).2 t)
        (cliqueGraph K) i₀).trans hfail_t

private lemma counterexample_rand_clique_small_c_aux (n : ℕ) (hn_eq : n = 2 ^ 14) :
    let c : ℝ := 1 / (1000 * (14 : ℝ) ^ 3)
    0 < c ∧
    ∀ (μ : RandNonAdaptiveAlg (Fin n) (Option (Sym2 (Fin n)))) (q : ℕ),
      (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card (Fin n) : ℝ)) ^ 3 →
      RandQueryBound μ q →
      ¬ RandFindsEdge μ {G | IsCliqueGraph G} ((Fintype.card (Fin n) : ℝ) ^ (-c)) := by
  intro c
  have hc_pos : 0 < c := by positivity
  refine ⟨hc_pos, fun μ q hq_bound hq hsolve => ?_⟩
  have hlog : Real.logb 2 (Fintype.card (Fin n) : ℝ) = 14 := by
    rw [Fintype.card_fin, hn_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hlog] at hq_bound
  have hq0 : q = 0 := by
    have hlt : (q : ℝ) < 1 := by
      dsimp only [c] at hq_bound
      norm_num at hq_bound
      linarith
    have hq_lt : q < 1 := by exact_mod_cast hlt
    omega
  subst hq0
  have hbot : (⊥ : SimpleGraph (Fin n)) ∈ {G | IsCliqueGraph G} := by
    refine ⟨∅, fun x y => ?_⟩
    simp
  have hsing : ∀ G : SimpleGraph (Fin n), IsSingletonGraph G → G ∈ {G | IsCliqueGraph G} := by
    rintro G ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v :=
        G.ne_of_adj (by change s(u, v) ∈ G.edgeSet; rw [he]; exact Set.mem_singleton _)
      refine ⟨{u, v}, fun x y => ?_⟩
      change s(x, y) ∈ G.edgeSet ↔ _
      rw [he, Set.mem_singleton_iff, Sym2.eq_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr rfl, huv⟩
        · exact ⟨Or.inr rfl, Or.inl rfl, huv.symm⟩
      · rintro ⟨rfl | rfl, rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
  have hlb := zero_query_rand_max_error_ge hbot hsing μ hq hsolve
  have hn_pos : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin, hn_eq]; positivity
  have hchoose_ge : 100000000 ≤ (Fintype.card (Fin n)).choose 2 := by
    rw [Fintype.card_fin, hn_eq]; norm_num [Nat.choose_two_right]
  have hlb_hi : 1 - (1 : ℝ) / 100000000 ≤ (Fintype.card (Fin n) : ℝ) ^ (-c) := by
    have hcR : (100000000 : ℝ) ≤ ((Fintype.card (Fin n)).choose 2 : ℝ) := by
      exact_mod_cast hchoose_ge
    have : 1 / (((Fintype.card (Fin n)).choose 2 : ℝ) + 1) ≤ (1 : ℝ) / 100000000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    push_cast at hlb
    linarith
  have hnc_lt : (Fintype.card (Fin n) : ℝ) ^ (-c) < 1 - (1 : ℝ) / 100000000 := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hlog_ge : (9 : ℝ) ≤ Real.log (Fintype.card (Fin n) : ℝ) := by
      rw [Fintype.card_fin, hn_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      norm_num at *
      linarith
    have hexp_arg : Real.log (Fintype.card (Fin n) : ℝ) * (-c) ≤ -(1 : ℝ) / 400000 := by
      dsimp only [c]; nlinarith
    have h1 := Real.exp_le_exp.mpr hexp_arg
    have h2 : Real.exp (-(1 : ℝ) / 400000) < 1 - (1 : ℝ) / 100000000 := by
      rw [show -(1 : ℝ) / 400000 = -((1 : ℝ) / 400000) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have hadd := Real.add_one_le_exp ((1 : ℝ) / 400000)
      linarith
    exact lt_of_le_of_lt h1 h2
  linarith

/-- **Refutation of the unconstrained `∀ c > 0` literal Clique statement** (`main.tex:596-598`):
without `c ≥ 1 / ln n` (or `⌈·⌉`), choosing `c = 1 / (1000 · 14³)` on `n = 2¹⁴` forces `q = 0`
queries, where error exceeds `n^(-c)`. -/
theorem counterexample_rand_clique_small_c :
    ∃ (n : ℕ) (c : ℝ), 2 ≤ n ∧ 0 < c ∧
      ∀ (μ : RandNonAdaptiveAlg (Fin n) (Option (Sym2 (Fin n)))) (q : ℕ),
        (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card (Fin n) : ℝ)) ^ 3 →
        RandQueryBound μ q →
        ¬ RandFindsEdge μ {G | IsCliqueGraph G} ((Fintype.card (Fin n) : ℝ) ^ (-c)) := by
  have h := counterexample_rand_clique_small_c_aux (2 ^ 14) rfl
  exact ⟨2 ^ 14, 1 / (1000 * (14 : ℝ) ^ 3), by norm_num, h.1, h.2⟩

end CliqueRandomized

section MatchingRandomized

/-- Single random trial for Matching graphs at scale estimate `d ≥ 1` (`main.tex:645`):
samples `S ~ 𝓤_{1/√d}(V)` and runs `singleEdgeAlgOn S`. -/
private noncomputable def matchingSampleAlg (V : Type*) [Fintype V] (d : ℕ) (hd : 1 ≤ d) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let p : ℝ≥0 := ⟨(1 : ℝ) / Real.sqrt (d : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    change (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    exact div_le_one_of_le₀ hsq1 (by positivity)
  exact (subsetPMF p hp (Finset.univ : Finset V)).map fun S =>
    singleEdgeToFinder (singleEdgeAlgOn S)

private lemma matchingSampleAlg_support {V : Type*} [Fintype V] (d : ℕ) (hd : 1 ≤ d) :
    RandQueryBound (matchingSampleAlg V d hd) (singleEdgeQueryCount (Fintype.card V)) ∧
    ZeroFalsePositive (matchingSampleAlg V d hd) := by
  classical
  refine ⟨?_, ?_⟩
  · intro alg halg
    unfold matchingSampleAlg at halg
    rw [PMF.mem_support_map_iff] at halg
    rcases halg with ⟨S, _, rfl⟩
    rw [singleEdgeToFinder_numQueries, singleEdgeAlgOn_numQueries]
    exact singleEdgeQueryCount_mono (by simpa using Finset.card_le_univ S)
  · intro alg halg G e he
    unfold matchingSampleAlg at halg
    rw [PMF.mem_support_map_iff] at halg
    rcases halg with ⟨S, _, rfl⟩
    exact singleEdgeAlgOn_sound G S e ((singleEdgeToFinder_eval_eq_some_iff _ G e).mp he)

/-- Lower bound `≥ 1/6` on the probability that `S ~ 𝓤_{1/√d}(V)` isolates a single edge of a
matching `G` with `m = |E(G)| ≥ 1` edges when `m ≤ d < 2m` (`main.tex:657`). -/
private lemma matchingSampleAlg_succ_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hM : IsMatchingGraph G)
    (hm : 1 ≤ G.edgeFinset.card) {d : ℕ}
    (hd_lo : G.edgeFinset.card ≤ d) (hd_hi : d < 2 * G.edgeFinset.card) :
    (1 : ℝ) / 6 ≤ ((matchingSampleAlg V d (by omega)).toOuterMeasure
      {alg | FindsEdge G (alg.eval G)}).toReal := by
  classical
  set m := G.edgeFinset.card
  set p : ℝ≥0 := ⟨(1 : ℝ) / Real.sqrt (d : ℝ), by positivity⟩
  have hp : p ≤ 1 := by
    rw [← NNReal.coe_le_coe]; change (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
    exact div_le_one_of_le₀ hsq1 (by positivity)
  set μ := subsetPMF p hp (Finset.univ : Finset V)
  let edgePair : Sym2 V → Finset V := fun e => Finset.univ.filter fun v => v ∈ e
  have hedgePair_card : ∀ e ∈ G.edgeFinset, (edgePair e).card = 2 := by
    intro e he
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj heG
      have hset : edgePair s(x, y) = {x, y} := by
        ext v; simp [edgePair, Sym2.mem_iff]
      rw [hset, Finset.card_pair hxy]
  have hedgePair_disj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ →
      Disjoint (edgePair e₁) (edgePair e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hv₁' : v ∈ e₁ := (Finset.mem_filter.mp hv₁).2
    have hv₂' : v ∈ e₂ := (Finset.mem_filter.mp hv₂).2
    have he₁G : e₁ ∈ G.edgeSet := G.mem_edgeFinset.mp he₁
    have he₂G : e₂ ∈ G.edgeSet := G.mem_edgeFinset.mp he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        rcases Sym2.mem_iff.mp hv₁' with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv₂' with rfl | rfl
        · exact hne (by rw [hM v b d he₁G he₂G])
        · exact hne (by rw [hM v b c he₁G he₂G.symm, Sym2.eq_swap])
        · exact hne (by rw [hM v a d he₁G.symm he₂G, Sym2.eq_swap])
        · exact hne (by rw [hM v a c he₁G.symm he₂G.symm])
  have hedgePair_inj : Set.InjOn edgePair (G.edgeFinset : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ hEq
    by_contra hne
    have hd := hedgePair_disj e₁ he₁ e₂ he₂ hne
    rw [hEq, disjoint_self, Finset.bot_eq_empty] at hd
    have hc := hedgePair_card e₂ he₂
    rw [hd, Finset.card_empty] at hc
    omega
  let Ev : Sym2 V → Set (Finset V) := fun e =>
    {S | edgePair e ⊆ S ∧ ∀ e' ∈ G.edgeFinset.erase e, ¬ edgePair e' ⊆ S}
  have hdisj_Ev : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ →
      Disjoint (Ev e₁) (Ev e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro S hS₁ hS₂
    exact hS₁.2 e₂ (Finset.mem_erase.mpr ⟨hne.symm, he₂⟩) hS₂.1
  have hsucc_sub : (⋃ e ∈ G.edgeFinset, Ev e) ⊆
      {S | FindsEdge G ((singleEdgeToFinder (singleEdgeAlgOn S)).eval G)} := by
    intro S hS
    rcases Set.mem_iUnion₂.mp hS with ⟨e, he, hsub_e, hno_other⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    have huniq : {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ S} = {e} := by
      ext e'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨he'G, hsub'⟩
        by_contra hne
        have he'fin : e' ∈ G.edgeFinset.erase e :=
          Finset.mem_erase.mpr ⟨hne, G.mem_edgeFinset.mpr he'G⟩
        apply hno_other e' he'fin
        intro w hw
        exact hsub' w (Finset.mem_filter.mp hw).2
      · intro hEq
        subst hEq
        exact ⟨heG, fun w hw => hsub_e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
    have hse := (singleEdgeAlgOn_eq_edge_iff G S e).mpr huniq
    have hfe := (singleEdgeToFinder_eval_eq_some_iff _ G e).mpr hse
    rw [Set.mem_ofPred_eq, hfe, findsEdge_some_iff]
    exact heG
  have hp2 : (p : ℝ) ^ 2 = (1 : ℝ) / (d : ℝ) := by
    change ((1 : ℝ) / Real.sqrt (d : ℝ)) ^ 2 = (1 : ℝ) / (d : ℝ)
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hterm : ∀ e ∈ G.edgeFinset, (μ.toOuterMeasure (Ev e)).toReal =
      ((1 : ℝ) / (d : ℝ)) * (1 - (1 : ℝ) / (d : ℝ)) ^ (m - 1) := by
    intro e he
    let B : Finset (Finset V) := (G.edgeFinset.erase e).image edgePair
    have hEv_eq : Ev e = {U | edgePair e ⊆ U ∧ ∀ P ∈ B, ¬ P ⊆ U} := by
      ext U
      simp only [Ev, B, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    have hB_sub : ∀ P ∈ B, P ⊆ Finset.univ ∧ P.card = 2 := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨e', he', rfl⟩
      exact ⟨Finset.subset_univ _, hedgePair_card e' (Finset.mem_of_mem_erase he')⟩
    have hB_disj : ∀ P₁ ∈ B, ∀ P₂ ∈ B, P₁ ≠ P₂ → Disjoint P₁ P₂ := by
      intro P₁ hP₁ P₂ hP₂ hne
      rcases Finset.mem_image.mp hP₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hP₂ with ⟨e₂, he₂, rfl⟩
      exact hedgePair_disj e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
        (fun hEq => hne (by rw [hEq]))
    have hI_disj : ∀ P ∈ B, Disjoint (edgePair e) P := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨e', he', rfl⟩
      exact hedgePair_disj e he e' (Finset.mem_of_mem_erase he')
        (Finset.ne_of_mem_erase he').symm
    have hB_card : B.card = m - 1 := by
      rw [Finset.card_image_of_injOn (hedgePair_inj.mono (by
        intro x hx; exact Finset.mem_of_mem_erase hx)), Finset.card_erase_of_mem he]
    rw [hEv_eq, subsetPMF_disjoint_pairs_exact p hp Finset.univ B hB_sub hB_disj (edgePair e)
      (Finset.subset_univ _) hI_disj, hedgePair_card e he, hB_card, hp2]
  have hsum_eq : (μ.toOuterMeasure (⋃ e ∈ G.edgeFinset, Ev e)).toReal =
      (m : ℝ) * ((1 : ℝ) / (d : ℝ)) * (1 - (1 : ℝ) / (d : ℝ)) ^ (m - 1) := by
    rw [toOuterMeasure_biUnion_finset_eq_sum_of_disjoint μ G.edgeFinset Ev hdisj_Ev,
      Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hprob_ge : (1 : ℝ) / 6 ≤
      (m : ℝ) * ((1 : ℝ) / (d : ℝ)) * (1 - (1 : ℝ) / (d : ℝ)) ^ (m - 1) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hmd : (1 : ℝ) / 2 ≤ (m : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hd_pos]
      have : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hd_hi.le
      linarith
    have hpow : (1 : ℝ) / 3 ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (m - 1) := by
      by_cases hm1 : m = 1
      · rw [hm1]; norm_num
      · have h1sub_nn : 0 ≤ 1 - (1 : ℝ) / (d : ℝ) := by
          have : (1 : ℝ) / (d : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ d by omega)) hd_pos.le
          linarith
        have h1sub_le1 : 1 - (1 : ℝ) / (d : ℝ) ≤ 1 := by
          linarith [show (0 : ℝ) < 1 / (d : ℝ) by positivity]
        have h1 : Real.exp (-1) ≤ (1 - (1 : ℝ) / (d : ℝ)) ^ (m - 1) :=
          (one_sub_inv_pow_pred_ge_exp_neg_one (by omega : 1 ≤ d)).trans
            (pow_le_pow_of_le_one h1sub_nn h1sub_le1 (by omega))
        have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
        exact h2.trans h1
    have := mul_le_mul hmd hpow (by positivity) (by positivity)
    linarith
  have hmap : ((matchingSampleAlg V d (by omega)).toOuterMeasure
      {alg | FindsEdge G (alg.eval G)}).toReal =
      (μ.toOuterMeasure
        {S | FindsEdge G ((singleEdgeToFinder (singleEdgeAlgOn S)).eval G)}).toReal := by
    unfold matchingSampleAlg
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  calc (1 : ℝ) / 6
      ≤ (μ.toOuterMeasure (⋃ e ∈ G.edgeFinset, Ev e)).toReal := by rw [hsum_eq]; exact hprob_ge
    _ ≤ (μ.toOuterMeasure
          {S | FindsEdge G ((singleEdgeToFinder (singleEdgeAlgOn S)).eval G)}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono hsucc_sub)

/-- Randomized non-adaptive algorithm for Matching graphs (`main.tex:643-649`):
for each dyadic scale `d = 2^i` (`i < ⌈log₂ n⌉`), runs `⌈6 c ln n⌉` independent
`matchingSampleAlg` trials in parallel. -/
noncomputable def randMatchingAlg (V : Type*) [Fintype V] (c : ℝ) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  let levels := Nat.clog 2 (Fintype.card V)
  let t := Nat.ceil (c * 6 * Real.log (Fintype.card V : ℝ))
  combineRandAlgs fun i : Fin levels =>
    repeatRandAlg (matchingSampleAlg V (2 ^ i.1) Nat.one_le_two_pow) t

/-- **Section 5.4, Repaired Randomized Matching Upper Bound** (`main.tex:649-659`):
For `|V| ≥ 2` and `c ≥ 1 / ln |V|`, `randMatchingAlg V c` makes at most `c · 500 · (log₂ |V|)³`
queries (repairing the literal `log² n` typo in `main.tex:652`), has zero false positives, and
finds an edge in every Matching graph with failure probability at most `|V|^(-c)`. -/
theorem lemma_rand_matching_upper (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 1 / Real.log (Fintype.card V : ℝ) ≤ c) :
    ∃ q : ℕ,
      (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
      RandQueryBound (randMatchingAlg V c) q ∧
      ZeroFalsePositive (randMatchingAlg V c) ∧
      RandFindsEdge (randMatchingAlg V c) {G | IsMatchingGraph G}
        ((Fintype.card V : ℝ) ^ (-c)) := by
  classical
  set n := Fintype.card V
  set levels := Nat.clog 2 n
  set t := Nat.ceil (c * 6 * Real.log (n : ℝ))
  let q : ℕ := levels * (t * singleEdgeQueryCount n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc_log : 1 ≤ c * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hlog_pos).mp hc; linarith
  have hc_pos : 0 < c := by nlinarith
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · -- Query bound `q ≤ c * 500 * (log₂ n)^3`
    have ht_le : (t : ℝ) ≤ 7 * c * Real.log (n : ℝ) := by
      have hlt : (t : ℝ) < c * 6 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hln_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hlog2_le : Real.log 2 ≤ 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
    have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    have ht_logb : (t : ℝ) ≤ 5 * c * Real.logb 2 (n : ℝ) := by
      rw [hln_eq] at ht_le
      have hmul : (7 * c * Real.logb 2 (n : ℝ)) * Real.log 2 ≤
          (7 * c * Real.logb 2 (n : ℝ)) * 0.7 :=
        mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      linarith
    have h28 := clog_mul_singleEdgeQueryCount_le_28_sq hn
    have hqR : (q : ℝ) = (t : ℝ) * ((levels : ℝ) * (singleEdgeQueryCount n : ℝ)) := by
      dsimp only [q]; push_cast; ring
    rw [hqR]
    have h1 : (t : ℝ) * ((levels : ℝ) * (singleEdgeQueryCount n : ℝ)) ≤
        (5 * c * Real.logb 2 (n : ℝ)) * (28 * (Real.logb 2 (n : ℝ)) ^ 2) :=
      mul_le_mul ht_logb h28 (by positivity) (by positivity)
    nlinarith [pow_nonneg hL_nn 3]
  · -- `RandQueryBound`
    have hq_sum : ∑ _i : Fin levels, t * singleEdgeQueryCount n = q := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hq_sum]
    exact combineRandAlgs_queryBound _ _ fun i =>
      repeatRandAlg_queryBound _ (matchingSampleAlg_support _ _).1 t
  · -- `ZeroFalsePositive`
    exact combineRandAlgs_zeroFalsePositive _ fun i =>
      repeatRandAlg_zeroFalsePositive _ (matchingSampleAlg_support _ _).2 t
  · -- `RandFindsEdge`
    rw [randFindsEdge_iff]
    intro G hM
    by_cases hm0 : G.edgeFinset.card = 0
    · have hempty : G.edgeSet = ∅ := by
        rw [Finset.card_eq_zero] at hm0
        ext e; rw [← G.mem_edgeFinset, hm0]; simp
      have hzfp := combineRandAlgs_zeroFalsePositive
        (fun i : Fin levels => repeatRandAlg (matchingSampleAlg V (2 ^ i.1) Nat.one_le_two_pow) t)
        (fun i => repeatRandAlg_zeroFalsePositive _ (matchingSampleAlg_support _ _).2 t)
      have h0 : ((randMatchingAlg V c).toOuterMeasure
          {alg | ¬ FindsEdge G (alg.eval G)}) = 0 := by
        refine le_antisymm ?_ bot_le
        calc (randMatchingAlg V c).toOuterMeasure _
            ≤ (randMatchingAlg V c).toOuterMeasure ∅ := by
              refine toOuterMeasure_mono_on_support _ fun alg halg hnot => ?_
              exfalso; apply hnot
              refine ⟨fun e he => hzfp alg halg G e he, ?_⟩
              intro hne; rw [hempty] at hne; exact (hne.ne_empty rfl).elim
          _ = 0 := (randMatchingAlg V c).toOuterMeasure.empty
      rw [h0, ENNReal.toReal_zero]
      exact Real.rpow_nonneg hn_pos.le _
    · -- Nonempty matching: `1 ≤ m ≤ n / 2`, so `Nat.clog 2 m < Nat.clog 2 n`
      have hm_pos : 1 ≤ G.edgeFinset.card := Nat.pos_of_ne_zero hm0
      have hm_le_half : 2 * G.edgeFinset.card ≤ n := by
        let ep : Sym2 V → Finset V := fun e => Finset.univ.filter fun v => v ∈ e
        have hep_card : ∀ e ∈ G.edgeFinset, (ep e).card = 2 := by
          intro e he
          have heG := G.mem_edgeFinset.mp he
          induction e using Sym2.ind with
          | _ x y =>
            have hset : ep s(x, y) = {x, y} := by ext v; simp [ep, Sym2.mem_iff]
            rw [hset, Finset.card_pair (G.ne_of_adj heG)]
        have hep_disj : (G.edgeFinset : Set (Sym2 V)).PairwiseDisjoint ep := by
          intro e₁ he₁ e₂ he₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro v hv₁ hv₂
          have hv₁' := (Finset.mem_filter.mp hv₁).2
          have hv₂' := (Finset.mem_filter.mp hv₂).2
          have he₁G := G.mem_edgeFinset.mp he₁
          have he₂G := G.mem_edgeFinset.mp he₂
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ x y =>
              rcases Sym2.mem_iff.mp hv₁' with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hv₂' with rfl | rfl
              · exact hne (by rw [hM v b y he₁G he₂G])
              · exact hne (by rw [hM v b x he₁G he₂G.symm, Sym2.eq_swap])
              · exact hne (by rw [hM v a y he₁G.symm he₂G, Sym2.eq_swap])
              · exact hne (by rw [hM v a x he₁G.symm he₂G.symm])
        calc 2 * G.edgeFinset.card
            = ∑ _e ∈ G.edgeFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ e ∈ G.edgeFinset, (ep e).card := (Finset.sum_congr rfl hep_card).symm
          _ = (G.edgeFinset.biUnion ep).card := (Finset.card_biUnion hep_disj).symm
          _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
          _ = n := Finset.card_univ
      have hclog_lt : Nat.clog 2 G.edgeFinset.card < levels := by
        by_cases hm1 : G.edgeFinset.card = 1
        · rw [hm1]
          have h0 : Nat.clog 2 1 = 0 := by norm_num [Nat.clog]
          have hpos : 0 < levels := Nat.clog_pos (by norm_num) (by omega)
          omega
        · have hpos : 1 ≤ Nat.clog 2 G.edgeFinset.card := by
            have : 0 < Nat.clog 2 G.edgeFinset.card := Nat.clog_pos (by norm_num) (by omega)
            omega
          have hlt : 2 ^ (Nat.clog 2 G.edgeFinset.card) < 2 * G.edgeFinset.card := by
            have h1 : 2 ^ (Nat.clog 2 G.edgeFinset.card - 1) < G.edgeFinset.card :=
              (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
            rw [show Nat.clog 2 G.edgeFinset.card = (Nat.clog 2 G.edgeFinset.card - 1) + 1 by omega,
              pow_succ, mul_comm]
            omega
          exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      let i₀ : Fin levels := ⟨Nat.clog 2 G.edgeFinset.card, hclog_lt⟩
      have hd_lo : G.edgeFinset.card ≤ 2 ^ i₀.1 := Nat.le_pow_clog (by norm_num) _
      have hd_hi : 2 ^ i₀.1 < 2 * G.edgeFinset.card := by
        by_cases hm1 : G.edgeFinset.card = 1
        · dsimp only [i₀]; rw [hm1]; norm_num [Nat.clog]
        · have hpos : 1 ≤ Nat.clog 2 G.edgeFinset.card := by
            have : 0 < Nat.clog 2 G.edgeFinset.card := Nat.clog_pos (by norm_num) (by omega); omega
          have h1 : 2 ^ (Nat.clog 2 G.edgeFinset.card - 1) < G.edgeFinset.card :=
            (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
          dsimp only [i₀]
          rw [show Nat.clog 2 G.edgeFinset.card = (Nat.clog 2 G.edgeFinset.card - 1) + 1 by omega,
            pow_succ, mul_comm]
          omega
      have hsucc_1 := matchingSampleAlg_succ_ge G hM hm_pos hd_lo hd_hi
      have ht_ge : c * Real.log (n : ℝ) / ((1 : ℝ) / 6) ≤ (t : ℝ) := by
        have h1 : c * 6 * Real.log (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
        linarith
      have hfail_t :
          ((repeatRandAlg (matchingSampleAlg V (2 ^ i₀.1) Nat.one_le_two_pow) t).toOuterMeasure
          {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤ (n : ℝ) ^ (-c) :=
        repeatRandAlg_fail_le_rpow (matchingSampleAlg_support _ _).2 hn
          (p := (1 : ℝ) / 6) (by norm_num) (by norm_num) hsucc_1 ht_ge
      exact (combineRandAlgs_fail_le _
        (fun i => repeatRandAlg_zeroFalsePositive _ (matchingSampleAlg_support _ _).2 t)
        G i₀).trans hfail_t

/-- **Section 5.4, Constant-Error `O(log₂² n)` Matching Corollary** (`main.tex:660`):
selecting `c = 1 / ln n` yields constant error `≤ e⁻¹ < 1` with `O((log₂ n)²)` (`≤ 722 (log₂ n)²`)
queries, matching `lemma_rand_matching_lower`. -/
theorem lemma_rand_matching_upper_const (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ∃ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
      (q : ℝ) ≤ 722 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ∧
      RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
      RandFindsEdge μ {G | IsMatchingGraph G} (Real.exp (-1)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set c : ℝ := 1 / Real.log (n : ℝ)
  obtain ⟨q, hq_bound, hqb, hzfp, hsolve⟩ := lemma_rand_matching_upper V hn (c := c) le_rfl
  refine ⟨randMatchingAlg V c, q, ?_, hqb, hzfp, ?_⟩
  · have hln_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hL_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have hc_mul : c * 500 * (Real.logb 2 (n : ℝ)) ^ 3 =
        (500 / Real.log 2) * (Real.logb 2 (n : ℝ)) ^ 2 := by
      dsimp only [c]; rw [hln_eq]
      field_simp [hL_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hconst : 500 / Real.log 2 ≤ 722 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; linarith
    calc (q : ℝ) ≤ c * 500 * (Real.logb 2 (n : ℝ)) ^ 3 := hq_bound
      _ = (500 / Real.log 2) * (Real.logb 2 (n : ℝ)) ^ 2 := hc_mul
      _ ≤ 722 * (Real.logb 2 (n : ℝ)) ^ 2 := by gcongr
  · have hnc : (n : ℝ) ^ (-c) = Real.exp (-1) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1; dsimp only [c]; field_simp [hlog_pos.ne']
    rwa [hnc] at hsolve

/-- **Refutation of the literal `c · 500 · log² n` Matching statement** (`main.tex:651-653`):
the literal bound `c · α · (log₂ n)²` (`α = 500`) cannot hold for all `n ≥ 2` and `c > 0`
(even restricting to `c ≥ 1 / ln n`), because at `c = 1 / ln n` it asserts `O(log₂ n)` queries
with constant error `e⁻¹`, contradicting Lemma `\label{lem:Lmatching}` (`Ω(log₂² n)`). -/
theorem counterexample_rand_matching_literal :
    ¬ (∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ, 1 / Real.log (n : ℝ) ≤ c →
      ∃ (μ : RandNonAdaptiveAlg (Fin n) (Option (Sym2 (Fin n)))) (q : ℕ),
        (q : ℝ) ≤ c * 500 * (Real.logb 2 (n : ℝ)) ^ 2 ∧
        RandQueryBound μ q ∧
        RandFindsEdge μ {G | IsMatchingGraph G} ((n : ℝ) ^ (-c))) := by
  intro hall
  have heps : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  obtain ⟨κ, hκ_pos, N, hlb⟩ := lemma_rand_matching_lower heps
  -- Pick `n ≥ max N 4` large enough that `500 / Real.log n < κ`
  let n : ℕ := max (max N 4) (Nat.ceil (Real.exp (500 / κ)) + 1)
  have hn2 : 2 ≤ n := by omega
  have hnN : N ≤ n := le_trans (le_max_left N 4) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hexp_lt : Real.exp (500 / κ) < (n : ℝ) := by
    have h1 : Real.exp (500 / κ) ≤ (Nat.ceil (Real.exp (500 / κ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (500 / κ)) + 1 : ℕ) ≤ n := le_max_right _ _
    have h2R : (Nat.ceil (Real.exp (500 / κ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_gt : 500 / κ < Real.log (n : ℝ) := by
    rw [← Real.log_exp (500 / κ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  set c : ℝ := 1 / Real.log (n : ℝ)
  obtain ⟨μ, q, hq_bound, hqb, hsolve⟩ := hall n hn2 c le_rfl
  have hnc : (n : ℝ) ^ (-c) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; dsimp only [c]; field_simp [hlog_pos.ne']
  rw [hnc] at hsolve
  have hlower := hlb (Fin n) (by simpa using hnN) μ q hqb hsolve
  rw [Fintype.card_fin] at hlower
  have hL_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hc500_lt : c * 500 < κ := by
    dsimp only [c]
    rw [one_div_mul_eq_div, div_lt_iff₀ hlog_pos]
    have := (div_lt_iff₀ hκ_pos).mp hlog_gt
    linarith
  have hstrict : c * 500 * (Real.logb 2 (n : ℝ)) ^ 2 < κ * (Real.logb 2 (n : ℝ)) ^ 2 :=
    mul_lt_mul_of_pos_right hc500_lt (by positivity)
  linarith

/-- **Lemma `\label{lem:Lmatching}`** (`main.tex:629-641`):
Combines the deterministic `⌊n / 2⌋` lower bound (`lemma_det_matching_lower`) and the
randomized `Ω(log₂² n)` constant-probability lower bound (`lemma_rand_matching_lower`). -/
theorem lemma_matching_lower :
    (∀ (V : Type*) [Fintype V] (alg : DetNonAdaptiveAlg V (Option (Sym2 V))),
      DetFindsEdge alg {G | IsMatchingGraph G} → Fintype.card V / 2 ≤ alg.numQueries) ∧
    (∀ {ε : ℝ}, ε < 1 →
      ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
        ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          RandQueryBound μ q → RandFindsEdge μ {G | IsMatchingGraph G} ε →
          c * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ)) :=
  ⟨fun _ _ alg h => lemma_det_matching_lower alg h, fun hε => lemma_rand_matching_lower hε⟩

end MatchingRandomized

section MainTheorem2

/-- **Theorem 2** (`\label{thm:special}`, `main.tex:181-188`):
Non-adaptive IS query complexity of edge finding on special graph families:
1. **Star graphs**: deterministic upper bound `n ⌈log₂ n⌉`, deterministic lower bound `n - 1`,
   and randomized constant-error lower bound `Ω(n / log₂² n)`.
2. **Clique graphs**: deterministic upper bound `O(n)` (`≤ 40 n`), deterministic lower bound
   `⌊n / 2⌋`, and randomized high-probability upper bound `≤ c · 500 · (log₂ n)³` (`c ≥ 1 / ln n`).
3. **Matching graphs**: deterministic upper bound `O(n log₂² n)` (`≤ 8 n (log₂ n)²`),
   deterministic lower bound `⌊n / 2⌋`, randomized high-probability upper bound
   `≤ c · 500 · (log₂ n)³` (`c ≥ 1 / ln n`) with constant-error `O(log₂² n)` at `c = 1 / ln n`,
   and randomized constant-error lower bound `Ω(log₂² n)`. -/
theorem theorem_special :
    -- (1) Stars: det upper `n ⌈log₂ n⌉`, det lower `n - 1`, rand lower `Ω(n / log₂² n)`
    (∀ (V : Type*) [Fintype V], 1 ≤ Fintype.card V →
      ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
        alg.numQueries ≤ Fintype.card V * Nat.ceil (Real.logb 2 (Fintype.card V : ℝ)) ∧
        DetFindsEdge alg {G | IsStarGraph G}) ∧
    (∀ (V : Type*) [Fintype V] (alg : DetNonAdaptiveAlg V (Option (Sym2 V))),
      DetFindsEdge alg {G | IsStarGraph G} → Fintype.card V - 1 ≤ alg.numQueries) ∧
    (∀ {ε : ℝ}, ε < 1 →
      ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
        ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          RandQueryBound μ q → RandFindsEdge μ {G | IsStarGraph G} ε →
          c * (Fintype.card V : ℝ) / (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ)) ∧
    -- (2) Cliques: det upper `≤ 40 n`, det lower `⌊n / 2⌋`, rand upper `≤ c · 500 · (log₂ n)³`
    (∀ (V : Type*) [Fintype V],
      ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
        alg.numQueries ≤ 40 * Fintype.card V ∧ DetFindsEdge alg {G | IsCliqueGraph G}) ∧
    (∀ (V : Type*) [Fintype V] (alg : DetNonAdaptiveAlg V (Option (Sym2 V))),
      DetFindsEdge alg {G | IsCliqueGraph G} → Fintype.card V / 2 ≤ alg.numQueries) ∧
    (∀ (V : Type*) [Fintype V], 2 ≤ Fintype.card V →
      ∀ c : ℝ, 1 / Real.log (Fintype.card V : ℝ) ≤ c →
        ∃ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
          RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
          RandFindsEdge μ {G | IsCliqueGraph G} ((Fintype.card V : ℝ) ^ (-c))) ∧
    -- (3) Matchings: det upper `≤ 8 n (log₂ n)²`, det lower `⌊n / 2⌋`, rand upper & lower
    (∀ (V : Type*) [Fintype V], 2 ≤ Fintype.card V →
      ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
        (alg.numQueries : ℝ) ≤
          8 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ∧
        DetFindsEdge alg {G | IsMatchingGraph G}) ∧
    (∀ (V : Type*) [Fintype V] (alg : DetNonAdaptiveAlg V (Option (Sym2 V))),
      DetFindsEdge alg {G | IsMatchingGraph G} → Fintype.card V / 2 ≤ alg.numQueries) ∧
    (∀ (V : Type*) [Fintype V], 2 ≤ Fintype.card V →
      ∀ c : ℝ, 1 / Real.log (Fintype.card V : ℝ) ≤ c →
        ∃ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          (q : ℝ) ≤ c * 500 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
          RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
          RandFindsEdge μ {G | IsMatchingGraph G} ((Fintype.card V : ℝ) ^ (-c))) ∧
    (∀ (V : Type*) [Fintype V], 2 ≤ Fintype.card V →
      ∃ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
        (q : ℝ) ≤ 722 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ∧
        RandQueryBound μ q ∧ ZeroFalsePositive μ ∧
        RandFindsEdge μ {G | IsMatchingGraph G} (Real.exp (-1))) ∧
    (∀ {ε : ℝ}, ε < 1 →
      ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
        ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
          RandQueryBound μ q → RandFindsEdge μ {G | IsMatchingGraph G} ε →
          c * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ)) :=
  ⟨fun V _ hn => ⟨detOverlappingProductAlg V, lemma_det_star_upper V hn⟩,
   fun V _ alg h => by
     by_cases h0 : Fintype.card V = 0
     · rw [h0]; exact Nat.zero_le _
     · exact lemma_det_star_lower (Nat.pos_of_ne_zero h0) alg h,
   fun hε => lemma_rand_general_lower hε,
   fun V _ => ⟨detCliqueAlg V, lemma_det_clique_upper V⟩,
   fun _ _ alg h => lemma_det_clique_lower alg h,
   fun V _ hn c hc =>
     let ⟨q, hqb, hq, hzfp, hf⟩ := lemma_rand_clique_upper V hn hc
     ⟨randCliqueAlg V c, q, hqb, hq, hzfp, hf⟩,
   fun V _ hn => ⟨detMatchingAlg V, lemma_det_matching_upper V hn⟩,
   fun _ _ alg h => lemma_det_matching_lower alg h,
   fun V _ hn c hc =>
     let ⟨q, hqb, hq, hzfp, hf⟩ := lemma_rand_matching_upper V hn hc
     ⟨randMatchingAlg V c, q, hqb, hq, hzfp, hf⟩,
   fun V _ hn => lemma_rand_matching_upper_const V hn,
   fun hε => lemma_rand_matching_lower hε⟩

end MainTheorem2

end Papers.arxiv_2207_02344
