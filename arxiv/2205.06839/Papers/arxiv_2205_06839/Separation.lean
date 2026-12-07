module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v3), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.SequenceCompletion
public import Papers.arxiv_2205_06839.C0Criteria

/-!
# Sequence-Weighted Dichotomy and the Set-Weighted Separation Example

Establishes Theorem 3.1 (`\label{m0}`: every sequence-weighted (almost) greedy basis is either
unweighted (almost) greedy or admits a `c₀`-equivalent subsequence), constructs Hung Viet Chu's
Banach sequence space `ChuSpace 𝕜` and structured weight `chuStructuredWeight 𝕜`, verifies
dyadic harmonic/square-root estimates without logarithms, proves Theorem 3.4, and
supplies the non-conservativeness and non-partial-greediness witnesses used in Theorem 5.7, all
in Lean with standard axioms.

## Main declarations

- Theorem 3.1:
  `isGreedy_or_hasSubseqEquivalentToC0_of_isSeqGreedy`,
  `isAlmostGreedy_or_hasSubseqEquivalentToC0_of_isSeqAlmostGreedy`.
- Separation carrier & basis: `chuP`, `chuA`, `chuB`, `chuWeight`, `chuWeightFamily`, `ChuSpace`,
  `chuBasis`, `chuBasis_apply`, `chuBasis_coord`, `chuBasis_isNormalized`,
  `chuBasis_isSeminormalized`, `chuBasis_isSuppressionUnconditionalWith_one`,
  `chuBasis_isUnconditional`, `chuBasis_isQuasiGreedy`, `norm_signedIndicator_chuBasis`,
  `norm_indicator_chuBasis`, `chu_norm_c00_eq_sup_bijections`.
- Dyadic estimates & structured weight: `sum_chuB_range_pow_two_le`, `le_sum_chuB_range_pow_two`,
  `pow_two_le_sum_chuA_range_pow_four`, `chuStructuredWeight`,
  `isStructuredWeight_chuStructuredWeight`, `chuBasis_isOmegaGreedy`,
  `chuBasis_isOmegaPartiallyGreedy`.
- Negative properties & Theorem 3.4: `not_chuBasis_isDemocratic`,
  `not_chuBasis_isAlmostGreedy`, `not_chuBasis_isConservative`, `not_chuBasis_isPartiallyGreedy`,
  `not_chuBasis_hasSubseqEquivalentToC0`, `not_isSeqAlmostGreedy_chuBasis`,
  `exists_isOmegaGreedy_structured_not_isSeqAlmostGreedy`, `chuBasis_joint_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{m0}`, lines 350–376):
  `isGreedy_or_hasSubseqEquivalentToC0_of_isSeqGreedy`,
  `isAlmostGreedy_or_hasSubseqEquivalentToC0_of_isSeqAlmostGreedy`.
- Section 3 (`\label{sw}`, lines 378–419): `ChuSpace`, `chuBasis`,
  `chuStructuredWeight`, `isStructuredWeight_chuStructuredWeight`, `chuBasis_isOmegaGreedy`,
  `not_chuBasis_isDemocratic`, `not_chuBasis_isAlmostGreedy`,
  `not_chuBasis_hasSubseqEquivalentToC0`,
  `exists_isOmegaGreedy_structured_not_isSeqAlmostGreedy`.
- Section 5 (`\label{m21}`, lines 635–643, separation counterexample ingredients):
  `chuBasis_isOmegaPartiallyGreedy`, `not_chuBasis_isConservative`,
  `not_chuBasis_isPartiallyGreedy`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Section 1: Theorem 3.1: Sequence-weighted dichotomy -/

section Theorem31

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma hasOmegaPropertyA_to_isOmegaConservative (b : SchauderBasis 𝕜 X)
    {ω : Set ℕ → ℝ≥0∞} (hA : HasOmegaPropertyA b ω) :
    IsOmegaConservative b ω := by
  obtain ⟨C, hC⟩ := (hasOmegaPropertyA_iff b ω).mp hA
  have hC' := (hasOmegaPropertyAWith_iff b ω C).mp hC
  refine (isOmegaConservative_iff b ω).mpr
    ⟨C, (isOmegaConservativeWith_iff b ω C).mpr ⟨hC'.1, fun A B hlt hw ↦ ?_⟩⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun n hnA hnB ↦
    Nat.lt_irrefl n ((GreedyBasis.finsetLt_iff A B).mp hlt n hnA n hnB)
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  have hdisj0 : AreDisjointWithSupp b A B (0 : X) :=
    (areDisjointWithSupp_iff b A B 0).mpr
      ⟨hdisj, by rw [hsupp0]; exact Set.disjoint_empty _,
        by rw [hsupp0]; exact Set.disjoint_empty _⟩
  simpa only [zero_add, signedIndicatorVec_const_one] using
    hC'.2 0 A B (fun _ ↦ 1) (fun _ ↦ 1) (by simp) hw hdisj0
      isSignSeq_const_one isSignSeq_const_one

private lemma isQuasiGreedy_of_isUnconditional (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hu : IsUnconditional b) : IsQuasiGreedy b := by
  obtain ⟨K_s, hKs⟩ := (isUnconditional_iff b).mp hu
  have hKs' := (isSuppressionUnconditionalWith_iff_finset b K_s).mp hKs
  refine (isQuasiGreedy_iff b).mpr
    ⟨1 + K_s, (isSuppressionQuasiGreedyWith_iff b (1 + K_s)).mpr
      ⟨by linarith [hKs'.1], fun x m A _ ↦ ?_⟩⟩
  calc ‖x - finsetProj b A x‖ ≤ ‖x‖ + ‖finsetProj b A x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + K_s * ‖x‖ := add_le_add le_rfl (hKs'.2 A x)
    _ = (1 + K_s) * ‖x‖ := by ring

private lemma hasPropertyA_or_hasSubseqEquivalentToC0_of_hasSeqPropertyA
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (hq : IsQuasiGreedy b) {s : ℕ → ℝ} (hs : IsSeqWeight s)
    (hsp : HasSeqPropertyA b s) :
    HasPropertyA b ∨ HasSubseqEquivalentToC0 b := by
  have hs' := (isSeqWeight_iff s).mp hs
  by_cases hbdd : BddAbove (Set.range s)
  · obtain ⟨d, hd⟩ := hbdd
    have hhi : ∀ n : ℕ, s n ≤ d := fun n ↦ hd (Set.mem_range_self n)
    by_cases hinf_pos : 0 < ⨅ n : ℕ, s n
    · obtain ⟨c, hc, hlo⟩ := (zero_lt_iInf_iff_exists_pos_le hs).mp hinf_pos
      have hdd := isOmegaDisjointDemocratic_cardSetWeight_of_hasSeqPropertyA b hb hs hc hlo hhi hsp
      have h42 : (IsQuasiGreedy b ∧ IsOmegaDisjointDemocratic b cardSetWeight) ↔
          (IsQuasiGreedy b ∧ HasOmegaPropertyA b cardSetWeight) :=
        (isOmegaAlmostGreedy_tfae b hb isSetWeight_cardSetWeight).out 4 2
      have hA_card := (h42.mp ⟨hq, hdd⟩).2
      exact Or.inl ((hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA b).mp hA_card)
    · have hinf0 : ⨅ n : ℕ, s n = 0 :=
        le_antisymm (le_of_not_gt hinf_pos) (Real.iInf_nonneg fun n ↦ (hs' n).le)
      exact Or.inr (hasSubseqEquivalentToC0_of_hasSeqPropertyA_iInf_zero b hb hq hs hinf0 hsp)
  · obtain ⟨C, hC⟩ := (hasSeqPropertyA_iff b s).mp hsp
    have hA_s : HasOmegaPropertyA b (ofSeqWeight s) :=
      (hasOmegaPropertyA_iff b (ofSeqWeight s)).mpr
        ⟨C, (hasSeqPropertyAWith_iff_hasOmegaPropertyAWith_ofSeqWeight b hs C).mp hC⟩
    have hcons : IsOmegaConservative b (ofSeqWeight s) :=
      hasOmegaPropertyA_to_isOmegaConservative b hA_s
    have hc0 : IsEquivalentToC0 b :=
      isEquivalentToC0_of_isOmegaConservative_not_bddAbove b hb hq hs hbdd hcons
    exact Or.inl ((hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA b).mp
      (hc0.hasOmegaPropertyA isSetWeight_cardSetWeight))

/-- **Theorem 3.1 (greedy case)** (`\label{m0}`, lines 350–376): if a semi-normalized Schauder
basis of a Banach space is `ς`-greedy for some sequential weight `ς`, then either it is greedy or
it admits a subsequence equivalent to the canonical basis of `c₀`. -/
theorem isGreedy_or_hasSubseqEquivalentToC0_of_isSeqGreedy
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) (hsg : IsSeqGreedy b s) :
    IsGreedy b ∨ HasSubseqEquivalentToC0 b := by
  obtain ⟨C, hC⟩ := (isSeqGreedy_iff b s).mp hsg
  have hωg : IsOmegaGreedy b (ofSeqWeight s) :=
    (isOmegaGreedy_iff b (ofSeqWeight s)).mpr
      ⟨C, (isSeqGreedyWith_iff_isOmegaGreedyWith_ofSeqWeight b hs C).mp hC⟩
  have h12 : IsOmegaGreedy b (ofSeqWeight s) ↔
      (IsUnconditional b ∧ HasOmegaPropertyA b (ofSeqWeight s)) :=
    (isOmegaGreedy_tfae b hb (isSetWeight_ofSeqWeight hs)).out 1 2
  obtain ⟨hu, hAω⟩ := h12.mp hωg
  obtain ⟨C_b, hCb⟩ := (hasOmegaPropertyA_iff b (ofSeqWeight s)).mp hAω
  have hsp : HasSeqPropertyA b s :=
    (hasSeqPropertyA_iff b s).mpr
      ⟨C_b, (hasSeqPropertyAWith_iff_hasOmegaPropertyAWith_ofSeqWeight b hs C_b).mpr hCb⟩
  rcases hasPropertyA_or_hasSubseqEquivalentToC0_of_hasSeqPropertyA
      b hb (isQuasiGreedy_of_isUnconditional b hu) hs hsp with hA | hsub
  · exact Or.inl ((isGreedy_iff_isUnconditional_and_hasPropertyA b hb).mpr ⟨hu, hA⟩)
  · exact Or.inr hsub

/-- **Theorem 3.1 (almost greedy case)** (`\label{m0}`, lines 350–376): if a semi-normalized
Schauder basis of a Banach space is `ς`-almost greedy for some sequential weight `ς`, then either
it is almost greedy or it admits a subsequence equivalent to the canonical basis of `c₀`. -/
theorem isAlmostGreedy_or_hasSubseqEquivalentToC0_of_isSeqAlmostGreedy
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) (hsag : IsSeqAlmostGreedy b s) :
    IsAlmostGreedy b ∨ HasSubseqEquivalentToC0 b := by
  obtain ⟨C, hC⟩ := (isSeqAlmostGreedy_iff b s).mp hsag
  have hωag : IsOmegaAlmostGreedy b (ofSeqWeight s) :=
    (isOmegaAlmostGreedy_iff b (ofSeqWeight s)).mpr
      ⟨C, (isSeqAlmostGreedyWith_iff_isOmegaAlmostGreedyWith_ofSeqWeight b hs C).mp hC⟩
  have h12 : IsOmegaAlmostGreedy b (ofSeqWeight s) ↔
      (IsQuasiGreedy b ∧ HasOmegaPropertyA b (ofSeqWeight s)) :=
    (isOmegaAlmostGreedy_tfae b hb (isSetWeight_ofSeqWeight hs)).out 1 2
  obtain ⟨hq, hAω⟩ := h12.mp hωag
  obtain ⟨C_b, hCb⟩ := (hasOmegaPropertyA_iff b (ofSeqWeight s)).mp hAω
  have hsp : HasSeqPropertyA b s :=
    (hasSeqPropertyA_iff b s).mpr
      ⟨C_b, (hasSeqPropertyAWith_iff_hasOmegaPropertyAWith_ofSeqWeight b hs C_b).mpr hCb⟩
  rcases hasPropertyA_or_hasSubseqEquivalentToC0_of_hasSeqPropertyA b hb hq hs hsp with hA | hsub
  · exact Or.inl ((isAlmostGreedy_iff_isQuasiGreedy_and_hasPropertyA b hb).mpr ⟨hq, hA⟩)
  · exact Or.inr hsub

end Theorem31

/-! ### Section 2: Chu's separation space `ChuSpace 𝕜`, basis `chuBasis 𝕜`,
    and `chuStructuredWeight` -/

section ChuConstruction

/-- The positive-power-of-two index set `P = {2 ^ (k + 1) | k : ℕ}`. -/
def chuP : Set ℕ := {n : ℕ | ∃ k : ℕ, n = 2 ^ (k + 1)}

theorem chuP_def : chuP = {n : ℕ | ∃ k : ℕ, n = 2 ^ (k + 1)} := (rfl)

theorem mem_chuP_iff (n : ℕ) : n ∈ chuP ↔ ∃ k : ℕ, n = 2 ^ (k + 1) := Iff.rfl

private lemma lt_two_pow_succ (k : ℕ) : k < 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]; omega

/-- Decidable membership in `chuP` via bounded search below `n`. -/
scoped instance instDecidableMemChuP : DecidablePred (· ∈ chuP) := fun n ↦
  decidable_of_iff (∃ k ∈ Finset.range n, n = 2 ^ (k + 1)) (by
    simp only [mem_chuP_iff, Finset.mem_range]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ lt_two_pow_succ k, hk⟩⟩)

theorem two_pow_succ_mem_chuP (k : ℕ) : 2 ^ (k + 1) ∈ chuP := ⟨k, rfl⟩

theorem three_pow_succ_notMem_chuP (k : ℕ) : 3 ^ (k + 1) ∉ chuP := by
  rintro ⟨m, hm⟩
  have hmod2 : (3 ^ (k + 1)) % 2 = 1 := by
    clear hm
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hpow2 : (2 ^ (m + 1)) % 2 = 0 := by
    rw [pow_succ']; omega
  omega

theorem two_mul_add_one_notMem_chuP (k : ℕ) : 2 * k + 1 ∉ chuP := by
  rintro ⟨m, hm⟩
  have hpow2 : (2 ^ (m + 1)) % 2 = 0 := by
    rw [pow_succ']; omega
  omega

theorem infinite_chuP : Infinite (↥chuP) := by
  refine Infinite.of_injective (fun k : ℕ ↦ (⟨2 ^ (k + 1), two_pow_succ_mem_chuP k⟩ : ↥chuP))
    fun a b h ↦ ?_
  have heq : 2 ^ (a + 1) = 2 ^ (b + 1) := congrArg Subtype.val h
  have hinj : StrictMono (fun n : ℕ ↦ 2 ^ (n + 1)) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have hpos : 0 < 2 ^ (n + 1) := pow_pos (by decide) _
      rw [pow_succ]; omega
  exact hinj.injective heq

theorem infinite_compl_chuP : Infinite (↥(chuPᶜ)) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ (⟨2 * k + 1, two_mul_add_one_notMem_chuP k⟩ : ↥(chuPᶜ)))
    fun a b h ↦ ?_
  have heq : 2 * a + 1 = 2 * b + 1 := congrArg Subtype.val h
  omega

/-- First sequence weight `a_m = (m + 1)^{-1/2}` (`0`-indexed). -/
def chuA (m : ℕ) : ℝ := (Real.sqrt (m + 1 : ℝ))⁻¹

theorem chuA_def (m : ℕ) : chuA m = (Real.sqrt (m + 1 : ℝ))⁻¹ := (rfl)

@[simp, grind =]
theorem chuA_zero : chuA 0 = 1 := by simp [chuA_def]

theorem chuA_pos (m : ℕ) : 0 < chuA m := by
  rw [chuA_def]; positivity

theorem chuA_le_one (m : ℕ) : chuA m ≤ 1 := by
  rw [chuA_def, inv_le_one_iff₀]
  right
  refine Real.one_le_sqrt.mpr ?_
  linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]

theorem chuA_antitone : Antitone chuA := by
  intro m n hmn
  rw [chuA_def, chuA_def]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  exact_mod_cast Nat.add_le_add_right hmn 1

/-- Second sequence weight `b_m = (m + 1)^{-1}` (`0`-indexed). -/
def chuB (m : ℕ) : ℝ := ((m + 1 : ℝ))⁻¹

theorem chuB_def (m : ℕ) : chuB m = ((m + 1 : ℝ))⁻¹ := (rfl)

@[simp, grind =]
theorem chuB_zero : chuB 0 = 1 := by simp [chuB_def]

theorem chuB_pos (m : ℕ) : 0 < chuB m := by
  rw [chuB_def]; positivity

theorem chuB_le_one (m : ℕ) : chuB m ≤ 1 := by
  rw [chuB_def, inv_le_one_iff₀]
  right
  linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]

theorem chuB_antitone : Antitone chuB := by
  intro m n hmn
  rw [chuB_def, chuB_def]
  refine inv_anti₀ (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hmn 1

theorem chuB_le_chuA (m : ℕ) : chuB m ≤ chuA m := by
  rw [chuB_def, chuA_def]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
  have h1 : 1 ≤ (m + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hsq : Real.sqrt (m + 1 : ℝ) ≤ m + 1 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1),
      Real.one_le_sqrt.mpr h1]
  exact hsq

/-- Finitely supported weight sequence generated by finite sets `F₁ ⊆ chuP`, `F₂ ⊆ chuPᶜ` and
injective indexings `σ₁, σ₂`. -/
def chuWeight (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ) : ℕ → ℝ :=
  fun i ↦ if i ∈ F₁ then chuA (σ₁ i) else if i ∈ F₂ then chuB (σ₂ i) else 0

theorem chuWeight_def (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ) :
    chuWeight F₁ F₂ σ₁ σ₂ =
      fun i ↦ if i ∈ F₁ then chuA (σ₁ i) else if i ∈ F₂ then chuB (σ₂ i) else 0 := (rfl)

@[simp, grind =]
theorem chuWeight_apply (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ) (i : ℕ) :
    chuWeight F₁ F₂ σ₁ σ₂ i =
      if i ∈ F₁ then chuA (σ₁ i) else if i ∈ F₂ then chuB (σ₂ i) else 0 := (rfl)

/-- Admissible weight family generating the Chu separation norm. -/
def chuWeightFamily : GreedyBasis.WeightFamily where
  carrier := {w : ℕ → ℝ | ∃ (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ),
    (↑F₁ : Set ℕ) ⊆ chuP ∧ (↑F₂ : Set ℕ) ⊆ chuPᶜ ∧
    Set.InjOn σ₁ (↑F₁ : Set ℕ) ∧ Set.InjOn σ₂ (↑F₂ : Set ℕ) ∧
    w = chuWeight F₁ F₂ σ₁ σ₂}
  nonneg := by
    rintro _ ⟨F₁, F₂, σ₁, σ₂, _, _, _, _, rfl⟩ n
    rw [chuWeight_apply]
    split_ifs
    · exact (chuA_pos _).le
    · exact (chuB_pos _).le
    · exact le_rfl
  finite_support := by
    rintro _ ⟨F₁, F₂, σ₁, σ₂, _, _, _, _, rfl⟩
    refine (F₁ ∪ F₂).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_union]
    by_contra hnot
    push Not at hnot
    exact hn (by simp [chuWeight_apply, hnot.1, hnot.2])
  exists_lower_bound := ⟨1, one_pos, fun k ↦ by
    by_cases hk : k ∈ chuP
    · refine ⟨chuWeight {k} ∅ (fun _ ↦ 0) (fun _ ↦ 0),
        ⟨{k}, ∅, fun _ ↦ 0, fun _ ↦ 0, by simpa, by simp,
          by simp [Set.injOn_singleton], by simp, rfl⟩, ?_⟩
      simp [chuWeight_apply]
    · refine ⟨chuWeight ∅ {k} (fun _ ↦ 0) (fun _ ↦ 0),
        ⟨∅, {k}, fun _ ↦ 0, fun _ ↦ 0, by simp, by simpa,
          by simp, by simp [Set.injOn_singleton], rfl⟩, ?_⟩
      simp [chuWeight_apply]⟩
  bddAbove_pointwise := ⟨1, one_pos, by
    rintro _ ⟨F₁, F₂, σ₁, σ₂, _, _, _, _, rfl⟩ k
    rw [chuWeight_apply]
    split_ifs
    · exact chuA_le_one _
    · exact chuB_le_one _
    · exact zero_le_one⟩

@[simp, grind =]
theorem mem_chuWeightFamily_iff {w : ℕ → ℝ} :
    w ∈ chuWeightFamily ↔
      ∃ (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ),
        (↑F₁ : Set ℕ) ⊆ chuP ∧ (↑F₂ : Set ℕ) ⊆ chuPᶜ ∧
        Set.InjOn σ₁ (↑F₁ : Set ℕ) ∧ Set.InjOn σ₂ (↑F₂ : Set ℕ) ∧
        w = chuWeight F₁ F₂ σ₁ σ₂ := Iff.rfl

/-- Chu's Banach sequence space over `𝕜 ∈ {ℝ, ℂ}`. -/
abbrev ChuSpace (𝕜 : Type*) [RCLike 𝕜] := GreedyBasis.NullSolidSeq 𝕜 chuWeightFamily

/-- The canonical unit coordinate Schauder basis of `ChuSpace 𝕜`. -/
def chuBasis (𝕜 : Type*) [RCLike 𝕜] : SchauderBasis 𝕜 (ChuSpace 𝕜) where
  basis n := GreedyBasis.NullSolidSeq.single chuWeightFamily n 1
  coord n := GreedyBasis.NullSolidSeq.evalCLM 𝕜 chuWeightFamily n
  ortho i j := by
    by_cases hij : i = j <;>
      simp [GreedyBasis.NullSolidSeq.evalCLM_apply,
        GreedyBasis.NullSolidSeq.single_apply, hij]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter, Filter.tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp x.tendsto_tail' ε hε
    have hm_norm : GreedyBasis.supWeightNorm chuWeightFamily
        (GreedyBasis.tailSeq m x.toFun) < ε := by
      have hm' := hm m le_rfl
      rwa [Real.dist_0_eq_abs,
        abs_of_nonneg (GreedyBasis.supWeightNorm_nonneg chuWeightFamily.valid _)] at hm'
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.eventually_le_atBot 0) (Filter.eventually_ge_atTop m)) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst ha0
    rw [Set.mem_ofPred_eq]
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm, GreedyBasis.NullSolidSeq.norm_def]
    have htail_bdd : GreedyBasis.IsBoundedWeightSeq chuWeightFamily
        (GreedyBasis.tailSeq m x.toFun) :=
      (GreedyBasis.supWeightNorm_mono chuWeightFamily.valid x.bounded' fun i ↦ by
        rw [GreedyBasis.tailSeq_apply]
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl).1
    have hmono := GreedyBasis.supWeightNorm_mono chuWeightFamily.valid htail_bdd
      (x := ⇑((∑ i ∈ Finset.Icc 0 b,
        GreedyBasis.NullSolidSeq.evalCLM 𝕜 chuWeightFamily i x •
          GreedyBasis.NullSolidSeq.single chuWeightFamily i (1 : 𝕜)) - x))
      fun i ↦ ?_
    · exact hmono.2.trans_lt hm_norm
    · rw [GreedyBasis.NullSolidSeq.sub_apply]
      have hsum_eq : (∑ j ∈ Finset.Icc 0 b,
          GreedyBasis.NullSolidSeq.evalCLM 𝕜 chuWeightFamily j x •
            GreedyBasis.NullSolidSeq.single chuWeightFamily j (1 : 𝕜)) i =
          if i ∈ Finset.Icc 0 b then x i else 0 := by
        have h := GreedyBasis.NullSolidSeq.markushevichBasis_proj_apply
          𝕜 chuWeightFamily (Finset.Icc 0 b) x i
        rw [GreedyBasis.MarkushevichBasis.proj_def] at h
        simp only [GreedyBasis.NullSolidSeq.markushevichBasis_coord,
          GreedyBasis.NullSolidSeq.markushevichBasis_apply] at h
        exact h
      rw [hsum_eq, GreedyBasis.tailSeq_apply]
      have hmb : m ≤ b := hb
      by_cases hib : i ≤ b
      · have him : i ∈ Finset.Icc 0 b := Finset.mem_Icc.mpr ⟨Nat.zero_le i, hib⟩
        rw [ite_eq_left him, sub_self, norm_zero]
        exact norm_nonneg _
      · have him : i ∉ Finset.Icc 0 b := fun h ↦ hib (Finset.mem_Icc.mp h).2
        have hlt : ¬ i < m := by omega
        rw [ite_eq_right him, ite_eq_right hlt, zero_sub, norm_neg]
        exact le_rfl

@[simp, grind =]
theorem chuBasis_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    chuBasis 𝕜 n = GreedyBasis.NullSolidSeq.single chuWeightFamily n 1 := (rfl)

@[simp, grind =]
theorem chuBasis_coord (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (chuBasis 𝕜).coord n = GreedyBasis.NullSolidSeq.evalCLM 𝕜 chuWeightFamily n := (rfl)

private lemma chuBasis_finsetProj_apply (𝕜 : Type*) [RCLike 𝕜] (A : Finset ℕ) (x : ChuSpace 𝕜)
    (i : ℕ) : (finsetProj (chuBasis 𝕜) A x) i = if i ∈ A then x i else 0 := by
  rw [finsetProj_apply]
  have h := GreedyBasis.NullSolidSeq.markushevichBasis_proj_apply 𝕜 chuWeightFamily A x i
  rw [GreedyBasis.MarkushevichBasis.proj_def] at h
  simp only [GreedyBasis.NullSolidSeq.markushevichBasis_coord,
    GreedyBasis.NullSolidSeq.markushevichBasis_apply] at h
  exact h

private lemma chuBasis_signedIndicatorVec_apply (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → 𝕜)
    (A : Finset ℕ) (i : ℕ) :
    (signedIndicatorVec (chuBasis 𝕜) ε A) i = if i ∈ A then ε i else 0 := by
  rw [signedIndicatorVec_def]
  have h := GreedyBasis.NullSolidSeq.markushevichBasis_indicatorSum_apply
    𝕜 chuWeightFamily ε A i
  rw [GreedyBasis.MarkushevichBasis.indicatorSum_def] at h
  simp only [GreedyBasis.NullSolidSeq.markushevichBasis_apply] at h
  exact h

/-- The canonical basis of `ChuSpace 𝕜` is normalized. -/
theorem chuBasis_isNormalized (𝕜 : Type*) [RCLike 𝕜] : (chuBasis 𝕜).IsNormalized := by
  refine GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ ?_
  rw [chuBasis_apply, GreedyBasis.NullSolidSeq.norm_single_one_eq]
  have hb := GreedyBasis.supWeightNorm_single_one_bounds (𝕜 := 𝕜) chuWeightFamily.valid
    (c₁ := 1) (c₂ := 1) (fun k ↦ by
      by_cases hk : k ∈ chuP
      · refine ⟨chuWeight {k} ∅ (fun _ ↦ 0) (fun _ ↦ 0),
          ⟨{k}, ∅, fun _ ↦ 0, fun _ ↦ 0, by simpa, by simp,
            by simp [Set.injOn_singleton], by simp, rfl⟩, by simp⟩
      · refine ⟨chuWeight ∅ {k} (fun _ ↦ 0) (fun _ ↦ 0),
          ⟨∅, {k}, fun _ ↦ 0, fun _ ↦ 0, by simp, by simpa,
            by simp, by simp [Set.injOn_singleton], rfl⟩, by simp⟩)
    (by
      rintro _ ⟨F₁, F₂, σ₁, σ₂, _, _, _, _, rfl⟩ k
      rw [chuWeight_apply]
      split_ifs
      · exact chuA_le_one _
      · exact chuB_le_one _
      · exact zero_le_one) n
  rw [GreedyBasis.supWeightNorm_single chuWeightFamily.valid n 1, norm_one, one_mul] at hb
  exact le_antisymm hb.2 hb.1

/-- The canonical basis of `ChuSpace 𝕜` is semi-normalized. -/
theorem chuBasis_isSeminormalized (𝕜 : Type*) [RCLike 𝕜] : (chuBasis 𝕜).IsSeminormalized :=
  (chuBasis_isNormalized 𝕜).isSeminormalized

/-- The canonical basis of `ChuSpace 𝕜` is `1`-suppression unconditional. -/
theorem chuBasis_isSuppressionUnconditionalWith_one (𝕜 : Type*) [RCLike 𝕜] :
    IsSuppressionUnconditionalWith (chuBasis 𝕜) 1 := by
  refine (isSuppressionUnconditionalWith_iff_finset (chuBasis 𝕜) 1).mpr ⟨le_rfl, fun F x ↦ ?_⟩
  rw [one_mul]
  refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
  rw [chuBasis_finsetProj_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- The canonical basis of `ChuSpace 𝕜` is unconditional. -/
theorem chuBasis_isUnconditional (𝕜 : Type*) [RCLike 𝕜] : IsUnconditional (chuBasis 𝕜) :=
  (isUnconditional_iff (chuBasis 𝕜)).mpr ⟨1, chuBasis_isSuppressionUnconditionalWith_one 𝕜⟩

/-- The canonical basis of `ChuSpace 𝕜` is quasi-greedy. -/
theorem chuBasis_isQuasiGreedy (𝕜 : Type*) [RCLike 𝕜] : IsQuasiGreedy (chuBasis 𝕜) :=
  isQuasiGreedy_of_isUnconditional (chuBasis 𝕜) (chuBasis_isUnconditional 𝕜)

private lemma sum_antitone_le_sum_range {f : ℕ → ℝ} (hf : Antitone f) (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (T : Finset ℕ) {k : ℕ} (hk : T.card ≤ k) :
    ∑ m ∈ T, f m ≤ ∑ m ∈ Finset.range k, f m := by
  let r : ℕ := T.card
  let e : Fin r ↪o ℕ := T.orderEmbOfFin rfl
  have hle_e : ∀ j : Fin r, j.1 ≤ e j := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj' : j < r := Nat.lt_of_succ_lt hj
      have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      exact Nat.succ_le_of_lt ((ih hj').trans_lt hlt)
  have hsum_T : ∑ m ∈ T, f m = ∑ j : Fin r, f (e j) := by
    rw [← Finset.sum_image (f := f) (g := e) (s := Finset.univ)
      (fun a _ b _ hab ↦ e.injective hab)]
    congr 1
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hm ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem T rfl j⟩
    obtain ⟨j, rfl⟩ := (Finset.mem_coe.mp hm |> fun h ↦ by
      have hmem : m ∈ Set.range e := by
        have hEq : Set.range e = (T : Set ℕ) := Finset.range_orderEmbOfFin T rfl
        rw [hEq]; exact h
      exact hmem)
    exact ⟨j, rfl⟩
  have hsum_r : ∑ j : Fin r, f (e j) ≤ ∑ m ∈ Finset.range r, f m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun j _ ↦ hf (hle_e j)
  have hsum_k : ∑ m ∈ Finset.range r, f m ≤ ∑ m ∈ Finset.range k, f m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun m _ _ ↦ hf0 m
  exact (hsum_T.trans_le hsum_r).trans hsum_k

private lemma rank_injOn_range (S : Finset ℕ) :
    Set.InjOn (fun i : ℕ ↦ (S.filter (· < i)).card) (↑S : Set ℕ) ∧
      S.image (fun i : ℕ ↦ (S.filter (· < i)).card) = Finset.range S.card := by
  let σ : ℕ → ℕ := fun i ↦ (S.filter (· < i)).card
  have hstrict : ∀ a ∈ S, ∀ b ∈ S, a < b → σ a < σ b := by
    intro a ha b hb hab
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hnot ↦ ?_⟩
    · obtain ⟨hxS, hxa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hxa.trans hab⟩
    · have ha_mem : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      have := (Finset.mem_filter.mp (hnot ha_mem)).2
      exact Nat.lt_irrefl a this
  have hinj : Set.InjOn σ (↑S : Set ℕ) := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact False.elim ((hstrict a ha b hb hab).ne heq)
    · rfl
    · exact False.elim ((hstrict b hb a ha hba).ne heq.symm)
  have himg : S.image σ = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]
      have hsub : S.filter (· < i) ⊆ S.erase i := fun x hx ↦ by
        obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨hxi.ne, hxS⟩
      have hcard_lt : (S.erase i).card < S.card := Finset.card_erase_lt_of_mem hi
      exact (Finset.card_le_card hsub).trans_lt hcard_lt
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact ⟨hinj, himg⟩

private lemma weightPair_chuWeight_eq {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (F₁ F₂ : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ)
    (hF₁ : (↑F₁ : Set ℕ) ⊆ chuP) (hF₂ : (↑F₂ : Set ℕ) ⊆ chuPᶜ)
    (x : ℕ → 𝕜) :
    GreedyBasis.weightPair (chuWeight F₁ F₂ σ₁ σ₂) x =
      (∑ i ∈ F₁, chuA (σ₁ i) * ‖x i‖) + (∑ i ∈ F₂, chuB (σ₂ i) * ‖x i‖) := by
  rw [GreedyBasis.weightPair_eq_sum_of_support_subset _ _ (F₁ ∪ F₂)
    (Or.inl fun n hn ↦ by
      rw [Finset.mem_union, not_or] at hn
      simp [chuWeight_apply, hn.1, hn.2])]
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦
    hF₂ (Finset.mem_coe.mpr hn₂) (hF₁ (Finset.mem_coe.mpr hn₁))
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [chuWeight_apply, hi]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ∉ F₁ := Finset.disjoint_right.mp hdisj hi
    simp [chuWeight_apply, hi1, hi]

private lemma chu_part_sum_le {f : ℕ → ℝ} (hf : Antitone f) (hf0 : ∀ m : ℕ, 0 ≤ f m)
    (q : ℕ → Prop) [DecidablePred q] {F A : Finset ℕ} {σ : ℕ → ℕ}
    (hF : ∀ i ∈ F, q i) (hσ : Set.InjOn σ (↑F : Set ℕ))
    {y : ℕ → ℝ} (hy : ∀ i : ℕ, y i = if i ∈ A then 1 else 0) :
    ∑ i ∈ F, f (σ i) * y i ≤ ∑ m ∈ Finset.range (A.filter q).card, f m := by
  have heq : ∑ i ∈ F, f (σ i) * y i = ∑ i ∈ F ∩ A, f (σ i) := by
    calc ∑ i ∈ F, f (σ i) * y i
        = ∑ i ∈ F, if i ∈ A then f (σ i) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hy i]; split_ifs <;> ring
      _ = ∑ i ∈ F ∩ A, f (σ i) := by
          rw [← Finset.sum_filter,
            show F.filter (· ∈ A) = F ∩ A by ext i; simp [Finset.mem_inter]]
  rw [heq]
  have hsub : F ∩ A ⊆ A.filter q := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi).2, hF i (Finset.mem_inter.mp hi).1⟩
  have hinj : Set.InjOn σ (↑(F ∩ A) : Set ℕ) :=
    hσ.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  rw [← Finset.sum_image (f := f) (g := σ) (s := F ∩ A) hinj]
  refine sum_antitone_le_sum_range hf hf0 ((F ∩ A).image σ) ?_
  rw [Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Exact norm formula for signed indicator vectors of `chuBasis 𝕜`. -/
theorem norm_signedIndicator_chuBasis (𝕜 : Type*) [RCLike 𝕜] (A : Finset ℕ) {ε : ℕ → 𝕜}
    (hε : IsSignSeq ε) :
    ‖signedIndicatorVec (chuBasis 𝕜) ε A‖ =
      (∑ m ∈ Finset.range (A.filter (· ∈ chuP)).card, chuA m) +
        (∑ m ∈ Finset.range (A.filter (· ∉ chuP)).card, chuB m) := by
  let A₁ : Finset ℕ := A.filter (· ∈ chuP)
  let A₂ : Finset ℕ := A.filter (· ∉ chuP)
  let x : ChuSpace 𝕜 := signedIndicatorVec (chuBasis 𝕜) ε A
  have hx_norm : ∀ i : ℕ, ‖x i‖ = if i ∈ A then 1 else 0 := fun i ↦ by
    dsimp only [x]
    rw [chuBasis_signedIndicatorVec_apply]
    split_ifs
    · exact (isSignSeq_iff ε).mp hε i
    · exact norm_zero
  refine le_antisymm ((GreedyBasis.NullSolidSeq.norm_le_iff x).mpr ?_) ?_
  · rintro _ ⟨F₁, F₂, σ₁, σ₂, hF₁, hF₂, hσ₁, hσ₂, rfl⟩
    rw [weightPair_chuWeight_eq F₁ F₂ σ₁ σ₂ hF₁ hF₂]
    exact add_le_add
      (chu_part_sum_le chuA_antitone (fun m ↦ (chuA_pos m).le) (· ∈ chuP)
        (fun i hi ↦ hF₁ (Finset.mem_coe.mpr hi)) hσ₁ hx_norm)
      (chu_part_sum_le chuB_antitone (fun m ↦ (chuB_pos m).le) (· ∉ chuP)
        (fun i hi ↦ hF₂ (Finset.mem_coe.mpr hi)) hσ₂ hx_norm)
  · let σ₁ : ℕ → ℕ := fun i ↦ (A₁.filter (· < i)).card
    let σ₂ : ℕ → ℕ := fun i ↦ (A₂.filter (· < i)).card
    obtain ⟨hσ₁_inj, hσ₁_img⟩ := rank_injOn_range A₁
    obtain ⟨hσ₂_inj, hσ₂_img⟩ := rank_injOn_range A₂
    have hA₁_sub : (↑A₁ : Set ℕ) ⊆ chuP := fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hA₂_sub : (↑A₂ : Set ℕ) ⊆ chuPᶜ := fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hw_mem : chuWeight A₁ A₂ σ₁ σ₂ ∈ chuWeightFamily :=
      ⟨A₁, A₂, σ₁, σ₂, hA₁_sub, hA₂_sub, hσ₁_inj, hσ₂_inj, rfl⟩
    have hle := GreedyBasis.NullSolidSeq.le_norm_of_mem x hw_mem
    rw [weightPair_chuWeight_eq A₁ A₂ σ₁ σ₂ hA₁_sub hA₂_sub] at hle
    have h1 : ∑ i ∈ A₁, chuA (σ₁ i) * ‖x i‖ = ∑ m ∈ Finset.range A₁.card, chuA m := by
      have hterm : ∑ i ∈ A₁, chuA (σ₁ i) * ‖x i‖ = ∑ i ∈ A₁, chuA (σ₁ i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx_norm i, ite_eq_left (Finset.mem_filter.mp hi).1, mul_one]
      rw [hterm, ← hσ₁_img, Finset.sum_image hσ₁_inj]
    have h2 : ∑ i ∈ A₂, chuB (σ₂ i) * ‖x i‖ = ∑ m ∈ Finset.range A₂.card, chuB m := by
      have hterm : ∑ i ∈ A₂, chuB (σ₂ i) * ‖x i‖ = ∑ i ∈ A₂, chuB (σ₂ i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx_norm i, ite_eq_left (Finset.mem_filter.mp hi).1, mul_one]
      rw [hterm, ← hσ₂_img, Finset.sum_image hσ₂_inj]
    rwa [h1, h2] at hle

/-- Exact norm formula for unsigned indicator vectors of `chuBasis 𝕜`. -/
theorem norm_indicator_chuBasis (𝕜 : Type*) [RCLike 𝕜] (A : Finset ℕ) :
    ‖indicatorVec (chuBasis 𝕜) A‖ =
      (∑ m ∈ Finset.range (A.filter (· ∈ chuP)).card, chuA m) +
        (∑ m ∈ Finset.range (A.filter (· ∉ chuP)).card, chuB m) := by
  simpa only [signedIndicatorVec_const_one] using
    norm_signedIndicator_chuBasis 𝕜 A isSignSeq_const_one

private lemma exists_equiv_extend_of_injOn {P : Set ℕ} [Infinite (↥P)]
    (F : Finset ℕ) (hFP : (↑F : Set ℕ) ⊆ P) {σ₀ : ℕ → ℕ} (hσ₀ : Set.InjOn σ₀ (↑F : Set ℕ)) :
    ∃ σ : ↥P ≃ ℕ, ∀ i : ↥P, (i : ℕ) ∈ F → σ i = σ₀ i := by
  classical
  let FP : Set ↥P := {i : ↥P | (i : ℕ) ∈ F}
  let G : Set ℕ := σ₀ '' (↑F : Set ℕ)
  have hFP_fin : FP.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ (Subtype.val_injective.injOn)
    exact F.finite_toSet.subset fun x ⟨i, hi, hix⟩ ↦ hix ▸ hi
  have hG_fin : G.Finite := F.finite_toSet.image σ₀
  have hFP_inf : Infinite (↥(FPᶜ)) := by
    have hin : (FPᶜ : Set ↥P).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact (Set.infinite_univ_iff.mpr inferInstance).sdiff hFP_fin
    exact hin.to_subtype
  have hG_inf : Infinite (↥(Gᶜ)) := by
    have hin : (Gᶜ : Set ℕ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact (Set.infinite_univ_iff.mpr inferInstance).sdiff hG_fin
    exact hin.to_subtype
  have hden1 : Nonempty (Denumerable (↥(FPᶜ))) := nonempty_denumerable (↥(FPᶜ))
  have hden2 : Nonempty (Denumerable (↥(Gᶜ))) := nonempty_denumerable (↥(Gᶜ))
  obtain ⟨d₁⟩ := hden1
  obtain ⟨d₂⟩ := hden2
  let e₂ : ↥(FPᶜ) ≃ ↥(Gᶜ) := (Denumerable.eqv (↥(FPᶜ))).trans (Denumerable.eqv (↥(Gᶜ))).symm
  let f₁ : ↥FP → ↥G := fun i ↦ ⟨σ₀ i.1.1, ⟨i.1.1, i.2, rfl⟩⟩
  have hf₁_bij : Function.Bijective f₁ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨y, x, hxF, hxy⟩ ↦ ?_⟩
    · have heq : σ₀ a.1.1 = σ₀ b.1.1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext (hσ₀ a.2 b.2 heq))
    · refine ⟨⟨⟨x, hFP hxF⟩, hxF⟩, Subtype.ext hxy⟩
  let e₁ : ↥FP ≃ ↥G := Equiv.ofBijective f₁ hf₁_bij
  let σ : ↥P ≃ ℕ :=
    ((Equiv.Set.sumCompl FP).symm.trans (e₁.sumCongr e₂)).trans (Equiv.Set.sumCompl G)
  refine ⟨σ, fun i hiF ↦ ?_⟩
  have hiFP : i ∈ FP := hiF
  have hsum : (Equiv.Set.sumCompl FP).symm i = Sum.inl ⟨i, hiFP⟩ :=
    (Equiv.Set.sumCompl FP).symm_apply_eq.mpr rfl
  simp only [σ, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- Faithful norm link on `c₀₀`: for any finitely supported `x : ChuSpace 𝕜`, `‖x‖` equals the
supremum over bijections `σ : ↥chuP ≃ ℕ` and `π : ↥(chuPᶜ) ≃ ℕ` of the corresponding weighted
sums. -/
theorem chu_norm_c00_eq_sup_bijections {𝕜 : Type*} [RCLike 𝕜]
    (x : ChuSpace 𝕜) (hx : {n : ℕ | x n ≠ 0}.Finite) :
    ‖x‖ =
      sSup {r : ℝ | ∃ σ : ↥chuP ≃ ℕ, r = ∑' i : ↥chuP, chuA (σ i) * ‖x i‖} +
        sSup {r : ℝ | ∃ π : ↥(chuPᶜ) ≃ ℕ, r = ∑' i : ↥(chuPᶜ), chuB (π i) * ‖x i‖} := by
  classical
  have : Infinite (↥chuP) := infinite_chuP
  have : Infinite (↥(chuPᶜ)) := infinite_compl_chuP
  let S : Finset ℕ := hx.toFinset
  let S₁ : Finset ℕ := S.filter (· ∈ chuP)
  let S₂ : Finset ℕ := S.filter (· ∉ chuP)
  have hx_zero : ∀ i : ℕ, i ∉ S → x i = 0 := fun i hi ↦ by
    by_contra hne
    exact hi (hx.mem_toFinset.mpr hne)
  let T₁ : Set ℝ := {r : ℝ | ∃ σ : ↥chuP ≃ ℕ, r = ∑' i : ↥chuP, chuA (σ i) * ‖x i‖}
  let T₂ : Set ℝ := {r : ℝ | ∃ π : ↥(chuPᶜ) ≃ ℕ, r = ∑' i : ↥(chuPᶜ), chuB (π i) * ‖x i‖}
  let W : Set ℝ := {r : ℝ | ∃ w ∈ (chuWeightFamily : Set (ℕ → ℝ)), r = GreedyBasis.weightPair w x}
  have hT₁_eq : ∀ σ : ↥chuP ≃ ℕ,
      (∑' i : ↥chuP, chuA (σ i) * ‖x i‖) = ∑ i ∈ S₁, if h : i ∈ chuP then
        chuA (σ ⟨i, h⟩) * ‖x i‖ else 0 := by
    intro σ
    let K : Finset (↥chuP) := S₁.subtype (· ∈ chuP)
    have htsum : (∑' i : ↥chuP, chuA (σ i) * ‖x i‖) = ∑ i ∈ K, chuA (σ i) * ‖x i‖ := by
      refine tsum_eq_sum fun i hi ↦ ?_
      have hiS : (i : ℕ) ∉ S := fun hiS ↦
        hi (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hiS, i.2⟩))
      rw [hx_zero i hiS, norm_zero, mul_zero]
    rw [htsum]
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ Finset.mem_subtype.mp hi)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_subtype.mpr hi, rfl⟩
    · rw [dite_eq_left i.2]
  have hT₂_eq : ∀ π : ↥(chuPᶜ) ≃ ℕ,
      (∑' i : ↥(chuPᶜ), chuB (π i) * ‖x i‖) = ∑ i ∈ S₂, if h : i ∉ chuP then
        chuB (π ⟨i, h⟩) * ‖x i‖ else 0 := by
    intro π
    let K : Finset (↥(chuPᶜ)) := S₂.subtype (· ∈ chuPᶜ)
    have htsum : (∑' i : ↥(chuPᶜ), chuB (π i) * ‖x i‖) = ∑ i ∈ K, chuB (π i) * ‖x i‖ := by
      refine tsum_eq_sum fun i hi ↦ ?_
      have hiS : (i : ℕ) ∉ S := fun hiS ↦
        hi (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hiS, i.2⟩))
      rw [hx_zero i hiS, norm_zero, mul_zero]
    rw [htsum]
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ Finset.mem_subtype.mp hi)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_subtype.mpr hi, rfl⟩
    · have hiPc : (i : ℕ) ∉ chuP := i.2
      rw [dite_eq_left hiPc]
  have hT₁_ne : T₁.Nonempty := by
    obtain ⟨d₁⟩ := nonempty_denumerable (↥chuP)
    exact ⟨_, Denumerable.eqv (↥chuP), rfl⟩
  have hT₂_ne : T₂.Nonempty := by
    obtain ⟨d₂⟩ := nonempty_denumerable (↥(chuPᶜ))
    exact ⟨_, Denumerable.eqv (↥(chuPᶜ)), rfl⟩
  have hT₁_bdd : BddAbove T₁ := by
    refine ⟨∑ i ∈ S₁, ‖x i‖, ?_⟩
    rintro _ ⟨σ, rfl⟩
    rw [hT₁_eq σ]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_filter.mp hi).2]
    exact mul_le_of_le_one_left (norm_nonneg _) (chuA_le_one _)
  have hT₂_bdd : BddAbove T₂ := by
    refine ⟨∑ i ∈ S₂, ‖x i‖, ?_⟩
    rintro _ ⟨π, rfl⟩
    rw [hT₂_eq π]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_filter.mp hi).2]
    exact mul_le_of_le_one_left (norm_nonneg _) (chuB_le_one _)
  have hW_ne : W.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := chuWeightFamily.nonempty
    exact ⟨GreedyBasis.weightPair w₀ x, w₀, hw₀, rfl⟩
  have hW_bdd : BddAbove W := (GreedyBasis.isBoundedWeightSeq_iff _ _).mp x.bounded'
  rw [GreedyBasis.NullSolidSeq.norm_def, GreedyBasis.supWeightNorm_def]
  change sSup W = sSup T₁ + sSup T₂
  refine le_antisymm ?_ ?_
  · refine csSup_le hW_ne ?_
    rintro _ ⟨w, ⟨F₁, F₂, σ₁, σ₂, hF₁, hF₂, hσ₁, hσ₂, rfl⟩, rfl⟩
    rw [weightPair_chuWeight_eq F₁ F₂ σ₁ σ₂ hF₁ hF₂]
    obtain ⟨σ, hσ⟩ := exists_equiv_extend_of_injOn F₁ hF₁ hσ₁
    obtain ⟨π, hπ⟩ := exists_equiv_extend_of_injOn F₂ hF₂ hσ₂
    have h1 : ∑ i ∈ F₁, chuA (σ₁ i) * ‖x i‖ ≤ sSup T₁ := by
      have hsub : ∑ i ∈ F₁, chuA (σ₁ i) * ‖x i‖ = ∑ i ∈ F₁ ∩ S, chuA (σ₁ i) * ‖x i‖ := by
        calc ∑ i ∈ F₁, chuA (σ₁ i) * ‖x i‖
            = ∑ i ∈ F₁, if i ∈ S then chuA (σ₁ i) * ‖x i‖ else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by
                split_ifs with hiS
                · rfl
                · rw [hx_zero i hiS, norm_zero, mul_zero]
          _ = ∑ i ∈ F₁ ∩ S, chuA (σ₁ i) * ‖x i‖ := by
              rw [← Finset.sum_filter,
                show F₁.filter (· ∈ S) = F₁ ∩ S by ext i; simp [Finset.mem_inter]]
      rw [hsub]
      have hS₁ : F₁ ∩ S ⊆ S₁ := fun i hi ↦ by
        obtain ⟨hi1, hiS⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_filter.mpr ⟨hiS, hF₁ (Finset.mem_coe.mpr hi1)⟩
      have hle_S₁ : ∑ i ∈ F₁ ∩ S, chuA (σ₁ i) * ‖x i‖ ≤
          ∑ i ∈ S₁, if h : i ∈ chuP then chuA (σ ⟨i, h⟩) * ‖x i‖ else 0 := by
        calc ∑ i ∈ F₁ ∩ S, chuA (σ₁ i) * ‖x i‖
            = ∑ i ∈ F₁ ∩ S, if h : i ∈ chuP then chuA (σ ⟨i, h⟩) * ‖x i‖ else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi1 : i ∈ F₁ := (Finset.mem_inter.mp hi).1
              have hiP : i ∈ chuP := hF₁ (Finset.mem_coe.mpr hi1)
              rw [dite_eq_left hiP, hσ ⟨i, hiP⟩ hi1]
          _ ≤ ∑ i ∈ S₁, if h : i ∈ chuP then chuA (σ ⟨i, h⟩) * ‖x i‖ else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hS₁ fun i _ _ ↦ ?_
              by_cases hiP : i ∈ chuP
              · rw [dite_eq_left hiP]; exact mul_nonneg (chuA_pos _).le (norm_nonneg _)
              · rw [dite_eq_right hiP]
      rw [← hT₁_eq σ] at hle_S₁
      exact hle_S₁.trans (le_csSup hT₁_bdd ⟨σ, rfl⟩)
    have h2 : ∑ i ∈ F₂, chuB (σ₂ i) * ‖x i‖ ≤ sSup T₂ := by
      have hsub : ∑ i ∈ F₂, chuB (σ₂ i) * ‖x i‖ = ∑ i ∈ F₂ ∩ S, chuB (σ₂ i) * ‖x i‖ := by
        calc ∑ i ∈ F₂, chuB (σ₂ i) * ‖x i‖
            = ∑ i ∈ F₂, if i ∈ S then chuB (σ₂ i) * ‖x i‖ else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by
                split_ifs with hiS
                · rfl
                · rw [hx_zero i hiS, norm_zero, mul_zero]
          _ = ∑ i ∈ F₂ ∩ S, chuB (σ₂ i) * ‖x i‖ := by
              rw [← Finset.sum_filter,
                show F₂.filter (· ∈ S) = F₂ ∩ S by ext i; simp [Finset.mem_inter]]
      rw [hsub]
      have hS₂ : F₂ ∩ S ⊆ S₂ := fun i hi ↦ by
        obtain ⟨hi2, hiS⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_filter.mpr ⟨hiS, hF₂ (Finset.mem_coe.mpr hi2)⟩
      have hle_S₂ : ∑ i ∈ F₂ ∩ S, chuB (σ₂ i) * ‖x i‖ ≤
          ∑ i ∈ S₂, if h : i ∉ chuP then chuB (π ⟨i, h⟩) * ‖x i‖ else 0 := by
        calc ∑ i ∈ F₂ ∩ S, chuB (σ₂ i) * ‖x i‖
            = ∑ i ∈ F₂ ∩ S, if h : i ∉ chuP then chuB (π ⟨i, h⟩) * ‖x i‖ else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi2 : i ∈ F₂ := (Finset.mem_inter.mp hi).1
              have hiPc : i ∉ chuP := hF₂ (Finset.mem_coe.mpr hi2)
              rw [dite_eq_left hiPc, hπ ⟨i, hiPc⟩ hi2]
          _ ≤ ∑ i ∈ S₂, if h : i ∉ chuP then chuB (π ⟨i, h⟩) * ‖x i‖ else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hS₂ fun i _ _ ↦ ?_
              by_cases hiPc : i ∉ chuP
              · rw [dite_eq_left hiPc]; exact mul_nonneg (chuB_pos _).le (norm_nonneg _)
              · rw [dite_eq_right hiPc]
      rw [← hT₂_eq π] at hle_S₂
      exact hle_S₂.trans (le_csSup hT₂_bdd ⟨π, rfl⟩)
    exact add_le_add h1 h2
  · have hpair : ∀ r₁ ∈ T₁, ∀ r₂ ∈ T₂, r₁ + r₂ ≤ sSup W := by
      rintro _ ⟨σ, rfl⟩ _ ⟨π, rfl⟩
      let σ₁ : ℕ → ℕ := fun i ↦ if h : i ∈ chuP then σ ⟨i, h⟩ else 0
      let σ₂ : ℕ → ℕ := fun i ↦ if h : i ∉ chuP then π ⟨i, h⟩ else 0
      have hS₁_sub : (↑S₁ : Set ℕ) ⊆ chuP := fun i hi ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hS₂_sub : (↑S₂ : Set ℕ) ⊆ chuPᶜ := fun i hi ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hσ₁_inj : Set.InjOn σ₁ (↑S₁ : Set ℕ) := by
        intro a ha b hb heq
        have haP : a ∈ chuP := hS₁_sub ha
        have hbP : b ∈ chuP := hS₁_sub hb
        dsimp only [σ₁] at heq
        rw [dite_eq_left haP, dite_eq_left hbP] at heq
        exact congrArg Subtype.val (σ.injective heq)
      have hσ₂_inj : Set.InjOn σ₂ (↑S₂ : Set ℕ) := by
        intro a ha b hb heq
        have haPc : a ∉ chuP := hS₂_sub ha
        have hbPc : b ∉ chuP := hS₂_sub hb
        dsimp only [σ₂] at heq
        rw [dite_eq_left haPc, dite_eq_left hbPc] at heq
        exact congrArg Subtype.val (π.injective heq)
      have hw_mem : chuWeight S₁ S₂ σ₁ σ₂ ∈ chuWeightFamily :=
        ⟨S₁, S₂, σ₁, σ₂, hS₁_sub, hS₂_sub, hσ₁_inj, hσ₂_inj, rfl⟩
      have hsum_eq : GreedyBasis.weightPair (chuWeight S₁ S₂ σ₁ σ₂) x =
          (∑' i : ↥chuP, chuA (σ i) * ‖x i‖) + (∑' i : ↥(chuPᶜ), chuB (π i) * ‖x i‖) := by
        rw [weightPair_chuWeight_eq S₁ S₂ σ₁ σ₂ hS₁_sub hS₂_sub, hT₁_eq σ, hT₂_eq π]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiP : i ∈ chuP := (Finset.mem_filter.mp hi).2
          simp [σ₁, hiP]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiPc : i ∉ chuP := (Finset.mem_filter.mp hi).2
          simp [σ₂, hiPc]
      rw [← hsum_eq]
      exact le_csSup hW_bdd ⟨chuWeight S₁ S₂ σ₁ σ₂, hw_mem, rfl⟩
    have h1 : ∀ r₂ ∈ T₂, sSup T₁ + r₂ ≤ sSup W := fun r₂ hr₂ ↦ by
      have hle : sSup T₁ ≤ sSup W - r₂ :=
        csSup_le hT₁_ne fun r₁ hr₁ ↦ le_sub_iff_add_le.mpr (hpair r₁ hr₁ r₂ hr₂)
      linarith
    have h2 : sSup T₂ ≤ sSup W - sSup T₁ := csSup_le hT₂_ne fun r₂ hr₂ ↦ by
      linarith [h1 r₂ hr₂]
    linarith

/-! ### Section 3: Dyadic estimates, structured weight, and separation witnesses -/

/-- Upper dyadic harmonic bound without logarithms: `∑ m < 2 ^ K, chuB m ≤ K + 1`. -/
theorem sum_chuB_range_pow_two_le (K : ℕ) :
    ∑ m ∈ Finset.range (2 ^ K), chuB m ≤ (K : ℝ) + 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.range (2 ^ (K + 1)) =
        Finset.range (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 ^ (K + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : 2 ^ K ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.range (2 ^ K)) (Finset.Ico (2 ^ K) (2 ^ (K + 1))) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hico : ∑ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), chuB m ≤ 1 := by
      have hterm : ∀ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), chuB m ≤ ((2 ^ K : ℝ))⁻¹ := by
        intro m hm
        have hm_ge : 2 ^ K ≤ m := (Finset.mem_Ico.mp hm).1
        rw [chuB_def]
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast (by omega : 2 ^ K ≤ m + 1)
      calc ∑ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), chuB m
          ≤ ∑ _ ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ((2 ^ K : ℝ))⁻¹ := Finset.sum_le_sum hterm
        _ = ((2 ^ (K + 1) - 2 ^ K : ℕ) : ℝ) * ((2 ^ K : ℝ))⁻¹ := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = (2 ^ K : ℝ) * ((2 ^ K : ℝ))⁻¹ := by
            congr 1; exact_mod_cast (by rw [pow_succ]; omega : 2 ^ (K + 1) - 2 ^ K = 2 ^ K)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    push_cast
    linarith

/-- Lower dyadic harmonic bound without logarithms: `1 + K / 2 ≤ ∑ m < 2 ^ K, chuB m`. -/
theorem le_sum_chuB_range_pow_two (K : ℕ) :
    1 + (K : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ K), chuB m := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.range (2 ^ (K + 1)) =
        Finset.range (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 ^ (K + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : 2 ^ K ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.range (2 ^ K)) (Finset.Ico (2 ^ K) (2 ^ (K + 1))) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hico : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), chuB m := by
      have hterm : ∀ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ((2 ^ (K + 1) : ℝ))⁻¹ ≤ chuB m := by
        intro m hm
        have hm_lt : m < 2 ^ (K + 1) := (Finset.mem_Ico.mp hm).2
        rw [chuB_def]
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast (by omega : m + 1 ≤ 2 ^ (K + 1))
      calc (1 / 2 : ℝ) = (2 ^ K : ℝ) * ((2 ^ (K + 1) : ℝ))⁻¹ := by
            rw [pow_succ]; field_simp
        _ = ((2 ^ (K + 1) - 2 ^ K : ℕ) : ℝ) * ((2 ^ (K + 1) : ℝ))⁻¹ := by
            congr 1; exact_mod_cast (by rw [pow_succ]; omega : 2 ^ K = 2 ^ (K + 1) - 2 ^ K)
        _ = ∑ _ ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ((2 ^ (K + 1) : ℝ))⁻¹ := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), chuB m := Finset.sum_le_sum hterm
    push_cast
    linarith

/-- Lower square-root dyadic bound without logarithms: `2 ^ m ≤ ∑ j < 4 ^ m, chuA j`. -/
theorem pow_two_le_sum_chuA_range_pow_four (m : ℕ) :
    (2 ^ m : ℝ) ≤ ∑ j ∈ Finset.range (4 ^ m), chuA j := by
  have hterm : ∀ j ∈ Finset.range (4 ^ m), ((2 ^ m : ℝ))⁻¹ ≤ chuA j := by
    intro j hj
    have hj_lt : j < 4 ^ m := Finset.mem_range.mp hj
    rw [chuA_def]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    have hj_le : (j + 1 : ℝ) ≤ ((2 ^ m : ℝ)) ^ 2 := by
      have hnat : j + 1 ≤ (2 ^ m) ^ 2 := by
        have h4 : 4 ^ m = (2 ^ m) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm 2 m]
        omega
      exact_mod_cast hnat
    exact (Real.sqrt_le_sqrt hj_le).trans_eq (Real.sqrt_sq (by positivity))
  calc (2 ^ m : ℝ) = ((4 ^ m : ℕ) : ℝ) * ((2 ^ m : ℝ))⁻¹ := by
        have h4 : ((4 ^ m : ℕ) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
          push_cast
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h4, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ = ∑ _ ∈ Finset.range (4 ^ m), ((2 ^ m : ℝ))⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (4 ^ m), chuA j := Finset.sum_le_sum hterm

/-- The structured set weight `ω(A) = ‖1_A‖` for finite `A` and `⊤` for infinite `A`. -/
def chuStructuredWeight (𝕜 : Type*) [RCLike 𝕜] : Set ℕ → ℝ≥0∞ :=
  fun A ↦ ⨅ h : A.Finite, ENNReal.ofReal ‖indicatorVec (chuBasis 𝕜) h.toFinset‖

theorem chuStructuredWeight_def (𝕜 : Type*) [RCLike 𝕜] (A : Set ℕ) :
    chuStructuredWeight 𝕜 A =
      ⨅ h : A.Finite, ENNReal.ofReal ‖indicatorVec (chuBasis 𝕜) h.toFinset‖ := (rfl)

@[simp, grind =]
theorem chuStructuredWeight_empty (𝕜 : Type*) [RCLike 𝕜] :
    chuStructuredWeight 𝕜 ∅ = 0 := by
  rw [chuStructuredWeight_def, iInf_pos Set.finite_empty]
  simp

@[simp, grind =]
theorem chuStructuredWeight_coe_finset (𝕜 : Type*) [RCLike 𝕜] (A : Finset ℕ) :
    chuStructuredWeight 𝕜 (A : Set ℕ) = ENNReal.ofReal ‖indicatorVec (chuBasis 𝕜) A‖ := by
  have hfin : (↑A : Set ℕ).Finite := Finset.finite_toSet A
  have hto : hfin.toFinset = A := by ext n; simp
  rw [chuStructuredWeight_def, iInf_pos hfin, hto]

@[simp, grind =]
theorem chuStructuredWeight_singleton (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    chuStructuredWeight 𝕜 {n} = 1 := by
  have hsing : ({n} : Set ℕ) = (({n} : Finset ℕ) : Set ℕ) := by simp
  rw [hsing, chuStructuredWeight_coe_finset, indicatorVec_def, Finset.sum_singleton,
    (GeneralSchauderBasis.isNormalized_iff.mp (chuBasis_isNormalized 𝕜)) n, ENNReal.ofReal_one]

/-- `chuStructuredWeight 𝕜` satisfies conditions (a)–(f) of `IsStructuredWeight`. -/
theorem isStructuredWeight_chuStructuredWeight (𝕜 : Type*) [RCLike 𝕜] :
    IsStructuredWeight (chuStructuredWeight 𝕜) := by
  classical
  have htsum_eq : ∀ A : Set ℕ,
      (∑' n : A, chuStructuredWeight 𝕜 {↑n}) =
        if h : A.Finite then (h.toFinset.card : ℝ≥0∞) else ⊤ := by
    intro A
    have hconst : (fun n : A ↦ chuStructuredWeight 𝕜 {↑n}) = fun _ : A ↦ (1 : ℝ≥0∞) :=
      funext fun n ↦ chuStructuredWeight_singleton 𝕜 n
    rw [hconst]
    split_ifs with hfin
    · have : Fintype A := hfin.fintype
      rw [tsum_fintype, Finset.sum_const, nsmul_one, Finset.card_univ, Set.Finite.card_toFinset]
    · have : Infinite A := Set.infinite_coe_iff.mpr hfin
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [isStructuredWeight_def]
  refine ⟨chuStructuredWeight_empty 𝕜, fun A hA ↦ ?_, fun A ⟨n₀, hn₀⟩ ↦ ?_,
    fun ε hε ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · rw [chuStructuredWeight_def, iInf_pos hA]
    exact ENNReal.ofReal_lt_top
  · by_cases hA : A.Finite
    · rw [chuStructuredWeight_def, iInf_pos hA, ENNReal.ofReal_pos, norm_indicator_chuBasis]
      have hn₀' : n₀ ∈ hA.toFinset := hA.mem_toFinset.mpr hn₀
      by_cases hnP : n₀ ∈ chuP
      · have hpos : 0 < (hA.toFinset.filter (· ∈ chuP)).card :=
          Finset.card_pos.mpr ⟨n₀, Finset.mem_filter.mpr ⟨hn₀', hnP⟩⟩
        have h1 : 1 ≤ ∑ m ∈ Finset.range (hA.toFinset.filter (· ∈ chuP)).card, chuA m :=
          chuA_zero.symm.trans_le (Finset.single_le_sum (f := chuA)
            (fun _ _ ↦ (chuA_pos _).le) (Finset.mem_range.mpr hpos))
        have h2 : 0 ≤ ∑ m ∈ Finset.range (hA.toFinset.filter (· ∉ chuP)).card, chuB m :=
          Finset.sum_nonneg fun _ _ ↦ (chuB_pos _).le
        linarith
      · have hpos : 0 < (hA.toFinset.filter (· ∉ chuP)).card :=
          Finset.card_pos.mpr ⟨n₀, Finset.mem_filter.mpr ⟨hn₀', hnP⟩⟩
        have h2 : 1 ≤ ∑ m ∈ Finset.range (hA.toFinset.filter (· ∉ chuP)).card, chuB m :=
          chuB_zero.symm.trans_le (Finset.single_le_sum (f := chuB)
            (fun _ _ ↦ (chuB_pos _).le) (Finset.mem_range.mpr hpos))
        have h1 : 0 ≤ ∑ m ∈ Finset.range (hA.toFinset.filter (· ∈ chuP)).card, chuA m :=
          Finset.sum_nonneg fun _ _ ↦ (chuA_pos _).le
        linarith
    · have : IsEmpty A.Finite := ⟨hA⟩
      rw [chuStructuredWeight_def, iInf_of_empty _]
      exact ENNReal.zero_lt_top
  · refine ⟨min 1 ε, lt_min one_pos hε, fun A hlt ↦ ?_⟩
    rw [htsum_eq A] at hlt
    by_cases hA : A.Finite
    · rw [dite_eq_left hA] at hlt
      have hcard_lt : (hA.toFinset.card : ℝ≥0∞) < 1 := hlt.trans_le (min_le_left 1 ε)
      have hcard0 : hA.toFinset.card = 0 := by
        rw [← Nat.cast_one (R := ℝ≥0∞), Nat.cast_lt] at hcard_lt
        omega
      have hA_eq : A = ∅ := by
        rw [← hA.coe_toFinset, Finset.card_eq_zero.mp hcard0, Finset.coe_empty]
      rwa [hA_eq, chuStructuredWeight_empty]
    · rw [dite_eq_right hA] at hlt
      exact False.elim (not_lt_of_ge le_top hlt)
  · let J : ℕ := Nat.ceil (2 * max M 0)
    refine ⟨((2 * 2 ^ J : ℕ) : ℝ), fun A hK ↦ ?_⟩
    by_cases hA : A.Finite
    · rw [htsum_eq A, dite_eq_left hA] at hK
      have hle_nat : 2 * 2 ^ J ≤ hA.toFinset.card := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hK
        exact Nat.cast_le.mp hK
      let p : ℕ := (hA.toFinset.filter (· ∈ chuP)).card
      let q : ℕ := (hA.toFinset.filter (· ∉ chuP)).card
      have hpq : p + q = hA.toFinset.card :=
        Finset.card_filter_add_card_filter_not (s := hA.toFinset) (· ∈ chuP)
      have hmax : 2 ^ J ≤ p ∨ 2 ^ J ≤ q := by omega
      have hM_le_J : M ≤ 1 + (J : ℝ) / 2 := by
        have hJ : 2 * max M 0 ≤ (J : ℝ) := Nat.le_ceil _
        linarith [le_max_left M 0]
      have hJ_le_norm : 1 + (J : ℝ) / 2 ≤ ‖indicatorVec (chuBasis 𝕜) hA.toFinset‖ := by
        rw [norm_indicator_chuBasis]
        have hJ_B := le_sum_chuB_range_pow_two J
        rcases hmax with hp | hq
        · have hA_sum : ∑ m ∈ Finset.range (2 ^ J), chuB m ≤ ∑ m ∈ Finset.range p, chuA m :=
            calc ∑ m ∈ Finset.range (2 ^ J), chuB m
                ≤ ∑ m ∈ Finset.range p, chuB m :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp)
                    fun _ _ _ ↦ (chuB_pos _).le
              _ ≤ ∑ m ∈ Finset.range p, chuA m := Finset.sum_le_sum fun m _ ↦ chuB_le_chuA m
          have hq_nonneg : 0 ≤ ∑ m ∈ Finset.range q, chuB m :=
            Finset.sum_nonneg fun _ _ ↦ (chuB_pos _).le
          exact hJ_B.trans (by linarith)
        · have hB_sum : ∑ m ∈ Finset.range (2 ^ J), chuB m ≤ ∑ m ∈ Finset.range q, chuB m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
              fun _ _ _ ↦ (chuB_pos _).le
          have hp_nonneg : 0 ≤ ∑ m ∈ Finset.range p, chuA m :=
            Finset.sum_nonneg fun _ _ ↦ (chuA_pos _).le
          exact hJ_B.trans (by linarith)
      rw [chuStructuredWeight_def, iInf_pos hA]
      exact ENNReal.ofReal_le_ofReal (hM_le_J.trans hJ_le_norm)
    · have : IsEmpty A.Finite := ⟨hA⟩
      rw [chuStructuredWeight_def, iInf_of_empty _]
      exact le_top
  · refine ⟨M, le_rfl, 1 / 4, by norm_num, ?_⟩
    rw [isStructuredWeight_condF_iff_toReal (fun A hA ↦ by
      rw [chuStructuredWeight_def, iInf_pos hA]
      exact ENNReal.ofReal_lt_top) M (1 / 4) (by norm_num)]
    intro n hn
    have hsing : (chuStructuredWeight 𝕜 {n}).toReal = 1 := by
      rw [chuStructuredWeight_singleton, ENNReal.toReal_one]
    have hpair_set : ({M, n} : Set ℕ) = (({M, n} : Finset ℕ) : Set ℕ) := by simp
    have hpair_toReal : (chuStructuredWeight 𝕜 {M, n}).toReal =
        ‖indicatorVec (chuBasis 𝕜) {M, n}‖ := by
      rw [hpair_set, chuStructuredWeight_coe_finset, ENNReal.toReal_ofReal (norm_nonneg _)]
    rw [hsing, hpair_toReal, norm_indicator_chuBasis]
    let p : ℕ := (({M, n} : Finset ℕ).filter (· ∈ chuP)).card
    let q : ℕ := (({M, n} : Finset ℕ).filter (· ∉ chuP)).card
    have hpq : p + q = 2 := by
      have heq := Finset.card_filter_add_card_filter_not (s := ({M, n} : Finset ℕ)) (· ∈ chuP)
      rwa [Finset.card_pair hn.symm] at heq
    have h32 : (3 / 2 : ℝ) ≤ (∑ m ∈ Finset.range p, chuA m) + ∑ m ∈ Finset.range q, chuB m := by
      have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases hp_cases with hp0 | hp1 | hp2
      · have hq2 : q = 2 := by omega
        rw [hp0, hq2, Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_succ,
          Finset.sum_range_one, chuB_zero, chuB_def]
        norm_num
      · have hq1 : q = 1 := by omega
        rw [hp1, hq1, Finset.sum_range_one, Finset.sum_range_one, chuA_zero, chuB_zero]
        norm_num
      · have hq0 : q = 0 := by omega
        rw [hp2, hq0, Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_succ,
          Finset.sum_range_one, chuA_zero, chuA_def]
        have hsqrt2 : Real.sqrt 2 < 2 := by
          have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hinv : (1 / 2 : ℝ) < (Real.sqrt (1 + 1 : ℝ))⁻¹ := by
          rw [show (1 + 1 : ℝ) = 2 by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
        linarith
    linarith

/-- Positive witness: `chuBasis 𝕜` is `ω`-greedy for `chuStructuredWeight 𝕜`. -/
theorem chuBasis_isOmegaGreedy (𝕜 : Type*) [RCLike 𝕜] :
    IsOmegaGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) := by
  have hω := (isStructuredWeight_chuStructuredWeight 𝕜).isSetWeight
  have hd : IsOmegaDisjointDemocratic (chuBasis 𝕜) (chuStructuredWeight 𝕜) := by
    refine (isOmegaDisjointDemocratic_iff _ _).mpr ⟨1, (isOmegaDisjointDemocraticWith_iff _ _ 1).mpr
      ⟨le_rfl, fun A B hw _ ↦ ?_⟩⟩
    rw [chuStructuredWeight_coe_finset, chuStructuredWeight_coe_finset,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hw
    simpa only [one_mul] using hw
  have h41 : (IsUnconditional (chuBasis 𝕜) ∧
      IsOmegaDisjointDemocratic (chuBasis 𝕜) (chuStructuredWeight 𝕜)) ↔
      IsOmegaGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) :=
    (isOmegaGreedy_tfae (chuBasis 𝕜) (chuBasis_isSeminormalized 𝕜) hω).out 4 1
  exact h41.mp ⟨chuBasis_isUnconditional 𝕜, hd⟩

/-- Positive witness: `chuBasis 𝕜` is `ω`-partially greedy for `chuStructuredWeight 𝕜`. -/
theorem chuBasis_isOmegaPartiallyGreedy (𝕜 : Type*) [RCLike 𝕜] :
    IsOmegaPartiallyGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) := by
  classical
  refine (isOmegaPartiallyGreedy_iff _ _).mpr
    ⟨2, (isOmegaPartiallyGreedyWith_iff _ _ 2).mpr ⟨by norm_num, fun x m A hAg ↦ ?_⟩⟩
  have hAg' := (isGreedySet_iff (chuBasis 𝕜) x m A).mp hAg
  have hω0 := (isStructuredWeight_chuStructuredWeight 𝕜).isSetWeight
  rw [omegaPartialSigmaError_def, mul_comm (2 : ℝ), ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_csInf ⟨‖x‖, 0, by simp [chuStructuredWeight_empty]⟩ fun _ ⟨k, hw, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2]
  let U : Finset ℕ := Finset.range k \ A
  let V : Finset ℕ := A \ Finset.range k
  let y : ChuSpace 𝕜 := x - finsetProj (chuBasis 𝕜) (A ∪ Finset.range k) x
  have hdecomp : x - finsetProj (chuBasis 𝕜) A x = y + finsetProj (chuBasis 𝕜) U x := by
    ext i
    rw [GreedyBasis.NullSolidSeq.add_apply, GreedyBasis.NullSolidSeq.sub_apply,
      GreedyBasis.NullSolidSeq.sub_apply, chuBasis_finsetProj_apply, chuBasis_finsetProj_apply,
      chuBasis_finsetProj_apply]
    by_cases hiA : i ∈ A <;> by_cases hik : i ∈ Finset.range k <;> simp [U, hiA, hik]
  have hy_le : ‖y‖ ≤ ‖x - (chuBasis 𝕜).proj k x‖ := by
    refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
    rw [GreedyBasis.NullSolidSeq.sub_apply, GreedyBasis.NullSolidSeq.sub_apply,
      chuBasis_finsetProj_apply, proj_eq_finsetProj_range, chuBasis_finsetProj_apply]
    by_cases hik : i ∈ Finset.range k <;> by_cases hiA : i ∈ A <;> simp [hiA, hik]
  have hU_le : ‖finsetProj (chuBasis 𝕜) U x‖ ≤ ‖x - (chuBasis 𝕜).proj k x‖ := by
    by_cases hV : V.Nonempty
    · let M : ℝ := V.inf' hV fun v ↦ ‖x v‖
      have hM_nonneg : 0 ≤ M := (Finset.le_inf'_iff hV _).mpr fun _ _ ↦ norm_nonneg _
      have hxU_le : ∀ u ∈ U, ‖x u‖ ≤ M := fun u hu ↦ by
        obtain ⟨_, huA⟩ := Finset.mem_sdiff.mp hu
        refine (Finset.le_inf'_iff hV _).mpr fun v hv ↦ ?_
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
        simpa [chuBasis_coord] using hAg'.2 v hvA u huA
      have hM_le_xV : ∀ v ∈ V, M ≤ ‖x v‖ := fun v hv ↦ Finset.inf'_le _ hv
      have h1 : ‖finsetProj (chuBasis 𝕜) U x‖ ≤
          ‖((M : ℝ) : 𝕜) • indicatorVec (chuBasis 𝕜) U‖ := by
        refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
        rw [chuBasis_finsetProj_apply, GreedyBasis.NullSolidSeq.smul_apply,
          ← signedIndicatorVec_const_one, chuBasis_signedIndicatorVec_apply]
        split_ifs with hiU
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hM_nonneg, norm_one, mul_one]
          exact hxU_le i hiU
        · simp
      have hw_norm : ‖indicatorVec (chuBasis 𝕜) U‖ ≤ ‖indicatorVec (chuBasis 𝕜) V‖ := by
        rwa [chuStructuredWeight_coe_finset, chuStructuredWeight_coe_finset,
          ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hw
      have h2 : ‖((M : ℝ) : 𝕜) • indicatorVec (chuBasis 𝕜) U‖ ≤
          ‖((M : ℝ) : 𝕜) • indicatorVec (chuBasis 𝕜) V‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hM_nonneg]
        exact mul_le_mul_of_nonneg_left hw_norm hM_nonneg
      have h3 : ‖((M : ℝ) : 𝕜) • indicatorVec (chuBasis 𝕜) V‖ ≤
          ‖finsetProj (chuBasis 𝕜) V x‖ := by
        refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
        rw [chuBasis_finsetProj_apply, GreedyBasis.NullSolidSeq.smul_apply,
          ← signedIndicatorVec_const_one, chuBasis_signedIndicatorVec_apply]
        split_ifs with hiV
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hM_nonneg, norm_one, mul_one]
          exact hM_le_xV i hiV
        · simp
      have h4 : ‖finsetProj (chuBasis 𝕜) V x‖ ≤ ‖x - (chuBasis 𝕜).proj k x‖ := by
        refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
        rw [chuBasis_finsetProj_apply, GreedyBasis.NullSolidSeq.sub_apply,
          proj_eq_finsetProj_range, chuBasis_finsetProj_apply]
        by_cases hiV : i ∈ V
        · simp [hiV, (Finset.mem_sdiff.mp hiV).2]
        · simp [hiV]
      exact h1.trans (h2.trans (h3.trans h4))
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      dsimp only [V] at hV
      rw [hV, Finset.coe_empty, chuStructuredWeight_empty] at hw
      have hU_empty : U = ∅ := by
        by_contra hUne
        have hpos : 0 < chuStructuredWeight 𝕜 (↑U : Set ℕ) :=
          ((isSetWeight_iff _).mp hω0).2 (↑U : Set ℕ) (Finset.coe_nonempty.mpr
            (Finset.nonempty_iff_ne_empty.mpr hUne))
        exact not_lt_of_ge hw hpos
      rw [hU_empty, finsetProj_empty, zero_apply, norm_zero]
      exact norm_nonneg _
  rw [hdecomp]
  calc ‖y + finsetProj (chuBasis 𝕜) U x‖ ≤ ‖y‖ + ‖finsetProj (chuBasis 𝕜) U x‖ := norm_add_le _ _
    _ ≤ ‖x - (chuBasis 𝕜).proj k x‖ + ‖x - (chuBasis 𝕜).proj k x‖ := add_le_add hy_le hU_le
    _ = 2 * ‖x - (chuBasis 𝕜).proj k x‖ := by ring

/-- Negative witness: `chuBasis 𝕜` is not conservative (Section 5, lines 640–641). -/
theorem not_chuBasis_isConservative (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsConservative (chuBasis 𝕜) := by
  intro hc
  obtain ⟨C, hC⟩ := (isConservative_iff (chuBasis 𝕜)).mp hc
  have hC' := (isConservativeWith_iff (chuBasis 𝕜) C).mp hC
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * C)
  let m : ℕ := 2 * k
  let N : ℕ := 4 ^ m
  let A : Finset ℕ := (Finset.range N).image (fun j ↦ 2 ^ (j + 1))
  let B : Finset ℕ := (Finset.Ico N (2 * N)).image (fun j ↦ 3 ^ (j + 1))
  have h2_inj : Function.Injective (fun j : ℕ ↦ 2 ^ (j + 1)) :=
    (Nat.pow_right_injective (by decide : 2 ≤ 2)).comp Nat.succ_injective
  have h3_inj : Function.Injective (fun j : ℕ ↦ 3 ^ (j + 1)) :=
    (Nat.pow_right_injective (by decide : 2 ≤ 3)).comp Nat.succ_injective
  have hA_card : A.card = N := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_range]
  have hB_card : B.card = N := by
    rw [Finset.card_image_of_injective _ h3_inj, Nat.card_Ico]
    omega
  have hlt : GreedyBasis.FinsetLt A B := by
    rw [GreedyBasis.finsetLt_iff]
    intro a ha b hb
    obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.mp hb
    have hja' : ja + 1 ≤ N := Finset.mem_range.mp hja
    have hjb' : N + 1 ≤ jb + 1 := by linarith [(Finset.mem_Ico.mp hjb).1]
    have h1 : 2 ^ (ja + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hja'
    have h2 : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by decide) N
    have h3 : 3 ^ N < 3 ^ (N + 1) := by
      have hpos : 0 < 3 ^ N := pow_pos (by decide) N
      rw [pow_succ]; omega
    have h4 : 3 ^ (N + 1) ≤ 3 ^ (jb + 1) := Nat.pow_le_pow_right (by decide) hjb'
    omega
  have hle := hC'.2 A B (by rw [hA_card, hB_card]) hlt
  have hA_P : A.filter (· ∈ chuP) = A := Finset.filter_eq_self.mpr fun a ha ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact two_pow_succ_mem_chuP j
  have hA_Pc : A.filter (· ∉ chuP) = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact not_not.mpr (two_pow_succ_mem_chuP j)
  have hB_P : B.filter (· ∈ chuP) = ∅ := Finset.filter_eq_empty_iff.mpr fun b hb ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact three_pow_succ_notMem_chuP j
  have hB_Pc : B.filter (· ∉ chuP) = B := Finset.filter_eq_self.mpr fun b hb ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact three_pow_succ_notMem_chuP j
  have hnormA : ‖indicatorVec (chuBasis 𝕜) A‖ = ∑ j ∈ Finset.range N, chuA j := by
    rw [norm_indicator_chuBasis, hA_P, hA_Pc, hA_card, Finset.card_empty, Finset.range_zero,
      Finset.sum_empty, add_zero]
  have hnormB : ‖indicatorVec (chuBasis 𝕜) B‖ = ∑ j ∈ Finset.range N, chuB j := by
    rw [norm_indicator_chuBasis, hB_P, hB_Pc, hB_card, Finset.card_empty, Finset.range_zero,
      Finset.sum_empty, zero_add]
  have hlowA : (2 ^ m : ℝ) ≤ ‖indicatorVec (chuBasis 𝕜) A‖ := by
    rw [hnormA]; exact pow_two_le_sum_chuA_range_pow_four m
  have huppB : ‖indicatorVec (chuBasis 𝕜) B‖ ≤ (2 * m : ℝ) + 1 := by
    rw [hnormB]
    have h4eq : N = 2 ^ (2 * m) := by
      dsimp only [N]
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4eq]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using sum_chuB_range_pow_two_le (2 * m)
  have hC0 : 0 ≤ C := zero_le_one.trans hC'.1
  have hcontra : C * ((2 * m : ℝ) + 1) < (2 ^ m : ℝ) := by
    have hk_pow : (k + 1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have hm_pow : ((k + 1 : ℝ)) ^ 2 ≤ (2 ^ m : ℝ) := by
      have h2m : (2 ^ m : ℝ) = (2 ^ k : ℝ) ^ 2 := by
        dsimp only [m]; rw [mul_comm, pow_mul]
      rw [h2m]
      nlinarith [show (0 : ℝ) ≤ k + 1 by positivity]
    have h4k : (2 * m : ℝ) + 1 ≤ 4 * (k + 1 : ℝ) := by
      dsimp only [m]; push_cast; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (0 : ℝ) < 4 * C := by linarith [hC'.1]
      linarith
    have hmul1 : C * ((2 * m : ℝ) + 1) ≤ (4 * C) * (k + 1 : ℝ) := by
      calc C * ((2 * m : ℝ) + 1) ≤ C * (4 * (k + 1 : ℝ)) := mul_le_mul_of_nonneg_left h4k hC0
        _ = (4 * C) * (k + 1 : ℝ) := by ring
    have hmul2 : (4 * C) * (k + 1 : ℝ) < (k + 1 : ℝ) ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    exact (hmul1.trans_lt hmul2).trans_le hm_pow
  have hcomb : (2 ^ m : ℝ) ≤ C * ((2 * m : ℝ) + 1) :=
    hlowA.trans (hle.trans (mul_le_mul_of_nonneg_left huppB hC0))
  linarith

/-- Negative witness: `chuBasis 𝕜` is not democratic. -/
theorem not_chuBasis_isDemocratic (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsDemocratic (chuBasis 𝕜) := by
  intro hd
  obtain ⟨C, hC⟩ := (isDemocratic_iff (chuBasis 𝕜)).mp hd
  have hC' := (isDemocraticWith_iff (chuBasis 𝕜) C).mp hC
  exact not_chuBasis_isConservative 𝕜
    ((isConservative_iff (chuBasis 𝕜)).mpr
      ⟨C, (isConservativeWith_iff (chuBasis 𝕜) C).mpr ⟨hC'.1, fun A B hAB _ ↦ hC'.2 A B hAB⟩⟩)

/-- Negative witness: `chuBasis 𝕜` is not almost greedy. -/
theorem not_chuBasis_isAlmostGreedy (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsAlmostGreedy (chuBasis 𝕜) := by
  intro hag
  have hdem := ((isAlmostGreedy_iff_isQuasiGreedy_and_isDemocratic (chuBasis 𝕜)
    (chuBasis_isSeminormalized 𝕜)).mp hag).2
  exact not_chuBasis_isDemocratic 𝕜 hdem

/-- Negative witness: `chuBasis 𝕜` is not partially greedy. -/
theorem not_chuBasis_isPartiallyGreedy (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsPartiallyGreedy (chuBasis 𝕜) := by
  intro hpg
  have hcons := ((isPartiallyGreedy_iff_isQuasiGreedy_and_isConservative (chuBasis 𝕜)
    (chuBasis_isSeminormalized 𝕜)).mp hpg).2
  exact not_chuBasis_isConservative 𝕜 hcons

/-- Negative witness: `chuBasis 𝕜` has no subsequence equivalent to the canonical basis of `c₀`. -/
theorem not_chuBasis_hasSubseqEquivalentToC0 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasSubseqEquivalentToC0 (chuBasis 𝕜) := by
  intro hsub_c0
  obtain ⟨u, hu, heq⟩ := (hasSubseqEquivalentToC0_iff _).mp hsub_c0
  let T := heq.equiv
  let M : ℝ := ‖T.symm.toContinuousLinearMap‖
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M)
  let N : ℕ := 2 ^ (K + 1)
  let F : Finset ℕ := Finset.range N
  have hvec_coe : ((indicatorVec ((chuBasis 𝕜).subsequence u hu) F : _) : ChuSpace 𝕜) =
      indicatorVec (chuBasis 𝕜) (F.image u) := by
    rw [indicatorVec_def, indicatorVec_def, Submodule.coe_sum,
      Finset.sum_image (fun i _ j _ hij ↦ hu.injective hij)]
    exact Finset.sum_congr rfl fun i _ ↦ SchauderBasis.coe_subsequence_apply (chuBasis 𝕜) u hu i
  have hT_c0 : T (indicatorVec ((chuBasis 𝕜).subsequence u hu) F) = indicatorVec (c0Basis 𝕜) F := by
    rw [indicatorVec_def, indicatorVec_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ heq.equiv_apply_basis i
  have h_upp : ‖indicatorVec ((chuBasis 𝕜).subsequence u hu) F‖ ≤ M := by
    have h1 : ‖indicatorVec ((chuBasis 𝕜).subsequence u hu) F‖ ≤
        M * ‖indicatorVec (c0Basis 𝕜) F‖ := by
      have hsub : indicatorVec ((chuBasis 𝕜).subsequence u hu) F =
          T.symm (indicatorVec (c0Basis 𝕜) F) := by
        rw [← hT_c0, ContinuousLinearEquiv.symm_apply_apply]
      rw [hsub]
      exact T.symm.toContinuousLinearMap.le_opNorm _
    have hc0 : ‖indicatorVec (c0Basis 𝕜) F‖ ≤ 1 := by
      simpa only [indicatorVec_def, one_smul] using
        norm_sum_c0Basis_le (𝕜 := 𝕜) F (fun _ ↦ 1) zero_le_one fun _ _ ↦ by simp
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) hc0)
  have h_low : 1 + (K : ℝ) / 2 ≤ ‖indicatorVec (chuBasis 𝕜) (F.image u)‖ := by
    rw [norm_indicator_chuBasis]
    let p : ℕ := ((F.image u).filter (· ∈ chuP)).card
    let q : ℕ := ((F.image u).filter (· ∉ chuP)).card
    have hcard : (F.image u).card = 2 ^ (K + 1) := by
      rw [Finset.card_image_of_injective F hu.injective, Finset.card_range]
    have hpq : p + q = 2 ^ (K + 1) := by
      have heq := Finset.card_filter_add_card_filter_not (s := F.image u) (· ∈ chuP)
      rwa [hcard] at heq
    have hmax : 2 ^ K ≤ p ∨ 2 ^ K ≤ q := by
      have h2K : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ']
      omega
    have hK_B := le_sum_chuB_range_pow_two K
    rcases hmax with hp | hq
    · have hp_le : ∑ m ∈ Finset.range (2 ^ K), chuB m ≤ ∑ m ∈ Finset.range p, chuA m :=
        calc ∑ m ∈ Finset.range (2 ^ K), chuB m
            ≤ ∑ m ∈ Finset.range p, chuB m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp)
                fun _ _ _ ↦ (chuB_pos _).le
          _ ≤ ∑ m ∈ Finset.range p, chuA m := Finset.sum_le_sum fun m _ ↦ chuB_le_chuA m
      have hq_nonneg : 0 ≤ ∑ m ∈ Finset.range q, chuB m :=
        Finset.sum_nonneg fun _ _ ↦ (chuB_pos _).le
      exact hK_B.trans (by linarith)
    · have hq_le : ∑ m ∈ Finset.range (2 ^ K), chuB m ≤ ∑ m ∈ Finset.range q, chuB m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
          fun _ _ _ ↦ (chuB_pos _).le
      have hp_nonneg : 0 ≤ ∑ m ∈ Finset.range p, chuA m :=
        Finset.sum_nonneg fun _ _ ↦ (chuA_pos _).le
      exact hK_B.trans (by linarith)
  have heq_norm : ‖indicatorVec ((chuBasis 𝕜).subsequence u hu) F‖ =
      ‖indicatorVec (chuBasis 𝕜) (F.image u)‖ := by
    rw [← Submodule.norm_coe, hvec_coe]
  linarith

end ChuConstruction

/-! ### Section 4: Theorem 3.4 and joint Chu witness -/

section Theorem34

/-- `chuBasis 𝕜` is not `ς`-almost greedy for any sequential weight `ς`. -/
theorem not_isSeqAlmostGreedy_chuBasis (𝕜 : Type*) [RCLike 𝕜] {s : ℕ → ℝ} (hs : IsSeqWeight s) :
    ¬ IsSeqAlmostGreedy (chuBasis 𝕜) s := by
  intro hsag
  rcases isAlmostGreedy_or_hasSubseqEquivalentToC0_of_isSeqAlmostGreedy
      (chuBasis 𝕜) (chuBasis_isSeminormalized 𝕜) hs hsag with hag | hsub
  · exact not_chuBasis_isAlmostGreedy 𝕜 hag
  · exact not_chuBasis_hasSubseqEquivalentToC0 𝕜 hsub

universe u

/-- **Theorem 3.4** (`\label{m3}`, lines 393–419): there exists a semi-normalized Schauder basis
of a Banach space over `𝕜` that is `ω`-greedy for a structured weight `ω` on sets, yet not
`ς`-almost greedy for any sequential weight `ς`. -/
theorem exists_isOmegaGreedy_structured_not_isSeqAlmostGreedy (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞),
      b.IsSeminormalized ∧ IsStructuredWeight ω ∧ IsOmegaGreedy b ω ∧
        ∀ s : ℕ → ℝ, IsSeqWeight s → ¬ IsSeqAlmostGreedy b s :=
  ⟨ChuSpace 𝕜, inferInstance, inferInstance, inferInstance, chuBasis 𝕜,
    chuStructuredWeight 𝕜, chuBasis_isSeminormalized 𝕜, isStructuredWeight_chuStructuredWeight 𝕜,
    chuBasis_isOmegaGreedy 𝕜, fun _ hs ↦ not_isSeqAlmostGreedy_chuBasis 𝕜 hs⟩

/-- Non-vacuous joint witness bundling all positive and negative greedy-type properties of
`chuBasis 𝕜` and `chuStructuredWeight 𝕜` on `ChuSpace 𝕜`. -/
theorem chuBasis_joint_witness (𝕜 : Type*) [RCLike 𝕜] :
    (chuBasis 𝕜).IsNormalized ∧
      (chuBasis 𝕜).IsSeminormalized ∧
      IsSuppressionUnconditionalWith (chuBasis 𝕜) 1 ∧
      IsStructuredWeight (chuStructuredWeight 𝕜) ∧
      IsOmegaGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) ∧
      IsOmegaPartiallyGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) ∧
      ¬ IsDemocratic (chuBasis 𝕜) ∧
      ¬ IsAlmostGreedy (chuBasis 𝕜) ∧
      ¬ IsConservative (chuBasis 𝕜) ∧
      ¬ IsPartiallyGreedy (chuBasis 𝕜) ∧
      ¬ HasSubseqEquivalentToC0 (chuBasis 𝕜) ∧
      (∀ s : ℕ → ℝ, IsSeqWeight s → ¬ IsSeqAlmostGreedy (chuBasis 𝕜) s) :=
  ⟨chuBasis_isNormalized 𝕜,
   chuBasis_isSeminormalized 𝕜,
   chuBasis_isSuppressionUnconditionalWith_one 𝕜,
   isStructuredWeight_chuStructuredWeight 𝕜,
   chuBasis_isOmegaGreedy 𝕜,
   chuBasis_isOmegaPartiallyGreedy 𝕜,
   not_chuBasis_isDemocratic 𝕜,
   not_chuBasis_isAlmostGreedy 𝕜,
   not_chuBasis_isConservative 𝕜,
   not_chuBasis_isPartiallyGreedy 𝕜,
   not_chuBasis_hasSubseqEquivalentToC0 𝕜,
   fun _ hs ↦ not_isSeqAlmostGreedy_chuBasis 𝕜 hs⟩

end Theorem34

end Papers.arxiv_2205_06839
