module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Sébastien
   Destercke, "Skeptical binary inferences in multi-label problems with sets of probabilities",
   arXiv:2205.00662 (v1), https://arxiv.org/abs/2205.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00662.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fin.VecNotation

/-!
# Skeptical Inference for the Hamming Loss over General Credal Sets

This module formalizes Section 3.1 (`\label{sec:generalcase}`) of `arXiv:2205.00662v1` under
standard Lean axioms: the Hamming loss on Boolean vectors via `hammingDist`, exact characterization
of precise expected-Hamming-loss minimizers, the marginal outer-approximation partial vector
$\hat{\bm{\mathfrak{y}}}_{\ell_H,\mathcal{P}} \in \mathfrak{Y}$ and its soundness, the marginal
difference identity for expected Hamming loss, the maximality dominance criterion in terms of
summed coordinate marginals and partial Hamming loss, Algorithm 1 (`algHamMaxim`) and its
exactness, partial-vector completion invariance, and the $3^m - 1$ ($\mathcal{O}(3^m)$) evaluation
count.

## Main declarations

- `Papers.«arxiv-2205.00662».hammingLoss`,
  `Papers.«arxiv-2205.00662».preciseHammingPred`,
  `Papers.«arxiv-2205.00662».mem_optimalPredictions_hammingLoss_iff`,
  `Papers.«arxiv-2205.00662».optimalPredictions_hammingLoss_eq_singleton_of_ne_half`: Hamming
  loss, canonical precise optimal selector, coordinatewise optimality characterization, and
  uniqueness away from marginal $1 / 2$.
- `Papers.«arxiv-2205.00662».lowerMarginalProb`,
  `Papers.«arxiv-2205.00662».upperMarginalProb`,
  `Papers.«arxiv-2205.00662».marginalOuterApprox`,
  `Papers.«arxiv-2205.00662».maximality_hammingLoss_subset_marginalOuterApprox`,
  `Papers.«arxiv-2205.00662».eAdmissible_hammingLoss_subset_marginalOuterApprox`: marginal lower
  and upper probabilities, outer-approximation partial vector, and outer-approximation inclusions.
- `Papers.«arxiv-2205.00662».expectedLoss_hammingLoss_sub`,
  `Papers.«arxiv-2205.00662».expectedLoss_hammingLoss_sub_diffIndices`: expected Hamming loss
  difference identities.
- `Papers.«arxiv-2205.00662».credalDominates_hammingLoss_iff`,
  `Papers.«arxiv-2205.00662».partialHammingLoss`,
  `Papers.«arxiv-2205.00662».sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss`: maximality
  dominance characterization and partial Hamming loss identity.
- `Papers.«arxiv-2205.00662».algHamMaxim`,
  `Papers.«arxiv-2205.00662».algHamMaxim_eq_sdiff_algHamMaximChecks`,
  `Papers.«arxiv-2205.00662».algHamMaxim_eq_maximality`,
  `Papers.«arxiv-2205.00662».credalDominates_hammingLoss_completion`,
  `Papers.«arxiv-2205.00662».algHamMaximChecks`,
  `Papers.«arxiv-2205.00662».card_algHamMaximChecks`,
  `Papers.«arxiv-2205.00662».card_algHamMaximChecks_eq_sum_choose`,
  `Papers.«arxiv-2205.00662».sum_choose_mul_two_pow_eq_three_pow_sub_one`: Algorithm 1 exactness,
  partial-vector completion invariance, and $3^m - 1$ complexity count.
- `Papers.«arxiv-2205.00662».hammingGeneral_nonVacuity`: unconditional joint-hypothesis
  non-vacuity witness on `Fin 2 → Bool`.

## Source correspondence

- `ML_BR_optimal.tex`, `\label{eq:Hloss}`, `\label{eq:optiHamPrec}`, `\label{eq:approxHamIP}`
  (lines 297–316): `hammingLoss`, `hammingLoss_eq_card_diffIndices`,
  `hammingLoss_le_card_and_complVec`, `preciseHammingPred`,
  `preciseHammingPred_mem_optimalPredictions`, `mem_optimalPredictions_hammingLoss_iff`,
  `optimalPredictions_hammingLoss_eq_singleton_of_ne_half`,
  `lowerMarginalProb`, `upperMarginalProb`, `marginalOuterApprox`,
  `marginalOuterApprox_eq_none_iff`, `marginalOuterApprox_eq_some_iff`,
  `mem_verts_marginalOuterApprox_iff`,
  `maximality_hammingLoss_subset_marginalOuterApprox`,
  `eAdmissible_hammingLoss_subset_marginalOuterApprox`.
- `ML_BR_optimal.tex`, `\label{prop:expcond}`, `\label{eq:expcond}`, `\label{eq:hamsimpl}`
  (lines 322–333; proof in `appendix_proofs.tex`, lines 93–150):
  `expectedLoss_hammingLoss_sub`, `expectedLoss_hammingLoss_sub_diffIndices`.
- `ML_BR_optimal.tex`, `\label{prop:newdecision}`, `\label{eq:maximalitycriterion}`
  (lines 336–342; proof in `appendix_proofs.tex`, lines 152–160):
  `credalDominates_hammingLoss_iff`.
- `ML_BR_optimal.tex`, `\label{eq:partial_ham_loss}`, `\label{prop:Ham_partial_loss}`
  (lines 344–356; proof in `appendix_proofs.tex`, lines 163–187):
  `partialHammingLoss`, `partialHammingLoss_univ`,
  `sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss`.
- `ML_BR_optimal.tex`, `\label{alg:HamMaxim}`, `\label{prop:algcomplexity}`, Remark 1
  (lines 358–383, 485–487; proof in `appendix_proofs.tex`, lines 190–204):
  `algHamMaxim`, `algHamMaxim_eq_sdiff_algHamMaximChecks`, `algHamMaxim_eq_maximality`,
  `credalDominates_hammingLoss_completion`, `algHamMaximChecks`, `card_algHamMaximChecks`,
  `card_algHamMaximChecks_eq_sum_choose`, `sum_choose_mul_two_pow_eq_three_pow_sub_one`,
  `card_algHamMaximChecks_lt_naive`.
- Joint-hypothesis non-vacuity witness for Section 3.1 (`ML_BR_optimal.tex`,
  `\label{sec:generalcase}`): `hammingGeneral_nonVacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Partial and full Hamming loss -/

section PartialHamming

variable {ι : Type*}

/-- Partial Hamming loss $\ell_H^*(\bm{b}_{\mathcal{I}}, \bm{y}) = \sum_{i \in \mathcal{I}}
\mathbf{1}_{b_i \neq y_i}$ between a partial assignment over `I` and an observation `y`. -/
def partialHammingLoss (I : Finset ι) (b : I → Bool) (y : ι → Bool) : ℝ :=
  ∑ i : I, if b i ≠ y i.1 then 1 else 0

lemma partialHammingLoss_def (I : Finset ι) (b : I → Bool) (y : ι → Bool) :
    partialHammingLoss I b y = ∑ i : I, if b i ≠ y i.1 then 1 else 0 := rfl

@[simp, grind =]
lemma partialHammingLoss_apply (I : Finset ι) (b : I → Bool) (y : ι → Bool) :
    partialHammingLoss I b y = ∑ i : I, if b i ≠ y i.1 then 1 else 0 := rfl

end PartialHamming

section HammingLossPure

variable {ι : Type*} [Fintype ι]

/-- Hamming loss $\ell_H(\hat{\bm{y}}, \bm{y}) = \sum_{i=1}^m \mathbf{1}_{\hat{y}_i \neq y_i}$,
defined directly from the canonical `hammingDist` on Boolean vectors. -/
def hammingLoss (yHat y : ι → Bool) : ℝ :=
  (hammingDist yHat y : ℝ)

lemma hammingLoss_def (yHat y : ι → Bool) :
    hammingLoss yHat y = (hammingDist yHat y : ℝ) := rfl

@[simp, grind =]
lemma hammingLoss_apply (yHat y : ι → Bool) :
    hammingLoss yHat y = (hammingDist yHat y : ℝ) := rfl

/-- Hamming loss equals the cardinality $|\mathcal{I}_{\hat{\bm{y}} \neq \bm{y}}|$ of the
disagreement index set. -/
theorem hammingLoss_eq_card_diffIndices (yHat y : ι → Bool) :
    hammingLoss yHat y = ((diffIndices yHat y).card : ℝ) := by
  simp [hammingDist, diffIndices_def]

/-- Coordinate-sum representation $\ell_H(\hat{\bm{y}}, \bm{y}) =
\sum_i \mathbf{1}_{\hat{y}_i \neq y_i}$. -/
theorem hammingLoss_eq_sum_ite (yHat y : ι → Bool) :
    hammingLoss yHat y = ∑ i : ι, if yHat i ≠ y i then (1 : ℝ) else 0 := by
  rw [hammingLoss_eq_card_diffIndices]
  simp [diffIndices_def, Finset.card_filter]

/-- Hamming loss is bounded above by the number of labels `Fintype.card ι`, attaining that maximum
when predicting the complement vector $\overline{\bm{y}}$. -/
theorem hammingLoss_le_card_and_complVec (yHat y : ι → Bool) :
    hammingLoss yHat y ≤ (Fintype.card ι : ℝ) ∧
      hammingLoss (complVec y) y = (Fintype.card ι : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [hammingLoss_def]
    exact Nat.cast_le.mpr hammingDist_le_card_fintype
  · rw [hammingLoss_eq_sum_ite]
    have hcongr : (∑ i : ι, if complVec y i ≠ y i then (1 : ℝ) else 0) =
        ∑ _ : ι, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hy : y i <;> simp [hy]
    rw [hcongr]
    simp

/-- Over the full coordinate set `Finset.univ`, `partialHammingLoss` recovers the standard Hamming
loss `hammingLoss`. -/
theorem partialHammingLoss_univ (yHat y : ι → Bool) :
    partialHammingLoss Finset.univ (restrictVec Finset.univ yHat) y = hammingLoss yHat y := by
  rw [partialHammingLoss_def, hammingLoss_eq_sum_ite]
  exact Finset.sum_attach (Finset.univ : Finset ι) fun i ↦ if yHat i ≠ y i then (1 : ℝ) else 0

end HammingLossPure

/-! ### Precise optimality, outer-approximation, and maximality criterion -/

section HammingCredal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a probability distribution $P$, expected Hamming loss decomposes across label marginals as
$\mathbb{E}_P[\ell_H(\hat{\bm{y}}, \cdot)] = \sum_i P(Y_i = \neg \hat{y}_i) =
|\iota| - \sum_i P(Y_i = \hat{y}_i)$. -/
theorem expectedLoss_hammingLoss_eq_sum_marginalProb {P : (ι → Bool) → ℝ} (hP : IsProbDist P)
    (yHat : ι → Bool) :
    expectedLoss hammingLoss P yHat = ∑ i : ι, marginalProb P i (!yHat i) ∧
      expectedLoss hammingLoss P yHat =
        (Fintype.card ι : ℝ) - ∑ i : ι, marginalProb P i (yHat i) := by
  have h1 : expectedLoss hammingLoss P yHat = ∑ i : ι, marginalProb P i (!yHat i) := by
    simp only [expectedLoss_def, hammingLoss_eq_sum_ite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [marginalProb_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    cases hy : y i <;> cases hh : yHat i <;> simp
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsum : (∑ i : ι, (marginalProb P i (yHat i) + marginalProb P i (!yHat i))) =
      (Fintype.card ι : ℝ) := by
    simp [marginalProb_add_not_eq_one hP]
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Canonical precise optimal prediction $\hat{\bm{y}}_{\ell_H, P}$ setting coordinate `i` to
`true` when $P(Y_i = 1) \ge 1 / 2$ and `false` otherwise. -/
noncomputable def preciseHammingPred (P : (ι → Bool) → ℝ) : ι → Bool :=
  fun i ↦ decide ((1 / 2 : ℝ) ≤ marginalProb P i true)

lemma preciseHammingPred_def (P : (ι → Bool) → ℝ) :
    preciseHammingPred P = fun i ↦ decide ((1 / 2 : ℝ) ≤ marginalProb P i true) := rfl

@[simp, grind =]
lemma preciseHammingPred_apply (P : (ι → Bool) → ℝ) (i : ι) :
    preciseHammingPred P i = decide ((1 / 2 : ℝ) ≤ marginalProb P i true) := rfl

/-- Coordinatewise characterization of all expected-Hamming-loss minimizers under a probability
distribution $P$: $\hat{\bm{y}}$ is optimal if and only if $P(Y_i = \hat{y}_i) \ge 1 / 2$ at every
coordinate $i$. -/
theorem mem_optimalPredictions_hammingLoss_iff {P : (ι → Bool) → ℝ} (hP : IsProbDist P)
    {yHat : ι → Bool} :
    yHat ∈ optimalPredictions hammingLoss P ↔ ∀ i : ι, (1 / 2 : ℝ) ≤ marginalProb P i (yHat i) := by
  rw [mem_optimalPredictions_iff]
  constructor
  · intro hopt i
    let y' : ι → Bool := Function.update yHat i (!yHat i)
    have hle := hopt y'
    rw [(expectedLoss_hammingLoss_eq_sum_marginalProb hP yHat).2,
      (expectedLoss_hammingLoss_eq_sum_marginalProb hP y').2] at hle
    have hsum : (∑ j : ι, marginalProb P j (y' j)) - (∑ j : ι, marginalProb P j (yHat j)) =
        marginalProb P i (!yHat i) - marginalProb P i (yHat i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i,
          (marginalProb P j (y' j) - marginalProb P j (yHat j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [y', hjne]
      rw [herase, add_zero]
      simp [y']
    have hadd := marginalProb_add_not_eq_one hP i (yHat i)
    linarith
  · intro hge y'
    rw [(expectedLoss_hammingLoss_eq_sum_marginalProb hP yHat).2,
      (expectedLoss_hammingLoss_eq_sum_marginalProb hP y').2]
    suffices hsum : (∑ i : ι, marginalProb P i (y' i)) ≤ ∑ i : ι, marginalProb P i (yHat i) by
      linarith
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases heq : y' i = yHat i
    · rw [heq]
    · have hnot : y' i = !yHat i := by
        cases hy' : y' i <;> cases hh : yHat i <;> simp_all
      rw [hnot]
      have hadd := marginalProb_add_not_eq_one hP i (yHat i)
      linarith [hge i]

/-- The canonical selector `preciseHammingPred P` minimizes expected Hamming loss under any
probability distribution $P$. -/
theorem preciseHammingPred_mem_optimalPredictions {P : (ι → Bool) → ℝ} (hP : IsProbDist P) :
    preciseHammingPred P ∈ optimalPredictions hammingLoss P := by
  rw [mem_optimalPredictions_hammingLoss_iff hP]
  intro i
  by_cases h : (1 / 2 : ℝ) ≤ marginalProb P i true
  · have hd : preciseHammingPred P i = true := by
      rw [preciseHammingPred_apply]
      exact decide_eq_true h
    rw [hd]
    exact h
  · have hd : preciseHammingPred P i = false := by
      rw [preciseHammingPred_apply]
      exact decide_eq_false h
    rw [hd]
    have hadd := marginalProb_add_not_eq_one hP i true
    simp only [Bool.not_true] at hadd
    linarith

/-- When no coordinate marginal $P(Y_i = 1)$ equals $1 / 2$, `preciseHammingPred P` is the
unique expected-Hamming-loss minimizer under $P$. -/
theorem optimalPredictions_hammingLoss_eq_singleton_of_ne_half {P : (ι → Bool) → ℝ}
    (hP : IsProbDist P) (hne : ∀ i : ι, marginalProb P i true ≠ 1 / 2) :
    optimalPredictions hammingLoss P = {preciseHammingPred P} := by
  ext yHat
  rw [Set.mem_singleton_iff]
  constructor
  · intro hopt
    rw [mem_optimalPredictions_hammingLoss_iff hP] at hopt
    ext i
    rw [preciseHammingPred_apply]
    have hge := hopt i
    have hne_i := hne i
    cases hy : yHat i
    · rw [hy] at hge
      have hadd := marginalProb_add_not_eq_one hP i true
      simp only [Bool.not_true] at hadd
      have hlt : ¬ ((1 / 2 : ℝ) ≤ marginalProb P i true) := by
        intro hle
        exact hne_i (by linarith)
      exact (decide_eq_false hlt).symm
    · rw [hy] at hge
      exact (decide_eq_true hge).symm
  · rintro rfl
    exact preciseHammingPred_mem_optimalPredictions hP

/-- Lower marginal probability $\underline{P}(Y_i = b) = \inf_{P \in \mathcal{P}} P(Y_i = b)$. -/
noncomputable def lowerMarginalProb (𝓟 : Set ((ι → Bool) → ℝ)) (i : ι) (b : Bool) : ℝ :=
  sInf ((fun P ↦ marginalProb P i b) '' 𝓟)

lemma lowerMarginalProb_def (𝓟 : Set ((ι → Bool) → ℝ)) (i : ι) (b : Bool) :
    lowerMarginalProb 𝓟 i b = sInf ((fun P ↦ marginalProb P i b) '' 𝓟) := rfl

@[simp]
lemma lowerMarginalProb_singleton (P : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    lowerMarginalProb {P} i b = marginalProb P i b := by
  simp [lowerMarginalProb_def]

/-- Upper marginal probability $\overline{P}(Y_i = b) = \sup_{P \in \mathcal{P}} P(Y_i = b)$. -/
noncomputable def upperMarginalProb (𝓟 : Set ((ι → Bool) → ℝ)) (i : ι) (b : Bool) : ℝ :=
  sSup ((fun P ↦ marginalProb P i b) '' 𝓟)

lemma upperMarginalProb_def (𝓟 : Set ((ι → Bool) → ℝ)) (i : ι) (b : Bool) :
    upperMarginalProb 𝓟 i b = sSup ((fun P ↦ marginalProb P i b) '' 𝓟) := rfl

@[simp]
lemma upperMarginalProb_singleton (P : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    upperMarginalProb {P} i b = marginalProb P i b := by
  simp [upperMarginalProb_def]

/-- Lower-upper marginal duality $\underline{P}(Y_i = \neg b) = 1 - \overline{P}(Y_i = b)$ on any
nonempty credal set of probability distributions. -/
theorem lowerMarginalProb_not_eq_one_sub_upperMarginalProb
    {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    (i : ι) (b : Bool) :
    lowerMarginalProb 𝓟 i (!b) = 1 - upperMarginalProb 𝓟 i b := by
  have hb_above : BddAbove ((fun P ↦ marginalProb P i b) '' 𝓟) :=
    ⟨1, by rintro _ ⟨P, hP, rfl⟩; exact (marginalProb_mem_Icc (hprob P hP) i b).2⟩
  apply le_antisymm
  · suffices hsup : upperMarginalProb 𝓟 i b ≤ 1 - lowerMarginalProb 𝓟 i (!b) by linarith
    rw [upperMarginalProb_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle : lowerMarginalProb 𝓟 i (!b) ≤ marginalProb P i (!b) :=
      csInf_le ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact (marginalProb_mem_Icc (hprob Q hQ) i (!b)).1⟩
        ⟨P, hP, rfl⟩
    have hadd := marginalProb_add_not_eq_one (hprob P hP) i b
    linarith
  · rw [lowerMarginalProb_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle : marginalProb P i b ≤ upperMarginalProb 𝓟 i b :=
      le_csSup hb_above ⟨P, hP, rfl⟩
    have hadd := marginalProb_add_not_eq_one (hprob P hP) i b
    linarith

/-- Marginal outer-approximation partial vector $\hat{\bm{\mathfrak{y}}}_{\ell_H,\mathcal{P}} \in
\mathfrak{Y}$: coordinate `i` is `some true` if $\underline{P}(Y_i = 1) > 1/2$, `some false` if
$\underline{P}(Y_i = 0) > 1/2$, and `none` (`*`) otherwise. -/
noncomputable def marginalOuterApprox (𝓟 : Set ((ι → Bool) → ℝ)) : Subcube ι :=
  ⟨fun i ↦
    if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i true then some true
    else if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false then some false
    else none⟩

lemma marginalOuterApprox_def (𝓟 : Set ((ι → Bool) → ℝ)) :
    marginalOuterApprox 𝓟 =
      ⟨fun i ↦
        if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i true then some true
        else if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false then some false
        else none⟩ := rfl

/-- On any nonempty credal set of probability distributions, `marginalOuterApprox 𝓟` evaluates to
`none` (`*`) at coordinate `i` if and only if $1 / 2 \in [\underline{P}(Y_i = 1),
\overline{P}(Y_i = 1)]$. -/
theorem marginalOuterApprox_eq_none_iff {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (i : ι) :
    marginalOuterApprox 𝓟 i = none ↔
      (1 / 2 : ℝ) ∈ Icc (lowerMarginalProb 𝓟 i true) (upperMarginalProb 𝓟 i true) := by
  have hdual := lowerMarginalProb_not_eq_one_sub_upperMarginalProb hne hprob i true
  simp only [Bool.not_true] at hdual
  change (if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i true then some true
    else if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false then some false else none) = none ↔ _
  split_ifs with h1 h0
  · simp only [false_iff, mem_Icc, not_and_or, not_le]
    left; exact h1
  · simp only [false_iff, mem_Icc, not_and_or, not_le]
    right; linarith
  · simp only [true_iff, mem_Icc]
    exact ⟨le_of_not_gt h1, by linarith⟩

/-- On any nonempty credal set of probability distributions, `marginalOuterApprox 𝓟` fixes
coordinate `i` to `some b` if and only if $\underline{P}(Y_i = b) > 1 / 2$. -/
theorem marginalOuterApprox_eq_some_iff {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (i : ι) (b : Bool) :
    marginalOuterApprox 𝓟 i = some b ↔ (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i b := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hle_true : lowerMarginalProb 𝓟 i true ≤ marginalProb P₀ i true :=
    csInf_le ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact (marginalProb_mem_Icc (hprob Q hQ) i true).1⟩
      ⟨P₀, hP₀, rfl⟩
  have hle_false : lowerMarginalProb 𝓟 i false ≤ marginalProb P₀ i false :=
    csInf_le ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact (marginalProb_mem_Icc (hprob Q hQ) i false).1⟩
      ⟨P₀, hP₀, rfl⟩
  have hsum := marginalProb_add_not_eq_one (hprob P₀ hP₀) i true
  simp only [Bool.not_true] at hsum
  change (if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i true then some true
    else if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false then some false else none) = some b ↔ _
  cases b
  · split_ifs with h1 h0
    · exact ⟨(fun h ↦ by cases h), fun _ ↦ by exfalso; linarith⟩
    · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
    · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h0⟩
  · split_ifs with h1 h0
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h1⟩
    · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h1⟩

/-- Coordinatewise vertex membership in the marginal outer-approximation partial vector:
$\bm{y} \in \hat{\bm{\mathfrak{y}}}_{\ell_H,\mathcal{P}}$ if and only if
$\underline{P}(Y_i = 1) \le 1 / 2$ whenever $y_i = 0$ and $\overline{P}(Y_i = 1) \ge 1 / 2$
whenever $y_i = 1$. -/
theorem mem_verts_marginalOuterApprox_iff {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) {y : ι → Bool} :
    y ∈ (marginalOuterApprox 𝓟).verts ↔
      (∀ i, y i = false → lowerMarginalProb 𝓟 i true ≤ 1 / 2) ∧
        (∀ i, y i = true → 1 / 2 ≤ upperMarginalProb 𝓟 i true) := by
  rw [Subcube.mem_verts_iff]
  constructor
  · intro hy
    refine ⟨fun i hyf ↦ ?_, fun i hyt ↦ ?_⟩
    · by_contra hgt
      push Not at hgt
      have hs := (marginalOuterApprox_eq_some_iff hne hprob i true).mpr hgt
      exact Bool.false_ne_true (hyf.symm.trans (hy i true hs))
    · by_contra hlt
      push Not at hlt
      have hdual := lowerMarginalProb_not_eq_one_sub_upperMarginalProb hne hprob i true
      simp only [Bool.not_true] at hdual
      have hgt : (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false := by linarith
      have hs := (marginalOuterApprox_eq_some_iff hne hprob i false).mpr hgt
      exact Bool.false_ne_true ((hy i false hs).symm.trans hyt)
  · rintro ⟨hf, ht⟩ i b hb
    rw [marginalOuterApprox_eq_some_iff hne hprob i b] at hb
    cases b
    · by_contra hne_f
      have hyt : y i = true := by cases hyi : y i <;> simp_all
      have hdual := lowerMarginalProb_not_eq_one_sub_upperMarginalProb hne hprob i true
      simp only [Bool.not_true] at hdual
      linarith [ht i hyt]
    · by_contra hne_t
      have hyf : y i = false := by cases hyi : y i <;> simp_all
      linarith [hf i hyf]

/-- Expected Hamming loss difference equals the sum of coordinate marginal differences:
$\mathbb{E}_P[\ell_H(\bm{y}^2, \cdot) - \ell_H(\bm{y}^1, \cdot)] =
\sum_i (P(Y_i = y^1_i) - P(Y_i = y^2_i))$. -/
theorem expectedLoss_hammingLoss_sub {P : (ι → Bool) → ℝ} (hP : IsProbDist P)
    (y₁ y₂ : ι → Bool) :
    (∑ y : ι → Bool, P y * (hammingLoss y₂ y - hammingLoss y₁ y)) =
      ∑ i : ι, (marginalProb P i (y₁ i) - marginalProb P i (y₂ i)) := by
  have hlin : (∑ y : ι → Bool, P y * (hammingLoss y₂ y - hammingLoss y₁ y)) =
      expectedLoss hammingLoss P y₂ - expectedLoss hammingLoss P y₁ := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hlin, (expectedLoss_hammingLoss_eq_sum_marginalProb hP y₂).2,
    (expectedLoss_hammingLoss_eq_sum_marginalProb hP y₁).2]
  rw [Finset.sum_sub_distrib]
  ring

/-- Cancelling coordinates where $\bm{y}^1$ and $\bm{y}^2$ agree rewrites the expected Hamming loss
difference over the disagreement set $\mathcal{I}_{\bm{y}^1 \neq \bm{y}^2}$. -/
theorem expectedLoss_hammingLoss_sub_diffIndices {P : (ι → Bool) → ℝ} (hP : IsProbDist P)
    (y₁ y₂ : ι → Bool) :
    (∑ y : ι → Bool, P y * (hammingLoss y₂ y - hammingLoss y₁ y)) =
      ∑ i ∈ diffIndices y₁ y₂, (marginalProb P i (y₁ i) - marginalProb P i (y₂ i)) := by
  rw [expectedLoss_hammingLoss_sub hP]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_diffIndices_iff, not_not] at hi
  rw [hi, sub_self]

/-- Maximality criterion under Hamming loss: if $\bm{y}^1_{\mathcal{I}} = \bm{a}_{\mathcal{I}}$,
$\bm{y}^2_{\mathcal{I}} = \overline{\bm{a}}_{\mathcal{I}}$, and
$\bm{y}^1_{-\mathcal{I}} = \bm{y}^2_{-\mathcal{I}}$, then
$\bm{y}^1 \succ_M \bm{y}^2 \iff \inf_{P \in \mathcal{P}} \sum_{i \in \mathcal{I}} P(Y_i = a_i) >
|\mathcal{I}| / 2$. -/
theorem credalDominates_hammingLoss_iff {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (I : Finset ι) (a : I → Bool) {y₁ y₂ : ι → Bool}
    (hy₁ : restrictVec I y₁ = a) (hy₂ : restrictVec I y₂ = complVec a)
    (heq : ∀ i, i ∉ I → y₁ i = y₂ i) :
    credalDominates hammingLoss 𝓟 y₁ y₂ ↔
      ((I.card : ℝ) / 2) < sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) := by
  have hpoint : ∀ P ∈ 𝓟,
      (∑ y : ι → Bool, P y * (hammingLoss y₂ y - hammingLoss y₁ y)) =
        2 * (∑ i : I, marginalProb P i.1 (a i)) - (I.card : ℝ) := by
    intro P hP
    rw [expectedLoss_hammingLoss_sub (hprob P hP)]
    have hsum_I : (∑ i : ι, (marginalProb P i (y₁ i) - marginalProb P i (y₂ i))) =
        ∑ i : I, (marginalProb P i.1 (a i) - marginalProb P i.1 (!a i)) := by
      have hsub : (∑ i : ι, (marginalProb P i (y₁ i) - marginalProb P i (y₂ i))) =
          ∑ i ∈ I, (marginalProb P i (y₁ i) - marginalProb P i (y₂ i)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [heq i hi, sub_self]
      rw [hsub, ← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : y₁ i.1 = a i := congrFun hy₁ i
      have h2 : y₂ i.1 = !a i := congrFun hy₂ i
      rw [h1, h2]
    rw [hsum_I]
    have hcard : (I.card : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
    rw [hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd := marginalProb_add_not_eq_one (hprob P hP) i.1 (a i)
    linarith
  have hb : BddBelow ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ (marginalProb_mem_Icc (hprob P hP) i.1 (a i)).1
  have hinf : lowerExp 𝓟 (fun y ↦ hammingLoss y₂ y - hammingLoss y₁ y) =
      2 * sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) - (I.card : ℝ) := by
    apply le_antisymm
    · suffices hhalf :
          (lowerExp 𝓟 (fun y ↦ hammingLoss y₂ y - hammingLoss y₁ y) + (I.card : ℝ)) / 2 ≤
            sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) by
        linarith
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hle := lowerExp_le_of_mem hprob hP (fun y ↦ hammingLoss y₂ y - hammingLoss y₁ y)
      rw [hpoint P hP] at hle
      linarith
    · rw [lowerExp_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [hpoint P hP]
      have hle : sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) ≤
          ∑ i : I, marginalProb P i.1 (a i) := csInf_le hb ⟨P, hP, rfl⟩
      linarith
  rw [credalDominates_iff, hinf]
  constructor <;> intro h <;> linarith

/-- The marginal partial vector `marginalOuterApprox 𝓟` is a sound outer-approximation of
`maximality hammingLoss 𝓟`. -/
theorem maximality_hammingLoss_subset_marginalOuterApprox {𝓟 : Set ((ι → Bool) → ℝ)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    maximality hammingLoss 𝓟 ⊆ (marginalOuterApprox 𝓟).verts := by
  intro y hy i b hb
  by_contra hne_b
  have hnot : y i = !b := by
    cases hyi : y i <;> cases hb' : b <;> simp_all
  have hlow : (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i b := by
    change (if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i true then some true
      else if (1 / 2 : ℝ) < lowerMarginalProb 𝓟 i false then some false else none) = some b at hb
    split_ifs at hb with h1 h0
    · cases hb; exact h1
    · cases hb; exact h0
  let y₁ : ι → Bool := Function.update y i b
  have hdom : credalDominates hammingLoss 𝓟 y₁ y := by
    rw [credalDominates_hammingLoss_iff hne hprob {i} (fun _ ↦ b)]
    · have himg : ((fun P ↦ ∑ j : ({i} : Finset ι), marginalProb P j.1 b) '' 𝓟) =
          ((fun P ↦ marginalProb P i b) '' 𝓟) := by
        ext r; simp
      simpa [himg, lowerMarginalProb_def] using hlow
    · ext ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj; simp [y₁]
    · ext ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj; simp [hnot]
    · intro j hj; rw [Finset.mem_singleton] at hj; simp [y₁, hj]
  exact hy ⟨y₁, hdom⟩

/-- The marginal partial vector `marginalOuterApprox 𝓟` is a sound outer-approximation of
`eAdmissible hammingLoss 𝓟`. -/
theorem eAdmissible_hammingLoss_subset_marginalOuterApprox {𝓟 : Set ((ι → Bool) → ℝ)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    eAdmissible hammingLoss 𝓟 ⊆ (marginalOuterApprox 𝓟).verts :=
  (eAdmissible_subset_maximality hammingLoss hprob).trans
    (maximality_hammingLoss_subset_marginalOuterApprox hne hprob)

/-- Minimizing summed coordinate marginals over `𝓟` equals the lower expectation of the partial
Hamming loss against the complementary partial assignment $\overline{\bm{a}}_{\mathcal{I}}$:
$\inf_{P \in \mathcal{P}} \sum_{i \in \mathcal{I}} P(Y_i = a_i) =
\underline{\mathbb{E}}_{\mathcal{P}}[\ell_H^*(\overline{\bm{a}}_{\mathcal{I}}, \cdot)]$. -/
theorem sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss
    (𝓟 : Set ((ι → Bool) → ℝ)) (I : Finset ι) (a : I → Bool) :
    sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' 𝓟) =
      lowerExp 𝓟 (partialHammingLoss I (complVec a)) := by
  have hpoint : (fun P : (ι → Bool) → ℝ ↦ ∑ i : I, marginalProb P i.1 (a i)) =
      fun P : (ι → Bool) → ℝ ↦ ∑ y : ι → Bool, P y * partialHammingLoss I (complVec a) y := by
    ext P
    simp only [partialHammingLoss_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [marginalProb_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    cases y i.1 <;> cases ha : a i <;> simp [ha]
  rw [lowerExp_def, hpoint]

/-- Partial-vector completion invariance of maximality dominance: if swapping `a` for `complVec a`
on `I` dominates for one completion outside `I`, it dominates for every shared completion outside
`I`. -/
theorem credalDominates_hammingLoss_completion {𝓟 : Set ((ι → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (I : Finset ι) (a : I → Bool)
    {y₁ y₂ z₁ z₂ : ι → Bool}
    (hy₁ : restrictVec I y₁ = a) (hy₂ : restrictVec I y₂ = complVec a)
    (hyeq : ∀ i, i ∉ I → y₁ i = y₂ i)
    (hz₁ : restrictVec I z₁ = a) (hz₂ : restrictVec I z₂ = complVec a)
    (hzeq : ∀ i, i ∉ I → z₁ i = z₂ i)
    (hdom : credalDominates hammingLoss 𝓟 y₁ y₂) :
    credalDominates hammingLoss 𝓟 z₁ z₂ := by
  rwa [credalDominates_hammingLoss_iff hne hprob I a hz₁ hz₂ hzeq,
    ← credalDominates_hammingLoss_iff hne hprob I a hy₁ hy₂ hyeq]

end HammingCredal

/-! ### Algorithm 1 (`algHamMaxim`) and $3^m - 1$ evaluation complexity -/

section Algorithm1

/-- Index-assignment checks `(z, a)` executed across all iterations `i = 1, ..., m` of
Algorithm 1 on $m$ labels, packaged as the finite set of nonempty index sets and binary
assignments over them. -/
noncomputable def algHamMaximChecks (m : ℕ) :
    Finset (Σ z : {I : Finset (Fin m) // I.Nonempty}, z.1 → Bool) :=
  Finset.univ

lemma algHamMaximChecks_def (m : ℕ) :
    algHamMaximChecks m = Finset.univ := rfl

/-- Algorithm 1 (`\label{alg:HamMaxim}`): starts from $S = \mathcal{Y}$ and, for each $i \in
\{1, \dots, m\}$, each index set $z \subseteq \{1, \dots, m\}$ of size $i$, and each binary
assignment $\bm{a}_z \in \{0, 1\}^z$, removes $\{\bm{y} \in \mathcal{Y} : \bm{y}_z =
\overline{\bm{a}}_z\}$ whenever $\inf_{P \in \mathcal{P}} \sum_{j \in z} P(Y_j = a_j) > i / 2$. -/
noncomputable def algHamMaxim {m : ℕ} (𝓟 : Set ((Fin m → Bool) → ℝ)) : Set (Fin m → Bool) :=
  univ \
    ⋃ i ∈ Finset.Icc 1 m,
      ⋃ (z : Finset (Fin m)) (_ : z.card = i),
        ⋃ (a : z → Bool)
          (_ : ((i : ℝ) / 2) < sInf ((fun P ↦ ∑ j : z, marginalProb P j.1 (a j)) '' 𝓟)),
          {y : Fin m → Bool | restrictVec z y = complVec a}

lemma algHamMaxim_def {m : ℕ} (𝓟 : Set ((Fin m → Bool) → ℝ)) :
    algHamMaxim 𝓟 =
      univ \
        ⋃ i ∈ Finset.Icc 1 m,
          ⋃ (z : Finset (Fin m)) (_ : z.card = i),
            ⋃ (a : z → Bool)
              (_ : ((i : ℝ) / 2) < sInf ((fun P ↦ ∑ j : z, marginalProb P j.1 (a j)) '' 𝓟)),
              {y : Fin m → Bool | restrictVec z y = complVec a} := rfl

/-- Expressing `algHamMaxim 𝓟` directly as the set difference over the finite check index
`algHamMaximChecks m`. -/
theorem algHamMaxim_eq_sdiff_algHamMaximChecks {m : ℕ} (𝓟 : Set ((Fin m → Bool) → ℝ)) :
    algHamMaxim 𝓟 =
      univ \ ⋃ c ∈ algHamMaximChecks m,
        ⋃ (_ : ((c.1.1.card : ℝ) / 2) <
          sInf ((fun P ↦ ∑ j : c.1.1, marginalProb P j.1 (c.2 j)) '' 𝓟)),
          {y : Fin m → Bool | restrictVec c.1.1 y = complVec c.2} := by
  ext y
  rw [algHamMaxim_def, Set.mem_sdiff, Set.mem_sdiff]
  simp only [algHamMaximChecks_def, Finset.mem_univ, iUnion_true, mem_univ, true_and, mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨i, hi, z, rfl, a, hinf, hy⟩
    have hz : z.Nonempty := Finset.card_pos.mp (Finset.mem_Icc.mp hi).1
    exact ⟨⟨⟨z, hz⟩, a⟩, hinf, hy⟩
  · rintro ⟨⟨⟨z, hz⟩, a⟩, hinf, hy⟩
    have hi : z.card ∈ Finset.Icc 1 m :=
      Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hz,
        z.card_le_univ.trans_eq (Fintype.card_fin m)⟩
    exact ⟨z.card, hi, z, rfl, a, hinf, hy⟩

/-- Algorithm 1 returns the exact maximality prediction set
$\hat{\mathbb{Y}}^M_{\ell_H,\mathcal{P}}$ for any nonempty credal set of probability distributions
on $\{0, 1\}^m$. -/
theorem algHamMaxim_eq_maximality {m : ℕ} {𝓟 : Set ((Fin m → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    algHamMaxim 𝓟 = maximality hammingLoss 𝓟 := by
  ext y
  rw [algHamMaxim_def, Set.mem_sdiff, mem_maximality_iff]
  simp only [mem_univ, true_and, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨i, _, z, hcard, a, hinf, hy⟩
    let y₁ : Fin m → Bool := fun j ↦ if hj : j ∈ z then a ⟨j, hj⟩ else y j
    refine ⟨y₁, ?_⟩
    rw [credalDominates_hammingLoss_iff hne hprob z a]
    · simpa [hcard] using hinf
    · ext ⟨j, hj⟩; simp [y₁, hj]
    · exact hy
    · intro j hj; simp [y₁, hj]
  · rintro ⟨y₁, hdom⟩
    let z : Finset (Fin m) := diffIndices y₁ y
    have hz_ne : z.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hy_eq : y₁ = y := by
        ext j
        by_contra hne_j
        have hj : j ∈ z := mem_diffIndices_iff.mpr hne_j
        rw [h_empty] at hj
        exact Finset.notMem_empty j hj
      subst hy_eq
      exact credalDominates_irrefl hammingLoss hne hprob y₁ hdom
    refine ⟨z.card, Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hz_ne, z.card_le_univ.trans_eq
      (Fintype.card_fin m)⟩, z, rfl, restrictVec z y₁, ?_, ?_⟩
    · rw [← credalDominates_hammingLoss_iff hne hprob z (restrictVec z y₁)]
      · exact hdom
      · rfl
      · ext ⟨j, hj⟩
        have hne_j : y₁ j ≠ y j := mem_diffIndices_iff.mp hj
        cases hy₁ : y₁ j <;> cases hy_j : y j <;> simp_all
      · intro j hj
        rw [mem_diffIndices_iff, not_not] at hj
        exact hj
    · ext ⟨j, hj⟩
      have hne_j : y₁ j ≠ y j := mem_diffIndices_iff.mp hj
      cases hy₁ : y₁ j <;> cases hy_j : y j <;> simp_all

/-- Binomial evaluation-count identity: summing $\binom{m}{i} 2^i$ over $i \in \{1, \dots, m\}$
gives $3^m - 1$. -/
theorem sum_choose_mul_two_pow_eq_three_pow_sub_one (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, m.choose i * 2 ^ i) = 3 ^ m - 1 := by
  have hbin : (2 + 1) ^ m = ∑ i ∈ Finset.range (m + 1), 2 ^ i * 1 ^ (m - i) * m.choose i :=
    add_pow 2 1 m
  norm_num at hbin
  have hsplit : (∑ i ∈ Finset.range (m + 1), 2 ^ i * m.choose i) =
      1 + ∑ i ∈ Finset.Icc 1 m, m.choose i * 2 ^ i := by
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, add_right_inj]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  omega

/-- Algorithm 1 performs exactly $3^m - 1$ infimum-expectation checks across all nonempty index
subsets and binary assignments (and thus has $\mathcal{O}(3^m)$ check count). -/
theorem card_algHamMaximChecks (m : ℕ) :
    (algHamMaximChecks m).card = 3 ^ m - 1 ∧
      (algHamMaximChecks m).card ≤ 3 ^ m := by
  have hbij : (algHamMaximChecks m).card =
      (Finset.univ.erase (⊤ : Subcube (Fin m))).card := by
    refine Finset.card_bij
      (fun p _ ↦ ⟨fun j ↦ if hj : j ∈ p.1.1 then some (p.2 ⟨j, hj⟩) else none⟩)
      (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun c hc ↦ ?_)
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      obtain ⟨j₀, hj₀⟩ := p.1.2
      intro htop
      have h := congrArg (fun x : Subcube (Fin m) ↦ x j₀) htop
      simp [hj₀] at h
    · rcases p₁ with ⟨⟨z₁, hz₁⟩, a₁⟩
      rcases p₂ with ⟨⟨z₂, hz₂⟩, a₂⟩
      have hzeq : z₁ = z₂ := by
        ext j
        have hj := congrArg (fun x : Subcube (Fin m) ↦ x j) heq
        dsimp only [Subcube.coe_mk] at hj
        by_cases h1 : j ∈ z₁ <;> by_cases h2 : j ∈ z₂ <;> simp [h1, h2] at hj ⊢
      subst hzeq
      congr 1
      ext ⟨j, hj⟩
      have h := congrArg (fun x : Subcube (Fin m) ↦ x j) heq
      simpa [hj] using h
    · rw [Finset.mem_erase] at hc
      let z : Finset (Fin m) := Finset.univ.filter fun j ↦ (c j).isSome
      have hz : z.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hc.1
        apply Subcube.ext
        intro j
        have hj : j ∉ z := by rw [hemp]; simp
        change c j = none
        cases hcj : c j <;> simp [z, hcj] at hj ⊢
      refine ⟨⟨⟨z, hz⟩, fun j ↦ (c j.1).getD false⟩, Finset.mem_univ _, ?_⟩
      apply Subcube.ext
      intro j
      change (if hj : j ∈ z then some ((c j).getD false) else none) = c j
      cases hcj : c j <;> simp [z, hcj]
  have herase : (Finset.univ.erase (⊤ : Subcube (Fin m))).card =
      Fintype.card (Subcube (Fin m)) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have htot : Fintype.card (Subcube (Fin m)) = 3 ^ m := by
    rw [Fintype.card_congr Subcube.equivPiOptionBool, Fintype.card_pi]
    simp
  rw [hbij, herase, htot]
  exact ⟨rfl, Nat.sub_le _ _⟩

/-- The cardinality of `algHamMaximChecks m` equals the Proposition 3 binomial sum
$\sum_{i=1}^m \binom{m}{i} 2^i$. -/
theorem card_algHamMaximChecks_eq_sum_choose (m : ℕ) :
    (algHamMaximChecks m).card = ∑ i ∈ Finset.Icc 1 m, m.choose i * 2 ^ i := by
  rw [(card_algHamMaximChecks m).1, sum_choose_mul_two_pow_eq_three_pow_sub_one m]

/-- For $m \ge 2$ labels, the $3^m - 1$ checks of Algorithm 1 are strictly fewer than the
$2^m (2^m - 1)$ ordered-pair checks of naive enumeration. -/
theorem card_algHamMaximChecks_lt_naive {m : ℕ} (hm : 2 ≤ m) :
    (algHamMaximChecks m).card < 2 ^ m * (2 ^ m - 1) := by
  rw [(card_algHamMaximChecks m).1]
  have hpow : 3 ^ m + 2 ^ m ≤ 4 ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        3 ^ (2 + (k + 1)) + 2 ^ (2 + (k + 1))
          = 3 * 3 ^ (2 + k) + 2 * 2 ^ (2 + k) := by ring
        _ ≤ 4 * 3 ^ (2 + k) + 4 * 2 ^ (2 + k) := by omega
        _ = 4 * (3 ^ (2 + k) + 2 ^ (2 + k)) := by ring
        _ ≤ 4 * 4 ^ (2 + k) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (2 + (k + 1)) := by ring
  have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by
    rw [← Nat.mul_pow]
  have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
  have hrhs : 2 ^ m * (2 ^ m - 1) = 4 ^ m - 2 ^ m := by
    rw [Nat.mul_sub_left_distrib, mul_one, h4]
  rw [hrhs]
  omega

end Algorithm1

/-- Joint-hypothesis non-vacuity witness for Section 3.1: on `Fin 2 → Bool`, the convex hull of
two distinct probability distributions forms a nonempty convex credal set of valid probability
distributions for which Algorithm 1 (`algHamMaxim`) equals `maximality hammingLoss`, and the
maximality prediction set is nonempty and a strict subset of `univ`. -/
theorem hammingGeneral_nonVacuity :
    ∃ 𝓟 : Set ((Fin 2 → Bool) → ℝ),
      𝓟.Nonempty ∧ Convex ℝ 𝓟 ∧ (∀ P ∈ 𝓟, IsProbDist P) ∧
        algHamMaxim 𝓟 = maximality hammingLoss 𝓟 ∧
        (maximality hammingLoss 𝓟).Nonempty ∧
        maximality hammingLoss 𝓟 ⊂ univ := by
  have eq_fin2_bool : ∀ y : Fin 2 → Bool,
      y = ![false, false] ∨ y = ![false, true] ∨ y = ![true, false] ∨ y = ![true, true] := by
    intro y
    cases h0 : y 0 <;> cases h1 : y 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  have sum_fin2_bool : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ y : Fin 2 → Bool, f y) =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun y ↦ (y 0, y 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq : (∑ y : Fin 2 → Bool, f y) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
      refine Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun y ↦ ?_
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [heq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  let P₁ : (Fin 2 → Bool) → ℝ := fun y ↦
    match y 0, y 1 with
    | true, false => 3 / 5
    | false, false => 2 / 5
    | _, true => 0
  let P₂ : (Fin 2 → Bool) → ℝ := fun y ↦
    match y 0, y 1 with
    | true, true => 7 / 10
    | false, true => 3 / 10
    | _, false => 0
  have hP1 : IsProbDist P₁ := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [P₁]
    · rw [sum_fin2_bool]; norm_num [P₁]
  have hP2 : IsProbDist P₂ := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [P₂]
    · rw [sum_fin2_bool]; norm_num [P₂]
  let 𝓟 : Set ((Fin 2 → Bool) → ℝ) := convexHull ℝ {P₁, P₂}
  have hP1_mem : P₁ ∈ 𝓟 := subset_convexHull ℝ {P₁, P₂} (by simp)
  have hne : 𝓟.Nonempty := ⟨P₁, hP1_mem⟩
  have hconv : Convex ℝ 𝓟 := convex_convexHull ℝ {P₁, P₂}
  have hprob : ∀ P ∈ 𝓟, IsProbDist P := by
    refine convexHull_min
      (show ({P₁, P₂} : Set ((Fin 2 → Bool) → ℝ)) ⊆ {Q | IsProbDist Q} from ?_)
      (fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_)
    · rintro P (rfl | rfl) <;> assumption
    · rw [Set.mem_ofPred_eq, isProbDist_iff] at *
      refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hQ₁.1 y)) (mul_nonneg hb (hQ₂.1 y)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hQ₁.2, hQ₂.2, mul_one, hab]
  have hmarg : ∀ Q : (Fin 2 → Bool) → ℝ,
      marginalProb Q 0 true = Q ![true, false] + Q ![true, true] := by
    intro Q
    rw [marginalProb_def, sum_fin2_bool]
    simp
  have hlow0 : (3 / 5 : ℝ) ≤ lowerMarginalProb 𝓟 0 true := by
    rw [lowerMarginalProb_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    let S : Set ((Fin 2 → Bool) → ℝ) := {Q | (3 / 5 : ℝ) ≤ marginalProb Q 0 true}
    have hsub : ({P₁, P₂} : Set ((Fin 2 → Bool) → ℝ)) ⊆ S := by
      rintro Q (rfl | rfl)
      · change (3 / 5 : ℝ) ≤ marginalProb P₁ 0 true
        rw [hmarg P₁]
        norm_num [P₁]
      · change (3 / 5 : ℝ) ≤ marginalProb P₂ 0 true
        rw [hmarg P₂]
        norm_num [P₂]
    have hconvS : Convex ℝ S := by
      intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
      change (3 / 5 : ℝ) ≤ marginalProb (a • Q₁ + b • Q₂) 0 true
      change (3 / 5 : ℝ) ≤ marginalProb Q₁ 0 true at hQ₁
      change (3 / 5 : ℝ) ≤ marginalProb Q₂ 0 true at hQ₂
      rw [hmarg] at hQ₁ hQ₂ ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    exact convexHull_min hsub hconvS hP
  have hmax_ne : (maximality hammingLoss 𝓟).Nonempty :=
    ⟨preciseHammingPred P₁, eAdmissible_subset_maximality hammingLoss hprob
      (optimalPredictions_subset_eAdmissible hammingLoss hP1_mem
        (preciseHammingPred_mem_optimalPredictions hP1))⟩
  have hmax_ssub : maximality hammingLoss 𝓟 ⊂ univ := by
    refine ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ ?_⟩
    have hmem : (![false, false] : Fin 2 → Bool) ∈ maximality hammingLoss 𝓟 := by
      rw [heq]; trivial
    have hver : (![false, false] : Fin 2 → Bool) ∈ (marginalOuterApprox 𝓟).verts :=
      maximality_hammingLoss_subset_marginalOuterApprox hne hprob hmem
    have hle : lowerMarginalProb 𝓟 0 true ≤ 1 / 2 :=
      ((mem_verts_marginalOuterApprox_iff hne hprob).mp hver).1 0 rfl
    linarith
  exact ⟨𝓟, hne, hconv, hprob, algHamMaxim_eq_maximality hne hprob, hmax_ne, hmax_ssub⟩

end Papers.arxiv_2205_00662
