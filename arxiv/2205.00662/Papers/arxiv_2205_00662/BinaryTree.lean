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

public import Papers.arxiv_2205_00662.BinaryTreeDefs
public import Papers.arxiv_2205_00662.HammingGeneral
public import Papers.arxiv_2205_00662.ZeroOneLoss

import Mathlib.Data.Fin.VecNotation

/-!
# Imprecise Probabilistic Binary Trees, Iterated Lower Expectations, and Examples

This module builds on `Papers.«arxiv-2205.00662».BinaryTreeDefs` to formalize partial-Hamming
and marginal evaluations on imprecise probabilistic binary trees, the general iterated lower
expectation operator via conditional credal sets (`\label{eq:recinfexp}` vs.
`\label{eq:glob_lower_ex}` and Footnote 6 of `ML_BR_optimal.tex`), and the concrete
two-label probability-tree examples of `arXiv:2205.00662v1` under standard Lean axioms.

## Main declarations

- `ImpreciseBinaryTree.lowerExp_toCredal_partialHammingLoss`,
  `ImpreciseBinaryTree.lowerMarginalProb_toCredal_eq_treeLowerExp`: backward-recursive evaluation of
  partial-Hamming lower expectations and coordinate lower marginal probabilities on valid trees.
- `condCredal`, `condCredal_nonempty`, `isProbDist_of_mem_condCredal`, `iteratedLowerExp`,
  `iteratedLowerExp_le_lowerExp`, `iteratedLowerExp_toCredal_eq_treeLowerExp`,
  `lowerExp_toCredal_eq_iteratedLowerExp`, `exists_iteratedLowerExp_lt_lowerExp`: conditional
  credal sets, general iterated lower expectations, the inequality
  $\underline{\mathbb{E}}_{Y_1}[\dots \underline{\mathbb{E}}_{Y_m}[g(\bm{Y}) \mid Y_1, \dots,
  Y_{m-1}] \dots] \le \underline{\mathbb{E}}_{\mathcal{P}}[g]$ with strict separation on general
  convex credal sets, and exact equality with `treeLowerExp` on imprecise binary probability trees.
- `example1Tree`, `example3Tree`, `maximality_hammingLoss_example3Tree`,
  `algHamMaxim_example3Tree`, `credalDominates_example3Tree_checks`,
  `marginalOuterApprox_example3Tree`, `example5Tree`,
  `lowerExp_example5Tree_partialHammingLoss`, `lowerExp_example5Tree_figCost`,
  `lowerExp_example5Tree_branches`, `not_credalDominates_example5Tree`: concrete two-label
  probability trees and exact marginal, zero-one, and Hamming inferences.

## Source correspondence

- `ML_BR_optimal.tex`, `\label{fig:egprecisetr}`, `\label{exm:expe_inf_illu}`,
  `\label{fig:egprecisetrloss}`, `\label{fig:egIprecisetrloss}` (lines 170–180, 273–289;
  `eg_precise_tree.tex`, `eg_prob_loss_tree.tex`, `eg_Iprob_loss_tree.tex`):
  `example1Tree`, `example1Tree_valid`, `marginalProb_example1Tree`,
  `expectedLoss_zeroOneLoss_sub_example1Tree`, `example3Tree`, `example3Tree_valid`,
  `convex_example3Tree`, `lowerExp_example3Tree_zeroOneLoss_sub`,
  `credalDominates_zeroOneLoss_example3Tree`.
- `ML_BR_optimal.tex`, `\label{exa:notpartialY}`, `\label{rem:imp_prec_loss}` (lines 457–491):
  `lowerExp_example3Tree_partialHamming_checks`, `credalDominates_hammingLoss_example3Tree`,
  `maximality_hammingLoss_example3Tree`, `algHamMaxim_example3Tree`,
  `credalDominates_example3Tree_checks`,
  `maximality_hammingLoss_example3Tree_not_mem_partialVectorSets`,
  `marginalOuterApprox_example3Tree`,
  `maximality_hammingLoss_ssubset_marginalOuterApprox_example3Tree`.
- `ML_BR_optimal.tex`, `\label{sec:inferencemultilabel}`, `\label{eq:glob_lower_ex}`,
  `\label{eq:recinfexp}` (lines 537–578):
  `ImpreciseBinaryTree.lowerExp_toCredal_partialHammingLoss`,
  `ImpreciseBinaryTree.lowerMarginalProb_toCredal_eq_treeLowerExp`, `condCredal`,
  `condCredal_nonempty`, `isProbDist_of_mem_condCredal`, `iteratedLowerExp`,
  `iteratedLowerExp_le_lowerExp`, `iteratedLowerExp_toCredal_eq_treeLowerExp`,
  `lowerExp_toCredal_eq_iteratedLowerExp`, `exists_iteratedLowerExp_lt_lowerExp`.
- `ML_BR_optimal.tex`, `\label{exa:recinfexp}`, `\label{fig:eginfexpectation}` (lines 562–575;
  `eg_infimum_expectation.tex`): `example5Tree`, `example5Tree_valid`,
  `lowerExp_example5Tree_partialHammingLoss`, `lowerExp_example5Tree_partialHammingLoss_ne`,
  `lowerExp_example5Tree_figCost`, `lowerExp_example5Tree_branches`,
  `not_credalDominates_example5Tree`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

namespace ImpreciseBinaryTree

/-- Backward-recursive evaluation of both the partial-Hamming lower expectation
$\underline{\mathbb{E}}_{\mathcal{P}}[\ell_H^*(\overline{\bm{a}}_{\mathcal{I}}, \cdot)]$ and the
infimum summed coordinate marginals $\inf_{P \in \mathcal{P}} \sum_{i \in \mathcal{I}} P(Y_i =
a_i)$ over an imprecise binary probability tree. -/
theorem lowerExp_toCredal_partialHammingLoss {m : ℕ} {T : ImpreciseBinaryTree m} (hT : T.Valid)
    (I : Finset (Fin m)) (a : I → Bool) :
    lowerExp T.toCredal (partialHammingLoss I (complVec a)) =
      T.treeLowerExp (partialHammingLoss I (complVec a)) ∧
      sInf ((fun P ↦ ∑ i : I, marginalProb P i.1 (a i)) '' T.toCredal) =
        T.treeLowerExp (partialHammingLoss I (complVec a)) := by
  have h := lowerExp_toCredal_eq_treeLowerExp hT (partialHammingLoss I (complVec a))
  exact ⟨h, (sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss T.toCredal I a).trans h⟩

/-- On a valid imprecise binary probability tree, the lower marginal probability
$\underline{P}(Y_i = b)$ equals `T.treeLowerExp` applied to the indicator function
$\mathbf{1}_{y_i = b}$. -/
theorem lowerMarginalProb_toCredal_eq_treeLowerExp {m : ℕ} {T : ImpreciseBinaryTree m}
    (hT : T.Valid) (i : Fin m) (b : Bool) :
    lowerMarginalProb T.toCredal i b = T.treeLowerExp (fun y ↦ if y i = b then 1 else 0) := by
  have hpoint : (fun P : (Fin m → Bool) → ℝ ↦ marginalProb P i b) =
      fun P : (Fin m → Bool) → ℝ ↦ ∑ y : Fin m → Bool, P y * (if y i = b then 1 else 0) := by
    ext P; rw [marginalProb_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [lowerMarginalProb_def, hpoint, ← lowerExp_def, lowerExp_toCredal_eq_treeLowerExp hT]

end ImpreciseBinaryTree

/-! ### Iterated lower expectations vs. global lower expectations -/

/-- Conditional credal set $\mathcal{P}_{\mid Y_1 = b}$ on `Fin m → Bool` obtained by conditioning
each distribution $P \in \mathcal{P}$ with positive marginal $P(Y_1 = b) > 0$ on $Y_1 = b$. When
every $P \in \mathcal{P}$ assigns zero mass to $Y_1 = b$, `condCredal 𝓟 b` defaults to the
singleton point mass at the all-`false` vector. -/
noncomputable def condCredal {m : ℕ} (𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)) (b : Bool) :
    Set ((Fin m → Bool) → ℝ) := by
  classical
  exact if ∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z) then
    {Q | ∃ P ∈ 𝓟, (0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) ∧ Q = condTail P b}
  else
    {fun z ↦ if z = fun _ ↦ false then 1 else 0}

private lemma condCredal_of_exists {m : ℕ} {𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)} {b : Bool}
    (h : ∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) :
    condCredal 𝓟 b =
      {Q | ∃ P ∈ 𝓟, (0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) ∧ Q = condTail P b} := by
  classical
  have h' : (∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) ↔ True := iff_true_intro h
  simp only [condCredal, h', ite_true]

private lemma condCredal_of_not_exists {m : ℕ} {𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)} {b : Bool}
    (h : ¬ ∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) :
    condCredal 𝓟 b = {fun z ↦ if z = fun _ ↦ false then 1 else 0} := by
  classical
  have h' : (∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)) ↔ False := iff_false_intro h
  simp only [condCredal, h', ite_false]

/-- For every credal set `𝓟` and coordinate value `b : Bool`, the conditional credal set
`condCredal 𝓟 b` is nonempty. -/
theorem condCredal_nonempty {m : ℕ} (𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)) (b : Bool) :
    (condCredal 𝓟 b).Nonempty := by
  by_cases h : ∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)
  · rw [condCredal_of_exists h]
    obtain ⟨P, hP, hpos⟩ := h
    exact ⟨condTail P b, P, hP, hpos, rfl⟩
  · rw [condCredal_of_not_exists h]
    exact ⟨fun z ↦ if z = fun _ ↦ false then 1 else 0, rfl⟩

/-- Every distribution in `condCredal 𝓟 b` is a valid probability mass function on
`Fin m → Bool` whenever every distribution in `𝓟` is a valid probability mass function. -/
theorem isProbDist_of_mem_condCredal {m : ℕ} {𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)}
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (b : Bool) :
    ∀ Q ∈ condCredal 𝓟 b, IsProbDist Q := by
  intro Q hQ
  by_cases h : ∃ P ∈ 𝓟, 0 < ∑ z : Fin m → Bool, P (Fin.cons b z)
  · rw [condCredal_of_exists h] at hQ
    rcases hQ with ⟨P, hP, _, rfl⟩
    exact isProbDist_condTail (hprob P hP) b
  · rw [condCredal_of_not_exists h, mem_singleton_iff] at hQ
    subst hQ
    exact isProbDist_ite_eq (fun _ ↦ false)

/-- Iterated lower expectation (Eq. (16), `\label{eq:recinfexp}`):
$\underline{\mathbb{E}}_{Y_1}[\underline{\mathbb{E}}_{Y_2}[\dots
\underline{\mathbb{E}}_{Y_m}[g(\bm{Y}) \mid Y_1, \dots, Y_{m-1}] \dots]]$ computed by backward
conditioning along the Boolean label chain. -/
noncomputable def iteratedLowerExp :
    {m : ℕ} → Set ((Fin m → Bool) → ℝ) → ((Fin m → Bool) → ℝ) → ℝ
  | 0, _, g => g Fin.elim0
  | _ + 1, 𝓟, g =>
      let v₁ : ℝ := iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z))
      let v₀ : ℝ := iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z))
      sInf ((fun P ↦
        (∑ z, P (Fin.cons true z)) * v₁ +
          (∑ z, P (Fin.cons false z)) * v₀) '' 𝓟)

@[simp]
lemma iteratedLowerExp_zero (𝓟 : Set ((Fin 0 → Bool) → ℝ)) (g : (Fin 0 → Bool) → ℝ) :
    iteratedLowerExp 𝓟 g = g Fin.elim0 := rfl

@[simp]
lemma iteratedLowerExp_succ {m : ℕ} (𝓟 : Set ((Fin (m + 1) → Bool) → ℝ))
    (g : (Fin (m + 1) → Bool) → ℝ) :
    iteratedLowerExp 𝓟 g =
      let v₁ : ℝ := iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z))
      let v₀ : ℝ := iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z))
      sInf ((fun P ↦
        (∑ z, P (Fin.cons true z)) * v₁ +
          (∑ z, P (Fin.cons false z)) * v₀) '' 𝓟) := rfl

private lemma bddBelow_iteratedLowerExp_image {m : ℕ}
    {𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)} (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    (v₁ v₀ : ℝ) :
    BddBelow ((fun P : (Fin (m + 1) → Bool) → ℝ ↦
      (∑ z, P (Fin.cons true z)) * v₁ +
        (∑ z, P (Fin.cons false z)) * v₀) '' 𝓟) := by
  refine ⟨-(|v₁| + |v₀|), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hPdist := hprob P hP
  have ht0 : 0 ≤ ∑ z : Fin m → Bool, P (Fin.cons true z) :=
    Finset.sum_nonneg fun z _ ↦ hPdist.nonneg _
  have hf0 : 0 ≤ ∑ z : Fin m → Bool, P (Fin.cons false z) :=
    Finset.sum_nonneg fun z _ ↦ hPdist.nonneg _
  have hsum : (∑ z : Fin m → Bool, P (Fin.cons true z)) +
      (∑ z : Fin m → Bool, P (Fin.cons false z)) = 1 := by
    rw [← ImpreciseBinaryTree.sum_finSucc_bool]
    exact hPdist.sum_eq_one
  have ht1 : (∑ z : Fin m → Bool, P (Fin.cons true z)) ≤ 1 := by linarith
  have hf1 : (∑ z : Fin m → Bool, P (Fin.cons false z)) ≤ 1 := by linarith
  have h1 : -|v₁| ≤ (∑ z : Fin m → Bool, P (Fin.cons true z)) * v₁ := by
    nlinarith [neg_abs_le v₁, abs_nonneg v₁]
  have h0 : -|v₀| ≤ (∑ z : Fin m → Bool, P (Fin.cons false z)) * v₀ := by
    nlinarith [neg_abs_le v₀, abs_nonneg v₀]
  linarith

private lemma marginal_mul_iteratedLowerExp_condCredal_le {m : ℕ}
    (ih : ∀ {𝓟' : Set ((Fin m → Bool) → ℝ)}, 𝓟'.Nonempty → (∀ Q ∈ 𝓟', IsProbDist Q) →
      ∀ g' : (Fin m → Bool) → ℝ, iteratedLowerExp 𝓟' g' ≤ lowerExp 𝓟' g')
    {𝓟 : Set ((Fin (m + 1) → Bool) → ℝ)} (hprob : ∀ Q ∈ 𝓟, IsProbDist Q)
    {P : (Fin (m + 1) → Bool) → ℝ} (hP : P ∈ 𝓟) (b : Bool)
    (g : (Fin (m + 1) → Bool) → ℝ) :
    (∑ z : Fin m → Bool, P (Fin.cons b z)) *
        iteratedLowerExp (condCredal 𝓟 b) (fun z ↦ g (Fin.cons b z)) ≤
      ∑ z : Fin m → Bool, P (Fin.cons b z) * g (Fin.cons b z) := by
  have hPdist := hprob P hP
  set pb : ℝ := ∑ z : Fin m → Bool, P (Fin.cons b z)
  have hpb_nonneg : 0 ≤ pb := Finset.sum_nonneg fun z _ ↦ hPdist.nonneg _
  by_cases hpb : 0 < pb
  · have hmem : condTail P b ∈ condCredal 𝓟 b := by
      rw [condCredal_of_exists ⟨P, hP, hpb⟩]
      exact ⟨P, hP, hpb, rfl⟩
    have hprob_b := isProbDist_of_mem_condCredal hprob b
    have h1 := ih (condCredal_nonempty 𝓟 b) hprob_b (fun z ↦ g (Fin.cons b z))
    have h2 := lowerExp_le_of_mem hprob_b hmem (fun z ↦ g (Fin.cons b z))
    have h3 : pb * (∑ z : Fin m → Bool, condTail P b z * g (Fin.cons b z)) =
        ∑ z : Fin m → Bool, P (Fin.cons b z) * g (Fin.cons b z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [condTail_apply]
      have hne0 : (∑ z' : Fin m → Bool, P (Fin.cons b z')) ≠ 0 := hpb.ne'
      simp only [hne0, ↓reduceIte]
      change pb * (P (Fin.cons b z) / pb * g (Fin.cons b z)) = _
      rw [← mul_assoc, mul_div_cancel₀ _ hpb.ne']
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hpb_nonneg).trans_eq h3
  · have hpb0 : pb = 0 := le_antisymm (not_lt.mp hpb) hpb_nonneg
    have hzero : ∀ z ∈ (Finset.univ : Finset (Fin m → Bool)), P (Fin.cons b z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hPdist.nonneg _).mp hpb0
    have hrhs : (∑ z : Fin m → Bool, P (Fin.cons b z) * g (Fin.cons b z)) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by rw [hzero z hz, zero_mul]
    rw [hpb0, zero_mul, hrhs]

/-- Inequality between iterated lower expectation and global lower expectation (Footnote 6,
`ML_BR_optimal.tex:550`): for any nonempty credal set `𝓟` of probability distributions,
$\underline{\mathbb{E}}_{Y_1}[\dots \underline{\mathbb{E}}_{Y_m}[g(\bm{Y}) \mid Y_1, \dots,
Y_{m-1}] \dots] \le \underline{\mathbb{E}}_{\mathcal{P}}[g]$. -/
theorem iteratedLowerExp_le_lowerExp {m : ℕ} {𝓟 : Set ((Fin m → Bool) → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (g : (Fin m → Bool) → ℝ) :
    iteratedLowerExp 𝓟 g ≤ lowerExp 𝓟 g := by
  induction m with
  | zero =>
    rw [iteratedLowerExp_zero, lowerExp_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [ImpreciseBinaryTree.sum_fin0_bool]
    have h1 : P Fin.elim0 = 1 := by
      have hsum := (hprob P hP).sum_eq_one
      rwa [ImpreciseBinaryTree.sum_fin0_bool] at hsum
    rw [h1, one_mul]
  | succ m ih =>
    rw [iteratedLowerExp_succ, lowerExp_def]
    dsimp only
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have hle : sInf ((fun Q : (Fin (m + 1) → Bool) → ℝ ↦
        (∑ z, Q (Fin.cons true z)) *
          iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z)) +
        (∑ z, Q (Fin.cons false z)) *
          iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z))) '' 𝓟) ≤
        (∑ z, P (Fin.cons true z)) *
          iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z)) +
        (∑ z, P (Fin.cons false z)) *
          iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z)) :=
      csInf_le (bddBelow_iteratedLowerExp_image hprob _ _) ⟨P, hP, rfl⟩
    refine hle.trans ?_
    rw [ImpreciseBinaryTree.sum_finSucc_bool]
    exact add_le_add
      (marginal_mul_iteratedLowerExp_condCredal_le ih hprob hP true g)
      (marginal_mul_iteratedLowerExp_condCredal_le ih hprob hP false g)

private lemma sum_cons_true_branch {m : ℕ} {p : ℝ} {P₀ P₁ : (Fin m → Bool) → ℝ}
    (hP₁ : IsProbDist P₁) {P : (Fin (m + 1) → Bool) → ℝ}
    (hPy : ∀ y : Fin (m + 1) → Bool,
      P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)) :
    (∑ z : Fin m → Bool, P (Fin.cons true z)) = p := by
  have hcongr : (∑ z : Fin m → Bool, P (Fin.cons true z)) = ∑ z : Fin m → Bool, p * P₁ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hPy (Fin.cons true z)]
    simp
  rw [hcongr, ← Finset.mul_sum, hP₁.sum_eq_one, mul_one]

private lemma sum_cons_false_branch {m : ℕ} {p : ℝ} {P₀ P₁ : (Fin m → Bool) → ℝ}
    (hP₀ : IsProbDist P₀) {P : (Fin (m + 1) → Bool) → ℝ}
    (hPy : ∀ y : Fin (m + 1) → Bool,
      P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)) :
    (∑ z : Fin m → Bool, P (Fin.cons false z)) = 1 - p := by
  have hcongr : (∑ z : Fin m → Bool, P (Fin.cons false z)) =
      ∑ z : Fin m → Bool, (1 - p) * P₀ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hPy (Fin.cons false z)]
    simp
  rw [hcongr, ← Finset.mul_sum, hP₀.sum_eq_one, mul_one]

private lemma condTail_true_branch {m : ℕ} {p : ℝ} (hp : 0 < p) {P₀ P₁ : (Fin m → Bool) → ℝ}
    (hP₁ : IsProbDist P₁) {P : (Fin (m + 1) → Bool) → ℝ}
    (hPy : ∀ y : Fin (m + 1) → Bool,
      P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)) :
    condTail P true = P₁ := by
  have hsum : (∑ z : Fin m → Bool, P (Fin.cons true z)) = p := sum_cons_true_branch hP₁ hPy
  ext z
  rw [condTail_apply]
  have hne0 : (∑ z' : Fin m → Bool, P (Fin.cons true z')) ≠ 0 := hsum ▸ hp.ne'
  simp only [hne0, ↓reduceIte]
  rw [hsum, hPy (Fin.cons true z)]
  simp [hp.ne']

private lemma condTail_false_branch {m : ℕ} {p : ℝ} (hp : p < 1) {P₀ P₁ : (Fin m → Bool) → ℝ}
    (hP₀ : IsProbDist P₀) {P : (Fin (m + 1) → Bool) → ℝ}
    (hPy : ∀ y : Fin (m + 1) → Bool,
      P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)) :
    condTail P false = P₀ := by
  have hsum : (∑ z : Fin m → Bool, P (Fin.cons false z)) = 1 - p := sum_cons_false_branch hP₀ hPy
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne'
  ext z
  rw [condTail_apply]
  have hne0 : (∑ z' : Fin m → Bool, P (Fin.cons false z')) ≠ 0 := hsum ▸ h1p
  simp only [hne0, ↓reduceIte]
  rw [hsum, hPy (Fin.cons false z)]
  simp [h1p]

private lemma condCredal_branch_true {m : ℕ} {pLow pHigh : ℝ} (hLH : pLow ≤ pHigh)
    (hpHigh : 0 < pHigh) {left right : ImpreciseBinaryTree m}
    (hT₀ : left.Valid) (hT₁ : right.Valid) :
    condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal true =
      right.toCredal := by
  obtain ⟨P₀_wit, hP₀_wit⟩ := left.toCredal_nonempty hT₀
  obtain ⟨P₁_wit, hP₁_wit⟩ := right.toCredal_nonempty hT₁
  let P_wit : (Fin (m + 1) → Bool) → ℝ :=
    fun y ↦ if y 0 then pHigh * P₁_wit (Fin.tail y) else (1 - pHigh) * P₀_wit (Fin.tail y)
  have hP_wit_mem : P_wit ∈ (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal :=
    ⟨pHigh, right_mem_Icc.mpr hLH, P₀_wit, hP₀_wit, P₁_wit, hP₁_wit, fun _ ↦ rfl⟩
  have hP_wit_sum : (∑ z : Fin m → Bool, P_wit (Fin.cons true z)) = pHigh :=
    sum_cons_true_branch (right.isProbDist_of_mem_toCredal hT₁ hP₁_wit) (fun _ ↦ rfl)
  rw [condCredal_of_exists ⟨P_wit, hP_wit_mem, hP_wit_sum ▸ hpHigh⟩]
  ext Q
  simp only [Set.mem_ofPred_eq, ImpreciseBinaryTree.mem_toCredal_branch_iff]
  constructor
  · rintro ⟨P, ⟨p, _, P₀, _, P₁, hP₁, hPy⟩, hpos, rfl⟩
    have hp : 0 < p := by
      rwa [sum_cons_true_branch (right.isProbDist_of_mem_toCredal hT₁ hP₁) hPy] at hpos
    rwa [condTail_true_branch hp (right.isProbDist_of_mem_toCredal hT₁ hP₁) hPy]
  · intro hQ
    let P : (Fin (m + 1) → Bool) → ℝ :=
      fun y ↦ if y 0 then pHigh * Q (Fin.tail y) else (1 - pHigh) * P₀_wit (Fin.tail y)
    have hQdist := right.isProbDist_of_mem_toCredal hT₁ hQ
    refine ⟨P, ⟨pHigh, right_mem_Icc.mpr hLH, P₀_wit, hP₀_wit, Q, hQ, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rw [sum_cons_true_branch hQdist (fun _ ↦ rfl)]
      exact hpHigh
    · exact (condTail_true_branch hpHigh hQdist (fun _ ↦ rfl)).symm

private lemma condCredal_branch_false {m : ℕ} {pLow pHigh : ℝ} (hLH : pLow ≤ pHigh)
    (hpLow : pLow < 1) {left right : ImpreciseBinaryTree m}
    (hT₀ : left.Valid) (hT₁ : right.Valid) :
    condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal false =
      left.toCredal := by
  obtain ⟨P₀_wit, hP₀_wit⟩ := left.toCredal_nonempty hT₀
  obtain ⟨P₁_wit, hP₁_wit⟩ := right.toCredal_nonempty hT₁
  let P_wit : (Fin (m + 1) → Bool) → ℝ :=
    fun y ↦ if y 0 then pLow * P₁_wit (Fin.tail y) else (1 - pLow) * P₀_wit (Fin.tail y)
  have hP_wit_mem : P_wit ∈ (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal :=
    ⟨pLow, left_mem_Icc.mpr hLH, P₀_wit, hP₀_wit, P₁_wit, hP₁_wit, fun _ ↦ rfl⟩
  have hP_wit_sum : (∑ z : Fin m → Bool, P_wit (Fin.cons false z)) = 1 - pLow :=
    sum_cons_false_branch (left.isProbDist_of_mem_toCredal hT₀ hP₀_wit) (fun _ ↦ rfl)
  rw [condCredal_of_exists ⟨P_wit, hP_wit_mem, hP_wit_sum ▸ sub_pos.mpr hpLow⟩]
  ext Q
  simp only [Set.mem_ofPred_eq, ImpreciseBinaryTree.mem_toCredal_branch_iff]
  constructor
  · rintro ⟨P, ⟨p, _, P₀, hP₀, P₁, _, hPy⟩, hpos, rfl⟩
    have hp : p < 1 := by
      have h1p : 0 < 1 - p := by
        rwa [sum_cons_false_branch (left.isProbDist_of_mem_toCredal hT₀ hP₀) hPy] at hpos
      linarith
    rwa [condTail_false_branch hp (left.isProbDist_of_mem_toCredal hT₀ hP₀) hPy]
  · intro hQ
    let P : (Fin (m + 1) → Bool) → ℝ :=
      fun y ↦ if y 0 then pLow * P₁_wit (Fin.tail y) else (1 - pLow) * Q (Fin.tail y)
    have hQdist := left.isProbDist_of_mem_toCredal hT₀ hQ
    refine ⟨P, ⟨pLow, left_mem_Icc.mpr hLH, Q, hQ, P₁_wit, hP₁_wit, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rw [sum_cons_false_branch hQdist (fun _ ↦ rfl)]
      exact sub_pos.mpr hpLow
    · exact (condTail_false_branch hpLow hQdist (fun _ ↦ rfl)).symm

/-- Exactness of iterated lower expectations on imprecise binary probability trees (Eq. (16),
`\label{eq:recinfexp}`): for every valid tree `T` and payoff `g`, the recursively conditioned
iterated lower expectation `iteratedLowerExp T.toCredal g` coincides with `T.treeLowerExp g`. -/
theorem iteratedLowerExp_toCredal_eq_treeLowerExp {m : ℕ} {T : ImpreciseBinaryTree m}
    (hT : T.Valid) (g : (Fin m → Bool) → ℝ) :
    iteratedLowerExp T.toCredal g = T.treeLowerExp g := by
  induction T with
  | leaf =>
    rw [iteratedLowerExp_zero, ImpreciseBinaryTree.treeLowerExp_leaf]
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨hp0, hLH, hp1, hT₀, hT₁⟩
    rw [iteratedLowerExp_succ, ImpreciseBinaryTree.treeLowerExp_branch]
    dsimp only
    let g₁ : (Fin _ → Bool) → ℝ := fun z ↦ g (Fin.cons true z)
    let g₀ : (Fin _ → Bool) → ℝ := fun z ↦ g (Fin.cons false z)
    let v₁ : ℝ := iteratedLowerExp
      (condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal true) g₁
    let v₀ : ℝ := iteratedLowerExp
      (condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal false) g₀
    let w₁ : ℝ := right.treeLowerExp g₁
    let w₀ : ℝ := left.treeLowerExp g₀
    have hv₁ : ∀ p ∈ Icc pLow pHigh, p * v₁ = p * w₁ := by
      intro p hp
      rcases eq_or_lt_of_le (hp0.trans hLH) with hpHigh0 | hpHigh_pos
      · have hp0' : p = 0 := by linarith [hp.1, hp.2]
        rw [hp0', zero_mul, zero_mul]
      · have hcc : condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal true =
            right.toCredal := condCredal_branch_true hLH hpHigh_pos hT₀ hT₁
        have hv1_eq : v₁ = w₁ := by
          dsimp only [v₁, w₁]
          rw [hcc]
          exact ih₁ hT₁ g₁
        rw [hv1_eq]
    have hv₀ : ∀ p ∈ Icc pLow pHigh, (1 - p) * v₀ = (1 - p) * w₀ := by
      intro p hp
      rcases eq_or_lt_of_le (hLH.trans hp1) with hpLow1 | hpLow_lt
      · have hp1' : p = 1 := by linarith [hp.1, hp.2]
        rw [hp1', sub_self, zero_mul, zero_mul]
      · have hcc : condCredal (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal false =
            left.toCredal := condCredal_branch_false hLH hpLow_lt hT₀ hT₁
        have hv0_eq : v₀ = w₀ := by
          dsimp only [v₀, w₀]
          rw [hcc]
          exact ih₀ hT₀ g₀
        rw [hv0_eq]
    have himg : ((fun P : (Fin (_ + 1) → Bool) → ℝ ↦
        (∑ z, P (Fin.cons true z)) * v₁ + (∑ z, P (Fin.cons false z)) * v₀) ''
          (ImpreciseBinaryTree.branch pLow pHigh left right).toCredal) =
        ((fun p : ℝ ↦ p * w₁ + (1 - p) * w₀) '' Icc pLow pHigh) := by
      ext r
      simp only [mem_image, ImpreciseBinaryTree.mem_toCredal_branch_iff]
      constructor
      · rintro ⟨P, ⟨p, hp, P₀, hP₀, P₁, hP₁, hPy⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [sum_cons_true_branch (right.isProbDist_of_mem_toCredal hT₁ hP₁) hPy,
          sum_cons_false_branch (left.isProbDist_of_mem_toCredal hT₀ hP₀) hPy,
          hv₁ p hp, hv₀ p hp]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨P₀, hP₀⟩ := left.toCredal_nonempty hT₀
        obtain ⟨P₁, hP₁⟩ := right.toCredal_nonempty hT₁
        let P : (Fin (_ + 1) → Bool) → ℝ :=
          fun y ↦ if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)
        refine ⟨P, ⟨p, hp, P₀, hP₀, P₁, hP₁, fun _ ↦ rfl⟩, ?_⟩
        rw [sum_cons_true_branch (right.isProbDist_of_mem_toCredal hT₁ hP₁) (fun _ ↦ rfl),
          sum_cons_false_branch (left.isProbDist_of_mem_toCredal hT₀ hP₀) (fun _ ↦ rfl),
          hv₁ p hp, hv₀ p hp]
    rw [himg, ImpreciseBinaryTree.sInf_affine_Icc hLH w₀ w₁]

/-- On any valid imprecise binary probability tree, the global lower expectation
$\underline{\mathbb{E}}_{\mathcal{P}}[g]$ equals the iterated lower expectation
`iteratedLowerExp T.toCredal g`. -/
theorem lowerExp_toCredal_eq_iteratedLowerExp {m : ℕ} {T : ImpreciseBinaryTree m}
    (hT : T.Valid) (g : (Fin m → Bool) → ℝ) :
    lowerExp T.toCredal g = iteratedLowerExp T.toCredal g :=
  (T.lowerExp_toCredal_eq_treeLowerExp hT g).trans
    (iteratedLowerExp_toCredal_eq_treeLowerExp hT g).symm

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ z : Fin 1 → Bool, f z) = f ![false] + f ![true] := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun z ↦ z 0
      invFun := fun b ↦ ![b]
      left_inv := fun z ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have heq : (∑ z : Fin 1 → Bool, f z) = ∑ b : Bool, f ![b] := by
    refine Fintype.sum_equiv e f (fun b ↦ f ![b]) fun z ↦ ?_
    congr 1; ext i; fin_cases i; rfl
  rw [heq, Fintype.sum_bool]
  ring

private lemma cons2_eq_vec (b₀ b₁ : Bool) (z : Fin 0 → Bool) :
    Fin.cons b₀ (Fin.cons b₁ z) = ![b₀, b₁] := by
  ext i; fin_cases i <;> rfl

private lemma eq_fin2_bool (y : Fin 2 → Bool) :
    y = ![false, false] ∨ y = ![false, true] ∨ y = ![true, false] ∨ y = ![true, true] := by
  cases h0 : y 0 <;> cases h1 : y 1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ y : Fin 2 → Bool, f y) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : (∑ y : Fin 2 → Bool, f y) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun y ↦ ?_
    congr 1; ext i; fin_cases i <;> rfl
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

private lemma partialHammingLoss_singleton_eq {m : ℕ} (i : Fin m) (b : Bool) :
    partialHammingLoss {i} (fun _ ↦ b) = fun y : Fin m → Bool ↦ if b ≠ y i then 1 else 0 := by
  ext y
  rw [partialHammingLoss_def]
  have huniv :
      (Finset.univ : Finset ({i} : Finset (Fin m))) = {⟨i, Finset.mem_singleton_self i⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
    exact Finset.mem_singleton.mp hj
  rw [huniv, Finset.sum_singleton]

/-- Strict inequality between iterated and global lower expectations on a general convex credal
set (Footnote 6, `ML_BR_optimal.tex:550`): on the convex hull of the uniform diagonal and
anti-diagonal distributions over $\{0, 1\}^2$, the global lower expectation of
$\ell_H^*(\overline{a}_{\{2\}}, \cdot)$ is $1 / 2$, whereas the iterated lower expectation is $0$.
-/
theorem exists_iteratedLowerExp_lt_lowerExp :
    ∃ (𝓟 : Set ((Fin 2 → Bool) → ℝ)) (g : (Fin 2 → Bool) → ℝ),
      𝓟.Nonempty ∧ Convex ℝ 𝓟 ∧ (∀ P ∈ 𝓟, IsProbDist P) ∧
        iteratedLowerExp 𝓟 g < lowerExp 𝓟 g := by
  let P₁ : (Fin 2 → Bool) → ℝ := fun y ↦ if y 0 = y 1 then 1 / 2 else 0
  let P₂ : (Fin 2 → Bool) → ℝ := fun y ↦ if y 0 ≠ y 1 then 1 / 2 else 0
  let 𝓟 : Set ((Fin 2 → Bool) → ℝ) := convexHull ℝ {P₁, P₂}
  let g : (Fin 2 → Bool) → ℝ := partialHammingLoss {1} (fun _ ↦ false)
  have hP1 : IsProbDist P₁ := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [P₁]
    · rw [sum_fin2_bool]; norm_num [P₁]
  have hP2 : IsProbDist P₂ := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool y with rfl | rfl | rfl | rfl <;> norm_num [P₂]
    · rw [sum_fin2_bool]; norm_num [P₂]
  have hP1_mem : P₁ ∈ 𝓟 := subset_convexHull ℝ {P₁, P₂} (by simp)
  have hP2_mem : P₂ ∈ 𝓟 := subset_convexHull ℝ {P₁, P₂} (by simp)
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
  have hg_eq : ∀ y : Fin 2 → Bool, g y = if false ≠ y 1 then 1 else 0 :=
    fun y ↦ congrFun (partialHammingLoss_singleton_eq (1 : Fin 2) false) y
  have hE1 : (∑ y : Fin 2 → Bool, P₁ y * g y) = 1 / 2 := by
    rw [sum_fin2_bool]
    simp only [hg_eq]
    norm_num [P₁]
  have hE2 : (∑ y : Fin 2 → Bool, P₂ y * g y) = 1 / 2 := by
    rw [sum_fin2_bool]
    simp only [hg_eq]
    norm_num [P₂]
  have hlow_eq : lowerExp 𝓟 g = 1 / 2 := by
    rw [lowerExp_convexHull ⟨P₁, by simp⟩ (fun P hP ↦ by rcases hP with rfl | rfl <;> assumption),
      lowerExp_def]
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨P₁, by simp, hE1⟩
      rintro _ ⟨P, hP, rfl⟩
      rcases hP with rfl | rfl <;> linarith [hE1, hE2]
    · refine le_csInf ⟨1 / 2, P₁, by simp, hE1⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      rcases hP with rfl | rfl <;> linarith [hE1, hE2]
  have hcons_tf : Fin.cons true (![false] : Fin 1 → Bool) = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have hcons_tt : Fin.cons true (![true] : Fin 1 → Bool) = ![true, true] := by
    ext i; fin_cases i <;> rfl
  have hcons_ff : Fin.cons false (![false] : Fin 1 → Bool) = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have hcons_ft : Fin.cons false (![true] : Fin 1 → Bool) = ![false, true] := by
    ext i; fin_cases i <;> rfl
  have hsum_P2_t : (∑ z : Fin 1 → Bool, P₂ (Fin.cons true z)) = 1 / 2 := by
    rw [sum_fin1_bool, hcons_tf, hcons_tt]
    norm_num [P₂]
  have hQ2_mem : condTail P₂ true ∈ condCredal 𝓟 true := by
    have hpos : 0 < ∑ z : Fin 1 → Bool, P₂ (Fin.cons true z) := by rw [hsum_P2_t]; norm_num
    rw [condCredal_of_exists ⟨P₂, hP2_mem, hpos⟩]
    exact ⟨P₂, hP2_mem, hpos, rfl⟩
  have hQ2_t : (∑ w : Fin 0 → Bool, condTail P₂ true (Fin.cons true w)) = 0 := by
    rw [ImpreciseBinaryTree.sum_fin0_bool, condTail_apply, hsum_P2_t]
    have hcons0 : Fin.cons true (Fin.elim0 : Fin 0 → Bool) = ![true] := by
      ext i; fin_cases i; rfl
    rw [hcons0, hcons_tt]
    norm_num [P₂]
  have hQ2_f : (∑ w : Fin 0 → Bool, condTail P₂ true (Fin.cons false w)) = 1 := by
    rw [ImpreciseBinaryTree.sum_fin0_bool, condTail_apply, hsum_P2_t]
    have hcons0 : Fin.cons false (Fin.elim0 : Fin 0 → Bool) = ![false] := by
      ext i; fin_cases i; rfl
    rw [hcons0, hcons_tf]
    norm_num [P₂]
  have hv1_le : iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z)) ≤ 0 := by
    rw [iteratedLowerExp_succ]
    dsimp only
    have hle := csInf_le (bddBelow_iteratedLowerExp_image (isProbDist_of_mem_condCredal hprob true)
      (iteratedLowerExp (condCredal (condCredal 𝓟 true) true)
        (fun w ↦ g (Fin.cons true (Fin.cons true w))))
      (iteratedLowerExp (condCredal (condCredal 𝓟 true) false)
        (fun w ↦ g (Fin.cons true (Fin.cons false w))))) ⟨condTail P₂ true, hQ2_mem, rfl⟩
    dsimp only at hle
    have hleaf : iteratedLowerExp (condCredal (condCredal 𝓟 true) false)
        (fun w : Fin 0 → Bool ↦ g (Fin.cons true (Fin.cons false w))) = 0 := by
      rw [iteratedLowerExp_zero, cons2_eq_vec, hg_eq]
      norm_num
    calc
      sInf ((fun P : (Fin 1 → Bool) → ℝ ↦
          (∑ z, P (Fin.cons true z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 true) true)
              (fun z ↦ g (Fin.cons true (Fin.cons true z))) +
          (∑ z, P (Fin.cons false z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 true) false)
              (fun z ↦ g (Fin.cons true (Fin.cons false z)))) ''
          condCredal 𝓟 true)
        ≤ (∑ z : Fin 0 → Bool, condTail P₂ true (Fin.cons true z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 true) true)
              (fun w ↦ g (Fin.cons true (Fin.cons true w))) +
          (∑ z : Fin 0 → Bool, condTail P₂ true (Fin.cons false z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 true) false)
              (fun w ↦ g (Fin.cons true (Fin.cons false w))) := hle
      _ = 0 := by rw [hQ2_t, hQ2_f, hleaf, zero_mul, mul_zero, add_zero]
  have hsum_P1_f : (∑ z : Fin 1 → Bool, P₁ (Fin.cons false z)) = 1 / 2 := by
    rw [sum_fin1_bool, hcons_ff, hcons_ft]
    norm_num [P₁]
  have hQ1_mem : condTail P₁ false ∈ condCredal 𝓟 false := by
    have hpos : 0 < ∑ z : Fin 1 → Bool, P₁ (Fin.cons false z) := by rw [hsum_P1_f]; norm_num
    rw [condCredal_of_exists ⟨P₁, hP1_mem, hpos⟩]
    exact ⟨P₁, hP1_mem, hpos, rfl⟩
  have hQ1_t : (∑ w : Fin 0 → Bool, condTail P₁ false (Fin.cons true w)) = 0 := by
    rw [ImpreciseBinaryTree.sum_fin0_bool, condTail_apply, hsum_P1_f]
    have hcons0 : Fin.cons true (Fin.elim0 : Fin 0 → Bool) = ![true] := by
      ext i; fin_cases i; rfl
    rw [hcons0, hcons_ft]
    norm_num [P₁]
  have hQ1_f : (∑ w : Fin 0 → Bool, condTail P₁ false (Fin.cons false w)) = 1 := by
    rw [ImpreciseBinaryTree.sum_fin0_bool, condTail_apply, hsum_P1_f]
    have hcons0 : Fin.cons false (Fin.elim0 : Fin 0 → Bool) = ![false] := by
      ext i; fin_cases i; rfl
    rw [hcons0, hcons_ff]
    norm_num [P₁]
  have hv0_le : iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z)) ≤ 0 := by
    rw [iteratedLowerExp_succ]
    dsimp only
    have hle := csInf_le (bddBelow_iteratedLowerExp_image (isProbDist_of_mem_condCredal hprob false)
      (iteratedLowerExp (condCredal (condCredal 𝓟 false) true)
        (fun w ↦ g (Fin.cons false (Fin.cons true w))))
      (iteratedLowerExp (condCredal (condCredal 𝓟 false) false)
        (fun w ↦ g (Fin.cons false (Fin.cons false w))))) ⟨condTail P₁ false, hQ1_mem, rfl⟩
    dsimp only at hle
    have hleaf : iteratedLowerExp (condCredal (condCredal 𝓟 false) false)
        (fun w : Fin 0 → Bool ↦ g (Fin.cons false (Fin.cons false w))) = 0 := by
      rw [iteratedLowerExp_zero, cons2_eq_vec, hg_eq]
      norm_num
    calc
      sInf ((fun P : (Fin 1 → Bool) → ℝ ↦
          (∑ z, P (Fin.cons true z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 false) true)
              (fun z ↦ g (Fin.cons false (Fin.cons true z))) +
          (∑ z, P (Fin.cons false z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 false) false)
              (fun z ↦ g (Fin.cons false (Fin.cons false z)))) ''
          condCredal 𝓟 false)
        ≤ (∑ z : Fin 0 → Bool, condTail P₁ false (Fin.cons true z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 false) true)
              (fun w ↦ g (Fin.cons false (Fin.cons true w))) +
          (∑ z : Fin 0 → Bool, condTail P₁ false (Fin.cons false z)) *
            iteratedLowerExp (condCredal (condCredal 𝓟 false) false)
              (fun w ↦ g (Fin.cons false (Fin.cons false w))) := hle
      _ = 0 := by rw [hQ1_t, hQ1_f, hleaf, zero_mul, mul_zero, add_zero]
  have hiter_le : iteratedLowerExp 𝓟 g ≤ 0 := by
    rw [iteratedLowerExp_succ]
    dsimp only
    have hle := csInf_le (bddBelow_iteratedLowerExp_image hprob
      (iteratedLowerExp (condCredal 𝓟 true) (fun z ↦ g (Fin.cons true z)))
      (iteratedLowerExp (condCredal 𝓟 false) (fun z ↦ g (Fin.cons false z))))
      ⟨P₁, hP1_mem, rfl⟩
    have ht_nonneg : 0 ≤ ∑ z : Fin 1 → Bool, P₁ (Fin.cons true z) :=
      Finset.sum_nonneg fun z _ ↦ hP1.nonneg _
    have hf_nonneg : 0 ≤ ∑ z : Fin 1 → Bool, P₁ (Fin.cons false z) :=
      Finset.sum_nonneg fun z _ ↦ hP1.nonneg _
    nlinarith
  exact ⟨𝓟, g, hne, hconv, hprob, by linarith⟩

/-! ### Concrete two-label probability trees and skeptical inference examples -/

noncomputable section ConcreteTrees

private lemma zeroOneLoss_fin2 (yHat y : Fin 2 → Bool) :
    zeroOneLoss yHat y = if yHat 0 = y 0 ∧ yHat 1 = y 1 then 0 else 1 := by
  by_cases h : yHat 0 = y 0 ∧ yHat 1 = y 1
  · have heq : yHat = y := by ext i; fin_cases i <;> [exact h.1; exact h.2]
    subst heq; simp
  · have hne : yHat ≠ y := fun heq ↦ h ⟨congrFun heq 0, congrFun heq 1⟩
    rw [zeroOneLoss_of_ne hne, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma hammingDist_fin2 (yHat y : Fin 2 → Bool) :
    hammingDist yHat y =
      (if yHat 0 ≠ y 0 then 1 else 0) + (if yHat 1 ≠ y 1 then 1 else 0) := by
  have h : (hammingDist yHat y : ℝ) =
      (((if yHat 0 ≠ y 0 then 1 else 0) + (if yHat 1 ≠ y 1 then 1 else 0) : ℕ) : ℝ) := by
    rw [← hammingLoss_def, hammingLoss_eq_sum_ite, Fin.sum_univ_two]
    push_cast
    split_ifs <;> norm_num
  exact_mod_cast h

private lemma partialHammingLoss_univ_eq {m : ℕ} (yHat : Fin m → Bool) :
    partialHammingLoss Finset.univ (restrictVec Finset.univ yHat) = hammingLoss yHat :=
  funext (partialHammingLoss_univ yHat)

/-- Precise two-label binary probability tree with $P(Y_1 = 1) = 1 / 2$,
$P(Y_2 = 1 \mid Y_1 = 0) = 1 / 5$, and $P(Y_2 = 1 \mid Y_1 = 1) = 7 / 10$. -/
def example1Tree : ImpreciseBinaryTree 2 :=
  .preciseBranch (1 / 2) (.preciseBranch (1 / 5) .leaf .leaf) (.preciseBranch (7 / 10) .leaf .leaf)

/-- `example1Tree` is a valid precise binary probability tree whose credal set is `{pathProb}`. -/
theorem example1Tree_valid :
    example1Tree.Valid ∧ example1Tree.IsPrecise ∧
      example1Tree.toCredal = {example1Tree.pathProb} := by
  have hp : example1Tree.IsPrecise := by simp [example1Tree]
  refine ⟨by norm_num [example1Tree], hp, example1Tree.toCredal_eq_singleton_pathProb hp⟩

/-- For the distribution induced by `example1Tree`, the marginal probability $P(Y_2 = 1)$ equals
$9 / 20 = 0.45$. -/
theorem marginalProb_example1Tree {P : (Fin 2 → Bool) → ℝ} (hP : P ∈ example1Tree.toCredal) :
    marginalProb P 1 true = 9 / 20 := by
  have hsing : example1Tree.toCredal = {example1Tree.pathProb} := example1Tree_valid.2.2
  have hlow := example1Tree.lowerMarginalProb_toCredal_eq_treeLowerExp example1Tree_valid.1 1 true
  rw [hsing, mem_singleton_iff] at hP
  subst hP
  rw [hsing, lowerMarginalProb_singleton] at hlow
  rw [hlow]
  norm_num [example1Tree, cons2_eq_vec]

/-- Under `example1Tree`, the expected zero-one loss difference
$\mathbb{E}_P[\ell_{0/1}((0, 1), \cdot) - \ell_{0/1}((1, 0), \cdot)]$ equals $1 / 20 = 0.05 > 0$,
yielding strict preference $(1, 0) \succ_{\ell_{0/1}}^P (0, 1)$. -/
theorem expectedLoss_zeroOneLoss_sub_example1Tree {P : (Fin 2 → Bool) → ℝ}
    (hP : P ∈ example1Tree.toCredal) :
    (∑ y : Fin 2 → Bool, P y * (zeroOneLoss ![false, true] y - zeroOneLoss ![true, false] y)) =
      1 / 20 ∧
      precisePrefers zeroOneLoss P ![true, false] ![false, true] ∧
      ¬ precisePrefers zeroOneLoss P ![false, true] ![true, false] := by
  have hsing : example1Tree.toCredal = {example1Tree.pathProb} := example1Tree_valid.2.2
  have hlow := example1Tree.lowerExp_toCredal_eq_treeLowerExp example1Tree_valid.1
    (fun y ↦ zeroOneLoss ![false, true] y - zeroOneLoss ![true, false] y)
  rw [hsing, mem_singleton_iff] at hP
  subst hP
  rw [hsing, lowerExp_singleton] at hlow
  have hexp :
      (∑ y : Fin 2 → Bool,
        example1Tree.pathProb y * (zeroOneLoss ![false, true] y - zeroOneLoss ![true, false] y)) =
        1 / 20 := by
    rw [hlow]; norm_num [example1Tree, cons2_eq_vec, zeroOneLoss_fin2]
  have hexp_neg :
      (∑ y : Fin 2 → Bool,
        example1Tree.pathProb y * (zeroOneLoss ![true, false] y - zeroOneLoss ![false, true] y)) =
        -(1 / 20) := by
    have hsum :
        (∑ y : Fin 2 → Bool,
          example1Tree.pathProb y * (zeroOneLoss ![true, false] y - zeroOneLoss ![false, true] y)) =
          -(∑ y : Fin 2 → Bool,
            example1Tree.pathProb y *
              (zeroOneLoss ![false, true] y - zeroOneLoss ![true, false] y)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum, hexp]
  exact ⟨hexp, by rw [precisePrefers_def, hexp]; norm_num,
    by rw [precisePrefers_def, hexp_neg]; norm_num⟩

/-- Imprecise two-label binary probability tree with $P(Y_1 = 1) \in [0.456, 0.556]$,
$P(Y_2 = 1 \mid Y_1 = 0) \in [0.138, 0.238]$, and $P(Y_2 = 1 \mid Y_1 = 1) \in [0.613, 0.713]$. -/
def example3Tree : ImpreciseBinaryTree 2 :=
  .branch (456 / 1000) (556 / 1000)
    (.branch (138 / 1000) (238 / 1000) .leaf .leaf)
    (.branch (613 / 1000) (713 / 1000) .leaf .leaf)

/-- `example3Tree` is valid, and its induced credal set is nonempty and convex. -/
theorem example3Tree_valid : example3Tree.Valid := by norm_num [example3Tree]

/-- Convexity of the credal set `example3Tree.toCredal`. -/
theorem convex_example3Tree : Convex ℝ example3Tree.toCredal :=
  example3Tree.convex_toCredal example3Tree_valid

/-- Over `example3Tree.toCredal`, the lower expectation of
$\ell_{0/1}((0, 1), \cdot) - \ell_{0/1}((1, 0), \cdot)$ equals $7 / 5000 = 0.0014$. -/
theorem lowerExp_example3Tree_zeroOneLoss_sub :
    lowerExp example3Tree.toCredal
      (fun y ↦ zeroOneLoss ![false, true] y - zeroOneLoss ![true, false] y) = 7 / 5000 := by
  rw [example3Tree.lowerExp_toCredal_eq_treeLowerExp example3Tree_valid]
  norm_num [example3Tree, cons2_eq_vec, zeroOneLoss_fin2]

/-- Over `example3Tree.toCredal`, $(1, 0)$ strictly dominates $(0, 1)$ under subset zero-one loss.
-/
theorem credalDominates_zeroOneLoss_example3Tree :
    credalDominates zeroOneLoss example3Tree.toCredal ![true, false] ![false, true] := by
  rw [credalDominates_iff, lowerExp_example3Tree_zeroOneLoss_sub]; norm_num

/-- Exact evaluation of all eight partial-Hamming lower expectations ($3^2 - 1 = 8$ checks) on
`example3Tree.toCredal`: `111 / 250 = 0.444`, `57 / 125 = 0.456`, `4979 / 10000 = 0.4979`,
`1773 / 5000 = 0.3546`, `9419 / 10000 = 0.9419`, `8461 / 10000 = 0.8461`,
`5007 / 5000 = 1.0014`, and `4053 / 5000 = 0.8106`. -/
theorem lowerExp_example3Tree_partialHamming_checks :
    lowerExp example3Tree.toCredal (partialHammingLoss {0} (fun _ ↦ true)) = 111 / 250 ∧
    lowerExp example3Tree.toCredal (partialHammingLoss {0} (fun _ ↦ false)) = 57 / 125 ∧
    lowerExp example3Tree.toCredal (partialHammingLoss {1} (fun _ ↦ true)) = 4979 / 10000 ∧
    lowerExp example3Tree.toCredal (partialHammingLoss {1} (fun _ ↦ false)) = 1773 / 5000 ∧
    lowerExp example3Tree.toCredal
      (partialHammingLoss Finset.univ (restrictVec Finset.univ ![true, true])) = 9419 / 10000 ∧
    lowerExp example3Tree.toCredal
      (partialHammingLoss Finset.univ (restrictVec Finset.univ ![true, false])) = 8461 / 10000 ∧
    lowerExp example3Tree.toCredal
      (partialHammingLoss Finset.univ (restrictVec Finset.univ ![false, true])) = 5007 / 5000 ∧
    lowerExp example3Tree.toCredal
      (partialHammingLoss Finset.univ (restrictVec Finset.univ ![false, false])) = 4053 / 5000 := by
  simp only [partialHammingLoss_univ_eq, partialHammingLoss_singleton_eq,
    example3Tree.lowerExp_toCredal_eq_treeLowerExp example3Tree_valid]
  norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]

/-- Over `example3Tree.toCredal`, $(1, 0)$ strictly dominates $(0, 1)$ under Hamming loss
(since $\underline{\mathbb{E}}[\ell_H((0, 1), \cdot)] = 5007 / 5000 > 1$). -/
theorem credalDominates_hammingLoss_example3Tree :
    credalDominates hammingLoss example3Tree.toCredal ![true, false] ![false, true] := by
  rw [credalDominates_iff, example3Tree.lowerExp_toCredal_eq_treeLowerExp example3Tree_valid]
  norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]

private lemma ft_not_mem_example3Max :
    (![false, true] : Fin 2 → Bool) ∉
      ({![true, false], ![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by
  rintro (h | h | h)
  · have := congrFun h 0; simp at this
  · have := congrFun h 1; simp at this
  · have := congrFun h 0; simp at this

private lemma not_credalDominates_example3Tree {y : Fin 2 → Bool}
    (hy : y ∈ ({![true, false], ![false, false], ![true, true]} : Set (Fin 2 → Bool)))
    (y' : Fin 2 → Bool) :
    ¬ credalDominates hammingLoss example3Tree.toCredal y' y := by
  intro hdom
  rw [credalDominates_iff, example3Tree.lowerExp_toCredal_eq_treeLowerExp example3Tree_valid]
    at hdom
  rcases hy with rfl | rfl | rfl <;>
    rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;>
    norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2] at hdom

/-- Under Hamming loss, the maximality prediction set on `example3Tree.toCredal` is
$\{(1, 0), (0, 0), (1, 1)\}$. -/
theorem maximality_hammingLoss_example3Tree :
    maximality hammingLoss example3Tree.toCredal =
      {![true, false], ![false, false], ![true, true]} := by
  ext y
  rw [mem_maximality_iff]
  rcases eq_fin2_bool y with rfl | rfl | rfl | rfl
  · have hmem : (![false, false] : Fin 2 → Bool) ∈
        ({![true, false], ![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by simp
    exact ⟨fun _ ↦ hmem, fun _ ⟨y', hy'⟩ ↦ not_credalDominates_example3Tree hmem y' hy'⟩
  · simp only [ft_not_mem_example3Max, iff_false, not_not]
    exact ⟨![true, false], credalDominates_hammingLoss_example3Tree⟩
  · have hmem : (![true, false] : Fin 2 → Bool) ∈
        ({![true, false], ![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by simp
    exact ⟨fun _ ↦ hmem, fun _ ⟨y', hy'⟩ ↦ not_credalDominates_example3Tree hmem y' hy'⟩
  · have hmem : (![true, true] : Fin 2 → Bool) ∈
        ({![true, false], ![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by simp
    exact ⟨fun _ ↦ hmem, fun _ ⟨y', hy'⟩ ↦ not_credalDominates_example3Tree hmem y' hy'⟩

/-- Algorithm 1 (`algHamMaxim`) on `example3Tree.toCredal` returns the exact three-element
prediction set $\{(1, 0), (0, 0), (1, 1)\}$ (Example 4, `\label{exa:notpartialY}`). -/
theorem algHamMaxim_example3Tree :
    algHamMaxim example3Tree.toCredal = {![true, false], ![false, false], ![true, true]} := by
  rw [algHamMaxim_eq_maximality (example3Tree.toCredal_nonempty example3Tree_valid)
    (fun _ hp ↦ example3Tree.isProbDist_of_mem_toCredal example3Tree_valid hp),
    maximality_hammingLoss_example3Tree]

/-- Exact verification of all eight pairwise/partial-vector dominance checks in Example 4
(`\label{exa:notpartialY}`, `ML_BR_optimal.tex:459-476`) on `example3Tree.toCredal`. -/
theorem credalDominates_example3Tree_checks :
    (∀ b : Bool, ¬ credalDominates hammingLoss example3Tree.toCredal ![false, b] ![true, b]) ∧
    (∀ b : Bool, ¬ credalDominates hammingLoss example3Tree.toCredal ![true, b] ![false, b]) ∧
    (∀ b : Bool, ¬ credalDominates hammingLoss example3Tree.toCredal ![b, false] ![b, true]) ∧
    (∀ b : Bool, ¬ credalDominates hammingLoss example3Tree.toCredal ![b, true] ![b, false]) ∧
    ¬ credalDominates hammingLoss example3Tree.toCredal ![false, false] ![true, true] ∧
    ¬ credalDominates hammingLoss example3Tree.toCredal ![false, true] ![true, false] ∧
    credalDominates hammingLoss example3Tree.toCredal ![true, false] ![false, true] ∧
    ¬ credalDominates hammingLoss example3Tree.toCredal ![true, true] ![false, false] := by
  simp only [credalDominates_iff, example3Tree.lowerExp_toCredal_eq_treeLowerExp example3Tree_valid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · intro b; cases b <;> norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · intro b; cases b <;> norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · intro b; cases b <;> norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]
  · norm_num [example3Tree, cons2_eq_vec, hammingDist_fin2]

/-- The three-element maximality prediction set on `example3Tree.toCredal` cannot be represented
by any partial binary vector in $\mathfrak{Y}$. -/
theorem maximality_hammingLoss_example3Tree_not_mem_partialVectorSets :
    maximality hammingLoss example3Tree.toCredal ∉ partialVectorSets (Fin 2) := by
  rw [maximality_hammingLoss_example3Tree]
  rintro ⟨c, hc⟩
  have h10 : (![true, false] : Fin 2 → Bool) ∈ c.verts := by rw [hc]; simp
  have h00 : (![false, false] : Fin 2 → Bool) ∈ c.verts := by rw [hc]; simp
  have h11 : (![true, true] : Fin 2 → Bool) ∈ c.verts := by rw [hc]; simp
  have htop : c = ⊤ := by
    apply Subcube.ext; intro i; fin_cases i
    · change c 0 = none
      cases h : c 0 with
      | none => rfl
      | some b => exact absurd ((h10 0 b h).trans (h00 0 b h).symm) (by simp)
    · change c 1 = none
      cases h : c 1 with
      | none => rfl
      | some b => exact absurd ((h10 1 b h).trans (h11 1 b h).symm) (by simp)
  subst htop
  have h01 : (![false, true] : Fin 2 → Bool) ∈ (⊤ : Subcube (Fin 2)).verts := by simp
  rw [hc] at h01
  exact ft_not_mem_example3Max h01

/-- On `example3Tree.toCredal`, every coordinate lower marginal probability is strictly below
$1 / 2$, so the marginal outer-approximation partial vector abstains on both coordinates
(`marginalOuterApprox example3Tree.toCredal = ⊤`). -/
theorem marginalOuterApprox_example3Tree :
    marginalOuterApprox example3Tree.toCredal = ⊤ := by
  have hne := example3Tree.toCredal_nonempty example3Tree_valid
  have hprob : ∀ P ∈ example3Tree.toCredal, IsProbDist P :=
    fun _ hp ↦ example3Tree.isProbDist_of_mem_toCredal example3Tree_valid hp
  apply Subcube.ext; intro i
  change marginalOuterApprox example3Tree.toCredal i = none
  rw [marginalOuterApprox_eq_none_iff hne hprob i, mem_Icc]
  have hdual := lowerMarginalProb_not_eq_one_sub_upperMarginalProb hne hprob i true
  simp only [Bool.not_true] at hdual
  have htrue : lowerMarginalProb example3Tree.toCredal i true ≤ 1 / 2 := by
    rw [example3Tree.lowerMarginalProb_toCredal_eq_treeLowerExp example3Tree_valid i true]
    fin_cases i <;> norm_num [example3Tree, cons2_eq_vec]
  have hfalse : lowerMarginalProb example3Tree.toCredal i false ≤ 1 / 2 := by
    rw [example3Tree.lowerMarginalProb_toCredal_eq_treeLowerExp example3Tree_valid i false]
    fin_cases i <;> norm_num [example3Tree, cons2_eq_vec]
  exact ⟨htrue, by linarith⟩

/-- Marginal probabilities alone are insufficient for exact Hamming-loss maximality inference on
`example3Tree.toCredal`: `maximality hammingLoss example3Tree.toCredal` is a strict subset of
`(marginalOuterApprox example3Tree.toCredal).verts`. -/
theorem maximality_hammingLoss_ssubset_marginalOuterApprox_example3Tree :
    maximality hammingLoss example3Tree.toCredal ⊂
      (marginalOuterApprox example3Tree.toCredal).verts := by
  rw [maximality_hammingLoss_example3Tree, marginalOuterApprox_example3Tree, Subcube.verts_top,
    ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ft_not_mem_example3Max ?_⟩
  rw [h]; trivial

/-- Imprecise two-label binary probability tree with $P(Y_1 = 1) \in [9 / 20, 7 / 10]$,
$P(Y_2 = 1 \mid Y_1 = 0) \in [17 / 20, 97 / 100]$, and
$P(Y_2 = 1 \mid Y_1 = 1) \in [7 / 20, 9 / 10]$. -/
def example5Tree : ImpreciseBinaryTree 2 :=
  .branch (9 / 20) (7 / 10)
    (.branch (17 / 20) (97 / 100) .leaf .leaf)
    (.branch (7 / 20) (9 / 10) .leaf .leaf)

/-- `example5Tree` is valid, and its induced credal set is convex. -/
theorem example5Tree_valid : example5Tree.Valid ∧ Convex ℝ example5Tree.toCredal := by
  have hv : example5Tree.Valid := by norm_num [example5Tree]
  exact ⟨hv, example5Tree.convex_toCredal hv⟩

/-- On `example5Tree.toCredal`, the partial-Hamming lower expectation
$\underline{\mathbb{E}}_{\mathcal{P}}[\ell_H^*(\overline{a}_{\{2\}}, \cdot)]$ for
$\overline{a}_{\{2\}} = (0)$ equals $1 / 2 = 0.5$. -/
theorem lowerExp_example5Tree_partialHammingLoss :
    lowerExp example5Tree.toCredal (partialHammingLoss {1} (fun _ ↦ false)) = 1 / 2 := by
  rw [partialHammingLoss_singleton_eq,
    example5Tree.lowerExp_toCredal_eq_treeLowerExp example5Tree_valid.1]
  norm_num [example5Tree, cons2_eq_vec]

/-- On `example5Tree.toCredal`, the partial-Hamming lower expectation for
$\overline{a}_{\{2\}} = (0)$ is $1 / 2$ rather than $13 / 40 = 0.325$. -/
theorem lowerExp_example5Tree_partialHammingLoss_ne :
    lowerExp example5Tree.toCredal (partialHammingLoss {1} (fun _ ↦ false)) ≠ 13 / 40 := by
  rw [lowerExp_example5Tree_partialHammingLoss]
  norm_num

/-- On `example5Tree.toCredal`, the lower expectation of the disagreement indicator
$\mathbf{1}_{y_1 \neq y_2}$ (assigning leaf costs $(0, 1, 1, 0)$ to
$((1, 1), (1, 0), (0, 1), (0, 0))$) equals $13 / 40 = 0.325$. -/
theorem lowerExp_example5Tree_figCost :
    lowerExp example5Tree.toCredal (fun y ↦ if y 0 ≠ y 1 then (1 : ℝ) else 0) = 13 / 40 := by
  rw [example5Tree.lowerExp_toCredal_eq_treeLowerExp example5Tree_valid.1]
  norm_num [example5Tree, cons2_eq_vec]

/-- Branch conditional lower expectations in Example 5 (`\label{exa:recinfexp}`, Figure 5):
on the $y_1 = 0$ subtree `.branch (17 / 20) (97 / 100) .leaf .leaf` and the $y_1 = 1$ subtree
`.branch (7 / 20) (9 / 10) .leaf .leaf`, the conditional lower expectations of the partial
Hamming loss $\ell_H^*(\overline{a}_{\{2\}}, \cdot)$ are $17 / 20 = 0.85$ and $7 / 20 = 0.35$,
whereas for Figure 5's swapped cost $\mathbf{1}_{y_1 \neq y_2}$ they are $17 / 20 = 0.85$ and
$1 / 10 = 0.10$. -/
theorem lowerExp_example5Tree_branches :
    lowerExp (ImpreciseBinaryTree.branch (17 / 20) (97 / 100) .leaf .leaf).toCredal
      (fun z : Fin 1 → Bool ↦ partialHammingLoss {1} (fun _ ↦ false) (Fin.cons false z)) =
      17 / 20 ∧
    lowerExp (ImpreciseBinaryTree.branch (7 / 20) (9 / 10) .leaf .leaf).toCredal
      (fun z : Fin 1 → Bool ↦ partialHammingLoss {1} (fun _ ↦ false) (Fin.cons true z)) =
      7 / 20 ∧
    lowerExp (ImpreciseBinaryTree.branch (17 / 20) (97 / 100) .leaf .leaf).toCredal
      (fun z : Fin 1 → Bool ↦
        if (Fin.cons false z : Fin 2 → Bool) 0 ≠ (Fin.cons false z : Fin 2 → Bool) 1 then
          (1 : ℝ)
        else 0) = 17 / 20 ∧
    lowerExp (ImpreciseBinaryTree.branch (7 / 20) (9 / 10) .leaf .leaf).toCredal
      (fun z : Fin 1 → Bool ↦
        if (Fin.cons true z : Fin 2 → Bool) 0 ≠ (Fin.cons true z : Fin 2 → Bool) 1 then
          (1 : ℝ)
        else 0) = 1 / 10 := by
  have hl : (ImpreciseBinaryTree.branch (17 / 20) (97 / 100) .leaf .leaf).Valid := by norm_num
  have hr : (ImpreciseBinaryTree.branch (7 / 20) (9 / 10) .leaf .leaf).Valid := by norm_num
  rw [ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp hl,
    ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp hr,
    ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp hl,
    ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp hr]
  simp only [partialHammingLoss_singleton_eq]
  norm_num [cons2_eq_vec]

/-- On `example5Tree.toCredal`, for every shared first-label assignment `b : Bool`, $(b, 1)$ does
not strictly dominate $(b, 0)$ under Hamming loss. -/
theorem not_credalDominates_example5Tree :
    ∀ b : Bool, ¬ credalDominates hammingLoss example5Tree.toCredal ![b, true] ![b, false] := by
  intro b
  have hne := example5Tree.toCredal_nonempty example5Tree_valid.1
  have hprob : ∀ P ∈ example5Tree.toCredal, IsProbDist P :=
    fun _ hp ↦ example5Tree.isProbDist_of_mem_toCredal example5Tree_valid.1 hp
  rw [credalDominates_hammingLoss_iff hne hprob {1} (fun _ ↦ true)]
  · rw [sInf_sum_marginalProb_eq_lowerExp_partialHammingLoss]
    have hcompl : complVec (fun _ : ({1} : Finset (Fin 2)) ↦ true) = fun _ ↦ false := by
      ext _; rfl
    rw [hcompl, lowerExp_example5Tree_partialHammingLoss]
    norm_num
  · ext ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi; rfl
  · ext ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi; rfl
  · intro i hi
    fin_cases i
    · rfl
    · exact absurd (Finset.mem_singleton_self 1) hi

end ConcreteTrees

end Papers.arxiv_2205_00662
