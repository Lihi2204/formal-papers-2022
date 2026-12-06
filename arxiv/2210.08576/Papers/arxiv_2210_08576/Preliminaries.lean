module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Vu-Linh
   Nguyen, "Skeptical inferences in multi-label ranking with sets of probabilities",
   arXiv:2210.08576 (v1), https://arxiv.org/abs/2210.08576. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic

/-!
# Preliminaries: Multi-Label Ranking and Skeptical Inferences with Sets of Probabilities

This module formalizes Section 2 (Preliminaries) of Carranza Alarcón and Nguyen, *"Skeptical
inferences in multi-label ranking with sets of probabilities"* (`arXiv:2210.08576v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_08576.LabelVec`: binary label vectors $\mathscr{Y} = \{0, 1\}^m$.
- `Papers.arxiv_2210_08576.Ranking`: complete rankings over $m$ labels represented as
  permutations $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$.
- `Papers.arxiv_2210_08576.Prefers`, `Papers.arxiv_2210_08576.reverseRanking`: strict label
  preference $\lambda_i \succ_\sigma \lambda_j \iff \sigma^{-1}(i) < \sigma^{-1}(j)$ and the
  reversed ranking $\overline{\sigma}$.
- `Papers.arxiv_2210_08576.disagreementSet`, `Papers.arxiv_2210_08576.agreementSet`: sets of
  pairwise label preferences on which two rankings $\sigma_1$ and $\sigma_2$ disagree or agree,
  together with `exaSigma1`, `exaSigma2`, `exaSetDisagreements_disagreement`, and
  `exaSetDisagreements_agreement` verifying the concrete four-label example.
- `Papers.arxiv_2210_08576.expectedLoss`, `Papers.arxiv_2210_08576.IsBayesOptimal`,
  `Papers.arxiv_2210_08576.PrecisePref`, `Papers.arxiv_2210_08576.precisePref_refl`,
  `Papers.arxiv_2210_08576.precisePref_trans`, `Papers.arxiv_2210_08576.precisePref_total`:
  precise expected loss, Bayes-optimal rankings, and the induced complete preorder on rankings.
- `Papers.arxiv_2210_08576.IsProbSet`, `Papers.arxiv_2210_08576.IsCredalSet`,
  `Papers.arxiv_2210_08576.lowerProb`, `Papers.arxiv_2210_08576.upperProb`,
  `Papers.arxiv_2210_08576.lowerExp`, `Papers.arxiv_2210_08576.upperExp`: probability sets,
  convex credal sets, and conjugate lower/upper probabilities and expectations.
- `Papers.arxiv_2210_08576.eAdmissibleSet`, `Papers.arxiv_2210_08576.MaximalPref`,
  `Papers.arxiv_2210_08576.maximalPref_irrefl`, `Papers.arxiv_2210_08576.maximalPref_asymm`,
  `Papers.arxiv_2210_08576.maximalPref_trans`, `Papers.arxiv_2210_08576.maximalSet`:
  E-admissibility and Maximality skeptical decision rules and strict partial order properties.
- `Papers.arxiv_2210_08576.eAdmissibleSet_subset_maximalSet`,
  `Papers.arxiv_2210_08576.eAdmissibleSet_nonempty`,
  `Papers.arxiv_2210_08576.maximalSet_nonempty`: Troffaes's inclusion showing that every
  E-admissible ranking is maximal, and non-emptiness of both skeptical prediction sets.
- `Papers.arxiv_2210_08576.exists_isCredalSet_fin_two`: non-vacuity witness constructing a
  nontrivial convex credal set on binary label vectors of dimension $2$.

## Source correspondence

Source file: `mlc_ranking_credal.tex`:

- Section 2 (`mlc_ranking_credal.tex:139-232`): `LabelVec`, `Ranking`, `Prefers`,
  `reverseRanking`, `disagreementSet`, `agreementSet`, `expectedLoss`, `IsBayesOptimal`,
  `PrecisePref`, `precisePref_refl`, `precisePref_trans`, `precisePref_total`, `IsProbSet`,
  `IsCredalSet`, `lowerProb`, `upperProb`, `lowerExp`, `upperExp`,
  `lowerProb_eq_one_sub_upperProb_compl`, `lowerExp_eq_neg_upperExp_neg`,
  `eAdmissibleSet_subset_maximalSet`, `eAdmissibleSet_nonempty`, `maximalSet_nonempty`.
- Example 1 (`mlc_ranking_credal.tex:165-185`): `exaSigma1`, `exaSigma2`,
  `exaSetDisagreements_disagreement`, `exaSetDisagreements_agreement`.
- Definition 1 (`mlc_ranking_credal.tex:208-212`, Eq. (4)): `eAdmissibleSet`,
  `eAdmissibleSet_def`, `mem_eAdmissibleSet_iff`.
- Definition 2 (`mlc_ranking_credal.tex:214-222`, Eq. (5)–(6)): `MaximalPref`, `maximalPref_def`,
  `maximalPref_iff`, `maximalPref_irrefl`, `maximalPref_asymm`, `maximalPref_trans`,
  `maximalSet`, `maximalSet_def`, `mem_maximalSet_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08576

open scoped BigOperators

/-! ### Multi-label space and rankings -/

/-- Binary label vector space $\mathscr{Y} = \{0, 1\}^m$ over $m$ labels. -/
abbrev LabelVec (m : ℕ) : Type := Fin m → Bool

/-- Space $\mathscr{R}$ of complete rankings over $m$ labels, where $\sigma(k)$ is the label
index placed at position $k$ and $\sigma^{-1}(j)$ is the position of label $j$. -/
abbrev Ranking (m : ℕ) : Type := Equiv.Perm (Fin m)

/-- Label $i$ is preferred to label $j$ under ranking $\sigma$ ($\lambda_i \succ_\sigma \lambda_j$)
when $i$ appears at a strictly smaller position than $j$: $\sigma^{-1}(i) < \sigma^{-1}(j)$. -/
@[expose] def Prefers {m : ℕ} (σ : Ranking m) (i j : Fin m) : Prop :=
  σ.symm i < σ.symm j

/-- Unfolding formula for `Prefers`. -/
lemma prefers_def {m : ℕ} (σ : Ranking m) (i j : Fin m) :
    Prefers σ i j = (σ.symm i < σ.symm j) :=
  rfl

/-- Characterization of `Prefers` by inverse-permutation position comparison. -/
@[simp, grind =]
lemma prefers_iff {m : ℕ} (σ : Ranking m) (i j : Fin m) :
    Prefers σ i j ↔ σ.symm i < σ.symm j :=
  Iff.rfl

/-- Label preference under a ranking is irreflexive. -/
lemma prefers_irrefl {m : ℕ} (σ : Ranking m) (i : Fin m) : ¬ Prefers σ i i :=
  lt_irrefl _

/-- Label preference under a ranking is asymmetric. -/
lemma prefers_asymm {m : ℕ} (σ : Ranking m) {i j : Fin m} (h : Prefers σ i j) :
    ¬ Prefers σ j i :=
  lt_asymm h

/-- Label preference under a ranking is transitive. -/
lemma prefers_trans {m : ℕ} (σ : Ranking m) {i j k : Fin m}
    (hij : Prefers σ i j) (hjk : Prefers σ j k) : Prefers σ i k :=
  lt_trans hij hjk

/-- Any two distinct labels are comparable under `Prefers σ`. -/
lemma prefers_total {m : ℕ} (σ : Ranking m) {i j : Fin m} (hij : i ≠ j) :
    Prefers σ i j ∨ Prefers σ j i :=
  (σ.symm.injective.ne hij).lt_or_gt

/-- The reversed ranking $\overline{\sigma}$ obtained by reversing the order of positions in
$\sigma$. -/
@[expose] def reverseRanking {m : ℕ} (σ : Ranking m) : Ranking m :=
  Fin.revPerm.trans σ

/-- Unfolding formula for `reverseRanking`. -/
lemma reverseRanking_def {m : ℕ} (σ : Ranking m) :
    reverseRanking σ = Fin.revPerm.trans σ :=
  rfl

/-- Evaluating `reverseRanking σ` at position $k$ yields $\sigma(\mathrm{rev}\,k)$. -/
@[simp, grind =]
lemma reverseRanking_apply {m : ℕ} (σ : Ranking m) (k : Fin m) :
    reverseRanking σ k = σ (Fin.rev k) :=
  rfl

/-- The position of label $i$ under `reverseRanking σ` is $\mathrm{rev}(\sigma^{-1}(i))$. -/
@[simp, grind =]
lemma reverseRanking_symm_apply {m : ℕ} (σ : Ranking m) (i : Fin m) :
    (reverseRanking σ).symm i = Fin.rev (σ.symm i) :=
  rfl

/-- Reversing a ranking reverses all pairwise label preferences. -/
lemma prefers_reverseRanking_iff {m : ℕ} (σ : Ranking m) (i j : Fin m) :
    Prefers (reverseRanking σ) i j ↔ Prefers σ j i := by
  simp [Fin.rev_lt_rev]

/-! ### Pairwise disagreements and agreements -/

/-- Set $\mathscr{I}_{\sigma_1 \neq \sigma_2}$ of ordered label pairs $(i, j)$ on which
$\sigma_1$ and $\sigma_2$ disagree, i.e. $\lambda_i \succ_{\sigma_1} \lambda_j$ and
$\lambda_j \succ_{\sigma_2} \lambda_i$. -/
@[expose] def disagreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p ↦ σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.2 < σ₂.symm p.1)

/-- Set $\mathscr{I}_{\sigma_1 = \sigma_2}$ of ordered label pairs $(i, j)$ on which
$\sigma_1$ and $\sigma_2$ agree, i.e. $\lambda_i \succ_{\sigma_1} \lambda_j$ and
$\lambda_i \succ_{\sigma_2} \lambda_j$. -/
@[expose] def agreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p ↦ σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.1 < σ₂.symm p.2)

/-- Unfolding formula for `disagreementSet`. -/
lemma disagreementSet_def {m : ℕ} (σ₁ σ₂ : Ranking m) :
    disagreementSet σ₁ σ₂ =
      Finset.univ.filter (fun p ↦ σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.2 < σ₂.symm p.1) :=
  rfl

/-- Unfolding formula for `agreementSet`. -/
lemma agreementSet_def {m : ℕ} (σ₁ σ₂ : Ranking m) :
    agreementSet σ₁ σ₂ =
      Finset.univ.filter (fun p ↦ σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.1 < σ₂.symm p.2) :=
  rfl

/-- Membership characterization for `disagreementSet`. -/
@[simp, grind =]
lemma mem_disagreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) (p : Fin m × Fin m) :
    p ∈ disagreementSet σ₁ σ₂ ↔
      σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.2 < σ₂.symm p.1 := by
  simp [disagreementSet]

/-- Membership characterization for `agreementSet`. -/
@[simp, grind =]
lemma mem_agreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) (p : Fin m × Fin m) :
    p ∈ agreementSet σ₁ σ₂ ↔
      σ₁.symm p.1 < σ₁.symm p.2 ∧ σ₂.symm p.1 < σ₂.symm p.2 := by
  simp [agreementSet]

/-- The disagreement set and agreement set of two rankings are disjoint. -/
lemma disjoint_disagreementSet_agreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) :
    Disjoint (disagreementSet σ₁ σ₂) (agreementSet σ₁ σ₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_disagreementSet] at hp1
  rw [mem_agreementSet] at hp2
  exact lt_asymm hp1.2 hp2.2

/-- The union of `disagreementSet σ₁ σ₂` and `agreementSet σ₁ σ₂` consists of all pairs $(i, j)$
with $\lambda_i \succ_{\sigma_1} \lambda_j$. -/
lemma disagreementSet_union_agreementSet {m : ℕ} (σ₁ σ₂ : Ranking m) :
    disagreementSet σ₁ σ₂ ∪ agreementSet σ₁ σ₂ =
      Finset.univ.filter (fun p ↦ σ₁.symm p.1 < σ₁.symm p.2) := by
  ext p
  simp only [Finset.mem_union, mem_disagreementSet, mem_agreementSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    have hne : p.1 ≠ p.2 := fun heq ↦ lt_irrefl _ (heq ▸ h)
    rcases (σ₂.symm.injective.ne hne).lt_or_gt with hlt | hgt
    · exact Or.inr ⟨h, hlt⟩
    · exact Or.inl ⟨h, hgt⟩

/-- Swapping coordinates relates `disagreementSet σ₁ σ₂` to `disagreementSet σ₂ σ₁`. -/
lemma mem_disagreementSet_swap {m : ℕ} (σ₁ σ₂ : Ranking m) (p : Fin m × Fin m) :
    p.swap ∈ disagreementSet σ₁ σ₂ ↔ p ∈ disagreementSet σ₂ σ₁ := by
  simp [and_comm]

/-- First ranking in the four-label disagreement example: $0 \succ 2 \succ 3 \succ 1$
(corresponding to $\lambda_1 \succ \lambda_3 \succ \lambda_4 \succ \lambda_2$ in $1$-based
indexing). -/
@[expose] def exaSigma1 : Ranking 4 :=
  (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 2)

/-- Second ranking in the four-label disagreement example: $1 \succ 0 \succ 2 \succ 3$
(corresponding to $\lambda_2 \succ \lambda_1 \succ \lambda_3 \succ \lambda_4$ in $1$-based
indexing). -/
@[expose] def exaSigma2 : Ranking 4 :=
  Equiv.swap (0 : Fin 4) 1

/-- Explicit disagreement set $\{(0, 1), (2, 1), (3, 1)\}$ for `exaSigma1` and `exaSigma2`. -/
theorem exaSetDisagreements_disagreement :
    disagreementSet exaSigma1 exaSigma2 = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Explicit agreement set $\{(0, 2), (0, 3), (2, 3)\}$ for `exaSigma1` and `exaSigma2`. -/
theorem exaSetDisagreements_agreement :
    agreementSet exaSigma1 exaSigma2 = {(0, 2), (0, 3), (2, 3)} := by
  decide

/-! ### Expected risk, credal sets, E-admissibility, and Maximality -/

/-- Expected loss $\mathbb{E}_P[\ell(\sigma, \cdot)] =
\sum_{y \in \mathscr{Y}} P(y)\,\ell(\sigma, y)$ of ranking $\sigma$ under distribution $P$ and
loss function $\ell$. -/
@[expose] def expectedLoss {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) : ℝ :=
  ∑ y : LabelVec m, P y * ℓ σ y

/-- Unfolding formula for `expectedLoss`. -/
lemma expectedLoss_def {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) :
    expectedLoss P ℓ σ = ∑ y : LabelVec m, P y * ℓ σ y :=
  rfl

/-- A ranking $\sigma$ is Bayes-optimal for distribution $P$ and loss $\ell$ when it minimizes
`expectedLoss P ℓ` over all complete rankings. -/
@[expose] def IsBayesOptimal {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) : Prop :=
  ∀ σ' : Ranking m, expectedLoss P ℓ σ ≤ expectedLoss P ℓ σ'

/-- Unfolding formula for `IsBayesOptimal`. -/
lemma isBayesOptimal_def {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) :
    IsBayesOptimal P ℓ σ = (∀ σ' : Ranking m, expectedLoss P ℓ σ ≤ expectedLoss P ℓ σ') :=
  rfl

/-- Characterization of `IsBayesOptimal` via pointwise expected-loss comparison. -/
@[grind =]
lemma isBayesOptimal_iff {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) :
    IsBayesOptimal P ℓ σ ↔ ∀ σ' : Ranking m, expectedLoss P ℓ σ ≤ expectedLoss P ℓ σ' :=
  Iff.rfl

/-- Precise preference relation $\sigma_2 \sqsupseteq_\ell^P \sigma_1$ defined by
$0 \le \mathbb{E}_P[\ell(\sigma_1, \cdot)] - \mathbb{E}_P[\ell(\sigma_2, \cdot)]$. -/
@[expose] def PrecisePref {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ₂ σ₁ : Ranking m) : Prop :=
  0 ≤ expectedLoss P ℓ σ₁ - expectedLoss P ℓ σ₂

/-- Unfolding formula for `PrecisePref`. -/
lemma precisePref_def {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ₂ σ₁ : Ranking m) :
    PrecisePref P ℓ σ₂ σ₁ = (0 ≤ expectedLoss P ℓ σ₁ - expectedLoss P ℓ σ₂) :=
  rfl

/-- Characterization of `PrecisePref` via expected-loss difference. -/
@[simp, grind =]
lemma precisePref_iff {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ₂ σ₁ : Ranking m) :
    PrecisePref P ℓ σ₂ σ₁ ↔ 0 ≤ expectedLoss P ℓ σ₁ - expectedLoss P ℓ σ₂ :=
  Iff.rfl

/-- A ranking is Bayes-optimal if and only if it is weakly preferred to every ranking under
`PrecisePref`. -/
lemma isBayesOptimal_iff_forall_precisePref {m : ℕ} (P : LabelVec m → ℝ)
    (ℓ : Ranking m → LabelVec m → ℝ) (σ : Ranking m) :
    IsBayesOptimal P ℓ σ ↔ ∀ σ' : Ranking m, PrecisePref P ℓ σ σ' := by
  simp [isBayesOptimal_iff, sub_nonneg]

/-- Precise preference `PrecisePref P ℓ` is reflexive. -/
theorem precisePref_refl {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ : Ranking m) : PrecisePref P ℓ σ σ := by
  simp

/-- Precise preference `PrecisePref P ℓ` is transitive. -/
theorem precisePref_trans {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    {σ₁ σ₂ σ₃ : Ranking m}
    (h₃₂ : PrecisePref P ℓ σ₃ σ₂) (h₂₁ : PrecisePref P ℓ σ₂ σ₁) :
    PrecisePref P ℓ σ₃ σ₁ := by
  rw [precisePref_iff] at h₃₂ h₂₁ ⊢
  linarith

/-- Precise preference `PrecisePref P ℓ` is total (complete). -/
theorem precisePref_total {m : ℕ} (P : LabelVec m → ℝ) (ℓ : Ranking m → LabelVec m → ℝ)
    (σ₁ σ₂ : Ranking m) :
    PrecisePref P ℓ σ₁ σ₂ ∨ PrecisePref P ℓ σ₂ σ₁ := by
  rw [precisePref_iff, precisePref_iff]
  rcases le_total (expectedLoss P ℓ σ₁) (expectedLoss P ℓ σ₂) with h | h
  · exact Or.inl (sub_nonneg.mpr h)
  · exact Or.inr (sub_nonneg.mpr h)

/-- A set $\mathscr{P}$ of functions $\mathscr{Y} \to \mathbb{R}$ is a probability set when it
is nonempty and every member is a finite probability distribution (`ProbabilityTheory.IsProbDist`).
-/
@[expose] def IsProbSet {m : ℕ} (Pset : Set (LabelVec m → ℝ)) : Prop :=
  Pset.Nonempty ∧ ∀ P ∈ Pset, ProbabilityTheory.IsProbDist P

/-- Unfolding formula for `IsProbSet`. -/
lemma isProbSet_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    IsProbSet Pset = (Pset.Nonempty ∧ ∀ P ∈ Pset, ProbabilityTheory.IsProbDist P) :=
  rfl

/-- Characterization of `IsProbSet`. -/
@[grind =]
lemma isProbSet_iff {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    IsProbSet Pset ↔ Pset.Nonempty ∧ ∀ P ∈ Pset, ProbabilityTheory.IsProbDist P :=
  Iff.rfl

/-- A credal set $\mathscr{P}$ is a convex probability set over $\mathscr{Y}$. -/
@[expose] def IsCredalSet {m : ℕ} (Pset : Set (LabelVec m → ℝ)) : Prop :=
  IsProbSet Pset ∧ Convex ℝ Pset

/-- Unfolding formula for `IsCredalSet`. -/
lemma isCredalSet_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    IsCredalSet Pset = (IsProbSet Pset ∧ Convex ℝ Pset) :=
  rfl

/-- Characterization of `IsCredalSet`. -/
lemma isCredalSet_iff {m : ℕ} (Pset : Set (LabelVec m → ℝ)) :
    IsCredalSet Pset ↔ IsProbSet Pset ∧ Convex ℝ Pset :=
  Iff.rfl

/-- Lower probability $\underline{P}(A) = \inf_{P \in \mathscr{P}} P(A)$ of event
$A \subseteq \mathscr{Y}$ relative to $\mathscr{P}$. -/
@[expose] noncomputable def lowerProb {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (A : Set (LabelVec m))
    [DecidablePred (· ∈ A)] : ℝ :=
  sInf ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset)

/-- Unfolding formula for `lowerProb`. -/
lemma lowerProb_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (A : Set (LabelVec m))
    [DecidablePred (· ∈ A)] :
    lowerProb Pset A = sInf ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset) :=
  rfl

/-- Upper probability $\overline{P}(A) = \sup_{P \in \mathscr{P}} P(A)$ of event
$A \subseteq \mathscr{Y}$ relative to $\mathscr{P}$. -/
@[expose] noncomputable def upperProb {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (A : Set (LabelVec m))
    [DecidablePred (· ∈ A)] : ℝ :=
  sSup ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset)

/-- Unfolding formula for `upperProb`. -/
lemma upperProb_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (A : Set (LabelVec m))
    [DecidablePred (· ∈ A)] :
    upperProb Pset A = sSup ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset) :=
  rfl

/-- The event-probability image over a probability set is bounded below by $0$. -/
lemma bddBelow_probImage {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (A : Set (LabelVec m)) [DecidablePred (· ∈ A)] :
    BddBelow ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact (hPset.2 P hP).nonneg y
  · exact le_rfl

/-- The event-probability image over a probability set is bounded above by $1$. -/
lemma bddAbove_probImage {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (A : Set (LabelVec m)) [DecidablePred (· ∈ A)] :
    BddAbove ((fun P ↦ ∑ y : LabelVec m, if y ∈ A then P y else 0) '' Pset) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  calc
    (∑ y : LabelVec m, if y ∈ A then P y else 0)
      ≤ ∑ y : LabelVec m, P y := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact (hPset.2 P hP).nonneg y
    _ = 1 := (hPset.2 P hP).sum_eq_one

private lemma prob_add_prob_compl {m : ℕ} {P : LabelVec m → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) (A : Set (LabelVec m)) [DecidablePred (· ∈ A)] :
    (∑ y : LabelVec m, if y ∈ A then P y else 0) +
      (∑ y : LabelVec m, if y ∈ Aᶜ then P y else 0) = 1 := by
  rw [← Finset.sum_add_distrib, ← hP.sum_eq_one]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ A <;> simp [hy]

/-- Conjugacy between lower and upper probabilities: $\underline{P}(A) = 1 - \overline{P}(A^c)$. -/
theorem lowerProb_eq_one_sub_upperProb_compl {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (A : Set (LabelVec m)) [DecidablePred (· ∈ A)] :
    lowerProb Pset A = 1 - upperProb Pset Aᶜ := by
  rw [lowerProb_def, upperProb_def]
  obtain ⟨P₀, hP₀⟩ := hPset.1
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le ⟨_, ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hsum := prob_add_prob_compl (hPset.2 P hP) A
    have hle := csInf_le (bddBelow_probImage hPset A) ⟨P, hP, rfl⟩
    linarith
  · refine le_csInf ⟨_, ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hsum := prob_add_prob_compl (hPset.2 P hP) A
    have hle := le_csSup (bddAbove_probImage hPset Aᶜ) ⟨P, hP, rfl⟩
    linarith

/-- Lower expectation $\underline{\mathbb{E}}[f] = \inf_{P \in \mathscr{P}} \mathbb{E}_P[f]$
of a real-valued function $f : \mathscr{Y} \to \mathbb{R}$. -/
@[expose] noncomputable def lowerExp {m : ℕ} (Pset : Set (LabelVec m → ℝ))
    (f : LabelVec m → ℝ) : ℝ :=
  sInf ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset)

/-- Unfolding formula for `lowerExp`. -/
lemma lowerExp_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (f : LabelVec m → ℝ) :
    lowerExp Pset f = sInf ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset) :=
  rfl

/-- Upper expectation $\overline{\mathbb{E}}[f] = \sup_{P \in \mathscr{P}} \mathbb{E}_P[f]$
of a real-valued function $f : \mathscr{Y} \to \mathbb{R}$. -/
@[expose] noncomputable def upperExp {m : ℕ} (Pset : Set (LabelVec m → ℝ))
    (f : LabelVec m → ℝ) : ℝ :=
  sSup ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset)

/-- Unfolding formula for `upperExp`. -/
lemma upperExp_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (f : LabelVec m → ℝ) :
    upperExp Pset f = sSup ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset) :=
  rfl

private lemma mul_le_abs_of_isProbDist {m : ℕ} {P : LabelVec m → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) (r : ℝ) (y : LabelVec m) :
    P y * r ≤ |r| := by
  calc
    P y * r ≤ P y * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) (hP.nonneg y)
    _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right (hP.le_one y) (abs_nonneg r)
    _ = |r| := one_mul |r|

/-- The expectation image over a probability set is bounded below. -/
lemma bddBelow_expImage {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (f : LabelVec m → ℝ) :
    BddBelow ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset) := by
  refine ⟨∑ y : LabelVec m, -|f y|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have h := mul_le_abs_of_isProbDist (hPset.2 P hP) (-f y) y
  rw [abs_neg] at h
  linarith

/-- The expectation image over a probability set is bounded above. -/
lemma bddAbove_expImage {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (f : LabelVec m → ℝ) :
    BddAbove ((fun P ↦ ∑ y : LabelVec m, P y * f y) '' Pset) := by
  refine ⟨∑ y : LabelVec m, |f y|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact Finset.sum_le_sum fun y _ ↦ mul_le_abs_of_isProbDist (hPset.2 P hP) (f y) y

/-- Conjugacy between lower and upper expectations:
$\underline{\mathbb{E}}[f] = -\overline{\mathbb{E}}[-f]$. -/
theorem lowerExp_eq_neg_upperExp_neg {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (f : LabelVec m → ℝ) :
    lowerExp Pset f = - upperExp Pset (-f) := by
  rw [lowerExp_def, upperExp_def]
  obtain ⟨P₀, hP₀⟩ := hPset.1
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le ⟨_, ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle := csInf_le (bddBelow_expImage hPset f) ⟨P, hP, rfl⟩
    have hneg : (∑ y : LabelVec m, P y * (-f) y) = - ∑ y : LabelVec m, P y * f y := by
      simp [Finset.sum_neg_distrib]
    linarith
  · refine le_csInf ⟨_, ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle := le_csSup (bddAbove_expImage hPset (-f)) ⟨P, hP, rfl⟩
    have hneg : (∑ y : LabelVec m, P y * (-f) y) = - ∑ y : LabelVec m, P y * f y := by
      simp [Finset.sum_neg_distrib]
    linarith

/-- E-admissibility prediction set $\hat{\mathbb{R}}^E_{\ell, \mathscr{P}}$: rankings that are
Bayes-optimal for at least one distribution $P \in \mathscr{P}$. -/
@[expose] def eAdmissibleSet {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) : Set (Ranking m) :=
  {σ | ∃ P ∈ Pset, IsBayesOptimal P ℓ σ}

/-- Unfolding formula for `eAdmissibleSet`. -/
lemma eAdmissibleSet_def {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) :
    eAdmissibleSet ℓ Pset = {σ | ∃ P ∈ Pset, IsBayesOptimal P ℓ σ} :=
  rfl

/-- Membership characterization for `eAdmissibleSet`. -/
@[simp, grind =]
lemma mem_eAdmissibleSet_iff {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) (σ : Ranking m) :
    σ ∈ eAdmissibleSet ℓ Pset ↔ ∃ P ∈ Pset, IsBayesOptimal P ℓ σ :=
  Iff.rfl

/-- Strict partial order $\sigma_1 \sqsupset_{\ell, \mathscr{P}} \sigma_2$ of Maximality:
$\underline{\mathbb{E}}[\ell(\sigma_2, \cdot) - \ell(\sigma_1, \cdot)] > 0$. -/
@[expose] def MaximalPref {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) (σ₁ σ₂ : Ranking m) : Prop :=
  0 < lowerExp Pset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y)

/-- Unfolding formula for `MaximalPref`. -/
lemma maximalPref_def {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) (σ₁ σ₂ : Ranking m) :
    MaximalPref ℓ Pset σ₁ σ₂ = (0 < lowerExp Pset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y)) :=
  rfl

/-- Characterization of `MaximalPref` via lower expectation of loss differences. -/
@[simp, grind =]
lemma maximalPref_iff {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) (σ₁ σ₂ : Ranking m) :
    MaximalPref ℓ Pset σ₁ σ₂ ↔ 0 < lowerExp Pset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y) :=
  Iff.rfl

/-- Maximality preference `MaximalPref ℓ Pset` is irreflexive over any probability set. -/
theorem maximalPref_irrefl {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (ℓ : Ranking m → LabelVec m → ℝ) (σ : Ranking m) :
    ¬ MaximalPref ℓ Pset σ σ := by
  rw [maximalPref_iff, lowerExp_def]
  obtain ⟨P₀, hP₀⟩ := hPset.1
  have hle := csInf_le (bddBelow_expImage hPset (fun y ↦ ℓ σ y - ℓ σ y)) ⟨P₀, hP₀, rfl⟩
  have hzero : (∑ y : LabelVec m, P₀ y * (ℓ σ y - ℓ σ y)) = 0 := by simp
  linarith

/-- Maximality preference `MaximalPref ℓ Pset` is asymmetric over any probability set. -/
theorem maximalPref_asymm {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (ℓ : Ranking m → LabelVec m → ℝ) {σ₁ σ₂ : Ranking m}
    (h₁₂ : MaximalPref ℓ Pset σ₁ σ₂) :
    ¬ MaximalPref ℓ Pset σ₂ σ₁ := by
  intro h₂₁
  rw [maximalPref_iff, lowerExp_def] at h₁₂ h₂₁
  obtain ⟨P₀, hP₀⟩ := hPset.1
  have hle₁ := csInf_le (bddBelow_expImage hPset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y)) ⟨P₀, hP₀, rfl⟩
  have hle₂ := csInf_le (bddBelow_expImage hPset (fun y ↦ ℓ σ₁ y - ℓ σ₂ y)) ⟨P₀, hP₀, rfl⟩
  have hsum :
      (∑ y : LabelVec m, P₀ y * (ℓ σ₂ y - ℓ σ₁ y)) +
        (∑ y : LabelVec m, P₀ y * (ℓ σ₁ y - ℓ σ₂ y)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    ring
  linarith

/-- Maximality preference `MaximalPref ℓ Pset` is transitive over any probability set. -/
theorem maximalPref_trans {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    (ℓ : Ranking m → LabelVec m → ℝ) {σ₁ σ₂ σ₃ : Ranking m}
    (h₁₂ : MaximalPref ℓ Pset σ₁ σ₂) (h₂₃ : MaximalPref ℓ Pset σ₂ σ₃) :
    MaximalPref ℓ Pset σ₁ σ₃ := by
  rw [maximalPref_iff, lowerExp_def] at h₁₂ h₂₃ ⊢
  obtain ⟨P₀, hP₀⟩ := hPset.1
  have hne :
      ((fun P ↦ ∑ y : LabelVec m, P y * (ℓ σ₃ y - ℓ σ₁ y)) '' Pset).Nonempty :=
    ⟨_, ⟨P₀, hP₀, rfl⟩⟩
  have hle :
      lowerExp Pset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y) + lowerExp Pset (fun y ↦ ℓ σ₃ y - ℓ σ₂ y) ≤
        sInf ((fun P ↦ ∑ y : LabelVec m, P y * (ℓ σ₃ y - ℓ σ₁ y)) '' Pset) := by
    refine le_csInf hne ?_
    rintro _ ⟨P, hP, rfl⟩
    have h1 := csInf_le (bddBelow_expImage hPset (fun y ↦ ℓ σ₂ y - ℓ σ₁ y)) ⟨P, hP, rfl⟩
    have h2 := csInf_le (bddBelow_expImage hPset (fun y ↦ ℓ σ₃ y - ℓ σ₂ y)) ⟨P, hP, rfl⟩
    have hadd :
        (∑ y : LabelVec m, P y * (ℓ σ₂ y - ℓ σ₁ y)) +
          (∑ y : LabelVec m, P y * (ℓ σ₃ y - ℓ σ₂ y)) =
        ∑ y : LabelVec m, P y * (ℓ σ₃ y - ℓ σ₁ y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [lowerExp_def, lowerExp_def]
    linarith
  rw [lowerExp_def, lowerExp_def] at hle
  linarith

/-- Maximality prediction set $\hat{\mathbb{R}}^M_{\ell, \mathscr{P}}$: rankings $\sigma$ not
strictly dominated by any $\sigma'$ under `MaximalPref`. -/
@[expose] def maximalSet {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) : Set (Ranking m) :=
  {σ | ∀ σ' : Ranking m, ¬ MaximalPref ℓ Pset σ' σ}

/-- Unfolding formula for `maximalSet`. -/
lemma maximalSet_def {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) :
    maximalSet ℓ Pset = {σ | ∀ σ' : Ranking m, ¬ MaximalPref ℓ Pset σ' σ} :=
  rfl

/-- Membership characterization for `maximalSet`. -/
@[simp, grind =]
lemma mem_maximalSet_iff {m : ℕ} (ℓ : Ranking m → LabelVec m → ℝ)
    (Pset : Set (LabelVec m → ℝ)) (σ : Ranking m) :
    σ ∈ maximalSet ℓ Pset ↔ ∀ σ' : Ranking m, ¬ MaximalPref ℓ Pset σ' σ :=
  Iff.rfl

/-- **Troffaes's inclusion**: for any probability set $\mathscr{P}$ and loss function $\ell$,
every E-admissible ranking belongs to the maximality set:
$\hat{\mathbb{R}}^E_{\ell, \mathscr{P}} \subseteq \hat{\mathbb{R}}^M_{\ell, \mathscr{P}}$. -/
theorem eAdmissibleSet_subset_maximalSet {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (ℓ : Ranking m → LabelVec m → ℝ) :
    eAdmissibleSet ℓ Pset ⊆ maximalSet ℓ Pset := by
  intro σ hσ
  rw [mem_eAdmissibleSet_iff] at hσ
  rcases hσ with ⟨P, hP, hopt⟩
  rw [mem_maximalSet_iff]
  intro σ' hpref
  rw [maximalPref_iff] at hpref
  have hle : lowerExp Pset (fun y ↦ ℓ σ y - ℓ σ' y) ≤
      ∑ y : LabelVec m, P y * (ℓ σ y - ℓ σ' y) :=
    csInf_le (bddBelow_expImage hPset _) ⟨P, hP, rfl⟩
  have hdiff : (∑ y : LabelVec m, P y * (ℓ σ y - ℓ σ' y)) =
      expectedLoss P ℓ σ - expectedLoss P ℓ σ' := by
    simp [expectedLoss, mul_sub, Finset.sum_sub_distrib]
  have hopt' : expectedLoss P ℓ σ ≤ expectedLoss P ℓ σ' := hopt σ'
  linarith

/-- Non-emptiness of the E-admissibility prediction set $\hat{\mathbb{R}}^E_{\ell, \mathscr{P}}$
for any probability set $\mathscr{P}$ and loss function $\ell$. -/
theorem eAdmissibleSet_nonempty {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (ℓ : Ranking m → LabelVec m → ℝ) :
    (eAdmissibleSet ℓ Pset).Nonempty := by
  obtain ⟨P, hP⟩ := hPset.1
  have huniv : (Finset.univ : Finset (Ranking m)).Nonempty :=
    ⟨Equiv.refl (Fin m), Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ (expectedLoss P ℓ) huniv
  refine ⟨σ, ?_⟩
  rw [mem_eAdmissibleSet_iff]
  refine ⟨P, hP, fun σ' ↦ hmin σ' (Finset.mem_univ σ')⟩

/-- Non-emptiness of the Maximality prediction set $\hat{\mathbb{R}}^M_{\ell, \mathscr{P}}$
for any probability set $\mathscr{P}$ and loss function $\ell$. -/
theorem maximalSet_nonempty {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (ℓ : Ranking m → LabelVec m → ℝ) :
    (maximalSet ℓ Pset).Nonempty :=
  (eAdmissibleSet_nonempty hPset ℓ).mono (eAdmissibleSet_subset_maximalSet hPset ℓ)

private lemma isProbDist_convex_comb {m : ℕ} {P₀ P₁ : LabelVec m → ℝ}
    (h₀ : ProbabilityTheory.IsProbDist P₀) (h₁ : ProbabilityTheory.IsProbDist P₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityTheory.IsProbDist (a • P₀ + b • P₁) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₀.nonneg y)) (mul_nonneg hb (h₁.nonneg y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₀.sum_eq_one, h₁.sum_eq_one, mul_one, hab]

/-- Concrete non-vacuity witness on binary label vectors of dimension $2$: the line segment
between two distinct Dirac distributions on `LabelVec 2` is a nontrivial convex credal set. -/
theorem exists_isCredalSet_fin_two :
    ∃ Pset : Set (LabelVec 2 → ℝ), IsCredalSet Pset ∧ ∃ P₁ ∈ Pset, ∃ P₂ ∈ Pset, P₁ ≠ P₂ := by
  let y₀ : LabelVec 2 := fun _ ↦ false
  let y₁ : LabelVec 2 := fun _ ↦ true
  let P₀ : LabelVec 2 → ℝ := Pi.single y₀ 1
  let P₁ : LabelVec 2 → ℝ := Pi.single y₁ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ := ProbabilityTheory.isProbDist_pi_single y₀
  have h₁ : ProbabilityTheory.IsProbDist P₁ := ProbabilityTheory.isProbDist_pi_single y₁
  refine ⟨segment ℝ P₀ P₁, ⟨⟨⟨P₀, left_mem_segment ℝ P₀ P₁⟩, ?_⟩, convex_segment P₀ P₁⟩,
    P₀, left_mem_segment ℝ P₀ P₁, P₁, right_mem_segment ℝ P₀ P₁, ?_⟩
  · intro P hP
    rw [segment_eq_image'] at hP
    rcases hP with ⟨t, ht, rfl⟩
    have hsub : (1 - t) • P₀ + t • P₁ = P₀ + t • (P₁ - P₀) := by
      ext y
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    dsimp only
    rw [← hsub]
    exact isProbDist_convex_comb h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · intro heq
    have hy : y₀ ≠ y₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
    have hval := congrFun heq y₀
    simp [P₀, P₁, hy] at hval

attribute [nolint defsWithUnderscore] LabelVec Ranking Prefers reverseRanking disagreementSet
  agreementSet exaSigma1 exaSigma2 expectedLoss IsBayesOptimal PrecisePref IsProbSet IsCredalSet
  lowerProb upperProb lowerExp upperExp eAdmissibleSet MaximalPref maximalSet

end Papers.arxiv_2210_08576
