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

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Data.Fin.VecNotation

/-!
# Multi-Label Boolean Vectors, Credal Sets, and Skeptical Decision Criteria

This module formalizes the foundational multi-label carriers, marginal probabilities, partial
vector representations, expected-loss preference orders, and imprecise-probabilistic decision
rules from `arXiv:2205.00662v1` under standard Lean axioms.

Boolean label vectors $\mathcal{Y} = \{0, 1\}^m$ are represented by `ι → Bool` (specializing to
`Fin m → Bool`), partial binary vectors $\mathfrak{Y} = \{0, 1, *\}^m$ by the canonical hypercube
face type `Subcube ι` (`PaperLib.Combinatorics.CubicalComplex.Subcube.Basic`), and finite
probability distributions by `ProbabilityTheory.IsProbDist`
(`PaperLib.Probability.ProbabilityMassFunction.Basic`).

## Main declarations

- `Papers.«arxiv-2205.00662».complVec`, `Papers.«arxiv-2205.00662».restrictVec`,
  `Papers.«arxiv-2205.00662».diffIndices`, `Papers.«arxiv-2205.00662».eqIndices`,
  `Papers.«arxiv-2205.00662».marginalProb`, `Papers.«arxiv-2205.00662».subvectorProb`,
  `Papers.«arxiv-2205.00662».partialVectorSets`: Boolean vector complement, coordinate restriction,
  disagreement/agreement index sets, marginal probabilities, and family of partial-vector subsets.
- `Papers.«arxiv-2205.00662».expectedLoss`, `Papers.«arxiv-2205.00662».optimalPredictions`,
  `Papers.«arxiv-2205.00662».precisePrefers`, `Papers.«arxiv-2205.00662».lowerExp`,
  `Papers.«arxiv-2205.00662».upperExp`: precise expected loss, complete expected-loss preorder, and
  credal lower/upper expectations.
- `Papers.«arxiv-2205.00662».eAdmissible`, `Papers.«arxiv-2205.00662».credalDominates`,
  `Papers.«arxiv-2205.00662».maximality`, `Papers.«arxiv-2205.00662».intervalDominance`,
  `Papers.«arxiv-2205.00662».gammaMinimax`, `Papers.«arxiv-2205.00662».gammaMinimin`: skeptical and
  precisely-valued decision rules over credal sets, together with monotonicity
  (`Papers.«arxiv-2205.00662».eAdmissible_mono`, `Papers.«arxiv-2205.00662».maximality_mono`,
  `Papers.«arxiv-2205.00662».intervalDominance_mono`), the general inclusion chain
  `Papers.«arxiv-2205.00662».eAdmissible_subset_maximality`,
  `Papers.«arxiv-2205.00662».maximality_subset_intervalDominance`, convex-hull properties
  (`Papers.«arxiv-2205.00662».eAdmissible_subset_eAdmissible_convexHull`,
  `Papers.«arxiv-2205.00662».decisionCriteria_convexHull`), and the non-vacuity witness
  `Papers.«arxiv-2205.00662».decisionCriteria_nonVacuity`.

## Source correspondence

- `ML_BR_optimal.tex`, `\label{sec:prel}` (lines 156–185): `complVec`, `restrictVec`,
  `diffIndices`, `eqIndices`, `marginalProb`, `subvectorProb`, `partialVectorSets`,
  `antiDiagFin2`, `antiDiagFin2_not_mem_partialVectorSets`.
- `ML_BR_optimal.tex`, `\label{eq:minexpe}`, `\label{eq:compaprec}` (lines 198–206):
  `expectedLoss`, `optimalPredictions`, `precisePrefers`, `precisePrefers_refl`,
  `precisePrefers_trans`, `precisePrefers_total`,
  `forall_precisePrefers_iff_mem_optimalPredictions`.
- `ML_BR_optimal.tex`, `\label{def:E-adm}`, `\label{eq:E-adm-set}` (lines 219–223):
  `eAdmissible`, `mem_eAdmissible_iff`, `optimalPredictions_subset_eAdmissible`,
  `eAdmissible_subset_eAdmissible_convexHull`.
- `ML_BR_optimal.tex`, `\label{def:maxi}`, `\label{eq:compaIP}`, `\label{eq:maximalset}`
  (lines 225–233): `lowerExp`, `credalDominates`, `maximality`, `credalDominates_irrefl`,
  `credalDominates_asymm`, `credalDominates_trans`, `eAdmissible_mono`, `maximality_mono`,
  `eAdmissible_subset_maximality`.
- `appendix_proofs.tex`, `\label{app:other_dec_crit}`, `\label{def:minmax}`, `\label{def:minmin}`
  (lines 5–39): `upperExp`, `intervalDominance`, `intervalDominance_mono`,
  `maximality_subset_intervalDominance`, `gammaMinimax`, `gammaMinimin`.
- Joint-hypothesis non-vacuity witness for Section 2.2 & Appendix B (`ML_BR_optimal.tex`,
  `\label{def:E-adm}`, `\label{def:maxi}`; `appendix_proofs.tex`, `\label{app:other_dec_crit}`):
  `decisionCriteria_nonVacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Boolean label vectors, marginals, and partial vectors -/

section BooleanVectors

variable {ι : Type*}

/-- Pointwise Boolean negation $\overline{\bm{y}}$ of a binary vector or partial assignment. -/
def complVec (y : ι → Bool) : ι → Bool :=
  fun i ↦ !y i

lemma complVec_def (y : ι → Bool) : complVec y = fun i ↦ !y i := rfl

@[simp, grind =]
lemma complVec_apply (y : ι → Bool) (i : ι) : complVec y i = !y i := rfl

@[simp]
lemma complVec_complVec (y : ι → Bool) : complVec (complVec y) = y := by
  ext i
  simp

/-- Restriction $\bm{y}_{\mathcal{I}}$ of a binary vector `y : ι → Bool` to a finite coordinate
subset `I : Finset ι`. -/
def restrictVec (I : Finset ι) (y : ι → Bool) : I → Bool :=
  fun i ↦ y i.1

lemma restrictVec_def (I : Finset ι) (y : ι → Bool) :
    restrictVec I y = fun i ↦ y i.1 := rfl

@[simp, grind =]
lemma restrictVec_apply (I : Finset ι) (y : ι → Bool) (i : I) :
    restrictVec I y i = y i.1 := rfl

/-- The set of coordinates $\mathcal{I}_{\bm{y}^1 \neq \bm{y}^2} = \{i \mid y^1_i \neq y^2_i\}$ on
which two binary vectors disagree. -/
def diffIndices [Fintype ι] (y₁ y₂ : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ y₁ i ≠ y₂ i

lemma diffIndices_def [Fintype ι] (y₁ y₂ : ι → Bool) :
    diffIndices y₁ y₂ = Finset.univ.filter fun i ↦ y₁ i ≠ y₂ i := rfl

@[simp, grind =]
lemma mem_diffIndices_iff [Fintype ι] {y₁ y₂ : ι → Bool} {i : ι} :
    i ∈ diffIndices y₁ y₂ ↔ y₁ i ≠ y₂ i := by
  simp [diffIndices_def]

/-- The set of coordinates $\mathcal{I}_{\bm{y}^1 = \bm{y}^2} = \{i \mid y^1_i = y^2_i\}$ on which
two binary vectors agree. -/
def eqIndices [Fintype ι] (y₁ y₂ : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ y₁ i = y₂ i

lemma eqIndices_def [Fintype ι] (y₁ y₂ : ι → Bool) :
    eqIndices y₁ y₂ = Finset.univ.filter fun i ↦ y₁ i = y₂ i := rfl

@[simp, grind =]
lemma mem_eqIndices_iff [Fintype ι] {y₁ y₂ : ι → Bool} {i : ι} :
    i ∈ eqIndices y₁ y₂ ↔ y₁ i = y₂ i := by
  simp [eqIndices_def]

/-- Single-label marginal probability $P(Y_i = b) = \sum_{\bm{y} : y_i = b} P(\bm{y})$. -/
def marginalProb [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (i : ι) (b : Bool) : ℝ :=
  ∑ y : ι → Bool, if y i = b then P y else 0

lemma marginalProb_def [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    marginalProb P i b = ∑ y : ι → Bool, if y i = b then P y else 0 := rfl

/-- For any function $P : (\iota \to \mathrm{Bool}) \to \mathbb{R}$, the two coordinate marginals
at label `i` sum to the total mass $\sum_{\bm{y}} P(\bm{y})$. -/
theorem marginalProb_add_not [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    marginalProb P i b + marginalProb P i (!b) = ∑ y : ι → Bool, P y := by
  simp only [marginalProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  cases hy : y i <;> cases b <;> simp

/-- For a probability distribution $P$ on $\iota \to \mathrm{Bool}$, $P(Y_i = b) + P(Y_i = \neg b)
= 1$. -/
theorem marginalProb_add_not_eq_one [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ℝ}
    (hP : IsProbDist P) (i : ι) (b : Bool) :
    marginalProb P i b + marginalProb P i (!b) = 1 := by
  rw [marginalProb_add_not, hP.sum_eq_one]

/-- Every coordinate marginal of a probability distribution lies in $[0, 1]$. -/
theorem marginalProb_mem_Icc [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ℝ}
    (hP : IsProbDist P) (i : ι) (b : Bool) :
    marginalProb P i b ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ b', 0 ≤ marginalProb P i b' := fun b' ↦
    Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hP.nonneg y; exact le_rfl]
  have hsum := marginalProb_add_not_eq_one hP i b
  exact ⟨h0 b, by linarith [h0 (!b)]⟩

/-- Marginal probability $P(\bm{Y}_{\mathcal{I}} = \bm{b}_{\mathcal{I}}) =
\sum_{\bm{y}_{\mathcal{I}} = \bm{b}_{\mathcal{I}}} P(\bm{y})$ of a partial assignment over a subset
of label indices `I : Finset ι`. -/
def subvectorProb [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (I : Finset ι)
    (b : I → Bool) : ℝ :=
  ∑ y : ι → Bool, if restrictVec I y = b then P y else 0

lemma subvectorProb_def [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (I : Finset ι)
    (b : I → Bool) :
    subvectorProb P I b = ∑ y : ι → Bool, if restrictVec I y = b then P y else 0 := rfl

/-- Over a singleton index set `{i}`, `subvectorProb` coincides with `marginalProb`. -/
theorem subvectorProb_singleton [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ℝ) (i : ι)
    (b : Bool) :
    subvectorProb P {i} (fun _ ↦ b) = marginalProb P i b := by
  rw [subvectorProb_def, marginalProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (restrictVec {i} y = fun _ ↦ b) ↔ y i = b := by
    constructor
    · intro h
      exact congrFun h ⟨i, Finset.mem_singleton_self i⟩
    · intro h
      ext ⟨j, hj⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      exact h
  by_cases hy : y i = b
  · have hr : restrictVec {i} y = fun _ ↦ b := heq.mpr hy
    simp [hr, hy]
  · have hr : restrictVec {i} y ≠ fun _ ↦ b := mt heq.mp hy
    simp [hr, hy]

/-- The family $\mathfrak{Y} \subseteq \wp(\mathcal{Y})$ of subsets of Boolean vectors induced by
partial vectors `c : Subcube ι` (`none` representing an abstained coordinate `*`). -/
def partialVectorSets (ι : Type*) : Set (Set (ι → Bool)) :=
  range (@Subcube.verts ι)

lemma partialVectorSets_def (ι : Type*) :
    partialVectorSets ι = range (@Subcube.verts ι) := rfl

@[simp, grind =]
lemma mem_partialVectorSets_iff_exists {Y : Set (ι → Bool)} :
    Y ∈ partialVectorSets ι ↔ ∃ c : Subcube ι, c.verts = Y := Iff.rfl

/-- Anti-diagonal prediction set $\{(0, 1), (1, 0)\} \subseteq \{0, 1\}^2$ illustrating a partial
prediction not representable by any partial vector in $\mathfrak{Y}$. -/
def antiDiagFin2 : Set (Fin 2 → Bool) :=
  {![false, true], ![true, false]}

lemma antiDiagFin2_def : antiDiagFin2 = {![false, true], ![true, false]} := rfl

/-- The subset $\{(0, 1), (1, 0)\} \subseteq \{0, 1\}^2$ cannot be expressed as an element of
$\mathfrak{Y}$, and the smallest partial vector containing it is the full space $\{0, 1\}^2$. -/
theorem antiDiagFin2_not_mem_partialVectorSets :
    antiDiagFin2 ∉ partialVectorSets (Fin 2) ∧
      ∀ c : Subcube (Fin 2), antiDiagFin2 ⊆ c.verts → c = ⊤ := by
  have htop : ∀ c : Subcube (Fin 2), antiDiagFin2 ⊆ c.verts → c = ⊤ := by
    intro c hc
    have h01 : ![false, true] ∈ c.verts := hc (by simp [antiDiagFin2_def])
    have h10 : ![true, false] ∈ c.verts := hc (by simp [antiDiagFin2_def])
    apply Subcube.ext
    intro i
    fin_cases i
    · change c 0 = none
      cases h : c 0 with
      | none => rfl
      | some b => exact absurd ((h01 0 b h).trans (h10 0 b h).symm) (by simp)
    · change c 1 = none
      cases h : c 1 with
      | none => rfl
      | some b => exact absurd ((h01 1 b h).trans (h10 1 b h).symm) (by simp)
  refine ⟨?_, htop⟩
  rintro ⟨c, hc⟩
  have hc_top : c = ⊤ := htop c hc.symm.subset
  subst hc_top
  have h00 : (![false, false] : Fin 2 → Bool) ∈ (⊤ : Subcube (Fin 2)).verts := by simp
  rw [hc, antiDiagFin2_def] at h00
  rcases h00 with h | h
  · have := congrFun h 1; simp at this
  · have := congrFun h 0; simp at this

end BooleanVectors

/-! ### Expected loss, complete preorder, and skeptical decision criteria -/

section DecisionCriteria

variable {α β : Type*} [Fintype β]

/-- Expected loss $\mathbb{E}_P[\ell(a, \cdot)] = \sum_{y} P(y)\,\ell(a, y)$ of prediction `a`
under mass function `P` and loss `ℓ`. -/
def expectedLoss (ℓ : α → β → ℝ) (P : β → ℝ) (a : α) : ℝ :=
  ∑ y : β, P y * ℓ a y

lemma expectedLoss_def (ℓ : α → β → ℝ) (P : β → ℝ) (a : α) :
    expectedLoss ℓ P a = ∑ y : β, P y * ℓ a y := rfl

@[simp, grind =]
lemma expectedLoss_apply (ℓ : α → β → ℝ) (P : β → ℝ) (a : α) :
    expectedLoss ℓ P a = ∑ y : β, P y * ℓ a y := rfl

/-- Set of optimal predictions $\arg\min_{a' \in \alpha} \mathbb{E}_P[\ell(a', \cdot)]$ minimizing
expected loss under a precise distribution `P`. -/
def optimalPredictions (ℓ : α → β → ℝ) (P : β → ℝ) : Set α :=
  {a | ∀ a', expectedLoss ℓ P a ≤ expectedLoss ℓ P a'}

lemma optimalPredictions_def (ℓ : α → β → ℝ) (P : β → ℝ) :
    optimalPredictions ℓ P = {a | ∀ a', expectedLoss ℓ P a ≤ expectedLoss ℓ P a'} := rfl

@[simp, grind =]
lemma mem_optimalPredictions_iff {ℓ : α → β → ℝ} {P : β → ℝ} {a : α} :
    a ∈ optimalPredictions ℓ P ↔ ∀ a', expectedLoss ℓ P a ≤ expectedLoss ℓ P a' := Iff.rfl

/-- Precise expected-loss preference relation $a_2 \succeq_\ell^P a_1$, holding when exchanging
$a_1$ for $a_2$ yields nonnegative expected loss reduction
$\sum_y P(y)(\ell(a_1, y) - \ell(a_2, y)) \ge 0$. -/
def precisePrefers (ℓ : α → β → ℝ) (P : β → ℝ) (a₂ a₁ : α) : Prop :=
  0 ≤ ∑ y : β, P y * (ℓ a₁ y - ℓ a₂ y)

lemma precisePrefers_def (ℓ : α → β → ℝ) (P : β → ℝ) (a₂ a₁ : α) :
    precisePrefers ℓ P a₂ a₁ = (0 ≤ ∑ y : β, P y * (ℓ a₁ y - ℓ a₂ y)) := rfl

/-- Linearity rewrites $a_2 \succeq_\ell^P a_1$ as $\mathbb{E}_P[\ell(a_2, \cdot)] \le
\mathbb{E}_P[\ell(a_1, \cdot)]$. -/
@[simp, grind =]
theorem precisePrefers_iff_expectedLoss_le {ℓ : α → β → ℝ} {P : β → ℝ} {a₂ a₁ : α} :
    precisePrefers ℓ P a₂ a₁ ↔ expectedLoss ℓ P a₂ ≤ expectedLoss ℓ P a₁ := by
  have hlin : (∑ y : β, P y * (ℓ a₁ y - ℓ a₂ y)) = expectedLoss ℓ P a₁ - expectedLoss ℓ P a₂ := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [precisePrefers_def, hlin, sub_nonneg]

/-- The precise preference relation $\succeq_\ell^P$ is reflexive. -/
theorem precisePrefers_refl (ℓ : α → β → ℝ) (P : β → ℝ) (a : α) :
    precisePrefers ℓ P a a := by
  simp

/-- The precise preference relation $\succeq_\ell^P$ is transitive. -/
theorem precisePrefers_trans {ℓ : α → β → ℝ} {P : β → ℝ} {a₃ a₂ a₁ : α}
    (h₃₂ : precisePrefers ℓ P a₃ a₂) (h₂₁ : precisePrefers ℓ P a₂ a₁) :
    precisePrefers ℓ P a₃ a₁ := by
  rw [precisePrefers_iff_expectedLoss_le] at *
  exact h₃₂.trans h₂₁

/-- The precise preference relation $\succeq_\ell^P$ is complete (total). -/
theorem precisePrefers_total (ℓ : α → β → ℝ) (P : β → ℝ) (a₁ a₂ : α) :
    precisePrefers ℓ P a₁ a₂ ∨ precisePrefers ℓ P a₂ a₁ := by
  simp only [precisePrefers_iff_expectedLoss_le]
  exact le_total _ _

/-- Because $\succeq_\ell^P$ is a complete preorder, its greatest/undominated elements coincide
with expected-loss minimizers `optimalPredictions ℓ P`. -/
theorem forall_precisePrefers_iff_mem_optimalPredictions {ℓ : α → β → ℝ} {P : β → ℝ} {a : α} :
    (∀ a', precisePrefers ℓ P a a') ↔ a ∈ optimalPredictions ℓ P := by
  simp

/-- Lower expectation $\underline{\mathbb{E}}_{\mathcal{P}}[g] = \inf_{P \in \mathcal{P}}
\sum_y P(y)\,g(y)$ across a set of distributions `𝓟`. -/
noncomputable def lowerExp (𝓟 : Set (β → ℝ)) (g : β → ℝ) : ℝ :=
  sInf ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟)

lemma lowerExp_def (𝓟 : Set (β → ℝ)) (g : β → ℝ) :
    lowerExp 𝓟 g = sInf ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟) := rfl

@[simp]
lemma lowerExp_singleton (P : β → ℝ) (g : β → ℝ) :
    lowerExp {P} g = ∑ y : β, P y * g y := by
  simp [lowerExp_def]

/-- Upper expectation $\overline{\mathbb{E}}_{\mathcal{P}}[g] = \sup_{P \in \mathcal{P}}
\sum_y P(y)\,g(y)$ across a set of distributions `𝓟`. -/
noncomputable def upperExp (𝓟 : Set (β → ℝ)) (g : β → ℝ) : ℝ :=
  sSup ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟)

lemma upperExp_def (𝓟 : Set (β → ℝ)) (g : β → ℝ) :
    upperExp 𝓟 g = sSup ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟) := rfl

@[simp]
lemma upperExp_singleton (P : β → ℝ) (g : β → ℝ) :
    upperExp {P} g = ∑ y : β, P y * g y := by
  simp [upperExp_def]

/-- Over any family of probability distributions on a finite space, expectations of `g` are bounded
below by $-\sum_y |g(y)|$. -/
theorem bddBelow_image_expectation {𝓟 : Set (β → ℝ)} (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    (g : β → ℝ) :
    BddBelow ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟) := by
  refine ⟨-(∑ y : β, |g y|), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hP' := hprob P hP
  have habs : |∑ y : β, P y * g y| ≤ ∑ y : β, |g y| := by
    calc
      |∑ y : β, P y * g y| ≤ ∑ y : β, |P y * g y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : β, P y * |g y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP'.nonneg y)]
      _ ≤ ∑ y : β, 1 * |g y| := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hP'.le_one y) (abs_nonneg _)
      _ = ∑ y : β, |g y| := by simp
  exact neg_le_of_abs_le habs

/-- Over any family of probability distributions on a finite space, expectations of `g` are bounded
above by $\sum_y |g(y)|$. -/
theorem bddAbove_image_expectation {𝓟 : Set (β → ℝ)} (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    (g : β → ℝ) :
    BddAbove ((fun P : β → ℝ ↦ ∑ y : β, P y * g y) '' 𝓟) := by
  refine ⟨∑ y : β, |g y|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hP' := hprob P hP
  calc
    (∑ y : β, P y * g y) ≤ |∑ y : β, P y * g y| := le_abs_self _
    _ ≤ ∑ y : β, |P y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : β, P y * |g y| := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hP'.nonneg y)]
    _ ≤ ∑ y : β, 1 * |g y| := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hP'.le_one y) (abs_nonneg _)
    _ = ∑ y : β, |g y| := by simp

/-- Every distribution `P ∈ 𝓟` has expectation at least `lowerExp 𝓟 g`. -/
theorem lowerExp_le_of_mem {𝓟 : Set (β → ℝ)} (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    {P : β → ℝ} (hP : P ∈ 𝓟) (g : β → ℝ) :
    lowerExp 𝓟 g ≤ ∑ y : β, P y * g y :=
  csInf_le (bddBelow_image_expectation hprob g) ⟨P, hP, rfl⟩

/-- Every distribution `P ∈ 𝓟` has expectation at most `upperExp 𝓟 g`. -/
theorem le_upperExp_of_mem {𝓟 : Set (β → ℝ)} (hprob : ∀ P ∈ 𝓟, IsProbDist P)
    {P : β → ℝ} (hP : P ∈ 𝓟) (g : β → ℝ) :
    (∑ y : β, P y * g y) ≤ upperExp 𝓟 g :=
  le_csSup (bddAbove_image_expectation hprob g) ⟨P, hP, rfl⟩

/-- Conjugate duality $\underline{\mathbb{E}}_{\mathcal{P}}[g] =
-\overline{\mathbb{E}}_{\mathcal{P}}[-g]$ on any nonempty family of probability distributions. -/
theorem lowerExp_eq_neg_upperExp_neg {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (g : β → ℝ) :
    lowerExp 𝓟 g = -upperExp 𝓟 (-g) := by
  apply le_antisymm
  · rw [le_neg, upperExp_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle := lowerExp_le_of_mem hprob hP g
    have hneg : (∑ y : β, P y * (-g) y) = -(∑ y : β, P y * g y) := by
      simp [Finset.sum_neg_distrib]
    linarith
  · rw [lowerExp_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle := le_upperExp_of_mem hprob hP (-g)
    have hneg : (∑ y : β, P y * (-g) y) = -(∑ y : β, P y * g y) := by
      simp [Finset.sum_neg_distrib]
    linarith

/-- Passing to the convex hull `convexHull ℝ 𝓟` leaves `lowerExp` unchanged. -/
theorem lowerExp_convexHull {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (g : β → ℝ) :
    lowerExp (convexHull ℝ 𝓟) g = lowerExp 𝓟 g := by
  have hprob_hull : ∀ P ∈ convexHull ℝ 𝓟, IsProbDist P := by
    have hconv : Convex ℝ {P : β → ℝ | IsProbDist P} := by
      intro P₁ hP₁ P₂ hP₂ a b ha hb hab
      rw [Set.mem_ofPred_eq, isProbDist_iff] at *
      refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hP₁.1 y)) (mul_nonneg hb (hP₂.1 y)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP₁.2, hP₂.2, mul_one, hab]
    exact fun P hP ↦ convexHull_min (show 𝓟 ⊆ {Q | IsProbDist Q} from hprob) hconv hP
  apply le_antisymm
  · rw [lowerExp_def, lowerExp_def]
    exact csInf_le_csInf (bddBelow_image_expectation hprob_hull g) (hne.image _)
      (image_mono (subset_convexHull ℝ 𝓟))
  · rw [lowerExp_def]
    refine le_csInf ((hne.mono (subset_convexHull ℝ 𝓟)).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    let S : Set (β → ℝ) := {Q : β → ℝ | lowerExp 𝓟 g ≤ ∑ y : β, Q y * g y}
    have hsub : 𝓟 ⊆ S := fun P hP ↦ lowerExp_le_of_mem hprob hP g
    have hconv : Convex ℝ S := by
      intro P₁ hP₁ P₂ hP₂ a b ha hb hab
      change lowerExp 𝓟 g ≤ ∑ y : β, (a * P₁ y + b * P₂ y) * g y
      have hlin : (∑ y : β, (a * P₁ y + b * P₂ y) * g y) =
          a * (∑ y : β, P₁ y * g y) + b * (∑ y : β, P₂ y * g y) := by
        simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      calc
        lowerExp 𝓟 g = (a + b) * lowerExp 𝓟 g := by rw [hab, one_mul]
        _ = a * lowerExp 𝓟 g + b * lowerExp 𝓟 g := add_mul a b _
        _ ≤ a * (∑ y : β, P₁ y * g y) + b * (∑ y : β, P₂ y * g y) :=
          add_le_add (mul_le_mul_of_nonneg_left hP₁ ha) (mul_le_mul_of_nonneg_left hP₂ hb)
    exact convexHull_min hsub hconv hQ

/-- Passing to the convex hull `convexHull ℝ 𝓟` leaves `upperExp` unchanged. -/
theorem upperExp_convexHull {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (g : β → ℝ) :
    upperExp (convexHull ℝ 𝓟) g = upperExp 𝓟 g := by
  have hprob_hull : ∀ P ∈ convexHull ℝ 𝓟, IsProbDist P := by
    have hconv : Convex ℝ {P : β → ℝ | IsProbDist P} := by
      intro P₁ hP₁ P₂ hP₂ a b ha hb hab
      rw [Set.mem_ofPred_eq, isProbDist_iff] at *
      refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hP₁.1 y)) (mul_nonneg hb (hP₂.1 y)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP₁.2, hP₂.2, mul_one, hab]
    exact fun P hP ↦ convexHull_min (show 𝓟 ⊆ {Q | IsProbDist Q} from hprob) hconv hP
  have h1 := lowerExp_convexHull hne hprob (-g)
  rw [lowerExp_eq_neg_upperExp_neg (hne.mono (subset_convexHull ℝ 𝓟)) hprob_hull,
    lowerExp_eq_neg_upperExp_neg hne hprob, neg_neg] at h1
  linarith

/-- E-admissibility $\hat{\mathbb{Y}}^E_{\ell,\mathcal{P}}$: the set of predictions minimizing
expected loss under at least one distribution $P \in \mathcal{P}$. -/
def eAdmissible (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) : Set α :=
  {a | ∃ P ∈ 𝓟, a ∈ optimalPredictions ℓ P}

lemma eAdmissible_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    eAdmissible ℓ 𝓟 = {a | ∃ P ∈ 𝓟, a ∈ optimalPredictions ℓ P} := rfl

@[simp, grind =]
lemma mem_eAdmissible_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a : α} :
    a ∈ eAdmissible ℓ 𝓟 ↔ ∃ P ∈ 𝓟, a ∈ optimalPredictions ℓ P := Iff.rfl

/-- Strict credal preference $a \succ_\ell^{\mathcal{P}} a'$, holding when
$\underline{\mathbb{E}}_{\mathcal{P}}[\ell(a', \cdot) - \ell(a, \cdot)] > 0$. -/
def credalDominates (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) (a a' : α) : Prop :=
  0 < lowerExp 𝓟 (fun y ↦ ℓ a' y - ℓ a y)

lemma credalDominates_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) (a a' : α) :
    credalDominates ℓ 𝓟 a a' = (0 < lowerExp 𝓟 (fun y ↦ ℓ a' y - ℓ a y)) := rfl

@[simp, grind =]
lemma credalDominates_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a a' : α} :
    credalDominates ℓ 𝓟 a a' ↔ 0 < lowerExp 𝓟 (fun y ↦ ℓ a' y - ℓ a y) := Iff.rfl

/-- Maximality $\hat{\mathbb{Y}}^M_{\ell,\mathcal{P}}$: the set of predictions not strictly
dominated under $\succ_\ell^{\mathcal{P}}$ by any other prediction. -/
def maximality (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) : Set α :=
  {a | ¬ ∃ a', credalDominates ℓ 𝓟 a' a}

lemma maximality_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    maximality ℓ 𝓟 = {a | ¬ ∃ a', credalDominates ℓ 𝓟 a' a} := rfl

@[simp, grind =]
lemma mem_maximality_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a : α} :
    a ∈ maximality ℓ 𝓟 ↔ ¬ ∃ a', credalDominates ℓ 𝓟 a' a := Iff.rfl

/-- Interval dominance $\hat{Y}^{ID}_{\ell,\mathcal{P}}$: the set of predictions `a` for which no
other prediction `a'` has worst-case expected loss strictly below the best-case expected loss of
`a`. -/
def intervalDominance (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) : Set α :=
  {a | ¬ ∃ a', upperExp 𝓟 (ℓ a') < lowerExp 𝓟 (ℓ a)}

lemma intervalDominance_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    intervalDominance ℓ 𝓟 = {a | ¬ ∃ a', upperExp 𝓟 (ℓ a') < lowerExp 𝓟 (ℓ a)} := rfl

@[simp, grind =]
lemma mem_intervalDominance_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a : α} :
    a ∈ intervalDominance ℓ 𝓟 ↔ ¬ ∃ a', upperExp 𝓟 (ℓ a') < lowerExp 𝓟 (ℓ a) := Iff.rfl

/-- $\Gamma$-minimax rule $\hat{y}^{\Gamma_{\max}}_{\ell,\mathcal{P}}$: the set of predictions
minimizing the upper expected loss $\overline{\mathbb{E}}_{\mathcal{P}}[\ell(a, \cdot)]$. -/
def gammaMinimax (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) : Set α :=
  {a | ∀ a', upperExp 𝓟 (ℓ a) ≤ upperExp 𝓟 (ℓ a')}

lemma gammaMinimax_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    gammaMinimax ℓ 𝓟 = {a | ∀ a', upperExp 𝓟 (ℓ a) ≤ upperExp 𝓟 (ℓ a')} := rfl

@[simp, grind =]
lemma mem_gammaMinimax_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a : α} :
    a ∈ gammaMinimax ℓ 𝓟 ↔ ∀ a', upperExp 𝓟 (ℓ a) ≤ upperExp 𝓟 (ℓ a') := Iff.rfl

/-- $\Gamma$-minimin rule $\hat{y}^{\Gamma_{\min}}_{\ell,\mathcal{P}}$: the set of predictions
minimizing the lower expected loss $\underline{\mathbb{E}}_{\mathcal{P}}[\ell(a, \cdot)]$. -/
def gammaMinimin (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) : Set α :=
  {a | ∀ a', lowerExp 𝓟 (ℓ a) ≤ lowerExp 𝓟 (ℓ a')}

lemma gammaMinimin_def (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    gammaMinimin ℓ 𝓟 = {a | ∀ a', lowerExp 𝓟 (ℓ a) ≤ lowerExp 𝓟 (ℓ a')} := rfl

@[simp, grind =]
lemma mem_gammaMinimin_iff {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} {a : α} :
    a ∈ gammaMinimin ℓ 𝓟 ↔ ∀ a', lowerExp 𝓟 (ℓ a) ≤ lowerExp 𝓟 (ℓ a') := Iff.rfl

/-- Every prediction minimizing expected loss under some precise distribution `P ∈ 𝓟` is
guaranteed to lie in the E-admissible set. -/
theorem optimalPredictions_subset_eAdmissible (ℓ : α → β → ℝ) {𝓟 : Set (β → ℝ)}
    {P : β → ℝ} (hP : P ∈ 𝓟) :
    optimalPredictions ℓ P ⊆ eAdmissible ℓ 𝓟 :=
  fun _ ha ↦ ⟨P, hP, ha⟩

/-- Strict credal preference $\succ_\ell^{\mathcal{P}}$ is irreflexive on any nonempty family of
probability distributions. -/
theorem credalDominates_irrefl (ℓ : α → β → ℝ) {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) (a : α) :
    ¬ credalDominates ℓ 𝓟 a a := by
  obtain ⟨P, hP⟩ := hne
  intro hdom
  rw [credalDominates_iff] at hdom
  have hle := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a y - ℓ a y)
  have hz : (∑ y : β, P y * (ℓ a y - ℓ a y)) = 0 := by simp
  rw [hz] at hle
  exact not_lt_of_ge hle hdom

/-- Strict credal preference $\succ_\ell^{\mathcal{P}}$ is asymmetric on any nonempty family of
probability distributions. -/
theorem credalDominates_asymm {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) {a₁ a₂ : α}
    (h₁₂ : credalDominates ℓ 𝓟 a₁ a₂) :
    ¬ credalDominates ℓ 𝓟 a₂ a₁ := by
  obtain ⟨P, hP⟩ := hne
  intro h₂₁
  have hle₁ := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a₂ y - ℓ a₁ y)
  have hle₂ := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a₁ y - ℓ a₂ y)
  have hsum : (∑ y : β, P y * (ℓ a₂ y - ℓ a₁ y)) + (∑ y : β, P y * (ℓ a₁ y - ℓ a₂ y)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    ring
  rw [credalDominates_iff] at h₁₂ h₂₁
  linarith

/-- Strict credal preference $\succ_\ell^{\mathcal{P}}$ is transitive on any nonempty family of
probability distributions. -/
theorem credalDominates_trans {ℓ : α → β → ℝ} {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) {a₁ a₂ a₃ : α}
    (h₁₂ : credalDominates ℓ 𝓟 a₁ a₂) (h₂₃ : credalDominates ℓ 𝓟 a₂ a₃) :
    credalDominates ℓ 𝓟 a₁ a₃ := by
  rw [credalDominates_iff] at *
  have hle : lowerExp 𝓟 (fun y ↦ ℓ a₂ y - ℓ a₁ y) + lowerExp 𝓟 (fun y ↦ ℓ a₃ y - ℓ a₂ y) ≤
      lowerExp 𝓟 (fun y ↦ ℓ a₃ y - ℓ a₁ y) := by
    rw [lowerExp_def (𝓟 := 𝓟) (g := fun y ↦ ℓ a₃ y - ℓ a₁ y)]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have h₁ := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a₂ y - ℓ a₁ y)
    have h₂ := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a₃ y - ℓ a₂ y)
    have hsum : (∑ y : β, P y * (ℓ a₃ y - ℓ a₁ y)) =
        (∑ y : β, P y * (ℓ a₂ y - ℓ a₁ y)) + (∑ y : β, P y * (ℓ a₃ y - ℓ a₂ y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    linarith
  linarith

/-- Enlarging the credal set $\mathcal{P}_1 \subseteq \mathcal{P}_2$ enlarges the E-admissible
prediction set. -/
theorem eAdmissible_mono (ℓ : α → β → ℝ) {𝓟₁ 𝓟₂ : Set (β → ℝ)} (hsub : 𝓟₁ ⊆ 𝓟₂) :
    eAdmissible ℓ 𝓟₁ ⊆ eAdmissible ℓ 𝓟₂ :=
  fun _ ⟨P, hP, hopt⟩ ↦ ⟨P, hsub hP, hopt⟩

/-- Enlarging a nonempty credal set $\mathcal{P}_1 \subseteq \mathcal{P}_2$ of probability
distributions enlarges the maximality prediction set. -/
theorem maximality_mono (ℓ : α → β → ℝ) {𝓟₁ 𝓟₂ : Set (β → ℝ)} (hne₁ : 𝓟₁.Nonempty)
    (hprob₂ : ∀ P ∈ 𝓟₂, IsProbDist P) (hsub : 𝓟₁ ⊆ 𝓟₂) :
    maximality ℓ 𝓟₁ ⊆ maximality ℓ 𝓟₂ := by
  intro a ha ⟨a', ha'⟩
  apply ha
  refine ⟨a', ?_⟩
  rw [credalDominates_iff, lowerExp_def] at *
  exact lt_of_lt_of_le ha'
    (csInf_le_csInf (bddBelow_image_expectation hprob₂ _) (hne₁.image _) (image_mono hsub))

/-- Enlarging a nonempty credal set $\mathcal{P}_1 \subseteq \mathcal{P}_2$ of probability
distributions enlarges the interval-dominance prediction set. -/
theorem intervalDominance_mono (ℓ : α → β → ℝ) {𝓟₁ 𝓟₂ : Set (β → ℝ)} (hne₁ : 𝓟₁.Nonempty)
    (hprob₂ : ∀ P ∈ 𝓟₂, IsProbDist P) (hsub : 𝓟₁ ⊆ 𝓟₂) :
    intervalDominance ℓ 𝓟₁ ⊆ intervalDominance ℓ 𝓟₂ := by
  intro a ha ⟨a', ha'⟩
  apply ha
  refine ⟨a', ?_⟩
  rw [upperExp_def, lowerExp_def] at *
  have hsup : sSup ((fun P : β → ℝ ↦ ∑ y : β, P y * ℓ a' y) '' 𝓟₁) ≤
      sSup ((fun P : β → ℝ ↦ ∑ y : β, P y * ℓ a' y) '' 𝓟₂) :=
    csSup_le_csSup (bddAbove_image_expectation hprob₂ (ℓ a')) (hne₁.image _) (image_mono hsub)
  have hinf : sInf ((fun P : β → ℝ ↦ ∑ y : β, P y * ℓ a y) '' 𝓟₂) ≤
      sInf ((fun P : β → ℝ ↦ ∑ y : β, P y * ℓ a y) '' 𝓟₁) :=
    csInf_le_csInf (bddBelow_image_expectation hprob₂ (ℓ a)) (hne₁.image _) (image_mono hsub)
  exact lt_of_le_of_lt hsup (lt_of_lt_of_le ha' hinf)

/-- Every E-admissible prediction is maximal ($\hat{\mathbb{Y}}^E_{\ell,\mathcal{P}} \subseteq
\hat{\mathbb{Y}}^M_{\ell,\mathcal{P}}$). -/
theorem eAdmissible_subset_maximality (ℓ : α → β → ℝ) {𝓟 : Set (β → ℝ)}
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    eAdmissible ℓ 𝓟 ⊆ maximality ℓ 𝓟 := by
  rintro a ⟨P, hP, hopt⟩ ⟨a', ha'⟩
  rw [credalDominates_iff] at ha'
  have hle := lowerExp_le_of_mem hprob hP (fun y ↦ ℓ a y - ℓ a' y)
  have hlin : (∑ y : β, P y * (ℓ a y - ℓ a' y)) = expectedLoss ℓ P a - expectedLoss ℓ P a' := by
    simp [mul_sub, Finset.sum_sub_distrib]
  have hopt' : expectedLoss ℓ P a ≤ expectedLoss ℓ P a' := hopt a'
  linarith

/-- Every maximal prediction is interval-undominated ($\hat{\mathbb{Y}}^M_{\ell,\mathcal{P}}
\subseteq \hat{Y}^{ID}_{\ell,\mathcal{P}}$). -/
theorem maximality_subset_intervalDominance (ℓ : α → β → ℝ) {𝓟 : Set (β → ℝ)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    maximality ℓ 𝓟 ⊆ intervalDominance ℓ 𝓟 := by
  intro a ha ⟨a', ha'⟩
  apply ha
  refine ⟨a', ?_⟩
  rw [credalDominates_iff]
  have hgap : 0 < lowerExp 𝓟 (ℓ a) - upperExp 𝓟 (ℓ a') := sub_pos.mpr ha'
  have hle : lowerExp 𝓟 (ℓ a) - upperExp 𝓟 (ℓ a') ≤ lowerExp 𝓟 (fun y ↦ ℓ a y - ℓ a' y) := by
    rw [lowerExp_def (𝓟 := 𝓟) (g := fun y ↦ ℓ a y - ℓ a' y)]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have h₁ := lowerExp_le_of_mem hprob hP (ℓ a)
    have h₂ := le_upperExp_of_mem hprob hP (ℓ a')
    have hlin : (∑ y : β, P y * (ℓ a y - ℓ a' y)) =
        (∑ y : β, P y * ℓ a y) - (∑ y : β, P y * ℓ a' y) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    linarith
  linarith

/-- Passing to `convexHull ℝ 𝓟` leaves `maximality`, `intervalDominance`, `gammaMinimax`, and
`gammaMinimin` unchanged. -/
theorem decisionCriteria_convexHull (ℓ : α → β → ℝ) {𝓟 : Set (β → ℝ)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbDist P) :
    maximality ℓ (convexHull ℝ 𝓟) = maximality ℓ 𝓟 ∧
      intervalDominance ℓ (convexHull ℝ 𝓟) = intervalDominance ℓ 𝓟 ∧
      gammaMinimax ℓ (convexHull ℝ 𝓟) = gammaMinimax ℓ 𝓟 ∧
      gammaMinimin ℓ (convexHull ℝ 𝓟) = gammaMinimin ℓ 𝓟 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a; simp [mem_maximality_iff, credalDominates_iff, lowerExp_convexHull hne hprob]
  · ext a; simp [mem_intervalDominance_iff, lowerExp_convexHull hne hprob,
      upperExp_convexHull hne hprob]
  · ext a; simp [mem_gammaMinimax_iff, upperExp_convexHull hne hprob]
  · ext a; simp [mem_gammaMinimin_iff, lowerExp_convexHull hne hprob]

/-- Passing to `convexHull ℝ 𝓟` preserves all E-admissible predictions
($\hat{\mathbb{Y}}^E_{\ell,\mathcal{P}} \subseteq
\hat{\mathbb{Y}}^E_{\ell,\mathrm{conv}(\mathcal{P})}$). -/
theorem eAdmissible_subset_eAdmissible_convexHull (ℓ : α → β → ℝ) (𝓟 : Set (β → ℝ)) :
    eAdmissible ℓ 𝓟 ⊆ eAdmissible ℓ (convexHull ℝ 𝓟) :=
  eAdmissible_mono ℓ (subset_convexHull ℝ 𝓟)

/-- Joint-hypothesis non-vacuity witness: on `Fin 2 → Bool` under subset zero-one loss, the
convex hull of two distinct probability distributions forms a nonempty convex family of valid
probability distributions with nonempty E-admissible set satisfying the inclusion chain
$\hat{\mathbb{Y}}^E_{\ell,\mathcal{P}} \subseteq \hat{\mathbb{Y}}^M_{\ell,\mathcal{P}} \subseteq
\hat{Y}^{ID}_{\ell,\mathcal{P}}$. -/
theorem decisionCriteria_nonVacuity :
    let zeroOne : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ :=
      fun yHat y ↦ if yHat ≠ y then (1 : ℝ) else 0
    ∃ 𝓟 : Set ((Fin 2 → Bool) → ℝ),
      𝓟.Nonempty ∧ Convex ℝ 𝓟 ∧ (∀ P ∈ 𝓟, IsProbDist P) ∧
        (eAdmissible zeroOne 𝓟).Nonempty ∧
        eAdmissible zeroOne 𝓟 ⊆ maximality zeroOne 𝓟 ∧
        maximality zeroOne 𝓟 ⊆ intervalDominance zeroOne 𝓟 ∧
        (∃ P₁ ∈ 𝓟, ∃ P₂ ∈ 𝓟, P₁ ≠ P₂) := by
  intro zeroOne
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
    | false, false => 1 / 2
    | false, true => 1 / 4
    | true, false => 1 / 8
    | true, true => 1 / 8
  let P₂ : (Fin 2 → Bool) → ℝ := fun y ↦
    match y 0, y 1 with
    | false, false => 1 / 8
    | false, true => 1 / 8
    | true, false => 1 / 4
    | true, true => 1 / 2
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
  have hexp : ∀ yHat : Fin 2 → Bool, expectedLoss zeroOne P₁ yHat = 1 - P₁ yHat := by
    intro yHat
    have hsplit : expectedLoss zeroOne P₁ yHat + P₁ yHat = ∑ y : Fin 2 → Bool, P₁ y := by
      rw [expectedLoss_def]
      have h1 : P₁ yHat = ∑ y : Fin 2 → Bool, if y = yHat then P₁ y else 0 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y = yHat
      · subst hy; simp [zeroOne]
      · have hne' : yHat ≠ y := Ne.symm hy
        simp [zeroOne, hne', hy]
    linarith [hP1.sum_eq_one]
  have headm : (eAdmissible zeroOne 𝓟).Nonempty := by
    refine ⟨![false, false], P₁, hP1_mem, fun y' ↦ ?_⟩
    rw [hexp ![false, false], hexp y']
    rcases eq_fin2_bool y' with rfl | rfl | rfl | rfl <;> norm_num [P₁]
  have hne_dist : P₁ ≠ P₂ := by
    intro h
    have h0 : P₁ ![false, false] = P₂ ![false, false] := congrFun h ![false, false]
    norm_num [P₁, P₂] at h0
  exact ⟨𝓟, hne, hconv, hprob, headm, eAdmissible_subset_maximality zeroOne hprob,
    maximality_subset_intervalDominance zeroOne hne hprob, ⟨P₁, hP1_mem, P₂, hP2_mem, hne_dist⟩⟩

end DecisionCriteria

end Papers.arxiv_2205_00662
