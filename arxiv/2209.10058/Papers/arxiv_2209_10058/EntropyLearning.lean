module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_10058.Preliminaries

/-!
# Conditional Entropy Learning, Mutual Information Learning Objectives, and Entropy Estimation

Formalizes the classification training loss objectives, finite-sample empirical distributions,
cross-entropy minimization and empirical reweighting (Theorem 2), and empirical entropy estimation
error bounds (Theorem 3) from `arXiv:2209.10058v1` (Table 1, Sections 3–4, Appendix B, D, E),
using `discreteEntropy` and `discreteCrossEntropy` from `Preliminaries.lean` under standard Lean
axioms.

## Source correspondence (`main_AAAI2023_V2.tex`)

- `\label{Tab:LossFunctionComparisons}` (lines 274–292), `\label{Eq:CondEntLoss}` (lines 335–338),
  `\label{Eq:CondEntLoss_OneHot}` (lines 344–347), `\label{Eq:CdntEtrp}` (lines 352–356),
  `\label{Eq:MutualInfoViaDoE_YEntMinusYCondEnt}` (lines 375–379),
  `\label{Eq:MIAlterEstParametericMethod_MargDistFromLearnedJointDist}` (lines 388–394),
  `\label{Eq:MutualInfoNaive}` (lines 403–407), and Appendix B (lines 638–657):
  `empiricalCondCrossEntropy`, `uniformCondLabelDist`, `celLoss`, `lsrLoss`, `cpLoss`, `lcLoss`,
  `milLoss`, `lsrLoss_eq_empiricalCondCrossEntropy`, `cpLoss_eq_empiricalCondCrossEntropy`,
  `lcLoss_eq_empiricalCondCrossEntropy`, `oneHotCondDist`, `discreteCrossEntropy_oneHotCondDist`,
  `empiricalCondCrossEntropy_oneHotCondDist`, `learnedMarginalDist`, `doeMutualInfoObj`,
  `naiveEmpiricalMI`, `probSimplex`, `posProbSimplex`, `empiricalDist`.
- `\label{Thm:EntEstViaCrossEnt}` (lines 358–368, Appendix D lines 707–769):
  `discreteCrossEntropy_eq_add_discreteKLDiv`, `discreteKLDiv_eq_zero_iff_of_probSimplex`,
  `discreteEntropy_le_discreteCrossEntropy`, `discreteCrossEntropy_eq_discreteEntropy_iff`,
  `discreteEntropy_eq_sInf_discreteCrossEntropy`, `pmfShannonEntropyReal_le_pmfCrossEntropy`,
  `empiricalRatio`, `reweightedEmpiricalDist`, `reweightedModelDistDiv`, `reweightedModelDistMul`,
  `discreteCrossEntropy_reweightedDiv_eq_add_klDiv`,
  `discreteEntropy_le_discreteCrossEntropy_reweightedDiv`,
  `sInf_discreteCrossEntropy_reweightedDiv_eq`,
  `discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv`,
  `discreteEntropy_eq_discreteCrossEntropy_reweightedDiv_iff`,
  `discreteEntropy_eq_sInf_discreteCrossEntropy_reweightedDiv_iff`,
  `discreteCrossEntropy_reweightedMul_eq_sub_klDiv`,
  `exists_fin_two_empiricalDist_reweightedMul_lt_discreteEntropy`.
- `\label{Thm:EntEstBound}` (lines 410–419, Appendix E lines 773–802):
  `discreteEntropy_sub_eq_sum_sub_discreteKLDiv`, `discreteEntropy_sub_eq_sum_add_discreteKLDiv`,
  `sum_sub_mul_log_inv_left_le_discreteEntropy_sub`,
  `discreteEntropy_sub_le_sum_sub_mul_log_inv_right`, `discreteEntropy_sub_bounds`,
  `sum_sub_mul_log_inv_left_eq_discreteEntropy_sub_iff`,
  `discreteEntropy_sub_eq_sum_sub_mul_log_inv_right_iff`,
  `discreteEntropy_sub_upper_eq_lower_iff`, `discreteEntropy_sub_bounds_empiricalDist`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Classification Loss Objectives, Simplices, and Empirical Distributions -/

section LossObjectives
variable {ι X Y : Type*}

/-- Discrete conditional cross-entropy
$H(P_{Y|X}, Q_{Y|X}) = \sum_{x \in X} P_X(x) H(P_{Y|X}(\cdot|x), Q_{Y|X}(\cdot|x))$. -/
def empiricalCondCrossEntropy [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) : ℝ :=
  ∑ x : X, PX x * discreteCrossEntropy (PYX x) (QYX x)
/-- Definitional unfolding of `empiricalCondCrossEntropy`. -/
theorem empiricalCondCrossEntropy_def [Fintype X] [Fintype Y] (PX : X → ℝ)
    (PYX QYX : X → Y → ℝ) :
    empiricalCondCrossEntropy PX PYX QYX =
      ∑ x : X, PX x * discreteCrossEntropy (PYX x) (QYX x) := by rfl

/-- Uniform conditional label distribution $U_{Y \mid X}(y \mid x) = 1 / |Y|$. -/
def uniformCondLabelDist (X Y : Type*) [Fintype Y] : X → Y → ℝ :=
  fun _ _ ↦ 1 / (Fintype.card Y : ℝ)
/-- Definitional unfolding of `uniformCondLabelDist`. -/
theorem uniformCondLabelDist_def (X Y : Type*) [Fintype Y] :
    uniformCondLabelDist X Y = fun _ _ ↦ 1 / (Fintype.card Y : ℝ) := by rfl
/-- Pointwise evaluation of `uniformCondLabelDist`. -/
@[simp] theorem uniformCondLabelDist_apply [Fintype Y] (x : X) (y : Y) :
    uniformCondLabelDist X Y x y = 1 / (Fintype.card Y : ℝ) := by rfl

/-- Conditional entropy learning loss (`celLoss`): $H(P_{Y \mid X}, Q_{Y \mid X})$. -/
def celLoss [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) : ℝ :=
  empiricalCondCrossEntropy PX PYX QYX
/-- Definitional unfolding of `celLoss`. -/
theorem celLoss_def [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    celLoss PX PYX QYX = empiricalCondCrossEntropy PX PYX QYX := by rfl

/-- Label smoothing regularization loss (`celLoss + LSR`). -/
def lsrLoss [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) : ℝ :=
  (1 - ε) * empiricalCondCrossEntropy PX PYX QYX +
    ε * empiricalCondCrossEntropy PX (uniformCondLabelDist X Y) QYX
/-- Definitional unfolding of `lsrLoss`. -/
theorem lsrLoss_def [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    lsrLoss ε PX PYX QYX =
      (1 - ε) * empiricalCondCrossEntropy PX PYX QYX +
        ε * empiricalCondCrossEntropy PX (uniformCondLabelDist X Y) QYX := by rfl

/-- Confidence penalty loss (`celLoss + CP`). -/
def cpLoss [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) : ℝ :=
  (1 - ε) * empiricalCondCrossEntropy PX PYX QYX - ε * empiricalCondCrossEntropy PX QYX QYX
/-- Definitional unfolding of `cpLoss`. -/
theorem cpLoss_def [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    cpLoss ε PX PYX QYX =
      (1 - ε) * empiricalCondCrossEntropy PX PYX QYX -
        ε * empiricalCondCrossEntropy PX QYX QYX := by rfl

/-- Label correction loss (`celLoss + LC`). -/
def lcLoss [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) : ℝ :=
  (1 - ε) * empiricalCondCrossEntropy PX PYX QYX + ε * empiricalCondCrossEntropy PX QYX QYX
/-- Definitional unfolding of `lcLoss`. -/
theorem lcLoss_def [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    lcLoss ε PX PYX QYX =
      (1 - ε) * empiricalCondCrossEntropy PX PYX QYX +
        ε * empiricalCondCrossEntropy PX QYX QYX := by rfl

/-- Mutual information learning loss (`milLoss`). -/
def milLoss [Fintype X] [Fintype Y] (lamEnt : ℝ) (PX : X → ℝ) (PY : Y → ℝ)
    (PYX QYX : X → Y → ℝ) (QY : Y → ℝ) : ℝ :=
  empiricalCondCrossEntropy PX PYX QYX + lamEnt * discreteCrossEntropy PY QY
/-- Definitional unfolding of `milLoss`. -/
theorem milLoss_def [Fintype X] [Fintype Y] (lamEnt : ℝ) (PX : X → ℝ) (PY : Y → ℝ)
    (PYX QYX : X → Y → ℝ) (QY : Y → ℝ) :
    milLoss lamEnt PX PY PYX QYX QY =
      empiricalCondCrossEntropy PX PYX QYX + lamEnt * discreteCrossEntropy PY QY := by rfl

/-- At `ε = 0`, label smoothing regularization reduces to `celLoss`. -/
@[simp] theorem lsrLoss_zero [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    lsrLoss 0 PX PYX QYX = celLoss PX PYX QYX := by simp [lsrLoss_def, celLoss_def]
/-- At `ε = 0`, confidence penalty loss reduces to `celLoss`. -/
@[simp] theorem cpLoss_zero [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    cpLoss 0 PX PYX QYX = celLoss PX PYX QYX := by simp [cpLoss_def, celLoss_def]
/-- At `ε = 0`, label correction loss reduces to `celLoss`. -/
@[simp] theorem lcLoss_zero [Fintype X] [Fintype Y] (PX : X → ℝ) (PYX QYX : X → Y → ℝ) :
    lcLoss 0 PX PYX QYX = celLoss PX PYX QYX := by simp [lcLoss_def, celLoss_def]
/-- At `lamEnt = 0`, mutual information learning loss reduces to `celLoss`. -/
@[simp] theorem milLoss_zero [Fintype X] [Fintype Y] (PX : X → ℝ) (PY : Y → ℝ)
    (PYX QYX : X → Y → ℝ) (QY : Y → ℝ) :
    milLoss 0 PX PY PYX QYX QY = celLoss PX PYX QYX := by simp [milLoss_def, celLoss_def]

/-- `lsrLoss` equals conditional cross-entropy against $(1 - \epsilon) P + \epsilon U$. -/
theorem lsrLoss_eq_empiricalCondCrossEntropy [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ)
    (PYX QYX : X → Y → ℝ) :
    lsrLoss ε PX PYX QYX =
      empiricalCondCrossEntropy PX
        (fun x y ↦ (1 - ε) * PYX x y + ε * uniformCondLabelDist X Y x y) QYX := by
  simp only [lsrLoss_def, empiricalCondCrossEntropy_def, discreteCrossEntropy_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- `cpLoss` equals conditional cross-entropy against $(1 - \epsilon) P - \epsilon Q$. -/
theorem cpLoss_eq_empiricalCondCrossEntropy [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ)
    (PYX QYX : X → Y → ℝ) :
    cpLoss ε PX PYX QYX =
      empiricalCondCrossEntropy PX (fun x y ↦ (1 - ε) * PYX x y - ε * QYX x y) QYX := by
  simp only [cpLoss_def, empiricalCondCrossEntropy_def, discreteCrossEntropy_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- `lcLoss` equals conditional cross-entropy against $(1 - \epsilon) P + \epsilon Q$. -/
theorem lcLoss_eq_empiricalCondCrossEntropy [Fintype X] [Fintype Y] (ε : ℝ) (PX : X → ℝ)
    (PYX QYX : X → Y → ℝ) :
    lcLoss ε PX PYX QYX =
      empiricalCondCrossEntropy PX (fun x y ↦ (1 - ε) * PYX x y + ε * QYX x y) QYX := by
  simp only [lcLoss_def, empiricalCondCrossEntropy_def, discreteCrossEntropy_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- One-hot conditional label distribution $\mathbf{1}_{c = y_0}$ centered at class $y_0 \in Y$. -/
def oneHotCondDist [DecidableEq Y] (y₀ : Y) (c : Y) : ℝ := if c = y₀ then 1 else 0
/-- Definitional unfolding of `oneHotCondDist`. -/
theorem oneHotCondDist_def [DecidableEq Y] (y₀ : Y) (c : Y) :
    oneHotCondDist y₀ c = if c = y₀ then 1 else 0 := by rfl
/-- `oneHotCondDist y₀` takes value `1` at `y₀`. -/
@[simp] theorem oneHotCondDist_self [DecidableEq Y] (y₀ : Y) :
    oneHotCondDist y₀ y₀ = 1 := by simp [oneHotCondDist_def]
/-- `oneHotCondDist y₀` vanishes away from `y₀`. -/
theorem oneHotCondDist_of_ne [DecidableEq Y] {y₀ c : Y} (h : c ≠ y₀) :
    oneHotCondDist y₀ c = 0 := by simp [oneHotCondDist_def, h]

/-- The one-hot distribution `oneHotCondDist y₀` is nonnegative and sums to `1` over `Y`. -/
theorem sum_oneHotCondDist_eq_one [Fintype Y] [DecidableEq Y] (y₀ : Y) :
    (∀ c : Y, 0 ≤ oneHotCondDist y₀ c) ∧ ∑ c : Y, oneHotCondDist y₀ c = 1 :=
  ⟨fun c ↦ by simp only [oneHotCondDist_def]; split_ifs <;> norm_num, by simp [oneHotCondDist_def]⟩

/-- Instance cross-entropy against a one-hot target distribution equals $\log(1 / Q(y_0))$. -/
@[simp] theorem discreteCrossEntropy_oneHotCondDist [Fintype Y] [DecidableEq Y] (y₀ : Y)
    (Q : Y → ℝ) : discreteCrossEntropy (oneHotCondDist y₀) Q = Real.log (1 / Q y₀) := by
  rw [discreteCrossEntropy_def]; simp [oneHotCondDist_def]

/-- **One-hot empirical conditional cross-entropy simplification**: weighted and uniform sample
forms of `empiricalCondCrossEntropy` with one-hot label distributions. -/
theorem empiricalCondCrossEntropy_oneHotCondDist [Fintype ι] [Fintype Y] [DecidableEq Y]
    (PX : ι → ℝ) (y : ι → Y) (QYX : ι → Y → ℝ) :
    empiricalCondCrossEntropy PX (fun i ↦ oneHotCondDist (y i)) QYX =
      ∑ i : ι, PX i * Real.log (1 / QYX i (y i)) ∧
    empiricalCondCrossEntropy (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
        (fun i ↦ oneHotCondDist (y i)) QYX =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (1 / QYX i (y i)) :=
  ⟨by simp [empiricalCondCrossEntropy_def],
    by simp [empiricalCondCrossEntropy_def, ← Finset.mul_sum]⟩

/-- Learned marginal label distribution $Q_Y(y) = \sum_{x \in X} \hat{P}_X(x) Q_{Y|X}(y|x)$. -/
def learnedMarginalDist [Fintype X] (PX : X → ℝ) (QYX : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, PX x * QYX x y
/-- Definitional unfolding of `learnedMarginalDist`. -/
theorem learnedMarginalDist_def [Fintype X] (PX : X → ℝ) (QYX : X → Y → ℝ) (y : Y) :
    learnedMarginalDist PX QYX y = ∑ x : X, PX x * QYX x y := by rfl

/-- Nonnegativity of `learnedMarginalDist PX QYX`. -/
theorem learnedMarginalDist_nonneg [Fintype X] {PX : X → ℝ} {QYX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ PX x) (hQ : ∀ x y, 0 ≤ QYX x y) (y : Y) :
    0 ≤ learnedMarginalDist PX QYX y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPX x) (hQ x y)

/-- Normalization of `learnedMarginalDist PX QYX`. -/
theorem sum_learnedMarginalDist_eq_one [Fintype X] [Fintype Y] {PX : X → ℝ} {QYX : X → Y → ℝ}
    (hPX_sum : ∑ x : X, PX x = 1) (hQ_sum : ∀ x : X, ∑ y : Y, QYX x y = 1) :
    ∑ y : Y, learnedMarginalDist PX QYX y = 1 := by
  simp only [learnedMarginalDist_def]; rw [Finset.sum_comm]
  have hrow : ∀ x : X, ∑ y : Y, PX x * QYX x y = PX x := fun x ↦ by
    rw [← Finset.mul_sum, hQ_sum x, mul_one]
  simp_rw [hrow, hPX_sum]

/-- Strict positivity of `learnedMarginalDist PX QYX` when `QYX > 0`. -/
theorem learnedMarginalDist_pos [Fintype X] {PX : X → ℝ} {QYX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ PX x) (hPX_sum : ∑ x : X, PX x = 1) (hQ_pos : ∀ x y, 0 < QYX x y) (y : Y) :
    0 < learnedMarginalDist PX QYX y := by
  have hex : ∃ x₀ : X, 0 < PX x₀ := by
    by_contra! hle
    have hzero : ∑ x : X, PX x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hPX x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hex; rw [learnedMarginalDist_def]
  exact lt_of_lt_of_le (mul_pos hx₀ (hQ_pos x₀ y))
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hPX x) (hQ_pos x y).le) (Finset.mem_univ x₀))

/-- Difference-of-entropies (DoE) mutual information learning objective
$H(\hat{P}_Y, Q_Y) - H(\hat{P}_{Y \mid X}, Q_{Y \mid X})$. -/
def doeMutualInfoObj [Fintype X] [Fintype Y] (PX : X → ℝ) (PY QY : Y → ℝ)
    (PYX QYX : X → Y → ℝ) : ℝ :=
  discreteCrossEntropy PY QY - empiricalCondCrossEntropy PX PYX QYX
/-- Definitional unfolding of `doeMutualInfoObj`. -/
theorem doeMutualInfoObj_def [Fintype X] [Fintype Y] (PX : X → ℝ) (PY QY : Y → ℝ)
    (PYX QYX : X → Y → ℝ) :
    doeMutualInfoObj PX PY QY PYX QYX =
      discreteCrossEntropy PY QY - empiricalCondCrossEntropy PX PYX QYX := by rfl

/-- Naive plug-in empirical mutual information estimator
$H(\hat{P}_Y) - \sum_{x \in X} \hat{P}_X(x) H(\hat{P}_{Y \mid X}(\cdot \mid x))$. -/
def naiveEmpiricalMI [Fintype X] [Fintype Y] (PX : X → ℝ) (PY : Y → ℝ)
    (PYX : X → Y → ℝ) : ℝ :=
  discreteEntropy PY - ∑ x : X, PX x * discreteEntropy (PYX x)
/-- Definitional unfolding of `naiveEmpiricalMI`. -/
theorem naiveEmpiricalMI_def [Fintype X] [Fintype Y] (PX : X → ℝ) (PY : Y → ℝ)
    (PYX : X → Y → ℝ) :
    naiveEmpiricalMI PX PY PYX =
      discreteEntropy PY - ∑ x : X, PX x * discreteEntropy (PYX x) := by rfl

/-- At `QY = PY` and `QYX = PYX`, `doeMutualInfoObj` coincides with `naiveEmpiricalMI`. -/
@[simp] theorem doeMutualInfoObj_self [Fintype X] [Fintype Y] (PX : X → ℝ) (PY : Y → ℝ)
    (PYX : X → Y → ℝ) :
    doeMutualInfoObj PX PY PY PYX PYX = naiveEmpiricalMI PX PY PYX := by
  simp [doeMutualInfoObj_def, naiveEmpiricalMI_def, empiricalCondCrossEntropy_def]

/-- Closed probability simplex $\{Q : Y \to \mathbb{R} \mid (\forall y, 0 \le Q(y)) \wedge
\sum_y Q(y) = 1\}$. -/
def probSimplex (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  {Q | (∀ y : Y, 0 ≤ Q y) ∧ ∑ y : Y, Q y = 1}
/-- Membership characterization for `probSimplex Y`. -/
@[simp] theorem mem_probSimplex_iff [Fintype Y] {Q : Y → ℝ} :
    Q ∈ probSimplex Y ↔ (∀ y : Y, 0 ≤ Q y) ∧ ∑ y : Y, Q y = 1 := Iff.rfl

/-- Open probability simplex $\{Q : Y \to \mathbb{R} \mid (\forall y, 0 < Q(y)) \wedge
\sum_y Q(y) = 1\}$. -/
def posProbSimplex (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  {Q | (∀ y : Y, 0 < Q y) ∧ ∑ y : Y, Q y = 1}
/-- Membership characterization for `posProbSimplex Y`. -/
@[simp] theorem mem_posProbSimplex_iff [Fintype Y] {Q : Y → ℝ} :
    Q ∈ posProbSimplex Y ↔ (∀ y : Y, 0 < Q y) ∧ ∑ y : Y, Q y = 1 := Iff.rfl

/-- Every strictly positive probability distribution belongs to `probSimplex Y`. -/
theorem posProbSimplex_subset_probSimplex [Fintype Y] : posProbSimplex Y ⊆ probSimplex Y :=
  fun _ hQ ↦ ⟨fun y ↦ (hQ.1 y).le, hQ.2⟩

/-- Empirical distribution (type) of a finite label sample `s : Fin N → Y`:
$\hat{P}_Y(y) = \frac{1}{N} |\{i \in \mathrm{Fin}\,N \mid s(i) = y\}|$. -/
def empiricalDist {N : ℕ} [DecidableEq Y] (s : Fin N → Y) (y : Y) : ℝ :=
  (Finset.univ.filter (fun i : Fin N ↦ s i = y)).card / (N : ℝ)
/-- Definitional unfolding of `empiricalDist`. -/
theorem empiricalDist_def {N : ℕ} [DecidableEq Y] (s : Fin N → Y) (y : Y) :
    empiricalDist s y = (Finset.univ.filter (fun i : Fin N ↦ s i = y)).card / (N : ℝ) := by rfl

/-- Pointwise nonnegativity of `empiricalDist s`. -/
theorem empiricalDist_nonneg {N : ℕ} [DecidableEq Y] (s : Fin N → Y) (y : Y) :
    0 ≤ empiricalDist s y := by rw [empiricalDist_def]; positivity

/-- The empirical distribution of any nonempty finite sample sums to `1`. -/
theorem sum_empiricalDist_eq_one [Fintype Y] [DecidableEq Y] {N : ℕ} (hN : 0 < N)
    (s : Fin N → Y) : ∑ y : Y, empiricalDist s y = 1 := by
  simp_rw [empiricalDist_def]; rw [← Finset.sum_div, ← Nat.cast_sum]
  have hcard : (∑ y : Y, (Finset.univ.filter (fun i : Fin N ↦ s i = y)).card) = N := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := s)
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset Y))
      (fun i _ ↦ Finset.mem_univ (s i))
    rw [Finset.card_univ, Fintype.card_fin] at hfib; exact hfib.symm
  rw [hcard, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- The empirical distribution of any nonempty finite sample lies in `probSimplex Y`. -/
theorem empiricalDist_mem_probSimplex [Fintype Y] [DecidableEq Y] {N : ℕ} (hN : 0 < N)
    (s : Fin N → Y) : empiricalDist s ∈ probSimplex Y :=
  ⟨empiricalDist_nonneg s, sum_empiricalDist_eq_one hN s⟩

/-- The empirical distribution of a nonempty surjective sample lies in `posProbSimplex Y`. -/
theorem empiricalDist_mem_posProbSimplex [Fintype Y] [DecidableEq Y] {N : ℕ} (hN : 0 < N)
    {s : Fin N → Y} (hs : Function.Surjective s) : empiricalDist s ∈ posProbSimplex Y := by
  refine ⟨fun y ↦ ?_, sum_empiricalDist_eq_one hN s⟩
  obtain ⟨i, hi⟩ := hs y; rw [empiricalDist_def]
  have hpos : 0 < (Finset.univ.filter (fun j : Fin N ↦ s j = y)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hN)

end LossObjectives

/-! ### 2. Cross-Entropy Minimization and Empirical Reweighting (Theorem 2) -/

section ReweightingDefs

variable {Y : Type*}

/-- True-to-empirical probability ratio $R(y) := P_Y(y) / \hat{P}_Y(y)$. -/
def empiricalRatio (PY PhatY : Y → ℝ) (y : Y) : ℝ := PY y / PhatY y
/-- Definitional unfolding of `empiricalRatio`. -/
theorem empiricalRatio_def (PY PhatY : Y → ℝ) (y : Y) :
    empiricalRatio PY PhatY y = PY y / PhatY y := by rfl

/-- Reweighted empirical distribution $\hat{P}_Y^g(y) := \hat{P}_Y(y) R(y)$. -/
def reweightedEmpiricalDist (PY PhatY : Y → ℝ) (y : Y) : ℝ :=
  PhatY y * empiricalRatio PY PhatY y
/-- Definitional unfolding of `reweightedEmpiricalDist`. -/
theorem reweightedEmpiricalDist_def (PY PhatY : Y → ℝ) (y : Y) :
    reweightedEmpiricalDist PY PhatY y = PhatY y * empiricalRatio PY PhatY y := by rfl
/-- Whenever $\hat{P}_Y(y) \neq 0$, the reweighted empirical distribution equals $P_Y(y)$. -/
@[simp] theorem reweightedEmpiricalDist_eq_of_ne_zero {PY PhatY : Y → ℝ}
    (hPhat : ∀ y, PhatY y ≠ 0) : reweightedEmpiricalDist PY PhatY = PY := by
  funext y; rw [reweightedEmpiricalDist_def, empiricalRatio_def, mul_div_cancel₀ _ (hPhat y)]

/-- Reweighted model distribution $Q_Y^g(y) := Q_Y(y) / R(y)$ (Appendix D Eq. 20). -/
def reweightedModelDistDiv (PY PhatY QY : Y → ℝ) (y : Y) : ℝ :=
  QY y / empiricalRatio PY PhatY y
/-- Definitional unfolding of `reweightedModelDistDiv`. -/
theorem reweightedModelDistDiv_def (PY PhatY QY : Y → ℝ) (y : Y) :
    reweightedModelDistDiv PY PhatY QY y = QY y / empiricalRatio PY PhatY y := by rfl

/-- Reweighted model distribution $Q_Y^{\mathrm{mul}}(y) := Q_Y(y) R(y)$ (main-text line 366). -/
def reweightedModelDistMul (PY PhatY QY : Y → ℝ) (y : Y) : ℝ :=
  QY y * empiricalRatio PY PhatY y
/-- Definitional unfolding of `reweightedModelDistMul`. -/
theorem reweightedModelDistMul_def (PY PhatY QY : Y → ℝ) (y : Y) :
    reweightedModelDistMul PY PhatY QY y = QY y * empiricalRatio PY PhatY y := by rfl

end ReweightingDefs

section CrossEntropyMinimization

variable {Y : Type*} [Fintype Y]

/-- For functions $P_Y, Q_Y : Y \to \mathbb{R}$ with $0 \le P_Y$ and
$\forall y, P_Y(y) \neq 0 \implies 0 < Q_Y(y)$,
$H(P_Y, Q_Y) = H(P_Y) + D_{\mathrm{KL}}(P_Y \Vert Q_Y)$. -/
theorem discreteCrossEntropy_eq_add_discreteKLDiv {PY QY : Y → ℝ}
    (hP : ∀ y, 0 ≤ PY y) (hsupp : ∀ y, PY y ≠ 0 → 0 < QY y) :
    discreteCrossEntropy PY QY = discreteEntropy PY + discreteKLDiv PY QY := by
  rw [discreteCrossEntropy_def, discreteEntropy_eq_sum_mul_log_one_div, discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hPy0 : PY y = 0
  · simp [hPy0]
  · have hPy : 0 < PY y := lt_of_le_of_ne (hP y) (Ne.symm hPy0)
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hPy.ne' (hsupp y hPy0).ne']
    ring

/-- For $P_Y, Q_Y \in \mathrm{probSimplex}(Y)$ with $\forall y, P_Y(y) \neq 0 \implies 0 < Q_Y(y)$,
$D_{\mathrm{KL}}(P_Y \Vert Q_Y) = 0$ if and only if $P_Y = Q_Y$. -/
theorem discreteKLDiv_eq_zero_iff_of_probSimplex {PY QY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hQ : QY ∈ probSimplex Y) (hsupp : ∀ y, PY y ≠ 0 → 0 < QY y) :
    discreteKLDiv PY QY = 0 ↔ PY = QY := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ discreteKLDiv_self PY⟩
  have hterm_nn : ∀ y : Y, 0 ≤ PY y * Real.log (PY y / QY y) - (PY y - QY y) := fun y ↦ by
    by_cases hPy0 : PY y = 0
    · rw [hPy0]; linarith [hQ.1 y]
    · have hPy : 0 < PY y := lt_of_le_of_ne (hP.1 y) (Ne.symm hPy0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hsupp y hPy0) hPy)
      rw [show Real.log (QY y / PY y) = -Real.log (PY y / QY y) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hPy.le
      have hsimp : PY y * (QY y / PY y - 1) = QY y - PY y := by field_simp [hPy.ne']
      linarith
  have hsum_zero : ∑ y : Y, (PY y * Real.log (PY y / QY y) - (PY y - QY y)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, h0, hP.2, hQ.2]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y).1 hsum_zero
  funext y; have hy := hall y (Finset.mem_univ y)
  by_cases hPy0 : PY y = 0
  · rw [hPy0] at hy ⊢; linarith
  · have hPy : 0 < PY y := lt_of_le_of_ne (hP.1 y) (Ne.symm hPy0)
    by_contra hne
    have hratio_ne : QY y / PY y ≠ 1 := fun hr ↦ hne ((div_eq_one_iff_eq hPy.ne').1 hr).symm
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hsupp y hPy0) hPy) hratio_ne
    rw [show Real.log (QY y / PY y) = -Real.log (PY y / QY y) by
      rw [← inv_div, Real.log_inv]] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict hPy
    have hsimp : PY y * (QY y / PY y - 1) = QY y - PY y := by field_simp [hPy.ne']
    linarith

/-- For $P_Y, Q_Y \in \mathrm{posProbSimplex}(Y)$, $D_{\mathrm{KL}}(P_Y \Vert Q_Y) = 0 \iff
P_Y = Q_Y$. -/
theorem discreteKLDiv_eq_zero_iff_of_pos {PY QY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hQ : QY ∈ posProbSimplex Y) :
    discreteKLDiv PY QY = 0 ↔ PY = QY :=
  discreteKLDiv_eq_zero_iff_of_probSimplex (posProbSimplex_subset_probSimplex hP)
    (posProbSimplex_subset_probSimplex hQ) (fun y _ ↦ hQ.1 y)

/-- **Gibbs' cross-entropy inequality**: for $P_Y, Q_Y \in \mathrm{probSimplex}(Y)$ with
$\forall y, P_Y(y) \neq 0 \implies 0 < Q_Y(y)$, $H(P_Y) \le H(P_Y, Q_Y)$. -/
theorem discreteEntropy_le_discreteCrossEntropy {PY QY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hQ : QY ∈ probSimplex Y) (hsupp : ∀ y, PY y ≠ 0 → 0 < QY y) :
    discreteEntropy PY ≤ discreteCrossEntropy PY QY := by
  rw [discreteCrossEntropy_eq_add_discreteKLDiv hP.1 hsupp]
  linarith [discreteKLDiv_nonneg hP.1 hQ.1 hP.2 hQ.2 fun y hq0 ↦
    by_contra fun hp0 ↦ (hsupp y hp0).ne' hq0]

/-- **Equality in Gibbs' cross-entropy inequality** on `probSimplex Y`. -/
theorem discreteCrossEntropy_eq_discreteEntropy_iff {PY QY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hQ : QY ∈ probSimplex Y) (hsupp : ∀ y, PY y ≠ 0 → 0 < QY y) :
    discreteCrossEntropy PY QY = discreteEntropy PY ↔ PY = QY := by
  rw [discreteCrossEntropy_eq_add_discreteKLDiv hP.1 hsupp, add_eq_left,
    discreteKLDiv_eq_zero_iff_of_probSimplex hP hQ hsupp]

/-- **Variational characterization of discrete Shannon entropy** (Theorem 2, Part 1) on
`probSimplex Y` under minimal support containment. -/
theorem discreteEntropy_eq_sInf_discreteCrossEntropy {PY : Y → ℝ} (hP : PY ∈ probSimplex Y) :
    discreteEntropy PY =
      sInf (discreteCrossEntropy PY '' {Q ∈ probSimplex Y | ∀ y, PY y ≠ 0 → 0 < Q y}) := by
  have hP_mem : PY ∈ {Q ∈ probSimplex Y | ∀ y, PY y ≠ 0 → 0 < Q y} :=
    ⟨hP, fun y hne ↦ lt_of_le_of_ne (hP.1 y) (Ne.symm hne)⟩
  have hlb : ∀ x ∈ discreteCrossEntropy PY '' {Q ∈ probSimplex Y | ∀ y, PY y ≠ 0 → 0 < Q y},
      discreteEntropy PY ≤ x := by
    rintro _ ⟨QY, ⟨hQ, hsupp⟩, rfl⟩; exact discreteEntropy_le_discreteCrossEntropy hP hQ hsupp
  exact le_antisymm (le_csInf ⟨discreteCrossEntropy PY PY, ⟨PY, hP_mem, rfl⟩⟩ hlb)
    ((csInf_le ⟨discreteEntropy PY, hlb⟩ ⟨PY, hP_mem, rfl⟩).trans_eq (discreteCrossEntropy_self PY))

/-- **Variational characterization on `posProbSimplex Y`**: for `PY ∈ posProbSimplex Y`,
`H(PY) = sInf {H(PY, QY) | QY ∈ posProbSimplex Y}`. -/
theorem discreteEntropy_eq_sInf_discreteCrossEntropy_posProbSimplex {PY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) :
    discreteEntropy PY = sInf (discreteCrossEntropy PY '' posProbSimplex Y) := by
  have hP' := posProbSimplex_subset_probSimplex hP
  have hlb : ∀ x ∈ discreteCrossEntropy PY '' posProbSimplex Y, discreteEntropy PY ≤ x := by
    rintro _ ⟨QY, hQ, rfl⟩
    exact discreteEntropy_le_discreteCrossEntropy hP' (posProbSimplex_subset_probSimplex hQ)
      (fun y _ ↦ hQ.1 y)
  exact le_antisymm (le_csInf ⟨discreteCrossEntropy PY PY, ⟨PY, hP, rfl⟩⟩ hlb)
    ((csInf_le ⟨discreteEntropy PY, hlb⟩ ⟨PY, hP, rfl⟩).trans_eq (discreteCrossEntropy_self PY))

/-- **Extended-real PMF form of Theorem 2, Part 1**: for all `p, q : PMF Y`,
`ENNReal.ofReal (pmfShannonEntropyReal p) ≤ pmfCrossEntropy p q`. -/
theorem pmfShannonEntropyReal_le_pmfCrossEntropy (p q : PMF Y) :
    ENNReal.ofReal (pmfShannonEntropyReal p) ≤ pmfCrossEntropy p q := by
  rw [← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact pmfShannonEntropy_le_pmfCrossEntropy p q

/-- **Equality in the extended-real PMF form of Theorem 2, Part 1**: for all `p, q : PMF Y`,
`pmfCrossEntropy p q = ENNReal.ofReal (pmfShannonEntropyReal p) ↔ p = q`. -/
theorem pmfCrossEntropy_eq_ofReal_pmfShannonEntropyReal_iff (p q : PMF Y) :
    pmfCrossEntropy p q = ENNReal.ofReal (pmfShannonEntropyReal p) ↔ p = q := by
  rw [← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact pmfCrossEntropy_eq_pmfShannonEntropy_iff
    (by rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]; exact ENNReal.ofReal_ne_top)

/-- **Exact KL decomposition of Appendix D reweighted cross-entropy**: under
$Q_Y^g(y) = Q_Y(y) / R(y)$,
$H(\hat{P}_Y^g, Q_Y^g) = H(P_Y, Q_Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y) =
H(P_Y) + D_{\mathrm{KL}}(P_Y \Vert Q_Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$. -/
theorem discreteCrossEntropy_reweightedDiv_eq_add_klDiv {PY PhatY QY : Y → ℝ}
    (hP : ∀ y, 0 < PY y) (hPhat : ∀ y, 0 < PhatY y) (hQ : ∀ y, 0 < QY y) :
    discreteCrossEntropy (reweightedEmpiricalDist PY PhatY) (reweightedModelDistDiv PY PhatY QY) =
      discreteCrossEntropy PY QY + discreteKLDiv PY PhatY ∧
    discreteCrossEntropy (reweightedEmpiricalDist PY PhatY) (reweightedModelDistDiv PY PhatY QY) =
      discreteEntropy PY + discreteKLDiv PY QY + discreteKLDiv PY PhatY := by
  have h1 : discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
      (reweightedModelDistDiv PY PhatY QY) =
      discreteCrossEntropy PY QY + discreteKLDiv PY PhatY := by
    rw [reweightedEmpiricalDist_eq_of_ne_zero fun y ↦ (hPhat y).ne',
      discreteCrossEntropy_def, discreteCrossEntropy_def, discreteKLDiv_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hR : empiricalRatio PY PhatY y ≠ 0 := div_ne_zero (hP y).ne' (hPhat y).ne'
    rw [reweightedModelDistDiv_def, one_div_div, Real.log_div hR (hQ y).ne',
      empiricalRatio_def, one_div, Real.log_inv]; ring
  exact ⟨h1, by
    rw [h1, discreteCrossEntropy_eq_add_discreteKLDiv (fun y ↦ (hP y).le) (fun y _ ↦ hQ y)]⟩

/-- Under $Q_Y^g(y) = Q_Y(y) / R(y)$, $H(P_Y) \le H(P_Y, Q_Y) \le H(\hat{P}_Y^g, Q_Y^g)$. -/
theorem discreteEntropy_le_discreteCrossEntropy_reweightedDiv {PY PhatY QY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hPhat : PhatY ∈ posProbSimplex Y) (hQ : QY ∈ posProbSimplex Y) :
    discreteEntropy PY ≤ discreteCrossEntropy PY QY ∧
    discreteCrossEntropy PY QY ≤
      discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
        (reweightedModelDistDiv PY PhatY QY) := by
  refine ⟨discreteEntropy_le_discreteCrossEntropy (posProbSimplex_subset_probSimplex hP)
      (posProbSimplex_subset_probSimplex hQ) (fun y _ ↦ hQ.1 y), ?_⟩
  rw [(discreteCrossEntropy_reweightedDiv_eq_add_klDiv hP.1 hPhat.1 hQ.1).1]
  linarith [discreteKLDiv_nonneg (fun y ↦ (hP.1 y).le) (fun y ↦ (hPhat.1 y).le) hP.2 hPhat.2
    (fun y hy ↦ absurd hy (hPhat.1 y).ne')]

/-- Under $Q_Y^g(y) = Q_Y(y) / R(y)$,
$\inf_{Q_Y \in \mathrm{posProbSimplex}(Y)} H(\hat{P}_Y^g, Q_Y^g) =
H(P_Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$. -/
theorem sInf_discreteCrossEntropy_reweightedDiv_eq {PY PhatY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hPhat : PhatY ∈ posProbSimplex Y) :
    sInf ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
      (reweightedModelDistDiv PY PhatY QY)) '' posProbSimplex Y) =
      discreteEntropy PY + discreteKLDiv PY PhatY := by
  have hP' := posProbSimplex_subset_probSimplex hP
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
        (reweightedModelDistDiv PY PhatY QY)) '' posProbSimplex Y) := by
      refine ⟨discreteEntropy PY + discreteKLDiv PY PhatY, ?_⟩
      rintro _ ⟨QY, hQ, rfl⟩; dsimp only
      rw [(discreteCrossEntropy_reweightedDiv_eq_add_klDiv hP.1 hPhat.1 hQ.1).1]
      linarith [discreteEntropy_le_discreteCrossEntropy hP'
        (posProbSimplex_subset_probSimplex hQ) (fun y _ ↦ hQ.1 y)]
    refine (csInf_le hbdd ⟨PY, hP, rfl⟩).trans_eq ?_; dsimp only
    rw [(discreteCrossEntropy_reweightedDiv_eq_add_klDiv hP.1 hPhat.1 hP.1).1,
      discreteCrossEntropy_self]
  · refine le_csInf ⟨_, ⟨PY, hP, rfl⟩⟩ ?_
    rintro _ ⟨QY, hQ, rfl⟩; dsimp only
    rw [(discreteCrossEntropy_reweightedDiv_eq_add_klDiv hP.1 hPhat.1 hQ.1).1]
    linarith [discreteEntropy_le_discreteCrossEntropy hP'
      (posProbSimplex_subset_probSimplex hQ) (fun y _ ↦ hQ.1 y)]

/-- **Theorem 2 reweighted cross-entropy lower bound**: under $Q_Y^g(y) = Q_Y(y) / R(y)$,
$H(P_Y) \le \inf_{Q_Y \in \mathrm{posProbSimplex}(Y)} H(\hat{P}_Y^g, Q_Y^g)$. -/
theorem discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv {PY PhatY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hPhat : PhatY ∈ posProbSimplex Y) :
    discreteEntropy PY ≤
      sInf ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
        (reweightedModelDistDiv PY PhatY QY)) '' posProbSimplex Y) := by
  rw [sInf_discreteCrossEntropy_reweightedDiv_eq hP hPhat]
  linarith [discreteKLDiv_nonneg (fun y ↦ (hP.1 y).le) (fun y ↦ (hPhat.1 y).le) hP.2 hPhat.2
    (fun y hy ↦ absurd hy (hPhat.1 y).ne')]

/-- Pointwise equality characterization for Theorem 2: under $Q_Y^g(y) = Q_Y(y) / R(y)$,
$H(P_Y) = H(\hat{P}_Y^g, Q_Y^g) \iff Q_Y = P_Y \wedge P_Y = \hat{P}_Y$. -/
theorem discreteEntropy_eq_discreteCrossEntropy_reweightedDiv_iff {PY PhatY QY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hPhat : PhatY ∈ posProbSimplex Y) (hQ : QY ∈ posProbSimplex Y) :
    discreteEntropy PY =
      discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
        (reweightedModelDistDiv PY PhatY QY) ↔ QY = PY ∧ PY = PhatY := by
  have hklQ := discreteKLDiv_nonneg (fun y ↦ (hP.1 y).le) (fun y ↦ (hQ.1 y).le) hP.2 hQ.2
    (fun y hy ↦ absurd hy (hQ.1 y).ne')
  have hklPhat := discreteKLDiv_nonneg (fun y ↦ (hP.1 y).le) (fun y ↦ (hPhat.1 y).le) hP.2 hPhat.2
    (fun y hy ↦ absurd hy (hPhat.1 y).ne')
  have hzero : discreteEntropy PY =
      discreteEntropy PY + discreteKLDiv PY QY + discreteKLDiv PY PhatY ↔
      discreteKLDiv PY QY = 0 ∧ discreteKLDiv PY PhatY = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [(discreteCrossEntropy_reweightedDiv_eq_add_klDiv hP.1 hPhat.1 hQ.1).2, hzero,
    discreteKLDiv_eq_zero_iff_of_pos hP hQ, discreteKLDiv_eq_zero_iff_of_pos hP hPhat,
    eq_comm (a := PY) (b := QY)]

/-- Infimum equality characterization for Theorem 2: under $Q_Y^g(y) = Q_Y(y) / R(y)$,
$H(P_Y) = \inf_{Q_Y} H(\hat{P}_Y^g, Q_Y^g) \iff P_Y = \hat{P}_Y \iff \forall y, R(y) = 1$. -/
theorem discreteEntropy_eq_sInf_discreteCrossEntropy_reweightedDiv_iff {PY PhatY : Y → ℝ}
    (hP : PY ∈ posProbSimplex Y) (hPhat : PhatY ∈ posProbSimplex Y) :
    (discreteEntropy PY =
      sInf ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
        (reweightedModelDistDiv PY PhatY QY)) '' posProbSimplex Y) ↔ PY = PhatY) ∧
    (PY = PhatY ↔ ∀ y : Y, empiricalRatio PY PhatY y = 1) := by
  refine ⟨?_, ?_⟩
  · rw [sInf_discreteCrossEntropy_reweightedDiv_eq hP hPhat,
      show (discreteEntropy PY = discreteEntropy PY + discreteKLDiv PY PhatY) ↔
        discreteKLDiv PY PhatY = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      discreteKLDiv_eq_zero_iff_of_pos hP hPhat]
  · refine ⟨fun h y ↦ by rw [h, empiricalRatio_def, div_self (hPhat.1 y).ne'], fun h ↦ ?_⟩
    funext y; exact (div_eq_one_iff_eq (hPhat.1 y).ne').1 (h y)

/-- **Instantiation of Theorem 2 on finite-sample empirical distributions**: for any nonempty
surjective sample `s : Fin N → Y` and $P_Y \in \mathrm{posProbSimplex}(Y)$, the Appendix D
reweighted cross-entropy infimum bounds $H(P_Y)$ from above, with equality iff
$P_Y = \mathrm{empiricalDist}\,s$. -/
theorem discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv_empiricalDist
    [DecidableEq Y] {N : ℕ} (hN : 0 < N) {s : Fin N → Y} (hs : Function.Surjective s)
    {PY : Y → ℝ} (hP : PY ∈ posProbSimplex Y) :
    discreteEntropy PY ≤
      sInf ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY (empiricalDist s))
        (reweightedModelDistDiv PY (empiricalDist s) QY)) '' posProbSimplex Y) ∧
    (discreteEntropy PY =
      sInf ((fun QY ↦ discreteCrossEntropy (reweightedEmpiricalDist PY (empiricalDist s))
        (reweightedModelDistDiv PY (empiricalDist s) QY)) '' posProbSimplex Y) ↔
      PY = empiricalDist s) :=
  have hPhat := empiricalDist_mem_posProbSimplex hN hs
  ⟨discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv hP hPhat,
    (discreteEntropy_eq_sInf_discreteCrossEntropy_reweightedDiv_iff hP hPhat).1⟩

/-- Under the main-text multiplication formula $Q_Y^{\mathrm{mul}}(y) = Q_Y(y) R(y)$
(`main_AAAI2023_V2.tex` line 366),
$H(\hat{P}_Y^g, Q_Y R) = H(P_Y, Q_Y) - D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$. -/
theorem discreteCrossEntropy_reweightedMul_eq_sub_klDiv {PY PhatY QY : Y → ℝ}
    (hP : ∀ y, 0 < PY y) (hPhat : ∀ y, 0 < PhatY y) (hQ : ∀ y, 0 < QY y) :
    discreteCrossEntropy (reweightedEmpiricalDist PY PhatY) (reweightedModelDistMul PY PhatY QY) =
      discreteCrossEntropy PY QY - discreteKLDiv PY PhatY := by
  rw [reweightedEmpiricalDist_eq_of_ne_zero fun y ↦ (hPhat y).ne',
    discreteCrossEntropy_def, discreteCrossEntropy_def, discreteKLDiv_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hR : empiricalRatio PY PhatY y ≠ 0 := div_ne_zero (hP y).ne' (hPhat y).ne'
  rw [reweightedModelDistMul_def, one_div, Real.log_inv, Real.log_mul (hQ y).ne' hR,
    empiricalRatio_def, one_div, Real.log_inv]; ring

/-- **Counterexample to the main-text multiplication typo grounded in a 4-sample dataset**:
with `s : Fin 4 → Fin 2 := ![0, 1, 1, 1]`, `PhatY := empiricalDist s`, and `PY = (1/2, 1/2)`,
choosing `QY = PY` gives `H(PhatY^g, QY * R) < H(PY)`. -/
theorem exists_fin_two_empiricalDist_reweightedMul_lt_discreteEntropy :
    let s : Fin 4 → Fin 2 := ![0, 1, 1, 1]
    let PhatY : Fin 2 → ℝ := empiricalDist s
    let PY : Fin 2 → ℝ := fun _ ↦ 1 / 2
    PY ∈ posProbSimplex (Fin 2) ∧ PhatY ∈ posProbSimplex (Fin 2) ∧
    PhatY 0 = 1 / 4 ∧ PhatY 1 = 3 / 4 ∧
    discreteCrossEntropy (reweightedEmpiricalDist PY PhatY)
      (reweightedModelDistMul PY PhatY PY) < discreteEntropy PY := by
  intro s PhatY PY
  have hcard0 : (Finset.univ.filter (fun i : Fin 4 ↦ s i = 0)).card = 1 := by decide
  have hcard1 : (Finset.univ.filter (fun i : Fin 4 ↦ s i = 1)).card = 3 := by decide
  have hPhat0 : PhatY 0 = 1 / 4 := by dsimp [PhatY]; rw [empiricalDist_def, hcard0]; norm_num
  have hPhat1 : PhatY 1 = 3 / 4 := by dsimp [PhatY]; rw [empiricalDist_def, hcard1]; norm_num
  have hsurj : Function.Surjective s := fun y ↦ by fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hP : PY ∈ posProbSimplex (Fin 2) := ⟨fun _ ↦ by dsimp [PY]; norm_num, by simp [PY]⟩
  have hPhat : PhatY ∈ posProbSimplex (Fin 2) :=
    empiricalDist_mem_posProbSimplex (by decide : 0 < 4) hsurj
  have hne : PY ≠ PhatY := fun h ↦ by
    have h0 := congrFun h 0; rw [hPhat0] at h0; dsimp [PY] at h0; norm_num at h0
  have hkl_pos : 0 < discreteKLDiv PY PhatY :=
    lt_of_le_of_ne
      (discreteKLDiv_nonneg (fun y ↦ (hP.1 y).le) (fun y ↦ (hPhat.1 y).le) hP.2 hPhat.2
        (fun y hy ↦ absurd hy (hPhat.1 y).ne'))
      (Ne.symm fun h0 ↦ hne ((discreteKLDiv_eq_zero_iff_of_pos hP hPhat).1 h0))
  refine ⟨hP, hPhat, hPhat0, hPhat1, ?_⟩
  rw [discreteCrossEntropy_reweightedMul_eq_sub_klDiv hP.1 hPhat.1 hP.1, discreteCrossEntropy_self]
  linarith

end CrossEntropyMinimization

/-! ### 3. Error Bound of Entropy Learning from Empirical Distribution (Theorem 3) -/

section EmpiricalEntropyErrorBounds

variable {Y : Type*} [Fintype Y]

/-- **Upper KL decomposition of empirical entropy estimation error** (Appendix E):
$H(P_Y) - H(\hat{P}_Y) = \sum_{y \in Y} (P_Y(y) - \hat{P}_Y(y)) \log(1 / \hat{P}_Y(y)) -
D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$. -/
theorem discreteEntropy_sub_eq_sum_sub_discreteKLDiv {PY PhatY : Y → ℝ}
    (hP : ∀ y, 0 ≤ PY y) (hsupp : ∀ y, PY y ≠ 0 → 0 < PhatY y) :
    discreteEntropy PY - discreteEntropy PhatY =
      (∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y)) - discreteKLDiv PY PhatY := by
  have h1 := discreteCrossEntropy_eq_add_discreteKLDiv hP hsupp
  have hdiff : discreteCrossEntropy PY PhatY - discreteEntropy PhatY =
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y) := by
    rw [discreteCrossEntropy_def, discreteEntropy_eq_sum_mul_log_one_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  linarith

/-- **Lower KL decomposition of empirical entropy estimation error** (Appendix E):
$H(P_Y) - H(\hat{P}_Y) = \sum_{y \in Y} (P_Y(y) - \hat{P}_Y(y)) \log(1 / P_Y(y)) +
D_{\mathrm{KL}}(\hat{P}_Y \Vert P_Y)$. -/
theorem discreteEntropy_sub_eq_sum_add_discreteKLDiv {PY PhatY : Y → ℝ}
    (hPhat : ∀ y, 0 ≤ PhatY y) (hsupp : ∀ y, PhatY y ≠ 0 → 0 < PY y) :
    discreteEntropy PY - discreteEntropy PhatY =
      (∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y)) + discreteKLDiv PhatY PY := by
  have h1 := discreteCrossEntropy_eq_add_discreteKLDiv hPhat hsupp
  have hdiff : discreteEntropy PY - discreteCrossEntropy PhatY PY =
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) := by
    rw [discreteEntropy_eq_sum_mul_log_one_div, discreteCrossEntropy_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  linarith

/-- Lower bound of Theorem 3 on `probSimplex Y`. -/
theorem sum_sub_mul_log_inv_left_le_discreteEntropy_sub {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp : ∀ y, PhatY y ≠ 0 → 0 < PY y) :
    ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) ≤
      discreteEntropy PY - discreteEntropy PhatY := by
  rw [discreteEntropy_sub_eq_sum_add_discreteKLDiv hPhat.1 hsupp]
  linarith [discreteKLDiv_nonneg hPhat.1 hP.1 hPhat.2 hP.2 fun y hp0 ↦
    by_contra fun hph0 ↦ (hsupp y hph0).ne' hp0]

/-- Upper bound of Theorem 3 on `probSimplex Y`. -/
theorem discreteEntropy_sub_le_sum_sub_mul_log_inv_right {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp : ∀ y, PY y ≠ 0 → 0 < PhatY y) :
    discreteEntropy PY - discreteEntropy PhatY ≤
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y) := by
  rw [discreteEntropy_sub_eq_sum_sub_discreteKLDiv hP.1 hsupp]
  linarith [discreteKLDiv_nonneg hP.1 hPhat.1 hP.2 hPhat.2 fun y hph0 ↦
    by_contra fun hp0 ↦ (hsupp y hp0).ne' hph0]

/-- **Two-sided empirical entropy error bound (Theorem 3)** on `probSimplex Y`. -/
theorem discreteEntropy_sub_bounds {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp₁ : ∀ y, PhatY y ≠ 0 → 0 < PY y) (hsupp₂ : ∀ y, PY y ≠ 0 → 0 < PhatY y) :
    ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) ≤
      discreteEntropy PY - discreteEntropy PhatY ∧
    discreteEntropy PY - discreteEntropy PhatY ≤
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y) :=
  ⟨sum_sub_mul_log_inv_left_le_discreteEntropy_sub hP hPhat hsupp₁,
    discreteEntropy_sub_le_sum_sub_mul_log_inv_right hP hPhat hsupp₂⟩

/-- Equality in the lower bound of Theorem 3 holds if and only if $P_Y = \hat{P}_Y$. -/
theorem sum_sub_mul_log_inv_left_eq_discreteEntropy_sub_iff {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp : ∀ y, PhatY y ≠ 0 → 0 < PY y) :
    ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) =
      discreteEntropy PY - discreteEntropy PhatY ↔ PY = PhatY := by
  rw [discreteEntropy_sub_eq_sum_add_discreteKLDiv hPhat.1 hsupp,
    show (∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) =
      (∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y)) + discreteKLDiv PhatY PY) ↔
      discreteKLDiv PhatY PY = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    discreteKLDiv_eq_zero_iff_of_probSimplex hPhat hP hsupp, eq_comm]

/-- Equality in the upper bound of Theorem 3 holds if and only if $P_Y = \hat{P}_Y$. -/
theorem discreteEntropy_sub_eq_sum_sub_mul_log_inv_right_iff {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp : ∀ y, PY y ≠ 0 → 0 < PhatY y) :
    discreteEntropy PY - discreteEntropy PhatY =
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y) ↔ PY = PhatY := by
  rw [discreteEntropy_sub_eq_sum_sub_discreteKLDiv hP.1 hsupp,
    show ((∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y)) - discreteKLDiv PY PhatY =
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y)) ↔
      discreteKLDiv PY PhatY = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    discreteKLDiv_eq_zero_iff_of_probSimplex hP hPhat hsupp]

/-- The upper and lower bounds of Theorem 3 coincide if and only if $P_Y = \hat{P}_Y$. -/
theorem discreteEntropy_sub_upper_eq_lower_iff {PY PhatY : Y → ℝ}
    (hP : PY ∈ probSimplex Y) (hPhat : PhatY ∈ probSimplex Y)
    (hsupp₁ : ∀ y, PhatY y ≠ 0 → 0 < PY y) (hsupp₂ : ∀ y, PY y ≠ 0 → 0 < PhatY y) :
    ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PY y) =
      ∑ y : Y, (PY y - PhatY y) * Real.log (1 / PhatY y) ↔ PY = PhatY := by
  have hlow := sum_sub_mul_log_inv_left_le_discreteEntropy_sub hP hPhat hsupp₁
  have hhigh := discreteEntropy_sub_le_sum_sub_mul_log_inv_right hP hPhat hsupp₂
  refine ⟨fun heq ↦ (discreteEntropy_sub_eq_sum_sub_mul_log_inv_right_iff hP hPhat hsupp₂).1
    (by linarith), fun h ↦ by subst h; simp⟩

/-- **Instantiation of Theorem 3 on finite-sample empirical distributions**: for any nonempty
surjective sample `s : Fin N → Y` and $P_Y \in \mathrm{posProbSimplex}(Y)$, the two-sided
Theorem 3 bounds hold for $H(P_Y) - H(\mathrm{empiricalDist}\,s)$. -/
theorem discreteEntropy_sub_bounds_empiricalDist [DecidableEq Y] {N : ℕ} (hN : 0 < N)
    {s : Fin N → Y} (hs : Function.Surjective s) {PY : Y → ℝ} (hP : PY ∈ posProbSimplex Y) :
    ∑ y : Y, (PY y - empiricalDist s y) * Real.log (1 / PY y) ≤
      discreteEntropy PY - discreteEntropy (empiricalDist s) ∧
    discreteEntropy PY - discreteEntropy (empiricalDist s) ≤
      ∑ y : Y, (PY y - empiricalDist s y) * Real.log (1 / empiricalDist s y) :=
  have hPhat := empiricalDist_mem_posProbSimplex hN hs
  discreteEntropy_sub_bounds (posProbSimplex_subset_probSimplex hP)
    (posProbSimplex_subset_probSimplex hPhat) (fun y _ ↦ hP.1 y) (fun y _ ↦ hPhat.1 y)

end EmpiricalEntropyErrorBounds

end Papers.arxiv_2209_10058

end
