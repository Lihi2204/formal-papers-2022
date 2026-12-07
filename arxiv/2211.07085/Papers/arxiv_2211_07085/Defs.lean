module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2211_07085.TannerGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node-Degree and Bivariate Edge Ensembles for Correlated LDPC Codes (`arXiv:2211.07085v2`)

Node-degree bipartite LDPC ensembles, stub-count balance, normalized load, marginal edge-endpoint
degree distributions, and general bivariate degree-degree correlated edge ensembles (with induced
node degree distributions and discrete probability measure on $\mathbb{N} \times \mathbb{N}$) for
Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree
Correlated Low-density Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v2`),
formalized under standard Lean axioms.

## Main declarations

- **Node-degree bipartite LDPC ensembles** (`BipartiteLDPCEnsemble`):
  `BipartiteLDPCEnsemble`, `BipartiteLDPCEnsemble.avgVarDeg`, `BipartiteLDPCEnsemble.avgCheckDeg`,
  `BipartiteLDPCEnsemble.avgVarDeg_pos`, `BipartiteLDPCEnsemble.avgCheckDeg_pos`,
  `BipartiteLDPCEnsemble.stubBalance_eq`, `BipartiteLDPCEnsemble.normalizedLoad`,
  `BipartiteLDPCEnsemble.normalizedLoad_pos`, `BipartiteLDPCEnsemble.normalizedLoad_eq_div_avgDeg`,
  `BipartiteLDPCEnsemble.varEdgeDegDist`, `BipartiteLDPCEnsemble.checkEdgeDegDist`,
  `BipartiteLDPCEnsemble.sum_varEdgeDegDist`, `BipartiteLDPCEnsemble.sum_checkEdgeDegDist`.
- **Bivariate degree-degree edge ensembles** (`BivariateEdgeEnsemble`):
  `BivariateEdgeEnsemble`, `BivariateEdgeEnsemble.minVarDeg`, `BivariateEdgeEnsemble.maxCheckDeg`,
  `BivariateEdgeEnsemble.varEdgeMarginal`, `BivariateEdgeEnsemble.checkEdgeMarginal`,
  `BivariateEdgeEnsemble.condCheckGivenVar`, `BivariateEdgeEnsemble.condVarGivenCheck`,
  `BivariateEdgeEnsemble.invAvgVarDeg`, `BivariateEdgeEnsemble.invAvgCheckDeg`,
  `BivariateEdgeEnsemble.avgVarDeg`, `BivariateEdgeEnsemble.avgCheckDeg`,
  `BivariateEdgeEnsemble.normalizedLoad`, `BivariateEdgeEnsemble.varNodeDist`,
  `BivariateEdgeEnsemble.checkNodeDist`, `BivariateEdgeEnsemble.toBipartiteLDPCEnsemble`,
  `BivariateEdgeEnsemble.independentProduct`, `BivariateEdgeEnsemble.toPMF`,
  `BivariateEdgeEnsemble.edgeMeasure`.
- **Concrete non-vacuity witnesses**:
  `sampleBipartiteEnsemble`, `sampleBivariateEnsemble`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`):
- Section II, `\label{eq:const1111}` and `\label{eq:const1155}`:
  `BipartiteLDPCEnsemble`, `BipartiteLDPCEnsemble.stubBalance_eq`,
  `BipartiteLDPCEnsemble.normalizedLoad_eq_div_avgDeg`.
- Section II-A, `\label{eq:const2222c}` and `\label{eq:const2222d}`:
  `BipartiteLDPCEnsemble.varEdgeDegDist`, `BipartiteLDPCEnsemble.checkEdgeDegDist`.
- Section II-B, `\label{eq:genc1111}`–`\label{eq:genc5555}`:
  `BivariateEdgeEnsemble` marginals, conditionals, induced node distributions, and `PMF`/`Measure`.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators ENNReal
open Finset MeasureTheory

/-! ### 1. Node-Degree Bipartite Ensembles, Stub Balance, and Edge Marginals -/

/-- A bipartite LDPC code ensemble specified by variable-node degree distribution `varDegDist` on
`varDegs`, check-node degree distribution `checkDegDist` on `checkDegs`, blocklength `numVarNodes`,
and parity-check count `numCheckNodes` satisfying stub-count balance `n E[X] = (n - k) E[Y]`. -/
@[ext]
structure BipartiteLDPCEnsemble where
  /-- Finite set of positive variable-node degrees. -/
  varDegs : Finset ℕ
  /-- Finite set of positive check-node degrees. -/
  checkDegs : Finset ℕ
  /-- Probability distribution $p_X(x)$ of a randomly selected variable node's degree. -/
  varDegDist : ℕ → ℝ
  /-- Probability distribution $p_Y(y)$ of a randomly selected check node's degree. -/
  checkDegDist : ℕ → ℝ
  /-- Number $n$ of variable nodes. -/
  numVarNodes : ℕ
  /-- Number $n - k$ of check nodes. -/
  numCheckNodes : ℕ
  /-- Every variable node in the ensemble has positive degree. -/
  varDegs_pos : ∀ x ∈ varDegs, 0 < x
  /-- Every check node in the ensemble has positive degree. -/
  checkDegs_pos : ∀ y ∈ checkDegs, 0 < y
  /-- Nonnegativity of `varDegDist`. -/
  varDegDist_nonneg : ∀ x, 0 ≤ varDegDist x
  /-- Nonnegativity of `checkDegDist`. -/
  checkDegDist_nonneg : ∀ y, 0 ≤ checkDegDist y
  /-- Support normalization of `varDegDist` outside `varDegs`. -/
  varDegDist_support : ∀ x, x ∉ varDegs → varDegDist x = 0
  /-- Support normalization of `checkDegDist` outside `checkDegs`. -/
  checkDegDist_support : ∀ y, y ∉ checkDegs → checkDegDist y = 0
  /-- Normalization $\sum_x p_X(x) = 1$. -/
  sum_varDegDist : ∑ x ∈ varDegs, varDegDist x = 1
  /-- Normalization $\sum_y p_Y(y) = 1$. -/
  sum_checkDegDist : ∑ y ∈ checkDegs, checkDegDist y = 1
  /-- Positive number of variable nodes $n > 0$. -/
  numVarNodes_pos : 0 < numVarNodes
  /-- Positive number of check nodes $n - k > 0$. -/
  numCheckNodes_pos : 0 < numCheckNodes
  /-- Stub-count balance $n \mathbf{E}[X] = (n - k) \mathbf{E}[Y]$. -/
  stubBalance :
    (numVarNodes : ℝ) * (∑ x ∈ varDegs, (x : ℝ) * varDegDist x) =
      (numCheckNodes : ℝ) * (∑ y ∈ checkDegs, (y : ℝ) * checkDegDist y)

namespace BipartiteLDPCEnsemble

/-- Average degree $\mathbf{E}[X] = \sum_x x\, p_X(x)$ of a randomly selected variable node. -/
def avgVarDeg (E : BipartiteLDPCEnsemble) : ℝ :=
  ∑ x ∈ E.varDegs, (x : ℝ) * E.varDegDist x

/-- Definitional unfolding of `BipartiteLDPCEnsemble.avgVarDeg`. -/
lemma avgVarDeg_def (E : BipartiteLDPCEnsemble) :
    E.avgVarDeg = ∑ x ∈ E.varDegs, (x : ℝ) * E.varDegDist x := by rfl

/-- Average degree $\mathbf{E}[Y] = \sum_y y\, p_Y(y)$ of a randomly selected check node. -/
def avgCheckDeg (E : BipartiteLDPCEnsemble) : ℝ :=
  ∑ y ∈ E.checkDegs, (y : ℝ) * E.checkDegDist y

/-- Definitional unfolding of `BipartiteLDPCEnsemble.avgCheckDeg`. -/
lemma avgCheckDeg_def (E : BipartiteLDPCEnsemble) :
    E.avgCheckDeg = ∑ y ∈ E.checkDegs, (y : ℝ) * E.checkDegDist y := by rfl

private lemma weighted_sum_pos_of_sum_one {S : Finset ℕ} {p : ℕ → ℝ}
    (hpos : ∀ d ∈ S, 0 < d) (hnn : ∀ d, 0 ≤ p d) (hsum : ∑ d ∈ S, p d = 1) :
    0 < ∑ d ∈ S, (d : ℝ) * p d := by
  have hex : ∃ d ∈ S, 0 < p d := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ d ∈ S, p d ≤ 0 := Finset.sum_nonpos fun d hd ↦ hcon d hd
    linarith
  obtain ⟨d₀, hd₀S, hd₀p⟩ := hex
  have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr (hpos d₀ hd₀S)
  exact lt_of_lt_of_le (mul_pos hd₀_pos hd₀p)
    (Finset.single_le_sum (fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (hnn d)) hd₀S)

/-- Strict positivity $\mathbf{E}[X] > 0$ of the average variable-node degree. -/
theorem avgVarDeg_pos (E : BipartiteLDPCEnsemble) : 0 < E.avgVarDeg :=
  weighted_sum_pos_of_sum_one E.varDegs_pos E.varDegDist_nonneg E.sum_varDegDist

/-- Strict positivity $\mathbf{E}[Y] > 0$ of the average check-node degree. -/
theorem avgCheckDeg_pos (E : BipartiteLDPCEnsemble) : 0 < E.avgCheckDeg :=
  weighted_sum_pos_of_sum_one E.checkDegs_pos E.checkDegDist_nonneg E.sum_checkDegDist

/-- Stub-count balance equation $n \mathbf{E}[X] = (n - k) \mathbf{E}[Y]$. -/
theorem stubBalance_eq (E : BipartiteLDPCEnsemble) :
    (E.numVarNodes : ℝ) * E.avgVarDeg = (E.numCheckNodes : ℝ) * E.avgCheckDeg :=
  E.stubBalance

/-- Normalized load $G = \frac{n}{n - k}$ of the ensemble. -/
noncomputable def normalizedLoad (E : BipartiteLDPCEnsemble) : ℝ :=
  (E.numVarNodes : ℝ) / (E.numCheckNodes : ℝ)

/-- Definitional unfolding of `BipartiteLDPCEnsemble.normalizedLoad`. -/
lemma normalizedLoad_def (E : BipartiteLDPCEnsemble) :
    E.normalizedLoad = (E.numVarNodes : ℝ) / (E.numCheckNodes : ℝ) := by rfl

/-- Strict positivity $G > 0$ of the normalized load. -/
theorem normalizedLoad_pos (E : BipartiteLDPCEnsemble) : 0 < E.normalizedLoad :=
  div_pos (Nat.cast_pos.mpr E.numVarNodes_pos) (Nat.cast_pos.mpr E.numCheckNodes_pos)

/-- Ratio identity $G = \frac{n}{n - k} = \frac{\mathbf{E}[Y]}{\mathbf{E}[X]}$. -/
theorem normalizedLoad_eq_div_avgDeg (E : BipartiteLDPCEnsemble) :
    E.normalizedLoad = E.avgCheckDeg / E.avgVarDeg := by
  rw [normalizedLoad_def, div_eq_div_iff
    (Nat.cast_ne_zero.mpr E.numCheckNodes_pos.ne') E.avgVarDeg_pos.ne']
  linarith [E.stubBalance_eq]

/-- Marginal probability $\Pr(X_e = x) = \frac{x\, p_X(x)}{\mathbf{E}[X]}$ that the variable end
of a randomly selected edge has degree `x`. -/
noncomputable def varEdgeDegDist (E : BipartiteLDPCEnsemble) (x : ℕ) : ℝ :=
  (x : ℝ) * E.varDegDist x / E.avgVarDeg

/-- Definitional unfolding of `BipartiteLDPCEnsemble.varEdgeDegDist`. -/
lemma varEdgeDegDist_def (E : BipartiteLDPCEnsemble) :
    E.varEdgeDegDist = fun x : ℕ ↦ (x : ℝ) * E.varDegDist x / E.avgVarDeg := by rfl

/-- Evaluation of `BipartiteLDPCEnsemble.varEdgeDegDist` at degree `x`. -/
@[simp, grind =]
theorem varEdgeDegDist_apply (E : BipartiteLDPCEnsemble) (x : ℕ) :
    E.varEdgeDegDist x = (x : ℝ) * E.varDegDist x / E.avgVarDeg := by rfl

/-- Marginal probability $\Pr(Y_e = y) = \frac{y\, p_Y(y)}{\mathbf{E}[Y]}$ that the check end
of a randomly selected edge has degree `y`. -/
noncomputable def checkEdgeDegDist (E : BipartiteLDPCEnsemble) (y : ℕ) : ℝ :=
  (y : ℝ) * E.checkDegDist y / E.avgCheckDeg

/-- Definitional unfolding of `BipartiteLDPCEnsemble.checkEdgeDegDist`. -/
lemma checkEdgeDegDist_def (E : BipartiteLDPCEnsemble) :
    E.checkEdgeDegDist = fun y : ℕ ↦ (y : ℝ) * E.checkDegDist y / E.avgCheckDeg := by rfl

/-- Evaluation of `BipartiteLDPCEnsemble.checkEdgeDegDist` at degree `y`. -/
@[simp, grind =]
theorem checkEdgeDegDist_apply (E : BipartiteLDPCEnsemble) (y : ℕ) :
    E.checkEdgeDegDist y = (y : ℝ) * E.checkDegDist y / E.avgCheckDeg := by rfl

/-- Nonnegativity of `varEdgeDegDist`. -/
theorem varEdgeDegDist_nonneg (E : BipartiteLDPCEnsemble) (x : ℕ) :
    0 ≤ E.varEdgeDegDist x :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg x) (E.varDegDist_nonneg x)) E.avgVarDeg_pos.le

/-- Nonnegativity of `checkEdgeDegDist`. -/
theorem checkEdgeDegDist_nonneg (E : BipartiteLDPCEnsemble) (y : ℕ) :
    0 ≤ E.checkEdgeDegDist y :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg y) (E.checkDegDist_nonneg y)) E.avgCheckDeg_pos.le

/-- `varEdgeDegDist` vanishes outside `E.varDegs`. -/
theorem varEdgeDegDist_eq_zero_of_not_mem (E : BipartiteLDPCEnsemble) {x : ℕ}
    (hx : x ∉ E.varDegs) : E.varEdgeDegDist x = 0 := by
  simp [E.varDegDist_support x hx]

/-- `checkEdgeDegDist` vanishes outside `E.checkDegs`. -/
theorem checkEdgeDegDist_eq_zero_of_not_mem (E : BipartiteLDPCEnsemble) {y : ℕ}
    (hy : y ∉ E.checkDegs) : E.checkEdgeDegDist y = 0 := by
  simp [E.checkDegDist_support y hy]

/-- Normalization $\sum_x \Pr(X_e = x) = 1$ of the variable-end edge degree distribution. -/
theorem sum_varEdgeDegDist (E : BipartiteLDPCEnsemble) :
    ∑ x ∈ E.varDegs, E.varEdgeDegDist x = 1 := by
  simp_rw [varEdgeDegDist_apply, ← Finset.sum_div, ← avgVarDeg_def]
  exact div_self E.avgVarDeg_pos.ne'

/-- Normalization $\sum_y \Pr(Y_e = y) = 1$ of the check-end edge degree distribution. -/
theorem sum_checkEdgeDegDist (E : BipartiteLDPCEnsemble) :
    ∑ y ∈ E.checkDegs, E.checkEdgeDegDist y = 1 := by
  simp_rw [checkEdgeDegDist_apply, ← Finset.sum_div, ← avgCheckDeg_def]
  exact div_self E.avgCheckDeg_pos.ne'

end BipartiteLDPCEnsemble

/-! ### 2. Bivariate Edge-Degree Ensembles, Induced Node Distributions, and Edge Measure -/

/-- A degree-degree correlated LDPC edge ensemble specified by a joint bivariate distribution
$\Pr(X_e = x, Y_e = y)$ on `varDegs ×ˢ checkDegs`. -/
@[ext]
structure BivariateEdgeEnsemble where
  /-- Finite set of positive variable-node degrees. -/
  varDegs : Finset ℕ
  /-- Finite set of positive check-node degrees. -/
  checkDegs : Finset ℕ
  /-- Joint edge degree distribution $\Pr(X_e = x, Y_e = y)$. -/
  jointProb : ℕ → ℕ → ℝ
  /-- Every variable-node degree in the support is positive. -/
  varDegs_pos : ∀ x ∈ varDegs, 0 < x
  /-- Every check-node degree in the support is positive. -/
  checkDegs_pos : ∀ y ∈ checkDegs, 0 < y
  /-- Nonnegativity of `jointProb`. -/
  jointProb_nonneg : ∀ x y, 0 ≤ jointProb x y
  /-- Support normalization of `jointProb` outside `varDegs ×ˢ checkDegs`. -/
  jointProb_support : ∀ x y, (x ∉ varDegs ∨ y ∉ checkDegs) → jointProb x y = 0
  /-- Total probability $\sum_{x, y} \Pr(X_e = x, Y_e = y) = 1$. -/
  sum_jointProb : ∑ x ∈ varDegs, ∑ y ∈ checkDegs, jointProb x y = 1

namespace BivariateEdgeEnsemble

/-- Nonemptiness of `B.varDegs`. -/
theorem varDegs_nonempty (B : BivariateEdgeEnsemble) : B.varDegs.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := B.sum_jointProb
  simp [h] at hsum

/-- Nonemptiness of `B.checkDegs`. -/
theorem checkDegs_nonempty (B : BivariateEdgeEnsemble) : B.checkDegs.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := B.sum_jointProb
  simp [h] at hsum

/-- Minimum variable-node degree $d_{v,\min}$ in the ensemble support `B.varDegs`. -/
def minVarDeg (B : BivariateEdgeEnsemble) : ℕ :=
  B.varDegs.min' B.varDegs_nonempty

/-- Definitional unfolding of `BivariateEdgeEnsemble.minVarDeg`. -/
lemma minVarDeg_def (B : BivariateEdgeEnsemble) :
    B.minVarDeg = B.varDegs.min' B.varDegs_nonempty := by rfl

/-- Maximum check-node degree $d_{c,\max}$ in the ensemble support `B.checkDegs`. -/
def maxCheckDeg (B : BivariateEdgeEnsemble) : ℕ :=
  B.checkDegs.max' B.checkDegs_nonempty

/-- Definitional unfolding of `BivariateEdgeEnsemble.maxCheckDeg`. -/
lemma maxCheckDeg_def (B : BivariateEdgeEnsemble) :
    B.maxCheckDeg = B.checkDegs.max' B.checkDegs_nonempty := by rfl

/-- Lower-bound property $d_{v,\min} \le x$ for every $x \in B.\mathrm{varDegs}$. -/
theorem minVarDeg_le (B : BivariateEdgeEnsemble) {x : ℕ} (hx : x ∈ B.varDegs) :
    B.minVarDeg ≤ x := by
  rw [minVarDeg_def]
  exact Finset.min'_le B.varDegs x hx

/-- Characterization $k \le d_{v,\min} \leftrightarrow \forall x \in B.\mathrm{varDegs},\, k \le x$.
-/
@[simp, grind =]
theorem le_minVarDeg_iff (B : BivariateEdgeEnsemble) {k : ℕ} :
    k ≤ B.minVarDeg ↔ ∀ x ∈ B.varDegs, k ≤ x := by
  rw [minVarDeg_def]
  exact Finset.le_min'_iff B.varDegs B.varDegs_nonempty

/-- Upper-bound property $y \le d_{c,\max}$ for every $y \in B.\mathrm{checkDegs}$. -/
theorem le_maxCheckDeg (B : BivariateEdgeEnsemble) {y : ℕ} (hy : y ∈ B.checkDegs) :
    y ≤ B.maxCheckDeg := by
  rw [maxCheckDeg_def]
  exact Finset.le_max' B.checkDegs y hy

/-- Characterization $d_{c,\max} \le k \leftrightarrow
\forall y \in B.\mathrm{checkDegs},\, y \le k$. -/
@[simp, grind =]
theorem maxCheckDeg_le_iff (B : BivariateEdgeEnsemble) {k : ℕ} :
    B.maxCheckDeg ≤ k ↔ ∀ y ∈ B.checkDegs, y ≤ k := by
  rw [maxCheckDeg_def]
  exact Finset.max'_le_iff B.checkDegs B.checkDegs_nonempty

/-- Strict positivity $0 < d_{c,\max}$ of the maximum check-node degree. -/
theorem maxCheckDeg_pos (B : BivariateEdgeEnsemble) : 0 < B.maxCheckDeg := by
  rw [maxCheckDeg_def]
  exact B.checkDegs_pos _ (Finset.max'_mem B.checkDegs B.checkDegs_nonempty)

/-- Variable-end edge marginal $p_{X_e}(x) = \sum_y \Pr(X_e = x, Y_e = y)$. -/
def varEdgeMarginal (B : BivariateEdgeEnsemble) (x : ℕ) : ℝ :=
  ∑ y ∈ B.checkDegs, B.jointProb x y

lemma varEdgeMarginal_def (B : BivariateEdgeEnsemble) :
    B.varEdgeMarginal = fun x : ℕ ↦ ∑ y ∈ B.checkDegs, B.jointProb x y := by rfl

@[simp, grind =]
theorem varEdgeMarginal_apply (B : BivariateEdgeEnsemble) (x : ℕ) :
    B.varEdgeMarginal x = ∑ y ∈ B.checkDegs, B.jointProb x y := by rfl

/-- Check-end edge marginal $p_{Y_e}(y) = \sum_x \Pr(X_e = x, Y_e = y)$. -/
def checkEdgeMarginal (B : BivariateEdgeEnsemble) (y : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, B.jointProb x y

lemma checkEdgeMarginal_def (B : BivariateEdgeEnsemble) :
    B.checkEdgeMarginal = fun y : ℕ ↦ ∑ x ∈ B.varDegs, B.jointProb x y := by rfl

@[simp, grind =]
theorem checkEdgeMarginal_apply (B : BivariateEdgeEnsemble) (y : ℕ) :
    B.checkEdgeMarginal y = ∑ x ∈ B.varDegs, B.jointProb x y := by rfl

/-- Conditional distribution $\Pr(Y_e = y \mid X_e = x) = \frac{\Pr(X_e = x, Y_e = y)}{p_{X_e}(x)}$
(evaluating to `0` when $p_{X_e}(x) = 0$). -/
noncomputable def condCheckGivenVar (B : BivariateEdgeEnsemble) (x y : ℕ) : ℝ :=
  B.jointProb x y / B.varEdgeMarginal x

lemma condCheckGivenVar_def (B : BivariateEdgeEnsemble) :
    B.condCheckGivenVar = fun x y : ℕ ↦ B.jointProb x y / B.varEdgeMarginal x := by rfl

@[simp, grind =]
theorem condCheckGivenVar_apply (B : BivariateEdgeEnsemble) (x y : ℕ) :
    B.condCheckGivenVar x y = B.jointProb x y / B.varEdgeMarginal x := by rfl

/-- Conditional distribution $\Pr(X_e = x \mid Y_e = y) = \frac{\Pr(X_e = x, Y_e = y)}{p_{Y_e}(y)}$
(evaluating to `0` when $p_{Y_e}(y) = 0$). -/
noncomputable def condVarGivenCheck (B : BivariateEdgeEnsemble) (x y : ℕ) : ℝ :=
  B.jointProb x y / B.checkEdgeMarginal y

lemma condVarGivenCheck_def (B : BivariateEdgeEnsemble) :
    B.condVarGivenCheck = fun x y : ℕ ↦ B.jointProb x y / B.checkEdgeMarginal y := by rfl

@[simp, grind =]
theorem condVarGivenCheck_apply (B : BivariateEdgeEnsemble) (x y : ℕ) :
    B.condVarGivenCheck x y = B.jointProb x y / B.checkEdgeMarginal y := by rfl

/-- Nonnegativity of `varEdgeMarginal`. -/
theorem varEdgeMarginal_nonneg (B : BivariateEdgeEnsemble) (x : ℕ) :
    0 ≤ B.varEdgeMarginal x :=
  Finset.sum_nonneg fun y _ ↦ B.jointProb_nonneg x y

/-- Nonnegativity of `checkEdgeMarginal`. -/
theorem checkEdgeMarginal_nonneg (B : BivariateEdgeEnsemble) (y : ℕ) :
    0 ≤ B.checkEdgeMarginal y :=
  Finset.sum_nonneg fun x _ ↦ B.jointProb_nonneg x y

/-- Nonnegativity of `condCheckGivenVar`. -/
theorem condCheckGivenVar_nonneg (B : BivariateEdgeEnsemble) (x y : ℕ) :
    0 ≤ B.condCheckGivenVar x y :=
  div_nonneg (B.jointProb_nonneg x y) (B.varEdgeMarginal_nonneg x)

/-- Nonnegativity of `condVarGivenCheck`. -/
theorem condVarGivenCheck_nonneg (B : BivariateEdgeEnsemble) (x y : ℕ) :
    0 ≤ B.condVarGivenCheck x y :=
  div_nonneg (B.jointProb_nonneg x y) (B.checkEdgeMarginal_nonneg y)

/-- `varEdgeMarginal` vanishes outside `B.varDegs`. -/
theorem varEdgeMarginal_eq_zero_of_not_mem (B : BivariateEdgeEnsemble) {x : ℕ}
    (hx : x ∉ B.varDegs) : B.varEdgeMarginal x = 0 := by
  rw [varEdgeMarginal_apply]
  exact Finset.sum_eq_zero fun y _ ↦ B.jointProb_support x y (Or.inl hx)

/-- `checkEdgeMarginal` vanishes outside `B.checkDegs`. -/
theorem checkEdgeMarginal_eq_zero_of_not_mem (B : BivariateEdgeEnsemble) {y : ℕ}
    (hy : y ∉ B.checkDegs) : B.checkEdgeMarginal y = 0 := by
  rw [checkEdgeMarginal_apply]
  exact Finset.sum_eq_zero fun x _ ↦ B.jointProb_support x y (Or.inr hy)

/-- Normalization $\sum_x p_{X_e}(x) = 1$. -/
theorem sum_varEdgeMarginal (B : BivariateEdgeEnsemble) :
    ∑ x ∈ B.varDegs, B.varEdgeMarginal x = 1 :=
  B.sum_jointProb

/-- Normalization $\sum_y p_{Y_e}(y) = 1$. -/
theorem sum_checkEdgeMarginal (B : BivariateEdgeEnsemble) :
    ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y = 1 := by
  simp_rw [checkEdgeMarginal_apply]
  rw [Finset.sum_comm]
  exact B.sum_jointProb

/-- Unconditional product identity $p_{X_e}(x) \Pr(Y_e = y \mid X_e = x) = \Pr(X_e = x, Y_e = y)$
for all $y \in B.\mathrm{checkDegs}$ (holding even when $p_{X_e}(x) = 0$). -/
theorem varEdgeMarginal_mul_condCheckGivenVar (B : BivariateEdgeEnsemble) (x : ℕ)
    {y : ℕ} (hy : y ∈ B.checkDegs) :
    B.varEdgeMarginal x * B.condCheckGivenVar x y = B.jointProb x y := by
  rcases eq_or_lt_of_le (B.varEdgeMarginal_nonneg x) with h0 | hpos
  · have hj0 : B.jointProb x y = 0 := le_antisymm
      ((Finset.single_le_sum (fun y' _ ↦ B.jointProb_nonneg x y') hy).trans_eq h0.symm)
      (B.jointProb_nonneg x y)
    rw [condCheckGivenVar_apply, ← h0, hj0, zero_mul]
  · rw [condCheckGivenVar_apply, mul_div_cancel₀ _ hpos.ne']

/-- Unconditional product identity $p_{Y_e}(y) \Pr(X_e = x \mid Y_e = y) = \Pr(X_e = x, Y_e = y)$
for all $x \in B.\mathrm{varDegs}$ (holding even when $p_{Y_e}(y) = 0$). -/
theorem checkEdgeMarginal_mul_condVarGivenCheck (B : BivariateEdgeEnsemble)
    {x : ℕ} (hx : x ∈ B.varDegs) (y : ℕ) :
    B.checkEdgeMarginal y * B.condVarGivenCheck x y = B.jointProb x y := by
  rcases eq_or_lt_of_le (B.checkEdgeMarginal_nonneg y) with h0 | hpos
  · have hj0 : B.jointProb x y = 0 := le_antisymm
      ((Finset.single_le_sum (fun x' _ ↦ B.jointProb_nonneg x' y) hx).trans_eq h0.symm)
      (B.jointProb_nonneg x y)
    rw [condVarGivenCheck_apply, ← h0, hj0, zero_mul]
  · rw [condVarGivenCheck_apply, mul_div_cancel₀ _ hpos.ne']

/-- Conditional normalization $\sum_y \Pr(Y_e = y \mid X_e = x) = 1$ whenever $p_{X_e}(x) > 0$. -/
theorem sum_condCheckGivenVar (B : BivariateEdgeEnsemble) {x : ℕ}
    (hx : 0 < B.varEdgeMarginal x) :
    ∑ y ∈ B.checkDegs, B.condCheckGivenVar x y = 1 := by
  simp_rw [condCheckGivenVar_apply, ← Finset.sum_div, ← varEdgeMarginal_apply]
  exact div_self hx.ne'

/-- Sub-probability bound $\sum_y \Pr(Y_e = y \mid X_e = x) \le 1$ for all $x \in \mathbb{N}$. -/
theorem sum_condCheckGivenVar_le_one (B : BivariateEdgeEnsemble) (x : ℕ) :
    ∑ y ∈ B.checkDegs, B.condCheckGivenVar x y ≤ 1 := by
  rcases eq_or_lt_of_le (B.varEdgeMarginal_nonneg x) with h0 | hpos
  · simp_rw [condCheckGivenVar_apply, ← h0, div_zero, Finset.sum_const_zero]
    exact zero_le_one
  · exact (B.sum_condCheckGivenVar hpos).le

/-- Conditional normalization $\sum_x \Pr(X_e = x \mid Y_e = y) = 1$ whenever $p_{Y_e}(y) > 0$. -/
theorem sum_condVarGivenCheck (B : BivariateEdgeEnsemble) {y : ℕ}
    (hy : 0 < B.checkEdgeMarginal y) :
    ∑ x ∈ B.varDegs, B.condVarGivenCheck x y = 1 := by
  simp_rw [condVarGivenCheck_apply, ← Finset.sum_div, ← checkEdgeMarginal_apply]
  exact div_self hy.ne'

/-- Sub-probability bound $\sum_x \Pr(X_e = x \mid Y_e = y) \le 1$ for all $y \in \mathbb{N}$. -/
theorem sum_condVarGivenCheck_le_one (B : BivariateEdgeEnsemble) (y : ℕ) :
    ∑ x ∈ B.varDegs, B.condVarGivenCheck x y ≤ 1 := by
  rcases eq_or_lt_of_le (B.checkEdgeMarginal_nonneg y) with h0 | hpos
  · simp_rw [condVarGivenCheck_apply, ← h0, div_zero, Finset.sum_const_zero]
    exact zero_le_one
  · exact (B.sum_condVarGivenCheck hpos).le

/-- Inverse average variable-node degree $\sum_{x'} p_{X_e}(x') / x'$. -/
noncomputable def invAvgVarDeg (B : BivariateEdgeEnsemble) : ℝ :=
  ∑ x ∈ B.varDegs, B.varEdgeMarginal x / (x : ℝ)

lemma invAvgVarDeg_def (B : BivariateEdgeEnsemble) :
    B.invAvgVarDeg = ∑ x ∈ B.varDegs, B.varEdgeMarginal x / (x : ℝ) := by rfl

/-- Inverse average check-node degree $\sum_{y'} p_{Y_e}(y') / y'$. -/
noncomputable def invAvgCheckDeg (B : BivariateEdgeEnsemble) : ℝ :=
  ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y / (y : ℝ)

lemma invAvgCheckDeg_def (B : BivariateEdgeEnsemble) :
    B.invAvgCheckDeg = ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y / (y : ℝ) := by rfl

private lemma inv_weighted_sum_pos {S : Finset ℕ} {p : ℕ → ℝ}
    (hpos : ∀ d ∈ S, 0 < d) (hnn : ∀ d, 0 ≤ p d) (hsum : ∑ d ∈ S, p d = 1) :
    0 < ∑ d ∈ S, p d / (d : ℝ) := by
  have hex : ∃ d ∈ S, 0 < p d := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ d ∈ S, p d ≤ 0 := Finset.sum_nonpos fun d hd ↦ hcon d hd
    linarith
  obtain ⟨d₀, hd₀S, hd₀p⟩ := hex
  have hd₀_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr (hpos d₀ hd₀S)
  exact lt_of_lt_of_le (div_pos hd₀p hd₀_pos)
    (Finset.single_le_sum (fun d _ ↦ div_nonneg (hnn d) (Nat.cast_nonneg d)) hd₀S)

/-- Strict positivity of `invAvgVarDeg`. -/
theorem invAvgVarDeg_pos (B : BivariateEdgeEnsemble) : 0 < B.invAvgVarDeg :=
  inv_weighted_sum_pos B.varDegs_pos B.varEdgeMarginal_nonneg B.sum_varEdgeMarginal

/-- Strict positivity of `invAvgCheckDeg`. -/
theorem invAvgCheckDeg_pos (B : BivariateEdgeEnsemble) : 0 < B.invAvgCheckDeg :=
  inv_weighted_sum_pos B.checkDegs_pos B.checkEdgeMarginal_nonneg B.sum_checkEdgeMarginal

/-- Induced average variable-node degree
$\mathbf{E}[X] = \left(\sum_{x'} p_{X_e}(x') / x'\right)^{-1}$. -/
noncomputable def avgVarDeg (B : BivariateEdgeEnsemble) : ℝ :=
  1 / B.invAvgVarDeg

lemma avgVarDeg_def (B : BivariateEdgeEnsemble) :
    B.avgVarDeg = 1 / B.invAvgVarDeg := by rfl

/-- Induced average check-node degree
$\mathbf{E}[Y] = \left(\sum_{y'} p_{Y_e}(y') / y'\right)^{-1}$. -/
noncomputable def avgCheckDeg (B : BivariateEdgeEnsemble) : ℝ :=
  1 / B.invAvgCheckDeg

lemma avgCheckDeg_def (B : BivariateEdgeEnsemble) :
    B.avgCheckDeg = 1 / B.invAvgCheckDeg := by rfl

/-- Strict positivity $\mathbf{E}[X] > 0$ of the induced average variable-node degree. -/
theorem avgVarDeg_pos (B : BivariateEdgeEnsemble) : 0 < B.avgVarDeg :=
  div_pos zero_lt_one B.invAvgVarDeg_pos

/-- Strict positivity $\mathbf{E}[Y] > 0$ of the induced average check-node degree. -/
theorem avgCheckDeg_pos (B : BivariateEdgeEnsemble) : 0 < B.avgCheckDeg :=
  div_pos zero_lt_one B.invAvgCheckDeg_pos

/-- Induced normalized load $G = \frac{\mathbf{E}[Y]}{\mathbf{E}[X]}$. -/
noncomputable def normalizedLoad (B : BivariateEdgeEnsemble) : ℝ :=
  B.avgCheckDeg / B.avgVarDeg

lemma normalizedLoad_def (B : BivariateEdgeEnsemble) :
    B.normalizedLoad = B.avgCheckDeg / B.avgVarDeg := by rfl

/-- Strict positivity $G > 0$ of the induced normalized load. -/
theorem normalizedLoad_pos (B : BivariateEdgeEnsemble) : 0 < B.normalizedLoad :=
  div_pos B.avgCheckDeg_pos B.avgVarDeg_pos

/-- Induced variable-node degree distribution
$p_X(x) = \frac{p_{X_e}(x)/x}{\sum_{x'} p_{X_e}(x')/x'}$ (`0` outside `B.varDegs`). -/
noncomputable def varNodeDist (B : BivariateEdgeEnsemble) (x : ℕ) : ℝ :=
  if x ∈ B.varDegs then (B.varEdgeMarginal x / (x : ℝ)) / B.invAvgVarDeg else 0

lemma varNodeDist_def (B : BivariateEdgeEnsemble) :
    B.varNodeDist = fun x : ℕ ↦
      if x ∈ B.varDegs then (B.varEdgeMarginal x / (x : ℝ)) / B.invAvgVarDeg else 0 := by rfl

@[simp, grind =]
theorem varNodeDist_of_mem (B : BivariateEdgeEnsemble) {x : ℕ} (hx : x ∈ B.varDegs) :
    B.varNodeDist x = (B.varEdgeMarginal x / (x : ℝ)) / B.invAvgVarDeg := by
  simp [varNodeDist_def, hx]

/-- Evaluation of `B.varNodeDist x` outside `B.varDegs`. -/
theorem varNodeDist_eq_zero_of_not_mem (B : BivariateEdgeEnsemble) {x : ℕ} (hx : x ∉ B.varDegs) :
    B.varNodeDist x = 0 := by
  simp [varNodeDist_def, hx]

/-- Induced check-node degree distribution
$p_Y(y) = \frac{p_{Y_e}(y)/y}{\sum_{y'} p_{Y_e}(y')/y'}$ (`0` outside `B.checkDegs`). -/
noncomputable def checkNodeDist (B : BivariateEdgeEnsemble) (y : ℕ) : ℝ :=
  if y ∈ B.checkDegs then (B.checkEdgeMarginal y / (y : ℝ)) / B.invAvgCheckDeg else 0

lemma checkNodeDist_def (B : BivariateEdgeEnsemble) :
    B.checkNodeDist = fun y : ℕ ↦
      if y ∈ B.checkDegs then (B.checkEdgeMarginal y / (y : ℝ)) / B.invAvgCheckDeg else 0 := by rfl

@[simp, grind =]
theorem checkNodeDist_of_mem (B : BivariateEdgeEnsemble) {y : ℕ} (hy : y ∈ B.checkDegs) :
    B.checkNodeDist y = (B.checkEdgeMarginal y / (y : ℝ)) / B.invAvgCheckDeg := by
  simp [checkNodeDist_def, hy]

/-- Evaluation of `B.checkNodeDist y` outside `B.checkDegs`. -/
theorem checkNodeDist_eq_zero_of_not_mem (B : BivariateEdgeEnsemble) {y : ℕ}
    (hy : y ∉ B.checkDegs) : B.checkNodeDist y = 0 := by
  simp [checkNodeDist_def, hy]

/-- Nonnegativity of `varNodeDist`. -/
theorem varNodeDist_nonneg (B : BivariateEdgeEnsemble) (x : ℕ) : 0 ≤ B.varNodeDist x := by
  by_cases hx : x ∈ B.varDegs
  · rw [B.varNodeDist_of_mem hx]
    exact div_nonneg (div_nonneg (B.varEdgeMarginal_nonneg x) (Nat.cast_nonneg x))
      B.invAvgVarDeg_pos.le
  · rw [B.varNodeDist_eq_zero_of_not_mem hx]

/-- Nonnegativity of `checkNodeDist`. -/
theorem checkNodeDist_nonneg (B : BivariateEdgeEnsemble) (y : ℕ) : 0 ≤ B.checkNodeDist y := by
  by_cases hy : y ∈ B.checkDegs
  · rw [B.checkNodeDist_of_mem hy]
    exact div_nonneg (div_nonneg (B.checkEdgeMarginal_nonneg y) (Nat.cast_nonneg y))
      B.invAvgCheckDeg_pos.le
  · rw [B.checkNodeDist_eq_zero_of_not_mem hy]

/-- Normalization $\sum_x p_X(x) = 1$ of the induced variable-node degree distribution. -/
@[simp, grind =]
theorem sum_varNodeDist (B : BivariateEdgeEnsemble) :
    ∑ x ∈ B.varDegs, B.varNodeDist x = 1 := by
  rw [Finset.sum_congr rfl fun x hx ↦ B.varNodeDist_of_mem hx, ← Finset.sum_div,
    ← invAvgVarDeg_def]
  exact div_self B.invAvgVarDeg_pos.ne'

/-- Normalization $\sum_y p_Y(y) = 1$ of the induced check-node degree distribution. -/
@[simp, grind =]
theorem sum_checkNodeDist (B : BivariateEdgeEnsemble) :
    ∑ y ∈ B.checkDegs, B.checkNodeDist y = 1 := by
  rw [Finset.sum_congr rfl fun y hy ↦ B.checkNodeDist_of_mem hy, ← Finset.sum_div,
    ← invAvgCheckDeg_def]
  exact div_self B.invAvgCheckDeg_pos.ne'

/-- Recovering the variable-end edge marginal via $\frac{x\, p_X(x)}{\mathbf{E}[X]} = p_{X_e}(x)$.
-/
theorem mul_varNodeDist_div_avgVarDeg (B : BivariateEdgeEnsemble) {x : ℕ}
    (hx : x ∈ B.varDegs) :
    (x : ℝ) * B.varNodeDist x / B.avgVarDeg = B.varEdgeMarginal x := by
  have hx_pos : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (B.varDegs_pos x hx)).ne'
  rw [B.varNodeDist_of_mem hx, avgVarDeg_def]
  field_simp [hx_pos, B.invAvgVarDeg_pos.ne']

/-- Recovering the check-end edge marginal via $\frac{y\, p_Y(y)}{\mathbf{E}[Y]} = p_{Y_e}(y)$. -/
theorem mul_checkNodeDist_div_avgCheckDeg (B : BivariateEdgeEnsemble) {y : ℕ}
    (hy : y ∈ B.checkDegs) :
    (y : ℝ) * B.checkNodeDist y / B.avgCheckDeg = B.checkEdgeMarginal y := by
  have hy_pos : (y : ℝ) ≠ 0 := (Nat.cast_pos.mpr (B.checkDegs_pos y hy)).ne'
  rw [B.checkNodeDist_of_mem hy, avgCheckDeg_def]
  field_simp [hy_pos, B.invAvgCheckDeg_pos.ne']

/-- Consistency of the induced average variable degree: $\sum_x x\, p_X(x) = \mathbf{E}[X]$. -/
theorem sum_mul_varNodeDist (B : BivariateEdgeEnsemble) :
    ∑ x ∈ B.varDegs, (x : ℝ) * B.varNodeDist x = B.avgVarDeg := by
  have hterm : ∀ x ∈ B.varDegs, (x : ℝ) * B.varNodeDist x =
      B.varEdgeMarginal x / B.invAvgVarDeg := fun x hx ↦ by
    have hx_pos : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (B.varDegs_pos x hx)).ne'
    rw [B.varNodeDist_of_mem hx]
    field_simp [hx_pos, B.invAvgVarDeg_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, B.sum_varEdgeMarginal, ← avgVarDeg_def]

/-- Consistency of the induced average check degree: $\sum_y y\, p_Y(y) = \mathbf{E}[Y]$. -/
theorem sum_mul_checkNodeDist (B : BivariateEdgeEnsemble) :
    ∑ y ∈ B.checkDegs, (y : ℝ) * B.checkNodeDist y = B.avgCheckDeg := by
  have hterm : ∀ y ∈ B.checkDegs, (y : ℝ) * B.checkNodeDist y =
      B.checkEdgeMarginal y / B.invAvgCheckDeg := fun y hy ↦ by
    have hy_pos : (y : ℝ) ≠ 0 := (Nat.cast_pos.mpr (B.checkDegs_pos y hy)).ne'
    rw [B.checkNodeDist_of_mem hy]
    field_simp [hy_pos, B.invAvgCheckDeg_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, B.sum_checkEdgeMarginal, ← avgCheckDeg_def]

/-- Package a bivariate edge ensemble `B` together with compatible positive node counts `n` and `m`
satisfying $n \mathbf{E}[X] = m \mathbf{E}[Y]$ into a `BipartiteLDPCEnsemble`. -/
noncomputable def toBipartiteLDPCEnsemble (B : BivariateEdgeEnsemble) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m)
    (hbal : (n : ℝ) * B.avgVarDeg = (m : ℝ) * B.avgCheckDeg) :
    BipartiteLDPCEnsemble where
  varDegs := B.varDegs
  checkDegs := B.checkDegs
  varDegDist := B.varNodeDist
  checkDegDist := B.checkNodeDist
  numVarNodes := n
  numCheckNodes := m
  varDegs_pos := B.varDegs_pos
  checkDegs_pos := B.checkDegs_pos
  varDegDist_nonneg := B.varNodeDist_nonneg
  checkDegDist_nonneg := B.checkNodeDist_nonneg
  varDegDist_support := fun _ hx ↦ B.varNodeDist_eq_zero_of_not_mem hx
  checkDegDist_support := fun _ hy ↦ B.checkNodeDist_eq_zero_of_not_mem hy
  sum_varDegDist := B.sum_varNodeDist
  sum_checkDegDist := B.sum_checkNodeDist
  numVarNodes_pos := hn
  numCheckNodes_pos := hm
  stubBalance := by
    rw [B.sum_mul_varNodeDist, B.sum_mul_checkNodeDist]
    exact hbal

/-- Independent product ensemble $\Pr(X_e = x, Y_e = y) = p_{X_e}(x)\, p_{Y_e}(y)$ induced by a
`BipartiteLDPCEnsemble`. -/
noncomputable def independentProduct (E : BipartiteLDPCEnsemble) : BivariateEdgeEnsemble where
  varDegs := E.varDegs
  checkDegs := E.checkDegs
  jointProb := fun x y ↦ E.varEdgeDegDist x * E.checkEdgeDegDist y
  varDegs_pos := E.varDegs_pos
  checkDegs_pos := E.checkDegs_pos
  jointProb_nonneg := fun x y ↦
    mul_nonneg (E.varEdgeDegDist_nonneg x) (E.checkEdgeDegDist_nonneg y)
  jointProb_support := fun x y hxy ↦ by
    rcases hxy with hx | hy
    · rw [E.varEdgeDegDist_eq_zero_of_not_mem hx, zero_mul]
    · rw [E.checkEdgeDegDist_eq_zero_of_not_mem hy, mul_zero]
  sum_jointProb := by
    simp_rw [← Finset.mul_sum, E.sum_checkEdgeDegDist, mul_one, E.sum_varEdgeDegDist]

@[simp, grind =]
theorem independentProduct_varDegs (E : BipartiteLDPCEnsemble) :
    (independentProduct E).varDegs = E.varDegs := by rfl

@[simp, grind =]
theorem independentProduct_checkDegs (E : BipartiteLDPCEnsemble) :
    (independentProduct E).checkDegs = E.checkDegs := by rfl

@[simp, grind =]
theorem independentProduct_jointProb (E : BipartiteLDPCEnsemble) (x y : ℕ) :
    (independentProduct E).jointProb x y = E.varEdgeDegDist x * E.checkEdgeDegDist y := by rfl

private lemma sum_ofReal_jointProb (B : BivariateEdgeEnsemble) :
    ∑ p ∈ B.varDegs ×ˢ B.checkDegs, ENNReal.ofReal (B.jointProb p.1 p.2) = 1 := by
  rw [Finset.sum_product]
  have hrow : ∀ x ∈ B.varDegs,
      ∑ y ∈ B.checkDegs, ENNReal.ofReal (B.jointProb x y) =
        ENNReal.ofReal (∑ y ∈ B.checkDegs, B.jointProb x y) := fun x _ ↦
    (ENNReal.ofReal_sum_of_nonneg fun y _ ↦ B.jointProb_nonneg x y).symm
  rw [Finset.sum_congr rfl hrow, ← ENNReal.ofReal_sum_of_nonneg
    (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ B.jointProb_nonneg x y),
    B.sum_jointProb, ENNReal.ofReal_one]

/-- Discrete probability mass function `PMF (ℕ × ℕ)` of the joint edge-endpoint degree pair
$(X_e, Y_e)$ under `B`. -/
noncomputable def toPMF (B : BivariateEdgeEnsemble) : PMF (ℕ × ℕ) :=
  PMF.ofFinset (fun p : ℕ × ℕ ↦ ENNReal.ofReal (B.jointProb p.1 p.2))
    (B.varDegs ×ˢ B.checkDegs) B.sum_ofReal_jointProb
    (fun p hp ↦ by
      rw [Finset.mem_product, not_and_or] at hp
      simp [B.jointProb_support p.1 p.2 hp])

/-- Pointwise evaluation of `B.toPMF` at `(x, y)`. -/
@[simp, grind =]
theorem toPMF_apply (B : BivariateEdgeEnsemble) (p : ℕ × ℕ) :
    B.toPMF p = ENNReal.ofReal (B.jointProb p.1 p.2) := by rfl

/-- Canonical probability measure `Measure (ℕ × ℕ)` of $(X_e, Y_e)$ induced by `B.toPMF`. -/
noncomputable def edgeMeasure (B : BivariateEdgeEnsemble) : Measure (ℕ × ℕ) :=
  B.toPMF.toMeasure

/-- Definitional unfolding of `BivariateEdgeEnsemble.edgeMeasure`. -/
lemma edgeMeasure_def (B : BivariateEdgeEnsemble) :
    B.edgeMeasure = B.toPMF.toMeasure := by rfl

/-- `B.edgeMeasure` is a probability measure on `ℕ × ℕ`. -/
instance instIsProbabilityMeasureEdgeMeasure (B : BivariateEdgeEnsemble) :
    IsProbabilityMeasure B.edgeMeasure := by
  rw [edgeMeasure_def]
  infer_instance

/-- Evaluation of `B.edgeMeasure.real` on singleton `{(x, y)}`. -/
@[simp, grind =]
theorem edgeMeasure_real_singleton (B : BivariateEdgeEnsemble) (p : ℕ × ℕ) :
    B.edgeMeasure.real {p} = B.jointProb p.1 p.2 := by
  rw [Measure.real, edgeMeasure_def, PMF.toMeasure_apply_singleton _ p (MeasurableSet.singleton p),
    toPMF_apply, ENNReal.toReal_ofReal (B.jointProb_nonneg p.1 p.2)]

end BivariateEdgeEnsemble

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Concrete non-degenerate node-degree bipartite ensemble (`n = 6`, `m = 2`, $\mathbf{E}[X] = 4/3$,
$\mathbf{E}[Y] = 4$, $G = 3$). -/
noncomputable def sampleBipartiteEnsemble : BipartiteLDPCEnsemble where
  varDegs := {1, 2}
  checkDegs := {4}
  varDegDist := fun x ↦ if x = 1 then 2 / 3 else if x = 2 then 1 / 3 else 0
  checkDegDist := fun y ↦ if y = 4 then 1 else 0
  numVarNodes := 6
  numCheckNodes := 2
  varDegs_pos := fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  checkDegs_pos := fun y hy ↦ by simp only [Finset.mem_singleton] at hy; omega
  varDegDist_nonneg := fun x ↦ by split_ifs <;> norm_num
  checkDegDist_nonneg := fun y ↦ by split_ifs <;> norm_num
  varDegDist_support := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]
  checkDegDist_support := fun y hy ↦ by
    simp only [Finset.mem_singleton] at hy
    simp [hy]
  sum_varDegDist := by norm_num
  sum_checkDegDist := by norm_num
  numVarNodes_pos := by decide
  numCheckNodes_pos := by decide
  stubBalance := by norm_num

/-- Concrete non-degenerate bivariate edge-degree ensemble (`sampleBipartiteEnsemble` independent
product) verifying joint satisfiability of `BivariateEdgeEnsemble`. -/
noncomputable def sampleBivariateEnsemble : BivariateEdgeEnsemble :=
  BivariateEdgeEnsemble.independentProduct sampleBipartiteEnsemble

end Papers.arxiv_2211_07085

end
