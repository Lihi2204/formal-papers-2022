module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs

/-!
# Section VII: Binary Example Posteriors, Splitting Inversion, and Independence

This module formalizes the sound Section VII binary example results from Rony Bou Rouphael and
Maël Le Treust, "Strategic Communication via Cascade Multiple-Description Network"
(`arXiv:2210.00533v1`, `main.tex:1433-1735`):

1. Single-letter binary cost matrices $c_1, c_2, c_3$ (`main.tex:1442-1485`).
2. Exact Bayes' rule posterior formulas $q_0^1$ (eq. (32)), $q_1^1$, $q_0^2$, and $q_1^2$
   (eqs. (33)–(34)) under `binaryExampleJointPMF`.
3. Relay splitting parameters $\gamma^\star(\alpha, \beta)$ and $\delta^\star(\alpha, \beta)$
   (eqs. (35)–(36)) and exact inversion of $(q_0^2, q_1^2)$ on $0 \le q_0^2 < p_1 < q_1^2 \le 1$.
4. Subgame expected costs $c_i^x(x^1, v)$ (eqs. (37)–(39)) and Remark 3 (`main.tex:1592-1594`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Cost Matrices (`main.tex:1442-1485`) -/

/-- Encoder single-letter cost matrix $c_1(u, v)$ (`main.tex:1442-1452`):
$c_1(0, 0) = 9$, $c_1(0, 1) = 0$, $c_1(1, 0) = 4$, $c_1(1, 1) = 10$. -/
@[expose] def binaryExampleC1 (u v : Fin 2) : ℝ :=
  if u = 0 then (if v = 0 then 9 else 0) else (if v = 0 then 4 else 10)

/-- Definitional equation for `binaryExampleC1`. -/
theorem binaryExampleC1_def (u v : Fin 2) :
    binaryExampleC1 u v =
      if u = 0 then (if v = 0 then 9 else 0) else (if v = 0 then 4 else 10) :=
  rfl

/-- Pointwise evaluation of `binaryExampleC1`. -/
@[simp]
theorem binaryExampleC1_apply (u v : Fin 2) :
    binaryExampleC1 u v =
      if u = 0 then (if v = 0 then 9 else 0) else (if v = 0 then 4 else 10) :=
  rfl

/-- Relay single-letter cost matrix $c_2(u, v)$ (`main.tex:1458-1468`):
$c_2(u, 0) = 1$ and $c_2(u, 1) = 0$. -/
@[expose] def binaryExampleC2 (_u v : Fin 2) : ℝ :=
  if v = 0 then 1 else 0

/-- Definitional equation for `binaryExampleC2`. -/
theorem binaryExampleC2_def (u v : Fin 2) :
    binaryExampleC2 u v = if v = 0 then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `binaryExampleC2`. -/
@[simp]
theorem binaryExampleC2_apply (u v : Fin 2) :
    binaryExampleC2 u v = if v = 0 then 1 else 0 :=
  rfl

/-- Decoder single-letter cost matrix $c_3(u, v)$ (`main.tex:1474-1484`), equal to $c_1(u, v)$. -/
@[expose] def binaryExampleC3 (u v : Fin 2) : ℝ :=
  binaryExampleC1 u v

/-- Definitional equation for `binaryExampleC3`. -/
theorem binaryExampleC3_def (u v : Fin 2) :
    binaryExampleC3 u v = binaryExampleC1 u v :=
  rfl

/-- Pointwise evaluation of `binaryExampleC3`. -/
@[simp]
theorem binaryExampleC3_apply (u v : Fin 2) :
    binaryExampleC3 u v = binaryExampleC1 u v :=
  rfl

/-! ## Posterior Beliefs and Relay Splitting Inversion (`main.tex:1506-1580`) -/

/-- Closed-form posterior $q_1^1 = \mathcal{P}(u_1 \mid x_1^2)$ (`main.tex:1506`, eq. (32)
counterpart for $x_1^2$). -/
@[expose] noncomputable def binaryPosteriorU1One (p₀ α β γ δ : ℝ) : ℝ :=
  ((β * γ + (1 - β) * (1 - δ)) * p₀) /
    ((β * γ + (1 - β) * (1 - δ)) * p₀ + ((1 - α) * γ + α * (1 - δ)) * (1 - p₀))

/-- Definitional equation for `binaryPosteriorU1One`. -/
theorem binaryPosteriorU1One_def (p₀ α β γ δ : ℝ) :
    binaryPosteriorU1One p₀ α β γ δ =
      ((β * γ + (1 - β) * (1 - δ)) * p₀) /
        ((β * γ + (1 - β) * (1 - δ)) * p₀ + ((1 - α) * γ + α * (1 - δ)) * (1 - p₀)) :=
  rfl

/-- Closed-form posterior $q_0^2 = \mathcal{P}(x_1^1 \mid x_0^2)$ (equation (33),
`main.tex:1573`). -/
@[expose] noncomputable def binaryPosteriorX1Zero (p₁ γ δ : ℝ) : ℝ :=
  (p₁ * δ) / (p₁ * δ + (1 - p₁) * (1 - γ))

/-- Definitional equation for `binaryPosteriorX1Zero`. -/
theorem binaryPosteriorX1Zero_def (p₁ γ δ : ℝ) :
    binaryPosteriorX1Zero p₁ γ δ = (p₁ * δ) / (p₁ * δ + (1 - p₁) * (1 - γ)) :=
  rfl

/-- Closed-form posterior $q_1^2 = \mathcal{P}(x_1^1 \mid x_1^2)$ (equation (34),
`main.tex:1574`). -/
@[expose] noncomputable def binaryPosteriorX1One (p₁ γ δ : ℝ) : ℝ :=
  (p₁ * (1 - δ)) / (p₁ * (1 - δ) + (1 - p₁) * γ)

/-- Definitional equation for `binaryPosteriorX1One`. -/
theorem binaryPosteriorX1One_def (p₁ γ δ : ℝ) :
    binaryPosteriorX1One p₁ γ δ = (p₁ * (1 - δ)) / (p₁ * (1 - δ) + (1 - p₁) * γ) :=
  rfl

private lemma binaryExampleJointPMF_toReal (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1)
    (u x₁ x₂ v : Fin 2) :
    (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, x₂, v)).toReal =
      (if u = 1 then p₀ else 1 - p₀) *
      (if x₁ = 1 then (if u = 0 then α else 1 - β) else 1 - (if u = 0 then α else 1 - β)) *
      (if x₂ = 1 then (if x₁ = 0 then γ else 1 - δ) else 1 - (if x₁ = 0 then γ else 1 - δ)) *
      (if v = 1 then (if x₂ = 0 then ε else 1 - η) else 1 - (if x₂ = 0 then ε else 1 - η)) := by
  rw [binaryExampleJointPMF_def, threeStepJointPMF_apply]
  have h1 : 0 ≤ if u = 1 then p₀ else 1 - p₀ := by split_ifs <;> linarith [hp₀.1, hp₀.2]
  have h2 : 0 ≤ if x₁ = 1 then (if u = 0 then α else 1 - β)
      else 1 - (if u = 0 then α else 1 - β) := by
    split_ifs <;> linarith [hα.1, hα.2, hβ.1, hβ.2]
  have h3 : 0 ≤ if x₂ = 1 then (if x₁ = 0 then γ else 1 - δ)
      else 1 - (if x₁ = 0 then γ else 1 - δ) := by
    split_ifs <;> linarith [hγ.1, hγ.2, hδ.1, hδ.2]
  have h4 : 0 ≤ if v = 1 then (if x₂ = 0 then ε else 1 - η)
      else 1 - (if x₂ = 0 then ε else 1 - η) := by
    split_ifs <;> linarith [hε.1, hε.2, hη.1, hη.2]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  fin_cases u <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases v <;>
    simp [finTwoPMF_apply, ENNReal.toReal_ofReal, hp₀.1, hp₀.2, hα.1, hα.2, hβ.1, hβ.2,
      hγ.1, hγ.2, hδ.1, hδ.2, hε.1, hε.2, hη.1, hη.2, sub_nonneg]

private lemma prob_x2_eq_zero (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 0, v)).toReal) =
      (β * (1 - γ) + (1 - β) * δ) * p₀ + ((1 - α) * (1 - γ) + α * δ) * (1 - p₀) := by
  simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma prob_u1_x2_eq_zero (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (1, x₁, 0, v)).toReal) =
      (β * (1 - γ) + (1 - β) * δ) * p₀ := by
  simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma prob_x2_eq_one (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 1, v)).toReal) =
      (β * γ + (1 - β) * (1 - δ)) * p₀ + ((1 - α) * γ + α * (1 - δ)) * (1 - p₀) := by
  simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

private lemma prob_u1_x2_eq_one (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (1, x₁, 1, v)).toReal) =
      (β * γ + (1 - β) * (1 - δ)) * p₀ := by
  simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

/-- Bayes' rule identity for $q_0^1 = \mathcal{P}(u_1 \mid x_0^2)$ (equation (32),
`main.tex:1558`). -/
theorem binaryPosteriorU1Zero_eq_cond (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (1, x₁, 0, v)).toReal) /
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 0, v)).toReal) =
      binaryPosteriorU1Zero p₀ α β γ δ := by
  rw [prob_u1_x2_eq_zero, prob_x2_eq_zero, binaryPosteriorU1Zero_def]

/-- Bayes' rule identity for $q_1^1 = \mathcal{P}(u_1 \mid x_1^2)$ (`main.tex:1506`). -/
theorem binaryPosteriorU1One_eq_cond (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (1, x₁, 1, v)).toReal) /
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 1, v)).toReal) =
      binaryPosteriorU1One p₀ α β γ δ := by
  rw [prob_u1_x2_eq_one, prob_x2_eq_one, binaryPosteriorU1One_def]

/-- Marginal identity $p_1(\alpha, \beta) = \mathcal{P}_{X^1}(x_1^1)$ (`main.tex:1571`). -/
theorem binaryRelayPrior_eq_marginal (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ u : Fin 2, ∑ x₂ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, 1, x₂, v)).toReal) =
      binaryRelayPrior p₀ α β := by
  simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue, binaryRelayPrior_def]
  norm_num
  ring

/-- Bayes' rule identity for $q_0^2 = \mathcal{P}(x_1^1 \mid x_0^2)$ (equation (33),
`main.tex:1573`). -/
theorem binaryPosteriorX1Zero_eq_cond (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ u : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, 1, 0, v)).toReal) /
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 0, v)).toReal) =
      binaryPosteriorX1Zero (binaryRelayPrior p₀ α β) γ δ := by
  have hnum :
      (∑ u : Fin 2, ∑ v : Fin 2,
        (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, 1, 0, v)).toReal) =
        binaryRelayPrior p₀ α β * δ := by
    simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue, binaryRelayPrior_def]
    norm_num
    ring
  rw [hnum, prob_x2_eq_zero, binaryPosteriorX1Zero_def, binaryRelayPrior_def]
  ring_nf

/-- Bayes' rule identity for $q_1^2 = \mathcal{P}(x_1^1 \mid x_1^2)$ (equation (34),
`main.tex:1574`). -/
theorem binaryPosteriorX1One_eq_cond (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    (∑ u : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, 1, 1, v)).toReal) /
    (∑ u : Fin 2, ∑ x₁ : Fin 2, ∑ v : Fin 2,
      (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, 1, v)).toReal) =
      binaryPosteriorX1One (binaryRelayPrior p₀ α β) γ δ := by
  have hnum :
      (∑ u : Fin 2, ∑ v : Fin 2,
        (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, 1, 1, v)).toReal) =
        binaryRelayPrior p₀ α β * (1 - δ) := by
    simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue, binaryRelayPrior_def]
    norm_num
    ring
  rw [hnum, prob_x2_eq_one, binaryPosteriorX1One_def, binaryRelayPrior_def]
  ring_nf

/-- Optimal relay splitting parameter $\gamma^\star(\alpha, \beta)$ (equation (35),
`main.tex:1578`). -/
@[expose] noncomputable def relayOptimalGamma (p₁ q₀ q₁ : ℝ) : ℝ :=
  ((1 - q₁) * (p₁ - q₀)) / ((1 - p₁) * (q₁ - q₀))

/-- Definitional equation for `relayOptimalGamma`. -/
theorem relayOptimalGamma_def (p₁ q₀ q₁ : ℝ) :
    relayOptimalGamma p₁ q₀ q₁ = ((1 - q₁) * (p₁ - q₀)) / ((1 - p₁) * (q₁ - q₀)) :=
  rfl

/-- Optimal relay splitting parameter $\delta^\star(\alpha, \beta)$ (equation (36),
`main.tex:1579`). -/
@[expose] noncomputable def relayOptimalDelta (p₁ q₀ q₁ : ℝ) : ℝ :=
  (q₀ * (q₁ - p₁)) / (p₁ * (q₁ - q₀))

/-- Definitional equation for `relayOptimalDelta`. -/
theorem relayOptimalDelta_def (p₁ q₀ q₁ : ℝ) :
    relayOptimalDelta p₁ q₀ q₁ = (q₀ * (q₁ - p₁)) / (p₁ * (q₁ - q₀)) :=
  rfl

/-- On $0 \le q_0^2 < p_1 < q_1^2 \le 1$, $(\gamma^\star, \delta^\star) \in [0, 1]^2$ and
inverts the posterior formulas `(binaryPosteriorX1Zero, binaryPosteriorX1One)` to `(q₀, q₁)`
(equations (33)–(36), `main.tex:1573-1579`). -/
theorem relayOptimalSplitting_inverts {p₁ q₀ q₁ : ℝ}
    (hq₀ : 0 ≤ q₀) (h0p : q₀ < p₁) (hp1 : p₁ < q₁) (hq₁ : q₁ ≤ 1) :
    0 ≤ relayOptimalGamma p₁ q₀ q₁ ∧ relayOptimalGamma p₁ q₀ q₁ ≤ 1 ∧
    0 ≤ relayOptimalDelta p₁ q₀ q₁ ∧ relayOptimalDelta p₁ q₀ q₁ ≤ 1 ∧
    binaryPosteriorX1Zero p₁ (relayOptimalGamma p₁ q₀ q₁) (relayOptimalDelta p₁ q₀ q₁) = q₀ ∧
    binaryPosteriorX1One p₁ (relayOptimalGamma p₁ q₀ q₁) (relayOptimalDelta p₁ q₀ q₁) = q₁ := by
  have hp1_pos : 0 < p₁ := lt_of_le_of_lt hq₀ h0p
  have hone_p1 : 0 < 1 - p₁ := sub_pos.mpr (lt_of_lt_of_le hp1 hq₁)
  have hqdiff : 0 < q₁ - q₀ := sub_pos.mpr (lt_trans h0p hp1)
  have hγ_nonneg : 0 ≤ relayOptimalGamma p₁ q₀ q₁ := by
    rw [relayOptimalGamma_def]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr h0p.le))
      (mul_nonneg hone_p1.le hqdiff.le)
  have hγ_le_one : relayOptimalGamma p₁ q₀ q₁ ≤ 1 := by
    rw [relayOptimalGamma_def, div_le_one (mul_pos hone_p1 hqdiff)]
    nlinarith
  have hδ_nonneg : 0 ≤ relayOptimalDelta p₁ q₀ q₁ := by
    rw [relayOptimalDelta_def]
    exact div_nonneg (mul_nonneg hq₀ (sub_nonneg.mpr hp1.le)) (mul_nonneg hp1_pos.le hqdiff.le)
  have hδ_le_one : relayOptimalDelta p₁ q₀ q₁ ≤ 1 := by
    rw [relayOptimalDelta_def, div_le_one (mul_pos hp1_pos hqdiff)]
    nlinarith
  have hpq0 : p₁ - q₀ ≠ 0 := (sub_pos.mpr h0p).ne'
  have hqp1 : q₁ - p₁ ≠ 0 := (sub_pos.mpr hp1).ne'
  have hpost0 :
      binaryPosteriorX1Zero p₁ (relayOptimalGamma p₁ q₀ q₁) (relayOptimalDelta p₁ q₀ q₁) = q₀ := by
    rw [binaryPosteriorX1Zero_def, relayOptimalGamma_def, relayOptimalDelta_def]
    have hden :
        p₁ * ((q₀ * (q₁ - p₁)) / (p₁ * (q₁ - q₀))) +
          (1 - p₁) * (1 - ((1 - q₁) * (p₁ - q₀)) / ((1 - p₁) * (q₁ - q₀))) =
        (q₁ - p₁) / (q₁ - q₀) := by
      field_simp [hp1_pos.ne', hone_p1.ne', hqdiff.ne']
      ring
    rw [hden]
    field_simp [hp1_pos.ne', hqdiff.ne', hqp1]
  have hpost1 :
      binaryPosteriorX1One p₁ (relayOptimalGamma p₁ q₀ q₁) (relayOptimalDelta p₁ q₀ q₁) = q₁ := by
    rw [binaryPosteriorX1One_def, relayOptimalGamma_def, relayOptimalDelta_def]
    have hden :
        p₁ * (1 - ((q₀ * (q₁ - p₁)) / (p₁ * (q₁ - q₀)))) +
          (1 - p₁) * (((1 - q₁) * (p₁ - q₀)) / ((1 - p₁) * (q₁ - q₀))) =
        (p₁ - q₀) / (q₁ - q₀) := by
      field_simp [hp1_pos.ne', hone_p1.ne', hqdiff.ne']
      ring
    rw [hden]
    field_simp [hp1_pos.ne', hqdiff.ne', hpq0]
    ring
  exact ⟨hγ_nonneg, hγ_le_one, hδ_nonneg, hδ_le_one, hpost0, hpost1⟩

/-! ## Subgame Expected Costs and Remark 3 (`main.tex:1592-1610`) -/

/-- Conditional posterior $\mathcal{P}(u_0 \mid x_0^1)$ (equation (40), `main.tex:1605`). -/
@[expose] noncomputable def binaryCondU0GivenX1Zero (p₀ α β : ℝ) : ℝ :=
  ((1 - α) * (1 - p₀)) / (β * p₀ + (1 - α) * (1 - p₀))

/-- Definitional equation for `binaryCondU0GivenX1Zero`. -/
theorem binaryCondU0GivenX1Zero_def (p₀ α β : ℝ) :
    binaryCondU0GivenX1Zero p₀ α β =
      ((1 - α) * (1 - p₀)) / (β * p₀ + (1 - α) * (1 - p₀)) :=
  rfl

/-- Conditional posterior $\mathcal{P}(u_1 \mid x_1^1)$ (equation (41), `main.tex:1607`). -/
@[expose] noncomputable def binaryCondU1GivenX1One (p₀ α β : ℝ) : ℝ :=
  ((1 - β) * p₀) / ((1 - β) * p₀ + α * (1 - p₀))

/-- Definitional equation for `binaryCondU1GivenX1One`. -/
theorem binaryCondU1GivenX1One_def (p₀ α β : ℝ) :
    binaryCondU1GivenX1One p₀ α β =
      ((1 - β) * p₀) / ((1 - β) * p₀ + α * (1 - p₀)) :=
  rfl

/-- Subgame expected cost $c_i^x(x^1, v) = \sum_u \mathcal{P}_{U \mid X^1}(u \mid x^1) c_i(u, v)$
for $i \in \{1, 2, 3\}$ (equations (37)–(39), `main.tex:1599-1601`). -/
@[expose] noncomputable def binarySubgameCost (c : Fin 2 → Fin 2 → ℝ) (p₀ α β : ℝ)
    (x₁ v : Fin 2) : ℝ :=
  if x₁ = 0 then
    binaryCondU0GivenX1Zero p₀ α β * c 0 v + (1 - binaryCondU0GivenX1Zero p₀ α β) * c 1 v
  else
    (1 - binaryCondU1GivenX1One p₀ α β) * c 0 v + binaryCondU1GivenX1One p₀ α β * c 1 v

/-- Definitional equation for `binarySubgameCost`. -/
theorem binarySubgameCost_def (c : Fin 2 → Fin 2 → ℝ) (p₀ α β : ℝ) (x₁ v : Fin 2) :
    binarySubgameCost c p₀ α β x₁ v =
      if x₁ = 0 then
        binaryCondU0GivenX1Zero p₀ α β * c 0 v + (1 - binaryCondU0GivenX1Zero p₀ α β) * c 1 v
      else
        (1 - binaryCondU1GivenX1One p₀ α β) * c 0 v + binaryCondU1GivenX1One p₀ α β * c 1 v :=
  rfl

/-- Remark 3 (`main.tex:1592-1594`): when $\alpha + \beta = 1$, $(U, X^1)$ factors into the
product of its marginals under `binaryExampleJointPMF` (so $U$ and $X^1$ are independent), and at
$p_0 = 0.4$ the decoder's expected cost is $7$ for $v_0$ and $4$ for $v_1$, making $v_1$ optimal
with encoder cost $4$ and relay cost $0$ (correcting the arithmetic slip at `main.tex:1594`, which
erroneously states relay cost $1$, the value for $v_0$). -/
theorem remark3_uninformative_encoder (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) (hsum : α + β = 1) :
    (∀ u x₁ : Fin 2,
      (∑ x₂ : Fin 2, ∑ v : Fin 2,
        (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁, x₂, v)).toReal) =
      (∑ x₁' : Fin 2, ∑ x₂ : Fin 2, ∑ v : Fin 2,
        (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u, x₁', x₂, v)).toReal) *
      (∑ u' : Fin 2, ∑ x₂ : Fin 2, ∑ v : Fin 2,
        (binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη (u', x₁, x₂, v)).toReal)) ∧
    ((1 - (0.4 : ℝ)) * binaryExampleC3 0 0 + 0.4 * binaryExampleC3 1 0 = 7) ∧
    ((1 - (0.4 : ℝ)) * binaryExampleC3 0 1 + 0.4 * binaryExampleC3 1 1 = 4) ∧
    ((1 - (0.4 : ℝ)) * binaryExampleC1 0 1 + 0.4 * binaryExampleC1 1 1 = 4) ∧
    ((1 - (0.4 : ℝ)) * binaryExampleC2 0 1 + 0.4 * binaryExampleC2 1 1 = 0) := by
  have hβ' : β = 1 - α := by linarith
  refine ⟨fun u x₁ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · subst hβ'
    simp only [binaryExampleJointPMF_toReal, Fin.sum_univ_two, Fin.isValue]
    fin_cases u <;> fin_cases x₁ <;> norm_num <;> ring
  · norm_num [binaryExampleC3, binaryExampleC1]
  · norm_num [binaryExampleC3, binaryExampleC1]
  · norm_num [binaryExampleC1]
  · norm_num [binaryExampleC2]

end Papers.arxiv_2210_00533

end
