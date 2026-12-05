module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.InteractionMatrices

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Second-Order Q Interaction Matrix and TV Performance Difference

This module defines the second-order $Q$-function interaction matrix $H^Q$ (`def:q_interaction`),
proves its $(\max(4, 2^{\mu+1})\nu', \mu)$-decay property (`lem:q_second_interaction_matrix`,
improving to $2^{\mu+1}\nu'$ when $\mu \ge 1$), and proves the total-variation performance
difference bound between two $\sigma$-regular policies (`lem:performance_diff_tv`).

## Main declarations

* `Papers.arxiv_2211_17116.qSecondInterMat`,
  `Papers.arxiv_2211_17116.abs_secondDiff_le_qSecondInterMat`,
  `Papers.arxiv_2211_17116.isDecayMatrix_qSecondInterMat`,
  `Papers.arxiv_2211_17116.isDecayMatrix_qSecondInterMat_of_one_le`:
  second-order interaction matrix $H^Q$ and its decay bounds.
* `Papers.arxiv_2211_17116.NetworkMDP.localValueFn_eq_expect_localQFn`,
  `Papers.arxiv_2211_17116.NetworkMDP.norm_valueFn_sub_le_of_tv`: value-function TV
  performance-difference inequality (`lem:performance_diff_tv`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 6.2: `NetworkMDP.norm_valueFn_sub_le_of_tv`.
* Appendix C.2:
  `qSecondInterMat`, `isDecayMatrix_qSecondInterMat`.

## Formalization Notes

*  uses $(a + b)^\mu \le 2^{\mu-1}(a^\mu + b^\mu)$ even
  when $0 < \mu < 1$; subadditivity $(a + b)^\mu \le a^\mu + b^\mu$ for $0 < \mu \le 1$ yields
  decay constant $\max(4, 2^{\mu+1})\nu'$ uniformly for all $\mu > 0$ (and $2^{\mu+1}\nu'$ when
  $\mu \ge 1$).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

section SecondOrderQInteraction

/-- Second-order interaction matrix $H^Q \in \mathbb{R}^{V \times V}$ (`def:q_interaction`).
For $i \ne j$ this measures the mixed second difference as $(z_i, z_j)$ vary with $z_{-(i,j)}$
fixed; for $i = j$ both difference pairs vary within coordinate $i$ with all other coordinates
fixed, matching the bound required in `lem:q-policy`. -/
noncomputable def qSecondInterMat {V : Type*} {S A : V → Type*}
    (Q : JointState S → JointAction A → ℝ) : Matrix V V ℝ := fun i j ↦
  sSup {r : ℝ | ∃ (s₁ s₂ s₃ s₄ : JointState S) (a₁ a₂ a₃ a₄ : JointAction A),
    (∀ k, k ≠ i → s₁ k = s₂ k ∧ a₁ k = a₂ k ∧ s₃ k = s₄ k ∧ a₃ k = a₄ k) ∧
    (∀ k, k ≠ j → s₁ k = s₃ k ∧ a₁ k = a₃ k ∧ s₂ k = s₄ k ∧ a₂ k = a₄ k) ∧
    r = |(Q s₁ a₁ - Q s₂ a₂) - (Q s₃ a₃ - Q s₄ a₄)|}

lemma qSecondInterMat_def {V : Type*} {S A : V → Type*}
    (Q : JointState S → JointAction A → ℝ) (i j : V) :
    qSecondInterMat Q i j =
      sSup {r : ℝ | ∃ (s₁ s₂ s₃ s₄ : JointState S) (a₁ a₂ a₃ a₄ : JointAction A),
        (∀ k, k ≠ i → s₁ k = s₂ k ∧ a₁ k = a₂ k ∧ s₃ k = s₄ k ∧ a₃ k = a₄ k) ∧
        (∀ k, k ≠ j → s₁ k = s₃ k ∧ a₁ k = a₃ k ∧ s₂ k = s₄ k ∧ a₂ k = a₄ k) ∧
        r = |(Q s₁ a₁ - Q s₂ a₂) - (Q s₃ a₃ - Q s₄ a₄)|} :=
  rfl

lemma qSecondInterMat_nonneg {V : Type*} {S A : V → Type*}
    (Q : JointState S → JointAction A → ℝ) (i j : V) :
    0 ≤ qSecondInterMat Q i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

lemma abs_secondDiff_le_qSecondInterMat {V : Type*} [Finite V] {S A : V → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : JointState S → JointAction A → ℝ) (i j : V)
    {s₁ s₂ s₃ s₄ : JointState S} {a₁ a₂ a₃ a₄ : JointAction A}
    (hi : ∀ k, k ≠ i → s₁ k = s₂ k ∧ a₁ k = a₂ k ∧ s₃ k = s₄ k ∧ a₃ k = a₄ k)
    (hj : ∀ k, k ≠ j → s₁ k = s₃ k ∧ a₁ k = a₃ k ∧ s₂ k = s₄ k ∧ a₂ k = a₄ k) :
    |(Q s₁ a₁ - Q s₂ a₂) - (Q s₃ a₃ - Q s₄ a₄)| ≤ qSecondInterMat Q i j := by
  have hfin : {r : ℝ | ∃ (s₁ s₂ s₃ s₄ : JointState S) (a₁ a₂ a₃ a₄ : JointAction A),
      (∀ k, k ≠ i → s₁ k = s₂ k ∧ a₁ k = a₂ k ∧ s₃ k = s₄ k ∧ a₃ k = a₄ k) ∧
      (∀ k, k ≠ j → s₁ k = s₃ k ∧ a₁ k = a₃ k ∧ s₂ k = s₄ k ∧ a₂ k = a₄ k) ∧
      r = |(Q s₁ a₁ - Q s₂ a₂) - (Q s₃ a₃ - Q s₄ a₄)|}.Finite := by
    refine Set.Finite.subset (Set.finite_range fun x :
        ((JointState S × JointState S) × (JointState S × JointState S)) ×
        ((JointAction A × JointAction A) × (JointAction A × JointAction A)) ↦
        |(Q x.1.1.1 x.2.1.1 - Q x.1.1.2 x.2.1.2) -
          (Q x.1.2.1 x.2.2.1 - Q x.1.2.2 x.2.2.2)|) ?_
    rintro _ ⟨s₁, s₂, s₃, s₄, a₁, a₂, a₃, a₄, _, _, rfl⟩
    exact ⟨(((s₁, s₂), (s₃, s₄)), ((a₁, a₂), (a₃, a₄))), rfl⟩
  exact le_csSup hfin.bddAbove ⟨s₁, s₂, s₃, s₄, a₁, a₂, a₃, a₄, hi, hj, rfl⟩

lemma qSecondInterMat_le_sum_min {V : Type*} [Fintype V] [Nonempty V] {S A : V → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : V → JointState S → JointAction A → ℝ) (i j : V) :
    qSecondInterMat (fun s a ↦ (∑ ℓ : V, Q ℓ s a) / (Fintype.card V : ℝ)) i j ≤
      (2 / (Fintype.card V : ℝ)) * ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs : 0 ≤ (2 / (Fintype.card V : ℝ)) *
      ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦
      le_min (qInterMat_nonneg Q ℓ i) (qInterMat_nonneg Q ℓ j))
  refine Real.sSup_le ?_ hrhs
  rintro _ ⟨s₁, s₂, s₃, s₄, a₁, a₂, a₃, a₄, hi, hj, rfl⟩
  have hterm : ∀ ℓ : V,
      |(Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄)| ≤
        2 * min (qInterMat Q ℓ i) (qInterMat Q ℓ j) := fun ℓ ↦ by
    have hi' : |(Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄)| ≤ 2 * qInterMat Q ℓ i := by
      have ha : |Q ℓ s₁ a₁ - Q ℓ s₂ a₂| ≤ qInterMat Q ℓ i :=
        abs_sub_le_qInterMat Q ℓ i fun k hk ↦ ⟨(hi k hk).1, (hi k hk).2.1⟩
      have hb : |Q ℓ s₃ a₃ - Q ℓ s₄ a₄| ≤ qInterMat Q ℓ i :=
        abs_sub_le_qInterMat Q ℓ i fun k hk ↦ ⟨(hi k hk).2.2.1, (hi k hk).2.2.2⟩
      exact (abs_sub _ _).trans (by linarith)
    have hj' : |(Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄)| ≤ 2 * qInterMat Q ℓ j := by
      have heq : (Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄) =
          (Q ℓ s₁ a₁ - Q ℓ s₃ a₃) - (Q ℓ s₂ a₂ - Q ℓ s₄ a₄) := by ring
      rw [heq]
      have ha : |Q ℓ s₁ a₁ - Q ℓ s₃ a₃| ≤ qInterMat Q ℓ j :=
        abs_sub_le_qInterMat Q ℓ j fun k hk ↦ ⟨(hj k hk).1, (hj k hk).2.1⟩
      have hb : |Q ℓ s₂ a₂ - Q ℓ s₄ a₄| ≤ qInterMat Q ℓ j :=
        abs_sub_le_qInterMat Q ℓ j fun k hk ↦ ⟨(hj k hk).2.2.1, (hj k hk).2.2.2⟩
      exact (abs_sub _ _).trans (by linarith)
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min hi' hj'
  have hrew : ((∑ ℓ : V, Q ℓ s₁ a₁) / (Fintype.card V : ℝ) -
        (∑ ℓ : V, Q ℓ s₂ a₂) / (Fintype.card V : ℝ)) -
      ((∑ ℓ : V, Q ℓ s₃ a₃) / (Fintype.card V : ℝ) -
        (∑ ℓ : V, Q ℓ s₄ a₄) / (Fintype.card V : ℝ)) =
      (∑ ℓ : V, ((Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄))) /
        (Fintype.card V : ℝ) := by
    simp only [← sub_div, ← Finset.sum_sub_distrib]
  rw [hrew, abs_div, abs_of_pos hnpos, div_eq_inv_mul]
  calc (Fintype.card V : ℝ)⁻¹ *
          |∑ ℓ : V, ((Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄))|
      ≤ (Fintype.card V : ℝ)⁻¹ *
          ∑ ℓ : V, |(Q ℓ s₁ a₁ - Q ℓ s₂ a₂) - (Q ℓ s₃ a₃ - Q ℓ s₄ a₄)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnpos.le)
    _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ ℓ : V, 2 * min (qInterMat Q ℓ i) (qInterMat Q ℓ j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ) (inv_nonneg.mpr hnpos.le)
    _ = (2 / (Fintype.card V : ℝ)) * ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) := by
        rw [← Finset.mul_sum]; ring

/-- Decay property of the second-order interaction matrix `qSecondInterMat`
(`lem:q_second_interaction_matrix`). For `1 ≤ μ` the decay constant is `2 ^ (μ + 1) * ν'`;
for `0 < μ ≤ 1`, subadditivity `(a + b) ^ μ ≤ a ^ μ + b ^ μ` yields `4 * ν'`. -/
theorem isDecayMatrix_qSecondInterMat {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Finite (A i)] {ν' μ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) :
    IsDecayMatrix G (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') μ
      (qSecondInterMat (fun s a ↦ (∑ ℓ : V, Q ℓ s a) / (Fintype.card V : ℝ))) := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_nonneg : 0 ≤ ν' := hQ.1
  have hμ : 0 < μ := hQ.2.1
  let Qglob : JointState S → JointAction A → ℝ :=
    fun s a ↦ (∑ ℓ : V, Q ℓ s a) / (Fintype.card V : ℝ)
  have hpow_split : ∀ i ℓ j : V, G.Reachable i j → G.Reachable i ℓ → G.Reachable ℓ j →
      ((G.dist i j : ℝ) + 1) ^ μ ≤
        max 2 ((2 : ℝ) ^ μ) * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by
    intro i ℓ j _ hril hrlj
    have htri : (G.dist i j : ℝ) + 1 ≤ ((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1) := by
      have hd : G.dist i j ≤ G.dist i ℓ + G.dist ℓ j := hril.dist_triangle_left j
      have hd' : (G.dist i j : ℝ) ≤ (G.dist i ℓ : ℝ) + (G.dist ℓ j : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : ((G.dist i j : ℝ) + 1) ^ μ ≤
        (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) ^ μ :=
      Real.rpow_le_rpow (by positivity) htri hμ.le
    rcases le_or_gt μ 1 with hμ1 | hμ1
    · have hsub := Real.rpow_add_le_add_rpow
        (by positivity : (0 : ℝ) ≤ (G.dist i ℓ : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ (G.dist ℓ j : ℝ) + 1) hμ.le hμ1
      have h2m : (2 : ℝ) ≤ max 2 ((2 : ℝ) ^ μ) := le_max_left _ _
      have hnn : 0 ≤ ((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ := by positivity
      calc ((G.dist i j : ℝ) + 1) ^ μ
          ≤ ((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ := h1.trans hsub
        _ = 2 * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by ring
        _ ≤ max 2 ((2 : ℝ) ^ μ) * (((G.dist i ℓ : ℝ) + 1) ^ μ +
              ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by gcongr
    · have hconv := (convexOn_rpow hμ1.le).2
        (by positivity : (0 : ℝ) ≤ (G.dist i ℓ : ℝ) + 1)
        (by positivity : (0 : ℝ) ≤ (G.dist ℓ j : ℝ) + 1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hhalf : (1 / 2 : ℝ) * ((G.dist i ℓ : ℝ) + 1) + (1 / 2 : ℝ) * ((G.dist ℓ j : ℝ) + 1) =
          (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) / 2 := by ring
      rw [hhalf, div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity)] at hconv
      have hpow2 : (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) ^ μ ≤
          (2 : ℝ) ^ μ * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ μ := by positivity
        rw [Real.inv_rpow (by positivity)] at hconv
        calc (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) ^ μ
            = (2 : ℝ) ^ μ * ((2 : ℝ) ^ μ)⁻¹ *
                (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) ^ μ := by
              rw [mul_inv_cancel₀ hpos2.ne', one_mul]
          _ ≤ (2 : ℝ) ^ μ * (1 / 2 * ((G.dist i ℓ : ℝ) + 1) ^ μ +
                1 / 2 * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hconv hpos2.le
          _ = (2 : ℝ) ^ μ * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by
              ring
      have h2m : (2 : ℝ) ^ μ ≤ max 2 ((2 : ℝ) ^ μ) := le_max_right _ _
      have hnn : 0 ≤ ((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ := by positivity
      calc ((G.dist i j : ℝ) + 1) ^ μ
          ≤ (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) ^ μ := h1
        _ ≤ (2 : ℝ) ^ μ * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := hpow2
        _ ≤ max 2 ((2 : ℝ) ^ μ) *
              (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by gcongr
  have hmax_eq : 2 * (max 2 ((2 : ℝ) ^ μ) / 2) = max 4 ((2 : ℝ) ^ (μ + 1)) / 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    rcases le_or_gt 2 ((2 : ℝ) ^ μ) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h2.le, max_eq_left (by linarith)]
      ring
  have hterm_bound : ∀ i ℓ j : V,
      min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist i j : ℝ) + 1) ^ μ ≤
        (max 2 ((2 : ℝ) ^ μ) / 2) *
          (qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ +
            qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
    intro i ℓ j
    by_cases hril : G.Reachable i ℓ
    · by_cases hrlj : G.Reachable ℓ j
      · have hrij : G.Reachable i j := hril.trans hrlj
        have hp := hpow_split i ℓ j hrij hril hrlj
        have hcomm : G.dist i ℓ = G.dist ℓ i := G.dist_comm
        rw [hcomm] at hp
        have hmin_nn : 0 ≤ min (qInterMat Q ℓ i) (qInterMat Q ℓ j) :=
          le_min (qInterMat_nonneg Q ℓ i) (qInterMat_nonneg Q ℓ j)
        calc min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist i j : ℝ) + 1) ^ μ
            ≤ min (qInterMat Q ℓ i) (qInterMat Q ℓ j) *
                (max 2 ((2 : ℝ) ^ μ) *
                  (((G.dist ℓ i : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2) :=
              mul_le_mul_of_nonneg_left hp hmin_nn
          _ = (max 2 ((2 : ℝ) ^ μ) / 2) *
                (min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist ℓ i : ℝ) + 1) ^ μ +
                  min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
              ring
          _ ≤ (max 2 ((2 : ℝ) ^ μ) / 2) *
                (qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ +
                  qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
              refine mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _))
                (mul_le_mul_of_nonneg_right (min_le_right _ _)
                  (Real.rpow_nonneg (by positivity) _))) (by positivity)
      · have hzero : qInterMat Q ℓ j = 0 := hQ.2.2.2.1 ℓ j hrlj
        have hmin0 : min (qInterMat Q ℓ i) (qInterMat Q ℓ j) = 0 := by
          rw [hzero]; exact min_eq_right (qInterMat_nonneg Q ℓ i)
        rw [hmin0, zero_mul]
        exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (qInterMat_nonneg Q ℓ i) (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (qInterMat_nonneg Q ℓ j) (Real.rpow_nonneg (by positivity) _)))
    · have hnrli : ¬ G.Reachable ℓ i := fun h ↦ hril h.symm
      have hzero : qInterMat Q ℓ i = 0 := hQ.2.2.2.1 ℓ i hnrli
      have hmin0 : min (qInterMat Q ℓ i) (qInterMat Q ℓ j) = 0 := by
        rw [hzero]; exact min_eq_left (qInterMat_nonneg Q ℓ j)
      rw [hmin0, zero_mul]
      exact mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (qInterMat_nonneg Q ℓ i) (Real.rpow_nonneg (by positivity) _))
        (mul_nonneg (qInterMat_nonneg Q ℓ j) (Real.rpow_nonneg (by positivity) _)))
  refine ⟨by positivity, hμ, qSecondInterMat_nonneg Qglob, fun i j hnr ↦ ?_, fun i ↦ ?_,
      fun j ↦ ?_⟩
  · have hzero : ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      by_cases hrlj : G.Reachable ℓ j
      · have hnrli : ¬ G.Reachable ℓ i := fun hli ↦ hnr (hli.symm.trans hrlj)
        rw [hQ.2.2.2.1 ℓ i hnrli]
        exact min_eq_left (qInterMat_nonneg Q ℓ j)
      · rw [hQ.2.2.2.1 ℓ j hrlj]
        exact min_eq_right (qInterMat_nonneg Q ℓ i)
    have hle := qSecondInterMat_le_sum_min Q i j
    change qSecondInterMat Qglob i j ≤ _ at hle
    rw [hzero, mul_zero] at hle
    exact le_antisymm hle (qSecondInterMat_nonneg Qglob i j)
  · calc ∑ j : V, qSecondInterMat Qglob i j * ((G.dist i j : ℝ) + 1) ^ μ
        ≤ ∑ j : V, ((2 / (Fintype.card V : ℝ)) *
              ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j)) *
            ((G.dist i j : ℝ) + 1) ^ μ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (qSecondInterMat_le_sum_min Q i j) (Real.rpow_nonneg (by positivity) _)
      _ = (2 / (Fintype.card V : ℝ)) * ∑ j : V, ∑ ℓ : V,
            min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist i j : ℝ) + 1) ^ μ := by
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      _ ≤ (2 / (Fintype.card V : ℝ)) * ∑ j : V, ∑ ℓ : V, (max 2 ((2 : ℝ) ^ μ) / 2) *
            (qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ +
              qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦
            hterm_bound i ℓ j) (by positivity)
      _ = (2 * (max 2 ((2 : ℝ) ^ μ) / 2)) / (Fintype.card V : ℝ) *
            ((∑ j : V, ∑ ℓ : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ) +
              (∑ ℓ : V, ∑ j : V, qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun j ℓ ↦ qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ)]
          ring
      _ ≤ (2 * (max 2 ((2 : ℝ) ^ μ) / 2)) / (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) * ν' + (Fintype.card V : ℝ) * ν') := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · calc ∑ j : V, ∑ ℓ : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ
                ≤ ∑ _j : V, ν' := Finset.sum_le_sum fun j _ ↦ hQ.2.2.2.2.2 i
              _ = (Fintype.card V : ℝ) * ν' := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · calc ∑ ℓ : V, ∑ j : V, qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ
                ≤ ∑ _ℓ : V, ν' := Finset.sum_le_sum fun ℓ _ ↦ hQ.2.2.2.2.1 ℓ
              _ = (Fintype.card V : ℝ) * ν' := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := by
          rw [hmax_eq]
          field_simp [hnpos.ne']
          ring
  · calc ∑ i : V, qSecondInterMat Qglob i j * ((G.dist i j : ℝ) + 1) ^ μ
        ≤ ∑ i : V, ((2 / (Fintype.card V : ℝ)) *
              ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j)) *
            ((G.dist i j : ℝ) + 1) ^ μ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (qSecondInterMat_le_sum_min Q i j) (Real.rpow_nonneg (by positivity) _)
      _ = (2 / (Fintype.card V : ℝ)) * ∑ i : V, ∑ ℓ : V,
            min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist i j : ℝ) + 1) ^ μ := by
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      _ ≤ (2 / (Fintype.card V : ℝ)) * ∑ i : V, ∑ ℓ : V, (max 2 ((2 : ℝ) ^ μ) / 2) *
            (qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ +
              qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ℓ _ ↦
            hterm_bound i ℓ j) (by positivity)
      _ = (2 * (max 2 ((2 : ℝ) ^ μ) / 2)) / (Fintype.card V : ℝ) *
            ((∑ ℓ : V, ∑ i : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ) +
              (∑ i : V, ∑ ℓ : V, qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i ℓ ↦ qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ)]
          ring
      _ ≤ (2 * (max 2 ((2 : ℝ) ^ μ) / 2)) / (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) * ν' + (Fintype.card V : ℝ) * ν') := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · calc ∑ ℓ : V, ∑ i : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ
                ≤ ∑ _ℓ : V, ν' := Finset.sum_le_sum fun ℓ _ ↦ hQ.2.2.2.2.1 ℓ
              _ = (Fintype.card V : ℝ) * ν' := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · calc ∑ i : V, ∑ ℓ : V, qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ
                ≤ ∑ _i : V, ν' := Finset.sum_le_sum fun i _ ↦ hQ.2.2.2.2.2 j
              _ = (Fintype.card V : ℝ) * ν' := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := by
          rw [hmax_eq]
          field_simp [hnpos.ne']
          ring

/-- When `1 ≤ μ`, `max 4 (2 ^ (μ + 1)) = 2 ^ (μ + 1)`, matching the unguarded decay constant
stated in `lem:q_second_interaction_matrix`. -/
lemma isDecayMatrix_qSecondInterMat_of_one_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Finite (A i)] {ν' μ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hμ : 1 ≤ μ) (hQ : IsQDecay G ν' μ Q) :
    IsDecayMatrix G ((2 : ℝ) ^ (μ + 1) * ν') μ
      (qSecondInterMat (fun s a ↦ (∑ ℓ : V, Q ℓ s a) / (Fintype.card V : ℝ))) := by
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) := by
    have : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    norm_num at this
    exact this
  simpa only [max_eq_right h2] using isDecayMatrix_qSecondInterMat hQ

end SecondOrderQInteraction

section PerformanceDiffTV

lemma NetworkMDP.localValueFn_eq_expect_localQFn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.localValueFn i τ ζ s =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ s a +
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) := by
  rw [M.localValueFn_bellman, M.localRegReward_def]
  have hr : ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.reward i (s i) (a i) =
      ∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i := by
    rw [jointPolicyDist_def]
    simp_rw [toReal_prodPMF_apply]
    rw [sum_typeProfile_eq_sum_otherTypes i]
    refine Finset.sum_congr rfl fun a_i _ ↦ ?_
    have hfac : ∀ ao : OtherTypes A i,
        (∏ j : V, (ζ j s (extendProfile i a_i ao j)).toReal) *
          M.reward i (s i) ((extendProfile i a_i ao) i) =
        ((ζ i s a_i).toReal * M.reward i (s i) a_i) *
          otherTypeDist (fun j ↦ (ζ j s).toProbDist) i ao := fun ao ↦ by
      rw [extendProfile_self]
      simp_rw [← PMF.toProbDist_apply]
      rw [← prodTypeDist_apply, prodTypeDist_extendProfile]
      simp only [PMF.toProbDist_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum,
      sum_otherTypeDist (fun j ↦ (ζ j s).isProbDist_toProbDist) i, mul_one]
  have hbind : (∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * M.localValueFn i τ ζ s') =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal *
        ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.localValueFn i τ ζ s' := by
    rw [M.inducedTrans_def]
    simp_rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((jointPolicyDist ζ s).apply_ne_top _)
        ((M.globalTrans s a).apply_ne_top _),
      ENNReal.toReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [← hr, hbind]
  simp only [NetworkMDP.localQFn_def, mul_add, Finset.sum_add_distrib, mul_left_comm _ M.γ,
    ← Finset.mul_sum]
  ring

/-- Value-function performance difference bounded by policy total-variation distance
(`lem:performance_diff_tv`). -/
theorem NetworkMDP.norm_valueFn_sub_le_of_tv {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] (M : NetworkMDP V G S A) {τ σ ν' μ : ℝ} (hτ : 0 ≤ τ)
    {ζ ζ' : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) (hζ' : IsPolicySigmaRegular σ ζ')
    (hQ : IsQDecay G ν' μ (fun r u b ↦ M.localQFn r τ ζ' u b)) :
    ‖M.valueFn τ ζ - M.valueFn τ ζ'‖ ≤
      (1 / (1 - M.γ)) * (τ * σ + ν' / (Fintype.card V : ℝ)) *
        ∑ i : V, Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
          pmfTvDist (ζ i s) (ζ' i s)) := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  let d : V → ℝ := fun j ↦ Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
    pmfTvDist (ζ j s) (ζ' j s))
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦
    (pmfTvDist_nonneg (ζ j (fun k ↦ Classical.arbitrary (S k))) _).trans
      (Finset.le_sup' (fun s : JointState S ↦ pmfTvDist (ζ j s) (ζ' j s)) (Finset.mem_univ _))
  have hloc : ∀ i : V,
      ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ ≤
        (1 / (1 - M.γ)) * ((Fintype.card V : ℝ) * τ * σ * d i +
          ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j) := by
    intro i
    have hpt : ∀ s : JointState S,
        |M.localValueFn i τ ζ s - M.localValueFn i τ ζ' s| ≤
          M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ +
            (Fintype.card V : ℝ) * τ * σ * d i +
            ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j := by
      intro s
      rw [M.localValueFn_eq_expect_localQFn i τ ζ s,
        M.localValueFn_eq_expect_localQFn i τ ζ' s]
      let I1 := ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ' s a -
        ∑ a : JointAction A, (jointPolicyDist ζ' s a).toReal * M.localQFn i τ ζ' s a
      let I2 := ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ s a -
        ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ' s a
      let I3 := (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) -
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ' i s)
      have hdecomp : (∑ a : JointAction A, (jointPolicyDist ζ s a).toReal *
              M.localQFn i τ ζ s a +
            (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s)) -
          (∑ a : JointAction A, (jointPolicyDist ζ' s a).toReal *
              M.localQFn i τ ζ' s a +
            (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ' i s)) =
          I1 + I2 + I3 := by
        dsimp only [I1, I2, I3]; ring
      have hI1 : |I1| ≤ ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j := by
        dsimp only [I1, jointPolicyDist_def]
        have hp := pmfTvDist_prodPMF_expect_le (fun j ↦ ζ j s) (fun j ↦ ζ' j s)
          (fun a ↦ M.localQFn i τ ζ' s a)
          (δ := fun j ↦ qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j)
          (fun j ↦ qInterMat_nonneg _ i j)
          (fun j a a' haa' ↦ abs_sub_le_qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j
            fun k hk ↦ ⟨rfl, haa' k hk⟩)
        refine hp.trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun w : JointState S ↦ pmfTvDist (ζ j w) (ζ' j w))
            (Finset.mem_univ s))
          (qInterMat_nonneg _ i j)
      have hI2 : |I2| ≤ M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ := by
        dsimp only [I2]
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ a : JointAction A,
            |(jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ s a -
                (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ' s a| ≤
              (jointPolicyDist ζ s a).toReal *
                (M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖) := fun a ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [M.localQFn_def, M.localQFn_def, add_sub_add_left_eq_sub, ← mul_sub,
            ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg M.γ_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
          calc |∑ s' : JointState S, ((M.globalTrans s a s').toReal * M.localValueFn i τ ζ s' -
                  (M.globalTrans s a s').toReal * M.localValueFn i τ ζ' s')|
              ≤ ∑ s' : JointState S, |(M.globalTrans s a s').toReal *
                  (M.localValueFn i τ ζ s' - M.localValueFn i τ ζ' s')| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                exact Finset.sum_congr rfl fun s' _ ↦ by rw [mul_sub]
            _ = ∑ s' : JointState S, (M.globalTrans s a s').toReal *
                  |M.localValueFn i τ ζ s' - M.localValueFn i τ ζ' s'| :=
                Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            _ ≤ ∑ s' : JointState S, (M.globalTrans s a s').toReal *
                  ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ := by
                refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg
                exact (Real.norm_eq_abs _).symm.le.trans
                  (norm_le_pi_norm (M.localValueFn i τ ζ - M.localValueFn i τ ζ') s')
            _ = ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        calc |∑ a : JointAction A, ((jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ s a -
                (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ' s a)|
            ≤ ∑ a : JointAction A, |(jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ s a -
                (jointPolicyDist ζ s a).toReal * M.localQFn i τ ζ' s a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal *
                (M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖) :=
              Finset.sum_le_sum fun a _ ↦ hterm a
          _ = M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hI3 : |I3| ≤ (Fintype.card V : ℝ) * τ * σ * d i := by
        dsimp only [I3]
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ)]
        calc (Fintype.card V : ℝ) * τ *
                |pmfShannonEntropyReal (ζ i s) - pmfShannonEntropyReal (ζ' i s)|
            ≤ (Fintype.card V : ℝ) * τ * (σ * pmfTvDist (ζ i s) (ζ' i s)) :=
              mul_le_mul_of_nonneg_left (entropy_lipschitz (hζ i s) (hζ' i s))
                (mul_nonneg (Nat.cast_nonneg _) hτ)
          _ ≤ (Fintype.card V : ℝ) * τ * (σ * d i) := by
              gcongr
              · exact (hζ i s).sigma_nonneg
              · exact Finset.le_sup' (fun w : JointState S ↦ pmfTvDist (ζ i w) (ζ' i w))
                  (Finset.mem_univ s)
          _ = (Fintype.card V : ℝ) * τ * σ * d i := by ring
      rw [hdecomp]
      calc |I1 + I2 + I3| ≤ |I1 + I2| + |I3| := abs_add_le _ _
        _ ≤ |I1| + |I2| + |I3| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith
    have hnorm : ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ ≤
        M.γ * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ +
          (Fintype.card V : ℝ) * τ * σ * d i +
          ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j := by
      refine (pi_norm_le_iff_of_nonneg ?_).mpr fun s ↦ ?_
      · have hsig : 0 ≤ σ := (hζ i (fun k ↦ Classical.arbitrary (S k))).sigma_nonneg
        have hdi : 0 ≤ d i := hd_nn i
        have hsum : 0 ≤ ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nn j) (qInterMat_nonneg _ i j)
        exact add_nonneg (add_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _)) (by positivity)) hsum
      · simpa only [Pi.sub_apply, Real.norm_eq_abs] using hpt s
    have h1m : (1 - M.γ) * ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖ ≤
        (Fintype.card V : ℝ) * τ * σ * d i +
          ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j := by linarith
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀' h1g).mpr h1m
  have hcol : ∀ j : V,
      ∑ i : V, qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j ≤ ν' := fun j ↦ by
    calc ∑ i : V, qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j
        ≤ ∑ i : V, qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j *
            ((G.dist i j : ℝ) + 1) ^ μ := by
          refine Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (qInterMat_nonneg _ i j) ?_
          exact Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist i j from Nat.cast_nonneg _])
            hQ.2.1.le
      _ ≤ ν' := hQ.2.2.2.2.2 j
  have hσ_nn : 0 ≤ σ :=
    (hζ (Classical.arbitrary V) (fun k ↦ Classical.arbitrary (S k))).sigma_nonneg
  have hrhs_nn : 0 ≤ (1 / (1 - M.γ)) * (τ * σ + ν' / (Fintype.card V : ℝ)) * ∑ i : V, d i := by
    have := hQ.1
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hd_nn i
    positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, M.valueFn_eq_avg_localValueFn,
    M.valueFn_eq_avg_localValueFn, ← sub_div, abs_div, abs_of_pos hnpos, ← Finset.sum_sub_distrib]
  calc |∑ i : V, (M.localValueFn i τ ζ s - M.localValueFn i τ ζ' s)| / (Fintype.card V : ℝ)
      ≤ (∑ i : V, |M.localValueFn i τ ζ s - M.localValueFn i τ ζ' s|) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hnpos.le
    _ ≤ (∑ i : V, ‖M.localValueFn i τ ζ - M.localValueFn i τ ζ'‖) / (Fintype.card V : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hnpos.le
        exact (Real.norm_eq_abs _).symm.le.trans
          (norm_le_pi_norm (M.localValueFn i τ ζ - M.localValueFn i τ ζ') s)
    _ ≤ (∑ i : V, (1 / (1 - M.γ)) * ((Fintype.card V : ℝ) * τ * σ * d i +
            ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j)) /
          (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hloc i) hnpos.le
    _ = (1 / (1 - M.γ)) * (τ * σ * ∑ i : V, d i +
          (∑ j : V, d j * ∑ i : V, qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j) /
            (Fintype.card V : ℝ)) := by
        rw [← Finset.mul_sum, mul_div_assoc]
        congr 1
        rw [Finset.sum_add_distrib, add_div]
        have h1 : (∑ i : V, (Fintype.card V : ℝ) * τ * σ * d i) / (Fintype.card V : ℝ) =
            τ * σ * ∑ i : V, d i := by
          rw [← Finset.mul_sum]; field_simp [hnpos.ne']
        have h2 : (∑ i : V, ∑ j : V, d j * qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j) =
            ∑ j : V, d j * ∑ i : V, qInterMat (fun r u b ↦ M.localQFn r τ ζ' u b) i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
        rw [h1, h2]
    _ ≤ (1 / (1 - M.γ)) * (τ * σ * ∑ i : V, d i +
          (∑ j : V, d j * ν') / (Fintype.card V : ℝ)) := by
        gcongr with j _
        · exact hd_nn j
        · exact hcol j
    _ = (1 / (1 - M.γ)) * (τ * σ + ν' / (Fintype.card V : ℝ)) * ∑ i : V, d i := by
        rw [← Finset.sum_mul]
        ring

end PerformanceDiffTV

end Papers.arxiv_2211_17116
