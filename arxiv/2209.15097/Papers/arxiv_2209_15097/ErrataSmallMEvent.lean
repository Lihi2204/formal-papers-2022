module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataCounterexamples

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Deterministic Failure Event for Literal `lem:sepa1` (`M → 1⁺`)

Deterministic failure estimate on the good concentration event for the `M → 1⁺` small-heterogeneity
counterexample to the literal `-(2 / n_l) |...|` subtraction in `lem:sepa1` (`MAIN.tex` lines
1216–1241, `arXiv:2209.15097v1`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `pow12_pos`, `pow12_lt_mul3`: positivity and `t¹² < 3 t¹²` helpers for `1000 ≤ t`.
- `smallMZ`, `smallMZ_apply`, `card_clusterFiber_smallMZ`: balanced 3-cluster assignment and size.
- `abs_value_small_M_fail_on_event`: deterministic failure of literal `lem:sepa1` on the event.

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{lem:sepa1}`, lines
  1216–1241), and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section SmallMAbsEvent

lemma pow12_pos {t : ℕ} (ht : 1000 ≤ t) : 0 < t ^ 12 := Nat.pow_pos (by omega)

lemma pow12_lt_mul3 {t : ℕ} (ht : 1000 ≤ t) : t ^ 12 < 3 * t ^ 12 := by
  have := pow12_pos ht; linarith

/-- Balanced 3-cluster assignment `[0, m₀) ↦ 0`, `[m₀, 2 m₀) ↦ 1`, `[2 m₀, 3 m₀) ↦ 2`. -/
def smallMZ (m₀ : ℕ) : Fin (3 * m₀) → Fin 3 :=
  fun i ↦ if i.1 < m₀ then 0 else if i.1 < 2 * m₀ then 1 else 2

/-- Coordinate-wise unfolding of `smallMZ`. -/
lemma smallMZ_apply (m₀ : ℕ) (i : Fin (3 * m₀)) :
    smallMZ m₀ i = if i.1 < m₀ then 0 else if i.1 < 2 * m₀ then 1 else 2 := by rfl

/-- Each cluster of `smallMZ m₀` has cardinality `m₀`. -/
lemma card_clusterFiber_smallMZ {m₀ : ℕ} (k : Fin 3) :
    (clusterFiber (smallMZ m₀) k).card = m₀ := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> decide) with rfl | rfl | rfl
  · exact card_clusterFiber_fin_range_eq (smallMZ m₀) 0 0 m₀ (by omega) fun i ↦ by
      simp only [smallMZ]; split_ifs <;> simp <;> omega
  · exact card_clusterFiber_fin_range_eq (smallMZ m₀) 1 m₀ m₀ (by omega) fun i ↦ by
      simp only [smallMZ]; split_ifs <;> simp <;> omega
  · exact card_clusterFiber_fin_range_eq (smallMZ m₀) 2 (2 * m₀) m₀ (by omega) fun i ↦ by
      simp only [smallMZ]; split_ifs <;> simp <;> omega

/-- Deterministic failure of the literal `-(2 / n_l) |...|` inequality of `lem:sepa1` for
mutually distinct `(k, l, l') = (2, 0, 1)` on the good concentration event as `M = 1 + t⁻⁴ → 1⁺`. -/
lemma abs_value_small_M_fail_on_event {t : ℕ} (ht : 1000 ≤ t) {d : ℝ}
    (hd_nn : 0 ≤ d) (hd_sq : d ^ 2 ≤ (t : ℝ) ^ 4 / 1000)
    (Zω : Fin (3 * t ^ 12) → EuclideanSpace ℝ (Fin (t ^ 12)))
    (hj0_sq : |‖Zω ⟨t ^ 12, pow12_lt_mul3 ht⟩‖ ^ 2 - ((t ^ 12 : ℕ) : ℝ)| ≤ 8 * (t : ℝ) ^ 6)
    (hsum0 : |(∑ b ∈ clusterFiber (smallMZ (t ^ 12)) 0, ‖Zω b‖ ^ 2) -
        ((t ^ 12 : ℕ) : ℝ) * ((t ^ 12 : ℕ) : ℝ)| ≤ 8 * (t : ℝ) ^ 12 + 24)
    (hcross0 : |⟪clusterSampleMean (clusterFiber (smallMZ (t ^ 12)) 0) (fun i _ ↦ Zω i) (),
        Zω ⟨t ^ 12, pow12_lt_mul3 ht⟩⟫| ≤ 6)
    (hsame1 : |⟪clusterSampleMean (clusterFiber (smallMZ (t ^ 12)) 1) (fun i _ ↦ Zω i) (),
        Zω ⟨t ^ 12, pow12_lt_mul3 ht⟩⟫ - (((t ^ 12 : ℕ) : ℝ)⁻¹) * ((t ^ 12 : ℕ) : ℝ)| ≤ 10)
    (hnorm0 : ‖clusterSampleMean (clusterFiber (smallMZ (t ^ 12)) 0) (fun i _ ↦ Zω i) ()‖ ≤ 6)
    (hlin_j0 : |⟪EuclideanSpace.single ⟨0, pow12_pos ht⟩ (1 : ℝ),
        Zω ⟨t ^ 12, pow12_lt_mul3 ht⟩⟫| ≤ 5) :
    let m₀ : ℕ := t ^ 12
    let p : ℕ := t ^ 12
    let n : ℕ := 3 * t ^ 12
    let z : Fin n → Fin 3 := smallMZ m₀
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, pow12_pos ht⟩ 1
    let μ : Fin 3 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀, (-d) • e₀]
    let M : ℝ := 1 + (t : ℝ)⁻¹ ^ 4
    let Sigma : Fin 3 → Matrix (Fin p) (Fin p) ℝ := ![1, 1, M • 1]
    let X : Fin n → EuclideanSpace ℝ (Fin p) :=
      fun i ↦ μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Zω i)
    ¬ (∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
      (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X l - X j)‖ ^ 2 + Real.log (Sigma l).det) -
      (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X l' - X j)‖ ^ 2 + Real.log (Sigma l').det) -
      (2 / ((clusterFiber z l).card : ℝ)) *
        |withinBlockSimDiff z Sigma X k l j| ≥
      ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
          ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
        centerSepResidual z μ Sigma l' l) := by
  intro m₀ p n z e₀ μ M Sigma X h
  have hm₀_pos : 0 < m₀ := pow12_pos ht
  have hp_pos : 0 < p := hm₀_pos
  have ht_r : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith only [ht_r]
  have hm₀_r : (m₀ : ℝ) = (t : ℝ) ^ 12 := by simp [m₀]
  have hp_r : (p : ℝ) = (t : ℝ) ^ 12 := by simp [p]
  have hn_r : (n : ℝ) = 3 * (t : ℝ) ^ 12 := by simp [n]
  have hm₀_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀_pos.ne'
  let j₀ : Fin n := ⟨m₀, pow12_lt_mul3 ht⟩
  have hm₀2 : m₀ < 2 * m₀ := by omega
  have hj₀ : j₀ ∈ clusterFiber z 1 := (mem_clusterFiber_iff z 1 j₀).mpr (by
    dsimp [z, smallMZ, j₀]; rw [ite_eq_right (lt_irrefl _), ite_eq_left hm₀2])
  have hcard0 : (clusterFiber z 0).card = m₀ := card_clusterFiber_smallMZ 0
  have hcard1 : (clusterFiber z 1).card = m₀ := card_clusterFiber_smallMZ 1
  have hS0 : Sigma 0 = 1 := by rfl
  have hS1 : Sigma 1 = 1 := by rfl
  have hS2 : Sigma 2 = M • 1 := by rfl
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (by positivity)
  have hM_pos : 0 < M := by linarith only [hM_gt]
  have hu : 0 ≤ (t : ℝ)⁻¹ ^ 4 ∧ (t : ℝ)⁻¹ ^ 4 ≤ 1 / 3 := by
    refine ⟨by positivity, ?_⟩
    have ht1 : (1000 : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) ht_r 4
    rw [show (t : ℝ)⁻¹ ^ 4 = ((t : ℝ) ^ 4)⁻¹ by ring]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [ht1])
  have hineq := h 2 1 0 (by decide) (by decide) (by decide) j₀ hj₀
  let Zbar0 := clusterSampleMean (clusterFiber z 0) (fun i _ ↦ Zω i) ()
  let Zbar1 := clusterSampleMean (clusterFiber z 1) (fun i _ ↦ Zω i) ()
  have hX0 : ∀ b ∈ clusterFiber z 0, X b = Zω b := fun b hb ↦ by
    simp [X, μ, (mem_clusterFiber_iff z 0 b).mp hb, hS0]
  have hX1 : ∀ b ∈ clusterFiber z 1, X b = d • e₀ + Zω b := fun b hb ↦ by
    simp [X, μ, (mem_clusterFiber_iff z 1 b).mp hb, hS1]
  have hXj0 : X j₀ = d • e₀ + Zω j₀ := hX1 j₀ hj₀
  have hXbar0 : sampleMean (clusterFiber z) X 0 = Zbar0 := by
    rw [sampleMean_apply, Finset.sum_congr rfl hX0]; rfl
  have hXbar1 : sampleMean (clusterFiber z) X 1 = d • e₀ + Zbar1 := by
    rw [sampleMean_apply, Finset.sum_congr rfl hX1, Finset.sum_add_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
      inv_mul_cancel₀ (by rw [hcard1]; exact hm₀_ne), one_smul]; rfl
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hZbar0_lin : |⟪e₀, Zbar0⟫| ≤ 6 :=
    (abs_real_inner_le_norm e₀ Zbar0).trans (by rw [he0_norm, one_mul]; exact hnorm0)
  have hlin_j0' : |⟪e₀, Zω j₀⟫| ≤ 5 := hlin_j0
  have hmah_diff :
      (‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (sampleMean (clusterFiber z) X 0 - X j₀)‖ ^ 2 +
          Real.log (Sigma 0).det) -
        (‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 +
          Real.log (Sigma 1).det) ≤ d ^ 2 + 22 * d + 70 := by
    rw [hS0, hS1, CFC.sqrt_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.id_apply, Matrix.det_one, Real.log_one, add_zero, hXbar0, hXbar1, hXj0,
      show d • e₀ + Zbar1 - (d • e₀ + Zω j₀) = Zbar1 - Zω j₀ by abel,
      show Zbar0 - (d • e₀ + Zω j₀) = (-d) • e₀ + (Zbar0 - Zω j₀) by rw [neg_smul]; abel,
      norm_add_sq_real, norm_sub_sq_real Zbar0 (Zω j₀), norm_sub_sq_real Zbar1]
    have hnorm_de : ‖(-d) • e₀‖ ^ 2 = d ^ 2 := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
    have hlin_bd : |2 * ⟪(-d) • e₀, Zbar0 - Zω j₀⟫| ≤ 22 * d := by
      rw [real_inner_smul_left, inner_sub_right, abs_mul, abs_mul, abs_two, abs_neg,
        abs_of_nonneg hd_nn]
      have h1 : |⟪e₀, Zbar0⟫ - ⟪e₀, Zω j₀⟫| ≤ 11 :=
        (abs_sub _ _).trans ((add_le_add hZbar0_lin hlin_j0').trans_eq (by norm_num))
      nlinarith only [hd_nn, h1]
    have hnorm0_sq : ‖Zbar0‖ ^ 2 ≤ 36 := by nlinarith only [hnorm0, norm_nonneg Zbar0]
    have hcross0_bd : |2 * ⟪Zbar0, Zω j₀⟫| ≤ 12 := by rw [abs_mul, abs_two]; linarith only [hcross0]
    have hsame1_bd : |2 * ⟪Zbar1, Zω j₀⟫| ≤ 22 := by
      have hid : (((t ^ 12 : ℕ) : ℝ)⁻¹) * ((t ^ 12 : ℕ) : ℝ) = 1 :=
        inv_mul_cancel₀ (by positivity)
      have h' : |⟪Zbar1, Zω j₀⟫ - 1| ≤ 10 := by
        dsimp [Zbar1, z, j₀] at hsame1 ⊢; rwa [hid] at hsame1
      have h11 : |⟪Zbar1, Zω j₀⟫| ≤ 11 := by
        have htri := (abs_add_le (⟪Zbar1, Zω j₀⟫ - 1) 1).trans
          (add_le_add h' (by norm_num : |(1 : ℝ)| ≤ 1))
        rw [sub_add_cancel] at htri
        linarith only [htri]
      rw [abs_mul, abs_two]; linarith only [h11]
    linarith only [hnorm_de, (abs_le.mp hlin_bd).1, (abs_le.mp hlin_bd).2,
      (abs_le.mp hcross0_bd).1, (abs_le.mp hcross0_bd).2,
      (abs_le.mp hsame1_bd).1, (abs_le.mp hsame1_bd).2, hnorm0_sq, sq_nonneg ‖Zbar1‖]
  have hsim_term : ∀ b ∈ clusterFiber z 0,
      laSimMatrix (Sigma 0) X j₀ b - laSimMatrix (Sigma 2) X j₀ b =
        (p : ℝ) * Real.log M - (1 / 2 : ℝ) * (1 - M⁻¹) * ‖X j₀ - X b‖ ^ 2 := fun b _ ↦ by
    have hinv_lin : ∀ v : EuclideanSpace ℝ (Fin p),
        (M⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin v = M⁻¹ • v := fun v ↦ by
      ext r; simp
    have hsim0 : laSimMatrix (Sigma 0) X j₀ b = -(1 / 2 : ℝ) * ‖X j₀ - X b‖ ^ 2 := by
      simp only [hS0, laSimMatrix_apply, inv_one, Matrix.det_one, Real.log_one, neg_zero,
        mahalanobisInner_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have hsim2 : laSimMatrix (Sigma 2) X j₀ b =
        -(p : ℝ) * Real.log M - (1 / 2 : ℝ) * M⁻¹ * ‖X j₀ - X b‖ ^ 2 := by
      rw [hS2, laSimMatrix_apply, Matrix.det_smul, Matrix.det_one, mul_one,
        Real.log_pow, Fintype.card_fin, smul_one_inv_ec hM_pos.ne']
      simp only [mahalanobisInner_apply, hinv_lin, real_inner_smul_right]
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [hsim0, hsim2]; ring
  have hsum_sq_bd : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖X j₀ - X b‖ ^ 2 ≤
      2 * (p : ℝ) + 9 * (t : ℝ) ^ 6 + 2 * d ^ 2 := by
    have hexp : ∀ b ∈ clusterFiber z 0,
        ‖X j₀ - X b‖ ^ 2 = (‖Zω j₀‖ ^ 2 + ‖Zω b‖ ^ 2 - 2 * ⟪Zω b, Zω j₀⟫) +
          (d ^ 2 + 2 * ⟪d • e₀, Zω j₀ - Zω b⟫) := fun b hb ↦ by
      rw [hXj0, hX0 b hb, show d • e₀ + Zω j₀ - Zω b = d • e₀ + (Zω j₀ - Zω b) by abel,
        norm_add_sq_real, norm_sub_sq_real (Zω j₀) (Zω b), norm_smul, he0_norm, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_comm (Zω b) (Zω j₀)]; ring
    have hsum_Z : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖Zω b‖ ^ 2 ≤ (p : ℝ) + 9 := by
      have h1 := (abs_le.mp hsum0).2
      rw [Nat.cast_pow] at h1
      have hdiv : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖Zω b‖ ^ 2 ≤
          (p : ℝ) + (m₀ : ℝ)⁻¹ * (8 * (t : ℝ) ^ 12 + 24) := by
        rw [hm₀_r]
        calc ((t : ℝ) ^ 12)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖Zω b‖ ^ 2
            ≤ ((t : ℝ) ^ 12)⁻¹ * ((t : ℝ) ^ 12 * (t : ℝ) ^ 12 + (8 * (t : ℝ) ^ 12 + 24)) :=
              mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
          _ = (t : ℝ) ^ 12 + ((t : ℝ) ^ 12)⁻¹ * (8 * (t : ℝ) ^ 12 + 24) := by
              field_simp [pow_ne_zero 12 ht_pos.ne']
      have hrem : (m₀ : ℝ)⁻¹ * (8 * (t : ℝ) ^ 12 + 24) ≤ 9 := by
        rw [hm₀_r, mul_add, mul_comm ((t : ℝ) ^ 12)⁻¹, ← div_eq_mul_inv,
          mul_div_cancel_right₀ _ (pow_ne_zero 12 ht_pos.ne')]
        have h12 : (24 : ℝ) ≤ (t : ℝ) ^ 12 :=
          (by norm_num : (24 : ℝ) ≤ 1000 ^ 12).trans (pow_le_pow_left₀ (by norm_num) ht_r 12)
        have : ((t : ℝ) ^ 12)⁻¹ * 24 ≤ 1 := by
          rw [mul_comm, ← div_eq_mul_inv, div_le_one (pow_pos ht_pos 12)]; exact h12
        linarith only [this]
      linarith only [hdiv, hrem]
    have hsum_cross : |(m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪Zω b, Zω j₀⟫)| ≤ 12 := by
      have hid : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪Zω b, Zω j₀⟫) =
          2 * ⟪Zbar0, Zω j₀⟫ := by
        simp only [Zbar0, clusterSampleMean_def, hcard0, real_inner_smul_left, sum_inner,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hid, abs_mul, abs_two]; linarith only [hcross0]
    have hsum_lin : |(m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪d • e₀, Zω j₀ - Zω b⟫)| ≤
        22 * d := by
      have hid : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪d • e₀, Zω j₀ - Zω b⟫) =
          2 * d * (⟪e₀, Zω j₀⟫ - ⟪e₀, Zbar0⟫) := by
        simp only [Zbar0, clusterSampleMean_def, hcard0, real_inner_smul_left,
          real_inner_smul_right, inner_sub_right, inner_sum, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hm₀_ne]
      rw [hid, abs_mul, abs_mul, abs_two, abs_of_nonneg hd_nn]
      have h1 : |⟪e₀, Zω j₀⟫ - ⟪e₀, Zbar0⟫| ≤ 11 :=
        (abs_sub _ _).trans ((add_le_add hlin_j0' hZbar0_lin).trans_eq (by norm_num))
      nlinarith only [hd_nn, h1]
    have hzj0 : ‖Zω j₀‖ ^ 2 ≤ (p : ℝ) + 8 * (t : ℝ) ^ 6 := by
      have h1 := (abs_le.mp hj0_sq).2
      dsimp only [p]; push_cast at h1 ⊢; linarith only [h1]
    have havg : (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖X j₀ - X b‖ ^ 2 =
        ‖Zω j₀‖ ^ 2 + (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖Zω b‖ ^ 2 -
          (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪Zω b, Zω j₀⟫) +
          d ^ 2 + (m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, (2 * ⟪d • e₀, Zω j₀ - Zω b⟫) := by
      rw [Finset.sum_congr rfl hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard0]
      field_simp [hm₀_ne]; ring
    rw [havg]
    have h22d : 22 * d ≤ d ^ 2 + 121 := by nlinarith only [sq_nonneg (d - 11)]
    have h142 : (9 : ℝ) + 12 + 121 ≤ (t : ℝ) ^ 6 :=
      (by norm_num : (9 : ℝ) + 12 + 121 ≤ 1000 ^ 6).trans (pow_le_pow_left₀ (by norm_num) ht_r 6)
    linarith only [hzj0, hsum_Z, (abs_le.mp hsum_cross).1, (abs_le.mp hsum_lin).2, h22d, h142]
  have hwithin_ge : (t : ℝ) ^ 4 / 4 ≤
      (2 / ((clusterFiber z 0).card : ℝ)) * |withinBlockSimDiff z Sigma X 2 0 j₀| := by
    have heq_w : (2 / ((clusterFiber z 0).card : ℝ)) * withinBlockSimDiff z Sigma X 2 0 j₀ =
        2 * (p : ℝ) * Real.log M -
          (1 - M⁻¹) * ((m₀ : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 0, ‖X j₀ - X b‖ ^ 2) := by
      rw [withinBlockSimDiff_apply, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hsim_term,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard0, ← Finset.mul_sum]
      field_simp [hm₀_ne]
    have h1M : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM_gt.le)
    have h1M_le : 1 - M⁻¹ ≤ (t : ℝ)⁻¹ ^ 4 :=
      (show 1 - M⁻¹ = (t : ℝ)⁻¹ ^ 4 / M by dsimp [M]; field_simp [hM_pos.ne']; ring) ▸
        div_le_self (by positivity) hM_gt.le
    have hkl_ge : (t : ℝ) ^ 4 / 2 ≤ 2 * (p : ℝ) * (Real.log M - (1 - M⁻¹)) := by
      have hlog := log_one_add_sub_div_ge hu.1 hu.2
      have hdiv : ((t : ℝ)⁻¹ ^ 4) / (1 + (t : ℝ)⁻¹ ^ 4) = 1 - M⁻¹ := by
        dsimp [M]; field_simp [hM_pos.ne']; ring
      rw [show (1 + (t : ℝ)⁻¹ ^ 4 : ℝ) = M from rfl, hdiv] at hlog
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (p : ℝ))
      calc (t : ℝ) ^ 4 / 2 = 2 * (t : ℝ) ^ 12 * (((t : ℝ)⁻¹ ^ 4) ^ 2 / 4) := by
            field_simp [ht_pos.ne']; ring
        _ = 2 * (p : ℝ) * (((t : ℝ)⁻¹ ^ 4) ^ 2 / 4) := by rw [hp_r]
        _ ≤ 2 * (p : ℝ) * (Real.log M - (1 - M⁻¹)) := h1
    have hfluct_le : (1 - M⁻¹) * (9 * (t : ℝ) ^ 6 + 2 * d ^ 2) ≤ (t : ℝ) ^ 4 / 4 := by
      have h1 : (1 - M⁻¹) * (9 * (t : ℝ) ^ 6 + 2 * d ^ 2) ≤
          (t : ℝ)⁻¹ ^ 4 * (9 * (t : ℝ) ^ 6 + 2 * ((t : ℝ) ^ 4 / 1000)) :=
        mul_le_mul h1M_le (by linarith only [hd_sq, pow_nonneg ht_pos.le 6])
          (by positivity) (by positivity)
      have h2 : (t : ℝ)⁻¹ ^ 4 * (9 * (t : ℝ) ^ 6 + 2 * ((t : ℝ) ^ 4 / 1000)) =
          9 * (t : ℝ) ^ 2 + 1 / 500 := by field_simp [ht_pos.ne']; ring
      have ht2 : 37 ≤ (t : ℝ) ^ 2 :=
        (by norm_num : (37 : ℝ) ≤ 1000 ^ 2).trans (pow_le_pow_left₀ (by norm_num) ht_r 2)
      have ht4_le : 9 * (t : ℝ) ^ 2 + 1 / 500 ≤ (t : ℝ) ^ 4 / 4 := by
        nlinarith only [sq_nonneg ((t : ℝ) ^ 2), ht2]
      linarith only [h1, h2, ht4_le]
    have hmul := mul_le_mul_of_nonneg_left hsum_sq_bd h1M
    have hlow : (t : ℝ) ^ 4 / 4 ≤
        (2 / ((clusterFiber z 0).card : ℝ)) * withinBlockSimDiff z Sigma X 2 0 j₀ := by
      nlinarith only [heq_w, hkl_ge, hfluct_le, hmul, h1M]
    exact hlow.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hlog_bd : Real.log ((n : ℝ) * 3) ≤ 26 * (t : ℝ) := by
    have hlog_eq : Real.log ((n : ℝ) * 3) = Real.log 9 + 12 * Real.log (t : ℝ) := by
      rw [hn_r, show 3 * (t : ℝ) ^ 12 * 3 = 9 * (t : ℝ) ^ 12 by ring,
        Real.log_mul (by norm_num) (pow_ne_zero 12 ht_pos.ne'), Real.log_pow]; ring
    have hlog9 : Real.log 9 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogt : Real.log (t : ℝ) ≤ (t : ℝ) :=
      (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith only [ht_pos])
    linarith only [hlog_eq, hlog9, hlogt, ht_r]
  have hres_le : centerSepResidual z μ Sigma 1 0 ≤ (t : ℝ) ^ 4 / 20 := by
    rw [centerSepResidual_def, hcard0, hcard1]
    have hdiff01 : ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ = d := by
      have hsq : ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 = d ^ 2 := by
        rw [hS0, show (1 : Matrix (Fin p) (Fin p) ℝ) = (1 : ℝ) • 1 from (one_smul ℝ 1).symm,
          show μ 0 - μ 1 = (-d) • e₀ by simp [μ, neg_smul],
          norm_sq_inv_sqrt_smul_one_single_ec hp_pos zero_lt_one (-d), neg_sq, div_one]
      exact (sq_eq_sq₀ (norm_nonneg _) hd_nn).mp hsq
    rw [hdiff01]
    have hrt1 : √(Real.log ((n : ℝ) * 3) / (m₀ : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity), hm₀_r]
      have : 26 * (t : ℝ) ≤ (t : ℝ) ^ 12 := by
        nlinarith only [pow_le_pow_left₀ (by norm_num) ht_r 11, ht_r]
      linarith only [hlog_bd, this]
    have hrt2 : √(2 * (p : ℝ) * Real.log ((n : ℝ) * 3)) ≤ (t : ℝ) ^ 7 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [hp_r]
      have h1 : 2 * (t : ℝ) ^ 12 * Real.log ((n : ℝ) * 3) ≤ 52 * (t : ℝ) ^ 13 := by
        calc 2 * (t : ℝ) ^ 12 * Real.log ((n : ℝ) * 3)
            ≤ 2 * (t : ℝ) ^ 12 * (26 * (t : ℝ)) := by gcongr
          _ = 52 * (t : ℝ) ^ 13 := by ring
      have h2 : 52 * (t : ℝ) ^ 13 ≤ (t : ℝ) ^ 14 :=
        (mul_le_mul_of_nonneg_right (by linarith only [ht_r])
          (pow_nonneg ht_pos.le 13)).trans_eq (by ring)
      linarith only [h1, h2, show ((t : ℝ) ^ 7) ^ 2 = (t : ℝ) ^ 14 by ring]
    have ht1 : 4 * √(Real.log ((n : ℝ) * 3) / (m₀ : ℝ)) * d ≤ 4 * d := by
      nlinarith only [hrt1, hd_nn]
    have ht2 : 2 * ((m₀ : ℝ)⁻¹ + (m₀ : ℝ)⁻¹) * √(2 * (p : ℝ) * Real.log ((n : ℝ) * 3)) ≤
        4 * (t : ℝ) ^ (-5 : ℤ) := by
      refine (mul_le_mul_of_nonneg_left hrt2 (by positivity)).trans_eq ?_
      rw [hm₀_r, _root_.zpow_neg, show (t : ℝ) ^ (5 : ℤ) = (t : ℝ) ^ 5 from by norm_cast]
      field_simp [ht_pos.ne']; ring
    have ht3 : 4 * (m₀ : ℝ)⁻¹ * Real.log ((n : ℝ) * 3) ≤ 1 := by
      rw [hm₀_r, mul_right_comm, mul_inv_le_iff₀ (pow_pos ht_pos 12), one_mul]
      have : 104 * (t : ℝ) ≤ (t : ℝ) ^ 12 := by
        nlinarith only [pow_le_pow_left₀ (by norm_num) ht_r 11, ht_r]
      linarith only [hlog_bd, this]
    have hd_bd : 4 * d ≤ (t : ℝ) ^ 4 / 40 := by
      have ht4_ge : (26 : ℝ) ≤ (t : ℝ) ^ 4 :=
        (by norm_num : (26 : ℝ) ≤ 1000 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht_r 4)
      have h4d : (4 * d) ^ 2 ≤ ((t : ℝ) ^ 4 / 40) ^ 2 := by
        have hle : 16 * ((t : ℝ) ^ 4 / 1000) ≤ (t : ℝ) ^ 8 / 1600 := by
          have : 26 * (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 8 := by
            nlinarith only [ht4_ge, show (t : ℝ) ^ 8 = (t : ℝ) ^ 4 * (t : ℝ) ^ 4 by ring,
              pow_nonneg ht_pos.le 4]
          rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
          linarith only [this, pow_nonneg ht_pos.le 4]
        nlinarith only [hd_sq, hle,
          show (4 * d) ^ 2 = 16 * d ^ 2 by ring,
          show ((t : ℝ) ^ 4 / 40) ^ 2 = (t : ℝ) ^ 8 / 1600 by ring]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp h4d
    have hrem : 4 * (t : ℝ) ^ (-5 : ℤ) + 1 ≤ (t : ℝ) ^ 4 / 40 := by
      have h1 : (t : ℝ) ^ (-5 : ℤ) ≤ 1 := by
        rw [_root_.zpow_neg, show (t : ℝ) ^ (5 : ℤ) = (t : ℝ) ^ 5 from by norm_cast]
        exact inv_le_one_of_one_le₀
          (by nlinarith only [pow_le_pow_left₀ (by norm_num) ht_r 4, ht_r])
      have h2 : (5 : ℝ) ≤ (t : ℝ) ^ 4 / 40 := by
        linarith only [(by norm_num : (200 : ℝ) ≤ 1000 ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) ht_r 4)]
      linarith only [h1, h2]
    linarith only [ht1, ht2, ht3, hd_bd, hrem]
  have h10 : d ^ 2 + 22 * d + 70 ≤ (t : ℝ) ^ 4 / 10 := by
    have hd_le : d ≤ (t : ℝ) ^ 2 :=
      (sq_le_sq₀ hd_nn (by positivity)).mp (by nlinarith only [hd_sq, pow_pos ht_pos 4])
    have ht2 : (22 * (t : ℝ) ^ 2 + 70 : ℝ) ≤ (t : ℝ) ^ 4 / 20 := by
      have : (500 : ℝ) ≤ (t : ℝ) ^ 2 :=
        (by norm_num : (500 : ℝ) ≤ 1000 ^ 2).trans (pow_le_pow_left₀ (by norm_num) ht_r 2)
      nlinarith only [this, show ((t : ℝ) ^ 2) ^ 2 = (t : ℝ) ^ 4 by ring]
    linarith only [hd_sq, hd_le, ht2, pow_nonneg ht_pos.le 4]
  set mah := (‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (sampleMean (clusterFiber z) X 0 - X j₀)‖ ^ 2 +
      Real.log (Sigma 0).det) -
    (‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 +
      Real.log (Sigma 1).det)
  set wb := (2 / ((clusterFiber z 0).card : ℝ)) * |withinBlockSimDiff z Sigma X 2 0 j₀|
  set rhs := ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
      ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 +
    (((clusterFiber z 0).card : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) * (p : ℝ) -
    centerSepResidual z μ Sigma 1 0
  have hrhs_ge : -((t : ℝ) ^ 4 / 20) ≤ rhs := by
    have h1 : 0 ≤ ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
        ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (by norm_num) (covRatioOpNorm_nonneg Sigma)) (sq_nonneg _)
    have h2 : 0 ≤ (((clusterFiber z 0).card : ℝ)⁻¹ +
        ((clusterFiber z 1).card : ℝ)⁻¹) * (p : ℝ) := by
      positivity
    linarith only [h1, h2, hres_le]
  have hineq' : rhs ≤ mah - wb := hineq
  have ht4_pos : 0 < (t : ℝ) ^ 4 := pow_pos ht_pos 4
  linarith only [hineq', hmah_diff, hwithin_ge, h10, hrhs_ge, ht4_pos]

end SmallMAbsEvent

end Papers.arxiv_2209_15097

end
