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

public import Papers.arxiv_2209_15097.ErrataMainBox

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Deterministic Objective Superiority Event for `thm:main_thm` (`δ → +∞`)

Proves `mainRectEvent_objective_strict` on `mainRectSets`: both swap inner products are
nonpositive and the rank-2 perturbation `mainPerturbZ` strictly exceeds `Z^*`, formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592),
  and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section MainEventSuperiority

private lemma mainRect_inter_bd {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    (hd_big : mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ≤ d)
    (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    let B_inter := Matrix.vecMulVec (mainE0v m₀) (mainE1v m₀) +
      Matrix.vecMulVec (mainE1v m₀) (mainE0v m₀)
    |kmeansSDPObjective (A 0) B_inter| ≤ 4 * (m₀ : ℝ) * d ^ 2 := by
  intro e₀ X A B_inter
  have hp_pos : 0 < p := by omega
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM_pos : 0 < M := by linarith only [hM]
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have hcw_le : (p : ℝ) * mainCw p m₀ ≤ 1 := by
    rw [mainCw_def, mul_inv_le_iff₀ (by positivity)]
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  let cw := mainCw p m₀
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  obtain ⟨hZω_1_norm, hZω_other0_norm, hZω_g1_norm⟩ :=
    mainRect_norm_bounds hp hm₀ hM hd1 hd_r0 hω
  let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hentry : ∀ i j : Fin (2 * m₀), |A 0 i j * B_inter i j| ≤
      if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then 2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0 :=
    fun i j ↦ by
      have hb0 : B_inter i j =
          if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then (m₀ : ℝ)⁻¹ else 0 := by
        dsimp [B_inter, Matrix.vecMulVec_apply]; simp only [mainE0v_apply, mainE1v_apply]
        by_cases hi : i.1 < m₀ <;> by_cases hj : j.1 < m₀
        · have : ¬m₀ ≤ i.1 ∧ ¬m₀ ≤ j.1 := by omega
          simp [hi, hj, this.1, this.2]
        · have hj' : m₀ ≤ j.1 := by omega
          have hi' : ¬m₀ ≤ i.1 := by omega
          simp [hi, hj, hj', hi', ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m₀)]
        · have hi' : m₀ ≤ i.1 := by omega
          have hj' : ¬m₀ ≤ j.1 := by omega
          simp [hi, hj, hi', hj', ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m₀)]
        · have : m₀ ≤ i.1 ∧ m₀ ≤ j.1 := by omega
          simp [hi, hj, this.1, this.2]
      rw [hb0]
      split_ifs with hcross
      · have hnorm_X : ‖X i - X j‖ ≤ 2 * d := by
          have hbound : ∀ a b : Fin (2 * m₀), a.1 < m₀ → m₀ ≤ b.1 → ‖X a - X b‖ ≤ 2 * d :=
            fun a b ha hb ↦ by
              have hXa : X a = Zω a := mainRect_X_g0 rfl rfl ω ha
              have hXb : X b = d • e₀ + √M • Zω b := mainRect_X_g1 hM_pos.le e₀ ω hb
              rw [hXa, hXb]
              have ha_norm : ‖Zω a‖ ≤ R₀ + 1 := by
                by_cases ha1 : a.1 = 1
                · have ha1' : a = ⟨1, by omega⟩ := Fin.ext ha1
                  rw [ha1']; exact hZω_1_norm
                · exact (hZω_other0_norm a ha ha1).trans (by
                    have hrt : √(p : ℝ) ≤ (p : ℝ) := Real.sqrt_le_iff.mpr
                      ⟨Nat.cast_nonneg p, by nlinarith only [hp_r]⟩
                    have hcw_nn : 0 ≤ cw := by
                      rw [show cw = mainCw p m₀ from rfl, mainCw_def]; positivity
                    calc √(p : ℝ) * cw * d⁻¹ ^ 4 ≤ (p : ℝ) * cw * d⁻¹ ^ 4 := by gcongr
                      _ ≤ (p : ℝ) * cw * 1 := by gcongr
                      _ ≤ 1 := by nlinarith only [hcw_le]
                      _ ≤ R₀ + 1 := by linarith only [hR0_pos])
              have hb_norm : ‖√M • Zω b‖ ≤ √M * (R₀ + 2 + √(p : ℝ)) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hM_pos)]
                exact mul_le_mul_of_nonneg_left (hZω_g1_norm b hb) (Real.sqrt_nonneg _)
              have he_norm : ‖d • e₀‖ = d := by
                rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hd_pos]
              calc ‖Zω a - (d • e₀ + √M • Zω b)‖
                  ≤ ‖Zω a‖ + ‖d • e₀ + √M • Zω b‖ := norm_sub_le _ _
                _ ≤ ‖Zω a‖ + (‖d • e₀‖ + ‖√M • Zω b‖) := add_le_add le_rfl (norm_add_le _ _)
                _ ≤ (R₀ + 1) + (d + √M * (R₀ + 2 + √(p : ℝ))) :=
                    add_le_add ha_norm (add_le_add he_norm.le hb_norm)
                _ ≤ 2 * d := by linarith only [hd_big]
          rcases hcross with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact hbound i j hi hj
          · rw [norm_sub_rev]; exact hbound j i hj hi
        have hA0 : |A 0 i j| ≤ 2 * d ^ 2 := by
          have h0_def : A 0 i j =
              laSimMatrix ((1 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
            dsimp only [A]; rw [Matrix.cons_val_zero, one_smul]
          rw [h0_def, laSimMatrix_smul_one_eq zero_lt_one, Real.log_one, mul_zero, neg_zero,
            zero_sub, mul_one, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            abs_of_nonneg (sq_nonneg _)]
          nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm_X 2]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m₀ : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right hA0 (by positivity)
      · simp
  calc |kmeansSDPObjective (A 0) B_inter|
      ≤ ∑ i : Fin (2 * m₀), ∑ j : Fin (2 * m₀), |A 0 i j * B_inter i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin (2 * m₀), ∑ j : Fin (2 * m₀),
          if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then 2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = 4 * (m₀ : ℝ) * d ^ 2 := by
        have hrow : ∀ i : Fin (2 * m₀),
            ∑ j : Fin (2 * m₀),
              (if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then
                2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0) = 2 * d ^ 2 := fun i ↦ by
          by_cases hi : i.1 < m₀
          · rw [Finset.sum_congr rfl fun j _ ↦ (by
              by_cases hj : m₀ ≤ j.1 <;> simp [hi, hj, show ¬m₀ ≤ i.1 by omega,
                mem_clusterFiber_iff, mainZ_eq_one_iff] :
              (if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then
                2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0) =
                if j ∈ clusterFiber (mainZ m₀) 1 then 2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0),
              Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              card_clusterFiber_mainZ]
            field_simp [hm₀_r]
          · have hi' : m₀ ≤ i.1 := by omega
            rw [Finset.sum_congr rfl fun j _ ↦ (by
              by_cases hj : j.1 < m₀ <;> simp [hi, hi', hj, mem_clusterFiber_iff,
                mainZ_eq_zero_iff] :
              (if (i.1 < m₀ ∧ m₀ ≤ j.1) ∨ (m₀ ≤ i.1 ∧ j.1 < m₀) then
                2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0) =
                if j ∈ clusterFiber (mainZ m₀) 0 then 2 * d ^ 2 * (m₀ : ℝ)⁻¹ else 0),
              Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              card_clusterFiber_mainZ]
            field_simp [hm₀_r]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma mainRect_diag_bd {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    let B_qq := Matrix.vecMulVec (mainQ m₀) (mainQ m₀)
    |kmeansSDPObjective (A 0 + A 1) B_qq +
        kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
        kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)| ≤
      mainCDiag p m₀ M := by
  intro e₀ X A B_qq
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM_pos : 0 < M := by linarith only [hM]
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have hcw_le : (p : ℝ) * mainCw p m₀ ≤ 1 := by
    rw [mainCw_def, mul_inv_le_iff₀ (by positivity)]
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  let cw := mainCw p m₀
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  obtain ⟨hZω_1_norm, hZω_other0_norm, hZω_g1_norm⟩ :=
    mainRect_norm_bounds hp hm₀ hM hd1 hd_r0 hω
  let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
  let B := (p : ℝ) * Real.log M + 2 * M * (R₀ + 2 + √(p : ℝ)) ^ 2
  have hlogM_pos : 2 ≤ Real.log M := two_le_log_of_sixteen_le hM
  have hnorm_same : ∀ i j : Fin (2 * m₀), (i.1 < m₀ ∧ j.1 < m₀) ∨ (m₀ ≤ i.1 ∧ m₀ ≤ j.1) →
      |A 0 i j| ≤ B ∧ |A 1 i j| ≤ B := fun i j hsame ↦ by
    have h0 : ‖X i - X j‖ ^ 2 ≤ 4 * M * (R₀ + 2 + √(p : ℝ)) ^ 2 := by
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hni : ‖Zω i‖ ≤ R₀ + 1 := by
          by_cases hi1 : i.1 = 1
          · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi1']; exact hZω_1_norm
          · exact (hZω_other0_norm i hi hi1).trans (by
              have hrt : √(p : ℝ) ≤ (p : ℝ) := Real.sqrt_le_iff.mpr
                ⟨Nat.cast_nonneg p, by nlinarith only [hp_r]⟩
              have hcw_nn : 0 ≤ cw := by
                rw [show cw = mainCw p m₀ from rfl, mainCw_def]; positivity
              calc √(p : ℝ) * cw * d⁻¹ ^ 4 ≤ (p : ℝ) * cw * d⁻¹ ^ 4 := by gcongr
                _ ≤ (p : ℝ) * cw * 1 := by gcongr
                _ ≤ 1 := by nlinarith only [hcw_le]
                _ ≤ R₀ + 1 := by linarith only [hR0_pos])
        have hnj : ‖Zω j‖ ≤ R₀ + 1 := by
          by_cases hj1 : j.1 = 1
          · have hj1' : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hj1']; exact hZω_1_norm
          · exact (hZω_other0_norm j hj hj1).trans (by
              have hrt : √(p : ℝ) ≤ (p : ℝ) := Real.sqrt_le_iff.mpr
                ⟨Nat.cast_nonneg p, by nlinarith only [hp_r]⟩
              have hcw_nn : 0 ≤ cw := by
                rw [show cw = mainCw p m₀ from rfl, mainCw_def]; positivity
              calc √(p : ℝ) * cw * d⁻¹ ^ 4 ≤ (p : ℝ) * cw * d⁻¹ ^ 4 := by gcongr
                _ ≤ (p : ℝ) * cw * 1 := by gcongr
                _ ≤ 1 := by nlinarith only [hcw_le]
                _ ≤ R₀ + 1 := by linarith only [hR0_pos])
        have hnorm : ‖X i - X j‖ ≤ 2 * (R₀ + 2 + √(p : ℝ)) := by
          have hXi : X i = Zω i := mainRect_X_g0 rfl rfl ω hi
          have hXj : X j = Zω j := mainRect_X_g0 rfl rfl ω hj
          rw [hXi, hXj]
          exact (norm_sub_le _ _).trans (by linarith only [hni, hnj, Real.sqrt_nonneg (p : ℝ)])
        exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
          (by nlinarith only [hM, sq_nonneg (R₀ + 2 + √(p : ℝ))])
      · have hXi : X i = d • e₀ + √M • Zω i := mainRect_X_g1 hM_pos.le e₀ ω hi
        have hXj : X j = d • e₀ + √M • Zω j := mainRect_X_g1 hM_pos.le e₀ ω hj
        have hdiff : X i - X j = √M • (Zω i - Zω j) := by rw [hXi, hXj, smul_sub]; abel
        have hni : ‖Zω i‖ ≤ R₀ + 2 + √(p : ℝ) := hZω_g1_norm i hi
        have hnj : ‖Zω j‖ ≤ R₀ + 2 + √(p : ℝ) := hZω_g1_norm j hj
        have hnorm : ‖Zω i - Zω j‖ ≤ 2 * (R₀ + 2 + √(p : ℝ)) :=
          (norm_sub_le _ _).trans (by linarith only [hni, hnj])
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hM_pos),
          mul_pow, Real.sq_sqrt hM_pos.le]
        calc M * ‖Zω i - Zω j‖ ^ 2 ≤ M * (2 * (R₀ + 2 + √(p : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hM_pos.le
          _ = 4 * M * (R₀ + 2 + √(p : ℝ)) ^ 2 := by ring
    refine ⟨?_, ?_⟩
    · have h0_def : A 0 i j =
          laSimMatrix ((1 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
        dsimp only [A]; rw [Matrix.cons_val_zero, one_smul]
      rw [h0_def, laSimMatrix_smul_one_eq zero_lt_one, Real.log_one, mul_zero, neg_zero, zero_sub,
        mul_one, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        abs_of_nonneg (sq_nonneg _)]
      have h1 : (2 : ℝ)⁻¹ * ‖X i - X j‖ ^ 2 ≤ 2 * M * (R₀ + 2 + √(p : ℝ)) ^ 2 := by
        linarith only [h0]
      exact h1.trans (by linarith only [show 0 ≤ (p : ℝ) * Real.log M by positivity])
    · have h1_def : A 1 i j = laSimMatrix (M • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
        dsimp only [A]; rw [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h1_def, laSimMatrix_smul_one_eq hM_pos]
      have hneg : -((p : ℝ) * Real.log M) - (2 * M)⁻¹ * ‖X i - X j‖ ^ 2 =
          -((p : ℝ) * Real.log M + (2 * M)⁻¹ * ‖X i - X j‖ ^ 2) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      have hinv : (2 * M)⁻¹ ≤ 1 / 2 :=
        (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [hM])).trans_eq
          (one_div (2 : ℝ)).symm
      have h1 : (2 * M)⁻¹ * ‖X i - X j‖ ^ 2 ≤ 2 * M * (R₀ + 2 + √(p : ℝ)) ^ 2 := by
        calc (2 * M)⁻¹ * ‖X i - X j‖ ^ 2 ≤ (1 / 2 : ℝ) * (4 * M * (R₀ + 2 + √(p : ℝ)) ^ 2) :=
              mul_le_mul hinv h0 (sq_nonneg _) (by positivity)
          _ = 2 * M * (R₀ + 2 + √(p : ℝ)) ^ 2 := by ring
      linarith only [h1]
  have hqq_bd : |kmeansSDPObjective (A 0 + A 1) B_qq| ≤ 4 * B := by
    have hterm : ∀ i j : Fin (2 * m₀), |(A 0 + A 1) i j * B_qq i j| ≤
        if i.1 < 2 ∧ j.1 < 2 then B else 0 := fun i j ↦ by
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · have hB := hnorm_same i j (Or.inl ⟨by omega, by omega⟩)
        have hq_abs : |B_qq i j| ≤ 1 / 2 := by
          have hq : ∀ x : Fin (2 * m₀), x.1 < 2 → |mainQ m₀ x| = (√2)⁻¹ := fun x hx ↦ by
            rw [mainQ_apply]
            split_ifs with hx0 hx1
            · exact abs_of_nonneg (by positivity)
            · rw [abs_neg]; exact abs_of_nonneg (by positivity)
            · omega
          dsimp [B_qq, Matrix.vecMulVec_apply]
          rw [abs_mul, hq i hi, hq j hj, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
        simp only [hi, hj, and_self, ↓reduceIte, Matrix.add_apply, abs_mul]
        calc |A 0 i j + A 1 i j| * |B_qq i j| ≤ (B + B) * (1 / 2) :=
              mul_le_mul ((abs_add_le _ _).trans (add_le_add hB.1 hB.2)) hq_abs
                (abs_nonneg _) (by positivity)
          _ = B := by ring
      · have : mainQ m₀ j = 0 := by simp [mainQ_apply, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
        simp [hi, hj, B_qq, Matrix.vecMulVec_apply, this]
      · have : mainQ m₀ i = 0 := by simp [mainQ_apply, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
        simp [hi, hj, B_qq, Matrix.vecMulVec_apply, this]
      · have : mainQ m₀ i = 0 := by simp [mainQ_apply, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
        simp [hi, hj, B_qq, Matrix.vecMulVec_apply, this]
    have htri : |kmeansSDPObjective (A 0 + A 1) B_qq| ≤
        ∑ i : Fin (2 * m₀), ∑ j : Fin (2 * m₀), if i.1 < 2 ∧ j.1 < 2 then B else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j))
    refine htri.trans_eq ?_
    have hs01 := sum_pair_zero_one (by omega : 2 ≤ m₀)
    rw [hs01 _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [show ¬i.1 < 2 by omega]]
    have hinner : ∀ a : Fin (2 * m₀), a.1 < 2 →
        (∑ j : Fin (2 * m₀), if a.1 < 2 ∧ j.1 < 2 then B else 0) = 2 * B := fun a ha ↦ by
      rw [hs01 _ fun j hj ↦ by simp [show ¬j.1 < 2 by omega]]
      simp [ha]; ring
    rw [hinner _ (by norm_num), hinner _ (by norm_num)]
    ring
  have hz1_bd : |kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
      (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1)| ≤ 3 * (m₀ : ℝ) * B := by
    have hterm : ∀ i j : Fin (2 * m₀),
        |(A 0 - (2 : ℝ) • A 1) i j * clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1 i j| ≤
          if i ∈ clusterFiber (mainZ m₀) 1 ∧ j ∈ clusterFiber (mainZ m₀) 1 then
            3 * B * (m₀ : ℝ)⁻¹ else 0 := fun i j ↦ by
      simp only [clusterLiftedMatrix_apply, card_clusterFiber_mainZ, mem_clusterFiber_iff,
        mainZ_eq_one_iff]
      split_ifs with h
      · have hB := hnorm_same i j (Or.inr h)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m₀ : ℝ)⁻¹)]
        have hsub : |(A 0 - (2 : ℝ) • A 1) i j| ≤ 3 * B := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          calc |A 0 i j - 2 * A 1 i j| ≤ |A 0 i j| + 2 * |A 1 i j| := by
                simpa [abs_mul] using abs_sub (A 0 i j) (2 * A 1 i j)
            _ ≤ B + 2 * B := add_le_add hB.1 (mul_le_mul_of_nonneg_left hB.2 (by norm_num))
            _ = 3 * B := by ring
        exact mul_le_mul_of_nonneg_right hsub (by positivity)
      · simp
    have htri : |kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1)| ≤
        ∑ i : Fin (2 * m₀), ∑ j : Fin (2 * m₀),
          if i ∈ clusterFiber (mainZ m₀) 1 ∧ j ∈ clusterFiber (mainZ m₀) 1 then
            3 * B * (m₀ : ℝ)⁻¹ else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j))
    refine htri.trans_eq ?_
    have hinner : ∀ i : Fin (2 * m₀),
        (∑ j : Fin (2 * m₀),
          if i ∈ clusterFiber (mainZ m₀) 1 ∧ j ∈ clusterFiber (mainZ m₀) 1 then
            3 * B * (m₀ : ℝ)⁻¹ else 0) =
          if i ∈ clusterFiber (mainZ m₀) 1 then 3 * B else 0 := fun i ↦ by
      by_cases hi : i ∈ clusterFiber (mainZ m₀) 1
      · simp_rw [hi, true_and, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          card_clusterFiber_mainZ, nsmul_eq_mul]
        simp only [↓reduceIte]
        field_simp [hm₀_r]
      · simp [hi]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      card_clusterFiber_mainZ, nsmul_eq_mul]
    ring
  have hz0_bd : |kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)| ≤
      (m₀ : ℝ) * B := by
    have hterm : ∀ i j : Fin (2 * m₀),
        |A 1 i j * clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0 i j| ≤
          if i ∈ clusterFiber (mainZ m₀) 0 ∧ j ∈ clusterFiber (mainZ m₀) 0 then
            B * (m₀ : ℝ)⁻¹ else 0 := fun i j ↦ by
      simp only [clusterLiftedMatrix_apply, card_clusterFiber_mainZ, mem_clusterFiber_iff,
        mainZ_eq_zero_iff]
      split_ifs with h
      · have hB := hnorm_same i j (Or.inl h)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m₀ : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right hB.2 (by positivity)
      · simp
    have htri : |kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)| ≤
        ∑ i : Fin (2 * m₀), ∑ j : Fin (2 * m₀),
          if i ∈ clusterFiber (mainZ m₀) 0 ∧ j ∈ clusterFiber (mainZ m₀) 0 then
            B * (m₀ : ℝ)⁻¹ else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j))
    refine htri.trans_eq ?_
    have hinner : ∀ i : Fin (2 * m₀),
        (∑ j : Fin (2 * m₀),
          if i ∈ clusterFiber (mainZ m₀) 0 ∧ j ∈ clusterFiber (mainZ m₀) 0 then
            B * (m₀ : ℝ)⁻¹ else 0) =
          if i ∈ clusterFiber (mainZ m₀) 0 then B else 0 := fun i ↦ by
      by_cases hi : i ∈ clusterFiber (mainZ m₀) 0
      · simp_rw [hi, true_and, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          card_clusterFiber_mainZ, nsmul_eq_mul]
        simp only [↓reduceIte]
        field_simp [hm₀_r]
      · simp [hi]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      card_clusterFiber_mainZ, nsmul_eq_mul]
  have hsum_bd := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hqq_bd hz1_bd)) hz0_bd)
  refine hsum_bd.trans ?_
  have hB_nn : 0 ≤ B := by positivity
  rw [mainCDiag_def]; dsimp [B, R₀]; nlinarith only [hm₀_r, hB_nn]

lemma mainRectEvent_objective_strict {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀)
    {M d : ℝ} (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    (hd_m0 : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M)
    (hd_big : mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ≤ d)
    (hd_dom : 4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) ≤
      mainC0 p m₀ M * √(mainCEps p m₀ M) * d ^ 2)
    (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀]
    let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := ![1, M • 1]
    let X := gmmSample (mainZ m₀) μ Sigma (fun i (_ : Unit) ↦ WithLp.toLp 2 (ω i)) ()
    let A := fun m ↦ laSimMatrix (Sigma m) X
    let ε := mainCEps p m₀ M * d⁻¹ ^ 4
    kmeansSDPObjective (A 1 - A 0) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) ≤ 0 ∧
      kmeansSDPObjective (A 0 - A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) ≤ 0 ∧
      lasdpObjective A (clusterLiftedMatrix (clusterFiber (mainZ m₀))) <
        lasdpObjective A (mainPerturbZ m₀ ε) := by
  intro e₀ μ Sigma X A ε
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have h1M_pos : 0 < 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 / 16 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM).trans_eq (one_div (16 : ℝ)).symm
    linarith only [this]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  obtain ⟨hobj_01_le, hobj_01_ge⟩ := mainRect_obj01_bounds hp hm₀ hM hd1 hd_r0 hd_m0 ω hω
  have hobj_10_le := mainRect_obj10_le hp hm₀ hM ω hω
  have hcross_ge := mainRect_cross_ge hp hm₀ hM hd1 hd_r0 hd_m0 ω hω
  have hc0_pos : 0 < mainC0 p m₀ M := by
    have hm2 : 0 < (m₀ : ℝ) - 2 := by linarith only [hm₀_r]
    have hr0 : 0 < mainR0 p m₀ M := by linarith only [hR0_ge1]
    rw [mainC0_def]; positivity
  have hceps_pos : 0 < mainCEps p m₀ M :=
    lt_min (by positivity) (sq_pos_of_pos (by positivity))
  have hε_pos : 0 < ε := mul_pos hceps_pos hd_inv_pos
  have hε_le_14 : ε ≤ (4 * (m₀ : ℝ))⁻¹ :=
    (mul_le_of_le_one_right hceps_pos.le hd_inv_le1).trans (min_le_left _ _)
  have hε_14 : ε ≤ 1 / 4 := hε_le_14.trans
    (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hm₀_r])
  have hε_12 : ε ≤ 1 / 2 := by linarith only [hε_14]
  have hinter_bd := mainRect_inter_bd hp hm₀ hM hd1 hd_r0 hd_big ω hω
  have hdiag_bd := mainRect_diag_bd hp hm₀ hM hd1 hd_r0 ω hω
  let B_cross := Matrix.vecMulVec (mainE0v m₀) (mainQ m₀) +
    Matrix.vecMulVec (mainQ m₀) (mainE0v m₀)
  let B_inter := Matrix.vecMulVec (mainE0v m₀) (mainE1v m₀) +
    Matrix.vecMulVec (mainE1v m₀) (mainE0v m₀)
  let B_qq := Matrix.vecMulVec (mainQ m₀) (mainQ m₀)
  have hdiff := lasdpObjective_mainPerturbZ_sub_eq hε_pos.le hε_12 A
  dsimp only at hdiff
  have hlead : (1 / 2 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 ≤
      (√(1 / 2 - ε) * √ε) * kmeansSDPObjective (A 0 - A 1) B_cross := by
    have hsqrt_12 : 1 / 2 ≤ √(1 / 2 - ε) := Real.le_sqrt_of_sq_le (by linarith only [hε_14])
    have hrt : √ε = √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by
      rw [Real.sqrt_mul hceps_pos.le, show d⁻¹ ^ 4 = (d⁻¹ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hrt]
    have h2 : (1 / 2 : ℝ) * (√(mainCEps p m₀ M) * d⁻¹ ^ 2) ≤
        √(1 / 2 - ε) * (√(mainCEps p m₀ M) * d⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_right hsqrt_12 (by positivity)
    calc (1 / 2 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2
        = ((1 / 2 : ℝ) * (√(mainCEps p m₀ M) * d⁻¹ ^ 2)) * mainC0 p m₀ M := by ring
      _ ≤ (√(1 / 2 - ε) * (√(mainCEps p m₀ M) * d⁻¹ ^ 2)) *
            kmeansSDPObjective (A 0 - A 1) B_cross :=
          mul_le_mul h2 hcross_ge hc0_pos.le (by positivity)
  have hinter_le : ε * |kmeansSDPObjective (A 0) B_inter| ≤
      (1 / 8 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by
    have hce : mainCEps p m₀ M ≤ (mainC0 p m₀ M / (32 * (m₀ : ℝ))) ^ 2 := min_le_right _ _
    have hrt : 4 * (m₀ : ℝ) * mainCEps p m₀ M ≤
        (1 / 8 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) := by
      have hsqrt_le : √(mainCEps p m₀ M) ≤ mainC0 p m₀ M / (32 * (m₀ : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hce⟩
      have hsq_rt : √(mainCEps p m₀ M) * √(mainCEps p m₀ M) = mainCEps p m₀ M :=
        Real.mul_self_sqrt hceps_pos.le
      calc 4 * (m₀ : ℝ) * mainCEps p m₀ M
          = 4 * (m₀ : ℝ) * (√(mainCEps p m₀ M) * √(mainCEps p m₀ M)) := by rw [hsq_rt]
        _ ≤ 4 * (m₀ : ℝ) * ((mainC0 p m₀ M / (32 * (m₀ : ℝ))) * √(mainCEps p m₀ M)) := by gcongr
        _ = (1 / 8 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) := by field_simp [hm₀_r]; ring
    calc ε * |kmeansSDPObjective (A 0) B_inter|
        ≤ (mainCEps p m₀ M * d⁻¹ ^ 4) * (4 * (m₀ : ℝ) * d ^ 2) :=
          mul_le_mul_of_nonneg_left hinter_bd hε_pos.le
      _ = (4 * (m₀ : ℝ) * mainCEps p m₀ M) * d⁻¹ ^ 2 := by field_simp [hd_pos.ne']
      _ ≤ ((1 / 8 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M)) * d⁻¹ ^ 2 := by gcongr
      _ = (1 / 8 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by ring
  have hrest_bd : -(1 / 2 : ℝ) * kmeansSDPObjective (A 1 - A 0)
        (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) +
      ε * |kmeansSDPObjective (A 0 + A 1) B_qq +
        kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
        kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)| ≤
      (7 / 2 : ℝ) * (1 - M⁻¹) * R₀ * d⁻¹ ^ 4 +
        mainCDiag p m₀ M * mainCEps p m₀ M * d⁻¹ ^ 4 := by
    have h1 : -(1 / 2 : ℝ) * kmeansSDPObjective (A 1 - A 0)
        (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) ≤
        (7 / 2 : ℝ) * (1 - M⁻¹) * R₀ * d⁻¹ ^ 4 := by linarith only [hobj_01_ge]
    have h2 : ε * |kmeansSDPObjective (A 0 + A 1) B_qq +
          kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
            (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
          kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)| ≤
        mainCDiag p m₀ M * mainCEps p m₀ M * d⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_left hdiag_bd hε_pos.le).trans_eq ?_
      dsimp [ε]; ring
    linarith only [h1, h2]
  have hdom' : (7 / 2 : ℝ) * (1 - M⁻¹) * R₀ * d⁻¹ ^ 4 +
      mainCDiag p m₀ M * mainCEps p m₀ M * d⁻¹ ^ 4 ≤
      (1 / 4 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hd_dom (by positivity : 0 ≤ d⁻¹ ^ 4 / 4)
    calc (7 / 2 : ℝ) * (1 - M⁻¹) * R₀ * d⁻¹ ^ 4 +
          mainCDiag p m₀ M * mainCEps p m₀ M * d⁻¹ ^ 4
        = 4 * (7 / 2 * (1 - M⁻¹) * R₀ + mainCDiag p m₀ M * mainCEps p m₀ M) * (d⁻¹ ^ 4 / 4) := by
          ring
      _ ≤ mainC0 p m₀ M * √(mainCEps p m₀ M) * d ^ 2 * (d⁻¹ ^ 4 / 4) := hmul
      _ = (1 / 4 : ℝ) * mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by
          field_simp [hd_pos.ne']
  have hmargin : 0 < mainC0 p m₀ M * √(mainCEps p m₀ M) * d⁻¹ ^ 2 := by positivity
  have hneg1 : -(ε * |kmeansSDPObjective (A 0) B_inter|) ≤
      ε * kmeansSDPObjective (A 0) B_inter := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (kmeansSDPObjective (A 0) B_inter)) hε_pos.le
    linarith only [this]
  have hneg2 : -(ε * |kmeansSDPObjective (A 0 + A 1) B_qq +
        kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
        kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)|) ≤
      ε * (kmeansSDPObjective (A 0 + A 1) B_qq +
        kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
        kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0)) := by
    have h := mul_le_mul_of_nonneg_left (neg_abs_le
      (kmeansSDPObjective (A 0 + A 1) B_qq +
        kmeansSDPObjective (A 0 - (2 : ℝ) • A 1)
          (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) -
        kmeansSDPObjective (A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0))) hε_pos.le
    linarith only [h]
  have hmain_pos : 0 < lasdpObjective A (mainPerturbZ m₀ ε) -
      lasdpObjective A (clusterLiftedMatrix (clusterFiber (mainZ m₀))) := by
    rw [hdiff]
    linarith only [hlead, hinter_le, hrest_bd, hdom', hmargin, hneg1, hneg2]
  exact ⟨hobj_01_le, hobj_10_le, sub_pos.mp hmain_pos⟩

end MainEventSuperiority

end Papers.arxiv_2209_15097

end
