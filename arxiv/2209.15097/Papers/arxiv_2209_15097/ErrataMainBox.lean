module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataMainPerturbation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Box Objective Estimates for Unbounded-`δ` `thm:main_thm` Counterexample

Norm bounds, swap inner product bounds (`obj01`, `obj10`), and cross-term lower bound (`B_cross`)
on the rectangular box `mainRectSets`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592),
  and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section MainBoxEstimates

lemma two_le_log_of_sixteen_le {M : ℝ} (hM : 16 ≤ M) : 2 ≤ Real.log M := by
  have h2 : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have := Real.exp_one_lt_d9
    nlinarith only [this, Real.exp_pos 1]
  exact (Real.log_exp 2).symm ▸ Real.log_le_log (Real.exp_pos 2) (h2.trans (by linarith only [hM]))

lemma one_le_mainR0 {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M : ℝ} (hM : 16 ≤ M) :
    1 ≤ mainR0 p m₀ M ∧
      (mainR0 p m₀ M) ^ 2 =
        (m₀ : ℝ) ^ 2 * (p : ℝ) * Real.log M / ((1 - M⁻¹) * ((m₀ : ℝ) - 1)) := by
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have h1M_pos : 0 < 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 / 16 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM).trans_eq (one_div (16 : ℝ)).symm
    linarith only [this]
  have hlogM_pos : 2 ≤ Real.log M := two_le_log_of_sixteen_le hM
  have hsq : (mainR0 p m₀ M) ^ 2 =
      (m₀ : ℝ) ^ 2 * (p : ℝ) * Real.log M / ((1 - M⁻¹) * ((m₀ : ℝ) - 1)) :=
    Real.sq_sqrt (div_nonneg (by positivity) (mul_nonneg h1M_pos.le (by linarith only [hm₀_r])))
  refine ⟨Real.le_sqrt_of_sq_le ?_, hsq⟩
  rw [one_pow, le_div_iff₀ (by nlinarith only [h1M_pos, hm₀_r]), one_mul]
  have hM1 : 1 - M⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by linarith only [hM]))
  have h1 : (1 - M⁻¹) * ((m₀ : ℝ) - 1) ≤ (m₀ : ℝ) := by nlinarith only [h1M_pos, hM1, hm₀_r]
  have hm2 : (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2 * (p : ℝ) := by nlinarith only [hm₀_r, hp_r]
  nlinarith only [h1, hm2, hlogM_pos, hm₀_r]

lemma mainRect_coord_bounds {p m₀ : ℕ} (hp : 0 < p) (hm₀ : 2 ≤ m₀) {M d : ℝ}
    {ω : Fin (2 * m₀) → Fin p → ℝ} (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    (mainR0 p m₀ M - 3 * d⁻¹ ^ 4 ≤ ω ⟨1, by omega⟩ ⟨0, hp⟩ ∧
        ω ⟨1, by omega⟩ ⟨0, hp⟩ ≤ mainR0 p m₀ M - 2 * d⁻¹ ^ 4) ∧
      (∀ (i : Fin (2 * m₀)) (r : Fin p), i.1 < m₀ → ¬ (i.1 = 1 ∧ r.1 = 0) →
        |ω i r| ≤ mainCw p m₀ * d⁻¹ ^ 4) ∧
      (mainR0 p m₀ M + 1 ≤ ω ⟨m₀, by omega⟩ ⟨0, hp⟩ ∧
        ω ⟨m₀, by omega⟩ ⟨0, hp⟩ ≤ mainR0 p m₀ M + 2) ∧
      (∀ (i : Fin (2 * m₀)) (r : Fin p), m₀ ≤ i.1 → ¬ (i.1 = m₀ ∧ r.1 = 0) →
        |ω i r| ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hω ⟨1, by omega⟩ ⟨0, hp⟩
    simp only [mainRectSets_apply, and_self, ↓reduceIte] at h
    exact Set.mem_Icc.mp h
  · intro i r hi hne
    have h := hω i r
    simp only [mainRectSets_apply, hne, ↓reduceIte, hi] at h
    exact abs_le.mpr ⟨by linarith only [(Set.mem_Icc.mp h).1], (Set.mem_Icc.mp h).2⟩
  · suffices ω ⟨m₀, by omega⟩ ⟨0, hp⟩ ∈ Set.Icc (mainR0 p m₀ M + 1) (mainR0 p m₀ M + 2) from
      Set.mem_Icc.mp this
    have h := hω ⟨m₀, by omega⟩ ⟨0, hp⟩
    have hne1 : m₀ ≠ 1 := by omega
    simpa [mainRectSets_apply, hne1] using h
  · intro i r hi hne
    have h := hω i r
    have h1 : ¬ (i.1 = 1 ∧ r.1 = 0) := fun ⟨h0, _⟩ ↦ by omega
    have h2 : ¬ i.1 < m₀ := by omega
    simp only [mainRectSets_apply, h1, h2, hne, ↓reduceIte] at h
    exact abs_le.mpr (Set.mem_Icc.mp h)

lemma mainRect_norm_bounds {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    {ω : Fin (2 * m₀) → Fin p → ℝ} (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
    ‖Zω ⟨1, by omega⟩‖ ≤ mainR0 p m₀ M + 1 ∧
      (∀ i : Fin (2 * m₀), i.1 < m₀ → i.1 ≠ 1 → ‖Zω i‖ ≤ √(p : ℝ) * mainCw p m₀ * d⁻¹ ^ 4) ∧
      (∀ i : Fin (2 * m₀), m₀ ≤ i.1 → ‖Zω i‖ ≤ mainR0 p m₀ M + 2 + √(p : ℝ)) := by
  intro Zω
  have hp_pos : 0 < p := by omega
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have hcw_pos : 0 < mainCw p m₀ := by rw [mainCw_def]; positivity
  have hcw_le : (p : ℝ) * mainCw p m₀ ≤ 1 := by
    rw [mainCw_def, mul_inv_le_iff₀ (by positivity)]
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  have hR0_pos : 0 < mainR0 p m₀ M := by linarith only [hR0_ge1]
  obtain ⟨hZω_10, hZω_g0, hZω_m0, hZω_g1⟩ := mainRect_coord_bounds hp_pos (by omega) hω
  refine ⟨?_, ?_, ?_⟩
  · have hw_sq : ‖Zω ⟨1, by omega⟩‖ ^ 2 ≤ (mainR0 p m₀ M) ^ 2 + 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h10_sq : (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 ≤ (mainR0 p m₀ M) ^ 2 := by
        have hlo : 0 ≤ ω ⟨1, by omega⟩ ⟨0, hp_pos⟩ := by
          nlinarith only [hZω_10.1, hd_r0, hcw_pos, hd_inv_pos, hR0_pos]
        have hhi : ω ⟨1, by omega⟩ ⟨0, hp_pos⟩ ≤ mainR0 p m₀ M := by
          linarith only [hZω_10.2, hd_inv_pos]
        nlinarith only [hlo, hhi]
      have hrest : ∀ r : Fin p, r ≠ ⟨0, hp_pos⟩ →
          (ω ⟨1, by omega⟩ r) ^ 2 ≤ (mainCw p m₀ * d⁻¹ ^ 4) ^ 2 := fun r hr ↦ by
        have habs := hZω_g0 ⟨1, by omega⟩ r (by dsimp only; omega) fun ⟨_, hr0⟩ ↦
          hr (Fin.ext (by simpa using hr0))
        rw [← sq_abs (ω ⟨1, by omega⟩ r)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ r : Fin p, (ω ⟨1, by omega⟩ r) ^ 2
          = (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 +
              ∑ r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (ω ⟨1, by omega⟩ r) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p))]
        _ ≤ (mainR0 p m₀ M) ^ 2 +
              ∑ _r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (mainCw p m₀ * d⁻¹ ^ 4) ^ 2 :=
            add_le_add h10_sq (Finset.sum_le_sum fun r hr ↦ hrest r (Finset.ne_of_mem_erase hr))
        _ ≤ (mainR0 p m₀ M) ^ 2 + (p : ℝ) * (mainCw p m₀ * d⁻¹ ^ 4) ^ 2 := by
            gcongr; simp only [Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (sq_nonneg _)
        _ ≤ (mainR0 p m₀ M) ^ 2 + 1 := by
            have hc : mainCw p m₀ * d⁻¹ ^ 4 ≤ mainCw p m₀ :=
              mul_le_of_le_one_right hcw_pos.le hd_inv_le1
            have hpc : (p : ℝ) * (mainCw p m₀ * d⁻¹ ^ 4) ≤ 1 := by
              nlinarith only [hc, hcw_le, hp_r]
            have hcw1 : mainCw p m₀ * d⁻¹ ^ 4 ≤ 1 := by
              nlinarith only [hcw_le, hc, hp_r, hcw_pos, hd_inv_pos]
            have hsq : (p : ℝ) * (mainCw p m₀ * d⁻¹ ^ 4) ^ 2 ≤ 1 := by
              rw [sq, ← mul_assoc]
              exact (mul_le_mul hpc hcw1 (by positivity) zero_le_one).trans_eq (one_mul 1)
            linarith only [hsq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (hw_sq.trans (by nlinarith only [hR0_ge1]))
  · intro i hi hne
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have hsum : ∑ r : Fin p, (ω i r) ^ 2 ≤ ∑ _r : Fin p, (mainCw p m₀ * d⁻¹ ^ 4) ^ 2 :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [← sq_abs (ω i r)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZω_g0 i r hi fun ⟨hi1, _⟩ ↦ hne hi1) 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      ← mul_assoc] using hsum
  · intro i hi
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have h0 : (ω i ⟨0, hp_pos⟩) ^ 2 ≤ (mainR0 p m₀ M + 2) ^ 2 := by
      by_cases him : i.1 = m₀
      · have hmem : i = ⟨m₀, by omega⟩ := Fin.ext him
        rw [hmem, ← sq_abs (ω ⟨m₀, by omega⟩ ⟨0, hp_pos⟩)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith only [hZω_m0.1, hR0_pos], hZω_m0.2⟩) 2
      · rw [← sq_abs (ω i ⟨0, hp_pos⟩)]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (hZω_g1 i ⟨0, hp_pos⟩ hi fun ⟨h, _⟩ ↦ him h) 2).trans
          (by nlinarith only [hR0_pos])
    have hrest : ∑ r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (ω i r) ^ 2 ≤ (p : ℝ) := by
      have h1 : ∑ r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (ω i r) ^ 2 ≤
          ∑ _r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [← sq_abs (ω i r)]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (hZω_g1 i r hi fun ⟨_, hr0⟩ ↦ Finset.ne_of_mem_erase hr (Fin.ext (by simpa using hr0)))
          2).trans_eq (one_pow 2)
      refine h1.trans ?_
      simp only [Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le p 1
    calc ∑ r : Fin p, (ω i r) ^ 2
        = (ω i ⟨0, hp_pos⟩) ^ 2 +
            ∑ r ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), (ω i r) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p))]
      _ ≤ (mainR0 p m₀ M + 2) ^ 2 + (p : ℝ) := add_le_add h0 hrest
      _ ≤ (mainR0 p m₀ M + 2 + √(p : ℝ)) ^ 2 := by
          rw [add_sq (mainR0 p m₀ M + 2) √(p : ℝ), Real.sq_sqrt (Nat.cast_nonneg p)]
          linarith only [show 0 ≤ 2 * (mainR0 p m₀ M + 2) * √(p : ℝ) by positivity]

lemma mainRect_X_g0 {p m₀ : ℕ} {μ : Fin 2 → EuclideanSpace ℝ (Fin p)}
    {Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ} (hμ0 : μ 0 = 0) (hS0 : Sigma 0 = 1)
    (ω : Fin (2 * m₀) → Fin p → ℝ) {i : Fin (2 * m₀)} (hi : i.1 < m₀) :
    gmmSample (mainZ m₀) μ Sigma (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) () i =
      WithLp.toLp 2 (ω i) := by
  simp [gmmSample_apply, (mainZ_eq_zero_iff i).mpr hi, hμ0, hS0]

lemma mainRect_X_g1 {p m₀ : ℕ} {M d : ℝ} (hM : 0 ≤ M)
    (e₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin (2 * m₀) → Fin p → ℝ)
    {i : Fin (2 * m₀)} (hi : m₀ ≤ i.1) :
    gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
        (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) () i =
      d • e₀ + √M • WithLp.toLp 2 (ω i) := by
  have hsm : (√M • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (WithLp.toLp 2 (ω i)) =
      √M • WithLp.toLp 2 (ω i) := by ext r; simp
  simp only [gmmSample_apply, (mainZ_eq_one_iff i).mpr hi, Matrix.cons_val_one,
    Matrix.cons_val_zero, cfcSqrt_smul_one_ec hM, hsm]

lemma mainRect_A_g0_diff {p m₀ : ℕ} {M d : ℝ} (hM : 0 < M)
    (e₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin (2 * m₀) → Fin p → ℝ)
    {i j : Fin (2 * m₀)} (hi : i.1 < m₀) (hj : j.1 < m₀) :
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun r (_ : Unit) ↦ WithLp.toLp 2 (ω r)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun r ↦ WithLp.toLp 2 (ω r)
    A 1 i j - A 0 i j =
      -(p : ℝ) * Real.log M + (1 / 2 : ℝ) * (1 - M⁻¹) * ‖Zω i - Zω j‖ ^ 2 := by
  intro X A Zω
  have hXi : X i = Zω i := mainRect_X_g0 rfl rfl ω hi
  have hXj : X j = Zω j := mainRect_X_g0 rfl rfl ω hj
  have h0 : A 0 i j = -(1 / 2 : ℝ) * ‖Zω i - Zω j‖ ^ 2 := by
    have h0_def : A 0 i j =
        laSimMatrix ((1 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
      dsimp only [A]; rw [Matrix.cons_val_zero, one_smul]
    rw [h0_def, laSimMatrix_smul_one_eq zero_lt_one, Real.log_one, mul_zero, neg_zero, zero_sub,
      hXi, hXj]
    ring
  have h1 : A 1 i j = -((p : ℝ) * Real.log M) - (2 * M)⁻¹ * ‖Zω i - Zω j‖ ^ 2 := by
    have h1_def : A 1 i j = laSimMatrix (M • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
      dsimp only [A]; rw [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h1_def, laSimMatrix_smul_one_eq hM, hXi, hXj]
  rw [h0, h1]; ring

lemma mainRect_obj01_bounds {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    (hd_m0 : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M)
    (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    kmeansSDPObjective (A 1 - A 0) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) ≤ 0 ∧
      -(7 : ℝ) * (1 - M⁻¹) * mainR0 p m₀ M * d⁻¹ ^ 4 ≤
        kmeansSDPObjective (A 1 - A 0) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) := by
  intro e₀ X A
  have hp_pos : 0 < p := by omega
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM_pos : 0 < M := by linarith only [hM]
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have h1M_pos : 0 < 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 / 16 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM).trans_eq (one_div (16 : ℝ)).symm
    linarith only [this]
  obtain ⟨hR0_ge1, hR0_sq⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  let cw := mainCw p m₀
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  have hcw_pos : 0 < cw := by rw [show cw = mainCw p m₀ from rfl, mainCw_def]; positivity
  have hcw_le : (p : ℝ) * cw ≤ 1 := by
    rw [show cw = mainCw p m₀ from rfl, mainCw_def, mul_inv_le_iff₀ (by positivity)]
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hZω_10, hZω_g0, _, _⟩ := mainRect_coord_bounds hp_pos (by omega) hω
  let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
  let X1 : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ if i.1 = 1 then (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) • e₀ else 0
  let W : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ Zω i - X1 i
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hW_norm : ∀ i : Fin (2 * m₀), i.1 < m₀ → ‖W i‖ ≤ √(p : ℝ) * cw * d⁻¹ ^ 4 := fun i hi ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ r : Fin p, ((W i).ofLp r) ^ 2 ≤ ∑ _r : Fin p, (cw * d⁻¹ ^ 4) ^ 2 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases h10 : i.1 = 1 ∧ r.1 = 0
      · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h10.1
        have hr0 : r = ⟨0, hp_pos⟩ := Fin.ext h10.2
        have hw0 : (W i).ofLp r = 0 := by
          rw [hi1, hr0]; simp [W, X1, Zω, e₀, EuclideanSpace.single]
        rw [hw0, sq, mul_zero]; positivity
      · have hx0 : (X1 i).ofLp r = 0 := by
          dsimp [X1, e₀]
          by_cases hi1 : i.1 = 1
          · have hr0 : r ≠ ⟨0, hp_pos⟩ := fun h ↦ h10 ⟨hi1, congrArg Fin.val h⟩
            simp [hi1, EuclideanSpace.single, hr0]
          · simp [hi1]
        have hw_eq : (W i).ofLp r = ω i r := by simp [W, Zω, hx0]
        rw [hw_eq, ← sq_abs (ω i r)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZω_g0 i r hi h10) 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      ← mul_assoc, Real.sq_sqrt (Nat.cast_nonneg p)] using hsum
  have hX1_norm : ∀ i : Fin (2 * m₀), ‖X1 i‖ ≤ R₀ := fun i ↦ by
    dsimp [X1]; split_ifs
    · rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg]
      · exact hZω_10.2.trans (by linarith only [hd_inv_pos])
      · nlinarith only [hZω_10.1, hd_r0, hcw_pos, hd_inv_pos, hR0_pos]
    · simp only [norm_zero]; exact hR0_pos.le
  have hX1_sum : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
      ‖X1 i - X1 j‖ ^ 2 = 2 * ((m₀ : ℝ) - 1) * (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 := by
    let j1 : Fin (2 * m₀) := ⟨1, by omega⟩
    have hj1 : j1 ∈ clusterFiber (mainZ m₀) 0 := (mem_clusterFiber_iff _ _ _).mpr
      ((mainZ_eq_zero_iff j1).mpr (by dsimp [j1]; omega))
    have hsingle : ∀ i ∈ clusterFiber (mainZ m₀) 0, i ≠ j1 →
        ‖X1 i - X1 j1‖ ^ 2 = (ω j1 ⟨0, hp_pos⟩) ^ 2 := fun i _ hne ↦ by
      have hi1 : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
      simp [X1, j1, hi1, norm_neg, norm_smul, he0_norm, Real.norm_eq_abs, sq_abs]
    rw [← Finset.add_sum_erase _ _ hj1]
    have hfirst : ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖X1 j1 - X1 j‖ ^ 2 =
        ((m₀ : ℝ) - 1) * (ω j1 ⟨0, hp_pos⟩) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hj1, sub_self, norm_zero, sq, zero_mul, zero_add]
      have hcongr : ∑ j ∈ (clusterFiber (mainZ m₀) 0).erase j1, ‖X1 j1 - X1 j‖ ^ 2 =
          ∑ _j ∈ (clusterFiber (mainZ m₀) 0).erase j1, (ω j1 ⟨0, hp_pos⟩) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [norm_sub_rev]
          exact hsingle j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hj1, card_clusterFiber_mainZ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m₀), Nat.cast_one]
    have hsecond : ∑ i ∈ (clusterFiber (mainZ m₀) 0).erase j1,
        ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖X1 i - X1 j‖ ^ 2 =
        ((m₀ : ℝ) - 1) * (ω j1 ⟨0, hp_pos⟩) ^ 2 := by
      have hcongr : ∑ i ∈ (clusterFiber (mainZ m₀) 0).erase j1,
          ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖X1 i - X1 j‖ ^ 2 =
          ∑ _i ∈ (clusterFiber (mainZ m₀) 0).erase j1, (ω j1 ⟨0, hp_pos⟩) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi1 : i.1 ≠ 1 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
          rw [Finset.sum_eq_single j1 (fun j _ hj ↦ by
            have hj1' : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
            simp [X1, hi1, hj1']) (fun h ↦ absurd hj1 h)]
          exact hsingle i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hj1, card_clusterFiber_mainZ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m₀), Nat.cast_one]
    rw [hfirst, hsecond]; ring
  have herr_sum : |∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
      (‖Zω i - Zω j‖ ^ 2 - ‖X1 i - X1 j‖ ^ 2)| ≤
      8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 +
        4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 := by
    have hterm : ∀ i ∈ clusterFiber (mainZ m₀) 0, ∀ j ∈ clusterFiber (mainZ m₀) 0,
        |‖Zω i - Zω j‖ ^ 2 - ‖X1 i - X1 j‖ ^ 2| ≤
          8 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 + 4 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 :=
      fun i hi j hj ↦ by
        have hi0 : i.1 < m₀ := (mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi)
        have hj0 : j.1 < m₀ := (mainZ_eq_zero_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj)
        have hsplit : Zω i - Zω j = (X1 i - X1 j) + (W i - W j) := by simp [W]; abel
        rw [hsplit, norm_add_sq_real, add_assoc, add_sub_cancel_left]
        have hXij : ‖X1 i - X1 j‖ ≤ 2 * R₀ :=
          (norm_sub_le _ _).trans (by linarith only [hX1_norm i, hX1_norm j])
        have hWij : ‖W i - W j‖ ≤ 2 * √(p : ℝ) * cw * d⁻¹ ^ 4 :=
          (norm_sub_le _ _).trans (by linarith only [hW_norm i hi0, hW_norm j hj0])
        have h1 : |2 * ⟪X1 i - X1 j, W i - W j⟫| ≤ 8 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 := by
          rw [abs_mul, abs_two]
          calc 2 * |⟪X1 i - X1 j, W i - W j⟫|
              ≤ 2 * (‖X1 i - X1 j‖ * ‖W i - W j‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ ≤ 2 * (2 * R₀ * (2 * √(p : ℝ) * cw * d⁻¹ ^ 4)) := by gcongr
            _ = _ := by ring
        have h2 : ‖W i - W j‖ ^ 2 ≤ 4 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 := by
          calc ‖W i - W j‖ ^ 2 ≤ (2 * √(p : ℝ) * cw * d⁻¹ ^ 4) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hWij 2
            _ = 4 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
        exact (abs_add_le _ _).trans
          (add_le_add h1 (by rw [abs_of_nonneg (sq_nonneg _)]; exact h2))
    have htri : |∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
        (‖Zω i - Zω j‖ ^ 2 - ‖X1 i - X1 j‖ ^ 2)| ≤
        ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (8 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 + 4 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ hterm i hi j hj))
    refine htri.trans_eq ?_
    simp [Finset.sum_const, card_clusterFiber_mainZ, nsmul_eq_mul]; ring
  have heq : kmeansSDPObjective (A 1 - A 0) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) =
      -((m₀ : ℝ) * (p : ℝ) * Real.log M) +
        (1 - M⁻¹) / (2 * (m₀ : ℝ)) *
          ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 := by
    rw [kmeansSDPObjective_apply]
    simp_rw [clusterLiftedMatrix_apply, mem_clusterFiber_iff, mainZ_eq_zero_iff,
      card_clusterFiber_mainZ]
    have hrow_eq : ∀ i : Fin (2 * m₀),
        ∑ j : Fin (2 * m₀), (A 1 - A 0) i j *
          (if i.1 < m₀ ∧ j.1 < m₀ then (m₀ : ℝ)⁻¹ else 0) =
        if i ∈ clusterFiber (mainZ m₀) 0 then
          (m₀ : ℝ)⁻¹ * ∑ j ∈ clusterFiber (mainZ m₀) 0, (A 1 i j - A 0 i j) else 0 := fun i ↦ by
      by_cases hi : i.1 < m₀
      · have hi' : i ∈ clusterFiber (mainZ m₀) 0 :=
          (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff i).mpr hi)
        simp only [hi, hi', true_and, ↓reduceIte, mul_ite, mul_zero, Matrix.sub_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ (by
          by_cases hj : j.1 < m₀ <;> simp [mem_clusterFiber_iff, mainZ_eq_zero_iff, hj, mul_comm] :
          (if j.1 < m₀ then (A 1 i j - A 0 i j) * (m₀ : ℝ)⁻¹ else 0) =
            if j ∈ clusterFiber (mainZ m₀) 0 then (m₀ : ℝ)⁻¹ * (A 1 i j - A 0 i j) else 0),
          Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      · have hi' : i ∉ clusterFiber (mainZ m₀) 0 := fun h ↦
          hi ((mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp h))
        simp [hi, hi']
    simp_rw [hrow_eq, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    have hcongr : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (A 1 i j - A 0 i j) =
        ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (-(p : ℝ) * Real.log M + (1 / 2 : ℝ) * (1 - M⁻¹) * ‖Zω i - Zω j‖ ^ 2) :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        mainRect_A_g0_diff hM_pos e₀ ω
          ((mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi))
          ((mainZ_eq_zero_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj))
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_clusterFiber_mainZ,
      ← Finset.mul_sum]
    field_simp [hm₀_r]
  have hM_sub : M - 1 ≠ 0 := by linarith only [hM]
  have hR0_cancel : (1 - M⁻¹) / (2 * (m₀ : ℝ)) * (2 * ((m₀ : ℝ) - 1) * R₀ ^ 2) =
      (m₀ : ℝ) * (p : ℝ) * Real.log M := by
    rw [hR0_sq, show 1 - M⁻¹ = (M - 1) / M by field_simp [hM_pos.ne']]
    field_simp [hm₀_r, hM_pos.ne', hM_sub, (by linarith only [hm₀_r] : (m₀ : ℝ) - 1 ≠ 0)]
  have herr_upper : 8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 +
      4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 ≤ 2 * R₀ * d⁻¹ ^ 4 := by
    have h1 : 8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 ≤ R₀ * d⁻¹ ^ 4 := by
      have hrt_le : 8 * √(p : ℝ) ≤ (p : ℝ) := by
        have hsq : (8 * √(p : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          nlinarith only [hp_r]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have h8_le : 8 * (m₀ : ℝ) ^ 2 * √(p : ℝ) * cw ≤ 1 := by
        calc 8 * (m₀ : ℝ) ^ 2 * √(p : ℝ) * cw
            = (m₀ : ℝ) ^ 2 * (8 * √(p : ℝ)) * cw := by ring
          _ ≤ (m₀ : ℝ) ^ 2 * (p : ℝ) * cw := by gcongr
          _ ≤ 4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw := by
              nlinarith only [show 0 ≤ (m₀ : ℝ) ^ 2 * (p : ℝ) * cw by positivity]
          _ = 1 := by
              rw [show cw = mainCw p m₀ from rfl, mainCw_def]
              exact mul_inv_cancel₀ (by positivity)
      calc 8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4
          = (R₀ * d⁻¹ ^ 4) * (8 * (m₀ : ℝ) ^ 2 * √(p : ℝ) * cw) := by ring
        _ ≤ (R₀ * d⁻¹ ^ 4) * 1 := by gcongr
        _ = R₀ * d⁻¹ ^ 4 := mul_one _
    have h2 : 4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2 ≤ R₀ * d⁻¹ ^ 4 := by
      have hm2p : 1 ≤ 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) := by nlinarith only [hm₀_r, hp_r]
      have hd_le_R0 : d⁻¹ ^ 4 ≤ R₀ := by nlinarith only [hd_m0, hm2p, hd_inv_pos]
      have hcw_le1 : cw ≤ 1 := by
        rw [show cw = mainCw p m₀ from rfl, mainCw_def, inv_le_one_iff₀]; right
        have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
        nlinarith only [hp_r, hm2]
      have hcw_prod : 4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 = cw := by
        rw [show cw = mainCw p m₀ from rfl, mainCw_def]
        field_simp [(by positivity : 4 * (m₀ : ℝ) ^ 2 * (p : ℝ) ≠ 0)]
      rw [hcw_prod, sq]
      calc cw * (d⁻¹ ^ 4 * d⁻¹ ^ 4) = (cw * d⁻¹ ^ 4) * d⁻¹ ^ 4 := by ring
        _ ≤ (1 * R₀) * d⁻¹ ^ 4 :=
            mul_le_mul (mul_le_mul hcw_le1 hd_le_R0 hd_inv_pos.le zero_le_one) le_rfl
              hd_inv_pos.le (by positivity)
        _ = R₀ * d⁻¹ ^ 4 := by ring
    linarith only [h1, h2]
  have hR0d_pos : 0 < R₀ * d⁻¹ ^ 4 := mul_pos hR0_pos hd_inv_pos
  have hm4_r : 4 ≤ 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) := by nlinarith only [hm₀_r, hp_r]
  have hd4_le_R0 : 4 * d⁻¹ ^ 4 ≤ R₀ := by nlinarith only [hd_m0, hm4_r, hd_inv_pos]
  refine ⟨?_, ?_⟩
  · have hsq_upper : (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 ≤ R₀ ^ 2 - 3 * R₀ * d⁻¹ ^ 4 := by
      have h1 : (R₀ - 2 * d⁻¹ ^ 4) ^ 2 = R₀ ^ 2 - 4 * R₀ * d⁻¹ ^ 4 + 4 * (d⁻¹ ^ 4) ^ 2 := by ring
      have h2 : 4 * (d⁻¹ ^ 4) ^ 2 ≤ R₀ * d⁻¹ ^ 4 := by
        rw [sq]; nlinarith only [hd4_le_R0, hd_inv_pos]
      have h3 : (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 ≤ (R₀ - 2 * d⁻¹ ^ 4) ^ 2 := by
        have hlo : 0 ≤ ω ⟨1, by omega⟩ ⟨0, hp_pos⟩ := by
          nlinarith only [hZω_10.1, hd_r0, hcw_pos, hd_inv_pos, hR0_pos]
        exact pow_le_pow_left₀ hlo hZω_10.2 2
      linarith only [h1, h2, h3]
    have hsum_le : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
        ‖Zω i - Zω j‖ ^ 2 ≤ 2 * ((m₀ : ℝ) - 1) * R₀ ^ 2 := by
      have hdiff := (abs_le.mp herr_sum).2
      simp_rw [Finset.sum_sub_distrib] at hdiff
      have h1 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          ‖Zω i - Zω j‖ ^ 2 ≤
          2 * ((m₀ : ℝ) - 1) * (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 +
            (8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 +
              4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2) := by
        linarith only [hdiff, hX1_sum]
      have h2 : 2 * ((m₀ : ℝ) - 1) * (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 ≤
          2 * ((m₀ : ℝ) - 1) * R₀ ^ 2 - 6 * ((m₀ : ℝ) - 1) * R₀ * d⁻¹ ^ 4 := by
        nlinarith only [hsq_upper, hm₀_r]
      have h3 : 2 * R₀ * d⁻¹ ^ 4 ≤ 6 * ((m₀ : ℝ) - 1) * R₀ * d⁻¹ ^ 4 := by
        nlinarith only [hm₀_r, hR0d_pos]
      linarith only [h1, h2, herr_upper, h3]
    rw [heq]
    nlinarith only [hR0_cancel, mul_le_mul_of_nonneg_left hsum_le (by positivity :
      0 ≤ (1 - M⁻¹) / (2 * (m₀ : ℝ)))]
  · have hsq_lower : R₀ ^ 2 - 6 * R₀ * d⁻¹ ^ 4 ≤ (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 := by
      have hlo : 0 ≤ R₀ - 3 * d⁻¹ ^ 4 := by
        nlinarith only [hd_r0, hcw_pos, hd_inv_pos, hR0_pos]
      calc R₀ ^ 2 - 6 * R₀ * d⁻¹ ^ 4 ≤ (R₀ - 3 * d⁻¹ ^ 4) ^ 2 := by
            nlinarith only [sq_nonneg (3 * d⁻¹ ^ 4)]
        _ ≤ (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 := pow_le_pow_left₀ hlo hZω_10.1 2
    have hsum_ge : 2 * ((m₀ : ℝ) - 1) * R₀ ^ 2 - 14 * (m₀ : ℝ) * R₀ * d⁻¹ ^ 4 ≤
        ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 := by
      have hdiff := (abs_le.mp herr_sum).1
      simp_rw [Finset.sum_sub_distrib] at hdiff
      have h1 : 2 * ((m₀ : ℝ) - 1) * (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 -
          (8 * (m₀ : ℝ) ^ 2 * R₀ * √(p : ℝ) * cw * d⁻¹ ^ 4 +
            4 * (m₀ : ℝ) ^ 2 * (p : ℝ) * cw ^ 2 * (d⁻¹ ^ 4) ^ 2) ≤
          ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 := by
        linarith only [hdiff, hX1_sum]
      have h2 : 2 * ((m₀ : ℝ) - 1) * (R₀ ^ 2 - 6 * R₀ * d⁻¹ ^ 4) ≤
          2 * ((m₀ : ℝ) - 1) * (ω ⟨1, by omega⟩ ⟨0, hp_pos⟩) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_lower (by linarith only [hm₀_r])
      have h3 : 12 * ((m₀ : ℝ) - 1) * R₀ * d⁻¹ ^ 4 + 2 * R₀ * d⁻¹ ^ 4 ≤
          14 * (m₀ : ℝ) * R₀ * d⁻¹ ^ 4 := by nlinarith only [hR0d_pos]
      linarith only [h1, h2, herr_upper, h3]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (by positivity : 0 ≤ (1 - M⁻¹) / (2 * (m₀ : ℝ)))
    have hid : (1 - M⁻¹) / (2 * (m₀ : ℝ)) *
        (2 * ((m₀ : ℝ) - 1) * R₀ ^ 2 - 14 * (m₀ : ℝ) * R₀ * d⁻¹ ^ 4) =
        (m₀ : ℝ) * (p : ℝ) * Real.log M - 7 * (1 - M⁻¹) * R₀ * d⁻¹ ^ 4 := by
      rw [mul_sub, hR0_cancel]; field_simp [hm₀_r]; ring
    linarith only [hmul, hid]

lemma mainRect_obj10_le {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    kmeansSDPObjective (A 0 - A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) ≤ 0 := by
  intro e₀ X A
  have hp_pos : 0 < p := by omega
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM_pos : 0 < M := by linarith only [hM]
  have h1M_pos : 0 < 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 / 16 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM).trans_eq (one_div (16 : ℝ)).symm
    linarith only [this]
  obtain ⟨hR0_ge1, hR0_sq⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  obtain ⟨_, _, hZω_m0, hZω_g1⟩ := mainRect_coord_bounds hp_pos (by omega) hω
  let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
  have hA_g1 : ∀ i j : Fin (2 * m₀), m₀ ≤ i.1 → m₀ ≤ j.1 →
      A 0 i j - A 1 i j = (p : ℝ) * Real.log M - (1 / 2 : ℝ) * (M - 1) * ‖Zω i - Zω j‖ ^ 2 :=
    fun i j hi hj ↦ by
      have hdiff_X : X i - X j = √M • (Zω i - Zω j) := by
        have hiX : X i = d • e₀ + √M • Zω i := mainRect_X_g1 hM_pos.le e₀ ω hi
        have hjX : X j = d • e₀ + √M • Zω j := mainRect_X_g1 hM_pos.le e₀ ω hj
        rw [hiX, hjX, smul_sub]; abel
      have hnorm_X : ‖X i - X j‖ ^ 2 = M * ‖Zω i - Zω j‖ ^ 2 := by
        rw [hdiff_X, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hM_pos),
          mul_pow, Real.sq_sqrt hM_pos.le]
      have h0 : A 0 i j = -(1 / 2 : ℝ) * M * ‖Zω i - Zω j‖ ^ 2 := by
        have h0_def : A 0 i j =
            laSimMatrix ((1 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
          dsimp only [A]; rw [Matrix.cons_val_zero, one_smul]
        rw [h0_def, laSimMatrix_smul_one_eq zero_lt_one, Real.log_one, mul_zero, neg_zero,
          zero_sub, hnorm_X]; ring
      have h1 : A 1 i j = -((p : ℝ) * Real.log M) - (1 / 2 : ℝ) * ‖Zω i - Zω j‖ ^ 2 := by
        have h1_def : A 1 i j = laSimMatrix (M • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j := by
          dsimp only [A]; rw [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1_def, laSimMatrix_smul_one_eq hM_pos, hnorm_X]
        field_simp [hM_pos.ne']
      rw [h0, h1]; ring
  have heq : kmeansSDPObjective (A 0 - A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) =
      (m₀ : ℝ) * (p : ℝ) * Real.log M -
        (M - 1) / (2 * (m₀ : ℝ)) *
          ∑ i ∈ clusterFiber (mainZ m₀) 1, ∑ j ∈ clusterFiber (mainZ m₀) 1, ‖Zω i - Zω j‖ ^ 2 := by
    rw [kmeansSDPObjective_apply]
    simp_rw [clusterLiftedMatrix_apply, mem_clusterFiber_iff, mainZ_eq_one_iff,
      card_clusterFiber_mainZ]
    have hrow_eq : ∀ i : Fin (2 * m₀),
        ∑ j : Fin (2 * m₀), (A 0 - A 1) i j *
          (if m₀ ≤ i.1 ∧ m₀ ≤ j.1 then (m₀ : ℝ)⁻¹ else 0) =
        if i ∈ clusterFiber (mainZ m₀) 1 then
          (m₀ : ℝ)⁻¹ * ∑ j ∈ clusterFiber (mainZ m₀) 1, (A 0 i j - A 1 i j) else 0 := fun i ↦ by
      by_cases hi : m₀ ≤ i.1
      · have hi' : i ∈ clusterFiber (mainZ m₀) 1 :=
          (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_one_iff i).mpr hi)
        simp only [hi, hi', true_and, ↓reduceIte, mul_ite, mul_zero, Matrix.sub_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ (by
          by_cases hj : m₀ ≤ j.1 <;> simp [mem_clusterFiber_iff, mainZ_eq_one_iff, hj, mul_comm] :
          (if m₀ ≤ j.1 then (A 0 i j - A 1 i j) * (m₀ : ℝ)⁻¹ else 0) =
            if j ∈ clusterFiber (mainZ m₀) 1 then (m₀ : ℝ)⁻¹ * (A 0 i j - A 1 i j) else 0),
          Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      · have hi' : i ∉ clusterFiber (mainZ m₀) 1 := fun h ↦
          hi ((mainZ_eq_one_iff i).mp ((mem_clusterFiber_iff _ _ _).mp h))
        simp [hi, hi']
    simp_rw [hrow_eq, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    have hcongr : ∑ i ∈ clusterFiber (mainZ m₀) 1, ∑ j ∈ clusterFiber (mainZ m₀) 1,
          (A 0 i j - A 1 i j) =
        ∑ i ∈ clusterFiber (mainZ m₀) 1, ∑ j ∈ clusterFiber (mainZ m₀) 1,
          ((p : ℝ) * Real.log M - (1 / 2 : ℝ) * (M - 1) * ‖Zω i - Zω j‖ ^ 2) :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        hA_g1 i j ((mainZ_eq_one_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi))
          ((mainZ_eq_one_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj))
    rw [hcongr]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_clusterFiber_mainZ,
      ← Finset.mul_sum]
    field_simp [hm₀_r]
  let jm : Fin (2 * m₀) := ⟨m₀, by omega⟩
  have hjm : jm ∈ clusterFiber (mainZ m₀) 1 :=
    (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_one_iff jm).mpr le_rfl)
  have hterm_ge : ∀ i ∈ (clusterFiber (mainZ m₀) 1).erase jm, R₀ ^ 2 ≤ ‖Zω i - Zω jm‖ ^ 2 :=
    fun i hi ↦ by
      have hne : i ≠ jm := Finset.ne_of_mem_erase hi
      have him : m₀ ≤ i.1 := (mainZ_eq_one_iff i).mp
        ((mem_clusterFiber_iff _ _ _).mp (Finset.mem_of_mem_erase hi))
      have hcoord_abs : |ω i ⟨0, hp_pos⟩| ≤ 1 :=
        hZω_g1 i ⟨0, hp_pos⟩ him fun ⟨h, _⟩ ↦ hne (Fin.ext h)
      have hcoord_diff : R₀ ≤ ω jm ⟨0, hp_pos⟩ - ω i ⟨0, hp_pos⟩ := by
        linarith only [hZω_m0.1, (abs_le.mp hcoord_abs).2]
      have hsq : R₀ ^ 2 ≤ ((Zω i - Zω jm).ofLp ⟨0, hp_pos⟩) ^ 2 := by
        have : R₀ ≤ |ω i ⟨0, hp_pos⟩ - ω jm ⟨0, hp_pos⟩| :=
          hcoord_diff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        simpa [Zω, sq_abs] using pow_le_pow_left₀ hR0_pos.le this 2
      exact hsq.trans (by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)))
  have hsum_ge : ((m₀ : ℝ) - 1) * R₀ ^ 2 ≤
      ∑ i ∈ clusterFiber (mainZ m₀) 1, ∑ j ∈ clusterFiber (mainZ m₀) 1, ‖Zω i - Zω j‖ ^ 2 := by
    have h1 : ((m₀ : ℝ) - 1) * R₀ ^ 2 ≤
        ∑ i ∈ (clusterFiber (mainZ m₀) 1).erase jm, ‖Zω i - Zω jm‖ ^ 2 := by
      calc ((m₀ : ℝ) - 1) * R₀ ^ 2
          = ∑ _i ∈ (clusterFiber (mainZ m₀) 1).erase jm, R₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hjm, card_clusterFiber_mainZ,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m₀), Nat.cast_one]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have h2 : ∑ i ∈ (clusterFiber (mainZ m₀) 1).erase jm, ‖Zω i - Zω jm‖ ^ 2 ≤
        ∑ i ∈ clusterFiber (mainZ m₀) 1, ‖Zω i - Zω jm‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
    exact h1.trans (h2.trans (Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Zω i - Zω j‖) hjm))
  have hM_sub : M - 1 ≠ 0 := by linarith only [hM]
  have hR0_g1 : (M - 1) / (2 * (m₀ : ℝ)) * (((m₀ : ℝ) - 1) * R₀ ^ 2) =
      (M / 2) * (m₀ : ℝ) * (p : ℝ) * Real.log M := by
    rw [hR0_sq, show 1 - M⁻¹ = (M - 1) / M by field_simp [hM_pos.ne']]
    field_simp [hm₀_r, hM_pos.ne', hM_sub, (by linarith only [hm₀_r] : (m₀ : ℝ) - 1 ≠ 0)]
  rw [heq]
  have hM1_nn : 0 ≤ M - 1 := by linarith only [hM]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith only [hM])
  have hmul := mul_le_mul_of_nonneg_left hsum_ge
    (by positivity : 0 ≤ (M - 1) / (2 * (m₀ : ℝ)))
  nlinarith only [hmul, hR0_g1, hM, (by positivity : 0 ≤ (m₀ : ℝ) * (p : ℝ) * Real.log M)]

lemma mainRect_cross_ge {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀) {M d : ℝ}
    (hM : 16 ≤ M) (hd1 : 1 ≤ d)
    (hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2)
    (hd_m0 : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M)
    (ω : Fin (2 * m₀) → Fin p → ℝ) (hω : ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r) :
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let X := gmmSample (mainZ m₀) ![0, d • e₀] ![1, M • 1]
      (fun j (_ : Unit) ↦ WithLp.toLp 2 (ω j)) ()
    let A := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X
    let B_cross := Matrix.vecMulVec (mainE0v m₀) (mainQ m₀) +
      Matrix.vecMulVec (mainQ m₀) (mainE0v m₀)
    mainC0 p m₀ M ≤ kmeansSDPObjective (A 0 - A 1) B_cross := by
  intro e₀ X A B_cross
  have hp_pos : 0 < p := by omega
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM_pos : 0 < M := by linarith only [hM]
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have h1M_pos : 0 < 1 - M⁻¹ := by
    have : M⁻¹ ≤ 1 / 16 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM).trans_eq (one_div (16 : ℝ)).symm
    linarith only [this]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  let R₀ := mainR0 p m₀ M
  let cw := mainCw p m₀
  have hR0_pos : 0 < R₀ := by linarith only [hR0_ge1]
  have hcw_le : (p : ℝ) * cw ≤ 1 := by
    rw [show cw = mainCw p m₀ from rfl, mainCw_def, mul_inv_le_iff₀ (by positivity)]
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hZω_10, hZω_g0, _, _⟩ := mainRect_coord_bounds hp_pos (by omega) hω
  obtain ⟨_, hZω_other0_norm, _⟩ := mainRect_norm_bounds hp hm₀ hM hd1 hd_r0 hω
  let Zω : Fin (2 * m₀) → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 (ω i)
  have hsum_q : ∑ j ∈ clusterFiber (mainZ m₀) 0, mainQ m₀ j = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · convert dotProduct_mainQ_ones (by omega : 2 ≤ m₀) using 1
      simp [dotProduct]
    · intro j _ hj
      have h0 : j.1 ≠ 0 := fun h0 ↦
        hj ((mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j).mpr (by omega)))
      have h1 : j.1 ≠ 1 := fun h1 ↦
        hj ((mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j).mpr (by omega)))
      simp [mainQ_apply, h0, h1]
  have hsym_norm : ∀ i j : Fin (2 * m₀), ‖Zω i - Zω j‖ ^ 2 = ‖Zω j - Zω i‖ ^ 2 := fun i j ↦ by
    rw [norm_sub_rev]
  have hB_exp : kmeansSDPObjective (A 0 - A 1) B_cross =
      -(1 - M⁻¹) / √(2 * (m₀ : ℝ)) * ∑ i ∈ clusterFiber (mainZ m₀) 0,
        (‖Zω i - Zω ⟨0, by omega⟩‖ ^ 2 - ‖Zω i - Zω ⟨1, by omega⟩‖ ^ 2) := by
    have hsub_supp : ∀ i j : Fin (2 * m₀), B_cross i j ≠ 0 → i.1 < m₀ ∧ j.1 < m₀ :=
      fun i j hne ↦ by
        dsimp [B_cross, Matrix.vecMulVec_apply] at hne
        simp only [mainE0v_apply, mainQ_apply] at hne
        by_cases hi : i.1 < m₀ <;> by_cases hj : j.1 < m₀
        · exact ⟨hi, hj⟩
        · exfalso; apply hne
          have hj0 : j.1 ≠ 0 := by omega
          have hj1 : j.1 ≠ 1 := by omega
          simp [hi, hj, hj0, hj1]
        · exfalso; apply hne
          have hi0 : i.1 ≠ 0 := by omega
          have hi1 : i.1 ≠ 1 := by omega
          simp [hi, hj, hi0, hi1]
        · exfalso; apply hne; simp [hi, hj]
    have hstep1 : kmeansSDPObjective (A 0 - A 1) B_cross =
        ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          ((p : ℝ) * Real.log M - (1 / 2 : ℝ) * (1 - M⁻¹) * ‖Zω i - Zω j‖ ^ 2) *
            B_cross i j := by
      rw [kmeansSDPObjective_apply]
      have hzero_out : ∀ i j : Fin (2 * m₀),
          ¬ (i ∈ clusterFiber (mainZ m₀) 0 ∧ j ∈ clusterFiber (mainZ m₀) 0) →
            (A 0 - A 1) i j * B_cross i j = 0 := fun i j hnot ↦ by
        have hb0 : B_cross i j = 0 := by
          by_contra hne
          obtain ⟨hi, hj⟩ := hsub_supp i j hne
          exact hnot ⟨(mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff i).mpr hi),
            (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j).mpr hj)⟩
        rw [hb0, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (clusterFiber (mainZ m₀) 0)) fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ hzero_out i j fun h ↦ hi h.1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (clusterFiber (mainZ m₀) 0)) fun j _ hj ↦
        hzero_out i j fun h ↦ hj h.2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hi0 := (mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi)
      have hj0 := (mainZ_eq_zero_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj)
      rw [Matrix.sub_apply, show A 0 i j - A 1 i j = -(A 1 i j - A 0 i j) by ring,
        mainRect_A_g0_diff hM_pos e₀ ω hi0 hj0]; ring
    have hconst0 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
        ((p : ℝ) * Real.log M) * B_cross i j = 0 := by
      have hid : ∀ i ∈ clusterFiber (mainZ m₀) 0, ∀ j ∈ clusterFiber (mainZ m₀) 0,
          B_cross i j = (√(m₀ : ℝ))⁻¹ * mainQ m₀ j + mainQ m₀ i * (√(m₀ : ℝ))⁻¹ :=
        fun i hi j hj ↦ by
          have hi0 := (mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi)
          have hj0 := (mainZ_eq_zero_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj)
          simp [B_cross, Matrix.vecMulVec_apply, mainE0v_apply, hi0, hj0]
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        congrArg ((p : ℝ) * Real.log M * ·) (hid i hi j hj)]
      simp only [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (p : ℝ) * Real.log M * ((√(m₀ : ℝ))⁻¹ * mainQ m₀ j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          trans ((p : ℝ) * Real.log M * (√(m₀ : ℝ))⁻¹) *
              ∑ j ∈ clusterFiber (mainZ m₀) 0, mainQ m₀ j
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [hsum_q, mul_zero]
      have h2 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ _j ∈ clusterFiber (mainZ m₀) 0,
          (p : ℝ) * Real.log M * (mainQ m₀ i * (√(m₀ : ℝ))⁻¹) = 0 := by
        have hrow : ∀ i ∈ clusterFiber (mainZ m₀) 0,
            ∑ _j ∈ clusterFiber (mainZ m₀) 0,
              (p : ℝ) * Real.log M * (mainQ m₀ i * (√(m₀ : ℝ))⁻¹) =
              ((m₀ : ℝ) * ((p : ℝ) * Real.log M * (√(m₀ : ℝ))⁻¹)) * mainQ m₀ i := fun i _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul, card_clusterFiber_mainZ]; ring
        rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, hsum_q, mul_zero]
      rw [h1, h2, zero_add]
    have hsym_B : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
        ‖Zω i - Zω j‖ ^ 2 * B_cross i j =
        2 * (√(m₀ : ℝ))⁻¹ * ∑ i ∈ clusterFiber (mainZ m₀) 0,
          ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j := by
      have hid : ∀ i ∈ clusterFiber (mainZ m₀) 0, ∀ j ∈ clusterFiber (mainZ m₀) 0,
          ‖Zω i - Zω j‖ ^ 2 * B_cross i j =
            (√(m₀ : ℝ))⁻¹ * (‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j) +
              (√(m₀ : ℝ))⁻¹ * (‖Zω j - Zω i‖ ^ 2 * mainQ m₀ i) := fun i hi j hj ↦ by
        have hi0 := (mainZ_eq_zero_iff i).mp ((mem_clusterFiber_iff _ _ _).mp hi)
        have hj0 := (mainZ_eq_zero_iff j).mp ((mem_clusterFiber_iff _ _ _).mp hj)
        have hB_ij : B_cross i j =
            (√(m₀ : ℝ))⁻¹ * mainQ m₀ j + (√(m₀ : ℝ))⁻¹ * mainQ m₀ i := by
          simp [B_cross, Matrix.vecMulVec_apply, mainE0v_apply, hi0, hj0]; ring
        rw [hsym_norm j i, hB_ij]; ring
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hid i hi j hj,
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (√(m₀ : ℝ))⁻¹ * (‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j) =
          (√(m₀ : ℝ))⁻¹ * ∑ i ∈ clusterFiber (mainZ m₀) 0,
            ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j := by
        simp_rw [← Finset.mul_sum]
      have hs2 : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          (√(m₀ : ℝ))⁻¹ * (‖Zω j - Zω i‖ ^ 2 * mainQ m₀ i) =
          (√(m₀ : ℝ))⁻¹ * ∑ i ∈ clusterFiber (mainZ m₀) 0,
            ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      linarith only [hs1, hs2]
    have hq_pair : ∀ i ∈ clusterFiber (mainZ m₀) 0,
        ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 * mainQ m₀ j =
          (√2)⁻¹ * (‖Zω i - Zω ⟨0, by omega⟩‖ ^ 2 - ‖Zω i - Zω ⟨1, by omega⟩‖ ^ 2) :=
      fun i _ ↦ by
        let j0 : Fin (2 * m₀) := ⟨0, by omega⟩
        let j1 : Fin (2 * m₀) := ⟨1, by omega⟩
        have hj0 : j0 ∈ clusterFiber (mainZ m₀) 0 :=
          (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j0).mpr (by dsimp [j0]; omega))
        have hj1 : j1 ∈ clusterFiber (mainZ m₀) 0 :=
          (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j1).mpr (by dsimp [j1]; omega))
        let S01 : Finset (Fin (2 * m₀)) := {j0, j1}
        have hsub : S01 ⊆ clusterFiber (mainZ m₀) 0 := fun x hx ↦ by
          simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub fun j _ hj ↦ by
          have h0 : j.1 ≠ 0 := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have h1 : j.1 ≠ 1 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          simp [mainQ_apply, h0, h1], Finset.sum_pair (by simp [j0, j1, Fin.ext_iff])]
        have hq0 : mainQ m₀ j0 = (√2)⁻¹ := by simp [mainQ_apply, j0]
        have hq1 : mainQ m₀ j1 = -(√2)⁻¹ := by simp [mainQ_apply, j1]
        rw [hq0, hq1]; ring
    rw [hstep1]
    have hsub_sum : ∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
          ((p : ℝ) * Real.log M - (1 / 2 : ℝ) * (1 - M⁻¹) * ‖Zω i - Zω j‖ ^ 2) *
            B_cross i j =
        (∑ i ∈ clusterFiber (mainZ m₀) 0, ∑ j ∈ clusterFiber (mainZ m₀) 0,
            ((p : ℝ) * Real.log M) * B_cross i j) -
          (1 / 2 : ℝ) * (1 - M⁻¹) * ∑ i ∈ clusterFiber (mainZ m₀) 0,
            ∑ j ∈ clusterFiber (mainZ m₀) 0, ‖Zω i - Zω j‖ ^ 2 * B_cross i j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hsqrt2m : √(2 * (m₀ : ℝ)) = √2 * √(m₀ : ℝ) :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (m₀ : ℝ)
    rw [hsub_sum, hconst0, zero_sub, hsym_B,
      Finset.sum_congr rfl fun i hi ↦ hq_pair i hi, ← Finset.mul_sum, hsqrt2m]
    simp_rw [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  let j0 : Fin (2 * m₀) := ⟨0, by omega⟩
  let j1 : Fin (2 * m₀) := ⟨1, by omega⟩
  have hj0 : j0 ∈ clusterFiber (mainZ m₀) 0 :=
    (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j0).mpr (by dsimp [j0]; omega))
  have hj1 : j1 ∈ clusterFiber (mainZ m₀) 0 :=
    (mem_clusterFiber_iff _ _ _).mpr ((mainZ_eq_zero_iff j1).mpr (by dsimp [j1]; omega))
  have h01_cancel : (‖Zω j0 - Zω j0‖ ^ 2 - ‖Zω j0 - Zω j1‖ ^ 2) +
      (‖Zω j1 - Zω j0‖ ^ 2 - ‖Zω j1 - Zω j1‖ ^ 2) = 0 := by
    simp_rw [sub_self, norm_zero]
    rw [norm_sub_rev (Zω j1) (Zω j0)]
    ring
  have hterm_other : ∀ i ∈ (clusterFiber (mainZ m₀) 0).erase j1 |>.erase j0,
      ‖Zω i - Zω j0‖ ^ 2 - ‖Zω i - Zω j1‖ ^ 2 ≤ -(R₀ ^ 2 / 8) := fun i hi ↦ by
    have hi0 : i ≠ j0 := Finset.ne_of_mem_erase hi
    have hi1 : i ≠ j1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have him : i.1 < m₀ := (mainZ_eq_zero_iff i).mp
      ((mem_clusterFiber_iff _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
    have hnorm0 : ‖Zω i - Zω j0‖ ^ 2 ≤ R₀ ^ 2 / 16 := by
      have h1 : ‖Zω i - Zω j0‖ ≤ 2 * √(p : ℝ) * cw * d⁻¹ ^ 4 := (norm_sub_le _ _).trans (by
        linarith only [hZω_other0_norm i him (fun h ↦ hi1 (Fin.ext h)),
          hZω_other0_norm j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)])
      have h2 : 2 * √(p : ℝ) * cw * d⁻¹ ^ 4 ≤ R₀ / 4 := by
        have hrt : √(p : ℝ) ≤ (p : ℝ) := Real.sqrt_le_iff.mpr
          ⟨Nat.cast_nonneg p, by nlinarith only [hp_r]⟩
        have hinv_bd : d⁻¹ ^ 4 ≤ R₀ / (16 * (m₀ : ℝ) ^ 2 * (p : ℝ)) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith only [hd_m0])
        have hcw_nn : 0 ≤ cw := by rw [show cw = mainCw p m₀ from rfl, mainCw_def]; positivity
        have hm1 : 2 * (p : ℝ) * cw ≤ 2 * 1 := by linarith only [hcw_le]
        have hm2p : 4 ≤ 8 * (m₀ : ℝ) ^ 2 * (p : ℝ) := by nlinarith only [hm₀_r, hp_r]
        calc 2 * √(p : ℝ) * cw * d⁻¹ ^ 4
            ≤ 2 * (p : ℝ) * cw * d⁻¹ ^ 4 := by gcongr
          _ ≤ 2 * 1 * (R₀ / (16 * (m₀ : ℝ) ^ 2 * (p : ℝ))) :=
              mul_le_mul hm1 hinv_bd hd_inv_pos.le (by positivity)
          _ = R₀ / (8 * (m₀ : ℝ) ^ 2 * (p : ℝ)) := by ring
          _ ≤ R₀ / 4 := div_le_div_of_nonneg_left hR0_pos.le (by norm_num) hm2p
      exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2).trans_eq (by ring)
    have hnorm1 : R₀ ^ 2 / 4 ≤ ‖Zω i - Zω j1‖ ^ 2 := by
      have hdiff : R₀ / 2 ≤ ω j1 ⟨0, hp_pos⟩ - ω i ⟨0, hp_pos⟩ := by
        have habs := hZω_g0 i ⟨0, hp_pos⟩ him fun ⟨h, _⟩ ↦ hi1 (Fin.ext h)
        nlinarith only [hZω_10.1, (abs_le.mp habs).2, hd_r0]
      have hsq : (R₀ / 2) ^ 2 ≤ ((Zω i - Zω j1).ofLp ⟨0, hp_pos⟩) ^ 2 := by
        have : R₀ / 2 ≤ |ω i ⟨0, hp_pos⟩ - ω j1 ⟨0, hp_pos⟩| :=
          hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        simpa [Zω, sq_abs] using pow_le_pow_left₀ (by linarith only [hR0_pos]) this 2
      exact (by ring : R₀ ^ 2 / 4 = (R₀ / 2) ^ 2) ▸ hsq.trans (by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)))
    linarith only [hnorm0, hnorm1, sq_nonneg R₀]
  have hj0_mem : j0 ∈ (clusterFiber (mainZ m₀) 0).erase j1 :=
    Finset.mem_erase.mpr ⟨by simp [j0, j1, Fin.ext_iff], hj0⟩
  have hsum_neg : ∑ i ∈ clusterFiber (mainZ m₀) 0,
      (‖Zω i - Zω j0‖ ^ 2 - ‖Zω i - Zω j1‖ ^ 2) ≤ -(((m₀ : ℝ) - 2) * (R₀ ^ 2 / 8)) := by
    rw [← Finset.add_sum_erase _ _ hj1, ← Finset.add_sum_erase _ _ hj0_mem,
      ← add_assoc, add_comm (‖Zω j1 - Zω j0‖ ^ 2 - ‖Zω j1 - Zω j1‖ ^ 2), h01_cancel, zero_add]
    refine (Finset.sum_le_sum hterm_other).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hj0_mem, Finset.card_erase_of_mem hj1,
      card_clusterFiber_mainZ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m₀ - 1),
      Nat.cast_sub (by omega : 1 ≤ m₀), Nat.cast_one]
    ring
  rw [hB_exp]
  have hnonpos : -(1 - M⁻¹) / √(2 * (m₀ : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [h1M_pos]) (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonpos_left hsum_neg hnonpos).trans_eq' (by rw [mainC0_def]; ring)

end MainBoxEstimates

end Papers.arxiv_2209_15097

end
