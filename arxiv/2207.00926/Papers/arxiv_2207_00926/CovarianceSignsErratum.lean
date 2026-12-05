module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns

import Papers.arxiv_2207_00926.AuxiliaryH
import Papers.arxiv_2207_00926.BivariateExpansions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formalization Notes and Non-Degeneracy Witnesses for Theorem 3 (`arXiv:2207.00926v1`)

This module formalizes counterexamples and boundary identities justifying the repaired hypotheses
of Theorem 3 (`thm3_V2_pos`, `FDP-JASA.tex:312-314`, `Supp.tex:173-175`):

1. **Single-alternative pairwise-quantifier failure** (`erratum_thm3_single_alt`): in
   `FDP-JASA.tex:313`, the signal-strength bound $|\mu_i| \ge 2|z_{t/2}|$ is quantified over
   distinct pairs $i \ne j$ in $\mathcal{H}_1$. When $p = 2$ with $p_0 = 1 > 0$, $p_1 = 1 > 0$,
   $2|z_{t/2}| > 2\sqrt{\log(3)/2}$, $\sigma_{01} > 0$, and weak alternative signal
   $0 < \mu_1 < \mu_t$, the pairwise $\mathcal{H}_1$ quantifier holds vacuously and all standing
   non-degeneracy conditions hold, yet $\mathrm{Cov}(t_0, t_1) > 0$ and therefore $V_2(t) < 0$.
2. **Degenerate-block / uncorrelated vanishing** (`V2_eq_zero_of_p0_eq_zero`,
   `V2_eq_zero_of_p1_eq_zero`, `V2_eq_zero_of_offDiag_eq_zero`, `erratum_thm3_no_nulls`):
   $V_2(t) = 0$ whenever $p_0 = 0$, $p_1 = 0$, or all off-diagonal correlations vanish (including
   non-vacuous $p_1 = 2$, $p_0 = 0$, $\sigma_{01} \ne 0$ models satisfying every pairwise
   hypothesis of Theorem 3).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Degenerate Vanishing Identities and Non-Vacuous `p0 = 0` Witness -/

section DegenerateVanishing

/-- When `p0 μ = 0` (no true nulls), `V2 t μ Sigma = 0`. -/
theorem V2_eq_zero_of_p0_eq_zero {p : ℕ} (t : ℝ) {μ : EuclideanSpace ℝ (Fin p)}
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hp0 : p0 μ = 0) :
    V2 t μ Sigma = 0 := by
  have hH0 : H0 μ = ∅ := Finset.card_eq_zero.mp (p0_def μ ▸ hp0)
  simp [V2_def, hp0, hH0]

/-- When `p1 μ = 0` (no false nulls), `V2 t μ Sigma = 0`. -/
theorem V2_eq_zero_of_p1_eq_zero {p : ℕ} (t : ℝ) {μ : EuclideanSpace ℝ (Fin p)}
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hp1 : p1 μ = 0) :
    V2 t μ Sigma = 0 := by
  have hH1 : H1 μ = ∅ := Finset.card_eq_zero.mp (p1_def μ ▸ hp1)
  simp [V2_def, hp1, hH1]

/-- When all off-diagonal correlations vanish (`∀ i ≠ j, Sigma i j = 0`), `V2 t μ Sigma = 0`. -/
theorem V2_eq_zero_of_offDiag_eq_zero {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) (hoff : ∀ i j : Fin p, i ≠ j → Sigma i j = 0) :
    V2 t μ Sigma = 0 := by
  have hcov0 : ∀ i j : Fin p, i ≠ j → covTest t μ Sigma i j = 0 := fun i j hij => by
    rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j, hoff i j hij, bivariateRejectCov_zero]
  have hs00 : (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i < j then covTest t μ Sigma i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · exact hcov0 i j h.ne
      · rfl
  have hs01 : (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hcov0 i j (fun he => Finset.disjoint_left.mp (disjoint_H0_H1 μ) hi (he ▸ hj))
  have hs11 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i < j then covTest t μ Sigma i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · exact hcov0 i j h.ne
      · rfl
  rw [V2_def, hs00, hs01, hs11]
  ring

private lemma zQuantile_two_one_sub_phiCdf_one :
    let t : ℝ := 2 * (1 - phiCdf 1)
    t ∈ Set.Ioo 0 1 ∧ zQuantile t = -1 ∧ |zQuantile t| = 1 ∧
      2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| := by
  intro t
  have ht_pos : 0 < t := by linarith [phiCdf_lt_one 1]
  have ht_lt1 : t < 1 := by
    have h12 : (1 / 2 : ℝ) < phiCdf 1 := phiCdf_zero ▸ strictMono_phiCdf zero_lt_one
    linarith
  have ht : t ∈ Set.Ioo 0 1 := ⟨ht_pos, ht_lt1⟩
  have hzt : zQuantile t = -1 := by
    apply strictMono_phiCdf.injective
    rw [phiCdf_zQuantile ht, phiCdf_neg]
    dsimp only [t]
    ring
  have habs : |zQuantile t| = 1 := by rw [hzt]; norm_num
  have hsqrt : 2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| := by
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hlog3 : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
    have hsq : Real.sqrt (Real.log 3 / 2) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    rw [habs]
    linarith
  exact ⟨ht, hzt, habs, hsqrt⟩

/-- Non-vacuous `p0 = 0` witness for Theorem 3 (`FDP-JASA.tex:312-314`): with `p = 2`,
`μ = ![3, 3]` (`p0 = 0`, `p1 = 2`, so `i ≠ j ∈ H1 μ` is non-empty), `Sigma = corr2x2 (1 / 8)`
(`Sigma 0 1 ≠ 0`), and `t = 2 * (1 - phiCdf 1)`, every literal hypothesis of Theorem 3 holds
non-vacuously on `H1 μ`, yet `V2 t μ Sigma = 0`. -/
theorem erratum_thm3_no_nulls :
    ∃ (t : ℝ) (_ : t ∈ Set.Ioo 0 1)
      (μ : EuclideanSpace ℝ (Fin 2)) (Sigma : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma.PosSemidef ∧ (∀ k, Sigma k k = 1) ∧
      (0 : Fin 2) ∈ H1 μ ∧ (1 : Fin 2) ∈ H1 μ ∧
      (∃ a b : Fin 2, a ≠ b ∧ Sigma a b ≠ 0) ∧
      (∀ i ∈ H1 μ, ∀ j ∈ H1 μ, i ≠ j →
        2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| ∧
          2 * |zQuantile t| ≤ |μ i| ∧
          |Sigma i j| ≤ min |μ i| |μ j| / (max |μ i| |μ j| + zQuantile t) ∧
          realSign (Sigma i j) = realSign (μ i * μ j)) ∧
      V2 t μ Sigma = 0 := by
  obtain ⟨ht, hzt, habs, hsqrt⟩ := zQuantile_two_one_sub_phiCdf_one
  set t : ℝ := 2 * (1 - phiCdf 1)
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := corr2x2 (1 / 8)
  have hSigma : Sigma.PosSemidef := corr2x2_posSemidef (by norm_num)
  have hdiag : ∀ k, Sigma k k = 1 := fun k => by fin_cases k <;> simp [Sigma, corr2x2_apply]
  have hμ_val : ∀ k : Fin 2, μ k = 3 := fun k => by fin_cases k <;> rfl
  have h0_H1 : (0 : Fin 2) ∈ H1 μ := (mem_H1_iff μ 0).mpr (by rw [hμ_val 0]; norm_num)
  have h1_H1 : (1 : Fin 2) ∈ H1 μ := (mem_H1_iff μ 1).mpr (by rw [hμ_val 1]; norm_num)
  have hp0_zero : p0 μ = 0 := by
    rw [p0_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have h0 := (mem_H0_iff μ k).mp hk
    rw [hμ_val k] at h0
    norm_num at h0
  refine ⟨t, ht, μ, Sigma, hSigma, hdiag, h0_H1, h1_H1,
    ⟨0, 1, by decide, by simp [Sigma, corr2x2_apply]⟩, ?_,
    V2_eq_zero_of_p0_eq_zero t Sigma hp0_zero⟩
  intro i _ j _ hij
  have hσij : Sigma i j = 1 / 8 := by
    fin_cases i <;> fin_cases j <;> simp [Sigma, corr2x2_apply] at hij ⊢
  refine ⟨hsqrt, ?_, ?_, ?_⟩
  · rw [hμ_val i, habs]; norm_num
  · rw [hμ_val i, hμ_val j, hσij, hzt]; norm_num
  · rw [hμ_val i, hμ_val j, hσij, realSign_of_pos (by norm_num), realSign_of_pos (by norm_num)]

end DegenerateVanishing

/-! ### Non-Degenerate Single-Alternative Counterexample (`V2 < 0`) -/

section SingleAlternativeErratum

/-- **Source erratum witness for Theorem 3 (`FDP-JASA.tex:312-314`, `Supp.tex:173-175`)**:
in the compiled statement of Theorem 3, $|\mu_i| \ge 2|z_{t/2}|$ is quantified over distinct pairs
$i, j \in \mathcal{H}_1, i \ne j$. When $p = 2$, $p_0 = 1 > 0$, $p_1 = 1 > 0$ ($\mu = (0, 1/2)$),
$t = 2(1 - \Phi(1))$ (so $2|z_{t/2}| = 2 > 2\sqrt{\log(3)/2}$), and
$\Sigma = \mathrm{corr2x2}(\rho)$ with small $\rho > 0$, all standing non-degeneracy conditions
($0 < p_0$, $0 < p_1$, $\Sigma_{01} \ne 0$) and all literal pairwise hypotheses over
$i \ne j \in \mathcal{H}_1$ hold, yet $V_2(t) < 0$. -/
theorem erratum_thm3_single_alt :
    ∃ (t : ℝ) (_ : t ∈ Set.Ioo 0 1)
      (μ : EuclideanSpace ℝ (Fin 2)) (Sigma : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma.PosSemidef ∧ (∀ k, Sigma k k = 1) ∧
      0 < p0 μ ∧ 0 < p1 μ ∧
      2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| ∧
      (∃ a b : Fin 2, a ≠ b ∧ Sigma a b ≠ 0) ∧
      (∀ i ∈ H1 μ, ∀ j ∈ H1 μ, i ≠ j →
        2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| ∧
          2 * |zQuantile t| ≤ |μ i| ∧
          |Sigma i j| ≤ min |μ i| |μ j| / (max |μ i| |μ j| + zQuantile t) ∧
          realSign (Sigma i j) = realSign (μ i * μ j)) ∧
      V2 t μ Sigma < 0 := by
  obtain ⟨ht, hzt, habs, hsqrt⟩ := zQuantile_two_one_sub_phiCdf_one
  set t : ℝ := 2 * (1 - phiCdf 1)
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hμ0 : μ 0 = 0 := rfl
  have hμ1 : μ 1 = 1 / 2 := rfl
  have hH0 : H0 μ = {0} := by
    ext k
    rw [mem_H0_iff, Finset.mem_singleton]
    fin_cases k <;> simp [hμ0, hμ1]
  have hH1 : H1 μ = {1} := by
    ext k
    rw [mem_H1_iff, Finset.mem_singleton]
    fin_cases k <;> simp [hμ0, hμ1]
  have hp0_eq : p0 μ = 1 := by rw [p0_def, hH0, Finset.card_singleton]
  have hp1_eq : p1 μ = 1 := by rw [p1_def, hH1, Finset.card_singleton]
  have hroot : (1 : ℝ) < muRoot t := by
    have hm := (muRoot_mem_Ioo ht).1
    rwa [habs] at hm
  have hH_pos : 0 < Hfun t (1 / 2) :=
    (Hfun_pos_iff ht).mpr ⟨by linarith, by linarith⟩
  set c0 : ℝ := phiPdf (zQuantile t) * |zQuantile t| * Hfun t (1 / 2)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    rw [habs]
    exact mul_pos (mul_pos (phiPdf_pos _) zero_lt_one) hH_pos
  have hB_pos : 0 < bivariateExpandConst := bivariateExpandConst_pos
  let ρ : ℝ := min (1 / 2) (Real.sqrt (c0 / (2 * bivariateExpandConst)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_sq_le : ρ ^ 2 ≤ c0 / (2 * bivariateExpandConst) := by
    have hle : ρ ≤ Real.sqrt (c0 / (2 * bivariateExpandConst)) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hρ_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := corr2x2 ρ
  have hSigma : Sigma.PosSemidef :=
    corr2x2_posSemidef (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hdiag : ∀ k, Sigma k k = 1 := fun k => by fin_cases k <;> simp [Sigma, corr2x2_apply]
  have h0_mem : (0 : Fin 2) ∈ H0 μ := by rw [hH0]; simp
  have h1_mem : (1 : Fin 2) ∈ H1 μ := by rw [hH1]; simp
  have hcov_pos : 0 < covTest t μ Sigma 0 1 := by
    have hp2 := (abs_le.mp (lem4_P2_eq ht hSigma hdiag h1_mem h0_mem)).1
    have hσ10 : Sigma 1 0 = ρ := by simp [Sigma, corr2x2_apply]
    rw [hμ1, hσ10] at hp2
    have hlow : c0 * ρ ^ 2 - bivariateExpandConst * ρ ^ 4 ≤ covTest t μ Sigma 1 0 := by
      dsimp only [c0]; linarith
    have hrem : bivariateExpandConst * ρ ^ 2 ≤ c0 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hρ_sq_le hB_pos.le
      have hsimp : bivariateExpandConst * (c0 / (2 * bivariateExpandConst)) = c0 / 2 := by
        field_simp [hB_pos.ne']
      linarith
    have hpos10 : 0 < covTest t μ Sigma 1 0 := by
      have h1 : 0 < ρ ^ 2 * (c0 / 2) := by positivity
      have h2 : ρ ^ 2 * (c0 / 2) ≤ c0 * ρ ^ 2 - bivariateExpandConst * ρ ^ 4 := by
        nlinarith [sq_pos_of_pos hρ_pos]
      linarith
    rwa [covTest_comm]
  have hV2_neg : V2 t μ Sigma < 0 := by
    rw [V2_def, hH0, hH1]
    simp only [Finset.sum_singleton, lt_self_iff_false, ↓reduceIte, mul_zero, zero_sub, add_zero]
    have hp0_pos : (0 : ℝ) < p0 μ := by rw [hp0_eq]; norm_num
    have hp1_pos : (0 : ℝ) < p1 μ := by rw [hp1_eq]; norm_num
    have hxi_pos : 0 < xiBar t μ := xiBar_pos ht (by rw [hp1_eq]; omega)
    have ht_pos : 0 < t := ht.1
    have hcoef_pos : 0 < 2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
        ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 := by positivity
    exact neg_neg_of_pos (mul_pos hcoef_pos hcov_pos)
  refine ⟨t, ht, μ, Sigma, hSigma, hdiag, by omega, by omega, hsqrt,
    ⟨0, 1, by decide, by simpa [Sigma, corr2x2_apply] using hρ_pos.ne'⟩, ?_, hV2_neg⟩
  intro i hi j hj hij
  rw [hH1, Finset.mem_singleton] at hi hj
  exact absurd (hi.trans hj.symm) hij

end SingleAlternativeErratum

end Papers.arxiv_2207_00926

end
