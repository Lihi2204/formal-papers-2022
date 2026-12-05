module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Abughalwa, H. D. Tuan, D. N. Nguyen, H.
   V. Poor, L. Hanzo, "Finite-Blocklength RIS-Aided Transmit Beamforming", arXiv:2207.11444
   (v1), https://arxiv.org/abs/2207.11444. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11444.PhaseShift

/-!
# Finite-Blocklength RIS-Aided Transmit Beamforming: Errata Verification & Non-Vacuity

This module proves explicit counterexamples on genuine `RisSystem` instances satisfying all
standing assumptions (`0 < σ`, `0 ≤ a`, `0 < P`, `IsFeasiblePoint`) for the literal source
formula discrepancies in M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, and L. Hanzo,
*Finite-Blocklength RIS-Aided Transmit Beamforming* (`arXiv:2207.11444v1`), together with an
intended-domain non-vacuity witness (`K = 2`, `M = 2`, `N = 2`) jointly inhabiting all main
theorems across `Defs.lean`, `Beamforming.lean`, and `PhaseShift.lean`.

## Main declarations

- `erratum_469_Hconj_sq_counterexample`: disproof of replacing $\mathcal{H}^H \mathcal{H}$ by
  $[\mathcal{H}^H]^2$ in the beamforming fractional quadratic bound
  (`TVT_final_21_07_22.tex:469`).
- `erratum_479_561_missing_a_counterexample`: disproof of omitting factor $a$ on the $\sigma$ term
  of $a_{k,2}^{(\kappa)}$ and $\tilde{a}_{k,2}^{(\kappa)}$ (`TVT_final_21_07_22.tex:479, 561`).
- `erratum_558_stray_sum_counterexample`: disproof of the stray outer $\sum_{j=1}^K$ before
  $(e^{\jmath \boldsymbol{\theta}})^H \Psi_{p,k}^{(\kappa)} e^{\jmath \boldsymbol{\theta}}$ in
  equation `(25)` (`TVT_final_21_07_22.tex:558`).
- `erratum_591_sign_counterexample`: disproof of the minus sign on
  $(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)}
  e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ in `TVT_final_21_07_22.tex:591`.
- `nonvacuity_system_witness`: concrete `K = 2, M = 2, N = 2` non-degenerate `RisSystem` instance
  jointly verifying feasibility, strictly positive FBL rates and dispersions, strict weighted-sum
  ascent under `bfUpdate`, `phaseUpdate`, and `algStep`, and a `μ > 0` bisection multiplier.

## Source correspondence

- `TVT_final_21_07_22.tex`, lines 469, 479, 558, 561, and 591,
  and Section II-A–II-C feasibility/ascent witnesses.

## Formalization Notes

See `README.md#formalization-notes` for full explanations and repaired formulas.
-/

public section

namespace Papers.arxiv_2207_11444

open scoped BigOperators InnerProductSpace ComplexConjugate ComplexOrder

section ErrataCounterexamples

private noncomputable def witnessVec2 (x y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![x, y]

private lemma witnessVec2_zero (x y : ℂ) : (witnessVec2 x y).ofLp 0 = x := rfl
private lemma witnessVec2_one (x y : ℂ) : (witnessVec2 x y).ofLp 1 = y := rfl

private noncomputable def twoByTwoSystem (aVal σVal PVal : ℝ) : RisSystem 2 2 2 where
  hBR := fun k ↦ if k = 0 then ![2, 0] else ![0, 2]
  HBR := Matrix.of fun n m ↦ if n = m then (1 : ℂ) else 0
  σ := σVal
  P := PVal
  a := aVal

private lemma cascaded_twoByTwo_zero (aVal σVal PVal : ℝ) (θ : Fin 2 → ℝ) (hθ : θ = fun _ ↦ 0) :
    cascadedChannel ((twoByTwoSystem aVal σVal PVal).hBR 0)
      (twoByTwoSystem aVal σVal PVal).HBR θ = ![2, 0] := by
  subst hθ
  ext m
  fin_cases m <;> simp [twoByTwoSystem, cascadedChannel_apply, phaseVec_apply]

private lemma cascaded_twoByTwo_one (aVal σVal PVal : ℝ) (θ : Fin 2 → ℝ) (hθ : θ = fun _ ↦ 0) :
    cascadedChannel ((twoByTwoSystem aVal σVal PVal).hBR 1)
      (twoByTwoSystem aVal σVal PVal).HBR θ = ![0, 2] := by
  subst hθ
  ext m
  fin_cases m <;> simp [twoByTwoSystem, cascadedChannel_apply, phaseVec_apply]

private lemma fin2_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma fin2_erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma one_lt_log_five : (1 : ℝ) < Real.log 5 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) h1
    rw [← Real.exp_neg] at hinv
    linarith
  have hexp1 : Real.exp 1 ≤ 27 / 8 := by
    have heq : (1 : ℝ) = (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) := by ring
    rw [heq, Real.exp_add, Real.exp_add]
    have hpow : Real.exp (1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤
        (3 / 2 : ℝ) * (3 / 2 : ℝ) * (3 / 2 : ℝ) :=
      mul_le_mul (mul_le_mul hexp13 hexp13 (Real.exp_pos _).le (by norm_num))
        hexp13 (Real.exp_pos _).le (by norm_num)
    linarith
  have hlt : Real.exp 1 < 5 := by linarith
  linarith [Real.log_exp 1, Real.log_lt_log (Real.exp_pos 1) hlt]

/-- Counterexample to `TVT_final_21_07_22.tex:469`: the matrix $(\mathcal{H}_k)^H \mathcal{H}_k$
in the expansion of $\Re(\langle \mathbf{w}_j, \mathcal{H}_k^H \mathcal{H}_k \mathbf{w}_j\rangle)$
cannot be replaced by $[(\mathcal{H}_k)^H]^2$. Taking $\mathbf{h} = (i, 0)$ and $\mathbf{w} =
(1, 0)^T$ yields $\sum_{m,m'} \overline{\mathbf{w}(m)} \overline{\mathbf{h}(m)}
\overline{\mathbf{h}(m')} \mathbf{w}(m') = -1 < 0$ whereas $|\mathbf{h}\mathbf{w}|^2 = 1 > 0$. -/
theorem erratum_469_Hconj_sq_counterexample :
    ∃ (h : Fin 2 → ℂ) (w : EuclideanSpace ℂ (Fin 2)),
      channelBeamInner h w ≠ 0 ∧
        (∑ m : Fin 2, star (w.ofLp m) *
          (∑ m' : Fin 2, star (h m) * star (h m') * w.ofLp m')).re <
          0 ∧
        0 < ‖channelBeamInner h w‖ ^ 2 := by
  refine ⟨![Complex.I, 0], witnessVec2 1 0, ?_, ?_, ?_⟩
  · simp [channelBeamInner_def, witnessVec2_zero, witnessVec2_one]
  · simp [Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
  · simp [channelBeamInner_def, witnessVec2_zero, witnessVec2_one]

/-- Counterexample to `TVT_final_21_07_22.tex:479` and `561`: omitting factor $a$ on the $\sigma$
term of $a_{k,2}^{(\kappa)}$ (respectively $\tilde{a}_{k,2}^{(\kappa)}$) breaks equality at
$\mathbf{w} = \mathbf{w}^{(\kappa)}$ and violates the upper bound `a√υ ≤ RHS` when $0 < a < 1$. -/
theorem erratum_479_561_missing_a_counterexample :
    ∃ (sys : RisSystem 2 2 2) (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) (θ : Fin 2 → ℝ),
      0 < sys.σ ∧ 0 ≤ sys.a ∧ 0 < sys.P ∧ IsBeamformerFeasible sys w ∧
      (let literalBfA2 :=
        sys.a * (Real.sqrt (dispersion sys w θ 0) / 2) * (1 + 2 / dispersion sys w θ 0) +
          sys.σ * (interferenceNoise sys w θ 0 /
            (totalPowerNoise sys w θ 0 * Real.sqrt (dispersion sys w θ 0))) *
            (-2 / interferenceNoise sys w θ 0 + 1 / totalPowerNoise sys w θ 0)
      let literalBfUpperAtSelf :=
        literalBfA2 -
          2 * ∑ j ∈ Finset.univ.erase (0 : Fin 2), (⟪bfCoeffB2 sys w θ 0 j, w j⟫_ℂ).re +
          bfCoeffC2 sys w θ 0 *
            ∑ j : Fin 2, ‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w j)‖ ^ 2
      literalBfUpperAtSelf < sys.a * Real.sqrt (dispersion sys w θ 0)) := by
  let sys := twoByTwoSystem (1 / 2) 1 10
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![witnessVec2 1 0, witnessVec2 1 1]
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  have hσ : 0 < sys.σ := by simp [sys, twoByTwoSystem]
  have ha : 0 ≤ sys.a := by norm_num [sys, twoByTwoSystem]
  have hP : 0 < sys.P := by simp [sys, twoByTwoSystem]
  have hfeas : IsBeamformerFeasible sys w := by
    rw [isBeamformerFeasible_iff]
    have hn0 : ‖w 0‖ ^ 2 = 1 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    have hn1 : ‖w 1‖ ^ 2 = 2 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    rw [Fin.sum_univ_two, hn0, hn1]
    norm_num [sys, twoByTwoSystem]
  have hc0 : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w 0) = 2 := by
    rw [cascaded_twoByTwo_zero (1 / 2) 1 10 θ rfl]
    simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
  have hc1 : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w 1) = 2 := by
    rw [cascaded_twoByTwo_zero (1 / 2) 1 10 θ rfl]
    simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
  have hα : interferenceNoise sys w θ 0 = 5 := by
    rw [interferenceNoise_def, fin2_erase_zero]
    simp only [Finset.sum_singleton]
    rw [hc1]
    norm_num [sys, twoByTwoSystem]
  have hβ : totalPowerNoise sys w θ 0 = 9 := by
    rw [totalPowerNoise_def, Fin.sum_univ_two, hc0, hc1]
    norm_num [sys, twoByTwoSystem]
  have hv : dispersion sys w θ 0 = 8 / 9 := by
    rw [dispersion_eq_two_mul_one_sub_div hσ, hα, hβ]
    norm_num
  have htight := a_mul_sqrt_dispersion_eq_bfQuadUpper_self hσ w θ (k := 0) (by rw [hv]; norm_num)
  have hdiff :
      sys.a * Real.sqrt (dispersion sys w θ 0) -
        (sys.a * (Real.sqrt (dispersion sys w θ 0) / 2) * (1 + 2 / dispersion sys w θ 0) +
          sys.σ * (interferenceNoise sys w θ 0 /
            (totalPowerNoise sys w θ 0 * Real.sqrt (dispersion sys w θ 0))) *
            (-2 / interferenceNoise sys w θ 0 + 1 / totalPowerNoise sys w θ 0) -
          2 * ∑ j ∈ Finset.univ.erase (0 : Fin 2), (⟪bfCoeffB2 sys w θ 0 j, w j⟫_ℂ).re +
          bfCoeffC2 sys w θ 0 *
            ∑ j : Fin 2, ‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w j)‖ ^ 2) =
        (sys.a - 1) * sys.σ * (interferenceNoise sys w θ 0 /
          (totalPowerNoise sys w θ 0 * Real.sqrt (dispersion sys w θ 0))) *
          (-2 / interferenceNoise sys w θ 0 + 1 / totalPowerNoise sys w θ 0) := by
    rw [htight, bfCoeffA2_def]
    ring
  have hrhs_pos :
      0 < (sys.a - 1) * sys.σ * (interferenceNoise sys w θ 0 /
        (totalPowerNoise sys w θ 0 * Real.sqrt (dispersion sys w θ 0))) *
        (-2 / interferenceNoise sys w θ 0 + 1 / totalPowerNoise sys w θ 0) := by
    rw [hα, hβ, hv]
    have ha2 : sys.a = 1 / 2 := by simp [sys, twoByTwoSystem]
    have hσ1 : sys.σ = 1 := by simp [sys, twoByTwoSystem]
    rw [ha2, hσ1]
    have hsv : 0 < Real.sqrt (8 / 9 : ℝ) := by positivity
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 5) (mul_pos (by norm_num : (0 : ℝ) < 9) hsv)]
  have hsub_pos :
      0 < sys.a * Real.sqrt (dispersion sys w θ 0) -
        (sys.a * (Real.sqrt (dispersion sys w θ 0) / 2) * (1 + 2 / dispersion sys w θ 0) +
          sys.σ * (interferenceNoise sys w θ 0 /
            (totalPowerNoise sys w θ 0 * Real.sqrt (dispersion sys w θ 0))) *
            (-2 / interferenceNoise sys w θ 0 + 1 / totalPowerNoise sys w θ 0) -
          2 * ∑ j ∈ Finset.univ.erase (0 : Fin 2), (⟪bfCoeffB2 sys w θ 0 j, w j⟫_ℂ).re +
          bfCoeffC2 sys w θ 0 *
            ∑ j : Fin 2, ‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w j)‖ ^ 2) := by
    rw [hdiff]
    exact hrhs_pos
  exact ⟨sys, w, θ, hσ, ha, hP, hfeas, sub_pos.mp hsub_pos⟩

/-- Counterexample to `TVT_final_21_07_22.tex:558`: multiplying the quadratic term
$\tilde{c}_{k,2}^{(\kappa)} (e^{\jmath \boldsymbol{\theta}})^H \Psi_{p,k}^{(\kappa)}
e^{\jmath \boldsymbol{\theta}}$ by an extra outer $\sum_{j=1}^K$ multiplies the term by $K$,
breaking equality at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$ for $K = 2$ and
$a > 0$. -/
theorem erratum_558_stray_sum_counterexample :
    ∃ (sys : RisSystem 2 2 2) (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) (θ : Fin 2 → ℝ),
      0 < sys.σ ∧ 0 ≤ sys.a ∧ 0 < sys.P ∧ IsBeamformerFeasible sys w ∧
      (let extraSumQuad :=
        risCoeffA2 sys w θ 0 -
          2 * (∑ n : Fin 2, risCoeffB2 sys w θ 0 n * phaseVec θ n).re +
          risCoeffC2 sys w θ 0 *
            ∑ _j : Fin 2, (⟪phaseVec θ, (risPsiSingle sys w 0).toEuclideanLin (phaseVec θ)⟫_ℂ).re
      sys.a * Real.sqrt (dispersion sys w θ 0) < extraSumQuad) := by
  let sys := twoByTwoSystem 1 1 10
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![witnessVec2 1 0, witnessVec2 1 1]
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  have hσ : 0 < sys.σ := by simp [sys, twoByTwoSystem]
  have ha : 0 ≤ sys.a := by simp [sys, twoByTwoSystem]
  have hP : 0 < sys.P := by simp [sys, twoByTwoSystem]
  have hfeas : IsBeamformerFeasible sys w := by
    rw [isBeamformerFeasible_iff, Fin.sum_univ_two]
    have hn0 : ‖w 0‖ ^ 2 = 1 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    have hn1 : ‖w 1‖ ^ 2 = 2 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    rw [hn0, hn1]
    norm_num [sys, twoByTwoSystem]
  have hc0 : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w 0) = 2 := by
    rw [cascaded_twoByTwo_zero 1 1 10 θ rfl]
    simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
  have hc1 : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θ) (w 1) = 2 := by
    rw [cascaded_twoByTwo_zero 1 1 10 θ rfl]
    simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
  have hα : interferenceNoise sys w θ 0 = 5 := by
    rw [interferenceNoise_def, fin2_erase_zero]
    simp only [Finset.sum_singleton]
    rw [hc1]
    norm_num [sys, twoByTwoSystem]
  have hβ : totalPowerNoise sys w θ 0 = 9 := by
    rw [totalPowerNoise_def, Fin.sum_univ_two, hc0, hc1]
    norm_num [sys, twoByTwoSystem]
  have hv : dispersion sys w θ 0 = 8 / 9 := by
    rw [dispersion_eq_two_mul_one_sub_div hσ, hα, hβ]
    norm_num
  have htight := a_mul_sqrt_dispersion_eq_risQuadUpper_self hσ w θ (k := 0) (by rw [hv]; norm_num)
  have hquad_pos :
      0 < risCoeffC2 sys w θ 0 *
        (⟪phaseVec θ, (risPsiSingle sys w 0).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
    rw [re_inner_risPsiSingle, Fin.sum_univ_two, hc0, hc1, risCoeffC2_def, hα, hβ, hv]
    have ha1 : sys.a = 1 := by simp [sys, twoByTwoSystem]
    rw [ha1]
    simp only [Complex.norm_ofNat]
    positivity
  have hsum2 :
      ∑ _j : Fin 2, (⟪phaseVec θ, (risPsiSingle sys w 0).toEuclideanLin (phaseVec θ)⟫_ℂ).re =
        2 * (⟪phaseVec θ, (risPsiSingle sys w 0).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
    simp [two_mul]
  refine ⟨sys, w, θ, hσ, ha, hP, hfeas, ?_⟩
  dsimp only
  rw [hsum2]
  linarith

/-- Counterexample to `TVT_final_21_07_22.tex:591`: the constant offset of $\hat{f}_p^{(\kappa)}$
prints $-(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)}
e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ rather than
$+(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)}
e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$, shifting $\hat{f}_p^{(\kappa)}(\boldsymbol{\theta}
^{(\kappa)})$ strictly below $\text{RHS of `(27)`}$. -/
theorem erratum_591_sign_counterexample :
    ∃ (sys : RisSystem 2 2 2) (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) (θ : Fin 2 → ℝ)
      (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a) (hr : ∀ k : Fin 2, 0 < fblRate sys w θ k),
      0 < sys.P ∧ IsFeasiblePoint sys w θ ∧
      (let literalFp :=
        risTotalConst sys w θ w +
          2 * (∑ n : Fin 2, risLinearCoeff hσ ha w w θ hr n * phaseVec θ n).re -
          (⟪phaseVec θ, (risPsiHat sys w θ w).toEuclideanLin (phaseVec θ)⟫_ℂ).re -
          2 * (risPsiHat_isHermitian hσ ha w w θ hr).maxEigenvalue * (2 : ℝ)
      literalFp < risQuadObj sys w θ w θ) := by
  let sys := twoByTwoSystem (1 / 100) 1 10
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![witnessVec2 1 0, witnessVec2 0 1]
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  have hσ : 0 < sys.σ := by simp [sys, twoByTwoSystem]
  have ha : 0 ≤ sys.a := by norm_num [sys, twoByTwoSystem]
  have hP : 0 < sys.P := by simp [sys, twoByTwoSystem]
  have hpow : IsBeamformerFeasible sys w := by
    rw [isBeamformerFeasible_iff, Fin.sum_univ_two]
    have h0 : ‖w 0‖ ^ 2 = 1 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    have h1 : ‖w 1‖ ^ 2 = 1 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    rw [h0, h1]
    norm_num [sys, twoByTwoSystem]
  have hα : ∀ k : Fin 2, interferenceNoise sys w θ k = 1 := by
    intro k
    fin_cases k
    · change interferenceNoise sys w θ 0 = 1
      rw [interferenceNoise_def, fin2_erase_zero]
      simp only [Finset.sum_singleton]
      rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one,
        sys, twoByTwoSystem]
    · change interferenceNoise sys w θ 1 = 1
      rw [interferenceNoise_def, fin2_erase_one]
      simp only [Finset.sum_singleton]
      rw [cascaded_twoByTwo_one (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one,
        sys, twoByTwoSystem]
  have hg : ∀ k : Fin 2, sinr sys w θ k = 4 := by
    intro k
    fin_cases k
    · change sinr sys w θ 0 = 4
      rw [sinr_def, hα 0, cascaded_twoByTwo_zero (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    · change sinr sys w θ 1 = 4
      rw [sinr_def, hα 1, cascaded_twoByTwo_one (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
  have hr : ∀ k : Fin 2, 0 < fblRate sys w θ k := by
    intro k
    have hdisp : dispersion sys w θ k = 8 / 5 := by
      rw [dispersion_def, hg k]
      norm_num
    rw [fblRate_def, lblRate_def, hg k, hdisp]
    have ha_eq : sys.a = 1 / 100 := by simp [sys, twoByTwoSystem]
    rw [ha_eq]
    have hsqrt : Real.sqrt (8 / 5 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num
    rw [show (1 + 4 : ℝ) = 5 by norm_num]
    linarith [one_lt_log_five]
  have heq := risQuad_eq_risLinear_self hσ ha w w θ hr
  have hpos_quad :
      0 < (⟪phaseVec θ, (risPsiHat sys w θ w).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
    have hsingle0 :
        (⟪phaseVec θ, (risPsiSingle sys w 0).toEuclideanLin (phaseVec θ)⟫_ℂ).re = 4 := by
      rw [re_inner_risPsiSingle, Fin.sum_univ_two, cascaded_twoByTwo_zero (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    have hsingle1 :
        (⟪phaseVec θ, (risPsiSingle sys w 1).toEuclideanLin (phaseVec θ)⟫_ℂ).re = 4 := by
      rw [re_inner_risPsiSingle, Fin.sum_univ_two, cascaded_twoByTwo_one (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    have hC1_pos : 0 < risCoeffC1 sys w θ 0 := by
      rw [risCoeffC1_def, interferenceNoise_def, totalPowerNoise_def, fin2_erase_zero,
        Fin.sum_univ_two]
      simp only [Finset.sum_singleton]
      rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θ rfl]
      simp [w, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one,
        sys, twoByTwoSystem]
      norm_num
    have hC_pos0 : 0 < risCoeffC sys w θ 0 := by
      rw [risCoeffC_def]
      exact lt_of_lt_of_le hC1_pos (le_add_of_nonneg_right (risCoeffC2_nonneg hσ ha w θ 0))
    have hC_nonneg1 : 0 ≤ risCoeffC sys w θ 1 := risCoeffC_nonneg hσ ha w θ 1
    have hw0 : 0 < iterWeight sys w θ 0 := iterWeight_pos hr 0
    have hw1 : 0 < iterWeight sys w θ 1 := iterWeight_pos hr 1
    have hsmul : ∀ (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        (⟪phaseVec θ, ((c : ℂ) • M).toEuclideanLin (phaseVec θ)⟫_ℂ).re =
          c * (⟪phaseVec θ, M.toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
      intro c M
      have hvec : ((c : ℂ) • M).toEuclideanLin (phaseVec θ) =
          (c : ℂ) • M.toEuclideanLin (phaseVec θ) := by
        ext m
        simp [Matrix.toEuclideanLin, Matrix.smul_mulVec]
      rw [hvec, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [risPsiHat_def, Fin.sum_univ_two, map_add, LinearMap.add_apply, inner_add_right,
      Complex.add_re, hsmul, hsmul, hsingle0, hsingle1]
    nlinarith
  refine ⟨sys, w, θ, hσ, ha, hr, hP, (isFeasiblePoint_iff sys w θ).mpr ⟨hpow, hr⟩, ?_⟩
  dsimp only
  rw [risLinearSurrogate_def] at heq
  push_cast at heq
  linarith

end ErrataCounterexamples

section NonVacuityWitness

/-- Joint intended-domain non-vacuity theorem for `K = 2`, `M = 2`, `N = 2`: constructs a
non-degenerate `RisSystem` together with initial point `(wk, θk)` simultaneously satisfying
`0 < sys.σ`, `0 ≤ sys.a`, `0 < sys.P`, `IsFeasiblePoint sys wk θk`, strictly positive channel
dispersions, strictly positive GM-rate, strict positive definiteness of `Ψ_b + μ I_M` for all
`μ > 0`, and weighted-sum monotonicity under `algStep`. -/
theorem nonvacuity_system_witness :
    ∃ (sys : RisSystem 2 2 2) (wk : Fin 2 → EuclideanSpace ℂ (Fin 2)) (θk : Fin 2 → ℝ)
      (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a) (hr : ∀ k : Fin 2, 0 < fblRate sys wk θk k),
      0 < sys.P ∧
      IsFeasiblePoint sys wk θk ∧
      (∀ k : Fin 2, 0 < dispersion sys wk θk k) ∧
      (0 < gmRate sys wk θk) ∧
      (∀ μ : ℝ, 0 < μ →
        (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef) ∧
      weightedSumFblRate sys wk θk wk θk ≤
        weightedSumFblRate sys wk θk
          (algStep hσ ha wk θk hr 0).1 (algStep hσ ha wk θk hr 0).2 := by
  let sys := twoByTwoSystem (1 / 100) 1 10
  let wk : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![witnessVec2 1 0, witnessVec2 0 1]
  let θk : Fin 2 → ℝ := fun _ ↦ 0
  have hσ : 0 < sys.σ := by simp [sys, twoByTwoSystem]
  have ha : 0 ≤ sys.a := by norm_num [sys, twoByTwoSystem]
  have hP : 0 < sys.P := by simp [sys, twoByTwoSystem]
  have hpow : IsBeamformerFeasible sys wk := by
    rw [isBeamformerFeasible_iff, Fin.sum_univ_two]
    have h0 : ‖wk 0‖ ^ 2 = 1 := by
      simp [wk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    have h1 : ‖wk 1‖ ^ 2 = 1 := by
      simp [wk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
    rw [h0, h1]
    norm_num [sys, twoByTwoSystem]
  have hα : ∀ k : Fin 2, interferenceNoise sys wk θk k = 1 := by
    intro k
    fin_cases k
    · change interferenceNoise sys wk θk 0 = 1
      rw [interferenceNoise_def, fin2_erase_zero]
      simp only [Finset.sum_singleton]
      rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
      simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one,
        sys, twoByTwoSystem]
    · change interferenceNoise sys wk θk 1 = 1
      rw [interferenceNoise_def, fin2_erase_one]
      simp only [Finset.sum_singleton]
      rw [cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
      simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one,
        sys, twoByTwoSystem]
  have hg : ∀ k : Fin 2, sinr sys wk θk k = 4 := by
    intro k
    fin_cases k
    · change sinr sys wk θk 0 = 4
      rw [sinr_def, hα 0, cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
      simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
    · change sinr sys wk θk 1 = 4
      rw [sinr_def, hα 1, cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
      simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
      norm_num
  have hvk : ∀ k : Fin 2, 0 < dispersion sys wk θk k := by
    intro k
    exact dispersion_pos_of_sinr_pos sys (by rw [hg k]; norm_num)
  have hr : ∀ k : Fin 2, 0 < fblRate sys wk θk k := by
    intro k
    have hdisp : dispersion sys wk θk k = 8 / 5 := by rw [dispersion_def, hg k]; norm_num
    rw [fblRate_def, lblRate_def, hg k, hdisp]
    have ha_eq : sys.a = 1 / 100 := by simp [sys, twoByTwoSystem]
    rw [ha_eq]
    have hsqrt : Real.sqrt (8 / 5 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num
    rw [show (1 + 4 : ℝ) = 5 by norm_num]
    linarith [one_lt_log_five]
  have hgm : 0 < gmRate sys wk θk := by
    rw [gmRate_def]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hr k) _
  have hPsdPosDef : (bfMatrixPsi sys wk θk).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · exact (bfMatrixPsi_posSemidef hσ ha wk θk hr).isHermitian
    · have hC0 : 0 < bfCoeffC sys wk θk 0 := by
        have h1 : 0 < bfCoeffC1 sys wk θk 0 := by
          rw [bfCoeffC1_def, totalPowerNoise_eq_interferenceNoise_add, hα 0,
            cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
          simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
          norm_num
        rw [bfCoeffC_def]
        exact lt_of_lt_of_le h1 (le_add_of_nonneg_right (bfCoeffC2_nonneg hσ ha wk θk 0))
      have hC1 : 0 < bfCoeffC sys wk θk 1 := by
        have h1 : 0 < bfCoeffC1 sys wk θk 1 := by
          rw [bfCoeffC1_def, totalPowerNoise_eq_interferenceNoise_add, hα 1,
            cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
          simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
          norm_num
        rw [bfCoeffC_def]
        exact lt_of_lt_of_le h1 (le_add_of_nonneg_right (bfCoeffC2_nonneg hσ ha wk θk 1))
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hx
        ext m
        fin_cases m <;> simp [h0.1, h0.2]
      have hsum_pos : 0 < (iterWeight sys wk θk 0 * bfCoeffC sys wk θk 0) *
          ‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 +
          (iterWeight sys wk θk 1 * bfCoeffC sys wk θk 1) *
          ‖channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 := by
        have h0_eq : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x) = 2 * x 0 := by
          rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
          simp [channelBeamInner_def, Fin.sum_univ_two]
        have h1_eq : channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x) = 2 * x 1 := by
          rw [cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
          simp [channelBeamInner_def, Fin.sum_univ_two]
        rw [h0_eq, h1_eq]
        have hw0 := iterWeight_pos hr 0
        have hw1 := iterWeight_pos hr 1
        rcases hne with hne0 | hne1
        · have hx0_ne : 2 * x 0 ≠ 0 := mul_ne_zero (by norm_num) hne0
          have ht0 : 0 < ‖2 * x 0‖ ^ 2 := by positivity
          have ht1 : 0 ≤ (iterWeight sys wk θk 1 * bfCoeffC sys wk θk 1) * ‖2 * x 1‖ ^ 2 := by
            positivity
          nlinarith [mul_pos hw0 hC0]
        · have hx1_ne : 2 * x 1 ≠ 0 := mul_ne_zero (by norm_num) hne1
          have ht1 : 0 < ‖2 * x 1‖ ^ 2 := by positivity
          have ht0 : 0 ≤ (iterWeight sys wk θk 0 * bfCoeffC sys wk θk 0) * ‖2 * x 0‖ ^ 2 := by
            positivity
          nlinarith [mul_pos hw1 hC1]
      have hdot :
          star x ⬝ᵥ (bfMatrixPsi sys wk θk).mulVec x =
            (((iterWeight sys wk θk 0 * bfCoeffC sys wk θk 0) *
              ‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
                ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 +
              (iterWeight sys wk θk 1 * bfCoeffC sys wk θk 1) *
              ‖channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
                ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 : ℝ) : ℂ) := by
        have hid0 : star x ⬝ᵥ (channelGramMatrix
            (cascadedChannel (sys.hBR 0) sys.HBR θk)).mulVec x =
            ((‖channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
              ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 : ℝ) : ℂ) := by
          have h1 := inner_toEuclideanLin_channelGramMatrix
            (cascadedChannel (sys.hBR 0) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x) ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
          have h2 : ⟪(WithLp.equiv 2 (Fin 2 → ℂ)).symm x,
              (channelGramMatrix (cascadedChannel (sys.hBR 0) sys.HBR θk)).toEuclideanLin
                ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)⟫_ℂ =
              star x ⬝ᵥ (channelGramMatrix (cascadedChannel (sys.hBR 0) sys.HBR θk)).mulVec x := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, dotProduct_comm]
            rfl
          exact h2.symm.trans h1
        have hid1 : star x ⬝ᵥ (channelGramMatrix
            (cascadedChannel (sys.hBR 1) sys.HBR θk)).mulVec x =
            ((‖channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
              ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)‖ ^ 2 : ℝ) : ℂ) := by
          have h1 := inner_toEuclideanLin_channelGramMatrix
            (cascadedChannel (sys.hBR 1) sys.HBR θk)
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x) ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
          have h2 : ⟪(WithLp.equiv 2 (Fin 2 → ℂ)).symm x,
              (channelGramMatrix (cascadedChannel (sys.hBR 1) sys.HBR θk)).toEuclideanLin
                ((WithLp.equiv 2 (Fin 2 → ℂ)).symm x)⟫_ℂ =
              star x ⬝ᵥ (channelGramMatrix (cascadedChannel (sys.hBR 1) sys.HBR θk)).mulVec x := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, dotProduct_comm]
            rfl
          exact h2.symm.trans h1
        rw [bfMatrixPsi_def]
        simp only [Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        rw [hid0, hid1]
        push_cast
        ring
      rw [hdot, Complex.pos_iff]
      exact ⟨hsum_pos, rfl⟩
  have hPos0 : (bfMatrixPsi sys wk θk + (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
    simpa using hPsdPosDef
  have hvko : ∀ k : Fin 2, 0 < dispersion sys (bfUpdate sys wk θk 0) θk k := by
    intro k
    refine dispersion_pos_of_sinr_pos sys ?_
    have hdiag0 : (bfMatrixPsi sys wk θk) 0 1 = 0 ∧ (bfMatrixPsi sys wk θk) 1 0 = 0 := by
      rw [bfMatrixPsi_def]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two, channelGramMatrix_def,
        Matrix.of_apply]
      rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl,
        cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
      simp [smul_eq_mul]
    rw [sinr_pos_iff hσ]
    intro hzero
    have hlin := bfRidgeVec_linear_eq sys wk θk hPos0 k
    have hM01 : (bfMatrixPsi sys wk θk) 0 1 = 0 := hdiag0.1
    have hM10 : (bfMatrixPsi sys wk θk) 1 0 = 0 := hdiag0.2
    have hlin_simp : (bfMatrixPsi sys wk θk).toEuclideanLin (bfUpdate sys wk θk 0 k) =
        bfTotalLinear sys wk θk k := by
      rw [bfUpdate_def]
      simpa using hlin
    have hcoord : ∀ m, (bfMatrixPsi sys wk θk).mulVec ((bfUpdate sys wk θk 0 k).ofLp) m =
        (bfTotalLinear sys wk θk k).ofLp m := fun m ↦
      congr_fun (congrArg WithLp.ofLp hlin_simp) m
    fin_cases k
    · change channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
          (bfUpdate sys wk θk 0 0) = 0 at hzero
      have hcoord0 := hcoord 0
      have hcoord1 := hcoord 1
      clear hcoord1
      have hc : channelBeamInner (cascadedChannel (sys.hBR 0) sys.HBR θk)
          (bfUpdate sys wk θk 0 0) = 2 * (bfUpdate sys wk θk 0 0).ofLp 0 := by
        rw [cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl, channelBeamInner_def, Fin.sum_univ_two]
        simp
      have hx0 : (bfUpdate sys wk θk 0 0).ofLp 0 = 0 := by
        rw [hc] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      change (bfMatrixPsi sys wk θk).mulVec ((bfUpdate sys wk θk 0 0).ofLp) 0 =
          (bfTotalLinear sys wk θk 0).ofLp 0 at hcoord0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM01, hx0] at hcoord0
      simp only [mul_zero] at hcoord0
      have hb0_pos : 0 < ((bfTotalLinear sys wk θk 0).ofLp 0).re := by
        rw [bfTotalLinear_def]
        simp only [Fin.sum_univ_two, bfCoeffBEntry_def, ↓reduceIte,
          show (0 : Fin 2) ≠ 1 from by decide]
        change (0 : ℝ) < (((iterWeight sys wk θk 0 : ℂ) • bfCoeffB1 sys wk θk 0).ofLp 0 +
          ((iterWeight sys wk θk 1 : ℂ) • bfCoeffB2 sys wk θk 1 0).ofLp 0).re
        have hb1_val : (bfCoeffB1 sys wk θk 0).ofLp 0 =
            ((2 * 2 / interferenceNoise sys wk θk 0 : ℝ) : ℂ) := by
          rw [bfCoeffB1_def, PiLp.smul_apply, smul_eq_mul, channelGramVec_apply,
            cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
          simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
          ring
        have hb2_val : (bfCoeffB2 sys wk θk 1 0).ofLp 0 = 0 := by
          rw [bfCoeffB2_def, PiLp.smul_apply, smul_eq_mul, channelGramVec_apply,
            cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
          simp
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hb1_val, hb2_val]
        have hw0 := iterWeight_pos hr 0
        have hα0 := hα 0
        rw [hα0]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero,
          add_zero, Complex.mul_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.re_ofNat,
          Complex.im_ofNat, sub_zero, Complex.ofReal_im, Complex.div_ofReal_im, Complex.mul_im,
          zero_mul, zero_div]
        positivity
      rw [← hcoord0] at hb0_pos
      simp at hb0_pos
    · change channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
          (bfUpdate sys wk θk 0 1) = 0 at hzero
      have hcoord1 := hcoord 1
      have hc : channelBeamInner (cascadedChannel (sys.hBR 1) sys.HBR θk)
          (bfUpdate sys wk θk 0 1) = 2 * (bfUpdate sys wk θk 0 1).ofLp 1 := by
        rw [cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl, channelBeamInner_def, Fin.sum_univ_two]
        simp
      have hx1 : (bfUpdate sys wk θk 0 1).ofLp 1 = 0 := by
        rw [hc] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      change (bfMatrixPsi sys wk θk).mulVec ((bfUpdate sys wk θk 0 1).ofLp) 1 =
          (bfTotalLinear sys wk θk 1).ofLp 1 at hcoord1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, hx1] at hcoord1
      simp only [mul_zero] at hcoord1
      have hb1_pos : 0 < ((bfTotalLinear sys wk θk 1).ofLp 1).re := by
        rw [bfTotalLinear_def]
        simp only [Fin.sum_univ_two, bfCoeffBEntry_def, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 from by decide]
        change (0 : ℝ) < (((iterWeight sys wk θk 0 : ℂ) • bfCoeffB2 sys wk θk 0 1).ofLp 1 +
          ((iterWeight sys wk θk 1 : ℂ) • bfCoeffB1 sys wk θk 1).ofLp 1).re
        have hb1_val : (bfCoeffB1 sys wk θk 1).ofLp 1 =
            ((2 * 2 / interferenceNoise sys wk θk 1 : ℝ) : ℂ) := by
          rw [bfCoeffB1_def, PiLp.smul_apply, smul_eq_mul, channelGramVec_apply,
            cascaded_twoByTwo_one (1 / 100) 1 10 θk rfl]
          simp [wk, channelBeamInner_def, Fin.sum_univ_two, witnessVec2_zero, witnessVec2_one]
          ring
        have hb2_val : (bfCoeffB2 sys wk θk 0 1).ofLp 1 = 0 := by
          rw [bfCoeffB2_def, PiLp.smul_apply, smul_eq_mul, channelGramVec_apply,
            cascaded_twoByTwo_zero (1 / 100) 1 10 θk rfl]
          simp
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hb1_val, hb2_val]
        have hw1 := iterWeight_pos hr 1
        have hα1 := hα 1
        rw [hα1]
        simp only [mul_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          zero_add, Complex.mul_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.re_ofNat,
          Complex.im_ofNat, sub_zero, Complex.ofReal_im, Complex.div_ofReal_im, Complex.mul_im,
          zero_mul, add_zero, zero_div]
        positivity
      rw [← hcoord1] at hb1_pos
      simp at hb1_pos
  have hascent := algStep_weightedSum_nondecreasing hσ ha wk θk hr hvk hpow
    (le_refl 0) hPos0 (Or.inl rfl) hvko
  refine ⟨sys, wk, θk, hσ, ha, hr, hP, (isFeasiblePoint_iff sys wk θk).mpr ⟨hpow, hr⟩,
    hvk, hgm, ?_, hascent⟩
  intro μ hμ
  exact bfMatrixPsi_add_smul_one_posDef hσ ha wk θk hr hμ

end NonVacuityWitness

end Papers.arxiv_2207_11444

end
