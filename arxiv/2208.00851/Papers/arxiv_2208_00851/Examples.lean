module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chouaib Bencheikh Lehocine, Erik G. Ström,
   Fredrik Brännström, "Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed
   Worst-Case Propagation", arXiv:2208.00851 (v1), https://arxiv.org/abs/2208.00851. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00851.AOAVariation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Concrete Intended-Domain Witnesses (Sections II–VII)

This module instantiates the main theorems of Lehocine–Ström–Brännström (`arXiv:2208.00851v1`)
on genuine non-degenerate parameters from the paper's vehicular propagation scenarios, verifying
joint consistency of all theorem hypotheses under standard Lean axioms:

1. **Multi-antenna minimax optimality (`MultiAntenna`)**: $L = 2, K = 10, T = 0.1$ with
   non-unit complex antenna responses.
2. **Channel phase shift & design rule (`ChannelPhase`)**: parity classification for $K = 10$
   (even) and $K = 5$ (odd), and the highway LOS scenario at $d_x = 30\text{ m}$,
   $d_y = -4\text{ m}$, $\delta_{\mathrm{a}} = 0.5\text{ m}$, $\lambda = 0.05\text{ m}$,
   $\Delta_v = -50/3\text{ m/s}$ ($-60\text{ km/h}$), where $\alpha^\star = 10\pi$ keeps the
   effective phase inside the moderate-loss region while $\bar{\alpha} = 2\pi$ exceeds its
   safe radius.
3. **WINNER+B1 pathloss & Gaussian shadowing (`Pathloss`)**: exact `HasLaw` Gaussian shadowing
   MGF at $\sigma_{\mathrm{SH}} = 3$, derivative `hasDerivAt_avgPathGain`, positivity of all
   $K = 10$ affine Taylor weights, unique optimality of $\alpha^\star$, and comparison with
   $L_\Omega$.
4. **Non-isotropic $2\pi$-periodic antennas (`AOAVariation`)**: explicit far-field antenna pair
   attaining minimum total gain at $\phi_{\min} = \pi / 2$, demonstrating strict AOA gain over
   constant worst-case AOA alongside affine cross-term loss.

## Main declarations

* `Papers.arxiv_2208_00851.example_minimax_K10`
* `Papers.arxiv_2208_00851.example_designRule_K10_even`
* `Papers.arxiv_2208_00851.example_designRule_K5_odd`
* `Papers.arxiv_2208_00851.example_highway_channelPhase_K10`
* `Papers.arxiv_2208_00851.example_moderateLoss_K5_vs_K10`
* `Papers.arxiv_2208_00851.example_winnerB1_shadowing_mgf`
* `Papers.arxiv_2208_00851.example_winnerB1_pathloss_K10`
* `Papers.arxiv_2208_00851.sampleAntenna`
* `Papers.arxiv_2208_00851.example_aoa_nonIsotropic_K10`

## Source correspondence

* Section II (`eq:optim`, `eq:optimality:condition`): `example_minimax_K10`
* Sections IV & VII (`eq:design:rule`, `eq:alpha:star`, `eq:a:omega:taylor`, moderate-loss bound):
  `example_designRule_K10_even`, `example_designRule_K5_odd`, `example_highway_channelPhase_K10`,
  `example_moderateLoss_K5_vs_K10`
* Section V (`eq:PL:generic:w:sahdowing`, `eq:Euler:PL`, `eq:apl`, `eq:rulePL:ruleOmega`,
  same-lane midpoint ratio, Section V-D): `example_winnerB1_shadowing_mgf`,
  `example_winnerB1_pathloss_K10`
* Section VI (`eq:phi:min`, `eq:phi:var:gain`, `eq:J:phi:app`): `sampleAntenna`,
  `example_aoa_nonIsotropic_K10`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Complex Finset Set MeasureTheory ProbabilityTheory

section MultiAntennaWitness

/-- Concrete multi-antenna witness (`eq:optim`, `eq:optimality:condition`) for $L = 2$,
$K = 10$, $T = 0.1$, and directional antenna gains $g = (3 + 4\jmath, 1 - 2\jmath)$. -/
theorem example_minimax_K10 :
    let g : Fin 2 → ℂ := ![3 + 4 * Complex.I, 1 - 2 * Complex.I]
    let α : Fin 2 → ℝ := ![0, 10 * π]
    (∀ l m : Fin 2, l < m → (α m - α l) * (0.1 : ℝ) / 2 ∈ optimalPhaseSet 10) ∧
      (∀ ψ : Fin 2 → ℝ, crossTermJ 2 10 0.1 g α ψ = 0) ∧
      sSup ((fun α' : Fin 2 → ℝ ↦
        sInf ((fun ψ : Fin 2 → ℝ ↦ normSumSNR 2 10 0.1 g α' ψ) ''
          Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * π)))) '' Set.univ) = 150 := by
  intro g α
  have hmem : (10 * π) * (0.1 : ℝ) / 2 ∈ optimalPhaseSet 10 := by
    rw [mem_optimalPhaseSet_iff]
    refine ⟨⟨5, ?_⟩, ?_⟩
    · norm_num; ring
    · rw [mem_badPhaseSet_iff_sin_eq_zero]
      have harg : (10 * π) * (0.1 : ℝ) / 2 = π / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
      norm_num
  have hopt : ∀ l m : Fin 2, l < m → (α m - α l) * (0.1 : ℝ) / 2 ∈ optimalPhaseSet 10 :=
    optimal_two_antenna_slopes hmem
  have hJ : ∀ ψ : Fin 2 → ℝ, crossTermJ 2 10 0.1 g α ψ = 0 :=
    fun ψ ↦ crossTermJ_eq_zero_of_optimalSlope (by omega) g hopt ψ
  have hsup := sup_inf_normSumSNR_eq (L := 2) (K := 10) (by omega) (by omega)
    (T := 0.1) (by norm_num) g
  have hn0 : ‖g 0‖ ^ 2 = 25 := by
    have hsq : ‖(3 : ℂ) + 4 * Complex.I‖ ^ 2 = (3 : ℝ) ^ 2 + 4 ^ 2 := by
      have heq : (3 : ℂ) + 4 * Complex.I = ((3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.sq_norm, Complex.normSq_add_mul_I]
    simpa [g] using hsq.trans (by norm_num)
  have hn1 : ‖g 1‖ ^ 2 = 5 := by
    have hsq : ‖(1 : ℂ) - 2 * Complex.I‖ ^ 2 = (1 : ℝ) ^ 2 + (-2) ^ 2 := by
      have heq : (1 : ℂ) - 2 * Complex.I = ((1 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.sq_norm, Complex.normSq_add_mul_I]
    simpa [g] using hsq.trans (by norm_num)
  have hrhs : ((10 : ℕ) : ℝ) * (∑ l : Fin 2, ‖g l‖ ^ 2 / ((2 : ℕ) : ℝ)) = 150 := by
    rw [Fin.sum_univ_two, hn0, hn1]
    norm_num
  rw [hrhs] at hsup
  exact ⟨hopt, hJ, hsup⟩

end MultiAntennaWitness

section ChannelPhaseWitness

/-- Even-$K$ design rule witness (`eq:design:rule`, `eq:alpha:star`): for $K = 10$ and $T = 0.1$,
$\alpha^\star = 10\pi$ is the unique element of `designRuleSet 10 0.1` with safe radius $\pi / 2$,
strictly exceeding the safe radius $\pi / 10$ of $\bar{\alpha} = 2\pi$. -/
theorem example_designRule_K10_even :
    10 * π ∈ designRuleSet 10 0.1 ∧
      2 * π ∈ phaseSlopeSet 10 0.1 ∧
      worstCaseSafeRadius (10 * π) 0.1 = π / 2 ∧
      worstCaseSafeRadius (2 * π) 0.1 = π / 10 := by
  have heven : Even 10 := ⟨5, rfl⟩
  have hstar : 10 * π ∈ designRuleSet 10 0.1 := by
    rw [mem_designRuleSet_iff_even (by omega) (by norm_num) heven]
    norm_num; ring
  have hbar : 2 * π ∈ phaseSlopeSet 10 0.1 := by
    rw [mem_phaseSlopeSet_iff]
    refine ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    norm_num
  have hr1 : worstCaseSafeRadius (10 * π) 0.1 = π / 2 := by
    rw [worstCaseSafeRadius_def]
    have h1 : (10 * π) * (0.1 : ℝ) / 2 = π / 2 := by ring
    have h2 : π - π / 2 = π / 2 := by ring
    rw [h1, h2, min_self]
  have hr2 : worstCaseSafeRadius (2 * π) 0.1 = π / 10 := by
    rw [worstCaseSafeRadius_def]
    have h1 : (2 * π) * (0.1 : ℝ) / 2 = π / 10 := by ring
    have h2 : π - π / 10 = 9 * π / 10 := by ring
    rw [h1, h2, min_eq_left (by linarith [Real.pi_pos])]
  exact ⟨hstar, hbar, hr1, hr2⟩

/-- Odd-$K$ design rule witness (`eq:design:rule`, `eq:alpha:star`): for $K = 5$ and $T = 0.1$
($\frac{2\pi}{KT} = 4\pi$), both $\alpha_2 = 8\pi$ and $\alpha_3 = 12\pi$ belong to
`designRuleSet 5 0.1` with safe radius $2\pi / 5$. -/
theorem example_designRule_K5_odd :
    8 * π ∈ designRuleSet 5 0.1 ∧
      12 * π ∈ designRuleSet 5 0.1 ∧
      worstCaseSafeRadius (8 * π) 0.1 = 2 * π / 5 := by
  have hodd : Odd 5 := ⟨2, rfl⟩
  have h2 : 8 * π ∈ designRuleSet 5 0.1 := by
    rw [mem_designRuleSet_iff_odd (by omega) (by norm_num) hodd]
    left; norm_num; ring
  have h3 : 12 * π ∈ designRuleSet 5 0.1 := by
    rw [mem_designRuleSet_iff_odd (by omega) (by norm_num) hodd]
    right; norm_num; ring
  have hr : worstCaseSafeRadius (8 * π) 0.1 = 2 * π / 5 := by
    rw [worstCaseSafeRadius_def]
    have h1 : (8 * π) * (0.1 : ℝ) / 2 = 2 * π / 5 := by ring
    have h2' : π - 2 * π / 5 = 3 * π / 5 := by ring
    rw [h1, h2', min_eq_left (by linarith [Real.pi_pos])]
  exact ⟨h2, h3, hr⟩

/-- Physical highway LOS witness (`eq:a:omega:taylor`, `eq:design:rule`) at
$\lambda = 0.05\text{ m}$ ($f_c \approx 5.9\text{ GHz}$), $d_x = 30\text{ m}$,
$d_y = -4\text{ m}$, $\delta_{\mathrm{a}} = 0.5\text{ m}$ ($10\lambda$),
$\Delta_v = -50/3\text{ m/s}$ ($-60\text{ km/h}$), $t_0 = 0.45\text{ s}$, $K = 10$, and
$T = 0.1\text{ s}$: $a_\Omega T / 2$ exceeds the safe radius $\pi / 10$ of $\bar{\alpha} = 2\pi$,
yet $\alpha^\star = 10\pi$ keeps the effective phase inside $[\pi / 10, 9\pi / 10]$ with moderate
loss $L_\Omega \le \frac{1}{10\sin(\pi / 10)} < 1$. -/
theorem example_highway_channelPhase_K10 :
    let aOmega : ℝ := channelPhaseSlope 0.05 30 (-4) 0.5 (-50 / 3) 0.45
    HasDerivAt (channelPhaseShift 0.05 30 (-4) 0.5 (-50 / 3)) aOmega 0.45 ∧
      worstCaseSafeRadius (2 * π) 0.1 < |aOmega * 0.1 / 2| ∧
      (10 * π - aOmega) * 0.1 / 2 ∈ Set.Icc (π / (10 : ℝ)) (((10 : ℝ) - 1) * (π / (10 : ℝ))) ∧
      omegaLoss 10 ((10 * π - aOmega) * 0.1 / 2) ≤ 1 / ((10 : ℝ) * Real.sin (π / 10)) ∧
      omegaLoss 10 ((10 * π - aOmega) * 0.1 / 2) < 1 := by
  intro aOmega
  have h1_ne : (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (-4 - 0.5 / 2 : ℝ) ^ 2 ≠ 0 := by norm_num
  have h2_ne : (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (-4 + 0.5 / 2 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hderiv := hasDerivAt_channelPhaseShift 0.05 30 (-4) 0.5 (-50 / 3) 0.45 h1_ne h2_ne
  let u : ℝ := (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (-4 - 0.5 / 2 : ℝ) ^ 2
  let v : ℝ := (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (-4 + 0.5 / 2 : ℝ) ^ 2
  have hu_val : u = 524.3125 := by dsimp [u]; norm_num
  have hv_val : v = 520.3125 := by dsimp [v]; norm_num
  have hsu_gt : 22 < Real.sqrt u :=
    Real.lt_sqrt_of_sq_lt (by rw [hu_val]; norm_num)
  have hsv_gt : 22 < Real.sqrt v :=
    Real.lt_sqrt_of_sq_lt (by rw [hv_val]; norm_num)
  have hsu_lt : Real.sqrt u < 23 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by rw [hu_val]; norm_num)
  have hsv_lt : Real.sqrt v < 23 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by rw [hv_val]; norm_num)
  have hsu_pos : 0 < Real.sqrt u := by linarith
  have hsv_pos : 0 < Real.sqrt v := by linarith
  have hsum_pos : 0 < Real.sqrt u + Real.sqrt v := by linarith
  have hden_pos : 0 < Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by positivity
  have hrat : 1 / Real.sqrt u - 1 / Real.sqrt v =
      -4 / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
    have hsq : Real.sqrt v ^ 2 - Real.sqrt u ^ 2 = -4 := by
      rw [Real.sq_sqrt (by rw [hv_val]; norm_num), Real.sq_sqrt (by rw [hu_val]; norm_num),
        hu_val, hv_val]
      norm_num
    have hdiff : Real.sqrt v - Real.sqrt u = -4 / (Real.sqrt u + Real.sqrt v) := by
      rw [eq_div_iff hsum_pos.ne']
      linarith
    calc 1 / Real.sqrt u - 1 / Real.sqrt v
        = (Real.sqrt v - Real.sqrt u) / (Real.sqrt u * Real.sqrt v) := by
            field_simp [hsu_pos.ne', hsv_pos.ne']
      _ = -4 / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
            rw [hdiff, div_div]; ring
  have ha_eq : aOmega * 0.1 / 2 =
      3000 * π / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
    dsimp [aOmega]
    rw [channelPhaseSlope_def]
    have h225 : (30 + (-50 / 3 : ℝ) * 0.45) = 22.5 := by norm_num
    change 2 * π / 0.05 * (-50 / 3) *
        ((30 + (-50 / 3 : ℝ) * 0.45) / Real.sqrt u -
          (30 + (-50 / 3 : ℝ) * 0.45) / Real.sqrt v) * 0.1 / 2 = _
    rw [h225]
    have hsub : 22.5 / Real.sqrt u - 22.5 / Real.sqrt v =
        22.5 * (1 / Real.sqrt u - 1 / Real.sqrt v) := by ring
    rw [hsub, hrat]
    ring
  have ha_pos : 0 < aOmega * 0.1 / 2 := by
    rw [ha_eq]
    exact div_pos (mul_pos (by norm_num) Real.pi_pos) hden_pos
  have hden_gt : (21296 : ℝ) < Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    have h1 : (22 : ℝ) * 22 < Real.sqrt u * Real.sqrt v := by nlinarith
    have h2 : (44 : ℝ) < Real.sqrt u + Real.sqrt v := by linarith
    have h3 : (484 : ℝ) * 44 < (Real.sqrt u * Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
      nlinarith
    linarith
  have hden_lt : Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) < 24334 := by
    have h1 : Real.sqrt u * Real.sqrt v < 23 * 23 := by nlinarith
    have h2 : Real.sqrt u + Real.sqrt v < 46 := by linarith
    have h3 : (Real.sqrt u * Real.sqrt v) * (Real.sqrt u + Real.sqrt v) < 529 * 46 := by
      nlinarith [mul_pos hsu_pos hsv_pos]
    linarith
  have hbar_lt : worstCaseSafeRadius (2 * π) 0.1 < |aOmega * 0.1 / 2| := by
    rw [example_designRule_K10_even.2.2.2, abs_of_pos ha_pos, ha_eq, lt_div_iff₀ hden_pos]
    calc (π / 10) * (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v))
        < (π / 10) * 24334 := mul_lt_mul_of_pos_left hden_lt (by positivity)
      _ < 3000 * π := by linarith [Real.pi_pos]
  have hsafe_sub : |aOmega * 0.1 / 2| ≤ worstCaseSafeRadius (10 * π) 0.1 - π / (10 : ℝ) := by
    rw [example_designRule_K10_even.2.2.1, abs_of_pos ha_pos, ha_eq, div_le_iff₀ hden_pos]
    calc 3000 * π
        ≤ (π / 2 - π / 10) * 21296 := by linarith [Real.pi_pos]
      _ ≤ (π / 2 - π / 10) * (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) :=
          mul_le_mul_of_nonneg_left hden_gt.le (by linarith [Real.pi_pos])
  obtain ⟨hmem_mod, hloss_mod⟩ :=
    mem_moderateLoss_of_abs_le_safeRadius_sub (K := 10) (by omega) hsafe_sub
  have hsafe_lt : |aOmega * 0.1 / 2| < worstCaseSafeRadius (10 * π) 0.1 :=
    lt_of_le_of_lt hsafe_sub (by rw [example_designRule_K10_even.2.2.1]; linarith [Real.pi_pos])
  have hloss_lt := (not_mem_badPhaseSet_of_abs_lt_safeRadius (K := 10) (by omega) hsafe_lt).2.2
  have hmem_mod' : (10 * π - aOmega) * 0.1 / 2 ∈
      Set.Icc (π / (10 : ℝ)) (((10 : ℝ) - 1) * (π / (10 : ℝ))) := by
    simpa using hmem_mod
  exact ⟨hderiv, hbar_lt, hmem_mod', hloss_mod, hloss_lt⟩

/-- Moderate-loss bound decreases strictly from $K = 5$ to $K = 10$. -/
theorem example_moderateLoss_K5_vs_K10 :
    1 / ((10 : ℝ) * Real.sin (π / 10)) < 1 / ((5 : ℝ) * Real.sin (π / 5)) := by
  simpa using inv_nat_mul_sin_pi_div_strictAnti (K₁ := 5) (K₂ := 10) (by omega) (by omega)

end ChannelPhaseWitness

section PathlossWitness

/-- Exact WINNER+B1 Gaussian shadowing expectation (`eq:Euler:PL`) for
$\sigma_{\mathrm{SH}} = 3$, $d_{\mathrm{ref}} = 3$, $A_0 = 10^{5.32}$, and $n_e = 2.27$ on the
canonical Gaussian law `gaussianReal 0 (Real.toNNReal (3 ^ 2))`. -/
theorem example_winnerB1_shadowing_mgf :
    let P : Measure ℝ := gaussianReal 0 (Real.toNNReal ((3 : ℝ) ^ 2))
    let A0 : ℝ := (10 : ℝ) ^ (5.32 : ℝ)
    ∫ x, pathGain A0 3 2.27 22.5 x ∂P = shadowingFactor 3 * A0 * (3 / 22.5) ^ (2.27 : ℝ) :=
  expected_pathGain_eq ((10 : ℝ) ^ (5.32 : ℝ)) 3 2.27 22.5 HasLaw.id

/-- Joint intended-domain witness for time-varying pathloss (`eq:apl`, `eq:S:OmLpl`,
`eq:rulePL:ruleOmega`) under the WINNER+B1 parameters
($d_{\mathrm{ref}} = 3$, $A_0 = 10^{5.32}$, $n_e = 2.27$, $\sigma_{\mathrm{SH}} = 3$) at
$d_x = 30\text{ m}$, $d_y = 0$, $\Delta_v = -50/3\text{ m/s}$, $t_0 = 0.45\text{ s}$,
$K = 10$, $T = 0.1\text{ s}$: all affine weights remain strictly positive, $\alpha^\star = 10\pi$
is the unique minimizer of $L_{\mathrm{PL}}(\alpha T / 2)$ over $\mathcal{A}^\star$, the
same-lane midpoint ratio $|c_2 / c_1|$ evaluates to $(2.27 \cdot \frac{50}{3} / 22.5) \cdot 0.05$,
and $L_\Omega \le L_{\mathrm{PL}}$. -/
theorem example_winnerB1_pathloss_K10 :
    let μX : ℝ := shadowingFactor 3
    let A0 : ℝ := (10 : ℝ) ^ (5.32 : ℝ)
    let aPL : ℝ := avgPathGainSlope μX A0 3 2.27 30 0 (-50 / 3) 0.45
    let bPL : ℝ := avgPathGain μX A0 3 2.27 30 0 (-50 / 3) 0.45 - aPL * 0.45
    HasDerivAt (avgPathGain μX A0 3 2.27 30 0 (-50 / 3)) aPL 0.45 ∧
      (∀ k : ℕ, k < 10 → 0 < bPL + aPL * (k : ℝ) * 0.1) ∧
      (∀ α' ∈ phaseSlopeSet 10 0.1,
        plLoss 10 0.1 bPL aPL (10 * π * 0.1 / 2) ≤ plLoss 10 0.1 bPL aPL (α' * 0.1 / 2)) ∧
      |affineSlopeHalf 0.1 aPL / plMeanWeight 10 0.1 bPL aPL| =
        2.27 * (50 / 3) / 22.5 * 0.05 ∧
      omegaLoss 10 (10 * π * 0.1 / 2) ≤ plLoss 10 0.1 bPL aPL (10 * π * 0.1 / 2) := by
  intro μX A0 aPL bPL
  have hd_ne : (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hderiv := hasDerivAt_avgPathGain μX A0 3 2.27 30 0 (-50 / 3) 0.45 (by norm_num) hd_ne
  have hμ : 0 < μX := shadowingFactor_pos 3
  have hA0 : 0 < A0 := Real.rpow_pos_of_pos (by norm_num) _
  have hd_eq : pathDistance 30 0 (-50 / 3) 0.45 = 22.5 := by
    rw [pathDistance_def]
    have hs : (30 + (-50 / 3 : ℝ) * 0.45) ^ 2 + (0 : ℝ) ^ 2 = 22.5 ^ 2 := by norm_num
    rw [hs, Real.sqrt_sq (by norm_num)]
  let C : ℝ := avgPathGain μX A0 3 2.27 30 0 (-50 / 3) 0.45
  have hC_val : C = μX * A0 * (3 / 22.5) ^ (2.27 : ℝ) := by
    dsimp [C]
    rw [avgPathGain_def, hd_eq]
  have hC_pos : 0 < C := by
    rw [hC_val]
    exact mul_pos (mul_pos hμ hA0) (Real.rpow_pos_of_pos (by norm_num) _)
  have ha_eq : aPL = C * (227 / 135) := by
    dsimp [aPL]
    rw [avgPathGainSlope_def, hC_val, hd_eq, Real.div_rpow (by norm_num) (by norm_num) 2.27]
    have hadd2 : (22.5 : ℝ) ^ ((2.27 : ℝ) + 2) = (22.5 : ℝ) ^ (2.27 : ℝ) * (22.5 : ℝ) ^ 2 := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have h225 : (22.5 : ℝ) ^ (2.27 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [hadd2]
    field_simp [h225]
    ring
  have ha_ne : aPL ≠ 0 := by rw [ha_eq]; positivity
  have hpos : ∀ k : ℕ, k < 10 → 0 < bPL + aPL * (k : ℝ) * 0.1 := by
    intro k _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlin : bPL + aPL * (k : ℝ) * 0.1 =
        C * (1 + (227 / 135 : ℝ) * ((k : ℝ) * 0.1 - 0.45)) := by
      dsimp [bPL]
      change C - aPL * 0.45 + aPL * (k : ℝ) * 0.1 = _
      rw [ha_eq]
      ring
    rw [hlin]
    refine mul_pos hC_pos ?_
    nlinarith
  have hstar_mem : 10 * π ∈ phaseSlopeSet 10 0.1 := example_designRule_K10_even.1.1
  have hmin : ∀ α' ∈ phaseSlopeSet 10 0.1,
      plLoss 10 0.1 bPL aPL (10 * π * 0.1 / 2) ≤ plLoss 10 0.1 bPL aPL (α' * 0.1 / 2) :=
    (plLoss_min_iff_designRuleSet (K := 10) (by omega) (T := 0.1) (by norm_num)
      ha_ne hpos hstar_mem).mpr example_designRule_K10_even.1
  have hratio := abs_plSlopeHalf_div_plMeanWeight_eq (K := 10) (T := 0.1) (μX := μX) (A0 := A0)
    (dRef := 3) (ne := 2.27) (dx := 30) (dv := -50 / 3) (by norm_num) hμ.ne' hA0.ne'
    (by norm_num) (by norm_num) (by norm_num)
  have ht0 : ((10 : ℝ) - 1) * (0.1 : ℝ) / 2 = 0.45 := by norm_num
  have hrat_eq : 2.27 * |-50 / 3| / |30 + (-50 / 3 : ℝ) * 0.45| * (0.1 / 2) =
      2.27 * (50 / 3) / 22.5 * 0.05 := by
    norm_num
  have hratio' : |affineSlopeHalf 0.1 aPL / plMeanWeight 10 0.1 bPL aPL| =
      2.27 * (50 / 3) / 22.5 * 0.05 := by
    dsimp [aPL, bPL]
    simpa [ht0, hrat_eq] using hratio
  have hcmp := omegaLoss_le_plLoss (K := 10) (by omega) (T := 0.1) (by norm_num) hpos
    (10 * π * 0.1 / 2)
  exact ⟨hderiv, hpos, hmin, hratio', hcmp⟩

end PathlossWitness

section AOAWitness

/-- Concrete $2\pi$-periodic non-isotropic far-field antenna pair with total azimuthal gain
$\sum_{l=0}^1 |g_l(\theta)|^2 / 2 = 4 + \cos^2\theta$, attaining its global minimum $4$ at
$\phi_{\min} = \pi / 2$. -/
noncomputable def sampleAntenna (l : Fin 2) (θ : ℝ) : ℂ :=
  if l = 0 then
    ((2 + Real.cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * ((0.2 * Real.sin θ : ℝ) : ℂ))
  else
    ((2 - Real.cos θ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0.2 * Real.sin θ : ℝ) : ℂ))

lemma sampleAntenna_norm_zero (θ : ℝ) : ‖sampleAntenna 0 θ‖ = 2 + Real.cos θ := by
  simp only [sampleAntenna, ↓reduceIte, norm_mul]
  have hre : 0 ≤ 2 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hexp : Complex.I * ((0.2 * Real.sin θ : ℝ) : ℂ) = ((0.2 * Real.sin θ : ℝ) : ℂ) *
      Complex.I := by ring
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre, hexp, Complex.norm_exp_ofReal_mul_I,
    mul_one]

lemma sampleAntenna_norm_one (θ : ℝ) : ‖sampleAntenna 1 θ‖ = 2 - Real.cos θ := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [sampleAntenna, hne, ↓reduceIte, norm_mul]
  have hre : 0 ≤ 2 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hexp : -Complex.I * ((0.2 * Real.sin θ : ℝ) : ℂ) =
      ((-(0.2 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre, hexp, Complex.norm_exp_ofReal_mul_I,
    mul_one]

lemma sampleAntenna_periodic (l : Fin 2) (θ : ℝ) :
    ‖sampleAntenna l (θ + 2 * π)‖ = ‖sampleAntenna l θ‖ := by
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
  · rw [sampleAntenna_norm_zero, sampleAntenna_norm_zero, Real.cos_add_two_pi]
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    change ‖sampleAntenna 1 (θ + 2 * π)‖ = ‖sampleAntenna 1 θ‖
    rw [sampleAntenna_norm_one, sampleAntenna_norm_one, Real.cos_add_two_pi]

lemma sampleAntenna_gain_eq (θ : ℝ) :
    ∑ l : Fin 2, ‖sampleAntenna l θ‖ ^ 2 / 2 = 4 + Real.cos θ ^ 2 := by
  rw [Fin.sum_univ_two, sampleAntenna_norm_zero, sampleAntenna_norm_one]
  ring

/-- Concrete non-isotropic AOA witness (`eq:phi:min`, `eq:phi:var:gain`, `eq:J:phi:app`) for
$K = 10$ and $T = 0.1$: for any trajectory $\phi$, `aoaGainSum 10 sampleAntenna φ ≥ 40`, strictly
exceeding `40` on the varying trajectory $\phi_k = \pi / 2 + 0.01 k$, while time-varying affine
gain product $(3.5 + 0.04 k T)$ yields strictly negative cross-term infimum. -/
theorem example_aoa_nonIsotropic_K10 :
    IsMinOn (fun θ ↦ ∑ l : Fin 2, ‖sampleAntenna l θ‖ ^ 2 / 2) (Set.Ico 0 (2 * π)) (π / 2) ∧
      (∀ φ : ℕ → ℝ, 40 ≤ aoaGainSum 10 sampleAntenna φ) ∧
      (40 < aoaGainSum 10 sampleAntenna (fun k ↦ π / 2 + 0.01 * (k : ℝ))) ∧
      sInf ((fun y ↦ aoaAffineCrossTerm 10 0.1 3.5 0.04 (π / 2) y) '' Set.Ico 0 (2 * π)) < 0 := by
  have hmin : IsMinOn (fun θ ↦ ∑ l : Fin 2, ‖sampleAntenna l θ‖ ^ 2 / 2)
      (Set.Ico 0 (2 * π)) (π / 2) := by
    intro θ _
    change (∑ l : Fin 2, ‖sampleAntenna l (π / 2)‖ ^ 2 / 2) ≤
      ∑ l : Fin 2, ‖sampleAntenna l θ‖ ^ 2 / 2
    rw [sampleAntenna_gain_eq, sampleAntenna_gain_eq, Real.cos_pi_div_two, zero_pow two_ne_zero,
      add_zero]
    linarith [sq_nonneg (Real.cos θ)]
  have hge : ∀ φ : ℕ → ℝ, 40 ≤ aoaGainSum 10 sampleAntenna φ := by
    intro φ
    have hbound := aoa_gain_ge_worstCase_periodic 10 sampleAntenna φ (π / 2)
      sampleAntenna_periodic hmin
    have hval : ((10 : ℕ) : ℝ) * (∑ l : Fin 2, ‖sampleAntenna l (π / 2)‖ ^ 2 / 2) = 40 := by
      rw [sampleAntenna_gain_eq, Real.cos_pi_div_two]
      norm_num
    linarith
  have hstrict : 40 < aoaGainSum 10 sampleAntenna (fun k ↦ π / 2 + 0.01 * (k : ℝ)) := by
    rw [aoaGainSum_def]
    simp_rw [sampleAntenna_gain_eq]
    have hsplit : ∑ k ∈ Finset.range 10, (4 + Real.cos (π / 2 + 0.01 * (k : ℝ)) ^ 2) =
        40 + ∑ k ∈ Finset.range 10, Real.cos (π / 2 + 0.01 * (k : ℝ)) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsplit]
    have hmem1 : (1 : ℕ) ∈ Finset.range 10 := Finset.mem_range.mpr (by omega)
    have hcos1 : 0 < Real.cos (π / 2 + 0.01 * ((1 : ℕ) : ℝ)) ^ 2 := by
      have harg : π / 2 + 0.01 * ((1 : ℕ) : ℝ) = 0.01 + π / 2 := by norm_num; ring
      rw [harg, Real.cos_add_pi_div_two, neg_sq]
      exact sq_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
    have hsum_pos : 0 < ∑ k ∈ Finset.range 10, Real.cos (π / 2 + 0.01 * (k : ℝ)) ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨1, hmem1, hcos1⟩
    linarith
  have hpos_aoa : ∀ k : ℕ, k < 10 → (0 : ℝ) < 3.5 + 0.04 * (k : ℝ) * 0.1 := by
    intro k _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hneg := sInf_aoaAffineCrossTerm_neg (K := 10) (by omega) (T := 0.1) (bPhi := 3.5)
    (aPhi := 0.04) (by norm_num) (by norm_num) hpos_aoa (π / 2)
  exact ⟨hmin, hge, hstrict, hneg⟩

end AOAWitness

end Papers.arxiv_2208_00851
