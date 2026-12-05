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

public import Papers.arxiv_2208_00851.MultiAntenna
public import Papers.arxiv_2208_00851.AffineLoss

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Channel Phase Variation Effects (Sections III–IV)

This module formalizes the highway channel-phase model and loss analysis from Sections III and IV
of Lehocine–Ström–Brännström (`arXiv:2208.00851v1`) under standard Lean axioms:

1. **LOS channel phase shift model**: `channelPhaseShift` (`eq:omega:full`),
   `channelPhaseSlope` (`eq:a:omega:taylor`), derivative `hasDerivAt_channelPhaseShift`,
   odd symmetry in $d_y$, and vanishing when $d_y = 0$ or $\delta_{\mathrm{a}} = 0$.
2. **Isotropic sum-SNR and loss function**: `omegaCrossTerm` (`eq:J:omega`), `omegaSumSNR`
   (`eq:S:iso`), `omegaLoss` (`eq:loss:omega`), equivalence with `packetSNR` and `affineLoss`,
   and all properties of `lemma:loss`.
3. **Moderate-loss upper bound, lobe monotonicity, and asymptotics**: lobe-maxima monotonicity
   across steps of $\pi / K$ on $(0, \pi / 2]$ and $[\pi / 2, \pi)$, moderate-loss bound
   $L_\Omega(x) \le \frac{1}{K \sin(\pi / K)}$ on $[\pi / K, (K - 1) \pi / K]$, strict
   monotonicity in $K \ge 2$, and convergence to $1 / \pi$.
4. **Robust phase-slope design rule**: `designRuleSet` (`eq:design:rule`), exact parity
   classification `mem_designRuleSet_iff_even` and `mem_designRuleSet_iff_odd` (`eq:alpha:star`),
   and safe-margin optimality theorems.

## Main declarations

* `Papers.arxiv_2208_00851.channelPhaseShift`, `Papers.arxiv_2208_00851.channelPhaseSlope`
* `Papers.arxiv_2208_00851.hasDerivAt_channelPhaseShift`
* `Papers.arxiv_2208_00851.channelPhaseShift_neg_dy`,
  `Papers.arxiv_2208_00851.channelPhaseSlope_neg_dy`,
  `Papers.arxiv_2208_00851.channelPhaseShift_zero_dy`,
  `Papers.arxiv_2208_00851.channelPhaseSlope_zero_dy`,
  `Papers.arxiv_2208_00851.channelPhaseShift_zero_deltaA`,
  `Papers.arxiv_2208_00851.channelPhaseSlope_zero_deltaA`
* `Papers.arxiv_2208_00851.omegaCrossTerm`, `Papers.arxiv_2208_00851.omegaSumSNR`,
  `Papers.arxiv_2208_00851.omegaLoss`
* `Papers.arxiv_2208_00851.omegaCrossTerm_eq_affineCrossTerm`,
  `Papers.arxiv_2208_00851.omegaLoss_eq_affineLoss`,
  `Papers.arxiv_2208_00851.normSumSNR_two_isotropic_eq`,
  `Papers.arxiv_2208_00851.sumPacketSNR_two_affine_omega_eq`,
  `Papers.arxiv_2208_00851.sInf_omegaSumSNR_eq`
* `Papers.arxiv_2208_00851.omegaLoss_eq_one_of_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.omegaLoss_eq_abs_dirichletQuotient_div`,
  `Papers.arxiv_2208_00851.omegaLoss_periodic_pi`,
  `Papers.arxiv_2208_00851.omegaLoss_sym_pi_div_two`,
  `Papers.arxiv_2208_00851.omegaLoss_nonneg`, `Papers.arxiv_2208_00851.omegaLoss_le_one`,
  `Papers.arxiv_2208_00851.omegaLoss_eq_zero_iff`
* `Papers.arxiv_2208_00851.omegaLoss_lobe_step_le`,
  `Papers.arxiv_2208_00851.omegaLoss_lobe_step_lt`,
  `Papers.arxiv_2208_00851.omegaLoss_lobe_step_ge_right`,
  `Papers.arxiv_2208_00851.omegaLoss_le_inv_mul_sin_pi_div`,
  `Papers.arxiv_2208_00851.sin_div_strictAntiOn_Ioc`,
  `Papers.arxiv_2208_00851.inv_nat_mul_sin_pi_div_strictAnti`,
  `Papers.arxiv_2208_00851.tendsto_inv_nat_mul_sin_pi_div`
* `Papers.arxiv_2208_00851.designRuleSet`, `Papers.arxiv_2208_00851.worstCaseSafeRadius`
* `Papers.arxiv_2208_00851.mem_designRuleSet_iff_even`,
  `Papers.arxiv_2208_00851.mem_designRuleSet_iff_odd`,
  `Papers.arxiv_2208_00851.designRuleSet_nonempty`,
  `Papers.arxiv_2208_00851.designRuleSet_maximizes_safeRadius`,
  `Papers.arxiv_2208_00851.worstCaseSafeRadius_le_abs_sub_mul_pi`,
  `Papers.arxiv_2208_00851.not_mem_badPhaseSet_of_abs_lt_safeRadius`,
  `Papers.arxiv_2208_00851.mem_moderateLoss_of_abs_le_safeRadius_sub`

## Source correspondence

* `eq:omega:full`, `eq:a:omega:taylor`: `channelPhaseShift`, `channelPhaseSlope`,
  `hasDerivAt_channelPhaseShift`
* `eq:J:omega`, `eq:S:iso`, `eq:S:min`, `eq:loss:omega`: `omegaCrossTerm`, `omegaSumSNR`,
  `omegaLoss`, `sumPacketSNR_two_affine_omega_eq`, `sInf_omegaSumSNR_eq`
* `lemma:loss`: `omegaLoss_eq_one_of_mem_badPhaseSet`, `omegaLoss_eq_abs_dirichletQuotient_div`,
  `omegaLoss_periodic_pi`, `omegaLoss_sym_pi_div_two`, `omegaLoss_nonneg`, `omegaLoss_le_one`,
  `omegaLoss_eq_zero_iff`
* Section IV-C lobe monotonicity and moderate-loss bound: `omegaLoss_lobe_step_le`,
  `omegaLoss_lobe_step_lt`, `omegaLoss_lobe_step_ge_right`, `omegaLoss_le_inv_mul_sin_pi_div`,
  `inv_nat_mul_sin_pi_div_strictAnti`, `tendsto_inv_nat_mul_sin_pi_div`
* `eq:design:rule`, `eq:alpha:star`: `designRuleSet`, `mem_designRuleSet_iff_even`,
  `mem_designRuleSet_iff_odd`, `designRuleSet_maximizes_safeRadius`,
  `worstCaseSafeRadius_le_abs_sub_mul_pi`, `not_mem_badPhaseSet_of_abs_lt_safeRadius`,
  `mem_moderateLoss_of_abs_le_safeRadius_sub`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Finset Set Filter

section ChannelPhaseModel

/-- Relative channel phase shift $\Omega(t) = \frac{2\pi}{\lambda}(d_1(t) - d_0(t))$ under LOS
highway geometry (`eq:omega:full`). -/
noncomputable def channelPhaseShift (lam dx dy deltaA dv t : ℝ) : ℝ :=
  2 * π / lam *
    (Real.sqrt ((dx + dv * t) ^ 2 + (dy - deltaA / 2) ^ 2) -
      Real.sqrt ((dx + dv * t) ^ 2 + (dy + deltaA / 2) ^ 2))

lemma channelPhaseShift_def (lam dx dy deltaA dv t : ℝ) :
    channelPhaseShift lam dx dy deltaA dv t =
      2 * π / lam *
        (Real.sqrt ((dx + dv * t) ^ 2 + (dy - deltaA / 2) ^ 2) -
          Real.sqrt ((dx + dv * t) ^ 2 + (dy + deltaA / 2) ^ 2)) := rfl

/-- First-order Taylor slope $a_\Omega$ of $\Omega(t)$ around $t = t_0$ (`eq:a:omega:taylor`). -/
noncomputable def channelPhaseSlope (lam dx dy deltaA dv t0 : ℝ) : ℝ :=
  2 * π / lam * dv *
    ((dx + dv * t0) / Real.sqrt ((dx + dv * t0) ^ 2 + (dy - deltaA / 2) ^ 2) -
      (dx + dv * t0) / Real.sqrt ((dx + dv * t0) ^ 2 + (dy + deltaA / 2) ^ 2))

lemma channelPhaseSlope_def (lam dx dy deltaA dv t0 : ℝ) :
    channelPhaseSlope lam dx dy deltaA dv t0 =
      2 * π / lam * dv *
        ((dx + dv * t0) / Real.sqrt ((dx + dv * t0) ^ 2 + (dy - deltaA / 2) ^ 2) -
          (dx + dv * t0) / Real.sqrt ((dx + dv * t0) ^ 2 + (dy + deltaA / 2) ^ 2)) := rfl

/-- Derivative of $\Omega(t)$ at $t_0$ equals `channelPhaseSlope` (`eq:a:omega:taylor`). -/
theorem hasDerivAt_channelPhaseShift (lam dx dy deltaA dv t0 : ℝ)
    (h1 : (dx + dv * t0) ^ 2 + (dy - deltaA / 2) ^ 2 ≠ 0)
    (h2 : (dx + dv * t0) ^ 2 + (dy + deltaA / 2) ^ 2 ≠ 0) :
    HasDerivAt (channelPhaseShift lam dx dy deltaA dv)
      (channelPhaseSlope lam dx dy deltaA dv t0) t0 := by
  have hlin : HasDerivAt (fun t ↦ dx + dv * t) dv t0 := by
    have hmul : HasDerivAt (fun t ↦ dv * t) dv t0 := by
      simpa using (hasDerivAt_id t0).const_mul dv
    simpa using hmul.const_add dx
  have hsq : HasDerivAt (fun t ↦ (dx + dv * t) ^ 2) (2 * (dx + dv * t0) * dv) t0 := by
    convert hlin.pow 2 using 1
    ring
  have hr1 : HasDerivAt (fun t ↦ Real.sqrt ((dx + dv * t) ^ 2 + (dy - deltaA / 2) ^ 2))
      (2 * (dx + dv * t0) * dv /
        (2 * Real.sqrt ((dx + dv * t0) ^ 2 + (dy - deltaA / 2) ^ 2))) t0 :=
    (hsq.add_const ((dy - deltaA / 2) ^ 2)).sqrt h1
  have hr2 : HasDerivAt (fun t ↦ Real.sqrt ((dx + dv * t) ^ 2 + (dy + deltaA / 2) ^ 2))
      (2 * (dx + dv * t0) * dv /
        (2 * Real.sqrt ((dx + dv * t0) ^ 2 + (dy + deltaA / 2) ^ 2))) t0 :=
    (hsq.add_const ((dy + deltaA / 2) ^ 2)).sqrt h2
  have hdiff := (hr1.sub hr2).const_mul (2 * π / lam)
  have hfun : channelPhaseShift lam dx dy deltaA dv = fun y ↦
      2 * π / lam *
        ((fun t ↦ Real.sqrt ((dx + dv * t) ^ 2 + (dy - deltaA / 2) ^ 2)) -
          fun t ↦ Real.sqrt ((dx + dv * t) ^ 2 + (dy + deltaA / 2) ^ 2)) y := rfl
  have hslope : channelPhaseSlope lam dx dy deltaA dv t0 =
      2 * π / lam *
        (2 * (dx + dv * t0) * dv /
            (2 * Real.sqrt ((dx + dv * t0) ^ 2 + (dy - deltaA / 2) ^ 2)) -
          2 * (dx + dv * t0) * dv /
            (2 * Real.sqrt ((dx + dv * t0) ^ 2 + (dy + deltaA / 2) ^ 2))) := by
    rw [channelPhaseSlope_def]
    ring
  rw [hfun, hslope]
  exact hdiff

/-- Odd symmetry of $\Omega(t)$ in lateral displacement $d_y$. -/
theorem channelPhaseShift_neg_dy (lam dx dy deltaA dv t : ℝ) :
    channelPhaseShift lam dx (-dy) deltaA dv t =
      -channelPhaseShift lam dx dy deltaA dv t := by
  rw [channelPhaseShift, channelPhaseShift]
  have hs1 : (-dy - deltaA / 2) ^ 2 = (dy + deltaA / 2) ^ 2 := by ring
  have hs2 : (-dy + deltaA / 2) ^ 2 = (dy - deltaA / 2) ^ 2 := by ring
  rw [hs1, hs2]
  ring

/-- Odd symmetry of $a_\Omega$ in lateral displacement $d_y$. -/
theorem channelPhaseSlope_neg_dy (lam dx dy deltaA dv t0 : ℝ) :
    channelPhaseSlope lam dx (-dy) deltaA dv t0 =
      -channelPhaseSlope lam dx dy deltaA dv t0 := by
  rw [channelPhaseSlope, channelPhaseSlope]
  have hs1 : (-dy - deltaA / 2) ^ 2 = (dy + deltaA / 2) ^ 2 := by ring
  have hs2 : (-dy + deltaA / 2) ^ 2 = (dy - deltaA / 2) ^ 2 := by ring
  rw [hs1, hs2]
  ring

/-- When both vehicles are in the same lane ($d_y = 0$), $\Omega(t) = 0$. -/
theorem channelPhaseShift_zero_dy (lam dx deltaA dv t : ℝ) :
    channelPhaseShift lam dx 0 deltaA dv t = 0 := by
  rw [channelPhaseShift]
  have hs : (0 - deltaA / 2) ^ 2 = (0 + deltaA / 2) ^ 2 := by ring
  rw [hs, sub_self, mul_zero]

/-- When both vehicles are in the same lane ($d_y = 0$), $a_\Omega = 0$. -/
theorem channelPhaseSlope_zero_dy (lam dx deltaA dv t0 : ℝ) :
    channelPhaseSlope lam dx 0 deltaA dv t0 = 0 := by
  rw [channelPhaseSlope]
  have hs : (0 - deltaA / 2) ^ 2 = (0 + deltaA / 2) ^ 2 := by ring
  rw [hs, sub_self, mul_zero]

/-- Zero antenna separation ($\delta_{\mathrm{a}} = 0$) gives $\Omega(t) = 0$. -/
theorem channelPhaseShift_zero_deltaA (lam dx dy dv t : ℝ) :
    channelPhaseShift lam dx dy 0 dv t = 0 := by
  simp [channelPhaseShift]

/-- Zero antenna separation ($\delta_{\mathrm{a}} = 0$) gives $a_\Omega = 0$. -/
theorem channelPhaseSlope_zero_deltaA (lam dx dy dv t0 : ℝ) :
    channelPhaseSlope lam dx dy 0 dv t0 = 0 := by
  simp [channelPhaseSlope]

end ChannelPhaseModel

section OmegaLoss

/-- Isotropic cross-correlation sum $J_\Omega(x, y) = \sum_{k=0}^{K-1} \cos(y - 2 x k)$
(`eq:J:omega`). -/
noncomputable def omegaCrossTerm (K : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, Real.cos (y - 2 * x * (k : ℝ))

lemma omegaCrossTerm_def (K : ℕ) (x y : ℝ) :
    omegaCrossTerm K x y = ∑ k ∈ Finset.range K, Real.cos (y - 2 * x * (k : ℝ)) := rfl

/-- Normalized sum-SNR under channel phase variation $S_\Omega(x, y) = K + J_\Omega(x, y)$
(`eq:S:iso`). -/
noncomputable def omegaSumSNR (K : ℕ) (x y : ℝ) : ℝ :=
  (K : ℝ) + omegaCrossTerm K x y

lemma omegaSumSNR_def (K : ℕ) (x y : ℝ) :
    omegaSumSNR K x y = (K : ℝ) + omegaCrossTerm K x y := rfl

/-- Sum-SNR loss function $L_\Omega(x) = -\inf_{y \in [0, 2\pi)} \frac{J_\Omega(x, y)}{K}$
(`eq:loss:omega`). -/
noncomputable def omegaLoss (K : ℕ) (x : ℝ) : ℝ :=
  -sInf ((fun y ↦ omegaCrossTerm K x y / (K : ℝ)) '' Set.Ico 0 (2 * π))

lemma omegaLoss_def (K : ℕ) (x : ℝ) :
    omegaLoss K x = -sInf ((fun y ↦ omegaCrossTerm K x y / (K : ℝ)) '' Set.Ico 0 (2 * π)) := rfl

/-- $J_\Omega(x, y)$ coincides with `affineCrossTerm` at $(b, a) = (1, 0)$. -/
theorem omegaCrossTerm_eq_affineCrossTerm (K : ℕ) (T x y : ℝ) :
    omegaCrossTerm K x y = affineCrossTerm K T 1 0 x y := by
  rw [omegaCrossTerm, affineCrossTerm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- $L_\Omega(x)$ coincides with `affineLoss` at $(b, a) = (1, 0)$. -/
theorem omegaLoss_eq_affineLoss (K : ℕ) (T x : ℝ) :
    omegaLoss K x = affineLoss K T 1 0 x := by
  rw [omegaLoss, affineLoss_def]
  have hc : affineMeanWeight K T 1 0 = 1 := by
    rw [affineMeanWeight_def]
    ring
  simp_rw [omegaCrossTerm_eq_affineCrossTerm K T, hc, one_mul]

/-- Two-antenna ($L = 2$) isotropic specialization of `normSumSNR` gives `omegaSumSNR`
when $\Omega$ is time-invariant (`eq:S:iso:1st`). -/
theorem normSumSNR_two_isotropic_eq (K : ℕ) (T : ℝ) {g : Fin 2 → ℂ}
    (hg0 : ‖g 0‖ = 1) (hg1 : ‖g 1‖ = 1) (φ ψ₀ ψ₁ : ℝ) :
    normSumSNR 2 K T g ![0, φ] ![ψ₀, ψ₁] = omegaSumSNR K (φ * T / 2) (ψ₁ - ψ₀) := by
  rw [normSumSNR_def, crossTermJ_def, omegaSumSNR, omegaCrossTerm]
  have hG : (K : ℝ) * ∑ l : Fin 2, ‖g l‖ ^ 2 / ((2 : ℕ) : ℝ) = (K : ℝ) := by
    rw [Fin.sum_univ_two, hg0, hg1]
    norm_num
  have hfilter : Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} := by
    ext m; fin_cases m <;> simp
  have hfilter1 : Finset.univ.filter (fun m : Fin 2 ↦ (1 : Fin 2) < m) = ∅ := by
    ext m; fin_cases m <;> simp
  rw [hG, Fin.sum_univ_two, hfilter, hfilter1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hg0, hg1, one_mul, Nat.cast_ofNat]
  have h2 : (2 : ℝ) / 2 * ∑ k ∈ Finset.range K,
      Real.cos (ψ₁ - ψ₀ - (φ - 0) * (k : ℝ) * T) =
      ∑ k ∈ Finset.range K, Real.cos (ψ₁ - ψ₀ - 2 * (φ * T / 2) * (k : ℝ)) := by
    rw [div_self two_ne_zero, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [h2]

/-- Two-antenna ($L = 2$) isotropic normalized sum-SNR under affine channel-phase variation
$\psi_1(k T) = \hat{\psi}_1 + a_\Omega k T$ equals $S_\Omega(x, y)$ with
$x = (\alpha - a_\Omega) T / 2$ and $y = \hat{\psi}_1 - \psi_0$ (`eq:S:iso:1st`, `def:y:x`). -/
theorem sumPacketSNR_two_affine_omega_eq (K : ℕ) {Pr σn T : ℝ} (hPr : 0 < Pr) (hσ : 0 < σn)
    {g : Fin 2 → ℂ} (hg0 : ‖g 0‖ = 1) (hg1 : ‖g 1‖ = 1) (φ ψ₀ hatPsi1 aOmega : ℝ) :
    (σn ^ 2 / Pr) * ∑ k ∈ Finset.range K,
        packetSNR 2 Pr σn T g ![0, φ] ![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] k =
      omegaSumSNR K ((φ - aOmega) * T / 2) (hatPsi1 - ψ₀) := by
  have hnorm : ∀ k : ℕ,
      ‖∑ l : Fin 2, (‖g l‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] l -
          ![0, φ] l * (k : ℝ) * T : ℝ) : ℂ))‖ ^ 2 =
      2 + 2 * Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)) := by
    intro k
    let z : ℂ := Complex.exp (-Complex.I * (ψ₀ : ℂ)) +
      Complex.exp (-Complex.I * ((hatPsi1 + aOmega * (k : ℝ) * T - φ * (k : ℝ) * T : ℝ) : ℂ))
    have hz_eq : (∑ l : Fin 2, (‖g l‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] l -
          ![0, φ] l * (k : ℝ) * T : ℝ) : ℂ))) = z := by
      rw [Fin.sum_univ_two]
      simp [z, hg0, hg1]
    rw [hz_eq]
    have hz_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']
      norm_cast
    have hre : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by rw [hz_conj, Complex.ofReal_re]
    rw [hre]
    let θ₀ : ℝ := ψ₀
    let θ₁ : ℝ := hatPsi1 + aOmega * (k : ℝ) * T - φ * (k : ℝ) * T
    have hc : starRingEnd ℂ z =
        Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)) := by
      dsimp [z, θ₀, θ₁]
      rw [map_add, ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      simp [neg_neg]
    rw [hc]
    dsimp [z]
    change ((Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
      (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)))).re = _
    have hmul : (Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
        (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ))) =
        2 + Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
      have e0 : Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have e1 : Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have e01 : Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) =
          Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e10 : Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) =
          Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
            (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)))
          = Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
            Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) +
            Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
            Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) := by ring
        _ = 2 + Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
            rw [e0, e1, e01, e10]; ring
    rw [hmul]
    have hre1 : (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
    have hre2 : (Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      have : -Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ) = ((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Complex.add_re, Complex.add_re, Complex.re_ofNat, hre1, hre2]
    have harg : θ₁ - θ₀ = hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ) := by
      dsimp [θ₀, θ₁]; ring
    rw [harg]
    ring
  simp_rw [packetSNR_def, hnorm]
  have hcancel : (σn ^ 2 / Pr) * (Pr / (((2 : ℕ) : ℝ) * σn ^ 2)) = 1 / 2 := by
    norm_num
    field_simp [hPr.ne', hσ.ne']
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range K,
      (σn ^ 2 / Pr) * (Pr / (((2 : ℕ) : ℝ) * σn ^ 2) *
        (2 + 2 * Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)))) =
      1 + Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)) := by
    intro k _
    rw [← mul_assoc, hcancel]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, omegaSumSNR, omegaCrossTerm]

private lemma sInf_add_mul_image {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
    (d : ℝ) {c : ℝ} (hc : 0 < c) :
    sInf ((fun z ↦ d + c * z) '' S) = d + c * sInf S := by
  have hbdd' : BddBelow ((fun z ↦ d + c * z) '' S) := by
    obtain ⟨lb, hlb⟩ := hSbdd
    refine ⟨d + c * lb, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (hlb hz) hc.le]
  refine le_antisymm ?_ ?_
  · have hle : ∀ z ∈ S, (sInf ((fun z ↦ d + c * z) '' S) - d) / c ≤ z := by
      intro z hz
      rw [div_le_iff₀ hc]
      linarith [csInf_le hbdd' ⟨z, hz, rfl⟩]
    have hinf := le_csInf hSne hle
    rw [div_le_iff₀ hc] at hinf
    linarith
  · refine le_csInf (hSne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (csInf_le hSbdd hz) hc.le]

/-- Worst-case sum-SNR over $y \in [0, 2\pi)$ satisfies
$\inf_y S_\Omega(x, y) = K (1 - L_\Omega(x))$ (`eq:S:min`). -/
theorem sInf_omegaSumSNR_eq {K : ℕ} (hK : 0 < K) (x : ℝ) :
    sInf ((fun y ↦ omegaSumSNR K x y) '' Set.Ico 0 (2 * π)) = (K : ℝ) * (1 - omegaLoss K x) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let S : Set ℝ := (fun y ↦ omegaCrossTerm K x y / (K : ℝ)) '' Set.Ico 0 (2 * π)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    rw [le_div_iff₀ hKpos, neg_one_mul, omegaCrossTerm]
    have hneg : -(K : ℝ) = ∑ _ ∈ Finset.range K, (-1 : ℝ) := by simp
    rw [hneg]
    exact Finset.sum_le_sum fun k _ ↦ Real.neg_one_le_cos _
  have himg : (fun y ↦ omegaSumSNR K x y) '' Set.Ico 0 (2 * π) =
      (fun z ↦ (K : ℝ) + (K : ℝ) * z) '' S := by
    ext w
    simp only [Set.mem_image, S, omegaSumSNR]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨omegaCrossTerm K x y / (K : ℝ), ⟨y, hy, rfl⟩,
        by rw [mul_div_cancel₀ _ hKpos.ne']⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by rw [mul_div_cancel₀ _ hKpos.ne']⟩
  rw [himg, sInf_add_mul_image hSne hSbdd (K : ℝ) hKpos, omegaLoss]
  change (K : ℝ) + (K : ℝ) * sInf S = (K : ℝ) * (1 - (-sInf S))
  ring

private lemma unit_weights_pos {K : ℕ} : ∀ k < K, (0 : ℝ) < 1 + 0 * (k : ℝ) * 1 := by
  intro _ _; norm_num

/-- On the critical set $\mathcal{X}$, the isotropic loss satisfies $L_\Omega(x) = 1$
(`eq:lemma:loss:cases`). -/
theorem omegaLoss_eq_one_of_mem_badPhaseSet {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ badPhaseSet) : omegaLoss K x = 1 := by
  rw [omegaLoss_eq_affineLoss K 1 x]
  exact affineLoss_eq_one_of_mem_badPhaseSet hK unit_weights_pos hx

/-- Off the critical set $\mathcal{X}$, the isotropic loss satisfies
$L_\Omega(x) = |f_1(x)| / K$ (`eq:lemma:loss:cases`). -/
theorem omegaLoss_eq_abs_dirichletQuotient_div {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∉ badPhaseSet) : omegaLoss K x = |dirichletQuotient K x| / (K : ℝ) := by
  rw [omegaLoss_eq_affineLoss K 1 x,
    affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK unit_weights_pos hx]
  have hc1 : affineMeanWeight K 1 1 0 = 1 := by rw [affineMeanWeight_def]; ring
  have hc2 : affineSlopeHalf 1 0 = 0 := by rw [affineSlopeHalf_def]; ring
  rw [hc1, hc2, one_pow, one_mul, zero_pow two_ne_zero, zero_mul, add_zero, one_mul,
    Real.sqrt_sq_eq_abs]

/-- Periodicity of $L_\Omega$ with period $\pi$: $L_\Omega(x + \pi) = L_\Omega(x)$. -/
theorem omegaLoss_periodic_pi {K : ℕ} (hK : 0 < K) (x : ℝ) :
    omegaLoss K (x + π) = omegaLoss K x := by
  rw [omegaLoss_eq_affineLoss K 1 (x + π), omegaLoss_eq_affineLoss K 1 x]
  exact affineLoss_periodic_pi hK unit_weights_pos x

/-- Reflection symmetry of $L_\Omega$ around $\pi / 2$:
$L_\Omega(\pi / 2 + x) = L_\Omega(\pi / 2 - x)$. -/
theorem omegaLoss_sym_pi_div_two {K : ℕ} (hK : 0 < K) (x : ℝ) :
    omegaLoss K (π / 2 + x) = omegaLoss K (π / 2 - x) := by
  rw [omegaLoss_eq_affineLoss K 1 (π / 2 + x), omegaLoss_eq_affineLoss K 1 (π / 2 - x)]
  exact affineLoss_sym_pi_div_two hK unit_weights_pos x

/-- Nonnegativity of $L_\Omega$: $0 \le L_\Omega(x)$ for all $x \in \mathbb{R}$
(`eq:lemma:loss:LB`). -/
theorem omegaLoss_nonneg {K : ℕ} (hK : 0 < K) (x : ℝ) : 0 ≤ omegaLoss K x := by
  rw [omegaLoss_eq_affineLoss K 1 x]
  exact affineLoss_nonneg hK unit_weights_pos x

/-- Upper bound on $L_\Omega$: $L_\Omega(x) \le 1$ for all $x \in \mathbb{R}$
(`eq:lemma:loss:LB`). -/
theorem omegaLoss_le_one {K : ℕ} (hK : 0 < K) (x : ℝ) : omegaLoss K x ≤ 1 := by
  rw [omegaLoss_eq_affineLoss K 1 x]
  exact affineLoss_le_one hK unit_weights_pos x

/-- Zero-loss characterization: $L_\Omega(x) = 0 \iff x \in \mathcal{X}^\star$
(`eq:lemma:loss:LB`). -/
theorem omegaLoss_eq_zero_iff {K : ℕ} (hK : 0 < K) (x : ℝ) :
    omegaLoss K x = 0 ↔ x ∈ optimalPhaseSet K := by
  rw [omegaLoss_eq_affineLoss K 1 x]
  exact affineLoss_eq_zero_iff_of_slope_zero hK one_pos x

end OmegaLoss

section ModerateLossAndLimit

private lemma abs_sin_mul_add_pi_div {K : ℕ} (hK : 0 < K) (x : ℝ) :
    |Real.sin ((K : ℝ) * (x + π / (K : ℝ)))| = |Real.sin ((K : ℝ) * x)| := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have harg : (K : ℝ) * (x + π / (K : ℝ)) = (K : ℝ) * x + π := by
    field_simp [hKne]
  rw [harg, Real.sin_add_pi, abs_neg]

/-- Lobe-step monotonicity on $(0, \pi / 2]$: stepping right by one lobe width $\pi / K$
does not increase $L_\Omega$ (Section IV-C). -/
theorem omegaLoss_lobe_step_le {K : ℕ} (hK : 1 < K) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x + π / (K : ℝ) ≤ π / 2) :
    omegaLoss K (x + π / (K : ℝ)) ≤ omegaLoss K x := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  have hpiK_pos : 0 < π / (K : ℝ) := div_pos Real.pi_pos hKpos
  have hx_lt_step : x < x + π / (K : ℝ) := lt_add_of_pos_right x hpiK_pos
  have hstep_pos : 0 < x + π / (K : ℝ) := lt_trans hx0 hx_lt_step
  have hstep_lt_pi : x + π / (K : ℝ) < π := lt_of_le_of_lt hx1 (by linarith [Real.pi_pos])
  have hx_lt_pi : x < π := lt_trans hx_lt_step hstep_lt_pi
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
  have hsin_step : 0 < Real.sin (x + π / (K : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hstep_pos hstep_lt_pi
  have hx_not : x ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_x.ne'
  have hstep_not : x + π / (K : ℝ) ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_step.ne'
  have hsin_lt : Real.sin x < Real.sin (x + π / (K : ℝ)) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hx_lt_step.le.trans hx1⟩
      ⟨by linarith [Real.pi_pos], hx1⟩ hx_lt_step
  rw [omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hstep_not,
    omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hx_not,
    dirichletQuotient_def, dirichletQuotient_def, abs_div, abs_div,
    abs_of_pos hsin_step, abs_of_pos hsin_x, abs_sin_mul_add_pi_div hKpos_nat x,
    div_div, div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hsin_x hKpos)
    (mul_le_mul_of_nonneg_right hsin_lt.le hKpos.le)

/-- Strict lobe-step decrease on $(0, \pi / 2]$ off $\mathcal{X}^\star$: stepping right by
one lobe width $\pi / K$ strictly decreases $L_\Omega$ (Section IV-C). -/
theorem omegaLoss_lobe_step_lt {K : ℕ} (hK : 1 < K) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x + π / (K : ℝ) ≤ π / 2) (hopt : x ∉ optimalPhaseSet K) :
    omegaLoss K (x + π / (K : ℝ)) < omegaLoss K x := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  have hpiK_pos : 0 < π / (K : ℝ) := div_pos Real.pi_pos hKpos
  have hx_lt_step : x < x + π / (K : ℝ) := lt_add_of_pos_right x hpiK_pos
  have hstep_pos : 0 < x + π / (K : ℝ) := lt_trans hx0 hx_lt_step
  have hstep_lt_pi : x + π / (K : ℝ) < π := lt_of_le_of_lt hx1 (by linarith [Real.pi_pos])
  have hx_lt_pi : x < π := lt_trans hx_lt_step hstep_lt_pi
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
  have hsin_step : 0 < Real.sin (x + π / (K : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hstep_pos hstep_lt_pi
  have hx_not : x ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_x.ne'
  have hstep_not : x + π / (K : ℝ) ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_step.ne'
  have hsinK_ne : Real.sin ((K : ℝ) * x) ≠ 0 := by
    intro h0
    exact hopt ((mem_optimalPhaseSet_iff_sin_eq_zero hKpos_nat).mpr ⟨h0, hsin_x.ne'⟩)
  have hsin_lt : Real.sin x < Real.sin (x + π / (K : ℝ)) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hx_lt_step.le.trans hx1⟩
      ⟨by linarith [Real.pi_pos], hx1⟩ hx_lt_step
  rw [omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hstep_not,
    omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hx_not,
    dirichletQuotient_def, dirichletQuotient_def, abs_div, abs_div,
    abs_of_pos hsin_step, abs_of_pos hsin_x, abs_sin_mul_add_pi_div hKpos_nat x,
    div_div, div_div]
  exact div_lt_div_of_pos_left (abs_pos.mpr hsinK_ne) (mul_pos hsin_x hKpos)
    (mul_lt_mul_of_pos_right hsin_lt hKpos)

/-- Lobe-step monotonicity on $[\pi / 2, \pi)$: by reflection symmetry around $\pi / 2$,
stepping right by one lobe width $\pi / K$ does not decrease $L_\Omega$ (Section IV-C). -/
theorem omegaLoss_lobe_step_ge_right {K : ℕ} (hK : 1 < K) {x : ℝ} (hx0 : π / 2 ≤ x)
    (hx1 : x + π / (K : ℝ) < π) :
    omegaLoss K x ≤ omegaLoss K (x + π / (K : ℝ)) := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hsym : ∀ u : ℝ, omegaLoss K (π - u) = omegaLoss K u := by
    intro u
    have h := omegaLoss_sym_pi_div_two hKpos_nat (u - π / 2)
    have h1 : π / 2 + (u - π / 2) = u := by ring
    have h2 : π / 2 - (u - π / 2) = π - u := by ring
    rw [h1, h2] at h
    exact h.symm
  let u : ℝ := π - (x + π / (K : ℝ))
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu_step : u + π / (K : ℝ) = π - x := by dsimp [u]; ring
  have hu1 : u + π / (K : ℝ) ≤ π / 2 := by rw [hu_step]; linarith
  have hle := omegaLoss_lobe_step_le hK hu0 hu1
  rw [hu_step, hsym x, hsym (x + π / (K : ℝ))] at hle
  exact hle

/-- Moderate-loss upper bound on $[\pi / K, (K - 1) \pi / K]$:
$L_\Omega(x) \le \frac{1}{K \sin(\pi / K)}$. -/
theorem omegaLoss_le_inv_mul_sin_pi_div {K : ℕ} (hK : 1 < K) {x : ℝ}
    (hx : x ∈ Set.Icc (π / (K : ℝ)) (((K : ℝ) - 1) * (π / (K : ℝ)))) :
    omegaLoss K x ≤ 1 / ((K : ℝ) * Real.sin (π / (K : ℝ))) := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  have hKge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpiK_pos : 0 < π / (K : ℝ) := div_pos Real.pi_pos hKpos
  have hpiK_le_half : π / (K : ℝ) ≤ π / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hKge2
  have hpiK_lt_pi : π / (K : ℝ) < π := lt_of_le_of_lt hpiK_le_half (by linarith [Real.pi_pos])
  have hx_end : ((K : ℝ) - 1) * (π / (K : ℝ)) = π - π / (K : ℝ) := by
    field_simp [hKpos.ne']
  have hx0 : 0 < x := lt_of_lt_of_le hpiK_pos hx.1
  have hxpi : x < π := by
    have h1 : x ≤ π - π / (K : ℝ) := hx_end ▸ hx.2
    linarith
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hx_not : x ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_pos.ne'
  rw [omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hx_not, dirichletQuotient_def, abs_div,
    abs_of_pos hsin_pos]
  have hsin_lower : Real.sin (π / (K : ℝ)) ≤ Real.sin x := by
    rcases le_or_gt x (π / 2) with hle | hgt
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hpiK_pos], hpiK_le_half⟩
        ⟨by linarith [Real.pi_pos, hx0], hle⟩ hx.1
    · have hsub1 : π / (K : ℝ) ≤ π - x := by
        have h1 : x ≤ π - π / (K : ℝ) := hx_end ▸ hx.2
        linarith
      have hsub2 : π - x ≤ π / 2 := by linarith
      rw [← Real.sin_pi_sub x]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hpiK_pos], hpiK_le_half⟩
        ⟨by linarith [Real.pi_pos, hxpi], hsub2⟩ hsub1
  have hsin_piK_pos : 0 < Real.sin (π / (K : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hpiK_pos hpiK_lt_pi
  have hnum : |Real.sin ((K : ℝ) * x)| / Real.sin x / (K : ℝ) ≤ 1 / ((K : ℝ) * Real.sin x) := by
    have hle1 : |Real.sin ((K : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
    have hstep1 : |Real.sin ((K : ℝ) * x)| / Real.sin x ≤ 1 / Real.sin x :=
      div_le_div_of_nonneg_right hle1 hsin_pos.le
    calc |Real.sin ((K : ℝ) * x)| / Real.sin x / (K : ℝ)
        ≤ (1 / Real.sin x) / (K : ℝ) := div_le_div_of_nonneg_right hstep1 hKpos.le
      _ = 1 / ((K : ℝ) * Real.sin x) := by rw [div_div, mul_comm]
  have hden : 1 / ((K : ℝ) * Real.sin x) ≤ 1 / ((K : ℝ) * Real.sin (π / (K : ℝ))) :=
    one_div_le_one_div_of_le (mul_pos hKpos hsin_piK_pos)
      (mul_le_mul_of_nonneg_left hsin_lower hKpos.le)
  exact hnum.trans hden

/-- $\frac{\sin t}{t}$ is strictly decreasing on $(0, \pi / 2]$. -/
theorem sin_div_strictAntiOn_Ioc :
    StrictAntiOn (fun t : ℝ ↦ Real.sin t / t) (Set.Ioc 0 (π / 2)) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub (Real.hasDerivAt_sin t) using 1
    ring
  have hg_anti : StrictAntiOn g (Set.Icc 0 (π / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 (π / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 (by linarith [Real.pi_pos]))
    nlinarith [ht.1]
  have hg_neg : ∀ t ∈ Set.Ioc 0 (π / 2), g t < 0 := by
    intro t ht
    have hlt := hg_anti ⟨le_rfl, half_pos Real.pi_pos |>.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    have hg0 : g 0 = 0 := by simp [g]
    linarith
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ g t / t ^ 2) (convex_Ioc 0 (π / 2))
    (Real.continuous_sin.continuousOn.div continuousOn_id (fun t ht ↦ ht.1.ne')) ?_ ?_
  · intro t ht
    rw [interior_Ioc] at ht
    have hq : HasDerivAt (fun s : ℝ ↦ Real.sin s / s)
        ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.1.ne'
    have heq : (Real.cos t * t - Real.sin t * 1) / t ^ 2 = g t / t ^ 2 := by
      dsimp [g]; ring
    rw [heq] at hq
    exact hq.hasDerivWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    exact div_neg_of_neg_of_pos (hg_neg t ⟨ht.1, ht.2.le⟩) (sq_pos_of_pos ht.1)

/-- The moderate-loss bound $K \mapsto \frac{1}{K \sin(\pi / K)}$ is strictly decreasing for
$K \ge 2$. -/
theorem inv_nat_mul_sin_pi_div_strictAnti {K₁ K₂ : ℕ} (hK1 : 2 ≤ K₁) (hK : K₁ < K₂) :
    1 / ((K₂ : ℝ) * Real.sin (π / (K₂ : ℝ))) < 1 / ((K₁ : ℝ) * Real.sin (π / (K₁ : ℝ))) := by
  have hK1_pos : (0 : ℝ) < K₁ := by exact_mod_cast (by omega : 0 < K₁)
  have hK2_pos : (0 : ℝ) < K₂ := by exact_mod_cast (by omega : 0 < K₂)
  have hK1_lt_K2 : (K₁ : ℝ) < K₂ := by exact_mod_cast hK
  have hK1_ge2 : (2 : ℝ) ≤ K₁ := by exact_mod_cast hK1
  have ht1 : π / (K₁ : ℝ) ∈ Set.Ioc 0 (π / 2) :=
    ⟨div_pos Real.pi_pos hK1_pos, div_le_div_of_nonneg_left Real.pi_pos.le two_pos hK1_ge2⟩
  have ht2 : π / (K₂ : ℝ) ∈ Set.Ioc 0 (π / 2) :=
    ⟨div_pos Real.pi_pos hK2_pos,
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (le_trans hK1_ge2 hK1_lt_K2.le)⟩
  have hlt : π / (K₂ : ℝ) < π / (K₁ : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos hK1_pos hK1_lt_K2
  have hmono := sin_div_strictAntiOn_Ioc ht2 ht1 hlt
  have hpiK1 : (K₁ : ℝ) * Real.sin (π / (K₁ : ℝ)) =
      π * (Real.sin (π / (K₁ : ℝ)) / (π / (K₁ : ℝ))) := by
    field_simp [Real.pi_pos.ne', hK1_pos.ne']
  have hpiK2 : (K₂ : ℝ) * Real.sin (π / (K₂ : ℝ)) =
      π * (Real.sin (π / (K₂ : ℝ)) / (π / (K₂ : ℝ))) := by
    field_simp [Real.pi_pos.ne', hK2_pos.ne']
  have hsin1_pos : 0 < Real.sin (π / (K₁ : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi ht1.1 (lt_of_le_of_lt ht1.2 (by linarith [Real.pi_pos]))
  have hden_lt : (K₁ : ℝ) * Real.sin (π / (K₁ : ℝ)) < (K₂ : ℝ) * Real.sin (π / (K₂ : ℝ)) := by
    rw [hpiK1, hpiK2]
    exact mul_lt_mul_of_pos_left hmono Real.pi_pos
  exact one_div_lt_one_div_of_lt (mul_pos hK1_pos hsin1_pos) hden_lt

/-- Asymptotic limit of the moderate-loss bound:
$\lim_{K \to \infty} \frac{1}{K \sin(\pi / K)} = \frac{1}{\pi}$. -/
theorem tendsto_inv_nat_mul_sin_pi_div :
    Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * Real.sin (π / (K : ℝ)))) atTop (nhds (1 / π)) := by
  have hslope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hfun : (fun t : ℝ ↦ t⁻¹ • (Real.sin (0 + t) - Real.sin 0)) =
        fun t : ℝ ↦ Real.sin t / t := by
      ext t
      rw [smul_eq_mul, zero_add, Real.sin_zero, sub_zero, inv_mul_eq_div]
    rw [hfun, Real.cos_zero] at h
    exact h
  have harg : Tendsto (fun K : ℕ ↦ π / (K : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · refine eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hden : Tendsto (fun K : ℕ ↦ (K : ℝ) * Real.sin (π / (K : ℝ))) atTop (nhds π) := by
    have hcomp := (hslope.comp harg).const_mul π
    rw [mul_one] at hcomp
    refine hcomp.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]
    field_simp [Real.pi_ne_zero, hKne]
  exact tendsto_const_nhds.div hden Real.pi_ne_zero

end ModerateLossAndLimit

section DesignRule

/-- Set of robust optimal phase slopes solving $\arg\min_{\alpha \in \mathcal{A}^\star}
|\alpha T / 2 - \pi / 2|$ (`eq:design:rule`). -/
def designRuleSet (K : ℕ) (T : ℝ) : Set ℝ :=
  {α ∈ phaseSlopeSet K T | ∀ α' ∈ phaseSlopeSet K T, |α * T / 2 - π / 2| ≤ |α' * T / 2 - π / 2|}

lemma mem_designRuleSet_iff {K : ℕ} {T α : ℝ} :
    α ∈ designRuleSet K T ↔
      α ∈ phaseSlopeSet K T ∧
        ∀ α' ∈ phaseSlopeSet K T, |α * T / 2 - π / 2| ≤ |α' * T / 2 - π / 2| := Iff.rfl

/-- Distance from the phase $\alpha T / 2 \in (0, \pi)$ to the nearest critical phase
in $\{0, \pi\}$. -/
noncomputable def worstCaseSafeRadius (α T : ℝ) : ℝ :=
  min (α * T / 2) (π - α * T / 2)

lemma worstCaseSafeRadius_def (α T : ℝ) :
    worstCaseSafeRadius α T = min (α * T / 2) (π - α * T / 2) := rfl

lemma worstCaseSafeRadius_eq (α T : ℝ) :
    worstCaseSafeRadius α T = π / 2 - |α * T / 2 - π / 2| := by
  rw [worstCaseSafeRadius]
  rcases le_or_gt (α * T / 2) (π / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), abs_of_pos (by linarith)]
    ring

private lemma abs_slope_sub_pi_div_two {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 < T) (q : ℕ) :
    |(q : ℝ) * (2 * π / ((K : ℝ) * T)) * T / 2 - π / 2| =
      |(2 * (q : ℝ) - (K : ℝ))| * (π / (2 * (K : ℝ))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heq : (q : ℝ) * (2 * π / ((K : ℝ) * T)) * T / 2 - π / 2 =
      (2 * (q : ℝ) - (K : ℝ)) * (π / (2 * (K : ℝ))) := by
    field_simp [hKpos.ne', hT.ne']
  rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]

/-- Explicit solution to `eq:design:rule` when $K$ is even (`eq:alpha:star`):
$\alpha^\star = \frac{K}{2} \frac{2\pi}{KT} = \frac{\pi}{T}$. -/
theorem mem_designRuleSet_iff_even {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) (heven : Even K)
    {α : ℝ} :
    α ∈ designRuleSet K T ↔ α = ((K / 2 : ℕ) : ℝ) * (2 * π / ((K : ℝ) * T)) := by
  have hKpos : 0 < K := lt_trans Nat.zero_lt_one hK
  have hstep : 0 < π / (2 * (K : ℝ)) := div_pos Real.pi_pos (by positivity)
  rcases heven with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hK2 : (m + m) / 2 = m := by omega
  have hmid_mem : ((m : ℕ) : ℝ) * (2 * π / (((m + m : ℕ) : ℝ) * T)) ∈ phaseSlopeSet (m + m) T := by
    rw [mem_phaseSlopeSet_iff]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩
  have hmid_val : ((m : ℕ) : ℝ) * (2 * π / (((m + m : ℕ) : ℝ) * T)) * T / 2 - π / 2 = 0 := by
    have hKne : ((m + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hKne, hT.ne']
    ring
  rw [hK2]
  constructor
  · rintro ⟨hmem, hmin⟩
    have hle := hmin _ hmid_mem
    rw [hmid_val, abs_zero] at hle
    have h0 : |α * T / 2 - π / 2| = 0 := le_antisymm hle (abs_nonneg _)
    rcases mem_phaseSlopeSet_iff.mp hmem with ⟨q, _, rfl⟩
    rw [abs_slope_sub_pi_div_two hKpos hT q, mul_eq_zero, abs_eq_zero] at h0
    have hq0 : 2 * (q : ℝ) - ((m + m : ℕ) : ℝ) = 0 := h0.resolve_right hstep.ne'
    have hqm : q = m := by
      have : (2 * (q : ℝ) : ℝ) = (m : ℝ) + (m : ℝ) := by push_cast at hq0; linarith
      have : q = m := by exact_mod_cast (by linarith : (q : ℝ) = (m : ℝ))
      exact this
    subst hqm
    rfl
  · rintro rfl
    refine ⟨hmid_mem, fun α' _ ↦ ?_⟩
    rw [hmid_val, abs_zero]
    exact abs_nonneg _

/-- Explicit solutions to `eq:design:rule` when $K$ is odd (`eq:alpha:star`):
$\alpha^\star \in \left\{\frac{K - 1}{2}\frac{2\pi}{KT},
  \frac{K + 1}{2}\frac{2\pi}{KT}\right\}$. -/
theorem mem_designRuleSet_iff_odd {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) (hodd : Odd K)
    {α : ℝ} :
    α ∈ designRuleSet K T ↔
      α = (((K - 1) / 2 : ℕ) : ℝ) * (2 * π / ((K : ℝ) * T)) ∨
        α = (((K + 1) / 2 : ℕ) : ℝ) * (2 * π / ((K : ℝ) * T)) := by
  have hKpos : 0 < K := lt_trans Nat.zero_lt_one hK
  have hstep : 0 < π / (2 * (K : ℝ)) := div_pos Real.pi_pos (by positivity)
  rcases hodd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hsub : (2 * m + 1 - 1) / 2 = m := by omega
  have hadd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hsub, hadd]
  have hm_mem : (m : ℝ) * (2 * π / (((2 * m + 1 : ℕ) : ℝ) * T)) ∈
      phaseSlopeSet (2 * m + 1) T := by
    rw [mem_phaseSlopeSet_iff]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩
  have hm1_mem : ((m + 1 : ℕ) : ℝ) * (2 * π / (((2 * m + 1 : ℕ) : ℝ) * T)) ∈
      phaseSlopeSet (2 * m + 1) T := by
    rw [mem_phaseSlopeSet_iff]
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hm_abs : |(m : ℝ) * (2 * π / (((2 * m + 1 : ℕ) : ℝ) * T)) * T / 2 - π / 2| =
      π / (2 * ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [abs_slope_sub_pi_div_two hKpos hT m]
    have hdiff : |2 * (m : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (2 * (m : ℝ) - (2 * (m : ℝ) + 1)) = -1 by ring, abs_neg, abs_one]
    rw [hdiff, one_mul]
  have hm1_abs : |((m + 1 : ℕ) : ℝ) * (2 * π / (((2 * m + 1 : ℕ) : ℝ) * T)) * T / 2 - π / 2| =
      π / (2 * ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [abs_slope_sub_pi_div_two hKpos hT (m + 1)]
    have hdiff : |2 * ((m + 1 : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (2 * ((m : ℝ) + 1) - (2 * (m : ℝ) + 1)) = 1 by ring, abs_one]
    rw [hdiff, one_mul]
  have hlower : ∀ α' ∈ phaseSlopeSet (2 * m + 1) T,
      π / (2 * ((2 * m + 1 : ℕ) : ℝ)) ≤ |α' * T / 2 - π / 2| := by
    intro α' hα'
    rcases mem_phaseSlopeSet_iff.mp hα' with ⟨q, _, rfl⟩
    rw [abs_slope_sub_pi_div_two hKpos hT q]
    have h1 : (1 : ℝ) ≤ |2 * (q : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| := by
      have hne_z : 2 * (q : ℤ) - (2 * (m : ℤ) + 1) ≠ 0 := by omega
      have hint : (1 : ℤ) ≤ |2 * (q : ℤ) - (2 * (m : ℤ) + 1)| := Int.one_le_abs hne_z
      have hreal : ((1 : ℤ) : ℝ) ≤ ((|2 * (q : ℤ) - (2 * (m : ℤ) + 1)| : ℤ) : ℝ) := by
        exact_mod_cast hint
      simpa using hreal
    nlinarith [hstep]
  constructor
  · rintro ⟨hmem, hmin⟩
    have hle := hmin _ hm_mem
    rw [hm_abs] at hle
    rcases mem_phaseSlopeSet_iff.mp hmem with ⟨q, _, rfl⟩
    rw [abs_slope_sub_pi_div_two hKpos hT q] at hle
    have hq_le : |2 * (q : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| ≤ 1 := by
      have hdiv := div_le_div_of_nonneg_right hle hstep.le
      rwa [mul_div_cancel_right₀ _ hstep.ne', div_self hstep.ne'] at hdiv
    have hq_int : |2 * (q : ℤ) - (2 * (m : ℤ) + 1)| ≤ 1 := by
      have hreal : ((|2 * (q : ℤ) - (2 * (m : ℤ) + 1)| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        simpa using hq_le
      exact_mod_cast hreal
    have hq_abs := abs_le.mp hq_int
    have hcases : q = m ∨ q = m + 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨hm_mem, fun α' hα' ↦ ?_⟩
      rw [hm_abs]
      exact hlower α' hα'
    · refine ⟨hm1_mem, fun α' hα' ↦ ?_⟩
      rw [hm1_abs]
      exact hlower α' hα'

/-- For any $K > 1$ and $T > 0$, `designRuleSet K T` is nonempty (`eq:alpha:star`). -/
theorem designRuleSet_nonempty {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) :
    (designRuleSet K T).Nonempty := by
  rcases Nat.even_or_odd K with heven | hodd
  · exact ⟨_, (mem_designRuleSet_iff_even hK hT heven).mpr rfl⟩
  · exact ⟨_, (mem_designRuleSet_iff_odd hK hT hodd).mpr (Or.inl rfl)⟩

/-- Every slope in `designRuleSet K T` maximizes `worstCaseSafeRadius` over `phaseSlopeSet K T`
(`eq:design:rule`). -/
theorem designRuleSet_maximizes_safeRadius {K : ℕ} {T α α' : ℝ}
    (hα : α ∈ designRuleSet K T) (hα' : α' ∈ phaseSlopeSet K T) :
    worstCaseSafeRadius α' T ≤ worstCaseSafeRadius α T := by
  rw [worstCaseSafeRadius_eq, worstCaseSafeRadius_eq]
  linarith [hα.2 α' hα']

/-- For $\alpha \in \mathcal{A}^\star$, `worstCaseSafeRadius α T` equals the distance from
$\alpha T / 2$ to the nearest critical phase $q \pi \in \mathcal{X}$. -/
theorem worstCaseSafeRadius_le_abs_sub_mul_pi {K : ℕ} (hK : 1 < K) {T α : ℝ} (hT : 0 < T)
    (hα : α ∈ phaseSlopeSet K T) (q : ℤ) :
    worstCaseSafeRadius α T ≤ |α * T / 2 - (q : ℝ) * π| := by
  obtain ⟨_, hx0, hxpi⟩ := mem_phaseSlopeSet_mul_div_two_mem_optimal hK hT hα
  rw [worstCaseSafeRadius]
  rcases le_or_gt q 0 with hq | hq
  · have hqp : (q : ℝ) * π ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hq) Real.pi_pos.le
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqp : π ≤ (q : ℝ) * π := by nlinarith [Real.pi_pos]
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- Avoidance of severe loss ($L_\Omega < 1$): if
$|a_\Omega T / 2| < \mathrm{safeRadius}(\alpha, T)$ and $K > 1$, then
$(\alpha - a_\Omega) T / 2 \in (0, \pi)$, so $(\alpha - a_\Omega) T / 2 \notin \mathcal{X}$
and $L_\Omega((\alpha - a_\Omega) T / 2) < 1$. -/
theorem not_mem_badPhaseSet_of_abs_lt_safeRadius {K : ℕ} (hK : 1 < K) {T α aOmega : ℝ}
    (hrad : |aOmega * T / 2| < worstCaseSafeRadius α T) :
    (α - aOmega) * T / 2 ∈ Set.Ioo 0 π ∧ (α - aOmega) * T / 2 ∉ badPhaseSet ∧
      omegaLoss K ((α - aOmega) * T / 2) < 1 := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  let x : ℝ := (α - aOmega) * T / 2
  have heff : x = α * T / 2 - aOmega * T / 2 := by dsimp [x]; ring
  rw [worstCaseSafeRadius] at hrad
  have hx0 : 0 < x := by
    have h1 := (abs_lt.mp hrad).2
    have h2 : min (α * T / 2) (π - α * T / 2) ≤ α * T / 2 := min_le_left _ _
    linarith
  have hxpi : x < π := by
    have h1 := (abs_lt.mp hrad).1
    have h2 : min (α * T / 2) (π - α * T / 2) ≤ π - α * T / 2 := min_le_right _ _
    linarith
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hx_not : x ∉ badPhaseSet := by
    rw [mem_badPhaseSet_iff_sin_eq_zero]
    exact hsin_pos.ne'
  have hloss_lt : omegaLoss K x < 1 := by
    rw [omegaLoss_eq_abs_dirichletQuotient_div hKpos_nat hx_not, div_lt_one hKpos]
    have hsum := sum_exp_neg_two_mul_I K hx_not
    have hnorm_sum : ‖∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖ =
        |dirichletQuotient K x| := by
      rw [hsum, norm_mul]
      have hexp_eq : -(((K : ℂ) - 1) * Complex.I * (x : ℂ)) =
          (((-(((K : ℝ) - 1) * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp_eq, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_sum]
    have hrange : Finset.range K = {0, 1} ∪ Finset.Ico 2 K := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 K) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
    have hsplit : ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) =
        (1 + Complex.exp (-2 * Complex.I * (x : ℂ))) +
          ∑ k ∈ Finset.Ico 2 K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) := by
      rw [hrange, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
      simp
    have hpair_lt : ‖1 + Complex.exp (-2 * Complex.I * (x : ℂ))‖ < 2 := by
      have hexp2 : -2 * Complex.I * (x : ℂ) = (((-(2 * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have hre : (1 + Complex.exp (-2 * Complex.I * (x : ℂ))).re = 1 + Real.cos (2 * x) := by
        rw [hexp2, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have him : (1 + Complex.exp (-2 * Complex.I * (x : ℂ))).im = -Real.sin (2 * x) := by
        rw [hexp2, Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
      have hsq_lt : ‖1 + Complex.exp (-2 * Complex.I * (x : ℂ))‖ ^ 2 < 2 ^ 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), hre, him]
        have htrig : (1 + Real.cos (2 * x)) ^ 2 + (-Real.sin (2 * x)) ^ 2 =
            2 + 2 * Real.cos (2 * x) := by
          have := Real.sin_sq_add_cos_sq (2 * x)
          nlinarith
        rw [htrig, Real.cos_two_mul']
        have hsin_sq : 0 < Real.sin x ^ 2 := sq_pos_of_pos hsin_pos
        linarith [Real.sin_sq_add_cos_sq x]
      nlinarith [norm_nonneg (1 + Complex.exp (-2 * Complex.I * (x : ℂ)))]
    have htail_le : ‖∑ k ∈ Finset.Ico 2 K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖ ≤
        (K : ℝ) - 2 := by
      calc ‖∑ k ∈ Finset.Ico 2 K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖
          ≤ ∑ k ∈ Finset.Ico 2 K, ‖Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖ :=
              norm_sum_le _ _
        _ = ∑ _ ∈ Finset.Ico 2 K, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hexpk : -2 * Complex.I * (x : ℂ) * (k : ℂ) =
                  (((-(2 * x * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [hexpk, Complex.norm_exp_ofReal_mul_I]
        _ = (K : ℝ) - 2 := by
              have hK2 : 2 ≤ K := hK
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hK2]
              norm_num
    have htri : ‖∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖ ≤
        ‖1 + Complex.exp (-2 * Complex.I * (x : ℂ))‖ +
          ‖∑ k ∈ Finset.Ico 2 K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    linarith
  exact ⟨⟨hx0, hxpi⟩, hx_not, hloss_lt⟩

/-- Moderate-loss guarantee: if $K > 1$ and
$|a_\Omega T / 2| \le \mathrm{safeRadius}(\alpha, T) - \pi / K$, then the effective phase
lies in $[\pi / K, (K - 1) \pi / K]$, giving $L_\Omega((\alpha - a_\Omega) T / 2) \le
\frac{1}{K \sin(\pi / K)}$. -/
theorem mem_moderateLoss_of_abs_le_safeRadius_sub {K : ℕ} (hK : 1 < K) {T α aOmega : ℝ}
    (hrad : |aOmega * T / 2| ≤ worstCaseSafeRadius α T - π / (K : ℝ)) :
    (α - aOmega) * T / 2 ∈ Set.Icc (π / (K : ℝ)) (((K : ℝ) - 1) * (π / (K : ℝ))) ∧
      omegaLoss K ((α - aOmega) * T / 2) ≤ 1 / ((K : ℝ) * Real.sin (π / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hK)
  have heff : (α - aOmega) * T / 2 = α * T / 2 - aOmega * T / 2 := by ring
  rw [worstCaseSafeRadius] at hrad
  have hlo : π / (K : ℝ) ≤ (α - aOmega) * T / 2 := by
    have h1 := (abs_le.mp hrad).2
    have h2 : min (α * T / 2) (π - α * T / 2) ≤ α * T / 2 := min_le_left _ _
    linarith
  have hhi : (α - aOmega) * T / 2 ≤ ((K : ℝ) - 1) * (π / (K : ℝ)) := by
    have h1 := (abs_le.mp hrad).1
    have h2 : min (α * T / 2) (π - α * T / 2) ≤ π - α * T / 2 := min_le_right _ _
    have hpi : ((K : ℝ) - 1) * (π / (K : ℝ)) = π - π / (K : ℝ) := by
      field_simp [hKpos.ne']
    linarith
  exact ⟨⟨hlo, hhi⟩, omegaLoss_le_inv_mul_sin_pi_div hK ⟨hlo, hhi⟩⟩

end DesignRule

end Papers.arxiv_2208_00851
