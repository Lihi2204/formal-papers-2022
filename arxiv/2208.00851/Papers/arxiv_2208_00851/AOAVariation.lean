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

public import Papers.arxiv_2208_00851.Pathloss

import Mathlib.Tactic.FinCases

/-!
# AOA Variation Effects with Non-Isotropic Antennas (Section VI)

This module formalizes Section VI of Lehocine–Ström–Brännström (`arXiv:2208.00851v1`) under
standard Lean axioms:

1. **Sum-SNR under AOA variation**: `aoaCrossTerm`, `aoaGainSum`, `aoaSumSNR`, the exact two-antenna
   packet-SNR formula `sumPacketSNR_aoa_eq` (`eq:Sphi`, `eq:approx:DeltaPhase`), and its infimum
   `sInf_aoaSumSNR_eq` (`eq:Sphi:inf`).
2. **Gain term lower bound (`eq:phi:min`, `eq:phi:var:gain`)**: `aoa_gain_ge_worstCase_on` and
   `aoa_gain_ge_worstCase_periodic` showing that varying AOA yields gain at least as large as the
   worst-case AOA gain.
3. **Cross-term loss under affine gain variation (`eq:J:phi:app`)**:
   `sInf_aoaAffineCrossTerm_zero_of_mem_optimal` (constant AOA), `sInf_aoaAffineCrossTerm_neg`
   (strictly negative infimum for $a_\phi \neq 0$), `aoaAffine_worstCase_eq`, and the Section VI
   design-rule optimality equivalence `aoaAffine_worstCase_max_iff_designRuleSet`.

## Main declarations

* `Papers.arxiv_2208_00851.aoaCrossTerm`, `Papers.arxiv_2208_00851.aoaGainSum`,
  `Papers.arxiv_2208_00851.aoaSumSNR`, `Papers.arxiv_2208_00851.aoaAffineCrossTerm`
* `Papers.arxiv_2208_00851.sumPacketSNR_aoa_eq`, `Papers.arxiv_2208_00851.sInf_aoaSumSNR_eq`
* `Papers.arxiv_2208_00851.aoa_gain_ge_worstCase_on`,
  `Papers.arxiv_2208_00851.aoa_gain_ge_worstCase_periodic`
* `Papers.arxiv_2208_00851.sInf_aoaAffineCrossTerm_zero_of_mem_optimal`,
  `Papers.arxiv_2208_00851.sInf_aoaAffineCrossTerm_neg`,
  `Papers.arxiv_2208_00851.aoaAffine_worstCase_eq`,
  `Papers.arxiv_2208_00851.aoaAffine_worstCase_max_iff_designRuleSet`

## Source correspondence

* `eq:Sphi`, `eq:approx:DeltaPhase`, `eq:Sphi:inf`: `aoaCrossTerm`, `aoaGainSum`, `aoaSumSNR`,
  `sumPacketSNR_aoa_eq`, `sInf_aoaSumSNR_eq`
* `eq:phi:min`, `eq:phi:var:gain`: `aoa_gain_ge_worstCase_on`, `aoa_gain_ge_worstCase_periodic`
* `eq:phi:lin:model`, `eq:J:phi:app`, Section VI design-rule conclusion: `aoaAffineCrossTerm`,
  `sInf_aoaAffineCrossTerm_zero_of_mem_optimal`, `sInf_aoaAffineCrossTerm_neg`,
  `aoaAffine_worstCase_eq`, `aoaAffine_worstCase_max_iff_designRuleSet`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Finset Set

section AOAVariation

/-- Cross-correlation sum under time-varying AOA with non-isotropic antennas
$J_\phi(x, y) = \sum_{k=0}^{K-1} |g_0(\phi_k) g_1(\phi_k)| \cos(y - 2 x k)$ (`eq:Sphi`). -/
noncomputable def aoaCrossTerm (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ * Real.cos (y - 2 * x * (k : ℝ))

lemma aoaCrossTerm_def (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (x y : ℝ) :
    aoaCrossTerm K g φ x y =
      ∑ k ∈ Finset.range K, ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ * Real.cos (y - 2 * x * (k : ℝ)) := rfl

/-- Total AOA-varying antenna gain sum $\sum_{k=0}^{K-1} \sum_{l=0}^1 |g_l(\phi_k)|^2 / 2$
(`eq:Sphi`). -/
noncomputable def aoaGainSum (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ l : Fin 2, ‖g l (φ k)‖ ^ 2 / 2

lemma aoaGainSum_def (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) :
    aoaGainSum K g φ = ∑ k ∈ Finset.range K, ∑ l : Fin 2, ‖g l (φ k)‖ ^ 2 / 2 := rfl

/-- Normalized sum-SNR $S_\phi(x, y)$ under AOA variation (`eq:Sphi`, `eq:Sphi:inf`). -/
noncomputable def aoaSumSNR (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (x y : ℝ) : ℝ :=
  aoaGainSum K g φ + aoaCrossTerm K g φ x y

lemma aoaSumSNR_def (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (x y : ℝ) :
    aoaSumSNR K g φ x y = aoaGainSum K g φ + aoaCrossTerm K g φ x y := rfl

private lemma sInf_add_mul_image_aoa {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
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

/-- Exact two-antenna packet-SNR identity under time-varying AOA and affine antenna-phase
difference $\psi_1(k T) - \psi_0(k T) = b_\Omega + b_{\mathrm{PH}} - \beta + a_{\mathrm{PH}} k T$
(`eq:Sphi`, `eq:approx:DeltaPhase`). -/
theorem sumPacketSNR_aoa_eq (K : ℕ) {Pt bPL σn T : ℝ} (hPt : 0 < Pt) (hb : 0 < bPL) (hσ : 0 < σn)
    (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (α bOmega bPH beta aPH : ℝ)
    (ψ₀ ψ₁ : ℕ → ℝ)
    (hψ : ∀ k < K, ψ₁ k - ψ₀ k = bOmega + bPH - beta + aPH * (k : ℝ) * T) :
    (σn ^ 2 / (Pt * bPL)) * ∑ k ∈ Finset.range K,
        packetSNR 2 (Pt * bPL) σn T (fun l ↦ g l (φ k)) ![0, α] ![ψ₀ k, ψ₁ k] k =
      aoaSumSNR K g φ ((α - aPH) * T / 2) (bOmega + bPH - beta) := by
  have hnorm : ∀ k : ℕ,
      ‖∑ l : Fin 2, (‖g l (φ k)‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀ k, ψ₁ k] l - ![0, α] l * (k : ℝ) * T : ℝ) : ℂ))‖ ^ 2 =
      ‖g 0 (φ k)‖ ^ 2 + ‖g 1 (φ k)‖ ^ 2 +
        2 * ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ *
          Real.cos (ψ₁ k - ψ₀ k - α * (k : ℝ) * T) := by
    intro k
    let r₀ : ℝ := ‖g 0 (φ k)‖
    let r₁ : ℝ := ‖g 1 (φ k)‖
    let θ₀ : ℝ := ψ₀ k
    let θ₁ : ℝ := ψ₁ k - α * (k : ℝ) * T
    let z : ℂ := (r₀ : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) +
      (r₁ : ℂ) * Complex.exp (-Complex.I * (θ₁ : ℂ))
    have hz_eq : (∑ l : Fin 2, (‖g l (φ k)‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀ k, ψ₁ k] l - ![0, α] l * (k : ℝ) * T : ℝ) : ℂ))) = z := by
      rw [Fin.sum_univ_two]
      simp [z, r₀, r₁, θ₀, θ₁]
    rw [hz_eq]
    have hz_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; norm_cast
    have hre : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by rw [hz_conj, Complex.ofReal_re]
    rw [hre]
    have hc : starRingEnd ℂ z =
        (r₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
          (r₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) := by
      dsimp [z]
      rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      simp [neg_neg]
    rw [hc]
    have hmul : z * ((r₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
        (r₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) =
        ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) +
          ((r₀ * r₁ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))) := by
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
      dsimp [z]
      calc ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) +
              (r₁ : ℂ) * Complex.exp (-Complex.I * (θ₁ : ℂ))) *
            ((r₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
              (r₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)))
          = (r₀ : ℂ) ^ 2 *
              (Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ))) +
            (r₁ : ℂ) ^ 2 *
              (Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ))) +
            (r₀ : ℂ) * (r₁ : ℂ) *
              (Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) +
                Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ))) := by
              ring
        _ = ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) +
              ((r₀ * r₁ : ℝ) : ℂ) *
                (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
                  Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))) := by
              rw [e0, e1, e01, e10]; push_cast; ring
    rw [hmul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re]
    have hre1 : (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
    have hre2 : (Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      have : -Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ) = ((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre1, hre2]
    have hθ : θ₁ - θ₀ = ψ₁ k - ψ₀ k - α * (k : ℝ) * T := by dsimp [θ₀, θ₁]; ring
    rw [hθ]
    dsimp [r₀, r₁]
    ring
  simp_rw [packetSNR_def, hnorm]
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range K,
      (σn ^ 2 / (Pt * bPL)) * ((Pt * bPL) / (((2 : ℕ) : ℝ) * σn ^ 2) *
        (‖g 0 (φ k)‖ ^ 2 + ‖g 1 (φ k)‖ ^ 2 +
          2 * ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ * Real.cos (ψ₁ k - ψ₀ k - α * (k : ℝ) * T))) =
      (∑ l : Fin 2, ‖g l (φ k)‖ ^ 2 / 2) +
        ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ *
          Real.cos (bOmega + bPH - beta - 2 * ((α - aPH) * T / 2) * (k : ℝ)) := by
    intro k hk
    have hψk := hψ k (Finset.mem_range.mp hk)
    have harg : ψ₁ k - ψ₀ k - α * (k : ℝ) * T =
        bOmega + bPH - beta - 2 * ((α - aPH) * T / 2) * (k : ℝ) := by
      rw [hψk]; ring
    rw [harg, Fin.sum_univ_two]
    norm_num
    field_simp [hPt.ne', hb.ne', hσ.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, aoaSumSNR_def, aoaGainSum_def,
    aoaCrossTerm_def]

/-- Worst-case sum-SNR under AOA variation (`eq:Sphi:inf`):
$\inf_{y \in [0, 2\pi)} S_\phi(x, y) =
\sum_{k=0}^{K-1} \sum_{l=0}^1 \frac{|g_l(\phi_k)|^2}{2} + \inf_{y \in [0, 2\pi)} J_\phi(x, y)$. -/
theorem sInf_aoaSumSNR_eq (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (x : ℝ) :
    sInf ((fun y ↦ aoaSumSNR K g φ x y) '' Set.Ico 0 (2 * π)) =
      aoaGainSum K g φ + sInf ((fun y ↦ aoaCrossTerm K g φ x y) '' Set.Ico 0 (2 * π)) := by
  let S : Set ℝ := (fun y ↦ aoaCrossTerm K g φ x y) '' Set.Ico 0 (2 * π)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨-∑ k ∈ Finset.range K, ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [aoaCrossTerm_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcos := Real.neg_one_le_cos (y - 2 * x * (k : ℝ))
    have hnn : 0 ≤ ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ := by positivity
    nlinarith
  have himg : (fun y ↦ aoaSumSNR K g φ x y) '' Set.Ico 0 (2 * π) =
      (fun z ↦ aoaGainSum K g φ + 1 * z) '' S := by
    ext w
    simp only [Set.mem_image, S, aoaSumSNR, one_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨aoaCrossTerm K g φ x y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [himg, sInf_add_mul_image_aoa hSne hSbdd (aoaGainSum K g φ) one_pos, one_mul]

/-- AOA-variation gain lower bound (`eq:phi:min`, `eq:phi:var:gain`) over any angular domain $D$
containing the trajectory $\{\phi_k\}_{k < K}$. -/
theorem aoa_gain_ge_worstCase_on (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (D : Set ℝ)
    (φMin : ℝ) (hmin : IsMinOn (fun θ ↦ ∑ l : Fin 2, ‖g l θ‖ ^ 2 / 2) D φMin)
    (hφ : ∀ k < K, φ k ∈ D) :
    (K : ℝ) * (∑ l : Fin 2, ‖g l φMin‖ ^ 2 / 2) ≤ aoaGainSum K g φ := by
  rw [aoaGainSum_def]
  have hsum : (K : ℝ) * (∑ l : Fin 2, ‖g l φMin‖ ^ 2 / 2) =
      ∑ _ ∈ Finset.range K, ∑ l : Fin 2, ‖g l φMin‖ ^ 2 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  exact Finset.sum_le_sum fun k hk ↦ hmin (hφ k (Finset.mem_range.mp hk))

/-- AOA-variation gain lower bound (`eq:phi:min`, `eq:phi:var:gain`) for $2\pi$-periodic
far-field magnitudes when $\phi_{\min} \in [0, 2\pi)$ minimizes total gain over $[0, 2\pi)$. -/
theorem aoa_gain_ge_worstCase_periodic (K : ℕ) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ) (φMin : ℝ)
    (hper : ∀ (l : Fin 2) (θ : ℝ), ‖g l (θ + 2 * π)‖ = ‖g l θ‖)
    (hmin : IsMinOn (fun θ ↦ ∑ l : Fin 2, ‖g l θ‖ ^ 2 / 2) (Set.Ico 0 (2 * π)) φMin) :
    (K : ℝ) * (∑ l : Fin 2, ‖g l φMin‖ ^ 2 / 2) ≤ aoaGainSum K g φ := by
  have hper_nat : ∀ (l : Fin 2) (θ : ℝ) (m : ℕ), ‖g l (θ + (m : ℝ) * (2 * π))‖ = ‖g l θ‖ := by
    intro l θ m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hper l, ih]
  have hper_neg : ∀ (l : Fin 2) (θ : ℝ) (m : ℕ), ‖g l (θ - (m : ℝ) * (2 * π))‖ = ‖g l θ‖ := by
    intro l θ m
    have heq : (θ - (m : ℝ) * (2 * π)) + (m : ℝ) * (2 * π) = θ := by ring
    conv_rhs => rw [← heq, hper_nat l]
  refine aoa_gain_ge_worstCase_on K g φ Set.univ φMin ?_ (fun _ _ ↦ Set.mem_univ _)
  intro θ _
  let n : ℤ := ⌊θ / (2 * π)⌋
  let θ₀ : ℝ := θ - (n : ℝ) * (2 * π)
  have hθ₀ : θ₀ ∈ Set.Ico 0 (2 * π) := by
    have hfl : (n : ℝ) ≤ θ / (2 * π) := Int.floor_le (θ / (2 * π))
    have hlt : θ / (2 * π) < (n : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at hfl
    rw [div_lt_iff₀ Real.two_pi_pos] at hlt
    constructor <;> dsimp [θ₀] <;> linarith
  have hnorm_eq : ∀ l : Fin 2, ‖g l θ‖ = ‖g l θ₀‖ := by
    intro l
    have h : θ = θ₀ + (n : ℝ) * (2 * π) := by dsimp [θ₀]; ring
    rcases Int.eq_nat_or_neg n with ⟨m, hn | hn⟩
    · have hadd : θ = θ₀ + (m : ℝ) * (2 * π) := by rw [h, hn]; push_cast; ring
      conv_lhs => rw [hadd]
      exact hper_nat l θ₀ m
    · have hsub : θ = θ₀ - (m : ℝ) * (2 * π) := by rw [h, hn]; push_cast; ring
      conv_lhs => rw [hsub]
      exact hper_neg l θ₀ m
  calc ∑ l : Fin 2, ‖g l φMin‖ ^ 2 / 2
      ≤ ∑ l : Fin 2, ‖g l θ₀‖ ^ 2 / 2 := hmin hθ₀
    _ = ∑ l : Fin 2, ‖g l θ‖ ^ 2 / 2 := by simp_rw [hnorm_eq]

/-- Affine approximation of the cross term $J_\phi$ (`eq:J:phi:app`). -/
noncomputable def aoaAffineCrossTerm (K : ℕ) (T bPhi aPhi x y : ℝ) : ℝ :=
  affineCrossTerm K T bPhi aPhi x y

lemma aoaAffineCrossTerm_def (K : ℕ) (T bPhi aPhi x y : ℝ) :
    aoaAffineCrossTerm K T bPhi aPhi x y = affineCrossTerm K T bPhi aPhi x y := rfl

/-- When the AOA is constant ($a_\phi = 0$) and $x \in \mathcal{X}^\star$,
$\inf_{y \in [0, 2\pi)} J_\phi(x, y) = 0$. -/
theorem sInf_aoaAffineCrossTerm_zero_of_mem_optimal {K : ℕ} (hK : 0 < K) {T bPhi x : ℝ}
    (hx : x ∈ optimalPhaseSet K) :
    sInf ((fun y ↦ aoaAffineCrossTerm K T bPhi 0 x y) '' Set.Ico 0 (2 * π)) = 0 := by
  have himg : (fun y ↦ aoaAffineCrossTerm K T bPhi 0 x y) '' Set.Ico 0 (2 * π) = {0} := by
    ext w
    simp only [Set.mem_image, Set.mem_singleton_iff, aoaAffineCrossTerm_def, affineCrossTerm_def]
    constructor
    · rintro ⟨y, _, rfl⟩
      have hzero : ∀ k ∈ Finset.range K,
          (bPhi + 0 * (k : ℝ) * T) * Real.cos (y - 2 * x * (k : ℝ)) =
            bPhi * Real.cos (y - 2 * x * (k : ℝ)) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hzero, ← Finset.mul_sum,
        sum_cos_eq_zero_of_mem_optimalPhaseSet hK hx y, mul_zero]
    · rintro rfl
      refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
      have hzero : ∀ k ∈ Finset.range K,
          (bPhi + 0 * (k : ℝ) * T) * Real.cos (0 - 2 * x * (k : ℝ)) =
            bPhi * Real.cos (0 - 2 * x * (k : ℝ)) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hzero, ← Finset.mul_sum,
        sum_cos_eq_zero_of_mem_optimalPhaseSet hK hx 0, mul_zero]
  rw [himg, csInf_singleton]

/-- Strict negativity under time-varying AOA (`eq:J:phi:app`): when $a_\phi \neq 0$ and
$b_\phi + a_\phi k T > 0$ for $0 \le k < K$,
$\inf_{y \in [0, 2\pi)} \sum_{k=0}^{K-1} (b_\phi + a_\phi k T) \cos(y - 2 x k) < 0$
for every $x \in \mathbb{R}$. -/
theorem sInf_aoaAffineCrossTerm_neg {K : ℕ} (hK : 0 < K) {T bPhi aPhi : ℝ} (hT : 0 < T)
    (ha : aPhi ≠ 0) (hpos : ∀ k < K, 0 < bPhi + aPhi * (k : ℝ) * T) (x : ℝ) :
    sInf ((fun y ↦ aoaAffineCrossTerm K T bPhi aPhi x y) '' Set.Ico 0 (2 * π)) < 0 := by
  have hc1_pos : 0 < affineMeanWeight K T bPhi aPhi := affineMeanWeight_pos hK hpos
  have hcK_pos : 0 < affineMeanWeight K T bPhi aPhi * (K : ℝ) :=
    mul_pos hc1_pos (Nat.cast_pos.mpr hK)
  let cK : ℝ := affineMeanWeight K T bPhi aPhi * (K : ℝ)
  let S : Set ℝ := (fun y ↦ aoaAffineCrossTerm K T bPhi aPhi x y) '' Set.Ico 0 (2 * π)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨-cK, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [aoaAffineCrossTerm_def, affineCrossTerm_def]
    have hsum : cK = ∑ k ∈ Finset.range K, (bPhi + aPhi * (k : ℝ) * T) :=
      (sum_affineWeights_eq hK T bPhi aPhi).symm
    rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < bPhi + aPhi * (k : ℝ) * T := hpos k (Finset.mem_range.mp hk)
    have hcos := Real.neg_one_le_cos (y - 2 * x * (k : ℝ))
    nlinarith
  have himg : (fun y ↦ affineCrossTerm K T bPhi aPhi x y / cK) '' Set.Ico 0 (2 * π) =
      (fun z ↦ 0 + cK⁻¹ * z) '' S := by
    ext w
    simp only [Set.mem_image, S, aoaAffineCrossTerm_def, zero_add, div_eq_inv_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨affineCrossTerm K T bPhi aPhi x y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  have hloss_pos : 0 < affineLoss K T bPhi aPhi x :=
    affineLoss_pos_of_ne_zero hK hT ha hpos x
  rw [affineLoss_def] at hloss_pos
  change 0 < -sInf
    ((fun y ↦ affineCrossTerm K T bPhi aPhi x y / cK) '' Set.Ico 0 (2 * π)) at hloss_pos
  rw [himg, sInf_add_mul_image_aoa hSne hSbdd 0 (inv_pos.mpr hcK_pos), zero_add] at hloss_pos
  nlinarith [inv_pos.mpr hcK_pos]

/-- Under the affine antenna gain product $|g_0(\phi_k) g_1(\phi_k)| = b_\phi + a_\phi k T > 0$,
the worst-case AOA sum-SNR satisfies $\inf_y S_\phi(x, y) =
\mathrm{aoaGainSum}(K, g, \phi) - c_1 K L_{\mathrm{PL}}(x)$. -/
theorem aoaAffine_worstCase_eq {K : ℕ} (hK : 0 < K) {T bPhi aPhi : ℝ}
    (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ)
    (hg_lin : ∀ k < K, ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ = bPhi + aPhi * (k : ℝ) * T)
    (hpos : ∀ k < K, 0 < bPhi + aPhi * (k : ℝ) * T) (x : ℝ) :
    sInf ((fun y ↦ aoaSumSNR K g φ x y) '' Set.Ico 0 (2 * π)) =
      aoaGainSum K g φ -
        plMeanWeight K T bPhi aPhi * (K : ℝ) * plLoss K T bPhi aPhi x := by
  have hcross : ∀ y : ℝ, aoaCrossTerm K g φ x y = plCrossTerm K T bPhi aPhi x y := by
    intro y
    rw [aoaCrossTerm_def, plCrossTerm_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hg_lin k (Finset.mem_range.mp hk)]
  have hc1_pos : 0 < plMeanWeight K T bPhi aPhi := affineMeanWeight_pos hK hpos
  have hcK_pos : 0 < plMeanWeight K T bPhi aPhi * (K : ℝ) :=
    mul_pos hc1_pos (Nat.cast_pos.mpr hK)
  let cK : ℝ := plMeanWeight K T bPhi aPhi * (K : ℝ)
  let S : Set ℝ := (fun y ↦ plCrossTerm K T bPhi aPhi x y / cK) '' Set.Ico 0 (2 * π)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    rw [le_div_iff₀ hcK_pos, neg_one_mul, plCrossTerm_def]
    have hsum : plMeanWeight K T bPhi aPhi * (K : ℝ) =
        ∑ k ∈ Finset.range K, (bPhi + aPhi * (k : ℝ) * T) :=
      (sum_affineWeights_eq hK T bPhi aPhi).symm
    rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < bPhi + aPhi * (k : ℝ) * T := hpos k (Finset.mem_range.mp hk)
    have hcos := Real.neg_one_le_cos (y - 2 * x * (k : ℝ))
    nlinarith
  have himg : (fun y ↦ aoaCrossTerm K g φ x y) '' Set.Ico 0 (2 * π) =
      (fun z ↦ 0 + cK * z) '' S := by
    ext w
    simp only [Set.mem_image, S, hcross, zero_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨plCrossTerm K T bPhi aPhi x y / cK, ⟨y, hy, rfl⟩,
        by rw [mul_div_cancel₀ _ hcK_pos.ne']⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by rw [mul_div_cancel₀ _ hcK_pos.ne']⟩
  rw [sInf_aoaSumSNR_eq, himg, sInf_add_mul_image_aoa hSne hSbdd 0 hcK_pos, plLoss_def]
  change aoaGainSum K g φ + (0 + cK * sInf S) = aoaGainSum K g φ - cK * (-sInf S)
  ring

/-- Section VI design-rule optimality under affine AOA gain variation: when
$|g_0(\phi_k) g_1(\phi_k)| = b_\phi + a_\phi k T > 0$ with $a_\phi \neq 0$, a phase slope
$\alpha \in \mathcal{A}^\star$ maximizes the worst-case AOA sum-SNR
$\inf_{y \in [0, 2\pi)} S_\phi(\alpha T / 2, y)$ over $\mathcal{A}^\star$ if and only if
$\alpha$ belongs to `designRuleSet K T`. -/
theorem aoaAffine_worstCase_max_iff_designRuleSet {K : ℕ} (hK : 1 < K) {T bPhi aPhi : ℝ}
    (hT : 0 < T) (ha : aPhi ≠ 0) (g : Fin 2 → ℝ → ℂ) (φ : ℕ → ℝ)
    (hg_lin : ∀ k < K, ‖g 0 (φ k)‖ * ‖g 1 (φ k)‖ = bPhi + aPhi * (k : ℝ) * T)
    (hpos : ∀ k < K, 0 < bPhi + aPhi * (k : ℝ) * T) {α : ℝ} (hα : α ∈ phaseSlopeSet K T) :
    (∀ α' ∈ phaseSlopeSet K T,
        sInf ((fun y ↦ aoaSumSNR K g φ (α' * T / 2) y) '' Set.Ico 0 (2 * π)) ≤
          sInf ((fun y ↦ aoaSumSNR K g φ (α * T / 2) y) '' Set.Ico 0 (2 * π))) ↔
      α ∈ designRuleSet K T := by
  have hKpos : 0 < K := lt_trans Nat.zero_lt_one hK
  have hcK_pos : 0 < plMeanWeight K T bPhi aPhi * (K : ℝ) :=
    mul_pos (affineMeanWeight_pos hKpos hpos) (Nat.cast_pos.mpr hKpos)
  rw [← plLoss_min_iff_designRuleSet hK hT ha hpos hα]
  refine forall₂_congr fun α' _ ↦ ?_
  rw [aoaAffine_worstCase_eq hKpos g φ hg_lin hpos (α' * T / 2),
    aoaAffine_worstCase_eq hKpos g φ hg_lin hpos (α * T / 2),
    sub_le_sub_iff_left, mul_le_mul_iff_right₀ hcK_pos]

end AOAVariation

end Papers.arxiv_2208_00851
