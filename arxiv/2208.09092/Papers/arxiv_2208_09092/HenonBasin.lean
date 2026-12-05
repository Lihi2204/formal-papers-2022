module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.Deterministic
public import Papers.arxiv_2208_09092.Henon
public import Papers.arxiv_2208_09092.MatrixNorms

import Papers.arxiv_2208_09092.HenonBasinCertData
import Papers.arxiv_2208_09092.HenonBasinCerts
import Papers.arxiv_2208_09092.HenonBasinDecay

/-!
# Explicit Basin of Attraction for Constant Hénon VMTOC

Formalization of the explicit basin-of-attraction result from Section 2.2.1 (,
lines 469–472) of Elena Braverman and Alexandra Rodkina, *On Target-Oriented Control of Hénon and
Lozi maps* (`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `henon_const_14_03_beta_zero_explicit_basin`: for `a = 7 / 5`, `b = 3 / 10`, `β = 0`,
  `xStar := henonEqPos (7 / 5) (3 / 10)`, and every
  `α ∈ Set.Ioo (1 - 1 / (2 * (7 / 5) * xStar 0 + 3 / 10)) 1`, we have
  `0 < 1 / (2 * (7 / 5) * (1 - α)) - xStar 0`, `xStar` lies strictly in the first quadrant
  (`0 < xStar 0 ∧ 0 < xStar 1`), and for every
  `R ∈ Set.Ioo 0 (1 / (2 * (7 / 5) * (1 - α)) - xStar 0)` and `p₀ ∈ Metric.ball xStar R`,
  the constant VMTOC orbit converges to `xStar`.
- `henon_const_14_03_beta_zero_explicit_basin_l1`,
  `henon_const_14_03_beta_zero_explicit_basin_l2`: corollaries on the `ℓ_1` (`PiLp 1`) and `ℓ_2`
  (`EuclideanSpace ℝ (Fin 2)`) norm balls `Metric.ball (WithLp.toLp p xStar) R`.

## Source correspondence

- `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`, Section 2.2.1, lines 469–472):
  `henon_const_14_03_beta_zero_explicit_basin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open scoped Matrix

noncomputable section HenonBasin

private abbrev henonBetaZeroOrbit (α : ℝ) (p₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10)) (henonEqPos (7 / 5) (3 / 10))
    (fun _ ↦ Matrix.diagonal ![α, 0]) p₀

private lemma henon_beta_zero_step_coords {p₀ : Fin 2 → ℝ} (α : ℝ) (n : ℕ) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    let orb := henonBetaZeroOrbit α p₀
    let u := orb n 0 - xStar 0
    let v := orb n 1 - xStar 1
    let u' := orb (n + 1) 0 - xStar 0
    let v' := orb (n + 1) 1 - xStar 1
    let p := 1 - α
    let T := 2 * (7 / 5 : ℝ) * xStar 0
    u' = -T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v ∧ v' = (3 / 10 : ℝ) * u := by
  intro xStar orb u v u' v' p T
  have hxStar : henonMap (7 / 5) (3 / 10) xStar = xStar :=
    henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hsub : orb (n + 1) - xStar =
      Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, 0]) (henonMap (7 / 5) (3 / 10) (orb n) - xStar) := by
    dsimp only [orb, henonBetaZeroOrbit]
    rw [vmtocOrbit_succ, vmtocStep_sub_eq]
  rw [henon_controlled_sub_eq_mulVec hxStar α 0 (orb n)] at hsub
  have h0 := congrFun hsub 0
  have h1 := congrFun hsub 1
  simp only [Pi.sub_apply, ctrlMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, one_mul] at h0 h1
  constructor
  · change orb (n + 1) 0 - xStar 0 = -T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v
    rw [h0]
    have horb0 : orb n 0 + xStar 0 = u + 2 * xStar 0 := by dsimp only [u]; ring
    rw [horb0]
    dsimp only [p, T, u, v]
    ring
  · exact h1

private lemma henon_orbit_tendsto_of_sq_sum_tendsto {α : ℝ} {p₀ : Fin 2 → ℝ}
    (hsq_lim : Filter.Tendsto
      (fun n ↦
        let xStar := henonEqPos (7 / 5) (3 / 10)
        let p := henonBetaZeroOrbit α p₀ n
        (p 0 - xStar 0) ^ 2 + (p 1 - xStar 1) ^ 2)
      Filter.atTop (nhds 0)) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    Filter.Tendsto (henonBetaZeroOrbit α p₀) Filter.atTop (nhds xStar) := by
  intro xStar
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : Filter.Tendsto
      (fun n ↦ ‖henonBetaZeroOrbit α p₀ n - xStar‖ ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsq_lim
    set p := henonBetaZeroOrbit α p₀ n
    have hbd : ‖p - xStar‖ ≤ max |p 0 - xStar 0| |p 1 - xStar 1| :=
      (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hsq : ‖p - xStar‖ ^ 2 ≤ (max |p 0 - xStar 0| |p 1 - xStar 1|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rcases le_total |p 0 - xStar 0| |p 1 - xStar 1| with h | h <;>
      [rw [max_eq_right h, sq_abs] at hsq; rw [max_eq_left h, sq_abs] at hsq] <;>
      nlinarith [sq_nonneg (p 0 - xStar 0), sq_nonneg (p 1 - xStar 1)]
  have hsqrt : Filter.Tendsto
      (fun n ↦ Real.sqrt (‖henonBetaZeroOrbit α p₀ n - xStar‖ ^ 2))
      Filter.atTop (nhds (Real.sqrt 0)) := hnorm_sq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-! ### 1. Regime A: `α ∈ [64/100, 1)` -/

section RegimeA

private lemma henon_basin_regimeA {α R : ℝ} (hα_lo : (64 / 100 : ℝ) ≤ α) (hα_lt : α < 1)
    (hx_pos : 0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - henonEqPos (7 / 5) (3 / 10) 0)
    (hR : R ∈ Set.Ioo 0 (1 / (2 * (7 / 5 : ℝ) * (1 - α)) - henonEqPos (7 / 5) (3 / 10) 0))
    {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ Metric.ball (henonEqPos (7 / 5) (3 / 10)) R) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    Filter.Tendsto (henonBetaZeroOrbit α p₀) Filter.atTop (nhds xStar) := by
  intro xStar
  set p : ℝ := 1 - α
  set Rmax : ℝ := 1 / (2 * (7 / 5 : ℝ) * p) - xStar 0
  have hp_pos : 0 < p := sub_pos.mpr hα_lt
  have hp_le : p ≤ 36 / 100 := by dsimp only [p]; linarith
  have hRmax_pos : 0 < Rmax := hx_pos
  have hx_bounds := henonEqPos_14_03_bounds
  have hpRmax : p * Rmax = 5 / 14 - p * xStar 0 := by
    dsimp only [Rmax]
    have hden : (14 / 5 : ℝ) * p ≠ 0 := by positivity
    rw [mul_sub, mul_one_div, show 2 * (7 / 5 : ℝ) * p = (14 / 5 : ℝ) * p by ring]
    have : p / ((14 / 5 : ℝ) * p) = 5 / 14 := by field_simp [hp_pos.ne']
    linarith
  let V : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 + (4 / 5 : ℝ) * v ^ 2
  have hV_nonneg : ∀ u v, 0 ≤ V u v := fun u v ↦ by dsimp only [V]; positivity
  let ρ : ℝ := 999 / 1000
  have hstep : ∀ u v : ℝ, V u v ≤ (9 / 5 : ℝ) * Rmax ^ 2 →
      let u' := -2 * (7 / 5 : ℝ) * xStar 0 * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v
      let v' := (3 / 10 : ℝ) * u
      V u' v' ≤ ρ * V u v := by
    intro u v hV_bd u' v'
    have hu_sq : u ^ 2 ≤ (9 / 5 : ℝ) * Rmax ^ 2 := by
      have hv_nn : 0 ≤ (4 / 5 : ℝ) * v ^ 2 := by positivity
      dsimp only [V] at hV_bd
      linarith
    have hu_abs : |u| ≤ (1342 / 1000 : ℝ) * Rmax := by
      have hsq : |u| ^ 2 ≤ ((1342 / 1000 : ℝ) * Rmax) ^ 2 := by
        rw [sq_abs]
        have h95 : (9 / 5 : ℝ) ≤ (1342 / 1000 : ℝ) ^ 2 := by norm_num
        nlinarith [sq_nonneg Rmax]
      nlinarith [abs_nonneg u, hRmax_pos]
    let pK : ℝ := p * (7 / 5 : ℝ) * (2 * xStar 0 + u)
    have hu'_eq : u' = -pK * u + p * v := by dsimp only [u', pK]; ring
    have hpK_abs : |pK| ≤ (1342 / 2000 : ℝ) +
        (7 / 5 : ℝ) * (2 - 1342 / 1000) * (63136 / 100000) * (36 / 100) := by
      have h2x_pos : 0 < 2 * xStar 0 := by
        change 0 < 2 * henonEqPos (7 / 5) (3 / 10) 0; linarith [hx_bounds.1]
      have htri : |2 * xStar 0 + u| ≤ 2 * xStar 0 + |u| :=
        (abs_add_le _ _).trans_eq (by rw [abs_of_pos h2x_pos])
      calc |pK| = p * (7 / 5 : ℝ) * |2 * xStar 0 + u| := by
            dsimp only [pK]
            rw [abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_pos (by norm_num)]
        _ ≤ p * (7 / 5 : ℝ) * (2 * xStar 0 + (1342 / 1000 : ℝ) * Rmax) := by
            refine mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (by positivity)
        _ = (1342 / 1000 : ℝ) * (7 / 5 : ℝ) * (p * Rmax) + 2 * (7 / 5 : ℝ) * p * xStar 0 := by
            ring
        _ = (1342 / 1000 : ℝ) * (7 / 5 : ℝ) * (5 / 14 - p * xStar 0) +
              2 * (7 / 5 : ℝ) * p * xStar 0 := by rw [hpRmax]
        _ = (1342 / 2000 : ℝ) + (7 / 5 : ℝ) * (2 - 1342 / 1000) * p * xStar 0 := by ring
        _ ≤ (1342 / 2000 : ℝ) +
              (7 / 5 : ℝ) * (2 - 1342 / 1000) * (63136 / 100000) * (36 / 100) := by
            have hpx : p * xStar 0 ≤ (36 / 100 : ℝ) * (63136 / 100000) := by
              change p * henonEqPos (7 / 5) (3 / 10) 0 ≤ _
              nlinarith [hx_bounds.2]
            linarith
    have hpK_sq : pK ^ 2 ≤ ((1342 / 2000 : ℝ) +
        (7 / 5 : ℝ) * (2 - 1342 / 1000) * (63136 / 100000) * (36 / 100)) ^ 2 := by
      rw [← sq_abs pK]
      exact pow_le_pow_left₀ (abs_nonneg _) hpK_abs 2
    let A : ℝ := (4 / 5 : ℝ) * ρ - p ^ 2
    have hp_sq : p ^ 2 ≤ (36 / 100 : ℝ) ^ 2 := by nlinarith
    have hA_lo : (6696 / 10000 : ℝ) ≤ A := by dsimp only [A, ρ]; linarith
    have hA_pos : 0 < A := by linarith
    have hdisc : 0 ≤ A * (ρ - (4 / 5 : ℝ) * (3 / 10 : ℝ) ^ 2) - (4 / 5 : ℝ) * ρ * pK ^ 2 := by
      have hterm1 : (4 / 5 : ℝ) * ρ * pK ^ 2 ≤
          (4 / 5 : ℝ) * ρ * ((1342 / 2000 : ℝ) +
            (7 / 5 : ℝ) * (2 - 1342 / 1000) * (63136 / 100000) * (36 / 100)) ^ 2 :=
        mul_le_mul_of_nonneg_left hpK_sq (by dsimp only [ρ]; norm_num)
      have hterm2 : (6696 / 10000 : ℝ) * (ρ - (4 / 5 : ℝ) * (3 / 10 : ℝ) ^ 2) ≤
          A * (ρ - (4 / 5 : ℝ) * (3 / 10 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hA_lo (by dsimp only [ρ]; norm_num)
      dsimp only [ρ] at hterm1 hterm2 ⊢
      norm_num at hterm1 hterm2
      linarith
    have hscaled : 0 ≤ A * (ρ * V u v - V u' v') := by
      have hid : A * (ρ * V u v - V u' v') =
          (A * v + p * pK * u) ^ 2 +
            (A * (ρ - (4 / 5 : ℝ) * (3 / 10 : ℝ) ^ 2) - (4 / 5 : ℝ) * ρ * pK ^ 2) * u ^ 2 := by
        dsimp only [V, A]
        rw [hu'_eq]
        dsimp only [v']
        ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
    have hdiff : 0 ≤ ρ * V u v - V u' v' := nonneg_of_mul_nonneg_right hscaled hA_pos
    linarith
  let orb := henonBetaZeroOrbit α p₀
  have hV_init : V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1) ≤ (9 / 5 : ℝ) * Rmax ^ 2 := by
    have hp₀_lt : ‖p₀ - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp₀
    have h0 : |p₀ 0 - xStar 0| ≤ Rmax :=
      ((norm_le_pi_norm (p₀ - xStar) 0).trans_lt hp₀_lt).le.trans hR.2.le
    have h1 : |p₀ 1 - xStar 1| ≤ Rmax :=
      ((norm_le_pi_norm (p₀ - xStar) 1).trans_lt hp₀_lt).le.trans hR.2.le
    have h0sq : (p₀ 0 - xStar 0) ^ 2 ≤ Rmax ^ 2 := by
      rw [← sq_abs (p₀ 0 - xStar 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : (p₀ 1 - xStar 1) ^ 2 ≤ Rmax ^ 2 := by
      rw [← sq_abs (p₀ 1 - xStar 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    dsimp only [V]
    linarith
  have horb_V : ∀ n : ℕ,
      V (orb n 0 - xStar 0) (orb n 1 - xStar 1) ≤
        ρ ^ n * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1) ∧
      V (orb n 0 - xStar 0) (orb n 1 - xStar 1) ≤ (9 / 5 : ℝ) * Rmax ^ 2 := by
    intro n
    induction n with
    | zero => simpa [orb, henonBetaZeroOrbit, vmtocOrbit_zero] using hV_init
    | succ n ih =>
      obtain ⟨hu', hv'⟩ := henon_beta_zero_step_coords α n
      have hu'_rew : orb (n + 1) 0 - xStar 0 =
          -2 * (7 / 5 : ℝ) * xStar 0 * p * (orb n 0 - xStar 0) -
            (7 / 5 : ℝ) * p * (orb n 0 - xStar 0) ^ 2 + p * (orb n 1 - xStar 1) := by
        rw [hu']
        dsimp only [p]
        ring
      have hv'_rew : orb (n + 1) 1 - xStar 1 = (3 / 10 : ℝ) * (orb n 0 - xStar 0) := hv'
      have hdecay := hstep (orb n 0 - xStar 0) (orb n 1 - xStar 1) ih.2
      rw [← hu'_rew, ← hv'_rew] at hdecay
      have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; norm_num
      have hρ_le : ρ ≤ 1 := by dsimp only [ρ]; norm_num
      have hpow : V (orb (n + 1) 0 - xStar 0) (orb (n + 1) 1 - xStar 1) ≤
          ρ ^ (n + 1) * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1) := by
        calc V (orb (n + 1) 0 - xStar 0) (orb (n + 1) 1 - xStar 1)
            ≤ ρ * V (orb n 0 - xStar 0) (orb n 1 - xStar 1) := hdecay
          _ ≤ ρ * (ρ ^ n * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1)) :=
              mul_le_mul_of_nonneg_left ih.1 hρ_nn
          _ = ρ ^ (n + 1) * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1) := by rw [pow_succ', mul_assoc]
      have hpow_le : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ_nn hρ_le
      refine ⟨hpow, hpow.trans ?_⟩
      calc ρ ^ (n + 1) * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1)
          ≤ 1 * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1) :=
            mul_le_mul_of_nonneg_right hpow_le (hV_nonneg _ _)
        _ ≤ (9 / 5 : ℝ) * Rmax ^ 2 := by simpa only [one_mul] using hV_init
  have hV_lim : Filter.Tendsto (fun n ↦ V (orb n 0 - xStar 0) (orb n 1 - xStar 1))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ρ ^ n * V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun n : ℕ ↦ ρ ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_mul] using hpow.mul_const (V (p₀ 0 - xStar 0) (p₀ 1 - xStar 1))
    exact squeeze_zero (fun n ↦ hV_nonneg _ _) (fun n ↦ (horb_V n).1) hlim
  have hsq_lim : Filter.Tendsto
      (fun n ↦ (orb n 0 - xStar 0) ^ 2 + (orb n 1 - xStar 1) ^ 2) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto
        (fun n ↦ V (orb n 0 - xStar 0) (orb n 1 - xStar 1) / (4 / 5 : ℝ))
        Filter.atTop (nhds (0 / (4 / 5 : ℝ))) := hV_lim.div_const (4 / 5 : ℝ)
    rw [zero_div] at hdiv
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hdiv
    rw [le_div_iff₀ (by norm_num)]
    dsimp only [V]
    nlinarith [sq_nonneg (orb n 0 - xStar 0)]
  exact henon_orbit_tendsto_of_sq_sum_tendsto hsq_lim

end RegimeA

/-! ### 2. Regime B: Certified Lyapunov Subintervals `I₁`–`I₅` -/

section RegimeB

private lemma henon_basin_regimeB_cert (C : RegimeBCert) {α R : ℝ}
    (hp_lo : C.pLo ≤ 1 - α) (hp_hi : 1 - α ≤ C.pHi)
    (hx_pos : 0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - henonEqPos (7 / 5) (3 / 10) 0)
    (h1_sub_α : 1 - 1 / (2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10) < α)
    (hR : R ∈ Set.Ioo 0 (1 / (2 * (7 / 5 : ℝ) * (1 - α)) - henonEqPos (7 / 5) (3 / 10) 0))
    (hC : C.Valid)
    {p₀ : Fin 2 → ℝ} (hp₀ : p₀ ∈ Metric.ball (henonEqPos (7 / 5) (3 / 10)) R) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    Filter.Tendsto (henonBetaZeroOrbit α p₀) Filter.atTop (nhds xStar) := by
  intro xStar
  set p : ℝ := 1 - α
  set T : ℝ := 2 * (7 / 5 : ℝ) * xStar 0
  set Rmax : ℝ := 1 / (2 * (7 / 5 : ℝ) * p) - xStar 0
  have hp_pos_lo : 0 < C.pLo := hC.pLo_pos
  have hp_pos : 0 < p := hp_pos_lo.trans_le hp_lo
  have hRmax_pos : 0 < Rmax := hx_pos
  have hx_bounds := henonEqPos_14_03_bounds
  have hT_lo : 2 * (7 / 5 : ℝ) * (63135 / 100000) < T := by
    dsimp only [T]; change _ < 2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0
    linarith only [hx_bounds.1]
  have hT_hi : T < 2 * (7 / 5 : ℝ) * (63136 / 100000) := by
    dsimp only [T]; change 2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 < _
    linarith only [hx_bounds.2]
  have h1_sub : 0 < 1 - T * p - (3 / 10 : ℝ) * p := by
    have hden_pos : 0 < T + 3 / 10 := by linarith only [hT_lo]
    have hp_lt : p < 1 / (T + 3 / 10) := by
      have h : 1 - 1 / (T + 3 / 10) < α := h1_sub_α
      dsimp only [p]
      linarith only [h]
    have hmul := (lt_div_iff₀ hden_pos).mp hp_lt
    linarith only [hmul]
  obtain ⟨hμ₁_pos, hlam2_pos, _, hsub_eig, hmul_eig, hq2_eig,
    hμ_lo, hμ_hi, hlam_lo, hlam_hi, hA_lo, hA_hi, hc_lo, hc_hi⟩ :=
    regimeB_params_bounds C hp_pos hp_lo hp_hi hT_lo hT_hi h1_sub hC
  set S_eig := Real.sqrt ((T * p) ^ 2 + 4 * (3 / 10 : ℝ) * p)
  set μ₁ := (T * p + S_eig) / 2
  set lam2 := (-T * p + S_eig) / 2
  set A := (7 / 5 : ℝ) * p / (μ₁ + lam2) ^ 2
  set c := A * μ₁ / (1 + μ₁)
  have hc_id : c * (1 + μ₁) = A * μ₁ := by
    dsimp only [c]; field_simp [(by linarith only [hμ₁_pos] : 1 + μ₁ ≠ 0)]
  have hRmax_le : Rmax ≤ C.rHi := by
    have hp_div : 1 / (2 * (7 / 5 : ℝ) * p) ≤ 1 / (2 * (7 / 5 : ℝ) * C.pLo) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) hp_pos_lo)
        (mul_le_mul_of_nonneg_left hp_lo (by norm_num))
    have hx_ge : (63135 / 100000 : ℝ) ≤ xStar 0 := hx_bounds.1.le
    dsimp only [Rmax]; linarith only [hp_div, hx_ge, hC.rHi_ge]
  have hpRmax_le : p * Rmax ≤ C.pRHi := by
    have hpRmax_eq : p * Rmax = 5 / 14 - p * xStar 0 := by
      dsimp only [Rmax]
      rw [mul_sub, mul_one_div, show 2 * (7 / 5 : ℝ) * p = (14 / 5 : ℝ) * p by ring]
      have : p / ((14 / 5 : ℝ) * p) = 5 / 14 := by field_simp [hp_pos.ne']
      linarith only [this]
    have hpx : C.pLo * (63135 / 100000 : ℝ) ≤ p * xStar 0 :=
      mul_le_mul hp_lo hx_bounds.1.le (by norm_num) hp_pos.le
    linarith only [hpRmax_eq, hpx, hC.pRHi_ge]
  have h2aR : 2 * (7 / 5 : ℝ) * p * Rmax = 1 - T * p := by
    dsimp only [Rmax, T]
    have hne : (2 * (7 / 5 : ℝ) * p) ≠ 0 := by positivity
    rw [mul_sub, mul_one_div_cancel hne]
    ring
  have hμTp_ge1' : 1 ≤ μ₁ + T * p := by
    have hT_prod : 2 * (7 / 5 : ℝ) * (63135 / 100000 : ℝ) * C.pLo ≤ T * p :=
      mul_le_mul hT_lo.le hp_lo hp_pos_lo.le (by positivity)
    linarith only [hC.muLo_pLo_ge, hμ_lo, hT_prod]
  let u : ℕ → ℝ := fun n ↦ henonBetaZeroOrbit α p₀ n 0 - xStar 0
  let v : ℕ → ℝ := fun n ↦ henonBetaZeroOrbit α p₀ n 1 - xStar 1
  have hu0 : |u 0| < Rmax := by
    have hp₀_lt : ‖p₀ - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp₀
    have h0 : |p₀ 0 - xStar 0| < R := (norm_le_pi_norm (p₀ - xStar) 0).trans_lt hp₀_lt
    simpa [u, henonBetaZeroOrbit, vmtocOrbit_zero] using h0.trans hR.2
  have hv0 : |v 0| < Rmax := by
    have hp₀_lt : ‖p₀ - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp₀
    have h1 : |p₀ 1 - xStar 1| < R := (norm_le_pi_norm (p₀ - xStar) 1).trans_lt hp₀_lt
    simpa [v, henonBetaZeroOrbit, vmtocOrbit_zero] using h1.trans hR.2
  have hstep1 :
      let e1_1 := u 1 - (p / μ₁) * v 1
      let e2_1 := lam2 * u 1 + p * v 1
      (e1_1 + c * e1_1 ^ 2) ^ 2 + 4 * e2_1 ^ 2 ≤ C.sqC ^ 2 ∧ |e1_1| ≤ C.e1Bd := by
    obtain ⟨hu1, hv1⟩ := henon_beta_zero_step_coords α 0
    have h1 := step1_invariance C hp_pos hμ₁_pos hlam2_pos hRmax_pos hsub_eig hmul_eig hq2_eig
      hμ_hi hlam_hi hc_lo hc_hi hC hRmax_le hpRmax_le h2aR hμTp_ge1' hu0 hv0
    have hu1' : u 1 = -T * p * u 0 - (7 / 5 : ℝ) * p * u 0 ^ 2 + p * v 0 := hu1
    have hv1' : v 1 = (3 / 10 : ℝ) * u 0 := hv1
    rw [hu1', hv1']
    exact h1
  have hstep_succ : ∀ n : ℕ,
      let e1 := u n - (p / μ₁) * v n
      let e2 := lam2 * u n + p * v n
      let e1' := u (n + 1) - (p / μ₁) * v (n + 1)
      let e2' := lam2 * u (n + 1) + p * v (n + 1)
      e1' = -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2 ∧
      e2' = lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2) := fun n ↦ by
    obtain ⟨hu', hv'⟩ := henon_beta_zero_step_coords α n
    exact (henon_beta_zero_eig_step hμ₁_pos hlam2_pos hsub_eig hmul_eig hq2_eig rfl hu' hv').2
  exact henon_orbit_tendsto_of_sq_sum_tendsto <|
    lyapunov_seq_tendsto_zero C hp_pos hμ₁_pos hlam2_pos hc_id hμ_lo hμ_hi hlam_lo hlam_hi
      hA_lo hA_hi hc_lo hc_hi hC u v hstep1 hstep_succ

end RegimeB

/-! ### 3. Main Explicit Basin Theorems (`\ell_\infty`, `\ell_1`, and `\ell_2`) -/

section ExplicitBasin

/-- Explicit basin of attraction for constant VMTOC of the Hénon map (`a = 7 / 5`, `b = 3 / 10`,
`β = 0`): for any `α ∈ (1 - 1 / (2 * (7 / 5) * xStar 0 + 3 / 10), 1)`, the radius upper bound
`1 / (2 * (7 / 5) * (1 - α)) - xStar 0` is strictly positive, `xStar` lies strictly in the first
quadrant (`0 < xStar 0 ∧ 0 < xStar 1`), and for every
`R ∈ (0, 1 / (2 * (7 / 5) * (1 - α)) - xStar 0)` and `p₀ ∈ Metric.ball xStar R` (in
`Fin 2 → ℝ`, i.e., `ℓ_∞`), the controlled orbit converges to `xStar`. -/
theorem henon_const_14_03_beta_zero_explicit_basin {α : ℝ}
    (hα : α ∈ Set.Ioo (1 - 1 / (2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10)) 1) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0 ∧
      (0 < xStar 0 ∧ 0 < xStar 1) ∧
      ∀ R ∈ Set.Ioo 0 (1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0),
        ∀ p₀ ∈ Metric.ball xStar R,
          Filter.Tendsto
            (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10)) xStar
              (fun _ ↦ Matrix.diagonal ![α, 0]) p₀)
            Filter.atTop (nhds xStar) := by
  intro xStar
  have hx_bounds := henonEqPos_14_03_bounds
  have hx0_pos : 0 < xStar 0 := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hx1_pos : 0 < xStar 1 := by
    change 0 < henonEqPos (7 / 5) (3 / 10) 1
    rw [henonEqPos_one_eq]
    positivity
  have hp_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hp_lt_crit : 1 - α < 1 / (2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10) := by linarith only [hα.1]
  have hden_pos : 0 < 2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10 := by positivity
  have hmul_crit : (1 - α) * (2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10) < 1 :=
    (lt_div_iff₀ hden_pos).mp hp_lt_crit
  have hx_pos : 0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0 := by
    have h1 : xStar 0 * (2 * (7 / 5 : ℝ) * (1 - α)) < 1 := by
      have : 0 < (3 / 10 : ℝ) * (1 - α) := by positivity
      linarith only [hmul_crit, this]
    have h2 : xStar 0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) :=
      (lt_div_iff₀ (by positivity)).mpr h1
    linarith only [h2]
  refine ⟨hx_pos, ⟨hx0_pos, hx1_pos⟩, fun R hR p₀ hp₀ ↦ ?_⟩
  rcases le_or_gt (64 / 100 : ℝ) α with hA | hB
  · exact henon_basin_regimeA hA hα.2 hx_pos hR hp₀
  · have hp_ge1 : (9 / 25 : ℝ) ≤ 1 - α := by linarith only [hB]
    have hp_lt_hi : 1 - α ≤ (121 / 250 : ℝ) := by
      have hcrit_le : 1 / (2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10) ≤ 121 / 250 := by
        have hlo : (1 / (121 / 250 : ℝ) : ℝ) ≤ 2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10 := by
          change _ ≤ 2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10
          linarith only [hx_bounds.1]
        have h1 : (2 * (7 / 5 : ℝ) * xStar 0 + 3 / 10)⁻¹ ≤ (1 / (121 / 250 : ℝ) : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hlo
        rw [one_div]
        linarith only [h1, show ((1 / (121 / 250 : ℝ) : ℝ)⁻¹) = 121 / 250 by norm_num]
      exact (hp_lt_crit.trans_le hcrit_le).le
    rcases le_or_gt (1 - α) (19 / 50 : ℝ) with h1 | h1
    · exact henon_basin_regimeB_cert certI1 hp_ge1 h1 hx_pos hα.1 hR certI1_valid hp₀
    · rcases le_or_gt (1 - α) (21 / 50 : ℝ) with h2 | h2
      · exact henon_basin_regimeB_cert certI2 h1.le h2 hx_pos hα.1 hR certI2_valid hp₀
      · rcases le_or_gt (1 - α) (91 / 200 : ℝ) with h3 | h3
        · exact henon_basin_regimeB_cert certI3 h2.le h3 hx_pos hα.1 hR certI3_valid hp₀
        · rcases le_or_gt (1 - α) (12 / 25 : ℝ) with h4 | h4
          · exact henon_basin_regimeB_cert certI4 h3.le h4 hx_pos hα.1 hR certI4_valid hp₀
          · exact henon_basin_regimeB_cert certI5 h4.le hp_lt_hi hx_pos hα.1 hR certI5_valid hp₀

private lemma toLp_basis_vmtocOrbit_eq (p : ENNReal) (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (xStar : Fin 2 → ℝ) (U : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (p₀ : Fin 2 → ℝ) (n : ℕ) :
    vmtocOrbit (PiLp.basisFun p ℝ (Fin 2)) (fun x ↦ WithLp.toLp p (F x.ofLp))
      (WithLp.toLp p xStar) U (WithLp.toLp p p₀) n =
      WithLp.toLp p (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) F xStar U p₀ n) := by
  induction n with
  | zero => simp [vmtocOrbit_zero]
  | succ n ih =>
    rw [vmtocOrbit_succ, ih, vmtocOrbit_succ]
    simp only [vmtocStep_def]
    rw [Matrix.toLin_apply, Matrix.toLin_apply]
    apply (WithLp.equiv p (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;>
      simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.toLin_eq_toLin',
        Matrix.toLin'_apply] <;>
      ring

private lemma ofLp_mem_piBall_of_mem_piLpBall {p : ENNReal} [Fact (1 ≤ p)]
    {xStar : Fin 2 → ℝ} {R : ℝ} {p₀ : PiLp p (fun _ : Fin 2 ↦ ℝ)}
    (hp₀ : p₀ ∈ Metric.ball (WithLp.toLp p xStar) R) :
    p₀.ofLp ∈ Metric.ball xStar R := by
  rw [Metric.mem_ball, dist_eq_norm] at hp₀ ⊢
  have hbound : ‖p₀.ofLp - xStar‖ ≤ ‖p₀ - WithLp.toLp p xStar‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (p₀ - WithLp.toLp p xStar) i
  exact hbound.trans_lt hp₀

/-- Explicit basin of attraction in the `ℓ_1` norm (`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`) for constant
VMTOC of the Hénon map (`a = 7 / 5`, `b = 3 / 10`, `β = 0`). -/
theorem henon_const_14_03_beta_zero_explicit_basin_l1 {α : ℝ}
    (hα : α ∈ Set.Ioo (1 - 1 / (2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10)) 1) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0 ∧
      (0 < xStar 0 ∧ 0 < xStar 1) ∧
      ∀ R ∈ Set.Ioo 0 (1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0),
        ∀ p₀ ∈ Metric.ball (WithLp.toLp 1 xStar) R,
          Filter.Tendsto
            (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
              (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
              (WithLp.toLp 1 xStar) (fun _ ↦ Matrix.diagonal ![α, 0]) p₀)
            Filter.atTop (nhds (WithLp.toLp 1 xStar)) := by
  intro xStar
  obtain ⟨hx_pos, hquad, hconv⟩ := henon_const_14_03_beta_zero_explicit_basin hα
  refine ⟨hx_pos, hquad, fun R hR p₀ hp₀ ↦ ?_⟩
  have hlim := hconv R hR p₀.ofLp (ofLp_mem_piBall_of_mem_piLpBall hp₀)
  have horb_eq :
      vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
          (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
          (WithLp.toLp 1 xStar) (fun _ ↦ Matrix.diagonal ![α, 0]) p₀ =
        fun n ↦ WithLp.toLp 1
          (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10)) xStar
            (fun _ ↦ Matrix.diagonal ![α, 0]) p₀.ofLp n) := by
    funext n
    simpa only [WithLp.toLp_ofLp] using
      toLp_basis_vmtocOrbit_eq 1 (henonMap (7 / 5) (3 / 10)) xStar
        (fun _ ↦ Matrix.diagonal ![α, 0]) p₀.ofLp n
  rw [horb_eq]
  exact (PiLp.continuous_toLp 1 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hlim

/-- Explicit basin of attraction in the `ℓ_2` Euclidean norm (`EuclideanSpace ℝ (Fin 2)`) for
constant VMTOC of the Hénon map (`a = 7 / 5`, `b = 3 / 10`, `β = 0`). -/
theorem henon_const_14_03_beta_zero_explicit_basin_l2 {α : ℝ}
    (hα : α ∈ Set.Ioo (1 - 1 / (2 * (7 / 5 : ℝ) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10)) 1) :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    0 < 1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0 ∧
      (0 < xStar 0 ∧ 0 < xStar 1) ∧
      ∀ R ∈ Set.Ioo 0 (1 / (2 * (7 / 5 : ℝ) * (1 - α)) - xStar 0),
        ∀ p₀ ∈ Metric.ball (WithLp.toLp 2 xStar) R,
          Filter.Tendsto
            (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
              (WithLp.toLp 2 xStar) (fun _ ↦ Matrix.diagonal ![α, 0]) p₀)
            Filter.atTop (nhds (WithLp.toLp 2 xStar)) := by
  intro xStar
  obtain ⟨hx_pos, hquad, hconv⟩ := henon_const_14_03_beta_zero_explicit_basin hα
  refine ⟨hx_pos, hquad, fun R hR p₀ hp₀ ↦ ?_⟩
  have hlim := hconv R hR p₀.ofLp (ofLp_mem_piBall_of_mem_piLpBall hp₀)
  have horb_eq :
      vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
          (WithLp.toLp 2 xStar) (fun _ ↦ Matrix.diagonal ![α, 0]) p₀ =
        fun n ↦ WithLp.toLp 2
          (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10)) xStar
            (fun _ ↦ Matrix.diagonal ![α, 0]) p₀.ofLp n) := by
    funext n
    rw [EuclideanSpace.basisFun_toBasis]
    simpa only [WithLp.toLp_ofLp] using
      toLp_basis_vmtocOrbit_eq 2 (henonMap (7 / 5) (3 / 10)) xStar
        (fun _ ↦ Matrix.diagonal ![α, 0]) p₀.ofLp n
  rw [horb_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hlim

end ExplicitBasin

end HenonBasin

end Papers.arxiv_2208_09092
