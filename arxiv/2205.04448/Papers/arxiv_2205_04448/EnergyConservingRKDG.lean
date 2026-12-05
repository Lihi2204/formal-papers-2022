/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04448.SemiDiscreteTEC

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fully Discrete Total-Energy-Conserving and Well-Balanced RKDG Schemes

This module formalizes §3.5.2, §3.5.3, the §4.4 Yahil–Lattimer energy balance, and the §4.5
spherical energy decomposition from Weijie Zhang, Yulong Xing, and Eirik Endeve, *Energy conserving
and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical
symmetry*, `arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`), building on the
semi-discrete WB+TEC theory in `Papers.arxiv_2205_04448.SemiDiscreteTEC`.

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **§3.5.2 Weighted RK stage & Forward Euler**: `SatisfiesRKWBTECStage`,
  `rkStage_cell_totalEnergy_balance`, `rkStage_global_totalEnergy_balance`,
  `rkStage_global_totalEnergy_eq_of_zero_bc`, `rkStage_unique`, `rkStage_equilibrium_satisfies`,
  `rkStage_eq_of_equilibrium`, `SatisfiesFEWBTECStep`, `satisfiesFEWBTECStep_iff_rkStage`,
  `explicitFEWBTECStep`, `isVectorBrokenPoly_explicitFEWBTECStep`,
  `satisfiesFEWBTECStep_explicitFEWBTECStep`, `eq_of_satisfiesFEWBTECStep`,
  `fe_global_totalEnergy_balance`, `fe_global_totalEnergy_conservation`,
  `fe_integral_totalEnergy_conservation`, `fe_global_totalEnergy_conservation_reflecting`,
  `fe_well_balanced`, `fe_nonstationary_witness`.
* **§3.5.3 SSP-RK2, SSP-RK3 & Limited RK3**: `rk2_paper_eq_mismatch`, `ssp_rk2_stage_identity`,
  `ssp_rk3_stage_identities`, `SatisfiesRK2WBTECStep`, `rk2_global_totalEnergy_balance`,
  `rk2_global_totalEnergy_conservation`, `rk2_global_totalEnergy_conservation_reflecting`,
  `rk2_well_balanced`, `SatisfiesRK3WBTECStep`, `rk3_global_totalEnergy_balance`,
  `rk3_global_totalEnergy_conservation`, `rk3_global_totalEnergy_conservation_reflecting`,
  `rk3_well_balanced`, `SatisfiesLimitedRK3Step`, `limitedRK3_global_totalEnergy_conservation`,
  `limitedRK3_multistep_global_totalEnergy_conservation`, `limitedRK3_well_balanced`,
  `limitedRK3_multistep_well_balanced`.
* **§4.4 & §4.5**: `yahilSimilarityVar`, `yahilSimilarityVar_pos`, `rk3OuterEnergyCorrection`,
  `rk3StepEnergyDefect`, `rk3TotalEnergyDefect`, `rk3TotalEnergyDefect_eq_sub_add_sum`,
  `rk3TotalEnergyDefect_eq_zero`, `rk3TotalEnergyDefect_four_pi_eq_zero`,
  `sphericalInternalEnergy`, `sphericalKineticEnergy`, `sphericalGravEnergy`,
  `sphericalEnergy_decomposition`.

## Source correspondence

* §3.5.2 (`eq:fully-scheme-ef`, `eq:total-energy-ef`, `eq:prop-ef--1`–`eq:prop-ef-3`,
  Proposition 3.4, Remarks 3.5 & 3.6, ll. 714–819): `SatisfiesRKWBTECStage`,
  `SatisfiesFEWBTECStep`, `explicitFEWBTECStep`, `fe_global_totalEnergy_balance`,
  `fe_global_totalEnergy_conservation`, `fe_integral_totalEnergy_conservation`, `fe_well_balanced`,
  `fe_nonstationary_witness`.
* §3.5.3 (`eq:2ndRK`, `eq:fully-scheme-2nd-0`–`eq:fully-scheme-2nd`, `eq:standard-rk3`,
  `eq:fully-scheme-3rd-0`–`eq:fully-scheme-3rd`, ll. 824–885) & §3.6: `rk2_paper_eq_mismatch`,
  `ssp_rk2_stage_identity`, `ssp_rk3_stage_identities`, `SatisfiesRK2WBTECStep`,
  `SatisfiesRK3WBTECStep`, `SatisfiesLimitedRK3Step`, `rk2_global_totalEnergy_conservation`,
  `rk3_global_totalEnergy_conservation`, `limitedRK3_multistep_global_totalEnergy_conservation`,
  `limitedRK3_multistep_well_balanced`.
* §4.4 (`eq:correction-energy`, ll. 1213–1240) & §4.5 (ll. 1334–1338): `yahilSimilarityVar`,
  `rk3OuterEnergyCorrection`, `rk3TotalEnergyDefect`, `rk3TotalEnergyDefect_eq_zero`,
  `sphericalInternalEnergy`, `sphericalKineticEnergy`, `sphericalGravEnergy`,
  `sphericalEnergy_decomposition`.

## Formalization Notes

* In §3.5.3 (`eq:2ndRK`, `mnras_body.tex` l. 834), `w^n + (1/2) (w^{(1)} + Δt L(w^{(1)}))` omits
  the `1/2` factor on `w^n` (`rk2_paper_eq_mismatch` vs. `ssp_rk2_stage_identity`).
* In §4.4 (`eq:correction-energy`, `mnras_body.tex` ll. 1235–1238), `E_tot` omits `4π` while the
  outer flux term includes `4π` (and prints `n` for `m` and omits hats on
  `f^{(1),[3]}, f^{(2),[3]}`); `rk3TotalEnergyDefect` matches `globalTotalEnergy`, while
  `rk3TotalEnergyDefect_four_pi_eq_zero` and `sphericalEnergy_decomposition` record the exact
  `4π`-scaled identity.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

private lemma poly_eval_cont' (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

/-! ### §3.5.2 General weighted RK stage and Forward Euler WB+TEC scheme -/

section RKStageAndForwardEuler

variable {N : ℕ}

/-- General `s`-stage weighted RK WB+TEC update from `uOld` to `uNew` with step size `c`, stage
states `uStages`, weights `w`, and outer boundary potentials `ΦR_old, ΦR_new`. -/
def SatisfiesRKWBTECStage {s : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new c : ℝ) (w : Fin s → ℝ)
    (uStages : Fin s → Fin 3 → Fin N → ℝ[X]) (uOld uNew : Fin 3 → Fin N → ℝ[X]) : Prop :=
  IsVectorBrokenPoly k uNew ∧
    ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
      (∫ r in x j.castSucc..x j.succ, (evalVectorCell uNew j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
        (∫ r in x j.castSucc..x j.succ,
          (evalVectorCell uOld j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) +
        c * ((∑ m : Fin s, w m * (dgFluxCell γ x (uStages m)
              (wbInterfaceFlux bc k γ G θ x (uStages m)) j v +
            wbMomentumSourceCell k γ G θ x g0 (uStages m) j (v 1 j))) +
          tecEnergySourceCell x (∑ m : Fin s, w m • uStages m)
            (fun face ↦ ∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x (uStages m) face)
            (c⁻¹ • (uNew 0 - uOld 0))
            (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
              discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j (v 2 j))

@[simp, grind =] lemma satisfiesRKWBTECStage_iff {s : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ)
    (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new c : ℝ) (w : Fin s → ℝ)
    (uStages : Fin s → Fin 3 → Fin N → ℝ[X]) (uOld uNew : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w uStages uOld uNew ↔
      IsVectorBrokenPoly k uNew ∧
        ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
          (∫ r in x j.castSucc..x j.succ,
              (evalVectorCell uNew j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
            (∫ r in x j.castSucc..x j.succ,
              (evalVectorCell uOld j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) +
            c * ((∑ m : Fin s, w m * (dgFluxCell γ x (uStages m)
                  (wbInterfaceFlux bc k γ G θ x (uStages m)) j v +
                wbMomentumSourceCell k γ G θ x g0 (uStages m) j (v 1 j))) +
              tecEnergySourceCell x (∑ m : Fin s, w m • uStages m)
                (fun face ↦ ∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x (uStages m) face)
                (c⁻¹ • (uNew 0 - uOld 0))
                (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
                  discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j (v 2 j)) := Iff.rfl

/-- Cellwise total energy balance for any weighted RK WB+TEC stage with nonzero step `c`. -/
theorem rkStage_cell_totalEnergy_balance {s k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) (ΦR_old ΦR_new : ℝ) {c : ℝ} (hc : c ≠ 0) (w : Fin s → ℝ)
    (uStages : Fin s → Fin 3 → Fin N → ℝ[X]) {uOld uNew : Fin 3 → Fin N → ℝ[X]}
    (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w uStages uOld uNew)
    (j : Fin N) :
    let fhatBar := fun face ↦ ∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x (uStages m) face
    let Φ_old := discretePotential G x g0 ΦR_old (uOld 0)
    let Φ_new := discretePotential G x g0 ΦR_new (uNew 0)
    let Φ_mid := fun r ↦ (Φ_old r + Φ_new r) / 2
    let F_old := discreteGravFlux G x g0 (uOld 0); let F_new := discreteGravFlux G x g0 (uNew 0)
    cellTotalEnergy G x g0 ΦR_new uNew j - cellTotalEnergy G x g0 ΦR_old uOld j +
      c * ((x j.succ) ^ 2 * (fhatBar j.succ 2 + fhatBar j.succ 0 * Φ_mid (x j.succ)) -
        (x j.castSucc) ^ 2 * (fhatBar j.castSucc 2 + fhatBar j.castSucc 0 * Φ_mid (x j.castSucc)))
      - (1 / (8 * Real.pi * G)) *
        ((F_old (x j.succ) * Φ_new (x j.succ) - F_new (x j.succ) * Φ_old (x j.succ)) -
          (F_old (x j.castSucc) * Φ_new (x j.castSucc) -
            F_new (x j.castSucc) * Φ_old (x j.castSucc))) = 0 := by
  intro fhatBar Φ_old Φ_new Φ_mid F_old F_new; set a := x j.castSucc; set b := x j.succ
  have hab := hx.le_succ j
  have hsub : Icc a b ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hΦoc := (continuousOn_discretePotential G hx hbc ΦR_old (hOld 0)).mono hsub
  have hΦnc := (continuousOn_discretePotential G hx hbc ΦR_new (hstep.1 0)).mono hsub
  let v1 : Fin 3 → Fin N → ℝ[X] := singleComp 2 j 1
  have htest := hstep.2 j v1 (isVectorBrokenPoly_singleComp 2 j
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))))
  have hdot : ∀ u : Fin 3 → Fin N → ℝ[X], (∫ r in a..b,
      (evalVectorCell u j r ⬝ᵥ evalVectorCell v1 j r) * r ^ 2) =
      ∫ r in a..b, (u 2 j).eval r * r ^ 2 := fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
    simp [v1, singleComp_apply, dotProduct, Fin.sum_univ_three]
  have hsum_dg : (∑ m : Fin s, w m * (dgFluxCell γ x (uStages m)
      (wbInterfaceFlux bc k γ G θ x (uStages m)) j v1 +
      wbMomentumSourceCell k γ G θ x g0 (uStages m) j (v1 1 j))) =
      -(b ^ 2 * fhatBar j.succ 2 - a ^ 2 * fhatBar j.castSucc 2) := by
    have heach : ∀ m : Fin s, w m * (dgFluxCell γ x (uStages m)
        (wbInterfaceFlux bc k γ G θ x (uStages m)) j v1 +
        wbMomentumSourceCell k γ G θ x g0 (uStages m) j (v1 1 j)) =
        -(b ^ 2 * (w m * wbInterfaceFlux bc k γ G θ x (uStages m) j.succ 2) -
          a ^ 2 * (w m * wbInterfaceFlux bc k γ G θ x (uStages m) j.castSucc 2)) := fun m ↦ by
      rw [dgFluxCell_singleComp_eq, show v1 1 j = 0 by simp [v1, singleComp_apply],
        wbMomentumSourceCell_zero]
      simp [Polynomial.eval_one, Polynomial.derivative_one]; ring
    simp_rw [heach, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [fhatBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htec_c : c * tecEnergySourceCell x (∑ m : Fin s, w m • uStages m) fhatBar
      (c⁻¹ • (uNew 0 - uOld 0)) Φ_mid j (v1 2 j) =
      -c * (b ^ 2 * fhatBar j.succ 0 * Φ_mid b - a ^ 2 * fhatBar j.castSucc 0 * Φ_mid a) -
      ∫ r in a..b, ((uNew 0 j).eval r - (uOld 0 j).eval r) * Φ_mid r * r ^ 2 := by
    have hc_int : (∫ r in a..b, c * (((c⁻¹ • (uNew 0 - uOld 0)) j).eval r * Φ_mid r * r ^ 2)) =
        ∫ r in a..b, ((uNew 0 j).eval r - (uOld 0 j).eval r) * Φ_mid r * r ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [Pi.smul_apply, Pi.sub_apply, Polynomial.eval_smul, Polynomial.eval_sub,
          smul_eq_mul]; field_simp [hc]
    rw [show v1 2 j = 1 by simp [v1, singleComp_apply], tecEnergySourceCell_one, mul_sub,
      ← intervalIntegral.integral_const_mul, hc_int]; ring
  rw [hdot uNew, hdot uOld, mul_add, hsum_dg, htec_c] at htest
  have hgreen := discretePotential_green_cell G hx hbc hbc ΦR_old ΦR_new (hOld 0) (hstep.1 0) j
  have h8ne : 8 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hpartII : (1 / 2 : ℝ) * ∫ r in a..b, ((uOld 0 j).eval r * Φ_new r - (uNew 0 j).eval r *
      Φ_old r) * r ^ 2 = (1 / (8 * Real.pi * G)) * ((F_old b * Φ_new b - F_new b * Φ_old b) -
        (F_old a * Φ_new a - F_new a * Φ_old a)) := by
    have hm : (8 * Real.pi * G) * ((1 / 2 : ℝ) * ∫ r in a..b, ((uOld 0 j).eval r * Φ_new r -
        (uNew 0 j).eval r * Φ_old r) * r ^ 2) = (F_old b * Φ_new b - F_new b * Φ_old b) -
        (F_old a * Φ_new a - F_new a * Φ_old a) := by
      rw [← mul_assoc, show 8 * Real.pi * G * (1 / 2 : ℝ) = 4 * Real.pi * G by ring, hgreen]
    rw [show (1 / 2 : ℝ) * ∫ r in a..b, ((uOld 0 j).eval r * Φ_new r - (uNew 0 j).eval r *
      Φ_old r) * r ^ 2 = (1 / (8 * Real.pi * G)) * ((8 * Real.pi * G) * ((1 / 2 : ℝ) *
        ∫ r in a..b, ((uOld 0 j).eval r * Φ_new r - (uNew 0 j).eval r * Φ_old r) * r ^ 2)) by
      field_simp [h8ne], hm]
  have hipf : ∀ (p : ℝ[X]) {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
      IntervalIntegrable (fun r ↦ p.eval r * f r * r ^ 2) volume a b := fun p {_} hf ↦
    (((poly_eval_cont' p).continuousOn.mul hf).mul
      (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hab
  have hgrav_id : (1 / 2 : ℝ) * (∫ r in a..b, (uNew 0 j).eval r * Φ_new r * r ^ 2) -
      (1 / 2 : ℝ) * (∫ r in a..b, (uOld 0 j).eval r * Φ_old r * r ^ 2) =
      (∫ r in a..b, ((uNew 0 j).eval r - (uOld 0 j).eval r) * Φ_mid r * r ^ 2) +
      (1 / 2 : ℝ) * ∫ r in a..b,
        ((uOld 0 j).eval r * Φ_new r - (uNew 0 j).eval r * Φ_old r) * r ^ 2 := by
    have h2 : IntervalIntegrable (fun r ↦ ((uNew 0 j).eval r - (uOld 0 j).eval r) * Φ_mid r *
        r ^ 2) volume a b :=
      ((((poly_eval_cont' _).continuousOn.sub (poly_eval_cont' _).continuousOn).mul
        ((hΦoc.add hΦnc).div_const 2)).mul
        (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hab
    have h3 : IntervalIntegrable (fun r ↦ (1 / 2 : ℝ) *
        (((uOld 0 j).eval r * Φ_new r - (uNew 0 j).eval r * Φ_old r) * r ^ 2)) volume a b :=
      (continuousOn_const.mul ((((poly_eval_cont' _).continuousOn.mul hΦnc).sub
        ((poly_eval_cont' _).continuousOn.mul hΦoc)).mul
        (continuous_pow 2).continuousOn)).intervalIntegrable_of_Icc hab
    rw [← mul_sub, ← intervalIntegral.integral_sub (hipf (uNew 0 j) hΦnc) (hipf (uOld 0 j) hΦoc),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h2 h3]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [Φ_mid]; ring
  rw [cellTotalEnergy_eq_split G hx hbc ΦR_new (hstep.1 0) j,
    cellTotalEnergy_eq_split G hx hbc ΦR_old (hOld 0) j]
  linarith [hgrav_id, hpartII, htest]

/-- Global total energy balance with general outer BCs for any weighted RK WB+TEC stage. -/
theorem rkStage_global_totalEnergy_balance {s k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (ΦR_old ΦR_new : ℝ) {c : ℝ} (hc : c ≠ 0) (w : Fin s → ℝ)
    (uStages : Fin s → Fin 3 → Fin N → ℝ[X]) {uOld uNew : Fin 3 → Fin N → ℝ[X]}
    (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRKWBTECStage bc k γ G θ x 0 ΦR_old ΦR_new c w uStages uOld uNew) :
    let fhatBar := fun face ↦ ∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x (uStages m) face
    let F_old := discreteGravFlux G x 0 (uOld 0); let F_new := discreteGravFlux G x 0 (uNew 0)
    globalTotalEnergy G x 0 ΦR_new uNew - globalTotalEnergy G x 0 ΦR_old uOld +
      c * (x (Fin.last N)) ^ 2 *
        (fhatBar (Fin.last N) 2 + fhatBar (Fin.last N) 0 * ((ΦR_old + ΦR_new) / 2)) -
      (1 / (8 * Real.pi * G)) *
        (F_old (x (Fin.last N)) * ΦR_new - F_new (x (Fin.last N)) * ΦR_old) = 0 := by
  intro fhatBar F_old F_new; have hbc : ValidRadialPoissonBC x 0 := Or.inl ⟨hx0, rfl⟩
  let Φ_old := discretePotential G x 0 ΦR_old (uOld 0)
  let Φ_new := discretePotential G x 0 ΦR_new (uNew 0)
  let W : Fin (N + 1) → ℝ := fun m ↦
    c * (x m) ^ 2 * (fhatBar m 2 + fhatBar m 0 * ((Φ_old (x m) + Φ_new (x m)) / 2)) -
      (1 / (8 * Real.pi * G)) * (F_old (x m) * Φ_new (x m) - F_new (x m) * Φ_old (x m))
  have hcell : ∀ j : Fin N, cellTotalEnergy G x 0 ΦR_new uNew j -
      cellTotalEnergy G x 0 ΦR_old uOld j = -(W j.succ - W j.castSucc) := fun j ↦ by
    have h := rkStage_cell_totalEnergy_balance bc hG hx hbc ΦR_old ΦR_new hc w uStages hOld hstep j
    dsimp only [W, Φ_old, Φ_new, F_old, F_new]; linarith
  rw [globalTotalEnergy_def, globalTotalEnergy_def, ← Finset.sum_sub_distrib]
  simp_rw [hcell, Finset.sum_neg_distrib, fin_sum_sub_faces W]
  have hW0 : W 0 = 0 := by simp [W, hx0, F_old, F_new, discreteGravFlux_def]
  have hWlast : W (Fin.last N) = c * (x (Fin.last N)) ^ 2 * (fhatBar (Fin.last N) 2 +
      fhatBar (Fin.last N) 0 * ((ΦR_old + ΦR_new) / 2)) - (1 / (8 * Real.pi * G)) *
      (F_old (x (Fin.last N)) * ΦR_new - F_new (x (Fin.last N)) * ΦR_old) := by
    simp [W, Φ_old, Φ_new]
  rw [hW0, sub_zero, hWlast]; ring

/-- Exact global total energy conservation for any weighted RK WB+TEC stage with zero outer
potential (`ΦR_old = ΦR_new = 0`) and vanishing weighted outer energy flux. -/
theorem rkStage_global_totalEnergy_eq_of_zero_bc {s k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {c : ℝ}
    (hc : c ≠ 0) (w : Fin s → ℝ) (uStages : Fin s → Fin 3 → Fin N → ℝ[X])
    {uOld uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRKWBTECStage bc k γ G θ x 0 0 0 c w uStages uOld uNew)
    (hfN : (∑ m : Fin s, w m * wbInterfaceFlux bc k γ G θ x (uStages m) (Fin.last N) 2) = 0) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld := by
  have hbal := rkStage_global_totalEnergy_balance bc hG hx hx0 0 0 hc w uStages hOld hstep
  have h2 : (∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x (uStages m) (Fin.last N)) 2 = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfN
  simp only [h2, add_zero, zero_div, mul_zero, sub_zero] at hbal; linarith

/-- Uniqueness of the updated state `uNew` in `IsVectorBrokenPoly k` for any weighted RK WB+TEC
stage (`0 ≤ x 0`). -/
theorem rkStage_unique {s k : ℕ} (bc : OuterBC) {γ G : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR_old ΦR_new c : ℝ) (w : Fin s → ℝ)
    (uStages : Fin s → Fin 3 → Fin N → ℝ[X]) (uOld : Fin 3 → Fin N → ℝ[X])
    {uNew₁ uNew₂ : Fin 3 → Fin N → ℝ[X]}
    (h1 : SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w uStages uOld uNew₁)
    (h2 : SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w uStages uOld uNew₂) :
    uNew₁ = uNew₂ := by
  have heq_comp : ∀ (i : Fin 3) (j : Fin N),
      (∀ q ∈ Polynomial.degreeLE ℝ k, (∫ r in x j.castSucc..x j.succ,
        (uNew₁ i j).eval r * q.eval r * r ^ 2) =
        ∫ r in x j.castSucc..x j.succ, (uNew₂ i j).eval r * q.eval r * r ^ 2) →
      uNew₁ i j = uNew₂ i j := fun i j hq ↦ by
    have hd_mem := Submodule.sub_mem _ (h1.1 i j) (h2.1 i j)
    have hzero : (∫ r in x j.castSucc..x j.succ, (uNew₁ i j - uNew₂ i j).eval r ^ 2 * r ^ 2) =
        0 := by
      have hi : ∀ p : ℝ[X], IntervalIntegrable (fun r ↦ p.eval r *
          (uNew₁ i j - uNew₂ i j).eval r * r ^ 2) volume (x j.castSucc) (x j.succ) := fun p ↦
        (((poly_eval_cont' p).mul (poly_eval_cont' _)).mul
          (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr (g := fun r ↦ (uNew₁ i j).eval r *
            (uNew₁ i j - uNew₂ i j).eval r * r ^ 2 - (uNew₂ i j).eval r *
            (uNew₁ i j - uNew₂ i j).eval r * r ^ 2) fun _ _ ↦ by
          simp only [Polynomial.eval_sub]; ring,
        intervalIntegral.integral_sub (hi (uNew₁ i j)) (hi (uNew₂ i j)),
        hq (uNew₁ i j - uNew₂ i j) hd_mem, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_integral_sq_mul_r_sq_eq_zero
      (hx0.trans (hx.monotone (Fin.zero_le _))) (hx.lt_succ j) hzero)
  have htest_i : ∀ (i : Fin 3) (j : Fin N) (q : ℝ[X]) (u : Fin 3 → Fin N → ℝ[X]),
      (∫ r in x j.castSucc..x j.succ,
        (evalVectorCell u j r ⬝ᵥ evalVectorCell (singleComp i j q) j r) * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (u i j).eval r * q.eval r * r ^ 2 := fun i j q _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by
      fin_cases i <;> simp [singleComp_apply, dotProduct, Fin.sum_univ_three]
  have h0 : uNew₁ 0 = uNew₂ 0 := by
    ext j : 1; refine heq_comp 0 j fun q hq ↦ ?_
    have e1 := h1.2 j (singleComp 0 j q) (isVectorBrokenPoly_singleComp 0 j hq)
    have e2 := h2.2 j (singleComp 0 j q) (isVectorBrokenPoly_singleComp 0 j hq)
    rw [htest_i 0 j q, htest_i 0 j q, show singleComp 0 j q 2 j = 0 by simp [singleComp_apply],
      tecEnergySourceCell_zero] at e1 e2; linarith
  ext i j : 2; refine heq_comp i j fun q hq ↦ ?_
  have e1 := h1.2 j (singleComp i j q) (isVectorBrokenPoly_singleComp i j hq)
  have e2 := h2.2 j (singleComp i j q) (isVectorBrokenPoly_singleComp i j hq)
  rw [htest_i i j q, htest_i i j q] at e1 e2; rw [h0] at e1; linarith

/-- Equilibrium invariance (existence): if `uOld` and every stage state equal `uh0`, then
`uNew = uh0` satisfies `SatisfiesRKWBTECStage`. -/
theorem rkStage_equilibrium_satisfies {s : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ)
    (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_new c : ℝ) (w : Fin s → ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w (fun _ ↦ uh0) uh0 uh0 := by
  intro uh0
  obtain ⟨_, hmom, hfl, hdg⟩ := equilibrium_wb_parts hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
  have hmom' : uh0 1 = 0 := hmom
  have hfl' : ∀ m, wbInterfaceFlux bc k γ G θ x uh0 m 0 = 0 := hfl
  refine ⟨isVectorBrokenPoly_vectorGaussRadauProj k x _, fun j v _ ↦ ?_⟩
  have hsum : (∑ m : Fin s, w m * (dgFluxCell γ x uh0 (wbInterfaceFlux bc k γ G θ x uh0) j v +
      wbMomentumSourceCell k γ G θ x g0 uh0 j (v 1 j))) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hdg j v, mul_zero]
  have htec : ∀ Φ : ℝ → ℝ, tecEnergySourceCell x (∑ m : Fin s, w m • uh0)
      (fun face ↦ ∑ m : Fin s, w m • wbInterfaceFlux bc k γ G θ x uh0 face)
      (c⁻¹ • (uh0 0 - uh0 0)) Φ j (v 2 j) = 0 := fun Φ ↦
    tecEnergySourceCell_eq_zero_of_static x Φ
      (by simp [Finset.sum_apply, hfl' j.castSucc]) (by simp [Finset.sum_apply, hfl' j.succ])
      (by simp) (by simp [Finset.sum_apply, hmom']) (v 2 j)
  dsimp only; rw [hsum, htec _, add_zero, mul_zero, add_zero]

/-- Equilibrium invariance (uniqueness): if `uOld` and every stage state equal `uh0`, then every
solution `uNew` of `SatisfiesRKWBTECStage` equals `uh0`. -/
theorem rkStage_eq_of_equilibrium {s : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ)
    (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_new c : ℝ) (w : Fin s → ℝ) {uNew : Fin 3 → Fin N → ℝ[X]}
    (hstep : SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new c w
      (fun _ ↦ vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ))
      (vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)) uNew) :
    uNew = vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ) :=
  rkStage_unique bc hx (hx0 ▸ le_rfl) g0 ΦR_old ΦR_new c w _ _ hstep
    (rkStage_equilibrium_satisfies hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_new c w)

/-- Fully discrete Forward Euler WB+TEC DG scheme. -/
def SatisfiesFEWBTECStep (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR_old ΦR_new Δt : ℝ) (uOld uNew : Fin 3 → Fin N → ℝ[X]) : Prop :=
  IsVectorBrokenPoly k uNew ∧
    ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
      (∫ r in x j.castSucc..x j.succ, (evalVectorCell uNew j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
        (∫ r in x j.castSucc..x j.succ,
          (evalVectorCell uOld j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) +
        Δt * (dgFluxCell γ x uOld (wbInterfaceFlux bc k γ G θ x uOld) j v +
          wbMomentumSourceCell k γ G θ x g0 uOld j (v 1 j) +
          tecEnergySourceCell x uOld (wbInterfaceFlux bc k γ G θ x uOld)
            (Δt⁻¹ • (uNew 0 - uOld 0))
            (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
              discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j (v 2 j))

@[simp, grind =] lemma satisfiesFEWBTECStep_iff (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new Δt : ℝ) (uOld uNew : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld uNew ↔
      IsVectorBrokenPoly k uNew ∧
        ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
          (∫ r in x j.castSucc..x j.succ,
              (evalVectorCell uNew j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
            (∫ r in x j.castSucc..x j.succ,
              (evalVectorCell uOld j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) +
            Δt * (dgFluxCell γ x uOld (wbInterfaceFlux bc k γ G θ x uOld) j v +
              wbMomentumSourceCell k γ G θ x g0 uOld j (v 1 j) +
              tecEnergySourceCell x uOld (wbInterfaceFlux bc k γ G θ x uOld)
                (Δt⁻¹ • (uNew 0 - uOld 0))
                (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
                  discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j (v 2 j)) := Iff.rfl

/-- Equivalence between `SatisfiesFEWBTECStep` and the 1-stage weighted RK WB+TEC predicate. -/
theorem satisfiesFEWBTECStep_iff_rkStage (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new Δt : ℝ) (uOld uNew : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld uNew ↔
      SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1] ![uOld] uOld uNew := by
  simp [satisfiesFEWBTECStep_iff, satisfiesRKWBTECStage_iff]

/-- Explicit 3-stage constructive Forward Euler WB+TEC update using cellwise `r^2`-weighted Riesz
representation: first `ρNew`, then `mNew`, then `ENew` using `ρNew` and `ΦNew`. -/
noncomputable def explicitFEWBTECStep (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new Δt : ℝ) (uOld : Fin 3 → Fin N → ℝ[X]) :
    Fin 3 → Fin N → ℝ[X] :=
  let fhat := wbInterfaceFlux bc k γ G θ x uOld
  let ρNew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
    (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 0 j).eval r * q.eval r * r ^ 2) +
      Δt * dgFluxCell γ x uOld fhat j (singleComp 0 j q))
  let mNew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
    (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 1 j).eval r * q.eval r * r ^ 2) +
      Δt * (dgFluxCell γ x uOld fhat j (singleComp 1 j q) +
        wbMomentumSourceCell k γ G θ x g0 uOld j q))
  let Φmid := fun r ↦
    (discretePotential G x g0 ΦR_old (uOld 0) r + discretePotential G x g0 ΦR_new ρNew r) / 2
  let ENew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
    (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 2 j).eval r * q.eval r * r ^ 2) +
      Δt * (dgFluxCell γ x uOld fhat j (singleComp 2 j q) +
        tecEnergySourceCell x uOld fhat (Δt⁻¹ • (ρNew - uOld 0)) Φmid j q))
  ![ρNew, mNew, ENew]

lemma explicitFEWBTECStep_def (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new Δt : ℝ) (uOld : Fin 3 → Fin N → ℝ[X]) :
    explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld =
      let fhat := wbInterfaceFlux bc k γ G θ x uOld
      let ρNew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
        (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 0 j).eval r * q.eval r * r ^ 2) +
          Δt * dgFluxCell γ x uOld fhat j (singleComp 0 j q))
      let mNew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
        (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 1 j).eval r * q.eval r * r ^ 2) +
          Δt * (dgFluxCell γ x uOld fhat j (singleComp 1 j q) +
            wbMomentumSourceCell k γ G θ x g0 uOld j q))
      let Φmid := fun r ↦
        (discretePotential G x g0 ΦR_old (uOld 0) r + discretePotential G x g0 ΦR_new ρNew r) / 2
      let ENew : Fin N → ℝ[X] := fun j ↦ solveCellRieszRSq k (x j.castSucc) (x j.succ)
        (polyLin k fun q ↦ (∫ r in x j.castSucc..x j.succ, (uOld 2 j).eval r * q.eval r * r ^ 2) +
          Δt * (dgFluxCell γ x uOld fhat j (singleComp 2 j q) +
            tecEnergySourceCell x uOld fhat (Δt⁻¹ • (ρNew - uOld 0)) Φmid j q))
      ![ρNew, mNew, ENew] := rfl

/-- `explicitFEWBTECStep` always lies in `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_explicitFEWBTECStep (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_new Δt : ℝ) (uOld : Fin 3 → Fin N → ℝ[X]) :
    IsVectorBrokenPoly k (explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld) := by
  intro i j; rw [explicitFEWBTECStep_def]
  fin_cases i <;> exact solveCellRieszRSq_mem_degreeLE k _ _ _

/-- Under cellwise density positivity (or zero momentum), `explicitFEWBTECStep` satisfies
`SatisfiesFEWBTECStep`. -/
theorem satisfiesFEWBTECStep_explicitFEWBTECStep (bc : OuterBC) {k : ℕ} (γ G : ℝ) (θ : ℝ → ℝ)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    (ΦR_old ΦR_new Δt : ℝ) {uOld : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hreg : ∀ j : Fin N, (∀ r ∈ meshCell x j, (uOld 0 j).eval r ≠ 0) ∨ uOld 1 j = 0) :
    SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld
      (explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld) := by
  set uNew := explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld
  set fhat := wbInterfaceFlux bc k γ G θ x uOld
  refine ⟨isVectorBrokenPoly_explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld,
    fun j v hv ↦ ?_⟩
  have ha := hbc.vertex_nonneg hx j.castSucc; have hab := hx.lt_succ j
  have hsub : meshCell x j ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hΦmc : ContinuousOn (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
      discretePotential G x g0 ΦR_new (uNew 0) r) / 2) (meshCell x j) :=
    (((continuousOn_discretePotential G hx hbc ΦR_old (hOld 0)).mono hsub).add
      ((continuousOn_discretePotential G hx hbc ΦR_new
        ((isVectorBrokenPoly_explicitFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld)
          0)).mono hsub)).div_const 2
  have hba : ∀ (i : Fin 3) (p q : ℝ[X]), (∫ r in x j.castSucc..x j.succ, (uOld i j).eval r *
      (p + q).eval r * r ^ 2) = (∫ r in x j.castSucc..x j.succ, (uOld i j).eval r * p.eval r *
      r ^ 2) + ∫ r in x j.castSucc..x j.succ, (uOld i j).eval r * q.eval r * r ^ 2 := fun i ↦
    integral_r_sq_poly_add hab.le ((poly_eval_cont' _).mul (continuous_pow 2)).continuousOn
  have hc0 : (∫ r in x j.castSucc..x j.succ, (uNew 0 j).eval r * (v 0 j).eval r * r ^ 2) =
      (∫ r in x j.castSucc..x j.succ, (uOld 0 j).eval r * (v 0 j).eval r * r ^ 2) +
        Δt * dgFluxCell γ x uOld fhat j (singleComp 0 j (v 0 j)) := by
    have hu0 : uNew 0 j = solveCellRieszRSq k (x j.castSucc) (x j.succ) (polyLin k fun q ↦
        (∫ r in x j.castSucc..x j.succ, (uOld 0 j).eval r * q.eval r * r ^ 2) +
          Δt * dgFluxCell γ x uOld fhat j (singleComp 0 j q)) := by
      dsimp only [uNew]; rw [explicitFEWBTECStep_def]; rfl
    rw [hu0, integral_solveCellRieszRSq_mul_r_sq ha hab _ (hv 0 j)]
    exact polyLin_apply_eq (by simp [dgFluxCell_singleComp_eq])
      (fun p q _ _ ↦ by rw [hba 0 p q, dgFluxCell_singleComp_add γ hx (hreg j)]; ring)
      (fun c p _ ↦ by rw [integral_r_sq_poly_smul, dgFluxCell_singleComp_smul]; ring) (hv 0 j)
  have hc1 : (∫ r in x j.castSucc..x j.succ, (uNew 1 j).eval r * (v 1 j).eval r * r ^ 2) =
      (∫ r in x j.castSucc..x j.succ, (uOld 1 j).eval r * (v 1 j).eval r * r ^ 2) +
        Δt * (dgFluxCell γ x uOld fhat j (singleComp 1 j (v 1 j)) +
          wbMomentumSourceCell k γ G θ x g0 uOld j (v 1 j)) := by
    have hu1 : uNew 1 j = solveCellRieszRSq k (x j.castSucc) (x j.succ) (polyLin k fun q ↦
        (∫ r in x j.castSucc..x j.succ, (uOld 1 j).eval r * q.eval r * r ^ 2) +
          Δt * (dgFluxCell γ x uOld fhat j (singleComp 1 j q) +
            wbMomentumSourceCell k γ G θ x g0 uOld j q)) := by
      dsimp only [uNew]; rw [explicitFEWBTECStep_def]; rfl
    rw [hu1, integral_solveCellRieszRSq_mul_r_sq ha hab _ (hv 1 j)]
    exact polyLin_apply_eq (by simp [dgFluxCell_singleComp_eq, wbMomentumSourceCell_zero])
      (fun p q _ _ ↦ by rw [hba 1 p q, dgFluxCell_singleComp_add γ hx (hreg j),
        wbMomentumSourceCell_add γ G θ hx hbc (hOld 0) (hreg j)]; ring)
      (fun c p _ ↦ by rw [integral_r_sq_poly_smul, dgFluxCell_singleComp_smul,
        wbMomentumSourceCell_smul]; ring) (hv 1 j)
  have hc2 : (∫ r in x j.castSucc..x j.succ, (uNew 2 j).eval r * (v 2 j).eval r * r ^ 2) =
      (∫ r in x j.castSucc..x j.succ, (uOld 2 j).eval r * (v 2 j).eval r * r ^ 2) +
        Δt * (dgFluxCell γ x uOld fhat j (singleComp 2 j (v 2 j)) +
          tecEnergySourceCell x uOld fhat (Δt⁻¹ • (uNew 0 - uOld 0))
            (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
              discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j (v 2 j)) := by
    have hu2 : uNew 2 j = solveCellRieszRSq k (x j.castSucc) (x j.succ) (polyLin k fun q ↦
        (∫ r in x j.castSucc..x j.succ, (uOld 2 j).eval r * q.eval r * r ^ 2) +
          Δt * (dgFluxCell γ x uOld fhat j (singleComp 2 j q) +
            tecEnergySourceCell x uOld fhat (Δt⁻¹ • (uNew 0 - uOld 0))
              (fun r ↦ (discretePotential G x g0 ΦR_old (uOld 0) r +
                discretePotential G x g0 ΦR_new (uNew 0) r) / 2) j q)) := by
      dsimp only [uNew]; rw [explicitFEWBTECStep_def]; rfl
    rw [hu2, integral_solveCellRieszRSq_mul_r_sq ha hab _ (hv 2 j)]
    exact polyLin_apply_eq (by simp [dgFluxCell_singleComp_eq])
      (fun p q _ _ ↦ by rw [hba 2 p q, dgFluxCell_singleComp_add γ hx (hreg j),
        tecEnergySourceCell_add hx _ _ _ hΦmc]; ring)
      (fun c p _ ↦ by rw [integral_r_sq_poly_smul, dgFluxCell_singleComp_smul,
        tecEnergySourceCell_smul]; ring) (hv 2 j)
  have hsum_v : ∀ u : Fin 3 → Fin N → ℝ[X], (∫ r in x j.castSucc..x j.succ,
      (evalVectorCell u j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
      ∑ i : Fin 3, ∫ r in x j.castSucc..x j.succ, (u i j).eval r * (v i j).eval r * r ^ 2 := by
    intro u
    have hi : ∀ i : Fin 3, IntervalIntegrable (fun r ↦ (u i j).eval r * (v i j).eval r * r ^ 2)
        volume (x j.castSucc) (x j.succ) := fun i ↦
      (((poly_eval_cont' (u i j)).mul (poly_eval_cont' (v i j))).mul
        (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (g := fun r ↦ ∑ i : Fin 3,
        (u i j).eval r * (v i j).eval r * r ^ 2) fun _ _ ↦ by
        simp [dotProduct, Fin.sum_univ_three]; ring,
      intervalIntegral.integral_finsetSum fun i _ ↦ hi i]
  rw [hsum_v uNew, hsum_v uOld, dgFluxCell_eq_sum_singleComp γ hx (hreg j), Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, hc0, hc1, hc2]; ring

/-- Uniqueness of the Forward Euler WB+TEC update in `IsVectorBrokenPoly k`. -/
theorem eq_of_satisfiesFEWBTECStep (bc : OuterBC) {k : ℕ} {γ G : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0) (g0 ΦR_old ΦR_new Δt : ℝ)
    (uOld : Fin 3 → Fin N → ℝ[X]) {uNew₁ uNew₂ : Fin 3 → Fin N → ℝ[X]}
    (h1 : SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld uNew₁)
    (h2 : SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uOld uNew₂) : uNew₁ = uNew₂ :=
  rkStage_unique bc hx hx0 g0 ΦR_old ΦR_new Δt ![1] ![uOld] uOld
    ((satisfiesFEWBTECStep_iff_rkStage ..).mp h1) ((satisfiesFEWBTECStep_iff_rkStage ..).mp h2)

/-- General outer-BC global total energy balance for the Forward Euler WB+TEC scheme. -/
theorem fe_global_totalEnergy_balance (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (ΦR_old ΦR_new : ℝ) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesFEWBTECStep bc k γ G θ x 0 ΦR_old ΦR_new Δt uOld uNew) :
    let fhat := wbInterfaceFlux bc k γ G θ x uOld
    let F_old := discreteGravFlux G x 0 (uOld 0); let F_new := discreteGravFlux G x 0 (uNew 0)
    globalTotalEnergy G x 0 ΦR_new uNew - globalTotalEnergy G x 0 ΦR_old uOld +
      Δt * (x (Fin.last N)) ^ 2 *
        (fhat (Fin.last N) 2 + fhat (Fin.last N) 0 * ((ΦR_old + ΦR_new) / 2)) -
      (1 / (8 * Real.pi * G)) *
        (F_old (x (Fin.last N)) * ΦR_new - F_new (x (Fin.last N)) * ΦR_old) = 0 := by
  simpa [Fin.sum_univ_one] using rkStage_global_totalEnergy_balance bc hG hx hx0 ΦR_old ΦR_new hΔt
    ![1] ![uOld] hOld ((satisfiesFEWBTECStep_iff_rkStage ..).mp hstep)

/-- Exact global total energy conservation for Forward Euler WB+TEC under zero outer potential
and vanishing outer energy flux. -/
theorem fe_global_totalEnergy_conservation (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesFEWBTECStep bc k γ G θ x 0 0 0 Δt uOld uNew)
    (hfN : wbInterfaceFlux bc k γ G θ x uOld (Fin.last N) 2 = 0) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld :=
  rkStage_global_totalEnergy_eq_of_zero_bc bc hG hx hx0 hΔt ![1] ![uOld] hOld
    ((satisfiesFEWBTECStep_iff_rkStage ..).mp hstep) (by simpa [Fin.sum_univ_one] using hfN)

/-- Domain-integral form of Forward Euler WB+TEC global total energy conservation. -/
theorem fe_integral_totalEnergy_conservation (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesFEWBTECStep bc k γ G θ x 0 0 0 Δt uOld uNew)
    (hfN : wbInterfaceFlux bc k γ G θ x uOld (Fin.last N) 2 = 0) :
    (∫ r in x 0..x (Fin.last N), (evalBrokenPoly x (uNew 2) r + (1 / 2 : ℝ) *
        evalBrokenPoly x (uNew 0) r * discretePotential G x 0 0 (uNew 0) r) * r ^ 2) =
      ∫ r in x 0..x (Fin.last N), (evalBrokenPoly x (uOld 2) r + (1 / 2 : ℝ) *
        evalBrokenPoly x (uOld 0) r * discretePotential G x 0 0 (uOld 0) r) * r ^ 2 := by
  have hbc : ValidRadialPoissonBC x 0 := Or.inl ⟨hx0, rfl⟩
  rw [← globalTotalEnergy_eq_integral G hx hbc 0 (hstep.1 0),
    ← globalTotalEnergy_eq_integral G hx hbc 0 (hOld 0)]
  exact fe_global_totalEnergy_conservation bc hG hx hx0 hΔt hOld hstep hfN

/-- Reflecting-BC specialization of Forward Euler WB+TEC total energy conservation. -/
theorem fe_global_totalEnergy_conservation_reflecting (hN : 0 < N) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesFEWBTECStep .reflecting k γ G θ x 0 0 0 Δt uOld uNew)
    (hphys : IsPhysicalEulerState γ (wbLeftState k γ G θ x uOld (Fin.last N))) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld :=
  fe_global_totalEnergy_conservation .reflecting hG hx hx0 hΔt hOld hstep
    (wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hphys).2

/-- Well-balancedness of Forward Euler WB+TEC (existence and uniqueness at a projected positive
polytropic Lane–Emden equilibrium). -/
theorem fe_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ) (hκ : 0 < κ)
    (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_new Δt : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uh0 uh0 ∧
      ∀ uNew, SatisfiesFEWBTECStep bc k γ G θ x g0 ΦR_old ΦR_new Δt uh0 uNew → uNew = uh0 := by
  intro uh0
  have h1c : (fun _ : Fin 1 ↦ uh0) = ![uh0] := by ext i; fin_cases i; rfl
  refine ⟨(satisfiesFEWBTECStep_iff_rkStage ..).mpr (h1c ▸ rkStage_equilibrium_satisfies hN bc k
      hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_new Δt ![1]),
    fun uNew h ↦ rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_new
      Δt ![1] (h1c.symm ▸ (satisfiesFEWBTECStep_iff_rkStage ..).mp h)⟩

/-- **Non-stationary Forward Euler intended-domain witness**: starting from `tecWitnessState` on
`explosionMesh` with `Δt = 1 / 100`, `explicitFEWBTECStep` produces a strictly different state that
satisfies `SatisfiesFEWBTECStep` and conserves `globalTotalEnergy` exactly. -/
theorem fe_nonstationary_witness :
    let G := 1 / (4 * Real.pi)
    let uNew := explicitFEWBTECStep .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 0 0
      (1 / 100) tecWitnessState
    uNew ≠ tecWitnessState ∧
      SatisfiesFEWBTECStep .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 0 0 (1 / 100)
        tecWitnessState uNew ∧
      globalTotalEnergy G explosionMesh 0 0 uNew =
        globalTotalEnergy G explosionMesh 0 0 tecWitnessState := by
  intro G uNew
  have hx := isIntervalMesh_explosionMesh; have hbc := validRadialPoissonBC_explosionMesh
  have hG_ne : G ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hstep : SatisfiesFEWBTECStep .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 0 0
      (1 / 100) tecWitnessState uNew :=
    satisfiesFEWBTECStep_explicitFEWBTECStep .reflecting (6 / 5) G laneEmdenTheta5 hx hbc 0 0
      (1 / 100) isVectorBrokenPoly_tecWitnessState fun j ↦ Or.inr (by fin_cases j <;> rfl)
  obtain ⟨hf1_pos, hL2p, _, _⟩ := tecWitness_flux_props
  refine ⟨?_, hstep, fe_global_totalEnergy_conservation_reflecting (by decide) hG_ne hx rfl
    (by norm_num) isVectorBrokenPoly_tecWitnessState hstep hL2p⟩
  intro heq
  have htest := hstep.2 0 (singleComp 0 0 1) (isVectorBrokenPoly_singleComp 0 0
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))))
  rw [heq, dgFluxCell_singleComp_eq, show singleComp 0 0 (1 : ℝ[X]) 1 0 = 0 by
      simp [singleComp_apply],
    wbMomentumSourceCell_zero, show singleComp 0 0 (1 : ℝ[X]) 2 0 = 0 by simp [singleComp_apply],
    tecEnergySourceCell_zero, show explosionMesh (0 : Fin 2).castSucc = 0 from rfl,
    show explosionMesh (0 : Fin 2).succ = 1 from rfl] at htest
  simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
    mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, zero_pow two_ne_zero, one_pow]
    at htest
  have h1 : wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh tecWitnessState
      (Fin.succ 0) 0 = wbInterfaceFlux .reflecting 0 (6 / 5) (1 / (4 * Real.pi)) laneEmdenTheta5
      explosionMesh tecWitnessState 1 0 := rfl
  rw [h1] at htest; linarith

end RKStageAndForwardEuler

/-! ### §3.5.3 High-order SSP-RK2, SSP-RK3, and combined limited RK3 WB+TEC schemes -/

section HighOrderRKAndLimiter

variable {N : ℕ}

/-- Counterexample witness showing that the perturbed RK2 update
`w + (1 / 2) * ((w + Δt * L w) + Δt * L (w + Δt * L w))` (missing the `1 / 2` factor on `w`)
disagrees with the genuine SSP-RK2 stage combination `w + Δt * ((L w + L (w + Δt * L w)) / 2)`. -/
theorem rk2_paper_eq_mismatch :
    ∃ (w Δt : ℝ) (L : ℝ → ℝ),
      w + (1 / 2 : ℝ) * ((w + Δt * L w) + Δt * L (w + Δt * L w)) ≠
        w + Δt * ((L w + L (w + Δt * L w)) / 2) :=
  ⟨1, 1, fun _ ↦ 0, by norm_num⟩

/-- Corrected 2nd-order SSP-RK2 algebraic stage identity. -/
theorem ssp_rk2_stage_identity (w Δt : ℝ) (L : ℝ → ℝ) :
    let w1 := w + Δt * L w
    (1 / 2 : ℝ) * w + (1 / 2 : ℝ) * (w1 + Δt * L w1) = w + Δt * ((L w + L w1) / 2) := by
  dsimp only; ring

/-- Third-order SSP-RK3 algebraic stage identities. -/
theorem ssp_rk3_stage_identities (w Δt : ℝ) (L : ℝ → ℝ) :
    let w1 := w + Δt * L w
    let w2 := (3 / 4 : ℝ) * w + (1 / 4 : ℝ) * (w1 + Δt * L w1)
    w2 = w + (Δt / 2) * ((L w + L w1) / 2) ∧
      (1 / 3 : ℝ) * w + (2 / 3 : ℝ) * (w2 + Δt * L w2) =
        w + Δt * ((L w + L w1 + 4 * L w2) / 6) := ⟨by ring, by ring⟩

/-- Fully discrete 2nd-order SSP-RK2 WB+TEC step (`uOld → u1 → uNew`). -/
def SatisfiesRK2WBTECStep (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR_old ΦR_1 ΦR_new Δt : ℝ) (uOld u1 uNew : Fin 3 → Fin N → ℝ[X]) : Prop :=
  SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1 ∧
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 2, 1 / 2] ![uOld, u1] uOld uNew

@[simp, grind =] lemma satisfiesRK2WBTECStep_iff (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_1 ΦR_new Δt : ℝ) (uOld u1 uNew : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesRK2WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_new Δt uOld u1 uNew ↔
      SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1 ∧
        SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 2, 1 / 2] ![uOld, u1] uOld
          uNew := Iff.rfl

/-- General outer-BC global total energy balance for SSP-RK2 WB+TEC. -/
theorem rk2_global_totalEnergy_balance (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (ΦR_old ΦR_1 ΦR_new : ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) {uOld u1 uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK2WBTECStep bc k γ G θ x 0 ΦR_old ΦR_1 ΦR_new Δt uOld u1 uNew) :
    let f0 := wbInterfaceFlux bc k γ G θ x uOld (Fin.last N)
    let f1 := wbInterfaceFlux bc k γ G θ x u1 (Fin.last N)
    let F_old := discreteGravFlux G x 0 (uOld 0); let F_new := discreteGravFlux G x 0 (uNew 0)
    globalTotalEnergy G x 0 ΦR_new uNew - globalTotalEnergy G x 0 ΦR_old uOld +
      Δt * (x (Fin.last N)) ^ 2 *
        ((f0 2 + f1 2) / 2 + ((f0 0 + f1 0) / 2) * ((ΦR_old + ΦR_new) / 2)) -
      (1 / (8 * Real.pi * G)) *
        (F_old (x (Fin.last N)) * ΦR_new - F_new (x (Fin.last N)) * ΦR_old) = 0 := by
  have h := rkStage_global_totalEnergy_balance bc hG hx hx0 ΦR_old ΦR_new hΔt ![1 / 2, 1 / 2]
    ![uOld, u1] hOld hstep.2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h; linarith

/-- Exact global total energy conservation for SSP-RK2 WB+TEC under zero outer potential and
vanishing averaged outer energy flux. -/
theorem rk2_global_totalEnergy_conservation (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld u1 uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK2WBTECStep bc k γ G θ x 0 0 0 0 Δt uOld u1 uNew)
    (hfN : (wbInterfaceFlux bc k γ G θ x uOld (Fin.last N) 2 +
      wbInterfaceFlux bc k γ G θ x u1 (Fin.last N) 2) / 2 = 0) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld := by
  have h := rk2_global_totalEnergy_balance bc hG hx hx0 0 0 0 hΔt hOld hstep
  simp only [hfN, add_zero, zero_div, mul_zero, sub_zero] at h; linarith

/-- Reflecting-BC specialization of SSP-RK2 WB+TEC total energy conservation. -/
theorem rk2_global_totalEnergy_conservation_reflecting (hN : 0 < N) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld u1 uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK2WBTECStep .reflecting k γ G θ x 0 0 0 0 Δt uOld u1 uNew)
    (hp0 : IsPhysicalEulerState γ (wbLeftState k γ G θ x uOld (Fin.last N)))
    (hp1 : IsPhysicalEulerState γ (wbLeftState k γ G θ x u1 (Fin.last N))) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld :=
  rk2_global_totalEnergy_conservation .reflecting hG hx hx0 hΔt hOld hstep (by
    rw [(wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hp0).2,
      (wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hp1).2]; norm_num)

/-- Exact equilibrium invariance (existence and uniqueness `u1 = uh0 ∧ uNew = uh0`) for SSP-RK2
WB+TEC. -/
theorem rk2_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ) (hκ : 0 < κ)
    (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_1 ΦR_new Δt : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesRK2WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_new Δt uh0 uh0 uh0 ∧
      ∀ u1 uNew, SatisfiesRK2WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_new Δt uh0 u1 uNew →
        u1 = uh0 ∧ uNew = uh0 := by
  intro uh0
  have h1c : (fun _ : Fin 1 ↦ uh0) = ![uh0] := by ext i; fin_cases i; rfl
  have h2c : (fun _ : Fin 2 ↦ uh0) = ![uh0, uh0] := by ext i; fin_cases i <;> rfl
  refine ⟨⟨h1c ▸ rkStage_equilibrium_satisfies hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old
      ΦR_1 Δt ![1], h2c ▸ rkStage_equilibrium_satisfies hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
      ΦR_old ΦR_new Δt ![1 / 2, 1 / 2]⟩, fun u1 uNew h ↦ ?_⟩
  have hu1 : u1 = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_1 Δt ![1] (h1c.symm ▸ h.1)
  subst hu1
  exact ⟨rfl, rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_new
    Δt ![1 / 2, 1 / 2] (h2c.symm ▸ h.2)⟩

/-- Fully discrete 3rd-order SSP-RK3 WB+TEC step (`uOld → u1 → u2 → uNew`). -/
def SatisfiesRK3WBTECStep (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ) (uOld u1 u2 uNew : Fin 3 → Fin N → ℝ[X]) : Prop :=
  SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1 ∧
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] ![uOld, u1] uOld u2 ∧
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6] ![uOld, u1, u2]
      uOld uNew

@[simp, grind =] lemma satisfiesRK3WBTECStep_iff (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ)
    (uOld u1 u2 uNew : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesRK3WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uOld u1 u2 uNew ↔
      SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1 ∧
        SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] ![uOld, u1] uOld
          u2 ∧
        SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6]
          ![uOld, u1, u2] uOld uNew := Iff.rfl

/-- General outer-BC global total energy balance for SSP-RK3 WB+TEC. -/
theorem rk3_global_totalEnergy_balance (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (ΦR_old ΦR_1 ΦR_2 ΦR_new : ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) {uOld u1 u2 uNew : Fin 3 → Fin N → ℝ[X]}
    (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK3WBTECStep bc k γ G θ x 0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uOld u1 u2 uNew) :
    let f0 := wbInterfaceFlux bc k γ G θ x uOld (Fin.last N)
    let f1 := wbInterfaceFlux bc k γ G θ x u1 (Fin.last N)
    let f2 := wbInterfaceFlux bc k γ G θ x u2 (Fin.last N)
    let F_old := discreteGravFlux G x 0 (uOld 0); let F_new := discreteGravFlux G x 0 (uNew 0)
    globalTotalEnergy G x 0 ΦR_new uNew - globalTotalEnergy G x 0 ΦR_old uOld +
      Δt * (x (Fin.last N)) ^ 2 * ((f0 2 + f1 2 + 4 * f2 2) / 6 +
        ((f0 0 + f1 0 + 4 * f2 0) / 6) * ((ΦR_old + ΦR_new) / 2)) -
      (1 / (8 * Real.pi * G)) *
        (F_old (x (Fin.last N)) * ΦR_new - F_new (x (Fin.last N)) * ΦR_old) = 0 := by
  have h := rkStage_global_totalEnergy_balance bc hG hx hx0 ΦR_old ΦR_new hΔt
    ![1 / 6, 1 / 6, 4 / 6] ![uOld, u1, u2] hOld hstep.2.2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h; linarith

/-- Exact global total energy conservation for SSP-RK3 WB+TEC under zero outer potential and
vanishing weighted outer energy flux. -/
theorem rk3_global_totalEnergy_conservation (bc : OuterBC) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld u1 u2 uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK3WBTECStep bc k γ G θ x 0 0 0 0 0 Δt uOld u1 u2 uNew)
    (hfN : (wbInterfaceFlux bc k γ G θ x uOld (Fin.last N) 2 +
      wbInterfaceFlux bc k γ G θ x u1 (Fin.last N) 2 +
      4 * wbInterfaceFlux bc k γ G θ x u2 (Fin.last N) 2) / 6 = 0) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld := by
  have h := rk3_global_totalEnergy_balance bc hG hx hx0 0 0 0 0 hΔt hOld hstep
  simp only [hfN, add_zero, zero_div, mul_zero, sub_zero] at h; linarith

/-- Reflecting-BC specialization of SSP-RK3 WB+TEC total energy conservation. -/
theorem rk3_global_totalEnergy_conservation_reflecting (hN : 0 < N) {k : ℕ} {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {Δt : ℝ}
    (hΔt : Δt ≠ 0) {uOld u1 u2 uNew : Fin 3 → Fin N → ℝ[X]} (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesRK3WBTECStep .reflecting k γ G θ x 0 0 0 0 0 Δt uOld u1 u2 uNew)
    (hp0 : IsPhysicalEulerState γ (wbLeftState k γ G θ x uOld (Fin.last N)))
    (hp1 : IsPhysicalEulerState γ (wbLeftState k γ G θ x u1 (Fin.last N)))
    (hp2 : IsPhysicalEulerState γ (wbLeftState k γ G θ x u2 (Fin.last N))) :
    globalTotalEnergy G x 0 0 uNew = globalTotalEnergy G x 0 0 uOld :=
  rk3_global_totalEnergy_conservation .reflecting hG hx hx0 hΔt hOld hstep (by
    rw [(wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hp0).2,
      (wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hp1).2,
      (wbInterfaceFlux_reflecting_zero_mass_energy_right hN k hp2).2]; norm_num)

/-- Exact equilibrium invariance (existence and uniqueness `u1 = uh0 ∧ u2 = uh0 ∧ uNew = uh0`) for
SSP-RK3 WB+TEC. -/
theorem rk3_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ) (hκ : 0 < κ)
    (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesRK3WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uh0 uh0 uh0 uh0 ∧
      ∀ u1 u2 uNew,
        SatisfiesRK3WBTECStep bc k γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uh0 u1 u2 uNew →
          u1 = uh0 ∧ u2 = uh0 ∧ uNew = uh0 := by
  intro uh0
  have h1c : (fun _ : Fin 1 ↦ uh0) = ![uh0] := by ext i; fin_cases i; rfl
  have h2c : (fun _ : Fin 2 ↦ uh0) = ![uh0, uh0] := by ext i; fin_cases i <;> rfl
  have h3c : (fun _ : Fin 3 ↦ uh0) = ![uh0, uh0, uh0] := by ext i; fin_cases i <;> rfl
  refine ⟨⟨h1c ▸ rkStage_equilibrium_satisfies hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old
      ΦR_1 Δt ![1], h2c ▸ rkStage_equilibrium_satisfies hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
      ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2], h3c ▸ rkStage_equilibrium_satisfies hN bc k hx hx0 hγ
      hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6]⟩, fun u1 u2 uNew h ↦ ?_⟩
  have hu1 : u1 = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_1 Δt ![1] (h1c.symm ▸ h.1)
  subst hu1
  have hu2 : u2 = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] (h2c.symm ▸ h.2.1)
  subst hu2
  exact ⟨rfl, rfl, rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old
    ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6] (h3c.symm ▸ h.2.2)⟩

/-- Combined SSP-RK3 WB+TEC step applying `wbTvbTecLimit` after each RK3 stage. -/
def SatisfiesLimitedRK3Step (bc : OuterBC) (k : ℕ) (M β γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ)
    (uOld u1Raw u1Lim u2Raw u2Lim uNewRaw uNewLim : Fin 3 → Fin N → ℝ[X]) : Prop :=
  let reflOuter := bc == .reflecting
  SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1Raw ∧
    u1Lim = wbTvbTecLimit M β G reflOuter x g0 ΦR_1 u1Raw (equilibriumProj k γ G θ x u1Raw) ∧
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] ![uOld, u1Lim]
      uOld u2Raw ∧
    u2Lim = wbTvbTecLimit M β G reflOuter x g0 ΦR_2 u2Raw (equilibriumProj k γ G θ x u2Raw) ∧
    SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6]
      ![uOld, u1Lim, u2Lim] uOld uNewRaw ∧
    uNewLim = wbTvbTecLimit M β G reflOuter x g0 ΦR_new uNewRaw (equilibriumProj k γ G θ x uNewRaw)

@[simp, grind =] lemma satisfiesLimitedRK3Step_iff (bc : OuterBC) (k : ℕ) (M β γ G : ℝ)
    (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ)
    (uOld u1Raw u1Lim u2Raw u2Lim uNewRaw uNewLim : Fin 3 → Fin N → ℝ[X]) :
    SatisfiesLimitedRK3Step bc k M β γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uOld u1Raw u1Lim u2Raw
        u2Lim uNewRaw uNewLim ↔
      let reflOuter := bc == .reflecting
      SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_1 Δt ![1] ![uOld] uOld u1Raw ∧
        u1Lim = wbTvbTecLimit M β G reflOuter x g0 ΦR_1 u1Raw (equilibriumProj k γ G θ x u1Raw) ∧
        SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] ![uOld, u1Lim]
          uOld u2Raw ∧
        u2Lim = wbTvbTecLimit M β G reflOuter x g0 ΦR_2 u2Raw (equilibriumProj k γ G θ x u2Raw) ∧
        SatisfiesRKWBTECStage bc k γ G θ x g0 ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6]
          ![uOld, u1Lim, u2Lim] uOld uNewRaw ∧
        uNewLim =
          wbTvbTecLimit M β G reflOuter x g0 ΦR_new uNewRaw (equilibriumProj k γ G θ x uNewRaw) :=
  Iff.rfl

/-- Single-step exact global total energy conservation of the combined limited SSP-RK3 WB+TEC
method (`1 ≤ k`, zero outer potential, vanishing weighted outer energy flux). -/
theorem limitedRK3_global_totalEnergy_conservation (bc : OuterBC) {k : ℕ} (hk : 1 ≤ k) (M β : ℝ)
    {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (hx0 : x 0 = 0) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {uOld u1Raw u1Lim u2Raw u2Lim uNewRaw uNewLim : Fin 3 → Fin N → ℝ[X]}
    (hOld : IsVectorBrokenPoly k uOld)
    (hstep : SatisfiesLimitedRK3Step bc k M β γ G θ x 0 0 0 0 0 Δt uOld u1Raw u1Lim u2Raw u2Lim
      uNewRaw uNewLim)
    (hfN : (wbInterfaceFlux bc k γ G θ x uOld (Fin.last N) 2 +
      wbInterfaceFlux bc k γ G θ x u1Lim (Fin.last N) 2 +
      4 * wbInterfaceFlux bc k γ G θ x u2Lim (Fin.last N) 2) / 6 = 0) :
    IsVectorBrokenPoly k uNewLim ∧
      globalTotalEnergy G x 0 0 uNewLim = globalTotalEnergy G x 0 0 uOld := by
  rcases hstep with ⟨_, _, _, _, h3, hlim3⟩
  have hraw : globalTotalEnergy G x 0 0 uNewRaw = globalTotalEnergy G x 0 0 uOld := by
    refine rkStage_global_totalEnergy_eq_of_zero_bc bc hG hx hx0 hΔt ![1 / 6, 1 / 6, 4 / 6]
      ![uOld, u1Lim, u2Lim] hOld h3 ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linarith
  rw [hlim3]
  exact ⟨isVectorBrokenPoly_wbTvbTecLimit hk M β G _ x 0 0 h3.1 _,
    (globalTotalEnergy_wbTvbTecLimit hk M β G _ hx (Or.inl ⟨hx0, rfl⟩) 0 h3.1 _).trans hraw⟩

/-- Multi-step exact global total energy conservation over `n` limited SSP-RK3 WB+TEC steps. -/
theorem limitedRK3_multistep_global_totalEnergy_conservation (bc : OuterBC) {k : ℕ} (hk : 1 ≤ k)
    (M β : ℝ) {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (hx0 : x 0 = 0) {Δt : ℝ} (hΔt : Δt ≠ 0) (u : ℕ → Fin 3 → Fin N → ℝ[X])
    (h0 : IsVectorBrokenPoly k (u 0))
    (hsteps : ∀ n : ℕ, ∃ u1Raw u1Lim u2Raw u2Lim uNewRaw,
      SatisfiesLimitedRK3Step bc k M β γ G θ x 0 0 0 0 0 Δt (u n) u1Raw u1Lim u2Raw u2Lim uNewRaw
        (u (n + 1)) ∧
      (wbInterfaceFlux bc k γ G θ x (u n) (Fin.last N) 2 +
        wbInterfaceFlux bc k γ G θ x u1Lim (Fin.last N) 2 +
        4 * wbInterfaceFlux bc k γ G θ x u2Lim (Fin.last N) 2) / 6 = 0) :
    ∀ n : ℕ, IsVectorBrokenPoly k (u n) ∧
      globalTotalEnergy G x 0 0 (u n) = globalTotalEnergy G x 0 0 (u 0) := by
  intro n; induction n with
  | zero => exact ⟨h0, rfl⟩
  | succ m ih =>
    obtain ⟨_, _, _, _, _, hst, hfN⟩ := hsteps m
    obtain ⟨hdeg, hen⟩ :=
      limitedRK3_global_totalEnergy_conservation bc hk M β hG hx hx0 hΔt ih.1 hst hfN
    exact ⟨hdeg, hen.trans ih.2⟩

/-- Single-step exact equilibrium invariance (existence and uniqueness) of limited SSP-RK3
WB+TEC. -/
theorem limitedRK3_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) (M β : ℝ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ)
    (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesLimitedRK3Step bc k M β γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uh0 uh0 uh0 uh0 uh0 uh0
        uh0 ∧
      ∀ u1R u1L u2R u2L uNR uNL,
        SatisfiesLimitedRK3Step bc k M β γ G θ x g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt uh0 u1R u1L u2R u2L
          uNR uNL → uNL = uh0 := by
  intro uh0
  have heq : equilibriumProj k γ G θ x uh0 = uh0 :=
    equilibriumProj_of_proj_eq hN k hx hx0 hγ hκ hG hlam hθ0 fun r hr ↦ (hθ_pos r (hx0 ▸ hr)).le
  obtain ⟨hrk, _⟩ :=
    rk3_well_balanced hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR_old ΦR_1 ΦR_2 ΦR_new Δt
  have hlim : ∀ ΦR, wbTvbTecLimit M β G (bc == .reflecting) x g0 ΦR uh0
      (equilibriumProj k γ G θ x uh0) = uh0 := fun _ ↦ by rw [heq, wbTvbTecLimit_self]
  refine ⟨⟨hrk.1, (hlim ΦR_1).symm, hrk.2.1, (hlim ΦR_2).symm, hrk.2.2, (hlim ΦR_new).symm⟩,
    fun u1R u1L u2R u2L uNR uNL ⟨s1, l1, s2, l2, s3, l3⟩ ↦ ?_⟩
  have h1c : (fun _ : Fin 1 ↦ uh0) = ![uh0] := by ext i; fin_cases i; rfl
  have h2c : (fun _ : Fin 2 ↦ uh0) = ![uh0, uh0] := by ext i; fin_cases i <;> rfl
  have h3c : (fun _ : Fin 3 ↦ uh0) = ![uh0, uh0, uh0] := by ext i; fin_cases i <;> rfl
  have hu1R : u1R = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_1 Δt ![1] (h1c.symm ▸ s1)
  have hu1L : u1L = uh0 := by rw [l1, hu1R, hlim]
  subst hu1L
  have hu2R : u2R = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_2 (Δt / 2) ![1 / 2, 1 / 2] (h2c.symm ▸ s2)
  have hu2L : u2L = uh0 := by rw [l2, hu2R, hlim]
  subst hu2L
  have huNR : uNR = uh0 := rkStage_eq_of_equilibrium hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
    ΦR_old ΦR_new Δt ![1 / 6, 1 / 6, 4 / 6] (h3c.symm ▸ s3)
  rw [l3, huNR, hlim]

/-- Multi-step exact equilibrium invariance over `n` limited SSP-RK3 WB+TEC steps. -/
theorem limitedRK3_multistep_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) (M β : ℝ)
    {γ κ G lam : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR Δt : ℝ) (u : ℕ → Fin 3 → Fin N → ℝ[X])
    (hinit : u 0 = vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ))
    (hsteps : ∀ n : ℕ, ∃ u1R u1L u2R u2L uNR,
      SatisfiesLimitedRK3Step bc k M β γ G θ x g0 ΦR ΦR ΦR ΦR Δt (u n) u1R u1L u2R u2L uNR
        (u (n + 1))) :
    ∀ n : ℕ, u n = vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ) := by
  intro n; induction n with
  | zero => exact hinit
  | succ m ih =>
    obtain ⟨u1R, u1L, u2R, u2L, uNR, hst⟩ := hsteps m; rw [ih] at hst
    exact (limitedRK3_well_balanced hN bc k M β hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR ΦR ΦR ΦR
      Δt).2 u1R u1L u2R u2L uNR (u (m + 1)) hst

end HighOrderRKAndLimiter

/-! ### §4.4 Yahil–Lattimer energy balance and §4.5 spherical energy decomposition -/

section YahilAndSphericalEnergy

variable {N : ℕ}

/-- Dimensionless Yahil–Lattimer self-similar collapse variable
$X = \kappa^{-1/2} G^{(\gamma - 1)/2} r (-t)^{\gamma - 2}$. -/
noncomputable def yahilSimilarityVar (G κ γ r t : ℝ) : ℝ :=
  κ ^ (-(1 / 2 : ℝ)) * G ^ ((γ - 1) / 2) * r * (-t) ^ (γ - 2)

lemma yahilSimilarityVar_def (G κ γ r t : ℝ) :
    yahilSimilarityVar G κ γ r t =
      κ ^ (-(1 / 2 : ℝ)) * G ^ ((γ - 1) / 2) * r * (-t) ^ (γ - 2) := rfl

/-- Positivity of `yahilSimilarityVar` for `G > 0`, `κ > 0`, `r > 0`, and pre-collapse `t < 0`. -/
theorem yahilSimilarityVar_pos {G κ γ r t : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hr : 0 < r)
    (ht : t < 0) : 0 < yahilSimilarityVar G κ γ r t :=
  mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hκ _) (Real.rpow_pos_of_pos hG _)) hr)
    (Real.rpow_pos_of_pos (neg_pos.mpr ht) _)

/-- Single-step SSP-RK3 outer boundary energy flux correction
$\Delta t\,R^2 (\hat{f}_0^{[3]} + \hat{f}_1^{[3]} + 4 \hat{f}_2^{[3]}) / 6$. -/
noncomputable def rk3OuterEnergyCorrection (Δt R : ℝ) (f0 f1 f2 : Fin 3 → ℝ) : ℝ :=
  Δt * R ^ 2 * ((f0 2 + f1 2 + 4 * f2 2) / 6)

lemma rk3OuterEnergyCorrection_def (Δt R : ℝ) (f0 f1 f2 : Fin 3 → ℝ) :
    rk3OuterEnergyCorrection Δt R f0 f1 f2 = Δt * R ^ 2 * ((f0 2 + f1 2 + 4 * f2 2) / 6) := rfl

/-- Single-step SSP-RK3 total energy defect including outer boundary energy flux correction. -/
noncomputable def rk3StepEnergyDefect (G : ℝ) (x : Fin (N + 1) → ℝ) (Δt : ℝ)
    (uOld uNew : Fin 3 → Fin N → ℝ[X]) (f0 f1 f2 : Fin 3 → ℝ) : ℝ :=
  globalTotalEnergy G x 0 0 uNew - globalTotalEnergy G x 0 0 uOld +
    rk3OuterEnergyCorrection Δt (x (Fin.last N)) f0 f1 f2

lemma rk3StepEnergyDefect_def (G : ℝ) (x : Fin (N + 1) → ℝ) (Δt : ℝ)
    (uOld uNew : Fin 3 → Fin N → ℝ[X]) (f0 f1 f2 : Fin 3 → ℝ) :
    rk3StepEnergyDefect G x Δt uOld uNew f0 f1 f2 =
      globalTotalEnergy G x 0 0 uNew - globalTotalEnergy G x 0 0 uOld +
        rk3OuterEnergyCorrection Δt (x (Fin.last N)) f0 f1 f2 := rfl

/-- Cumulative `M`-step SSP-RK3 total energy defect $\sum_{m=0}^{M-1} \Delta E(t^{m+1})$. -/
noncomputable def rk3TotalEnergyDefect {M : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (Δt : Fin M → ℝ)
    (u : Fin (M + 1) → Fin 3 → Fin N → ℝ[X]) (f0 f1 f2 : Fin M → Fin 3 → ℝ) : ℝ :=
  ∑ m : Fin M, rk3StepEnergyDefect G x (Δt m) (u m.castSucc) (u m.succ) (f0 m) (f1 m) (f2 m)

lemma rk3TotalEnergyDefect_def {M : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (Δt : Fin M → ℝ)
    (u : Fin (M + 1) → Fin 3 → Fin N → ℝ[X]) (f0 f1 f2 : Fin M → Fin 3 → ℝ) :
    rk3TotalEnergyDefect G x Δt u f0 f1 f2 = ∑ m : Fin M,
      rk3StepEnergyDefect G x (Δt m) (u m.castSucc) (u m.succ) (f0 m) (f1 m) (f2 m) := rfl

/-- Telescoping form of the cumulative `M`-step SSP-RK3 total energy defect. -/
theorem rk3TotalEnergyDefect_eq_sub_add_sum {M : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (Δt : Fin M → ℝ)
    (u : Fin (M + 1) → Fin 3 → Fin N → ℝ[X]) (f0 f1 f2 : Fin M → Fin 3 → ℝ) :
    rk3TotalEnergyDefect G x Δt u f0 f1 f2 =
      globalTotalEnergy G x 0 0 (u (Fin.last M)) - globalTotalEnergy G x 0 0 (u 0) +
        ∑ m : Fin M, rk3OuterEnergyCorrection (Δt m) (x (Fin.last N)) (f0 m) (f1 m) (f2 m) := by
  rw [rk3TotalEnergyDefect_def]; simp_rw [rk3StepEnergyDefect_def]
  rw [Finset.sum_add_distrib, fin_sum_sub_faces (fun m ↦ globalTotalEnergy G x 0 0 (u m))]

/-- Exact vanishing of the cumulative `M`-step SSP-RK3 total energy defect for any SSP-RK3 WB+TEC
trajectory with `x 0 = 0`, `g0 = 0`, and `ΦR = 0`. -/
theorem rk3TotalEnergyDefect_eq_zero {M k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0) {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (Δt : Fin M → ℝ)
    (hΔt : ∀ m, Δt m ≠ 0) (u : Fin (M + 1) → Fin 3 → Fin N → ℝ[X])
    (u1 u2 : Fin M → Fin 3 → Fin N → ℝ[X]) (hu : ∀ m : Fin M, IsVectorBrokenPoly k (u m.castSucc))
    (hsteps : ∀ m : Fin M, SatisfiesRK3WBTECStep bc k γ G θ x 0 0 0 0 0 (Δt m)
      (u m.castSucc) (u1 m) (u2 m) (u m.succ)) :
    rk3TotalEnergyDefect G x Δt u
      (fun m ↦ wbInterfaceFlux bc k γ G θ x (u m.castSucc) (Fin.last N))
      (fun m ↦ wbInterfaceFlux bc k γ G θ x (u1 m) (Fin.last N))
      (fun m ↦ wbInterfaceFlux bc k γ G θ x (u2 m) (Fin.last N)) = 0 := by
  rw [rk3TotalEnergyDefect_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hbal := rk3_global_totalEnergy_balance bc hG hx hx0 0 0 0 0 (hΔt m) (hu m) (hsteps m)
  rw [rk3StepEnergyDefect_def, rk3OuterEnergyCorrection_def]
  simp only [add_zero, zero_div, mul_zero, sub_zero] at hbal; exact hbal

/-- Exact `4π`-scaled SSP-RK3 energy balance matching the `4π r^2` spherical volume
normalization. -/
theorem rk3TotalEnergyDefect_four_pi_eq_zero {M k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (Δt : Fin M → ℝ)
    (hΔt : ∀ m, Δt m ≠ 0) (u : Fin (M + 1) → Fin 3 → Fin N → ℝ[X])
    (u1 u2 : Fin M → Fin 3 → Fin N → ℝ[X]) (hu : ∀ m : Fin M, IsVectorBrokenPoly k (u m.castSucc))
    (hsteps : ∀ m : Fin M, SatisfiesRK3WBTECStep bc k γ G θ x 0 0 0 0 0 (Δt m)
      (u m.castSucc) (u1 m) (u2 m) (u m.succ)) :
    4 * Real.pi * globalTotalEnergy G x 0 0 (u (Fin.last M)) -
      4 * Real.pi * globalTotalEnergy G x 0 0 (u 0) +
      ∑ m : Fin M, 4 * Real.pi * rk3OuterEnergyCorrection (Δt m) (x (Fin.last N))
        (wbInterfaceFlux bc k γ G θ x (u m.castSucc) (Fin.last N))
        (wbInterfaceFlux bc k γ G θ x (u1 m) (Fin.last N))
        (wbInterfaceFlux bc k γ G θ x (u2 m) (Fin.last N)) = 0 := by
  have hz := rk3TotalEnergyDefect_eq_zero bc hG hx hx0 Δt hΔt u u1 u2 hu hsteps
  rw [rk3TotalEnergyDefect_eq_sub_add_sum] at hz
  rw [← Finset.mul_sum]; linear_combination 4 * Real.pi * hz

/-- Spherical internal energy $E_{\mathrm{int}} = \sum_j \int_{K_j} (E - m^2 / (2\rho))\,4\pi r^2
\,\mathrm{d}r$. -/
noncomputable def sphericalInternalEnergy (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
    stateInternalEnergy (evalVectorCell uh j r) * (4 * Real.pi * r ^ 2)

lemma sphericalInternalEnergy_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    sphericalInternalEnergy x uh = ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
      stateInternalEnergy (evalVectorCell uh j r) * (4 * Real.pi * r ^ 2) := rfl

/-- Spherical kinetic energy $E_{\mathrm{kin}} = \sum_j \int_{K_j} \frac{1}{2} (m^2 / \rho)\,
4\pi r^2\,\mathrm{d}r$. -/
noncomputable def sphericalKineticEnergy (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
    ((uh 1 j).eval r ^ 2 / (2 * (uh 0 j).eval r)) * (4 * Real.pi * r ^ 2)

lemma sphericalKineticEnergy_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    sphericalKineticEnergy x uh = ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
      ((uh 1 j).eval r ^ 2 / (2 * (uh 0 j).eval r)) * (4 * Real.pi * r ^ 2) := rfl

/-- Spherical gravitational energy $E_{\mathrm{grav}} = \sum_j \int_{K_j} \frac{1}{2} \rho \Phi\,
4\pi r^2\,\mathrm{d}r$. -/
noncomputable def sphericalGravEnergy (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
    ((1 / 2 : ℝ) * (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r) * (4 * Real.pi * r ^ 2)

lemma sphericalGravEnergy_def (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    sphericalGravEnergy G x g0 ΦR uh = ∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
      ((1 / 2 : ℝ) * (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r) *
        (4 * Real.pi * r ^ 2) := rfl

/-- Exact spherical energy decomposition
$E_{\mathrm{int}} + E_{\mathrm{kin}} + E_{\mathrm{grav}} = 4\pi E_{\mathrm{tot}}$. -/
theorem sphericalEnergy_decomposition {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k (uh 0))
    (hreg : ∀ j : Fin N, (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0) :
    sphericalInternalEnergy x uh + sphericalKineticEnergy x uh + sphericalGravEnergy G x g0 ΦR uh =
      4 * Real.pi * globalTotalEnergy G x g0 ΦR uh := by
  rw [sphericalInternalEnergy_def, sphericalKineticEnergy_def, sphericalGravEnergy_def,
    globalTotalEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hab := hx.le_succ j
  have hsub : meshCell x j ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hkin_c : ContinuousOn (fun r ↦ (uh 1 j).eval r ^ 2 / (2 * (uh 0 j).eval r))
      (meshCell x j) := by
    rcases hreg j with hρnz | hm0
    · exact ((poly_eval_cont' (uh 1 j)).pow 2).continuousOn.div
        (continuousOn_const.mul (poly_eval_cont' (uh 0 j)).continuousOn)
        fun r hr ↦ mul_ne_zero two_ne_zero (hρnz r hr)
    · have hf : (fun r ↦ (uh 1 j).eval r ^ 2 / (2 * (uh 0 j).eval r)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [hm0]
      rw [hf]; exact continuousOn_const
  have hw_c : ContinuousOn (fun r : ℝ ↦ 4 * Real.pi * r ^ 2) (meshCell x j) :=
    continuousOn_const.mul (continuous_pow 2).continuousOn
  have hi_int : IntervalIntegrable (fun r ↦ stateInternalEnergy (evalVectorCell uh j r) *
      (4 * Real.pi * r ^ 2)) volume (x j.castSucc) (x j.succ) :=
    (((poly_eval_cont' (uh 2 j)).continuousOn.sub hkin_c).mul hw_c).intervalIntegrable_of_Icc hab
  have hi_kin : IntervalIntegrable (fun r ↦ ((uh 1 j).eval r ^ 2 / (2 * (uh 0 j).eval r)) *
      (4 * Real.pi * r ^ 2)) volume (x j.castSucc) (x j.succ) :=
    (hkin_c.mul hw_c).intervalIntegrable_of_Icc hab
  have hi_grav : IntervalIntegrable (fun r ↦ ((1 / 2 : ℝ) * (uh 0 j).eval r *
      discretePotential G x g0 ΦR (uh 0) r) * (4 * Real.pi * r ^ 2))
      volume (x j.castSucc) (x j.succ) :=
    ((((continuousOn_const.mul (poly_eval_cont' (uh 0 j)).continuousOn).mul
      ((continuousOn_discretePotential G hx hbc ΦR hρ).mono hsub)).mul
      hw_c)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add hi_int hi_kin,
    ← intervalIntegral.integral_add (hi_int.add hi_kin) hi_grav, cellTotalEnergy_def,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [stateInternalEnergy_def, evalVectorCell_apply]; ring

end YahilAndSphericalEnergy

end Papers.arxiv_2205_04448
