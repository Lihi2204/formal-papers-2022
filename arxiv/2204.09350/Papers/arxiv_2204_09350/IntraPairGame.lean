module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.GameTheory.Topkis
public import Papers.arxiv_2204_09350.IntraPairConcavity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Section III-A: Intra-Pair Extremal Nash Equilibria and Algorithm 1 Convergence

Formalization of the Theorem 2 / Appendix B eq. (42) mixed-partial counterexample, Property 1
extremal Nash equilibria, Algorithm 1 alternating Gauss–Seidel best-response convergence,
coupled-space vs. sublattice Algorithm 1 errata, and a fully $\mathbf{P1}$-feasible 16-antenna
witness (`arXiv:2204.09350v1`, Section III-A).

## Main declarations

* `Papers.arxiv_2204_09350.appendixBEq42Printed`,
  `Papers.arxiv_2204_09350.exists_not_isSupermodularGameOn_intraPair_and_eq42_ne`: counterexample
  on `tableNomaNetwork` at $\tau = 1/2$ and strategy box $[24/10, 5/2] \times [5/2, 3]$ (whose
  points all extend to $\mathbf{P1}$-feasible allocations) showing `appendixBEq42Printed` disagrees
  with the true mixed partial at $(5/2, 5/2)$ and $\mathcal{G}_n$ fails supermodularity despite
  $|h_{n,1}| < |h_{n,0}|$.
* `Papers.arxiv_2204_09350.continuousOn_intraPairUtility`,
  `Papers.arxiv_2204_09350.exists_least_greatest_nash_intraPair`: joint continuity and Property
  1(1) existence of least and greatest pure Nash equilibria $p_* \le p \le p^*$.
* `Papers.arxiv_2204_09350.intraPairBestResponse`,
  `Papers.arxiv_2204_09350.isBestResponseOn_intraPairBestResponse`,
  `Papers.arxiv_2204_09350.eq_intraPairBestResponse_of_isBestResponseOn`: constrained
  best-response mapping and uniqueness under Theorem 1's cubic-quadratic concavity threshold.
* `Papers.arxiv_2204_09350.algorithm1Seq`, `Papers.arxiv_2204_09350.algorithm1LowerBound1`,
  `Papers.arxiv_2204_09350.algorithm1UpperBound0`,
  `Papers.arxiv_2204_09350.algorithm1LowerBound1_le_iff_le_algorithm1UpperBound0`: Algorithm 1
  Gauss–Seidel trajectory and dynamic strategy-box bound duality.
* `Papers.arxiv_2204_09350.tendsto_algorithm1_intraPair`,
  `Papers.arxiv_2204_09350.exists_supermodular_intraPair_feasible_witness`: Property 1(2) &
  Algorithm 1 monotone convergence to the least pure Nash equilibrium $p_*$, and non-degenerate
  16-antenna witness satisfying $\mathbf{P1}$ feasibility across the entire strategy box together
  with Theorems 1–2 and Algorithm 1 convergence.
* `Papers.arxiv_2204_09350.exists_alg1_coupled_set_empty_and_not_sublattice`: counterexamples
  showing Algorithm 1's coupled strategy set and midpoint initialization $p_n^{\max}/2$ yield an
  empty $\mathcal{P}_{n,2}$ on `tableNomaNetwork` and a non-sublattice feasible region even on the
  supermodular network.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-A Theorem 2 & Appendix B (`ll. 560–571`, `ll. 1121–1158`, eqs. (27), (42)–(43)):
    `appendixBEq42Printed`, `exists_not_isSupermodularGameOn_intraPair_and_eq42_ne`.
  * Section III-A Property 1 & Algorithm 1 (`ll. 573–637`):
    `exists_least_greatest_nash_intraPair`, `algorithm1Seq`, `algorithm1LowerBound1`,
    `algorithm1UpperBound0`, `algorithm1LowerBound1_le_iff_le_algorithm1UpperBound0`,
    `tendsto_algorithm1_intraPair`, `exists_supermodular_intraPair_feasible_witness`,
    `exists_alg1_coupled_set_empty_and_not_sublattice`.

## Formalization Notes

* **Theorem 2 eq. (27) (`ll. 560–567`) & Appendix B eq. (42) (`ll. 1121–1158`)**: even under the
  stated condition $|h_{n,1}| > |h_{n,2}|$, Theorem 2 omits the rectangular-box endpoint threshold
  $\sqrt{P_s (p_{n,0}^{\max} |h_{n,1}|^2 + 1) / |h_{n,1}|^2} \le p_{n,1}^{\min}$, and eq. (42)
  prints the linear numerator factor of $\partial^2 f_{n,1} / (\partial p_{n,1} \partial p_{n,0})$
  squared (`exists_not_isSupermodularGameOn_intraPair_and_eq42_ne`).
* **Algorithm 1 (`ll. 587–637`)**: the coupled strategy sets with $p_{n,1} + p_{n,2} \le p_n$ and
  initialization $p_{n,1}[0] = p_n^{\max} / 2$ can make $\mathcal{P}_{n,2}$ empty and the coupled
  feasible region non-sublattice (`exists_alg1_coupled_set_empty_and_not_sublattice`), whereas
  Property 1 / Topkis convergence requires fixed compact rectangular boxes starting from $p^{\min}$.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09350

section AppendixBCounterexample

/-- Printed right-hand side of Appendix B eq. (42) in `arXiv:2204.09350v1`, which squares
the linear numerator factor `(-P_s * g₁ * p₀ - P_s + g₁ * p₁ ^ 2)`. -/
noncomputable def appendixBEq42Printed (g₁ P_s p₀ p₁ : ℝ) : ℝ :=
  g₁ ^ 2 * (-P_s * g₁ * p₀ - P_s + g₁ * p₁ ^ 2) ^ 2 /
    (Real.log 2 * (P_s + p₁) ^ 2 * (g₁ * p₀ + 1) * (g₁ * p₁ + g₁ * p₀ + 1) ^ 2)

/-- Definitional equation for `Papers.arxiv_2204_09350.appendixBEq42Printed`. -/
theorem appendixBEq42Printed_def (g₁ P_s p₀ p₁ : ℝ) :
    appendixBEq42Printed g₁ P_s p₀ p₁ =
      g₁ ^ 2 * (-P_s * g₁ * p₀ - P_s + g₁ * p₁ ^ 2) ^ 2 /
        (Real.log 2 * (P_s + p₁) ^ 2 * (g₁ * p₀ + 1) * (g₁ * p₁ + g₁ * p₀ + 1) ^ 2) :=
  rfl

@[simp, grind =]
theorem appendixBEq42Printed_apply (g₁ P_s p₀ p₁ : ℝ) :
    appendixBEq42Printed g₁ P_s p₀ p₁ =
      g₁ ^ 2 * (-P_s * g₁ * p₀ - P_s + g₁ * p₁ ^ 2) ^ 2 /
        (Real.log 2 * (P_s + p₁) ^ 2 * (g₁ * p₀ + 1) * (g₁ * p₁ + g₁ * p₀ + 1) ^ 2) :=
  rfl

private lemma logb_two_ge_tenth_of_ge {x : ℝ} (hx : (718 : ℝ) / 10000 ≤ x) :
    (1 : ℝ) / 10 ≤ Real.logb 2 (1 + x) := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
  refine Real.log_le_log (by positivity) ?_
  have h2_10 : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (5359 / 5000 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 5359 / 5000 :=
    le_of_pow_le_pow_left₀ (by decide) (by norm_num) h2_10
  linarith

private lemma rpow_neg21_20_ge_of_sq_le {d B : ℝ} (C : ℝ) (hd : 0 < d) (hB : 0 < B) (hC : 0 < C)
    (hdB : d ^ 2 ≤ B) (hBC : B ^ (21 : ℕ) ≤ C ^ (40 : ℕ)) :
    1 / C ≤ d ^ (-(21 / 20 : ℝ)) := by
  have hrpow : d ^ (-(21 / 20 : ℝ)) = (d ^ 2) ^ (-(21 / 40 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd) hdB (by norm_num : -(21 / 40 : ℝ) ≤ 0)
  have h_pow : (B ^ (21 / 40 : ℝ)) ^ (40 : ℕ) ≤ C ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    simpa [Real.rpow_natCast] using hBC
  have hpos_rpow := le_of_pow_le_pow_left₀ (by decide) hC.le h_pow
  rw [hrpow]
  exact (one_div C).symm ▸
    (Real.rpow_neg hB.le (21 / 40) ▸ inv_anti₀ (by positivity) hpos_rpow).trans hpow

private lemma tableNomaNetwork_all_gain_props :
    let i0 : Fin tableNomaNetwork.numAntennas := ⟨0, tableNomaNetwork.numAntennas_pos⟩
    let e0 : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
      WithLp.toLp 2 fun m : Fin tableNomaNetwork.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
    let q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
      fun _ ↦ e0
    let wPU := ulaSteeringVec tableNomaNetwork.numAntennas tableNomaNetwork.antennaSpacing
      tableNomaNetwork.wavelength (aodPB tableNomaNetwork 0 0)
    let n0 : Fin tableNomaNetwork.numPairs := ⟨0, tableNomaNetwork.numPairs_pos⟩
    (∀ m, ‖q m‖ = 1) ∧
      (∀ m k, 0 < distUser tableNomaNetwork 0 0 m k) ∧
      (∀ m k, beamformedGain tableNomaNetwork 0 0 q m k =
        pathLossUser tableNomaNetwork 0 0 m k) ∧
      distUser tableNomaNetwork 0 0 n0 1 ^ 2 = 1025 ∧
      0 < beamformedGain tableNomaNetwork 0 0 q n0 1 ∧
      beamformedGain tableNomaNetwork 0 0 q n0 1 < beamformedGain tableNomaNetwork 0 0 q n0 0 ∧
      (∀ m k, (9 : ℝ) / 290 ≤ beamformedGain tableNomaNetwork 0 0 q m k) ∧
      (∀ k : Fin 2, (1 : ℝ) / 25 ≤ beamformedGain tableNomaNetwork 0 0 q ⟨1, by decide⟩ k) ∧
      (115 : ℝ) ≤ wptHarvestedPower tableNomaNetwork 0 0 (1 / 2) wPU ∧
      (117 : ℝ) ≤ systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU := by
  intro i0 e0 q wPU n0
  have he0_norm_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin tableNomaNetwork.numAntennas, ‖e0 i‖ ^ 2) = ‖e0 i0‖ ^ 2 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
      simp [e0, hm]
    rw [hsum]; simp [e0]
  have hq_norm : ∀ m, ‖q m‖ = 1 := fun _ ↦
    (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp (by simpa only [one_pow] using he0_norm_sq)
  have hd_pos : ∀ m k, 0 < distUser tableNomaNetwork 0 0 m k := fun m k ↦
    distUser_pos tableNomaNetwork 0 0 m k (by fin_cases k <;> simp)
  have hgain_eq : ∀ m k, beamformedGain tableNomaNetwork 0 0 q m k =
      pathLossUser tableNomaNetwork 0 0 m k := by
    intro m k
    rw [beamformedGain_apply]
    have hinner : inner ℂ (userChannelVec tableNomaNetwork 0 0 m k) (q m) =
        star (userChannelVec tableNomaNetwork 0 0 m k i0) := by
      rw [PiLp.inner_apply]
      have hsum : (∑ j : Fin tableNomaNetwork.numAntennas,
          inner ℂ (userChannelVec tableNomaNetwork 0 0 m k j) (q m j)) =
          inner ℂ (userChannelVec tableNomaNetwork 0 0 m k i0) (q m i0) := by
        refine Finset.sum_eq_single i0 (fun j _ hm ↦ ?_)
          (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
        simp [q, e0, hm]
      rw [hsum]; simp [q, e0]
    let Mval : ℝ := (tableNomaNetwork.numAntennas : ℝ)
    let pl : ℝ := pathLossUser tableNomaNetwork 0 0 m k
    let ang : ℝ := 2 * Real.pi * ((i0 : ℕ) : ℝ) * tableNomaNetwork.antennaSpacing /
      tableNomaNetwork.wavelength * Real.cos (aodUser tableNomaNetwork 0 0 m k)
    have hMpos : 0 < Mval := Nat.cast_pos.mpr tableNomaNetwork.numAntennas_pos
    have hplpos : 0 < pl := pathLossUser_pos tableNomaNetwork 0 0 m k (hd_pos m k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hentry : ‖userChannelVec tableNomaNetwork 0 0 m k i0‖ =
        Real.sqrt (Mval * pl) * (1 / Real.sqrt Mval) := by
      change ‖((Real.sqrt (Mval * pl) : ℝ) : ℂ) *
        (((1 / Real.sqrt Mval : ℝ) : ℂ) * Complex.exp (Complex.I * (ang : ℂ)))‖ = _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_star, hentry, mul_pow, Real.sq_sqrt (mul_nonneg hMpos.le hplpos.le),
      one_div, inv_pow, Real.sq_sqrt hMpos.le]
    have hMne : Mval ≠ 0 := hMpos.ne'
    change (Mval * pl) * Mval⁻¹ = pl
    field_simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsq0 : distUser tableNomaNetwork 0 0 n0 0 ^ 2 = 404 := by
    rw [distUser_sq_eq]
    simp only [tableNomaNetwork_userPos, ↓reduceIte, n0, CharP.cast_eq_zero,
      mul_zero, zero_add, Matrix.cons_val_zero, zero_sub, even_two, Even.neg_pow,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, tableNomaNetwork_altitude,
      Matrix.cons_val_two]
    norm_num
  have hsq1 : distUser tableNomaNetwork 0 0 n0 1 ^ 2 = 1025 := by
    rw [distUser_sq_eq]
    simp only [tableNomaNetwork_userPos, h10, ↓reduceIte, n0, CharP.cast_eq_zero,
      mul_zero, zero_add, Matrix.cons_val_zero, zero_sub, even_two, Even.neg_pow,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, tableNomaNetwork_altitude,
      Matrix.cons_val_two]
    norm_num
  have hg1_pos : 0 < beamformedGain tableNomaNetwork 0 0 q n0 1 :=
    hgain_eq n0 1 ▸ pathLossUser_pos tableNomaNetwork 0 0 n0 1 (hd_pos n0 1)
  have hg_lt : beamformedGain tableNomaNetwork 0 0 q n0 1 <
      beamformedGain tableNomaNetwork 0 0 q n0 0 := by
    rw [hgain_eq n0 1, hgain_eq n0 0, pathLossUser_apply, pathLossUser_apply]
    refine mul_lt_mul_of_pos_left ?_ tableNomaNetwork.refPathLoss_pos
    refine Real.rpow_lt_rpow_of_neg (hd_pos n0 0) ?_
      (neg_neg_of_pos tableNomaNetwork.pathLossExp_pos)
    nlinarith [hd_pos n0 0, hd_pos n0 1]
  have hg_all : ∀ m k, (9 : ℝ) / 290 ≤ beamformedGain tableNomaNetwork 0 0 q m k := by
    intro m k
    rw [hgain_eq m k, pathLossUser_apply]
    have hm' : ((m : ℕ) : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.isLt)
    have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
    have hsq_le : distUser tableNomaNetwork 0 0 m k ^ 2 ≤ 2250 := by
      rw [distUser_sq_eq]; fin_cases k <;> simp <;> nlinarith
    have hr := rpow_neg21_20_ge_of_sq_le 58 (hd_pos m k) (by norm_num) (by norm_num)
      hsq_le (by norm_num)
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp_eq : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp_eq]; nlinarith
  have hg_m1 : ∀ k : Fin 2,
      (1 : ℝ) / 25 ≤ beamformedGain tableNomaNetwork 0 0 q ⟨1, by decide⟩ k := by
    intro k
    rw [hgain_eq ⟨1, by decide⟩ k, pathLossUser_apply]
    have hsq_le : distUser tableNomaNetwork 0 0 ⟨1, by decide⟩ k ^ 2 ≤ 1129 := by
      rw [distUser_sq_eq]; fin_cases k <;> simp <;> norm_num
    have hr := rpow_neg21_20_ge_of_sq_le 45 (hd_pos ⟨1, by decide⟩ k) (by norm_num) (by norm_num)
      hsq_le (by norm_num)
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp_eq : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp_eq]; nlinarith
  have hdistPB_le : distPB tableNomaNetwork 0 0 ≤ 64 := by
    have hsq : distPB tableNomaNetwork 0 0 ^ 2 = 4000 := by rw [distPB_sq_eq]; simp; norm_num
    nlinarith [distPB_pos tableNomaNetwork 0 0]
  have hplPB_ge : (9 : ℝ) / 640 ≤ pathLossPB tableNomaNetwork 0 0 := by
    rw [pathLossPB_apply]
    have hpow : (64 : ℝ) ^ (-(21 / 20 : ℝ)) ≤
        distPB tableNomaNetwork 0 0 ^ (-(21 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (distPB_pos tableNomaNetwork 0 0) hdistPB_le (by norm_num)
    have h64 : (1 : ℝ) / 128 ≤ (64 : ℝ) ^ (-(21 / 20 : ℝ)) := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      have hexp : (2 : ℝ) ^ (-(7 : ℝ)) ≤ 2 ^ ((6 : ℕ) * (-(21 / 20 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have hm7 : (2 : ℝ) ^ (-(7 : ℝ)) = 1 / 128 := by norm_num
      linarith
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp_eq : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp_eq]; nlinarith
  have hPT_ge : (115 : ℝ) ≤ wptHarvestedPower tableNomaNetwork 0 0 (1 / 2) wPU := by
    rw [wptHarvestedPower_eq_of_steering]
    have hM : (tableNomaNetwork.numAntennas : ℝ) = 16 := by
      rw [tableNomaNetwork_numAntennas]; norm_num
    have hT : tableNomaNetwork.cycleTime = 1 := rfl
    have hP : tableNomaNetwork.beaconPower = 40 := rfl
    have hxi : tableNomaNetwork.harvestEff = 4 / 5 := rfl
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hM, hT, hP, hxi, hsub]
    have hterm : (1 : ℝ) / 2 * 16 ^ 2 * pathLossPB tableNomaNetwork 0 0 * 40 * (4 / 5) /
        (1 / 2) = 8192 * pathLossPB tableNomaNetwork 0 0 := by ring
    rw [hterm]; linarith
  have hPs_ge : (117 : ℝ) ≤ systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU := by
    rw [systemCircuitPower_apply, uavHoverPower_apply, propulsionPower_zero]
    have hM : (tableNomaNetwork.numAntennas : ℝ) = 16 := by
      rw [tableNomaNetwork_numAntennas]; norm_num
    have hN : (tableNomaNetwork.numPairs : ℝ) = 10 := by
      rw [tableNomaNetwork_numPairs]; norm_num
    simp only [hM, hN, tableNomaNetwork_rfChainPower, tableNomaNetwork_userCircuitPower,
      tableNomaNetwork_rotaryWing, tableRotaryWing_p0, tableRotaryWing_pi]
    linarith
  exact ⟨hq_norm, hd_pos, hgain_eq, hsq1, hg1_pos, hg_lt, hg_all, hg_m1, hPT_ge, hPs_ge⟩

/-- **Errata Counterexample for Theorem 2 and Appendix B eq. (42)**: on `tableNomaNetwork` at
$(x_0, y_0, \tau) = (0, 0, 1/2)$ with unit-norm precoder satisfying $|h_{n,1}| < |h_{n,0}|$, every
strategy point in $[24/10, 5/2] \times [5/2, 3]$ extends to a $\mathbf{P1}$-feasible allocation on
`tableNomaNetwork`, yet at $(5/2, 5/2)$ `appendixBEq42Printed` is strictly positive while the true
mixed partial derivative is strictly negative and $\mathcal{G}_n$ fails supermodularity on
$[24/10, 5/2] \times [5/2, 3]$. -/
theorem exists_not_isSupermodularGameOn_intraPair_and_eq42_ne :
    ∃ (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (n : Fin tableNomaNetwork.numPairs) (pMin pMax pEval : Fin 2 → ℝ),
      (∀ m, ‖q m‖ = 1) ∧
      (∀ k, 0 ≤ pMin k ∧ pMin k < pMax k) ∧
      (∀ k, pMin k ≤ pEval k ∧ pEval k ≤ pMax k) ∧
      (∀ pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
        ∃ p α, p n = pPair 0 + pPair 1 ∧ α n 0 * p n = pPair 0 ∧ α n 1 * p n = pPair 1 ∧
          IsFeasibleP1 tableNomaNetwork 0 0 (1 / 2) wPU q p α) ∧
      0 < beamformedGain tableNomaNetwork 0 0 q n 1 ∧
      beamformedGain tableNomaNetwork 0 0 q n 1 < beamformedGain tableNomaNetwork 0 0 q n 0 ∧
      deriv (fun y ↦ deriv (fun x ↦ intraPairUtility tableNomaNetwork 0 0 (1 / 2)
        wPU q (1 / 20) n 1
        (Function.update (Function.update pEval 1 y) 0 x)) (pEval 0)) (pEval 1) < 0 ∧
      0 < appendixBEq42Printed (beamformedGain tableNomaNetwork 0 0 q n 1)
        (systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU) (pEval 0) (pEval 1) ∧
      ¬ GameTheory.IsSupermodularGameOn (intraPairBox pMin pMax)
        (intraPairUtility tableNomaNetwork 0 0 (1 / 2) wPU q (1 / 20) n) := by
  let i0 : Fin tableNomaNetwork.numAntennas := ⟨0, tableNomaNetwork.numAntennas_pos⟩
  let e0 : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
    WithLp.toLp 2 fun m : Fin tableNomaNetwork.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
  let wPU := ulaSteeringVec tableNomaNetwork.numAntennas tableNomaNetwork.antennaSpacing
    tableNomaNetwork.wavelength (aodPB tableNomaNetwork 0 0)
  let q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
    fun _ ↦ e0
  let n0 : Fin tableNomaNetwork.numPairs := ⟨0, tableNomaNetwork.numPairs_pos⟩
  let pMin : Fin 2 → ℝ := ![24 / 10, 5 / 2]
  let pMax : Fin 2 → ℝ := ![5 / 2, 3]
  let pEval : Fin 2 → ℝ := ![5 / 2, 5 / 2]
  obtain ⟨hq_norm, hd_pos, hgain_eq, hsq0_1, hg1_pos, hg_lt, hg_all, hg_m1, hPT_ge, hPs_ge⟩ :=
    tableNomaNetwork_all_gain_props
  have htau0 : 0 ≤ (1 : ℝ) / 2 := by norm_num
  have htauT : (1 : ℝ) / 2 < tableNomaNetwork.cycleTime := by simp; norm_num
  have hbox_lt : ∀ k : Fin 2, 0 ≤ pMin k ∧ pMin k < pMax k := by
    intro k; fin_cases k <;> simp [pMin, pMax] <;> norm_num
  have heval_mem : ∀ k : Fin 2, pMin k ≤ pEval k ∧ pEval k ≤ pMax k := by
    intro k; fin_cases k <;> simp [pMin, pMax, pEval] <;> norm_num
  have hg1_le : beamformedGain tableNomaNetwork 0 0 q n0 1 ≤ 3 / 50 := by
    rw [hgain_eq n0 1, pathLossUser_apply]
    have hd1_ge : (30 : ℝ) ≤ distUser tableNomaNetwork 0 0 n0 1 := by nlinarith [hd_pos n0 1]
    have hrpow1 : distUser tableNomaNetwork 0 0 n0 1 ^ (-(21 / 20 : ℝ)) ≤
        (30 : ℝ) ^ (-(21 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hd1_ge (by norm_num)
    have hrpow2 : (30 : ℝ) ^ (-(21 / 20 : ℝ)) ≤ (30 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h30 : (30 : ℝ) ^ (-(1 : ℝ)) = 1 / 30 := by norm_num
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp]
    linarith
  have hbox_feas : ∀ pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
      ∃ p α, p n0 = pPair 0 + pPair 1 ∧ α n0 0 * p n0 = pPair 0 ∧ α n0 1 * p n0 = pPair 1 ∧
        IsFeasibleP1 tableNomaNetwork 0 0 (1 / 2) wPU q p α := by
    intro pPair hpPair
    have hp0_b : 24 / 10 ≤ pPair 0 ∧ pPair 0 ≤ 5 / 2 := by simpa [pMin, pMax] using hpPair 0 trivial
    have hp1_b : 5 / 2 ≤ pPair 1 ∧ pPair 1 ≤ 3 := by simpa [pMin, pMax] using hpPair 1 trivial
    have hp01_pos : 0 < pPair 0 + pPair 1 := by linarith
    let p : Fin tableNomaNetwork.numPairs → ℝ :=
      fun m ↦ if m.1 = 0 then pPair 0 + pPair 1 else if m.1 = 1 then 4 else 5
    let α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ :=
      fun m k ↦ if m.1 = 0 then
        (if k = 0 then pPair 0 / (pPair 0 + pPair 1) else pPair 1 / (pPair 0 + pPair 1))
      else 1 / 2
    have hpn0 : p n0 = pPair 0 + pPair 1 := rfl
    have ha0_eq : α n0 0 = pPair 0 / (pPair 0 + pPair 1) := rfl
    have ha1_eq : α n0 1 = pPair 1 / (pPair 0 + pPair 1) := rfl
    have hap0 : α n0 0 * p n0 = pPair 0 := by rw [ha0_eq, hpn0]; field_simp
    have hap1 : α n0 1 * p n0 = pPair 1 := by rw [ha1_eq, hpn0]; field_simp
    have hsum_p_eq : ∑ m : Fin tableNomaNetwork.numPairs, p m = pPair 0 + pPair 1 + 44 := by
      change (∑ m : Fin 10, p m) = pPair 0 + pPair 1 + 44
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, p]
      norm_num
    have hsum_le50 : ∑ m : Fin tableNomaNetwork.numPairs, p m ≤ 50 := by linarith
    refine ⟨p, α, hpn0, hap0, hap1, ?_⟩
    refine ⟨fun m ↦ ?_, hsum_le50.trans (by linarith), ⟨htau0, htauT⟩, fun m ↦ ?_, fun m ↦ ?_,
      by simp, by simp, fun m k ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
    · by_cases hm0 : m.1 = 0
      · simp [p, hm0]; linarith
      · by_cases hm1 : m.1 = 1 <;> simp [p, hm0, hm1]
    · rw [userRate_apply]
      have hB : tableNomaNetwork.bandwidth = 1 := rfl
      have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply]
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = n0 := Fin.ext hm0
        subst hm_eq; rw [hap0]; nlinarith [hg_all n0 0, hp0_b.1]
      · by_cases hm1 : m.1 = 1
        · have hm_eq : m = ⟨1, by decide⟩ := Fin.ext hm1
          subst hm_eq
          have hpm : p ⟨1, by decide⟩ = 4 := by simp [p]
          have ham : α ⟨1, by decide⟩ 0 = 1 / 2 := by simp [α]
          rw [hpm, ham]; linarith [hg_m1 0]
        · have hpm : p m = 5 := by simp [p, hm0, hm1]
          have ham : α m 0 = 1 / 2 := by simp [α, hm0]
          rw [hpm, ham]; linarith [hg_all m 0]
    · rw [userRate_apply]
      have hB : tableNomaNetwork.bandwidth = 1 := rfl
      have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply]
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = n0 := Fin.ext hm0
        subst hm_eq; rw [hap1, hap0]
        set g := beamformedGain tableNomaNetwork 0 0 q n0 1
        have hg_ge : (9 : ℝ) / 290 ≤ g := hg_all n0 1
        have hden : 0 < 1 + pPair 0 * g := by nlinarith [hp0_b.1, hg_ge]
        rw [le_div_iff₀ hden]
        have h1 : (718 : ℝ) / 10000 * (1 + pPair 0 * g) ≤
            (718 : ℝ) / 10000 * (1 + (5 / 2 : ℝ) * g) := by
          gcongr; exact hp0_b.2
        have h2 : (718 : ℝ) / 10000 * (1 + (5 / 2 : ℝ) * g) ≤ (5 / 2 : ℝ) * g := by linarith
        have h3 : (5 / 2 : ℝ) * g ≤ pPair 1 * g := by gcongr; exact hp1_b.1
        linarith
      · by_cases hm1 : m.1 = 1
        · have hm_eq : m = ⟨1, by decide⟩ := Fin.ext hm1
          subst hm_eq
          have hpm : p ⟨1, by decide⟩ = 4 := by simp [p]
          have ham0 : α ⟨1, by decide⟩ 0 = 1 / 2 := by simp [α]
          have ham1 : α ⟨1, by decide⟩ 1 = 1 / 2 := by simp [α]
          rw [hpm, ham0, ham1]
          set g := beamformedGain tableNomaNetwork 0 0 q ⟨1, by decide⟩ 1
          have hg_ge : (1 : ℝ) / 25 ≤ g := hg_m1 1
          have hden : 0 < 1 + (1 / 2 : ℝ) * 4 * g := by positivity
          rw [le_div_iff₀ hden]; linarith
        · have hpm : p m = 5 := by simp [p, hm0, hm1]
          have ham0 : α m 0 = 1 / 2 := by simp [α, hm0]
          have ham1 : α m 1 = 1 / 2 := by simp [α, hm0]
          rw [hpm, ham0, ham1]
          set g := beamformedGain tableNomaNetwork 0 0 q m 1
          have hg_ge : (9 : ℝ) / 290 ≤ g := hg_all m 1
          have hden : 0 < 1 + (1 / 2 : ℝ) * 5 * g := by positivity
          rw [le_div_iff₀ hden]; linarith
    · by_cases hm0 : m.1 = 0
      · have hm_eq : m = n0 := Fin.ext hm0; subst hm_eq
        fin_cases k
        · change 0 ≤ pPair 0 / (pPair 0 + pPair 1); exact div_nonneg (by linarith) hp01_pos.le
        · change 0 ≤ pPair 1 / (pPair 0 + pPair 1); exact div_nonneg (by linarith) hp01_pos.le
      · simp only [α, hm0, ↓reduceIte]; norm_num
    · by_cases hm0 : m.1 = 0
      · have hm_eq : m = n0 := Fin.ext hm0; subst hm_eq
        change pPair 0 / (pPair 0 + pPair 1) + pPair 1 / (pPair 0 + pPair 1) = 1; field_simp
      · simp only [α, hm0, ↓reduceIte]; norm_num
    · by_cases hm0 : m.1 = 0
      · have hm_eq : m = n0 := Fin.ext hm0; subst hm_eq
        change pPair 0 / (pPair 0 + pPair 1) ≤ pPair 1 / (pPair 0 + pPair 1)
        exact div_le_div_of_nonneg_right (by linarith) hp01_pos.le
      · simp only [α, hm0, ↓reduceIte, le_rfl]
    · have hq' : ∀ m, ‖q m‖ = 1 := hq_norm
      have hP50 : tableNomaNetwork.perAntennaMaxPower = 50 := rfl
      simpa only [hq', one_pow, mul_one, hP50] using hsum_le50
  have hev0 : pEval 0 = 5 / 2 := rfl
  have hev1 : pEval 1 = 5 / 2 := rfl
  have hnum_neg : beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 1 ^ 2 -
      systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU *
        (beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 + 1) < 0 := by
    rw [hev0, hev1]
    nlinarith [hg1_pos, hg1_le, hPs_ge]
  have hderiv_neg : deriv (fun y ↦ deriv (fun x ↦ intraPairUtility tableNomaNetwork 0 0 (1 / 2)
      wPU q (1 / 20) n0 1
      (Function.update (Function.update pEval 1 y) 0 x)) (pEval 0)) (pEval 1) < 0 := by
    rw [(hasDerivAt_mixed_intraPairUtility_one tableNomaNetwork 0 0 (1 / 2) wPU q (1 / 20) n0
      pEval htau0 htauT hg1_pos (by rw [hev0]; norm_num) (by rw [hev1]; norm_num)).deriv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hPs_pos : 0 < systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU := by linarith
    have hnum_mul_neg : beamformedGain tableNomaNetwork 0 0 q n0 1 ^ 2 *
        (beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 1 ^ 2 -
          systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU *
            (beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 + 1)) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hg1_pos) hnum_neg
    have hden_pos :
        0 < Real.log 2 * (pEval 1 + systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU) ^ 2 *
          (beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 + 1) *
          (beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 1 +
            beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 + 1) ^ 2 := by
      rw [hev0, hev1]; positivity
    exact div_neg_of_neg_of_pos hnum_mul_neg hden_pos
  have heq42_pos : 0 < appendixBEq42Printed (beamformedGain tableNomaNetwork 0 0 q n0 1)
      (systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU) (pEval 0) (pEval 1) := by
    rw [appendixBEq42Printed_apply]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hPs_pos : 0 < systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU := by linarith
    have hinner_neg : -systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU *
        beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 -
        systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU +
        beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 1 ^ 2 < 0 := by linarith
    have hsq_pos : 0 < (-systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU *
        beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 0 -
        systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU +
        beamformedGain tableNomaNetwork 0 0 q n0 1 * pEval 1 ^ 2) ^ 2 :=
      sq_pos_of_neg hinner_neg
    rw [hev0, hev1] at hsq_pos ⊢
    positivity
  have hnot_sm : ¬ GameTheory.IsSupermodularGameOn (intraPairBox pMin pMax)
      (intraPairUtility tableNomaNetwork 0 0 (1 / 2) wPU q (1 / 20) n0) := by
    rw [isSupermodularGameOn_intraPair_iff tableNomaNetwork 0 0 (1 / 2) (1 / 20) wPU q n0
      pMin pMax htau0 htauT hg1_pos (hbox_lt 0).1 (hbox_lt 0).2 (hbox_lt 1).1 (hbox_lt 1).2]
    simp only [not_le]
    have hp0 : pMax 0 = 5 / 2 := rfl
    have hp1 : pMin 1 = 5 / 2 := rfl
    rw [hp0, hp1]
    have hsq_lt : (5 / 2 : ℝ) ^ 2 < systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU *
        (beamformedGain tableNomaNetwork 0 0 q n0 1 * (5 / 2) + 1) /
        beamformedGain tableNomaNetwork 0 0 q n0 1 := by
      rw [lt_div_iff₀ hg1_pos]
      nlinarith [hg1_pos, hg1_le, hPs_ge]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] using
      Real.sqrt_lt_sqrt (by norm_num) hsq_lt
  exact ⟨wPU, q, n0, pMin, pMax, pEval, hq_norm, hbox_lt, heval_mem, hbox_feas, hg1_pos, hg_lt,
    hderiv_neg, heq42_pos, hnot_sm⟩

end AppendixBCounterexample

section Property1AndAlgorithm1

private lemma continuousOn_update_intraPairBox {a b : Fin 2 → ℝ}
    {f : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn f ((Set.univ : Set (Fin 2)).pi (intraPairBox a b)))
    {x : Fin 2 → ℝ} (hx : x ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox a b)) (k : Fin 2) :
    ContinuousOn (fun y : ℝ ↦ f (Function.update x k y)) (Set.Icc (a k) (b k)) := by
  have hupd : Continuous (fun y : ℝ ↦ Function.update x k y) := continuous_pi fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp_rw [Function.update_self]; exact continuous_id'
    · simp_rw [Function.update_of_ne hjk]; exact continuous_const
  refine hcont.comp hupd.continuousOn fun y hy j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simpa only [intraPairBox_apply, Function.update_self] using hy
  · simpa only [intraPairBox_apply, Function.update_of_ne hjk] using hx j trivial

/-- Joint continuity of each player's utility $f_{n,k}$ on any nonnegative rectangular box
$\prod_{j \in \{0, 1\}} [p_j^{\min}, p_j^{\max}]$. -/
theorem continuousOn_intraPairUtility (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) (hpMin : ∀ k, 0 ≤ pMin k) (k : Fin 2) :
    ContinuousOn (intraPairUtility net x₀ y₀ τ wPU q κ n k)
      ((Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax)) := by
  have hPs : 0 < systemCircuitPower net x₀ y₀ τ wPU :=
    systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hc0 : Continuous (fun x : Fin 2 → ℝ ↦ x 0) := continuous_apply 0
  have hc1 : Continuous (fun x : Fin 2 → ℝ ↦ x 1) := continuous_apply 1
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩
  · have hfun : intraPairUtility net x₀ y₀ τ wPU q κ n 0 = fun x ↦
        Real.log (1 + x 0 * beamformedGain net x₀ y₀ q n 0) / Real.log 2 /
          (x 0 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * x 0) := by
      ext x; rw [intraPairUtility_zero, Real.logb]
    rw [hfun]
    refine ContinuousOn.sub (ContinuousOn.div
      (ContinuousOn.div (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_)
        continuousOn_const fun _ _ ↦ hlog2)
      (by fun_prop) fun x hx ↦ ?_) (by fun_prop)
    · have hx0 : 0 ≤ x 0 := (hpMin 0).trans (hx 0 trivial).1
      have hg0 : 0 ≤ beamformedGain net x₀ y₀ q n 0 := beamformedGain_nonneg net x₀ y₀ q n 0
      positivity
    · have hx0 : 0 ≤ x 0 := (hpMin 0).trans (hx 0 trivial).1
      positivity
  · have hfun : intraPairUtility net x₀ y₀ τ wPU q κ n 1 = fun x ↦
        Real.log (1 + x 1 * beamformedGain net x₀ y₀ q n 1 /
          (1 + x 0 * beamformedGain net x₀ y₀ q n 1)) / Real.log 2 /
          (x 1 + systemCircuitPower net x₀ y₀ τ wPU) - Real.exp (κ * x 1) := by
      ext x; rw [intraPairUtility_one, Real.logb]
    rw [hfun]
    refine ContinuousOn.sub (ContinuousOn.div
      (ContinuousOn.div
        (ContinuousOn.log
          (ContinuousOn.add continuousOn_const
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_))
          fun x hx ↦ ?_)
        continuousOn_const fun _ _ ↦ hlog2)
      (by fun_prop) fun x hx ↦ ?_) (by fun_prop)
    · have hx0 : 0 ≤ x 0 := (hpMin 0).trans (hx 0 trivial).1
      have hg1 : 0 ≤ beamformedGain net x₀ y₀ q n 1 := beamformedGain_nonneg net x₀ y₀ q n 1
      positivity
    · have hx0 : 0 ≤ x 0 := (hpMin 0).trans (hx 0 trivial).1
      have hx1 : 0 ≤ x 1 := (hpMin 1).trans (hx 1 trivial).1
      have hg1 : 0 ≤ beamformedGain net x₀ y₀ q n 1 := beamformedGain_nonneg net x₀ y₀ q n 1
      positivity
    · have hx1 : 0 ≤ x 1 := (hpMin 1).trans (hx 1 trivial).1
      positivity

/-- **Property 1(1) (Existence and Extremal Nash Equilibria)**: when the supermodularity threshold
holds on a nonempty nonnegative compact strategy box
$\prod_{k \in \{0, 1\}} [p_k^{\min}, p_k^{\max}]$, the intra-pair game $\mathcal{G}_n$ admits a
least pure Nash equilibrium $p_*$ and a greatest pure Nash equilibrium $p^*$ such that
$p_* \le p \le p^*$ for every constrained Nash equilibrium $p$. -/
theorem exists_least_greatest_nash_intraPair (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1)
    (hpMin : ∀ k, 0 ≤ pMin k) (hpMinMax : ∀ k, pMin k ≤ pMax k)
    (hle : Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
      (beamformedGain net x₀ y₀ q n 1 * pMax 0 + 1) / beamformedGain net x₀ y₀ q n 1) ≤
      pMin 1) :
    ∃ pLeast pGreatest : Fin 2 → ℝ,
      GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
        (intraPairUtility net x₀ y₀ τ wPU q κ n) pLeast ∧
      GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
        (intraPairUtility net x₀ y₀ τ wPU q κ n) pGreatest ∧
      pLeast ≤ pGreatest ∧
      ∀ pPair, GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
        (intraPairUtility net x₀ y₀ τ wPU q κ n) pPair →
        pLeast ≤ pPair ∧ pPair ≤ pGreatest := by
  have hgame := isSupermodularGameOn_intraPair_of_le net x₀ y₀ τ κ wPU q n pMin pMax
    hτ0 hτT hg (hpMin 0) hle
  have hcont : ∀ k, ContinuousOn (intraPairUtility net x₀ y₀ τ wPU q κ n k)
      ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (pMin j) (pMax j)) :=
    fun k ↦ continuousOn_intraPairUtility net x₀ y₀ τ κ wPU q n pMin pMax hτ0 hτT hpMin k
  exact hgame.exists_least_greatest_isNashEquilibriumOn_Icc hpMinMax hcont

private lemma exists_bestResponse_intraPair (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpMin : ∀ k, 0 ≤ pMin k) (hpMinMax : ∀ k, pMin k ≤ pMax k)
    (pPair : Fin 2 → ℝ) (hpMem : pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax))
    (k : Fin 2) :
    ∃ y : ℝ, GameTheory.IsBestResponseOn (intraPairBox pMin pMax)
      (intraPairUtility net x₀ y₀ τ wPU q κ n) k pPair y := by
  have hcont : ContinuousOn
      (fun y : ℝ ↦ intraPairUtility net x₀ y₀ τ wPU q κ n k (Function.update pPair k y))
      (Set.Icc (pMin k) (pMax k)) :=
    continuousOn_update_intraPairBox
      (continuousOn_intraPairUtility net x₀ y₀ τ κ wPU q n pMin pMax hτ0 hτT hpMin k) hpMem k
  obtain ⟨y, hy_mem, hy_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (hpMinMax k)) hcont
  exact ⟨y, hy_mem, fun z hz ↦ hy_max hz⟩

/-- Canonical constrained best-response mapping on `intraPairBox pMin pMax` for pair $n$. -/
noncomputable def intraPairBestResponse (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ) (pPair : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  Classical.epsilon fun y ↦ GameTheory.IsBestResponseOn (intraPairBox pMin pMax)
    (intraPairUtility net x₀ y₀ τ wPU q κ n) k pPair y

/-- Optimality of `intraPairBestResponse` for any feasible opponent profile in `intraPairBox`. -/
theorem isBestResponseOn_intraPairBestResponse (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpMin : ∀ k, 0 ≤ pMin k) (hpMinMax : ∀ k, pMin k ≤ pMax k)
    {pPair : Fin 2 → ℝ} (hpMem : pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax))
    (k : Fin 2) :
    GameTheory.IsBestResponseOn (intraPairBox pMin pMax)
      (intraPairUtility net x₀ y₀ τ wPU q κ n) k pPair
      (intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax pPair k) :=
  Classical.epsilon_spec
    (exists_bestResponse_intraPair net x₀ y₀ τ κ wPU q n pMin pMax
      hτ0 hτT hpMin hpMinMax pPair hpMem k)

private lemma eq_of_isBestResponseOn_of_strictConcaveOn {a b : ℝ}
    {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Set.Icc a b) f)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc a b) (hy₂ : y₂ ∈ Set.Icc a b)
    (hmax₁ : ∀ z ∈ Set.Icc a b, f z ≤ f y₁) (hmax₂ : ∀ z ∈ Set.Icc a b, f z ≤ f y₂) :
    y₁ = y₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ Set.Icc a b :=
    (convex_Icc a b) hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hconc.2 hy₁ hy₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : f y₁ ≤ f y₂ := hmax₂ y₁ hy₁
  have hle₂ : f y₂ ≤ f y₁ := hmax₁ y₂ hy₂
  have hmax_mid : f ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) ≤ f y₁ := hmax₁ _ hmid_mem
  simp only [smul_eq_mul] at hstrict hmax_mid
  linarith

/-- Uniqueness of constrained best responses on `intraPairBox pMin pMax` under Theorem 1's
cubic-quadratic concavity condition $|h_{n,k}|^2 (p_k^{\max})^3 \le P_s^2$. -/
theorem eq_intraPairBestResponse_of_isBestResponseOn (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpMin : ∀ k, 0 ≤ pMin k) (hpMinMax : ∀ k, pMin k ≤ pMax k)
    (hg : ∀ k, 0 < beamformedGain net x₀ y₀ q n k)
    (hcube : ∀ k, beamformedGain net x₀ y₀ q n k * pMax k ^ 3 ≤
      systemCircuitPower net x₀ y₀ τ wPU ^ 2)
    {pPair : Fin 2 → ℝ} (hpMem : pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax))
    (k : Fin 2) {z : ℝ}
    (hz : GameTheory.IsBestResponseOn (intraPairBox pMin pMax)
      (intraPairUtility net x₀ y₀ τ wPU q κ n) k pPair z) :
    z = intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax pPair k := by
  have hbr := isBestResponseOn_intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax
    hτ0 hτT hpMin hpMinMax hpMem k
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩
  · have hsub : Set.Icc (pMin 0) (pMax 0) ⊆ Set.Icc 0 (pMax 0) :=
      Set.Icc_subset_Icc_left (hpMin 0)
    have h0 := strictConcaveOn_intraPairUtility_zero net x₀ y₀ τ wPU q κ (pMax 0) n pPair
      hτ0 hτT (hg 0) (hcube 0)
    have hconc : StrictConcaveOn ℝ (Set.Icc (pMin 0) (pMax 0))
        (fun x ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 0 (Function.update pPair 0 x)) :=
      ⟨convex_Icc (pMin 0) (pMax 0), fun x hx y hy hxy a b ha hb hab ↦
        h0.2 (hsub hx) (hsub hy) hxy ha hb hab⟩
    exact eq_of_isBestResponseOn_of_strictConcaveOn hconc hz.mem hbr.mem
      (fun w hw ↦ hz.le hw) (fun w hw ↦ hbr.le hw)
  · have hsub : Set.Icc (pMin 1) (pMax 1) ⊆ Set.Icc 0 (pMax 1) :=
      Set.Icc_subset_Icc_left (hpMin 1)
    have hp0 : 0 ≤ pPair 0 := (hpMin 0).trans (hpMem 0 trivial).1
    have h1 := strictConcaveOn_intraPairUtility_one net x₀ y₀ τ wPU q κ (pMax 1) n pPair
      hτ0 hτT hp0 (hg 1) (hcube 1)
    have hconc : StrictConcaveOn ℝ (Set.Icc (pMin 1) (pMax 1))
        (fun y ↦ intraPairUtility net x₀ y₀ τ wPU q κ n 1 (Function.update pPair 1 y)) :=
      ⟨convex_Icc (pMin 1) (pMax 1), fun x hx y hy hxy a b ha hb hab ↦
        h1.2 (hsub hx) (hsub hy) hxy ha hb hab⟩
    exact eq_of_isBestResponseOn_of_strictConcaveOn hconc hz.mem hbr.mem
      (fun w hw ↦ hz.le hw) (fun w hw ↦ hbr.le hw)

/-- Algorithm 1 alternating Gauss–Seidel best-response sequence starting from the bottom corner
$p^{\min}$ of the supermodular strategy box. -/
noncomputable def algorithm1Seq (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  GameTheory.alternatingBRSeq
    (intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax) pMin

/-- Definitional equation for `Papers.arxiv_2204_09350.algorithm1Seq`. -/
theorem algorithm1Seq_def (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ) :
    algorithm1Seq net x₀ y₀ τ κ wPU q n pMin pMax =
      GameTheory.alternatingBRSeq
        (intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax) pMin :=
  rfl

/-- Algorithm 1's dynamic lower bound for CE power $p_{n,1}$ given CC power $p_{n,0}$:
$\sqrt{P_s (p_{n,0} |h_{n,1}|^2 + 1) / |h_{n,1}|^2}$. -/
noncomputable def algorithm1LowerBound1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₀ : ℝ) : ℝ :=
  Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
    (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1)

/-- Definitional equation for `Papers.arxiv_2204_09350.algorithm1LowerBound1`. -/
theorem algorithm1LowerBound1_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₀ : ℝ) :
    algorithm1LowerBound1 net x₀ y₀ τ wPU q n p₀ =
      Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
        (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1) :=
  rfl

@[simp, grind =]
theorem algorithm1LowerBound1_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₀ : ℝ) :
    algorithm1LowerBound1 net x₀ y₀ τ wPU q n p₀ =
      Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
        (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1) :=
  rfl

/-- Algorithm 1's dynamic upper bound for CC power $p_{n,0}$ given CE power $p_{n,1}$:
$p_{n,1}^2 / P_s - 1 / |h_{n,1}|^2$. -/
noncomputable def algorithm1UpperBound0 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₁ : ℝ) : ℝ :=
  p₁ ^ 2 / systemCircuitPower net x₀ y₀ τ wPU - 1 / beamformedGain net x₀ y₀ q n 1

/-- Definitional equation for `Papers.arxiv_2204_09350.algorithm1UpperBound0`. -/
theorem algorithm1UpperBound0_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₁ : ℝ) :
    algorithm1UpperBound0 net x₀ y₀ τ wPU q n p₁ =
      p₁ ^ 2 / systemCircuitPower net x₀ y₀ τ wPU - 1 / beamformedGain net x₀ y₀ q n 1 :=
  rfl

@[simp, grind =]
theorem algorithm1UpperBound0_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (p₁ : ℝ) :
    algorithm1UpperBound0 net x₀ y₀ τ wPU q n p₁ =
      p₁ ^ 2 / systemCircuitPower net x₀ y₀ τ wPU - 1 / beamformedGain net x₀ y₀ q n 1 :=
  rfl

/-- Exact duality between Algorithm 1's dynamic CE lower bound and CC upper bound for nonnegative
powers. -/
theorem algorithm1LowerBound1_le_iff_le_algorithm1UpperBound0 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) {p₀ p₁ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hg : 0 < beamformedGain net x₀ y₀ q n 1) (hp₁ : 0 ≤ p₁) :
    algorithm1LowerBound1 net x₀ y₀ τ wPU q n p₀ ≤ p₁ ↔
      p₀ ≤ algorithm1UpperBound0 net x₀ y₀ τ wPU q n p₁ := by
  rw [algorithm1LowerBound1_apply, algorithm1UpperBound0_apply]
  have hPs : 0 < systemCircuitPower net x₀ y₀ τ wPU :=
    systemCircuitPower_pos net x₀ y₀ τ wPU hτ0 hτT
  have hsq_iff : Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
      (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1) ≤ p₁ ↔
      systemCircuitPower net x₀ y₀ τ wPU *
        (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1 ≤ p₁ ^ 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simpa [Real.sqrt_sq hp₁] using Real.sqrt_le_sqrt h⟩
    by_cases hnonneg : 0 ≤ systemCircuitPower net x₀ y₀ τ wPU *
        (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1
    · calc systemCircuitPower net x₀ y₀ τ wPU *
          (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1
        _ = (Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
            (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) / beamformedGain net x₀ y₀ q n 1)) ^ 2 :=
            (Real.sq_sqrt hnonneg).symm
        _ ≤ p₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · exact (not_le.mp hnonneg).le.trans (sq_nonneg p₁)
  rw [hsq_iff, div_le_iff₀ hg, le_sub_iff_add_le]
  have hg_ne : beamformedGain net x₀ y₀ q n 1 ≠ 0 := hg.ne'
  have hPs_ne : systemCircuitPower net x₀ y₀ τ wPU ≠ 0 := hPs.ne'
  have h1 : systemCircuitPower net x₀ y₀ τ wPU * (p₀ * beamformedGain net x₀ y₀ q n 1 + 1) =
      (p₀ + 1 / beamformedGain net x₀ y₀ q n 1) *
        (systemCircuitPower net x₀ y₀ τ wPU * beamformedGain net x₀ y₀ q n 1) := by
    field_simp
  have h2 : p₁ ^ 2 * beamformedGain net x₀ y₀ q n 1 =
      (p₁ ^ 2 / systemCircuitPower net x₀ y₀ τ wPU) *
        (systemCircuitPower net x₀ y₀ τ wPU * beamformedGain net x₀ y₀ q n 1) := by
    field_simp
  rw [h1, h2]
  have hpos : 0 < systemCircuitPower net x₀ y₀ τ wPU * beamformedGain net x₀ y₀ q n 1 :=
    mul_pos hPs hg
  exact ⟨fun h ↦ le_of_mul_le_mul_right h hpos, fun h ↦ mul_le_mul_of_nonneg_right h hpos.le⟩

/-- **Property 1(2) & Algorithm 1 Monotone Convergence**: under Theorem 1's strict concavity
condition and Theorem 2's supermodularity box condition on
$\prod_{k \in \{0, 1\}} [p_k^{\min}, p_k^{\max}]$, Algorithm 1's alternating best-response
trajectory `algorithm1Seq` starting from $p^{\min}$ is componentwise monotone nondecreasing,
remains in the strategy box, and converges to the least pure Nash equilibrium $p_*$ of
$\mathcal{G}_n$. -/
theorem tendsto_algorithm1_intraPair (net : NomaNetwork) (x₀ y₀ τ κ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hpMin : ∀ k, 0 ≤ pMin k) (hpMinMax : ∀ k, pMin k ≤ pMax k)
    (hg : ∀ k, 0 < beamformedGain net x₀ y₀ q n k)
    (hcube : ∀ k, beamformedGain net x₀ y₀ q n k * pMax k ^ 3 ≤
      systemCircuitPower net x₀ y₀ τ wPU ^ 2)
    (hle : Real.sqrt (systemCircuitPower net x₀ y₀ τ wPU *
      (beamformedGain net x₀ y₀ q n 1 * pMax 0 + 1) / beamformedGain net x₀ y₀ q n 1) ≤
      pMin 1) :
    Monotone (algorithm1Seq net x₀ y₀ τ κ wPU q n pMin pMax) ∧
      ∃ pLeast ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
        GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
          (intraPairUtility net x₀ y₀ τ wPU q κ n) pLeast ∧
        (∀ pPair, GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
          (intraPairUtility net x₀ y₀ τ wPU q κ n) pPair → pLeast ≤ pPair) ∧
        Filter.Tendsto (algorithm1Seq net x₀ y₀ τ κ wPU q n pMin pMax)
          Filter.atTop (𝓝 pLeast) := by
  have hgame := isSupermodularGameOn_intraPair_of_le net x₀ y₀ τ κ wPU q n pMin pMax
    hτ0 hτT (hg 1) (hpMin 0) hle
  have hcont : ∀ k, ContinuousOn (intraPairUtility net x₀ y₀ τ wPU q κ n k)
      ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (pMin j) (pMax j)) :=
    fun k ↦ continuousOn_intraPairUtility net x₀ y₀ τ κ wPU q n pMin pMax hτ0 hτT hpMin k
  let br := intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax
  have hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)),
      ∀ k, GameTheory.IsBestResponseOn (fun j ↦ Set.Icc (pMin j) (pMax j))
        (intraPairUtility net x₀ y₀ τ wPU q κ n) k x (br x k) :=
    fun x hx k ↦ isBestResponseOn_intraPairBestResponse net x₀ y₀ τ κ wPU q n pMin pMax
      hτ0 hτT hpMin hpMinMax hx k
  have huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)),
      ∀ k z, GameTheory.IsBestResponseOn (fun j ↦ Set.Icc (pMin j) (pMax j))
        (intraPairUtility net x₀ y₀ τ wPU q κ n) k x z → z = br x k :=
    fun x hx k z hz ↦ eq_intraPairBestResponse_of_isBestResponseOn net x₀ y₀ τ κ wPU q n pMin pMax
      hτ0 hτT hpMin hpMinMax hg hcube hx k hz
  obtain ⟨hmono, pLeast, hpLeast_mem, hpLeast_ne, htend⟩ :=
    hgame.tendsto_alternatingBR_of_unique hpMinMax hcont br hbr huniq
  have hleast : ∀ pPair, GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
      (intraPairUtility net x₀ y₀ τ wPU q κ n) pPair → pLeast ≤ pPair := by
    intro pPair hpPair
    have hpPair_mem :
        pPair ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)) :=
      fun j _ ↦ by simpa [intraPairBox_apply] using hpPair.mem j
    have hpPair_br := GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hpPair
    have hfix : GameTheory.alternatingBRStep br pPair = pPair := by
      ext k
      have hbk0 : br pPair 0 = pPair 0 :=
        (huniq pPair hpPair_mem 0 (pPair 0) (hpPair_br 0)).symm
      obtain rfl | rfl := Fin.exists_fin_two.mp ⟨k, rfl⟩
      · rw [GameTheory.alternatingBRStep_zero, hbk0]
      · rw [GameTheory.alternatingBRStep_one,
          show Function.update pPair 0 (br pPair 0) = pPair by
            rw [hbk0]; exact Function.update_eq_self 0 pPair,
          (huniq pPair hpPair_mem 1 (pPair 1) (hpPair_br 1)).symm]
    have hseq_mem : ∀ r, algorithm1Seq net x₀ y₀ τ κ wPU q n pMin pMax r ∈
        (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)) := by
      intro r
      induction r with
      | zero => exact fun j _ ↦ ⟨le_rfl, hpMinMax j⟩
      | succ r ih =>
        rw [algorithm1Seq_def, GameTheory.alternatingBRSeq_succ]
        intro j _
        obtain rfl | rfl := Fin.exists_fin_two.mp ⟨j, rfl⟩
        · rw [GameTheory.alternatingBRStep_zero]; exact (hbr _ ih 0).mem
        · rw [GameTheory.alternatingBRStep_one]
          have hmid : Function.update (GameTheory.alternatingBRSeq br pMin r) 0
              (br (GameTheory.alternatingBRSeq br pMin r) 0) ∈
              (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (pMin i) (pMax i)) := by
            intro i _
            by_cases hi0 : i = 0
            · subst hi0; rw [Function.update_self]; exact (hbr _ ih 0).mem
            · rw [Function.update_of_ne hi0]; exact ih i trivial
          exact (hbr _ hmid 1).mem
    have hseq_le : ∀ r, algorithm1Seq net x₀ y₀ τ κ wPU q n pMin pMax r ≤ pPair := by
      intro r
      induction r with
      | zero => exact fun j ↦ (hpPair.mem j).1
      | succ r ih =>
        rw [algorithm1Seq_def, GameTheory.alternatingBRSeq_succ]
        have hstep_le :
            ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)),
            ∀ x' ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)),
            x ≤ x' → GameTheory.alternatingBRStep br x ≤ GameTheory.alternatingBRStep br x' := by
          intro x hx x' hx' hxx' i
          have hb0 : br x 0 ≤ br x' 0 :=
            hgame.bestResponse_mono_of_unique 0 (fun z ↦ br z 0)
              (fun z hz ↦ hbr z hz 0) (fun z hz ↦ huniq z hz 0) hx hx' hxx'
          obtain rfl | rfl := Fin.exists_fin_two.mp ⟨i, rfl⟩
          · rw [GameTheory.alternatingBRStep_zero, GameTheory.alternatingBRStep_zero]; exact hb0
          · rw [GameTheory.alternatingBRStep_one, GameTheory.alternatingBRStep_one]
            have hmid_x : Function.update x 0 (br x 0) ∈
                (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)) := by
              intro j _
              by_cases hj0 : j = 0
              · subst hj0; rw [Function.update_self]; exact (hbr x hx 0).mem
              · rw [Function.update_of_ne hj0]; exact hx j trivial
            have hmid_x' : Function.update x' 0 (br x' 0) ∈
                (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (pMin j) (pMax j)) := by
              intro j _
              by_cases hj0 : j = 0
              · subst hj0; rw [Function.update_self]; exact (hbr x' hx' 0).mem
              · rw [Function.update_of_ne hj0]; exact hx' j trivial
            have hmid_le : Function.update x 0 (br x 0) ≤ Function.update x' 0 (br x' 0) := by
              intro j
              by_cases hj0 : j = 0
              · subst hj0; simp only [Function.update_self]; exact hb0
              · simp only [Function.update_of_ne hj0]; exact hxx' j
            exact hgame.bestResponse_mono_of_unique 1 (fun z ↦ br z 1)
              (fun z hz ↦ hbr z hz 1) (fun z hz ↦ huniq z hz 1) hmid_x hmid_x' hmid_le
        calc GameTheory.alternatingBRStep br (GameTheory.alternatingBRSeq br pMin r)
          _ ≤ GameTheory.alternatingBRStep br pPair :=
              hstep_le _ (hseq_mem r) pPair hpPair_mem ih
          _ = pPair := hfix
    intro j
    exact le_of_tendsto (tendsto_pi_nhds.mp htend j)
      (Filter.Eventually.of_forall fun r ↦ hseq_le r j)
  exact ⟨hmono, pLeast, hpLeast_mem, hpLeast_ne, hleast, htend⟩

private noncomputable def alg1WitnessNet : NomaNetwork where
  numPairs := 1
  numAntennas := 16
  radius := 1
  altitude := 1
  beaconX := 2
  beaconY := 0
  userPos := fun _ k ↦ WithLp.toLp 2 ![if k = 0 then 0 else 1, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := 1
  pathLossExp := 2
  wavelength := 1 / 8
  antennaSpacing := 1 / 16
  beaconPower := 15 / 64
  harvestEff := 1
  rfChainPower := 1 / 4
  userCircuitPower := 1
  rotaryWing :=
    { p0 := 1, pi := 1, uTip := 200, v0 := 36 / 5, d0 := 3 / 10, solidity := 1 / 20,
      airDensity := 49 / 40, discArea := 79 / 100, p0_pos := by norm_num, pi_pos := by norm_num,
      uTip_pos := by norm_num, v0_pos := by norm_num, d0_pos := by norm_num,
      solidity_pos := by norm_num, airDensity_pos := by norm_num, discArea_pos := by norm_num }
  minRate := 1 / 10
  perAntennaMaxPower := 12
  xMin := -1
  xMax := 1
  yMin := -1
  yMax := 1
  numPairs_pos := by decide
  numAntennas_pos := by decide
  radius_pos := by norm_num
  altitude_pos := by norm_num
  beacon_outside := by norm_num
  cycleTime_pos := by norm_num
  bandwidth_pos := by norm_num
  refPathLoss_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  antennaSpacing_pos := by norm_num
  beaconPower_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le := by norm_num
  rfChainPower_pos := by norm_num
  userCircuitPower_pos := by norm_num
  minRate_nonneg := by norm_num
  perAntennaMaxPower_pos := by norm_num
  xBounds_lt := by norm_num
  yBounds_lt := by norm_num

private lemma alg1WitnessNet_props :
    let i0 : Fin alg1WitnessNet.numAntennas := ⟨0, alg1WitnessNet.numAntennas_pos⟩
    let e0 : EuclideanSpace ℂ (Fin alg1WitnessNet.numAntennas) :=
      WithLp.toLp 2 fun m : Fin alg1WitnessNet.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
    let wPU := ulaSteeringVec alg1WitnessNet.numAntennas alg1WitnessNet.antennaSpacing
      alg1WitnessNet.wavelength (aodPB alg1WitnessNet 0 0)
    let q : Fin alg1WitnessNet.numPairs → EuclideanSpace ℂ (Fin alg1WitnessNet.numAntennas) :=
      fun _ ↦ e0
    let n0 : Fin alg1WitnessNet.numPairs := ⟨0, alg1WitnessNet.numPairs_pos⟩
    (∀ m, ‖q m‖ = 1) ∧
      wptHarvestedPower alg1WitnessNet 0 0 (1 / 2) wPU = 12 ∧
      systemCircuitPower alg1WitnessNet 0 0 (1 / 2) wPU = 20 ∧
      beamformedGain alg1WitnessNet 0 0 q n0 0 = 1 ∧
      beamformedGain alg1WitnessNet 0 0 q n0 1 = 1 / 2 := by
  intro i0 e0 wPU q n0
  have he0_norm_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin alg1WitnessNet.numAntennas, ‖e0 i‖ ^ 2) = ‖e0 i0‖ ^ 2 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
      simp [e0, hm]
    rw [hsum]; simp [e0]
  have hq_norm : ∀ m, ‖q m‖ = 1 := fun _ ↦
    (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp (by simpa only [one_pow] using he0_norm_sq)
  have hdistPB_sq : distPB alg1WitnessNet 0 0 ^ 2 = 5 := by
    rw [distPB_sq_eq]
    change (0 - (2 : ℝ)) ^ 2 + (0 - 0) ^ 2 + 1 ^ 2 = 5
    norm_num
  have hplPB : pathLossPB alg1WitnessNet 0 0 = 1 / 5 := by
    rw [pathLossPB_apply]
    have hd_pos : 0 < distPB alg1WitnessNet 0 0 := distPB_pos alg1WitnessNet 0 0
    have href : alg1WitnessNet.refPathLoss = 1 := rfl
    have hexp : alg1WitnessNet.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
      Real.rpow_natCast, hdistPB_sq]
    norm_num
  have hwpt : wptHarvestedPower alg1WitnessNet 0 0 (1 / 2) wPU = 12 := by
    rw [wptHarvestedPower_eq_of_steering]
    have hM : (alg1WitnessNet.numAntennas : ℝ) = 16 := by norm_num [alg1WitnessNet]
    have hT : alg1WitnessNet.cycleTime = 1 := rfl
    have hP : alg1WitnessNet.beaconPower = 15 / 64 := rfl
    have hxi : alg1WitnessNet.harvestEff = 1 := rfl
    rw [hM, hplPB, hT, hP, hxi]
    norm_num
  have hPs : systemCircuitPower alg1WitnessNet 0 0 (1 / 2) wPU = 20 := by
    rw [systemCircuitPower_apply, uavHoverPower_apply, propulsionPower_zero, hwpt]
    have hM : (alg1WitnessNet.numAntennas : ℝ) = 16 := by norm_num [alg1WitnessNet]
    have hN : (alg1WitnessNet.numPairs : ℝ) = 1 := by norm_num [alg1WitnessNet]
    have hpa : alg1WitnessNet.rfChainPower = 1 / 4 := rfl
    have hpu : alg1WitnessNet.userCircuitPower = 1 := rfl
    have hp0 : alg1WitnessNet.rotaryWing.p0 = 1 := rfl
    have hpi : alg1WitnessNet.rotaryWing.pi = 1 := rfl
    rw [hM, hN, hpa, hpu, hp0, hpi]
    norm_num
  have hgain_eq : ∀ k : Fin 2,
      beamformedGain alg1WitnessNet 0 0 q n0 k = pathLossUser alg1WitnessNet 0 0 n0 k := by
    intro k
    rw [beamformedGain_apply]
    have hinner : inner ℂ (userChannelVec alg1WitnessNet 0 0 n0 k) (q n0) =
        star (userChannelVec alg1WitnessNet 0 0 n0 k i0) := by
      rw [PiLp.inner_apply]
      have hsum : (∑ m : Fin alg1WitnessNet.numAntennas,
          inner ℂ (userChannelVec alg1WitnessNet 0 0 n0 k m) (q n0 m)) =
          inner ℂ (userChannelVec alg1WitnessNet 0 0 n0 k i0) (q n0 i0) := by
        refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
          (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
        simp [q, e0, hm]
      rw [hsum]; simp [q, e0]
    have hd_pos : 0 < distUser alg1WitnessNet 0 0 n0 k := by
      refine distUser_pos alg1WitnessNet 0 0 n0 k ?_
      fin_cases k <;> simp [alg1WitnessNet]
    have hpl_pos : 0 < pathLossUser alg1WitnessNet 0 0 n0 k :=
      pathLossUser_pos alg1WitnessNet 0 0 n0 k hd_pos
    let ang : ℝ := 2 * Real.pi * ((i0 : ℕ) : ℝ) * alg1WitnessNet.antennaSpacing /
      alg1WitnessNet.wavelength * Real.cos (aodUser alg1WitnessNet 0 0 n0 k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hM : (alg1WitnessNet.numAntennas : ℝ) = 16 := by norm_num [alg1WitnessNet]
    have hentry : ‖userChannelVec alg1WitnessNet 0 0 n0 k i0‖ =
        Real.sqrt (16 * pathLossUser alg1WitnessNet 0 0 n0 k) * (1 / Real.sqrt 16) := by
      change ‖((Real.sqrt ((alg1WitnessNet.numAntennas : ℝ) *
        pathLossUser alg1WitnessNet 0 0 n0 k) : ℝ) : ℂ) *
        (((1 / Real.sqrt (alg1WitnessNet.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ang : ℂ)))‖ = _
      rw [hM, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_star, hentry, mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) hpl_pos.le), one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hd_pos : ∀ k : Fin 2, 0 < distUser alg1WitnessNet 0 0 n0 k := fun k ↦
    distUser_pos alg1WitnessNet 0 0 n0 k (by fin_cases k <;> simp [alg1WitnessNet])
  have hdist0 : distUser alg1WitnessNet 0 0 n0 0 ^ 2 = 1 := by
    rw [distUser_sq_eq]; change (0 - (0 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 1; norm_num
  have hdist1 : distUser alg1WitnessNet 0 0 n0 1 ^ 2 = 2 := by
    rw [distUser_sq_eq]; change (0 - (1 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 2; norm_num
  have hg0 : beamformedGain alg1WitnessNet 0 0 q n0 0 = 1 := by
    rw [hgain_eq 0, pathLossUser_apply]
    have hexp : alg1WitnessNet.pathLossExp = 2 := rfl
    have href : alg1WitnessNet.refPathLoss = 1 := rfl
    rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 0).le,
      Real.rpow_natCast, hdist0]
    norm_num
  have hg1 : beamformedGain alg1WitnessNet 0 0 q n0 1 = 1 / 2 := by
    rw [hgain_eq 1, pathLossUser_apply]
    have hexp : alg1WitnessNet.pathLossExp = 2 := rfl
    have href : alg1WitnessNet.refPathLoss = 1 := rfl
    rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 1).le,
      Real.rpow_natCast, hdist1]
    norm_num
  exact ⟨hq_norm, hwpt, hPs, hg0, hg1⟩

/-- Non-degenerate intended-domain witness for Section III-A: on a concrete 1-pair, 16-antenna
network `alg1WitnessNet` at $(x_0, y_0, \tau) = (0, 0, 1/2)$ with unit-norm precoder
$\mathbf{q}_n = \mathbf{e}_0$ and strategy box $[1/4, 1/2] \times [8, 9]$, **every** profile
in the box extends to a $\mathbf{P1}$-feasible allocation satisfying `C1`–`C8`, while simultaneously
satisfying $|h_{0,1}| < |h_{0,0}|$, Theorem 1 strict concavity for both CC and CE users, Theorem 2
supermodularity, and Property 1 / Algorithm 1 monotone convergence to the least pure Nash
equilibrium. -/
theorem exists_supermodular_intraPair_feasible_witness :
    ∃ (net : NomaNetwork) (τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (n : Fin net.numPairs) (pMin pMax : Fin 2 → ℝ),
      0 < τ ∧ τ < net.cycleTime ∧
      (∀ m, ‖q m‖ = 1) ∧
      0 < beamformedGain net 0 0 q n 1 ∧
      beamformedGain net 0 0 q n 1 < beamformedGain net 0 0 q n 0 ∧
      (∀ k, 0 ≤ pMin k ∧ pMin k < pMax k) ∧
      (∀ pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
        ∃ p α, p n = pPair 0 + pPair 1 ∧ α n 0 * p n = pPair 0 ∧ α n 1 * p n = pPair 1 ∧
          IsFeasibleP1 net 0 0 τ wPU q p α) ∧
      (∀ pPair : Fin 2 → ℝ,
        StrictConcaveOn ℝ (Set.Icc 0 (pMax 0))
          (fun x ↦ intraPairUtility net 0 0 τ wPU q (1 / 20) n 0
            (Function.update pPair 0 x))) ∧
      (∀ pPair : Fin 2 → ℝ, 0 ≤ pPair 0 →
        StrictConcaveOn ℝ (Set.Icc 0 (pMax 1))
          (fun y ↦ intraPairUtility net 0 0 τ wPU q (1 / 20) n 1
            (Function.update pPair 1 y))) ∧
      GameTheory.IsSupermodularGameOn (intraPairBox pMin pMax)
        (intraPairUtility net 0 0 τ wPU q (1 / 20) n) ∧
      Monotone (algorithm1Seq net 0 0 τ (1 / 20) wPU q n pMin pMax) ∧
      ∃ pLeast ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
        GameTheory.IsNashEquilibriumOn (intraPairBox pMin pMax)
          (intraPairUtility net 0 0 τ wPU q (1 / 20) n) pLeast ∧
        Filter.Tendsto (algorithm1Seq net 0 0 τ (1 / 20) wPU q n pMin pMax)
          Filter.atTop (𝓝 pLeast) := by
  let net := alg1WitnessNet
  have hN_nat : net.numPairs = 1 := rfl
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  let e0 : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 fun m : Fin net.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
  let wPU := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net 0 0)
  let q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) := fun _ ↦ e0
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  let pMin : Fin 2 → ℝ := ![1 / 4, 8]
  let pMax : Fin 2 → ℝ := ![1 / 2, 9]
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  obtain ⟨hq_norm, hwpt, hPs, hg0, hg1⟩ := alg1WitnessNet_props
  have htau0 : 0 ≤ (1 : ℝ) / 2 := by norm_num
  have htau_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have htauT : (1 : ℝ) / 2 < net.cycleTime := by change (1 : ℝ) / 2 < 1; norm_num
  have hbox_lt : ∀ k : Fin 2, 0 ≤ pMin k ∧ pMin k < pMax k := by
    intro k; fin_cases k <;> simp [pMin, pMax] <;> norm_num
  have hbox_feas : ∀ pPair ∈ (Set.univ : Set (Fin 2)).pi (intraPairBox pMin pMax),
      ∃ p α, p n0 = pPair 0 + pPair 1 ∧ α n0 0 * p n0 = pPair 0 ∧ α n0 1 * p n0 = pPair 1 ∧
        IsFeasibleP1 net 0 0 (1 / 2) wPU q p α := by
    intro pPair hpPair
    have hp0_b : 1 / 4 ≤ pPair 0 ∧ pPair 0 ≤ 1 / 2 := by simpa [pMin, pMax] using hpPair 0 trivial
    have hp1_b : 8 ≤ pPair 1 ∧ pPair 1 ≤ 9 := by simpa [pMin, pMax] using hpPair 1 trivial
    have hp01_pos : 0 < pPair 0 + pPair 1 := by linarith
    let p : Fin net.numPairs → ℝ := fun _ ↦ pPair 0 + pPair 1
    let α : Fin net.numPairs → Fin 2 → ℝ :=
      fun _ k ↦ if k = 0 then pPair 0 / (pPair 0 + pPair 1) else pPair 1 / (pPair 0 + pPair 1)
    have hap0 : α n0 0 * p n0 = pPair 0 := by
      change pPair 0 / (pPair 0 + pPair 1) * (pPair 0 + pPair 1) = pPair 0; field_simp
    have hap1 : α n0 1 * p n0 = pPair 1 := by
      change pPair 1 / (pPair 0 + pPair 1) * (pPair 0 + pPair 1) = pPair 1; field_simp
    have hsum1 : ∀ f : Fin net.numPairs → ℝ, ∑ n : Fin net.numPairs, f n = f n0 := fun f ↦
      Finset.sum_eq_single n0 (fun m _ hm ↦ absurd (hn_eq m) hm)
        (fun h0 ↦ absurd (Finset.mem_univ n0) h0)
    refine ⟨p, α, rfl, hap0, hap1, ?_⟩
    refine ⟨fun _ ↦ hp01_pos.le, ?_, ⟨htau0, htauT⟩, fun n ↦ ?_, fun n ↦ ?_,
      ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
      ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
      fun _ k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
    · rw [hsum1, hwpt]; change pPair 0 + pPair 1 ≤ 12; linarith
    · rw [hn_eq n, userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hap0, hg0]; linarith
    · rw [hn_eq n, userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hap1, hap0, hg1]
      have hden : 0 < 1 + pPair 0 * (1 / 2 : ℝ) := by linarith [hp0_b.1]
      rw [le_div_iff₀ hden]; linarith
    · fin_cases k
      · change 0 ≤ pPair 0 / (pPair 0 + pPair 1); exact div_nonneg (by linarith) hp01_pos.le
      · change 0 ≤ pPair 1 / (pPair 0 + pPair 1); exact div_nonneg (by linarith) hp01_pos.le
    · change pPair 0 / (pPair 0 + pPair 1) + pPair 1 / (pPair 0 + pPair 1) = 1; field_simp
    · change pPair 0 / (pPair 0 + pPair 1) ≤ pPair 1 / (pPair 0 + pPair 1)
      exact div_le_div_of_nonneg_right (by linarith) hp01_pos.le
    · rw [hsum1, hq_norm n0, one_pow, mul_one]; change pPair 0 + pPair 1 ≤ 12; linarith
  have hcube : ∀ k : Fin 2, beamformedGain net 0 0 q n0 k * pMax k ^ 3 ≤
      systemCircuitPower net 0 0 (1 / 2) wPU ^ 2 := by
    intro k
    fin_cases k
    · change beamformedGain net 0 0 q n0 0 * (1 / 2 : ℝ) ^ 3 ≤ _
      rw [hg0, hPs]; norm_num
    · change beamformedGain net 0 0 q n0 1 * (9 : ℝ) ^ 3 ≤ _
      rw [hg1, hPs]; norm_num
  have hsm_thresh : Real.sqrt (systemCircuitPower net 0 0 (1 / 2) wPU *
      (beamformedGain net 0 0 q n0 1 * pMax 0 + 1) /
      beamformedGain net 0 0 q n0 1) ≤ pMin 1 := by
    change Real.sqrt (systemCircuitPower net 0 0 (1 / 2) wPU *
      (beamformedGain net 0 0 q n0 1 * (1 / 2) + 1) /
      beamformedGain net 0 0 q n0 1) ≤ 8
    rw [hPs, hg1]
    have hsq : ((20 : ℝ) * (1 / 2 * (1 / 2) + 1) / (1 / 2)) ≤ 8 ^ 2 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] using Real.sqrt_le_sqrt hsq
  have hconc0 : ∀ pPair : Fin 2 → ℝ, StrictConcaveOn ℝ (Set.Icc 0 (pMax 0))
      (fun x ↦ intraPairUtility net 0 0 (1 / 2) wPU q (1 / 20) n0 0
        (Function.update pPair 0 x)) := fun pPair ↦
    strictConcaveOn_intraPairUtility_zero net 0 0 (1 / 2) wPU q (1 / 20)
      (pMax 0) n0 pPair htau0 htauT (by rw [hg0]; norm_num) (hcube 0)
  have hconc1 : ∀ pPair : Fin 2 → ℝ, 0 ≤ pPair 0 → StrictConcaveOn ℝ (Set.Icc 0 (pMax 1))
      (fun y ↦ intraPairUtility net 0 0 (1 / 2) wPU q (1 / 20) n0 1
        (Function.update pPair 1 y)) := fun pPair hp0 ↦
    strictConcaveOn_intraPairUtility_one net 0 0 (1 / 2) wPU q (1 / 20)
      (pMax 1) n0 pPair htau0 htauT hp0 (by rw [hg1]; norm_num) (hcube 1)
  have hgame := isSupermodularGameOn_intraPair_of_le net 0 0 (1 / 2) (1 / 20)
    wPU q n0 pMin pMax htau0 htauT (by rw [hg1]; norm_num) (hbox_lt 0).1 hsm_thresh
  have hgain_pos : ∀ k : Fin 2, 0 < beamformedGain net 0 0 q n0 k := fun k ↦ by
    fin_cases k
    · change 0 < beamformedGain net 0 0 q n0 0; rw [hg0]; norm_num
    · change 0 < beamformedGain net 0 0 q n0 1; rw [hg1]; norm_num
  obtain ⟨hmono, pLeast, hpLeast_mem, hpLeast_ne, _, htend⟩ :=
    tendsto_algorithm1_intraPair net 0 0 (1 / 2) (1 / 20) wPU q n0 pMin pMax
      htau0 htauT (fun k ↦ (hbox_lt k).1) (fun k ↦ (hbox_lt k).2.le) hgain_pos hcube hsm_thresh
  exact ⟨net, 1 / 2, wPU, q, n0, pMin, pMax, htau_pos, htauT, hq_norm,
    by rw [hg1]; norm_num, by rw [hg0, hg1]; norm_num, hbox_lt, hbox_feas,
    hconc0, hconc1, hgame, hmono, pLeast, hpLeast_mem, hpLeast_ne, htend⟩

/-- **Errata Counterexample for Algorithm 1 (`ll. 587–637`)**:
1. On `tableNomaNetwork` at a $\mathbf{P1}$-feasible allocation $(p, \alpha)$ with $\tau = 1/2$ and
   $p_{0} = 5$, Algorithm 1's midpoint initialization $p_{0,1}[0] = p_0^{\max} / 2 = 25$ (and
   in fact any $p_{0,1} \ge 0$) makes the coupled CE strategy space $\mathcal{P}_{0,2}$ empty.
2. On `alg1WitnessNet` at a $\mathbf{P1}$-feasible allocation with $p_0 = 12$, the coupled
   feasible set $\{(p_{0,0}, p_{0,1}) \ge 0 : p_{0,0} + p_{0,1} \le p_0, \;
   \mathrm{algorithm1LowerBound1}(p_{0,0}) \le p_{0,1}\}$ is nonempty yet fails sublattice closure
   in $\mathbb{R}^2$. -/
theorem exists_alg1_coupled_set_empty_and_not_sublattice :
    (∃ (wPU₁ : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q₁ : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (n₁ : Fin tableNomaNetwork.numPairs)
      (p₁ : Fin tableNomaNetwork.numPairs → ℝ)
      (α₁ : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 tableNomaNetwork 0 0 (1 / 2) wPU₁ q₁ p₁ α₁ ∧
      let p₀Init : ℝ := tableNomaNetwork.perAntennaMaxPower / 2
      {y : ℝ | 0 ≤ y ∧ p₀Init + y ≤ p₁ n₁ ∧
        algorithm1LowerBound1 tableNomaNetwork 0 0 (1 / 2) wPU₁ q₁ n₁ p₀Init ≤ y} = ∅ ∧
      ∀ p₀ : ℝ, 0 ≤ p₀ →
        {y : ℝ | 0 ≤ y ∧ p₀ + y ≤ p₁ n₁ ∧
          algorithm1LowerBound1 tableNomaNetwork 0 0 (1 / 2) wPU₁ q₁ n₁ p₀ ≤ y} = ∅) ∧
    (∃ (net₂ : NomaNetwork)
      (wPU₂ : EuclideanSpace ℂ (Fin net₂.numAntennas))
      (q₂ : Fin net₂.numPairs → EuclideanSpace ℂ (Fin net₂.numAntennas))
      (n₂ : Fin net₂.numPairs)
      (p₂ : Fin net₂.numPairs → ℝ)
      (α₂ : Fin net₂.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 net₂ 0 0 (1 / 2) wPU₂ q₂ p₂ α₂ ∧
      let coupledSet : Set (Fin 2 → ℝ) :=
        {pPair | (∀ k, 0 ≤ pPair k) ∧ pPair 0 + pPair 1 ≤ p₂ n₂ ∧
          algorithm1LowerBound1 net₂ 0 0 (1 / 2) wPU₂ q₂ n₂ (pPair 0) ≤ pPair 1}
      (![(1 : ℝ) / 4, 47 / 4] ∈ coupledSet) ∧
      (![(1 : ℝ) / 2, 23 / 2] ∈ coupledSet) ∧
      ¬ GameTheory.IsSublatticeOn coupledSet) := by
  refine ⟨?_, ?_⟩
  · let i0 : Fin tableNomaNetwork.numAntennas := ⟨0, tableNomaNetwork.numAntennas_pos⟩
    let e0 : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
      WithLp.toLp 2 fun m : Fin tableNomaNetwork.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
    let wPU₁ := ulaSteeringVec tableNomaNetwork.numAntennas tableNomaNetwork.antennaSpacing
      tableNomaNetwork.wavelength (aodPB tableNomaNetwork 0 0)
    let q₁ : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
      fun _ ↦ e0
    let n₁ : Fin tableNomaNetwork.numPairs := ⟨0, tableNomaNetwork.numPairs_pos⟩
    let p₁ : Fin tableNomaNetwork.numPairs → ℝ := fun _ ↦ 5
    let α₁ : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    obtain ⟨hq_norm, hd_pos, hgain_eq, hsq1, hg1_pos, _, hg_all, _, hPT_ge, hPs_ge⟩ :=
      tableNomaNetwork_all_gain_props
    have htau0 : 0 ≤ (1 : ℝ) / 2 := by norm_num
    have htauT : (1 : ℝ) / 2 < tableNomaNetwork.cycleTime := by simp; norm_num
    have hsum_p : ∑ m : Fin tableNomaNetwork.numPairs, p₁ m = 50 := by
      simp only [p₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN : (tableNomaNetwork.numPairs : ℝ) = 10 := by
        rw [tableNomaNetwork_numPairs]; norm_num
      rw [hN]; norm_num
    have hfeas₁ : IsFeasibleP1 tableNomaNetwork 0 0 (1 / 2) wPU₁ q₁ p₁ α₁ := by
      refine ⟨fun _ ↦ by norm_num, ?_, ⟨htau0, htauT⟩, fun m ↦ ?_, fun m ↦ ?_,
        by simp, by simp, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
      · rw [hsum_p]; linarith
      · rw [userRate_apply]
        have hB : tableNomaNetwork.bandwidth = 1 := rfl
        have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
        rw [hB, hmin, one_mul]
        refine logb_two_ge_tenth_of_ge ?_
        rw [ccSnr_apply, ← beamformedGain_apply]
        have hm5 : p₁ m = 5 := rfl
        have ha0 : α₁ m 0 = 1 / 2 := rfl
        rw [hm5, ha0]; linarith [hg_all m 0]
      · rw [userRate_apply]
        have hB : tableNomaNetwork.bandwidth = 1 := rfl
        have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
        rw [hB, hmin, one_mul]
        refine logb_two_ge_tenth_of_ge ?_
        rw [ceSinr_apply, ← beamformedGain_apply]
        have hm5 : p₁ m = 5 := rfl
        have ha0 : α₁ m 0 = 1 / 2 := rfl
        rw [hm5, ha0]
        set g := beamformedGain tableNomaNetwork 0 0 q₁ m 1
        have hg_ge : (9 : ℝ) / 290 ≤ g := hg_all m 1
        have hden : 0 < 1 + (1 / 2 : ℝ) * 5 * g := by positivity
        rw [le_div_iff₀ hden]; linarith
      · have hq₁ : ∀ m, ‖q₁ m‖ = 1 := hq_norm
        have hP50 : tableNomaNetwork.perAntennaMaxPower = 50 := rfl
        simpa only [hq₁, one_pow, mul_one, hsum_p, hP50] using (le_rfl : (50 : ℝ) ≤ 50)
    have hg1_le : beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1 ≤ 3 / 50 := by
      rw [hgain_eq n₁ 1, pathLossUser_apply]
      have hd1_ge : (30 : ℝ) ≤ distUser tableNomaNetwork 0 0 n₁ 1 := by nlinarith [hd_pos n₁ 1]
      have hrpow1 : distUser tableNomaNetwork 0 0 n₁ 1 ^ (-(21 / 20 : ℝ)) ≤
          (30 : ℝ) ^ (-(21 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hd1_ge (by norm_num)
      have hrpow2 : (30 : ℝ) ^ (-(21 / 20 : ℝ)) ≤ (30 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h30 : (30 : ℝ) ^ (-(1 : ℝ)) = 1 / 30 := by norm_num
      have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
      have hexp : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
      rw [href, hexp]; linarith
    have hempty_all : ∀ p₀ : ℝ, 0 ≤ p₀ →
        {y : ℝ | 0 ≤ y ∧ p₀ + y ≤ p₁ n₁ ∧
          algorithm1LowerBound1 tableNomaNetwork 0 0 (1 / 2) wPU₁ q₁ n₁ p₀ ≤ y} = ∅ := by
      intro p₀ hp₀
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy0 hsum hlb
      rw [algorithm1LowerBound1_apply] at hlb
      have hy5 : y ≤ 5 := by have : p₁ n₁ = 5 := rfl; linarith
      have hsq_lt : (5 : ℝ) ^ 2 < systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU₁ *
          (p₀ * beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1 + 1) /
          beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1 := by
        rw [lt_div_iff₀ hg1_pos]
        have hnn : 0 ≤ p₀ * beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1 := by positivity
        nlinarith [hg1_pos, hg1_le, hPs_ge]
      have h5_lt : (5 : ℝ) < Real.sqrt (systemCircuitPower tableNomaNetwork 0 0 (1 / 2) wPU₁ *
          (p₀ * beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1 + 1) /
          beamformedGain tableNomaNetwork 0 0 q₁ n₁ 1) := by
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
          Real.sqrt_lt_sqrt (by norm_num) hsq_lt
      linarith
    refine ⟨wPU₁, q₁, n₁, p₁, α₁, hfeas₁, ?_, hempty_all⟩
    exact hempty_all _ (by simp; norm_num)
  · let net₂ := alg1WitnessNet
    have hN_nat : net₂.numPairs = 1 := rfl
    let i0 : Fin net₂.numAntennas := ⟨0, net₂.numAntennas_pos⟩
    let e0 : EuclideanSpace ℂ (Fin net₂.numAntennas) :=
      WithLp.toLp 2 fun m : Fin net₂.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
    let wPU₂ := ulaSteeringVec net₂.numAntennas net₂.antennaSpacing net₂.wavelength
      (aodPB net₂ 0 0)
    let q₂ : Fin net₂.numPairs → EuclideanSpace ℂ (Fin net₂.numAntennas) := fun _ ↦ e0
    let n₂ : Fin net₂.numPairs := ⟨0, net₂.numPairs_pos⟩
    let p₂ : Fin net₂.numPairs → ℝ := fun _ ↦ 12
    let α₂ : Fin net₂.numPairs → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 / 24 else 23 / 24
    have hn_eq : ∀ n : Fin net₂.numPairs, n = n₂ :=
      fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
    obtain ⟨hq_norm, hwpt, hPs, hg0, hg1⟩ := alg1WitnessNet_props
    have hsum1 : ∀ f : Fin net₂.numPairs → ℝ, ∑ n : Fin net₂.numPairs, f n = f n₂ := fun f ↦
      Finset.sum_eq_single n₂ (fun m _ hm ↦ absurd (hn_eq m) hm)
        (fun h0 ↦ absurd (Finset.mem_univ n₂) h0)
    have hfeas₂ : IsFeasibleP1 net₂ 0 0 (1 / 2) wPU₂ q₂ p₂ α₂ := by
      refine ⟨fun _ ↦ by norm_num, ?_, ⟨by norm_num, by change (1 : ℝ) / 2 < 1; norm_num⟩,
        fun n ↦ ?_, fun n ↦ ?_,
        ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
        ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
        fun _ k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
      · calc ∑ n : Fin net₂.numPairs, p₂ n = p₂ n₂ := hsum1 p₂
          _ = 12 := rfl
          _ ≤ 12 := le_rfl
          _ = wptHarvestedPower net₂ 0 0 (1 / 2) wPU₂ := hwpt.symm
      · rw [hn_eq n, userRate_apply]
        have hB : net₂.bandwidth = 1 := rfl
        have hmin : net₂.minRate = 1 / 10 := rfl
        rw [hB, hmin, one_mul]
        refine logb_two_ge_tenth_of_ge ?_
        rw [ccSnr_apply, ← beamformedGain_apply, hg0]
        change (718 : ℝ) / 10000 ≤ (1 / 24) * 12 * 1
        norm_num
      · rw [hn_eq n, userRate_apply]
        have hB : net₂.bandwidth = 1 := rfl
        have hmin : net₂.minRate = 1 / 10 := rfl
        rw [hB, hmin, one_mul]
        refine logb_two_ge_tenth_of_ge ?_
        rw [ceSinr_apply, ← beamformedGain_apply, hg1]
        change (718 : ℝ) / 10000 ≤ (23 / 24 * 12 * (1 / 2)) / (1 + 1 / 24 * 12 * (1 / 2))
        norm_num
      · fin_cases k
        · change (0 : ℝ) ≤ 1 / 24; norm_num
        · change (0 : ℝ) ≤ 23 / 24; norm_num
      · change (1 : ℝ) / 24 + 23 / 24 = 1; norm_num
      · change (1 : ℝ) / 24 ≤ 23 / 24; norm_num
      · have hq₂ : ‖q₂ n₂‖ = 1 := hq_norm n₂
        calc ∑ n : Fin net₂.numPairs, p₂ n * ‖q₂ n‖ ^ 2 = p₂ n₂ * ‖q₂ n₂‖ ^ 2 := hsum1 _
          _ = 12 := by rw [hq₂]; change (12 : ℝ) * 1 ^ 2 = 12; norm_num
          _ ≤ net₂.perAntennaMaxPower := le_rfl
    have ha : ![(1 : ℝ) / 4, 47 / 4] ∈
        {pPair : Fin 2 → ℝ | (∀ k, 0 ≤ pPair k) ∧ pPair 0 + pPair 1 ≤ p₂ n₂ ∧
          algorithm1LowerBound1 net₂ 0 0 (1 / 2) wPU₂ q₂ n₂ (pPair 0) ≤ pPair 1} := by
      refine ⟨fun k ↦ by fin_cases k <;> norm_num,
        by change (1 : ℝ) / 4 + 47 / 4 ≤ 12; norm_num, ?_⟩
      rw [algorithm1LowerBound1_apply, hPs, hg1]
      have hsq : (20 : ℝ) * ((1 / 4 : ℝ) * (1 / 2) + 1) / (1 / 2) ≤ (47 / 4 : ℝ) ^ 2 := by
        norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 4)] using Real.sqrt_le_sqrt hsq
    have hb : ![(1 : ℝ) / 2, 23 / 2] ∈
        {pPair : Fin 2 → ℝ | (∀ k, 0 ≤ pPair k) ∧ pPair 0 + pPair 1 ≤ p₂ n₂ ∧
          algorithm1LowerBound1 net₂ 0 0 (1 / 2) wPU₂ q₂ n₂ (pPair 0) ≤ pPair 1} := by
      refine ⟨fun k ↦ by fin_cases k <;> norm_num,
        by change (1 : ℝ) / 2 + 23 / 2 ≤ 12; norm_num, ?_⟩
      rw [algorithm1LowerBound1_apply, hPs, hg1]
      have hsq : (20 : ℝ) * ((1 / 2 : ℝ) * (1 / 2) + 1) / (1 / 2) ≤ (23 / 2 : ℝ) ^ 2 := by
        norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 2)] using Real.sqrt_le_sqrt hsq
    refine ⟨net₂, wPU₂, q₂, n₂, p₂, α₂, hfeas₂, ha, hb, fun hsub ↦ ?_⟩
    have hsup := hsub.sup_mem ha hb
    have hsum := hsup.2.1
    have h0 : (![(1 : ℝ) / 4, 47 / 4] ⊔ ![(1 : ℝ) / 2, 23 / 2]) 0 = 1 / 2 := by
      simp only [Pi.sup_apply, Matrix.cons_val_zero]; norm_num
    have h1 : (![(1 : ℝ) / 4, 47 / 4] ⊔ ![(1 : ℝ) / 2, 23 / 2]) 1 = 47 / 4 := by
      simp only [Pi.sup_apply, Matrix.cons_val_one]; norm_num
    rw [h0, h1] at hsum
    have hp12 : p₂ n₂ = 12 := rfl
    linarith

end Property1AndAlgorithm1

end Papers.arxiv_2204_09350

end
