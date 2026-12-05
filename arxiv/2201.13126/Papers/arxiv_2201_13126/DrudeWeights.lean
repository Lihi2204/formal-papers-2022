module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_13126.DressingDerivatives
public import Papers.arxiv_2201_13126.TransferMatrix

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# TBA Second Cumulant and Drude Weights

Formalizes the Thermodynamic Bethe Ansatz (TBA) formulas for the second cumulant $c_2$ and the
capacity-$l$ Drude weights $D^{(l)}$ in the single-temperature i.i.d. box-ball system
(`arXiv:2201.13126`).

## Main declarations

- `BoxBallSystem.corrSpeciesWeight`, `BoxBallSystem.hasSum_corrSpeciesWeight_tail`,
  `BoxBallSystem.solitonWeightW`, `BoxBallSystem.drudePolyA`,
  `BoxBallSystem.sum_Ico_solitonWeightW`, `BoxBallSystem.hasSum_solitonWeightW`,
  `BoxBallSystem.tsum_solitonWeightW_eq_density_mul_one_sub`: species weight
  $\rho_i\sigma_i(\rho_i+\sigma_i)$, exact tail sum, velocity-weighted factor $W_i$, finite-sum
  numerator $A_l(z)$, and density-correlation sum rule $\sum_{i \ge 1} W_i = p(1 - p) =
  z / (1 + z)^2$.
- `BoxBallSystem.c2TBA`, `BoxBallSystem.ballDensityPseudoPerturb1T`,
  `BoxBallSystem.ballCurrentPseudoPerturb1T`, `BoxBallSystem.etaPseudoPerturb1T`,
  `BoxBallSystem.etaInfPseudoPerturb1T`, `BoxBallSystem.c2TBA_eq_hydro_proj`,
  `BoxBallSystem.hasSum_c2TBA`, `BoxBallSystem.c2TBA_eq_secondCumulantTM`: TBA second cumulant,
  hydrodynamic projection over pseudoenergy fluctuations, and agreement with the transfer-matrix
  cumulant $c_2^{(l)}(z)$.
- `BoxBallSystem.drudeWeight1T`, `BoxBallSystem.drudeWeight1T_eq_hydro_proj`,
  `BoxBallSystem.densityCorr_eq_hydro_proj`, `BoxBallSystem.drudeWeight1T_one`,
  `BoxBallSystem.drudeWeight1T_eq_sum_Ico`, `BoxBallSystem.drudeWeight1T_eq_factor_mul_sum_Ico`,
  `BoxBallSystem.drudeWeight1T_two`, `BoxBallSystem.drudeWeight1T_three`,
  `BoxBallSystem.drudeWeight1T_four`, `BoxBallSystem.drudeWeight1T_five`,
  `BoxBallSystem.drudeWeight1T_table3_checks`: Drude weight $D^{(l)}(z)$, hydrodynamic projection,
  $D^{(1)} = z / (1 + z)^2$, finite-sum reductions, explicit rational formulas for
  $D^{(2)}, \dots, D^{(5)}$, and Table 3 rational evaluations at $p = 0.2, 0.4$ for $l = 2, 5, 10$.
- `BoxBallSystem.drudeWeight1T_sub_isBigO_cube`, `BoxBallSystem.tendsto_drudeWeight1T_low_density`,
  `BoxBallSystem.tendsto_drudeWeight1T_nhdsLT_one`: low-density expansion
  $D^{(l)} = p + 11p^2 + O(p^3)$ ($l \ge 2$) and half-filled limit
  $\lim_{z \to 1^-} D^{(l)}(z) = (l(l + 2)/6)^2$ ($l \ge 1$).

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.2.3 (, , lines 393--485): hydrodynamic projection and
  TBA series for $c_2$, matching .
- Sec. 2.3 (, , , , ,
  , , , , lines 487--608,
  1142--1163): Drude weights $D^{(l)}$, explicit $D^{(2..5)}$, finite-sum formulas, Table 3 values,
  low-density asymptotics, and half-filled limit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Asymptotics Filter Finset
open scoped Topology

private lemma one_add_pos {z : ℝ} (hz0 : 0 ≤ z) : 0 < 1 + z := by linarith
private lemma one_sub_pos {z : ℝ} (hz1 : z < 1) : 0 < 1 - z := by linarith
private lemma one_add_pow_pos {z : ℝ} (hz0 : 0 ≤ z) (n : ℕ) : 0 < 1 + z ^ n := by
  linarith [pow_nonneg hz0 n]
private lemma one_sub_pow_succ_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    0 < 1 - z ^ (n + 1) := sub_pos.2 (pow_lt_one₀ hz0 hz1 (Nat.succ_ne_zero n))

private lemma hasSum_of_eq_of_ge {f g : ℕ → ℝ} {B : ℝ} (hg : HasSum g B) (N : ℕ)
    (heq : ∀ k, N ≤ k → f k = g k) :
    HasSum f ((∑ k ∈ Finset.range N, f k) + (B - ∑ k ∈ Finset.range N, g k)) := by
  have hd : HasSum (fun k ↦ if k < N then f k - g k else 0)
      (∑ k ∈ Finset.range N, (f k - g k)) := by
    rw [show (∑ k ∈ Finset.range N, (f k - g k)) =
        ∑ k ∈ Finset.range N, (if k < N then f k - g k else 0) from
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hnk : ¬ k < N := by simpa [Finset.mem_range] using hk
      simp [hnk]
  have hsum := hg.add hd
  rw [Finset.sum_sub_distrib,
    show B + ((∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, g k) =
      (∑ k ∈ Finset.range N, f k) + (B - ∑ k ∈ Finset.range N, g k) by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  by_cases hk : k < N
  · simp [hk]
  · simp [hk, heq k (Nat.le_of_not_lt hk)]

private lemma sum_range_succ_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ i ∈ Finset.Ico 1 (m + 1), f i := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]

/-! ### 1. Soliton Variance Weights, Finite Sum `A_l`, and Density Correlation -/

/-- Single-species TBA fluctuation weight
$\rho_k(z)\sigma_k(z)(\rho_k(z) + \sigma_k(z))$. -/
noncomputable def corrSpeciesWeight (z : ℝ) (k : ℕ) : ℝ :=
  rho1T z k * sigma1T z k * (rho1T z k + sigma1T z k)

/-- Definitional equality for `BoxBallSystem.corrSpeciesWeight`. -/
lemma corrSpeciesWeight_def (z : ℝ) (k : ℕ) :
    corrSpeciesWeight z k = rho1T z k * sigma1T z k * (rho1T z k + sigma1T z k) := by rfl

@[simp, grind =] lemma corrSpeciesWeight_zero (z : ℝ) : corrSpeciesWeight z 0 = 0 := by
  simp [corrSpeciesWeight_def]

@[simp, grind =] lemma corrSpeciesWeight_zero_fugacity (k : ℕ) : corrSpeciesWeight 0 k = 0 := by
  simp [corrSpeciesWeight_def]

/-- Nonnegativity $\rho_k(z)\sigma_k(z)(\rho_k(z)+\sigma_k(z)) \ge 0$ for $0 \le z < 1$. -/
theorem corrSpeciesWeight_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    0 ≤ corrSpeciesWeight z k := by
  rw [corrSpeciesWeight_def]
  have hr := rho1T_nonneg hz0 hz1 k; have hs := (sigma1T_pos hz0 hz1 k).le; positivity

/-- Explicit rational formula for $\rho_{k+1}(z)\sigma_{k+1}(z)(\rho_{k+1}(z)+\sigma_{k+1}(z))$
for $0 \le z < 1$. -/
theorem corrSpeciesWeight_succ_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    corrSpeciesWeight z (k + 1) =
      z ^ (k + 1) * (1 - z) ^ 5 * (1 + z ^ (k + 2)) ^ 3 /
        ((1 + z) ^ 3 * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2) := by
  rw [corrSpeciesWeight_def, rho1T_def, sigma1T_def]
  have h1pz := (one_add_pos hz0).ne'
  have h1z1 := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have h1z2 := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 (k + 2)).ne'
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at *
  field_simp [h1pz, h1z1, h1z2, h1z3]
  simp only [pow_add, pow_one]
  ring

private noncomputable def corrSpeciesTail (z : ℝ) (r : ℕ) : ℝ :=
  z ^ r * (1 - z) ^ 4 * (1 + z ^ (2 * r + 1)) /
    ((1 + z) ^ 3 * (1 - z ^ r) ^ 2 * (1 - z ^ (r + 1)) ^ 2)

private lemma corrSpeciesWeight_eq_tail_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    corrSpeciesWeight z (k + 1) = corrSpeciesTail z (k + 1) - corrSpeciesTail z (k + 2) := by
  rw [corrSpeciesWeight_succ_eq hz0 hz1 k, corrSpeciesTail, corrSpeciesTail]
  have h1pz := (one_add_pos hz0).ne'
  have h1z1 := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have h1z2 := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 (k + 2)).ne'
  rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega] at *
  field_simp [h1pz, h1z1, h1z2, h1z3]
  rw [show 2 * (k + 1) + 1 = k * 2 + 3 by omega, show 2 * (k + 2) + 1 = k * 2 + 5 by omega]
  simp only [pow_add, pow_one, pow_mul]
  ring

/-- Exact tail evaluation $\sum_{n=0}^\infty \rho_{r+n}\sigma_{r+n}(\rho_{r+n}+\sigma_{r+n}) =
\frac{z^r(1-z)^4(1+z^{2r+1})}{(1+z)^3(1-z^r)^2(1-z^{r+1})^2}$ for $r \ge 1$ and $0 \le z < 1$. -/
theorem hasSum_corrSpeciesWeight_tail {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ corrSpeciesWeight z (r + n))
      (z ^ r * (1 - z) ^ 4 * (1 + z ^ (2 * r + 1)) /
        ((1 + z) ^ 3 * (1 - z ^ r) ^ 2 * (1 - z ^ (r + 1)) ^ 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ corrSpeciesWeight_nonneg hz0 hz1 (r + n)]
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, corrSpeciesWeight z (r + n) =
      corrSpeciesTail z r - corrSpeciesTail z (r + N) := fun N ↦ by
    have hc : ∑ n ∈ Finset.range N, corrSpeciesWeight z (r + n) =
        ∑ n ∈ Finset.range N, (corrSpeciesTail z (r + n) - corrSpeciesTail z (r + (n + 1))) :=
      Finset.sum_congr rfl fun n _ ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        simpa only [Nat.succ_add, Nat.add_succ] using corrSpeciesWeight_eq_tail_sub hz0 hz1 (m + n)
    rw [hc, Finset.sum_range_sub' (fun n ↦ corrSpeciesTail z (r + n)) N, Nat.add_zero]
  have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1
  have hp1 := hp0.comp (tendsto_add_atTop_nat r)
  have hp2 := hp0.comp (tendsto_add_atTop_nat (r + 1))
  have hp2r : Tendsto (fun N : ℕ ↦ z ^ (2 * (r + N) + 1)) atTop (𝓝 0) :=
    hp0.comp (tendsto_atTop_mono (fun N : ℕ ↦ by omega : ∀ N, N ≤ 2 * (r + N) + 1) tendsto_id)
  have hnum := (hp1.mul_const ((1 - z) ^ 4)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hp2r)
  have hden := ((tendsto_const_nhds (x := (1 + z) ^ 3)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hp1).pow 2)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hp2).pow 2)
  have hne : (1 + z) ^ 3 * (1 - (0 : ℝ)) ^ 2 * (1 - 0) ^ 2 ≠ 0 := by simp [(one_add_pos hz0).ne']
  have hlim0 : Tendsto
      ((fun N : ℕ ↦ z ^ (N + r) * (1 - z) ^ 4 * (1 + z ^ (2 * (r + N) + 1))) /
        fun N : ℕ ↦ (1 + z) ^ 3 * (1 - z ^ (N + r)) ^ 2 * (1 - z ^ (N + (r + 1))) ^ 2)
      atTop (𝓝 0) := by
    simpa using hnum.div hden hne
  have htail0 : Tendsto (fun N : ℕ ↦ corrSpeciesTail z (r + N)) atTop (𝓝 0) :=
    hlim0.congr fun N ↦ by
      simp only [Pi.div_apply, corrSpeciesTail]
      rw [Nat.add_comm N r, show N + (r + 1) = r + N + 1 by omega]
  simpa only [corrSpeciesTail] using
    (by simpa using tendsto_const_nhds.sub htail0 :
      Tendsto (fun N : ℕ ↦ corrSpeciesTail z r - corrSpeciesTail z (r + N))
        atTop (𝓝 (corrSpeciesTail z r))).congr fun N ↦ (htel N).symm

/-- Infinite-capacity velocity-weighted fluctuation factor
$W_k(z) = \rho_k(z)\sigma_k(z)(\rho_k(z)+\sigma_k(z)) v_k(z)^2$. -/
noncomputable def solitonWeightW (z : ℝ) (k : ℕ) : ℝ :=
  corrSpeciesWeight z k * velInf1T z k ^ 2

/-- Definitional equality for `BoxBallSystem.solitonWeightW`. -/
lemma solitonWeightW_def (z : ℝ) (k : ℕ) :
    solitonWeightW z k = corrSpeciesWeight z k * velInf1T z k ^ 2 := by rfl

@[simp, grind =] lemma solitonWeightW_zero (z : ℝ) : solitonWeightW z 0 = 0 := by
  simp [solitonWeightW_def]

@[simp, grind =] lemma solitonWeightW_zero_fugacity (k : ℕ) : solitonWeightW 0 k = 0 := by
  simp [solitonWeightW_def]

/-- Nonnegativity $W_k(z) \ge 0$ for $0 \le z < 1$. -/
theorem solitonWeightW_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    0 ≤ solitonWeightW z k := by
  rw [solitonWeightW_def]; exact mul_nonneg (corrSpeciesWeight_nonneg hz0 hz1 k) (sq_nonneg _)

private lemma solitonWeightW_succ_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    solitonWeightW z (k + 1) =
      z ^ (k + 1) * (1 - z) * (1 + z ^ (k + 2)) *
        (((k : ℝ) + 1) * (1 - z) * (1 + z ^ (k + 2)) - 2 * z * (1 - z ^ (k + 1))) ^ 2 /
        ((1 + z) * (1 - z ^ (k + 1)) ^ 2 * (1 - z ^ (k + 2)) * (1 - z ^ (k + 3)) ^ 2) := by
  rw [solitonWeightW_def, corrSpeciesWeight_succ_eq hz0 hz1 k, velInf1T_def]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1pzk := (one_add_pow_pos hz0 (k + 2)).ne'
  have h1z1 := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have h1z2 := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 (k + 2)).ne'
  push_cast; rw [show k + 1 + 1 = k + 2 by omega] at *
  field_simp [h1mz, h1pz, h1pzk, h1z1, h1z2, h1z3]

/-- Numerator polynomial $A_l(z)$ governing the finite partial sum $\sum_{1 \le i < l} W_i(z)$. -/
noncomputable def drudePolyA (l : ℕ) (z : ℝ) : ℝ :=
  1 + 3 * z ^ (2 * l) + 8 * z ^ (2 * l + 1) + 3 * z ^ (2 * l + 2) + z ^ (4 * l + 2) -
    ((l : ℝ) + 1) ^ 2 * (z ^ (l + 2) + z ^ (3 * l)) +
    ((l : ℝ) ^ 2 - 4) * (z ^ (l + 1) + z ^ (3 * l + 1)) +
    ((l : ℝ) - 1) * ((l : ℝ) + 3) * (z ^ l + z ^ (3 * l + 2)) -
    (l : ℝ) ^ 2 * (z ^ (l - 1) + z ^ (3 * l + 3))

/-- Definitional equality for `BoxBallSystem.drudePolyA`. -/
lemma drudePolyA_def (l : ℕ) (z : ℝ) :
    drudePolyA l z =
      1 + 3 * z ^ (2 * l) + 8 * z ^ (2 * l + 1) + 3 * z ^ (2 * l + 2) + z ^ (4 * l + 2) -
        ((l : ℝ) + 1) ^ 2 * (z ^ (l + 2) + z ^ (3 * l)) +
        ((l : ℝ) ^ 2 - 4) * (z ^ (l + 1) + z ^ (3 * l + 1)) +
        ((l : ℝ) - 1) * ((l : ℝ) + 3) * (z ^ l + z ^ (3 * l + 2)) -
        (l : ℝ) ^ 2 * (z ^ (l - 1) + z ^ (3 * l + 3)) := by rfl

/-- Vanishing $A_0(z) = 0$ identically. -/
@[simp, grind =] theorem drudePolyA_zero (z : ℝ) : drudePolyA 0 z = 0 := by
  rw [drudePolyA_def]; norm_num; ring

/-- Vanishing $A_1(z) = 0$ identically. -/
@[simp, grind =] theorem drudePolyA_one (z : ℝ) : drudePolyA 1 z = 0 := by
  rw [drudePolyA_def]; norm_num; ring

private lemma z_mul_drudePolyA_succ (m : ℕ) (z : ℝ) :
    z * drudePolyA (m + 1) z =
      z * (1 + 3 * (z ^ (m + 1)) ^ 2 + 8 * z * (z ^ (m + 1)) ^ 2 +
          3 * z ^ 2 * (z ^ (m + 1)) ^ 2 + z ^ 2 * (z ^ (m + 1)) ^ 4 -
        ((m : ℝ) + 2) ^ 2 * (z ^ 2 * z ^ (m + 1) + (z ^ (m + 1)) ^ 3) +
        (((m : ℝ) + 1) ^ 2 - 4) * (z * z ^ (m + 1) + z * (z ^ (m + 1)) ^ 3) +
        (m : ℝ) * ((m : ℝ) + 4) * (z ^ (m + 1) + z ^ 2 * (z ^ (m + 1)) ^ 3)) -
      ((m : ℝ) + 1) ^ 2 * (z ^ (m + 1) + z ^ 4 * (z ^ (m + 1)) ^ 3) := by
  rw [drudePolyA_def, Nat.add_sub_cancel]
  have h1 : z ^ (2 * (m + 1)) = (z ^ (m + 1)) ^ 2 := by rw [pow_mul']
  have h2 : z ^ (2 * (m + 1) + 1) = z * (z ^ (m + 1)) ^ 2 := by rw [pow_succ', h1]
  have h3 : z ^ (2 * (m + 1) + 2) = z ^ 2 * (z ^ (m + 1)) ^ 2 := by rw [pow_add, h1]; ring
  have h4 : z ^ (4 * (m + 1) + 2) = z ^ 2 * (z ^ (m + 1)) ^ 4 := by
    rw [pow_add, show 4 * (m + 1) = (m + 1) * 4 by omega, pow_mul]; ring
  have h5 : z ^ (m + 1 + 2) = z ^ 2 * z ^ (m + 1) := by rw [pow_add]; ring
  have h6 : z ^ (3 * (m + 1)) = (z ^ (m + 1)) ^ 3 := by rw [pow_mul']
  have h7 : z ^ (m + 1 + 1) = z * z ^ (m + 1) := pow_succ' z (m + 1)
  have h8 : z ^ (3 * (m + 1) + 1) = z * (z ^ (m + 1)) ^ 3 := by rw [pow_succ', h6]
  have h9 : z ^ (3 * (m + 1) + 2) = z ^ 2 * (z ^ (m + 1)) ^ 3 := by rw [pow_add, h6]; ring
  have h10 : z * z ^ m = z ^ (m + 1) := (pow_succ' z m).symm
  have h11 : z * z ^ (3 * (m + 1) + 3) = z ^ 4 * (z ^ (m + 1)) ^ 3 := by rw [pow_add, h6]; ring
  push_cast; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  linear_combination ((m : ℝ) + 1) ^ 2 * h10 + ((m : ℝ) + 1) ^ 2 * h11

/-- Finite-sum identity $\sum_{1 \le i < l} W_i(z) =
\frac{z A_l(z)}{(1 + z)^2 (1 - z^l)^2 (1 - z^{l+1})^2}$ for $l \ge 1$ and $0 \le z < 1$. -/
theorem sum_Ico_solitonWeightW {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i =
      z * drudePolyA l z / ((1 + z) ^ 2 * (1 - z ^ l) ^ 2 * (1 - z ^ (l + 1)) ^ 2) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [Finset.sum_Ico_succ_top hl, ih, solitonWeightW_succ_eq hz0 hz1 m,
      z_mul_drudePolyA_succ m z, z_mul_drudePolyA_succ (m + 1) z]
    have h1pz := (one_add_pos hz0).ne'
    have h1z1 := (one_sub_pow_succ_pos hz0 hz1 m).ne'
    have h1z2 := (one_sub_pow_succ_pos hz0 hz1 (m + 1)).ne'
    have h1z3 := (one_sub_pow_succ_pos hz0 hz1 (m + 2)).ne'
    rw [show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega] at *
    field_simp [h1pz, h1z1, h1z2, h1z3]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
    ring

private lemma tendsto_pow_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * z ^ n) atTop (𝓝 0) := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  simpa using (summable_pow_mul_geometric_of_norm_lt_one d hnorm).tendsto_atTop_zero

/-- Summability and infinite-sum value $\sum_{i=1}^\infty W_i(z) = \frac{z}{(1 + z)^2}$ for
$0 \le z < 1$. -/
theorem hasSum_solitonWeightW {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k : ℕ ↦ solitonWeightW z (k + 1)) (z / (1 + z) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ solitonWeightW_nonneg hz0 hz1 (k + 1)]
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, solitonWeightW z (k + 1) =
      z * drudePolyA (N + 1) z /
        ((1 + z) ^ 2 * (1 - z ^ (N + 1)) ^ 2 * (1 - z ^ (N + 2)) ^ 2) := fun N ↦ by
    rw [sum_range_succ_shift (solitonWeightW z) N, sum_Ico_solitonWeightW (Nat.succ_pos N) hz0 hz1]
  have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1
  have hp1 := hp0.comp (tendsto_add_atTop_nat 1)
  have hp2 := hp0.comp (tendsto_add_atTop_nat 2)
  have hlin := (tendsto_self_mul_const_pow_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hsq := (tendsto_pow_mul_pow hz0 hz1 2).comp (tendsto_add_atTop_nat 1)
  have h01 : Tendsto (fun N : ℕ ↦ (z ^ (N + 1)) ^ 2) atTop (𝓝 0) := by simpa using hp1.pow 2
  have h02 : Tendsto (fun N : ℕ ↦ (z ^ (N + 1)) ^ 4) atTop (𝓝 0) := by simpa using hp1.pow 4
  have hA : Tendsto (fun N : ℕ ↦ z * drudePolyA (N + 1) z) atTop (𝓝 z) := by
    have ht1 : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 2) ^ 2) * (z ^ 2 * z ^ (N + 1) +
        (z ^ (N + 1)) ^ 3)) atTop (𝓝 0) := by
      rw [show (fun N : ℕ ↦ (((N : ℝ) + 2) ^ 2) * (z ^ 2 * z ^ (N + 1) + (z ^ (N + 1)) ^ 3)) =
          fun N ↦ (z ^ 2 * (((N + 1 : ℕ) : ℝ) ^ 2 * z ^ (N + 1)) +
            2 * z ^ 2 * (((N + 1 : ℕ) : ℝ) * z ^ (N + 1)) + z ^ 2 * z ^ (N + 1)) *
            (1 + z ^ (2 * N)) from funext fun N ↦ by
        have h3 : (z ^ (N + 1)) ^ 3 = z ^ 2 * z ^ (N + 1) * z ^ (2 * N) := by
          calc (z ^ (N + 1)) ^ 3 = z ^ (N + 1) * (z ^ (N + 1)) ^ 2 := by ring
            _ = z ^ (N + 1) * (z * z ^ N) ^ 2 := by rw [pow_succ' z N]
            _ = z ^ 2 * z ^ (N + 1) * z ^ (2 * N) := by
                rw [show 2 * N = N + N by omega, pow_add]; ring
        rw [h3]; simp only [Nat.cast_add, Nat.cast_one]; ring]
      simpa using (((hsq.const_mul (z ^ 2)).add (hlin.const_mul (2 * z ^ 2))).add
        (hp1.const_mul (z ^ 2))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add
          (hp0.comp (tendsto_atTop_mono (fun N : ℕ ↦ by omega : ∀ N, N ≤ 2 * N) tendsto_id)))
    have ht2 : Tendsto (fun N : ℕ ↦ ((((N : ℝ) + 1) ^ 2 - 4) *
        (z * z ^ (N + 1) + z * (z ^ (N + 1)) ^ 3))) atTop (𝓝 0) := by
      rw [show (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2 - 4) *
          (z * z ^ (N + 1) + z * (z ^ (N + 1)) ^ 3)) =
          fun N ↦ (z * (((N + 1 : ℕ) : ℝ) ^ 2 * z ^ (N + 1)) - 4 * z * z ^ (N + 1)) *
            (1 + (z ^ (N + 1)) ^ 2) from funext fun N ↦ by
        simp only [Nat.cast_add, Nat.cast_one]; ring]
      simpa using ((hsq.const_mul z).sub (hp1.const_mul (4 * z))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add h01)
    have ht3 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((N : ℝ) + 4) *
        (z ^ (N + 1) + z ^ 2 * (z ^ (N + 1)) ^ 3)) atTop (𝓝 0) := by
      rw [show (fun N : ℕ ↦ (N : ℝ) * ((N : ℝ) + 4) *
          (z ^ (N + 1) + z ^ 2 * (z ^ (N + 1)) ^ 3)) =
          fun N ↦ ((((N + 1 : ℕ) : ℝ) ^ 2 * z ^ (N + 1)) +
            2 * (((N + 1 : ℕ) : ℝ) * z ^ (N + 1)) - 3 * z ^ (N + 1)) *
            (1 + z ^ 2 * (z ^ (N + 1)) ^ 2) from funext fun N ↦ by
        simp only [Nat.cast_add, Nat.cast_one]; ring]
      simpa using ((hsq.add (hlin.const_mul 2)).sub (hp1.const_mul 3)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (h01.const_mul (z ^ 2)))
    have ht4 : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2) *
        (z ^ (N + 1) + z ^ 4 * (z ^ (N + 1)) ^ 3)) atTop (𝓝 0) := by
      rw [show (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2) *
          (z ^ (N + 1) + z ^ 4 * (z ^ (N + 1)) ^ 3)) =
          fun N ↦ (((N + 1 : ℕ) : ℝ) ^ 2 * z ^ (N + 1)) * (1 + z ^ 4 * (z ^ (N + 1)) ^ 2) from
        funext fun N ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring]
      simpa using hsq.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (h01.const_mul (z ^ 4)))
    have hcomb := (tendsto_const_nhds (x := z).mul
      (((((((tendsto_const_nhds (x := (1 : ℝ))).add (h01.const_mul 3)).add
        (h01.const_mul (8 * z))).add (h01.const_mul (3 * z ^ 2))).add
        (h02.const_mul (z ^ 2))).sub ht1).add ht2 |>.add ht3)).sub ht4
    rw [show z * (1 + 3 * (0 : ℝ) + 8 * z * 0 + 3 * z ^ 2 * 0 + z ^ 2 * 0 - 0 + 0 + 0) - 0 =
        z by ring] at hcomb
    exact hcomb.congr fun N ↦ (z_mul_drudePolyA_succ N z).symm
  have hden := ((tendsto_const_nhds (x := (1 + z) ^ 2)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hp1).pow 2)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hp2).pow 2)
  have hne : (1 + z) ^ 2 * (1 - (0 : ℝ)) ^ 2 * (1 - 0) ^ 2 ≠ 0 := by simp [(one_add_pos hz0).ne']
  have hlim : Tendsto
      ((fun N : ℕ ↦ z * drudePolyA (N + 1) z) /
        fun N : ℕ ↦ (1 + z) ^ 2 * (1 - z ^ (N + 1)) ^ 2 * (1 - z ^ (N + 2)) ^ 2)
      atTop (𝓝 (z / (1 + z) ^ 2)) := by
    simpa using hA.div hden hne
  exact hlim.congr fun N ↦ (hpart N).symm

/-- Density-correlation identity $\sum_{i=1}^\infty \rho_i\sigma_i(\rho_i+\sigma_i)v_i^2 =
p(1 - p) = \frac{z}{(1 + z)^2}$ for $p = z / (1 + z)$ and $0 \le z < 1$. -/
theorem tsum_solitonWeightW_eq_density_mul_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' i : ℕ, rho1T z (i + 1) * sigma1T z (i + 1) * (rho1T z (i + 1) + sigma1T z (i + 1)) *
        velInf1T z (i + 1) ^ 2) = fugacityDensity z * (1 - fugacityDensity z) ∧
      fugacityDensity z * (1 - fugacityDensity z) = z / (1 + z) ^ 2 := by
  have hp : fugacityDensity z * (1 - fugacityDensity z) = z / (1 + z) ^ 2 := by
    rw [fugacityDensity_def]; have h1pz := (one_add_pos hz0).ne'; field_simp; ring
  refine ⟨?_, hp⟩; rw [hp, ← (hasSum_solitonWeightW hz0 hz1).tsum_eq]; rfl

/-! ### 2. TBA Second Cumulant `c2TBA`, Hydrodynamic Projection, and Transfer-Matrix Match -/

/-- TBA second cumulant $c_2^{(l)}(z) =
\sum_{i=1}^\infty \rho_i(z)\sigma_i(z)(\rho_i(z)+\sigma_i(z)) v_i(z)^2 v^{(l)}_i(z)$. -/
noncomputable def c2TBA (l : ℕ) (z : ℝ) : ℝ :=
  ∑' i : ℕ, rho1T z (i + 1) * sigma1T z (i + 1) * (rho1T z (i + 1) + sigma1T z (i + 1)) *
    velInf1T z (i + 1) ^ 2 * vel1T l z (i + 1)

/-- Definitional equality for `BoxBallSystem.c2TBA`. -/
lemma c2TBA_def (l : ℕ) (z : ℝ) :
    c2TBA l z = ∑' i : ℕ, rho1T z (i + 1) * sigma1T z (i + 1) *
      (rho1T z (i + 1) + sigma1T z (i + 1)) * velInf1T z (i + 1) ^ 2 * vel1T l z (i + 1) := by rfl

@[simp, grind =] lemma c2TBA_zero_left (z : ℝ) : c2TBA 0 z = 0 := by simp [c2TBA_def]
@[simp, grind =] lemma c2TBA_zero_fugacity (l : ℕ) : c2TBA l 0 = 0 := by simp [c2TBA_def]

/-- Single-pseudoenergy coordinate curve $\varepsilon \mapsto \rho_b(y[\varepsilon])$ at mode
$i + 1$. -/
noncomputable def ballDensityPseudoPerturb1T {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ)
    (eps : ℝ) : ℝ :=
  ballDensityDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
    (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
    (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps)))

/-- Definitional equality for `BoxBallSystem.ballDensityPseudoPerturb1T`. -/
lemma ballDensityPseudoPerturb1T_def {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) (eps : ℝ) :
    ballDensityPseudoPerturb1T hz i eps =
      ballDensityDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
        (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) := by rfl

/-- Single-pseudoenergy coordinate curve $\varepsilon \mapsto j^{(l)}(y[\varepsilon])$ at mode
$i + 1$. -/
noncomputable def ballCurrentPseudoPerturb1T (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ)
    (eps : ℝ) : ℝ :=
  ballCurrentDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
    (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
    (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) l

/-- Definitional equality for `BoxBallSystem.ballCurrentPseudoPerturb1T`. -/
lemma ballCurrentPseudoPerturb1T_def (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ)
    (eps : ℝ) :
    ballCurrentPseudoPerturb1T l hz i eps =
      ballCurrentDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
        (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) l := by rfl

/-- Single-pseudoenergy coordinate curve $\varepsilon \mapsto \eta^{(l)}_{j+1}(y[\varepsilon])$
at mode $i + 1$. -/
noncomputable def etaPseudoPerturb1T (l j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ)
    (eps : ℝ) : ℝ :=
  etaDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
    (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
    (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) l j

/-- Definitional equality for `BoxBallSystem.etaPseudoPerturb1T`. -/
lemma etaPseudoPerturb1T_def (l j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) (eps : ℝ) :
    etaPseudoPerturb1T l j hz i eps =
      etaDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
        (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) l j := by rfl

/-- Single-pseudoenergy coordinate curve
$\varepsilon \mapsto \eta^{(\infty)}_{j+1}(y[\varepsilon])$ at mode $i + 1$. -/
noncomputable def etaInfPseudoPerturb1T (j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ)
    (eps : ℝ) : ℝ :=
  etaInfDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
    (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
    (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) j

/-- Definitional equality for `BoxBallSystem.etaInfPseudoPerturb1T`. -/
lemma etaInfPseudoPerturb1T_def (j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) (eps : ℝ) :
    etaInfPseudoPerturb1T j hz i eps =
      etaInfDressed (Function.update (fun k ↦ y1T z (k + 1)) i (Real.exp (-eps)))
        (yUpdate_nonneg (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) i (Real.exp_pos _).le)
        (yUpdate_summable (summable_sq_mul_y1T hz.1.le hz.2) i (Real.exp (-eps))) j := by rfl

/-- Derivative $\frac{\partial \rho_b}{\partial \bar\epsilon_{i+1}} =
-\rho_{i+1}\sigma_{i+1} v^{(\infty)}_{i+1}$ for $z \in (0, 1)$. -/
theorem deriv_ballDensityPseudoPerturb1T {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) :
    deriv (ballDensityPseudoPerturb1T hz i) (pseudoEnergy1T z (i + 1)) =
      -rho1T z (i + 1) * sigma1T z (i + 1) * velInf1T z (i + 1) :=
  (hasDerivAt_ballDensity_pseudoEnergy hz
    (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2) i).deriv

/-- Derivative $\frac{\partial j^{(l)}}{\partial \bar\epsilon_{i+1}} =
-\rho_{i+1}\sigma_{i+1} v^{(\infty)}_{i+1} v^{(l)}_{i+1}$ for $z \in (0, 1)$. -/
theorem deriv_ballCurrentPseudoPerturb1T (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) :
    deriv (ballCurrentPseudoPerturb1T l hz i) (pseudoEnergy1T z (i + 1)) =
      -rho1T z (i + 1) * sigma1T z (i + 1) * velInf1T z (i + 1) * vel1T l z (i + 1) :=
  (hasDerivAt_ballCurrent_pseudoEnergy l hz
    (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2) i).deriv

/-- Derivative $\frac{\partial \eta^{(l)}_{j+1}}{\partial \bar\epsilon_{i+1}} =
-\rho_{i+1}\sigma_{i+1} v^{(j+1)}_{i+1} v^{(l)}_{i+1}$ for $z \in (0, 1)$. -/
theorem deriv_etaPseudoPerturb1T (l j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) :
    deriv (etaPseudoPerturb1T l j hz i) (pseudoEnergy1T z (i + 1)) =
      -rho1T z (i + 1) * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) * vel1T l z (i + 1) :=
  (hasDerivAt_eta_pseudoEnergy l hz
    (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2) i j).deriv

/-- Derivative $\frac{\partial \eta^{(\infty)}_{j+1}}{\partial \bar\epsilon_{i+1}} =
-\rho_{i+1}\sigma_{i+1} v^{(j+1)}_{i+1} v^{(\infty)}_{i+1}$ for $z \in (0, 1)$. -/
theorem deriv_etaInfPseudoPerturb1T (j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i : ℕ) :
    deriv (etaInfPseudoPerturb1T j hz i) (pseudoEnergy1T z (i + 1)) =
      -rho1T z (i + 1) * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) * velInf1T z (i + 1) :=
  (hasDerivAt_etaInf_pseudoEnergy hz
    (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2) i j).deriv

/-- Factorization of the species weight into squared bare susceptibility and pseudoenergy
variance factor:
$\rho_k\sigma_k(\rho_k+\sigma_k) = (\rho_k\sigma_k)^2 \frac{1 + e^{\bar\epsilon_k}}{\sigma_k}$
for $z \in (0, 1)$ and $k \ge 1$. -/
theorem corrSpeciesWeight_eq_variance_div {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    corrSpeciesWeight z k =
      (rho1T z k * sigma1T z k) ^ 2 *
        ((1 + Real.exp (pseudoEnergy1T z k)) / sigma1T z k) := by
  rw [diagonal_variance_weight hz hk, corrSpeciesWeight_def]
  have hr := (rho1T_pos hz hk).ne'
  have hs := (sigma1T_pos hz.1.le hz.2 k).ne'
  field_simp

/-- Hydrodynamic projection formula for the second cumulant:
$c_2^{(l)}(z) = \sum_{i=1}^\infty \frac{\partial \rho_b}{\partial \bar\epsilon_i}
\frac{\partial j^{(l)}}{\partial \bar\epsilon_i} \frac{1 + e^{\bar\epsilon_i}}{\sigma_i}$
for $z \in (0, 1)$. -/
theorem c2TBA_eq_hydro_proj (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    c2TBA l z = ∑' i : ℕ,
      deriv (ballDensityPseudoPerturb1T hz i) (pseudoEnergy1T z (i + 1)) *
        deriv (ballCurrentPseudoPerturb1T l hz i) (pseudoEnergy1T z (i + 1)) *
        ((1 + Real.exp (pseudoEnergy1T z (i + 1))) / sigma1T z (i + 1)) := by
  rw [c2TBA_def]; refine tsum_congr fun i ↦ ?_
  rw [deriv_ballDensityPseudoPerturb1T, deriv_ballCurrentPseudoPerturb1T,
    ← corrSpeciesWeight_def, corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos i)]
  ring

private noncomputable def c2PartialU (l : ℕ) (z : ℝ) : ℝ :=
  (1 - z ^ (l + 1)) / (1 + z ^ (l + 1)) * secondCumulantTM l z -
    velInf1T z l * (z / (1 + z) ^ 2 -
      z * drudePolyA l z / ((1 + z) ^ 2 * (1 - z ^ l) ^ 2 * (1 - z ^ (l + 1)) ^ 2))

private lemma sum_Ico_solitonWeightW_mul_velInf1T {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * velInf1T z i = c2PartialU l z := by
  induction l, hl using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, c2PartialU, drudePolyA_one,
      secondCumulantTM_def, velInf1T_one hz1.ne, Nat.cast_one]
    have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
    have h1z2 := (one_sub_pow_succ_pos hz0 hz1 1).ne'
    have hpz2 := (one_add_pow_pos hz0 2).ne'
    norm_num at h1z2 hpz2 ⊢; field_simp [h1mz, h1pz, h1z2, hpz2]; ring
  | succ l hl ih =>
    rw [Finset.sum_Ico_succ_top hl, ih]
    have hsl : z * drudePolyA l z /
        ((1 + z) ^ 2 * (1 - z ^ l) ^ 2 * (1 - z ^ (l + 1)) ^ 2) =
        ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i :=
      (sum_Ico_solitonWeightW hl hz0 hz1).symm
    have hsl1 : z * drudePolyA (l + 1) z /
        ((1 + z) ^ 2 * (1 - z ^ (l + 1)) ^ 2 * (1 - z ^ (l + 2)) ^ 2) =
        (∑ i ∈ Finset.Ico 1 l, solitonWeightW z i) + solitonWeightW z l := by
      rw [← Finset.sum_Ico_succ_top hl, sum_Ico_solitonWeightW (by omega) hz0 hz1]
    suffices hstep :
        (1 - z ^ (l + 2)) / (1 + z ^ (l + 2)) * secondCumulantTM (l + 1) z -
          (1 - z ^ (l + 1)) / (1 + z ^ (l + 1)) * secondCumulantTM l z =
        (velInf1T z (l + 1) - velInf1T z l) *
          (z / (1 + z) ^ 2 -
            z * drudePolyA (l + 1) z /
              ((1 + z) ^ 2 * (1 - z ^ (l + 1)) ^ 2 * (1 - z ^ (l + 2)) ^ 2)) by
      rw [c2PartialU, c2PartialU, show l + 1 + 1 = l + 2 by omega]
      rw [hsl1] at hstep; rw [hsl, hsl1]
      linear_combination -hstep
    rw [velInf1T_succ_sub hz0 hz1 l, sigma1T_def, sigma1T_def,
      secondCumulantTM_def, secondCumulantTM_def, z_mul_drudePolyA_succ l z]
    have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
    have h1z1 := (one_sub_pow_succ_pos hz0 hz1 l).ne'
    have h1z2 := (one_sub_pow_succ_pos hz0 hz1 (l + 1)).ne'
    have hpz1 := (one_add_pow_pos hz0 (l + 1)).ne'
    have hpz2 := (one_add_pow_pos hz0 (l + 2)).ne'
    have hs1 : sigma1T z l ≠ 0 := (sigma1T_pos hz0 hz1 l).ne'
    have hs2 : sigma1T z (l + 1) ≠ 0 := (sigma1T_pos hz0 hz1 (l + 1)).ne'
    rw [sigma1T_def] at hs1 hs2
    rw [show l + 1 + 1 = l + 2 by omega] at *
    field_simp [h1mz, h1pz, h1z1, h1z2, hpz1, hpz2, hs1, hs2]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
    ring

/-- Summability and closed form of the TBA second cumulant series:
$\sum_{i=1}^\infty W_i(z) v^{(l)}_i(z) = c_2^{(l)}(z)$ for $l \ge 1$ and $0 \le z < 1$. -/
theorem hasSum_c2TBA {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun i : ℕ ↦ solitonWeightW z (i + 1) * vel1T l z (i + 1))
      (secondCumulantTM l z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hg := (hasSum_solitonWeightW hz0 hz1).mul_right (vel1T (m + 1) z (m + 1))
  have hs := hasSum_of_eq_of_ge
    (f := fun i ↦ solitonWeightW z (i + 1) * vel1T (m + 1) z (i + 1)) hg m
    (fun k hmk ↦ by rw [vel1T_eq_of_le (Nat.succ_le_succ hmk) z])
  convert hs using 1
  rw [sum_range_succ_shift (fun i ↦ solitonWeightW z i * vel1T (m + 1) z i) m,
    sum_range_succ_shift (fun i ↦ solitonWeightW z i * vel1T (m + 1) z (m + 1)) m,
    ← Finset.sum_mul,
    show ∑ i ∈ Finset.Ico 1 (m + 1), solitonWeightW z i * vel1T (m + 1) z i =
      (1 + z ^ (m + 2)) / (1 - z ^ (m + 2)) *
        ∑ i ∈ Finset.Ico 1 (m + 1), solitonWeightW z i * velInf1T z i from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [vel1T_def, min_eq_left (Finset.mem_Ico.1 hi).2.le]; ring,
    sum_Ico_solitonWeightW_mul_velInf1T hl hz0 hz1, c2PartialU,
    sum_Ico_solitonWeightW hl hz0 hz1, vel1T_def, min_self]
  have hpz := (one_add_pow_pos hz0 (m + 2)).ne'
  have hmz := (one_sub_pow_succ_pos hz0 hz1 (m + 1)).ne'
  rw [show m + 1 + 1 = m + 2 by omega] at *
  field_simp [hpz, hmz]; ring

/-- Agreement of the TBA second cumulant with the transfer-matrix cumulant:
`c2TBA l z = secondCumulantTM l z` for $l \ge 1$ and $0 \le z < 1$. -/
theorem c2TBA_eq_secondCumulantTM {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    c2TBA l z = secondCumulantTM l z :=
  (hasSum_c2TBA hl hz0 hz1).tsum_eq

/-! ### 3. Drude Weights, Finite-Sum Reductions, Explicit Rational Forms, and Table 3 -/

/-- Single-temperature TBA Drude weight
$D^{(l)}(z) = \sum_{i=1}^\infty \rho_i(z)\sigma_i(z)(\rho_i(z)+\sigma_i(z))
(v_i(z) v^{(l)}_i(z))^2$. -/
noncomputable def drudeWeight1T (l : ℕ) (z : ℝ) : ℝ :=
  ∑' i : ℕ, rho1T z (i + 1) * sigma1T z (i + 1) * (rho1T z (i + 1) + sigma1T z (i + 1)) *
    (velInf1T z (i + 1) * vel1T l z (i + 1)) ^ 2

/-- Definitional equality for `BoxBallSystem.drudeWeight1T`. -/
lemma drudeWeight1T_def (l : ℕ) (z : ℝ) :
    drudeWeight1T l z = ∑' i : ℕ, rho1T z (i + 1) * sigma1T z (i + 1) *
      (rho1T z (i + 1) + sigma1T z (i + 1)) * (velInf1T z (i + 1) * vel1T l z (i + 1)) ^ 2 := by
  rfl

@[simp, grind =] lemma drudeWeight1T_zero_left (z : ℝ) : drudeWeight1T 0 z = 0 := by
  simp [drudeWeight1T_def]

@[simp, grind =] lemma drudeWeight1T_zero_fugacity (l : ℕ) : drudeWeight1T l 0 = 0 := by
  simp [drudeWeight1T_def]

/-- Hydrodynamic projection formula for the Drude weight:
$D^{(l)}(z) = \sum_{i=1}^\infty \left(\frac{\partial j^{(l)}}{\partial \bar\epsilon_i}\right)^2
\frac{1 + e^{\bar\epsilon_i}}{\sigma_i}$ for $z \in (0, 1)$. -/
theorem drudeWeight1T_eq_hydro_proj (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    drudeWeight1T l z = ∑' i : ℕ,
      deriv (ballCurrentPseudoPerturb1T l hz i) (pseudoEnergy1T z (i + 1)) ^ 2 *
        ((1 + Real.exp (pseudoEnergy1T z (i + 1))) / sigma1T z (i + 1)) := by
  rw [drudeWeight1T_def]; refine tsum_congr fun i ↦ ?_
  rw [deriv_ballCurrentPseudoPerturb1T, ← corrSpeciesWeight_def,
    corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos i)]
  ring

/-- Hydrodynamic projection formula for the static ball-density correlation $R = p(1 - p)$:
$p(1 - p) = \sum_{i=1}^\infty \left(\frac{\partial \rho_b}{\partial \bar\epsilon_i}\right)^2
\frac{1 + e^{\bar\epsilon_i}}{\sigma_i}$ for $z \in (0, 1)$. -/
theorem densityCorr_eq_hydro_proj {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    fugacityDensity z * (1 - fugacityDensity z) = ∑' i : ℕ,
      deriv (ballDensityPseudoPerturb1T hz i) (pseudoEnergy1T z (i + 1)) ^ 2 *
        ((1 + Real.exp (pseudoEnergy1T z (i + 1))) / sigma1T z (i + 1)) := by
  rw [← (tsum_solitonWeightW_eq_density_mul_one_sub hz.1.le hz.2).1]
  refine tsum_congr fun i ↦ ?_
  rw [deriv_ballDensityPseudoPerturb1T, ← corrSpeciesWeight_def,
    corrSpeciesWeight_eq_variance_div hz (Nat.succ_pos i)]
  ring

/-- Summability and finite-sum evaluation of the Drude weight series for $l \ge 1$ and
$0 \le z < 1$. -/
theorem hasSum_drudeWeight1T {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun i : ℕ ↦ solitonWeightW z (i + 1) * vel1T l z (i + 1) ^ 2)
      ((∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * vel1T l z i ^ 2) +
        vel1T l z l ^ 2 * (z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hg := (hasSum_solitonWeightW hz0 hz1).mul_right (vel1T (m + 1) z (m + 1) ^ 2)
  have hs := hasSum_of_eq_of_ge
    (f := fun i ↦ solitonWeightW z (i + 1) * vel1T (m + 1) z (i + 1) ^ 2) hg m
    (fun k hmk ↦ by rw [vel1T_eq_of_le (Nat.succ_le_succ hmk) z])
  convert hs using 1
  rw [sum_range_succ_shift (fun i ↦ solitonWeightW z i * vel1T (m + 1) z i ^ 2) m,
    sum_range_succ_shift (fun i ↦ solitonWeightW z i * vel1T (m + 1) z (m + 1) ^ 2) m,
    ← Finset.sum_mul]; ring

/-- Finite-sum formula for the Drude weight:
$D^{(l)}(z) = \sum_{1 \le i < l} W_i (v^{(l)}_i)^2 +
(v^{(l)}_l)^2 \bigl(\frac{z}{(1+z)^2} - \sum_{1 \le i < l} W_i\bigr)$ for $l \ge 1$ and
$0 \le z < 1$. -/
theorem drudeWeight1T_eq_sum_Ico {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T l z =
      (∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * vel1T l z i ^ 2) +
        vel1T l z l ^ 2 * (z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i) := by
  rw [drudeWeight1T_def, ← (hasSum_drudeWeight1T hl hz0 hz1).tsum_eq]
  exact tsum_congr fun i ↦ by rw [solitonWeightW_def, corrSpeciesWeight_def]; ring

/-- Equivalent factored finite-sum formula for the Drude weight:
$D^{(l)}(z) = \left(\frac{1 + z^{l+1}}{1 - z^{l+1}}\right)^2
\left(\sum_{1 \le i < l} W_i (v_i^2 - v_l^2) + v_l^2 \frac{z}{(1 + z)^2}\right)$ for $l \ge 1$
and $0 \le z < 1$. -/
theorem drudeWeight1T_eq_factor_mul_sum_Ico {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    drudeWeight1T l z =
      ((1 + z ^ (l + 1)) / (1 - z ^ (l + 1))) ^ 2 *
        ((∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * (velInf1T z i ^ 2 - velInf1T z l ^ 2)) +
          velInf1T z l ^ 2 * (z / (1 + z) ^ 2)) := by
  rw [drudeWeight1T_eq_sum_Ico hl hz0 hz1]
  have h1 : ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * vel1T l z i ^ 2 =
      ((1 + z ^ (l + 1)) / (1 - z ^ (l + 1))) ^ 2 *
        ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * velInf1T z i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [vel1T_def, min_eq_left (Finset.mem_Ico.1 hi).2.le]; ring
  have h2 : ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * (velInf1T z i ^ 2 - velInf1T z l ^ 2) =
      (∑ i ∈ Finset.Ico 1 l, solitonWeightW z i * velInf1T z i ^ 2) -
        (∑ i ∈ Finset.Ico 1 l, solitonWeightW z i) * velInf1T z l ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, h2, vel1T_def, min_self]; ring

/-- Capacity-$1$ Drude weight $D^{(1)}(z) = \frac{z}{(1 + z)^2} = p(1 - p)$ for $0 \le z < 1$. -/
theorem drudeWeight1T_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 1 z = z / (1 + z) ^ 2 := by
  rw [drudeWeight1T_eq_sum_Ico le_rfl hz0 hz1, Finset.Ico_self, Finset.sum_empty,
    vel1T_one hz1.ne (by linarith) le_rfl]; ring

private lemma solitonWeightW_one_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    solitonWeightW z 1 = z * (1 - z) ^ 2 * (1 + z ^ 2) /
      ((1 + z) ^ 2 * (1 + z + z ^ 2) ^ 2) := by
  rw [solitonWeightW_succ_eq hz0 hz1 0]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z2 := (one_sub_pow_succ_pos hz0 hz1 1).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 2).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  norm_num at h1z2 h1z3 ⊢; field_simp [h1mz, h1pz, h1z2, h1z3, hcyc]; ring

private lemma solitonWeightW_two_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    solitonWeightW z 2 = 4 * z ^ 2 * (1 - z) ^ 2 * (1 - z + z ^ 2) /
      ((1 + z) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + z + z ^ 2)) := by
  rw [solitonWeightW_succ_eq hz0 hz1 1]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z2 := (one_sub_pow_succ_pos hz0 hz1 1).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 2).ne'
  have h1z4 := (one_sub_pow_succ_pos hz0 hz1 3).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  have h1pz2 : 1 + z ^ 2 ≠ 0 := by positivity
  norm_num at h1z2 h1z3 h1z4 ⊢; field_simp [h1mz, h1pz, h1z2, h1z3, h1z4, hcyc, h1pz2]; ring

/-- Explicit rational formula for $D^{(2)}(z)$ for $0 \le z < 1$. -/
theorem drudeWeight1T_two {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 2 z = z * (1 - z) * (1 - z ^ 2) ^ 3 * (1 + 11 * z + 11 * z ^ 3 + z ^ 4) /
      ((1 - z ^ 3) ^ 3 * (1 - z ^ 4)) := by
  rw [drudeWeight1T_eq_factor_mul_sum_Ico (by omega) hz0 hz1,
    show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    solitonWeightW_one_eq hz0 hz1, velInf1T_one hz1.ne, velInf1T_def]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 2).ne'
  have h1z4 := (one_sub_pow_succ_pos hz0 hz1 3).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  have hpz2 : 1 + z ^ 2 ≠ 0 := by positivity
  have hpz3 : 1 + z ^ 3 ≠ 0 := (one_add_pow_pos hz0 3).ne'
  norm_num at h1z3 h1z4 ⊢; field_simp [h1mz, h1pz, h1z3, h1z4, hcyc, hpz2, hpz3]; ring

/-- Explicit rational formula for $D^{(3)}(z)$ for $0 \le z < 1$. -/
theorem drudeWeight1T_three {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 3 z = z * (1 - z) * (1 - z ^ 2) ^ 2 * (1 - z ^ 3) *
      (1 + 11 * z + 44 * z ^ 2 + 29 * z ^ 3 + 30 * z ^ 4 + 29 * z ^ 5 +
        44 * z ^ 6 + 11 * z ^ 7 + z ^ 8) /
      ((1 - z ^ 4) ^ 3 * (1 - z ^ 6)) := by
  rw [drudeWeight1T_eq_factor_mul_sum_Ico (by omega) hz0 hz1,
    show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide),
    solitonWeightW_one_eq hz0 hz1, solitonWeightW_two_eq hz0 hz1,
    velInf1T_one hz1.ne, velInf1T_def, velInf1T_def]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z4 := (one_sub_pow_succ_pos hz0 hz1 3).ne'
  have h1z6 := (one_sub_pow_succ_pos hz0 hz1 5).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  have hpz2 : 1 + z ^ 2 ≠ 0 := by positivity
  have hpz3 : 1 + z ^ 3 ≠ 0 := (one_add_pow_pos hz0 3).ne'
  have hpz4 : 1 + z ^ 4 ≠ 0 := (one_add_pow_pos hz0 4).ne'
  norm_num at h1z4 h1z6 ⊢; field_simp [h1mz, h1pz, h1z4, h1z6, hcyc, hpz2, hpz3, hpz4]; ring

/-- Explicit rational formula for $D^{(4)}(z)$ for $0 \le z < 1$. -/
theorem drudeWeight1T_four {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 4 z = z * (1 - z ^ 2) ^ 4 * (1 - z ^ 3) *
      (1 + 10 * z + 35 * z ^ 2 + 117 * z ^ 3 + 68 * z ^ 4 + 254 * z ^ 5 + 95 * z ^ 6 +
        357 * z ^ 7 + 126 * z ^ 8 + 357 * z ^ 9 + 95 * z ^ 10 + 254 * z ^ 11 +
        68 * z ^ 12 + 117 * z ^ 13 + 35 * z ^ 14 + 10 * z ^ 15 + z ^ 16) /
      ((1 - z ^ 5) ^ 3 * (1 - z ^ 6) * (1 - z ^ 8)) := by
  rw [drudeWeight1T_eq_factor_mul_sum_Ico (by omega) hz0 hz1,
    show Finset.Ico 1 4 = {1, 2, 3} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    solitonWeightW_one_eq hz0 hz1, solitonWeightW_two_eq hz0 hz1,
    solitonWeightW_succ_eq hz0 hz1 2,
    velInf1T_one hz1.ne, velInf1T_def, velInf1T_def, velInf1T_def]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 2).ne'
  have h1z4 := (one_sub_pow_succ_pos hz0 hz1 3).ne'
  have h1z5 := (one_sub_pow_succ_pos hz0 hz1 4).ne'
  have h1z6 := (one_sub_pow_succ_pos hz0 hz1 5).ne'
  have h1z8 := (one_sub_pow_succ_pos hz0 hz1 7).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  have hpz2 : 1 + z ^ 2 ≠ 0 := by positivity
  have hpz3 : 1 + z ^ 3 ≠ 0 := (one_add_pow_pos hz0 3).ne'
  have hpz4 : 1 + z ^ 4 ≠ 0 := (one_add_pow_pos hz0 4).ne'
  have hpz5 : 1 + z ^ 5 ≠ 0 := (one_add_pow_pos hz0 5).ne'
  norm_num at h1z3 h1z4 h1z5 h1z6 h1z8 ⊢
  field_simp [h1mz, h1pz, h1z3, h1z4, h1z5, h1z6, h1z8, hcyc, hpz2, hpz3, hpz4, hpz5]; ring

/-- Explicit rational formula for $D^{(5)}(z)$ for $0 \le z < 1$. -/
theorem drudeWeight1T_five {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 5 z = z * (1 - z) * (1 - z ^ 2) ^ 2 * (1 - z ^ 4) * (1 - z ^ 5) *
      (1 + 11 * z + 44 * z ^ 2 + 140 * z ^ 3 + 355 * z ^ 4 + 406 * z ^ 5 + 480 * z ^ 6 +
        443 * z ^ 7 + 633 * z ^ 8 + 714 * z ^ 9 + 896 * z ^ 10 + 714 * z ^ 11 + 633 * z ^ 12 +
        443 * z ^ 13 + 480 * z ^ 14 + 406 * z ^ 15 + 355 * z ^ 16 + 140 * z ^ 17 +
        44 * z ^ 18 + 11 * z ^ 19 + z ^ 20) /
      ((1 - z ^ 6) ^ 3 * (1 - z ^ 8) * (1 - z ^ 10)) := by
  rw [drudeWeight1T_eq_factor_mul_sum_Ico (by omega) hz0 hz1,
    show Finset.Ico 1 5 = {1, 2, 3, 4} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    solitonWeightW_one_eq hz0 hz1, solitonWeightW_two_eq hz0 hz1,
    solitonWeightW_succ_eq hz0 hz1 2, solitonWeightW_succ_eq hz0 hz1 3,
    velInf1T_one hz1.ne, velInf1T_def, velInf1T_def, velInf1T_def, velInf1T_def]
  have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
  have h1z3 := (one_sub_pow_succ_pos hz0 hz1 2).ne'
  have h1z4 := (one_sub_pow_succ_pos hz0 hz1 3).ne'
  have h1z5 := (one_sub_pow_succ_pos hz0 hz1 4).ne'
  have h1z6 := (one_sub_pow_succ_pos hz0 hz1 5).ne'
  have h1z8 := (one_sub_pow_succ_pos hz0 hz1 7).ne'
  have h1z10 := (one_sub_pow_succ_pos hz0 hz1 9).ne'
  have hcyc : 1 + z + z ^ 2 ≠ 0 := by nlinarith
  have hpz2 : 1 + z ^ 2 ≠ 0 := by positivity
  have hpz3 : 1 + z ^ 3 ≠ 0 := (one_add_pow_pos hz0 3).ne'
  have hpz4 : 1 + z ^ 4 ≠ 0 := (one_add_pow_pos hz0 4).ne'
  have hpz5 : 1 + z ^ 5 ≠ 0 := (one_add_pow_pos hz0 5).ne'
  have hpz6 : 1 + z ^ 6 ≠ 0 := (one_add_pow_pos hz0 6).ne'
  norm_num at h1z3 h1z4 h1z5 h1z6 h1z8 h1z10 ⊢
  field_simp [h1mz, h1pz, h1z3, h1z4, h1z5, h1z6, h1z8, h1z10, hcyc,
    hpz2, hpz3, hpz4, hpz5, hpz6]; ring

private lemma drudeWeight1T_ten_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    drudeWeight1T 10 z = ((1 + z ^ 11) / (1 - z ^ 11)) ^ 2 *
      ((∑ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ),
          solitonWeightW z i * (velInf1T z i ^ 2 - velInf1T z 10 ^ 2)) +
        velInf1T z 10 ^ 2 * (z / (1 + z) ^ 2)) := by
  rw [drudeWeight1T_eq_factor_mul_sum_Ico (by omega) hz0 hz1,
    show Finset.Ico 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9} from rfl]

/-- Concrete Table 3 evaluations at $p = 0.2$ ($z = 1 / 4$) and $p = 0.4$ ($z = 2 / 3$) for
$l = 2, 5, 10$. -/
theorem drudeWeight1T_table3_checks :
    (densityFugacity (1 / 5 : ℝ) = 1 / 4 ∧
      drudeWeight1T 2 (1 / 4 : ℝ) = 33500 / 52479 ∧
      drudeWeight1T 5 (1 / 4 : ℝ) = 15581374284092 / 8932924830375 ∧
      drudeWeight1T 10 (1 / 4 : ℝ) =
        155815265075401785461133173525902866837970580 /
          81937849632224534601111844793948094976142189) ∧
    (densityFugacity (2 / 5 : ℝ) = 2 / 3 ∧
      drudeWeight1T 2 (2 / 3 : ℝ) = 143250 / 89167 ∧
      drudeWeight1T 5 (2 / 3 : ℝ) = 7082381570514 / 313782959875 ∧
      drudeWeight1T 10 (2 / 3 : ℝ) =
        31473976292965260184589002454705895630 / 267591744524928394539913437255743981) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [densityFugacity_def]; norm_num
  · rw [drudeWeight1T_two (by norm_num) (by norm_num)]; norm_num
  · rw [drudeWeight1T_five (by norm_num) (by norm_num)]; norm_num
  · rw [drudeWeight1T_ten_eq (by norm_num) (by norm_num)]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
      Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      solitonWeightW_def, corrSpeciesWeight_def, rho1T_def, sigma1T_def, velInf1T_def]
    norm_num
  · rw [densityFugacity_def]; norm_num
  · rw [drudeWeight1T_two (by norm_num) (by norm_num)]; norm_num
  · rw [drudeWeight1T_five (by norm_num) (by norm_num)]; norm_num
  · rw [drudeWeight1T_ten_eq (by norm_num) (by norm_num)]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
      Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      solitonWeightW_def, corrSpeciesWeight_def, rho1T_def, sigma1T_def, velInf1T_def]
    norm_num

/-! ### 4. Low-Density Asymptotics and Half-Filled Limit of Drude Weights -/

private lemma solitonWeightW_rem2_bound {z : ℝ} (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    0 ≤ z / (1 + z) ^ 2 - (solitonWeightW z 1 + solitonWeightW z 2) ∧
      z / (1 + z) ^ 2 - (solitonWeightW z 1 + solitonWeightW z 2) ≤ 50 * z ^ 3 := by
  have hz1 : z < 1 := by linarith
  have hcy1 : 0 < 1 + z + z ^ 2 := by nlinarith
  have heq : z / (1 + z) ^ 2 - (solitonWeightW z 1 + solitonWeightW z 2) =
      z ^ 3 * (9 * z ^ 4 + 4 * z ^ 3 + 10 * z ^ 2 + 4 * z + 9) /
        ((1 + z) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + z + z ^ 2) ^ 2) := by
    rw [solitonWeightW_one_eq hz0 hz1, solitonWeightW_two_eq hz0 hz1]
    have h1pz := (one_add_pos hz0).ne'; have hpz2 : 1 + z ^ 2 ≠ 0 := by positivity
    field_simp [h1pz, hpz2, hcy1.ne', (by nlinarith : 1 - z + z ^ 2 ≠ 0)]; ring
  rw [heq]; refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hzpow : ∀ n : ℕ, z ^ n ≤ 1 := fun n ↦ pow_le_one₀ hz0 hz1.le
  have hnum : 9 * z ^ 4 + 4 * z ^ 3 + 10 * z ^ 2 + 4 * z + 9 ≤ 36 := by
    linarith [hzpow 4, hzpow 3, hzpow 2, hzpow 1]
  have hden : 1 ≤ (1 + z) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + z + z ^ 2) ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) (by nlinarith)
  nlinarith [pow_nonneg hz0 3]

private lemma solitonWeightW_sum2_quad_bound {z : ℝ} (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    |(solitonWeightW z 1 * velInf1T z 1 ^ 2 + solitonWeightW z 2 * velInf1T z 2 ^ 2) -
        (z + 10 * z ^ 2)| ≤ 528 * z ^ 3 := by
  have hz1 : z < 1 := by linarith
  have hcy1 : 0 < 1 + z + z ^ 2 := by nlinarith
  have hcy2 : 3 / 4 ≤ 1 - z + z ^ 2 := by nlinarith
  have hden : 3 / 4 ≤ (1 + z ^ 2) ^ 2 * (1 - z + z ^ 2) * (1 + z + z ^ 2) ^ 2 := by
    have h1 : 1 ≤ (1 + z ^ 2) ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + z + z ^ 2) ^ 2 := by nlinarith
    calc (3 / 4 : ℝ) = 1 * (3 / 4) * 1 := by ring
      _ ≤ (1 + z ^ 2) ^ 2 * (1 - z + z ^ 2) * (1 + z + z ^ 2) ^ 2 :=
        mul_le_mul (mul_le_mul h1 hcy2 (by norm_num) (by positivity)) h3 zero_le_one
          (by positivity)
  have hid : (solitonWeightW z 1 * velInf1T z 1 ^ 2 + solitonWeightW z 2 * velInf1T z 2 ^ 2) -
      (z + 10 * z ^ 2) =
      -(z ^ 3 * (10 * z ^ 9 + 11 * z ^ 8 + 41 * z ^ 7 + 33 * z ^ 6 + 62 * z ^ 5 +
        83 * z ^ 4 + 45 * z ^ 3 + 47 * z ^ 2 + 14 * z + 50)) /
        ((1 + z ^ 2) ^ 2 * (1 - z + z ^ 2) * (1 + z + z ^ 2) ^ 2) := by
    rw [solitonWeightW_one_eq hz0 hz1, solitonWeightW_two_eq hz0 hz1,
      velInf1T_one hz1.ne, velInf1T_def]
    have h1mz := (one_sub_pos hz1).ne'; have h1pz := (one_add_pos hz0).ne'
    have hpz3 := (one_add_pow_pos hz0 3).ne'
    norm_num at hpz3 ⊢
    field_simp [h1mz, h1pz, hpz3, hcy1.ne', (by positivity : 1 + z ^ 2 ≠ 0),
      (by linarith : 1 - z + z ^ 2 ≠ 0)]; ring
  rw [hid, neg_div, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
    div_le_iff₀ (by linarith)]
  have hzpow : ∀ n : ℕ, z ^ n ≤ 1 := fun n ↦ pow_le_one₀ hz0 hz1.le
  have hnum : 10 * z ^ 9 + 11 * z ^ 8 + 41 * z ^ 7 + 33 * z ^ 6 + 62 * z ^ 5 +
      83 * z ^ 4 + 45 * z ^ 3 + 47 * z ^ 2 + 14 * z + 50 ≤ 396 := by
    linarith [hzpow 9, hzpow 8, hzpow 7, hzpow 6, hzpow 5, hzpow 4, hzpow 3, hzpow 2, hzpow 1]
  calc z ^ 3 * (10 * z ^ 9 + 11 * z ^ 8 + 41 * z ^ 7 + 33 * z ^ 6 + 62 * z ^ 5 +
        83 * z ^ 4 + 45 * z ^ 3 + 47 * z ^ 2 + 14 * z + 50)
      ≤ z ^ 3 * 396 := mul_le_mul_of_nonneg_left hnum (pow_nonneg hz0 3)
    _ = (528 * z ^ 3) * (3 / 4) := by ring
    _ ≤ (528 * z ^ 3) * ((1 + z ^ 2) ^ 2 * (1 - z + z ^ 2) * (1 + z + z ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private lemma drudeWeight1T_sub_fugacity_quad_bound {l : ℕ} (hl : 2 ≤ l) {z : ℝ}
    (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    |drudeWeight1T l z - (z + 10 * z ^ 2)| ≤ (1800 + 800 * (l : ℝ) ^ 2) * z ^ 3 := by
  have hz1 : z < 1 := by linarith
  have hz3 : z ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ hz0 hzhalf 3).trans_eq (by norm_num)
  set α : ℝ := ((1 + z ^ (l + 1)) / (1 - z ^ (l + 1))) ^ 2 with hα_def
  set S₂ : ℝ := solitonWeightW z 1 * velInf1T z 1 ^ 2 +
    solitonWeightW z 2 * velInf1T z 2 ^ 2 with hS₂_def
  set R₂ : ℝ := z / (1 + z) ^ 2 - (solitonWeightW z 1 + solitonWeightW z 2) with hR₂_def
  have hR₂_bound : 0 ≤ R₂ ∧ R₂ ≤ 50 * z ^ 3 := solitonWeightW_rem2_bound hz0 hzhalf
  have hS₂_diff : |S₂ - (z + 10 * z ^ 2)| ≤ 528 * z ^ 3 :=
    solitonWeightW_sum2_quad_bound hz0 hzhalf
  have hS₂_le : 0 ≤ S₂ ∧ S₂ ≤ 70 := by
    refine ⟨add_nonneg (mul_nonneg (solitonWeightW_nonneg hz0 hz1 1) (sq_nonneg _))
      (mul_nonneg (solitonWeightW_nonneg hz0 hz1 2) (sq_nonneg _)), ?_⟩
    have h1 := (abs_le.1 hS₂_diff).2
    have hzq : z + 10 * z ^ 2 ≤ 3 := by nlinarith
    linarith
  have hα_sub : 0 ≤ α - 1 ∧ α - 1 ≤ 16 * z ^ 3 := by
    have hzl : z ^ (l + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hz0 hz1.le (show 3 ≤ l + 1 by omega)).trans (by linarith)
    have h1mzl : 0 < 1 - z ^ (l + 1) := by linarith
    have heq : α - 1 = 4 * z ^ (l + 1) / (1 - z ^ (l + 1)) ^ 2 := by
      rw [hα_def]; field_simp [h1mzl.ne']; ring
    rw [heq]; refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos h1mzl)]
    have hsq : 1 / 4 ≤ (1 - z ^ (l + 1)) ^ 2 := by nlinarith
    have hzl3 : z ^ (l + 1) ≤ z ^ 3 := pow_le_pow_of_le_one hz0 hz1.le (show 3 ≤ l + 1 by omega)
    nlinarith [pow_nonneg hz0 (l + 1)]
  have hvll : 0 ≤ vel1T l z l ^ 2 ∧ vel1T l z l ^ 2 ≤ 16 * (l : ℝ) ^ 2 := by
    refine ⟨sq_nonneg _, ?_⟩
    have hle : vel1T l z l ≤ 4 * (l : ℝ) := by
      rw [vel1T_def, min_self]
      have hzl : z ^ (l + 1) ≤ 1 / 8 :=
        (pow_le_pow_of_le_one hz0 hz1.le (show 3 ≤ l + 1 by omega)).trans hz3
      have hrat : (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) ≤ 9 / 7 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hvi : velInf1T z l ≤ 3 * (l : ℝ) := by
        rw [velInf1T_def]
        have h1 : (1 + z) / (1 - z) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hcorr : 0 ≤ 2 * z * (1 + z) * (1 - z ^ l) / ((1 - z) ^ 2 * (1 + z ^ (l + 1))) := by
          have : 0 ≤ 1 - z ^ l := sub_nonneg.2 (pow_le_one₀ hz0 hz1.le); positivity
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith [mul_le_mul_of_nonneg_right h1 hl0]
      linarith [mul_le_mul hrat hvi (velInf1T_pos hz0 hz1 (by omega : 1 ≤ l)).le
        (by norm_num : (0 : ℝ) ≤ 9 / 7)]
    have h0 : 0 ≤ vel1T l z l := (vel1T_pos (by omega) hz0 hz1 (by omega)).le
    calc vel1T l z l ^ 2 ≤ (4 * (l : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = 16 * (l : ℝ) ^ 2 := by ring
  have hv1 : vel1T l z 1 = (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) * velInf1T z 1 := by
    rw [vel1T_def, min_eq_left (by omega)]
  have hv2 : vel1T l z 2 = (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) * velInf1T z 2 := by
    rw [vel1T_def, min_eq_left hl]
  have hpair : solitonWeightW z 1 * vel1T l z 1 ^ 2 + solitonWeightW z 2 * vel1T l z 2 ^ 2 =
      α * S₂ := by rw [hv1, hv2, hα_def, hS₂_def]; ring
  set Tail : ℝ := drudeWeight1T l z - α * S₂ with hTail_def
  have hTail : 0 ≤ Tail ∧ Tail ≤ R₂ * vel1T l z l ^ 2 := by
    rcases Nat.eq_or_lt_of_le hl with h2l | hl3
    · have hl2 : l = 2 := h2l.symm
      have hT2 : Tail = R₂ * vel1T l z l ^ 2 := by
        rw [hTail_def, ← hpair, hR₂_def, hl2, drudeWeight1T_eq_sum_Ico (by omega) hz0 hz1]
        simp only [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
        ring
      rw [hT2]
      exact ⟨mul_nonneg hR₂_bound.1 hvll.1, le_rfl⟩
    · have h13 : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Ico 1 3, f i = f 1 + f 2 := fun f ↦ by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 2), Finset.sum_Ico_succ_top le_rfl,
          Finset.Ico_self, Finset.sum_empty, zero_add]
      have hsum_ge3 : (∑ i ∈ Finset.Ico 3 l, solitonWeightW z i) +
          (z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i) = R₂ := by
        have hsp := Finset.sum_Ico_consecutive (solitonWeightW z) (by omega : 1 ≤ 3)
          (by omega : 3 ≤ l)
        rw [h13] at hsp; rw [hR₂_def]; linarith
      have hTl : Tail = (∑ i ∈ Finset.Ico 3 l, solitonWeightW z i * vel1T l z i ^ 2) +
          vel1T l z l ^ 2 * (z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i) := by
        have hsp := Finset.sum_Ico_consecutive (fun i ↦ solitonWeightW z i * vel1T l z i ^ 2)
          (by omega : 1 ≤ 3) (by omega : 3 ≤ l)
        rw [h13, hpair] at hsp
        rw [hTail_def, drudeWeight1T_eq_sum_Ico (by omega) hz0 hz1, ← hsp]; ring
      have hrem_nn : 0 ≤ z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i := by
        have hle := sum_le_hasSum (Finset.range (l - 1))
          (fun k _ ↦ solitonWeightW_nonneg hz0 hz1 (k + 1)) (hasSum_solitonWeightW hz0 hz1)
        rw [sum_range_succ_shift (solitonWeightW z) (l - 1),
          Nat.sub_add_cancel (by omega : 1 ≤ l)] at hle
        linarith
      have hv_mono : ∀ i ∈ Finset.Ico 3 l, vel1T l z i ^ 2 ≤ vel1T l z l ^ 2 := fun i hi ↦ by
        have h0 : 0 ≤ vel1T l z i :=
          (vel1T_pos (by omega) hz0 hz1 (by have := (Finset.mem_Ico.1 hi).1; omega)).le
        have hfac : 0 ≤ (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) :=
          div_nonneg (one_add_pow_pos hz0 (l + 1)).le (one_sub_pow_succ_pos hz0 hz1 l).le
        have hle : vel1T l z i ≤ vel1T l z l := by
          rw [vel1T_def, vel1T_def, min_self]
          exact mul_le_mul_of_nonneg_left
            ((velInf1T_strictMono hz0 hz1).monotone (min_le_right _ _)) hfac
        nlinarith
      have hs1 : ∑ i ∈ Finset.Ico 3 l, solitonWeightW z i * vel1T l z i ^ 2 ≤
          (∑ i ∈ Finset.Ico 3 l, solitonWeightW z i) * vel1T l z l ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hv_mono i hi) (solitonWeightW_nonneg hz0 hz1 i)
      rw [hTl]
      refine ⟨add_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (solitonWeightW_nonneg hz0 hz1 i) (sq_nonneg _))
        (mul_nonneg hvll.1 hrem_nn), ?_⟩
      linarith [show ((∑ i ∈ Finset.Ico 3 l, solitonWeightW z i) +
          (z / (1 + z) ^ 2 - ∑ i ∈ Finset.Ico 1 l, solitonWeightW z i)) * vel1T l z l ^ 2 =
        R₂ * vel1T l z l ^ 2 by rw [hsum_ge3]]
  have hTail_le : Tail ≤ 800 * (l : ℝ) ^ 2 * z ^ 3 :=
    hTail.2.trans ((mul_le_mul hR₂_bound.2 hvll.2 hvll.1 (by positivity)).trans_eq (by ring))
  have hD_eq : drudeWeight1T l z = α * S₂ + Tail := by rw [hTail_def]; ring
  rw [hD_eq]
  have hαS₂ : (α - 1) * S₂ ≤ 1120 * z ^ 3 :=
    (mul_le_mul hα_sub.2 hS₂_le.2 hS₂_le.1 (by positivity)).trans_eq (by ring)
  calc |α * S₂ + Tail - (z + 10 * z ^ 2)|
      = |(S₂ - (z + 10 * z ^ 2)) + ((α - 1) * S₂ + Tail)| := by ring_nf
    _ ≤ |S₂ - (z + 10 * z ^ 2)| + |(α - 1) * S₂ + Tail| := abs_add_le _ _
    _ = |S₂ - (z + 10 * z ^ 2)| + ((α - 1) * S₂ + Tail) := by
        rw [abs_of_nonneg (add_nonneg (mul_nonneg hα_sub.1 hS₂_le.1) hTail.1)]
    _ ≤ 528 * z ^ 3 + (1120 * z ^ 3 + 800 * (l : ℝ) ^ 2 * z ^ 3) :=
        add_le_add hS₂_diff (add_le_add hαS₂ hTail_le)
    _ = (1648 + 800 * (l : ℝ) ^ 2) * z ^ 3 := by ring
    _ ≤ (1800 + 800 * (l : ℝ) ^ 2) * z ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hz0 3)

/-- Asymptotic cubic remainder $D^{(l)}(z(p)) - (p + 11 p^2) = O(p^3)$ as $p \to 0^+$ for all
$l \ge 2$. -/
theorem drudeWeight1T_sub_isBigO_cube {l : ℕ} (hl : 2 ≤ l) :
    (fun p : ℝ ↦ drudeWeight1T l (densityFugacity p) - (p + 11 * p ^ 2)) =O[𝓝[>] 0]
      (fun p : ℝ ↦ p ^ 3) := by
  refine IsBigO.of_bound (14450 + 6400 * (l : ℝ) ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with p hp
  have hp0 : 0 < p := hp.1; have hp13 : p < 1 / 3 := hp.2
  have h1mp : 0 < 1 - p := by linarith
  have hz0 : 0 ≤ densityFugacity p := by rw [densityFugacity_def]; positivity
  have hzhalf : densityFugacity p ≤ 1 / 2 := by
    rw [densityFugacity_def, div_le_div_iff₀ h1mp two_pos]; linarith
  have hz_le : densityFugacity p ≤ 2 * p := by
    rw [densityFugacity_def, div_le_iff₀ h1mp]; nlinarith
  set z := densityFugacity p
  have hz_id : z + 10 * z ^ 2 - (p + 11 * p ^ 2) = p ^ 3 * (21 - 11 * p) / (1 - p) ^ 2 := by
    dsimp only [z]; rw [densityFugacity_def]; field_simp [h1mp.ne']; ring
  have hq_nn : 0 ≤ p ^ 3 * (21 - 11 * p) / (1 - p) ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hq_bound : |z + 10 * z ^ 2 - (p + 11 * p ^ 2)| ≤ 50 * p ^ 3 := by
    rw [hz_id, abs_of_nonneg hq_nn, div_le_iff₀ (sq_pos_of_pos h1mp)]
    have hsq : 4 / 9 ≤ (1 - p) ^ 2 := by nlinarith
    have hnum : p ^ 3 * (21 - 11 * p) ≤ 21 * p ^ 3 := by nlinarith [pow_nonneg hp0.le 3]
    nlinarith [pow_nonneg hp0.le 3]
  have hd_bound := drudeWeight1T_sub_fugacity_quad_bound hl hz0 hzhalf
  have hz3 : z ^ 3 ≤ 8 * p ^ 3 := (pow_le_pow_left₀ hz0 hz_le 3).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp0.le 3),
    show drudeWeight1T l z - (p + 11 * p ^ 2) =
      (drudeWeight1T l z - (z + 10 * z ^ 2)) + (z + 10 * z ^ 2 - (p + 11 * p ^ 2)) by ring]
  have hC : 0 ≤ 1800 + 800 * (l : ℝ) ^ 2 := by positivity
  nlinarith [(abs_add_le _ _).trans (add_le_add hd_bound hq_bound)]

/-- Low-density quadratic coefficient $\lim_{p \to 0^+} \frac{D^{(l)}(z(p)) - p}{p^2} = 11$ for
all $l \ge 2$. -/
theorem tendsto_drudeWeight1T_low_density {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun p : ℝ ↦ (drudeWeight1T l (densityFugacity p) - p) / p ^ 2) (𝓝[>] 0) (𝓝 11) := by
  obtain ⟨C, hC⟩ := (drudeWeight1T_sub_isBigO_cube hl).bound
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := min (1 / 3 : ℝ) (ε / (|C| + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hC, Ioo_mem_nhdsGT hδ] with p hCp hp
  have hp0 : 0 < p := hp.1
  rw [Real.dist_eq, show (drudeWeight1T l (densityFugacity p) - p) / p ^ 2 - 11 =
    (drudeWeight1T l (densityFugacity p) - (p + 11 * p ^ 2)) / p ^ 2 by
      field_simp [hp0.ne']; ring,
    abs_div, abs_of_pos (sq_pos_of_pos hp0), div_lt_iff₀ (sq_pos_of_pos hp0)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hp0 3)] at hCp
  have hp_eps : p * (|C| + 1) < ε := by
    rw [← lt_div_iff₀ (by positivity)]; exact hp.2.trans_le (min_le_right _ _)
  have h1 : |drudeWeight1T l (densityFugacity p) - (p + 11 * p ^ 2)| ≤
      (|C| + 1) * p * p ^ 2 := by
    calc |drudeWeight1T l (densityFugacity p) - (p + 11 * p ^ 2)|
        ≤ C * p ^ 3 := hCp
      _ ≤ (|C| + 1) * p ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg hp0.le 3)
      _ = (|C| + 1) * p * p ^ 2 := by ring
  nlinarith [sq_pos_of_pos hp0]

private lemma tendsto_geom_sum_one (n : ℕ) :
    Tendsto (fun z : ℝ ↦ ∑ j ∈ Finset.range n, z ^ j) (𝓝 1) (𝓝 (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [Finset.sum_range_succ] using ih.add (tendsto_id.pow n)

private lemma tendsto_sigma1T_nhdsLT_one (k : ℕ) :
    Tendsto (fun z : ℝ ↦ sigma1T z k) (𝓝[<] 1) (𝓝 (1 / ((k : ℝ) + 1))) := by
  have hlim : Tendsto
      (fun z : ℝ ↦ (1 + z ^ (k + 1)) / ((1 + z) * ∑ j ∈ Finset.range (k + 1), z ^ j))
      (𝓝 1) (𝓝 ((1 + (1 : ℝ) ^ (k + 1)) / ((1 + 1) * ((k + 1 : ℕ) : ℝ)))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.pow (k + 1))).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).mul (tendsto_geom_sum_one (k + 1)))
      (by push_cast; positivity)
  have hval : (1 + (1 : ℝ) ^ (k + 1)) / ((1 + 1) * ((k + 1 : ℕ) : ℝ)) = 1 / ((k : ℝ) + 1) := by
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz1
  have hz1' : z < 1 := Set.mem_Iio.1 hz1
  have hne : z ≠ 1 := ne_of_lt hz1'
  have hgeom : (1 - z) * ∑ j ∈ Finset.range (k + 1), z ^ j = 1 - z ^ (k + 1) := by
    rw [geom_sum_eq hne (k + 1)]; field_simp [sub_ne_zero.2 hne]; ring
  rw [sigma1T_def, ← hgeom]; have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hne.symm; field_simp

private lemma tendsto_vel1T_nhdsLT_one (l i : ℕ) :
    Tendsto (fun z : ℝ ↦ vel1T l z i) (𝓝[<] 1)
      (𝓝 (((min l i : ℕ) : ℝ) * (((min l i : ℕ) : ℝ) + 1) *
        (((min l i : ℕ) : ℝ) + 2) / (3 * ((l : ℝ) + 1)))) := by
  have hind : ∀ m : ℕ, Tendsto
      (fun z : ℝ ↦ ∑ k ∈ Finset.Icc 1 m, sigma1T z l / (sigma1T z (k - 1) * sigma1T z k))
      (𝓝[<] 1) (𝓝 ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / (3 * ((l : ℝ) + 1)))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hterm : Tendsto
          (fun z : ℝ ↦ sigma1T z l / (sigma1T z m * sigma1T z (m + 1))) (𝓝[<] 1)
          (𝓝 ((1 / ((l : ℝ) + 1)) / ((1 / ((m : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1))))) :=
        (tendsto_sigma1T_nhdsLT_one l).div
          ((tendsto_sigma1T_nhdsLT_one m).mul (tendsto_sigma1T_nhdsLT_one (m + 1))) (by positivity)
      have hval : (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / (3 * ((l : ℝ) + 1)) +
          (1 / ((l : ℝ) + 1)) / ((1 / ((m : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1))) =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) /
            (3 * ((l : ℝ) + 1)) := by
        have hl : (l : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [← hval]
      refine (ih.add hterm).congr fun z ↦ ?_
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.add_sub_cancel, add_comm]
  refine (hind (min l i)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  exact (vel1T_eq_sum_sigma l hz.1.le hz.2 i).symm

private lemma tendsto_velInf1T_nhdsLT_one (m : ℕ) :
    Tendsto (fun z : ℝ ↦ velInf1T z m) (𝓝[<] 1) (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : Tendsto (fun z : ℝ ↦ (1 - z) / (1 + z) / (sigma1T z m * sigma1T z (m + 1)))
        (𝓝[<] 1) (𝓝 ((1 - (1 : ℝ)) / (1 + 1) /
          ((1 / ((m : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1))))) :=
      ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).div
        (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)) (by norm_num)).div
        ((tendsto_sigma1T_nhdsLT_one m).mul (tendsto_sigma1T_nhdsLT_one (m + 1))) (by positivity)
    rw [show (1 - (1 : ℝ)) / (1 + 1) /
        ((1 / ((m : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1))) = 0 by ring] at hstep
    simpa using (ih.add hstep).congr'
      ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).mono fun z hz ↦ by
        linarith [velInf1T_succ_sub hz.1.le hz.2 m])

private lemma tendsto_solitonWeightW_nhdsLT_one {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun z : ℝ ↦ solitonWeightW z i) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hrho : Tendsto (fun z : ℝ ↦ rho1T z (k + 1)) (𝓝[<] 1)
      (𝓝 (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)))) := by
    have hden_lim :=
      ((((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).mul
        (tendsto_geom_sum_one (k + 1))).mul (tendsto_geom_sum_one (k + 2))).mul
        (tendsto_geom_sum_one (k + 3))
    have hlim : Tendsto (fun z : ℝ ↦ z ^ (k + 1) * (1 + z ^ (k + 2)) /
        ((1 + z) * (∑ j ∈ Finset.range (k + 1), z ^ j) *
          (∑ j ∈ Finset.range (k + 2), z ^ j) * (∑ j ∈ Finset.range (k + 3), z ^ j)))
        (𝓝 1) (𝓝 ((1 : ℝ) ^ (k + 1) * (1 + (1 : ℝ) ^ (k + 2)) /
          ((1 + 1) * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)))) :=
      ((tendsto_id.pow (k + 1)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.pow (k + 2)))).div
        hden_lim (by push_cast; positivity)
    have hval : (1 : ℝ) ^ (k + 1) * (1 + (1 : ℝ) ^ (k + 2)) /
        ((1 + 1) * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hval] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz1
    have hz1' : z < 1 := Set.mem_Iio.1 hz1
    have hne : z ≠ 1 := ne_of_lt hz1'
    have hg1 : (1 - z) * ∑ j ∈ Finset.range (k + 1), z ^ j = 1 - z ^ (k + 1) := by
      rw [geom_sum_eq hne (k + 1)]; field_simp [sub_ne_zero.2 hne]; ring
    have hg2 : (1 - z) * ∑ j ∈ Finset.range (k + 2), z ^ j = 1 - z ^ (k + 2) := by
      rw [geom_sum_eq hne (k + 2)]; field_simp [sub_ne_zero.2 hne]; ring
    have hg3 : (1 - z) * ∑ j ∈ Finset.range (k + 3), z ^ j = 1 - z ^ (k + 3) := by
      rw [geom_sum_eq hne (k + 3)]; field_simp [sub_ne_zero.2 hne]; ring
    rw [rho1T_def, ← hg1, ← hg2, ← hg3]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hne.symm; field_simp
  simpa [solitonWeightW_def, corrSpeciesWeight_def] using
    ((hrho.mul (tendsto_sigma1T_nhdsLT_one (k + 1))).mul
      (hrho.add (tendsto_sigma1T_nhdsLT_one (k + 1)))).mul
      ((tendsto_velInf1T_nhdsLT_one (k + 1)).pow 2)

/-- Half-filled limit $\lim_{z \to 1^-} D^{(l)}(z) = \left(\frac{l(l + 2)}{6}\right)^2$ for all
$l \ge 1$. -/
theorem tendsto_drudeWeight1T_nhdsLT_one {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun z : ℝ ↦ drudeWeight1T l z) (𝓝[<] 1)
      (𝓝 (((l : ℝ) * ((l : ℝ) + 2) / 6) ^ 2)) := by
  have hs_zero : ∀ m, 1 ≤ m →
      Tendsto (fun z : ℝ ↦ ∑ i ∈ Finset.Ico 1 m, solitonWeightW z i * vel1T l z i ^ 2)
        (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun z : ℝ ↦ ∑ i ∈ Finset.Ico 1 m, solitonWeightW z i) (𝓝[<] 1) (𝓝 0) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      refine ⟨?_, ?_⟩
      · simpa [Finset.sum_Ico_succ_top hm] using ih.1.add
          ((tendsto_solitonWeightW_nhdsLT_one hm).mul ((tendsto_vel1T_nhdsLT_one l m).pow 2))
      · simpa [Finset.sum_Ico_succ_top hm] using ih.2.add (tendsto_solitonWeightW_nhdsLT_one hm)
  have hvll : Tendsto (fun z : ℝ ↦ vel1T l z l) (𝓝[<] 1) (𝓝 ((l : ℝ) * ((l : ℝ) + 2) / 3)) := by
    have h0 := tendsto_vel1T_nhdsLT_one l l; rw [min_self] at h0
    rw [show (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) / (3 * ((l : ℝ) + 1)) =
      (l : ℝ) * ((l : ℝ) + 2) / 3 by
      have hl0 : (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp] at h0
    exact h0
  have hrat : Tendsto (fun z : ℝ ↦ z / (1 + z) ^ 2) (𝓝[<] 1) (𝓝 ((1 : ℝ) / (1 + 1) ^ 2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.mono_left nhdsWithin_le_nhds)).pow 2)
      (by norm_num)
  have hlim := (hs_zero l hl).1.add ((hvll.pow 2).mul (hrat.sub (hs_zero l hl).2))
  rw [show 0 + ((l : ℝ) * ((l : ℝ) + 2) / 3) ^ 2 * ((1 : ℝ) / (1 + 1) ^ 2 - 0) =
      ((l : ℝ) * ((l : ℝ) + 2) / 6) ^ 2 by ring] at hlim
  exact hlim.congr' (Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one) |>.mono fun z hz ↦
    (drudeWeight1T_eq_sum_Ico hl hz.1.le hz.2).symm)

end BoxBallSystem

end Papers.arxiv_2201_13126
