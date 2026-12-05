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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Single-Temperature Thermodynamic Bethe Ansatz Densities and Effective Velocities

Single-temperature i.i.d. Thermodynamic Bethe Ansatz (TBA) densities, velocities, pseudoenergies,
mode occupancies, generalized observables $\eta^{(l)}_j$, hole currents, and ball currents for
the box-ball system (BBS).

## Main declarations

- `BoxBallSystem.fugacityDensity`, `BoxBallSystem.densityFugacity`, `BoxBallSystem.kappaBare`,
  `BoxBallSystem.kappaInf`, `BoxBallSystem.kernelM`: ball density $p(z)$, fugacity $z(p)$, bare
  velocities $\kappa^{(l)}_i, \kappa_i$, and scattering kernel $M_{i,k} = 2\min(i, k)$.
- `BoxBallSystem.rho1T`, `BoxBallSystem.sigma1T`, `BoxBallSystem.two_mul_rho1T_succ_eq`,
  `BoxBallSystem.hasSum_mul_rho1T_eq_sigma1T`: soliton/hole densities $\rho_k, \sigma_k$ and
  $\sigma_i = 1 - \sum_k M_{i,k}\rho_k$.
- `BoxBallSystem.velInf1T`, `BoxBallSystem.vel1T`, `BoxBallSystem.vel1T_eq_sum_sigma`,
  `BoxBallSystem.holeCurrent1T`, `BoxBallSystem.holeCurrent1T_comm`: effective velocities
  $v_k, v^{(l)}_k$ and hole current symmetry $\sigma_i v^{(l)}_i = \sigma_l v^{(i)}_l$.
- `BoxBallSystem.y1T`, `BoxBallSystem.pseudoEnergy1T`, `BoxBallSystem.modeOccupancy1T`,
  `BoxBallSystem.fermionicFreeEnergyTerm`, `BoxBallSystem.diagonal_variance_weight`: ratio $y_k$,
  pseudoenergy $\bar\epsilon_k$, occupancy $n_k$, free energy term, and variance weight.
- `BoxBallSystem.ballCurrent1T`, `BoxBallSystem.eta1T`, `BoxBallSystem.eta1T_comm`,
  `BoxBallSystem.tendsto_eta1T_atTop`, `BoxBallSystem.hasSum_ballCurrent1T`,
  `BoxBallSystem.hasSum_velocities_tba`, `BoxBallSystem.tendsto_ballCurrent1T_atTop`: observables
  $\eta^{(l)}_j$, ball current sum rule, TBA velocity equation, and $l \to \infty$ limit.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.1 (`eq:jkj`, `eq:velocities_eq`, `eq:kappa`, `eq:M`, `eq:veff`, `eq:jb`): $p(z)$,
  $\rho_k$, $\kappa^{(l)}_i$, $M_{i,k}$, $v^{(l)}_k$, $v_k$, TBA velocity equation, $j^{(l)}(z)$.
- Sec. 2.2.3 (`eq:ee`, `eq:sigma_rho`, `etadef`): $\sigma_k$, $\bar\epsilon_k$, $n_k$, free
  energy terms, variance weight, and $\eta^{(l)}_j$ symmetry and $j \to \infty$ limit.
- Sec. 2.6.1 (`vf`, `eq:j_hole_sigma`): $\sigma$-sum formula for $v^{(l)}_i$ and hole current
  symmetry.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

/-! ### 1. Ball Density, Fugacity, and Bare TBA Kernel -/

/-- Ball density $p(z) = z / (1 + z)$ of the single-temperature i.i.d. state with fugacity $z$. -/
noncomputable def fugacityDensity (z : ℝ) : ℝ := z / (1 + z)
/-- Definitional equality for `BoxBallSystem.fugacityDensity`. -/
lemma fugacityDensity_def (z : ℝ) : fugacityDensity z = z / (1 + z) := by rfl
@[simp, grind =] lemma fugacityDensity_zero : fugacityDensity 0 = 0 := by
  simp [fugacityDensity_def]
/-- Positivity $p(z) > 0$ for positive fugacity $z > 0$. -/
theorem fugacityDensity_pos {z : ℝ} (hz0 : 0 < z) : 0 < fugacityDensity z := by
  rw [fugacityDensity_def]; exact div_pos hz0 (by linarith)
/-- Characterization $p(z) < 1 / 2 \iff z < 1$ for fugacity $z > -1$. -/
theorem fugacityDensity_lt_half_iff {z : ℝ} (hz : -1 < z) :
    fugacityDensity z < 1 / 2 ↔ z < 1 := by
  rw [fugacityDensity_def, div_lt_div_iff₀ (by linarith) two_pos]
  constructor <;> intro h <;> linarith
/-- Sub-half-filling range $p(z) \in (0, 1 / 2)$ for $z \in (0, 1)$. -/
theorem fugacityDensity_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    fugacityDensity z ∈ Set.Ioo 0 (1 / 2) :=
  ⟨fugacityDensity_pos hz.1, (fugacityDensity_lt_half_iff (by linarith [hz.1])).2 hz.2⟩

/-- Ball fugacity $z(p) = p / (1 - p)$ associated with ball density $p$. -/
noncomputable def densityFugacity (p : ℝ) : ℝ := p / (1 - p)
/-- Definitional equality for `BoxBallSystem.densityFugacity`. -/
lemma densityFugacity_def (p : ℝ) : densityFugacity p = p / (1 - p) := by rfl
@[simp, grind =] lemma densityFugacity_zero : densityFugacity 0 = 0 := by
  simp [densityFugacity_def]
/-- Left inversion $z(p(z)) = z$ whenever $z \ne -1$. -/
theorem densityFugacity_fugacityDensity {z : ℝ} (hz : z ≠ -1) :
    densityFugacity (fugacityDensity z) = z := by
  rw [densityFugacity_def, fugacityDensity_def]
  have h1z : 1 + z ≠ 0 := fun h ↦ hz (by linarith); field_simp; ring
/-- Right inversion $p(z(p)) = p$ whenever $p \ne 1$. -/
theorem fugacityDensity_densityFugacity {p : ℝ} (hp : p ≠ 1) :
    fugacityDensity (densityFugacity p) = p := by
  rw [fugacityDensity_def, densityFugacity_def]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm; field_simp; ring
/-- Unit-interval range $z(p) \in (0, 1)$ for sub-half-filled ball density $p \in (0, 1 / 2)$. -/
theorem densityFugacity_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    densityFugacity p ∈ Set.Ioo 0 1 := by
  rw [densityFugacity_def]; have h1p : 0 < 1 - p := by linarith [hp.2]
  exact ⟨div_pos hp.1 h1p, (div_lt_one h1p).2 (by linarith [hp.2])⟩

/-- Bare velocity $\kappa^{(l)}_i = \min(i, l)$ under capacity-$l$ dynamics. -/
noncomputable def kappaBare (l i : ℕ) : ℝ := (min i l : ℕ)
/-- Definitional equality for `BoxBallSystem.kappaBare`. -/
lemma kappaBare_def (l i : ℕ) : kappaBare l i = (min i l : ℕ) := by rfl
@[simp, grind =] lemma kappaBare_zero_left (i : ℕ) : kappaBare 0 i = 0 := by simp [kappaBare_def]
@[simp, grind =] lemma kappaBare_zero_right (l : ℕ) : kappaBare l 0 = 0 := by simp [kappaBare_def]
@[simp, grind =] lemma kappaBare_self (l : ℕ) : kappaBare l l = l := by simp [kappaBare_def]
/-- Symmetry $\kappa^{(l)}_i = \kappa^{(i)}_l$. -/
theorem kappaBare_comm (l i : ℕ) : kappaBare l i = kappaBare i l := by
  simp [kappaBare_def, min_comm]

/-- Infinite-capacity bare velocity $\kappa_i = i$ of a type-$i$ soliton. -/
noncomputable def kappaInf (i : ℕ) : ℝ := i
/-- Definitional equality for `BoxBallSystem.kappaInf`. -/
lemma kappaInf_def (i : ℕ) : kappaInf i = i := by rfl
@[simp, grind =] lemma kappaInf_zero : kappaInf 0 = 0 := by simp [kappaInf_def]
/-- Saturation $\kappa^{(l)}_i = \kappa_i$ whenever $i \le l$. -/
theorem kappaBare_eq_kappaInf_of_le {l i : ℕ} (h : i ≤ l) : kappaBare l i = kappaInf i := by
  simp [kappaBare_def, kappaInf_def, min_eq_left h]

/-- Soliton scattering shift kernel $M_{i,k} = 2 \min(i, k)$. -/
noncomputable def kernelM (i k : ℕ) : ℝ := 2 * (min i k : ℕ)
/-- Definitional equality for `BoxBallSystem.kernelM`. -/
lemma kernelM_def (i k : ℕ) : kernelM i k = 2 * (min i k : ℕ) := by rfl
@[simp, grind =] lemma kernelM_zero_left (k : ℕ) : kernelM 0 k = 0 := by simp [kernelM_def]
@[simp, grind =] lemma kernelM_zero_right (i : ℕ) : kernelM i 0 = 0 := by simp [kernelM_def]
@[simp, grind =] lemma kernelM_self (i : ℕ) : kernelM i i = 2 * i := by simp [kernelM_def]
/-- Symmetry $M_{i,k} = M_{k,i}$ of the soliton scattering shift kernel. -/
theorem kernelM_comm (i k : ℕ) : kernelM i k = kernelM k i := by simp [kernelM_def, min_comm]
/-- Relation $M_{i,k} = 2 \kappa^{(k)}_i$. -/
theorem kernelM_eq_two_mul_kappaBare (i k : ℕ) : kernelM i k = 2 * kappaBare k i := by
  simp [kernelM_def, kappaBare_def]

/-! ### 2. Soliton and Hole Densities and Telescoping Identities -/

private lemma one_add_pos {z : ℝ} (hz0 : 0 ≤ z) : 0 < 1 + z := by linarith
private lemma one_sub_pos {z : ℝ} (hz1 : z < 1) : 0 < 1 - z := by linarith
private lemma one_add_pow_pos {z : ℝ} (hz0 : 0 ≤ z) (n : ℕ) : 0 < 1 + z ^ n := by
  linarith [pow_nonneg hz0 n]
private lemma one_sub_pow_succ_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    0 < 1 - z ^ (n + 1) := sub_pos.2 (pow_lt_one₀ hz0 hz1 (Nat.succ_ne_zero n))

/-- Soliton density $\rho_k(z)$ of species $k \ge 1$ in the single-temperature i.i.d. state. -/
noncomputable def rho1T (z : ℝ) (k : ℕ) : ℝ :=
  z ^ k * (1 - z) ^ 3 * (1 + z ^ (k + 1)) /
    ((1 + z) * (1 - z ^ k) * (1 - z ^ (k + 1)) * (1 - z ^ (k + 2)))
/-- Definitional equality for `BoxBallSystem.rho1T`. -/
lemma rho1T_def (z : ℝ) (k : ℕ) :
    rho1T z k = z ^ k * (1 - z) ^ 3 * (1 + z ^ (k + 1)) /
      ((1 + z) * (1 - z ^ k) * (1 - z ^ (k + 1)) * (1 - z ^ (k + 2))) := by rfl
@[simp, grind =] lemma rho1T_zero (z : ℝ) : rho1T z 0 = 0 := by simp [rho1T_def]
@[simp, grind =] lemma rho1T_zero_fugacity (k : ℕ) : rho1T 0 k = 0 := by
  cases k <;> simp [rho1T_def]
/-- Nonnegativity $\rho_k(z) \ge 0$ for $0 \le z < 1$. -/
theorem rho1T_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) : 0 ≤ rho1T z k := by
  cases k with | zero => simp | succ k =>
  rw [rho1T_def]; have := one_add_pos hz0; have := one_sub_pos hz1
  have := one_add_pow_pos hz0 (k + 2); have := one_sub_pow_succ_pos hz0 hz1 k
  have := one_sub_pow_succ_pos hz0 hz1 (k + 1)
  have := one_sub_pow_succ_pos hz0 hz1 (k + 2); positivity
/-- Strict positivity $\rho_k(z) > 0$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem rho1T_pos {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) : 0 < rho1T z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [rho1T_def]; have hz0 := hz.1; have hz1 := hz.2; have := one_add_pos hz0.le
  have := one_sub_pos hz1; have := one_add_pow_pos hz0.le (m + 2)
  have := one_sub_pow_succ_pos hz0.le hz1 m; have := one_sub_pow_succ_pos hz0.le hz1 (m + 1)
  have := one_sub_pow_succ_pos hz0.le hz1 (m + 2); positivity

/-- Hole density $\sigma_k(z) = \frac{(1 - z)(1 + z^{k + 1})}{(1 + z)(1 - z^{k + 1})}$
($\sigma_0(z) = 1$). -/
noncomputable def sigma1T (z : ℝ) (k : ℕ) : ℝ :=
  (1 - z) * (1 + z ^ (k + 1)) / ((1 + z) * (1 - z ^ (k + 1)))
/-- Definitional equality for `BoxBallSystem.sigma1T`. -/
lemma sigma1T_def (z : ℝ) (k : ℕ) :
    sigma1T z k = (1 - z) * (1 + z ^ (k + 1)) / ((1 + z) * (1 - z ^ (k + 1))) := by rfl
@[simp, grind =] lemma sigma1T_zero_fugacity (k : ℕ) : sigma1T 0 k = 1 := by simp [sigma1T_def]
/-- Boundary value $\sigma_0(z) = 1$ whenever $z \ne \pm 1$. -/
theorem sigma1T_zero {z : ℝ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) : sigma1T z 0 = 1 := by
  rw [sigma1T_def]; have : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have : 1 + z ≠ 0 := fun h ↦ hz2 (by linarith); simp only [zero_add, pow_one]; field_simp
/-- Strict positivity $\sigma_k(z) > 0$ for $0 \le z < 1$. -/
theorem sigma1T_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) : 0 < sigma1T z k := by
  rw [sigma1T_def]; have := one_sub_pos hz1; have := one_add_pos hz0
  have := one_add_pow_pos hz0 (k + 1); have := one_sub_pow_succ_pos hz0 hz1 k; positivity
/-- Adjacent hole-density difference $\sigma_k - \sigma_{k+1} =
\frac{2(1 - z)^2 z^{k + 1}}{(1 + z)(1 - z^{k + 1})(1 - z^{k + 2})}$. -/
theorem sigma1T_sub_sigma1T_succ {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    sigma1T z k - sigma1T z (k + 1) =
      2 * (1 - z) ^ 2 * z ^ (k + 1) / ((1 + z) * (1 - z ^ (k + 1)) * (1 - z ^ (k + 2))) := by
  rw [sigma1T_def, sigma1T_def]
  have := (one_add_pos hz0).ne'; have := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'; field_simp; ring
/-- Discrete second-difference identity $2 \rho_{k + 1} = (\sigma_k - \sigma_{k + 1}) -
(\sigma_{k + 1} - \sigma_{k + 2})$. -/
theorem two_mul_rho1T_succ_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    2 * rho1T z (k + 1) =
      (sigma1T z k - sigma1T z (k + 1)) - (sigma1T z (k + 1) - sigma1T z (k + 2)) := by
  rw [rho1T_def, sigma1T_sub_sigma1T_succ hz0 hz1 k, sigma1T_sub_sigma1T_succ hz0 hz1 (k + 1)]
  simp only [Nat.add_assoc]
  have := (one_add_pos hz0).ne'; have := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (k + 2)).ne'; field_simp; ring
/-- Antitonicity of the hole density $\sigma_k(z)$ in $k$ for $0 \le z < 1$. -/
theorem sigma1T_antitone {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : Antitone (sigma1T z) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [← sub_nonneg, sigma1T_sub_sigma1T_succ hz0 hz1 k]
  have := one_add_pos hz0; have := one_sub_pow_succ_pos hz0 hz1 k
  have := one_sub_pow_succ_pos hz0 hz1 (k + 1); positivity
/-- Upper bound $\sigma_k(z) \le 1$ for $0 \le z < 1$. -/
theorem sigma1T_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) : sigma1T z k ≤ 1 :=
  sigma1T_zero hz1.ne (by linarith) ▸ sigma1T_antitone hz0 hz1 (Nat.zero_le k)
/-- Strict upper bound $\sigma_k(z) < 1$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem sigma1T_lt_one {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    sigma1T z k < 1 := by
  refine lt_of_le_of_lt (sigma1T_antitone hz.1.le hz.2 hk)
    (sigma1T_zero hz.2.ne (by linarith [hz.1]) ▸ ?_)
  rw [← sub_pos, sigma1T_sub_sigma1T_succ hz.1.le hz.2 0]
  have := one_sub_pow_succ_pos hz.1.le hz.2 0; have := one_sub_pow_succ_pos hz.1.le hz.2 1
  have := one_add_pos hz.1.le; have := one_sub_pos hz.2; have hz0 := hz.1; positivity
/-- Asymptotic limit $\lim_{k \to \infty} \sigma_k(z) = (1 - z) / (1 + z)$ for $0 \le z < 1$. -/
theorem tendsto_sigma1T_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (sigma1T z) atTop (𝓝 ((1 - z) / (1 + z))) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hnum := (tendsto_const_nhds (x := 1 - z)).mul (tendsto_const_nhds (x := (1 : ℝ)).add hp)
  have hden := (tendsto_const_nhds (x := 1 + z)).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hp)
  have hne : (1 + z) * (1 - (0 : ℝ)) ≠ 0 := by simp [(one_add_pos hz0).ne']
  simpa only [add_zero, sub_zero, mul_one] using
    (hnum.div hden hne).congr fun k ↦ (sigma1T_def z k).symm

private lemma sum_range_mul_diff_sub_diff {f : ℕ → ℝ} (hf0 : f 0 = 0) (Δ : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k + 1) * (Δ k - Δ (k + 1)) =
      (∑ k ∈ Finset.range N, (f (k + 1) - f k) * Δ k) - f N * Δ N := by
  induction N with
  | zero => simp [hf0]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma tendsto_deltaSigma_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun k : ℕ ↦ sigma1T z k - sigma1T z (k + 1)) atTop (𝓝 0) := by
  simpa using (tendsto_sigma1T_atTop hz0 hz1).sub
    ((tendsto_sigma1T_atTop hz0 hz1).comp (tendsto_add_atTop_nat 1))

private lemma tendsto_nat_mul_deltaSigma_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (sigma1T z k - sigma1T z (k + 1))) atTop (𝓝 0) := by
  have hp1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hp2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 2)
  have hnum := (tendsto_const_nhds (x := 2 * (1 - z) ^ 2 * z)).mul
    (tendsto_self_mul_const_pow_of_lt_one hz0 hz1)
  have hden := ((tendsto_const_nhds (x := 1 + z)).mul
    (tendsto_const_nhds (x := (1 : ℝ)).sub hp1)).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hp2)
  have hne : (1 + z) * (1 - (0 : ℝ)) * (1 - 0) ≠ 0 := by simp [(one_add_pos hz0).ne']
  have hdiv : Tendsto (fun k : ℕ ↦ 2 * (1 - z) ^ 2 * z * ((k : ℝ) * z ^ k) /
        ((1 + z) * (1 - z ^ (k + 1)) * (1 - z ^ (k + 2)))) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hnum.div hden hne
  exact hdiv.congr fun k ↦ by rw [sigma1T_sub_sigma1T_succ hz0 hz1 k, pow_succ']; ring

/-! ### 3. Effective Velocities and Hole Currents -/

/-- Infinite-capacity effective velocity $v_k(z)$ of a type-$k$ soliton. -/
noncomputable def velInf1T (z : ℝ) (k : ℕ) : ℝ :=
  (1 + z) / (1 - z) * (k : ℝ) -
    2 * z * (1 + z) * (1 - z ^ k) / ((1 - z) ^ 2 * (1 + z ^ (k + 1)))
/-- Definitional equality for `BoxBallSystem.velInf1T`. -/
lemma velInf1T_def (z : ℝ) (k : ℕ) :
    velInf1T z k = (1 + z) / (1 - z) * (k : ℝ) -
      2 * z * (1 + z) * (1 - z ^ k) / ((1 - z) ^ 2 * (1 + z ^ (k + 1))) := by rfl
@[simp, grind =] lemma velInf1T_zero (z : ℝ) : velInf1T z 0 = 0 := by simp [velInf1T_def]
@[simp, grind =] lemma velInf1T_zero_fugacity (k : ℕ) : velInf1T 0 k = k := by simp [velInf1T_def]
/-- Exact value $v_1(z) = (1 - z^2) / (1 + z^2)$ whenever $z \ne 1$. -/
theorem velInf1T_one {z : ℝ} (hz : z ≠ 1) : velInf1T z 1 = (1 - z ^ 2) / (1 + z ^ 2) := by
  rw [velInf1T_def]; have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have hsq : 1 + z ^ 2 ≠ 0 := by positivity
  simp only [Nat.cast_one, mul_one, pow_one, one_add_one_eq_two]; field_simp; ring
/-- Step increment $v_{k + 1} - v_k = \frac{1 - z}{1 + z} \frac{1}{\sigma_k \sigma_{k + 1}}$
for $0 \le z < 1$. -/
theorem velInf1T_succ_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    velInf1T z (k + 1) - velInf1T z k =
      (1 - z) / (1 + z) / (sigma1T z k * sigma1T z (k + 1)) := by
  rw [velInf1T_def, velInf1T_def, sigma1T_def, sigma1T_def]
  have := (one_sub_pos hz1).ne'; have := (one_add_pos hz0).ne'
  have := (one_add_pow_pos hz0 (k + 1)).ne'; have := (one_add_pow_pos hz0 (k + 2)).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 k).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (k + 1)).ne'; push_cast; field_simp; ring
/-- Strict monotonicity of $v_k(z)$ in $k$ for $0 \le z < 1$. -/
theorem velInf1T_strictMono {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : StrictMono (velInf1T z) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← sub_pos, velInf1T_succ_sub hz0 hz1 k]
  have := one_sub_pos hz1; have := one_add_pos hz0
  have := sigma1T_pos hz0 hz1 k; have := sigma1T_pos hz0 hz1 (k + 1); positivity
/-- Positivity $v_k(z) > 0$ for $0 \le z < 1$ and $k \ge 1$. -/
theorem velInf1T_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < velInf1T z k := velInf1T_zero z ▸ velInf1T_strictMono hz0 hz1 hk

/-- Effective velocity $v^{(l)}_k(z) = \frac{1 + z^{l + 1}}{1 - z^{l + 1}} v_{\min(k, l)}(z)$
under capacity-$l$ dynamics. -/
noncomputable def vel1T (l : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) * velInf1T z (min k l)
/-- Definitional equality for `BoxBallSystem.vel1T`. -/
lemma vel1T_def (l : ℕ) (z : ℝ) (k : ℕ) :
    vel1T l z k = (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) * velInf1T z (min k l) := by rfl
@[simp, grind =] lemma vel1T_zero_left (z : ℝ) (k : ℕ) : vel1T 0 z k = 0 := by simp [vel1T_def]
@[simp, grind =] lemma vel1T_zero_right (l : ℕ) (z : ℝ) : vel1T l z 0 = 0 := by simp [vel1T_def]
@[simp, grind =] lemma vel1T_zero_fugacity (l k : ℕ) : vel1T l 0 k = (min k l : ℕ) := by
  simp [vel1T_def]
/-- Identity $v^{(1)}_k(z) = 1$ for $k \ge 1$ and $z \ne \pm 1$. -/
theorem vel1T_one {z : ℝ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) {k : ℕ} (hk : 1 ≤ k) :
    vel1T 1 z k = 1 := by
  rw [vel1T_def, min_eq_right hk, velInf1T_one hz1]; have : 1 + z ^ 2 ≠ 0 := by positivity
  have : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero (sub_ne_zero.2 hz1.symm) fun h ↦ hz2 (by linarith)
  field_simp
/-- Positivity $v^{(l)}_k(z) > 0$ for $l \ge 1$, $k \ge 1$, and $0 \le z < 1$. -/
theorem vel1T_pos {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {k : ℕ}
    (hk : 1 ≤ k) : 0 < vel1T l z k := by
  rw [vel1T_def]; have := one_add_pow_pos hz0 (l + 1)
  have := one_sub_pow_succ_pos hz0 hz1 l; have := velInf1T_pos hz0 hz1 (le_min hk hl); positivity
/-- Saturation $v^{(l)}_k(z) = v^{(l)}_{\min(k, l)}(z)$. -/
theorem vel1T_eq_vel1T_min (l : ℕ) (z : ℝ) (k : ℕ) : vel1T l z k = vel1T l z (min k l) := by
  simp only [vel1T_def, min_assoc, min_self]
/-- Saturation $v^{(l)}_k(z) = v^{(l)}_l(z)$ whenever $l \le k$. -/
theorem vel1T_eq_of_le {l k : ℕ} (hlk : l ≤ k) (z : ℝ) : vel1T l z k = vel1T l z l := by
  rw [vel1T_def, vel1T_def, min_eq_right hlk, min_self]
/-- Infinite-capacity limit $\lim_{l \to \infty} v^{(l)}_k(z) = v_k(z)$ for $0 \le z < 1$. -/
theorem tendsto_vel1T_atTop_left {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    Tendsto (fun l ↦ vel1T l z k) atTop (𝓝 (velInf1T z k)) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hrat : Tendsto (fun l : ℕ ↦ (1 + z ^ (l + 1)) / (1 - z ^ (l + 1))) atTop (𝓝 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ)).add hp).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub hp) (by norm_num)
  have hmul : Tendsto (fun l : ℕ ↦ (1 + z ^ (l + 1)) / (1 - z ^ (l + 1)) * velInf1T z k)
      atTop (𝓝 (velInf1T z k)) := by simpa using hrat.mul tendsto_const_nhds
  exact hmul.congr' ((eventually_ge_atTop k).mono fun l hkl ↦ by
    dsimp only; rw [vel1T_def, min_eq_left hkl])
/-- Hole-density sum formula $v^{(l)}_i = \sum_{k=1}^{\min(l, i)}
\frac{\sigma_l}{\sigma_{k - 1}\sigma_k}$ for $0 \le z < 1$. -/
theorem vel1T_eq_sum_sigma (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i : ℕ) :
    vel1T l z i =
      ∑ k ∈ Finset.Icc 1 (min l i), sigma1T z l / (sigma1T z (k - 1) * sigma1T z k) := by
  rw [vel1T_def, min_comm i l]
  have htel : ∀ m : ℕ, velInf1T z m =
      (1 - z) / (1 + z) * ∑ k ∈ Finset.Icc 1 m, 1 / (sigma1T z (k - 1) * sigma1T z k) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.add_sub_cancel, mul_add, ← ih]
      have := velInf1T_succ_sub hz0 hz1 m
      linarith [show (1 - z) / (1 + z) * (1 / (sigma1T z m * sigma1T z (m + 1))) =
        (1 - z) / (1 + z) / (sigma1T z m * sigma1T z (m + 1)) by ring]
  rw [htel (min l i), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sigma1T_def z l]
  have := (one_add_pos hz0).ne'; have := (one_sub_pos hz1).ne'
  have := (one_add_pow_pos hz0 (l + 1)).ne'; have := (one_sub_pow_succ_pos hz0 hz1 l).ne'
  have := (sigma1T_pos hz0 hz1 (k - 1)).ne'; have := (sigma1T_pos hz0 hz1 k).ne'; field_simp

/-- Hole current $j^{(l)\mathrm{hole}}_i(z) = \sigma_i(z) v^{(l)}_i(z)$. -/
noncomputable def holeCurrent1T (l : ℕ) (z : ℝ) (i : ℕ) : ℝ := sigma1T z i * vel1T l z i
/-- Definitional equality for `BoxBallSystem.holeCurrent1T`. -/
lemma holeCurrent1T_def (l : ℕ) (z : ℝ) (i : ℕ) :
    holeCurrent1T l z i = sigma1T z i * vel1T l z i := by rfl
@[simp, grind =] lemma holeCurrent1T_zero_left (z : ℝ) (i : ℕ) : holeCurrent1T 0 z i = 0 := by
  simp [holeCurrent1T_def]
@[simp, grind =] lemma holeCurrent1T_zero_right (l : ℕ) (z : ℝ) : holeCurrent1T l z 0 = 0 := by
  simp [holeCurrent1T_def]
@[simp, grind =] lemma holeCurrent1T_zero_fugacity (l i : ℕ) :
    holeCurrent1T l 0 i = (min i l : ℕ) := by simp [holeCurrent1T_def]
/-- Hole-density sum representation
$\sigma_i v^{(l)}_i = \sum_{k=1}^{\min(l,i)} \frac{\sigma_i \sigma_l}{\sigma_{k-1}\sigma_k}$. -/
theorem holeCurrent1T_eq_sum_sigma (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i : ℕ) :
    holeCurrent1T l z i =
      ∑ k ∈ Finset.Icc 1 (min l i),
        sigma1T z i * sigma1T z l / (sigma1T z (k - 1) * sigma1T z k) := by
  rw [holeCurrent1T_def, vel1T_eq_sum_sigma l hz0 hz1 i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Symmetry $\sigma_i v^{(l)}_i = \sigma_l v^{(i)}_l$ of the hole current. -/
theorem holeCurrent1T_comm (l i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    holeCurrent1T l z i = holeCurrent1T i z l := by
  rw [holeCurrent1T_eq_sum_sigma l hz0 hz1 i, holeCurrent1T_eq_sum_sigma i hz0 hz1 l, min_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Capacity-$1$ hole current equals $\sigma_i(z)$ for $i \ge 1$ and $z \ne \pm 1$. -/
theorem holeCurrent1T_one_left {z : ℝ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) {i : ℕ} (hi : 1 ≤ i) :
    holeCurrent1T 1 z i = sigma1T z i := by
  rw [holeCurrent1T_def, vel1T_one hz1 hz2 hi, mul_one]

/-! ### 4. Pseudoenergies, Mode Occupancies, Free Energy Terms, and Variance Weight -/

/-- TBA fugacity ratio $y_k(z) = \rho_k(z) / \sigma_k(z) = e^{-\bar\epsilon_k(z)}$. -/
noncomputable def y1T (z : ℝ) (k : ℕ) : ℝ := rho1T z k / sigma1T z k
/-- Definitional equality for `BoxBallSystem.y1T`. -/
lemma y1T_def (z : ℝ) (k : ℕ) : y1T z k = rho1T z k / sigma1T z k := by rfl
@[simp, grind =] lemma y1T_zero (z : ℝ) : y1T z 0 = 0 := by simp [y1T_def]
@[simp, grind =] lemma y1T_zero_fugacity (k : ℕ) : y1T 0 k = 0 := by simp [y1T_def]
/-- Simplified rational expression $y_k(z) = \frac{z^k(1-z)^2}{(1-z^k)(1-z^{k+2})}$ for
$0 \le z < 1$ and $k \ge 1$. -/
theorem y1T_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {k : ℕ} (hk : 1 ≤ k) :
    y1T z k = z ^ k * (1 - z) ^ 2 / ((1 - z ^ k) * (1 - z ^ (k + 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [y1T_def, rho1T_def, sigma1T_def]
  have := (one_sub_pos hz1).ne'; have := (one_add_pos hz0).ne'
  have := (one_add_pow_pos hz0 (m + 2)).ne'; have := (one_sub_pow_succ_pos hz0 hz1 m).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (m + 1)).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 (m + 2)).ne'; field_simp
/-- Nonnegativity $y_k(z) \ge 0$ for $0 \le z < 1$. -/
theorem y1T_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) : 0 ≤ y1T z k :=
  div_nonneg (rho1T_nonneg hz0 hz1 k) (sigma1T_pos hz0 hz1 k).le
/-- Strict positivity $y_k(z) > 0$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem y1T_pos {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) : 0 < y1T z k :=
  div_pos (rho1T_pos hz hk) (sigma1T_pos hz.1.le hz.2 k)

/-- Mean TBA pseudoenergy $\bar\epsilon_k(z) = -\ln(\rho_k(z) / \sigma_k(z))$. -/
noncomputable def pseudoEnergy1T (z : ℝ) (k : ℕ) : ℝ := -Real.log (y1T z k)
/-- Definitional equality for `BoxBallSystem.pseudoEnergy1T`. -/
lemma pseudoEnergy1T_def (z : ℝ) (k : ℕ) : pseudoEnergy1T z k = -Real.log (y1T z k) := by rfl
@[simp, grind =] lemma pseudoEnergy1T_zero (z : ℝ) : pseudoEnergy1T z 0 = 0 := by
  simp [pseudoEnergy1T_def]
@[simp, grind =] lemma pseudoEnergy1T_zero_fugacity (k : ℕ) : pseudoEnergy1T 0 k = 0 := by
  simp [pseudoEnergy1T_def]
/-- Exponential identity $e^{-\bar\epsilon_k(z)} = y_k(z)$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem exp_neg_pseudoEnergy1T {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-pseudoEnergy1T z k) = y1T z k := by
  rw [pseudoEnergy1T_def, neg_neg]; exact Real.exp_log (y1T_pos hz hk)
/-- Exponential identity $e^{\bar\epsilon_k(z)} = y_k(z)^{-1}$ for $z \in (0, 1)$ and
$k \ge 1$. -/
theorem exp_pseudoEnergy1T {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (pseudoEnergy1T z k) = (y1T z k)⁻¹ := by
  rw [pseudoEnergy1T_def, Real.exp_neg, Real.exp_log (y1T_pos hz hk)]

/-- TBA fermionic mode occupancy $n_k(z) = \rho_k(z) / (\rho_k(z) + \sigma_k(z))$. -/
noncomputable def modeOccupancy1T (z : ℝ) (k : ℕ) : ℝ := rho1T z k / (rho1T z k + sigma1T z k)
/-- Definitional equality for `BoxBallSystem.modeOccupancy1T`. -/
lemma modeOccupancy1T_def (z : ℝ) (k : ℕ) :
    modeOccupancy1T z k = rho1T z k / (rho1T z k + sigma1T z k) := by rfl
@[simp, grind =] lemma modeOccupancy1T_zero (z : ℝ) : modeOccupancy1T z 0 = 0 := by
  simp [modeOccupancy1T_def]
@[simp, grind =] lemma modeOccupancy1T_zero_fugacity (k : ℕ) : modeOccupancy1T 0 k = 0 := by
  simp [modeOccupancy1T_def]
/-- Relation $n_k(z) = (1 + y_k(z)^{-1})^{-1}$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem modeOccupancy1T_eq_inv_one_add_inv_y1T {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ}
    (hk : 1 ≤ k) : modeOccupancy1T z k = (1 + (y1T z k)⁻¹)⁻¹ := by
  rw [modeOccupancy1T_def, y1T_def]
  have := (rho1T_pos hz hk).ne'; have := (sigma1T_pos hz.1.le hz.2 k).ne'; field_simp
/-- Relation $n_k(z) = (1 + e^{\bar\epsilon_k(z)})^{-1}$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem modeOccupancy1T_eq_inv_one_add_exp {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ}
    (hk : 1 ≤ k) : modeOccupancy1T z k = (1 + Real.exp (pseudoEnergy1T z k))⁻¹ := by
  rw [exp_pseudoEnergy1T hz hk]; exact modeOccupancy1T_eq_inv_one_add_inv_y1T hz hk

/-- Single-species fermionic free energy term $-\ln(1 + y_k(z))$. -/
noncomputable def fermionicFreeEnergyTerm (z : ℝ) (k : ℕ) : ℝ := -Real.log (1 + y1T z k)
/-- Definitional equality for `BoxBallSystem.fermionicFreeEnergyTerm`. -/
lemma fermionicFreeEnergyTerm_def (z : ℝ) (k : ℕ) :
    fermionicFreeEnergyTerm z k = -Real.log (1 + y1T z k) := by rfl
@[simp, grind =] lemma fermionicFreeEnergyTerm_zero (z : ℝ) :
    fermionicFreeEnergyTerm z 0 = 0 := by simp [fermionicFreeEnergyTerm_def]
@[simp, grind =] lemma fermionicFreeEnergyTerm_zero_fugacity (k : ℕ) :
    fermionicFreeEnergyTerm 0 k = 0 := by simp [fermionicFreeEnergyTerm_def]
/-- Expression $-\ln(1 + y_k(z)) = -\ln(1 + e^{-\bar\epsilon_k(z)})$ for $z \in (0, 1)$ and
$k \ge 1$. -/
theorem fermionicFreeEnergyTerm_eq {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    fermionicFreeEnergyTerm z k = -Real.log (1 + Real.exp (-pseudoEnergy1T z k)) := by
  rw [fermionicFreeEnergyTerm_def, exp_neg_pseudoEnergy1T hz hk]
/-- Variance weight $(1 + e^{\bar\epsilon_k}) / \sigma_k = (\rho_k + \sigma_k) /
(\rho_k \sigma_k)$ for $z \in (0, 1)$ and $k \ge 1$. -/
theorem diagonal_variance_weight {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 + Real.exp (pseudoEnergy1T z k)) / sigma1T z k =
      (rho1T z k + sigma1T z k) / (rho1T z k * sigma1T z k) := by
  rw [exp_pseudoEnergy1T hz hk, y1T_def]
  have := (rho1T_pos hz hk).ne'; have := (sigma1T_pos hz.1.le hz.2 k).ne'; field_simp

/-! ### 5. Generalized TBA Observables, Ball Current, and TBA Velocity Equation -/

/-- Mean ball current $j^{(l)}(z) = \frac{z}{1 - z} - (l + 1)\frac{z^{l + 1}}{1 - z^{l + 1}}$
under capacity-$l$ BBS dynamics. -/
noncomputable def ballCurrent1T (l : ℕ) (z : ℝ) : ℝ :=
  z / (1 - z) - (l + 1 : ℝ) * z ^ (l + 1) / (1 - z ^ (l + 1))
/-- Definitional equality for `BoxBallSystem.ballCurrent1T`. -/
lemma ballCurrent1T_def (l : ℕ) (z : ℝ) :
    ballCurrent1T l z = z / (1 - z) - (l + 1 : ℝ) * z ^ (l + 1) / (1 - z ^ (l + 1)) := by rfl
@[simp, grind =] lemma ballCurrent1T_zero (z : ℝ) : ballCurrent1T 0 z = 0 := by
  simp [ballCurrent1T_def]
@[simp, grind =] lemma ballCurrent1T_zero_fugacity (l : ℕ) : ballCurrent1T l 0 = 0 := by
  simp [ballCurrent1T_def]
/-- Capacity-$1$ ball current equals ball density: $j^{(1)}(z) = p(z) = z / (1 + z)$ whenever
$z \ne \pm 1$. -/
theorem ballCurrent1T_one {z : ℝ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    ballCurrent1T 1 z = fugacityDensity z := by
  rw [ballCurrent1T_def, fugacityDensity_def]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have h1pz : 1 + z ≠ 0 := fun h ↦ hz2 (by linarith)
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; exact mul_ne_zero h1z h1pz
  norm_num; field_simp; ring
/-- Expression $j^{(l)}(z) = \frac{1}{2}\bigl(l - \frac{1 - z}{1 + z} v^{(l)}_l(z)\bigr)$ for
$0 \le z < 1$. -/
theorem ballCurrent1T_eq_half_sub (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ballCurrent1T l z = ((l : ℝ) - (1 - z) / (1 + z) * vel1T l z l) / 2 := by
  rw [ballCurrent1T_def, vel1T_def, velInf1T_def, min_self]
  have := (one_sub_pos hz1).ne'; have := (one_add_pos hz0).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 l).ne'; have := (one_add_pow_pos hz0 (l + 1)).ne'
  field_simp; ring

private lemma one_sub_pow_mul_ballCurrent1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - z ^ (l + 1)) * ballCurrent1T l z =
      ∑ k ∈ Finset.range l, (z ^ (k + 1) - z ^ (l + 1)) := by
  rw [ballCurrent1T_def, mul_sub, show (1 - z ^ (l + 1)) * (z / (1 - z)) =
      z * ((1 - z ^ (l + 1)) / (1 - z)) from by ring,
    show (1 - z ^ (l + 1)) / (1 - z) = ∑ k ∈ Finset.range (l + 1), z ^ k from by
      rw [geom_sum_eq hz1.ne (l + 1)]; field_simp [sub_ne_zero.2 hz1.ne]; ring,
    mul_div_cancel₀ _ (one_sub_pow_succ_pos hz0 hz1 l).ne', Finset.mul_sum,
    show (l + 1 : ℝ) * z ^ (l + 1) = ∑ _k ∈ Finset.range (l + 1), z ^ (l + 1) from by
      simp [Nat.cast_add], ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  simp only [pow_succ', sub_self, add_zero]

/-- Strict positivity $0 < j^{(l)}(z)$ for $l \ge 1$ and $z \in (0, 1)$. -/
theorem ballCurrent1T_pos {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    0 < ballCurrent1T l z := by
  have hz0 := hz.1; have hz1 := hz.2; have h1mzl := one_sub_pow_succ_pos hz0.le hz1 l
  refine pos_of_mul_pos_right (one_sub_pow_mul_ballCurrent1T l hz0.le hz1 ▸ Finset.sum_pos'
    (fun k hk ↦ sub_nonneg.2 (pow_le_pow_of_le_one hz0.le hz1.le
      (Nat.succ_le_succ (Finset.mem_range.1 hk).le))) ⟨0, Finset.mem_range.2 hl, ?_⟩) h1mzl.le
  have h1ml := one_sub_pow_succ_pos hz0.le hz1 (l - 1); rw [show l - 1 + 1 = l by omega] at h1ml
  rw [show z ^ (0 + 1) - z ^ (l + 1) = z * (1 - z ^ l) by rw [pow_succ']; ring]
  exact mul_pos hz0 h1ml

/-- Strict upper bound $j^{(l)}(z) < l$ for $l \ge 1$ and $z \in (0, 1)$. -/
theorem ballCurrent1T_lt {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    ballCurrent1T l z < l := by
  have hz0 := hz.1; have hz1 := hz.2; have h1mzl := one_sub_pow_succ_pos hz0.le hz1 l
  have hlt : ∑ k ∈ Finset.range l, (z ^ (k + 1) - z ^ (l + 1)) <
      ∑ _k ∈ Finset.range l, (1 - z ^ (l + 1)) := Finset.sum_lt_sum
    (fun k _ ↦ sub_le_sub_right (pow_le_one₀ hz0.le hz1.le) _)
    ⟨0, Finset.mem_range.2 hl, by simpa using hz1⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← one_sub_pow_mul_ballCurrent1T l hz0.le hz1, mul_comm (l : ℝ)] at hlt
  exact (mul_lt_mul_iff_right₀ h1mzl).1 hlt

/-- Infinite-capacity limit $\lim_{l \to \infty} j^{(l)}(z) = z / (1 - z)$ for $0 \le z < 1$. -/
theorem tendsto_ballCurrent1T_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun l ↦ ballCurrent1T l z) atTop (𝓝 (z / (1 - z))) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hnp := (tendsto_self_mul_const_pow_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun l : ℕ ↦ (l + 1 : ℝ) * z ^ (l + 1) / (1 - z ^ (l + 1)))
      atTop (𝓝 0) := by
    simpa [Pi.div_def] using (hnp.div (tendsto_const_nhds (x := (1 : ℝ)).sub hp)
      (by norm_num)).congr fun l ↦ by simp [Nat.cast_add, Nat.cast_one]
  have hlim : Tendsto (fun l : ℕ ↦ z / (1 - z) - (l + 1 : ℝ) * z ^ (l + 1) / (1 - z ^ (l + 1)))
      atTop (𝓝 (z / (1 - z))) := by simpa using tendsto_const_nhds.sub hdiv
  exact hlim.congr fun l ↦ (ballCurrent1T_def l z).symm

/-- Generalized TBA observable
$\eta^{(l)}_j(z) = \sum_{k=1}^{\infty} \min(j, k) \rho_k(z) v^{(l)}_k(z)$. -/
noncomputable def eta1T (l j : ℕ) (z : ℝ) : ℝ :=
  ∑' k, ((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1)
/-- Definitional equality for `BoxBallSystem.eta1T`. -/
lemma eta1T_def (l j : ℕ) (z : ℝ) :
    eta1T l j z = ∑' k, ((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1) := by rfl
@[simp, grind =] lemma eta1T_zero_left (j : ℕ) (z : ℝ) : eta1T 0 j z = 0 := by simp [eta1T_def]
@[simp, grind =] lemma eta1T_zero_right (l : ℕ) (z : ℝ) : eta1T l 0 z = 0 := by simp [eta1T_def]
@[simp, grind =] lemma eta1T_zero_fugacity (l j : ℕ) : eta1T l j 0 = 0 := by simp [eta1T_def]

private lemma sum_Ico_sigma_sub (z : ℝ) {m j : ℕ} (hmj : m ≤ j) :
    ∑ k ∈ Finset.Ico m j, (sigma1T z k - sigma1T z (k + 1)) = sigma1T z m - sigma1T z j := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub' (fun t ↦ sigma1T z (m + t)) (j - m)
  simp only [add_zero, Nat.add_sub_cancel' hmj] at h; simpa only [Nat.add_assoc] using h

private lemma sum_Icc_min_div_sigma (l j : ℕ) (z : ℝ) :
    ∑ m ∈ Finset.Icc 1 l,
      (((min m j : ℕ) : ℝ) / sigma1T z m - ((min (m - 1) j : ℕ) : ℝ) / sigma1T z (m - 1)) =
      ((min l j : ℕ) : ℝ) / sigma1T z l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) from by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring

private lemma sum_range_shifted_min_diff {z : ℝ} (m j N : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hjN : j ≤ N) :
    ∑ k ∈ Finset.range N,
      (if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) *
        ((sigma1T z k - sigma1T z (k + 1)) - (sigma1T z (k + 1) - sigma1T z (k + 2))) =
      ((min j m : ℕ) : ℝ) * (sigma1T z (m - 1) - sigma1T z m) +
        (if m ≤ j then sigma1T z m - sigma1T z j else 0) -
        (j : ℝ) * (sigma1T z N - sigma1T z (N + 1)) := by
  let Δ : ℕ → ℝ := fun k ↦ sigma1T z k - sigma1T z (k + 1)
  let g : ℕ → ℝ := fun n ↦ if m ≤ n then ((min j n : ℕ) : ℝ) else 0
  rw [show ∑ k ∈ Finset.range N, _ = ∑ k ∈ Finset.range N, g (k + 1) * (Δ k - Δ (k + 1)) from rfl,
    sum_range_mul_diff_sub_diff (by simp [g, show ¬ m ≤ 0 by omega]) Δ N,
    show g N = j from by simp [g, hmN, hjN]]; congr 1
  have hpoint : ∀ k, (g (k + 1) - g k) * Δ k =
      (if k = m - 1 then ((min j m : ℕ) : ℝ) * Δ (m - 1) else 0) +
        (if k ∈ Finset.Ico m j then Δ k else 0) := by
    intro k; dsimp only [g]; simp only [Finset.mem_Ico]; by_cases hk : k = m - 1
    · subst hk; simp [show ¬ m ≤ m - 1 by omega, show m - 1 + 1 = m by omega]
    · by_cases hkI : m ≤ k ∧ k < j
      · simp only [hk, ↓reduceIte, show m ≤ k + 1 by omega, hkI, and_self,
          min_eq_right hkI.2.le, min_eq_right (Nat.add_one_le_of_lt hkI.2),
          Nat.cast_add, Nat.cast_one]; ring
      · have h0 : (if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) -
            (if m ≤ k then ((min j k : ℕ) : ℝ) else 0) = 0 := by
          split_ifs with ha hb <;> first | omega | exact sub_self 0 |
            simp [min_eq_left (by omega : j ≤ k), min_eq_left (by omega : j ≤ k + 1)]
        rw [h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkI h).elim, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range.2 (by omega : m - 1 < N), ↓reduceIte,
    show Δ (m - 1) = sigma1T z (m - 1) - sigma1T z m from by
      simp [Δ, show m - 1 + 1 = m by omega]]
  congr 1; rw [Finset.sum_ite_mem]; split_ifs with hmj
  · rw [Finset.inter_eq_right.2 fun k hk ↦
      Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hjN)]
    exact sum_Ico_sigma_sub z hmj
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.inter_empty, Finset.sum_empty]

private lemma sum_range_min_mul_rho1T_mul_vel1T (l j N : ℕ) (hjN : j ≤ N) (hlN : l ≤ N)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, ((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1) =
      (kappaBare l j - holeCurrent1T l z j) / 2 -
        (j : ℝ) * vel1T l z l * (sigma1T z N - sigma1T z (N + 1)) / 2 := by
  let Δ : ℕ → ℝ := fun k ↦ sigma1T z k - sigma1T z (k + 1)
  have hspos : ∀ n, sigma1T z n ≠ 0 := fun n ↦ (sigma1T_pos hz0 hz1 n).ne'
  have hvel : ∀ k : ℕ, vel1T l z (k + 1) = ∑ m ∈ Finset.Icc 1 l,
      (if m ≤ k + 1 then sigma1T z l / (sigma1T z (m - 1) * sigma1T z m) else 0) := by
    intro k; rw [vel1T_eq_sum_sigma l hz0 hz1 (k + 1), ← Finset.sum_filter]
    congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have hterm : ∀ k : ℕ, 2 * (((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1)) =
      ∑ m ∈ Finset.Icc 1 l, sigma1T z l / (sigma1T z (m - 1) * sigma1T z m) *
        ((if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) * (Δ k - Δ (k + 1))) := by
    intro k
    rw [show 2 * (((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1)) =
        ((min j (k + 1) : ℕ) : ℝ) * (2 * rho1T z (k + 1)) * vel1T l z (k + 1) from by ring,
      two_mul_rho1T_succ_eq hz0 hz1 k, hvel k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  suffices 2 * ∑ k ∈ Finset.range N,
      ((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1) =
        (kappaBare l j - holeCurrent1T l z j) - (j : ℝ) * vel1T l z l * Δ N by linarith
  rw [Finset.mul_sum]; simp_rw [hterm]; rw [Finset.sum_comm]
  have hsplit : ∀ m ∈ Finset.Icc 1 l, ∑ k ∈ Finset.range N,
      sigma1T z l / (sigma1T z (m - 1) * sigma1T z m) *
        ((if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) * (Δ k - Δ (k + 1))) =
      sigma1T z l * (((min m j : ℕ) : ℝ) / sigma1T z m -
          ((min (m - 1) j : ℕ) : ℝ) / sigma1T z (m - 1)) -
        (if m ≤ j then sigma1T z j * sigma1T z l / (sigma1T z (m - 1) * sigma1T z m) else 0) -
        (j : ℝ) * Δ N * (sigma1T z l / (sigma1T z (m - 1) * sigma1T z m)) := by
    intro m hm; rcases Finset.mem_Icc.1 hm with ⟨hm1, hml⟩
    rw [← Finset.mul_sum, sum_range_shifted_min_diff m j N hm1 (hml.trans hlN) hjN]
    have hsm := hspos m; have hsm1 := hspos (m - 1)
    split_ifs with hmj
    · rw [min_eq_right hmj, min_eq_left hmj, min_eq_left (by omega : m - 1 ≤ j),
        Nat.cast_sub hm1, Nat.cast_one]; field_simp; ring
    · rw [min_eq_left (by omega : j ≤ m), min_eq_right (by omega : j ≤ m),
        min_eq_right (by omega : j ≤ m - 1)]; field_simp; ring
  rw [Finset.sum_congr rfl hsplit]; simp_rw [Finset.sum_sub_distrib]; congr 1
  · congr 1
    · rw [← Finset.mul_sum, sum_Icc_min_div_sigma, mul_div_cancel₀ _ (hspos l), kappaBare_def,
        min_comm l j]
    · rw [holeCurrent1T_eq_sum_sigma l hz0 hz1 j, ← Finset.sum_filter]
      congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  · rw [← Finset.mul_sum, vel1T_eq_sum_sigma l hz0 hz1 l, min_self]; ring

private lemma rho1T_mul_vel1T_nonneg (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    0 ≤ rho1T z (k + 1) * vel1T l z (k + 1) := mul_nonneg (rho1T_nonneg hz0 hz1 (k + 1)) <| by
  cases l with | zero => simp | succ l => exact (vel1T_pos l.succ_pos hz0 hz1 k.succ_pos).le

/-- Infinite-sum evaluation of the generalized TBA observable $\eta^{(l)}_j(z)$. -/
theorem hasSum_eta1T (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ ((min j (k + 1) : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1))
      ((kappaBare l j - holeCurrent1T l z j) / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (rho1T_mul_vel1T_nonneg l hz0 hz1 k)]
  have hlim : Tendsto (fun N : ℕ ↦ (kappaBare l j - holeCurrent1T l z j) / 2 -
        (j : ℝ) * vel1T l z l * (sigma1T z N - sigma1T z (N + 1)) / 2)
      atTop (𝓝 ((kappaBare l j - holeCurrent1T l z j) / 2)) := by
    simpa using (tendsto_const_nhds (x := (kappaBare l j - holeCurrent1T l z j) / 2)).sub
      (((tendsto_const_nhds (x := (j : ℝ) * vel1T l z l)).mul
        (tendsto_deltaSigma_atTop hz0 hz1)).div_const 2)
  exact hlim.congr' ((eventually_ge_atTop (max j l)).mono fun N hN ↦
    (sum_range_min_mul_rho1T_mul_vel1T l j N (le_of_max_le_left hN)
      (le_of_max_le_right hN) hz0 hz1).symm)

/-- Closed-form identity $\eta^{(l)}_j(z) = \frac{1}{2}(\kappa^{(l)}_j - \sigma_j v^{(l)}_j)$
for $0 \le z < 1$. -/
theorem eta1T_eq (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    eta1T l j z = (kappaBare l j - holeCurrent1T l z j) / 2 := by
  rw [eta1T_def, (hasSum_eta1T l j hz0 hz1).tsum_eq]

/-- Symmetry $\eta^{(l)}_j(z) = \eta^{(j)}_l(z)$ of the generalized TBA observable. -/
theorem eta1T_comm (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    eta1T l j z = eta1T j l z := by
  rw [eta1T_eq l j hz0 hz1, eta1T_eq j l hz0 hz1, kappaBare_comm, holeCurrent1T_comm l j hz0 hz1]

/-- Hole density in terms of $\eta^{(1)}_j$: $\sigma_j = 1 - 2 \eta^{(1)}_j$ for $0 \le z < 1$. -/
theorem sigma1T_eq_one_sub_two_mul_eta1T_one (j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    sigma1T z j = 1 - 2 * eta1T 1 j z := by
  rw [eta1T_eq 1 j hz0 hz1]
  cases j with
  | zero => simp [sigma1T_zero hz1.ne (by linarith)]
  | succ j =>
    rw [show kappaBare 1 (j + 1) = 1 from by simp [kappaBare_def],
      holeCurrent1T_one_left hz1.ne (by linarith) (Nat.succ_pos j)]; ring

/-- TBA hole-density relation $\sum_{k=1}^{\infty} M_{i,k} \rho_k = 1 - \sigma_i$. -/
theorem hasSum_mul_rho1T_eq_sigma1T (i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ kernelM i (k + 1) * rho1T z (k + 1)) (1 - sigma1T z i) := by
  have h := (hasSum_eta1T 1 i hz0 hz1).mul_left 2
  rw [show 2 * ((kappaBare 1 i - holeCurrent1T 1 z i) / 2) = 1 - sigma1T z i from by
    rw [← eta1T_eq 1 i hz0 hz1, sigma1T_eq_one_sub_two_mul_eta1T_one i hz0 hz1]; ring] at h
  exact h.congr_fun fun k ↦ by
    rw [kernelM_def, vel1T_one hz1.ne (by linarith) (Nat.succ_pos k)]; ring

/-- Hole density in terms of the soliton-density sum:
$\sigma_i = 1 - \sum_{k=1}^{\infty} M_{i,k} \rho_k$. -/
theorem sigma1T_eq_one_sub_tsum (i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    sigma1T z i = 1 - ∑' k, kernelM i (k + 1) * rho1T z (k + 1) := by
  rw [(hasSum_mul_rho1T_eq_sigma1T i hz0 hz1).tsum_eq]; ring

private lemma tendsto_half_sub_sigma_mul_vel1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun N : ℕ ↦ ((l : ℝ) - sigma1T z N * vel1T l z l) / 2)
      atTop (𝓝 (ballCurrent1T l z)) := by
  rw [ballCurrent1T_eq_half_sub l hz0 hz1]
  exact (tendsto_const_nhds.sub
    ((tendsto_sigma1T_atTop hz0 hz1).mul tendsto_const_nhds)).div_const 2

/-- Limit $\lim_{j \to \infty} \eta^{(l)}_j(z) = j^{(l)}(z)$ for $0 \le z < 1$. -/
theorem tendsto_eta1T_atTop (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun j ↦ eta1T l j z) atTop (𝓝 (ballCurrent1T l z)) :=
  (tendsto_half_sub_sigma_mul_vel1T l hz0 hz1).congr'
    ((eventually_ge_atTop l).mono fun j hlj ↦ by
      dsimp only; rw [eta1T_eq l j hz0 hz1, kappaBare_def, min_eq_right hlj,
        holeCurrent1T_def, vel1T_eq_of_le hlj z])

/-- Ball-density limit $\lim_{j \to \infty} \eta^{(1)}_j(z) = p(z)$ for $0 \le z < 1$. -/
theorem tendsto_eta1T_one_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun j ↦ eta1T 1 j z) atTop (𝓝 (fugacityDensity z)) := by
  rw [← ballCurrent1T_one hz1.ne (by linarith)]; exact tendsto_eta1T_atTop 1 hz0 hz1

/-- Mean ball current sum rule
$j^{(l)}(z) = \sum_{k=1}^{\infty} k \rho_k(z) v^{(l)}_k(z)$ for $0 \le z < 1$. -/
theorem hasSum_ballCurrent1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ ((k + 1 : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1))
      (ballCurrent1T l z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (rho1T_mul_vel1T_nonneg l hz0 hz1 k)]
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (sigma1T z N - sigma1T z (N + 1)) * (vel1T l z l / 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_nat_mul_deltaSigma_atTop hz0 hz1).mul tendsto_const_nhds
  have hlim : Tendsto (fun N : ℕ ↦ ((l : ℝ) - sigma1T z N * vel1T l z l) / 2 -
        (N : ℝ) * (sigma1T z N - sigma1T z (N + 1)) * (vel1T l z l / 2))
      atTop (𝓝 (ballCurrent1T l z)) := by
    simpa using (tendsto_half_sub_sigma_mul_vel1T l hz0 hz1).sub h2
  refine hlim.congr' ((eventually_ge_atTop l).mono fun N hlN ↦ ?_)
  dsimp only; have hfin := sum_range_min_mul_rho1T_mul_vel1T l N N le_rfl hlN hz0 hz1
  rw [Finset.sum_congr rfl
      (g := fun k ↦ ((k + 1 : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1)) fun k hk ↦ by
    rw [min_eq_right (Nat.succ_le_of_lt (Finset.mem_range.1 hk))]] at hfin
  rw [hfin, kappaBare_def, min_eq_right hlN, holeCurrent1T_def, vel1T_eq_of_le hlN z]; ring

/-- Series form $j^{(l)}(z) = \sum_{k=1}^{\infty} k \rho_k(z) v^{(l)}_k(z)$. -/
theorem ballCurrent1T_eq_tsum (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ballCurrent1T l z = ∑' k, ((k + 1 : ℕ) : ℝ) * rho1T z (k + 1) * vel1T l z (k + 1) :=
  (hasSum_ballCurrent1T l hz0 hz1).tsum_eq.symm

/-- TBA velocity equation $\sum_{k=1}^{\infty} M_{i,k}(v^{(l)}_i - v^{(l)}_k)\rho_k =
v^{(l)}_i - \kappa^{(l)}_i$ for $0 \le z < 1$. -/
theorem hasSum_velocities_tba (l i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ kernelM i (k + 1) * (vel1T l z i - vel1T l z (k + 1)) * rho1T z (k + 1))
      (vel1T l z i - kappaBare l i) := by
  have hsub := ((hasSum_mul_rho1T_eq_sigma1T i hz0 hz1).mul_left (vel1T l z i)).sub
    ((hasSum_eta1T l i hz0 hz1).mul_left 2)
  rw [show vel1T l z i * (1 - sigma1T z i) - 2 * ((kappaBare l i - holeCurrent1T l z i) / 2) =
    vel1T l z i - kappaBare l i from by rw [holeCurrent1T_def]; ring] at hsub
  exact hsub.congr_fun fun k ↦ by rw [kernelM_def]; ring

/-- Effective velocity equation in `tsum` form:
$v^{(l)}_i = \kappa^{(l)}_i + \sum_{k=1}^{\infty} M_{i,k}(v^{(l)}_i - v^{(l)}_k)\rho_k$. -/
theorem vel1T_eq_kappaBare_add_tsum (l i : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    vel1T l z i = kappaBare l i +
        ∑' k, kernelM i (k + 1) * (vel1T l z i - vel1T l z (k + 1)) * rho1T z (k + 1) := by
  rw [(hasSum_velocities_tba l i hz0 hz1).tsum_eq]; ring

end BoxBallSystem

end Papers.arxiv_2201_13126
