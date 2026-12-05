module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08263.Optimization
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Contact-less Material Probing with Distributed Sensors: MMSE and ZF Separate Optimization

Formalization of Subsection V-B (Problems (38) `\eqref{A3}` `power-opt`, (39) `\eqref{A4}`
`amp-opt`, and Algorithm 2 `\label{alg:MMSE}`) of Ali Kariminezhad, Soheil Gherekhloo, and Aydin
Sezgin, *Contact-less Material Probing with Distributed Sensors: Joint Sensing and Communication
Optimization* (`arXiv:2205.08263v1`) in `namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Problem (38) `power-opt` (`\eqref{A3}`)**: `txPowerCost`, `txPowerCost_eq_l1Norm`,
  `txPowerCostLinearMap`, `convexOn_txPowerCost`, `sensorAmpCost`, `sensorAmpCost_eq_l1Norm`,
  `totalPowerCost_eq_txPowerCost_add_sensorAmpCost`, `powerOpt_sinr_ge_iff_affine_le`,
  `IsPowerOptFeasible`, `IsPowerOptLinearFeasible`,
  `isPowerOptFeasible_iff_isPowerOptLinearFeasible`, `convex_isPowerOptLinearFeasible`,
  `convex_isPowerOptFeasible`.
- **Problem (39) `amp-opt` (`\eqref{A4}`) & Signomial Program**: `IsAmpOptFeasible`,
  `ampOptSlotProj`, `ampOptCrossCoeff`, `inner_vmaciChannelVec_eq_sum_ampOptSlotProj`,
  `norm_sq_inner_vmaciChannelVec_eq_double_sum`, `isSignomialFun_norm_sq_inner_vmaciChannelVec`,
  `isSignomialFun_ampOptDesiredSignalVar`, `isSignomialFun_ampOptInterferenceVar`,
  `isPosynomialFun_ampOptSensorNoiseVar`, `isPosynomialFun_ampOptFcNoiseVar`,
  `isPosynomialFun_sensorAmpCost`, `ampOptDesiredPosPart`, `ampOptDesiredNegPart`,
  `ampOptIntPosPart`, `ampOptIntNegPart`, `ampOptComplementaryNum`, `ampOptComplementaryDen`,
  `isPosynomialFun_ampOptComplementaryNum`, `isPosynomialFun_ampOptComplementaryDen`,
  `ampOpt_sinr_ge_iff_complementaryRatio_le_one`.
- **Algorithm 2, ZF Variant & Convergence**: `targetMmseCombiner`,
  `mmseCombiner_update_preserves_isPowerOptFeasible`,
  `mmseCombiner_update_preserves_isAmpOptFeasible`, `whitenedZfCombinerVec_update_preserves_sinr`,
  `zfCombinerVec_update_preserves_sinr_of_uniform_sensor_noise`, `alg2_mmse_iterates_feasible`,
  `alg2_mmse_totalPowerCost_antitone`, `alg2_mmse_totalPowerCost_tendsto`,
  `alg2_mmse_nonvacuity_witness`.

## Source correspondence

- Subsection V-B, Problem (38) (`\eqref{A3}`, `\eqref{A31}`–`\eqref{A32}`): `txPowerCost`,
  `convexOn_txPowerCost`, `powerOpt_sinr_ge_iff_affine_le`, `IsPowerOptFeasible`,
  `IsPowerOptLinearFeasible`, `isPowerOptFeasible_iff_isPowerOptLinearFeasible`,
  `convex_isPowerOptFeasible`.
- Subsection V-B, Problem (39) (`\eqref{A4}`, `\eqref{A41}`–`\eqref{A42}`) & signomial program
  reformulation (line 441): `sensorAmpCost`, `IsAmpOptFeasible`, `ampOptSlotProj`,
  `ampOptCrossCoeff`, `isSignomialFun_ampOptDesiredSignalVar`,
  `isSignomialFun_ampOptInterferenceVar`, `isPosynomialFun_ampOptSensorNoiseVar`,
  `isPosynomialFun_ampOptFcNoiseVar`, `ampOptComplementaryNum`, `ampOptComplementaryDen`,
  `ampOpt_sinr_ge_iff_complementaryRatio_le_one`.
- Subsection V-B, Algorithm 2 (`\label{alg:MMSE}`, lines 396–416 & 441):
  `mmseCombiner_update_preserves_isPowerOptFeasible`,
  `mmseCombiner_update_preserves_isAmpOptFeasible`, `whitenedZfCombinerVec_update_preserves_sinr`,
  `zfCombinerVec_update_preserves_sinr_of_uniform_sensor_noise`, `alg2_mmse_iterates_feasible`,
  `alg2_mmse_totalPowerCost_antitone`, `alg2_mmse_totalPowerCost_tendsto`,
  `alg2_mmse_nonvacuity_witness`.

## Formalization notes

In Subsection V-B (line 441), the paper notes that Algorithm 2 can be used with a zero-forcing
(ZF) receiver by substituting the unwhitened ZF combiner Eq. (21) (`zfCombinerVec`). As shown in
`Papers/arxiv_2205_08263/Receivers.lean`, `zfCombinerVec` maximizes SINR among ZF combiners when
active-slot sensor noise eigenvalues are uniform
(`zfCombinerVec_update_preserves_sinr_of_uniform_sensor_noise`), whereas under general colored
sensor noise the SINR-preserving update is the whitened ZF combiner `whitenedZfCombinerVec`
(`whitenedZfCombinerVec_update_preserves_sinr`).
-/

public section

namespace Papers.arxiv_2205_08263

open Filter Finset Matrix Set
open scoped ComplexOrder InnerProductSpace

private theorem mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

private theorem max_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]

private theorem isPosynomialFun_doubleSum_sqrt_mul {K : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w : Fin K → Fin K → ℝ) (hw : ∀ k l, 0 ≤ w k l) :
    Optimization.IsPosynomialFun
      (fun α : Fin K → ℝ ↦
        c * ∑ k : Fin K, ∑ l : Fin K, Real.sqrt (α k) * Real.sqrt (α l) * w k l) := by
  refine ((Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
    Optimization.IsPosynomialFun.sum Finset.univ fun l _ ↦
      (((Optimization.isMonomialFun_coord_rpow k (1 / 2 : ℝ)).mul
        (Optimization.isMonomialFun_coord_rpow l (1 / 2 : ℝ))).isPosynomialFun).smul_nonneg
          (hw k l)).smul_nonneg hc).congr fun α _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring

/-! ### 1. Target-vs-Clutter Indexed `power-opt` Linear Program (Problem (38), `\eqref{A3}`) -/

/-- Sum transmit power objective $\|\mathbf{p}\|_1 = \sum_{m=1}^{N^t} p_m$ of `power-opt`
(Problem (38), `\eqref{A3}` of `arXiv:2205.08263v1`). -/
def txPowerCost {N_t : ℕ} (p : Fin N_t → ℝ) : ℝ :=
  ∑ m : Fin N_t, p m

/-- Definitional expansion of `txPowerCost`. -/
theorem txPowerCost_def {N_t : ℕ} (p : Fin N_t → ℝ) :
    txPowerCost p = ∑ m : Fin N_t, p m := by rfl

/-- On the nonnegative orthant $p_m \ge 0$, `txPowerCost p` equals $\sum_{m=1}^{N^t} |p_m|$. -/
theorem txPowerCost_eq_l1Norm {N_t : ℕ} {p : Fin N_t → ℝ} (hp : ∀ m, 0 ≤ p m) :
    txPowerCost p = ∑ m : Fin N_t, |p m| := by
  rw [txPowerCost_def]
  exact Finset.sum_congr rfl fun m _ ↦ (abs_of_nonneg (hp m)).symm

/-- `txPowerCost` packaged as a linear functional `(Fin N_t → ℝ) →ₗ[ℝ] ℝ`. -/
def txPowerCostLinearMap (N_t : ℕ) : (Fin N_t → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun p : Fin N_t → ℝ ↦ txPowerCost p
  map_add' p₁ p₂ := by simp [txPowerCost_def, Finset.sum_add_distrib]
  map_smul' c p := by simp [txPowerCost_def, Finset.mul_sum]

/-- Evaluation of `txPowerCostLinearMap`. -/
@[simp, grind =]
theorem txPowerCostLinearMap_apply {N_t : ℕ} (p : Fin N_t → ℝ) :
    txPowerCostLinearMap N_t p = txPowerCost p := by rfl

/-- `txPowerCost` is convex on `Fin N_t → ℝ`. -/
theorem convexOn_txPowerCost (N_t : ℕ) :
    ConvexOn ℝ Set.univ (txPowerCost (N_t := N_t)) :=
  (txPowerCostLinearMap N_t).convexOn convex_univ

/-- Sum sensor amplification objective $\|\boldsymbol{\alpha}\|_1 = \sum_{k=1}^K \alpha_k$ of
`amp-opt` (Problem (39), `\eqref{A4}` of `arXiv:2205.08263v1`). -/
def sensorAmpCost {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, α k

/-- Definitional expansion of `sensorAmpCost`. -/
theorem sensorAmpCost_def {K : ℕ} (α : Fin K → ℝ) :
    sensorAmpCost α = ∑ k : Fin K, α k := by rfl

/-- On the nonnegative orthant $\alpha_k \ge 0$, `sensorAmpCost α` equals
$\sum_{k=1}^K |\alpha_k|$. -/
theorem sensorAmpCost_eq_l1Norm {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) :
    sensorAmpCost α = ∑ k : Fin K, |α k| := by
  rw [sensorAmpCost_def]
  exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (hα k)).symm

/-- Additive decomposition `totalPowerCost p α = txPowerCost p + sensorAmpCost α`. -/
theorem totalPowerCost_eq_txPowerCost_add_sensorAmpCost {N_t K : ℕ}
    (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    totalPowerCost p α = txPowerCost p + sensorAmpCost α := by
  rw [totalPowerCost_def, txPowerCost_def, sensorAmpCost_def]

section PowerOpt

variable {K R N_t N_c : ℕ}
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
  (w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R))
  (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
  (σ_fc_sq P_max : ℝ) (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))

/-- **Affine Linear Reformulation of the Target `power-opt` SINR Constraint** (Problem (38),
`\eqref{A31}` of `arXiv:2205.08263v1`): for target $j \in \mathcal{N}^t$ (`Fin.castAdd N_c j`)
with all $N_t + N_c$ objects contributing interference, $\rho_j(p) \ge \psi_j$ is equivalent to
an affine inequality in $p$. -/
theorem powerOpt_sinr_ge_iff_affine_le (ψ_j : ℝ) (j : Fin N_t)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) (p : Fin N_t → ℝ)
    (hden : 0 < interferenceVar (linearIncidentPower G p) Q w (Fin.castAdd N_c j) v_j +
      sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j) :
    ψ_j ≤ objectSinr (linearIncidentPower G p) Q w α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j) v_j ↔
      ψ_j * ((∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
        (∑ m : Fin N_t, G i m * p m) * Q i * ‖⟪v_j, w i⟫_ℂ‖ ^ 2) +
        sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j) ≤
      (∑ m : Fin N_t, G (Fin.castAdd N_c j) m * p m) * Q (Fin.castAdd N_c j) *
        ‖⟪v_j, w (Fin.castAdd N_c j)⟫_ℂ‖ ^ 2 := by
  rw [objectSinr_def, le_div_iff₀ hden, desiredSignalVar_def, interferenceVar_def]
  simp only [linearIncidentPower_apply]

/-- Target-vs-clutter indexed feasibility predicate for `power-opt` (Problem (38), `\eqref{A3}`,
`\eqref{A31}`–`\eqref{A32}`): SINR demands $\psi_j$ are enforced strictly on target objects
`Fin.castAdd N_c j` while all $N_t + N_c$ objects contribute interference. -/
def IsPowerOptFeasible (p : Fin N_t → ℝ) : Prop :=
  (∀ m : Fin N_t, 0 ≤ p m) ∧
    (∀ j : Fin N_t,
      ψ j ≤ objectSinr (linearIncidentPower G p) Q w α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j) (V j)) ∧
    (txPowerCost p ≤ P_max)

/-- Definitional expansion of `IsPowerOptFeasible`. -/
theorem isPowerOptFeasible_def (p : Fin N_t → ℝ) :
    IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p =
      ((∀ m : Fin N_t, 0 ≤ p m) ∧
        (∀ j : Fin N_t,
          ψ j ≤ objectSinr (linearIncidentPower G p) Q w α σ_sq_s f σ_fc_sq
            (Fin.castAdd N_c j) (V j)) ∧
        (txPowerCost p ≤ P_max)) := by rfl

/-- Explicit affine-linear-program form of `IsPowerOptFeasible` (Problem (38), `\eqref{A3}`). -/
def IsPowerOptLinearFeasible (p : Fin N_t → ℝ) : Prop :=
  (∀ m : Fin N_t, 0 ≤ p m) ∧
    (∀ j : Fin N_t,
      ψ j * ((∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
        (∑ m : Fin N_t, G i m * p m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2) +
        sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j)) ≤
      (∑ m : Fin N_t, G (Fin.castAdd N_c j) m * p m) * Q (Fin.castAdd N_c j) *
        ‖⟪V j, w (Fin.castAdd N_c j)⟫_ℂ‖ ^ 2) ∧
    (txPowerCost p ≤ P_max)

/-- Definitional expansion of `IsPowerOptLinearFeasible`. -/
theorem isPowerOptLinearFeasible_def (p : Fin N_t → ℝ) :
    IsPowerOptLinearFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p =
      ((∀ m : Fin N_t, 0 ≤ p m) ∧
        (∀ j : Fin N_t,
          ψ j * ((∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
            (∑ m : Fin N_t, G i m * p m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2) +
            sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j)) ≤
          (∑ m : Fin N_t, G (Fin.castAdd N_c j) m * p m) * Q (Fin.castAdd N_c j) *
            ‖⟪V j, w (Fin.castAdd N_c j)⟫_ℂ‖ ^ 2) ∧
        (txPowerCost p ≤ P_max)) := by rfl

/-- The affine linear program feasible set `{p | IsPowerOptLinearFeasible ... p}` is convex. -/
theorem convex_isPowerOptLinearFeasible :
    Convex ℝ {p : Fin N_t → ℝ |
      IsPowerOptLinearFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p} := by
  intro p₁ hp₁_mem p₂ hp₂_mem u v hu hv huv
  rw [Set.mem_ofPred_eq, isPowerOptLinearFeasible_def] at hp₁_mem hp₂_mem ⊢
  rcases hp₁_mem with ⟨hp₁, hsinr₁, hP₁⟩
  rcases hp₂_mem with ⟨hp₂, hsinr₂, hP₂⟩
  refine ⟨fun m ↦ add_nonneg (mul_nonneg hu (hp₁ m)) (mul_nonneg hv (hp₂ m)), fun j ↦ ?_, ?_⟩
  · have hlin (i : Fin (N_t + N_c)) :
        (∑ m : Fin N_t, G i m * (u • p₁ + v • p₂) m) =
          u * (∑ m : Fin N_t, G i m * p₁ m) + v * (∑ m : Fin N_t, G i m * p₂ m) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hint_lin :
        (∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
          (∑ m : Fin N_t, G i m * (u • p₁ + v • p₂) m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2) =
        u * (∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
          (∑ m : Fin N_t, G i m * p₁ m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2) +
        v * (∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
          (∑ m : Fin N_t, G i m * p₂ m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlin i]; ring
    rw [hint_lin, hlin (Fin.castAdd N_c j)]
    have h1 := mul_le_mul_of_nonneg_left (hsinr₁ j) hu
    have h2 := mul_le_mul_of_nonneg_left (hsinr₂ j) hv
    set I₁ := ∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
      (∑ m : Fin N_t, G i m * p₁ m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2
    set I₂ := ∑ i ∈ Finset.univ.erase (Fin.castAdd N_c j),
      (∑ m : Fin N_t, G i m * p₂ m) * Q i * ‖⟪V j, w i⟫_ℂ‖ ^ 2
    set N_j := sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j)
    have hrew :
        ψ j * (u * I₁ + v * I₂ + sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j)) =
          u * (ψ j * (I₁ + sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j))) +
            v * (ψ j * (I₂ + sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j))) := by
      calc
        _ = ψ j * (u * I₁ + v * I₂ + (u + v) * N_j) := by rw [huv, one_mul]; dsimp [N_j]; ring
        _ = _ := by dsimp [N_j]; ring
    rw [hrew]; linarith
  · have hcost : txPowerCost (u • p₁ + v • p₂) = u * txPowerCost p₁ + v * txPowerCost p₂ := by
      simp only [txPowerCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hcost]
    calc u * txPowerCost p₁ + v * txPowerCost p₂
        ≤ u * P_max + v * P_max :=
          add_le_add (mul_le_mul_of_nonneg_left hP₁ hu) (mul_le_mul_of_nonneg_left hP₂ hv)
      _ = (u + v) * P_max := by ring
      _ = P_max := by rw [huv, one_mul]

end PowerOpt

/-- When $G_{i, m}, Q_i, \alpha_k, \sigma_{n_k}^2 \ge 0$, $\sigma_{\mathrm{fc}}^2 > 0$, and
$\mathbf{v}_j \neq 0$, `IsPowerOptFeasible` is equivalent to `IsPowerOptLinearFeasible`. -/
theorem isPowerOptFeasible_iff_isPowerOptLinearFeasible {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    (w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (P_max : ℝ)
    {V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)} (hV : ∀ j, V j ≠ 0)
    (p : Fin N_t → ℝ) :
    IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p ↔
      IsPowerOptLinearFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p := by
  rw [isPowerOptFeasible_def, isPowerOptLinearFeasible_def]
  refine and_congr_right fun hp ↦ and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  have hδ : ∀ i, 0 ≤ linearIncidentPower G p i := fun i ↦ linearIncidentPower_nonneg (hG i) hp
  have hden : 0 < interferenceVar (linearIncidentPower G p) Q w (Fin.castAdd N_c j) (V j) +
      sensorNoiseVar α σ_sq_s f (V j) + fcNoiseVar σ_fc_sq (V j) :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (interferenceVar_nonneg hδ hQ w (Fin.castAdd N_c j) (V j))
        (sensorNoiseVar_nonneg hα hσ f (V j)))
      (fcNoiseVar_pos hfc (hV j))
  exact powerOpt_sinr_ge_iff_affine_le G Q w α σ_sq_s f σ_fc_sq (ψ j) j (V j) p hden

/-- **Convexity of the `power-opt` Feasible Set** (Subsection V-B, Problem (38), `\eqref{A3}`,
`\eqref{A31}`–`\eqref{A32}` of `arXiv:2205.08263v1`). -/
theorem convex_isPowerOptFeasible {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    (w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (P_max : ℝ)
    {V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)} (hV : ∀ j, V j ≠ 0) :
    Convex ℝ {p : Fin N_t → ℝ |
      IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p} := by
  have heq :
      {p : Fin N_t → ℝ | IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p} =
        {p : Fin N_t → ℝ | IsPowerOptLinearFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p} := by
    ext p; exact isPowerOptFeasible_iff_isPowerOptLinearFeasible hG hQ ψ w hα hσ f hfc P_max hV p
  rw [heq]
  exact convex_isPowerOptLinearFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V

/-! ### 2. Target-vs-Clutter `amp-opt` and Full Signomial Program Structure (Problem (39)) -/

/-- Target-vs-clutter indexed feasibility predicate for `amp-opt` (Problem (39), `\eqref{A4}`,
`\eqref{A41}`–`\eqref{A42}` of `arXiv:2205.08263v1`) for fixed incident powers $\delta$ and fixed
target combiners $\mathbf{v}_j$ ($j \in \mathcal{N}^t$). -/
def IsAmpOptFeasible {K R N_t N_c : ℕ}
    (δ Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ) (σ_sq_s : Fin K → ℝ)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq α_max : ℝ) (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (α : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ α k) ∧
    (∀ j : Fin N_t,
      ψ j ≤ objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j) (V j)) ∧
    (∀ k : Fin K, α k ≤ α_max)

/-- Definitional expansion of `IsAmpOptFeasible`. -/
theorem isAmpOptFeasible_def {K R N_t N_c : ℕ}
    (δ Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ) (σ_sq_s : Fin K → ℝ)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq α_max : ℝ) (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (α : Fin K → ℝ) :
    IsAmpOptFeasible δ Q ψ σ_sq_s g f σ_fc_sq α_max V α =
      ((∀ k : Fin K, 0 ≤ α k) ∧
        (∀ j : Fin N_t,
          ψ j ≤ objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq
            (Fin.castAdd N_c j) (V j)) ∧
        (∀ k : Fin K, α k ≤ α_max)) := by rfl

section AmpOptSingle

variable {K R : ℕ} (v_j : EuclideanSpace ℂ (Fin K × Fin R))
  (g_i : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))

/-- Per-slot complex channel projection
$a_{j, i, k} = g_{i k} \sum_{r=1}^R \overline{v_{j, (k, r)}} f_{k, r}$ entering
$\langle \mathbf{v}_j, \mathbf{w}_i(\boldsymbol{\alpha})\rangle$ in `amp-opt` (Problem (39)). -/
def ampOptSlotProj (k : Fin K) : ℂ :=
  g_i k * ∑ r : Fin R, star (v_j (k, r)) * f k r

/-- Definitional expansion of `ampOptSlotProj`. -/
theorem ampOptSlotProj_def (k : Fin K) :
    ampOptSlotProj v_j g_i f k = g_i k * ∑ r : Fin R, star (v_j (k, r)) * f k r := by rfl

/-- Cross-slot real quadratic coefficient
$C_{j, i, k, l}^{(\mathrm{amp})} = \mathrm{Re}(a_{j, i, k} \overline{a_{j, i, l}})$ in the
signomial expansion of $|\langle \mathbf{v}_j, \mathbf{w}_i(\boldsymbol{\alpha})\rangle|^2$. -/
def ampOptCrossCoeff (k l : Fin K) : ℝ :=
  (ampOptSlotProj v_j g_i f k * star (ampOptSlotProj v_j g_i f l)).re

/-- Definitional expansion of `ampOptCrossCoeff`. -/
theorem ampOptCrossCoeff_def (k l : Fin K) :
    ampOptCrossCoeff v_j g_i f k l =
      (ampOptSlotProj v_j g_i f k * star (ampOptSlotProj v_j g_i f l)).re := by rfl

/-- Slot-wise expansion
$\langle \mathbf{v}_j, \mathbf{w}_i(\boldsymbol{\alpha})\rangle =
\sum_{k=1}^K \sqrt{\alpha_k} \, a_{j, i, k}$ for any fixed combiner $\mathbf{v}_j$. -/
theorem inner_vmaciChannelVec_eq_sum_ampOptSlotProj (α : Fin K → ℝ) :
    ⟪v_j, vmaciChannelVec α g_i f⟫_ℂ =
      ∑ k : Fin K, (Real.sqrt (α k) : ℂ) * ampOptSlotProj v_j g_i f k := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ampOptSlotProj_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [vmaciChannelVec_apply, RCLike.inner_apply, ← Complex.star_def]; ring

/-- Double-sum expansion
$|\langle \mathbf{v}_j, \mathbf{w}_i(\boldsymbol{\alpha})\rangle|^2 =
\sum_{k=1}^K \sum_{l=1}^K \sqrt{\alpha_k}\sqrt{\alpha_l}\, C_{j, i, k, l}^{(\mathrm{amp})}$. -/
theorem norm_sq_inner_vmaciChannelVec_eq_double_sum (α : Fin K → ℝ) :
    ‖⟪v_j, vmaciChannelVec α g_i f⟫_ℂ‖ ^ 2 =
      ∑ k : Fin K, ∑ l : Fin K,
        Real.sqrt (α k) * Real.sqrt (α l) * ampOptCrossCoeff v_j g_i f k l := by
  rw [inner_vmaciChannelVec_eq_sum_ampOptSlotProj]
  set S : ℂ := ∑ k : Fin K, (Real.sqrt (α k) : ℂ) * ampOptSlotProj v_j g_i f k
  have hnorm : ‖S‖ ^ 2 = (S * star S).re := by
    rw [mul_star_self_complex S, Complex.ofReal_re]
  rw [hnorm]
  have hprod : S * star S =
      ∑ k : Fin K, ∑ l : Fin K,
        ((Real.sqrt (α k) * Real.sqrt (α l) : ℝ) : ℂ) *
          (ampOptSlotProj v_j g_i f k * star (ampOptSlotProj v_j g_i f l)) := by
    simp only [S, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hprod, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ampOptCrossCoeff_def]

/-- For any fixed combiner $\mathbf{v}_j$, $\boldsymbol{\alpha} \mapsto
|\langle \mathbf{v}_j, \mathbf{w}_i(\boldsymbol{\alpha})\rangle|^2$ is a signomial on
`Optimization.StrictPosOrthant (Fin K)` with half-integer exponents $1/2$. -/
theorem isSignomialFun_norm_sq_inner_vmaciChannelVec :
    Optimization.IsSignomialFun
      (fun α : Fin K → ℝ ↦ ‖⟪v_j, vmaciChannelVec α g_i f⟫_ℂ‖ ^ 2) := by
  have hsum : Optimization.IsSignomialFun
      (fun α : Fin K → ℝ ↦
        ∑ k : Fin K, ∑ l : Fin K,
          ampOptCrossCoeff v_j g_i f k l * (α k ^ (1 / 2 : ℝ) * α l ^ (1 / 2 : ℝ))) :=
    Optimization.IsSignomialFun.sum Finset.univ fun k _ ↦
      Optimization.IsSignomialFun.sum Finset.univ fun l _ ↦
        (((Optimization.isMonomialFun_coord_rpow k (1 / 2 : ℝ)).mul
          (Optimization.isMonomialFun_coord_rpow l (1 / 2 : ℝ))).isSignomialFun).smul
            (ampOptCrossCoeff v_j g_i f k l)
  refine hsum.congr fun α _ ↦ ?_
  rw [norm_sq_inner_vmaciChannelVec_eq_double_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring

/-- In `amp-opt` (Problem (39)), the desired signal variance is a signomial on
`Optimization.StrictPosOrthant (Fin K)`. -/
theorem isSignomialFun_ampOptDesiredSignalVar (δ_j Q_j : ℝ) :
    Optimization.IsSignomialFun
      (fun α : Fin K → ℝ ↦ desiredSignalVar δ_j Q_j (vmaciChannelVec α g_i f) v_j) :=
  ((isSignomialFun_norm_sq_inner_vmaciChannelVec v_j g_i f).smul (δ_j * Q_j)).congr fun α _ ↦
    (desiredSignalVar_def δ_j Q_j (vmaciChannelVec α g_i f) v_j).symm

/-- Positive-coefficient posynomial component $\Sigma_{j_{\mathrm{des}}}^{(1)}(\boldsymbol{\alpha})$
of the desired signal variance in `amp-opt` (Problem (39), line 441 of `arXiv:2205.08263v1`). -/
noncomputable def ampOptDesiredPosPart (δ_j Q_j : ℝ) (α : Fin K → ℝ) : ℝ :=
  δ_j * Q_j * ∑ k : Fin K, ∑ l : Fin K,
    Real.sqrt (α k) * Real.sqrt (α l) * max (ampOptCrossCoeff v_j g_i f k l) 0

/-- Definitional expansion of `ampOptDesiredPosPart`. -/
theorem ampOptDesiredPosPart_def (δ_j Q_j : ℝ) (α : Fin K → ℝ) :
    ampOptDesiredPosPart v_j g_i f δ_j Q_j α =
      δ_j * Q_j * ∑ k : Fin K, ∑ l : Fin K,
        Real.sqrt (α k) * Real.sqrt (α l) * max (ampOptCrossCoeff v_j g_i f k l) 0 := by rfl

/-- Negative-coefficient posynomial component $\Sigma_{j_{\mathrm{des}}}^{(2)}(\boldsymbol{\alpha})$
of the desired signal variance in `amp-opt` (Problem (39), line 441 of `arXiv:2205.08263v1`). -/
noncomputable def ampOptDesiredNegPart (δ_j Q_j : ℝ) (α : Fin K → ℝ) : ℝ :=
  δ_j * Q_j * ∑ k : Fin K, ∑ l : Fin K,
    Real.sqrt (α k) * Real.sqrt (α l) * max (-ampOptCrossCoeff v_j g_i f k l) 0

/-- Definitional expansion of `ampOptDesiredNegPart`. -/
theorem ampOptDesiredNegPart_def (δ_j Q_j : ℝ) (α : Fin K → ℝ) :
    ampOptDesiredNegPart v_j g_i f δ_j Q_j α =
      δ_j * Q_j * ∑ k : Fin K, ∑ l : Fin K,
        Real.sqrt (α k) * Real.sqrt (α l) * max (-ampOptCrossCoeff v_j g_i f k l) 0 := by rfl

/-- Exact difference-of-posynomials decomposition of the desired signal variance in `amp-opt`. -/
theorem desiredSignalVar_vmaciChannelVec_eq_posPart_sub_negPart (δ_j Q_j : ℝ) (α : Fin K → ℝ) :
    desiredSignalVar δ_j Q_j (vmaciChannelVec α g_i f) v_j =
      ampOptDesiredPosPart v_j g_i f δ_j Q_j α - ampOptDesiredNegPart v_j g_i f δ_j Q_j α := by
  rw [desiredSignalVar_def, norm_sq_inner_vmaciChannelVec_eq_double_sum,
    ampOptDesiredPosPart_def, ampOptDesiredNegPart_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_sub, max_sub_max_neg]

/-- When $\delta_j \ge 0$ and $Q_j \ge 0$, `ampOptDesiredPosPart` is a posynomial. -/
theorem isPosynomialFun_ampOptDesiredPosPart {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) :
    Optimization.IsPosynomialFun (ampOptDesiredPosPart v_j g_i f δ_j Q_j) :=
  (isPosynomialFun_doubleSum_sqrt_mul (mul_nonneg hδ hQ)
    (fun k l ↦ max (ampOptCrossCoeff v_j g_i f k l) 0) fun _ _ ↦ le_max_right _ 0).congr
      fun _ _ ↦ (ampOptDesiredPosPart_def ..).symm

/-- When $\delta_j \ge 0$ and $Q_j \ge 0$, `ampOptDesiredNegPart` is a posynomial. -/
theorem isPosynomialFun_ampOptDesiredNegPart {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) :
    Optimization.IsPosynomialFun (ampOptDesiredNegPart v_j g_i f δ_j Q_j) :=
  (isPosynomialFun_doubleSum_sqrt_mul (mul_nonneg hδ hQ)
    (fun k l ↦ max (-ampOptCrossCoeff v_j g_i f k l) 0) fun _ _ ↦ le_max_right _ 0).congr
      fun _ _ ↦ (ampOptDesiredNegPart_def ..).symm

end AmpOptSingle

/-- In `amp-opt` (Problem (39)), the interference variance is a signomial on
`Optimization.StrictPosOrthant (Fin K)`. -/
theorem isSignomialFun_ampOptInterferenceVar {K R N : ℕ}
    (δ Q : Fin N → ℝ) (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N)
    (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    Optimization.IsSignomialFun
      (fun α : Fin K → ℝ ↦
        interferenceVar δ Q (fun i ↦ vmaciChannelVec α (g i) f) j v_j) :=
  (Optimization.IsSignomialFun.sum (Finset.univ.erase j) fun i _ ↦
    (isSignomialFun_norm_sq_inner_vmaciChannelVec v_j (g i) f).smul (δ i * Q i)).congr fun α _ ↦
      (interferenceVar_def δ Q (fun i ↦ vmaciChannelVec α (g i) f) j v_j).symm

/-- When $\sigma_{n_k}^2 \ge 0$, the amplified sensor noise variance in `amp-opt` is a posynomial
on `Optimization.StrictPosOrthant (Fin K)`. -/
theorem isPosynomialFun_ampOptSensorNoiseVar {K R : ℕ}
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    Optimization.IsPosynomialFun (fun α : Fin K → ℝ ↦ sensorNoiseVar α σ_sq_s f v_j) := by
  refine (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
    (Optimization.isPosynomialFun_coord k).smul_nonneg
      (α := σ_sq_s k * ‖∑ r : Fin R, star (f k r) * v_j (k, r)‖ ^ 2)
      (by have := hσ k; positivity)).congr fun α _ ↦ ?_
  rw [sensorNoiseVar_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- When $\sigma_{\mathrm{fc}}^2 \ge 0$, the fusion-center thermal noise variance in `amp-opt` is
a posynomial on `Optimization.StrictPosOrthant (Fin K)`. -/
theorem isPosynomialFun_ampOptFcNoiseVar {K R : ℕ}
    {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    Optimization.IsPosynomialFun (fun _ : Fin K → ℝ ↦ fcNoiseVar σ_fc_sq v_j) :=
  Optimization.isPosynomialFun_const (fcNoiseVar_nonneg hfc v_j)

/-- The `amp-opt` objective `sensorAmpCost` ($\sum_{k=1}^K \alpha_k$) is a posynomial on
`Optimization.StrictPosOrthant (Fin K)`. -/
theorem isPosynomialFun_sensorAmpCost {K : ℕ} :
    Optimization.IsPosynomialFun (sensorAmpCost (K := K)) :=
  (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
    Optimization.isPosynomialFun_coord k).congr fun α _ ↦ (sensorAmpCost_def α).symm

section AmpOptMulti

variable {K R N : ℕ} (δ Q : Fin N → ℝ) (g : Fin N → Fin K → ℂ)
  (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N)
  (v_j : EuclideanSpace ℂ (Fin K × Fin R))

/-- Positive-coefficient posynomial component $\Sigma_{j_{\mathrm{int}}}^{(1)}(\boldsymbol{\alpha})$
of the interference variance in `amp-opt`. -/
noncomputable def ampOptIntPosPart (α : Fin K → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ampOptDesiredPosPart v_j (g i) f (δ i) (Q i) α

/-- Definitional expansion of `ampOptIntPosPart`. -/
theorem ampOptIntPosPart_def (α : Fin K → ℝ) :
    ampOptIntPosPart δ Q g f j v_j α =
      ∑ i ∈ Finset.univ.erase j, ampOptDesiredPosPart v_j (g i) f (δ i) (Q i) α := by rfl

/-- Negative-coefficient posynomial component $\Sigma_{j_{\mathrm{int}}}^{(2)}(\boldsymbol{\alpha})$
of the interference variance in `amp-opt`. -/
noncomputable def ampOptIntNegPart (α : Fin K → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ampOptDesiredNegPart v_j (g i) f (δ i) (Q i) α

/-- Definitional expansion of `ampOptIntNegPart`. -/
theorem ampOptIntNegPart_def (α : Fin K → ℝ) :
    ampOptIntNegPart δ Q g f j v_j α =
      ∑ i ∈ Finset.univ.erase j, ampOptDesiredNegPart v_j (g i) f (δ i) (Q i) α := by rfl

/-- Exact difference-of-posynomials decomposition of the interference variance in `amp-opt`. -/
theorem interferenceVar_vmaciChannelVec_eq_posPart_sub_negPart (α : Fin K → ℝ) :
    interferenceVar δ Q (fun i ↦ vmaciChannelVec α (g i) f) j v_j =
      ampOptIntPosPart δ Q g f j v_j α - ampOptIntNegPart δ Q g f j v_j α := by
  rw [interferenceVar_def, ampOptIntPosPart_def, ampOptIntNegPart_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [desiredSignalVar_def] using
      desiredSignalVar_vmaciChannelVec_eq_posPart_sub_negPart v_j (g i) f (δ i) (Q i) α

/-- Complementary GP numerator posynomial
$\psi_j(\Sigma_{j_{\mathrm{int}}}^{(1)} + \Sigma_{j_{n_{\mathrm{s}}}} +
\Sigma_{j_{n_{\mathrm{fc}}}}) + \Sigma_{j_{\mathrm{des}}}^{(2)}$ for `amp-opt` (`\eqref{A41}`). -/
noncomputable def ampOptComplementaryNum (ψ_j : ℝ) (σ_sq_s : Fin K → ℝ)
    (σ_fc_sq : ℝ) (α : Fin K → ℝ) : ℝ :=
  ψ_j * (ampOptIntPosPart δ Q g f j v_j α + sensorNoiseVar α σ_sq_s f v_j +
    fcNoiseVar σ_fc_sq v_j) + ampOptDesiredNegPart v_j (g j) f (δ j) (Q j) α

/-- Definitional expansion of `ampOptComplementaryNum`. -/
theorem ampOptComplementaryNum_def (ψ_j : ℝ) (σ_sq_s : Fin K → ℝ)
    (σ_fc_sq : ℝ) (α : Fin K → ℝ) :
    ampOptComplementaryNum δ Q g f j v_j ψ_j σ_sq_s σ_fc_sq α =
      ψ_j * (ampOptIntPosPart δ Q g f j v_j α + sensorNoiseVar α σ_sq_s f v_j +
        fcNoiseVar σ_fc_sq v_j) + ampOptDesiredNegPart v_j (g j) f (δ j) (Q j) α := by rfl

/-- Complementary GP denominator posynomial
$\Sigma_{j_{\mathrm{des}}}^{(1)} + \psi_j \Sigma_{j_{\mathrm{int}}}^{(2)}$ for `amp-opt`
(`\eqref{A41}`). -/
noncomputable def ampOptComplementaryDen (ψ_j : ℝ) (α : Fin K → ℝ) : ℝ :=
  ampOptDesiredPosPart v_j (g j) f (δ j) (Q j) α + ψ_j * ampOptIntNegPart δ Q g f j v_j α

/-- Definitional expansion of `ampOptComplementaryDen`. -/
theorem ampOptComplementaryDen_def (ψ_j : ℝ) (α : Fin K → ℝ) :
    ampOptComplementaryDen δ Q g f j v_j ψ_j α =
      ampOptDesiredPosPart v_j (g j) f (δ j) (Q j) α +
        ψ_j * ampOptIntNegPart δ Q g f j v_j α := by rfl

end AmpOptMulti

/-- When $\delta_i \ge 0$ and $Q_i \ge 0$, `ampOptIntPosPart` is a posynomial. -/
theorem isPosynomialFun_ampOptIntPosPart {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    Optimization.IsPosynomialFun (ampOptIntPosPart δ Q g f j v_j) :=
  (Optimization.IsPosynomialFun.sum (Finset.univ.erase j) fun i _ ↦
    isPosynomialFun_ampOptDesiredPosPart v_j (g i) f (hδ i) (hQ i)).congr
      fun _ _ ↦ (ampOptIntPosPart_def ..).symm

/-- When $\delta_i \ge 0$ and $Q_i \ge 0$, `ampOptIntNegPart` is a posynomial. -/
theorem isPosynomialFun_ampOptIntNegPart {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    Optimization.IsPosynomialFun (ampOptIntNegPart δ Q g f j v_j) :=
  (Optimization.IsPosynomialFun.sum (Finset.univ.erase j) fun i _ ↦
    isPosynomialFun_ampOptDesiredNegPart v_j (g i) f (hδ i) (hQ i)).congr
      fun _ _ ↦ (ampOptIntNegPart_def ..).symm

/-- `ampOptComplementaryNum` is a posynomial on `Optimization.StrictPosOrthant (Fin K)`. -/
theorem isPosynomialFun_ampOptComplementaryNum {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    {ψ_j : ℝ} (hψ : 0 ≤ ψ_j) {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
    {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq) :
    Optimization.IsPosynomialFun
      (ampOptComplementaryNum δ Q g f j v_j ψ_j σ_sq_s σ_fc_sq) :=
  (((((isPosynomialFun_ampOptIntPosPart hδ hQ g f j v_j).add
    (isPosynomialFun_ampOptSensorNoiseVar hσ f v_j)).add
      (isPosynomialFun_ampOptFcNoiseVar hfc v_j)).smul_nonneg hψ).add
        (isPosynomialFun_ampOptDesiredNegPart v_j (g j) f (hδ j) (hQ j))).congr
          fun _ _ ↦ (ampOptComplementaryNum_def ..).symm

/-- `ampOptComplementaryDen` is a posynomial on `Optimization.StrictPosOrthant (Fin K)`. -/
theorem isPosynomialFun_ampOptComplementaryDen {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    {ψ_j : ℝ} (hψ : 0 ≤ ψ_j) :
    Optimization.IsPosynomialFun (ampOptComplementaryDen δ Q g f j v_j ψ_j) :=
  ((isPosynomialFun_ampOptDesiredPosPart v_j (g j) f (hδ j) (hQ j)).add
    ((isPosynomialFun_ampOptIntNegPart hδ hQ g f j v_j).smul_nonneg hψ)).congr
      fun _ _ ↦ (ampOptComplementaryDen_def ..).symm

/-- Whenever the desired signal variance is strictly positive and $\delta_i, Q_i, \psi_j \ge 0$,
`ampOptComplementaryDen` is strictly positive. -/
theorem ampOptComplementaryDen_pos_of_desiredSignalVar_pos {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    {ψ_j : ℝ} (hψ : 0 ≤ ψ_j) (α : Fin K → ℝ)
    (hdes : 0 < desiredSignalVar (δ j) (Q j) (vmaciChannelVec α (g j) f) v_j) :
    0 < ampOptComplementaryDen δ Q g f j v_j ψ_j α := by
  have hneg (i : Fin N) : 0 ≤ ampOptDesiredNegPart v_j (g i) f (δ i) (Q i) α := by
    rw [ampOptDesiredNegPart_def]
    exact mul_nonneg (mul_nonneg (hδ i) (hQ i)) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (le_max_right _ 0))
  have hneg_int : 0 ≤ ampOptIntNegPart δ Q g f j v_j α := by
    rw [ampOptIntNegPart_def]; exact Finset.sum_nonneg fun i _ ↦ hneg i
  have hsplit := desiredSignalVar_vmaciChannelVec_eq_posPart_sub_negPart v_j (g j) f (δ j) (Q j) α
  rw [ampOptComplementaryDen_def]
  have := hneg j; have := mul_nonneg hψ hneg_int; linarith

/-- **Full Signomial Program / Complementary GP Equivalence for `amp-opt`** (Problem (39),
`\eqref{A4}`, `\eqref{A41}`, line 441 of `arXiv:2205.08263v1`): on `Optimization.IsPositiveVec α`,
$\psi_j \le \rho_j(\boldsymbol{\alpha})$ iff
`ampOptComplementaryNum / ampOptComplementaryDen ≤ 1`. -/
theorem ampOpt_sinr_ge_iff_complementaryRatio_le_one {K R N : ℕ}
    {δ Q : Fin N → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (j : Fin N) {v_j : EuclideanSpace ℂ (Fin K × Fin R)} (hv : v_j ≠ 0)
    (ψ_j : ℝ) {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    {α : Fin K → ℝ} (hα : Optimization.IsPositiveVec α)
    (hcompDen : 0 < ampOptComplementaryDen δ Q g f j v_j ψ_j α) :
    ψ_j ≤ objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j v_j ↔
      ampOptComplementaryNum δ Q g f j v_j ψ_j σ_sq_s σ_fc_sq α /
        ampOptComplementaryDen δ Q g f j v_j ψ_j α ≤ 1 := by
  have hsinr_den :
      0 < interferenceVar δ Q (fun i ↦ vmaciChannelVec α (g i) f) j v_j +
        sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (interferenceVar_nonneg hδ hQ _ j v_j)
        (sensorNoiseVar_nonneg hα.nonneg hσ f v_j))
      (fcNoiseVar_pos hfc hv)
  rw [objectSinr_def, le_div_iff₀ hsinr_den, div_le_one hcompDen,
    desiredSignalVar_vmaciChannelVec_eq_posPart_sub_negPart,
    interferenceVar_vmaciChannelVec_eq_posPart_sub_negPart,
    ampOptComplementaryNum_def, ampOptComplementaryDen_def]
  constructor <;> intro h <;> linarith

/-! ### 3. Algorithm 2 Feasibility, Monotonic Descent, Convergence & ZF -/

section TargetMmse

variable {K R N_t N_c : ℕ}
  (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ)
  (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
  (f : Fin K → EuclideanSpace ℂ (Fin R)) (σ_fc_sq : ℝ)
  (p : Fin N_t → ℝ) (α : Fin K → ℝ)

/-- Target-indexed MMSE combiner profile
$j \mapsto \mathbf{v}_{\mathrm{castAdd}(j)}^{(\mathrm{MMSE})}$ for target objects
$j \in \mathcal{N}^t$ (Algorithm 2 `\label{alg:MMSE}`, line 8). -/
@[expose] noncomputable def targetMmseCombiner (j : Fin N_t) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  mmseCombiner (linearIncidentPower G p) Q (fun i ↦ vmaciChannelVec α (g i) f)
    α σ_sq_s f σ_fc_sq (Fin.castAdd N_c j)

/-- Definitional expansion of `targetMmseCombiner`. -/
theorem targetMmseCombiner_def :
    targetMmseCombiner G Q σ_sq_s g f σ_fc_sq p α =
      fun j ↦ mmseCombiner (linearIncidentPower G p) Q (fun i ↦ vmaciChannelVec α (g i) f)
        α σ_sq_s f σ_fc_sq (Fin.castAdd N_c j) := by rfl

/-- Pointwise evaluation of `targetMmseCombiner`. -/
@[simp, grind =]
theorem targetMmseCombiner_apply (j : Fin N_t) :
    targetMmseCombiner G Q σ_sq_s g f σ_fc_sq p α j =
      mmseCombiner (linearIncidentPower G p) Q (fun i ↦ vmaciChannelVec α (g i) f)
        α σ_sq_s f σ_fc_sq (Fin.castAdd N_c j) := by rfl

end TargetMmse

/-- **Algorithm 2 MMSE Filter Update Preserves `power-opt` Feasibility**. -/
theorem mmseCombiner_update_preserves_isPowerOptFeasible {K R N_t N_c : ℕ}
    {G : Fin (N_t + N_c) → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m)
    {Q : Fin (N_t + N_c) → ℝ} (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    (w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R))
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (P_max : ℝ)
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)) {p : Fin N_t → ℝ}
    (hp : IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max V p) :
    IsPowerOptFeasible G Q ψ w α σ_sq_s f σ_fc_sq P_max
      (fun j ↦ mmseCombiner (linearIncidentPower G p) Q w α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j)) p := by
  rw [isPowerOptFeasible_def] at hp ⊢
  rcases hp with ⟨hp_nonneg, hsinr, hP⟩
  have hδ : ∀ i, 0 ≤ linearIncidentPower G p i :=
    fun i ↦ linearIncidentPower_nonneg (hG i) hp_nonneg
  exact ⟨hp_nonneg, fun j ↦ (hsinr j).trans
    (objectSinr_le_mmseCombiner hδ hQ w hα hσ f hfc (Fin.castAdd N_c j) (V j)), hP⟩

/-- **Algorithm 2 MMSE Filter Update Preserves `amp-opt` Feasibility**. -/
theorem mmseCombiner_update_preserves_isAmpOptFeasible {K R N_t N_c : ℕ}
    {δ Q : Fin (N_t + N_c) → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    {σ_sq_s : Fin K → ℝ} (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq) (α_max : ℝ)
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)) {α : Fin K → ℝ}
    (hα_feas : IsAmpOptFeasible δ Q ψ σ_sq_s g f σ_fc_sq α_max V α) :
    IsAmpOptFeasible δ Q ψ σ_sq_s g f σ_fc_sq α_max
      (fun j ↦ mmseCombiner δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j)) α := by
  rw [isAmpOptFeasible_def] at hα_feas ⊢
  rcases hα_feas with ⟨hα_nonneg, hsinr, hA⟩
  exact ⟨hα_nonneg, fun j ↦ (hsinr j).trans
    (objectSinr_le_mmseCombiner hδ hQ (fun i ↦ vmaciChannelVec α (g i) f)
      hα_nonneg hσ f hfc (Fin.castAdd N_c j) (V j)), hA⟩

/-- **Algorithm 2 Whitened ZF Filter Update Preserves Target SINR Unconditionally under Colored
Noise** (Subsection V-B, line 441 of `arXiv:2205.08263v1`). -/
theorem whitenedZfCombinerVec_update_preserves_sinr {K R N_t N_c : ℕ}
    {δ Q : Fin (N_t + N_c) → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    {w : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin K × Fin R)}
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hW : IsUnit ((vmaciChannelMatrix w)ᴴ * vmaciChannelMatrix w))
    {V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : ∀ j : Fin N_t, IsZeroForcingCombiner w (Fin.castAdd N_c j) (V j))
    (hsinr : ∀ j : Fin N_t,
      ψ j ≤ objectSinr δ Q w α σ_sq_s f σ_fc_sq (Fin.castAdd N_c j) (V j)) :
    ∀ j : Fin N_t,
      ψ j ≤ objectSinr δ Q w α σ_sq_s f σ_fc_sq (Fin.castAdd N_c j)
        (whitenedZfCombinerVec α σ_sq_s f σ_fc_sq w (Fin.castAdd N_c j)) :=
  fun j ↦ (hsinr j).trans
    (objectSinr_le_whitenedZfCombinerVec (hδ _) (hQ _) hα hσ f hfc hW (hzf j))

/-- **Algorithm 2 Unwhitened ZF Filter Update Preserves Target SINR under Uniform Sensor Noise**
(Subsection V-B, line 441 of `arXiv:2205.08263v1`). -/
theorem zfCombinerVec_update_preserves_sinr_of_uniform_sensor_noise {K R N_t N_c : ℕ}
    {δ Q : Fin (N_t + N_c) → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hQ : ∀ i, 0 ≤ Q i) (ψ : Fin N_t → ℝ)
    {α σ_sq_s : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hσ : ∀ k, 0 ≤ σ_sq_s k)
    (g : Fin (N_t + N_c) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {σ_fc_sq : ℝ} (hfc : 0 < σ_fc_sq)
    (hW : IsUnit ((vmaciChannelMatrix (fun i ↦ vmaciChannelVec α (g i) f))ᴴ *
      vmaciChannelMatrix (fun i ↦ vmaciChannelVec α (g i) f)))
    (hunif : ∃ c : ℝ, ∀ k : Fin K, f k ≠ 0 → α k ≠ 0 → α k * σ_sq_s k * ‖f k‖ ^ 2 = c)
    {V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : ∀ j : Fin N_t,
      IsZeroForcingCombiner (fun i ↦ vmaciChannelVec α (g i) f) (Fin.castAdd N_c j) (V j))
    (hsinr : ∀ j : Fin N_t,
      ψ j ≤ objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j) (V j)) :
    ∀ j : Fin N_t,
      ψ j ≤ objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq
        (Fin.castAdd N_c j)
        (zfCombinerVec (fun i ↦ vmaciChannelVec α (g i) f) (Fin.castAdd N_c j)) :=
  fun j ↦ (hsinr j).trans
    (objectSinr_le_zfCombinerVec_of_uniform_sensor_noise (hδ _) (hQ _) hα hσ g f hfc hW hunif
      (hzf j))

section Alg2Convergence

variable {K R N_t N_c : ℕ}
  {G : Fin (N_t + N_c) → Fin N_t → ℝ} {Q : Fin (N_t + N_c) → ℝ} (ψ : Fin N_t → ℝ)
  {σ_sq_s : Fin K → ℝ} (g : Fin (N_t + N_c) → Fin K → ℂ)
  (f : Fin K → EuclideanSpace ℂ (Fin R)) {σ_fc_sq : ℝ} (P_max α_max : ℝ)
  {p : ℕ → Fin N_t → ℝ} {α : ℕ → Fin K → ℝ}
  (hG : ∀ i m, 0 ≤ G i m) (hQ : ∀ i, 0 ≤ Q i) (hσ : ∀ k, 0 ≤ σ_sq_s k) (hfc : 0 < σ_fc_sq)
  (hfeas0 : IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α 0) (g i) f)
    (α 0) σ_sq_s f σ_fc_sq P_max
    (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p 0) (α 0)) (p 0))
  (hα0 : (∀ k, 0 ≤ α 0 k) ∧ (∀ k, α 0 k ≤ α_max))
  (hp_feas : ∀ q, IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f)
    (α q) σ_sq_s f σ_fc_sq P_max
    (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (p (q + 1)))
  (hp_min : ∀ q, IsMinOn txPowerCost
    {p' | IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f)
      (α q) σ_sq_s f σ_fc_sq P_max
      (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) p'} (p (q + 1)))
  (hα_feas : ∀ q, IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f
    σ_fc_sq α_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) (α (q + 1)))
  (hα_min : ∀ q, IsMinOn sensorAmpCost
    {β | IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f
      σ_fc_sq α_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) β}
    (α (q + 1)))

include hG hQ hσ hfc hfeas0 hα0 hp_feas hp_min hα_feas hα_min

/-- **End-to-End Algorithm 2 Feasibility and Monotonic Cost Descent**:
from initial feasibility `(p 0, α 0)` with `0 ≤ α 0 k ≤ α_max` and the per-iteration `power-opt` /
MMSE / `amp-opt` / MMSE recurrence, every `(p q, α q)` is feasible for both `IsPowerOptFeasible`
and `IsAmpOptFeasible` with its updated MMSE combiner, and $E^{(q+1)} \le E^{(q)}$ for all $q$. -/
theorem alg2_mmse_iterates_feasible :
    ∀ q,
      IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f)
          (α q) σ_sq_s f σ_fc_sq P_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (p q) ∧
        IsAmpOptFeasible (linearIncidentPower G (p q)) Q ψ σ_sq_s g f σ_fc_sq α_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (α q) ∧
        totalPowerCost (p (q + 1)) (α (q + 1)) ≤ totalPowerCost (p q) (α q) := by
  have hall_feas : ∀ q,
      IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f)
          (α q) σ_sq_s f σ_fc_sq P_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (p q) ∧
        IsAmpOptFeasible (linearIncidentPower G (p q)) Q ψ σ_sq_s g f σ_fc_sq α_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (α q) := by
    intro q
    induction q with
    | zero =>
      refine ⟨hfeas0, ?_⟩
      rw [isAmpOptFeasible_def]
      exact ⟨hα0.1, (isPowerOptFeasible_def .. ▸ hfeas0).2.1, hα0.2⟩
    | succ q _ =>
      have hp1 := hp_feas q
      rw [isPowerOptFeasible_def] at hp1
      have hδ1 : ∀ i, 0 ≤ linearIncidentPower G (p (q + 1)) i :=
        fun i ↦ linearIncidentPower_nonneg (hG i) hp1.1
      have hα1_upd :
          IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f σ_fc_sq α_max
            (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α (q + 1))) (α (q + 1)) :=
        mmseCombiner_update_preserves_isAmpOptFeasible hδ1 hQ ψ hσ g f hfc α_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) (hα_feas q)
      refine ⟨?_, hα1_upd⟩
      rw [isPowerOptFeasible_def]
      exact ⟨hp1.1, (isAmpOptFeasible_def .. ▸ hα1_upd).2.1, hp1.2.2⟩
  intro q
  obtain ⟨hpq, hαq⟩ := hall_feas q
  refine ⟨hpq, hαq, ?_⟩
  have htx : txPowerCost (p (q + 1)) ≤ txPowerCost (p q) := hp_min q hpq
  have hαq_b := isAmpOptFeasible_def .. ▸ hαq
  have hmid_pow := mmseCombiner_update_preserves_isPowerOptFeasible hG hQ ψ
    (fun i ↦ vmaciChannelVec (α q) (g i) f) hαq_b.1 hσ f hfc P_max
    (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (hp_feas q)
  have hmid_amp :
      IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f σ_fc_sq α_max
        (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) (α q) := by
    rw [isAmpOptFeasible_def]
    exact ⟨hαq_b.1, (isPowerOptFeasible_def .. ▸ hmid_pow).2.1, hαq_b.2.2⟩
  have hamp : sensorAmpCost (α (q + 1)) ≤ sensorAmpCost (α q) := hα_min q hmid_amp
  rw [totalPowerCost_eq_txPowerCost_add_sensorAmpCost,
    totalPowerCost_eq_txPowerCost_add_sensorAmpCost]
  exact add_le_add htx hamp

/-- **End-to-End Algorithm 2 Monotonicity**: the total power sequence
$q \mapsto E^{(q)}$ is `Antitone`. -/
theorem alg2_mmse_totalPowerCost_antitone :
    Antitone (fun q ↦ totalPowerCost (p q) (α q)) :=
  antitone_nat_of_succ_le fun q ↦
    (alg2_mmse_iterates_feasible ψ g f P_max α_max hG hQ hσ hfc hfeas0 hα0 hp_feas hp_min
      hα_feas hα_min q).2.2

/-- **End-to-End Algorithm 2 Convergence**: the total power sequence
$q \mapsto E^{(q)}$ converges to a finite limit $L \ge 0$ with $L \le E^{(q)}$ for all $q$. -/
theorem alg2_mmse_totalPowerCost_tendsto :
    ∃ L : ℝ,
      Tendsto (fun q ↦ totalPowerCost (p q) (α q)) atTop (nhds L) ∧
        0 ≤ L ∧ ∀ q, L ≤ totalPowerCost (p q) (α q) := by
  have hall := alg2_mmse_iterates_feasible ψ g f P_max α_max hG hQ hσ hfc hfeas0 hα0 hp_feas
    hp_min hα_feas hα_min
  have hanti : Antitone (fun q ↦ totalPowerCost (p q) (α q)) :=
    antitone_nat_of_succ_le fun q ↦ (hall q).2.2
  have hnonneg : ∀ q, 0 ≤ totalPowerCost (p q) (α q) := fun q ↦
    totalPowerCost_nonneg (isPowerOptFeasible_def .. ▸ (hall q).1).1
      (isAmpOptFeasible_def .. ▸ (hall q).2.1).1
  have hbdd : BddBelow (Set.range fun q ↦ totalPowerCost (p q) (α q)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact hnonneg q⟩
  exact ⟨⨅ q, totalPowerCost (p q) (α q), tendsto_atTop_ciInf hanti hbdd,
    le_ciInf hnonneg, fun q ↦ ciInf_le hbdd q⟩

end Alg2Convergence

/-- **Concrete Non-Vacuity Witness for Algorithm 2**: on a genuine
$N_t = 2, N_c = 1, K = 2, R = 1$ system with active interfering clutter ($G_{2, 0} = 1/2, Q_2 = 1,
g_{2, 0} = 1$), positive sensor and FC noise ($\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 = 1$),
SINR targets $\psi = (1, 1)$, and budgets $P_{\max} = 10, \alpha_{\max} = 4$, the trajectory
$p^{(0)} = (4, 3), p^{(q+1)} = (3, 2), \alpha^{(q)} = (2, 1)$ satisfies all hypotheses of
`alg2_mmse_iterates_feasible` with strict initial descent $E^{(1)} = 8 < 10 = E^{(0)}$. -/
theorem alg2_mmse_nonvacuity_witness :
    let G : Fin (2 + 1) → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1 / 2, 0]]
    let Q : Fin (2 + 1) → ℝ := ![1, 1, 1]
    let ψ : Fin 2 → ℝ := ![1, 1]
    let σ_sq_s : Fin 2 → ℝ := ![1, 1]
    let g : Fin (2 + 1) → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 0]]
    let f : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let σ_fc_sq : ℝ := 1
    let P_max : ℝ := 10
    let α_max : ℝ := 4
    let p : ℕ → Fin 2 → ℝ := fun q ↦ if q = 0 then ![4, 3] else ![3, 2]
    let α : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
    IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α 0) (g i) f) (α 0) σ_sq_s f σ_fc_sq
        P_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p 0) (α 0)) (p 0) ∧
      ((∀ k, 0 ≤ α 0 k) ∧ (∀ k, α 0 k ≤ α_max)) ∧
      (∀ q, IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f) (α q) σ_sq_s f
        σ_fc_sq P_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) (p (q + 1))) ∧
      (∀ q, IsMinOn txPowerCost
        {p' | IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f) (α q) σ_sq_s f
          σ_fc_sq P_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) p'}
        (p (q + 1))) ∧
      (∀ q, IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f σ_fc_sq α_max
        (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) (α (q + 1))) ∧
      (∀ q, IsMinOn sensorAmpCost
        {β | IsAmpOptFeasible (linearIncidentPower G (p (q + 1))) Q ψ σ_sq_s g f σ_fc_sq α_max
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p (q + 1)) (α q)) β} (α (q + 1))) ∧
      totalPowerCost (p 1) (α 1) < totalPowerCost (p 0) (α 0) := by
  intro G Q ψ σ_sq_s g f σ_fc_sq P_max α_max p α
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 1) :=
    fun j ↦ WithLp.toLp 2 (fun kr ↦ if kr.1 = j then 1 else 0)
  have hG : ∀ i m, 0 ≤ G i m := fun i m ↦ by fin_cases i <;> fin_cases m <;> norm_num [G]
  have hQ : ∀ i, 0 ≤ Q i := fun i ↦ by fin_cases i <;> norm_num [Q]
  have hσ : ∀ k, 0 ≤ σ_sq_s k := fun k ↦ by fin_cases k <;> norm_num [σ_sq_s]
  have hδ_eval (p' : Fin 2 → ℝ) :
      linearIncidentPower G p' 0 = p' 0 ∧ linearIncidentPower G p' 1 = p' 1 ∧
        linearIncidentPower G p' 2 = (1 / 2 : ℝ) * p' 0 :=
    ⟨by simp [linearIncidentPower_apply, Fin.sum_univ_two, G],
     by simp [linearIncidentPower_apply, Fin.sum_univ_two, G],
     by simp [linearIncidentPower_apply, Fin.sum_univ_two, G]⟩
  have hinner_e (β : Fin 2 → ℝ) (j : Fin 2) (i : Fin 3) :
      ⟪e j, vmaciChannelVec β (g i) f⟫_ℂ = (Real.sqrt (β j) : ℂ) * g i j := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases j <;> simp [e, f, vmaciChannelVec_apply, RCLike.inner_apply]
  have hinner_e_symm (β : Fin 2 → ℝ) (i : Fin 3) (j : Fin 2) :
      ⟪vmaciChannelVec β (g i) f, e j⟫_ℂ = (Real.sqrt (β j) : ℂ) * star (g i j) := by
    rw [← inner_conj_symm, hinner_e, map_mul, Complex.conj_ofReal]; rfl
  have hnorm_inner_e (β : Fin 2 → ℝ) (hβ : ∀ k, 0 ≤ β k) (j : Fin 2) (i : Fin 3) :
      ‖⟪e j, vmaciChannelVec β (g i) f⟫_ℂ‖ ^ 2 = β j * ‖g i j‖ ^ 2 := by
    rw [hinner_e, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg (β j)), Real.sq_sqrt (hβ j)]
  have hsinr_e (p' β : Fin 2 → ℝ) (hβ : ∀ k, 0 ≤ β k) :
      objectSinr (linearIncidentPower G p') Q (fun i ↦ vmaciChannelVec β (g i) f)
          β σ_sq_s f σ_fc_sq (Fin.castAdd 1 (0 : Fin 2)) (e 0) =
        (p' 0 * β 0) / ((1 / 2 : ℝ) * p' 0 * β 0 + β 0 + 1) ∧
      objectSinr (linearIncidentPower G p') Q (fun i ↦ vmaciChannelVec β (g i) f)
          β σ_sq_s f σ_fc_sq (Fin.castAdd 1 (1 : Fin 2)) (e 1) =
        (p' 1 * β 1) / (β 1 + 1) := by
    have herase0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have herase1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have hsensor (j : Fin 2) : sensorNoiseVar β σ_sq_s f (e j) = β j := by
      rw [sensorNoiseVar_eq_sum, Fin.sum_univ_two]; fin_cases j <;> simp [e, f, σ_sq_s]
    have hfc_e (j : Fin 2) : fcNoiseVar σ_fc_sq (e j) = 1 := by
      rw [fcNoiseVar_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases j <;> simp [e, σ_fc_sq]
    have hδp := hδ_eval p'
    have hc0 : Fin.castAdd 1 (0 : Fin 2) = (0 : Fin 3) := rfl
    have hc1 : Fin.castAdd 1 (1 : Fin 2) = (1 : Fin 3) := rfl
    constructor
    · rw [hc0, objectSinr_def, desiredSignalVar_def, interferenceVar_def, herase0,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hnorm_inner_e β hβ 0 0,
        hnorm_inner_e β hβ 0 1, hnorm_inner_e β hβ 0 2, hsensor 0, hfc_e 0, hδp.1, hδp.2.2]
      simp [Q, g]
    · rw [hc1, objectSinr_def, desiredSignalVar_def, interferenceVar_def, herase1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hnorm_inner_e β hβ 1 1,
        hnorm_inner_e β hβ 1 0, hnorm_inner_e β hβ 1 2, hsensor 1, hfc_e 1, hδp.2.1]
      simp [Q, g]
  have hmmse_smul (p' : Fin 2 → ℝ) (hp' : ∀ m, 0 ≤ p' m)
      (β : Fin 2 → ℝ) (hβ : ∀ k, 0 < β k) (j : Fin 2) :
      ∃ c : ℂ, c ≠ 0 ∧ targetMmseCombiner G Q σ_sq_s g f σ_fc_sq p' β j = c • e j := by
    have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ (hβ k).le
    set R_y := rxTotalCov (linearIncidentPower G p') Q
      (fun i ↦ vmaciChannelVec β (g i) f) β σ_sq_s f σ_fc_sq
    have hRy : R_y.PosDef := rxTotalCov_posDef
      (fun i ↦ linearIncidentPower_nonneg (hG i) hp') hQ _ hβ_nn hσ f one_pos
    have hsq (k : Fin 2) : (Real.sqrt (β k) : ℂ) * (Real.sqrt (β k) : ℂ) = (β k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hβ_nn k)
    let d : Fin 2 → ℝ := ![(3 / 2 : ℝ) * p' 0 * β 0 + β 0 + 1, p' 1 * β 1 + β 1 + 1]
    have hd_pos : 0 < d j := by
      fin_cases j
      · have := hp' 0; have := hβ 0; dsimp [d]; positivity
      · have := hp' 1; have := hβ 1; dsimp [d]; positivity
    have hRy_ej : R_y.mulVec (e j).ofLp = (d j : ℂ) • (e j).ofLp := by
      ext ⟨k, r⟩; fin_cases r
      simp only [R_y, rxTotalCov_def, Matrix.add_mulVec, Pi.add_apply, Matrix.sum_mulVec,
        Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, vecOuter_mulVec,
        totalNoiseCov_def, sensorNoiseCov_mulVec, Matrix.one_mulVec, hinner_e_symm]
      fin_cases j <;> fin_cases k <;>
        simp [d, G, Q, g, σ_sq_s, σ_fc_sq, f, e, vmaciChannelVec_apply, Fin.sum_univ_three]
      · have h0 := hsq 0; linear_combination ((3 / 2 : ℂ) * (p' 0 : ℂ)) * h0
      · have h1 := hsq 1; linear_combination (p' 1 : ℂ) * h1
    have hw_eq : (vmaciChannelVec β (g (Fin.castAdd 1 j)) f).ofLp =
        (Real.sqrt (β j) : ℂ) • (e j).ofLp := by
      ext ⟨k, r⟩; fin_cases r; fin_cases j <;> fin_cases k <;> simp [vmaciChannelVec_apply, g, f, e]
    refine ⟨((Real.sqrt (β j) / d j : ℝ) : ℂ),
      by exact_mod_cast (div_pos (Real.sqrt_pos.mpr (hβ j)) hd_pos).ne', ?_⟩
    apply WithLp.ofLp_injective 2
    apply hRy.mulVec_injective
    change R_y.mulVec (R_y⁻¹.mulVec (vmaciChannelVec β (g (Fin.castAdd 1 j)) f).ofLp) =
      R_y.mulVec (((Real.sqrt (β j) / d j : ℝ) : ℂ) • (e j).ofLp)
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hRy.isUnit), Matrix.one_mulVec,
      Matrix.mulVec_smul, hRy_ej, smul_smul, hw_eq]
    congr 1; norm_cast; exact (div_mul_cancel₀ _ hd_pos.ne').symm
  have hsinr_mmse (p' : Fin 2 → ℝ) (hp' : ∀ m, 0 ≤ p' m)
      (β : Fin 2 → ℝ) (hβ : ∀ k, 0 < β k)
      (p'' β' : Fin 2 → ℝ) (hβ' : ∀ k, 0 ≤ β' k) :
      objectSinr (linearIncidentPower G p'') Q (fun i ↦ vmaciChannelVec β' (g i) f)
          β' σ_sq_s f σ_fc_sq (Fin.castAdd 1 (0 : Fin 2))
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq p' β 0) =
        (p'' 0 * β' 0) / ((1 / 2 : ℝ) * p'' 0 * β' 0 + β' 0 + 1) ∧
      objectSinr (linearIncidentPower G p'') Q (fun i ↦ vmaciChannelVec β' (g i) f)
          β' σ_sq_s f σ_fc_sq (Fin.castAdd 1 (1 : Fin 2))
          (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq p' β 1) =
        (p'' 1 * β' 1) / (β' 1 + 1) := by
    obtain ⟨c0, hc0, hv0⟩ := hmmse_smul p' hp' β hβ 0
    obtain ⟨c1, hc1, hv1⟩ := hmmse_smul p' hp' β hβ 1
    rw [hv0, hv1, objectSinr_smul _ _ _ _ _ _ _ _ _ hc0, objectSinr_smul _ _ _ _ _ _ _ _ _ hc1]
    exact hsinr_e p'' β' hβ'
  have hp_nn (q : ℕ) : ∀ m : Fin 2, 0 ≤ p q m :=
    Fin.forall_fin_two.mpr ⟨by dsimp [p]; split_ifs <;> norm_num,
      by dsimp [p]; split_ifs <;> norm_num⟩
  have hα_pos (q : ℕ) : ∀ k : Fin 2, 0 < α q k :=
    Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩
  have hα_nn (q : ℕ) : ∀ k : Fin 2, 0 ≤ α q k := fun k ↦ (hα_pos q k).le
  have hpow_feas_of (q : ℕ) (p'' : Fin 2 → ℝ) (h0 : 3 ≤ p'' 0) (h1 : 2 ≤ p'' 1)
      (hsum : p'' 0 + p'' 1 ≤ 10) :
      IsPowerOptFeasible G Q ψ (fun i ↦ vmaciChannelVec (α q) (g i) f) (α q) σ_sq_s f σ_fc_sq
        P_max (targetMmseCombiner G Q σ_sq_s g f σ_fc_sq (p q) (α q)) p'' := by
    rw [isPowerOptFeasible_def]
    have hs := hsinr_mmse (p q) (hp_nn q) (α q) (hα_pos q) p'' (α q) (hα_nn q)
    refine ⟨Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hs.1]; simp only [ψ, α, Matrix.cons_val_zero]; rw [le_div_iff₀ (by linarith)]; linarith
    · rw [hs.2]; simp only [ψ, α, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [le_div_iff₀ (by linarith)]; linarith
    · rw [txPowerCost_def, Fin.sum_univ_two]; exact hsum
  refine ⟨hpow_feas_of 0 (p 0) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]),
    ⟨hα_nn 0, Fin.forall_fin_two.mpr ⟨by norm_num [α, α_max], by norm_num [α, α_max]⟩⟩,
    fun q ↦ hpow_feas_of q (p (q + 1)) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]),
    ?_, ?_, ?_, ?_⟩
  · intro q p' hp'
    rw [Set.mem_ofPred_eq, isPowerOptFeasible_def] at hp'
    have hs := hsinr_mmse (p q) (hp_nn q) (α q) (hα_pos q) p' (α q) (hα_nn q)
    have h0 := hp'.2.1 0; have h1 := hp'.2.1 1
    rw [hs.1] at h0; rw [hs.2] at h1
    simp only [ψ, α, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [le_div_iff₀ (by linarith [hp'.1 0])] at h0
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)] at h1
    change txPowerCost (p (q + 1)) ≤ txPowerCost p'
    rw [txPowerCost_def, txPowerCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p, Nat.succ_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · intro q
    rw [isAmpOptFeasible_def]
    have hs := hsinr_mmse (p (q + 1)) (hp_nn (q + 1)) (α q) (hα_pos q)
      (p (q + 1)) (α (q + 1)) (hα_nn (q + 1))
    refine ⟨hα_nn (q + 1), Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [α, α_max], by norm_num [α, α_max]⟩⟩
    · rw [hs.1]; simp [ψ, p, α]; norm_num
    · rw [hs.2]; simp [ψ, p, α]; norm_num
  · intro q β hβ_feas
    rw [Set.mem_ofPred_eq, isAmpOptFeasible_def] at hβ_feas
    have hs := hsinr_mmse (p (q + 1)) (hp_nn (q + 1)) (α q) (hα_pos q) (p (q + 1)) β hβ_feas.1
    have h0 := hβ_feas.2.1 0; have h1 := hβ_feas.2.1 1
    rw [hs.1] at h0; rw [hs.2] at h1
    simp only [ψ, p, Nat.succ_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [le_div_iff₀ (by linarith [hβ_feas.1 0])] at h0
    rw [le_div_iff₀ (by linarith [hβ_feas.1 1])] at h1
    change sensorAmpCost (α (q + 1)) ≤ sensorAmpCost β
    rw [sensorAmpCost_def, sensorAmpCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rw [totalPowerCost_def, totalPowerCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [p, α]; norm_num

end Papers.arxiv_2205_08263
