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

public import Papers.arxiv_2204_09350.Defs

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section II Derivations, Zero-Forcing / CE Combining, and Problem P1 Feasibility

Formalization of the physical-layer derivations, interference-cancellation theorems, user pairing
properties, and joint energy-efficiency optimization problem $\mathbf{P1}$ from Section II of
`arXiv:2204.09350v1`.

## Main declarations

* `Papers.arxiv_2204_09350.distPB_sq_eq`, `Papers.arxiv_2204_09350.distUser_sq_eq`,
  `Papers.arxiv_2204_09350.distPB_pos`, `Papers.arxiv_2204_09350.distUser_pos`: exact 3D
  Euclidean distance identities and strict positivity.
* `Papers.arxiv_2204_09350.sq_norm_ulaSteeringVec`,
  `Papers.arxiv_2204_09350.norm_ulaSteeringVec`,
  `Papers.arxiv_2204_09350.wptHarvestedPower_eq_of_steering`,
  `Papers.arxiv_2204_09350.sq_norm_userChannelVec`: unit-norm ULA array steering identity
  $\|\mathbf{a}(\theta)\|_2 = 1$ and closed-form WPT harvested power $P_T$ under steering-vector
  energy beamforming.
* `Papers.arxiv_2204_09350.propulsionPower_zero`, `Papers.arxiv_2204_09350.totalEnergy_pos`:
  hovering propulsion specialization $P_{\mathrm{prop}}(0) = P_0 + P_i$ and strict positivity of
  $E_{\mathrm{sum}}$.
* `Papers.arxiv_2204_09350.ccPostProcessedSignal_eq_of_zf`,
  `Papers.arxiv_2204_09350.cePostProcessedSignal_eq_of_jointZf`,
  `Papers.arxiv_2204_09350.exists_zfPrecoder_of_le`,
  `Papers.arxiv_2204_09350.exists_ceCombiner_of_le`,
  `Papers.arxiv_2204_09350.exists_jointZfPrecoder_of_le`,
  `Papers.arxiv_2204_09350.exists_ceCombiner_interference_nonzero`: inter-pair interference
  elimination via ZF precoding, orthogonal-complement existence when $N \le M$ or $2N \le M$,
  and counterexample showing Eq. (12) CE combining fails to cancel inter-pair interference in
  Eq. (11).
* `Papers.arxiv_2204_09350.userPairing_order_and_pathLoss`,
  `Papers.arxiv_2204_09350.userPairing_antitone_order_and_pathLoss`: radial distance ordering
  and strict path-loss advantage $\beta_{n,2} < \beta_{n,1}$ under the two-user NOMA pairing
  schemes.
* `Papers.arxiv_2204_09350.IsFeasibleP1`, `Papers.arxiv_2204_09350.IsOptimalP1`,
  `Papers.arxiv_2204_09350.exists_feasibleP1_tableNomaNetwork`,
  `Papers.arxiv_2204_09350.exists_feasibleP1_unitNorm_tableNomaNetwork`: feasible set and
  optimality predicate for problem $\mathbf{P1}$, together with non-degenerate (and unit-norm
  certified) feasible solutions on `tableNomaNetwork`.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section II-A (`ll. 247–264`, Fig. 2): `userPairing_order_and_pathLoss`,
    `userPairing_antitone_order_and_pathLoss`.
  * Section II-A (`ll. 275–315`, `eq0`–`eq2`): `sq_norm_ulaSteeringVec`,
    `wptHarvestedPower_eq_of_steering`, `sq_norm_userChannelVec`.
  * Section II-A (`ll. 316–390`, `eq5`–`eq13`): `ccPostProcessedSignal_eq_of_zf`,
    `cePostProcessedSignal_eq_of_jointZf`, `exists_zfPrecoder_of_le`, `exists_ceCombiner_of_le`,
    `exists_jointZfPrecoder_of_le`.
  * Section II-A (`ll. 410–434`, `eq15`–`eq16`): `propulsionPower_zero`, `totalEnergy_pos`.
  * Section II-B (`ll. 435–460`, `equP1`): `IsFeasibleP1`, `IsOptimalP1`,
    `exists_feasibleP1_tableNomaNetwork`, `exists_feasibleP1_unitNorm_tableNomaNetwork`.

## Formalization Notes

* **Section II-A eqs. (10)–(12) (`ll. 370–385`)**: Eq. (12) (`IsCeInterPairNullCombiner`)
  requires $\mathbf{v}_{n,2}^H (\mathbf{h}_{m,2} \mathbf{h}_{m,2}^H \mathbf{q}_m) = 0$ for
  $m \ne n$, whereas Eq. (11) has $\mathbf{v}_{n,2}^H \mathbf{h}_{n,2} \mathbf{h}_{n,2}^H
  \mathbf{q}_m s_m$ with user $n$'s own channel $\mathbf{h}_{n,2}$ in every summand. Since
  $w_{n,2}^H = \mathbf{v}_{n,2}^H \mathbf{h}_{n,2}$ is a scalar, Eq. (12) does not cancel
  inter-pair interference at single-antenna CE user $n$ (`exists_ceCombiner_interference_nonzero`).
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section GeometryAndChannels

/-- Squared 3D Euclidean distance $d_{PU}^2 = (x_0 - x_b)^2 + (y_0 - y_b)^2 + h^2$ between the
UAV at $(x_0, y_0, h)$ and the power beacon at $(x_b, y_b, 0)$. -/
theorem distPB_sq_eq (net : NomaNetwork) (x₀ y₀ : ℝ) :
    distPB net x₀ y₀ ^ 2 =
      (x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 + net.altitude ^ 2 := by
  rw [distPB_apply, uavPos_apply, beaconPos_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Squared 3D Euclidean distance $d_{n,k}^2 = (x_0 - x_{n,k})^2 + (y_0 - y_{n,k})^2 +
(h - z_{n,k})^2$ between the UAV and $\mathrm{User}_{n,k}$. -/
theorem distUser_sq_eq (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    distUser net x₀ y₀ n k ^ 2 =
      (x₀ - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 +
        (net.altitude - net.userPos n k 2) ^ 2 := by
  rw [distUser_apply, uavPos_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Strict positivity $0 < d_{PU}$ of the UAV-to-beacon distance for any horizontal UAV
coordinates $(x_0, y_0)$, since $h > 0$. -/
theorem distPB_pos (net : NomaNetwork) (x₀ y₀ : ℝ) :
    0 < distPB net x₀ y₀ := by
  rw [distPB_apply]
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  have hsq : distPB net x₀ y₀ ^ 2 = 0 := by rw [distPB_apply, hzero]; norm_num
  rw [distPB_sq_eq] at hsq
  have halt : 0 < net.altitude ^ 2 := sq_pos_of_pos net.altitude_pos
  nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]

/-- Strict positivity $0 < d_{n,k}$ of the UAV-to-user distance whenever $z_{n,k} < h$ (or
when $(x_0, y_0, h) \neq (x_{n,k}, y_{n,k}, z_{n,k})$). -/
theorem distUser_pos_of_ne (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2)
    (hne : uavPos net x₀ y₀ ≠ net.userPos n k) :
    0 < distUser net x₀ y₀ n k := by
  rw [distUser_apply]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)

/-- Strict positivity $0 < d_{n,k}$ of the UAV-to-user distance when the ground user lies below
the UAV altitude ($z_{n,k} < h$). -/
theorem distUser_pos (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2)
    (hz : net.userPos n k 2 < net.altitude) :
    0 < distUser net x₀ y₀ n k := by
  refine distUser_pos_of_ne net x₀ y₀ n k fun heq ↦ ?_
  have h2 : uavPos net x₀ y₀ 2 = net.userPos n k 2 := congrArg (fun v ↦ v 2) heq
  simp only [uavPos_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  linarith

/-- Strict positivity $0 < \beta_{PU}$ of the beacon-to-UAV path loss. -/
theorem pathLossPB_pos (net : NomaNetwork) (x₀ y₀ : ℝ) :
    0 < pathLossPB net x₀ y₀ := by
  rw [pathLossPB_apply]
  exact mul_pos net.refPathLoss_pos (Real.rpow_pos_of_pos (distPB_pos net x₀ y₀) _)

/-- Strict positivity $0 < \beta_{n,k}$ of the UAV-to-user path loss when $d_{n,k} > 0$. -/
theorem pathLossUser_pos (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2)
    (hd : 0 < distUser net x₀ y₀ n k) :
    0 < pathLossUser net x₀ y₀ n k := by
  rw [pathLossUser_apply]
  exact mul_pos net.refPathLoss_pos (Real.rpow_pos_of_pos hd _)

/-- Unit squared Euclidean norm $\|\mathbf{a}(\theta)\|_2^2 = 1$ of the $M$-element ULA steering
vector for any $M \ge 1$ and $\theta \in \mathbb{R}$. -/
theorem sq_norm_ulaSteeringVec {M : ℕ} (hM : 0 < M) (d lam θ : ℝ) :
    ‖ulaSteeringVec M d lam θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ m : Fin M, ‖ulaSteeringVec M d lam θ m‖ ^ 2 = (1 : ℝ) / M := by
    intro m
    rw [ulaSteeringVec_apply, norm_mul, Complex.norm_real,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg M), one_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Unit Euclidean norm $\|\mathbf{a}(\theta)\|_2 = 1$ of the $M$-element ULA steering vector for
any $M \ge 1$ and $\theta \in \mathbb{R}$. -/
theorem norm_ulaSteeringVec {M : ℕ} (hM : 0 < M) (d lam θ : ℝ) :
    ‖ulaSteeringVec M d lam θ‖ = 1 := by
  have hsq : ‖ulaSteeringVec M d lam θ‖ ^ 2 = 1 ^ 2 := by
    rw [sq_norm_ulaSteeringVec hM d lam θ, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Closed-form harvested UAV transmit power
$P_T = \frac{\tau M^2 \beta_{PU} P \xi}{T - \tau}$
under matched-filter energy beamforming $\mathbf{W}_{PU} = \mathbf{a}(\theta_{PU})$. -/
theorem wptHarvestedPower_eq_of_steering (net : NomaNetwork) (x₀ y₀ τ : ℝ) :
    wptHarvestedPower net x₀ y₀ τ
      (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)) =
      τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ *
        net.beaconPower * net.harvestEff / (net.cycleTime - τ) := by
  let a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)
  let c : ℂ := ((Real.sqrt ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀) : ℝ) : ℂ)
  let rxVec : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec a.ofLp)
  have ha_sum : ∑ j : Fin net.numAntennas, star (a j) * a j = (1 : ℂ) := by
    have h1 := sq_norm_ulaSteeringVec net.numAntennas_pos net.antennaSpacing net.wavelength
      (aodPB net x₀ y₀)
    have h2 : (∑ j : Fin net.numAntennas, star (a j) * a j : ℂ) =
        ((∑ j : Fin net.numAntennas, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : star (a j) = starRingEnd ℂ (a j) := rfl
      rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h2, ← EuclideanSpace.norm_sq_eq, h1, Complex.ofReal_one]
  have hrx : rxVec = c • a := by
    ext i
    rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
    simp only [wptChannelMatrix_apply, c, a]
    have hsum : (∑ j : Fin net.numAntennas, c * (a i * star (a j)) * a j) =
        c * a i * ∑ j : Fin net.numAntennas, star (a j) * a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, ha_sum, mul_one]
  have hnorm_rx : ‖rxVec‖ ^ 2 = (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ := by
    rw [hrx, norm_smul, mul_pow, sq_norm_ulaSteeringVec net.numAntennas_pos, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (sq_nonneg _) (pathLossPB_pos net x₀ y₀).le)]
  rw [wptHarvestedPower_apply]
  change τ * ‖rxVec‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ) = _
  rw [hnorm_rx]
  ring

/-- Squared Euclidean norm $\|\mathbf{h}_{n,k}\|_2^2 = M \beta_{n,k}$ of the LoS downlink channel
vector for $\mathrm{User}_{n,k}$. -/
theorem sq_norm_userChannelVec (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) (hd : 0 < distUser net x₀ y₀ n k) :
    ‖userChannelVec net x₀ y₀ n k‖ ^ 2 =
      (net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k := by
  rw [userChannelVec_def, norm_smul, mul_pow,
    sq_norm_ulaSteeringVec net.numAntennas_pos, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (pathLossUser_pos net x₀ y₀ n k hd).le)]

end GeometryAndChannels

section PrecodingAndCombining

/-- Post-processed signal at CC user $m$ after combining by $w_{m,1}$ and precoding by
$\{\mathbf{q}_n\}_{n=1}^N$. -/
noncomputable def ccPostProcessedSignal (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (m : Fin net.numPairs) : ℂ :=
  star (wCC m) *
    ((∑ n : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ m 0) (q n) * s n) + noise m)

/-- Definitional equation for `Papers.arxiv_2204_09350.ccPostProcessedSignal`. -/
theorem ccPostProcessedSignal_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (m : Fin net.numPairs) :
    ccPostProcessedSignal net x₀ y₀ wCC q s noise m =
      star (wCC m) *
        ((∑ n : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ m 0) (q n) * s n) +
          noise m) :=
  rfl

@[simp, grind =]
theorem ccPostProcessedSignal_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (m : Fin net.numPairs) :
    ccPostProcessedSignal net x₀ y₀ wCC q s noise m =
      star (wCC m) *
        ((∑ n : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ m 0) (q n) * s n) +
          noise m) :=
  rfl

/-- Under zero-forcing precoding (`IsZeroForcingPrecoder`) with nonzero combining weights
$w_{m,1} \neq 0$, all inter-pair interference terms $n \neq m$ vanish in CC user $m$'s
post-processed signal. -/
theorem ccPostProcessedSignal_eq_of_zf (net : NomaNetwork) (x₀ y₀ : ℝ)
    (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (hw : ∀ m, wCC m ≠ 0)
    (hzf : IsZeroForcingPrecoder net x₀ y₀ wCC q) (m : Fin net.numPairs) :
    ccPostProcessedSignal net x₀ y₀ wCC q s noise m =
      star (wCC m) * (inner ℂ (userChannelVec net x₀ y₀ m 0) (q m) * s m + noise m) := by
  rw [ccPostProcessedSignal_apply]
  congr 2
  refine Finset.sum_eq_single m (fun n _ hnm ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
  have hinner := hzf m n hnm.symm
  rw [inner_smul_left, mul_eq_zero] at hinner
  rcases hinner with hstar | hzero
  · exact absurd (star_eq_zero.mp hstar) (hw m)
  · rw [hzero, zero_mul]

/-- Post-processed signal at CE user $n$ after receive combining with vector $\mathbf{v}_{n,2}$
so that $w_{n,2}^H = \mathbf{v}_{n,2}^H \mathbf{h}_{n,2}$ (Eqs. (7), (10), and (11)). -/
noncomputable def cePostProcessedSignal (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (n : Fin net.numPairs) : ℂ :=
  inner ℂ (vCE n) (userChannelVec net x₀ y₀ n 1) *
    ((∑ m : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ n 1) (q m) * s m) + noise n)

/-- Definitional equation for `Papers.arxiv_2204_09350.cePostProcessedSignal`. -/
theorem cePostProcessedSignal_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (n : Fin net.numPairs) :
    cePostProcessedSignal net x₀ y₀ q vCE s noise n =
      inner ℂ (vCE n) (userChannelVec net x₀ y₀ n 1) *
        ((∑ m : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ n 1) (q m) * s m) +
          noise n) :=
  rfl

@[simp, grind =]
theorem cePostProcessedSignal_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ) (n : Fin net.numPairs) :
    cePostProcessedSignal net x₀ y₀ q vCE s noise n =
      inner ℂ (vCE n) (userChannelVec net x₀ y₀ n 1) *
        ((∑ m : Fin net.numPairs, inner ℂ (userChannelVec net x₀ y₀ n 1) (q m) * s m) +
          noise n) :=
  rfl

/-- Under joint zero-forcing precoding canceling inter-pair interference at the CE users
($\langle \mathbf{h}_{m,2}, \mathbf{q}_k \rangle = 0$ for all $m \neq k$), all inter-pair
interference terms $m \neq n$ vanish in CE user $n$'s post-processed signal. -/
theorem cePostProcessedSignal_eq_of_jointZf (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (s noise : Fin net.numPairs → ℂ)
    (hjoint : ∀ m k : Fin net.numPairs, m ≠ k →
      inner ℂ (userChannelVec net x₀ y₀ m 1) (q k) = 0)
    (n : Fin net.numPairs) :
    cePostProcessedSignal net x₀ y₀ q vCE s noise n =
      inner ℂ (vCE n) (userChannelVec net x₀ y₀ n 1) *
        (inner ℂ (userChannelVec net x₀ y₀ n 1) (q n) * s n + noise n) := by
  rw [cePostProcessedSignal_apply]
  congr 2
  refine Finset.sum_eq_single n (fun m _ hmn ↦ ?_) (fun hn ↦ absurd (Finset.mem_univ n) hn)
  rw [hjoint n m hmn.symm, zero_mul]

private lemma exists_unit_orthogonal_of_fin_lt {M N : ℕ} (hNM : N ≤ M)
    (v : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    ∃ u : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 ∧ ∀ m : Fin N, m ≠ n → inner ℂ (v m) u = 0 := by
  let S : Finset (EuclideanSpace ℂ (Fin M)) := (Finset.univ.erase n).image v
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
    Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin M)))
  have hcard : S.card ≤ N - 1 := by
    calc S.card ≤ (Finset.univ.erase n).card := Finset.card_image_le
      _ = N - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ n)]
  have hN : 0 < N := Fin.pos n
  have hrank : Module.finrank ℂ K < Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := by
    calc Module.finrank ℂ K ≤ S.card := finrank_span_finset_le_card S
      _ ≤ N - 1 := hcard
      _ < M := by omega
      _ = Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) := (finrank_euclideanSpace_fin (𝕜 := ℂ)).symm
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have horth_pos : 0 < Module.finrank ℂ Kᗮ := by omega
  obtain ⟨w, hwK, hwne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp horth_pos)
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, fun m hmn ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
  · have hmK : v m ∈ K := Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩, rfl⟩))
    rw [inner_smul_right, (Submodule.mem_orthogonal K w).mp hwK (v m) hmK, mul_zero]

/-- Existence of unit-norm zero-forcing precoding vectors $\{\mathbf{q}_n\}_{n=1}^N$ whenever the
number of antennas satisfies $N \le M$. -/
theorem exists_zfPrecoder_of_le (net : NomaNetwork) (x₀ y₀ : ℝ)
    (hNM : net.numPairs ≤ net.numAntennas) (wCC : Fin net.numPairs → ℂ) :
    ∃ q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas),
      (∀ n, ‖q n‖ = 1) ∧ IsZeroForcingPrecoder net x₀ y₀ wCC q := by
  choose q hnorm horth using fun n ↦
    exists_unit_orthogonal_of_fin_lt hNM
      (fun m ↦ wCC m • userChannelVec net x₀ y₀ m 0) n
  exact ⟨q, hnorm, fun m n hmn ↦ horth n m hmn⟩

/-- Existence of unit-norm CE inter-pair null combining vectors $\{\mathbf{v}_{n,2}\}_{n=1}^N$
whenever the number of antennas satisfies $N \le M$. -/
theorem exists_ceCombiner_of_le (net : NomaNetwork) (x₀ y₀ : ℝ)
    (hNM : net.numPairs ≤ net.numAntennas)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    ∃ vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas),
      (∀ n, ‖vCE n‖ = 1) ∧ IsCeInterPairNullCombiner net x₀ y₀ q vCE := by
  choose vCE hnorm horth using fun n ↦
    exists_unit_orthogonal_of_fin_lt hNM
      (fun m ↦ inner ℂ (userChannelVec net x₀ y₀ m 1) (q m) • userChannelVec net x₀ y₀ m 1) n
  exact ⟨vCE, hnorm, fun n m hnm ↦ inner_eq_zero_symm.mp (horth n m hnm.symm)⟩

/-- Joint zero-forcing precoding for both CC and CE users whenever $2N \le M$: there exist
unit-norm precoding vectors $\{\mathbf{q}_n\}_{n=1}^N$ satisfying
$\langle \mathbf{h}_{m,k}, \mathbf{q}_n \rangle = 0$ for all $m \neq n$ and $k \in \{0, 1\}$. -/
theorem exists_jointZfPrecoder_of_le (net : NomaNetwork) (x₀ y₀ : ℝ)
    (hNM : 2 * net.numPairs ≤ net.numAntennas) :
    ∃ q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas),
      (∀ n, ‖q n‖ = 1) ∧
      (∀ m n : Fin net.numPairs, m ≠ n → ∀ k : Fin 2,
        inner ℂ (userChannelVec net x₀ y₀ m k) (q n) = 0) := by
  have hlt : ∀ n : Fin net.numPairs,
      ∃ u : EuclideanSpace ℂ (Fin net.numAntennas),
        ‖u‖ = 1 ∧ ∀ m : Fin net.numPairs, m ≠ n → ∀ k : Fin 2,
          inner ℂ (userChannelVec net x₀ y₀ m k) u = 0 := by
    intro n
    let idxSet : Finset (Fin net.numPairs × Fin 2) :=
      (Finset.univ.erase n) ×ˢ (Finset.univ : Finset (Fin 2))
    let S : Finset (EuclideanSpace ℂ (Fin net.numAntennas)) :=
      idxSet.image fun p ↦ userChannelVec net x₀ y₀ p.1 p.2
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin net.numAntennas)) :=
      Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin net.numAntennas)))
    have hcard : S.card ≤ 2 * (net.numPairs - 1) := by
      calc S.card ≤ idxSet.card := Finset.card_image_le
        _ = (Finset.univ.erase n).card * (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_product _ _
        _ = (net.numPairs - 1) * 2 := by simp [Finset.card_erase_of_mem (Finset.mem_univ n)]
        _ = 2 * (net.numPairs - 1) := Nat.mul_comm _ _
    have hN1 : 1 ≤ net.numPairs := net.numPairs_pos
    have hM0 : 0 < net.numAntennas := net.numAntennas_pos
    have hrank : Module.finrank ℂ K <
        Module.finrank ℂ (EuclideanSpace ℂ (Fin net.numAntennas)) := by
      calc Module.finrank ℂ K ≤ S.card := finrank_span_finset_le_card S
        _ ≤ 2 * (net.numPairs - 1) := hcard
        _ < 2 * net.numPairs := by omega
        _ ≤ net.numAntennas := hNM
        _ = Module.finrank ℂ (EuclideanSpace ℂ (Fin net.numAntennas)) :=
            (finrank_euclideanSpace_fin (𝕜 := ℂ)).symm
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have horth_pos : 0 < Module.finrank ℂ Kᗮ := by omega
    obtain ⟨w, hwK, hwne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp horth_pos)
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, fun m hmn k ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwne)]
    · have hmK : userChannelVec net x₀ y₀ m k ∈ K := Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(m, k), Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩, Finset.mem_univ k⟩, rfl⟩))
      rw [inner_smul_right, (Submodule.mem_orthogonal K w).mp hwK _ hmK, mul_zero]
  choose q hnorm horth using hlt
  exact ⟨q, hnorm, fun m n hmn k ↦ horth n m hmn k⟩

end PrecodingAndCombining

section EnergyAndPairing

/-- At zero flight speed $V = 0$, the rotary-wing UAV propulsion power reduces to the hovering
power $P_{\mathrm{prop}}(0) = P_0 + P_i$. -/
theorem propulsionPower_zero (rw : RotaryWingRotor) :
    propulsionPower rw 0 = rw.p0 + rw.pi := by
  rw [propulsionPower_apply]
  norm_num

/-- Strict positivity $0 < E_{\mathrm{sum}}$ of total system energy consumption whenever
$0 \le \tau < T$ (in fact for any $\tau \ge 0$ with $T - \tau > 0$). -/
theorem totalEnergy_pos (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) :
    0 < totalEnergy net x₀ y₀ τ wPU := by
  rw [totalEnergy_apply, uavHoverPower_apply, propulsionPower_zero, wptHarvestedPower_apply]
  have hT : 0 < net.cycleTime := net.cycleTime_pos
  have hTτ : 0 < net.cycleTime - τ := sub_pos.mpr hτT
  have hM : (0 : ℝ) < net.numAntennas := Nat.cast_pos.mpr net.numAntennas_pos
  have hN : (0 : ℝ) < net.numPairs := Nat.cast_pos.mpr net.numPairs_pos
  have hpa : 0 < net.rfChainPower := net.rfChainPower_pos
  have hpu : 0 < net.userCircuitPower := net.userCircuitPower_pos
  have hb : 0 < net.beaconPower := net.beaconPower_pos
  have hxi : 0 < net.harvestEff := net.harvestEff_pos
  have hp0 : 0 < net.rotaryWing.p0 := net.rotaryWing.p0_pos
  have hpi : 0 < net.rotaryWing.pi := net.rotaryWing.pi_pos
  have h1 : 0 ≤ (net.numAntennas : ℝ) * net.rfChainPower * τ := by positivity
  have h2 : 0 < (τ * ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
      EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 *
      net.beaconPower * net.harvestEff / (net.cycleTime - τ) +
      (net.numAntennas : ℝ) * net.rfChainPower + (net.rotaryWing.p0 + net.rotaryWing.pi)) *
      net.cycleTime := by positivity
  have h3 : 0 < 2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime := by positivity
  linarith

/-- Two-user radial distance ordering and strict path-loss advantage (Fig. 2 `Fige.eps` and
Section II-A): when $2N$ ground users lie at arbitrary 2D horizontal coordinates
$(x_{n,k}, y_{n,k}, 0)$ on the ground plane with $x_{n,k}^2 + y_{n,k}^2 = r_j^2$ at strictly
increasing radii $0 \le r_0 < \dots < r_{2N-1}$ and the UAV hovers above the origin at
$(0, 0, h)$, every CC user $n$ is strictly closer to the UAV and has strictly larger path loss
$\beta_{n,2} < \beta_{n,1}$ than its paired CE user. -/
theorem userPairing_order_and_pathLoss (net : NomaNetwork)
    (r : Fin (2 * net.numPairs) → ℝ) (hr_nonneg : ∀ i, 0 ≤ r i) (hr_mono : StrictMono r)
    (hz : ∀ (n : Fin net.numPairs) (k : Fin 2), net.userPos n k 2 = 0)
    (husers : ∀ (n : Fin net.numPairs) (k : Fin 2),
      net.userPos n k 0 ^ 2 + net.userPos n k 1 ^ 2 =
        (if k = 0 then r ⟨n.1, by omega⟩ else r ⟨net.numPairs + n.1, by omega⟩) ^ 2) :
    (∀ n : Fin net.numPairs, distUser net 0 0 n 0 < distUser net 0 0 n 1) ∧
      StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 0) ∧
      StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 1) ∧
      (∀ n : Fin net.numPairs, pathLossUser net 0 0 n 1 < pathLossUser net 0 0 n 0) := by
  have hdist_sq : ∀ (n : Fin net.numPairs) (k : Fin 2),
      distUser net 0 0 n k ^ 2 =
        (if k = 0 then r ⟨n.1, by omega⟩ else r ⟨net.numPairs + n.1, by omega⟩) ^ 2 +
          net.altitude ^ 2 := by
    intro n k
    rw [distUser_sq_eq, hz n k]
    simp only [zero_sub, neg_sq, sub_zero]
    rw [husers n k]
  have hdist_pos : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 < distUser net 0 0 n k := by
    intro n k
    refine distUser_pos net 0 0 n k ?_
    rw [hz n k]
    exact net.altitude_pos
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlt_cc_ce : ∀ n : Fin net.numPairs, distUser net 0 0 n 0 < distUser net 0 0 n 1 := by
    intro n
    have hr1 : r ⟨n.1, by omega⟩ < r ⟨net.numPairs + n.1, by omega⟩ :=
      hr_mono (Fin.mk_lt_mk.mpr (by omega))
    have hr1_nonneg : 0 ≤ r ⟨n.1, by omega⟩ := hr_nonneg _
    have hsq : distUser net 0 0 n 0 ^ 2 < distUser net 0 0 n 1 ^ 2 := by
      rw [hdist_sq n 0, hdist_sq n 1]
      simp only [↓reduceIte, h10]
      nlinarith
    nlinarith [hdist_pos n 0, hdist_pos n 1]
  have hmono_cc : StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 0) := by
    intro n m hnm
    have hr1 : r ⟨n.1, by omega⟩ < r ⟨m.1, by omega⟩ := hr_mono (Fin.mk_lt_mk.mpr hnm)
    have hsq : distUser net 0 0 n 0 ^ 2 < distUser net 0 0 m 0 ^ 2 := by
      rw [hdist_sq n 0, hdist_sq m 0]
      simp only [↓reduceIte]
      nlinarith [hr_nonneg ⟨n.1, by omega⟩]
    nlinarith [hdist_pos n 0, hdist_pos m 0]
  have hmono_ce : StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 1) := by
    intro n m hnm
    have hr1 : r ⟨net.numPairs + n.1, by omega⟩ < r ⟨net.numPairs + m.1, by omega⟩ :=
      hr_mono (Fin.mk_lt_mk.mpr (by omega))
    have hsq : distUser net 0 0 n 1 ^ 2 < distUser net 0 0 m 1 ^ 2 := by
      rw [hdist_sq n 1, hdist_sq m 1]
      simp only [h10, ↓reduceIte]
      nlinarith [hr_nonneg ⟨net.numPairs + n.1, by omega⟩]
    nlinarith [hdist_pos n 1, hdist_pos m 1]
  refine ⟨hlt_cc_ce, hmono_cc, hmono_ce, fun n ↦ ?_⟩
  rw [pathLossUser_apply, pathLossUser_apply]
  refine mul_lt_mul_of_pos_left ?_ net.refPathLoss_pos
  exact Real.rpow_lt_rpow_of_neg (hdist_pos n 0) (hlt_cc_ce n) (neg_neg_of_pos net.pathLossExp_pos)

/-- Reverse-paired (closest-CC with farthest-CE) radial distance ordering and strict path-loss
advantage (`ll. 248–251`): when $2N$ ground users lie at arbitrary 2D horizontal coordinates
$(x_{n,k}, y_{n,k}, 0)$ on the ground plane with $x_{n,k}^2 + y_{n,k}^2 = r_j^2$ at strictly
increasing radii $0 \le r_0 < \dots < r_{2N-1}$ and the $n$-th closest CC user is paired with
the $n$-th farthest CE user ($r_{2N - 1 - n}$), every CC user is strictly closer to $(0, 0, h)$
and has strictly larger path loss $\beta_{n,2} < \beta_{n,1}$ than its paired CE user, with CC
distances strictly increasing and CE distances strictly decreasing in pair index $n$. -/
theorem userPairing_antitone_order_and_pathLoss (net : NomaNetwork)
    (r : Fin (2 * net.numPairs) → ℝ) (hr_nonneg : ∀ i, 0 ≤ r i) (hr_mono : StrictMono r)
    (hz : ∀ (n : Fin net.numPairs) (k : Fin 2), net.userPos n k 2 = 0)
    (husers : ∀ (n : Fin net.numPairs) (k : Fin 2),
      net.userPos n k 0 ^ 2 + net.userPos n k 1 ^ 2 =
        (if k = 0 then r ⟨n.1, by omega⟩ else r ⟨2 * net.numPairs - 1 - n.1, by omega⟩) ^ 2) :
    (∀ n : Fin net.numPairs, distUser net 0 0 n 0 < distUser net 0 0 n 1) ∧
      StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 0) ∧
      StrictAnti (fun n : Fin net.numPairs ↦ distUser net 0 0 n 1) ∧
      (∀ n : Fin net.numPairs, pathLossUser net 0 0 n 1 < pathLossUser net 0 0 n 0) := by
  have hdist_sq : ∀ (n : Fin net.numPairs) (k : Fin 2),
      distUser net 0 0 n k ^ 2 =
        (if k = 0 then r ⟨n.1, by omega⟩ else r ⟨2 * net.numPairs - 1 - n.1, by omega⟩) ^ 2 +
          net.altitude ^ 2 := by
    intro n k
    rw [distUser_sq_eq, hz n k]
    simp only [zero_sub, neg_sq, sub_zero]
    rw [husers n k]
  have hdist_pos : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 < distUser net 0 0 n k := by
    intro n k
    refine distUser_pos net 0 0 n k ?_
    rw [hz n k]
    exact net.altitude_pos
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlt_cc_ce : ∀ n : Fin net.numPairs, distUser net 0 0 n 0 < distUser net 0 0 n 1 := by
    intro n
    have hr1 : r ⟨n.1, by omega⟩ < r ⟨2 * net.numPairs - 1 - n.1, by omega⟩ :=
      hr_mono (Fin.mk_lt_mk.mpr (by omega))
    have hr1_nonneg : 0 ≤ r ⟨n.1, by omega⟩ := hr_nonneg _
    have hsq : distUser net 0 0 n 0 ^ 2 < distUser net 0 0 n 1 ^ 2 := by
      rw [hdist_sq n 0, hdist_sq n 1]
      simp only [↓reduceIte, h10]
      nlinarith
    nlinarith [hdist_pos n 0, hdist_pos n 1]
  have hmono_cc : StrictMono (fun n : Fin net.numPairs ↦ distUser net 0 0 n 0) := by
    intro n m hnm
    have hr1 : r ⟨n.1, by omega⟩ < r ⟨m.1, by omega⟩ := hr_mono (Fin.mk_lt_mk.mpr hnm)
    have hsq : distUser net 0 0 n 0 ^ 2 < distUser net 0 0 m 0 ^ 2 := by
      rw [hdist_sq n 0, hdist_sq m 0]
      simp only [↓reduceIte]
      nlinarith [hr_nonneg ⟨n.1, by omega⟩]
    nlinarith [hdist_pos n 0, hdist_pos m 0]
  have hanti_ce : StrictAnti (fun n : Fin net.numPairs ↦ distUser net 0 0 n 1) := by
    intro n m hnm
    have hr1 : r ⟨2 * net.numPairs - 1 - m.1, by omega⟩ <
        r ⟨2 * net.numPairs - 1 - n.1, by omega⟩ :=
      hr_mono (Fin.mk_lt_mk.mpr (by omega))
    have hsq : distUser net 0 0 m 1 ^ 2 < distUser net 0 0 n 1 ^ 2 := by
      rw [hdist_sq m 1, hdist_sq n 1]
      simp only [h10, ↓reduceIte]
      nlinarith [hr_nonneg ⟨2 * net.numPairs - 1 - m.1, by omega⟩]
    nlinarith [hdist_pos m 1, hdist_pos n 1]
  refine ⟨hlt_cc_ce, hmono_cc, hanti_ce, fun n ↦ ?_⟩
  rw [pathLossUser_apply, pathLossUser_apply]
  refine mul_lt_mul_of_pos_left ?_ net.refPathLoss_pos
  exact Real.rpow_lt_rpow_of_neg (hdist_pos n 0) (hlt_cc_ce n) (neg_neg_of_pos net.pathLossExp_pos)

end EnergyAndPairing

section ProblemP1

/-- Feasibility predicate for the joint WPT time, power allocation, beamforming, and UAV
placement optimization problem $\mathbf{P1}$ (`equP1`, constraints `C1`–`C8`). -/
def IsFeasibleP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧
    (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
    (0 ≤ τ ∧ τ < net.cycleTime) ∧
    (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
    (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
    (net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧
    (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax) ∧
    (∀ n k, 0 ≤ α n k) ∧
    (∀ n, α n 0 + α n 1 = 1) ∧
    (∀ n, α n 0 ≤ α n 1) ∧
    (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsFeasibleP1`. -/
theorem isFeasibleP1_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsFeasibleP1 net x₀ y₀ τ wPU q p α =
      ((∀ n, 0 ≤ p n) ∧
        (∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net x₀ y₀ τ wPU) ∧
        (0 ≤ τ ∧ τ < net.cycleTime) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (net.xMin ≤ x₀ ∧ x₀ ≤ net.xMax) ∧
        (net.yMin ≤ y₀ ∧ y₀ ≤ net.yMax) ∧
        (∀ n k, 0 ≤ α n k) ∧
        (∀ n, α n 0 + α n 1 = 1) ∧
        (∀ n, α n 0 ≤ α n 1) ∧
        (∑ n : Fin net.numPairs, p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower)) :=
  rfl

/-- Global optimality predicate for problem $\mathbf{P1}$ (`equP1`) at fixed energy and downlink
beamforming vectors $(\mathbf{w}_{PU}, \mathbf{q})$. -/
def IsOptimalP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : Prop :=
  IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
    ∀ x₀' y₀' τ' p' α',
      IsFeasibleP1 net x₀' y₀' τ' wPU q p' α' →
        energyEfficiency net x₀' y₀' τ' wPU q p' α' ≤
          energyEfficiency net x₀ y₀ τ wPU q p α

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalP1`. -/
theorem isOptimalP1_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsOptimalP1 net x₀ y₀ τ wPU q p α =
      (IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
        ∀ x₀' y₀' τ' p' α',
          IsFeasibleP1 net x₀' y₀' τ' wPU q p' α' →
            energyEfficiency net x₀' y₀' τ' wPU q p' α' ≤
              energyEfficiency net x₀ y₀ τ wPU q p α) :=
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

private lemma tableNomaNetwork_feasibleP1_unitNorm :
    ∃ (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (p : Fin tableNomaNetwork.numPairs → ℝ)
      (α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 tableNomaNetwork x₀ y₀ τ wPU q p α ∧
        ‖wPU‖ = 1 ∧ (∀ n, ‖q n‖ = 1) ∧
        0 < energyEfficiency tableNomaNetwork x₀ y₀ τ wPU q p α := by
  let wPU := ulaSteeringVec tableNomaNetwork.numAntennas tableNomaNetwork.antennaSpacing
    tableNomaNetwork.wavelength (aodPB tableNomaNetwork 0 0)
  let i0 : Fin tableNomaNetwork.numAntennas := ⟨0, tableNomaNetwork.numAntennas_pos⟩
  let e0 : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) :=
    WithLp.toLp 2 fun m : Fin tableNomaNetwork.numAntennas ↦ if m = i0 then (1 : ℂ) else 0
  let q : Fin tableNomaNetwork.numPairs →
      EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas) := fun _ ↦ e0
  let p : Fin tableNomaNetwork.numPairs → ℝ := fun _ ↦ 5
  let α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ :=
    fun _ k ↦ if k = 0 then 1 / 2 else 1 / 2
  refine ⟨0, 0, 1 / 2, wPU, q, p, α, ?_⟩
  have hwPU_norm : ‖wPU‖ = 1 :=
    norm_ulaSteeringVec tableNomaNetwork.numAntennas_pos tableNomaNetwork.antennaSpacing
      tableNomaNetwork.wavelength (aodPB tableNomaNetwork 0 0)
  have he0_norm_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin tableNomaNetwork.numAntennas, ‖e0 i‖ ^ 2) = ‖e0 i0‖ ^ 2 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
      simp [e0, hm]
    rw [hsum]
    simp [e0]
  have hq_norm : ∀ n, ‖q n‖ = 1 := fun _ ↦
    (sq_eq_sq₀ (norm_nonneg e0) zero_le_one).mp (by simpa only [one_pow] using he0_norm_sq)
  have hdistPB_le : distPB tableNomaNetwork 0 0 ≤ 64 := by
    have hsq : distPB tableNomaNetwork 0 0 ^ 2 = 4000 := by
      rw [distPB_sq_eq]
      simp
      norm_num
    nlinarith [distPB_pos tableNomaNetwork 0 0]
  have hplPB_ge : (1 : ℝ) / 80 ≤ pathLossPB tableNomaNetwork 0 0 := by
    rw [pathLossPB_apply]
    have hpow : (64 : ℝ) ^ (-(21 / 20 : ℝ)) ≤
        distPB tableNomaNetwork 0 0 ^ (-(21 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (distPB_pos tableNomaNetwork 0 0) hdistPB_le (by norm_num)
    have h64 : (1 : ℝ) / 128 ≤ (64 : ℝ) ^ (-(21 / 20 : ℝ)) := by
      have h64_2 : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [h64_2, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      have hexp : (2 : ℝ) ^ (-(7 : ℝ)) ≤ 2 ^ ((6 : ℕ) * (-(21 / 20 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have hm7 : (2 : ℝ) ^ (-(7 : ℝ)) = 1 / 128 := by norm_num
      linarith
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp_eq : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp_eq]
    nlinarith
  have hPT_ge : (100 : ℝ) ≤ wptHarvestedPower tableNomaNetwork 0 0 (1 / 2) wPU := by
    rw [wptHarvestedPower_eq_of_steering]
    have hM : (tableNomaNetwork.numAntennas : ℝ) = 16 := by
      rw [tableNomaNetwork_numAntennas]
      norm_num
    have hT : tableNomaNetwork.cycleTime = 1 := rfl
    have hP : tableNomaNetwork.beaconPower = 40 := rfl
    have hxi : tableNomaNetwork.harvestEff = 4 / 5 := rfl
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hM, hT, hP, hxi, hsub]
    have hterm : (1 : ℝ) / 2 * 16 ^ 2 * pathLossPB tableNomaNetwork 0 0 * 40 * (4 / 5) =
        4096 * pathLossPB tableNomaNetwork 0 0 := by ring
    rw [hterm]
    linarith
  have hdistUser_sq_le : ∀ n k, distUser tableNomaNetwork 0 0 n k ^ 2 ≤ 2250 := by
    intro n k
    have hn : (n : ℕ) ≤ 9 := Nat.lt_succ_iff.mp n.isLt
    have hn' : ((n : ℕ) : ℝ) ≤ 9 := Nat.cast_le.mpr hn
    have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg n
    rw [distUser_sq_eq]
    fin_cases k <;> simp <;> nlinarith
  have hdistUser_pos : ∀ n k, 0 < distUser tableNomaNetwork 0 0 n k := by
    intro n k
    refine distUser_pos tableNomaNetwork 0 0 n k ?_
    fin_cases k <;> simp
  have hplUser_ge : ∀ n k, (9 : ℝ) / 290 ≤ pathLossUser tableNomaNetwork 0 0 n k := by
    intro n k
    rw [pathLossUser_apply]
    have hd_pos : 0 < distUser tableNomaNetwork 0 0 n k := hdistUser_pos n k
    have hsq_pos : 0 < distUser tableNomaNetwork 0 0 n k ^ 2 := sq_pos_of_pos hd_pos
    have hrpow_sq : distUser tableNomaNetwork 0 0 n k ^ (-(21 / 20 : ℝ)) =
        (distUser tableNomaNetwork 0 0 n k ^ 2) ^ (-(21 / 40 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      norm_num
    have hpow : (2250 : ℝ) ^ (-(21 / 40 : ℝ)) ≤
        (distUser tableNomaNetwork 0 0 n k ^ 2) ^ (-(21 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hsq_pos (hdistUser_sq_le n k) (by norm_num)
    have h2250 : (1 : ℝ) / 58 ≤ (2250 : ℝ) ^ (-(21 / 40 : ℝ)) := by
      have h_pow : ((2250 : ℝ) ^ (21 / 40 : ℝ)) ^ (40 : ℕ) ≤ (58 : ℝ) ^ (40 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos_rpow : (2250 : ℝ) ^ (21 / 40 : ℝ) ≤ 58 :=
        le_of_pow_le_pow_left₀ (by decide) (by norm_num) h_pow
      rw [one_div, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) hpos_rpow
    have href : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
    have hexp_eq : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
    rw [href, hexp_eq, hrpow_sq]
    nlinarith
  have hinner_eq : ∀ n k,
      ‖inner ℂ (userChannelVec tableNomaNetwork 0 0 n k) (q n)‖ ^ 2 =
        pathLossUser tableNomaNetwork 0 0 n k := by
    intro n k
    have hinner : inner ℂ (userChannelVec tableNomaNetwork 0 0 n k) (q n) =
        star (userChannelVec tableNomaNetwork 0 0 n k i0) := by
      rw [PiLp.inner_apply]
      have hsum : (∑ m : Fin tableNomaNetwork.numAntennas,
          inner ℂ (userChannelVec tableNomaNetwork 0 0 n k m) (q n m)) =
          inner ℂ (userChannelVec tableNomaNetwork 0 0 n k i0) (q n i0) := by
        refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_)
          (fun h0 ↦ absurd (Finset.mem_univ i0) h0)
        simp [q, e0, hm]
      rw [hsum]
      simp [q, e0]
    let Mval : ℝ := (tableNomaNetwork.numAntennas : ℝ)
    let pl : ℝ := pathLossUser tableNomaNetwork 0 0 n k
    let ang : ℝ := 2 * Real.pi * ((i0 : ℕ) : ℝ) * tableNomaNetwork.antennaSpacing /
      tableNomaNetwork.wavelength * Real.cos (aodUser tableNomaNetwork 0 0 n k)
    have hMpos : 0 < Mval := Nat.cast_pos.mpr tableNomaNetwork.numAntennas_pos
    have hplpos : 0 < pl := pathLossUser_pos tableNomaNetwork 0 0 n k (hdistUser_pos n k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hentry : ‖userChannelVec tableNomaNetwork 0 0 n k i0‖ =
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
  have hcc_snr : ∀ n, (9 : ℝ) / 116 ≤ ccSnr tableNomaNetwork 0 0 q p α n := by
    intro n
    rw [ccSnr_apply, hinner_eq n 0]
    have ha0 : α n 0 = 1 / 2 := rfl
    have hp0 : p n = 5 := rfl
    rw [ha0, hp0]
    linarith [hplUser_ge n 0]
  have hce_sinr : ∀ n, (9 : ℝ) / 125 ≤ ceSinr tableNomaNetwork 0 0 q p α n := by
    intro n
    rw [ceSinr_apply, hinner_eq n 1]
    have ha0 : α n 0 = 1 / 2 := rfl
    have ha1 : α n 1 = 1 / 2 := rfl
    have hp0 : p n = 5 := rfl
    rw [ha0, ha1, hp0]
    set G := pathLossUser tableNomaNetwork 0 0 n 1
    have hG : (9 : ℝ) / 290 ≤ G := hplUser_ge n 1
    have hden : 0 < 1 + (1 / 2 : ℝ) * 5 * G := by positivity
    rw [le_div_iff₀ hden]
    linarith
  have hp_nonneg : ∀ n, 0 ≤ p n := fun _ ↦ by norm_num
  have hsum_p : ∑ n : Fin tableNomaNetwork.numPairs, p n ≤
      wptHarvestedPower tableNomaNetwork 0 0 (1 / 2) wPU := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : (tableNomaNetwork.numPairs : ℝ) = 10 := by rw [tableNomaNetwork_numPairs]; norm_num
    rw [hN]
    linarith
  have htau : 0 ≤ (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < tableNomaNetwork.cycleTime :=
    ⟨by norm_num, by simp; norm_num⟩
  have hrate_cc : ∀ n, tableNomaNetwork.minRate ≤
      userRate tableNomaNetwork.bandwidth (ccSnr tableNomaNetwork 0 0 q p α n) := by
    intro n
    rw [userRate_apply]
    have hB : tableNomaNetwork.bandwidth = 1 := rfl
    have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
    rw [hB, hmin, one_mul]
    exact logb_two_ge_tenth_of_ge (le_trans (by norm_num) (hcc_snr n))
  have hrate_ce : ∀ n, tableNomaNetwork.minRate ≤
      userRate tableNomaNetwork.bandwidth (ceSinr tableNomaNetwork 0 0 q p α n) := by
    intro n
    rw [userRate_apply]
    have hB : tableNomaNetwork.bandwidth = 1 := rfl
    have hmin : tableNomaNetwork.minRate = 1 / 10 := rfl
    rw [hB, hmin, one_mul]
    exact logb_two_ge_tenth_of_ge (le_trans (by norm_num) (hce_sinr n))
  have hx_box : tableNomaNetwork.xMin ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ tableNomaNetwork.xMax := by simp
  have hy_box : tableNomaNetwork.yMin ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ tableNomaNetwork.yMax := by simp
  have hα_nonneg : ∀ n (k : Fin 2), 0 ≤ α n k := by
    intro _ k
    fin_cases k <;> simp [α]
  have hα_sum : ∀ n, α n 0 + α n 1 = 1 := fun _ ↦ by
    change (1 : ℝ) / 2 + 1 / 2 = 1
    norm_num
  have hα_le : ∀ n, α n 0 ≤ α n 1 := fun _ ↦ by
    change (1 : ℝ) / 2 ≤ 1 / 2
    norm_num
  have hpac : ∑ n : Fin tableNomaNetwork.numPairs, p n * ‖q n‖ ^ 2 ≤
      tableNomaNetwork.perAntennaMaxPower := by
    simp_rw [hq_norm, one_pow, mul_one, p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN : (tableNomaNetwork.numPairs : ℝ) = 10 := by rw [tableNomaNetwork_numPairs]; norm_num
    have hP : tableNomaNetwork.perAntennaMaxPower = 50 := rfl
    rw [hN, hP]
    norm_num
  have hfeas : IsFeasibleP1 tableNomaNetwork 0 0 (1 / 2) wPU q p α :=
    ⟨hp_nonneg, hsum_p, htau, hrate_cc, hrate_ce, hx_box, hy_box,
      hα_nonneg, hα_sum, hα_le, hpac⟩
  refine ⟨hfeas, hwPU_norm, hq_norm, ?_⟩
  rw [energyEfficiency_apply]
  refine div_pos ?_ (totalEnergy_pos tableNomaNetwork 0 0 (1 / 2) wPU
    (by norm_num) (by simp; norm_num))
  rw [sumThroughput_apply]
  refine mul_pos (by simp; norm_num) ?_
  refine Finset.sum_pos (fun n _ ↦ ?_) ⟨⟨0, tableNomaNetwork.numPairs_pos⟩, Finset.mem_univ _⟩
  have hr1 : (1 : ℝ) / 10 ≤ userRate tableNomaNetwork.bandwidth
      (ccSnr tableNomaNetwork 0 0 q p α n) := by
    rw [userRate_apply]
    have hB : tableNomaNetwork.bandwidth = 1 := rfl
    rw [hB, one_mul]
    exact logb_two_ge_tenth_of_ge (le_trans (by norm_num) (hcc_snr n))
  have hr2 : (1 : ℝ) / 10 ≤ userRate tableNomaNetwork.bandwidth
      (ceSinr tableNomaNetwork 0 0 q p α n) := by
    rw [userRate_apply]
    have hB : tableNomaNetwork.bandwidth = 1 := rfl
    rw [hB, one_mul]
    exact logb_two_ge_tenth_of_ge (le_trans (by norm_num) (hce_sinr n))
  linarith

/-- Non-degenerate intended-domain feasibility witness: the concrete 10-pair, 16-antenna UAV NOMA
network `tableNomaNetwork` admits an explicit feasible allocation `(x₀, y₀, τ, wPU, q, p, α)`
for problem $\mathbf{P1}$ (`IsFeasibleP1`) with strictly positive energy efficiency. -/
theorem exists_feasibleP1_tableNomaNetwork :
    ∃ (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (p : Fin tableNomaNetwork.numPairs → ℝ)
      (α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 tableNomaNetwork x₀ y₀ τ wPU q p α ∧
        0 < energyEfficiency tableNomaNetwork x₀ y₀ τ wPU q p α := by
  obtain ⟨x₀, y₀, τ, wPU, q, p, α, hfeas, _, _, hee⟩ := tableNomaNetwork_feasibleP1_unitNorm
  exact ⟨x₀, y₀, τ, wPU, q, p, α, hfeas, hee⟩

/-- Non-degenerate intended-domain feasibility witness with explicit unit-norm beamforming
certificates: `tableNomaNetwork` admits an explicit $\mathbf{P1}$-feasible allocation
`(x₀, y₀, τ, wPU, q, p, α)` satisfying $\|\mathbf{w}_{PU}\|_2 = 1$, $\|\mathbf{q}_n\|_2 = 1$
for all $n$, and strictly positive energy efficiency. -/
theorem exists_feasibleP1_unitNorm_tableNomaNetwork :
    ∃ (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (p : Fin tableNomaNetwork.numPairs → ℝ)
      (α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 tableNomaNetwork x₀ y₀ τ wPU q p α ∧
        ‖wPU‖ = 1 ∧ (∀ n, ‖q n‖ = 1) ∧
        0 < energyEfficiency tableNomaNetwork x₀ y₀ τ wPU q p α :=
  tableNomaNetwork_feasibleP1_unitNorm

private lemma sum_fin_two_eq {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : k = 2)
    (f : Fin k → M) :
    ∑ i : Fin k, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hk
  exact Fin.sum_univ_two f

/-- **Erratum Counterexample for Eqs. (10)–(12)**: on a concrete $\mathbf{P1}$-feasible 2-pair,
2-antenna network with unit-norm precoders $\mathbf{q}$ and unit-norm CE combiners
$\mathbf{v}_{n,2}$ satisfying Eq. (12) (`IsCeInterPairNullCombiner`) and nonzero desired scalar
weight $w_{0,2}^H = \langle \mathbf{v}_{0,2}, \mathbf{h}_{0,2} \rangle \neq 0$, user $0$'s
post-processed signal (`cePostProcessedSignal`, Eq. (11)) remains nonzero even when $s_0 = 0$ and
$o_0 = 0$, because scalar $w_{0,2}^H$ multiplies $\mathbf{h}_{0,2}^H \mathbf{q}_1 s_1$ and cannot
apply $\mathbf{v}_{0,2}^H$ to $\mathbf{h}_{1,2}$. -/
theorem exists_ceCombiner_interference_nonzero :
    ∃ (net : NomaNetwork) (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
      (s noise : Fin net.numPairs → ℂ) (n : Fin net.numPairs),
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
      (∀ m, ‖q m‖ = 1) ∧
      (∀ m, ‖vCE m‖ = 1) ∧
      IsCeInterPairNullCombiner net x₀ y₀ q vCE ∧
      inner ℂ (vCE n) (userChannelVec net x₀ y₀ n 1) ≠ 0 ∧
      s n = 0 ∧ noise n = 0 ∧
      cePostProcessedSignal net x₀ y₀ q vCE s noise n ≠ 0 := by
  let net : NomaNetwork :=
    { numPairs := 2
      numAntennas := 2
      radius := 5
      altitude := 3
      beaconX := 6
      beaconY := 0
      userPos := fun n _ ↦
        if n.1 = 0 then WithLp.toLp 2 ![0, 0, 0] else WithLp.toLp 2 ![4, 0, 0]
      cycleTime := 1
      bandwidth := 1
      refPathLoss := 25
      pathLossExp := 2
      wavelength := 8
      antennaSpacing := 5
      beaconPower := 5
      harvestEff := 1
      rfChainPower := 1
      userCircuitPower := 1
      rotaryWing := tableRotaryWing
      minRate := 1 / 10
      perAntennaMaxPower := 4
      xMin := -5
      xMax := 5
      yMin := -5
      yMax := 5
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
      yBounds_lt := by norm_num }
  let wPU := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net 0 0)
  let e0 : EuclideanSpace ℂ (Fin net.numAntennas) := WithLp.toLp 2 ![(1 : ℂ), 0]
  let q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) := fun _ ↦ e0
  let invRt2 : ℝ := 1 / Real.sqrt 2
  let v0 : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 ![(invRt2 : ℂ), (invRt2 : ℂ)]
  let v1 : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 ![(invRt2 : ℂ), -(invRt2 : ℂ)]
  let vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) :=
    fun n ↦ if n.1 = 0 then v0 else v1
  let p : Fin net.numPairs → ℝ := fun _ ↦ 1
  let α : Fin net.numPairs → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let s : Fin net.numPairs → ℂ := fun m ↦ if m.1 = 0 then 0 else 1
  let noise : Fin net.numPairs → ℂ := fun _ ↦ 0
  let n0 : Fin net.numPairs := ⟨0, by decide⟩
  let n1 : Fin net.numPairs := ⟨1, by decide⟩
  have hM : (net.numAntennas : ℝ) = 2 := by norm_num [net]
  have hN : (net.numPairs : ℝ) = 2 := by norm_num [net]
  have hd0_sq : ∀ k : Fin 2, distUser net 0 0 n0 k ^ 2 = 9 := by
    intro k; rw [distUser_sq_eq]; simp [net, n0]; norm_num
  have hd1_sq : ∀ k : Fin 2, distUser net 0 0 n1 k ^ 2 = 25 := by
    intro k; rw [distUser_sq_eq]; simp [net, n1]; norm_num
  have hd_pos : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 < distUser net 0 0 n k := by
    intro n k
    refine distUser_pos net 0 0 n k ?_
    fin_cases n <;> simp [net]
  have hd0_eq : ∀ k : Fin 2, distUser net 0 0 n0 k = 3 := fun k ↦ by
    nlinarith [hd0_sq k, hd_pos n0 k]
  have hd1_eq : ∀ k : Fin 2, distUser net 0 0 n1 k = 5 := fun k ↦ by
    nlinarith [hd1_sq k, hd_pos n1 k]
  have hpl0 : ∀ k : Fin 2, pathLossUser net 0 0 n0 k = 25 / 9 := fun k ↦ by
    rw [pathLossUser_apply]
    have href : net.refPathLoss = 25 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, hd0_eq k]
    norm_num
  have hpl1 : ∀ k : Fin 2, pathLossUser net 0 0 n1 k = 1 := fun k ↦ by
    rw [pathLossUser_apply]
    have href : net.refPathLoss = 25 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, hd1_eq k]
    norm_num
  have hcos0 : Real.cos (aodUser net 0 0 n0 1) = 0 := by
    rw [aodUser_apply, hd0_eq 1]
    have halt : net.altitude = 3 := rfl
    rw [halt, div_self (by norm_num), Real.arcsin_one, Real.cos_pi_div_two]
  have hcos1 : Real.cos (aodUser net 0 0 n1 1) = 4 / 5 := by
    rw [aodUser_apply, hd1_eq 1]
    have halt : net.altitude = 3 := rfl
    rw [halt, Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hch0_0 : userChannelVec net 0 0 n0 1 ⟨0, by decide⟩ = (5 / 3 : ℂ) := by
    rw [userChannelVec_apply, ulaSteeringVec_apply, hM, hpl0 1, hcos0]
    have hs : Real.sqrt (2 * (25 / 9)) * (1 / Real.sqrt 2) = 5 / 3 := by
      have h25 : Real.sqrt (2 * (25 / 9)) = Real.sqrt 2 * (5 / 3) := by
        rw [Real.sqrt_mul zero_le_two, show (25 : ℝ) / 9 = (5 / 3) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [h25]
      field_simp
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, ← Complex.ofReal_mul, hs]
    norm_num
  have hch0_1 : userChannelVec net 0 0 n0 1 ⟨1, by decide⟩ = (5 / 3 : ℂ) := by
    rw [userChannelVec_apply, ulaSteeringVec_apply, hM, hpl0 1, hcos0]
    have hs : Real.sqrt (2 * (25 / 9)) * (1 / Real.sqrt 2) = 5 / 3 := by
      have h25 : Real.sqrt (2 * (25 / 9)) = Real.sqrt 2 * (5 / 3) := by
        rw [Real.sqrt_mul zero_le_two, show (25 : ℝ) / 9 = (5 / 3) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [h25]
      field_simp
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, hs]
    norm_num
  have hch1_0 : userChannelVec net 0 0 n1 1 ⟨0, by decide⟩ = (1 : ℂ) := by
    rw [userChannelVec_apply, ulaSteeringVec_apply, hM, hpl1 1]
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hs : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, ← Complex.ofReal_mul, hs, Complex.ofReal_one]
  have hch1_1 : userChannelVec net 0 0 n1 1 ⟨1, by decide⟩ = (-1 : ℂ) := by
    rw [userChannelVec_apply, ulaSteeringVec_apply, hM, hpl1 1, hcos1]
    have hsp : net.antennaSpacing = 5 := rfl
    have hwl : net.wavelength = 8 := rfl
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hs : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
    have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * net.antennaSpacing / net.wavelength * (4 / 5) =
        Real.pi := by
      rw [hsp, hwl]
      norm_num
      ring
    simp only [Nat.cast_one, mul_one] at hang ⊢
    rw [hang, mul_comm Complex.I _, Complex.exp_pi_mul_I]
    simp only [mul_neg, mul_one]
    rw [← Complex.ofReal_mul, hs, Complex.ofReal_one]
  have hinv_sq : invRt2 ^ 2 = 1 / 2 := by
    dsimp [invRt2]
    rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hq_norm : ∀ m, ‖q m‖ = 1 := by
    intro m
    have hsq : ‖q m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin_two_eq rfl]
      simp [q, e0]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hv_norm : ∀ m, ‖vCE m‖ = 1 := by
    intro m
    have hsq : ‖vCE m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin_two_eq rfl]
      fin_cases m
      · simp [vCE, v0, hinv_sq]
        norm_num
      · simp [vCE, v1, hinv_sq]
        norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hnull : IsCeInterPairNullCombiner net 0 0 q vCE := by
    intro a b hab
    rw [inner_smul_right]
    have hinner : inner ℂ (vCE a) (userChannelVec net 0 0 b 1) = 0 := by
      rw [PiLp.inner_apply, sum_fin_two_eq rfl]
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp only [vCE, ↓reduceIte]
        change inner ℂ (v0 ⟨0, by decide⟩) (userChannelVec net 0 0 n1 1 ⟨0, by decide⟩) +
            inner ℂ (v0 ⟨1, by decide⟩) (userChannelVec net 0 0 n1 1 ⟨1, by decide⟩) = 0
        rw [hch1_0, hch1_1]
        simp [v0]
      · simp only [vCE, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        change inner ℂ (v1 ⟨0, by decide⟩) (userChannelVec net 0 0 n0 1 ⟨0, by decide⟩) +
            inner ℂ (v1 ⟨1, by decide⟩) (userChannelVec net 0 0 n0 1 ⟨1, by decide⟩) = 0
        rw [hch0_0, hch0_1]
        simp [v1]
      · exact absurd rfl hab
    rw [hinner, mul_zero]
  have hinv_ne : invRt2 ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hw0_eq : inner ℂ (vCE n0) (userChannelVec net 0 0 n0 1) = ((invRt2 * (10 / 3) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, sum_fin_two_eq rfl]
    simp only [vCE, n0, ↓reduceIte]
    change inner ℂ (v0 ⟨0, by decide⟩) (userChannelVec net 0 0 n0 1 ⟨0, by decide⟩) +
        inner ℂ (v0 ⟨1, by decide⟩) (userChannelVec net 0 0 n0 1 ⟨1, by decide⟩) = _
    rw [hch0_0, hch0_1]
    simp [v0]
    ring
  have hw0_ne : inner ℂ (vCE n0) (userChannelVec net 0 0 n0 1) ≠ 0 := by
    rw [hw0_eq]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hinv_ne (by norm_num))
  have hq01_eq : inner ℂ (userChannelVec net 0 0 n0 1) (q n1) = (5 / 3 : ℂ) := by
    rw [PiLp.inner_apply, sum_fin_two_eq rfl]
    simp only [q]
    rw [hch0_0, hch0_1]
    simp [e0]
    simp only [map_ofNat]
  have hsig_ne : cePostProcessedSignal net 0 0 q vCE s noise n0 ≠ 0 := by
    rw [cePostProcessedSignal_apply, sum_fin_two_eq rfl]
    have hs0 : s n0 = 0 := rfl
    have hs1 : s n1 = 1 := by simp [s, n1]
    have hno0 : noise n0 = 0 := rfl
    rw [hs0, hs1, hno0, mul_zero, zero_add, add_zero, mul_one, hq01_eq]
    exact mul_ne_zero hw0_ne (by norm_num)
  have hdistPB_sq : distPB net 0 0 ^ 2 = 45 := by
    rw [distPB_sq_eq]; simp [net]; norm_num
  have hplPB : pathLossPB net 0 0 = 5 / 9 := by
    rw [pathLossPB_apply]
    have href : net.refPathLoss = 25 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    have hd_pos : 0 < distPB net 0 0 := distPB_pos net 0 0
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hd_pos.le, Real.rpow_natCast, hdistPB_sq]
    norm_num
  have hPT : wptHarvestedPower net 0 0 (1 / 2) wPU = 100 / 9 := by
    rw [wptHarvestedPower_eq_of_steering, hM, hplPB]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 5 := rfl
    have hxi : net.harvestEff = 1 := rfl
    rw [hT, hP, hxi]
    norm_num
  have hgain_eq : ∀ (n : Fin net.numPairs) (k : Fin 2),
      ‖inner ℂ (userChannelVec net 0 0 n k) (q n)‖ ^ 2 = pathLossUser net 0 0 n k := by
    intro n k
    have hinner : inner ℂ (userChannelVec net 0 0 n k) (q n) =
        star (userChannelVec net 0 0 n k ⟨0, by decide⟩) := by
      rw [PiLp.inner_apply, sum_fin_two_eq rfl]
      simp [q, e0]
    let pl := pathLossUser net 0 0 n k
    let ang := 2 * Real.pi * ((0 : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
      Real.cos (aodUser net 0 0 n k)
    have hplpos : 0 < pl := pathLossUser_pos net 0 0 n k (hd_pos n k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hentry : ‖userChannelVec net 0 0 n k ⟨0, by decide⟩‖ =
        Real.sqrt (2 * pl) * (1 / Real.sqrt 2) := by
      change ‖((Real.sqrt ((net.numAntennas : ℝ) * pl) : ℝ) : ℂ) *
        (((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ang : ℂ)))‖ = _
      rw [hM, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_star, hentry, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hplpos.le),
      one_div, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  have hpl_ge : ∀ (n : Fin net.numPairs) (k : Fin 2), 1 ≤ pathLossUser net 0 0 n k := by
    intro n k
    fin_cases n
    · rw [hpl0 k]; norm_num
    · rw [hpl1 k]
  have hfeas : IsFeasibleP1 net 0 0 (1 / 2) wPU q p α := by
    refine ⟨fun _ ↦ zero_le_one, ?_, ⟨by norm_num, by change (1 : ℝ) / 2 < 1; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
    · simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hN, hPT]
      norm_num
    · rw [userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ccSnr_apply, hgain_eq n 0]
      change (718 : ℝ) / 10000 ≤ 1 / 2 * 1 * pathLossUser net 0 0 n 0
      linarith [hpl_ge n 0]
    · rw [userRate_apply]
      have hB : net.bandwidth = 1 := rfl
      have hmin : net.minRate = 1 / 10 := rfl
      rw [hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ceSinr_apply, hgain_eq n 1]
      change (718 : ℝ) / 10000 ≤
        (1 / 2 * 1 * pathLossUser net 0 0 n 1) / (1 + 1 / 2 * 1 * pathLossUser net 0 0 n 1)
      have hden : 0 < 1 + 1 / 2 * 1 * pathLossUser net 0 0 n 1 := by linarith [hpl_ge n 1]
      rw [le_div_iff₀ hden]
      linarith [hpl_ge n 1]
    · simp only [p, hq_norm, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hN]
      have hPmax : net.perAntennaMaxPower = 4 := rfl
      rw [hPmax]
      norm_num
  exact ⟨net, 0, 0, 1 / 2, wPU, q, vCE, p, α, s, noise, n0, hfeas, hq_norm, hv_norm, hnull,
    hw0_ne, rfl, rfl, hsig_ne⟩

end ProblemP1

end Papers.arxiv_2204_09350

end
