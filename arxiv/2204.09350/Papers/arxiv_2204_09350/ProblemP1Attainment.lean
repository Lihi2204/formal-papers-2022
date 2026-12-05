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

public import Papers.arxiv_2204_09350.OverallBCD

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Section II-B: Global Attainment for Joint Problem P1

Global Weierstrass attainment proof for the joint WPT time, inter-pair power, intra-pair NOMA
coefficient, and UAV placement optimization problem $\mathbf{P1}$ (`IsOptimalP1`) at fixed
beamforming vectors $(\mathbf{w}_{PU}, \mathbf{q})$, together with concrete instantiation on the
10-pair, 16-antenna network `tableNomaNetwork` (`arXiv:2204.09350v1`, Section II-B, `equP1`).

## Main declarations

* `Papers.arxiv_2204_09350.exists_isOptimalP1_of_isFeasibleP1`: whenever $0 < R_{\min}$,
  $z_{n,k} < h$ for all users, and problem $\mathbf{P1}$ admits at least one feasible point
  $(x_0, y_0, \tau, p, \alpha)$ at fixed $(\mathbf{w}_{PU}, \mathbf{q})$, there exists a global
  maximizer $(x_0^*, y_0^*, \tau^*, p^*, \alpha^*)$ satisfying `IsOptimalP1`.
* `Papers.arxiv_2204_09350.exists_isOptimalP1_tableNomaNetwork`: concrete global attainment
  witness for $\mathbf{P1}$ (`IsOptimalP1`) with strictly positive energy efficiency on
  `tableNomaNetwork`.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section II-B (`ll. 435–460`, `equP1`): `exists_isOptimalP1_of_isFeasibleP1`,
    `exists_isOptimalP1_tableNomaNetwork`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section JointProblemP1Attainment

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_sep_of_isClosed_subtype {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {P : X → Prop}
    (hclosed : IsClosed { x : K | P x.1 }) :
    IsCompact { x ∈ K | P x } := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have himg : Subtype.val '' { x : K | P x.1 } = { x ∈ K | P x } := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtype_val

private lemma wptHarvestedPower_le_uniformAltitudeBound (net : NomaNetwork) (x₀ y₀ τ τCut : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (hτ0 : 0 ≤ τ) (hτ_le : τ ≤ τCut) (hτCut_lt : τCut < net.cycleTime) :
    wptHarvestedPower net x₀ y₀ τ wPU ≤
      τCut * (net.numAntennas : ℝ) ^ 2 *
        (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) *
        ‖wPU‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τCut) := by
  rw [wptHarvestedPower_eq_product]
  let a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)
  have hinner_eq : (∑ j : Fin net.numAntennas, star (a j) * wPU j) = inner ℂ a wPU := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hnorm_sq : ‖∑ j : Fin net.numAntennas, star (a j) * wPU j‖ ^ 2 ≤ ‖wPU‖ ^ 2 := by
    rw [hinner_eq]
    have hcs : ‖inner ℂ a wPU‖ ≤ ‖a‖ * ‖wPU‖ := norm_inner_le_norm a wPU
    rw [norm_ulaSteeringVec net.numAntennas_pos, one_mul] at hcs
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hd_ge : net.altitude ≤ distPB net x₀ y₀ := by
    have hsq : net.altitude ^ 2 ≤ distPB net x₀ y₀ ^ 2 := by
      rw [distPB_sq_eq]
      nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]
    nlinarith [net.altitude_pos, distPB_pos net x₀ y₀]
  have hpl_le : pathLossPB net x₀ y₀ ≤
      net.refPathLoss * net.altitude ^ (-net.pathLossExp) := by
    rw [pathLossPB_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos net.altitude_pos hd_ge (neg_nonpos.mpr net.pathLossExp_pos.le))
      net.refPathLoss_pos.le
  have hpl_nn : 0 ≤ pathLossPB net x₀ y₀ := (pathLossPB_pos net x₀ y₀).le
  have hnum_le : τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ *
      ‖∑ j : Fin net.numAntennas, star (a j) * wPU j‖ ^ 2 *
      net.beaconPower * net.harvestEff ≤
      τCut * (net.numAntennas : ℝ) ^ 2 *
        (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) *
        ‖wPU‖ ^ 2 * net.beaconPower * net.harvestEff := by
    have hM2 : 0 ≤ (net.numAntennas : ℝ) ^ 2 := sq_nonneg _
    have hb := net.beaconPower_pos.le
    have hxi := net.harvestEff_pos.le
    have h1 : τ * (net.numAntennas : ℝ) ^ 2 ≤ τCut * (net.numAntennas : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hτ_le hM2
    have h2 : τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ ≤
        τCut * (net.numAntennas : ℝ) ^ 2 *
          (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) :=
      mul_le_mul h1 hpl_le hpl_nn (mul_nonneg (hτ0.trans hτ_le) hM2)
    have h3 : τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ *
          ‖∑ j : Fin net.numAntennas, star (a j) * wPU j‖ ^ 2 ≤
        τCut * (net.numAntennas : ℝ) ^ 2 *
          (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) * ‖wPU‖ ^ 2 :=
      mul_le_mul h2 hnorm_sq (sq_nonneg _)
        (mul_nonneg (mul_nonneg (hτ0.trans hτ_le) hM2)
          (mul_nonneg net.refPathLoss_pos.le (Real.rpow_pos_of_pos net.altitude_pos _).le))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hb) hxi
  have hden_pos : 0 < net.cycleTime - τCut := sub_pos.mpr hτCut_lt
  have hden_le : net.cycleTime - τCut ≤ net.cycleTime - τ := by linarith
  have hrhs_nn : 0 ≤ τCut * (net.numAntennas : ℝ) ^ 2 *
      (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) *
      ‖wPU‖ ^ 2 * net.beaconPower * net.harvestEff := by
    have hτCut_nn : 0 ≤ τCut := hτ0.trans hτ_le
    have hM2 : 0 ≤ (net.numAntennas : ℝ) ^ 2 := sq_nonneg _
    have hpl_alt : 0 ≤ net.refPathLoss * net.altitude ^ (-net.pathLossExp) :=
      mul_nonneg net.refPathLoss_pos.le (Real.rpow_pos_of_pos net.altitude_pos _).le
    have hw2 : 0 ≤ ‖wPU‖ ^ 2 := sq_nonneg _
    have hb := net.beaconPower_pos.le
    have hxi := net.harvestEff_pos.le
    positivity
  exact (div_le_div_of_nonneg_right hnum_le (hden_pos.trans_le hden_le).le).trans
    (div_le_div_of_nonneg_left hrhs_nn hden_pos hden_le)

private abbrev JointP1Point (net : NomaNetwork) :=
  ℝ × ℝ × ℝ × (Fin net.numPairs → ℝ) × (Fin net.numPairs → Fin 2 → ℝ)

private lemma continuous_distPB_joint (net : NomaNetwork) :
    Continuous (fun z : JointP1Point net ↦ distPB net z.1 z.2.1) := by
  have hfun : (fun z : JointP1Point net ↦ distPB net z.1 z.2.1) =
      fun z : JointP1Point net ↦
        Real.sqrt ((z.1 - net.beaconX) ^ 2 + (z.2.1 - net.beaconY) ^ 2 + net.altitude ^ 2) := by
    ext z
    rw [← Real.sqrt_sq (distPB_pos net z.1 z.2.1).le, distPB_sq_eq]
  rw [hfun]
  fun_prop

private lemma continuous_distUser_joint (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2) :
    Continuous (fun z : JointP1Point net ↦ distUser net z.1 z.2.1 n k) := by
  have hfun : (fun z : JointP1Point net ↦ distUser net z.1 z.2.1 n k) =
      fun z : JointP1Point net ↦
        Real.sqrt ((z.1 - net.userPos n k 0) ^ 2 + (z.2.1 - net.userPos n k 1) ^ 2 +
          (net.altitude - net.userPos n k 2) ^ 2) := by
    ext z
    rw [distUser_apply, ← Real.sqrt_sq (norm_nonneg _), ← distUser_apply, distUser_sq_eq]
  rw [hfun]
  fun_prop

private lemma continuous_wptHarvestedPower_joint (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) (τCut : ℝ) (hτCut : τCut < net.cycleTime) :
    let K : Set (JointP1Point net) :=
      Set.univ ×ˢ Set.univ ×ˢ Set.Icc (0 : ℝ) τCut ×ˢ Set.univ ×ˢ Set.univ
    Continuous (fun z : K ↦ wptHarvestedPower net z.1.1 z.1.2.1 z.1.2.2.1 wPU) := by
  intro K
  have hxy : Continuous (fun z : K ↦ z.1) := continuous_subtype_val
  have hd_cont : Continuous (fun z : K ↦ distPB net z.1.1 z.1.2.1) :=
    (continuous_distPB_joint net).comp hxy
  have hτ_cont : Continuous (fun z : K ↦ z.1.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hxy))
  have hd_ne : ∀ z : K, distPB net z.1.1 z.1.2.1 ≠ 0 :=
    fun z ↦ (distPB_pos net z.1.1 z.1.2.1).ne'
  have hpl_cont : Continuous (fun z : K ↦ pathLossPB net z.1.1 z.1.2.1) := by
    have hf : (fun z : K ↦ pathLossPB net z.1.1 z.1.2.1) =
        fun z : K ↦ net.refPathLoss * distPB net z.1.1 z.1.2.1 ^ (-net.pathLossExp) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact continuous_const.mul (Continuous.rpow_const hd_cont fun z ↦ Or.inl (hd_ne z))
  have haod_cont : Continuous (fun z : K ↦ aodPB net z.1.1 z.1.2.1) := by
    have hf : (fun z : K ↦ aodPB net z.1.1 z.1.2.1) =
        fun z : K ↦ Real.arcsin (net.altitude / distPB net z.1.1 z.1.2.1) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact Real.continuous_arcsin.comp (continuous_const.div hd_cont hd_ne)
  have hsteer_cont : ∀ j : Fin net.numAntennas, Continuous (fun z : K ↦
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
        (aodPB net z.1.1 z.1.2.1) j) := by
    intro j
    have hf : (fun z : K ↦
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net z.1.1 z.1.2.1) j) =
        fun z : K ↦ ((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((2 * Real.pi * ((j : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.cos (aodPB net z.1.1 z.1.2.1)) : ℝ) : ℂ)) :=
      funext fun z ↦ ulaSteeringVec_apply _ _ _ _ j
    rw [hf]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp haod_cont)))))
  have hsum_cont : Continuous (fun z : K ↦
      ‖∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net z.1.1 z.1.2.1) j) * wPU j‖ ^ 2) :=
    ((continuous_sum_finset _ fun j _ ↦
      (continuous_star.comp (hsteer_cont j)).mul continuous_const).norm).pow 2
  have hf : (fun z : K ↦ wptHarvestedPower net z.1.1 z.1.2.1 z.1.2.2.1 wPU) =
      fun z : K ↦ z.1.2.2.1 * (net.numAntennas : ℝ) ^ 2 * pathLossPB net z.1.1 z.1.2.1 *
        ‖∑ j : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodPB net z.1.1 z.1.2.1) j) * wPU j‖ ^ 2 *
        net.beaconPower * net.harvestEff / (net.cycleTime - z.1.2.2.1) :=
    funext fun z ↦ wptHarvestedPower_eq_product net z.1.1 z.1.2.1 z.1.2.2.1 wPU
  rw [hf]
  refine ((((((hτ_cont.mul continuous_const).mul hpl_cont).mul hsum_cont).mul
    continuous_const).mul continuous_const).div (continuous_const.sub hτ_cont) fun z ↦ ?_)
  have hz_le : z.1.2.2.1 ≤ τCut := z.2.2.2.1.2
  linarith

private lemma continuous_beamformedGain_joint (net : NomaNetwork)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2)
    (hz : net.userPos n k 2 < net.altitude) :
    Continuous (fun z : JointP1Point net ↦ beamformedGain net z.1 z.2.1 q n k) := by
  have hd_cont := continuous_distUser_joint net n k
  have hd_ne : ∀ z : JointP1Point net, distUser net z.1 z.2.1 n k ≠ 0 :=
    fun z ↦ (distUser_pos net z.1 z.2.1 n k hz).ne'
  have hpl_cont : Continuous (fun z : JointP1Point net ↦ pathLossUser net z.1 z.2.1 n k) := by
    have hf : (fun z : JointP1Point net ↦ pathLossUser net z.1 z.2.1 n k) =
        fun z : JointP1Point net ↦
          net.refPathLoss * distUser net z.1 z.2.1 n k ^ (-net.pathLossExp) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact continuous_const.mul (Continuous.rpow_const hd_cont fun z ↦ Or.inl (hd_ne z))
  have haod_cont : Continuous (fun z : JointP1Point net ↦ aodUser net z.1 z.2.1 n k) := by
    have hf : (fun z : JointP1Point net ↦ aodUser net z.1 z.2.1 n k) =
        fun z : JointP1Point net ↦ Real.arcsin (net.altitude / distUser net z.1 z.2.1 n k) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact Real.continuous_arcsin.comp (continuous_const.div hd_cont hd_ne)
  have hsteer_cont : ∀ m : Fin net.numAntennas, Continuous (fun z : JointP1Point net ↦
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
        (aodUser net z.1 z.2.1 n k) m) := by
    intro m
    have hf : (fun z : JointP1Point net ↦
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net z.1 z.2.1 n k) m) =
        fun z : JointP1Point net ↦ ((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((2 * Real.pi * ((m : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.cos (aodUser net z.1 z.2.1 n k)) : ℝ) : ℂ)) :=
      funext fun z ↦ ulaSteeringVec_apply _ _ _ _ m
    rw [hf]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp haod_cont)))))
  have hsum_cont : Continuous (fun z : JointP1Point net ↦
      ‖∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net z.1 z.2.1 n k) m) * q n m‖ ^ 2) :=
    ((continuous_sum_finset _ fun m _ ↦
      (continuous_star.comp (hsteer_cont m)).mul continuous_const).norm).pow 2
  have hf : (fun z : JointP1Point net ↦ beamformedGain net z.1 z.2.1 q n k) =
      fun z : JointP1Point net ↦ (net.numAntennas : ℝ) * pathLossUser net z.1 z.2.1 n k *
        ‖∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodUser net z.1 z.2.1 n k) m) * q n m‖ ^ 2 :=
    funext fun z ↦ beamformedGain_eq_product net z.1 z.2.1 q n k
  rw [hf]
  exact (continuous_const.mul hpl_cont).mul hsum_cont

/-- **Global Weierstrass Attainment for Problem $\mathbf{P1}$ (`equP1`)**: for fixed energy and
downlink beamforming vectors $(\mathbf{w}_{PU}, \mathbf{q})$, whenever $0 < R_{\min}$, every
ground user lies strictly below the UAV altitude ($z_{n,k} < h$), and $\mathbf{P1}$ is nonempty,
there exists a global maximizer $(x_0^*, y_0^*, \tau^*, p^*, \alpha^*)$ satisfying `IsOptimalP1`. -/
theorem exists_isOptimalP1_of_isFeasibleP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    ∃ (x₀Star y₀Star τStar : ℝ) (pStar : Fin net.numPairs → ℝ)
      (αStar : Fin net.numPairs → Fin 2 → ℝ),
      IsOptimalP1 net x₀Star y₀Star τStar wPU q pStar αStar := by
  have hFeas3 : IsFeasibleP3 net x₀ y₀ wPU q α p τ := hFeas.to_isFeasibleP3
  have hv₀_pos : 0 < energyEfficiency net x₀ y₀ τ wPU q p α :=
    energyEfficiency_pos_of_isFeasibleP3 net x₀ y₀ τ wPU q α p hRmin hFeas3
  let v₀ : ℝ := energyEfficiency net x₀ y₀ τ wPU q p α
  let C₀ : ℝ := (net.bandwidth *
      ∑ n : Fin net.numPairs,
        (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
      minTotalEnergy net
  have hC₀_nn : 0 ≤ C₀ := by
    refine div_nonneg (mul_nonneg net.bandwidth_pos.le ?_) (minTotalEnergy_pos net).le
    refine Finset.sum_nonneg fun n _ ↦ add_nonneg ?_ ?_
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 0 (hz n 0)))
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 1 (hz n 1)))
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by linarith
  let τCut : ℝ := max τ (net.cycleTime - v₀ / (2 * C))
  have hτ_le_τCut : τ ≤ τCut := le_max_left _ _
  have hτCut_lt : τCut < net.cycleTime := by
    refine max_lt hFeas.2.2.1.2 ?_
    have hdiv : 0 < v₀ / (2 * C) := div_pos hv₀_pos (by positivity)
    linarith
  let pMax : ℝ := τCut * (net.numAntennas : ℝ) ^ 2 *
    (net.refPathLoss * net.altitude ^ (-net.pathLossExp)) *
    ‖wPU‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τCut)
  let K : Set (JointP1Point net) :=
    Set.Icc net.xMin net.xMax ×ˢ Set.Icc net.yMin net.yMax ×ˢ Set.Icc (0 : ℝ) τCut ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) pMax) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc))))
  have hmem_K_of_feas : ∀ x' y' τ' p' α', IsFeasibleP1 net x' y' τ' wPU q p' α' →
      τ' ≤ τCut → (x', y', τ', p', α') ∈ K := by
    intro x' y' τ' p' α' hf hle
    refine ⟨hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, ⟨hf.2.2.1.1, hle⟩,
      fun n _ ↦ ⟨hf.1 n, ?_⟩, fun n _ k _ ↦ ⟨hf.2.2.2.2.2.2.2.1 n k, ?_⟩⟩
    · have hs : p' n ≤ ∑ m : Fin net.numPairs, p' m :=
        Finset.single_le_sum (fun m _ ↦ hf.1 m) (Finset.mem_univ n)
      exact hs.trans (hf.2.1.trans (wptHarvestedPower_le_uniformAltitudeBound
        net x' y' τ' τCut wPU hf.2.2.1.1 hle hτCut_lt))
    · have hsum := hf.2.2.2.2.2.2.2.2.1 n
      have h0 := hf.2.2.2.2.2.2.2.1 n 0
      have h1 := hf.2.2.2.2.2.2.2.1 n 1
      fin_cases k
      · change α' n 0 ≤ 1; linarith
      · change α' n 1 ≤ 1; linarith
  let incl : K →
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc (0 : ℝ) τCut ×ˢ Set.univ ×ˢ Set.univ :
        Set (JointP1Point net)) :=
    fun z ↦ ⟨z.1, ⟨trivial, trivial, z.2.2.2.1, trivial, trivial⟩⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hwpt_cont : Continuous
      (fun z : K ↦ wptHarvestedPower net z.1.1 z.1.2.1 z.1.2.2.1 wPU) :=
    (continuous_wptHarvestedPower_joint net wPU τCut hτCut_lt).comp hincl_cont
  have hτ_cont : Continuous (fun z : K ↦ z.1.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hp_cont : ∀ n : Fin net.numPairs, Continuous (fun z : K ↦ z.1.2.2.2.1 n) := fun n ↦
    (continuous_apply n).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hα_cont : ∀ (n : Fin net.numPairs) (k : Fin 2),
      Continuous (fun z : K ↦ z.1.2.2.2.2 n k) := fun n k ↦
    (continuous_apply k).comp ((continuous_apply n).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))
  have hgain_cont : ∀ (n : Fin net.numPairs) (k : Fin 2),
      Continuous (fun z : K ↦ beamformedGain net z.1.1 z.1.2.1 q n k) := fun n k ↦
    (continuous_beamformedGain_joint net q n k (hz n k)).comp continuous_subtype_val
  have hcc_cont : ∀ n : Fin net.numPairs, Continuous (fun z : K ↦
      userRate net.bandwidth (ccSnr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n)) := by
    intro n
    have hfun : (fun z : K ↦
          userRate net.bandwidth (ccSnr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
            beamformedGain net z.1.1 z.1.2.1 q n 0) / Real.log 2) := by
      ext z
      rw [userRate_apply, ccSnr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have harg : Continuous (fun z : K ↦ 1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
        beamformedGain net z.1.1 z.1.2.1 q n 0) :=
      continuous_const.add (((hα_cont n 0).mul (hp_cont n)).mul (hgain_cont n 0))
    refine continuous_const.mul ((Continuous.log harg fun z ↦ ?_).div_const _)
    have hnn : 0 ≤ z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
        beamformedGain net z.1.1 z.1.2.1 q n 0 :=
      mul_nonneg (mul_nonneg (z.2.2.2.2.2 n trivial 0 trivial).1 (z.2.2.2.2.1 n trivial).1)
        (beamformedGain_nonneg net z.1.1 z.1.2.1 q n 0)
    linarith
  have hce_cont : ∀ n : Fin net.numPairs, Continuous (fun z : K ↦
      userRate net.bandwidth (ceSinr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n)) := by
    intro n
    have hfun : (fun z : K ↦
          userRate net.bandwidth (ceSinr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + (z.1.2.2.2.2 n 1 * z.1.2.2.2.1 n *
              beamformedGain net z.1.1 z.1.2.1 q n 1) /
            (1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
              beamformedGain net z.1.1 z.1.2.1 q n 1)) / Real.log 2) := by
      ext z
      rw [userRate_apply, ceSinr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have hden_ne : ∀ z : K, 1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
        beamformedGain net z.1.1 z.1.2.1 q n 1 ≠ 0 := by
      intro z
      have hnn : 0 ≤ z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n *
          beamformedGain net z.1.1 z.1.2.1 q n 1 :=
        mul_nonneg (mul_nonneg (z.2.2.2.2.2 n trivial 0 trivial).1 (z.2.2.2.2.1 n trivial).1)
          (beamformedGain_nonneg net z.1.1 z.1.2.1 q n 1)
      linarith
    have hdiv_cont : Continuous (fun z : K ↦
        (z.1.2.2.2.2 n 1 * z.1.2.2.2.1 n * beamformedGain net z.1.1 z.1.2.1 q n 1) /
          (1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n * beamformedGain net z.1.1 z.1.2.1 q n 1)) :=
      (((hα_cont n 1).mul (hp_cont n)).mul (hgain_cont n 1)).div
        (continuous_const.add (((hα_cont n 0).mul (hp_cont n)).mul (hgain_cont n 1))) hden_ne
    refine continuous_const.mul
      ((Continuous.log (continuous_const.add hdiv_cont) fun z ↦ ?_).div_const _)
    have hnn : 0 ≤ (z.1.2.2.2.2 n 1 * z.1.2.2.2.1 n * beamformedGain net z.1.1 z.1.2.1 q n 1) /
        (1 + z.1.2.2.2.2 n 0 * z.1.2.2.2.1 n * beamformedGain net z.1.1 z.1.2.1 q n 1) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (z.2.2.2.2.2 n trivial 1 trivial).1 (z.2.2.2.2.1 n trivial).1)
          (beamformedGain_nonneg net z.1.1 z.1.2.1 q n 1))
        (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (z.2.2.2.2.2 n trivial 0 trivial).1 (z.2.2.2.2.1 n trivial).1)
            (beamformedGain_nonneg net z.1.1 z.1.2.1 q n 1)) |>.trans_lt' zero_lt_one).le
    rw [Pi.add_apply]
    linarith
  let S : Set (JointP1Point net) :=
    { pt ∈ K | IsFeasibleP1 net pt.1 pt.2.1 pt.2.2.1 wPU q pt.2.2.2.1 pt.2.2.2.2 }
  have hS_comp : IsCompact S := by
    refine isCompact_sep_of_isClosed_subtype hK_comp ?_
    have heq_set :
        { z : K | IsFeasibleP1 net z.1.1 z.1.2.1 z.1.2.2.1 wPU q z.1.2.2.2.1 z.1.2.2.2.2 } =
        { z : K | ∑ n : Fin net.numPairs, z.1.2.2.2.1 n ≤
          wptHarvestedPower net z.1.1 z.1.2.1 z.1.2.2.1 wPU } ∩
        (⋂ n, { z : K | net.minRate ≤
          userRate net.bandwidth (ccSnr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n) }) ∩
        (⋂ n, { z : K | net.minRate ≤
          userRate net.bandwidth (ceSinr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n) }) ∩
        (⋂ n, { z : K | z.1.2.2.2.2 n 0 + z.1.2.2.2.2 n 1 = 1 }) ∩
        (⋂ n, { z : K | z.1.2.2.2.2 n 0 ≤ z.1.2.2.2.2 n 1 }) ∩
        { z : K | ∑ n : Fin net.numPairs, z.1.2.2.2.1 n * ‖q n‖ ^ 2 ≤
          net.perAntennaMaxPower } := by
      ext z
      have hp0 : ∀ n, 0 ≤ z.1.2.2.2.1 n := fun n ↦ (z.2.2.2.2.1 n trivial).1
      have hτ01 : 0 ≤ z.1.2.2.1 ∧ z.1.2.2.1 < net.cycleTime :=
        ⟨z.2.2.2.1.1, z.2.2.2.1.2.trans_lt hτCut_lt⟩
      have hx : net.xMin ≤ z.1.1 ∧ z.1.1 ≤ net.xMax := z.2.1
      have hy : net.yMin ≤ z.1.2.1 ∧ z.1.2.1 ≤ net.yMax := z.2.2.1
      have hα0 : ∀ n k, 0 ≤ z.1.2.2.2.2 n k := fun n k ↦ (z.2.2.2.2.2 n trivial k trivial).1
      simp only [isFeasibleP1_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        hp0, hτ01, hx, hy, hα0, true_and, and_true]
      tauto
    rw [heq_set]
    refine (((((isClosed_le (continuous_sum_finset _ fun n _ ↦ hp_cont n) hwpt_cont).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hcc_cont n))).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hce_cont n))).inter
      (isClosed_iInter fun n ↦
        isClosed_eq ((hα_cont n 0).add (hα_cont n 1)) continuous_const)).inter
      (isClosed_iInter fun n ↦ isClosed_le (hα_cont n 0) (hα_cont n 1))).inter
      (isClosed_le (continuous_sum_finset _ fun n _ ↦ (hp_cont n).mul continuous_const)
        continuous_const)
  have hinit_mem_S : (x₀, y₀, τ, p, α) ∈ S :=
    ⟨hmem_K_of_feas x₀ y₀ τ p α hFeas hτ_le_τCut, hFeas⟩
  have hE_cont : Continuous (fun z : K ↦ totalEnergy net z.1.1 z.1.2.1 z.1.2.2.1 wPU) := by
    have hf : (fun z : K ↦ totalEnergy net z.1.1 z.1.2.1 z.1.2.2.1 wPU) =
        fun z : K ↦ (net.numAntennas : ℝ) * net.rfChainPower * z.1.2.2.1 +
          (wptHarvestedPower net z.1.1 z.1.2.1 z.1.2.2.1 wPU +
            (net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0) *
            net.cycleTime +
          2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime := by
      ext z
      rw [totalEnergy_apply, uavHoverPower_apply]
    rw [hf]
    exact (((continuous_const.mul hτ_cont).add
      (((hwpt_cont.add continuous_const).add continuous_const).mul continuous_const)).add
      continuous_const)
  have hE_ne : ∀ z : K, totalEnergy net z.1.1 z.1.2.1 z.1.2.2.1 wPU ≠ 0 :=
    fun z ↦ (totalEnergy_pos net z.1.1 z.1.2.1 z.1.2.2.1 wPU
      z.2.2.2.1.1 (z.2.2.2.1.2.trans_lt hτCut_lt)).ne'
  have hee_cont_K : Continuous (fun z : K ↦
      energyEfficiency net z.1.1 z.1.2.1 z.1.2.2.1 wPU q z.1.2.2.2.1 z.1.2.2.2.2) := by
    have hf : (fun z : K ↦
          energyEfficiency net z.1.1 z.1.2.1 z.1.2.2.1 wPU q z.1.2.2.2.1 z.1.2.2.2.2) =
        fun z : K ↦ ((net.cycleTime - z.1.2.2.1) *
          ∑ n : Fin net.numPairs,
            (userRate net.bandwidth (ccSnr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n) +
              userRate net.bandwidth (ceSinr net z.1.1 z.1.2.1 q z.1.2.2.2.1 z.1.2.2.2.2 n))) /
          totalEnergy net z.1.1 z.1.2.1 z.1.2.2.1 wPU := by
      ext z
      rw [energyEfficiency_apply, sumThroughput_apply]
    rw [hf]
    exact ((continuous_const.sub hτ_cont).mul
      (continuous_sum_finset _ fun n _ ↦ (hcc_cont n).add (hce_cont n))).div hE_cont hE_ne
  have hee_cont_S : ContinuousOn (fun pt : JointP1Point net ↦
      energyEfficiency net pt.1 pt.2.1 pt.2.2.1 wPU q pt.2.2.2.1 pt.2.2.2.2) S :=
    (continuousOn_iff_continuous_domRestrict.mpr hee_cont_K).mono fun _ h ↦ h.1
  obtain ⟨⟨x₀Star, y₀Star, τStar, pStar, αStar⟩, hmem, hmax⟩ :=
    hS_comp.exists_isMaxOn ⟨(x₀, y₀, τ, p, α), hinit_mem_S⟩ hee_cont_S
  refine ⟨x₀Star, y₀Star, τStar, pStar, αStar, hmem.2, fun x' y' τ' p' α' hf' ↦ ?_⟩
  by_cases hle : τ' ≤ τCut
  · exact isMaxOn_iff.mp hmax (x', y', τ', p', α')
      ⟨hmem_K_of_feas x' y' τ' p' α' hf' hle, hf'⟩
  · have hlt_cut : τCut < τ' := lt_of_not_ge hle
    have hee_init_le : v₀ ≤ energyEfficiency net x₀Star y₀Star τStar wPU q pStar αStar :=
      isMaxOn_iff.mp hmax (x₀, y₀, τ, p, α) hinit_mem_S
    have hts : energyEfficiency net x' y' τ' wPU q p' α' ≤ (net.cycleTime - τ') * C₀ :=
      energyEfficiency_le_timeScaledBound_of_isFeasibleP3 net x' y' τ' wPU q α' p' hz
        hf'.2.2.2.2.2.2.2.1 hf'.2.2.2.2.2.2.2.2.1 hf'.to_isFeasibleP3
    have hsub_nn : 0 ≤ net.cycleTime - τ' := sub_nonneg.mpr hf'.2.2.1.2.le
    have hts_C : (net.cycleTime - τ') * C₀ ≤ (net.cycleTime - τ') * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hsub_nn
    have hτ_gt : net.cycleTime - v₀ / (2 * C) < τ' := (le_max_right _ _).trans_lt hlt_cut
    have hgap : net.cycleTime - τ' < v₀ / (2 * C) := by linarith
    have hprod_lt : (net.cycleTime - τ') * C < v₀ / 2 := by
      have h1 := mul_lt_mul_of_pos_right hgap hC_pos
      have h2 : v₀ / (2 * C) * C = v₀ / 2 := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp
      rwa [h2] at h1
    linarith [hts, hts_C, hprod_lt, hv₀_pos, hee_init_le]

/-- Concrete global attainment witness for problem $\mathbf{P1}$ (`IsOptimalP1`) on the 10-pair,
16-antenna network `tableNomaNetwork`: at fixed $(\mathbf{w}_{PU}, \mathbf{q})$, there exists a
global maximizer $(x_0^*, y_0^*, \tau^*, p^*, \alpha^*)$ achieving strictly positive energy
efficiency. -/
theorem exists_isOptimalP1_tableNomaNetwork :
    ∃ (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (p : Fin tableNomaNetwork.numPairs → ℝ)
      (α : Fin tableNomaNetwork.numPairs → Fin 2 → ℝ),
      IsOptimalP1 tableNomaNetwork x₀ y₀ τ wPU q p α ∧
        0 < energyEfficiency tableNomaNetwork x₀ y₀ τ wPU q p α := by
  obtain ⟨x₀, y₀, τ, wPU, q, p, α, hFeas, hee_pos⟩ := exists_feasibleP1_tableNomaNetwork
  have hRmin : 0 < tableNomaNetwork.minRate := by simp
  have hz : ∀ n k, tableNomaNetwork.userPos n k 2 < tableNomaNetwork.altitude := by
    intro n k
    fin_cases k <;> simp
  obtain ⟨x₀Star, y₀Star, τStar, pStar, αStar, hOpt⟩ :=
    exists_isOptimalP1_of_isFeasibleP1 tableNomaNetwork x₀ y₀ τ wPU q p α hRmin hz hFeas
  exact ⟨x₀Star, y₀Star, τStar, wPU, q, pStar, αStar, hOpt,
    hee_pos.trans_le (hOpt.2 x₀ y₀ τ p α hFeas)⟩

end JointProblemP1Attainment

end Papers.arxiv_2204_09350

end
