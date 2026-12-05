module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.MdpModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Necessary Stability Condition for Multi-Sensor Remote State Estimation

Formalizes Proposition 1(b) and the virtual single-sensor benchmark argument from Section III.B
and Appendix (b) of *DRL-based Resource Allocation in Remote State Estimation*
(`arXiv:2205.12267v1`) under standard Lean axioms across all three multiple-access schemes
(`.oma`, `.noma2`, `.noma3`):

* `virtualSingleSensor_consec_fail_ge`: virtual single-sensor consecutive-failure lower bound
  under any stationary deterministic policy.
* `proposition_1b_necessity_of_exists`: instability whenever some sensor satisfies
  $1 \le \rho(\mathbf{A}_{n_0})^2 \lambda_{n_0}$.
* `proposition_1b_necessity`: necessity of $\max_n \rho(\mathbf{A}_n)^2 \lambda_n < 1$ for
  average mean-square stability under any bounded-AoI initial law.
* `proposition_1b_necessity_dirac`: specialization of `proposition_1b_necessity` to any
  deterministic initial state $\mathbf{s}_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12267

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Virtual single-sensor consecutive-failure lower bound -/

/-- Virtual single-sensor consecutive-failure lower bound: under any stationary deterministic
policy and any multiple-access scheme, the probability of `m` consecutive decoding failures at
sensor `n₀` starting from slot `s` is bounded below by `c * λ_{n₀}^m` for a uniform positive
constant `c > 0`. -/
theorem virtualSingleSensor_consec_fail_ge {N M : ℕ} [NeZero M] {Pmax σSq b l : ℝ} {G : Type*}
    [Fintype G] [Nonempty G] [DecidableEq G] {gain : G → ℝ} {coeff : G → ℂ} (hb : 0 ≤ b)
    (hl : 0 < l) (hP : 0 ≤ Pmax) (hσ : 0 < σSq) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (hgain : ∀ u, 0 ≤ gain u) (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (n₀ : Fin N)
    (hM_irr : (Mmat n₀).IsIrreducible) (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀]
    (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    ∃ c > 0, ∀ s m : ℕ,
      c * channelStabilityRadius gain Pmax σSq b l (Mmat n₀) ^ m ≤
        ∫ ω, (if ∀ r < m, (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
          then (1 : ℝ) else 0)
          ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  obtain ⟨c, hc, hpow⟩ :=
    weightedChannelMatrix_pow_one_ge gain Pmax σSq b l hM_irr
  refine ⟨c, hc, fun s m ↦ ?_⟩
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  let B := weightedChannelMatrix gain Pmax σSq b l (Mmat n₀)
  let hvec : (Fin M → G) → ℝ := (B ^ m) *ᵥ (fun _ ↦ 1)
  have hvec_eq (u : Fin M → G) : hvec u = ∑ j : Fin M → G, (B ^ m) u j := by
    simp [hvec, Matrix.mulVec, dotProduct]
  have hInt : Integrable (fun ω ↦ hvec ((ω s).channel n₀)) P := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun st : MdpState N M G ↦ hvec (st.channel n₀))).comp
        (measurable_pi_apply s)).aestronglyMeasurable
      (∑ j : Fin M → G, ‖hvec j‖)
      (Filter.Eventually.of_forall fun ω ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (hvec j)) (Finset.mem_univ _))
  have hconst : c * channelStabilityRadius gain Pmax σSq b l (Mmat n₀) ^ m =
      ∫ _ω, (c * channelStabilityRadius gain Pmax σSq b l (Mmat n₀) ^ m) ∂P := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hconst]
  refine (integral_mono (integrable_const _) hInt fun ω ↦ ?_).trans
    (integral_consec_fail_ge hb hl hP hσ hcoeff hgain Mmat hM_nn hM_row ν₀ sc π s m n₀
      (fun _ ↦ 1) (fun _ ↦ zero_le_one))
  rw [hvec_eq ((ω s).channel n₀)]
  exact hpow m ((ω s).channel n₀)

/-! ### 2. Submartingale Lyapunov divergence and necessity of stability condition -/

private lemma sum_range_cast_real (T : ℕ) :
    ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma one_step_lyapunov_pointwise {N M : ℕ} [NeZero M] {Pmax σSq b l : ℝ} {G : Type*}
    [Fintype G] [DecidableEq G] {gain : G → ℝ} {coeff : G → ℂ} (hb : 0 ≤ b) (hl : 0 < l)
    (hP : 0 < Pmax) (hσ : 0 < σSq) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (hgain : ∀ u, 0 < gain u) (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (n₀ : Fin N) {ρ lam δ : ℝ} (hρ_one : 1 ≤ ρ)
    (hprod : 1 ≤ ρ ^ 2 * lam) (v : (Fin M → G) → ℝ) (hv_pos : ∀ u, 0 < v u)
    (hBv : weightedChannelMatrix gain Pmax σSq b l (Mmat n₀) *ᵥ v = lam • v)
    (hδ : ∀ g : Fin M → G, δ ≤ (1 - psiEntry gain Pmax σSq b l g) * ∑ u, Mmat n₀ g u * v u)
    (sc : AccessScheme) (st : MdpState N M G) (a : SchemeAction N M Pmax sc) :
    ρ ^ (2 * ((st.aoi n₀).val - 1)) * v (st.channel n₀) + δ ≤
      ∑ u : Fin M → G, Mmat n₀ (st.channel n₀) u *
        ((1 - schemeFailProb gain coeff σSq b l st.channel sc a n₀) * v u +
          schemeFailProb gain coeff σSq b l st.channel sc a n₀ *
            (ρ ^ (2 * ((st.aoi n₀ + 1 : ℕ+).val - 1)) * v u)) := by
  let Φ : (Fin M → G) → ℕ+ → ℝ := fun u τ ↦ ρ ^ (2 * (τ.val - 1)) * v u
  let g₀ : Fin M → G := st.channel n₀
  let τ₀ : ℕ+ := st.aoi n₀
  let ψ : ℝ := psiEntry gain Pmax σSq b l g₀
  let ε : ℝ := schemeFailProb gain coeff σSq b l st.channel sc a n₀
  have hψ_le : ψ ≤ ε := psiEntry_le_schemeFailProb hb hl hP.le hσ hcoeff
    (fun s ↦ (hgain s).le) st.channel sc a n₀
  have hΦ_one (u : Fin M → G) : Φ u 1 = v u := by simp [Φ]
  have hΦ_succ (u : Fin M → G) : Φ u (τ₀ + 1) = ρ ^ (2 * τ₀.val) * v u := by
    dsimp only [Φ]
    have hval : ((τ₀ + 1 : ℕ+).val - 1) = τ₀.val := by change τ₀.val + 1 - 1 = τ₀.val; omega
    rw [hval]
  have hΦ_mono (u : Fin M → G) : Φ u 1 ≤ Φ u (τ₀ + 1) := by
    rw [hΦ_one, hΦ_succ]
    exact le_mul_of_one_le_left (hv_pos u).le (one_le_pow₀ hρ_one)
  have hterm (u : Fin M → G) :
      Mmat n₀ g₀ u * ((1 - ψ) * Φ u 1 + ψ * Φ u (τ₀ + 1)) ≤
        Mmat n₀ g₀ u * ((1 - ε) * Φ u 1 + ε * Φ u (τ₀ + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (hM_nn n₀ g₀ u)
    linarith [mul_le_mul_of_nonneg_right hψ_le (sub_nonneg.mpr (hΦ_mono u))]
  have hsum_le :
      ∑ u : Fin M → G, Mmat n₀ g₀ u * ((1 - ψ) * Φ u 1 + ψ * Φ u (τ₀ + 1)) ≤
        ∑ u : Fin M → G, Mmat n₀ g₀ u * ((1 - ε) * Φ u 1 + ε * Φ u (τ₀ + 1)) :=
    Finset.sum_le_sum fun u _ ↦ hterm u
  have hsplit :
      ∑ u : Fin M → G, Mmat n₀ g₀ u * ((1 - ψ) * Φ u 1 + ψ * Φ u (τ₀ + 1)) =
        (1 - ψ) * ∑ u : Fin M → G, Mmat n₀ g₀ u * v u +
          ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * (ρ ^ (2 * τ₀.val) * v u) := by
    simp_rw [hΦ_one, hΦ_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hfail_term :
      ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * (ρ ^ (2 * τ₀.val) * v u) =
        (ρ ^ 2 * lam) * Φ g₀ τ₀ := by
    have hmulVec : ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * v u = lam * v g₀ := by
      have hev := congrFun hBv g₀
      simp only [Matrix.mulVec, dotProduct, weightedChannelMatrix_apply, Pi.smul_apply,
        smul_eq_mul] at hev
      rw [Finset.mul_sum]
      calc ∑ u : Fin M → G, ψ * (Mmat n₀ g₀ u * v u)
          = ∑ u : Fin M → G, ψ * Mmat n₀ g₀ u * v u := by
            exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = lam * v g₀ := hev
    have hpow : ρ ^ (2 * τ₀.val) = ρ ^ 2 * ρ ^ (2 * (τ₀.val - 1)) := by
      have hτ : 2 * τ₀.val = 2 + 2 * (τ₀.val - 1) := by have := τ₀.pos; omega
      rw [hτ, pow_add]
    calc ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * (ρ ^ (2 * τ₀.val) * v u)
        = ρ ^ (2 * τ₀.val) * (ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * v u) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ρ ^ (2 * τ₀.val) * (lam * v g₀) := by rw [hmulVec]
      _ = (ρ ^ 2 * lam) * (ρ ^ (2 * (τ₀.val - 1)) * v g₀) := by rw [hpow]; ring
  have hΦ_nn : 0 ≤ Φ g₀ τ₀ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hρ_one) _) (hv_pos g₀).le
  have hfail_ge : Φ g₀ τ₀ ≤ ψ * ∑ u : Fin M → G, Mmat n₀ g₀ u * (ρ ^ (2 * τ₀.val) * v u) := by
    rw [hfail_term]
    exact le_mul_of_one_le_left hΦ_nn hprod
  have hcomb : Φ g₀ τ₀ + δ ≤
      ∑ u : Fin M → G, Mmat n₀ g₀ u * ((1 - ψ) * Φ u 1 + ψ * Φ u (τ₀ + 1)) := by
    rw [hsplit]
    linarith [hδ g₀, hfail_ge]
  simpa only [Φ, g₀, τ₀, hΦ_one] using hcomb.trans hsum_le

/-- Necessity of stability for a witness sensor: if some sensor `n₀` satisfies
`1 ≤ ρ(A n₀)^2 * λ_{n₀}`, then no stationary deterministic policy under any multiple-access
scheme can achieve average mean-square stability. -/
theorem proposition_1b_necessity_of_exists {N M : ℕ} [NeZero M] {Pmax σSq b l : ℝ}
    (hP : 0 < Pmax) (hσ : 0 < σSq) (hb : 0 ≤ b) (hl : 0 < l) {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] {gain : G → ℝ} (hgain : ∀ u, 0 < gain u) {coeff : G → ℂ}
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (hM_irr : ∀ n, (Mmat n).IsIrreducible)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)] [∀ n, Nonempty (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ) (hPbar_psd : ∀ n, (Pbar n).PosSemidef)
    (hW_psd : ∀ n, (W n).PosSemidef) (hPos : ∀ n, (W n).PosDef ∨ (Pbar n).PosDef)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n, st.aoi n ≤ K₀) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc)
    (hn₀ : ∃ n₀ : Fin N, 1 ≤ plantSpectralRadius (A n₀) ^ 2 *
      channelStabilityRadius gain Pmax σSq b l (Mmat n₀)) :
    ¬ IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π := by
  obtain ⟨n₀, hprod⟩ := hn₀
  let ρ : ℝ := plantSpectralRadius (A n₀)
  let lam : ℝ := channelStabilityRadius gain Pmax σSq b l (Mmat n₀)
  have hρ_nn : 0 ≤ ρ := plantSpectralRadius_nonneg (A n₀)
  have hlam_lt : lam < 1 :=
    channelStabilityRadius_lt_one_of_stochastic hgain hP hσ b l (hM_nn n₀) (hM_row n₀)
  obtain ⟨hlam_pos, v, hv_pos, hBv⟩ :=
    exists_pos_eigenvector_weightedChannelMatrix gain Pmax σSq b l (hM_irr n₀)
  have hρ2_gt : 1 < ρ ^ 2 := by
    by_contra! hle
    have : ρ ^ 2 * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right hle hlam_pos.le
    linarith
  have hρ_gt : 1 < ρ := by
    by_contra! hle
    have : ρ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hρ_pos : 0 < Matrix.perronRoot (A n₀) := by
    rw [← plantSpectralRadius_def]
    exact zero_lt_one.trans hρ_gt
  let Φ : (Fin M → G) → ℕ+ → ℝ := fun u τ ↦ ρ ^ (2 * (τ.val - 1)) * v u
  have hΦ_nn (u : Fin M → G) (τ : ℕ+) : 0 ≤ Φ u τ :=
    mul_nonneg (pow_nonneg hρ_nn _) (hv_pos u).le
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun g : Fin M → G ↦ (1 - psiEntry gain Pmax σSq b l g) * ∑ u, Mmat n₀ g u * v u
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun g _ ↦ ?_
    have h1 : 0 < 1 - psiEntry gain Pmax σSq b l g :=
      sub_pos.mpr (psiEntry_lt_one hgain hP hσ b l g)
    let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
    have hvmin_pos : 0 < vmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hv_pos u
    have hsum_ge : vmin ≤ ∑ u : Fin M → G, Mmat n₀ g u * v u := by
      calc vmin = vmin * ∑ u : Fin M → G, Mmat n₀ g u := by rw [hM_row n₀ g, mul_one]
        _ = ∑ u : Fin M → G, Mmat n₀ g u * vmin := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
        _ ≤ ∑ u : Fin M → G, Mmat n₀ g u * v u := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ u)) (hM_nn n₀ g u)
    exact mul_pos h1 (lt_of_lt_of_le hvmin_pos hsum_ge)
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  have hInt (t : ℕ) : Integrable (fun ω ↦ Φ ((ω t).channel n₀) ((ω t).aoi n₀)) P :=
    integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit t
      fun w ↦ Φ ((w (Fin.last t)).channel n₀) ((w (Fin.last t)).aoi n₀)
  have hstep (t : ℕ) :
      ∫ ω, Φ ((ω t).channel n₀) ((ω t).aoi n₀) ∂P + δ ≤
        ∫ ω, Φ ((ω (t + 1)).channel n₀) ((ω (t + 1)).aoi n₀) ∂P := by
    have hadd_eq : ∫ ω, (Φ ((ω t).channel n₀) ((ω t).aoi n₀) + δ) ∂P =
        ∫ ω, Φ ((ω t).channel n₀) ((ω t).aoi n₀) ∂P + δ := by
      rw [integral_add (hInt t) (integrable_const δ), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [← hadd_eq, integral_succ_single_sensor gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π t
      n₀ Φ (hInt (t + 1))]
    let R : MdpState N M G → ℝ := fun st ↦
      ∑ u : Fin M → G, Mmat n₀ (st.channel n₀) u *
        ((1 - schemeFailProb gain coeff σSq b l st.channel sc (π st) n₀) * Φ u 1 +
          schemeFailProb gain coeff σSq b l st.channel sc (π st) n₀ * Φ u (st.aoi n₀ + 1))
    have hInt_R : Integrable (fun ω ↦ R (ω t)) P :=
      integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit t
        fun w ↦ R (w (Fin.last t))
    refine integral_mono ((hInt t).add (integrable_const δ)) hInt_R fun ω ↦ ?_
    have h1 (u : Fin M → G) : Φ u 1 = v u := by simp [Φ]
    simpa only [Φ, R, h1] using one_step_lyapunov_pointwise hb hl hP hσ hcoeff hgain Mmat
      hM_nn n₀ hρ_gt.le hprod v hv_pos hBv
      (fun g ↦ Finset.inf'_le (fun g' : Fin M → G ↦
        (1 - psiEntry gain Pmax σSq b l g') * ∑ u, Mmat n₀ g' u * v u) (Finset.mem_univ g))
      sc (ω t) (π (ω t))
  have hlin (t : ℕ) : (t : ℝ) * δ ≤ ∫ ω, Φ ((ω t).channel n₀) ((ω t).aoi n₀) ∂P := by
    induction t with
    | zero =>
      simpa using integral_nonneg fun ω ↦ hΦ_nn ((ω 0).channel n₀) ((ω 0).aoi n₀)
    | succ t ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih δ).trans (hstep t)
  obtain ⟨c₁, hc₁, hcost_lb⟩ := exists_pos_mul_pow_le_plantCost_of_posDef (A n₀)
    (hPbar_psd n₀) (hW_psd n₀) ((hPos n₀).imp id fun hPpd ↦ ⟨hPpd, hρ_pos⟩)
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmax_pos : 0 < vmax := by
    let u₀ : Fin M → G := Classical.arbitrary _
    exact (hv_pos u₀).trans_le (Finset.le_sup' v (Finset.mem_univ u₀))
  have hΦ_le_cost (st : MdpState N M G) :
      Φ (st.channel n₀) (st.aoi n₀) ≤ (vmax / c₁) * totalPlantCost A W Pbar st := by
    have hsingle :
        plantCost (A n₀) (W n₀) (Pbar n₀) (st.aoi n₀) ≤ totalPlantCost A W Pbar st := by
      rw [totalPlantCost_apply]
      exact Finset.single_le_sum
        (fun n _ ↦ plantCost_nonneg (A n) (hPbar_psd n) (hW_psd n) (st.aoi n))
        (Finset.mem_univ n₀)
    have hpow_le := hcost_lb (st.aoi n₀)
    rw [← plantSpectralRadius_def] at hpow_le
    calc Φ (st.channel n₀) (st.aoi n₀)
        = ρ ^ (2 * ((st.aoi n₀).val - 1)) * v (st.channel n₀) := rfl
      _ ≤ ρ ^ (2 * ((st.aoi n₀).val - 1)) * vmax := mul_le_mul_of_nonneg_left
        (Finset.le_sup' v (Finset.mem_univ _)) (pow_nonneg hρ_nn _)
      _ = (vmax / c₁) * (c₁ * ρ ^ (2 * ((st.aoi n₀).val - 1))) := by
        field_simp [hc₁.ne']
      _ ≤ (vmax / c₁) * plantCost (A n₀) (W n₀) (Pbar n₀) (st.aoi n₀) :=
        mul_le_mul_of_nonneg_left hpow_le (div_nonneg hvmax_pos.le hc₁.le)
      _ ≤ (vmax / c₁) * totalPlantCost A W Pbar st :=
        mul_le_mul_of_nonneg_left hsingle (div_nonneg hvmax_pos.le hc₁.le)
  have hcost_lin (t : ℕ) : (c₁ * δ / vmax) * (t : ℝ) ≤
      expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t := by
    have hint_le : ∫ ω, Φ ((ω t).channel n₀) ((ω t).aoi n₀) ∂P ≤ (vmax / c₁) *
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t := by
      rw [expectedTotalCost_apply, ← integral_const_mul]
      exact integral_mono (hInt t)
        ((integrable_totalPlantCost gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π A W Pbar
          hinit t).const_mul (vmax / c₁))
        fun ω ↦ hΦ_le_cost (ω t)
    have hmul : (t : ℝ) * δ ≤ (vmax / c₁) *
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t :=
      (hlin t).trans hint_le
    have hdiv := div_le_div_of_nonneg_right hmul (div_pos hvmax_pos hc₁).le
    have heq1 : (t : ℝ) * δ / (vmax / c₁) = (c₁ * δ / vmax) * (t : ℝ) := by
      field_simp [hc₁.ne']
    have heq2 : (vmax / c₁) *
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t /
          (vmax / c₁) =
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t := by
      field_simp [hvmax_pos.ne', hc₁.ne']
    rwa [heq1, heq2] at hdiv
  intro hstable
  obtain ⟨B, hB⟩ := (isMeanSquareStable_iff_exists_bound gain coeff σSq b l Mmat hM_nn hM_row A W
    Pbar ν₀ sc π (expectedTotalCost_nonneg gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc
      π hPbar_psd hW_psd)).mp hstable
  let α : ℝ := c₁ * δ / vmax
  have hα_pos : 0 < α := div_pos (mul_pos hc₁ hδ_pos) hvmax_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / α + 2)
  let T : ℕ := max N₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hT_ge : 2 * B / α + 2 ≤ (T : ℝ) :=
    hN₀.le.trans (Nat.cast_le.mpr (le_max_left N₀ 1))
  have havg_lb : (α / 2) * ((T : ℝ) - 1) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t := by
    have hsum : ∑ t ∈ Finset.range T, α * (t : ℝ) ≤ ∑ t ∈ Finset.range T,
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t :=
      Finset.sum_le_sum fun t _ ↦ hcost_lin t
    rw [← Finset.mul_sum, sum_range_cast_real] at hsum
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg T))
    have heq : (T : ℝ)⁻¹ * (α * ((T : ℝ) * ((T : ℝ) - 1) / 2)) = (α / 2) * ((T : ℝ) - 1) := by
      field_simp [hT_ne]
    rwa [heq] at hmul
  have hB_lt : B < (α / 2) * ((T : ℝ) - 1) := by
    have h2 : 2 * B / α < (T : ℝ) - 1 := by linarith
    have h3 : (α / 2) * (2 * B / α) < (α / 2) * ((T : ℝ) - 1) :=
      mul_lt_mul_of_pos_left h2 (half_pos hα_pos)
    have h4 : (α / 2) * (2 * B / α) = B := by field_simp [hα_pos.ne']
    rwa [h4] at h3
  linarith [hB T hT_pos]

/-- Necessary stability condition across all three multiple-access schemes (`.oma`, `.noma2`,
`.noma3`): if $\max_n \rho(\mathbf{A}_n)^2 \lambda_n < 1$ fails, then no stationary deterministic
policy can achieve average mean-square stability. -/
theorem proposition_1b_necessity {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    (hP : 0 < Pmax) (hσ : 0 < σSq) (hb : 0 ≤ b) (hl : 0 < l) {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] {gain : G → ℝ} (hgain : ∀ u, 0 < gain u) {coeff : G → ℂ}
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (hM_irr : ∀ n, (Mmat n).IsIrreducible)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)] [∀ n, Nonempty (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ) (hPbar_psd : ∀ n, (Pbar n).PosSemidef)
    (hW_psd : ∀ n, (W n).PosSemidef) (hPos : ∀ n, (W n).PosDef ∨ (Pbar n).PosDef)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n, st.aoi n ≤ K₀) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc)
    (hnec : ¬ (Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦
      plantSpectralRadius (A n) ^ 2 * channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1)) :
    ¬ IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π := by
  have hex : ∃ n₀ : Fin N, 1 ≤ plantSpectralRadius (A n₀) ^ 2 *
      channelStabilityRadius gain Pmax σSq b l (Mmat n₀) := by
    by_contra! hlt
    exact hnec ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ ↦ hlt n)
  exact proposition_1b_necessity_of_exists hP hσ hb hl hgain hcoeff Mmat hM_nn hM_row hM_irr A W
    Pbar hPbar_psd hW_psd hPos ν₀ hinit sc π hex

/-- Specialization of `proposition_1b_necessity` to any deterministic initial MDP state `st₀`. -/
theorem proposition_1b_necessity_dirac {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    (hP : 0 < Pmax) (hσ : 0 < σSq) (hb : 0 ≤ b) (hl : 0 < l) {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] {gain : G → ℝ} (hgain : ∀ u, 0 < gain u) {coeff : G → ℂ}
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (hM_irr : ∀ n, (Mmat n).IsIrreducible)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)] [∀ n, Nonempty (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ) (hPbar_psd : ∀ n, (Pbar n).PosSemidef)
    (hW_psd : ∀ n, (W n).PosSemidef) (hPos : ∀ n, (W n).PosDef ∨ (Pbar n).PosDef)
    (st₀ : MdpState N M G) (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (hnec : ¬ (Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦
      plantSpectralRadius (A n) ^ 2 * channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1)) :
    ¬ IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar (Measure.dirac st₀) sc
      π := by
  let K₀ : ℕ+ := Finset.univ.sup' Finset.univ_nonempty (fun n ↦ st₀.aoi n)
  have hinit : ∀ᵐ st ∂(Measure.dirac st₀), ∀ n, st.aoi n ≤ K₀ :=
    (ae_dirac_iff MeasurableSet.of_discrete).mpr fun n ↦
      Finset.le_sup' (fun n ↦ st₀.aoi n) (Finset.mem_univ n)
  exact proposition_1b_necessity hP hσ hb hl hgain hcoeff Mmat hM_nn hM_row hM_irr A W Pbar
    hPbar_psd hW_psd hPos (Measure.dirac st₀) hinit sc π hnec

end Papers.arxiv_2205_12267
