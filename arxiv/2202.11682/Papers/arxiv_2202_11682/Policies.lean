module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.Model
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Wait-and-Transmit and Zero-Wait Update Policies

Formalization of Section III-D (*Wait-and-Transmit and Zero-Wait Policies*, Eqs. (13)–(16)) of
Omur Ozel, Aylin Yener, and Sennur Ulukus, *"State Amplification and Masking While Timely
Updating"* (`arXiv:2202.11682v1`):

1. **Wait-and-Transmit Policy Distribution (Section III-D, Eqs. (13)–(15))**:
   shifted geometric inter-update duration distribution `waitAndTransmitPMF` with waiting threshold
   $\omega \ge 1$ and post-threshold transmission probability $g \in (0, 1]$:
   $$p_{\omega, g}(v) =
     \begin{cases} 0, & v < \omega \\ g (1 - g)^{v - \omega}, & v \ge \omega \end{cases}$$
   with closed-form evaluations of its first moment and peak AoI
   $\mathbb{E}[V] = A_p = \omega - 1 + \frac{1}{g}$, second moment
   $\mathbb{E}[V^2] = (\omega - 1)^2 + 2(\omega - 1)\frac{1}{g} + \frac{2 - g}{g^2}$ (Eq. (15)),
   average AoI $A_a = \frac{\mathbb{E}[V^2]}{2\mathbb{E}[V]}$, Shannon entropy in bits
   $H(V) = \frac{H_b(g)}{g}$, timing channel information rate
   $R = \frac{H_b(g)/g}{\omega - 1 + 1/g}$ (Eq. (14)), average energy causality condition
   $\frac{1}{q} \le \omega - 1 + \frac{1}{g}$, and strict monotonicity of peak AoI and timing rate
   in the waiting threshold $\omega$.
2. **Zero-Wait Policy Distribution ($\omega = 1$, Section III-D, Eq. (16))**:
   specialization `zeroWaitPMF` with $\omega = 1$, closed-form first moment and peak AoI
   $\mathbb{E}[V] = A_p = \frac{1}{g}$, second moment $\mathbb{E}[V^2] = \frac{2 - g}{g^2}$,
   average AoI $A_a = \frac{2 - g}{2g}$, Shannon entropy $H(V) = \frac{H_b(g)}{g}$, timing rate
   $R = H_b(g)$, equivalence of the average AoI constraint $\mathbb{E}[V^2] \le 2 c_a \mathbb{E}[V]$
   with $\frac{2}{1 + 2 c_a} \le g$, equivalence of the peak AoI and energy causality constraints
   $\frac{1}{q} \le \mathbb{E}[V] \le c_p$ with $\frac{1}{c_p} \le g \le q$, the feasible
   parameter set `zeroWaitFeasibleG`, the optimal zero-wait rate `zeroWaitOptimalRate` (Eq. (16)),
   and its closed-form evaluation $H_b(q)$ in the low-energy regime $q \le \frac{1}{2}$.

## Main declarations

- `waitAndTransmitPMF`, `waitAndTransmitPMF_apply_of_lt`, `waitAndTransmitPMF_apply_of_le`,
  `toReal_waitAndTransmitPMF_apply_of_lt`, `toReal_waitAndTransmitPMF_apply_of_le`.
- `firstMoment_waitAndTransmitPMF`, `peakAoI_waitAndTransmitPMF`,
  `secondMoment_waitAndTransmitPMF`, `avgAoI_waitAndTransmitPMF`,
  `entropyBits_waitAndTransmitPMF`, `timingRate_waitAndTransmitPMF`,
  `waitAndTransmit_energyCausal_iff`.
- `peakAoI_waitAndTransmitPMF_lt_of_lt`, `timingRate_waitAndTransmitPMF_lt_of_lt`,
  `timingRate_waitAndTransmitPMF_le_realBinaryEntropyBits`.
- `zeroWaitPMF`, `zeroWaitPMF_def`, `firstMoment_zeroWaitPMF`, `peakAoI_zeroWaitPMF`,
  `secondMoment_zeroWaitPMF`, `avgAoI_zeroWaitPMF`, `entropyBits_zeroWaitPMF`,
  `timingRate_zeroWaitPMF`.
- `zeroWait_secondMoment_le_iff`, `zeroWait_avgAoI_le_iff`, `zeroWait_peak_and_causal_iff`.
- `zeroWaitFeasibleG`, `zeroWaitFeasibleG_def`, `mem_zeroWaitFeasibleG_iff`,
  `zeroWaitOptimalRate`, `zeroWaitOptimalRate_def`, `bddAbove_image_zeroWaitFeasibleG`,
  `zeroWaitOptimalRate_nonneg`, `zeroWaitOptimalRate_le_one`,
  `zeroWaitFeasibleG_nonempty_iff`, `zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half`.

## Source correspondence

Corresponds to `isit_final.tex`, Section III-D (ll. 190–221):
- Wait-and-transmit PMF Eq. (13) (ll. 191–199): `waitAndTransmitPMF`,
  `waitAndTransmitPMF_apply_of_lt`, `waitAndTransmitPMF_apply_of_le`,
  `toReal_waitAndTransmitPMF_apply_of_lt`, `toReal_waitAndTransmitPMF_apply_of_le`.
- Wait-and-transmit rate Eq. (14), second moment Eq. (15), peak AoI, average AoI, and energy
  causality (ll. 200–210, noting that Eq. (14) prints the waiting threshold $\omega$ as $c$ in the
  denominator $\omega - 1 + 1/g$): `firstMoment_waitAndTransmitPMF`, `peakAoI_waitAndTransmitPMF`,
  `secondMoment_waitAndTransmitPMF`, `avgAoI_waitAndTransmitPMF`,
  `entropyBits_waitAndTransmitPMF`, `timingRate_waitAndTransmitPMF`,
  `waitAndTransmit_energyCausal_iff`.
- Monotonicity of peak AoI and rate in waiting threshold $\omega$ (l. 211):
  `peakAoI_waitAndTransmitPMF_lt_of_lt`, `timingRate_waitAndTransmitPMF_lt_of_lt`,
  `timingRate_waitAndTransmitPMF_le_realBinaryEntropyBits`.
- Zero-wait policy ($\omega = 1$) moments, AoI, rate, constraint translations, and optimization
  problem Eq. (16) (ll. 213–219): `zeroWaitPMF`, `firstMoment_zeroWaitPMF`,
  `peakAoI_zeroWaitPMF`, `secondMoment_zeroWaitPMF`, `avgAoI_zeroWaitPMF`,
  `entropyBits_zeroWaitPMF`, `timingRate_zeroWaitPMF`, `zeroWait_secondMoment_le_iff`,
  `zeroWait_avgAoI_le_iff`, `zeroWait_peak_and_causal_iff`, `zeroWaitFeasibleG`,
  `zeroWaitOptimalRate`, `zeroWaitFeasibleG_nonempty_iff`,
  `zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_11682

open InterUpdatePMF

/-! ### 1. Shifted Geometric Series and Wait-and-Transmit Policy (Eqs. (13)–(15)) -/

section WaitAndTransmitPolicy

private lemma norm_one_sub_lt_one {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    ‖1 - g‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hg1)]
  linarith

private lemma summable_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    Summable (fun k : ℕ ↦ (1 - g) ^ k) :=
  summable_geometric_of_lt_one (sub_nonneg.mpr hg1) (by linarith)

private lemma tsum_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∑' k : ℕ, (1 - g) ^ k) = 1 / g := by
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hg1) (by linarith), sub_sub_cancel, one_div]

private lemma summable_coe_mul_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * (1 - g) ^ k) :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt_one hg0 hg1)).summable

private lemma tsum_coe_mul_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∑' k : ℕ, (k : ℝ) * (1 - g) ^ k) = (1 - g) / g ^ 2 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt_one hg0 hg1)).tsum_eq
  simpa [sub_sub_cancel] using h

private lemma summable_sq_mul_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (1 - g) ^ k) :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (norm_one_sub_lt_one hg0 hg1)

private lemma tsum_sq_mul_geom_one_sub {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k) = (1 - g) * (2 - g) / g ^ 3 := by
  have h0 := summable_geom_one_sub hg0 hg1
  have h1 := summable_coe_mul_geom_one_sub hg0 hg1
  have h2 := summable_sq_mul_geom_one_sub hg0 hg1
  have hshift := h2.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, zero_add, Nat.cast_add, Nat.cast_one] at hshift
  have hfun : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * (1 - g) ^ (k + 1)) =
      fun k : ℕ ↦ (1 - g) * ((k : ℝ) ^ 2 * (1 - g) ^ k) +
        (2 * (1 - g)) * ((k : ℝ) * (1 - g) ^ k) + (1 - g) * (1 - g) ^ k := by
    ext k; rw [pow_succ]; ring
  rw [hfun, ((h2.mul_left (1 - g)).add (h1.mul_left (2 * (1 - g)))).tsum_add (h0.mul_left (1 - g)),
    (h2.mul_left (1 - g)).tsum_add (h1.mul_left (2 * (1 - g))),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geom_one_sub hg0 hg1, tsum_geom_one_sub hg0 hg1] at hshift
  have hg_ne : g ≠ 0 := hg0.ne'
  have hmul : g * (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k) = (1 - g) * (2 - g) / g ^ 2 := by
    calc g * (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k)
        = (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k) -
            (1 - g) * (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k) := by ring
      _ = 2 * (1 - g) * ((1 - g) / g ^ 2) + (1 - g) * (1 / g) := by linarith
      _ = (1 - g) * (2 - g) / g ^ 2 := by field_simp; ring
  calc (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k)
      = (g * (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - g) ^ k)) / g := (mul_div_cancel_left₀ _ hg_ne).symm
    _ = ((1 - g) * (2 - g) / g ^ 2) / g := by rw [hmul]
    _ = (1 - g) * (2 - g) / g ^ 3 := by field_simp

private lemma tsum_of_lt_eq_zero {f : ℕ → ℝ} (ω : ℕ) (hsum : Summable f)
    (hzero : ∀ v < ω, f v = 0) :
    (∑' v : ℕ, f v) = ∑' k : ℕ, f (k + ω) := by
  rw [← hsum.sum_add_tsum_nat_add ω,
    Finset.sum_eq_zero (fun v hv ↦ hzero v (Finset.mem_range.mp hv)), zero_add]

private def waitAndTransmitReal (ω : ℕ) (g : ℝ) (v : ℕ) : ℝ :=
  if v < ω then 0 else g * (1 - g) ^ (v - ω)

private lemma waitAndTransmitReal_nonneg (ω : ℕ) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (v : ℕ) :
    0 ≤ waitAndTransmitReal ω g v := by
  unfold waitAndTransmitReal
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _)

private lemma waitAndTransmitReal_add (ω : ℕ) (g : ℝ) (k : ℕ) :
    waitAndTransmitReal ω g (k + ω) = g * (1 - g) ^ k := by
  simp [waitAndTransmitReal]

private lemma hasSum_waitAndTransmitReal (ω : ℕ) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    HasSum (waitAndTransmitReal ω g) 1 := by
  have hsum_shift : Summable (fun k : ℕ ↦ waitAndTransmitReal ω g (k + ω)) := by
    simp_rw [waitAndTransmitReal_add]
    exact (summable_geom_one_sub hg0 hg1).mul_left g
  have hsum : Summable (waitAndTransmitReal ω g) :=
    (summable_nat_add_iff ω).mp hsum_shift
  have htsum : (∑' v : ℕ, waitAndTransmitReal ω g v) = 1 := by
    rw [tsum_of_lt_eq_zero ω hsum (fun v hv ↦ by simp [waitAndTransmitReal, hv])]
    simp_rw [waitAndTransmitReal_add]
    rw [tsum_mul_left, tsum_geom_one_sub hg0 hg1, mul_one_div_cancel hg0.ne']
  exact htsum ▸ hsum.hasSum

private lemma hasSum_waitAndTransmitENNReal (ω : ℕ) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    HasSum (fun v : ℕ ↦
      if v < ω then (0 : ℝ≥0∞) else ENNReal.ofReal (g * (1 - g) ^ (v - ω))) 1 := by
  let fNN : ℕ → ℝ≥0 := fun v ↦ ⟨waitAndTransmitReal ω g v, waitAndTransmitReal_nonneg ω hg0 hg1 v⟩
  have hnn : HasSum fNN (1 : ℝ≥0) :=
    NNReal.hasSum_coe.mp (hasSum_waitAndTransmitReal ω hg0 hg1)
  have henn : HasSum (fun v ↦ (fNN v : ℝ≥0∞)) (1 : ℝ≥0∞) :=
    ENNReal.hasSum_coe.mpr hnn
  have hfun : (fun v ↦ (fNN v : ℝ≥0∞)) =
      fun v : ℕ ↦ if v < ω then (0 : ℝ≥0∞) else ENNReal.ofReal (g * (1 - g) ^ (v - ω)) := by
    ext v
    simp only [fNN, waitAndTransmitReal]
    split_ifs with hv
    · rfl
    · rw [ENNReal.ofReal, Real.toNNReal_of_nonneg
        (mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _))]
      rfl
  rwa [hfun] at henn

private lemma negMulLog_geom_term (g : ℝ) (k : ℕ) :
    Real.negMulLog (g * (1 - g) ^ k) =
      Real.negMulLog g * (1 - g) ^ k + (-g * Real.log (1 - g)) * ((k : ℝ) * (1 - g) ^ k) := by
  have hpow : (1 - g) ^ k * g.negMulLog = Real.negMulLog g * (1 - g) ^ k := mul_comm _ _
  rw [Real.negMulLog_mul, hpow]
  simp only [Real.negMulLog, Real.log_pow]
  ring

/-- Wait-and-transmit inter-update duration distribution (Section III-D, Eq. (13)): the transmitter
waits $\omega \ge 1$ slots after an update and then transmits independently in each slot with
probability $g \in (0, 1]$, inducing the shifted geometric PMF
$p_{\omega, g}(v) = g (1 - g)^{v - \omega}$ for $v \ge \omega$ and $0$ for $v < \omega$. -/
def waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    InterUpdatePMF where
  pmf := ⟨fun v ↦ if v < ω then 0 else ENNReal.ofReal (g * (1 - g) ^ (v - ω)),
    by exact hasSum_waitAndTransmitENNReal ω hg0 hg1⟩
  apply_zero := by
    change (if 0 < ω then (0 : ℝ≥0∞) else ENNReal.ofReal (g * (1 - g) ^ (0 - ω))) = 0
    simp [show 0 < ω by omega]
  summable_firstMoment := by
    rw [← summable_nat_add_iff ω]
    change Summable fun k : ℕ ↦
      (if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal * ((k + ω : ℕ) : ℝ)
    have hfun : (fun k : ℕ ↦ ((if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal * ((k + ω : ℕ) : ℝ))) =
        fun k : ℕ ↦ g * ((k : ℝ) * (1 - g) ^ k) + (g * (ω : ℝ)) * (1 - g) ^ k := by
      ext k
      have hlt : ¬(k + ω < ω) := by omega
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
      rw [ENNReal.toReal_ofReal (mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _))]
      ring
    rw [hfun]
    exact ((summable_coe_mul_geom_one_sub hg0 hg1).mul_left g).add
      ((summable_geom_one_sub hg0 hg1).mul_left (g * (ω : ℝ)))
  summable_secondMoment := by
    rw [← summable_nat_add_iff ω]
    change Summable fun k : ℕ ↦
      (if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal * ((k + ω : ℕ) : ℝ) ^ 2
    have hfun : (fun k : ℕ ↦ ((if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal * ((k + ω : ℕ) : ℝ) ^ 2)) =
        fun k : ℕ ↦ (g * ((k : ℝ) ^ 2 * (1 - g) ^ k) +
          (2 * g * (ω : ℝ)) * ((k : ℝ) * (1 - g) ^ k)) +
          (g * (ω : ℝ) ^ 2) * (1 - g) ^ k := by
      ext k
      have hlt : ¬(k + ω < ω) := by omega
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
      rw [ENNReal.toReal_ofReal (mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _))]
      ring
    rw [hfun]
    exact (((summable_sq_mul_geom_one_sub hg0 hg1).mul_left g).add
      ((summable_coe_mul_geom_one_sub hg0 hg1).mul_left (2 * g * (ω : ℝ)))).add
      ((summable_geom_one_sub hg0 hg1).mul_left (g * (ω : ℝ) ^ 2))
  summable_entropy := by
    rw [← summable_nat_add_iff ω]
    change Summable fun k : ℕ ↦
      Real.negMulLog (if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal
    have hfun : (fun k : ℕ ↦ Real.negMulLog (if k + ω < ω then (0 : ℝ≥0∞)
        else ENNReal.ofReal (g * (1 - g) ^ (k + ω - ω))).toReal) =
        fun k : ℕ ↦ Real.negMulLog g * (1 - g) ^ k +
          (-g * Real.log (1 - g)) * ((k : ℝ) * (1 - g) ^ k) := by
      ext k
      have hlt : ¬(k + ω < ω) := by omega
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
      rw [ENNReal.toReal_ofReal (mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _)),
        negMulLog_geom_term g k]
    rw [hfun]
    exact ((summable_geom_one_sub hg0 hg1).mul_left (Real.negMulLog g)).add
      ((summable_coe_mul_geom_one_sub hg0 hg1).mul_left (-g * Real.log (1 - g)))

/-- Under the wait-and-transmit policy with threshold $\omega$, the probability of any duration
$v < \omega$ is $0$. -/
@[simp, grind =] theorem waitAndTransmitPMF_apply_of_lt {ω : ℕ} (hω : 1 ≤ ω) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) {v : ℕ} (hv : v < ω) :
    (waitAndTransmitPMF ω hω g hg0 hg1).pmf v = 0 := by
  change (if v < ω then (0 : ℝ≥0∞) else ENNReal.ofReal (g * (1 - g) ^ (v - ω))) = 0
  simp [hv]

/-- Under the wait-and-transmit policy with threshold $\omega$, the probability of any duration
$v \ge \omega$ is $g (1 - g)^{v - \omega}$. -/
@[simp, grind =] theorem waitAndTransmitPMF_apply_of_le {ω : ℕ} (hω : 1 ≤ ω) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) {v : ℕ} (hv : ω ≤ v) :
    (waitAndTransmitPMF ω hω g hg0 hg1).pmf v =
      ENNReal.ofReal (g * (1 - g) ^ (v - ω)) := by
  change (if v < ω then (0 : ℝ≥0∞) else ENNReal.ofReal (g * (1 - g) ^ (v - ω))) = _
  simp [not_lt.mpr hv]

/-- Real-valued probability mass of `waitAndTransmitPMF` for $v < \omega$. -/
@[grind =] theorem toReal_waitAndTransmitPMF_apply_of_lt {ω : ℕ} (hω : 1 ≤ ω) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) {v : ℕ} (hv : v < ω) :
    ((waitAndTransmitPMF ω hω g hg0 hg1).pmf v).toReal = 0 := by
  simp [waitAndTransmitPMF_apply_of_lt hω hg0 hg1 hv]

/-- Real-valued probability mass of `waitAndTransmitPMF` for $v \ge \omega$. -/
@[grind =] theorem toReal_waitAndTransmitPMF_apply_of_le {ω : ℕ} (hω : 1 ≤ ω) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) {v : ℕ} (hv : ω ≤ v) :
    ((waitAndTransmitPMF ω hω g hg0 hg1).pmf v).toReal = g * (1 - g) ^ (v - ω) := by
  rw [waitAndTransmitPMF_apply_of_le hω hg0 hg1 hv,
    ENNReal.toReal_ofReal (mul_nonneg hg0.le (pow_nonneg (sub_nonneg.mpr hg1) _))]

/-- Expected inter-update duration under the wait-and-transmit policy (Section III-D, line 209):
$\mathbb{E}[V] = \omega - 1 + \frac{1}{g}$. -/
@[simp, grind =] theorem firstMoment_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).firstMoment = (ω : ℝ) - 1 + 1 / g := by
  let V := waitAndTransmitPMF ω hω g hg0 hg1
  rw [firstMoment_def, tsum_of_lt_eq_zero ω V.summable_firstMoment (fun v hv ↦ by
    simp [V, toReal_waitAndTransmitPMF_apply_of_lt hω hg0 hg1 hv])]
  have hfun : (fun k : ℕ ↦ (V.pmf (k + ω)).toReal * ((k + ω : ℕ) : ℝ)) =
      fun k : ℕ ↦ g * ((k : ℝ) * (1 - g) ^ k) + (g * (ω : ℝ)) * (1 - g) ^ k := by
    ext k
    rw [toReal_waitAndTransmitPMF_apply_of_le hω hg0 hg1 (Nat.le_add_left ω k),
      Nat.add_sub_cancel, Nat.cast_add]
    ring
  rw [hfun, ((summable_coe_mul_geom_one_sub hg0 hg1).mul_left g).tsum_add
      ((summable_geom_one_sub hg0 hg1).mul_left (g * (ω : ℝ))),
    tsum_mul_left, tsum_mul_left, tsum_coe_mul_geom_one_sub hg0 hg1, tsum_geom_one_sub hg0 hg1]
  have hg_ne : g ≠ 0 := hg0.ne'
  field_simp
  ring

/-- Average peak Age of Information under the wait-and-transmit policy (Section III-D, line 209):
$A_p = \mathbb{E}[V] = \omega - 1 + \frac{1}{g}$. -/
@[simp, grind =] theorem peakAoI_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).peakAoI = (ω : ℝ) - 1 + 1 / g := by
  rw [peakAoI_def, firstMoment_waitAndTransmitPMF]

/-- Second moment of the inter-update duration under the wait-and-transmit policy
(Section III-D, Eq. (15)):
$\mathbb{E}[V^2] = (\omega - 1)^2 + 2(\omega - 1)\frac{1}{g} + \frac{2 - g}{g^2}$. -/
@[simp, grind =] theorem secondMoment_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).secondMoment =
      ((ω : ℝ) - 1) ^ 2 + 2 * ((ω : ℝ) - 1) * (1 / g) + (2 - g) / g ^ 2 := by
  let V := waitAndTransmitPMF ω hω g hg0 hg1
  rw [secondMoment_def, tsum_of_lt_eq_zero ω V.summable_secondMoment (fun v hv ↦ by
    simp [V, toReal_waitAndTransmitPMF_apply_of_lt hω hg0 hg1 hv])]
  have hfun : (fun k : ℕ ↦ (V.pmf (k + ω)).toReal * ((k + ω : ℕ) : ℝ) ^ 2) =
      fun k : ℕ ↦ (g * ((k : ℝ) ^ 2 * (1 - g) ^ k) +
        (2 * g * (ω : ℝ)) * ((k : ℝ) * (1 - g) ^ k)) +
        (g * (ω : ℝ) ^ 2) * (1 - g) ^ k := by
    ext k
    rw [toReal_waitAndTransmitPMF_apply_of_le hω hg0 hg1 (Nat.le_add_left ω k),
      Nat.add_sub_cancel, Nat.cast_add]
    ring
  have h0 := (summable_geom_one_sub hg0 hg1).mul_left (g * (ω : ℝ) ^ 2)
  have h1 := (summable_coe_mul_geom_one_sub hg0 hg1).mul_left (2 * g * (ω : ℝ))
  have h2 := (summable_sq_mul_geom_one_sub hg0 hg1).mul_left g
  rw [hfun, (h2.add h1).tsum_add h0, h2.tsum_add h1,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_sq_mul_geom_one_sub hg0 hg1, tsum_coe_mul_geom_one_sub hg0 hg1,
    tsum_geom_one_sub hg0 hg1]
  have hg_ne : g ≠ 0 := hg0.ne'
  field_simp
  ring

/-- Average Age of Information $A_a = \frac{\mathbb{E}[V^2]}{2\mathbb{E}[V]}$ under the
wait-and-transmit policy (Section III-D, lines 204–208). -/
theorem avgAoI_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).avgAoI =
      (((ω : ℝ) - 1) ^ 2 + 2 * ((ω : ℝ) - 1) * (1 / g) + (2 - g) / g ^ 2) /
        (2 * ((ω : ℝ) - 1 + 1 / g)) := by
  rw [avgAoI_def, secondMoment_waitAndTransmitPMF, firstMoment_waitAndTransmitPMF]

/-- Discrete Shannon entropy $H(V) = \frac{H_b(g)}{g}$ in bits of the wait-and-transmit
inter-update distribution (independent of the deterministic waiting threshold $\omega$). -/
@[simp, grind =] theorem entropyBits_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).entropyBits =
      InformationTheory.realBinaryEntropyBits g / g := by
  let V := waitAndTransmitPMF ω hω g hg0 hg1
  rw [entropyBits_def, tsum_of_lt_eq_zero ω V.summable_entropy (fun v hv ↦ by
    simp [V, toReal_waitAndTransmitPMF_apply_of_lt hω hg0 hg1 hv])]
  have hfun : (fun k : ℕ ↦ Real.negMulLog (V.pmf (k + ω)).toReal) =
      fun k : ℕ ↦ Real.negMulLog g * (1 - g) ^ k +
        (-g * Real.log (1 - g)) * ((k : ℝ) * (1 - g) ^ k) := by
    ext k
    rw [toReal_waitAndTransmitPMF_apply_of_le hω hg0 hg1 (Nat.le_add_left ω k),
      Nat.add_sub_cancel, negMulLog_geom_term g k]
  rw [hfun,
    ((summable_geom_one_sub hg0 hg1).mul_left (Real.negMulLog g)).tsum_add
      ((summable_coe_mul_geom_one_sub hg0 hg1).mul_left (-g * Real.log (1 - g))),
    tsum_mul_left, tsum_mul_left, tsum_geom_one_sub hg0 hg1,
    tsum_coe_mul_geom_one_sub hg0 hg1, realBinaryEntropyBits_eq_negMulLog]
  simp only [Real.negMulLog]
  have hg_ne : g ≠ 0 := hg0.ne'
  field_simp

/-- Achieved timing channel information rate under the wait-and-transmit policy
(Section III-D, Eq. (14)):
$R = \frac{H_b(g) / g}{\omega - 1 + 1 / g}$. -/
@[simp, grind =] theorem timingRate_waitAndTransmitPMF (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).timingRate =
      (InformationTheory.realBinaryEntropyBits g / g) / ((ω : ℝ) - 1 + 1 / g) := by
  rw [timingRate_def, entropyBits_waitAndTransmitPMF, firstMoment_waitAndTransmitPMF]

/-- Average energy causality characterization for the wait-and-transmit policy
(Section III-D, line 210):
$\frac{1}{q} \le \mathbb{E}[V] \iff \frac{1}{q} \le \omega - 1 + \frac{1}{g}$. -/
theorem waitAndTransmit_energyCausal_iff (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (q : ℝ) :
    1 / q ≤ (waitAndTransmitPMF ω hω g hg0 hg1).firstMoment ↔
      1 / q ≤ (ω : ℝ) - 1 + 1 / g := by
  rw [firstMoment_waitAndTransmitPMF]

/-- Increasing the waiting threshold $\omega$ strictly increases the peak Age of Information $A_p$
(Section III-D, line 211). -/
theorem peakAoI_waitAndTransmitPMF_lt_of_lt {ω₁ ω₂ : ℕ} (hω₁ : 1 ≤ ω₁) (hω₂ : 1 ≤ ω₂)
    (hlt : ω₁ < ω₂) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω₁ hω₁ g hg0 hg1).peakAoI <
      (waitAndTransmitPMF ω₂ hω₂ g hg0 hg1).peakAoI := by
  rw [peakAoI_waitAndTransmitPMF, peakAoI_waitAndTransmitPMF]
  have hcast : (ω₁ : ℝ) < (ω₂ : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- For non-deterministic transmission probability $g \in (0, 1)$, increasing the waiting threshold
$\omega$ strictly decreases the achieved information rate $R$ (Section III-D, line 211). -/
theorem timingRate_waitAndTransmitPMF_lt_of_lt {ω₁ ω₂ : ℕ} (hω₁ : 1 ≤ ω₁) (hω₂ : 1 ≤ ω₂)
    (hlt : ω₁ < ω₂) {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) :
    (waitAndTransmitPMF ω₂ hω₂ g hg0 hg1.le).timingRate <
      (waitAndTransmitPMF ω₁ hω₁ g hg0 hg1.le).timingRate := by
  rw [timingRate_waitAndTransmitPMF, timingRate_waitAndTransmitPMF]
  have hnum : 0 < InformationTheory.realBinaryEntropyBits g / g :=
    div_pos (InformationTheory.realBinaryEntropyBits_pos hg0 hg1) hg0
  have hω₁_cast : (1 : ℝ) ≤ (ω₁ : ℝ) := Nat.one_le_cast.mpr hω₁
  have hcast : (ω₁ : ℝ) < (ω₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hden₁ : 0 < (ω₁ : ℝ) - 1 + 1 / g := by
    have : 0 < 1 / g := one_div_pos.mpr hg0
    linarith
  exact div_lt_div_of_pos_left hnum hden₁ (by linarith)

/-- For every waiting threshold $\omega \ge 1$, the wait-and-transmit timing rate is bounded above
by the zero-wait rate $H_b(g)$ (attained at $\omega = 1$). -/
theorem timingRate_waitAndTransmitPMF_le_realBinaryEntropyBits (ω : ℕ) (hω : 1 ≤ ω) (g : ℝ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (waitAndTransmitPMF ω hω g hg0 hg1).timingRate ≤
      InformationTheory.realBinaryEntropyBits g := by
  rw [timingRate_waitAndTransmitPMF]
  have hnum : 0 ≤ InformationTheory.realBinaryEntropyBits g / g :=
    div_nonneg (InformationTheory.realBinaryEntropyBits_nonneg hg0.le hg1) hg0.le
  have hω_cast : (1 : ℝ) ≤ (ω : ℝ) := Nat.one_le_cast.mpr hω
  have hinv_pos : 0 < 1 / g := one_div_pos.mpr hg0
  have hle : (InformationTheory.realBinaryEntropyBits g / g) / ((ω : ℝ) - 1 + 1 / g) ≤
      (InformationTheory.realBinaryEntropyBits g / g) / (1 / g) :=
    div_le_div_of_nonneg_left hnum hinv_pos (by linarith)
  have heq : (InformationTheory.realBinaryEntropyBits g / g) / (1 / g) =
      InformationTheory.realBinaryEntropyBits g := by
    have hg_ne : g ≠ 0 := hg0.ne'
    field_simp
  exact hle.trans_eq heq

end WaitAndTransmitPolicy

/-! ### 2. Zero-Wait Policy ($\omega = 1$, Section III-D, Eq. (16)) -/

section ZeroWaitPolicy

/-- Zero-wait transmission policy distribution (Section III-D, lines 213–218): specialization of
`waitAndTransmitPMF` to $\omega = 1$ (no waiting slot after an update), i.e., the standard geometric
distribution $p(v) = g (1 - g)^{v - 1}$ for $v \ge 1$. -/
def zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) : InterUpdatePMF :=
  waitAndTransmitPMF 1 le_rfl g hg0 hg1

/-- Definitional unfolding of `zeroWaitPMF`. -/
lemma zeroWaitPMF_def (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    zeroWaitPMF g hg0 hg1 = waitAndTransmitPMF 1 le_rfl g hg0 hg1 := by rfl

/-- Expected inter-update duration under the zero-wait policy (Section III-D, line 218):
$\mathbb{E}[V] = \frac{1}{g}$. -/
@[simp, grind =] theorem firstMoment_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).firstMoment = 1 / g := by
  simp [zeroWaitPMF_def]

/-- Average peak Age of Information under the zero-wait policy:
$A_p = \mathbb{E}[V] = \frac{1}{g}$. -/
@[simp, grind =] theorem peakAoI_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).peakAoI = 1 / g := by
  simp [zeroWaitPMF_def]

/-- Second moment of the inter-update duration under the zero-wait policy
(Section III-D, line 218):
$\mathbb{E}[V^2] = \frac{2 - g}{g^2}$. -/
@[simp, grind =] theorem secondMoment_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).secondMoment = (2 - g) / g ^ 2 := by
  simp [zeroWaitPMF_def]

/-- Average Age of Information under the zero-wait policy:
$A_a = \frac{\mathbb{E}[V^2]}{2\mathbb{E}[V]} = \frac{2 - g}{2g}$. -/
@[simp, grind =] theorem avgAoI_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).avgAoI = (2 - g) / (2 * g) := by
  rw [avgAoI_def, secondMoment_zeroWaitPMF, firstMoment_zeroWaitPMF]
  have hg_ne : g ≠ 0 := hg0.ne'
  field_simp

/-- Discrete Shannon entropy $H(V) = \frac{H_b(g)}{g}$ in bits of the zero-wait policy. -/
@[simp, grind =] theorem entropyBits_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).entropyBits = InformationTheory.realBinaryEntropyBits g / g := by
  simp [zeroWaitPMF_def]

/-- Achieved timing channel information rate under the zero-wait policy
(Section III-D, Eq. (16)):
$R = \frac{H(V)}{\mathbb{E}[V]} = H_b(g)$. -/
@[simp, grind =] theorem timingRate_zeroWaitPMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (zeroWaitPMF g hg0 hg1).timingRate = InformationTheory.realBinaryEntropyBits g := by
  rw [timingRate_def, entropyBits_zeroWaitPMF, firstMoment_zeroWaitPMF]
  have hg_ne : g ≠ 0 := hg0.ne'
  field_simp

/-- Translation of the linearized average AoI constraint $\mathbb{E}[V^2] \le 2 c_a \mathbb{E}[V]$
under the zero-wait policy into the lower bound $\frac{2}{1 + 2 c_a} \le g$
(Section III-D, Eq. (16) and line 218). -/
theorem zeroWait_secondMoment_le_iff {g c_a : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hca : 0 < c_a) :
    (zeroWaitPMF g hg0 hg1).secondMoment ≤ 2 * c_a * (zeroWaitPMF g hg0 hg1).firstMoment ↔
      2 / (1 + 2 * c_a) ≤ g := by
  rw [secondMoment_zeroWaitPMF, firstMoment_zeroWaitPMF]
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg0
  have hden : 0 < 1 + 2 * c_a := by linarith
  rw [show 2 * c_a * (1 / g) = (2 * c_a * g) / g ^ 2 by
    have hg_ne : g ≠ 0 := hg0.ne'; field_simp,
    div_le_div_iff_of_pos_right hg2, div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Translation of the average AoI constraint $A_a \le c_a$ under the zero-wait policy into the
lower bound $\frac{2}{1 + 2 c_a} \le g$ (Section III-D, line 218). -/
theorem zeroWait_avgAoI_le_iff {g c_a : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hca : 0 < c_a) :
    (zeroWaitPMF g hg0 hg1).avgAoI ≤ c_a ↔ 2 / (1 + 2 * c_a) ≤ g := by
  rw [(zeroWaitPMF g hg0 hg1).avgAoI_le_iff c_a, zeroWait_secondMoment_le_iff hg0 hg1 hca]

/-- Translation of the energy causality and peak AoI constraints
$\frac{1}{q} \le \mathbb{E}[V] \le c_p$ under the zero-wait policy into
$\frac{1}{c_p} \le g \le q$ (Section III-D, Eq. (16) and line 218). -/
theorem zeroWait_peak_and_causal_iff {g c_p q : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hq0 : 0 < q) (hcp : 0 < c_p) :
    1 / q ≤ (zeroWaitPMF g hg0 hg1).firstMoment ∧ (zeroWaitPMF g hg0 hg1).firstMoment ≤ c_p ↔
      1 / c_p ≤ g ∧ g ≤ q := by
  rw [firstMoment_zeroWaitPMF, one_div_le_one_div hq0 hg0, one_div_le hg0 hcp, and_comm]

/-- Feasible set of transmission probabilities $g \in (0, 1]$ for the zero-wait optimization
problem (Section III-D, Eq. (16)):
$c_p > 0$, $c_a > 0$, $\frac{1}{c_p} \le g \le q$, and $\frac{2}{1 + 2 c_a} \le g$. -/
def zeroWaitFeasibleG (c_p c_a q : ℝ) : Set ℝ :=
  {g | 0 < g ∧ g ≤ 1 ∧ 0 < c_p ∧ 0 < c_a ∧ 1 / c_p ≤ g ∧ g ≤ q ∧ 2 / (1 + 2 * c_a) ≤ g}

/-- Definitional unfolding of `zeroWaitFeasibleG`. -/
lemma zeroWaitFeasibleG_def (c_p c_a q : ℝ) :
    zeroWaitFeasibleG c_p c_a q =
      {g | 0 < g ∧ g ≤ 1 ∧ 0 < c_p ∧ 0 < c_a ∧ 1 / c_p ≤ g ∧ g ≤ q ∧ 2 / (1 + 2 * c_a) ≤ g} := by
  rfl

@[simp, grind =] theorem mem_zeroWaitFeasibleG_iff {c_p c_a q g : ℝ} :
    g ∈ zeroWaitFeasibleG c_p c_a q ↔
      0 < g ∧ g ≤ 1 ∧ 0 < c_p ∧ 0 < c_a ∧ 1 / c_p ≤ g ∧ g ≤ q ∧ 2 / (1 + 2 * c_a) ≤ g := by
  rfl

/-- Best achievable timing channel rate under the zero-wait policy subject to peak AoI constraint
$c_p$, average AoI constraint $c_a$, and energy arrival rate $q$ (Section III-D, Eq. (16)):
$\sup \{H_b(g) \mid g \in \text{zeroWaitFeasibleG}(c_p, c_a, q)\}$. -/
def zeroWaitOptimalRate (c_p c_a q : ℝ) : ℝ :=
  sSup (InformationTheory.realBinaryEntropyBits '' zeroWaitFeasibleG c_p c_a q)

/-- Definitional unfolding of `zeroWaitOptimalRate`. -/
lemma zeroWaitOptimalRate_def (c_p c_a q : ℝ) :
    zeroWaitOptimalRate c_p c_a q =
      sSup (InformationTheory.realBinaryEntropyBits '' zeroWaitFeasibleG c_p c_a q) := by rfl

/-- The image of `zeroWaitFeasibleG` under `InformationTheory.realBinaryEntropyBits` is bounded
above by $1$. -/
theorem bddAbove_image_zeroWaitFeasibleG (c_p c_a q : ℝ) :
    BddAbove (InformationTheory.realBinaryEntropyBits '' zeroWaitFeasibleG c_p c_a q) :=
  ⟨1, by rintro _ ⟨g, -, rfl⟩; exact InformationTheory.realBinaryEntropyBits_le_one g⟩

/-- The optimal zero-wait information rate is nonnegative. -/
theorem zeroWaitOptimalRate_nonneg (c_p c_a q : ℝ) :
    0 ≤ zeroWaitOptimalRate c_p c_a q := by
  rw [zeroWaitOptimalRate_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨g, hg, rfl⟩
  exact InformationTheory.realBinaryEntropyBits_nonneg hg.1.le hg.2.1

/-- The optimal zero-wait information rate is at most $1$ bit per channel use. -/
theorem zeroWaitOptimalRate_le_one (c_p c_a q : ℝ) :
    zeroWaitOptimalRate c_p c_a q ≤ 1 := by
  rw [zeroWaitOptimalRate_def]
  exact Real.sSup_le
    (by rintro _ ⟨g, -, rfl⟩; exact InformationTheory.realBinaryEntropyBits_le_one g) zero_le_one

/-- Equivalence between membership in `zeroWaitFeasibleG c_p c_a q` and satisfaction of the
energy causality constraint $\frac{1}{q} \le \mathbb{E}[V]$, peak AoI constraint
$\mathbb{E}[V] \le c_p$, and average AoI constraint $A_a \le c_a$ by `zeroWaitPMF g`
(Section III-D, Eq. (16) and line 218). -/
theorem mem_zeroWaitFeasibleG_iff_constraints {c_p c_a q g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hq0 : 0 < q) (hcp : 0 < c_p) (hca : 0 < c_a) :
    g ∈ zeroWaitFeasibleG c_p c_a q ↔
      (1 / q ≤ (zeroWaitPMF g hg0 hg1).firstMoment ∧ (zeroWaitPMF g hg0 hg1).firstMoment ≤ c_p) ∧
        (zeroWaitPMF g hg0 hg1).avgAoI ≤ c_a := by
  rw [mem_zeroWaitFeasibleG_iff, zeroWait_peak_and_causal_iff hg0 hg1 hq0 hcp,
    zeroWait_avgAoI_le_iff hg0 hg1 hca]
  exact ⟨fun ⟨_, _, _, _, h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨hg0, hg1, hcp, hca, h1, h2, h3⟩⟩

/-- Characterization of feasibility of the zero-wait optimization problem (Section III-D, Eq. (16)):
for $q \in (0, 1]$, a feasible transmission probability $g$ exists if and only if
$c_p > 0$, $c_a > 0$, $\frac{1}{c_p} \le q$, and $\frac{2}{1 + 2 c_a} \le q$. -/
theorem zeroWaitFeasibleG_nonempty_iff {c_p c_a q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (zeroWaitFeasibleG c_p c_a q).Nonempty ↔
      0 < c_p ∧ 0 < c_a ∧ 1 / c_p ≤ q ∧ 2 / (1 + 2 * c_a) ≤ q := by
  refine ⟨?_, fun ⟨hcp0, hca0, hcpq, hcaq⟩ ↦ ⟨q, hq0, hq1, hcp0, hca0, hcpq, le_rfl, hcaq⟩⟩
  rintro ⟨g, -, -, hcp0, hca0, h1, h2, h3⟩
  exact ⟨hcp0, hca0, h1.trans h2, h3.trans h2⟩

/-- In the low-energy regime $q \le \frac{1}{2}$, whenever the peak and average AoI constraints are
feasible for the zero-wait policy ($c_p > 0$, $c_a > 0$, $\frac{1}{c_p} \le q$, and
$\frac{2}{1 + 2 c_a} \le q$), the optimal zero-wait rate is attained at $g = q$ and equals
$H_b(q)$ (Section III-D, Eq. (16) and Section V, line 253). -/
theorem zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp0 : 0 < c_p) (hca0 : 0 < c_a)
    (hcp : 1 / c_p ≤ q) (hca : 2 / (1 + 2 * c_a) ≤ q) :
    zeroWaitOptimalRate c_p c_a q = InformationTheory.realBinaryEntropyBits q := by
  rw [zeroWaitOptimalRate_def]
  have hq_mem : q ∈ zeroWaitFeasibleG c_p c_a q :=
    ⟨hq0, hqhalf.trans (by norm_num), hcp0, hca0, hcp, le_rfl, hca⟩
  refine le_antisymm ?_ (le_csSup (bddAbove_image_zeroWaitFeasibleG c_p c_a q) ⟨q, hq_mem, rfl⟩)
  refine csSup_le ⟨InformationTheory.realBinaryEntropyBits q, q, hq_mem, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
    ⟨hg.1.le, hg.2.2.2.2.2.1.trans hqhalf⟩ ⟨hq0.le, hqhalf⟩ hg.2.2.2.2.2.1

end ZeroWaitPolicy

end Papers.arxiv_2202_11682
end
end
