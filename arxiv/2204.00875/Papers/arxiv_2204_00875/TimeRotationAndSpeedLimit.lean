module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v2),
   https://arxiv.org/abs/2204.00875v2, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_00875.InvolutionTheorem

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Application IV: Time Rotation and Thermodynamic Speed Limit (Eqs. (29)–(31))

This module formalizes Application IV (Eqs. (29)–(31)) of Domingos S. P. Salazar,
*Lower bound for entropy production rate in stochastic systems far from equilibrium*
(`arXiv:2204.00875v2`, `paper.tex`, lines 269–286):

* Demon-rotated distribution $Q(s) = p P(s) + (1 - p) P(m(s))$ (`timeRotatedPMF`, Eq. (29)).
* Total-variation scaling $\Delta(Q, Q') = |2p - 1| \Delta(P, P')$ (`tvDistHalf_timeRotatedPMF`).
* KL contraction and lower-bound chain $D(P \mid P') \ge D(Q \mid Q') \ge B(|2p - 1| \Delta(P, P'))$
  (Eq. (30)), equilibrium mimicry at $p = 1/2$, and inverse-bound recovery for $|2p - 1| > 0$.
* Multi-distribution Jensen inequality
  $\sum_i q_i D(P_i \mid P_i') \ge \tau B(\bar{w}) = 2 (\sum_i q_i w_i) \tanh^{-1}(\bar{w})$
  (Eq. (31)) and the inverted thermodynamic speed limit lower bound on $\tau$.

## Main declarations

* `Papers.arxiv_2204_00875.timeRotatedPMF`,
  `Papers.arxiv_2204_00875.tvDistHalf_timeRotatedPMF`,
  `Papers.arxiv_2204_00875.klDiv_timeRotatedPMF_le`,
  `Papers.arxiv_2204_00875.time_rotation_klDiv_chain`,
  `Papers.arxiv_2204_00875.time_rotation_klDiv_chain_toReal`,
  `Papers.arxiv_2204_00875.timeRotatedPMF_half_equilibrium`,
  `Papers.arxiv_2204_00875.time_rotation_tvDistHalf_le_involutionKLBoundInv`: Eqs. (29)–(30).
* `Papers.arxiv_2204_00875.weighted_involution_speed_limit_bound`,
  `Papers.arxiv_2204_00875.speed_limit_tau_ge_div_involutionKLBoundInv`,
  `Papers.arxiv_2204_00875.speed_limit_tau_lower_bound`: Eq. (31) and $\tau$ speed limit.
* `Papers.arxiv_2204_00875.exists_timeRotation_fin2_witness`,
  `Papers.arxiv_2204_00875.exists_speedLimit_fin2_witness`: explicit non-degenerate witnesses.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v2`, lines 269–286):
* Eqs. (29)–(30): `timeRotatedPMF`, `tvDistHalf_timeRotatedPMF`, `klDiv_timeRotatedPMF_le`,
  `time_rotation_klDiv_chain`, `time_rotation_klDiv_chain_toReal`,
  `timeRotatedPMF_half_equilibrium`, `time_rotation_tvDistHalf_le_involutionKLBoundInv`.
* Eq. (31): `weighted_involution_speed_limit_bound`, `speed_limit_tau_ge_div_involutionKLBoundInv`,
  `speed_limit_tau_lower_bound`.

## Formalization Notes

In `paper.tex:283`, Eq. (31) prints a typographical index `w_i` inside
`\tanh^{-1}(\sum_j (q_j/\tau) w_i)` for the dummy summation variable `w_j`
(`\bar{w} = \sum_j (q_j / \tau) w_j`). `weighted_involution_speed_limit_bound` formalizes the exact
Jensen-convexity statement with `\sum_j (q_j / \tau) w_j`.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

/-! ### Application IV: Time Rotation and Thermodynamic Speed Limit (Eqs. (29)–(31)) -/

section TimeRotationAndSpeedLimit

private lemma timeRotatedPMF_hasSum {S : Type*} (P : PMF S) (m : S → S)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    HasSum (fun s : S ↦ ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * (P.map m) s) 1 := by
  have hsum : ∑' s : S,
      (ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * (P.map m) s) = 1 := by
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      P.tsum_coe, (P.map m).tsum_coe, mul_one, mul_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
  exact hsum ▸ CompleteLattice.summable.hasSum

/-- Demon-rotated distribution $Q(s) = p P(s) + (1 - p) P(m(s))$ formed by mixing forward
($p$) and backward ($1 - p$) dynamics (Eq. (29)). -/
noncomputable def timeRotatedPMF {S : Type*} (P : PMF S) (m : S → S)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : PMF S :=
  ⟨fun s ↦ ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * (P.map m) s,
    timeRotatedPMF_hasSum P m p hp⟩

/-- Definitional unfolding of `timeRotatedPMF`. -/
theorem timeRotatedPMF_def {S : Type*} (P : PMF S) (m : S → S)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (s : S) :
    timeRotatedPMF P m p hp s =
      ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * (P.map m) s := by rfl

/-- Pointwise mass formula for `timeRotatedPMF`. -/
@[simp]
theorem timeRotatedPMF_apply {S : Type*} (P : PMF S) (m : S → S)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (s : S) :
    timeRotatedPMF P m p hp s =
      ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * (P.map m) s := by rfl

/-- Pointwise mass formula for `timeRotatedPMF` when `m` is an involution (Eq. (29)):
`Q(s) = p * P(s) + (1 - p) * P(m(s))`. -/
theorem timeRotatedPMF_involutive_apply {S : Type*} (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (s : S) :
    timeRotatedPMF P m p hp s =
      ENNReal.ofReal p * P s + ENNReal.ofReal (1 - p) * P (m s) := by
  rw [timeRotatedPMF_apply, pmf_map_involutive_apply P hm s]

/-- Measure decomposition of `timeRotatedPMF` as a convex combination of `P.toMeasure`
and `(P.map m).toMeasure`. -/
theorem timeRotatedPMF_toMeasure {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) (m : S → S) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (timeRotatedPMF P m p hp).toMeasure =
      ENNReal.ofReal p • P.toMeasure + ENNReal.ofReal (1 - p) • (P.map m).toMeasure := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul,
    PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), timeRotatedPMF_apply]

/-- Applying an involution `m` to `timeRotatedPMF P m p hp` swaps `p` and `1 - p`
(`paper.tex:279`). -/
theorem timeRotatedPMF_map_involutive {S : Type*} (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (timeRotatedPMF P m p hp).map m =
      timeRotatedPMF P m (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩ := by
  ext s
  rw [pmf_map_involutive_apply _ hm s, timeRotatedPMF_involutive_apply P hm p hp (m s),
    timeRotatedPMF_involutive_apply P hm (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩ s,
    hm s, sub_sub_cancel, add_comm]

/-- **Total-variation scaling under time rotation (`paper.tex:279`)**:
$\Delta(Q, Q') = |2p - 1| \Delta(P, P')$. -/
theorem tvDistHalf_timeRotatedPMF {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tvDistHalf (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure =
      |2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure := by
  rw [tvDistHalf_pmf_eq_half_tsum, tvDistHalf_pmf_eq_half_tsum]
  have hterm (s : S) :
      |((timeRotatedPMF P m p hp) s).toReal - (((timeRotatedPMF P m p hp).map m) s).toReal| =
        |2 * p - 1| * |(P s).toReal - ((P.map m) s).toReal| := by
    rw [pmf_map_involutive_apply _ hm s, timeRotatedPMF_involutive_apply P hm p hp s,
      timeRotatedPMF_involutive_apply P hm p hp (m s), hm s, pmf_map_involutive_apply P hm s]
    simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
    rw [show p * (P s).toReal + (1 - p) * (P (m s)).toReal -
        (p * (P (m s)).toReal + (1 - p) * (P s).toReal) =
        (2 * p - 1) * ((P s).toReal - (P (m s)).toReal) by ring, abs_mul]
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Symmetry of `klDiv` under an involutive pushforward: $D(P' \mid P) = D(P \mid P')$. -/
theorem klDiv_pmf_map_involutive_comm {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m) :
    klDiv (P.map m).toMeasure P.toMeasure = klDiv P.toMeasure (P.map m).toMeasure := by
  have hm_meas : Measurable m := measurable_of_countable_top m
  have hinv : (P.map m).map m = P := by
    ext s; simp [pmf_map_involutive_apply _ hm, hm s]
  have h1 : klDiv (P.map m).toMeasure P.toMeasure ≤ klDiv P.toMeasure (P.map m).toMeasure := by
    calc klDiv (P.map m).toMeasure P.toMeasure
        = klDiv (P.toMeasure.map m) ((P.map m).toMeasure.map m) := by
          rw [PMF.toMeasure_map m P hm_meas, PMF.toMeasure_map m (P.map m) hm_meas, hinv]
      _ ≤ klDiv P.toMeasure (P.map m).toMeasure := klDiv_map_le _ _ hm_meas
  have h2 : klDiv P.toMeasure (P.map m).toMeasure ≤ klDiv (P.map m).toMeasure P.toMeasure := by
    calc klDiv P.toMeasure (P.map m).toMeasure
        = klDiv ((P.map m).toMeasure.map m) (P.toMeasure.map m) := by
          rw [PMF.toMeasure_map m P hm_meas, PMF.toMeasure_map m (P.map m) hm_meas, hinv]
      _ ≤ klDiv (P.map m).toMeasure P.toMeasure := klDiv_map_le _ _ hm_meas
  exact le_antisymm h1 h2

/-- **Relative-entropy contraction under time rotation (Eq. (30), upper inequality)**:
$D(Q \mid Q') \le D(P \mid P')$. -/
theorem klDiv_timeRotatedPMF_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    klDiv (timeRotatedPMF P m p hp).toMeasure ((timeRotatedPMF P m p hp).map m).toMeasure ≤
      klDiv P.toMeasure (P.map m).toMeasure := by
  let a : NNReal := ⟨p, hp.1⟩
  let b : NNReal := ⟨1 - p, sub_nonneg.mpr hp.2⟩
  have hab : a + b = 1 := Subtype.ext (add_sub_cancel p 1)
  have ha_coe : ENNReal.ofReal p = (a : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hp.1
  have hb_coe : ENNReal.ofReal (1 - p) = (b : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp.2)
  have hQ : (timeRotatedPMF P m p hp).toMeasure =
      (a : ℝ≥0∞) • P.toMeasure + (b : ℝ≥0∞) • (P.map m).toMeasure := by
    rw [timeRotatedPMF_toMeasure P m p hp, ha_coe, hb_coe]
  have hQm : ((timeRotatedPMF P m p hp).map m).toMeasure =
      (a : ℝ≥0∞) • (P.map m).toMeasure + (b : ℝ≥0∞) • P.toMeasure := by
    rw [timeRotatedPMF_map_involutive P hm p hp,
      timeRotatedPMF_toMeasure P m (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩,
      sub_sub_cancel, ha_coe, hb_coe, add_comm]
  rw [hQ, hQm]
  calc klDiv ((a : ℝ≥0∞) • P.toMeasure + (b : ℝ≥0∞) • (P.map m).toMeasure)
          ((a : ℝ≥0∞) • (P.map m).toMeasure + (b : ℝ≥0∞) • P.toMeasure)
      ≤ a * klDiv P.toMeasure (P.map m).toMeasure +
          b * klDiv (P.map m).toMeasure P.toMeasure :=
        klDiv_smul_add_smul_le_add hab
    _ = ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * klDiv P.toMeasure (P.map m).toMeasure := by
        rw [klDiv_pmf_map_involutive_comm P hm]; ring
    _ = klDiv P.toMeasure (P.map m).toMeasure := by
        rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- **Time-rotation KL–TV chain (Eq. (30), unconditional `ℝ≥0∞` form)**:
$B(|2p - 1| \Delta(P, P')) \le D(Q \mid Q') \le D(P \mid P')$. -/
theorem time_rotation_klDiv_chain {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    eInvolutionKLBound (|2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
      klDiv (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure ∧
    klDiv (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure ≤
      klDiv P.toMeasure (P.map m).toMeasure := by
  refine ⟨?_, klDiv_timeRotatedPMF_le P hm p hp⟩
  rw [← tvDistHalf_timeRotatedPMF P hm p hp]
  exact eInvolutionKLBound_tvDistHalf_le_klDiv_pmf (timeRotatedPMF P m p hp) hm

/-- **Time-rotation KL–TV chain (Eq. (30), finite real form)**:
$B(|2p - 1| \Delta(P, P')) \le D(Q \mid Q') \le D(P \mid P')$. -/
theorem time_rotation_klDiv_chain_toReal {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    involutionKLBound (|2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
      (klDiv (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure).toReal ∧
    (klDiv (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure).toReal ≤
      (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
  have hQ_fin : klDiv (timeRotatedPMF P m p hp).toMeasure
      ((timeRotatedPMF P m p hp).map m).toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top hfin (klDiv_timeRotatedPMF_le P hm p hp)
  refine ⟨?_, (ENNReal.toReal_le_toReal hQ_fin hfin).mpr (klDiv_timeRotatedPMF_le P hm p hp)⟩
  rw [← tvDistHalf_timeRotatedPMF P hm p hp]
  exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (timeRotatedPMF P m p hp) hm hQ_fin

/-- **Equilibrium mimicry at `p = 1 / 2` (`paper.tex:279`)**:
for a fair demon coin, `Q.map m = Q` and `klDiv Q (Q.map m) = 0`. -/
theorem timeRotatedPMF_half_equilibrium {S : Type*} [MeasurableSpace S] (P : PMF S)
    {m : S → S} (hm : Function.Involutive m) :
    let hp : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    (timeRotatedPMF P m (1 / 2) hp).map m = timeRotatedPMF P m (1 / 2) hp ∧
    klDiv (timeRotatedPMF P m (1 / 2) hp).toMeasure
      ((timeRotatedPMF P m (1 / 2) hp).map m).toMeasure = 0 := by
  intro hp
  have hmap : (timeRotatedPMF P m (1 / 2) hp).map m = timeRotatedPMF P m (1 / 2) hp := by
    rw [timeRotatedPMF_map_involutive P hm]
    ext s
    simp only [timeRotatedPMF_apply]
    norm_num
  refine ⟨hmap, ?_⟩
  rw [hmap, klDiv_self]

/-- **Inverse-bound recovery under biased time rotation (`paper.tex:279`)**:
when `|2 * p - 1| > 0`, $\Delta(P, P') \le B^{-1}(D(Q \mid Q')) / |2p - 1|$. -/
theorem time_rotation_tvDistHalf_le_involutionKLBoundInv {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) (hp_ne : 2 * p - 1 ≠ 0) :
    tvDistHalf P.toMeasure (P.map m).toMeasure ≤
      involutionKLBoundInv ((klDiv (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure).toReal) / |2 * p - 1| := by
  let Q := timeRotatedPMF P m p hp
  have hQ_fin : klDiv Q.toMeasure (Q.map m).toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top hfin (klDiv_timeRotatedPMF_le P hm p hp)
  have hQ_ac : ∀ s : S, Q s = 0 → Q (m s) = 0 := by
    obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hQ_fin
    intro s hs
    exact (pmf_toMeasure_ac_iff Q (Q.map m)).mp hac (m s) (by
      rw [pmf_map_involutive_apply Q hm, hm s]; exact hs)
  have htv_lt : |2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure < 1 := by
    rw [← tvDistHalf_timeRotatedPMF P hm p hp]
    exact tvDistHalf_lt_one_of_ac Q hm hQ_ac
  have htv_nn : 0 ≤ |2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure :=
    mul_nonneg (abs_nonneg _) (tvDistHalf_nonneg _ _)
  have hle : |2 * p - 1| * tvDistHalf P.toMeasure (P.map m).toMeasure ≤
      involutionKLBoundInv ((klDiv Q.toMeasure (Q.map m).toMeasure).toReal) :=
    (le_involutionKLBoundInv_iff ⟨htv_nn, htv_lt⟩ ENNReal.toReal_nonneg).mpr
      (time_rotation_klDiv_chain_toReal P hm p hp hfin).1
  rw [le_div_iff₀ (abs_pos.mpr hp_ne), mul_comm]
  exact hle

/-- Algebraic identity equating $\tau B(\bar{w})$ with the right-hand side
$2 (\sum_i q_i w_i) \tanh^{-1}(\sum_j (q_j / \tau) w_j)$ of Eq. (31). -/
theorem tau_mul_involutionKLBound_weighted_eq {ι : Type*} [Fintype ι]
    (q w : ι → ℝ) {τ : ℝ} (hτ_ne : τ ≠ 0) :
    τ * involutionKLBound (∑ j : ι, (q j / τ) * w j) =
      2 * (∑ i : ι, q i * w i) * Real.artanh (∑ j : ι, (q j / τ) * w j) := by
  have hsum_eq : ∑ j : ι, (q j / τ) * w j = (∑ i : ι, q i * w i) / τ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [involutionKLBound_def, hsum_eq]
  field_simp [hτ_ne]

private lemma weighted_tvDistHalf_mem_Ico {ι S : Type*} [Fintype ι]
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {τ : ℝ} (hτ : ∑ i : ι, q i = τ) (hτ_pos : 0 < τ)
    (P : ι → PMF S) (m : ι → S → S) (hm : ∀ i, Function.Involutive (m i))
    (hfin : ∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞) :
    (∑ j : ι, (q j / τ) * tvDistHalf (P j).toMeasure ((P j).map (m j)).toMeasure) ∈
      Ico (0 : ℝ) 1 := by
  let w : ι → ℝ := fun i ↦ tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure
  have hw_lt : ∀ i : ι, w i < 1 := fun i ↦ by
    obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp (hfin i)
    refine tvDistHalf_lt_one_of_ac (P i) (hm i) fun s hs ↦ ?_
    exact (pmf_toMeasure_ac_iff (P i) ((P i).map (m i))).mp hac (m i s) (by
      rw [pmf_map_involutive_apply (P i) (hm i), hm i s]; exact hs)
  have hsum_norm : ∑ j : ι, q j / τ = 1 := by
    rw [← Finset.sum_div, hτ, div_self hτ_pos.ne']
  have hnonneg : 0 ≤ ∑ j : ι, (q j / τ) * w j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hq j) hτ_pos.le) (tvDistHalf_nonneg _ _)
  obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ Finset.univ, 0 < q i₀ := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : ι, q i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hq i)
    linarith
  have hlt_one : ∑ j : ι, (q j / τ) * w j < 1 := by
    calc ∑ j : ι, (q j / τ) * w j
        < ∑ j : ι, q j / τ := by
          refine Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_right
            (div_nonneg (hq j) hτ_pos.le) (hw_lt j).le) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          exact mul_lt_of_lt_one_right (div_pos hi₀ hτ_pos) (hw_lt i₀)
      _ = 1 := hsum_norm
  exact ⟨hnonneg, hlt_one⟩

/-- **Multi-distribution involution Jensen inequality (Eq. (31))**:
for weights $q_i \ge 0$ summing to $\tau > 0$ and involutive pairs $(P_i, m_i)$,
$\sum_i q_i D(P_i \mid P_i') \ge \tau B(\bar{w}) =
2 (\sum_i q_i w_i) \tanh^{-1}(\sum_j (q_j / \tau) w_j)$. -/
theorem weighted_involution_speed_limit_bound {ι S : Type*} [Fintype ι]
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {τ : ℝ} (hτ : ∑ i : ι, q i = τ) (hτ_pos : 0 < τ)
    (P : ι → PMF S) (m : ι → S → S) (hm : ∀ i, Function.Involutive (m i))
    (hfin : ∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞) :
    let w : ι → ℝ := fun i ↦ tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure
    τ * involutionKLBound (∑ j : ι, (q j / τ) * w j) ≤
      ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal ∧
    2 * (∑ i : ι, q i * w i) * Real.artanh (∑ j : ι, (q j / τ) * w j) ≤
      ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal := by
  intro w
  have hw_lt : ∀ i : ι, w i < 1 := fun i ↦ by
    obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp (hfin i)
    refine tvDistHalf_lt_one_of_ac (P i) (hm i) fun s hs ↦ ?_
    exact (pmf_toMeasure_ac_iff (P i) ((P i).map (m i))).mp hac (m i s) (by
      rw [pmf_map_involutive_apply (P i) (hm i), hm i s]; exact hs)
  have hsum_norm : ∑ j : ι, q j / τ = 1 := by
    rw [← Finset.sum_div, hτ, div_self hτ_pos.ne']
  have hjensen := convexOn_involutionKLBound_Ico.map_sum_le
    (t := Finset.univ) (w := fun j ↦ q j / τ) (p := w)
    (fun j _ ↦ div_nonneg (hq j) hτ_pos.le) hsum_norm
    (fun j _ ↦ ⟨tvDistHalf_nonneg _ _, hw_lt j⟩)
  simp only [smul_eq_mul] at hjensen
  have h1 : τ * involutionKLBound (∑ j : ι, (q j / τ) * w j) ≤
      ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal := by
    calc τ * involutionKLBound (∑ j : ι, (q j / τ) * w j)
        ≤ τ * ∑ j : ι, (q j / τ) * involutionKLBound (w j) :=
          mul_le_mul_of_nonneg_left hjensen hτ_pos.le
      _ = ∑ i : ι, q i * involutionKLBound (w i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hτ_pos.ne']
      _ ≤ ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hq i)
          exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (P i) (hm i) (hfin i)
  refine ⟨h1, ?_⟩
  rwa [tau_mul_involutionKLBound_weighted_eq q w hτ_pos.ne'] at h1

/-- **Inverted thermodynamic speed limit in terms of $B^{-1}$ (`paper.tex:285`)**:
$\tau \ge W_{\mathrm{tot}} / B^{-1}(D_{\mathrm{tot}} / \tau)$. -/
theorem speed_limit_tau_ge_div_involutionKLBoundInv {ι S : Type*} [Fintype ι]
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {τ : ℝ} (hτ : ∑ i : ι, q i = τ) (hτ_pos : 0 < τ)
    (P : ι → PMF S) (m : ι → S → S) (hm : ∀ i, Function.Involutive (m i))
    (hfin : ∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞)
    (hD_pos : 0 < ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal) :
    let w : ι → ℝ := fun i ↦ tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure
    let W_tot : ℝ := ∑ i : ι, q i * w i
    let D_tot : ℝ := ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal
    W_tot / involutionKLBoundInv (D_tot / τ) ≤ τ := by
  intro w W_tot D_tot
  have hwbar_mem := weighted_tvDistHalf_mem_Ico q hq hτ hτ_pos P m hm hfin
  have hwbar_eq : (∑ j : ι, (q j / τ) * w j) = W_tot / τ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hwbar_eq] at hwbar_mem
  have hbound := (weighted_involution_speed_limit_bound q hq hτ hτ_pos P m hm hfin).1
  rw [hwbar_eq] at hbound
  have hB_le : involutionKLBound (W_tot / τ) ≤ D_tot / τ := by
    rw [le_div_iff₀ hτ_pos, mul_comm]
    exact hbound
  have hD_div_pos : 0 < D_tot / τ := div_pos hD_pos hτ_pos
  have hW_le : W_tot / τ ≤ involutionKLBoundInv (D_tot / τ) :=
    (le_involutionKLBoundInv_iff hwbar_mem hD_div_pos.le).mpr hB_le
  have hBinv_pos : 0 < involutionKLBoundInv (D_tot / τ) := by
    rw [← involutionKLBoundInv_zero]
    exact strictMonoOn_involutionKLBoundInv le_rfl hD_div_pos.le hD_div_pos
  rw [div_le_iff₀ hτ_pos] at hW_le
  rw [div_le_iff₀ hBinv_pos]
  linarith

/-- **Explicit thermodynamic speed limit lower bound (`paper.tex:285`)**:
for $W_{\mathrm{tot}} = \sum_i q_i w_i > 0$ and
$D_{\mathrm{tot}} = \sum_i q_i D(P_i \mid P_i') > 0$,
$\tau \ge W_{\mathrm{tot}} / \tanh(D_{\mathrm{tot}} / (2 W_{\mathrm{tot}}))$. -/
theorem speed_limit_tau_lower_bound {ι S : Type*} [Fintype ι]
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {τ : ℝ} (hτ : ∑ i : ι, q i = τ) (hτ_pos : 0 < τ)
    (P : ι → PMF S) (m : ι → S → S) (hm : ∀ i, Function.Involutive (m i))
    (hfin : ∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞)
    (hW_pos : 0 < ∑ i : ι, q i * tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure)
    (hD_pos : 0 < ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal) :
    let w : ι → ℝ := fun i ↦ tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure
    let W_tot : ℝ := ∑ i : ι, q i * w i
    let D_tot : ℝ := ∑ i : ι, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal
    W_tot / Real.tanh (D_tot / (2 * W_tot)) ≤ τ := by
  intro w W_tot D_tot
  have hwbar_mem := weighted_tvDistHalf_mem_Ico q hq hτ hτ_pos P m hm hfin
  have hwbar_eq : (∑ j : ι, (q j / τ) * w j) = W_tot / τ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hwbar_eq] at hwbar_mem
  have hbound := (weighted_involution_speed_limit_bound q hq hτ hτ_pos P m hm hfin).2
  rw [hwbar_eq] at hbound
  have h2W_pos : 0 < 2 * W_tot := by linarith
  have hartanh_le : Real.artanh (W_tot / τ) ≤ D_tot / (2 * W_tot) := by
    rw [le_div_iff₀ h2W_pos, mul_comm]
    exact hbound
  have hW_div_Ioo : W_tot / τ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hwbar_mem.1], hwbar_mem.2⟩
  have htanh_le : W_tot / τ ≤ Real.tanh (D_tot / (2 * W_tot)) := by
    calc W_tot / τ = Real.tanh (Real.artanh (W_tot / τ)) := (Real.tanh_artanh hW_div_Ioo).symm
      _ ≤ Real.tanh (D_tot / (2 * W_tot)) := Real.tanh_strictMono.monotone hartanh_le
  have htanh_pos : 0 < Real.tanh (D_tot / (2 * W_tot)) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (div_pos hD_pos h2W_pos)
  rw [div_le_iff₀ hτ_pos] at htanh_le
  rw [div_le_iff₀ htanh_pos]
  linarith

end TimeRotationAndSpeedLimit

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

private noncomputable def fin2BiasedPMF (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : PMF (Fin 2) :=
  PMF.ofFintype ![ENNReal.ofReal p, ENNReal.ofReal (1 - p)] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one])

private def fin2Flip : Fin 2 → Fin 2 := ⇑(Equiv.swap (0 : Fin 2) 1)

private lemma fin2Flip_involutive : Function.Involutive fin2Flip := fun i ↦ by
  fin_cases i <;> decide

private lemma fin2BiasedPMF_tvDistHalf {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    tvDistHalf (fin2BiasedPMF p hp).toMeasure ((fin2BiasedPMF p hp).map fin2Flip).toMeasure =
      |2 * p - 1| := by
  rw [tvDistHalf_pmf_eq_half_sum, Fin.sum_univ_two]
  rw [pmf_map_involutive_apply _ fin2Flip_involutive 0,
    pmf_map_involutive_apply _ fin2Flip_involutive 1]
  have h0 : fin2Flip 0 = 1 := by decide
  have h1 : fin2Flip 1 = 0 := by decide
  rw [h0, h1]
  simp only [fin2BiasedPMF, PMF.ofFintype_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  rw [show p - (1 - p) = 2 * p - 1 by ring, show 1 - p - p = -(2 * p - 1) by ring, abs_neg]
  ring

private lemma fin2BiasedPMF_klDiv_ne_top {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    klDiv (fin2BiasedPMF p (Ioo_subset_Icc_self hp)).toMeasure
      ((fin2BiasedPMF p (Ioo_subset_Icc_self hp)).map fin2Flip).toMeasure ≠ ∞ := by
  set hp' := Ioo_subset_Icc_self hp
  refine klDiv_ne_top ((pmf_toMeasure_ac_iff (fin2BiasedPMF p hp')
    ((fin2BiasedPMF p hp').map fin2Flip)).mpr fun i hi ↦ ?_) Integrable.of_finite
  rw [pmf_map_involutive_apply _ fin2Flip_involutive] at hi
  fin_cases i
  · change fin2BiasedPMF p hp' (fin2Flip 0) = 0 at hi
    have h0 : fin2Flip 0 = 1 := by decide
    rw [h0, fin2BiasedPMF, PMF.ofFintype_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ENNReal.ofReal_eq_zero] at hi
    linarith [hp.2]
  · change fin2BiasedPMF p hp' (fin2Flip 1) = 0 at hi
    have h1 : fin2Flip 1 = 0 := by decide
    rw [h1, fin2BiasedPMF, PMF.ofFintype_apply, Matrix.cons_val_zero,
      ENNReal.ofReal_eq_zero] at hi
    linarith [hp.1]

/-- **Non-degenerate `Fin 2` time-rotation witness**: for `P = (3/4, 1/4)` under `fin2Flip`
and demon coin bias `p = 3/4`, `Δ(Q, Q') = 1/4` and `0 < B(1/4) ≤ D(Q ‖ Q') ≤ D(P ‖ P') < ∞`. -/
theorem exists_timeRotation_fin2_witness :
    ∃ (P : PMF (Fin 2)) (m : Fin 2 → Fin 2) (_hm : Function.Involutive m)
      (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1),
      tvDistHalf P.toMeasure (P.map m).toMeasure = 1 / 2 ∧
      tvDistHalf (timeRotatedPMF P m p hp).toMeasure
        ((timeRotatedPMF P m p hp).map m).toMeasure = 1 / 4 ∧
      0 < involutionKLBound (1 / 4) ∧
      involutionKLBound (1 / 4) ≤
        (klDiv (timeRotatedPMF P m p hp).toMeasure
          ((timeRotatedPMF P m p hp).map m).toMeasure).toReal ∧
      klDiv P.toMeasure (P.map m).toMeasure ≠ ∞ := by
  have hpP : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpQ : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hpP
  let P := fin2BiasedPMF (3 / 4) hpQ
  have htvP : tvDistHalf P.toMeasure (P.map fin2Flip).toMeasure = 1 / 2 := by
    dsimp only [P]
    rw [fin2BiasedPMF_tvDistHalf hpQ]
    norm_num
  refine ⟨P, fin2Flip, fin2Flip_involutive, 3 / 4, hpQ, htvP, ?_, ?_, ?_,
    fin2BiasedPMF_klDiv_ne_top hpP⟩
  · rw [tvDistHalf_timeRotatedPMF P fin2Flip_involutive (3 / 4) hpQ, htvP]
    norm_num
  · exact involutionKLBound_pos_of_mem_Ioo_ne_zero ⟨by norm_num, by norm_num⟩ (by norm_num)
  · have hchain := (time_rotation_klDiv_chain_toReal P fin2Flip_involutive (3 / 4) hpQ
      (fin2BiasedPMF_klDiv_ne_top hpP)).1
    rw [htvP, show |2 * (3 / 4 : ℝ) - 1| * (1 / 2) = 1 / 4 by norm_num] at hchain
    exact hchain

/-- **Non-degenerate `Fin 2` multi-distribution speed-limit witness**:
for two biased `Fin 2` processes `(3/4, 1/4)` and `(7/8, 1/8)` with weights `q = ![1, 1]` and
`τ = 2`, `0 < W_tot = 5/4`, `0 < D_tot`, and `W_tot / tanh(D_tot / (2 * W_tot)) ≤ 2`. -/
theorem exists_speedLimit_fin2_witness :
    ∃ (q : Fin 2 → ℝ) (P : Fin 2 → PMF (Fin 2)) (m : Fin 2 → Fin 2 → Fin 2),
      (∀ i, 0 ≤ q i) ∧ (∑ i : Fin 2, q i = 2) ∧ (∀ i, Function.Involutive (m i)) ∧
      (∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞) ∧
      0 < ∑ i : Fin 2, q i * tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure ∧
      0 < ∑ i : Fin 2, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal ∧
      (∑ i : Fin 2, q i * tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure) /
        Real.tanh ((∑ i : Fin 2, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal) /
          (2 * ∑ i : Fin 2, q i * tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure)) ≤ 2 := by
  have hp0 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp1 : (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let q : Fin 2 → ℝ := ![1, 1]
  let P : Fin 2 → PMF (Fin 2) :=
    ![fin2BiasedPMF (3 / 4) (Ioo_subset_Icc_self hp0),
      fin2BiasedPMF (7 / 8) (Ioo_subset_Icc_self hp1)]
  let m : Fin 2 → Fin 2 → Fin 2 := fun _ ↦ fin2Flip
  have hfin : ∀ i, klDiv (P i).toMeasure ((P i).map (m i)).toMeasure ≠ ∞ := fun i ↦ by
    fin_cases i
    · exact fin2BiasedPMF_klDiv_ne_top hp0
    · exact fin2BiasedPMF_klDiv_ne_top hp1
  have htv0 : tvDistHalf (P 0).toMeasure ((P 0).map (m 0)).toMeasure = 1 / 2 := by
    dsimp only [P, m, Matrix.cons_val_zero]
    rw [fin2BiasedPMF_tvDistHalf (Ioo_subset_Icc_self hp0)]
    norm_num
  have htv1 : tvDistHalf (P 1).toMeasure ((P 1).map (m 1)).toMeasure = 3 / 4 := by
    have hP1 : P 1 = fin2BiasedPMF (7 / 8) (Ioo_subset_Icc_self hp1) := rfl
    have hm1 : m 1 = fin2Flip := rfl
    rw [hP1, hm1, fin2BiasedPMF_tvDistHalf (Ioo_subset_Icc_self hp1)]
    norm_num
  have hW_pos : 0 < ∑ i : Fin 2, q i * tvDistHalf (P i).toMeasure ((P i).map (m i)).toMeasure := by
    rw [Fin.sum_univ_two, htv0, htv1]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hD0_ge : involutionKLBound (1 / 2) ≤
      (klDiv (P 0).toMeasure ((P 0).map (m 0)).toMeasure).toReal := by
    rw [← htv0]
    exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (P 0) fin2Flip_involutive (hfin 0)
  have hD_pos :
      0 < ∑ i : Fin 2, q i * (klDiv (P i).toMeasure ((P i).map (m i)).toMeasure).toReal := by
    rw [Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    have hB_pos : 0 < involutionKLBound (1 / 2) :=
      involutionKLBound_pos_of_mem_Ioo_ne_zero ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hD1_nn : 0 ≤ (klDiv (P 1).toMeasure ((P 1).map (m 1)).toMeasure).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq_sum : ∑ i : Fin 2, q i = 2 := by
    rw [Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨q, P, m, hq_nn, hq_sum, fun _ ↦ fin2Flip_involutive, hfin, hW_pos, hD_pos,
    speed_limit_tau_lower_bound q hq_nn hq_sum (by norm_num) P m (fun _ ↦ fin2Flip_involutive)
      hfin hW_pos hD_pos⟩

end Witnesses

end Papers.arxiv_2204_00875
