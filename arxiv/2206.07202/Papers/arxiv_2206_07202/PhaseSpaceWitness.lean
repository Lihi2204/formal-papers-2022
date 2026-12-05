module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.ComplexityRegimes

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Concrete 4D `PhaseSpace (Fin 2)` Joint Non-Vacuity Witness (`arXiv:2206.07202`)

Constructs a non-trivial state-dependent Markov chain family on 4D `PhaseSpace (Fin 2)` with an
unbounded degree-12 Lyapunov function `witLyapunov`, a non-Dirac bimodal target `witTarget` with
positive variance on `witTestObs`, distinct level invariant measures
`witLevelMeasure l ≠ witTarget`, discretization weight scaling
`witStepProb l = (1 / 4) * dyadicStep l ^ 9` yielding `β₁ = 9`, `β₂ = 3`, `ε = 1`
(so `1 < 2 * min β₁ (β₂ / 2) = 3`), and synchronous common-noise couplings,
simultaneously satisfying `(A1)`–`(A4)`, `AssumptionA5Cross`, and the end-to-end theorems
`prop_main_prop_diracInit`, `remark_time_avg_diracInit`,
`avgTimeAvgEstimator_mse_and_expected_cost_le` (`rate = 2`), and
`timeAvg_high_prob_finite_cost_and_variance` of Ruzayqat, Chada, and Jasra (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_07202.witPlus`, `Papers.arxiv_2206_07202.witMinus`,
  `Papers.arxiv_2206_07202.witOrth`, `Papers.arxiv_2206_07202.witLyapunov`,
  `Papers.arxiv_2206_07202.witTestObs`, `Papers.arxiv_2206_07202.witTarget`,
  `Papers.arxiv_2206_07202.witLevelMeasure`:
  4D support atoms, unbounded degree-12 Lyapunov function, bounded Lipschitz test observable,
  target measure, and level-$l$ invariant measures.
* `Papers.arxiv_2206_07202.witKernel`, `Papers.arxiv_2206_07202.witCoupledKernel`,
  `Papers.arxiv_2206_07202.witCrossInitKernel`, `Papers.arxiv_2206_07202.witFourCoupledKernel`,
  `Papers.arxiv_2206_07202.witBaseChainLaw`, `Papers.arxiv_2206_07202.witFourChainLaw`:
  state-dependent transition kernels, common-noise two-chain and four-chain couplings, and
  canonical Markov chain trajectory laws.
* `Papers.arxiv_2206_07202.exists_phaseSpace_fin2_joint_assumptions`:
  joint verification of `(A1)`–`(A4)` (`β₁ = 9`), `AssumptionA5Cross` (`β₂ = 3`, `ε = 1`),
  and all coupling, faithfulness, non-degeneracy, and unboundedness hypotheses.
* `Papers.arxiv_2206_07202.phaseSpace_fin2_witness_endToEnd`:
  simultaneous instantiation of `prop_main_prop_diracInit`, `remark_time_avg_diracInit`,
  `avgTimeAvgEstimator_mse_and_expected_cost_le` at `rate = 2`, and
  `timeAvg_high_prob_finite_cost_and_variance` on `PhaseSpace (Fin 2)`.

## Source correspondence

* `ub_under_damped_06_10.tex:533-635, 763-802` (Standing assumptions `(A1)`–`(A4)`, repaired
  `(A5)`, Proposition 3.1, Remark 3.1, and complexity regimes): Sections 1–2.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-- Local `MeasurableSpace` instance on `PhaseSpace ι` keeping `synthInstance` size small. -/
local instance instMeasurableSpacePhaseSpaceWit {ι : Type*} :
    MeasurableSpace (PhaseSpace ι) :=
  Prod.instMeasurableSpace

/-! ### 1. Atoms, Unbounded Lyapunov Function, and Test Observable on `PhaseSpace (Fin 2)` -/

section WitnessConstruction

private abbrev PS2 := PhaseSpace (Fin 2)
private abbrev TwoU := PS2 × PS2
private abbrev FourU := TwoU × TwoU
private abbrev FourSeq := ℕ → FourU

/-- Positive-mode support point $((1, 0), (0, 0))$ on `PhaseSpace (Fin 2)`. -/
noncomputable def witPlus : PhaseSpace (Fin 2) := (EuclideanSpace.single (0 : Fin 2) 1, 0)
/-- Negative-mode support point $((-1, 0), (0, 0))$ on `PhaseSpace (Fin 2)`. -/
noncomputable def witMinus : PhaseSpace (Fin 2) := (-EuclideanSpace.single (0 : Fin 2) 1, 0)
/-- Orthogonal-mode support point $((0, 1), (0, 0))$ on `PhaseSpace (Fin 2)`. -/
noncomputable def witOrth : PhaseSpace (Fin 2) := (EuclideanSpace.single (1 : Fin 2) 1, 0)

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

/-- Exact distance `dist witPlus witMinus = 2` on `PhaseSpace (Fin 2)`. -/
theorem dist_witPlus_witMinus : dist witPlus witMinus = 2 := by
  dsimp [witPlus, witMinus]; rw [Prod.dist_eq, dist_self, dist_eq_norm]
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      -EuclideanSpace.single (0 : Fin 2) 1‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp; norm_num
  have := norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
    -EuclideanSpace.single (0 : Fin 2) 1)
  rw [show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - -EuclideanSpace.single (0 : Fin 2) 1‖ = 2
    by nlinarith]; norm_num

private lemma dist_orth {u : PS2} (hu : u = witPlus ∨ u = witMinus) :
    1 ≤ dist u witOrth ∧ dist u witOrth ≤ 2 := by
  rw [Prod.dist_eq, dist_eq_norm]
  have hsq : ‖u.1 - witOrth.1‖ ^ 2 = 2 := by
    rcases hu with rfl | rfl <;> (rw [norm_sq_fin2]; simp [witPlus, witMinus, witOrth]; norm_num)
  have h0 : u.2 = witOrth.2 := by rcases hu with rfl | rfl <;> rfl
  rw [h0, dist_self, max_eq_left (norm_nonneg _)]
  exact ⟨by nlinarith [norm_nonneg (u.1 - witOrth.1)],
    by nlinarith [norm_nonneg (u.1 - witOrth.1)]⟩

/-- Pairwise distinctness of the three witness atoms `witPlus`, `witMinus`, `witOrth`. -/
theorem witAtoms_ne : witPlus ≠ witMinus ∧ witPlus ≠ witOrth ∧ witMinus ≠ witOrth :=
  ⟨fun h ↦ by have := dist_witPlus_witMinus; rw [h, dist_self] at this; norm_num at this,
   fun h ↦ by have := (dist_orth (Or.inl rfl)).1; rw [h, dist_self] at this; norm_num at this,
   fun h ↦ by have := (dist_orth (Or.inr rfl)).1; rw [h, dist_self] at this; norm_num at this⟩

/-- Finite support atom set `{witPlus, witMinus, witOrth}` on `PhaseSpace (Fin 2)`. -/
noncomputable def witAtomSet : Set (PhaseSpace (Fin 2)) := {witPlus, witMinus, witOrth}

private noncomputable def witAtomSet4 : Set FourU :=
  {z | z.1.1 ∈ witAtomSet ∧ z.1.2 ∈ witAtomSet ∧ z.2.1 ∈ witAtomSet ∧ z.2.2 ∈ witAtomSet}

/-- Measurability of `witAtomSet`. -/
theorem measurableSet_witAtomSet : MeasurableSet witAtomSet :=
  ((measurableSet_singleton _).insert _).insert _

private lemma measurableSet_witAtomSet4 : MeasurableSet witAtomSet4 :=
  (measurableSet_witAtomSet.preimage (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_witAtomSet.preimage (measurable_snd.comp measurable_fst)).inter
      ((measurableSet_witAtomSet.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_witAtomSet.preimage (measurable_snd.comp measurable_snd))))

/-- Uniform upper/lower separation bounds `dist a b ≤ 2` and `a ≠ b → 1 ≤ dist a b` on
`witAtomSet`. -/
theorem dist_bounds_of_mem_witAtomSet {a b : PhaseSpace (Fin 2)} (ha : a ∈ witAtomSet)
    (hb : b ∈ witAtomSet) : dist a b ≤ 2 ∧ (a ≠ b → 1 ≤ dist a b) := by
  have hpm := dist_witPlus_witMinus; have ho1 := dist_orth (Or.inl rfl)
  have ho2 := dist_orth (Or.inr rfl)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact ⟨by simp, fun h ↦ absurd rfl h⟩ | exact ⟨by linarith, fun _ ↦ by linarith⟩ |
      (rw [dist_comm]; exact ⟨by linarith, fun _ ↦ by linarith⟩)

/-- Unbounded degree-12 Lyapunov function $\mathscr{V}(x, v) = (1 + \|x\|^2 + \|v\|^2)^6$ on
`PhaseSpace (Fin 2)`. -/
noncomputable def witLyapunov (u : PhaseSpace (Fin 2)) : ℝ := (1 + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ^ 6

lemma witLyapunov_def (u : PhaseSpace (Fin 2)) :
    witLyapunov u = (1 + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ^ 6 := by rfl

/-- `witLyapunov` satisfies `IsLyapunovFun`. -/
theorem isLyapunovFun_witLyapunov : IsLyapunovFun witLyapunov :=
  isLyapunovFun_iff.mpr ⟨((continuous_const.add (continuous_fst.norm.pow 2)).add
    (continuous_snd.norm.pow 2)).pow 6 |>.measurable,
    fun u ↦ one_le_pow₀ (by linarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖])⟩

/-- `witLyapunov` is unbounded above on `PhaseSpace (Fin 2)`. -/
theorem witLyapunov_unbounded (R : ℝ) : ∃ u : PhaseSpace (Fin 2), R < witLyapunov u := by
  let c : ℝ := max R 0 + 1; refine ⟨(EuclideanSpace.single (0 : Fin 2) c, 0), ?_⟩
  have h1 : ‖EuclideanSpace.single (0 : Fin 2) c‖ ^ 2 = c ^ 2 := by rw [norm_sq_fin2]; simp
  have hpow := le_self_pow₀ (by linarith [sq_nonneg c] : 1 ≤ 1 + c ^ 2) (by omega : 6 ≠ 0)
  rw [witLyapunov_def]; dsimp only; rw [h1, norm_zero, zero_pow two_ne_zero, add_zero]
  exact lt_of_le_of_lt (le_max_left R 0) ((lt_add_one _).trans
    ((by nlinarith [sq_nonneg (c - 1)] : c < 1 + c ^ 2).trans_le hpow))

private lemma witLyapunov_atoms :
    witLyapunov witPlus = 64 ∧ witLyapunov witMinus = 64 ∧ witLyapunov witOrth = 64 := by
  have hn : ∀ i : Fin 2, ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 :=
    fun i ↦ by fin_cases i <;> (rw [norm_sq_fin2]; simp)
  simp only [witLyapunov_def, witPlus, witMinus, witOrth, norm_neg, norm_zero,
    zero_pow two_ne_zero, add_zero, hn 0, hn 1]; norm_num

private lemma memLyapunovWeighted_dist_witLyapunov :
    MemLyapunovWeighted (tensorLyapunov witLyapunov)
      (fun p : TwoU ↦ dist p.1 p.2 ^ (4 * (2 + (1 : ℝ)))) := by
  refine memLyapunovWeighted_iff.mpr
    ⟨(continuous_dist.measurable.pow_const _), 4096, by norm_num, fun p ↦ ?_⟩
  rw [show (4 * (2 + (1 : ℝ))) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg dist_nonneg 12)]
  let A : ℝ := 1 + ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2; let B : ℝ := 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2
  have hA1 : 1 ≤ A := by linarith [sq_nonneg ‖p.1.1‖, sq_nonneg ‖p.1.2‖]
  have hB1 : 1 ≤ B := by linarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖]
  have hcomp : ∀ u v : EuclideanSpace ℝ (Fin 2), dist u v ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    fun u v ↦ by
      rw [dist_eq_norm]; have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hd2 : dist p.1 p.2 ^ 2 ≤ 4 * A * B := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ A) hB1
    have := le_mul_of_one_le_left (by positivity : 0 ≤ B) hA1
    rw [Prod.dist_eq]; rcases le_total (dist p.1.1 p.2.1) (dist p.1.2 p.2.2) with h | h
    · rw [max_eq_right h]; linarith [hcomp p.1.2 p.2.2, sq_nonneg ‖p.1.1‖, sq_nonneg ‖p.2.1‖]
    · rw [max_eq_left h]; linarith [hcomp p.1.1 p.2.1, sq_nonneg ‖p.1.2‖, sq_nonneg ‖p.2.2‖]
  rw [tensorLyapunov_apply, witLyapunov_def, witLyapunov_def, show dist p.1 p.2 ^ 12 =
    (dist p.1 p.2 ^ 2) ^ 6 by ring, show (4096 : ℝ) * (A ^ 6 * B ^ 6) = (4 * A * B) ^ 6 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) hd2 6

/-- Bounded Lipschitz test observable $\varphi_0(x, v) = \mathrm{clip}_{[-1, 1]}(x_0)$ with
$\varphi_0(e_+) = 1$, $\varphi_0(e_-) = -1$, $\varphi_0(e_\perp) = 0$. -/
noncomputable def witTestObs (u : PhaseSpace (Fin 2)) : ℝ := max (-1) (min 1 (u.1 0))

lemma witTestObs_def (u : PhaseSpace (Fin 2)) : witTestObs u = max (-1) (min 1 (u.1 0)) := by rfl

/-- Uniform bound `|witTestObs u| ≤ 1`. -/
theorem witTestObs_abs_le (u : PhaseSpace (Fin 2)) : |witTestObs u| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma witTestObs_lip (u v : PS2) : |witTestObs u - witTestObs v| ≤ dist u v := by
  have hstep : ∀ a b : PS2, witTestObs a - witTestObs b ≤ dist a b := fun a b ↦ by
    have h1 : |a.1 0 - b.1 0| ≤ ‖a.1 - b.1‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a.1 - b.1) 0
    have h1' : ‖a.1 - b.1‖ ≤ dist a b := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
    have hcoord := (abs_le.mp (h1.trans h1')).2
    dsimp only [witTestObs]; rcases le_total (-1 : ℝ) (min 1 (a.1 0)) with ha | ha
    · rw [max_eq_right ha]; rcases le_total 1 (b.1 0) with hb | hb
      · rw [min_eq_left hb, max_eq_right (by norm_num)]
        linarith [min_le_left (1 : ℝ) (a.1 0), dist_nonneg (x := a) (y := b)]
      · rw [min_eq_right hb]
        linarith [min_le_right (1 : ℝ) (a.1 0), le_max_right (-1 : ℝ) (b.1 0)]
    · rw [max_eq_left ha]
      linarith [le_max_left (-1 : ℝ) (min 1 (b.1 0)), dist_nonneg (x := a) (y := b)]
  rw [abs_sub_le_iff]; exact ⟨hstep u v, by rw [dist_comm] at *; exact hstep v u⟩

/-- `witTestObs` belongs to $\mathcal{B}_b(\mathsf{U}) \cap \mathrm{Lip}_{\mathrm{dist}}$. -/
theorem isBoundedLipschitz_witTestObs : IsBoundedLipschitz dist witTestObs :=
  isBoundedLipschitz_iff.mpr ⟨isBoundedMeasurable_iff.mpr ⟨(continuous_const.max
    (continuous_const.min ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_fst))).measurable, 1, witTestObs_abs_le⟩,
    isLipschitz_iff.mpr ⟨1, isLipschitzWRT_iff.mpr
      ⟨zero_le_one, fun u v ↦ by simpa using witTestObs_lip u v⟩⟩⟩

/-- Exact values of `witTestObs` on the three witness atoms. -/
theorem witTestObs_atoms :
    witTestObs witPlus = 1 ∧ witTestObs witMinus = -1 ∧ witTestObs witOrth = 0 := by
  simp only [witTestObs_def, witPlus, witMinus, witOrth, PiLp.neg_apply, EuclideanSpace.single,
    PiLp.single_apply]; norm_num

/-! ### 2. Transition Kernels, Couplings, and Law Projections on `PhaseSpace (Fin 2)` -/

private noncomputable def witStepProb (l : ℕ) : ℝ := (1 / 4 : ℝ) * dyadicStep l ^ 9
private noncomputable def witDriftBias (u : PS2) : ℝ := witTestObs u / 8
private noncomputable def witWPlus (l : ℕ) (u : PS2) : ℝ :=
  1 / 2 - witStepProb l + witDriftBias u
private noncomputable def witWMinus (l : ℕ) (u : PS2) : ℝ :=
  1 / 2 - witStepProb l - witDriftBias u
private noncomputable def witWOrth (l : ℕ) : ℝ := 2 * witStepProb l

private lemma witDriftBias_abs_le (u : PS2) : |witDriftBias u| ≤ 1 / 8 := by
  rw [witDriftBias, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [witTestObs_abs_le u]

private lemma witStepProb_bounds (l : ℕ) : 0 < witStepProb l ∧ witStepProb l ≤ 1 / 4 := by
  have h1 := dyadicStep_pos l; have h2 := pow_le_one₀ h1.le (dyadicStep_le_one l) (n := 9)
  exact ⟨mul_pos (by norm_num) (pow_pos h1 9), by dsimp [witStepProb]; linarith⟩

private lemma witWeights_prop (l : ℕ) (u : PS2) : (1 / 8 ≤ witWPlus l u) ∧
    (1 / 8 ≤ witWMinus l u) ∧ (0 < witWOrth l) ∧ (witWPlus l u + witWMinus l u + witWOrth l = 1) :=
  ⟨by have := (witStepProb_bounds l).2; have := abs_le.mp (witDriftBias_abs_le u)
      dsimp [witWPlus]; linarith,
   by have := (witStepProb_bounds l).2; have := abs_le.mp (witDriftBias_abs_le u)
      dsimp [witWMinus]; linarith,
   by have := (witStepProb_bounds l).1; dsimp [witWOrth]; linarith,
   by dsimp [witWPlus, witWMinus, witWOrth]; ring⟩

private lemma witWeights_ge_quarter {l : ℕ} (hl : 1 ≤ l) (u : PhaseSpace (Fin 2)) :
    1 / 4 ≤ witWPlus l u ∧ 1 / 4 ≤ witWMinus l u := by
  have h : dyadicStep l ≤ 1 / 2 := by
    rw [dyadicStep_def]
    have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
    exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
  have hp9 : dyadicStep l ^ 9 ≤ 1 / 2 :=
    (pow_le_pow_left₀ (dyadicStep_pos l).le h 9).trans (by norm_num)
  have hp_le : witStepProb l ≤ 1 / 8 := by dsimp [witStepProb]; linarith
  have := abs_le.mp (witDriftBias_abs_le u)
  exact ⟨by dsimp [witWPlus]; linarith, by dsimp [witWMinus]; linarith⟩

private lemma witStepProb_pred {l : ℕ} (hl : 1 ≤ l) :
    witStepProb (l - 1) = 512 * witStepProb l := by
  rw [witStepProb, witStepProb, dyadicStep_def, dyadicStep_def,
    show (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ'],
    mul_inv, mul_pow]
  ring

/-- Atomic three-point measure supported on `{witPlus, witMinus, witOrth}`. -/
noncomputable def witThree (w₁ w₂ w₃ : ℝ) : Measure (PhaseSpace (Fin 2)) :=
  ENNReal.ofReal w₁ • Measure.dirac witPlus + ENNReal.ofReal w₂ • Measure.dirac witMinus +
    ENNReal.ofReal w₃ • Measure.dirac witOrth

/-- Target bimodal probability measure $\pi = \frac{1}{2}\delta_+ + \frac{1}{2}\delta_-$. -/
noncomputable def witTarget : Measure (PhaseSpace (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac witPlus + (1 / 2 : ℝ≥0∞) • Measure.dirac witMinus

lemma witTarget_def : witTarget =
    (1 / 2 : ℝ≥0∞) • Measure.dirac witPlus + (1 / 2 : ℝ≥0∞) • Measure.dirac witMinus := by rfl

private lemma witTarget_eq_witThree : witTarget = witThree (1 / 2) (1 / 2) 0 := by
  simp [witTarget, witThree, zero_smul]

/-- Level-$l$ invariant measure $\pi_l$ with weight $2p_l$ on `witOrth`. -/
noncomputable def witLevelMeasure (l : ℕ) : Measure (PhaseSpace (Fin 2)) :=
  witThree (1 / 2 - witStepProb l) (1 / 2 - witStepProb l) (witWOrth l)

private noncomputable def witUnif : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure witUnif :=
  ⟨by rw [witUnif, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

private noncomputable def witStepSample (l : ℕ) (u : PS2) (t : ℝ) : PS2 :=
  if t < witWPlus l u then witPlus else
    if t < witWPlus l u + witWMinus l u then witMinus else witOrth

private lemma witStepSample_mem (l : ℕ) (u : PS2) (t : ℝ) : witStepSample l u t ∈ witAtomSet := by
  dsimp only [witStepSample, witAtomSet]; split_ifs <;> simp

private lemma measurable_witStepSample (l : ℕ) :
    Measurable (Function.uncurry (witStepSample l)) := by
  have hm_bias : Measurable witDriftBias :=
    (isBoundedMeasurable_iff.mp
      (isBoundedLipschitz_iff.mp isBoundedLipschitz_witTestObs).1).1.div_const 8
  have hm2 : Measurable (fun p : PS2 × ℝ ↦ witWPlus l p.1 + witWMinus l p.1) := by
    rw [show (fun p : PS2 × ℝ ↦ witWPlus l p.1 + witWMinus l p.1) = fun _ ↦ 1 - witWOrth l by
      ext p; linarith [(witWeights_prop l p.1).2.2.2]]; exact measurable_const
  exact Measurable.ite (measurableSet_lt measurable_snd
    ((measurable_const.sub measurable_const).add (hm_bias.comp measurable_fst))) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd hm2) measurable_const measurable_const)

private lemma measurable_witStepSample_pt (l : ℕ) (u : PS2) : Measurable (witStepSample l u) :=
  (measurable_witStepSample l).comp measurable_prodMk_left

private lemma measurable_witStepSample_comp (l : ℕ) {α : Type*} [MeasurableSpace α]
    {g : α → PS2} (hg : Measurable g) :
    Measurable (fun p : α × ℝ ↦ witStepSample l (g p.1) p.2) :=
  (measurable_witStepSample l).comp ((hg.comp measurable_fst).prodMk measurable_snd)

private noncomputable def unifPushKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α × ℝ → β) : Kernel α β :=
  Kernel.map ((Kernel.id : Kernel α α) ×ₖ Kernel.const α witUnif) f

private lemma unifPushKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α × ℝ → β} (hf : Measurable f) (a : α) :
    unifPushKernel f a = witUnif.map (fun t ↦ f (a, t)) := by
  rw [unifPushKernel, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]; rfl

private lemma unifPushKernel_prodMk_isCoupling {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α × ℝ → β} {g : α × ℝ → γ}
    (hf : Measurable f) (hg : Measurable g) (a : α) :
    IsCoupling (unifPushKernel (fun p ↦ (f p, g p)) a)
      (witUnif.map fun t ↦ f (a, t)) (witUnif.map fun t ↦ g (a, t)) := by
  rw [unifPushKernel_apply (hf.prodMk hg)]
  exact isCoupling_map_prodMk_of_aemeasurable (hf.comp measurable_prodMk_left).aemeasurable
    (hg.comp measurable_prodMk_left).aemeasurable rfl rfl

/-- State-dependent transition kernel $K_l$ on `PhaseSpace (Fin 2)`. -/
noncomputable def witKernel (l : ℕ) : Kernel (PhaseSpace (Fin 2)) (PhaseSpace (Fin 2)) :=
  unifPushKernel (Function.uncurry (witStepSample l))

/-- Two-chain coupled kernel $\check{K}_l$ on `PhaseSpace (Fin 2)` using common uniform draws. -/
noncomputable def witCoupledKernel (l : ℕ) :
    Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :=
  unifPushKernel (fun p ↦ (witStepSample l p.1.1 p.2, witStepSample l p.1.2 p.2))

/-- Coherent cross-level initialization kernel $\overline{K}_{l, l-1}$ on `PhaseSpace (Fin 2)`. -/
noncomputable def witCrossInitKernel (l : ℕ) :
    Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :=
  unifPushKernel (fun p ↦ (witStepSample l p.1.1 p.2, witStepSample (l - 1) p.1.2 p.2))

/-- Coherent four-chain coupled kernel on `PhaseSpace (Fin 2)` using common uniform draws. -/
noncomputable def witFourCoupledKernel (l : ℕ) :
    Kernel ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) :=
  unifPushKernel (fun p ↦ ((witStepSample l p.1.1.1 p.2, witStepSample l p.1.1.2 p.2),
    (witStepSample (l - 1) p.1.2.1 p.2, witStepSample (l - 1) p.1.2.2 p.2)))

private lemma measurable_witCoupledFn (l : ℕ) :
    Measurable (fun p : TwoU × ℝ ↦ (witStepSample l p.1.1 p.2, witStepSample l p.1.2 p.2)) :=
  (measurable_witStepSample_comp l measurable_fst).prodMk
    (measurable_witStepSample_comp l measurable_snd)

private lemma measurable_witCrossInitFn (l : ℕ) :
    Measurable (fun p : TwoU × ℝ ↦
      (witStepSample l p.1.1 p.2, witStepSample (l - 1) p.1.2 p.2)) :=
  (measurable_witStepSample_comp l measurable_fst).prodMk
    (measurable_witStepSample_comp (l - 1) measurable_snd)

private lemma measurable_witFourCoupledFn (l : ℕ) :
    Measurable (fun p : FourU × ℝ ↦
      ((witStepSample l p.1.1.1 p.2, witStepSample l p.1.1.2 p.2),
       (witStepSample (l - 1) p.1.2.1 p.2, witStepSample (l - 1) p.1.2.2 p.2))) :=
  ((measurable_witStepSample_comp l (measurable_fst.comp measurable_fst)).prodMk
      (measurable_witStepSample_comp l (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_witStepSample_comp (l - 1) (measurable_fst.comp measurable_snd)).prodMk
      (measurable_witStepSample_comp (l - 1) (measurable_snd.comp measurable_snd)))

instance (l : ℕ) : IsMarkovKernel (witKernel l) :=
  Kernel.IsMarkovKernel.map _ (measurable_witStepSample l)
instance (l : ℕ) : IsMarkovKernel (witCoupledKernel l) :=
  Kernel.IsMarkovKernel.map _ (measurable_witCoupledFn l)
instance (l : ℕ) : IsMarkovKernel (witCrossInitKernel l) :=
  Kernel.IsMarkovKernel.map _ (measurable_witCrossInitFn l)
instance (l : ℕ) : IsMarkovKernel (witFourCoupledKernel l) :=
  Kernel.IsMarkovKernel.map _ (measurable_witFourCoupledFn l)

/-- Base-level coupled chain law $P_*$ initialized deterministically at `witPlus` (`lStar = 3`).
-/
noncomputable def witBaseChainLaw : Measure (ℕ → PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :=
  markovChainLaw (laggedCoupledInit (Measure.dirac (witPlus, witPlus)) (witKernel 3))
    (witCoupledKernel 3)

lemma witBaseChainLaw_def :
    witBaseChainLaw =
      markovChainLaw (laggedCoupledInit (Measure.dirac (witPlus, witPlus)) (witKernel 3))
        (witCoupledKernel 3) := by rfl

/-- Coherent cross-level four-chain trajectory law `PLevel l` initialized at `witPlus`. -/
noncomputable def witFourChainLaw (l : ℕ) :
    Measure (ℕ → (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) :=
  markovChainLaw (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
    (witCrossInitKernel l)) (witFourCoupledKernel l)

lemma witFourChainLaw_def (l : ℕ) :
    witFourChainLaw l =
      markovChainLaw (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
        (witCrossInitKernel l)) (witFourCoupledKernel l) := by rfl

instance : IsProbabilityMeasure witBaseChainLaw := by dsimp [witBaseChainLaw]; infer_instance
instance (l : ℕ) : IsProbabilityMeasure (witFourChainLaw l) := by
  dsimp [witFourChainLaw]; infer_instance

private lemma isProbabilityMeasure_witThree {w₁ w₂ w₃ : ℝ} (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (h3 : 0 ≤ w₃) (hs : w₁ + w₂ + w₃ = 1) : IsProbabilityMeasure (witThree w₁ w₂ w₃) :=
  ⟨by simp only [witThree, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3, hs,
        ENNReal.ofReal_one]⟩

/-- `witTarget` is a probability measure. -/
theorem isProbabilityMeasure_witTarget : IsProbabilityMeasure witTarget :=
  witTarget_eq_witThree ▸ isProbabilityMeasure_witThree (by norm_num) (by norm_num) le_rfl
    (by norm_num)

/-- `witLevelMeasure l` is a probability measure for every `l`. -/
theorem isProbabilityMeasure_witLevelMeasure (l : ℕ) :
    IsProbabilityMeasure (witLevelMeasure l) := by
  obtain ⟨_, hp1⟩ := witStepProb_bounds l
  exact isProbabilityMeasure_witThree (by linarith) (by linarith)
    (witWeights_prop l witPlus).2.2.1.le (by dsimp [witWOrth]; ring)

private lemma witKernel_apply_eq (l : ℕ) (u : PS2) :
    witKernel l u = witThree (witWPlus l u) (witWMinus l u) (witWOrth l) := by
  classical
  rw [witKernel, unifPushKernel_apply (measurable_witStepSample l)]
  obtain ⟨hw1, hw2, hw3, hsum⟩ := witWeights_prop l u
  let a := witWPlus l u; let b := a + witWMinus l u
  ext s hs; change (witUnif.map (witStepSample l u)) s = _
  rw [Measure.map_apply (measurable_witStepSample_pt l u) hs, witUnif,
    Measure.restrict_apply' measurableSet_Ico]
  have hm_ite : ∀ {P : Prop} [Decidable P] {A : Set ℝ} {t : ℝ},
      t ∈ (if P then A else ∅) ↔ P ∧ t ∈ A := fun {P} _ {A} {t} ↦ by split_ifs <;> simp_all
  have ha0 : 0 ≤ a := by linarith
  have hab : a ≤ b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hwa : witWPlus l u = a := rfl; have hwb : witWPlus l u + witWMinus l u = b := rfl
  have hpre : witStepSample l u ⁻¹' s ∩ Ico 0 1 = (if witPlus ∈ s then Ico 0 a else ∅) ∪
      (if witMinus ∈ s then Ico a b else ∅) ∪ (if witOrth ∈ s then Ico b 1 else ∅) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_union, hm_ite, mem_Ico]
    dsimp only [witStepSample]; rw [hwb, hwa]; split_ifs with hta htb
    · exact ⟨fun ⟨h, h0, _⟩ ↦ Or.inl (Or.inl ⟨h, h0, hta⟩),
        fun h ↦ by rcases h with (⟨h, h0, _⟩ | ⟨_, ha, _⟩) | ⟨_, hb, _⟩ <;>
          [exact ⟨h, h0, by linarith⟩; linarith; linarith]⟩
    · exact ⟨fun ⟨h, h0, _⟩ ↦ Or.inl (Or.inr ⟨h, not_lt.mp hta, htb⟩),
        fun h ↦ by rcases h with (⟨_, _, ha⟩ | ⟨h, _, _⟩) | ⟨_, hb, _⟩ <;>
          [linarith; exact ⟨h, by linarith, by linarith⟩; linarith]⟩
    · exact ⟨fun ⟨h, _, h1⟩ ↦ Or.inr ⟨h, not_lt.mp htb, h1⟩,
        fun h ↦ by rcases h with (⟨_, _, ha⟩ | ⟨_, _, hb⟩) | ⟨h, _, h1⟩ <;>
          [linarith; linarith; exact ⟨h, by linarith, h1⟩]⟩
  have hd : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {A B : Set ℝ}, Disjoint A B →
      Disjoint (if P then A else ∅) (if Q then B else ∅) := fun h ↦ by split_ifs <;> simp [h]
  have hd12 : Disjoint (if witPlus ∈ s then Ico 0 a else ∅)
      (if witMinus ∈ s then Ico a b else ∅) := hd Set.Ico_disjoint_Ico_same
  have hd13 : Disjoint (if witPlus ∈ s then Ico 0 a else ∅)
      (if witOrth ∈ s then Ico b 1 else ∅) :=
    hd (Set.Ico_disjoint_Ico_same.mono_left (Set.Ico_subset_Ico_right hab))
  have hd23 : Disjoint (if witMinus ∈ s then Ico a b else ∅)
      (if witOrth ∈ s then Ico b 1 else ∅) := hd Set.Ico_disjoint_Ico_same
  have hm_piece : ∀ (x : PS2) (y z : ℝ),
      volume (if x ∈ s then Ico y z else ∅) = ENNReal.ofReal (z - y) * Measure.dirac x s :=
    fun x y z ↦ by by_cases hx : x ∈ s <;> simp [hx, Measure.dirac_apply' _ hs]
  have hms : ∀ (x : PS2) (y z : ℝ), MeasurableSet (if x ∈ s then Ico y z else ∅) :=
    fun x y z ↦ by split_ifs <;> [exact measurableSet_Ico; exact MeasurableSet.empty]
  rw [hpre, measure_union (Disjoint.union_left hd13 hd23) (hms _ _ _),
    measure_union hd12 (hms _ _ _), hm_piece witPlus 0 a, hm_piece witMinus a b,
    hm_piece witOrth b 1]
  simp [witThree, a, b, show b - a = witWMinus l u by dsimp [b]; ring,
    show 1 - b = witWOrth l by dsimp [b]; linarith]

/-- Lower bound `ENNReal.ofReal (1 / 4)` on `{witPlus}` and `{witMinus}` at levels `1 ≤ l`. -/
theorem witKernel_ge_quarter_atoms {l : ℕ} (hl : 1 ≤ l) (u : PhaseSpace (Fin 2)) :
    ENNReal.ofReal (1 / 4) ≤ witKernel l u {witPlus} ∧
      ENNReal.ofReal (1 / 4) ≤ witKernel l u {witMinus} := by
  rw [witKernel_apply_eq, witThree]
  obtain ⟨hw1, hw2⟩ := witWeights_ge_quarter hl u
  refine ⟨?_, ?_⟩
  · simpa [witAtoms_ne.1, witAtoms_ne.2.1.symm] using ENNReal.ofReal_le_ofReal hw1
  · simpa [witAtoms_ne.1, witAtoms_ne.2.2.symm] using ENNReal.ofReal_le_ofReal hw2

/-- Support property `witKernel l u witAtomSetᶜ = 0`. -/
theorem witKernel_atomSet_compl (l : ℕ) (u : PhaseSpace (Fin 2)) :
    witKernel l u witAtomSetᶜ = 0 := by
  rw [witKernel, unifPushKernel_apply (measurable_witStepSample l)]
  change (witUnif.map (witStepSample l u)) witAtomSetᶜ = 0
  rw [Measure.map_apply (measurable_witStepSample_pt l u) measurableSet_witAtomSet.compl,
    show witStepSample l u ⁻¹' witAtomSetᶜ = ∅ by ext t; simp [witStepSample_mem], measure_empty]

/-- Integral formula for `witThree c₁ c₂ c₃`. -/
theorem integral_witThree {c₁ c₂ c₃ : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hc3 : 0 ≤ c₃)
    {φ : PhaseSpace (Fin 2) → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂(witThree c₁ c₂ c₃) = c₁ * φ witPlus + c₂ * φ witMinus + c₃ * φ witOrth := by
  have hi : ∀ (c : ℝ) (u : PS2), Integrable φ (ENNReal.ofReal c • Measure.dirac u) :=
    fun c u ↦
      (integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [witThree, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hc1, ENNReal.toReal_ofReal hc2,
    ENNReal.toReal_ofReal hc3]

/-- Exact evaluation of `measureEval (witLevelMeasure l) witTestObs = 0`. -/
theorem measureEval_witLevelMeasure_witTestObs (l : ℕ) :
    measureEval (witLevelMeasure l) witTestObs = 0 := by
  have hm := (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp
    isBoundedLipschitz_witTestObs).1).1
  obtain ⟨_, hp1⟩ := witStepProb_bounds l
  rw [measureEval_apply, witLevelMeasure, integral_witThree (by linarith) (by linarith)
    (witWeights_prop l witPlus).2.2.1.le hm, witTestObs_atoms.1, witTestObs_atoms.2.1,
    witTestObs_atoms.2.2]
  ring

private lemma witKernel_bind_witThree (l : ℕ) {w₁ w₂ w₃ : ℝ} (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂)
    (hw3 : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    witKernel l ∘ₘ witThree w₁ w₂ w₃ =
      witThree (1 / 2 - witStepProb l + (w₁ - w₂) / 8) (1 / 2 - witStepProb l - (w₁ - w₂) / 8)
        (witWOrth l) := by
  obtain ⟨_, hp1⟩ := witStepProb_bounds l; let c₀ := 1 / 2 - witStepProb l
  have hc : ∀ (a₁ a₂ a₃ s : ℝ), 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
      w₁ * a₁ + w₂ * a₂ + w₃ * a₃ = s → ENNReal.ofReal w₁ * ENNReal.ofReal a₁ +
      ENNReal.ofReal w₂ * ENNReal.ofReal a₂ + ENNReal.ofReal w₃ * ENNReal.ofReal a₃ =
      ENNReal.ofReal s := fun a₁ a₂ a₃ s ha1 ha2 ha3 hs ↦ by
    rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2, ← ENNReal.ofReal_mul hw3,
      ← ENNReal.ofReal_add (mul_nonneg hw1 ha1) (mul_nonneg hw2 ha2), ← ENNReal.ofReal_add
      (add_nonneg (mul_nonneg hw1 ha1) (mul_nonneg hw2 ha2)) (mul_nonneg hw3 ha3), hs]
  have hba : witDriftBias witPlus = 1 / 8 ∧ witDriftBias witMinus = -1 / 8 ∧
      witDriftBias witOrth = 0 := by
    simp [witDriftBias, witTestObs_atoms.1, witTestObs_atoms.2.1, witTestObs_atoms.2.2]
  ext s hs; rw [Measure.bind_apply hs (witKernel l).aemeasurable, witThree, lintegral_add_measure,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ ((witKernel l).measurable_coe hs),
    lintegral_dirac' _ ((witKernel l).measurable_coe hs),
    lintegral_dirac' _ ((witKernel l).measurable_coe hs)]
  simp only [witKernel_apply_eq, witThree, add_apply, smul_apply, smul_eq_mul,
    witWPlus, witWMinus, hba.1, hba.2.1, hba.2.2, sub_zero, add_zero]
  rw [show 1 / 2 - witStepProb l + (-1 / 8 : ℝ) = c₀ - 1 / 8 by dsimp [c₀]; ring,
    show 1 / 2 - witStepProb l - (-1 / 8 : ℝ) = c₀ + 1 / 8 by dsimp [c₀]; ring]
  have hd1 := hc (c₀ + 1 / 8) (c₀ - 1 / 8) c₀ (c₀ + (w₁ - w₂) / 8)
    (by dsimp [c₀]; linarith) (by dsimp [c₀]; linarith) (by dsimp [c₀]; linarith)
    (by linear_combination c₀ * hsum)
  have hd2 := hc (c₀ - 1 / 8) (c₀ + 1 / 8) c₀ (c₀ - (w₁ - w₂) / 8)
    (by dsimp [c₀]; linarith) (by dsimp [c₀]; linarith) (by dsimp [c₀]; linarith)
    (by linear_combination c₀ * hsum)
  have hd3 : (ENNReal.ofReal w₁ + ENNReal.ofReal w₂ + ENNReal.ofReal w₃) *
      ENNReal.ofReal (witWOrth l) = ENNReal.ofReal (witWOrth l) := by
    rw [← ENNReal.ofReal_add hw1 hw2, ← ENNReal.ofReal_add (add_nonneg hw1 hw2) hw3, hsum,
      ENNReal.ofReal_one, one_mul]
  dsimp only [c₀] at hd1 hd2 ⊢
  calc _ = (ENNReal.ofReal w₁ * ENNReal.ofReal (c₀ + 1 / 8) +
          ENNReal.ofReal w₂ * ENNReal.ofReal (c₀ - 1 / 8) +
          ENNReal.ofReal w₃ * ENNReal.ofReal c₀) * Measure.dirac witPlus s +
        (ENNReal.ofReal w₁ * ENNReal.ofReal (c₀ - 1 / 8) +
          ENNReal.ofReal w₂ * ENNReal.ofReal (c₀ + 1 / 8) +
          ENNReal.ofReal w₃ * ENNReal.ofReal c₀) * Measure.dirac witMinus s +
        ((ENNReal.ofReal w₁ + ENNReal.ofReal w₂ + ENNReal.ofReal w₃) *
          ENNReal.ofReal (witWOrth l)) * Measure.dirac witOrth s := by dsimp [c₀]; ring
    _ = _ := by rw [hd1, hd2, hd3]

private lemma witKernel_pow_succ_eq (l k : ℕ) (u : PS2) :
    (witKernel l ^ (k + 1)) u =
      witThree (1 / 2 - witStepProb l + (1 / 4 : ℝ) ^ k * witDriftBias u)
        (1 / 2 - witStepProb l - (1 / 4 : ℝ) ^ k * witDriftBias u) (witWOrth l) := by
  induction k with
  | zero => simpa [witWPlus, witWMinus] using witKernel_apply_eq l u
  | succ k ih =>
    rw [Nat.add_comm (k + 1) 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih]
    have hpow_le : |(1 / 4 : ℝ) ^ k * witDriftBias u| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (witDriftBias_abs_le u)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    obtain ⟨_, hp1⟩ := witStepProb_bounds l
    rw [witKernel_bind_witThree l (by linarith [(abs_le.mp hpow_le).1])
      (by linarith [(abs_le.mp hpow_le).2]) (witWeights_prop l u).2.2.1.le
      (by dsimp [witWOrth]; ring)]
    congr 2 <;> ring

/-- Exact closed-form integral of `witTestObs` under `(witKernel l ^ n) u` for `n ≥ 1`. -/
theorem kernelEval_pow_witKernel_witTestObs (l k : ℕ) (u : PhaseSpace (Fin 2)) :
    kernelEval (witKernel l ^ (k + 1)) witTestObs u =
      2 * (1 / 4 : ℝ) ^ k * (witTestObs u / 8) := by
  have hm := (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp
    isBoundedLipschitz_witTestObs).1).1
  have hpow_le : |(1 / 4 : ℝ) ^ k * witDriftBias u| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
    exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (witDriftBias_abs_le u)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨_, hp1⟩ := witStepProb_bounds l
  rw [kernelEval_apply, witKernel_pow_succ_eq l k u,
    integral_witThree (by linarith [(abs_le.mp hpow_le).1])
      (by linarith [(abs_le.mp hpow_le).2]) (witWeights_prop l u).2.2.1.le hm,
    witTestObs_atoms.1, witTestObs_atoms.2.1, witTestObs_atoms.2.2]
  dsimp only [witDriftBias]; ring

/-- Assumption `(A1)` for `witKernel`, `witLevelMeasure`, and `witLyapunov` (`lStar = 3`). -/
theorem wit_assumptionA1 : AssumptionA1 3 witKernel witLevelMeasure witLyapunov := by
  refine ⟨isLyapunovFun_witLyapunov, fun l _ ↦ isProbabilityMeasure_witLevelMeasure l, ?_, ?_, ?_,
    ?_⟩
  · intro l _; rw [Kernel.Invariant]; obtain ⟨_, hp1⟩ := witStepProb_bounds l
    simpa [witLevelMeasure, sub_self, zero_div, add_zero, sub_zero] using
      witKernel_bind_witThree l (w₁ := 1 / 2 - witStepProb l) (w₂ := 1 / 2 - witStepProb l)
        (w₃ := witWOrth l) (by linarith) (by linarith) (witWeights_prop l witPlus).2.2.1.le
        (by dsimp [witWOrth]; ring)
  · intro l _ u; rw [witKernel_apply_eq, witThree]
    have hi : ∀ (c : ℝ) (x : PS2), Integrable witLyapunov (ENNReal.ofReal c • Measure.dirac x) :=
      fun c _ ↦ (integrable_dirac' (isLyapunovFun_iff.mp
        isLyapunovFun_witLyapunov).1.stronglyMeasurable eNorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top
    exact ((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)
  · refine ⟨1 / 2, 64, Set.univ, by norm_num, by norm_num, by norm_num, MeasurableSet.univ,
      fun l _ u ↦ ?_⟩
    rw [kernelEval_apply, witKernel_apply_eq]; obtain ⟨_, _, hw3, _⟩ := witWeights_prop l u
    rw [integral_witThree (by linarith) (by linarith) hw3.le
      (isLyapunovFun_iff.mp isLyapunovFun_witLyapunov).1, witLyapunov_atoms.1,
      witLyapunov_atoms.2.1, witLyapunov_atoms.2.2]
    have := isLyapunovFun_witLyapunov.nonneg u; simp only [Set.indicator_univ]; nlinarith
  · refine ⟨1 / 4, 64, by norm_num, by norm_num, by norm_num, fun n hn l _ u φ hφ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hmφ := (memLyapunovWeighted_iff.mp hφ).1; obtain ⟨_, hp1⟩ := witStepProb_bounds l
    have hpow_le : |(1 / 4 : ℝ) ^ k * witDriftBias u| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (witDriftBias_abs_le u)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [kernelEval_apply, witKernel_pow_succ_eq l k u,
      integral_witThree (by linarith [(abs_le.mp hpow_le).1])
        (by linarith [(abs_le.mp hpow_le).2]) (witWeights_prop l u).2.2.1.le hmφ,
      measureEval_apply, witLevelMeasure,
      integral_witThree (by linarith) (by linarith) (witWeights_prop l u).2.2.1.le hmφ]
    have hφp := hφ.abs_le_lyapunovNorm_mul isLyapunovFun_witLyapunov witPlus
    have hφm := hφ.abs_le_lyapunovNorm_mul isLyapunovFun_witLyapunov witMinus
    rw [witLyapunov_atoms.1] at hφp; rw [witLyapunov_atoms.2.1] at hφm
    have hsub : |φ witPlus - φ witMinus| ≤ 128 * lyapunovNorm witLyapunov φ :=
      (abs_sub _ _).trans (by linarith)
    rw [show ((1 / 2 - witStepProb l + (1 / 4 : ℝ) ^ k * witDriftBias u) * φ witPlus +
          (1 / 2 - witStepProb l - (1 / 4 : ℝ) ^ k * witDriftBias u) * φ witMinus +
          witWOrth l * φ witOrth) - ((1 / 2 - witStepProb l) * φ witPlus +
          (1 / 2 - witStepProb l) * φ witMinus + witWOrth l * φ witOrth) =
        (1 / 4 : ℝ) ^ k * witDriftBias u * (φ witPlus - φ witMinus) by ring,
      abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
    have hnum := (mul_le_mul (mul_le_mul_of_nonneg_left (witDriftBias_abs_le u) (by positivity))
      hsub (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_succ']; ring : (1 / 4 : ℝ) ^ k * (1 / 8) * (128 * lyapunovNorm witLyapunov φ) =
        64 * lyapunovNorm witLyapunov φ * (1 / 4 : ℝ) ^ (k + 1))
    exact (div_le_iff₀ (isLyapunovFun_witLyapunov.pos u)).mpr (hnum.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (by norm_num) (lyapunovNorm_nonneg isLyapunovFun_witLyapunov φ))
        (by positivity)) ((isLyapunovFun_iff.mp isLyapunovFun_witLyapunov).2 u)))

/-- Assumption `(A3)` for `witKernel` with `dtilde = dist` (`lStar = 3`). -/
theorem wit_assumptionA3 : AssumptionA3 3 witKernel dist := by
  refine ⟨isMetricOn_dist, 1, zero_lt_one, fun l _ φ hφ x y ↦ ?_⟩
  have hφ_b := (isBoundedLipschitz_iff.mp hφ).1
  obtain ⟨_, _, hx3, _⟩ := witWeights_prop l x; obtain ⟨_, _, hy3, _⟩ := witWeights_prop l y
  rw [kernelEval_apply, witKernel_apply_eq, integral_witThree (by linarith) (by linarith) hx3.le
    hφ_b.measurable, kernelEval_apply, witKernel_apply_eq,
    integral_witThree (by linarith) (by linarith) hy3.le hφ_b.measurable,
    show (witWPlus l x * φ witPlus + witWMinus l x * φ witMinus + witWOrth l * φ witOrth) -
        (witWPlus l y * φ witPlus + witWMinus l y * φ witMinus + witWOrth l * φ witOrth) =
      (witTestObs x - witTestObs y) / 8 * (φ witPlus - φ witMinus) by
        dsimp [witWPlus, witWMinus, witDriftBias]; ring,
    abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hφ_sub : |φ witPlus - φ witMinus| ≤ 2 * blNorm dist φ := (abs_sub _ _).trans (by
    linarith [hφ_b.abs_le_supNorm witPlus, hφ_b.abs_le_supNorm witMinus, supNorm_le_blNorm dist φ])
  have := mul_le_mul (div_le_div_of_nonneg_right (witTestObs_lip x y) (by norm_num : (0 : ℝ) ≤ 8))
    hφ_sub (abs_nonneg _) (by positivity)
  have := blNorm_nonneg dist φ; have := dist_nonneg (x := x) (y := y); nlinarith

/-- Assumption `(A4)` at weak order $\beta_1 = 9$ for `witKernel`, `witLevelMeasure`, and
`witTarget` (`lStar = 3`). -/
theorem wit_assumptionA4 : AssumptionA4 3 witKernel witLevelMeasure witTarget 9 := by
  have hatom4 : ∀ {φ : PS2 → ℝ}, IsBoundedMeasurable φ →
      |2 * φ witOrth - φ witPlus - φ witMinus| ≤ 4 * supNorm φ := fun hφ ↦ by
    have hp := hφ.abs_le_supNorm witPlus; have hm := hφ.abs_le_supNorm witMinus
    have ho := hφ.abs_le_supNorm witOrth; rw [abs_le] at hp hm ho ⊢; constructor <;> linarith
  refine ⟨by norm_num, 511, by norm_num, fun l _ φ hφ ↦ ?_, fun l hl φ hφ x ↦ ?_⟩
  · obtain ⟨hp0, _⟩ := witStepProb_bounds l
    rw [measureEval_apply, witLevelMeasure, integral_witThree (by linarith) (by linarith)
        (witWeights_prop l witPlus).2.2.1.le hφ.measurable,
      measureEval_apply, witTarget_eq_witThree,
      integral_witThree (by norm_num) (by norm_num) le_rfl hφ.measurable,
      show ((1 / 2 - witStepProb l) * φ witPlus + (1 / 2 - witStepProb l) * φ witMinus +
        witWOrth l * φ witOrth) - (1 / 2 * φ witPlus + 1 / 2 * φ witMinus + 0 * φ witOrth) =
        witStepProb l * (2 * φ witOrth - φ witPlus - φ witMinus) by dsimp [witWOrth]; ring,
      abs_mul, abs_of_pos hp0, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      witStepProb]
    have hΔ0 := (dyadicStep_pos l).le
    have h1 := (mul_le_mul_of_nonneg_left (hatom4 hφ) (by positivity)).trans_eq
      (by ring : (1 / 4 : ℝ) * dyadicStep l ^ 9 * (4 * supNorm φ) =
        1 * supNorm φ * dyadicStep l ^ 9)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (supNorm_nonneg φ)) (pow_nonneg hΔ0 9))
  · obtain ⟨_, _, hx3, _⟩ := witWeights_prop l x
    obtain ⟨_, _, hy3, _⟩ := witWeights_prop (l - 1) x
    rw [kernelEval_apply, witKernel_apply_eq, integral_witThree (by linarith) (by linarith) hx3.le
      hφ.measurable, kernelEval_apply, witKernel_apply_eq,
      integral_witThree (by linarith) (by linarith) hy3.le hφ.measurable,
      show (witWPlus l x * φ witPlus + witWMinus l x * φ witMinus + witWOrth l * φ witOrth) -
          (witWPlus (l - 1) x * φ witPlus + witWMinus (l - 1) x * φ witMinus +
            witWOrth (l - 1) * φ witOrth) =
        -(511 * witStepProb l) * (2 * φ witOrth - φ witPlus - φ witMinus) by
          dsimp [witWPlus, witWMinus, witWOrth]; rw [witStepProb_pred (by omega : 1 ≤ l)]; ring,
      abs_mul, abs_neg, abs_of_pos (mul_pos (by norm_num) (witStepProb_bounds l).1),
      show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, witStepProb]
    have := dyadicStep_pos l
    exact (mul_le_mul_of_nonneg_left (hatom4 hφ) (by positivity)).trans_eq (by ring)

/-- `witCoupledKernel l` couples `witKernel l p.1` and `witKernel l p.2`. -/
theorem witCoupledKernel_isCoupling (l : ℕ) (p : PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :
    IsCoupling (witCoupledKernel l p) (witKernel l p.1) (witKernel l p.2) := by
  have h1 := unifPushKernel_prodMk_isCoupling (measurable_witStepSample_comp l measurable_fst)
    (measurable_witStepSample_comp l measurable_snd) p
  rwa [witKernel, unifPushKernel_apply (measurable_witStepSample l),
    unifPushKernel_apply (measurable_witStepSample l)]

/-- Diagonal invariance of `witCoupledKernel l` on `(u, u)`. -/
theorem witCoupledKernel_diag (l : ℕ) (u : PhaseSpace (Fin 2)) :
    witCoupledKernel l (u, u) {p | p.1 ≠ p.2} = 0 := by
  rw [witCoupledKernel, unifPushKernel_apply (measurable_witCoupledFn l)]
  change (witUnif.map (fun t ↦ (witStepSample l u t, witStepSample l u t))) {p | p.1 = p.2}ᶜ = 0
  rw [Measure.map_apply ((measurable_witStepSample_pt l u).prodMk
      (measurable_witStepSample_pt l u)) (measurableSet_eq_fun measurable_fst measurable_snd).compl,
    show (fun t ↦ (witStepSample l u t, witStepSample l u t)) ⁻¹' {p | p.1 = p.2}ᶜ = ∅ by
      ext; simp, measure_empty]

/-- Uniform `1 / 4` one-step meeting probability for `witCoupledKernel s` when `1 ≤ s`. -/
theorem witCoupledKernel_onDiag_ge_quarter {s : ℕ} (hs : 1 ≤ s)
    (p : PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :
    ENNReal.ofReal (1 / 4) ≤ witCoupledKernel s p {q | q.1 = q.2} := by
  rw [witCoupledKernel, unifPushKernel_apply (measurable_witCoupledFn s)]
  change ENNReal.ofReal (1 / 4) ≤ (witUnif.map (fun t ↦
    (witStepSample s p.1 t, witStepSample s p.2 t))) {q | q.1 = q.2}
  rw [Measure.map_apply ((measurable_witStepSample_pt s p.1).prodMk
    (measurable_witStepSample_pt s p.2)) (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hsub : Ico (0 : ℝ) (1 / 4) ⊆ (fun t ↦
      (witStepSample s p.1 t, witStepSample s p.2 t)) ⁻¹' {q | q.1 = q.2} := fun t ⟨_, ht⟩ ↦ by
    have h1 : t < witWPlus s p.1 := ht.trans_le (witWeights_ge_quarter hs p.1).1
    have h2 : t < witWPlus s p.2 := ht.trans_le (witWeights_ge_quarter hs p.2).1
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change witStepSample s p.1 t = witStepSample s p.2 t
    simp only [witStepSample]
    split_ifs; rfl
  have hIco : witUnif (Ico (0 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) := by
    rw [witUnif, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Ico le_rfl (by norm_num)), Real.volume_Ico, sub_zero]
  exact hIco ▸ measure_mono hsub

/-- Geometric meeting-time tail `(3 / 4) ^ n` under `witCoupledKernel s` (`1 ≤ s`). -/
theorem markovChainLaw_witCoupledKernel_tail {s : ℕ} (hs : 1 ≤ s)
    (ρ : Measure (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) [IsProbabilityMeasure ρ] (n : ℕ) :
    (markovChainLaw ρ (witCoupledKernel s)).real
      {ω | (n : ℕ∞) < coupledMeetingTime (fun m w ↦ (w m).1) (fun m w ↦ (w m).2) ω} ≤
      (3 / 4 : ℝ) ^ n := by
  have hoff : ∀ p, witCoupledKernel s p {q | q.1 ≠ q.2} ≤ ENNReal.ofReal (3 / 4) := fun p ↦ by
    rw [show {q : TwoU | q.1 ≠ q.2} = {q | q.1 = q.2}ᶜ from rfl,
      measure_compl (measurableSet_eq_fun measurable_fst measurable_snd) (measure_ne_top _ _),
      measure_univ]
    refine (tsub_le_tsub_left (witCoupledKernel_onDiag_ge_quarter hs p) 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  let B : ℕ → Set (ℕ → TwoU) :=
    fun m ↦ {ω | (m : ℕ∞) < coupledMeetingTime (fun j w ↦ (w j).1) (fun j w ↦ (w j).2) ω}
  have hB_meas : ∀ m, MeasurableSet[Filtration.piLE m] (B m) := fun m ↦ by
    rw [show B m = ⋂ j ∈ Finset.Icc 1 m, (fun ω ↦ ω j) ⁻¹' {q | q.1 ≠ q.2} by
      ext ω; simp only [B, mem_ofPred_eq, mem_iInter, mem_preimage, Finset.mem_Icc, ← not_le,
        coupledMeetingTime_le_natCast_iff]; push Not; exact ⟨fun h j h1 ↦ h j h1.1 h1.2,
        fun h j h1 h2 ↦ h j ⟨h1, h2⟩⟩]
    exact MeasurableSet.biInter (Finset.Icc 1 m).countable_toSet fun j hj ↦
      Filtration.piLE.mono (Finset.mem_Icc.mp hj).2 _
        (Filtration.adapted_piLE j (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  have hbound : ∀ m, (markovChainLaw ρ (witCoupledKernel s)) (B m) ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := fun m ↦ by
    induction m with
    | zero => simpa using (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    | succ k ih =>
      have hsplit : B (k + 1) = B k ∩ (fun ω ↦ ω (k + 1)) ⁻¹' {q | q.1 = q.2}ᶜ := by
        ext ω; simp only [B, mem_inter_iff, mem_preimage, mem_ofPred_eq, ← not_le,
          coupledMeetingTime_le_natCast_iff]; push Not; constructor
        · exact fun h ↦ ⟨fun j h1 h2 ↦ h j h1 (by omega), h (k + 1) (by omega) le_rfl⟩
        · rintro ⟨hk, hlast⟩ j h1 h2; rcases eq_or_lt_of_le h2 with rfl | hlt
          exacts [hlast, hk j h1 (Nat.lt_succ_iff.mp hlt)]
      rw [hsplit, Measure.markovChainLaw_inter_preimage_eval_succ ρ (witCoupledKernel s) k
        (hB_meas k) (measurableSet_eq_fun measurable_fst measurable_snd).compl]
      refine (setLIntegral_mono' (Filtration.le _ k _ (hB_meas k)) fun _ _ ↦ hoff _).trans ?_
      rw [setLIntegral_const]
      exact (mul_le_mul_of_nonneg_left ih zero_le).trans_eq
        (by rw [← ENNReal.ofReal_mul (by norm_num), pow_succ'])
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound n)

/-- Verification of `AssumptionA2` for any four-chain kernel `KCheckPair` whose first-pair
projection equals `witCoupledKernel l` at levels `4 ≤ l`. -/
theorem wit_assumptionA2_of_fst
    {KCheckPair : ℕ → Kernel ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))}
    [∀ l, IsMarkovKernel (KCheckPair l)]
    (hfst : ∀ l, 4 ≤ l → ∀ z, (KCheckPair l z).fst = witCoupledKernel l z.1) :
    AssumptionA2 3 witBaseChainLaw KCheckPair := by
  refine ⟨1, 3 / 4, zero_lt_one, by norm_num, by norm_num, fun n hn ↦ ?_, fun l n hl hn z ↦ ?_⟩
  · simpa [one_mul, witBaseChainLaw] using markovChainLaw_witCoupledKernel_tail (by norm_num) _ n
  · have hm : Measurable (fun (ω : FourSeq) m ↦ (ω m).1) :=
      measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)
    have hS : MeasurableSet {w : ℕ → TwoU | (n : ℕ∞) <
        coupledMeetingTime (fun m w' ↦ (w' m).1) (fun m w' ↦ (w' m).2) w} :=
      measurableSet_natCast_lt_coupledMeetingTime (measurable_coupledMeetingTime
        (fun m ↦ measurable_fst.comp (measurable_pi_apply m))
        (fun m ↦ measurable_snd.comp (measurable_pi_apply m))) n
    rw [show {ω : FourSeq | (n : ℕ∞) < coupledMeetingTime (fun m ω' ↦ (ω' m).1.1)
          (fun m ω' ↦ (ω' m).1.2) ω} = (fun ω m ↦ (ω m).1) ⁻¹'
        {w : ℕ → TwoU | (n : ℕ∞) < coupledMeetingTime (fun m w' ↦ (w' m).1)
          (fun m w' ↦ (w' m).2) w} from rfl,
      ← map_measureReal_apply hm hS, markovChainLaw_fourChain_map_fst (Measure.dirac z)
        (KCheckPair l) (witCoupledKernel l) (hfst l hl),
      Measure.fst, Measure.map_dirac' measurable_fst z]
    simpa [one_mul] using markovChainLaw_witCoupledKernel_tail (by omega : 1 ≤ l)
      (Measure.dirac z.1) n

private lemma measurable_prodComm4 : Measurable (Equiv.prodProdProdComm PS2 PS2 PS2 PS2) :=
  (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

private lemma fourChainLaggedInit_dirac_plus_eq (KBar : Kernel TwoU TwoU) [IsMarkovKernel KBar] :
    fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus))) KBar =
      ((KBar (witPlus, witPlus)).prod (Measure.dirac (witPlus, witPlus))).map
        (Equiv.prodProdProdComm PS2 PS2 PS2 PS2) := by
  let z₀ : FourU := ((witPlus, witPlus), (witPlus, witPlus))
  have hcomp : ∀ (κ : Kernel FourU FourU) z, κ ∘ₘ Measure.dirac z = κ z := fun κ z ↦ by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' z (κ.measurable_coe hs)]
  rw [fourChainLaggedInit_def, Measure.map_dirac' measurable_prodComm4 z₀,
    show Equiv.prodProdProdComm PS2 PS2 PS2 PS2 z₀ = z₀ from rfl, hcomp,
    Kernel.parallelComp_apply, Kernel.id_apply]

/-- Primary-pair initial law projection under `fourChainLaggedInit` at `witPlus`. -/
theorem fourChainLaggedInit_dirac_plus_apply_pair
    (KBar : Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
    [IsMarkovKernel KBar] {A : Set (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))}
    (hA : MeasurableSet A) :
    (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus))) KBar)
      {z | (z.1.1, z.2.1) ∈ A} = KBar (witPlus, witPlus) A := by
  have hm_pre : MeasurableSet {z : FourU | (z.1.1, z.2.1) ∈ A} :=
    hA.preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  rw [fourChainLaggedInit_dirac_plus_eq KBar, Measure.map_apply measurable_prodComm4 hm_pre,
    show (Equiv.prodProdProdComm PS2 PS2 PS2 PS2 ⁻¹' {z | (z.1.1, z.2.1) ∈ A}) = A ×ˢ Set.univ by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp, Measure.prod_prod, measure_univ, mul_one]

private lemma fourChainLaggedInit_dirac_plus_lag_compl (KBar : Kernel TwoU TwoU)
    [IsMarkovKernel KBar] :
    (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus))) KBar)
      {z | z.1.2 = witPlus ∧ z.2.2 = witPlus}ᶜ = 0 := by
  have hmL : MeasurableSet {z : FourU | z.1.2 = witPlus ∧ z.2.2 = witPlus} :=
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
  rw [measure_compl hmL (measure_ne_top _ _), measure_univ, fourChainLaggedInit_dirac_plus_eq KBar,
    Measure.map_apply measurable_prodComm4 hmL,
    show (Equiv.prodProdProdComm PS2 PS2 PS2 PS2 ⁻¹' {z | z.1.2 = witPlus ∧ z.2.2 = witPlus}) =
      Set.univ ×ˢ {(witPlus, witPlus)} by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [Prod.ext_iff],
    Measure.prod_prod, measure_univ, one_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (mem_singleton _), Pi.one_apply, tsub_self]

private lemma witStepSample_cross_diff_le {l : ℕ} (hl : 1 ≤ l) (u : PS2) :
    witUnif {t | witStepSample l u t ≠ witStepSample (l - 1) u t} ≤
      ENNReal.ofReal (1533 * witStepProb l) := by
  let a := witWPlus (l - 1) u; let p := witStepProb l
  let b := witWPlus (l - 1) u + witWMinus (l - 1) u; have hp0 := (witStepProb_bounds l).1
  have hw_m := (witWeights_prop (l - 1) u).2.1
  have hwa : witWPlus l u = a + 511 * p := by
    dsimp [a, p, witWPlus]; rw [witStepProb_pred hl]; ring
  have hwb : witWPlus l u + witWMinus l u = b + 1022 * p := by
    dsimp [b, p, witWPlus, witWMinus]; rw [witStepProb_pred hl]; ring
  have hsub : {t | witStepSample l u t ≠ witStepSample (l - 1) u t} ⊆
      Ico a (a + 511 * p) ∪ Ico b (b + 1022 * p) := fun t ht ↦ by
    by_contra hnot; simp only [mem_union, mem_Ico, not_or, not_and_or, not_le, not_lt] at hnot
    apply ht; dsimp only [witStepSample]
    change (if t < witWPlus l u then witPlus else
        if t < witWPlus l u + witWMinus l u then witMinus else witOrth) =
      (if t < a then witPlus else if t < b then witMinus else witOrth)
    rw [hwb, hwa]; split_ifs <;> try rfl
    all_goals rcases hnot with ⟨h1, h2⟩; rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> linarith
  refine ((measure_mono hsub).trans (Measure.restrict_apply_le _ _)).trans
    ((measure_union_le _ _).trans_eq ?_)
  rw [Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma witFourChainLaw_mem_witAtomSet4 (l m : ℕ) :
    (witFourChainLaw l) {ω | ω m ∉ witAtomSet4} = 0 := by
  have hmP : MeasurableSet (witAtomSet ×ˢ witAtomSet)ᶜ :=
    (measurableSet_witAtomSet.prod measurableSet_witAtomSet).compl
  rcases m with _ | j
  · have hsubA : witAtomSet4ᶜ ⊆
        {z : FourU | (z.1.1, z.2.1) ∈ (witAtomSet ×ˢ witAtomSet)ᶜ} ∪
          {z : FourU | z.1.2 = witPlus ∧ z.2.2 = witPlus}ᶜ := fun z hz ↦ by
      by_cases h1 : (z.1.1, z.2.1) ∈ witAtomSet ×ˢ witAtomSet
      · exact Or.inr fun ⟨h12, h22⟩ ↦ hz ⟨h1.1, by simp [h12, witAtomSet], h1.2,
          by simp [h22, witAtomSet]⟩
      · exact Or.inl h1
    have hP0 : (witCrossInitKernel l (witPlus, witPlus)) (witAtomSet ×ˢ witAtomSet)ᶜ = 0 := by
      rw [witCrossInitKernel, unifPushKernel_apply (measurable_witCrossInitFn l)]
      change (witUnif.map (fun t ↦ (witStepSample l witPlus t, witStepSample (l - 1) witPlus t)))
        (witAtomSet ×ˢ witAtomSet)ᶜ = 0
      rw [Measure.map_apply ((measurable_witStepSample_pt l witPlus).prodMk
          (measurable_witStepSample_pt (l - 1) witPlus)) hmP,
        show (fun t ↦ (witStepSample l witPlus t, witStepSample (l - 1) witPlus t)) ⁻¹'
          (witAtomSet ×ˢ witAtomSet)ᶜ = ∅ by ext; simp [witStepSample_mem], measure_empty]
    change (witFourChainLaw l) ((fun ω : FourSeq ↦ ω 0) ⁻¹' witAtomSet4ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_witAtomSet4.compl,
      witFourChainLaw, markovChainLaw_map_eval_zero]
    have hm := (measure_mono (μ := fourChainLaggedInit (Measure.dirac ((witPlus, witPlus),
      (witPlus, witPlus))) (witCrossInitKernel l)) hsubA).trans (measure_union_le _ _)
    rw [fourChainLaggedInit_dirac_plus_apply_pair _ hmP, hP0,
      fourChainLaggedInit_dirac_plus_lag_compl, zero_add] at hm
    exact le_antisymm hm zero_le
  · change (witFourChainLaw l) ((fun ω : FourSeq ↦ ω (j + 1)) ⁻¹' witAtomSet4ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply (j + 1)) measurableSet_witAtomSet4.compl,
      witFourChainLaw, markovChainLaw_map_eval_succ, Measure.bind_apply
      measurableSet_witAtomSet4.compl (witFourCoupledKernel l).aemeasurable]
    have h0 : ∀ z, witFourCoupledKernel l z witAtomSet4ᶜ = 0 := fun z ↦ by
      rw [witFourCoupledKernel, unifPushKernel_apply (measurable_witFourCoupledFn l)]
      change (witUnif.map (fun t ↦ ((witStepSample l z.1.1 t, witStepSample l z.1.2 t),
        (witStepSample (l - 1) z.2.1 t, witStepSample (l - 1) z.2.2 t)))) witAtomSet4ᶜ = 0
      rw [Measure.map_apply (((measurable_witStepSample_pt l z.1.1).prodMk
          (measurable_witStepSample_pt l z.1.2)).prodMk ((measurable_witStepSample_pt (l - 1)
          z.2.1).prodMk (measurable_witStepSample_pt (l - 1) z.2.2)))
          measurableSet_witAtomSet4.compl,
        show _ ⁻¹' witAtomSet4ᶜ = ∅ by ext; simp [witAtomSet4, witStepSample_mem], measure_empty]
    simp [h0]

/-- Repaired cross-level hypothesis `AssumptionA5Cross 3 witFourChainLaw dist witLyapunov 3 1`
(`β₂ = 3`, `ε = 1`, constant `C = 767`). -/
theorem witFourChainLaw_assumptionA5Cross :
    AssumptionA5Cross 3 witFourChainLaw dist witLyapunov 3 1 := by
  classical
  refine ⟨zero_lt_one, by norm_num, ⟨767, by norm_num, fun l hl ↦ ?_, fun l n hl hn ↦ ?_⟩,
    memLyapunovWeighted_dist_witLyapunov⟩
  · rw [show (3 : ℝ) * (2 + 1) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hΔ0 := (dyadicStep_pos l).le
    let B : Set FourU := crossLevelBall 767 (dyadicStep l ^ (3 : ℝ)) dist
    have hmB : MeasurableSet B := measurableSet_crossLevelBall _ _ continuous_dist.measurable
    have hneq_m : MeasurableSet {q : TwoU | q.1 ≠ q.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hsub : Bᶜ ⊆ {z : FourU | (z.1.1, z.2.1) ∈ {q : TwoU | q.1 ≠ q.2}} ∪
        {z : FourU | z.1.2 = witPlus ∧ z.2.2 = witPlus}ᶜ := fun z hz ↦ by
      by_cases hlag : z.1.2 = witPlus ∧ z.2.2 = witPlus
      · exact Or.inl fun heq ↦ hz (mem_crossLevelBall_iff.mpr ⟨by rw [heq, dist_self]; positivity,
          by rw [hlag.1, hlag.2, dist_self]; positivity⟩)
      · exact Or.inr hlag
    change (witFourChainLaw l).real ((fun ω : FourSeq ↦ ω 0) ⁻¹' Bᶜ) ≤ _
    rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) hmB.compl, witFourChainLaw,
      markovChainLaw_map_eval_zero]
    have h1 := (measure_mono (μ := fourChainLaggedInit (Measure.dirac ((witPlus, witPlus),
      (witPlus, witPlus))) (witCrossInitKernel l)) hsub).trans (measure_union_le _ _)
    rw [fourChainLaggedInit_dirac_plus_apply_pair _ hneq_m,
      fourChainLaggedInit_dirac_plus_lag_compl, add_zero, witCrossInitKernel,
      unifPushKernel_apply (measurable_witCrossInitFn l)] at h1
    dsimp only at h1
    rw [Measure.map_apply ((measurable_witStepSample_pt l witPlus).prodMk
      (measurable_witStepSample_pt (l - 1) witPlus)) hneq_m] at h1
    exact (h1.trans (witStepSample_cross_diff_le (by omega) witPlus)).trans
      (ENNReal.ofReal_le_ofReal (by rw [witStepProb]; linarith [pow_nonneg hΔ0 9]))
  · rw [show (3 : ℝ) * (2 + 1) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
    have hΔ0 := (dyadicStep_pos l).le
    have hstep_lt : 767 * dyadicStep l ^ (3 : ℝ) < 1 := by
      have hΔ4 : dyadicStep l ≤ 1 / 16 := by
        rw [dyadicStep_def]; have h := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (4 : ℕ))
          (pow_le_pow_right₀ (by norm_num) hl); norm_num at h; exact h
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h3 : dyadicStep l ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hΔ0 hΔ4 3
      linarith
    let B : Set FourU := crossLevelBall 767 (dyadicStep l ^ (3 : ℝ)) dist
    have hmB : MeasurableSet B := measurableSet_crossLevelBall _ _ continuous_dist.measurable
    let B_m : Set FourSeq := (fun ω ↦ ω m) ⁻¹' (B ∩ witAtomSet4)
    have hBm_pi : MeasurableSet[Filtration.piLE m] B_m :=
      Filtration.adapted_piLE m (hmB.inter measurableSet_witAtomSet4)
    have hstep_z : ∀ ω ∈ B_m,
        witFourCoupledKernel l (ω m) Bᶜ ≤ ENNReal.ofReal (767 * dyadicStep l ^ 9) :=
      fun ω ⟨hball, hat⟩ ↦ by
        have heq1 : (ω m).1.1 = (ω m).2.1 := by
          by_contra hne; linarith [(dist_bounds_of_mem_witAtomSet hat.1 hat.2.2.1).2 hne,
            (mem_crossLevelBall_iff.mp hball).1]
        have heq2 : (ω m).1.2 = (ω m).2.2 := by
          by_contra hne; linarith [(dist_bounds_of_mem_witAtomSet hat.2.1 hat.2.2.2).2 hne,
            (mem_crossLevelBall_iff.mp hball).2]
        rw [witFourCoupledKernel, unifPushKernel_apply (measurable_witFourCoupledFn l)]
        change (witUnif.map (fun t ↦ ((witStepSample l (ω m).1.1 t, witStepSample l (ω m).1.2 t),
          (witStepSample (l - 1) (ω m).2.1 t, witStepSample (l - 1) (ω m).2.2 t)))) Bᶜ ≤ _
        rw [Measure.map_apply (((measurable_witStepSample_pt l (ω m).1.1).prodMk
          (measurable_witStepSample_pt l (ω m).1.2)).prodMk ((measurable_witStepSample_pt (l - 1)
          (ω m).2.1).prodMk (measurable_witStepSample_pt (l - 1) (ω m).2.2))) hmB.compl]
        have hsub_t : (fun t ↦ ((witStepSample l (ω m).1.1 t, witStepSample l (ω m).1.2 t),
            (witStepSample (l - 1) (ω m).2.1 t, witStepSample (l - 1) (ω m).2.2 t))) ⁻¹' Bᶜ ⊆
            {t | witStepSample l (ω m).1.1 t ≠ witStepSample (l - 1) (ω m).1.1 t} ∪
            {t | witStepSample l (ω m).1.2 t ≠ witStepSample (l - 1) (ω m).1.2 t} := fun t ht ↦ by
          by_contra hnot; apply ht; simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
          refine mem_crossLevelBall_iff.mpr ⟨?_, ?_⟩
          · dsimp only; rw [← heq1, hnot.1, dist_self]; positivity
          · dsimp only; rw [← heq2, hnot.2, dist_self]; positivity
        have hp0 := (witStepProb_bounds l).1
        have h2 := ((measure_mono hsub_t).trans (measure_union_le _ _)).trans
          (add_le_add (witStepSample_cross_diff_le (by omega) _)
            (witStepSample_cross_diff_le (by omega) _))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
        exact h2.trans (ENNReal.ofReal_le_ofReal (by
          rw [witStepProb]; linarith [pow_nonneg hΔ0 9]))
    have h0 := (measure_mono (μ := witFourChainLaw l) (fun ω ⟨h1, h2⟩ ↦
      if ha : ω m ∈ witAtomSet4 then Or.inl ⟨⟨h2, ha⟩, h1⟩ else Or.inr ha :
      {ω : FourSeq | ω (m + 1) ∉ B ∧ ω m ∈ B} ⊆
        (B_m ∩ (fun ω ↦ ω (m + 1)) ⁻¹' Bᶜ) ∪ {ω | ω m ∉ witAtomSet4})).trans
      (measure_union_le _ _)
    rw [witFourChainLaw_mem_witAtomSet4 l m, add_zero, witFourChainLaw,
      Measure.markovChainLaw_inter_preimage_eval_succ _ _ m hBm_pi hmB.compl] at h0
    have h1 : (witFourChainLaw l) {ω | ω (m + 1) ∉ B ∧ ω m ∈ B} ≤
        ENNReal.ofReal (767 * dyadicStep l ^ 9) := by
      refine h0.trans ((setLIntegral_mono' (Filtration.le _ m _ hBm_pi) hstep_z).trans ?_)
      rw [setLIntegral_const]
      exact (mul_le_mul_of_nonneg_left ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        zero_le).trans_eq (mul_one _)
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- `witCrossInitKernel l` couples `witKernel l q.1` and `witKernel (l - 1) q.2`. -/
theorem witCrossInitKernel_isCoupling (l : ℕ)
    (q : PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :
    IsCoupling (witCrossInitKernel l q) (witKernel l q.1) (witKernel (l - 1) q.2) := by
  have h := unifPushKernel_prodMk_isCoupling (measurable_witStepSample_comp l measurable_fst)
    (measurable_witStepSample_comp (l - 1) measurable_snd) q
  rw [witKernel, unifPushKernel_apply (measurable_witStepSample l),
    witKernel, unifPushKernel_apply (measurable_witStepSample (l - 1))]; exact h

/-- `witFourCoupledKernel l` couples `witCoupledKernel l z.1` and `witCoupledKernel (l - 1) z.2`. -/
theorem witFourCoupledKernel_isCoupling (l : ℕ)
    (z : (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) :
    IsCoupling (witFourCoupledKernel l z) (witCoupledKernel l z.1)
      (witCoupledKernel (l - 1) z.2) := by
  have h := unifPushKernel_prodMk_isCoupling
    ((measurable_witStepSample_comp l (measurable_fst.comp measurable_fst)).prodMk
      (measurable_witStepSample_comp l (measurable_snd.comp measurable_fst)))
    ((measurable_witStepSample_comp (l - 1) (measurable_fst.comp measurable_snd)).prodMk
      (measurable_witStepSample_comp (l - 1) (measurable_snd.comp measurable_snd))) z
  rw [witCoupledKernel, unifPushKernel_apply (measurable_witCoupledFn l),
    witCoupledKernel, unifPushKernel_apply (measurable_witCoupledFn (l - 1))]; exact h

private lemma witLevelMeasure_ne_witTarget (l : ℕ) : witLevelMeasure l ≠ witTarget := fun h ↦ by
  have h1 := congrArg (fun μ : Measure PS2 ↦ μ {witOrth}) h
  have hL : witLevelMeasure l {witOrth} = ENNReal.ofReal (witWOrth l) := by
    simp [witLevelMeasure, witThree, Measure.dirac_apply' _ (measurableSet_singleton _),
      witAtoms_ne.2.1, witAtoms_ne.2.2]
  have hR : witTarget {witOrth} = 0 := by
    simp [witTarget, Measure.dirac_apply' _ (measurableSet_singleton _),
      witAtoms_ne.2.1, witAtoms_ne.2.2]
  rw [hL, hR] at h1
  exact (ENNReal.ofReal_pos.mpr (witWeights_prop l witPlus).2.2.1).ne' h1

private lemma variance_witTestObs_witTarget_pos : 0 < variance witTestObs witTarget := by
  have _ := isProbabilityMeasure_witTarget
  have hm0 := (isBoundedMeasurable_iff.mp
    (isBoundedLipschitz_iff.mp isBoundedLipschitz_witTestObs).1).1
  rw [variance_eq_sub (MemLp.of_bound hm0.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦
    (Real.norm_eq_abs _).trans_le (witTestObs_abs_le u))), witTarget_eq_witThree,
    integral_witThree (by norm_num) (by norm_num) le_rfl hm0]
  simp only [Pi.pow_apply]
  rw [integral_witThree (by norm_num) (by norm_num) le_rfl (hm0.pow_const 2),
    witTestObs_atoms.1, witTestObs_atoms.2.1]; norm_num

/-- **Joint non-vacuity on 4D `PhaseSpace (Fin 2)`**: `(A1)`–`(A4)` (`β₁ = 9`),
`AssumptionA5Cross` (`β₂ = 3`, `ε = 1`), and all coupling, faithfulness, non-degeneracy, and
unbounded-Lyapunov hypotheses hold simultaneously. -/
theorem exists_phaseSpace_fin2_joint_assumptions :
    ∃ (lStar : ℕ) (K : ℕ → Kernel (PhaseSpace (Fin 2)) (PhaseSpace (Fin 2)))
      (π_lvl : ℕ → Measure (PhaseSpace (Fin 2))) (π : Measure (PhaseSpace (Fin 2)))
      (KCheck : ℕ → Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      (KBar : ℕ → Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      (KCheckPair : ℕ → Kernel ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
        ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
          (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))))
      (PStar : Measure (ℕ → PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      (PLevel : ℕ → Measure (ℕ → (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))))
      (V : PhaseSpace (Fin 2) → ℝ) (φ₀ : PhaseSpace (Fin 2) → ℝ) (u₀ : PhaseSpace (Fin 2))
      (hKc : ∀ s, IsMarkovKernel (KCheck s)) (hKcp : ∀ l, IsMarkovKernel (KCheckPair l)),
      IsProbabilityMeasure π ∧ (∀ R : ℝ, ∃ u, R < V u) ∧
      (∀ l : ℕ, π_lvl l ≠ π) ∧ IsBoundedLipschitz dist φ₀ ∧ 0 < variance φ₀ π ∧
      AssumptionA1 lStar K π_lvl V ∧
      @AssumptionA2 _ _ lStar PStar KCheckPair hKcp ∧
      AssumptionA3 lStar K dist ∧
      AssumptionA4 lStar K π_lvl π 9 ∧
      AssumptionA5Cross lStar PLevel dist V 3 1 ∧
      (∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2)) ∧
      (∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0) ∧
      (∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2)) ∧
      (∀ l, lStar + 1 ≤ l → ∀ z,
        IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) ∧
      PStar = @markovChainLaw _ _ (laggedCoupledInit (Measure.dirac (u₀, u₀)) (K lStar))
        (KCheck lStar) (hKc lStar) ∧
      (∀ l, lStar + 1 ≤ l → PLevel l = @markovChainLaw _ _
        (fourChainLaggedInit (Measure.dirac ((u₀, u₀), (u₀, u₀))) (KBar l))
        (KCheckPair l) (hKcp l)) :=
  ⟨3, witKernel, witLevelMeasure, witTarget, witCoupledKernel, witCrossInitKernel,
    witFourCoupledKernel, witBaseChainLaw, witFourChainLaw, witLyapunov, witTestObs, witPlus,
    inferInstance, inferInstance, isProbabilityMeasure_witTarget, witLyapunov_unbounded,
    witLevelMeasure_ne_witTarget, isBoundedLipschitz_witTestObs, variance_witTestObs_witTarget_pos,
    wit_assumptionA1,
    wit_assumptionA2_of_fst (fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq),
    wit_assumptionA3, wit_assumptionA4, witFourChainLaw_assumptionA5Cross,
    fun s _ p ↦ witCoupledKernel_isCoupling s p, fun s _ u ↦ witCoupledKernel_diag s u,
    fun l _ q ↦ witCrossInitKernel_isCoupling l q,
    fun l _ z ↦ witFourCoupledKernel_isCoupling l z, rfl, fun _ _ ↦ rfl⟩

private lemma wit_dirac_prod_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (b : β) : (Measure.dirac a).prod (Measure.dirac b) = Measure.dirac (a, b) := by
  rw [Measure.dirac_prod, Measure.map_dirac' measurable_prodMk_left]

private lemma wit_endToEnd_nu (s : ℕ) (_ : 3 ≤ s) :
    IsCoupling ((Measure.dirac (if s = 3 then witPlus else witPlus)).prod
      (Measure.dirac (if s = 3 then witPlus else witPlus)))
      (Measure.dirac (if s = 3 then witPlus else witPlus))
      (Measure.dirac (if s = 3 then witPlus else witPlus)) :=
  isCoupling_prod _ _

private lemma wit_endToEnd_nuPair (l : ℕ) (_ : 4 ≤ l) :
    IsCoupling (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
      ((Measure.dirac (if l = 3 then witPlus else witPlus)).prod
        (Measure.dirac (if l = 3 then witPlus else witPlus)))
      ((Measure.dirac (if l - 1 = 3 then witPlus else witPlus)).prod
        (Measure.dirac (if l - 1 = 3 then witPlus else witPlus))) := by
  simp only [ite_self, wit_dirac_prod_dirac]; rw [← wit_dirac_prod_dirac]; exact isCoupling_prod _ _

private lemma wit_endToEnd_PStar :
    witBaseChainLaw = markovChainLaw (laggedCoupledInit
      ((Measure.dirac (if (3 : ℕ) = 3 then witPlus else witPlus)).prod
        (Measure.dirac (if (3 : ℕ) = 3 then witPlus else witPlus)))
      (witKernel 3)) (witCoupledKernel 3) := by
  simp [witBaseChainLaw, wit_dirac_prod_dirac]

private lemma wit_endToEnd_PLevel (l : ℕ) (_ : 4 ≤ l) :
    witFourChainLaw l = markovChainLaw
      (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
        (witCrossInitKernel l)) (witFourCoupledKernel l) := rfl

private lemma wit_endToEnd_mom :
    ∃ M₀ : ℝ, ∀ s : ℕ, 3 ≤ s →
      Integrable witLyapunov (Measure.dirac (if s = 3 then witPlus else witPlus)) ∧
      ∫ u, witLyapunov u ∂(Measure.dirac (if s = 3 then witPlus else witPlus)) ≤ M₀ := by
  have hmV : Measurable witLyapunov := (isLyapunovFun_iff.mp isLyapunovFun_witLyapunov).1
  refine ⟨witLyapunov witPlus, fun _ _ ↦ ?_⟩
  simp only [ite_self]
  refine ⟨?_, ?_⟩
  · rw [← Measure.map_dirac' (f := fun _ : Unit ↦ witPlus) measurable_const (),
      integrable_map_measure hmV.aestronglyMeasurable measurable_const.aemeasurable]
    exact integrable_const _
  · rw [← Measure.map_dirac' (f := fun _ : Unit ↦ witPlus) measurable_const (),
      integral_map measurable_const.aemeasurable hmV.aestronglyMeasurable]
    simp

private lemma wit_endToEnd_main :
    have _ : IsProbabilityMeasure witTarget := isProbabilityMeasure_witTarget
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF 3 p ∧
      let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ k : ℕ,
          Integrable (singleTermEstimator 3 p φ k) μ ∧
          ∫ ω, singleTermEstimator 3 p φ k ω ∂μ = measureEval witTarget φ ∧
          estimatorBias (singleTermEstimator 3 p φ k) (measureEval witTarget φ) μ = 0 ∧
          MemLp (singleTermEstimator 3 p φ k) 2 μ := by
  have _ := isProbabilityMeasure_witTarget
  have hA2 : AssumptionA2 3 witBaseChainLaw witFourCoupledKernel :=
    wit_assumptionA2_of_fst (fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq)
  exact prop_main_prop_diracInit (lStar := 3) (π_lvl := witLevelMeasure) (π := witTarget)
    (PStar := witBaseChainLaw) (PLevel := witFourChainLaw) (dtilde := dist) (V := witLyapunov)
    (β₁ := 9) (β₂ := 3) (ε := 1) witPlus witPlus
    wit_assumptionA1 hA2 wit_assumptionA3 wit_assumptionA4 witFourChainLaw_assumptionA5Cross
    wit_endToEnd_PStar wit_endToEnd_PLevel wit_endToEnd_nu wit_endToEnd_nuPair
    (fun l _ q ↦ witCrossInitKernel_isCoupling l q)
    (fun s _ p ↦ witCoupledKernel_isCoupling s p) (fun s _ u ↦ witCoupledKernel_diag s u)
    (fun l _ z ↦ witFourCoupledKernel_isCoupling l z)

private lemma wit_endToEnd_timeAvg :
    have _ : IsProbabilityMeasure witTarget := isProbabilityMeasure_witTarget
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF 3 p ∧
      let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator 3 p φ k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator 3 p φ k m ω ∂μ = measureEval witTarget φ ∧
          estimatorBias (timeAvgSingleTermEstimator 3 p φ k m) (measureEval witTarget φ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator 3 p φ k m) 2 μ := by
  have _ := isProbabilityMeasure_witTarget
  have hA2 : AssumptionA2 3 witBaseChainLaw witFourCoupledKernel :=
    wit_assumptionA2_of_fst (fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq)
  exact remark_time_avg_diracInit (lStar := 3) (π_lvl := witLevelMeasure) (π := witTarget)
    (PStar := witBaseChainLaw) (PLevel := witFourChainLaw) (dtilde := dist) (V := witLyapunov)
    (β₁ := 9) (β₂ := 3) (ε := 1) witPlus witPlus
    wit_assumptionA1 hA2 wit_assumptionA3 wit_assumptionA4 witFourChainLaw_assumptionA5Cross
    wit_endToEnd_PStar wit_endToEnd_PLevel wit_endToEnd_nu wit_endToEnd_nuPair
    (fun l _ q ↦ witCrossInitKernel_isCoupling l q)
    (fun s _ p ↦ witCoupledKernel_isCoupling s p) (fun s _ u ↦ witCoupledKernel_diag s u)
    (fun l _ z ↦ witFourCoupledKernel_isCoupling l z)

private lemma wit_endToEnd_mse {tol : ℝ} (htol : 0 < tol)
    (φ : PhaseSpace (Fin 2) → ℝ) (hφ : IsBoundedLipschitz dist φ) {k m : ℕ} (hk : k ≤ m) :
    have _ : IsProbabilityMeasure witTarget := isProbabilityMeasure_witTarget
    let p := geometricLevelPMF 3 2
    let μ_iid := multilevelIIDMeasure p witBaseChainLaw witFourChainLaw
    ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
      estimatorBias (avgTimeAvgEstimator 3 p φ k m M) (measureEval witTarget φ) μ_iid = 0 ∧
      meanSquaredError (avgTimeAvgEstimator 3 p φ k m M) (measureEval witTarget φ) μ_iid ≤
        tol ^ 2 ∧
      Integrable (totalReplicateCost 3 M) μ_iid ∧
      ∫ ω, totalReplicateCost 3 M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2) := by
  have _ := isProbabilityMeasure_witTarget
  have hA2 : AssumptionA2 3 witBaseChainLaw witFourCoupledKernel :=
    wit_assumptionA2_of_fst (fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq)
  exact avgTimeAvgEstimator_mse_and_expected_cost_le
    (lStar := 3) (π_lvl := witLevelMeasure) (π := witTarget) (PStar := witBaseChainLaw)
    (PLevel := witFourChainLaw) (dtilde := dist) (V := witLyapunov) (β₁ := 9) (β₂ := 3) (ε := 1)
    wit_assumptionA1 hA2 wit_assumptionA3 wit_assumptionA4 witFourChainLaw_assumptionA5Cross
    wit_endToEnd_PStar wit_endToEnd_PLevel wit_endToEnd_nu wit_endToEnd_nuPair
    (fun l _ q ↦ witCrossInitKernel_isCoupling l q)
    (fun s _ p ↦ witCoupledKernel_isCoupling s p) (fun s _ u ↦ witCoupledKernel_diag s u)
    (fun l _ z ↦ witFourCoupledKernel_isCoupling l z) wit_endToEnd_mom
    (by norm_num) (by norm_num) htol hφ hk

private lemma wit_endToEnd_highProb :
    have _ : IsProbabilityMeasure witTarget := isProbabilityMeasure_witTarget
    let p := geometricLevelPMF 3 (min (9 : ℝ) (3 / 2))
    let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
    IsPositiveLevelPMF 3 p ∧ IsProbabilityMeasure μ ∧
      (∀ δ > 0, ∃ K_bd > 0, μ.real {ω | K_bd < singleReplicateCost 3 ω} ≤ δ) ∧
      ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ {k m : ℕ}, k ≤ m →
        Integrable (timeAvgSingleTermEstimator 3 p φ k m) μ ∧
        ∫ ω, timeAvgSingleTermEstimator 3 p φ k m ω ∂μ = measureEval witTarget φ ∧
        estimatorBias (timeAvgSingleTermEstimator 3 p φ k m) (measureEval witTarget φ) μ = 0 ∧
        MemLp (timeAvgSingleTermEstimator 3 p φ k m) 2 μ := by
  have _ := isProbabilityMeasure_witTarget
  have hA2 : AssumptionA2 3 witBaseChainLaw witFourCoupledKernel :=
    wit_assumptionA2_of_fst (fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq)
  exact timeAvg_high_prob_finite_cost_and_variance
    (lStar := 3) (π_lvl := witLevelMeasure) (π := witTarget) (PStar := witBaseChainLaw)
    (PLevel := witFourChainLaw) (dtilde := dist) (V := witLyapunov) (β₁ := 9) (β₂ := 3) (ε := 1)
    wit_assumptionA1 hA2 wit_assumptionA3 wit_assumptionA4 witFourChainLaw_assumptionA5Cross
    wit_endToEnd_PStar wit_endToEnd_PLevel wit_endToEnd_nu wit_endToEnd_nuPair
    (fun l _ q ↦ witCrossInitKernel_isCoupling l q)
    (fun s _ p ↦ witCoupledKernel_isCoupling s p) (fun s _ u ↦ witCoupledKernel_diag s u)
    (fun l _ z ↦ witFourCoupledKernel_isCoupling l z) wit_endToEnd_mom

/-- **Simultaneous end-to-end instantiation on `PhaseSpace (Fin 2)`**: the non-degenerate witness
system jointly satisfies `prop_main_prop_diracInit`, `remark_time_avg_diracInit`,
`avgTimeAvgEstimator_mse_and_expected_cost_le` at `rate = 2` (`1 < 2 < 2 * min 9 (3 / 2) = 3`),
and `timeAvg_high_prob_finite_cost_and_variance`. -/
theorem phaseSpace_fin2_witness_endToEnd :
    have _ : IsProbabilityMeasure witTarget := isProbabilityMeasure_witTarget
    (∀ R : ℝ, ∃ u, R < witLyapunov u) ∧
    (∀ l : ℕ, witLevelMeasure l ≠ witTarget) ∧
    0 < variance witTestObs witTarget ∧
    (∃ p : ℕ → ℝ, IsPositiveLevelPMF 3 p ∧
      let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ k : ℕ,
          Integrable (singleTermEstimator 3 p φ k) μ ∧
          ∫ ω, singleTermEstimator 3 p φ k ω ∂μ = measureEval witTarget φ ∧
          estimatorBias (singleTermEstimator 3 p φ k) (measureEval witTarget φ) μ = 0 ∧
          MemLp (singleTermEstimator 3 p φ k) 2 μ) ∧
    (∃ p : ℕ → ℝ, IsPositiveLevelPMF 3 p ∧
      let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
      IsProbabilityMeasure μ ∧
        ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator 3 p φ k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator 3 p φ k m ω ∂μ = measureEval witTarget φ ∧
          estimatorBias (timeAvgSingleTermEstimator 3 p φ k m) (measureEval witTarget φ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator 3 p φ k m) 2 μ) ∧
    (∀ {tol : ℝ}, 0 < tol → ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ →
      ∀ {k m : ℕ}, k ≤ m →
        let p := geometricLevelPMF 3 2
        let μ_iid := multilevelIIDMeasure p witBaseChainLaw witFourChainLaw
        ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
          estimatorBias (avgTimeAvgEstimator 3 p φ k m M) (measureEval witTarget φ) μ_iid = 0 ∧
          meanSquaredError (avgTimeAvgEstimator 3 p φ k m M) (measureEval witTarget φ) μ_iid ≤
            tol ^ 2 ∧
          Integrable (totalReplicateCost 3 M) μ_iid ∧
          ∫ ω, totalReplicateCost 3 M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2)) ∧
    (let p := geometricLevelPMF 3 (min (9 : ℝ) (3 / 2))
     let μ := multilevelMeasure p witBaseChainLaw witFourChainLaw
     IsPositiveLevelPMF 3 p ∧ IsProbabilityMeasure μ ∧
       (∀ δ > 0, ∃ K_bd > 0, μ.real {ω | K_bd < singleReplicateCost 3 ω} ≤ δ) ∧
       ∀ (φ : PhaseSpace (Fin 2) → ℝ), IsBoundedLipschitz dist φ → ∀ {k m : ℕ}, k ≤ m →
         Integrable (timeAvgSingleTermEstimator 3 p φ k m) μ ∧
         ∫ ω, timeAvgSingleTermEstimator 3 p φ k m ω ∂μ = measureEval witTarget φ ∧
         estimatorBias (timeAvgSingleTermEstimator 3 p φ k m) (measureEval witTarget φ) μ = 0 ∧
         MemLp (timeAvgSingleTermEstimator 3 p φ k m) 2 μ) :=
  ⟨witLyapunov_unbounded, witLevelMeasure_ne_witTarget, variance_witTestObs_witTarget_pos,
    wit_endToEnd_main, wit_endToEnd_timeAvg, fun {_} htol φ hφ {_ _} hk ↦
      wit_endToEnd_mse htol φ hφ hk,
    wit_endToEnd_highProb⟩

end WitnessConstruction

end Papers.arxiv_2206_07202
