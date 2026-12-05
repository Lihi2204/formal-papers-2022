module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_00875.InvolutionTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Application II: Continuous-Time Markov Master Equation

This module formalizes Application II of Domingos S. P. Salazar, *Lower bound for entropy
production rate in stochastic systems far from equilibrium* (`arXiv:2204.00875v1`, Section
"Application II: master equation", Eqs. (18)–(23), and Fig. 1).

## Main declarations

* `Papers.arxiv_2204_00875.DirectedEdge`, `Papers.arxiv_2204_00875.edgeFlip`: off-diagonal
  directed transition graph `S = {(i, j) | i ≠ j}` with edge-reversal involution `m(i, j) = (j, i)`.
* `Papers.arxiv_2204_00875.masterEqRHS`, `Papers.arxiv_2204_00875.jumpActivity`,
  `Papers.arxiv_2204_00875.probCurrent`, `Papers.arxiv_2204_00875.currentGraphWeight`,
  `Papers.arxiv_2204_00875.schnakenbergEntropyRate`, `Papers.arxiv_2204_00875.edgeJumpPMF`:
  master-equation dynamics (Eq. (18)), Schnakenberg entropy production rate (Eq. (19)), edge-jump
  distribution `P_{ij} = W_{ij} p_j / z` (Eq. (20)), and normalized current weight `w` (Eq. (22)).
* `Papers.arxiv_2204_00875.tvDistHalf_edgeJumpPMF_eq_currentGraphWeight`,
  `Papers.arxiv_2204_00875.toReal_klDiv_edgeJumpPMF_eq_schnakenberg_div`,
  `Papers.arxiv_2204_00875.schnakenbergEntropyRate_div_ge_involutionKLBound`,
  `Papers.arxiv_2204_00875.schnakenbergEntropyRate_div_ge_quartic`: exact identifications
  `Δ(P, P') = w` and `D(P ‖ P') = \overline{\pi} / z`, the master-equation bound
  `\overline{\pi} / z ≥ B(w)` (Eq. (21)), and its fourth-order minorant (Eq. (23)).
* `Papers.arxiv_2204_00875.twoLevel_infTemp_saturation`,
  `Papers.arxiv_2204_00875.exists_counterexample_eq23_unscaled`: infinite-temperature two-level
  saturation and counterexample showing the missing `1 / z` factor in Eq. (23).
* `Papers.arxiv_2204_00875.fig1Rate`, `Papers.arxiv_2204_00875.fig1Prob`,
  `Papers.arxiv_2204_00875.hasDerivAt_fig1Prob`, `Papers.arxiv_2204_00875.fig1_bound_holds`,
  `Papers.arxiv_2204_00875.fig1_twoLevel_saturation`: analytical trajectories for Fig. 1.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`):
* Eqs. (18)–(20): `DirectedEdge`, `edgeFlip`, `masterEqRHS`, `jumpActivity`,
  `schnakenbergEntropyRate`, `edgeJumpPMF`.
* Eqs. (21)–(22): `probCurrent`, `currentGraphWeight`,
  `tvDistHalf_edgeJumpPMF_eq_currentGraphWeight`, `currentGraphWeight_le_one`,
  `toReal_klDiv_edgeJumpPMF_eq_schnakenberg_div`,
  `schnakenbergEntropyRate_div_ge_involutionKLBound`.
* Eq. (23) and two-level saturation: `schnakenbergEntropyRate_div_ge_quartic`,
  `twoLevel_infTemp_jumpActivity`, `twoLevel_infTemp_currentGraphWeight`,
  `twoLevel_infTemp_saturation`, `exists_counterexample_eq23_unscaled`.
* Fig. 1 (`a.`, `b.`, `c.`): `fig1Rate`, `fig1Prob`, `hasDerivAt_fig1Prob`,
  `jumpActivity_fig1`, `fig1_bound_holds`, `fig1_twoLevel_saturation`.

## Formalization Notes

In `paper.tex:231`, Eq. (23) drops the `1 / z` factor from Eq. (21) and writes
`\overline{\pi} ≥ B(w)`. `exists_counterexample_eq23_unscaled` exhibits an explicit two-state
system (`W_{01} = W_{10} = 1/2`, `p = (3/4, 1/4)`, `z = 1/2`) where `\overline{\pi} < B(w)` while
the scaled inequality `\overline{\pi} / z ≥ B(w)` holds with equality.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

/-! ### Directed Markov graph and master equation setup (Eqs. (18)–(20)) -/

section Setup

/-- Off-diagonal directed transitions `S = {(i, j) | i, j ∈ Fin N, i ≠ j}` (`paper.tex:190`). -/
abbrev DirectedEdge (N : ℕ) : Type := { e : Fin N × Fin N // e.1 ≠ e.2 }

/-- Edge-reversal involution `m(i, j) = (j, i)` on `DirectedEdge N` (`paper.tex:208`). -/
def edgeFlip {N : ℕ} (e : DirectedEdge N) : DirectedEdge N := ⟨(e.1.2, e.1.1), e.2.symm⟩

/-- Definitional unfolding of `edgeFlip`. -/
theorem edgeFlip_def {N : ℕ} (e : DirectedEdge N) :
    edgeFlip e = ⟨(e.1.2, e.1.1), e.2.symm⟩ := by rfl

/-- `edgeFlip` is an involution on `DirectedEdge N`. -/
@[simp]
theorem edgeFlip_involutive (N : ℕ) : Function.Involutive (edgeFlip (N := N)) := fun ⟨⟨_, _⟩, _⟩ ↦
  rfl

/-- Applying `edgeFlip` twice returns the original directed edge. -/
@[simp]
theorem edgeFlip_edgeFlip {N : ℕ} (e : DirectedEdge N) : edgeFlip (edgeFlip e) = e :=
  edgeFlip_involutive N e

/-- Right-hand side `∑_j (W_{ij} p_j - W_{ji} p_i)` of the master equation (Eq. (18)). -/
def masterEqRHS {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, (W i j * p j - W j i * p i)

/-- Definitional unfolding of `masterEqRHS`. -/
theorem masterEqRHS_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i : Fin N) :
    masterEqRHS W p i = ∑ j : Fin N, (W i j * p j - W j i * p i) := by rfl

/-- Dynamical activity / total jump rate `z = ∑_{i ≠ j} W_{ij} p_j` (Eq. (20)). -/
def jumpActivity {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2

/-- Definitional unfolding of `jumpActivity`. -/
theorem jumpActivity_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) :
    jumpActivity W p = ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 := by rfl

/-- Nonnegativity of `jumpActivity` when rates and state probabilities are nonnegative. -/
theorem jumpActivity_nonneg {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) : 0 ≤ jumpActivity W p :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hW e.1.1 e.1.2) (hp e.1.2)

/-- Probability current `J_{ij} = W_{ij} p_j - W_{ji} p_i` (`paper.tex:212`). -/
def probCurrent {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i j : Fin N) : ℝ :=
  W i j * p j - W j i * p i

/-- Definitional unfolding of `probCurrent`. -/
theorem probCurrent_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i j : Fin N) :
    probCurrent W p i j = W i j * p j - W j i * p i := by rfl

/-- Antisymmetry of probability current: `J_{ji} = -J_{ij}`. -/
theorem probCurrent_skew {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i j : Fin N) :
    probCurrent W p j i = -probCurrent W p i j := by simp [probCurrent_def]

/-- Normalized current weight `w = (1 / 2) ∑_{i ≠ j} |J_{ij}| / z` (Eqs. (21)–(22)). -/
noncomputable def currentGraphWeight {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : DirectedEdge N, |probCurrent W p e.1.1 e.1.2| / jumpActivity W p

/-- Definitional unfolding of `currentGraphWeight`. -/
theorem currentGraphWeight_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) :
    currentGraphWeight W p =
      (1 / 2 : ℝ) * ∑ e : DirectedEdge N, |probCurrent W p e.1.1 e.1.2| / jumpActivity W p := by
  rfl

/-- Nonnegativity of `currentGraphWeight` when rates and probabilities are nonnegative. -/
theorem currentGraphWeight_nonneg {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) : 0 ≤ currentGraphWeight W p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (abs_nonneg _) (jumpActivity_nonneg W p hW hp))

/-- Schnakenberg entropy production rate `\overline{\pi}` (Eq. (19)). -/
noncomputable def schnakenbergEntropyRate {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : DirectedEdge N, (W e.1.2 e.1.1 * p e.1.1 - W e.1.1 e.1.2 * p e.1.2) *
    Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2))

/-- Definitional unfolding of `schnakenbergEntropyRate`. -/
theorem schnakenbergEntropyRate_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) :
    schnakenbergEntropyRate W p =
      (1 / 2 : ℝ) * ∑ e : DirectedEdge N, (W e.1.2 e.1.1 * p e.1.1 - W e.1.1 e.1.2 * p e.1.2) *
        Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2)) := by rfl

/-- Normalization of the off-diagonal jump weights `∑_{i ≠ j} W_{ij} p_j / z = 1` (Eq. (20)). -/
theorem sum_ofReal_edgeJump_eq_one {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    ∑ e : DirectedEdge N, ENNReal.ofReal (W e.1.1 e.1.2 * p e.1.2 / jumpActivity W p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦
      div_nonneg (mul_nonneg (hW e.1.1 e.1.2) (hp e.1.2)) hz.le,
    ← Finset.sum_div, ← jumpActivity_def, div_self hz.ne', ENNReal.ofReal_one]

/-- Edge-jump probability distribution `P(i, j) = W_{ij} p_j / z` on `DirectedEdge N` (Eq. (20)). -/
noncomputable def edgeJumpPMF {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    PMF (DirectedEdge N) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (W e.1.1 e.1.2 * p e.1.2 / jumpActivity W p))
    (sum_ofReal_edgeJump_eq_one W p hW hp hz)

/-- Definitional unfolding of `edgeJumpPMF`. -/
theorem edgeJumpPMF_def {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    edgeJumpPMF W p hW hp hz =
      PMF.ofFintype (fun e ↦ ENNReal.ofReal (W e.1.1 e.1.2 * p e.1.2 / jumpActivity W p))
        (sum_ofReal_edgeJump_eq_one W p hW hp hz) := by rfl

/-- Pointwise mass formula `edgeJumpPMF W p hW hp hz e = ENNReal.ofReal (W_{ij} p_j / z)`. -/
@[simp]
theorem edgeJumpPMF_apply {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) (e : DirectedEdge N) :
    edgeJumpPMF W p hW hp hz e = ENNReal.ofReal (W e.1.1 e.1.2 * p e.1.2 / jumpActivity W p) := by
  rw [edgeJumpPMF_def, PMF.ofFintype_apply]

end Setup

/-! ### Master-equation KL–TV identities and lower bounds (Eqs. (21)–(23)) -/

section Bounds

private lemma edgeJumpPMF_toReal_apply {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) (e : DirectedEdge N) :
    (edgeJumpPMF W p hW hp hz e).toReal = W e.1.1 e.1.2 * p e.1.2 / jumpActivity W p := by
  rw [edgeJumpPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (hW e.1.1 e.1.2) (hp e.1.2)) hz.le)]

/-- Normalized total variation `Δ(P, P')` equals the current weight `w` (Eq. (21)). -/
theorem tvDistHalf_edgeJumpPMF_eq_currentGraphWeight {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    tvDistHalf (edgeJumpPMF W p hW hp hz).toMeasure
      ((edgeJumpPMF W p hW hp hz).map edgeFlip).toMeasure = currentGraphWeight W p := by
  rw [tvDistHalf_pmf_eq_half_sum, currentGraphWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pmf_map_involutive_apply _ (edgeFlip_involutive N), edgeJumpPMF_toReal_apply,
    edgeJumpPMF_toReal_apply, edgeFlip_def, ← sub_div, ← probCurrent_def, abs_div, abs_of_pos hz]

/-- Upper bound `w ≤ 1` on the normalized current weight (Eq. (22)). -/
theorem currentGraphWeight_le_one {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    currentGraphWeight W p ≤ 1 := by
  rw [← tvDistHalf_edgeJumpPMF_eq_currentGraphWeight W p hW hp hz]
  exact tvDistHalf_le_one _ _

private lemma edgeJumpPMF_apply_eq_zero_iff {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) (e : DirectedEdge N) :
    edgeJumpPMF W p hW hp hz e = 0 ↔ W e.1.1 e.1.2 * p e.1.2 = 0 := by
  rw [edgeJumpPMF_apply, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ le_antisymm ((div_nonpos_iff.mp h).resolve_left
      (fun h' ↦ not_lt_of_ge h'.2 hz)).1 (mul_nonneg (hW e.1.1 e.1.2) (hp e.1.2)),
    fun h ↦ by simp [h]⟩

private lemma edgeJumpPMF_ac_of_rev {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    (edgeJumpPMF W p hW hp hz).toMeasure ≪
      ((edgeJumpPMF W p hW hp hz).map edgeFlip).toMeasure := by
  rw [pmf_toMeasure_ac_iff]
  intro e hmap0
  rw [pmf_map_involutive_apply _ (edgeFlip_involutive N),
    edgeJumpPMF_apply_eq_zero_iff, edgeFlip_def] at hmap0
  exact (edgeJumpPMF_apply_eq_zero_iff W p hW hp hz e).mpr ((hrev e).mpr hmap0)

/-- Under bidirectional jump positivity, `klDiv P P' ≠ ∞` on `DirectedEdge N`. -/
theorem klDiv_edgeJumpPMF_ne_top {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    klDiv (edgeJumpPMF W p hW hp hz).toMeasure
      ((edgeJumpPMF W p hW hp hz).map edgeFlip).toMeasure ≠ ∞ := by
  let P := edgeJumpPMF W p hW hp hz
  let Q := P.map edgeFlip
  refine klDiv_ne_top (edgeJumpPMF_ac_of_rev W p hW hp hz hrev) ?_
  refine (integrable_const (∑ x : DirectedEdge N, ‖llr P.toMeasure Q.toMeasure x‖)).mono'
    (measurable_of_countable_top _).aestronglyMeasurable (ae_of_all _ fun e ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e))

/-- KL divergence identity `D(P ‖ P') = \overline{\pi} / z` (`paper.tex:213`). -/
theorem toReal_klDiv_edgeJumpPMF_eq_schnakenberg_div {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    (klDiv (edgeJumpPMF W p hW hp hz).toMeasure
      ((edgeJumpPMF W p hW hp hz).map edgeFlip).toMeasure).toReal =
      schnakenbergEntropyRate W p / jumpActivity W p := by
  let P := edgeJumpPMF W p hW hp hz
  let Q := P.map edgeFlip
  have hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞ := klDiv_edgeJumpPMF_ne_top W p hW hp hz hrev
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  rw [toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_tsum P _ hint, tsum_fintype]
  have hterm : ∀ e : DirectedEdge N, (P e).toReal • llr P.toMeasure Q.toMeasure e =
      (W e.1.1 e.1.2 * p e.1.2 *
        Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1))) /
        jumpActivity W p := fun e ↦ by
    simp only [smul_eq_mul]
    by_cases he : W e.1.1 e.1.2 * p e.1.2 = 0
    · have hPe0 : P e = 0 := (edgeJumpPMF_apply_eq_zero_iff W p hW hp hz e).mpr he
      simp [hPe0, he]
    · have hQe : Q e ≠ 0 := by
        rw [pmf_map_involutive_apply _ (edgeFlip_involutive N),
          ne_eq, edgeJumpPMF_apply_eq_zero_iff, edgeFlip_def]
        exact fun h ↦ he ((hrev e).mpr h)
      rw [llr_def]; dsimp only
      rw [toReal_rnDeriv_pmf P Q hQe, pmf_map_involutive_apply _ (edgeFlip_involutive N),
        edgeJumpPMF_toReal_apply, edgeJumpPMF_toReal_apply, edgeFlip_def,
        div_div_div_cancel_right₀ hz.ne', div_mul_eq_mul_div]
  simp_rw [hterm, ← Finset.sum_div]
  rw [schnakenbergEntropyRate_def, mul_div_assoc]
  have hflip_sum :
      ∑ e : DirectedEdge N, W e.1.2 e.1.1 * p e.1.1 *
        Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2)) =
      ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 *
        Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1)) :=
    Equiv.sum_comp (edgeFlip_involutive N).toPerm
      (fun e : DirectedEdge N ↦ W e.1.1 e.1.2 * p e.1.2 *
        Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1)))
  have hdouble :
      (2 : ℝ) * ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 *
        Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1)) =
      ∑ e : DirectedEdge N, (W e.1.2 e.1.1 * p e.1.1 - W e.1.1 e.1.2 * p e.1.2) *
        Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2)) := by
    calc (2 : ℝ) * ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 *
          Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1))
        = (∑ e : DirectedEdge N, W e.1.2 e.1.1 * p e.1.1 *
            Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2))) +
          ∑ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 *
            Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1)) := by
          rw [hflip_sum]; ring
      _ = ∑ e : DirectedEdge N, (W e.1.2 e.1.1 * p e.1.1 - W e.1.1 e.1.2 * p e.1.2) *
            Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hlog : Real.log ((W e.1.1 e.1.2 * p e.1.2) / (W e.1.2 e.1.1 * p e.1.1)) =
              -Real.log ((W e.1.2 e.1.1 * p e.1.1) / (W e.1.1 e.1.2 * p e.1.2)) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog]; ring
  rw [← hdouble, mul_div_assoc, ← mul_assoc]
  norm_num

/-- Unconditional extended-nonnegative master-equation lower bound:
`eInvolutionKLBound (currentGraphWeight W p) ≤ klDiv P P'`. -/
theorem eInvolutionKLBound_le_klDiv_edgeJumpPMF {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p) :
    eInvolutionKLBound (currentGraphWeight W p) ≤
      klDiv (edgeJumpPMF W p hW hp hz).toMeasure
        ((edgeJumpPMF W p hW hp hz).map edgeFlip).toMeasure := by
  rw [← tvDistHalf_edgeJumpPMF_eq_currentGraphWeight W p hW hp hz]
  exact eInvolutionKLBound_tvDistHalf_le_klDiv_pmf
    (edgeJumpPMF W p hW hp hz) (edgeFlip_involutive N)

/-- **Master-equation entropy production rate lower bound (Eq. (21))**:
`\overline{\pi} / z ≥ B(w) = 2 w \tanh^{-1}(w)`. -/
theorem schnakenbergEntropyRate_div_ge_involutionKLBound {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    involutionKLBound (currentGraphWeight W p) ≤
      schnakenbergEntropyRate W p / jumpActivity W p := by
  rw [← toReal_klDiv_edgeJumpPMF_eq_schnakenberg_div W p hW hp hz hrev,
    ← tvDistHalf_edgeJumpPMF_eq_currentGraphWeight W p hW hp hz]
  exact involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (edgeJumpPMF W p hW hp hz)
    (edgeFlip_involutive N) (klDiv_edgeJumpPMF_ne_top W p hW hp hz hrev)

/-- Under bidirectional jump positivity, `currentGraphWeight W p < 1`. -/
theorem currentGraphWeight_lt_one {N : ℕ} (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    currentGraphWeight W p < 1 := by
  rw [← tvDistHalf_edgeJumpPMF_eq_currentGraphWeight W p hW hp hz]
  refine tvDistHalf_lt_one_of_ac (edgeJumpPMF W p hW hp hz) (edgeFlip_involutive N) fun e he0 ↦ ?_
  rw [edgeJumpPMF_apply_eq_zero_iff] at he0
  exact (edgeJumpPMF_apply_eq_zero_iff W p hW hp hz (edgeFlip e)).mpr ((hrev e).mp he0)

/-- **Fourth-order near-equilibrium lower bound (Eq. (23))**:
`2 w^2 + (2 / 3) w^4 ≤ \overline{\pi} / z`. -/
theorem schnakenbergEntropyRate_div_ge_quartic {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 ≤ p i) (hz : 0 < jumpActivity W p)
    (hrev : ∀ e : DirectedEdge N, W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) :
    2 * currentGraphWeight W p ^ 2 + (2 / 3 : ℝ) * currentGraphWeight W p ^ 4 ≤
      schnakenbergEntropyRate W p / jumpActivity W p :=
  (two_mul_sq_add_two_thirds_pow_four_le_involutionKLBound
    ⟨by linarith [currentGraphWeight_nonneg W p hW hp],
      currentGraphWeight_lt_one W p hW hp hz hrev⟩).trans
    (schnakenbergEntropyRate_div_ge_involutionKLBound W p hW hp hz hrev)

end Bounds

/-! ### Two-level infinite-temperature saturation and Eq. (23) erratum -/

section TwoLevelAndErratum

private lemma sum_directedEdge_two (f : DirectedEdge 2 → ℝ) :
    ∑ e : DirectedEdge 2, f e = f ⟨(0, 1), by decide⟩ + f ⟨(1, 0), by decide⟩ := by
  let e01 : DirectedEdge 2 := ⟨(0, 1), by decide⟩
  let e10 : DirectedEdge 2 := ⟨(1, 0), by decide⟩
  have huniv : (Finset.univ : Finset (DirectedEdge 2)) = {e01, e10} := by
    ext ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [e01, e10]
  rw [huniv, Finset.sum_pair (by decide)]

/-- Dynamical activity `z = 1` for the two-level infinite-temperature system (`paper.tex:224`). -/
theorem twoLevel_infTemp_jumpActivity (W : Fin 2 → Fin 2 → ℝ)
    (h01 : W 0 1 = 1) (h10 : W 1 0 = 1) (q : ℝ) :
    jumpActivity W ![q, 1 - q] = 1 := by
  rw [jumpActivity_def, sum_directedEdge_two]
  simp [h01, h10]

/-- Current weight `w = 2 q - 1` for the two-level infinite-temperature system with
`q ∈ (1 / 2, 1)` (`paper.tex:224`). -/
theorem twoLevel_infTemp_currentGraphWeight (W : Fin 2 → Fin 2 → ℝ)
    (h01 : W 0 1 = 1) (h10 : W 1 0 = 1) {q : ℝ} (hq : q ∈ Ioo (1 / 2 : ℝ) 1) :
    currentGraphWeight W ![q, 1 - q] = 2 * q - 1 := by
  rw [currentGraphWeight_def, twoLevel_infTemp_jumpActivity W h01 h10 q, sum_directedEdge_two]
  simp only [probCurrent_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h01, h10, one_mul, div_one]
  rw [abs_of_nonpos (by linarith [hq.1]), abs_of_nonneg (by linarith [hq.1])]
  ring

/-- Nonnegativity `0 ≤ W i j` for the two-level infinite-temperature transition matrix. -/
theorem twoLevel_infTemp_rate_nonneg (W : Fin 2 → Fin 2 → ℝ)
    (h01 : W 0 1 = 1) (h10 : W 1 0 = 1) (h00 : W 0 0 = 0) (h11 : W 1 1 = 0)
    (i j : Fin 2) : 0 ≤ W i j := by
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- **Exact two-level saturation at infinite temperature (`paper.tex:224–226`)**:
`\overline{\pi} = B(w)` for `p = ![q, 1 - q]` with `q ∈ (1 / 2, 1)` and `W_{01} = W_{10} = 1`. -/
theorem twoLevel_infTemp_saturation (W : Fin 2 → Fin 2 → ℝ)
    (h01 : W 0 1 = 1) (h10 : W 1 0 = 1) {q : ℝ} (hq : q ∈ Ioo (1 / 2 : ℝ) 1) :
    schnakenbergEntropyRate W ![q, 1 - q] =
      involutionKLBound (currentGraphWeight W ![q, 1 - q]) := by
  rw [twoLevel_infTemp_currentGraphWeight W h01 h10 hq, schnakenbergEntropyRate_def,
    sum_directedEdge_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, h10, one_mul]
  have hlog : Real.log ((1 - q) / q) = -Real.log (q / (1 - q)) := by
    rw [← Real.log_inv, inv_div]
  have hw_mem : 2 * q - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hrat : (1 + (2 * q - 1)) / (1 - (2 * q - 1)) = q / (1 - q) := by
    rw [show 1 + (2 * q - 1) = 2 * q by ring, show 1 - (2 * q - 1) = 2 * (1 - q) by ring]
    exact mul_div_mul_left q (1 - q) (by norm_num)
  rw [hlog, involutionKLBound_eq_mul_log_div hw_mem, hrat]
  ring

/-- **Erratum counterexample and repair for Eq. (23) (`paper.tex:231`)**:
For `N = 2`, `W_{01} = W_{10} = 1 / 2`, `W_{00} = W_{11} = 0`, and `p = ![3 / 4, 1 / 4]`, all
hypotheses hold with `z = 1 / 2 > 0` and `w = 1 / 2`, yet
`\overline{\pi} = (1 / 4) \ln 3 < (1 / 2) \ln 3 = B(w)`, while the properly scaled inequality
`\overline{\pi} / z = B(w)` holds. -/
theorem exists_counterexample_eq23_unscaled :
    ∃ (W : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 2, p i = 1) ∧
      0 < jumpActivity W p ∧
      (∀ e : DirectedEdge 2,
        W e.1.1 e.1.2 * p e.1.2 = 0 ↔ W e.1.2 e.1.1 * p e.1.1 = 0) ∧
      jumpActivity W p = 1 / 2 ∧
      currentGraphWeight W p = 1 / 2 ∧
      schnakenbergEntropyRate W p = (1 / 4 : ℝ) * Real.log 3 ∧
      involutionKLBound (currentGraphWeight W p) = (1 / 2 : ℝ) * Real.log 3 ∧
      schnakenbergEntropyRate W p < involutionKLBound (currentGraphWeight W p) ∧
      schnakenbergEntropyRate W p / jumpActivity W p =
        involutionKLBound (currentGraphWeight W p) := by
  let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1 / 2
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hz : jumpActivity W p = 1 / 2 := by
    rw [jumpActivity_def, sum_directedEdge_two]; norm_num [W, p]
  have hw : currentGraphWeight W p = 1 / 2 := by
    rw [currentGraphWeight_def, hz, sum_directedEdge_two]
    simp only [probCurrent_def, W, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    norm_num [abs_of_pos, abs_of_neg]
  have hpi : schnakenbergEntropyRate W p = (1 / 4 : ℝ) * Real.log 3 := by
    rw [schnakenbergEntropyRate_def, sum_directedEdge_two]
    simp only [W, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_ne_one, one_ne_zero, ↓reduceIte]
    have h1 : ((1 / 2 : ℝ) * (3 / 4)) / ((1 / 2 : ℝ) * (1 / 4)) = 3 := by norm_num
    have h2 : ((1 / 2 : ℝ) * (1 / 4)) / ((1 / 2 : ℝ) * (3 / 4)) = (3 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  have hB : involutionKLBound (currentGraphWeight W p) = (1 / 2 : ℝ) * Real.log 3 := by
    rw [hw, involutionKLBound_eq_mul_log_div ⟨by norm_num, by norm_num⟩]
    norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨W, p, fun i j ↦ by dsimp [W]; split_ifs <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [p],
    by simp [p, Fin.sum_univ_two]; norm_num,
    by linarith,
    fun ⟨⟨i, j⟩, hij⟩ ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [W, p],
    hz, hw, hpi, hB, by linarith, by rw [hz, hpi, hB]; ring⟩

end TwoLevelAndErratum

/-! ### Fig. 1 analytical trajectories (`paper.tex:235–242`) -/

section Fig1Trajectories

/-- Uniform infinite-temperature transition matrix `W_{ij} = (1 - δ_{ij}) / (N - 1)` from
Fig. 1 (`paper.tex:242`). -/
noncomputable def fig1Rate (N : ℕ) (i j : Fin N) : ℝ :=
  if i = j then 0 else (1 : ℝ) / ((N : ℝ) - 1)

private lemma cast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  linarith

/-- Definitional unfolding of `fig1Rate`. -/
theorem fig1Rate_def (N : ℕ) (i j : Fin N) :
    fig1Rate N i j = if i = j then 0 else (1 : ℝ) / ((N : ℝ) - 1) := by rfl

/-- Nonnegativity of `fig1Rate N i j` for `2 ≤ N`. -/
theorem fig1Rate_nonneg {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) : 0 ≤ fig1Rate N i j := by
  rw [fig1Rate_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg zero_le_one (cast_sub_one_pos hN).le

/-- Analytical state probability trajectory `p_i(t)` for Fig. 1 (`paper.tex:235–242`), starting
at `p_0(0) = q₀` and `p_i(0) = (1 - q₀) / (N - 1)` for `i ≠ 0`. -/
noncomputable def fig1Prob (N : ℕ) (q₀ t : ℝ) (i : Fin N) : ℝ :=
  (1 : ℝ) / (N : ℝ) +
    ((if i.val = 0 then q₀ else (1 - q₀) / ((N : ℝ) - 1)) - (1 : ℝ) / (N : ℝ)) *
      Real.exp (-((N : ℝ) / ((N : ℝ) - 1)) * t)

/-- Definitional unfolding of `fig1Prob`. -/
theorem fig1Prob_def (N : ℕ) (q₀ t : ℝ) (i : Fin N) :
    fig1Prob N q₀ t i =
      (1 : ℝ) / (N : ℝ) +
        ((if i.val = 0 then q₀ else (1 - q₀) / ((N : ℝ) - 1)) - (1 : ℝ) / (N : ℝ)) *
          Real.exp (-((N : ℝ) / ((N : ℝ) - 1)) * t) := by rfl

private lemma sum_ite_eq_compl {N : ℕ} (j : Fin N) (c : ℝ) :
    ∑ i : Fin N, (if i = j then (0 : ℝ) else c) = ((N : ℝ) - 1) * c := by
  have hconst : (∑ i : Fin N, if i = j then c else 0) + (∑ i : Fin N, if i = j then 0 else c) =
      ∑ _ : Fin N, c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = j <;> simp [hi]
  rw [Finset.sum_ite_eq' Finset.univ j] at hconst
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hconst
  linarith

private lemma sum_fig1Init {N : ℕ} (hN : 2 ≤ N) (q₀ : ℝ) :
    ∑ i : Fin N, (if i.val = 0 then q₀ else (1 - q₀) / ((N : ℝ) - 1)) = 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hsplit : ∑ i : Fin N, (if i.val = 0 then q₀ else (1 - q₀) / ((N : ℝ) - 1)) =
      (∑ i : Fin N, if i = i₀ then q₀ else 0) +
        ∑ i : Fin N, if i = i₀ then 0 else (1 - q₀) / ((N : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [i₀]
    · have hval : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
      simp [hi, hval]
  rw [hsplit, Finset.sum_ite_eq' Finset.univ i₀, sum_ite_eq_compl i₀,
    mul_div_cancel₀ _ (cast_sub_one_pos hN).ne']
  simp [Finset.mem_univ]

/-- Normalization `∑_i fig1Prob N q₀ t i = 1` for all `2 ≤ N`, `q₀`, and `t`. -/
theorem sum_fig1Prob_eq_one {N : ℕ} (hN : 2 ≤ N) (q₀ t : ℝ) :
    ∑ i : Fin N, fig1Prob N q₀ t i = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by linarith [cast_sub_one_pos hN]
  simp only [fig1Prob_def, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hN0, sum_fig1Init hN q₀, sub_self, zero_mul, add_zero]

/-- Positivity `0 < fig1Prob N q₀ t i` for `2 ≤ N`, `q₀ ∈ (1 / N, 1)`, and `0 ≤ t`. -/
theorem fig1Prob_pos {N : ℕ} (hN : 2 ≤ N) {q₀ t : ℝ}
    (hq₀ : q₀ ∈ Ioo ((1 : ℝ) / (N : ℝ)) 1) (ht : 0 ≤ t) (i : Fin N) :
    0 < fig1Prob N q₀ t i := by
  have hN1_pos := cast_sub_one_pos hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [fig1Prob_def]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact add_pos (div_pos zero_lt_one hN_pos) (mul_pos (sub_pos.mpr hq₀.1) (Real.exp_pos _))
  · simp only [hi, ↓reduceIte]
    have hexp_le : Real.exp (-((N : ℝ) / ((N : ℝ) - 1)) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hN_pos.le hN1_pos.le)) ht)
    have hdiff_nn : 0 ≤ (1 : ℝ) / (N : ℝ) - (1 - q₀) / ((N : ℝ) - 1) := by
      rw [div_sub_div _ _ hN_pos.ne' hN1_pos.ne']
      exact div_nonneg (by linarith [(div_lt_iff₀' hN_pos).mp hq₀.1]) (mul_pos hN_pos hN1_pos).le
    have hmul_le := mul_le_of_le_one_right hdiff_nn hexp_le
    linarith [div_pos (sub_pos.mpr hq₀.2) hN1_pos]

private lemma masterEqRHS_fig1Rate {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ}
    (hp_sum : ∑ i : Fin N, p i = 1) (i : Fin N) :
    masterEqRHS (fig1Rate N) p i =
      -((N : ℝ) / ((N : ℝ) - 1)) * (p i - (1 : ℝ) / (N : ℝ)) := by
  have hN1_pos := cast_sub_one_pos hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [masterEqRHS_def]
  have hterm : ∀ j : Fin N, fig1Rate N i j * p j - fig1Rate N j i * p i =
      ((1 : ℝ) / ((N : ℝ) - 1)) * (p j - p i) := fun j ↦ by
    rw [fig1Rate_def, fig1Rate_def]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne', hN1_pos.ne']
  ring

/-- **Exact analytical ODE solution of Eq. (18) for Fig. 1 (`paper.tex:235–242`)**:
`d/dt fig1Prob N q₀ t i = masterEqRHS (fig1Rate N) (fig1Prob N q₀ t) i`. -/
theorem hasDerivAt_fig1Prob {N : ℕ} (hN : 2 ≤ N) (q₀ t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ fig1Prob N q₀ s i)
      (masterEqRHS (fig1Rate N) (fig1Prob N q₀ t) i) t := by
  rw [masterEqRHS_fig1Rate hN (sum_fig1Prob_eq_one hN q₀ t) i]
  let a : ℝ := (if i.val = 0 then q₀ else (1 - q₀) / ((N : ℝ) - 1)) - (1 : ℝ) / (N : ℝ)
  let r : ℝ := -((N : ℝ) / ((N : ℝ) - 1))
  have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by simpa using (hasDerivAt_id t).const_mul r
  have hd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (N : ℝ) + a * Real.exp (r * s))
      (a * (Real.exp (r * t) * r)) t :=
    (((Real.hasDerivAt_exp (r * t)).comp t hlin).const_mul a).const_add ((1 : ℝ) / (N : ℝ))
  have heq : (fun s : ℝ ↦ (1 : ℝ) / (N : ℝ) + a * Real.exp (r * s)) =
      (fun s ↦ fig1Prob N q₀ s i) := by ext s; rfl
  rw [heq] at hd
  convert hd using 1
  simp only [fig1Prob_def, a, r]; ring

private lemma sum_directedEdge_eq {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ e : DirectedEdge N, f e.1.1 e.1.2 =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else f i j := by
  have hsub : ∑ e : DirectedEdge N, f e.1.1 e.1.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), f p.1 p.2 :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2))
      (fun _ ↦ by simp) (fun p ↦ f p.1 p.2)).symm
  rw [hsub, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [hij]

/-- Constant unit dynamical activity `z(t) = 1` along every Fig. 1 trajectory (`paper.tex:242`). -/
theorem jumpActivity_fig1 {N : ℕ} (hN : 2 ≤ N) (q₀ t : ℝ) :
    jumpActivity (fig1Rate N) (fig1Prob N q₀ t) = 1 := by
  rw [jumpActivity_def, sum_directedEdge_eq (fun i j ↦ fig1Rate N i j * fig1Prob N q₀ t j)]
  have hinner : ∀ i j : Fin N,
      (if i = j then (0 : ℝ) else fig1Rate N i j * fig1Prob N q₀ t j) =
        if i = j then 0 else ((1 : ℝ) / ((N : ℝ) - 1)) * fig1Prob N q₀ t j := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, fig1Rate_def]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [sum_ite_eq_compl, ← mul_assoc, mul_one_div_cancel (cast_sub_one_pos hN).ne', one_mul]
  exact sum_fig1Prob_eq_one hN q₀ t

/-- Entropy production bound `\overline{\pi}(t) ≥ B(w(t))` along every Fig. 1 trajectory
(`paper.tex:235–242`, curves `a.`, `b.`, `c.`). -/
theorem fig1_bound_holds {N : ℕ} (hN : 2 ≤ N) {q₀ t : ℝ}
    (hq₀ : q₀ ∈ Ioo ((1 : ℝ) / (N : ℝ)) 1) (ht : 0 ≤ t) :
    involutionKLBound (currentGraphWeight (fig1Rate N) (fig1Prob N q₀ t)) ≤
      schnakenbergEntropyRate (fig1Rate N) (fig1Prob N q₀ t) := by
  have hN1_pos := cast_sub_one_pos hN
  have hz : 0 < jumpActivity (fig1Rate N) (fig1Prob N q₀ t) := by
    rw [jumpActivity_fig1 hN q₀ t]; exact zero_lt_one
  have hne : ∀ {i j : Fin N}, i ≠ j → fig1Rate N i j * fig1Prob N q₀ t j ≠ 0 := fun hij ↦ by
    rw [fig1Rate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact mul_ne_zero (div_ne_zero one_ne_zero hN1_pos.ne') (fig1Prob_pos hN hq₀ ht _).ne'
  have hbound := schnakenbergEntropyRate_div_ge_involutionKLBound (fig1Rate N) (fig1Prob N q₀ t)
    (fig1Rate_nonneg hN) (fun i ↦ (fig1Prob_pos hN hq₀ ht i).le) hz
    (fun e ↦ ⟨fun h ↦ absurd h (hne e.2), fun h ↦ absurd h (hne e.2.symm)⟩)
  rwa [jumpActivity_fig1 hN q₀ t, div_one] at hbound

/-- **Exact saturation along Fig. 1 curve `a.` (`N = 2`)**:
`\overline{\pi}(t) = B(w(t))` for all `t ≥ 0` and `q₀ ∈ (1 / 2, 1)`. -/
theorem fig1_twoLevel_saturation {q₀ t : ℝ} (hq₀ : q₀ ∈ Ioo (1 / 2 : ℝ) 1) (ht : 0 ≤ t) :
    schnakenbergEntropyRate (fig1Rate 2) (fig1Prob 2 q₀ t) =
      involutionKLBound (currentGraphWeight (fig1Rate 2) (fig1Prob 2 q₀ t)) := by
  have hsum : fig1Prob 2 q₀ t 0 + fig1Prob 2 q₀ t 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_fig1Prob_eq_one (le_rfl : 2 ≤ 2) q₀ t
  have hp_vec : fig1Prob 2 q₀ t = ![fig1Prob 2 q₀ t 0, 1 - fig1Prob 2 q₀ t 0] := by
    ext i; fin_cases i
    · rfl
    · change fig1Prob 2 q₀ t 1 = 1 - fig1Prob 2 q₀ t 0; linarith
  have hqt_mem : fig1Prob 2 q₀ t 0 ∈ Ioo (1 / 2 : ℝ) 1 := by
    rw [fig1Prob_def]; simp only [Fin.val_zero, ↓reduceIte]
    have hexp_pos : 0 < Real.exp (-((2 : ℝ) / ((2 : ℝ) - 1)) * t) := Real.exp_pos _
    have hexp_le : Real.exp (-((2 : ℝ) / ((2 : ℝ) - 1)) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hmul_le := mul_le_of_le_one_right (by linarith [hq₀.1] : 0 ≤ q₀ - 1 / 2) hexp_le
    norm_num at hexp_pos hmul_le ⊢
    exact ⟨by nlinarith [hq₀.1], by linarith [hq₀.2]⟩
  rw [hp_vec]
  exact twoLevel_infTemp_saturation (fig1Rate 2)
    (by rw [fig1Rate_def]; norm_num) (by rw [fig1Rate_def]; norm_num) hqt_mem

end Fig1Trajectories

end Papers.arxiv_2204_00875
