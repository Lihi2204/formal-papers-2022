module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2207_00504.AlgorithmicEnsemble
public import Papers.arxiv_2207_00504.CavityMethod1RSB
public import Papers.arxiv_2207_00504.CavityMethodZeroT1RSB
public import Papers.arxiv_2207_00504.CavityMethodZeroTRS
public import Papers.arxiv_2207_00504.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Temperature 1RSB Thermodynamics, Admissibility, and Errata Refutations

This module continues `Papers.arxiv_2207_00504.CavityMethodZeroT1RSB` by formalizing parts 3-4
of the zero-temperature 1-step Replica Symmetry Breaking (1RSB) cavity formalism
(`arXiv:2207.00504v1`, Appendix B.2 `(316)-(350)` and Section V.1 `(27)-(35)`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-`T` 1RSB potential, internal energy, differentiation identity, and complexity
   (`(316)-(350)`)**: `phiZeroTVar`, `phiZeroTFactor`, repaired `phiZeroTEdge`, `phiZeroT1RSB`,
   `uZeroTVar`, `uZeroTFactor`, repaired `uZeroTEdge`, `uIntZeroT1RSB`, `complexityZeroT1RSB`,
   `hasDerivAt_phiZeroT1RSB` (`dΦ/dy = -U_{int}`), and exact RS collapse on `zeroTDiracLift`.
2. **Section V.1 admissibility and errata refutations (`(27)-(35)`)**: `zeroTAvgFieldDist`,
   `zeroTInternalDistortion`, `IsAdmissibleZeroTParisi`, `exists_isAdmissibleZeroTParisi`, and
   exact counterexamples refuting literal `(27)` (`2 * U - 1`), `(325)` (`+y * E_{ia}`), and
   `(342)` (unsummed denominator and `+y * E_{ia}`).

## Source correspondence & errata

* `sections/cavity_method_equations.tex:316-351`, `sections/cavity_method_results.tex:16-41`.
* Errata:
  - `sections/cavity_method_equations.tex:325`: writes `+y E_{ia}` instead of `-y E_{ia}`
    (yielding `Σ_e = -16 / 9 ≠ 0` on the `(2, 2)`-regular Dirac RS witness at `y = 1`).
  - `sections/cavity_method_equations.tex:342`: omits `∑_{h,u}` in the denominator and writes
    `+y E_{ia}` (yielding `8 ≠ 8 / 15` on the uniform distribution over `[-2, 2] × [-1, 1]`).
  - `sections/cavity_method_results.tex:27`: writes `D_{int}(y) = 2 U_{int}(y) - 1` instead of
    `(1 + U_{int}(y)) / 2` (yielding `-5 / 3 ≠ 1 / 3` at `U = -1 / 3`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset MeasureTheory ProbabilityTheory

private def finOneEquiv (α : Type*) : α ≃ (Fin 1 → α) where
  toFun x _ := x; invFun f := f 0; left_inv _ := rfl; right_inv f := by ext i; rw [Fin.eq_zero i]

private lemma finOneEquiv_apply {α : Type*} (x : α) (i : Fin 1) : finOneEquiv α x i = x := rfl

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma hasDerivAt_integral_log_exp_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] (E : ι → ℝ) (w : Ω → ι → ℝ)
    (hw_meas : ∀ i : ι, Measurable fun ω ↦ w ω i)
    (hw_ae : ∀ᵐ ω ∂μ, (∀ i : ι, 0 ≤ w ω i) ∧ ∑ i : ι, w ω i = 1) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.log (∑ i : ι, Real.exp (-t * E i) * w ω i) ∂μ)
      (-∫ ω, (∑ i : ι, E i * Real.exp (-y * E i) * w ω i) /
        (∑ i : ι, Real.exp (-y * E i) * w ω i) ∂μ) y := by
  let M : ℝ := (Finset.univ : Finset ι).sup' Finset.univ_nonempty fun i ↦ |E i|
  have hM : ∀ i : ι, |E i| ≤ M := fun i ↦ Finset.le_sup' (fun j ↦ |E j|) (Finset.mem_univ i)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM (Classical.arbitrary ι))
  let B : ℝ := (|y| + 1) * M
  let F : ℝ → Ω → ℝ := fun t ω ↦ Real.log (∑ i : ι, Real.exp (-t * E i) * w ω i)
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    -(∑ i : ι, E i * Real.exp (-t * E i) * w ω i) / (∑ i : ι, Real.exp (-t * E i) * w ω i)
  have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t ↦
    Real.measurable_log.comp (Finset.measurable_fun_sum _ fun i _ ↦ (hw_meas i).const_mul _)
  have hball_exp : ∀ t ∈ Metric.ball y 1, ∀ i : ι,
      Real.exp (-B) ≤ Real.exp (-t * E i) ∧ Real.exp (-t * E i) ≤ Real.exp B := fun t ht i ↦ by
    have ht_abs : |t| ≤ |y| + 1 := le_trans (by simpa [sub_add_cancel] using abs_add_le (t - y) y)
      (by linarith [show |t - y| < 1 by simpa [Real.dist_eq] using ht])
    obtain ⟨hlo, hhi⟩ := abs_le.mp (show |-t * E i| ≤ B by
      rw [abs_mul, abs_neg]; exact mul_le_mul ht_abs (hM i) (abs_nonneg _) (by positivity))
    exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩
  have hZ_bounds : ∀ t ∈ Metric.ball y 1, ∀ ω : Ω,
      ((∀ i : ι, 0 ≤ w ω i) ∧ ∑ i : ι, w ω i = 1) →
      Real.exp (-B) ≤ (∑ i : ι, Real.exp (-t * E i) * w ω i) ∧
        (∑ i : ι, Real.exp (-t * E i) * w ω i) ≤ Real.exp B :=
    fun t ht ω ⟨hw_nn, hw_sum⟩ ↦
      ⟨le_of_eq_of_le (by symm; rw [← Finset.mul_sum, hw_sum, mul_one])
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hball_exp t ht i).1 (hw_nn i)),
      le_of_le_of_eq (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hball_exp t ht i).2 (hw_nn i))
        (by rw [← Finset.mul_sum, hw_sum, mul_one])⟩
  have hF_int : Integrable (F y) μ := by
    refine Integrable.of_bound (hF_meas y).aestronglyMeasurable B ?_
    filter_upwards [hw_ae] with ω hω
    obtain ⟨hlo, hhi⟩ := hZ_bounds y (Metric.mem_ball_self zero_lt_one) ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.log_exp (-B)).symm ▸ Real.log_le_log (Real.exp_pos _) hlo,
      (Real.log_exp B) ▸ Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi⟩
  have h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ Metric.ball y 1, ‖F' t ω‖ ≤ M * Real.exp (2 * B) := by
    filter_upwards [hw_ae] with ω ⟨hw_nn, hw_sum⟩ t ht
    have hlo := (hZ_bounds t ht ω ⟨hw_nn, hw_sum⟩).1
    have hZpos : 0 < ∑ i : ι, Real.exp (-t * E i) * w ω i := lt_of_lt_of_le (Real.exp_pos _) hlo
    have hnum_abs : |∑ i : ι, E i * Real.exp (-t * E i) * w ω i| ≤ M * Real.exp B :=
      calc |∑ i : ι, E i * Real.exp (-t * E i) * w ω i|
          ≤ ∑ i : ι, |E i * Real.exp (-t * E i) * w ω i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, M * Real.exp B * w ω i := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn i),
              mul_assoc, mul_assoc]
            exact mul_le_mul (hM i) (mul_le_mul_of_nonneg_right (hball_exp t ht i).2 (hw_nn i))
              (mul_nonneg (Real.exp_pos _).le (hw_nn i)) hM_nn
        _ = M * Real.exp B := by rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_div, abs_neg, abs_of_pos hZpos]
    calc _ ≤ (M * Real.exp B) / Real.exp (-B) :=
          div_le_div₀ (by positivity) hnum_abs (Real.exp_pos _) hlo
      _ = M * Real.exp (2 * B) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add, two_mul]
  have h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ Metric.ball y 1, HasDerivAt (F · ω) (F' t ω) t := by
    filter_upwards [hw_ae] with ω hω t ht
    have hZpos := lt_of_lt_of_le (Real.exp_pos _) (hZ_bounds t ht ω hω).1
    refine HasDerivAt.log (by
      rw [← Finset.sum_neg_distrib]; exact HasDerivAt.fun_sum fun i _ ↦
        ((((hasDerivAt_id' t).fun_neg.mul_const (E i)).exp).mul_const (w ω i)).congr_deriv
          (by ring)) hZpos.ne'
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (hF_meas t).aestronglyMeasurable) hF_int
    ((Finset.measurable_fun_sum _ fun i _ ↦ (hw_meas i).const_mul _).neg.div
      (Finset.measurable_fun_sum _ fun i _ ↦ (hw_meas i).const_mul _)).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2
  exact (show (∫ ω, F' y ω ∂μ) = -∫ ω, (∑ i : ι, E i * Real.exp (-y * E i) * w ω i) /
      (∑ i : ι, Real.exp (-y * E i) * w ω i) ∂μ by simp only [F', neg_div, integral_neg]) ▸ hmain

/-! ### 1. Zero-`T` 1RSB Potential, Internal Energy, Derivative Identity, and Complexity -/

section ZeroTPotentialAndEnergy

/-- Variable-node zero-`T` 1RSB potential kernel `\phi_{e,i}(q₁,...,q_d; s, y)` (`(323)`). -/
noncomputable def phiZeroTVar (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) (y : ℝ) : ℝ :=
  Real.log (∑ u : Fin d → ↥(spDomain J),
    Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1)
/-- Definitional unfolding of `phiZeroTVar`. -/
theorem phiZeroTVar_def (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) :
    phiZeroTVar J q s = fun y ↦ Real.log (∑ u : Fin d → ↥(spDomain J),
      Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) := by rfl
/-- Pointwise evaluation of `phiZeroTVar`. -/
@[simp, grind =] theorem phiZeroTVar_apply (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) (y : ℝ) :
    phiZeroTVar J q s y = Real.log (∑ u : Fin d → ↥(spDomain J),
      Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) := by rfl

/-- Factor-node zero-`T` 1RSB potential kernel `\phi_{e,a}(p₁,...,p_k; y)` (`(324)`). -/
noncomputable def phiZeroTFactor (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) (y : ℝ) : ℝ :=
  Real.log (∑ h : Fin k → ↥(spVarDomain dMax J),
    Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1)
/-- Definitional unfolding of `phiZeroTFactor`. -/
theorem phiZeroTFactor_def (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) :
    phiZeroTFactor dMax J p = fun y ↦ Real.log (∑ h : Fin k → ↥(spVarDomain dMax J),
      Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) := by rfl
/-- Pointwise evaluation of `phiZeroTFactor`. -/
@[simp, grind =] theorem phiZeroTFactor_apply (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ))
    (y : ℝ) : phiZeroTFactor dMax J p y = Real.log (∑ h : Fin k → ↥(spVarDomain dMax J),
      Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) := by rfl

/-- Repaired edge zero-`T` 1RSB potential kernel `\phi_{e,ia}(p, q; y)` (`(325)`, correcting
`+y E_{ia} → -y E_{ia}`). -/
noncomputable def phiZeroTEdge (dMax J : ℕ) (p q : ℤ → ℝ) (y : ℝ) : ℝ :=
  Real.log (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
    Real.exp (-y * eBetheEdge h u) * p h * q u)
/-- Definitional unfolding of `phiZeroTEdge`. -/
theorem phiZeroTEdge_def (dMax J : ℕ) (p q : ℤ → ℝ) :
    phiZeroTEdge dMax J p q = fun y ↦ Real.log (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
      Real.exp (-y * eBetheEdge h u) * p h * q u) := by rfl
/-- Pointwise evaluation of `phiZeroTEdge`. -/
@[simp, grind =] theorem phiZeroTEdge_apply (dMax J : ℕ) (p q : ℤ → ℝ) (y : ℝ) :
    phiZeroTEdge dMax J p q y = Real.log (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
      Real.exp (-y * eBetheEdge h u) * p h * q u) := by rfl

/-- Zero-temperature 1RSB potential `\Phi_e^{1rsb}(y)` (`(316)-(318)`). -/
noncomputable def phiZeroT1RSB (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) : ℝ :=
  (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
      ∫ pVec : Fin k → (ℤ → ℝ), phiZeroTFactor dMax J pVec y ∂(Measure.pi fun _ : Fin k ↦ cP) +
    (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
      ∫ qVec : Fin d → (ℤ → ℝ), phiZeroTVar J qVec (spinOfBitInt sIdx) y
        ∂(Measure.pi fun _ : Fin d ↦ cQ) -
    profileAvgDeg lam dMax *
      ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ)
/-- Definitional unfolding of `phiZeroT1RSB`. -/
theorem phiZeroT1RSB_def (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ) :
    phiZeroT1RSB lam pDeg dMax kMax J y = fun cP cQ ↦
      (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∫ pVec : Fin k → (ℤ → ℝ), phiZeroTFactor dMax J pVec y
            ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ qVec : Fin d → (ℤ → ℝ), phiZeroTVar J qVec (spinOfBitInt sIdx) y
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax *
          ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ) := by rfl
/-- Pointwise evaluation of `phiZeroT1RSB`. -/
@[simp, grind =] theorem phiZeroT1RSB_apply (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) :
    phiZeroT1RSB lam pDeg dMax kMax J y cP cQ =
      (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∫ pVec : Fin k → (ℤ → ℝ), phiZeroTFactor dMax J pVec y
            ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ qVec : Fin d → (ℤ → ℝ), phiZeroTVar J qVec (spinOfBitInt sIdx) y
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax *
          ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ) := by rfl

/-- Variable-node zero-`T` 1RSB internal energy kernel `U_i(q₁,...,q_d; s, y)` (`(340)`). -/
noncomputable def uZeroTVar (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) (y : ℝ) : ℝ :=
  (∑ u : Fin d → ↥(spDomain J), eBetheVar s (fun a ↦ (u a).1) *
      Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) /
    (∑ u : Fin d → ↥(spDomain J),
      Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1)
/-- Definitional unfolding of `uZeroTVar`. -/
theorem uZeroTVar_def (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) :
    uZeroTVar J q s = fun y ↦ (∑ u : Fin d → ↥(spDomain J), eBetheVar s (fun a ↦ (u a).1) *
        Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) /
      (∑ u : Fin d → ↥(spDomain J),
        Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) := by rfl
/-- Pointwise evaluation of `uZeroTVar`. -/
@[simp, grind =] theorem uZeroTVar_apply (J : ℕ) {d : ℕ} (q : Fin d → (ℤ → ℝ)) (s : ℤ) (y : ℝ) :
    uZeroTVar J q s y = (∑ u : Fin d → ↥(spDomain J), eBetheVar s (fun a ↦ (u a).1) *
        Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) /
      (∑ u : Fin d → ↥(spDomain J),
        Real.exp (-y * eBetheVar s (fun a ↦ (u a).1)) * ∏ a : Fin d, q a (u a).1) := by rfl

/-- Factor-node zero-`T` 1RSB internal energy kernel `U_a(p₁,...,p_k; y)` (`(341)`). -/
noncomputable def uZeroTFactor (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) (y : ℝ) : ℝ :=
  (∑ h : Fin k → ↥(spVarDomain dMax J), eBetheFactorSoft J (fun j ↦ (h j).1) *
      Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) /
    (∑ h : Fin k → ↥(spVarDomain dMax J),
      Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1)
/-- Definitional unfolding of `uZeroTFactor`. -/
theorem uZeroTFactor_def (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) :
    uZeroTFactor dMax J p = fun y ↦ (∑ h : Fin k → ↥(spVarDomain dMax J),
        eBetheFactorSoft J (fun j ↦ (h j).1) *
          Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) /
      (∑ h : Fin k → ↥(spVarDomain dMax J),
        Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) := by rfl
/-- Pointwise evaluation of `uZeroTFactor`. -/
@[simp, grind =] theorem uZeroTFactor_apply (dMax J : ℕ) {k : ℕ} (p : Fin k → (ℤ → ℝ)) (y : ℝ) :
    uZeroTFactor dMax J p y = (∑ h : Fin k → ↥(spVarDomain dMax J),
        eBetheFactorSoft J (fun j ↦ (h j).1) *
          Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) /
      (∑ h : Fin k → ↥(spVarDomain dMax J),
        Real.exp (-y * eBetheFactorSoft J (fun j ↦ (h j).1)) * ∏ j : Fin k, p j (h j).1) := by rfl

/-- Repaired edge zero-`T` 1RSB internal energy kernel `U_{ia}(p, q; y)` (`(342)`, restoring
`∑_{h,u}` in the denominator and correcting `+y E_{ia} → -y E_{ia}`). -/
noncomputable def uZeroTEdge (dMax J : ℕ) (p q : ℤ → ℝ) (y : ℝ) : ℝ :=
  (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
    eBetheEdge h u * Real.exp (-y * eBetheEdge h u) * p h * q u) /
    (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J, Real.exp (-y * eBetheEdge h u) * p h * q u)
/-- Definitional unfolding of `uZeroTEdge`. -/
theorem uZeroTEdge_def (dMax J : ℕ) (p q : ℤ → ℝ) :
    uZeroTEdge dMax J p q = fun y ↦ (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
        eBetheEdge h u * Real.exp (-y * eBetheEdge h u) * p h * q u) /
      (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
        Real.exp (-y * eBetheEdge h u) * p h * q u) := by rfl
/-- Pointwise evaluation of `uZeroTEdge`. -/
@[simp, grind =] theorem uZeroTEdge_apply (dMax J : ℕ) (p q : ℤ → ℝ) (y : ℝ) :
    uZeroTEdge dMax J p q y = (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
        eBetheEdge h u * Real.exp (-y * eBetheEdge h u) * p h * q u) /
      (∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
        Real.exp (-y * eBetheEdge h u) * p h * q u) := by rfl

/-- Zero-temperature 1RSB internal energy `U_{int}^{1rsb}(y)` (`(333)-(335)`). -/
noncomputable def uIntZeroT1RSB (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) : ℝ :=
  (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
      ∫ pVec : Fin k → (ℤ → ℝ), uZeroTFactor dMax J pVec y ∂(Measure.pi fun _ : Fin k ↦ cP) +
    (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
      ∫ qVec : Fin d → (ℤ → ℝ), uZeroTVar J qVec (spinOfBitInt sIdx) y
        ∂(Measure.pi fun _ : Fin d ↦ cQ) -
    profileAvgDeg lam dMax * ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ)
/-- Definitional unfolding of `uIntZeroT1RSB`. -/
theorem uIntZeroT1RSB_def (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ) :
    uIntZeroT1RSB lam pDeg dMax kMax J y = fun cP cQ ↦
      (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∫ pVec : Fin k → (ℤ → ℝ), uZeroTFactor dMax J pVec y ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ qVec : Fin d → (ℤ → ℝ), uZeroTVar J qVec (spinOfBitInt sIdx) y
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax *
          ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ) := by rfl
/-- Pointwise evaluation of `uIntZeroT1RSB`. -/
@[simp, grind =] theorem uIntZeroT1RSB_apply (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) :
    uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ =
      (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∫ pVec : Fin k → (ℤ → ℝ), uZeroTFactor dMax J pVec y ∂(Measure.pi fun _ : Fin k ↦ cP) +
        (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∫ qVec : Fin d → (ℤ → ℝ), uZeroTVar J qVec (spinOfBitInt sIdx) y
            ∂(Measure.pi fun _ : Fin d ↦ cQ) -
        profileAvgDeg lam dMax *
          ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ) := by rfl

/-- Zero-temperature 1RSB complexity `\Sigma_e(y) = \Phi_e^{1rsb}(y) + y U_{int}^{1rsb}(y)`
(`(350)`). -/
def complexityZeroT1RSB (Phi U y : ℝ) : ℝ := Phi + y * U
/-- Definitional unfolding of `complexityZeroT1RSB`. -/
theorem complexityZeroT1RSB_def : complexityZeroT1RSB = fun Phi U y : ℝ ↦ Phi + y * U := by rfl
/-- Pointwise evaluation of `complexityZeroT1RSB`. -/
@[simp, grind =] theorem complexityZeroT1RSB_apply (Phi U y : ℝ) :
    complexityZeroT1RSB Phi U y = Phi + y * U := by rfl

/-- Compatibility of `(350)` with the Legendre complexity `(279)` under `Phi' = -U`. -/
theorem complexityZeroT1RSB_eq_complexity1RSB (Phi U y : ℝ) :
    complexityZeroT1RSB Phi U y = complexity1RSB Phi (-U) y := by
  rw [complexityZeroT1RSB_apply, complexity1RSB_apply]; ring

private lemma measurable_pi_log_exp_sum {S : Finset ℤ} {n : ℕ} (E : (Fin n → ℤ) → ℝ) (y : ℝ) :
    Measurable fun v : Fin n → (ℤ → ℝ) ↦ Real.log (∑ x : Fin n → ↥S,
      Real.exp (-y * E fun i ↦ (x i).1) * ∏ i : Fin n, v i (x i).1) :=
  Real.measurable_log.comp (Finset.measurable_fun_sum _ fun x _ ↦
    (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_pi_apply (x i).1).comp (measurable_pi_apply i)).const_mul _)

private lemma measurable_pi_ratio_exp_sum {S : Finset ℤ} {n : ℕ} (E : (Fin n → ℤ) → ℝ) (y : ℝ) :
    Measurable fun v : Fin n → (ℤ → ℝ) ↦
      (∑ x : Fin n → ↥S, E (fun i ↦ (x i).1) * Real.exp (-y * E fun i ↦ (x i).1) *
        ∏ i : Fin n, v i (x i).1) /
      (∑ x : Fin n → ↥S, Real.exp (-y * E fun i ↦ (x i).1) * ∏ i : Fin n, v i (x i).1) :=
  (Finset.measurable_fun_sum _ fun x _ ↦ (Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_pi_apply (x i).1).comp (measurable_pi_apply i)).const_mul _).div
    (Finset.measurable_fun_sum _ fun x _ ↦ (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_pi_apply (x i).1).comp (measurable_pi_apply i)).const_mul _)

private lemma measurable_edge_sum (dMax J : ℕ) (g : ℤ → ℤ → ℝ) :
    Measurable fun pq : (ℤ → ℝ) × (ℤ → ℝ) ↦
      ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J, g h u * pq.1 h * pq.2 u :=
  Finset.measurable_fun_sum _ fun h _ ↦ Finset.measurable_fun_sum _ fun u _ ↦
    (((measurable_pi_apply h).comp measurable_fst).const_mul _).mul
      ((measurable_pi_apply u).comp measurable_snd)

private lemma measurable_phiZeroTFactor (dMax J k : ℕ) (y : ℝ) :
    Measurable fun pVec : Fin k → (ℤ → ℝ) ↦ phiZeroTFactor dMax J pVec y := by
  simpa only [phiZeroTFactor_apply] using measurable_pi_log_exp_sum (eBetheFactorSoft J) y

private lemma measurable_phiZeroTVar (J d : ℕ) (s : ℤ) (y : ℝ) :
    Measurable fun qVec : Fin d → (ℤ → ℝ) ↦ phiZeroTVar J qVec s y := by
  simpa only [phiZeroTVar_apply] using measurable_pi_log_exp_sum (eBetheVar s) y

private lemma measurable_uZeroTFactor (dMax J k : ℕ) (y : ℝ) :
    Measurable fun pVec : Fin k → (ℤ → ℝ) ↦ uZeroTFactor dMax J pVec y := by
  simpa only [uZeroTFactor_apply] using measurable_pi_ratio_exp_sum (eBetheFactorSoft J) y

private lemma measurable_uZeroTVar (J d : ℕ) (s : ℤ) (y : ℝ) :
    Measurable fun qVec : Fin d → (ℤ → ℝ) ↦ uZeroTVar J qVec s y := by
  simpa only [uZeroTVar_apply] using measurable_pi_ratio_exp_sum (eBetheVar s) y

private lemma measurable_phiZeroTEdge (dMax J : ℕ) (y : ℝ) :
    Measurable fun pq : (ℤ → ℝ) × (ℤ → ℝ) ↦ phiZeroTEdge dMax J pq.1 pq.2 y := by
  simp_rw [phiZeroTEdge_apply]; exact Real.measurable_log.comp (measurable_edge_sum dMax J _)

private lemma measurable_uZeroTEdge (dMax J : ℕ) (y : ℝ) :
    Measurable fun pq : (ℤ → ℝ) × (ℤ → ℝ) ↦ uZeroTEdge dMax J pq.1 pq.2 y := by
  simp_rw [uZeroTEdge_apply]; exact (measurable_edge_sum dMax J _).div (measurable_edge_sum _ _ _)

private lemma hasDerivAt_pi_log_exp_sum {S : Finset ℤ} (hSne : S.Nonempty) (n : ℕ)
    {cP : Measure (ℤ → ℝ)} [IsProbabilityMeasure cP] (hcP : ∀ᵐ p ∂cP, IsIntProbOn S p)
    (E : (Fin n → ℤ) → ℝ) (y : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ pVec : Fin n → (ℤ → ℝ), Real.log (∑ v : Fin n → ↥S,
        Real.exp (-t * E fun i ↦ (v i).1) * ∏ i : Fin n, pVec i (v i).1)
        ∂(Measure.pi fun _ : Fin n ↦ cP))
      (-∫ pVec : Fin n → (ℤ → ℝ),
        (∑ v : Fin n → ↥S, E (fun i ↦ (v i).1) * Real.exp (-y * E fun i ↦ (v i).1) *
          ∏ i : Fin n, pVec i (v i).1) /
        (∑ v : Fin n → ↥S, Real.exp (-y * E fun i ↦ (v i).1) * ∏ i : Fin n, pVec i (v i).1)
        ∂(Measure.pi fun _ : Fin n ↦ cP)) y := by
  let _ : Nonempty ↥S := Finset.Nonempty.to_subtype hSne
  refine hasDerivAt_integral_log_exp_sum (fun v : Fin n → ↥S ↦ E fun i ↦ (v i).1)
    (fun (pVec : Fin n → (ℤ → ℝ)) v ↦ ∏ i : Fin n, pVec i (v i).1)
    (fun v ↦ Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_pi_apply (v i).1).comp (measurable_pi_apply i)) ?_ y
  filter_upwards [ae_pi_isIntProbOn (n := n) hcP] with pVec hpVec
  refine ⟨fun v ↦ Finset.prod_nonneg fun i _ ↦ (hpVec i).nonneg _, ?_⟩
  rw [← Fintype.prod_sum (fun i (v : ↥S) ↦ pVec i v.1)]
  exact Finset.prod_eq_one fun i _ ↦ by rw [Finset.sum_coe_sort S (pVec i), (hpVec i).sum_eq_one]

/-- Exact differentiation identity `dΦ_e^{1rsb} / dy = -U_{int}^{1rsb}(y)` (`(279)` & `(350)`).
-/
theorem hasDerivAt_phiZeroT1RSB {lam pDeg : ℕ → ℝ} {dMax kMax J : ℕ}
    {cP cQ : Measure (ℤ → ℝ)} [IsProbabilityMeasure cP] [IsProbabilityMeasure cQ]
    (hcP : ∀ᵐ p ∂cP, IsIntProbOn (spVarDomain dMax J) p)
    (hcQ : ∀ᵐ q ∂cQ, IsIntProbOn (spDomain J) q) (y : ℝ) :
    HasDerivAt (fun t ↦ phiZeroT1RSB lam pDeg dMax kMax J t cP cQ)
      (-uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ) y := by
  have hfac : ∀ k : ℕ, HasDerivAt
      (fun t ↦ ∫ pVec : Fin k → (ℤ → ℝ), phiZeroTFactor dMax J pVec t
        ∂(Measure.pi fun _ : Fin k ↦ cP))
      (-∫ pVec : Fin k → (ℤ → ℝ), uZeroTFactor dMax J pVec y
        ∂(Measure.pi fun _ : Fin k ↦ cP)) y := fun k ↦ by
    simpa only [phiZeroTFactor_apply, uZeroTFactor_apply] using
      hasDerivAt_pi_log_exp_sum (spVarDomain_nonempty dMax J) k hcP (eBetheFactorSoft J) y
  have hvar : ∀ (sIdx : ZMod 2) (d : ℕ), HasDerivAt
      (fun t ↦ ∫ qVec : Fin d → (ℤ → ℝ), phiZeroTVar J qVec (spinOfBitInt sIdx) t
        ∂(Measure.pi fun _ : Fin d ↦ cQ))
      (-∫ qVec : Fin d → (ℤ → ℝ), uZeroTVar J qVec (spinOfBitInt sIdx) y
        ∂(Measure.pi fun _ : Fin d ↦ cQ)) y := fun sIdx d ↦ by
    simpa only [phiZeroTVar_apply, uZeroTVar_apply] using
      hasDerivAt_pi_log_exp_sum (spDomain_nonempty J) d hcQ (eBetheVar (spinOfBitInt sIdx)) y
  have hedge : HasDerivAt
      (fun t ↦ ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 t ∂(cP.prod cQ))
      (-∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ)) y := by
    let _ : Nonempty ↥(spVarDomain dMax J) :=
      Finset.Nonempty.to_subtype (spVarDomain_nonempty dMax J)
    let _ : Nonempty ↥(spDomain J) := Finset.Nonempty.to_subtype (spDomain_nonempty J)
    have hw_ae : ∀ᵐ pq : (ℤ → ℝ) × (ℤ → ℝ) ∂(cP.prod cQ),
        (∀ hu : ↥(spVarDomain dMax J) × ↥(spDomain J), 0 ≤ pq.1 hu.1.1 * pq.2 hu.2.1) ∧
        ∑ hu : ↥(spVarDomain dMax J) × ↥(spDomain J), pq.1 hu.1.1 * pq.2 hu.2.1 = 1 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcP,
        Measure.quasiMeasurePreserving_snd.ae hcQ] with pq hp_prob hq_prob
      refine ⟨fun hu ↦ mul_nonneg (hp_prob.nonneg _) (hq_prob.nonneg _), ?_⟩
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Finset.sum_coe_sort (spDomain J) pq.2, hq_prob.sum_eq_one,
        mul_one, Finset.sum_coe_sort (spVarDomain dMax J) pq.1, hp_prob.sum_eq_one]
    have hsum_edge : ∀ (g : ℤ → ℤ → ℝ) (pq : (ℤ → ℝ) × (ℤ → ℝ)),
        (∑ hu : ↥(spVarDomain dMax J) × ↥(spDomain J),
          g hu.1.1 hu.2.1 * (pq.1 hu.1.1 * pq.2 hu.2.1)) =
        ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J, g h u * pq.1 h * pq.2 u := fun g pq ↦ by
      rw [Fintype.sum_prod_type]; simp_rw [← mul_assoc]
      rw [Finset.sum_coe_sort (spVarDomain dMax J)
        (fun h ↦ ∑ u : ↥(spDomain J), g h u.1 * pq.1 h * pq.2 u.1)]
      exact Finset.sum_congr rfl fun h _ ↦
        Finset.sum_coe_sort (spDomain J) (fun u ↦ g h u * pq.1 h * pq.2 u)
    have hraw := hasDerivAt_integral_log_exp_sum
      (fun hu : ↥(spVarDomain dMax J) × ↥(spDomain J) ↦ eBetheEdge hu.1.1 hu.2.1)
      (fun (pq : (ℤ → ℝ) × (ℤ → ℝ)) hu ↦ pq.1 hu.1.1 * pq.2 hu.2.1)
      (fun hu ↦ ((measurable_pi_apply hu.1.1).comp measurable_fst).mul
        ((measurable_pi_apply hu.2.1).comp measurable_snd)) hw_ae y
    have hphi_eq : (fun t ↦ ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), Real.log
        (∑ hu : ↥(spVarDomain dMax J) × ↥(spDomain J),
          Real.exp (-t * eBetheEdge hu.1.1 hu.2.1) * (pq.1 hu.1.1 * pq.2 hu.2.1))
          ∂(cP.prod cQ)) =
        fun t ↦ ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 t ∂(cP.prod cQ) := by
      ext t; congr 1; ext pq
      rw [hsum_edge (fun h u ↦ Real.exp (-t * eBetheEdge h u)) pq, ← phiZeroTEdge_apply]
    have hu_eq : (-∫ pq : (ℤ → ℝ) × (ℤ → ℝ),
        (∑ hu : ↥(spVarDomain dMax J) × ↥(spDomain J),
          eBetheEdge hu.1.1 hu.2.1 * Real.exp (-y * eBetheEdge hu.1.1 hu.2.1) *
            (pq.1 hu.1.1 * pq.2 hu.2.1)) /
        (∑ hu : ↥(spVarDomain dMax J) × ↥(spDomain J),
          Real.exp (-y * eBetheEdge hu.1.1 hu.2.1) * (pq.1 hu.1.1 * pq.2 hu.2.1))
          ∂(cP.prod cQ)) =
        -∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y ∂(cP.prod cQ) := by
      congr 2; ext pq
      rw [hsum_edge (fun h u ↦ eBetheEdge h u * Real.exp (-y * eBetheEdge h u)) pq,
        hsum_edge (fun h u ↦ Real.exp (-y * eBetheEdge h u)) pq, ← uZeroTEdge_apply]
    rw [hphi_eq, hu_eq] at hraw
    exact hraw
  have hF_sum : HasDerivAt (fun t ↦ (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) *
      ∑ k ∈ Finset.Icc 1 kMax, pDeg k * ∫ pVec : Fin k → (ℤ → ℝ),
        phiZeroTFactor dMax J pVec t ∂(Measure.pi fun _ : Fin k ↦ cP))
      ((profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax,
        pDeg k * -∫ pVec : Fin k → (ℤ → ℝ), uZeroTFactor dMax J pVec y
          ∂(Measure.pi fun _ : Fin k ↦ cP)) y :=
    (HasDerivAt.fun_sum fun k _ ↦ (hfac k).const_mul (pDeg k)).const_mul _
  have hV_sum : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ sIdx : ZMod 2,
      ∑ d ∈ Finset.Icc 1 dMax, lam d * ∫ qVec : Fin d → (ℤ → ℝ),
        phiZeroTVar J qVec (spinOfBitInt sIdx) t ∂(Measure.pi fun _ : Fin d ↦ cQ))
      ((1 / 2 : ℝ) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax,
        lam d * -∫ qVec : Fin d → (ℤ → ℝ), uZeroTVar J qVec (spinOfBitInt sIdx) y
          ∂(Measure.pi fun _ : Fin d ↦ cQ)) y :=
    (HasDerivAt.fun_sum fun sIdx _ ↦
      HasDerivAt.fun_sum fun d _ ↦ (hvar sIdx d).const_mul (lam d)).const_mul _
  simp_rw [phiZeroT1RSB_apply]
  refine ((hF_sum.fun_add hV_sum).fun_sub (hedge.const_mul _)).congr_deriv ?_
  rw [uIntZeroT1RSB_apply]; simp only [mul_neg, Finset.sum_neg_distrib, neg_sub]; ring

private lemma integral_pi_dirac_log_exp {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (n : ℕ) (E : (Fin n → ℤ) → ℝ) (y : ℝ) :
    (∫ v : Fin n → (ℤ → ℝ), Real.log (∑ w : Fin n → ↥S,
        Real.exp (-y * E fun i ↦ (w i).1) * ∏ i : Fin n, v i (w i).1)
        ∂(Measure.pi fun _ : Fin n ↦ zeroTDiracLift S p)) =
      -y * ∑ w : Fin n → ↥S, (∏ i : Fin n, p (w i).1) * E fun i ↦ (w i).1 := by
  rw [integral_pi_zeroTDiracLift hp n (measurable_pi_log_exp_sum E y), Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simp_rw [prod_ite_subtype_eq_one w]; simp [Real.log_exp]; ring

private lemma integral_pi_dirac_ratio_exp {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (n : ℕ) (E : (Fin n → ℤ) → ℝ) (y : ℝ) :
    (∫ v : Fin n → (ℤ → ℝ), (∑ w : Fin n → ↥S, E (fun i ↦ (w i).1) *
        Real.exp (-y * E fun i ↦ (w i).1) * ∏ i : Fin n, v i (w i).1) /
        (∑ w : Fin n → ↥S, Real.exp (-y * E fun i ↦ (w i).1) * ∏ i : Fin n, v i (w i).1)
        ∂(Measure.pi fun _ : Fin n ↦ zeroTDiracLift S p)) =
      ∑ w : Fin n → ↥S, (∏ i : Fin n, p (w i).1) * E fun i ↦ (w i).1 := by
  rw [integral_pi_zeroTDiracLift hp n (measurable_pi_ratio_exp_sum E y)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simp_rw [prod_ite_subtype_eq_one w]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

private lemma sum_sp_dirac (S T : Finset ℤ) {h₀ u₀ : ℤ} (hh₀ : h₀ ∈ S) (hu₀ : u₀ ∈ T)
    (g : ℤ → ℤ → ℝ) :
    (∑ h ∈ S, ∑ u ∈ T, g h u * (if h = h₀ then (1 : ℝ) else 0) *
      (if u = u₀ then (1 : ℝ) else 0)) = g h₀ u₀ := by
  rw [Finset.sum_eq_single h₀ (fun h _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hne])
    fun hc ↦ absurd hh₀ hc,
    Finset.sum_eq_single u₀ (fun u _ hne ↦ by simp [hne]) fun hc ↦ absurd hu₀ hc]
  simp

private lemma phiZeroTEdge_dirac {dMax J : ℕ} {h₀ u₀ : ℤ}
    (hh₀ : h₀ ∈ spVarDomain dMax J) (hu₀ : u₀ ∈ spDomain J) (y : ℝ) :
    phiZeroTEdge dMax J (fun a ↦ if a = h₀ then (1 : ℝ) else 0)
      (fun b ↦ if b = u₀ then (1 : ℝ) else 0) y = -y * eBetheEdge h₀ u₀ := by
  rw [phiZeroTEdge_apply, sum_sp_dirac _ _ hh₀ hu₀ fun h u ↦ Real.exp (-y * eBetheEdge h u),
    Real.log_exp]

private lemma uZeroTEdge_dirac {dMax J : ℕ} {h₀ u₀ : ℤ}
    (hh₀ : h₀ ∈ spVarDomain dMax J) (hu₀ : u₀ ∈ spDomain J) (y : ℝ) :
    uZeroTEdge dMax J (fun a ↦ if a = h₀ then (1 : ℝ) else 0)
      (fun b ↦ if b = u₀ then (1 : ℝ) else 0) y = eBetheEdge h₀ u₀ := by
  rw [uZeroTEdge_apply,
    sum_sp_dirac _ _ hh₀ hu₀ (fun h u ↦ eBetheEdge h u * Real.exp (-y * eBetheEdge h u)),
    sum_sp_dirac _ _ hh₀ hu₀ (fun h u ↦ Real.exp (-y * eBetheEdge h u)),
    mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- Dirac RS collapse of the zero-`T` 1RSB potential:
`Φ_e^{1rsb}(y) = -y E^{rs}` on `(zeroTDiracLift p, zeroTDiracLift q)`. -/
theorem phiZeroT1RSB_diracLift (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    {p q : ℤ → ℝ} (hp : IsIntProbOn (spVarDomain dMax J) p) (hq : IsIntProbOn (spDomain J) q) :
    phiZeroT1RSB lam pDeg dMax kMax J y
      (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q) =
      -y * zeroTRSEnergy lam pDeg dMax kMax J p q := by
  have hedge : (∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge dMax J pq.1 pq.2 y
      ∂((zeroTDiracLift (spVarDomain dMax J) p).prod (zeroTDiracLift (spDomain J) q))) =
      -y * ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J, p h * q u * eBetheEdge h u := by
    rw [integral_prod_zeroTDiracLift hp hq (measurable_phiZeroTEdge dMax J y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [phiZeroTEdge_dirac hh hu y]; ring
  rw [phiZeroT1RSB_apply, zeroTRSEnergy_apply]
  simp_rw [phiZeroTFactor_apply, phiZeroTVar_apply, integral_pi_dirac_log_exp hp,
    integral_pi_dirac_log_exp hq, hedge, mul_left_comm _ (-y), ← Finset.mul_sum]; ring

/-- Dirac RS collapse of the zero-`T` 1RSB internal energy:
`U_{int}^{1rsb}(y) = E^{rs}` on `(zeroTDiracLift p, zeroTDiracLift q)`. -/
theorem uIntZeroT1RSB_diracLift (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    {p q : ℤ → ℝ} (hp : IsIntProbOn (spVarDomain dMax J) p) (hq : IsIntProbOn (spDomain J) q) :
    uIntZeroT1RSB lam pDeg dMax kMax J y
      (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q) =
      zeroTRSEnergy lam pDeg dMax kMax J p q := by
  have hedge : (∫ pq : (ℤ → ℝ) × (ℤ → ℝ), uZeroTEdge dMax J pq.1 pq.2 y
      ∂((zeroTDiracLift (spVarDomain dMax J) p).prod (zeroTDiracLift (spDomain J) q))) =
      ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J, p h * q u * eBetheEdge h u := by
    rw [integral_prod_zeroTDiracLift hp hq (measurable_uZeroTEdge dMax J y)]
    exact Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun u hu ↦ by
      rw [uZeroTEdge_dirac hh hu y]
  rw [uIntZeroT1RSB_apply, zeroTRSEnergy_apply]
  simp_rw [uZeroTFactor_apply, uZeroTVar_apply, integral_pi_dirac_ratio_exp hp,
    integral_pi_dirac_ratio_exp hq, hedge]; ring

/-- Vanishing zero-`T` complexity `\Sigma_e(y) = 0` on the Dirac RS lift. -/
theorem complexityZeroT1RSB_diracLift (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y : ℝ)
    {p q : ℤ → ℝ} (hp : IsIntProbOn (spVarDomain dMax J) p) (hq : IsIntProbOn (spDomain J) q) :
    complexityZeroT1RSB
      (phiZeroT1RSB lam pDeg dMax kMax J y
        (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q))
      (uIntZeroT1RSB lam pDeg dMax kMax J y
        (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q)) y = 0 := by
  rw [complexityZeroT1RSB_apply, phiZeroT1RSB_diracLift lam pDeg dMax kMax J y hp hq,
    uIntZeroT1RSB_diracLift lam pDeg dMax kMax J y hp hq]; ring

end ZeroTPotentialAndEnergy

/-! ### 2. Section V.1 Admissibility, Witness Evaluation, and Errata Refutations -/

section SectionV1AndErrata

/-- Averaged distribution of cavity fields `P^{avg}(h) = ∫ P(h) d\mathcal{P}^{1rsb}(P)` (`(31)`).
-/
noncomputable def zeroTAvgFieldDist (cP : Measure (ℤ → ℝ)) (h : ℤ) : ℝ := ∫ p : ℤ → ℝ, p h ∂cP
/-- Definitional unfolding of `zeroTAvgFieldDist`. -/
theorem zeroTAvgFieldDist_def :
    zeroTAvgFieldDist = fun (cP : Measure (ℤ → ℝ)) (h : ℤ) ↦ ∫ p : ℤ → ℝ, p h ∂cP := by rfl
/-- Pointwise evaluation of `zeroTAvgFieldDist`. -/
@[simp, grind =] theorem zeroTAvgFieldDist_apply (cP : Measure (ℤ → ℝ)) (h : ℤ) :
    zeroTAvgFieldDist cP h = ∫ p : ℤ → ℝ, p h ∂cP := by rfl

/-- `zeroTAvgFieldDist cP` is a probability distribution on `spVarDomain dMax J` whenever `cP` is
a probability measure a.e.-supported on `IsIntProbOn (spVarDomain dMax J)`. -/
theorem isIntProbOn_zeroTAvgFieldDist {dMax J : ℕ} {cP : Measure (ℤ → ℝ)}
    [IsProbabilityMeasure cP] (hcP : ∀ᵐ p ∂cP, IsIntProbOn (spVarDomain dMax J) p) :
    IsIntProbOn (spVarDomain dMax J) (zeroTAvgFieldDist cP) := by
  have hint : ∀ z : ℤ, Integrable (fun p : ℤ → ℝ ↦ p z) cP := fun z ↦
    Integrable.of_bound (measurable_pi_apply z).aestronglyMeasurable 1
      (hcP.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg z)]; exact hp.le_one z)
  refine (isIntProbOn_iff _ _).mpr ⟨fun z ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [zeroTAvgFieldDist_apply]; exact integral_nonneg_of_ae (hcP.mono fun p hp ↦ hp.nonneg z)
  · rw [zeroTAvgFieldDist_apply,
      integral_congr_ae (hcP.mono fun p hp ↦ hp.eq_zero_of_not_mem hz), integral_zero]
  · simp_rw [zeroTAvgFieldDist_apply]; rw [← integral_finsetSum _ fun z _ ↦ hint z]
    rw [integral_congr_ae (hcP.mono fun p hp ↦ hp.sum_eq_one)]; simp

/-- On a Dirac lift `zeroTDiracLift S p`, `zeroTAvgFieldDist` recovers `p`. -/
theorem zeroTAvgFieldDist_zeroTDiracLift {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    (h : ℤ) : zeroTAvgFieldDist (zeroTDiracLift S p) h = p h := by
  rw [zeroTAvgFieldDist_apply, zeroTDiracLift_apply,
    integral_finsetSum_ofReal_dirac S p (fun z _ ↦ hp.nonneg z) _ (measurable_pi_apply h)]
  by_cases hh : h ∈ S
  · rw [Finset.sum_eq_single h (fun z _ hne ↦ by simp [hne.symm]) (fun hc ↦ absurd hh hc)]; simp
  · rw [hp.eq_zero_of_not_mem hh]
    exact Finset.sum_eq_zero fun z hz ↦ by simp [show h ≠ z from fun heq ↦ hh (heq ▸ hz)]

/-- Repaired internal distortion `D_{int}(U) = (1 + U) / 2` (correcting `2 U - 1` at
`cavity_method_results.tex:27`). -/
noncomputable def zeroTInternalDistortion (U : ℝ) : ℝ := (1 + U) / 2
/-- Definitional unfolding of `zeroTInternalDistortion`. -/
theorem zeroTInternalDistortion_def : zeroTInternalDistortion = fun U : ℝ ↦ (1 + U) / 2 := by rfl
/-- Pointwise evaluation of `zeroTInternalDistortion`. -/
@[simp, grind =] theorem zeroTInternalDistortion_apply (U : ℝ) :
    zeroTInternalDistortion U = (1 + U) / 2 := by rfl

/-- `zeroTInternalDistortion` coincides with `zeroTDistortion`. -/
theorem zeroTInternalDistortion_eq_zeroTDistortion (U : ℝ) :
    zeroTInternalDistortion U = zeroTDistortion U := by
  rw [zeroTInternalDistortion_apply, zeroTDistortion_apply]

/-- Admissibility conditions for a zero-`T` Parisi parameter `y` (`cavity_method_results.tex:33`):
positive complexity `0 < Σ_e`, distortion above the rate-distortion bound `D_I < D_{int}`, and
zero averaged weight at the cutoff boundary `P^{avg}(±J) = 0`. -/
noncomputable def IsAdmissibleZeroTParisi (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y D_I : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) : Prop :=
  let Phi := phiZeroT1RSB lam pDeg dMax kMax J y cP cQ
  let U := uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ
  0 < complexityZeroT1RSB Phi U y ∧ D_I < zeroTInternalDistortion U ∧
    zeroTAvgFieldDist cP (J : ℤ) = 0 ∧ zeroTAvgFieldDist cP (-(J : ℤ)) = 0
/-- Definitional unfolding of `IsAdmissibleZeroTParisi`. -/
theorem isAdmissibleZeroTParisi_def (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (y D_I : ℝ)
    (cP cQ : Measure (ℤ → ℝ)) :
    IsAdmissibleZeroTParisi lam pDeg dMax kMax J y D_I cP cQ =
      (0 < complexityZeroT1RSB (phiZeroT1RSB lam pDeg dMax kMax J y cP cQ)
        (uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ) y ∧
        D_I < zeroTInternalDistortion (uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ) ∧
        zeroTAvgFieldDist cP (J : ℤ) = 0 ∧ zeroTAvgFieldDist cP (-(J : ℤ)) = 0) := by rfl
/-- Characterization of `IsAdmissibleZeroTParisi`. -/
@[simp, grind =] theorem isAdmissibleZeroTParisi_iff (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ)
    (y D_I : ℝ) (cP cQ : Measure (ℤ → ℝ)) :
    IsAdmissibleZeroTParisi lam pDeg dMax kMax J y D_I cP cQ ↔
      0 < complexityZeroT1RSB (phiZeroT1RSB lam pDeg dMax kMax J y cP cQ)
        (uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ) y ∧
        D_I < zeroTInternalDistortion (uIntZeroT1RSB lam pDeg dMax kMax J y cP cQ) ∧
        zeroTAvgFieldDist cP (J : ℤ) = 0 ∧ zeroTAvgFieldDist cP (-(J : ℤ)) = 0 := by rfl

/-- No trivial Dirac RS lift is admissible under `IsAdmissibleZeroTParisi`, since `Σ_e = 0`. -/
theorem not_isAdmissibleZeroTParisi_diracLift (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ)
    (y D_I : ℝ) {p q : ℤ → ℝ} (hp : IsIntProbOn (spVarDomain dMax J) p)
    (hq : IsIntProbOn (spDomain J) q) :
    ¬IsAdmissibleZeroTParisi lam pDeg dMax kMax J y D_I
      (zeroTDiracLift (spVarDomain dMax J) p) (zeroTDiracLift (spDomain J) q) := by
  intro hadm; obtain ⟨hpos, _⟩ := (isAdmissibleZeroTParisi_iff _ _ _ _ _ _ _ _ _).mp hadm
  rw [complexityZeroT1RSB_diracLift lam pDeg dMax kMax J y hp hq] at hpos; exact lt_irrefl 0 hpos

private lemma spDomain_one_eq : spDomain 1 = ({-1, 0, 1} : Finset ℤ) := by
  ext z; simp only [mem_spDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma spVarDomain_two_one_eq : spVarDomain 2 1 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  ext z; simp only [mem_spVarDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma isIntProbOn_unif {S : Finset ℤ} (hS : S.Nonempty) :
    IsIntProbOn S (fun z ↦ if z ∈ S then (1 : ℝ) / S.card else 0) :=
  (isIntProbOn_iff _ _).mpr ⟨fun z ↦ by split_ifs <;> positivity,
    fun z hz ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc hz, by
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')]⟩

/-- Non-vacuity witness for `IsAdmissibleZeroTParisi`: an explicit probability measure pair `(cP,
cQ)` supported on `IsIntProbOn` laws with valid profiles, `0 < Σ_e`, `0 < D_{int}`, and
`P^{avg}(±2) = 0`. -/
theorem exists_isAdmissibleZeroTParisi :
    ∃ (lam pDeg : ℕ → ℝ) (cP cQ : Measure (ℤ → ℝ)),
      (∀ d ∈ Finset.Icc 1 1, 0 ≤ lam d) ∧ (∀ k ∈ Finset.Icc 1 1, 0 ≤ pDeg k) ∧
      0 < profileAvgDeg lam 1 ∧ 0 < profileAvgDeg pDeg 1 ∧
      IsProbabilityMeasure cP ∧ IsProbabilityMeasure cQ ∧
      (∀ᵐ p ∂cP, IsIntProbOn (spVarDomain 1 2) p) ∧
      (∀ᵐ q ∂cQ, IsIntProbOn (spDomain 2) q) ∧
      IsAdmissibleZeroTParisi lam pDeg 1 1 2 2 0 cP cQ := by
  let prof : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let p₀ : ℤ → ℝ := fun h ↦ if h = 0 ∨ h = 1 then 1 / 2 else 0
  let q₀ : ℤ → ℝ := fun u ↦ if u = -1 then 1 else 0
  have hsp12 : spVarDomain 1 2 = ({-1, 0, 1} : Finset ℤ) := by
    ext z; simp only [mem_spVarDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsp2 : spDomain 2 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    ext z; simp only [mem_spDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hp₀ : IsIntProbOn (spVarDomain 1 2) p₀ := (isIntProbOn_iff _ _).mpr
    ⟨fun z ↦ by dsimp [p₀]; split_ifs <;> norm_num,
      fun z hz ↦ by
        rw [hsp12] at hz; simp [p₀, show z ≠ 0 from fun h ↦ hz (by simp [h]),
          show z ≠ 1 from fun h ↦ hz (by simp [h])],
      by rw [hsp12]; norm_num [p₀, Finset.sum_insert, Finset.sum_singleton]⟩
  have hq₀ : IsIntProbOn (spDomain 2) q₀ := (isIntProbOn_iff _ _).mpr
    ⟨fun z ↦ by dsimp [q₀]; split_ifs <;> norm_num,
      fun z hz ↦ by rw [hsp2] at hz; simp [q₀, show z ≠ -1 from fun h ↦ hz (by simp [h])],
      by rw [hsp2]; norm_num [q₀, Finset.sum_insert, Finset.sum_singleton]⟩
  let cP : Measure (ℤ → ℝ) := Measure.dirac p₀; let cQ : Measure (ℤ → ℝ) := Measure.dirac q₀
  have hfac_zero : ∀ h : Fin 1 → ↥(spVarDomain 1 2),
      p₀ (h 0).1 ≠ 0 → eBetheFactorSoft 2 (fun j ↦ (h j).1) = 0 := fun h hpz ↦ by
    have hx : (h 0).1 = 0 ∨ (h 0).1 = 1 := by by_contra hnot; apply hpz; simp [p₀, hnot]
    rw [show (fun j : Fin 1 ↦ (h j).1) = fun _ ↦ (h 0).1 from
      funext fun j ↦ by rw [Fin.eq_zero j]]
    rcases hx with h0 | h1
    · simp [h0, eBetheFactorSoft_apply, heaviside_apply]
    · simp [h1, eBetheFactorSoft_apply, heaviside_apply]
  have hfac_phi : phiZeroTFactor 1 2 (fun _ : Fin 1 ↦ p₀) 2 = 0 := by
    rw [phiZeroTFactor_apply]
    have hterm : ∀ h : Fin 1 → ↥(spVarDomain 1 2), Real.exp (-2 * eBetheFactorSoft 2
        (fun j ↦ (h j).1)) * ∏ j : Fin 1, p₀ (h j).1 = p₀ (h 0).1 := fun h ↦ by
      rw [Fin.prod_univ_one]; by_cases hpz : p₀ (h 0).1 = 0
      · rw [hpz, mul_zero]
      · rw [hfac_zero h hpz, mul_zero, Real.exp_zero, one_mul]
    simp_rw [hterm, ← (finOneEquiv ↥(spVarDomain 1 2)).sum_comp, finOneEquiv_apply,
      Finset.sum_coe_sort (spVarDomain 1 2) p₀, hp₀.sum_eq_one, Real.log_one]
  have hfac_u : uZeroTFactor 1 2 (fun _ : Fin 1 ↦ p₀) 2 = 0 := by
    rw [uZeroTFactor_apply, Finset.sum_eq_zero (fun h _ ↦ by
      rw [Fin.prod_univ_one]; by_cases hpz : p₀ (h 0).1 = 0
      · rw [hpz, mul_zero]
      · rw [hfac_zero h hpz, zero_mul, zero_mul]), zero_div]
  let u0 : Fin 1 → ↥(spDomain 2) := fun _ ↦ ⟨-1, by rw [hsp2]; decide⟩
  have hq_prod : ∀ u : Fin 1 → ↥(spDomain 2),
      (∏ a : Fin 1, q₀ (u a).1) = if u = u0 then (1 : ℝ) else 0 := fun u ↦ by
    rw [Fin.prod_univ_one]; by_cases hu : u = u0
    · subst hu; simp [u0, q₀]
    · have hne : (u 0).1 ≠ -1 := fun hc ↦
        hu (funext fun j ↦ Subtype.ext (by rw [Fin.eq_zero j, hc]))
      simp [q₀, hne, ite_eq_right_iff.mpr fun hc ↦ absurd hc hu]
  have hedge0 : (∑ h ∈ spVarDomain 1 2, ∑ u ∈ spDomain 2,
      Real.exp (-2 * eBetheEdge h u) * p₀ h * q₀ u) = (1 + Real.exp (-4)) / 2 := by
    rw [hsp12, hsp2]; norm_num [Finset.sum_insert, Finset.sum_singleton, p₀, q₀, eBetheEdge_apply]
    ring
  have hedge1 : (∑ h ∈ spVarDomain 1 2, ∑ u ∈ spDomain 2,
      eBetheEdge h u * Real.exp (-2 * eBetheEdge h u) * p₀ h * q₀ u) = Real.exp (-4) := by
    rw [hsp12, hsp2]; norm_num [Finset.sum_insert, Finset.sum_singleton, p₀, q₀, eBetheEdge_apply]
    ring
  have hPhi_eq : phiZeroT1RSB prof prof 1 1 2 2 cP cQ = -Real.log ((1 + Real.exp (-4)) / 2) := by
    rw [phiZeroT1RSB_apply, show profileAvgDeg prof 1 = 1 by simp [profileAvgDeg_apply, prof],
      div_one, one_mul, zmod2_sum_univ]
    simp only [Finset.Icc_self, Finset.sum_singleton, show prof 1 = 1 by simp [prof], one_mul,
      cP, cQ, measure_pi_dirac, Measure.dirac_prod_dirac, show spinOfBitInt 0 = 1 by simp,
      show spinOfBitInt 1 = -1 by simp,
      integral_dirac' _ _ (measurable_phiZeroTFactor 1 2 1 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_phiZeroTVar 2 1 1 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_phiZeroTVar 2 1 (-1) 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_phiZeroTEdge 1 2 2).stronglyMeasurable]
    simp only [hfac_phi, zero_add, phiZeroTVar_apply, hq_prod, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.log_exp]
    rw [show -2 * eBetheVar 1 (fun a ↦ (u0 a).1) + -2 * eBetheVar (-1) (fun a ↦ (u0 a).1) = 0
      by simp [eBetheVar_apply, u0]; norm_num, phiZeroTEdge_apply, hedge0]; ring
  have hU_eq : uIntZeroT1RSB prof prof 1 1 2 2 cP cQ =
      -(2 * Real.exp (-4) / (1 + Real.exp (-4))) := by
    rw [uIntZeroT1RSB_apply, show profileAvgDeg prof 1 = 1 by simp [profileAvgDeg_apply, prof],
      div_one, one_mul, zmod2_sum_univ]
    simp only [Finset.Icc_self, Finset.sum_singleton, show prof 1 = 1 by simp [prof], one_mul,
      cP, cQ, measure_pi_dirac, Measure.dirac_prod_dirac, show spinOfBitInt 0 = 1 by simp,
      show spinOfBitInt 1 = -1 by simp,
      integral_dirac' _ _ (measurable_uZeroTFactor 1 2 1 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_uZeroTVar 2 1 1 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_uZeroTVar 2 1 (-1) 2).stronglyMeasurable,
      integral_dirac' _ _ (measurable_uZeroTEdge 1 2 2).stronglyMeasurable]
    simp only [hfac_u, zero_add, uZeroTVar_apply, hq_prod, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    rw [show eBetheVar 1 (fun a ↦ (u0 a).1) + eBetheVar (-1) (fun a ↦ (u0 a).1) = 0 by
      simp [eBetheVar_apply, u0]; norm_num, uZeroTEdge_apply, hedge0, hedge1]
    have : 0 < 1 + Real.exp (-4) := by positivity
    field_simp; ring
  have he4 : (16 : ℝ) < Real.exp 4 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (show (16 : ℝ) = 2 ^ 4 by norm_num) ▸ pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
  have hexp_lt : Real.exp (-4) < 1 / 16 := by
    rw [show (-4 : ℝ) = -(4 : ℝ) by rfl, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact he4)
  have ht_pos : 0 < Real.exp (-4) := Real.exp_pos _
  have hlog_lt := Real.log_lt_sub_one_of_pos (by positivity : 0 < (1 + Real.exp (-4)) / 2)
    (by linarith)
  have hSigma_pos : 0 < complexityZeroT1RSB (phiZeroT1RSB prof prof 1 1 2 2 cP cQ)
      (uIntZeroT1RSB prof prof 1 1 2 2 cP cQ) 2 := by
    rw [complexityZeroT1RSB_apply, hPhi_eq, hU_eq]; have : 0 < 1 + Real.exp (-4) := by positivity
    have hpoly : (1 + Real.exp (-4)) / 2 - 1 + 4 * Real.exp (-4) / (1 + Real.exp (-4)) < 0 :=
      (show (1 + Real.exp (-4)) / 2 - 1 + 4 * Real.exp (-4) / (1 + Real.exp (-4)) =
          ((Real.exp (-4)) ^ 2 + 8 * Real.exp (-4) - 1) / (2 * (1 + Real.exp (-4))) by
        field_simp; ring) ▸ div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith [show 2 * -(2 * Real.exp (-4) / (1 + Real.exp (-4))) =
      -(4 * Real.exp (-4) / (1 + Real.exp (-4))) by ring]
  have hDist_pos : 0 < zeroTInternalDistortion (uIntZeroT1RSB prof prof 1 1 2 2 cP cQ) := by
    rw [zeroTInternalDistortion_apply, hU_eq]; have : 0 < 1 + Real.exp (-4) := by positivity
    rw [show (1 + -(2 * Real.exp (-4) / (1 + Real.exp (-4)))) / 2 =
        (1 - Real.exp (-4)) / (2 * (1 + Real.exp (-4))) by field_simp; ring]
    exact div_pos (by linarith) (by positivity)
  have havg_eq : ∀ z : ℤ, zeroTAvgFieldDist cP z = p₀ z := fun z ↦ by
    rw [zeroTAvgFieldDist_apply]; change ∫ p : ℤ → ℝ, p z ∂(Measure.dirac p₀) = p₀ z
    exact integral_dirac' (fun p : ℤ → ℝ ↦ p z) p₀ (measurable_pi_apply z).stronglyMeasurable
  exact ⟨prof, prof, cP, cQ, fun d _ ↦ by dsimp [prof]; split_ifs <;> norm_num,
    fun k _ ↦ by dsimp [prof]; split_ifs <;> norm_num,
    by simp [profileAvgDeg_apply, prof], by simp [profileAvgDeg_apply, prof],
    inferInstance, inferInstance, (ae_dirac_iff (measurableSet_isIntProbOn _)).mpr hp₀,
    (ae_dirac_iff (measurableSet_isIntProbOn _)).mpr hq₀,
    (isAdmissibleZeroTParisi_iff _ _ _ _ _ _ _ _ _).mpr ⟨hSigma_pos, hDist_pos,
      by rw [havg_eq]; simp [p₀], by rw [havg_eq]; simp [p₀]⟩⟩

/-- Refutation of literal `sections/cavity_method_results.tex:27` (`D_{int}(y) = 2 U_{int}(y) - 1`)
on the Dirac-lifted `(2, 2)`-regular witness (`U = -1 / 3`): literal gives `-5 / 3`, whereas the
true `zeroTInternalDistortion` gives `1 / 3`. -/
theorem exists_literalEq27_ne_zeroTInternalDistortion :
    let cP := zeroTDiracLift (spVarDomain 2 1) witnessPZeroT
    let cQ := zeroTDiracLift (spDomain 1) witnessQZeroT
    let U := uIntZeroT1RSB reg22Profile reg22Profile 2 2 1 1 cP cQ
    2 * U - 1 = -5 / 3 ∧ zeroTInternalDistortion U = 1 / 3 ∧
      2 * U - 1 ≠ zeroTInternalDistortion U := by
  dsimp only
  rw [uIntZeroT1RSB_diracLift _ _ _ _ _ _ isIntProbOn_witnessPZeroT isIntProbOn_witnessQZeroT,
    zeroTRSEnergy_witnessZeroT, zeroTInternalDistortion_apply]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Refutation of literal `sections/cavity_method_equations.tex:325` (`+y * eBetheEdge` sign in
`\phi_{e,ia}`): at `y = 1` on the Dirac-lifted `(2, 2)`-regular witness, literal `(325)` yields
complexity `-16 / 9 ≠ 0`. -/
theorem exists_literalEq325_ne_zeroComplexity_diracLift :
    let cP := zeroTDiracLift (spVarDomain 2 1) witnessPZeroT
    let cQ := zeroTDiracLift (spDomain 1) witnessQZeroT
    let phiLitEdge := fun (p q : ℤ → ℝ) ↦ Real.log (∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      Real.exp (1 * eBetheEdge h u) * p h * q u)
    let PhiLit :=
      (profileAvgDeg reg22Profile 2 / profileAvgDeg reg22Profile 2) *
        ∑ k ∈ Finset.Icc 1 2, reg22Profile k *
          ∫ pVec : Fin k → (ℤ → ℝ), phiZeroTFactor 2 1 pVec 1 ∂(Measure.pi fun _ : Fin k ↦ cP) +
      (1 / 2) * ∑ sIdx : ZMod 2, ∑ d ∈ Finset.Icc 1 2, reg22Profile d *
        ∫ qVec : Fin d → (ℤ → ℝ), phiZeroTVar 1 qVec (spinOfBitInt sIdx) 1
          ∂(Measure.pi fun _ : Fin d ↦ cQ) -
      profileAvgDeg reg22Profile 2 * ∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiLitEdge pq.1 pq.2 ∂(cP.prod cQ)
    let U := uIntZeroT1RSB reg22Profile reg22Profile 2 2 1 1 cP cQ
    complexityZeroT1RSB PhiLit U 1 = -16 / 9 ∧ complexityZeroT1RSB PhiLit U 1 ≠ 0 := by
  dsimp only
  set cP := zeroTDiracLift (spVarDomain 2 1) witnessPZeroT
  set cQ := zeroTDiracLift (spDomain 1) witnessQZeroT
  have hedge_sum : (∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      witnessPZeroT h * witnessQZeroT u * eBetheEdge h u) = 4 / 9 := by
    rw [spVarDomain_two_one_eq, spDomain_one_eq]
    norm_num [Finset.sum_insert, Finset.sum_singleton, witnessPZeroT_apply, witnessQZeroT_apply,
      spDomain_one_eq, spVarDomain_two_one_eq, eBetheEdge_apply]
  have havg2 : profileAvgDeg reg22Profile 2 = 2 := by
    rw [profileAvgDeg_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [reg22Profile_apply]
  have hintEdge : ∀ t : ℝ,
      (∫ pq : (ℤ → ℝ) × (ℤ → ℝ), phiZeroTEdge 2 1 pq.1 pq.2 t ∂(cP.prod cQ)) =
      -t * (4 / 9) := fun t ↦ by
    rw [integral_prod_zeroTDiracLift isIntProbOn_witnessPZeroT isIntProbOn_witnessQZeroT
      (measurable_phiZeroTEdge 2 1 t), ← hedge_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [phiZeroTEdge_dirac hh hu t]; ring
  have hPhiTrue : phiZeroT1RSB reg22Profile reg22Profile 2 2 1 1 cP cQ = 1 / 3 := by
    rw [phiZeroT1RSB_diracLift _ _ _ _ _ _ isIntProbOn_witnessPZeroT isIntProbOn_witnessQZeroT,
      zeroTRSEnergy_witnessZeroT]; norm_num
  have hU : uIntZeroT1RSB reg22Profile reg22Profile 2 2 1 1 cP cQ = -1 / 3 := by
    rw [uIntZeroT1RSB_diracLift _ _ _ _ _ _ isIntProbOn_witnessPZeroT isIntProbOn_witnessQZeroT,
      zeroTRSEnergy_witnessZeroT]
  rw [phiZeroT1RSB_apply, havg2, hintEdge 1] at hPhiTrue
  rw [show (fun pq : (ℤ → ℝ) × (ℤ → ℝ) ↦ Real.log (∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      Real.exp (1 * eBetheEdge h u) * pq.1 h * pq.2 u)) =
      fun pq ↦ phiZeroTEdge 2 1 pq.1 pq.2 (-1) from by
      ext ⟨p, q⟩; simp only [phiZeroTEdge_apply, neg_neg, one_mul],
    complexityZeroT1RSB_apply, hU, havg2, hintEdge (-1)]
  exact ⟨by linarith [hPhiTrue], by linarith [hPhiTrue]⟩

/-- Refutation of literal `sections/cavity_method_equations.tex:342` (missing `∑_{h,u}` in the
denominator and `+y E_{ia}` sign): on the uniform strictly positive distribution over
`[-2, 2] × [-1, 1]` at `y = 0`, literal `(342)` collapses to the unnormalized sum `8`, whereas the
repaired `uZeroTEdge` evaluates to `8 / 15`. -/
theorem exists_literalEq342_ne_uZeroTEdge :
    let pUnif : ℤ → ℝ := fun h ↦ if h ∈ spVarDomain 2 1 then 1 / 5 else 0
    let qUnif : ℤ → ℝ := fun u ↦ if u ∈ spDomain 1 then 1 / 3 else 0
    let uLit342 := fun (p q : ℤ → ℝ) (y : ℝ) ↦ ∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      (eBetheEdge h u * Real.exp (y * eBetheEdge h u) * p h * q u) /
        (Real.exp (y * eBetheEdge h u) * p h * q u)
    IsIntProbOn (spVarDomain 2 1) pUnif ∧ IsIntProbOn (spDomain 1) qUnif ∧
      uLit342 pUnif qUnif 0 = 8 ∧ uZeroTEdge 2 1 pUnif qUnif 0 = 8 / 15 ∧
      uLit342 pUnif qUnif 0 ≠ uZeroTEdge 2 1 pUnif qUnif 0 := by
  dsimp only
  let pUnif : ℤ → ℝ := fun h ↦ if h ∈ spVarDomain 2 1 then 1 / 5 else 0
  let qUnif : ℤ → ℝ := fun u ↦ if u ∈ spDomain 1 then 1 / 3 else 0
  have hp : IsIntProbOn (spVarDomain 2 1) pUnif := by
    simpa [pUnif, show ((spVarDomain 2 1).card : ℝ) = 5 by rw [spVarDomain_two_one_eq]; norm_num]
      using isIntProbOn_unif (spVarDomain_nonempty 2 1)
  have hq : IsIntProbOn (spDomain 1) qUnif := by
    simpa [qUnif, show ((spDomain 1).card : ℝ) = 3 by rw [spDomain_one_eq]; norm_num]
      using isIntProbOn_unif (spDomain_nonempty 1)
  have hlit : (∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      (eBetheEdge h u * Real.exp ((0 : ℝ) * eBetheEdge h u) * pUnif h * qUnif u) /
        (Real.exp ((0 : ℝ) * eBetheEdge h u) * pUnif h * qUnif u)) = 8 := by
    rw [spVarDomain_two_one_eq, spDomain_one_eq]
    norm_num [Finset.sum_insert, Finset.sum_singleton, pUnif, qUnif, spVarDomain_two_one_eq,
      spDomain_one_eq, eBetheEdge_apply]
  have htrue : uZeroTEdge 2 1 pUnif qUnif 0 = 8 / 15 := by
    rw [uZeroTEdge_apply, spVarDomain_two_one_eq, spDomain_one_eq]
    norm_num [Finset.sum_insert, Finset.sum_singleton, pUnif, qUnif, spVarDomain_two_one_eq,
      spDomain_one_eq, eBetheEdge_apply]
  exact ⟨hp, hq, hlit, htrue, by rw [hlit, htrue]; norm_num⟩

end SectionV1AndErrata

end Papers.arxiv_2207_00504
