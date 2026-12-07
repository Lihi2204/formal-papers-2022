module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v2),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.KolmogorovForward
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2210_09571.MainTheorems

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Countable-State Markov Jump Fluxes, Entropy Production, and Jump-Time Measures (Section 4.2)

Foundations for Section 4.2 (`Application for nonequilibrium physics`, eqs. 353–385) of
Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary
Divergences* (`arXiv:2210.09571v2`) for countable-state continuous-time Markov jump processes
(`{S : Type*} [Countable S]` with `Q : ProbabilityTheory.QMatrix S`) and arbitrary nonnegative
summable initial distributions `p₀`:

* `QMatrix.ofMarkovGenerator`, `ctmcStateProb`, `ctmcStateProb_forward_integrated`,
  `hasDerivWithinAt_ctmcStateProb`, `hasDerivAt_ctmcStateProb`,
  `ctmcStateProb_ofMarkovGenerator_eq_vecMul_exp`: continuous-time Markov jump process evolution
  and master equation `dp_n(t)/dt = ∑' m, p_m(t) R_{nm}` (Eq. (35)), plus the
  finite-state matrix exponential bridge.
* `probFlux`, `jumpFreq`, `entropyProdIntegrand`, `totalEntropyProdENN`, `totalEntropyProd`,
  `pseudoEntropyProdENN`, `pseudoEntropyProd`, `dynamicalActivityENN`, `dynamicalActivity`:
  one-way probability fluxes, jump frequencies, total/pseudo-entropy production, and dynamical
  activity (Eqs. (36)–(41)), plus ordered finite-sum equivalences for
  `dynamicalActivity` and `pseudoEntropyProd`.
* `JumpTimeSpace`, `jumpTimeSwap`, `jumpTimeBaseMeasure`, `forwardJumpMeasure`,
  `reverseJumpMeasure`, `isProbabilityMeasure_forwardJumpMeasure`,
  `isProbabilityMeasure_reverseJumpMeasure`, `klDiv_forwardJumpMeasure_reverseJumpMeasure_symm`:
  jump-time probability measures `P` and `P†` and symmetry `D(P ‖ P†) = D(P† ‖ P)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### 1. Countable-state Markov jump process and master equation -/

section MasterEquation

/-- Convert a finite-state Markov generator `Q : Matrix S S ℝ` (`Matrix.IsMarkovGenerator`)
into a countable-state `ProbabilityTheory.QMatrix S`. -/
noncomputable def QMatrix.ofMarkovGenerator {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) : QMatrix S where
  rate := Q
  nonneg_offDiag _ _ h := hQ.offDiag h
  diag_nonpos x := by
    classical
    have hrow := hQ.row_sum x
    have hsplit : ∑ y : S, Q x y = Q x x + ∑ y ∈ Finset.univ.erase x, Q x y :=
      (Finset.add_sum_erase Finset.univ (fun y ↦ Q x y) (Finset.mem_univ x)).symm
    have hoff_nn : 0 ≤ ∑ y ∈ Finset.univ.erase x, Q x y :=
      Finset.sum_nonneg fun y hy ↦ hQ.offDiag (Finset.ne_of_mem_erase hy).symm
    linarith
  summable_offDiag _ := Summable.of_finite
  subconservative x := by
    classical
    rw [tsum_fintype]
    have hoff : ∑ y : S, Set.indicator {x}ᶜ (Q x) y = ∑ y ∈ Finset.univ.erase x, Q x y := by
      rw [← Finset.sum_erase_add Finset.univ (fun y ↦ Set.indicator {x}ᶜ (Q x) y)
          (Finset.mem_univ x)]
      rw [Set.indicator_of_notMem (by simp), add_zero]
      refine Finset.sum_congr rfl fun y hy ↦
        Set.indicator_of_mem (Finset.ne_of_mem_erase hy) (Q x)
    have hsplit : ∑ y : S, Q x y = Q x x + ∑ y ∈ Finset.univ.erase x, Q x y :=
      (Finset.add_sum_erase Finset.univ (fun y ↦ Q x y) (Finset.mem_univ x)).symm
    rw [hoff]
    linarith [hQ.row_sum x]

/-- Pointwise evaluation of `QMatrix.ofMarkovGenerator`. -/
@[simp]
theorem QMatrix.ofMarkovGenerator_apply {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (x y : S) : QMatrix.ofMarkovGenerator Q hQ x y = Q x y := by rfl

/-- Cemetery rate of `QMatrix.ofMarkovGenerator` vanishes everywhere (conservativity). -/
theorem QMatrix.ofMarkovGenerator_cemeteryRate {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (x : S) : (QMatrix.ofMarkovGenerator Q hQ).cemeteryRate x = 0 := by
  rw [QMatrix.cemeteryRate_eq_neg_tsum_row, tsum_fintype]
  simp [hQ.row_sum x]

/-- State probability `p_n(t) = ∑' m, p₀ m * Q.transProb t.toNNReal m n` at time `t` for a
countable-state continuous-time Markov jump process with generator `Q` (where `Q m n = R_{nm}` is
the transition rate from `m` to `n`) and initial distribution `p₀` (eq. 353). -/
noncomputable def ctmcStateProb {S : Type*} [Countable S] (Q : QMatrix S) (p₀ : S → ℝ)
    (t : ℝ) (n : S) : ℝ :=
  let _ : MeasurableSpace S := ⊤
  ∑' m : S, p₀ m * Q.transProb t.toNNReal m n

/-- Definitional unfolding of `ctmcStateProb`. -/
theorem ctmcStateProb_def {S : Type*} [Countable S] (Q : QMatrix S) (p₀ : S → ℝ)
    (t : ℝ) (n : S) :
    ctmcStateProb Q p₀ t n =
      let _ : MeasurableSpace S := ⊤
      ∑' m : S, p₀ m * Q.transProb t.toNNReal m n := by rfl

/-- At `t = 0`, `ctmcStateProb Q p₀ 0 n = p₀ n`. -/
@[simp]
theorem ctmcStateProb_zero {S : Type*} [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (n : S) :
    ctmcStateProb Q p₀ 0 n = p₀ n := by
  classical
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  rw [ctmcStateProb_def, Real.toNNReal_zero]
  simp only [Q.transProb_zero, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single n fun m hm ↦ by simp [hm]]
  simp

/-- Nonnegativity `0 ≤ ctmcStateProb Q p₀ t n` when `0 ≤ p₀`. -/
theorem ctmcStateProb_nonneg {S : Type*} [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ m, 0 ≤ p₀ m) (t : ℝ) (n : S) :
    0 ≤ ctmcStateProb Q p₀ t n := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  exact tsum_nonneg fun m ↦ mul_nonneg (hp₀ m) (Q.transProb_nonneg t.toNNReal m n)

/-- Summability of `m ↦ p₀ m * Q.transProb t.toNNReal m n` when `0 ≤ p₀` and `Summable p₀`. -/
lemma summable_ctmcStateProb_terms {S : Type*} [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀) (t : ℝ) (n : S) :
    let _ : MeasurableSpace S := ⊤
    Summable (fun m : S ↦ p₀ m * Q.transProb t.toNNReal m n) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  exact hp₀_sum.of_nonneg_of_le (fun m ↦ mul_nonneg (hp₀ m) (Q.transProb_nonneg _ m n))
    fun m ↦ mul_le_of_le_one_right (hp₀ m) (Q.transProb_le_one _ m n)

/-- Strict positivity `0 < ctmcStateProb Q p₀ t m` for all `t` whenever `0 ≤ p₀`, `Summable p₀`,
and `0 < p₀ m`. -/
theorem ctmcStateProb_pos {S : Type*} [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀) (t : ℝ) {m : S} (hm : 0 < p₀ m) :
    0 < ctmcStateProb Q p₀ t m := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hsum := summable_ctmcStateProb_terms Q hp₀ hp₀_sum t m
  have hdiag : 0 < Q.transProb t.toNNReal m m :=
    lt_of_lt_of_le (Real.exp_pos _) (Q.transProb_diag_ge_exp t.toNNReal m)
  have hterm : p₀ m * Q.transProb t.toNNReal m m ≤ ctmcStateProb Q p₀ t m := by
    rw [ctmcStateProb_def]
    exact hsum.le_tsum m fun i _ ↦ mul_nonneg (hp₀ i) (Q.transProb_nonneg t.toNNReal i m)
  exact lt_of_lt_of_le (mul_pos hm hdiag) hterm

/-- Continuity of `t ↦ ctmcStateProb Q p₀ t n` on `ℝ`. -/
theorem continuous_ctmcStateProb {S : Type*} [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀) (n : S) :
    Continuous (fun t ↦ ctmcStateProb Q p₀ t n) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  refine continuous_tsum (fun m ↦ continuous_const.mul (Q.continuous_transProb_real m n))
    hp₀_sum fun m t ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hp₀ m) (Q.transProb_nonneg _ m n))]
  exact mul_le_of_le_one_right (hp₀ m) (Q.transProb_le_one _ m n)

/-- Total mass bound: `ctmcStateProb Q p₀ t` is summable with `∑' n, ctmcStateProb Q p₀ t n ≤
∑' m, p₀ m`. -/
theorem summable_and_tsum_ctmcStateProb_le {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀) (t : ℝ) :
    Summable (ctmcStateProb Q p₀ t) ∧ ∑' n : S, ctmcStateProb Q p₀ t n ≤ ∑' m : S, p₀ m := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hrow_sum (m : S) : Summable (fun n : S ↦ p₀ m * Q.transProb t.toNNReal m n) :=
    (Q.summable_transProb t.toNNReal m).mul_left (p₀ m)
  have hrow_le (m : S) : (∑' n : S, p₀ m * Q.transProb t.toNNReal m n) ≤ p₀ m := by
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (hp₀ m) (Q.tsum_transProb_le_one t.toNNReal m)
  have hrow_sum_bd : Summable (fun m : S ↦ ∑' n : S, p₀ m * Q.transProb t.toNNReal m n) :=
    hp₀_sum.of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun n ↦ mul_nonneg (hp₀ m) (Q.transProb_nonneg _ m n)) hrow_le
  have hpair : Summable (fun p : S × S ↦ p₀ p.1 * Q.transProb t.toNNReal p.1 p.2) :=
    (summable_prod_of_nonneg
      fun p ↦ mul_nonneg (hp₀ p.1) (Q.transProb_nonneg _ p.1 p.2)).mpr
      ⟨hrow_sum, hrow_sum_bd⟩
  have hswap : (∑' n : S, ctmcStateProb Q p₀ t n) =
      ∑' m : S, ∑' n : S, p₀ m * Q.transProb t.toNNReal m n := by
    simp only [ctmcStateProb_def]
    exact hpair.tsum_comm' hrow_sum (fun n ↦ summable_ctmcStateProb_terms Q hp₀ hp₀_sum t n)
  have hcol_sum : Summable (ctmcStateProb Q p₀ t) := by
    have hpair' : Summable (fun p : S × S ↦ p₀ p.2 * Q.transProb t.toNNReal p.2 p.1) :=
      (Equiv.prodComm S S).summable_iff.mpr hpair
    have h1 := ((summable_prod_of_nonneg
      fun p : S × S ↦ mul_nonneg (hp₀ p.2) (Q.transProb_nonneg _ p.2 p.1)).mp hpair').2
    change Summable (fun x : S ↦ ctmcStateProb Q p₀ t x)
    simp_rw [ctmcStateProb_def]
    exact h1
  refine ⟨hcol_sum, ?_⟩
  rw [hswap]
  exact hrow_sum_bd.tsum_le_tsum hrow_le hp₀_sum

private lemma summable_abs_col_of_summable {S : Type*} (Q : QMatrix S) {n : S}
    (hcol : Summable (fun w : S ↦ Q w n)) :
    Summable (fun w : S ↦ |Q w n|) := by
  classical
  have hdiff : Summable (fun w : S ↦ if w = n then |Q n n| - Q n n else 0) :=
    (hasSum_ite_eq n (|Q n n| - Q n n)).summable
  refine (hcol.add hdiff).congr fun w ↦ ?_
  by_cases hw : w = n
  · subst hw; simp
  · simp [hw, abs_of_nonneg (Q.nonneg_of_ne hw)]

/-- **Integrated master equation (Eq. (35))**:
for `0 ≤ t`, `p_n(t) - p_n(0) = ∫_0^t ∑' m, p_m(u) R_{nm} du` whenever `p₀` is nonnegative and
summable and column `n` of `Q` (`w ↦ Q w n`) is summable. -/
theorem ctmcStateProb_forward_integrated {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀)
    {n : S} (hcol : Summable (fun w : S ↦ Q w n)) {t : ℝ} (ht : 0 ≤ t) :
    ctmcStateProb Q p₀ t n - p₀ n =
      ∫ u in (0 : ℝ)..t, ∑' w : S, ctmcStateProb Q p₀ u w * Q w n := by
  classical
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hcol_abs := summable_abs_col_of_summable Q hcol
  set Ccol : ℝ := ∑' w : S, |Q w n|
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let g : S → ℝ → ℝ := fun m u ↦
    p₀ m * ∑' w : S, Q.transProb u.toNNReal m w * Q w n
  have hg_term (m : S) : ∫ u in (0 : ℝ)..t, g m u =
      p₀ m * (Q.transProb t.toNNReal m n - if m = n then 1 else 0) := by
    have hf := Q.transProb_forward_integrated t.toNNReal m n
    simp only [Real.coe_toNNReal t ht] at hf
    rw [show (fun u ↦ g m u) = fun u ↦
        p₀ m * ∑' w : S, Q.transProb u.toNNReal m w * Q w n from rfl,
      intervalIntegral.integral_const_mul, ← hf]
  have hg_meas (m : S) : AEStronglyMeasurable (g m) μ := by
    have hcont : Continuous (g m) := by
      refine continuous_const.mul (continuous_tsum
        (fun w ↦ (Q.continuous_transProb_real m w).mul continuous_const) hcol_abs fun w u ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w)
    exact hcont.aestronglyMeasurable
  have hg_bound (m : S) : ∀ᵐ u ∂μ, ‖g m u‖ ≤ p₀ m * Ccol := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (hp₀ m)]
    refine mul_le_mul_of_nonneg_left ?_ (hp₀ m)
    have hsum_abs : Summable (fun w : S ↦ ‖Q.transProb u.toNNReal m w * Q w n‖) := by
      refine hcol_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w)
    calc ‖∑' w : S, Q.transProb u.toNNReal m w * Q w n‖
        ≤ ∑' w : S, ‖Q.transProb u.toNNReal m w * Q w n‖ := norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' w : S, |Q w n| := hsum_abs.tsum_le_tsum (fun w ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
          exact mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w)) hcol_abs
  have hg_int (m : S) : Integrable (g m) μ :=
    Integrable.of_bound (hg_meas m) (p₀ m * Ccol) (hg_bound m)
  have hg_int_bound : Summable (fun m : S ↦ ∫ u, ‖g m u‖ ∂μ) := by
    refine (hp₀_sum.mul_right (Ccol * (μ Set.univ).toReal)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hle : ∫ u, ‖g m u‖ ∂μ ≤ ∫ _ : ℝ, (p₀ m * Ccol) ∂μ :=
      integral_mono_ae (hg_int m).norm (integrable_const _) (hg_bound m)
    rw [integral_const, smul_eq_mul, Measure.real] at hle
    linarith
  have htsum_int : ∫ a, ∑' m : S, g m a ∂μ = ∑' m : S, ∫ a, g m a ∂μ :=
    (integral_tsum_of_summable_integral_norm hg_int hg_int_bound).symm
  have htsum_eq : ∑' m : S, ∫ u, g m u ∂μ = ctmcStateProb Q p₀ t n - p₀ n := by
    have hrew (m : S) : ∫ u, g m u ∂μ =
        p₀ m * Q.transProb t.toNNReal m n - if m = n then p₀ n else 0 := by
      dsimp [μ]
      rw [← intervalIntegral.integral_of_le ht, hg_term m, mul_sub]
      by_cases hm : m = n <;> simp [hm]
    simp_rw [hrew]
    have hsub : ∑' m : S, (p₀ m * Q.transProb t.toNNReal m n - if m = n then p₀ n else 0) =
        (∑' m : S, p₀ m * Q.transProb t.toNNReal m n) - ∑' m : S, if m = n then p₀ n else 0 :=
      (summable_ctmcStateProb_terms Q hp₀ hp₀_sum t n).tsum_sub
        (hasSum_ite_eq n (p₀ n)).summable
    rw [hsub, tsum_ite_eq, ← ctmcStateProb_def]
  rw [← htsum_eq, ← htsum_int, intervalIntegral.integral_of_le ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpair : Summable (fun p : S × S ↦ p₀ p.1 * (Q.transProb u.toNNReal p.1 p.2 * Q p.2 n)) := by
    refine Summable.of_norm ?_
    have hnorm_row (m : S) : Summable (fun w : S ↦
        ‖p₀ m * (Q.transProb u.toNNReal m w * Q w n)‖) := by
      refine (hcol_abs.mul_left (p₀ m)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hp₀ m),
        Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w)) (hp₀ m)
    have hnorm_sum : Summable (fun m : S ↦
        ∑' w : S, ‖p₀ m * (Q.transProb u.toNNReal m w * Q w n)‖) := by
      refine (hp₀_sum.mul_right Ccol).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      calc ∑' w : S, ‖p₀ m * (Q.transProb u.toNNReal m w * Q w n)‖
          ≤ ∑' w : S, p₀ m * |Q w n| := (hnorm_row m).tsum_le_tsum (fun w ↦ by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (hp₀ m),
              Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w)) (hp₀ m))
            (hcol_abs.mul_left (p₀ m))
        _ = p₀ m * Ccol := tsum_mul_left
    exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hnorm_row, hnorm_sum⟩
  have hsum_m' (m : S) : Summable (fun w : S ↦ Q.transProb u.toNNReal m w * Q w n) :=
    hcol_abs.of_norm_bounded_eventually (f := fun w ↦ Q.transProb u.toNNReal m w * Q w n)
      (g := fun w ↦ |Q w n|) (Filter.Eventually.of_forall fun w ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Q.transProb_nonneg _ m w)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Q.transProb_le_one _ m w))
  have hsum_w (w : S) : Summable (fun m : S ↦ p₀ m * (Q.transProb u.toNNReal m w * Q w n)) := by
    simp_rw [← mul_assoc]
    exact (summable_ctmcStateProb_terms Q hp₀ hp₀_sum u w).mul_right (Q w n)
  calc ∑' m : S, g m u
      = ∑' m : S, ∑' w : S, p₀ m * (Q.transProb u.toNNReal m w * Q w n) := by
        refine tsum_congr fun m ↦ ?_; dsimp [g]; rw [tsum_mul_left]
    _ = ∑' w : S, ∑' m : S, p₀ m * (Q.transProb u.toNNReal m w * Q w n) :=
        (hpair.tsum_comm' (fun m ↦ (hsum_m' m).mul_left (p₀ m)) hsum_w).symm
    _ = ∑' w : S, ctmcStateProb Q p₀ u w * Q w n := by
        refine tsum_congr fun w ↦ ?_
        simp_rw [← mul_assoc]
        rw [tsum_mul_right, ctmcStateProb_def]

/-- **Master equation (Eq. (35))** on `[0, ∞)`:
`d/dt p_n(t) = ∑' m, p_m(t) R_{nm}` where `Q m n = R_{nm}`, for any countable-state `QMatrix S`,
nonnegative summable `p₀`, and summable column `w ↦ Q w n`. -/
theorem hasDerivWithinAt_ctmcStateProb {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀)
    {n : S} (hcol : Summable (fun w : S ↦ Q w n)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ctmcStateProb Q p₀ s n)
      (∑' m : S, ctmcStateProb Q p₀ t m * Q m n) (Set.Ici 0) t := by
  have hcol_abs := summable_abs_col_of_summable Q hcol
  set M₀ : ℝ := ∑' m : S, p₀ m
  have hcont_rhs : Continuous (fun u : ℝ ↦ ∑' m : S, ctmcStateProb Q p₀ u m * Q m n) := by
    refine continuous_tsum
      (fun m ↦ (continuous_ctmcStateProb Q hp₀ hp₀_sum m).mul continuous_const)
      (hcol_abs.mul_left M₀) fun m u ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (ctmcStateProb_nonneg Q hp₀ u m)]
    have hpm_le : ctmcStateProb Q p₀ u m ≤ M₀ := by
      let _ : MeasurableSpace S := ⊤
      have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
      exact (summable_ctmcStateProb_terms Q hp₀ hp₀_sum u m).tsum_le_tsum
        (fun i ↦ mul_le_of_le_one_right (hp₀ i) (Q.transProb_le_one _ i m)) hp₀_sum
    exact mul_le_mul_of_nonneg_right hpm_le (abs_nonneg _)
  have hint_deriv : HasDerivAt
      (fun s ↦ p₀ n + ∫ u in (0 : ℝ)..s, ∑' m : S, ctmcStateProb Q p₀ u m * Q m n)
      (∑' m : S, ctmcStateProb Q p₀ t m * Q m n) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hcont_rhs.intervalIntegrable 0 t)
      hcont_rhs.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont_rhs.continuousAt).const_add (p₀ n)
  refine (hint_deriv.hasDerivWithinAt).congr (fun s hs ↦ ?_) ?_
  · rw [← ctmcStateProb_forward_integrated Q hp₀ hp₀_sum hcol hs]; ring
  · rw [← ctmcStateProb_forward_integrated Q hp₀ hp₀_sum hcol ht]; ring

/-- Two-sided **Master equation (Eq. (35))** at `t > 0`. -/
theorem hasDerivAt_ctmcStateProb {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ m, 0 ≤ p₀ m) (hp₀_sum : Summable p₀)
    {n : S} (hcol : Summable (fun w : S ↦ Q w n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ctmcStateProb Q p₀ s n)
      (∑' m : S, ctmcStateProb Q p₀ t m * Q m n) t :=
  (hasDerivWithinAt_ctmcStateProb Q hp₀ hp₀_sum hcol ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Finite-state matrix exponential bridge**: for any finite-state `Matrix.IsMarkovGenerator`,
`ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n` equals `(p₀ ᵥ* exp (t • Q)) n`
for all `t ≥ 0`. -/
theorem ctmcStateProb_ofMarkovGenerator_eq_vecMul_exp {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (p₀ : S → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : S) :
    ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n =
      (p₀ ᵥ* NormedSpace.exp (t • Q)) n := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  set QM := QMatrix.ofMarkovGenerator Q hQ
  have htrans : ∀ m n : S, QM.transProb t.toNNReal m n = NormedSpace.exp (t • Q) m n := by
    intro m n
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [QM.transProb_zero, NormedSpace.exp_zero, Matrix.one_apply]
    · let g : ℝ → ℝ := fun u ↦
        ∑ k : S, QM.transProb u.toNNReal m k * NormedSpace.exp ((t - u) • Q) k n
      have hderiv_exp (k : S) (u : ℝ) :
          HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • Q) k n)
            (-(Q * NormedSpace.exp ((t - u) • Q)) k n) u := by
        open scoped Matrix.Norms.Operator in
        let entry : Matrix S S ℝ →L[ℝ] ℝ :=
          { toFun := fun M ↦ M k n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            cont := continuous_apply_apply k n }
        open scoped Matrix.Norms.Operator in
        have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • Q))
            ((-1 : ℝ) • (Q * NormedSpace.exp ((t - u) • Q))) u := by
          have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1 : ℝ) u :=
            ((hasDerivAt_const u t).sub (hasDerivAt_id u)).congr_deriv (by ring)
          exact (Matrix.hasDerivAt_exp_smul_left Q (t - u)).scomp u hsub
        open scoped Matrix.Norms.Operator in
        have h2 := entry.hasFDerivAt.comp_hasDerivAt u h1
        exact h2.congr_deriv (by
          change ((-1 : ℝ) • (Q * NormedSpace.exp ((t - u) • Q))) k n = _
          simp)
      have hderiv_g : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) t) u := by
        intro u hu
        have hterm (k : S) : HasDerivWithinAt
            (fun s ↦ QM.transProb s.toNNReal m k * NormedSpace.exp ((t - s) • Q) k n)
            ((∑ w : S, QM.transProb u.toNNReal m w * Q w k) * NormedSpace.exp ((t - u) • Q) k n +
              QM.transProb u.toNNReal m k * (-(Q * NormedSpace.exp ((t - u) • Q)) k n))
            (Set.Icc (0 : ℝ) t) u := by
          have hp : HasDerivWithinAt (fun s ↦ QM.transProb s.toNNReal m k)
              (∑' w : S, QM.transProb u.toNNReal m w * QM w k) (Set.Icc (0 : ℝ) t) u :=
            (QM.hasDerivWithinAt_transProb_forward_of_finite_support
              (Set.toFinite {w | QM.rate w k ≠ 0}) hu.1).mono Set.Icc_subset_Ici_self
          have hp' : HasDerivWithinAt (fun s ↦ QM.transProb s.toNNReal m k)
              (∑ w : S, QM.transProb u.toNNReal m w * Q w k) (Set.Icc (0 : ℝ) t) u := by
            simpa [tsum_fintype, QM] using hp
          exact hp'.mul (hderiv_exp k u).hasDerivWithinAt
        have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset S)) fun k _ ↦ hterm k
        have hzero : (∑ k : S,
            ((∑ w : S, QM.transProb u.toNNReal m w * Q w k) *
                NormedSpace.exp ((t - u) • Q) k n +
              QM.transProb u.toNNReal m k *
                (-(Q * NormedSpace.exp ((t - u) • Q)) k n))) = 0 := by
          rw [Finset.sum_add_distrib]
          have hcancel : ∑ k : S,
              QM.transProb u.toNNReal m k * (-(Q * NormedSpace.exp ((t - u) • Q)) k n) =
              -(∑ k : S, (∑ w : S, QM.transProb u.toNNReal m w * Q w k) *
                NormedSpace.exp ((t - u) • Q) k n) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hcancel, add_neg_cancel]
        exact (hsum.congr_deriv hzero).congr (fun s _ ↦ by simp [g]) (by simp [g])
      have hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) t) := fun u hu ↦
        (hderiv_g u hu).differentiableWithinAt
      have hfderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, fderivWithin ℝ g (Set.Icc (0 : ℝ) t) u = 0 :=
        fun u hu ↦ by
          rw [(hderiv_g u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht_pos u hu)]
          simp
      have heq := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero hdiff hfderiv
        ⟨ht_pos.le, le_rfl⟩ ⟨le_rfl, ht_pos.le⟩
      dsimp [g] at heq
      simpa [QM.transProb_zero, NormedSpace.exp_zero, Matrix.one_apply] using heq
  rw [ctmcStateProb_def, tsum_fintype, Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [htrans m n]

/-- Probability conservation for finite-state `QMatrix.ofMarkovGenerator`:
`∑ n, ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n = 1` when `∑ m, p₀ m = 1` and
`0 ≤ t`. -/
theorem sum_ctmcStateProb_ofMarkovGenerator_eq_one {S : Type*} [Fintype S] (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) {p₀ : S → ℝ} (hsum : ∑ m, p₀ m = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n : S, ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n = 1 := by
  classical
  simp_rw [ctmcStateProb_ofMarkovGenerator_eq_vecMul_exp Q hQ p₀ ht]
  have hst := Matrix.isStochasticMatrix_exp_smul hQ ht
  simp_rw [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hst.row_sum, mul_one, hsum]

/-- Coordinate expansion `ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n =
∑ m, p₀ m * exp(t • Q) m n` for finite-state Markov generators and `0 ≤ t`. -/
theorem ctmcStateProb_apply {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (p₀ : S → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : S) :
    ctmcStateProb (QMatrix.ofMarkovGenerator Q hQ) p₀ t n =
      ∑ m, p₀ m * NormedSpace.exp (t • Q) m n := by
  rw [ctmcStateProb_ofMarkovGenerator_eq_vecMul_exp Q hQ p₀ ht n, Matrix.vecMul, dotProduct]

/-- Probability conservation `∑ n, ctmcStateProb Q p₀ t n = 1` for any conservative finite-state
`QMatrix S` (`∀ i, ∑ j, Q i j = 0`) whenever `∑ m, p₀ m = 1` and `0 ≤ t` (eq. 355). -/
theorem sum_ctmcStateProb_eq_one {S : Type*} [Fintype S] (Q : QMatrix S)
    (hrow : ∀ i, ∑ j, Q i j = 0) {p₀ : S → ℝ} (hsum : ∑ m, p₀ m = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n, ctmcStateProb Q p₀ t n = 1 := by
  have hQ : (Matrix.of Q.rate).IsMarkovGenerator :=
    ⟨fun i j hij ↦ Q.nonneg_offDiag i j hij, hrow⟩
  have hQeq : QMatrix.ofMarkovGenerator (Matrix.of Q.rate) hQ = Q := by
    ext x y; rfl
  simpa [hQeq] using sum_ctmcStateProb_ofMarkovGenerator_eq_one (Matrix.of Q.rate) hQ hsum ht

/-- Strict positivity of diagonal transition probabilities `exp(t • Q) m m > 0` for `0 ≤ t`
when `Q` is a Markov generator (proved from the `n = 0` term of Poisson uniformization). -/
theorem exp_smul_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (m : S) :
    0 < NormedSpace.exp (t • Q) m m := by
  have : Nonempty S := ⟨m⟩
  set Λ : ℝ := Matrix.maxDepartureRate Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hbound : ∀ i, Matrix.departureRate Q i ≤ Λ := fun i ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q i]
  set f : ℕ → ℝ := fun k ↦
    Real.exp (-(Λ * t)) * ((Λ * t) ^ k / (k.factorial : ℝ)) *
      (Matrix.uniformizedChain Q Λ ^ k) m m
  have hf_sum : HasSum f (NormedSpace.exp (t • Q) m m) :=
    Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' t m m
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by
    have hstoch_k := (ProbabilityTheory.isStochasticMatrix_iff _).mp
      (Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound k)
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (by positivity) _)
      (Nat.cast_nonneg _))) (hstoch_k.1 m m)
  have hf0 : 0 < f 0 := by simp [f, Real.exp_pos]
  exact lt_of_lt_of_le hf0 (le_hasSum hf_sum 0 fun k _ ↦ hf_nonneg k)

end MasterEquation

/-! ### 2. Fluxes, entropy production, pseudo-entropy production, and dynamical activity -/

section FluxesAndEntropy

variable {S : Type*}

/-- One-way probability flux `K_{nm}(t) := p_m(t) R_{nm}` from `m` to `n` at time `t`
(eq. 362), where `Q m n = R_{nm}`. -/
noncomputable def probFlux [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (t : ℝ) (n m : S) : ℝ :=
  ctmcStateProb Q p₀ t m * Q m n

/-- Definitional unfolding of `probFlux`. -/
theorem probFlux_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    probFlux Q p₀ t n m = ctmcStateProb Q p₀ t m * Q m n := by rfl

/-- Jump frequency `a_{nm}(t) := K_{nm}(t) + K_{mn}(t)` associated with transitions between `m`
and `n` at time `t` (eq. 362). -/
noncomputable def jumpFreq [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (t : ℝ) (n m : S) : ℝ :=
  probFlux Q p₀ t n m + probFlux Q p₀ t m n

/-- Definitional unfolding of `jumpFreq`. -/
theorem jumpFreq_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    jumpFreq Q p₀ t n m = probFlux Q p₀ t n m + probFlux Q p₀ t m n := by rfl

/-- Symmetry `a_{nm}(t) = a_{mn}(t)` of the jump frequency. -/
theorem jumpFreq_comm [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (t : ℝ) (n m : S) :
    jumpFreq Q p₀ t n m = jumpFreq Q p₀ t m n := by
  rw [jumpFreq_def, jumpFreq_def, add_comm]

/-- Nonnegativity `0 ≤ probFlux Q p₀ t n m` for `n ≠ m` when `0 ≤ p₀`. -/
theorem probFlux_nonneg [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (t : ℝ)
    {n m : S} (hnm : n ≠ m) :
    0 ≤ probFlux Q p₀ t n m :=
  mul_nonneg (ctmcStateProb_nonneg Q hp₀ t m) (Q.nonneg_of_ne hnm.symm)

/-- Nonnegativity `0 ≤ jumpFreq Q p₀ t n m` for `n ≠ m` when `0 ≤ p₀`. -/
theorem jumpFreq_nonneg [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (t : ℝ)
    {n m : S} (hnm : n ≠ m) :
    0 ≤ jumpFreq Q p₀ t n m :=
  add_nonneg (probFlux_nonneg Q hp₀ t hnm) (probFlux_nonneg Q hp₀ t hnm.symm)

/-- Continuity of `t ↦ probFlux Q p₀ t n m` when `0 ≤ p₀` and `Summable p₀`. -/
theorem continuous_probFlux [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i)
    (hp₀_sum : Summable p₀) (n m : S) :
    Continuous (fun t ↦ probFlux Q p₀ t n m) :=
  (continuous_ctmcStateProb Q hp₀ hp₀_sum m).mul continuous_const

/-- Continuity of `t ↦ jumpFreq Q p₀ t n m` when `0 ≤ p₀` and `Summable p₀`. -/
theorem continuous_jumpFreq [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i)
    (hp₀_sum : Summable p₀) (n m : S) :
    Continuous (fun t ↦ jumpFreq Q p₀ t n m) :=
  (continuous_probFlux Q hp₀ hp₀_sum n m).add (continuous_probFlux Q hp₀ hp₀_sum m n)

/-- Extended-nonnegative symmetric entropy-production integrand `(a - b) ln (a / b)` on `[0, ∞)²`:
`0` if `a = 0 ∧ b = 0`, `ENNReal.ofReal ((a - b) * Real.log (a / b))` if `0 < a ∧ 0 < b`, and
`⊤` otherwise. -/
noncomputable def entropyProdIntegrand (a b : ℝ) : ℝ≥0∞ :=
  if a = 0 ∧ b = 0 then 0
  else if 0 < a ∧ 0 < b then ENNReal.ofReal ((a - b) * Real.log (a / b))
  else ⊤

/-- Definitional unfolding of `entropyProdIntegrand`. -/
theorem entropyProdIntegrand_def (a b : ℝ) :
    entropyProdIntegrand a b =
      if a = 0 ∧ b = 0 then 0
      else if 0 < a ∧ 0 < b then ENNReal.ofReal ((a - b) * Real.log (a / b))
      else ⊤ := by rfl

/-- Symmetry `entropyProdIntegrand a b = entropyProdIntegrand b a`. -/
theorem entropyProdIntegrand_comm (a b : ℝ) :
    entropyProdIntegrand a b = entropyProdIntegrand b a := by
  unfold entropyProdIntegrand
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · simp [ha0, hb0]
  · simp [ha0, hb0]
  · simp [ha0, hb0]
  · by_cases ha_pos : 0 < a <;> by_cases hb_pos : 0 < b
    · simp only [ha0, hb0, and_self, ↓reduceIte, ha_pos, hb_pos]
      congr 1
      rw [show b / a = (a / b)⁻¹ from (inv_div a b).symm, Real.log_inv]
      ring
    · simp [ha0, hb0, ha_pos, hb_pos]
    · simp [ha0, hb0, ha_pos, hb_pos]
    · simp [ha0, hb0, ha_pos, hb_pos]

/-- Positive homogeneity of `entropyProdIntegrand`: for `0 < c`,
`entropyProdIntegrand (a / c) (b / c) = (ENNReal.ofReal c)⁻¹ * entropyProdIntegrand a b`. -/
theorem entropyProdIntegrand_div {a b c : ℝ} (hc : 0 < c) :
    entropyProdIntegrand (a / c) (b / c) = (ENNReal.ofReal c)⁻¹ * entropyProdIntegrand a b := by
  unfold entropyProdIntegrand
  have h1 : (a / c = 0 ∧ b / c = 0) ↔ (a = 0 ∧ b = 0) := by simp [div_eq_zero_iff, hc.ne']
  have h2 : (0 < a / c ∧ 0 < b / c) ↔ (0 < a ∧ 0 < b) := by
    simp [div_pos_iff_of_pos_right hc]
  by_cases h0 : a = 0 ∧ b = 0
  · simp only [eq_true h0, eq_true (h1.mpr h0), ↓reduceIte, mul_zero]
  · have h0' : ¬ (a / c = 0 ∧ b / c = 0) := mt h1.mp h0
    by_cases hp : 0 < a ∧ 0 < b
    · have hp' : 0 < a / c ∧ 0 < b / c := h2.mpr hp
      simp only [eq_false h0, eq_false h0', eq_true hp, eq_true hp', ↓reduceIte]
      rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 1
      rw [div_div_div_cancel_right₀ hc.ne']
      ring
    · have hp' : ¬ (0 < a / c ∧ 0 < b / c) := mt h2.mp hp
      simp only [eq_false h0, eq_false h0', eq_false hp, eq_false hp', ↓reduceIte,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]

/-- Borel measurability of `entropyProdIntegrand`. -/
theorem measurable_entropyProdIntegrand {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ entropyProdIntegrand (f x) (g x)) := by
  unfold entropyProdIntegrand
  refine Measurable.ite
    ((measurableSet_eq_fun hf measurable_const).inter (measurableSet_eq_fun hg measurable_const))
    measurable_const ?_
  refine Measurable.ite
    ((measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const hg))
    (((hf.sub hg).mul (Real.measurable_log.comp (hf.div hg))).ennreal_ofReal)
    measurable_const

/-- Extended-nonnegative **total entropy production** `Σ_τ` over `[0, τ]` (eq. 359):
`(1 / 2) ∫_0^τ dt ∑'_{n ≠ m} entropyProdIntegrand K_{nm}(t) K_{mn}(t)`. -/
noncomputable def totalEntropyProdENN [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    ℝ≥0∞ := by
  classical
  exact (1 / 2 : ℝ≥0∞) * ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
    if p.1 ≠ p.2 then entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1)
    else 0

/-- Definitional unfolding of `totalEntropyProdENN`. -/
theorem totalEntropyProdENN_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    totalEntropyProdENN Q p₀ τ = by
      classical
      exact (1 / 2 : ℝ≥0∞) * ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
        if p.1 ≠ p.2 then entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1)
        else 0 := by rfl

/-- Real-valued **total entropy production** `Σ_τ := (totalEntropyProdENN Q p₀ τ).toReal`
(eq. 359). -/
noncomputable def totalEntropyProd [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  (totalEntropyProdENN Q p₀ τ).toReal

/-- Definitional unfolding of `totalEntropyProd`. -/
theorem totalEntropyProd_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    totalEntropyProd Q p₀ τ = (totalEntropyProdENN Q p₀ τ).toReal := by rfl

/-- Nonnegativity `0 ≤ totalEntropyProd Q p₀ τ`. -/
theorem totalEntropyProd_nonneg [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    0 ≤ totalEntropyProd Q p₀ τ := ENNReal.toReal_nonneg

/-- Extended-nonnegative **pseudo-entropy production** `Σ_τ^{ps}` over `[0, τ]` (eq. 360):
`∫_0^τ dt ∑'_{n ≠ m} (K_{nm}(t) - K_{mn}(t))^2 / a_{nm}(t)`. -/
noncomputable def pseudoEntropyProdENN [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    ℝ≥0∞ := by
  classical
  exact ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
    if p.1 ≠ p.2 then
      ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
        jumpFreq Q p₀ t p.1 p.2)
    else 0

/-- Definitional unfolding of `pseudoEntropyProdENN`. -/
theorem pseudoEntropyProdENN_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    pseudoEntropyProdENN Q p₀ τ = by
      classical
      exact ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
        if p.1 ≠ p.2 then
          ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
            jumpFreq Q p₀ t p.1 p.2)
        else 0 := by rfl

/-- Real-valued **pseudo-entropy production** `Σ_τ^{ps} := (pseudoEntropyProdENN Q p₀ τ).toReal`
(eq. 360). -/
noncomputable def pseudoEntropyProd [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  (pseudoEntropyProdENN Q p₀ τ).toReal

/-- Definitional unfolding of `pseudoEntropyProd`. -/
theorem pseudoEntropyProd_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    pseudoEntropyProd Q p₀ τ = (pseudoEntropyProdENN Q p₀ τ).toReal := by rfl

/-- Nonnegativity `0 ≤ pseudoEntropyProd Q p₀ τ`. -/
theorem pseudoEntropyProd_nonneg [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    0 ≤ pseudoEntropyProd Q p₀ τ := ENNReal.toReal_nonneg

/-- Extended-nonnegative **dynamical activity** `𝒜_τ` over `[0, τ]` (eq. 374):
`∫_0^τ dt ∑'_{n ≠ m} K_{nm}(t) = (1 / 2) ∫_0^τ dt ∑'_{n ≠ m} a_{nm}(t)`. -/
noncomputable def dynamicalActivityENN [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    ℝ≥0∞ := by
  classical
  exact ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
    if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0

/-- Definitional unfolding of `dynamicalActivityENN`. -/
theorem dynamicalActivityENN_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    dynamicalActivityENN Q p₀ τ = by
      classical
      exact ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
        if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 := by rfl

/-- Real-valued **dynamical activity** `𝒜_τ := (dynamicalActivityENN Q p₀ τ).toReal`
(eq. 374). -/
noncomputable def dynamicalActivity [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) : ℝ :=
  (dynamicalActivityENN Q p₀ τ).toReal

/-- Definitional unfolding of `dynamicalActivity`. -/
theorem dynamicalActivity_def [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    dynamicalActivity Q p₀ τ = (dynamicalActivityENN Q p₀ τ).toReal := by rfl

/-- Nonnegativity `0 ≤ dynamicalActivity Q p₀ τ`. -/
theorem dynamicalActivity_nonneg [Countable S] (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    0 ≤ dynamicalActivity Q p₀ τ := ENNReal.toReal_nonneg

/-- Upper bound `pseudoEntropyProdENN Q p₀ τ ≤ 2 * dynamicalActivityENN Q p₀ τ`. -/
theorem pseudoEntropyProdENN_le_two_mul_dynamicalActivityENN [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (τ : ℝ) :
    pseudoEntropyProdENN Q p₀ τ ≤ 2 * dynamicalActivityENN Q p₀ τ := by
  classical
  rw [pseudoEntropyProdENN_def, dynamicalActivityENN_def]
  have hsymm (t : ℝ) :
      (∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.2 p.1) else 0) =
        ∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 := by
    refine (tsum_congr fun p ↦ ?_).trans (Equiv.tsum_eq (Equiv.prodComm S S)
      (fun p : S × S ↦ if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0))
    by_cases hp : p.1 = p.2 <;> simp [hp, eq_comm]
  have hle_sum (t : ℝ) :
      (∑' p : S × S, if p.1 ≠ p.2 then
        ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
          jumpFreq Q p₀ t p.1 p.2) else 0) ≤
        2 * ∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 := by
    rw [two_mul]
    conv_rhs => rhs; rw [← hsymm t]
    rw [← tsum_add]
    refine tsum_le_tsum fun p ↦ ?_
    by_cases hp : p.1 ≠ p.2
    · simp only [eq_true hp, ↓reduceIte]
      have ha := probFlux_nonneg Q hp₀ t hp
      have hb := probFlux_nonneg Q hp₀ t hp.symm
      rw [← ENNReal.ofReal_add ha hb]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [jumpFreq_def]
      rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
      · have ha0 : probFlux Q p₀ t p.1 p.2 = 0 := by linarith
        have hb0 : probFlux Q p₀ t p.2 p.1 = 0 := by linarith
        simp [ha0, hb0]
      · exact (div_le_iff₀ hpos).mpr (by nlinarith [ha, hb])
    · simp [hp]
  calc ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
        (if p.1 ≠ p.2 then ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 -
          probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2) else 0)
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) τ,
          2 * ∑' p : S × S,
            (if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) :=
        lintegral_mono hle_sum
    _ = 2 * ∫⁻ t in Set.Icc (0 : ℝ) τ,
          ∑' p : S × S,
            (if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) :=
        lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top

/-- Finiteness of `dynamicalActivityENN` whenever `p₀` is nonnegative summable and the exit
rates `Q.totalRate` are uniformly bounded. -/
theorem dynamicalActivityENN_ne_top_of_bounded [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀) {M : ℝ} (hM : ∀ m, Q.totalRate m ≤ M)
    (τ : ℝ) :
    dynamicalActivityENN Q p₀ τ ≠ ⊤ := by
  classical
  by_cases hne : Nonempty S
  · obtain ⟨m₀⟩ := hne
    have hM_nn : 0 ≤ M := (Q.totalRate_nonneg m₀).trans (hM m₀)
    have hsum_bd (t : ℝ) :
        (∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) ≤
          ENNReal.ofReal (M * ∑' i : S, p₀ i) := by
      have hswap :
          (∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) =
            ∑' p : S × S, if p.2 ≠ p.1 then ENNReal.ofReal (probFlux Q p₀ t p.2 p.1) else 0 :=
        (Equiv.tsum_eq (Equiv.prodComm S S) _).symm
      rw [hswap, tsum_prod']
      have hterm (m : S) :
          (∑' n : S, if n ≠ m then ENNReal.ofReal (probFlux Q p₀ t n m) else 0) ≤
            ENNReal.ofReal (ctmcStateProb Q p₀ t m) * ENNReal.ofReal M := by
        have hp_nn : 0 ≤ ctmcStateProb Q p₀ t m := ctmcStateProb_nonneg Q hp₀ t m
        have hrew (n : S) :
            (if n ≠ m then ENNReal.ofReal (probFlux Q p₀ t n m) else 0) =
              ENNReal.ofReal (ctmcStateProb Q p₀ t m) *
                ENNReal.ofReal (Set.indicator {m}ᶜ (Q m) n) := by
          by_cases hnm : n = m
          · subst hnm; simp
          · simp only [hnm, ne_eq, not_false_eq_true, ↓reduceIte, probFlux_def,
              Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hnm), ENNReal.ofReal_mul hp_nn]
        simp_rw [hrew, ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        have htsum_off :
            (∑' n : S, ENNReal.ofReal (Set.indicator {m}ᶜ (Q m) n)) =
              ENNReal.ofReal (∑' n : S, Set.indicator {m}ᶜ (Q m) n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Q.indicator_nonneg m n)
            (Q.summable_offDiag m)).symm
        rw [htsum_off]
        exact ENNReal.ofReal_le_ofReal ((Q.tsum_offDiag_le_totalRate m).trans (hM m))
      have hsum_m : (∑' m : S, ENNReal.ofReal (ctmcStateProb Q p₀ t m) * ENNReal.ofReal M) ≤
          ENNReal.ofReal (M * ∑' i : S, p₀ i) := by
        have hprob := summable_and_tsum_ctmcStateProb_le Q hp₀ hp₀_sum t
        rw [ENNReal.tsum_mul_right,
          ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ ctmcStateProb_nonneg Q hp₀ t m) hprob.1,
          mul_comm, ← ENNReal.ofReal_mul hM_nn]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hprob.2 hM_nn)
      exact (tsum_le_tsum hterm).trans hsum_m
    have hlt : dynamicalActivityENN Q p₀ τ < ⊤ := by
      rw [dynamicalActivityENN_def]
      calc ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
            (if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0)
          ≤ ∫⁻ _ in Set.Icc (0 : ℝ) τ, ENNReal.ofReal (M * ∑' i : S, p₀ i) :=
            setLIntegral_mono' measurableSet_Icc fun t _ ↦ hsum_bd t
        _ = ENNReal.ofReal (M * ∑' i : S, p₀ i) * volume (Set.Icc (0 : ℝ) τ) := by
            simp [mul_comm]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
    exact hlt.ne
  · rw [not_nonempty_iff] at hne
    have hzero : dynamicalActivityENN Q p₀ τ = 0 := by
      rw [dynamicalActivityENN_def]
      simp [tsum_empty]
    simp [hzero]

/-- Finiteness of `dynamicalActivityENN` on any finite state space. -/
theorem dynamicalActivityENN_ne_top_of_finite [Countable S] [Finite S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (τ : ℝ) :
    dynamicalActivityENN Q p₀ τ ≠ ⊤ := by
  have : Fintype S := Fintype.ofFinite S
  exact dynamicalActivityENN_ne_top_of_bounded Q hp₀ Summable.of_finite
    (M := ∑ m : S, Q.totalRate m)
    (fun m ↦ Finset.single_le_sum (fun k _ ↦ Q.totalRate_nonneg k) (Finset.mem_univ m)) τ

/-- Strict positivity `0 < dynamicalActivity Q p₀ τ` when `0 < τ`, `0 ≤ p₀`, `Summable p₀`,
`dynamicalActivityENN Q p₀ τ ≠ ⊤`, and at least one initial-weighted transition rate is positive. -/
theorem dynamicalActivity_pos_of_pos_flux [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀) {τ : ℝ}
    (hfin : dynamicalActivityENN Q p₀ τ ≠ ⊤) (hτ : 0 < τ)
    (hact : ∃ m n, m ≠ n ∧ 0 < p₀ m ∧ 0 < Q m n) :
    0 < dynamicalActivity Q p₀ τ := by
  classical
  rw [dynamicalActivity_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, hfin.lt_top⟩
  obtain ⟨m₀, n₀, hne, hp0_pos, hQ_pos⟩ := hact
  have hcont := continuous_probFlux Q hp₀ hp₀_sum n₀ m₀
  have hf0 : 0 < probFlux Q p₀ 0 n₀ m₀ := by
    rw [probFlux_def, ctmcStateProb_zero]; exact mul_pos hp0_pos hQ_pos
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), probFlux Q p₀ 0 n₀ m₀ / 2 < probFlux Q p₀ t n₀ m₀ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  set η : ℝ := min (δ / 2) τ
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) hτ
  have hsub : Set.Icc (0 : ℝ) η ⊆ Set.Icc (0 : ℝ) τ :=
    Set.Icc_subset_Icc_right (min_le_right _ _)
  have hpos_enn : 0 < ∫⁻ _ in Set.Icc (0 : ℝ) η, ENNReal.ofReal (probFlux Q p₀ 0 n₀ m₀ / 2) := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  refine hpos_enn.trans_le ?_
  rw [dynamicalActivityENN_def]
  calc ∫⁻ _ in Set.Icc (0 : ℝ) η, ENNReal.ofReal (probFlux Q p₀ 0 n₀ m₀ / 2)
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) η, ∑' p : S × S,
          if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact ht.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
        have hle := (hδ hdist).le
        calc ENNReal.ofReal (probFlux Q p₀ 0 n₀ m₀ / 2)
            ≤ ENNReal.ofReal (probFlux Q p₀ t n₀ m₀) := ENNReal.ofReal_le_ofReal hle
          _ = (if (n₀, m₀).1 ≠ (n₀, m₀).2 then ENNReal.ofReal (probFlux Q p₀ t n₀ m₀) else 0) :=
              by simp [hne.symm]
          _ ≤ ∑' p : S × S,
                if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 :=
              le_tsum (fun p : S × S ↦ if p.1 ≠ p.2 then
                ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) (n₀, m₀)
    _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
          if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 :=
        lintegral_mono_set hsub

/-- Strict positivity `0 < dynamicalActivity Q p₀ τ` when `0 < τ`, `0 < p₀`, `Summable p₀`,
`dynamicalActivityENN Q p₀ τ ≠ ⊤`, and at least one off-diagonal jump rate is positive. -/
theorem dynamicalActivity_pos [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₀_sum : Summable p₀) {τ : ℝ}
    (hfin : dynamicalActivityENN Q p₀ τ ≠ ⊤) (hτ : 0 < τ)
    (hact : ∃ m n, m ≠ n ∧ 0 < Q m n) :
    0 < dynamicalActivity Q p₀ τ :=
  let ⟨m, n, hne, hQpos⟩ := hact
  dynamicalActivity_pos_of_pos_flux Q (fun i ↦ (hp₀ i).le) hp₀_sum hfin hτ
    ⟨m, n, hne, hp₀ m, hQpos⟩

section OrderedFiniteSumEquiv

/-- Off-diagonal finite sum folded into upper-triangular pairs `p.1 < p.2`. -/
lemma sum_offDiag_eq_sum_lt_add {α : Type*} [Fintype α] [LinearOrder α] (F : α × α → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 ≠ p.2), F p =
      ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), (F p + F p.swap) := by
  classical
  set S_ne := Finset.univ.filter (fun p : α × α ↦ p.1 ≠ p.2)
  set S_lt := Finset.univ.filter (fun p : α × α ↦ p.1 < p.2)
  set S_gt := Finset.univ.filter (fun p : α × α ↦ p.2 < p.1)
  have hunion : S_ne = S_lt ∪ S_gt := by
    ext p; simp only [S_ne, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap : ∑ p ∈ S_gt, F p = ∑ p ∈ S_lt, F p.swap := by
    refine Finset.sum_nbij Prod.swap (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · simpa [S_gt, S_lt] using hp
    · simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.swap, by simpa [S_gt] using hp, Prod.swap_swap p⟩
  rw [hunion, Finset.sum_union hdisj, hswap, ← Finset.sum_add_distrib]

/-- Alternative representation of `dynamicalActivity` as the off-diagonal sum
`∫_0^τ dt ∑_{n ≠ m} K_{nm}(t)` on any finite state space (comparing eqs. 369 and 374). -/
theorem dynamicalActivity_eq_integral_offDiag {S' : Type*} [Fintype S'] [DecidableEq S']
    (Q : QMatrix S') {p₀ : S' → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) {τ : ℝ} (hτ : 0 ≤ τ) :
    dynamicalActivity Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
        probFlux Q p₀ t p.1 p.2 := by
  classical
  have hcont : Continuous (fun t ↦
      ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2), probFlux Q p₀ t p.1 p.2) :=
    continuous_finsetSum _ fun p _ ↦ continuous_probFlux Q hp₀ Summable.of_finite p.1 p.2
  have hint : IntegrableOn (fun t ↦
      ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2), probFlux Q p₀ t p.1 p.2)
      (Set.Icc 0 τ) := hcont.continuousOn.integrableOn_Icc
  have hsum_nn (t : ℝ) : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
      probFlux Q p₀ t p.1 p.2 :=
    Finset.sum_nonneg fun p hp ↦ probFlux_nonneg Q hp₀ t (Finset.mem_filter.mp hp).2
  have htsum_eq (t : ℝ) :
      (∑' p : S' × S', if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0) =
        ENNReal.ofReal (∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
          probFlux Q p₀ t p.1 p.2) := by
    rw [tsum_fintype, ← Finset.sum_filter,
      ← ENNReal.ofReal_sum_of_nonneg fun p hp ↦ probFlux_nonneg Q hp₀ t (Finset.mem_filter.mp hp).2]
  rw [dynamicalActivity_def, dynamicalActivityENN_def]
  rw [lintegral_congr (g := fun t ↦ ENNReal.ofReal
    (∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2), probFlux Q p₀ t p.1 p.2))
    fun t ↦ by convert htsum_eq t]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hsum_nn),
    ENNReal.toReal_ofReal (integral_nonneg hsum_nn),
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hτ]

/-- Ordered-sum equivalence for `dynamicalActivity` (eq. 374): on any `[Fintype S] [LinearOrder S]`,
`dynamicalActivity Q p₀ τ = ∫_0^τ dt ∑_{n < m} a_{nm}(t)`. -/
theorem dynamicalActivity_eq_integral_sum_lt {S' : Type*} [Fintype S'] [LinearOrder S']
    (Q : QMatrix S') {p₀ : S' → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) {τ : ℝ} (hτ : 0 ≤ τ) :
    dynamicalActivity Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 < p.2),
        jumpFreq Q p₀ t p.1 p.2 := by
  rw [dynamicalActivity_eq_integral_offDiag Q hp₀ hτ]
  congr 1 with t
  rw [sum_offDiag_eq_sum_lt_add (fun p : S' × S' ↦ probFlux Q p₀ t p.1 p.2)]
  rfl

/-- Ordered-sum equivalence for `pseudoEntropyProd` (eq. 360): on any `[Fintype S] [LinearOrder S]`,
`pseudoEntropyProd Q p₀ τ = 2 * ∫_0^τ dt ∑_{n < m} (K_{nm}(t) - K_{mn}(t))^2 / a_{nm}(t)`. -/
theorem pseudoEntropyProd_eq_integral_sum_lt {S' : Type*} [Fintype S'] [LinearOrder S']
    (Q : QMatrix S') {p₀ : S' → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) {τ : ℝ} (hτ : 0 ≤ τ) :
    pseudoEntropyProd Q p₀ τ =
      2 * ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 < p.2),
        (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2 := by
  classical
  let g : ℝ → ℝ := fun t ↦ ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
    (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2
  have hg_nn (t : ℝ) : 0 ≤ g t := Finset.sum_nonneg fun p hp ↦
    div_nonneg (sq_nonneg _) (jumpFreq_nonneg Q hp₀ t (Finset.mem_filter.mp hp).2)
  have htsum_eq (t : ℝ) :
      (∑' p : S' × S', if p.1 ≠ p.2 then
        ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
          jumpFreq Q p₀ t p.1 p.2) else 0) = ENNReal.ofReal (g t) := by
    rw [tsum_fintype, ← Finset.sum_filter]
    refine (ENNReal.ofReal_sum_of_nonneg fun p hp ↦ ?_).symm
    exact div_nonneg (sq_nonneg _) (jumpFreq_nonneg Q hp₀ t (Finset.mem_filter.mp hp).2)
  have hg_bd (t : ℝ) : g t ≤ ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
      jumpFreq Q p₀ t p.1 p.2 := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hne := (Finset.mem_filter.mp hp).2
    have ha := probFlux_nonneg Q hp₀ t hne
    have hb := probFlux_nonneg Q hp₀ t hne.symm
    rw [jumpFreq_def]
    rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
    · have ha0 : probFlux Q p₀ t p.1 p.2 = 0 := by linarith
      have hb0 : probFlux Q p₀ t p.2 p.1 = 0 := by linarith
      simp [ha0, hb0]
    · exact (div_le_iff₀ hpos).mpr (by nlinarith [ha, hb])
  have hmeas_g : Measurable g := Finset.measurable_sum _ fun p _ ↦
    (((continuous_probFlux Q hp₀ Summable.of_finite p.1 p.2).sub
      (continuous_probFlux Q hp₀ Summable.of_finite p.2 p.1)).pow 2).measurable.div
      (continuous_jumpFreq Q hp₀ Summable.of_finite p.1 p.2).measurable
  have hint_g : IntegrableOn g (Set.Icc 0 τ) := by
    have hbd_int : IntegrableOn (fun t ↦ ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
        jumpFreq Q p₀ t p.1 p.2) (Set.Icc 0 τ) :=
      (continuous_finsetSum _ fun p _ ↦ continuous_jumpFreq Q hp₀ Summable.of_finite p.1 p.2)
        |>.continuousOn.integrableOn_Icc
    exact hbd_int.mono' hmeas_g.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hg_nn t)]; exact hg_bd t)
  rw [pseudoEntropyProd_def, pseudoEntropyProdENN_def]
  rw [lintegral_congr (g := fun t ↦ ENNReal.ofReal (g t)) fun t ↦ by convert htsum_eq t]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn),
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hτ]
  have heq_lt : ∀ t, g t = 2 * ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 < p.2),
      (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 / jumpFreq Q p₀ t p.1 p.2 := by
    intro t
    dsimp [g]
    rw [sum_offDiag_eq_sum_lt_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [jumpFreq_comm Q p₀ t p.2 p.1, show (probFlux Q p₀ t p.2 p.1 - probFlux Q p₀ t p.1 p.2) ^ 2 =
      (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 by ring]
    ring
  simp_rw [heq_lt, intervalIntegral.integral_const_mul]

end OrderedFiniteSumEquiv

end FluxesAndEntropy

/-! ### 3. Jump-time measures `P`, `P†` and symmetry (Eqs. (38)–(39)) -/

section JumpTimeMeasures

/-- State-transition jump-time domain `{(n, m, t) | n, m ∈ S, n ≠ m, t ∈ [0, τ]}` (line 363). -/
@[ext]
structure JumpTimeSpace (S : Type*) (τ : ℝ) : Type _ where
  /-- Underlying `(n, m, t)` triple. -/
  val : (S × S) × ℝ
  /-- Distinct states `n ≠ m` and time `t ∈ [0, τ]`. -/
  property : val.1.1 ≠ val.1.2 ∧ val.2 ∈ Set.Icc (0 : ℝ) τ

/-- Canonical measurable space structure on `JumpTimeSpace S τ` induced by the discrete measurable
space on `S × S` and the Borel measurable space on `ℝ`. -/
instance instMeasurableSpaceJumpTimeSpace (S : Type*) (τ : ℝ) :
    MeasurableSpace (JumpTimeSpace S τ) :=
  let _ : MeasurableSpace S := ⊤
  MeasurableSpace.comap JumpTimeSpace.val inferInstance

/-- Injectivity of `JumpTimeSpace.val`. -/
theorem JumpTimeSpace.val_injective {S : Type*} {τ : ℝ} :
    Function.Injective (JumpTimeSpace.val (S := S) (τ := τ)) :=
  fun _ _ h ↦ JumpTimeSpace.ext h

/-- Time-reversal swap involution `(n, m, t) ↦ (m, n, t)` on `JumpTimeSpace S τ` (Eq. (39)). -/
def jumpTimeSwap {S : Type*} {τ : ℝ} (x : JumpTimeSpace S τ) : JumpTimeSpace S τ :=
  ⟨((x.1.1.2, x.1.1.1), x.1.2), ⟨x.2.1.symm, x.2.2⟩⟩

/-- Involution property `jumpTimeSwap (jumpTimeSwap x) = x`. -/
@[simp]
theorem jumpTimeSwap_involutive {S : Type*} {τ : ℝ} (x : JumpTimeSpace S τ) :
    jumpTimeSwap (jumpTimeSwap x) = x :=
  JumpTimeSpace.ext (Prod.ext (Prod.swap_swap x.val.1) rfl)

/-- Measurability of `jumpTimeSwap`. -/
theorem measurable_jumpTimeSwap (S : Type*) (τ : ℝ) :
    Measurable (jumpTimeSwap (S := S) (τ := τ)) := by
  let _ : MeasurableSpace S := ⊤
  have hval : Measurable (JumpTimeSpace.val (S := S) (τ := τ)) := comap_measurable _
  exact measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpaceJumpTimeSpace, MeasurableSpace.comap_comp]
    exact ((((measurable_snd.comp (measurable_fst.comp hval)).prodMk
      (measurable_fst.comp (measurable_fst.comp hval))).prodMk
      (measurable_snd.comp hval))).comap_le)

/-- Base measure `∑_{n ≠ m} dt` on `JumpTimeSpace S τ` (eq. 369). -/
noncomputable def jumpTimeBaseMeasure (S : Type*) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  let _ : MeasurableSpace S := ⊤
  Measure.comap JumpTimeSpace.val ((Measure.count : Measure (S × S)).prod volume)

/-- Definitional unfolding of `jumpTimeBaseMeasure`. -/
theorem jumpTimeBaseMeasure_def (S : Type*) (τ : ℝ) :
    jumpTimeBaseMeasure S τ =
      let _ : MeasurableSpace S := ⊤
      Measure.comap JumpTimeSpace.val ((Measure.count : Measure (S × S)).prod volume) := by rfl

/-- Forward jump-time measure `P(n, m, t) := K_{nm}(t) / 𝒜_τ` (eq. 366). -/
noncomputable def forwardJumpMeasure {S : Type*} [Countable S]
    (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  (jumpTimeBaseMeasure S τ).withDensity fun x ↦
    ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ)

/-- Definitional unfolding of `forwardJumpMeasure`. -/
theorem forwardJumpMeasure_def {S : Type*} [Countable S]
    (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    forwardJumpMeasure Q p₀ τ =
      (jumpTimeBaseMeasure S τ).withDensity fun x ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ) := by rfl

/-- Time-reversed jump-time measure `P†(n, m, t) := P(m, n, t) = K_{mn}(t) / 𝒜_τ` (eq. 368). -/
noncomputable def reverseJumpMeasure {S : Type*} [Countable S]
    (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) : Measure (JumpTimeSpace S τ) :=
  (jumpTimeBaseMeasure S τ).withDensity fun x ↦
    ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)

/-- Definitional unfolding of `reverseJumpMeasure`. -/
theorem reverseJumpMeasure_def {S : Type*} [Countable S]
    (Q : QMatrix S) (p₀ : S → ℝ) (τ : ℝ) :
    reverseJumpMeasure Q p₀ τ =
      (jumpTimeBaseMeasure S τ).withDensity fun x ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ) := by rfl

/-- Measurability of a coordinatewise time-continuous function on `(S × S) × ℝ`. -/
lemma measurable_prod_of_continuous {S : Type*} [Countable S]
    (f : S → S → ℝ → ℝ) (hf : ∀ n m, Continuous (fun t ↦ f n m t)) :
    let _ : MeasurableSpace S := ⊤
    Measurable (fun y : (S × S) × ℝ ↦ f y.1.1 y.1.2 y.2) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  rw [measurable_iff_comap_le]
  rintro _ ⟨s, hs, rfl⟩
  have hpre : (fun y : (S × S) × ℝ ↦ f y.1.1 y.1.2 y.2) ⁻¹' s =
      ⋃ p : S × S, ({p} ×ˢ ((fun t ↦ f p.1 p.2 t) ⁻¹' s)) := by ext ⟨p, t⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun p ↦
    (MeasurableSet.singleton p).prod ((hf p.1 p.2).measurable hs)

/-- Measurability of a coordinatewise time-continuous function on `JumpTimeSpace S τ`. -/
lemma measurable_jumpTimeCoord {S : Type*} [Countable S] (τ : ℝ)
    (f : S → S → ℝ → ℝ) (hf : ∀ n m, Continuous (fun t ↦ f n m t)) :
    Measurable (fun x : JumpTimeSpace S τ ↦ f x.1.1.1 x.1.1.2 x.1.2) :=
  (measurable_prod_of_continuous f hf).comp (comap_measurable JumpTimeSpace.val)

private lemma range_jumpTimeVal (S : Type*) (τ : ℝ) :
    Set.range (JumpTimeSpace.val (S := S) (τ := τ)) =
      {x : (S × S) × ℝ | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ} := by
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

private lemma measurableEmbedding_jumpTimeVal (S : Type*) [Countable S] (τ : ℝ) :
    let _ : MeasurableSpace S := ⊤
    MeasurableEmbedding (JumpTimeSpace.val (S := S) (τ := τ)) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hE : MeasurableSet (Set.range (JumpTimeSpace.val (S := S) (τ := τ))) := by
    rw [range_jumpTimeVal]
    exact (MeasurableSet.of_discrete (s := {p : S × S | p.1 ≠ p.2})).prod
      (measurableSet_Icc (a := (0 : ℝ)) (b := τ))
  refine ⟨JumpTimeSpace.val_injective, comap_measurable _, fun s hs ↦ ?_⟩
  rcases hs with ⟨t, ht, rfl⟩
  rw [Set.image_preimage_eq_inter_range]
  exact ht.inter hE

/-- `σ`-finiteness of `jumpTimeBaseMeasure S τ` for any countable state space `S`. -/
instance instSigmaFiniteJumpTimeBaseMeasure (S : Type*) [Countable S] (τ : ℝ) :
    SigmaFinite (jumpTimeBaseMeasure S τ) := by
  let _ : MeasurableSpace S := ⊤
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  let ν : Measure ((S × S) × ℝ) := (Measure.count : Measure (S × S)).prod volume
  refine ⟨⟨⟨fun n ↦ JumpTimeSpace.val ⁻¹' (MeasureTheory.spanningSets ν n),
    fun n ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [jumpTimeBaseMeasure_def, hEmb.comap_apply]
    exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
      (MeasureTheory.measure_spanningSets_lt_top ν n)
  · rw [← Set.preimage_iUnion, MeasureTheory.iUnion_spanningSets, Set.preimage_univ]

private lemma map_jumpTimeSwap_jumpTimeBaseMeasure (S : Type*) [Countable S] (τ : ℝ) :
    (jumpTimeBaseMeasure S τ).map jumpTimeSwap = jumpTimeBaseMeasure S τ := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  let E : Set ((S × S) × ℝ) := {x | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ}
  have hrange : Set.range (JumpTimeSpace.val (S := S) (τ := τ)) = E := range_jumpTimeVal S τ
  let swapProd : (S × S) × ℝ → (S × S) × ℝ := Prod.map Prod.swap id
  have hswapProd_meas : Measurable swapProd := measurable_swap.prodMap measurable_id
  have hcount_swap : (Measure.count : Measure (S × S)).map Prod.swap = Measure.count := by
    refine Measure.ext fun s _ ↦ ?_
    rw [Measure.map_apply measurable_swap MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
    congr 1; exact Set.encard_preimage_of_bijective Prod.swap_bijective s
  have hprod_swap : ((Measure.count : Measure (S × S)).prod volume).map swapProd =
      (Measure.count : Measure (S × S)).prod volume := by
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    have hpre : swapProd ⁻¹' (A ×ˢ B) = (Prod.swap ⁻¹' A) ×ˢ B := by ext ⟨p, t⟩; simp [swapProd]
    rw [Measure.map_apply hswapProd_meas (hA.prod hB), hpre, Measure.prod_prod,
      ← Measure.map_apply measurable_swap hA, hcount_swap]
  have hpreE : swapProd ⁻¹' E = E := by
    ext ⟨⟨n, m⟩, t⟩
    simp only [E, swapProd, Prod.map_apply, Prod.swap_prod_mk, id_eq, mem_preimage, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩
  refine Measure.ext fun s hs ↦ ?_
  have hval_s : MeasurableSet (JumpTimeSpace.val '' s) := hEmb.measurableSet_image.mpr hs
  have hpre_val : JumpTimeSpace.val ⁻¹' (JumpTimeSpace.val '' s) = s :=
    JumpTimeSpace.val_injective.preimage_image s
  have hmap_base : (jumpTimeBaseMeasure S τ).map JumpTimeSpace.val =
      ((Measure.count : Measure (S × S)).prod volume).restrict E := by
    rw [jumpTimeBaseMeasure_def, hEmb.map_comap, hrange]
  have hcomm : JumpTimeSpace.val ∘ (jumpTimeSwap (S := S) (τ := τ)) =
      swapProd ∘ JumpTimeSpace.val := by ext x <;> rfl
  rw [← hpre_val, ← Measure.map_apply hEmb.measurable hval_s,
    Measure.map_map hEmb.measurable (measurable_jumpTimeSwap S τ), hcomm,
    ← Measure.map_map hswapProd_meas hEmb.measurable, hmap_base,
    Measure.map_apply hswapProd_meas hval_s, Measure.restrict_apply (hswapProd_meas hval_s),
    ← hpreE, ← Set.preimage_inter,
    ← Measure.map_apply hswapProd_meas (hval_s.inter (hrange ▸ hEmb.measurableSet_range)),
    hprod_swap, ← Measure.restrict_apply hval_s, ← hmap_base,
    Measure.map_apply hEmb.measurable hval_s, hpre_val]

/-- Pushforward relation `P† = P.map jumpTimeSwap` between the forward and time-reversed
jump-time measures (eq. 368). -/
theorem reverseJumpMeasure_eq_map_swap {S : Type*} [Countable S] (Q : QMatrix S) {p₀ : S → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀) (τ : ℝ) :
    reverseJumpMeasure Q p₀ τ = (forwardJumpMeasure Q p₀ τ).map jumpTimeSwap := by
  have hw_r : Measurable (fun x : JumpTimeSpace S τ ↦
      ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)) :=
    (measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum m n).div_const _).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [reverseJumpMeasure_def, forwardJumpMeasure_def,
    Measure.map_apply (measurable_jumpTimeSwap S τ) hs,
    withDensity_apply _ hs, withDensity_apply _ ((measurable_jumpTimeSwap S τ) hs),
    ← lintegral_indicator hs, ← lintegral_indicator ((measurable_jumpTimeSwap S τ) hs)]
  have hcomp : ((jumpTimeSwap ⁻¹' s).indicator fun x : JumpTimeSpace S τ ↦
      ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ)) =
      (s.indicator fun x : JumpTimeSpace S τ ↦
        ENNReal.ofReal (probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ)) ∘
        jumpTimeSwap := by
    ext x
    by_cases hx : jumpTimeSwap x ∈ s
    · rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_preimage.mpr hx),
        Set.indicator_of_mem hx]; rfl
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt Set.mem_preimage.mp hx),
        Set.indicator_of_notMem hx]
  rw [hcomp]; simp only [Function.comp_apply]
  rw [← lintegral_map (hw_r.indicator hs) (measurable_jumpTimeSwap S τ),
    map_jumpTimeSwap_jumpTimeBaseMeasure]

/-- Disintegration formula for `lintegral` with respect to `jumpTimeBaseMeasure S τ`. -/
lemma lintegral_jumpTimeBaseMeasure {S : Type*} [Countable S] (τ : ℝ)
    (g : S → S → ℝ → ℝ≥0∞)
    (hg_meas : let _ : MeasurableSpace S := ⊤
      Measurable (fun y : (S × S) × ℝ ↦ g y.1.1 y.1.2 y.2)) :
    ∫⁻ x : JumpTimeSpace S τ, g x.1.1.1 x.1.1.2 x.1.2 ∂(jumpTimeBaseMeasure S τ) = by
      classical
      exact ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S,
        if p.1 ≠ p.2 then g p.1 p.2 t else 0 := by
  classical
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have hEmb := measurableEmbedding_jumpTimeVal S τ
  let E : Set ((S × S) × ℝ) := {x | x.1.1 ≠ x.1.2 ∧ x.2 ∈ Set.Icc (0 : ℝ) τ}
  have hE : MeasurableSet E := (MeasurableSet.of_discrete (s := {p : S × S | p.1 ≠ p.2})).prod
    measurableSet_Icc
  have hmap : (jumpTimeBaseMeasure S τ).map JumpTimeSpace.val =
      ((Measure.count : Measure (S × S)).prod volume).restrict E := by
    rw [jumpTimeBaseMeasure_def, hEmb.map_comap, range_jumpTimeVal]
  calc ∫⁻ x : JumpTimeSpace S τ, g x.1.1.1 x.1.1.2 x.1.2 ∂(jumpTimeBaseMeasure S τ)
      = ∫⁻ y in E, g y.1.1 y.1.2 y.2 ∂((Measure.count : Measure (S × S)).prod volume) := by
        rw [← hmap, lintegral_map hg_meas hEmb.measurable]
    _ = ∫⁻ y, E.indicator (fun y : (S × S) × ℝ ↦ g y.1.1 y.1.2 y.2) y
          ∂((Measure.count : Measure (S × S)).prod volume) :=
        (lintegral_indicator hE _).symm
    _ = ∫⁻ t : ℝ, ∫⁻ p : S × S,
          E.indicator (fun y : (S × S) × ℝ ↦ g y.1.1 y.1.2 y.2) (p, t) ∂Measure.count ∂volume :=
        lintegral_prod_symm _ (hg_meas.indicator hE).aemeasurable
    _ = ∫⁻ t : ℝ, (Set.Icc (0 : ℝ) τ).indicator
          (fun t ↦ ∑' p : S × S, if p.1 ≠ p.2 then g p.1 p.2 t else 0) t ∂volume := by
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_count]
        by_cases ht : t ∈ Set.Icc (0 : ℝ) τ
        · rw [Set.indicator_of_mem ht]
          refine tsum_congr fun p ↦ ?_
          by_cases hp : p.1 ≠ p.2
          · rw [Set.indicator_of_mem (show (p, t) ∈ E from ⟨hp, ht⟩)]; simp [hp]
          · rw [Set.indicator_of_notMem (show (p, t) ∉ E from fun h ↦ hp h.1)]; simp [hp]
        · rw [Set.indicator_of_notMem ht]
          have hnot : ∀ p : S × S, (p, t) ∉ E := fun p h ↦ ht h.2
          simp_rw [Set.indicator_of_notMem (hnot _)]
          simp
    _ = ∫⁻ t in Set.Icc (0 : ℝ) τ, ∑' p : S × S, if p.1 ≠ p.2 then g p.1 p.2 t else 0 :=
        lintegral_indicator measurableSet_Icc _

/-- Normalization `∫_0^τ dt ∑'_{n ≠ m} P(n, m, t) = 1` (`IsProbabilityMeasure P`, eq. 369)
whenever `0 < dynamicalActivity Q p₀ τ`. -/
theorem isProbabilityMeasure_forwardJumpMeasure {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    IsProbabilityMeasure (forwardJumpMeasure Q p₀ τ) := by
  classical
  have hA_ne_top : dynamicalActivityENN Q p₀ τ ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (by simpa [dynamicalActivity_def] using hA)).2.ne
  have hA_eq : ENNReal.ofReal (dynamicalActivity Q p₀ τ) = dynamicalActivityENN Q p₀ τ := by
    rw [dynamicalActivity_def, ENNReal.ofReal_toReal hA_ne_top]
  have hprod_meas :
      let _ : MeasurableSpace S := ⊤
      Measurable (fun y : (S × S) × ℝ ↦
        ENNReal.ofReal (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ)) :=
    (measurable_prod_of_continuous (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum n m).div_const _).ennreal_ofReal
  refine ⟨?_⟩
  rw [forwardJumpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [lintegral_jumpTimeBaseMeasure τ (fun n m t ↦
      ENNReal.ofReal (probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)) hprod_meas]
  have hscale : ∀ t : ℝ,
      (∑' p : S × S, if p.1 ≠ p.2 then
        ENNReal.ofReal (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ) else 0) =
      (ENNReal.ofReal (dynamicalActivity Q p₀ τ))⁻¹ *
        ∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal (probFlux Q p₀ t p.1 p.2) else 0 := by
    intro t
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    split_ifs with hp
    · rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
        ENNReal.ofReal_inv_of_pos hA]
    · simp
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA).ne'),
    ← dynamicalActivityENN_def, ← hA_eq,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top]

/-- Normalization `IsProbabilityMeasure P†` for the time-reversed jump-time measure (eq. 369). -/
theorem isProbabilityMeasure_reverseJumpMeasure {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    IsProbabilityMeasure (reverseJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  rw [reverseJumpMeasure_eq_map_swap Q hp₀ hp₀_sum τ]
  have := (measurable_jumpTimeSwap S τ).aemeasurable (μ := forwardJumpMeasure Q p₀ τ)
  infer_instance

/-- Symmetry `D(P ‖ P†) = D(P† ‖ P)` of Kullback–Leibler divergence between `P` and `P†`
(eq. 383), proved via the measurable swap involution `jumpTimeSwap`. -/
theorem klDiv_forwardJumpMeasure_reverseJumpMeasure_symm {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      klDiv (reverseJumpMeasure Q p₀ τ) (forwardJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  have := isProbabilityMeasure_reverseJumpMeasure Q hp₀ hp₀_sum hA
  set P := forwardJumpMeasure Q p₀ τ
  set P_rev := reverseJumpMeasure Q p₀ τ
  have hrev : P_rev = P.map jumpTimeSwap := reverseJumpMeasure_eq_map_swap Q hp₀ hp₀_sum τ
  have hfwd : P = P_rev.map jumpTimeSwap := by
    rw [hrev, Measure.map_map (measurable_jumpTimeSwap S τ) (measurable_jumpTimeSwap S τ)]
    have hid : jumpTimeSwap (S := S) (τ := τ) ∘ jumpTimeSwap = id := by
      funext x; exact jumpTimeSwap_involutive x
    rw [hid, Measure.map_id]
  apply le_antisymm
  · calc klDiv P P_rev
        = klDiv (P_rev.map jumpTimeSwap) (P.map jumpTimeSwap) := by rw [← hfwd, ← hrev]
      _ ≤ klDiv P_rev P := klDiv_map_le P_rev P (measurable_jumpTimeSwap S τ)
  · calc klDiv P_rev P
        = klDiv (P.map jumpTimeSwap) (P_rev.map jumpTimeSwap) := by rw [← hrev, ← hfwd]
      _ ≤ klDiv P P_rev := klDiv_map_le P P_rev (measurable_jumpTimeSwap S τ)

end JumpTimeMeasures

end Papers.arxiv_2210_09571
