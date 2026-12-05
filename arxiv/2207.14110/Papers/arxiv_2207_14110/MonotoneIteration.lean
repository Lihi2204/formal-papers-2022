module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.VolterraEquivalence
public import Papers.arxiv_2207_14110.CaputoVolterra

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Iteration, Fixed-Point Existence, and Uniqueness (Theorem 3.3)

Monotone iterative construction and fractional Gronwall uniqueness for Theorem 3.3
(`\label{MainTheorem}`) of Jorge González-Camus (`arXiv:2207.14110v2`), in Lean with standard Lean
axioms. Starting from $v_0 \equiv 0$ and $w_0 \equiv \gamma \mathbf{1}$ in the order interval
$\mathcal{L}_\gamma$, we iterate the $-\rho I$-shifted coordinatewise mild operator
$\mathcal{K}_\beta$ (`shiftedMildCoord`), establish order invariance, continuity on $[0, \infty)$,
monotonicity $0 = v_0 \le v_1 \le \cdots \le v_k \le w_j \le \cdots \le w_1 \le w_0 = \gamma$, pass
to the pointwise limits $v = \sup_k v_k$ and $w = \inf_k w_k$ via dominated convergence on
$(0, t)$ and $\mathbb{Z}$, prove both are continuous fixed points in $C([0, \infty),
\mathcal{L}_\gamma)$, and establish uniqueness via the mean value theorem and the fractional
Beta-iteration Gronwall inequality `volterra_rpow_gronwall_zero`.

## Main declarations

* `lowerIter`, `lowerIter_zero`, `lowerIter_succ`, `upperIter`, `upperIter_zero`, `upperIter_succ`.
* `shiftedMildCoord_mem_LSet`, `shiftedMildCoord_mono`.
* `lowerIter_mem_LSet`, `lowerIter_continuousOn`, `lowerIter_mono`, `upperIter_mem_LSet`,
  `upperIter_continuousOn`, `upperIter_antitone`, `lowerIter_le_upperIter`.
* `lowerLimit`, `lowerLimit_apply`, `tendsto_lowerIter_apply`, `lowerLimit_mem_LSet`,
  `upperLimit`, `upperLimit_apply`, `tendsto_upperIter_apply`, `upperLimit_mem_LSet`,
  `lowerLimit_le_upperLimit`.
* `lowerLimit_eq_shiftedMildCoord`, `upperLimit_eq_shiftedMildCoord`, `continuousOn_lowerLimit`,
  `continuousOn_upperLimit`.
* `exists_derivWithin_zero_le_of_antitone`, `shiftedMildCoord_unique_of_mem_LSet`,
  `lowerLimit_eq_upperLimit`, `existsUnique_shiftedMildCoord_of_mem_LSet`.

## Source correspondence

* Section 3 (`main.tex`, lines 464–574): Theorem `\ref{MainTheorem}`,
  monotone sequences $v_k$ and $w_k$, pointwise limits $v$ and $w$, and uniqueness.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Monotone Iteration Sequences and $\mathcal{L}_\gamma$-Invariance -/

private def coordCLM (n : ℤ) : ConvL1 →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd n)).comp
    (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
      (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma aestronglyMeasurable_tsum_int {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : ℤ → α → ℝ} (hF : ∀ j : ℤ, AEStronglyMeasurable (F j) μ)
    (hsum : ∀ᵐ x ∂μ, Summable fun j : ℤ ↦ F j x) :
    AEStronglyMeasurable (fun x ↦ ∑' j : ℤ, F j x) μ := by
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun N x ↦ ∑ k ∈ Finset.range N, F (e k) x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hF (e k)) ?_
  filter_upwards [hsum] with x hx
  have hxe : Summable fun k : ℕ ↦ F (e k) x := (e.summable_iff).mpr hx
  simpa only [Function.comp_apply, ← e.tsum_eq fun j ↦ F j x] using hxe.hasSum.tendsto_sum_nat

private lemma abs_shiftedNonlin_le_mul {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x y : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (hfZero : f x 0 = 0) (hρ : 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ)
    (hfγ : f x γ ≤ 0) (hy : y ∈ Set.Icc 0 γ) :
    |shiftedNonlin ρ f x y| ≤ ρ * γ := by
  rw [abs_of_nonneg (shiftedNonlin_nonneg hγ hfC1 hfConc hfZero hρ hy)]
  exact shiftedNonlin_le_const hγ hfC1 hfConc hρ hfγ hy

private lemma abs_f_le_two_mul {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} (hγ : 0 < γ) (hρ0 : 0 ≤ ρ)
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (x y : ℝ) (hy : y ∈ Set.Icc 0 γ) :
    |f x y| ≤ ρ * γ + ρ * γ := by
  have hF := abs_shiftedNonlin_le_mul hγ (hfC1 x) (hfConc x) (hfZero x) (hρ x) (hfγ x) hy
  have hpy : |ρ * y| ≤ ρ * γ := by
    rw [abs_of_nonneg (mul_nonneg hρ0 hy.1)]
    exact mul_le_mul_of_nonneg_left hy.2 hρ0
  calc |f x y| = |shiftedNonlin ρ f x y - ρ * y| := by rw [shiftedNonlin_def]; ring_nf
    _ ≤ |shiftedNonlin ρ f x y| + |ρ * y| := abs_sub _ _
    _ ≤ ρ * γ + ρ * γ := add_le_add hF hpy

private lemma aestronglyMeasurable_coord_of_continuousOn {u : ℝ → lpSeq ∞}
    (hu : ContinuousOn u (Set.Ici 0)) (j : ℤ) :
    AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)) :=
  ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn hu).aestronglyMeasurable
    measurableSet_Ici

private lemma tsum_ofConv_sub_mul_const {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) (ρ : ℝ) {β u : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hu : 0 ≤ u) (C : ℝ) (n : ℤ) :
    (∑' j : ℤ, (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd (n - j)) *
      C) = C * scalarIntegralResolvent β ρ u := by
  rw [tsum_mul_right, mul_comm _ C]
  congr 1
  exact ((Equiv.subLeft n).tsum_eq fun m : ℤ ↦
    (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd m)).trans
    (tsum_ofConv_integralResolventKernel_sub (markovSemigroup_kernel_spec hb) ρ hβ0 hβ1 hu)

private lemma summable_ofConv_sub_mul {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) (ρ : ℝ) {β u M : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hu : 0 ≤ u) {v : ℤ → ℝ}
    (hv : ∀ j : ℤ, |v j| ≤ M) (n : ℤ) :
    Summable fun j : ℤ ↦
      (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd (n - j)) * v j := by
  have hker := ofConv_integralResolventKernel_sub_nonneg (markovSemigroup_kernel_spec hb) ρ
    hβ0 hβ1 hu
  refine Summable.of_norm_bounded (g := fun j : ℤ ↦
    (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd (n - j)) * M) ?_ ?_
  · exact (((Equiv.subLeft n).summable_iff.2 (summable_ofConv_int _)).mul_right M)
  · intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker (n - j))]
    exact mul_le_mul_of_nonneg_left (hv j) (hker (n - j))

private lemma integrableOn_shiftedMildCoord_integrand (b : ConvL1)
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {u : ℝ → lpSeq ∞} (hu_mem : ∀ s ≥ 0, u s ∈ LSet γ)
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    IntegrableOn (fun s : ℝ ↦ ∑' j : ℤ,
      (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
        shiftedNonlin ρ f (j - c * s) (u s j)) (Set.Ioo 0 t) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have hsub_ici : Set.Ioo (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1.le
    have hmeas_g : ∀ j : ℤ, AEStronglyMeasurable
        (fun s : ℝ ↦ shiftedNonlin ρ f (j - c * s) (u s j)) (volume.restrict (Set.Ioo 0 t)) := by
      intro j
      have hfu := (aestronglyMeasurable_nemytskiiCoord hf_meas c hu_meas j).mono_measure
        (Measure.restrict_mono hsub_ici le_rfl)
      have huj := (hu_meas j).mono_measure (Measure.restrict_mono hsub_ici le_rfl)
      exact ((huj.const_mul ρ).add hfu).congr
        (Eventually.of_forall fun _ ↦ (shiftedNonlin_def _ _ _ _).symm)
    have hmeas_sum : AEStronglyMeasurable (fun s : ℝ ↦ ∑' j : ℤ,
        (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin ρ f (j - c * s) (u s j)) (volume.restrict (Set.Ioo 0 t)) := by
      refine aestronglyMeasurable_tsum_int (fun j ↦ ?_) ?_
      · have hker : ContinuousOn (fun s : ℝ ↦
            coordCLM (n - j) (integralResolventKernel (b - ρ • 1) β (t - s))) (Set.Ioo 0 t) :=
          (coordCLM (n - j)).continuous.comp_continuousOn
            ((continuousOn_integralResolventKernel (b - ρ • 1) hβ0 hβ1).comp
              (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2)
        exact (hker.aestronglyMeasurable measurableSet_Ioo).mul (hmeas_g j)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
          (fun j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _) (hfγ _)
            ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j)) n
    have hdom : IntegrableOn (fun s : ℝ ↦ (ρ * γ) * scalarIntegralResolvent β ρ (t - s))
        (Set.Ioo 0 t) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le]
      simpa only [sub_zero, sub_self] using
        ((intervalIntegrable_scalarIntegralResolvent hβ0 ρ hpos.le).comp_sub_left t).symm.const_mul
          (ρ * γ)
    refine hdom.mono' hmeas_sum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hker := ofConv_integralResolventKernel_sub_nonneg (markovSemigroup_kernel_spec hb) ρ
      hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
    have hnn : 0 ≤ ∑' j : ℤ,
        (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin ρ f (j - c * s) (u s j) :=
      tsum_nonneg fun j ↦ mul_nonneg (hker (n - j))
        (shiftedNonlin_nonneg hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
          ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j))
    rw [Real.norm_of_nonneg hnn, ← tsum_ofConv_sub_mul_const hb ρ hβ0 hβ1
      (sub_nonneg.mpr hs.2.le) (ρ * γ) n]
    refine (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
      (fun j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _) (hfγ _)
        ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j)) n).tsum_le_tsum (fun j ↦ ?_)
      (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
        (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg hρ0 hγ.le)]) n)
    exact mul_le_mul_of_nonneg_left
      (shiftedNonlin_le_const hγ (hfC1 _) (hfConc _) (hρ _) (hfγ _)
        ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j))
      (hker (n - j))

/-- Lower monotone iteration sequence $v_k$ starting from $v_0(t) = 0$ and
$v_{k+1} = \mathcal{K}_\beta v_k$. -/
def lowerIter (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) : ℕ → ℝ → lpSeq ∞
  | 0 => fun _ ↦ 0
  | k + 1 => shiftedMildCoord b ρ β c f φ (lowerIter b ρ β c f φ k)

/-- Base case $v_0(t) = 0$ of `lowerIter`. -/
@[simp] theorem lowerIter_zero (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (t : ℝ) :
    lowerIter b ρ β c f φ 0 t = 0 := by rw [lowerIter]

/-- Recursive step $v_{k+1}(t) = (\mathcal{K}_\beta v_k)(t)$ of `lowerIter`. -/
@[simp] theorem lowerIter_succ (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (k : ℕ)
    (t : ℝ) :
    lowerIter b ρ β c f φ (k + 1) t = shiftedMildCoord b ρ β c f φ (lowerIter b ρ β c f φ k) t := by
  rw [lowerIter]

/-- Upper monotone iteration sequence $w_k$ starting from $w_0(t) = \gamma \mathbf{1}$ and
$w_{k+1} = \mathcal{K}_\beta w_k$. -/
def upperIter (b : ConvL1) (ρ β c γ : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) : ℕ → ℝ → lpSeq ∞
  | 0 => fun _ ↦ γ • lpConstOne
  | k + 1 => shiftedMildCoord b ρ β c f φ (upperIter b ρ β c γ f φ k)

/-- Base case $w_0(t) = \gamma \mathbf{1}$ of `upperIter`. -/
@[simp] theorem upperIter_zero (b : ConvL1) (ρ β c γ : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (t : ℝ) :
    upperIter b ρ β c γ f φ 0 t = γ • lpConstOne := by rw [upperIter]

/-- Recursive step $w_{k+1}(t) = (\mathcal{K}_\beta w_k)(t)$ of `upperIter`. -/
@[simp] theorem upperIter_succ (b : ConvL1) (ρ β c γ : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (k : ℕ)
    (t : ℝ) :
    upperIter b ρ β c γ f φ (k + 1) t =
      shiftedMildCoord b ρ β c f φ (upperIter b ρ β c γ f φ k) t := by
  rw [upperIter]

/-- Invariance of the order interval $\mathcal{L}_\gamma$ under `shiftedMildCoord`: if
$u(s) \in \mathcal{L}_\gamma$ for all $s \ge 0$ with coordinatewise measurable trajectories and
$\varphi \in \mathcal{L}_\gamma$, then $(\mathcal{K}_\beta u)(t) \in \mathcal{L}_\gamma$ for all
$t \ge 0$. -/
theorem shiftedMildCoord_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {u : ℝ → lpSeq ∞} (hu_mem : ∀ s ≥ 0, u s ∈ LSet γ)
    (hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)))
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedMildCoord b ρ β c f φ u t ∈ LSet γ := by
  rw [mem_LSet_iff]
  intro n
  have hbdd : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u s j)| ≤ ρ * γ :=
    fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _) (hfγ _)
      ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j)
  rw [shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u ht hbdd n]
  have hks := markovSemigroup_kernel_spec hb
  have hker : ∀ u ≥ 0, ∀ m : ℤ,
      0 ≤ (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd m) :=
    fun u hu m ↦ ofConv_integralResolventKernel_sub_nonneg hks ρ hβ0 hβ1 hu m
  have hφ' := (mem_LSet_iff γ φ).mp hφ
  refine ⟨?_, ?_⟩
  · refine add_nonneg (convOp_nonneg_of_nonneg (ofConv_resolventKernel_sub_nonneg hks ρ hβ0 hβ1 ht)
      (fun j ↦ (hφ' j).1) n) ?_
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ tsum_nonneg fun j ↦ ?_
    exact mul_nonneg (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))
      (shiftedNonlin_nonneg hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j))
  · have hlin : (convOp ∞ (resolventKernel (b - ρ • 1) β t) φ) n ≤ γ * scalarResolvent β ρ t :=
      resolvent_shifted_le_scalar hks ρ hβ0 hβ1 ht (fun j ↦ (hφ' j).2) n
    have hint_lhs := integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0 hf_meas hfC1
      hfConc hfZero hρ hfγ hu_mem hu_meas ht n
    have hint_rhs : IntegrableOn (fun s : ℝ ↦ (ρ * γ) * scalarIntegralResolvent β ρ (t - s))
        (Set.Ioo 0 t) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
      simpa only [sub_zero, sub_self] using
        ((intervalIntegrable_scalarIntegralResolvent hβ0 ρ ht).comp_sub_left t).symm.const_mul
          (ρ * γ)
    have hint_le : (∫ s in Set.Ioo 0 t, ∑' j : ℤ,
        (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin ρ f (j - c * s) (u s j)) ≤
        γ * (1 - scalarResolvent β ρ t) := by
      calc (∫ s in Set.Ioo 0 t, ∑' j : ℤ,
            (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
              shiftedNonlin ρ f (j - c * s) (u s j))
          ≤ ∫ s in Set.Ioo 0 t, (ρ * γ) * scalarIntegralResolvent β ρ (t - s) := by
            refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
            rw [← tsum_ofConv_sub_mul_const hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le) (ρ * γ) n]
            refine (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
              (fun j ↦ hbdd s hs j) n).tsum_le_tsum (fun j ↦ ?_)
              (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
                (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg hρ0 hγ.le)]) n)
            exact mul_le_mul_of_nonneg_left
              (shiftedNonlin_le_const hγ (hfC1 _) (hfConc _) (hρ _) (hfγ _)
                ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j))
              (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))
        _ = γ * (ρ * ∫ s in (0 : ℝ)..t, scalarIntegralResolvent β ρ (t - s)) := by
            rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le ht]; ring
        _ = γ * (1 - scalarResolvent β ρ t) := by
            rw [rho_mul_integral_scalarIntegralResolvent hβ0 ρ ht]
    linarith

/-- Order monotonicity of `shiftedMildCoord` on $\mathcal{L}_\gamma$. -/
theorem shiftedMildCoord_mono {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 ≤ ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (φ : lpSeq ∞) {u₁ u₂ : ℝ → lpSeq ∞}
    (hu₁_mem : ∀ s ≥ 0, u₁ s ∈ LSet γ) (hu₂_mem : ∀ s ≥ 0, u₂ s ∈ LSet γ)
    (hu₁_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₁ s j) (volume.restrict (Set.Ici 0)))
    (hu₂_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₂ s j) (volume.restrict (Set.Ici 0)))
    (hle : ∀ s ≥ 0, ∀ j : ℤ, u₁ s j ≤ u₂ s j) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (shiftedMildCoord b ρ β c f φ u₁ t) n ≤ (shiftedMildCoord b ρ β c f φ u₂ t) n := by
  have hb1 : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u₁ s j)| ≤ ρ * γ :=
    fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _) (hfγ _)
      ((mem_LSet_iff γ (u₁ s)).mp (hu₁_mem s hs.1.le) j)
  have hb2 : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u₂ s j)| ≤ ρ * γ :=
    fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _) (hfγ _)
      ((mem_LSet_iff γ (u₂ s)).mp (hu₂_mem s hs.1.le) j)
  rw [shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u₁ ht hb1 n,
    shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u₂ ht hb2 n]
  refine add_le_add le_rfl (setIntegral_mono_on
    (integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0 hf_meas hfC1 hfConc hfZero
      hρ hfγ hu₁_mem hu₁_meas ht n)
    (integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0 hf_meas hfC1 hfConc hfZero
      hρ hfγ hu₂_mem hu₂_meas ht n)
    measurableSet_Ioo fun s hs ↦ ?_)
  have hker := ofConv_integralResolventKernel_sub_nonneg (markovSemigroup_kernel_spec hb) ρ
    hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
  refine (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
    (fun j ↦ hb1 s hs j) n).tsum_le_tsum (fun j ↦ ?_)
    (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
      (fun j ↦ hb2 s hs j) n)
  exact mul_le_mul_of_nonneg_left
    (shiftedNonlin_monoOn hγ (hfC1 _) (hfConc _) (hρ _)
      ((mem_LSet_iff γ (u₁ s)).mp (hu₁_mem s hs.1.le) j)
      ((mem_LSet_iff γ (u₂ s)).mp (hu₂_mem s hs.1.le) j) (hle s hs.1.le j)) (hker (n - j))

/-! ### 2. Invariants, Continuity, and Ordering of the Iterates -/

/-- Every lower iterate $v_k(t)$ lies in $\mathcal{L}_\gamma$ for $t \ge 0$, and
$t \mapsto v_k(t)$ is continuous on $[0, \infty)$. -/
theorem lowerIter_mem_LSet_and_continuousOn {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) :
    (∀ t ≥ 0, lowerIter b ρ β c f φ k t ∈ LSet γ) ∧
      ContinuousOn (lowerIter b ρ β c f φ k) (Set.Ici 0) := by
  induction k with
  | zero =>
    exact ⟨fun _ _ ↦ zero_mem_LSet hγ.le, continuousOn_const⟩
  | succ k ih =>
    have hmeas_k : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ lowerIter b ρ β c f φ k s j)
        (volume.restrict (Set.Ici 0)) := aestronglyMeasurable_coord_of_continuousOn ih.2
    refine ⟨fun t ht ↦ shiftedMildCoord_mem_LSet hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero
      hρ hfγ hφ ih.1 hmeas_k ht, ?_⟩
    refine continuousOn_shiftedMildCoord b ρ hβ0 hβ1 c f φ (lowerIter b ρ β c f φ k)
      (M := ρ * γ)
      (fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        (hfγ _) ((mem_LSet_iff γ (lowerIter b ρ β c f φ k s)).mp (ih.1 s hs) j))
      (fun j ↦ (((hmeas_k j).const_mul ρ).add
        (aestronglyMeasurable_nemytskiiCoord hf_meas c hmeas_k j)).congr
          (Eventually.of_forall fun _ ↦ (shiftedNonlin_def _ _ _ _).symm))

/-- Every lower iterate $v_k(t)$ lies in $\mathcal{L}_\gamma$ for $t \ge 0$. -/
theorem lowerIter_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lowerIter b ρ β c f φ k t ∈ LSet γ :=
  (lowerIter_mem_LSet_and_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k).1
    t ht

/-- Each lower iterate $v_k$ is $\ell^\infty(\mathbb{Z})$-norm continuous on $[0, \infty)$. -/
theorem lowerIter_continuousOn {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) :
    ContinuousOn (lowerIter b ρ β c f φ k) (Set.Ici 0) :=
  (lowerIter_mem_LSet_and_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k).2

/-- Monotonicity $v_k(t)(n) \le v_{k+1}(t)(n)$ of the lower iterates for $t \ge 0$. -/
theorem lowerIter_mono {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    lowerIter b ρ β c f φ k t n ≤ lowerIter b ρ β c f φ (k + 1) t n := by
  induction k generalizing t n with
  | zero =>
    exact ((mem_LSet_iff γ _).mp
      (lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ 1 ht) n).1
  | succ k ih =>
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ φ
      (fun s hs ↦ lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs)
      (fun s hs ↦ lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
        (k + 1) hs)
      (aestronglyMeasurable_coord_of_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k))
      (aestronglyMeasurable_coord_of_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ (k + 1)))
      (fun s hs j ↦ ih hs j) ht n

/-- Every upper iterate $w_k(t)$ lies in $\mathcal{L}_\gamma$ for $t \ge 0$, and
$t \mapsto w_k(t)$ is continuous on $[0, \infty)$. -/
theorem upperIter_mem_LSet_and_continuousOn {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) :
    (∀ t ≥ 0, upperIter b ρ β c γ f φ k t ∈ LSet γ) ∧
      ContinuousOn (upperIter b ρ β c γ f φ k) (Set.Ici 0) := by
  induction k with
  | zero =>
    exact ⟨fun _ _ ↦ const_mem_LSet hγ.le le_rfl, continuousOn_const⟩
  | succ k ih =>
    have hmeas_k : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ upperIter b ρ β c γ f φ k s j)
        (volume.restrict (Set.Ici 0)) := aestronglyMeasurable_coord_of_continuousOn ih.2
    refine ⟨fun t ht ↦ shiftedMildCoord_mem_LSet hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero
      hρ hfγ hφ ih.1 hmeas_k ht, ?_⟩
    refine continuousOn_shiftedMildCoord b ρ hβ0 hβ1 c f φ (upperIter b ρ β c γ f φ k)
      (M := ρ * γ)
      (fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        (hfγ _) ((mem_LSet_iff γ (upperIter b ρ β c γ f φ k s)).mp (ih.1 s hs) j))
      (fun j ↦ (((hmeas_k j).const_mul ρ).add
        (aestronglyMeasurable_nemytskiiCoord hf_meas c hmeas_k j)).congr
          (Eventually.of_forall fun _ ↦ (shiftedNonlin_def _ _ _ _).symm))

/-- Every upper iterate $w_k(t)$ lies in $\mathcal{L}_\gamma$ for $t \ge 0$. -/
theorem upperIter_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    upperIter b ρ β c γ f φ k t ∈ LSet γ :=
  (upperIter_mem_LSet_and_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k).1
    t ht

/-- Each upper iterate $w_k$ is $\ell^\infty(\mathbb{Z})$-norm continuous on $[0, \infty)$. -/
theorem upperIter_continuousOn {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) :
    ContinuousOn (upperIter b ρ β c γ f φ k) (Set.Ici 0) :=
  (upperIter_mem_LSet_and_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k).2

/-- Antitonicity $w_{k+1}(t)(n) \le w_k(t)(n)$ of the upper iterates for $t \ge 0$. -/
theorem upperIter_antitone {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    upperIter b ρ β c γ f φ (k + 1) t n ≤ upperIter b ρ β c γ f φ k t n := by
  induction k generalizing t n with
  | zero =>
    simpa only [upperIter_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpConstOne_apply,
      mul_one] using
      ((mem_LSet_iff γ _).mp
        (upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ 1 ht) n).2
  | succ k ih =>
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ φ
      (fun s hs ↦ upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
        (k + 1) hs)
      (fun s hs ↦ upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs)
      (aestronglyMeasurable_coord_of_continuousOn
        (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ (k + 1)))
      (aestronglyMeasurable_coord_of_continuousOn
        (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k))
      (fun s hs j ↦ ih hs j) ht n

/-- Global ordering $v_j(t)(n) \le w_k(t)(n)$ for all $j, k \in \mathbb{N}$, $t \ge 0$, and
$n \in \mathbb{Z}$. -/
theorem lowerIter_le_upperIter {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    lowerIter b ρ β c f φ j t n ≤ upperIter b ρ β c γ f φ k t n := by
  have hdiag : ∀ m : ℕ, ∀ s ≥ 0, ∀ i : ℤ,
      lowerIter b ρ β c f φ m s i ≤ upperIter b ρ β c γ f φ m s i := by
    intro m
    induction m with
    | zero =>
      intro s _ i
      simpa only [lowerIter_zero, lp.coeFn_zero, Pi.zero_apply, upperIter_zero, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, lpConstOne_apply, mul_one] using hγ.le
    | succ m ih =>
      intro s hs i
      exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ φ
        (fun τ hτ ↦ lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m hτ)
        (fun τ hτ ↦ upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m hτ)
        (aestronglyMeasurable_coord_of_continuousOn
          (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m))
        (aestronglyMeasurable_coord_of_continuousOn
          (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m))
        ih hs i
  have hmono : Monotone fun m : ℕ ↦ lowerIter b ρ β c f φ m t n :=
    monotone_nat_of_le_succ fun m ↦
      lowerIter_mono hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m ht n
  have nanti : Antitone fun m : ℕ ↦ upperIter b ρ β c γ f φ m t n :=
    antitone_nat_of_succ_le fun m ↦
      upperIter_antitone hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ m ht n
  exact (hmono (le_max_left j k)).trans ((hdiag (max j k) t ht n).trans (nanti (le_max_right j k)))

/-! ### 3. Pointwise Monotone Limits, Fixed Points, and Continuity -/

/-- Pointwise supremum limit $v(t)(n) = \sup_{k \in \mathbb{N}} v_k(t)(n)$ in
$\ell^\infty(\mathbb{Z})$ for $t \ge 0$ (and `0` for $t < 0$). -/
def lowerLimit (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (t : ℝ) : lpSeq ∞ := by
  classical
  exact if h : 0 ≤ t ∧ Memℓp (fun n : ℤ ↦ ⨆ k : ℕ, lowerIter b ρ β c f φ k t n) ∞ then
    ⟨fun n : ℤ ↦ ⨆ k : ℕ, lowerIter b ρ β c f φ k t n, h.2⟩ else 0

/-- Pointwise infimum limit $w(t)(n) = \inf_{k \in \mathbb{N}} w_k(t)(n)$ in
$\ell^\infty(\mathbb{Z})$ for $t \ge 0$ (and `0` for $t < 0$). -/
def upperLimit (b : ConvL1) (ρ β c γ : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (t : ℝ) : lpSeq ∞ := by
  classical
  exact if h : 0 ≤ t ∧ Memℓp (fun n : ℤ ↦ ⨅ k : ℕ, upperIter b ρ β c γ f φ k t n) ∞ then
    ⟨fun n : ℤ ↦ ⨅ k : ℕ, upperIter b ρ β c γ f φ k t n, h.2⟩ else 0

private lemma lowerLimit_range_mem_Icc {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ (⨆ k : ℕ, lowerIter b ρ β c f φ k t n) ∧
      (⨆ k : ℕ, lowerIter b ρ β c f φ k t n) ≤ γ := by
  have hmem : ∀ k : ℕ,
      0 ≤ lowerIter b ρ β c f φ k t n ∧ lowerIter b ρ β c f φ k t n ≤ γ := fun k ↦
    (mem_LSet_iff γ _).mp
      (lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht) n
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ lowerIter b ρ β c f φ k t n) :=
    ⟨γ, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  exact ⟨(hmem 0).1.trans (le_ciSup hbdd 0), ciSup_le fun k ↦ (hmem k).2⟩

private lemma upperLimit_range_mem_Icc {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ (⨅ k : ℕ, upperIter b ρ β c γ f φ k t n) ∧
      (⨅ k : ℕ, upperIter b ρ β c γ f φ k t n) ≤ γ := by
  have hmem : ∀ k : ℕ,
      0 ≤ upperIter b ρ β c γ f φ k t n ∧ upperIter b ρ β c γ f φ k t n ≤ γ := fun k ↦
    (mem_LSet_iff γ _).mp
      (upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht) n
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ upperIter b ρ β c γ f φ k t n) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hmem k).1⟩
  exact ⟨le_ciInf fun k ↦ (hmem k).1, (ciInf_le hbdd 0).trans (hmem 0).2⟩

/-- Coordinate evaluation `(lowerLimit b ρ β c f φ t) n = ⨆ k, lowerIter b ρ β c f φ k t n`
for $t \ge 0$. -/
theorem lowerLimit_apply {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (lowerLimit b ρ β c f φ t) n = ⨆ k : ℕ, lowerIter b ρ β c f φ k t n := by
  have hlp : Memℓp (fun m : ℤ ↦ ⨆ k : ℕ, lowerIter b ρ β c f φ k t m) ∞ := by
    refine memℓp_infty ⟨γ, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨h0, h1⟩ :=
      lowerLimit_range_mem_Icc hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht m
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  classical
  rw [lowerLimit, dite_eq_left_of_eq_true (eq_true ⟨ht, hlp⟩)]

/-- Coordinatewise convergence $v_k(t)(n) \to v(t)(n)$ as $k \to \infty$ for $t \ge 0$. -/
theorem tendsto_lowerIter_apply {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    Tendsto (fun k : ℕ ↦ lowerIter b ρ β c f φ k t n) atTop
      (𝓝 ((lowerLimit b ρ β c f φ t) n)) := by
  rw [lowerLimit_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n]
  exact tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun k ↦
      lowerIter_mono hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht n)
    ⟨γ, by
      rintro _ ⟨k, rfl⟩
      exact ((mem_LSet_iff γ _).mp
        (lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht) n).2⟩

/-- The lower limit $v(t)$ lies in $\mathcal{L}_\gamma$ for all $t \ge 0$. -/
theorem lowerLimit_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) :
    lowerLimit b ρ β c f φ t ∈ LSet γ := by
  rw [mem_LSet_iff]
  intro n
  rw [lowerLimit_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n]
  exact lowerLimit_range_mem_Icc hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n

/-- Coordinate evaluation `(upperLimit b ρ β c γ f φ t) n = ⨅ k, upperIter b ρ β c γ f φ k t n`
for $t \ge 0$. -/
theorem upperLimit_apply {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (upperLimit b ρ β c γ f φ t) n = ⨅ k : ℕ, upperIter b ρ β c γ f φ k t n := by
  have hlp : Memℓp (fun m : ℤ ↦ ⨅ k : ℕ, upperIter b ρ β c γ f φ k t m) ∞ := by
    refine memℓp_infty ⟨γ, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨h0, h1⟩ :=
      upperLimit_range_mem_Icc hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht m
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  classical
  rw [upperLimit, dite_eq_left_of_eq_true (eq_true ⟨ht, hlp⟩)]

/-- Coordinatewise convergence $w_k(t)(n) \to w(t)(n)$ as $k \to \infty$ for $t \ge 0$. -/
theorem tendsto_upperIter_apply {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    Tendsto (fun k : ℕ ↦ upperIter b ρ β c γ f φ k t n) atTop
      (𝓝 ((upperLimit b ρ β c γ f φ t) n)) := by
  rw [upperLimit_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n]
  exact tendsto_atTop_ciInf
    (antitone_nat_of_succ_le fun k ↦
      upperIter_antitone hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht n)
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact ((mem_LSet_iff γ _).mp
        (upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k ht) n).1⟩

/-- The upper limit $w(t)$ lies in $\mathcal{L}_\gamma$ for all $t \ge 0$. -/
theorem upperLimit_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) :
    upperLimit b ρ β c γ f φ t ∈ LSet γ := by
  rw [mem_LSet_iff]
  intro n
  rw [upperLimit_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n]
  exact upperLimit_range_mem_Icc hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n

/-- Ordering $v(t)(n) \le w(t)(n)$ between the lower and upper pointwise limits for $t \ge 0$. -/
theorem lowerLimit_le_upperLimit {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (lowerLimit b ρ β c f φ t) n ≤ (upperLimit b ρ β c γ f φ t) n :=
  le_of_tendsto_of_tendsto'
    (tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n)
    (tendsto_upperIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n)
    fun k ↦ lowerIter_le_upperIter hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k k ht n

private lemma tendsto_shiftedMildCoord_of_tendsto {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (φ : lpSeq ∞) {uk : ℕ → ℝ → lpSeq ∞} {u : ℝ → lpSeq ∞}
    (huk_mem : ∀ k : ℕ, ∀ s ≥ 0, uk k s ∈ LSet γ)
    (huk_cont : ∀ k : ℕ, ContinuousOn (uk k) (Set.Ici 0))
    (hu_mem : ∀ s ≥ 0, u s ∈ LSet γ)
    (htend : ∀ s ≥ 0, ∀ j : ℤ, Tendsto (fun k : ℕ ↦ uk k s j) atTop (𝓝 (u s j)))
    {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    Tendsto (fun k : ℕ ↦ (shiftedMildCoord b ρ β c f φ (uk k) t) n) atTop
      (𝓝 ((shiftedMildCoord b ρ β c f φ u t) n)) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [shiftedMildCoord_zero b ρ hβ0 hβ1]
  · have hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ aestronglyMeasurable_coord_of_continuousOn (huk_cont k) j)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
          exact htend s hs j)
    have hbk : ∀ k : ℕ, ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ,
        |shiftedNonlin ρ f (j - c * s) (uk k s j)| ≤ ρ * γ :=
      fun k s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        (hfγ _) ((mem_LSet_iff γ (uk k s)).mp (huk_mem k s hs.1.le) j)
    have hbu : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u s j)| ≤ ρ * γ :=
      fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        (hfγ _) ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j)
    simp_rw [fun k ↦ shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ (uk k) hpos.le (hbk k) n,
      shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u hpos.le hbu n]
    refine tendsto_const_nhds.add ?_
    let bound : ℝ → ℝ := fun s ↦ (ρ * γ) * scalarIntegralResolvent β ρ (t - s)
    have hbound_int : Integrable bound (volume.restrict (Set.Ioo 0 t)) := by
      change IntegrableOn bound (Set.Ioo 0 t)
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le]
      simpa only [sub_zero, sub_self] using
        ((intervalIntegrable_scalarIntegralResolvent hβ0 ρ hpos.le).comp_sub_left t).symm.const_mul
          (ρ * γ)
    have hker : ∀ u ≥ 0, ∀ m : ℤ,
        0 ≤ (integralResolventKernel (b - ρ • 1) β u).ofConv (Multiplicative.ofAdd m) :=
      fun u hu m ↦ ofConv_integralResolventKernel_sub_nonneg (markovSemigroup_kernel_spec hb) ρ
        hβ0 hβ1 hu m
    refine tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0.le hf_meas hfC1
        hfConc hfZero hρ hfγ (huk_mem k)
        (fun j ↦ aestronglyMeasurable_coord_of_continuousOn (huk_cont k) j) hpos.le
        n).aestronglyMeasurable)
      hbound_int (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : 0 ≤ ∑' j : ℤ,
          (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            shiftedNonlin ρ f (j - c * s) (uk k s j) :=
        tsum_nonneg fun j ↦ mul_nonneg (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))
          (shiftedNonlin_nonneg hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
            ((mem_LSet_iff γ (uk k s)).mp (huk_mem k s hs.1.le) j))
      rw [Real.norm_of_nonneg hnn]
      dsimp only [bound]
      rw [← tsum_ofConv_sub_mul_const hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le) (ρ * γ) n]
      refine (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
        (fun j ↦ hbk k s hs j) n).tsum_le_tsum (fun j ↦ ?_)
        (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
          (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg hρ0.le hγ.le)]) n)
      exact mul_le_mul_of_nonneg_left
        (shiftedNonlin_le_const hγ (hfC1 _) (hfConc _) (hρ _) (hfγ _)
          ((mem_LSet_iff γ (uk k s)).mp (huk_mem k s hs.1.le) j))
        (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun j : ℤ ↦
          (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            (ρ * γ))
        (summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
          (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg hρ0.le hγ.le)]) n)
        (fun j ↦ ?_) (Eventually.of_forall fun k j ↦ ?_)
      · have hcontF : ContinuousOn (shiftedNonlin ρ f (j - c * s)) (Set.Icc 0 γ) :=
          ((continuousOn_const.mul continuousOn_id).add
            (hfC1 (j - c * s)).continuousOn).congr fun y _ ↦ shiftedNonlin_def _ _ _ _
        have hcw : Tendsto (fun k : ℕ ↦ uk k s j) atTop (𝓝[Set.Icc 0 γ] (u s j)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend s hs.1.le j)
            (Eventually.of_forall fun k ↦ (mem_LSet_iff γ (uk k s)).mp (huk_mem k s hs.1.le) j)
        exact tendsto_const_nhds.mul
          ((hcontF.continuousWithinAt ((mem_LSet_iff γ (u s)).mp (hu_mem s hs.1.le) j)).tendsto.comp
            hcw)
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))]
        exact mul_le_mul_of_nonneg_left (hbk k s hs j)
          (hker (t - s) (sub_nonneg.mpr hs.2.le) (n - j))

/-- The lower limit $v$ is a fixed point of $\mathcal{K}_\beta$ (`shiftedMildCoord`) on
$[0, \infty)$. -/
theorem lowerLimit_eq_shiftedMildCoord {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) :
    lowerLimit b ρ β c f φ t =
      shiftedMildCoord b ρ β c f φ (lowerLimit b ρ β c f φ) t := by
  ext n
  have h1 := tendsto_shiftedMildCoord_of_tendsto hb (c := c)
    (uk := lowerIter b ρ β c f φ) (u := lowerLimit b ρ β c f φ)
    hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ φ
    (fun k _ hs ↦ lowerIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs)
    (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ)
    (fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    (fun _ hs j ↦
      tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs j)
    ht n
  have h2 := (tendsto_lowerIter_apply hb (c := c) hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
    hfγ hφ ht n).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h2 h1

/-- The upper limit $w$ is a fixed point of $\mathcal{K}_\beta$ (`shiftedMildCoord`) on
$[0, \infty)$. -/
theorem upperLimit_eq_shiftedMildCoord {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) :
    upperLimit b ρ β c γ f φ t =
      shiftedMildCoord b ρ β c f φ (upperLimit b ρ β c γ f φ) t := by
  ext n
  have h1 := tendsto_shiftedMildCoord_of_tendsto hb (c := c)
    (uk := upperIter b ρ β c γ f φ) (u := upperLimit b ρ β c γ f φ)
    hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ φ
    (fun k _ hs ↦ upperIter_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs)
    (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ)
    (fun _ hs ↦ upperLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    (fun _ hs j ↦
      tendsto_upperIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs j)
    ht n
  have h2 := (tendsto_upperIter_apply hb (c := c) hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
    hfγ hφ ht n).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h2 h1

/-- $\ell^\infty(\mathbb{Z})$-norm continuity of the lower limit $v$ on $[0, \infty)$. -/
theorem continuousOn_lowerLimit {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ContinuousOn (lowerLimit b ρ β c f φ) (Set.Ici 0) := by
  have hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ (lowerLimit b ρ β c f φ s) j)
      (volume.restrict (Set.Ici 0)) := fun j ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ aestronglyMeasurable_coord_of_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k) j)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
        exact tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs j)
  have hf_bdd := abs_f_le_two_mul hγ hρ0.le hfC1 hfConc hfZero hρ hfγ
  exact (continuousOn_shiftedMildCoord_of_mem_LSet b ρ hβ0 hβ1 c f φ (lowerLimit b ρ β c f φ)
    (fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    hf_bdd hu_meas (fun j ↦ aestronglyMeasurable_nemytskiiCoord hf_meas c hu_meas j)).congr
    fun t ht ↦
      lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht

/-- $\ell^\infty(\mathbb{Z})$-norm continuity of the upper limit $w$ on $[0, \infty)$. -/
theorem continuousOn_upperLimit {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ContinuousOn (upperLimit b ρ β c γ f φ) (Set.Ici 0) := by
  have hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ (upperLimit b ρ β c γ f φ s) j)
      (volume.restrict (Set.Ici 0)) := fun j ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ aestronglyMeasurable_coord_of_continuousOn
        (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k) j)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
        exact tendsto_upperIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs j)
  have hf_bdd := abs_f_le_two_mul hγ hρ0.le hfC1 hfConc hfZero hρ hfγ
  exact (continuousOn_shiftedMildCoord_of_mem_LSet b ρ hβ0 hβ1 c f φ (upperLimit b ρ β c γ f φ)
    (fun _ hs ↦ upperLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    hf_bdd hu_meas (fun j ↦ aestronglyMeasurable_nemytskiiCoord hf_meas c hu_meas j)).congr
    fun t ht ↦
      upperLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht

/-! ### 4. Uniqueness and Main Existence–Uniqueness Theorem (Theorem 3.3) -/

/-- An antitone family $x \mapsto \partial_s f(x, 0)$ bounded above as $x \to -\infty$ (on
$(-\infty, 0]$) admits a uniform upper bound $L_0$ on $\mathbb{R}$. -/
theorem exists_derivWithin_zero_le_of_antitone {γ : ℝ} {f : ℝ → ℝ → ℝ}
    (hant : Antitone (fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0))
    (hbdd : BddAbove ((fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0) '' Set.Iic 0)) :
    ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀ := by
  refine ⟨sSup ((fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0) '' Set.Iic 0), fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · exact le_csSup hbdd ⟨x, hx, rfl⟩
  · exact (hant hx.le).trans (le_csSup hbdd ⟨0, le_rfl, rfl⟩)

/-- Uniqueness of $\mathcal{L}_\gamma$-valued coordinatewise mild solutions on $[0, \infty)$ under
a uniform upper Lipschitz bound on $\partial_s f(x, 0)$. -/
theorem shiftedMildCoord_unique_of_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    (φ : lpSeq ∞) {u₁ u₂ : ℝ → lpSeq ∞}
    (hu₁_mem : ∀ t ≥ 0, u₁ t ∈ LSet γ) (hu₂_mem : ∀ t ≥ 0, u₂ t ∈ LSet γ)
    (hu₁_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₁ s j) (volume.restrict (Set.Ici 0)))
    (hu₂_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₂ s j) (volume.restrict (Set.Ici 0)))
    (hu₁_eq : ∀ t ≥ 0, u₁ t = shiftedMildCoord b ρ β c f φ u₁ t)
    (hu₂_eq : ∀ t ≥ 0, u₂ t = shiftedMildCoord b ρ β c f φ u₂ t) :
    ∀ t ≥ 0, u₁ t = u₂ t := by
  obtain ⟨L₀, hL₀⟩ := hLip0
  let L : ℝ := max (ρ + L₀) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hL_bound : ∀ x : ℝ, ρ + derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L :=
    fun x ↦ (add_le_add_right (hL₀ x) ρ).trans (le_max_left _ _)
  let C : ℝ := L / Real.Gamma β
  have hC0 : 0 ≤ C := div_nonneg hL0 (Real.Gamma_pos_of_pos hβ0).le
  have hf_bdd := abs_f_le_two_mul hγ hρ0.le hfC1 hfConc hfZero hρ hfγ
  have hu₁_cont : ContinuousOn u₁ (Set.Ici 0) :=
    (continuousOn_shiftedMildCoord_of_mem_LSet b ρ hβ0 hβ1 c f φ u₁ hu₁_mem hf_bdd hu₁_meas
      (fun j ↦ aestronglyMeasurable_nemytskiiCoord hf_meas c hu₁_meas j)).congr
      fun t ht ↦ hu₁_eq t ht
  have hu₂_cont : ContinuousOn u₂ (Set.Ici 0) :=
    (continuousOn_shiftedMildCoord_of_mem_LSet b ρ hβ0 hβ1 c f φ u₂ hu₂_mem hf_bdd hu₂_meas
      (fun j ↦ aestronglyMeasurable_nemytskiiCoord hf_meas c hu₂_meas j)).congr
      fun t ht ↦ hu₂_eq t ht
  have hdiff_cont : ContinuousOn (fun s : ℝ ↦ ‖u₁ s - u₂ s‖) (Set.Ici 0) :=
    (hu₁_cont.sub hu₂_cont).norm
  intro T hT
  have hzero := volterra_rpow_gronwall_zero (φ := fun s : ℝ ↦ ‖u₁ s - u₂ s‖) hβ0 hC0 hT
    (mul_nonneg zero_le_two hγ.le)
    ((hdiff_cont.mono fun _ (hs : _ ∈ Set.Ioc 0 T) ↦ hs.1.le).aestronglyMeasurable
      measurableSet_Ioc)
    (fun s hs ↦ ⟨norm_nonneg _, (norm_sub_le _ _).trans (by
      linarith [norm_le_of_mem_LSet (hu₁_mem s hs.1), norm_le_of_mem_LSet (hu₂_mem s hs.1)])⟩)
    (fun t ht ↦ ?_) T ⟨hT, le_rfl⟩
  · exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rcases ht.1.eq_or_lt with rfl | hpos
    · simp [hu₁_eq 0 le_rfl, hu₂_eq 0 le_rfl, shiftedMildCoord_zero b ρ hβ0 hβ1]
    · have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ (t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le]
        have hdom := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le).mp
          (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t)).const_mul (2 * γ)
        refine hdom.mono' ?_ ?_
        · have hker_m : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (β - 1))
              (volume.restrict (Set.Ioc 0 t)) := by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact (((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const
              fun _ hs ↦ Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo
          exact hker_m.mul
            ((hdiff_cont.mono fun _ (hs : _ ∈ Set.Ioc 0 t) ↦ hs.1.le).aestronglyMeasurable
              measurableSet_Ioc)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (norm_nonneg _))]
          calc (t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖
              ≤ (t - s) ^ (β - 1) * (2 * γ) := mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (by
                  linarith [norm_le_of_mem_LSet (hu₁_mem s hs.1.le),
                    norm_le_of_mem_LSet (hu₂_mem s hs.1.le)]))
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            _ = 2 * γ * (t - s) ^ (β - 1) := by ring
      have hrhs_nn : 0 ≤ C * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖ :=
        mul_nonneg hC0 (intervalIntegral.integral_nonneg hpos.le fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (norm_nonneg _))
      refine lp.norm_le_of_forall_le hrhs_nn fun n ↦ ?_
      have hb1 : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u₁ s j)| ≤ ρ * γ :=
        fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
          (hfγ _) ((mem_LSet_iff γ (u₁ s)).mp (hu₁_mem s hs.1.le) j)
      have hb2 : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |shiftedNonlin ρ f (j - c * s) (u₂ s j)| ≤ ρ * γ :=
        fun s hs j ↦ abs_shiftedNonlin_le_mul hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
          (hfγ _) ((mem_LSet_iff γ (u₂ s)).mp (hu₂_mem s hs.1.le) j)
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, hu₁_eq t hpos.le, hu₂_eq t hpos.le,
        shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u₁ hpos.le hb1 n,
        shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ u₂ hpos.le hb2 n,
        add_sub_add_left_eq_sub]
      have hi1 := integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0.le hf_meas hfC1
        hfConc hfZero hρ hfγ hu₁_mem hu₁_meas hpos.le n
      have hi2 := integrableOn_shiftedMildCoord_integrand b hb ρ hβ0 hβ1 c hγ hρ0.le hf_meas hfC1
        hfConc hfZero hρ hfγ hu₂_mem hu₂_meas hpos.le n
      rw [← integral_sub hi1 hi2]
      have hint_ioo : IntegrableOn
          (fun s : ℝ ↦ C * ((t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖)) (Set.Ioo 0 t) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le]
        exact hint_rhs.const_mul C
      let D : ℝ → ℝ := fun s ↦
        (∑' j : ℤ,
          (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            shiftedNonlin ρ f (j - c * s) (u₁ s j)) -
        (∑' j : ℤ,
          (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
            shiftedNonlin ρ f (j - c * s) (u₂ s j))
      change |∫ s in Set.Ioo 0 t, D s| ≤ _
      calc |∫ s in Set.Ioo 0 t, D s|
          ≤ ∫ s in Set.Ioo 0 t, |D s| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm D
        _ ≤ ∫ s in Set.Ioo 0 t, C * ((t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖) := by
            refine setIntegral_mono_on (hi1.sub hi2).norm hint_ioo measurableSet_Ioo fun s hs ↦ ?_
            have hker := ofConv_integralResolventKernel_sub_nonneg
              (markovSemigroup_kernel_spec hb) ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
            have hs1 := summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
              (fun j ↦ hb1 s hs j) n
            have hs2 := summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
              (fun j ↦ hb2 s hs j) n
            dsimp only [D]
            rw [← hs1.tsum_sub hs2]
            have hsm : Summable fun j : ℤ ↦
                (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                  (Multiplicative.ofAdd (n - j)) * (L * ‖u₁ s - u₂ s‖) :=
              summable_ofConv_sub_mul hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
                (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg hL0 (norm_nonneg _))]) n
            calc |∑' j : ℤ, ((integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                    (Multiplicative.ofAdd (n - j)) * shiftedNonlin ρ f (j - c * s) (u₁ s j) -
                  (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                    (Multiplicative.ofAdd (n - j)) * shiftedNonlin ρ f (j - c * s) (u₂ s j))|
                ≤ ∑' j : ℤ, |(integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                    (Multiplicative.ofAdd (n - j)) * shiftedNonlin ρ f (j - c * s) (u₁ s j) -
                  (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                    (Multiplicative.ofAdd (n - j)) * shiftedNonlin ρ f (j - c * s) (u₂ s j)| :=
                  norm_tsum_le_tsum_norm (hs1.sub hs2).norm
              _ ≤ ∑' j : ℤ, (integralResolventKernel (b - ρ • 1) β (t - s)).ofConv
                    (Multiplicative.ofAdd (n - j)) * (L * ‖u₁ s - u₂ s‖) := by
                  refine (hs1.sub hs2).norm.tsum_le_tsum (fun j ↦ ?_) hsm
                  dsimp only [Real.norm_eq_abs]
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hker (n - j))]
                  refine mul_le_mul_of_nonneg_left ?_ (hker (n - j))
                  have hmvt := abs_shiftedNonlin_sub_le_mvt hγ (hfC1 (j - c * s))
                    (hfConc (j - c * s)) (hρ (j - c * s))
                    ((mem_LSet_iff γ (u₁ s)).mp (hu₁_mem s hs.1.le) j)
                    ((mem_LSet_iff γ (u₂ s)).mp (hu₂_mem s hs.1.le) j)
                  have hcoord : |u₁ s j - u₂ s j| ≤ ‖u₁ s - u₂ s‖ := by
                    simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
                      lp.norm_apply_le_norm (by simp) (u₁ s - u₂ s) j
                  calc |shiftedNonlin ρ f (j - c * s) (u₁ s j) -
                          shiftedNonlin ρ f (j - c * s) (u₂ s j)|
                      ≤ (ρ + derivWithin (f (j - c * s)) (Set.Icc 0 γ) 0) * |u₁ s j - u₂ s j| :=
                        hmvt
                    _ ≤ L * ‖u₁ s - u₂ s‖ := mul_le_mul (hL_bound _) hcoord (abs_nonneg _) hL0
              _ = (L * ‖u₁ s - u₂ s‖) * scalarIntegralResolvent β ρ (t - s) :=
                  tsum_ofConv_sub_mul_const hb ρ hβ0 hβ1 (sub_nonneg.mpr hs.2.le)
                    (L * ‖u₁ s - u₂ s‖) n
              _ ≤ (L * ‖u₁ s - u₂ s‖) * ((t - s) ^ (β - 1) / Real.Gamma β) :=
                  mul_le_mul_of_nonneg_left
                    (scalarIntegralResolvent_le_rpow_div_gamma hβ0 hβ1 hρ0.le
                      (sub_pos.mpr hs.2))
                    (mul_nonneg hL0 (norm_nonneg _))
              _ = C * ((t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖) := by dsimp only [C]; ring
        _ = C * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * ‖u₁ s - u₂ s‖ := by
            rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hpos.le]

/-- Equality $v(t) = w(t)$ for all $t \ge 0$ between the lower and upper monotone limits under a
uniform upper Lipschitz bound on $\partial_s f(x, 0)$. -/
theorem lowerLimit_eq_upperLimit {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {t : ℝ} (ht : 0 ≤ t) :
    lowerLimit b ρ β c f φ t = upperLimit b ρ β c γ f φ t :=
  shiftedMildCoord_unique_of_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 φ
    (fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    (fun _ hs ↦ upperLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    (fun j ↦ aestronglyMeasurable_coord_of_continuousOn
      (continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ) j)
    (fun j ↦ aestronglyMeasurable_coord_of_continuousOn
      (continuousOn_upperLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ) j)
    (fun _ hs ↦
      lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    (fun _ hs ↦
      upperLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
    t ht

/-- Theorem 3.3 (`\label{MainTheorem}`): existence and uniqueness of a continuous
$\mathcal{L}_\gamma$-valued coordinatewise mild solution on $[0, \infty)$ for
$\varphi \in \mathcal{L}_\gamma$. -/
theorem existsUnique_shiftedMildCoord_of_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = shiftedMildCoord b ρ β c f φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = shiftedMildCoord b ρ β c f φ u' t) →
        ∀ t ≥ 0, u' t = u t) :=
  ⟨lowerLimit b ρ β c f φ,
    fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs,
    continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ,
    fun _ hs ↦
      lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs,
    fun _ hu'_mem hu'_meas hu'_eq t ht ↦
      shiftedMildCoord_unique_of_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
        hLip0 φ hu'_mem
        (fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
        hu'_meas
        (fun j ↦ aestronglyMeasurable_coord_of_continuousOn
          (continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ) j)
        hu'_eq
        (fun _ hs ↦ lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
          hfγ hφ hs) t ht⟩

end Papers.arxiv_2207_14110
