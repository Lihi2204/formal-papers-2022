module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_11266.GateauxOptimalityBase

import PaperLib.Analysis.ODE.FilippovSignum
import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gâteaux Differentiability and First-Order Optimality for Sliding-Mode Systems

Formalization of Section 5 (Theorems 5.1 and 5.2, Gâteaux gradient formula, and zero-cost converse)
of Alexander Fominyh, *"On differential inclusions arising from some discontinuous systems"*
(`arXiv:2204.11266v2`, `sl_m.tex`) under standard Lean axioms.

## Main declarations

* **Gâteaux gradient of $I(z, c)$**: `totalGradZ`, `totalGradZ_apply`,
  `totalGradZ_eq_zero_of_notMem`, `totalGradZ_eq_zero_iff`, `totalGradC`, `totalGradC_def`,
  `totalGradCLM`, `totalGradCLM_apply`, `theorem_1_gateauxDeriv`.
* **Necessary optimality conditions and zero-cost converse**: `theorem_2_necessary_min`,
  `theorem_2_necessary_min_pointwise`, `theorem_2_necessary_global_min`,
  `totalGrad_eq_zero_of_totalFunctional_eq_zero`,
  `totalGradCLM_eq_zero_of_totalFunctional_eq_zero`.

## Source correspondence

* Section 5 (`arXiv:2204.11266v2`): Gâteaux differentiability and gradient formula for $I(z, c)$
  (Theorem 5.1: `totalGradZ`, `totalGradC`, `totalGradCLM`, `theorem_1_gateauxDeriv`),
  first-order necessary minimum condition $\nabla I(z^*, c^*) = 0$ (Theorem 5.2:
  `theorem_2_necessary_min`, `theorem_2_necessary_min_pointwise`,
  `theorem_2_necessary_global_min`), and zero-cost converse
  (`totalGrad_eq_zero_of_totalFunctional_eq_zero`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Gâteaux Differentiability and Gradient Formula for $I(z, c)$ -/

section GateauxGradient

private lemma measurable_psiStar {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (ψ₀ : ℝ) (i : Fin n) :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      psiStar hm A aBar ψ₀ i q.1 q.2) := by
  simp only [psiStar_def]
  exact Measurable.ite (measurableSet_Ioi.preimage (continuous_hCoord hm A aBar i).measurable)
    (Measurable.ite (measurableSet_Ioi.preimage (continuous_uCoord A i).measurable)
      measurable_const measurable_const)
    measurable_const

private lemma measurable_supportGradX_comp {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (i : Fin n)
    {α : Type*} [MeasurableSpace α] {ψ : α → ℝ} (hψ : Measurable ψ)
    {x : α → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    Measurable (fun a ↦ supportGradX hm A aBar i (ψ a) (x a)) := by
  have hm_sgn : Measurable (fun a ↦
      (WithLp.toLp 2 (fun j : Fin n ↦ ODE.scalarSgn (x a j)) : EuclideanSpace ℝ (Fin n))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ ?_)
    have hxj : Measurable (fun a ↦ x a j) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.comp hx
    simp only [ODE.scalarSgn_def]
    exact Measurable.ite (measurableSet_Ioi.preimage hxj) measurable_const
      (Measurable.ite (measurableSet_Iio.preimage hxj) measurable_const measurable_const)
  simp only [supportGradX_def]
  split_ifs
  · exact (hψ.smul measurable_const).add
      ((measurable_const.mul (continuous_abs.measurable.comp hψ)).smul hm_sgn)
  · exact hψ.smul measurable_const

lemma aestronglyMeasurable_phiAdjoint {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (ψ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (z : PiecewiseContOn n T) (i : Fin n) :
    AEStronglyMeasurable (fun τ ↦
      hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
        supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ)) volume :=
  (((continuous_hCoord hm A aBar i).measurable.smul
    (measurable_supportGradX_comp hm A aBar i (measurable_psiStar hm A aBar ψ₀ i)
      continuous_fst.measurable)).comp_aemeasurable
    ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk
      (piecewiseContOn_aestronglyMeasurable z)).aemeasurable).aestronglyMeasurable

lemma bdd_phiAdjoint {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (ψ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (z : PiecewiseContOn n T) (i : Fin n) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T,
      ‖hCoord hm A aBar i (trajectory x₀ z t) (z t) •
        supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t)) (trajectory x₀ z t)‖ ≤ C := by
  obtain ⟨M, hM_nn, hM⟩ := norm_comp_bdd_on_Icc (fun q ↦ hCoord hm A aBar i q.1 q.2)
    (continuous_hCoord hm A aBar i) (continuous_trajectory x₀ z) z.exists_norm_le T
  let Mψ : ℝ := max 1 |ψ₀|
  let Ms : ℝ := Mψ * ‖rowVec A i‖ +
    (if h : (i : ℕ) < m then |aBar ⟨i, h⟩| * Mψ * Real.sqrt n else 0)
  refine ⟨M * Ms, fun t ht ↦ ?_⟩
  have hs_le : ‖supportGradX hm A aBar i
      (psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t)) (trajectory x₀ z t)‖ ≤ Ms := by
    refine (norm_supportGradX_le hm A aBar i _ _).trans ?_
    have hψ := abs_psiStar_le hm A aBar ψ₀ i (trajectory x₀ z t) (z t)
    dsimp only [Ms]; split_ifs with h <;> gcongr
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hM t ht) hs_le (norm_nonneg _) hM_nn

lemma continuous_omegaAdjoint {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) (i : Fin m) :
    Continuous (fun τ ↦
      (s (trajectory x₀ z τ) c i) • gradient (fun y ↦ s y c i) (trajectory x₀ z τ)) :=
  ((contDiff_s_coord hs i).continuous.comp
    ((continuous_trajectory x₀ z).prodMk continuous_const)).smul
    ((continuous_grad_s hs i).1.comp ((continuous_trajectory x₀ z).prodMk continuous_const))

/-- The $z$-component $\nabla_z I(z, c) \in P_n[0, T]$ of the Gâteaux gradient of $I(z, c)$,
vanishing outside $[0, T]$. -/
noncomputable def totalGradZ {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) : PiecewiseContOn n T :=
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ ∑ i : Fin n,
      (hCoord hm A aBar i q.1 q.2 * psiStar hm A aBar ψ₀ i q.1 q.2) •
        EuclideanSpace.single i (1 : ℝ)
  let hG : Continuous G := continuous_finset_sum' Finset.univ _ fun i _ ↦
    (continuous_hCoord_mul_psiStar hm A haBar ψ₀ i).smul continuous_const
  let p1 : PiecewiseContOn n T :=
    mkIndicatorPiecewise G hG (trajectory x₀ z) (continuous_trajectory x₀ z) z
  let p2 : PiecewiseContOn n T :=
    PiecewiseContOn.ofContinuousOn
      (fun t ↦ ∑ i : Fin n, ∫ τ in t..T,
        hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
          supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ))
      (continuousOn_finset_sum' Finset.univ _ (Set.Icc 0 T) fun i _ ↦
        continuousOn_tail_integral
          (aestronglyMeasurable_phiAdjoint hm A aBar ψ₀ x₀ z i)
          (bdd_phiAdjoint hm A aBar ψ₀ x₀ z i))
  let p3Val : EuclideanSpace ℝ (Fin n) :=
    ∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) • EuclideanSpace.single j (1 : ℝ)
  let p3 : PiecewiseContOn n T :=
    PiecewiseContOn.ofContinuousOn (fun _ ↦ p3Val) continuousOn_const
  let p4 : PiecewiseContOn n T :=
    PiecewiseContOn.ofContinuousOn
      (fun t ↦ ∑ i : Fin m, ∫ τ in t..T,
        (s (trajectory x₀ z τ) c i) • gradient (fun y ↦ s y c i) (trajectory x₀ z τ))
      (continuousOn_finset_sum' Finset.univ _ (Set.Icc 0 T) fun i _ ↦
        continuousOn_tail_integral
          (continuous_omegaAdjoint x₀ hs z c i).aestronglyMeasurable
          (continuous_bdd_on_Icc (continuous_omegaAdjoint x₀ hs z c i) T))
  p1 - p2 + p3 + p4

/-- Pointwise evaluation of `totalGradZ` on $[0, T]$. -/
theorem totalGradZ_apply {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c t =
      (∑ i : Fin n,
        (hCoord hm A aBar i (trajectory x₀ z t) (z t) *
          psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t)) •
          EuclideanSpace.single i (1 : ℝ)) -
      (∑ i : Fin n, ∫ τ in t..T,
        hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
          supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ)) +
      (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) •
        EuclideanSpace.single j (1 : ℝ)) +
      (∑ i : Fin m, ∫ τ in t..T,
        (s (trajectory x₀ z τ) c i) • gradient (fun y ↦ s y c i) (trajectory x₀ z τ)) := by
  rw [totalGradZ, PiecewiseContOn.add_apply, PiecewiseContOn.add_apply,
    PiecewiseContOn.sub_apply, mkIndicatorPiecewise_apply _ _ _ _ _ ht,
    PiecewiseContOn.ofContinuousOn_apply _ _ ht,
    PiecewiseContOn.ofContinuousOn_apply _ _ ht,
    PiecewiseContOn.ofContinuousOn_apply _ _ ht]

/-- `totalGradZ` vanishes outside $[0, T]$. -/
theorem totalGradZ_eq_zero_of_notMem {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l))
    {t : ℝ} (ht : t ∉ Set.Icc 0 T) :
    totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c t = 0 :=
  (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c).eq_zero_of_notMem t ht

/-- Equivalence between `totalGradZ = 0` in $P_n[0, T]$ and pointwise vanishing on $[0, T]$. -/
theorem totalGradZ_eq_zero_iff {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c = 0 ↔
      ∀ t ∈ Set.Icc 0 T, totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c t = 0 := by
  refine ⟨fun h t _ ↦ by rw [h, PiecewiseContOn.zero_apply], fun h ↦ ?_⟩
  ext1 t; rw [PiecewiseContOn.zero_apply]
  by_cases ht : t ∈ Set.Icc 0 T
  · exact h t ht
  · exact totalGradZ_eq_zero_of_notMem hm A aBar haBar ψ₀ x₀ xT J s hs T z c ht

/-- The $c$-component $\nabla_c I(z, c) \in \mathbb{R}^\ell$ of the Gâteaux gradient of $I(z, c)$.
-/
noncomputable def totalGradC {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin l) :=
  ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
    (s (trajectory x₀ z t) c i) • gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c

/-- Definitional unfolding of `totalGradC`. -/
theorem totalGradC_def {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    totalGradC x₀ s T z c =
      ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        (s (trajectory x₀ z t) c i) • gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c := rfl

/-- Bundled continuous linear functional representing the Gâteaux derivative of $I$ at $(z, c)$
on `WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin l))`. -/
noncomputable def totalGradCLM {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin l)) →L[ℝ] ℝ :=
  (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c).toDualCLM.comp
      (WithLp.fstL 2 ℝ (PiecewiseContOn n T) (EuclideanSpace ℝ (Fin l))) +
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l)) (totalGradC x₀ s T z c)).comp
      (WithLp.sndL 2 ℝ (PiecewiseContOn n T) (EuclideanSpace ℝ (Fin l)))

/-- Evaluation of `totalGradCLM` on `(v, dc)`. -/
@[simp]
theorem totalGradCLM_apply {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l))
    (v : PiecewiseContOn n T) (dc : EuclideanSpace ℝ (Fin l)) :
    totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T z c (WithLp.toLp 2 (v, dc)) =
      (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c).l2Inner v +
        inner ℝ (totalGradC x₀ s T z c) dc := by
  simp [totalGradCLM]

private lemma intervalIntegrable_inner_comp_continuous {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : Continuous G) (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x)
    (z v : PiecewiseContOn n T) :
    IntervalIntegrable (fun τ ↦ inner ℝ (G (x τ, z τ)) (v τ)) volume 0 T := by
  refine ((mkIndicatorPiecewise G hG x hx z).intervalIntegrable_inner v).congr fun τ hτ ↦ ?_
  rw [uIoc_of_le hT] at hτ
  change inner ℝ (Set.indicator (Set.Icc 0 T) (fun t ↦ G (x t, z t)) τ) (v τ) = _
  rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ)]

private lemma totalGradZ_l2Inner {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 ≤ T) (z v : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T z c).l2Inner v =
      (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        inner ℝ ((hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
          psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) •
            EuclideanSpace.single i (1 : ℝ)) (v τ)) -
      (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        inner ℝ (∫ σ in τ..T,
          hCoord hm A aBar i (trajectory x₀ z σ) (z σ) •
            supportGradX hm A aBar i
              (psiStar hm A aBar ψ₀ i (trajectory x₀ z σ) (z σ)) (trajectory x₀ z σ)) (v τ)) +
      (∑ j ∈ J, ∫ τ in (0 : ℝ)..T,
        inner ℝ ((x₀ j + (∫ σ in (0 : ℝ)..T, z σ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (v τ)) +
      (∑ i : Fin m, ∫ τ in (0 : ℝ)..T,
        inner ℝ (∫ σ in τ..T,
          (s (trajectory x₀ z σ) c i) •
            gradient (fun y ↦ s y c i) (trajectory x₀ z σ)) (v τ)) := by
  have hp1_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦
      inner ℝ ((hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
        psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) •
          EuclideanSpace.single i (1 : ℝ)) (v τ)) volume 0 T := fun i ↦
    intervalIntegrable_inner_comp_continuous hT
      (fun q ↦ (hCoord hm A aBar i q.1 q.2 * psiStar hm A aBar ψ₀ i q.1 q.2) •
        EuclideanSpace.single i (1 : ℝ))
      ((continuous_hCoord_mul_psiStar hm A haBar ψ₀ i).smul continuous_const)
      (trajectory x₀ z) (continuous_trajectory x₀ z) z v
  have hp2_cont : ContinuousOn (fun t ↦ ∑ i : Fin n, ∫ σ in t..T,
      hCoord hm A aBar i (trajectory x₀ z σ) (z σ) •
        supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i (trajectory x₀ z σ) (z σ))
          (trajectory x₀ z σ)) (Set.Icc 0 T) :=
    continuousOn_finset_sum' Finset.univ _ (Set.Icc 0 T) fun i _ ↦
      continuousOn_tail_integral (aestronglyMeasurable_phiAdjoint hm A aBar ψ₀ x₀ z i)
        (bdd_phiAdjoint hm A aBar ψ₀ x₀ z i)
  have hp4_cont : ContinuousOn (fun t ↦ ∑ i : Fin m, ∫ σ in t..T,
      (s (trajectory x₀ z σ) c i) • gradient (fun y ↦ s y c i) (trajectory x₀ z σ))
      (Set.Icc 0 T) :=
    continuousOn_finset_sum' Finset.univ _ (Set.Icc 0 T) fun i _ ↦
      continuousOn_tail_integral (continuous_omegaAdjoint x₀ hs z c i).aestronglyMeasurable
        (continuous_bdd_on_Icc (continuous_omegaAdjoint x₀ hs z c i) T)
  have hp2_eq := l2Inner_ofContinuousOn_finset_sum hT Finset.univ _
    (fun i _ ↦ continuousOn_tail_integral (aestronglyMeasurable_phiAdjoint hm A aBar ψ₀ x₀ z i)
      (bdd_phiAdjoint hm A aBar ψ₀ x₀ z i)) hp2_cont v
  have hp3_eq := l2Inner_ofContinuousOn_finset_sum hT J
    (fun j _ ↦ (x₀ j + (∫ σ in (0 : ℝ)..T, z σ j) - xT j) • EuclideanSpace.single j (1 : ℝ))
    (fun _ _ ↦ continuousOn_const) continuousOn_const v
  have hp4_eq := l2Inner_ofContinuousOn_finset_sum hT Finset.univ _
    (fun i _ ↦ continuousOn_tail_integral
      (continuous_omegaAdjoint x₀ hs z c i).aestronglyMeasurable
      (continuous_bdd_on_Icc (continuous_omegaAdjoint x₀ hs z c i) T)) hp4_cont v
  rw [totalGradZ, l2Inner_add_left, l2Inner_add_left, l2Inner_sub_left, hp2_eq, hp3_eq, hp4_eq]
  congr 1; congr 1; congr 1
  rw [l2Inner_eq, ← intervalIntegral_finset_sum Finset.univ
    (fun i τ ↦ inner ℝ ((hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
      psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) •
        EuclideanSpace.single i (1 : ℝ)) (v τ)) 0 T (fun i _ ↦ hp1_int i)]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hT]
  refine Eventually.of_forall fun τ hτ ↦ ?_
  change inner ℝ (Set.indicator (Set.Icc 0 T) _ τ) (v τ) = _
  rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ), sum_inner]

private lemma hasDerivAt_half_hCoord_sq_integral {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Fin n)
    {x y z v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : Continuous x) (hy_cont : Continuous y)
    (hz_meas : AEStronglyMeasurable z volume) (hv_meas : AEStronglyMeasurable v volume)
    (hz_bdd : ∃ C : ℝ, ∀ τ, ‖z τ‖ ≤ C) (hv_bdd : ∃ C : ℝ, ∀ τ, ‖v τ‖ ≤ C)
    (h_ae : ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 T → ∀ j : Fin n, x τ j ≠ 0) :
    HasDerivAt
      (fun α : ℝ ↦ ∫ τ in (0 : ℝ)..T,
        (1 / 2 : ℝ) * hCoord hm A aBar i (x τ + α • y τ) (z τ + α • v τ) ^ 2)
      (∫ τ in (0 : ℝ)..T,
        hCoord hm A aBar i (x τ) (z τ) *
          (psiStar hm A aBar ψ₀ i (x τ) (z τ) * v τ i -
            inner ℝ (supportGradX hm A aBar i
              (psiStar hm A aBar ψ₀ i (x τ) (z τ)) (x τ)) (y τ))) 0 := by
  obtain ⟨Cx, hCx⟩ := continuous_bdd_on_Icc hx_cont T
  obtain ⟨Cy, hCy⟩ := continuous_bdd_on_Icc hy_cont T
  obtain ⟨Cz, hCz⟩ := hz_bdd
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨K, hK⟩ := lipschitzWith_hCoord hm A aBar i
  let R : ℝ := max (max Cx 0 + max Cy 0) (max Cz 0 + max Cv 0)
  obtain ⟨Ch, hCh⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) R).image
      (continuous_hCoord hm A aBar i)).isBounded.exists_norm_le
  let M : ℝ := max Ch 0
  let B : ℝ := M * (K : ℝ) * max (max Cy 0) (max Cv 0)
  have hM_nn : 0 ≤ M := le_max_right Ch 0
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hM_nn K.2) (le_max_of_le_left (le_max_right Cy 0))
  have hbd : ∀ τ ∈ Set.Icc 0 T, ∀ α : ℝ, |α| ≤ 1 →
      hCoord hm A aBar i (x τ + α • y τ) (z τ + α • v τ) ≤ M := by
    intro τ hτ α hα
    have hmem : (x τ + α • y τ, z τ + α • v τ) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
      have h1 : ‖x τ + α • y τ‖ ≤ max Cx 0 + max Cy 0 := by
        refine (norm_add_le _ _).trans (add_le_add ((hCx τ hτ).trans (le_max_left Cx 0)) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hα ((hCy τ hτ).trans (le_max_left Cy 0))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖z τ + α • v τ‖ ≤ max Cz 0 + max Cv 0 := by
        refine (norm_add_le _ _).trans (add_le_add ((hCz τ).trans (le_max_left Cz 0)) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hα ((hCv τ).trans (le_max_left Cv 0))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
    have hnorm : ‖hCoord hm A aBar i (x τ + α • y τ) (z τ + α • v τ)‖ ≤ M :=
      (hCh _ ⟨_, hmem, rfl⟩).trans (le_max_left Ch 0)
    rw [Real.norm_eq_abs] at hnorm; exact (le_abs_self _).trans hnorm
  let F : ℝ → ℝ → ℝ := fun α τ ↦
    (1 / 2 : ℝ) * hCoord hm A aBar i (x τ + α • y τ) (z τ + α • v τ) ^ 2
  let F' : ℝ → ℝ := fun τ ↦
    hCoord hm A aBar i (x τ) (z τ) *
      (psiStar hm A aBar ψ₀ i (x τ) (z τ) * v τ i -
        inner ℝ (supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i (x τ) (z τ)) (x τ)) (y τ))
  have hF_meas : ∀ᶠ α in 𝓝 (0 : ℝ), AEStronglyMeasurable (F α) (volume.restrict (Set.uIoc 0 T)) :=
    Eventually.of_forall fun α ↦
      ((((continuous_hCoord hm A aBar i).measurable.comp_aemeasurable
        ((hx_cont.add (hy_cont.const_smul α)).aestronglyMeasurable.prodMk
          (hz_meas.add (hv_meas.const_smul α))).aemeasurable).pow_const 2).const_mul
        (1 / 2 : ℝ)).aestronglyMeasurable.restrict
  have hF_int : IntervalIntegrable (F 0) volume 0 T := by
    have hmeas0 : AEStronglyMeasurable (F 0) volume :=
      (((((continuous_hCoord hm A aBar i).measurable.comp_aemeasurable
        (hx_cont.aestronglyMeasurable.prodMk hz_meas).aemeasurable).pow_const 2).const_mul
        (1 / 2 : ℝ)).aestronglyMeasurable).congr (Eventually.of_forall fun τ ↦ by simp [F])
    refine intervalIntegrable_of_bound_Icc hT (F 0) hmeas0 ((1 / 2 : ℝ) * M ^ 2) fun τ hτ ↦ ?_
    have hh := hbd τ hτ 0 (by norm_num)
    dsimp only [F]; rw [zero_smul, add_zero, zero_smul, add_zero] at hh ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow,
      abs_of_nonneg (hCoord_nonneg hm A aBar i _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hCoord_nonneg hm A aBar i _ _) hh 2)
      (by norm_num)
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Set.uIoc 0 T)) := by
    let Q := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    have hG'_meas : Measurable (fun q : Q ↦
        hCoord hm A aBar i q.1.1 q.1.2 *
          (psiStar hm A aBar ψ₀ i q.1.1 q.1.2 * q.2.2 i -
            inner ℝ (supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i q.1.1 q.1.2) q.1.1)
              q.2.1)) :=
      ((continuous_hCoord hm A aBar i).comp continuous_fst).measurable.mul
        (((measurable_psiStar hm A aBar ψ₀ i).comp continuous_fst.measurable |>.mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
            continuous_snd.snd).measurable).sub
          (continuous_inner.measurable.comp
            ((measurable_supportGradX_comp hm A aBar i
              ((measurable_psiStar hm A aBar ψ₀ i).comp continuous_fst.measurable)
              (continuous_fst.comp continuous_fst).measurable).prodMk
              (continuous_fst.comp continuous_snd).measurable)))
    exact (hG'_meas.comp_aemeasurable ((hx_cont.aestronglyMeasurable.prodMk hz_meas).prodMk
      (hy_cont.aestronglyMeasurable.prodMk hv_meas)).aemeasurable).aestronglyMeasurable.restrict
  have h_lipsch : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc 0 T →
      LipschitzOnWith (Real.nnabs ((fun _ : ℝ ↦ B) τ)) (fun α ↦ F α τ) (Metric.ball 0 1) := by
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [uIoc_of_le hT] at hτ
    have hτ_icc := Set.Ioc_subset_Icc_self hτ
    refine LipschitzOnWith.of_dist_le_mul fun α₁ hα₁ α₂ hα₂ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα₁ hα₂
    set u₁ := hCoord hm A aBar i (x τ + α₁ • y τ) (z τ + α₁ • v τ)
    set u₂ := hCoord hm A aBar i (x τ + α₂ • y τ) (z τ + α₂ • v τ)
    have hdiff_h : |u₁ - u₂| ≤ (K : ℝ) * max (max Cy 0) (max Cv 0) * |α₁ - α₂| := by
      have hlip := hK.dist_le_mul
        (x τ + α₁ • y τ, z τ + α₁ • v τ) (x τ + α₂ • y τ, z τ + α₂ • v τ)
      change |u₁ - u₂| ≤ (K : ℝ) * dist _ _ at hlip
      have hsub1 : (x τ + α₁ • y τ) - (x τ + α₂ • y τ) = (α₁ - α₂) • y τ := by rw [sub_smul]; abel
      have hsub2 : (z τ + α₁ • v τ) - (z τ + α₂ • v τ) = (α₁ - α₂) • v τ := by rw [sub_smul]; abel
      have hdist : dist (x τ + α₁ • y τ, z τ + α₁ • v τ) (x τ + α₂ • y τ, z τ + α₂ • v τ) ≤
          max (max Cy 0) (max Cv 0) * |α₁ - α₂| := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hsub1, hsub2,
          norm_smul, norm_smul, Real.norm_eq_abs]
        calc max (|α₁ - α₂| * ‖y τ‖) (|α₁ - α₂| * ‖v τ‖)
            ≤ max (|α₁ - α₂| * max Cy 0) (|α₁ - α₂| * max Cv 0) := max_le_max
              (mul_le_mul_of_nonneg_left ((hCy τ hτ_icc).trans (le_max_left Cy 0)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left ((hCv τ).trans (le_max_left Cv 0)) (abs_nonneg _))
          _ = |α₁ - α₂| * max (max Cy 0) (max Cv 0) :=
            (mul_max_of_nonneg _ _ (abs_nonneg _)).symm
          _ = max (max Cy 0) (max Cv 0) * |α₁ - α₂| := mul_comm _ _
      exact hlip.trans ((mul_le_mul_of_nonneg_left hdist K.2).trans_eq (mul_assoc _ _ _).symm)
    have hsum_h : |u₁ + u₂| ≤ 2 * M := by
      rw [abs_of_nonneg
        (add_nonneg (hCoord_nonneg hm A aBar i _ _) (hCoord_nonneg hm A aBar i _ _))]
      linarith [hbd τ hτ_icc α₁ hα₁.le, hbd τ hτ_icc α₂ hα₂.le]
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hB_nn]
    change |(1 / 2 : ℝ) * u₁ ^ 2 - (1 / 2 : ℝ) * u₂ ^ 2| ≤ B * |α₁ - α₂|
    have hfac : (1 / 2 : ℝ) * u₁ ^ 2 - (1 / 2 : ℝ) * u₂ ^ 2 =
        (1 / 2 : ℝ) * (u₁ + u₂) * (u₁ - u₂) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |u₁ + u₂| * |u₁ - u₂|
        ≤ (1 / 2 : ℝ) * (2 * M) * ((K : ℝ) * max (max Cy 0) (max Cv 0) * |α₁ - α₂|) := by gcongr
      _ = B * |α₁ - α₂| := by dsimp [B]; ring
  have h_diff : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc 0 T → HasDerivAt (fun α ↦ F α τ) (F' τ) 0 := by
    filter_upwards [h_ae] with τ hτ_ne hτ_ioc
    rw [uIoc_of_le hT] at hτ_ioc; dsimp only [F, F']
    exact hasDerivAt_half_hCoord_sq_comp hm A haBar ψ₀ i
      (hτ_ne (Set.Ioc_subset_Icc_self hτ_ioc)) (y τ) (v τ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun _ : ℝ ↦ B) (Metric.ball_mem_nhds 0 zero_lt_one)
    hF_meas hF_int hF'_meas h_lipsch intervalIntegrable_const h_diff).2

private lemma hasDerivAt_phiFunctional_line {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    {z : PiecewiseContOn n T} (hiso : HasIsolatedZerosOn T (trajectory x₀ z))
    (v : PiecewiseContOn n T) :
    HasDerivAt (fun α : ℝ ↦ phiFunctional hm A aBar x₀ T (z + α • v))
      (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ) * v τ i -
            inner ℝ (supportGradX hm A aBar i
              (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ))
              (trajectory 0 v τ))) 0 := by
  have hphi_eq : (fun α : ℝ ↦ phiFunctional hm A aBar x₀ T (z + α • v)) =
      fun α : ℝ ↦ ∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        (1 / 2 : ℝ) * hCoord hm A aBar i
          (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2 := by
    ext α; rw [phiFunctional_def]
    have hcongr : (∫ τ in (0 : ℝ)..T,
        hNormSq hm A aBar (trajectory x₀ (z + α • v) τ) ((z + α • v) τ)) =
        ∫ τ in (0 : ℝ)..T, ∑ i : Fin n,
          hCoord hm A aBar i (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2 :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [hNormSq_def, trajectory_add_smul x₀ z v α τ, PiecewiseContOn.add_apply,
          PiecewiseContOn.smul_apply]
    obtain ⟨Cz, hCz⟩ := z.exists_norm_le
    obtain ⟨Cv, hCv⟩ := v.exists_norm_le
    have hzv_bdd : ∀ τ, ‖z τ + α • v τ‖ ≤ Cz + |α| * Cv := fun τ ↦ by
      refine (norm_add_le _ _).trans (add_le_add (hCz τ) ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCv τ) (abs_nonneg α)
    have hint_coord : ∀ i : Fin n, IntervalIntegrable
        (fun τ ↦ hCoord hm A aBar i
          (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2) volume 0 T := by
      intro i
      obtain ⟨M, _, hM⟩ := norm_comp_bdd_on_Icc (fun q ↦ hCoord hm A aBar i q.1 q.2)
        (continuous_hCoord hm A aBar i)
        ((continuous_trajectory x₀ z).add ((continuous_trajectory 0 v).const_smul α))
        ⟨Cz + |α| * Cv, hzv_bdd⟩ T
      have hmeas : AEStronglyMeasurable
          (fun τ ↦ hCoord hm A aBar i
            (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2) volume :=
        (((continuous_hCoord hm A aBar i).pow 2).measurable.comp_aemeasurable
          (((continuous_trajectory x₀ z).add
            ((continuous_trajectory 0 v).const_smul α)).aestronglyMeasurable.prodMk
            ((piecewiseContOn_aestronglyMeasurable z).add
              ((piecewiseContOn_aestronglyMeasurable v).const_smul
                α))).aemeasurable).aestronglyMeasurable
      refine intervalIntegrable_of_bound_Icc hT _ hmeas (M ^ 2) fun τ hτ ↦ ?_
      have hh : hCoord hm A aBar i
          (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ≤ M := by
        have h1 := hM τ hτ; rw [Real.norm_eq_abs] at h1; exact (le_abs_self _).trans h1
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hCoord_nonneg hm A aBar i _ _)]
      exact pow_le_pow_left₀ (hCoord_nonneg hm A aBar i _ _) hh 2
    have hsum_int : (∫ τ in (0 : ℝ)..T, ∑ i : Fin n,
        hCoord hm A aBar i (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2) =
        ∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
          hCoord hm A aBar i (trajectory x₀ z τ + α • trajectory 0 v τ) (z τ + α • v τ) ^ 2 :=
      intervalIntegral_finset_sum Finset.univ _ 0 T (fun i _ ↦ hint_coord i)
    change (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T,
      hNormSq hm A aBar (trajectory x₀ (z + α • v) τ) ((z + α • v) τ)) = _
    rw [hcongr, hsum_int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  rw [hphi_eq]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_half_hCoord_sq_integral hm A aBar haBar ψ₀ hT i
      (continuous_trajectory x₀ z) (continuous_trajectory 0 v)
      (piecewiseContOn_aestronglyMeasurable z) (piecewiseContOn_aestronglyMeasurable v)
      z.exists_norm_le v.exists_norm_le hiso.ae_ne_zero

private lemma hasDerivAt_chiFunctional_line {n : ℕ}
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ}
    (z v : PiecewiseContOn n T) :
    HasDerivAt (fun α : ℝ ↦ chiFunctional x₀ xT J T (z + α • v))
      (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) *
        (∫ τ in (0 : ℝ)..T, v τ j)) 0 := by
  have hchi_eq : (fun α : ℝ ↦ chiFunctional x₀ xT J T (z + α • v)) =
      fun α : ℝ ↦ ∑ j ∈ J, (1 / 2 : ℝ) *
        ((x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) + α * (∫ τ in (0 : ℝ)..T, v τ j)) ^ 2 := by
    ext α; rw [chiFunctional_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htr := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) (trajectory_add_smul 0 z v α T)
    change (trajectory 0 (z + α • v) T) j = (trajectory 0 z T + α • trajectory 0 v T) j at htr
    rw [trajectory_apply_eq, PiLp.add_apply, PiLp.smul_apply, trajectory_apply_eq,
      trajectory_apply_eq, PiLp.zero_apply, zero_add, zero_add, zero_add, smul_eq_mul] at htr
    rw [htr]; ring_nf
  rw [hchi_eq]
  refine HasDerivAt.fun_sum (u := J) fun j _ ↦ ?_
  have hlin : HasDerivAt
      (fun α : ℝ ↦ (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) + α * (∫ τ in (0 : ℝ)..T, v τ j))
      (∫ τ in (0 : ℝ)..T, v τ j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ τ in (0 : ℝ)..T, v τ j)).const_add
      (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j)
  exact ((hlin.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by
    simp only [zero_mul, add_zero, Nat.cast_ofNat]; ring)

private lemma hasDerivAt_omegaFunctional_line {n m l : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 ≤ T)
    (z v : PiecewiseContOn n T) (c dc : EuclideanSpace ℝ (Fin l)) :
    HasDerivAt (fun α : ℝ ↦ omegaFunctional x₀ s T (z + α • v) (c + α • dc))
      ((∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        inner ℝ ((s (trajectory x₀ z t) c i) •
          gradient (fun y ↦ s y c i) (trajectory x₀ z t)) (trajectory 0 v t)) +
       inner ℝ (totalGradC x₀ s T z c) dc) 0 := by
  have homega_eq : (fun α : ℝ ↦ omegaFunctional x₀ s T (z + α • v) (c + α • dc)) =
      fun α : ℝ ↦ ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        (1 / 2 : ℝ) * (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2 := by
    ext α; rw [omegaFunctional_def]
    have hcongr : (∫ t in (0 : ℝ)..T, ‖s (trajectory x₀ (z + α • v) t) (c + α • dc)‖ ^ 2) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin m,
          (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [trajectory_add_smul x₀ z v α t, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hint_i : ∀ i : Fin m, IntervalIntegrable
        (fun t ↦ (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2)
        volume 0 T := fun i ↦
      (((contDiff_s_coord hs i).continuous.comp
        (((continuous_trajectory x₀ z).add ((continuous_trajectory 0 v).const_smul α)).prodMk
          continuous_const)).pow 2).intervalIntegrable 0 T
    change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖s (trajectory x₀ (z + α • v) t) (c + α • dc)‖ ^ 2) = _
    rw [hcongr, intervalIntegral_finset_sum Finset.univ
      (fun i t ↦ (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2)
      0 T (fun i _ ↦ hint_i i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  rw [homega_eq]
  have hsum_deriv : HasDerivAt
      (fun α : ℝ ↦ ∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        (1 / 2 : ℝ) * (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2)
      (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        s (trajectory x₀ z t) c i *
          (inner ℝ (gradient (fun x' ↦ s x' c i) (trajectory x₀ z t)) (trajectory 0 v t) +
            inner ℝ (gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) dc)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    let G : ℝ → ℝ → ℝ := fun α t ↦
      (1 / 2 : ℝ) * (s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i) ^ 2
    let G' : ℝ → ℝ → ℝ := fun α t ↦
      s (trajectory x₀ z t + α • trajectory 0 v t) (c + α • dc) i *
        (inner ℝ (gradient (fun x' ↦ s x' (c + α • dc) i)
          (trajectory x₀ z t + α • trajectory 0 v t)) (trajectory 0 v t) +
          inner ℝ (gradient (fun c' ↦ s (trajectory x₀ z t + α • trajectory 0 v t) c' i)
            (c + α • dc)) dc)
    have hG_cont : ∀ α : ℝ, Continuous (G α) := fun α ↦
      continuous_const.mul (((contDiff_s_coord hs i).continuous.comp
        (((continuous_trajectory x₀ z).add ((continuous_trajectory 0 v).const_smul α)).prodMk
          continuous_const)).pow 2)
    have hG'_cont : Continuous (Function.uncurry G') := by
      have harg : Continuous (fun p : ℝ × ℝ ↦
          (trajectory x₀ z p.2 + p.1 • trajectory 0 v p.2, c + p.1 • dc)) :=
        (((continuous_trajectory x₀ z).comp continuous_snd).add
          (continuous_fst.smul ((continuous_trajectory 0 v).comp continuous_snd))).prodMk
          (continuous_const.add (continuous_fst.smul continuous_const))
      exact ((contDiff_s_coord hs i).continuous.comp harg).mul
        ((continuous_inner.comp (((continuous_grad_s hs i).1.comp harg).prodMk
          ((continuous_trajectory 0 v).comp continuous_snd))).add
          (continuous_inner.comp (((continuous_grad_s hs i).2.comp harg).prodMk
            continuous_const)))
    obtain ⟨M, hM⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        hG'_cont.continuousOn).isBounded.exists_norm_le
    have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
        ∀ α ∈ Metric.ball (0 : ℝ) 1, ‖G' α t‖ ≤ M := by
      refine Eventually.of_forall fun t ht α hα ↦ ?_
      rw [uIoc_of_le hT] at ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hα
      exact hM (G' α t) ⟨(α, t), ⟨⟨hα.1.le, hα.2.le⟩, Set.Ioc_subset_Icc_self ht⟩, rfl⟩
    have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
        ∀ α ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun α' ↦ G α' t) (G' α t) α :=
      Eventually.of_forall fun t _ α _ ↦
        (((hasDerivAt_s_coord_line hs i
          (trajectory x₀ z t) (trajectory 0 v t) c dc α).pow 2).const_mul
          (1 / 2 : ℝ)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun α ↦ (hG_cont α).aestronglyMeasurable.restrict)
      ((hG_cont 0).intervalIntegrable 0 T)
      (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict
      h_bound intervalIntegrable_const h_diff).2
    simpa [G, G'] using hres
  refine hsum_deriv.congr_deriv ?_
  have hsplit : (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
      s (trajectory x₀ z t) c i *
        (inner ℝ (gradient (fun x' ↦ s x' c i) (trajectory x₀ z t)) (trajectory 0 v t) +
          inner ℝ (gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) dc)) =
      (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        inner ℝ ((s (trajectory x₀ z t) c i) •
          gradient (fun y ↦ s y c i) (trajectory x₀ z t)) (trajectory 0 v t)) +
      (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
        inner ℝ ((s (trajectory x₀ z t) c i) •
          gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) dc) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint1 : IntervalIntegrable (fun t ↦
        inner ℝ ((s (trajectory x₀ z t) c i) •
          gradient (fun y ↦ s y c i) (trajectory x₀ z t)) (trajectory 0 v t)) volume 0 T :=
      (continuous_inner.comp ((continuous_omegaAdjoint x₀ hs z c i).prodMk
        (continuous_trajectory 0 v))).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun t ↦
        inner ℝ ((s (trajectory x₀ z t) c i) •
          gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) dc) volume 0 T :=
      (continuous_inner.comp (((((contDiff_s_coord hs i).continuous.comp
        ((continuous_trajectory x₀ z).prodMk continuous_const)).smul
        ((continuous_grad_s hs i).2.comp
          ((continuous_trajectory x₀ z).prodMk continuous_const)))).prodMk
        continuous_const)).intervalIntegrable (a := 0) (b := T)
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_left, mul_add]
  rw [hsplit]; congr 1
  rw [totalGradC_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_c : IntervalIntegrable (fun t ↦
      (s (trajectory x₀ z t) c i) •
        gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) volume 0 T :=
    (((contDiff_s_coord hs i).continuous.comp
      ((continuous_trajectory x₀ z).prodMk continuous_const)).smul
      ((continuous_grad_s hs i).2.comp
        ((continuous_trajectory x₀ z).prodMk continuous_const))).intervalIntegrable 0 T
  have hdual : inner ℝ dc (∫ t in (0 : ℝ)..T,
      (s (trajectory x₀ z t) c i) • gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) =
      ∫ t in (0 : ℝ)..T, inner ℝ dc
        ((s (trajectory x₀ z t) c i) • gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l)) dc).intervalIntegral_comp_comm
      hint_c).symm
  have hcomm : (∫ t in (0 : ℝ)..T, inner ℝ ((s (trajectory x₀ z t) c i) •
      gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) dc) =
      ∫ t in (0 : ℝ)..T, inner ℝ dc ((s (trajectory x₀ z t) c i) •
      gradient (fun c' ↦ s (trajectory x₀ z t) c' i) c) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [real_inner_comm]
  rw [hcomm, ← hdual, real_inner_comm dc _]

private lemma continuousAt_phiAdjoint_off_finset {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    (z : PiecewiseContOn n T) (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) :
    ∃ F : Finset ℝ, ∀ i : Fin n, ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ),
      ContinuousAt (fun τ ↦ hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
        supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ)) t := by
  obtain ⟨Dz, hDz⟩ := z.exists_finset_continuousOn
  have hZ_fin := hiso.finite_zeroSet (continuousOn_trajectory x₀ z)
  refine ⟨Dz ∪ hZ_fin.toFinset, fun i t ht ↦ ?_⟩
  have ht_Dz : t ∉ (Dz : Set ℝ) := fun h ↦
    ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
  have ht_Z : t ∉ hZ_fin.toFinset := fun h ↦
    ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
  have hx_ne : ∀ j : Fin n, trajectory x₀ z t j ≠ 0 := fun j hj ↦
    ht_Z (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self ht.1, j, hj⟩)
  have hcont_z : ContinuousAt z t := by
    have hopen : IsOpen (Set.Ioo 0 T \ (Dz : Set ℝ)) := isOpen_Ioo.sdiff Dz.finite_toSet.isClosed
    have hsub : Set.Ioo 0 T \ (Dz : Set ℝ) ⊆ Set.Icc 0 T \ (Dz : Set ℝ) :=
      fun τ hτ ↦ ⟨Set.Ioo_subset_Icc_self hτ.1, hτ.2⟩
    exact (hDz t (hsub ⟨ht.1, ht_Dz⟩)).continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds ⟨ht.1, ht_Dz⟩) hsub)
  have hcont_x := (continuous_trajectory x₀ z).continuousAt (x := t)
  have hcont_h : ContinuousAt (fun τ ↦ hCoord hm A aBar i (trajectory x₀ z τ) (z τ)) t :=
    (continuous_hCoord hm A aBar i).continuousAt.comp (hcont_x.prodMk hcont_z)
  rcases eq_or_lt_of_le (hCoord_nonneg hm A aBar i (trajectory x₀ z t) (z t)) with h0 | hpos
  · rw [ContinuousAt, ← h0, zero_smul]
    let C : ℝ := ‖rowVec A i‖ + (if h : (i : ℕ) < m then |aBar ⟨i, h⟩| * Real.sqrt n else 0)
    refine squeeze_zero_norm (a := fun τ ↦
        |hCoord hm A aBar i (trajectory x₀ z τ) (z τ)| * C) (fun τ ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ)‖ ≤ C :=
        (norm_supportGradX_le hm A aBar i _ _).trans_eq (by
          dsimp [C]; rw [abs_psiStar_eq_one hm A aBar hψ₀ i _ _, one_mul]; split_ifs <;> simp)
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · have hlim : Tendsto (fun τ ↦ |hCoord hm A aBar i (trajectory x₀ z τ) (z τ)| * C)
          (𝓝 t) (𝓝 (|0| * C)) := by
        rw [h0]; exact hcont_h.abs.tendsto.mul tendsto_const_nhds
      rw [abs_zero, zero_mul] at hlim; exact hlim
  · have hlt := (hCoord_pos_iff hm A haBar i (trajectory x₀ z t) (z t)).mp hpos
    have hne0 : z t i - inner ℝ (rowVec A i) (trajectory x₀ z t) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hlt; linarith [filippovRadius_nonneg hm haBar i (trajectory x₀ z t)]
    have hcont_u : ContinuousAt
        (fun τ ↦ z τ i - inner ℝ (rowVec A i) (trajectory x₀ z τ)) t :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.continuousAt.comp
        hcont_z).sub (continuousAt_const.inner hcont_x)
    have hev_h : ∀ᶠ τ in 𝓝 t, 0 < hCoord hm A aBar i (trajectory x₀ z τ) (z τ) :=
      hcont_h.eventually (lt_mem_nhds hpos)
    have hev_u : ∀ᶠ τ in 𝓝 t,
        (0 < z τ i - inner ℝ (rowVec A i) (trajectory x₀ z τ) ↔
          0 < z t i - inner ℝ (rowVec A i) (trajectory x₀ z t)) := by
      rcases lt_or_gt_of_ne hne0 with hu_neg | hu_pos
      · exact (hcont_u.eventually (gt_mem_nhds hu_neg)).mono fun τ hτ ↦ by
          simp [not_lt_of_gt hτ, not_lt_of_gt hu_neg]
      · exact (hcont_u.eventually (lt_mem_nhds hu_pos)).mono fun τ hτ ↦ by simp [hτ, hu_pos]
    have hev_sgn : ∀ j : Fin n, ∀ᶠ τ in 𝓝 t,
        ODE.scalarSgn (trajectory x₀ z τ j) = ODE.scalarSgn (trajectory x₀ z t j) := by
      intro j
      have hcont_xj : ContinuousAt (fun τ ↦ trajectory x₀ z τ j) t :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.continuousAt.comp
          hcont_x
      rcases lt_or_gt_of_ne (hx_ne j) with hj_neg | hj_pos
      · exact (hcont_xj.eventually (gt_mem_nhds hj_neg)).mono fun τ hτ ↦ by
          rw [ODE.scalarSgn_of_neg hτ, ODE.scalarSgn_of_neg hj_neg]
      · exact (hcont_xj.eventually (lt_mem_nhds hj_pos)).mono fun τ hτ ↦ by
          rw [ODE.scalarSgn_of_pos hτ, ODE.scalarSgn_of_pos hj_pos]
    have hev_sup : ∀ᶠ τ in 𝓝 t,
        supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ))
          (trajectory x₀ z τ) =
        supportGradX hm A aBar i (psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t))
          (trajectory x₀ z t) := by
      filter_upwards [hev_h, hev_u, eventually_all.mpr hev_sgn] with τ hτ_h hτ_u hτ_sgn
      have hpsi_eq : psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ) =
          psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t) := by
        rw [psiStar_def, psiStar_def]
        by_cases hu : 0 < z t i - inner ℝ (rowVec A i) (trajectory x₀ z t)
        · simp [hτ_h, hpos, hu, hτ_u.mpr hu]
        · have hu' : ¬ (0 < z τ i - inner ℝ (rowVec A i) (trajectory x₀ z τ)) :=
            fun h ↦ hu (hτ_u.mp h)
          simp [hτ_h, hpos, hu, hu']
      rw [hpsi_eq, supportGradX_def, supportGradX_def]
      split_ifs
      · congr 2; ext j; exact hτ_sgn j
      · rfl
    have hsmul : ContinuousAt (fun τ ↦ hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
        supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z t) (z t)) (trajectory x₀ z t)) t :=
      hcont_h.smul continuousAt_const
    refine hsmul.congr_of_eventuallyEq ?_
    filter_upwards [hev_sup] with τ hτ; rw [hτ]

/-- **Gâteaux differentiability and gradient formula for $I(z, c)$**: when $0 \le T$,
$\overline{a}_k \ge 0$, $|\psi_0| = 1$, $s \in C^1$, and the trajectory
$x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ vanishes only at isolated time moments of $[0, T]$,
the functional $I(z, c)$ is Gâteaux differentiable at $(z, c)$ with Gâteaux derivative
`totalGradCLM`. -/
theorem theorem_1_gateauxDeriv {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l))
    (hiso : HasIsolatedZerosOn T (trajectory x₀ z)) :
    HasGateauxDerivAt
      (fun p : WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin l)) ↦
        totalFunctional hm A aBar x₀ xT J s T p.fst p.snd)
      (totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T z c)
      (WithLp.toLp 2 (z, c)) := by
  rw [hasGateauxDerivAt_iff]
  intro w
  let v : PiecewiseContOn n T := w.fst
  let dc : EuclideanSpace ℝ (Fin l) := w.snd
  have hw_eq : w = WithLp.toLp 2 (v, dc) := rfl
  rw [HasLineDerivAt, hw_eq, totalGradCLM_apply]
  have hfun : (fun α : ℝ ↦ totalFunctional hm A aBar x₀ xT J s T
      (WithLp.toLp 2 (z, c) + α • WithLp.toLp 2 (v, dc)).fst
      (WithLp.toLp 2 (z, c) + α • WithLp.toLp 2 (v, dc)).snd) =
      fun α : ℝ ↦ (phiFunctional hm A aBar x₀ T (z + α • v) +
        chiFunctional x₀ xT J T (z + α • v)) +
        omegaFunctional x₀ s T (z + α • v) (c + α • dc) := by
    ext α; rw [totalFunctional_def]; rfl
  rw [hfun]
  have hd_phi := hasDerivAt_phiFunctional_line hm A aBar haBar ψ₀ x₀ hT hiso v
  have hd_chi := hasDerivAt_chiFunctional_line x₀ xT J z v
  have hd_omega := hasDerivAt_omegaFunctional_line x₀ hs hT z v c dc
  refine ((hd_phi.add hd_chi).add hd_omega).congr_deriv ?_
  obtain ⟨F, hw1_cont⟩ :=
    continuousAt_phiAdjoint_off_finset hm A aBar haBar hψ₀ x₀ z hiso
  have hibp_phi : ∀ i : Fin n,
      ∫ τ in (0 : ℝ)..T, inner ℝ (hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
        supportGradX hm A aBar i
          (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ))
        (trajectory 0 v τ) =
      ∫ τ in (0 : ℝ)..T, inner ℝ (∫ σ in τ..T,
        hCoord hm A aBar i (trajectory x₀ z σ) (z σ) •
          supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ z σ) (z σ)) (trajectory x₀ z σ)) (v τ) :=
    fun i ↦ integral_inner_trajectory_zero_eq hT v
      (aestronglyMeasurable_phiAdjoint hm A aBar ψ₀ x₀ z i)
      (bdd_phiAdjoint hm A aBar ψ₀ x₀ z i) (hw1_cont i)
  have hibp_omega : ∀ i : Fin m,
      ∫ τ in (0 : ℝ)..T, inner ℝ ((s (trajectory x₀ z τ) c i) •
        gradient (fun y ↦ s y c i) (trajectory x₀ z τ)) (trajectory 0 v τ) =
      ∫ τ in (0 : ℝ)..T, inner ℝ (∫ σ in τ..T, (s (trajectory x₀ z σ) c i) •
        gradient (fun y ↦ s y c i) (trajectory x₀ z σ)) (v τ) :=
    fun i ↦ integral_inner_trajectory_zero_eq hT v
      (continuous_omegaAdjoint x₀ hs z c i).aestronglyMeasurable
      (continuous_bdd_on_Icc (continuous_omegaAdjoint x₀ hs z c i) T)
      (F := ∅) (fun τ _ ↦ (continuous_omegaAdjoint x₀ hs z c i).continuousAt)
  have hphi_match : (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
      hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
        (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ) * v τ i -
          inner ℝ (supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ))
            (trajectory 0 v τ))) =
      (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        inner ℝ ((hCoord hm A aBar i (trajectory x₀ z τ) (z τ) *
          psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) •
            EuclideanSpace.single i (1 : ℝ)) (v τ)) -
      (∑ i : Fin n, ∫ τ in (0 : ℝ)..T,
        inner ℝ (∫ σ in τ..T,
          hCoord hm A aBar i (trajectory x₀ z σ) (z σ) •
            supportGradX hm A aBar i
              (psiStar hm A aBar ψ₀ i (trajectory x₀ z σ) (z σ)) (trajectory x₀ z σ)) (v τ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hibp_phi i]
    have hint_a := intervalIntegrable_inner_comp_continuous hT
      (fun q ↦ (hCoord hm A aBar i q.1 q.2 * psiStar hm A aBar ψ₀ i q.1 q.2) •
        EuclideanSpace.single i (1 : ℝ))
      ((continuous_hCoord_mul_psiStar hm A haBar ψ₀ i).smul continuous_const)
      (trajectory x₀ z) (continuous_trajectory x₀ z) z v
    obtain ⟨Cb, hCb⟩ := bdd_phiAdjoint hm A aBar ψ₀ x₀ z i
    obtain ⟨Cy, hCy⟩ := continuous_bdd_on_Icc (continuous_trajectory 0 v) T
    have hint_b : IntervalIntegrable (fun τ ↦
        inner ℝ (hCoord hm A aBar i (trajectory x₀ z τ) (z τ) •
          supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ z τ) (z τ)) (trajectory x₀ z τ))
          (trajectory 0 v τ)) volume 0 T :=
      intervalIntegrable_of_bound_Icc hT _
        (continuous_inner.comp_aestronglyMeasurable₂
          ((aestronglyMeasurable_phiAdjoint hm A aBar ψ₀ x₀ z i).indicator measurableSet_Icc)
          (continuous_trajectory 0 v).aestronglyMeasurable)
        (max Cb 0 * max Cy 0) (fun τ hτ ↦ by
          rw [Set.indicator_of_mem hτ]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul ((hCb τ hτ).trans (le_max_left Cb 0))
            ((hCy τ hτ).trans (le_max_left Cy 0)) (norm_nonneg _) (le_max_right Cb 0))) |>.congr
        fun τ hτ ↦ by
          rw [uIoc_of_le hT] at hτ; rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ)]
    rw [← intervalIntegral.integral_sub hint_a hint_b]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left i (1 : ℝ) (v τ), starRingEnd_apply, star_one, one_mul,
      mul_assoc, mul_sub]
  have hchi_match : (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) *
      (∫ τ in (0 : ℝ)..T, v τ j)) =
      ∑ j ∈ J, ∫ τ in (0 : ℝ)..T,
        inner ℝ ((x₀ j + (∫ σ in (0 : ℝ)..T, z σ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (v τ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : (∫ τ in (0 : ℝ)..T,
        inner ℝ ((x₀ j + (∫ σ in (0 : ℝ)..T, z σ j) - xT j) •
          EuclideanSpace.single j (1 : ℝ)) (v τ)) =
        ∫ τ in (0 : ℝ)..T, (x₀ j + (∫ σ in (0 : ℝ)..T, z σ j) - xT j) * v τ j :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left j (1 : ℝ) (v τ),
          starRingEnd_apply, star_one, one_mul]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have homega_match : (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
      inner ℝ ((s (trajectory x₀ z t) c i) •
        gradient (fun y ↦ s y c i) (trajectory x₀ z t)) (trajectory 0 v t)) =
      ∑ i : Fin m, ∫ τ in (0 : ℝ)..T,
        inner ℝ (∫ σ in τ..T, (s (trajectory x₀ z σ) c i) •
          gradient (fun y ↦ s y c i) (trajectory x₀ z σ)) (v τ) :=
    Finset.sum_congr rfl fun i _ ↦ hibp_omega i
  rw [hphi_match, hchi_match, homega_match,
    totalGradZ_l2Inner hm A aBar haBar ψ₀ x₀ xT J hs hT z v c]
  ring

end GateauxGradient

/-! ### Necessary Minimum Condition and Converse at Zero Cost -/

section OptimalityConditions

/-- **Necessary minimum condition for a local minimizer $(z^*, c^*)$**: when $0 < T$,
$\overline{a}_k \ge 0$, $|\psi_0| = 1$, $s \in C^1$, and the trajectory
$x^*(t) = x_0 + \int_0^t z^*(\tau)\,d\tau$ vanishes only at isolated time moments of $[0, T]$,
any local minimizer $(z^*, c^*)$ of $I$ satisfies $\nabla I(z^*, c^*) = 0$, i.e.,
`totalGradCLM = 0`, `totalGradZ = 0` in $P_n[0, T]$, and `totalGradC = 0` in $\mathbb{R}^\ell$. -/
theorem theorem_2_necessary_min {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 < T) (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l))
    (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : IsLocalMin
      (fun p : PiecewiseContOn n T × EuclideanSpace ℝ (Fin l) ↦
        totalFunctional hm A aBar x₀ xT J s T p.1 p.2)
      (zStar, cStar)) :
    totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradC x₀ s T zStar cStar = 0 := by
  have hg := theorem_1_gateauxDeriv hm A aBar haBar hψ₀ x₀ xT J s hs hT.le zStar cStar hiso
  have hmin_lp : IsLocalMin
      (fun p : WithLp 2 (PiecewiseContOn n T × EuclideanSpace ℝ (Fin l)) ↦
        totalFunctional hm A aBar x₀ xT J s T p.fst p.snd)
      (WithLp.toLp 2 (zStar, cStar)) :=
    (WithLp.prod_continuous_ofLp 2 (PiecewiseContOn n T)
      (EuclideanSpace ℝ (Fin l))).continuousAt hmin
  have hclm := hmin_lp.hasGateauxDerivAt_eq_zero hg
  have hgradC : totalGradC x₀ s T zStar cStar = 0 := by
    have hinner0 : inner ℝ (totalGradC x₀ s T zStar cStar) (totalGradC x₀ s T zStar cStar) = 0 := by
      have h := DFunLike.congr_fun hclm (WithLp.toLp 2 (0, totalGradC x₀ s T zStar cStar))
      rw [totalGradCLM_apply] at h
      have hz0 : (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar).l2Inner 0 = 0 := by
        simp [l2Inner_eq]
      simpa [hz0] using h
    exact inner_self_eq_zero.mp hinner0
  have hgradZ : totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 := by
    refine PiecewiseContOn.eq_zero_of_forall_l2Inner_eq_zero hT fun v ↦ ?_
    have h := DFunLike.congr_fun hclm (WithLp.toLp 2 (v, 0))
    rw [totalGradCLM_apply, inner_zero_right, add_zero] at h
    exact h
  exact ⟨hclm, hgradZ, hgradC⟩

/-- Pointwise form of the necessary minimum condition on $[0, T]$ for a local minimizer
$(z^*, c^*)$. -/
theorem theorem_2_necessary_min_pointwise {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 < T) (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l))
    (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : IsLocalMin
      (fun p : PiecewiseContOn n T × EuclideanSpace ℝ (Fin l) ↦
        totalFunctional hm A aBar x₀ xT J s T p.1 p.2)
      (zStar, cStar)) :
    (∀ t ∈ Set.Icc 0 T, totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar t = 0) ∧
      totalGradC x₀ s T zStar cStar = 0 := by
  obtain ⟨_, hgradZ, hgradC⟩ :=
    theorem_2_necessary_min hm A aBar haBar hψ₀ x₀ xT J s hs hT zStar cStar hiso hmin
  exact ⟨(totalGradZ_eq_zero_iff hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar).mp hgradZ, hgradC⟩

/-- **Necessary minimum condition for a global minimizer $(z^*, c^*)$** of $I(z, c)$ on
$P_n[0, T] \times \mathbb{R}^\ell$. -/
theorem theorem_2_necessary_global_min {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    {ψ₀ : ℝ} (hψ₀ : |ψ₀| = 1) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 < T) (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l))
    (hiso : HasIsolatedZerosOn T (trajectory x₀ zStar))
    (hmin : ∀ z c, totalFunctional hm A aBar x₀ xT J s T zStar cStar ≤
      totalFunctional hm A aBar x₀ xT J s T z c) :
    totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradC x₀ s T zStar cStar = 0 :=
  theorem_2_necessary_min hm A aBar haBar hψ₀ x₀ xT J s hs hT zStar cStar hiso
    (Eventually.of_forall fun p ↦ hmin p.1 p.2)

/-- **Zero-cost converse**: whenever $0 < T$, $\overline{a}_k \ge 0$, $\psi_0 \in \mathbb{R}$,
$s \in C^1$, and $I(z^*, c^*) = 0$, the necessary minimum equations `totalGradCLM = 0`,
`totalGradZ = 0`, and `totalGradC = 0` hold automatically without requiring isolated zeros. -/
theorem totalGrad_eq_zero_of_totalFunctional_eq_zero {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 < T) (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l))
    (hI : totalFunctional hm A aBar x₀ xT J s T zStar cStar = 0) :
    totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradC x₀ s T zStar cStar = 0 := by
  obtain ⟨hphi, hchi, homega⟩ :=
    (totalFunctional_eq_zero_iff hm A aBar x₀ xT J s hT.le zStar cStar).mp hI
  have hh_zero : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      hCoord hm A aBar i (trajectory x₀ zStar t) (zStar t) = 0 := by
    have hmem := (phiFunctional_eq_zero_iff hm A aBar x₀ hT zStar).mp hphi
    intro t ht i
    exact (hCoord_eq_zero_iff hm A haBar i (trajectory x₀ zStar t) (zStar t)).mpr
      ((mem_filippovField_iff hm A aBar _ _).mp (hmem t ht) i)
  have hchi_zero : ∀ j ∈ J, x₀ j + (∫ τ in (0 : ℝ)..T, zStar τ j) - xT j = 0 := by
    have htraj := (chiFunctional_eq_zero_iff x₀ xT J T zStar).mp hchi
    intro j hj; have hj_eq := htraj j hj; rw [trajectory_apply_eq] at hj_eq; linarith
  have hs_zero : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, s (trajectory x₀ zStar t) cStar i = 0 := by
    have hmem := (omegaFunctional_eq_zero_iff x₀ s hT
      (hs.continuous.comp (continuous_id.prodMk continuous_const)) zStar).mp homega
    intro t ht i; rw [hmem t ht, PiLp.zero_apply]
  have hgradC : totalGradC x₀ s T zStar cStar = 0 := by
    rw [totalGradC_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcongr : (∫ t in (0 : ℝ)..T,
        (s (trajectory x₀ zStar t) cStar i) •
          gradient (fun c' ↦ s (trajectory x₀ zStar t) c' i) cStar) =
        ∫ _ in (0 : ℝ)..T, (0 : EuclideanSpace ℝ (Fin l)) :=
      intervalIntegral.integral_congr_ae (uIoc_of_le hT.le ▸ Eventually.of_forall fun t ht ↦ by
        rw [hs_zero t (Set.Ioc_subset_Icc_self ht) i, zero_smul])
    rw [hcongr, intervalIntegral.integral_zero]
  have hgradZ : totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 := by
    rw [totalGradZ_eq_zero_iff]; intro t ht
    rw [totalGradZ_apply hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar ht]
    have ht1 : (∑ i : Fin n,
        (hCoord hm A aBar i (trajectory x₀ zStar t) (zStar t) *
          psiStar hm A aBar ψ₀ i (trajectory x₀ zStar t) (zStar t)) •
          EuclideanSpace.single i (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hh_zero t ht i, zero_mul, zero_smul]
    have ht2 : (∑ i : Fin n, ∫ τ in t..T,
        hCoord hm A aBar i (trajectory x₀ zStar τ) (zStar τ) •
          supportGradX hm A aBar i
            (psiStar hm A aBar ψ₀ i (trajectory x₀ zStar τ) (zStar τ))
            (trajectory x₀ zStar τ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hcongr : (∫ τ in t..T,
            hCoord hm A aBar i (trajectory x₀ zStar τ) (zStar τ) •
              supportGradX hm A aBar i
                (psiStar hm A aBar ψ₀ i (trajectory x₀ zStar τ) (zStar τ))
                (trajectory x₀ zStar τ)) =
            ∫ _ in t..T, (0 : EuclideanSpace ℝ (Fin n)) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le ht.2] at hτ
            rw [hh_zero τ ⟨ht.1.trans hτ.1, hτ.2⟩ i, zero_smul]
        rw [hcongr, intervalIntegral.integral_zero]
    have ht3 : (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, zStar τ j) - xT j) •
        EuclideanSpace.single j (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hchi_zero j hj, zero_smul]
    have ht4 : (∑ i : Fin m, ∫ τ in t..T,
        (s (trajectory x₀ zStar τ) cStar i) •
          gradient (fun y ↦ s y cStar i) (trajectory x₀ zStar τ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hcongr : (∫ τ in t..T,
            (s (trajectory x₀ zStar τ) cStar i) •
              gradient (fun y ↦ s y cStar i) (trajectory x₀ zStar τ)) =
            ∫ _ in t..T, (0 : EuclideanSpace ℝ (Fin n)) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le ht.2] at hτ
            rw [hs_zero τ ⟨ht.1.trans hτ.1, hτ.2⟩ i, zero_smul]
        rw [hcongr, intervalIntegral.integral_zero]
    rw [ht1, ht2, ht3, ht4, sub_zero, add_zero, add_zero]
  have hclm : totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 := by
    ext w
    have hz0 : (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar).l2Inner
        (WithLp.ofLp w).1 = 0 := by rw [hgradZ, l2Inner_eq]; simp
    rw [← WithLp.toLp_ofLp 2 w, totalGradCLM_apply, hz0, hgradC, inner_zero_left, add_zero,
      zero_apply]
  exact ⟨hclm, hgradZ, hgradC⟩

/-- When $0 \le T$ and $I(z^*, c^*) = 0$, the Gâteaux derivative `totalGradCLM` and
parameter gradient `totalGradC` vanish automatically without requiring isolated zeros. -/
theorem totalGradCLM_eq_zero_of_totalFunctional_eq_zero {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (haBar : ∀ k, 0 ≤ aBar k)
    (ψ₀ : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {T : ℝ} (hT : 0 ≤ T) (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l))
    (hI : totalFunctional hm A aBar x₀ xT J s T zStar cStar = 0) :
    totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs T zStar cStar = 0 ∧
      totalGradC x₀ s T zStar cStar = 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hgradC : totalGradC x₀ s 0 zStar cStar = 0 := by simp [totalGradC_def]
    have hclm : totalGradCLM hm A aBar haBar ψ₀ x₀ xT J s hs 0 zStar cStar = 0 := by
      ext w
      have hz0 : (totalGradZ hm A aBar haBar ψ₀ x₀ xT J s hs 0 zStar cStar).l2Inner
          (WithLp.ofLp w).1 = 0 := by rw [l2Inner_eq, intervalIntegral.integral_same]
      rw [← WithLp.toLp_ofLp 2 w, totalGradCLM_apply, hz0, hgradC, inner_zero_left, add_zero,
        zero_apply]
    exact ⟨hclm, hgradC⟩
  · obtain ⟨hclm, _, hgradC⟩ :=
      totalGrad_eq_zero_of_totalFunctional_eq_zero hm A aBar haBar ψ₀ x₀ xT J s hs hT_pos
        zStar cStar hI
    exact ⟨hclm, hgradC⟩

end OptimalityConditions

end Papers.arxiv_2204_11266
