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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.PlanarAndCoordSuperdiff
public import Papers.arxiv_2204_11266.VariationalReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sobolev Superdifferential Calculus and Erratum 1

Formalization of Theorem 6.1 in $W^{1,2}_n[0, T]$ from Section 6 of Alexander Fominyh,
*"On differential inclusions arising from some discontinuous systems"* (`arXiv:2204.11266v2`,
`sl_m.tex`) under standard Lean axioms, together with counterexamples for Formalization Note 1.

## Main declarations

* **Sobolev $W^{1,2}_n[0, T]$ Theorem 3 & Erratum 1 (`SobolevTheorem3AndErratum1`)**:
  `phiSec5Sobolev`, `phiSec5Piecewise`, `phiSec5Sobolev_toSobolevH1On`, `literalL2SuperdiffPhi`,
  `erratum1_counterexample_selector_bounds`, `erratum1_counterexample_test_bound`,
  `erratum1_literal_L2_superdiff_empty`, `erratum1_literal_eq10_false`, `sobolevSuperdiffPhi`,
  `sobolevSuperdiffPhi_nonempty`, `sobolevSuperdiffPhi_convex`, `sobolevSuperdiffPhi_isCompact`,
  `theorem_3_sobolev`, `theorem_3_sobolev_piecewiseC1`, `theorem_3_sobolev_witness`.

## Source correspondence

* Section 6 (`arXiv:2204.11266v2`, `sl_m.tex`): integral functional $\varphi$ (eq. `(6.1)`)
  and Theorem 6.1.
* **Formalization Note 1**: The literal $L^2_n[0, T]$-dual superdifferential set of $\varphi$
  is empty on the 2D sliding-mode trajectory $x(t) = (0, 1)'$ ($T = 1$,
  $A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, $\overline{a}_1 = 1$),
  no $L^2$-bounded functional on $W^{1,2}_2[0, 1]$ satisfies the Theorem 6.1 representation on
  $C^1$ test curves, and $\varphi$ has directional derivative $-2$ along constant
  $g_0(t) = (1, 0)'$; formulating Theorem 6.1 in `WeakDual ℝ (SobolevH1On n T)` restores the
  superdifferential calculus.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

private lemma finset_sum_nonempty_isCompact {H ι : Type*} [NormedAddCommGroup H]
    (s : Finset ι) {S : ι → Set H}
    (hS : ∀ i ∈ s, (S i).Nonempty ∧ IsCompact (S i)) :
    (∑ i ∈ s, S i).Nonempty ∧ IsCompact (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    exact ⟨ha'.1.add ih'.1, ha'.2.add ih'.2⟩


/-! ### Sobolev $W^{1,2}_n[0, T]$ Superdifferential Calculus and Erratum 1 -/

section SobolevTheorem3AndErratum1

/-- Nonsmooth integral functional
$\Phi(x) = \int_0^T \|h(x(t), \dot{x}(t))\|_2^2 \, dt =
\int_0^T \sum_{i=1}^n h_i(x(t), \dot{x}(t))^2 \, dt$
on $W^{1,2}_n[0, T]$ (`SobolevH1On n T`). -/
noncomputable def phiSec5Sobolev {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (T : ℝ) (x : SobolevH1On n T) : ℝ :=
  ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)

/-- Definitional unfolding of `phiSec5Sobolev`. -/
theorem phiSec5Sobolev_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (T : ℝ) (x : SobolevH1On n T) :
    phiSec5Sobolev hm A aBar T x =
      ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t) := rfl

/-- Twice the penalty functional `phiFunctional` on $P_n[0, T]$, agreeing with `phiSec5Sobolev` on
reconstructed trajectories `z.toSobolevH1On x₀` (`phiSec5Sobolev_toSobolevH1On`) without the
factor $1/2$ from Section 3 eq. `(3.13)`. -/
noncomputable def phiSec5Piecewise {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) : ℝ :=
  2 * phiFunctional hm A aBar x₀ T z

/-- Definitional unfolding of `phiSec5Piecewise`. -/
theorem phiSec5Piecewise_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) :
    phiSec5Piecewise hm A aBar x₀ T z = 2 * phiFunctional hm A aBar x₀ T z := rfl

/-- Agreement of `phiSec5Sobolev` and `phiSec5Piecewise` along
$x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ for $0 \le T$. -/
theorem phiSec5Sobolev_toSobolevH1On {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (z : PiecewiseContOn n T) :
    phiSec5Sobolev hm A aBar T (z.toSobolevH1On x₀) = phiSec5Piecewise hm A aBar x₀ T z := by
  rw [phiSec5Sobolev_def, phiSec5Piecewise_def, phiFunctional_def]
  rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
      hNormSq hm A aBar (trajectory x₀ z t) (z t)) =
    ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (trajectory x₀ z t) (z t) by ring]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (z.weakDeriv_toSobolevH1On_ae x₀)] with t ht hwd
  have htc := Set.Ioc_subset_Icc_self ht
  rw [← trajectory_eq_toSobolevH1On x₀ z htc, hwd htc]

/-! #### Erratum 1 Counterexample (Unboundedness in $L^2_n[0, T]$ Dual) -/

/-- Literal $L^2_n[0, T]$ superdifferential set from Theorem 6.1 (Section 6) of
`arXiv:2204.11266v2`, evaluated at $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$: functionals
$w \in \mathrm{WeakDual}\;\mathbb{R}\;(P_n[0, T])$ represented on $C^1[0, T]$ curves $g$ by
$w(g) = \int_0^T (\langle w_1(t), g(t) \rangle + \langle w_2(t), \dot{g}(t) \rangle)\,dt$
for bounded measurable selectors $(w_1(t), w_2(t)) \in \overline{\partial}(h^2)(x(t), z(t))$
a.e. on $[0, T]$. -/
noncomputable def literalL2SuperdiffPhi {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    Set (WeakDual ℝ (PiecewiseContOn n T)) :=
  {w : WeakDual ℝ (PiecewiseContOn n T) |
    ∃ (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)),
      AEStronglyMeasurable w₁ volume ∧ AEStronglyMeasurable w₂ volume ∧
      (∃ C₁, ∀ t ∈ Set.Icc 0 T, ‖w₁ t‖ ≤ C₁) ∧
      (∃ C₂, ∀ t ∈ Set.Icc 0 T, ‖w₂ t‖ ≤ C₂) ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
        WithLp.toLp 2 (w₁ t, w₂ t) ∈
          hNormSqSuperdiff hm A aBar (trajectory x₀ z t) (z t)) ∧
      ∀ (g g' : ℝ → EuclideanSpace ℝ (Fin n)) (hg : ContinuousOn g (Set.Icc 0 T)),
        ContinuousOn g' (Set.Icc 0 T) → (∀ t ∈ Set.Icc 0 T, HasDerivAt g (g' t) t) →
        w (PiecewiseContOn.ofContinuousOn g hg) =
          ∫ t in (0 : ℝ)..T, (inner ℝ (w₁ t) (g t) + inner ℝ (w₂ t) (g' t))}

/-- Definitional unfolding of `literalL2SuperdiffPhi`. -/
theorem literalL2SuperdiffPhi_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) :
    literalL2SuperdiffPhi hm A aBar x₀ T z =
      {w : WeakDual ℝ (PiecewiseContOn n T) |
        ∃ (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)),
          AEStronglyMeasurable w₁ volume ∧ AEStronglyMeasurable w₂ volume ∧
          (∃ C₁, ∀ t ∈ Set.Icc 0 T, ‖w₁ t‖ ≤ C₁) ∧
          (∃ C₂, ∀ t ∈ Set.Icc 0 T, ‖w₂ t‖ ≤ C₂) ∧
          (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
            WithLp.toLp 2 (w₁ t, w₂ t) ∈
              hNormSqSuperdiff hm A aBar (trajectory x₀ z t) (z t)) ∧
          ∀ (g g' : ℝ → EuclideanSpace ℝ (Fin n)) (hg : ContinuousOn g (Set.Icc 0 T)),
            ContinuousOn g' (Set.Icc 0 T) → (∀ t ∈ Set.Icc 0 T, HasDerivAt g (g' t) t) →
            w (PiecewiseContOn.ofContinuousOn g hg) =
              ∫ t in (0 : ℝ)..T, (inner ℝ (w₁ t) (g t) + inner ℝ (w₂ t) (g' t))} := rfl

private lemma integral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / ((m : ℝ) + 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ (m + 1) / ((m : ℝ) + 1)) ((1 - t) ^ m) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((hd1.pow (m + 1)).neg).div_const ((m : ℝ) + 1) using 1
    rw [Nat.add_sub_cancel]; push_cast
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp [neg_div, one_div]

private lemma erratum1_pointwise_bounds {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : WithLp.toLp 2 (u₁, u₂) ∈
      hNormSqSuperdiff (by decide : 1 ≤ 2) (Matrix.of ![![0, 2], ![0, 0]])
        (fun _ ↦ 1) (WithLp.toLp 2 ![0, 1]) 0) :
    u₂ = WithLp.toLp 2 ![-2, 0] ∧ ‖u₁‖ ≤ Real.sqrt 8 ∧ |u₁ 0| ≤ 2 := by
  set hm : 1 ≤ 2 := by decide
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
  set aBar : Fin 1 → ℝ := fun _ ↦ 1
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hrow0 : rowVec A 0 = WithLp.toLp 2 ![0, 2] := by ext j; fin_cases j <;> simp [A, rowVec_def]
  have hrow1 : rowVec A 1 = 0 := by ext j; fin_cases j <;> simp [A, rowVec_def]
  have hinn0 : inner ℝ (rowVec A 0) x₀ = 2 := by
    rw [hrow0, PiLp.inner_apply, Fin.sum_univ_two]; simp [x₀]
  have hrad0 : filippovRadius hm aBar 0 x₀ = 1 := by
    rw [filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def, Fin.sum_univ_two]
    simp [aBar, x₀]
  have hh0 : hCoord hm A aBar 0 x₀ 0 = 1 := by rw [hCoord_def, hinn0, hrad0]; norm_num
  have hh1 : hCoord hm A aBar 1 x₀ 0 = 0 := by
    rw [hCoord_def, hrow1, inner_zero_left,
      filippovRadius_ge hm aBar (le_rfl : 1 ≤ ((1 : Fin 2) : ℕ))]; simp
  have hpsi0 : coordPsiStar A 0 x₀ 0 = -1 := by rw [coordPsiStar_def, hinn0]; simp
  set e₀ : HXZ 2 := WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0)
  set e₁ : HXZ 2 := WithLp.toLp 2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), 0)
  have hh0_ne : hCoord hm A aBar 0 x₀ 0 ≠ 0 := by rw [hh0]; exact one_ne_zero
  have hx00 : x₀.ofLp 0 = 0 := rfl
  have hx01 : x₀.ofLp 1 = 1 := rfl
  rw [hNormSqSuperdiff_def, Fin.sum_univ_two, hCoordSqSuperdiff_def, hCoordSqSuperdiff_def,
    ite_eq_right hh0_ne, ite_eq_left hh1] at hu
  simp only [hh0, mul_one, hCoordSuperdiff_def,
    dite_eq_left (by decide : ((0 : Fin 2) : ℕ) < 1), Fin.sum_univ_two, hCoordTermSet_def,
    hx00, hx01, lt_irrefl, zero_lt_one, ↓reduceIte, aBar] at hu
  rcases hu with ⟨v, hv, z0, hz0, huv⟩
  rw [Set.mem_singleton_iff] at hz0; subst hz0
  change v + 0 = WithLp.toLp 2 (u₁, u₂) at huv
  rw [add_zero] at huv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  rcases hv₀ with ⟨b0, hb0, s0, hs0, rfl⟩
  rw [Set.mem_singleton_iff] at hb0; subst hb0
  rcases hs0 with ⟨t0, ht0, t1, ht1, rfl⟩
  rw [Set.mem_singleton_iff] at ht1; subst ht1
  rw [convexHull_pair, segment_eq_image] at ht0
  rcases ht0 with ⟨s, hs, rfl⟩
  have hu2 : u₂ = WithLp.toLp 2 ![-2, 0] := by
    have hsnd0 := congrArg (fun p : HXZ 2 ↦ p.snd 0) huv
    have hsnd1 := congrArg (fun p : HXZ 2 ↦ p.snd 1) huv
    simp [hCoordBaseGrad_def, hpsi0, hrow0] at hsnd0 hsnd1
    ext i; fin_cases i <;> simp <;> linarith
  have hu10 : u₁ 0 = 4 * s - 2 := by
    have hfst := congrArg (fun p : HXZ 2 ↦ p.fst 0) huv
    simp [hCoordBaseGrad_def, hpsi0, hrow0] at hfst; linarith
  have hu11 : u₁ 1 = 2 := by
    have hfst := congrArg (fun p : HXZ 2 ↦ p.fst 1) huv
    simp [hCoordBaseGrad_def, hpsi0, hrow0] at hfst; linarith
  have habs0 : |u₁ 0| ≤ 2 := by rw [hu10]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsq : ‖u₁‖ ^ 2 ≤ 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hu10, hu11]
    nlinarith [hs.1, hs.2]
  exact ⟨hu2, Real.le_sqrt_of_sq_le hsq, habs0⟩

/-- **Erratum 1 Selector Characterization**: on the 2D sliding-mode trajectory $x(t) = (0, 1)'$
with $T = 1$, $A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, and
$\overline{a}_1 = 1$, every admissible measurable selector $(w_1, w_2)$ satisfies
$w_2(t) = (-2, 0)'$ and $\|w_1(t)\| \le \sqrt{8}$ a.e. on $[0, 1]$. -/
theorem erratum1_counterexample_selector_bounds
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hw_mem : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
      WithLp.toLp 2 (w₁ t, w₂ t) ∈
        hNormSqSuperdiff (by decide : 1 ≤ 2) (Matrix.of ![![0, 2], ![0, 0]])
          (fun _ ↦ 1) (trajectory (WithLp.toLp 2 ![0, 1]) (0 : PiecewiseContOn 2 1) t)
          ((0 : PiecewiseContOn 2 1) t)) :
    (∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → w₂ t = WithLp.toLp 2 ![-2, 0]) ∧
    (∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → ‖w₁ t‖ ≤ Real.sqrt 8) := by
  have hzero : ∀ t : ℝ,
      trajectory (WithLp.toLp 2 ![0, 1]) (0 : PiecewiseContOn 2 1) t = WithLp.toLp 2 ![0, 1] :=
    fun t ↦ by simp [trajectory_def]
  refine ⟨?_, ?_⟩ <;>
  · filter_upwards [hw_mem] with t ht hmem
    rw [hzero t, PiecewiseContOn.zero_apply] at ht
    rcases erratum1_pointwise_bounds (ht hmem) with ⟨h2, h1, _⟩
    first | exact h2 | exact h1

/-- **Erratum 1 Test-Sequence Estimate**: along $g_k(t) = ((1 - t)^k, 0)'$ ($k \ge 1$), we have
$\|g_k\|_{L^2[0,1]} = (2k + 1)^{-1/2}$ while
$\bigl|\int_0^1 (\langle w_1(t), g_k(t) \rangle + \langle w_2(t), \dot{g}_k(t) \rangle)\,dt\bigr|
\ge 2 - \frac{2}{k + 1}$. -/
theorem erratum1_counterexample_test_bound (k : ℕ) (hk : 1 ≤ k)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hw₁_meas : AEStronglyMeasurable w₁ volume) (hw₂_meas : AEStronglyMeasurable w₂ volume)
    (hw_mem : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
      WithLp.toLp 2 (w₁ t, w₂ t) ∈
        hNormSqSuperdiff (by decide : 1 ≤ 2) (Matrix.of ![![0, 2], ![0, 0]])
          (fun _ ↦ 1) (trajectory (WithLp.toLp 2 ![0, 1]) (0 : PiecewiseContOn 2 1) t)
          ((0 : PiecewiseContOn 2 1) t)) :
    let gk : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 - t) ^ k) • WithLp.toLp 2 ![1, 0]
    let gk' : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (-(k : ℝ) * (1 - t) ^ (k - 1)) • WithLp.toLp 2 ![1, 0]
    let hgk : ContinuousOn gk (Set.Icc 0 1) :=
      (((continuous_const.sub continuous_id).pow k).smul continuous_const).continuousOn
    ContinuousOn gk' (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt gk (gk' t) t) ∧
    ‖PiecewiseContOn.ofContinuousOn gk hgk‖ = 1 / Real.sqrt (2 * k + 1) ∧
    2 - 2 / (k + 1 : ℝ) ≤
      |∫ t in (0 : ℝ)..1, (inner ℝ (w₁ t) (gk t) + inner ℝ (w₂ t) (gk' t))| := by
  intro gk gk' hgk
  have he1_norm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hnorm : ‖PiecewiseContOn.ofContinuousOn gk hgk‖ = 1 / Real.sqrt (2 * k + 1) := by
    rw [PiecewiseContOn.norm_def]
    have hint_eq : ∫ t in (0 : ℝ)..1, ‖PiecewiseContOn.ofContinuousOn gk hgk t‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (2 * k) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [PiecewiseContOn.ofContinuousOn_apply gk hgk (Set.Ioc_subset_Icc_self ht)]
      dsimp only [gk]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he1_norm, one_pow, mul_one, ← pow_mul,
        mul_comm k 2]
    rw [hint_eq, integral_one_sub_pow (2 * k), Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast; rfl
  refine ⟨by fun_prop, fun t _ ↦ ?_, hnorm, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ k) ((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) t :=
      ((hasDerivAt_id t).const_sub 1).pow k
    convert hd.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) using 2; ring
  · have hzero : ∀ t : ℝ,
        trajectory (WithLp.toLp 2 ![0, 1]) (0 : PiecewiseContOn 2 1) t = WithLp.toLp 2 ![0, 1] :=
      fun t ↦ by simp [trajectory_def]
    have hpt : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
        w₂ t = WithLp.toLp 2 ![-2, 0] ∧ |w₁ t 0| ≤ 2 := by
      filter_upwards [hw_mem] with t ht hmem
      rw [hzero t, PiecewiseContOn.zero_apply] at ht
      rcases erratum1_pointwise_bounds (ht hmem) with ⟨h2, _, h10⟩
      exact ⟨h2, h10⟩
    have hi2_eq : ∫ t in (0 : ℝ)..1, inner ℝ (w₂ t) (gk' t) = 2 := by
      have hcongr : ∫ t in (0 : ℝ)..1, inner ℝ (w₂ t) (gk' t) =
          ∫ t in (0 : ℝ)..1, (2 * (k : ℝ)) * (1 - t) ^ (k - 1) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hpt] with t ht htu
        rw [Set.uIoc_of_le zero_le_one] at htu
        rw [(ht (Set.Ioc_subset_Icc_self htu)).1]
        simp [gk', PiLp.inner_apply, Fin.sum_univ_two]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_one_sub_pow (k - 1),
        Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div, mul_assoc, mul_inv_cancel₀ hk0, mul_one]
    have hi1_int : IntervalIntegrable (fun t ↦ inner ℝ (w₁ t) (gk t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (hw₁_meas.restrict.inner (Continuous.aestronglyMeasurable (by fun_prop))) 2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hpt] with t ht hpt_t
      have hcc := Set.Ioc_subset_Icc_self ht
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [hcc.2], by linarith [hcc.1]⟩
      have hpow : |(1 - t) ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1t
      have hinn : inner ℝ (w₁ t) (gk t) = w₁ t 0 * (1 - t) ^ k := by
        simp [gk, PiLp.inner_apply, Fin.sum_univ_two]; ring
      rw [Real.norm_eq_abs, hinn, abs_mul]
      exact (mul_le_mul (hpt_t hcc).2 hpow (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
    have hi2_int : IntervalIntegrable (fun t ↦ inner ℝ (w₂ t) (gk' t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (hw₂_meas.restrict.inner (Continuous.aestronglyMeasurable (by fun_prop))) (2 * k) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hpt] with t ht hpt_t
      have hcc := Set.Ioc_subset_Icc_self ht
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [hcc.2], by linarith [hcc.1]⟩
      have hpow : |(1 - t) ^ (k - 1)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1t
      rw [Real.norm_eq_abs, (hpt_t hcc).1]
      have hinn : inner ℝ (WithLp.toLp 2 ![-2, 0] : EuclideanSpace ℝ (Fin 2)) (gk' t) =
          2 * (k : ℝ) * (1 - t) ^ (k - 1) := by
        simp [gk', PiLp.inner_apply, Fin.sum_univ_two]; ring
      rw [hinn, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (mul_one _)
    have hi1_abs : |∫ t in (0 : ℝ)..1, inner ℝ (w₁ t) (gk t)| ≤ 2 / ((k : ℝ) + 1) := by
      have habs_le : |∫ t in (0 : ℝ)..1, inner ℝ (w₁ t) (gk t)| ≤
          ∫ t in (0 : ℝ)..1, |inner ℝ (w₁ t) (gk t)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      have hmono : ∫ t in (0 : ℝ)..1, |inner ℝ (w₁ t) (gk t)| ≤
          ∫ t in (0 : ℝ)..1, (2 : ℝ) * (1 - t) ^ k := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine integral_mono_ae hi1_int.1.abs (Continuous.integrableOn_Ioc (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae hpt] with t ht hpt_t
        have hcc := Set.Ioc_subset_Icc_self ht
        have hinn : inner ℝ (w₁ t) (gk t) = w₁ t 0 * (1 - t) ^ k := by
          simp [gk, PiLp.inner_apply, Fin.sum_univ_two]; ring
        rw [hinn, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hcc.2) k)]
        exact mul_le_mul_of_nonneg_right (hpt_t hcc).2 (pow_nonneg (sub_nonneg.mpr hcc.2) k)
      rw [intervalIntegral.integral_const_mul, integral_one_sub_pow k, mul_one_div] at hmono
      exact habs_le.trans hmono
    set I₁ : ℝ := ∫ t in (0 : ℝ)..1, inner ℝ (w₁ t) (gk t)
    rw [intervalIntegral.integral_add hi1_int hi2_int, hi2_eq]
    change 2 - 2 / ((k : ℝ) + 1) ≤ |I₁ + 2|
    linarith [neg_le_abs I₁, le_abs_self (I₁ + 2)]

/-- **Erratum 1 Emptiness Theorem**: on the 2D sliding-mode trajectory $x(t) = (0, 1)'$ with
$T = 1$, $A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, and
$\overline{a}_1 = 1$, the literal $L^2_2[0, 1]$ superdifferential set `literalL2SuperdiffPhi`
in `WeakDual ℝ (PiecewiseContOn 2 1)` is empty. -/
theorem erratum1_literal_L2_superdiff_empty :
    literalL2SuperdiffPhi (by decide : 1 ≤ 2) (Matrix.of ![![0, 2], ![0, 0]])
      (fun _ ↦ 1) (WithLp.toLp 2 ![0, 1]) 1 0 = ∅ := by
  ext w; simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rw [literalL2SuperdiffPhi_def] at hw
  rcases hw with ⟨w₁, w₂, hw₁_meas, hw₂_meas, _, _, hw_mem, hw_eq⟩
  let k : ℕ := Nat.ceil (‖WeakDual.toStrongDual w‖ ^ 2) + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have htest := erratum1_counterexample_test_bound k hk w₁ w₂ hw₁_meas hw₂_meas hw_mem
  dsimp only at htest
  rcases htest with ⟨hgk'_cont, hgk_deriv, hgk_norm, hint_ge⟩
  set gk : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 - t) ^ k) • WithLp.toLp 2 ![1, 0]
  have hgk_cont : ContinuousOn gk (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_id).pow k).smul continuous_const).continuousOn
  set gkPC : PiecewiseContOn 2 1 := PiecewiseContOn.ofContinuousOn gk hgk_cont
  have hw_eval : w gkPC = ∫ t in (0 : ℝ)..1,
      (inner ℝ (w₁ t) (gk t) + inner ℝ (w₂ t)
        ((-(k : ℝ) * (1 - t) ^ (k - 1)) • WithLp.toLp 2 ![1, 0])) :=
    hw_eq gk _ hgk_cont hgk'_cont hgk_deriv
  have hle_op : |w gkPC| ≤ ‖WeakDual.toStrongDual w‖ / Real.sqrt (2 * k + 1) := by
    have h1 : |w gkPC| ≤ ‖WeakDual.toStrongDual w‖ * ‖gkPC‖ :=
      (WeakDual.toStrongDual w).le_opNorm gkPC
    rw [hgk_norm] at h1
    simpa [div_eq_mul_inv] using h1
  have h1_le : (1 : ℝ) ≤ |w gkPC| := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have hdiv : 2 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hk2
    rw [hw_eval]; linarith
  have hsqrt_gt : ‖WeakDual.toStrongDual w‖ < Real.sqrt (2 * (k : ℝ) + 1) := by
    have hceil :
        ‖WeakDual.toStrongDual w‖ ^ 2 ≤ (Nat.ceil (‖WeakDual.toStrongDual w‖ ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (‖WeakDual.toStrongDual w‖ ^ 2) : ℝ) + 1 := by
      push_cast [k]; rfl
    have hsq_lt : ‖WeakDual.toStrongDual w‖ ^ 2 < 2 * (k : ℝ) + 1 := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq_lt
  have hlt_one : ‖WeakDual.toStrongDual w‖ / Real.sqrt (2 * (k : ℝ) + 1) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt_gt
  linarith

/-- **Erratum 1 Main Disproof (Eqs. `(10)`, `(13)` in $x$-space)**: on the 2D sliding-mode
trajectory $x(t) = (0, 1)'$ in $W^{1,2}_2[0, 1]$ with $T = 1$,
$A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, and $\overline{a}_1 = 1$:
1. No $L^2$-bounded linear functional `w : SobolevH1On 2 1 →ₗ[ℝ] ℝ` satisfies eq. `(13)` on
   $C^1[0, 1]$ test curves `g`.
2. In `WeakDual ℝ (PiecewiseContOn 2 1)`, `HasL2SuperdiffAt` fails for `literalL2SuperdiffPhi`
   (which is empty) regardless of the functional.
3. Along the constant perturbation $g_0(t) = (1, 0)'$ ($\dot{g}_0 = 0$), the right-hand
   directional derivative of `phiSec5Sobolev` (`eq. (6.1)`) is $-2 \ne 0 = \inf \emptyset$. -/
theorem erratum1_literal_eq10_false :
    let hm : 1 ≤ 2 := by decide
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let aBar : Fin 1 → ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x : SobolevH1On 2 1 := (0 : PiecewiseContOn 2 1).toSobolevH1On x₀
    let g₀ : SobolevH1On 2 1 := (0 : PiecewiseContOn 2 1).toSobolevH1On (WithLp.toLp 2 ![1, 0])
    (¬ ∃ (w : SobolevH1On 2 1 →ₗ[ℝ] ℝ) (M : ℝ),
      (∀ g : SobolevH1On 2 1, |w g| ≤ M * Real.sqrt (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2)) ∧
      ∃ (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
        AEStronglyMeasurable w₁ volume ∧ AEStronglyMeasurable w₂ volume ∧
        (∃ C₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w₁ t‖ ≤ C₁) ∧
        (∃ C₂, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w₂ t‖ ≤ C₂) ∧
        (∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
          WithLp.toLp 2 (w₁ t, w₂ t) ∈
            hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)) ∧
        ∀ (g g' : ℝ → EuclideanSpace ℝ (Fin 2)), ContinuousOn g (Set.Icc 0 1) →
          ∀ (hg' : ContinuousOn g' (Set.Icc 0 1)),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) →
          w ((PiecewiseContOn.ofContinuousOn g' hg').toSobolevH1On (g 0)) =
            ∫ t in (0 : ℝ)..1, (inner ℝ (w₁ t) (g t) + inner ℝ (w₂ t) (g' t))) ∧
    (∀ φL2 : PiecewiseContOn 2 1 → ℝ,
      ¬ HasL2SuperdiffAt φL2 (literalL2SuperdiffPhi hm A aBar x₀ 1 0)
        (PiecewiseContOn.ofContinuousOn x x.continuousOn_Icc)) ∧
    Tendsto (fun α : ℝ ↦
      (phiSec5Sobolev hm A aBar 1 (x + α • g₀) - phiSec5Sobolev hm A aBar 1 x) / α)
      (𝓝[>] 0) (𝓝 (-2)) := by
  intro hm A aBar x₀ x g₀
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, M, hw_bdd, w₁, w₂, hw₁_meas, hw₂_meas, _, _, hw_mem, hw_eq⟩
    have hw_mem' : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
        WithLp.toLp 2 (w₁ t, w₂ t) ∈
          hNormSqSuperdiff hm A aBar (trajectory x₀ (0 : PiecewiseContOn 2 1) t)
            ((0 : PiecewiseContOn 2 1) t) := by
      filter_upwards [hw_mem,
        (0 : PiecewiseContOn 2 1).weakDeriv_toSobolevH1On_ae x₀] with t ht hwd hmem
      have hx_t : x t = trajectory x₀ (0 : PiecewiseContOn 2 1) t := by
        simp [x, trajectory_def, PiecewiseContOn.toSobolevH1On_apply _ _ hmem]
      have hmem' := ht hmem
      rwa [hx_t, hwd hmem] at hmem'
    let k : ℕ := Nat.ceil (M ^ 2) + 1
    have hk : 1 ≤ k := Nat.le_add_left 1 _
    have htest := erratum1_counterexample_test_bound k hk w₁ w₂ hw₁_meas hw₂_meas hw_mem'
    dsimp only at htest
    rcases htest with ⟨hgk'_cont, hgk_deriv, hgk_norm, hint_ge⟩
    set gk : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 - t) ^ k) • WithLp.toLp 2 ![1, 0]
    set gk' : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (-(k : ℝ) * (1 - t) ^ (k - 1)) • WithLp.toLp 2 ![1, 0]
    have hgk_cont : ContinuousOn gk (Set.Icc 0 1) :=
      (((continuous_const.sub continuous_id).pow k).smul continuous_const).continuousOn
    set gSob : SobolevH1On 2 1 :=
      (PiecewiseContOn.ofContinuousOn gk' hgk'_cont).toSobolevH1On (gk 0)
    have hgSob_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, gSob t = gk t := fun t ht ↦ by
      rw [PiecewiseContOn.toSobolevH1On_apply _ _ ht]
      have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
      have hcongr : ∫ τ in (0 : ℝ)..t, PiecewiseContOn.ofContinuousOn gk' hgk'_cont τ =
          ∫ τ in (0 : ℝ)..t, gk' τ :=
        intervalIntegral.integral_congr fun τ hτ ↦
          PiecewiseContOn.ofContinuousOn_apply gk' hgk'_cont (hsub hτ)
      have hint_gk' : IntervalIntegrable gk' volume 0 t :=
        (hgk'_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hftc : ∫ τ in (0 : ℝ)..t, gk' τ = gk t - gk 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hgk_deriv τ (hsub hτ)) hint_gk'
      rw [hcongr, hftc]; abel
    have hw_eval : w gSob = ∫ t in (0 : ℝ)..1, (inner ℝ (w₁ t) (gk t) + inner ℝ (w₂ t) (gk' t)) :=
      hw_eq gk gk' hgk_cont hgk'_cont hgk_deriv
    have hL2_eq : Real.sqrt (∫ t in (0 : ℝ)..1, ‖gSob t‖ ^ 2) =
        ‖PiecewiseContOn.ofContinuousOn gk hgk_cont‖ := by
      have hint_eq : ∫ t in (0 : ℝ)..1, ‖gSob t‖ ^ 2 =
          ∫ t in (0 : ℝ)..1, ‖PiecewiseContOn.ofContinuousOn gk hgk_cont t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hcc := Set.Ioc_subset_Icc_self ht
        rw [hgSob_eq t hcc, PiecewiseContOn.ofContinuousOn_apply gk hgk_cont hcc]
      rw [hint_eq, ← PiecewiseContOn.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hle_op : |w gSob| ≤ M / Real.sqrt (2 * (k : ℝ) + 1) := by
      have h1 := hw_bdd gSob
      rw [hL2_eq, hgk_norm] at h1
      simpa [div_eq_mul_inv] using h1
    have h1_le : (1 : ℝ) ≤ |w gSob| := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hdiv : 2 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hk2
      rw [hw_eval]; linarith
    have hsqrt_gt : M < Real.sqrt (2 * (k : ℝ) + 1) := by
      have hceil : M ^ 2 ≤ (Nat.ceil (M ^ 2) : ℝ) := Nat.le_ceil _
      have hk_cast : (k : ℝ) = (Nat.ceil (M ^ 2) : ℝ) + 1 := by push_cast [k]; rfl
      have hsq_lt : M ^ 2 < 2 * (k : ℝ) + 1 := by nlinarith
      exact Real.lt_sqrt_of_sq_lt hsq_lt
    have hlt_one : M / Real.sqrt (2 * (k : ℝ) + 1) < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt_gt
    linarith
  · intro φL2 hsup
    obtain ⟨w, hw⟩ := hsup.1
    rw [erratum1_literal_L2_superdiff_empty] at hw
    exact Set.notMem_empty w hw
  · have hrow0 : rowVec A 0 = WithLp.toLp 2 ![0, 2] := by
      ext j; fin_cases j <;> simp [A, rowVec_def]
    have hrow1 : rowVec A 1 = 0 := by ext j; fin_cases j <;> simp [A, rowVec_def]
    have hx_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = x₀ := fun t ht ↦ by
      simp [x, PiecewiseContOn.toSobolevH1On_apply _ _ ht]
    have hg₀_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, g₀ t = WithLp.toLp 2 ![1, 0] := fun t ht ↦ by
      simp [g₀, PiecewiseContOn.toSobolevH1On_apply _ _ ht]
    have hphi0 : phiSec5Sobolev hm A aBar 1 x = 1 := by
      rw [phiSec5Sobolev_def, intervalIntegral.integral_of_le zero_le_one]
      have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1,
          hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t) =
          ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae ((0 : PiecewiseContOn 2 1).weakDeriv_toSobolevH1On_ae x₀)]
          with t ht hwd
        have hcc := Set.Ioc_subset_Icc_self ht
        rw [hx_eq t hcc, hwd hcc, PiecewiseContOn.zero_apply, hNormSq_def, Fin.sum_univ_two]
        have hc0 : hCoord hm A aBar 0 x₀ 0 = 1 := by
          rw [hCoord_def, filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def,
            Fin.sum_univ_two, hrow0, PiLp.inner_apply, Fin.sum_univ_two]
          simp [aBar, x₀]; norm_num
        have hc1 : hCoord hm A aBar 1 x₀ 0 = 0 := by
          rw [hCoord_def, hrow1, inner_zero_left,
            filippovRadius_ge hm aBar (le_rfl : 1 ≤ ((1 : Fin 2) : ℕ))]; simp
        rw [hc0, hc1]; norm_num
      rw [hcongr]; simp
    have hev : (fun α : ℝ ↦
        (phiSec5Sobolev hm A aBar 1 (x + α • g₀) - phiSec5Sobolev hm A aBar 1 x) / α) =ᶠ[𝓝[>] 0]
        fun α : ℝ ↦ -2 + α := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      have hxα_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x + α • g₀) t = WithLp.toLp 2 ![α, 1] :=
        fun t ht ↦ by
          rw [SobolevH1On.add_apply, SobolevH1On.smul_apply, hx_eq t ht, hg₀_eq t ht]
          ext i; fin_cases i <;> simp [x₀]
      have hwd_α : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 →
          (0 : EuclideanSpace ℝ (Fin 2)) = SobolevH1On.weakDeriv (x + α • g₀) t := by
        refine (x + α • g₀).weakDeriv_ae_unique IntervalIntegrable.zero fun t ht ↦ ?_
        rw [hxα_eq t ht, hxα_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
      have hphi_α : phiSec5Sobolev hm A aBar 1 (x + α • g₀) = (1 - α) ^ 2 := by
        rw [phiSec5Sobolev_def, intervalIntegral.integral_of_le zero_le_one]
        have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1,
            hNormSq hm A aBar ((x + α • g₀) t) (SobolevH1On.weakDeriv (x + α • g₀) t) =
            ∫ _ in Set.Ioc (0 : ℝ) 1, (1 - α) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hwd_α]
            with t ht hwd
          have hcc := Set.Ioc_subset_Icc_self ht
          rw [hxα_eq t hcc, ← hwd hcc, hNormSq_def, Fin.sum_univ_two]
          have hc0 : hCoord hm A aBar 0 (WithLp.toLp 2 ![α, 1]) 0 = 1 - α := by
            rw [hCoord_def, filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def,
              Fin.sum_univ_two, hrow0, PiLp.inner_apply, Fin.sum_univ_two]
            simp only [Fin.isValue, PiLp.zero_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
              Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial, mul_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_add, zero_sub,
              abs_neg, Nat.abs_ofNat, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.zero_eta, abs_one]
            rw [abs_of_pos hα.1, max_eq_right (by linarith [hα.2])]
            ring
          have hc1 : hCoord hm A aBar 1 (WithLp.toLp 2 ![α, 1]) 0 = 0 := by
            rw [hCoord_def, hrow1, inner_zero_left,
              filippovRadius_ge hm aBar (le_rfl : 1 ≤ ((1 : Fin 2) : ℕ))]; simp
          rw [hc0, hc1]; ring
        rw [hcongr]; simp
      rw [hphi_α, hphi0]; field_simp [hα.1.ne']; ring
    have hlim : Tendsto (fun α : ℝ ↦ -2 + α) (𝓝[>] 0) (𝓝 (-2)) := by
      have hc : Continuous (fun α : ℝ ↦ -2 + α) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' hev.symm

/-! #### Repaired Sobolev $W^{1,2}_n[0, T]$ Superdifferential and Theorem 3 -/

/-- Repaired Sobolev superdifferential $\overline{\partial}\Phi(x) \subset
\mathrm{WeakDual}\;\mathbb{R}\;(W^{1,2}_n[0, T])$ of $\Phi$ at $x \in W^{1,2}_n[0, T]$:
functionals $w \in (W^{1,2}_n[0, T])^*$ represented by $L^2_n[0, T]$ selectors $(w_1, w_2)$ with
$(w_1(t), w_2(t)) \in \overline{\partial}(h^2)(x(t), \dot{x}(t))$ a.e. on $[0, T]$. -/
noncomputable def sobolevSuperdiffPhi {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (T : ℝ)
    (x : SobolevH1On n T) : Set (WeakDual ℝ (SobolevH1On n T)) :=
  {w : WeakDual ℝ (SobolevH1On n T) |
    ∃ (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)),
      IntervalIntegrable w₁ volume 0 T ∧
      IntervalIntegrable (fun t ↦ ‖w₁ t‖ ^ 2) volume 0 T ∧
      IntervalIntegrable w₂ volume 0 T ∧
      IntervalIntegrable (fun t ↦ ‖w₂ t‖ ^ 2) volume 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
        WithLp.toLp 2 (w₁ t, w₂ t) ∈
          hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)) ∧
      ∀ g : SobolevH1On n T,
        w g = ∫ t in (0 : ℝ)..T,
          (inner ℝ (w₁ t) (g t) + inner ℝ (w₂ t) (SobolevH1On.weakDeriv g t))}

/-- Definitional unfolding of `sobolevSuperdiffPhi`. -/
theorem sobolevSuperdiffPhi_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (T : ℝ) (x : SobolevH1On n T) :
    sobolevSuperdiffPhi hm A aBar T x =
      {w : WeakDual ℝ (SobolevH1On n T) |
        ∃ (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)),
          IntervalIntegrable w₁ volume 0 T ∧
          IntervalIntegrable (fun t ↦ ‖w₁ t‖ ^ 2) volume 0 T ∧
          IntervalIntegrable w₂ volume 0 T ∧
          IntervalIntegrable (fun t ↦ ‖w₂ t‖ ^ 2) volume 0 T ∧
          (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
            WithLp.toLp 2 (w₁ t, w₂ t) ∈
              hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)) ∧
          ∀ g : SobolevH1On n T,
            w g = ∫ t in (0 : ℝ)..T,
              (inner ℝ (w₁ t) (g t) + inner ℝ (w₂ t) (SobolevH1On.weakDeriv g t))} := rfl

private lemma sobolev_ae_icc_of_le_zero {T : ℝ} (hT : T ≤ 0)
    (P : ℝ → Prop) : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → P t := by
  rcases eq_or_lt_of_le hT with rfl | hlt
  · have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [h0] with t ht hmem
    rw [Set.Icc_self, Set.mem_singleton_iff] at hmem
    exact absurd hmem ht
  · exact Eventually.of_forall fun t hmem ↦
      absurd hmem (Set.Icc_eq_empty (not_le_of_gt hlt) ▸ Set.notMem_empty t)

private lemma sobolev_eq_zero_of_le_zero {n : ℕ} {T : ℝ} (hT : T ≤ 0)
    (g : SobolevH1On n T) (f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    ∫ t in (0 : ℝ)..T, (inner ℝ (f₁ t) (g t) + inner ℝ (f₂ t) (SobolevH1On.weakDeriv g t)) =
      0 := by
  rcases eq_or_lt_of_le hT with rfl | hlt
  · simp
  · have hemp : Set.Icc 0 T = ∅ := Set.Icc_eq_empty (not_le_of_gt hlt)
    have hg0 : ∀ t : ℝ, g t = 0 := fun t ↦ g.eq_zero_of_notMem t (hemp ▸ Set.notMem_empty t)
    have hw0 : ∀ t : ℝ, SobolevH1On.weakDeriv g t = 0 := fun t ↦
      Set.indicator_of_notMem (hemp ▸ Set.notMem_empty t) _
    simp [hg0, hw0]

private lemma sobolevFun_aestronglyMeasurable {n : ℕ} {T : ℝ} (g : SobolevH1On n T) :
    AEStronglyMeasurable (g : ℝ → EuclideanSpace ℝ (Fin n)) (volume.restrict (Set.Ioc 0 T)) :=
  (g.continuousOn_Icc.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private lemma sobolevFun_memLp {n : ℕ} {T : ℝ} (g : SobolevH1On n T) :
    MemLp (g : ℝ → EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Set.Ioc 0 T)) := by
  refine (memLp_two_iff_integrable_sq_norm (sobolevFun_aestronglyMeasurable g)).mpr ?_
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn g.continuousOn_Icc).isBounded.exists_norm_le
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((sobolevFun_aestronglyMeasurable g).norm.pow 2) (C ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC (g t) ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩) 2

private lemma weakDeriv_memLp {n : ℕ} {T : ℝ} (hT : 0 < T) (g : SobolevH1On n T) :
    MemLp (SobolevH1On.weakDeriv g) 2 (volume.restrict (Set.Ioc 0 T)) :=
  (memLp_two_iff_integrable_sq_norm g.weakDeriv_spec.1.1.aestronglyMeasurable).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp g.weakDeriv_spec.2.1)

private lemma memLp_sq_norm_integrable {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} {f : ℝ → F} (hf : MemLp f 2 μ) :
    Integrable (fun t ↦ ‖f t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma aestronglyMeasurable_toLp_pair {n : ℕ} {μ : Measure ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t ↦ (WithLp.toLp 2 (f t, g t) : HXZ n)) μ := by
  have hcont : Continuous (Function.uncurry
      (fun a b : EuclideanSpace ℝ (Fin n) ↦ (WithLp.toLp 2 (a, b) : HXZ n))) :=
    (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).symm.continuous
  exact hcont.comp_aestronglyMeasurable₂ hf hg

private noncomputable def sobolevPair {n : ℕ} {T : ℝ} (g : SobolevH1On n T) (t : ℝ) : HXZ n :=
  WithLp.toLp 2 (g t, SobolevH1On.weakDeriv g t)

private lemma sobolevPair_memLp {n : ℕ} {T : ℝ} (hT : 0 < T) (g : SobolevH1On n T) :
    MemLp (sobolevPair g) 2 (volume.restrict (Set.Ioc 0 T)) := by
  have haesm : AEStronglyMeasurable (sobolevPair g) (volume.restrict (Set.Ioc 0 T)) :=
    aestronglyMeasurable_toLp_pair (sobolevFun_aestronglyMeasurable g)
      g.weakDeriv_spec.1.1.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  refine ((memLp_sq_norm_integrable (sobolevFun_memLp g)).add
    (memLp_sq_norm_integrable (weakDeriv_memLp hT g))).congr
    (Eventually.of_forall fun t ↦ ?_)
  simp [sobolevPair, WithLp.prod_norm_sq_eq_of_L2]

private lemma weakDeriv_linear_ae {n : ℕ} {T : ℝ} (hT : 0 < T)
    (g₁ g₂ : SobolevH1On n T) (a b : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      SobolevH1On.weakDeriv (a • g₁ + b • g₂) t =
        a • SobolevH1On.weakDeriv g₁ t + b • SobolevH1On.weakDeriv g₂ t := by
  have hi : IntervalIntegrable
      (fun t ↦ a • SobolevH1On.weakDeriv g₁ t + b • SobolevH1On.weakDeriv g₂ t) volume 0 T :=
    (g₁.weakDeriv_spec.1.smul a).add (g₂.weakDeriv_spec.1.smul b)
  have heq : ∀ t ∈ Set.Icc 0 T, (a • g₁ + b • g₂) t = (a • g₁ + b • g₂) 0 +
      ∫ τ in (0 : ℝ)..t, (a • SobolevH1On.weakDeriv g₁ τ + b • SobolevH1On.weakDeriv g₂ τ) := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
    simp only [SobolevH1On.add_apply, SobolevH1On.smul_apply]
    have hadd_int := intervalIntegral.integral_add
      ((g₁.weakDeriv_spec.1.smul a).mono_set hsub) ((g₂.weakDeriv_spec.1.smul b).mono_set hsub)
    simp only [Pi.smul_apply] at hadd_int
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul] at hadd_int
    rw [g₁.weakDeriv_spec.2.2 t ht, g₂.weakDeriv_spec.2.2 t ht, smul_add, smul_add,
      add_add_add_comm, ← hadd_int]
  have hae := (a • g₁ + b • g₂).weakDeriv_ae_unique hi heq
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with t ht hlt
  exact (hlt (Set.Ioc_subset_Icc_self ht)).symm

private noncomputable def sobolevToL2L {n : ℕ} {T : ℝ} (hT : 0 < T) :
    SobolevH1On n T →L[ℝ] Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (sobolevPair_memLp hT g).toLp (sobolevPair g)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(sobolevPair_memLp hT (g₁ + g₂)).coeFn_toLp,
          (sobolevPair_memLp hT g₁).coeFn_toLp, (sobolevPair_memLp hT g₂).coeFn_toLp,
          weakDeriv_linear_ae hT g₁ g₂ 1 1,
          Lp.coeFn_add ((sobolevPair_memLp hT g₁).toLp (sobolevPair g₁))
            ((sobolevPair_memLp hT g₂).toLp (sobolevPair g₂))] with t h12 h1 h2 hwd hadd
        rw [hadd, Pi.add_apply, h12, h1, h2]
        simp only [sobolevPair, one_smul] at hwd ⊢
        rw [WithLp.ext_iff, Prod.ext_iff]; exact ⟨rfl, hwd⟩
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(sobolevPair_memLp hT (c • g)).coeFn_toLp,
          (sobolevPair_memLp hT g).coeFn_toLp,
          weakDeriv_linear_ae hT g g c 0,
          Lp.coeFn_smul c ((sobolevPair_memLp hT g).toLp (sobolevPair g))] with t hcg hg hwd hsm
        rw [hsm, Pi.smul_apply, hcg, hg]
        simp only [sobolevPair, zero_smul, add_zero] at hwd ⊢
        rw [WithLp.ext_iff, Prod.ext_iff]; exact ⟨rfl, hwd⟩ }
    1
    (fun g ↦ by
      rw [one_mul]
      change ‖(sobolevPair_memLp hT g).toLp (sobolevPair g)‖ ≤ ‖g‖
      refine le_of_sq_le_sq ?_ (norm_nonneg g)
      have hsq : ‖(sobolevPair_memLp hT g).toLp (sobolevPair g)‖ ^ 2 =
          ∫ t, ‖sobolevPair g t‖ ^ 2 ∂(volume.restrict (Set.Ioc 0 T)) := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(sobolevPair_memLp hT g).coeFn_toLp] with t ht
        rw [ht, real_inner_self_eq_norm_sq]
      rw [hsq, SobolevH1On.norm_sq_eq]
      have hsum : ∫ t, ‖sobolevPair g t‖ ^ 2 ∂(volume.restrict (Set.Ioc 0 T)) =
          ∫ t, ‖g t‖ ^ 2 ∂(volume.restrict (Set.Ioc 0 T)) +
          ∫ t, ‖SobolevH1On.weakDeriv g t‖ ^ 2 ∂(volume.restrict (Set.Ioc 0 T)) := by
        rw [← integral_add (memLp_sq_norm_integrable (sobolevFun_memLp g))
          (memLp_sq_norm_integrable (weakDeriv_memLp hT g))]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [sobolevPair, WithLp.prod_norm_sq_eq_of_L2]
      rw [hsum, ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le])

private noncomputable def sobolevFunctional {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u : Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T))) : WeakDual ℝ (SobolevH1On n T) :=
  StrongDual.toWeakDual
    ((InnerProductSpace.toDual ℝ (Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T))) u).comp
      (sobolevToL2L hT))

private lemma sobolevFunctional_eq_integral {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u : Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T))) (g : SobolevH1On n T) :
    sobolevFunctional hT u g = ∫ t in (0 : ℝ)..T,
      (inner ℝ (u t).fst (g t) + inner ℝ (u t).snd (SobolevH1On.weakDeriv g t)) := by
  change inner ℝ u ((sobolevPair_memLp hT g).toLp (sobolevPair g)) = _
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hT.le]
  refine integral_congr_ae ?_
  filter_upwards [(sobolevPair_memLp hT g).coeFn_toLp] with t ht
  rw [ht, sobolevPair, WithLp.prod_inner_apply]; rfl

private lemma integrable_of_memLp_ioc {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} {f : ℝ → F} (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    Integrable f (volume.restrict (Set.Ioc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact hf.integrable one_le_two

private lemma lp_fst_snd_intervalIntegrable {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u : Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable (fun t ↦ (u t).fst) volume 0 T ∧
    IntervalIntegrable (fun t ↦ ‖(u t).fst‖ ^ 2) volume 0 T ∧
    IntervalIntegrable (fun t ↦ (u t).snd) volume 0 T ∧
    IntervalIntegrable (fun t ↦ ‖(u t).snd‖ ^ 2) volume 0 T := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hu_sq : Integrable (fun t ↦ ‖u t‖ ^ 2) μT := memLp_sq_norm_integrable (Lp.memLp u)
  have hfst_aesm : AEStronglyMeasurable (fun t ↦ (u t).fst) μT :=
    (continuous_fst.comp (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).continuous).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hsnd_aesm : AEStronglyMeasurable (fun t ↦ (u t).snd) μT :=
    (continuous_snd.comp (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).continuous).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hfst_sq : Integrable (fun t ↦ ‖(u t).fst‖ ^ 2) μT :=
    hu_sq.mono' (hfst_aesm.norm.pow 2) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), WithLp.prod_norm_sq_eq_of_L2 (u t)]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have hsnd_sq : Integrable (fun t ↦ ‖(u t).snd‖ ^ 2) μT :=
    hu_sq.mono' (hsnd_aesm.norm.pow 2) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), WithLp.prod_norm_sq_eq_of_L2 (u t)]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have hfst_int : Integrable (fun t ↦ (u t).fst) μT :=
    integrable_of_memLp_ioc ((memLp_two_iff_integrable_sq_norm hfst_aesm).mpr hfst_sq)
  have hsnd_int : Integrable (fun t ↦ (u t).snd) μT :=
    integrable_of_memLp_ioc ((memLp_two_iff_integrable_sq_norm hsnd_aesm).mpr hsnd_sq)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hfst_int,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hfst_sq,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hsnd_int,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hsnd_sq⟩

private lemma isCompact_hNormSqSuperdiff {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (y v : EuclideanSpace ℝ (Fin n)) :
    IsCompact (hNormSqSuperdiff hm A aBar y v) := by
  rw [hNormSqSuperdiff_def]
  refine (finset_sum_nonempty_isCompact (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_).2
  rw [hCoordSqSuperdiff_def]; split_ifs
  · exact ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
  · have hci := hCoordSuperdiff_nonempty_isCompact hm A aBar i y v
    exact ⟨hci.1.smul_set, hci.2.smul _⟩

private lemma convex_finset_sum {H ι : Type*} [AddCommMonoid H] [Module ℝ H]
    (s : Finset ι) (S : ι → Set H) (hS : ∀ i ∈ s, Convex ℝ (S i)) :
    Convex ℝ (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact convex_singleton 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hS a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma convex_hCoordTermSet {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : Convex ℝ (hCoordTermSet c y j) := by
  rw [hCoordTermSet_def]
  split_ifs
  · exact convex_singleton _
  · exact convex_singleton _
  · exact convex_convexHull ℝ _

private lemma convex_hNormSqSuperdiff {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (y v : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (hNormSqSuperdiff hm A aBar y v) := by
  rw [hNormSqSuperdiff_def]
  refine convex_finset_sum Finset.univ _ fun i _ ↦ ?_
  rw [hCoordSqSuperdiff_def]; split_ifs
  · exact convex_singleton 0
  · refine Convex.smul ?_ (2 * hCoord hm A aBar i y v)
    rw [hCoordSuperdiff_def]; split_ifs with hi
    · exact (convex_singleton _).add
        (convex_finset_sum Finset.univ _ fun j _ ↦ convex_hCoordTermSet (aBar ⟨i, hi⟩) y j)
    · exact convex_singleton _

/-- Nonemptiness of the repaired Sobolev superdifferential `sobolevSuperdiffPhi hm A aBar T x`
for every $x \in W^{1,2}_n[0, T]$ when $\overline{a}_k \ge 0$. -/
theorem sobolevSuperdiffPhi_nonempty {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (T : ℝ) (x : SobolevH1On n T) :
    (sobolevSuperdiffPhi hm A aBar T x).Nonempty := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, 0, 0, IntervalIntegrable.zero, by simp, IntervalIntegrable.zero, by simp,
      sobolev_ae_icc_of_le_zero hT _, fun g ↦ (sobolev_eq_zero_of_le_zero hT g 0 0).symm⟩
  · let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let u₀ : ℝ → HXZ n := fun t ↦ hNormSqMinElem hm A aBar (x t) (SobolevH1On.weakDeriv x t) 0
    have hu₀_aesm : AEStronglyMeasurable u₀ μT :=
      aestronglyMeasurable_hNormSqMinElem_comp hm A aBar (sobolevFun_aestronglyMeasurable x)
        x.weakDeriv_spec.1.1.aestronglyMeasurable aestronglyMeasurable_const
    obtain ⟨C, _, hC⟩ := norm_hNormSqSuperdiff_le hm A haBar
    have hu₀_memLp : MemLp u₀ 2 μT := by
      refine (memLp_two_iff_integrable_sq_norm hu₀_aesm).mpr ?_
      have hdom : Integrable (fun t ↦ 2 * C ^ 2 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2))
          μT :=
        ((memLp_sq_norm_integrable (sobolevFun_memLp x)).add
          (memLp_sq_norm_integrable (weakDeriv_memLp hT x))).const_mul _
      refine hdom.mono' (hu₀_aesm.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖u₀ t‖ ^ 2 ≤ (C * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hC (x t) (SobolevH1On.weakDeriv x t) (u₀ t)
            (hNormSqMinElem_mem hm A aBar (x t) (SobolevH1On.weakDeriv x t) 0)) 2
      exact h1.trans (by nlinarith [sq_nonneg (C * (‖x t‖ - ‖SobolevH1On.weakDeriv x t‖))])
    let u := hu₀_memLp.toLp u₀
    have hK_mem : ∀ᵐ t ∂μT, u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) := by
      filter_upwards [hu₀_memLp.coeFn_toLp] with t ht
      rw [ht]; exact hNormSqMinElem_mem hm A aBar (x t) (SobolevH1On.weakDeriv x t) 0
    have h_ae_icc : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
        WithLp.toLp 2 ((u t).fst, (u t).snd) ∈
          hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hK_mem
      have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hK_mem, h0] with t ht ht0 hcc
      exact ht ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht0), hcc.2⟩
    rcases lp_fst_snd_intervalIntegrable hT u with ⟨h1, h1_sq, h2, h2_sq⟩
    exact ⟨sobolevFunctional hT u, fun t ↦ (u t).fst, fun t ↦ (u t).snd,
      h1, h1_sq, h2, h2_sq, h_ae_icc, fun g ↦ sobolevFunctional_eq_integral hT u g⟩

private lemma sobolevSuperdiffPhi_eq_image_of_pos {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) {T : ℝ} (hT : 0 < T)
    (x : SobolevH1On n T) :
    sobolevSuperdiffPhi hm A aBar T x = sobolevFunctional hT ''
      {u : Lp (HXZ n) 2 (volume.restrict (Set.Ioc 0 T)) |
        ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)} := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  ext w; constructor
  · rintro ⟨w₁, w₂, hw₁, hw₁_sq, hw₂, hw₂_sq, hw_mem, hw_eq⟩
    let v₀ : ℝ → HXZ n := fun t ↦ WithLp.toLp 2 (w₁ t, w₂ t)
    have hv₀_aesm : AEStronglyMeasurable v₀ μT :=
      aestronglyMeasurable_toLp_pair hw₁.1.aestronglyMeasurable hw₂.1.aestronglyMeasurable
    have hv₀_memLp : MemLp v₀ 2 μT := by
      refine (memLp_two_iff_integrable_sq_norm hv₀_aesm).mpr ?_
      have hint : Integrable (fun t ↦ ‖w₁ t‖ ^ 2 + ‖w₂ t‖ ^ 2) μT :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hw₁_sq.add hw₂_sq)
      exact hint.congr (Eventually.of_forall fun t ↦ by simp [v₀, WithLp.prod_norm_sq_eq_of_L2])
    let u := hv₀_memLp.toLp v₀
    have hu_ae : u =ᵐ[μT] v₀ := hv₀_memLp.coeFn_toLp
    refine ⟨u, ?_, ?_⟩
    · change ∀ᵐ t ∂μT, u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hw_mem] with t ht hmem hcc
      rw [ht]; exact hcc (Set.Ioc_subset_Icc_self hmem)
    · refine DFunLike.ext _ _ fun g ↦ ?_
      rw [sobolevFunctional_eq_integral hT u g, hw_eq g,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with t ht
      rw [ht]; rfl
  · rintro ⟨u, hu, rfl⟩
    change ∀ᵐ t ∂μT, u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) at hu
    rcases lp_fst_snd_intervalIntegrable hT u with ⟨h1, h1_sq, h2, h2_sq⟩
    have h_ae_icc : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
        WithLp.toLp 2 ((u t).fst, (u t).snd) ∈
          hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hu
      have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hu, h0] with t ht ht0 hcc
      exact ht ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht0), hcc.2⟩
    exact ⟨fun t ↦ (u t).fst, fun t ↦ (u t).snd,
      h1, h1_sq, h2, h2_sq, h_ae_icc, fun g ↦ sobolevFunctional_eq_integral hT u g⟩

private lemma sobolevSuperdiffPhi_eq_singleton_zero_of_le_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) {T : ℝ} (hT : T ≤ 0)
    (x : SobolevH1On n T) : sobolevSuperdiffPhi hm A aBar T x = {0} := by
  ext w; simp only [Set.mem_singleton_iff]; constructor
  · rintro ⟨w₁, w₂, _, _, _, _, _, hw_eq⟩
    refine DFunLike.ext w 0 fun g ↦ ?_
    rw [hw_eq g, sobolev_eq_zero_of_le_zero hT g w₁ w₂]; rfl
  · rintro rfl
    exact ⟨0, 0, IntervalIntegrable.zero, by simp, IntervalIntegrable.zero, by simp,
      sobolev_ae_icc_of_le_zero hT _, fun g ↦ (sobolev_eq_zero_of_le_zero hT g 0 0).symm⟩

/-- Convexity of the repaired Sobolev superdifferential `sobolevSuperdiffPhi hm A aBar T x`. -/
theorem sobolevSuperdiffPhi_convex {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (T : ℝ) (x : SobolevH1On n T) :
    Convex ℝ (sobolevSuperdiffPhi hm A aBar T x) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [sobolevSuperdiffPhi_eq_singleton_zero_of_le_zero hm A aBar hT x]; exact convex_singleton 0
  · let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let K : Set (Lp (HXZ n) 2 μT) :=
      {u | ∀ᵐ t ∂μT, u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)}
    have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦ by
      filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
        Lp.coeFn_smul b v] with t hut hvt hadd ha_smul hb_smul
      rw [hadd, Pi.add_apply, ha_smul, Pi.smul_apply, hb_smul, Pi.smul_apply]
      exact convex_hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) hut hvt ha hb hab
    let L : Lp (HXZ n) 2 μT →ₗ[ℝ] WeakDual ℝ (SobolevH1On n T) :=
      { toFun := sobolevFunctional hT
        map_add' := fun u v ↦ DFunLike.ext _ _ fun g ↦ by
          simp only [sobolevFunctional, map_add]; rfl
        map_smul' := fun c u ↦ DFunLike.ext _ _ fun g ↦ by
          simp only [sobolevFunctional, map_smul]; rfl }
    rw [sobolevSuperdiffPhi_eq_image_of_pos hm A aBar hT x]
    exact hK_conv.linear_image L

/-- Weak-* compactness of the repaired Sobolev superdifferential
`sobolevSuperdiffPhi hm A aBar T x` in `WeakDual ℝ (SobolevH1On n T)`. -/
theorem sobolevSuperdiffPhi_isCompact {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (T : ℝ) (x : SobolevH1On n T) :
    IsCompact (sobolevSuperdiffPhi hm A aBar T x) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [sobolevSuperdiffPhi_eq_singleton_zero_of_le_zero hm A aBar hT x]; exact isCompact_singleton
  · let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let E := Lp (HXZ n) 2 μT
    let K : Set E :=
      {u | ∀ᵐ t ∂μT, u t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)}
    have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦ by
      filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
        Lp.coeFn_smul b v] with t hut hvt hadd ha_smul hb_smul
      rw [hadd, Pi.add_apply, ha_smul, Pi.smul_apply, hb_smul, Pi.smul_apply]
      exact convex_hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) hut hvt ha hb hab
    have hK_closed : IsClosed K := by
      refine isSeqClosed_iff_isClosed.mp fun u u_lim hu_mem hu_lim ↦ ?_
      obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
      have hall : ∀ᵐ t ∂μT,
          ∀ k, u (φ k) t ∈ hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t) :=
        ae_all_iff.mpr fun k ↦ hu_mem (φ k)
      filter_upwards [hφ_ae, hall] with t ht_lim ht_mem
      exact (isCompact_hNormSqSuperdiff hm A aBar (x t)
        (SobolevH1On.weakDeriv x t)).isClosed.mem_of_tendsto ht_lim (Eventually.of_forall ht_mem)
    obtain ⟨C, _, hC⟩ := norm_hNormSqSuperdiff_le hm A haBar
    let R : ℝ := Real.sqrt (2 * C ^ 2 * ‖x‖ ^ 2)
    have hK_bdd : K ⊆ Metric.closedBall (0 : E) R := fun u hu ↦ by
      rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂μT := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
      have hdom : Integrable (fun t ↦ 2 * C ^ 2 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2))
          μT :=
        ((memLp_sq_norm_integrable (sobolevFun_memLp x)).add
          (memLp_sq_norm_integrable (weakDeriv_memLp hT x))).const_mul _
      have hint_le : ∫ t, ‖u t‖ ^ 2 ∂μT ≤
          ∫ t, 2 * C ^ 2 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2) ∂μT := by
        refine integral_mono_ae (memLp_sq_norm_integrable (Lp.memLp u)) hdom ?_
        filter_upwards [hu] with t ht
        have h1 : ‖u t‖ ^ 2 ≤ (C * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (hC (x t) (SobolevH1On.weakDeriv x t) (u t) ht) 2
        exact h1.trans (by nlinarith [sq_nonneg (C * (‖x t‖ - ‖SobolevH1On.weakDeriv x t‖))])
      have hrhs : ∫ t, 2 * C ^ 2 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2) ∂μT =
          2 * C ^ 2 * ‖x‖ ^ 2 := by
        rw [integral_const_mul, integral_add (memLp_sq_norm_integrable (sobolevFun_memLp x))
          (memLp_sq_norm_integrable (weakDeriv_memLp hT x)),
          ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le,
          SobolevH1On.norm_sq_eq]
      linarith
    let Φ_E : E → WeakDual ℝ E := fun u ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E u)
    have hBall_eq : Φ_E '' Metric.closedBall (0 : E) R =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
      ext ψ; simp only [Set.mem_image, mem_closedBall_zero_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [Φ_E, LinearIsometryEquiv.norm_map] using hu
      · intro hψ
        refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual ψ), ?_, ?_⟩
        · simpa [LinearIsometryEquiv.norm_map] using hψ
        · exact DFunLike.ext _ _ fun u ↦ by simp [Φ_E]
    have hBall_cpt : IsCompact (Φ_E '' Metric.closedBall (0 : E) R) :=
      hBall_eq ▸ WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) R
    have hΦK_closed : IsClosed (Φ_E '' K) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ψ hψ
      let u₀ : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual ψ)
      have hu₀_not : u₀ ∉ K := fun hu₀ ↦ hψ ⟨u₀, hu₀, DFunLike.ext _ _ fun v ↦ by simp [Φ_E, u₀]⟩
      obtain ⟨f, c, hf_lt, hf_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hu₀_not
      let v : E := (InnerProductSpace.toDual ℝ E).symm f
      have hv_eval : ∀ u : E, (Φ_E u) v = f u := fun u ↦ by
        change inner ℝ u v = f u
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      refine mem_nhds_iff.mpr ⟨{ψ' : WeakDual ℝ E | ψ' v < c}, ?_,
        isOpen_lt (WeakDual.eval_continuous v) continuous_const, ?_⟩
      · rintro ψ' hlt ⟨u, hu, rfl⟩
        rw [Set.mem_ofPred_eq, hv_eval u] at hlt
        exact absurd (hf_gt u hu) (not_lt.mpr hlt.le)
      · change ψ v < c
        rw [show ψ v = (Φ_E u₀) v by simp [Φ_E, u₀], hv_eval u₀]
        exact hf_lt
    have hΦK_cpt : IsCompact (Φ_E '' K) :=
      hBall_cpt.of_isClosed_subset hΦK_closed (Set.image_mono hK_bdd)
    let adj : WeakDual ℝ E → WeakDual ℝ (SobolevH1On n T) :=
      fun ψ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp (sobolevToL2L hT))
    have hadj_cont : Continuous adj :=
      WeakBilin.continuous_of_continuous_eval _ fun g ↦ WeakDual.eval_continuous (sobolevToL2L hT g)
    have hadj_eq : ∀ u : E, adj (Φ_E u) = sobolevFunctional hT u :=
      fun u ↦ DFunLike.ext _ _ fun g ↦ rfl
    rw [sobolevSuperdiffPhi_eq_image_of_pos hm A aBar hT x]
    have himg : sobolevFunctional hT '' K = adj '' (Φ_E '' K) := by
      ext w; simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨Φ_E u, ⟨u, hu, rfl⟩, hadj_eq u⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hadj_eq u).symm⟩
    rw [himg]
    exact hΦK_cpt.image hadj_cont

private lemma hCoord_zero_zero {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) : hCoord hm A aBar i 0 0 = 0 := by
  rw [hCoord_def, filippovRadius_def]; split_ifs <;> simp

private lemma abs_hNormSq_sub_le {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ y₁ v₁ y₂ v₂ : EuclideanSpace ℝ (Fin n),
      |hNormSq hm A aBar y₁ v₁ - hNormSq hm A aBar y₂ v₂| ≤
        Cq * (‖y₁ - y₂‖ + ‖v₁ - v₂‖) * (‖y₁‖ + ‖v₁‖ + ‖y₂‖ + ‖v₂‖) := by
  choose Ki hKi using fun i : Fin n ↦ lipschitzWith_hCoord hm A aBar i
  refine ⟨∑ i : Fin n, (Ki i : ℝ) ^ 2, Finset.sum_nonneg fun i _ ↦ sq_nonneg _,
    fun y₁ v₁ y₂ v₂ ↦ ?_⟩
  rw [hNormSq_def, hNormSq_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |hCoord hm A aBar i y₁ v₁ ^ 2 - hCoord hm A aBar i y₂ v₂ ^ 2| ≤
        (Ki i : ℝ) ^ 2 * (‖y₁ - y₂‖ + ‖v₁ - v₂‖) * (‖y₁‖ + ‖v₁‖ + ‖y₂‖ + ‖v₂‖) := fun i _ ↦ by
    have hdist : ∀ a b c d : EuclideanSpace ℝ (Fin n),
        dist (a, b) (c, d) ≤ ‖a - c‖ + ‖b - d‖ := fun a b c d ↦ by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hd12 : |hCoord hm A aBar i y₁ v₁ - hCoord hm A aBar i y₂ v₂| ≤
        (Ki i : ℝ) * (‖y₁ - y₂‖ + ‖v₁ - v₂‖) :=
      ((hKi i).dist_le_mul (y₁, v₁) (y₂, v₂)).trans
        (mul_le_mul_of_nonneg_left (hdist y₁ v₁ y₂ v₂) (Ki i).2)
    have hle0 : ∀ y v : EuclideanSpace ℝ (Fin n),
        hCoord hm A aBar i y v ≤ (Ki i : ℝ) * (‖y‖ + ‖v‖) := fun y v ↦ by
      have h := (hKi i).dist_le_mul (y, v) (0, 0)
      change |hCoord hm A aBar i y v - hCoord hm A aBar i 0 0| ≤
        (Ki i : ℝ) * dist (y, v) (0, 0) at h
      rw [hCoord_zero_zero, sub_zero, abs_of_nonneg (hCoord_nonneg hm A aBar i y v)] at h
      have hd0 : dist (y, v) (0, 0) ≤ ‖y‖ + ‖v‖ := by simpa using hdist y v 0 0
      exact h.trans (mul_le_mul_of_nonneg_left hd0 (Ki i).2)
    have hsum12 : hCoord hm A aBar i y₁ v₁ + hCoord hm A aBar i y₂ v₂ ≤
        (Ki i : ℝ) * (‖y₁‖ + ‖v₁‖ + ‖y₂‖ + ‖v₂‖) := by linarith [hle0 y₁ v₁, hle0 y₂ v₂]
    rw [show hCoord hm A aBar i y₁ v₁ ^ 2 - hCoord hm A aBar i y₂ v₂ ^ 2 =
      (hCoord hm A aBar i y₁ v₁ - hCoord hm A aBar i y₂ v₂) *
      (hCoord hm A aBar i y₁ v₁ + hCoord hm A aBar i y₂ v₂) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hCoord_nonneg hm A aBar i y₁ v₁)
        (hCoord_nonneg hm A aBar i y₂ v₂))]
    calc |hCoord hm A aBar i y₁ v₁ - hCoord hm A aBar i y₂ v₂| *
          (hCoord hm A aBar i y₁ v₁ + hCoord hm A aBar i y₂ v₂)
        ≤ ((Ki i : ℝ) * (‖y₁ - y₂‖ + ‖v₁ - v₂‖)) *
            ((Ki i : ℝ) * (‖y₁‖ + ‖v₁‖ + ‖y₂‖ + ‖v₂‖)) :=
          mul_le_mul hd12 hsum12
            (add_nonneg (hCoord_nonneg hm A aBar i y₁ v₁) (hCoord_nonneg hm A aBar i y₂ v₂))
            (mul_nonneg (Ki i).2 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = (Ki i : ℝ) ^ 2 * (‖y₁ - y₂‖ + ‖v₁ - v₂‖) * (‖y₁‖ + ‖v₁‖ + ‖y₂‖ + ‖v₂‖) := by ring
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_mul])

private lemma hxz_inner_toLp {n : ℕ} (p : HXZ n) (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ p.fst a + inner ℝ p.snd b = inner ℝ p (WithLp.toLp 2 (a, b)) := by
  rw [WithLp.prod_inner_apply]; rfl

/-- **Theorem 3 (Sobolev Superdifferentiability of $\Phi$ on $W^{1,2}_n[0, T]$)**:
for every $x \in W^{1,2}_n[0, T]$ and $\overline{a}_k \ge 0$, $\Phi$ is superdifferentiable at
$x$ in `WeakDual ℝ (SobolevH1On n T)` with superdifferential `sobolevSuperdiffPhi hm A aBar T x`. -/
theorem theorem_3_sobolev {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (T : ℝ) (x : SobolevH1On n T) :
    HasSobolevSuperdiffAt (phiSec5Sobolev hm A aBar T)
      (sobolevSuperdiffPhi hm A aBar T x) x := by
  refine ⟨sobolevSuperdiffPhi_nonempty hm A haBar T x,
    sobolevSuperdiffPhi_convex hm A aBar T x,
    sobolevSuperdiffPhi_isCompact hm A haBar T x, fun g ↦ ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · have hzero : ∀ y : SobolevH1On n T, phiSec5Sobolev hm A aBar T y = 0 := fun y ↦ by
      rw [phiSec5Sobolev_def]
      rcases eq_or_lt_of_le hT with rfl | hlt
      · simp
      · have hemp : Set.Icc 0 T = ∅ := Set.Icc_eq_empty (not_le_of_gt hlt)
        have hy0 : ∀ t : ℝ, y t = 0 := fun t ↦ y.eq_zero_of_notMem t (hemp ▸ Set.notMem_empty t)
        have hwy0 : ∀ t : ℝ, SobolevH1On.weakDeriv y t = 0 := fun t ↦
          Set.indicator_of_notMem (hemp ▸ Set.notMem_empty t) _
        have hns0 : hNormSq hm A aBar 0 0 = 0 := by rw [hNormSq_def]; simp [hCoord_zero_zero]
        simp [hy0, hwy0, hns0]
    rw [sobolevSuperdiffPhi_eq_singleton_zero_of_le_zero hm A aBar hT x]
    simp only [hzero, sub_self, zero_div, Set.image_singleton, csInf_singleton]
    exact tendsto_const_nhds
  · let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let uMin : ℝ → HXZ n := fun t ↦
      hNormSqMinElem hm A aBar (x t) (SobolevH1On.weakDeriv x t) (g t)
    have huMin_aesm : AEStronglyMeasurable uMin μT :=
      aestronglyMeasurable_hNormSqMinElem_comp hm A aBar (sobolevFun_aestronglyMeasurable x)
        x.weakDeriv_spec.1.1.aestronglyMeasurable (sobolevFun_aestronglyMeasurable g)
    obtain ⟨C, _, hC⟩ := norm_hNormSqSuperdiff_le hm A haBar
    have huMin_memLp : MemLp uMin 2 μT := by
      refine (memLp_two_iff_integrable_sq_norm huMin_aesm).mpr ?_
      have hdom : Integrable (fun t ↦ 2 * C ^ 2 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2))
          μT :=
        (((memLp_sq_norm_integrable (sobolevFun_memLp x)).add
          (memLp_sq_norm_integrable (weakDeriv_memLp hT x))).const_mul (2 * C ^ 2)).congr
          (Eventually.of_forall fun t ↦ by simp [mul_add])
      refine hdom.mono' (huMin_aesm.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖uMin t‖ ^ 2 ≤ (C * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hC (x t) (SobolevH1On.weakDeriv x t) (uMin t)
            (hNormSqMinElem_mem hm A aBar (x t) (SobolevH1On.weakDeriv x t) (g t))) 2
      exact h1.trans (by nlinarith [sq_nonneg (C * (‖x t‖ - ‖SobolevH1On.weakDeriv x t‖))])
    let wMin := sobolevFunctional hT (huMin_memLp.toLp uMin)
    have hwMin_mem : wMin ∈ sobolevSuperdiffPhi hm A aBar T x := by
      rw [sobolevSuperdiffPhi_eq_image_of_pos hm A aBar hT x]
      refine ⟨huMin_memLp.toLp uMin, ?_, rfl⟩
      filter_upwards [huMin_memLp.coeFn_toLp] with t ht
      rw [ht]; exact hNormSqMinElem_mem hm A aBar (x t) (SobolevH1On.weakDeriv x t) (g t)
    have hwMin_val : wMin g = ∫ t in (0 : ℝ)..T,
        sInf ((fun u ↦ inner ℝ u (WithLp.toLp 2 (g t, SobolevH1On.weakDeriv g t))) ''
          hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t)) := by
      rw [sobolevFunctional_eq_integral hT (huMin_memLp.toLp uMin) g,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine integral_congr_ae ?_
      filter_upwards [huMin_memLp.coeFn_toLp] with t ht
      rw [ht, hxz_inner_toLp, inner_hNormSqMinElem_eq_sInf hm A haBar (x t)
        (SobolevH1On.weakDeriv x t) (g t) (SobolevH1On.weakDeriv g t)]
    have hsInf_eq : sInf ((fun w : WeakDual ℝ (SobolevH1On n T) ↦ w g) ''
        sobolevSuperdiffPhi hm A aBar T x) = wMin g := by
      refine IsLeast.csInf_eq ⟨⟨wMin, hwMin_mem, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [sobolevSuperdiffPhi_eq_image_of_pos hm A aBar hT x] at hw
      rcases hw with ⟨u, hu, rfl⟩
      change _ ≤ sobolevFunctional hT u g
      rw [hwMin_val, sobolevFunctional_eq_integral hT u g,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      have hi1 : Integrable (fun t ↦ sInf ((fun w₀ ↦
          inner ℝ w₀ (WithLp.toLp 2 (g t, SobolevH1On.weakDeriv g t))) ''
          hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t))) μT := by
        have hcongr : (fun t ↦ sInf ((fun w₀ ↦
            inner ℝ w₀ (WithLp.toLp 2 (g t, SobolevH1On.weakDeriv g t))) ''
            hNormSqSuperdiff hm A aBar (x t) (SobolevH1On.weakDeriv x t))) =ᵐ[μT]
            fun t ↦ inner ℝ ((huMin_memLp.toLp uMin) t) ((sobolevToL2L hT g) t) := by
          filter_upwards [huMin_memLp.coeFn_toLp,
            (sobolevPair_memLp hT g).coeFn_toLp] with t ht1 ht2
          change sInf _ = inner ℝ ((huMin_memLp.toLp uMin) t)
            ((sobolevPair_memLp hT g).toLp (sobolevPair g) t)
          rw [ht1, ht2, sobolevPair, inner_hNormSqMinElem_eq_sInf hm A haBar (x t)
            (SobolevH1On.weakDeriv x t) (g t) (SobolevH1On.weakDeriv g t)]
        rw [integrable_congr hcongr]
        exact MeasureTheory.L2.integrable_inner (huMin_memLp.toLp uMin) (sobolevToL2L hT g)
      have hi2 : Integrable (fun t ↦ inner ℝ (u t).fst (g t) +
          inner ℝ (u t).snd (SobolevH1On.weakDeriv g t)) μT := by
        have hcongr : (fun t ↦ inner ℝ (u t).fst (g t) +
            inner ℝ (u t).snd (SobolevH1On.weakDeriv g t)) =ᵐ[μT]
            fun t ↦ inner ℝ (u t) ((sobolevPair_memLp hT g).toLp (sobolevPair g) t) := by
          filter_upwards [(sobolevPair_memLp hT g).coeFn_toLp] with t ht
          rw [ht, sobolevPair, WithLp.prod_inner_apply]; rfl
        rw [integrable_congr hcongr]
        exact MeasureTheory.L2.integrable_inner u ((sobolevPair_memLp hT g).toLp (sobolevPair g))
      refine integral_mono_ae hi1 hi2 ?_
      filter_upwards [hu] with t hut
      rw [hxz_inner_toLp]
      exact csInf_le ((isCompact_hNormSqSuperdiff hm A aBar (x t)
        (SobolevH1On.weakDeriv x t)).image
        (continuous_id.inner continuous_const)).bddBelow ⟨u t, hut, rfl⟩
    obtain ⟨Cq, hCq0, hCq⟩ := abs_hNormSq_sub_le hm A aBar
    have hint_sq : ∀ (y v : ℝ → EuclideanSpace ℝ (Fin n)),
        MemLp y 2 μT → MemLp v 2 μT →
        IntervalIntegrable (fun t ↦ hNormSq hm A aBar (y t) (v t)) volume 0 T := by
      intro y v hy hv
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hdom : Integrable (fun t ↦ 2 * Cq * (‖y t‖ ^ 2 + ‖v t‖ ^ 2)) μT :=
        (((memLp_sq_norm_integrable hy).add (memLp_sq_norm_integrable hv)).const_mul
          (2 * Cq)).congr (Eventually.of_forall fun t ↦ by simp [mul_add])
      have haesm : AEStronglyMeasurable (fun t ↦ hNormSq hm A aBar (y t) (v t)) μT :=
        (continuous_hNormSq hm A aBar :
          Continuous (Function.uncurry (hNormSq hm A aBar))).comp_aestronglyMeasurable₂
          hy.aestronglyMeasurable hv.aestronglyMeasurable
      refine hdom.mono' haesm (Eventually.of_forall fun t ↦ ?_)
      have h0 := hCq (y t) (v t) 0 0
      have hns0 : hNormSq hm A aBar 0 0 = 0 := by rw [hNormSq_def]; simp [hCoord_zero_zero]
      rw [hns0, sub_zero, abs_of_nonneg (hNormSq_nonneg hm A aBar (y t) (v t))] at h0
      rw [Real.norm_eq_abs, abs_of_nonneg (hNormSq_nonneg hm A aBar (y t) (v t))]
      have hsq2 : (‖y t‖ + ‖v t‖) ^ 2 ≤ 2 * (‖y t‖ ^ 2 + ‖v t‖ ^ 2) := by
        nlinarith [sq_nonneg (‖y t‖ - ‖v t‖)]
      calc hNormSq hm A aBar (y t) (v t)
          ≤ Cq * (‖y t - 0‖ + ‖v t - 0‖) * (‖y t‖ + ‖v t‖ + ‖(0 : EuclideanSpace ℝ (Fin n))‖ +
              ‖(0 : EuclideanSpace ℝ (Fin n))‖) := h0
        _ = Cq * (‖y t‖ + ‖v t‖) ^ 2 := by simp; ring
        _ ≤ Cq * (2 * (‖y t‖ ^ 2 + ‖v t‖ ^ 2)) := mul_le_mul_of_nonneg_left hsq2 hCq0
        _ = 2 * Cq * (‖y t‖ ^ 2 + ‖v t‖ ^ 2) := by ring
    let F : ℝ → ℝ → ℝ := fun α t ↦
      (hNormSq hm A aBar (x t + α • g t)
        (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) -
        hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)) / α
    have hF_eq : ∀ α : ℝ,
        (phiSec5Sobolev hm A aBar T (x + α • g) - phiSec5Sobolev hm A aBar T x) / α =
          ∫ t in (0 : ℝ)..T, F α t := fun α ↦ by
      have hwd_α : SobolevH1On.weakDeriv (x + α • g) =ᵐ[μT]
          fun t ↦ SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t := by
        filter_upwards [weakDeriv_linear_ae hT x g 1 α] with t ht
        simpa using ht
      have hphi_α : phiSec5Sobolev hm A aBar T (x + α • g) =
          ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (x t + α • g t)
            (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) := by
        rw [phiSec5Sobolev_def, intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_of_le hT.le]
        refine integral_congr_ae ?_
        filter_upwards [hwd_α] with t ht
        simp [ht]
      have hiα : IntervalIntegrable (fun t ↦ hNormSq hm A aBar (x t + α • g t)
          (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t)) volume 0 T :=
        hint_sq (fun t ↦ x t + α • g t)
          (fun t ↦ SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t)
          ((sobolevFun_memLp x).add ((sobolevFun_memLp g).const_smul α))
          ((weakDeriv_memLp hT x).add ((weakDeriv_memLp hT g).const_smul α))
      have hi0 : IntervalIntegrable (fun t ↦
          hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)) volume 0 T :=
        hint_sq x (SobolevH1On.weakDeriv x) (sobolevFun_memLp x) (weakDeriv_memLp hT x)
      rw [hphi_α, phiSec5Sobolev_def, ← intervalIntegral.integral_sub hiα hi0,
        ← intervalIntegral.integral_div]
    simp_rw [hF_eq]
    rw [hsInf_eq, hwMin_val]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 4 * Cq * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2 +
        ‖g t‖ ^ 2 + ‖SobolevH1On.weakDeriv g t‖ ^ 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun α ↦ ?_
      have hcont : Continuous (Function.uncurry (hNormSq hm A aBar)) :=
        continuous_hNormSq hm A aBar
      have ha1 : AEStronglyMeasurable (fun t ↦ hNormSq hm A aBar (x t + α • g t)
          (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t)) μT :=
        hcont.comp_aestronglyMeasurable₂
          ((sobolevFun_aestronglyMeasurable x).add
            ((sobolevFun_aestronglyMeasurable g).const_smul α))
          (x.weakDeriv_spec.1.1.aestronglyMeasurable.add
            (g.weakDeriv_spec.1.1.aestronglyMeasurable.const_smul α))
      have ha2 : AEStronglyMeasurable (fun t ↦
          hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)) μT :=
        hcont.comp_aestronglyMeasurable₂
          (sobolevFun_aestronglyMeasurable x) x.weakDeriv_spec.1.1.aestronglyMeasurable
      have hF_aesm : AEStronglyMeasurable (F α) μT :=
        ((ha1.sub ha2).const_mul α⁻¹).congr
          (Eventually.of_forall fun t ↦ by dsimp only [F]; simp only [Pi.sub_apply]; ring)
      rwa [Set.uIoc_of_le hT.le]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      refine Eventually.of_forall fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hα.1]
      have h0 := hCq (x t + α • g t) (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t)
        (x t) (SobolevH1On.weakDeriv x t)
      have hdy : ‖(x t + α • g t) - x t‖ = α * ‖g t‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
      have hdv : ‖(SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) -
          SobolevH1On.weakDeriv x t‖ = α * ‖SobolevH1On.weakDeriv g t‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
      have hy1 : ‖x t + α • g t‖ ≤ ‖x t‖ + ‖g t‖ := by
        calc ‖x t + α • g t‖ ≤ ‖x t‖ + ‖α • g t‖ := norm_add_le _ _
          _ = ‖x t‖ + α * ‖g t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
          _ ≤ ‖x t‖ + 1 * ‖g t‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_right hα.2.le (norm_nonneg _)) (‖x t‖)
          _ = ‖x t‖ + ‖g t‖ := by rw [one_mul]
      have hv1 : ‖SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t‖ ≤
          ‖SobolevH1On.weakDeriv x t‖ + ‖SobolevH1On.weakDeriv g t‖ := by
        calc ‖SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t‖
            ≤ ‖SobolevH1On.weakDeriv x t‖ + ‖α • SobolevH1On.weakDeriv g t‖ := norm_add_le _ _
          _ = ‖SobolevH1On.weakDeriv x t‖ + α * ‖SobolevH1On.weakDeriv g t‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
          _ ≤ ‖SobolevH1On.weakDeriv x t‖ + 1 * ‖SobolevH1On.weakDeriv g t‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_right hα.2.le (norm_nonneg _))
                (‖SobolevH1On.weakDeriv x t‖)
          _ = ‖SobolevH1On.weakDeriv x t‖ + ‖SobolevH1On.weakDeriv g t‖ := by rw [one_mul]
      have hsum_le : ‖x t + α • g t‖ +
          ‖SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t‖ +
          ‖x t‖ + ‖SobolevH1On.weakDeriv x t‖ ≤
          2 * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) +
          (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖) := by linarith
      have hnum : |hNormSq hm A aBar (x t + α • g t)
            (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) -
            hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)| ≤
          α * (4 * Cq * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2 +
            ‖g t‖ ^ 2 + ‖SobolevH1On.weakDeriv g t‖ ^ 2)) := by
        have hmul1 : Cq * (‖(x t + α • g t) - x t‖ +
              ‖(SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) -
                SobolevH1On.weakDeriv x t‖) *
            (‖x t + α • g t‖ +
              ‖SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t‖ +
              ‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) ≤
            Cq * (α * (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) *
              (2 * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) +
                (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) := by
          rw [hdy, hdv, ← mul_add]
          exact mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg hCq0 (mul_nonneg hα.1.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        have halg : (2 * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) +
              (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) *
            (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖) ≤
            4 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2 +
              ‖g t‖ ^ 2 + ‖SobolevH1On.weakDeriv g t‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x t‖ - ‖SobolevH1On.weakDeriv x t‖),
            sq_nonneg (‖g t‖ - ‖SobolevH1On.weakDeriv g t‖),
            sq_nonneg ((‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) -
              (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖))]
        calc |hNormSq hm A aBar (x t + α • g t)
                (SobolevH1On.weakDeriv x t + α • SobolevH1On.weakDeriv g t) -
                hNormSq hm A aBar (x t) (SobolevH1On.weakDeriv x t)|
            ≤ Cq * (α * (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) *
                (2 * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) +
                  (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) := h0.trans hmul1
          _ = α * (Cq * ((2 * (‖x t‖ + ‖SobolevH1On.weakDeriv x t‖) +
                (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖)) *
                (‖g t‖ + ‖SobolevH1On.weakDeriv g t‖))) := by ring
          _ ≤ α * (Cq * (4 * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2 +
                ‖g t‖ ^ 2 + ‖SobolevH1On.weakDeriv g t‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left halg hCq0) hα.1.le
          _ = α * (4 * Cq * (‖x t‖ ^ 2 + ‖SobolevH1On.weakDeriv x t‖ ^ 2 +
                ‖g t‖ ^ 2 + ‖SobolevH1On.weakDeriv g t‖ ^ 2)) := by ring
      exact (div_le_iff₀' hα.1).mpr hnum
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact ((((memLp_sq_norm_integrable (sobolevFun_memLp x)).add
        (memLp_sq_norm_integrable (weakDeriv_memLp hT x))).add
        ((memLp_sq_norm_integrable (sobolevFun_memLp g)).add
        (memLp_sq_norm_integrable (weakDeriv_memLp hT g)))).const_mul (4 * Cq)).congr
        (Eventually.of_forall fun t ↦ by simp [mul_add, add_assoc])
    · refine Eventually.of_forall fun t _ ↦ ?_
      simpa [F, WithLp.smul_fst, WithLp.smul_snd] using
        (hasSuperdiffAt_hNormSq hm A haBar (x t) (SobolevH1On.weakDeriv x t)).2.2.2
          (WithLp.toLp 2 (g t, SobolevH1On.weakDeriv g t))

/-- **Theorem 3 (Piecewise-$C^1$ Trajectory Corollary)**: for any initial state
$x_0 \in \mathbb{R}^n$ and piecewise continuous derivative $z \in P_n[0, T]$, $\Phi$ is
superdifferentiable at the reconstructed trajectory $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ in
`WeakDual ℝ (SobolevH1On n T)` with superdifferential
`sobolevSuperdiffPhi hm A aBar T (z.toSobolevH1On x₀)`. -/
theorem theorem_3_sobolev_piecewiseC1 {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    HasSobolevSuperdiffAt (phiSec5Sobolev hm A aBar T)
      (sobolevSuperdiffPhi hm A aBar T (z.toSobolevH1On x₀)) (z.toSobolevH1On x₀) :=
  theorem_3_sobolev hm A haBar T (z.toSobolevH1On x₀)

/-- Non-vacuity witness for `HasSobolevSuperdiffAt` on the 2D sliding-mode trajectory
$x(t) = (0, 1)'$ over $[0, 1]$ with
$A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$ and $\overline{a}_1 = 1$. -/
theorem theorem_3_sobolev_witness :
    let hm : 1 ≤ 2 := by decide
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let aBar : Fin 1 → ℝ := fun _ ↦ 1
    let x : SobolevH1On 2 1 := (0 : PiecewiseContOn 2 1).toSobolevH1On (WithLp.toLp 2 ![0, 1])
    HasSobolevSuperdiffAt (phiSec5Sobolev hm A aBar 1)
      (sobolevSuperdiffPhi hm A aBar 1 x) x :=
  theorem_3_sobolev_piecewiseC1 (by decide : 1 ≤ 2) (Matrix.of ![![0, 2], ![0, 0]])
    (fun _ ↦ zero_le_one) (WithLp.toLp 2 ![0, 1]) 1 0

end SobolevTheorem3AndErratum1

end Papers.arxiv_2204_11266
