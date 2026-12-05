module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2204_04336.Construction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Explicit Examples of Generators and Graphical Properties

This module formalizes Section 3.1 of Lalancette and Zimmerman
(`arXiv:2204.04336`), studying explicit univariate density generators $f \in \mathcal{F}_{[0,1]}$
and the induced cyclic copulas $C_f$ and copula densities $c_f$:

1. **Uniform generator**: $f_1(x) = 1$ yields $c_{f_1} = 1$ and $C_{f_1} = \Pi$, the
   $d$-dimensional independence copula.
2. **Piecewise constant sequence and triangular limit**:
   $f_n(x) = \sum_{j=1}^n \frac{2j-1}{n} \mathbf{1}_{[(j-1)/n, j/n]}(x)$ is a valid unit density
   for every $n \ge 1$ and converges almost everywhere on $[0, 1]$ (in particular, at every
   irrational point and at $x = 1$) to the triangular density $f_\infty(x) = 2x$. Consequently,
   $c_{f_n} \to c_{f_\infty}$ almost everywhere and in $L^1([0, 1]^d)$, so $C_{f_n}(u) \to
   C_{f_\infty}(u)$ for every $u \in [0, 1]^d$ and the induced probability measures converge weakly.
3. **Beta generators**: $f_{3/2, 3/2}(x) = \frac{8}{\pi}\sqrt{x(1-x)}$,
   $f_{1/2, 1/2}(x) = \frac{1}{\pi\sqrt{x(1-x)}}$, and
   $f_{1/2, 3/2}(x) = \frac{2}{\pi}\sqrt{\frac{1-x}{x}}$ are valid unit densities on $[0, 1]$,
   and $c_{f_{3/2, 3/2}}(u) = 0$ if and only if $\sum_{j=1}^d u_j \in \{0, 1, \dots, d\}$.
4. **Graphical properties**: $c_f(u) = f(r \bmod 1)$ is constant on every hyperplane
   $\{u \in [0, 1]^d : \sum_{j=1}^d u_j = r\}$, along the main diagonal $u = (t, \dots, t)$
   satisfies $c_f(t, \dots, t) = f(dt \bmod 1)$, and the orthogonal projection of the graph
   $\{(u, c_f(u)) : u \in (0, 1)^d\} \subseteq \mathbb{R}^{d+1}$ onto the $2$-dimensional
   subspace $\{x \in \mathbb{R}^{d+1} : x_1 = \cdots = x_d\}$ yields $d$ side-by-side copies of
   the graph of $f$, each compressed horizontally by $\sqrt{d}$.

## Main declarations

* `Papers.arxiv_2204_04336.isUnitDensity_one`,
  `Papers.arxiv_2204_04336.copulaDensity_one`,
  `Papers.arxiv_2204_04336.copulaOfDensity_one_eq_indep`: uniform generator and independence
  copula.
* `Papers.arxiv_2204_04336.piecewiseConstDensity`,
  `Papers.arxiv_2204_04336.isUnitDensity_piecewiseConst`,
  `Papers.arxiv_2204_04336.triangularDensity`,
  `Papers.arxiv_2204_04336.isUnitDensity_triangular`,
  `Papers.arxiv_2204_04336.tendsto_piecewiseConstDensity_ae`,
  `Papers.arxiv_2204_04336.tendsto_copulaDensity_piecewiseConst_ae`,
  `Papers.arxiv_2204_04336.tendsto_integral_abs_sub_copulaDensityReal_piecewiseConst`,
  `Papers.arxiv_2204_04336.tendsto_copulaOfDensity_piecewiseConst`,
  `Papers.arxiv_2204_04336.tendsto_copulaProbabilityMeasure_piecewiseConst`: piecewise constant
  approximations, pointwise convergence to $C_{f_\infty}$, and weak convergence of measures.
* `Papers.arxiv_2204_04336.betaThreeHalvesDensity`,
  `Papers.arxiv_2204_04336.isUnitDensity_betaThreeHalvesDensity`,
  `Papers.arxiv_2204_04336.copulaDensity_betaThreeHalvesDensity_eq_zero_iff`,
  `Papers.arxiv_2204_04336.betaHalfDensity`,
  `Papers.arxiv_2204_04336.isUnitDensity_betaHalfDensity`,
  `Papers.arxiv_2204_04336.betaHalfThreeHalvesDensity`,
  `Papers.arxiv_2204_04336.isUnitDensity_betaHalfThreeHalvesDensity`: Beta family examples.
* `Papers.arxiv_2204_04336.copulaDensity_eq_of_sum_eq`,
  `Papers.arxiv_2204_04336.copulaDensity_eqOn_hyperplane`,
  `Papers.arxiv_2204_04336.copulaDensity_diag`,
  `Papers.arxiv_2204_04336.copulaDensity_diag_eq_of_eq_div`,
  `Papers.arxiv_2204_04336.diagGraphSubspace`,
  `Papers.arxiv_2204_04336.diagUnitVec`,
  `Papers.arxiv_2204_04336.heightUnitVec`,
  `Papers.arxiv_2204_04336.orthonormal_diagUnitVec_heightUnitVec`,
  `Papers.arxiv_2204_04336.span_diagUnitVec_heightUnitVec`,
  `Papers.arxiv_2204_04336.finrank_diagGraphSubspace`,
  `Papers.arxiv_2204_04336.orthogonalProjection_snoc`,
  `Papers.arxiv_2204_04336.openUnitCube`,
  `Papers.arxiv_2204_04336.copulaDensityGraph`,
  `Papers.arxiv_2204_04336.orthogonalProjection_image_copulaDensityGraph`: hyperplane constancy,
  diagonal periodicity, and 2D orthogonal projection of the copula density graph.

## Source correspondence

Corresponds to `copula_density.tex`, Section 3.1
(, lines 362–405).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Uniform Generator `f_1 = 1` and the Independence Copula `Π` -/

/-- The constant function `1` is a valid univariate density on `[0, 1]`. -/
theorem isUnitDensity_one : IsUnitDensity (fun _ : ℝ ↦ 1) := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_const, fun _ _ ↦ zero_le_one, ?_⟩
  simp

/-- The cyclic copula density generated by `f_1 = 1` is identically `1` on `[0, 1]^d`. -/
theorem copulaDensity_one (d : ℕ) (u : Fin d → unitInterval) :
    copulaDensity (fun _ : ℝ ↦ 1) u = 1 := by
  simp

/-- The real-coordinate cyclic copula density generated by `f_1 = 1` is identically `1`. -/
theorem copulaDensityReal_one (d : ℕ) (u : Fin d → ℝ) :
    copulaDensityReal (fun _ : ℝ ↦ 1) u = 1 := by
  simp

/-- Choosing the uniform generator `f_1 = 1` yields the `d`-dimensional independence copula `Π`. -/
theorem copulaOfDensity_one_eq_indep (d : ℕ) (hd : 2 ≤ d) :
    copulaOfDensity d hd (fun _ : ℝ ↦ 1) isUnitDensity_one = MultivariateCopula.indep d := by
  ext u
  rw [copulaOfDensity_eq_setIntegral, MultivariateCopula.indep_apply]
  simp only [copulaDensityReal_one, setIntegral_const, Measure.real, volume_pi_pi, Real.volume_Icc,
    sub_zero, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ENNReal.toReal_ofReal (unitInterval.nonneg (u i))

/-! ### 2. Piecewise Constant Sequence `f_n` and Triangular Limit `f_∞(x) = 2x` -/

/-- The `n`-th piecewise constant univariate density
`f_n(x) = ∑_{j=1}^n ((2j - 1) / n) * 𝟏_{[(j-1)/n, j/n]}(x)`. -/
def piecewiseConstDensity (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    ((2 * (j : ℝ) - 1) / (n : ℝ)) *
      (Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `piecewiseConstDensity`. -/
theorem piecewiseConstDensity_def (n : ℕ) (x : ℝ) :
    piecewiseConstDensity n x =
      ∑ j ∈ Finset.Icc 1 n,
        ((2 * (j : ℝ) - 1) / (n : ℝ)) *
          (Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) x :=
  (rfl)

/-- Pointwise evaluation of `piecewiseConstDensity`. -/
@[simp, grind =]
theorem piecewiseConstDensity_apply (n : ℕ) (x : ℝ) :
    piecewiseConstDensity n x =
      ∑ j ∈ Finset.Icc 1 n,
        ((2 * (j : ℝ) - 1) / (n : ℝ)) *
          (Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) x :=
  (rfl)

/-- Each `piecewiseConstDensity n` is Borel measurable. -/
theorem measurable_piecewiseConstDensity (n : ℕ) : Measurable (piecewiseConstDensity n) := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.mul (measurable_const.indicator measurableSet_Icc)

/-- Each `piecewiseConstDensity n` is nonnegative everywhere on `ℝ`. -/
theorem piecewiseConstDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ piecewiseConstDensity n x := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  refine mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg n)) ?_
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Uniform upper bound `piecewiseConstDensity n x ≤ 4` for all `n` and all `x : ℝ`. -/
theorem piecewiseConstDensity_le_four (n : ℕ) (x : ℝ) : piecewiseConstDensity n x ≤ 4 := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter
    fun j ↦ x ∈ Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))
  have hS_sub : S ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hsum_eq : piecewiseConstDensity n x =
      ∑ j ∈ S, ((2 * (j : ℝ) - 1) / (n : ℝ)) := by
    rw [piecewiseConstDensity_apply, ← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hj).2, mul_one]
    · intro j hj hjS
      have hnot : x ∉ Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ)) := by
        simpa [S, hj] using hjS
      rw [Set.indicator_of_notMem]
      · ring
      · exact hnot
  rw [hsum_eq]
  rcases S.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by
      rcases hne with ⟨j, hj⟩
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjn))
    set a : ℕ := S.min' hne
    set b : ℕ := S.max' hne
    have ha_mem : x ∈ Set.Icc (((a : ℝ) - 1) / (n : ℝ)) ((a : ℝ) / (n : ℝ)) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hb_mem : x ∈ Set.Icc (((b : ℝ) - 1) / (n : ℝ)) ((b : ℝ) / (n : ℝ)) :=
      (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have ha_le : (n : ℝ) * x ≤ (a : ℝ) := by
      linarith [(le_div_iff₀ hn_pos).mp ha_mem.2, mul_comm (n : ℝ) x]
    have hb_ge : (b : ℝ) - 1 ≤ (n : ℝ) * x := by
      linarith [(div_le_iff₀ hn_pos).mp hb_mem.1, mul_comm (n : ℝ) x]
    have hba_real : (b : ℝ) ≤ (a : ℝ) + 1 := by linarith
    have hba : b ≤ a + 1 := by exact_mod_cast hba_real
    have hsub : S ⊆ insert a {a + 1} := by
      intro j hj
      have hj_ge : a ≤ j := Finset.min'_le S j hj
      have hj_le : j ≤ b := Finset.le_max' S j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : S.card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le a {a + 1}).trans (by simp))
    have hterm : ∀ j ∈ S, ((2 * (j : ℝ) - 1) / (n : ℝ)) ≤ 2 := by
      intro j hj
      have hjn : (j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      rw [div_le_iff₀ hn_pos]
      linarith
    calc ∑ j ∈ S, ((2 * (j : ℝ) - 1) / (n : ℝ))
      _ ≤ ∑ _j ∈ S, (2 : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * 2 := by simp
      _ ≤ 2 * 2 := by gcongr; exact_mod_cast hcard
      _ = 4 := by norm_num

private lemma sum_Icc_two_mul_sub_one (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (2 * (j : ℝ) - 1)) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ x in A, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_aux t f A fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For every `n ≥ 1`, `piecewiseConstDensity n` is a univariate density on `[0, 1]`. -/
theorem isUnitDensity_piecewiseConst {n : ℕ} (hn : 1 ≤ n) :
    IsUnitDensity (piecewiseConstDensity n) := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_piecewiseConstDensity n, fun x _ ↦ piecewiseConstDensity_nonneg n x, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hint_each : ∀ j ∈ Finset.Icc 1 n,
      IntegrableOn (fun x : ℝ ↦ ((2 * (j : ℝ) - 1) / (n : ℝ)) *
        (Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x)
        (Set.Icc (0 : ℝ) 1) := by
    intro j _
    exact ((integrableOn_const (by simp)).indicator measurableSet_Icc).const_mul _
  simp_rw [piecewiseConstDensity_apply]
  rw [setIntegral_finset_sum _ _ _ hint_each]
  have heach : ∀ j ∈ Finset.Icc 1 n,
      (∫ x in Set.Icc (0 : ℝ) 1, ((2 * (j : ℝ) - 1) / (n : ℝ)) *
        (Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x) =
        (2 * (j : ℝ) - 1) / (n : ℝ) ^ 2 := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hlo : (0 : ℝ) ≤ ((j : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    have hmid : ((j : ℝ) - 1) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hhi : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hjn
    have hsub : Set.Icc (((j : ℝ) - 1) / (n : ℝ)) ((j : ℝ) / (n : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc hlo hhi
    rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr hsub, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
    field_simp
    ring
  rw [Finset.sum_congr rfl heach, ← Finset.sum_div, sum_Icc_two_mul_sub_one,
    div_self (pow_ne_zero 2 hn_ne)]

/-- The triangular limiting univariate density `f_∞(x) = 2x` on `[0, 1]`. -/
def triangularDensity (x : ℝ) : ℝ :=
  2 * x

/-- Definitional unfolding of `triangularDensity`. -/
theorem triangularDensity_def (x : ℝ) : triangularDensity x = 2 * x :=
  (rfl)

/-- Pointwise evaluation of `triangularDensity`. -/
@[simp, grind =]
theorem triangularDensity_apply (x : ℝ) : triangularDensity x = 2 * x :=
  (rfl)

/-- `triangularDensity` is a valid univariate density on `[0, 1]`. -/
theorem isUnitDensity_triangular : IsUnitDensity triangularDensity := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_const.mul measurable_id,
    fun x hx ↦ by rw [triangularDensity_apply]; linarith [hx.1], ?_⟩
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (triangularDensity x) x := by
    intro x _
    simpa [triangularDensity_apply] using (hasDerivAt_pow 2 x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- At every irrational `x ∈ [0, 1]`, `piecewiseConstDensity n x → triangularDensity x`. -/
theorem tendsto_piecewiseConstDensity_of_irrational {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx_irr : Irrational x) :
    Tendsto (fun n ↦ piecewiseConstDensity n x) atTop (𝓝 (triangularDensity x)) := by
  have hx_ne_zero : x ≠ 0 := fun h ↦ hx_irr ⟨0, by simp [h]⟩
  have hx_ne_one : x ≠ 1 := fun h ↦ hx_irr ⟨1, by simp [h]⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 hx_ne_zero.symm
  have hx_lt_one : x < 1 := lt_of_le_of_ne hx1 hx_ne_one
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖piecewiseConstDensity n x - triangularDensity x‖ ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let m : ℕ := ⌊(n : ℝ) * x⌋₊
    let j : ℕ := m + 1
    have hm_le : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (mul_nonneg hn_pos.le hx0)
    have hm_lt : (n : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * x)
    have hm_ne : (m : ℝ) ≠ (n : ℝ) * x := by
      intro heq
      apply hx_irr
      refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hn_pos.ne', mul_comm, heq]
    have hm_strict : (m : ℝ) < (n : ℝ) * x := lt_of_le_of_ne hm_le hm_ne
    have hmn : m < n := by
      have : (m : ℝ) < (n : ℝ) := by linarith [mul_lt_of_lt_one_right hn_pos hx_lt_one]
      exact_mod_cast this
    have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj_lo : ((j : ℝ) - 1) / (n : ℝ) < x := by
      rw [div_lt_iff₀ hn_pos]
      dsimp only [j]
      push_cast
      linarith
    have hj_hi : x < (j : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      dsimp only [j]
      push_cast
      linarith
    have hval : piecewiseConstDensity n x = (2 * (j : ℝ) - 1) / (n : ℝ) := by
      rw [piecewiseConstDensity_apply, Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem, mul_one]
        exact ⟨hj_lo.le, hj_hi.le⟩
      · intro k hk hkj
        have hnot : x ∉ Set.Icc (((k : ℝ) - 1) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) := by
          simp only [Set.mem_Icc, not_and_or, not_le]
          rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
          · right
            have hk_nat : k + 1 ≤ j := by omega
            have hkj' : (k : ℝ) ≤ (j : ℝ) - 1 := by
              have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hk_nat
              linarith
            exact lt_of_le_of_lt (div_le_div_of_nonneg_right hkj' hn_pos.le) hj_lo
          · left
            have hj_nat : j + 1 ≤ k := by omega
            have hjk' : (j : ℝ) ≤ (k : ℝ) - 1 := by
              have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_nat
              linarith
            exact lt_of_lt_of_le hj_hi (div_le_div_of_nonneg_right hjk' hn_pos.le)
        rw [Set.indicator_of_notMem]
        · ring
        · exact hnot
      · intro hnot
        exact False.elim (hnot hj_mem)
    rw [hval, triangularDensity_apply, Real.norm_eq_abs, abs_le]
    have h1 : (j : ℝ) - 1 < (n : ℝ) * x := by
      linarith [(div_lt_iff₀ hn_pos).mp hj_lo, mul_comm (n : ℝ) x]
    have h2 : (n : ℝ) * x < (j : ℝ) := by
      linarith [(lt_div_iff₀ hn_pos).mp hj_hi, mul_comm (n : ℝ) x]
    refine ⟨?_, ?_⟩
    · have hnum : (-1 : ℝ) / (n : ℝ) ≤
          ((2 * (j : ℝ) - 1) - 2 * ((n : ℝ) * x)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      convert hnum using 1 <;> field_simp
    · have hnum : ((2 * (j : ℝ) - 1) - 2 * ((n : ℝ) * x)) / (n : ℝ) ≤
          (1 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      convert hnum using 1; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    hbound tendsto_one_div_atTop_nhds_zero_nat

/-- At `x = 1`, `piecewiseConstDensity n 1 = (2n - 1) / n → 2 = triangularDensity 1`. -/
theorem tendsto_piecewiseConstDensity_one :
    Tendsto (fun n ↦ piecewiseConstDensity n 1) atTop (𝓝 (triangularDensity 1)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      piecewiseConstDensity n 1 = 2 - 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [piecewiseConstDensity_apply, Finset.sum_eq_single n]
    · have hlo : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      have hhi : (1 : ℝ) ≤ (n : ℝ) / (n : ℝ) := by rw [div_self hn_pos.ne']
      rw [Set.indicator_of_mem]
      · field_simp
      · exact ⟨hlo, hhi⟩
    · intro k hk hkn
      have hkn_lt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
      have hlt : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn_lt)
      rw [Set.indicator_of_notMem]
      · ring
      · intro h
        exact hlt.not_ge h.2
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  simpa [triangularDensity_apply] using hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Almost everywhere on `[0, 1]`, `piecewiseConstDensity n x → triangularDensity x`. -/
theorem tendsto_piecewiseConstDensity_ae :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Tendsto (fun n ↦ piecewiseConstDensity n x) atTop (𝓝 (triangularDensity x)) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnull : volume (Set.range (Rat.cast : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae_irr : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff]
    convert hnull using 2
    ext x
    simp [Irrational]
  filter_upwards [hae_irr] with x hx hx_mem
  exact tendsto_piecewiseConstDensity_of_irrational hx_mem.1 hx_mem.2 hx

private lemma ae_irrational_sum_pi (d : ℕ) (hd : 1 ≤ d) :
    ∀ᵐ u : Fin d → ℝ ∂volume, Irrational (∑ j : Fin d, u j) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  have hcomp : {u : Fin (m + 1) → ℝ | ¬ Irrational (∑ j : Fin (m + 1), u j)} =
      ⋃ q : ℚ, {u : Fin (m + 1) → ℝ | (∑ j : Fin (m + 1), u j) = (q : ℝ)} := by
    ext u
    simp [Irrational, eq_comm]
  rw [ae_iff, hcomp]
  refine measure_iUnion_null fun q ↦ ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  rw [← hmp.measure_preimage_emb e.symm.measurableEmbedding]
  have hmeas : MeasurableSet
      (e.symm ⁻¹' {u : Fin (m + 1) → ℝ | (∑ j : Fin (m + 1), u j) = (q : ℝ)}) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).comp
      e.symm.measurable (measurableSet_singleton (q : ℝ))
  rw [Measure.prod_apply_symm hmeas]
  have hzero : (fun v : Fin m → ℝ ↦
      volume ((fun t : ℝ ↦ (t, v)) ⁻¹'
        (e.symm ⁻¹' {u : Fin (m + 1) → ℝ | (∑ j, u j) = (q : ℝ)}))) = fun _ ↦ 0 := by
    ext v
    have hfib : (fun t : ℝ ↦ (t, v)) ⁻¹'
        (e.symm ⁻¹' {u : Fin (m + 1) → ℝ | (∑ j, u j) = (q : ℝ)}) =
        {(q : ℝ) - ∑ j : Fin m, v j} := by
      ext t
      simp only [e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Fin.sum_univ_succAbove _ (0 : Fin (m + 1)), Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      constructor <;> intro h <;> linarith
    rw [hfib, Real.volume_singleton]
  rw [hzero, lintegral_zero]

/-- Almost everywhere on `[0, 1]^d`, `copulaDensityReal (piecewiseConstDensity n) u` converges
to `copulaDensityReal triangularDensity u`. -/
theorem tendsto_copulaDensity_piecewiseConst_ae (d : ℕ) (hd : 1 ≤ d) :
    ∀ᵐ u ∂volume.restrict (unitCube d),
      Tendsto (fun n ↦ copulaDensityReal (piecewiseConstDensity n) u) atTop
        (𝓝 (copulaDensityReal triangularDensity u)) := by
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_irrational_sum_pi d hd] with u hu
  have hfr_irr : Irrational (Int.fract (∑ j : Fin d, u j)) := by
    rintro ⟨q, hq⟩
    apply hu
    refine ⟨q + ⌊∑ j : Fin d, u j⌋, ?_⟩
    push_cast
    rw [hq, Int.fract_add_floor]
  simp only [copulaDensityReal_apply]
  exact tendsto_piecewiseConstDensity_of_irrational (Int.fract_nonneg _)
    (Int.fract_lt_one _).le hfr_irr

/-- `L¹([0, 1]^d)` convergence of `copulaDensityReal (piecewiseConstDensity n)` to
`copulaDensityReal triangularDensity`. -/
theorem tendsto_integral_abs_sub_copulaDensityReal_piecewiseConst (d : ℕ) (hd : 1 ≤ d) :
    Tendsto
      (fun n ↦ ∫ u in unitCube d,
        |copulaDensityReal (piecewiseConstDensity n) u - copulaDensityReal triangularDensity u|)
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun u : Fin d → ℝ ↦
        |copulaDensityReal (piecewiseConstDensity n) u - copulaDensityReal triangularDensity u|)
      (volume.restrict (unitCube d)) := by
    intro n
    exact ((measurable_copulaDensityReal (measurable_piecewiseConstDensity n) d).sub
      (measurable_copulaDensityReal (measurable_const.mul measurable_id)
        d)).norm.aestronglyMeasurable
  have hbound_int : Integrable (fun _ : Fin d → ℝ ↦ (6 : ℝ)) (volume.restrict (unitCube d)) :=
    integrableOn_const (by simp)
  have hbound : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (unitCube d),
      ‖|copulaDensityReal (piecewiseConstDensity n) u - copulaDensityReal triangularDensity u|‖ ≤
        6 := by
    intro n
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have h1 : 0 ≤ copulaDensityReal (piecewiseConstDensity n) u := by
      rw [copulaDensityReal_apply]
      exact piecewiseConstDensity_nonneg n _
    have h2 : copulaDensityReal (piecewiseConstDensity n) u ≤ 4 := by
      rw [copulaDensityReal_apply]
      exact piecewiseConstDensity_le_four n _
    have h3 : 0 ≤ copulaDensityReal triangularDensity u := by
      rw [copulaDensityReal_apply, triangularDensity_apply]
      linarith [Int.fract_nonneg (∑ j : Fin d, u j)]
    have h4 : copulaDensityReal triangularDensity u ≤ 2 := by
      rw [copulaDensityReal_apply, triangularDensity_apply]
      linarith [Int.fract_lt_one (∑ j : Fin d, u j)]
    exact ⟨by linarith, by linarith⟩
  have hae : ∀ᵐ u ∂volume.restrict (unitCube d),
      Tendsto (fun n ↦
        |copulaDensityReal (piecewiseConstDensity n) u - copulaDensityReal triangularDensity u|)
        atTop (𝓝 0) := by
    filter_upwards [tendsto_copulaDensity_piecewiseConst_ae d hd] with u hu
    have hsub : Tendsto
        (fun n ↦ copulaDensityReal (piecewiseConstDensity n) u -
          copulaDensityReal triangularDensity u)
        atTop
        (𝓝 (copulaDensityReal triangularDensity u - copulaDensityReal triangularDensity u)) :=
      hu.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa [sub_self, abs_zero] using hsub.abs
  simpa using tendsto_integral_of_dominated_convergence (fun _ : Fin d → ℝ ↦ (6 : ℝ))
    hmeas hbound_int hbound hae

/-- Pointwise convergence of the copulas `C_{f_{n+1}}(u) → C_{f_∞}(u)` for every `u ∈ [0, 1]^d`
(via Scheffé's lemma / `L¹` convergence of their densities). -/
theorem tendsto_copulaOfDensity_piecewiseConst (d : ℕ) (hd : 2 ≤ d)
    (u : Fin d → unitInterval) :
    Tendsto
      (fun n : ℕ ↦ copulaOfDensity d hd (piecewiseConstDensity (n + 1))
        (isUnitDensity_piecewiseConst (Nat.succ_pos n)) u)
      atTop
      (𝓝 (copulaOfDensity d hd triangularDensity isUnitDensity_triangular u)) := by
  let B : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (u j : ℝ)
  have hB_sub : B ⊆ unitCube d := by
    intro v hv
    rw [mem_unitCube]
    rw [Set.mem_univ_pi] at hv
    intro j
    exact ⟨(hv j).1, (hv j).2.trans (unitInterval.le_one (u j))⟩
  have hle : ∀ n : ℕ,
      ‖copulaOfDensity d hd (piecewiseConstDensity (n + 1))
          (isUnitDensity_piecewiseConst (Nat.succ_pos n)) u -
        copulaOfDensity d hd triangularDensity isUnitDensity_triangular u‖ ≤
      ∫ v in unitCube d,
        |copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v| := by
    intro n
    rw [copulaOfDensity_eq_setIntegral, copulaOfDensity_eq_setIntegral,
      ← integral_sub
        ((integrableOn_copulaDensityReal
          (isUnitDensity_piecewiseConst (Nat.succ_pos n)) d).mono_set hB_sub)
        ((integrableOn_copulaDensityReal isUnitDensity_triangular d).mono_set hB_sub)]
    have habs_int : IntegrableOn
        (fun v ↦ |copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v|) (unitCube d) :=
      ((integrableOn_copulaDensityReal
        (isUnitDensity_piecewiseConst (Nat.succ_pos n)) d).sub
        (integrableOn_copulaDensityReal isUnitDensity_triangular d)).abs
    calc ‖∫ v in B, (copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v)‖
      _ ≤ ∫ v in B, ‖copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v‖ := norm_integral_le_integral_norm _
      _ = ∫ v in B, |copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v| := by
          simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ v in unitCube d, |copulaDensityReal (piecewiseConstDensity (n + 1)) v -
          copulaDensityReal triangularDensity v| :=
          setIntegral_mono_set habs_int
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hB_sub.eventuallySubset
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    ((tendsto_integral_abs_sub_copulaDensityReal_piecewiseConst d (by omega)).comp
      (tendsto_add_atTop_nat 1))

private lemma integral_copulaMeasure_eq {d : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (g : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    (∫ u, g u ∂copulaMeasure d f) =
      ∫ u in unitCube d, g u * copulaDensityReal f u := by
  have hmeas : Measurable fun u ↦
      ENNReal.ofReal ((unitCube d).indicator (copulaDensityReal f) u) :=
    ((measurable_copulaDensityReal hf.measurable d).indicator
      (measurableSet_unitCube d)).ennreal_ofReal
  have hlt : ∀ᵐ u ∂volume,
      ENNReal.ofReal ((unitCube d).indicator (copulaDensityReal f) u) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [copulaMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have heq : (fun u ↦
      (ENNReal.ofReal ((unitCube d).indicator (copulaDensityReal f) u)).toReal • g u) =
      (unitCube d).indicator (fun u ↦ g u * copulaDensityReal f u) := by
    ext u
    rw [ENNReal.toReal_ofReal
      (Set.indicator_nonneg (fun x _ ↦ copulaDensityReal_nonneg hf x) u),
      smul_eq_mul, mul_comm, ← Set.indicator_mul_right]
  rw [heq, integral_indicator (measurableSet_unitCube d)]

/-- Weak convergence of the induced copula probability measures `copulaMeasure d f_{n+1} →
copulaMeasure d f_∞` in `ProbabilityMeasure (Fin d → ℝ)`. -/
theorem tendsto_copulaProbabilityMeasure_piecewiseConst (d : ℕ) (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ @Measure.toProbabilityMeasure (Fin d → ℝ) _
        (copulaMeasure d (piecewiseConstDensity (n + 1)))
        (isProbabilityMeasure_copulaMeasure hd
          (isUnitDensity_piecewiseConst (Nat.succ_pos n))))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure (Fin d → ℝ) _
        (copulaMeasure d triangularDensity)
        (isProbabilityMeasure_copulaMeasure hd isUnitDensity_triangular))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [Measure.coe_toProbabilityMeasure]
  have hint : ∀ (f : ℝ → ℝ) (hf : IsUnitDensity f),
      IntegrableOn (fun u ↦ g u * copulaDensityReal f u) (unitCube d) := fun _ hf ↦
    (integrableOn_copulaDensityReal hf d).bdd_mul g.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ g.norm_coe_le_norm u)
  have hle : ∀ n : ℕ,
      ‖(∫ u, g u ∂copulaMeasure d (piecewiseConstDensity (n + 1))) -
          (∫ u, g u ∂copulaMeasure d triangularDensity)‖ ≤
        ‖g‖ * ∫ u in unitCube d,
          |copulaDensityReal (piecewiseConstDensity (n + 1)) u -
            copulaDensityReal triangularDensity u| := by
    intro n
    have hn_dens : IsUnitDensity (piecewiseConstDensity (n + 1)) :=
      isUnitDensity_piecewiseConst (Nat.succ_pos n)
    rw [integral_copulaMeasure_eq hn_dens g,
      integral_copulaMeasure_eq isUnitDensity_triangular g,
      ← integral_sub (hint _ hn_dens) (hint _ isUnitDensity_triangular)]
    have habs_int : IntegrableOn
        (fun u ↦ ‖g‖ * |copulaDensityReal (piecewiseConstDensity (n + 1)) u -
          copulaDensityReal triangularDensity u|) (unitCube d) :=
      ((integrableOn_copulaDensityReal hn_dens d).sub
        (integrableOn_copulaDensityReal isUnitDensity_triangular d)).abs.const_mul ‖g‖
    have hdiff_int : IntegrableOn
        (fun u ↦ g u * copulaDensityReal (piecewiseConstDensity (n + 1)) u -
          g u * copulaDensityReal triangularDensity u) (unitCube d) :=
      (hint _ hn_dens).sub (hint _ isUnitDensity_triangular)
    calc ‖∫ u in unitCube d, (g u * copulaDensityReal (piecewiseConstDensity (n + 1)) u -
            g u * copulaDensityReal triangularDensity u)‖
      _ ≤ ∫ u in unitCube d, ‖g u * copulaDensityReal (piecewiseConstDensity (n + 1)) u -
            g u * copulaDensityReal triangularDensity u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in unitCube d, ‖g‖ * |copulaDensityReal (piecewiseConstDensity (n + 1)) u -
            copulaDensityReal triangularDensity u| := by
          refine setIntegral_mono hdiff_int.norm habs_int fun u ↦ ?_
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm u) (abs_nonneg _)
      _ = ‖g‖ * ∫ u in unitCube d,
            |copulaDensityReal (piecewiseConstDensity (n + 1)) u -
              copulaDensityReal triangularDensity u| := integral_const_mul _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto
      (fun n : ℕ ↦ ‖g‖ * ∫ u in unitCube d,
        |copulaDensityReal (piecewiseConstDensity (n + 1)) u -
          copulaDensityReal triangularDensity u|)
      atTop (𝓝 (‖g‖ * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_integral_abs_sub_copulaDensityReal_piecewiseConst d hd).comp
        (tendsto_add_atTop_nat 1))
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

/-! ### 3. Beta Generators `f_{3/2, 3/2}`, `f_{1/2, 1/2}`, and `f_{1/2, 3/2}` -/

private lemma integral_Icc_eq_integral_Ioo_sin_sq (g : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, g x) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (2 * Real.sin θ * Real.cos θ) * g (Real.sin θ ^ 2) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  let φ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let s : Set ℝ := Set.Ioo (0 : ℝ) (Real.pi / 2)
  have hderiv : ∀ θ ∈ s, HasDerivWithinAt φ (2 * Real.sin θ * Real.cos θ) s θ := by
    intro θ _
    have hd : HasDerivAt φ (2 * Real.sin θ * Real.cos θ) θ := by
      convert ((Real.hasDerivAt_sin θ).pow 2) using 1
      ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ s := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs1 : 0 ≤ Real.sin θ₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1.le (by linarith [hθ₁.2, Real.pi_pos])
    have hs2 : 0 ≤ Real.sin θ₂ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ₂.1.le (by linarith [hθ₂.2, Real.pi_pos])
    have hsin : Real.sin θ₁ = Real.sin θ₂ := (sq_eq_sq₀ hs1 hs2).mp heq
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hsin
  have himg : φ '' s = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_image, s, Set.mem_Ioo, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
      have hsin_lt : Real.sin θ < 1 := by
        simpa [Real.sin_pi_div_two] using
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hpi.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi
      exact ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨Real.arcsin (Real.sqrt x), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hx0)
      · exact Real.arcsin_lt_pi_div_two.mpr
          ((Real.sqrt_lt' zero_lt_one).mpr (by norm_num; exact hx1))
      · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg x])
          ((Real.sqrt_lt' zero_lt_one).mpr (by norm_num; exact hx1)).le, Real.sq_sqrt hx0.le]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos zero_lt_two hsin_pos) hcos_pos)]

/-- The symmetric `Beta(3/2, 3/2)` density `f_{3/2, 3/2}(x) = (8 / π) √(x (1 - x))`. -/
def betaThreeHalvesDensity (x : ℝ) : ℝ :=
  8 * Real.sqrt (x * (1 - x)) / Real.pi

/-- Definitional unfolding of `betaThreeHalvesDensity`. -/
theorem betaThreeHalvesDensity_def (x : ℝ) :
    betaThreeHalvesDensity x = 8 * Real.sqrt (x * (1 - x)) / Real.pi :=
  (rfl)

/-- Pointwise evaluation of `betaThreeHalvesDensity`. -/
@[simp, grind =]
theorem betaThreeHalvesDensity_apply (x : ℝ) :
    betaThreeHalvesDensity x = 8 * Real.sqrt (x * (1 - x)) / Real.pi :=
  (rfl)

private lemma sin_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sqrt_sin_sq_mul_one_sub {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) = Real.sin θ * Real.cos θ := by
  have hprod : Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) = (Real.sin θ * Real.cos θ) ^ 2 := by
    rw [← Real.cos_sq']
    ring
  rw [hprod, Real.sqrt_sq
    (mul_pos (sin_pos_of_mem_Ioo_pi_div_two hθ) (cos_pos_of_mem_Ioo_pi_div_two hθ)).le]

private lemma integral_Icc_eq_intervalIntegral_sin_sq (g h : ℝ → ℝ)
    (hcongr : EqOn (fun θ : ℝ ↦ (2 * Real.sin θ * Real.cos θ) * g (Real.sin θ ^ 2)) h
      (Set.Ioo (0 : ℝ) (Real.pi / 2))) :
    (∫ x in Set.Icc (0 : ℝ) 1, g x) = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
  rw [integral_Icc_eq_integral_Ioo_sin_sq, setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- `betaThreeHalvesDensity` is Borel measurable. -/
theorem measurable_betaThreeHalvesDensity : Measurable betaThreeHalvesDensity :=
  ((Real.continuous_sqrt.measurable.comp
    (measurable_id.mul (measurable_const.sub measurable_id))).const_mul 8).div_const Real.pi

/-- `betaThreeHalvesDensity` is nonnegative everywhere on `ℝ`. -/
theorem betaThreeHalvesDensity_nonneg (x : ℝ) : 0 ≤ betaThreeHalvesDensity x :=
  div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) Real.pi_pos.le

/-- `betaThreeHalvesDensity` is a valid univariate density on `[0, 1]`. -/
theorem isUnitDensity_betaThreeHalvesDensity : IsUnitDensity betaThreeHalvesDensity := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_betaThreeHalvesDensity, fun x _ ↦ betaThreeHalvesDensity_nonneg x, ?_⟩
  have hcongr : EqOn
      (fun θ : ℝ ↦ (2 * Real.sin θ * Real.cos θ) * betaThreeHalvesDensity (Real.sin θ ^ 2))
      (fun θ : ℝ ↦ (2 / Real.pi) * (1 - Real.cos (4 * θ)))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ hθ
    dsimp only
    rw [betaThreeHalvesDensity_apply, sqrt_sin_sq_mul_one_sub hθ]
    have hcos4 : Real.cos (4 * θ) = 1 - 8 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      have h1 : 4 * θ = 2 * (2 * θ) := by ring
      rw [h1, Real.cos_two_mul, Real.cos_two_mul]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.sin θ ^ 2 - Real.cos θ ^ 2)]
    rw [hcos4]
    field_simp
    ring
  rw [integral_Icc_eq_intervalIntegral_sin_sq _ _ hcongr]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * (t - Real.sin (4 * t) / 4))
        ((2 / Real.pi) * (1 - Real.cos (4 * θ))) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 θ := by
      simpa using (hasDerivAt_id θ).const_mul 4
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t)) (Real.cos (4 * θ) * 4) θ :=
      (Real.hasDerivAt_sin (4 * θ)).comp θ hd1
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t) / 4) ((Real.cos (4 * θ) * 4) / 4) θ :=
      hd2.div_const 4
    have hd4 : HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * (t - Real.sin (4 * t) / 4))
        ((2 / Real.pi) * (1 - (Real.cos (4 * θ) * 4) / 4)) θ :=
      ((hasDerivAt_id θ).sub hd3).const_mul (2 / Real.pi)
    convert hd4 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
  have hsin2pi : Real.sin (4 * (Real.pi / 2)) = 0 := by
    have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [this, Real.sin_two_pi]
  simp only [hsin2pi, zero_div, sub_zero, mul_zero, Real.sin_zero]
  field_simp

/-- The cyclic copula density generated by `betaThreeHalvesDensity` vanishes at `u ∈ [0, 1]^d` if
and only if `∑_{j=1}^d u_j = n` for some natural number `n`. -/
theorem copulaDensity_betaThreeHalvesDensity_eq_zero_iff {d : ℕ} (u : Fin d → unitInterval) :
    copulaDensity betaThreeHalvesDensity u = 0 ↔
      ∃ n : ℕ, (∑ j : Fin d, (u j : ℝ)) = (n : ℝ) := by
  set s : ℝ := ∑ j : Fin d, (u j : ℝ)
  rw [copulaDensity_apply, betaThreeHalvesDensity_apply, div_eq_zero_iff]
  simp only [Real.pi_ne_zero, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  have hfr0 : 0 ≤ Int.fract s := Int.fract_nonneg s
  have hfr1 : Int.fract s < 1 := Int.fract_lt_one s
  rw [Real.sqrt_eq_zero (mul_nonneg hfr0 (by linarith)), mul_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with h0 | h1
    · obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ unitInterval.nonneg (u j)
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hs0 : (0 : ℝ) ≤ (z : ℝ))
      refine ⟨z.toNat, ?_⟩
      rw [← hz]
      exact_mod_cast (Int.toNat_of_nonneg hz0).symm
    · linarith
  · rintro ⟨n, hn⟩
    left
    exact Int.fract_eq_zero_iff.mpr ⟨(n : ℤ), by push_cast; exact hn.symm⟩

/-- The symmetric arcsine `Beta(1/2, 1/2)` density `f_{1/2, 1/2}(x) = 1 / (π √(x (1 - x)))`. -/
def betaHalfDensity (x : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (x * (1 - x)))

/-- Definitional unfolding of `betaHalfDensity`. -/
theorem betaHalfDensity_def (x : ℝ) :
    betaHalfDensity x = 1 / (Real.pi * Real.sqrt (x * (1 - x))) :=
  (rfl)

/-- Pointwise evaluation of `betaHalfDensity`. -/
@[simp, grind =]
theorem betaHalfDensity_apply (x : ℝ) :
    betaHalfDensity x = 1 / (Real.pi * Real.sqrt (x * (1 - x))) :=
  (rfl)

/-- `betaHalfDensity` is Borel measurable. -/
theorem measurable_betaHalfDensity : Measurable betaHalfDensity :=
  measurable_const.div
    ((Real.continuous_sqrt.measurable.comp
      (measurable_id.mul (measurable_const.sub measurable_id))).const_mul Real.pi)

/-- `betaHalfDensity` is nonnegative everywhere on `ℝ`. -/
theorem betaHalfDensity_nonneg (x : ℝ) : 0 ≤ betaHalfDensity x :=
  one_div_nonneg.mpr (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))

/-- `betaHalfDensity` is a valid univariate density on `[0, 1]`. -/
theorem isUnitDensity_betaHalfDensity : IsUnitDensity betaHalfDensity := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_betaHalfDensity, fun x _ ↦ betaHalfDensity_nonneg x, ?_⟩
  have hcongr : EqOn
      (fun θ : ℝ ↦ (2 * Real.sin θ * Real.cos θ) * betaHalfDensity (Real.sin θ ^ 2))
      (fun _ : ℝ ↦ 2 / Real.pi)
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ hθ
    dsimp only
    rw [betaHalfDensity_apply, sqrt_sin_sq_mul_one_sub hθ]
    have hne : Real.pi * (Real.sin θ * Real.cos θ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (mul_ne_zero
        (sin_pos_of_mem_Ioo_pi_div_two hθ).ne' (cos_pos_of_mem_Ioo_pi_div_two hθ).ne')
    field_simp
    exact div_self (mul_ne_zero
      (sin_pos_of_mem_Ioo_pi_div_two hθ).ne' (cos_pos_of_mem_Ioo_pi_div_two hθ).ne')
  rw [integral_Icc_eq_intervalIntegral_sin_sq _ _ hcongr, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp

/-- The asymmetric `Beta(1/2, 3/2)` density `f_{1/2, 3/2}(x) = (2 / π) √((1 - x) / x)`. -/
def betaHalfThreeHalvesDensity (x : ℝ) : ℝ :=
  2 / Real.pi * Real.sqrt ((1 - x) / x)

/-- Definitional unfolding of `betaHalfThreeHalvesDensity`. -/
theorem betaHalfThreeHalvesDensity_def (x : ℝ) :
    betaHalfThreeHalvesDensity x = 2 / Real.pi * Real.sqrt ((1 - x) / x) :=
  (rfl)

/-- Pointwise evaluation of `betaHalfThreeHalvesDensity`. -/
@[simp, grind =]
theorem betaHalfThreeHalvesDensity_apply (x : ℝ) :
    betaHalfThreeHalvesDensity x = 2 / Real.pi * Real.sqrt ((1 - x) / x) :=
  (rfl)

/-- `betaHalfThreeHalvesDensity` is Borel measurable. -/
theorem measurable_betaHalfThreeHalvesDensity : Measurable betaHalfThreeHalvesDensity :=
  (Real.continuous_sqrt.measurable.comp
    ((measurable_const.sub measurable_id).div measurable_id)).const_mul (2 / Real.pi)

/-- `betaHalfThreeHalvesDensity` is nonnegative everywhere on `ℝ`. -/
theorem betaHalfThreeHalvesDensity_nonneg (x : ℝ) : 0 ≤ betaHalfThreeHalvesDensity x :=
  mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (Real.sqrt_nonneg _)

/-- `betaHalfThreeHalvesDensity` is a valid univariate density on `[0, 1]`. -/
theorem isUnitDensity_betaHalfThreeHalvesDensity : IsUnitDensity betaHalfThreeHalvesDensity := by
  rw [isUnitDensity_iff]
  refine ⟨measurable_betaHalfThreeHalvesDensity,
    fun x _ ↦ betaHalfThreeHalvesDensity_nonneg x, ?_⟩
  have hcongr : EqOn
      (fun θ : ℝ ↦ (2 * Real.sin θ * Real.cos θ) *
        betaHalfThreeHalvesDensity (Real.sin θ ^ 2))
      (fun θ : ℝ ↦ (2 / Real.pi) * (1 + Real.cos (2 * θ)))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ hθ
    dsimp only
    have hsin_ne : Real.sin θ ≠ 0 := (sin_pos_of_mem_Ioo_pi_div_two hθ).ne'
    have hquot : (1 - Real.sin θ ^ 2) / Real.sin θ ^ 2 = (Real.cos θ / Real.sin θ) ^ 2 := by
      rw [← Real.cos_sq', div_pow]
    rw [betaHalfThreeHalvesDensity_apply, hquot,
      Real.sqrt_sq (div_nonneg (cos_pos_of_mem_Ioo_pi_div_two hθ).le
        (sin_pos_of_mem_Ioo_pi_div_two hθ).le), Real.cos_two_mul]
    field_simp
    ring
  rw [integral_Icc_eq_intervalIntegral_sin_sq _ _ hcongr]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * (t + Real.sin (2 * t) / 2))
        ((2 / Real.pi) * (1 + Real.cos (2 * θ))) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ hd1
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 2) ((Real.cos (2 * θ) * 2) / 2) θ :=
      hd2.div_const 2
    have hd4 : HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * (t + Real.sin (2 * t) / 2))
        ((2 / Real.pi) * (1 + (Real.cos (2 * θ) * 2) / 2)) θ :=
      ((hasDerivAt_id θ).add hd3).const_mul (2 / Real.pi)
    convert hd4 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
  have hsinpi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  simp only [hsinpi, zero_div, add_zero, mul_zero, Real.sin_zero]
  field_simp
  norm_num

/-! ### 4. Graphical Properties of `c_f` on Hyperplanes and Along the Diagonal -/

/-- `copulaDensity f` is constant on every hyperplane `{u ∈ [0, 1]^d : ∑_{j=1}^d u_j = r}`,
taking the value `f (Int.fract r)`. -/
theorem copulaDensity_eq_of_sum_eq {d : ℕ} (f : ℝ → ℝ) (r : ℝ) (u : Fin d → unitInterval)
    (hu : (∑ j : Fin d, (u j : ℝ)) = r) :
    copulaDensity f u = f (Int.fract r) := by
  rw [copulaDensity_apply, hu]

/-- `Set.EqOn` form of hyperplane constancy for `copulaDensity f`. -/
theorem copulaDensity_eqOn_hyperplane {d : ℕ} (f : ℝ → ℝ) (r : ℝ) :
    Set.EqOn (copulaDensity f) (fun _ ↦ f (Int.fract r))
      {u : Fin d → unitInterval | (∑ j : Fin d, (u j : ℝ)) = r} :=
  fun _ hu ↦ copulaDensity_eq_of_sum_eq f r _ hu

/-- Along the main diagonal `u = (t, ..., t)` of `[0, 1]^d`, `copulaDensity f` evaluates to
`f (Int.fract (d * t))`. -/
theorem copulaDensity_diag {d : ℕ} (f : ℝ → ℝ) (t : unitInterval) :
    copulaDensity f (fun _ : Fin d ↦ t) = f (Int.fract ((d : ℝ) * (t : ℝ))) := by
  simp [copulaDensity_apply]

/-- On each of the `d` subintervals `[k / d, (k + 1) / d)` along the main diagonal of `[0, 1]^d`,
`copulaDensity f` reproduces a horizontally compressed copy of `f`: for `k : Fin d` and
`s ∈ [0, 1)`, if `t = (k + s) / d`, then `c_f(t, ..., t) = f(s)`. -/
theorem copulaDensity_diag_eq_of_eq_div {d : ℕ} (hd : 1 ≤ d) (f : ℝ → ℝ) (k : Fin d)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (t : unitInterval)
    (ht : (t : ℝ) = ((k : ℝ) + s) / (d : ℝ)) :
    copulaDensity f (fun _ : Fin d ↦ t) = f s := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [copulaDensity_diag, ht, mul_div_cancel₀ _ hd_ne]
  have heq : (k : ℝ) + s = s + ((k : ℤ) : ℝ) := by push_cast; ring
  rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr hs]

/-! #### Orthogonal Projection of the Copula Density Graph onto the Diagonal Subspace -/

/-- The 2-dimensional diagonal graph subspace `{x ∈ ℝ^{d+1} : x₁ = ⋯ = x_d}` inside
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def diagGraphSubspace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := {x | ∀ i j : Fin d, x i.castSucc = x j.castSucc}
  zero_mem' _ _ := rfl
  add_mem' hx hy i j := by
    simp only [PiLp.add_apply, hx i j, hy i j]
  smul_mem' c x hx i j := by
    simp only [PiLp.smul_apply, smul_eq_mul, hx i j]

/-- Membership characterization for `diagGraphSubspace d`. -/
@[simp, grind =]
theorem mem_diagGraphSubspace {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ diagGraphSubspace d ↔ ∀ i j : Fin d, x i.castSucc = x j.castSucc :=
  Iff.rfl

/-- Unit vector along the main diagonal `(1 / √d, ..., 1 / √d, 0)` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def diagUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun _ : Fin d ↦ 1 / Real.sqrt d) 0)

/-- Definitional unfolding of `diagUnitVec`. -/
theorem diagUnitVec_def (d : ℕ) :
    diagUnitVec d = WithLp.toLp 2 (Fin.snoc (fun _ : Fin d ↦ 1 / Real.sqrt d) 0) :=
  (rfl)

/-- Coordinate evaluation of `diagUnitVec` at `i.castSucc`. -/
@[simp, grind =]
theorem diagUnitVec_apply_castSucc (d : ℕ) (i : Fin d) :
    diagUnitVec d i.castSucc = 1 / Real.sqrt d := by
  simp [diagUnitVec_def, Fin.snoc_castSucc]

/-- Coordinate evaluation of `diagUnitVec` at `Fin.last d`. -/
@[simp, grind =]
theorem diagUnitVec_apply_last (d : ℕ) :
    diagUnitVec d (Fin.last d) = 0 := by
  simp [diagUnitVec_def, Fin.snoc_last]

/-- Vertical unit vector `(0, ..., 0, 1)` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def heightUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun _ : Fin d ↦ 0) 1)

/-- Definitional unfolding of `heightUnitVec`. -/
theorem heightUnitVec_def (d : ℕ) :
    heightUnitVec d = WithLp.toLp 2 (Fin.snoc (fun _ : Fin d ↦ 0) 1) :=
  (rfl)

/-- Coordinate evaluation of `heightUnitVec` at `i.castSucc`. -/
@[simp, grind =]
theorem heightUnitVec_apply_castSucc (d : ℕ) (i : Fin d) :
    heightUnitVec d i.castSucc = 0 := by
  simp [heightUnitVec_def, Fin.snoc_castSucc]

/-- Coordinate evaluation of `heightUnitVec` at `Fin.last d`. -/
@[simp, grind =]
theorem heightUnitVec_apply_last (d : ℕ) :
    heightUnitVec d (Fin.last d) = 1 := by
  simp [heightUnitVec_def, Fin.snoc_last]

/-- `diagUnitVec d` lies in `diagGraphSubspace d`. -/
theorem diagUnitVec_mem_diagGraphSubspace (d : ℕ) :
    diagUnitVec d ∈ diagGraphSubspace d := by
  intro i j
  simp

/-- `heightUnitVec d` lies in `diagGraphSubspace d`. -/
theorem heightUnitVec_mem_diagGraphSubspace (d : ℕ) :
    heightUnitVec d ∈ diagGraphSubspace d := by
  intro i j
  simp

/-- For `1 ≤ d`, `{diagUnitVec d, heightUnitVec d}` is an orthonormal pair in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem orthonormal_diagUnitVec_heightUnitVec {d : ℕ} (hd : 1 ≤ d) :
    Orthonormal ℝ ![diagUnitVec d, heightUnitVec d] := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiag_norm : ‖diagUnitVec d‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt hd_pos.le,
      mul_inv_cancel₀ hd_pos.ne']
  have hheight_norm : ‖heightUnitVec d‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp
  have hinner : inner ℝ (diagUnitVec d) (heightUnitVec d) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp
  rw [orthonormal_vecCons_iff, orthonormal_vecCons_iff]
  refine ⟨hdiag_norm, fun _ ↦ ?_, hheight_norm, fun i ↦ Fin.elim0 i, by simp⟩
  simpa using hinner

/-- For `1 ≤ d`, `diagGraphSubspace d` is spanned by `{diagUnitVec d, heightUnitVec d}`. -/
theorem span_diagUnitVec_heightUnitVec {d : ℕ} (hd : 1 ≤ d) :
    Submodule.span ℝ {diagUnitVec d, heightUnitVec d} = diagGraphSubspace d := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact diagUnitVec_mem_diagGraphSubspace d
    · exact heightUnitVec_mem_diagGraphSubspace d
  · intro x hx
    let i₀ : Fin d := ⟨0, by omega⟩
    let c : ℝ := x i₀.castSucc
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hxeq : x = (c * Real.sqrt d) • diagUnitVec d + x (Fin.last d) • heightUnitVec d := by
      refine PiLp.ext (Fin.forall_fin_succ'.mpr ⟨fun i ↦ ?_, ?_⟩)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          diagUnitVec_apply_castSucc, heightUnitVec_apply_castSucc, mul_zero, add_zero]
        rw [hx i i₀]
        change c = (c * Real.sqrt d) * (1 / Real.sqrt d)
        field_simp [hsqrt_ne]
      · simp
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- For `1 ≤ d`, `diagGraphSubspace d` has dimension `2`. -/
theorem finrank_diagGraphSubspace {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (diagGraphSubspace d) = 2 := by
  have hrange :
      Set.range ![diagUnitVec d, heightUnitVec d] = {diagUnitVec d, heightUnitVec d} := by
    ext x
    simp [or_comm]
  rw [← span_diagUnitVec_heightUnitVec hd, ← hrange,
    finrank_span_eq_card (orthonormal_diagUnitVec_heightUnitVec hd).linearIndependent,
    Fintype.card_fin]

/-- Exact closed-form formula for the orthogonal projection of `(u, y) ∈ ℝ^{d+1}` onto
`diagGraphSubspace d`: the diagonal coordinate is `(∑ j, u j) / √d` along `diagUnitVec d`,
and the vertical coordinate is `y` along `heightUnitVec d`. -/
theorem orthogonalProjection_snoc {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) (y : ℝ) :
    ((diagGraphSubspace d).orthogonalProjectionOnto (WithLp.toLp 2 (Fin.snoc u y)) :
        EuclideanSpace ℝ (Fin (d + 1))) =
      ((∑ j : Fin d, u j) / Real.sqrt d) • diagUnitVec d + y • heightUnitVec d := by
  let x : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc u y)
  let v : EuclideanSpace ℝ (Fin (d + 1)) :=
    ((∑ j : Fin d, u j) / Real.sqrt d) • diagUnitVec d + y • heightUnitVec d
  have hv_mem : v ∈ diagGraphSubspace d :=
    (diagGraphSubspace d).add_mem
      ((diagGraphSubspace d).smul_mem _ (diagUnitVec_mem_diagGraphSubspace d))
      ((diagGraphSubspace d).smul_mem _ (heightUnitVec_mem_diagGraphSubspace d))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_orth : ∀ w ∈ diagGraphSubspace d, inner ℝ (x - v) w = 0 := by
    intro w hw
    rw [← span_diagUnitVec_heightUnitVec hd, Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    have hx_last : (x - v).ofLp (Fin.last d) = 0 := by
      simp [x, v, Fin.snoc_last]
    have hcast : ∀ i : Fin d, (x - v).ofLp i.castSucc =
        u i - ((∑ j : Fin d, u j) / Real.sqrt d) * (1 / Real.sqrt d) := by
      intro i
      simp [x, v, Fin.snoc_castSucc]
    have h1 : inner ℝ (x - v) (diagUnitVec d) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial,
        diagUnitVec_apply_castSucc, diagUnitVec_apply_last, hx_last, mul_zero, add_zero]
      simp_rw [hcast, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm (d : ℝ), div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']
      ring
    have h2 : inner ℝ (x - v) (heightUnitVec d) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp [hx_last]
    rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2, mul_zero, mul_zero, add_zero]
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem hv_orth

/-- The open `d`-dimensional unit hypercube `(0, 1)^d` in `Fin d → ℝ`. -/
def openUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional unfolding of `openUnitCube`. -/
theorem openUnitCube_def (d : ℕ) : openUnitCube d = Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 :=
  (rfl)

/-- Membership characterization for `openUnitCube d`. -/
@[simp, grind =]
theorem mem_openUnitCube {d : ℕ} {u : Fin d → ℝ} :
    u ∈ openUnitCube d ↔ ∀ i : Fin d, u i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [openUnitCube, Set.mem_univ_pi]

/-- The graph `{(u, c_f(u)) : u ∈ (0, 1)^d}` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def copulaDensityGraph (d : ℕ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p | ∃ u ∈ openUnitCube d, p = WithLp.toLp 2 (Fin.snoc u (copulaDensityReal f u))}

/-- Definitional unfolding of `copulaDensityGraph`. -/
theorem copulaDensityGraph_def (d : ℕ) (f : ℝ → ℝ) :
    copulaDensityGraph d f =
      {p | ∃ u ∈ openUnitCube d, p = WithLp.toLp 2 (Fin.snoc u (copulaDensityReal f u))} :=
  (rfl)

/-- Membership characterization for `copulaDensityGraph d f`. -/
theorem mem_copulaDensityGraph {d : ℕ} {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ copulaDensityGraph d f ↔
      ∃ u ∈ openUnitCube d, p = WithLp.toLp 2 (Fin.snoc u (copulaDensityReal f u)) :=
  Iff.rfl

/-- The orthogonal projection of `copulaDensityGraph d f = {(u, c_f(u)) : u ∈ (0, 1)^d}` onto
the 2-dimensional diagonal subspace `diagGraphSubspace d` equals `d` side-by-side copies of the
graph of `f` (`(0, 1)` for `k = 0` and `[0, 1)` for `1 ≤ k < d`), each compressed horizontally by
`√d`. -/
theorem orthogonalProjection_image_copulaDensityGraph {d : ℕ} (hd : 1 ≤ d) (f : ℝ → ℝ) :
    (fun p ↦ ((diagGraphSubspace d).orthogonalProjectionOnto p :
        EuclideanSpace ℝ (Fin (d + 1)))) '' copulaDensityGraph d f =
      ((fun s : ℝ ↦ (s / Real.sqrt d) • diagUnitVec d + f s • heightUnitVec d) ''
          Set.Ioo (0 : ℝ) 1) ∪
        ⋃ k ∈ {k : Fin d | 1 ≤ k.1},
          (fun s : ℝ ↦ (((k : ℝ) + s) / Real.sqrt d) • diagUnitVec d + f s • heightUnitVec d) ''
            Set.Ico (0 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    dsimp only
    rw [orthogonalProjection_snoc hd u (copulaDensityReal f u)]
    let r : ℝ := ∑ j : Fin d, u j
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hr_pos : 0 < r := Finset.sum_pos (fun j _ ↦ ((mem_openUnitCube.mp hu) j).1) hne
    have hr_lt : r < (d : ℝ) := by
      calc r = ∑ j : Fin d, u j := rfl
        _ < ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ((mem_openUnitCube.mp hu) j).2
        _ = (d : ℝ) := by simp
    let k₀ : ℕ := ⌊r⌋₊
    have hk₀_le : (k₀ : ℝ) ≤ r := Nat.floor_le hr_pos.le
    have hk₀_lt_d : k₀ < d := by exact_mod_cast hk₀_le.trans_lt hr_lt
    let k : Fin d := ⟨k₀, hk₀_lt_d⟩
    let s : ℝ := Int.fract r
    have hfr_eq : copulaDensityReal f u = f s := by
      simp only [copulaDensityReal_apply, r, s]
    have hfloor_eq : (k : ℝ) + s = r := by
      change ((⌊r⌋₊ : ℤ) : ℝ) + Int.fract r = r
      rw [Int.natCast_floor_eq_floor hr_pos.le, add_comm, Int.fract_add_floor]
    by_cases hk0 : k.1 = 0
    · left
      have hr_lt_one : r < 1 := Nat.floor_eq_zero.mp hk0
      have hs_eq : s = r := Int.fract_eq_self.mpr ⟨hr_pos.le, hr_lt_one⟩
      refine ⟨s, ⟨hs_eq ▸ hr_pos, hs_eq ▸ hr_lt_one⟩, ?_⟩
      rw [hfr_eq, hs_eq]
    · right
      refine Set.mem_iUnion₂.mpr
        ⟨k, show 1 ≤ k.1 by omega, s, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩
      dsimp only
      rw [hfloor_eq, hfr_eq]
  · intro hq
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases hq with ⟨s, hs, rfl⟩ | hq
    · let u : Fin d → ℝ := fun _ ↦ s / (d : ℝ)
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hu_mem : u ∈ openUnitCube d := by
        rw [mem_openUnitCube]
        intro i
        exact ⟨div_pos hs.1 hd_pos, (div_lt_one hd_pos).mpr (hs.2.trans_le hd_one)⟩
      have hsum : (∑ j : Fin d, u j) = s := by
        simp [u, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne']
      have hdens : copulaDensityReal f u = f s := by
        rw [copulaDensityReal_apply, hsum, Int.fract_eq_self.mpr ⟨hs.1.le, hs.2⟩]
      refine ⟨WithLp.toLp 2 (Fin.snoc u (copulaDensityReal f u)), ⟨u, hu_mem, rfl⟩, ?_⟩
      dsimp only
      rw [orthogonalProjection_snoc hd, hsum, hdens]
    · rw [Set.mem_iUnion₂] at hq
      rcases hq with ⟨k, hk1, s, hs, rfl⟩
      let r : ℝ := (k : ℝ) + s
      let u : Fin d → ℝ := fun _ ↦ r / (d : ℝ)
      have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hk1 : 1 ≤ k.1)
      have hk_add_one_le : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (k.isLt : k.1 + 1 ≤ d)
      have hr_pos : 0 < r := by dsimp [r]; linarith [hs.1]
      have hr_lt : r < (d : ℝ) := by dsimp [r]; linarith [hs.2]
      have hu_mem : u ∈ openUnitCube d := by
        rw [mem_openUnitCube]
        intro i
        exact ⟨div_pos hr_pos hd_pos, (div_lt_one hd_pos).mpr hr_lt⟩
      have hsum : (∑ j : Fin d, u j) = r := by
        simp [u, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne']
      have hdens : copulaDensityReal f u = f s := by
        rw [copulaDensityReal_apply, hsum]
        have heq : r = s + ((k.1 : ℤ) : ℝ) := by dsimp [r]; push_cast; ring
        rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr hs]
      refine ⟨WithLp.toLp 2 (Fin.snoc u (copulaDensityReal f u)), ⟨u, hu_mem, rfl⟩, ?_⟩
      dsimp only
      rw [orthogonalProjection_snoc hd, hsum, hdens]

end Papers.arxiv_2204_04336
