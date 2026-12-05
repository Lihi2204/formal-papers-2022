module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasulov Xaydar Raupovich, "Qualitative
   analysis of strictly non-Volterra quadratic dynamical systems with continuous time",
   arXiv:2211.06186v2, https://arxiv.org/abs/2211.06186, DOI: https://doi.org/10.46298/cm.10528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.QuadraticStochastic.Basic
public import PaperLib.Dynamics.QuadraticStochastic.CoordinateSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Strictly Non-Volterra Three-State Quadratic Dynamical System, Simplex Invariance, and Equilibria

This module formalizes the continuous-time three-state strictly non-Volterra quadratic dynamical
system from `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`), its underlying cubic stochastic
heredity tensor and canonical `Dynamics.QuadraticStochasticOperator` on `Fin 3`, positive
invariance and global well-posedness on `Dynamics.simplex (Fin 3)` (the coordinate embedding of
`Convexity.StdSimplex ℝ (Fin 3)`), Definition 1 of equilibrium positions, and the complete
classification of all eight equilibria in $\mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2211_06186.rasulovCubic`, `Papers.arxiv_2211_06186.rasulovQSO`: symmetric
  strictly non-Volterra cubic stochastic heredity tensor on `Fin 3` with $P_{ii,k} = 1/2$
  ($k \neq i$), $P_{ii,i} = 0$, $P_{ij,k} = 1$ ($i,j,k$ pairwise distinct), and $P_{ij,k} = 0$
  otherwise, packaged as a canonical `Dynamics.QuadraticStochasticOperator (Fin 3)`.
* `Papers.arxiv_2211_06186.rasulovField`,
  `Papers.arxiv_2211_06186.rasulovField_eq_rasulovQSO_sub`,
  `Papers.arxiv_2211_06186.rasulovQSO_toStdSimplexOp_eq`: continuous-time vector field
  $f(x) = Q_P(x) - x$ and identification of the induced discrete operator with
  `isCubicStochastic_rasulovCubic.quadraticSimplexOp`.
* `Papers.arxiv_2211_06186.mem_simplex_fin_three`,
  `Papers.arxiv_2211_06186.simplex_fin_three_eq_range_weights`,
  `Papers.arxiv_2211_06186.isPositivelyInvariant_simplex`,
  `Papers.arxiv_2211_06186.existsUnique_globalForwardODESol_rasulovField_simplex`: coordinate
  and `Convexity.StdSimplex` equivalences for `Dynamics.simplex (Fin 3)`, positive invariance,
  and global forward existence and uniqueness on the standard 2-simplex.
* `Papers.arxiv_2211_06186.isGlobalForwardODESol_const_of_rasulovField_eq_zero`,
  `Papers.arxiv_2211_06186.eqM1` .. `Papers.arxiv_2211_06186.eqM8`,
  `Papers.arxiv_2211_06186.rasulovField_eq_zero_iff`,
  `Papers.arxiv_2211_06186.rasulovField_eq_zero_and_mem_simplex_iff`,
  `Papers.arxiv_2211_06186.isFixedPt_quadraticSimplexOp_iff`,
  `Papers.arxiv_2211_06186.setOf_mem_simplex_and_rasulovField_eq_zero_eq`,
  `Papers.arxiv_2211_06186.setOf_rasulovField_eq_zero_ne_singleton_eqM2`: Definition 1,
  classification of all eight equilibria in $\mathbb{R}^3$, uniqueness of the barycenter on the
  standard 2-simplex, and Section 4 comparison with the discrete QSO.

## Source correspondence

* `CiM-798-Rasulov.tex`:
  * Section 2, system `(1)`: `rasulovCubic`, `rasulovQSO`, `rasulovField`,
    `isPositivelyInvariant_simplex`, `existsUnique_globalForwardODESol_rasulovField_simplex`.
  * Section 3, sum identity leading to `(2)`: `sum_rasulovField`,
    `hasDerivWithinAt_sum_rasulovField`.
  * Section 3, Definition 1 and equilibrium classification `M_1`..`M_8`:
    `isGlobalForwardODESol_const_of_rasulovField_eq_zero`, `eqM1`..`eqM8`,
    `rasulovField_eq_zero_iff`, `rasulovField_eq_zero_and_mem_simplex_iff`.
  * Section 4, fixed-point coincidence with the discrete QSO on the simplex:
    `isFixedPt_quadraticSimplexOp_iff`, `setOf_mem_simplex_and_rasulovField_eq_zero_eq`,
    `setOf_rasulovField_eq_zero_ne_singleton_eqM2`.
-/

public section

namespace Papers.arxiv_2211_06186

open Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Cubic Stochastic Tensor, Canonical QSO, and Vector Field -/

section TensorAndField

/-- The strictly non-Volterra symmetric cubic stochastic heredity tensor on three states:
$P_{ii,i} = 0$, $P_{ii,k} = 1/2$ for $k \neq i$, and $P_{ij,k} = 1$ when $i, j, k$ are distinct
(and $0$ otherwise). -/
@[expose] noncomputable def rasulovCubic : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦
  if i = j then (if k = i then 0 else 1 / 2)
  else (if k ≠ i ∧ k ≠ j then 1 else 0)

theorem rasulovCubic_def :
    rasulovCubic = fun i j k : Fin 3 ↦
      if i = j then (if k = i then 0 else 1 / 2)
      else (if k ≠ i ∧ k ≠ j then 1 else 0) :=
  rfl

@[simp, grind =]
theorem rasulovCubic_apply (i j k : Fin 3) :
    rasulovCubic i j k =
      if i = j then (if k = i then 0 else 1 / 2)
      else (if k ≠ i ∧ k ≠ j then 1 else 0) :=
  rfl

/-- The tensor `rasulovCubic` is cubic stochastic. -/
theorem isCubicStochastic_rasulovCubic : IsCubicStochastic rasulovCubic := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rasulovCubic_apply]
  · fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_three] <;>
      simp [rasulovCubic_apply] <;> norm_num

/-- The tensor `rasulovCubic` is symmetric in its parent indices. -/
theorem isSymmetricCubic_rasulovCubic : IsSymmetricCubic rasulovCubic := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The tensor `rasulovCubic` vanishes whenever the offspring state agrees with either parent
state, expressing the strictly non-Volterra condition. -/
theorem rasulovCubic_strictlyNonVolterra (i j : Fin 3) :
    rasulovCubic i j i = 0 ∧ rasulovCubic i j j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [rasulovCubic_apply]

/-- The tensor `rasulovCubic` fails the Volterra condition. -/
theorem not_isVolterraCubic_rasulovCubic : ¬ IsVolterraCubic rasulovCubic := by
  intro hV
  have h001 : rasulovCubic 0 0 1 = 0 := hV.eq_zero (by decide) (by decide)
  norm_num [rasulovCubic_apply] at h001

/-- The canonical `Dynamics.QuadraticStochasticOperator` on `Fin 3` associated with
`rasulovCubic`. -/
@[expose] noncomputable def rasulovQSO : QuadraticStochasticOperator (Fin 3) where
  coeff := rasulovCubic
  coeff_nonneg := isCubicStochastic_rasulovCubic.nonneg
  coeff_symm := isSymmetricCubic_rasulovCubic.apply
  sum_coeff := isCubicStochastic_rasulovCubic.sum_eq_one

theorem rasulovQSO_coeff_def : rasulovQSO.coeff = rasulovCubic :=
  rfl

@[simp]
theorem rasulovQSO_coeff_apply (i j k : Fin 3) :
    rasulovQSO.coeff i j k = rasulovCubic i j k :=
  rfl

theorem rasulovQSO_apply (x : Fin 3 → ℝ) (k : Fin 3) :
    rasulovQSO x k = quadraticMap rasulovCubic x k := by
  rw [QuadraticStochasticOperator.coe_eq_quadraticMap, rasulovQSO_coeff_def]

/-- The continuous-time quadratic vector field `f(x) = Q_P(x) - x` on `Fin 3 → ℝ`. -/
@[expose] noncomputable def rasulovField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  quadraticMap rasulovCubic x - x

theorem rasulovField_def (x : Fin 3 → ℝ) :
    rasulovField x = quadraticMap rasulovCubic x - x :=
  rfl

@[simp, grind =]
theorem rasulovField_apply (x : Fin 3 → ℝ) (k : Fin 3) :
    rasulovField x k = quadraticMap rasulovCubic x k - x k :=
  rfl

/-- The vector field `rasulovField` equals `rasulovQSO x - x`. -/
theorem rasulovField_eq_rasulovQSO_sub (x : Fin 3 → ℝ) :
    rasulovField x = rasulovQSO x - x := by
  rw [rasulovField_def, QuadraticStochasticOperator.coe_eq_quadraticMap, rasulovQSO_coeff_def]

/-- The induced discrete operator `rasulovQSO.toStdSimplexOp` on `Convexity.StdSimplex ℝ (Fin 3)`
coincides with `isCubicStochastic_rasulovCubic.quadraticSimplexOp`. -/
theorem rasulovQSO_toStdSimplexOp_eq :
    rasulovQSO.toStdSimplexOp = isCubicStochastic_rasulovCubic.quadraticSimplexOp := by
  ext s k
  rw [QuadraticStochasticOperator.toStdSimplexOp, weights_quadraticSimplexOp_apply]
  rfl

/-- Explicit formula for the zeroth coordinate of `rasulovField`. -/
theorem rasulovField_zero (x : Fin 3 → ℝ) :
    rasulovField x 0 =
      (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0 := by
  simp only [rasulovField_apply, quadraticMap_apply, Fin.sum_univ_three, rasulovCubic_apply,
    Fin.isValue]
  norm_num
  ring

/-- Explicit formula for the first coordinate of `rasulovField`. -/
theorem rasulovField_one (x : Fin 3 → ℝ) :
    rasulovField x 1 =
      (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 0 * x 2 - x 1 := by
  simp only [rasulovField_apply, quadraticMap_apply, Fin.sum_univ_three, rasulovCubic_apply,
    Fin.isValue]
  norm_num
  ring

/-- Explicit formula for the second coordinate of `rasulovField`. -/
theorem rasulovField_two (x : Fin 3 → ℝ) :
    rasulovField x 2 =
      (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2 := by
  simp only [rasulovField_apply, quadraticMap_apply, Fin.sum_univ_three, rasulovCubic_apply,
    Fin.isValue]
  norm_num
  ring

/-- Adding all three coordinates of `rasulovField x` yields `(∑ i, x i)^2 - ∑ i, x i`. -/
theorem sum_rasulovField (x : Fin 3 → ℝ) :
    ∑ i, rasulovField x i = (∑ i, x i) ^ 2 - ∑ i, x i := by
  have hquad : ∑ k, quadraticMap rasulovCubic x k = (∑ i, x i) * ∑ j, x j :=
    isCubicStochastic_rasulovCubic.sum_quadraticMap x
  simp only [rasulovField_apply, Finset.sum_sub_distrib, hquad, sq]

/-- Along any curve satisfying `HasDerivWithinAt x (rasulovField (x t)) s t`, the total coordinate
sum `X(t) = ∑ i, x t i` satisfies `X'(t) = X(t)^2 - X(t)` within `s`. -/
theorem hasDerivWithinAt_sum_rasulovField {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (rasulovField (x t)) s t) :
    HasDerivWithinAt (fun u ↦ ∑ i, x u i) ((∑ i, x t i) ^ 2 - ∑ i, x t i) s t := by
  have hx_i : ∀ i : Fin 3, HasDerivWithinAt (fun u ↦ x u i) (rasulovField (x t) i) s t :=
    hasDerivWithinAt_pi.mp hx
  have hsum : HasDerivWithinAt (fun u ↦ ∑ i, x u i) (∑ i, rasulovField (x t) i) s t := by
    simpa only [Finset.sum_apply] using HasDerivWithinAt.fun_sum fun i _ ↦ hx_i i
  simpa only [sum_rasulovField] using hsum

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

/-- The vector field `rasulovField` is globally $C^\infty$ on `Fin 3 → ℝ`. -/
theorem contDiff_rasulovField : ContDiff ℝ (⊤ : ℕ∞) rasulovField := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  have h2 := contDiff_coord 2
  fin_cases k
  · change ContDiff ℝ (⊤ : ℕ∞) fun x ↦ rasulovField x 0
    simp only [rasulovField_zero]
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun x ↦ rasulovField x 1
    simp only [rasulovField_one]
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun x ↦ rasulovField x 2
    simp only [rasulovField_two]
    fun_prop

/-- The vector field `rasulovField` is locally Lipschitz everywhere on `Fin 3 → ℝ`. -/
theorem locallyLipschitzOn_rasulovField : LocallyLipschitzOn Set.univ rasulovField := by
  intro x _
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨K, U, hU, hK⟩ := (contDiff_rasulovField.of_le h1).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Scalar quadratic-Lyapunov criterion: if `g : ℝ → ℝ` has equilibrium `g u₀ = 0` and satisfies
`2 * (u - u₀) * g u ≤ -μ * (u - u₀) ^ 2` on `[u₀ - r, u₀ + r]` (`r > 0`, `μ > 0`), then `u₀` is
locally asymptotically stable for `g`. -/
theorem isLocallyAsymptoticallyStable_real_of_quad_decay {g : ℝ → ℝ} {u₀ r μ : ℝ}
    (hg0 : g u₀ = 0) (hr : 0 < r) (hμ : 0 < μ)
    (hdec : ∀ u : ℝ, |u - u₀| ≤ r → 2 * (u - u₀) * g u ≤ -μ * (u - u₀) ^ 2) :
    ODE.IsLocallyAsymptoticallyStable g u₀ := by
  refine ⟨⟨hg0, fun ε hε ↦ ?_⟩, r, hr, fun u hu h0 ↦ ?_⟩
  · refine ⟨min ε r, lt_min hε hr, fun T hT u hu hinit t ht ↦ ?_⟩
    rw [Real.norm_eq_abs] at hinit ⊢
    have hlt_r : |u 0 - u₀| < r := hinit.trans_le (min_le_right _ _)
    have hV0 : (u 0 - u₀) ^ 2 < r ^ 2 := by
      nlinarith [sq_abs (u 0 - u₀), abs_nonneg (u 0 - u₀)]
    have hV_cont : ContinuousOn (fun s ↦ (u s - u₀) ^ 2) (Set.Icc 0 T) :=
      ((hu.continuousOn.sub continuousOn_const).pow 2)
    have hV_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun s ↦ (u s - u₀) ^ 2)
        (2 * (u s - u₀) * g (u s)) (Set.Ici s) s := fun s hs ↦ by
      have hd := (hu.hasDerivWithinAt_Ici hs).sub_const u₀
      simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
    have hlt_bar : ∀ s ∈ Set.Icc 0 T, (u s - u₀) ^ 2 < r ^ 2 := fun s hs ↦ by
      by_contra hge
      push Not at hge
      let S : Set ℝ := {w ∈ Set.Icc 0 s | r ^ 2 ≤ (u w - u₀) ^ 2}
      have hmem : sInf S ∈ S :=
        ((hV_cont.mono (Set.Icc_subset_Icc_right hs.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici).csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, hge⟩ ⟨0, fun _ hw ↦ hw.1.1⟩
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (hV_cont.mono (Set.Icc_subset_Icc_right (hmem.1.2.trans hs.2)))
        (fun w hw ↦ hV_deriv w ⟨hw.1, hw.2.trans_le (hmem.1.2.trans hs.2)⟩)
        (fun w hw ↦ by
          have hwlt : (u w - u₀) ^ 2 < r ^ 2 := by
            by_contra hwge
            push Not at hwge
            exact not_le_of_gt hw.2
              (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hw.1, hw.2.le.trans hmem.1.2⟩, hwge⟩)
          have habs : |u w - u₀| ≤ r := by
            nlinarith [sq_abs (u w - u₀), abs_nonneg (u w - u₀)]
          have hd_neg := hdec (u w) habs
          have hnonneg : 0 ≤ μ * (u w - u₀) ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
          linarith)
        ⟨hmem.1.1, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
      linarith [hmem.2]
    have hle_init : (u t - u₀) ^ 2 ≤ (u 0 - u₀) ^ 2 := by
      have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        hV_cont hV_deriv
        (fun s hs ↦ by
          have habs : |u s - u₀| ≤ r := by
            have hlt := hlt_bar s (Set.Ico_subset_Icc_self hs)
            nlinarith [sq_abs (u s - u₀), abs_nonneg (u s - u₀)]
          have hd_neg := hdec (u s) habs
          have hnonneg : 0 ≤ μ * (u s - u₀) ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
          linarith)
        ht
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
    have habs_le : |u t - u₀| ≤ |u 0 - u₀| := by
      nlinarith [sq_abs (u t - u₀), sq_abs (u 0 - u₀), abs_nonneg (u t - u₀), abs_nonneg (u 0 - u₀)]
    exact habs_le.trans_lt (hinit.trans_le (min_le_left _ _))
  · rw [Real.norm_eq_abs] at h0
    have hbar := fun t (ht : 0 ≤ t) ↦ ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
      (V := fun s ↦ (u s - u₀) ^ 2) (μ := μ) (B := r ^ 2) (a := 0) hμ (sq_pos_of_pos hr)
      ((hu.continuousOn.fun_sub continuousOn_const).fun_pow 2)
      (fun s hs ↦ by
        have hd := (hu.hasDerivWithinAt_Ici hs).sub_const u₀
        simpa only [sq] using (hd.fun_mul hd).congr_deriv
          (show g (u s) * (u s - u₀) + (u s - u₀) * g (u s) = 2 * (u s - u₀) * g (u s) by ring))
      (by nlinarith [sq_abs (u 0 - u₀), abs_nonneg (u 0 - u₀)])
      (fun s _ hVs ↦ by
        have habs : |u s - u₀| ≤ r := by nlinarith [sq_abs (u s - u₀), abs_nonneg (u s - u₀)]
        exact hdec (u s) habs)
      ht
    have htend_sq : Tendsto (fun t : ℝ ↦ (u t - u₀) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by
          simpa only [Function.comp_def, id_eq, mul_zero] using
            (tendsto_const_nhds (x := (u 0 - u₀) ^ 2)).mul
              (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          simpa only [sub_zero, neg_mul] using (hbar t ht).2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp htend_sq

end TensorAndField

/-! ### 2. Canonical Standard Simplex and Positive Invariance -/

section SimplexInvariance

/-- Coordinatewise characterization of membership in `Dynamics.simplex (Fin 3)`. -/
theorem mem_simplex_fin_three {x : Fin 3 → ℝ} :
    x ∈ simplex (Fin 3) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  rw [mem_simplex_iff, Fin.sum_univ_three]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨h 0, h 1, h 2, hs⟩,
    fun ⟨h0, h1, h2, hs⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, hs⟩⟩

/-- `Dynamics.simplex (Fin 3)` coincides with the image of `Convexity.StdSimplex ℝ (Fin 3)`
under `weights`. -/
theorem simplex_fin_three_eq_range_weights :
    simplex (Fin 3) = Set.range (fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑s.weights) :=
  simplex_eq_range_stdSimplex_weights

/-- At any boundary point `x ∈ Dynamics.simplex (Fin 3)` with `x i = 0`, the `i`-th component of
`rasulovField` is at least `1 / 2`. -/
theorem rasulovField_ge_half_of_mem_simplex_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ simplex (Fin 3))
    {i : Fin 3} (hxi : x i = 0) : 1 / 2 ≤ rasulovField x i := by
  rw [mem_simplex_fin_three] at hx
  rcases hx with ⟨h0, h1, h2, hsum⟩
  fin_cases i
  · change x 0 = 0 at hxi
    change 1 / 2 ≤ rasulovField x 0
    rw [rasulovField_zero, hxi]
    rw [hxi, zero_add] at hsum
    have hsq : (1 : ℝ) = (x 1 + x 2) ^ 2 := by rw [hsum, one_pow]
    nlinarith [mul_nonneg h1 h2]
  · change x 1 = 0 at hxi
    change 1 / 2 ≤ rasulovField x 1
    rw [rasulovField_one, hxi]
    rw [hxi, add_zero] at hsum
    have hsq : (1 : ℝ) = (x 0 + x 2) ^ 2 := by rw [hsum, one_pow]
    nlinarith [mul_nonneg h0 h2]
  · change x 2 = 0 at hxi
    change 1 / 2 ≤ rasulovField x 2
    rw [rasulovField_two, hxi]
    rw [hxi, add_zero] at hsum
    have hsq : (1 : ℝ) = (x 0 + x 1) ^ 2 := by rw [hsum, one_pow]
    nlinarith [mul_nonneg h0 h1]

private lemma sum_eq_one_of_isLocalForwardODESol {x₀ : Fin 3 → ℝ} {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol rasulovField Set.univ x₀ T x) (hsum₀ : ∑ i, x₀ i = 1) :
    ∀ t ∈ Set.Icc 0 T, ∑ i, x t i = 1 := by
  have hlip : LocallyLipschitzOn Set.univ (fun u : ℝ ↦ u ^ 2 - u) := by
    intro z _
    have hcd : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2 - u) := (contDiff_id.pow 2).sub contDiff_id
    obtain ⟨K, U, hU, hK⟩ := hcd.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  have hX : ODE.IsLocalForwardODESol (fun u : ℝ ↦ u ^ 2 - u) Set.univ 1 T
      (fun t ↦ ∑ i, x t i) := by
    refine ⟨hx.nonneg, ?_, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
    · change ∑ i, x 0 i = 1
      rw [hx.apply_zero, hsum₀]
    · exact hasDerivWithinAt_sum_rasulovField (hx.hasDerivWithinAt ht)
  have hone : ODE.IsLocalForwardODESol (fun u : ℝ ↦ u ^ 2 - u) Set.univ 1 T (fun _ ↦ 1) :=
    ⟨hx.nonneg, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
      simpa using hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn hlip hX hone

private lemma nonneg_of_isLocalForwardODESol {x₀ : Fin 3 → ℝ} {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol rasulovField Set.univ x₀ T x) (hx₀ : x₀ ∈ simplex (Fin 3)) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ x t i := by
  intro t ht i
  have hx₀' := mem_simplex_iff.mp hx₀
  have hsum : ∀ s ∈ Set.Icc 0 T, ∑ j, x s j = 1 :=
    sum_eq_one_of_isLocalForwardODESol hx hx₀'.2
  by_contra hneg
  push Not at hneg
  let S : Set ℝ := {s ∈ Set.Icc 0 t | ∀ u ∈ Set.Icc 0 s, ∀ j, 0 ≤ x u j}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht.1⟩, fun u hu j ↦ ?_⟩
    obtain rfl : u = 0 := le_antisymm hu.2 hu.1
    rw [hx.apply_zero]
    exact hx₀'.1 j
  have hbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let ts : ℝ := sSup S
  have hts_mem_Icc : ts ∈ Set.Icc 0 t :=
    ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2⟩
  have hts_le_T : ts ≤ T := hts_mem_Icc.2.trans ht.2
  have hts_nonneg_all : ∀ u ∈ Set.Ico 0 ts, ∀ j, 0 ≤ x u j := by
    intro u hu j
    obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2
    exact hs.2 u ⟨hu.1, hus.le⟩ j
  have hts_nonneg : ∀ j, 0 ≤ x ts j := by
    intro j
    rcases eq_or_lt_of_le hts_mem_Icc.1 with hts0 | hts_pos
    · rw [← hts0, hx.apply_zero]
      exact hx₀'.1 j
    · have hcont_j : ContinuousWithinAt (fun u ↦ x u j) (Set.Icc 0 T) ts :=
        continuousWithinAt_pi.mp (hx.continuousOn ts ⟨hts_mem_Icc.1, hts_le_T⟩) j
      have hle_j : ∀ᶠ u in 𝓝[Set.Ico 0 ts] ts, 0 ≤ x u j := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hts_nonneg_all u hu j
      have hcont_ico : ContinuousWithinAt (fun u ↦ x u j) (Set.Ico 0 ts) ts :=
        hcont_j.mono (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hts_le_T))
      have hnebot : (𝓝[Set.Ico 0 ts] ts).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]
        infer_instance
      exact ge_of_tendsto hcont_ico.tendsto hle_j
  have hts_lt_t : ts < t := by
    refine lt_of_le_of_ne hts_mem_Icc.2 fun h_eq ↦ ?_
    rw [h_eq] at hts_nonneg
    exact not_lt_of_ge (hts_nonneg i) hneg
  have hts_simplex : x ts ∈ simplex (Fin 3) :=
    mem_simplex_iff.mpr ⟨hts_nonneg, hsum ts ⟨hts_mem_Icc.1, hts_le_T⟩⟩
  have hpos_near : ∀ j : Fin 3, ∃ δ > (0 : ℝ), ∀ u ∈ Set.Icc ts (ts + δ), 0 ≤ x u j := by
    intro j
    rcases eq_or_lt_of_le (hts_nonneg j) with hzero | hpos
    · have hderiv_j : HasDerivWithinAt (fun u ↦ x u j) (rasulovField (x ts) j)
          (Set.Ici ts) ts :=
        hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt_Ici ⟨hts_mem_Icc.1, hts_lt_t.trans_le ht.2⟩) j
      have hrhs : (0 : ℝ) < rasulovField (x ts) j :=
        lt_of_lt_of_le (by norm_num)
          (rasulovField_ge_half_of_mem_simplex_eq_zero hts_simplex hzero.symm)
      have hslope : Tendsto (fun u ↦ (x u j - x ts j) * (u - ts)⁻¹) (𝓝[>] ts)
          (𝓝 (rasulovField (x ts) j)) := by
        have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_j.mono Set.Ioi_subset_Ici_self)
        have hnhds : 𝓝[Set.Ioi ts \ {ts}] ts = 𝓝[>] ts := by
          rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)]
        rw [hnhds] at htend
        exact htend.congr fun u ↦ by simp [slope_def_field, div_eq_inv_mul, mul_comm]
      have hev : ∀ᶠ u in 𝓝[>] ts, 0 < (x u j - x ts j) * (u - ts)⁻¹ :=
        hslope.eventually (Ioi_mem_nhds hrhs)
      obtain ⟨b, htb, hb_prop⟩ := (nhdsGT_basis_Ioc ts).eventually_iff.mp hev
      refine ⟨b - ts, sub_pos.mpr htb, fun u hu ↦ ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | htu
      · exact hts_nonneg j
      · have hp : 0 < (x u j - x ts j) * (u - ts)⁻¹ := hb_prop ⟨htu, by linarith [hu.2]⟩
        have hpos_diff : 0 < x u j - x ts j :=
          pos_of_mul_pos_left hp (inv_nonneg.mpr (sub_pos.mpr htu).le)
        linarith [hts_nonneg j]
    · have hcont_icc : ContinuousWithinAt (fun u ↦ x u j) (Set.Icc 0 T) ts :=
        continuousWithinAt_pi.mp (hx.continuousOn ts ⟨hts_mem_Icc.1, hts_le_T⟩) j
      have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ici ts] ts :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici ts)
          (Iio_mem_nhds (hts_lt_t.trans_le ht.2)))
          fun _ hu ↦ ⟨hts_mem_Icc.1.trans hu.1, hu.2.le⟩
      have hcont_ici' : ContinuousWithinAt (fun u ↦ x u j) (Set.Ici ts) ts :=
        hcont_icc.mono_of_mem_nhdsWithin hmem
      have hev : ∀ᶠ u in 𝓝[Set.Ici ts] ts, 0 < x u j :=
        hcont_ici'.eventually (Ioi_mem_nhds hpos)
      obtain ⟨b, htb, hb_prop⟩ := (nhdsGE_basis_Icc (a := ts)).eventually_iff.mp hev
      refine ⟨b - ts, sub_pos.mpr htb, fun u hu ↦ ?_⟩
      exact (hb_prop ⟨hu.1, by linarith [hu.2]⟩).le
  obtain ⟨δ₀, hδ₀, h0_pos⟩ := hpos_near 0
  obtain ⟨δ₁, hδ₁, h1_pos⟩ := hpos_near 1
  obtain ⟨δ₂, hδ₂, h2_pos⟩ := hpos_near 2
  let δ : ℝ := min (min δ₀ δ₁) (min δ₂ (t - ts))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ (sub_pos.mpr hts_lt_t))
  have hδ0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδt : δ ≤ t - ts := (min_le_right _ _).trans (min_le_right _ _)
  have hmem_ext : ts + δ ∈ S := by
    refine ⟨⟨by linarith [hts_mem_Icc.1], by linarith⟩, fun u hu j ↦ ?_⟩
    by_cases huts : u < ts
    · exact hts_nonneg_all u ⟨hu.1, huts⟩ j
    · have htsu : ts ≤ u := not_lt.mp huts
      fin_cases j
      · exact h0_pos u ⟨htsu, hu.2.trans (by linarith)⟩
      · exact h1_pos u ⟨htsu, hu.2.trans (by linarith)⟩
      · exact h2_pos u ⟨htsu, hu.2.trans (by linarith)⟩
  have hle_sSup : ts + δ ≤ ts := le_csSup hbdd hmem_ext
  linarith

/-- Every local forward ODE solution of `rasulovField` starting in `Dynamics.simplex (Fin 3)`
remains in `Dynamics.simplex (Fin 3)` on `[0, T]`. -/
theorem mem_simplex_of_isLocalForwardODESol {x₀ : Fin 3 → ℝ} {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol rasulovField Set.univ x₀ T x) (hx₀ : x₀ ∈ simplex (Fin 3)) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ simplex (Fin 3) := by
  intro t ht
  exact mem_simplex_iff.mpr
    ⟨nonneg_of_isLocalForwardODESol hx hx₀ t ht,
      sum_eq_one_of_isLocalForwardODESol hx (mem_simplex_iff.mp hx₀).2 t ht⟩

/-- `Dynamics.simplex (Fin 3)` is positively invariant under `rasulovField`. -/
theorem isPositivelyInvariant_simplex :
    ODE.IsPositivelyInvariant rasulovField (simplex (Fin 3)) := by
  intro x hx hx₀ t ht
  exact mem_simplex_of_isLocalForwardODESol (hx.restrict_Icc ht) hx₀ t ⟨ht, le_rfl⟩

/-- Global existence and uniqueness of forward ODE solutions of `rasulovField` starting in
`Dynamics.simplex (Fin 3)`, staying inside `Dynamics.simplex (Fin 3)` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_rasulovField_simplex {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ simplex (Fin 3)) :
    ∃ x : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x ∧
      (∀ t ∈ Set.Ici 0, x t ∈ simplex (Fin 3)) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ y →
        Set.EqOn y x (Set.Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ locallyLipschitzOn_rasulovField
    isCompact_simplex (Set.subset_univ _) hx₀
    fun _ _ _ hx t ht ↦ mem_simplex_of_isLocalForwardODESol hx hx₀ t ht

end SimplexInvariance

/-! ### 3. Definition 1, Equilibria Classification, and Discrete QSO Comparison -/

section Equilibria

/-- Definition 1: any point `xStar` with `rasulovField xStar = 0` yields a constant global
forward solution `t ↦ xStar` of `rasulovField`. -/
theorem isGlobalForwardODESol_const_of_rasulovField_eq_zero {xStar : Fin 3 → ℝ}
    (hx : rasulovField xStar = 0) :
    ODE.IsGlobalForwardODESol rasulovField Set.univ xStar (fun _ ↦ xStar) :=
  ODE.isGlobalForwardODESol_iff.mpr
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
      simpa [hx] using hasDerivWithinAt_const t (Set.Ici 0) xStar⟩

/-- Equilibrium $M_1 = (0, 0, 0)$. -/
@[expose] def eqM1 : Fin 3 → ℝ := ![0, 0, 0]

/-- Equilibrium $M_2 = (1/3, 1/3, 1/3)$ (barycenter of the simplex). -/
@[expose] noncomputable def eqM2 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- Equilibrium $M_3 = (-1, -1, 3)$. -/
@[expose] def eqM3 : Fin 3 → ℝ := ![-1, -1, 3]

/-- Equilibrium $M_4 = (-2/3, -2/3, 4/3)$. -/
@[expose] noncomputable def eqM4 : Fin 3 → ℝ := ![-2 / 3, -2 / 3, 4 / 3]

/-- Equilibrium $M_5 = (-1, 3, -1)$. -/
@[expose] def eqM5 : Fin 3 → ℝ := ![-1, 3, -1]

/-- Equilibrium $M_6 = (3, -1, -1)$. -/
@[expose] def eqM6 : Fin 3 → ℝ := ![3, -1, -1]

/-- Equilibrium $M_7 = (-2/3, 4/3, -2/3)$. -/
@[expose] noncomputable def eqM7 : Fin 3 → ℝ := ![-2 / 3, 4 / 3, -2 / 3]

/-- Equilibrium $M_8 = (4/3, -2/3, -2/3)$. -/
@[expose] noncomputable def eqM8 : Fin 3 → ℝ := ![4 / 3, -2 / 3, -2 / 3]

theorem eqM1_def : eqM1 = ![0, 0, 0] := rfl
theorem eqM2_def : eqM2 = ![1 / 3, 1 / 3, 1 / 3] := rfl
theorem eqM3_def : eqM3 = ![-1, -1, 3] := rfl
theorem eqM4_def : eqM4 = ![-2 / 3, -2 / 3, 4 / 3] := rfl
theorem eqM5_def : eqM5 = ![-1, 3, -1] := rfl
theorem eqM6_def : eqM6 = ![3, -1, -1] := rfl
theorem eqM7_def : eqM7 = ![-2 / 3, 4 / 3, -2 / 3] := rfl
theorem eqM8_def : eqM8 = ![4 / 3, -2 / 3, -2 / 3] := rfl

@[simp] theorem eqM1_apply (i : Fin 3) : eqM1 i = 0 := by fin_cases i <;> rfl
@[simp] theorem eqM2_apply (i : Fin 3) : eqM2 i = 1 / 3 := by fin_cases i <;> rfl
@[simp] theorem eqM3_zero : eqM3 0 = -1 := rfl
@[simp] theorem eqM3_one : eqM3 1 = -1 := rfl
@[simp] theorem eqM3_two : eqM3 2 = 3 := rfl
@[simp] theorem eqM4_zero : eqM4 0 = -2 / 3 := rfl
@[simp] theorem eqM4_one : eqM4 1 = -2 / 3 := rfl
@[simp] theorem eqM4_two : eqM4 2 = 4 / 3 := rfl
@[simp] theorem eqM5_zero : eqM5 0 = -1 := rfl
@[simp] theorem eqM5_one : eqM5 1 = 3 := rfl
@[simp] theorem eqM5_two : eqM5 2 = -1 := rfl
@[simp] theorem eqM6_zero : eqM6 0 = 3 := rfl
@[simp] theorem eqM6_one : eqM6 1 = -1 := rfl
@[simp] theorem eqM6_two : eqM6 2 = -1 := rfl
@[simp] theorem eqM7_zero : eqM7 0 = -2 / 3 := rfl
@[simp] theorem eqM7_one : eqM7 1 = 4 / 3 := rfl
@[simp] theorem eqM7_two : eqM7 2 = -2 / 3 := rfl
@[simp] theorem eqM8_zero : eqM8 0 = 4 / 3 := rfl
@[simp] theorem eqM8_one : eqM8 1 = -2 / 3 := rfl
@[simp] theorem eqM8_two : eqM8 2 = -2 / 3 := rfl

/-- `eqM2` equals the weights of `Convexity.StdSimplex.barycenter`. -/
theorem eqM2_eq_weights_barycenter :
    eqM2 = ⇑(Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights := by
  ext i
  rw [eqM2_apply, Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin]
  norm_num

/-- `eqM2` belongs to `Dynamics.simplex (Fin 3)`. -/
theorem eqM2_mem_simplex : eqM2 ∈ simplex (Fin 3) := by
  rw [eqM2_eq_weights_barycenter, simplex_fin_three_eq_range_weights]
  exact ⟨Convexity.StdSimplex.barycenter, rfl⟩

/-- `eqM1` through `eqM8` are all equilibria of `rasulovField`. -/
theorem rasulovField_equilibria :
    rasulovField eqM1 = 0 ∧ rasulovField eqM2 = 0 ∧ rasulovField eqM3 = 0 ∧
      rasulovField eqM4 = 0 ∧ rasulovField eqM5 = 0 ∧ rasulovField eqM6 = 0 ∧
      rasulovField eqM7 = 0 ∧ rasulovField eqM8 = 0 := by
  have hchk : ∀ p : Fin 3 → ℝ,
      rasulovField p 0 = 0 → rasulovField p 1 = 0 → rasulovField p 2 = 0 →
        rasulovField p = 0 := fun p h0 h1 h2 ↦ funext fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hchk _ (by rw [rasulovField_zero]; norm_num)
      (by rw [rasulovField_one]; norm_num)
      (by rw [rasulovField_two]; norm_num)

private lemma eq_of_coord_relations {a b c : ℝ} (hsum : a + b + c = 0 ∨ a + b + c = 1)
    (h01 : (b - a) * (a + b + 4 * c + 2) = 0)
    (h02 : (c - a) * (a + c + 4 * b + 2) = 0)
    (h12 : (c - b) * (b + c + 4 * a + 2) = 0) :
    (![a, b, c] : Fin 3 → ℝ) = eqM1 ∨ ![a, b, c] = eqM2 ∨ ![a, b, c] = eqM3 ∨
      ![a, b, c] = eqM4 ∨ ![a, b, c] = eqM5 ∨ ![a, b, c] = eqM6 ∨
      ![a, b, c] = eqM7 ∨ ![a, b, c] = eqM8 := by
  have finish : ∀ p : Fin 3 → ℝ, a = p 0 → b = p 1 → c = p 2 → ![a, b, c] = p := by
    intro p ha hb hc
    ext i
    fin_cases i <;> simp [ha, hb, hc]
  rcases hsum with h0 | h1
  · rcases mul_eq_zero.mp h01 with hab | h4c
    · have ha : a = b := by linarith
      rcases mul_eq_zero.mp h02 with hac | h4b
      · have hbc : b = c := by linarith
        have ha0 : a = 0 := by linarith
        left; exact finish eqM1 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · have hval : a = -2 / 3 := by linarith
        right; right; right; left
        exact finish eqM4 (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · have hc : c = (-2 - a - b) / 4 := by linarith
      rcases mul_eq_zero.mp h02 with hac | h4b
      · have hval : b = 4 / 3 := by linarith
        right; right; right; right; right; right; left
        exact finish eqM7 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases mul_eq_zero.mp h12 with hbc | h4a
        · have ha_val : a = 4 / 3 := by linarith
          right; right; right; right; right; right; right
          exact finish eqM8 (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · exfalso; linarith
  · rcases mul_eq_zero.mp h01 with hab | h4c
    · have ha : a = b := by linarith
      rcases mul_eq_zero.mp h02 with hac | h4b
      · have ha_val : a = 1 / 3 := by linarith
        right; left
        exact finish eqM2 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · have hval : a = -1 := by linarith
        right; right; left
        exact finish eqM3 (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · rcases mul_eq_zero.mp h02 with hac | h4b
      · have hb_val : b = 3 := by linarith
        right; right; right; right; left
        exact finish eqM5 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rcases mul_eq_zero.mp h12 with hbc | h4a
        · have ha_val : a = 3 := by linarith
          right; right; right; right; right; left
          exact finish eqM6 (by simp; linarith) (by simp; linarith) (by simp; linarith)
        · exfalso; linarith

/-- Complete classification of equilibria of `rasulovField` in `Fin 3 → ℝ`: `rasulovField x = 0`
if and only if `x` is one of the eight points `eqM1`..`eqM8`. -/
theorem rasulovField_eq_zero_iff (x : Fin 3 → ℝ) :
    rasulovField x = 0 ↔
      x = eqM1 ∨ x = eqM2 ∨ x = eqM3 ∨ x = eqM4 ∨ x = eqM5 ∨ x = eqM6 ∨ x = eqM7 ∨ x = eqM8 := by
  constructor
  · intro hx
    have h0 : rasulovField x 0 = 0 := by rw [hx]; rfl
    have h1 : rasulovField x 1 = 0 := by rw [hx]; rfl
    have h2 : rasulovField x 2 = 0 := by rw [hx]; rfl
    rw [rasulovField_zero] at h0
    rw [rasulovField_one] at h1
    rw [rasulovField_two] at h2
    have hsum : ∑ i, x i = 0 ∨ ∑ i, x i = 1 := by
      have hs := sum_rasulovField x
      rw [hx] at hs
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hs
      have hfac : (∑ i, x i) * ((∑ i, x i) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hz | ho
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp ho)
    rw [Fin.sum_univ_three] at hsum
    have hx_vec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx_vec]
    exact eq_of_coord_relations hsum (by linarith) (by linarith) (by linarith)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact rasulovField_equilibria.1
    · exact rasulovField_equilibria.2.1
    · exact rasulovField_equilibria.2.2.1
    · exact rasulovField_equilibria.2.2.2.1
    · exact rasulovField_equilibria.2.2.2.2.1
    · exact rasulovField_equilibria.2.2.2.2.2.1
    · exact rasulovField_equilibria.2.2.2.2.2.2.1
    · exact rasulovField_equilibria.2.2.2.2.2.2.2

/-- On `Dynamics.simplex (Fin 3)`, `eqM2 = (1/3, 1/3, 1/3)` is the unique equilibrium of
`rasulovField`. -/
theorem rasulovField_eq_zero_and_mem_simplex_iff (x : Fin 3 → ℝ) :
    (x ∈ simplex (Fin 3) ∧ rasulovField x = 0) ↔ x = eqM2 := by
  constructor
  · rintro ⟨hx, hzero⟩
    rw [mem_simplex_fin_three] at hx
    rcases (rasulovField_eq_zero_iff x).mp hzero with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; simp at hx
    · rfl
    · exfalso; simp at hx; linarith
    · exfalso; simp at hx; linarith
    · exfalso; simp at hx; linarith
    · exfalso; simp at hx; linarith
    · exfalso; simp at hx; linarith
    · exfalso; simp at hx; linarith
  · rintro rfl
    exact ⟨eqM2_mem_simplex, rasulovField_equilibria.2.1⟩

/-- Fixed points of the induced discrete quadratic stochastic operator `quadraticSimplexOp` on
`Convexity.StdSimplex ℝ (Fin 3)` coincide with equilibria of `rasulovField` on
`Dynamics.simplex (Fin 3)`, and therefore `Convexity.StdSimplex.barycenter` is its unique fixed
point. -/
theorem isFixedPt_quadraticSimplexOp_iff (s : Convexity.StdSimplex ℝ (Fin 3)) :
    IsFixedPt isCubicStochastic_rasulovCubic.quadraticSimplexOp s ↔
      s = Convexity.StdSimplex.barycenter := by
  have hfix :
      IsFixedPt isCubicStochastic_rasulovCubic.quadraticSimplexOp s ↔
        rasulovField ⇑s.weights = 0 := by
    rw [IsFixedPt, ← Convexity.StdSimplex.weights_inj, DFunLike.ext_iff, funext_iff]
    simp only [weights_quadraticSimplexOp_apply, Pi.zero_apply, rasulovField_apply, sub_eq_zero]
  rw [hfix]
  have hs_mem : (⇑s.weights : Fin 3 → ℝ) ∈ simplex (Fin 3) := by
    rw [simplex_fin_three_eq_range_weights]
    exact ⟨s, rfl⟩
  constructor
  · intro hz
    have huniq := (rasulovField_eq_zero_and_mem_simplex_iff ⇑s.weights).mp ⟨hs_mem, hz⟩
    rw [eqM2_eq_weights_barycenter] at huniq
    exact Convexity.StdSimplex.ext (DFunLike.coe_injective huniq)
  · rintro rfl
    rw [← eqM2_eq_weights_barycenter]
    exact rasulovField_equilibria.2.1

/-- Section 4 comparison: restricted to `Dynamics.simplex (Fin 3)`, the equilibrium set of
`rasulovField` is the singleton `{eqM2}`. -/
theorem setOf_mem_simplex_and_rasulovField_eq_zero_eq :
    {x : Fin 3 → ℝ | x ∈ simplex (Fin 3) ∧ rasulovField x = 0} = {eqM2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact rasulovField_eq_zero_and_mem_simplex_iff x

/-- Section 4 comparison: in the full phase space `Fin 3 → ℝ`, the equilibrium set of
`rasulovField` is strictly larger than `{eqM2}` (for instance, `eqM1 = (0, 0, 0)` is also an
equilibrium). -/
theorem setOf_rasulovField_eq_zero_ne_singleton_eqM2 :
    {x : Fin 3 → ℝ | rasulovField x = 0} ≠ {eqM2} := by
  intro h
  have hmem : eqM1 ∈ ({eqM2} : Set (Fin 3 → ℝ)) := by
    rw [← h]
    exact rasulovField_equilibria.1
  rw [Set.mem_singleton_iff] at hmem
  have h0 : eqM1 0 = eqM2 0 := congrFun hmem 0
  norm_num [eqM1_apply, eqM2_apply] at h0

end Equilibria

end Papers.arxiv_2211_06186
