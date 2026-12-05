module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00483.Defs
public import Papers.arxiv_2202_00483.ShearingMaps

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2202_00483.LoewnerChain
import Papers.arxiv_2202_00483.Osgood
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The Bracci--Gumenyuk Counterexample Shearing Maps and Differential Lower Bounds

This module formalizes under standard Lean axioms the explicit counterexample shearing maps,
differential identities, radial operator-norm lower bounds, and higher-dimensional extensions from
the work of Filippo Bracci and Pavel Gumenyuk (`arXiv:2202.00483v1`) establishing that
$A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ is a proper subset of $S_R(\mathbb{B}^n)$ for every
dimension $n \ge 2$.

Specifically, we formalize:
1. The auxiliary holomorphic exponential factor $h(\zeta) = \exp(i / (1 - \zeta)^3)$ and scalar
   shearing profile $g(\zeta) = \zeta^2 h(\zeta)$ on the unit disk $\mathbb{D}$, together with
   their exact complex derivatives, normalization $g(0) = g'(0) = 0$, and unimodularity $|h(r)| = 1$
   along the real radius $r \in (0, 1)$.
2. The two-dimensional counterexample shearing map
   $f(z_1, z_2) = (z_1 + z_2^2 \exp(i / (1 - z_2)^3), z_2)$ in $S_R(\mathbb{B}^2)$, its explicit
   three-term matrix differential decomposition, the radial operator-norm lower bounds
   $\|df(0, r)\| \ge \frac{3r^2}{(1 - r)^4} - (1 + 2r) \ge \frac{2r^2}{(1 - r)^4}$ for
   $r \in (1/2, 1)$, and non-membership $f \notin A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$.
3. Higher-dimensional shearing maps $z \mapsto (z_0 + g(z_1), z_1, \dots, z_{n-1})$ on
   $\mathbb{B}^n$ ($n \ge 2$), their Runge property $f \in S_R(\mathbb{B}^n)$ via multivariate
   polynomial substitution, and the counterexample $f \in S_R(\mathbb{B}^n) \setminus
   (A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n))$ for every $n \ge 2$.

## Main declarations

* `Papers.arxiv_2202_00483.bracciGumenyukAux`,
  `Papers.arxiv_2202_00483.bracciGumenyukScalar`,
  `Papers.arxiv_2202_00483.deriv_bracciGumenyukScalar_of_mem_ball`,
  `Papers.arxiv_2202_00483.norm_bracciGumenyukAux_ofReal`: the scalar counterexample functions
  $h(\zeta) = \exp(i / (1 - \zeta)^3)$ and $g(\zeta) = \zeta^2 h(\zeta)$, derivative formulas,
  normalization at $0$, and unimodularity on $\mathbb{R} \setminus \{1\}$.
* `Papers.arxiv_2202_00483.counterexampleShearingMap`,
  `Papers.arxiv_2202_00483.counterexampleShearingMap_mem_classSR`,
  `Papers.arxiv_2202_00483.differential_counterexampleShearingMap`,
  `Papers.arxiv_2202_00483.norm_differential_counterexampleShearingMap_ge_sub`,
  `Papers.arxiv_2202_00483.norm_differential_counterexampleShearingMap_ge`,
  `Papers.arxiv_2202_00483.counterexampleShearingMap_not_mem_entireCompSet_classA0_classS0`:
  the counterexample map in $S_R(\mathbb{B}^2)$, differential decomposition, operator-norm lower
  bounds on $(1/2, 1)$, and non-membership in $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$.
* `Papers.arxiv_2202_00483.higherShearingFun`,
  `Papers.arxiv_2202_00483.higherShearingMap`,
  `Papers.arxiv_2202_00483.higherShearingMap_mem_classSR`,
  `Papers.arxiv_2202_00483.higherCounterexampleMap`,
  `Papers.arxiv_2202_00483.higherCounterexampleMap_mem_classSR`,
  `Papers.arxiv_2202_00483.higherCounterexampleMap_not_mem_entireCompSet_classA0_classS0`:
  higher-dimensional shearing maps in $S_R(\mathbb{B}^n)$ and non-membership of the higher
  counterexample map in $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ for all $n \ge 2$.

## Source correspondence

* Theorem 1.5 (, `main.tex`, lines 171–176 and 358–414):
  `counterexampleShearingMap`, `counterexampleShearingMap_mem_classSR`,
  `differential_counterexampleShearingMap`, `norm_differential_counterexampleShearingMap_ge_sub`,
  `norm_differential_counterexampleShearingMap_ge`,
  `counterexampleShearingMap_not_mem_entireCompSet_classA0_classS0`,
  `higherShearingFun`, `higherShearingMap`, `higherShearingMap_mem_classSR`,
  `higherCounterexampleMap`, `higherCounterexampleMap_mem_classSR`,
  `higherCounterexampleMap_not_mem_entireCompSet_classA0_classS0`.
* Equation (3.3) (, `main.tex`, lines 385–388):
  `norm_bracciGumenyukAux_ofReal`, `norm_bracciGumenyukAux_of_mem_Ioo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### 1. Scalar Counterexample Profile on the Unit Disk -/

/-- The auxiliary exponential factor $h(\zeta) = \exp(i / (1 - \zeta)^3)$ used to construct the
rapidly growing shearing map on $\mathbb{B}^n$. -/
noncomputable def bracciGumenyukAux (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I / (1 - ζ) ^ 3)

/-- Unapplied definitional identity for `bracciGumenyukAux`. -/
theorem bracciGumenyukAux_def :
    bracciGumenyukAux = fun ζ : ℂ ↦ Complex.exp (Complex.I / (1 - ζ) ^ 3) := by
  rfl

/-- Pointwise evaluation of `bracciGumenyukAux`. -/
@[simp, grind =]
theorem bracciGumenyukAux_apply (ζ : ℂ) :
    bracciGumenyukAux ζ = Complex.exp (Complex.I / (1 - ζ) ^ 3) := by
  rfl

/-- The scalar shearing profile $g(\zeta) = \zeta^2 \exp(i / (1 - \zeta)^3)$ on the unit disk. -/
noncomputable def bracciGumenyukScalar (ζ : ℂ) : ℂ :=
  ζ ^ 2 * bracciGumenyukAux ζ

/-- Unapplied definitional identity for `bracciGumenyukScalar`. -/
theorem bracciGumenyukScalar_def :
    bracciGumenyukScalar = fun ζ : ℂ ↦ ζ ^ 2 * bracciGumenyukAux ζ := by
  rfl

/-- Pointwise evaluation of `bracciGumenyukScalar`. -/
@[simp, grind =]
theorem bracciGumenyukScalar_apply (ζ : ℂ) :
    bracciGumenyukScalar ζ = ζ ^ 2 * bracciGumenyukAux ζ := by
  rfl

private lemma ne_one_of_mem_unitDisk {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : ζ ≠ 1 := by
  rintro rfl
  have hlt : ‖(1 : ℂ)‖ < 1 := mem_ball_zero_iff.mp hζ
  simp at hlt

/-- Complex derivative of `bracciGumenyukAux` at every point $\zeta \neq 1$. -/
theorem hasDerivAt_bracciGumenyukAux {ζ : ℂ} (hζ : ζ ≠ 1) :
    HasDerivAt bracciGumenyukAux (3 * Complex.I * bracciGumenyukAux ζ / (1 - ζ) ^ 4) ζ := by
  have hsub : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ.symm
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) ζ := by
    simpa using (hasDerivAt_id ζ).const_sub (1 : ℂ)
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 3) (-3 * (1 - ζ) ^ 2) ζ := by
    refine (hd_sub.pow 3).congr_deriv ?_
    ring
  have hd_inv : HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ 3)⁻¹) (3 / (1 - ζ) ^ 4) ζ := by
    refine (hd_pow.inv (pow_ne_zero 3 hsub)).congr_deriv ?_
    field_simp [hsub]
  have hd_arg : HasDerivAt (fun w : ℂ ↦ Complex.I / (1 - w) ^ 3)
      (3 * Complex.I / (1 - ζ) ^ 4) ζ := by
    have hfun : (fun w : ℂ ↦ Complex.I / (1 - w) ^ 3) =
        fun w : ℂ ↦ Complex.I * ((1 - w) ^ 3)⁻¹ := by
      ext w
      rw [div_eq_mul_inv]
    rw [hfun]
    refine (hd_inv.const_mul Complex.I).congr_deriv ?_
    ring
  rw [bracciGumenyukAux_def]
  refine hd_arg.cexp.congr_deriv ?_
  dsimp only
  ring

/-- Complex derivative of `bracciGumenyukScalar` at every point $\zeta \neq 1$. -/
theorem hasDerivAt_bracciGumenyukScalar {ζ : ℂ} (hζ : ζ ≠ 1) :
    HasDerivAt bracciGumenyukScalar
      (2 * ζ * bracciGumenyukAux ζ + 3 * Complex.I * ζ ^ 2 * bracciGumenyukAux ζ / (1 - ζ) ^ 4)
      ζ := by
  have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * ζ) ζ := by
    refine (hasDerivAt_pow 2 ζ).congr_deriv ?_
    simp
  rw [bracciGumenyukScalar_def]
  refine (hd_sq.mul (hasDerivAt_bracciGumenyukAux hζ)).congr_deriv ?_
  ring

/-- `bracciGumenyukAux` is complex differentiable on the open unit disk $\mathbb{D}$. -/
theorem differentiableOn_bracciGumenyukAux :
    DifferentiableOn ℂ bracciGumenyukAux (Metric.ball 0 1) :=
  fun _ hζ ↦ (hasDerivAt_bracciGumenyukAux
    (ne_one_of_mem_unitDisk hζ)).differentiableAt.differentiableWithinAt

/-- `bracciGumenyukScalar` is complex differentiable on the open unit disk $\mathbb{D}$. -/
theorem differentiableOn_bracciGumenyukScalar :
    DifferentiableOn ℂ bracciGumenyukScalar (Metric.ball 0 1) :=
  fun _ hζ ↦ (hasDerivAt_bracciGumenyukScalar
    (ne_one_of_mem_unitDisk hζ)).differentiableAt.differentiableWithinAt

/-- `bracciGumenyukScalar` vanishes at the origin. -/
theorem bracciGumenyukScalar_zero : bracciGumenyukScalar 0 = 0 := by
  simp

/-- The complex derivative of `bracciGumenyukScalar` vanishes at the origin. -/
theorem deriv_bracciGumenyukScalar_zero : deriv bracciGumenyukScalar 0 = 0 := by
  rw [(hasDerivAt_bracciGumenyukScalar zero_ne_one).deriv]
  simp

/-- Explicit formula for the complex derivative of `bracciGumenyukScalar` on the open unit disk. -/
theorem deriv_bracciGumenyukScalar_of_mem_ball {ζ : ℂ} (hζ : ζ ∈ Metric.ball 0 1) :
    deriv bracciGumenyukScalar ζ =
      2 * ζ * bracciGumenyukAux ζ + 3 * Complex.I * ζ ^ 2 * bracciGumenyukAux ζ / (1 - ζ) ^ 4 :=
  (hasDerivAt_bracciGumenyukScalar (ne_one_of_mem_unitDisk hζ)).deriv

/-- At every real point $r \neq 1$, `bracciGumenyukAux` has unit modulus. -/
theorem norm_bracciGumenyukAux_ofReal {r : ℝ} (hr : r ≠ 1) :
    ‖bracciGumenyukAux (r : ℂ)‖ = 1 := by
  have hsub_re : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hsub_cx : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast hsub_re
  have harg : Complex.I / (1 - (r : ℂ)) ^ 3 = ((((1 - r) ^ 3)⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hsub_cx]
  rw [bracciGumenyukAux_apply, harg]
  exact Complex.norm_exp_ofReal_mul_I (((1 - r) ^ 3)⁻¹)

/-- Along the open interval $r \in (0, 1)$, `bracciGumenyukAux` has unit modulus $|h(r)| = 1$. -/
theorem norm_bracciGumenyukAux_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖bracciGumenyukAux (r : ℂ)‖ = 1 :=
  norm_bracciGumenyukAux_ofReal hr.2.ne

/-- Lower bound on the modulus of $g'(r)$ along the real radius $r \in (1/2, 1)$. -/
theorem norm_deriv_bracciGumenyukScalar_ge {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    3 * r ^ 2 / (1 - r) ^ 4 - 2 * r ≤ ‖deriv bracciGumenyukScalar (r : ℂ)‖ := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have hr_lt : r < 1 := hr.2
  have h1_r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  rw [deriv_bracciGumenyukScalar_of_mem_ball hr_ball]
  let a : ℂ := 2 * (r : ℂ) * bracciGumenyukAux (r : ℂ)
  let b : ℂ := 3 * Complex.I * (r : ℂ) ^ 2 * bracciGumenyukAux (r : ℂ) / (1 - (r : ℂ)) ^ 4
  have hnorm_h : ‖bracciGumenyukAux (r : ℂ)‖ = 1 := norm_bracciGumenyukAux_ofReal hr_lt.ne
  have hnorm_a : ‖a‖ = 2 * r := by
    dsimp only [a]
    rw [norm_mul, norm_mul, hnorm_h, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  have hnorm_b : ‖b‖ = 3 * r ^ 2 / (1 - r) ^ 4 := by
    dsimp only [b]
    have h1_sub_cx : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_mul, norm_mul, norm_mul, hnorm_h, mul_one, Complex.norm_ofNat,
      Complex.norm_I, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      h1_sub_cx, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1_r.le]
  have htri : ‖b‖ - ‖a‖ ≤ ‖a + b‖ := by
    have h := norm_sub_le (a + b) a
    rw [add_sub_cancel_left] at h
    linarith
  rwa [hnorm_a, hnorm_b] at htri

/-! ### 2. General Obstruction to Membership in $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ -/

private lemma not_mem_entireCompSet_classA0_classS0_of_ray_growth {n : ℕ}
    {f : HolomorphicBallMap n}
    (u : ℝ → EuclideanSpace ℂ (Fin n))
    (hu_norm : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖u r‖ = r)
    (hf_bdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (hu : u r ∈ unitBall n) → ‖f ⟨u r, hu⟩‖ ≤ 2)
    (hf_diff_ge : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      2 * r ^ 2 / (1 - r) ^ 4 ≤ ‖f.differential (u r)‖) :
    f ∉ entireCompSet (classA0 n) (classS0 n) := by
  intro hmem
  obtain ⟨Φ, Ψ, hΦ_A0, -, -, hright, hΨ, hg₀_S0⟩ := mem_entireCompSet_classA0_iff.mp hmem
  let g₀ : HolomorphicBallMap n := HolomorphicBallMap.compEntire Ψ hΨ f
  have hΦ : Differentiable ℂ Φ := hΦ_A0.1.1
  have hf_eq : f = HolomorphicBallMap.compEntire Φ hΦ g₀ := by
    ext z
    simp [g₀, hright (f z)]
  let K : Set (EuclideanSpace ℂ (Fin n)) :=
    Ψ '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 2
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 2).image hΨ.continuous
  have hfdΦ_cont : ContinuousOn (fderiv ℂ Φ) K :=
    (((hΦ.differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ).fderiv).continuousOn).mono (subset_univ K)
  obtain ⟨C₀, hC₀⟩ := hK_cpt.exists_bound_of_continuousOn hfdΦ_cont
  let C : ℝ := max C₀ 1
  have hC_ge_one : 1 ≤ C := le_max_right C₀ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  have hray_ineq : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, r ^ 2 ≤ 2 * C * (1 - r) := by
    intro r hr
    have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1_r : 0 < 1 - r := sub_pos.mpr hr.2
    have hu_mem : u r ∈ unitBall n := by
      rw [mem_unitBall_iff, hu_norm r hr01]
      exact hr.2
    let zr : unitBall n := ⟨u r, hu_mem⟩
    have hg₀_mem_K : g₀ zr ∈ K :=
      ⟨f zr, mem_closedBall_zero_iff.mpr (hf_bdd r hr01 hu_mem),
        (HolomorphicBallMap.compEntire_apply Ψ hΨ f zr).symm⟩
    have hfdΦ_le : ‖fderiv ℂ Φ (g₀ zr)‖ ≤ C :=
      (hC₀ (g₀ zr) hg₀_mem_K).trans (le_max_left C₀ 1)
    have hchain : f.differential (u r) =
        (fderiv ℂ Φ (g₀ zr)).comp (g₀.differential (u r)) := by
      conv_lhs => rw [hf_eq]
      exact HolomorphicBallMap.differential_compEntire Φ hΦ g₀ hu_mem
    have hdf_upper : ‖f.differential (u r)‖ ≤ C * ‖g₀.differential (u r)‖ := by
      rw [hchain]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hfdΦ_le (norm_nonneg _))
    have hdg₀_upper : ‖g₀.differential (u r)‖ ≤ 4 / (1 - r) ^ 3 := by
      have hS0 := norm_differential_le_of_mem_classS0 hg₀_S0 hr01 zr
        (by rw [hu_norm r hr01])
      have hsqrt_le : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr.2.le
      have hnum_le : (1 + Real.sqrt r) ^ 2 ≤ 4 := by
        nlinarith [Real.sqrt_nonneg r]
      exact hS0.trans (div_le_div_of_nonneg_right hnum_le (by positivity))
    have hcomb : 2 * r ^ 2 / (1 - r) ^ 4 ≤ C * (4 / (1 - r) ^ 3) :=
      (hf_diff_ge r hr).trans (hdf_upper.trans (mul_le_mul_of_nonneg_left hdg₀_upper hC_pos.le))
    have hpow4 : 0 < (1 - r) ^ 4 := pow_pos h1_r 4
    have hmul := (div_le_iff₀ hpow4).mp hcomb
    have hrhs : C * (4 / (1 - r) ^ 3) * (1 - r) ^ 4 = 4 * C * (1 - r) := by
      field_simp [h1_r.ne']
    rw [hrhs] at hmul
    linarith
  let r₀ : ℝ := max (3 / 4 : ℝ) (1 - 1 / (16 * C))
  have hr₀_ge_three_quarters : (3 / 4 : ℝ) ≤ r₀ := le_max_left _ _
  have hr₀_ge_sub : 1 - 1 / (16 * C) ≤ r₀ := le_max_right _ _
  have h16C_pos : 0 < 16 * C := by positivity
  have hr₀_mem : r₀ ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨by linarith, max_lt (by norm_num) ?_⟩
    have hinv_pos : 0 < 1 / (16 * C) := div_pos one_pos h16C_pos
    linarith
  have hbound := hray_ineq r₀ hr₀_mem
  have hsq_ge : (9 / 16 : ℝ) ≤ r₀ ^ 2 := by nlinarith
  have hrhs_le : 2 * C * (1 - r₀) ≤ 1 / 8 := by
    have h1_r₀ : 1 - r₀ ≤ 1 / (16 * C) := by linarith
    calc 2 * C * (1 - r₀)
        ≤ 2 * C * (1 / (16 * C)) := mul_le_mul_of_nonneg_left h1_r₀ (by positivity)
      _ = 1 / 8 := by field_simp [hC_pos.ne']; norm_num
  linarith

/-! ### 3. Two-Dimensional Counterexample Shearing Map -/

/-- The Bracci--Gumenyuk counterexample shearing map
$f(z_1, z_2) = (z_1 + z_2^2 \exp(i / (1 - z_2)^3), z_2)$ on the two-dimensional Euclidean unit
ball $\mathbb{B}^2$. -/
noncomputable def counterexampleShearingMap : HolomorphicBallMap 2 :=
  shearingMap bracciGumenyukScalar differentiableOn_bracciGumenyukScalar

/-- Definitional identity for `counterexampleShearingMap`. -/
theorem counterexampleShearingMap_def :
    counterexampleShearingMap =
      shearingMap bracciGumenyukScalar differentiableOn_bracciGumenyukScalar := by
  rfl

/-- Pointwise evaluation of `counterexampleShearingMap` on `unitBall 2`. -/
@[simp, grind =]
theorem counterexampleShearingMap_apply (z : unitBall 2) :
    counterexampleShearingMap z = shearingFun bracciGumenyukScalar z.1 := by
  rw [counterexampleShearingMap_def, shearingMap_apply]

/-- `counterexampleShearingMap` belongs to $S_R(\mathbb{B}^2)$ (its image is a Runge domain in
$\mathbb{C}^2$). -/
theorem counterexampleShearingMap_mem_classSR :
    counterexampleShearingMap ∈ classSR 2 := by
  rw [counterexampleShearingMap_def]
  exact shearingMap_mem_classSR differentiableOn_bracciGumenyukScalar
    bracciGumenyukScalar_zero deriv_bracciGumenyukScalar_zero

/-- `counterexampleShearingMap` belongs to $S(\mathbb{B}^2)$. -/
theorem counterexampleShearingMap_mem_classS :
    counterexampleShearingMap ∈ classS 2 :=
  classSR_subset_classS 2 counterexampleShearingMap_mem_classSR

/-- Explicit three-term decomposition of the complex Fréchet differential $df(z)$ of
`counterexampleShearingMap` at every $z \in \mathbb{B}^2$. -/
theorem differential_counterexampleShearingMap {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBall 2) :
    counterexampleShearingMap.differential z =
      ((1 - z 1) ^ 4)⁻¹ •
          ((3 * Complex.I * z 1 ^ 2 * bracciGumenyukAux (z 1)) • proj2One).smulRight
            (EuclideanSpace.single 0 1) +
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
        ((2 * z 1 * bracciGumenyukAux (z 1)) • proj2One).smulRight
          (EuclideanSpace.single 0 1) := by
  have hz1 : z 1 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact (PiLp.norm_apply_le z 1).trans_lt (mem_unitBall_iff.mp hz)
  rw [counterexampleShearingMap_def,
    differential_shearingMap differentiableOn_bracciGumenyukScalar hz,
    deriv_bracciGumenyukScalar_of_mem_ball hz1]
  ext v i
  fin_cases i <;> simp [EuclideanSpace.single, div_eq_mul_inv]; ring

/-- For every $r \in (0, 1)$, the radial point $(0, r)$ lies in `unitBall 2`. -/
theorem pair2_zero_ofReal_mem_unitBall {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    pair2 0 (r : ℂ) ∈ unitBall 2 := by
  rw [pair2_mem_unitBall_iff, norm_zero, zero_pow two_ne_zero, zero_add, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le]
  nlinarith [hr.1, hr.2]

private lemma norm_pair2_zero_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ‖pair2 0 (r : ℂ)‖ = r := by
  have hsq : ‖pair2 0 (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [norm_pair2_sq, norm_zero, zero_pow two_ne_zero, zero_add, Complex.norm_real,
      Real.norm_of_nonneg hr]
  nlinarith [norm_nonneg (pair2 0 (r : ℂ))]

/-- Radial operator-norm lower bound
$\|df(0, r)\| \ge \frac{3r^2}{(1 - r)^4} - (1 + 2r)$ for `counterexampleShearingMap` along
$r \in (1/2, 1)$. -/
theorem norm_differential_counterexampleShearingMap_ge_sub {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    3 * r ^ 2 / (1 - r) ^ 4 - (1 + 2 * r) ≤
      ‖counterexampleShearingMap.differential (pair2 0 (r : ℂ))‖ := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hz_mem : pair2 0 (r : ℂ) ∈ unitBall 2 := pair2_zero_ofReal_mem_unitBall hr01
  let L := counterexampleShearingMap.differential (pair2 0 (r : ℂ))
  let e₁ : EuclideanSpace ℂ (Fin 2) := pair2 0 1
  have he₁_norm : ‖e₁‖ = 1 := by
    simpa [e₁] using norm_pair2_zero_ofReal zero_le_one
  have hLe₁_zero : (L e₁) 0 = deriv bracciGumenyukScalar (r : ℂ) := by
    dsimp only [L]
    rw [counterexampleShearingMap_def,
      differential_shearingMap differentiableOn_bracciGumenyukScalar hz_mem]
    simp [e₁, EuclideanSpace.single]
  have hnorm_deriv_le : ‖deriv bracciGumenyukScalar (r : ℂ)‖ ≤ ‖L‖ := by
    calc ‖deriv bracciGumenyukScalar (r : ℂ)‖
        = ‖(L e₁) 0‖ := by rw [hLe₁_zero]
      _ ≤ ‖L e₁‖ := PiLp.norm_apply_le (L e₁) 0
      _ ≤ ‖L‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm L e₁
      _ = ‖L‖ := by rw [he₁_norm, mul_one]
  linarith [norm_deriv_bracciGumenyukScalar_ge hr]

/-- Simplified radial operator-norm lower bound $\|df(0, r)\| \ge \frac{2r^2}{(1 - r)^4}$ for
`counterexampleShearingMap` along $r \in (1/2, 1)$. -/
theorem norm_differential_counterexampleShearingMap_ge {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    2 * r ^ 2 / (1 - r) ^ 4 ≤
      ‖counterexampleShearingMap.differential (pair2 0 (r : ℂ))‖ := by
  have h1_r : 0 < 1 - r := sub_pos.mpr hr.2
  have hpow4_pos : 0 < (1 - r) ^ 4 := pow_pos h1_r 4
  have hpow4_lt : (1 - r) ^ 4 < (1 / 2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith [hr.1]) h1_r.le (by norm_num)
  have hprod_lt : (1 + 2 * r) * (1 - r) ^ 4 ≤ r ^ 2 := by
    have h1_2r : 0 < 1 + 2 * r := by linarith [hr.1]
    have hlt1 : (1 + 2 * r) * (1 - r) ^ 4 < 3 * (1 / 16 : ℝ) := by nlinarith [hr.2]
    have hsq_gt : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
    linarith
  have hdiv_ge : 1 + 2 * r ≤ r ^ 2 / (1 - r) ^ 4 := (le_div_iff₀ hpow4_pos).mpr hprod_lt
  have hstep : 2 * r ^ 2 / (1 - r) ^ 4 ≤ 3 * r ^ 2 / (1 - r) ^ 4 - (1 + 2 * r) := by
    have hdiff : 3 * r ^ 2 / (1 - r) ^ 4 - 2 * r ^ 2 / (1 - r) ^ 4 = r ^ 2 / (1 - r) ^ 4 := by
      ring
    linarith
  exact hstep.trans (norm_differential_counterexampleShearingMap_ge_sub hr)

/-- `counterexampleShearingMap` does not belong to $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$. -/
theorem counterexampleShearingMap_not_mem_entireCompSet_classA0_classS0 :
    counterexampleShearingMap ∉ entireCompSet (classA0 2) (classS0 2) := by
  refine not_mem_entireCompSet_classA0_classS0_of_ray_growth
    (fun r ↦ pair2 0 (r : ℂ))
    (fun r hr ↦ norm_pair2_zero_ofReal hr.1.le)
    (fun r hr hu ↦ ?_)
    (fun r hr ↦ norm_differential_counterexampleShearingMap_ge hr)
  rw [counterexampleShearingMap_apply, shearingFun_pair2, zero_add]
  have hnorm_g : ‖bracciGumenyukScalar (r : ℂ)‖ ≤ 1 := by
    rw [bracciGumenyukScalar_apply, norm_mul, norm_bracciGumenyukAux_of_mem_Ioo hr, mul_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2]
  have hsq : ‖pair2 (bracciGumenyukScalar (r : ℂ)) (r : ℂ)‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_pair2_sq, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [norm_nonneg (bracciGumenyukScalar (r : ℂ)), hr.1, hr.2]
  nlinarith [norm_nonneg (pair2 (bracciGumenyukScalar (r : ℂ)) (r : ℂ))]

/-- $S_R(\mathbb{B}^2)$ is not contained in $A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2)$. -/
theorem not_classSR_subset_entireCompSet_classA0_classS0_two :
    ¬ classSR 2 ⊆ entireCompSet (classA0 2) (classS0 2) :=
  fun hsub ↦ counterexampleShearingMap_not_mem_entireCompSet_classA0_classS0
    (hsub counterexampleShearingMap_mem_classSR)

/-! ### 4. Higher-Dimensional Shearing Maps and Counterexample ($n \ge 2$) -/

/-- Ambient higher-dimensional shearing map
$z \mapsto (z_0 + g(z_1), z_1, \dots, z_{n-1})$ on `EuclideanSpace ℂ (Fin n)` for $n \ge 2$. -/
noncomputable def higherShearingFun {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  z + g (z ⟨1, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)

/-- Unapplied definitional identity for `higherShearingFun`. -/
theorem higherShearingFun_def {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ) :
    higherShearingFun hn g =
      fun z : EuclideanSpace ℂ (Fin n) ↦
        z + g (z ⟨1, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) := by
  rfl

/-- Pointwise vector expansion of `higherShearingFun`. -/
theorem higherShearingFun_apply {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn g z =
      z + g (z ⟨1, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) := by
  rfl

/-- Zeroth coordinate of `higherShearingFun hn g z`. -/
@[simp, grind =]
theorem higherShearingFun_apply_zero {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn g z ⟨0, by omega⟩ = z ⟨0, by omega⟩ + g (z ⟨1, by omega⟩) := by
  simp [higherShearingFun_apply, EuclideanSpace.single]

/-- Coordinate `i` (`i ≠ 0`) of `higherShearingFun hn g z` is unchanged. -/
theorem higherShearingFun_apply_of_ne_zero {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    higherShearingFun hn g z i = z i := by
  simp [higherShearingFun_apply, EuclideanSpace.single, hi]

/-- First coordinate of `higherShearingFun hn g z`. -/
@[simp, grind =]
theorem higherShearingFun_apply_one {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn g z ⟨1, by omega⟩ = z ⟨1, by omega⟩ :=
  higherShearingFun_apply_of_ne_zero hn g z (Fin.ne_of_val_ne (by simp))

/-- Composition of two higher-dimensional ambient shearing maps adds their shearing functions. -/
theorem higherShearingFun_comp_apply {n : ℕ} (hn : 2 ≤ n) (g₁ g₂ : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn g₁ (higherShearingFun hn g₂ z) = higherShearingFun hn (g₂ + g₁) z := by
  ext i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    simp [add_assoc]
  · rw [higherShearingFun_apply_of_ne_zero hn g₁ _ hi,
      higherShearingFun_apply_of_ne_zero hn g₂ z hi,
      higherShearingFun_apply_of_ne_zero hn (g₂ + g₁) z hi]

/-- `higherShearingFun hn (-g)` is a left inverse to `higherShearingFun hn g`. -/
@[simp]
theorem higherShearingFun_neg_apply_higherShearingFun {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn (-g) (higherShearingFun hn g z) = z := by
  rw [higherShearingFun_comp_apply, add_neg_cancel]
  simp [higherShearingFun_apply]

/-- `higherShearingFun hn (-g)` is a right inverse to `higherShearingFun hn g`. -/
@[simp]
theorem higherShearingFun_apply_higherShearingFun_neg {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    higherShearingFun hn g (higherShearingFun hn (-g) z) = z := by
  rw [higherShearingFun_comp_apply, neg_add_cancel]
  simp [higherShearingFun_apply]

/-- Every ambient higher-dimensional shearing map is bijective on `EuclideanSpace ℂ (Fin n)`. -/
theorem bijective_higherShearingFun {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ) :
    Function.Bijective (higherShearingFun hn g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨higherShearingFun hn (-g),
      higherShearingFun_neg_apply_higherShearingFun hn g,
      higherShearingFun_apply_higherShearingFun_neg hn g⟩

/-- Every ambient higher-dimensional shearing map is injective on `EuclideanSpace ℂ (Fin n)`. -/
theorem injective_higherShearingFun {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ) :
    Function.Injective (higherShearingFun hn g) :=
  (bijective_higherShearingFun hn g).injective

/-- Complex Fréchet derivative of `higherShearingFun hn g` at `z` when `g` has complex derivative
`d` at `z ⟨1, _⟩`. -/
theorem hasFDerivAt_higherShearingFun {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ} {d : ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : HasDerivAt g d (z ⟨1, by omega⟩)) :
    HasFDerivAt (higherShearingFun hn g)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) +
        (d • EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).smulRight
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ))) z := by
  let p₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)
  have hg_proj : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ g (w ⟨1, by omega⟩))
      (d • p₁) z := by
    have hcomp := hg.hasFDerivAt.comp z p₁.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [p₁, smul_eq_mul, mul_comm]
  rw [higherShearingFun_def]
  exact (hasFDerivAt_id z).add
    (hg_proj.smul_const (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)))

/-- `higherShearingFun hn g` is complex differentiable at `z` whenever `g` is complex
differentiable at `z ⟨1, _⟩`. -/
theorem differentiableAt_higherShearingFun {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : DifferentiableAt ℂ g (z ⟨1, by omega⟩)) :
    DifferentiableAt ℂ (higherShearingFun hn g) z :=
  (hasFDerivAt_higherShearingFun hn hg.hasDerivAt).differentiableAt

private lemma coord_mem_unitDisk_of_mem_unitBall {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ unitBall n) (i : Fin n) : z i ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (PiLp.norm_apply_le z i).trans_lt (mem_unitBall_iff.mp hz)

/-- If `g` is complex differentiable on the unit disk $\mathbb{D}$, then `higherShearingFun hn g`
is complex differentiable on `unitBall n`. -/
theorem differentiableOn_higherShearingFun {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (higherShearingFun hn g) (unitBall n) := by
  intro z hz
  have hz1 : z ⟨1, by omega⟩ ∈ Metric.ball (0 : ℂ) 1 :=
    coord_mem_unitDisk_of_mem_unitBall hz ⟨1, by omega⟩
  exact (differentiableAt_higherShearingFun hn
    (hg.differentiableAt (isOpen_ball.mem_nhds hz1))).differentiableWithinAt

/-- Bundled higher-dimensional holomorphic shearing map in $H(\mathbb{B}^n)$ ($n \ge 2$) associated
with a holomorphic function $g : \mathbb{D} \to \mathbb{C}$. -/
noncomputable def higherShearingMap {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) : HolomorphicBallMap n :=
  HolomorphicBallMap.ofDifferentiableOn (higherShearingFun hn g)
    (differentiableOn_higherShearingFun hn hg)

/-- Definitional identity for `higherShearingMap`. -/
theorem higherShearingMap_def {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    higherShearingMap hn g hg =
      HolomorphicBallMap.ofDifferentiableOn (higherShearingFun hn g)
        (differentiableOn_higherShearingFun hn hg) := by
  rfl

/-- Pointwise evaluation of `higherShearingMap hn g hg` on `unitBall n`. -/
@[simp, grind =]
theorem higherShearingMap_apply {n : ℕ} (hn : 2 ≤ n) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (z : unitBall n) :
    higherShearingMap hn g hg z = higherShearingFun hn g z.1 := by
  rw [higherShearingMap_def, HolomorphicBallMap.ofDifferentiableOn_apply]

/-- Complex Fréchet differential of `higherShearingMap hn g hg` at every $z \in \mathbb{B}^n$. -/
@[simp]
theorem differential_higherShearingMap {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (higherShearingMap hn g hg).differential z =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) +
        (deriv g (z ⟨1, by omega⟩) • EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).smulRight
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)) := by
  rw [higherShearingMap_def, HolomorphicBallMap.differential_ofDifferentiableOn _ hz]
  have hz1 : z ⟨1, by omega⟩ ∈ Metric.ball (0 : ℂ) 1 :=
    coord_mem_unitDisk_of_mem_unitBall hz ⟨1, by omega⟩
  exact (hasFDerivAt_higherShearingFun hn
    (hg.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt).fderiv

/-- Every bundled higher-dimensional shearing map is injective on `unitBall n`. -/
theorem injective_higherShearingMap {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    Function.Injective (higherShearingMap hn g hg) := by
  intro z w hzw
  rw [higherShearingMap_apply, higherShearingMap_apply] at hzw
  exact Subtype.ext (injective_higherShearingFun hn g hzw)

/-- The image `Set.range (higherShearingMap hn g hg)` is an open subset of $\mathbb{C}^n$. -/
theorem isOpen_range_higherShearingMap {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    IsOpen (Set.range (higherShearingMap hn g hg)) := by
  rw [HolomorphicBallMap.range_eq_image_extend]
  exact isOpen_image_of_injOn (isOpen_unitBall n)
    (higherShearingMap hn g hg).differentiableOn_extend'
    ((HolomorphicBallMap.injOn_extend_iff_injective _).mpr (injective_higherShearingMap hn hg))

/-- Whenever $g(0) = 0$ and $g'(0) = 0$, `higherShearingMap hn g hg` belongs to
$S(\mathbb{B}^n)$. -/
theorem higherShearingMap_mem_classS {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    higherShearingMap hn g hg ∈ classS n := by
  rw [mem_classS_iff, isNormalized_iff]
  refine ⟨injective_higherShearingMap hn hg, ?_, ?_⟩
  · simp [higherShearingFun_apply, hg0]
  · rw [differential_higherShearingMap hn hg (zero_mem_unitBall n)]
    ext v i
    simp [hgd0]

private lemma continuous_mvPolynomial_eval_sub_fin {n : ℕ} (i₀ : Fin n)
    (Q : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : (Fin n → ℂ) × ℂ ↦
      MvPolynomial.eval (fun i : Fin n ↦ if i = i₀ then x.1 i₀ - x.2 else x.1 i) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]
      exact ((continuous_apply i₀).comp continuous_fst).sub continuous_snd
    · simp only [hi, ↓reduceIte]
      exact (continuous_apply i).comp continuous_fst

private lemma exists_univariate_mvPolynomial_approx_fin {n : ℕ} (i₁ : Fin n)
    {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin n) ℂ,
      ∀ w : EuclideanSpace ℂ (Fin n), w i₁ ∈ Metric.closedBall 0 r →
        ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w i₁)‖ < ε := by
  let proj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
  have hmaps : MapsTo proj0 (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)
      (Metric.ball (0 : ℂ) 1) := fun v hv ↦ by
    rw [mem_ball_zero_iff] at hv ⊢
    exact (PiLp.norm_apply_le v 0).trans_lt hv
  have hg1 : DifferentiableOn ℂ (g ∘ proj0) (Metric.ball 0 1) :=
    hg.comp proj0.differentiable.differentiableOn hmaps
  obtain ⟨P₁, hP₁⟩ := exists_mvPolynomial_approx_on_closedBall hr hr1 hg1 hε
  refine ⟨MvPolynomial.rename (fun _ : Fin 1 ↦ i₁) P₁, fun w hw1 ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ w i₁)
  have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 1)) r := by
    rw [mem_closedBall_zero_iff]
    have hnorm_sq : ‖v‖ ^ 2 = ‖w i₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v]
    have hv_norm : ‖v‖ = ‖w i₁‖ := by
      nlinarith [norm_nonneg v, norm_nonneg (w i₁)]
    rw [hv_norm]
    exact mem_closedBall_zero_iff.mp hw1
  have happrox := hP₁ v hv_mem
  have heval : MvPolynomial.eval (WithLp.ofLp w) (MvPolynomial.rename (fun _ : Fin 1 ↦ i₁) P₁) =
      MvPolynomial.eval (WithLp.ofLp v) P₁ := by
    rw [MvPolynomial.eval_rename]
    rfl
  simpa [heval, proj0, v] using happrox

/-- Every normalized higher-dimensional shearing map on $\mathbb{B}^n$ ($n \ge 2$) maps
$\mathbb{B}^n$ onto a Runge domain, i.e., `higherShearingMap hn g hg ∈ classSR n`. -/
theorem higherShearingMap_mem_classSR {n : ℕ} (hn : 2 ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    higherShearingMap hn g hg ∈ classSR n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let f := higherShearingMap hn g hg
  have hfS : f ∈ classS n := higherShearingMap_mem_classS hn hg hg0 hgd0
  rw [mem_classSR_iff]
  refine ⟨hfS, ?_⟩
  rw [isRungeDomain_iff]
  have hconn : IsPreconnected (Set.range f) := by
    rw [HolomorphicBallMap.range_eq_image_extend]
    exact (isPreconnected_unitBall n).image f.extend f.differentiableOn_extend'.continuousOn
  refine ⟨isOpen_range_higherShearingMap hn hg, ⟨0, (mem_classS_iff.mp hfS).2.zero_mem_range⟩,
    hconn, ?_⟩
  intro h hh K hK_sub hK ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ hz ↦ hz.elim⟩
  have hmaps_i₁ : MapsTo (EuclideanSpace.proj i₁) (Set.range f) (Metric.ball (0 : ℂ) 1) := by
    rintro _ ⟨z, rfl⟩
    change (higherShearingMap hn g hg z) i₁ ∈ Metric.ball (0 : ℂ) 1
    rw [higherShearingMap_apply, higherShearingFun_apply_one]
    exact coord_mem_unitDisk_of_mem_unitBall z.2 i₁
  have hinv_cont : ContinuousOn (higherShearingFun hn (-g)) (Set.range f) := by
    intro w hw
    have hw1 : w i₁ ∈ Metric.ball (0 : ℂ) 1 := hmaps_i₁ hw
    have hdiff_at : DifferentiableAt ℂ (higherShearingFun hn (-g)) w :=
      differentiableAt_higherShearingFun hn (hg.neg.differentiableAt (isOpen_ball.mem_nhds hw1))
    exact hdiff_at.continuousAt.continuousWithinAt
  have hinv_maps : MapsTo (higherShearingFun hn (-g)) (Set.range f) (unitBall n) := by
    rintro _ ⟨z, rfl⟩
    rw [higherShearingMap_apply, higherShearingFun_neg_apply_higherShearingFun]
    exact z.2
  have hK'_cpt : IsCompact (higherShearingFun hn (-g) '' K) :=
    hK.image_of_continuousOn (hinv_cont.mono hK_sub)
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    hK'_cpt.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
  have hz_max_lt : ‖z_max‖ < 1 :=
    mem_unitBall_iff.mp ((hinv_maps.mono_left hK_sub).image_subset hz_max_mem)
  let r : ℝ := (‖z_max‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hK_inv_cb : ∀ w ∈ K, higherShearingFun hn (-g) w ∈ Metric.closedBall 0 r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hle : ‖higherShearingFun hn (-g) w‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max _ ⟨w, hw, rfl⟩
    dsimp [r]; linarith
  have hK_i₁_cb : ∀ w ∈ K, w i₁ ∈ Metric.closedBall (0 : ℂ) r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖w i₁‖ = ‖(higherShearingFun hn (-g) w) i₁‖ := by
      rw [higherShearingFun_apply_one]
    rw [h1]
    exact (PiLp.norm_apply_le (higherShearingFun hn (-g) w) i₁).trans
      (mem_closedBall_zero_iff.mp (hK_inv_cb w hw))
  have hcomp_maps : MapsTo (higherShearingFun hn g) (Metric.ball 0 1) (Set.range f) :=
    fun z hz ↦ ⟨⟨z, hz⟩, higherShearingMap_apply hn g hg ⟨z, hz⟩⟩
  have hcomp_diff : DifferentiableOn ℂ (h ∘ higherShearingFun hn g) (Metric.ball 0 1) :=
    hh.comp (differentiableOn_higherShearingFun hn hg) hcomp_maps
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_approx_on_closedBall hr_pos hr_lt_one hcomp_diff
    (half_pos hε)
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball hr_lt_one))
  let B : ℝ := max (max R_K r) (max M_g 0) + 1
  let box : Set ((Fin n → ℂ) × ℂ) :=
    (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) B) ×ˢ Metric.closedBall (0 : ℂ) B
  have hbox_cpt : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) B).prod
      (isCompact_closedBall (0 : ℂ) B)
  have huc : UniformContinuousOn
      (fun x : (Fin n → ℂ) × ℂ ↦
        MvPolynomial.eval (fun i : Fin n ↦ if i = i₀ then x.1 i₀ - x.2 else x.1 i) Q) box :=
    hbox_cpt.uniformContinuousOn_of_continuous
      (continuous_mvPolynomial_eval_sub_fin i₀ Q).continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨q, hq⟩ :=
    exists_univariate_mvPolynomial_approx_fin i₁ hr_pos hr_lt_one hg (lt_min hδ one_pos)
  let sub_vars : Fin n → MvPolynomial (Fin n) ℂ :=
    fun i ↦ if i = i₀ then MvPolynomial.X i₀ - q else MvPolynomial.X i
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C sub_vars Q, fun w hw ↦ ?_⟩
  have heval_P :
      MvPolynomial.eval (WithLp.ofLp w) (MvPolynomial.eval₂ MvPolynomial.C sub_vars Q) =
        MvPolynomial.eval
          (fun i : Fin n ↦
            if i = i₀ then w i₀ - MvPolynomial.eval (WithLp.ofLp w) q else w i) Q := by
    rw [MvPolynomial.eval_eval₂]
    have hring : (MvPolynomial.eval (WithLp.ofLp w)).comp MvPolynomial.C = RingHom.id ℂ := by
      ext c; simp
    have hsub_eq : (fun s : Fin n ↦ MvPolynomial.eval (WithLp.ofLp w) (sub_vars s)) =
        fun i : Fin n ↦ if i = i₀ then w i₀ - MvPolynomial.eval (WithLp.ofLp w) q else w i := by
      ext i
      by_cases hi : i = i₀ <;> simp [sub_vars, hi]
    rw [hring, hsub_eq, MvPolynomial.eval₂_id]
  have hw_pi_B : WithLp.ofLp w ∈ Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) B := by
    intro i _
    rw [mem_closedBall_zero_iff]
    have hw_R : ‖w‖ ≤ R_K := mem_closedBall_zero_iff.mp (hR_K hw)
    have hle : ‖w i‖ ≤ R_K := (PiLp.norm_apply_le w i).trans hw_R
    have hR_le : R_K ≤ max (max R_K r) (max M_g 0) :=
      (le_max_left R_K r).trans (le_max_left _ _)
    dsimp [B]
    change ‖w i‖ ≤ _
    linarith
  have hgw1_le : ‖g (w i₁)‖ ≤ max M_g 0 :=
    (hM_g (w i₁) (hK_i₁_cb w hw)).trans (le_max_left M_g 0)
  have hgw1_B : g (w i₁) ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hM_le : max M_g 0 ≤ max (max R_K r) (max M_g 0) := le_max_right _ _
    dsimp [B]; linarith
  have hqw_diff : ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w i₁)‖ < min δ 1 :=
    hq w (hK_i₁_cb w hw)
  have hqw_B : MvPolynomial.eval (WithLp.ofLp w) q ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hlt1 : ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w i₁)‖ < 1 :=
      hqw_diff.trans_le (min_le_right _ _)
    have htri : ‖MvPolynomial.eval (WithLp.ofLp w) q‖ ≤ ‖g (w i₁)‖ + 1 := by
      linarith [norm_sub_norm_le (MvPolynomial.eval (WithLp.ofLp w) q) (g (w i₁))]
    have hM_le : max M_g 0 ≤ max (max R_K r) (max M_g 0) := le_max_right _ _
    dsimp [B]; linarith
  let v_poly : Fin n → ℂ :=
    fun i ↦ if i = i₀ then w i₀ - MvPolynomial.eval (WithLp.ofLp w) q else w i
  let v_true : Fin n → ℂ :=
    fun i ↦ if i = i₀ then w i₀ - g (w i₁) else w i
  have hdist_Q : ‖MvPolynomial.eval v_poly Q - MvPolynomial.eval v_true Q‖ < ε / 2 := by
    have hd := hδ_uc (WithLp.ofLp w, g (w i₁)) ⟨hw_pi_B, hgw1_B⟩
      (WithLp.ofLp w, MvPolynomial.eval (WithLp.ofLp w) q) ⟨hw_pi_B, hqw_B⟩ ?_
    · simpa [v_poly, v_true, dist_eq_norm, norm_sub_rev] using hd
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
      exact hqw_diff.trans_le (min_le_left _ _)
  have hQ_gw : ‖MvPolynomial.eval v_true Q - h w‖ < ε / 2 := by
    have hz_approx := hQ (higherShearingFun hn (-g) w) (hK_inv_cb w hw)
    have hfun_eq : (h ∘ higherShearingFun hn g) (higherShearingFun hn (-g) w) = h w := by
      simp [Function.comp_apply]
    have hvec_eq : WithLp.ofLp (higherShearingFun hn (-g) w) = v_true := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        change higherShearingFun hn (-g) w ⟨0, by omega⟩ = v_true i₀
        rw [higherShearingFun_apply_zero]
        simp [v_true, i₀, i₁, sub_eq_add_neg]
      · change (higherShearingFun hn (-g) w) i = _
        rw [higherShearingFun_apply_of_ne_zero hn (-g) w hi]
        simp [v_true, hi]
    rwa [hfun_eq, hvec_eq] at hz_approx
  rw [heval_P]
  change ‖MvPolynomial.eval v_poly Q - h w‖ < ε
  calc ‖MvPolynomial.eval v_poly Q - h w‖
      = ‖(MvPolynomial.eval v_poly Q - MvPolynomial.eval v_true Q) +
          (MvPolynomial.eval v_true Q - h w)‖ := by congr 1; abel
    _ ≤ ‖MvPolynomial.eval v_poly Q - MvPolynomial.eval v_true Q‖ +
          ‖MvPolynomial.eval v_true Q - h w‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_Q hQ_gw
    _ = ε := add_halves ε

/-- The higher-dimensional Bracci--Gumenyuk counterexample shearing map
$z \mapsto (z_0 + z_1^2 \exp(i / (1 - z_1)^3), z_1, \dots, z_{n-1})$ on $\mathbb{B}^n$ ($n \ge 2$).
-/
noncomputable def higherCounterexampleMap {n : ℕ} (hn : 2 ≤ n) : HolomorphicBallMap n :=
  higherShearingMap hn bracciGumenyukScalar differentiableOn_bracciGumenyukScalar

/-- Definitional identity for `higherCounterexampleMap`. -/
theorem higherCounterexampleMap_def {n : ℕ} (hn : 2 ≤ n) :
    higherCounterexampleMap hn =
      higherShearingMap hn bracciGumenyukScalar differentiableOn_bracciGumenyukScalar := by
  rfl

/-- Pointwise evaluation of `higherCounterexampleMap hn` on `unitBall n`. -/
@[simp, grind =]
theorem higherCounterexampleMap_apply {n : ℕ} (hn : 2 ≤ n) (z : unitBall n) :
    higherCounterexampleMap hn z = higherShearingFun hn bracciGumenyukScalar z.1 := by
  rw [higherCounterexampleMap_def, higherShearingMap_apply]

/-- For every $n \ge 2$, `higherCounterexampleMap hn` belongs to $S_R(\mathbb{B}^n)$. -/
theorem higherCounterexampleMap_mem_classSR {n : ℕ} (hn : 2 ≤ n) :
    higherCounterexampleMap hn ∈ classSR n := by
  rw [higherCounterexampleMap_def]
  exact higherShearingMap_mem_classSR hn differentiableOn_bracciGumenyukScalar
    bracciGumenyukScalar_zero deriv_bracciGumenyukScalar_zero

/-- For every $n \ge 2$, `higherCounterexampleMap hn` belongs to $S(\mathbb{B}^n)$. -/
theorem higherCounterexampleMap_mem_classS {n : ℕ} (hn : 2 ≤ n) :
    higherCounterexampleMap hn ∈ classS n :=
  classSR_subset_classS n (higherCounterexampleMap_mem_classSR hn)

/-- Radial operator-norm lower bound along $r e_1$ for `higherCounterexampleMap hn` ($n \ge 2$,
$r \in (1/2, 1)$). -/
theorem norm_differential_higherCounterexampleMap_ge {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    2 * r ^ 2 / (1 - r) ^ 4 ≤
      ‖(higherCounterexampleMap hn).differential
          ((r : ℂ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℂ))‖ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₁ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₁ (1 : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hr_pos : 0 < r := by linarith [hr.1]
  have hz_mem : (r : ℂ) • e₁ ∈ unitBall n := by
    rw [mem_unitBall_iff, norm_smul, he₁_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    exact hr.2
  let L := (higherCounterexampleMap hn).differential ((r : ℂ) • e₁)
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hLe₁_i₀ : (L e₁) i₀ = deriv bracciGumenyukScalar (r : ℂ) := by
    dsimp only [L]
    rw [higherCounterexampleMap_def,
      differential_higherShearingMap hn differentiableOn_bracciGumenyukScalar hz_mem]
    have he₁_i₁ : e₁ i₁ = 1 := by simp [e₁, EuclideanSpace.single]
    have he₁_i₀ : e₁ i₀ = 0 := by simp [e₁, EuclideanSpace.single, hi₀₁]
    simp [he₁_i₁, he₁_i₀, i₀, i₁, EuclideanSpace.single]
  have hnorm_deriv_le : ‖deriv bracciGumenyukScalar (r : ℂ)‖ ≤ ‖L‖ := by
    calc ‖deriv bracciGumenyukScalar (r : ℂ)‖
        = ‖(L e₁) i₀‖ := by rw [hLe₁_i₀]
      _ ≤ ‖L e₁‖ := PiLp.norm_apply_le (L e₁) i₀
      _ ≤ ‖L‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm L e₁
      _ = ‖L‖ := by rw [he₁_norm, mul_one]
  have h1_r : 0 < 1 - r := sub_pos.mpr hr.2
  have hpow4_pos : 0 < (1 - r) ^ 4 := pow_pos h1_r 4
  have hpow4_lt : (1 - r) ^ 4 < (1 / 2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith [hr.1]) h1_r.le (by norm_num)
  have hprod_lt : 2 * r * (1 - r) ^ 4 ≤ r ^ 2 := by
    have hlt1 : 2 * r * (1 - r) ^ 4 < 2 * (1 / 16 : ℝ) := by nlinarith [hr.1, hr.2]
    have hsq_gt : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
    linarith
  have hdiv_ge : 2 * r ≤ r ^ 2 / (1 - r) ^ 4 := (le_div_iff₀ hpow4_pos).mpr hprod_lt
  have hstep : 2 * r ^ 2 / (1 - r) ^ 4 ≤ 3 * r ^ 2 / (1 - r) ^ 4 - 2 * r := by
    have hdiff : 3 * r ^ 2 / (1 - r) ^ 4 - 2 * r ^ 2 / (1 - r) ^ 4 = r ^ 2 / (1 - r) ^ 4 := by
      ring
    linarith
  exact hstep.trans ((norm_deriv_bracciGumenyukScalar_ge hr).trans hnorm_deriv_le)

/-- For every dimension $n \ge 2$, `higherCounterexampleMap hn` does not belong to
$A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$. -/
theorem higherCounterexampleMap_not_mem_entireCompSet_classA0_classS0 {n : ℕ} (hn : 2 ≤ n) :
    higherCounterexampleMap hn ∉ entireCompSet (classA0 n) (classS0 n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₁ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  refine not_mem_entireCompSet_classA0_classS0_of_ray_growth
    (fun r ↦ (r : ℂ) • e₁)
    (fun r hr ↦ ?_)
    (fun r hr hu ↦ ?_)
    (fun r hr ↦ norm_differential_higherCounterexampleMap_ge hn hr)
  · rw [norm_smul, he₁_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  · rw [higherCounterexampleMap_apply, higherShearingFun_apply]
    have hzr_i₁ : ((r : ℂ) • e₁) i₁ = (r : ℂ) := by simp [e₁, EuclideanSpace.single]
    rw [hzr_i₁]
    have hnorm_g : ‖bracciGumenyukScalar (r : ℂ)‖ ≤ 1 := by
      rw [bracciGumenyukScalar_apply, norm_mul, norm_bracciGumenyukAux_of_mem_Ioo hr, mul_one,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2]
    calc ‖(r : ℂ) • e₁ + bracciGumenyukScalar (r : ℂ) • e₀‖
        ≤ ‖(r : ℂ) • e₁‖ + ‖bracciGumenyukScalar (r : ℂ) • e₀‖ := norm_add_le _ _
      _ = r + ‖bracciGumenyukScalar (r : ℂ)‖ := by
          rw [norm_smul, he₁_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            norm_smul, he₀_norm, mul_one]
      _ ≤ 1 + 1 := add_le_add hr.2.le hnorm_g
      _ = 2 := by norm_num

/-- For every dimension $n \ge 2$, $S_R(\mathbb{B}^n)$ is not contained in
$A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$. -/
theorem not_classSR_subset_entireCompSet_classA0_classS0 {n : ℕ} (hn : 2 ≤ n) :
    ¬ classSR n ⊆ entireCompSet (classA0 n) (classS0 n) :=
  fun hsub ↦ higherCounterexampleMap_not_mem_entireCompSet_classA0_classS0 hn
    (hsub (higherCounterexampleMap_mem_classSR hn))

end Papers.arxiv_2202_00483
