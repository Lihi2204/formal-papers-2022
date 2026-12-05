module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Canale, "Multipolar potentials and
   weighted Hardy inequalities", arXiv:2212.00835, https://arxiv.org/abs/2212.00835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_00835.Defs
public import Papers.arxiv_2212_00835.Remainder

import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2212_00835.Optimality
import Papers.arxiv_2212_00835.ParametricInequality
import Papers.arxiv_2212_00835.WeightedInequality
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Concrete Gaussian Non-Vacuity Witness, `\label{div F right}` Counterexample, and 2D Failure

Provides explicit concrete witnesses on `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)`:

* **Joint Gaussian non-vacuity witness** (`gaussianPoles`, `gaussianWeight`,
  `gaussian_witness_joint_nonvacuity`): on `E3 = EuclideanSpace ℝ (Fin 3)`, two distinct poles
  and Gaussian weight `μ = canaleWeight gaussianPoles 0 1 2` jointly satisfy `H_1)`, `H_2)` (at
  both `canaleBeta` and `canaleBetaOpt`), `H_3)`, `H_4)`, and `Function.Injective a`, together with
  a concrete nonzero `φ : WeightedH1 μ ⊤` attaining `0 < ∫ V φ² dμ`.
* **Counterexample to printed `-2` in `\label{div F right}`** (`counterexample_divF_right_printed`):
  on `E3` with `μ = 1` and distinct poles `gaussianPoles`, constructs an explicit test function
  `φ : 𝓓((⊤ : Opens E3), ℝ)` with `0 < ∫ ‖∇(φ/f)‖² f² dμ`, refuting the `-2` coefficient on
  `main.tex` L451 while illustrating the repaired `-1` identity.
* **Counterexamples to omitted `β²` in `main.tex` L383–386 and compact-set Hardy bounds in
  `main.tex` L412–418 and L429–440** (`counterexample_neg_laplacian_div_eq_potential_printed`,
  `counterexample_compact_hardy_field_printed`, `counterexample_compact_hardy_coordDeriv_printed`):
  on `E3` with distinct poles `gaussianPoles`, proves `-(Δf / f)(x₀) = (1 / 4) * V(x₀) ≠ V(x₀)` at
  `x₀ = EuclideanSpace.single 1 3`, and constructs compact balls on which `μ = 1` gives
  `∇√μ = 0` a.e. (so the un-cutoff compact-set Hardy right-hand sides vanish) while both
  `∫_K |⟪F, e₀⟫| dx` and `∫_K |∂_{e₁} ⟪F, e₁⟫| dx` are strictly positive.
* **Two-dimensional failure** (`exists_testFunction_not_integrable_multipolarPotential_mul_sq`,
  `exists_testFunction_compl_poles_integral_norm_gradient_sq_lt`): shows that in dimension `2`
  neither local `L¹`-integrability against `C_c^∞(ℝ²)` nor any positive Cazacu–Zuazua constant on
  `C_c^∞(ℝ² \ {a₀, a₁})` holds.

## Main declarations

* `Papers.arxiv_2212_00835.gaussianPoles`, `Papers.arxiv_2212_00835.gaussianWeight`,
  `Papers.arxiv_2212_00835.gaussian_witness_joint_nonvacuity`: joint intended-domain witness.
* `Papers.arxiv_2212_00835.counterexample_divF_right_printed`: `\label{div F right}` disproof.
* `Papers.arxiv_2212_00835.counterexample_neg_laplacian_div_eq_potential_printed`:
  disproof of `V = -Δf/f` at `β = (N - 2) / n` (`main.tex` L383–386).
* `Papers.arxiv_2212_00835.counterexample_compact_hardy_field_printed`,
  `Papers.arxiv_2212_00835.counterexample_compact_hardy_coordDeriv_printed`:
  disproofs of the un-cutoff compact-set Hardy bounds on `F_j` (`main.tex` L412–418) and
  `∂_j F_j` (`main.tex` L429–440).
* `Papers.arxiv_2212_00835.exists_testFunction_not_integrable_multipolarPotential_mul_sq`,
  `Papers.arxiv_2212_00835.exists_testFunction_compl_poles_integral_norm_gradient_sq_lt`:
  2D failure theorems.

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`):
  * Gaussian weight example (`\label{def mu}`, `L296–301`), hypotheses `H_1)–H_4)`:
    `gaussian_witness_joint_nonvacuity`.
  * Critical-exponent Laplacian display (`L383–386`):
    `counterexample_neg_laplacian_div_eq_potential_printed`.
  * Compact-set Hardy estimates on `F_j` (`L412–418`) and `∂_j F_j` (`L429–440`):
    `counterexample_compact_hardy_field_printed`,
    `counterexample_compact_hardy_coordDeriv_printed`.
  * Eq. `\label{div F right}` (`L446–455`, esp. `-2` coefficient at `L451`):
    `counterexample_divF_right_printed`.
  * Dimension condition `N ≥ 3` (`L114`, Theorem `\label{Thm inequality}`):
    `exists_testFunction_not_integrable_multipolarPotential_mul_sq`,
    `exists_testFunction_compl_poles_integral_norm_gradient_sq_lt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Concrete Gaussian joint non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` -/

section GaussianWitness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two distinct poles in `ℝ³`: `a₀ = 0` and `a₁ = e₀`. -/
def gaussianPoles : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)]

/-- Concrete Gaussian weight `μ(x) = exp(-(‖x‖² + ‖x - e₀‖²))` from `\label{def mu}` (`γ = 0,
δ = 1, m = 2`). -/
def gaussianWeight : EuclideanSpace ℝ (Fin 3) → ℝ := canaleWeight gaussianPoles 0 1 2

private lemma norm_single_zero_one_E3 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `gaussianPoles` is injective (`gaussianPoles 0 ≠ gaussianPoles 1`). -/
theorem gaussianPoles_injective : Function.Injective gaussianPoles := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 : ‖gaussianPoles 0‖ = ‖gaussianPoles 1‖ := congrArg norm hij
    simp only [gaussianPoles, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      norm_single_zero_one_E3] at h0
    norm_num at h0
  · exfalso
    have h0 : ‖gaussianPoles 1‖ = ‖gaussianPoles 0‖ := congrArg norm hij
    simp only [gaussianPoles, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      norm_single_zero_one_E3] at h0
    norm_num at h0
  · rfl

/-- Explicit exponential evaluation of `gaussianWeight`. -/
theorem gaussianWeight_eq (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianWeight x = Real.exp (-(‖x‖ ^ 2 + ‖x - gaussianPoles 1‖ ^ 2)) := by
  rw [gaussianWeight, canaleWeight_def, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [gaussianPoles, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, neg_zero,
    Real.rpow_zero, mul_one, one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, neg_one_mul]

/-- `gaussianWeight` is everywhere strictly positive. -/
theorem gaussianWeight_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < gaussianWeight x := by
  rw [gaussianWeight_eq]; exact Real.exp_pos _

/-- `gaussianWeight` is bounded above by `1`. -/
theorem gaussianWeight_le_one (x : EuclideanSpace ℝ (Fin 3)) : gaussianWeight x ≤ 1 := by
  rw [gaussianWeight_eq, Real.exp_le_one_iff]
  linarith [sq_nonneg ‖x‖, sq_nonneg ‖x - gaussianPoles 1‖]

/-- `gaussianWeight` is `C^∞` on `ℝ³`. -/
theorem contDiff_gaussianWeight : ContDiff ℝ ∞ gaussianWeight := by
  have heq : gaussianWeight = fun x : E3 ↦ Real.exp (-(‖x‖ ^ 2 + ‖x - gaussianPoles 1‖ ^ 2)) :=
    funext gaussianWeight_eq
  rw [heq]
  exact Real.contDiff_exp.comp
    (((contDiff_norm_sq ℝ).add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).neg)

/-- Exact gradient formula for `gaussianWeight`. -/
theorem gradient_gaussianWeight (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ gaussianWeight x = (-2 * gaussianWeight x) • (x + (x - gaussianPoles 1)) := by
  have heq : gaussianWeight = fun y : E3 ↦ Real.exp (-(‖y‖ ^ 2 + ‖y - gaussianPoles 1‖ ^ 2)) :=
    funext gaussianWeight_eq
  have h1 : HasFDerivAt (fun y : E3 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq
  have h2 : HasFDerivAt (fun y : E3 ↦ ‖y - gaussianPoles 1‖ ^ 2)
      (2 • innerSL ℝ (x - gaussianPoles 1)) x :=
    ((hasFDerivAt_id x).sub_const (gaussianPoles 1)).norm_sq
  have h3 : HasFDerivAt (fun y : E3 ↦ -(‖y‖ ^ 2 + ‖y - gaussianPoles 1‖ ^ 2))
      (-(2 • innerSL ℝ x + 2 • innerSL ℝ (x - gaussianPoles 1))) x :=
    (h1.add h2).neg
  have h4 : HasFDerivAt gaussianWeight
      (innerSL ℝ ((-2 * gaussianWeight x) • (x + (x - gaussianPoles 1)))) x := by
    rw [heq]
    refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt x h3).congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, add_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, inner_add_left, smul_eq_mul, ← gaussianWeight_eq]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr h4).gradient

/-- `gaussianWeight` satisfies `HypothesisH1`. -/
theorem gaussianWeight_hypothesisH1 : HypothesisH1 gaussianWeight := by
  refine ⟨contDiff_gaussianWeight.continuous.aemeasurable,
    Eventually.of_forall gaussianWeight_pos, ?_, ?_⟩
  · have hs : ContDiffOn ℝ 1 (fun x : E3 ↦ √(gaussianWeight x)) (⊤ : Opens E3) :=
      ((contDiff_gaussianWeight.contDiffOn (s := ((⊤ : Opens E3) : Set E3))).of_le (by simp)).sqrt
        fun x _ ↦ (gaussianWeight_pos x).ne'
    exact memW1pLoc_of_contDiffOn hs
  · exact (contDiff_gaussianWeight.continuous.inv₀ fun x ↦
      (gaussianWeight_pos x).ne').locallyIntegrable

private lemma drift_term_le_six_mul_beta {u v : E3} (huv : ‖v - u‖ ≤ 1) {β : ℝ}
    (hβ : 0 ≤ β) :
    -(β / ‖u‖ ^ 2) * (-2 * ⟪u, u + v⟫_ℝ - (-1 / 2)) ≤ 6 * β := by
  have hrew : v = u + (v - u) := by abel
  have hip : ⟪u, u + v⟫_ℝ = 2 * ‖u‖ ^ 2 + ⟪u, v - u⟫_ℝ := by
    conv_lhs => rw [hrew]
    rw [show u + (u + (v - u)) = (2 : ℝ) • u + (v - u) by module, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪u, v - u⟫_ℝ ≤ ‖u‖ := by
    calc ⟪u, v - u⟫_ℝ ≤ |⟪u, v - u⟫_ℝ| := le_abs_self _
      _ ≤ ‖u‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left huv (norm_nonneg _)
      _ = ‖u‖ := mul_one _
  have hpoly : 2 * ⟪u, u + v⟫_ℝ - 1 / 2 ≤ 6 * ‖u‖ ^ 2 := by
    rw [hip]
    nlinarith [sq_nonneg (‖u‖ - 1 / 2)]
  have heq : -(β / ‖u‖ ^ 2) * (-2 * ⟪u, u + v⟫_ℝ - (-1 / 2)) =
      (β / ‖u‖ ^ 2) * (2 * ⟪u, u + v⟫_ℝ - 1 / 2) := by ring
  rw [heq]
  by_cases hu : ‖u‖ = 0
  · simp [hu, hβ]
  · have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu
    calc (β / ‖u‖ ^ 2) * (2 * ⟪u, u + v⟫_ℝ - 1 / 2)
        ≤ (β / ‖u‖ ^ 2) * (6 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hpoly (div_nonneg hβ hpos.le)
      _ = 6 * β := by field_simp [hpos.ne']

/-- `gaussianWeight` satisfies `HypothesisH2` with `K_μ = -1/2` and `C_μ = 12 * β` for every
`β ≥ 0`. -/
theorem gaussianWeight_hypothesisH2 {β : ℝ} (hβ : 0 ≤ β) :
    HypothesisH2 gaussianWeight gaussianPoles β (-1 / 2) (12 * β) := by
  refine ⟨by rw [finrank_euclideanSpace_fin]; norm_num, ?_⟩
  filter_upwards [weightedMultipolarDrift_ae_eq_of_contDiff
    (contDiff_gaussianWeight.of_le (by simp)) gaussianWeight_pos gaussianPoles β (-1 / 2)] with
    x hx
  rw [hx, Fin.sum_univ_two]
  have hg_eval : ∀ w : E3,
      ⟪w, ∇ gaussianWeight x⟫_ℝ / gaussianWeight x =
        -2 * ⟪w, (x - gaussianPoles 0) + (x - gaussianPoles 1)⟫_ℝ := fun w ↦ by
    rw [gradient_gaussianWeight, real_inner_smul_right]
    have hp : gaussianWeight x ≠ 0 := (gaussianWeight_pos x).ne'
    have ha0 : gaussianPoles 0 = 0 := rfl
    rw [ha0, sub_zero]
    field_simp [hp]
  have hd01 : ‖(x - gaussianPoles 1) - (x - gaussianPoles 0)‖ ≤ 1 := by
    have hsub : (x - gaussianPoles 1) - (x - gaussianPoles 0) =
        -(gaussianPoles 1) := by
      have ha0 : gaussianPoles 0 = 0 := rfl
      rw [ha0]; abel
    rw [hsub, norm_neg]
    exact norm_single_zero_one_E3.le
  have hd10 : ‖(x - gaussianPoles 0) - (x - gaussianPoles 1)‖ ≤ 1 := by
    have hsub : (x - gaussianPoles 0) - (x - gaussianPoles 1) = gaussianPoles 1 := by
      have ha0 : gaussianPoles 0 = 0 := rfl
      rw [ha0]; abel
    rw [hsub]
    exact norm_single_zero_one_E3.le
  have h0' : -(β / ‖x - gaussianPoles 0‖ ^ 2 *
      (-2 * ⟪x - gaussianPoles 0, (x - gaussianPoles 0) + (x - gaussianPoles 1)⟫_ℝ -
        (-1 / 2))) ≤ 6 * β := by
    simpa only [neg_mul] using drift_term_le_six_mul_beta hd01 hβ
  have h1' : -(β / ‖x - gaussianPoles 1‖ ^ 2 *
      (-2 * ⟪x - gaussianPoles 1, (x - gaussianPoles 0) + (x - gaussianPoles 1)⟫_ℝ -
        (-1 / 2))) ≤ 6 * β := by
    simpa only [neg_mul, add_comm (x - gaussianPoles 0) (x - gaussianPoles 1)] using
      drift_term_le_six_mul_beta hd10 hβ
  rw [hg_eval (x - gaussianPoles 0), hg_eval (x - gaussianPoles 1), neg_add]
  linarith

/-- `gaussianWeight` satisfies `HypothesisH3`. -/
theorem gaussianWeight_hypothesisH3 : HypothesisH3 gaussianWeight gaussianPoles :=
  hypothesisH3_of_hypothesisH1 (by rw [finrank_euclideanSpace_fin])
    gaussianWeight_hypothesisH1 gaussianPoles

/-- `gaussianWeight` satisfies `HypothesisH4` at `K_μ = -1 / 2`. -/
theorem gaussianWeight_hypothesisH4 : HypothesisH4 gaussianWeight gaussianPoles (-1 / 2) := by
  refine ⟨le_rfl, fun i ↦ ?_, ⟨1, 1, by rw [finrank_euclideanSpace_fin]; norm_num, fun x hx ↦ ?_⟩⟩
  · have hexp : 2 / ((2 : ℕ) : ℝ) * ((Module.finrank ℝ E3 : ℝ) + (-1 / 2 : ℝ) - 2) + 2 =
        (5 / 2 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hexp, locallyIntegrable_iff]
    intro K hK
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (gaussianPoles i)
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hKR : K ⊆ ball (gaussianPoles i) R :=
      hKR₀.trans (ball_subset_ball (le_max_left _ _))
    have hball_int : IntegrableOn (fun y : E3 ↦ ‖y - gaussianPoles i‖ ^ (-5 / 2 : ℝ))
        (ball (gaussianPoles i) R) volume := by
      have _ : Nontrivial E3 :=
        Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
      have h0 : IntegrableOn (fun z : E3 ↦ ‖z‖ ^ (-5 / 2 : ℝ)) (ball (0 : E3) R) volume := by
        refine (integrableOn_norm_rpow_ball_iff (E := E3) (mu := volume) hR).mpr ?_
        rw [finrank_euclideanSpace_fin]; norm_num
      have hpres := measurePreserving_add_right (volume : Measure E3) (gaussianPoles i)
      have hemb := (MeasurableEquiv.addRight (gaussianPoles i) : E3 ≃ᵐ E3).measurableEmbedding
      have hpre : (fun z : E3 ↦ z + gaussianPoles i) ⁻¹' ball (gaussianPoles i) R =
          ball (0 : E3) R := by
        ext z; simp [mem_ball]
      refine (hpres.integrableOn_comp_preimage hemb).mp ?_
      rw [hpre]
      exact h0.congr_fun_ae (Eventually.of_forall fun z ↦ by simp)
    have hm : AEStronglyMeasurable
        (fun y : E3 ↦ gaussianWeight y / ‖y - gaussianPoles i‖ ^ (5 / 2 : ℝ))
        (volume.restrict K) :=
      (contDiff_gaussianWeight.continuous.measurable.div
        (((continuous_id.sub continuous_const).norm.measurable).pow_const
          (5 / 2 : ℝ))).aestronglyMeasurable.restrict
    refine (hball_int.mono_set hKR).mono' hm (Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ gaussianWeight y / ‖y - gaussianPoles i‖ ^ (5 / 2 : ℝ) :=
      div_nonneg (gaussianWeight_pos y).le (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hnn, div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg (y - gaussianPoles i)),
      show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (gaussianWeight_le_one y)
  · have hx1 : 1 < ‖x‖ := by
      have h1 : ‖gaussianPoles 1‖ < ‖x‖ := hx 1
      have ha1 : gaussianPoles 1 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
      rwa [ha1, norm_single_zero_one_E3] at h1
    have hexp_le : ‖x‖ ≤ Real.exp (‖x‖ ^ 2) := by
      have h1' : ‖x‖ ^ 2 + 1 ≤ Real.exp (‖x‖ ^ 2) := Real.add_one_le_exp (‖x‖ ^ 2)
      have hsq : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      linarith
    calc gaussianWeight x
        = (Real.exp (‖x‖ ^ 2 + ‖x - gaussianPoles 1‖ ^ 2))⁻¹ := by
          rw [gaussianWeight_eq, Real.exp_neg]
      _ ≤ (Real.exp (‖x‖ ^ 2))⁻¹ := by
          refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
          linarith [sq_nonneg ‖x - gaussianPoles 1‖]
      _ ≤ ‖x‖⁻¹ := inv_anti₀ (by linarith) hexp_le
      _ = 1 / ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one, one_div]

/-- **Joint intended-domain non-vacuity witness:** on `E3 = EuclideanSpace ℝ (Fin 3)`,
`(gaussianWeight, gaussianPoles, K_μ = -1/2, C_μ = 3)` simultaneously satisfies `3 ≤ finrank ℝ E3`,
`HypothesisH1`, `HypothesisH2` (for both `canaleBeta` and `canaleBetaOpt`), `HypothesisH3`,
`HypothesisH4`, and `Function.Injective`, with strictly positive Hardy constant `1 / 16` and an
explicit `φ : WeightedH1 gaussianWeight ⊤` attaining `0 < ∫ V φ² dμ` in Theorem 2.1, Remark 2.4,
and Theorem 3.1. -/
theorem gaussian_witness_joint_nonvacuity :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      HypothesisH1 gaussianWeight ∧
      HypothesisH2 gaussianWeight gaussianPoles
        (canaleBeta (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) 2 (-1 / 2)) (-1 / 2) 3 ∧
      HypothesisH2 gaussianWeight gaussianPoles
        (canaleBetaOpt (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) 2 (-1 / 2)) (-1 / 2) 3 ∧
      HypothesisH3 gaussianWeight gaussianPoles ∧
      HypothesisH4 gaussianWeight gaussianPoles (-1 / 2) ∧
      Function.Injective gaussianPoles ∧
      0 < canaleConstant (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) 2 (-1 / 2) ∧
      ∃ φ : WeightedH1 gaussianWeight (⊤ : Opens (EuclideanSpace ℝ (Fin 3))),
        Integrable (fun x ↦ multipolarPotential gaussianPoles x * WeightedH1.value φ x ^ 2)
          (weightedLebesgue gaussianWeight) ∧
        0 < ∫ x, multipolarPotential gaussianPoles x * WeightedH1.value φ x ^ 2
          ∂weightedLebesgue gaussianWeight := by
  have hdim : 3 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]
  have h1 : HypothesisH1 gaussianWeight := gaussianWeight_hypothesisH1
  have hβ_eq : canaleBeta (Module.finrank ℝ E3) 2 (-1 / 2) = 1 / 4 := by
    rw [canaleBeta_def, finrank_euclideanSpace_fin]; norm_num
  have hβopt_eq : canaleBetaOpt (Module.finrank ℝ E3) 2 (-1 / 2) = 1 / 8 := by
    rw [canaleBetaOpt_def, finrank_euclideanSpace_fin]; norm_num
  have h2 : HypothesisH2 gaussianWeight gaussianPoles
      (canaleBeta (Module.finrank ℝ E3) 2 (-1 / 2)) (-1 / 2) 3 := by
    rw [hβ_eq]
    simpa only [show (12 : ℝ) * (1 / 4 : ℝ) = 3 by norm_num] using
      gaussianWeight_hypothesisH2 (β := 1 / 4) (by norm_num)
  have h2opt : HypothesisH2 gaussianWeight gaussianPoles
      (canaleBetaOpt (Module.finrank ℝ E3) 2 (-1 / 2)) (-1 / 2) 3 := by
    rw [hβopt_eq]
    obtain ⟨hK, hW⟩ := gaussianWeight_hypothesisH2 (β := 1 / 8) (by norm_num)
    exact ⟨hK, hW.mono fun _ hx ↦ hx.trans (by norm_num)⟩
  have hconst_pos : 0 < canaleConstant (Module.finrank ℝ E3) 2 (-1 / 2) := by
    rw [canaleConstant_def, finrank_euclideanSpace_fin]; norm_num
  refine ⟨hdim, h1, h2, h2opt, gaussianWeight_hypothesisH3, gaussianWeight_hypothesisH4,
    gaussianPoles_injective, hconst_pos, ?_⟩
  let x₀ : E3 := EuclideanSpace.single (1 : Fin 3) (3 : ℝ)
  let χ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : WeightedH1 gaussianWeight (⊤ : Opens E3) :=
    WeightedH1.ofContDiffCompactSupport (w := gaussianWeight) (Ω := (⊤ : Opens E3))
      (χ : E3 → ℝ) χ.contDiff χ.hasCompactSupport (subset_univ _)
      (contDiff_gaussianWeight.continuous.locallyIntegrable.locallyIntegrableOn _)
  have hval : ⇑(WeightedH1.value φ) =ᵐ[weightedLebesgue gaussianWeight] (χ : E3 → ℝ) := by
    simpa only [φ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := gaussianWeight) (Ω := (⊤ : Opens E3))
        (χ : E3 → ℝ) χ.contDiff χ.hasCompactSupport (subset_univ _)
        (contDiff_gaussianWeight.continuous.locallyIntegrable.locallyIntegrableOn _)
  obtain ⟨hVi, _, _, _⟩ := weightedMultipolarHardy hdim h1 gaussianPoles h2 φ
  refine ⟨φ, hVi, ?_⟩
  have hnn : 0 ≤ᵐ[weightedLebesgue gaussianWeight]
      fun x ↦ multipolarPotential gaussianPoles x * WeightedH1.value φ x ^ 2 :=
    Eventually.of_forall fun x ↦ mul_nonneg (multipolarPotential_nonneg _ x) (sq_nonneg _)
  have hne : (∫ x, multipolarPotential gaussianPoles x * WeightedH1.value φ x ^ 2
      ∂weightedLebesgue gaussianWeight) ≠ 0 := by
    intro hzero
    have hae_w := (integral_eq_zero_iff_of_nonneg_ae hnn hVi).mp hzero
    have hae_v := (ae_weightedLebesgue_iff h1.1 h1.2.1).mp hae_w
    have hae_χ : (fun x ↦ multipolarPotential gaussianPoles x * (χ : E3 → ℝ) x ^ 2)
        =ᵐ[volume] 0 := by
      filter_upwards [hae_v, (ae_weightedLebesgue_iff h1.1 h1.2.1).mp hval] with x hx hv
      change multipolarPotential gaussianPoles x * WeightedH1.value φ x ^ 2 = 0 at hx
      rw [← hv]; exact hx
    have hball_ae : ∀ᵐ x ∂volume.restrict (ball x₀ (1 / 2)),
        x ∈ ball x₀ (1 / 2) ∧
          multipolarPotential gaussianPoles x * (χ : E3 → ℝ) x ^ 2 = 0 :=
      (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae hae_χ)
    obtain ⟨x, hx_mem, hmul0⟩ := @Filter.Eventually.exists _ _ _
      (ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
        (Metric.measure_ball_pos volume x₀ (by norm_num)).ne')) hball_ae
    have hx_notin : x ∉ Set.range gaussianPoles := by
      rintro ⟨i, rfl⟩
      have hlt : ‖gaussianPoles i - x₀‖ < 1 / 2 := by
        simpa [mem_ball, dist_eq_norm] using hx_mem
      have hx₀ : ‖x₀‖ = 3 := by
        have hsq : ‖x₀‖ ^ 2 = 3 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]; simp [x₀]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      fin_cases i
      · have hlt' : ‖gaussianPoles 0 - x₀‖ < 1 / 2 := hlt
        have ha0 : gaussianPoles 0 = 0 := rfl
        rw [ha0, zero_sub, norm_neg, hx₀] at hlt'
        linarith
      · have hlt' : ‖gaussianPoles 1 - x₀‖ < 1 / 2 := hlt
        have hdist : ‖gaussianPoles 1 - x₀‖ ≥ 2 := by
          have htri : ‖x₀‖ ≤ ‖gaussianPoles 1 - x₀‖ + ‖gaussianPoles 1‖ := by
            calc ‖x₀‖ = ‖gaussianPoles 1 - (gaussianPoles 1 - x₀)‖ := by congr 1; abel
              _ ≤ ‖gaussianPoles 1‖ + ‖gaussianPoles 1 - x₀‖ := norm_sub_le _ _
              _ = ‖gaussianPoles 1 - x₀‖ + ‖gaussianPoles 1‖ := add_comm _ _
          have ha1 : gaussianPoles 1 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
          have h1n : ‖gaussianPoles 1‖ = 1 := by rw [ha1]; exact norm_single_zero_one_E3
          linarith
        linarith
    have hχ1 : (χ : E3 → ℝ) x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx_mem)
    have hpos_V : 0 < multipolarPotential gaussianPoles x :=
      multipolarPotential_pos_of_ne (i := 0) (j := 1)
        (fun h ↦ absurd (gaussianPoles_injective h) (by decide)) hx_notin
    rw [hχ1, one_pow, mul_one] at hmul0
    linarith
  exact lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm

end GaussianWitness

/-! ### Explicit counterexample to printed `-2` in `\label{div F right}` -/

section DivFRightCounterexample

/-- **Explicit counterexample to the printed `-2` coefficient in `\label{div F right}`
(`main.tex` L446–455, esp. L451):** on `EuclideanSpace ℝ (Fin 3)` with unit weight
`μ = 1`, poles `gaussianPoles` (`a₀ = 0`, `a₁ = e₀`), and exponent `β = canaleBeta 3 2 0 = 1 / 2`,
the smooth bump `φ` centered at `EuclideanSpace.single 1 3` with radii `1/2 < 1` satisfies all
standing assumptions (`3 ≤ finrank`, `HypothesisH1`, `HypothesisH2`, `Function.Injective a`)
and gives `0 < ∫ ‖∇(φ/f)‖² f² dμ`, so `∫ div F · φ² dx` strictly exceeds the formula with `-2`
and matches the repaired identity `integral_multipolarFieldDiv_mul_sq_eq_repaired` with `-1`. -/
theorem counterexample_divF_right_printed :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3) → ℝ) (β : ℝ)
      (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)),
      3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      HypothesisH1 μ ∧
      HypothesisH2 μ a β 0 0 ∧
      Function.Injective a ∧
      0 < (∫ x, ‖∇ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y /
          multipolarProfile a β y) x‖ ^ 2 * multipolarProfile a β x ^ 2 ∂weightedLebesgue μ) ∧
      (∫ x, multipolarFieldDiv μ a β x * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2 ∂volume) =
        -(∫ x, ‖∇ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y /
            multipolarProfile a β y) x‖ ^ 2 *
            multipolarProfile a β x ^ 2 ∂weightedLebesgue μ) +
          (∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
          (∫ x, ‖multipolarLogGrad a β x‖ ^ 2 *
            (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2 ∂weightedLebesgue μ) ∧
      (∫ x, multipolarFieldDiv μ a β x * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2 ∂volume) >
        -2 * (∫ x, ‖∇ (fun y ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y /
            multipolarProfile a β y) x‖ ^ 2 *
            multipolarProfile a β x ^ 2 ∂weightedLebesgue μ) +
          (∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
          (∫ x, ‖multipolarLogGrad a β x‖ ^ 2 *
            (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2 ∂weightedLebesgue μ) := by
  let a : Fin 2 → E3 := gaussianPoles
  let μ : E3 → ℝ := fun _ ↦ 1
  let β : ℝ := canaleBeta (Module.finrank ℝ E3) 2 0
  let x₀ : E3 := EuclideanSpace.single (1 : Fin 3) (3 : ℝ)
  let χ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens E3), ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  have hdim : 3 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]
  have h1 : HypothesisH1 μ := hypothesisH1_const_one
  have h2 : HypothesisH2 μ a β 0 0 := hypothesisH2_const_one hdim a β
  obtain ⟨hi_rem, _, _, hrep⟩ := integral_multipolarFieldDiv_mul_sq_eq_repaired hdim h1 a β φ
  have hrem_pos : 0 < ∫ x, ‖∇ (fun y ↦ (φ : E3 → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
      multipolarProfile a β x ^ 2 ∂weightedLebesgue μ := by
    have hnn : 0 ≤ᵐ[weightedLebesgue μ] fun x ↦
        ‖∇ (fun y ↦ (φ : E3 → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
          multipolarProfile a β x ^ 2 :=
      Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
    intro hzero
    have hae_w := (integral_eq_zero_iff_of_nonneg_ae hnn hi_rem).mp hzero.symm
    have hae_v : (fun x ↦ ‖∇ (fun y ↦ (φ : E3 → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
        multipolarProfile a β x ^ 2) =ᵐ[volume] 0 := by
      simpa [μ, weightedLebesgue_const_one] using hae_w
    have hx₀_norm : ‖x₀‖ = 3 := by
      have hsq : ‖x₀‖ ^ 2 = 9 := by
        rw [← real_inner_self_eq_norm_sq]
        simp [x₀]
        norm_num
      nlinarith [norm_nonneg x₀]
    have hball_disjoint : ∀ y ∈ ball x₀ (3 / 2), y ∉ Set.range a := by
      intro y hy ⟨i, hi⟩
      have hdy : ‖y - x₀‖ < 3 / 2 := by simpa [mem_ball, dist_eq_norm] using hy
      subst hi
      fin_cases i
      · have ha0 : a 0 = 0 := rfl
        have hdy' : ‖a 0 - x₀‖ < 3 / 2 := hdy
        rw [ha0, zero_sub, norm_neg, hx₀_norm] at hdy'
        linarith
      · have hdy' : ‖a 1 - x₀‖ < 3 / 2 := hdy
        have ha1 : a 1 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
        have htri : ‖x₀‖ ≤ ‖a 1 - x₀‖ + ‖a 1‖ := by
          calc ‖x₀‖ = ‖a 1 - (a 1 - x₀)‖ := by congr 1; abel
            _ ≤ ‖a 1‖ + ‖a 1 - x₀‖ := norm_sub_le _ _
            _ = ‖a 1 - x₀‖ + ‖a 1‖ := add_comm _ _
        have h1n : ‖a 1‖ = 1 := by rw [ha1]; exact norm_single_zero_one_E3
        linarith
    let q : E3 → ℝ := fun y ↦ (φ : E3 → ℝ) y / multipolarProfile a β y
    have hq_cd : ContDiffOn ℝ 1 q (ball x₀ (3 / 2)) := by
      refine (φ.contDiff.contDiffOn.of_le (by simp)).div ?_ fun y hy ↦
        (multipolarProfile_pos a β (hball_disjoint y hy)).ne'
      exact ((contDiffOn_multipolarProfile a β).mono fun y hy ↦ hball_disjoint y hy).of_le le_top
    have hgq_cont : ContinuousOn (∇ q) (ball x₀ (3 / 2)) :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.comp_continuousOn
        (hq_cd.continuousOn_fderiv_of_isOpen isOpen_ball (le_refl _))
    have hgrad_zero_ball : ∀ y ∈ ball x₀ (3 / 2), ∇ q y = 0 := by
      intro y hy
      by_contra hnz
      have hopen : IsOpen {z ∈ ball x₀ (3 / 2) | ∇ q z ≠ 0} := by
        have h1' : IsOpen ((ball x₀ (3 / 2)) ∩ (∇ q) ⁻¹' ({(0 : E3)}ᶜ)) :=
          hgq_cont.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
        simpa [Set.inter_def] using h1'
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y ⟨hy, hnz⟩
      have h_all : ∀ᵐ z ∂volume.restrict (ball y r),
          z ∈ ball y r ∧ ‖∇ q z‖ ^ 2 * multipolarProfile a β z ^ 2 = 0 :=
        (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae hae_v)
      obtain ⟨z, hz_mem, hz0⟩ := @Filter.Eventually.exists _ _ _
        (ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
          (Metric.measure_ball_pos volume y hr_pos).ne')) h_all
      have hzm := hr_sub hz_mem
      have hfp : 0 < multipolarProfile a β z :=
        multipolarProfile_pos a β (hball_disjoint z hzm.1)
      rcases mul_eq_zero.mp hz0 with hg0 | hf0
      · exact hzm.2 (norm_eq_zero.mp (sq_eq_zero_iff.mp hg0))
      · exact hfp.ne' (sq_eq_zero_iff.mp hf0)
    have hconst := (convex_ball x₀ (3 / 2)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (hq_cd.differentiableOn one_ne_zero)
      (fun y hy ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        have hfd := (hq_cd.differentiableOn one_ne_zero y hy).differentiableAt
          (isOpen_ball.mem_nhds hy)
        rw [(hasGradientAt_iff_hasFDerivAt.mp hfd.hasGradientAt).fderiv,
          hgrad_zero_ball y hy, map_zero])
      (mem_ball_self (by norm_num)) (y := x₀ + EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ))
      (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hsingle : ‖EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)‖ = 5 / 4 := by
          have hsq : ‖EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)‖ ^ 2 = (5 / 4) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]; simp
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
        linarith)
    have hq_x₀ : q x₀ = (multipolarProfile a β x₀)⁻¹ := by
      have h1' : (φ : E3 → ℝ) x₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
      simp only [q, h1', one_div]
    have hq_y₁ : q (x₀ + EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)) = 0 := by
      have hdist : (1 : ℝ) ≤ dist (x₀ + EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)) x₀ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        have hsingle : ‖EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)‖ = 5 / 4 := by
          have hsq : ‖EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)‖ ^ 2 = (5 / 4) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]; simp
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
        linarith
      have h0' : (φ : E3 → ℝ) (x₀ + EuclideanSpace.single (0 : Fin 3) (5 / 4 : ℝ)) = 0 :=
        χ.zero_of_le_dist hdist
      simp [q, h0']
    rw [hq_x₀, hq_y₁] at hconst
    exact (inv_pos.mpr (multipolarProfile_pos a β
      (hball_disjoint x₀ (mem_ball_self (by norm_num))))).ne' hconst
  exact ⟨a, μ, β, φ, hdim, h1, h2, gaussianPoles_injective, hrem_pos, hrep, by linarith⟩

end DivFRightCounterexample

/-! ### Counterexamples to omitted `β²` (`L383–386`) and compact-set Hardy (`L412–440`) -/

section LaplacianAndCompactHardyCounterexamples

private lemma norm_single_one_one_E3 : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma integral_sq_norm_locWeakGrad_one_eq_zero (K : Set E3) :
    (∫ x in K, ‖locWeakGrad (⊤ : Opens E3) (fun _ : E3 ↦ (1 : ℝ)) x‖ ^ 2 ∂volume) = 0 := by
  have hgrad : locWeakGrad (⊤ : Opens E3) (fun _ : E3 ↦ (1 : ℝ)) =ᵐ[volume] 0 := by
    simpa only [EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
      locWeakGrad_const_ae (⊤ : Opens E3) (1 : ℝ)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hgrad] with x hx
  rw [hx]
  simp

private lemma volume_real_closedBall_three_half_pos :
    0 < volume.real (closedBall (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) (1 / 2)) := by
  set c₀ : E3 := EuclideanSpace.single (0 : Fin 3) (3 : ℝ)
  have hball_pos : 0 < volume (ball c₀ (1 / 2)) := Metric.measure_ball_pos volume c₀ (by norm_num)
  have hK_pos : 0 < volume (closedBall c₀ (1 / 2)) :=
    hball_pos.trans_le (measure_mono ball_subset_closedBall)
  exact ENNReal.toReal_pos hK_pos.ne' measure_closedBall_lt_top.ne

private lemma closedBall_three_half_dist_bounds {x : E3}
    (hx : x ∈ closedBall (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) (1 / 2)) :
    (5 / 2 : ℝ) ≤ ⟪x - gaussianPoles 0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ ∧
      (3 / 2 : ℝ) ≤ ⟪x - gaussianPoles 1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ ∧
      0 < ‖x - gaussianPoles 0‖ ^ 2 ∧
      ‖x - gaussianPoles 0‖ ^ 2 ≤ (7 / 2) ^ 2 ∧
      (5 / 2 : ℝ) ≤ ‖x - gaussianPoles 0‖ ∧
      ‖x - gaussianPoles 0‖ ≤ 7 / 2 ∧
      (3 / 2 : ℝ) ≤ ‖x - gaussianPoles 1‖ ∧
      ‖x - gaussianPoles 1‖ ≤ 5 / 2 ∧
      |⟪x - gaussianPoles 0, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ| ≤ 1 / 2 ∧
      |⟪x - gaussianPoles 1, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ| ≤ 1 / 2 := by
  set c₀ : E3 := EuclideanSpace.single (0 : Fin 3) (3 : ℝ)
  set e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e₁ : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hdist : ‖x - c₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm, c₀] using hx
  have hc₀_e₀ : c₀ = (3 : ℝ) • e₀ := by
    ext i
    fin_cases i <;> simp [c₀, e₀]
  have ha0 : gaussianPoles 0 = 0 := rfl
  have ha1 : gaussianPoles 1 = e₀ := rfl
  have hip0_c₀ : ⟪c₀, e₀⟫_ℝ = 3 := by simp [PiLp.inner_apply, c₀, e₀]
  have hip_xc0_e0 : |⟪x - c₀, e₀⟫_ℝ| ≤ 1 / 2 := by
    calc |⟪x - c₀, e₀⟫_ℝ| ≤ ‖x - c₀‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 / 2) * 1 := by
        rw [norm_single_zero_one_E3]; exact mul_le_mul_of_nonneg_right hdist zero_le_one
      _ = 1 / 2 := mul_one _
  have hip0_ge : (5 / 2 : ℝ) ≤ ⟪x - gaussianPoles 0, e₀⟫_ℝ := by
    have hsplit : x - gaussianPoles 0 = (x - c₀) + c₀ := by rw [ha0]; abel
    rw [hsplit, inner_add_left, hip0_c₀]
    linarith [(abs_le.mp hip_xc0_e0).1]
  have hce : c₀ - e₀ = (2 : ℝ) • e₀ := by
    rw [hc₀_e₀]
    module
  have hip1_ge : (3 / 2 : ℝ) ≤ ⟪x - gaussianPoles 1, e₀⟫_ℝ := by
    have hsplit : x - gaussianPoles 1 = (x - c₀) + (2 : ℝ) • e₀ := by
      rw [ha1, ← hce]; abel
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_single_zero_one_E3]
    linarith [(abs_le.mp hip_xc0_e0).1]
  have hn0_ge : (5 / 2 : ℝ) ≤ ‖x - gaussianPoles 0‖ := by
    calc (5 / 2 : ℝ) ≤ ⟪x - gaussianPoles 0, e₀⟫_ℝ := hip0_ge
      _ ≤ |⟪x - gaussianPoles 0, e₀⟫_ℝ| := le_abs_self _
      _ ≤ ‖x - gaussianPoles 0‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖x - gaussianPoles 0‖ := by rw [norm_single_zero_one_E3, mul_one]
  have hn0_le : ‖x - gaussianPoles 0‖ ≤ 7 / 2 := by
    have hsplit : x - gaussianPoles 0 = (x - c₀) + (3 : ℝ) • e₀ := by
      rw [ha0, ← hc₀_e₀]; abel
    calc ‖x - gaussianPoles 0‖ ≤ ‖x - c₀‖ + ‖(3 : ℝ) • e₀‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖x - c₀‖ + 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_zero_one_E3, mul_one]
      _ ≤ 7 / 2 := by linarith
  have hn1_ge : (3 / 2 : ℝ) ≤ ‖x - gaussianPoles 1‖ := by
    calc (3 / 2 : ℝ) ≤ ⟪x - gaussianPoles 1, e₀⟫_ℝ := hip1_ge
      _ ≤ |⟪x - gaussianPoles 1, e₀⟫_ℝ| := le_abs_self _
      _ ≤ ‖x - gaussianPoles 1‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖x - gaussianPoles 1‖ := by rw [norm_single_zero_one_E3, mul_one]
  have hn1_le : ‖x - gaussianPoles 1‖ ≤ 5 / 2 := by
    have hsplit : x - gaussianPoles 1 = (x - c₀) + (2 : ℝ) • e₀ := by
      rw [ha1, ← hce]; abel
    calc ‖x - gaussianPoles 1‖ ≤ ‖x - c₀‖ + ‖(2 : ℝ) • e₀‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖x - c₀‖ + 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_zero_one_E3, mul_one]
      _ ≤ 5 / 2 := by linarith
  have hip_xc0_e1 : |⟪x - c₀, e₁⟫_ℝ| ≤ 1 / 2 := by
    calc |⟪x - c₀, e₁⟫_ℝ| ≤ ‖x - c₀‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 / 2) * 1 := by
          rw [norm_single_one_one_E3]; exact mul_le_mul_of_nonneg_right hdist zero_le_one
      _ = 1 / 2 := mul_one _
  have hip0_e1 : |⟪x - gaussianPoles 0, e₁⟫_ℝ| ≤ 1 / 2 := by
    have hsplit : x - gaussianPoles 0 = (x - c₀) + c₀ := by rw [ha0]; abel
    have horth : ⟪c₀, e₁⟫_ℝ = 0 := by simp [PiLp.inner_apply, c₀, e₁]
    rw [hsplit, inner_add_left, horth, add_zero]
    exact hip_xc0_e1
  have hip1_e1 : |⟪x - gaussianPoles 1, e₁⟫_ℝ| ≤ 1 / 2 := by
    have hsplit : x - gaussianPoles 1 = (x - c₀) + (c₀ - e₀) := by rw [ha1]; abel
    have horth : ⟪c₀ - e₀, e₁⟫_ℝ = 0 := by simp [PiLp.inner_apply, c₀, e₀, e₁]
    rw [hsplit, inner_add_left, horth, add_zero]
    exact hip_xc0_e1
  refine ⟨hip0_ge, hip1_ge, by positivity, ?_, hn0_ge, hn0_le, hn1_ge, hn1_le, hip0_e1, hip1_e1⟩
  exact pow_le_pow_left₀ (norm_nonneg _) hn0_le 2

/-- **Counterexample to the omitted `β²` factor in `main.tex` L383–386:** on
`EuclideanSpace ℝ (Fin 3)` with distinct poles `gaussianPoles` (`n = 2`) and critical exponent
`β = (3 - 2) / 2 = 1 / 2`, at `x₀ = EuclideanSpace.single 1 3 ∉ Set.range a` we have
`0 < V(x₀)` and `-(Δf / f)(x₀) = (1 / 4) * V(x₀) ≠ V(x₀)`. -/
theorem counterexample_neg_laplacian_div_eq_potential_printed :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (x₀ : EuclideanSpace ℝ (Fin 3)),
      3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      Function.Injective a ∧
      x₀ ∉ Set.range a ∧
      0 < multipolarPotential a x₀ ∧
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (∇ (multipolarProfile a
            (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2) / 2))) x₀ :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) /
          multipolarProfile a
            (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2) / 2) x₀) ≠
        multipolarPotential a x₀ := by
  let a : Fin 2 → E3 := gaussianPoles
  let x₀ : E3 := EuclideanSpace.single (1 : Fin 3) (3 : ℝ)
  have hdim : 3 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]
  have hx₀_notin : x₀ ∉ Set.range a := by
    rintro ⟨i, hi⟩
    have hcoord := congrArg (fun v : E3 ↦ v (1 : Fin 3)) hi
    fin_cases i
    · change (0 : E3) (1 : Fin 3) = x₀ (1 : Fin 3) at hcoord
      simp [x₀] at hcoord
    · change gaussianPoles 1 (1 : Fin 3) = x₀ (1 : Fin 3) at hcoord
      simp [gaussianPoles, x₀] at hcoord
  have hV_pos : 0 < multipolarPotential a x₀ :=
    multipolarPotential_pos_of_ne (i := 0) (j := 1)
      (fun h ↦ absurd (gaussianPoles_injective h) (by decide)) hx₀_notin
  have hlap := neg_trace_fderiv_gradient_multipolarProfile_div_eq (by decide : 1 ≤ 2) a hx₀_notin
  rw [finrank_euclideanSpace_fin] at hlap
  norm_num at hlap
  refine ⟨a, x₀, hdim, gaussianPoles_injective, hx₀_notin, hV_pos, ?_⟩
  rw [finrank_euclideanSpace_fin]
  norm_num
  rw [hlap]
  linarith

/-- **Counterexample to the compact-set Hardy bound on `F_j` (`main.tex` L412–418):** on
`EuclideanSpace ℝ (Fin 3)` with unit weight `μ = 1` (`HypothesisH1`, `HypothesisH2` with
`K_μ = C_μ = 0`), distinct poles `gaussianPoles` (`n = 2`), critical exponent `β = 1 / 2`,
unit coordinate direction `e = e₀`, and compact ball `K = closedBall (3 • e₀) (1 / 2)`, we have
`∇√μ = 0` a.e. so the printed Hardy right-hand side vanishes while `0 < ∫_K |⟪F, e⟫| dx`. -/
theorem counterexample_compact_hardy_field_printed :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3) → ℝ) (β : ℝ)
      (e : EuclideanSpace ℝ (Fin 3)) (K : Set (EuclideanSpace ℝ (Fin 3))),
      3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      HypothesisH1 μ ∧
      HypothesisH2 μ a β 0 0 ∧
      Function.Injective a ∧
      ‖e‖ = 1 ∧
      IsCompact K ∧
      (2 * β * 2 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2)) *
          √(∫ x in K, ‖locWeakGrad (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
            (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) *
          √(∫ x in K, μ x ∂volume) <
        ∫ x in K, |⟪multipolarField μ a β x, e⟫_ℝ| ∂volume := by
  let a : Fin 2 → E3 := gaussianPoles
  let μ : E3 → ℝ := fun _ ↦ 1
  let β : ℝ := canaleBeta (Module.finrank ℝ E3) 2 0
  let e : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let K : Set E3 := closedBall (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) (1 / 2)
  have hdim : 3 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]
  have h1 : HypothesisH1 μ := hypothesisH1_const_one
  have h2 : HypothesisH2 μ a β 0 0 := hypothesisH2_const_one hdim a β
  have hβ : β = 1 / 2 := by dsimp [β]; rw [canaleBeta_def, finrank_euclideanSpace_fin]; norm_num
  have hK : IsCompact K := isCompact_closedBall _ _
  have hlhs_zero :
      (2 * β * 2 / ((Module.finrank ℝ E3 : ℝ) - 2)) *
          √(∫ x in K, ‖locWeakGrad (⊤ : Opens E3) (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) *
          √(∫ x in K, μ x ∂volume) = 0 := by
    have hsqrt1 : (fun y : E3 ↦ √(μ y)) = fun _ : E3 ↦ (1 : ℝ) := by
      ext; exact Real.sqrt_one
    rw [hsqrt1, integral_sq_norm_locWeakGrad_one_eq_zero K, Real.sqrt_zero, mul_zero, zero_mul]
  have hpt_lower : ∀ x ∈ K, (5 / 49 : ℝ) ≤ |⟪multipolarField μ a β x, e⟫_ℝ| := by
    intro x hx
    obtain ⟨hip0, hip1, hn0_sq_pos, hn0_sq_le, _, _, _, _, _, _⟩ :=
      closedBall_three_half_dist_bounds hx
    have hval : ⟪multipolarField μ a β x, e⟫_ℝ =
        (β / ‖x - a 0‖ ^ 2) * ⟪x - a 0, e⟫_ℝ + (β / ‖x - a 1‖ ^ 2) * ⟪x - a 1, e⟫_ℝ := by
      rw [multipolarField_def, Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      simp [μ]
    have ht0 : (5 / 49 : ℝ) ≤ (β / ‖x - a 0‖ ^ 2) * ⟪x - a 0, e⟫_ℝ := by
      rw [hβ]
      have hdiv : (1 / 2 : ℝ) / (7 / 2) ^ 2 ≤ (1 / 2 : ℝ) / ‖x - a 0‖ ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hn0_sq_pos hn0_sq_le
      calc (5 / 49 : ℝ) = ((1 / 2 : ℝ) / (7 / 2) ^ 2) * (5 / 2) := by norm_num
        _ ≤ ((1 / 2 : ℝ) / ‖x - a 0‖ ^ 2) * ⟪x - a 0, e⟫_ℝ :=
            mul_le_mul hdiv hip0 (by norm_num) (div_nonneg (by norm_num) hn0_sq_pos.le)
    have ht1 : 0 ≤ (β / ‖x - a 1‖ ^ 2) * ⟪x - a 1, e⟫_ℝ :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    calc (5 / 49 : ℝ) ≤ ⟪multipolarField μ a β x, e⟫_ℝ := by rw [hval]; linarith
      _ ≤ |⟪multipolarField μ a β x, e⟫_ℝ| := le_abs_self _
  have hint_const : IntegrableOn (fun _ : E3 ↦ (5 / 49 : ℝ)) K volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have hint_rhs : IntegrableOn (fun x : E3 ↦ |⟪multipolarField μ a β x, e⟫_ℝ|) K volume :=
    ((locallyIntegrable_multipolarField_inner hdim h1.1 (h1.2.1.mono fun _ h ↦ h.le) h1.2.2.1
      a β e).integrableOn_isCompact hK).norm
  have hmono := setIntegral_mono_on hint_const hint_rhs hK.measurableSet hpt_lower
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hrhs_pos : 0 < ∫ x in K, |⟪multipolarField μ a β x, e⟫_ℝ| ∂volume :=
    lt_of_lt_of_le (mul_pos volume_real_closedBall_three_half_pos (by norm_num)) hmono
  exact ⟨a, μ, β, e, K, hdim, h1, h2, gaussianPoles_injective, norm_single_zero_one_E3, hK,
    by linarith [hlhs_zero]⟩

/-- **Counterexample to the compact-set Hardy bound on `∂_j F_j` (`main.tex` L429–440):** on
`EuclideanSpace ℝ (Fin 3)` with unit weight `μ = 1`, distinct poles `gaussianPoles`, critical
exponent `β = 1 / 2`, unit direction `e = e₁`, and compact ball `K = closedBall (3 • e₀) (1 / 2)`,
we have `∇√μ = 0` a.e. so the printed right-hand side vanishes while
`0 < ∫_K |multipolarFieldCoordDeriv μ a β e x| dx`. -/
theorem counterexample_compact_hardy_coordDeriv_printed :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (μ : EuclideanSpace ℝ (Fin 3) → ℝ) (β : ℝ)
      (e : EuclideanSpace ℝ (Fin 3)) (K : Set (EuclideanSpace ℝ (Fin 3))),
      3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      HypothesisH1 μ ∧
      HypothesisH2 μ a β 0 0 ∧
      Function.Injective a ∧
      ‖e‖ = 1 ∧
      IsCompact K ∧
      (3 * β * 2 / (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2) ^ 2 / 4)) *
          (∫ x in K, ‖locWeakGrad (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
            (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) +
        2 * β * ∑ i : Fin 2,
          √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) *
            √(∫ x in K, ‖locWeakGrad (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
              (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) <
        ∫ x in K, |multipolarFieldCoordDeriv μ a β e x| ∂volume := by
  let a : Fin 2 → E3 := gaussianPoles
  let μ : E3 → ℝ := fun _ ↦ 1
  let β : ℝ := canaleBeta (Module.finrank ℝ E3) 2 0
  let e : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let K : Set E3 := closedBall (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) (1 / 2)
  have hdim : 3 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]
  have h1 : HypothesisH1 μ := hypothesisH1_const_one
  have h2 : HypothesisH2 μ a β 0 0 := hypothesisH2_const_one hdim a β
  have hβ : β = 1 / 2 := by dsimp [β]; rw [canaleBeta_def, finrank_euclideanSpace_fin]; norm_num
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsqrt1 : (fun y : E3 ↦ √(μ y)) = fun _ : E3 ↦ (1 : ℝ) := by
    ext; exact Real.sqrt_one
  have hlhs_zero :
      (3 * β * 2 / (((Module.finrank ℝ E3 : ℝ) - 2) ^ 2 / 4)) *
          (∫ x in K, ‖locWeakGrad (⊤ : Opens E3) (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) +
        2 * β * ∑ i : Fin 2,
          √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) *
            √(∫ x in K, ‖locWeakGrad (⊤ : Opens E3) (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) = 0 := by
    rw [hsqrt1, integral_sq_norm_locWeakGrad_one_eq_zero K, Real.sqrt_zero]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
  have hgrad : locWeakGrad (⊤ : Opens E3) (fun _ : E3 ↦ (1 : ℝ)) =ᵐ[volume] 0 := by
    simpa only [EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
      locWeakGrad_const_ae (⊤ : Opens E3) (1 : ℝ)
  have hae_lower : (fun _ : E3 ↦ (4 / 63 : ℝ)) ≤ᵐ[volume.restrict K]
      fun x : E3 ↦ |multipolarFieldCoordDeriv μ a β e x| := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hgrad] with x hx hg0
    obtain ⟨_, _, _, _, hn0_ge, hn0_le, hn1_ge, hn1_le, hip0_e1, hip1_e1⟩ :=
      closedBall_three_half_dist_bounds hx
    have hterm : ∀ i : Fin 2,
        (3 / 2 : ℝ) ≤ ‖x - a i‖ → ‖x - a i‖ ≤ 7 / 2 → |⟪x - a i, e⟫_ℝ| ≤ 1 / 2 →
          (2 / 63 : ℝ) ≤ (β / ‖x - a i‖ ^ 2) *
            ((‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x +
              ⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • locWeakGrad (⊤ : Opens E3)
                (fun y ↦ √(μ y)) x, e⟫_ℝ) := by
      intro i hlo hhi hip
      have hn_sq_lo : (9 / 4 : ℝ) ≤ ‖x - a i‖ ^ 2 := by nlinarith
      have hn_sq_hi : ‖x - a i‖ ^ 2 ≤ 49 / 4 := by nlinarith
      have hip_sq : ⟪x - a i, e⟫_ℝ ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪x - a i, e⟫_ℝ]
      have hratio_le : 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2 ≤ 2 / 9 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hfac_ge : (7 / 9 : ℝ) ≤ 1 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2 := by linarith
      have hpref_ge : (2 / 49 : ℝ) ≤ β / ‖x - a i‖ ^ 2 := by
        rw [hβ, div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      rw [hsqrt1, hg0, Pi.zero_apply, smul_zero, inner_zero_left, mul_zero, add_zero,
        norm_single_one_one_E3]
      simp only [μ, one_pow, mul_one]
      calc (2 / 63 : ℝ) = (2 / 49) * (7 / 9) := by norm_num
        _ ≤ (β / ‖x - a i‖ ^ 2) * (1 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) :=
            mul_le_mul hpref_ge hfac_ge (by norm_num) (by linarith)
    have ht0 := hterm 0 (by linarith) hn0_le hip0_e1
    have ht1 := hterm 1 (by linarith) (by linarith) hip1_e1
    have hval_ge : (4 / 63 : ℝ) ≤ multipolarFieldCoordDeriv μ a β e x := by
      rw [multipolarFieldCoordDeriv_def, Fin.sum_univ_two]
      linarith
    exact hval_ge.trans (le_abs_self _)
  have hint_const : IntegrableOn (fun _ : E3 ↦ (4 / 63 : ℝ)) K volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have hint_rhs : IntegrableOn (fun x : E3 ↦ |multipolarFieldCoordDeriv μ a β e x|) K volume :=
    ((locallyIntegrable_multipolarFieldCoordDeriv hdim h1.1 (h1.2.1.mono fun _ h ↦ h.le) h1.2.2.1
      a β e).integrableOn_isCompact hK).norm
  have hmono := integral_mono_ae hint_const hint_rhs hae_lower
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hrhs_pos : 0 < ∫ x in K, |multipolarFieldCoordDeriv μ a β e x| ∂volume :=
    lt_of_lt_of_le (mul_pos volume_real_closedBall_three_half_pos (by norm_num)) hmono
  exact ⟨a, μ, β, e, K, hdim, h1, h2, gaussianPoles_injective, norm_single_one_one_E3, hK,
    by linarith [hlhs_zero]⟩

end LaplacianAndCompactHardyCounterexamples

/-! ### Two-dimensional failure on `EuclideanSpace ℝ (Fin 2)` -/

section TwoDimFailure

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma multipolarPotential_ge_four_div_nine_rpow {a : Fin 2 → E2} (hab : a 0 ≠ a 1)
    {x : E2} (hx : x ∈ ball (a 0) (‖a 0 - a 1‖ / 2)) :
    (4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ) ≤ multipolarPotential a x := by
  set δ : ℝ := ‖a 0 - a 1‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.2 hab)
  by_cases hx0 : x = a 0
  · subst hx0
    rw [sub_self, norm_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), mul_zero]
    exact multipolarPotential_nonneg a _
  · have hpos0 : 0 < ‖x - a 0‖ := norm_sub_pos_iff.2 hx0
    have hlt0 : ‖x - a 0‖ < δ := by simpa [mem_ball, dist_eq_norm, δ] using hx
    have hab_eq : ‖a 0 - a 1‖ = 2 * δ := by dsimp [δ]; ring
    have hpos1 : 0 < ‖x - a 1‖ := by
      have htri : ‖a 0 - a 1‖ ≤ ‖x - a 0‖ + ‖x - a 1‖ := by
        calc ‖a 0 - a 1‖ = ‖(a 0 - x) + (x - a 1)‖ := by congr 1; abel
          _ ≤ ‖a 0 - x‖ + ‖x - a 1‖ := norm_add_le _ _
          _ = ‖x - a 0‖ + ‖x - a 1‖ := by rw [norm_sub_rev]
      linarith
    have hlt1 : ‖x - a 1‖ < 3 * δ := by
      calc ‖x - a 1‖ = ‖(x - a 0) + (a 0 - a 1)‖ := by congr 1; abel
        _ ≤ ‖x - a 0‖ + ‖a 0 - a 1‖ := norm_add_le _ _
        _ < δ + 2 * δ := by linarith
        _ = 3 * δ := by ring
    have hsq1 : ‖x - a 1‖ ^ 2 ≤ 9 * δ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hlt1.le 2
      linarith
    rw [multipolarPotential_two, hab_eq, show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg hpos0.le, Real.rpow_natCast]
    calc (4 / 9 : ℝ) * (‖x - a 0‖ ^ 2)⁻¹
        = (2 * δ) ^ 2 / (‖x - a 0‖ ^ 2 * (9 * δ ^ 2)) := by field_simp [hδ.ne']; ring
      _ ≤ (2 * δ) ^ 2 / (‖x - a 0‖ ^ 2 * ‖x - a 1‖ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsq1 (by positivity))

private lemma not_integrableOn_norm_sub_rpow_neg_two_ball (a₀ : E2) {R : ℝ} (hR : 0 < R) :
    ¬ IntegrableOn (fun x : E2 ↦ ‖x - a₀‖ ^ (-2 : ℝ)) (ball a₀ R) volume := by
  have _ : Nontrivial E2 :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  intro hint
  have hpres := measurePreserving_add_right (volume : Measure E2) a₀
  have hemb := (MeasurableEquiv.addRight a₀ : E2 ≃ᵐ E2).measurableEmbedding
  have hpre : (fun z : E2 ↦ z + a₀) ⁻¹' ball a₀ R = ball (0 : E2) R := by
    ext z; simp [mem_ball]
  have hint0 : IntegrableOn (fun z : E2 ↦ ‖z‖ ^ (-2 : ℝ)) (ball (0 : E2) R) volume := by
    have hcomp := (hpres.integrableOn_comp_preimage hemb).mpr hint
    rw [hpre] at hcomp
    exact hcomp.congr_fun_ae (Eventually.of_forall fun z ↦ by simp)
  have hlt := (integrableOn_norm_rpow_ball_iff (E := E2) (mu := volume) hR).mp hint0
  rw [finrank_euclideanSpace_fin] at hlt
  norm_num at hlt

/-- **Two-dimensional local non-integrability of `multipolarPotential` against `C_c^∞(ℝ²)`:**
for any two distinct poles `a 0 ≠ a 1` in `EuclideanSpace ℝ (Fin 2)`, there exists a smooth
compactly supported test function `φ ∈ 𝓓(⊤, ℝ)` such that `x ↦ multipolarPotential a x * φ(x)²`
is not integrable on `ℝ²`. -/
theorem exists_testFunction_not_integrable_multipolarPotential_mul_sq
    {a : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hab : a 0 ≠ a 1) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
      ¬ Integrable (fun x ↦ multipolarPotential a x *
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2) volume := by
  set δ : ℝ := ‖a 0 - a 1‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.2 hab)
  let χ₀ : ContDiffBump (a 0) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ : 𝓓((⊤ : Opens E2), ℝ) := ⟨χ₀, χ₀.contDiff, χ₀.hasCompactSupport, subset_univ _⟩
  refine ⟨φ, fun hint ↦ not_integrableOn_norm_sub_rpow_neg_two_ball (a 0) (half_pos hδ) ?_⟩
  have hint_ball : IntegrableOn
      (fun x : E2 ↦ multipolarPotential a x * (φ : E2 → ℝ) x ^ 2)
      (ball (a 0) (δ / 2)) volume := hint.integrableOn
  have hm : AEStronglyMeasurable (fun x : E2 ↦ (4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ))
      (volume.restrict (ball (a 0) (δ / 2))) :=
    (measurable_const.mul
      (((continuous_id.sub continuous_const).norm.measurable).pow_const (-2))).aestronglyMeasurable
  have hint_scaled : IntegrableOn (fun x : E2 ↦ (4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ))
      (ball (a 0) (δ / 2)) volume := by
    refine hint_ball.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hφ1 : (φ : E2 → ℝ) x = 1 :=
      χ₀.one_of_mem_closedBall (ball_subset_closedBall hx)
    rw [hφ1, one_pow, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact multipolarPotential_ge_four_div_nine_rpow hab
      (ball_subset_ball (half_lt_self hδ).le hx)
  exact (hint_scaled.const_mul (9 / 4 : ℝ)).congr
    (Eventually.of_forall fun x ↦ by dsimp; ring)

private def unitPoleBumpE2 : ContDiffBump (0 : E2) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma integral_norm_fderiv_scaled_bump_sq_eq (a₀ : E2) {r : ℝ} (hr : 0 < r) :
    (∫ x : E2, ‖fderiv ℝ (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (r⁻¹ • (y - a₀))) x‖ ^ 2
        ∂volume) =
      ∫ z : E2, ‖fderiv ℝ (unitPoleBumpE2 : E2 → ℝ) z‖ ^ 2 ∂volume := by
  let g : E2 → ℝ := fun z ↦ (unitPoleBumpE2 : E2 → ℝ) (r⁻¹ • z)
  have hfderiv_trans : ∀ x : E2,
      fderiv ℝ (fun y : E2 ↦ g (y - a₀)) x = fderiv ℝ g (x - a₀) := by
    intro x
    have hsub : (fun y : E2 ↦ g (y - a₀)) = fun y ↦ g (y + -a₀) := by
      ext y; rw [sub_eq_add_neg]
    rw [hsub, fderiv_comp_add_right (-a₀), ← sub_eq_add_neg]
  have hpres : MeasurePreserving (MeasurableEquiv.subRight a₀ : E2 ≃ᵐ E2) volume volume :=
    measurePreserving_sub_right (volume : Measure E2) a₀
  have htrans : (∫ x : E2, ‖fderiv ℝ (fun y : E2 ↦ g (y - a₀)) x‖ ^ 2 ∂volume) =
      ∫ z : E2, ‖fderiv ℝ g z‖ ^ 2 ∂volume := by
    simp_rw [hfderiv_trans]
    exact hpres.integral_comp' (fun z ↦ ‖fderiv ℝ g z‖ ^ 2)
  rw [htrans]
  have hfderiv_scale : ∀ z : E2,
      ‖fderiv ℝ g z‖ ^ 2 = r⁻¹ ^ 2 * ‖fderiv ℝ (unitPoleBumpE2 : E2 → ℝ) (r⁻¹ • z)‖ ^ 2 := by
    intro z
    dsimp [g]
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow]
  simp_rw [hfderiv_scale]
  rw [integral_const_mul,
    (volume : Measure E2).integral_comp_inv_smul_of_nonneg
      (fun z ↦ ‖fderiv ℝ (unitPoleBumpE2 : E2 → ℝ) z‖ ^ 2) hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

/-- **Two-dimensional failure of any positive Cazacu–Zuazua constant on `C_c^∞(ℝ² \ {a₀, a₁})`:**
for any two distinct poles `a 0 ≠ a 1` in `EuclideanSpace ℝ (Fin 2)` and any `c > 0`, there exists
`φ ∈ 𝓓(⊤, ℝ)` supported away from `Set.range a` with `x ↦ multipolarPotential a x * φ(x)²`
integrable on `ℝ²`, such that `∫ ‖∇ φ‖² < c * ∫ multipolarPotential a · φ²`. -/
theorem exists_testFunction_compl_poles_integral_norm_gradient_sq_lt
    {a : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hab : a 0 ≠ a 1) {c : ℝ} (hc : 0 < c) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
      tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ (Set.range a)ᶜ ∧
        Integrable (fun x ↦ multipolarPotential a x *
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2) volume ∧
        (∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 ∂volume) <
          c * ∫ x, multipolarPotential a x *
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 ∂volume := by
  set δ : ℝ := ‖a 0 - a 1‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.2 hab)
  let χ₀ : ContDiffBump (a 0) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hχ₀_grad_cont : Continuous (∇ (χ₀ : E2 → ℝ)) :=
    (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      ((χ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hχ₀_grad_int : Integrable (fun x : E2 ↦ ‖∇ (χ₀ : E2 → ℝ) x‖ ^ 2) volume :=
    (hχ₀_grad_cont.norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (χ₀.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [_root_.gradient, image_eq_zero_of_notMem_tsupport hnx]))
  set M : ℝ := (∫ x : E2, ‖∇ (χ₀ : E2 → ℝ) x‖ ^ 2 ∂volume) +
    ∫ z : E2, ‖fderiv ℝ (unitPoleBumpE2 : E2 → ℝ) z‖ ^ 2 ∂volume
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  let r : ℕ → ℝ := fun k ↦ (δ / 8) * (2⁻¹ : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_lt : ∀ k, 2 * r k < δ / 2 := fun k ↦ by
    have hpow : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    dsimp [r]; nlinarith
  let A : ℕ → Set E2 := fun k ↦ ball (a 0) (δ / 2) \ closedBall (a 0) (2 * r k)
  let w0 : E2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ))
  let F : ℕ → E2 → ℝ≥0∞ := fun k x ↦ (A k).indicator w0 x
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    fun _ ↦ measurableSet_ball.diff measurableSet_closedBall
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    ((measurable_const.mul
      (((continuous_id.sub continuous_const).norm.measurable).pow_const
        (-2))).ennreal_ofReal).indicator (hA_meas k)
  have hF_mono : Monotone F := by
    intro i j hij x
    have hsub : A i ⊆ A j := fun y hy ↦ ⟨hy.1, fun hcb ↦ hy.2 <|
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) hij) (by positivity))
        zero_le_two) hcb⟩
    by_cases hx : x ∈ A i
    · simp only [F, indicator_of_mem hx, indicator_of_mem (hsub hx), le_rfl]
    · simp only [F, indicator_of_notMem hx, zero_le]
  have hF_sup : ∀ x ∈ ball (a 0) (δ / 2), (⨆ k : ℕ, F k x) = w0 x := by
    intro x hx
    by_cases hx0 : x = a 0
    · subst hx0
      have hw00 : w0 (a 0) = 0 := by simp [w0]
      have hnotA : ∀ k, a 0 ∉ A k :=
        fun k hk ↦ hk.2 (mem_closedBall_self (mul_pos zero_lt_two (hr_pos k)).le)
      simp [F, hnotA, hw00]
    · refine le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ x) ?_
      have hpos0 : 0 < ‖x - a 0‖ := norm_sub_pos_iff.2 hx0
      have htend : Tendsto (fun k : ℕ ↦ 2 * r k) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa [r, mul_assoc] using h1.const_mul (2 * (δ / 8))
      obtain ⟨k₀, hk₀⟩ := (htend.eventually (gt_mem_nhds hpos0)).exists
      have hxAk₀ : x ∈ A k₀ := by
        refine ⟨hx, fun hcb ↦ ?_⟩
        rw [mem_closedBall, dist_eq_norm] at hcb
        linarith
      exact le_iSup_of_le k₀ (by simp [F, hxAk₀])
  have hsup_top : (⨆ k : ℕ, ∫⁻ x in ball (a 0) (δ / 2), F k x ∂volume) = ⊤ := by
    rw [← lintegral_iSup hF_meas hF_mono,
      setLIntegral_congr_fun measurableSet_ball (fun x hx ↦ hF_sup x hx)]
    by_contra hne_top
    refine not_integrableOn_norm_sub_rpow_neg_two_ball (a 0) (half_pos hδ) ?_
    have hint49 : IntegrableOn (fun x : E2 ↦ (4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ))
        (ball (a 0) (δ / 2)) volume := by
      refine ⟨(measurable_const.mul
        (((continuous_id.sub continuous_const).norm.measurable).pow_const
          (-2))).aestronglyMeasurable, ?_⟩
      change ∫⁻ x in ball (a 0) (δ / 2),
        ‖(4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ)‖ₑ ∂volume < ⊤
      have heq : (fun x : E2 ↦ ‖(4 / 9 : ℝ) * ‖x - a 0‖ ^ (-2 : ℝ)‖ₑ) = w0 := by
        ext x
        exact Real.eNorm_eq_ofReal (mul_nonneg (by positivity)
          (Real.rpow_nonneg (norm_nonneg _) _))
      rw [heq]
      exact lt_top_iff_ne_top.mpr hne_top
    exact (hint49.const_mul (9 / 4 : ℝ)).congr
      (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hlt_sup : ENNReal.ofReal (M / c + 1) <
      ⨆ k : ℕ, ∫⁻ x in ball (a 0) (δ / 2), F k x ∂volume := by
    rw [hsup_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_sup
  set ε : ℝ := r k
  have hε : 0 < ε := hr_pos k
  have h2ε : 2 * ε < δ / 2 := hr_lt k
  let θ : E2 → ℝ := fun x ↦ 1 - (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (x - a 0))
  let u_ε : E2 → ℝ := fun x ↦ (χ₀ : E2 → ℝ) x * θ x
  have hθ_smooth : ContDiff ℝ ∞ θ :=
    contDiff_const.sub (unitPoleBumpE2.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul ε⁻¹))
  have hu_smooth : ContDiff ℝ ∞ u_ε := χ₀.contDiff.mul hθ_smooth
  have hu_cpt : HasCompactSupport u_ε := χ₀.hasCompactSupport.mul_right
  let φ : 𝓓((⊤ : Opens E2), ℝ) := ⟨u_ε, hu_smooth, hu_cpt, subset_univ _⟩
  have hsupp_ann : tsupport u_ε ⊆ closedBall (a 0) δ \ ball (a 0) ε := by
    refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩)
      (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
    · by_contra hx_out
      rw [mem_closedBall, not_le] at hx_out
      exact hx (by simp [u_ε, χ₀.zero_of_le_dist hx_out.le])
    · intro hx_in
      have hlt1 : ‖ε⁻¹ • (x - a 0)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
        have hlt_ε : ‖x - a 0‖ < ε := by simpa [mem_ball, dist_eq_norm] using hx_in
        exact (inv_mul_le_iff₀ hε).2 (by linarith)
      have hb1 : (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (x - a 0)) = 1 :=
        unitPoleBumpE2.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hlt1)
      exact hx (by simp [u_ε, θ, hb1])
  have htsupp : tsupport (φ : E2 → ℝ) ⊆ (Set.range a)ᶜ := by
    intro x hx hmem
    have hx_ann := hsupp_ann hx
    rcases hmem with ⟨i, rfl⟩
    fin_cases i
    · exact hx_ann.2 (mem_ball_self hε)
    · have hdist : dist (a 1) (a 0) = 2 * δ := by
        rw [dist_eq_norm, norm_sub_rev]; dsimp [δ]; ring
      have hle : dist (a 1) (a 0) ≤ δ := mem_closedBall.mp hx_ann.1
      linarith
  have hint_pot : Integrable (fun x ↦ multipolarPotential a x * (φ : E2 → ℝ) x ^ 2) volume := by
    set B : ℝ := 2 * ((2 : ℝ) - 1) * ((ε ^ 2)⁻¹ + (δ ^ 2)⁻¹)
    have hdom : Integrable (fun x : E2 ↦ B * u_ε x ^ 2) volume :=
      ((hu_smooth.continuous.pow 2).integrable_of_hasCompactSupport
        (hu_cpt.comp_left (zero_pow two_ne_zero))).const_mul B
    have hm : AEStronglyMeasurable
        (fun x : E2 ↦ multipolarPotential a x * (φ : E2 → ℝ) x ^ 2) volume :=
      (measurable_multipolarPotential a).aestronglyMeasurable.mul
        (hu_smooth.continuous.pow 2).aestronglyMeasurable
    refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
    change ‖multipolarPotential a x * u_ε x ^ 2‖ ≤ B * u_ε x ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))]
    by_cases hx : x ∈ tsupport u_ε
    · have hx_ann := hsupp_ann hx
      have hx0_ge : ε ≤ ‖x - a 0‖ := by
        have hnot : ¬ dist x (a 0) < ε := hx_ann.2
        simpa [dist_eq_norm] using not_lt.mp hnot
      have hx1_ge : δ ≤ ‖x - a 1‖ := by
        have hx0_le : ‖x - a 0‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hx_ann.1
        have htri : 2 * δ ≤ ‖x - a 0‖ + ‖x - a 1‖ := by
          calc 2 * δ = ‖a 0 - a 1‖ := by dsimp [δ]; ring
            _ = ‖(a 0 - x) + (x - a 1)‖ := by congr 1; abel
            _ ≤ ‖a 0 - x‖ + ‖x - a 1‖ := norm_add_le _ _
            _ = ‖x - a 0‖ + ‖x - a 1‖ := by rw [norm_sub_rev]
        linarith
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc multipolarPotential a x
          ≤ 2 * ((2 : ℝ) - 1) * ∑ i : Fin 2, (‖x - a i‖ ^ 2)⁻¹ :=
            multipolarPotential_le_two_mul_pred_sum_inv_sq a x
        _ = 2 * ((2 : ℝ) - 1) * ((‖x - a 0‖ ^ 2)⁻¹ + (‖x - a 1‖ ^ 2)⁻¹) := by
            rw [Fin.sum_univ_two]
        _ ≤ B := by dsimp [B]; gcongr
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hgrad_le_pt : ∀ x : E2,
      ‖∇ (φ : E2 → ℝ) x‖ ^ 2 ≤ ‖∇ (χ₀ : E2 → ℝ) x‖ ^ 2 +
        ‖fderiv ℝ (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) x‖ ^ 2 := by
    intro x
    by_cases hx_in : x ∈ ball (a 0) (δ / 2)
    · have hev : (φ : E2 → ℝ) =ᶠ[𝓝 x] θ := by
        filter_upwards [isOpen_ball.mem_nhds hx_in] with y hy
        change (χ₀ : E2 → ℝ) y * θ y = θ y
        rw [χ₀.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
      have hfn : ‖∇ (φ : E2 → ℝ) x‖ =
          ‖fderiv ℝ (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) x‖ := by
        rw [norm_gradient_eq_norm_fderiv, hev.fderiv_eq]
        dsimp [θ]
        rw [fderiv_const_sub, norm_neg]
      rw [hfn]
      linarith [sq_nonneg ‖∇ (χ₀ : E2 → ℝ) x‖]
    · have hx_out : x ∈ (closedBall (a 0) (2 * ε))ᶜ :=
        fun hcb ↦ hx_in (closedBall_subset_ball h2ε hcb)
      have hev : (φ : E2 → ℝ) =ᶠ[𝓝 x] (χ₀ : E2 → ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx_out] with y hy
        change (χ₀ : E2 → ℝ) y * θ y = (χ₀ : E2 → ℝ) y
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hy
        have hdist : 2 ≤ dist (ε⁻¹ • (y - a 0)) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
          exact (le_inv_mul_iff₀ hε).2 (by linarith)
        simp [θ, unitPoleBumpE2.zero_of_le_dist hdist]
      have hfn : ∇ (φ : E2 → ℝ) x = ∇ (χ₀ : E2 → ℝ) x := by
        rw [_root_.gradient, _root_.gradient, hev.fderiv_eq]
      rw [hfn]
      linarith [sq_nonneg ‖fderiv ℝ (fun y : E2 ↦
        (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) x‖]
  have hgrad_int : Integrable (fun x : E2 ↦ ‖∇ (φ : E2 → ℝ) x‖ ^ 2) volume := by
    have hcont : Continuous (∇ (φ : E2 → ℝ)) :=
      (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
        ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (φ.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [_root_.gradient, image_eq_zero_of_notMem_tsupport hnx]))
  have hb_scaled_int : Integrable (fun x : E2 ↦
      ‖fderiv ℝ (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) x‖ ^ 2) volume := by
    have hs : ContDiff ℝ 1 (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) :=
      (unitPoleBumpE2.contDiff (n := 1)).comp
        ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
    have hcpt : HasCompactSupport
        (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) := by
      refine .of_support_subset_isCompact (isCompact_closedBall (a 0) (2 * ε)) fun y hy ↦ ?_
      by_contra hny
      rw [mem_closedBall, dist_eq_norm, not_le] at hny
      have hdist : 2 ≤ dist (ε⁻¹ • (y - a 0)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
        exact (le_inv_mul_iff₀ hε).2 (by linarith)
      exact hy (unitPoleBumpE2.zero_of_le_dist hdist)
    exact ((hs.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (hcpt.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
  have hdirichlet_le : (∫ x : E2, ‖∇ (φ : E2 → ℝ) x‖ ^ 2 ∂volume) ≤ M := by
    calc (∫ x : E2, ‖∇ (φ : E2 → ℝ) x‖ ^ 2 ∂volume)
        ≤ ∫ x : E2, (‖∇ (χ₀ : E2 → ℝ) x‖ ^ 2 +
            ‖fderiv ℝ (fun y : E2 ↦ (unitPoleBumpE2 : E2 → ℝ) (ε⁻¹ • (y - a 0))) x‖ ^ 2)
            ∂volume :=
          integral_mono hgrad_int (hχ₀_grad_int.add hb_scaled_int) hgrad_le_pt
      _ = M := by
          rw [integral_add hχ₀_grad_int hb_scaled_int,
            integral_norm_fderiv_scaled_bump_sq_eq (a 0) hε]
  have hpot_ge : ENNReal.ofReal (M / c + 1) <
      ENNReal.ofReal (∫ x : E2, multipolarPotential a x * (φ : E2 → ℝ) x ^ 2 ∂volume) := by
    refine hk.trans_le ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_pot
      (Eventually.of_forall fun x ↦ mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))]
    calc ∫⁻ x in ball (a 0) (δ / 2), F k x ∂volume
        ≤ ∫⁻ x : E2, F k x ∂volume := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x : E2, ENNReal.ofReal (multipolarPotential a x * (φ : E2 → ℝ) x ^ 2) ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxA : x ∈ A k
          · simp only [F, indicator_of_mem hxA, w0]
            have hχ1 : (χ₀ : E2 → ℝ) x = 1 :=
              χ₀.one_of_mem_closedBall (ball_subset_closedBall hxA.1)
            have hθ1 : θ x = 1 := by
              have hnot := hxA.2
              rw [mem_closedBall, dist_eq_norm, not_le] at hnot
              have hdist : 2 ≤ dist (ε⁻¹ • (x - a 0)) 0 := by
                rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
                exact (le_inv_mul_iff₀ hε).2 (by linarith)
              simp [θ, unitPoleBumpE2.zero_of_le_dist hdist]
            have hφ1 : (φ : E2 → ℝ) x = 1 := by change u_ε x = 1; simp [u_ε, hχ1, hθ1]
            rw [hφ1, one_pow, mul_one]
            exact ENNReal.ofReal_le_ofReal
              (multipolarPotential_ge_four_div_nine_rpow hab
                (ball_subset_ball (half_lt_self hδ).le hxA.1))
          · simp [F, hxA]
  have hreal_lt : M / c + 1 <
      ∫ x : E2, multipolarPotential a x * (φ : E2 → ℝ) x ^ 2 ∂volume :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hpot_ge
  refine ⟨φ, htsupp, hint_pot, ?_⟩
  have hMc : M < c * (M / c + 1) := by
    rw [mul_add, mul_div_cancel₀ M hc.ne', mul_one]
    linarith
  have hc_lt : c * (M / c + 1) <
      c * ∫ x : E2, multipolarPotential a x * (φ : E2 → ℝ) x ^ 2 ∂volume :=
    mul_lt_mul_of_pos_left hreal_lt hc
  linarith

end TwoDimFailure

end Papers.arxiv_2212_00835

end
