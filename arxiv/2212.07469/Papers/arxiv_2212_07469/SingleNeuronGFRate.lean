module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v2), https://arxiv.org/abs/2212.07469v2. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Neuron Linear Network: Global Minimizers and GF Convergence Rate

Formalization in Lean with standard Lean axioms of the global-minimizer characterization of
$f(x, y) = \ell(x y)$, the quadratic upper bound $\ell(s) - \ell(0) \le s^2 / 2$, and the explicit
iteration complexity bound in the gradient flow regime.

## Main declarations

- `singleNeuronObj_eq_zero_of_axis`, `singleNeuronObj_isMin_of_axis`,
  `singleNeuronLoss_gt_zero_of_ne_zero`, `singleNeuronObj_isMin_axes_iff`: exact global-minimizer
  characterization of $f(z) = \ell(z_0 z_1)$ as the coordinate axes $z_0 = 0 \vee z_1 = 0$.
- `singleNeuronLoss_sub_zero_le_half_sq`: quadratic upper bound $\ell(s) - \ell(0) \le s^2 / 2$
  under `(A1)` and `(A2)`.
- `singleNeuron_gf_convergence_rate`: explicit $O(1/\eta) + O(\alpha^{-1}\log(2/\varepsilon))$
  iteration complexity in the gradient flow regime.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v2`, Sections 3.1, 3.3, C.2):
- Global minimizers remark (lines 321, 763): `singleNeuronObj_eq_zero_of_axis`,
  `singleNeuronObj_isMin_of_axis`, `singleNeuronLoss_gt_zero_of_ne_zero`,
  `singleNeuronObj_isMin_axes_iff`.
- Remark on convergence rate (lines 1049–1053): `singleNeuron_gf_convergence_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2212_07469

/-! ### Global Minimizers of the Single-Neuron Objective -/

section GlobalMinimizers

/-- On either coordinate axis ($z_0 = 0$ or $z_1 = 0$), the single-neuron objective takes value
$\ell(0)$. -/
theorem singleNeuronObj_eq_zero_of_axis (ℓ : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 0 = 0 ∨ z 1 = 0) : singleNeuronObj ℓ z = ℓ 0 := by
  rcases hz with h | h <;> simp [h]

/-- Every point on the $x$- or $y$-axis is a global minimizer of $f(x, y) = \ell(x y)$ under
`(A1)`. -/
theorem singleNeuronObj_isMin_of_axis {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 = 0 ∨ z 1 = 0) :
    IsMinOn (singleNeuronObj ℓ) Set.univ z := by
  intro w _
  change singleNeuronObj ℓ z ≤ singleNeuronObj ℓ w
  rw [singleNeuronObj_eq_zero_of_axis ℓ hz, singleNeuronObj_apply]
  exact minimal_at_zero (w 0 * w 1)

/-- Under `(A1)`, $0$ is the strict global minimizer of $\ell$: $\ell(0) < \ell(s)$ for all
$s \ne 0$. -/
theorem singleNeuronLoss_gt_zero_of_ne_zero {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ]
    {s : ℝ} (hs : s ≠ 0) : ℓ 0 < ℓ s := by
  wlog hs_pos : 0 < s generalizing s
  · have hneg : -s ≠ 0 := neg_ne_zero.mpr hs
    have hpos : 0 < -s := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hs_pos) hs)
    have h := this hneg hpos
    rwa [hℓ.even s] at h
  have hlt : s / 2 < s := half_lt_self hs_pos
  have hdiff : ∀ t ∈ Set.Icc (s / 2) s, DifferentiableAt ℝ ℓ t := fun t _ ↦ hℓ.differentiable t
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope ℓ hlt
    (fun t _ ↦ (hℓ.differentiable t).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hc_pos : 0 < c := (half_pos hs_pos).trans hc_mem.1
  have hd_pos : 0 < deriv ℓ c := deriv_pos_of_pos hc_pos
  rw [hc_eq, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_pos] at hd_pos
  exact (minimal_at_zero (s / 2)).trans_lt hd_pos

/-- Under `(A1)`, the global minimizers of $f(x, y) = \ell(x y)$ are precisely the $x$- and
$y$-axes (`main_neurips.tex`, lines 321 and 763). -/
theorem singleNeuronObj_isMin_axes_iff {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (singleNeuronObj ℓ) Set.univ z ↔ z 0 = 0 ∨ z 1 = 0 := by
  refine ⟨fun hmin ↦ ?_, singleNeuronObj_isMin_of_axis⟩
  have h0 : singleNeuronObj ℓ z ≤ singleNeuronObj ℓ 0 := hmin (Set.mem_univ 0)
  simp only [singleNeuronObj_apply, PiLp.zero_apply, mul_zero] at h0
  by_contra hnz
  have hprod : z 0 * z 1 ≠ 0 := by
    intro hm
    exact hnz (mul_eq_zero.mp hm)
  exact not_lt_of_ge h0 (singleNeuronLoss_gt_zero_of_ne_zero hprod)

end GlobalMinimizers

/-! ### Quadratic Loss Bound and Gradient-Flow Convergence Rate -/

section QuadraticAndGFRate

/-- Under `(A1)` and `(A2)`, every single-neuron loss satisfies
$\ell(s) - \ell(0) \le s^2 / 2$ for all $s \in \mathbb{R}$. -/
theorem singleNeuronLoss_sub_zero_le_half_sq {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β) (s : ℝ) : ℓ s - ℓ 0 ≤ s ^ 2 / 2 := by
  wlog hs : 0 ≤ s
  · have hneg := this hβ (-s) (by linarith)
    simpa [hℓ.even s, neg_sq] using hneg
  have hint : ∫ t in (0 : ℝ)..s, deriv ℓ t = ℓ s - ℓ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hℓ.differentiable t).hasDerivAt)
      (continuous_deriv.intervalIntegrable 0 s)
  have hmono : ∫ t in (0 : ℝ)..s, deriv ℓ t ≤ ∫ t in (0 : ℝ)..s, t := by
    refine intervalIntegral.integral_mono_on hs (continuous_deriv.intervalIntegrable 0 s)
      (continuous_id.intervalIntegrable 0 s) fun t ht ↦ ?_
    have habs := abs_deriv_le_abs_of_hasOriginRate hβ t
    rw [abs_of_nonneg (deriv_nonneg_of_nonneg ht.1), abs_of_nonneg ht.1] at habs
    exact habs
  have hid : ∫ t in (0 : ℝ)..s, t = s ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
      (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 s)
    linarith [hftc]
  linarith

private lemma abs_gdStepX_eq' {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (η x y : ℝ) :
    |gdStepX ℓ η x y| = abs (|x| - η * deriv ℓ (|x| * y) * y) := by
  rw [gdStepX_def]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    have heq : x - η * deriv ℓ (x * y) * y = -(-x - η * deriv ℓ (-x * y) * y) := by
      have hneg : x * y = -(-x * y) := by ring
      rw [hneg, even_deriv_odd]
      ring
    rw [heq, abs_neg]

private lemma gf_rate_contraction_step {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x y δ ε₀ M₀ c_α : ℝ}
    (hη₀ : 0 < η) (hδ₀ : 0 < δ) (hδ₂ : δ < 2) (hy_pos : 0 < y)
    (hM₀ : 0 < M₀) (hs_le : |x| * y ≤ M₀)
    (hε₀ : 0 < ε₀) (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|)
    (_hc_α : 0 < c_α) (hc_α_le : c_α ≤ 1 / 4) (hc_α_M : c_α ≤ deriv ℓ ε₀ / (2 * M₀))
    (hy_lb : (1 / 2 : ℝ) * ((2 - δ) / η) ≤ y ^ 2) (hy_ub : y ^ 2 ≤ (2 - δ / 2) / η) :
    |gdStepX ℓ η x y| ≤ (1 - c_α * min δ (2 - δ)) * |x| := by
  rw [abs_gdStepX_eq']
  set γ : ℝ := 2 - δ
  set α : ℝ := min δ (2 - δ)
  set r_α : ℝ := 1 - c_α * α
  set u : ℝ := |x|
  have hγ_pos : 0 < γ := sub_pos.mpr hδ₂
  have hα_pos : 0 < α := lt_min hδ₀ hγ_pos
  rcases eq_or_lt_of_le (abs_nonneg x) with hu0 | hu_pos
  · have hu0' : u = 0 := hu0.symm
    simp [hu0', deriv_zero_eq_zero]
  · set s := u * y
    have hs_pos : 0 < s := mul_pos hu_pos hy_pos
    have hlower : -(r_α * u) ≤ u - η * deriv ℓ s * y := by
      have hd_le : deriv ℓ s ≤ s := by
        have h1 := abs_deriv_le_abs_of_hasOriginRate hβ s
        rwa [abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le), abs_of_pos hs_pos] at h1
      have hηy2 : η * y ^ 2 ≤ 2 - δ / 2 := by
        have h1 := (le_div_iff₀ hη₀).mp hy_ub
        linarith
      have hstep : (1 - (2 - δ / 2)) * u ≤ u - η * deriv ℓ s * y := by
        have h1 : η * deriv ℓ s * y ≤ η * y ^ 2 * u := by
          calc
            η * deriv ℓ s * y ≤ η * (u * y) * y := by gcongr
            _ = η * y ^ 2 * u := by ring
        have h2 : η * y ^ 2 * u ≤ (2 - δ / 2) * u := mul_le_mul_of_nonneg_right hηy2 hu_pos.le
        linarith
      have hrate : -r_α ≤ 1 - (2 - δ / 2) := by
        dsimp [r_α]
        have hca : c_α * α ≤ δ / 2 := by
          calc
            c_α * α ≤ (1 / 4 : ℝ) * α := mul_le_mul_of_nonneg_right hc_α_le hα_pos.le
            _ ≤ (1 / 4 : ℝ) * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            _ ≤ δ / 2 := by linarith
        linarith
      have h3 := (mul_le_mul_of_nonneg_right hrate hu_pos.le).trans hstep
      linarith
    have hupper : u - η * deriv ℓ s * y ≤ r_α * u := by
      by_cases hse : s < ε₀
      · have hd_ge : (1 / 2 : ℝ) * s ≤ deriv ℓ s := by
          have h1 := hlin s (by rwa [abs_of_pos hs_pos])
          rwa [abs_of_pos hs_pos, abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le)] at h1
        have hηy2 : γ / 2 ≤ η * y ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hy_lb hη₀.le
          have h2 : η * ((1 / 2 : ℝ) * (γ / η)) = γ / 2 := by field_simp [hη₀.ne']
          linarith
        have hstep : u - η * deriv ℓ s * y ≤ (1 - γ / 4) * u := by
          have h1 : (γ / 4) * u ≤ η * deriv ℓ s * y := by
            calc
              (γ / 4) * u = (1 / 2 : ℝ) * (γ / 2) * u := by ring
              _ ≤ (1 / 2 : ℝ) * (η * y ^ 2) * u := by gcongr
              _ = η * ((1 / 2 : ℝ) * (u * y)) * y := by ring
              _ ≤ η * deriv ℓ s * y := by gcongr
          linarith
        have hrate : 1 - γ / 4 ≤ r_α := by
          dsimp [r_α]
          have hca : c_α * α ≤ γ / 4 := by
            calc
              c_α * α ≤ (1 / 4 : ℝ) * α := mul_le_mul_of_nonneg_right hc_α_le hα_pos.le
              _ ≤ (1 / 4 : ℝ) * γ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              _ = γ / 4 := by ring
          linarith
        exact hstep.trans (mul_le_mul_of_nonneg_right hrate hu_pos.le)
      · push Not at hse
        have hd_ge : deriv ℓ ε₀ ≤ deriv ℓ s := monotone_deriv hse
        have hd_pos : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀
        have hy_ge_u : (1 / 2 : ℝ) * (γ / η) * (u / M₀) ≤ y := by
          have h1 : u / M₀ ≤ 1 / y := by
            rw [div_le_div_iff₀ hM₀ hy_pos]
            linarith
          have h2 : (1 / 2 : ℝ) * (γ / η) * (u / M₀) ≤ y ^ 2 * (1 / y) :=
            mul_le_mul hy_lb h1 (div_nonneg hu_pos.le hM₀.le) (by positivity)
          have h3 : y ^ 2 * (1 / y) = y := by field_simp [hy_pos.ne']
          linarith
        have hstep : (deriv ℓ ε₀ / (2 * M₀)) * γ * u ≤ η * deriv ℓ s * y := by
          calc
            (deriv ℓ ε₀ / (2 * M₀)) * γ * u
              = η * deriv ℓ ε₀ * ((1 / 2 : ℝ) * (γ / η) * (u / M₀)) := by
                field_simp [hη₀.ne', hM₀.ne']
            _ ≤ η * deriv ℓ s * y :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_ge hη₀.le) hy_ge_u
                  (mul_nonneg (mul_nonneg (by norm_num) (div_pos hγ_pos hη₀).le)
                    (div_nonneg hu_pos.le hM₀.le))
                  (mul_nonneg hη₀.le (deriv_nonneg_of_nonneg hs_pos.le))
        have hrate : c_α * α ≤ (deriv ℓ ε₀ / (2 * M₀)) * γ :=
          mul_le_mul hc_α_M (min_le_right _ _) hα_pos.le (by positivity)
        dsimp [r_α]
        linarith [mul_le_mul_of_nonneg_right hrate hu_pos.le]
    exact abs_le.mpr ⟨hlower, hupper⟩

private lemma prod_step_one_sub_ge' {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (f v : ℕ → ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1)
    (hstep : ∀ j, (1 - f j) * v j ≤ v (j + 1)) (hv0 : y₀ ≤ v 0) (k : ℕ) :
    y₀ * (1 - ∑ j ∈ Finset.range k, f j) ≤ v k := by
  induction k with
  | zero => simpa using hv0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range k, f j := Finset.sum_nonneg fun j _ ↦ hf0 j
    have h1f : 0 ≤ 1 - f k := sub_nonneg.mpr (hf1 k)
    have hmul := mul_le_mul_of_nonneg_left ih h1f
    have hcalc : (1 - f k) * (y₀ * (1 - ∑ j ∈ Finset.range k, f j)) =
        y₀ * ((1 - ∑ j ∈ Finset.range k, f j) * (1 - f k)) := by ring
    have hineq : 1 - (∑ j ∈ Finset.range k, f j + f k) ≤
        (1 - ∑ j ∈ Finset.range k, f j) * (1 - f k) := by
      have hnn : 0 ≤ (∑ j ∈ Finset.range k, f j) * f k := mul_nonneg hS (hf0 k)
      linarith
    exact (mul_le_mul_of_nonneg_left hineq hy₀).trans (hcalc ▸ hmul.trans (hstep k))

private lemma sum_geom_le_inv' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ h1r]
  linarith

private lemma gf_rate_sum_sq_bound {η x_t₀ r : ℝ} (hη₀ : 0 ≤ η) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (g : ℕ → ℝ) (k : ℕ) (hg : ∀ j < k, |g j| ≤ r ^ j * |x_t₀|) :
    ∑ j ∈ Finset.range k, η * g j ^ 2 ≤ η * x_t₀ ^ 2 / (1 - r) := by
  have hterm : ∀ j ∈ Finset.range k, η * g j ^ 2 ≤ (η * x_t₀ ^ 2) * r ^ j := by
    intro j hj
    have hxj := hg j (Finset.mem_range.mp hj)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hxj 2
    rw [sq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm j 2, pow_mul] at h1
    have hp2 : (r ^ 2) ^ j ≤ r ^ j :=
      pow_le_pow_left₀ (sq_nonneg r) (by nlinarith only [hr0, hr1]) j
    have hx_sq : g j ^ 2 ≤ r ^ j * x_t₀ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hp2 (sq_nonneg _))
    calc
      η * g j ^ 2 ≤ η * (r ^ j * x_t₀ ^ 2) := mul_le_mul_of_nonneg_left hx_sq hη₀
      _ = (η * x_t₀ ^ 2) * r ^ j := by ring
  have hsum1 : ∑ j ∈ Finset.range k, η * g j ^ 2 ≤
      (η * x_t₀ ^ 2) * ∑ j ∈ Finset.range k, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom := sum_geom_le_inv' hr0 hr1 k
  have h2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη₀ (sq_nonneg x_t₀))
  exact hsum1.trans (h2.trans_eq (mul_one_div _ _))

private lemma gf_rate_decay {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x₀ y₀ δ ε₀ B M₀ c_α : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (hB : 0 < B) (hM₀ : 0 < M₀) (hε₀ : 0 < ε₀)
    (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|)
    (hc_α : 0 < c_α) (hc_α_le : c_α ≤ 1 / 4) (hc_α_M : c_α ≤ deriv ℓ ε₀ / (2 * M₀))
    {t₀ : ℕ} (hx_bound : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| ≤ B * Real.sqrt (η / (2 - δ)))
    (hy_t₀_ub : gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ (2 - δ) / η + B ^ 2 * (η / (2 - δ)))
    (hy_t₀_lb : (3 / 4 : ℝ) * ((2 - δ) / η) ≤ gdY ℓ η x₀ y₀ t₀ ^ 2)
    (hy_step_lb : ∀ t : ℕ,
      (1 - η * gdX ℓ η x₀ y₀ t ^ 2) * gdY ℓ η x₀ y₀ t ≤ gdY ℓ η x₀ y₀ (t + 1))
    (hs_le_M₀ : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t ≤ M₀)
    (hBη2 : B ^ 2 * η ^ 2 ≤ (c_α / 8) * min δ (2 - δ) * (2 - δ)) :
    ∀ k : ℕ, |gdX ℓ η x₀ y₀ (t₀ + k)| ≤
      (1 - c_α * min δ (2 - δ)) ^ k * |gdX ℓ η x₀ y₀ t₀| := by
  set γ : ℝ := 2 - δ
  set α : ℝ := min δ (2 - δ)
  have hγ_pos : 0 < γ := sub_pos.mpr hδ₂
  have hα_pos : 0 < α := lt_min hδ₀ hγ_pos
  have hα_le1 : α ≤ 1 := by
    rcases le_total δ 1 with hδ1 | hδ1
    · exact (min_le_left δ (2 - δ)).trans hδ1
    · exact (min_le_right δ (2 - δ)).trans (by linarith)
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη₁ hxy
  have hηx_sq_le : ∀ t ≥ t₀, η * gdX ℓ η x₀ y₀ t ^ 2 ≤ (c_α / 8) * α := fun t ht ↦ by
    have hx_sq : gdX ℓ η x₀ y₀ t ^ 2 ≤ B ^ 2 * (η / γ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx_bound t ht) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (div_pos hη₀ hγ_pos).le] at h1
    calc
      η * gdX ℓ η x₀ y₀ t ^ 2 ≤ η * (B ^ 2 * (η / γ)) :=
          mul_le_mul_of_nonneg_left hx_sq hη₀.le
      _ = (B ^ 2 * η ^ 2) / γ := by ring
      _ ≤ ((c_α / 8) * α * γ) / γ := div_le_div_of_nonneg_right hBη2 hγ_pos.le
      _ = (c_α / 8) * α := mul_div_cancel_right₀ _ hγ_pos.ne'
  have hηx_sq_le1 : ∀ t ≥ t₀, η * gdX ℓ η x₀ y₀ t ^ 2 ≤ 1 := fun t ht ↦ by
    have h1 := hηx_sq_le t ht
    have h2 : (c_α / 8) * α ≤ (1 / 32 : ℝ) := by
      nlinarith only [hc_α_le, hα_le1, hα_pos, hc_α]
    linarith
  have hy_ub_all : ∀ t ≥ t₀, gdY ℓ η x₀ y₀ t ^ 2 ≤ (2 - δ / 2) / η := fun t ht ↦ by
    have hy_sq_le : gdY ℓ η x₀ y₀ t ^ 2 ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 :=
      pow_le_pow_left₀ (hprop t).1.le (hy_anti ht) 2
    have hB_le_half : B ^ 2 * (η / γ) ≤ δ / (2 * η) := by
      have hdg : 0 ≤ δ * γ := mul_nonneg hδ₀.le hγ_pos.le
      have hB_half : B ^ 2 * η ^ 2 ≤ (1 / 2) * δ * γ := by
        have h1 : (c_α / 8) * α * γ ≤ (1 / 32) * δ * γ := by
          have ha1 : c_α / 8 ≤ 1 / 32 := by linarith
          calc
            c_α / 8 * α * γ ≤ (1 / 32 : ℝ) * α * γ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1 hα_pos.le) hγ_pos.le
            _ ≤ (1 / 32 : ℝ) * δ * γ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
                  (by norm_num)) hγ_pos.le
        linarith
      have hrew : B ^ 2 * (η / γ) = (B ^ 2 * η ^ 2) / (η * γ) := by
        field_simp [hη₀.ne', hγ_pos.ne']
      rw [hrew, div_le_div_iff₀ (mul_pos hη₀ hγ_pos) (mul_pos two_pos hη₀)]
      calc
        B ^ 2 * η ^ 2 * (2 * η) = 2 * (B ^ 2 * η ^ 2) * η := by ring
        _ ≤ δ * γ * η := mul_le_mul_of_nonneg_right (by linarith) hη₀.le
        _ = δ * (η * γ) := by ring
    have hsum_eq : γ / η + δ / (2 * η) = (2 - δ / 2) / η := by
      dsimp [γ]; field_simp [hη₀.ne']; ring
    linarith
  let r_α : ℝ := 1 - c_α * α
  have hr_α_nn : 0 ≤ r_α := by
    dsimp [r_α]; nlinarith only [hc_α_le, hα_le1, hα_pos, hc_α]
  have hr_α_lt1 : r_α < 1 := by dsimp [r_α]; linarith [mul_pos hc_α hα_pos]
  have hind : ∀ k : ℕ,
      (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 ∧
        |gdX ℓ η x₀ y₀ (t₀ + k)| ≤ r_α ^ k * |gdX ℓ η x₀ y₀ t₀| := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨?_, by simp⟩
        simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
          (div_pos hγ_pos hη₀).le).trans hy_t₀_lb
      | succ m =>
        have ihm := ih m (Nat.lt_succ_self m)
        have hx_succ :
            |gdX ℓ η x₀ y₀ (t₀ + (m + 1))| ≤ r_α ^ (m + 1) * |gdX ℓ η x₀ y₀ t₀| := by
          rw [← Nat.add_assoc, gdX_succ]
          have hcon := gf_rate_contraction_step hβ hη₀ hδ₀ hδ₂ (hprop (t₀ + m)).1 hM₀
            (hs_le_M₀ (t₀ + m) (Nat.le_add_right t₀ m)) hε₀ hlin hc_α hc_α_le hc_α_M
            ihm.1 (hy_ub_all (t₀ + m) (Nat.le_add_right t₀ m))
          rw [pow_succ', mul_assoc]
          exact hcon.trans (mul_le_mul_of_nonneg_left ihm.2 hr_α_nn)
        have hS_bd := gf_rate_sum_sq_bound hη₀.le hr_α_nn hr_α_lt1
          (fun j ↦ gdX ℓ η x₀ y₀ (t₀ + j)) (m + 1) (fun j hj ↦ (ih j hj).2)
        have hS_ub : ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2 ≤
            (1 / 8 : ℝ) := by
          have h1r : 1 - r_α = c_α * α := by dsimp [r_α]; ring
          have h2 : η * gdX ℓ η x₀ y₀ t₀ ^ 2 / (1 - r_α) ≤ 1 / 8 := by
            rw [h1r, div_le_iff₀ (mul_pos hc_α hα_pos)]
            linarith [hηx_sq_le t₀ le_rfl]
          exact hS_bd.trans h2
        have hy_prod := prod_step_one_sub_ge' (hprop t₀).1.le
          (fun j ↦ η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2) (fun j ↦ gdY ℓ η x₀ y₀ (t₀ + j))
          (fun j ↦ by positivity) (fun j ↦ hηx_sq_le1 (t₀ + j) (Nat.le_add_right t₀ j))
          (fun j ↦ by rw [← Nat.add_assoc]; exact hy_step_lb (t₀ + j)) le_rfl (m + 1)
        have hy_sq_m1 : (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) ^ 2 := by
          have h78 : (7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) := by
            calc
              (7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀ = gdY ℓ η x₀ y₀ t₀ * (7 / 8 : ℝ) := by ring
              _ ≤ gdY ℓ η x₀ y₀ t₀ *
                    (1 - ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (by linarith : (7 / 8 : ℝ) ≤
                      1 - ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2)
                    (hprop t₀).1.le
              _ ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) := hy_prod
          have hsq : ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 ≤
              gdY ℓ η x₀ y₀ (t₀ + (m + 1)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (hprop t₀).1.le) h78 2
          have hnum : (1 / 2 : ℝ) * (γ / η) ≤ ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η)) := by
            have hgy : 0 ≤ γ / η := (div_pos hγ_pos hη₀).le
            linarith
          have hsq2 : ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η)) ≤
              ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 := by
            calc
              ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η))
                ≤ ((7 / 8 : ℝ) ^ 2) * gdY ℓ η x₀ y₀ t₀ ^ 2 :=
                    mul_le_mul_of_nonneg_left hy_t₀_lb (by positivity)
              _ = ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 := by ring
          linarith
        exact ⟨hy_sq_m1, hx_succ⟩
  exact fun k ↦ (hind k).2

private lemma gf_rate_exp_bound {c_α α L ε : ℝ} {k : ℕ}
    (hc_α : 0 < c_α) (hc_α_le : c_α ≤ 1 / 4) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hL_ge1 : 1 ≤ L) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hk : ((1 + Real.log L / Real.log 2) / c_α) / α * Real.log (2 / ε) ≤ (k : ℝ)) :
    (1 - c_α * α) ^ k ≤ Real.sqrt ε / L := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  let r_α : ℝ := 1 - c_α * α
  have hr_α_nn : 0 ≤ r_α := by dsimp [r_α]; nlinarith only [hc_α_le, hα_le1, hα_pos, hc_α]
  have hr_exp : r_α ^ k ≤ Real.exp (-(c_α * α * (k : ℝ))) := by
    have h1 : r_α ≤ Real.exp (-(c_α * α)) := by
      dsimp [r_α]
      linarith [Real.add_one_le_exp (-(c_α * α))]
    calc
      r_α ^ k ≤ Real.exp (-(c_α * α)) ^ k := pow_le_pow_left₀ hr_α_nn h1 k
      _ = Real.exp ((k : ℝ) * -(c_α * α)) := (Real.exp_nat_mul (-(c_α * α)) k).symm
      _ = Real.exp (-(c_α * α * (k : ℝ))) := by ring_nf
  have hlog_ge : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε_pos]; linarith)
  have hpow_exp : Real.log (2 / ε) + Real.log L ≤ c_α * α * (k : ℝ) := by
    have hk_mul : ((1 + Real.log L / Real.log 2) / c_α) * Real.log (2 / ε) ≤ α * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk hα_pos.le
      have heq : α * (((1 + Real.log L / Real.log 2) / c_α) / α * Real.log (2 / ε)) =
          ((1 + Real.log L / Real.log 2) / c_α) * Real.log (2 / ε) := by
        field_simp [hα_pos.ne']
      linarith
    have h2 : c_α * (((1 + Real.log L / Real.log 2) / c_α) * Real.log (2 / ε)) ≤
        c_α * α * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_mul hc_α.le
      linarith
    have h3 : c_α * (((1 + Real.log L / Real.log 2) / c_α) * Real.log (2 / ε)) =
        Real.log (2 / ε) + Real.log L * (Real.log (2 / ε) / Real.log 2) := by
      field_simp [hc_α.ne', hlog2.ne']
    have h4 : Real.log L ≤ Real.log L * (Real.log (2 / ε) / Real.log 2) :=
      le_mul_of_one_le_right hlogL ((one_le_div hlog2).mpr hlog_ge)
    linarith
  have hexp_le : Real.exp (-(c_α * α * (k : ℝ))) ≤
      Real.exp (-(Real.log (2 / ε) + Real.log L)) := Real.exp_le_exp.mpr (by linarith)
  have hexp_eq : Real.exp (-(Real.log (2 / ε) + Real.log L)) = (ε / 2) / L := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log (div_pos (by norm_num) hε_pos), Real.exp_log hL_pos, inv_div]
    ring
  have hε_half : ε / 2 ≤ Real.sqrt ε := by
    have hrt_le1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hε_le1
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    nlinarith [Real.sqrt_nonneg ε]
  calc
    r_α ^ k ≤ Real.exp (-(c_α * α * (k : ℝ))) := hr_exp
    _ ≤ (ε / 2) / L := hexp_le.trans_eq hexp_eq
    _ ≤ Real.sqrt ε / L := div_le_div_of_nonneg_right hε_half hL_pos.le

/-- Explicit convergence-rate estimate in the gradient flow regime: after $t_0 \le C_1 / \eta$
initial iterations, an additional $O(\alpha^{-1} \log(2 / \varepsilon))$ iterations suffice to
reach $|x_t| \le C_2 \sqrt{\varepsilon \eta / (2 - \delta)}$ and $\varepsilon$-suboptimality
$\ell(x_t y_t) - \ell(0) \le \varepsilon$. -/
theorem singleNeuron_gf_convergence_rate {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β)
    {xTil yTil : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1) :
    ∃ c₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C_rate > 0,
      ∀ {δ η ε : ℝ}, 0 < δ → δ < 2 →
        0 < η → η ≤ c₀ * min (Real.sqrt δ) (2 - δ) →
        0 < ε → ε ≤ 1 →
        let α := min δ (2 - δ)
        let x₀ := Real.sqrt ((2 - δ) / η) * xTil
        let y₀ := Real.sqrt ((2 - δ) / η) * yTil
        ∃ t₀ : ℕ, (t₀ : ℝ) ≤ C₁ / η ∧
          ∀ k : ℕ, C_rate / α * Real.log (2 / ε) ≤ (k : ℝ) →
            |gdX ℓ η x₀ y₀ (t₀ + k)| ≤ C₂ * Real.sqrt (ε * η / (2 - δ)) ∧
            ℓ (gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)) - ℓ 0 ≤ ε := by
  obtain ⟨η₀_cq, hη₀_cq, C₁, hC₁_pos, K₂, hK₂_pos, K₃, hK₃_pos, hcq⟩ :=
    singleNeuron_app_conserved_quantity (ℓ := ℓ) hx hyx hdiff
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  let B : ℝ := 2 * K₂
  let M₀ : ℝ := B * yTil
  have hB : 0 < B := by dsimp [B]; positivity
  have hyTil_pos : 0 < yTil := hx.trans hyx
  have hM₀ : 0 < M₀ := mul_pos hB hyTil_pos
  have hd₀ : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀
  let c_α : ℝ := min (1 / 4) (deriv ℓ ε₀ / (2 * M₀))
  have hc_α : 0 < c_α := by dsimp [c_α]; positivity
  have hc_α_le : c_α ≤ 1 / 4 := min_le_left _ _
  have hc_α_M : c_α ≤ deriv ℓ ε₀ / (2 * M₀) := min_le_right _ _
  let L : ℝ := max 1 M₀
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_rate : 0 < (1 + Real.log L / Real.log 2) / c_α := by
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
    positivity
  let c₀ : ℝ := min (η₀_cq / 2) (min (1 / (8 * K₃)) (Real.sqrt (c_α / (8 * B ^ 2))))
  have hc₀ : 0 < c₀ := by
    have hη₀_pos : 0 < η₀_cq := hη₀_cq.1
    dsimp [c₀]
    positivity
  refine ⟨c₀, hc₀, C₁, hC₁_pos, B, hB, (1 + Real.log L / Real.log 2) / c_α, hC_rate, ?_⟩
  intro δ η ε hδ₀ hδ₂ hη₀ hη_le hε_pos hε_le1
  dsimp only
  set γ : ℝ := 2 - δ
  set α : ℝ := min δ (2 - δ)
  have hγ_pos : 0 < γ := sub_pos.mpr hδ₂
  have hα_pos : 0 < α := lt_min hδ₀ hγ_pos
  have hα_le1 : α ≤ 1 := by
    rcases le_total δ 1 with hδ1 | hδ1
    · exact (min_le_left δ (2 - δ)).trans hδ1
    · exact (min_le_right δ (2 - δ)).trans (by linarith)
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmin_le_rt2 : min (Real.sqrt δ) (2 - δ) ≤ Real.sqrt 2 :=
    (min_le_left _ _).trans (Real.sqrt_le_sqrt hδ₂.le)
  have hmin_nn : 0 ≤ min (Real.sqrt δ) (2 - δ) := le_min (Real.sqrt_nonneg _) hγ_pos.le
  have hmin_sq : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ α * γ := by
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hα_eq : α = δ := min_eq_left (by linarith)
      have h1 : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ Real.sqrt δ ^ 2 :=
        pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2
      rw [Real.sq_sqrt hδ₀.le] at h1
      rw [hα_eq]
      exact h1.trans (le_mul_of_one_le_right hδ₀.le (by dsimp [γ]; linarith))
    · have hα_eq : α = 2 - δ := min_eq_right (by linarith)
      have h1 : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ (2 - δ) ^ 2 :=
        pow_le_pow_left₀ hmin_nn (min_le_right _ _) 2
      rw [hα_eq]
      exact h1.trans_eq (by dsimp [γ]; ring)
  have hη_lt_η₀ : η < η₀_cq := by
    have hc₀_le1 : c₀ ≤ η₀_cq / 2 := min_le_left _ _
    have hη₀_pos : 0 < η₀_cq := hη₀_cq.1
    calc
      η ≤ c₀ * min (Real.sqrt δ) (2 - δ) := hη_le
      _ ≤ (η₀_cq / 2) * Real.sqrt 2 := mul_le_mul hc₀_le1 hmin_le_rt2 hmin_nn (by positivity)
      _ < (η₀_cq / 2) * 2 := mul_lt_mul_of_pos_left hrt2_lt2 (by positivity)
      _ = η₀_cq := by ring
  have hη_lt1 : η < 1 := hη_lt_η₀.trans hη₀_cq.2
  have hK₃η : K₃ * η ≤ 1 / 4 := by
    have hc₀_le2 : c₀ ≤ 1 / (8 * K₃) := (min_le_right _ _).trans (min_le_left _ _)
    have hη_ub : η ≤ (1 / (8 * K₃)) * 2 :=
      hη_le.trans (mul_le_mul hc₀_le2 (hmin_le_rt2.trans hrt2_lt2.le) hmin_nn (by positivity))
    calc
      K₃ * η ≤ K₃ * ((1 / (8 * K₃)) * 2) := mul_le_mul_of_nonneg_left hη_ub hK₃_pos.le
      _ = 1 / 4 := by field_simp [hK₃_pos.ne']; norm_num
  have hBη2 : B ^ 2 * η ^ 2 ≤ (c_α / 8) * α * γ := by
    have hc₀_le3 : c₀ ≤ Real.sqrt (c_α / (8 * B ^ 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hη_sq : η ^ 2 ≤ (c_α / (8 * B ^ 2)) * (α * γ) := by
      have h1 : η ≤ Real.sqrt (c_α / (8 * B ^ 2)) * min (Real.sqrt δ) (2 - δ) :=
        hη_le.trans (mul_le_mul_of_nonneg_right hc₀_le3 hmin_nn)
      have h2 : η ^ 2 ≤ (Real.sqrt (c_α / (8 * B ^ 2)) * min (Real.sqrt δ) (2 - δ)) ^ 2 :=
        pow_le_pow_left₀ hη₀.le h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hmin_sq (by positivity))
    calc
      B ^ 2 * η ^ 2 ≤ B ^ 2 * ((c_α / (8 * B ^ 2)) * (α * γ)) :=
          mul_le_mul_of_nonneg_left hη_sq (sq_nonneg B)
      _ = (c_α / 8) * α * γ := by field_simp [hB.ne']
  set x₀ := Real.sqrt (γ / η) * xTil
  set y₀ := Real.sqrt (γ / η) * yTil
  have hrt_pos : 0 < Real.sqrt (γ / η) := Real.sqrt_pos.mpr (div_pos hγ_pos hη₀)
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos (mul_pos hrt_pos hx)]
    exact mul_lt_mul_of_pos_left hyx hrt_pos
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη_lt1 hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη_lt1 hxy
  have hD₀_eq : y₀ ^ 2 - x₀ ^ 2 = γ / η := by
    dsimp [x₀, y₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hγ_pos hη₀).le]
    calc
      γ / η * yTil ^ 2 - γ / η * xTil ^ 2 = γ / η * (yTil ^ 2 - xTil ^ 2) := by ring
      _ = γ / η := by rw [hdiff, mul_one]
  obtain ⟨t₀, ht₀_le, hx_t₀_ge, hDiff_lb, hDiff_ub⟩ := hcq hγ_pos hη₀ hη_lt_η₀
  have hmax_le : max γ⁻¹ γ ≤ 4 / γ := by
    refine max_le ?_ ?_
    · rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hγ_pos.le
    · rw [le_div_iff₀ hγ_pos]
      nlinarith only [sq_nonneg γ, hγ_pos, hδ₀]
  have hx_bound : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| ≤ B * Real.sqrt (η / γ) := fun t ht ↦ by
    have h2 : Real.sqrt (max γ⁻¹ γ * η) ≤ 2 * Real.sqrt (η / γ) := by
      calc
        Real.sqrt (max γ⁻¹ γ * η) ≤ Real.sqrt (4 * (η / γ)) := by
            apply Real.sqrt_le_sqrt
            have heq : 4 * (η / γ) = (4 / γ) * η := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hmax_le hη₀.le
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (η / γ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (η / γ) := by rw [Real.sqrt_sq (by norm_num)]
    exact (hx_t₀_ge t ht).trans (calc
      K₂ * Real.sqrt (max γ⁻¹ γ * η) ≤ K₂ * (2 * Real.sqrt (η / γ)) :=
          mul_le_mul_of_nonneg_left h2 hK₂_pos.le
      _ = B * Real.sqrt (η / γ) := by dsimp [B]; ring)
  have hy_t₀_ub : gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ γ / η + B ^ 2 * (η / γ) := by
    have hx₀_sq : gdX ℓ η x₀ y₀ t₀ ^ 2 ≤ B ^ 2 * (η / γ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx_bound t₀ le_rfl) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (div_pos hη₀ hγ_pos).le] at h1
    have hD_eq : gdY ℓ η x₀ y₀ t₀ ^ 2 = gdDiff ℓ η x₀ y₀ t₀ + gdX ℓ η x₀ y₀ t₀ ^ 2 := by
      rw [gdDiff_def]; ring
    linarith [hD₀_eq ▸ hDiff_ub]
  have hy_t₀_lb : (3 / 4 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
    have hD_le : gdDiff ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
      rw [gdDiff_def]; linarith [sq_nonneg (gdX ℓ η x₀ y₀ t₀)]
    have h1 : (3 / 4 : ℝ) * (γ / η) ≤ (1 - K₃ * η) * (y₀ ^ 2 - x₀ ^ 2) := by
      rw [hD₀_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_pos hγ_pos hη₀).le
    exact h1.trans (hDiff_lb.trans hD_le)
  have hs_le_M₀ : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t ≤ M₀ := fun t ht ↦ by
    have hy_le0 : gdY ℓ η x₀ y₀ t ≤ y₀ := by simpa using hy_anti (Nat.zero_le t)
    have hmul_rt : Real.sqrt (η / γ) * Real.sqrt (γ / η) = 1 := by
      rw [← Real.sqrt_mul (div_pos hη₀ hγ_pos).le,
        show (η / γ) * (γ / η) = 1 by field_simp [hη₀.ne', hγ_pos.ne'], Real.sqrt_one]
    calc
      |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t ≤ (B * Real.sqrt (η / γ)) * y₀ :=
          mul_le_mul (hx_bound t ht) hy_le0 (hprop t).1.le (by positivity)
      _ = B * (Real.sqrt (η / γ) * Real.sqrt (γ / η)) * yTil := by dsimp [y₀]; ring
      _ = M₀ := by rw [hmul_rt, mul_one]
  have hy_step_lb : ∀ t : ℕ,
      (1 - η * gdX ℓ η x₀ y₀ t ^ 2) * gdY ℓ η x₀ y₀ t ≤ gdY ℓ η x₀ y₀ (t + 1) := fun t ↦ by
    have hy_pos := (hprop t).1
    have hderiv_le : deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * gdX ℓ η x₀ y₀ t ≤
        gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t := by
      have h1 : deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) *
            (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ≤
          (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 := by
        have habs := abs_deriv_le_abs_of_hasOriginRate hβ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)
        calc
          deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)
            ≤ |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| *
                |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| := by
                rw [← abs_mul]; exact le_abs_self _
          _ ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| * |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| :=
                mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 := by rw [← sq, sq_abs]
      have h2 : gdY ℓ η x₀ y₀ t * (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) *
            gdX ℓ η x₀ y₀ t) ≤
          gdY ℓ η x₀ y₀ t * (gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t) := by
        linarith
      exact le_of_mul_le_mul_left h2 hy_pos
    have hη_le' : η * (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * gdX ℓ η x₀ y₀ t) ≤
        η * (gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t) :=
      mul_le_mul_of_nonneg_left hderiv_le hη₀.le
    rw [gdY_succ, gdStepY_def]
    linarith
  have hdecay := gf_rate_decay hβ hη₀ hη_lt1 hxy hδ₀ hδ₂ hB hM₀ hε₀ hlin hc_α hc_α_le
    hc_α_M hx_bound hy_t₀_ub hy_t₀_lb hy_step_lb hs_le_M₀ hBη2
  refine ⟨t₀, ht₀_le, fun k hk ↦ ?_⟩
  have hr_bd := gf_rate_exp_bound hc_α hc_α_le hα_pos hα_le1 hL_ge1 hε_pos hε_le1 hk
  have hx_k := hdecay k
  have hx_bd : |gdX ℓ η x₀ y₀ (t₀ + k)| ≤ B * Real.sqrt (ε * η / γ) := by
    have hrt_mul : Real.sqrt ε * Real.sqrt (η / γ) = Real.sqrt (ε * η / γ) := by
      rw [← Real.sqrt_mul hε_pos.le, mul_div_assoc']
    have hL_inv : Real.sqrt ε / L ≤ Real.sqrt ε := div_le_self (Real.sqrt_nonneg _) hL_ge1
    calc
      |gdX ℓ η x₀ y₀ (t₀ + k)| ≤ (Real.sqrt ε / L) * (B * Real.sqrt (η / γ)) :=
          hx_k.trans (mul_le_mul hr_bd (hx_bound t₀ le_rfl) (abs_nonneg _)
            (div_nonneg (Real.sqrt_nonneg _) hL_pos.le))
      _ ≤ Real.sqrt ε * (B * Real.sqrt (η / γ)) :=
          mul_le_mul_of_nonneg_right hL_inv (mul_nonneg hB.le (Real.sqrt_nonneg _))
      _ = B * Real.sqrt (ε * η / γ) := by rw [← hrt_mul]; ring
  have hs_k : |gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)| ≤ Real.sqrt ε := by
    have hy_le0 : gdY ℓ η x₀ y₀ (t₀ + k) ≤ y₀ := by simpa using hy_anti (Nat.zero_le (t₀ + k))
    have hmul_rt : Real.sqrt (η / γ) * Real.sqrt (γ / η) = 1 := by
      rw [← Real.sqrt_mul (div_pos hη₀ hγ_pos).le,
        show (η / γ) * (γ / η) = 1 by field_simp [hη₀.ne', hγ_pos.ne'], Real.sqrt_one]
    have hM_le_L : M₀ ≤ L := le_max_right _ _
    calc
      |gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)|
        = |gdX ℓ η x₀ y₀ (t₀ + k)| * gdY ℓ η x₀ y₀ (t₀ + k) := by
            rw [abs_mul, abs_of_pos (hprop (t₀ + k)).1]
      _ ≤ (Real.sqrt ε / L * (B * Real.sqrt (η / γ))) * y₀ :=
          mul_le_mul (hx_k.trans (mul_le_mul hr_bd (hx_bound t₀ le_rfl) (abs_nonneg _)
            (div_nonneg (Real.sqrt_nonneg _) hL_pos.le))) hy_le0 (hprop (t₀ + k)).1.le
            (by positivity)
      _ = Real.sqrt ε * (M₀ / L) := by
          dsimp [M₀, y₀]
          calc
            Real.sqrt ε / L * (B * Real.sqrt (η / γ)) * (Real.sqrt (γ / η) * yTil)
              = Real.sqrt ε * (B * yTil * (Real.sqrt (η / γ) * Real.sqrt (γ / η)) / L) := by ring
            _ = Real.sqrt ε * (B * yTil / L) := by rw [hmul_rt, mul_one]
      _ ≤ Real.sqrt ε * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hM_le_L) (Real.sqrt_nonneg _)
      _ = Real.sqrt ε := mul_one _
  have hloss_bd : ℓ (gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)) - ℓ 0 ≤ ε := by
    have hsq := singleNeuronLoss_sub_zero_le_half_sq hβ
      (gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k))
    have hs_sq : (gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)) ^ 2 ≤ ε := by
      rw [← sq_abs]
      calc
        |gdX ℓ η x₀ y₀ (t₀ + k) * gdY ℓ η x₀ y₀ (t₀ + k)| ^ 2
          ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_k 2
        _ = ε := Real.sq_sqrt hε_pos.le
    linarith
  exact ⟨hx_bd, hloss_bd⟩

end QuadraticAndGFRate

end Papers.arxiv_2212_07469

end
end
