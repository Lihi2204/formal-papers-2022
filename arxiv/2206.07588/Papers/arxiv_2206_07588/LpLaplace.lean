module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Papers.arxiv_2206_07588.Hilbert
public import Papers.arxiv_2206_07588.NegativeType
public import Papers.arxiv_2206_07588.Lp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Negative Type and Characteristic Radial Laplace Kernels on $L^p(\lambda)$ Spaces

This module completes Section 4.2 (`\label{cor:LpLaplace}`, Corollary 4.4) of Ziegel,
Ginsbourger, and Dümbgen (arXiv:2206.07588v1):

- **Negative type of $L^p(\lambda)$ for $1 \le p \le 2$**: `lp_isNegativeTypeMetric` (via Bernstein
  composition $r \mapsto r^{1/p}$ applied to `lp_rpow_isConditionallyNegDef`).
- **Strong negative type of separable $L^p(\lambda)$ for $1 < p \le 2$**:
  `lp_isStrongNegativeTypeMetric` (Linde 1986; Lyons 2013), proved via the Laplace fractional-power
  identity $r^s = \frac{s}{\Gamma(1-s)} \int_0^\infty (1 - e^{-u r}) u^{-1-s}\,du$, Tonelli's
  theorem, Schoenberg's isometric embedding of $(L^p(\lambda), \|\cdot\|_{L^p}^{p/2})$ into a
  separable Hilbert space, and integral strict positive definiteness of the Gaussian kernel.
- **Characteristic radial Laplace kernels on separable $L^p(\lambda)$** (`\label{cor:LpLaplace}`,
  Corollary 4.4): `lpRadialLaplaceKernel_posSemidef` and `lpRadialLaplaceKernel_isCharacteristic`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_07588

section LpLaplaceKernel

private lemma separableSpace_of_dense_span {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set H} (hD_count : D.Countable)
    (hD_span : (Submodule.span ℝ D).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace H := by
  have : Countable D := hD_count.to_subtype
  let Q : Set H := Set.range fun l : List (ℚ × D) ↦ (l.map fun p ↦ (p.1 : ℝ) • p.2.1).sum
  refine ⟨⟨Q, Set.countable_range _, fun x ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx_mem : x ∈ (Submodule.span ℝ D).topologicalClosure := by
    rw [hD_span]
    exact Submodule.mem_top
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_mem (ε / 2) (half_pos hε)
  have hy_approx : ∀ ε' > 0, ∃ q ∈ Q, dist y q < ε' := by
    clear hy_dist
    induction hy_span using Submodule.span_induction with
    | mem z hz =>
      intro ε' hε'
      refine ⟨(1 : ℝ) • z, ⟨[(1, ⟨z, hz⟩)], by simp⟩, ?_⟩
      simpa using hε'
    | zero =>
      intro ε' hε'
      refine ⟨0, ⟨[], by simp⟩, ?_⟩
      simpa using hε'
    | add u v _ _ ihu ihv =>
      intro ε' hε'
      obtain ⟨qu, ⟨lu, rfl⟩, hdu⟩ := ihu (ε' / 2) (half_pos hε')
      obtain ⟨qv, ⟨lv, rfl⟩, hdv⟩ := ihv (ε' / 2) (half_pos hε')
      refine ⟨((lu ++ lv).map fun p ↦ (p.1 : ℝ) • p.2.1).sum, ⟨lu ++ lv, rfl⟩, ?_⟩
      rw [List.map_append, List.sum_append]
      calc dist (u + v) ((lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum +
            (lv.map fun p ↦ (p.1 : ℝ) • p.2.1).sum)
        _ ≤ dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum +
            dist v (lv.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := dist_add_add_le _ _ _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add hdu hdv
        _ = ε' := add_halves ε'
    | smul a u _ ihu =>
      intro ε' hε'
      let δa : ℝ := ε' / (2 * (‖u‖ + 1))
      have hδa : 0 < δa := by positivity
      obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show a - δa < a + δa by linarith)
      have har : |a - (r : ℝ)| < δa := abs_lt.mpr ⟨by linarith, by linarith⟩
      let δu : ℝ := ε' / (2 * (|(r : ℝ)| + 1))
      have hδu : 0 < δu := by positivity
      obtain ⟨qu, ⟨lu, rfl⟩, hdu⟩ := ihu δu hδu
      have hsum_scale : ∀ l : List (ℚ × D),
          ((l.map fun p ↦ (r * p.1, p.2)).map fun p ↦ (p.1 : ℝ) • p.2.1).sum =
            (r : ℝ) • (l.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add, ih]
      let lr : List (ℚ × D) := lu.map fun p ↦ (r * p.1, p.2)
      have hsum_lr : (lr.map fun p ↦ (p.1 : ℝ) • p.2.1).sum =
          (r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := hsum_scale lu
      refine ⟨(lr.map fun p ↦ (p.1 : ℝ) • p.2.1).sum, ⟨lr, rfl⟩, ?_⟩
      rw [hsum_lr]
      have h1 : dist (a • u) ((r : ℝ) • u) < ε' / 2 := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |a - (r : ℝ)| * ‖u‖
          _ ≤ |a - (r : ℝ)| * (‖u‖ + 1) := by gcongr; linarith
          _ < δa * (‖u‖ + 1) := by gcongr
          _ = ε' / 2 := by dsimp only [δa]; field_simp
      have h2 : dist ((r : ℝ) • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum) < ε' / 2 := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        calc |(r : ℝ)| * dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum
          _ ≤ (|(r : ℝ)| + 1) * dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := by
            gcongr; linarith
          _ < (|(r : ℝ)| + 1) * δu := by gcongr
          _ = ε' / 2 := by dsimp only [δu]; field_simp
      calc dist (a • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum)
        _ ≤ dist (a • u) ((r : ℝ) • u) +
            dist ((r : ℝ) • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum) :=
          dist_triangle _ _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add h1 h2
        _ = ε' := add_halves ε'
  obtain ⟨q, hq_mem, hq_dist⟩ := hy_approx (ε / 2) (half_pos hε)
  exact ⟨q, hq_mem, (dist_triangle x y q).trans_lt (by linarith)⟩

private lemma signedDoubleIntegral_eq_prod_integrals {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) {k : X → X → ℝ}
    (hk_prod : Integrable (Function.uncurry k) ((totalVarMeasure μ).prod (totalVarMeasure μ))) :
    signedDoubleIntegral μ k =
      (∫ z : X × X, k z.1 z.2 ∂((posPart μ).prod (posPart μ))) -
      (∫ z : X × X, k z.1 z.2 ∂((posPart μ).prod (negPart μ))) -
      (∫ z : X × X, k z.1 z.2 ∂((negPart μ).prod (posPart μ))) +
      (∫ z : X × X, k z.1 z.2 ∂((negPart μ).prod (negPart μ))) := by
  have hp_le : posPart μ ≤ totalVarMeasure μ := posPart_le_totalVarMeasure μ
  have hn_le : negPart μ ≤ totalVarMeasure μ := negPart_le_totalVarMeasure μ
  have h_prod (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (hm₁ : m₁ ≤ totalVarMeasure μ) (hm₂ : m₂ ≤ totalVarMeasure μ) :
      (∫ x, ∫ y, k x y ∂m₂ ∂m₁) = ∫ z : X × X, k z.1 z.2 ∂(m₁.prod m₂) :=
    (integral_prod (Function.uncurry k) (hk_prod.mono_measure (Measure.prod_mono hm₁ hm₂))).symm
  rw [signedDoubleIntegral_eq_four_integrals μ hk_prod,
    h_prod (posPart μ) (posPart μ) hp_le hp_le, h_prod (posPart μ) (negPart μ) hp_le hn_le,
    h_prod (negPart μ) (posPart μ) hn_le hp_le, h_prod (negPart μ) (negPart μ) hn_le hn_le]
  ring

private lemma schoenbergKernel_posSemidef {α : Type*} {d : α → α → ℝ}
    (hd_cnd : TauCeti.IsConditionallyNegDef d)
    (hd_symm : ∀ x y, d x y = d y x) (hd_diag : ∀ x, d x x = 0) (z₀ : α) :
    Matrix.PosSemidef (fun x y : α ↦ (1 / 2 : ℝ) * (d x z₀ + d y z₀ - d x y)) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ x c ↦ ?_⟩
  · simp only [star_trivial, hd_symm x y]
    ring
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let n : ℕ := Fintype.card ι
    let x' : Fin (n + 1) → α := Fin.cons z₀ (x ∘ e.symm)
    let c' : Fin (n + 1) → ℝ := Fin.cons (-∑ i : Fin n, c (e.symm i)) (c ∘ e.symm)
    have hsum_c' : ∑ k : Fin (n + 1), c' k = 0 := by
      simp [c', Fin.sum_univ_succ]
    have hcnd := (TauCeti.isConditionallyNegDef_iff.mp hd_cnd).2 (n + 1) x' c' hsum_c'
    have hexpand : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        c' k * c' l * d (x' k) (x' l)) =
        -∑ i : Fin n, ∑ j : Fin n,
          c (e.symm i) * c (e.symm j) *
            (d (x (e.symm i)) z₀ + d (x (e.symm j)) z₀ - d (x (e.symm i)) (x (e.symm j))) := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      simp only [x', c', Fin.cons_zero, Fin.cons_succ, Function.comp_apply, hd_diag,
        mul_zero, zero_add]
      have hsymm : ∀ j : Fin n, d (x (e.symm j)) z₀ = d z₀ (x (e.symm j)) :=
        fun j ↦ hd_symm _ _
      simp_rw [hsymm]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg]
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
          c (e.symm j) * c (e.symm i) * d z₀ (x (e.symm i))) =
          ∑ i : Fin n, ∑ j : Fin n,
            c (e.symm i) * c (e.symm j) * d z₀ (x (e.symm j)) := Finset.sum_comm
      rw [hswap]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand] at hcnd
    simp only [star_trivial]
    have hreindex : (∑ i : ι, ∑ j : ι,
        c i * ((1 / 2 : ℝ) * (d (x i) z₀ + d (x j) z₀ - d (x i) (x j))) * c j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          c (e.symm i) * c (e.symm j) *
            (d (x (e.symm i)) z₀ + d (x (e.symm j)) z₀ - d (x (e.symm i)) (x (e.symm j))) := by
      rw [← Equiv.sum_comp e.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp e.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hreindex]
    linarith

private lemma rpow_eq_const_mul_integral_one_sub_exp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ s = (s / Real.Gamma (1 - s)) *
      ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u * r)) * u ^ (-1 - s) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Real.zero_rpow hs0.ne']
    simp
  · let F : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ (-s) * Real.exp (-q.1 * q.2)
    have hF_meas : Measurable F := by
      unfold F
      fun_prop
    have h_inner_u (t : ℝ) (ht : 0 < t) :
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (F (t, u))) =
          ENNReal.ofReal (t ^ (s - 1) * Real.Gamma (1 - s)) := by
      have hint : IntegrableOn (fun u : ℝ ↦ F (t, u)) (Ioi 0) := by
        refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - s) (r := t)
          (by linarith) ht).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        dsimp only [F]
        ring_nf
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
          mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))]
      congr 1
      have heq : (∫ u in Ioi (0 : ℝ), F (t, u)) =
          ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-(t * u)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        dsimp only [F]
        ring_nf
      rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - s) ht,
        one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
    have h_inner_t (u : ℝ) (hu : 0 < u) :
        (∫⁻ t in Ioc 0 r, ENNReal.ofReal (F (t, u))) =
          ENNReal.ofReal ((1 - Real.exp (-u * r)) * u ^ (-1 - s)) := by
      have hint : IntegrableOn (fun t : ℝ ↦ F (t, u)) (Ioc 0 r) :=
        Continuous.integrableOn_Ioc (by
          unfold F
          exact Continuous.mul (continuous_const (y := u ^ (-s)))
            (Real.continuous_exp.comp
              (Continuous.mul (Continuous.neg continuous_id) (continuous_const (y := u)))))
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦
          mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))]
      congr 1
      have h_ftc : (∫ t in (0 : ℝ)..r, Real.exp (-t * u)) = (1 - Real.exp (-u * r)) / u := by
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
            HasDerivAt (fun x : ℝ ↦ -(Real.exp (-x * u) / u)) (Real.exp (-t * u)) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ ↦ -x * u) (-u) t := by
            simpa using (hasDerivAt_id t).neg.mul_const u
          have h2 := ((Real.hasDerivAt_exp (-t * u)).comp t h1).div_const u
          have h3 : HasDerivAt (fun x : ℝ ↦ -(Real.exp (-x * u) / u))
              (-(Real.exp (-t * u) * -u / u)) t := h2.neg
          convert h3 using 1
          field_simp [hu.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 r)]
        simp only [neg_zero, zero_mul, Real.exp_zero]
        ring_nf
      have h_ioc : (∫ t in Ioc 0 r, F (t, u)) =
          u ^ (-s) * ∫ t in (0 : ℝ)..r, Real.exp (-t * u) := by
        rw [intervalIntegral.integral_of_le hr_pos.le, ← integral_const_mul]
      rw [h_ioc, h_ftc, div_eq_mul_inv, ← Real.rpow_neg_one u, ← mul_assoc,
        mul_comm (u ^ (-s)), mul_assoc, ← Real.rpow_add hu]
      ring_nf
    have h_tonelli :
        (∫⁻ t in Ioc 0 r, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (F (t, u))) =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioc 0 r, ENNReal.ofReal (F (t, u)) := by
      rw [← lintegral_prod (fun q : ℝ × ℝ ↦ ENNReal.ofReal (F q))
            (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable,
          ← lintegral_prod_symm (fun q : ℝ × ℝ ↦ ENNReal.ofReal (F q))
            (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    have h_lhs_int : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.Gamma (1 - s)) (Ioc 0 r) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith)).1.mul_const _
    have h_lhs_val : (∫ t in Ioc 0 r, t ^ (s - 1) * Real.Gamma (1 - s)) =
        (r ^ s / s) * Real.Gamma (1 - s) := by
      have hs_eq : s - 1 + 1 = s := sub_add_cancel s 1
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hr_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < s - 1)), hs_eq, Real.zero_rpow hs0.ne', sub_zero]
    have h_lhs_lint :
        (∫⁻ t in Ioc 0 r, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (F (t, u))) =
          ENNReal.ofReal ((r ^ s / s) * Real.Gamma (1 - s)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun t (ht : t ∈ Ioc 0 r) ↦ h_inner_u t ht.1),
          ← ofReal_integral_eq_lintegral_ofReal h_lhs_int
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t (ht : t ∈ Ioc 0 r) ↦
              mul_nonneg (Real.rpow_nonneg ht.1.le _)
                (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - s)).le),
          h_lhs_val]
    have h_rhs_lint :
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u * r)) * u ^ (-1 - s))) =
          ENNReal.ofReal ((r ^ s / s) * Real.Gamma (1 - s)) := by
      rw [← setLIntegral_congr_fun measurableSet_Ioi
            (fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ h_inner_t u hu),
          ← h_tonelli, h_lhs_lint]
    have h_rhs_int : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u * r)) * u ^ (-1 - s)) (Ioi 0) :=
      ⟨(by fun_prop :
          Measurable fun u : ℝ ↦ (1 - Real.exp (-u * r)) * u ^ (-1 - s)).aestronglyMeasurable,
        by
          rw [hasFiniteIntegral_iff_ofReal
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
              mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
                (Real.rpow_nonneg hu.le _)),
            h_rhs_lint]
          exact ENNReal.ofReal_lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal h_rhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
            mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
              (Real.rpow_nonneg hu.le _))] at h_rhs_lint
    have h_eq := (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
          (Real.rpow_nonneg hu.le _))
      (mul_nonneg (div_nonneg (Real.rpow_nonneg hr_pos.le _) hs0.le)
        (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - s)).le)).mp h_rhs_lint
    have hG_ne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - s)).ne'
    rw [h_eq]
    field_simp

/-- Every $L^p(\lambda)$ space with $1 \le p \le 2$ is a metric space of negative type
(`IsNegativeTypeMetric`). -/
theorem lp_isNegativeTypeMetric {X : Type*} [MeasurableSpace X]
    (lam : Measure X) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    IsNegativeTypeMetric (Lp ℝ (ENNReal.ofReal p) lam) := by
  have hp_pos : 0 < p := by linarith
  have h1p0 : 0 ≤ 1 / p := by positivity
  have h1p1 : 1 / p ≤ 1 := by
    rw [div_le_one hp_pos]
    exact hp1
  have hcomp := (TauCeti.isBernsteinFunction_rpow h1p0 h1p1).isConditionallyNegDef_comp
    (lp_rpow_isConditionallyNegDef lam hp1 hp2) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  refine hcomp.congr fun f g ↦ ?_
  rw [dist_eq_norm, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Every separable $L^p(\lambda)$ space with $1 < p \le 2$ is a metric space of strong negative
type (`IsStrongNegativeTypeMetric`; Linde 1986; Lyons 2013). -/
theorem lp_isStrongNegativeTypeMetric {X : Type*} [MeasurableSpace X]
    (lam : Measure X) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    [TopologicalSpace.SeparableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [mLp : MeasurableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [BorelSpace (Lp ℝ (ENNReal.ofReal p) lam)] :
    @IsStrongNegativeTypeMetric (Lp ℝ (ENNReal.ofReal p) lam) _ mLp := by
  let E := Lp ℝ (ENNReal.ofReal p) lam
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  refine ⟨lp_isNegativeTypeMetric lam hp1.le hp2, fun μ hμ_zero hμ_int hdouble0 ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  let s : ℝ := 1 / p
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := (div_lt_one hp_pos).mpr hp1
  let c : ℝ := s / Real.Gamma (1 - s)
  have hc_pos : 0 < c := div_pos hs0 (Real.Gamma_pos_of_pos (by linarith))
  have hc_ne : c ≠ 0 := hc_pos.ne'
  obtain ⟨z₀, hz₀⟩ := hμ_int
  have hdist_prod_int (m₁ m₂ : Measure E) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (hm₁ : m₁ ≤ totalVarMeasure μ) (hm₂ : m₂ ≤ totalVarMeasure μ) :
      Integrable (fun z : E × E ↦ dist z.1 z.2) (m₁.prod m₂) := by
    have h1 : Integrable (fun x : E ↦ dist x z₀) m₁ := hz₀.mono_measure hm₁
    have h2 : Integrable (fun y : E ↦ dist y z₀) m₂ := hz₀.mono_measure hm₂
    refine Integrable.mono' ((h1.mul_prod (integrable_const (1 : ℝ))).add
        ((integrable_const (1 : ℝ)).mul_prod h2))
      (by fun_prop : Continuous (fun z : E × E ↦ dist z.1 z.2)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    have htri := dist_triangle_right z.1 z.2 z₀
    dsimp only [Pi.add_apply]
    linarith
  let g : ℝ → ℝ := fun u ↦ signedDoubleIntegral μ (fun f₁ f₂ : E ↦ Real.exp (-u * dist f₁ f₂ ^ p))
  have hg_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ g u := by
    have hku_psd : Matrix.PosSemidef (fun f₁ f₂ : E ↦ Real.exp (-u * dist f₁ f₂ ^ p)) := by
      have h := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp
        (lp_rpow_isConditionallyNegDef lam hp1.le hp2)) u hu.le
      simpa [neg_mul, dist_eq_norm] using h
    have hku_cont :
        Continuous (Function.uncurry fun f₁ f₂ : E ↦ Real.exp (-u * dist f₁ f₂ ^ p)) := by
      unfold Function.uncurry
      fun_prop
    have hku_int : Integrable hku_psd.kolmogorovFeature (totalVarMeasure μ) := by
      have hdiag : Integrable (fun f : E ↦ Real.sqrt (Real.exp (-u * dist f f ^ p)))
          (totalVarMeasure μ) :=
        Integrable.of_bound
          (Real.continuous_sqrt.comp
            (hku_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
          1 (ae_of_all _ fun f ↦ by simp [Real.zero_rpow hp_pos.ne'])
      refine Integrable.mono' hdiag
        (hku_psd.continuous_kolmogorovFeature hku_cont).aestronglyMeasurable
        (ae_of_all _ fun f ↦ ?_)
      have hsq : ‖hku_psd.kolmogorovFeature f‖ ^ 2 = Real.exp (-u * dist f f ^ p) := by simp
      calc ‖hku_psd.kolmogorovFeature f‖
        _ = Real.sqrt (‖hku_psd.kolmogorovFeature f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (Real.exp (-u * dist f f ^ p)) := by rw [hsq]
    dsimp only [g]
    rw [← norm_signedKernelMeanEmbedding_sq hku_psd hku_int]
    exact sq_nonneg _
  have h_one_sub_eq (u : ℝ) (hu : 0 < u) :
      signedDoubleIntegral μ (fun f₁ f₂ : E ↦ 1 - Real.exp (-u * dist f₁ f₂ ^ p)) = -g u := by
    have h_int_const :
        Integrable (Function.uncurry fun _ _ : E ↦ (1 : ℝ))
          ((totalVarMeasure μ).prod (totalVarMeasure μ)) := integrable_const _
    have h_int_exp :
        Integrable (Function.uncurry fun f₁ f₂ : E ↦ Real.exp (-u * dist f₁ f₂ ^ p))
          ((totalVarMeasure μ).prod (totalVarMeasure μ)) :=
      Integrable.of_bound
        (by fun_prop : Continuous (Function.uncurry fun f₁ f₂ : E ↦
          Real.exp (-u * dist f₁ f₂ ^ p))).aestronglyMeasurable
        1 (ae_of_all _ fun z ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p]))
    have h_sd_const : signedDoubleIntegral μ (fun _ _ : E ↦ (1 : ℝ)) = 0 := by
      have h_in : signedIntegral μ (fun _ : E ↦ (1 : ℝ)) = 0 := by
        rw [signedIntegral_def, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one, sub_eq_zero]
        exact congrArg ENNReal.toReal ((isZeroTotalMass_iff_posPart_eq_negPart_univ μ).mp hμ_zero)
      rw [signedDoubleIntegral_def]
      have h_out : (fun _ : E ↦ signedIntegral μ (fun _ : E ↦ (1 : ℝ))) = fun _ : E ↦ (0 : ℝ) :=
        funext fun _ ↦ h_in
      rw [h_out, signedIntegral_def]
      simp
    have h_sd_sub :
        signedDoubleIntegral μ (fun f₁ f₂ : E ↦ 1 - Real.exp (-u * dist f₁ f₂ ^ p)) =
          signedDoubleIntegral μ (fun _ _ : E ↦ (1 : ℝ)) -
            signedDoubleIntegral μ (fun f₁ f₂ : E ↦ Real.exp (-u * dist f₁ f₂ ^ p)) := by
      rw [signedDoubleIntegral_eq_prod_integrals μ
          (k := fun f₁ f₂ : E ↦ 1 - Real.exp (-u * dist f₁ f₂ ^ p)) (h_int_const.sub h_int_exp),
        signedDoubleIntegral_eq_prod_integrals μ h_int_const,
        signedDoubleIntegral_eq_prod_integrals μ h_int_exp]
      change Integrable (fun _ : E × E ↦ (1 : ℝ))
        ((totalVarMeasure μ).prod (totalVarMeasure μ)) at h_int_const
      change Integrable (fun z : E × E ↦ Real.exp (-u * dist z.1 z.2 ^ p))
        ((totalVarMeasure μ).prod (totalVarMeasure μ)) at h_int_exp
      have hp_le : posPart μ ≤ totalVarMeasure μ := posPart_le_totalVarMeasure μ
      have hn_le : negPart μ ≤ totalVarMeasure μ := negPart_le_totalVarMeasure μ
      rw [integral_sub (h_int_const.mono_measure (Measure.prod_mono hp_le hp_le))
          (h_int_exp.mono_measure (Measure.prod_mono hp_le hp_le)),
        integral_sub (h_int_const.mono_measure (Measure.prod_mono hp_le hn_le))
          (h_int_exp.mono_measure (Measure.prod_mono hp_le hn_le)),
        integral_sub (h_int_const.mono_measure (Measure.prod_mono hn_le hp_le))
          (h_int_exp.mono_measure (Measure.prod_mono hn_le hp_le)),
        integral_sub (h_int_const.mono_measure (Measure.prod_mono hn_le hn_le))
          (h_int_exp.mono_measure (Measure.prod_mono hn_le hn_le))]
      ring
    rw [h_sd_sub, h_sd_const, zero_sub]
  have hg_cont : ContinuousOn g (Ioi 0) := by
    intro u₀ hu₀
    have h_sd_prod (u : ℝ) (hu : 0 < u) :
        g u = (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((posPart μ).prod (posPart μ))) -
              (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((posPart μ).prod (negPart μ))) -
              (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((negPart μ).prod (posPart μ))) +
              (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((negPart μ).prod (negPart μ))) := by
      dsimp only [g]
      rw [signedDoubleIntegral_eq_prod_integrals μ (Integrable.of_bound
        (by fun_prop : Continuous (Function.uncurry fun f₁ f₂ : E ↦
          Real.exp (-u * dist f₁ f₂ ^ p))).aestronglyMeasurable
        1 (ae_of_all _ fun z ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))]
    have h_term_cont (m₁ m₂ : Measure E) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        ContinuousWithinAt
          (fun u : ℝ ↦ ∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂(m₁.prod m₂))
          (Ioi 0) u₀ := by
      refine (continuousAt_of_dominated
        (bound := fun _ : E × E ↦ (1 : ℝ))
        (F := fun u : ℝ ↦ fun z : E × E ↦ Real.exp (-u * dist z.1 z.2 ^ p))
        (x₀ := u₀)
        (eventually_of_mem (Ioi_mem_nhds hu₀) fun u _ ↦
          (by fun_prop :
            Continuous fun z : E × E ↦ Real.exp (-u * dist z.1 z.2 ^ p)).aestronglyMeasurable)
        (eventually_of_mem (Ioi_mem_nhds hu₀) fun u (hu : 0 < u) ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p]))
        (integrable_const _)
        (ae_of_all _ fun z ↦ by fun_prop)).continuousWithinAt
    have h_eq_on : Set.EqOn g (fun u : ℝ ↦
        (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((posPart μ).prod (posPart μ))) -
        (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((posPart μ).prod (negPart μ))) -
        (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((negPart μ).prod (posPart μ))) +
        (∫ z : E × E, Real.exp (-u * dist z.1 z.2 ^ p) ∂((negPart μ).prod (negPart μ)))) (Ioi 0) :=
      fun u hu ↦ h_sd_prod u hu
    rw [continuousWithinAt_congr h_eq_on (h_sd_prod u₀ hu₀)]
    exact (((h_term_cont _ _).sub (h_term_cont _ _)).sub (h_term_cont _ _)).add (h_term_cont _ _)
  have h_pair_fubini (m₁ m₂ : Measure E) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (hm₁ : m₁ ≤ totalVarMeasure μ) (hm₂ : m₂ ≤ totalVarMeasure μ) :
      IntegrableOn
          (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂)) *
            u ^ (-1 - s)) (Ioi 0) ∧
        (∫ u in Ioi (0 : ℝ),
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂)) * u ^ (-1 - s)) =
          c⁻¹ * ∫ z : E × E, dist z.1 z.2 ∂(m₁.prod m₂) := by
    let Φ : ℝ × (E × E) → ℝ := fun q ↦
      (1 - Real.exp (-q.1 * dist q.2.1 q.2.2 ^ p)) * q.1 ^ (-1 - s)
    have hΦ_meas : Measurable Φ := by
      unfold Φ
      fun_prop
    have hΦ_nn (u : ℝ) (hu : 0 < u) (z : E × E) : 0 ≤ Φ (u, z) :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))
        (Real.rpow_nonneg hu.le _)
    have h_inner_u (z : E × E) :
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z))) =
          ENNReal.ofReal (c⁻¹ * dist z.1 z.2) := by
      have hid := rpow_eq_const_mul_integral_one_sub_exp hs0 hs1
        (Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p)
      rw [← Real.rpow_mul dist_nonneg] at hid
      have hps : p * s = 1 := mul_one_div_cancel hp_pos.ne'
      rw [hps, Real.rpow_one] at hid
      have hint_u : IntegrableOn (fun u : ℝ ↦ Φ (u, z)) (Ioi 0) := by
        refine ⟨(by unfold Φ; fun_prop : Measurable fun u : ℝ ↦ Φ (u, z)).aestronglyMeasurable, ?_⟩
        have h_eq_c : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z))) ≤
            ENNReal.ofReal (c⁻¹ * dist z.1 z.2) := by
          have h_seq : Tendsto
              (fun n : ℕ ↦ ∫⁻ u in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), ENNReal.ofReal (Φ (u, z)))
              atTop (𝓝 (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z)))) := by
            have h_eq_union : (⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
              ext u
              simp only [mem_iUnion, mem_Ioc, mem_Ioi]
              constructor
              · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
              · intro hu
                obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / u)
                obtain ⟨n₂, hn₂⟩ := exists_nat_gt u
                refine ⟨max n₁ n₂, ?_, ?_⟩
                · rw [div_lt_iff₀ (by positivity)]
                  have hle : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
                  have h1 : u * (1 / u) = 1 := mul_one_div_cancel hu.ne'
                  nlinarith
                · have hle : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
                  linarith
            have h_mon : Monotone fun n : ℕ ↦
                (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
                  (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z))) := by
              intro m n hmn u
              exact Set.indicator_le_indicator_of_subset
                (Ioc_subset_Ioc
                  (div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (by exact_mod_cast Nat.add_le_add_right hmn 1))
                  (by exact_mod_cast Nat.add_le_add_right hmn 1))
                (fun _ ↦ bot_le) u
            have h_sup : (⨆ n : ℕ, (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
                (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z)))) =
                (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z))) := by
              rw [← h_eq_union]
              ext u
              simp only [iSup_apply]
              by_cases hu : ∃ i : ℕ, u ∈ Ioc (1 / ((i : ℝ) + 1)) ((i : ℝ) + 1)
              · obtain ⟨i₀, hi₀⟩ := hu
                have hmem : u ∈ ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) :=
                  Set.mem_iUnion.mpr ⟨i₀, hi₀⟩
                trans ENNReal.ofReal (Φ (u, z))
                · refine le_antisymm (iSup_le fun i ↦ ?_)
                    (le_iSup_of_le i₀ (by rw [Set.indicator_of_mem hi₀]))
                  by_cases hi : u ∈ Ioc (1 / ((i : ℝ) + 1)) ((i : ℝ) + 1)
                  · rw [Set.indicator_of_mem hi]
                  · rw [Set.indicator_of_notMem hi]; exact bot_le
                · exact (Set.indicator_of_mem hmem (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z)))).symm
              · have hnot : u ∉ ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
                  simpa [Set.mem_iUnion] using hu
                trans (0 : ENNReal)
                · have hzero : ∀ i : ℕ, (Ioc (1 / ((i : ℝ) + 1)) ((i : ℝ) + 1)).indicator
                      (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z))) u = 0 := fun i ↦
                    Set.indicator_of_notMem (fun h ↦ hu ⟨i, h⟩) _
                  simp_rw [hzero]
                  simp
                · exact (Set.indicator_of_notMem hnot (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z)))).symm
            have h_lint_eq (s : Set ℝ) (hs : MeasurableSet s) :
                (∫⁻ u in s, ENNReal.ofReal (Φ (u, z))) =
                  ∫⁻ u, s.indicator (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z))) u :=
              (lintegral_indicator hs _).symm
            have h_meas_n (n : ℕ) :
                Measurable ((Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
                  (fun u : ℝ ↦ ENNReal.ofReal (Φ (u, z)))) :=
              (ENNReal.measurable_ofReal.comp
                (by unfold Φ; fun_prop : Measurable fun u : ℝ ↦ Φ (u, z))).indicator
                measurableSet_Ioc
            simp_rw [h_lint_eq _ measurableSet_Ioc]
            rw [h_lint_eq _ measurableSet_Ioi, ← h_sup]
            simp_rw [iSup_apply]
            rw [lintegral_iSup h_meas_n h_mon]
            exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (h_mon hmn)
          have h_bd_n (n : ℕ) :
              (∫⁻ u in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), ENNReal.ofReal (Φ (u, z))) ≤
                ENNReal.ofReal (c⁻¹ * dist z.1 z.2) := by
            have h_cont_on : ContinuousOn (fun u : ℝ ↦ Φ (u, z))
                (Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
              intro u hu
              have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
              unfold Φ
              exact ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
                (continuousAt_id.neg.mul continuousAt_const))).mul
                (continuousAt_id.rpow_const (Or.inl hu_pos.ne'))).continuousWithinAt
            have hint_n : IntegrableOn (fun u : ℝ ↦ Φ (u, z))
                (Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) :=
              h_cont_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
            rw [← ofReal_integral_eq_lintegral_ofReal hint_n
              (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
                hΦ_nn u (lt_trans (by positivity) hu.1) z)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h_le_ioi : (∫ u in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), Φ (u, z)) ≤
                ∫ u in Ioi (0 : ℝ), Φ (u, z) := by
              have hint_ioi : IntegrableOn (fun u : ℝ ↦ Φ (u, z)) (Ioi 0) := by
                rcases (dist_nonneg (x := z.1) (y := z.2)).eq_or_lt with h0 | hpos
                · have h0' : (fun u : ℝ ↦ Φ (u, z)) = 0 := by
                    ext u; simp [Φ, ← h0, Real.zero_rpow hp_pos.ne']
                  rw [h0']; exact integrableOn_zero
                · have h_split : (Ioi (0 : ℝ)) = Ioc 0 1 ∪ Ioi 1 :=
                    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
                  rw [h_split]
                  refine IntegrableOn.union ?_ ?_
                  · have hdom1 : IntegrableOn (fun u : ℝ ↦ dist z.1 z.2 ^ p * u ^ (-s)) (Ioc 0 1) :=
                      (intervalIntegral.intervalIntegrable_rpow'
                        (r := -s) (by linarith)).1.const_mul _
                    refine hdom1.mono'
                      (by unfold Φ; fun_prop : Measurable fun u : ℝ ↦ Φ (u, z)).aestronglyMeasurable
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
                    rw [Real.norm_of_nonneg (hΦ_nn u hu.1 z)]
                    dsimp only [Φ]
                    have hexp_le : 1 - Real.exp (-u * dist z.1 z.2 ^ p) ≤ u * dist z.1 z.2 ^ p := by
                      have h1 := Real.add_one_le_exp (-u * dist z.1 z.2 ^ p)
                      linarith
                    calc (1 - Real.exp (-u * dist z.1 z.2 ^ p)) * u ^ (-1 - s)
                      _ ≤ (u * dist z.1 z.2 ^ p) * u ^ (-1 - s) :=
                        mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hu.1.le _)
                      _ = dist z.1 z.2 ^ p * (u ^ (1 : ℝ) * u ^ (-1 - s)) := by
                        rw [Real.rpow_one]; ring
                      _ = dist z.1 z.2 ^ p * u ^ (-s) := by
                        rw [← Real.rpow_add hu.1]; ring_nf
                  · have hdom2 : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) * u ^ (-1 - s)) (Ioi 1) := by
                      refine (integrableOn_Ioi_rpow_of_lt
                        (by linarith : -1 - s < -1) zero_lt_one).congr_fun
                        (fun u _ ↦ by simp) measurableSet_Ioi
                    refine hdom2.mono'
                      (by unfold Φ; fun_prop : Measurable fun u : ℝ ↦ Φ (u, z)).aestronglyMeasurable
                      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_)
                    rw [Real.norm_of_nonneg (hΦ_nn u (zero_lt_one.trans hu) z)]
                    dsimp only [Φ]
                    have hle1 : 1 - Real.exp (-u * dist z.1 z.2 ^ p) ≤ 1 := by
                      linarith [Real.exp_nonneg (-u * dist z.1 z.2 ^ p)]
                    exact mul_le_mul_of_nonneg_right hle1
                      (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
              exact setIntegral_mono_set hint_ioi
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hΦ_nn u hu z)
                (ae_of_all _ fun u (hu : u ∈ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) ↦
                  (lt_trans (by positivity) hu.1 : u ∈ Ioi (0 : ℝ)))
            calc (∫ u in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), Φ (u, z))
              _ ≤ ∫ u in Ioi (0 : ℝ), Φ (u, z) := h_le_ioi
              _ = c⁻¹ * dist z.1 z.2 := by
                rw [hid, inv_mul_cancel_left₀ hc_ne]
          exact le_of_tendsto' h_seq h_bd_n
        have h_enorm : (∫⁻ u in Ioi (0 : ℝ), ‖Φ (u, z)‖ₑ) =
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z)) :=
          setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦
            Real.eNorm_eq_ofReal (hΦ_nn u hu z)
        rw [HasFiniteIntegral, h_enorm]
        exact lt_of_le_of_lt h_eq_c ENNReal.ofReal_lt_top
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hΦ_nn u hu z),
        hid, inv_mul_cancel_left₀ hc_ne]
    have h_inner_z (u : ℝ) (hu : 0 < u) :
        (∫⁻ z : E × E, ENNReal.ofReal (Φ (u, z)) ∂(m₁.prod m₂)) =
          ENNReal.ofReal ((∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂)) *
            u ^ (-1 - s)) := by
      have hint_z : Integrable (fun z : E × E ↦ Φ (u, z)) (m₁.prod m₂) :=
        Integrable.of_bound
          (by fun_prop : Continuous fun z : E × E ↦
            (1 - Real.exp (-u * dist z.1 z.2 ^ p)) * u ^ (-1 - s)).aestronglyMeasurable
          (1 * u ^ (-1 - s))
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (hΦ_nn u hu z)]
            dsimp only [Φ]
            have hle1 : 1 - Real.exp (-u * dist z.1 z.2 ^ p) ≤ 1 := by
              linarith [Real.exp_nonneg (-u * dist z.1 z.2 ^ p)]
            exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hu.le _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun z ↦ hΦ_nn u hu z)]
      congr 1
      dsimp only [Φ]
      exact integral_mul_const _ _
    have h_tonelli :
        (∫⁻ u in Ioi (0 : ℝ), ∫⁻ z : E × E, ENNReal.ofReal (Φ (u, z)) ∂(m₁.prod m₂)) =
          ∫⁻ z : E × E, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z))) ∂(m₁.prod m₂) := by
      rw [← lintegral_prod (fun q : ℝ × (E × E) ↦ ENNReal.ofReal (Φ q))
            (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable,
          ← lintegral_prod_symm (fun q : ℝ × (E × E) ↦ ENNReal.ofReal (Φ q))
            (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable]
    have h_rhs_val :
        (∫⁻ z : E × E, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Φ (u, z))) ∂(m₁.prod m₂)) =
          ENNReal.ofReal (c⁻¹ * ∫ z : E × E, dist z.1 z.2 ∂(m₁.prod m₂)) := by
      simp_rw [h_inner_u]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hdist_prod_int m₁ m₂ hm₁ hm₂).const_mul c⁻¹)
        (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) dist_nonneg),
        integral_const_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ h_inner_z u hu)] at h_tonelli
    rw [h_rhs_val] at h_tonelli
    have h_cont_final : ContinuousOn
        (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂)) *
          u ^ (-1 - s)) (Ioi 0) := by
      intro u₀ hu₀
      have h_int_cont : ContinuousWithinAt
          (fun u : ℝ ↦ ∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂))
          (Ioi 0) u₀ := by
        refine (continuousAt_of_dominated
          (bound := fun _ : E × E ↦ (2 : ℝ))
          (F := fun u : ℝ ↦ fun z : E × E ↦ 1 - Real.exp (-u * dist z.1 z.2 ^ p))
          (x₀ := u₀)
          (eventually_of_mem (Ioi_mem_nhds hu₀) fun u _ ↦
            (by fun_prop : Continuous fun z : E × E ↦
              1 - Real.exp (-u * dist z.1 z.2 ^ p)).aestronglyMeasurable)
          (eventually_of_mem (Ioi_mem_nhds hu₀) fun u (hu : 0 < u) ↦ ae_of_all _ fun z ↦ by
            have h0 : 0 ≤ 1 - Real.exp (-u * dist z.1 z.2 ^ p) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p]))
            rw [Real.norm_of_nonneg h0]
            linarith [Real.exp_nonneg (-u * dist z.1 z.2 ^ p)])
          (integrable_const _)
          (ae_of_all _ fun z ↦ by fun_prop)).continuousWithinAt
      exact h_int_cont.mul
        ((continuousAt_id.rpow_const (Or.inl hu₀.ne')).continuousWithinAt)
    have h_int_final : IntegrableOn
        (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂(m₁.prod m₂)) *
          u ^ (-1 - s)) (Ioi 0) := by
      refine ⟨h_cont_final.aestronglyMeasurable measurableSet_Ioi, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
          mul_nonneg (integral_nonneg fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))
            (Real.rpow_nonneg hu.le _)),
        h_tonelli]
      exact ENNReal.ofReal_lt_top
    refine ⟨h_int_final, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_final
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (integral_nonneg fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))
          (Real.rpow_nonneg hu.le _))] at h_tonelli
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (integral_nonneg fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))
          (Real.rpow_nonneg hu.le _))
      (mul_nonneg (inv_nonneg.mpr hc_pos.le)
        (integral_nonneg fun _ ↦ dist_nonneg))).mp h_tonelli
  obtain ⟨hint_pp, hval_pp⟩ := h_pair_fubini (posPart μ) (posPart μ)
    (posPart_le_totalVarMeasure μ) (posPart_le_totalVarMeasure μ)
  obtain ⟨hint_pq, hval_pq⟩ := h_pair_fubini (posPart μ) (negPart μ)
    (posPart_le_totalVarMeasure μ) (negPart_le_totalVarMeasure μ)
  obtain ⟨hint_qp, hval_qp⟩ := h_pair_fubini (negPart μ) (posPart μ)
    (negPart_le_totalVarMeasure μ) (posPart_le_totalVarMeasure μ)
  obtain ⟨hint_qq, hval_qq⟩ := h_pair_fubini (negPart μ) (negPart μ)
    (negPart_le_totalVarMeasure μ) (negPart_le_totalVarMeasure μ)
  have h_tot_eq : Set.EqOn (fun u : ℝ ↦ (-g u) * u ^ (-1 - s))
      (((fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
        ∂((posPart μ).prod (posPart μ))) * u ^ (-1 - s)) -
       (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
        ∂((posPart μ).prod (negPart μ))) * u ^ (-1 - s)) -
       (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
        ∂((negPart μ).prod (posPart μ))) * u ^ (-1 - s))) +
      (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
        ∂((negPart μ).prod (negPart μ))) * u ^ (-1 - s))) (Ioi 0) := by
    intro u (hu : 0 < u)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [← h_one_sub_eq u hu, signedDoubleIntegral_eq_prod_integrals μ (Integrable.of_bound
      (by fun_prop : Continuous (Function.uncurry fun f₁ f₂ : E ↦
        1 - Real.exp (-u * dist f₁ f₂ ^ p))).aestronglyMeasurable
      2 (ae_of_all _ fun z ↦ by
        dsimp only [Function.uncurry]
        have h0 : 0 ≤ 1 - Real.exp (-u * dist z.1 z.2 ^ p) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p]))
        rw [Real.norm_of_nonneg h0]
        linarith [Real.exp_nonneg (-u * dist z.1 z.2 ^ p)]))]
    ring
  have h_tot_int : IntegrableOn (fun u : ℝ ↦ (-g u) * u ^ (-1 - s)) (Ioi 0) :=
    (((hint_pp.sub hint_pq).sub hint_qp).add hint_qq).congr_fun h_tot_eq.symm measurableSet_Ioi
  have h_tot_zero : (∫ u in Ioi (0 : ℝ), (-g u) * u ^ (-1 - s)) = 0 := by
    have h_sum_int :
        (∫ u in Ioi (0 : ℝ),
          (((fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
            ∂((posPart μ).prod (posPart μ))) * u ^ (-1 - s)) -
           (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
            ∂((posPart μ).prod (negPart μ))) * u ^ (-1 - s)) -
           (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
            ∂((negPart μ).prod (posPart μ))) * u ^ (-1 - s))) +
          (fun u : ℝ ↦ (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p))
            ∂((negPart μ).prod (negPart μ))) * u ^ (-1 - s))) u) =
        c⁻¹ * signedDoubleIntegral μ dist := by
      have hsub1 : IntegrableOn
          (fun u : ℝ ↦
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂((posPart μ).prod (posPart μ))) *
              u ^ (-1 - s) -
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂((posPart μ).prod (negPart μ))) *
              u ^ (-1 - s)) (Ioi 0) :=
        IntegrableOn.sub hint_pp hint_pq
      have hsub2 : IntegrableOn
          (fun u : ℝ ↦
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂((posPart μ).prod (posPart μ))) *
              u ^ (-1 - s) -
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂((posPart μ).prod (negPart μ))) *
              u ^ (-1 - s) -
            (∫ z : E × E, (1 - Real.exp (-u * dist z.1 z.2 ^ p)) ∂((negPart μ).prod (posPart μ))) *
              u ^ (-1 - s)) (Ioi 0) :=
        IntegrableOn.sub hsub1 hint_qp
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [integral_add hsub2 hint_qq, integral_sub hsub1 hint_qp, integral_sub hint_pp hint_pq,
        hval_pp, hval_pq, hval_qp, hval_qq]
      have hsd_prod := signedDoubleIntegral_eq_prod_integrals μ (k := dist)
        (hdist_prod_int (totalVarMeasure μ) (totalVarMeasure μ) le_rfl le_rfl)
      rw [hsd_prod]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_tot_eq, h_sum_int, hdouble0, mul_zero]
  have hg_int : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-1 - s)) (Ioi 0) := by
    have heq : (fun u : ℝ ↦ g u * u ^ (-1 - s)) = fun u : ℝ ↦ -((-g u) * u ^ (-1 - s)) := by
      ext u; ring
    rw [heq]
    exact h_tot_int.neg
  have hg_int_zero : (∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - s)) = 0 := by
    have heq : (fun u : ℝ ↦ g u * u ^ (-1 - s)) = fun u : ℝ ↦ -((-g u) * u ^ (-1 - s)) := by
      ext u; ring
    rw [heq, integral_neg, h_tot_zero, neg_zero]
  have hg_ae_zero : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), g u = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (hg_nonneg u hu) (Real.rpow_nonneg hu.le _)) hg_int).mp hg_int_zero
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with u hu_prod hu_pos
    have hupos : u ^ (-1 - s) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
    exact (mul_eq_zero.mp hu_prod).resolve_right hupos
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hpos : 0 < g 1 := lt_of_le_of_ne (hg_nonneg 1 zero_lt_one) (Ne.symm hne)
    have hopen : IsOpen {u : ℝ | u ∈ Ioi (0 : ℝ) ∧ 0 < g u} :=
      hg_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have h_meas_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) {u : ℝ | u ∈ Ioi (0 : ℝ) ∧ 0 < g u} := by
      rw [Measure.restrict_apply hopen.measurableSet]
      have hsub : {u : ℝ | u ∈ Ioi (0 : ℝ) ∧ 0 < g u} ∩ Ioi 0 =
          {u : ℝ | u ∈ Ioi (0 : ℝ) ∧ 0 < g u} := Set.inter_eq_left.mpr fun _ h ↦ h.1
      rw [hsub]
      exact hopen.measure_pos volume ⟨1, zero_lt_one, hpos⟩
    have h_meas_zero : (volume.restrict (Ioi (0 : ℝ))) {u : ℝ | u ∈ Ioi (0 : ℝ) ∧ 0 < g u} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hg_ae_zero] with u hu hmem
      linarith [hmem.2]
    exact h_meas_pos.ne' h_meas_zero
  -- Schoenberg isometric embedding of `(E, dist ^ (p / 2))` into a separable Hilbert space `H₀`
  let K₀ : E → E → ℝ := fun f₁ f₂ ↦
    (1 / 2 : ℝ) * (dist f₁ 0 ^ p + dist f₂ 0 ^ p - dist f₁ f₂ ^ p)
  have hK₀_psd : Matrix.PosSemidef K₀ := by
    have hcnd : TauCeti.IsConditionallyNegDef (fun f₁ f₂ : E ↦ dist f₁ f₂ ^ p) := by
      simpa [dist_eq_norm] using lp_rpow_isConditionallyNegDef lam hp1.le hp2
    exact schoenbergKernel_posSemidef hcnd (fun x y ↦ by rw [dist_comm])
      (fun x ↦ by simp [Real.zero_rpow hp_pos.ne']) (0 : E)
  let H₀ := hK₀_psd.KolmogorovSpace
  let Ψ : E → H₀ := hK₀_psd.kolmogorovFeature
  have hΨ_norm_sq (f₁ f₂ : E) : ‖Ψ f₁ - Ψ f₂‖ ^ 2 = dist f₁ f₂ ^ p := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hK₀_psd.inner_kolmogorovFeature, hK₀_psd.inner_kolmogorovFeature,
      hK₀_psd.inner_kolmogorovFeature, hK₀_psd.inner_kolmogorovFeature]
    dsimp only [K₀]
    simp only [dist_self, Real.zero_rpow hp_pos.ne', dist_comm f₂ f₁]
    ring
  have hΨ_dist (f₁ f₂ : E) : dist (Ψ f₁) (Ψ f₂) = dist f₁ f₂ ^ (p / 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hΨ_norm_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul dist_nonneg]
    ring_nf
  have hΨ_cont : Continuous Ψ := by
    rw [Metric.continuous_iff]
    intro f₀ ε hε
    refine ⟨ε ^ (2 / p), Real.rpow_pos_of_pos hε _, fun f hf ↦ ?_⟩
    rw [hΨ_dist]
    calc dist f f₀ ^ (p / 2)
      _ < (ε ^ (2 / p)) ^ (p / 2) := Real.rpow_lt_rpow dist_nonneg hf (by positivity)
      _ = ε := by
        rw [← Real.rpow_mul hε.le]
        have h_one : (2 / p) * (p / 2) = 1 := by field_simp
        rw [h_one, Real.rpow_one]
  have : TopologicalSpace.SeparableSpace H₀ := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    refine separableSpace_of_dense_span (hD_count.image Ψ) ?_
    rw [eq_top_iff, ← hK₀_psd.kolmogorovFeature_dense]
    have hle : Submodule.span ℝ (Set.range Ψ) ≤ (Submodule.span ℝ (Ψ '' D)).topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, rfl⟩
      have hmem_cl : Ψ f ∈ closure (Ψ '' D) :=
        image_closure_subset_closure_image hΨ_cont ⟨f, hD_dense f, rfl⟩
      exact closure_mono (fun _ hx ↦ Submodule.subset_span hx) hmem_cl
    exact Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range Ψ)) hle
      (Submodule.span ℝ (Ψ '' D)).isClosed_topologicalClosure
  let _ : MeasurableSpace H₀ := borel H₀
  have : BorelSpace H₀ := ⟨rfl⟩
  let P_H : Measure H₀ := (posPart μ).map Ψ
  let Q_H : Measure H₀ := (negPart μ).map Ψ
  let ν : SignedMeasure H₀ := signedDiff P_H Q_H
  have hν_sd0 : signedDoubleIntegral ν (gaussianKernelScaled 1 : H₀ → H₀ → ℝ) = 0 := by
    have h_cont_g : Continuous (Function.uncurry (gaussianKernelScaled 1 : H₀ → H₀ → ℝ)) := by
      simp only [Function.uncurry_def, gaussianKernelScaled_apply]
      fun_prop
    have h_int_g (m₁ m₂ : Measure H₀) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        Integrable (Function.uncurry (gaussianKernelScaled 1 : H₀ → H₀ → ℝ)) (m₁.prod m₂) :=
      Integrable.of_bound h_cont_g.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        simp only [Function.uncurry, gaussianKernelScaled_apply]
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z.1 - z.2‖]))
    have h_sect_g (x : H₀) :
        Integrable (gaussianKernelScaled 1 x) (P_H + Q_H) :=
      Integrable.of_bound
        (by simp only [gaussianKernelScaled_apply]; fun_prop :
          Continuous fun y : H₀ ↦ gaussianKernelScaled 1 x y).aestronglyMeasurable
        1 (ae_of_all _ fun y ↦ by
          simp only [gaussianKernelScaled_apply]
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖]))
    have h_map_int (m₁ m₂ : Measure E) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        (∫ z : H₀ × H₀, gaussianKernelScaled 1 z.1 z.2 ∂((m₁.map Ψ).prod (m₂.map Ψ))) =
          ∫ z : E × E, Real.exp (-1 * dist z.1 z.2 ^ p) ∂(m₁.prod m₂) := by
      change (∫ z : H₀ × H₀, Function.uncurry (gaussianKernelScaled 1 : H₀ → H₀ → ℝ) z
          ∂((m₁.map Ψ).prod (m₂.map Ψ))) = _
      rw [Measure.map_prod_map m₁ m₂ hΨ_cont.measurable hΨ_cont.measurable,
        integral_map (hΨ_cont.measurable.prodMap hΨ_cont.measurable).aemeasurable
          h_cont_g.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [Function.uncurry, gaussianKernelScaled_apply, Prod.map]
      rw [hΨ_norm_sq]
    have h_prod_eq (m₁ m₂ : Measure H₀) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        (∫ x, ∫ y, gaussianKernelScaled 1 x y ∂m₂ ∂m₁) =
          ∫ z : H₀ × H₀, gaussianKernelScaled 1 z.1 z.2 ∂(m₁.prod m₂) :=
      (integral_prod (Function.uncurry (gaussianKernelScaled 1 : H₀ → H₀ → ℝ)) (h_int_g m₁ m₂)).symm
    dsimp only [ν]
    rw [signedDoubleIntegral_signedDiff P_H Q_H (h_int_g _ _) h_sect_g,
      h_prod_eq P_H P_H, h_prod_eq P_H Q_H, h_prod_eq Q_H P_H, h_prod_eq Q_H Q_H,
      h_map_int (posPart μ) (posPart μ), h_map_int (posPart μ) (negPart μ),
      h_map_int (negPart μ) (posPart μ), h_map_int (negPart μ) (negPart μ)]
    have hg1' := hg1
    dsimp only [g] at hg1'
    rw [signedDoubleIntegral_eq_prod_integrals μ (Integrable.of_bound
      (by fun_prop : Continuous (Function.uncurry fun f₁ f₂ : E ↦
        Real.exp (-1 * dist f₁ f₂ ^ p))).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := z.2)) p])))] at hg1'
    linarith
  have hν0 : ν = 0 := by
    by_contra hne
    exact ((gaussianKernelScaled_isIntegrallyStrictlyPosDef (c := 1) zero_lt_one)
      ν (Set.mem_univ ν) hne).ne' hν_sd0
  have hPQ_H : P_H = Q_H := (signedDiff_eq_zero_iff P_H Q_H).mp hν0
  have hU_eq (U : Set E) (hU : IsOpen U) : (posPart μ) U = (negPart μ) U := by
    let V : Set H₀ := ⋃ (x ∈ U) (r : ℝ) (_ : 0 < r ∧ Metric.ball x r ⊆ U),
      Metric.ball (Ψ x) (r ^ (p / 2))
    have hV_open : IsOpen V :=
      isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hV_pre : Ψ ⁻¹' V = U := by
      ext y
      simp only [V, mem_preimage, mem_iUnion, exists_prop, Metric.mem_ball]
      constructor
      · rintro ⟨x, _, r, ⟨hr, hsub⟩, hdist⟩
        rw [hΨ_dist] at hdist
        have hyx : dist y x < r := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (Real.rpow_le_rpow hr.le hge (by positivity)) hdist
        exact hsub hyx
      · intro hy
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU y hy
        exact ⟨y, hy, r, ⟨hr, hsub⟩, by rw [dist_self]; exact Real.rpow_pos_of_pos hr _⟩
    have h1 : (posPart μ) U = P_H V := by
      rw [← hV_pre]
      exact (Measure.map_apply hΨ_cont.measurable hV_open.measurableSet).symm
    have h2 : (negPart μ) U = Q_H V := by
      rw [← hV_pre]
      exact (Measure.map_apply hΨ_cont.measurable hV_open.measurableSet).symm
    rw [h1, h2, hPQ_H]
  have hPQ : posPart μ = negPart μ :=
    ext_of_generate_finite {U : Set E | IsOpen U}
      BorelSpace.measurable_eq isPiSystem_isOpen hU_eq (by rw [← hU_eq Set.univ isOpen_univ])
  exact (eq_zero_iff_posPart_eq_negPart μ).mpr hPQ

/-- Positive semidefiniteness of radial Laplace kernels $k(f, g) = \varphi(\|f - g\|_{L^p})$ on
separable $L^p(\lambda)$ for $1 \le p \le 2$ and $\varphi \in \Phi_\infty$. -/
theorem lpRadialLaplaceKernel_posSemidef {X : Type*} [MeasurableSpace X]
    (lam : Measure X) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    [TopologicalSpace.SeparableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ) :
    Matrix.PosSemidef (fun f g : Lp ℝ (ENNReal.ofReal p) lam ↦ φ (dist f g)) := by
  let _ : MeasurableSpace (Lp ℝ (ENNReal.ofReal p) lam) := borel _
  have : OpensMeasurableSpace (Lp ℝ (ENNReal.ofReal p) lam) := ⟨le_rfl⟩
  exact strongNegativeTypeKernel_posSemidef (lp_isNegativeTypeMetric lam hp1 hp2) hφ

/-- **Corollary 4.4**: On any separable $L^p(\lambda)$ space with
$1 < p \le 2$ and any $\varphi \in \Phi_\infty^+$, the radial kernel
$k(f, g) := \varphi(\|f - g\|_{L^p})$ is characteristic on $L^p(\lambda)$, i.e., integrally
strictly positive definite with respect to $\mathcal{M}_0(L^p(\lambda))$. -/
theorem lpRadialLaplaceKernel_isCharacteristic {X : Type*} [MeasurableSpace X]
    (lam : Measure X) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)]
    [TopologicalSpace.SeparableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [mLp : MeasurableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [BorelSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    @IsCharacteristicKernel _ mLp _
      (lpRadialLaplaceKernel_posSemidef lam hp1.le hp2 hφ.toIsLaplaceKernelProfile) := by
  have : SecondCountableTopology (Lp ℝ (ENNReal.ofReal p) lam) :=
    UniformSpace.secondCountable_of_separable _
  exact strongNegativeTypeKernel_isCharacteristic
    (lp_isStrongNegativeTypeMetric lam hp1 hp2) hφ

end LpLaplaceKernel

end Papers.arxiv_2206_07588
