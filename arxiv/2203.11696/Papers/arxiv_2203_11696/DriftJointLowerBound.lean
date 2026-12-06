module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.DriftDefs
import Papers.arxiv_2203_11696.DriftFullLoop
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Joint-Regime $\Omega(1)$ Lower Bound and Counterexample for Corollary III.3

Constructs an explicit family of solutions to the full drift-modified extremum seeking loop ODE
(Eq. (14), ) along the diagonal $\delta = 2\epsilon$ inside the joint regime
$0 < \epsilon < \delta \to 0^+$ for Corollary III.3 of Metsch, Neuhauser,
Jouffroy, Laleg-Kirati, and Reger (`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations
- `drift_corollary_extractL_full_loop_joint_lower_bound`: $\Omega(1)$ lower bound
  $|\hat{L} - 0| \ge 1$ along $\delta = 2\epsilon$ at $L = 0$, $\omega = 1$, $y_0 = 1$,
  $q_0 = \frac{1}{2}$, $t = 0$.
- `drift_corollary_extractL_full_loop_joint_counterexample`: formal refutation of an
  $\mathcal{O}(\delta) + \mathcal{O}(\epsilon^2)$ Corollary III.3 bound uniform in the joint
  regime $0 < \epsilon < \delta \to 0^+$.

## Formalization notes
- In Corollary III.3, for fixed $\epsilon > 0$ (small enough) and $\delta \to
  0^+$, the drift-compensated three-point extraction error satisfies
  $|\hat{L} - L| \le C_1(\epsilon)\delta + C_2 \epsilon^2$ with $C_2$ independent of $\epsilon$
  and $\delta$ (see `DriftFullLoop`). In the joint regime $0 < \epsilon < \delta$, the drift
  error $\mathcal{O}(\delta)$ competes with the $\Theta(\epsilon^2)$ extraction denominator and
  produces an $\Omega(1)$ error.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Joint-Regime $\Omega(1)$ Lower Bound and Counterexample ($0 < \epsilon < \delta$) -/

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' Tmax s : ℝ}
    (h : HasDerivWithinAt f f' (Set.Icc 0 Tmax) s) (hs : s ∈ Set.Ico 0 Tmax) :
    HasDerivWithinAt f f' (Set.Ici s) s :=
  h.mono_of_mem_nhdsWithin <|
    Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)

private theorem gronwallBound_zero_le {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    gronwallBound 0 K B s ≤ B * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hB hK)
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

private noncomputable def ceZb (s : ℝ) : ℝ := 2 - Real.cos s

private theorem continuous_ceZb : Continuous ceZb := by unfold ceZb; fun_prop

private theorem ceZb_zero : ceZb 0 = 1 := by dsimp [ceZb]; rw [Real.cos_zero]; norm_num

private theorem ceZb_two_pi : ceZb (2 * Real.pi) = 1 := by
  dsimp [ceZb]; rw [Real.cos_two_pi]; norm_num

private theorem ceZb_four_pi : ceZb (4 * Real.pi) = 1 := by
  dsimp [ceZb]
  rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_two_pi]; norm_num

private theorem ceZb_bounds (s : ℝ) : 1 ≤ ceZb s ∧ ceZb s ≤ 3 :=
  ⟨by dsimp [ceZb]; linarith [Real.cos_le_one s],
   by dsimp [ceZb]; linarith [Real.neg_one_le_cos s]⟩

private theorem ceZb_shift (s : ℝ) : ceZb (s + 2 * Real.pi) = ceZb s := by
  dsimp [ceZb]; rw [Real.cos_add_two_pi]

private theorem hasDerivAt_ceZb (s : ℝ) : HasDerivAt ceZb (Real.sin s) s := by
  have h : ceZb = fun u : ℝ ↦ 2 - Real.cos u := rfl
  rw [h]
  convert (hasDerivAt_const s (2 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
  ring

private noncomputable def ceZw (s : ℝ) : ℝ :=
  -5 * s / 2 + 7 * Real.sin s / 2 - 5 * Real.sin (2 * s) / 4 + Real.sin (3 * s) / 6

private theorem ceZw_zero : ceZw 0 = 0 := by simp [ceZw]

private theorem ceZw_two_pi : ceZw (2 * Real.pi) = -5 * Real.pi := by
  dsimp [ceZw]
  have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  have h6 : Real.sin (3 * (2 * Real.pi)) = 0 := by
    rw [show 3 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [Real.sin_two_pi, h4, h6]; ring

private theorem ceZw_four_pi : ceZw (4 * Real.pi) = -10 * Real.pi := by
  dsimp [ceZw]
  have h4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  rw [Real.sin_two_mul, Real.sin_three_mul, h4]; ring

private theorem ceZw_shift (s : ℝ) : ceZw (s + 2 * Real.pi) = ceZw s - 5 * Real.pi := by
  dsimp [ceZw]
  have h1 : Real.sin (s + 2 * Real.pi) = Real.sin s := Real.sin_add_two_pi s
  have h2 : Real.sin (2 * (s + 2 * Real.pi)) = Real.sin (2 * s) := by
    rw [show 2 * (s + 2 * Real.pi) = 2 * s + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have h3 : Real.sin (3 * (s + 2 * Real.pi)) = Real.sin (3 * s) := by
    rw [show 3 * (s + 2 * Real.pi) = 3 * s + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [h1, h2, h3]; ring

private theorem continuous_ceZw : Continuous ceZw := by
  unfold ceZw; fun_prop

private theorem hasDerivAt_ceZw (s : ℝ) :
    HasDerivAt ceZw (2 * Real.sin s ^ 2 * ceZb s - ceZb s ^ 2) s := by
  have h : ceZw = fun u : ℝ ↦
      -5 * u / 2 + 7 * Real.sin u / 2 - 5 * Real.sin (2 * u) / 4 + Real.sin (3 * u) / 6 := rfl
  rw [h]
  have hd1 : HasDerivAt (fun u : ℝ ↦ -5 * u / 2) (-5 / 2) s := by
    have h1 := ((hasDerivAt_id s).const_mul (-5 : ℝ)).div_const 2
    simpa only [id_eq, mul_one] using h1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 7 * Real.sin u / 2) (7 * Real.cos s / 2) s :=
    ((Real.hasDerivAt_sin s).const_mul (7 : ℝ)).div_const 2
  have hd3 : HasDerivAt (fun u : ℝ ↦ 5 * Real.sin (2 * u) / 4)
      (5 * Real.cos (2 * s) / 2) s := by
    have hm : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    convert (((Real.hasDerivAt_sin (2 * s)).comp s hm).const_mul (5 : ℝ)).div_const 4 using 1
    · ext u; simp
    · ring
  have hd4 : HasDerivAt (fun u : ℝ ↦ Real.sin (3 * u) / 6) (Real.cos (3 * s) / 2) s := by
    have hm : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
    convert ((Real.hasDerivAt_sin (3 * s)).comp s hm).div_const 6 using 1
    · ext u; simp
    · ring
  convert ((hd1.add hd2).sub hd3).add hd4 using 1
  dsimp [ceZb]
  rw [Real.cos_two_mul, Real.cos_three_mul, Real.sin_sq]; ring

private noncomputable def ceZcDot (s : ℝ) : ℝ :=
  2 * Real.sin s ^ 2 * ceZw s + Real.sin s ^ 3 * ceZb s ^ 2 +
    2 * s * ceZb s ^ 2 - 2 * ceZb s * ceZw s

private theorem continuous_ceZcDot : Continuous ceZcDot := by
  have h1 : Continuous ceZw := continuous_ceZw
  have h2 : Continuous ceZb := continuous_ceZb
  unfold ceZcDot; fun_prop

private noncomputable def ceZc (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, ceZcDot u

private theorem ceZc_zero : ceZc 0 = 0 := by simp [ceZc]

private theorem hasDerivAt_ceZc (s : ℝ) : HasDerivAt ceZc (ceZcDot s) s := by
  have h : ceZc = fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, ceZcDot r := rfl
  rw [h]
  exact intervalIntegral.integral_hasDerivAt_right (continuous_ceZcDot.intervalIntegrable 0 s)
    (continuous_ceZcDot.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
    continuous_ceZcDot.continuousAt

private theorem continuous_ceZc : Continuous ceZc :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_ceZc s).continuousAt)

private theorem ceZc_second_diff :
    ceZc (4 * Real.pi) - 2 * ceZc (2 * Real.pi) = 66 * Real.pi ^ 2 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (continuous_ceZcDot.intervalIntegrable 0 (2 * Real.pi))
    (continuous_ceZcDot.intervalIntegrable (2 * Real.pi) (4 * Real.pi))
  have hshift : (∫ u in (2 * Real.pi)..(4 * Real.pi), ceZcDot u) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), ceZcDot (u + 2 * Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right ceZcDot (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
    rw [zero_add, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] at hcomp
    exact hcomp.symm
  have hsub : ceZc (4 * Real.pi) - 2 * ceZc (2 * Real.pi) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), (ceZcDot (u + 2 * Real.pi) - ceZcDot u) := by
    have hcont_shift : Continuous (fun u : ℝ ↦ ceZcDot (u + 2 * Real.pi)) :=
      continuous_ceZcDot.comp (continuous_id.add continuous_const)
    dsimp [ceZc]
    rw [← hsplit, hshift, intervalIntegral.integral_sub
      (hcont_shift.intervalIntegrable 0 (2 * Real.pi))
      (continuous_ceZcDot.intervalIntegrable 0 (2 * Real.pi))]
    ring
  have hpt : (fun u : ℝ ↦ ceZcDot (u + 2 * Real.pi) - ceZcDot u) =
      fun u ↦ Real.pi * (33 + 7 * Real.cos (2 * u) - 26 * Real.cos u) := by
    ext u
    dsimp [ceZcDot]
    rw [Real.sin_add_two_pi, ceZb_shift, ceZw_shift]
    dsimp [ceZb]
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  rw [hsub, hpt, intervalIntegral.integral_const_mul]
  have h33 : (∫ _ in (0 : ℝ)..(2 * Real.pi), (33 : ℝ)) = 66 * Real.pi := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hcos1 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u) = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]
  have hcos2 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * u)) = 0 := by
    have hdrv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 2) (Real.cos (2 * u)) u := fun u _ ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      convert ((Real.hasDerivAt_sin (2 * u)).comp u hm).div_const 2 using 1
      · ext s; simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv
      ((by fun_prop : Continuous fun u ↦ Real.cos (2 * u)).intervalIntegrable 0 (2 * Real.pi))]
    have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [Real.sin_two_mul, Real.sin_two_pi]; ring
    rw [h4, mul_zero, Real.sin_zero]; ring
  have hc_int1 : IntervalIntegrable (fun _ : ℝ ↦ (33 : ℝ)) MeasureTheory.volume
      0 (2 * Real.pi) := continuous_const.intervalIntegrable 0 (2 * Real.pi)
  have hc_int2 : IntervalIntegrable (fun u : ℝ ↦ 7 * Real.cos (2 * u)) MeasureTheory.volume
      0 (2 * Real.pi) := (by fun_prop : Continuous fun u ↦ 7 * Real.cos (2 * u)).intervalIntegrable
      0 (2 * Real.pi)
  have hc_int3 : IntervalIntegrable (fun u : ℝ ↦ 26 * Real.cos u) MeasureTheory.volume
      0 (2 * Real.pi) := (by fun_prop : Continuous fun u ↦ 26 * Real.cos u).intervalIntegrable
      0 (2 * Real.pi)
  rw [intervalIntegral.integral_sub (hc_int1.add hc_int2) hc_int3,
    intervalIntegral.integral_add hc_int1 hc_int2, h33,
    intervalIntegral.integral_const_mul, hcos2, mul_zero, add_zero,
    intervalIntegral.integral_const_mul, hcos1, mul_zero, sub_zero]
  ring

private noncomputable def clampQuarter (u : ℝ) : ℝ := max (-(1 / 4)) (min (1 / 4) u)

private theorem abs_clampQuarter_le (u : ℝ) : |clampQuarter u| ≤ 1 / 4 := by
  dsimp [clampQuarter]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampQuarter_zero : clampQuarter 0 = 0 := by
  dsimp [clampQuarter]; norm_num

private theorem clampQuarter_eq_self {u : ℝ} (hu : |u| ≤ 1 / 4) : clampQuarter u = u := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  dsimp [clampQuarter]; rw [min_eq_right h2, max_eq_right h1]

private theorem abs_clampQuarter_sub_le (u v : ℝ) :
    |clampQuarter u - clampQuarter v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, clampQuarter a - clampQuarter b ≤ |a - b| := fun a b ↦ by
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have h1 : min (1 / 4) a ≤ min (1 / 4) b + |a - b| := by
      rw [min_add]
      exact le_min ((min_le_left _ _).trans (by linarith [abs_nonneg (a - b)]))
        ((min_le_right _ _).trans hab)
    have h2 : max (-(1 / 4)) (min (1 / 4) a) ≤ max (-(1 / 4)) (min (1 / 4) b) + |a - b| := by
      rw [max_add]
      exact max_le (le_max_of_le_left (by linarith [abs_nonneg (a - b)])) (le_max_of_le_right h1)
    dsimp [clampQuarter]; linarith
  exact abs_le.mpr ⟨by linarith [hle v u, abs_sub_comm u v], hle u v⟩

private noncomputable def ceZa (ε s : ℝ) : ℝ :=
  ceZb s + ε * ceZw s + ε ^ 2 * ceZc s

private noncomputable def ceZa' (ε s : ℝ) : ℝ :=
  Real.sin s + ε * (2 * Real.sin s ^ 2 * ceZb s - ceZb s ^ 2) + ε ^ 2 * ceZcDot s

private noncomputable def ceRhs (ε s u : ℝ) : ℝ :=
  Real.sin s + 2 * ε * Real.sin s ^ 2 * (ceZa ε s + clampQuarter u) +
    ε ^ 2 * Real.sin s ^ 3 * (ceZa ε s + clampQuarter u) ^ 2 -
    ε * Real.exp (-2 * ε * s) * (ceZa ε s + clampQuarter u) ^ 2 - ceZa' ε s

private theorem ce_exp_quad_err {ε s : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s) (hs2 : s ≤ 4 * Real.pi)
    (hε8 : 8 * Real.pi * ε ≤ 1) :
    |Real.exp (-2 * ε * s) - (1 - 2 * ε * s)| ≤ 48 * Real.pi ^ 2 * ε ^ 2 := by
  have hle : |-2 * ε * s| ≤ 8 * Real.pi * ε := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hε, abs_of_nonneg hs0]
    nlinarith
  have hx : |-2 * ε * s| ≤ 1 := hle.trans hε8
  have hbd := Real.exp_bound hx (by norm_num : 0 < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hbd
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, div_one] at hbd
  have hpow : |-2 * ε * s| ^ 2 ≤ (8 * Real.pi * ε) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  have heq : 1 + -2 * ε * s = 1 - 2 * ε * s := by ring
  rw [heq] at hbd
  have hcoeff : (8 * Real.pi * ε) ^ 2 * ((3 : ℝ) / (2 * 2)) = 48 * Real.pi ^ 2 * ε ^ 2 := by ring
  linarith only [hbd, hpow, hcoeff]

private theorem ce_residual_poly_bound {ε s M_w M_c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 4 * Real.pi) (hMw_nn : 0 ≤ M_w) (hMc_nn : 0 ≤ M_c)
    (hMw : |ceZw s| ≤ M_w) (hMc : |ceZc s| ≤ M_c) :
    |2 * Real.sin s ^ 2 * ceZc s +
      Real.sin s ^ 3 * (2 * ceZb s * (ceZw s + ε * ceZc s) + ε * (ceZw s + ε * ceZc s) ^ 2) -
      (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s + ε ^ 2 * ceZc s ^ 2) +
      2 * s * (2 * ceZb s * (ceZw s + ε * ceZc s) + ε * (ceZw s + ε * ceZc s) ^ 2)| ≤
      2 * M_c + (6 * (M_w + M_c) + (M_w + M_c) ^ 2) + M_w ^ 2 + 6 * M_c + 2 * M_w * M_c +
        M_c ^ 2 + 8 * Real.pi * (6 * (M_w + M_c) + (M_w + M_c) ^ 2) := by
  set W₁ : ℝ := M_w + M_c
  set W₂ : ℝ := 6 * W₁ + W₁ ^ 2
  set D : ℝ := ceZw s + ε * ceZc s
  have hD : |D| ≤ W₁ := by
    dsimp [D, W₁]
    refine (abs_add_le _ _).trans (add_le_add hMw ?_)
    rw [abs_mul, abs_of_pos hε]
    nlinarith [hMc, hMc_nn]
  have hzb := ceZb_bounds s
  have hzb_abs : |ceZb s| ≤ 3 := abs_le.mpr ⟨by linarith [hzb.1], hzb.2⟩
  have hsub : |2 * ceZb s * D + ε * D ^ 2| ≤ W₂ := by
    have h1 : |2 * ceZb s * D| ≤ 6 * W₁ := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |ceZb s| * |D| ≤ 2 * 3 * W₁ := by gcongr
        _ = 6 * W₁ := by ring
    have h2 : |ε * D ^ 2| ≤ W₁ ^ 2 := by
      rw [abs_mul, abs_of_pos hε, abs_pow]
      calc ε * |D| ^ 2 ≤ 1 * W₁ ^ 2 := by gcongr
        _ = W₁ ^ 2 := one_mul _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsin2 : |Real.sin s ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsin3 : |Real.sin s ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have ht1 : |2 * Real.sin s ^ 2 * ceZc s| ≤ 2 * M_c := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |Real.sin s ^ 2| * |ceZc s| ≤ 2 * 1 * M_c := by gcongr
      _ = 2 * M_c := by ring
  have ht2 : |Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2)| ≤ W₂ := by
    rw [abs_mul]
    calc |Real.sin s ^ 3| * |2 * ceZb s * D + ε * D ^ 2| ≤ 1 * W₂ := by gcongr
      _ = W₂ := one_mul _
  have ht3 : |ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s +
      ε ^ 2 * ceZc s ^ 2| ≤ M_w ^ 2 + 6 * M_c + 2 * M_w * M_c + M_c ^ 2 := by
    have ha1 : |ceZw s ^ 2| ≤ M_w ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hMw 2
    have ha2 : |2 * ceZb s * ceZc s| ≤ 6 * M_c := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |ceZb s| * |ceZc s| ≤ 2 * 3 * M_c := by gcongr
        _ = 6 * M_c := by ring
    have ha3 : |2 * ε * ceZw s * ceZc s| ≤ 2 * M_w * M_c := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hε]
      calc 2 * ε * |ceZw s| * |ceZc s| ≤ 2 * 1 * M_w * M_c := by gcongr
        _ = 2 * M_w * M_c := by ring
    have ha4 : |ε ^ 2 * ceZc s ^ 2| ≤ M_c ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_pow]
      have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      calc ε ^ 2 * |ceZc s| ^ 2 ≤ 1 * M_c ^ 2 := by gcongr
        _ = M_c ^ 2 := one_mul _
    have htri1 := abs_add_le (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s)
      (ε ^ 2 * ceZc s ^ 2)
    have htri2 := abs_add_le (ceZw s ^ 2 + 2 * ceZb s * ceZc s) (2 * ε * ceZw s * ceZc s)
    have htri3 := abs_add_le (ceZw s ^ 2) (2 * ceZb s * ceZc s)
    linarith only [ha1, ha2, ha3, ha4, htri1, htri2, htri3]
  have ht4 : |2 * s * (2 * ceZb s * D + ε * D ^ 2)| ≤ 8 * Real.pi * W₂ := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hs0]
    calc 2 * s * |2 * ceZb s * D + ε * D ^ 2| ≤ 2 * (4 * Real.pi) * W₂ := by gcongr
      _ = 8 * Real.pi * W₂ := by ring
  have htr1 := abs_add_le (2 * Real.sin s ^ 2 * ceZc s +
    Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2) -
    (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s + ε ^ 2 * ceZc s ^ 2))
    (2 * s * (2 * ceZb s * D + ε * D ^ 2))
  have htr2 := abs_sub (2 * Real.sin s ^ 2 * ceZc s +
    Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2))
    (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s + ε ^ 2 * ceZc s ^ 2)
  have htr3 := abs_add_le (2 * Real.sin s ^ 2 * ceZc s)
    (Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2))
  linarith only [ht1, ht2, ht3, ht4, htr1, htr2, htr3]

private theorem ce_residual_bound {ε s M_w M_c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 4 * Real.pi) (hMw_nn : 0 ≤ M_w) (hMc_nn : 0 ≤ M_c)
    (hMw : |ceZw s| ≤ M_w) (hMc : |ceZc s| ≤ M_c) (hza : |ceZa ε s| ≤ 13 / 4)
    (hE : |Real.exp (-2 * ε * s) - (1 - 2 * ε * s)| ≤ 48 * Real.pi ^ 2 * ε ^ 2) :
    |ceRhs ε s 0| ≤
      (2 * M_c + (6 * (M_w + M_c) + (M_w + M_c) ^ 2) + M_w ^ 2 + 6 * M_c + 2 * M_w * M_c +
        M_c ^ 2 + 8 * Real.pi * (6 * (M_w + M_c) + (M_w + M_c) ^ 2) + 768 * Real.pi ^ 2) *
        ε ^ 3 := by
  let E : ℝ := Real.exp (-2 * ε * s) - (1 - 2 * ε * s)
  let D : ℝ := ceZw s + ε * ceZc s
  have hid : ceRhs ε s 0 =
      ε ^ 3 * (2 * Real.sin s ^ 2 * ceZc s +
        Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2) -
        (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s + ε ^ 2 * ceZc s ^ 2) +
        2 * s * (2 * ceZb s * D + ε * D ^ 2)) -
      ε * E * ceZa ε s ^ 2 := by
    dsimp [ceRhs, ceZa, ceZa', ceZcDot, E, D]
    rw [clampQuarter_zero, add_zero, show Real.exp (-2 * ε * s) = (1 - 2 * ε * s) + E by
      dsimp [E]; ring]
    ring
  have hbig := ce_residual_poly_bound hε hε1 hs0 hs2 hMw_nn hMc_nn hMw hMc
  have hEterm : |ε * E * ceZa ε s ^ 2| ≤ 768 * Real.pi ^ 2 * ε ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_pow]
    have hza_sq : |ceZa ε s| ^ 2 ≤ 16 := by
      calc |ceZa ε s| ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hza 2
        _ ≤ 16 := by norm_num
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hE hε.le) hza_sq
      (sq_nonneg _) (by positivity)
    exact hm.trans_eq (by ring)
  rw [hid]
  have htri := abs_sub (ε ^ 3 * (2 * Real.sin s ^ 2 * ceZc s +
      Real.sin s ^ 3 * (2 * ceZb s * D + ε * D ^ 2) -
      (ceZw s ^ 2 + 2 * ceZb s * ceZc s + 2 * ε * ceZw s * ceZc s + ε ^ 2 * ceZc s ^ 2) +
      2 * s * (2 * ceZb s * D + ε * D ^ 2))) (ε * E * ceZa ε s ^ 2)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 3)] at htri
  have hm1 := mul_le_mul_of_nonneg_left hbig (pow_nonneg hε.le 3)
  linarith only [htri, hm1, hEterm]

private theorem ce_lip_bound {ε s u v : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs0 : 0 ≤ s)
    (hza : |ceZa ε s| ≤ 13 / 4) :
    |ceRhs ε s u - ceRhs ε s v| ≤ 20 * |clampQuarter u - clampQuarter v| := by
  have hdiff : ceRhs ε s u - ceRhs ε s v =
      (2 * ε * Real.sin s ^ 2 + (ε ^ 2 * Real.sin s ^ 3 - ε * Real.exp (-2 * ε * s)) *
        (2 * ceZa ε s + clampQuarter u + clampQuarter v)) *
      (clampQuarter u - clampQuarter v) := by
    dsimp [ceRhs]; ring
  rw [hdiff, abs_mul]
  have hsin2 : |Real.sin s ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsin3 : |Real.sin s ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hexp1 : |Real.exp (-2 * ε * s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have h1 : |2 * ε * Real.sin s ^ 2| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hε]
    nlinarith
  have h2 : |ε ^ 2 * Real.sin s ^ 3 - ε * Real.exp (-2 * ε * s)| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_mul, abs_of_pos hε]
    have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    nlinarith
  have h3 : |2 * ceZa ε s + clampQuarter u + clampQuarter v| ≤ 9 := by
    have htri1 := abs_add_le (2 * ceZa ε s + clampQuarter u) (clampQuarter v)
    have htri2 := abs_add_le (2 * ceZa ε s) (clampQuarter u)
    rw [abs_mul, abs_two] at htri2
    linarith only [hza, htri1, htri2, abs_clampQuarter_le u, abs_clampQuarter_le v]
  have htot : |2 * ε * Real.sin s ^ 2 + (ε ^ 2 * Real.sin s ^ 3 - ε * Real.exp (-2 * ε * s)) *
      (2 * ceZa ε s + clampQuarter u + clampQuarter v)| ≤ 20 := by
    refine (abs_add_le _ _).trans ?_
    have h23 : |(ε ^ 2 * Real.sin s ^ 3 - ε * Real.exp (-2 * ε * s)) *
        (2 * ceZa ε s + clampQuarter u + clampQuarter v)| ≤ 18 := by
      rw [abs_mul]
      calc |ε ^ 2 * Real.sin s ^ 3 - ε * Real.exp (-2 * ε * s)| *
            |2 * ceZa ε s + clampQuarter u + clampQuarter v|
          ≤ 2 * 9 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
        _ = 18 := by norm_num
    linarith only [h1, h23]
  exact mul_le_mul_of_nonneg_right htot (abs_nonneg _)

private theorem jointCounterexample_z_exists :
    ∃ ε₁ > (0 : ℝ), ∃ C_r ≥ (0 : ℝ), ∃ M_w ≥ (0 : ℝ), ∃ M_c ≥ (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) (4 * Real.pi), |ceZw s| ≤ M_w ∧ |ceZc s| ≤ M_c) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁, ∃ x z : ℝ → ℝ,
        IsDriftLoopSolOn 0 ε 1 (1 / 2) (2 * ε) (4 * Real.pi) x ∧
        x 0 = 3 / 2 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (4 * Real.pi),
          x s - driftSignal (1 / 2) (2 * ε) s = (z s)⁻¹) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (4 * Real.pi), 1 / 2 ≤ z s ∧ z s ≤ 4) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (4 * Real.pi),
          |z s - (ceZb s + ε * ceZw s + ε ^ 2 * ceZc s)| ≤ C_r * ε ^ 3) := by
  let Tmax : ℝ := 4 * Real.pi
  have hTmax_nn : 0 ≤ Tmax := by dsimp [Tmax]; positivity
  obtain ⟨Mw_raw, hMw_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Tmax) continuous_ceZw.continuousOn
  obtain ⟨Mc_raw, hMc_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Tmax) continuous_ceZc.continuousOn
  let M_w : ℝ := max Mw_raw 0
  let M_c : ℝ := max Mc_raw 0
  have hMw_nn : 0 ≤ M_w := le_max_right _ _
  have hMc_nn : 0 ≤ M_c := le_max_right _ _
  have hMw_bd : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, |ceZw s| ≤ M_w := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hMw_raw s hs).trans (le_max_left _ _)
  have hMc_bd : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, |ceZc s| ≤ M_c := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hMc_raw s hs).trans (le_max_left _ _)
  let W₁ : ℝ := M_w + M_c
  let W₂ : ℝ := 6 * W₁ + W₁ ^ 2
  let B_r : ℝ := 2 * M_c + W₂ + M_w ^ 2 + 6 * M_c + 2 * M_w * M_c + M_c ^ 2 +
    8 * Real.pi * W₂ + 768 * Real.pi ^ 2
  have hB_r_nn : 0 ≤ B_r := by dsimp [B_r, W₂, W₁]; positivity
  let C_r : ℝ := B_r * Tmax * Real.exp (20 * Tmax)
  have hC_r_nn : 0 ≤ C_r := by dsimp [C_r]; positivity
  let ε₁ : ℝ := min 1 (min (1 / (8 * Real.pi))
    (min (1 / (4 * (M_w + M_c + 1))) (1 / (4 * (C_r + 1)))))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  refine ⟨ε₁, hε₁_pos, C_r, hC_r_nn, M_w, hMw_nn, M_c, hMc_nn,
    fun s hs ↦ ⟨hMw_bd s hs, hMc_bd s hs⟩, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε_8pi : 8 * Real.pi * ε ≤ 1 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp h
    linarith only [hm]
  have hε_wc : ε * M_w + ε ^ 2 * M_c ≤ 1 / 4 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * (M_w + M_c + 1))).mp h
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hMc_nn]
  have hε_cr : C_r * ε ^ 3 ≤ 1 / 4 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * (C_r + 1))).mp h
    have hcube : ε ^ 3 ≤ ε := by
      have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcube hC_r_nn]
  have hz_a_cont : Continuous (ceZa ε) := by
    unfold ceZa
    exact (continuous_ceZb.add (continuous_const.mul continuous_ceZw)).add
      (continuous_const.mul continuous_ceZc)
  have hz_a_deriv : ∀ s : ℝ, HasDerivAt (ceZa ε) (ceZa' ε s) s := fun s ↦ by
    have h : ceZa ε = fun u : ℝ ↦ ceZb u + ε * ceZw u + ε ^ 2 * ceZc u := rfl
    rw [h]
    exact ((hasDerivAt_ceZb s).add ((hasDerivAt_ceZw s).const_mul ε)).add
      ((hasDerivAt_ceZc s).const_mul (ε ^ 2))
  have hz_a_bd : ∀ s ∈ Set.Icc (0 : ℝ) Tmax,
      |ceZa ε s| ≤ 13 / 4 ∧ |ceZa ε s - ceZb s| ≤ 1 / 4 := by
    intro s hs
    have hdiff : |ceZa ε s - ceZb s| ≤ 1 / 4 := by
      rw [show ceZa ε s - ceZb s = ε * ceZw s + ε ^ 2 * ceZc s by dsimp [ceZa]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonneg (sq_nonneg ε)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hMw_bd s hs) hε_pos.le)
        (mul_le_mul_of_nonneg_left (hMc_bd s hs) (sq_nonneg ε))).trans hε_wc
    have hzb := ceZb_bounds s
    have hza : |ceZa ε s| ≤ 13 / 4 := by
      have h1 := abs_add_le (ceZb s) (ceZa ε s - ceZb s)
      rw [show ceZb s + (ceZa ε s - ceZb s) = ceZa ε s by ring] at h1
      have h2 : |ceZb s| ≤ 3 := abs_le.mpr ⟨by linarith [hzb.1], hzb.2⟩
      linarith only [h1, h2, hdiff]
    exact ⟨hza, hdiff⟩
  have hres_bd : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, |ceRhs ε s 0| ≤ B_r * ε ^ 3 := fun s hs ↦
    ce_residual_bound hε_pos hε_le1 hs.1 hs.2 hMw_nn hMc_nn (hMw_bd s hs) (hMc_bd s hs)
      (hz_a_bd s hs).1 (ce_exp_quad_err hε_pos hs.1 hs.2 hε_8pi)
  have hfac_lip : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, ∀ u v : ℝ,
      |ceRhs ε s u - ceRhs ε s v| ≤ 20 * |clampQuarter u - clampQuarter v| := fun s hs u v ↦
    ce_lip_bound hε_pos hε_le1 hs.1 (hz_a_bd s hs).1
  let K_nn : NNReal := ⟨20, by norm_num⟩
  let L_bnd : NNReal := ⟨5 + B_r, by positivity⟩
  let a : NNReal := ⟨(5 + B_r) * Tmax + 1, by positivity⟩
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, ⟨le_rfl, hTmax_nn⟩⟩
  have hPL : IsPicardLindelof (ceRhs ε) t₀ (0 : ℝ) a 0 L_bnd K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      refine LipschitzOnWith.of_dist_le_mul (fun u _ v _ ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      exact (hfac_lip s hs u v).trans
        (mul_le_mul_of_nonneg_left (abs_clampQuarter_sub_le u v) (by norm_num))
    · intro u _
      have hzw := continuous_ceZw
      have hzc := continuous_ceZc
      have hzb := continuous_ceZb
      have hzcd := continuous_ceZcDot
      have hza := hz_a_cont
      dsimp only [ceRhs, ceZa']
      fun_prop
    · intro s hs u _
      rw [Real.norm_eq_abs]
      have htri := abs_add_le (ceRhs ε s u - ceRhs ε s 0) (ceRhs ε s 0)
      rw [show ceRhs ε s u - ceRhs ε s 0 + ceRhs ε s 0 = ceRhs ε s u by ring] at htri
      have hdiff : |ceRhs ε s u - ceRhs ε s 0| ≤ 5 :=
        (hfac_lip s hs u 0).trans (by
          rw [clampQuarter_zero, sub_zero]; linarith only [abs_clampQuarter_le u])
      have hres : |ceRhs ε s 0| ≤ B_r :=
        (hres_bd s hs).trans (by
          have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
          calc B_r * ε ^ 3 ≤ B_r * 1 := mul_le_mul_of_nonneg_left hcube hB_r_nn
            _ = B_r := mul_one _)
      change |ceRhs ε s u| ≤ 5 + B_r
      linarith only [htri, hdiff, hres]
    · change (5 + B_r) * max (Tmax - 0) (0 - 0) ≤ ((5 + B_r) * Tmax + 1) - 0
      rw [sub_zero, sub_zero, max_eq_left hTmax_nn]; linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  let r : ℝ → ℝ := α.compProj
  have hr0 : r 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0; rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hr_cont : Continuous r := α.continuous_compProj
  have hr_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt r (ceRhs ε s (r s)) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      hr_cont.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'; change α.compProj s' = ODE.picard (ceRhs ε) (↑t₀) 0 α.compProj s'
    nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  have hr_right : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt r (ceRhs ε s (r s)) (Set.Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hr_deriv s (Set.Ico_subset_Icc_self hs)) hs
  have hr_gron_bd : ∀ s ∈ Set.Ico 0 Tmax, ‖ceRhs ε s (r s)‖ ≤ 20 * ‖r s‖ + B_r * ε ^ 3 := by
    intro s hs
    have hs_cc := Set.Ico_subset_Icc_self hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have htri := abs_add_le (ceRhs ε s (r s) - ceRhs ε s 0) (ceRhs ε s 0)
    rw [show ceRhs ε s (r s) - ceRhs ε s 0 + ceRhs ε s 0 = ceRhs ε s (r s) by ring] at htri
    have hcl : |clampQuarter (r s) - clampQuarter 0| ≤ |r s| := by
      simpa only [sub_zero] using abs_clampQuarter_sub_le (r s) 0
    have h1 := (hfac_lip s hs_cc (r s) 0).trans (mul_le_mul_of_nonneg_left hcl (by norm_num))
    linarith only [htri, h1, hres_bd s hs_cc]
  have hr_norm0 : ‖r 0‖ ≤ 0 := by rw [Real.norm_eq_abs, hr0, abs_zero]
  have hr_le : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, |r s| ≤ C_r * ε ^ 3 := fun s hs ↦ by
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hr_cont.continuousOn hr_right
      hr_norm0 hr_gron_bd s hs
    rw [Real.norm_eq_abs, sub_zero] at hgron
    have hzb := gronwallBound_zero_le (K := 20) (s := s) (by norm_num)
      (by positivity : 0 ≤ B_r * ε ^ 3)
    have hexp_mono : B_r * ε ^ 3 * s * Real.exp (20 * s) ≤ C_r * ε ^ 3 := by
      have h1 : B_r * ε ^ 3 * s * Real.exp (20 * s) ≤
          B_r * ε ^ 3 * Tmax * Real.exp (20 * Tmax) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by positivity))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
          (Real.exp_pos _).le (by positivity)
      exact h1.trans_eq (by dsimp [C_r]; ring)
    exact hgron.trans (hzb.trans hexp_mono)
  have hclamp : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, clampQuarter (r s) = r s := fun s hs ↦
    clampQuarter_eq_self ((hr_le s hs).trans hε_cr)
  let z : ℝ → ℝ := fun s ↦ ceZa ε s + r s
  have hz_box : ∀ s ∈ Set.Icc (0 : ℝ) Tmax, 1 / 2 ≤ z s ∧ z s ≤ 4 := fun s hs ↦ by
    have hzb := ceZb_bounds s
    have hdiff : |z s - ceZb s| ≤ 1 / 2 := by
      rw [show z s - ceZb s = (ceZa ε s - ceZb s) + r s by dsimp [z]; ring]
      exact (abs_add_le _ _).trans
        (by linarith only [(hz_a_bd s hs).2, (hr_le s hs).trans hε_cr])
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
    exact ⟨by linarith only [hzb.1, hlo], by linarith only [hzb.2, hhi]⟩
  have hz0 : z 0 = 1 := by
    dsimp [z, ceZa]; rw [ceZb_zero, ceZw_zero, ceZc_zero, hr0]; ring
  let x : ℝ → ℝ := fun s ↦ (z s)⁻¹ + driftSignal (1 / 2) (2 * ε) s
  have hx_sol : IsDriftLoopSolOn 0 ε 1 (1 / 2) (2 * ε) Tmax x := by
    refine ⟨((hz_a_cont.continuousOn.add hr_cont.continuousOn).inv₀
        (fun s hs ↦ by change z s ≠ 0; linarith only [(hz_box s hs).1])).add
        (continuous_driftSignal (1 / 2) (2 * ε)).continuousOn, fun s hs ↦ ?_⟩
    have hz_d : HasDerivWithinAt z (ceZa' ε s + ceRhs ε s (r s)) (Set.Icc 0 Tmax) s :=
      (hz_a_deriv s).hasDerivWithinAt.add (hr_deriv s hs)
    have hz_pos : 0 < z s := by linarith only [(hz_box s hs).1]
    have hx_d := (hz_d.inv hz_pos.ne').add
      (hasDerivAt_driftSignal (1 / 2) (2 * ε) s).hasDerivWithinAt
    convert hx_d using 1
    have hzs : ceZa ε s + r s ≠ 0 := hz_pos.ne'
    have hq_eq : driftSignal (1 / 2) (2 * ε) s = 1 / 2 * Real.exp (-2 * ε * s) := by
      rw [driftSignal_def]; ring_nf
    dsimp [x, z, ceRhs]
    rw [hclamp s hs, hq_eq, one_mul]
    field_simp [hzs]
    ring
  refine ⟨x, z, hx_sol, ?_, fun s hs ↦ ?_, hz_box, fun s hs ↦ ?_⟩
  · dsimp [x]; rw [hz0, driftSignal_zero]; ring
  · dsimp [x]; ring
  · simpa only [z, ceZa, add_sub_cancel_left] using hr_le s hs

private theorem ce_num_approx {c₁ c₂ A z₁ z₂ eA r₁ r₂ ε : ℝ}
    (hc₂ : c₂ = 2 * c₁ + 66 * Real.pi ^ 2)
    (hA : A = 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2 + eA)
    (hz₁ : z₁ = 1 - 5 * Real.pi * ε + c₁ * ε ^ 2 + r₁)
    (hz₂ : z₂ = 1 - 10 * Real.pi * ε + c₂ * ε ^ 2 + r₂) :
    z₂ - (1 + A) * z₁ + A - 76 * Real.pi ^ 2 * ε ^ 2 =
      -(ε ^ 3 * (2 * Real.pi * c₁ - 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * c₁ * ε)) +
        (r₂ - (2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁ + eA * (1 - z₁)) := by
  rw [hA, hz₁, hz₂, hc₂]; ring

private theorem ce_den_approx {c₁ c₂ A A₀ z₁ z₁₀ z₂ eA r₁ r₂ ε : ℝ}
    (hc₂ : c₂ = 2 * c₁ + 66 * Real.pi ^ 2)
    (hA₀ : A₀ = 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2)
    (hA : A = A₀ + eA)
    (hz₁₀ : z₁₀ = 1 - 5 * Real.pi * ε + c₁ * ε ^ 2)
    (hz₁ : z₁ = z₁₀ + r₁)
    (hz₂ : z₂ = 1 - 10 * Real.pi * ε + c₂ * ε ^ 2 + r₂) :
    -z₁ + (1 + A) * z₂ - A * z₁ * z₂ - 26 * Real.pi ^ 2 * ε ^ 2 =
      ε ^ 3 * ((18 * Real.pi * c₁ + 240 * Real.pi ^ 3) +
        (-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε +
        (-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5) * ε ^ 2 +
        (-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁) * ε ^ 3) +
        (-r₁ + (1 + A₀) * r₂ + eA * z₂ * (1 - z₁) - A₀ * (r₁ * z₂ + z₁₀ * r₂)) := by
  rw [hA, hz₁, hz₂, hc₂, hA₀, hz₁₀]; ring

private theorem ce_exp_cubic_err {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * Real.pi * ε ≤ 1) :
    |Real.exp (ε * (2 * Real.pi / 1)) - (1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2)| ≤
      16 * Real.pi ^ 3 / 9 * ε ^ 3 := by
  rw [div_one, show ε * (2 * Real.pi) = 2 * Real.pi * ε by ring]
  have hax : |2 * Real.pi * ε| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact hε2
  have hbd := Real.exp_bound hax (by norm_num : 0 < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hbd
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, div_one] at hbd
  have hsum : 1 + 2 * Real.pi * ε + (2 * Real.pi * ε) ^ 2 / 2 =
      1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2 := by ring
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hsum, hfac3, abs_of_pos (by positivity : 0 < 2 * Real.pi * ε)] at hbd
  exact hbd.trans_eq (by ring)

private theorem ce_num_err_bound {c₁ c₂ A z₁ z₂ eA r₁ r₂ ε M_c C_r C_A : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hMc_nn : 0 ≤ M_c) (hCA_nn : 0 ≤ C_A)
    (hc₂ : c₂ = 2 * c₁ + 66 * Real.pi ^ 2)
    (hA : A = 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2 + eA)
    (hz₁ : z₁ = 1 - 5 * Real.pi * ε + c₁ * ε ^ 2 + r₁)
    (hz₂ : z₂ = 1 - 10 * Real.pi * ε + c₂ * ε ^ 2 + r₂)
    (hc₁ : |c₁| ≤ M_c) (hz₁_le : |z₁| ≤ 4)
    (hr₁ : |r₁| ≤ C_r * ε ^ 3) (hr₂ : |r₂| ≤ C_r * ε ^ 3) (heA : |eA| ≤ C_A * ε ^ 3) :
    |z₂ - (1 + A) * z₁ + A - 76 * Real.pi ^ 2 * ε ^ 2| ≤
      (2 * Real.pi * M_c + 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * M_c +
        (3 + 2 * Real.pi + 2 * Real.pi ^ 2) * C_r + 5 * C_A) * ε ^ 3 := by
  rw [ce_num_approx hc₂ hA hz₁ hz₂]
  have ht1 : |2 * Real.pi * c₁ - 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * c₁ * ε| ≤
      2 * Real.pi * M_c + 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * M_c := by
    have ha1 : |2 * Real.pi * c₁| ≤ 2 * Real.pi * M_c := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; gcongr
    have ha2 : |10 * Real.pi ^ 3| = 10 * Real.pi ^ 3 := abs_of_pos (by positivity)
    have ha3 : |2 * Real.pi ^ 2 * c₁ * ε| ≤ 2 * Real.pi ^ 2 * M_c := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2), abs_of_pos hε]
      calc 2 * Real.pi ^ 2 * |c₁| * ε ≤ 2 * Real.pi ^ 2 * M_c * 1 := by gcongr
        _ = 2 * Real.pi ^ 2 * M_c := mul_one _
    have htri1 := abs_add_le (2 * Real.pi * c₁ - 10 * Real.pi ^ 3) (2 * Real.pi ^ 2 * c₁ * ε)
    have htri2 := abs_sub (2 * Real.pi * c₁) (10 * Real.pi ^ 3)
    linarith only [ha1, ha2, ha3, htri1, htri2]
  have ht2 : |r₂ - (2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁ + eA * (1 - z₁)| ≤
      ((3 + 2 * Real.pi + 2 * Real.pi ^ 2) * C_r + 5 * C_A) * ε ^ 3 := by
    have hA_coeff : |2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2| ≤
        2 + 2 * Real.pi + 2 * Real.pi ^ 2 := by
      rw [abs_of_pos (by positivity)]
      have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith [Real.pi_pos]
    have h1z : |1 - z₁| ≤ 5 := by
      have h := abs_sub (1 : ℝ) z₁
      rw [abs_one] at h; linarith only [h, hz₁_le]
    have hr1_term : |(2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁| ≤
        (2 + 2 * Real.pi + 2 * Real.pi ^ 2) * C_r * ε ^ 3 := by
      rw [abs_mul]
      calc |2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2| * |r₁|
          ≤ (2 + 2 * Real.pi + 2 * Real.pi ^ 2) * (C_r * ε ^ 3) := by gcongr
        _ = (2 + 2 * Real.pi + 2 * Real.pi ^ 2) * C_r * ε ^ 3 := by ring
    have heA_term : |eA * (1 - z₁)| ≤ 5 * C_A * ε ^ 3 := by
      rw [abs_mul]
      calc |eA| * |1 - z₁| ≤ (C_A * ε ^ 3) * 5 := by gcongr
        _ = 5 * C_A * ε ^ 3 := by ring
    have htri1 := abs_add_le (r₂ - (2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁)
      (eA * (1 - z₁))
    have htri2 := abs_sub r₂ ((2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁)
    linarith only [hr₂, hr1_term, heA_term, htri1, htri2]
  have htri := abs_add_le
    (-(ε ^ 3 * (2 * Real.pi * c₁ - 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * c₁ * ε)))
    (r₂ - (2 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2) * r₁ + eA * (1 - z₁))
  rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hε.le 3)] at htri
  have hm := mul_le_mul_of_nonneg_left ht1 (pow_nonneg hε.le 3)
  linarith only [htri, hm, ht2]

private theorem ce_den_poly_bound {c₁ ε M_c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMc_nn : 0 ≤ M_c) (hc₁ : |c₁| ≤ M_c) :
    |(18 * Real.pi * c₁ + 240 * Real.pi ^ 3) +
      (-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε +
      (-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5) * ε ^ 2 +
      (-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁) * ε ^ 3| ≤
      18 * Real.pi * M_c + 240 * Real.pi ^ 3 +
        (2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4) +
        (4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5) +
        (4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c) := by
  have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hcu : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  have hcsq : c₁ ^ 2 ≤ M_c ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c₁) hc₁ 2
  have ha1 : |18 * Real.pi * c₁ + 240 * Real.pi ^ 3| ≤
      18 * Real.pi * M_c + 240 * Real.pi ^ 3 := by
    have h := abs_add_le (18 * Real.pi * c₁) (240 * Real.pi ^ 3)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 18 * Real.pi),
      abs_of_pos (by positivity : 0 < 240 * Real.pi ^ 3)] at h
    nlinarith [Real.pi_pos]
  have ha2 : |(-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε| ≤
      2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4 := by
    rw [abs_mul, abs_of_pos hε]
    have hb : |-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4| ≤
        2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4 := by
      have h1 := abs_add_le (-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁) (560 * Real.pi ^ 4)
      have h2 := abs_sub (-2 * c₁ ^ 2) (28 * Real.pi ^ 2 * c₁)
      rw [abs_of_pos (by positivity : 0 < 560 * Real.pi ^ 4)] at h1
      rw [abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg c₁), abs_mul,
        abs_of_pos (by positivity : 0 < 28 * Real.pi ^ 2)] at h2
      nlinarith [hcsq, hc₁, sq_nonneg Real.pi]
    calc |-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4| * ε
        ≤ (2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4) * 1 := by gcongr
      _ = 2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4 := mul_one _
  have ha3 : |(-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5) * ε ^ 2| ≤
      4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hb : |-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5| ≤
        4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5 := by
      have h1 := abs_add_le (-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁) (660 * Real.pi ^ 5)
      have h2 := abs_sub (-4 * Real.pi * c₁ ^ 2) (92 * Real.pi ^ 3 * c₁)
      rw [abs_of_pos (by positivity : 0 < 660 * Real.pi ^ 5)] at h1
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg c₁), abs_mul,
        abs_of_pos (by positivity : 0 < 92 * Real.pi ^ 3)] at h2
      nlinarith [hcsq, hc₁, Real.pi_pos, pow_nonneg Real.pi_pos.le 3]
    calc |-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5| * ε ^ 2
        ≤ (4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5) * 1 := by gcongr
      _ = 4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5 := mul_one _
  have ha4 : |(-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁) * ε ^ 3| ≤
      4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 3)]
    have hb : |-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁| ≤
        4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c := by
      have h1 := abs_sub (-4 * Real.pi ^ 2 * c₁ ^ 2) (132 * Real.pi ^ 4 * c₁)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg Real.pi), abs_of_nonneg (sq_nonneg c₁), abs_mul,
        abs_of_pos (by positivity : 0 < 132 * Real.pi ^ 4)] at h1
      nlinarith [hcsq, hc₁, sq_nonneg Real.pi, pow_nonneg Real.pi_pos.le 4]
    calc |-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁| * ε ^ 3
        ≤ (4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c) * 1 := by gcongr
      _ = 4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c := mul_one _
  have htri1 := abs_add_le
    ((18 * Real.pi * c₁ + 240 * Real.pi ^ 3) +
      (-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε +
      (-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5) * ε ^ 2)
    ((-4 * Real.pi ^ 2 * c₁ ^ 2 - 132 * Real.pi ^ 4 * c₁) * ε ^ 3)
  have htri2 := abs_add_le
    ((18 * Real.pi * c₁ + 240 * Real.pi ^ 3) +
      (-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε)
    ((-4 * Real.pi * c₁ ^ 2 - 92 * Real.pi ^ 3 * c₁ + 660 * Real.pi ^ 5) * ε ^ 2)
  have htri3 := abs_add_le (18 * Real.pi * c₁ + 240 * Real.pi ^ 3)
    ((-2 * c₁ ^ 2 - 28 * Real.pi ^ 2 * c₁ + 560 * Real.pi ^ 4) * ε)
  linarith only [ha1, ha2, ha3, ha4, htri1, htri2, htri3]

private theorem ce_den_err_bound {c₁ c₂ A A₀ z₁ z₁₀ z₂ eA r₁ r₂ ε M_c C_r C_A : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hMc_nn : 0 ≤ M_c) (hCr_nn : 0 ≤ C_r) (hCA_nn : 0 ≤ C_A)
    (hc₂ : c₂ = 2 * c₁ + 66 * Real.pi ^ 2)
    (hA₀ : A₀ = 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2)
    (hA : A = A₀ + eA)
    (hz₁₀ : z₁₀ = 1 - 5 * Real.pi * ε + c₁ * ε ^ 2)
    (hz₁ : z₁ = z₁₀ + r₁)
    (hz₂ : z₂ = 1 - 10 * Real.pi * ε + c₂ * ε ^ 2 + r₂)
    (hc₁ : |c₁| ≤ M_c) (hz₁_le : |z₁| ≤ 4) (hz₂_le : |z₂| ≤ 4)
    (hr₁ : |r₁| ≤ C_r * ε ^ 3) (hr₂ : |r₂| ≤ C_r * ε ^ 3) (heA : |eA| ≤ C_A * ε ^ 3) :
    |-z₁ + (1 + A) * z₂ - A * z₁ * z₂ - 26 * Real.pi ^ 2 * ε ^ 2| ≤
      ((18 * Real.pi * M_c + 240 * Real.pi ^ 3 +
        (2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4) +
        (4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5) +
        (4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c)) +
        (2 + (1 + 2 * Real.pi + 2 * Real.pi ^ 2)) * C_r + 20 * C_A +
        (1 + 2 * Real.pi + 2 * Real.pi ^ 2) * (4 + (1 + 5 * Real.pi + M_c)) * C_r) * ε ^ 3 := by
  rw [ce_den_approx hc₂ hA₀ hA hz₁₀ hz₁ hz₂]
  set A0_bd : ℝ := 1 + 2 * Real.pi + 2 * Real.pi ^ 2
  set Z10_bd : ℝ := 1 + 5 * Real.pi + M_c
  have hP := ce_den_poly_bound hε hε1 hMc_nn hc₁
  have hA0_pos : 0 < A₀ := by rw [hA₀]; positivity
  have hA0_bd : |A₀| ≤ A0_bd := by
    rw [abs_of_pos hA0_pos, hA₀]
    dsimp [A0_bd]
    have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    nlinarith [Real.pi_pos]
  have hz10_bd : |z₁₀| ≤ Z10_bd := by
    rw [hz₁₀]; dsimp [Z10_bd]
    have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h1 := abs_add_le (1 - 5 * Real.pi * ε) (c₁ * ε ^ 2)
    have h2 := abs_sub (1 : ℝ) (5 * Real.pi * ε)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)] at h1
    rw [abs_one, abs_mul, abs_of_pos (by positivity : 0 < 5 * Real.pi), abs_of_pos hε] at h2
    nlinarith [mul_le_mul_of_nonneg_right hsq hMc_nn, Real.pi_pos, hc₁]
  have hrem : |-r₁ + (1 + A₀) * r₂ + eA * z₂ * (1 - z₁) - A₀ * (r₁ * z₂ + z₁₀ * r₂)| ≤
      ((2 + A0_bd) * C_r + 20 * C_A + A0_bd * (4 + Z10_bd) * C_r) * ε ^ 3 := by
    have ht1 : |-r₁ + (1 + A₀) * r₂| ≤ (2 + A0_bd) * C_r * ε ^ 3 := by
      have h1 : |1 + A₀| ≤ 1 + A0_bd := by
        rw [abs_of_pos (by linarith only [hA0_pos])]
        have := (abs_of_pos hA0_pos) ▸ hA0_bd
        linarith only [this]
      have h2 : |(1 + A₀) * r₂| ≤ (1 + A0_bd) * C_r * ε ^ 3 := by
        rw [abs_mul]
        calc |1 + A₀| * |r₂| ≤ (1 + A0_bd) * (C_r * ε ^ 3) := by gcongr
          _ = (1 + A0_bd) * C_r * ε ^ 3 := by ring
      have htri := abs_add_le (-r₁) ((1 + A₀) * r₂)
      rw [abs_neg] at htri; linarith only [htri, hr₁, h2]
    have ht2 : |eA * z₂ * (1 - z₁)| ≤ 20 * C_A * ε ^ 3 := by
      have h1z : |1 - z₁| ≤ 5 := by
        have h := abs_sub (1 : ℝ) z₁
        rw [abs_one] at h; linarith only [h, hz₁_le]
      rw [abs_mul, abs_mul]
      calc |eA| * |z₂| * |1 - z₁| ≤ (C_A * ε ^ 3) * 4 * 5 := by gcongr
        _ = 20 * C_A * ε ^ 3 := by ring
    have ht3 : |A₀ * (r₁ * z₂ + z₁₀ * r₂)| ≤ A0_bd * (4 + Z10_bd) * C_r * ε ^ 3 := by
      rw [abs_mul]
      have hin : |r₁ * z₂ + z₁₀ * r₂| ≤ (4 + Z10_bd) * C_r * ε ^ 3 := by
        have ha : |r₁ * z₂| ≤ 4 * C_r * ε ^ 3 := by
          rw [abs_mul]; calc |r₁| * |z₂| ≤ (C_r * ε ^ 3) * 4 := by gcongr
            _ = 4 * C_r * ε ^ 3 := by ring
        have hb : |z₁₀ * r₂| ≤ Z10_bd * C_r * ε ^ 3 := by
          rw [abs_mul]; calc |z₁₀| * |r₂| ≤ Z10_bd * (C_r * ε ^ 3) := by gcongr
            _ = Z10_bd * C_r * ε ^ 3 := by ring
        linarith only [abs_add_le (r₁ * z₂) (z₁₀ * r₂), ha, hb]
      calc |A₀| * |r₁ * z₂ + z₁₀ * r₂|
          ≤ A0_bd * ((4 + Z10_bd) * C_r * ε ^ 3) := by gcongr
        _ = A0_bd * (4 + Z10_bd) * C_r * ε ^ 3 := by ring
    have htri1 := abs_sub (-r₁ + (1 + A₀) * r₂ + eA * z₂ * (1 - z₁))
      (A₀ * (r₁ * z₂ + z₁₀ * r₂))
    have htri2 := abs_add_le (-r₁ + (1 + A₀) * r₂) (eA * z₂ * (1 - z₁))
    linarith only [ht1, ht2, ht3, htri1, htri2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 3)]
  have hm := mul_le_mul_of_nonneg_left hP (pow_nonneg hε.le 3)
  linarith only [hm, hrem]

private theorem ce_extractL_rat_eq {A z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hden : -z₁ + (1 + A) * z₂ - A * z₁ * z₂ ≠ 0) :
    (z₁⁻¹ * 1 - (1 + A) * z₂⁻¹ * 1 + A * z₂⁻¹ * z₁⁻¹) /
        (-z₂⁻¹ + (1 + A) * z₁⁻¹ - A * 1) =
      (z₂ - (1 + A) * z₁ + A) / (-z₁ + (1 + A) * z₂ - A * z₁ * z₂) := by
  have hden_orig : -z₂⁻¹ + (1 + A) * z₁⁻¹ - A * 1 ≠ 0 := by
    have hid : -z₂⁻¹ + (1 + A) * z₁⁻¹ - A * 1 =
        (-z₁ + (1 + A) * z₂ - A * z₁ * z₂) / (z₁ * z₂) := by
      field_simp [hz₁, hz₂]
    rw [hid]
    exact div_ne_zero hden (mul_ne_zero hz₁ hz₂)
  rw [div_eq_div_iff hden_orig hden]
  field_simp [hz₁, hz₂]

/-- Joint-regime $\Omega(1)$ lower bound for Corollary III.3: at $L = 0$,
$\omega = 1$, $y_0 = 1$, $q_0 = \frac{1}{2}$, and $t = 0$ ($T = 2\pi$, $T_{\max} = 4\pi$), along the
diagonal $\delta = 2\epsilon$ inside the regime $0 < \epsilon < \delta$, the drift-compensated
three-point extractor satisfies $|\hat{L} - 0| \ge 1$ for all sufficiently small $\epsilon > 0$. -/
theorem drift_corollary_extractL_full_loop_joint_lower_bound :
    ∃ ε₂ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₂,
      ∃ x : ℝ → ℝ,
        IsDriftLoopSolOn 0 ε 1 (1 / 2) (2 * ε) (2 * (2 * Real.pi / 1)) x ∧
        x 0 = 0 + 1 / 2 + 1 ∧
        (∀ x' : ℝ → ℝ,
          IsDriftLoopSolOn 0 ε 1 (1 / 2) (2 * ε) (2 * (2 * Real.pi / 1)) x' →
          x' 0 = 0 + 1 / 2 + 1 → Set.EqOn x' x (Set.Icc 0 (2 * (2 * Real.pi / 1)))) ∧
        1 ≤ |driftExtractL (Real.exp (ε * (2 * Real.pi / 1)))
          (x 0 - driftSignal (1 / 2) (2 * ε) 0)
          (x (2 * Real.pi / 1) - driftSignal (1 / 2) (2 * ε) (2 * Real.pi / 1))
          (x (2 * (2 * Real.pi / 1)) - driftSignal (1 / 2) (2 * ε) (2 * (2 * Real.pi / 1))) -
          0| := by
  obtain ⟨ε₁, hε₁_pos, C_r, hC_r_nn, M_w, _, M_c, hM_c_nn, hwc_bd, hz_ex⟩ :=
    jointCounterexample_z_exists
  let C_A : ℝ := 16 * Real.pi ^ 3 / 9
  have hC_A_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
  let K_num : ℝ := 2 * Real.pi * M_c + 10 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * M_c +
    (3 + 2 * Real.pi + 2 * Real.pi ^ 2) * C_r + 5 * C_A
  let P_bd : ℝ := 18 * Real.pi * M_c + 240 * Real.pi ^ 3 +
    (2 * M_c ^ 2 + 28 * Real.pi ^ 2 * M_c + 560 * Real.pi ^ 4) +
    (4 * Real.pi * M_c ^ 2 + 92 * Real.pi ^ 3 * M_c + 660 * Real.pi ^ 5) +
    (4 * Real.pi ^ 2 * M_c ^ 2 + 132 * Real.pi ^ 4 * M_c)
  let Z10_bd : ℝ := 1 + 5 * Real.pi + M_c
  let A0_bd : ℝ := 1 + 2 * Real.pi + 2 * Real.pi ^ 2
  let K_den : ℝ := P_bd + (2 + A0_bd) * C_r + 20 * C_A + A0_bd * (4 + Z10_bd) * C_r
  have hK_num_nn : 0 ≤ K_num := by dsimp [K_num, C_A]; positivity
  have hK_den_nn : 0 ≤ K_den := by dsimp [K_den, P_bd, Z10_bd, A0_bd, C_A]; positivity
  let ε₂ : ℝ := min ε₁ (min (1 / (2 * Real.pi))
    (min (10 * Real.pi ^ 2 / (K_num + 1)) (7 * Real.pi ^ 2 / (K_den + 1))))
  have hε₂_pos : 0 < ε₂ := lt_min hε₁_pos (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  refine ⟨ε₂, hε₂_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩
  have hε_2pi : 2 * Real.pi * ε ≤ 1 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h
    linarith only [hm]
  have hε_le1 : ε ≤ 1 := by
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hε_num : K_num * ε ≤ 10 * Real.pi ^ 2 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < K_num + 1)).mp h
    nlinarith
  have hε_den : K_den * ε ≤ 7 * Real.pi ^ 2 := by
    have h := hε.2.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < K_den + 1)).mp h
    nlinarith
  obtain ⟨x, z, hx_sol, hx0, hx_sub, hz_box, hz_app⟩ := hz_ex ε hε1
  have hTmax_eq : 2 * (2 * Real.pi / 1) = 4 * Real.pi := by ring
  have hx0_eq : x 0 = 0 + 1 / 2 + 1 := by linarith only [hx0]
  refine ⟨x, by simpa only [hTmax_eq] using hx_sol, hx0_eq,
    fun x' hx' hx'0 ↦ drift_loop_unique_on (by simpa only [hTmax_eq] using hx_sol) hx'
      (hx'0.trans hx0_eq.symm), ?_⟩
  have hm1 : 2 * Real.pi ∈ Set.Icc (0 : ℝ) (4 * Real.pi) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hm2 : 4 * Real.pi ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := ⟨by positivity, le_rfl⟩
  let A : ℝ := Real.exp (ε * (2 * Real.pi / 1))
  let A₀ : ℝ := 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2
  let eA : ℝ := A - A₀
  have heA_eq : A = 1 + 2 * Real.pi * ε + 2 * Real.pi ^ 2 * ε ^ 2 + eA := by
    dsimp [eA, A₀]; ring
  have heA_eq' : A = A₀ + eA := by dsimp [eA]; ring
  have heA_bd : |eA| ≤ C_A * ε ^ 3 := ce_exp_cubic_err hε_pos hε_2pi
  let c₁ : ℝ := ceZc (2 * Real.pi)
  let c₂ : ℝ := ceZc (4 * Real.pi)
  have hc₂ : c₂ = 2 * c₁ + 66 * Real.pi ^ 2 := by
    dsimp [c₁, c₂]; linarith only [ceZc_second_diff]
  have hc₁_bd : |c₁| ≤ M_c := (hwc_bd (2 * Real.pi) hm1).2
  let z₁ : ℝ := z (2 * Real.pi)
  let z₂ : ℝ := z (4 * Real.pi)
  have hz₁_pos : 0 < z₁ := by linarith only [(hz_box (2 * Real.pi) hm1).1]
  have hz₂_pos : 0 < z₂ := by linarith only [(hz_box (4 * Real.pi) hm2).1]
  have hz₁_le : |z₁| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [(hz_box (2 * Real.pi) hm1).1], (hz_box (2 * Real.pi) hm1).2⟩
  have hz₂_le : |z₂| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [(hz_box (4 * Real.pi) hm2).1], (hz_box (4 * Real.pi) hm2).2⟩
  let r₁ : ℝ := z₁ - (ceZb (2 * Real.pi) + ε * ceZw (2 * Real.pi) + ε ^ 2 * c₁)
  let r₂ : ℝ := z₂ - (ceZb (4 * Real.pi) + ε * ceZw (4 * Real.pi) + ε ^ 2 * c₂)
  have hr₁_bd : |r₁| ≤ C_r * ε ^ 3 := hz_app (2 * Real.pi) hm1
  have hr₂_bd : |r₂| ≤ C_r * ε ^ 3 := hz_app (4 * Real.pi) hm2
  let z₁₀ : ℝ := 1 - 5 * Real.pi * ε + c₁ * ε ^ 2
  have hz₁_eq : z₁ = 1 - 5 * Real.pi * ε + c₁ * ε ^ 2 + r₁ := by
    dsimp [r₁]; rw [ceZb_two_pi, ceZw_two_pi]; ring
  have hz₁_eq' : z₁ = z₁₀ + r₁ := hz₁_eq
  have hz₂_eq : z₂ = 1 - 10 * Real.pi * ε + c₂ * ε ^ 2 + r₂ := by
    dsimp [r₂]; rw [ceZb_four_pi, ceZw_four_pi]; ring
  have hnum_err :
      |z₂ - (1 + A) * z₁ + A - 76 * Real.pi ^ 2 * ε ^ 2| ≤ K_num * ε ^ 3 :=
    ce_num_err_bound hε_pos hε_le1 hM_c_nn hC_A_nn hc₂ heA_eq hz₁_eq hz₂_eq hc₁_bd hz₁_le
      hr₁_bd hr₂_bd heA_bd
  have hden_err :
      |-z₁ + (1 + A) * z₂ - A * z₁ * z₂ - 26 * Real.pi ^ 2 * ε ^ 2| ≤ K_den * ε ^ 3 :=
    ce_den_err_bound hε_pos hε_le1 hM_c_nn hC_r_nn hC_A_nn hc₂ rfl heA_eq' rfl hz₁_eq' hz₂_eq
      hc₁_bd hz₁_le hz₂_le hr₁_bd hr₂_bd heA_bd
  have hnum_lo : 66 * Real.pi ^ 2 * ε ^ 2 ≤ z₂ - (1 + A) * z₁ + A := by
    have h1 := (abs_le.mp hnum_err).1
    have h2 : K_num * ε ^ 3 ≤ 10 * Real.pi ^ 2 * ε ^ 2 := by
      calc K_num * ε ^ 3 = (K_num * ε) * ε ^ 2 := by ring
        _ ≤ (10 * Real.pi ^ 2) * ε ^ 2 := by gcongr
        _ = 10 * Real.pi ^ 2 * ε ^ 2 := by ring
    linarith only [h1, h2]
  have hden_lo : 19 * Real.pi ^ 2 * ε ^ 2 ≤ -z₁ + (1 + A) * z₂ - A * z₁ * z₂ := by
    have h1 := (abs_le.mp hden_err).1
    have h2 : K_den * ε ^ 3 ≤ 7 * Real.pi ^ 2 * ε ^ 2 := by
      calc K_den * ε ^ 3 = (K_den * ε) * ε ^ 2 := by ring
        _ ≤ (7 * Real.pi ^ 2) * ε ^ 2 := by gcongr
        _ = 7 * Real.pi ^ 2 * ε ^ 2 := by ring
    linarith only [h1, h2]
  have hden_hi : -z₁ + (1 + A) * z₂ - A * z₁ * z₂ ≤ 33 * Real.pi ^ 2 * ε ^ 2 := by
    have h1 := (abs_le.mp hden_err).2
    have h2 : K_den * ε ^ 3 ≤ 7 * Real.pi ^ 2 * ε ^ 2 := by
      calc K_den * ε ^ 3 = (K_den * ε) * ε ^ 2 := by ring
        _ ≤ (7 * Real.pi ^ 2) * ε ^ 2 := by gcongr
        _ = 7 * Real.pi ^ 2 * ε ^ 2 := by ring
    linarith only [h1, h2]
  have hden_pos : 0 < -z₁ + (1 + A) * z₂ - A * z₁ * z₂ :=
    lt_of_lt_of_le (by positivity) hden_lo
  have hh0 : x 0 - driftSignal (1 / 2) (2 * ε) 0 = 1 := by
    rw [hx0_eq, driftSignal_zero]; ring
  have hh1 : x (2 * Real.pi / 1) - driftSignal (1 / 2) (2 * ε) (2 * Real.pi / 1) = z₁⁻¹ := by
    rw [div_one]; exact hx_sub (2 * Real.pi) hm1
  have hh2 :
      x (2 * (2 * Real.pi / 1)) - driftSignal (1 / 2) (2 * ε) (2 * (2 * Real.pi / 1)) = z₂⁻¹ := by
    rw [div_one, show 2 * (2 * Real.pi) = 4 * Real.pi by ring]
    exact hx_sub (4 * Real.pi) hm2
  rw [hh0, hh1, hh2, sub_zero, driftExtractL_def]
  rw [ce_extractL_rat_eq hz₁_pos.ne' hz₂_pos.ne' hden_pos.ne', abs_div,
    abs_of_pos (lt_of_lt_of_le (by positivity) hnum_lo), abs_of_pos hden_pos, le_div_iff₀ hden_pos]
  linarith only [hnum_lo, hden_hi, mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hε_pos)]

/-- Refutation of an $\mathcal{O}(\delta) + \mathcal{O}(\epsilon^2)$ Corollary III.3 bound uniform
in the joint regime $0 < \epsilon < \delta \to 0^+$: there do not exist $\epsilon_0, \delta_0 > 0$
and $C_1, C_2 \ge 0$ such that $|\hat{L} - L| \le C_1 \delta + C_2 \epsilon^2$ holds for all
$(\epsilon, \delta) \in (0, \epsilon_0) \times (0, \delta_0)$ with $\epsilon < \delta$. -/
theorem drift_corollary_extractL_full_loop_joint_counterexample :
    ¬ ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ε < δ →
        ∃ x : ℝ → ℝ,
          IsDriftLoopSolOn 0 ε 1 (1 / 2) δ (2 * (2 * Real.pi / 1)) x ∧
          x 0 = 0 + 1 / 2 + 1 ∧
          |driftExtractL (Real.exp (ε * (2 * Real.pi / 1)))
            (x 0 - driftSignal (1 / 2) δ 0)
            (x (2 * Real.pi / 1) - driftSignal (1 / 2) δ (2 * Real.pi / 1))
            (x (2 * (2 * Real.pi / 1)) - driftSignal (1 / 2) δ (2 * (2 * Real.pi / 1))) - 0| ≤
            C₁ * δ + C₂ * ε ^ 2 := by
  rintro ⟨ε₀, hε₀, δ₀, hδ₀, C₁, hC₁, C₂, hC₂, hfor⟩
  obtain ⟨ε₂, hε₂, hlb⟩ := drift_corollary_extractL_full_loop_joint_lower_bound
  let ε : ℝ := min (ε₀ / 2) (min (δ₀ / 4) (min (ε₂ / 2)
    (min (1 / (4 * (C₁ + 1))) (1 / (2 * (C₂ + 1))))))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (lt_min (by positivity)
    (lt_min (half_pos hε₂) (lt_min (by positivity) (by positivity))))
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) ε₀ :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  have hδ_mem : 2 * ε ∈ Set.Ioo (0 : ℝ) δ₀ := by
    refine ⟨by positivity, ?_⟩
    have hle : ε ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_mem2 : ε ∈ Set.Ioo (0 : ℝ) ε₂ :=
    ⟨hε_pos, ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hε₂)⟩
  obtain ⟨x', hx', hx'0, hbd⟩ := hfor ε hε_mem (2 * ε) hδ_mem (by linarith)
  obtain ⟨x, _, _, hx_uniq, h1⟩ := hlb ε hε_mem2
  have heq_on : Set.EqOn x' x (Set.Icc 0 (2 * (2 * Real.pi / 1))) := hx_uniq x' hx' hx'0
  have h0 : x' 0 = x 0 := heq_on ⟨le_rfl, by positivity⟩
  have hT : x' (2 * Real.pi / 1) = x (2 * Real.pi / 1) :=
    heq_on ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2T : x' (2 * (2 * Real.pi / 1)) = x (2 * (2 * Real.pi / 1)) :=
    heq_on ⟨by positivity, le_rfl⟩
  rw [h0, hT, h2T] at hbd
  have hC1_term : C₁ * (2 * ε) < 1 / 2 := by
    have hle : ε ≤ 1 / (4 * (C₁ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * (C₁ + 1))).mp hle
    nlinarith [hε_pos]
  have hC2_term : C₂ * ε ^ 2 < 1 / 2 := by
    have hle1 : ε ≤ 1 / (2 * (C₂ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (C₂ + 1))).mp hle1
    have hε_le1 : ε ≤ 1 := by
      have : 1 / (2 * (C₂ + 1)) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith)
      linarith
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hC₂]
  linarith

end Papers.arxiv_2203_11696
