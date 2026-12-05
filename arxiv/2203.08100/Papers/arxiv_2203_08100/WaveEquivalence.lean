module

public import Papers.arxiv_2203_08100.RiemannToWave

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Spatial-Derivative Fixed-Point Regularity and Wave Equation Equivalence (`arXiv:2203.08100`, §3)

Regularity and PDE verification for a fixed point `(u, R, S)` whose spatial derivatives
`(spaceDeriv R, spaceDeriv S)` exist continuously (`Proposition \ref{pr-non}`), and recovery
of a `C²` classical solution `u` to the quasilinear wave equation `\eqref{req}` from a
Riemann-invariant transport solution (`Proposition \ref{last-pr}`, `\eqref{fs20}`–`\eqref{ux-rel}`),
in Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field
degeneracy: 1D case* (`arXiv:2203.08100`, `main.tex` lines 745–854).

## Main declarations

* `Papers.arxiv_2203_08100.riemann_transport_from_fixed_point`: `C¹` regularity,
  `InSetY` weighted bounds, and `IsRiemannTransportSol` PDE verification for a fixed point
  `(u, R, S)` whose spatial derivatives exist continuously and satisfy the weighted `⟨x⟩^γ` bounds.
* `Papers.arxiv_2203_08100.wave_sol_of_transport_and_init_compat`: `Proposition \ref{last-pr}`
  wave-equation recovery — under `(u₀, u₁) ∈ C² × C¹_b` and `\eqref{fs20}`, `u` is a `C²`
  classical solution to `\eqref{req}` with Riemann invariants `(R, S)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 783–805 (`Proposition \ref{pr-non}`, `\eqref{V-eq}`, `\eqref{W-eq}`):
    `riemann_transport_from_fixed_point`.
  * Lines 806–854 (`\eqref{fs20}`, `Proposition \ref{last-pr}`, `\eqref{u-bibun}`–`\eqref{ux-rel}`):
    `wave_sol_of_transport_and_init_compat`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Expanding-Cone Convergence of Picard Spatial Derivatives -/

section PicardGradConvergence

/-- Small-time power bound `(1 + c T)^p ≤ 2` for `T ∈ (0, δ]`. -/
theorem exists_pos_rpow_one_add_le_two_weq {c p : ℝ} (_hc : 0 ≤ c) (hp : 0 ≤ p) :
    ∃ δ > 0, ∀ T ∈ Set.Ioc 0 δ, (1 + c * T) ^ p ≤ 2 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + c * t) ^ p) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hp)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 : ℝ) zero_lt_one
  refine ⟨δ / 2, half_pos hδ, fun T hT ↦ ?_⟩
  have hdist : dist T 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hT.1]; linarith [hT.2]
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have h0 : (1 + c * (0 : ℝ)) ^ p = 1 := by simp
  linarith [hclose.2]

/-- Small-time weight comparison along a characteristic curve (`(1 + A₁^a T)^p ≤ 2`). -/
theorem charCurve_weight_le_two_weq {T a α A₀ A₁ A₂ p δ : ℝ} {v : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a)
    (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hp : 0 ≤ p)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hT_p : ∀ T' ∈ Set.Ioc 0 δ, (1 + A₁ ^ a * T') ^ p ≤ 2) (hT_δ : T ≤ δ)
    {sign s t : ℝ} (hsign : |sign| ≤ 1) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    japaneseBracket x ^ p ≤ 2 * japaneseBracket (charCurve T a sign v s t x) ^ p := by
  have hex := abs_charCurve_sub_le ha hA₀ hA₂ hv_cd hv_bnd hv_grad hs ht x (sign := sign)
  have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hA1_pos : 0 < A₁ := lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α)))
    ((hv_bnd t ht x).1.trans (hv_bnd t ht x).2)
  have hdiff : |charCurve T a sign v s t x - x| ≤ A₁ ^ a * T := by
    calc |charCurve T a sign v s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := hex
      _ ≤ 1 * A₁ ^ a * T := mul_le_mul
          (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA1_pos.le a))
          hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA1_pos.le a))
      _ = A₁ ^ a * T := by ring
  have h1 : 1 + |x - charCurve T a sign v s t x| ≤ 1 + A₁ ^ a * T := by
    rw [abs_sub_comm]; linarith
  refine (japaneseBracket_rpow_le_two_mul hp ?_).1
  exact (Real.rpow_le_rpow (by positivity) h1 hp).trans (hT_p T ⟨hT, hT_δ⟩)

/-- Small-time spatial-Jacobian bound `|∂_x x_±(s; t, x)| ≤ 2` (`Lemma \ref{x-d-lm}`). -/
theorem charCurve_deriv_space_le_two_weq {T a α A₀ A₁ A₂ : ℝ} {v : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hT_log : a * A₂ / A₀ * T ≤ Real.log 2)
    {sign s t : ℝ} (hsign : |sign| ≤ 1) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |deriv (fun y ↦ charCurve T a sign v s t y) x| ≤ 2 := by
  have hx := (x_d_lm (sign := sign) hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad hs ht x).2.2.2
  have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hexp : Real.exp (|sign| * a * A₂ / A₀ * |t - s|) ≤ 2 := by
    have hmul : |sign| * a * A₂ / A₀ * |t - s| ≤ a * A₂ / A₀ * T := by
      have h1 : |sign| * a * A₂ / A₀ ≤ 1 * a * A₂ / A₀ := by
        have hnn : 0 ≤ a * A₂ / A₀ := by positivity
        calc |sign| * a * A₂ / A₀ = |sign| * (a * A₂ / A₀) := by ring
          _ ≤ 1 * (a * A₂ / A₀) := mul_le_mul_of_nonneg_right hsign hnn
          _ = 1 * a * A₂ / A₀ := by ring
      calc |sign| * a * A₂ / A₀ * |t - s|
          ≤ (1 * a * A₂ / A₀) * T :=
            mul_le_mul h1 hts (abs_nonneg _) (by positivity)
        _ = a * A₂ / A₀ * T := by ring
    calc Real.exp (|sign| * a * A₂ / A₀ * |t - s|) ≤ Real.exp (a * A₂ / A₀ * T) :=
          Real.exp_le_exp.mpr hmul
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hT_log
      _ = 2 := Real.exp_log two_pos
  exact hx.trans hexp

/-- Regularity and PDE verification for a fixed point `(u, R, S)` whose spatial derivatives
`(spaceDeriv R, spaceDeriv S)` exist continuously and satisfy the weighted bounds. -/
theorem riemann_transport_from_fixed_point {T a α β A₀ A₁ A₂ A₃ A₄ A₅ CF : ℝ}
    {F u₀ R₀ S₀ : ℝ → ℝ} {u R S : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 < A₃) (hCF : 0 < CF)
    (hu_inX : InSetX T a α β A₀ A₁ A₂ A₃ u₀ u)
    (hR_c : ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ))
    (hS_c : ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ))
    (hR_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, |R (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hS_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, |S (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hR_sd : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun y ↦ R (t, y)) (spaceDeriv R (t, x)) x)
    (hS_sd : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun y ↦ S (t, y)) (spaceDeriv S (t, x)) x)
    (hRx_c : ContinuousOn (spaceDeriv R) (Set.Icc 0 T ×ˢ Set.univ))
    (hSx_c : ContinuousOn (spaceDeriv S) (Set.Icc 0 T ×ˢ Set.univ))
    (hRx_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x,
      japaneseBracket x ^ gammaExp a α * |spaceDeriv R (t, x)| ≤ A₄)
    (hSx_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x,
      japaneseBracket x ^ gammaExp a α * |spaceDeriv S (t, x)| ≤ A₄)
    (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀) (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    (hfix : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      R (t, x) = phiR T a F R₀ u R S (t, x) ∧ S (t, x) = phiS T a F S₀ u R S (t, x))
    (hA₅_eq : A₅ = chosenA5 a A₀ A₁ A₃ A₄ CF) :
    InSetY T a α β A₃ A₄ A₅ R₀ R ∧
      InSetY T a α β A₃ A₄ A₅ S₀ S ∧
      IsRiemannTransportSol T a F u R S := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂ hαβ ht x
  have hu_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p := fun p hp ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α))) (hu_prop.2.2.1 p.1 hp.1 p.2).1
  have hF_c : ContinuousOn F (Set.Ioi 0) := hF_cd.continuousOn
  have hdF_c : ContinuousOn (deriv F) (Set.Ioi 0) :=
    hF_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hH_sd : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      HasDerivAt (fun z ↦ rhsN1L a F u R S (s, z))
        (linSource1 a F u R S (spaceDeriv R) (spaceDeriv S) (s, y)) y ∧
      HasDerivAt (fun z ↦ rhsN2L a F u R S (s, z))
        (linSource2 a F u R S (spaceDeriv R) (spaceDeriv S) (s, y)) y := by
    intro s hs y
    have hp : (s, y) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨hs, mem_univ y⟩
    have hpos : 0 < u (s, y) := hu_pos (s, y) hp
    have hu_d : HasDerivAt (fun z ↦ u (s, z)) (spaceDeriv u (s, y)) y :=
      ContDiffOn.hasDerivAt_spaceDeriv hu_prop.1 hs (x := y)
    have hR_d := hR_sd s hs y
    have hS_d := hS_sd s hs y
    have hF_at : HasDerivAt F (deriv F (u (s, y))) (u (s, y)) :=
      ((hF_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).differentiableAt one_ne_zero).hasDerivAt
    have hFv_d := hF_at.comp y hu_d
    have hua_d : HasDerivAt (fun z ↦ u (s, z) ^ a)
        (a * u (s, y) ^ (a - 1) * spaceDeriv u (s, y)) y :=
      (hu_d.rpow_const (p := a) (Or.inl hpos.ne')).congr_deriv (by ring)
    have hpow_ne : u (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
    have h2a : u (s, y) ^ (2 * a) = u (s, y) ^ a * u (s, y) ^ a := by
      rw [← Real.rpow_add hpos, two_mul]
    have hL_d : HasDerivAt (fun z ↦ linTermL F a (u (s, z)) (R (s, z)) (S (s, z)))
        (((deriv F (u (s, y)) * u (s, y) ^ a - a * F (u (s, y)) * u (s, y) ^ (a - 1)) /
          (2 * u (s, y) ^ (2 * a))) * spaceDeriv u (s, y) * (R (s, y) - S (s, y)) +
        (F (u (s, y)) / (2 * u (s, y) ^ a)) * (spaceDeriv R (s, y) - spaceDeriv S (s, y))) y := by
      have hq := (HasDerivAt.div (hFv_d.mul (hR_d.sub hS_d)) (hua_d.const_mul 2)
        (mul_ne_zero two_ne_zero hpow_ne)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ linTermL_def F a (u (s, z)) (R (s, z)) (S (s, z)))
      refine hq.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
      rw [h2a]; field_simp [hpos.ne', hpow_ne]; ring
    have hR2_d : HasDerivAt (fun z ↦ R (s, z) ^ 2) (2 * R (s, y) * spaceDeriv R (s, y)) y :=
      (hR_d.pow 2).congr_deriv (by ring)
    have hS2_d : HasDerivAt (fun z ↦ S (s, z) ^ 2) (2 * S (s, y) * spaceDeriv S (s, y)) y :=
      (hS_d.pow 2).congr_deriv (by ring)
    have hN1_d : HasDerivAt (fun z ↦ nonlinN1 a (u (s, z)) (R (s, z)) (S (s, z)))
        ((-a / (2 * u (s, y) ^ 2)) * (R (s, y) ^ 2 - R (s, y) * S (s, y)) *
          spaceDeriv u (s, y) +
        (a / (2 * u (s, y))) * (2 * R (s, y) - S (s, y)) * spaceDeriv R (s, y) +
        (-a / (2 * u (s, y))) * R (s, y) * spaceDeriv S (s, y)) y := by
      have hq := ((HasDerivAt.div (hasDerivAt_const y a) (hu_d.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne')).mul
        (hR2_d.sub (hR_d.mul hS_d))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ nonlinN1_def a (u (s, z)) (R (s, z)) (S (s, z)))
      refine hq.congr_deriv ?_
      simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [hpos.ne']; ring
    have hN2_d : HasDerivAt (fun z ↦ nonlinN2 a (u (s, z)) (R (s, z)) (S (s, z)))
        ((-a / (2 * u (s, y) ^ 2)) * (S (s, y) ^ 2 - R (s, y) * S (s, y)) *
          spaceDeriv u (s, y) +
        (-a / (2 * u (s, y))) * S (s, y) * spaceDeriv R (s, y) +
        (a / (2 * u (s, y))) * (2 * S (s, y) - R (s, y)) * spaceDeriv S (s, y)) y := by
      have hq := ((HasDerivAt.div (hasDerivAt_const y a) (hu_d.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne')).mul
        (hS2_d.sub (hR_d.mul hS_d))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ nonlinN2_def a (u (s, z)) (R (s, z)) (S (s, z)))
      refine hq.congr_deriv ?_
      simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [hpos.ne']; ring
    refine ⟨?_, ?_⟩
    · refine ((hN1_d.add hL_d).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          simp only [Pi.add_apply]; exact rhsN1L_def a F u R S (s, z))).congr_deriv ?_
      rw [linSource1_def]; ring
    · refine ((hN2_d.add hL_d).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          simp only [Pi.add_apply]; exact rhsN2L_def a F u R S (s, z))).congr_deriv ?_
      rw [linSource2_def]; ring
  have hux_c : ContinuousOn (spaceDeriv u) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hu_prop.1 hT (m := 0)).continuousOn
  have hua_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu_prop.1.continuousOn.rpow_const fun p hp ↦ Or.inl (hu_pos p hp).ne'
  have hFv_c : ContinuousOn (fun p : ℝ × ℝ ↦ F (u p)) (Set.Icc 0 T ×ˢ Set.univ) :=
    hF_c.comp hu_prop.1.continuousOn hu_pos
  have hL_c : ContinuousOn (fun p ↦ linTermL F a (u p) (R p) (S p)) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((hFv_c.mul (hR_c.sub hS_c)).div (continuousOn_const.mul hua_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos p hp) a).ne').congr
      fun p _ ↦ linTermL_def _ _ _ _ _
  have hH1_c : ContinuousOn (rhsN1L a F u R S) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul
      ((hR_c.pow 2).sub (hR_c.mul hS_c))).add hL_c).congr
      (fun p _ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
        rw [rhsN1L_def, nonlinN1_def])
  have hH2_c : ContinuousOn (rhsN2L a F u R S) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul
      ((hS_c.pow 2).sub (hR_c.mul hS_c))).add hL_c).congr
      (fun p _ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
        rw [rhsN2L_def, nonlinN2_def])
  have hL2_c_coeff : ContinuousOn (fun p : ℝ × ℝ ↦
      ((deriv F (u p) * u p ^ a - a * F (u p) * u p ^ (a - 1)) / (2 * u p ^ (2 * a))) *
        (R p - S p)) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((((hdF_c.comp hu_prop.1.continuousOn hu_pos).mul hua_c).sub
      ((continuousOn_const.mul hFv_c).mul
        (hu_prop.1.continuousOn.rpow_const fun p hp ↦ Or.inl (hu_pos p hp).ne'))).div
      (continuousOn_const.mul
        (hu_prop.1.continuousOn.rpow_const fun p hp ↦ Or.inl (hu_pos p hp).ne'))
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos p hp) (2 * a)).ne').mul
      (hR_c.sub hS_c)
  have hL_coeff : ContinuousOn (fun p : ℝ × ℝ ↦ F (u p) / (2 * u p ^ a))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hFv_c.div (continuousOn_const.mul hua_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos p hp) a).ne'
  have hLS1_c : ContinuousOn (linSource1 a F u R S (spaceDeriv R) (spaceDeriv S))
      (Set.Icc 0 T ×ˢ Set.univ) := by
    have h1 := ((continuousOn_const (c := -a)).div
      (continuousOn_const.mul (hu_prop.1.continuousOn.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_pos p hp).ne')).mul
      ((hR_c.pow 2).sub (hR_c.mul hS_c))
    have h3 := ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul
      (((continuousOn_const (c := (2 : ℝ))).mul hR_c).sub hS_c)).add hL_coeff).mul hRx_c
    have h4 := ((((continuousOn_const (c := -a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul hR_c).sub hL_coeff).mul hSx_c
    exact ((((h1.add hL2_c_coeff).mul hux_c).add h3).add h4).congr fun p _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; exact linSource1_def _ _ _ _ _ _ _ p
  have hLS2_c : ContinuousOn (linSource2 a F u R S (spaceDeriv R) (spaceDeriv S))
      (Set.Icc 0 T ×ˢ Set.univ) := by
    have h1 := ((continuousOn_const (c := -a)).div
      (continuousOn_const.mul (hu_prop.1.continuousOn.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_pos p hp).ne')).mul
      ((hS_c.pow 2).sub (hR_c.mul hS_c))
    have h3 := ((((continuousOn_const (c := -a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul hS_c).add hL_coeff).mul hRx_c
    have h4 := ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_prop.1.continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos p hp).ne').mul
      (((continuousOn_const (c := (2 : ℝ))).mul hS_c).sub hR_c)).sub hL_coeff).mul hSx_c
    exact ((((h1.add hL2_c_coeff).mul hux_c).add h3).add h4).congr fun p _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; exact linSource2_def _ _ _ _ _ _ _ p
  have mk_td : ∀ (sign : ℝ) (g₀ : ℝ → ℝ) (H Hx w : ℝ × ℝ → ℝ),
      |sign| ≤ 1 → ContDiff ℝ 1 g₀ → ContinuousOn H (Set.Icc 0 T ×ˢ Set.univ) →
      ContinuousOn Hx (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ s ∈ Set.Icc 0 T, ∀ y : ℝ, HasDerivAt (fun z ↦ H (s, z)) (Hx (s, y)) y) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        w (t, x) = g₀ (charCurve T a sign u 0 t x) +
          ∫ s in (0 : ℝ)..t, H (s, charCurve T a sign u s t x)) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun τ ↦ w (τ, x))
          (-sign * u (t, x) ^ a *
            (deriv g₀ (charCurve T a sign u 0 t x) * deriv (fun y ↦ charCurve T a sign u 0 t y) x +
              ∫ s in (0 : ℝ)..t, Hx (s, charCurve T a sign u s t x) *
                deriv (fun y ↦ charCurve T a sign u s t y) x) + H (t, x))
          (Set.Icc 0 T) t := by
    intro sign g₀ H Hx w hsign hg₀ hH hHx hH_d hw_eq t ht x
    have hch_c := continuousOn_charCurve ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad (sign := sign)
    have hdch_c := continuousOn_deriv_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := sign)
    have hd0 := hasDerivWithinAt_charCurve_initTime hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
      h0_mem ht x (sign := sign)
    have hterm0 := (hg₀.differentiable one_ne_zero _).hasDerivAt.comp_hasDerivWithinAt t hd0
    let G : ℝ → ℝ → ℝ := fun s τ ↦ H (s, charCurve T a sign u s τ x)
    let Gt : ℝ → ℝ → ℝ := fun s τ ↦
      Hx (s, charCurve T a sign u s τ x) *
        (-sign * u (τ, x) ^ a * deriv (fun y ↦ charCurve T a sign u s τ y) x)
    have hu_sl : ContinuousOn (fun τ : ℝ ↦ u (τ, x)) (Set.Icc 0 T) :=
      hu_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hch_tx : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign u p.1 p.2 x)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hch_c.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun p hp ↦ ⟨hp.1, hp.2, mem_univ _⟩
    have hdch_tx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a sign u p.1 p.2 y) x)
        (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hdch_c.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun p hp ↦ ⟨hp.1, hp.2, mem_univ _⟩
    have hG_c : ContinuousOn (uncurry G) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
      hH.comp (continuousOn_fst.prodMk hch_tx) fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hGt_c : ContinuousOn (uncurry Gt) (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
      have hpow_c : ContinuousOn (fun p : ℝ × ℝ ↦ -sign * u (p.2, x) ^ a)
          (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
        continuousOn_const.mul
          ((hu_prop.1.continuousOn.comp (continuousOn_snd.prodMk continuousOn_const)
            fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) ↦ ⟨hp.2, mem_univ _⟩).rpow_const
            fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) ↦
              Or.inl (hu_pos (p.2, x) ⟨hp.2, mem_univ _⟩).ne')
      exact (hHx.comp (continuousOn_fst.prodMk hch_tx) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul
        (hpow_c.mul hdch_tx)
    have hderiv_τ : ∀ s ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ G s r) (Gt s τ) (Set.Icc 0 T) τ := by
      intro s hs τ hτ
      change HasDerivWithinAt ((fun z ↦ H (s, z)) ∘ fun r ↦ charCurve T a sign u s r x)
        (Gt s τ) (Set.Icc 0 T) τ
      exact (hH_d s hs (charCurve T a sign u s τ x)).comp_hasDerivWithinAt τ
        (hasDerivWithinAt_charCurve_initTime hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
          hs hτ x (sign := sign))
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      hG_c hGt_c hderiv_τ h0_mem ht eventually_mem_nhdsWithin
      (hasDerivWithinAt_id t (Set.Icc 0 T))
    refine ((hterm0.add hleib).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hw_eq τ hτ x)
      (hw_eq t ht x)).congr_deriv ?_
    have hinit : G t t * 1 = H (t, x) := by simp [G, charCurve_init ht]
    have hpull : (∫ s in (0 : ℝ)..t, Gt s t) =
        (-sign * u (t, x) ^ a) * ∫ s in (0 : ℝ)..t,
          Hx (s, charCurve T a sign u s t x) * deriv (fun y ↦ charCurve T a sign u s t y) x := by
      have hfn : (fun s ↦ Gt s t) = fun s ↦
          (-sign * u (t, x) ^ a) * (Hx (s, charCurve T a sign u s t x) *
            deriv (fun y ↦ charCurve T a sign u s t y) x) := funext fun s ↦ by dsimp [Gt]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hinit, hpull]; ring
  have hRx_eq_psi : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      spaceDeriv R (t, x) = psiV T a F R₀ u R S (spaceDeriv R) (spaceDeriv S) (t, x) := by
    intro t ht x
    have hcd0 := contDiff_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad h0_mem ht
      (sign := -1)
    have ht0 : HasDerivAt (fun y ↦ R₀ (charCurve T a (-1) u 0 t y))
        (deriv R₀ (charCurve T a (-1) u 0 t x) * deriv (fun y ↦ charCurve T a (-1) u 0 t y) x) x :=
      (hR₀_cd.differentiable one_ne_zero _).hasDerivAt.comp x
        (hcd0.differentiable one_ne_zero x).hasDerivAt
    let G : ℝ → ℝ → ℝ := fun s y ↦ rhsN1L a F u R S (s, charCurve T a (-1) u s t y)
    let Gy : ℝ → ℝ → ℝ := fun s y ↦
      linSource1 a F u R S (spaceDeriv R) (spaceDeriv S) (s, charCurve T a (-1) u s t y) *
        deriv (fun z ↦ charCurve T a (-1) u s t z) y
    have hch_c := continuousOn_charCurve ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad (sign := -1)
    have hdch_c := continuousOn_deriv_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := -1)
    have hch_sl : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a (-1) u p.1 t p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hch_c.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hdch_sl : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ charCurve T a (-1) u p.1 t z) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hdch_c.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hG_c : ContinuousOn (uncurry G) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      hH1_c.comp (continuousOn_fst.prodMk (hch_sl.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hGy_c : ContinuousOn (uncurry Gy) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      (hLS1_c.comp (continuousOn_fst.prodMk (hch_sl.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul (hdch_sl.mono (prod_mono_right (subset_univ _)))
    have hderiv_y : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        HasDerivAt (fun z ↦ G s z) (Gy s y) y := fun s hs y _ ↦
      (hH_sd s hs (charCurve T a (-1) u s t y)).1.comp y
        ((contDiff_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
          hs ht (sign := -1)).differentiable one_ne_zero y).hasDerivAt
    have hleib : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G s y) (∫ s in (0 : ℝ)..t, Gy s x) x :=
      (intervalIntegral.hasDerivAt_integral_of_continuousOn
        (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ 0) (s := fun _ ↦ t) (r' := 0) (s' := 0)
        one_pos hG_c hGy_c hderiv_y (Eventually.of_forall fun _ ↦ h0_mem)
        (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x 0) (hasDerivAt_const x t)).congr_deriv
        (by simp)
    have hR_phi : (fun y ↦ R (t, y)) = fun y ↦ phiR T a F R₀ u R S (t, y) :=
      funext fun y ↦ (hfix t ht y).1
    have hd_all := ht0.add hleib
    rw [spaceDeriv_def, hR_phi]
    have heq_fn : (fun y ↦ phiR T a F R₀ u R S (t, y)) =
        fun y ↦ R₀ (charCurve T a (-1) u 0 t y) + ∫ s in (0 : ℝ)..t, G s y := by
      ext y; simp [phiR_def, charMinus_def, G]
    rw [heq_fn]
    change deriv ((fun y ↦ R₀ (charCurve T a (-1) u 0 t y)) +
      fun y ↦ ∫ s in (0 : ℝ)..t, G s y) x = _
    rw [hd_all.deriv, psiV_def]; simp_rw [charMinus_def]; dsimp only [Gy]
  have hSx_eq_psi : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      spaceDeriv S (t, x) = psiW T a F S₀ u R S (spaceDeriv R) (spaceDeriv S) (t, x) := by
    intro t ht x
    have hcd0 := contDiff_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad h0_mem ht
      (sign := 1)
    have ht0 : HasDerivAt (fun y ↦ S₀ (charCurve T a 1 u 0 t y))
        (deriv S₀ (charCurve T a 1 u 0 t x) * deriv (fun y ↦ charCurve T a 1 u 0 t y) x) x :=
      (hS₀_cd.differentiable one_ne_zero _).hasDerivAt.comp x
        (hcd0.differentiable one_ne_zero x).hasDerivAt
    let G : ℝ → ℝ → ℝ := fun s y ↦ rhsN2L a F u R S (s, charCurve T a 1 u s t y)
    let Gy : ℝ → ℝ → ℝ := fun s y ↦
      linSource2 a F u R S (spaceDeriv R) (spaceDeriv S) (s, charCurve T a 1 u s t y) *
        deriv (fun z ↦ charCurve T a 1 u s t z) y
    have hch_c := continuousOn_charCurve ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad (sign := 1)
    have hdch_c := continuousOn_deriv_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := 1)
    have hch_sl : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a 1 u p.1 t p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hch_c.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hdch_sl : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ charCurve T a 1 u p.1 t z) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hdch_c.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
    have hG_c : ContinuousOn (uncurry G) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      hH2_c.comp (continuousOn_fst.prodMk (hch_sl.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hGy_c : ContinuousOn (uncurry Gy) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      (hLS2_c.comp (continuousOn_fst.prodMk (hch_sl.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul (hdch_sl.mono (prod_mono_right (subset_univ _)))
    have hderiv_y : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        HasDerivAt (fun z ↦ G s z) (Gy s y) y := fun s hs y _ ↦
      (hH_sd s hs (charCurve T a 1 u s t y)).2.comp y
        ((contDiff_charCurve_space hT ha hA₀ hA₂ hu_prop.1 hu_prop.2.2.1 hu_grad
          hs ht (sign := 1)).differentiable one_ne_zero y).hasDerivAt
    have hleib : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G s y) (∫ s in (0 : ℝ)..t, Gy s x) x :=
      (intervalIntegral.hasDerivAt_integral_of_continuousOn
        (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ 0) (s := fun _ ↦ t) (r' := 0) (s' := 0)
        one_pos hG_c hGy_c hderiv_y (Eventually.of_forall fun _ ↦ h0_mem)
        (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x 0) (hasDerivAt_const x t)).congr_deriv
        (by simp)
    have hS_phi : (fun y ↦ S (t, y)) = fun y ↦ phiS T a F S₀ u R S (t, y) :=
      funext fun y ↦ (hfix t ht y).2
    have hd_all := ht0.add hleib
    rw [spaceDeriv_def, hS_phi]
    have heq_fn : (fun y ↦ phiS T a F S₀ u R S (t, y)) =
        fun y ↦ S₀ (charCurve T a 1 u 0 t y) + ∫ s in (0 : ℝ)..t, G s y := by
      ext y; simp [phiS_def, charPlus_def, G]
    rw [heq_fn]
    change deriv ((fun y ↦ S₀ (charCurve T a 1 u 0 t y)) + fun y ↦ ∫ s in (0 : ℝ)..t, G s y) x = _
    rw [hd_all.deriv, psiW_def]; simp_rw [charPlus_def]; dsimp only [Gy]
  have hRt_td : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ R (τ, x))
        (u (t, x) ^ a * spaceDeriv R (t, x) + rhsN1L a F u R S (t, x)) (Set.Icc 0 T) t := by
    intro t ht x
    have hd := mk_td (-1) R₀ (rhsN1L a F u R S)
      (linSource1 a F u R S (spaceDeriv R) (spaceDeriv S)) R (by norm_num) hR₀_cd hH1_c hLS1_c
      (fun s hs y ↦ (hH_sd s hs y).1)
      (fun τ hτ y ↦ by rw [(hfix τ hτ y).1, phiR_def]; simp_rw [charMinus_def]) t ht x
    refine hd.congr_deriv ?_
    rw [hRx_eq_psi t ht x, psiV_def]; simp_rw [charMinus_def]; ring
  have hSt_td : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ S (τ, x))
        (-u (t, x) ^ a * spaceDeriv S (t, x) + rhsN2L a F u R S (t, x)) (Set.Icc 0 T) t := by
    intro t ht x
    have hd := mk_td 1 S₀ (rhsN2L a F u R S)
      (linSource2 a F u R S (spaceDeriv R) (spaceDeriv S)) S (by norm_num) hS₀_cd hH2_c hLS2_c
      (fun s hs y ↦ (hH_sd s hs y).2)
      (fun τ hτ y ↦ by rw [(hfix τ hτ y).2, phiS_def]; simp_rw [charPlus_def]) t ht x
    refine hd.congr_deriv ?_
    rw [hSx_eq_psi t ht x, psiW_def]; simp_rw [charPlus_def]; ring
  have hRt_c : ContinuousOn (fun p ↦ u p ^ a * spaceDeriv R p + rhsN1L a F u R S p)
      (Set.Icc 0 T ×ˢ Set.univ) := (hua_c.mul hRx_c).add hH1_c
  have hSt_c : ContinuousOn (fun p ↦ -u p ^ a * spaceDeriv S p + rhsN2L a F u R S p)
      (Set.Icc 0 T ×ˢ Set.univ) := ((hua_c.neg).mul hSx_c).add hH2_c
  have hR_cd : ContDiffOn ℝ 1 R (Set.Icc 0 T ×ˢ Set.univ) :=
    contDiffOn_one_of_partials hT hRt_c hRx_c hRt_td hR_sd
  have hS_cd : ContDiffOn ℝ 1 S (Set.Icc 0 T ×ˢ Set.univ) :=
    contDiffOn_one_of_partials hT hSt_c hSx_c hSt_td hS_sd
  have hRt_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      timeDeriv T R (t, x) = u (t, x) ^ a * spaceDeriv R (t, x) + rhsN1L a F u R S (t, x) := by
    intro t ht x; rw [timeDeriv_def]; exact (hRt_td t ht x).derivWithin ((uniqueDiffOn_Icc hT) t ht)
  have hSt_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      timeDeriv T S (t, x) = -u (t, x) ^ a * spaceDeriv S (t, x) + rhsN2L a F u R S (t, x) := by
    intro t ht x; rw [timeDeriv_def]; exact (hSt_td t ht x).derivWithin ((uniqueDiffOn_Icc hT) t ht)
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_le_β : gammaExp a α ≤ β := (gammaExp_le_left ha hα).trans hαβ
  have hRx_le : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |spaceDeriv R (t, x)| ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hjb : japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    calc |spaceDeriv R (t, x)|
        = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
            |spaceDeriv R (t, x)| := by rw [hjb, one_mul]
      _ = (japaneseBracket x ^ gammaExp a α * |spaceDeriv R (t, x)|) *
            japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (hRx_bnd t ht x) (japaneseBracket_rpow_nonneg x _)
  have hSx_le : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |spaceDeriv S (t, x)| ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hjb : japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    calc |spaceDeriv S (t, x)|
        = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
            |spaceDeriv S (t, x)| := by rw [hjb, one_mul]
      _ = (japaneseBracket x ^ gammaExp a α * |spaceDeriv S (t, x)|) *
            japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (hSx_bnd t ht x) (japaneseBracket_rpow_nonneg x _)
  have hrhs_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |rhsN1L a F u R S (t, x)| ≤
        (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) ∧
      |rhsN2L a F u R S (t, x)| ≤
        (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hpos : 0 < u (t, x) := hu_pos (t, x) ⟨ht, mem_univ x⟩
    have hv_lo : A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) := (hu_prop.2.2.1 t ht x).1
    have hF_pt := hF_bnd (u (t, x)) ⟨hpos, (hu_prop.2.2.1 t ht x).2⟩
    have hjb_ge1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
    have hpow_ne : u (t, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
    have h1_inv : 1 / u (t, x) ≤ (1 / A₀) * japaneseBracket x ^ α := by
      rw [div_le_iff₀ hpos]
      have hc : japaneseBracket x ^ (-α) * japaneseBracket x ^ α = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
      calc 1 = ((1 / A₀) * japaneseBracket x ^ α) * (A₀ * japaneseBracket x ^ (-α)) := by
            have ha1 : (1 / A₀) * A₀ = 1 := one_div_mul_cancel hA₀.ne'
            calc (1 : ℝ) =
                ((1 / A₀) * A₀) * (japaneseBracket x ^ (-α) * japaneseBracket x ^ α) := by
                  rw [ha1, hc, mul_one]
              _ = ((1 / A₀) * japaneseBracket x ^ α) * (A₀ * japaneseBracket x ^ (-α)) := by ring
        _ ≤ ((1 / A₀) * japaneseBracket x ^ α) * u (t, x) :=
            mul_le_mul_of_nonneg_left hv_lo (by positivity)
    have hL_le : |linTermL F a (u (t, x)) (R (t, x)) (S (t, x))| ≤
        CF * A₃ * japaneseBracket x ^ (-β) := by
      rw [linTermL_def, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * u (t, x) ^ a)]
      have hdiff : |R (t, x) - S (t, x)| ≤ 2 * A₃ * japaneseBracket x ^ (-β) :=
        (abs_sub _ _).trans (by linarith [hR_bnd t ht x, hS_bnd t ht x])
      calc |F (u (t, x))| * |R (t, x) - S (t, x)| / (2 * u (t, x) ^ a)
          ≤ (CF * u (t, x) ^ a) * (2 * A₃ * japaneseBracket x ^ (-β)) / (2 * u (t, x) ^ a) := by
            gcongr; exact hF_pt.1
        _ = CF * A₃ * japaneseBracket x ^ (-β) := by field_simp [hpow_ne]
    have hN1_le : |nonlinN1 a (u (t, x)) (R (t, x)) (S (t, x))| ≤
        (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) := by
      rw [nonlinN1_def, abs_mul, abs_div, abs_of_nonneg ha,
        abs_of_pos (by positivity : 0 < 2 * u (t, x))]
      have hq1 : |R (t, x) ^ 2| ≤ A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
        rw [abs_pow]
        calc |R (t, x)| ^ 2 ≤ (A₃ * japaneseBracket x ^ (-β)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hR_bnd t ht x) 2
          _ = A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
              rw [mul_pow, ← Real.rpow_natCast (japaneseBracket x ^ (-β)) 2,
                ← Real.rpow_mul (japaneseBracket_pos x).le]; ring_nf
      have hq2 : |R (t, x) * S (t, x)| ≤ A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
        rw [abs_mul]
        calc |R (t, x)| * |S (t, x)| ≤
              (A₃ * japaneseBracket x ^ (-β)) * (A₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul (hR_bnd t ht x) (hS_bnd t ht x) (abs_nonneg _) (by positivity)
          _ = A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (japaneseBracket_pos x)]; ring_nf
      have hquad := (abs_sub _ _).trans (add_le_add hq1 hq2)
      have hexp : japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β) ≤
          japaneseBracket x ^ (-β) := by
        rw [← Real.rpow_add (japaneseBracket_pos x)]
        exact Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by linarith)
      calc (a / (2 * u (t, x))) * |R (t, x) ^ 2 - R (t, x) * S (t, x)|
          = (a / 2) * (1 / u (t, x)) * |R (t, x) ^ 2 - R (t, x) * S (t, x)| := by ring
        _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket x ^ α) *
              (A₃ ^ 2 * japaneseBracket x ^ (-2 * β) + A₃ ^ 2 * japaneseBracket x ^ (-2 * β)) := by
            gcongr
        _ = (a * A₃ ^ 2 / A₀) * (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := by ring
        _ ≤ (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hN2_le : |nonlinN2 a (u (t, x)) (R (t, x)) (S (t, x))| ≤
        (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) := by
      rw [nonlinN2_def, abs_mul, abs_div, abs_of_nonneg ha,
        abs_of_pos (by positivity : 0 < 2 * u (t, x))]
      have hq1 : |S (t, x) ^ 2| ≤ A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
        rw [abs_pow]
        calc |S (t, x)| ^ 2 ≤ (A₃ * japaneseBracket x ^ (-β)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hS_bnd t ht x) 2
          _ = A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
              rw [mul_pow, ← Real.rpow_natCast (japaneseBracket x ^ (-β)) 2,
                ← Real.rpow_mul (japaneseBracket_pos x).le]; ring_nf
      have hq2 : |R (t, x) * S (t, x)| ≤ A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
        rw [abs_mul]
        calc |R (t, x)| * |S (t, x)| ≤
              (A₃ * japaneseBracket x ^ (-β)) * (A₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul (hR_bnd t ht x) (hS_bnd t ht x) (abs_nonneg _) (by positivity)
          _ = A₃ ^ 2 * japaneseBracket x ^ (-2 * β) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (japaneseBracket_pos x)]; ring_nf
      have hquad := (abs_sub _ _).trans (add_le_add hq1 hq2)
      have hexp : japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β) ≤
          japaneseBracket x ^ (-β) := by
        rw [← Real.rpow_add (japaneseBracket_pos x)]
        exact Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by linarith)
      calc (a / (2 * u (t, x))) * |S (t, x) ^ 2 - R (t, x) * S (t, x)|
          = (a / 2) * (1 / u (t, x)) * |S (t, x) ^ 2 - R (t, x) * S (t, x)| := by ring
        _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket x ^ α) *
              (A₃ ^ 2 * japaneseBracket x ^ (-2 * β) + A₃ ^ 2 * japaneseBracket x ^ (-2 * β)) := by
            gcongr
        _ = (a * A₃ ^ 2 / A₀) * (japaneseBracket x ^ α * japaneseBracket x ^ (-2 * β)) := by ring
        _ ≤ (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hjb_gb : japaneseBracket x ^ (-β) ≤ japaneseBracket x ^ (-gammaExp a α) :=
      Real.rpow_le_rpow_of_exponent_le hjb_ge1 (neg_le_neg hγ_le_β)
    refine ⟨?_, ?_⟩
    · rw [rhsN1L_def]
      calc |nonlinN1 a (u (t, x)) (R (t, x)) (S (t, x)) +
              linTermL F a (u (t, x)) (R (t, x)) (S (t, x))|
          ≤ |nonlinN1 a (u (t, x)) (R (t, x)) (S (t, x))| +
              |linTermL F a (u (t, x)) (R (t, x)) (S (t, x))| := abs_add_le _ _
        _ ≤ (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) +
              CF * A₃ * japaneseBracket x ^ (-β) := add_le_add hN1_le hL_le
        _ = (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-β) := by ring
        _ ≤ (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_left hjb_gb (by positivity)
    · rw [rhsN2L_def]
      calc |nonlinN2 a (u (t, x)) (R (t, x)) (S (t, x)) +
              linTermL F a (u (t, x)) (R (t, x)) (S (t, x))|
          ≤ |nonlinN2 a (u (t, x)) (R (t, x)) (S (t, x))| +
              |linTermL F a (u (t, x)) (R (t, x)) (S (t, x))| := abs_add_le _ _
        _ ≤ (a * A₃ ^ 2 / A₀) * japaneseBracket x ^ (-β) +
              CF * A₃ * japaneseBracket x ^ (-β) := add_le_add hN2_le hL_le
        _ = (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-β) := by ring
        _ ≤ (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_left hjb_gb (by positivity)
  have hA5_ge : A₁ ^ a * A₄ + (a * A₃ ^ 2 / A₀ + CF * A₃) ≤ A₅ := by
    rw [hA₅_eq, chosenA5_def]; linarith
  have hR_inY : InSetY T a α β A₃ A₄ A₅ R₀ R := by
    refine (inSetY_iff T a α β A₃ A₄ A₅ R₀ R).mpr
      ⟨hR_cd, fun x ↦ ?_, hR_bnd, hRx_le, fun t ht x ↦ ?_⟩
    · rw [(hfix 0 h0_mem x).1, phiR_def, charMinus_def, charCurve_init h0_mem,
        intervalIntegral.integral_same, add_zero]
    · have hpos : 0 < u (t, x) := hu_pos (t, x) ⟨ht, mem_univ x⟩
      have hva : u (t, x) ^ a ≤ A₁ ^ a := Real.rpow_le_rpow hpos.le (hu_prop.2.2.1 t ht x).2 ha
      rw [hRt_eq t ht x]
      calc |u (t, x) ^ a * spaceDeriv R (t, x) + rhsN1L a F u R S (t, x)|
          ≤ |u (t, x) ^ a * spaceDeriv R (t, x)| + |rhsN1L a F u R S (t, x)| := abs_add_le _ _
        _ = u (t, x) ^ a * |spaceDeriv R (t, x)| + |rhsN1L a F u R S (t, x)| := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos a)]
        _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
              (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) :=
            add_le_add (mul_le_mul hva (hRx_le t ht x) (abs_nonneg _) (by positivity))
              (hrhs_bnd t ht x).1
        _ = (A₁ ^ a * A₄ + (a * A₃ ^ 2 / A₀ + CF * A₃)) * japaneseBracket x ^ (-gammaExp a α) := by
            ring
        _ ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right hA5_ge (japaneseBracket_rpow_nonneg x _)
  have hS_inY : InSetY T a α β A₃ A₄ A₅ S₀ S := by
    refine (inSetY_iff T a α β A₃ A₄ A₅ S₀ S).mpr
      ⟨hS_cd, fun x ↦ ?_, hS_bnd, hSx_le, fun t ht x ↦ ?_⟩
    · rw [(hfix 0 h0_mem x).2, phiS_def, charPlus_def, charCurve_init h0_mem,
        intervalIntegral.integral_same, add_zero]
    · have hpos : 0 < u (t, x) := hu_pos (t, x) ⟨ht, mem_univ x⟩
      have hva : u (t, x) ^ a ≤ A₁ ^ a := Real.rpow_le_rpow hpos.le (hu_prop.2.2.1 t ht x).2 ha
      rw [hSt_eq t ht x]
      calc |-u (t, x) ^ a * spaceDeriv S (t, x) + rhsN2L a F u R S (t, x)|
          ≤ |-u (t, x) ^ a * spaceDeriv S (t, x)| + |rhsN2L a F u R S (t, x)| := abs_add_le _ _
        _ = u (t, x) ^ a * |spaceDeriv S (t, x)| + |rhsN2L a F u R S (t, x)| := by
            rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hpos a)]
        _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
              (a * A₃ ^ 2 / A₀ + CF * A₃) * japaneseBracket x ^ (-gammaExp a α) :=
            add_le_add (mul_le_mul hva (hSx_le t ht x) (abs_nonneg _) (by positivity))
              (hrhs_bnd t ht x).2
        _ = (A₁ ^ a * A₄ + (a * A₃ ^ 2 / A₀ + CF * A₃)) * japaneseBracket x ^ (-gammaExp a α) := by
            ring
        _ ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right hA5_ge (japaneseBracket_rpow_nonneg x _)
  refine ⟨hR_inY, hS_inY, ?_⟩
  rw [isRiemannTransportSol_def]
  refine ⟨hT, hu_prop.1, hR_cd, hS_cd, hu_pos, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rw [hRt_eq p.1 hp.1 p.2, rhsN1L_def]; ring
  · rw [hSt_eq p.1 hp.1 p.2, rhsN2L_def]; ring

/-- **Wave-equation recovery from the Riemann transport system
(`\eqref{u-bibun}`–`\eqref{ux-rel}`)** (`main.tex` lines 822–854): if `(u, R, S)` solves
`IsRiemannTransportSol T a F u R S` with
`u(t, x) = u₀(x) + ∫_0^t (R(s, x) + S(s, x)) / 2 ds`, `(R(0, x), S(0, x)) = (R₀(x), S₀(x))`,
and `\eqref{fs20}` holds, then `u` is `C²` on `[0, T] × ℝ` and solves `\eqref{req}` with
`riemannR T a u = R` and `riemannS T a u = S`. -/
theorem wave_sol_of_transport_and_init_compat {T a : ℝ} {u₀ u₁ R₀ S₀ F : ℝ → ℝ}
    {u R S : ℝ × ℝ → ℝ}
    (hRS : IsRiemannTransportSol T a F u R S)
    (hu₀_cd : ContDiff ℝ 1 u₀)
    (hu_def : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) = u₀ x + ∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2)
    (hR_0 : ∀ x : ℝ, R (0, x) = R₀ x)
    (hS_0 : ∀ x : ℝ, S (0, x) = S₀ x)
    (hfs20_1 : ∀ x : ℝ, deriv u₀ x = (R₀ x - S₀ x) / (2 * u₀ x ^ a))
    (hfs20_2 : ∀ x : ℝ, u₁ x = (R₀ x + S₀ x) / 2) :
    IsWaveCauchySol T a u₀ u₁ F u ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, riemannR T a u p = R p ∧ riemannS T a u p = S p) := by
  have hRS_copy := hRS
  rw [isRiemannTransportSol_def] at hRS
  rcases hRS with ⟨hT, hu1, hR1, hS1, hupos, hpde⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hRx1 := (ContDiffOn.spaceDeriv_contDiffOn hR1 hT (m := 0)).continuousOn
  have hSx1 := (ContDiffOn.spaceDeriv_contDiffOn hS1 hT (m := 0)).continuousOn
  have hRt1 := (ContDiffOn.timeDeriv_contDiffOn hR1 hT (m := 0)).continuousOn
  have hSt1 := (ContDiffOn.timeDeriv_contDiffOn hS1 hT (m := 0)).continuousOn
  have hu0 : ∀ x : ℝ, u (0, x) = u₀ x := fun x ↦ by
    rw [hu_def 0 h0_mem x, intervalIntegral.integral_same, add_zero]
  have hut : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, timeDeriv T u p = (R p + S p) / 2 := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    let g_proj : ℝ → ℝ := fun s ↦ (R (projIcc 0 T hT.le s, x) + S (projIcc 0 T hT.le s, x)) / 2
    have hg_cont : Continuous g_proj :=
      (((hR1.continuousOn.add hS1.continuousOn).div_const 2).comp_continuous
        ((continuous_subtype_val.comp continuous_projIcc).prodMk continuous_const)
        fun s ↦ ⟨(projIcc 0 T hT.le s).2, mem_univ _⟩)
    have hprim := (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u₀ x)
    dsimp [g_proj] at hprim; rw [projIcc_of_mem hT.le ht] at hprim
    have hev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝[Set.Icc 0 T] t]
        fun τ ↦ u₀ x + ∫ s in (0 : ℝ)..τ, g_proj s :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
        dsimp only
        rw [hu_def τ hτ x]
        refine congrArg (u₀ x + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        dsimp [g_proj]; rw [projIcc_of_mem hT.le (Set.uIcc_subset_Icc h0_mem hτ hs)]
    have htd := hprim.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      rw [hu_def t ht x]
      refine congrArg (u₀ x + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [projIcc_of_mem hT.le (Set.uIcc_subset_Icc h0_mem ht hs)])
    rw [timeDeriv_def]; exact htd.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  -- Spatial derivative `\eqref{u-bibun}` and `\eqref{ux-rel}`
  have hux : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, spaceDeriv u p = (R p - S p) / (2 * u p ^ a) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    let G : ℝ → ℝ → ℝ := fun s y ↦ (R (s, y) + S (s, y)) / 2
    let Gy : ℝ → ℝ → ℝ := fun s y ↦ (spaceDeriv R (s, y) + spaceDeriv S (s, y)) / 2
    have hG_c : ContinuousOn (uncurry G) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      ((hR1.continuousOn.add hS1.continuousOn).div_const 2).mono
        (prod_mono_right (subset_univ _))
    have hGy_c : ContinuousOn (uncurry Gy) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      ((hRx1.add hSx1).div_const 2).mono (prod_mono_right (subset_univ _))
    have hderiv_y : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        HasDerivAt (fun z ↦ G s z) (Gy s y) y := fun s hs y _ ↦
      ((ContDiffOn.hasDerivAt_spaceDeriv hR1 hs (x := y)).add
        (ContDiffOn.hasDerivAt_spaceDeriv hS1 hs (x := y))).div_const 2
    have hleib : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G s y) (∫ s in (0 : ℝ)..t, Gy s x) x :=
      (intervalIntegral.hasDerivAt_integral_of_continuousOn
        (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ 0) (s := fun _ ↦ t) (r' := 0) (s' := 0)
        one_pos hG_c hGy_c hderiv_y (Eventually.of_forall fun _ ↦ h0_mem)
        (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x 0) (hasDerivAt_const x t)).congr_deriv
        (by simp)
    have hu_slice : (fun y ↦ u (t, y)) = fun y ↦ u₀ y + ∫ s in (0 : ℝ)..t, G s y :=
      funext fun y ↦ hu_def t ht y
    have hux_int : spaceDeriv u (t, x) =
        deriv u₀ x + ∫ s in (0 : ℝ)..t, (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 := by
      rw [spaceDeriv_def, hu_slice]
      change deriv (u₀ + fun y ↦ ∫ s in (0 : ℝ)..t, G s y) x = _
      exact (((hu₀_cd.differentiable one_ne_zero x).hasDerivAt).add hleib).deriv
    have hsub_uIcc := Set.uIcc_subset_Icc h0_mem ht
    have hpt_eq : ∀ s ∈ Set.uIcc 0 t,
        (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 =
          (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * u (s, x) ^ a) -
            a * (R (s, x) - S (s, x)) * timeDeriv T u (s, x) / (2 * u (s, x) ^ (a + 1)) := by
      intro s hs
      have hs_mem : s ∈ Set.Icc 0 T := hsub_uIcc hs
      have hpos : 0 < u (s, x) := hupos (s, x) ⟨hs_mem, mem_univ x⟩
      have hpow_ne : u (s, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
      have ha1 : u (s, x) ^ (a + 1) = u (s, x) ^ a * u (s, x) := by
        rw [Real.rpow_add hpos, Real.rpow_one]
      obtain ⟨hReq, hSeq⟩ := hpde (s, x) ⟨hs_mem, mem_univ x⟩
      rw [nonlinN1_def, linTermL_def] at hReq
      rw [nonlinN2_def, linTermL_def] at hSeq
      have hut_s := hut (s, x) ⟨hs_mem, mem_univ x⟩
      have hRx_s : spaceDeriv R (s, x) =
          (timeDeriv T R (s, x) - (a / (2 * u (s, x)) * (R (s, x) ^ 2 - R (s, x) * S (s, x)) +
            F (u (s, x)) * (R (s, x) - S (s, x)) / (2 * u (s, x) ^ a))) / u (s, x) ^ a := by
        rw [eq_div_iff hpow_ne]; linarith
      have hSx_s : spaceDeriv S (s, x) =
          (-timeDeriv T S (s, x) + (a / (2 * u (s, x)) * (S (s, x) ^ 2 - R (s, x) * S (s, x)) +
            F (u (s, x)) * (R (s, x) - S (s, x)) / (2 * u (s, x) ^ a))) / u (s, x) ^ a := by
        rw [eq_div_iff hpow_ne]; linarith
      rw [hRx_s, hSx_s, hut_s, ha1]
      have hu_ne : u (s, x) ≠ 0 := hpos.ne'
      field_simp; ring
    have hhi1 : IntervalIntegrable
        (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * u (s, x) ^ a))
        volume 0 t := by
      have hpos_s : ∀ s ∈ Set.Icc 0 T, 0 < u (s, x) := fun s hs ↦ hupos (s, x) ⟨hs, mem_univ x⟩
      have hc : ContinuousOn
          (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * u (s, x) ^ a))
          (Set.Icc 0 T) :=
        (((hRt1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).sub
          (hSt1.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩)).div
          (continuousOn_const.mul
            ((hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩).rpow_const fun s hs ↦ Or.inl (hpos_s s hs).ne'))
          fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hpos_s s hs) a).ne')
      exact (hc.mono hsub_uIcc).intervalIntegrable
    have hhi2 : IntervalIntegrable
        (fun s ↦ a * (R (s, x) - S (s, x)) * timeDeriv T u (s, x) / (2 * u (s, x) ^ (a + 1)))
        volume 0 t := by
      have hpos_s : ∀ s ∈ Set.Icc 0 T, 0 < u (s, x) := fun s hs ↦ hupos (s, x) ⟨hs, mem_univ x⟩
      have hut1 := (ContDiffOn.timeDeriv_contDiffOn hu1 hT (m := 0)).continuousOn
      have hc : ContinuousOn
          (fun s ↦ a * (R (s, x) - S (s, x)) * timeDeriv T u (s, x) / (2 * u (s, x) ^ (a + 1)))
          (Set.Icc 0 T) :=
        ((((continuousOn_const.mul
          ((hR1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩).sub
            (hS1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩))).mul
          (hut1.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩)).div
          (continuousOn_const.mul
            ((hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩).rpow_const fun s hs ↦ Or.inl (hpos_s s hs).ne'))
          fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hpos_s s hs) (a + 1)).ne'))
      exact (hc.mono hsub_uIcc).intervalIntegrable
    have hibp := integral_riemann_diff_div_rpow (a := a) hT hu1 hR1 hS1
      (fun s hs y ↦ hupos (s, y) ⟨hs, mem_univ y⟩) ht x
    rw [hux_int, intervalIntegral.integral_congr hpt_eq, intervalIntegral.integral_sub hhi1 hhi2,
      hibp, hR_0 x, hS_0 x, hu0 x, ← hfs20_1 x]
    ring
  exact isWaveCauchySol_of_isRiemannTransportSol hRS_copy hut hux hu0
    fun x ↦ by rw [hR_0 x, hS_0 x, hfs20_2 x]

end PicardGradConvergence

end Papers.arxiv_2203_08100
